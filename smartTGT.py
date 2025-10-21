#!/usr/bin/env python3
#
# Linux-only smart card PKINIT TGT requester (PKCS#11)
#
# Author(s):
#   Based on minikerberos PKINIT and adapted to use PKCS#11 smart card signing
#
import argparse
import logging
import binascii
import secrets
import datetime
import hashlib
import base64
import getpass

from asn1crypto import cms
from asn1crypto import algos
from asn1crypto import core
from asn1crypto import keys
from asn1crypto import x509

from pkcs11 import lib as pkcs11_lib_loader
from pkcs11 import Attribute, ObjectClass, KeyType, Mechanism

from minikerberos import logger
from minikerberos.pkinit import PKINIT, DirtyDH
from minikerberos.common.ccache import CCACHE
from minikerberos.common.target import KerberosTarget
from minikerberos.network.clientsocket import KerberosClientSocket
from minikerberos.protocol.constants import NAME_TYPE, PaDataType
from minikerberos.protocol.encryption import Enctype, _checksum_table, _enctype_table, Key
from minikerberos.protocol.structures import AuthenticatorChecksum
from minikerberos.protocol.asn1_structs import KDC_REQ_BODY, PrincipalName, HostAddress, \
    KDCOptions, EncASRepPart, AP_REQ, AuthorizationData, Checksum, krb5_pvno, Realm, \
    EncryptionKey, Authenticator, Ticket, APOptions, EncryptedData, AS_REQ, AP_REP, PADATA_TYPE, \
    PA_PAC_REQUEST
from minikerberos.protocol.rfc4556 import PKAuthenticator, AuthPack, Dunno2, MetaData, Info, CertIssuer, CertIssuers, PA_PK_AS_REP, KDCDHKeyInfo, PA_PK_AS_REQ

class SmartcardPKINIT(PKINIT):
    """
    PKINIT implementation that uses a smart card via PKCS#11 for signing.
    - Loads the certificate from the token
    - Uses on-card private key for RSA PKCS#1 v1.5 signing
    """

    @staticmethod
    def from_smartcard(pkcs11_path, pin=None, token_label=None, slot_id=None, cert_label=None, dh_params=None):
        """
        Initialize PKINIT using PKCS#11 smart card.
        - pkcs11_path: path to the vendor PKCS#11 library (e.g., /usr/lib/libykcs11.so)
        - pin: PIN for the token (if None, will prompt)
        - token_label: optional token label to select
        - slot_id: optional slot id/index to select
        - cert_label: optional certificate label to select
        - dh_params: Optional DirtyDH params
        """
        pkinit = SmartcardPKINIT()

        # Load PKCS#11 library and get token
        lib = pkcs11_lib_loader(pkcs11_path)

        tokens = list(lib.get_tokens())
        if not tokens:
            raise Exception('No PKCS#11 tokens found. Ensure your smart card is inserted and the PKCS#11 library is correct.')

        token = None
        if token_label:
            for t in tokens:
                if t.label == token_label:
                    token = t
                    break
            if token is None:
                raise Exception(f'Token with label "{token_label}" not found.')
        elif slot_id is not None:
            # get_tokens() order usually maps to slots; we attempt to match by slot_id
            matched = [t for t in tokens if t.slot.slot_id == slot_id]
            token = matched[0] if matched else None
            if token is None:
                raise Exception(f'Token with slot id "{slot_id}" not found.')
        else:
            # Just use the first token
            token = tokens[0]

        # Open session and login
        if pin is None:
            pin = getpass.getpass('Enter smart card PIN: ')
        session = token.open(user_pin=pin)

        # Find certificate
        cert_query = {Attribute.CLASS: ObjectClass.CERTIFICATE}
        if cert_label:
            cert_query[Attribute.LABEL] = cert_label

        cert_objects = list(session.get_objects(cert_query))
        if not cert_objects:
            raise Exception('No certificate object found on the token. Check your cert_label or card contents.')

        # If multiple certs found and no label provided, pick the first
        cert_obj = cert_objects[0]
        print(f"DEBUG: Cert_obj: ${cert_obj}")
        cert_der = cert_obj[Attribute.VALUE]
        print(f"DEBUG: Cert_obj: ${cert_der}")
        certificate = x509.Certificate.load(cert_der)

        # Find matching private key (by label or ID)
        # Common practice: private key shares label with certificate
        key_query = {Attribute.CLASS: ObjectClass.PRIVATE_KEY}
        # Try a few heuristics to match:
        # 1) cert label
        if cert_label:
            key_query[Attribute.LABEL] = cert_label
        priv_keys = list(session.get_objects(key_query))
        if not priv_keys:
            # If not found, try by ID (CKA_ID) derived from the certificate's ID (if present)
            # Some tokens set CKA_ID == cert's serial number bytes; this is vendor-specific.
            # Fallback: list all private keys and take the first.
            priv_keys = list(session.get_objects({Attribute.CLASS: ObjectClass.PRIVATE_KEY}))
            if not priv_keys:
                raise Exception('No private key object found on the token.')

        privkey_obj = priv_keys[0]

        # Store handles and parsed certificate
        pkinit.session = session
        pkinit.privkey = privkey_obj  # PKCS#11 private key handle
        pkinit.certificate = certificate

        # Setup DH
        pkinit.setup(dh_params=dh_params)
        return pkinit

    def sign_authpack(self, data, wrap_signed=False):
        # Keep using the native CMS builder but sign via the smart card
        return self.sign_authpack_native(data, wrap_signed)

    def setup(self, dh_params=None):
        self.issuer = self.certificate.issuer.native['common_name']
        if dh_params is None:
            print('Generating DH params...')
            print('DH params generated.')
        else:
            if isinstance(dh_params, dict):
                self.diffie = DirtyDH.from_dict(dh_params)
            elif isinstance(dh_params, bytes):
                self.diffie = DirtyDH.from_asn1(dh_params)
            elif isinstance(dh_params, DirtyDH):
                self.diffie = dh_params
            else:
                raise Exception('DH params must be either a bytearray or a dict')

    def build_asreq(self, domain=None, cname=None, kdcopts=['forwardable','renewable','renewable-ok']):
        if isinstance(kdcopts, list):
            kdcopts = set(kdcopts)
        if cname is not None:
            if isinstance(cname, str):
                cname = [cname]
        else:
            cname = [self.cname]

        now = datetime.datetime.now(datetime.timezone.utc)

        kdc_req_body_data = {}
        kdc_req_body_data['kdc-options'] = KDCOptions(kdcopts)
        kdc_req_body_data['cname'] = PrincipalName({'name-type': NAME_TYPE.PRINCIPAL.value, 'name-string': cname})
        kdc_req_body_data['realm'] = domain.upper()
        kdc_req_body_data['sname'] = PrincipalName({'name-type': NAME_TYPE.SRV_INST.value, 'name-string': ['krbtgt', domain.upper()]})
        kdc_req_body_data['till']  = (now + datetime.timedelta(days=1)).replace(microsecond=0)
        kdc_req_body_data['rtime'] = (now + datetime.timedelta(days=1)).replace(microsecond=0)
        kdc_req_body_data['nonce'] = secrets.randbits(31)
        kdc_req_body_data['etype'] = [18,17] # 23 breaks...
        kdc_req_body = KDC_REQ_BODY(kdc_req_body_data)

        checksum = hashlib.sha1(kdc_req_body.dump()).digest()

        authenticator = {}
        authenticator['cusec'] = now.microsecond
        authenticator['ctime'] = now.replace(microsecond=0)
        authenticator['nonce'] = secrets.randbits(31)
        authenticator['paChecksum'] = checksum

        dp = {}
        dp['p'] = self.diffie.p
        dp['g'] = self.diffie.g
        dp['q'] = 0 # mandatory parameter, but it is not needed

        pka = {}
        pka['algorithm'] = '1.2.840.10046.2.1'
        pka['parameters'] = keys.DomainParameters(dp)

        spki = {}
        spki['algorithm'] = keys.PublicKeyAlgorithm(pka)
        spki['public_key'] = self.diffie.get_public_key()

        authpack = {}
        authpack['pkAuthenticator'] = PKAuthenticator(authenticator)
        authpack['clientPublicValue'] = keys.PublicKeyInfo(spki)
        authpack['clientDHNonce'] = self.diffie.dh_nonce

        authpack = AuthPack(authpack)
        signed_authpack = self.sign_authpack(authpack.dump(), wrap_signed=True)

        payload = PA_PK_AS_REQ()
        payload['signedAuthPack'] = signed_authpack

        pa_data_1 = {}
        pa_data_1['padata-type'] = PaDataType.PK_AS_REQ.value
        pa_data_1['padata-value'] = payload.dump()

        pa_data_0 = {}
        pa_data_0['padata-type'] = int(PADATA_TYPE('PA-PAC-REQUEST'))
        pa_data_0['padata-value'] = PA_PAC_REQUEST({'include-pac': True}).dump()

        asreq = {}
        asreq['pvno'] = 5
        asreq['msg-type'] = 10
        asreq['padata'] = [pa_data_0, pa_data_1]
        asreq['req-body'] = kdc_req_body

        return AS_REQ(asreq).dump()

    def sign_authpack_native(self, data, wrap_signed=False):
        """
        Create PKCS7 SignedData where the signature is performed by the smart card.
        Steps:
          - Build SignedAttributes (content_type + message_digest)
          - Ask the card to perform RSA PKCS#1 v1.5 over the DER of SignedAttributes with SHA1
        """
        # Digest algorithm: SHA-1 to match existing flow
        da = {}
        da['algorithm'] = algos.DigestAlgorithmId('1.3.14.3.2.26')  # SHA1 OID

        # Signer identifier based on the certificate
        si = {}
        si['version'] = 'v1'
        si['sid'] = cms.IssuerAndSerialNumber({
            'issuer':  self.certificate.issuer,
            'serial_number':  self.certificate.serial_number,
        })

        # Signed attributes: content_type + message_digest
        si['digest_algorithm'] = algos.DigestAlgorithm(da)
        signed_attrs_obj = cms.CMSAttributes([
            cms.CMSAttribute({'type': 'content_type', 'values': ['1.3.6.1.5.2.3.1']}),
            cms.CMSAttribute({'type': 'message_digest', 'values': [hashlib.sha1(data).digest()]}),
        ])
        si['signed_attrs'] = signed_attrs_obj

        # Perform signing on the smart card:
        # Mechanism.SHA1_RSA_PKCS means the module hashes and applies PKCS#1 v1.5 padding.
        # Sign the DER-encoded SignedAttributes (per CMS rules)
        to_be_signed = signed_attrs_obj.dump()
        signature = self.privkey.sign(to_be_signed, mechanism=Mechanism.SHA1_RSA_PKCS)

        si['signature_algorithm'] = algos.SignedDigestAlgorithm({'algorithm': '1.2.840.113549.1.1.1'})
        si['signature'] = signature

        # Encapsulated content info: the AuthPack blob
        ec = {}
        ec['content_type'] = '1.3.6.1.5.2.3.1'
        ec['content'] = data

        # Build SignedData
        sd = {}
        sd['version'] = 'v3'
        sd['digest_algorithms'] = [algos.DigestAlgorithm(da)]  # must have only one
        sd['encap_content_info'] = cms.EncapsulatedContentInfo(ec)
        sd['certificates'] = [self.certificate]
        sd['signer_infos'] = cms.SignerInfos([cms.SignerInfo(si)])

        if wrap_signed is True:
            ci = {}
            ci['content_type'] = '1.2.840.113549.1.7.2'  # signed data OID
            ci['content'] = cms.SignedData(sd)
            return cms.ContentInfo(ci).dump()

        return cms.SignedData(sd).dump()

    def decrypt_asrep(self, as_rep):
        def truncate_key(value, keysize):
            output = b''
            currentNum = 0
            while len(output) < keysize:
                currentDigest = hashlib.sha1(bytes([currentNum]) + value).digest()
                if len(output) + len(currentDigest) > keysize:
                    output += currentDigest[:keysize - len(output)]
                    break
                output += currentDigest
                currentNum += 1
            return output

        for pa in as_rep['padata']:
            if pa['padata-type'] == 17:
                pkasrep = PA_PK_AS_REP.load(pa['padata-value']).native
                break
        else:
            raise Exception('PA_PK_AS_REP not found!')
        ci = cms.ContentInfo.load(pkasrep['dhSignedData']).native
        sd = ci['content']
        keyinfo = sd['encap_content_info']
        if keyinfo['content_type'] != '1.3.6.1.5.2.3.2':
            raise Exception('Keyinfo content type unexpected value')
        authdata = KDCDHKeyInfo.load(keyinfo['content']).native

        # subjectPublicKey is a BIT STRING; extract big-endian integer
        pubkey = int.from_bytes(core.BitString(authdata['subjectPublicKey']).dump()[7:], 'big', signed=False)
        shared_key = self.diffie.exchange(pubkey)

        server_nonce = pkasrep['serverDHNonce']
        fullKey = shared_key + self.diffie.dh_nonce + server_nonce

        etype = as_rep['enc-part']['etype']
        cipher = _enctype_table[etype]
        if etype == Enctype.AES256:
            t_key = truncate_key(fullKey, 32)
        elif etype == Enctype.AES128:
            t_key = truncate_key(fullKey, 16)
        elif etype == Enctype.RC4:
            raise NotImplementedError('RC4 key truncation documentation missing. it is different from AES')

        key = Key(cipher.enctype, t_key)
        enc_data = as_rep['enc-part']['cipher']
        logger.info('AS-REP encryption key (you might need this later):')
        logger.info(binascii.hexlify(t_key).decode('utf-8'))
        dec_data = cipher.decrypt(key, 3, enc_data)
        encasrep = EncASRepPart.load(dec_data).native
        cipher = _enctype_table[int(encasrep['key']['keytype'])]
        session_key = Key(cipher.enctype, encasrep['key']['keyvalue'])
        return encasrep, session_key, cipher


def amain(args):
    # Static DH params known-good for AD
    dhparams = {
        'p': int('00ffffffffffffffffc90fdaa22168c234c4c6628b80dc1cd129024e088a67cc74020bbea63b139b22514a08798e3404ddef9519b3cd3a431b302b0a6df25f14374fe1356d6d51c245e485b576625e7ec6f44c42e9a637ed6b0bff5cb6f406b7edee386bfb5a899fa5ae9f24117c4b1fe649286651ece65381ffffffffffffffff', 16),
        'g': 2
    }

    logger.info('Initializing PKINIT with smart card (PKCS#11)')
    if not args.pkcs11_lib:
        logging.error('You must specify the PKCS#11 library path via -pkcs11-lib')
        return

    pin = args.pin if args.pin else None
    ini = SmartcardPKINIT.from_smartcard(
        pkcs11_path=args.pkcs11_lib,
        pin=pin,
        token_label=args.token_label,
        slot_id=args.slot_id,
        cert_label=args.cert_label,
        dh_params=dhparams
    )

    domain, username = args.identity.split('/')
    req = ini.build_asreq(domain, username)

    logger.info('Requesting TGT')
    if not args.dc_ip:
        args.dc_ip = domain
        print(f"DEBUG args.dc_ip: {args.dc_ip}")

    print(f"DEBUG args.dc_ip: {args.dc_ip}")
    sock = KerberosClientSocket(KerberosTarget(args.dc_ip))
    print(f"DEBUG sock: {sock}")
    res = sock.sendrecv(req)
    print(f"DEBUG res: {res}")

    encasrep, session_key, cipher = ini.decrypt_asrep(res.native)
    ccache = CCACHE()
    ccache.add_tgt(res.native, encasrep)
    ccache.to_file(args.ccache)
    logger.info('Saved TGT to file')


def main():
    parser = argparse.ArgumentParser(description='Requests a TGT using Kerberos PKINIT via a PKCS#11 smart card on Linux')
    parser.add_argument('identity', action='store', metavar='domain/username', help='Domain and username in the cert')
    parser.add_argument('ccache', help='ccache file to store the TGT in')

    # Smart card / PKCS#11 options
    parser.add_argument('-pkcs11-lib', action='store', metavar='PATH', help='Path to PKCS#11 library (e.g., /usr/lib/libykcs11.so)')
    parser.add_argument('-token-label', action='store', metavar='LABEL', help='Token label to select (optional)')
    parser.add_argument('-slot-id', type=int, action='store', metavar='ID', help='Slot ID to select (optional)')
    parser.add_argument('-cert-label', action='store', metavar='LABEL', help='Certificate label on the token (optional)')
    parser.add_argument('-pin', action='store', metavar='PIN', help='PIN for the smart card (omit to get prompted)')

    parser.add_argument('-dc-ip', help='DC IP or hostname to use as KDC')
    parser.add_argument('-v', '--verbose', action='count', default=0)

    args = parser.parse_args()
    if args.verbose == 0:
        logger.setLevel(logging.INFO)
    elif args.verbose == 1:
        logger.setLevel(logging.INFO)
    else:
        logger.setLevel(1)

    amain(args)


if __name__ == '__main__':
    main()
