# Cryptographic Timestamp Proof — paper_grothendieck-katz-p-curvature-generic-curves (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_grothendieck-katz-p-curvature-generic-curves (v2)`
- **Proof Package Generated:** `2026-12-23 11:35:20 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `36426c31662930fe2d080f34c59cc204024a01cdbd286e99faa5349cd9c75a58`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 11:35:18 UTC** (signed by DigiCert, serial `0x2CE92B4BA11E2A85DB2932FAAD7F26F6`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 11:35 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `grothendieck_katz_p_curvature_generic_curves_v2_frozen.pdf` | 526,644 | `5215b820bed70ce0de6c01e069c730d7e2e1c6a3e3961eebeca2379db51dfd41` |
| `grothendieck_katz_p_curvature_generic_curves_v2.tex` | 64,511 | `82aecac44b1cc1aa76663247ca17f01aed64c65d1ef7ffcfee32ba8f78691a9c` |
| `grothendieck_katz_p_curvature_generic_curves_v2_source.zip` | 22,441 | `5d846f24bcd2b5fc9dfd83a1d684b0f2b66f8481f82f7341c06981b143e19b0d` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `36426c31662930fe2d080f34c59cc204024a01cdbd286e99faa5349cd9c75a58`) at **`2026-12-23 11:35:18 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `grothendieck_katz_p_curvature_generic_curves_v2_frozen.pdf.tsr` certifies `grothendieck_katz_p_curvature_generic_curves_v2_frozen.pdf` (SHA-256 `5215b820bed70ce0de6c01e069c730d7e2e1c6a3e3961eebeca2379db51dfd41`) at **`2026-12-23 11:35:18 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `36426c31662930fe2d080f34c59cc204024a01cdbd286e99faa5349cd9c75a58`) — **Pending Bitcoin confirmation — submitted 2026-12-23 11:35 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `grothendieck_katz_p_curvature_generic_curves_v2_frozen.pdf.ots` certifies `grothendieck_katz_p_curvature_generic_curves_v2_frozen.pdf` (SHA-256 `5215b820bed70ce0de6c01e069c730d7e2e1c6a3e3961eebeca2379db51dfd41`) — **Pending Bitcoin confirmation — submitted 2026-12-23 11:35 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25563048
- **GitHub:** https://github.com/david44hello/paper_grothendieck-katz-p-curvature-generic-curves/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25563048`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_grothendieck-katz-p-curvature-generic-curves/tree/v2`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_grothendieck-katz-p-curvature-generic-curves`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_grothendieck-katz-p-curvature-generic-curves (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `grothendieck_katz_p_curvature_generic_curves_v2_frozen.pdf` and `grothendieck_katz_p_curvature_generic_curves_v2_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
