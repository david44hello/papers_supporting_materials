# Cryptographic Timestamp Proof — papers_supporting_materials (osserman-1990-conjecture/timestamps/v5)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `papers_supporting_materials (osserman-1990-conjecture/timestamps/v5)`
- **Proof Package Generated:** `2026-12-23 01:35:17 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `7aaae770af94a23843a1add63bbdbeb58580bc982e744d7674e3b44d3d539545`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 01:35:11 UTC** (signed by DigiCert, serial `0x970D2FEF81DA67977CC69D80F700DB4D`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 01:35 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_The_Osserman_1990_conjecture_is_fully_resolved_v5.pdf` | 869,485 | `c2406ef8a6a5ede3a7bac9b577254aea5d5f07f6c9ba54a2678db9ca7c32c8ef` |
| `osserman_conjecture_resolved.tex` | 47,431 | `52abed4c903dd5286da6393a3516fa403f6db4846eece21a58eb5cbe1e80ee98` |
| `Goel_Osserman_1990_conjecture_fully_resolved_LaTeX_source_v5.zip` | 112,651 | `3655603e2b8d8e23f1f9fcf99fbe724545e629c9c71d51fa797f2c41e1292e0f` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `7aaae770af94a23843a1add63bbdbeb58580bc982e744d7674e3b44d3d539545`) at **`2026-12-23 01:35:11 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_The_Osserman_1990_conjecture_is_fully_resolved_v5.pdf.tsr` certifies `Goel_The_Osserman_1990_conjecture_is_fully_resolved_v5.pdf` (SHA-256 `c2406ef8a6a5ede3a7bac9b577254aea5d5f07f6c9ba54a2678db9ca7c32c8ef`) at **`2026-12-23 01:35:11 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `7aaae770af94a23843a1add63bbdbeb58580bc982e744d7674e3b44d3d539545`) — **Pending Bitcoin confirmation — submitted 2026-12-23 01:35 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_The_Osserman_1990_conjecture_is_fully_resolved_v5.pdf.ots` certifies `Goel_The_Osserman_1990_conjecture_is_fully_resolved_v5.pdf` (SHA-256 `c2406ef8a6a5ede3a7bac9b577254aea5d5f07f6c9ba54a2678db9ca7c32c8ef`) — **Pending Bitcoin confirmation — submitted 2026-12-23 01:35 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25548483
- **GitHub:** https://github.com/david44hello/papers_supporting_materials/tree/osserman-1990-conjecture-v5/osserman-1990-conjecture
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25548483`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/papers_supporting_materials/tree/osserman-1990-conjecture-v5/osserman-1990-conjecture`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/papers_supporting_materials`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpapers_supporting_materials (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_The_Osserman_1990_conjecture_is_fully_resolved_v5.pdf` and `Goel_The_Osserman_1990_conjecture_is_fully_resolved_v5.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
