# Parallelepipeds Uniquely Maximize the Isotropic Constant Among Zonotopes with Up to Two Extra Generators

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-27)  
**Permanent record:** https://mathpreprints.org/JXWRK.BWFMS  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25687099  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25687098

## Abstract

Among n-dimensional zonotopes with at most n+2 generators, the only local maximizers of the isotropic constant in the generator variables are parallelepipeds. We extend the reduction for n+1 generators by moving two generators together. Each step translates parallel chords and both endpoints simplify the configuration. At most 4^(n-1) maps to the unit cube suffice to express every normalized signed determinant of points in the zonotope as a weighted average of their image determinants, with the same maps and weights for all tuples. This gives a transport bound in terms of the isotropic constant. We also obtain sharp comparisons with the cube for random linear images, their polars about the Santaló point, and centroid bodies. The reduction extends to sums of zonotopes joined along lines in a tree, with arbitrarily many directions in planar pieces.

## Contents

- `paper/zonotopes_two_extra_generators_v1.pdf`: the paper (v1, 10 pages).
- `paper/zonotopes_two_extra_generators_v1.tex`: its LaTeX source.
- `lean/`: placeholder folder (will hold the Lean proof of this paper when available).
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 13:20:22 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981840** (`2026-12-27 13:40:07 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
