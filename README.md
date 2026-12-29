# Parallelepipeds Uniquely Maximize the Isotropic Constant Among Zonotopes with Up to Two Extra Generators

Dave Goel

Copyright (C) Dave Goel 2026–now. The new Lean work and documentation are licensed under CC-BY-NC-SA-4.0. See [NOTICE](lean/NOTICE) for third-party work.

The [Lean formalization](lean/README.md) accompanies [version 1](https://doi.org/10.5281/zenodo.25687099). Among spanning lists in dimension n ≥ 1 with at most n + 2 generators, the cube bound is sharp. Equality characterizes parallelepipeds, and every other list has a strict improvement arbitrarily close to it.

The proof constructs one family of maps for the signed determinants of all n-tuples of points in the zonotope. It also covers attachments along lines, the transport estimate, random linear images and centroid bodies. This includes a proof of [Meyer and Reisner, Theorem 1](https://arxiv.org/pdf/math/0606305#page=3), used for reciprocal polar volumes at minimizing centers in Theorem 5.1. None of the main results needs an additional hypothesis from the literature.

## Repository contents

The [lean folder](lean/README.md) contains the source, the claim map and instructions for checking the proofs. Comparator matched the five selected statements, and all seven checker runs passed. The [reading instructions](lean/README.md#reading-and-checking) explain how to check the five statements.
