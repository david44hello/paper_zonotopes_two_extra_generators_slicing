<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All main theorems of the paper are proved using only Lean's three standard axioms, with no external results assumed.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | the proofs check inside Lean's kernel | passed |
| nanoda | an independent proof checker, run alongside Comparator | passed |
| Comparator | the five proved theorems match their stated Lean declarations in `RegistryChallenge.lean` | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_zonotopes_two_extra_generators_slicing/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 1 of the paper.

# Zonotopes with two extra generators

The five statements cover the three main theorem groups, the attachment proposition and the tree corollary. There are no assumed computer checks.

Each zonotope K is centered at the origin and each generator a contributes the segment [−a,a]. Write V(K) for its volume. Use uniform probability on K and compare with the side-one cube centered at the origin. Theorems 5.1 and 6.1 apply in dimension n ≥ 1 to the generator lists of Theorem 1.1 and the tree sums of Corollary 3.2, including their products and invertible linear images.

| Result | Scope |
| --- | --- |
| Theorem 1.1 and Corollary 1.2 | For n ≥ 1 and at most n + 2 spanning generators, 12ⁿ det(cov) / V(K)² is at most one, with equality exactly for parallelepipeds. Every other list admits strict improvements arbitrarily close at the same list length. One distribution on at most 4^(n−1) maps to the cube makes the mean output determinant equal to the signed input determinant divided by V(K) for every n-tuple in K. Identity covariance gives the rotated cube coupling and its cost and determinant bounds. |
| Proposition 3.1 and Corollary 3.2 | The span of a compact origin-symmetric base polytope and an attached space meet in a line and together span the ambient space. The line and the finite list of attached generators span the attached space. An attachment of p new dimensions with at most p + 2 directions outside the line reduces in at most 2p slides. In a plane the unrestricted bound is the number of directions outside the line minus one. In a full-dimensional sum over a finite rooted tree in dimension n ≥ 1, with a finite spanning list of generators in each positive-dimensional vertex space, each new space meets the span of all earlier spaces exactly in its parent line. At each vertex of dimension d, count child lines among the directions. Allow at most d + 2 directions at the root and at most d + 1 outside the parent line elsewhere. The resulting reduction uses at most 2(n−1) slides on each branch of the constructed slide tree. Exempting planar vertices from the direction counts still gives a finite slide tree. |
| Theorem 5.1 | Use one sample of N ≥ n independent uniform columns for a finite list of compact convex test sets, each in N-space with affine dimension at least n. Divide each signed minor, image volume and reciprocal Santaló-polar volume by V(K). The reciprocal uses the minimum polar volume over interior centers and is set to zero for images with empty interior. The cube maximizes the expectation of any finite continuous convex test of this vector that is nondecreasing in the volume coordinates when the minors are fixed. Finite strictly increasing convex tests of a single volume have equality exactly for parallelepipeds. |
| Theorem 6.1 | For norms determined by the law of the absolute value and satisfying the norm laws on continuous functions under uniform probability on every compact origin-symmetric convex body with interior, centroid support in direction u is the norm of the scalar product with u under uniform probability on K. The cube maximizes the centroid volume divided by V(K) and minimizes the volume of its polar about the origin multiplied by V(K). Both equality cases characterize parallelepipeds for strictly convex norms and for every finite p ≥ 1, including p = 1. The direct ratio for the maximum norm is always one. |

The [isotropic constant calculation](Zonotope/PrintedConstant.lean) also gives the bound 1/√12 in the paper’s units and the exact local maximum criterion on spanning lists of the same length.

The [proof of Meyer and Reisner's Theorem 1](Zonotope/ShadowTheorem.lean) establishes the shadow-system result used in Theorem 5.1. The proposition `Published.MeyerReisner` in [Inputs/Published.lean](Zonotope/Inputs/Published.lean) specifies bounded starting points and speeds, a unit direction and interior throughout a closed interval [l,r] with l < r. [Meyer and Reisner](https://doi.org/10.1112/S0025579300000061) consider single-valued speeds. The extension to coincident trajectories and lower-dimensional images is also proved here.

The random-image and centroid comparisons apply to the original lists and the stated tree sums, including the planar exceptions. The same conclusions hold for any positive-dimensional body with a finite reduction. The [proof guide](WHAT_TO_READ.md) gives the norm assumptions and explains the reductions.

## Reading and checking

The paper’s link is on the [front page of this repository](https://github.com/david44hello/paper_zonotopes_two_extra_generators_slicing).

[RegistryChallenge.lean](RegistryChallenge.lean) gives the definitions and five comparison statements. Its five proof placeholders belong to the specification only. [RegistrySolution.lean](RegistrySolution.lean) imports the proofs. [CLAIM_MAP.tsv](CLAIM_MAP.tsv) also lists supporting results outside this selection.

With Lean and Mathlib v4.37.1, run these commands from this folder.

```sh
lake build
lake env lean PrintAxioms.lean
bash scripts/check.sh
```

The last command checks the selected declarations for unexpected axioms and runs Comparator. A successful comparison prints `Your solution is okay!`. The compared statements include the product and linear-image rules and the squared Wasserstein bound. The library additionally proves the intermediate identities for minors and their strict comparison away from parallelepipeds for finite strictly convex tests on the whole minor space when N ≥ n.

Copyright (C) Dave Goel 2026–now. New work is licensed under CC-BY-NC-SA-4.0. [NOTICE](NOTICE) lists the adapted third-party sources and their licenses.
