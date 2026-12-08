# The Holroyd–Talbot bound for spiders with three- and four-edge arms

By thriller1982 (ORCID: 0009-0005-9968-512X).

This branch contains the Palomar verification project. With positive numbers p and q
of three- and four-edge arms, every intersecting family of independent sets of rank r
has size at most the full star at any fixed three-edge-arm leaf, throughout
1 ≤ r ≤ floor((p+q+1)/2). It does not assert uniqueness or cover arbitrary spiders.

The Challenge specifies the actual vertices and edges, independent sets, all
the original rank conditions and exact membership in the witnessed full star.
The Solution derives this witness from the proved counting bound. Only Init is used.

The [companion release](https://doi.org/10.5281/zenodo.24989041) contains the explanatory papers, literature audit,
Lean 4.14.0 proof and independent finite checks. The Palomar statement is
Mixed.full_leaf_star_bound in Solution.lean, with comparator.json.

The project on this branch is licensed under the [MIT License](LICENSE).

The short Challenge is the statement for comparison, not a proof import.
Only its single main statement has a placeholder; Solution is built
independently and provides the full proof with no placeholders.

The proof bounds every intersecting family, not just other stars. For
example, at p = 8, q = 1, r = 5, it covers the full conjectured rank
boundary, above the sparse-tree bound of Frankl and Hurlbert.
