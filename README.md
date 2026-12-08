# The Holroyd–Talbot bound for spiders with three- and four-edge arms

**thriller1982** · [ORCID 0009-0005-9968-512X](https://orcid.org/0009-0005-9968-512X)

Let $T_{p,q}$ have $p\ge1$ three-edge arms and $q\ge1$ four-edge arms, with one common centre and otherwise distinct vertices. The minimum size of a maximal independent set is $p+q+1$. For every $1\le r\le\lfloor(p+q+1)/2\rfloor$, every pairwise intersecting family of independent $r$-sets is at most the star at **any fixed three-edge-arm leaf**. That star attains the bound.

研究对象同时有三边臂与四边臂。结论覆盖完整的非严格 Holroyd–Talbot 秩区间；不分类达到等号的全部相交族，也不处理任意蜘蛛树或区间外的秩。

- [English paper](paper/paper-en.pdf) · [中文论文](paper/paper-zh.pdf) · [完整证明](PROOF.md)
- [Literature audit / 文献查新](LITERATURE-AUDIT.md) · [Review / 审查](REVIEW.md) · [Build results / 验收](BUILD-RESULTS.md)

**Cite v1.0.0 / 引用：** [Zenodo DOI 10.5281/zenodo.24989041](https://doi.org/10.5281/zenodo.24989041) · [GitHub Release](https://github.com/thriller1982/holroyd-talbot-mixed-3-4/releases/tag/v1.0.0). The release ZIP is immutable; only the citation files on main were updated after publication.

## Proof structure and scope

Shortening a four-edge arm gives a rank-preserving three-edge-arm branch and a rank-reducing two-edge-arm branch. Both preserve the same designated leaf. In the mixed two/three-edge base, the same label represents a left endpoint in the unrooted part and a middle vertex in the rooted part. One weight counts both kinds of completion; the Pascal increment from a new complete pair compensates exactly when the rooted contribution drops. At $(p,q,r)=(3,4,4)$ the full leaf stars tie at $1555$, though their two centre-state contributions differ.

The shortening specializes established leaf-edge compression, the maximum-star ordering is due to Hurlbert–Kamat, and Nagy's paired-set bound contains the one used here. The detailed attributions and index limits are in the literature audit. The [uniform depth-three](https://doi.org/10.5281/zenodo.24973987) and [uniform depth-four](https://doi.org/10.5281/zenodo.24979257) projects are precedents, not a proof of the mixed case.

## Exact graph statement

```lean
theorem Mixed.graph_holroydTalbot {p q r : Nat} (_hp : 1 ≤ p) (_hq : 1 ≤ q) (hr : 1 ≤ r)
    (hb : r ≤ (p+q+1)/2) (F : List (Mixed.VertexSet p 0 q)) (hF : F.Nodup)
    (hind : ∀ A ∈ F, Mixed.IndependentSet A ∧ Mixed.vertexCard A = r)
    (hint : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → ∃ v, A v ∧ B v) (j : Fin p) :
    F.length ≤ (Mixed.vertexStar r (.t3 j) : List (Mixed.VertexSet p 0 q)).length
```

[GraphModel.lean](Mixed/GraphModel.lean) encodes and decodes actual subsets with the declared edges and correct graph rank. [Shortening.lean](Mixed/Shortening.lean) verifies the spider specialization of the two star recurrences. The paired rectangle construction is reused under MIT from the uniform work.

## Reproduce

On Windows with PowerShell 7, Lean 4.14.0, and Node.js:

```powershell
.\verify.ps1 -LeanBootstrap $pathToLeanBootstrap
```

The bootstrap should expose Lean 4.14.0 on PATH. The verification creates a fresh build directory, uses single-process `--trust=0 -j1 -M256`, audits logical dependencies and checks kernel controls and independent raw-graph enumeration. No Mathlib is used. See [SHA256SUMS.txt](SHA256SUMS.txt) for file-integrity checks.

Code is [MIT](LICENSE); papers and documentation are [CC BY 4.0](LICENSE-DOCS.md).

