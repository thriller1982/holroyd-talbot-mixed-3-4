# Literature audit / 文献查新

**检索日期：2026-12-08。** 对照对象：本项目 `PROOF.md` 所述 $T_{p,q}$，其中 $p,q\ge1$，边长 3 和 4 的臂分别有 $p,q$ 条，以 $z$ 指定任意一条 3 臂的叶。令 $m=p+q$，最小极大独立集大小 $\mu(T_{p,q})=m+1$。所比较的命题是：对于全部整数 $1\le r\le\lfloor(m+1)/2\rfloor$，每个两两相交的独立 $r$-集族的大小不超过 $z$ 星族，后者达到最大。这里比较所有相交族，不只比较不同的星族；不主张严格唯一性，不主张超出上述秩域，也不主张任意蜘蛛均已解决。这里 $\mu=m+1$ 可直接核对：含根的独立支配集每臂至少取一顶点，取根加上各臂第三个顶点即可达到 $m+1$；不含根时每条 3 臂至少要取一个，而每条 4 臂的第一、第四个顶点无法由同一个臂内顶点支配，所以至少取 $p+2q\ge m+1$。

**查新结论。** 在本次可检索的公开文献与形式化索引内，未发现一项已有结果覆盖上述整个混合类和完整秩域，也未发现覆盖同一结论的公开 Lean 4 形式化。固定 3 臂叶是最大星心、低秩范围、路径边界情形、叶边压缩的基本模式和配对匹配的分层极值已见于文献，均不得宣称为新的。独立贡献候选是：保持固定 3 臂叶和秩条件的缩臂归约，加上混合 2/3 臂底图中同时处理含根、不含根情形的加权投影。查新不是绝对优先权证明；本文件核对命题和来源，不证明本地 Lean 构建已经通过。

## 原文边界

| 原始来源 | 已有结论与本项目边界 |
| --- | --- |
| Holroyd–Talbot (2005), [Graphs with the Erdős–Ko–Rado property](https://doi.org/10.1016/j.disc.2004.08.028), [公开原稿](https://arxiv.org/abs/math/0307073) | 用最小极大独立集大小 $\mu$ 给出非严格 $2r\le\mu$ 与严格 $2r<\mu$ 两项断言。本项目仅用非严格项。$r=1$ 平凡；其一般 $r=2$ 结果已覆盖本项目对应秩。两臂 $p=q=1$ 为 $P_8$，在本项目秩域只有 $r=1$，不产生新情形。 |
| Holroyd–Spencer–Talbot (2005), [Compression and Erdős–Ko–Rado graphs](https://doi.org/10.1016/j.disc.2004.08.041), [早期 Holroyd–Talbot 原稿 Lemmas 7–8](https://arxiv.org/abs/math/0307072) | 边收缩先分为保留像、重复收缩的公共迹和两类异常来源；路径为其中已处理对象。对叶边 $e=\{\ell,v\}$，把收缩点标为 $v$，则 $G/e=G-\ell$。若 $v$ 的唯一另一邻点是 $u$，只有含 $\ell,u$ 的一类异常能出现；重复像的迹本来避开 $u$，异常来源删去 $\ell$ 的迹则含 $u$。草稿 (1) 把这两类迹合入 $G-\{\ell,v\}$ 的同一降秩相交族。两重复迹可比较异侧原像；两异常迹共享 $u$；跨类可比较重复迹的 $v$ 侧原像和异常原像，从而相交落在迹上。这是已知分解的专门化及重新合并，并非全新的通用压缩法。 |
| Feghali–Johnson–Thomas (2018), [Erdős–Ko–Rado theorems for a family of trees](https://arxiv.org/abs/1506.07741) | Lemma 3.1 的叶删除星分拆（原文亦注明较早 Hurlbert–Kamat 证明），在固定星心保留于删闭邻域图时，正是草稿 (2)。其深度 2 结果与存在一条长度 1 的臂的 elongated claw 结果，并未覆盖没有长度 1 的目标 3/4 混合蜘蛛或没有长度 1 的 2/3 底图；分类时“长度”按边计。 |
| Feghali–Hurlbert–Kamat (2020), [An Erdős–Ko–Rado theorem for unions of length 2 paths](https://doi.org/10.1016/j.disc.2020.112121) | 顶点不交的 $nP_3$ 在 $r\le n/2$ 的结论。目标蜘蛛删根后为 $pP_3\sqcup qP_4$，底图删根后为若干 $P_3$ 和 $P_2$，且原命题须包含有根集合以及两种根状态之间的相交条件。不能用该结论直接代替。 |
| Hurlbert–Kamat (2022), [On intersecting families of independent sets in trees](https://doi.org/10.1016/j.dam.2022.06.028), [作者保存的正式版 §2](https://glennhurlbert.github.io/Papers/IFISTpub.pdf#page=3) | Theorems 2.1–2.2 将非叶星与叶星比较，Theorem 2.3 给出叶星的完整排序（至 $\alpha$）：奇臂优于偶臂、奇臂内部短优先、偶臂内部长优先。同长叶由对称性等大。因此混合 3/4 中任意固定 3 臂叶取得所有星族中最大的大小，早已知道。但前人排序没有给出任意非星相交族也不超过该星族的结论。 |
| Frankl–Hurlbert (2024), [On the Holroyd–Talbot conjecture for sparse graphs](https://doi.org/10.1016/j.disc.2023.113742), [原文 Theorem 7](https://arxiv.org/html/2207.01661#S2) | 单分叉点蜘蛛的充分条件 $r\le\sqrt{N\ln 2}-(\ln 2)/2$，这里 $N=1+3p+4q$ 为图的顶点数。此处使用原论文 Theorem 7 的公式；综述 Theorem 29 对减项另加了平方根，不以其转述替代原式。覆盖相当一部分题内低秩，但不是完整域；例如 $p=8,q=1,r=5$，这里 $2r=m+1$ 而树界约为 $4.137$。 |
| Nagy, 2024 预印本（2025 正式版）, [An Erdős–Ko–Rado type theorem for subgraphs of perfect matchings](https://arxiv.org/html/2407.17455#S2), [DOI](https://doi.org/10.1016/j.disc.2025.114560)；Fuentes–Kamat, [相关配对端点定理](https://arxiv.org/html/2407.12289#S2), [正式版 DOI](https://doi.org/10.1016/j.disc.2025.114460) | Nagy Theorem 4 已对任取 $d$ 个整对和 $s$ 个单端点的固定型族给出 EKR，上限秩条件为 $1\le 2d+s\le n$（n 为配对数）；比草稿 (4) 用到的 $n\ge2(2d+s)-1$ 更强。Fuentes–Kamat Theorem 2 则在 $d,s\ge1, n\ge2(d+s)$ 给出同型结果，亦覆盖草稿的混合型条件。独立写出所需圆圈证明并不改变此前边界；新意不应归于 (4)。 |
| Hurlbert, [A Survey of the Holroyd–Talbot Conjecture, arXiv:2501.16144v4 §6 Problem 1(d)](https://arxiv.org/html/2501.16144v4#S6), [出版目录](https://doi.org/10.1007/978-3-032-18810-6_10) | 分别讨论蜘蛛类的 EKR 性质和均匀蜘蛛与相应路径并类的关系。混合 3/4 项目是对前者的受限情形，不是对任意蜘蛛假设的完整回答，也不解决后者。 |
| 既有均匀序列工作：[depth3](https://doi.org/10.5281/zenodo.24973987)、[depth4](https://doi.org/10.5281/zenodo.24979257) | 分别考察全 3 臂、全 4 臂；均不包含 $p,q\ge1$ 的对象。从均匀情形不能直接推出混合结果。 |

## 近两年论文与索引复核

- arXiv 和公开网页按题名、关键词及上表原文参考文献交叉追踪，查询组合包括 `"Holroyd-Talbot" "spider" "mixed"`、`"Holroyd-Talbot" spider "length 3" "length 4"`、`intersecting independent sets heterogeneous spiders`、`elongated claws length 3 length 4 EKR` 与对应 `Lean`、`Palomar` 变体。[Gunderson–Meagher–Morris–Pantangi, arXiv:2511.18785](https://arxiv.org/html/2511.18785) 的较强结论确实解决深度 2 爪，不能延伸解读为深度 3/4。另查 [Iľkovič–Yan, arXiv:2601.16953](https://arxiv.org/abs/2601.16953) 的完美树星心结果，与此混合类不重合。
- [OpenAlex](https://api.openalex.org/works?search=Holroyd%20Talbot%20spider)：宽关键词返回 18 条，混合关键词 `Holroyd Talbot mixed spider` 返回 3 条，均属误匹配；按 `cites:W2542341248` 与 `cites:W4387511575` 并限制 2025-01-01 起向后追踪，分别返回 2、3 条。除综述和完美树论文外，只见 [受限序列相交](https://arxiv.org/abs/2512.17544) 和 [图中的路径 EKR（相交对象是路径）](https://arxiv.org/abs/2504.05406)，非此类。索引可能漏收预印本和引用。
- [zbMATH Open](https://api.zbmath.org/v1/document/_search?search_string=Holroyd%20Talbot%20spider) 可检到 Hurlbert–Kamat 2022 等元数据；部分摘要与参考文献受许可遮挡，以可达论文原文补校。[Google Scholar](https://scholar.google.com/scholar?q=Holroyd+Talbot+mixed+spider+independent+sets) 直达页返回 200 但未提供可提取结果列表；并非 Scholar 零结果，不作为排除证据。
- GitHub 匿名仓库搜索：[`holroyd-talbot-mixed-3-4`](https://api.github.com/search/repositories?q=holroyd-talbot-mixed-3-4) 为零；[`Holroyd-Talbot Lean`](https://api.github.com/search/repositories?q=Holroyd-Talbot+Lean) 返回同作者两个均匀仓库。不能排除未入库、以泛化定理命名的文件或私有仓库。[Palomar 公共结果检索](https://data.palomar-registry.org/api/v1/results?q=holroyd-talbot-mixed-3-4) 对项目名和 `Holroyd-Talbot` 均返回空 `entries`（索引修订号 2273）。不能把搜索空结果当作无形式化的证明。

## 论文建议表述

We prove the non-strict Holroyd–Talbot bound for spiders whose arm lengths are 3 and 4, with both lengths present, throughout the conjectured rank range. A star centered at any fixed 3-arm leaf attains the bound. The maximum-star ordering and matching EKR estimate are previous results. The proof reduces the problem to a mixed 2/3-arm base and uses a joint weighted projection for sets containing, and not containing, the center.

草稿中固定星心缩臂与底图证明应明确写出两个重要要求：降秩分支保留原星心，且长臂数量条件在分支中保持；底图的权重把两种根状态合并到同一套投影，移动后若在 $k=r-1$ 时失去根态贡献，非根态的 Pascal 型增量会补回。请勿把该步骤描述成分别最大化两种星族再把上界相加，也不要把匹配结果归作首创。仅当审计模块、清洁编译和负向对照实测通过后，论文才能写实际验证的精确定理签名与版本。

