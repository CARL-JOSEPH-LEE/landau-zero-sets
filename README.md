# 平面朗道特征函数的公共零点

**只在一段曲线上测量波函数，能否唯一确定它？**

在最低朗道能级上，甚至不用一整段曲线。一列互不相同、趋向同一点的观测点就够了。在高能级上，即使测遍一整条圆，也可能漏掉一个非零的态。

哪些曲线会让观测失效？本文证明，**只要零点在平面内有聚点，所有非孤立零点就恰好组成有限条同心圆，余下的零点也只有有限个。**

**Hexagon 英文预印本**　[Common Zeros of Planar Landau Eigenfunctions](https://hexagonmath.org/2612.11730v1)

[Zhongshu Li](https://hexagonmath.org/users/user_abbd0e08-0f77-45cf-b74a-f015d55821b1) · 2612.11730v1 · [阅读 PDF（10 页）](https://hexagonmath.org/pdf/2612.11730v1) · [下载 LaTeX 源码](https://hexagonmath.org/src/2612.11730v1) · [BibTeX](https://hexagonmath.org/api/bibtex/2612.11730v1) · [引用信息](CITATION.cff)

[仓库版 PDF](manuscript/main.pdf) · [论文源码](manuscript/main.tex) · [原问题，第 1212 页](https://ems.press/content/serial-article-files/33894#page=10) · [原始形式化证明](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/2256b64d1c6475185586228de0d05ad99de99207/lean/Conjectures/PaperProblems/LandauCommonZeroRigidity.lean#L19-L40)

## 一条圆和两个态

从零开始编号。在第 $q$ 个朗道能级上，设 $n$ 个线性无关的特征函数存在一列相异的公共零点，趋向平面内一点。若所有公共零点中恰好包含 $s$ 条完整的圆，则

$$
s\ge 1,\qquad n+s\le q+1.
$$

以 $q=2$、磁场强度 $b=2$ 为例。用整函数 $F$ 标记对应的态，记 $t=|z|^2$。下表中的零点属于波函数，不能直接从 $F$ 本身的零点读出。

| 整函数输入 | 波函数的公共零点 | 独立态数 $n$ | 圆数 $s$ |
| --- | --- | ---: | ---: |
| $z^2$ | 两条圆，$t=2-\sqrt{2}$ 或 $t=2+\sqrt{2}$ | 1 | 2 |
| $z$ 和 $z^4$ | 一条圆 $t=2$，另有孤立的原点 | 2 | 1 |

这两行都达到上界。第二行还说明，定理里的有限例外点确实可能出现。一般情形下，把圆心平移到原点并消去相应的指数因子后，所有输入都变成多项式。

## 原问题究竟问了什么

Behrndt、Holzmann、Lotoreichik 和 Raikov 在《谱理论杂志》[第 12 卷的论文](https://doi.org/10.4171/JST/422)中研究了沿一条光滑简单闭曲线 $\Gamma$ 的相互作用。他们在评注 3.5 中问，给定曲线上非负、非零的权重 $\upsilon\in L^p$（$p>1$），第 $q$ 个朗道能级中满足下式的态是否只能张成有限维空间？

$$
\int_\Gamma |u|^2\,\upsilon\,\mathrm ds=0.
$$

当权重处处有正下界时，前人已能借助曲线内部的[磁性狄利克雷问题](https://arxiv.org/pdf/1812.09145#page=21)证明有限维。原作者还给出了[预先指定一条圆时的精确判据](https://ems.press/content/serial-article-files/33894#page=26)。困难在于权重可以在大片曲线上消失，剩下的支集甚至不必包含任何开弧。

**答案是肯定的，维数至多为 $q$。** 更进一步，若这个维数为 $n>0$，权重对应的测度只能支撑在至多 $q+1-n$ 条同心圆上。权重具有全支集时，整条曲线只能是一条圆。只有部分支集时，几何限制只作用于支集。

这里的上界针对压缩算子的核。结合原论文[定理 3.1](https://ems.press/content/serial-article-files/33894#page=9)，可以推出扰动后哈密顿量在该能级的特征空间也有限维。后者可能多出有限个维度。

## 为什么只能是圆

1. **先回答维数问题。** 去掉不为零的高斯因子，消失条件就是一个最高阶系数为一的微分方程。若整函数的前 $q$ 个泰勒系数都为零，比较各项在聚点处的消失阶，就能排除非零解。
2. **再从一列点中找出曲线。** 把 $\bar z$ 暂时看成独立变量 $w$。原方程与反射方程有公共解析分支。利用分支的对称函数提取代数曲线。这一步与 [Balk 和 Zuev 总结的经典多解析函数理论](https://doi.org/10.1070/RM1970v025n05ABEH003796)有关。单有代数性，仍然排除不了椭圆。
3. **利用朗道方程的特殊结构。** 所有系数都来自同一个整函数的导数。对多项式除法的余式求导，再把从零阶开始的 $2q$ 个导数同时归一化，可以证明重标度后的极限多项式只有一个根（不计重数）。反射对称性把曲线限制到圆或直线，高斯平方可积性再排除直线。
4. **把圆数与维数放在一起算。** 每一条圆都筛掉一部分泰勒模式。保留下来的模式对应一族线性无关的多项式，它们有共同的根。数出这些根，就得到联合上界。另用结式排除无穷多个孤立零点逃向无穷远的可能。

## 论文与形式化证明对照

[最早公开的社区版本](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/2256b64d1c6475185586228de0d05ad99de99207)给出几何主定理及其证明。本仓库保留了这 19 个文件的原始字节，另补充泰勒唯一性、带权限制、特征函数表述、多圆判据和具体算例。下表按论文中的结论定位到固定提交的源码行。

| 数学结论 | 证明位置 |
| --- | --- |
| 平面朗道特征函数的公共零点 | [线性表示](https://github.com/CARL-JOSEPH-LEE/landau-zero-sets/blob/3ec93abe1ceba82c1748fefc117af776d7a58db8/Paper/States.lean#L15-L31) · [公共零点](https://github.com/CARL-JOSEPH-LEE/landau-zero-sets/blob/3ec93abe1ceba82c1748fefc117af776d7a58db8/Paper/States.lean#L35-L59) |
| 带权限制 | [支集刻画](https://github.com/CARL-JOSEPH-LEE/landau-zero-sets/blob/3ec93abe1ceba82c1748fefc117af776d7a58db8/Paper/Restriction.lean#L47-L76) · [维数界](https://github.com/CARL-JOSEPH-LEE/landau-zero-sets/blob/3ec93abe1ceba82c1748fefc117af776d7a58db8/Paper/Restriction.lean#L78-L89) · [支集几何](https://github.com/CARL-JOSEPH-LEE/landau-zero-sets/blob/3ec93abe1ceba82c1748fefc117af776d7a58db8/Paper/Restriction.lean#L92-L124) |
| 公共零点主定理 | [完整陈述](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/2256b64d1c6475185586228de0d05ad99de99207/lean/Conjectures/PaperProblems/LandauCommonZeroRigidity.lean#L19-L40) · [证明汇总](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/2256b64d1c6475185586228de0d05ad99de99207/lean/Conjectures/PaperProblems/LandauCommonZeroRigidity/LandauLimit/Rigidity.lean#L14-L33) |
| 泰勒唯一性 | [消失阶](https://github.com/CARL-JOSEPH-LEE/landau-zero-sets/blob/3ec93abe1ceba82c1748fefc117af776d7a58db8/Paper/Bound.lean#L46-L90) · [泰勒映射](https://github.com/CARL-JOSEPH-LEE/landau-zero-sets/blob/3ec93abe1ceba82c1748fefc117af776d7a58db8/Paper/Bound.lean#L128-L144) · [代入朗道方程](https://github.com/CARL-JOSEPH-LEE/landau-zero-sets/blob/3ec93abe1ceba82c1748fefc117af776d7a58db8/Paper/Bound.lean#L168-L178) |
| 局部公共分支 | [最低次项](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/2256b64d1c6475185586228de0d05ad99de99207/lean/Conjectures/PaperProblems/LandauCommonZeroRigidity/LDGerm/LDGerm.lean#L351-L360) · [公共分支](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/2256b64d1c6475185586228de0d05ad99de99207/lean/Conjectures/PaperProblems/LandauCommonZeroRigidity/LDGerm/LDGerm.lean#L497-L531) |
| 代数曲线分量 | [粘合](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/2256b64d1c6475185586228de0d05ad99de99207/lean/Conjectures/PaperProblems/LandauCommonZeroRigidity/LDGrowth/GluedBranches.lean#L1142-L1162) · [反射](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/2256b64d1c6475185586228de0d05ad99de99207/lean/Conjectures/PaperProblems/LandauCommonZeroRigidity/LDReflect/Reflection.lean#L258-L278) · [整除](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/2256b64d1c6475185586228de0d05ad99de99207/lean/Conjectures/PaperProblems/LandauCommonZeroRigidity/LDImplicit/Implicit.lean#L232-L242) |
| 极限根的唯一性 | [极限导数](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/2256b64d1c6475185586228de0d05ad99de99207/lean/Conjectures/PaperProblems/LandauCommonZeroRigidity/LandauLimit/Jet.lean#L366-L390) · [重标度](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/2256b64d1c6475185586228de0d05ad99de99207/lean/Conjectures/PaperProblems/LandauCommonZeroRigidity/LandauLimit/Jet.lean#L464-L483) · [首项](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/2256b64d1c6475185586228de0d05ad99de99207/lean/Conjectures/PaperProblems/LandauCommonZeroRigidity/LandauLimit/Collapse.lean#L48-L77) |
| 圆与直线二择一 | [二择一](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/2256b64d1c6475185586228de0d05ad99de99207/lean/Conjectures/PaperProblems/LandauCommonZeroRigidity/LDReflect/Dichotomy.lean#L86-L98) · [根的估计](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/2256b64d1c6475185586228de0d05ad99de99207/lean/Conjectures/PaperProblems/LandauCommonZeroRigidity/LDRegular/Regular.lean#L149-L155) · [系数估计](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/2256b64d1c6475185586228de0d05ad99de99207/lean/Conjectures/PaperProblems/LandauCommonZeroRigidity/LDRegular/Regular.lean#L231-L244) · [圆](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/2256b64d1c6475185586228de0d05ad99de99207/lean/Conjectures/PaperProblems/LandauCommonZeroRigidity/LDShape/Shape.lean#L210-L223) · [汇总](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/2256b64d1c6475185586228de0d05ad99de99207/lean/Conjectures/PaperProblems/LandauCommonZeroRigidity/LandauLimit/Circle.lean#L18-L49) |
| 排除直线 | [常微分方程](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/2256b64d1c6475185586228de0d05ad99de99207/lean/Conjectures/PaperProblems/LandauCommonZeroRigidity/LDLine/LDLine.lean#L160-L189) · [衰减](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/2256b64d1c6475185586228de0d05ad99de99207/lean/Conjectures/PaperProblems/LandauCommonZeroRigidity/LDLine/LDLine.lean#L360-L377) · [排除直线](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/2256b64d1c6475185586228de0d05ad99de99207/lean/Conjectures/PaperProblems/LandauCommonZeroRigidity/LDLine/LDLine.lean#L445-L456) |
| 圆上的模式判据 | [圆上延拓](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/2256b64d1c6475185586228de0d05ad99de99207/lean/Conjectures/PaperProblems/LandauCommonZeroRigidity/LDPoly/Poly.lean#L93-L102) · [模式展开](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/2256b64d1c6475185586228de0d05ad99de99207/lean/Conjectures/PaperProblems/LandauCommonZeroRigidity/LDPoly/Poly.lean#L223-L232) · [多圆充要条件](https://github.com/CARL-JOSEPH-LEE/landau-zero-sets/blob/3ec93abe1ceba82c1748fefc117af776d7a58db8/Paper/Modes.lean#L13-L35) |
| 例外点有限性 | [结式消元](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/2256b64d1c6475185586228de0d05ad99de99207/lean/Conjectures/PaperProblems/LandauCommonZeroRigidity/LDPoly/Poly.lean#L432-L455) · [有限半径](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/2256b64d1c6475185586228de0d05ad99de99207/lean/Conjectures/PaperProblems/LandauCommonZeroRigidity/LDPoly/Poly.lean#L506-L541) · [零点分解](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/2256b64d1c6475185586228de0d05ad99de99207/lean/Conjectures/PaperProblems/LandauCommonZeroRigidity/LDPoly/Poly.lean#L568-L598) |
| 维数与圆数的联合界 | [公共圆](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/2256b64d1c6475185586228de0d05ad99de99207/lean/Conjectures/PaperProblems/LandauCommonZeroRigidity/LandauLimit/Common.lean#L31-L53) · [秩估计](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/2256b64d1c6475185586228de0d05ad99de99207/lean/Conjectures/PaperProblems/LandauCommonZeroRigidity/LDConstraints/Tradeoff.lean#L42-L87) · [模式数](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/2256b64d1c6475185586228de0d05ad99de99207/lean/Conjectures/PaperProblems/LandauCommonZeroRigidity/LDConstraints/Tradeoff.lean#L92-L106) · [联合界](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/2256b64d1c6475185586228de0d05ad99de99207/lean/Conjectures/PaperProblems/LandauCommonZeroRigidity/LDConstraints/Tradeoff.lean#L145-L170) |
| 第二激发能级的例子 | [二次因子](https://github.com/CARL-JOSEPH-LEE/landau-zero-sets/blob/3ec93abe1ceba82c1748fefc117af776d7a58db8/Paper/Modes.lean#L38-L43) · [单项式和圆心](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/2256b64d1c6475185586228de0d05ad99de99207/lean/Conjectures/PaperProblems/LandauCommonZeroRigidity/LDPoly/Poly.lean#L188-L205) |

**核验范围。** 特征函数采用论文公式（4）的整函数表示。带权算子采用[极化后的积分形式](https://github.com/CARL-JOSEPH-LEE/landau-zero-sets/blob/3ec93abe1ceba82c1748fefc117af776d7a58db8/Paper/Restriction.lean#L20-L45)，仅几何结论需要高斯可积性。自由朗道能级的谱表示、限制算子的有界性和扰动后的有限维增量使用已有分析结果，未在此重建谱理论。

## 本地复现

安装 [Lean 工具链管理器](https://github.com/leanprover/elan) 和 Git 后，依次运行以下命令。首次构建需要联网获取依赖和数学库缓存，无需社区账号或本地私有文件。

```sh
git clone https://github.com/CARL-JOSEPH-LEE/landau-zero-sets.git
cd landau-zero-sets
lake exe cache get
lake build
lake env lean Audit.lean
```

项目使用 Lean 4.36.0 和[固定版本的数学库](https://github.com/leanprover-community/mathlib4/commit/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)。[公理审计](https://github.com/CARL-JOSEPH-LEE/landau-zero-sets/blob/3ec93abe1ceba82c1748fefc117af776d7a58db8/Audit.lean#L1-L37)遍历 23 个本地证明模块中的 631 条定理声明，含私有及自动生成的声明。递归依赖仅涉及命题外延性、经典选择和商类型的可靠性。上游文件可能触发模块格式建议，不影响核验。论文可用 `tectonic manuscript/main.tex` 单独编译。

## 作者与致谢

[Zhongshu Li](https://orcid.org/0009-0000-8241-0182) · [我们的哥德巴赫社区](https://www.goldbach.tech/)

该预印本于 2026 年 12 月 30 日在 Hexagon 公开，采用 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) 许可。仓库代码采用 [Apache 2.0](LICENSE) 许可。引用 Lean 证明时请注明所用的提交哈希。

感谢社区提供公开验证与存档，感谢 Lean 和数学库的贡献者。研究、文献检索、证明形式化、写作及审稿广泛使用了 OpenAI Codex。

原始证明和配套代码的出处见[来源说明](NOTICE)。

## Palomar 核验版本

本分支将论文配套代码迁移到 Lean 模块系统。上文的历史链接、文件哈希及原样保留的说明均对应[迁移前的版本](https://github.com/CARL-JOSEPH-LEE/landau-zero-sets/tree/0176633404d68971b69b684512ab58dd23671c4a)。

核验范围见[独立命题](Challenge.lean)、[证明入口](Solution.lean)和[来源与范围说明](formalization.yaml)。命题文件按核验规范留空。证明入口单独导入已证明的模块，不导入命题文件。

```sh
lake exe cache get
lake build Challenge Solution
```
