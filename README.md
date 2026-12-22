# How much can a rank-two quantum walk remember?

Zirun Nie · Qiuzhen College, Tsinghua University · Version 1.0 · 18 December 2026

[Read the preprint](paper.pdf) · [Source](paper.tex) · [Lean proof and scope](lean/README.md) · [Integer checks](checks.txt) · [Citation](CITATION.cff)

## Graphs with rank-two average mixing

Which graphs have rank-two average mixing?

This is a quantitative follow-up to [Open Quantum Problems A57](https://openquantumproblems.com/p/A57) and [Coutinho and Guo, published Problem 4.1](https://doi.org/10.1515/spma-2024-0025). The original finiteness question already has negative answers by [Bowei Liu](https://doi.org/10.5281/zenodo.24995075) and [Jaime Nistal](https://github.com/n1stal/conjecture-lab/blob/eebcfdab4e76113bfa763c7e354c2314f2d5df1b/research/2026-12-09-quantum/rank-two-average-mixing/PROOF.md). A [December 14 construction](https://github.com/sparklesviii23/solved-conjectures/blob/79b270aeb5a2885c9676989e576f99373b3fab9a/results/graph-theory/coutinho-guo-2024-open-problem-4-1/paper.tex) has overlap tending to zero. [Brett Kuprel](https://github.com/Kuprel/oqm-a57/tree/b4097afc161076627dab81bcf77303238e5efa63) gives a walk-count test.

For a continuous-time adjacency walk with exactly two strong cospectrality classes, the two different starting distributions have total variation distance η = tr M − 1. Over connected graphs with these two classes, liminf nη ≥ 100/3 − 5√2 π > 11.11. In bipartite graphs the bound is 800/3 − 165π/(2√2) > 83.39. For unequal class sizes the lower bound improves to order n^(−1/3). For any prescribed sequence 4^(−r) ≤ u(r) ≤ 1 we construct pairs of connected graphs of orders 128·4^r and 256·4^r for all r ≥ 45. The former are nonbipartite and the latter bipartite. Their common distance is Θ(u(r)) with absolute constants. This includes every power n^(−γ) for 0 ≤ γ ≤ 1. There are also positive limiting distances.

How nearly disjoint can these rows be? For their overlap 1 − η, we prove liminf n(1 − η) ≥ 200 − 40π, or 1600 − 330π for bipartite graphs. Unequal classes again give a lower bound of order n^(−1/3). For r ≥ 64, a second pair of graphs on the same orders realizes 1 − η = Θ(u(r)) with absolute factors. The two families reach inverse order at opposite ends of the interval. A switch in a Walsh recurrence separates the spectrum from its negative. Adding a bounded set of offsets encodes a seed coefficient in the discriminant modulo 128.

[The November 27 note by Codex, corresponding author G. Jiang](https://github.com/xiujiang4/theoretical-physics-notes/tree/3872933004592628053cce94fef16f680885b262) gives the singular bipartite classification, finite two-layer examples, a profile bound and a larger census. We give a different proof of that classification and use it to derive restrictions on class sizes. Both class sizes in the two-class case are multiples of four above order six and multiples of eight in the bipartite case above order eight. The general simple-spectrum case with more than two rows is open here.

## 秩二量子游走的起点信息

连续时间量子游走的平均混合矩阵只有两种行时，两种起点对应的长期分布相差多少？用二次共轭对的整数间距证明总变差距离的渐近下界，两类大小相等时得到 liminf nη ≥ 100/3 − 5√2 π，二分图中常数提高到 83.39 以上，大小不等时下界提高到 n 的负三分之一次方量级。对指定的两列图阶数，介于倒数阶和常数阶之间的任意目标尺度都能达到常数倍精度。对重叠量 1 − η，我们从另一端给出同阶下界，又用一对新图实现逐项指定的重叠尺度。文中还利用已有的奇异二分图分类推导两类起点的顶点数须满足的整除条件。查询词包括强余谱顶点、平均混合矩阵的秩与迹、量子行走和起点辨别。

## Reproduction

Run the following in the repository root with Python 3.10 or later. Only the standard library is needed.

```
python verify_walk.py
python marker.py
python overlap.py
python small_graphs.py
```

[verify_walk.py](verify_walk.py) compares direct transforms of the connection sets with the recurrence up to 1,048,576 frequencies. It checks every root signature, the exact counts for the limit calculation and the failed example at r = 6, k = 2. [marker.py](marker.py) builds the 282,807 extra offsets at r = 44 and k = 22 and checks the residue on all 2^26 relevant frequency choices via two smaller transforms. [overlap.py](overlap.py) checks the eight-bit labels on 522,753 offsets, compares the diagonal transforms and samples the ranks of the polar forms. [small_graphs.py](small_graphs.py) obtains the rank by exact integer elimination on the symmetric commutant and classifies the connected bipartite examples through order eight. The [record](checks.txt) contains all four outputs. Decimal means illustrate the results. No numerical eigenvalue threshold enters a rank decision.

The Lean 4.19.0 [verification report](lean/verification.txt) covers 48 statements. It includes signature injectivity for r ≥ 2k + 3 and the bounded-offset injectivity argument under its truncation, size and residue hypotheses. It also decodes the words in the overlap construction given equal coupling magnitudes, the marker congruences and a common shift divisible by four. The offset realization, graph interpretation, structural restrictions, lattice bound and asymptotics have paper proofs. To typeset the paper, run XeLaTeX three times with Times New Roman and TeX Gyre Termes Math available.

## Citation

Zirun Nie (2026). *How much can a rank-two quantum walk remember?* Version 1.0. https://github.com/GhoulRabbit/rank-two-quantum-walks/tree/v1.0

Astra, an AI assistant from OpenAI, selected the question, found the constructions and proofs, compared the literature, drafted the manuscript and implemented and ran the checks. This is a research preprint.
