# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Erdős’s two-sided bounds for the number of block-size sequences

## Original statement

    Do there exist absolute real constants $c,C>0$ such that the following bounds on the number $F(n)$ of block-compatible sequences hold for all sufficiently large integers $n$?
    $$\exp(c\sqrt n\log n)<F(n)<\exp(C\sqrt n\log n).$$

## Source or original work

    Paul Erdős, On the combinatorial problems which I would most like to see solved. Combinatorica 1 (1981), 25–42. Section VI, printed page 35, item 2, equation (1).

## Definitions and assumptions

    A block-compatible sequence is a sorted list of block sizes realized by a pairwise balanced design on $n$ points. Blocks have size between $2$ and $n$ inclusive, and every pair of distinct points occurs in exactly one block. The list retains multiplicities. The logarithm is natural.

## Source attribution

Authors: Paul Erdős

Location: Section VI, item 2, equation (1) and the next sentence comparing the two bounds, printed page 35, archive PDF page 12.

Erdős posed the two bounds and stated the upper bound. Alon proved both in his manuscript. Jingxuan Ding and Collin Yuanjie Ren supplied fixed Lean proofs of the lower and upper bounds respectively.

Previous manuscript commit: `99be62413b4e9789d9f0317dca3c936c65e34b26`

## 中文题名

埃尔德什关于块大小序列数量的双边界问题

## 中文题面

是否存在绝对实常数 $c,C>0$，使得对所有充分大的整数 $n$，$n$ 点上可实现的块大小序列数量 $F(n)$ 满足以下双边界？
$$\exp(c\sqrt n\log n)<F(n)<\exp(C\sqrt n\log n).$$

## 中文假设

成对平衡设计的每个块大小介于 $2$ 和 $n$ 之间，包含两个端点。每对不同的点恰好同时属于一个块。若一个排序后的块大小序列能由某个这样的设计实现，就称它可实现。序列保留大小的重数，$\log$ 为自然对数。

## 中文来源说明

保罗·埃尔德什，《我最希望看到解决的组合数学问题》，Combinatorica 第 1 卷（1981），第 25–42 页。第 VI 节，印刷第 35 页，第 2 项式（1）。

## Mathematical value

The two bounds determine the growth order of the number of realizable size sequences.

## 中文价值说明

双边界共同确定可实现块大小序列数的增长阶。
