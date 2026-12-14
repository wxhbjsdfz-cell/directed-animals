# 半平面有向格点动物的计数与边界吸附

**Half-plane directed animals and adsorption at a wall** · 2026-12-14

从原点出发，每一步向上一行，同时向右移动 $0$ 到 $k-1$ 格。所有点都要满足 $2i\le (k-1)j$。给定点数，有多少个不同的点集包含原点，且其中每个点都能沿集合内的有向路径到达？

这个问题在 $k=4$ 和 $k=6$ 时对应 OEIS 的两条猜想。下面的等式对**每个整数 $n\ge 0$** 成立，其中 $n$ 是实际点数减一。证明从点集的定义出发，适用于任意正偶数 $k$。

| 原题与存档 | 结论 | 中文论文 | 形式化证明与程序 |
|---|---|---|---|
| [A011791](https://oeis.org/A011791) · [猜想原文](https://github.com/oeis/oeisdata/blob/a127d46de33c653c365bc87c6eea87620fd4dba7/seq/A011/A011791.seq#L9) | A011791(n) = [A259757](https://oeis.org/A259757)(n+1) | [四步模型 PDF](OEIS-A011791/output/pdf/A011791-zh.pdf) | [独立目录](OEIS-A011791/) · [Lean](OEIS-A011791/formal/Result.lean) · [Python](OEIS-A011791/code/count.py) |
| [A011792](https://oeis.org/A011792) · [猜想原文](https://github.com/oeis/oeisdata/blob/a127d46de33c653c365bc87c6eea87620fd4dba7/seq/A011/A011792.seq#L14) | A011792(n) = [A295537](https://oeis.org/A295537)(n+1) | [六步模型 PDF](OEIS-A011792/output/pdf/A011792-zh.pdf) | [独立目录](OEIS-A011792/) · [Lean](OEIS-A011792/formal/Result.lean) · [Python](OEIS-A011792/code/count.py) |

[英文合稿 PDF](article/output/pdf/animals.pdf) · [LaTeX 源文件](article/paper/animals.tex) · [验证说明](VERIFICATION.md) · [Lean 总定理](formal/Wall.lean)

## 证明的关键

把点 $(i,j)$ 到边界的距离用整数 $h=(k-1)j-2i$ 表示。对偶数 $k$，相邻两层的距离坐标奇偶性相反。把 $h$ 限制在 $0,\ldots,L-1$，连起相距至多 $k-1$ 的异奇偶位置。用 $Z_L$ 表示这张图的独立集多项式，每个入选位置的权重为 $z=-x/(1+x)$。

1. 对下一层可选位置做容斥，得到计入空项的有限宽度生成函数 $Z_{L-1}/Z_L$。
2. 删掉最左侧两个位置。两者最多放回一个。只有当位置 $2,\ldots,k$ 全空时，才会多出一种放法。因此 $Z_L=(1+z)Z_{L-2}+zZ_{L-k-1}$，其中 $L\ge k+1$。
3. 总共 $N$ 个点的动物走不到 $(N-1)(k-1)$ 以外。每个固定次数的系数最终稳定。令 $P$ 为上述比值的逐系数极限，递推式给出

$$
P^2 = 1+x+xP^{k+1},\qquad P(0)=1.
$$

此式逐次唯一确定 $P$。原题的第 $n$ 项是 $[x^{n+1}]P$。两条猜想分别取 $k=4$ 和 $6$ 即得。

## 复现

安装 Python 3.10 或更新版本即可离线核对数表和论文中的数值，无需第三方 Python 包。

```sh
python3 tests/check.py
python3 article/reproduce.py --check
```

[验证说明](VERIFICATION.md)提供 Lean 的安装环境、重新检查命令、原始数表的下载方式及 PDF 编译步骤。两种代数算法各算到 $n=1000$。独立的原坐标枚举分别核对到 20 个点和 16 个点，并逐项比较触及边界的点数分布。

## English summary

The [joint paper](article/output/pdf/animals.pdf) treats every integer $k\ge 2$. Let $F$ count nonempty animals by their actual size and put $g=\gcd(2,k-1)$ and $Q=1+gF$. We obtain

$$
Q^{2/g}=1+x+xQ^{(k+1)/g}.
$$

Giving each site on the wall a weight $w$ yields an exact contact generating function. For $k=4,6$ the adsorption thresholds are approximately **5.913204** and **8.729171**. The paper derives the contact laws below, at and above the threshold, including a tilted Rayleigh law when $w$ approaches the threshold on the scale $N^{-1/2}$. [Numerical data](article/results/) and [reproduction code](article/reproduce.py) are included.

Lean checks the unweighted theorem for all even $k$ and both OEIS specializations, starting with finite sets and directed paths. Odd outdegrees, contact weights and limit laws are proved in the paper. The correspondence between the formal statements and the external problem descriptions is documented in the [verification guide](VERIFICATION.md).

**研究状态**　预印本与代码由 OpenAI Codex 生成，未经同行评审。题源采用 OEIS 的固定版本。这里给出可检查的证明，不主张首证优先权，也不代表 OEIS 已审定或收录这些结果。
