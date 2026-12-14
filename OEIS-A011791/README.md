# A011791 · 格子 $L_4$ 上的半平面有向动物

[中文论文 PDF](output/pdf/A011791-zh.pdf) · [LaTeX 源文件](paper/A011791-zh.tex) · [Lean 证明](formal/Result.lean) · [Python 入口](code/count.py) · [返回总目录](../README.md)

## 原题与结论

[OEIS A011791](https://oeis.org/A011791) 的[存档版本](https://github.com/oeis/oeisdata/blob/a127d46de33c653c365bc87c6eea87620fd4dba7/seq/A011/A011791.seq#L9)将以下等式列为猜想，当时已核对到 $n=15$。条目由 Alain Denise 署名，Jeff Sponaugle 于 2026 年 12 月明确了半平面条件和猜想。

从 $(0,0)$ 出发，允许的步子为 $(s,1)$，其中 $0\le s\le 3$，只保留满足 $2i\le 3j$ 的格点。记 $a(n)$ 为含原点、有 $n+1$ 个格点且每点都能从原点沿集合内有向路径到达的点集数。每个集合只计一次。

**结论**　对所有 $n\ge 0$，$a(n)$ 等于 Paul D. Hanna 的 [A259757](https://oeis.org/A259757) 的第 $n+1$ 项。令 $A(x)=\sum_{n\ge0} a(n)x^n$，$P=1+xA$，则

$$
P^2=1+x+xP^5,\qquad P(0)=1,
$$

$$
A=1+2xA+4x^2A^2+3x^3A^3+x^4A^4.
$$

数列以 `1, 2, 8, 35, 169, 862` 开始。第一行有两处可选。两处全选时得到 1 个三点集合。只选其中一处时，第二行分别有 4 或 3 种选法，总计 $1+4+3=8$。其中 2 个集合还含有边界点 $(3,2)$。

## 文件与核对

- [数表](results/counts.txt)包含下标 $0$ 至 $1000$，每行是下标及计数。
- [分布表](results/contacts.csv)列出 1 至 50 个点的所有非零分类计数。每行依次给出下标、实际点数、边界上的点数和点集数，原点计作一次接触。
- [形式化文件](formal/Result.lean)中的 `Wall.A011791` 特化了[通用定理](../formal/Wall.lean)，`Wall.polynomial_four` 检查展开后的第二个等式。
- [原坐标枚举](../common/layers.py)直接选取各行点集。在 $n=19$ 时得到 **47,504,293,931,640** 个点集，和两种[系数算法](../common/series.py)一致。

保留整个仓库，在本题目录执行以下命令。数字参数是要输出的最后一个下标。

```sh
python3 code/count.py 19 --method grid
python3 code/count.py 1000 | cmp - results/counts.txt
python3 code/count.py 1000 --method lagrange | cmp - results/counts.txt
python3 code/count.py 49 --contacts | cmp - results/contacts.csv
```

完整环境和检查步骤见[验证说明](../VERIFICATION.md)。[英文合稿](../article/output/pdf/animals.pdf)另有一般格子和边界吸附的书面证明。本文为 OpenAI Codex 生成的研究预印本，未经同行评审。
