# A011792 · 格子 $L_6$ 上的半平面有向动物

[中文论文 PDF](output/pdf/A011792-zh.pdf) · [LaTeX 源文件](paper/A011792-zh.tex) · [Lean 证明](formal/Result.lean) · [Python 入口](code/count.py) · [返回总目录](../README.md)

## 原题与结论

[OEIS A011792](https://oeis.org/A011792) 的[存档版本](https://github.com/oeis/oeisdata/blob/a127d46de33c653c365bc87c6eea87620fd4dba7/seq/A011/A011792.seq#L14)将以下等式列为猜想，当时已核对到 $n=12$。条目由 Alain Denise 署名，Jeff Sponaugle 于 2026 年 12 月明确了半平面条件和猜想。Omar E. Pol 在 2017 年记录了前 8 项的一致性。

从 $(0,0)$ 出发，允许的步子为 $(s,1)$，其中 $0\le s\le 5$，只保留满足 $2i\le 5j$ 的格点。记 $a(n)$ 为含原点、有 $n+1$ 个格点且每点都能从原点沿集合内有向路径到达的点集数。每个集合只计一次。

**结论**　对所有 $n\ge 0$，$a(n)$ 等于 Paul D. Hanna 的 [A295537](https://oeis.org/A295537) 的第 $n+1$ 项。令 $A(x)=\sum_{n\ge0} a(n)x^n$，$P=1+xA$，则

$$
P^2=1+x+xP^7,\qquad P(0)=1,
$$

$$
A=1+3xA+9x^2A^2+13x^3A^3+11x^4A^4+5x^5A^5+x^6A^6.
$$

数列以 `1, 3, 18, 121, 896, 7028` 开始。第一行有三处可选。选其中两处有 3 种方法。只选其中一处时，第二行分别有 6、5 或 4 种选法，总计 $3+6+5+4=18$。其中 3 个集合还含有边界点 $(5,2)$。

## 文件与核对

- [数表](results/counts.txt)包含下标 $0$ 至 $1000$，每行是下标及计数。
- [分布表](results/contacts.csv)列出 1 至 50 个点的所有非零分类计数。每行依次给出下标、实际点数、边界上的点数和点集数，原点计作一次接触。
- [形式化文件](formal/Result.lean)中的 `Wall.A011792` 特化了[通用定理](../formal/Wall.lean)，`Wall.polynomial_six` 检查展开后的第二个等式。
- [原坐标枚举](../common/layers.py)直接选取各行点集。在 $n=15$ 时得到 **20,991,223,674,553** 个点集，和两种[系数算法](../common/series.py)一致。

保留整个仓库，在本题目录执行以下命令。数字参数是要输出的最后一个下标。

```sh
python3 code/count.py 15 --method grid
python3 code/count.py 1000 | cmp - results/counts.txt
python3 code/count.py 1000 --method lagrange | cmp - results/counts.txt
python3 code/count.py 49 --contacts | cmp - results/contacts.csv
```

完整环境和检查步骤见[验证说明](../VERIFICATION.md)。[英文合稿](../article/output/pdf/animals.pdf)另有一般格子和边界吸附的书面证明。本文为 OpenAI Codex 生成的研究预印本，未经同行评审。
