# 欧拉函数迭代高度正常阶常数的严格界

Kevinzhou123160　2026 年 12 月 31 日

[两条渐近式的 Lean 证明](Lean/BalBhatnagar.lean) · [外部依赖和复跑方法](Lean/README.md) · [公理检查记录](Lean/full-verified.txt)

## 摘要

记 $H(n)$ 为从正整数 $n$ 出发反复取欧拉函数、直到得到 $1$ 所需的次数。本文用两项初等加权和估计证明，如果 $H(n)/\log n$ 在某个自然密度为一的集合上收敛，则其极限必在 $6/\log400$ 与 $35/\log(17\cdot2^{31})$ 之间。这个区间排除了 Erdős 与 Subbarao 在 1972 年提出的两个候选值。结合 Plasma AI 最近证明的正常阶定理，可以推出 Bal 与 Bhatnagar 提出的两条素数渐近公式，并证明它们共用的常数在 $(0,1)$ 中唯一。两项加权和估计还给出固定高度整数个数的指数增长界。

## 1. 两个候选端点

设 $\varphi$ 为欧拉函数。对 $n\ge1$，定义

$$
H(n)=\min\{j\ge0:\varphi^{\circ j}(n)=1\},
\qquad S(N)=\sum_{n=1}^N H(n).
$$

这里 $\varphi^{\circ0}$ 为恒等映射，因而 $H(1)=0$，另取 $S(0)=0$。全文使用自然对数。由 [Pillai 的估计](https://doi.org/10.1090/S0002-9904-1929-04800-6)，对 $n\ge2$ 有

$$
\left\lfloor\frac{\log n-\log2}{\log3}\right\rfloor+1
\le H(n)\le
\left\lfloor\frac{\log n}{\log2}\right\rfloor+1.
$$

两个端点斜率都能在无穷子列上出现。例如 $H(2^k)=k$，而 $H(2\cdot3^k)=k+1$。Erdős 与 Subbarao 在 [1972 年论文第 125 页问题 (ii)](https://www.math.ualberta.ca/~subbarao/documents/Subbarao1.pdf#page=7) 中提出，$H(n)/\log n$ 对几乎所有正整数是否趋于同一极限，以及该极限是否是 $1/\log2$ 或 $1/\log3$ 之一。这里的“几乎所有”指例外集合的自然密度为零。

[Plasma AI 的定理 1.1](https://github.com/plasma-ai/erdos-408/blob/4ea44bf911f8668aec10ec25c4b309e8ed476666/paper/totient_iterates.tex#L34-L69) 已经证明极限存在。下面先独立地排除两个端点，这一步不需要用到极限存在性。

**定理 1（初等双边估计）**　令

$$
Z=17\cdot2^{31},\qquad
\lambda_{-}=\frac6{\log400},\qquad
\lambda_{+}=\frac{35}{\log Z}.
$$

则

$$
\lambda_{-}\le\liminf_{N\to\infty}\frac{S(N)}{N\log N}
\le\limsup_{N\to\infty}\frac{S(N)}{N\log N}
\le\lambda_{+}.
$$

此外，对任意 $\epsilon>0$，存在 $\delta>0$，使得 $2\le n\le N$ 中至多有 $O_\epsilon(N^{1-\delta})$ 个整数不满足

$$
\lambda_{-}-\epsilon<\frac{H(n)}{\log n}<\lambda_{+}+\epsilon.
$$

因此任何自然密度为一的集合上的极限必落在闭区间 $[\lambda_{-},\lambda_{+}]$ 内。两个端点分别约为 $1.001425$ 与 $1.439099$。

## 2. 两项初等加权和估计

使用 [Erdős、Granville、Pomerance 和 Spiro 于 1990 年讨论的完全加性函数](https://math.dartmouth.edu/~carlp/iterate.pdf#page=2) $F$，其素数取值由下列递推唯一确定

$$
F(1)=0,\qquad F(2)=1,\qquad F(p)=F(p-1)\quad(p>2\text{ 为素数}).
$$

由 $\varphi(n)=\prod_{p^a\parallel n}p^{a-1}(p-1)$ 和完全加性得
$F(\varphi(n))=F(n)-\mathbf{1}_{2\mid n}$。又因 $n>2$ 时 $\varphi(n)$ 必为偶数，沿迭代过程累加可得

$$
F(n)=H(n)-\mathbf{1}_{\{n>1,\ n\text{ 为奇数}\}}.
$$

定义两个完全乘性权重

$$
w(n)=\frac{n^5}{400^{F(n)}},\qquad
v(n)=\frac{Z^{F(n)}}{n^{36}}.
$$

**引理 2**　$\displaystyle\sum_{n\ge1}w(n)\le6$。

**证明**　令 $W(N)=\sum_{n\le N}w(n)$。对素数 $2,3,5,7,11,13,17,19$，$F$ 的取值依次为 $1,1,2,2,3,3,4,3$。前两个素数给出

$$
\frac1{(1-w(2))(1-w(3))}=\frac{10000}{3611}<\frac{14}5.
$$

其余六个素数的权重分别小于 $20,106,3,6,1,39$ 个千分之一，其和小于 $1/5$。由 $0\le u_i\le1$ 时的初等不等式 $\prod_i(1-u_i)\ge1-\sum_i u_i$，每个素因子都不超过 $19$ 的正整数总权重为

$$
\prod_{p\le19}(1-w(p))^{-1}<\frac{14}5\cdot\frac54=\frac72.
$$

另一方面，$W(9)\ge w(1)+w(2)+w(3)+w(9)=329049/160000>2$。

对素数 $p>19$，令 $m=(p-1)/2$，则 $m\ge10$，且

$$
w(p)=\left(\frac p{p-1}\right)^5w(2)w(m)
\le\frac2{25}\left(\frac{21}{20}\right)^5w(m)<\frac5{48}w(m).
$$

用强归纳证明 $W(N)<6$。当 $N\le20$ 时，小素因子的估计已经足够。当 $N>20$ 时，不同素数对应不同的 $m\le\lfloor N/2\rfloor$。由归纳假设，

$$
\sum_{19<p\le N}w(p)
\le\frac5{48}\bigl(W(\lfloor N/2\rfloor)-W(9)\bigr)<\frac5{12}.
$$

其余正整数至少有一个大于 $19$ 的素因子。对每个这样的素因子都计数一次，由正性得到上界

$$
W(N)\le\frac72+\sum_{19<p\le N}w(p)W(\lfloor N/p\rfloor)
<\frac72+6\cdot\frac5{12}=6.
$$

归纳完成。因部分和递增，引理得证。□

**引理 3**　$\displaystyle\sum_{n\ge1}v(n)\le112/45$。

**证明**　令 $t=v(2)=17/32$，$K=7/6$，$V(N)=\sum_{m\le N,\ m\text{ 为奇数}}v(m)$。从 $V(0)=0$ 开始，强归纳证明 $V(N)\le K$。

将每个不超过 $N$ 的奇素数唯一写成 $p=2^km+1$，其中 $k\ge1$ 且 $m$ 为奇数。于是 $m\le\lfloor N/2\rfloor$，并且

$$
v(p)=\left(\frac{2^km}{2^km+1}\right)^{36}t^kv(m).
$$

将奇素数分成以下三类。

**第一类为 $m=1$。** 若 $k=ad$ 且 $d>1$ 为奇数，则 $2^a+1$ 是 $2^k+1$ 的真因子。故当 $k\le10$ 时，只有 $k\in\{1,2,4,8\}$ 才有可能产生素数。这一类的总贡献至多为

$$
\sum_{k\in\{1,2,4,8\}}\frac{Z^k}{(2^k+1)^{36}}+\frac{t^{11}}{1-t}
\le\frac{147}{10000}+\frac{23}{10000}=\frac{17}{1000}.
$$

这两项有限不等式可直接清分母验证。

**第二类为 $3\mid m$。** 写 $m=3u$ 并对所有指数求和。因为 $v(3)=Z/3^{36}<10^{-6}$，这部分贡献至多为

$$
\frac{t}{1-t}\,v(3)V(\lfloor N/6\rfloor)\le2v(3)K<\frac1{2000}.
$$

**第三类为 $m>1$ 且 $3\nmid m$。** 由于 $2\equiv-1\bmod3$，对每个固定的 $m$，$k$ 的两种奇偶性中有一种会使 $2^km+1$ 被 $3$ 整除，而此时 $2^km+1>3$。因此可用指数的 $t^k$ 之和至多为 $t/(1-t^2)<3/4$。当 $N\ge2$ 时，本类 $m$ 的总权重至多为 $V(\lfloor N/2\rfloor)-1\le K-1$，当 $N=1$ 时该类为空。故总贡献至多为 $(3/4)(K-1)=1/8$。

综合三类，

$$
\sum_{2<p\le N}v(p)\le\frac{17}{1000}+\frac1{2000}+\frac18
=\frac{57}{400}<\frac17.
$$

大于 $1$ 的奇数都有奇素因子，故

$$
V(N)\le1+\sum_{2<p\le N}v(p)V(\lfloor N/p\rfloor)
\le1+\frac K7=K.
$$

归纳完成。再把 $2$ 的所有幂次乘回去，总权重至多为 $K/(1-t)=112/45$。□

**定理 1 的证明**　分别对 $w$ 与 $v$ 的前 $N$ 项使用算术平均与几何平均不等式，取对数得到

$$
\begin{aligned}
(\log400)\sum_{n\le N}F(n)&\ge5\log(N!)+N\log N-N\log6,\\
(\log Z)\sum_{n\le N}F(n)&\le36\log(N!)-N\log N+N\log(112/45).
\end{aligned}
$$

由 $\log(N!)=N\log N+O(N)$ 以及 $0\le H(n)-F(n)\le1$ 得到平均值估计。

若 $H(n)\le a\log n$，则 $w(n)\ge n^{5-a\log400}$。若 $H(n)\ge b\log n$，则 $v(n)\ge n^{b\log Z-36}/Z$。当 $5/\log400\le a<\lambda_{-}$ 且 $\lambda_{+}<b\le36/\log Z$ 时，

$$
\begin{aligned}
\#\{n\le N:H(n)\le a\log n\}&\le6N^{a\log400-5},\\
\#\{n\le N:H(n)\ge b\log n\}&\le(112Z/45)N^{36-b\log Z}.
\end{aligned}
$$

两项中的指数都严格小于 $1$。取足够靠近两端的 $a,b$，即得例外集合的估计。最后，由 $e<3$ 及 $e^3>\sum_{j=0}^8 3^j/j!=89641/4480>20$ 得 $1/\log3<1<\lambda_{-}$。又有 $Z>2^{35}$，故 $\lambda_{+}<1/\log2$。□

## 3. 正常阶常数与两条素数公式

现在使用 [Plasma AI 的正式论文稿，定理 1.1](https://github.com/plasma-ai/erdos-408/blob/4ea44bf911f8668aec10ec25c4b309e8ed476666/paper/totient_iterates.tex#L34-L69)。它给出实数 $\alpha$，满足

$$
\sum_{n\le N}\bigl(H(n)-\alpha\log n\bigr)^2
\ll \frac{N(\log N)^2}{(\log\log N)^5}.
\tag{1}
$$

特别地，$H(n)/\log n$ 在某个自然密度为一的集合上趋于 $\alpha$。该论文取 $H(1)=0$，其配套的 [Lean 形式化](https://github.com/plasma-ai/erdos-408/blob/4ea44bf911f8668aec10ec25c4b309e8ed476666/Challenge.lean#L51-L76) 要求至少迭代一次，因此在 $n=1$ 处取值 $1$，在 $n\ge2$ 时完全一致。后一约定对所有 $N\ge1$ 都只使 $S(N)$ 和式 (1) 左边的平方和各增加 $1$。

**定理 4（Erdős–Subbarao 端点问题）**　在自然密度为一的集合上，$H(n)/\log n$ 的极限存在并满足

$$
\frac1{\log3}<1<\lambda_{-}\le\alpha\le\lambda_{+}<\frac1{\log2}.
$$

因此，1972 年提出的两个候选端点均不是正常阶常数。

**证明**　对 Plasma AI 已证明存在的极限应用定理 1 即得。□

令 $\pi(N)$ 为不超过 $N$ 的素数个数，$p_N$ 为第 $N$ 个素数，约定 $p_1=2$。

**定理 5（Bal–Bhatnagar 渐近公式）**　存在唯一常数 $b\in(0,1)$ 同时满足

$$
\frac{N^2}{S(N)}+\frac{(bN)^2}{S(\lfloor bN\rfloor)}
\sim\pi(N),
\qquad
\frac{p_N}{S(N)}\longrightarrow \frac1{1+b}.
$$

此常数为 $b=\alpha-1$，所以 $\lambda_{-}-1\le b\le\lambda_{+}-1$。

**证明**　对式 (1) 应用柯西不等式，

$$
S(N)=\alpha\log(N!)+O\left(\frac{N\log N}{(\log\log N)^{5/2}}\right)
\sim\alpha N\log N.
$$

由定理 4 可知 $0<\alpha-1<1$。令 $b=\alpha-1$，$M=\lfloor bN\rfloor$，则 $M\sim bN$，$\log M\sim\log N$，从而 $S(M)\sim\alpha bN\log N$。当 $N$ 充分大时，所有分母都为正。代入素数定理得

$$
\frac{N^2}{S(N)}+\frac{(bN)^2}{S(M)}
\sim\frac{1+b}{\alpha}\frac{N}{\log N}
=\frac{N}{\log N}\sim\pi(N).
$$

又由 $p_N\sim N\log N$ 得 $p_N/S(N)\to1/\alpha=1/(1+b)$，故后一极限唯一确定 $b$。事实上，第一条公式本身也唯一确定 $b$，因为对任意固定的 $c>0$，同样的计算给出

$$
\lim_{N\to\infty}\frac1{\pi(N)}
\left(\frac{N^2}{S(N)}+\frac{(cN)^2}{S(\lfloor cN\rfloor)}\right)=\frac{1+c}{\alpha}.
$$

证毕。□

定理 5 对应 [Bal 与 Bhatnagar 的猜想 1、2](https://arxiv.org/pdf/1903.09619v3#page=17)，符合 [Left to Solve 给出的存在性命题](https://github.com/lefttosolve2/open-math-agents/blob/eb48d9968b9f024dda1f087d6f3b1e054725c155/statements/arxiv-1903.09619.lean)。原文提出的数值估计 $b\approx0.22996$ 尚未得到此精度的严格验证。

## 4. 每个固定高度上的整数和素数个数

按照 [Bal 另一篇论文第 8 节](https://arxiv.org/pdf/2308.00455v3#page=33) 的定义，本节先使用完全加性高度 $F$。设

$$
N_h=\#\{n\ge1:F(n)=h\},\qquad
P_h=\#\{p\text{ 为素数}:F(p)=h\}.
$$

该文的两个猜想涉及 $N_h,P_h$ 的精确渐近式以及固定高度下 $\log p$ 的中心极限定律。以下结果给出指数增长界与猜想常数的必要条件。

**命题 6**　令 $L=Z^{1/35}>2$，$U=400^{1/6}<e$。则

$$
\frac{N_h}{L^h}\longrightarrow\infty,\qquad
\frac{N_h}{U^h}\longrightarrow0,\qquad
\limsup_{h\to\infty}P_h^{1/h}=\limsup_{h\to\infty}N_h^{1/h}.
$$

这三项结论均可初等证明。进一步利用正常阶定理还有 $\liminf_{h\to\infty}N_h^{1/h}\ge e^{1/\alpha}$。

**证明**　引理 2 表明每一层的 $w$ 权重之和随 $h\to\infty$ 趋于零。每层都只有有限个整数，且

$$
o(400^h)=\sum_{F(n)=h}n^5\ge\sum_{j=1}^{N_h}j^5\ge N_h^6/6.
$$

反向固定任意 $C>0$，取 $X=CL^h$。由引理 3，

$$
\#\{n\le X:F(n)>h\}
\le X^{36} Z^{-h}\sum_{F(n)>h}v(n)=o(L^h).
$$

将每个满足 $m\le X$ 且 $F(m)\le h$ 的奇数 $m$ 映射为 $2^{h-F(m)}m$。所得数的高度恰为 $h$，且取奇数部分即可恢复 $m$，故映射为单射。于是 $N_h\ge(C/2-o(1))L^h$。因 $C$ 可任意大，得到所需下界。

由唯一分解定理，对于 $0<r<1$，在允许两端同为无穷大的意义下成立

$$
\sum_{h\ge0}N_h r^h=\prod_{h\ge1}(1-r^h)^{-P_h}.
$$

由于 $r^h\le-\log(1-r^h)\le r^h/(1-r)$，此乘积有限当且仅当 $\sum_hP_h r^h$ 收敛。根值判别法给出两个指数增长率的上极限相等。

最后，对固定的 $\epsilon>0$ 取 $X=\exp(h/(\alpha+\epsilon))$。由正常阶定理，除去 $o(X)$ 个例外，所有不超过 $X$ 的整数均满足 $F(n)\le h$。再用上述单射并令 $\epsilon\downarrow0$，得到最后一项下界。□

对原始高度记 $C_h=\#\{n:H(n)=h\}$。当 $h\ge2$ 时，该层中的偶数恰为满足 $F(m)=h-1$ 的 $2m$，其数目为 $N_{h-1}$。奇数恰为 $F(m)=h-1$ 一层中的奇数，其数目为 $N_{h-1}-N_{h-2}$。所以

$$
C_h=2N_{h-1}-N_{h-2},\qquad N_{h-1}\le C_h\le2N_{h-1}.
$$

因此同样的上下界和指数增长率也适用于 $C_h$。

**命题 7**　假设存在 $B>1$ 与 $C_N,C_P>0$，使 $N_h\sim C_NB^h$ 且 $P_h\sim C_PB^h/h$，则 $C_P=1$。若再假设对满足 $F(p)=h$ 的素数取均匀分布时，$(\log p-\mu h)/(\sigma\sqrt h)$ 依分布收敛到标准正态分布，且 $\sigma>0$，那么

$$
\max\left\{\log B,\frac{\log Z+\log B}{36}\right\}
<\mu<\frac{\log400-\log B}{5}.
$$

**证明**　当 $r\uparrow1/B$，前述生成函数左边的对数为 $\log(1/(1-Br))+O(1)$。右边乘积的对数展开中，因 $\sum_h P_hB^{-2h}<\infty$，超过一次的各项贡献合计为 $O(1)$。一次项之和由尾项比较可知满足 $\sum_hP_h r^h\sim C_P\log(1/(1-Br))$，故 $C_P=1$。

在附加假设下，$P_h$ 个素数中有正比例的一部分小于 $\exp(\mu h-\sigma\sqrt h)$。由于 $e^{-\sigma\sqrt h}=o(1/h)$，仅对可用正整数计数即得 $\log B<\mu$。这些素数对引理 3 级数的贡献至少为下式的某个正常数倍

$$
h^{-1}\exp\bigl((\log B+\log Z-36\mu)h+36\sigma\sqrt h\bigr).
$$

收敛性迫使 $h$ 的系数严格为负。类似地，对大于 $\exp(\mu h+\sigma\sqrt h)$ 的正比例素数使用引理 2，可得 $\log B+5\mu<\log400$。□

## 成果归属

由平均高度渐近式与素数定理推出两条素数公式的归约，也见 [kkvirani 的第二份拆分](https://github.com/lefttosolve2/open-math-agents/blob/1b2b28286c0737b023e488b7a41bb69210a2d32c/reductions/arxiv-1903.09619.R2.lean)。正常阶存在性由 [Plasma AI](https://github.com/plasma-ai/erdos-408/tree/4ea44bf911f8668aec10ec25c4b309e8ed476666) 证明。OpenAI Codex 参与了数学推导、文稿与配套验证文件的编写。
