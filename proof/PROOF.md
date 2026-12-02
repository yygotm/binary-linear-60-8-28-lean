# Nonexistence of a binary linear code of length 60, dimension 8 and minimum distance at least 28

Hirotaka Shimizu

**Theorem.** No eight-dimensional subspace of $\mathbb F_2^{60}$ has all its nonzero words of weight at least 28. The matching upper bound comes from the length-61 parity extension of Said’s $[60,8,27]$ code. The construction and its parameters are checked in [the Lean witness](../formalization/Binary60/Control.lean) (`Binary60.Control.exists61_exact`). Together the two bounds give $n_2(8,28)=61$, where $n_2(k,d)$ denotes the shortest length at dimension $k$ and minimum distance at least $d$.

The value was established by classification in I. Bouyukliev, D. B. Jaffe and V. Vavrek, *The smallest length of eight-dimensional binary linear codes with prescribed minimum distance*, IEEE Transactions on Information Theory **46** (2000), 1539–1544. The contribution here is a proof without exhaustive enumeration of codes, generator matrices or extensions of subcodes, together with a Lean 4 formalization. The author is not a specialist in coding theory. GPT models developed the argument from the credited ideas, formalized it in Lean and drafted the manuscript and verifier. Claude coordinated the work and reviewed the arguments, and GPT models also reviewed the proof. No human expert has yet reviewed this proof.

**Finite calculations.** The accompanying `verify.py` uses integer arithmetic. At length 58 it checks 20 and 22 candidate distributions and rejects all of them by local pair moments. Sections 5 and 6 define the intersecting lines, cosets and five blocks used in the following counts. At length 60 the verifier checks the coefficients of the moment identities, the ordinary and split MacWilliams transforms, and the local weight counts for three intersecting lines. The global lists have successively 115, 21, 9 and 4 entries. A table of 13 aggregate profiles on one coset reduces to one possible pair of high-weight counts. In the final five-block test the four surviving global distributions admit 49, 4, 4 and 3 aggregate profiles, respectively. Sections 5 and 6 specify the loops and their bounds. The last contradiction is geometric.

Lean proves the general counting identities. Closed finite calculations, including tests by `decide`, are checked by the kernel. Examples of their scale are the four possible ranks $0,\ldots,3$ in Appendix C, a $16\times6$ table of quadratic weights and polar ranks, and checks of three specified functions on 256 arguments. The independent positive constructions test fixed encoders on the 127 or 255 nonzero messages. No search over Boolean functions on six or eight variables enters the proof. The Lean sources also prove the two auxiliary inputs used in the classical presentation below. The final declaration is `Binary60.noCode60_unconditional`; `Binary60.AuditW8.expanded` gives its coordinate statement.

## 1. Shortening, evenization and divisibility by four

Lean: `Binary58.make_even`, `Binary58.noCode58`, `Binary60.projective`, `Binary60.no_weight30`, `Binary60.four_divisible`.

Write $w(x)$ for Hamming weight. We need $n_2(7,14)\ge32$, the lower bound in van Tilborg's Theorem 3.2 (pp. 201–202); Appendix B proves it here. Adding a parity coordinate would turn a length-30, distance-13 code into a length-31, distance-14 code, so $n_2(7,13)\ge31$. We also need $n_2(7,28)\ge59$. Appendix A supplies an independent proof; the known equality appears in the same paper, Theorem 3.7 (pp. 204–205). [van Tilborg (1981)](https://doi.org/10.1016/0012-365X%2881%2990166-7)

We use the binary Griesmer bound $g(k,d)=\sum_{i=0}^{k-1}\lceil d/2^i\rceil$. More generally, if a nonzero word $c$ has weight $w<2d$, restriction to its complement has kernel $\langle c\rangle$. Indeed a further kernel word $x$ would give $w(x)+w(x+c)=w<2d$. For a nonzero residual word of weight $\rho$, the same sum is $w+2\rho\ge2d$. Iteration on minimum words proves the bound. [Griesmer, Theorems 1–2 (1960)](https://bitsavers.trailing-edge.com/pdf/ibm/IBM_Journal_of_Research_and_Development/045/ibmrd0405M.pdf)

Suppose a code of the stated parameters exists. Puncture any one coordinate and append an overall parity coordinate. Puncturing is injective, and every weight that fell to 27 becomes 28. We obtain an even code $C$ of length 60 and dimension 8. Identify the message space with $C$ and regard the generator columns as elements of its dual. A zero column and any nonzero column can be removed after shortening on the latter. Two equal nonzero columns can likewise be removed on their common kernel. Either operation would produce a length-58, dimension-7 code of distance at least 28. Thus the columns are distinct and nonzero (projective). If a $j$-space of columns contains $N$ coordinate positions, its annihilator gives $N\le60-g(8-j,28)$.

The argument from the exclusion of weight 30 to divisibility by four follows S. Kurz's unpublished notes (private communication).

A word of weight 30 would have a residual code of length 30, dimension 7 and distance at least 13. Thus no such word exists. Recall the weight formula for a binary quadratic function $Q$. Its polar form is $Q(x+y)+Q(x)+Q(y)+Q(0)$. If this has rank $2j$, differences along its radical are constant. A nonzero radical difference exchanges the two values, giving weight $2^{k-1}$ on $k$ variables. Otherwise $Q$ descends to the quotient. Squaring the sign sum there and grouping by the difference of the two arguments leaves only difference zero by character orthogonality. Hence the squared sum is $2^{2j}$ and the weight upstairs is $2^{k-1}\pm2^{k-j-1}$.

On an even code $q(x)=w(x)/2\bmod2$ is quadratic: its polar form counts the intersection of two supports modulo two. Each word with $q=1$ has weight at least 34. The total excess over 28 on the nonzero words is $128\cdot60-255\cdot28=540$, so at most 90 words have $q=1$. The quadratic weight formula leaves 0 or 64. In the latter case the polar rank is 2 and these words form one coset of the six-dimensional radical. The radical has effective length $\ell\ge g(6,28)=56$. On its coset each active coordinate is balanced, so the mean weight is at most $\ell/2+60-\ell\le32$, contradicting the lower bound 34. Every weight in $C$ is therefore divisible by four.


## 2. Moments on words and on pairs

Lean: `Binary60.third_by_lines_on`, `Binary60.global`, `Binary60.blocks_macWilliams`.

The global and local moment argument leading to the existence of a line follows S. Kurz's unpublished notes (private communication).

A **line** is an unordered triple of distinct columns whose sum is zero. Let $B_3$ count lines. For a projective system of $n$ columns on a $k$-dimensional message space, put $S_j=\sum_x w(x)^j$. Counting single positions, pairs and triples gives

$$
 S_1=2^{k-1}n,\quad S_2=2^{k-2}n(n+1),\quad
 S_3=2^{k-3}\{n^2(n+3)-6B_3\}. \tag{1}
$$

Indeed, evaluations on independent columns are uniform, and on a line the pattern 111 never occurs. Put $t_x=(w(x)-28)/4$ for all $x$, so $t_0=-7$, while $t_x\ge0$ for nonzero $x$. Fix $c\ne0$ and write $\tau=t_c$. Of the 128 unordered pairs $\lbrace x,x+c\rbrace$, omit $\lbrace0,c\rbrace$ and call the remaining 127 pairs $\mathcal P_c$. Let $u,v$ be the two $t$-values and let $\lambda(c)$ count the lines wholly outside the support of $c$. For the common outside weight $\rho$ one has $u+v=(2\rho+w(c)-56)/4$.

Apply (1) also to the outside columns on the seven-dimensional quotient $C/\langle c\rangle$. They remain distinct nonzero functionals there, even if their evaluations have a further kernel. Sum the square and cube of $u+v$ over all quotient points, subtract the term for the omitted pair, and use $(u+v)^2-u^2-v^2=2uv$ and $(u+v)^3-u^3-v^3=3uv(u+v)$. With $\sigma_j=\sum_{x\ne0}t_x^j$ this yields

$$
\begin{aligned}
(\sigma_1,\sigma_2,\sigma_3)&=(135,255,735-3B_3),\\
\sum_{\mathcal P_c}uv&=40-9\tau,\\
\sum_{\mathcal P_c}uv(u+v)&=7\tau^2-81\tau+168+B_3-4\lambda(c).
\end{aligned}\tag{2}
$$

The product sum is nonnegative, hence $0\le t_x\le4$ on nonzero words. If $B_3=0$, the sum of $t(t-1)(t-2)$ on these words is $735-3\cdot255+2\cdot135=240$. Some $\tau$ is therefore 3 or 4, but the last right-hand side of (2) would then be at most $-12$ or $-44$. Thus a line exists.

We normalize the Walsh transform on a binary vector space $U$ by $\widehat f(\xi)=\sum_{x\in U}f(x)(-1)^{\xi(x)}$. Inversion divides the corresponding dual sum by $|U|$, and Parseval gives $\sum_\xi\widehat f(\xi)^2=|U|\sum_x f(x)^2$ for real $f$.

For blocks of sizes $n_j$, let $A_{\mathbf w}$ count codewords with block weights $\mathbf w$. The number of dual words with block weights $\mathbf i$ is

$$
 B_{\mathbf i}=2^{-8}\sum_{\mathbf w} A_{\mathbf w}\prod_j K_{i_j}^{(n_j)}(w_j),\qquad
 K_i^{(n)}(w)=\sum_\ell(-1)^\ell {w\choose\ell}{n-w\choose i-\ell}. \tag{3}
$$

Binomial coefficients outside their range are zero. To prove (3), sum the dual indicator $2^{-8}\sum_{x\in C}(-1)^{x\cdot y}$ over $y$ of the specified block weights. Every coefficient is a nonnegative integer; those of total weight 1 or 2 vanish by projectivity. With one block this is the ordinary MacWilliams identity. [MacWilliams, Theorem 2.8 (1963)](https://user.eng.umd.edu/~abarg/ECC/macwilliams1963.pdf)


## 3. The six-dimensional kernel of a line

Lean: `Binary60.short_distribution_weak`, `Binary60.cubic_degree`, `Binary60.cubic_weights6`.

The counting argument for (4) and the auxiliary code of length 15 follow S. Kurz's unpublished notes (private communication).

The three columns of a line exhaust the nonzero elements of a two-dimensional space. Its annihilator $R$ has dimension 6. The other 57 columns restrict nontrivially to $R$. Thus $\sum_{r\ne0}t_r=(32\cdot57-63\cdot28)/4=15$. For $p\in R^{\ast}\setminus\lbrace0\rbrace$ write $m(p)$ for its multiplicity among the restrictions. Summing on the 32 words where $p(r)=1$ gives

$$
 \sum_{p(r)=1}t_r=\{16(57+m(p))-32\cdot28\}/4=4+4m(p). \tag{4}
$$

In particular $m(p)\le2$. Take each $r\ne0$ as a column $t_r$ times. Evaluation by $R^{\ast}$ gives a length-15 code $F$. By (4) it is doubly even and has dimension 6.

No column of $F$ occurs three times. Otherwise shortening on three equal coordinates gives a five-dimensional doubly even code $F_0$ on 12 coordinates. On the even subspace in length 12, the radical of $w/2\bmod2$ is generated by the all-one vector, on which the form vanishes. There are $1+\binom{12}4+\binom{12}8+1=992$ zeros, hence 496 on the ten-dimensional nondegenerate quotient. A totally singular five-space $L$ in the quotient would equal its orthogonal complement. The sign sum of the form is then 32 on $L$ and zero on every other coset by character orthogonality. This would give $(1024+32)/2=528$ zeros. Thus $F_0$ must contain the radical vector. Lift it to $F$ with three zeros. A word of $F$ with three ones in the selected coordinates has odd outside weight, so its inner product with the lift is one. This contradicts self-orthogonality, which follows from $2|\operatorname{supp}x\cap\operatorname{supp}y|=w(x)+w(y)-w(x+y)$. We have $t_r\le2$.

The use of a small-weight normal form for the parity of one quarter of the weight follows S. Kurz's unpublished notes (private communication).

Let $e$ count the words with $t_r=2$. The Boolean function $h=1+w/4\bmod2$ has degree at most three. In the integer multilinear expansion of weight in message coordinates, each degree-$j$ coefficient is $(-2)^{j-1}$ times a common support size. All coefficients are divisible by four by finite differences of the integer-valued weight, and for $j\ge4$ their quotients are even. On $R$, $h$ has weight $1+(15-2e)=16-2e$, including the zero word.

The Kasami–Tokura theorem in degree three gives the following classical shortcut. For $m=6$ or $8$, every Boolean function of degree at most three with positive weight strictly below $2^{m-2}$ has, up to an invertible affine change of variables, one of the forms

$$
 y_1\sum_{j=1}^{\mu}y_{2j}y_{2j+1}\quad (1\le\mu\le\lfloor(m-1)/2\rfloor),
 \qquad y_1y_2y_3+y_4y_5y_6 .
$$

The weights are $2^{m-2}(1-2^{-\mu})$ and $2^{m-2}-2^{m-5}$, respectively. For the first, restrict to $y_1=1$ and multiply the sign sums of the disjoint pairs; for the second count the symmetric difference of the two codimension-three flats. The positive minimum weight in degree at most $r$ is at least $2^{m-r}$: split on one variable, using the difference of the layers when they differ and twice their weight when equal. Thus the small weights are $8,12,14$ in six variables and $32,48,56$ in eight. Appendix C proves directly the weight and period consequences used by Lean. [Kasami and Tokura (1970)](https://doi.org/10.1109/TIT.1970.1054545) · [Gopalan, Klivans and Zuckerman, Theorem 9](https://www.cs.utexas.edu/~klivans/rm.pdf#page=6) · [Kasami, RIMS Kôkyûroku 82, Lemma 3](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/0082-02.pdf#page=8)

Consequently $e=0,1,2,4$ and the distributions $(A_{28},A_{32},A_{36})$ on $R$ are

$$
 (48,15,0),\quad (49,13,1),\quad (50,11,2),\quad (52,7,4). \tag{5}
$$

If $D$ counts unordered pairs of equal restricted columns, then $\sum_R w^2=16\cdot57\cdot58+32D$ by counting pairs. From (5), $D=3+e$.


## 4. Incidences and the global weight distribution

Lean: `Binary60.line_degrees_weak`, `Binary60.distribution`.

A word of weight 40 or 44 cannot vanish on a line, by (5), so $\lambda(c)=0$ at either weight. The number of other lines meeting a fixed line is $D=3+e\in\lbrace3,4,5,7\rbrace$. Indeed two outside columns restrict equally to its kernel precisely when their sum is a point of the fixed line. Let $\deg(p)$ count lines through a column $p$. Counting incidences and ordered pairs of intersecting lines gives $\sum_p\deg(p)=3B_3$ and

$$
 9B_3^2/60-3B_3\ \le\ \sum_p\deg(p)(\deg(p)-1)\ \le\ 7B_3.
$$

The lower bound is Cauchy–Schwarz, so $B_3\le66$. Write $a_i=\#\lbrace x\ne0:t_x=i\rbrace$. Solving the count and (2) gives

$$
 (a_0,a_1,a_2)=(180-a_3-3a_4,\;15+3a_3+8a_4,\;60-3a_3-6a_4),\qquad B_3=80-2a_3-8a_4.
$$


## 5. A cubic support forces three concurrent lines

Lean: `Binary60.cubic_mass_lower_weak`, `Binary60.candidates_six_weak`; the period input is `Binary60.periods_of_W8`.

The application of the cubic small-weight theorem on the full message space follows S. Kurz's unpublished notes (private communication).

For $h=1+w/4\bmod2$ on $C$ let $H_0=|\operatorname{supp}h|=1+a_1+a_3=16+4a_3+8a_4$. Its support contains zero. Below 64 there are three cases. The period spaces of dimensions 5, 3 and 1 needed in these cases follow either from the forms in Section 3 or from Appendix C.

**Weight 32.** The support is one coset of its five-dimensional period space and hence the space itself. Its 31 nonzero words weigh at least 32, giving total weight at least 992. Each coordinate contributes at most 16, giving at most 960.

**Weight 48.** Let $K$ be a three-dimensional period space. Since $0$ belongs to the support, $K$ is contained in it. Every support point outside $K$ extends $K$ to a four-space wholly in the support. These four-spaces cover $K$ as well, since the support has more than eight points. On each, the total weight is at least $15\cdot32$ and at most $8\cdot60$, which are equal. Every nonzero support word therefore weighs 32. Hence $a_3=0$, $a_4=4$ and $B_3=48$. But (2) at $\tau=4$ gives $B_3-44\ge8$ and hence $B_3\ge52$, since $uv(u+v)\ge2uv$ and $\lambda(c)=0$.

**Weight 56.** Take a nonzero period $c$. It is in the support and weighs 32 or 40. At weight 40 the residual is a projective code of length 20, dimension 7 and distance at least 8. The equality of parities of $w(x)/4$ and $w(x+c)/4$ and the pair weight sum force every residual weight to be divisible by four. Its first two moments are 1280 and 13440. With possible weights $8,12,16,20$ these give $A_{16}+3A_{20}=1$ and distribution $(62,64,1,0)$. Its third moment in (1) gives eight outside lines, contradicting $\lambda(c)=0$. At weight 32, there are $56/2-1=27$ nontrivial pairs with both $t$-values odd. Each occurrence of 3 in an odd pair increases the product by at least two above the baseline one in its pair. Their total product is at most $\sum uv=31$, so $a_3\le2$. Then $a_3+2a_4=10$ implies $a_4>0$ and $B_3=40+2a_3\le44$, again contradicting $B_3\ge52$.

We have proved $H_0\ge64$. Here is the first distribution check, in reproducible order. Try $0\le a_3\le20$, $0\le a_4\le10$, determine the other counts by Section 4, and impose nonnegativity, $H_0\ge32$ and (3) with one block. This leaves 115 distributions. For each present $\tau=3,4$ choose unordered positive types $1\le u\le v\le4$ up to product sum 13 or 4, respectively. The counts of types with a zero entry are then fixed by the marginals after $c$ has been removed. Require the last identity in (2). Each pair has outside weight $\rho=14+2(u+v)-2\tau$, and a member with value $t$ has inside weight $28+4t-\rho$. Include the trivial pair to obtain the complete two-block distribution. The even seven-dimensional residual has $32,48,56,64,72,80,96$ or 128 words of weight divisible by four by the quadratic formula in Section 1. Require this count and (3), including $B_{0,3}=0$. The distributions admitting a local solution at every required weight number 21. Finally impose $B_3\le66$ and $H_0\ge64$. The nine possibilities are

$$
 (a_3,a_4)\in\{(10,1)\}\cup\{(i,0):12\le i\le19\}. \tag{6}
$$

All have $B_3>40$. Since $\sum_p\deg(p)>120$, some point lies on at least three lines.


## 6. Three lines through one point

Lean: `Binary60.five_block_bound_weak`, `Binary60.Frame.four_lines_weak`. The numerical checks are `aggregate_coset_bounds` and `check_three_lines` in `verify.py`.

Write the lines as $\lbrace p,b_i,b_i+p\rbrace$, $1\le i\le3$. The span of two contains at most $60-g(5,28)=5$ columns. Thus $p,b_1,b_2,b_3$ are independent. Their span $W$ contains exactly the seven selected columns, since $60-g(4,28)=7$. Its annihilator $U$ has dimension four and effective length 53. A nonzero restriction $\xi\in U^{\ast}$ occurs at most $53-g(3,28)=4$ times. Subtract these multiplicities from four copies of every nonzero functional. The difference has seven columns, and weights $32-w(x)\in\lbrace0,4\rbrace$ for nonzero $x$. On its effective message space of dimension $j$ all nonzero weights are four. Hence $7\cdot2^{j-1}=4(2^j-1)$, giving $j=3$. The multiplicity function on the span of the difference has Walsh coefficients $7,-1,\ldots,-1$. Inversion gives one copy of each nonzero point. Thus the original multiplicities are three on the seven nonzero elements of a three-space $J_3\subset U^{\ast}$ and four on the remaining eight. Write $J_3=v^\perp$; $v$ is the unique word of weight 32 in $U$, and its other 14 nonzero words have weight 28.

For any two of the lines the annihilator $U'\supset U$ has dimension five and effective length 55. The corresponding bound is $55-g(4,28)=2$. Subtracting from two copies of each of the 31 nonzero functionals again leaves seven columns, with only one positive weight, four. The same count and inversion show that the deficit is one on the seven nonzero points of a three-space and zero elsewhere.

On $V_p=\ker p$ use the three evaluations by $b_i$ as an index $z$. The index map is onto with kernel $U$. Choose a representative $y_z$ and put $T_z(x)=t_{y_z+x}$ for $x\in U$. For $\xi\ne0$, writing each contributing bit as half of one minus its sign gives

$$
 \widehat T_z(\xi)=-2s_z(\xi),\qquad
 s_z(\xi)=\sum_{P\,:\,P|_U=\xi}(-1)^{P(y_z)}. \tag{7}
$$

The factor is $-|U|/8$. The seven fixed columns contribute $2w(z)$ to each word, and each of the other 53 is balanced on the coset. The sums of $T_z$ for index weights 1, 2 and 3 are respectively 2, 10 and 18.

At a unit index, each frequency splits according to the bit on the lift. The two classes are different functionals on the annihilator of the other two lines, so each has at most two columns. The multiplicities three and four therefore split as $1+2$ and $2+2$. By (7) and Parseval, $\sum T_z^2=(4+7\cdot4)/16=2$. The slice is the indicator of two points whose difference is $v$, since its Walsh support is $J_3$. Adjust each unit lift so that these two points are $0,v$, and use their linear combinations for all other lifts. A two-unit index annihilates the remaining line; hence $T_z\le2$. All weight-36 words in that line kernel occur on this slice, since the other three slices are $U$ and two unit slices. Its counts at weights 28, 32 and 36 are $(6+e,10-2e,e)$ for $e\in\lbrace0,1,2,4\rbrace$ by (5).

**Parity and the two-unit slices.** For $z=0$, $T_0$ has values $-7,1$ at $0,v$ and vanishes elsewhere. Put $h_0=1_{\lbrace0,v\rbrace}$. The parity of $T$ is the cubic $h$ of Section 5. In the chosen linear coordinates its constant slice and its unit slices all equal $h_0$. The terms of index degree one in $h(x,z)-h(x,0)$ vanish; those of index degree at least two have degree at most one in $x$. Thus, over the binary field,

$$
 T_z\bmod2=h_0+L_z+c_z \tag{8}
$$

for a linear functional $L_z$ and a constant $c_z$. For $\xi\in J_3\setminus0$, every unit index has $\widehat T=2$, so exactly one of its three column bits is zero. For $z=e_i+e_j$ let $M_z$ be the frequencies where the two exceptional zeros belong to the same column. Then $s_z=3$ on $M_z$ and $-1$ on the rest of $J_3\setminus0$. Outside $J_3$, both bits are balanced among four rows, so $s_z=0,\pm4$. Let $c_z^{\ast}$ count its nonzeros there. The possibilities are

**Table (9).** Walsh data for a two-unit slice, grouped by parity weight.

| Weight of the parity of the two-unit slice | 2 | 6 | 8 | 10 |
|---|---:|---:|---:|---:|
| Size of $M_z$ | 1 | 3 | 0 | 1 |
| $c_z^{\ast}$ | 2 | 0 | 1 | 0 |

To verify this table (9), write $T_z=h_z+2\,1_E$ over the integers, with $h_z$ its parity indicator. Equation (8) allows parity weight $2,6,8,10,14$; the sum 10 rules out 14, and $|E|=4,2,1,0$ respectively.

* At weight 2, $h_z=h_0$. The coefficients of $1_E$ are 0 or $\pm4$; on $J_3\setminus0$ they are 0 or $-4$. Parseval gives four nonzero coefficients including the constant. If $a\in E$, equality of the absolute coefficient to four means the character is constant on $E$, so its frequency annihilates $\langle E-a\rangle$. This span has dimension two and $E$ fills its affine translate. Its orthogonal plane meets $J_3$ in at least a line. A plane of intersection is impossible: on its three nonzero points the character of the translate cannot have three negative signs. This gives the first column of the table.
* At weight 6 one has $h_z=1-L-h_0$ as an integer function for some $0\ne L\in J_3$. Its coefficient is 6 at $L$, $-2$ at the other nonzero points of $J_3$ and zero outside. Thus $\widehat{1_E}(L)=-2$, and all nonzero points of $J_3$ have absolute coefficient two. The two points of $E$ differ by $v$, and the three frequencies other than $L$ taking value one on $E$ give $M_z$.
* At weight 8, $L=L_z\notin J_3$, and the coefficients of $h_z$ vanish on $J_3\setminus0$. The point of $E$ must contribute $+2$ at every such frequency, so it is $0$ or $v$, where $h_z=0$. If $\epsilon=(-1)^{c_z}$, the integer correction to the affine parity indicator is $\epsilon(1_{\lbrace0\rbrace}-1_{\lbrace v\rbrace})$. Adding $2\,1_E$ turns this correction into $h_0$ for either sign. Hence $L$ alone contributes outside.
* At weight 10 one has $h_z=h_0+L$ over the integers for $0\ne L\in J_3$, since the supports are disjoint. Its coefficients are $-6$ at $L$, 2 on the other nonzero points of $J_3$ and zero outside.

**The sum-18 slice.** For $T=T_{111}$ put $n_i=\#\lbrace x:T(x)=i\rbrace$, $o=n_1+n_3$. At each frequency in $J_3\setminus0$ the three exceptional positions from the unit slices agree in 0, 1 or 3 of their pairwise comparisons. If $I$ is the size of the union of the three $M_z$, then $\widehat T$ is $-6$ at $N=7-I$ frequencies (all positions distinct) and 2 on the other $I$. If the three columns of (9) selected by the two-unit indices give counts $(m_i,f_i)=(|M_z|,c_z^{\ast})$, then $I=\sum m_i-2j$ with $0\le j\le\min m_i$. Write $F$ for the number of nonzero coefficients outside $J_3$. Four balanced three-bit rows there are either four distinct points of an affine plane, or two copies of a complementary pair. In the first case just one nonconstant mask, of weight two or three, contributes. In the second all three weight-two masks do. If $Y$ counts the latter frequencies, then

$$
 F=8-\sum f_i+2Y,\qquad 0\le Y\le\min f_i. \tag{10}
$$

Let $K$ consist of the $N$ frequencies with coefficient $-6$. The pair sums $Q(\bar x)=T(x)+T(x+v)$ on the quotient $U/\langle v\rangle$ have coefficients 18 at zero and $2-8\,1_K$ elsewhere. Inversion gives $Q(0)=4-N$ and $Q(\bar x)=2-\sum_{\xi\in K}(-1)^{\xi(x)}$ off zero. In particular $I\ge3$. Parseval on $U$ gives

$$
 \sum_xT(x)^2=(18^2+4I+36(7-I)+64F)/16=36-2I+4F=36-o+4n_3+8n_4 .
$$

The last equality counts values $0,\ldots,4$ using $\sum T=18$. By (6), $n_4\le1$. To bound $n_3$, assume $3\le n_3\le6$. Try the three two-unit types from (9) up to order and the indicated integer ranges for $j,Y$. By (8), $o=2,6,8,10,14$; require $n_3\le o$ and $0\le n_2=(18-o)/2-n_3-2n_4\le16-o-n_4$. Enforcing the displayed square-sum identity leaves precisely the following aggregate rows.

| $N$ | $(o,n_3,n_4,F)$ |
|---:|---|
| 0 | $(6,4,0,6),(6,4,1,8),(6,6,0,8)$ |
| 2 | $(6,3,0,4),(6,3,1,6),(6,5,0,6),(10,4,0,4)$ |
| 3 | $(8,3,1,5),(8,5,0,5)$ |
| 4 | $(6,4,0,4),(6,4,1,6),(6,6,0,6),(10,3,0,2)$ |

Each pair contains at most $\lfloor Q/3\rfloor$ threes. For $N=0$ only the origin pair can contain a three. For $N=2$ the two characters are independent, and only the two points evaluating to 11 can contain threes, one each. For $N=3$ dependent characters give $Q=-1$ at a nonzero common zero. Independent characters give $Q=1$ at the origin and $1,3,5$ at evaluation weights $1,2,3$; at most four pairs can contain a three, and none contains two. Only $(n_3,n_4)=(3,1)$ remains in this row.

For $N=4$, $Q(0)=0$. Off zero, $Q=3+\sum_{\xi\in M}(-1)^{\xi(x)}$ for the complementary three frequencies $M$. If independent, only the three weight-one evaluations give $Q=4$; if dependent, one pair sums to 6 and all other nonzero pairs to 2. Hence $n_3\le3$, leaving only $o=10$. In (8) this forces $L_z(v)=0$ and $L_z\ne0$: otherwise $o$ is 8 or is 2 or 14. On the quotient, parity reverses a nonconstant affine function at the origin. To obtain five ones, the origin must become one. Both original values there would be odd, contradicting $Q(0)=0$. Thus always $n_3\le3$, and $n_3\le2$ when $a_4=0$. This calculation uses counts and the rank of characters on the quotient; it never assigns weights to the sixteen labeled points.

**Five-block test.** Use the singleton $p$, three pairs $\lbrace b_i,b_i+p\rbrace$ and the 53 outside columns. The 128 words with $p=1$ have block weights 1 in all three pairs; their total weights are determined by subtracting the $p=0$ distributions from the global counts. For $p=0$ use the eight slices above. On the last slice try counts of 16 values between 0 and 4 summing to 18, subject to the bound on $n_3$. Sort the three two-unit types by permuting the lines. Test (3) in all five blocks, including the vanishing in degrees 1 and 2. Applied to (6), the surviving global profiles are

$$
 (a_3,a_4)=(10,1),(12,0),(13,0),(14,0). \tag{11}
$$

Thus $B_3\ge52$. If all degrees were at most three, a line with three degree-three points would meet six other lines, forbidden by Section 4. Every line must therefore contain a point of degree at most two. If there are $D'$ such points, $2D'\ge B_3$ and $3B_3\le180-D'$. These inequalities give $B_3\le51$. Four lines pass through one point.


## 7. Four concurrent lines give a contradiction

Lean: `Binary60.Frame.no_length49`, `Binary60.Frame.no_length50`, `Binary60.noCode60_unconditional`.

Take four lines $\lbrace p,b_i,b_i+p\rbrace$. The $b_i$ are independent modulo $p$: a relation on three violates the five-column bound on the span of two lines. A relation on four projects the four outside columns of the last two lines to one nonzero frequency on the annihilator of the first two, violating multiplicity at most two in length 55. Their span $W$ with $p$ has dimension five. Project from the span of the first three lines. The frequency of the fourth pair has multiplicity three or four, so besides the nine displayed columns, $W$ contains $\eta=1$ or 2 more. No extra column is in the span of any three lines, so its only possible positions are $\sum_i b_i$ and $p+\sum_i b_i$.

Now $U=W^\perp$ has dimension three and effective length $51-\eta$. At length 49 the multiplicity bound is $49-g(2,28)=7$; all seven frequencies have multiplicity seven and all nonzero weights are 28. At length 50 subtract from eight copies of the simplex, the full set of nonzero functionals. The difference has length six and one positive weight, four. The equation $6\cdot2^{j-1}=4(2^j-1)$ gives rank two. Inversion as in Section 6 gives two copies of each nonzero point of a plane $J_2$. Thus three frequencies have multiplicity six and four have multiplicity eight. Write $J_2^\perp=\langle v\rangle$.

We need a fact about eight rows of four bits. If each bit is balanced and each pair of bits takes all four values equally often, the rows fill an affine hyperplane once. To see this, partition the rows into pairs by their first two bits. The within-pair sign sums of bit three are orthogonal to the constant and the two single-bit characters, hence are a multiple of the checkerboard character. Either bit three is balanced on every pair, or it is the affine sum of the first two bits. In the latter case the fourth bit has sign sums orthogonal to all four characters and is balanced on every pair. Thus some three bits run once through the cube. The remaining bit is a balanced Boolean function of these three, of degree at most two since its weight is even. If nonlinear, its polar rank is two. Its sign transform is supported on an affine plane: the radical difference selects one affine half of the dual, and on it the four coefficients have magnitude four by the two-variable sign-sum calculation in Section 1. Yet the constant and the three unit coefficients vanish by balance. The four remaining frequencies have nonzero vector sum, and cannot form an affine plane. Thus the last bit is affine. The normal mask of the resulting hyperplane has weight three or four by pairwise balance.

Use $z=(b_i(c))_{i=1}^4$ as index on $\ker p$. Its kernel is $U$, so lifts of the unit indices extend to a linear section $y_z$. Define $T_z,s_z$ as in Section 6. This time $\widehat T_z(\xi)=-s_z(\xi)$ for $\xi\ne0$, since $|U|=8$. The weight in $W$ is $w_W(z)=2w(z)+\eta(w(z)\bmod2)$. Averaging outside gives $\sum_xT_z(x)=51-\eta+2w_W(z)-56$.

**Two extra columns.** Indices of weight one or two have slice sum one, so each slice is a singleton indicator. The parity slice at index zero is $1_{\lbrace0\rbrace}$. Move the unit lifts to place all their singletons at zero. By the cubic argument (8), the parity of a two-unit slice differs from the zero-index parity by an affine function. Distinct singleton indicators would differ on two points, impossible for an affine function on three variables. Every singleton is therefore at zero. In every frequency the seven column rows have sign sums $-1$ at all masks of weights one and two. Adjoining a zero row gives the eight-row array just proved to be an affine hyperplane. It contains zero and hence is linear with one of five possible normal masks.

For each such mask $z$, let $E_z$ consist of the nonzero frequencies having this normal. The slice sum is nine and its other coefficients are $1-8\,1_{E_z}$. Inversion gives $T_z(0)=2-|E_z|$, and $T_z(x)=1-\sum_{\xi\in E_z}(-1)^{\xi(x)}$ off zero. Nonnegativity gives $|E_z|\le2$. If equality held, a nonzero point annihilating both frequencies would give $-1$. Seven frequencies cannot be covered by five sets of size at most one.

**One extra column.** For index weights $1,2,3,4$ the sums are $0,2,8,10$. Every unit mask is balanced in each frequency. At a two-unit mask $|s_z|\le2$ since the slice is nonnegative of sum two. Equal bit weights also give $s_z\equiv m(\xi)\pmod4$. Thus the absolute value is two at each multiplicity-six frequency and zero at each multiplicity-eight frequency. The eight-row fact shows that each of the latter has a unique nonconstant mask, of weight three or four, with coefficient of magnitude eight.

At a weight-three index the omitted line forces $T_z\le2$. If a coefficient has magnitude eight, all eight units of mass lie on one affine half, two on each point. This leaves just one nonconstant frequency. At the weight-four mask there cannot be two coefficients of magnitude eight: the two corresponding heavy halves each have mass nine and intersect in two points carrying at least eight units altogether. The values are at most four, and (11) allows at most one four, so two points carry at most seven. At least three of the four multiplicity-eight frequencies must therefore use distinct weight-three masks.

Fix one frequency of multiplicity six and consider its multiset of four-bit rows. The coefficients at those three masks and at every unit mask vanish. Subtract the multiset translated by $1111$. Only the remaining odd mask $z'$ can contribute to this difference, so inversion gives point values $\pm s_{z'}(\xi)/8$. These are integers and $|s_{z'}(\xi)|\le6$. All odd coefficients vanish; the multiset is paired by complementation. The quotient multiset has three rows. Its constant coefficient is three and its six two-unit coefficients have magnitude one. The last coefficient, at $1111$, is odd. Magnitude one would give sum of squared multiplicities $(9+6+1)/8=2$, impossible for three rows. Its magnitude is at most three because it is the sum of three signs, one for each row. Thus it has magnitude three, or six before quotienting.

Finally aggregate $T_{1111}$ over the pairs modulo $\langle v\rangle$ in $U$. The four coefficients are 10 and three numbers of magnitude six. If their three signs have negative product a translation makes all three negative, giving inverse value $(10-18)/4=-2$. Otherwise it makes all positive and the pair sums are $7,1,1,1$. The pairs must be $(4,3)$ and three copies of $(1,0)$ up to order. Outside $J_2$ every coefficient is bounded by the sum of the four absolute pair differences, namely four. In a multiplicity-eight frequency it is zero or has magnitude eight, so all these coefficients vanish. Inversion then makes $T_{1111}$ invariant under $v$, contradicting the unequal pairs.

Both possibilities are exhausted. The initial puncturing and parity extension applied to an arbitrary binary linear code, so the contradiction proves the theorem without an evenness assumption. Zero extension excludes every shorter length as well. ∎

### Acknowledgment

I thank S. Kurz for the ideas on divisibility, local moments, the auxiliary code and the cubic normal form communicated in S. Kurz's unpublished notes (private communication).


## Appendix A. No code of length 58, dimension 7 and distance at least 28

Lean: `Binary58.no29`, `Binary58.no57full`, `Binary58.noLocalSurvivors`, `Binary58.noCode58`. The Python check is `check_length58`.

First suppose a length-29, dimension-6 code of distance at least 14 exists. Evenize as in Section 1. Deleting a zero column would violate $g(6,14)=29$; shortening two equal nonzero columns would violate $g(5,14)=28$. In the resulting projective code the residuals at weights 18, 22, 24 and 26 have lengths 11, 7, 5 and 3, whereas their respective Griesmer bounds are 12, 8, 6 and 5. The remaining nonzero weights are 14, 16, 20 and 28. Calling their counts $a,b,c,d$, the count and the first two moments of $(w-14)/2$ give

$$
 a+b+c+d=63,\qquad b+3c+7d=23,\qquad b+9c+49d=71.
$$

Thus $c+7d=8$, and nonnegativity forces $c=d=1$. Outside a weight-28 word there is only one coordinate, so every nontrivial pair has weight sum at most 30. A weight-20 word would need a partner of weight at least 14. This excludes length 29 and, by parity extension, length 28 at dimension 6 and distance at least 13.

Evenize a putative length-58, dimension-7 code of distance at least 28. A weight-30 residual is now impossible. At most 26 words have weight $2\bmod4$: each contributes at least six to the excess, whose sum is at most $64\cdot58-127\cdot28=156$. But a nonzero quadratic $w/2\bmod2$ on seven variables has weight at least 32. Thus all weights are divisible by four. The effective length is 57 or 58 by Griesmer.

At effective length 57, shortening a repeated column violates $g(6,28)=56$. In this projective case the residual lengths at weights $36,44,48,52$ are $21,13,9,5$ against the bounds $22,14,10,7$. This leaves weights $28,32,40,56$. Over nonzero words $t=(w-28)/4$ has sums $\sum t=23$, $\sum t^2=67$ by (1). Thus $\sum t(t-1)=44$, though every term for $t=0,1,3,7$ is divisible by six.

At effective length 58 the multiplicity bound is $58-g(6,28)=2$. Two distinct doubled columns would give a five-dimensional shortening on at most 54 positions, below $g(5,28)=55$. Thus the number $D$ of equal coordinate pairs is 0 or 1. For multiplicity at most two the three moments are

$$
 S_1=2^{k-1}n,\quad S_2=2^{k-2}\{n(n+1)+2D\},\quad
 S_3=2^{k-3}\{n^2(n+3)+6nD-6B_3\}.
$$

Here $B_3$ counts triples of positions. Each equal pair adds $2^{k-2}$ simultaneous ones to the pair count. Each of its $n-2$ triples with another position adds $2^{k-3}$ to the triple count relative to independence. Substitution in $w^3=w+6\binom w2+6\binom w3$ gives the third formula. Set $k=7,n=58$ and omit zero after shifting the moments. One obtains

$$
 \sum t=39,\qquad \sum t^2=75+4D,\qquad
 \sum t^3=432+3D-3B_3/2. \tag{A1}
$$

Thus $H=B_3/2$ is a nonnegative integer. Weight 52 has residual length six below $g(6,2)=7$. Weight 56 would alone contribute 42 to $\sum t(t-1)=36+4D\le40$. Hence $0\le t\le5$ for nonzero words.

A zero-sum triple spans a plane containing three positions, or four if a member is doubled. Its annihilator has dimension five and effective length $\ell=55$ or 54. Every remaining multiplicity is at most $\ell-g(4,28)=\ell-53$. A nonzero message takes value one at sixteen distinct functionals, so its weight is at most 32 (at most 16 for $\ell=54$). Consequently a word with $\tau=t_c\ge2$ has no zero-sum triple outside its support.

Let $D_0$ be the number of equal outside pairs. On the 63 nontrivial unordered pairs formed by adding $c$, the two identities are

$$
 \sum uv=6-\tau-2D+4D_0,\qquad
 \sum uv(u+v)=7\tau^2-57\tau+33+H-D+4D_0. \tag{A2}
$$

Indeed the outside moments on the quotient have parameters $(58-w(c),6,D_0,0)$ in the order $(n,k,D,B_3)$. Sum $((2\rho+w(c)-56)/4)^j$ on all 64 points for $j=2,3$, subtract the trivial-pair term, and subtract $\sum_{x\ne0}t_x^j-\tau^j$; divide by 2 or 3 respectively.

For $D=0,1$ try each multiplicity $a_i$ of $t=i$, $2\le i\le5$, from zero through $\lfloor(75+4D)/i^2\rfloor$. The first moment and the total 127 determine $a_1,a_0$. Keep nonnegative counts satisfying (A1) with integral $H\ge0$: there are 20 and 22 candidates. For every present $\tau\ge2$ choose $0\le D_0\le D$ and a multiset of positive pair types using values still present after removing $c$. Bound each multiplicity by the first product sum in (A2), and require both sums. Types with a zero entry contribute to neither. Even this relaxation, which ignores the marginal upper bounds, eliminates all candidates for each $D$. This proves $n_2(7,28)\ge59$ independently of van Tilborg's Theorem 3.7. That theorem uses Lemma 2.4 and the distance-26 result of Theorem 3.6, whose proof is referred to the technical report [79-WSK-09](https://pure.tue.nl/ws/portalfiles/portal/1760600/252962.pdf).


## Appendix B. The dimension-seven bound at distance fourteen

Lean: `Binary60.d14_proved`. Its component modules are `D14Reduction`, `D14Spectrum`, `D14Intersections` and `D14Packing` in `Binary60`.

Here is the argument used in the formalization for the lower bound of van Tilborg's Theorem 3.2. Evenize a supposed $[31,7,\ge14]$ code. A zero column together with one nonzero column, or two equal nonzero columns, gives on shortening a code of dimension six and effective length at most 29, excluded in Appendix A (pad by zeros if necessary). Hence the code is projective.

A word of weight 18 would give a residual of length 13, dimension six and distance at least five. Parity extension gives length 14 and distance at least six. Since $g(6,7)=7+4+2+1+1+1=16>14$, the extended code has minimum distance exactly six. The residual of a weight-six word would have length eight, dimension five and distance at least three. The disjoint radius-one balls would require $32(1+8)>2^8$ points. Weight 22 gives a length-nine residual of dimension six and distance at least three, violating $64(1+9)\le2^9$; weight 26 gives length five with dimension six. The remaining weights are $14,16,20,24,28,30$.

There are 127 nonzero words, $\sum w=1984$ and $\sum\binom w2=14880$. Eliminating $A_{14},A_{16}$ gives

$$
 3A_{20}+10A_{24}+21A_{28}+28A_{30}=84.
$$

There is at most one word of weight 30. Its distance from a distinct word of weight at least 20 would be at most $1+(31-20)=12$. Thus its presence would leave only 28 on the left, impossible. Now $3\mid A_{24}$. The seven-point complements of two distinct weight-24 words must be disjoint by minimum distance. Three such words would sum to a word of weight ten, so $A_{24}=0$. Two distinct weight-28 words would be at distance at most six. The moments therefore give precisely

$$
 (A_{14},A_{16},A_{20},A_{28})=(80,19,28,0)\quad\text{or}\quad(72,33,21,1).
$$

Two distinct weight-20 supports meet in 10, 12 or 13 points: their union has at most 31 points and their sum has weight $40-2i\ge14$ for intersection size $i$, giving $9\le i\le13$. The values 9 and 11 would give sum weights 22 and 18, respectively, both excluded above. At $i=13$ the sum has weight 14, and its length-17 residual of dimension six and distance at least seven contains a word of weight 13 on the common points. Taking its residual again would give dimension five on four positions. At $i=10$ the two words and their sum are the three pairwise unions of three disjoint ten-point blocks. Pick a fourth weight-20 word, possible in either distribution. If its block weights are $a,b,c$, each pair sum is at most 12 by the intersection restriction just proved. Then $a+b+c\le18$ although only one coordinate lies outside. Hence all such intersections have size 12.

Fix a word of weight 20. In its residual the other weight-20 words have weight eight on eleven positions and distinct images: equal images would differ by the fixed word, whose addition gives weight 16. The residual distance is at least four. The three-point complements thus share no pair of positions. There are only $\binom{11}2=55$ pairs and each triple uses three, so at most 18 images are possible. This yields $A_{20}\le19$, contradicting both distributions. ∎


## Appendix C. The small-weight period theorem on eight variables

Lean: `Binary60.w8_proved`, `Binary60.cubic_weights6`, `Binary60.Low.normal_form`, `Binary60.Low.layer_total`, `Binary60.Low.rank_table`, `Binary60.Low.model_result`.

**Period theorem (W8).** Let $f\colon\mathbb F_2^8\to\mathbb F_2$ have degree at most three and $0<w(f)<64$, where $w(f)$ counts its ones. Then $f$ has a five-dimensional space of periods, or it has weight 48 and a three-dimensional space of periods, or it has weight 56 and a nonzero period. Here a period $u$ satisfies $f(x+u)=f(x)$ for every $x$. Degree can equivalently be expressed by vanishing of every fourth finite difference. The first alternative has weight 32 because the support is a nonempty union of 32-point cosets. Extending a six-variable function by two unused variables multiplies its weight by four; this proves the six-variable consequence of Section 3.

**Normalization.** In the square-free expansion of $f$ a cubic monomial must occur, by the minimum weight bound in Section 3. Take its three variables as $x_1,x_2,x_3$ and the remaining five as $y$. Set aside the term $x_1x_2x_3$. For each complementary index $i$, the remaining terms containing $x_jx_k$ omit $x_i$ and sum to $x_jx_k L_i(y)$ with $L_i$ affine in $y$. Make the simultaneous substitutions $x_i\mapsto x_i+L_i(y)+1$. This invertible affine shear makes the three quadratic-in-$x$ coefficients equal to one. Subtract $\prod_i(1+x_i)$, the indicator of $x=0$. The residual expression is at most linear in $x$, and the total degree is at most three. In the new coordinates,

$$
 f(x,y)=1_{\{x=0\}}+\sum_{i=1}^3 x_iq_i(y)+b(y),\qquad \deg q_i\le2,\quad\deg b\le3.
$$

Common periods of $q_i,b$ in the $y$-space give periods $(0,u)$ of this model. Apply the linear part of the affine change to carry these directions back to the original space.

**Layer and rank counts.** Put $T=\lbrace y:(q_1(y),q_2(y),q_3(y))\ne0\rbrace$, $B=\operatorname{supp}b$, $t=|T|$, $p=|T\setminus B|$, $s=|B\setminus T|$. On the eight $x$-points at fixed $y$, the layer weights for $(q=0,b=0),(q=0,b=1),(q\ne0,b=0),(q\ne0,b=1)$ are $1,7,5,3$. Only the value at the origin is flipped from an affine function. Thus

$$
 w(f)=32+2t+2p+6s,\qquad t+p+3s<16.
$$

On five variables a quadratic of positive weight below 16 has weight eight or twelve. By the quadratic sign-sum formula the polar ranks are two and four, respectively. Every radical direction preserves the function, since a difference of one would give weight 16. For weight eight the support fills one coset of the three-dimensional radical; for weight twelve there is a one-dimensional period space.

The support of any cubic on five variables has even size and vector sum zero. Indeed the binary sum of the values of any polynomial of degree below five is zero, monomial by monomial; apply this to $b$ and to each $y_i b$. A nonempty cubic support has size at least four. Four distinct points with sum zero form an affine plane.

Let $r=\dim\langle q_1,q_2,q_3\rangle$. Every nonzero member of this span is supported on $T$, hence has weight eight or twelve. For $r>0$, evaluation at a point of $T$ is a nonzero linear form on the span, so exactly $2^{r-1}$ members take value one there. If $n_{12}$ have weight twelve, double counting gives

$$
 2^{r-1}t=8(2^r-1)+4n_{12}.
$$

With $t<16$ the pairs $(t,n_{12})$ are $(8,0),(12,1)$ at rank one; $(12,0),(14,1)$ at rank two; and $(14,0),(15,1)$ at rank three.

**Rank zero.** Here $T$ is empty and $w(f)=32+6|B|<64$. By parity and minimum weight, $B$ is empty or a four-point plane. In the first case all five $y$-directions are periods. In the second the weight is 56 and the plane supplies two directions.

**Rank one.** Let $q$ be the unique nonzero member, with support $T$. The cubic $b+q$ has support $H=B\mathbin{\triangle}T$ of size $p+s$. At $t=12$ its size is below four, so $B=T$; the weight is 56 and a radical direction works. At $t=8$, $T$ is an affine three-space and $|H|+2s<8$. Its possible sizes are zero, four and six. If empty, $w(f)=48$ with three common periods. If four, $H$ is a plane with at most one point outside $T$. Its intersection with $T$ is affine and has at least three points, hence equals $H$. Its plane directions preserve $q,b+q$ and $b$, and $w(f)=56$. If six, $s=0$ and the two points of $T\setminus H$ would sum to zero since $T$ and $H$ each do. This is impossible.

**Ranks two and three.** In the $t=12$ rank-two row all three nonzero functions have weight eight. Choose independent ones with supports $A,C$. Their symmetric difference has size eight, so their intersection is a four-point plane and $A\cup C=T$. The binary vector sum of $T$ is zero by inclusion–exclusion, since $A,C,A\cap C$ each have sum zero. The symmetric difference of $T,B$ has even size below four and vector sum zero. It must be empty. The two directions of $A\cap C$ preserve both generators, their union and $b$. This gives weight 56 with a nonzero period.

In both rows with $t=14$ there are at least two different weight-eight functions. The bound $p+3s<2$ and evenness force $B=T$. Choose two such supports $A,C$. Their symmetric difference is a nonzero member's support of size eight or twelve; their union has size twelve or fourteen and their intersection has size four or two. In the first case the intersection is a plane with vector sum zero. The union thus also has sum zero, leaving two distinct points of $T$ with sum zero. In the second case the union equals $T$, and its zero vector sum forces the two-point intersection to sum to zero. Both are impossible. Finally $t=15$ forces $p=s=0$, violating the even size of $B$. This exhausts the rank table and proves W8. ∎

For the three paired forms of Section 3 with $\mu=1,2,3$, Lean checks weights $32,48,56$ and maximum period dimensions $5,3,1$. The unused coordinates give the lower bounds. For the upper bounds only these three fixed functions are tested: all genuine periods must preserve values at zero, the unit vectors and specified sums of pairs of unit vectors. Exactly $32,8,2$ translations, respectively, pass those probes. The quadratic $x_1x_2$ has weight 64, at the excluded boundary. See `Binary60.paired8_examples`, `Binary60.paired8_maximal` and `Binary60.boundary8_check`.
