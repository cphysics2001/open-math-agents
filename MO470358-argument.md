# The shifted sum of two-squares counts in a fixed residue class

Let $r(n)$ count ordered, signed representations of $n$ by two integer squares. For every fixed $q\ge1$ and residue $a$ there is a nonnegative rational $C_{q,a}$ such that

$$
\sum_{\substack{1\le n\le X\\n\equiv a\pmod q}}r(n)r(n+1)=C_{q,a}X+o(X).
$$

The following deduction uses a published theorem on the distribution of congruence classes in $\mathrm{SL}_2(\mathbb Z)$. It supplies a written answer to the [MathOverflow question](https://mathoverflow.net/questions/470358).

## Turn a representation pair into a matrix

Given $x^2+y^2=n$ and $u^2+v^2=n+1$, form

$$
g=\begin{pmatrix}u+x&v+y\\ y-v&u-x\end{pmatrix}=\begin{pmatrix}A&B\\ C&D\end{pmatrix}.
$$

Then $\det g=1$ and its squared Frobenius norm is $\|g\|_F^2=4n+2$. Conversely, if $g\in\mathrm{SL}_2(\mathbb Z)$ satisfies $A\equiv D\pmod2$ and $B\equiv C\pmod2$, set

$$
x=(A-D)/2,\qquad y=(B+C)/2,\qquad u=(A+D)/2,\qquad v=(B-C)/2.
$$

These are integers, and $u^2+v^2-x^2-y^2=AD-BC=1$. These two constructions are inverse, including signs and order.

Put $m=2q$, and let $G_m$ be the image of $\mathrm{SL}_2(\mathbb Z)$ under reduction modulo $m$. Define $D_{q,a}\subset G_m$ by the two parity conditions above and the condition

$$
((A-D)/2)^2+((B+C)/2)^2\equiv a\pmod q.
$$

Changing any integer lift of an entry by a multiple of $2q$ changes the appropriate half-sums and half-differences by multiples of $q$. Thus this subset is well-defined. If $T=\sqrt{4X+2}$, the sum in the question counts exactly the matrices of norm at most $T$ reducing into $D_{q,a}$, after removing the representations with $n=0$. Their number is four if $a=0$ modulo $q$ and zero otherwise.

## Count each congruence class

Write $N(T)=\#\{g\in\mathrm{SL}_2(\mathbb Z):\|g\|_F\le T\}$. Theorem 3.2 of Nevo and Sarnak applies to $\mathrm{SL}_2$ in its defining representation and to the Frobenius norm. Each residue in $G_m$ is one coset of the principal congruence subgroup. Applying the theorem to that coset and also to level one shows that its count is $N(T)/|G_m|+o(N(T))$. The modulus is fixed, so one may sum over all residues in $D_{q,a}$. [Nevo and Sarnak, *Acta Mathematica* 205 (2010), Theorem 3.2](https://doi.org/10.1007/s11511-010-0057-4)

For the normalization, the identity $2\cosh d(i,gi)=\|g\|_F^2$ makes $N(T)$ the count of matrices moving $i$ a hyperbolic distance at most $R=\operatorname{arcosh}(T^2/2)$. Boca's Corollary 2 with level one gives $N(T)\sim 6e^R\sim 6T^2$. The count here includes both $g$ and $-g$. [Boca, *Quarterly Journal of Mathematics* 58 (2007), Corollary 2 and equation (1.6)](https://arxiv.org/pdf/math/0608078#page=2)

Combining the counts and substituting $T^2=4X+2$ gives

$$
C_{q,a}=24\frac{|D_{q,a}|}{|G_{2q}|}.
$$

For $q=1$, exactly two of the six matrices modulo two satisfy the parity conditions and the formula gives $C_{1,0}=8$. For $4\mid q$ and $a\equiv2,3\pmod4$, every summand vanishes because one of $n,n+1$ is three modulo four. The accompanying Lean file proves this latter vanishing for every cutoff. The application of the matrix counting theorem above is a paper proof.
