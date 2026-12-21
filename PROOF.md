# Complexity Equality for Short Polynomial Progressions and Prime-Characteristic Breakdown

- **Author:** Linh V. H. Le (`Unaffiliated, USA`, ORCID `0009-0009-4743-5806`)
- **Repository:** <https://github.com/linh-math-proofs/polynomial-progression-complexity-equality-length-five>
- **Source problem:** arXiv:2603.18974
- **Zenodo DOI:** <https://doi.org/10.5281/zenodo.25431903>
- **Canonical files:** [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf) · [`RESEARCH_NOTE.tex`](RESEARCH_NOTE.tex) · [`CITATION.cff`](CITATION.cff)

---
## Abstract

We determine the exact degree and characteristic boundaries for low-degree rigidity between scalar and polarized complexity of polynomial progressions, resolving equality through length $\ell = 5$ in characteristic~$0$. First, a box-degree multivariate Hermite--Hasse bound on the ultrametric degree tree yields tropical upper bounds, sharp degree-profile dominance, caterpillar rigidity, and maximal-degree scalar extraction for polarized relations in characteristic~$0$ or exceeding the maximum partial degree. Second, quadratic and characteristic-$0$ cubic diagonal-derivative rigidity show that algebraic complexity at most~$2$ forces equality with polarized complexity in arbitrary length; paired with maximal-degree extraction, all five notions---Weyl, algebraic, polarized, true, and Host--Kra complexity---coincide at every position for all integral progressions of length $\ell \le 5$, forcing any separation to $\ell \ge 6$. Finally, over $\F_p[x]$ for every prime $p \ge 5$, we construct progressions separating sub-$p$ algebraic complexity~$2$ from polarized complexity at least~$3$, including an explicit $128$-term witness over $\F_5[x]$.

\setcounter{tocdepth}{1}

## Introduction and main results

Let $a_1, \dots, a_\ell \in \Q[n]$ be pairwise distinct nonzero *integral* polynomials ($a_j(\Z) \subseteq \Z$ and $a_j(0) = 0$, so that each $a_j$ and each difference $a_i - a_j$, $i \neq j$, is nonconstant). A central question in ergodic Ramsey theory and higher-order Fourier analysis, Problem~33 of Kuca's survey~\cite[Section~6.2]{Kuc26}, asks whether the algebraic relations governing the polynomial progression
\begin{equation}
  \vec{P}(m, n) = \bigl(m,\; m + a_1(n),\; \dots,\; m + a_\ell(n)\bigr)
\end{equation}
determine its optimal Host--Kra characteristic factor. In the form of the long-standing conjecture of Bergelson--Leibman--Lesigne~\cite[Section~0.B]{BLL07} and Leibman~\cite[Section~0.10]{L10} (see also Kuca~\cite[Conjecture~1.9]{Kuc23}), the question is whether the Weyl and Host--Kra complexities defined below always coincide. This had been verified for $\ell \le 3$ by Frantzikinakis~\cite{Fr08} and for all homogeneous progressions---including all progressions of global algebraic complexity at most~$1$---by Kuca~\cite[Theorem~1.11]{Kuc23}, yet remained open even for $\ell = 4$.

Setting $N := \ell + 1$ and $a_0 := 0$, Kuca~\cite[Theorem~1.18]{Kuc23} showed that the *Weyl complexity* $\cW_i(\vec{P})$ equals the *algebraic complexity* $\cA_i(\vec{P})$, the maximum degree $\deg Q_i$ occurring in any scalar polynomial identity
\[
  \sum_{j=0}^\ell Q_j\bigl(m + a_j(n)\bigr) = 0 \qquad (Q_j \in \Q[t]).
\]
More recently, Gupta~\cite[Theorem~1.2]{Gup26} proved that the prime-field Gowers-norm *true complexity* $\cT_i(\vec{P})$ and the totally ergodic *Host--Kra complexity* $\HK_i(\vec{P})$ both coincide with the *polarized complexity* $\Pi_i(\vec{P})$, the maximum total degree $\deg_{\mathrm{tot}} R_i$ occurring in any tensor-product identity
\[
  \sum_{j=0}^\ell R_j\bigl(m_1 + a_j(n_1),\; \dots,\; m_h + a_j(n_h)\bigr) = 0 \qquad (h \ge 1,\; R_j \in \Q[U_1, \dots, U_h]).
\]
Together, these identifications turn the Weyl--Host--Kra conjecture into the purely algebraic question of whether $\cA_i(\vec{P}) = \Pi_i(\vec{P})$, that is, whether every tensor-product relation of total degree~$D$ at position~$i$ yields a scalar relation of the same degree there.

Gupta~\cite[Lemma~2.1 and Corollary~2.2]{Gup26} settled Problem~34 of Kuca's survey~\cite[Section~6.2]{Kuc26} by proving the uniform polarized upper bound $\Pi_i(\vec{P}) \le \ell - 1$ via confluent Vandermonde derivative matrices. Our companion paper~\cite{Le26} gave an independent matrix-free Hermite--Hasse proof of the scalar bound $\cA_i(\vec{P}) \le \ell - 1$ together with sharp scalar degree-profile dominance and Hilbert-function/affine-pencil rigidity. The present paper develops the polarized ultrametric tropical tree theory, valid when the characteristic is~$0$ or exceeds the maximum partial degree, together with polarized degree-profile dominance and maximal-degree rigidity.

Surprisingly, Gupta~\cite[Theorem~1.4 and Lemma~8.1]{Gup26} refuted universal equality by constructing, via an asymptotic probabilistic argument, a finite progression of very large length with $\cA_i(\vec{P}) = 3 < 4 = \Pi_i(\vec{P})$.

In this paper we determine the exact boundary of low-degree equality in both complexity degree ($\cA_i \le 2$ versus $\cA_i = 3$) and characteristic ($\charK = 0$ versus $\charK = p \ge 5$), and prove that $\cA_i$ and $\Pi_i$ (and hence all five complexity notions) agree at every position for all lengths $\ell \le 5$ in characteristic~$0$, pushing any separation to $\ell \ge 6$.

### Setup and notation

Throughout, let $K$ be a field, let $N \ge 2$ be an integer, and let $R_0$ be a commutative $K$-algebra containing a unital $K$-subalgebra $R$. Fix $b \in R_0$, $c_1, \dots, c_N \in K^\times$ and $\tilde{a}_1, \dots, \tilde{a}_N \in R$, and put $P_j := c_j(b + \tilde{a}_j) \in R_0$ ($1 \le j \le N$). We work under either of the following two algebraic hypotheses:

  
- **Setting~Poly (Polynomial rings):** $R = K[x_1, \dots, x_s]$ ($s \ge 1$), $\tilde{a}_i - \tilde{a}_j \notin K$ for all $1 \le i < j \le N$, and $b \in R_0$ is transcendental over $K(\tilde{a}_1, \dots, \tilde{a}_N)$. We equip $\{1, \dots, N\}$ with the ultrametric $\delta(i, j) := \deg_{\mathbf{x}}(\tilde{a}_i - \tilde{a}_j) \ge 1$ ($i \neq j$), $\delta(i, i) := 0$.
  
- **Setting~Laur (Nonnegative-degree Laurent subalgebras):** $R \subseteq K((t^{-1}))$ is a unital $K$-subalgebra satisfying $R \cap t^{-1} K[[t^{-1}]] = \{0\}$, $\tilde{a}_i - \tilde{a}_j \notin K$ for all $1 \le i < j \le N$, and $b \in R_0$ is transcendental over $K(\tilde{a}_1, \dots, \tilde{a}_N)$. Writing $\deg_\infty(\sum_{a \le d} c_a t^a) := d$ when $c_d \neq 0$ and $\deg_\infty(0) := -\infty$, we set $\delta(i, j) := \deg_\infty(\tilde{a}_i - \tilde{a}_j) \ge 1$ ($i \neq j$), $\delta(i, i) := 0$. Setting~Laur includes $R = K[t]$ as well as the affine coordinate ring $R = \mathcal{O}_C(C \setminus \{\infty\})$ of any smooth projective irreducible curve $C$ over $K$ with a $K$-rational point $\infty \in C(K)$, embedded via a local uniformizer $t^{-1}$ at~$\infty$.

For the progression~(eq:progression), take $K = \Q$, $R = \Q[n]$, $R_0 = \Q[m, n]$, $b = m$, $c_j = 1$, and $\tilde{a}_j := a_{j-1}(n)$, so that $P_j = m + a_{j-1}(n)$ for $1 \le j \le N = \ell + 1$; this is Setting~Laur with $R = \Q[n]$, and equally Setting~Poly with $s = 1$.

We allow an arbitrary field~$K$ so that the characteristic-$0$ rigidity of Theorem~(thm:length-five) and the $\F_p[x]$ breakdown of Theorem~(thm:char-p-breakdown) live in one framework; the hypothesis $\charK(K) = 0$ or $\charK(K) > B$ below marks where the Hermite--Hasse binomials of Lemma~(lem:multi-hh) stay invertible. The weighted-degree proof of Section~(sec:polarized-tropical) runs in Setting~Laur, and Setting~Poly reduces to it via $\mathbf{x} \mapsto \mathbf{u} t$, which preserves~$\delta$; since that proof uses $R$ only through $\deg_\infty$ and a monic basis, curve coordinate rings come at no extra cost.

For an integer $h \ge 1$, write $\mathbf{U} := (U_1, \dots, U_h)$. For $R_j \in K[\mathbf{U}]$, we adopt the convention $\deg_{\mathrm{tot}}(0) := -1$, so that the zero polynomial has degree~$-1$. For each $1 \le j \le N$ and $1 \le l \le h$, define $P_j^{(l)} := 1^{\otimes(l-1)} \otimes P_j \otimes 1^{\otimes(h-l)} \in R_0^{\otimes_K h}$. For each coordinate $1 \le i \le N$, define the *scalar* and *polarized complexities* of $P = (P_1, \dots, P_N)$ in $\Z_{\ge 0} \cup \{\infty\}$ by
\begin{align}
  \cA_i(P) &:= \sup\Bigl(\{0\} \cup \Bigl\{ \deg Q_i : Q_1, \dots, Q_N \in K[t],\; \sum_{j=1}^N Q_j(P_j) = 0 \Bigr\}\Bigr),  \\
  \Pi_i(P) &:= \sup\Bigl(\{0\} \cup \Bigl\{ \deg_{\mathrm{tot}} R_i : h \ge 1,\; R_1, \dots, R_N \in K[\mathbf{U}], \nonumber \\
  &\hspace{13em} \sum_{j=1}^N R_j\bigl(P_j^{(1)}, \dots, P_j^{(h)}\bigr) = 0 \Bigr\}\Bigr). 
\end{align}
By Theorem~(thm:polarized-tropical)(a), both suprema in~(eq:def-A) and~(eq:def-Pi) are finite maxima at most $N - 2$ whenever $\charK(K) = 0$. When $\charK(K) = p > 0$, we denote by $\cA_i^{< p}(P)$ and $\Pi_i^{< p}(P)$ the sub-$p$ counterparts restricting to relations with $\max_j \deg Q_j < p$ and $\max_j \deg_{\mathrm{tot}} R_j < p$, respectively, which always take finite maxima strictly less than~$p$.

The ultrametric inequality $\delta(i, k) \le \max(\delta(i, j), \delta(j, k))$ organizes $\{1, \dots, N\}$ into the *ultrametric degree tree* $\fT = \fT(\tilde{a}_1, \dots, \tilde{a}_N)$, which records the degree scales at which the shifts separate; these are exactly the scales at which a relation must cancel. Its leaves are the singletons $\{j\}$ with splitting degree $d_{\{j\}} := 0$, and each internal node $C \subseteq \{1, \dots, N\}$ ($|C| \ge 2$) has splitting degree $d_C := \max_{i \neq j \in C} \delta(i, j) \ge 1$ and children $C_1, \dots, C_r$ ($r \ge 2$, $d_{C_u} < d_C$) given by the equivalence classes of $\delta(i, j) < d_C$. Its combinatorial *tropical capacity* $\cB_i^{\mathrm{trop}}(\tilde{a}_1, \dots, \tilde{a}_N)$ is defined in Definition~(def:tropical).

### Main theorems

Our first theorem extends the Hermite--Hasse peeling of~\cite[Lemma~2.1]{Le26} to a polarized ultrametric tropical tree certificate for arbitrary polarized relations, weakens the characteristic assumption from total degree to maximum partial degree, and characterizes equality at the maximal degree $D = N - 2$.

**Theorem (Polarized tropical bounds and maximal-degree rigidity).** 
Under Setting~\textup{Poly} or Setting~\textup{Laur} with $N \ge 2$ and $h \ge 1$, let $R_1, \dots, R_N \in K[U_1, \dots, U_h]$ be polynomials not all zero satisfying
\[
  \sum_{j=1}^N R_j\bigl(P_j^{(1)}, \dots, P_j^{(h)}\bigr) = 0 \qquad \text{in } R_0^{\otimes_K h}.
\]
Set $B := \max_{1 \le j \le N,\, 1 \le l \le h} \deg_{U_l} R_j$ and $D := \max_{R_j \neq 0} \deg_{\mathrm{tot}} R_j$. If $\charK(K) = 0$ or $\charK(K) > B$, then:

  
- *Universal tropical admissibility and bound.* Setting $m_j := \deg_{\mathrm{tot}} R_j$, the degree profile $\mathbf{m} = (m_1, \dots, m_N)$ is tropically $\fT$-admissible \textup{(}Definition~\textup{(def:tropical))}, and for every $1 \le i \le N$,
  \[
    \deg_{\mathrm{tot}} R_i \;\le\; \cB_i^{\mathrm{trop}}(\tilde{a}_1, \dots, \tilde{a}_N) \;\le\; \cB^{\mathrm{trop}}(\tilde{a}_1, \dots, \tilde{a}_N) \;\le\; N - 2.
  \]
  
- *Polarized sharp degree-profile dominance.* Letting $I^+ := \{j : R_j \neq 0\}$, we have $D \le |I^+| - 2 \le N - 2$. If $D \ge 1$, then for every integer $1 \le u \le D$ at least $D - u + 3$ indices $j \in \{1, \dots, N\}$ satisfy $\deg_{\mathrm{tot}} R_j \ge u$.
  
- *Polarized maximal-degree rigidity \textup{(*$\Pi = N - 2$ implies $\cA = N - 2$\textup{)}.} If $N \ge 3$ and $D = N - 2$, then:
  

    
- *Caterpillar rigidity and exact weight law.* Every $R_j$ is nonconstant, and $\fT$ is a caterpillar tree with a unique spine $\{1, \dots, N\} = C^{(0)} \supsetneq C^{(1)} \supsetneq \cdots \supsetneq C^{(L)}$ \textup{(}$L \ge 0$\textup{)} of strictly decreasing splitting degrees $d_0 > d_1 > \cdots > d_L \ge 1$. For each $0 \le \nu \le L - 1$, we have $C^{(\nu)} = C^{(\nu+1)} \sqcup \Omega_\nu$, where every child of $C^{(\nu)}$ other than $C^{(\nu+1)}$ is a singleton \textup{(}$|\Omega_\nu| \ge 1$\textup{)}, all $j \in \Omega_\nu$ share a common degree $q_\nu := \deg_{\mathrm{tot}} R_j \in \{1, \dots, N - 3\}$, and $|C^{(\nu+1)}| \ge 3$. At the bottom spine cluster $C^{(L)}$ \textup{(}every child a singleton, $|C^{(L)}| \ge 3$\textup{)}, every $j \in C^{(L)}$ satisfies $\deg_{\mathrm{tot}} R_j = N - 2$. Setting $q_L := N - 2$, every spine transition $0 \le \nu \le L - 1$ obeys
    \begin{equation}
      q_\nu d_\nu \;=\; q_{\nu+1} d_{\nu+1} + \bigl(N - 1 - |C^{(\nu+1)}|\bigr)(d_\nu - d_{\nu+1}).
    \end{equation}
    
- *Full-branching pencil rigidity.* If $L = 0$ \textup{(}i.e., $\delta(i, j) = d_0$ for all $i \neq j$\textup{)}, then $(\tilde{a}_1, \dots, \tilde{a}_N)$ is a $1$-dimensional affine pencil over $K$ in $R$: there exist $g_0 \in R$, $\Phi \in R \setminus K$, pairwise distinct $\alpha_1, \dots, \alpha_N \in K$, and constants $\gamma_1, \dots, \gamma_N \in K$ such that $\tilde{a}_j = g_0 + \alpha_j \Phi + \gamma_j$ for all $1 \le j \le N$.
    
- *Scalar extraction.* In every case \textup{(}$L \ge 0$\textup{)}, there exist univariate polynomials $Q_1, \dots, Q_N \in K[t]$ satisfying $\sum_{j=1}^N Q_j(P_j) = 0$ in $R_0$, $\max_j \deg Q_j = N - 2$, and $\deg Q_j = N - 2$ for every $j \in C^{(L)}$.
  

### Two examples

The arithmetic progression $P_j = m + (j - 1) n$ \textup{(}$1 \le j \le N$\textup{)} has $\delta(i, j) = 1$ for all $i \neq j$, so $\fT$ is a single internal node \textup{(}$L = 0$\textup{)} and $(\tilde{a}_j)$ is the affine pencil of Theorem~(thm:polarized-tropical)(c)(ii) with $\alpha_j = j - 1$. The Lagrange identity
\begin{equation}
  \sum_{j=1}^N (-1)^{j-1} \binom{N-1}{j-1} \bigl(m + (j - 1) n\bigr)^{N-2} = 0,
\end{equation}
an $(N-1)$-st finite difference of a polynomial of degree $N - 2$, gives $\cA_i = \Pi_i = N - 2$ at every~$i$, so the bound $N - 2$ in Theorem~(thm:polarized-tropical)(a) is sharp.

The progression $(m, m + n, m + 2n, m + n^2)$ \textup{(}$N = 4$\textup{)} is the smallest caterpillar with $L = 1$ ($N = 4$ is minimal, since $|C^{(1)}| \ge 3$ forces $N \ge 4$): here $C^{(1)} = \{1, 2, 3\}$ with $d_1 = 1$, and $\Omega_0 = \{4\}$ with $d_0 = 2$. The identity
\[
  m^2 - 2(m + n)^2 + (m + 2n)^2 - 2(m + n^2) + 2m = 0
\]
has degree $2 = N - 2$ at every position of $C^{(1)}$ and degree $q_0 = 1$ at the outlier, and the weight law~(eq:weight-law) reads $q_0 d_0 = q_1 d_1 + 0$, that is, $1 \cdot 2 = 2 \cdot 1$. In general, (eq:weight-law) says that the top weight $q_\nu d_\nu$ at which the children of $C^{(\nu)}$ cancel equals the top weight $q_{\nu+1} d_{\nu+1}$ of its spine child raised by $k(d_\nu - d_{\nu+1})$, where $k = N - 1 - |C^{(\nu+1)}|$ is the top degree in the shift variable that survives at the child.

Our second theorem proves quadratic and characteristic-$0$ cubic rigidity and combines them with Theorem~(thm:polarized-tropical)(c) to establish complete five-way complexity equality through length $\ell = 5$.

**Theorem (Complete complexity equality for length $\le 5$ in characteristic~$0$).** 
Under Setting~\textup{Poly} or Setting~\textup{Laur} with $N \ge 2$ over a field $K$:

  
- *Quadratic and sharp cubic diagonal-derivative rigidity.* Fix $1 \le i \le N$.
  

    
- Suppose $h \ge 1$ and $R_1, \dots, R_N \in K[U_1, \dots, U_h]$ satisfy the polarized relation $\sum_{j=1}^N R_j(P_j^{(1)}, \dots, P_j^{(h)}) = 0$ in $R_0^{\otimes_K h}$ with $\deg_{\mathrm{tot}} R_i \ge d \in \{1, 2\}$, and $\charK(K) = 0$ or $\charK(K) > B := \max_{j,l} \deg_{U_l} R_j$. Then there exist $Q_1, \dots, Q_N \in K[t]$ with $\sum_{j=1}^N Q_j(P_j) = 0$, $\deg Q_i = d$, and $\max_j \deg Q_j \le \max_j \deg_{\mathrm{tot}} R_j - (\deg_{\mathrm{tot}} R_i - d)$. In particular, for every prime $p \ge 2$, the bound $\cA_i^{< p}(P) \le 1$ implies $\Pi_i^{< p}(P) = \cA_i^{< p}(P)$.
    
- When $\charK(K) = 0$, the condition $\Pi_i(P) \ge d$ implies $\cA_i(P) \ge d$ for every $d \in \{1, 2, 3\}$. Consequently,
    \[
      \cA_i(P) \le 2 \;\Longrightarrow\; \Pi_i(P) = \cA_i(P).
    \]
  

  
- *Complete equality for $2 \le N \le 6$ ($1 \le \ell \le 5$; Problem~$33$ of~\cite{Kuc26* for $\ell \le 5$).} When $\charK(K) = 0$ and $2 \le N \le 6$, we have $\cA_i(P) = \Pi_i(P)$ at every coordinate $1 \le i \le N$. Moreover, for every integral polynomial progression $\vec{P}(m, n) = (m, m + a_1(n), \dots, m + a_\ell(n))$ of any length~$\ell \ge 1$, with pairwise distinct nonzero polynomials $a_1, \dots, a_\ell \in \Q[n]$ satisfying $a_j(\Z) \subseteq \Z$ and $a_j(0) = 0$, every coordinate $0 \le i \le \ell$ obeys
  \begin{equation}
    \cW_i(\vec{P}) = \cA_i(\vec{P}) \;\le\; \Pi_i(\vec{P}) = \cT_i(\vec{P}) = \HK_i(\vec{P}) \;\le\; \cB_i^{\mathrm{trop}}(\vec{P}) \;\le\; \ell - 1;
  \end{equation}
  furthermore, $\cW_i(\vec{P}) \le 2$ if and only if $\HK_i(\vec{P}) \le 2$, and whenever $\ell \le 5$,
  \begin{equation}
    \cW_i(\vec{P}) = \cA_i(\vec{P}) = \Pi_i(\vec{P}) = \cT_i(\vec{P}) = \HK_i(\vec{P}) \qquad (0 \le i \le \ell).
  \end{equation}
  Hence any separation $\cA_i(\vec{P}) < \Pi_i(\vec{P})$ in characteristic~$0$ requires $\ell \ge 6$ \textup{(}\mbox{$N \ge 7$}\textup{)}.

By Theorems~(thm:polarized-tropical)(a),(c) and~(thm:length-five)(a)(ii), at length $\ell = 6$ the sole remaining open case for equality is $\cA_i(\vec{P}) = 3 < 4 = \Pi_i(\vec{P})$. The characteristic-$0$ assumption in Theorem~(thm:length-five)(a)(ii) is not a technical artifact: our third theorem shows that cubic diagonal-derivative rigidity fails strictly over $\F_p[x]$ for every prime $p \ge 5$, even when both total degree and partial degree lie strictly below~$p$.

**Theorem (Universal positive-characteristic breakdown).** 
For every prime $p \ge 5$, there exist an integer $\kappa \ge 1$ \textup{(}putting $N := 2^\kappa$\textup{)}, pairwise essentially distinct polynomials $F_1, \dots, F_N \in \F_p[x]$ with $F_j(0) = 0$, and signs $\beta_1, \dots, \beta_N \in \{\pm 1\} \subset \F_p^\times$ such that:

  
- the polarized antisymmetric cubic identity
  \[
    \sum_{j=1}^N \beta_j \Bigl(\bigl(m_1 + F_j(x_1)\bigr)^2 \bigl(m_2 + F_j(x_2)\bigr) - \bigl(m_1 + F_j(x_1)\bigr)\bigl(m_2 + F_j(x_2)\bigr)^2\Bigr) = 0
  \]
  holds in $\F_p[m_1, m_2, x_1, x_2]$ \textup{(}total degree $3 < p$ and maximum partial degree $2 < p$\textup{)}, together with $\sum_{j=1}^N \beta_j (m + F_j(x))^2 = 0$ in $\F_p[m, x]$;
  
- there exists no scalar identity $\sum_{j=1}^N Q_j(m + F_j(x)) = 0$ in $\F_p[m, x]$ satisfying $3 \le \max_j \deg Q_j \le p - 1$.

Consequently, setting $F := (m + F_1(x), \dots, m + F_N(x))$, we have $\cA_i^{< p}(F) = 2 < 3 \le \Pi_i^{< p}(F)$ at every coordinate $1 \le i \le N$. For $p = 5$, this separation is realized explicitly with $N = 128$ on $\F_2^7$ \textup{(}Proposition~\textup{(prop:f5-witness))}.

The restriction $p \ge 5$ is forced by $3 < p$, since $\Pi_i^{< p} < p$ by definition.

### Proof architecture

Lemma~(lem:multi-hh), a box-degree multivariate Hermite--Hasse bound valid when $\charK(K) = 0$ or $\charK(K) > B$, controls how much cancellation a sum of shifted polynomials can achieve; propagated cluster by cluster up the ultrametric degree tree, it gives $\Pi_i \le N - 2$ and the degree-profile dominance of Theorem~(thm:polarized-tropical)(a)--(b). At the extremal value $\Pi_i = N - 2$ every step of this propagation is tight, which forces the tree to be a caterpillar with some spine depth $L \ge 0$ and yields a scalar relation of degree $N - 2$ (Theorem~(thm:polarized-tropical)(c)) in one of two ways. When $L = 0$, tightness forces the shifts to form a $1$-dimensional affine pencil, and a univariate Lagrange identity gives the scalar relation directly. When $L \ge 1$, the common top-degree form of the bottom-cluster polynomials has the same exponent in every variable it involves, so restricting to a minimal tensor support (the variables of one monomial) leaves a single monomial that survives on the diagonal.

Below the extremal degree, Hasse derivatives lower $\deg_{\mathrm{tot}} R_i$ to any $d \le 3$, and restricting to a minimal set of at most $d$ tensor slots and multiplying them together yields a scalar relation with $\deg Q_i = d$, unless the top part is the diagonal-vanishing cubic $u^2 v - u v^2$; in characteristic~$0$ this last case is handled by differentiating one slot and integrating back (Theorem~(thm:length-five)(a)). Since the only value $\Pi_i > 3$ permitted by $N \le 6$ is $\Pi_i = 4 = N - 2$, these two mechanisms together cover every $\ell \le 5$. Theorem~(thm:char-p-breakdown) shows that the characteristic-$0$ integrate-back step at degree~$3$ cannot be removed: over $\F_p[x]$ a mod-$p$ cancellation among degree-$p$ triples, encoded on Walsh characters and protected by a probabilistic covering-avoidance set and base-$p$ digit isolation, defeats it for every $p \ge 5$.

## Hasse derivatives and tropical tree certificates

For any field $K$ and integer $s \ge 0$, the $s$-th *Hasse derivative* $D_x^{(s)} \colon K[x] \to K[x]$ is the $K$-linear map
\[
  D_x^{(s)}\Bigl(\sum_{r \ge 0} c_r x^r\Bigr) := \sum_{r \ge s} \binom{r}{s} c_r x^{r - s}.
\]
From $(x + y)^r = \sum_s \binom{r}{s} x^{r-s} y^s$ one gets $f(x + y) = \sum_{s \ge 0} (D_x^{(s)} f)(x)\, y^s$, so $D_x^{(s)}$ commutes with translations $x \mapsto x + \alpha$, and if $f(x) = (x - \alpha)^d g(x)$, then $(D_x^{(s)} f)(\alpha) = 0$ for $0 \le s < d$ and $(D_x^{(d)} f)(\alpha) = g(\alpha)$.

In $h \ge 1$ variables, for $\mathbf{s} = (s_1, \dots, s_h) \in \Z_{\ge 0}^h$, we set $|\mathbf{s}| := \sum_{l=1}^h s_l$ and $D_{\mathbf{x}}^{(\mathbf{s})} := D_{x_1}^{(s_1)} \cdots D_{x_h}^{(s_h)}$ on $K[x_1, \dots, x_h]$.

*Why the certificate records two numbers.* Cancellation in an inhomogeneous progression happens one degree scale $d_C$ at a time. In Section~(sec:polarized-tropical), each cluster $C \in \fT$ carries a centered cluster sum in shift variables $\mathbf{y}$ (standing for the transcendental generator~$b$), graded by the weighted degree $\deg_\infty + d_C \deg_{\mathbf{y}}$; then $W_C$ is its top weight and $k_C$ the largest $\mathbf{y}$-degree surviving at that weight. The top weight alone does not suffice: re-weighting a term of $\mathbf{y}$-degree~$k$ from a child scale $d_u$ to the parent scale $d_C > d_u$ adds $k(d_C - d_u)$, so a child contributes at weight at least $W_{C_u} + k_{C_u}(d_C - d_u)$, which is what laws~(T1)--(T2) below encode.

**Definition (Tropical tree certificates and ultrametric capacity).** 
Let $\fT$ be an ultrametric degree tree on $\{1, \dots, N\}$ ($N \ge 1$). Given a leaf degree profile $\mathbf{m} = (m_1, \dots, m_N) \in \Z_{\ge -1}^N$, write $M_C := \max_{j \in C} m_j$ for each node $C \in \fT$. We call $\mathbf{m}$ *tropically $\fT$-admissible* if each node $C \in \fT$ can be marked either *inactive* ($W_C := -\infty$) or *active* with integers $(W_C, k_C)$ satisfying $0 \le k_C \le M_C$ and $k_C d_C \le W_C \le M_C d_C$, obeying the following two laws.

*Root and leaf laws.* The root $C_{\mathrm{root}} = \{1, \dots, N\}$ is inactive ($W_{\mathrm{root}} = -\infty$). Each leaf $\{j\}$ ($d_{\{j\}} = 0$) is active if and only if $m_j \ge 0$, in which case $W_{\{j\}} = 0$ and $k_{\{j\}} = m_j$.

*Node transition law.* Let $C \in \fT$ be an internal node ($|C| \ge 2$) with splitting degree $d_C \ge 1$, children $C_1, \dots, C_r$ of splitting degrees $d_u := d_{C_u} < d_C$, and active child set $U_{\mathrm{nz}} := \{u : W_{C_u} \ge 0\}$. If $U_{\mathrm{nz}} = \emptyset$, then $W_C = -\infty$. If $U_{\mathrm{nz}} \neq \emptyset$, then there exist a nonempty subset $U_* \subseteq U_{\mathrm{nz}}$ and an integer $W_* = q d_C + \varepsilon \ge 0$ with $q := \lfloor W_* / d_C \rfloor \in \Z_{\ge 0}$ and $0 \le \varepsilon < d_C$ such that:

  
-  $W_{C_u} + k_{C_u}(d_C - d_u) \le W_* - 1$ for every $u \in U_{\mathrm{nz}} \setminus U_*$;
  
-  $W_{C_u} + k_{C_u}(d_C - d_u) \le W_* \le M_{C_u} d_C$ and $W_{C_u} \ge q d_u + \varepsilon$ for every $u \in U_*$;
  
-  there exists $k_{\mathrm{top}} \in \{-1, 0, \dots, q\}$ satisfying
  \begin{equation}
    k_{\mathrm{top}} \;\ge\; q + 1 - \sum_{u \in U_*} \left(\left\lfloor \frac{W_{C_u} - q d_u - \varepsilon}{d_C - d_u} \right\rfloor + 1\right)
  \end{equation}
  such that either $k_{\mathrm{top}} \ge 0$, $C$ is active, $W_C = W_*$, and $k_C = k_{\mathrm{top}}$; or $k_{\mathrm{top}} = -1$ and either $W_C = -\infty$ or $C$ is active with $0 \le W_C \le W_* - 1$.

For each $i \in \{1, \dots, N\}$, define the *tropical capacity*
\[
  \cB_i^{\mathrm{trop}}(\fT) := \max\bigl(\{0\} \cup \{m_i : \mathbf{m} \in \Z_{\ge -1}^N \text{ is tropically } \fT\text{-admissible}\}\bigr)
\]
and $\cB^{\mathrm{trop}}(\fT) := \max_{1 \le i \le N} \cB_i^{\mathrm{trop}}(\fT)$, writing $\cB_i^{\mathrm{trop}}(\tilde{a}_1, \dots, \tilde{a}_N) := \cB_i^{\mathrm{trop}}(\fT(\tilde{a}_1, \dots, \tilde{a}_N))$.

*The floor in~(eq:T3*.) For~(T3), consider a term of $d_C$-weight $W_* = q d_C + \varepsilon$ and $\mathbf{y}$-degree $p_u$; it has $d_u$-weight $W_* - p_u(d_C - d_u) \le W_{C_u}$. Hence the floor in~(eq:T3) bounds the degree gap $q - p_u$ that enters the shifted-sum bound of Lemma~(lem:multi-hh), which is how~(T3) arises.

*The one-node case.* If $\fT$ is a single internal node $C$ with splitting degree $d_C$ and $N$ leaf children, then~(T1)--(T2) force $U_*$ to be the set of leaves of maximal degree $M_C$, with $q = M_C$ and $\varepsilon = 0$. Every floor term in~(eq:T3) is then $0$, so~(T3) reads $k_{\mathrm{top}} \ge M_C + 1 - |U_*|$, and the inactive root ($k_{\mathrm{top}} = -1$) gives $M_C \le |U_*| - 2 \le N - 2$. This is the classical Lagrange--Vandermonde count, attained by the arithmetic progression~(eq:ap-lagrange); the general certificate iterates it over the degree scales of~$\fT$. The tree-dependent capacity can lie strictly below this uniform bound: for $(m, m + n, m + n^2)$ \textup{(}$N = 3$\textup{)}, the root has splitting degree~$2$ with children $\{1, 2\}$ \textup{(}$d = 1$\textup{)} and $\{3\}$, and a direct check of Definition~(def:tropical) gives $\cB_i^{\mathrm{trop}} = 0 < 1 = N - 2$ at every~$i$, so Theorem~(thm:polarized-tropical)(a) alone gives $\Pi_i = 0$.

The analytic engine validating~(eq:T3) is the following box-degree multivariate generalization of the univariate Hermite--Hasse shifted-sum bound~\cite[Lemma~2.1]{Le26} (recovered at $h = 1$). Bounding each partial degree $\deg_{T_l} P_u \le q_l$ separately causes the binomial multipliers to factor as $\prod_{l=1}^h \binom{q_l}{a_l}$, requiring only $\charK(K) = 0$ or $\charK(K) > \max_l q_l$ rather than $\charK(K) > \sum_l q_l$.

**Lemma (Box-degree multivariate Hermite--Hasse shifted-sum bound).** 
Let $K$ be a field, let $h \ge 1$ and $q_1, \dots, q_h \in \Z_{\ge 0}$ with $q := \sum_{l=1}^h q_l$, and assume $\charK(K) = 0$ or $\charK(K) > \max_{1 \le l \le h} q_l$. Let $\alpha_1, \dots, \alpha_r \in K$ ($r \ge 1$) be pairwise distinct, and let $P_1, \dots, P_r \in K[T_1, \dots, T_h] \setminus \{0\}$ satisfy $\deg_{T_l} P_u \le q_l$ for all $1 \le l \le h$ and $p_u := \min \{|\mathbf{k}| : [\mathbf{T}^{\mathbf{k}}] P_u(\mathbf{T}) \neq 0\}$ for each $1 \le u \le r$. Then $S(\mathbf{T}) := \sum_{u=1}^r P_u(T_1 + \alpha_u, \dots, T_h + \alpha_u) \in K[T_1, \dots, T_h]$ satisfies
\begin{equation}
  \deg_{\mathrm{tot}}(S) \;\ge\; q + 1 - \sum_{u=1}^r (q - p_u + 1).
\end{equation}

**Proof.** 
We argue by duality: the vanishing of the top $\sigma$ homogeneous parts of~$S$ says that a Hermite-type functional~$\Lambda$ built from the coefficients of the~$P_u$ annihilates every box polynomial of total degree $< \sigma$, and a product of powers of the $(x_l - \alpha_u)$ of total degree $\mu - 1$ on which $\Lambda$ is nonzero then forces $\mu - 1 \ge \sigma$.

Write $\mathbf{q} := (q_1, \dots, q_h)$ and $[\mathbf{0}, \mathbf{q}] := \{\mathbf{k} \in \Z_{\ge 0}^h : k_l \le q_l \text{ for all } l\}$. Put $\tau_u := q - p_u \in \{0, \dots, q\}$, $\mu := \sum_{u=1}^r (\tau_u + 1) \ge 1$, and $\sigma := q - \deg_{\mathrm{tot}}(S) \in \{0, \dots, q + 1\}$; we must show $\mu - 1 \ge \sigma$. If $\mu - 1 \ge q + 1$, this is immediate, so assume $\mu - 1 \le q$.

Every nonzero coefficient $c_{u, \mathbf{k}} := [\mathbf{T}^{\mathbf{k}}] P_u(\mathbf{T})$ satisfies $\mathbf{k} \in [\mathbf{0}, \mathbf{q}]$ and $|\mathbf{k}| \ge p_u$, so $\mathbf{s} := \mathbf{q} - \mathbf{k}$ lies in $[\mathbf{0}, \mathbf{q}]$ with $|\mathbf{s}| \le \tau_u$. Since $\charK(K) = 0$ or $\charK(K) > \max_l q_l$, every factor $\binom{q_l}{a}$ ($0 \le a \le q_l$) is invertible in~$K$; define
\[
  \gamma_{u, \mathbf{s}} := \left(\prod_{l=1}^h \binom{q_l}{q_l - s_l}^{-1}\right) c_{u, \mathbf{q} - \mathbf{s}} \qquad (\mathbf{s} \in [\mathbf{0}, \mathbf{q}],\; |\mathbf{s}| \le \tau_u).
\]
Choose an exponent $\mathbf{k}^*$ with $|\mathbf{k}^*| = p_1$ and $c_{1, \mathbf{k}^*} \neq 0$; then $\mathbf{s}^* := \mathbf{q} - \mathbf{k}^* \in [\mathbf{0}, \mathbf{q}]$ satisfies $|\mathbf{s}^*| = \tau_1$ and $\gamma_{1, \mathbf{s}^*} \neq 0$.

For any $\mathbf{t} \in [\mathbf{0}, \mathbf{q}]$ with $|\mathbf{t}| \le \sigma - 1$, we have $|\mathbf{q} - \mathbf{t}| \ge q - \sigma + 1 = \deg_{\mathrm{tot}}(S) + 1$, so $[\mathbf{T}^{\mathbf{q} - \mathbf{t}}] S(\mathbf{T}) = 0$. Applying $\binom{q_l}{q_l - s_l}\binom{q_l - s_l}{q_l - t_l} = \binom{q_l}{q_l - t_l}\binom{t_l}{s_l}$ in each coordinate yields
\[
  0 = [\mathbf{T}^{\mathbf{q} - \mathbf{t}}] S(\mathbf{T}) = \left(\prod_{l=1}^h \binom{q_l}{q_l - t_l}\right) \sum_{u=1}^r \sum_{\substack{\mathbf{s} \in [\mathbf{0}, \mathbf{q}] \\ |\mathbf{s}| \le \tau_u}} \gamma_{u, \mathbf{s}} \bigl(D_{\mathbf{x}}^{(\mathbf{s})}(\mathbf{x}^{\mathbf{t}})\bigr)(\alpha_u, \dots, \alpha_u).
\]
Dividing by $\prod_{l=1}^h \binom{q_l}{q_l - t_l} \in K^\times$, we see that the linear functional
\[
  \Lambda(f) := \sum_{u=1}^r \sum_{\substack{\mathbf{s} \in [\mathbf{0}, \mathbf{q}] \\ |\mathbf{s}| \le \tau_u}} \gamma_{u, \mathbf{s}} \bigl(D_{\mathbf{x}}^{(\mathbf{s})} f\bigr)(\alpha_u, \dots, \alpha_u)
\]
vanishes on every polynomial $f \in K[\mathbf{x}]$ satisfying $\deg_{x_l} f \le q_l$ for all $1 \le l \le h$ and $\deg_{\mathrm{tot}} f \le \sigma - 1$.

To exhibit a test polynomial inside this box, observe that $q_l - s_l^* \ge 0$ for each~$l$ and
\[
  \sum_{l=1}^h (q_l - s_l^*) = q - \tau_1 \ge (\mu - 1) - \tau_1 = \sum_{u=2}^r (\tau_u + 1).
\]
We may therefore greedily choose integers $e_{u, l} \ge 0$ ($2 \le u \le r$, $1 \le l \le h$) such that $\sum_{l=1}^h e_{u, l} = \tau_u + 1$ for every $u \ge 2$ and $\sum_{u=2}^r e_{u, l} \le q_l - s_l^*$ for every $1 \le l \le h$. Setting
\[
  f(\mathbf{x}) := \left(\prod_{l=1}^h (x_l - \alpha_1)^{s_l^*}\right) \prod_{u=2}^r \prod_{l=1}^h (x_l - \alpha_u)^{e_{u, l}},
\]
we have $\deg_{x_l} f = s_l^* + \sum_{u=2}^r e_{u, l} \le q_l$ for all~$l$ and $\deg_{\mathrm{tot}} f = \tau_1 + \sum_{u=2}^r (\tau_u + 1) = \mu - 1$. Every term with $u \ge 2$ vanishes under $D_{\mathbf{x}}^{(\mathbf{s})}$ at $(\alpha_u, \dots, \alpha_u)$ because $|\mathbf{s}| \le \tau_u < \sum_l e_{u, l}$, and at $u = 1$ the unique surviving multi-index of order $|\mathbf{s}| \le \tau_1$ is $\mathbf{s} = \mathbf{s}^*$. Thus
\[
  \Lambda(f) = \gamma_{1, \mathbf{s}^*} \prod_{u=2}^r (\alpha_1 - \alpha_u)^{\tau_u + 1} \neq 0.
\]
Since $\Lambda$ vanishes on every box polynomial of total degree at most $\sigma - 1$, the box polynomial $f$ of total degree $\mu - 1$ satisfies $\mu - 1 \ge \sigma$, that is, $\deg_{\mathrm{tot}}(S) \ge q + 1 - \mu$.

## Polarized tropical bounds and maximal-degree rigidity

We begin with the purely combinatorial degree bound encoded by Definition~(def:tropical).

**Lemma (Tropical tree induction bound).** 
Let $\fT$ be an ultrametric degree tree on $\{1, \dots, N\}$ ($N \ge 1$), and let $\mathbf{m} \in \Z_{\ge -1}^N$ be tropically $\fT$-admissible with node assignments $(W_C, k_C)$. Then every node $C \in \fT$ satisfies:

  
- if $W_C = -\infty$, then $M_C \le |C| - 2$;
  
- if $W_C \ge 0$, then $k_C \ge M_C - |C| + 1$.

Moreover, at an internal node $C$ with $U_{\mathrm{nz}} \neq \emptyset$, letting $u_0$ be any child with $M_{C_{u_0}} = M_C$ and $p_u := \lceil (W_* - W_{C_u}) / (d_C - d_{C_u}) \rceil$ for $u \in U_*$, the parameter $k_{\mathrm{top}}$ in~(eq:T3) obeys
\begin{equation}
  k_{\mathrm{top}} \;\ge\; q + 1 - \sum_{u \in U_*} (q - p_u + 1) \;\ge\; M_C - |C| + 1.
\end{equation}
In particular, $\cB^{\mathrm{trop}}(\fT) \le N - 2$ whenever $N \ge 2$.

**Proof.** 
We induct on $|C| \ge 1$. For a leaf $C = \{j\}$, either $W_{\{j\}} = -\infty$ and $M_{\{j\}} = m_j = -1 = |C| - 2$, or $W_{\{j\}} = 0$ and $k_{\{j\}} = m_j = M_{\{j\}} - |C| + 1$.

Now let $|C| \ge 2$ with $d_C \ge 1$ and children $C_1, \dots, C_r$ ($r \ge 2$, $d_u := d_{C_u} < d_C$), and pick $u_0$ with $M_{C_{u_0}} = M_C$. If $U_{\mathrm{nz}} = \emptyset$, then $W_C = -\infty$ and the induction hypothesis on $C_{u_0}$ gives $M_C = M_{C_{u_0}} \le |C_{u_0}| - 2 \le |C| - 3$.

Assume $U_{\mathrm{nz}} \neq \emptyset$, and let $U_*$, $W_* = q d_C + \varepsilon$, and $k_{\mathrm{top}}$ witness~(T1)--(T3). For each $u \in U_*$, dividing $W_* - W_{C_u} = q(d_C - d_u) - (W_{C_u} - q d_u - \varepsilon)$ by $d_C - d_u > 0$ gives
\[
  \left\lfloor \frac{W_{C_u} - q d_u - \varepsilon}{d_C - d_u} \right\rfloor = q - \left\lceil \frac{W_* - W_{C_u}}{d_C - d_u} \right\rceil = q - p_u,
\]
so~(eq:T3) is precisely the first inequality of~(eq:tropical-chain). By~(T2) and the induction hypothesis on $C_u$, we have $p_u \ge (W_* - W_{C_u})/(d_C - d_u) \ge k_{C_u} \ge M_{C_u} - |C_u| + 1$, whence $q - p_u + 1 \le |C_u| - (M_{C_u} - q)$. Also, $W_* \le M_{C_u} d_C$ and $W_* \ge q d_C$ imply $M_{C_u} - q \ge 0$ for every $u \in U_*$.

If $u_0 \in U_*$, then summing $q - p_u + 1 \le |C_u| - (M_{C_u} - q)$ over $u \in U_*$ yields
\[
  \sum_{u \in U_*} (q - p_u + 1) \;\le\; \bigl(|C_{u_0}| - (M_C - q)\bigr) + \sum_{u \in U_* \setminus \{u_0\}} |C_u| \;\le\; |C| - (M_C - q).
\]
If $u_0 \notin U_*$, we claim that $|C_{u_0}| \ge M_C - q + 1$: indeed, if $u_0 \notin U_{\mathrm{nz}}$ then the induction hypothesis gives $|C_{u_0}| \ge M_C + 2 \ge M_C - q + 2$, whereas if $u_0 \in U_{\mathrm{nz}} \setminus U_*$ then~(T1), $W_{C_{u_0}} \ge k_{C_{u_0}} d_{u_0}$, and $k_{C_{u_0}} \ge M_C - |C_{u_0}| + 1$ give
\[
  q d_C + (d_C - 1) \;\ge\; W_* \;\ge\; W_{C_{u_0}} + k_{C_{u_0}}(d_C - d_{u_0}) + 1 \;\ge\; (M_C - |C_{u_0}| + 1) d_C + 1,
\]
forcing $(q + 1) d_C \ge (M_C - |C_{u_0}| + 1) d_C + 2$ and hence $q \ge M_C - |C_{u_0}| + 1$. Thus for $u_0 \notin U_*$ we obtain the strict bound
\[
  \sum_{u \in U_*} (q - p_u + 1) \;\le\; \sum_{u \in U_*} |C_u| \;\le\; |C| - |C_{u_0}| \;\le\; |C| - (M_C - q) - 1.
\]
In both cases $\sum_{u \in U_*} (q - p_u + 1) \le |C| - (M_C - q)$, proving the second inequality in~(eq:tropical-chain). Finally, if $k_{\mathrm{top}} \ge 0$ then $W_C = W_* \ge 0$ and $k_C = k_{\mathrm{top}} \ge M_C - |C| + 1$; if $k_{\mathrm{top}} = -1$ then~(eq:tropical-chain) gives $M_C \le |C| - 2$, which implies both~(a) and~(b) (as $k_C \ge 0 > M_C - |C| + 1$ whenever $C$ is active). Applying~(a) at the root ($W_{\mathrm{root}} = -\infty$) gives $M_{\mathrm{root}} \le N - 2$, so $\cB^{\mathrm{trop}}(\fT) \le N - 2$ whenever $N \ge 2$.

### Reduction to Laurent coordinates

Setting $\widetilde{R}_j(U_1, \dots, U_h) := R_j(c_j U_1, \dots, c_j U_h)$ preserves every partial degree $\deg_{U_l}$ and total degree $\deg_{\mathrm{tot}}$. Put $A_0 := K[\tilde{a}_1, \dots, \tilde{a}_N] \subseteq R \subseteq R_0$. Because $b$ is transcendental over $K(\tilde{a}_1, \dots, \tilde{a}_N)$, the powers $1, b, b^2, \dots$ are $A_0$-linearly independent in $R_0$, so the $K$-algebra map $A_0[y] \to R_0$ ($y \mapsto b$) is injective. Tensoring $h$ times over $K$ embeds $A_0^{\otimes_K h}[y_1, \dots, y_h] \hookrightarrow R_0^{\otimes_K h}$, reducing the given identity to
\begin{equation}
  \sum_{j=1}^N \widetilde{R}_j\bigl(y_1 + \tilde{a}_j^{(1)},\; \dots,\; y_h + \tilde{a}_j^{(h)}\bigr) = 0 \qquad \text{in } R^{\otimes_K h}[\mathbf{y}].
\end{equation}

To treat Settings~Poly and~Laur uniformly, in Setting~Poly we adjoin independent indeterminates $u_1, \dots, u_s$, pass to the field $\widetilde{K} := K(u_1, \dots, u_s)$, set $R' := \widetilde{K}[t]$, and apply $\mathbf{x} \mapsto \mathbf{u} t$ to each tensor factor, setting $\hat{a}_j(t) := \tilde{a}_j(\mathbf{u} t)$; in Setting~Laur we simply put $\widetilde{K} := K$, $R' := R$, and $\hat{a}_j := \tilde{a}_j$. Because $u_1, \dots, u_s$ are independent indeterminates, the top homogeneous part of each difference $\tilde{a}_i - \tilde{a}_j$ stays nonzero under this substitution, so $\deg_t (\hat{a}_i - \hat{a}_j) = \deg_{\mathbf{x}}(\tilde{a}_i - \tilde{a}_j)$. Hence in both settings we have $\fT(\hat{a}_1, \dots, \hat{a}_N) = \fT(\tilde{a}_1, \dots, \tilde{a}_N)$, $R' \subseteq \widetilde{K}((t^{-1}))$, and $R' \cap t^{-1} \widetilde{K}[[t^{-1}]] = \{0\}$.

In Setting~Laur, elements of $R' \subseteq \widetilde{K}((t^{-1}))$ can exhibit both Weierstrass gaps and negative-$t$-power Laurent tails, so naive expansion in Laurent monomials $t^a$ introduces negative coordinates $a_l < 0$ that would break the per-factor weight split $w_l = a_l + d_C k_l$ and the bound $0 \le k_l \le q_l$ in the proof of Theorem~(thm:polarized-tropical)(a).

To avoid this, we use a monic basis. Because $R' \cap t^{-1} \widetilde{K}[[t^{-1}]] = \{0\}$, the degree monoid $\Gamma := \{\deg_\infty(r) : r \in R' \setminus \{0\}\}$ is an additive submonoid of $\Z_{\ge 0}$, and we fix a monic element $\theta_d \in R'$ with $\deg_\infty(\theta_d) = d$ and $[t^d] \theta_d = 1$ for each $d \in \Gamma$. By induction on $\deg_\infty$, the family $\{\theta_d\}_{d \in \Gamma}$ is a $\widetilde{K}$-basis of $R'$, so $\{\theta_{\mathbf{d}} := \theta_{d_1} \otimes \cdots \otimes \theta_{d_h}\}_{\mathbf{d} \in \Gamma^h}$ is a $\widetilde{K}$-basis of $(R')^{\otimes_{\widetilde{K}} h}$ satisfying
\[
  \theta_{\mathbf{d}} \theta_{\mathbf{d}'} = \theta_{\mathbf{d} + \mathbf{d}'} + \bigl(\text{span of } \theta_{\mathbf{d}''} \text{ with } |\mathbf{d}''| < |\mathbf{d}| + |\mathbf{d}'|\bigr).
\]

Throughout this section, let $\mathbf{e}_1, \dots, \mathbf{e}_h \in \Z_{\ge 0}^h$ denote the standard basis vectors of $\Z^h$. For $g \in (R')^{\otimes_{\widetilde{K}} h}$, write $[\theta_{\mathbf{a}}] g$ for its $\theta_{\mathbf{a}}$-coordinate (putting $[\theta_{\mathbf{a}}] g := 0$ when $\mathbf{a} \notin \Gamma^h$) and $\deg_\infty(g) := \max\{|\mathbf{a}| : [\theta_{\mathbf{a}}] g \neq 0\}$ (with $\deg_\infty(0) := -\infty$).

We grade polynomials in the shift variables as follows. For $F(\mathbf{y}) = \sum_{\mathbf{k}} g_{\mathbf{k}} \mathbf{y}^{\mathbf{k}} \in (R')^{\otimes_{\widetilde{K}} h}[\mathbf{y}]$ and $\lambda \in \Z_{\ge 0}$, define the weighted degree $\wt_\lambda(F) := \max\{\deg_\infty(g_{\mathbf{k}}) + \lambda |\mathbf{k}| : g_{\mathbf{k}} \neq 0\}$ (with $\wt_\lambda(0) := -\infty$); giving each variable $y_l$ weight $\lambda = d_C$ matches it with the leading shift $\alpha_u \theta_{d_C}^{(l)}$ at parent scale~$d_C$.

**Proof (Proof of Theorem~(thm:polarized-tropical)\textup{(a)--(b)}).** 
For each node $C \in \fT$, fix a representative $j_C \in C$, set $b_j^{(C)} := \hat{a}_j - \hat{a}_{j_C} \in R'$ (so $\deg_\infty b_j^{(C)} \le d_C$ and $b_{j_C}^{(C)} = 0$), and define the centered cluster sum
\[
  \widetilde{S}_C(\mathbf{y}) := \sum_{j \in C} \widetilde{R}_j\bigl(y_1 + (b_j^{(C)})^{(1)},\; \dots,\; y_h + (b_j^{(C)})^{(h)}\bigr) \in (R')^{\otimes_{\widetilde{K}} h}[\mathbf{y}].
\]
Mark $C$ inactive ($W_C := -\infty$) if $\widetilde{S}_C = 0$, and active with $W_C := \wt_{d_C}(\widetilde{S}_C) \in \Z_{\ge 0}$ and
\[
  k_C := \max\bigl\{|\mathbf{k}| : \deg_\infty([\mathbf{y}^{\mathbf{k}}] \widetilde{S}_C) + d_C |\mathbf{k}| = W_C\bigr\}
\]
if $\widetilde{S}_C \neq 0$. By~(eq:reduced-rel), $W_{\mathrm{root}} = -\infty$. Each leaf satisfies $\widetilde{S}_{\{j\}} = \widetilde{R}_j(\mathbf{y})$, and every active node obeys $0 \le k_C \le M_C$ and $k_C d_C \le W_C \le M_C d_C$.

We verify the transition law at an internal node $C$ ($|C| \ge 2$, $d_C \in \Gamma \cap \Z_{\ge 1}$, children $C_1, \dots, C_r$, $d_u := d_{C_u} < d_C$). For each $u$ and $j \in C_u$, decompose $b_j^{(C)} = b_j^{(C_u)} + \alpha_u \theta_{d_C} + \rho_u$, where $\alpha_1, \dots, \alpha_r \in \widetilde{K}$ are pairwise distinct and $\rho_u \in R'$ satisfies $\deg_\infty \rho_u < d_C$. If $U_{\mathrm{nz}} = \emptyset$, then $\widetilde{S}_C = 0$ and $W_C = -\infty$.

Otherwise, define $W_u := \wt_{d_C}(\widetilde{S}_{C_u}) \ge 0$, $W_* := \max_{u \in U_{\mathrm{nz}}} W_u = q d_C + \varepsilon$ ($q := \lfloor W_* / d_C \rfloor$, $0 \le \varepsilon < d_C$), and $U_* := \{u \in U_{\mathrm{nz}} : W_u = W_*\}$. Since $W_{C_u} + k_{C_u}(d_C - d_u) \le W_u \le M_{C_u} d_C$, condition~(T1) and the first half of~(T2) hold immediately.

For each weight vector $\mathbf{w} = (w_1, \dots, w_h) \in \Z_{\ge 0}^h$ with $|\mathbf{w}| = W_*$, write $w_l = q_l d_C + \varepsilon_l$ with $q_l := \lfloor w_l / d_C \rfloor$ and $0 \le \varepsilon_l < d_C$, and set $\mathbf{q}_{\mathbf{w}} := (q_1, \dots, q_h)$ and $q_{\mathbf{w}} := \sum_{l=1}^h q_l$. Since $q_{\mathbf{w}} d_C \le |\mathbf{w}| = W_* = q d_C + \varepsilon$, we have $q_{\mathbf{w}} \le q$.

For any $u \in U_*$, every nonzero top-$d_C$-weight term $[\theta_{\mathbf{a}} \mathbf{y}^{\mathbf{k}}] \widetilde{S}_{C_u} \neq 0$ has $a_l \in \Gamma \subseteq \Z_{\ge 0}$ and per-factor weight $w_l := a_l + d_C k_l$; because $\deg_{U_l} \widetilde{R}_j \le B$ and $\deg_\infty b_j^{(C_u)} < d_C$, each coordinate obeys $w_l \le B d_C$ and therefore $0 \le k_l \le q_l \le B$. For each $\mathbf{w} \in \Z_{\ge 0}^h$ with $|\mathbf{w}| = W_*$, define
\[
  R_{u, \mathbf{w}}(\mathbf{T}) := \sum_{\mathbf{0} \le \mathbf{k} \le \mathbf{q}_{\mathbf{w}}} \bigl([\theta_{\mathbf{w} - d_C \mathbf{k}} \mathbf{y}^{\mathbf{k}}] \widetilde{S}_{C_u}\bigr)\, \mathbf{T}^{\mathbf{k}}, \qquad U_*(\mathbf{w}) := \{u \in U_* : R_{u, \mathbf{w}} \neq 0\},
\]
and $R_{\mathrm{top}, \mathbf{w}}(\mathbf{T}) := \sum_{u \in U_*(\mathbf{w})} R_{u, \mathbf{w}}(T_1 + \alpha_u, \dots, T_h + \alpha_u)$. Expanding $y_l \mapsto y_l + \alpha_u \theta_{d_C}^{(l)} + \rho_u^{(l)}$ in $\widetilde{S}_{C_u}$ and summing over $u$ yields
\[
  \widetilde{S}_C(\mathbf{y}) = \sum_{|\mathbf{w}| = W_*} \sum_{\mathbf{0} \le \mathbf{b} \le \mathbf{q}_{\mathbf{w}}} \bigl([\mathbf{T}^{\mathbf{b}}] R_{\mathrm{top}, \mathbf{w}}\bigr)\, \theta_{\mathbf{w} - d_C \mathbf{b}}\, \mathbf{y}^{\mathbf{b}} + E_C(\mathbf{y}), \qquad \wt_{d_C}(E_C) \le W_* - 1.
\]
For every $u \in U_*(\mathbf{w})$, the lowest total degree $p_u^{\mathrm{act}} := \min\{|\mathbf{k}| : [\mathbf{T}^{\mathbf{k}}] R_{u, \mathbf{w}} \neq 0\} \le q_{\mathbf{w}} \le q$ satisfies $W_* - p_u^{\mathrm{act}}(d_C - d_u) \le W_{C_u}$ (evaluating the $d_u$-weight of that term in $\widetilde{S}_{C_u}$), whence $W_{C_u} \ge q d_u + \varepsilon$ (completing~(T2), since each $u \in U_*$ lies in some $U_*(\mathbf{w})$) and $q - p_u^{\mathrm{act}} \le \lfloor (W_{C_u} - q d_u - \varepsilon)/(d_C - d_u) \rfloor$.

Whenever $U_*(\mathbf{w}) \neq \emptyset$, since $\charK(\widetilde{K}) = 0$ or $\charK(\widetilde{K}) > B \ge \max_l q_l$, the bound~(eq:multi-hh) of Lemma~(lem:multi-hh) and the nonnegative slack $(q - q_{\mathbf{w}})(|U_*(\mathbf{w})| - 1) \ge 0$ give
\begin{align}
  \deg_{\mathrm{tot}}(R_{\mathrm{top}, \mathbf{w}}) &\;\ge\; q_{\mathbf{w}} + 1 - \sum_{u \in U_*(\mathbf{w})} (q_{\mathbf{w}} - p_u^{\mathrm{act}} + 1) \nonumber \\
  &\;\ge\; q + 1 - \sum_{u \in U_*} \left(\left\lfloor \frac{W_{C_u} - q d_u - \varepsilon}{d_C - d_u} \right\rfloor + 1\right). 
\end{align}
Setting $k_{\mathrm{top}} := \max_{\mathbf{w} : U_*(\mathbf{w}) \neq \emptyset} \deg_{\mathrm{tot}}(R_{\mathrm{top}, \mathbf{w}}) \in \{-1, 0, \dots, q\}$ validates~(T3), so $\mathbf{m}$ is tropically $\fT$-admissible. Lemma~(lem:tropical-induction) now yields $\deg_{\mathrm{tot}} R_i \le \cB_i^{\mathrm{trop}}(\fT) \le \cB^{\mathrm{trop}}(\fT) \le N - 2$, proving part~(a).

For part~(b), restricting to the support $I^+ = \{j : R_j \neq 0\}$ gives $D \le |I^+| - 2 \le N - 2$ by part~(a). Assume $D \ge 1$ and fix an integer $1 \le u \le D$. Pick $j_* \in I^+$ and a nonzero monomial $c \mathbf{U}^{\mathbf{r}}$ of $\widetilde{R}_{j_*}$ with $|\mathbf{r}| = D$, and choose $\mathbf{0} \le \mathbf{s} \le \mathbf{r}$ with $|\mathbf{s}| = u - 1$. Because $\charK(K) = 0$ or $\charK(K) > B \ge r_l$, we have $\prod_{l=1}^h \binom{r_l}{s_l} \in K^\times$.

Applying $D_{\mathbf{y}}^{(\mathbf{s})}$ to~(eq:reduced-rel) produces a relation with polynomials $D_{\mathbf{U}}^{(\mathbf{s})} \widetilde{R}_j$ of total degree at most $\deg_{\mathrm{tot}} R_j - (u - 1)$, achieving equality $D - u + 1$ at $j_*$. Setting $J_u := \{j : \deg_{\mathrm{tot}} R_j \ge u\}$, every $j \notin J_u$ has $D_{\mathbf{U}}^{(\mathbf{s})} \widetilde{R}_j \in K$; absorbing those constants into $D_{\mathbf{U}}^{(\mathbf{s})} \widetilde{R}_{j_*}$ and applying part~(a) on $J_u$ gives $D - u + 1 \le |J_u| - 2$, so $|J_u| \ge D - u + 3$.

### Maximal-degree rigidity and scalar extraction

We now assume $N \ge 3$ and $D = N - 2 \ge 1$ in Theorem~(thm:polarized-tropical), continuing with the Laurent embedding $(R')^{\otimes_{\widetilde{K}} h}[\mathbf{y}] \hookrightarrow (\widetilde{K}((t^{-1})))^{\otimes_{\widetilde{K}} h}[\mathbf{y}]$ and writing $H_j(\mathbf{U}) \in K[\mathbf{U}]$ for the homogeneous degree-$D$ part of $\widetilde{R}_j(\mathbf{U})$. For any element $g \in R$ (or $R'$), we abbreviate $\mathbf{y} + g := (y_1 + g^{(1)}, \dots, y_h + g^{(h)})$ when evaluating polynomials in $K[\mathbf{U}]$. Figure~(fig:caterpillar) displays the forced caterpillar tree geometry proved in Proposition~(prop:caterpillar).

\begin{figure}[!htb]
\centering
\begin{tikzpicture}[
  >=Stealth,
  spine/.style={draw=blue!55!black, thick, rounded corners=3pt, fill=blue!6, font=\small, inner sep=4.5pt, minimum width=30mm, align=center},
  leaf/.style={draw=gray!65!black, rounded corners=2pt, fill=gray!8, font=\footnotesize, inner sep=4pt, minimum width=36mm, align=center},
  bot/.style={draw=blue!55!black, thick, rounded corners=3pt, fill=blue!12, font=\small, inner sep=4.5pt, minimum width=48mm, align=center},
  lawbox/.style={draw=blue!35!gray, rounded corners=3pt, fill=blue!3, font=\footnotesize, inner sep=5pt, align=center}
]
  \node[spine] (C0) {$C^{(0)} = \{1, \dots, N\}$\\{\footnotesize split $d_0$}};
  \node[spine, below=9mm of C0] (C1) {$C^{(1)}$\\{\footnotesize split $d_1 < d_0$}};
  \node[font=\small, below=4.5mm of C1] (dots) {$\vdots$};
  \node[bot, below=4.5mm of dots] (CL) {$C^{(L)}$ ($|C^{(L)}| \ge 3$)\\{\footnotesize split $d_L$, all $\deg_{\mathrm{tot}} R_j = N - 2$}};

  \node[leaf, anchor=west] (BL) at ([xshift=14mm]CL.east) {singletons in $C^{(L)}$\\$H_j = w_j^{(L)} H(\mathbf{U})$};
  \node[leaf, anchor=west] (B0) at (BL.west |- C0) {singletons $\Omega_0$\\$\deg_{\mathrm{tot}} R_j = q_0$};
  \node[leaf, anchor=west] (B1) at (BL.west |- C1) {singletons $\Omega_1$\\$\deg_{\mathrm{tot}} R_j = q_1$};

  \draw[->, thick, blue!55!black] (C0) -- (C1);
  \draw[->, thick, blue!55!black] (C1) -- (dots);
  \draw[->, thick, blue!55!black] (dots) -- (CL);
  \draw[->, gray!65!black] (C0) -- (B0);
  \draw[->, gray!65!black] (C1) -- (B1);
  \draw[->, gray!65!black] (CL) -- (BL);

  \path (CL.west) -- (BL.east) coordinate[midway] (treemid);
  \node[lawbox, anchor=north] at ([yshift=-5mm]CL.south -| treemid)
    {**Exact weight law:** \quad $q_\nu d_\nu = q_{\nu+1} d_{\nu+1} + \bigl(N - 1 - |C^{(\nu+1)}|\bigr)(d_\nu - d_{\nu+1})$ \quad ($0 \le \nu \le L - 1$)};
\end{tikzpicture}
\caption{Caterpillar ultrametric degree tree $\fT$ forced at maximal degree $D = N - 2$ (Theorem~(thm:polarized-tropical)(c)(i)). Every off-spine child is a singleton of uniform degree $q_\nu$, and the degree-$(N-2)$ parts on $C^{(L)}$ are Lagrange multiples of a single homogeneous polynomial $H(\mathbf{U})$.}

\end{figure}

**Proposition (Caterpillar rigidity and Lagrange proportionality).** 
Under the hypotheses of Theorem~\textup{(thm:polarized-tropical)} with $N \ge 3$ and $D = N - 2$, assertion~\textup{(c)(i)} holds. Furthermore, shifting at the bottom spine cluster $C^{(L)}$ \textup{(}$s_L := |C^{(L)}| \ge 3$\textup{)} so that $\hat{a}_{j_0} = 0$ for some $j_0 \in C^{(L)}$ and setting $\alpha_j := [t^{d_L}] \hat{a}_j \in \widetilde{K}$ \textup{(}pairwise distinct\textup{)} and $w_j^{(L)} := \prod_{k \in C^{(L)} \setminus \{j\}} (\alpha_j - \alpha_k)^{-1} \in \widetilde{K}^\times$, there exists a nonzero homogeneous degree-$D$ polynomial $H(\mathbf{U}) = \sum_{|\mathbf{r}| = D} \lambda_{\mathbf{r}} \mathbf{U}^{\mathbf{r}} \in \widetilde{K}[\mathbf{U}]$ such that
\begin{equation}
  H_j(\mathbf{U}) = w_j^{(L)} H(\mathbf{U}) \qquad \text{for all } j \in C^{(L)}.
\end{equation}
In particular, fixing any $j_* \in C^{(L)}$, the ratios $\eta_j := w_j^{(L)} / w_{j_*}^{(L)}$ lie in $K^\times$ for all $j \in C^{(L)}$.

**Proof.** 
By Theorem~(thm:polarized-tropical)(b) at $u = 1$, at least $D - 1 + 3 = N$ indices satisfy $\deg_{\mathrm{tot}} R_j \ge 1$, so every $\widetilde{R}_j$ is nonconstant. We induct down the spine from the root $C^{(0)} = \{1, \dots, N\}$, where $|C^{(0)}| = N \ge 3$, $M_{C^{(0)}} = D$, and $k_{\mathrm{top}} = -1 = D - |C^{(0)}| + 1$.

Suppose a spine node $C = C^{(\nu)}$ satisfies $|C| \ge 3$, $M_C = D$, and $k_{\mathrm{top}} = D - |C| + 1$. Then every inequality in~(eq:star-bound) and~(eq:tropical-chain) must be an equality for every weight vector $\mathbf{w}$ with $U_*(\mathbf{w}) \neq \emptyset$. Reading off the equality conditions from the proof of Lemma~(lem:tropical-induction) and~(eq:star-bound) gives $U_*(\mathbf{w}) = U_* = \{1, \dots, r\}$ ($r \ge 2$), $u_0 \in U_*$ (where $M_{C_{u_0}} = D$), and for every off-spine child $u \neq u_0$ (at least one exists since $r \ge 2$), $M_{C_u} = q$ and $p_u = k_{C_u} = M_{C_u} - |C_u| + 1$.

Combining $M_{C_u} = q$ with~(T2) yields $q d_C + \varepsilon = W_* \le M_{C_u} d_C = q d_C$, forcing $\varepsilon = 0$ and $W_* = q d_C$.

We next show that every factor weight is divisible by~$d_C$. Since $|U_*(\mathbf{w})| = r \ge 2$, equality in~(eq:star-bound) forces $q_{\mathbf{w}} = q$ (else $(q - q_{\mathbf{w}})(|U_*(\mathbf{w})| - 1) > 0$), so $\sum_{l=1}^h \varepsilon_l = W_* - q_{\mathbf{w}} d_C = 0$. Hence $\varepsilon_l = 0$ for every $1 \le l \le h$, establishing the *per-factor divisibility law* $d_C \mid w_l$ for every $1 \le l \le h$ and every weight vector $\mathbf{w}$ with $U_*(\mathbf{w}) \neq \emptyset$. Equivalently, every top-$d_C$-weight term of each child sum $\widetilde{S}_{C_u}$, and hence of $\widetilde{S}_C$, has every factor weight divisible by~$d_C$.

Returning to any off-spine child $u \neq u_0$, since $W_{C_u} \le M_{C_u} d_u = q d_u$ and~(T2) gives $W_{C_u} \ge q d_u$, we obtain $W_{C_u} = q d_u$; substituting this into $W_{C_u} + k_{C_u}(d_C - d_u) = W_* = q d_C$ yields $k_{C_u} = q = M_{C_u}$ and hence $|C_u| = 1$. Because every $R_j$ is nonconstant, $q = M_{C_u} \ge 1$. For the distinguished child $u_0$, equality gives $p_{u_0} = k_{C_{u_0}} = D - |C_{u_0}| + 1$ and $W_{C_{u_0}} + k_{C_{u_0}}(d_C - d_{u_0}) = q d_C$.

If $|C_{u_0}| = 1$, then $W_{C_{u_0}} = 0$, $d_{u_0} = 0$, and $k_{C_{u_0}} = D$, so $q = D$ and every child of $C$ is a singleton of degree~$D$; since $|C| \ge 3$ by the induction hypothesis, $C^{(L)} := C$ terminates the spine.

Assume now that $|C_{u_0}| \ge 2$. Then $q \le D - 1$, since $q = D$ would force $W_{C_{u_0}} = D d_{u_0}$ and $k_{C_{u_0}} = D$, giving $|C_{u_0}| = 1$. We claim that $|C_{u_0}| \neq 2$. Suppose for contradiction that $C_{u_0} = \{j_1, j_2\}$; then $k_{C_{u_0}} = D - 1 \le q \le D - 1$ forces $q = D - 1$ and $W_{C_{u_0}} = (D - 1) d_{u_0}$. Because $\wt_{d_{u_0}}(\widetilde{S}_{C_{u_0}}) < D d_{u_0}$, the homogeneous degree-$D$ parts satisfy $H_{j_2} = -H_{j_1} \neq 0$.

Pick a nonzero monomial $c \mathbf{U}^{\mathbf{r}}$ of $H_{j_2}$ with $r_{l_*} \ge 1$; since $1 \le r_{l_*} \le B$ and $\charK(K) = 0$ or $\charK(K) > B$, we have $r_{l_*} \in K^\times$. In the coefficient of $\mathbf{y}^{\mathbf{r} - \mathbf{e}_{l_*}}$ in $\widetilde{S}_{C_{u_0}}$, the $\theta_{d_{u_0} \mathbf{e}_{l_*}}$-coordinate equals $r_{l_*} c \bigl([t^{d_{u_0}}](\hat{a}_{j_2} - \hat{a}_{j_1})\bigr) \neq 0$, forcing $\wt_{d_{u_0}}(\widetilde{S}_{C_{u_0}}) \ge D d_{u_0} > W_{C_{u_0}}$, a contradiction.

Therefore $|C_{u_0}| \ge 3$. Since $C_{u_0} \subsetneq C^{(0)}$ is active with $|C_{u_0}| \le N - 1$, Lemma~(lem:tropical-induction) (specifically~(eq:tropical-chain)) at $C_{u_0}$ gives $k_{\mathrm{top}}(C_{u_0}) \ge D - |C_{u_0}| + 1 = N - 1 - |C_{u_0}| \ge 0$, which by~(T3) rules out $k_{\mathrm{top}} = -1$ and forces both $k_{\mathrm{top}}(C_{u_0}) = k_{C_{u_0}} = D - |C_{u_0}| + 1$ and $W_{C_{u_0}} = W_*(C_{u_0})$.

Setting $C^{(\nu+1)} := C_{u_0}$ and $q_\nu := q \in \{1, \dots, D - 1\}$ thus advances the induction down the spine to a bottom cluster $C^{(L)}$; running the same step at $C^{(\nu+1)}$ establishes $W_{C^{(\nu+1)}} = W_*(C^{(\nu+1)}) = q_{\nu+1} d_{\nu+1}$ (including $q_L := D$ at $C^{(L)}$), turning $W_{C_{u_0}} + k_{C_{u_0}}(d_C - d_{u_0}) = q d_C$ into the weight law~(eq:weight-law) and proving Theorem~(thm:polarized-tropical)(c)(i).

To prove~(eq:lagrange-prop), write $[t_1^{a_1} \cdots t_h^{a_h}] := \pi_{a_1} \otimes \cdots \otimes \pi_{a_h}$ on $(\widetilde{K}((t^{-1})))^{\otimes_{\widetilde{K}} h}$, where $\pi_a(\sum c_n t^n) := c_a$. At $C^{(L)}$, we have $W_* = D d_L$ and $k_{\mathrm{top}} = D - s_L + 1$ (so either $L = 0$ and $\widetilde{S}_{C^{(0)}} = 0$ identically, or $L \ge 1$ and $W_{C^{(L)}} = D d_L$, $k_{C^{(L)}} = D - s_L + 1$).

In both cases,
\[
  \bigl[\mathbf{y}^{\mathbf{r} - \boldsymbol{\sigma}} t_1^{\sigma_1 d_L} \cdots t_h^{\sigma_h d_L}\bigr] \widetilde{S}_{C^{(L)}} = 0 \qquad \text{for all } |\mathbf{r}| = D \text{ and } \mathbf{0} \le \boldsymbol{\sigma} \le \mathbf{r} \text{ with } 0 \le |\boldsymbol{\sigma}| \le s_L - 2,
\]
because its $d_L$-weight is $D d_L$ while its $\mathbf{y}$-degree is $D - |\boldsymbol{\sigma}| \ge D - s_L + 2 > k_{\mathrm{top}}$. For any $0 \le k \le s_L - 2$, pick $\mathbf{0} \le \boldsymbol{\sigma} \le \mathbf{r}$ with $|\boldsymbol{\sigma}| = k$. Dividing by $\prod_{l=1}^h \binom{r_l}{\sigma_l} \in K^\times$ gives
\[
  \sum_{j \in C^{(L)}} \bigl([\mathbf{U}^{\mathbf{r}}] H_j\bigr)\, \alpha_j^k = 0 \qquad (0 \le k \le s_L - 2).
\]
By Lagrange interpolation at the $s_L$ distinct nodes $\{\alpha_j\}_{j \in C^{(L)}}$, the vector $([\mathbf{U}^{\mathbf{r}}] H_j)_{j \in C^{(L)}}$ is a $\widetilde{K}$-scalar multiple $\lambda_{\mathbf{r}} (w_j^{(L)})_{j \in C^{(L)}}$, yielding~(eq:lagrange-prop). Finally, comparing any nonzero coefficient of $H_j, H_{j_*} \in K[\mathbf{U}] \setminus \{0\}$ gives $\eta_j = w_j^{(L)} / w_{j_*}^{(L)} \in K^\times$.

**Proof (Proof of Theorem~(thm:polarized-tropical)\textup{(c)(ii)}).** 
Assume $L = 0$. Shift so that $\tilde{a}_1 = 0$. Fix an exponent $\mathbf{r}$ with $|\mathbf{r}| = D = N - 2$ and $\lambda_{\mathbf{r}} \neq 0$, and fix a coordinate $l_*$ with $r_{l_*} \ge 1$.

First consider Setting~Laur ($\widetilde{K} = K$). We show by downward induction on $d = d_0 - 1, \dots, 1$ that there exist a monic polynomial $\Phi_0 \in K[t]$ of degree $d_0$ and a polynomial $\Psi \in K[t]$ supported on degrees $> d$ such that $b_j := \tilde{a}_j - \Psi(t) - \alpha_j \Phi_0(t)$ satisfies $\deg_\infty b_j \le d$ for all $1 \le j \le N$. The base case holds with $\Phi_0(t) = t^{d_0}$ and $\Psi = 0$.

For the induction step, let $d \ge 1$ and set $\beta_j := [t^d] b_j \in K$. For any $0 \le k \le N - 3$, choose integers $0 \le s_l \le r_l$ ($l \neq l_*$) and $0 \le s_{l_*} \le r_{l_*} - 1$ summing to $k$.

Extracting the coefficient of
\[
  t_{l_*}^d \cdot y_{l_*}^{r_{l_*} - 1 - s_{l_*}} t_{l_*}^{s_{l_*} d_0} \prod_{l \neq l_*} y_l^{r_l - s_l} t_l^{s_l d_0}
\]
from~(eq:reduced-rel) yields $0$. Because its $d_0$-weight is $(D - 1) d_0 + d > (D - 1) d_0$, no polynomial of degree $\le D - 1$ contributes, and inside $H_j(\mathbf{y} + \tilde{a}_j)$ the terms involving $\Phi_0$ and $\Psi$ contribute a linear combination of $\sum_{j=1}^N w_j^{(0)} \alpha_j^\iota$ for $0 \le \iota \le k + 1 \le N - 2$, all of which vanish by Lagrange interpolation. Dividing the remaining term by $\lambda_{\mathbf{r}} r_{l_*} \binom{r_{l_*} - 1}{s_{l_*}} \prod_{l \neq l_*} \binom{r_l}{s_l} \in K^\times$ gives
\[
  \sum_{j=1}^N w_j^{(0)} \beta_j \alpha_j^k = 0 \qquad (0 \le k \le N - 3).
\]
Under the nondegenerate bilinear pairing $\langle x, y \rangle_w := \sum_{j=1}^N w_j^{(0)} x_j y_j$ on $K^N$, the Vandermonde vectors $v_\iota := (\alpha_1^\iota, \dots, \alpha_N^\iota)$ satisfy $\{v_0, \dots, v_{N-3}\}^{\perp_w} = \Span_K(v_0, v_1)$ (by dimension count, since $\langle v_a, v_b \rangle_w = 0$ for $a + b \le N - 2$). Hence $\beta_j = \kappa_d \alpha_j + \mu_d$ for some $\kappa_d, \mu_d \in K$, advancing the induction by adding $\kappa_d t^d$ to $\Phi_0$ and $\mu_d t^d$ to $\Psi$.

Reaching $d = 0$, the condition $\tilde{a}_1 = 0$ ($\alpha_1 = 0$) forces $\Psi = 0$; then $\tilde{a}_j - (\alpha_j / \alpha_2) \tilde{a}_2 \in R$ has $\deg_\infty \le 0$, so $R \cap t^{-1} K[[t^{-1}]] = \{0\}$ forces $\tilde{a}_j = (\alpha_j / \alpha_2) \tilde{a}_2 + \gamma_j$ with $\gamma_j \in K$. Undoing the shift, (ii) holds with $g_0$ the original $\tilde{a}_1$, $\Phi := \tilde{a}_2 / \alpha_2 \in R \setminus K$, and the pairwise distinct~$\alpha_j$.

Now consider Setting~Poly ($R = K[x_1, \dots, x_s]$). Write $\tilde{a}_j^{\mathrm{top}}(\mathbf{x})$ for the homogeneous degree-$d_0$ part of $\tilde{a}_j(\mathbf{x})$ and set $\zeta_j := \tilde{a}_j^{\mathrm{top}} / \tilde{a}_2^{\mathrm{top}} \in K(\mathbf{x})$, so $\zeta_1 = 0$, $\zeta_2 = 1$, and $\zeta_1, \dots, \zeta_N$ are pairwise distinct. Set $c_{j, \mathbf{r}} := [\mathbf{U}^{\mathbf{r}}] H_j \in K^\times$. For any $\mathbf{0} \le \boldsymbol{\sigma} \le \mathbf{r}$ with $1 \le |\boldsymbol{\sigma}| \le D$, equating to~$0$ the multidegree-$(\sigma_1 d_0, \dots, \sigma_h d_0)$ part of the $\mathbf{y}^{\mathbf{r} - \boldsymbol{\sigma}}$-coefficient of~(eq:reduced-rel) in $K[\mathbf{x}_1, \dots, \mathbf{x}_h, \mathbf{y}]$ and dividing by $\prod_{l=1}^h \binom{r_l}{\sigma_l} \in K^\times$ gives
\[
  \sum_{j=3}^N c_{j, \mathbf{r}} \prod_{l=1}^h \zeta_j(\mathbf{x}_l)^{\sigma_l} = -c_{2, \mathbf{r}}.
\]
In characteristic $p > B$, ordinary partial derivatives $\partial_{x_a}$ can vanish on nonconstant rational functions $\zeta_j$ (for example, $p$-th powers). We therefore work with the Hasse ring homomorphism $E_a \colon K(\mathbf{x}) \to K(\mathbf{x})[[T]]$, $F \mapsto \sum_{\iota \ge 0} D_{x_a}^{(\iota)}(F) T^\iota$ ($1 \le a \le s$). Its coefficient at the minimal nonvanishing order $\iota_* \ge 1$ detects inseparable dependence while keeping the chain rule linear.

To locate this order, suppose that not all $\zeta_3, \dots, \zeta_N$ lie in~$K$, and choose the minimal integer $\iota_* \ge 1$ such that $D_{x_a}^{(\iota_*)}(\zeta_j) \neq 0$ for some $(a, j)$, and fix such a variable index~$a$.

For each $1 \le k \le D = N - 2$, choose $\mathbf{0} \le \boldsymbol{\sigma} \le \mathbf{r}$ with $|\boldsymbol{\sigma}| = k$ and some $\sigma_l \ge 1$; apply $E_a$ to the factor $\mathbf{x}_l$ only, specialize $\mathbf{x}_1 = \cdots = \mathbf{x}_h = \mathbf{x}$, and equate the coefficient of $T^{\iota_*}$ to~$0$. Since $D_{x_a}^{(\iota)}(\zeta_j) = 0$ for $1 \le \iota < \iota_*$, the chain rule gives $D_{x_a}^{(\iota_*)}(\zeta_j^{\sigma_l}) = \sigma_l \zeta_j^{\sigma_l - 1} D_{x_a}^{(\iota_*)}(\zeta_j)$. Dividing by $\sigma_l \in K^\times$ ($1 \le \sigma_l \le B$) yields the homogeneous Vandermonde system
\[
  \sum_{j=3}^N c_{j, \mathbf{r}} \zeta_j^{k - 1} D_{x_a}^{(\iota_*)}(\zeta_j) = 0 \qquad (1 \le k \le N - 2),
\]
whose determinant is $(\prod_{j=3}^N c_{j, \mathbf{r}}) \prod_{3 \le i < j \le N} (\zeta_j - \zeta_i) \neq 0$, a contradiction. Thus $\zeta_j \in K$ for all~$j$. Applying the Setting~Laur conclusion to $\hat{a}_j(t) = \tilde{a}_j(\mathbf{u} t) \in \widetilde{K}[t]$ now gives $\tilde{a}_j(\mathbf{x}) - \tilde{a}_j(\mathbf{0}) = \zeta_j(\tilde{a}_2(\mathbf{x}) - \tilde{a}_2(\mathbf{0}))$ in $K[\mathbf{x}]$. Undoing the shift, (ii) holds with $g_0$ the original $\tilde{a}_1$, $\Phi := \tilde{a}_2 - \tilde{a}_2(\mathbf{0}) \in R \setminus K$, $\alpha_j := \zeta_j$, and $\gamma_j := \tilde{a}_j(\mathbf{0})$, completing the proof.

We now prove Theorem~(thm:polarized-tropical)(c)(iii). When $L \ge 1$, the obstacle to extracting a scalar relation by setting $U_1 = \cdots = U_h = t$ is that $H(\mathbf{U})$ might vanish on the diagonal $U_1 = \cdots = U_h$; we remove it by showing that every nonzero exponent of $H(\mathbf{U})$ equals one integer~$r_*$, so that $H$ restricted to a minimal tensor support is a single monomial. The proof that the exponents are uniform splits into three exhaustive cases: $s_L \le N - 2$; $s_L = N - 1$ with $d_0 \ge 2 d_1$; and $s_L = N - 1$ with $d_1 < d_0 < 2 d_1$, which differs from the second because the outlier $\widetilde{R}_N$ then interacts with $C^{(1)}$ at the subleading gap $d_0 - d_1$.

**Proof (Proof of Theorem~(thm:polarized-tropical)\textup{(c)(iii)}).** 
If $L = 0$, Theorem~(thm:polarized-tropical)(c)(ii) gives $\tilde{a}_j = g_0 + \alpha_j \Phi + \gamma_j$ with pairwise distinct $\alpha_j \in K$. Defining $\widetilde{Q}_j(t) := (\prod_{k \neq j} (\alpha_j - \alpha_k)^{-1})(t - \gamma_j)^D \in K[t]$ yields $\sum_{j=1}^N \widetilde{Q}_j(y + \tilde{a}_j - g_0) = 0$ identically in $R[y]$ in arbitrary characteristic (by Lagrange interpolation), and setting $Q_j(t) := \widetilde{Q}_j(t / c_j)$ and substituting $y \mapsto b + g_0$ completes the case $L = 0$.

Assume henceforth that $L \ge 1$, and put $s_L := |C^{(L)}| \ge 3$. We prove that there exists a single integer $r_* \in \{1, \dots, B\}$ such that every nonzero exponent $r_l \ge 1$ of every monomial $\lambda_{\mathbf{r}} \mathbf{U}^{\mathbf{r}}$ ($\lambda_{\mathbf{r}} \neq 0$) in $H(\mathbf{U})$ equals $r_*$.

First suppose $s_L \le N - 2$ (so $s_L - 1 < D$). At the spine transition $C^{(L)} \subsetneq C^{(L-1)}$, the weight law~(eq:weight-law) gives $q_{L-1} d_{L-1} = (D - s_L + 1) d_{L-1} + (s_L - 1) d_L$. For any $\lambda_{\mathbf{r}} \neq 0$ and any $\mathbf{0} \le \boldsymbol{\sigma} \le \mathbf{r}$ with $|\boldsymbol{\sigma}| = s_L - 1$, the coefficient $[\mathbf{y}^{\mathbf{r} - \boldsymbol{\sigma}} \prod_{l=1}^h t_l^{\sigma_l d_L}] \widetilde{S}_{C^{(L)}}$ has top $d_{L-1}$-weight $q_{L-1} d_{L-1}$ and equals
\[
  \lambda_{\mathbf{r}} \Biggl(\prod_{l=1}^h \binom{r_l}{\sigma_l}\Biggr) \sum_{j \in C^{(L)}} w_j^{(L)} \alpha_j^{s_L - 1} = \lambda_{\mathbf{r}} \prod_{l=1}^h \binom{r_l}{\sigma_l} \neq 0.
\]

By per-factor divisibility at $C^{(L-1)}$ (established in the proof of Proposition~(prop:caterpillar)), $d_{L-1} \mid \sigma_l d_L$ for every~$l$, so $\varpi := d_{L-1} / \gcd(d_{L-1}, d_L) \ge 2$ divides every $\sigma_l$. If $r_{l_1}, r_{l_2} \ge 1$ for some $l_1 \neq l_2$, then because $D - 1 \ge s_L - 1 \ge 2$, we can choose $\mathbf{0} \le \boldsymbol{\sigma} \le \mathbf{r}$ with $|\boldsymbol{\sigma}| = s_L - 1$, $\sigma_{l_1} \le r_{l_1} - 1$, and $\sigma_{l_2} \ge 1$; shifting $(\sigma_{l_1}, \sigma_{l_2}) \mapsto (\sigma_{l_1} + 1, \sigma_{l_2} - 1)$ forces $\varpi$ to divide both $\sigma_{l_1}$ and $\sigma_{l_1} + 1$, impossible. Hence $H(\mathbf{U}) = \sum_{l=1}^h \lambda_l U_l^D$ is pure univariate ($r_* = D$).

This argument needs $|\boldsymbol{\sigma}| = s_L - 1 < D$. When $s_L = N - 1$ we have $|\boldsymbol{\sigma}| = D = |\mathbf{r}|$, which forces $\boldsymbol{\sigma} = \mathbf{r}$ and leaves no room for the shift $(\sigma_{l_1}, \sigma_{l_2}) \mapsto (\sigma_{l_1} + 1, \sigma_{l_2} - 1)$. Divisibility then only gives $\varpi \mid r_l$, so the remaining two cases use the single outlier $\widetilde{R}_N$ at the root instead.

Next suppose $s_L = N - 1$ (forcing $L = 1$, $C^{(1)} = \{1, \dots, s_L\}$, $\Omega_0 = \{N\}$, and $q_0 d_0 = D d_1$) and $d_0 \ge 2 d_1$. Shift so that $\tilde{a}_1 = 0$, and put $\beta_N := [t^{d_0}] \hat{a}_N \in \widetilde{K}^\times$ and $c_{N, \mathbf{v}} := [\mathbf{U}^{\mathbf{v}}] \widetilde{R}_N$.

We first match the bottom cluster against the outlier. For every $\lambda_{\mathbf{r}} \neq 0$, cancellation of $[\mathbf{y}^{\mathbf{0}} \prod_l t_l^{r_l d_1}]$ between $\widetilde{S}_{C^{(1)}}$ and $\widetilde{R}_N(\mathbf{y} + \hat{a}_N)$ at top $d_0$-weight $q_0 d_0 = D d_1$ forces $\mathbf{v} := (d_1 / d_0) \mathbf{r} \in \Z_{\ge 0}^h$ ($|\mathbf{v}| = q_0$) and $c_{N, \mathbf{v}} \beta_N^{q_0} = -\lambda_{\mathbf{r}} \neq 0$.

Fix any $\mathbf{r}$ with $\lambda_{\mathbf{r}} \neq 0$. For every $0 \le p' \le d_1 - 1$, every coordinate $l_* \in \{1, \dots, h\}$, and every $\mathbf{0} \le \boldsymbol{\sigma} \le \mathbf{r}$ with $1 \le k := |\boldsymbol{\sigma}| \le s_L - 2 = D - 1$ and $\sigma_{l_*} \ge 1$, the outlier $\widetilde{R}_N$ contributes $0$ to the coefficient $[\mathbf{y}^{\mathbf{r} - \boldsymbol{\sigma}} t_{l_*}^{\sigma_{l_*} d_1 - p'} \prod_{l \neq l_*} t_l^{\sigma_l d_1}]$ of~(eq:reduced-rel), because at $\mathbf{y}$-degree $D - k$ its total $t$-degree is at most
\[
  \bigl(q_0 - (D - k)\bigr) d_0 = k d_1 - (D - k)(d_0 - d_1) \le k d_1 - d_1 = (k - 1) d_1 < k d_1 - p'.
\]
Repeating the proof of Theorem~(thm:polarized-tropical)(c)(ii) (using $1 \le |\boldsymbol{\sigma}| \le s_L - 2$ for the Hasse Vandermonde step in Setting~Poly) shows that $C^{(1)}$ is an $(N - 1)$-pencil $\tilde{a}_j = \tilde{\alpha}_j \Phi + \gamma_j$ with $\Phi \in R \setminus K$ of degree~$d_1$.

Set $\Phi^{(l)} := 1^{\otimes(l-1)} \otimes \Phi \otimes 1^{\otimes(h-l)} \in R^{\otimes_K h}$ ($1 \le l \le h$), $\boldsymbol{\Phi} := (\Phi^{(1)}, \dots, \Phi^{(h)})$, and $\mathbf{y} + \tilde{\alpha}_j \boldsymbol{\Phi} + \gamma_j := (y_1 + \tilde{\alpha}_j \Phi^{(1)} + \gamma_j, \dots, y_h + \tilde{\alpha}_j \Phi^{(h)} + \gamma_j)$. 

Substituting $\tilde{a}_j = \tilde{\alpha}_j \Phi + \gamma_j$ into~(eq:reduced-rel) yields $-\widetilde{R}_N(\mathbf{y} + \tilde{a}_N) = \sum_{j=1}^{s_L} \widetilde{R}_j(\mathbf{y} + \tilde{\alpha}_j \boldsymbol{\Phi} + \gamma_j) \in K[\mathbf{y}, \Phi^{(1)}, \dots, \Phi^{(h)}]$. Pick any $\lambda_{\mathbf{r}} \neq 0$ and any coordinate $l_*$ with $v_{l_*} \ge 1$ (so $1 \le v_{l_*} < r_{l_*} \le B$, hence $v_{l_*} \in K^\times$), and fix a $K$-linear functional $\psi \colon R \to K$ with $\psi(1) = 1$ (any $K$-linear extension of $1 \mapsto 1$).

Applying $\id_{l_*} \otimes \bigotimes_{l \neq l_*} \psi$ to $[\mathbf{y}^{\mathbf{v} - \mathbf{e}_{l_*}}] \widetilde{R}_N(\mathbf{y} + \tilde{a}_N) \in K[\Phi^{(1)}, \dots, \Phi^{(h)}]$ maps $\tilde{a}_N^{(l_*)} \mapsto \tilde{a}_N$ with coefficient $v_{l_*} c_{N, \mathbf{v}} \in K^\times$ and every $\tilde{a}_N^{(l')}$ ($l' \neq l_*$) to $\psi(\tilde{a}_N) \in K$ (since $\deg_{\mathrm{tot}} \widetilde{R}_N = q_0 = |\mathbf{v}|$).

Consequently, $v_{l_*} c_{N, \mathbf{v}} \tilde{a}_N$ differs from an element of $K[\Phi]$ by a constant in~$K$, giving $\tilde{a}_N = f(\Phi) \in K[\Phi]$, $d_0 = (\deg_\Phi f) d_1$, and $\varpi := d_0 / d_1 \in \Z_{\ge 2}$.

Suppose for contradiction that some $\lambda_{\mathbf{r}} \neq 0$ has two nonzero exponents, say $r_1, r_2 \ge 1$; since $\mathbf{v} = \mathbf{r} / \varpi \in \Z_{\ge 0}^h$, both $r_1$ and $r_2$ are multiples of $\varpi$. Absorbing $\gamma_j$ and $[\Phi^0] f$ into $\widetilde{R}_j$ and $\widetilde{R}_N$ and writing $f(\boldsymbol{\Phi}) := (f(\Phi^{(1)}), \dots, f(\Phi^{(h)}))$, we obtain $\sum_{j=1}^{s_L} \widetilde{R}_j(\mathbf{y} + \tilde{\alpha}_j \boldsymbol{\Phi}) + \widetilde{R}_N(\mathbf{y} + f(\boldsymbol{\Phi})) = 0$ in $K[\mathbf{y}, \Phi^{(1)}, \dots, \Phi^{(h)}]$ with $\Phi^{(1)}, \dots, \Phi^{(h)}$ algebraically independent over~$K$.

Set $\beta_f := [\Phi^\varpi] f \in K^\times$ and $\xi_j := [U_1^{r_1 - \varpi + 1} U_2^{r_2} \cdots U_h^{r_h}] \widetilde{R}_j$. The unique monomial of $\widetilde{R}_j$ contributing to either of the coefficients
\[
  \bigl[y_1 (\Phi^{(1)})^{r_1 - \varpi} (\Phi^{(2)})^{r_2} \cdots (\Phi^{(h)})^{r_h}\bigr] \quad \text{and} \quad \bigl[y_2 (\Phi^{(1)})^{r_1 - \varpi + 1} (\Phi^{(2)})^{r_2 - 1} \cdots (\Phi^{(h)})^{r_h}\bigr]
\]
is $\xi_j U_1^{r_1 - \varpi + 1} U_2^{r_2} \cdots U_h^{r_h}$. Meanwhile, every term of $\widetilde{R}_N(\mathbf{y} + f(\boldsymbol{\Phi}))$ of $\mathbf{y}$-degree~$1$ and total $\boldsymbol{\Phi}$-degree $D - \varpi = (q_0 - 1) \varpi$ arises from a degree-$q_0$ monomial taking $\beta_f (\Phi^{(l)})^\varpi$ in every factor, so every $\Phi^{(l)}$-exponent is divisible by~$\varpi$.

Since $\varpi \nmid (r_2 - 1)$, extracting the two coefficients gives
\[
  (r_1 - \varpi + 1) \sum_{j=1}^{s_L} \xi_j \tilde{\alpha}_j^{D - \varpi} = -v_1 c_{N, \mathbf{v}} \beta_f^{q_0 - 1} \neq 0 \qquad \text{and} \qquad r_2 \sum_{j=1}^{s_L} \xi_j \tilde{\alpha}_j^{D - \varpi} = 0.
\]
Since $1 \le r_1 - \varpi + 1, r_2 \le B$, both prefactors lie in $K^\times$, a contradiction. Thus $H(\mathbf{U})$ is again pure univariate ($r_* = D$).

Finally, suppose $s_L = N - 1$ ($L = 1$) and $d_1 < d_0 < 2 d_1$. Put $\Delta d := d_0 - d_1 \in \{1, \dots, d_1 - 1\}$; note $s_L \ge 4$, since $s_L = 3$ and $q_0 d_0 = 2 d_1$ with $q_0 = 1$ would force $d_0 = 2 d_1$. Shift so that $\hat{a}_1 = 0$ and set $\beta_N := [t^{d_0}] \hat{a}_N \in \widetilde{K}^\times$.

For $0 \le p' \le \Delta d - 1$ and $1 \le k \le s_L - 2$, we have $(q_0 - D + k) d_0 = k d_1 - (D - k)\Delta d \le k d_1 - \Delta d < k d_1 - p'$, so repeating the downward induction from the proof of Theorem~(thm:polarized-tropical)(c)(ii) down to degree $d_1 - \Delta d + 1$ produces a monic polynomial $\Phi_0 \in \widetilde{K}[t]$ of degree~$d_1$ supported on degrees $> d_1 - \Delta d$. Letting $f_{\Delta d} \in \widetilde{K}[x]$ be the unique Lagrange interpolating polynomial of degree at most $s_L - 1$ satisfying $f_{\Delta d}(\alpha_j) = [t^{d_1 - \Delta d}] \hat{a}_j$ for $1 \le j \le s_L$ (so $f_{\Delta d}(0) = f_{\Delta d}(\alpha_1) = 0$), we therefore have
\[
  \hat{a}_j = \alpha_j \Phi_0(t) + f_{\Delta d}(\alpha_j) t^{d_1 - \Delta d} + O\bigl(t^{d_1 - \Delta d - 1}\bigr) \qquad (1 \le j \le s_L).
\]
For $p' = \Delta d$ and $1 \le k \le s_L - 3$, we still have $(q_0 - D + k) d_0 \le k d_1 - 2\Delta d < k d_1 - \Delta d$, so $\widetilde{R}_N$ contributes~$0$ and Lagrange orthogonality forces $\deg f_{\Delta d} \le 2$; put $\kappa := [x^2] f_{\Delta d}(x) \in \widetilde{K}$.

Set $g := \gcd(d_0, d_1)$, $d_0' := d_0 / g$, and $d_1' := d_1 / g$. Since $1 < d_0' / d_1' < 2$ and $\gcd(d_0', d_1') = 1$, we have $d_1' \ge 2$ and $d_0' \ge 3$. For any $\lambda_{\mathbf{r}} \neq 0$ (with $\mathbf{v} = (d_1 / d_0) \mathbf{r} \in \Z_{\ge 0}^h$ and $c_{N, \mathbf{v}} \beta_N^{q_0} = -\lambda_{\mathbf{r}}$) and any $l$ with $r_l \ge 1$, write $r_l = \omega_l d_0'$ and $v_l = \omega_l d_1'$ ($\omega_l \in \Z_{\ge 1}$); then $r_l \ge 3$, $v_l \ge 2$, and
\[
  (r_l - 1) d_1 - \Delta d = r_l d_1 - d_0 = (v_l - 1) d_0 > 0.
\]

Now equate the coefficient of $y_l t_l^{(v_l - 1) d_0} \prod_{l' \neq l} t_{l'}^{v_{l'} d_0}$ in~(eq:reduced-rel) to~$0$. Its $d_1$-weight is $D d_1 - \Delta d > (D - 1) d_1$, so on $C^{(1)}$ only the monomial $\lambda_{\mathbf{r}} \mathbf{U}^{\mathbf{r}}$ of $H_j = w_j^{(1)} H$ contributes; terms coming solely from $\Phi_0$ carry $\sum_{j=1}^{s_L} w_j^{(1)} \alpha_j^{s_L - 2} = 0$, leaving $\lambda_{\mathbf{r}} r_l(r_l - 1) \sum_{j=1}^{s_L} w_j^{(1)} \alpha_j^{s_L - 3} f_{\Delta d}(\alpha_j) = \lambda_{\mathbf{r}} r_l(r_l - 1) \kappa$. On $\widetilde{R}_N$, the $d_0$-weight is $q_0 d_0$, giving $v_l c_{N, \mathbf{v}} \beta_N^{q_0 - 1} = -\lambda_{\mathbf{r}} v_l / \beta_N$. Hence
\[
  \lambda_{\mathbf{r}} \bigl(r_l (r_l - 1) \kappa - v_l / \beta_N\bigr) = 0.
\]
Multiplying by $\beta_N / \lambda_{\mathbf{r}} \in \widetilde{K}^\times$ yields $\omega_l d_0' (r_l - 1) \beta_N \kappa = \omega_l d_1'$. Since $1 \le \omega_l < r_l \le B$ and $1 \le d_1' < d_0' \le r_l \le B$ and $\charK(K) = 0$ or $\charK(K) > B$, we may divide by $\omega_l d_0' \in K^\times$ (avoiding any factor~$g$), obtaining
\[
  (r_l - 1) \beta_N \kappa = \frac{d_1'}{d_0'} \in K^\times.
\]
Because the elements $r_l - 1 \in \{2, \dots, B - 1\}$ are pairwise distinct in $K^\times$, every nonzero coordinate $r_l$ of every $\lambda_{\mathbf{r}} \neq 0$ equals a single common integer $r_* \in \{3, \dots, B\}$.

We now perform the scalar extraction uniformly across all $L \ge 1$ cases. Fix $j_* \in C^{(L)}$ and choose a minimal subset $I \subseteq \{1, \dots, h\}$ such that $H_{j_*}|_I \neq 0$ (setting $U_{l'} = 0$ for $l' \notin I$). Because every nonzero exponent of every monomial of $H_{j_*}$ equals $r_*$, the restriction $H_{j_*}|_I = c \prod_{l \in I} U_l^{r_*}$ ($c \in K^\times$) is a single monomial of total degree $|I| r_* = D$.

To discard the slots outside~$I$ we cannot simply substitute $U_{l'} = 0$, because slot~$l'$ carries $y_{l'} + \tilde{a}_j^{(l')}$, which differs from one~$j$ to the next. A linear functional on that slot is the substitute: on the $j_*$-th polynomial it acts exactly as $U_{l'} \mapsto 0$, so the top part $H_{j_*}|_I$ survives, while on every other~$j$ it replaces the slot-$l'$ dependence by a scalar and can only lower degree. Put $V := \Span_K\{(y + \tilde{a}_j)^k : 1 \le j \le N,\; 0 \le k \le B\} \subseteq R[y]$, and choose a $K$-linear functional $\phi \colon V \to K$ satisfying $\phi((y + \tilde{a}_{j_*})^k) = \mathbf{1}_{k = 0}$ for all $0 \le k \le B$ (possible because $1, y + \tilde{a}_{j_*}, \dots, (y + \tilde{a}_{j_*})^B$ have distinct $y$-degrees).

Applying $\id_I \otimes \bigotimes_{l' \notin I} \phi$ to~(eq:reduced-rel) followed by multiplication $R[y]^{\otimes_K I} \to R[y]$ produces a scalar identity $\sum_{j=1}^N \widetilde{Q}_j(y + \tilde{a}_j) = 0$ in $R[y]$ with $\deg \widetilde{Q}_j \le \deg_{\mathrm{tot}} \widetilde{R}_j \le D$. For every $j \in C^{(L)}$, any monomial of $\widetilde{R}_j$ with positive degree outside $I$ drops to degree at most $D - 1$ after applying $\phi$, so~(eq:lagrange-prop) yields
\[
  [t^D] \widetilde{Q}_j = H_j|_I(1, \dots, 1) = \eta_j H_{j_*}|_I(1, \dots, 1) = \eta_j c \in K^\times.
\]
Hence $\deg \widetilde{Q}_j = D$ for every $j \in C^{(L)}$ (even if $B < \charK(K) \le D$). Setting $Q_j(t) := \widetilde{Q}_j(t / c_j)$ and substituting $y \mapsto b$ completes the proof of Theorem~(thm:polarized-tropical)(c)(iii), and hence of Theorem~(thm:polarized-tropical).

## Diagonal-derivative rigidity and length-five complexity equality

The one new fact needed beyond Hasse-lowering and slot restriction is that differentiating one slot breaks the antisymmetry of the diagonal-vanishing cubic: $\partial_u(u^2 v - u v^2)|_{u = v} = v^2$, which integrates back to $v^3 / 3 \neq 0$ in characteristic~$0$.

**Proof (Proof of Theorem~(thm:length-five)\textup{(a)}).** 
Put $\rho := \deg_{\mathrm{tot}} R_i \ge d \in \{1, 2, 3\}$. Replacing $R_j(\mathbf{U})$ by $R_j(c_j \mathbf{U})$ as in~(eq:reduced-rel) (which preserves every partial and total degree), we reduce the given polarized relation to $\sum_{j=1}^N R_j(m_1 + \tilde{a}_j^{(1)}, \dots, m_h + \tilde{a}_j^{(h)}) = 0$ in $R[m]^{\otimes_K h}$, lifting any scalar identity back via $m \mapsto b$ and $Q_j(t) \mapsto Q_j(t / c_j)$.

Choose a nonzero monomial $c \prod_{l=1}^h U_l^{r_l}$ of $R_i$ with $\sum_{l=1}^h r_l = \rho$ ($r_l \le B$), and choose integers $0 \le e_l \le r_l$ summing to $\rho - d$. Because $\charK(K) = 0$ or $\charK(K) > B \ge r_l$, we have $\prod_{l=1}^h \binom{r_l}{e_l} \in K^\times$; applying $D_{(m_1, \dots, m_h)}^{(\mathbf{e})}$ gives $R_j^\flat := D_{\mathbf{U}}^{(\mathbf{e})} R_j$ satisfying $\deg_{\mathrm{tot}} R_i^\flat = d$ and $\max_j \deg_{\mathrm{tot}} R_j^\flat \le \max_j \deg_{\mathrm{tot}} R_j - (\rho - d)$.

Next, choose $I \subseteq \{1, \dots, h\}$ of minimum cardinality such that $\deg_{\mathrm{tot}}(R_i^\flat|_{\{U_{l'} = 0 : l' \notin I\}}) = d$. Minimality ensures that the degree-$d$ homogeneous part $H_I \neq 0$ of $R_i^\flat|_{\{U_{l'} = 0 : l' \notin I\}}$ is divisible by $\prod_{l \in I} U_l$, so $1 \le k := |I| \le d$.

Set $B' := \max_{j,l} \deg_{U_l} R_j^\flat$. As in the scalar extraction of Section~(sec:polarized-tropical), choose a $K$-linear functional $\phi \colon \Span_K\{(m + \tilde{a}_j)^q : 1 \le j \le N,\; 0 \le q \le B'\} \to K$ satisfying $\phi((m + \tilde{a}_i)^q) = \mathbf{1}_{q = 0}$ for $0 \le q \le B'$. Applying $\id_{R[m]^{\otimes I}} \otimes \bigotimes_{l' \notin I} \phi$ yields a relation $\sum_{j=1}^N S_j(\{m_l + \tilde{a}_j^{(l)}\}_{l \in I}) = 0$ in $R[m]^{\otimes_K I}$ with $\deg_{\mathrm{tot}} S_i = d$, top homogeneous part $H_I$, and $\max_j \deg_{\mathrm{tot}} S_j \le \max_j \deg_{\mathrm{tot}} R_j^\flat$. Relabel $I = \{1, \dots, k\}$.

If $k = 1$, then $S_i$ is already univariate of degree~$d$. If $k = d$, then $H_I = c' U_1 \cdots U_d$ ($c' \in K^\times$), so applying the multiplication map $R[m]^{\otimes_K d} \to R[m]$ produces $Q_j(t) := S_j(t, \dots, t)$ with $\sum_{j=1}^N Q_j(m + \tilde{a}_j) = 0$, $[t^d] Q_i = c' \neq 0$, and $\max_j \deg Q_j \le \max_j \deg_{\mathrm{tot}} R_j^\flat$. Since $d \in \{1, 2\}$ forces $k \in \{1, d\}$, this proves~(a)(i).

Suppose now that $\charK(K) = 0$ and $(k, d) = (2, 3)$, so $H_I(u, v) = c_1 u^2 v + c_2 u v^2$ with $c_1, c_2 \in K$ not both zero. If $c_1 + c_2 \neq 0$, setting $Q_j(t) := S_j(t, t)$ again gives $\deg Q_i = 3$. Assume therefore that $c_1 + c_2 = 0$, whence $c_1 \in K^\times$.

Pick any index $j_0 \neq i$ (using $N \ge 2$), shift $m_l \mapsto m_l - \tilde{a}_{j_0}^{(l)}$ so that $\hat{a}_j := \tilde{a}_j - \tilde{a}_{j_0}$ satisfies $\hat{a}_{j_0} = 0$, and define $g_j(w) := (\partial_u S_j)(w, w)$ and $G_j(w) := \int_0^w g_j(z)\, dz \in K[w]$ for each $1 \le j \le N$.

We now differentiate one slot and integrate back. For every canonical derivation $\partial = \partial_{x_a}$ on $R$ in Setting~Poly (respectively $\partial = \partial_t \colon R \to K((t^{-1}))$ in Setting~Laur), applying $\partial \otimes \id$ to $\sum_{j=1}^N S_j(m_1 + \hat{a}_j^{(1)}, m_2 + \hat{a}_j^{(2)}) = 0$ followed by multiplication into $K[\mathbf{x}, m]$ (respectively $K((t^{-1}))[m]$) gives
\begin{equation}
  0 = \sum_{j=1}^N (\partial \hat{a}_j)\, g_j(m + \hat{a}_j) = \partial\!\left(\sum_{j=1}^N G_j(m + \hat{a}_j)\right).
\end{equation}
Because $\charK(K) = 0$, the common kernel of these derivations is $K[m]$, so $\sum_{j=1}^N G_j(m + \hat{a}_j) = \kappa(m)$ for some $\kappa(m) \in K[m]$. Absorbing $-\kappa(m)$ into $G_{j_0}$ (since $j_0 \neq i$ and $\hat{a}_{j_0} = 0$) and shifting $m \mapsto m + \tilde{a}_{j_0}$ produces a scalar relation $\sum_{j=1}^N \widetilde{G}_j(m + \tilde{a}_j) = 0$ in $R[m]$ with
\[
  [w^3] \widetilde{G}_i = [w^3] G_i = \frac{1}{3} [w^2] g_i = \frac{1}{3}(2 c_1 + c_2) = \frac{c_1}{3} \neq 0,
\]
so $\deg \widetilde{G}_i = 3$. Since $\cA_i(P) \le \Pi_i(P)$ always holds ($h = 1$), $\cA_i(P) \le 2$ implies $\Pi_i(P) = \cA_i(P)$, proving~(a)(ii).

**Proof (Proof of Theorem~(thm:length-five)\textup{(b)}).** 
Let $\charK(K) = 0$ and $2 \le N \le 6$. By Theorem~(thm:polarized-tropical)(a), $\Pi_i(P) \le N - 2 \le 4$. If $\Pi_i(P) \le 3$, part~(a)(ii) yields $\cA_i(P) = \Pi_i(P)$. If $\Pi_i(P) = 4$, then $N = 6$ and $D = 4 = N - 2$; any polarized relation achieving $\deg_{\mathrm{tot}} R_i = 4$ places $i \in C^{(L)}$ by Theorem~(thm:polarized-tropical)(c)(i) (since every index outside $C^{(L)}$ has total degree at most~$3$), and Theorem~(thm:polarized-tropical)(c)(iii) produces a scalar relation with $\deg Q_i = 4$, whence $\cA_i(P) = 4 = \Pi_i(P)$.

Finally, let $\vec{P}$ be an integral polynomial progression as in part~(b), of any length~$\ell \ge 1$. Kuca~\cite[Theorem~1.18]{Kuc23} gives $\cW_i(\vec{P}) = \cA_i(\vec{P})$, and Gupta~\cite[Theorem~1.2]{Gup26} gives $\Pi_i(\vec{P}) = \cT_i(\vec{P}) = \HK_i(\vec{P})$ for the polarized complexity of~\cite[Definition~1.1]{Gup26}, which restricts each $R_j$ to the ideal $(U_1 \cdots U_h)\, \Q[\mathbf{U}]$, whereas~(eq:def-Pi) allows arbitrary~$R_j$.

The two suprema agree. Because $a_j(0) = 0$, every $P_j$ vanishes at $(m_l, n_l) = (0, 0)$, so substituting zero in the slots outside a set $A \subseteq \{1, \dots, h\}$ and using inclusion--exclusion over the subsets of~$A$ turns any relation into one whose polynomials $R_j^A$ are the parts of $R_j$ supported on exactly the slots in~$A$. Taking $A$ to be the slot support of a top-degree monomial of $R_i$ keeps $\deg_{\mathrm{tot}} R_i^A = \deg_{\mathrm{tot}} R_i$ (cf.\ the remark after~\cite[Definition~1.1]{Gup26}); this is where the normalization $a_j(0) = 0$ in Theorem~(thm:length-five)(b) is used.

With this identification, $\cA_i \le \Pi_i$ (take $h = 1$) and Theorem~(thm:polarized-tropical)(a) give~(eq:complexity-chain) for every~$\ell$. Part~(a)(ii) gives $\cW_i(\vec{P}) \le 2$ if and only if $\HK_i(\vec{P}) \le 2$: if $\cA_i \le 2$ then $\Pi_i = \cA_i$, and if $\Pi_i \le 2$ then $\cA_i \le \Pi_i \le 2$. For $\ell \le 5$ we have $N \le 6$, and the equality $\cA_i(P) = \Pi_i(P)$ just proved yields~(eq:five-way).

## Prime-characteristic breakdown for cubic rigidity

When $\charK(K) = p \ge 5$, the integration step following~(eq:deriv-int) breaks at $x$-degree~$p$: a scalar sum $\sum_j \beta_j f_j(x)^3$ can be nonzero precisely at $x^p$ while its derivative vanishes modulo~$p$. To convert this algebraic mechanism into a genuine separation $\cA_i^{< p}(F) = 2 < 3 \le \Pi_i^{< p}(F)$, we must ensure that the antisymmetric cubic vanishes identically while *every* scalar relation of degree $3 \le k \le p - 1$ is obstructed.

This section adapts the Walsh-character, covering-avoidance, and digit-isolation scheme of Gupta~\cite[Section~8]{Gup26} from degree~$4$ in characteristic~$0$ to degree~$3$ in characteristic $p \ge 5$. The whole section runs on one reformulation. We take every coefficient of every $f_v$ to be a combination of Walsh characters $\chi_s(v)$ on an $\F_2$-vector space~$E$, and the weights to be $\beta_v = \chi_{s_*}(v)$; orthogonality of characters then gives
\begin{equation}
  \sum_{v \in E} \beta_v \chi_{s_1}(v) \cdots \chi_{s_k}(v) = |E| \cdot \mathbf{1}[s_1 + \cdots + s_k = s_*].
\end{equation}
The required identities therefore become avoidance conditions on sums of at most three frequencies equal to~$s_*$ (apart from the designated degree-$p$ triples, whose contributions cancel modulo~$p$ by telescoping), and the obstructions become covering conditions by $3$-, $4$-, and $2$-sums (Lemma~(lem:covering-avoidance)). This is why $N$ is a power of~$2$, why the signs are $\pm 1$, and why the rest of the section is additive combinatorics.

In Lemma~(lem:mod-p-blocks), put $r := (p - 1)/2$ and take the degree cap to be $m_0 := r + 1 = (p + 1)/2$ rather than~$r$. This extra degree is essential. If every $f_v$ had degree at most~$r$, then for $1 \le A \le r$ the subtracted term $f_v(x) f_v(y)^2$ would have $x$-degree at most $r < p - A$. The coefficient of $x^{p - A} y^A$ in $\sum_v \beta_v \bigl(f_v(x)^2 f_v(y) - f_v(x) f_v(y)^2\bigr)$ would then be $\sum_v \beta_v \bigl([x^{p - A}] f_v^2\bigr)\bigl([x^A] f_v\bigr)$, and summing these $r$ vanishing conditions over~$A$ gives exactly $\sum_v \beta_v [x^p] f_v^3 = 0$. Adjoining the part $r + 1 = p - r$ introduces an opposite-sign contribution at $A = r$, enabling mod-$p$ cancellation while keeping $[x^p] f^3$ nonzero.

**Lemma (Telescoping mod-$p$ antisymmetric identity and $2$-bit character blocks).** 
Let $p \ge 5$ be a prime, and set $r := (p - 1)/2 \ge 2$ and $m_0 := r + 1$. There exist a finite-dimensional $\F_2$-vector space $E$ equipped with a nondegenerate symmetric bilinear pairing $\langle \cdot, \cdot \rangle \colon E \times E \to \F_2$, a distinguished nonzero vector $s_* \in E$, a subset $\cF \subset E \setminus \{0, s_*\}$, and polynomials $f_v(x) = \sum_{d=1}^{m_0} c_d(v) x^d \in \F_p[x]$ \textup{(}$v \in E$\textup{)} such that, writing $\chi_s(v) := (-1)^{\langle s, v \rangle} \in \{\pm 1\} \subset \F_p^\times$, $\beta_v := \chi_{s_*}(v)$, and $\widehat{g}(t) := \sum_{v \in E} g(v) \chi_t(v)$ for the Walsh--Fourier transform of $g \colon E \to \F_p$:

  
- $\supp(\widehat{c_d}) \subseteq \cF$ for all $1 \le d \le m_0$, and $\cF_2 := \supp(\widehat{c_r}) + \supp(\widehat{c_{r+1}})$ is disjoint from $\{0, s_*\} \cup (s_* + \cF)$;
  
- the identities
  \begin{equation}
    \sum_{v \in E} \beta_v = \sum_{v \in E} \beta_v f_v = \sum_{v \in E} \beta_v (f_v \otimes f_v) = \sum_{v \in E} \beta_v (f_v^2 \otimes f_v - f_v \otimes f_v^2) = 0
  \end{equation}
  hold;
  
- the scalar cube sum is
  \begin{equation}
    \sum_{v \in E} \beta_v f_v^3 = 3 |E|\, x^p \neq 0 \qquad \text{in } \F_p[x].
  \end{equation}

**Proof.** 
Consider the set of unordered triples $\cP_p := \{(d_1 \le d_2 \le d_3) \in \{1, \dots, m_0\}^3 : d_1 + d_2 + d_3 = p\}$. Because $p$ is odd and $3 \nmid p$ (as $p \ge 5$), no triple $T \in \cP_p$ is constant, so its $S_3$-stabilizer size satisfies $|\Stab(T)| \in \{1, 2\}$. Define integer weights $w(T)$ ($T \in \cP_p$) by the formal sum
\[
  \sum_{T \in \cP_p} w(T)\, [T] := [(1, r, r)] + \sum_{d=1}^{r - 1} \bigl([(d + 1, r - d, r)] - [(d, r - d, r + 1)]\bigr),
\]
where each triple is identified with its sorted representative in $\cP_p$, and put $\gamma(T) := 2^{-1} |\Stab(T)| w(T) \in \F_p$.

Each difference $[(d + 1, r - d, r)] - [(d, r - d, r + 1)]$ in this sum keeps the part sum equal to~$p$ while moving one unit from part $d$ to $d + 1$ and one unit from part $r + 1$ to~$r$. Seeded by $[(1, r, r)]$, these moves make the weighted contributions of the triples to the antisymmetric cubic telescope to a multiple of~$p$, while $\sum_{T \in \cP_p} w(T) = 1$ keeps their weighted contribution to the cube nonzero; we now verify both.

For formal indeterminates $c_1, \dots, c_{m_0}$ and $f(x) = \sum_{d=1}^{m_0} c_d x^d$, write $c_T := c_{d_1} c_{d_2} c_{d_3}$ for $T = (d_1, d_2, d_3) \in \cP_p$. Every monomial of $[c_T](f(x)^2 f(y) - f(x) f(y)^2)$ has the form $x^{p-A} y^A$ with $1 \le A \le p - 1$ (since $f$ has no constant term), and this expression is antisymmetric under $x \leftrightarrow y$, so it suffices to check the coefficients of $x^{p-A} y^A$ for $1 \le A \le r$ (note $p = 2r + 1$). For each $1 \le A \le r$, define $\tilde{\mu}_d$ ($1 \le d \le p - 1$) by $\tilde{\mu}_A := 1$, $\tilde{\mu}_{p - A} := -1$, and $\tilde{\mu}_d := 0$ otherwise.

In $f(x)^2 f(y) - f(x) f(y)^2$, a triple $T = (d_1, d_2, d_3)$ with $d_1 + d_2 + d_3 = p$ contributes $2 |\Stab(T)|^{-1} (\tilde{\mu}_{d_1} + \tilde{\mu}_{d_2} + \tilde{\mu}_{d_3})$ to $[c_T][x^{p - A} y^A]$: if $d_1 < d_2 < d_3$ then $|\Stab(T)| = 1$ and $c_{d_1} c_{d_2} c_{d_3}$ contributes $2 \sum_{i=1}^3 (x^{p - d_i} y^{d_i} - x^{d_i} y^{p - d_i})$, since each choice of the unpaired part $d_i$ admits $2$ orderings of the other two parts in the squared factor.

If instead $T = \{a, b, b\}$ ($a \neq b$) then $|\Stab(T)| = 2$ and $c_a c_b^2$ contributes $x^{2b} y^a + 2 x^{a+b} y^b - x^a y^{2b} - 2 x^b y^{a+b}$.

Combining the two cases, since $2 |\Stab(T)|^{-1} \gamma(T) = w(T)$ in $\F_p$, the weighted coefficient of $x^{p - A} y^A$ is
\begin{align*}
  \sum_{T \in \cP_p} \gamma(T)\, [c_T][x^{p - A} y^A]\bigl(f(x)^2 f(y) - f(x) f(y)^2\bigr)
  &= \sum_{T = (d_1, d_2, d_3)} w(T) (\tilde{\mu}_{d_1} + \tilde{\mu}_{d_2} + \tilde{\mu}_{d_3}) \\
  &= (\tilde{\mu}_1 + 2 \tilde{\mu}_r) + \sum_{d=1}^{r - 1} (\tilde{\mu}_{d+1} - \tilde{\mu}_d + \tilde{\mu}_r - \tilde{\mu}_{r+1}) \\
  &= p \tilde{\mu}_r = 0 \qquad \text{in } \F_p,
\end{align*}
where we used telescoping of $\tilde{\mu}_{d+1} - \tilde{\mu}_d$ to $\tilde{\mu}_r - \tilde{\mu}_1$ together with $\tilde{\mu}_{r+1} = \tilde{\mu}_{p - r} = -\tilde{\mu}_r$. Meanwhile, in $f(x)^3$, each $T \in \cP_p$ contributes $6 |\Stab(T)|^{-1}$ to $[c_T][x^p]$, so
\[
  \sum_{T \in \cP_p} \gamma(T)\, [c_T][x^p]\bigl(f(x)^3\bigr) = 3 \sum_{T \in \cP_p} w(T) = 3 \in \F_p^\times.
\]

Now let $\cP_p^+ := \{\tau \in \cP_p : \gamma(\tau) \neq 0\}$, and set $E := \F_2^{1 + 2 |\cP_p^+|}$ (with its standard coordinate dot product $\langle \cdot, \cdot \rangle$) and basis $\{s_*\} \cup \{u_{\tau, 1}, u_{\tau, 2} : \tau \in \cP_p^+\}$. Initialize $c_d \equiv 0$ on $E$ ($1 \le d \le m_0$).

For each $\tau \in \cP_p^+$ with $\gamma_\tau := \gamma(\tau) \in \F_p^\times$, we add character combinations supported on the disjoint $2$-bit block $\Span_{\F_2}(u_{\tau, 1}, u_{\tau, 2})$: if $\tau = (d_1, d_2, d_3)$ has $d_1 < d_2 < d_3$, add $(\gamma_\tau \chi_{u_{\tau, 1}},\; \chi_{u_{\tau, 2}},\; \chi_{s_* + u_{\tau, 1} + u_{\tau, 2}})$ to $(c_{d_1}, c_{d_2}, c_{d_3})$; if $\tau$ has multiset $\{a, b, b\}$ with $a \neq b$, add $(2^{-1} \gamma_\tau \chi_{u_{\tau, 1} + u_{\tau, 2}},\; \chi_{u_{\tau, 1}} + \chi_{s_* + u_{\tau, 2}})$ to $(c_a, c_b)$.

Put $\cF := \bigcup_{d=1}^{m_0} \supp(\widehat{c_d}) \subset E \setminus \{0, s_*\}$. Each element of $\cF$ has nonzero projection onto exactly one $2$-bit block $\tau \in \cP_p^+$, so no $1$-sum or $2$-sum from $\cF$ equals $s_*$, and the only $3$-sums from $\cF$ equalling $s_*$ are the single-block triples corresponding to $\tau \in \cP_p^+$, where $\sum_{v \in E} \beta_v c_{d_1}(v) c_{d_2}(v) c_{d_3}(v) = |E| \gamma(\tau)$. By~(eq:walsh-orth), this yields~(b) and~(c) directly (noting $|E| = 2^{1 + 2 |\cP_p^+|} \not\equiv 0 \pmod p$).

Finally, because $r + (r + 1) = p$, no triple in $\cP_p$ contains both $r$ and $r + 1$. Thus $\supp(\widehat{c_r})$ and $\supp(\widehat{c_{r+1}})$ live on disjoint sets of $2$-bit blocks, so every element of $\cF_2$ has nonzero projection onto two distinct $2$-bit blocks and hence lies outside $\{0, s_*\} \cup (s_* + \cF)$, proving~(a).

**Lemma (Covering-avoidance set via Janson's inequality and $4$-disjoint bowties).** 
Let $E$, $s_*$, $\cF$, and $\cF_2$ be as in Lemma~\textup{(lem:mod-p-blocks)}. Then there exist an integer $n \ge 1$ and a subset $S' \subset H := E \oplus \F_2^{\cF_2} \oplus \F_2^n$ \textup{(}identifying $E$ with $E \times \{0\} \times \{0\}$\textup{)} such that:

  
- $S'$ spans $H$;
  
- no sum of $1$, $2$, or $3$ elements \textup{(}distinct or repeated\textup{)} from $\cF \cup S'$ using at least one element of $S'$ equals $s_*$;
  
- every $t \in H \setminus \{0, s_*\}$ is the sum of $3$ distinct elements of $S'$;
  
- $s_*$ is the sum of $4$ distinct elements of $S'$;
  
- every $t \in \cF_2$ is the sum of $2$ distinct elements of $S'$.

Each condition has one job in the proof of Theorem~(thm:char-p-breakdown), where the frequencies in $S'$ are attached to high-degree character terms. Condition~(b), avoiding $s_*$ in all sums of at most three terms, preserves the polarized cubic and scalar quadratic identities of~$f_v$. For a hypothetical scalar relation with coefficients $Q_v(t) = \sum_{u=0}^k q_u(v) t^u$, base-$p$ digit isolation turns~(c), the $3$-covering of $H \setminus \{0, s_*\}$, into $\widehat{q_k} = 0$ off $\{0, s_*\}$ for all $3 \le k \le p - 1$. Since~(b) forbids $3$-sums equal to~$s_*$, the $4$-sum in~(d) is what kills $\widehat{q_k}(s_*)$ for $4 \le k \le p - 1$. Finally,~(e), the $2$-covering of $\cF_2$, forces $\widehat{q_2} = 0$ on $\cF_2$ at $k = 3$, so the quadratic term cannot cancel $[x^p] f_v^3$.

**Proof.** 
Set $E' := E \oplus \F_2^{\cF_2}$, let $\{\mathbf{e}_t : t \in \cF_2\}$ denote the standard basis of $\F_2^{\cF_2}$, put $S_0 := \bigcup_{t \in \cF_2} \{(0, \mathbf{e}_t, 0),\, (t, \mathbf{e}_t, 0)\} \subset E' \times \{0\}$, and set $\cF_* := \cF \cup S_0$. For large $n$, put $H := E' \oplus \F_2^n$, $\kappa := \dim_{\F_2} H$, and $N := |H| = 2^\kappa$, and form a random subset $S \subseteq H \setminus (E' \times \{0\})$ by including each element independently with probability $\alpha := 100 N^{-2/3} (\log N)^{1/3}$. Write $W_v$ for the number of unordered pairs in $S$ summing to~$v$, and $X_t$ for the number of unordered triples in $S$ summing to~$t$.

Our plan is to take a random~$S$, delete one vertex from every $3$-subset of $S$ summing to~$s_*$ (which enforces~(b)), and show that every target~$t$ still keeps a $t$-triple and $s_*$ still keeps a $4$-sum. A deletion destroys a $t$-triple only through a *$(t, s_*)$-bowtie*, a $t$-triple and an $s_*$-triple sharing one vertex (size-$2$ overlaps are bounded directly by $W_v \le 3$), so we must bound bowties.

The density~$\alpha$ balances triple covering ($N^2 \alpha^3 \gg \log N$) against pair avoidance ($N \alpha^2 = o(1)$), so the $2$-covering of $\cF_2$ cannot come from~$S$ and is supplied by the deterministic set~$S_0$. The cap $W_v \le 3$ is the smallest pair multiplicity that survives a union bound over $N$ targets and bounds how many bowties share a vertex, and since three disjoint bowties give only a $\mathrm{polylog}(N)$ union bound, we exclude four. We now verify the following five high-probability events as $n \to \infty$ (with $|E'| = O(1)$ fixed): pair avoidance, bounded pair multiplicity, triple covering, bounded $(t, s_*)$-bowties, and surviving $4$-sums at~$s_*$.

*Pair avoidance and bounded pair multiplicity.* The expected number of unordered pairs in $S$ summing into $\{s_*\} \cup (s_* + \cF_*)$ is $O(N \alpha^2) = O(N^{-1/3} (\log N)^{2/3}) = o(1)$, so with probability $1 - o(1)$ no such pair exists. Moreover, by the union bound,
\[
  \mathbb{P}(\exists v \neq 0 : W_v \ge 4) \;\le\; N \binom{N/2}{4} \alpha^8 = O\bigl(N^{-1/3} (\log N)^{8/3}\bigr) = o(1),
\]
so $W_v \le 3$ holds for all $v \neq 0$ with probability $1 - o(1)$.

*Triple covering.* For every $t \neq 0$, we have $\mu := \mathbb{E}[X_t] = (1 + o(1)) \frac{1}{6} N^2 \alpha^3 = (1 + o(1)) \frac{10^6}{6} \log N$. Two distinct triples summing to~$t$ share at most one element, so the dependency parameter~$\Delta$, summing $\mathbb{E}[I_A I_{A'}]$ over unordered pairs of distinct intersecting $t$-triples $A, A'$, satisfies $\Delta \le N (N/2)^2 \alpha^5 = O(N^{-1/3} (\log N)^{5/3}) = o(1)$. By Janson's lower-tail inequality~\cite[Theorem~2.14]{JLR00} (with $\bar{\Delta} = \mu + 2\Delta$, as in~\cite[Remark~2.15]{JLR00}),
\[
  \mathbb{P}\bigl(X_t \le \mu / 2\bigr) \;\le\; \exp\!\left(-\frac{\mu^2}{8(\mu + 2\Delta)}\right) = O\bigl(N^{-20000}\bigr) \ll N^{-2},
\]
so $X_t \ge \mu / 2$ for every $t \neq 0$ with probability $1 - o(1)$.

*Bounded bowties.* Fix $t \notin \{0, s_*\}$. Formally, a $(t, s_*)$-bowtie is a $5$-subset $\{\sigma_1, \dots, \sigma_5\} \subset S$ with $\sigma_1 + \sigma_2 + \sigma_3 = s_*$ and $\sigma_1 + \sigma_4 + \sigma_5 = t$; let $Z_t$ count the $(t, s_*)$-bowties in $S$. On the event that $W_v \le 3$ for all $v \neq 0$, any vertex $a \in S$ belongs to at most $3 \cdot 3 = 9$ bowties as the center~$\sigma_1$, at most $3 \cdot 2 \cdot 3 = 18$ as a member of $\{\sigma_2, \sigma_3\}$, and at most $18$ as a member of $\{\sigma_4, \sigma_5\}$, hence at most $45$ bowties total.

Each bowtie therefore intersects at most $5 \cdot 44 = 220$ others ($221$ including itself), so $Z_t \ge 664$ forces $4$ pairwise vertex-disjoint $(t, s_*)$-bowties in~$S$.

Since each bowtie has at most $N^3$ choices and occurs with probability $\alpha^5$, a union bound gives
\begin{align*}
  \mathbb{P}\bigl(\exists t \notin \{0, s_*\} : S \text{ has $4$ disjoint $(t, s_*)$-bowties}\bigr)
  &\;\le\; N \frac{(N^3 \alpha^5)^4}{4!} \\
  &\;=\; O\bigl(N^{-1/3} (\log N)^{20/3}\bigr) = o(1),
\end{align*}
whence $Z_t \le 663$ for all $t \notin \{0, s_*\}$ with probability $1 - o(1)$.

*Surviving $4$-sums at $s_*$.* The number $Y_{s_*}$ of $4$-element subsets of $S$ summing to $s_*$ has $\mathbb{E}[Y_{s_*}] = \Theta(N^3 \alpha^4) = \Theta(N^{1/3} (\log N)^{4/3})$ and variance $O(\mathbb{E}[Y_{s_*}] + N^5 \alpha^7 + N^4 \alpha^6) = o((\mathbb{E}[Y_{s_*}])^2)$, so $Y_{s_*} = \Theta(N^{1/3} (\log N)^{4/3})$ with probability $1 - o(1)$ by Chebyshev's inequality.

It remains to keep one such quadruple away from the deleted vertices. The expected number of $s_*$-quadruples in $S$ sharing one or two vertices with an $s_*$-triple in $S$ is $O(N^4 \alpha^6 + N^3 \alpha^5) = O((\log N)^2) = o(\mathbb{E}[Y_{s_*}])$ (sharing three vertices is impossible since $0 \notin S$), so with probability $1 - o(1)$ at least one $s_*$-quadruple is disjoint from all $s_*$-triples in~$S$.

*Cleaning and covering.* Fix a realization $S$ satisfying all five events for $n$ large enough that $\mu / 2 > 681$. Form $S_{\mathrm{clean}} \subseteq S$ by deleting one vertex from each $s_*$-triple in $S$, and set $S' := S_0 \cup S_{\mathrm{clean}}$. Every $t \in \cF_2$ equals $(0, \mathbf{e}_t, 0) + (t, \mathbf{e}_t, 0)$ in $S_0$, proving~(e), and the surviving $s_*$-quadruple gives~(d).

For each $t \notin \{0, s_*\}$, a $t$-triple $\{\sigma_1, \sigma_4, \sigma_5\} \subset S$ is destroyed only if it intersects some $s_*$-triple $\{\sigma_1, \sigma_2, \sigma_3\} \subset S$ in $1$ or $2$ vertices. Intersections of size~$1$ are counted by $Z_t \le 663$; an intersection of size~$2$ (say $\sigma_4 = \sigma_2$) satisfies $\sigma_3 + \sigma_5 = s_* + t \neq 0$, which on $\{W_v \le 3\}$ leaves at most $3$ pairs $\{\sigma_3, \sigma_5\}$ and at most $2 \cdot 3 = 6$ pairs $\{\sigma_1, \sigma_4\}$ per pair $\{\sigma_3, \sigma_5\}$, contributing at most $18$ destroyed triples. Hence at least $\mu / 2 - 681 \ge 1$ triples for $t$ survive in $S_{\mathrm{clean}}$, establishing~(c) and therefore~(a).

*Avoidance verification.* It remains to verify~(b) for any sum of at most $3$ elements from $\cF \cup S_0 \cup S_{\mathrm{clean}}$ using at least one element of $S' = S_0 \cup S_{\mathrm{clean}}$. Any $1$-sum from $S'$ has nonzero $\F_2^{\cF_2}$- or $\F_2^n$-component, so cannot equal $s_*$; the same eliminates every repeated $3$-sum $\sigma + \sigma + \sigma' = \sigma'$ (since $s_* \notin \cF \cup S'$) and every repeated $2$-sum $\sigma + \sigma = 0 \neq s_*$.

For distinct elements, any sum using exactly $1$ element of $S_{\mathrm{clean}}$ has nonzero $\F_2^n$-component; any sum using $2$ distinct elements of $S_{\mathrm{clean}}$ and $0$ or $1$ element of $\cF_* = \cF \cup S_0$ cannot equal $s_*$ by pair avoidance; and $3$ distinct elements of $S_{\mathrm{clean}}$ cannot sum to $s_*$ by construction. Finally, if no element lies in $S_{\mathrm{clean}}$, then $1$ or $3$ elements of $S_0$ give odd Hamming weight in $\F_2^{\cF_2}$, while $2$ distinct elements of $S_0$ cancel in $\F_2^{\cF_2}$ only as $(0, \mathbf{e}_t, 0) + (t, \mathbf{e}_t, 0) = (t, 0, 0)$ with $t \in \cF_2$; adding $0$ or $1$ element of $\cF$ cannot produce $s_*$ because $\cF_2$ is disjoint from $\{s_*\} \cup (s_* + \cF)$ by Lemma~(lem:mod-p-blocks)(a).

**Proof (Proof of Theorem~(thm:char-p-breakdown)).** 
Fix any prime $p \ge 5$, let $E, s_*, \cF, \cF_2, f_v, \beta_v$ be given by Lemma~(lem:mod-p-blocks) (lifting $f_v$ and $\beta_v = \chi_{s_*}(v)$ to $H := E \oplus \F_2^{\cF_2} \oplus \F_2^n$ via the projection $H \to E$), and let $S' = \{s_0, \dots, s_{|S'| - 1}\} \subset H$ be given by Lemma~(lem:covering-avoidance). Set $d_j := ((p - 1) m_0 + 1) p^j$ ($0 \le j \le |S'| - 1$) and define
\[
  F_v(x) := f_v(x) + \sum_{j=0}^{|S'| - 1} \chi_{s_j}(v)\, x^{d_j} \in \F_p[x] \qquad (v \in H).
\]
Because $S'$ spans $H$ (Lemma~(lem:covering-avoidance)(a)), the $N := |H| = 2^\kappa$ polynomials $F_v$ are pairwise distinct and satisfy $F_v(0) = 0$, hence are pairwise essentially distinct.

The identities transfer from $f_v$ to $F_v$. By Lemma~(lem:covering-avoidance)(b), no $\le 3$-sum from $\cF \cup S'$ involving an element of $S'$ equals $s_*$, so all identities~(eq:mod-p-b) pass verbatim from $f_v$ to $F_v$. Expanding $(m_1 + F_v(x_1))^2 (m_2 + F_v(x_2)) - (m_1 + F_v(x_1)) (m_2 + F_v(x_2))^2$ and $(m + F_v(x))^2$ therefore yields part~(a) of Theorem~(thm:char-p-breakdown), whence $\Pi_i^{< p}(F) \ge 3$ and $\cA_i^{< p}(F) \ge 2$ at every coordinate.

To prove part~(b), suppose for contradiction that there exists a scalar relation
\begin{equation}
  \sum_{v \in H} \sum_{u=0}^k q_u(v) \bigl(m + F_v(x)\bigr)^u = 0 \qquad \text{in } \F_p[m, x]
\end{equation}
with $3 \le k \le p - 1$ and $q_k \not\equiv 0$. Write $\widehat{q_u}(t) := \sum_{v \in H} q_u(v) \chi_t(v) \in \F_p$. Because $d_0 = (p - 1) m_0 + 1 > (p - 1) m_0$ and $d_{j+1} = p d_j$, base-$p$ digit uniqueness ensures that for every $1 \le a \le k \le p - 1$ and every $a$-tuple of distinct indices $j_1 < \cdots < j_a$, the monomial $x^{d_{j_1} + \cdots + d_{j_a}}$ has a unique representation as a sum of at most $p - 1$ exponents from $\{1, \dots, m_0\} \cup \{d_0, \dots, d_{|S'| - 1}\}$.

First suppose $4 \le k \le p - 1$. Equating the coefficient of $m^k$ to~$0$ gives $\widehat{q_k}(0) = 0$. For any $3$ distinct elements $s_{j_1}, s_{j_2}, s_{j_3} \in S'$, equating the coefficient of $m^{k-3} x^{d_{j_1} + d_{j_2} + d_{j_3}}$ to~$0$ yields $k(k-1)(k-2) \widehat{q_k}(s_{j_1} + s_{j_2} + s_{j_3}) = 0$; since $k(k-1)(k-2) \in \F_p^\times$, Lemma~(lem:covering-avoidance)(c) forces $\widehat{q_k}(t) = 0$ for all $t \in H \setminus \{0, s_*\}$.

The remaining frequency $s_*$ is handled by a $4$-sum. Taking the distinct $4$-sum $s_{j_1} + s_{j_2} + s_{j_3} + s_{j_4} = s_*$ from Lemma~(lem:covering-avoidance)(d), equating the coefficient of $m^{k-4} x^{d_{j_1} + \cdots + d_{j_4}}$ to~$0$ gives $k(k-1)(k-2)(k-3) \widehat{q_k}(s_*) = 0$, so $\widehat{q_k}(s_*) = 0$. Thus $\widehat{q_k} \equiv 0$, contradicting $q_k \not\equiv 0$.

Descending to $k = 3$, equating the coefficient of $m^3$ to~$0$ gives $\widehat{q_3}(0) = 0$. For every $t \in H \setminus \{0, s_*\}$, choosing $3$ distinct elements $s_{j_1}, s_{j_2}, s_{j_3} \in S'$ with $s_{j_1} + s_{j_2} + s_{j_3} = t$ and equating the coefficient of $m^0 x^{d_{j_1} + d_{j_2} + d_{j_3}}$ to~$0$ gives $6 \widehat{q_3}(t) = 0$, hence $\widehat{q_3}(t) = 0$ (since $p \ge 5$). By Fourier inversion, $q_3(v) = \lambda \chi_{s_*}(v)$ for some $\lambda \in \F_p$, and $\lambda \neq 0$ since $q_3 \not\equiv 0$.

Next, for every $t \in \cF_2$, Lemma~(lem:covering-avoidance)(e) provides distinct $s_{j_1}, s_{j_2} \in S'$ with $s_{j_1} + s_{j_2} = t$. In the coefficient $[m^0 x^{d_{j_1} + d_{j_2}}]$ of~(eq:hyp-scalar), $q_3 F_v^3$ contributes $0$ (by base-$p$ separation, since $d_{j_1} + d_{j_2}$ is not a sum of $3$ exponents from $\{1, \dots, m_0\} \cup \{d_j\}$) and $q_2 F_v^2$ contributes $2 \widehat{q_2}(t)$, forcing $\widehat{q_2}(t) = 0$.

Finally, equate the coefficient of $m^0 x^p$ in~(eq:hyp-scalar) to~$0$: the term $q_1 F_v$ contributes~$0$ because $m_0 < p < d_0$; the term $q_2 F_v^2$ contributes $\sum_{v \in H} q_2(v) \cdot 2 c_r(v) c_{r+1}(v)$ (as $p = r + (r + 1)$ is the only way to write $p$ as a sum of two exponents of $F_v$, every $d_j$ exceeding~$p$), which vanishes because $\supp(\widehat{c_r c_{r+1}}) \subseteq \cF_2$ where $\widehat{q_2}$ vanishes; and $q_3 F_v^3$ contributes $\lambda \sum_{v \in H} \chi_{s_*}(v) [x^p](f_v^3) = 3 |H| \lambda$ by~(eq:mod-p-c). Because $3 |H| \not\equiv 0 \pmod p$, this forces $\lambda = 0$, a contradiction. Thus $\cA_i^{< p}(F) = 2 < 3 \le \Pi_i^{< p}(F)$ for all $1 \le i \le N$.

For $p = 5$, both the $2$-bit block encoding of Lemma~(lem:mod-p-blocks) and the probabilistic covering set of Lemma~(lem:covering-avoidance) can be replaced by explicit compact choices on $\F_2^7$.

**Proposition (Explicit $128$-term witness over {$\F_5[x).** $}]
Identify each vector $(b_6, \dots, b_0) \in H := \F_2^7$ with the hexadecimal integer $\sum_{k=0}^6 b_k 2^k$, equip $H$ with its standard coordinate dot product $\langle s, v \rangle := \sum_{k=0}^6 s_k v_k \in \F_2$, and define the characters $\chi_s(v) := (-1)^{\langle s, v \rangle} \in \{\pm 1\} \subset \F_5^\times$ for $s, v \in H$. Put $s_* := \mathtt{0x0f}$, $\beta_v := \chi_{s_*}(v) \in \{\pm 1\} \subset \F_5^\times$,
\[
  f_v(x) := \bigl(\chi_{\mathtt{0x08}}(v) + \chi_{\mathtt{0x04}}(v)\bigr) x + \bigl(\chi_{\mathtt{0x06}}(v) + \chi_{\mathtt{0x01}}(v)\bigr) x^2 + 2 \chi_{\mathtt{0x03}}(v)\, x^3 \in \F_5[x],
\]
and $F_v(x) := f_v(x) + \sum_{j=0}^{19} \chi_{s_j}(v)\, x^{13 \cdot 5^j}$ for $v \in H$, where $S' = \{s_0, \dots, s_{19}\}$ is the $20$-element set
\begin{align*}
  S' := \{\, &\mathtt{0x29},\, \mathtt{0x63},\, \mathtt{0x58},\, \mathtt{0x44},\, \mathtt{0x18},\, \mathtt{0x39},\, \mathtt{0x23},\, \mathtt{0x71},\, \mathtt{0x60},\, \mathtt{0x1b}, \\
  &\mathtt{0x5a},\, \mathtt{0x5b},\, \mathtt{0x75},\, \mathtt{0x38},\, \mathtt{0x41},\, \mathtt{0x70},\, \mathtt{0x40},\, \mathtt{0x5e},\, \mathtt{0x3c},\, \mathtt{0x02} \,\}.
\end{align*}
Then the $N = 128$ polynomials $\{F_v\}_{v \in H}$ together with the signs $\{\beta_v\}_{v \in H}$ \textup{(}under any enumeration $(F_1, \beta_1), \dots, (F_N, \beta_N)$ of $\{(F_v, \beta_v)\}_{v \in H}$, setting $F := (m + F_1(x), \dots, m + F_N(x))$\textup{)} satisfy Theorem~\textup{(thm:char-p-breakdown)(a)--(b)} at $p = 5$, and hence $\cA_i^{< 5}(F) = 2 < 3 \le \Pi_i^{< 5}(F)$ at every coordinate $1 \le i \le N$.

**Proof.** 
This $f_v$ is not the $2$-bit block construction of Lemma~(lem:mod-p-blocks); we verify its properties directly. Here $\cF = \bigcup_{d=1}^3 \supp(\widehat{c_d}) = \{\mathtt{0x01}, \mathtt{0x03}, \mathtt{0x04}, \mathtt{0x06}, \mathtt{0x08}\}$ and $\cF_2 = \supp(\widehat{c_2}) + \supp(\widehat{c_3}) = \{\mathtt{0x02}, \mathtt{0x05}\}$. Writing $\oplus$ for bitwise XOR in $\F_2^7$, no $1$- or $2$-sum from $\cF \cup \{0\}$ equals $s_* = \mathtt{0x0f}$, which by~(eq:walsh-orth) gives the first three equalities of~(eq:mod-p-b). The only $3$-sums from $\cF$ equal to~$s_*$ are $\mathtt{0x08} \oplus \mathtt{0x06} \oplus \mathtt{0x01}$, from $c_1 c_2^2$, and $\mathtt{0x08} \oplus \mathtt{0x04} \oplus \mathtt{0x03}$, from $c_1^2 c_3$, so
\[
  \sum_{v \in H} \beta_v c_1(v) c_2(v)^2 = 2|H| \qquad \text{and} \qquad \sum_{v \in H} \beta_v c_1(v)^2 c_3(v) = 4|H|,
\]
and every other cubic monomial in the $c_d$ has $\beta$-sum~$0$. At $p = 5$ we have $r = 2$, $m_0 = 3$, and $\cP_5 = \{(1, 2, 2), (1, 1, 3)\}$ with Lemma~(lem:mod-p-blocks) weights $\gamma(1, 2, 2) = 2$ and $\gamma(1, 1, 3) = -1 \equiv 4$, so these sums equal $\gamma(T)|H|$: this $f_v$ realizes the weights of Lemma~(lem:mod-p-blocks) on overlapping frequencies in $\F_2^4$ rather than on disjoint $2$-bit blocks. The coefficient calculation in the proof of Lemma~(lem:mod-p-blocks) therefore gives both the fourth equality of~(eq:mod-p-b) and $\sum_{v \in H} \beta_v f_v^3 = 3|H|\, x^5 = 4 x^5 \neq 0$ in $\F_5[x]$ (since $|H| = 128$).

Direct finite verification on the $20$-element set $S'$ checks all five properties of Lemma~(lem:covering-avoidance): no $\le 3$-sum from $\cF \cup S'$ using at least one element of $S'$ equals $\mathtt{0x0f}$; the distinct $3$-sums of $S'$ cover all $126$ elements of $H \setminus \{\mathtt{0x00}, \mathtt{0x0f}\}$ (whence $S'$ spans~$H$); the target $s_*$ is $4$-covered by $\mathtt{0x29} \oplus \mathtt{0x63} \oplus \mathtt{0x1b} \oplus \mathtt{0x5e} = \mathtt{0x0f}$; and $\cF_2$ is $2$-covered by $\mathtt{0x58} \oplus \mathtt{0x5a} = \mathtt{0x02}$ and $\mathtt{0x44} \oplus \mathtt{0x41} = \mathtt{0x05}$. Applying the base-$p$ digit-isolation argument from the proof of Theorem~(thm:char-p-breakdown) (valid for $d_j = 13 \cdot 5^j$ since $13 = 4 \cdot 3 + 1$) completes the proof.

## Verification and Acknowledgments

The language models Claude Opus 5.5, Gemini Helium, and Gemini 4 Neon did the heavy lifting on both the proof and the prose; the author claims no mastery of the subject. A computer-checked Lean proof of the main result is archived at <https://doi.org/10.5281/zenodo.25431903>.

\medskip
\noindent**Trust boundary.** The algebraic core of Theorem~(thm:length-five)---the inequality $\Pi_i \le \cA_i$ at every position $0 \le i \le \ell$, over $K = \Q$ with $R = \Q[n]$, for $1 \le \ell \le 5$ and essentially distinct shifts $a_1, \dots, a_\ell \in \Z[n]$---is verified in Lean using only the standard axioms.

The formal statement covers shifts $a_j \in \Z[n]$ only, takes $c_j = 1$, and assumes essential distinctness in place of the normalization $a_j(0) = 0$ of Theorem~(thm:length-five)(b). Integer-valued shifts $a_j \in \Q[n]$ with $a_j(\Z) \subseteq \Z$ (such as $n(n - 1)/2$) reduce to $\Z[n]$ by the rescaling $m \mapsto m / \lambda$ for a common denominator~$\lambda$, which preserves every degree and essential distinctness; this reduction is not mechanized.

Everything else, including Theorems~(thm:polarized-tropical) and~(thm:char-p-breakdown) in full generality over arbitrary fields, is proved by hand and not mechanized. The equalities $\cW_i = \cA_i$ and $\Pi_i = \cT_i = \HK_i$ in Theorem~(thm:length-five)(b) are imported from Kuca~\cite[Theorem~1.18]{Kuc23} and Gupta~\cite[Theorem~1.2]{Gup26} and are not part of the Lean statement. The covering and avoidance properties of the explicit $N = 128$ witness over $\F_5[x]$ (Proposition~(prop:f5-witness)) are established by a direct finite enumeration, fully specified in its proof, over the $\binom{20}{3} = 1140$ three-element subsets of $S'$ and all sums of at most three elements of $\cF \cup S'$ that use an element of~$S'$; no script is archived, and the identities for $f_v$ there are hand-checkable.

## References

- **[BLL07]** V.~Bergelson, A.~Leibman, and E.~Lesigne,
*Complexities of finite families of polynomials, Weyl systems, and constructions in combinatorial number theory*,
J. Anal. Math. **103** (2007), 47--92.

- **[Fr08]** N.~Frantzikinakis,
*Multiple ergodic averages for three polynomials and applications*,
Trans. Amer. Math. Soc. **360** (2008), no.~10, 5435--5475.

- **[Gup26]** A.~Gupta,
*What polynomial progressions see: Polarization and true complexity*,
Zenodo preprint (2026), [doi:10.5281/zenodo.25208353](https://doi.org/10.5281/zenodo.25208353).

- **[JLR00]** S.~Janson, T.~\L uczak, and A.~Ruci\'nski,
*Random Graphs*,
Wiley-Interscience Series in Discrete Mathematics and Optimization, Wiley, New York, 2000.

- **[Kuc23]** B.~Kuca,
*On several notions of complexity of polynomial progressions*,
Ergodic Theory Dynam. Systems **43** (2023), no.~4, 1269--1323, [arXiv:2104.07339](https://arxiv.org/abs/2104.07339).

- **[Kuc26]** B.~Kuca,
*Joint ergodicity --- 40 years on*,
[arXiv:2603.18974](https://arxiv.org/abs/2603.18974) (2026).

- **[Le26]** L.~V.~H.~Le,
*Algebraic complexity, sharp degree profiles, and Hilbert-function rigidity for polynomial progressions*,
Zenodo preprint (2026), [doi:10.5281/zenodo.25361647](https://doi.org/10.5281/zenodo.25361647).

- **[L10]** A.~Leibman,
*Orbit of the diagonal in the power of a nilmanifold*,
Trans. Amer. Math. Soc. **362** (2010), no.~3, 1619--1658.
