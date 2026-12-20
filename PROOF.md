# Complexity Equality for Short Polynomial Progressions and Prime-Characteristic Breakdown

- **Author:** Linh V. H. Le (`Unaffiliated, USA`, ORCID `0009-0009-4743-5806`)
- **Repository:** <https://github.com/linh-math-proofs/polynomial-progression-complexity-equality-length-five>
- **Source problem:** arXiv:2603.18974
- **Canonical files:** [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf) · [`RESEARCH_NOTE.tex`](RESEARCH_NOTE.tex) · [`CITATION.cff`](CITATION.cff)

---
## Abstract

We determine the exact degree and characteristic boundaries for low-degree rigidity between scalar and polarized complexity of polynomial progressions, resolving equality through length $\ell = 5$ in characteristic~$0$. First, a box-degree multivariate Hermite--Hasse bound on the ultrametric degree tree yields tropical upper bounds, sharp degree-profile dominance, caterpillar rigidity, and maximal-degree scalar extraction for polarized relations in characteristic~$0$ or exceeding the maximum partial degree. Second, quadratic and characteristic-$0$ cubic diagonal-derivative rigidity show that algebraic complexity at most~$2$ forces equality with polarized complexity in arbitrary length; paired with maximal-degree extraction, all five notions---Weyl, algebraic, polarized, true, and Host--Kra complexity---coincide at every position for all integral progressions of length $\ell \le 5$, forcing any separation to $\ell \ge 6$. Finally, over $\F_p[x]$ for every prime $p \ge 5$, we construct progressions separating sub-$p$ algebraic complexity~$2$ from polarized complexity at least~$3$, including an explicit $128$-term witness over $\F_5[x]$.

## Introduction and main results

A central question in ergodic Ramsey theory and higher-order Fourier analysis asks whether the algebraic relations governing a polynomial progression
\[
  \vec{P}(m, n) = \bigl(m,\; m + a_1(n),\; \dots,\; m + a_\ell(n)\bigr)
\]
determine its optimal Host--Kra characteristic factor, where $a_1, \dots, a_\ell \in \Z[n]$ are *essentially distinct* (each $a_j$ and each difference $a_i - a_j$ for $i \neq j$ is nonconstant). Setting $N := \ell + 1$ and $a_0 := 0$, Kuca~\cite[Theorem~1.18]{Kuc23} showed that the *Weyl complexity* $\cW_i(\vec{P})$ equals the *algebraic complexity* $\cA_i(\vec{P})$, the maximum degree $\deg Q_i$ occurring in any scalar polynomial identity
\[
  \sum_{j=0}^\ell Q_j\bigl(m + a_j(n)\bigr) = 0 \qquad (Q_j \in \Q[t]).
\]
More recently, Gupta~\cite[Theorem~1.2]{Gup26} proved that the prime-field Gowers-norm *true complexity* $\cT_i(\vec{P})$ and the totally ergodic *Host--Kra complexity* $\HK_i(\vec{P})$ both coincide with the *polarized complexity* $\Pi_i(\vec{P})$, the maximum total degree $\deg_{\mathrm{tot}} R_i$ occurring in any tensor-product identity
\[
  \sum_{j=0}^\ell R_j\bigl(m_1 + a_j(n_1),\; \dots,\; m_h + a_j(n_h)\bigr) = 0 \qquad (h \ge 1,\; R_j \in \Q[U_1, \dots, U_h]).
\]
Gupta~\cite[Lemma~2.1 and Corollary~2.2]{Gup26} settled Problem~34 of Kuca's survey~\cite[Section~6.2]{Kuc26} by proving the uniform polarized upper bound $\Pi_i(\vec{P}) \le \ell - 1$ via confluent Vandermonde derivative matrices; our companion paper~\cite{Le26} gave an independent matrix-free Hermite--Hasse proof of the scalar bound $\cA_i(\vec{P}) \le \ell - 1$, sharp scalar degree-profile dominance, and scalar ultrametric tree bounds (distinct from the direct polarized tropical peeling and maximal-degree rigidity established here).

The long-standing conjecture that Weyl and Host--Kra complexities always coincide (Bergelson--Leibman--Lesigne~\cite[Section~0.B]{BLL07}, Leibman~\cite[Section~0.10]{L10}, Kuca~\cite[Conjecture~1.9]{Kuc23}, and Problem~33 of Kuca's survey~\cite[Section~6.2]{Kuc26}) had been verified for $\ell \le 3$ by Frantzikinakis~\cite{Fr08} and for all homogeneous progressions---including all progressions of global algebraic complexity at most~$1$---by Kuca~\cite[Theorem~1.11]{Kuc23}, yet remained open even for $\ell = 4$. Surprisingly, Gupta~\cite[Theorem~1.4 and Lemma~8.1]{Gup26} refuted universal equality by constructing, via an asymptotic probabilistic argument, a finite progression of very large length with $\cA_i(\vec{P}) = 3 < 4 = \Pi_i(\vec{P})$. In this paper we determine the exact boundary of low-degree equality in both complexity degree ($\cA_i \le 2$ versus $\cA_i = 3$) and characteristic ($\charK = 0$ versus $\charK = p \ge 5$), and prove that $\cA_i$ and $\Pi_i$ (and hence all five complexity notions) agree at every position for all lengths $\ell \le 5$ in characteristic~$0$, pushing any separation to $\ell \ge 6$.

### Setup and notation

Throughout, let $K$ be a field, let $N \ge 2$ be an integer, and let $R_0$ be a commutative $K$-algebra containing a unital $K$-subalgebra $R$ together with elements $P_j = c_j b + a_j \in R_0$ ($1 \le j \le N$), where $c_j \in K^\times$ and $\tilde{a}_j := a_j / c_j \in R$. We work under either of the following two algebraic hypotheses:

  
- **Setting~P (Polynomial rings):** $R = K[x_1, \dots, x_s]$ ($s \ge 1$), $\tilde{a}_i - \tilde{a}_j \notin K$ for all $1 \le i < j \le N$, and $b \in R_0$ is transcendental over $K(\tilde{a}_1, \dots, \tilde{a}_N)$. We equip $\{1, \dots, N\}$ with the ultrametric $\delta(i, j) := \deg_{\mathbf{x}}(\tilde{a}_i - \tilde{a}_j) \ge 1$ ($i \neq j$), $\delta(i, i) := 0$.
  
- **Setting~L (Nonnegative-degree Laurent subalgebras):** $R \subseteq K((t^{-1}))$ is a unital $K$-subalgebra satisfying $R \cap t^{-1} K[[t^{-1}]] = \{0\}$, $\tilde{a}_i - \tilde{a}_j \notin K$ for all $1 \le i < j \le N$, and $b \in R_0$ is transcendental over $K(\tilde{a}_1, \dots, \tilde{a}_N)$. Writing $\deg_\infty(\sum_{a \le d} c_a t^a) := d$ when $c_d \neq 0$ and $\deg_\infty(0) := -\infty$, we set $\delta(i, j) := \deg_\infty(\tilde{a}_i - \tilde{a}_j) \ge 1$ ($i \neq j$), $\delta(i, i) := 0$. Setting~L includes $R = K[t]$ as well as the affine coordinate ring $R = \mathcal{O}_C(C \setminus \{\infty\})$ of any smooth projective irreducible curve $C$ over $K$ with a $K$-rational point $\infty \in C(K)$, embedded via a local uniformizer $t^{-1}$ at~$\infty$.

For an integer $h \ge 1$, write $\mathbf{U} := (U_1, \dots, U_h)$. For $R_j \in K[\mathbf{U}]$, we adopt the convention $\deg_{\mathrm{tot}}(0) := -1$, so that the zero polynomial has degree~$-1$. For each $1 \le j \le N$ and $1 \le l \le h$, define $P_j^{(l)} := 1^{\otimes(l-1)} \otimes P_j \otimes 1^{\otimes(h-l)} \in R_0^{\otimes_K h}$. For each coordinate $1 \le i \le N$, define the *scalar* and *polarized complexities* of $P = (P_1, \dots, P_N)$ in $\Z_{\ge 0} \cup \{\infty\}$ by
\begin{align*}
  \cA_i(P) &:= \sup\Bigl(\{0\} \cup \Bigl\{ \deg Q_i : Q_1, \dots, Q_N \in K[t],\; \sum_{j=1}^N Q_j(P_j) = 0 \Bigr\}\Bigr), \\
  \Pi_i(P) &:= \sup\Bigl(\{0\} \cup \Bigl\{ \deg_{\mathrm{tot}} R_i : h \ge 1,\; R_1, \dots, R_N \in K[\mathbf{U}], \\
  &\hspace{13em} \sum_{j=1}^N R_j\bigl(P_j^{(1)}, \dots, P_j^{(h)}\bigr) = 0 \Bigr\}\Bigr).
\end{align*}
By Theorem~(thm:polarized-tropical)(a), both suprema are finite maxima at most $N - 2$ whenever $\charK(K) = 0$. When $\charK(K) = p > 0$, we denote by $\cA_i^{< p}(P)$ and $\Pi_i^{< p}(P)$ the sub-$p$ counterparts restricting to relations with $\max_j \deg Q_j < p$ and $\max_j \deg_{\mathrm{tot}} R_j < p$, respectively, which always take finite maxima strictly less than~$p$.

The ultrametric inequality $\delta(i, k) \le \max(\delta(i, j), \delta(j, k))$ organizes $\{1, \dots, N\}$ into the *ultrametric degree tree* $\cT = \cT(\tilde{a}_1, \dots, \tilde{a}_N)$: its leaves are the singletons $\{j\}$ with splitting degree $d_{\{j\}} := 0$, and each internal node $C \subseteq \{1, \dots, N\}$ ($|C| \ge 2$) has splitting degree $d_C := \max_{i \neq j \in C} \delta(i, j) \ge 1$ and children $C_1, \dots, C_r$ ($r \ge 2$, $d_{C_u} < d_C$) given by the equivalence classes of $\delta(i, j) < d_C$. Its combinatorial *tropical capacity* $\cB_i^{\mathrm{trop}}(\tilde{a}_1, \dots, \tilde{a}_N)$ is defined in Definition~(def:tropical).

### Main theorems

Our first theorem extends the ultrametric peeling framework of~\cite{Le26} to arbitrary polarized relations, weakens the characteristic assumption from total degree to maximum partial degree, and characterizes equality at the maximal degree $D = N - 2$.

**Theorem (Polarized tropical bounds and maximal-degree rigidity).** 
Under Setting~\textup{P} or Setting~\textup{L} with $N \ge 2$ and $h \ge 1$, let $R_1, \dots, R_N \in K[U_1, \dots, U_h]$ be polynomials not all zero satisfying
\[
  \sum_{j=1}^N R_j\bigl(P_j^{(1)}, \dots, P_j^{(h)}\bigr) = 0 \qquad \text{in } R_0^{\otimes_K h}.
\]
Set $B := \max_{1 \le j \le N,\, 1 \le l \le h} \deg_{U_l} R_j$ and $D := \max_{R_j \neq 0} \deg_{\mathrm{tot}} R_j$. If $\charK(K) = 0$ or $\charK(K) > B$, then:

  
- *Universal tropical admissibility and bound.* Setting $m_j := \deg_{\mathrm{tot}} R_j$, the degree profile $\mathbf{m} = (m_1, \dots, m_N)$ is tropically $\cT$-admissible \textup{(}Definition~\textup{(def:tropical))}, and for every $1 \le i \le N$,
  \[
    \deg_{\mathrm{tot}} R_i \;\le\; \cB_i^{\mathrm{trop}}(\tilde{a}_1, \dots, \tilde{a}_N) \;\le\; \cB^{\mathrm{trop}}(\tilde{a}_1, \dots, \tilde{a}_N) \;\le\; N - 2.
  \]
  
- *Polarized sharp degree-profile dominance.* Letting $I^+ := \{j : R_j \neq 0\}$, we have $D \le |I^+| - 2 \le N - 2$. If $D \ge 1$, then for every integer $1 \le u \le D$ at least $D - u + 3$ indices $j \in \{1, \dots, N\}$ satisfy $\deg_{\mathrm{tot}} R_j \ge u$, and in particular
  \[
    \sum_{j=1}^N \max(0, \deg_{\mathrm{tot}} R_j) \;\ge\; \frac{D(D + 5)}{2}.
  \]
  
- *Polarized maximal-degree rigidity \textup{(*$\Pi = N - 2$ implies $\cA = N - 2$\textup{)}.} If $N \ge 3$ and $D = N - 2$, then:
  

    
- *Caterpillar rigidity and exact weight law.* Every $R_j$ is nonconstant, and $\cT$ is a caterpillar tree with a unique spine $\{1, \dots, N\} = C^{(0)} \supsetneq C^{(1)} \supsetneq \cdots \supsetneq C^{(L)}$ \textup{(}$L \ge 0$\textup{)} of strictly decreasing splitting degrees $d_0 > d_1 > \cdots > d_L \ge 1$. For each $0 \le \nu \le L - 1$, we have $C^{(\nu)} = C^{(\nu+1)} \sqcup B_\nu$, where every child of $C^{(\nu)}$ other than $C^{(\nu+1)}$ is a singleton \textup{(}$|B_\nu| \ge 1$\textup{)}, all $j \in B_\nu$ share a common degree $q_\nu := \deg_{\mathrm{tot}} R_j \in \{1, \dots, N - 3\}$, and $|C^{(\nu+1)}| \ge 3$. At the bottom spine cluster $C^{(L)}$ \textup{(}every child a singleton, $|C^{(L)}| \ge 3$\textup{)}, every $j \in C^{(L)}$ satisfies $\deg_{\mathrm{tot}} R_j = N - 2$. Setting $q_L := N - 2$, every spine transition $0 \le \nu \le L - 1$ obeys
    \begin{equation}
      q_\nu d_\nu \;=\; q_{\nu+1} d_{\nu+1} + \bigl(N - 1 - |C^{(\nu+1)}|\bigr)(d_\nu - d_{\nu+1}).
    \end{equation}
    
- *Full-branching pencil rigidity.* If $L = 0$ \textup{(}i.e., $\delta(i, j) = d_0$ for all $i \neq j$\textup{)}, then $(\tilde{a}_1, \dots, \tilde{a}_N)$ is a $1$-dimensional affine pencil over $K$ in $R$: there exist $a_0 \in R$, $P \in R \setminus K$, pairwise distinct $\alpha_1, \dots, \alpha_N \in K$, and constants $\gamma_1, \dots, \gamma_N \in K$ such that $\tilde{a}_j = a_0 + \alpha_j P + \gamma_j$ for all $1 \le j \le N$.
    
- *Scalar extraction.* In every case \textup{(}$L \ge 0$\textup{)}, there exist univariate polynomials $Q_1, \dots, Q_N \in K[t]$ satisfying $\sum_{j=1}^N Q_j(P_j) = 0$ in $R_0$, $\max_j \deg Q_j = N - 2$, and $\deg Q_j = N - 2$ for every $j \in C^{(L)}$.
  

Our second theorem proves quadratic and characteristic-$0$ cubic rigidity and combines them with Theorem~(thm:polarized-tropical)(c) to establish complete five-way complexity equality through length $\ell = 5$.

**Theorem (Complete complexity equality for length $\le 5$ in characteristic~$0$).** 
Under Setting~\textup{P} or Setting~\textup{L} with $N \ge 2$ over a field $K$:

  
- *Quadratic and sharp cubic diagonal-derivative rigidity.* Fix $1 \le i \le N$.
  

    
- Suppose $h \ge 1$ and $R_1, \dots, R_N \in K[U_1, \dots, U_h]$ satisfy the polarized relation $\sum_{j=1}^N R_j(P_j^{(1)}, \dots, P_j^{(h)}) = 0$ in $R_0^{\otimes_K h}$ with $\deg_{\mathrm{tot}} R_i \ge d \in \{1, 2\}$, and $\charK(K) = 0$ or $\charK(K) > B := \max_{j,l} \deg_{U_l} R_j$. Then there exist $Q_1, \dots, Q_N \in K[t]$ with $\sum_{j=1}^N Q_j(P_j) = 0$, $\deg Q_i = d$, and $\max_j \deg Q_j \le \max_j \deg_{\mathrm{tot}} R_j - (\deg_{\mathrm{tot}} R_i - d)$. In particular, for every prime $p \ge 2$, the bound $\cA_i^{< p}(P) \le 1$ implies $\Pi_i^{< p}(P) = \cA_i^{< p}(P)$.
    
- When $\charK(K) = 0$, the condition $\Pi_i(P) \ge d$ implies $\cA_i(P) \ge d$ for every $d \in \{1, 2, 3\}$. Consequently,
    \[
      \cA_i(P) \le 2 \;\Longrightarrow\; \Pi_i(P) = \cA_i(P).
    \]
  

  
- *Complete equality for $2 \le N \le 6$ ($\ell \le 5$).* When $\charK(K) = 0$ and $2 \le N \le 6$, we have $\cA_i(P) = \Pi_i(P)$ at every coordinate $1 \le i \le N$. In particular, for every integral polynomial progression $\vec{P}(m, n) = (m, m + a_1(n), \dots, m + a_\ell(n))$ with pairwise distinct nonzero polynomials $a_1, \dots, a_\ell \in \Q[n]$ satisfying $a_j(\Z) \subseteq \Z$ and $a_j(0) = 0$, every coordinate $0 \le i \le \ell$ obeys
  \[
    \cW_i(\vec{P}) = \cA_i(\vec{P}) \;\le\; \Pi_i(\vec{P}) = \cT_i(\vec{P}) = \HK_i(\vec{P}) \;\le\; \cB_i^{\mathrm{trop}}(\vec{P}) \;\le\; \ell - 1;
  \]
  moreover, $\cW_i(\vec{P}) \le 2$ if and only if $\HK_i(\vec{P}) \le 2$, and whenever $\ell \le 5$,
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

### Proof architecture

Three engines drive Theorems~(thm:polarized-tropical)--(thm:char-p-breakdown). First, Section~(sec:foundations) proves a box-degree multivariate Hermite--Hasse bound (Lemma~(lem:multi-hh)) for $\charK(K) = 0$ or $\charK(K) > B$, which Section~(sec:polarized-tropical) lifts up the ultrametric tree for Theorem~(thm:polarized-tropical): at $D = N - 2$, equality forces a caterpillar spine with per-factor divisibility and Lagrange proportionality on $C^{(L)}$. At $L = 0$, Lagrange proportionality and subleading-degree induction (plus a Hasse Vandermonde step in Setting~P) force a $1$-dimensional affine pencil and univariate Lagrange identity; at $L \ge 1$, per-factor divisibility (with subleading degree-matching when $|C^{(L)}| = N - 1$) pins every nonzero exponent of the common degree-$(N-2)$ homogeneous part $H(\mathbf{U})$ on $C^{(L)}$ to one integer~$r_*$, giving scalar extraction via tensor-slot functionals. Second, Section~(sec:length-five) proves Theorem~(thm:length-five) via Hasse differentiation and minimal-support projection: degrees $1, 2$ collapse directly, while in characteristic~$0$ the cubic obstruction $u^2 v - u v^2$ integrates to a scalar cubic; pairing with Theorem~(thm:polarized-tropical)(c) at $N = 6$ ($\Pi_i = 4$) settles all $\ell \le 5$. Third, Section~(sec:char-p) proves Theorem~(thm:char-p-breakdown) via mod-$p$ telescoping triples on $2$-bit blocks, a covering-avoidance set via Janson's inequality and $4$-disjoint bowties, and base-$p$ digit isolation blocking scalar degrees $3 \le k \le p - 1$.

## Hasse derivatives and tropical tree certificates

For any field $K$ and integer $s \ge 0$, the $s$-th *Hasse derivative* $D_x^{(s)} \colon K[x] \to K[x]$ is defined by $D_x^{(s)}(\sum_{r \ge 0} c_r x^r) := \sum_{r \ge s} \binom{r}{s} c_r x^{r - s}$. Expanding $(x + y)^r$ gives the Taylor identity $f(x + y) = \sum_{s \ge 0} (D_x^{(s)} f)(x) y^s$ in $K[x, y]$, whence $D_x^{(s)}$ commutes with translations $x \mapsto x + \alpha$, and for $f(x) = (x - \alpha)^d h(x)$ we have $(D_x^{(s)} f)(\alpha) = 0$ for $0 \le s < d$ and $(D_x^{(d)} f)(\alpha) = h(\alpha)$. In $h \ge 1$ variables, for $\mathbf{s} = (s_1, \dots, s_h) \in \Z_{\ge 0}^h$, we set $|\mathbf{s}| := \sum_{l=1}^h s_l$ and $D_{\mathbf{x}}^{(\mathbf{s})} := D_{x_1}^{(s_1)} \cdots D_{x_h}^{(s_h)}$ on $K[x_1, \dots, x_h]$, so that
\[
  f(\alpha + y_1, \dots, \alpha + y_h) = \sum_{\mathbf{s} \in \Z_{\ge 0}^h} \bigl(D_{\mathbf{x}}^{(\mathbf{s})} f\bigr)(\alpha, \dots, \alpha)\, \mathbf{y}^{\mathbf{s}}.
\]

A key feature of inhomogeneous polynomial progressions is that cancellation occurs sequentially across the distinct degree scales $d_C$ of the ultrametric degree tree~$\cT$. In Section~(sec:polarized-tropical), each cluster $C \in \cT$ carries a centered cluster sum in shift variables $\mathbf{y}$ (representing the transcendental generator~$b$), graded by the weighted degree $\deg_\infty + d_C \deg_{\mathbf{y}}$. Tracking only the top $d_C$-weight $W_C$ discards the maximal $\mathbf{y}$-degree $k_C$ surviving at that weight, whereas re-weighting a term of $\mathbf{y}$-degree~$k$ from a child scale $d_u$ to a strictly larger parent scale $D > d_u$ adds $k(D - d_u)$, raising a child's contribution to at least $W_{C_u} + k_{C_u}(D - d_u)$ (motivating~(T1)--(T2) below). Conversely, any term of $D$-weight $W_* = q D + \delta$ and $\mathbf{y}$-degree $p_u$ has $d_u$-weight $W_* - p_u(D - d_u) \le W_{C_u}$, so the floor expression $\lfloor (W_{C_u} - q d_u - \delta)/(D - d_u) \rfloor$ in~(eq:T3) bounds the degree gap $q - p_u$ entering the shifted-sum lower bound of Lemma~(lem:multi-hh). The following combinatorial certificate packages these constraints.

**Definition (Tropical tree certificates and ultrametric capacity).** 
Let $\cT$ be an ultrametric degree tree on $\{1, \dots, N\}$ ($N \ge 1$). Given a leaf degree profile $\mathbf{m} = (m_1, \dots, m_N) \in \Z_{\ge -1}^N$, write $M_C := \max_{j \in C} m_j$ for each node $C \in \cT$. We call $\mathbf{m}$ *tropically $\cT$-admissible* if each node $C \in \cT$ can be marked either *inactive* ($W_C := -\infty$) or *active* with integers $(W_C, k_C)$ satisfying $0 \le k_C \le M_C$ and $k_C d_C \le W_C \le M_C d_C$, obeying the following two laws.

*Root and leaf laws.* The root $C_{\mathrm{root}} = \{1, \dots, N\}$ is inactive ($W_{\mathrm{root}} = -\infty$). Each leaf $\{j\}$ ($d_{\{j\}} = 0$) is active if and only if $m_j \ge 0$, in which case $W_{\{j\}} = 0$ and $k_{\{j\}} = m_j$.

*Node transition law.* Let $C \in \cT$ be an internal node ($|C| \ge 2$) with splitting degree $D := d_C \ge 1$, children $C_1, \dots, C_r$ of splitting degrees $d_u := d_{C_u} < D$, and active child set $U_{\mathrm{nz}} := \{u : W_{C_u} \ge 0\}$. If $U_{\mathrm{nz}} = \emptyset$, then $W_C = -\infty$. If $U_{\mathrm{nz}} \neq \emptyset$, then there exist a nonempty subset $U_* \subseteq U_{\mathrm{nz}}$ and an integer $W_* = q D + \delta \ge 0$ with $q := \lfloor W_* / D \rfloor \in \Z_{\ge 0}$ and $0 \le \delta < D$ such that:

  
-  $W_{C_u} + k_{C_u}(D - d_u) \le W_* - 1$ for every $u \in U_{\mathrm{nz}} \setminus U_*$;
  
-  $W_{C_u} + k_{C_u}(D - d_u) \le W_* \le M_{C_u} D$ and $W_{C_u} \ge q d_u + \delta$ for every $u \in U_*$;
  
-  there exists $k_{\mathrm{top}} \in \{-1, 0, \dots, q\}$ satisfying
  \begin{equation}
    k_{\mathrm{top}} \;\ge\; q + 1 - \sum_{u \in U_*} \left(\left\lfloor \frac{W_{C_u} - q d_u - \delta}{D - d_u} \right\rfloor + 1\right)
  \end{equation}
  such that either $k_{\mathrm{top}} \ge 0$, $C$ is active, $W_C = W_*$, and $k_C = k_{\mathrm{top}}$; or $k_{\mathrm{top}} = -1$ and either $W_C = -\infty$ or $C$ is active with $0 \le W_C \le W_* - 1$.

For each $i \in \{1, \dots, N\}$, define the *tropical capacity*
\[
  \cB_i^{\mathrm{trop}}(\cT) := \max\bigl(\{0\} \cup \{m_i : \mathbf{m} \in \Z_{\ge -1}^N \text{ is tropically } \cT\text{-admissible}\}\bigr)
\]
and $\cB^{\mathrm{trop}}(\cT) := \max_{1 \le i \le N} \cB_i^{\mathrm{trop}}(\cT)$, writing $\cB_i^{\mathrm{trop}}(\tilde{a}_1, \dots, \tilde{a}_N) := \cB_i^{\mathrm{trop}}(\cT(\tilde{a}_1, \dots, \tilde{a}_N))$.

The analytic engine validating~(eq:T3) is the following box-degree multivariate generalization of the univariate Hermite--Hasse shifted-sum bound~\cite[Lemma~2.1]{Le26} (recovered at $h = 1$). Bounding each partial degree $\deg_{T_l} P_u \le q_l$ separately causes the binomial multipliers to factor as $\prod_{l=1}^h \binom{q_l}{a_l}$, requiring only $\charK(K) = 0$ or $\charK(K) > \max_l q_l$ rather than $\charK(K) > \sum_l q_l$.

**Lemma (Box-degree multivariate Hermite--Hasse shifted-sum bound).** 
Let $K$ be a field, let $h \ge 1$ and $q_1, \dots, q_h \in \Z_{\ge 0}$ with $q := \sum_{l=1}^h q_l$, and assume $\charK(K) = 0$ or $\charK(K) > \max_{1 \le l \le h} q_l$. Let $\alpha_1, \dots, \alpha_r \in K$ ($r \ge 1$) be pairwise distinct, and let $P_1, \dots, P_r \in K[T_1, \dots, T_h] \setminus \{0\}$ satisfy $\deg_{T_l} P_u \le q_l$ for all $1 \le l \le h$ and $p_u := \min \{|\mathbf{k}| : [\mathbf{T}^{\mathbf{k}}] P_u(\mathbf{T}) \neq 0\}$ for each $1 \le u \le r$. Then $S(\mathbf{T}) := \sum_{u=1}^r P_u(T_1 + \alpha_u, \dots, T_h + \alpha_u) \in K[T_1, \dots, T_h]$ satisfies
\[
  \deg_{\mathrm{tot}}(S) \;\ge\; q + 1 - \sum_{u=1}^r (q - p_u + 1).
\]

**Proof.** 
Write $\mathbf{q} := (q_1, \dots, q_h)$ and $[\mathbf{0}, \mathbf{q}] := \{\mathbf{k} \in \Z_{\ge 0}^h : k_l \le q_l \text{ for all } l\}$. Put $d_u := q - p_u \in \{0, \dots, q\}$, $m := \sum_{u=1}^r (d_u + 1) \ge 1$, and $L := q - \deg_{\mathrm{tot}}(S) \in \{0, \dots, q + 1\}$. If $L = 0$ or $m - 1 \ge q + 1$, the claimed inequality is immediate. Assume therefore that $1 \le L \le q + 1$ and $m - 1 \le q$, and suppose for contradiction that $L \ge m$ (so $m - 1 \le L - 1$).

Every nonzero coefficient $c_{u, \mathbf{k}} := [\mathbf{T}^{\mathbf{k}}] P_u(\mathbf{T})$ satisfies $\mathbf{k} \in [\mathbf{0}, \mathbf{q}]$ and $|\mathbf{k}| \ge p_u$, so $\mathbf{s} := \mathbf{q} - \mathbf{k}$ lies in $[\mathbf{0}, \mathbf{q}]$ with $|\mathbf{s}| \le d_u$. Since $\charK(K) = 0$ or $\charK(K) > \max_l q_l$, every factor $\binom{q_l}{a}$ ($0 \le a \le q_l$) is invertible in~$K$; define
\[
  \gamma_{u, \mathbf{s}} := \left(\prod_{l=1}^h \binom{q_l}{q_l - s_l}^{-1}\right) c_{u, \mathbf{q} - \mathbf{s}} \qquad (\mathbf{s} \in [\mathbf{0}, \mathbf{q}],\; |\mathbf{s}| \le d_u).
\]
Choose an exponent $\mathbf{k}^*$ with $|\mathbf{k}^*| = p_1$ and $c_{1, \mathbf{k}^*} \neq 0$; then $\mathbf{s}^* := \mathbf{q} - \mathbf{k}^* \in [\mathbf{0}, \mathbf{q}]$ satisfies $|\mathbf{s}^*| = d_1$ and $\gamma_{1, \mathbf{s}^*} \neq 0$.

For any $\mathbf{t} \in [\mathbf{0}, \mathbf{q}]$ with $|\mathbf{t}| \le L - 1$, we have $|\mathbf{q} - \mathbf{t}| \ge q - L + 1 = \deg_{\mathrm{tot}}(S) + 1$, so $[\mathbf{T}^{\mathbf{q} - \mathbf{t}}] S(\mathbf{T}) = 0$. Applying $\binom{q_l}{q_l - s_l}\binom{q_l - s_l}{q_l - t_l} = \binom{q_l}{q_l - t_l}\binom{t_l}{s_l}$ in each coordinate yields
\[
  0 = [\mathbf{T}^{\mathbf{q} - \mathbf{t}}] S(\mathbf{T}) = \left(\prod_{l=1}^h \binom{q_l}{q_l - t_l}\right) \sum_{u=1}^r \sum_{\substack{\mathbf{s} \in [\mathbf{0}, \mathbf{q}] \\ |\mathbf{s}| \le d_u}} \gamma_{u, \mathbf{s}} \bigl(D_{\mathbf{x}}^{(\mathbf{s})}(\mathbf{x}^{\mathbf{t}})\bigr)(\alpha_u, \dots, \alpha_u).
\]
Dividing by $\prod_{l=1}^h \binom{q_l}{q_l - t_l} \in K^\times$, we see that the linear functional
\[
  \Lambda(f) := \sum_{u=1}^r \sum_{\substack{\mathbf{s} \in [\mathbf{0}, \mathbf{q}] \\ |\mathbf{s}| \le d_u}} \gamma_{u, \mathbf{s}} \bigl(D_{\mathbf{x}}^{(\mathbf{s})} f\bigr)(\alpha_u, \dots, \alpha_u)
\]
vanishes on every polynomial $f \in K[\mathbf{x}]$ satisfying $\deg_{x_l} f \le q_l$ for all $1 \le l \le h$ and $\deg_{\mathrm{tot}} f \le L - 1$.

To exhibit a test polynomial inside this box, observe that $q_l - s_l^* \ge 0$ for each~$l$ and
\[
  \sum_{l=1}^h (q_l - s_l^*) = q - d_1 \ge (m - 1) - d_1 = \sum_{u=2}^r (d_u + 1).
\]
We may therefore greedily choose integers $e_{u, l} \ge 0$ ($2 \le u \le r$, $1 \le l \le h$) such that $\sum_{l=1}^h e_{u, l} = d_u + 1$ for every $u \ge 2$ and $\sum_{u=2}^r e_{u, l} \le q_l - s_l^*$ for every $1 \le l \le h$. Setting
\[
  f(\mathbf{x}) := \left(\prod_{l=1}^h (x_l - \alpha_1)^{s_l^*}\right) \prod_{u=2}^r \prod_{l=1}^h (x_l - \alpha_u)^{e_{u, l}},
\]
we have $\deg_{x_l} f = s_l^* + \sum_{u=2}^r e_{u, l} \le q_l$ for all~$l$ and $\deg_{\mathrm{tot}} f = d_1 + \sum_{u=2}^r (d_u + 1) = m - 1 \le L - 1$. Every term with $u \ge 2$ vanishes under $D_{\mathbf{x}}^{(\mathbf{s})}$ at $(\alpha_u, \dots, \alpha_u)$ because $|\mathbf{s}| \le d_u < \sum_l e_{u, l}$, and at $u = 1$ the unique surviving multi-index of order $|\mathbf{s}| \le d_1$ is $\mathbf{s} = \mathbf{s}^*$. Thus
\[
  \Lambda(f) = \gamma_{1, \mathbf{s}^*} \prod_{u=2}^r (\alpha_1 - \alpha_u)^{d_u + 1} \neq 0,
\]
contradicting $\Lambda(f) = 0$. Hence $L \le m - 1$, i.e., $\deg_{\mathrm{tot}}(S) \ge q + 1 - m$.

## Polarized tropical bounds and maximal-degree rigidity

We begin with the purely combinatorial degree bound encoded by Definition~(def:tropical).

**Lemma (Tropical tree induction bound).** 
Let $\cT$ be an ultrametric degree tree on $\{1, \dots, N\}$ ($N \ge 1$), and let $\mathbf{m} \in \Z_{\ge -1}^N$ be tropically $\cT$-admissible with node assignments $(W_C, k_C)$. Then every node $C \in \cT$ satisfies:

  
- if $W_C = -\infty$, then $M_C \le |C| - 2$;
  
- if $W_C \ge 0$, then $k_C \ge M_C - |C| + 1$.

Moreover, at an internal node $C$ with $U_{\mathrm{nz}} \neq \emptyset$, letting $u_0$ be any child with $M_{C_{u_0}} = M_C$ and $p_u := \lceil (W_* - W_{C_u}) / (d_C - d_{C_u}) \rceil$ for $u \in U_*$, the parameter $k_{\mathrm{top}}$ in~(eq:T3) obeys
\begin{equation}
  k_{\mathrm{top}} \;\ge\; q + 1 - \sum_{u \in U_*} (q - p_u + 1) \;\ge\; M_C - |C| + 1.
\end{equation}
In particular, $\cB^{\mathrm{trop}}(\cT) \le N - 2$ whenever $N \ge 2$.

**Proof.** 
We induct on $|C| \ge 1$. For a leaf $C = \{j\}$, either $W_{\{j\}} = -\infty$ and $M_{\{j\}} = m_j = -1 = |C| - 2$, or $W_{\{j\}} = 0$ and $k_{\{j\}} = m_j = M_{\{j\}} - |C| + 1$.

Now let $|C| \ge 2$ with $D := d_C \ge 1$ and children $C_1, \dots, C_r$ ($r \ge 2$, $d_u := d_{C_u} < D$), and pick $u_0$ with $M_{C_{u_0}} = M_C$. If $U_{\mathrm{nz}} = \emptyset$, then $W_C = -\infty$ and the induction hypothesis on $C_{u_0}$ gives $M_C = M_{C_{u_0}} \le |C_{u_0}| - 2 \le |C| - 3$.

Assume $U_{\mathrm{nz}} \neq \emptyset$, and let $U_*$, $W_* = q D + \delta$, and $k_{\mathrm{top}}$ witness~(T1)--(T3). For each $u \in U_*$, dividing $W_* - W_{C_u} = q(D - d_u) - (W_{C_u} - q d_u - \delta)$ by $D - d_u > 0$ gives
\[
  \left\lfloor \frac{W_{C_u} - q d_u - \delta}{D - d_u} \right\rfloor = q - \left\lceil \frac{W_* - W_{C_u}}{D - d_u} \right\rceil = q - p_u,
\]
so~(eq:T3) is precisely the first inequality of~(eq:tropical-chain). By~(T2) and the induction hypothesis on $C_u$, we have $p_u \ge (W_* - W_{C_u})/(D - d_u) \ge k_{C_u} \ge M_{C_u} - |C_u| + 1$, whence $q - p_u + 1 \le |C_u| - (M_{C_u} - q)$. Also, $W_* \le M_{C_u} D$ and $W_* \ge q D$ imply $M_{C_u} - q \ge 0$ for every $u \in U_*$.

If $u_0 \in U_*$, then summing $q - p_u + 1 \le |C_u| - (M_{C_u} - q)$ over $u \in U_*$ yields
\[
  \sum_{u \in U_*} (q - p_u + 1) \;\le\; \bigl(|C_{u_0}| - (M_C - q)\bigr) + \sum_{u \in U_* \setminus \{u_0\}} |C_u| \;\le\; |C| - (M_C - q).
\]
If $u_0 \notin U_*$, we claim that $|C_{u_0}| \ge M_C - q + 1$: indeed, if $u_0 \notin U_{\mathrm{nz}}$ then the induction hypothesis gives $|C_{u_0}| \ge M_C + 2 \ge M_C - q + 2$, whereas if $u_0 \in U_{\mathrm{nz}} \setminus U_*$ then~(T1), $W_{C_{u_0}} \ge k_{C_{u_0}} d_{u_0}$, and $k_{C_{u_0}} \ge M_C - |C_{u_0}| + 1$ give
\[
  q D + (D - 1) \;\ge\; W_* \;\ge\; W_{C_{u_0}} + k_{C_{u_0}}(D - d_{u_0}) + 1 \;\ge\; (M_C - |C_{u_0}| + 1) D + 1,
\]
forcing $(q + 1) D \ge (M_C - |C_{u_0}| + 1) D + 2$ and hence $q \ge M_C - |C_{u_0}| + 1$. Thus for $u_0 \notin U_*$ we obtain the strict bound
\[
  \sum_{u \in U_*} (q - p_u + 1) \;\le\; \sum_{u \in U_*} |C_u| \;\le\; |C| - |C_{u_0}| \;\le\; |C| - (M_C - q) - 1.
\]
In both cases $\sum_{u \in U_*} (q - p_u + 1) \le |C| - (M_C - q)$, proving the second inequality in~(eq:tropical-chain). Finally, if $k_{\mathrm{top}} \ge 0$ then $W_C = W_* \ge 0$ and $k_C = k_{\mathrm{top}} \ge M_C - |C| + 1$; if $k_{\mathrm{top}} = -1$ then~(eq:tropical-chain) gives $M_C \le |C| - 2$, which implies both~(a) and~(b) (as $k_C \ge 0 > M_C - |C| + 1$ whenever $C$ is active). Applying~(a) at the root ($W_{\mathrm{root}} = -\infty$) gives $M_{\mathrm{root}} \le N - 2$, so $\cB^{\mathrm{trop}}(\cT) \le N - 2$ whenever $N \ge 2$.

### Proof of Theorem~(thm:polarized-tropical
(a)--(b) and Laurent reduction)

Setting $\widetilde{R}_j(U_1, \dots, U_h) := R_j(c_j U_1, \dots, c_j U_h)$ preserves every partial degree $\deg_{U_l}$ and total degree $\deg_{\mathrm{tot}}$. Put $A_0 := K[\tilde{a}_1, \dots, \tilde{a}_N] \subseteq R \subseteq R_0$. Because $b$ is transcendental over $K(\tilde{a}_1, \dots, \tilde{a}_N)$, the powers $1, b, b^2, \dots$ are $A_0$-linearly independent in $R_0$, so the $K$-algebra map $A_0[y] \to R_0$ ($y \mapsto b$) is injective. Tensoring $h$ times over $K$ embeds $A_0^{\otimes_K h}[y_1, \dots, y_h] \hookrightarrow R_0^{\otimes_K h}$, reducing the given identity to
\begin{equation}
  \sum_{j=1}^N \widetilde{R}_j\bigl(y_1 + \tilde{a}_j^{(1)},\; \dots,\; y_h + \tilde{a}_j^{(h)}\bigr) = 0 \qquad \text{in } R^{\otimes_K h}[\mathbf{y}].
\end{equation}

To treat Settings~P and~L uniformly, in Setting~P we adjoin independent indeterminates $u_1, \dots, u_s$, pass to the field $\widetilde{K} := K(u_1, \dots, u_s)$, set $R' := \widetilde{K}[t]$, and apply $\mathbf{x} \mapsto \mathbf{u} t$ to each tensor factor, setting $\hat{a}_j(t) := \tilde{a}_j(\mathbf{u} t)$; in Setting~L we simply put $\widetilde{K} := K$, $R' := R$, and $\hat{a}_j := \tilde{a}_j$. In both settings we have $\cT(\hat{a}_1, \dots, \hat{a}_N) = \cT(\tilde{a}_1, \dots, \tilde{a}_N)$, $R' \subseteq \widetilde{K}((t^{-1}))$, and $R' \cap t^{-1} \widetilde{K}[[t^{-1}]] = \{0\}$.

In Setting~L, elements of $R' \subseteq \widetilde{K}((t^{-1}))$ can exhibit both Weierstrass gaps and negative-$t$-power Laurent tails, so naive expansion in Laurent monomials $t^a$ introduces negative coordinates $a_l < 0$ that would break the per-factor weight split $w_l = a_l + D_C k_l$ and the bound $0 \le k_l \le q_l$ in the proof of Theorem~(thm:polarized-tropical)(a). Because $R' \cap t^{-1} \widetilde{K}[[t^{-1}]] = \{0\}$, the degree monoid $\Gamma := \{\deg_\infty(r) : r \in R' \setminus \{0\}\}$ is an additive submonoid of $\Z_{\ge 0}$; fixing a monic element $e_d \in R'$ with $\deg_\infty(e_d) = d$ and $[t^d] e_d = 1$ for each $d \in \Gamma$ absorbs the negative-$t$-power tails and keeps every tensor coordinate $a_l$ nonnegative. By induction on $\deg_\infty$, the family $\{e_d\}_{d \in \Gamma}$ is a $\widetilde{K}$-basis of $R'$, so $\{e_{\mathbf{d}} := e_{d_1} \otimes \cdots \otimes e_{d_h}\}_{\mathbf{d} \in \Gamma^h}$ is a $\widetilde{K}$-basis of $(R')^{\otimes_{\widetilde{K}} h}$ satisfying
\[
  e_{\mathbf{d}} e_{\mathbf{d}'} = e_{\mathbf{d} + \mathbf{d}'} + \bigl(\text{span of } e_{\mathbf{d}''} \text{ with } |\mathbf{d}''| < |\mathbf{d}| + |\mathbf{d}'|\bigr).
\]
Throughout this section, let $\mathbf{e}_1, \dots, \mathbf{e}_h \in \Z_{\ge 0}^h$ denote the standard basis vectors of $\Z^h$ (distinct from the monic basis elements $e_d \in R'$). For $g \in (R')^{\otimes_{\widetilde{K}} h}$, write $[e_{\mathbf{a}}] g$ for its $e_{\mathbf{a}}$-coordinate (putting $[e_{\mathbf{a}}] g := 0$ when $\mathbf{a} \notin \Gamma^h$) and $\deg_\infty(g) := \max\{|\mathbf{a}| : [e_{\mathbf{a}}] g \neq 0\}$ (with $\deg_\infty(0) := -\infty$). For $F(\mathbf{y}) = \sum_{\mathbf{k}} h_{\mathbf{k}} \mathbf{y}^{\mathbf{k}} \in (R')^{\otimes_{\widetilde{K}} h}[\mathbf{y}]$ and $\lambda \in \Z_{\ge 0}$, define the weighted degree $\wt_\lambda(F) := \max\{\deg_\infty(h_{\mathbf{k}}) + \lambda |\mathbf{k}| : h_{\mathbf{k}} \neq 0\}$ (with $\wt_\lambda(0) := -\infty$); giving each variable $y_l$ weight $\lambda = D_C$ matches it with the leading shift $\alpha_u e_{D_C}^{(l)}$ at parent scale~$D_C$.

**Proof (Proof of Theorem~(thm:polarized-tropical)\textup{(a)--(b)}).** 
For each node $C \in \cT$, fix a representative $j_C \in C$, set $b_j^{(C)} := \hat{a}_j - \hat{a}_{j_C} \in R'$ (so $\deg_\infty b_j^{(C)} \le d_C$ and $b_{j_C}^{(C)} = 0$), and define the centered cluster sum
\[
  \widetilde{S}_C(\mathbf{y}) := \sum_{j \in C} \widetilde{R}_j\bigl(y_1 + (b_j^{(C)})^{(1)},\; \dots,\; y_h + (b_j^{(C)})^{(h)}\bigr) \in (R')^{\otimes_{\widetilde{K}} h}[\mathbf{y}].
\]
Mark $C$ inactive ($W_C := -\infty$) if $\widetilde{S}_C = 0$, and active with $W_C := \wt_{d_C}(\widetilde{S}_C) \in \Z_{\ge 0}$ and
\[
  k_C := \max\bigl\{|\mathbf{k}| : \deg_\infty([\mathbf{y}^{\mathbf{k}}] \widetilde{S}_C) + d_C |\mathbf{k}| = W_C\bigr\}
\]
if $\widetilde{S}_C \neq 0$. By~(eq:reduced-rel), $W_{\mathrm{root}} = -\infty$. Each leaf satisfies $\widetilde{S}_{\{j\}} = \widetilde{R}_j(\mathbf{y})$, and every active node obeys $0 \le k_C \le M_C$ and $k_C d_C \le W_C \le M_C d_C$.

We verify the transition law at an internal node $C$ ($|C| \ge 2$, $D_C := d_C \in \Gamma \cap \Z_{\ge 1}$, children $C_1, \dots, C_r$, $d_u := d_{C_u} < D_C$). For each $u$ and $j \in C_u$, decompose $b_j^{(C)} = b_j^{(C_u)} + \alpha_u e_{D_C} + \rho_u$, where $\alpha_1, \dots, \alpha_r \in \widetilde{K}$ are pairwise distinct and $\rho_u \in R'$ satisfies $\deg_\infty \rho_u < D_C$. If $U_{\mathrm{nz}} = \emptyset$, then $\widetilde{S}_C = 0$ and $W_C = -\infty$. Otherwise, define $W_u := \wt_{D_C}(\widetilde{S}_{C_u}) \ge 0$, $W_* := \max_{u \in U_{\mathrm{nz}}} W_u = q D_C + \delta$ ($q := \lfloor W_* / D_C \rfloor$, $0 \le \delta < D_C$), and $U_* := \{u \in U_{\mathrm{nz}} : W_u = W_*\}$. Since $W_{C_u} + k_{C_u}(D_C - d_u) \le W_u \le M_{C_u} D_C$, condition~(T1) and the first half of~(T2) hold immediately.

For each weight vector $\mathbf{w} = (w_1, \dots, w_h) \in \Z_{\ge 0}^h$ with $|\mathbf{w}| = W_*$, write $w_l = q_l D_C + \delta_l$ with $q_l := \lfloor w_l / D_C \rfloor$ and $0 \le \delta_l < D_C$, and set $\mathbf{q}_{\mathbf{w}} := (q_1, \dots, q_h)$ and $q_{\mathbf{w}} := \sum_{l=1}^h q_l$. Since $q_{\mathbf{w}} D_C \le |\mathbf{w}| = W_* = q D_C + \delta$, we have $q_{\mathbf{w}} \le q$. For any $u \in U_*$, every nonzero top-$D_C$-weight term $[e_{\mathbf{a}} \mathbf{y}^{\mathbf{k}}] \widetilde{S}_{C_u} \neq 0$ has $a_l \in \Gamma \subseteq \Z_{\ge 0}$ and per-factor weight $w_l := a_l + D_C k_l$; because $\deg_{U_l} \widetilde{R}_j \le B$ and $\deg_\infty b_j^{(C_u)} < D_C$, each coordinate obeys $w_l \le B D_C$ and therefore $0 \le k_l \le q_l \le B$. For each $\mathbf{w} \in \Z_{\ge 0}^h$ with $|\mathbf{w}| = W_*$, define
\[
  R_{u, \mathbf{w}}(\mathbf{T}) := \sum_{\mathbf{0} \le \mathbf{k} \le \mathbf{q}_{\mathbf{w}}} \bigl([e_{\mathbf{w} - D_C \mathbf{k}} \mathbf{y}^{\mathbf{k}}] \widetilde{S}_{C_u}\bigr)\, \mathbf{T}^{\mathbf{k}}, \qquad U_*(\mathbf{w}) := \{u \in U_* : R_{u, \mathbf{w}} \neq 0\},
\]
and $R_{\mathrm{top}, \mathbf{w}}(\mathbf{T}) := \sum_{u \in U_*(\mathbf{w})} R_{u, \mathbf{w}}(T_1 + \alpha_u, \dots, T_h + \alpha_u)$. Expanding $y_l \mapsto y_l + \alpha_u e_{D_C}^{(l)} + \rho_u^{(l)}$ in $\widetilde{S}_{C_u}$ and summing over $u$ yields
\[
  \widetilde{S}_C(\mathbf{y}) = \sum_{|\mathbf{w}| = W_*} \sum_{\mathbf{0} \le \mathbf{b} \le \mathbf{q}_{\mathbf{w}}} \bigl([\mathbf{T}^{\mathbf{b}}] R_{\mathrm{top}, \mathbf{w}}\bigr)\, e_{\mathbf{w} - D_C \mathbf{b}}\, \mathbf{y}^{\mathbf{b}} + E_C(\mathbf{y}), \qquad \wt_{D_C}(E_C) \le W_* - 1.
\]
For every $u \in U_*(\mathbf{w})$, the lowest total degree $p_u^{\mathrm{act}} := \min\{|\mathbf{k}| : [\mathbf{T}^{\mathbf{k}}] R_{u, \mathbf{w}} \neq 0\} \le q_{\mathbf{w}} \le q$ satisfies $W_* - p_u^{\mathrm{act}}(D_C - d_u) \le W_{C_u}$ (evaluating the $d_u$-weight of that term in $\widetilde{S}_{C_u}$), whence $W_{C_u} \ge q d_u + \delta$ (completing~(T2), since each $u \in U_*$ lies in some $U_*(\mathbf{w})$) and $q - p_u^{\mathrm{act}} \le \lfloor (W_{C_u} - q d_u - \delta)/(D_C - d_u) \rfloor$.

Whenever $U_*(\mathbf{w}) \neq \emptyset$, since $\charK(\widetilde{K}) = 0$ or $\charK(\widetilde{K}) > B \ge \max_l q_l$, Lemma~(lem:multi-hh) and the nonnegative slack $(q - q_{\mathbf{w}})(|U_*(\mathbf{w})| - 1) \ge 0$ give
\begin{align}
  \deg_{\mathrm{tot}}(R_{\mathrm{top}, \mathbf{w}}) &\;\ge\; q_{\mathbf{w}} + 1 - \sum_{u \in U_*(\mathbf{w})} (q_{\mathbf{w}} - p_u^{\mathrm{act}} + 1) \nonumber \\
  &\;\ge\; q + 1 - \sum_{u \in U_*} \left(\left\lfloor \frac{W_{C_u} - q d_u - \delta}{D_C - d_u} \right\rfloor + 1\right). 
\end{align}
Setting $k_{\mathrm{top}} := \max_{\mathbf{w} : U_*(\mathbf{w}) \neq \emptyset} \deg_{\mathrm{tot}}(R_{\mathrm{top}, \mathbf{w}}) \in \{-1, 0, \dots, q\}$ validates~(T3), so $\mathbf{m}$ is tropically $\cT$-admissible. Lemma~(lem:tropical-induction) now yields $\deg_{\mathrm{tot}} R_i \le \cB_i^{\mathrm{trop}}(\cT) \le \cB^{\mathrm{trop}}(\cT) \le N - 2$, proving part~(a).

For part~(b), restricting to the support $I^+ = \{j : R_j \neq 0\}$ gives $D \le |I^+| - 2 \le N - 2$ by part~(a). Assume $D \ge 1$ and fix an integer $1 \le u \le D$. Pick $j_* \in I^+$ and a nonzero monomial $c \mathbf{U}^{\mathbf{r}}$ of $\widetilde{R}_{j_*}$ with $|\mathbf{r}| = D$, and choose $\mathbf{0} \le \mathbf{e} \le \mathbf{r}$ with $|\mathbf{e}| = u - 1$. Because $\charK(K) = 0$ or $\charK(K) > B \ge r_l$, we have $\prod_{l=1}^h \binom{r_l}{e_l} \in K^\times$.

Applying $D_{\mathbf{y}}^{(\mathbf{e})}$ to~(eq:reduced-rel) produces a relation with polynomials $D_{\mathbf{U}}^{(\mathbf{e})} \widetilde{R}_j$ of total degree at most $\deg_{\mathrm{tot}} R_j - (u - 1)$, achieving equality $D - u + 1$ at $j_*$. Setting $J_u := \{j : \deg_{\mathrm{tot}} R_j \ge u\}$, every $j \notin J_u$ has $D_{\mathbf{U}}^{(\mathbf{e})} \widetilde{R}_j \in K$; absorbing those constants into $D_{\mathbf{U}}^{(\mathbf{e})} \widetilde{R}_{j_*}$ and applying part~(a) on $J_u$ gives $D - u + 1 \le |J_u| - 2$, so $|J_u| \ge D - u + 3$. Summing over $u = 1, \dots, D$ yields $\sum_{j=1}^N \max(0, \deg_{\mathrm{tot}} R_j) \ge \sum_{u=1}^D (D - u + 3) = D(D + 5)/2$.

### Maximal-degree rigidity and scalar extraction

We now assume $N \ge 3$ and $D = M := N - 2 \ge 1$ in Theorem~(thm:polarized-tropical), continuing with the Laurent embedding $(R')^{\otimes_{\widetilde{K}} h}[\mathbf{y}] \hookrightarrow (\widetilde{K}((t^{-1})))^{\otimes_{\widetilde{K}} h}[\mathbf{y}]$ and writing $H_j(\mathbf{U}) \in K[\mathbf{U}]$ for the homogeneous degree-$M$ part of $\widetilde{R}_j(\mathbf{U})$. For any element $g \in R$ (or $R'$), we abbreviate $\mathbf{y} + g := (y_1 + g^{(1)}, \dots, y_h + g^{(h)})$ when evaluating polynomials in $K[\mathbf{U}]$. Figure~(fig:caterpillar) displays the forced caterpillar tree geometry proved in Proposition~(prop:caterpillar).

**Proposition (Caterpillar rigidity and Lagrange proportionality).** 
Under the hypotheses of Theorem~\textup{(thm:polarized-tropical)} with $N \ge 3$ and $D = M := N - 2$, assertion~\textup{(c)(i)} holds. Furthermore, shifting at the bottom spine cluster $C^{(L)}$ \textup{(}$s_L := |C^{(L)}| \ge 3$\textup{)} so that $\hat{a}_{j_0} = 0$ for some $j_0 \in C^{(L)}$ and setting $\alpha_j := [t^{d_L}] \hat{a}_j \in \widetilde{K}$ \textup{(}pairwise distinct\textup{)} and $w_j^{(L)} := \prod_{k \in C^{(L)} \setminus \{j\}} (\alpha_j - \alpha_k)^{-1} \in \widetilde{K}^\times$, there exists a nonzero homogeneous degree-$M$ polynomial $H(\mathbf{U}) = \sum_{|\mathbf{r}| = M} \lambda_{\mathbf{r}} \mathbf{U}^{\mathbf{r}} \in \widetilde{K}[\mathbf{U}]$ such that
\begin{equation}
  H_j(\mathbf{U}) = w_j^{(L)} H(\mathbf{U}) \qquad \text{for all } j \in C^{(L)}.
\end{equation}
In particular, fixing any $j_* \in C^{(L)}$, the ratios $\eta_j := w_j^{(L)} / w_{j_*}^{(L)}$ lie in $K^\times$ for all $j \in C^{(L)}$.

\begin{figure}[t]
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
  \node[leaf, anchor=west] (B0) at (BL.west |- C0) {singletons $B_0$\\$\deg_{\mathrm{tot}} R_j = q_0$};
  \node[leaf, anchor=west] (B1) at (BL.west |- C1) {singletons $B_1$\\$\deg_{\mathrm{tot}} R_j = q_1$};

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
\caption{Caterpillar ultrametric degree tree $\cT$ forced at maximal degree $D = N - 2$ (Theorem~(thm:polarized-tropical)(c)(i)). Every off-spine child is a singleton of uniform degree $q_\nu$, and the degree-$(N-2)$ parts on $C^{(L)}$ are Lagrange multiples of a single homogeneous polynomial $H(\mathbf{U})$.}

\end{figure}

**Proof.** 
By Theorem~(thm:polarized-tropical)(b) at $u = 1$, at least $M - 1 + 3 = N$ indices satisfy $\deg_{\mathrm{tot}} R_j \ge 1$, so every $\widetilde{R}_j$ is nonconstant. We induct down the spine from the root $C^{(0)} = \{1, \dots, N\}$, where $|C^{(0)}| = N \ge 3$, $M_{C^{(0)}} = M$, and $k_{\mathrm{top}} = -1 = M - |C^{(0)}| + 1$.

Suppose a spine node $C = C^{(\nu)}$ satisfies $|C| \ge 3$, $M_C = M$, and $k_{\mathrm{top}} = M - |C| + 1$. Then every inequality in~(eq:star-bound) and~(eq:tropical-chain) must be an equality for every weight vector $\mathbf{w}$ with $U_*(\mathbf{w}) \neq \emptyset$. Reading off the equality conditions from the proof of Lemma~(lem:tropical-induction) and~(eq:star-bound) gives $U_*(\mathbf{w}) = U_* = \{1, \dots, r\}$ ($r \ge 2$), $u_0 \in U_*$ (where $M_{C_{u_0}} = M$), and for every off-spine child $u \neq u_0$ (at least one exists since $r \ge 2$), $M_{C_u} = q$ and $p_u = k_{C_u} = M_{C_u} - |C_u| + 1$.

Combining $M_{C_u} = q$ with~(T2) yields $q D_C + \delta = W_* \le M_{C_u} D_C = q D_C$, forcing $\delta = 0$ and $W_* = q D_C$. Next, since $|U_*(\mathbf{w})| = r \ge 2$, equality in~(eq:star-bound) forces $q_{\mathbf{w}} = q$ (else $(q - q_{\mathbf{w}})(|U_*(\mathbf{w})| - 1) > 0$), so $\sum_{l=1}^h \delta_l = W_* - q_{\mathbf{w}} D_C = 0$. Hence $\delta_l = 0$ for every $1 \le l \le h$, establishing the *per-factor divisibility law* $D_C \mid w_l$ for every $1 \le l \le h$ and every weight vector $\mathbf{w}$ with $U_*(\mathbf{w}) \neq \emptyset$, i.e., every top-$D_C$-weight term of each child $\widetilde{S}_{C_u}$ ($1 \le u \le r$) (and hence also of $\widetilde{S}_C$).

Returning to any off-spine child $u \neq u_0$, since $W_{C_u} \le M_{C_u} d_u = q d_u$ and~(T2) gives $W_{C_u} \ge q d_u$, we obtain $W_{C_u} = q d_u$; substituting this into $W_{C_u} + k_{C_u}(D_C - d_u) = W_* = q D_C$ yields $k_{C_u} = q = M_{C_u}$ and hence $|C_u| = 1$. Because every $R_j$ is nonconstant, $q = M_{C_u} \ge 1$. For the distinguished child $u_0$, equality gives $p_{u_0} = k_{C_{u_0}} = M - |C_{u_0}| + 1$ and $W_{C_{u_0}} + k_{C_{u_0}}(D_C - d_{u_0}) = q D_C$.

If $|C_{u_0}| = 1$, then $W_{C_{u_0}} = 0$, $d_{u_0} = 0$, and $k_{C_{u_0}} = M$, so $q = M$ and every child of $C$ is a singleton of degree~$M$; since $|C| \ge 3$ by the induction hypothesis, $C^{(L)} := C$ terminates the spine.

Assume now that $|C_{u_0}| \ge 2$. Then $q \le M - 1$, since $q = M$ would force $W_{C_{u_0}} = M d_{u_0}$ and $k_{C_{u_0}} = M$, giving $|C_{u_0}| = 1$. We claim that $|C_{u_0}| \neq 2$. Suppose for contradiction that $C_{u_0} = \{j_1, j_2\}$; then $k_{C_{u_0}} = M - 1 \le q \le M - 1$ forces $q = M - 1$ and $W_{C_{u_0}} = (M - 1) d_{u_0}$. Because $\wt_{d_{u_0}}(\widetilde{S}_{C_{u_0}}) < M d_{u_0}$, the homogeneous degree-$M$ parts satisfy $H_{j_2} = -H_{j_1} \neq 0$.

Pick a nonzero monomial $c \mathbf{U}^{\mathbf{r}}$ of $H_{j_2}$ with $r_{l_*} \ge 1$; since $1 \le r_{l_*} \le B$ and $\charK(K) = 0$ or $\charK(K) > B$, we have $r_{l_*} \in K^\times$. In the coefficient of $\mathbf{y}^{\mathbf{r} - \mathbf{e}_{l_*}}$ in $\widetilde{S}_{C_{u_0}}$, the $e_{d_{u_0} \mathbf{e}_{l_*}}$-coordinate equals $r_{l_*} c \bigl([t^{d_{u_0}}](\hat{a}_{j_2} - \hat{a}_{j_1})\bigr) \neq 0$, forcing $\wt_{d_{u_0}}(\widetilde{S}_{C_{u_0}}) \ge M d_{u_0} > W_{C_{u_0}}$, a contradiction.

Therefore $|C_{u_0}| \ge 3$. Since $C_{u_0} \subsetneq C^{(0)}$ is active with $|C_{u_0}| \le N - 1$, Lemma~(lem:tropical-induction) (specifically~(eq:tropical-chain)) at $C_{u_0}$ gives $k_{\mathrm{top}}(C_{u_0}) \ge M - |C_{u_0}| + 1 = N - 1 - |C_{u_0}| \ge 0$, which by~(T3) rules out $k_{\mathrm{top}} = -1$ and forces both $k_{\mathrm{top}}(C_{u_0}) = k_{C_{u_0}} = M - |C_{u_0}| + 1$ and $W_{C_{u_0}} = W_*(C_{u_0})$.

Setting $C^{(\nu+1)} := C_{u_0}$ and $q_\nu := q \in \{1, \dots, M - 1\}$ thus advances the induction down the spine to a bottom cluster $C^{(L)}$; running the same step at $C^{(\nu+1)}$ establishes $W_{C^{(\nu+1)}} = W_*(C^{(\nu+1)}) = q_{\nu+1} d_{\nu+1}$ (including $q_L := M$ at $C^{(L)}$), turning $W_{C_{u_0}} + k_{C_{u_0}}(D_C - d_{u_0}) = q D_C$ into the weight law~(eq:weight-law) and proving Theorem~(thm:polarized-tropical)(c)(i).

To prove~(eq:lagrange-prop), write $[t_1^{a_1} \cdots t_h^{a_h}] := \pi_{a_1} \otimes \cdots \otimes \pi_{a_h}$ on $(\widetilde{K}((t^{-1})))^{\otimes_{\widetilde{K}} h}$, where $\pi_a(\sum c_n t^n) := c_a$. At $C^{(L)}$, we have $W_* = M d_L$ and $k_{\mathrm{top}} = M - s_L + 1$ (so either $L = 0$ and $\widetilde{S}_{C^{(0)}} = 0$ identically, or $L \ge 1$ and $W_{C^{(L)}} = M d_L$, $k_{C^{(L)}} = M - s_L + 1$).

In both cases, $[\mathbf{y}^{\mathbf{r} - \mathbf{u}} t_1^{u_1 d_L} \cdots t_h^{u_h d_L}] \widetilde{S}_{C^{(L)}} = 0$ for every $|\mathbf{r}| = M$ and $\mathbf{0} \le \mathbf{u} \le \mathbf{r}$ with $0 \le |\mathbf{u}| \le s_L - 2$, because its $d_L$-weight is $M d_L$ while its $\mathbf{y}$-degree is $M - |\mathbf{u}| \ge M - s_L + 2 > k_{\mathrm{top}}$. For any $0 \le k \le s_L - 2$, pick $\mathbf{0} \le \mathbf{u} \le \mathbf{r}$ with $|\mathbf{u}| = k$. Dividing by $\prod_{l=1}^h \binom{r_l}{u_l} \in K^\times$ gives
\[
  \sum_{j \in C^{(L)}} \bigl([\mathbf{U}^{\mathbf{r}}] H_j\bigr)\, \alpha_j^k = 0 \qquad (0 \le k \le s_L - 2).
\]
By Lagrange interpolation at the $s_L$ distinct nodes $\{\alpha_j\}_{j \in C^{(L)}}$, the vector $([\mathbf{U}^{\mathbf{r}}] H_j)_{j \in C^{(L)}}$ is a $\widetilde{K}$-scalar multiple $\lambda_{\mathbf{r}} (w_j^{(L)})_{j \in C^{(L)}}$, yielding~(eq:lagrange-prop). Finally, comparing any nonzero coefficient of $H_j, H_{j_*} \in K[\mathbf{U}] \setminus \{0\}$ gives $\eta_j = w_j^{(L)} / w_{j_*}^{(L)} \in K^\times$.

**Proof (Proof of Theorem~(thm:polarized-tropical)\textup{(c)(ii)}).** 
Assume $L = 0$. Shift so that $\tilde{a}_1 = 0$, and put $D_0 := d_0 \ge 1$. Fix an exponent $\mathbf{r}$ with $|\mathbf{r}| = M = N - 2$ and $\lambda_{\mathbf{r}} \neq 0$, and fix a coordinate $l_*$ with $r_{l_*} \ge 1$.

First consider Setting~L ($\widetilde{K} = K$). We show by downward induction on $d = D_0 - 1, \dots, 1$ that there exist a monic polynomial $P \in K[t]$ of degree $D_0$ and a polynomial $A_0 \in K[t]$ supported on degrees $> d$ such that $b_j := \tilde{a}_j - A_0(t) - \alpha_j P(t)$ satisfies $\deg_\infty b_j \le d$ for all $1 \le j \le N$. The base case holds with $P(t) = t^{D_0}$ and $A_0 = 0$. Given $d \ge 1$, set $\beta_j := [t^d] b_j \in K$. For any $0 \le k \le N - 3$, choose integers $0 \le s_l \le r_l$ ($l \neq l_*$) and $0 \le s_{l_*} \le r_{l_*} - 1$ summing to $k$. Extracting the coefficient of
\[
  t_{l_*}^d \cdot y_{l_*}^{r_{l_*} - 1 - s_{l_*}} t_{l_*}^{s_{l_*} D_0} \prod_{l \neq l_*} y_l^{r_l - s_l} t_l^{s_l D_0}
\]
from~(eq:reduced-rel) yields $0$. Because its $D_0$-weight is $(M - 1) D_0 + d > (M - 1) D_0$, no polynomial of degree $\le M - 1$ contributes, and inside $H_j(\mathbf{y} + \tilde{a}_j)$ the terms involving $P$ and $A_0$ contribute a linear combination of $\sum_{j=1}^N w_j^{(0)} \alpha_j^m$ for $0 \le m \le k + 1 \le N - 2$, all of which vanish by Lagrange interpolation. Dividing the remaining term by $\lambda_{\mathbf{r}} r_{l_*} \binom{r_{l_*} - 1}{s_{l_*}} \prod_{l \neq l_*} \binom{r_l}{s_l} \in K^\times$ gives
\[
  \sum_{j=1}^N w_j^{(0)} \beta_j \alpha_j^k = 0 \qquad (0 \le k \le N - 3).
\]
Under the nondegenerate bilinear pairing $\langle x, y \rangle_w := \sum_{j=1}^N w_j^{(0)} x_j y_j$ on $K^N$, the Vandermonde vectors $v_m := (\alpha_1^m, \dots, \alpha_N^m)$ satisfy $\{v_0, \dots, v_{N-3}\}^{\perp_w} = \Span_K(v_0, v_1)$ (by dimension count, since $\langle v_a, v_b \rangle_w = 0$ for $a + b \le N - 2$). Hence $\beta_j = \kappa_d \alpha_j + \mu_d$ for some $\kappa_d, \mu_d \in K$, advancing the induction by adding $\kappa_d t^d$ to $P$ and $\mu_d t^d$ to $A_0$. Reaching $d = 0$, the condition $\tilde{a}_1 = 0$ ($\alpha_1 = 0$) forces $A_0 = 0$; then $\tilde{a}_j - (\alpha_j / \alpha_2) \tilde{a}_2 \in R$ has $\deg_\infty \le 0$, so $R \cap t^{-1} K[[t^{-1}]] = \{0\}$ forces $\tilde{a}_j = (\alpha_j / \alpha_2) \tilde{a}_2 + \gamma_j$ with $\gamma_j \in K$.

Now consider Setting~P ($R = K[x_1, \dots, x_s]$). Write $H_{j, D_0}(\mathbf{x})$ for the homogeneous degree-$D_0$ part of $\tilde{a}_j(\mathbf{x})$ and set $\mu_j := H_{j, D_0} / H_{2, D_0} \in K(\mathbf{x})$, so $\mu_1 = 0$, $\mu_2 = 1$, and $\mu_1, \dots, \mu_N$ are pairwise distinct. Set $c_{j, \mathbf{r}} := [\mathbf{U}^{\mathbf{r}}] H_j \in K^\times$. For any $\mathbf{0} \le \mathbf{u} \le \mathbf{r}$ with $1 \le |\mathbf{u}| \le M$, equating to~$0$ the multidegree-$(u_1 D_0, \dots, u_h D_0)$ part of the $\mathbf{y}^{\mathbf{r} - \mathbf{u}}$-coefficient of~(eq:reduced-rel) in $K[\mathbf{x}_1, \dots, \mathbf{x}_h, \mathbf{y}]$ and dividing by $\prod_{l=1}^h \binom{r_l}{u_l} \in K^\times$ gives
\[
  \sum_{j=3}^N c_{j, \mathbf{r}} \prod_{l=1}^h \mu_j(\mathbf{x}_l)^{u_l} = -c_{2, \mathbf{r}}.
\]
In characteristic $p > B$, ordinary partial derivatives $\partial_{x_a}$ can vanish on nonconstant rational functions $\mu_j$ (for example, $p$-th powers); working instead with the Hasse ring homomorphism $E_a \colon K(\mathbf{x}) \to K(\mathbf{x})[[T]]$, $F \mapsto \sum_{m \ge 0} D_{x_a}^{(m)}(F) T^m$ ($1 \le a \le s$), at the minimal order $m_* \ge 1$ detects inseparable dependence while keeping the chain rule linear. Explicitly, if not all $\mu_3, \dots, \mu_N$ lie in~$K$, choose the minimal integer $m_* \ge 1$ such that $D_{x_a}^{(m_*)}(\mu_j) \neq 0$ for some $(a, j)$, and fix such a variable index~$a$.

For each $1 \le k \le M = N - 2$, choose $\mathbf{0} \le \mathbf{u} \le \mathbf{r}$ with $|\mathbf{u}| = k$ and some $u_l \ge 1$; apply $E_a$ to the factor $\mathbf{x}_l$ only, specialize $\mathbf{x}_1 = \cdots = \mathbf{x}_h = \mathbf{x}$, and equate the coefficient of $T^{m_*}$ to~$0$. Since $D_{x_a}^{(m)}(\mu_j) = 0$ for $1 \le m < m_*$, the chain rule gives $D_{x_a}^{(m_*)}(\mu_j^{u_l}) = u_l \mu_j^{u_l - 1} D_{x_a}^{(m_*)}(\mu_j)$. Dividing by $u_l \in K^\times$ ($1 \le u_l \le B$) yields the homogeneous Vandermonde system
\[
  \sum_{j=3}^N c_{j, \mathbf{r}} \mu_j^{k - 1} D_{x_a}^{(m_*)}(\mu_j) = 0 \qquad (1 \le k \le N - 2),
\]
whose determinant is $(\prod_{j=3}^N c_{j, \mathbf{r}}) \prod_{3 \le i < j \le N} (\mu_j - \mu_i) \neq 0$, a contradiction. Thus $\mu_j \in K$ for all~$j$. Applying the Setting~L conclusion to $\hat{a}_j(t) = \tilde{a}_j(\mathbf{u} t) \in \widetilde{K}[t]$ now gives $\tilde{a}_j(\mathbf{x}) - \tilde{a}_j(\mathbf{0}) = \mu_j(\tilde{a}_2(\mathbf{x}) - \tilde{a}_2(\mathbf{0}))$ in $K[\mathbf{x}]$, completing the proof.

We now complete Theorem~(thm:polarized-tropical)(c)(iii). When $L \ge 1$, the obstacle to extracting a scalar relation by setting $U_1 = \cdots = U_h = t$ is that $H(\mathbf{U})$ might vanish along the diagonal $U_1 = \cdots = U_h$. Per-factor divisibility along the spine, combined with subleading degree-matching when $s_L := |C^{(L)}| = N - 1$, eliminates this obstruction completely: every nonzero exponent occurring in $H(\mathbf{U})$ is forced to take a single common integer value~$r_*$, so restricting $H_{j_*}$ to a minimal tensor support~$I$ collapses it to a single nonzero monomial $c \prod_{l \in I} U_l^{r_*}$.

**Proof (Proof of Theorem~(thm:polarized-tropical)\textup{(c)(iii)}).** 
If $L = 0$, Theorem~(thm:polarized-tropical)(c)(ii) gives $\tilde{a}_j = a_0 + \alpha_j P + \gamma_j$ with pairwise distinct $\alpha_j \in K$. Defining $\widetilde{Q}_j(t) := (\prod_{k \neq j} (\alpha_j - \alpha_k)^{-1})(t - \gamma_j)^M \in K[t]$ yields $\sum_{j=1}^N \widetilde{Q}_j(m + \tilde{a}_j - a_0) = 0$ identically in $R[m]$ in arbitrary characteristic (by Lagrange interpolation), and setting $Q_j(t) := \widetilde{Q}_j(t / c_j)$ and substituting $m \mapsto b + a_0$ completes the case $L = 0$.

Assume henceforth that $L \ge 1$, and put $s_L := |C^{(L)}| \ge 3$. We prove that there exists a single integer $r_* \in \{1, \dots, B\}$ such that every nonzero exponent $r_l \ge 1$ of every monomial $\lambda_{\mathbf{r}} \mathbf{U}^{\mathbf{r}}$ ($\lambda_{\mathbf{r}} \neq 0$) in $H(\mathbf{U})$ equals $r_*$.

The geometry splits at $s_L = N - 1$ and $d_0 = 2 d_1$. When $s_L \le N - 2$, we have $s_L - 1 < M$, leaving room to shift coordinates of a degree-$(s_L - 1)$ multi-index $\mathbf{u}$ by $\pm 1$ against the per-factor divisibility modulus $e \ge 2$ and forcing $H(\mathbf{U})$ to be pure univariate ($r_* = M$).

When $s_L = N - 1$, we have $L = 1$ and $\mathbf{u} = \mathbf{r}$ is rigid. If $d_0 \ge 2 d_1$, then the outlier $\widetilde{R}_N$ cannot perturb the positive-$\mathbf{y}$-degree terms ($1 \le k \le s_L - 2$, at every positive $t$-degree $d_1 - p'$ for $0 \le p' \le d_1 - 1$) on $C^{(1)}$, which forces $C^{(1)}$ to be a pencil and again pins $r_* = M$. If $d_1 < d_0 < 2 d_1$, then $\widetilde{R}_N$ interacts with $C^{(1)}$ at the subleading gap $\delta = d_0 - d_1$, so the pencil argument no longer forces $H(\mathbf{U})$ to be univariate, yet the quadratic deviation in the subleading term still pins every nonzero exponent to a single $r_* \in \{3, \dots, B\}$. We treat these three exhaustive cases in turn.

First suppose $s_L \le N - 2$ (so $s_L - 1 < M$). At the spine transition $C^{(L)} \subsetneq C^{(L-1)}$, the weight law~(eq:weight-law) gives $q_{L-1} d_{L-1} = (M - s_L + 1) d_{L-1} + (s_L - 1) d_L$. For any $\lambda_{\mathbf{r}} \neq 0$ and any $\mathbf{0} \le \mathbf{u} \le \mathbf{r}$ with $|\mathbf{u}| = s_L - 1$, the coefficient $[\mathbf{y}^{\mathbf{r} - \mathbf{u}} \prod_{l=1}^h t_l^{u_l d_L}] \widetilde{S}_{C^{(L)}}$ has top $d_{L-1}$-weight $q_{L-1} d_{L-1}$ and equals
\[
  \lambda_{\mathbf{r}} \Biggl(\prod_{l=1}^h \binom{r_l}{u_l}\Biggr) \sum_{j \in C^{(L)}} w_j^{(L)} \alpha_j^{s_L - 1} = \lambda_{\mathbf{r}} \prod_{l=1}^h \binom{r_l}{u_l} \neq 0.
\]

By per-factor divisibility at $C^{(L-1)}$ (established in the proof of Proposition~(prop:caterpillar)), $d_{L-1} \mid u_l d_L$ for every~$l$, so $e := d_{L-1} / \gcd(d_{L-1}, d_L) \ge 2$ divides every $u_l$. If $r_{l_1}, r_{l_2} \ge 1$ for some $l_1 \neq l_2$, then because $M - 1 \ge s_L - 1 \ge 2$, we can choose $\mathbf{0} \le \mathbf{u} \le \mathbf{r}$ with $|\mathbf{u}| = s_L - 1$, $u_{l_1} \le r_{l_1} - 1$, and $u_{l_2} \ge 1$; shifting $(u_{l_1}, u_{l_2}) \mapsto (u_{l_1} + 1, u_{l_2} - 1)$ forces $e$ to divide both $u_{l_1}$ and $u_{l_1} + 1$, impossible. Hence $H(\mathbf{U}) = \sum_{l=1}^h \lambda_l U_l^M$ is pure univariate ($r_* = M$).

Next suppose $s_L = N - 1$ (forcing $L = 1$, $C^{(1)} = \{1, \dots, s_L\}$, $B_0 = \{N\}$, and $q_0 d_0 = M d_1$) and $d_0 \ge 2 d_1$. Shift so that $\tilde{a}_1 = 0$, and put $\beta_N := [t^{d_0}] \hat{a}_N \in \widetilde{K}^\times$ and $c_{N, \mathbf{v}} := [\mathbf{U}^{\mathbf{v}}] \widetilde{R}_N$. For every $\lambda_{\mathbf{r}} \neq 0$, cancellation of $[\mathbf{y}^{\mathbf{0}} \prod_l t_l^{r_l d_1}]$ between $\widetilde{S}_{C^{(1)}}$ and $\widetilde{R}_N(\mathbf{y} + \hat{a}_N)$ at top $d_0$-weight $q_0 d_0 = M d_1$ forces $\mathbf{v} := (d_1 / d_0) \mathbf{r} \in \Z_{\ge 0}^h$ ($|\mathbf{v}| = q_0$) and $c_{N, \mathbf{v}} \beta_N^{q_0} = -\lambda_{\mathbf{r}} \neq 0$.

Fix any $\mathbf{r}$ with $\lambda_{\mathbf{r}} \neq 0$. For every $0 \le p' \le d_1 - 1$, every coordinate $l_* \in \{1, \dots, h\}$, and every $\mathbf{0} \le \mathbf{u} \le \mathbf{r}$ with $1 \le k := |\mathbf{u}| \le s_L - 2 = M - 1$ and $u_{l_*} \ge 1$, the outlier $\widetilde{R}_N$ contributes $0$ to the coefficient $[\mathbf{y}^{\mathbf{r} - \mathbf{u}} t_{l_*}^{u_{l_*} d_1 - p'} \prod_{l \neq l_*} t_l^{u_l d_1}]$ of~(eq:reduced-rel), because at $\mathbf{y}$-degree $M - k$ its total $t$-degree is at most
\[
  \bigl(q_0 - (M - k)\bigr) d_0 = k d_1 - (M - k)(d_0 - d_1) \le k d_1 - d_1 = (k - 1) d_1 < k d_1 - p'.
\]
Repeating the proof of Theorem~(thm:polarized-tropical)(c)(ii) (using $1 \le |\mathbf{u}| \le s_L - 2$ for the Hasse Vandermonde step in Setting~P) shows that $C^{(1)}$ is an $(N - 1)$-pencil $\tilde{a}_j = \tilde{\alpha}_j P + \gamma_j$ with $P \in R \setminus K$ of degree~$d_1$.

Set $P^{(l)} := 1^{\otimes(l-1)} \otimes P \otimes 1^{\otimes(h-l)} \in R^{\otimes_K h}$ ($1 \le l \le h$), $\mathbf{P} := (P^{(1)}, \dots, P^{(h)})$, and $\mathbf{y} + \tilde{\alpha}_j \mathbf{P} + \gamma_j := (y_1 + \tilde{\alpha}_j P^{(1)} + \gamma_j, \dots, y_h + \tilde{\alpha}_j P^{(h)} + \gamma_j)$. Substituting $\tilde{a}_j = \tilde{\alpha}_j P + \gamma_j$ into~(eq:reduced-rel) yields $-\widetilde{R}_N(\mathbf{y} + \tilde{a}_N) = \sum_{j=1}^{s_L} \widetilde{R}_j(\mathbf{y} + \tilde{\alpha}_j \mathbf{P} + \gamma_j) \in K[\mathbf{y}, P^{(1)}, \dots, P^{(h)}]$. Pick any $\lambda_{\mathbf{r}} \neq 0$ and any coordinate $l_*$ with $v_{l_*} \ge 1$ (so $1 \le v_{l_*} < r_{l_*} \le B$, hence $v_{l_*} \in K^\times$), and fix a $K$-linear functional $\psi \colon R \to K$ with $\psi(1) = 1$.

Applying $\id_{l_*} \otimes \bigotimes_{l \neq l_*} \psi$ to $[\mathbf{y}^{\mathbf{v} - \mathbf{e}_{l_*}}] \widetilde{R}_N(\mathbf{y} + \tilde{a}_N) \in K[P^{(1)}, \dots, P^{(h)}]$ maps $\tilde{a}_N^{(l_*)} \mapsto \tilde{a}_N$ with coefficient $v_{l_*} c_{N, \mathbf{v}} \in K^\times$ and every $\tilde{a}_N^{(l')}$ ($l' \neq l_*$) to $\psi(\tilde{a}_N) \in K$ (since $\deg_{\mathrm{tot}} \widetilde{R}_N = q_0 = |\mathbf{v}|$). Thus $v_{l_*} c_{N, \mathbf{v}} \tilde{a}_N$ differs from an element of $K[P]$ by a constant in~$K$, giving $\tilde{a}_N = f(P) \in K[P]$, $d_0 = (\deg_P f) d_1$, and $e := d_0 / d_1 \in \Z_{\ge 2}$.

Suppose for contradiction that some $\lambda_{\mathbf{r}} \neq 0$ has two nonzero exponents, say $r_1, r_2 \ge 1$; since $\mathbf{v} = \mathbf{r} / e \in \Z_{\ge 0}^h$, both $r_1$ and $r_2$ are multiples of $e$. Absorbing $\gamma_j$ and $[P^0] f$ into $\widetilde{R}_j$ and $\widetilde{R}_N$ and writing $f(\mathbf{P}) := (f(P^{(1)}), \dots, f(P^{(h)}))$, we obtain $\sum_{j=1}^{s_L} \widetilde{R}_j(\mathbf{y} + \tilde{\alpha}_j \mathbf{P}) + \widetilde{R}_N(\mathbf{y} + f(\mathbf{P})) = 0$ in $K[\mathbf{y}, P^{(1)}, \dots, P^{(h)}]$ with $P^{(1)}, \dots, P^{(h)}$ algebraically independent over~$K$.

Set $\beta_f := [P^e] f \in K^\times$ and $\xi_j := [U_1^{r_1 - e + 1} U_2^{r_2} \cdots U_h^{r_h}] \widetilde{R}_j$. The unique monomial of $\widetilde{R}_j$ contributing to either $[y_1 (P^{(1)})^{r_1 - e} (P^{(2)})^{r_2} \cdots (P^{(h)})^{r_h}]$ or $[y_2 (P^{(1)})^{r_1 - e + 1} (P^{(2)})^{r_2 - 1} \cdots (P^{(h)})^{r_h}]$ is $\xi_j U_1^{r_1 - e + 1} U_2^{r_2} \cdots U_h^{r_h}$. Meanwhile, every term of $\widetilde{R}_N(\mathbf{y} + f(\mathbf{P}))$ of $\mathbf{y}$-degree~$1$ and total $\mathbf{P}$-degree $M - e = (q_0 - 1) e$ arises from a degree-$q_0$ monomial taking $\beta_f (P^{(l)})^e$ in every factor, so every $P^{(l)}$-exponent is divisible by~$e$. Since $e \nmid (r_2 - 1)$, extracting the two coefficients gives
\[
  (r_1 - e + 1) \sum_{j=1}^{s_L} \xi_j \tilde{\alpha}_j^{M - e} = -v_1 c_{N, \mathbf{v}} \beta_f^{q_0 - 1} \neq 0 \qquad \text{and} \qquad r_2 \sum_{j=1}^{s_L} \xi_j \tilde{\alpha}_j^{M - e} = 0.
\]
Since $1 \le r_1 - e + 1, r_2 \le B$, both prefactors lie in $K^\times$, a contradiction. Thus $H(\mathbf{U})$ is again pure univariate ($r_* = M$).

Finally, suppose $s_L = N - 1$ ($L = 1$) and $d_1 < d_0 < 2 d_1$. Put $\delta := d_0 - d_1 \in \{1, \dots, d_1 - 1\}$; note $s_L \ge 4$, since $s_L = 3$ and $q_0 d_0 = 2 d_1$ with $q_0 = 1$ would force $d_0 = 2 d_1$. Shift so that $\hat{a}_1 = 0$ and set $\beta_N := [t^{d_0}] \hat{a}_N \in \widetilde{K}^\times$.

For $0 \le p' \le \delta - 1$ and $1 \le k \le s_L - 2$, we have $(q_0 - M + k) d_0 = k d_1 - (M - k)\delta \le k d_1 - \delta < k d_1 - p'$, so repeating the downward induction from the proof of Theorem~(thm:polarized-tropical)(c)(ii) down to degree $d_1 - \delta + 1$ produces a monic polynomial $P_0 \in \widetilde{K}[t]$ of degree~$d_1$ supported on degrees $> d_1 - \delta$. Letting $f_\delta \in \widetilde{K}[x]$ be the unique Lagrange interpolating polynomial of degree at most $s_L - 1$ satisfying $f_\delta(\alpha_j) = [t^{d_1 - \delta}] \hat{a}_j$ for $1 \le j \le s_L$ (so $f_\delta(0) = f_\delta(\alpha_1) = 0$), we therefore have
\[
  \hat{a}_j = \alpha_j P_0(t) + f_\delta(\alpha_j) t^{d_1 - \delta} + O\bigl(t^{d_1 - \delta - 1}\bigr) \qquad (1 \le j \le s_L).
\]
For $p' = \delta$ and $1 \le k \le s_L - 3$, we still have $(q_0 - M + k) d_0 \le k d_1 - 2\delta < k d_1 - \delta$, so $\widetilde{R}_N$ contributes~$0$ and Lagrange orthogonality forces $\deg f_\delta \le 2$; put $\kappa := [x^2] f_\delta(x) \in \widetilde{K}$.

Set $g := \gcd(d_0, d_1)$, $d_0' := d_0 / g$, and $d_1' := d_1 / g$. Since $1 < d_0' / d_1' < 2$ and $\gcd(d_0', d_1') = 1$, we have $d_1' \ge 2$ and $d_0' \ge 3$. For any $\lambda_{\mathbf{r}} \neq 0$ (with $\mathbf{v} = (d_1 / d_0) \mathbf{r} \in \Z_{\ge 0}^h$ and $c_{N, \mathbf{v}} \beta_N^{q_0} = -\lambda_{\mathbf{r}}$) and any $l$ with $r_l \ge 1$, write $r_l = m_l d_0'$ and $v_l = m_l d_1'$ ($m_l \in \Z_{\ge 1}$); then $r_l \ge 3$, $v_l \ge 2$, and
\[
  (r_l - 1) d_1 - \delta = r_l d_1 - d_0 = (v_l - 1) d_0 > 0.
\]
Now equate the coefficient of $y_l t_l^{(v_l - 1) d_0} \prod_{l' \neq l} t_{l'}^{v_{l'} d_0}$ in~(eq:reduced-rel) to~$0$. Its $d_1$-weight is $M d_1 - \delta > (M - 1) d_1$, so on $C^{(1)}$ only the monomial $\lambda_{\mathbf{r}} \mathbf{U}^{\mathbf{r}}$ of $H_j = w_j^{(1)} H$ contributes; terms coming solely from $P_0$ carry $\sum_{j=1}^{s_L} w_j^{(1)} \alpha_j^{s_L - 2} = 0$, leaving $\lambda_{\mathbf{r}} r_l(r_l - 1) \sum_{j=1}^{s_L} w_j^{(1)} \alpha_j^{s_L - 3} f_\delta(\alpha_j) = \lambda_{\mathbf{r}} r_l(r_l - 1) \kappa$. On $\widetilde{R}_N$, the $d_0$-weight is $q_0 d_0$, giving $v_l c_{N, \mathbf{v}} \beta_N^{q_0 - 1} = -\lambda_{\mathbf{r}} v_l / \beta_N$. Hence
\[
  \lambda_{\mathbf{r}} \bigl(r_l (r_l - 1) \kappa - v_l / \beta_N\bigr) = 0.
\]
Multiplying by $\beta_N / \lambda_{\mathbf{r}} \in \widetilde{K}^\times$ yields $m_l d_0' (r_l - 1) \beta_N \kappa = m_l d_1'$. Since $1 \le m_l < r_l \le B$ and $1 \le d_1' < d_0' \le r_l \le B$ and $\charK(K) = 0$ or $\charK(K) > B$, we may divide by $m_l d_0' \in K^\times$ (avoiding any factor~$g$), obtaining
\[
  (r_l - 1) \beta_N \kappa = \frac{d_1'}{d_0'} \in K^\times.
\]
Because the elements $r_l - 1 \in \{2, \dots, B - 1\}$ are pairwise distinct in $K^\times$, every nonzero coordinate $r_l$ of every $\lambda_{\mathbf{r}} \neq 0$ equals a single common integer $r_* \in \{3, \dots, B\}$.

We now perform the scalar extraction uniformly across all $L \ge 1$ cases. Fix $j_* \in C^{(L)}$ and choose a minimal subset $I \subseteq \{1, \dots, h\}$ such that $H_{j_*}|_I \neq 0$ (setting $U_{l'} = 0$ for $l' \notin I$). Because every nonzero exponent of every monomial of $H_{j_*}$ equals $r_*$, the restriction $H_{j_*}|_I = c \prod_{l \in I} U_l^{r_*}$ ($c \in K^\times$) is a single monomial of total degree $|I| r_* = M$.

Put $V := \Span_K\{(m + \tilde{a}_j)^k : 1 \le j \le N,\; 0 \le k \le B\} \subseteq R[m]$, and choose a $K$-linear functional $\phi \colon V \to K$ satisfying $\phi((m + \tilde{a}_{j_*})^k) = \mathbf{1}_{k = 0}$ for all $0 \le k \le B$ (possible because $1, m + \tilde{a}_{j_*}, \dots, (m + \tilde{a}_{j_*})^B$ have distinct $m$-degrees).

Applying $\id_I \otimes \bigotimes_{l' \notin I} \phi$ to~(eq:reduced-rel) (with $\mathbf{y} = \mathbf{m}$) followed by multiplication $R[m]^{\otimes_K I} \to R[m]$ produces a scalar identity $\sum_{j=1}^N \widetilde{Q}_j(m + \tilde{a}_j) = 0$ in $R[m]$ with $\deg \widetilde{Q}_j \le \deg_{\mathrm{tot}} \widetilde{R}_j \le M$. For every $j \in C^{(L)}$, any monomial of $\widetilde{R}_j$ with positive degree outside $I$ drops to degree at most $M - 1$ after applying $\phi$, so~(eq:lagrange-prop) yields
\[
  [t^M] \widetilde{Q}_j = H_j|_I(1, \dots, 1) = \eta_j H_{j_*}|_I(1, \dots, 1) = \eta_j c \in K^\times.
\]
Hence $\deg \widetilde{Q}_j = M$ for every $j \in C^{(L)}$ (even if $B < \charK(K) \le M$). Setting $Q_j(t) := \widetilde{Q}_j(t / c_j)$ and substituting $m \mapsto b$ completes the proof of Theorem~(thm:polarized-tropical)(c)(iii), and hence of Theorem~(thm:polarized-tropical).

## Diagonal-derivative rigidity and length-five complexity equality

To relate polarized and scalar complexities at low degrees $d \in \{1, 2, 3\}$, we first lower the degree of $R_i$ to~$d$ via Hasse derivatives and project onto a minimal tensor support~$I$ of size $k \le d$. When $k = 1$ or $k = d$, direct evaluation along the diagonal $U_1 = \cdots = U_k = t$ preserves the leading degree~$d$. The sole obstruction at $d \le 3$ occurs at $(k, d) = (2, 3)$ when the top homogeneous part is a multiple of the antisymmetric cubic $u^2 v - u v^2$, which vanishes identically on the diagonal $u = v$. In characteristic~$0$, applying a derivation to the first tensor slot before multiplying breaks the antisymmetry: $\partial_u(u^2 v - u v^2)|_{u = v} = v^2$ integrates back to $v^3 / 3 \neq 0$.

**Proof (Proof of Theorem~(thm:length-five)).** 
We prove parts~(a) and~(b) in turn.

*Proof of~\textup{(a)*.} Replacing $R_j(\mathbf{U})$ by $R_j(c_j \mathbf{U})$ as in~(eq:reduced-rel) (which preserves every partial and total degree), reduce $\sum_{j=1}^N R_j(P_j^{(1)}, \dots, P_j^{(h)}) = 0$ (with $D_i := \deg_{\mathrm{tot}} R_i \ge d \in \{1, 2, 3\}$) to $\sum_{j=1}^N R_j(m_1 + \tilde{a}_j^{(1)}, \dots, m_h + \tilde{a}_j^{(h)}) = 0$ in $R[m]^{\otimes_K h}$, lifting any scalar identity back via $m \mapsto b$ and $Q_j(t) \mapsto Q_j(t / c_j)$.

Choose a nonzero monomial $c \prod_{l=1}^h U_l^{r_l}$ of $R_i$ with $\sum_{l=1}^h r_l = D_i$ ($r_l \le B$), and choose integers $0 \le e_l \le r_l$ summing to $D_i - d$. Because $\charK(K) = 0$ or $\charK(K) > B \ge r_l$, we have $\prod_{l=1}^h \binom{r_l}{e_l} \in K^\times$; applying $D_{\mathbf{m}}^{(\mathbf{e})}$ gives $\widetilde{R}_j := D_{\mathbf{U}}^{(\mathbf{e})} R_j$ satisfying $\deg_{\mathrm{tot}} \widetilde{R}_i = d$ and $\max_j \deg_{\mathrm{tot}} \widetilde{R}_j \le \max_j \deg_{\mathrm{tot}} R_j - (D_i - d)$.

Next, choose $I \subseteq \{1, \dots, h\}$ of minimum cardinality such that $\deg_{\mathrm{tot}}(\widetilde{R}_i|_{\{U_{l'} = 0 : l' \notin I\}}) = d$. Minimality ensures that the degree-$d$ homogeneous part $P_I \neq 0$ of $\widetilde{R}_i|_{\{U_{l'} = 0 : l' \notin I\}}$ is divisible by $\prod_{l \in I} U_l$, so $1 \le k := |I| \le d$.

Set $B' := \max_{j,l} \deg_{U_l} \widetilde{R}_j$, and choose a $K$-linear functional $\phi \colon \Span_K\{(m + \tilde{a}_j)^r : 1 \le j \le N,\; 0 \le r \le B'\} \to K$ satisfying $\phi((m + \tilde{a}_i)^r) = \mathbf{1}_{r = 0}$ for $0 \le r \le B'$. Applying $\id_{R[m]^{\otimes I}} \otimes \bigotimes_{l' \notin I} \phi$ yields a relation $\sum_{j=1}^N S_j(\{m_l + \tilde{a}_j^{(l)}\}_{l \in I}) = 0$ in $R[m]^{\otimes_K I}$ with $\deg_{\mathrm{tot}} S_i = d$, top homogeneous part $P_I$, and $\max_j \deg_{\mathrm{tot}} S_j \le \max_j \deg_{\mathrm{tot}} \widetilde{R}_j$. Relabel $I = \{1, \dots, k\}$.

If $k = 1$, then $S_i$ is already univariate of degree~$d$. If $k = d$, then $P_I = c' U_1 \cdots U_d$ ($c' \in K^\times$), so applying the multiplication map $R[m]^{\otimes_K d} \to R[m]$ produces $Q_j(t) := S_j(t, \dots, t)$ with $\sum_{j=1}^N Q_j(m + \tilde{a}_j) = 0$, $[t^d] Q_i = c' \neq 0$, and $\max_j \deg Q_j \le \max_j \deg_{\mathrm{tot}} \widetilde{R}_j$. Since $d \in \{1, 2\}$ forces $k \in \{1, d\}$, this proves~(a)(i).

Suppose now that $\charK(K) = 0$ and $(k, d) = (2, 3)$, so $P_I(u, v) = c_1 u^2 v + c_2 u v^2$ with $c_1, c_2 \in K$ not both zero. If $c_1 + c_2 \neq 0$, setting $Q_j(t) := S_j(t, t)$ again gives $\deg Q_i = 3$. Assume therefore that $c_1 + c_2 = 0$, whence $c_1 \in K^\times$.

Pick any index $j_0 \neq i$ (using $N \ge 2$), shift $m_l \mapsto m_l - \tilde{a}_{j_0}^{(l)}$ so that $\hat{a}_j := \tilde{a}_j - \tilde{a}_{j_0}$ satisfies $\hat{a}_{j_0} = 0$, and define $g_j(w) := (\partial_u S_j)(w, w)$ and $G_j(w) := \int_0^w g_j(z)\, dz \in K[w]$ for each $1 \le j \le N$. For every canonical derivation $\partial = \partial_{x_r}$ on $R$ in Setting~P (respectively $\partial = \partial_t \colon R \to K((t^{-1}))$ in Setting~L), applying $\partial \otimes \id$ to $\sum_{j=1}^N S_j(m_1 + \hat{a}_j^{(1)}, m_2 + \hat{a}_j^{(2)}) = 0$ followed by multiplication into $K[\mathbf{x}, m]$ (respectively $K((t^{-1}))[m]$) gives
\begin{equation}
  0 = \sum_{j=1}^N (\partial \hat{a}_j)\, g_j(m + \hat{a}_j) = \partial\!\left(\sum_{j=1}^N G_j(m + \hat{a}_j)\right).
\end{equation}
Because $\charK(K) = 0$, the common kernel of these derivations is $K[m]$, so $\sum_{j=1}^N G_j(m + \hat{a}_j) = H(m)$ for some $H(m) \in K[m]$. Absorbing $-H(m)$ into $G_{j_0}$ (since $j_0 \neq i$ and $\hat{a}_{j_0} = 0$) and shifting $m \mapsto m + \tilde{a}_{j_0}$ produces a scalar relation $\sum_{j=1}^N \widetilde{G}_j(m + \tilde{a}_j) = 0$ in $R[m]$ with
\[
  [w^3] \widetilde{G}_i = [w^3] G_i = \frac{1}{3} [w^2] g_i = \frac{1}{3}(2 c_1 + c_2) = \frac{c_1}{3} \neq 0,
\]
so $\deg \widetilde{G}_i = 3$. Since $\cA_i(P) \le \Pi_i(P)$ always holds ($h = 1$), $\cA_i(P) \le 2$ implies $\Pi_i(P) = \cA_i(P)$, proving~(a)(ii).

*Proof of~\textup{(b)*.} Let $\charK(K) = 0$ and $2 \le N \le 6$. By Theorem~(thm:polarized-tropical)(a), $\Pi_i(P) \le N - 2 \le 4$. If $\Pi_i(P) \le 3$, part~(a)(ii) yields $\cA_i(P) = \Pi_i(P)$. If $\Pi_i(P) = 4$, then $N = 6$ and $D = 4 = N - 2$; any polarized relation achieving $\deg_{\mathrm{tot}} R_i = 4$ places $i \in C^{(L)}$ by Theorem~(thm:polarized-tropical)(c)(i) (since every index outside $C^{(L)}$ has total degree at most~$3$), and Theorem~(thm:polarized-tropical)(c)(iii) produces a scalar relation with $\deg Q_i = 4$, whence $\cA_i(P) = 4 = \Pi_i(P)$.

Finally, for an integral polynomial progression $\vec{P}(m, n) = (m, m + a_1(n), \dots, m + a_\ell(n))$, Kuca~\cite[Theorem~1.18]{Kuc23} gives $\cW_i(\vec{P}) = \cA_i(\vec{P})$ and Gupta~\cite[Theorem~1.2]{Gup26} gives $\Pi_i(\vec{P}) = \cT_i(\vec{P}) = \HK_i(\vec{P})$. Combining these identities with Theorem~(thm:polarized-tropical)(a) and the equality $\cA_i(P) = \Pi_i(P)$ just proved yields~(eq:five-way) for all $\ell \le 5$.

## Prime-characteristic breakdown for cubic rigidity

When $\charK(K) = p \ge 5$, the integration step following~(eq:deriv-int) breaks at $x$-degree~$p$: a scalar sum $\sum_j \beta_j f_j(x)^3$ can be nonzero precisely at $x^p$ while its derivative vanishes modulo~$p$. To convert this algebraic mechanism into a genuine separation $\cA_i^{< p}(F) = 2 < 3 \le \Pi_i^{< p}(F)$, we must ensure that the antisymmetric cubic vanishes identically while *every* scalar relation of degree $3 \le k \le p - 1$ is obstructed.

In Lemma~(lem:mod-p-blocks), put $r := (p - 1)/2$ and take the degree cap to be $m_0 := r + 1 = (p + 1)/2$ rather than~$r$. This extra degree is essential. When every part of a partition of~$p$ lies in $\{1, \dots, r\}$, each monomial $x^{p - A} y^A$ ($1 \le A \le r$) in the antisymmetric cubic receives only positive contributions, so summing all $r$ vanishing conditions forces the weighted sum of triples---and hence $[x^p] f^3$---to vanish modulo~$p$. Adjoining the part $r + 1 = p - r$ introduces an opposite-sign contribution at $A = r$, enabling mod-$p$ cancellation while keeping $[x^p] f^3$ nonzero.

Because $r + (r + 1) = p$ and $\deg f_v \le r + 1$, the cross-term between the $x^r$ and $x^{r+1}$ coefficients is the sole degree-$p$ contribution of $f_v^2$. Tracking the sumset $B_2$ of their Walsh--Fourier supports in Lemma~(lem:mod-p-blocks)(a) lets the obstruction proof force the quadratic coefficient of any hypothetical degree-$3$ scalar relation to vanish in Fourier space on $B_2$, preventing the quadratic term from cancelling the nonzero $x^p$ term of the cubic part. Meanwhile, encoding the active triples on disjoint $2$-bit character blocks isolates the intended $s_*$-triples from accidental $\le 3$-sums.

**Lemma (Telescoping mod-$p$ antisymmetric identity and $2$-bit character blocks).** 
Let $p \ge 5$ be a prime, and set $r := (p - 1)/2 \ge 2$ and $m_0 := r + 1$. There exist a finite-dimensional $\F_2$-vector space $E$ equipped with a nondegenerate symmetric bilinear pairing $\langle \cdot, \cdot \rangle \colon E \times E \to \F_2$, a distinguished nonzero vector $s_* \in E$, a subset $B \subset E \setminus \{0, s_*\}$, and polynomials $f_v(x) = \sum_{d=1}^{m_0} c_d(v) x^d \in \F_p[x]$ \textup{(}$v \in E$\textup{)} such that, writing $\chi_s(v) := (-1)^{\langle s, v \rangle} \in \{\pm 1\} \subset \F_p^\times$, $\beta_v := \chi_{s_*}(v)$, and $\widehat{g}(t) := \sum_{v \in E} g(v) \chi_t(v)$ for the Walsh--Fourier transform of $g \colon E \to \F_p$:

  
- $\supp(\widehat{c_d}) \subseteq B$ for all $1 \le d \le m_0$, and $B_2 := \supp(\widehat{c_r}) + \supp(\widehat{c_{r+1}})$ is disjoint from $\{0, s_*\} \cup (s_* + B)$;
  
- $\sum_{v \in E} \beta_v = \sum_{v \in E} \beta_v f_v = \sum_{v \in E} \beta_v (f_v \otimes f_v) = \sum_{v \in E} \beta_v (f_v^2 \otimes f_v - f_v \otimes f_v^2) = 0$;
  
- $\sum_{v \in E} \beta_v f_v^3 = 3 |E|\, x^p \neq 0$ in $\F_p[x]$.

**Proof.** 
Consider the set of unordered triples $\cP_p := \{(d_1 \le d_2 \le d_3) \in \{1, \dots, m_0\}^3 : d_1 + d_2 + d_3 = p\}$. Because $p$ is odd and $3 \nmid p$ (as $p \ge 5$), no triple in $\cP_p$ is constant, so its $S_3$-stabilizer size satisfies $|\Stab(T)| \in \{1, 2\}$. Define integer weights $w(T)$ ($T \in \cP_p$) by the formal sum
\[
  \sum_{T \in \cP_p} w(T)\, [T] := [(1, r, r)] + \sum_{d=1}^{r - 1} \bigl([(d + 1, r - d, r)] - [(d, r - d, r + 1)]\bigr),
\]
where each triple is identified with its sorted representative in $\cP_p$, and put $\gamma(T) := 2^{-1} |\Stab(T)| w(T) \in \F_p$. Note that $\sum_{T \in \cP_p} w(T) = 1$.

For formal indeterminates $c_1, \dots, c_{m_0}$ and $f(x) = \sum_{d=1}^{m_0} c_d x^d$, write $c_T := c_{d_1} c_{d_2} c_{d_3}$ for $T = (d_1, d_2, d_3) \in \cP_p$. For each $1 \le A \le r$, define $\tilde{\mu}_d$ ($1 \le d \le p - 1$) by $\tilde{\mu}_A := 1$, $\tilde{\mu}_{p - A} := -1$, and $\tilde{\mu}_d := 0$ otherwise.

In $f(x)^2 f(y) - f(x) f(y)^2$, a triple $T = (d_1, d_2, d_3)$ with $d_1 + d_2 + d_3 = p$ contributes $2 |\Stab(T)|^{-1} (\tilde{\mu}_{d_1} + \tilde{\mu}_{d_2} + \tilde{\mu}_{d_3})$ to $[c_T][x^{p - A} y^A]$: if $d_1 < d_2 < d_3$ then $|\Stab(T)| = 1$ and $c_{d_1} c_{d_2} c_{d_3}$ contributes $2 \sum_{i=1}^3 (x^{p - d_i} y^{d_i} - x^{d_i} y^{p - d_i})$, since each choice of the unpaired part $d_i$ admits $2$ orderings of the other two parts in the squared factor, whereas if $T = \{a, b, b\}$ ($a \neq b$) then $|\Stab(T)| = 2$ and $c_a c_b^2$ contributes $x^{2b} y^a + 2 x^{a+b} y^b - x^a y^{2b} - 2 x^b y^{a+b}$. Since $2 |\Stab(T)|^{-1} \gamma(T) = w(T)$ in $\F_p$, the weighted coefficient of $x^{p - A} y^A$ is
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

Now let $\cT_+ := \{\tau \in \cP_p : \gamma(\tau) \neq 0\}$, put $L := |\cT_+|$, and set $E := \F_2^{1 + 2 L}$ (with its standard coordinate dot product $\langle \cdot, \cdot \rangle$) and basis $\{s_*\} \cup \{u_{\tau, 1}, u_{\tau, 2} : \tau \in \cT_+\}$. Initialize $c_d \equiv 0$ on $E$ ($1 \le d \le m_0$). For each $\tau \in \cT_+$ with $g := \gamma(\tau) \in \F_p^\times$, we add character combinations supported on the disjoint $2$-bit block $\Span_{\F_2}(u_{\tau, 1}, u_{\tau, 2})$: if $\tau = (d_1, d_2, d_3)$ has $d_1 < d_2 < d_3$, add $(g \chi_{u_{\tau, 1}},\; \chi_{u_{\tau, 2}},\; \chi_{s_* + u_{\tau, 1} + u_{\tau, 2}})$ to $(c_{d_1}, c_{d_2}, c_{d_3})$; if $\tau$ has multiset $\{a, b, b\}$ with $a \neq b$, add $(2^{-1} g \chi_{u_{\tau, 1} + u_{\tau, 2}},\; \chi_{u_{\tau, 1}} + \chi_{s_* + u_{\tau, 2}})$ to $(c_a, c_b)$.

Put $B := \bigcup_{d=1}^{m_0} \supp(\widehat{c_d}) \subset E \setminus \{0, s_*\}$. Each element of $B$ has nonzero projection onto exactly one $2$-bit block $\tau \in \cT_+$, so no $1$-sum or $2$-sum from $B$ equals $s_*$, and the only $3$-sums from $B$ equalling $s_*$ are the single-block triples corresponding to $\tau \in \cT_+$, where $\sum_{v \in E} \beta_v c_{d_1}(v) c_{d_2}(v) c_{d_3}(v) = |E| \gamma(\tau)$. By character orthogonality, this yields~(b) and~(c) directly (noting $|E| = 2^{1 + 2 L} \not\equiv 0 \pmod p$).

Finally, because $r + (r + 1) = p$, no triple in $\cP_p$ contains both $r$ and $r + 1$. Thus $\supp(\widehat{c_r})$ and $\supp(\widehat{c_{r+1}})$ live on disjoint sets of $2$-bit blocks, so every element of $B_2$ has nonzero projection onto two distinct $2$-bit blocks and hence lies outside $\{0, s_*\} \cup (s_* + B)$, proving~(a).

To obstruct all scalar relations of degree $3 \le k \le p - 1$, we adjoin high-degree character terms whose frequencies form a set $S'$ satisfying four coupled constraints. Avoiding $s_*$ in all sums of weight $\le 3$ preserves the polarized cubic and scalar quadratic identities of~$f_v$. Via base-$p$ digit isolation in the proof of Theorem~(thm:char-p-breakdown), writing $Q_v(t) = \sum_{u=0}^k q_u(v) t^u$ for a hypothetical scalar relation, covering $H \setminus \{0, s_*\}$ by $3$-sums forces $\widehat{q_k} = 0$ off $\{0, s_*\}$ for all $3 \le k \le p - 1$; because $3$-sum avoidance forbids hitting $s_*$, a $4$-sum covering $s_*$ is what kills $\widehat{q_k}(s_*)$ for $4 \le k \le p - 1$, while $2$-covering $B_2$ forces $\widehat{q_2} = 0$ on $B_2$ at $k = 3$ so the quadratic term cannot cancel $[x^p] f_v^3$.

**Lemma (Covering-avoidance set via Janson's inequality and $4$-disjoint bowties).** 
Let $E$, $s_*$, $B$, and $B_2$ be as in Lemma~\textup{(lem:mod-p-blocks)}. Then there exist an integer $n \ge 1$ and a subset $S' \subset H := E \oplus \F_2^{B_2} \oplus \F_2^n$ \textup{(}identifying $E$ with $E \times \{0\} \times \{0\}$\textup{)} such that:

  
- $S'$ spans $H$;
  
- no sum of $1$, $2$, or $3$ elements \textup{(}distinct or repeated\textup{)} from $B \cup S'$ using at least one element of $S'$ equals $s_*$;
  
- every $t \in H \setminus \{0, s_*\}$ is the sum of $3$ distinct elements of $S'$;
  
- $s_*$ is the sum of $4$ distinct elements of $S'$;
  
- every $t \in B_2$ is the sum of $2$ distinct elements of $S'$.

**Proof.** 
Set $E' := E \oplus \F_2^{B_2}$, let $\{\mathbf{e}_t : t \in B_2\}$ denote the standard basis of $\F_2^{B_2}$, put $S_0 := \bigcup_{t \in B_2} \{(0, \mathbf{e}_t, 0),\, (t, \mathbf{e}_t, 0)\} \subset E' \times \{0\}$, and set $B_* := B \cup S_0$. For large $n$, put $H := E' \oplus \F_2^n$, $\kappa := \dim_{\F_2} H$, and $M := |H| = 2^\kappa$, and form a random subset $S \subseteq H \setminus (E' \times \{0\})$ by including each element independently with probability $\alpha := 100 M^{-2/3} (\log M)^{1/3}$. Write $W_v$ for the number of unordered pairs in $S$ summing to~$v$, and $X_t$ for the number of unordered triples in $S$ summing to~$t$.

This choice of $\alpha$ is governed by two coupled scaling balances. First, $3$-covering all $M$ targets requires $M^2 \alpha^3 \gg \log M$, which automatically drives expected pair collisions $M \alpha^2 = O(M^{-1/3} (\log M)^{2/3}) = o(1)$ to zero; this gives pair avoidance while showing that $2$-covering of $B_2$ cannot come from $S$ and must be supplied by the deterministic set $S_0$ on $\F_2^{B_2}$.

Second, the uniform pair-multiplicity cap $W_v \le 3$ is the tightest threshold beating a union bound over all $M$ targets ($M(M\alpha^2)^4 = O(M^{-1/3}(\log M)^{8/3}) = o(1)$, whereas $W_v \le 2$ leaves $\mathrm{polylog}(M)$), and it bounds the intersection degree among $(t, s_*)$-bowties (pairs of a $t$-triple and an $s_*$-triple in $S$ sharing one vertex).

Since the expected number of $(t, s_*)$-bowties for a fixed target~$t$ is $\Theta(M^3 \alpha^5)$, which equals $\Theta(M^{-1/3}(\log M)^{5/3})$, ruling out three disjoint bowties fails a union bound over $M$ targets ($M(M^{-1/3}(\log M)^{5/3})^3 = (\log M)^5 = \mathrm{polylog}(M)$), so we use the bounded intersection degree to extract and rule out four pairwise vertex-disjoint bowties (union bound $O(M^{-1/3}(\log M)^{20/3}) = o(1)$).

Finally, because $M^3 \alpha^4 = \Theta(M^{1/3}(\log M)^{4/3})$ dominates the expected number $O((\log M)^2)$ of $s_*$-quadruples meeting an $s_*$-triple, at least one $s_*$-quadruple survives cleaning. We now verify the following five high-probability events as $n \to \infty$ (with $|E'| = O(1)$ fixed): pair avoidance, bounded pair multiplicity, triple covering, bounded $(t, s_*)$-bowties, and surviving $4$-sums at~$s_*$.

*Pair avoidance and bounded pair multiplicity.* The expected number of unordered pairs in $S$ summing into $\{s_*\} \cup (s_* + B_*)$ is $O(M \alpha^2) = O(M^{-1/3} (\log M)^{2/3}) = o(1)$, so with probability $1 - o(1)$ no such pair exists. Moreover, by the union bound,
\[
  \mathbb{P}(\exists v \neq 0 : W_v \ge 4) \;\le\; M \binom{M/2}{4} \alpha^8 = O\bigl(M^{-1/3} (\log M)^{8/3}\bigr) = o(1),
\]
so $W_v \le 3$ holds for all $v \neq 0$ with probability $1 - o(1)$.

*Triple covering.* For every $t \neq 0$, we have $\mu := \mathbb{E}[X_t] = (1 + o(1)) \frac{1}{6} M^2 \alpha^3 = (1 + o(1)) \frac{10^6}{6} \log M$. Two distinct triples summing to~$t$ share at most one element, so the dependency parameter satisfies $\Delta \le M (M/2)^2 \alpha^5 = O(M^{-1/3} (\log M)^{5/3}) = o(1)$. By Janson's lower-tail inequality~\cite[Theorem~2.18(ii)]{JLR00},
\[
  \mathbb{P}\bigl(X_t \le \mu / 2\bigr) \;\le\; \exp\!\left(-\frac{\mu^2}{8(\mu + \Delta)}\right) = O\bigl(M^{-20000}\bigr) \ll M^{-2},
\]
so $X_t \ge \mu / 2$ for every $t \neq 0$ with probability $1 - o(1)$.

*Bounded $(t, s_*)$-bowties.* For $t \notin \{0, s_*\}$, a *$(t, s_*)$-bowtie* is a $5$-subset $\{x, y, z, u, w\} \subset S$ with $x + y + z = s_*$ and $x + u + w = t$; let $Z_t$ count the $(t, s_*)$-bowties in $S$. On $\{W_v \le 3 \text{ for all } v \neq 0\}$, any vertex $a \in S$ belongs to at most $3 \cdot 3 = 9$ bowties as the center~$x$, at most $3 \cdot 2 \cdot 3 = 18$ as a member of $\{y, z\}$, and at most $18$ as a member of $\{u, w\}$, hence at most $45$ bowties total. Each bowtie therefore intersects at most $5 \cdot 44 = 220$ others ($221$ including itself), so $Z_t \ge 664$ forces $4$ pairwise vertex-disjoint $(t, s_*)$-bowties in~$S$. Since each bowtie has at most $M^3$ choices and occurs with probability $\alpha^5$, a union bound gives
\begin{align*}
  \mathbb{P}\bigl(\exists t \notin \{0, s_*\} : S \text{ has $4$ disjoint $(t, s_*)$-bowties}\bigr)
  &\;\le\; M \frac{(M^3 \alpha^5)^4}{4!} \\
  &\;=\; O\bigl(M^{-1/3} (\log M)^{20/3}\bigr) = o(1),
\end{align*}
whence $Z_t \le 663$ for all $t \notin \{0, s_*\}$ with probability $1 - o(1)$.

*Surviving $4$-sums at $s_*$.* The number $Q_{s_*}$ of $4$-element subsets of $S$ summing to $s_*$ has $\mathbb{E}[Q_{s_*}] = \Theta(M^3 \alpha^4) = \Theta(M^{1/3} (\log M)^{4/3})$ and variance $O(\mathbb{E}[Q_{s_*}] + M^5 \alpha^7 + M^4 \alpha^6) = o((\mathbb{E}[Q_{s_*}])^2)$, so $Q_{s_*} = \Theta(M^{1/3} (\log M)^{4/3})$ with probability $1 - o(1)$ by Chebyshev's inequality. Meanwhile, the expected number of $s_*$-quadruples in $S$ sharing one or two vertices with an $s_*$-triple in $S$ is $O(M^4 \alpha^6 + M^3 \alpha^5) = O((\log M)^2) = o(\mathbb{E}[Q_{s_*}])$ (sharing three vertices is impossible since $0 \notin S$), so with probability $1 - o(1)$ at least one $s_*$-quadruple is disjoint from all $s_*$-triples in~$S$.

*Cleaning and covering.* Fix a realization $S$ satisfying all five events for $n$ large enough that $\mu / 2 > 681$. Form $S_{\mathrm{clean}} \subseteq S$ by deleting one vertex from each $s_*$-triple in $S$, and set $S' := S_0 \cup S_{\mathrm{clean}}$. Every $t \in B_2$ equals $(0, \mathbf{e}_t, 0) + (t, \mathbf{e}_t, 0)$ in $S_0$, proving~(e), and the surviving $s_*$-quadruple gives~(d).

For each $t \notin \{0, s_*\}$, a $t$-triple $\{x, u, w\} \subset S$ is destroyed only if it intersects some $s_*$-triple $\{x, y, z\} \subset S$ in $1$ or $2$ vertices. Intersections of size~$1$ are counted by $Z_t \le 663$; an intersection of size~$2$ (say $u = y$) satisfies $z + w = s_* + t \neq 0$, which on $\{W_v \le 3\}$ leaves at most $3$ pairs $\{z, w\}$ and at most $2 \cdot 3 = 6$ pairs $\{x, u\}$ per pair $\{z, w\}$, contributing at most $18$ destroyed triples. Hence at least $\mu / 2 - 681 \ge 1$ triples for $t$ survive in $S_{\mathrm{clean}}$, establishing~(c) and therefore~(a).

*Avoidance verification.* It remains to verify~(b) for any sum of at most $3$ elements from $B \cup S_0 \cup S_{\mathrm{clean}}$ using at least one element of $S' = S_0 \cup S_{\mathrm{clean}}$. Any $1$-sum from $S'$ has nonzero $\F_2^{B_2}$- or $\F_2^n$-component, so cannot equal $s_*$; the same eliminates every repeated $3$-sum $x + x + y = y$ (since $s_* \notin B \cup S'$) and every repeated $2$-sum $x + x = 0 \neq s_*$.

For distinct elements, any sum using exactly $1$ element of $S_{\mathrm{clean}}$ has nonzero $\F_2^n$-component; any sum using $2$ distinct elements of $S_{\mathrm{clean}}$ and $0$ or $1$ element of $B_* = B \cup S_0$ cannot equal $s_*$ by pair avoidance; and $3$ distinct elements of $S_{\mathrm{clean}}$ cannot sum to $s_*$ by construction. Finally, if no element lies in $S_{\mathrm{clean}}$, then $1$ or $3$ elements of $S_0$ give odd Hamming weight in $\F_2^{B_2}$, while $2$ distinct elements of $S_0$ cancel in $\F_2^{B_2}$ only as $(0, \mathbf{e}_t, 0) + (t, \mathbf{e}_t, 0) = (t, 0, 0)$ with $t \in B_2$; adding $0$ or $1$ element of $B$ cannot produce $s_*$ because $B_2$ is disjoint from $\{s_*\} \cup (s_* + B)$ by Lemma~(lem:mod-p-blocks)(a).

**Proof (Proof of Theorem~(thm:char-p-breakdown)).** 
Fix any prime $p \ge 5$, let $E, s_*, B, B_2, f_v, \beta_v$ be given by Lemma~(lem:mod-p-blocks) (lifting $f_v$ and $\beta_v = \chi_{s_*}(v)$ to $H := E \oplus \F_2^{B_2} \oplus \F_2^n$ via the projection $H \to E$), and let $S' = \{s_0, \dots, s_{|S'| - 1}\} \subset H$ be given by Lemma~(lem:covering-avoidance). Set $d_j := ((p - 1) m_0 + 1) p^j$ ($0 \le j \le |S'| - 1$) and define
\[
  F_v(x) := f_v(x) + \sum_{j=0}^{|S'| - 1} \chi_{s_j}(v)\, x^{d_j} \in \F_p[x] \qquad (v \in H).
\]
Because $S'$ spans $H$ (Lemma~(lem:covering-avoidance)(a)), the $N := |H| = 2^\kappa$ polynomials $F_v$ are pairwise distinct and satisfy $F_v(0) = 0$, hence are pairwise essentially distinct. By Lemma~(lem:covering-avoidance)(b), no $\le 3$-sum from $B \cup S'$ involving an element of $S'$ equals $s_*$, so all identities in Lemma~(lem:mod-p-blocks)(b) pass verbatim from $f_v$ to $F_v$. Expanding $(m_1 + F_v(x_1))^2 (m_2 + F_v(x_2)) - (m_1 + F_v(x_1)) (m_2 + F_v(x_2))^2$ and $(m + F_v(x))^2$ therefore yields part~(a) of Theorem~(thm:char-p-breakdown), whence $\Pi_i^{< p}(F) \ge 3$ and $\cA_i^{< p}(F) \ge 2$ at every coordinate.

To prove part~(b), suppose for contradiction that there exists a scalar relation
\[
  \sum_{v \in H} \sum_{u=0}^k q_u(v) \bigl(m + F_v(x)\bigr)^u = 0 \qquad \text{in } \F_p[m, x]
\]
with $3 \le k \le p - 1$ and $q_k \not\equiv 0$. Write $\widehat{q_u}(t) := \sum_{v \in H} q_u(v) \chi_t(v) \in \F_p$. Because $d_0 = (p - 1) m_0 + 1 > (p - 1) m_0$ and $d_{j+1} = p d_j$, base-$p$ digit uniqueness ensures that for every $1 \le a \le k \le p - 1$ and every $a$-tuple of distinct indices $j_1 < \cdots < j_a$, the monomial $x^{d_{j_1} + \cdots + d_{j_a}}$ has a unique representation as a sum of at most $p - 1$ exponents from $\{1, \dots, m_0\} \cup \{d_0, \dots, d_{|S'| - 1}\}$.

First suppose $4 \le k \le p - 1$. Equating the coefficient of $m^k$ to~$0$ gives $\widehat{q_k}(0) = 0$. For any $3$ distinct elements $s_{j_1}, s_{j_2}, s_{j_3} \in S'$, equating the coefficient of $m^{k-3} x^{d_{j_1} + d_{j_2} + d_{j_3}}$ to~$0$ yields $k(k-1)(k-2) \widehat{q_k}(s_{j_1} + s_{j_2} + s_{j_3}) = 0$; since $k(k-1)(k-2) \in \F_p^\times$, Lemma~(lem:covering-avoidance)(c) forces $\widehat{q_k}(t) = 0$ for all $t \in H \setminus \{0, s_*\}$. Similarly, taking the distinct $4$-sum $s_{j_1} + s_{j_2} + s_{j_3} + s_{j_4} = s_*$ from Lemma~(lem:covering-avoidance)(d), equating the coefficient of $m^{k-4} x^{d_{j_1} + \cdots + d_{j_4}}$ to~$0$ gives $k(k-1)(k-2)(k-3) \widehat{q_k}(s_*) = 0$, so $\widehat{q_k}(s_*) = 0$. Thus $\widehat{q_k} \equiv 0$, contradicting $q_k \not\equiv 0$.

Descending to $k = 3$, equating the coefficient of $m^3$ to~$0$ gives $\widehat{q_3}(0) = 0$. For every $t \in H \setminus \{0, s_*\}$, choosing $3$ distinct elements $s_{j_1}, s_{j_2}, s_{j_3} \in S'$ with $s_{j_1} + s_{j_2} + s_{j_3} = t$ and equating the coefficient of $m^0 x^{d_{j_1} + d_{j_2} + d_{j_3}}$ to~$0$ gives $6 \widehat{q_3}(t) = 0$, hence $\widehat{q_3}(t) = 0$ (since $p \ge 5$). By Fourier inversion, $q_3(v) = \lambda \chi_{s_*}(v)$ for some $\lambda \in \F_p^\times$.

Next, for every $t \in B_2$, Lemma~(lem:covering-avoidance)(e) provides distinct $s_{j_1}, s_{j_2} \in S'$ with $s_{j_1} + s_{j_2} = t$. In the coefficient $[m^0 x^{d_{j_1} + d_{j_2}}]$ of the scalar relation, $q_3 F_v^3$ contributes $0$ (by base-$p$ separation, since $d_{j_1} + d_{j_2}$ is not a sum of $3$ exponents from $\{1, \dots, m_0\} \cup \{d_j\}$) and $q_2 F_v^2$ contributes $2 \widehat{q_2}(t)$, forcing $\widehat{q_2}(t) = 0$.

Finally, equate the coefficient of $m^0 x^p$ to~$0$: the term $q_1 F_v$ contributes~$0$ because $m_0 < p < d_0$; the term $q_2 F_v^2$ contributes $\sum_{v \in H} q_2(v) \cdot 2 c_r(v) c_{r+1}(v) = 0$ because $\supp(\widehat{c_r c_{r+1}}) \subseteq B_2$ where $\widehat{q_2}$ vanishes; and $q_3 F_v^3$ contributes $\lambda \sum_{v \in H} \chi_{s_*}(v) [x^p](f_v^3) = 3 |H| \lambda$ by Lemma~(lem:mod-p-blocks)(c). Because $3 |H| \not\equiv 0 \pmod p$, this forces $\lambda = 0$, a contradiction. Thus $\cA_i^{< p}(F) = 2 < 3 \le \Pi_i^{< p}(F)$ for all $1 \le i \le N$.

For $p = 5$, the probabilistic step in Lemma~(lem:covering-avoidance) can be replaced by a compact deterministic set on $\F_2^7$.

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
Here $B = \{\mathtt{0x01}, \mathtt{0x03}, \mathtt{0x04}, \mathtt{0x06}, \mathtt{0x08}\}$ and $B_2 = \{\mathtt{0x02}, \mathtt{0x05}\}$. Direct expansion of $f_v$ confirms that $\sum_{v \in H} \chi_{s_*}(v) (f_v \otimes f_v) = 0$, $\sum_{v \in H} \chi_{s_*}(v) (f_v^2 \otimes f_v - f_v \otimes f_v^2) = 0$, and $\sum_{v \in H} \chi_{s_*}(v) f_v^3 = 4 x^5 \neq 0$ in $\F_5[x]$ (since $3 \cdot 128 \equiv 4 \pmod 5$).

Direct finite verification on the $20$-element set $S'$ checks all five properties of Lemma~(lem:covering-avoidance): no $\le 3$-sum from $B \cup S'$ using at least one element of $S'$ equals $\mathtt{0x0f}$; the distinct $3$-sums of $S'$ cover all $126$ elements of $H \setminus \{\mathtt{0x00}, \mathtt{0x0f}\}$ (whence $S'$ spans~$H$); writing $\oplus$ for bitwise XOR in $\F_2^7$, the target $s_*$ is $4$-covered by $\mathtt{0x29} \oplus \mathtt{0x63} \oplus \mathtt{0x1b} \oplus \mathtt{0x5e} = \mathtt{0x0f}$; and $B_2$ is $2$-covered by $\mathtt{0x58} \oplus \mathtt{0x5a} = \mathtt{0x02}$ and $\mathtt{0x44} \oplus \mathtt{0x41} = \mathtt{0x05}$. Applying the base-$p$ digit-isolation argument from the proof of Theorem~(thm:char-p-breakdown) (valid for $d_j = 13 \cdot 5^j$ since $13 = 4 \cdot 3 + 1$) completes the proof.

**Remark (Characteristic~$3$).** 
Over any field of characteristic~$3$, whenever the weights $\beta_j$ lie in $\F_3$ (in particular $\beta_j \in \{\pm 1\}$ as throughout Section~(sec:char-p)), the Frobenius identity $\beta_j^3 = \beta_j$ and Freshman's Dream force $\sum_j \beta_j f_j^3 = (\sum_j \beta_j f_j)^3 = 0$ at every degree $x^{3d}$ whenever $\sum_j \beta_j = \sum_j \beta_j f_j = 0$ (as holds for any antisymmetric cubic identity), yielding the scalar cubic $\sum_j \beta_j (m + f_j)^3 = 0$ directly. Moreover, the non-constant-triple telescoping mechanism of Lemma~(lem:mod-p-blocks) does not apply in characteristic~$3$, because every non-constant triple ($|\Stab(T)| \in \{1, 2\}$) contributes $6 |\Stab(T)|^{-1} \equiv 0 \pmod 3$ to $f^3$. Escaping this obstruction over an extension such as $\F_9$ therefore requires both weights $(\beta_j)$ not all $\F_3$-proportional (i.e., not a scalar multiple of an $\F_3$-valued vector, involving ratios in $\F_9 \setminus \F_3$, so $\sum_j \beta_j c_{j, 3} = 0$ allows $\sum_j \beta_j c_{j, 3}^3 \neq 0$) and a constant triple such as $(3, 3, 3)$ cancelled in the antisymmetric cubic by non-constant degree-$9$ triples such as $(1, 3, 5)$ and $(1, 4, 4)$.

## Verification and Acknowledgments

The language model Gemini 4 Neon did the heavy lifting on both the proof and the prose; the author claims no mastery of the subject.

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
*Algebraic complexity, sharp degree profiles, Hilbert-function rigidity, and ultrametric bounds for polynomial progressions*,
Zenodo preprint (2026), [doi:10.5281/zenodo.25361647](https://doi.org/10.5281/zenodo.25361647).

- **[L10]** A.~Leibman,
*Orbit of the diagonal in the power of a nilmanifold*,
Trans. Amer. Math. Soc. **362** (2010), no.~3, 1619--1658.
