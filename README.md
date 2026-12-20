# Constant-Exponent One-Sided Spectral Almost-Regular Induced Subgraphs

**Classical $\lambda_2(A)$ Without Centered Projection and Bounded Positive Excess Rank $\lambda_{r+1}(A)$**

**Author:** François Charroin (December 2026)  
**Preprint:** [`paper.pdf`](paper.pdf) (26 pages; LaTeX source in [`paper/m1_spec_aks.tex`](paper/m1_spec_aks.tex) and [`paper/refs.bib`](paper/refs.bib))  
**MSC 2020:** 05C35, 05C50, 05C55, 05C80, 90C20

---

## Overview & Flagship Positioning

A nonempty finite simple graph $H$ is **$(1+\varepsilon)$-nearly regular** if $\Delta(H) \le (1+\varepsilon)\delta(H)$. Write $f(G, 1+\varepsilon)$ for the maximum order of a $(1+\varepsilon)$-nearly regular induced subgraph of $G$, $f^+(G, 1+\varepsilon)$ for the maximum order with $\delta(G[R]) \ge 1$, $f(n, 1+\varepsilon) := \min_{|V(G)|=n} f(G, 1+\varepsilon)$, and $F(n) := f(n, 1)$ for strictly regular induced subgraphs. Write $P_n := I_n - \frac{1}{n}\mathbf{1}_n\mathbf{1}_n^\top$ for the orthogonal projector onto $\mathbf{1}_n^\perp$ and $L := \ln(e/\varepsilon) = 1 + \ln(1/\varepsilon) \ge 1$ for $\varepsilon \in (0, 1]$.

This manuscript establishes a self-contained three-part spectral theory of large $(1+\varepsilon)$-nearly regular induced subgraphs in finite simple $0/1$ graphs under strictly **one-sided** upper spectral caps (imposing no constraint on negative eigenvalues, regularity, cut discrepancy, or $4$-cycle counts). It stands as the **flagship spectral pillar** of our Alon–Krivelevich–Sudakov (AKS) program, **strictly superseding the $\varepsilon / \ln(1/\varepsilon)$ unilateral spectral bound of our earlier working draft `F3`**, alongside three companion manuscripts:

- **`Improved AKS` v2 (Charroin, Dec. 2026):** Eliminates $\ln(1/\varepsilon)$ on arbitrary graphs with sharp density-increment constant $27/4$, proving $f^+(G, 1+\varepsilon) > (1-\varepsilon)\,p^{\frac{27/4+O(\varepsilon)}{\varepsilon^2}} n$, $f(n, 1+\varepsilon) \ge n^{\frac{4}{27+O(\varepsilon)}\varepsilon^2}$, and the conditionally negative-definite (CND) graphon barrier blocking constant-mass extraction.
- **`F1` v2 (Charroin, Dec. 2026):** Proves the simultaneous rank-$1$ upper bound $f(G_n, c) \le (2 + o(1))\frac{\ln c}{\ln n} n$ for all $c \ge 1 + (\ln n)^{-1}$, poses Conjecture 5.1 (Linear Variational Rigidity $\Psi^+(p, \varepsilon) = (c(\varepsilon) + o_p(1))\varepsilon p$), and constructs the 1D CND witness $W_{a(p)}$ and the record clique-capped bipartite geometric star $W_{\mathrm{bg}}^*$.
- **`F2` Hypergraph AKS (Charroin, Dec. 2026):** Lifts the two-sided lower bound ($C^*(k) = \frac{27(k-1)}{2k}$), simultaneous rank-$1$ upper bound ($\frac{k}{k-1}\frac{\ln c}{\ln n} n$), and uniform $(k-2)$-link spectral $\varepsilon^2$-barrier breaking to $k$-uniform hypergraphs ($k \ge 3$).
- **Strict superseding of earlier working draft `F3` (Charroin, Dec. 2026):** Working draft `F3` broke the $\varepsilon^2$ barrier to $\varepsilon / \ln(1/\varepsilon)$ under $\lambda_{\max}(P_n A P_n) \le \Lambda$ with dense exponent $C_{\mathrm{sp}}(\varepsilon) < \frac{44\ln(17/\sqrt{\varepsilon})}{\varepsilon}$ and sparse exponent $\frac{2\beta}{3 C_{\mathrm{sp}}(\varepsilon)}$. Here, Theorem 1 collapses the dense exponent all the way to the $\varepsilon$-independent constants $E_0 = 2$ and $E_0 = 1 + \delta$ (and lifts the sparse exponent to $\min(\beta, 1/2) - \delta'$), Theorem 2 removes the centered projector $P_n$ to classical $\lambda_2(A) \le \Lambda$ at exponent $E_{\lambda_2}(\varepsilon) = \frac{240(\ln(e/\varepsilon))^{1/3}}{\varepsilon}$, and Theorem 3 extends both regimes to arbitrary fixed bounded positive excess rank $\lambda_{r+1}(A) \le \Lambda$ ($r \ge 2$), capturing $W_{\mathrm{bg}}^*$ sharply at $r = 2$.

### 2026 Literature Context & Erdős Problem #82

- **Erdős Problem #82 ($c = 1$, strictly regular induced subgraphs):** **Will Howe, Grant Huffman, Jensen Kohlmeyer, and Liam Kruer**, *Induced regular subgraphs of superlogarithmic order*, **December 12, 2026** (Lean 4 kernel-verified `Erdos82.erdos_82` on `conjectures.io`, strictly qualitative, no explicit quantitative rate), leaving every explicit quantitative lower bound on $F(n)$ (such as $(\log n)^{1+\delta}$ or $n^c$) open. On the upper-bound and model side, Dyson and McKay (2026, arXiv:2604.08215) proved $F(n) \le (\sqrt{2e} + o(1)) n^{1/2}$ via a type-based random graph model; Levy (2026, arXiv:2608.08169) conjectures a matching $(\sqrt{2e}-o(1))n^{1/2}$ lower bound in that model and proves $n^{1/2-\varepsilon}$ conditionally; Dyson (2026, arXiv:2612.14762) tightened small-order regular Ramsey bounds ($N_{\ge 6} \le 29$, $N_6 \le 52$); and Ramos, Hulak, and de Queiroz (2026, arXiv:2604.23882) developed modular pair-trace absorption certificates. For non-induced regular subgraphs, Janzer and Sudakov (2023) and Janzer, Sudakov, and Tomon (2024, arXiv:2208.10457) resolved the Erdős–Sauer problem and its linear-hypergraph analogue.
- **Orthogonality to bounded VC-dimension and bounded total rank:** Sun, Wang, and Zeng (2026, arXiv:2607.09049), sharpening Nguyen, Scott, and Seymour (2023), proved a single-exponential Erdős–Hajnal bound $\max\{\omega(G), \alpha(G)\} \ge n^{(Cd)^{-d}}$ for graphs of VC-dimension at most $d$ (covering bounded *total* adjacency rank, semialgebraic, and NIP classes). Our spectral hypotheses bound only the *positive* spectrum ($\lambda_{\max}(P_n A P_n)$, $\lambda_2(A)$, or $\lambda_{r+1}(A)$), permitting unbounded negative rank (total rank $\Theta(n)$), unbounded VC-dimension $\Omega(\log n)$, and $\max\{\omega(G), \alpha(G)\} = O(\log n)$, while guaranteeing **linear-order positive-degree** $f^+(G, 1+\varepsilon) = \Theta(n)$.

---

## Summary of Main Results (Theorems 1–3)

### Theorem 1 — Constant-Exponent Unilateral Spectral AKS ($\lambda_{\max}(P_n A P_n) \le \Lambda$)

Combining a five-line **Shifted CND Scale-Transfer Inequality** (Lemma 2.7) with **Decoupled-Budget Shifted Saturated Peeling** (Proposition 2.8) collapses the dense exponent in $p^E n$ from $\Theta(\frac{1}{\varepsilon}\ln\frac{1}{\varepsilon})$ to $\varepsilon$-independent constants:

1. **Flagship $E_0 = 2$ (`G3-1`) and Lean-Anchor $E_0 < 23$ (`G3-3`):**
   - For $d(G) \ge p > 0$, $m_{\mathrm{lb}} := p^2 n \ge 1400$, $\Lambda \le \frac{\varepsilon^2}{19{,}200\ln(40/\varepsilon)}(m_{\mathrm{lb}} - 1)$, and $m_{\mathrm{lb}} - 1 \ge \frac{185{,}000\ln(40/\varepsilon)}{\varepsilon^3}\ln(2n+1)$,
     $$f^+(G, 1+\varepsilon) > \frac{\varepsilon}{92\ln(40/\varepsilon)}\,p^2 n$$
     (with a Zero-Increment $k = 0$ refinement yielding $|R| > \frac{\varepsilon}{92\ln(40/\varepsilon)}\,n$ directly when $d(G[S]) \le 2\,d(G)$ on all $|S| \ge \frac{1}{4}n$). Under $\lambda_{\max}(P_n A P_n) \le n^{1-\beta}$, unconditionally $f(G, 1+\varepsilon) \ge n^{\frac{1}{4}\beta}$ ($n^{1/8}$ at $\beta = 1/2$).
   - Companion anchor `G3-3` gives $E_0^{(3)} = \frac{\ln 4}{\ln(17/16)} < 23$, $f^+(G, 1+\varepsilon) > \frac{\varepsilon}{37\ln(16/\varepsilon)}\,p^{23} n$, and $f(G, 1+\varepsilon) \ge n^{\beta/35}$.
2. **Arbitrarily Sharp $E_0 = 1 + \delta$ Family (`G3-2`), CND Graphon Rigidity, and Sparse $n^{\min(\beta, 1/2) - \delta'}$:**
   - For every $\delta \in (0, 1]$ with $\gamma_0(\delta) := 4^{-(1+\delta)/\delta} \le \frac{1}{16}$, under the explicit non-asymptotic thresholds on $m_{\mathrm{lb}} := p^{1+\delta} n$,
     $$f^+(G, 1+\varepsilon) > \frac{\varepsilon\,\gamma_0(\delta)}{25\ln\!\bigl(512/(3\varepsilon\gamma_0(\delta))\bigr)}\,p^{1+\delta} n.$$
   - **CND Graphon Rigidity Corollary (Theorem 1(2b)):** Every symmetric measurable CND graphon $W : [0,1]^2 \to [0,1]$ ($PWP \preceq 0$) of density $p \in (0, 1]$ satisfies $\Phi_{1+\varepsilon}^+(W) \ge \frac{\varepsilon\,\gamma_0(\delta)}{25\ln(512/(3\varepsilon\gamma_0(\delta)))}\,p^{1+\delta}$, resolving Conjecture 5.1 of `F1` v2 on all CND graphons up to $p^\delta / \ln(1/\varepsilon)$.
   - **Sparse $\varepsilon$-independent bound (Theorem 1(2c)):** For every $\beta \in (0, 1]$, $\varepsilon \in (0, 1]$, $\delta' > 0$, and $n \ge n_1^{(2)}(\varepsilon, \delta')$, $\lambda_{\max}(P_n A P_n) \le n^{1-\beta}$ implies
     $$f(G, 1+\varepsilon) \ge n^{\min(\beta,\, 1/2) - \delta'}.$$
3. **Log-Free Linear Mass (`G3-4`) and Adaptive-Cap Core (`G3-5`):**
   - `G3-4` removes $\ln(1/\varepsilon)$ from both exponent and mass: $f^+(G, 1+\varepsilon) > \frac{1}{28}\varepsilon\,p^{46/\varepsilon} n$ and $f(G, 1+\varepsilon) \ge n^{\beta\varepsilon/69}$.
   - `G3-5` furnishes an adaptive-cap core at any $E \ge 240/\varepsilon$ with $f^+(G, 1+\varepsilon) > \frac{1}{14}\sqrt{\varepsilon/L}\,p^{240/\varepsilon} n$ and $f(G, 1+\varepsilon) \ge n^{\beta\varepsilon/360}$.

### Theorem 2 — Classical $\lambda_2(A) \le \Lambda$ Without Centered Projection & Finite-$m$ Master Degree Variance

1. **Zero-$O(\cdot)$ Finite-$m$ Master Degree Variance (Theorem 2(1) / Proposition 3.4):** For every $E \ge 50$ and every finite simple graph $G' = G[U]$ on $m \ge 40$ vertices obeying the all-scale discrete cap `(AC)` at exponent $E$,
   $$\operatorname{Var}\!\left(\frac{d}{\bar{d}}\right) \le \frac{C_{\mathrm{var}}^{\mathrm{cf}}(E)}{E^{3/2}},$$
   proved via exact lower degree floor $\delta_{\mathrm{low}} \equiv 0$, discrete over-cancellation $\Delta_{\mathrm{disc}} \le 0$, and zero-residual two-zone ceiling rounding, where $C_{\mathrm{var}}^{\mathrm{cf}}(E)$ is strictly decreasing on $[50, \infty)$ with $C_{\mathrm{var}}^{\mathrm{cf}}(50) < 2.5715$, $C_{\mathrm{var}}^{\mathrm{cf}}(120.8) < 1.6543$, $C_{\mathrm{var}}^{\mathrm{cf}}(240) < 1.4598$, $C_{\mathrm{var}}^{\mathrm{cf}}(440) < 1.3531$, $C_{\mathrm{var}}^{\mathrm{cf}}(500) < 1.3359$, and $\lim_{E\to\infty} C_{\mathrm{var}}^{\mathrm{cf}}(E) \approx 1.124560$.
2. **Classical $\lambda_2(A) \le \Lambda$ Extraction (Theorem 2(2)):** Coupling the Master Degree Variance with a five-line eigenbasis Perron-alignment reduction eliminates $P_n$ completely:
   - **Upgraded exponent (Theorem 2(2a)):** With $E_{\lambda_2}(\varepsilon) := \frac{240(\ln(e/\varepsilon))^{1/3}}{\varepsilon}$,
     $$f^+(G, 1+\varepsilon) > \frac{1}{14}\sqrt{\frac{\varepsilon}{\ln(e/\varepsilon)}}\,p^{\frac{240(\ln(e/\varepsilon))^{1/3}}{\varepsilon}} n,$$
     and sparse dichotomy $f(G, 1+\varepsilon) \ge n^{\frac{\beta\varepsilon}{360(\ln(e/\varepsilon))^{1/3}}}$ (or $\varepsilon$-independent $n^{\min(\frac{2\beta}{3}, \frac{1}{2}-\frac{\beta}{6})-\delta'}$ via Theorem 3(1) at $r = 1$).
   - **Exact `F3` baseline preservation (Theorem 2(2b)):** On all $\varepsilon \in (0, 1]$, $\lambda_2(A) \le \Lambda$ preserves $f^+(G, 1+\varepsilon) > \frac{1}{10}\sqrt{\varepsilon}\,p^{C_{\mathrm{sp}}(\varepsilon)} n$ and $f(G, 1+\varepsilon) \ge n^{\frac{2\beta}{3 C_{\mathrm{sp}}(\varepsilon)}}$ with zero exponent or threshold degradation.

### Theorem 3 — Bounded Positive Excess Rank $\lambda_{r+1}(A) \le \Lambda$ ($r \ge 2$) and $W_{\mathrm{bg}}^*$

1. **$\varepsilon$-Independent Sparse Extraction & Sharp Capture of $W_{\mathrm{bg}}^*$ at $r = 2$ (Theorem 3(1) & Proposition 4.1):** Under $\lambda_{r+1}(A) \le n^{1-\beta}$ (or $\lambda_{r+1}^\perp(A) \le n^{1-\beta}$), sparse $r$-dimensional grid bucketing coupled with Theorem 1 gives
   $$f(G, 1+\varepsilon) \ge n^{\min\!\left(\frac{2\beta}{r+2},\; \frac{1}{2} - \frac{r\beta}{2(r+2)}\right) - \delta'}$$
   (strictly sharpened to $n^{\min(\frac{2\beta}{r+2}, \frac{2}{r+4}) - \delta'}$ for $\beta > \frac{r+2}{r+4}$). Proposition 4.1 proves that the record clique-capped bipartite geometric star $W_{\mathrm{bg}}^*$ of `F1` v2 has **exact rank $3$ and signature $(+,+,-)$** (both in the continuum and for its finite zero-diagonal adjacency expectation for $|A_0| \ge 3$), so $G(n, W_{\mathrm{bg}}^*)$ violates Theorems 1–2 ($\lambda_2 = \Theta(n)$) yet obeys $\lambda_3(A) \le 4\sqrt{n}$ w.h.p. and is sharply captured at $r = 2$.
2. **Dense Linear-Order $f^+$ and $r$-Independent Sparse Exponents for $r \ge 2$ (Theorem 3(2A)–(2B)):** Using a paired-box rebalancing and cut-vector engine (Gate 2, Lemmas 4.2–4.5):
   - **Primary Synergy — Theorem 3(2A) (Gate 2 $\times$ Gate 3):** With $E_{\mathrm{syn}}(\varepsilon) := \frac{500 L^{1/3}}{\varepsilon}$ and polynomial factor $c_r^{\mathrm{poly}}(\varepsilon) = \Omega_r\!\bigl(\frac{\varepsilon^{7+\frac{7}{2}r}}{(\ln(40/\varepsilon))^{3+\frac{3}{2}r}}\bigr)$,
     $$f^+(G, 1+\varepsilon) > c_r^{\mathrm{poly}}(\varepsilon)\,8^{-E_{\mathrm{syn}}(\varepsilon)}\,p^{E_{\mathrm{syn}}(\varepsilon) + 1} n \qquad (\forall\,p \in (0, 1]).$$
     For **every $p \in (0, \frac{1}{2}]$**, $8^{-E_{\mathrm{syn}}(\varepsilon)} \ge p^{3 E_{\mathrm{syn}}(\varepsilon)}$ absorbs cleanly into the $p$-exponent to give a **true polynomial prefactor** $\mathrm{poly}_r(\varepsilon)$:
     $$f^+(G, 1+\varepsilon) > c_r^{\mathrm{poly}}(\varepsilon)\,p^{\frac{2000(\ln(e/\varepsilon))^{1/3}}{\varepsilon} + 1} n \qquad \bigl(\forall\,p \in (0, \tfrac{1}{2}]\bigr).$$
     *(Honest prefactor qualification: as $p \to 1$, the Step 3 factor $8^{-E_{\mathrm{syn}}(\varepsilon)}$ remains $\exp(-\Omega(E_{\mathrm{syn}}(\varepsilon)))$ in the general-$p$ bound.)* Under $\lambda_{r+1}(A) \le n^{1-\beta}$, unconditionally $f(G, 1+\varepsilon) \ge n^{\frac{2\beta}{3(E_{\mathrm{syn}}(\varepsilon)+1)}}$ ($r$-independent exponent).
   - **Standalone Gate 2 — Theorem 3(2B) (without Gate 3 peeling):** With $E_2(\varepsilon) := \max(2 C_{\mathrm{sp}}(\varepsilon), 440/\varepsilon)$, $f^+(G, 1+\varepsilon) > c_r(\varepsilon)\,p^{E_2(\varepsilon) + 1} n$ and $r$-independent sparse bound $f(G, 1+\varepsilon) \ge n^{\frac{2\beta}{3(E_2(\varepsilon)+1)}}$. *(Honest prefactor qualification: here $c_r(\varepsilon) = \exp(-\Theta(\frac{\ln^2(1/\varepsilon)}{\varepsilon} + r\ln(r/\varepsilon)))$ is sub-polynomial in $\varepsilon$ due to both $c_1(\varepsilon)^{2 C_{\mathrm{sp}}(\varepsilon)}$ and $8^{-E_2(\varepsilon)}$.)*

### Master Progression Table

| Result / Paper | Spectral Hypothesis | Dense Exponent $E$ in $p^E n$ | Dense Prefactor | Sparse $f(G, 1+\varepsilon)$ ($\Lambda \le n^{1-\beta}$) |
| :--- | :--- | :--- | :--- | :--- |
| AKS (2008) | None | $\frac{144\ln(6/\varepsilon)}{\varepsilon^2}$ | $0.5$ | $n^{\frac{\varepsilon^2}{250\ln(1/\varepsilon)}}$ |
| `Improved AKS` v2 (2026) | None | $\frac{27/4 + O(\varepsilon)}{\varepsilon^2}$ | $1 - \varepsilon$ | $n^{\frac{4}{27 + O(\varepsilon)}\varepsilon^2}$ |
| `F3` (2026, *superseded*) | $\lambda_{\max}(P A P) \le \Lambda$ | $C_{\mathrm{sp}}(\varepsilon) < \frac{44\ln(17/\sqrt{\varepsilon})}{\varepsilon}$ | $\frac{1}{10}\sqrt{\varepsilon}$ | $n^{\frac{2\beta}{3 C_{\mathrm{sp}}(\varepsilon)}}$ |
| **Theorem 1(1a)** (`G3-1`) | $\lambda_{\max}(P A P) \le \Lambda$ | **$2$ (constant)** | $\frac{\varepsilon}{92\ln(40/\varepsilon)}$ | **$n^{\frac{1}{4}\beta}$** ($n^{1/8}$ at $\beta = \frac{1}{2}$) |
| **Theorem 1(1b)** (`G3-3`) | $\lambda_{\max}(P A P) \le \Lambda$ | $\frac{\ln 4}{\ln(17/16)} < 23$ | $\frac{\varepsilon}{37\ln(16/\varepsilon)}$ | $n^{\beta/35}$ |
| **Theorem 1(2)** (`G3-2`) | $\lambda_{\max}(P A P) \le \Lambda$ | **$1 + \delta$ ($\forall\,\delta \in (0,1]$)** | $\frac{\varepsilon\gamma_0(\delta)}{25\ln(512/(3\varepsilon\gamma_0))}$ | **$n^{\min(\beta, 1/2) - \delta'}$** ($\varepsilon$-indep.) |
| **Theorem 1(3a)** (`G3-4`) | $\lambda_{\max}(P A P) \le \Lambda$ | $\frac{\ln 4}{\ln(1+\varepsilon/32)} \le \frac{46}{\varepsilon}$ | $\frac{1}{28}\varepsilon$ (zero $\ln$) | $n^{\beta\varepsilon/69}$ (zero $\ln$) |
| **Theorem 1(3b)** (`G3-5`) | $\lambda_{\max}(P A P) \le \Lambda$ | $\frac{240}{\varepsilon}$ (adaptive) | $\frac{1}{14}\sqrt{\varepsilon/L}$ | $n^{\beta\varepsilon/360}$ |
| **Theorem 2(2a)** (Upgraded $\lambda_2$) | $\lambda_2(A) \le \Lambda$ (no $P_n$) | $E_{\lambda_2}(\varepsilon) = \frac{240 L^{1/3}}{\varepsilon}$ | $\frac{1}{14}\sqrt{\varepsilon/L}$ | $n^{\frac{\beta\varepsilon}{360 L^{1/3}}}$ (or Thm 3(1), $r=1$) |
| **Theorem 2(2b)** (`F3` on $\lambda_2$) | $\lambda_2(A) \le \Lambda$ (no $P_n$) | $C_{\mathrm{sp}}(\varepsilon)$ (exact `F3`) | $\frac{1}{10}\sqrt{\varepsilon}$ | $n^{\frac{2\beta}{3 C_{\mathrm{sp}}(\varepsilon)}}$ (exact `F3` $n_1$) |
| **Theorem 3(1)** (Sparse rank $r$) | $\lambda_{r+1}(A)$ or $\lambda_{r+1}^\perp \le n^{1-\beta}$ | — | — | **$n^{\min(\frac{2\beta}{r+2},\,\frac{1}{2}-\frac{r\beta}{2(r+2)}) - \delta'}$** |
| **Theorem 3(2A)** (Synergy) | $\lambda_{r+1}(A) \le \Lambda$ ($r \ge 2$) | $\frac{2000 L^{1/3}}{\varepsilon} + 1$ ($p \le \frac{1}{2}$) | $c_r^{\mathrm{poly}}(\varepsilon)$ ($p \le \frac{1}{2}$) | $n^{\frac{2\beta}{3(E_{\mathrm{syn}}(\varepsilon)+1)}}$ ($r$-indep.) |
| **Theorem 3(2B)** (Standalone) | $\lambda_{r+1}(A) \le \Lambda$ ($r \ge 2$) | $\max(2 C_{\mathrm{sp}}(\varepsilon), \frac{440}{\varepsilon}) + 1$ | $c_r(\varepsilon)$ (sub-poly) | $n^{\frac{2\beta}{3(E_2(\varepsilon)+1)}}$ ($r$-indep.) |

---

## Standalone Lean 4 + Mathlib Formalization (`lean/`)

All finite-graph results of **Theorems 1, 2, and 3** together with the **exact algebraic rank-$3$ signature $(+,+,-)$ of $W_{\mathrm{bg}}^*$** (Proposition 4.1) are formalized end-to-end in a standalone **Lean 4 (`v4.33.1`) + Mathlib (`v4.33.1`)** library (`M1SpecAKS`, zero external local dependencies):

- **Codebase size:** **14 `.lean` files** totaling **18,568 LOC** (`18,433` library LOC + `135` axiom-audit LOC in `VerifyCore.lean` and `VerifyAxioms.lean`).
- **Verification standard:** `lake build --wfail` and `lake env lean -D warningAsError=true M1SpecAKS/VerifyAxioms.lean` exit with status `0`, **0 `sorry`**, **0 `admit`**, **0 custom axioms**, **0 errors**, **0 warnings**.
- **Axiom audit:** All **77/77 audited headline theorems** in [`lean/M1SpecAKS/VerifyAxioms.lean`](lean/M1SpecAKS/VerifyAxioms.lean) (and all 16 core Sprint 1 theorems in [`lean/M1SpecAKS/VerifyCore.lean`](lean/M1SpecAKS/VerifyCore.lean)) depend strictly on Lean's three standard axioms **`[propext, Classical.choice, Quot.sound]`**.

### Exact Lean 4 Module Manifest

| File | LOC | Role & Representative Verified `M1SpecAKS.*` Declarations |
| :--- | ---: | :--- |
| `lean/M1SpecAKS.lean` | 11 | Root import aggregating all 11 library modules |
| `lean/M1SpecAKS/Defs.lean` | 353 | Core finite-graph, combinatorial/quadratic density & spectral definitions (`degIn_eq_induce_degree`, `quadDensity_eq_combDensity`) |
| `lean/M1SpecAKS/Interlacing.lean` | 100 | Hereditary $\mathbf{1}^\perp$ Cauchy interlacing (`lemma1_1_graph_interlacing`) |
| `lean/M1SpecAKS/ShiftedBW2.lean` | 532 | Shifted B-W2 diagonal-shift concavification (`lemma2_1_master_family`, `lemma2_1_unconditional_closed_form`) |
| `lean/M1SpecAKS/DensityIncrement.lean` | 473 | Dense/sparse density-increment machinery, Turán, `x / ln(3x)` (`lemma3_1_density_increment`, `turan_indep_set`, `claim_x_div_log_3x`) |
| `lean/M1SpecAKS/BernoulliBridges.lean` | 1,166 | First-principles finite-powerset Hoeffding & multiplicative Chernoff bridges (`lemma3_2_bernoulli_cap_general`, `lemma3_3_bernoulli_rounding_general`) |
| `lean/M1SpecAKS/Peeling.lean` | 583 | Shifted saturated concave peeling primitives (`kkt_optimality`, `concave_peeling_descent`) |
| `lean/M1SpecAKS/ScaleTransfer.lean` | 884 | Shifted CND Scale-Transfer & decoupled-budget peeling (`lemma_g3_0_scale_transfer`, `decoupled_peeling_halting`, `core_extract_decoupled`) |
| `lean/M1SpecAKS/Theorem1Core.lean` | 2,069 | Theorem 1(1)–(2): `G3-1` ($E_0 = 2$), `G3-3` ($E_0 < 23$), `G3-2` ($E_0 = 1 + \delta$), dense & sparse bounds (`theorem_g3_1_*`, `theorem_g3_2_*`, `theorem_g3_3_*`) |
| `lean/M1SpecAKS/Theorem1.lean` | 2,539 | Re-exports `Theorem1Core`; all-scale cap `(AC)` (`lemma_p3_2_adaptive_density_increment`), `G3-4`, `G3-5`, `C_sp_bounds`, `F3` core |
| `lean/M1SpecAKS/MasterVarianceLambda2.lean` | 3,957 | Theorem 2: Gate 1 finite-$m$ Master Degree Variance ($m \ge 40, E \ge 50$), `C_var_cf_*`, Perron alignment, `theorem2_2_1_*`, `theorem2_2_2_*` |
| `lean/M1SpecAKS/PosRankAndWbgStar.lean` | 5,766 | Theorem 3 & Prop. 4.1: sparse rank-$r$ (`theorem3_1_*`), $W_{\mathrm{bg}}^*$ rank-$3$ signature (`wbgStar*`), Gate 2 Lemmas `G2.1`–`G2.4`, `theorem3_2A_*`, `theorem3_2B_*` |
| `lean/M1SpecAKS/VerifyCore.lean` | 33 | Standalone `#print axioms` audit for 16 Sprint 1 core theorems |
| `lean/M1SpecAKS/VerifyAxioms.lean` | 102 | Standalone `#print axioms` audit for all 77 headline theorems |
| **Total** | **18,568** | **18,433 library LOC + 135 audit LOC** (`77/77` strictly `[propext, Classical.choice, Quot.sound]`, `0` `sorry`, `0` warnings) |

### Honest Analytic Prose Boundary

To preserve exact fidelity between [`paper.pdf`](paper.pdf) and the Lean 4 kernel:

- **Kernel-verified in Lean 4:** Every finite-graph theorem in Theorem 1(1a, 1b, 2a, 2c, 3a, 3b), Theorem 2(1, 2a, 2b), and Theorem 3(1, 2A, 2B), together with first-principles finite-powerset Hoeffding/Chernoff concentration and the algebraic rank-$3$ signature $(+,+,-)$ of both continuum $M_3$ and finite zero-diagonal $W_{\mathrm{bg}}^*$ ($|A_0| \ge 3$).
- **Analytic prose corollaries (not formalized in Lean 4):** The measure-theoretic continuum $L^2$-compactness CND Graphon Rigidity Corollary (Theorem 1(2b)) and the random-graph $G(n, M)$ sub-Gaussian spectral-norm concentration bound (Lemma 2.6(2), used in Theorem 1(2b) and Proposition 4.1(1)) are proved analytically in prose in Sections 2 and 4 of `paper.pdf` and independently certified computationally in Python.

---

## Reproducibility Instructions

All commands below use relative paths from the repository root.

### 1. Lean 4 Build & Axiom Verification

Requires [`elan`](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.33.1` from `lean/lean-toolchain`):

```bash
cd lean && lake exe cache get && lake build --wfail && lake env lean -D warningAsError=true M1SpecAKS/VerifyAxioms.lean
```

Every `#print axioms` line reports strictly `[propext, Classical.choice, Quot.sound]` with exit code `0` and `0` warnings.

### 2. Deterministic Python Certification (`scripts/certify_m1_spec_aks.py`)

Requires Python 3 with `numpy` and `scipy`. To run all four suites (master seed `20261220`) without writing build artifacts to the repository tree:

```bash
python -B scripts/certify_m1_spec_aks.py --no-write
```

Exits `0` with `0` total violations across Suites 1–4. (Omit `--no-write` to emit the canonical byte-for-byte deterministic JSON report `data/m1_spec_cert_results.json`.)

### 3. Automated Manuscript, Table, Lean 4 & BibTeX Parity Check (`scripts/verify_paper_tables.py`)

Verifies every table cell, inline certified constant, Lean 4 file LOC/symbol/axiom audit, and BibTeX citation in `paper/m1_spec_aks.tex` (automatically recomputing via `scripts/certify_m1_spec_aks.py` when `data/` is absent):

```bash
python -B scripts/verify_paper_tables.py
```

Exits `0` with `428/428 PASS` and `0` mismatches (zero files created).

### 4. Recompiling `paper.pdf` from LaTeX Source

Requires a standard TeX distribution (`pdflatex` + `bibtex`):

```bash
cd paper && pdflatex m1_spec_aks && bibtex m1_spec_aks && pdflatex m1_spec_aks && pdflatex m1_spec_aks
```

Produces a clean 26-page PDF with 44/44 embedded Type 1 vector fonts (`0` Type 3 bitmap fonts), `0` errors, `0` warnings, `0` overfull/underfull boxes, and `26/26` cited BibTeX entries (`warning$ -- 0`).

---

## Repository Layout

```text
.
├── paper.pdf                              # Compiled preprint (26 pages, Type 1 fonts only)
├── paper/
│   ├── m1_spec_aks.tex                    # LaTeX manuscript source (1,427 lines)
│   └── refs.bib                           # BibTeX bibliography (26 entries)
├── lean/
│   ├── lean-toolchain                     # leanprover/lean4:v4.33.1
│   ├── lakefile.toml                      # Standalone Lake config (Mathlib v4.33.1)
│   ├── lake-manifest.json                 # Pinned dependency manifest (zero local paths)
│   ├── M1SpecAKS.lean                     # Root library import
│   └── M1SpecAKS/
│       ├── Defs.lean
│       ├── Interlacing.lean
│       ├── ShiftedBW2.lean
│       ├── DensityIncrement.lean
│       ├── BernoulliBridges.lean
│       ├── Peeling.lean
│       ├── ScaleTransfer.lean
│       ├── Theorem1Core.lean
│       ├── Theorem1.lean
│       ├── MasterVarianceLambda2.lean
│       ├── PosRankAndWbgStar.lean
│       ├── VerifyCore.lean
│       └── VerifyAxioms.lean
├── scripts/
│   ├── certify_m1_spec_aks.py             # Deterministic 4-suite Python certification
│   └── verify_paper_tables.py             # Automated table/constant/Lean/BibTeX verifier
├── README.md
└── LICENSE
```

---

## License

Released under the [MIT License](LICENSE). Copyright (c) 2026 François Charroin.
