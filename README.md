# Local Integrability Implies Temperedness for Reciprocals of Polynomials (MathOverflow 263092)

This repository contains a complete, self-contained Lean 4 formalization and companion AMS LaTeX paper resolving [MathOverflow question 263092](https://mathoverflow.net/questions/263092) (and [Mathematics Stack Exchange question 2106303](https://math.stackexchange.com/questions/2106303), posed by Maurizio Barbato in January–February 2017) unconditionally in the affirmative, together with a from-scratch formalization of the global real Bernstein–Sato functional equation.

## Main Results

Let $P \in \mathbb{C}[x_1, \dots, x_n]$ be a complex polynomial in $n \ge 0$ variables, and define $H : \mathbb{R}^n \to \mathbb{C}$ by $H(x) = P(x)^{-1}$ when $P(x) \ne 0$ and $H(x) = 0$ when $P(x) = 0$.

1. **Affirmative resolution of MathOverflow 263092** (`Mathoverflow263092.mathoverflow_263092`, `Mathoverflow263092.mathoverflow_263092_all_schwartz`): If $H \in L^1_{\mathrm{loc}}(\mathbb{R}^n)$, then $H \varphi \in L^1(\mathbb{R}^n, \mathbb{C})$ for every Schwartz function $\varphi \in \mathcal{S}(\mathbb{R}^n, \mathbb{C})$, and $L(\varphi) = \int_{\mathbb{R}^n} H(x) \varphi(x) \, dx$ defines a continuous $\mathbb{C}$-linear functional on $\mathcal{S}(\mathbb{R}^n, \mathbb{C})$.
2. **Sharp weighted global $L^1$ integrability** (`Mathoverflow263092.integrable_rpow_norm_poly_weight`): For every $n \in \mathbb{N}$, every $P \in \mathbb{C}[x_1, \dots, x_n]$, and every real exponent $\beta > 0$, if $\|P(x)\|^{-\beta}$ (set to $0$ on the real zero locus) lies in $L^1_{\mathrm{loc}}(\mathbb{R}^n)$, then there exists $M \in \mathbb{N}$ such that $\int_{\mathbb{R}^n} \|P(x)\|^{-\beta} (1 + \|x\|^2)^{-M} \, dx < \infty$.
3. **Global Bernstein–Sato functional equation** (`Mathoverflow263092.bernstein_sato_functional_equation`): For every $n \in \mathbb{N}$ and every nonzero real polynomial $F \in \mathbb{R}[x_1, \dots, x_n]$, there exist a nonzero polynomial $b \in \mathbb{R}[s]$, an order $D \in \mathbb{N}$, a finite set $S \subset \mathbb{N}^n \times \mathbb{N}^n$ with $|\alpha| \le D$ for all $(\gamma, \alpha) \in S$, and coefficients $q_{\gamma, \alpha} \in \mathbb{R}[s]$ such that $\sum_{(\gamma, \alpha) \in S} q_{\gamma, \alpha}(s) x^{\gamma} \partial_x^{\alpha}(F(x)_+^{s+1}) = b(s) F(x)_+^s$ for all $s \in \mathbb{C}$ with $\mathrm{Re}(s) > D$ and all $x \in \mathbb{R}^n$ (I. N. Bernstein, *Funct. Anal. Appl.* **6** (1972), 273–285; proved without resolution of singularities via the Bernstein filtration and A. Joseph's commutator-induction dimension bound).

## Repository Layout

- `Mathoverflow263092.lean` — Single-file 4,490-line Lean 4 proof over 17 fine-grained Mathlib imports (`0` `sorry`, strictly standard axioms `propext`, `Classical.choice`, `Quot.sound`).
- `Challenge.lean` / `Solution.lean` / `comparator.json` — Standalone 103-line pure-Mathlib theorem specification and kernel `comparator` configuration covering all four exported theorems.
- `paper/mathoverflow_263092.tex` / `paper/mathoverflow_263092.pdf` — Self-contained AMS LaTeX paper aligned with exact Lean 4 declarations and line numbers.
- `formalization.yaml` — Machine-readable Palomar metadata record (schema `v0.4`).

## Building and Verifying

Using Lean `leanprover/lean4:v4.35.0-rc2` (matching `lean-toolchain` and `lake-manifest.json`):

```bash
lake exe cache get
lake build Mathoverflow263092 Challenge Solution
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
```

## Authors and License

- **Authors:** Shubham Milind Phal and Gemini (Google DeepMind)
- **License:** Apache License 2.0 (`LICENSE`)
