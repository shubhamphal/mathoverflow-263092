module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

/-!
# Challenge: MathOverflow 263092 and the Bernstein-Sato Functional Equation

Pure-Mathlib statement module for independent kernel verification via `comparator`.
-/

namespace Mathoverflow263092

open MeasureTheory
open scoped BigOperators

/-- Abbreviation for `n`-dimensional real Euclidean space `ℝⁿ`. -/
abbrev ESpace (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Iterated coordinate partial derivative `∂^β u` on `ℝⁿ` (`β : Fin n → ℕ`), obtained by
differentiating `β i` times along each standard basis vector `eᵢ`. -/
noncomputable def multiPartial {n : ℕ} (β : Fin n → ℕ)
    (u : EuclideanSpace ℝ (Fin n) → ℂ) : EuclideanSpace ℝ (Fin n) → ℂ :=
  ((List.finRange n).flatMap fun i => List.replicate (β i) i).foldr
    (fun i g x => deriv (fun t : ℝ => g (x + t • EuclideanSpace.single i 1)) 0) u

/-- **Bernstein-Sato functional equation**: For every nonzero real polynomial
`F ∈ ℝ[x₁, ..., xₙ]`, there exist a nonzero univariate polynomial `b ∈ ℝ[s]`, a differential
order `D : ℕ`, a finite index set `S` of pairs `(γ, β)` with `|β| ≤ D`, and polynomial
coefficients `q(γ, β) ∈ ℝ[s]` such that `D(s, x, ∂ₓ)(F(x)_+^{s+1}) = b(s) F(x)_+^s` pointwise
on `ℝⁿ` for all `s ∈ ℂ` with `Re(s) > D`. -/
theorem bernstein_sato_functional_equation (n : ℕ) (F : MvPolynomial (Fin n) ℝ) (hF : F ≠ 0) :
    ∃ (b : Polynomial ℝ) (D : ℕ) (S : Finset ((Fin n → ℕ) × (Fin n → ℕ)))
      (q : (Fin n → ℕ) × (Fin n → ℕ) → Polynomial ℝ),
      b ≠ 0 ∧
      (∀ p ∈ S, ∑ i, p.2 i ≤ D) ∧
      ∀ (s : ℂ), (D : ℝ) < s.re → ∀ (x : EuclideanSpace ℝ (Fin n)),
        (∑ p ∈ S, Polynomial.aeval s (q p) * (∏ i, (x i : ℂ) ^ p.1 i) *
            multiPartial p.2
              (fun y => if 0 < MvPolynomial.eval (fun i => y i) F
                then ((MvPolynomial.eval (fun i => y i) F : ℝ) : ℂ) ^ (s + 1) else 0) x) =
          Polynomial.aeval s b *
            (if 0 < MvPolynomial.eval (fun i => x i) F
              then ((MvPolynomial.eval (fun i => x i) F : ℝ) : ℂ) ^ s else 0) := by
  sorry

/-- Evaluation of a complex polynomial `P : MvPolynomial (Fin n) ℂ` at a real point `x ∈ ℝⁿ`. -/
noncomputable def evalComplexPoly (n : ℕ) (P : MvPolynomial (Fin n) ℂ) (x : ESpace n) : ℂ :=
  MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) P

/-- The reciprocal `H : ℝⁿ → ℂ` of a complex polynomial `P`: `(P(x))⁻¹` off the real zero locus
and `0` on the real zero locus. -/
noncomputable def recipPoly (n : ℕ) (P : MvPolynomial (Fin n) ℂ) (x : ESpace n) : ℂ :=
  if MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) P = 0 then 0
  else (MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) P)⁻¹

/-- **Weighted-`L¹` integrability for negative powers of complex polynomials**: If `‖P(x)‖^{-β}`
(`β > 0`) is locally integrable on `ℝⁿ`, then `‖P(x)‖^{-β} (1 + ‖x‖²)^{-M}` is globally Lebesgue
integrable on `ℝⁿ` for some `M : ℕ`. -/
theorem integrable_rpow_norm_poly_weight (n : ℕ) (P : MvPolynomial (Fin n) ℂ) {β : ℝ}
    (hβ : 0 < β)
    (hloc : LocallyIntegrable (fun x : ESpace n =>
      if evalComplexPoly n P x = 0 then (0 : ℝ) else ‖evalComplexPoly n P x‖ ^ (-β))) :
    ∃ M : ℕ, Integrable (fun x : ESpace n =>
      (if evalComplexPoly n P x = 0 then (0 : ℝ) else ‖evalComplexPoly n P x‖ ^ (-β)) *
        ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M : ℝ))) := by
  sorry

/-- **Temperedness with absolute convergence on all Schwartz functions**: If `recipPoly n P` is
locally integrable on `ℝⁿ`, then `x ↦ recipPoly n P x * φ x` is globally integrable for every
`φ ∈ 𝓢(ℝⁿ, ℂ)` and `L(φ) = ∫ x, recipPoly n P x * φ x` is continuous and `ℂ`-linear on
`𝓢(ℝⁿ, ℂ)`. -/
theorem mathoverflow_263092_all_schwartz (n : ℕ) (P : MvPolynomial (Fin n) ℂ)
    (hloc : LocallyIntegrable (recipPoly n P)) :
    ∃ L : SchwartzMap (ESpace n) ℂ →L[ℂ] ℂ,
      ∀ φ : SchwartzMap (ESpace n) ℂ,
        Integrable (fun x => recipPoly n P x * φ x) ∧
        L φ = ∫ x, recipPoly n P x * φ x := by
  sorry

/-- **MathOverflow 263092**: For every `n : ℕ` and every complex polynomial
`P : MvPolynomial (Fin n) ℂ`, if `recipPoly n P` is locally integrable on `ℝⁿ`, then the
distribution `φ ↦ ∫ x, recipPoly n P x * φ x` extends from compactly supported Schwartz functions
to a continuous `ℂ`-linear functional on `𝓢(ℝⁿ, ℂ)`. -/
theorem mathoverflow_263092 :
    ∀ (n : ℕ) (P : MvPolynomial (Fin n) ℂ),
      MeasureTheory.LocallyIntegrable (recipPoly n P) →
      ∃ L : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ →L[ℂ] ℂ,
        ∀ φ : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ, HasCompactSupport (⇑φ) →
          L φ = ∫ x, recipPoly n P x * φ x := by
  sorry

end Mathoverflow263092

end
