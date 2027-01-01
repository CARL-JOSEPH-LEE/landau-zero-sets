module

public import Mathlib
public import Conjectures.PaperProblems.LandauCommonZeroRigidity
public import Paper.Restriction

@[expose] public section

namespace Registry

open MeasureTheory
open scoped Classical ComplexConjugate

/-- The Gaussian-weighted Landau expression, with the highest derivative separated. -/
noncomputable def wave (q : ℕ) (α : ℝ) (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  (Real.exp (-α*‖z‖^2/2) : ℂ) * (iteratedDeriv q F z +
    ∑ j : Fin q, ((-(α : ℂ) * conj z)^(q-j.val) * (q.choose j.val : ℂ)) *
      iteratedDeriv j.val F z)

/-- An accumulation point of the common zeros forces concentric circles
and finitely many isolated points. After translation and a gauge factor,
all the inputs are polynomials. -/
theorem circle_rigidity :
    ∀ (q n : ℕ) (α : ℝ) (F : Fin n → ℂ → ℂ),
    0 < n → 0 < α → LinearIndependent ℂ F →
    (∀ i, Differentiable ℂ (F i)) →
    (∃ i, MeasureTheory.Integrable (fun z : ℂ => ‖F i z‖^2 * Real.exp (-α*‖z‖^2))) →
    let Z : Set ℂ := {z | ∀ i,
      (∑ j ∈ Finset.range (q+1), (-(α : ℂ) * starRingEnd ℂ z)^(q-j) *
        (q.choose j : ℂ) * iteratedDeriv j (F i) z) = 0}
    (∃ p : ℂ, AccPt p (Filter.principal Z)) →
    ∃ c : ℂ, ∃ R : Finset ℝ, R.Nonempty ∧ (∀ t ∈ R, 0 < t) ∧ n + R.card ≤ q+1 ∧
      (∃ T : Set ℂ, T.Finite ∧ Disjoint T (⋃ t ∈ R, Metric.sphere c t) ∧
        Z = (⋃ t ∈ R, Metric.sphere c t) ∪ T) ∧
      ∀ i, ∃ P : Polynomial ℂ, P ≠ 0 ∧ ∀ z : ℂ,
        F i (c+z) = Complex.exp (α * starRingEnd ℂ c * z) * P.eval z := Conjectures.PaperProblems.LandauCommonZeroRigidity

/-- The restriction form on an injective model of entire functions has a kernel of dimension at most the level. -/
theorem finite_kernel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {J : E →ₗ[ℂ] (ℂ → ℂ)} {T : E →ₗ[ℂ] E} {q : ℕ} {α : ℝ} {μ : Measure ℂ}
    [IsFiniteMeasure μ] [NullSingletonClass μ] (hμ : μ ≠ 0)
    (hK : IsCompact μ.support) (hj : Function.Injective J)
    (hf : ∀ x, Differentiable ℂ (J x))
    (ht : ∀ x y, inner ℂ y (T x) = ∫ z, inner ℂ (wave q α (J y) z) (wave q α (J x) z) ∂μ) :
    FiniteDimensional ℂ (LinearMap.ker T) ∧ Module.finrank ℂ (LinearMap.ker T) ≤ q := by
  exact LandauRestriction.dimension (T := T) (J := J) (q := q) (α := α) hμ hK hj hf ht

end Registry
