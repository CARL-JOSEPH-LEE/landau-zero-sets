module
-- Module-system port for Palomar. Original source credits are in NOTICE.

public import Paper.Restriction

@[expose] public section

/-! Common zeros in the pointwise realization of the free level.
Only the direction from pointwise independence to independence of the
entire inputs is needed. This does not require defining the Hamiltonian. -/

namespace LandauRestriction

open Filter MeasureTheory LandauJets

noncomputable section

/-- The Gaussian-weighted differential expression is linear on entire functions.
An empty set of conditions leaves the full space of entire inputs. -/
def realize (q : ℕ) (α : ℝ) :
    solutions (landauCoeff q α) ∅ →ₗ[ℂ] (ℂ → ℂ) where
  toFun F := wave q α F.val
  map_add' F G := by
    funext z
    change wave q α (F.val + G.val) z = wave q α F.val z + wave q α G.val z
    have hd (i : ℕ) : iteratedDeriv i (F.val + G.val) z =
        iteratedDeriv i F.val z + iteratedDeriv i G.val z :=
      iteratedDeriv_add F.property.1.contDiff.contDiffAt G.property.1.contDiff.contDiffAt
    simp only [wave, equation, hd, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' c F := by
    funext z
    change wave q α (c • F.val) z = c * wave q α F.val z
    simp only [wave, equation, iteratedDeriv_const_smul_field, smul_eq_mul]
    simp_rw [mul_left_comm (landauCoeff _ _ _ _) c]
    rw [← Finset.mul_sum, ← mul_add, mul_left_comm]

/-- Common zeros of independent states written in the entire-function
representation (4) of the article. -/
theorem common_zeros {q n : ℕ} {α : ℝ} (hn : 0 < n) (hα : 0 < α)
    {u : Fin n → ℂ → ℂ} (hu : LinearIndependent ℂ u)
    (hs : ∀ i, ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      Integrable (fun z => ‖F z‖^2 * Real.exp (-α*‖z‖^2)) ∧ u i = wave q α F)
    (hp : ∃ p, AccPt p (𝓟 {z | ∀ i, u i z = 0})) :
    ∃ c : ℂ, ∃ R : Finset ℝ, R.Nonempty ∧ (∀ r ∈ R, 0 < r) ∧ n + R.card ≤ q+1 ∧
      ∃ T : Set ℂ, T.Finite ∧ Disjoint T (⋃ r ∈ R, Metric.sphere c r) ∧
        {z | ∀ i, u i z = 0} = (⋃ r ∈ R, Metric.sphere c r) ∪ T := by
  choose F hf hi he using hs
  let S := solutions (landauCoeff q α) ∅
  let v : Fin n → S := fun i => ⟨F i, hf i, fun _ h => False.elim h⟩
  have hw : u = (realize q α) ∘ v := funext he
  have hv : LinearIndependent ℂ v := LinearIndependent.of_comp (realize q α) (hw ▸ hu)
  have hl : LinearIndependent ℂ F :=
    hv.map' S.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have hZ : {z | ∀ i, u i z = 0} = {z : ℂ | ∀ i,
      (∑ j ∈ Finset.range (q+1), (-(α : ℂ) * starRingEnd ℂ z)^(q-j) *
        (q.choose j : ℂ) * iteratedDeriv j (F i) z) = 0} := by
    ext z
    simp [he, wave, landau_expansion]
  rw [hZ] at hp ⊢
  obtain ⟨c, R, hR, hr, hcard, h, _⟩ :=
    Conjectures.PaperProblems.LandauCommonZeroRigidity q n α F hn hα hl hf
      ⟨⟨0, hn⟩, hi _⟩ hp
  exact ⟨c, R, hR, hr, hcard, h⟩

end
end LandauRestriction
