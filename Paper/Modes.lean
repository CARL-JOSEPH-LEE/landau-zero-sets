module
-- Module-system port for Palomar. Original source credits are in NOTICE.

public import Conjectures.PaperProblems.LandauCommonZeroRigidity.LDPoly.Poly

@[expose] public section

/-! A simultaneous mode test for sets meeting each of finitely many
concentric circles infinitely often. The test allows gaps of any length. -/

open LDPoly ConfluentJet
open scoped ComplexConjugate

namespace LandauModes

variable {q : ℕ} {α c : ℂ} {R : Finset ℝ} {S : Set ℂ} {F : ℂ → ℂ}

theorem criterion (hF : Differentiable ℂ F) (hr : ∀ r ∈ R, 0 < r)
    (hS : S ⊆ ⋃ r ∈ R, Metric.sphere c r)
    (hI : ∀ r ∈ R, (S ∩ Metric.sphere c r).Infinite)
    (K : Finset ℕ) (hK : ∀ k, k ∈ K ↔ ∀ r ∈ R, multiplier q k (α * (r : ℂ)^2) = 0) :
    (∀ z ∈ S, (magnetic α q F z).eval (conj z) = 0) ↔
      ∃ a : ℕ → ℂ, centered α c F = synthesis K a := by
  constructor
  · intro hz
    refine ⟨_, entire_eq_synthesis (centered_entire hF α c) ?_⟩
    intro k hk
    refine (hK k).mpr fun r h => ?_
    exact jet_filter hF (hI r h) Set.inter_subset_right (fun z h' => hz z h'.1) k hk
  · rintro ⟨a, ha⟩ z hz
    obtain ⟨r, hr'⟩ := Set.mem_iUnion.mp (hS hz)
    obtain ⟨h, he⟩ := Set.mem_iUnion.mp hr'
    have hnorm : ‖z-c‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using he
    have hne : z-c ≠ 0 := norm_pos_iff.mp (hnorm.symm ▸ hr r h)
    apply (centered_diagonal_iff hF _ _ _ _).mp
    rw [ha, magnetic_synthesis]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hpow := magnetic_power q k α (z-c)
    rw [hnorm, (hK k).mp hk r h, zero_mul] at hpow
    rw [(mul_eq_zero.mp hpow).resolve_left (pow_ne_zero _ hne), mul_zero]

/-- Explicit factors for three second-level modes. -/
theorem second_level (t : ℂ) :
    multiplier 2 1 t = t * (t-2) ∧
    multiplier 2 4 t = (t-2) * (t-6) ∧
    multiplier 2 2 t = (t-2)^2 - 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [multiplier, Finset.sum_range_succ, Nat.choose, Nat.descFactorial] <;> ring

end LandauModes
