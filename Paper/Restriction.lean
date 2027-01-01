module
-- Module-system port for Palomar. Original source credits are in NOTICE.

public import Paper.Bound
public import Conjectures.PaperProblems.LandauCommonZeroRigidity

@[expose] public section

/-!
# Positive restriction of a Landau level

We take the entire-function realization and the polarized form of the
compression as inputs. See Behrndt, Holzmann, Lotoreichik and Raikov,
J. Spectr. Theory 12 (2022), (2.11), (2.12), (2.16) and §4.
The measure includes the nonnegative density.
-/

namespace LandauRestriction

open Filter MeasureTheory LandauJets
open scoped Topology

noncomputable section

def wave (q : ℕ) (α : ℝ) (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  (Real.exp (-α*‖z‖^2/2) : ℂ) * equation (landauCoeff q α) F z

variable {q : ℕ} {α : ℝ} {μ : Measure ℂ}

theorem continuous_wave {F : ℂ → ℂ} (hf : Differentiable ℂ F) :
    Continuous (wave q α F) := by
  have hd (j : ℕ) : Continuous (iteratedDeriv j F) :=
    (hf.contDiff.differentiable_iteratedDeriv' j).continuous
  unfold wave equation landauCoeff
  fun_prop

theorem support_accPt [NullSingletonClass μ] {p : ℂ} (hp : p ∈ μ.support) :
    AccPt p (𝓟 μ.support) := by
  rw [accPt_principal_iff_nhdsWithin, ← mem_closure_iff_nhdsWithin_neBot]
  refine Measure.support_subset_of_isClosed isClosed_closure ?_ hp
  filter_upwards [Measure.support_mem_ae (μ := μ), μ.ae_ne p] with z hz hne
  exact subset_closure ⟨hz, hne⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {J : E →ₗ[ℂ] (ℂ → ℂ)} {T : E →ₗ[ℂ] E}

/-- The inner product is linear in its second variable. -/
def Restricts (T : E →ₗ[ℂ] E) (J : E →ₗ[ℂ] (ℂ → ℂ))
    (q : ℕ) (α : ℝ) (μ : Measure ℂ) : Prop :=
  ∀ x y, inner ℂ y (T x) = ∫ z, inner ℂ (wave q α (J y) z) (wave q α (J x) z) ∂μ

theorem ker_iff [IsFiniteMeasure μ] (hK : IsCompact μ.support)
    (hf : ∀ x, Differentiable ℂ (J x)) (ht : Restricts T J q α μ) (x : E) :
    x ∈ LinearMap.ker T ↔ ∀ z ∈ μ.support, equation (landauCoeff q α) (J x) z = 0 := by
  have hc : Continuous (wave q α (J x)) := continuous_wave (hf x)
  have hz (z : ℂ) : wave q α (J x) z = 0 ↔ equation (landauCoeff q α) (J x) z = 0 := by
    simp [wave]
  rw [LinearMap.mem_ker]
  constructor
  · intro hx
    have hi : Integrable (fun z => ‖wave q α (J x) z‖^2) μ := by
      have h : IntegrableOn (fun z => ‖wave q α (J x) z‖^2) μ.support μ :=
        (hc.norm.pow 2).continuousOn.integrableOn_compact hK
      have hs : ∀ᵐ z ∂μ, z ∈ μ.support := Measure.support_mem_ae (μ := μ)
      rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hs] at h
    have hh := ht x x
    simp_rw [hx, inner_zero_right, inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow] at hh
    rw [integral_complex_ofReal, eq_comm, Complex.ofReal_eq_zero] at hh
    have ha := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hi).mp hh
    intro z h
    apply (hz z).mp
    refine Measure.support_subset_of_isClosed (isClosed_eq hc continuous_const) ?_ h
    filter_upwards [ha] with w hw
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hw)
  · intro h
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [ht x (T x)]
    apply integral_eq_zero_of_ae
    filter_upwards [Measure.support_mem_ae (μ := μ)] with z hmem
    simp [(hz z).mpr (h z hmem)]

theorem dimension [IsFiniteMeasure μ] [NullSingletonClass μ] (hμ : μ ≠ 0)
    (hK : IsCompact μ.support) (hj : Function.Injective J)
    (hf : ∀ x, Differentiable ℂ (J x)) (ht : Restricts T J q α μ) :
    FiniteDimensional ℂ (LinearMap.ker T) ∧ Module.finrank ℂ (LinearMap.ker T) ≤ q := by
  obtain ⟨p, hp⟩ := Measure.nonempty_support hμ
  obtain ⟨hfin, hle⟩ := landau_dimension_bound q α (support_accPt hp)
  let e : LinearMap.ker T →ₗ[ℂ] solutions (landauCoeff q α) μ.support :=
    (J.comp (LinearMap.ker T).subtype).codRestrict _ fun x =>
      ⟨hf x, (ker_iff hK hf ht x).mp x.property⟩
  have inj : Function.Injective e := fun _ _ h => Subtype.ext (hj (congrArg Subtype.val h))
  exact ⟨FiniteDimensional.of_injective e inj,
    (LinearMap.finrank_le_finrank_of_injective inj).trans hle⟩

/-- No isolated exceptional point can occur in the support. -/
theorem circles [IsFiniteMeasure μ] [NullSingletonClass μ] (hμ : μ ≠ 0)
    (hK : IsCompact μ.support) (hα : 0 < α) (hj : Function.Injective J)
    (hf : ∀ x, Differentiable ℂ (J x))
    (hi : ∀ x, Integrable (fun z : ℂ => ‖J x z‖^2 * Real.exp (-α*‖z‖^2)))
    (ht : Restricts T J q α μ) (hn : 0 < Module.finrank ℂ (LinearMap.ker T)) :
    ∃ c : ℂ, ∃ R : Finset ℝ, R.Nonempty ∧ (∀ t ∈ R, 0 < t) ∧
      Module.finrank ℂ (LinearMap.ker T) + R.card ≤ q+1 ∧
      μ.support ⊆ ⋃ t ∈ R, Metric.sphere c t := by
  let _ := (dimension hμ hK hj hf ht).1
  let b := Module.finBasis ℂ (LinearMap.ker T)
  let e := J.comp (LinearMap.ker T).subtype
  have inj : Function.Injective e := hj.comp Subtype.val_injective
  have hl := b.linearIndependent.map' e (LinearMap.ker_eq_bot.mpr inj)
  let F := e ∘ b
  let Z : Set ℂ := {z | ∀ i,
    (∑ j ∈ Finset.range (q+1), (-(α : ℂ) * starRingEnd ℂ z)^(q-j) *
      (q.choose j : ℂ) * iteratedDeriv j (F i) z) = 0}
  have hZ : μ.support ⊆ Z := by
    intro z hz i
    rw [← landau_expansion]
    exact (ker_iff hK hf ht (b i)).mp (b i).property z hz
  obtain ⟨p, hp⟩ := Measure.nonempty_support hμ
  have ha : AccPt p (𝓟 Z) := (support_accPt hp).mono (principal_mono.mpr hZ)
  obtain ⟨c, R, hR, hr, hb, ⟨D, hD, _, hd⟩, _⟩ :=
    Conjectures.PaperProblems.LandauCommonZeroRigidity q _ α F hn hα hl
      (fun i => hf (b i)) ⟨⟨0, hn⟩, hi (b ⟨0, hn⟩)⟩ ⟨p, ha⟩
  refine ⟨c, R, hR, hr, hb, Measure.support_subset_of_isClosed
    (Set.Finite.isClosed_biUnion R.finite_toSet (fun _ _ => Metric.isClosed_sphere)) ?_⟩
  have hd' : ∀ᵐ z ∂μ, z ∉ D := ae_iff.mpr (by simpa using hD.measure_zero μ)
  filter_upwards [Measure.support_mem_ae (μ := μ), hd'] with z hz hnot
  have hw := hZ hz
  rw [show Z = _ from hd] at hw
  exact hw.resolve_right hnot

end
end LandauRestriction
