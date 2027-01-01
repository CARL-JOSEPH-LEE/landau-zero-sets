module
-- Module-system port for Palomar. Original source credits are in NOTICE.

public import Mathlib

@[expose] public section

/-!
An entire function satisfying a monic homogeneous differential equation on a set
with a finite accumulation point is determined by its first q Taylor coefficients
there. The lower coefficients need only be bounded along the punctured set.
-/

open Filter
open scoped Topology ComplexConjugate

namespace LandauJets

noncomputable section

variable {q : ℕ} {S : Set ℂ} {p : ℂ} {a : Fin q → ℂ → ℂ}

/-- A monic differential expression with arbitrary lower coefficients. -/
def equation (a : Fin q → ℂ → ℂ) (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  iteratedDeriv q F z + ∑ j : Fin q, a j z * iteratedDeriv j.val F z

/-- Only values on the punctured set near the accumulation point matter. -/
def BoundedAlong (a : Fin q → ℂ → ℂ) (S : Set ℂ) (p : ℂ) : Prop :=
  ∀ j, IsBoundedUnder (· ≤ ·) (𝓝[S \ {p}] p) (norm ∘ a j)

private theorem divided_limit {f : ℂ → ℂ} {m n : ℕ} (hf : AnalyticAt ℂ f p)
    (hn : analyticOrderAt f p = n) (hm : m ≤ n) :
    ∃ c : ℂ, (c ≠ 0 ↔ n = m) ∧
      Tendsto (fun z => f z / (z-p)^m) (𝓝[≠] p) (𝓝 c) := by
  obtain ⟨g, hg, hg0, he⟩ := hf.analyticOrderAt_eq_natCast.mp hn
  refine ⟨(p-p)^(n-m) * g p, ?_, ?_⟩
  · rcases hm.eq_or_lt with rfl | hlt
    · simp [hg0]
    · simp [zero_pow (show n-m ≠ 0 by omega), hlt.ne']
  · have hc : ContinuousAt (fun z => (z-p)^(n-m) * g z) p :=
      ((continuousAt_id.sub continuousAt_const).pow _).mul hg.continuousAt
    refine (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hzp
    have hne : z-p ≠ 0 := sub_ne_zero.mpr hzp
    have hp : (z-p)^n = (z-p)^m * (z-p)^(n-m) := by
      rw [← pow_add, Nat.add_sub_of_le hm]
    rw [hz, smul_eq_mul, hp, mul_assoc, mul_div_cancel_left₀ _ (pow_ne_zero m hne)]

/-- Uniqueness is local in the equation. No continuity of the coefficients
and no equation at the accumulation point itself are required. -/
theorem eq_zero_of_vanishing_jet (hp : AccPt p (𝓟 S)) (ha : BoundedAlong a S p)
    {F : ℂ → ℂ} (hf : Differentiable ℂ F)
    (heq : ∀ᶠ z in 𝓝[S \ {p}] p, equation a F z = 0)
    (hjet : ∀ j : Fin q, iteratedDeriv j.val F p = 0) : F = 0 := by
  have hA : AnalyticOnNhd ℂ F Set.univ := fun z _ => hf.analyticAt z
  apply hA.eq_of_eventuallyEq (g := fun _ => (0 : ℂ)) (z₀ := p) (by fun_prop)
  apply analyticOrderAt_eq_top.mp
  by_contra hfin
  let n := analyticOrderNatAt F p
  have hn : (n : ℕ∞) = analyticOrderAt F p := Nat.cast_analyticOrderNatAt hfin
  have hqn : q ≤ n := by
    apply ENat.natCast_le_natCast.mp
    rw [hn, natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hf.analyticAt p)]
    exact fun i hi => hjet ⟨i, hi⟩
  have hd (i : ℕ) : AnalyticAt ℂ (iteratedDeriv i F) p := by
    rw [iteratedDeriv_eq_iterate]
    exact (hf.analyticAt p).iterated_deriv i
  have ho (i : ℕ) (hi : i ≤ q) :
      analyticOrderAt (iteratedDeriv i F) p = ↑(n-i) := by
    rw [iteratedDeriv_eq_iterate]
    exact analyticOrderAt_iterated_deriv hn (hi.trans hqn)
  let l := 𝓝[S \ {p}] p
  have : l.NeBot := accPt_principal_iff_nhdsWithin.mp hp
  have hl : l ≤ 𝓝[≠] p := nhdsWithin_mono p fun _ h => h.2
  -- Divide by the lowest power, contributed only by the leading derivative.
  obtain ⟨c, hc, hlead⟩ := divided_limit (hd q) (ho q le_rfl) (le_refl (n-q))
  have hlow (j : Fin q) :
      Tendsto (fun z => a j z * (iteratedDeriv j.val F z / (z-p)^(n-q))) l (𝓝 0) := by
    obtain ⟨b, hb, ht⟩ := divided_limit (hd j.val) (ho j.val j.isLt.le)
      (show n-q ≤ n-j.val by omega)
    have hb0 : b = 0 := by
      by_contra hb'
      have := hb.mp hb'
      omega
    rw [hb0] at ht
    exact (ha j).smul_tendsto_zero (ht.mono_left hl)
  have hsum : Tendsto (fun z => ∑ j : Fin q, a j z *
      (iteratedDeriv j.val F z / (z-p)^(n-q))) l (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ => hlow i)
  have ht : Tendsto (fun _ : ℂ => (0:ℂ)) l (𝓝 (c + 0)) := by
    refine ((hlead.mono_left hl).add hsum).congr' ?_
    filter_upwards [heq] with z hz
    simp only [← mul_div_assoc, ← Finset.sum_div, ← add_div]
    exact div_eq_zero_iff.mpr (Or.inl hz)
  exact (hc.mpr rfl) (by simpa using tendsto_nhds_unique ht tendsto_const_nhds)

/-- The subspace of entire solutions of the equation on the specified set. -/
def solutions (a : Fin q → ℂ → ℂ) (S : Set ℂ) : Submodule ℂ (ℂ → ℂ) := by
  refine { carrier := {F | Differentiable ℂ F ∧ ∀ z ∈ S, equation a F z = 0}
           zero_mem' := ?_, add_mem' := ?_, smul_mem' := ?_ }
  · rintro f g ⟨hf, hfe⟩ ⟨hg, hge⟩
    refine ⟨hf.add hg, fun z hz => ?_⟩
    have hd (i : ℕ) : iteratedDeriv i (f + g) z =
        iteratedDeriv i f z + iteratedDeriv i g z :=
      iteratedDeriv_add hf.contDiff.contDiffAt hg.contDiff.contDiffAt
    simp only [equation, hd, mul_add, Finset.sum_add_distrib]
    rw [add_add_add_comm]
    change equation a f z + equation a g z = 0
    rw [hfe z hz, hge z hz, zero_add]
  · refine ⟨differentiable_const _, fun z _ => ?_⟩
    simp [equation]
  · rintro c f ⟨hf, hfe⟩
    refine ⟨hf.const_smul c, fun z hz => ?_⟩
    simp only [equation, iteratedDeriv_const_smul_field, smul_eq_mul]
    simp_rw [mul_left_comm (a _ _) c]
    rw [← Finset.mul_sum, ← mul_add]
    exact mul_eq_zero_of_right c (hfe z hz)

/-- The first q Taylor coefficients of an entire solution at p. -/
def jet (a : Fin q → ℂ → ℂ) (S : Set ℂ) (p : ℂ) :
    solutions a S →ₗ[ℂ] (Fin q → ℂ) where
  toFun f j := iteratedDeriv j.val f.val p / j.val.factorial
  map_add' f g := by
    funext j
    change iteratedDeriv j.val (f.val + g.val) p / _ = _ + _
    rw [iteratedDeriv_add f.property.1.contDiff.contDiffAt g.property.1.contDiff.contDiffAt]
    rw [add_div]
  map_smul' c f := by
    funext j
    change iteratedDeriv j.val (c • f.val) p / _ = c * _
    rw [iteratedDeriv_const_smul_field, smul_eq_mul, mul_div_assoc]

theorem jet_injective (hp : AccPt p (𝓟 S)) (ha : BoundedAlong a S p) :
    Function.Injective (jet a S p) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro F hF
  apply Subtype.ext
  apply eq_zero_of_vanishing_jet hp ha F.property.1
  · filter_upwards [self_mem_nhdsWithin] with z hz using F.property.2 z hz.1
  · intro j
    have h : iteratedDeriv j.val F.val p / j.val.factorial = (0 : ℂ) := congrFun hF j
    exact (div_eq_zero_iff.mp h).resolve_right (by exact_mod_cast Nat.factorial_ne_zero j.val)

theorem dimension_bound (hp : AccPt p (𝓟 S)) (ha : BoundedAlong a S p) :
    FiniteDimensional ℂ (solutions a S) ∧ Module.finrank ℂ (solutions a S) ≤ q := by
  have hi := jet_injective hp ha
  refine ⟨FiniteDimensional.of_injective _ hi, ?_⟩
  simpa using LinearMap.finrank_le_finrank_of_injective hi

/-- The indexing type can be arbitrary. Finiteness is a conclusion. -/
theorem independent_bound {ι : Type*} {F : ι → ℂ → ℂ} (hp : AccPt p (𝓟 S))
    (ha : BoundedAlong a S p) (hf : ∀ i, Differentiable ℂ (F i))
    (he : ∀ i, ∀ z ∈ S, equation a (F i) z = 0) (hi : LinearIndependent ℂ F) :
    Finite ι ∧ Nat.card ι ≤ q := by
  let G : ι → solutions a S := fun i => ⟨F i, hf i, he i⟩
  have hG : LinearIndependent ℂ G := LinearIndependent.of_comp (solutions a S).subtype hi
  obtain ⟨hfin, hle⟩ := dimension_bound hp ha
  have : Finite ι := hG.finite
  let _ := Fintype.ofFinite ι
  exact ⟨inferInstance, by rw [Nat.card_eq_fintype_card]; exact hG.fintype_card_le_finrank.trans hle⟩

/-- Coefficients for the q-th Landau expression with parameter α. -/
def landauCoeff (q : ℕ) (α : ℂ) (j : Fin q) (z : ℂ) : ℂ :=
  (-α * conj z)^(q-j.val) * (q.choose j.val : ℂ)

theorem landau_bounded (q : ℕ) (α : ℂ) (S : Set ℂ) (p : ℂ) :
    BoundedAlong (landauCoeff q α) S p := by
  intro j
  have hc : Continuous (landauCoeff q α j) := by unfold landauCoeff; fun_prop
  exact (hc.norm.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).isBoundedUnder_le

theorem landau_expansion (q : ℕ) (α : ℂ) (F : ℂ → ℂ) (z : ℂ) :
    equation (landauCoeff q α) F z =
      ∑ j ∈ Finset.range (q+1),
        (-α * conj z)^(q-j) * (q.choose j : ℂ) * iteratedDeriv j F z := by
  rw [Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range]
  simp [equation, landauCoeff, add_comm]

theorem landau_dimension_bound (q : ℕ) (α : ℂ) (hp : AccPt p (𝓟 S)) :
    FiniteDimensional ℂ (solutions (landauCoeff q α) S) ∧
      Module.finrank ℂ (solutions (landauCoeff q α) S) ≤ q :=
  dimension_bound hp (landau_bounded q α S p)

theorem landau_independent_bound {ι : Type*} {F : ι → ℂ → ℂ} (q : ℕ) (α : ℂ)
    (hp : AccPt p (𝓟 S)) (hf : ∀ i, Differentiable ℂ (F i))
    (he : ∀ i, ∀ z ∈ S, (∑ j ∈ Finset.range (q+1),
      (-α * conj z)^(q-j) * (q.choose j : ℂ) * iteratedDeriv j (F i) z) = 0)
    (hi : LinearIndependent ℂ F) : Finite ι ∧ Nat.card ι ≤ q := by
  refine independent_bound hp (landau_bounded q α S p) hf ?_ hi
  intro i z hz
  rw [landau_expansion]
  exact he i z hz

end

end LandauJets
