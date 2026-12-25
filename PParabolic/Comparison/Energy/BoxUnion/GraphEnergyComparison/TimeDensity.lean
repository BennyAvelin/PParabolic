/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
public import PParabolic.Analysis.ConjugateExponent
import PParabolic.Equation.Evolution.PositiveDifferenceTestDensity
import PParabolic.FunctionSpaces.Sobolev.SobolevTruncation
import PParabolic.Existence.Rothe.Variational.GelfandEulerEstimate
import PParabolic.Existence.Rothe.Variational.AffineDerivativeCompactness
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet


@[expose] public section
noncomputable section
open Wiener MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.Resolutivity.Dirichlet

theorem _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.restrict_simple_approx_preserves_convergence {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {q : ℝ≥0∞}
    (f : α → E) (S : Set E) (h0 : (0:E) ∈ S)
    (fn : ℕ → SimpleFunc α E) (hmem : ∀ k, MemLp (fn k) q μ)
    (hfn : ∀ k t, fn k t ∈ S)
    (hlim : Tendsto (fun k => eLpNorm (fun t => fn k t-f t) q μ) atTop (𝓝 0))
    (A : Set α) (hA : MeasurableSet A) (hzero : ∀ᵐ t ∂μ, t ∉ A → f t = 0) :
    ∃ s : ℕ → SimpleFunc α E,
      (∀ k, MemLp (s k) q μ) ∧ (∀ k t, s k t ∈ S) ∧
      (∀ k t, t ∉ A → s k t = 0) ∧
      Tendsto (fun k => eLpNorm (fun t => s k t-f t) q μ) atTop (𝓝 0) := by
  let s := fun k => (fn k).restrict A
  have heq (k : ℕ) : (s k : α → E) = A.indicator (fn k) := SimpleFunc.coe_restrict _ hA
  refine ⟨s,?_,?_,?_,?_⟩
  · intro k
    rw [heq]
    exact (hmem k).indicator hA.nullMeasurableSet
  · intro k t
    rw [heq]
    by_cases ht : t ∈ A
    · rw [indicator_of_mem ht]
      exact hfn k t
    · rw [indicator_of_notMem ht]
      exact h0
  · intro k t ht
    rw [heq,indicator_of_notMem ht]
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => (show (0 : ℝ≥0∞) ≤ _ from bot_le))
    apply Eventually.of_forall
    intro k
    have hd : (fun t => s k t-f t) =ᵐ[μ] A.indicator (fun t => fn k t-f t) := by
      filter_upwards [hzero] with t ht
      rw [heq]
      by_cases hta : t ∈ A
      · rw [indicator_of_mem hta,indicator_of_mem hta]
      · rw [indicator_of_notMem hta,indicator_of_notMem hta,ht hta,sub_self]
    rw [eLpNorm_congr_ae hd]
    exact eLpNorm_indicator_le _ hA.nullMeasurableSet

theorem _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.nonpos_of_compactTime_simple_approximants {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : PParabolic.Exponent) (a b c d : ℝ) (hac : a < c) (hdb : d < b)
    (S : Set X) (L : Lp X p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) →L[ℝ] ℝ)
    (htest : ∀ z ∈ S, ∀ θ : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) θ → HasCompactSupport θ → tsupport θ ⊆ Ioo a b →
      (∀ t, 0 ≤ θ t) → ∀ hm : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => θ t.val • z)
        p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b), L (hm.toLp (fun t => θ t.val • z)) ≤ 0)
    (v : PParabolic.FunctionSpaces.Evolution.Time a b → X) (hv : MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (s : ℕ → SimpleFunc (PParabolic.FunctionSpaces.Evolution.Time a b) X)
    (hs : ∀ k, MemLp (s k) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hsm : ∀ k t, s k t ∈ S)
    (hz : ∀ k t, t.val ∉ Icc c d → s k t = 0)
    (hlim : Tendsto (fun k => eLpNorm (fun t => s k t-v t) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) atTop (𝓝 0)) : L (hv.toLp v) ≤ 0 := by
  have ht := (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
    (fun k => (s k : PParabolic.FunctionSpaces.Evolution.Time a b → X)) hs v hv).mpr hlim
  apply le_of_tendsto (L.continuous.tendsto _ |>.comp ht)
  apply Eventually.of_forall
  intro k
  apply PParabolic.Equation.Internal.Evolution.nonpos_simpleFunc_of_nonpos_indicators_source p L (s k) (hs k)
  intro z hzmem
  by_cases hz0 : z = 0
  · rw [hz0, PParabolic.Equation.Internal.Evolution.indicatorConstLp_zero_source p, map_zero]
  · have hEK : (s k ⁻¹' {z}) ⊆ {t : PParabolic.FunctionSpaces.Evolution.Time a b | t.val ∈ Icc c d} := by
      intro t ht
      by_contra hnot
      exact hz0 (ht.symm.trans (hz k t hnot))
    obtain ⟨t,ht⟩ := SimpleFunc.mem_range.mp hzmem
    have hzsm : z ∈ S := by rw [← ht]; exact hsm k t
    exact PParabolic.Equation.Internal.Evolution.nonpos_indicator_of_nonpos_smooth_time_source p a b c d hac hdb
      (s k ⁻¹' {z}) ((s k).measurableSet_fiber z) hEK L z (htest z hzsm)

theorem _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.nonpos_of_compactTime_exhaustion {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : PParabolic.Exponent) (a b : ℝ) (hab : a < b)
    (S : Set X) (h0 : (0:X) ∈ S)
    (L : Lp X p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) →L[ℝ] ℝ)
    (hcompact : ∀ c d : ℝ, a < c → d < b → ∀ f : PParabolic.FunctionSpaces.Evolution.Time a b → X,
      ∀ hf : MemLp f p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b),
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, f t ∈ S) →
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, t.val ∉ Icc c d → f t = 0) →
      L (hf.toLp f) ≤ 0)
    (v : PParabolic.FunctionSpaces.Evolution.Time a b → X) (hv : MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hpos : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, v t ∈ S) :
    L (hv.toLp v) ≤ 0 := by
  let δ : ℕ → ℝ := fun k => (b-a) * (1 / ((k:ℝ)+1))
  have hδpos (k : ℕ) : 0 < δ k := by
    dsimp [δ]
    positivity
  have hδlim : Tendsto δ atTop (𝓝 0) := by
    simpa only [δ, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (b-a))
  let A (k : ℕ) : Set (PParabolic.FunctionSpaces.Evolution.Time a b) :=
    {t | t.val ∈ Icc (a+δ k) (b-δ k)}
  have hA (k : ℕ) : MeasurableSet (A k) := measurableSet_Icc.preimage measurable_subtype_coe
  let vₖ (k : ℕ) : PParabolic.FunctionSpaces.Evolution.Time a b → X := (A k).indicator v
  have hvm (k : ℕ) : MemLp (vₖ k) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := hv.indicator (hA k).nullMeasurableSet
  have hvpos (k : ℕ) : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, vₖ k t ∈ S := by
    filter_upwards [hpos] with t ht
    by_cases ha : t ∈ A k
    · simpa only [vₖ,indicator_of_mem ha] using ht
    · simpa only [vₖ,indicator_of_notMem ha] using h0
  have hvzero (k : ℕ) : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      t.val ∉ Icc (a+δ k) (b-δ k) → vₖ k t = 0 := by
    filter_upwards with t ht
    have hn : t ∉ A k := ht
    exact indicator_of_notMem hn v
  have hbound (k : ℕ) : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ‖vₖ k t‖ ≤ ‖v t‖ := by
    filter_upwards with t
    by_cases ha : t ∈ A k
    · simp only [vₖ,indicator_of_mem ha,le_refl]
    · simp only [vₖ,indicator_of_notMem ha,norm_zero]
      exact norm_nonneg _
  have hpoint (t : PParabolic.FunctionSpaces.Evolution.Time a b) : Tendsto (fun k => vₖ k t) atTop (𝓝 (v t)) := by
    have hh : 0 < min (t.val-a) (b-t.val) := lt_min (sub_pos.mpr t.property.1) (sub_pos.mpr t.property.2)
    have he := hδlim.eventually_lt_const hh
    apply tendsto_const_nhds.congr'
    filter_upwards [he] with k hk
    have ht : t ∈ A k := by
      change a+δ k ≤ t.val ∧ t.val ≤ b-δ k
      have hka : δ k < t.val-a := lt_of_lt_of_le hk (min_le_left _ _)
      have hkb : δ k < b-t.val := lt_of_lt_of_le hk (min_le_right _ _)
      constructor <;> linarith
    exact (indicator_of_mem ht v).symm
  have hnorm := PParabolic.FunctionSpaces.Internal.SobolevTruncation.tendsto_eLpNorm_sub_zero_of_tendsto_ae_of_dominated
    p.q_ne_zero p.q_lt_top.ne (fun k => (hvm k).aestronglyMeasurable) hv hv hbound (Eventually.of_forall hpoint)
  have hLp := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' vₖ hvm v hv).mpr hnorm
  apply le_of_tendsto (L.continuous.tendsto _ |>.comp hLp)
  apply Eventually.of_forall
  intro k
  apply hcompact (a+δ k) (b-δ k) (by linarith [hδpos k]) (by linarith [hδpos k])
    (vₖ k) (hvm k) (hvpos k) (hvzero k)


end Wiener.Resolutivity.Dirichlet
end
