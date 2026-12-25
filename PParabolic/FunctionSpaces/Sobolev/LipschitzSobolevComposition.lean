/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.SmoothCompactCutoff
public import PParabolic.FunctionSpaces.Sobolev.SobolevTruncation
public import Mathlib.MeasureTheory.Measure.Regular
public import PParabolic.FunctionSpaces.Sobolev.Nonlinear.Composition
public import PParabolic.FunctionSpaces.Sobolev.WeakGradientClosure
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Analysis.BoundedVariation
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import PParabolic.FunctionSpaces.Sobolev.Truncation.LocalCompactSupport
public import PParabolic.FunctionSpaces.Sobolev.ZeroTraceTruncation
public import PParabolic.Analysis.LipschitzBoundary
public import PParabolic.FunctionSpaces.Sobolev.Nonlinear.Continuity
public import PParabolic.FunctionSpaces.Sobolev.SupportedSmoothClasses
public import PParabolic.FunctionSpaces.Sobolev.LpCoordinates
namespace Wiener
end Wiener

public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace Wiener
 theorem _root_.PParabolic.FunctionSpaces.Internal.exists_small_primitive_of_compact_null
    (K : Set ℝ) (hK : IsCompact K) (hnull : volume K = 0)
    (V : Set ℝ) (hV : IsOpen V) (hKV : K ⊆ V)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ H : ℝ → ℝ, ContDiff ℝ 1 H ∧ H 0 = 0 ∧
      (∀ t, |H t| < ε) ∧ (∀ t, deriv H t ∈ Icc 0 1) ∧
      (∀ t ∈ K, deriv H t = 1) ∧ (∀ t ∉ V, deriv H t = 0) := by
  obtain ⟨U, hKU, hU, hmU⟩ := K.exists_isOpen_lt_of_lt
    (μ := volume) (ENNReal.ofReal ε) (by rw [hnull]; exact ENNReal.ofReal_pos.mpr hε)
  obtain ⟨χ, hχ, hcχ, hsχ, hχ01, hχ1⟩ := PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hK (hU.inter hV) (fun t ht => ⟨hKU ht, hKV ht⟩)
  have hχint : Integrable χ volume := hχ.continuous.integrable_of_hasCompactSupport hcχ
  have htotal : (∫ t, χ t) < ε := by
    apply (ENNReal.ofReal_lt_ofReal_iff hε).mp
    apply lt_of_le_of_lt (integral_le_measure (s := U)
      (fun t _ => (hχ01 t).2) (fun t ht => ?_)) hmU
    rw [image_eq_zero_of_notMem_tsupport (fun hx => ht (hsχ hx).1)]
  let H : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, χ s
  have hd (t : ℝ) : HasDerivAt H (χ t) t :=
    intervalIntegral.integral_hasDerivAt_right (hχ.continuous.intervalIntegrable 0 t)
      (hχ.continuous.stronglyMeasurableAtFilter _ _) hχ.continuous.continuousAt
  have he : deriv H = χ := funext fun t => (hd t).deriv
  refine ⟨H, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [contDiff_one_iff_deriv]
    exact ⟨fun t => (hd t).differentiableAt, by rw [he]; exact hχ.continuous⟩
  · exact intervalIntegral.integral_same
  · intro t
    have hbound : |H t| ≤ ∫ s, χ s := by
      calc
        |H t| ≤ ∫ s in Set.uIoc (0 : ℝ) t, ‖χ s‖ :=
          by simpa only [H, Real.norm_eq_abs] using
            (intervalIntegral.norm_integral_le_integral_norm_uIoc (f := χ) (a := 0) (b := t) (μ := volume))
        _ = ∫ s in Set.uIoc (0 : ℝ) t, χ s := by
          congr 1
          funext s
          exact Real.norm_of_nonneg (hχ01 s).1
        _ ≤ ∫ s, χ s := setIntegral_le_integral hχint
          (Eventually.of_forall fun s => (hχ01 s).1)
    exact hbound.trans_lt htotal
  · intro t
    rw [he]
    exact hχ01 t
  · intro t ht
    rw [he]
    exact subset_of_mem_nhdsSet hχ1 ht
  · intro t ht
    rw [he]
    exact image_eq_zero_of_notMem_tsupport (fun hx => ht (hsχ hx).2)
 theorem _root_.PParabolic.FunctionSpaces.Internal.sobolev_gradient_zero_on_compact_null
    {n : ℕ} (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (p : PParabolic.Exponent) (u : PParabolic.FunctionSpaces.W1pFunction D p.q)
    (K : Set ℝ) (hK : IsCompact K) (hnull : volume K = 0) :
    ∀ᵐ x ∂volume.restrict D, u x ∈ K → u.grad x = 0 := by
  classical
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let δ : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hδpos (k : ℕ) : 0 < δ k := by dsimp [δ]; positivity
  have hδle (k : ℕ) : δ k ≤ 1 := by
    dsimp [δ]
    exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg k))
  have hδlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose H hH hH0 hHsmall hHbound hHK hHoff using
    (fun k => PParabolic.FunctionSpaces.Internal.exists_small_primitive_of_compact_null K hK hnull
      (Metric.thickening (δ k) K) Metric.isOpen_thickening
      (Metric.self_subset_thickening (hδpos k) K) (δ k) (hδpos k))
  have hHlim (t : ℝ) : Tendsto (fun k => H k t) atTop (𝓝 0) := by
    have hlower : Tendsto (fun k => -δ k) atTop (𝓝 0) := by
      simpa only [neg_zero] using hδlim.neg
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlower hδlim
    · intro k
      exact (abs_lt.mp (hHsmall k t)).1.le
    · intro k
      exact (abs_lt.mp (hHsmall k t)).2.le
  have hdlim (t : ℝ) : Tendsto (fun k => deriv (H k) t) atTop
      (𝓝 (if t ∈ K then (1 : ℝ) else 0)) := by
    by_cases ht : t ∈ K
    · simpa only [ht, ite_true, hHK _ t ht] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
    · rw [if_neg ht]
      apply tendsto_const_nhds.congr'
      filter_upwards [hδlim.eventually (Metric.eventually_notMem_thickening_of_infEDist_pos
        (E := K) (x := t) (by simpa only [hK.isClosed.closure_eq] using ht))] with k hk
      exact (hHoff k t hk).symm
  let g : PParabolic.Space n → PParabolic.Space n := fun x i => if u x ∈ K then u.grad x i else 0
  have hgm (i : Fin n) : MemLp (fun x => g x i) p.q (volume.restrict D) := by
    apply MemLp.of_le (u.gradMemLp i)
    · exact (u.gradMemLp i).aestronglyMeasurable.indicator₀
        (u.memLp.aestronglyMeasurable.aemeasurable.nullMeasurableSet_preimage hK.measurableSet)
    · filter_upwards with x
      dsimp only [g]
      split
      · exact le_refl _
      · simpa only [norm_zero] using norm_nonneg (u.grad x i)
  have hfm (k : ℕ) : MemLp (fun x => H k (u x)) p.q (volume.restrict D) :=
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.memLp_comp u.memLp (hH k)
      (fun t => by rw [abs_of_nonneg (hHbound k t).1]; exact (hHbound k t).2)
  have hgnm (k : ℕ) (i : Fin n) :
      MemLp (fun x => deriv (H k) (u x) * u.grad x i) p.q (volume.restrict D) :=
    PParabolic.FunctionSpaces.Internal.memLp_deriv_smul_of_global_deriv_bound u.memLp.aestronglyMeasurable (u.gradMemLp i) (hH k)
      (fun t => by rw [abs_of_nonneg (hHbound k t).1]; exact (hHbound k t).2)
  have hvlim : Tendsto (fun k => eLpNorm (fun x => H k (u x) - 0)
      p.q (volume.restrict D)) atTop (𝓝 0) := by
    apply PParabolic.FunctionSpaces.Internal.SobolevTruncation.tendsto_eLpNorm_sub_zero_of_tendsto_ae_of_dominated
      (ENNReal.ofReal_pos.mpr p.pos).ne' ENNReal.ofReal_ne_top (fun k => (hfm k).aestronglyMeasurable) MemLp.zero
      (memLp_const (1 : ℝ))
    · intro k
      filter_upwards with x
      simpa only [Real.norm_eq_abs, abs_one] using (hHsmall k (u x)).le.trans (hδle k)
    · exact Eventually.of_forall fun x => hHlim (u x)
  have hglim (i : Fin n) : Tendsto (fun k => eLpNorm
      (fun x => deriv (H k) (u x) * u.grad x i - g x i)
      p.q (volume.restrict D)) atTop (𝓝 0) := by
    apply PParabolic.FunctionSpaces.Internal.SobolevTruncation.tendsto_eLpNorm_sub_zero_of_tendsto_ae_of_dominated
      (ENNReal.ofReal_pos.mpr p.pos).ne' ENNReal.ofReal_ne_top (fun k => (hgnm k i).aestronglyMeasurable) (hgm i) (u.gradMemLp i)
    · intro k
      filter_upwards with x
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hHbound k (u x)).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hHbound k (u x)).2
    · filter_upwards with x
      have ht := (hdlim (u x)).mul_const (u.grad x i)
      simpa only [g, ite_mul, one_mul, zero_mul] using ht
  have hw : PParabolic.FunctionSpaces.HasWeakGradientOn D (fun _ => (0 : ℝ)) g :=
    PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.of_tendsto_eLpNorm p MemLp.zero hgm hfm hgnm
      (fun k => PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.local_weakGradient_comp p hD hb u (hH k)
        (fun t => by rw [abs_of_nonneg (hHbound k t).1]; exact (hHbound k t).2)) hvlim hglim
  have hw0 : PParabolic.FunctionSpaces.HasWeakGradientOn D (fun _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) := by
    intro i φ hφ hc hs
    simp only [zero_mul, integral_zero, neg_zero]
  have he := PParabolic.FunctionSpaces.Internal.weakGradient_eq_ae_of_memLp p hD hgm (fun _ => MemLp.zero) hw hw0
  filter_upwards [Filter.eventually_all.mpr he] with x hx hxK
  funext i
  simpa only [g, hxK, ite_true, Pi.zero_apply] using hx i
 theorem _root_.PParabolic.FunctionSpaces.Internal.sobolev_gradient_zero_on_null_preimage
    {n : ℕ} (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (p : PParabolic.Exponent) (u : PParabolic.FunctionSpaces.W1pFunction D p.q)
    (S : Set ℝ) (hnull : volume S = 0) :
    ∀ᵐ x ∂volume.restrict D, u x ∈ S → u.grad x = 0 := by
  let μ := volume.restrict D
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let E : Set (PParabolic.Space n) := {x | u.grad x ≠ 0}
  let ν : Measure ℝ := (μ.restrict E).map u.toFun
  let : IsFiniteMeasure ν := Measure.isFiniteMeasure_map (μ.restrict E) u.toFun
  have hm : AEMeasurable u.toFun (μ.restrict E) :=
    (u.memLp.aestronglyMeasurable.mono_measure Measure.restrict_le_self).aemeasurable
  let T := toMeasurable volume S
  have hT : MeasurableSet T := measurableSet_toMeasurable volume S
  have hTnull : volume T = 0 := by rw [measure_toMeasurable, hnull]
  have hcompact (K : Set ℝ) (hKT : K ⊆ T) (hK : IsCompact K) : ν K = 0 := by
    have hKnull : volume K = 0 := measure_mono_null hKT hTnull
    have hz := PParabolic.FunctionSpaces.Internal.sobolev_gradient_zero_on_compact_null D hD hb p u K hK hKnull
    change (μ.restrict E).map u.toFun K = 0
    rw [Measure.map_apply_of_aemeasurable hm hK.measurableSet,
      Measure.restrict_apply₀ (hm.nullMeasurableSet_preimage hK.measurableSet)]
    change μ {x | u x ∈ K ∧ u.grad x ≠ 0} = 0
    simpa only [ae_iff, Classical.not_imp] using hz
  have hν : ν T = 0 := by
    rw [hT.measure_eq_iSup_isCompact ν]
    apply le_antisymm
    · exact iSup_le fun K => iSup_le fun hKT => iSup_le fun hK => (hcompact K hKT hK).le
    · exact bot_le
  have hz : μ {x | u x ∈ T ∧ u.grad x ≠ 0} = 0 := by
    have ht : (μ.restrict E) (u.toFun ⁻¹' T) = 0 := by
      rw [← Measure.map_apply_of_aemeasurable hm hT]
      exact hν
    rw [Measure.restrict_apply₀ (hm.nullMeasurableSet_preimage hT)] at ht
    exact ht
  have ha : ∀ᵐ x ∂μ, u x ∈ T → u.grad x = 0 := by
    simpa only [ae_iff, Classical.not_imp] using hz
  filter_upwards [ha] with x hx hxS
  exact hx (subset_toMeasurable volume S hxS)
 theorem _root_.PParabolic.FunctionSpaces.Internal.sobolev_gradient_zero_where_not_differentiable
    {n : ℕ} (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (p : PParabolic.Exponent) (u : PParabolic.FunctionSpaces.W1pFunction D p.q)
    (F : ℝ → ℝ) (L : ℝ≥0) (hF : LipschitzWith L F) :
    ∀ᵐ x ∂volume.restrict D, ¬DifferentiableAt ℝ F (u x) → u.grad x = 0 := by
  exact PParabolic.FunctionSpaces.Internal.sobolev_gradient_zero_on_null_preimage D hD hb p u
    {t | ¬DifferentiableAt ℝ F t} (ae_iff.mp hF.ae_differentiableAt_real)

 theorem _root_.PParabolic.FunctionSpaces.Internal.memLp_lipschitz_sobolev_value
    {n : ℕ} (D : Set (PParabolic.Space n)) (hb : Bornology.IsBounded D)
    (p : PParabolic.Exponent) (u : PParabolic.FunctionSpaces.W1pFunction D p.q)
    (F : ℝ → ℝ) (L : ℝ≥0) (hF : LipschitzWith L F) :
    MemLp (F ∘ u.toFun) p.q (volume.restrict D) := by
  let : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  apply ((u.memLp.norm.const_mul (L : ℝ)).add (memLp_const ‖F 0‖)).mono'
    (hF.continuous.comp_aestronglyMeasurable u.memLp.aestronglyMeasurable)
  filter_upwards with x
  calc
    ‖F (u x)‖ = ‖F (u x) - F 0 + F 0‖ := by rw [sub_add_cancel]
    _ ≤ ‖F (u x) - F 0‖ + ‖F 0‖ := norm_add_le _ _
    _ ≤ (L : ℝ) * ‖u x‖ + ‖F 0‖ :=
      add_le_add (by simpa only [sub_zero] using hF.norm_sub_le (u x) 0) (le_refl _)

 theorem _root_.PParabolic.FunctionSpaces.Internal.memLp_lipschitz_sobolev_candidate_gradient
    {n : ℕ} {D : Set (PParabolic.Space n)} (p : PParabolic.Exponent) (u : PParabolic.FunctionSpaces.W1pFunction D p.q)
    (F : ℝ → ℝ) (L : ℝ≥0) (hF : LipschitzWith L F) (i : Fin n) :
    MemLp (fun x => deriv F (u x) * u.grad x i) p.q (volume.restrict D) := by
  have hm := ((measurable_deriv F).comp_aemeasurable
    u.memLp.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  apply ((u.gradMemLp i).norm.const_mul (L : ℝ)).mono' (hm.mul (u.gradMemLp i).aestronglyMeasurable)
  filter_upwards with x
  change ‖deriv F (u x) * u.grad x i‖ ≤ (L : ℝ) * ‖u.grad x i‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_deriv_le_of_lipschitz hF) (norm_nonneg _)

 theorem _root_.PParabolic.FunctionSpaces.Internal.exists_lipschitz_c1_approx (F : ℝ → ℝ) (L : ℝ≥0) (hF : LipschitzWith L F) :
    ∃ G : ℕ → ℝ → ℝ,
      (∀ k, ContDiff ℝ 1 (G k)) ∧ (∀ k, G k 0 = 0) ∧
      (∀ k, LipschitzWith L (G k)) ∧
      (∀ t, Tendsto (fun k => G k t) atTop (𝓝 (F t - F 0))) ∧
      (∀ t, DifferentiableAt ℝ F t →
        Tendsto (fun k => deriv (G k) t) atTop (𝓝 (deriv F t))) := by
  let P : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, F s
  have hP (t : ℝ) : HasDerivAt P (F t) t :=
    intervalIntegral.integral_hasDerivAt_right (hF.continuous.intervalIntegrable 0 t)
      (hF.continuous.stronglyMeasurableAtFilter _ _) hF.continuous.continuousAt
  let δ : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hδpos (k : ℕ) : 0 < δ k := by dsimp [δ]; positivity
  have hδlim : Tendsto δ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall hδpos⟩
  let A : ℕ → ℝ → ℝ := fun k t => (P (t + δ k) - P t) / δ k
  let G : ℕ → ℝ → ℝ := fun k t => A k t - A k 0
  have hd (k : ℕ) (t : ℝ) :
      HasDerivAt (G k) ((F (t + δ k) - F t) / δ k) t := by
    have ha := (((hP (t + δ k)).comp t ((hasDerivAt_id t).add_const (δ k))).sub
      (hP t)).div_const (δ k)
    simpa only [G, A, Function.comp_apply, Pi.sub_apply, id_eq, mul_one] using ha.sub_const (A k 0)
  have he (k : ℕ) (t : ℝ) : deriv (G k) t = (F (t + δ k) - F t) / δ k :=
    (hd k t).deriv
  have hG (k : ℕ) : ContDiff ℝ 1 (G k) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t => (hd k t).differentiableAt, ?_⟩
    rw [show deriv (G k) = (fun t => (F (t + δ k) - F t) / δ k) from funext (he k)]
    exact ((hF.continuous.comp (continuous_id.add continuous_const)).sub hF.continuous).div_const _
  have hbound (k : ℕ) (t : ℝ) : |deriv (G k) t| ≤ (L : ℝ) := by
    rw [he, abs_div, abs_of_pos (hδpos k)]
    apply (div_le_iff₀ (hδpos k)).mpr
    have hl := hF.norm_sub_le (t + δ k) t
    simpa only [Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos (hδpos k)] using hl
  have halim (t : ℝ) : Tendsto (fun k => A k t) atTop (𝓝 (F t)) := by
    simpa only [A, Function.comp_def, smul_eq_mul, div_eq_mul_inv, mul_comm] using
      (hP t).tendsto_slope_zero_right.comp hδlim
  refine ⟨G, hG, (fun k => sub_self _), ?_, ?_, ?_⟩
  · intro k
    simpa only [Real.toNNReal_coe] using PParabolic.FunctionSpaces.Internal.lipschitzWith_of_global_deriv_bound (hG k) (hbound k)
  · intro t
    exact (halim t).sub (halim 0)
  · intro t ht
    simpa only [he, Function.comp_def, smul_eq_mul, div_eq_mul_inv, mul_comm] using
      ht.hasDerivAt.tendsto_slope_zero_right.comp hδlim

 theorem _root_.PParabolic.FunctionSpaces.Internal.lipschitz_weakGradient
    {n : ℕ} (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (p : PParabolic.Exponent) (u : PParabolic.FunctionSpaces.W1pFunction D p.q)
    (F : ℝ → ℝ) (L : ℝ≥0) (hF : LipschitzWith L F) :
    PParabolic.FunctionSpaces.HasWeakGradientOn D (F ∘ u.toFun) (fun x i => deriv F (u x) * u.grad x i) := by
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨G, hG, hG0, hGL, hGlim, hGdlim⟩ := PParabolic.FunctionSpaces.Internal.exists_lipschitz_c1_approx F L hF
  let H : ℕ → ℝ → ℝ := fun k t => G k t + F 0
  have hH (k : ℕ) : ContDiff ℝ 1 (H k) := (hG k).add contDiff_const
  have hd (k : ℕ) (t : ℝ) : deriv (H k) t = deriv (G k) t :=
    (((hG k).differentiable (by norm_num) t).hasDerivAt.add_const (F 0)).deriv
  have hbound (k : ℕ) (t : ℝ) : |deriv (H k) t| ≤ (L : ℝ) := by
    rw [hd]
    exact norm_deriv_le_of_lipschitz (hGL k)
  have hm (k : ℕ) : MemLp (fun x => H k (u x)) p.q (volume.restrict D) :=
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.memLp_comp u.memLp (hH k) (hbound k)
  have hgm (k : ℕ) (i : Fin n) : MemLp
      (fun x => deriv (H k) (u x) * u.grad x i) p.q (volume.restrict D) :=
    PParabolic.FunctionSpaces.Internal.memLp_deriv_smul_of_global_deriv_bound u.memLp.aestronglyMeasurable (u.gradMemLp i) (hH k) (hbound k)
  have hvalue : Tendsto (fun k => eLpNorm (fun x => H k (u x) - F (u x))
      p.q (volume.restrict D)) atTop (𝓝 0) := by
    apply PParabolic.FunctionSpaces.Internal.SobolevTruncation.tendsto_eLpNorm_sub_zero_of_tendsto_ae_of_dominated
      (ENNReal.ofReal_pos.mpr p.pos).ne' ENNReal.ofReal_ne_top (fun k => (hm k).aestronglyMeasurable)
      (PParabolic.FunctionSpaces.Internal.memLp_lipschitz_sobolev_value D hb p u F L hF)
      ((u.memLp.norm.const_mul (L : ℝ)).add (memLp_const ‖F 0‖))
    · intro k
      filter_upwards with x
      have hGu : ‖G k (u x)‖ ≤ (L : ℝ) * ‖u x‖ := by
        simpa only [hG0 k, sub_zero] using (hGL k).norm_sub_le (u x) 0
      calc
        ‖H k (u x)‖ ≤ ‖G k (u x)‖ + ‖F 0‖ := norm_add_le _ _
        _ ≤ (L : ℝ) * ‖u x‖ + ‖F 0‖ := add_le_add hGu (le_refl _)
        _ = ‖(L : ℝ) * ‖u x‖ + ‖F 0‖‖ :=
          (Real.norm_of_nonneg (add_nonneg (mul_nonneg L.coe_nonneg (norm_nonneg _))
            (norm_nonneg _))).symm
    · filter_upwards with x
      simpa only [H, Function.comp_apply, sub_add_cancel] using (hGlim (u x)).add_const (F 0)
  have hgradient (i : Fin n) : Tendsto (fun k => eLpNorm
      (fun x => deriv (H k) (u x) * u.grad x i - deriv F (u x) * u.grad x i)
      p.q (volume.restrict D)) atTop (𝓝 0) := by
    apply PParabolic.FunctionSpaces.Internal.SobolevTruncation.tendsto_eLpNorm_sub_zero_of_tendsto_ae_of_dominated
      (ENNReal.ofReal_pos.mpr p.pos).ne' ENNReal.ofReal_ne_top (fun k => (hgm k i).aestronglyMeasurable)
      (PParabolic.FunctionSpaces.Internal.memLp_lipschitz_sobolev_candidate_gradient p u F L hF i)
      ((u.gradMemLp i).const_mul (L : ℝ))
    · intro k
      filter_upwards with x
      simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg L.coe_nonneg]
      exact mul_le_mul_of_nonneg_right (hbound k (u x)) (abs_nonneg _)
    · filter_upwards [PParabolic.FunctionSpaces.Internal.sobolev_gradient_zero_where_not_differentiable D hD hb p u F L hF] with x hx
      by_cases ht : DifferentiableAt ℝ F (u x)
      · simpa only [hd] using (hGdlim (u x) ht).mul_const (u.grad x i)
      · have hi : u.grad x i = 0 := congrFun (hx ht) i
        simp only [hi, mul_zero]
        exact tendsto_const_nhds
  exact PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.of_tendsto_eLpNorm p
    (PParabolic.FunctionSpaces.Internal.memLp_lipschitz_sobolev_value D hb p u F L hF)
    (fun i => PParabolic.FunctionSpaces.Internal.memLp_lipschitz_sobolev_candidate_gradient p u F L hF i) hm hgm
    (fun k => PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.local_weakGradient_comp p hD hb u (hH k) (hbound k))
    hvalue hgradient

 theorem _root_.PParabolic.FunctionSpaces.Internal.exists_w10p_comp_c1
    {n : ℕ} (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (p : PParabolic.Exponent) (u : PParabolic.FunctionSpaces.W10pFunction D p.q)
    (G : ℝ → ℝ) (hG : ContDiff ℝ 1 G) (hG0 : G 0 = 0)
    (A : ℝ) (hA : ∀ t, |deriv G t| ≤ A) :
    ∃ v : PParabolic.FunctionSpaces.W10pFunction D p.q, v.toFun = (fun x => G (u x)) ∧
      v.grad = (fun x i => deriv G (u x) * u.grad x i) := by
  classical
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let a : ℕ → PParabolic.FunctionSpaces.W1pFunction D p.q := fun k =>
    { toFun := u.approx k
      grad := fun x i => fderiv ℝ (u.approx k) x (PParabolic.FunctionSpaces.Internal.basisVec i)
      memLp := ((u.approx_smooth k).continuous.memLp_of_hasCompactSupport
        (u.approx_hasCompactSupport k)).restrict D
      gradMemLp := fun i =>
        (((u.approx_smooth k).continuous_fderiv (by norm_num)).clm_apply continuous_const
          |>.memLp_of_hasCompactSupport ((u.approx_hasCompactSupport k).fderiv_apply ℝ (PParabolic.FunctionSpaces.Internal.basisVec i))).restrict D
      hasWeakGradient := PParabolic.FunctionSpaces.Internal.hasWeakGradientOn_supportedSmooth (u.approx_smooth k)
        (u.approx_hasCompactSupport k) (u.approx_support_subset k) }
  let v : ℕ → PParabolic.FunctionSpaces.W1pFunction D p.q := fun k =>
    { toFun := fun x => G (a k x)
      grad := fun x i => deriv G (a k x) * (a k).grad x i
      memLp := PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.memLp_comp (a k).memLp hG hA
      gradMemLp := fun i => PParabolic.FunctionSpaces.Internal.memLp_deriv_smul_of_global_deriv_bound (a k).memLp.aestronglyMeasurable
        ((a k).gradMemLp i) hG hA
      hasWeakGradient := PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.local_weakGradient_comp p hD hb (a k) hG hA }
  have hex (k : ℕ) : ∃ w : PParabolic.FunctionSpaces.W10pFunction D p.q,
      w.toFun =ᵐ[volume.restrict D] (v k).toFun ∧
      ∀ i, (fun x => w.grad x i) =ᵐ[volume.restrict D] (fun x => (v k).grad x i) := by
    apply PParabolic.FunctionSpaces.Internal.Replacement.Order.exists_w10p_of_local_compactSupport p hD
      (u.approx_hasCompactSupport k).isCompact (u.approx_support_subset k) (v k)
    intro x _ hx
    change G (u.approx k x) = 0
    rw [image_eq_zero_of_notMem_tsupport hx, hG0]
  choose w hwv hwg using hex
  have hvalue : Tendsto (fun k => eLpNorm (fun x => G (a k x) - G (u x))
      p.q (volume.restrict D)) atTop (𝓝 0) := by
    have ht := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal A) u.tendsto_approx
      (Or.inr ENNReal.ofReal_ne_top)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using ht) (fun _ => zero_le)
    intro k
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      ((hG.continuous.comp_aestronglyMeasurable (a k).memLp.aestronglyMeasurable).sub
        (hG.continuous.comp_aestronglyMeasurable u.memLp.aestronglyMeasurable))
    filter_upwards with x
    simpa only [Pi.sub_apply, Real.dist_eq, Real.norm_eq_abs,
      Real.coe_toNNReal _ (PParabolic.FunctionSpaces.Internal.deriv_bound_nonneg hA)] using
      (PParabolic.FunctionSpaces.Internal.lipschitzWith_of_global_deriv_bound hG hA).dist_le_mul (a k x) (u x)
  have hgradient (i : Fin n) : Tendsto (fun k => eLpNorm
      (fun x => deriv G (a k x) * (a k).grad x i - deriv G (u x) * u.grad x i)
      p.q (volume.restrict D)) atTop (𝓝 0) := by
    exact PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.tendsto_deriv_smul p
      (fun k => (a k).memLp.aestronglyMeasurable) u.memLp.aestronglyMeasurable (fun k => (a k).gradMemLp i) (u.gradMemLp i)
      u.tendsto_approx (u.tendsto_approx_grad i) hG hA
  apply PParabolic.FunctionSpaces.Internal.exists_w10p_of_eLpNorm_tendsto p
    (PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.memLp_comp u.memLp hG hA)
    (fun i => PParabolic.FunctionSpaces.Internal.memLp_deriv_smul_of_global_deriv_bound u.memLp.aestronglyMeasurable (u.gradMemLp i) hG hA) w
  · apply hvalue.congr
    intro k
    exact eLpNorm_congr_ae ((hwv k).symm.sub EventuallyEq.rfl)
  · intro i
    apply (hgradient i).congr
    intro k
    exact eLpNorm_congr_ae ((hwg k i).symm.sub EventuallyEq.rfl)

 theorem _root_.PParabolic.FunctionSpaces.Internal.exists_w10p_comp_lipschitz
    {n : ℕ} (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (p : PParabolic.Exponent) (u : PParabolic.FunctionSpaces.W10pFunction D p.q)
    (F : ℝ → ℝ) (L : ℝ≥0) (hF : LipschitzWith L F) (hF0 : F 0 = 0) :
    ∃ v : PParabolic.FunctionSpaces.W10pFunction D p.q, v.toFun = (fun x => F (u x)) ∧
      v.grad = (fun x i => deriv F (u x) * u.grad x i) := by
  obtain ⟨G, hG, hG0, hGL, hGlim, hGdlim⟩ := PParabolic.FunctionSpaces.Internal.exists_lipschitz_c1_approx F L hF
  have hbound (k : ℕ) (t : ℝ) : |deriv (G k) t| ≤ (L : ℝ) :=
    norm_deriv_le_of_lipschitz (hGL k)
  choose w hwv hwg using
    (fun k => PParabolic.FunctionSpaces.Internal.exists_w10p_comp_c1 D hD hb p u (G k) (hG k) (hG0 k) L (hbound k))
  have hv : Tendsto (fun k => eLpNorm (fun x => (w k).toFun x - F (u x))
      p.q (volume.restrict D)) atTop (𝓝 0) := by
    apply PParabolic.FunctionSpaces.Internal.SobolevTruncation.tendsto_eLpNorm_sub_zero_of_tendsto_ae_of_dominated
      (ENNReal.ofReal_pos.mpr p.pos).ne' ENNReal.ofReal_ne_top
      (fun k => (w k).memLp.aestronglyMeasurable) (hF.comp_memLp hF0 u.memLp)
      (u.memLp.norm.const_mul (L : ℝ))
    · intro k
      filter_upwards with x
      rw [hwv k]
      have ht := (hGL k).norm_sub_le (u x) 0
      simpa only [hG0 k, sub_zero, norm_mul, Real.norm_of_nonneg L.coe_nonneg, norm_norm] using ht
    · filter_upwards with x
      simpa only [hwv, hF0, sub_zero, Function.comp_apply] using hGlim (u x)
  have hg (i : Fin n) : Tendsto (fun k => eLpNorm
      (fun x => (w k).grad x i - deriv F (u x) * u.grad x i)
      p.q (volume.restrict D)) atTop (𝓝 0) := by
    apply PParabolic.FunctionSpaces.Internal.SobolevTruncation.tendsto_eLpNorm_sub_zero_of_tendsto_ae_of_dominated
      (ENNReal.ofReal_pos.mpr p.pos).ne' ENNReal.ofReal_ne_top
      (fun k => ((w k).gradMemLp i).aestronglyMeasurable)
      (PParabolic.FunctionSpaces.Internal.memLp_lipschitz_sobolev_candidate_gradient p u.toW1pFunction F L hF i)
      ((u.gradMemLp i).const_mul (L : ℝ))
    · intro k
      filter_upwards with x
      rw [hwg k]
      simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg L.coe_nonneg]
      exact mul_le_mul_of_nonneg_right (hbound k (u x)) (abs_nonneg _)
    · filter_upwards [PParabolic.FunctionSpaces.Internal.sobolev_gradient_zero_where_not_differentiable D hD hb p
        u.toW1pFunction F L hF] with x hx
      by_cases ht : DifferentiableAt ℝ F (u x)
      · simpa only [hwg] using (hGdlim (u x) ht).mul_const (u.grad x i)
      · have hi : u.grad x i = 0 := congrFun (hx ht) i
        simp only [hwg, hi, mul_zero]
        exact tendsto_const_nhds
  exact PParabolic.FunctionSpaces.Internal.exists_w10p_of_eLpNorm_tendsto p (hF.comp_memLp hF0 u.memLp)
    (fun i => PParabolic.FunctionSpaces.Internal.memLp_lipschitz_sobolev_candidate_gradient p u.toW1pFunction F L hF i) w hv hg

 theorem _root_.PParabolic.FunctionSpaces.Internal.lipschitz_sobolev_composition
    {n : ℕ} (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hl : PParabolic.Analysis.HasLipschitzBoundary D) (p : PParabolic.Exponent)
    (u : PParabolic.FunctionSpaces.W1pFunction D p.q) (F : ℝ → ℝ) (L : ℝ≥0) (hF : LipschitzWith L F) :
    (∃ v : PParabolic.FunctionSpaces.W1pFunction D p.q, v.toFun = F ∘ u.toFun ∧
      ∀ᵐ x ∂volume.restrict D, ∀ i, v.grad x i = deriv F (u x) * u.grad x i) ∧
    (∀ c : ℝ, ∀ᵐ x ∂volume.restrict D, u x = c → u.grad x = 0) ∧
    (F 0 = 0 → (∀ w : PParabolic.FunctionSpaces.W10pFunction D p.q,
      ∃ v : PParabolic.FunctionSpaces.W10pFunction D p.q, v.toW1pFunction.toFun = F ∘ w.toW1pFunction.toFun)) := by
  obtain ⟨_, _⟩ := And.intro hb hl
  refine ⟨?_, ?_, ?_⟩
  · let v : PParabolic.FunctionSpaces.W1pFunction D p.q :=
      { toFun := F ∘ u.toFun
        grad := fun x i => deriv F (u x) * u.grad x i
        memLp := PParabolic.FunctionSpaces.Internal.memLp_lipschitz_sobolev_value D hb p u F L hF
        gradMemLp := fun i => PParabolic.FunctionSpaces.Internal.memLp_lipschitz_sobolev_candidate_gradient p u F L hF i
        hasWeakGradient := PParabolic.FunctionSpaces.Internal.lipschitz_weakGradient D hD hb p u F L hF }
    exact ⟨v, rfl, Eventually.of_forall fun _ _ => rfl⟩
  · intro c
    simpa only [Set.mem_singleton_iff] using
      PParabolic.FunctionSpaces.Internal.sobolev_gradient_zero_on_null_preimage D hD hb p u {c} (measure_singleton c)
  · intro hF0 w
    obtain ⟨v, hv, _⟩ := PParabolic.FunctionSpaces.Internal.exists_w10p_comp_lipschitz D hD hb p w F L hF hF0
    exact ⟨v, hv⟩

 theorem _root_.PParabolic.FunctionSpaces.Internal.positivePart_sobolev_continuity
    {n : ℕ} (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hl : PParabolic.Analysis.HasLipschitzBoundary D) (p : PParabolic.Exponent)
    (u : PParabolic.FunctionSpaces.W1pFunction D p.q) (w : ℕ → PParabolic.FunctionSpaces.W1pFunction D p.q)
    (hv : Tendsto (fun k => eLpNorm (fun x => w k x - u x) p.q (volume.restrict D)) atTop (𝓝 0))
    (hg : ∀ i, Tendsto (fun k => eLpNorm (fun x => (w k).grad x i - u.grad x i)
      p.q (volume.restrict D)) atTop (𝓝 0)) :
    (∃ v : PParabolic.FunctionSpaces.W1pFunction D p.q, v.toFun = (fun x => max (u x) 0) ∧
      ∀ᵐ x ∂volume.restrict D, ∀ i, v.grad x i = if 0 < u x then u.grad x i else 0) ∧
    Tendsto (fun k => eLpNorm (fun x => max (w k x) 0 - max (u x) 0)
      p.q (volume.restrict D)) atTop (𝓝 0) ∧
    (∀ i, Tendsto (fun k => eLpNorm
      (fun x => (if 0 < w k x then (w k).grad x i else 0) -
        (if 0 < u x then u.grad x i else 0)) p.q (volume.restrict D)) atTop (𝓝 0)) := by
  obtain ⟨_, _⟩ := And.intro hb hl
  let g : PParabolic.Space n → PParabolic.HilbertVec n := fun x => PParabolic.HilbertVec.ofVec (u.grad x)
  let gs : ℕ → PParabolic.Space n → PParabolic.HilbertVec n := fun k x => PParabolic.HilbertVec.ofVec ((w k).grad x)
  have hgm : MemLp g p.q (volume.restrict D) :=
    MemLp.of_eval_piLp u.gradMemLp
  have hgsm (k : ℕ) : MemLp (gs k) p.q (volume.restrict D) :=
    MemLp.of_eval_piLp (w k).gradMemLp
  have hglim : Tendsto (fun k => eLpNorm (fun x => gs k x - g x)
      p.q (volume.restrict D)) atTop (𝓝 0) :=
    PParabolic.FunctionSpaces.Internal.tendsto_eLpNorm_hilbertVec_of_coordinates p
      (fun k => (hgsm k).aestronglyMeasurable.sub hgm.aestronglyMeasurable) hg
  have ht := PParabolic.FunctionSpaces.Internal.Replacement.Order.local_positivePart_tendsto p hD u.memLp hgm
    u.hasWeakGradient (fun k => (w k).memLp.aestronglyMeasurable) (fun k => (hgsm k).aestronglyMeasurable) hv hglim
  refine ⟨⟨PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartW1p p hD u, rfl, ?_⟩, ht.1, ?_⟩
  · filter_upwards with x i
    rfl
  · intro i
    have hle (k : ℕ) := eLpNorm_mono
      (((PParabolic.FunctionSpaces.Internal.SobolevTruncation.memLp_levelGradient
          (w k).memLp.aestronglyMeasurable (hgsm k) 0).sub
        (PParabolic.FunctionSpaces.Internal.SobolevTruncation.memLp_levelGradient
          u.memLp.aestronglyMeasurable hgm 0)).eval_piLp i).aestronglyMeasurable
      (fun x => PiLp.norm_apply_le (PParabolic.FunctionSpaces.SobolevTruncation.levelGradient 0 (w k).toFun (gs k) x -
        PParabolic.FunctionSpaces.SobolevTruncation.levelGradient 0 u.toFun g x) i)
      (p := p.q) (μ := volume.restrict D)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht.2
      (fun _ => zero_le)
    intro k
    have he : (fun x => (PParabolic.FunctionSpaces.SobolevTruncation.levelGradient 0 (w k).toFun (gs k) x -
        PParabolic.FunctionSpaces.SobolevTruncation.levelGradient 0 u.toFun g x) i) =
        (fun x => (if 0 < w k x then (w k).grad x i else 0) -
          (if 0 < u x then u.grad x i else 0)) := by
      funext x
      dsimp [PParabolic.FunctionSpaces.SobolevTruncation.levelGradient, Set.indicator]
      split <;> split <;> rfl
    have hh := hle k
    change eLpNorm (fun x => (PParabolic.FunctionSpaces.SobolevTruncation.levelGradient 0
      (w k).toFun (gs k) x - PParabolic.FunctionSpaces.SobolevTruncation.levelGradient 0
        u.toFun g x) i) p.q (volume.restrict D) ≤ _ at hh
    simpa only [he] using hh
end Wiener
