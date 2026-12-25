/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Coefficient.Equation.MixedSlab
import PParabolic.Coefficient.Equation.Evolution
public import PParabolic.Coefficient.Equation.EnergyPaths
import PParabolic.FunctionSpaces.ParabolicSobolev.FluxDual
import PParabolic.Equation.Weak.EnergyPassage.LocalGradientStability
import PParabolic.Equation.Weak.Testing.TestDerivatives
import all PParabolic.Equation.Weak.AveragedResidual.BackwardAverage
import PParabolic.Obstacle.Resolutivity.Dirichlet.BarrierSandwich.NeighborhoodGraphEnergy
import PParabolic.Obstacle.Shifted.MovingTruncationSpatial
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.EnergyBound
import PParabolic.Coefficient.Resolutivity.Geometry
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.OriginalLiftWeak
import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Resolutivity.Dirichlet.OrderedLiftComparison.EnergyCore

/-!
Proves spatial energy zero extension on a single slab and controls the time-interface
terms between consecutive slabs. The theorem `coefficient_correction_zero_extension`
gives the resulting weak inequalities and order on nested correction domains.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace PParabolic.Coefficient.Internal

open FunctionSpaces (ValueLp spatialMeasure)
open FunctionSpaces.Evolution

open Equation.LocalEnergy.Weak (HasCoherentSpatialGradient)

set_option linter.unusedVariables false in
/-- The differentiated truncation term in the A.3 slab test is nonpositive. -/
theorem zero_extension_truncation_flux_sign {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    (ν Λ : ℝ) (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (a : (Space n × ℝ → HilbertVec n)) (u φ : (Space n × ℝ → ℝ))
    (J : (Space n × ℝ → HilbertVec n)) (hφ : ∀ z, 0 ≤ φ z) (ε : ℝ) (hε : 0 < ε) :
    ∀ᵐ z, φ z * deriv (zeroExtensionTruncation ε) (u z) *
      inner ℝ (shiftedField A a z (J z)) (J z) ≤ 0 := by
  have hθ : Antitone (zeroExtensionTruncation ε) := by
    intro s t hst
    exact min_le_min le_rfl (div_le_div_of_nonneg_right (max_le_max (neg_le_neg hst) le_rfl) hε.le)
  filter_upwards [IsPStructure.strictMono p ν Λ (𝒜 := A)] with z hz
  have hflux : 0 ≤ inner ℝ (shiftedField A a z (J z)) (J z) := by
    by_cases hJ : J z = 0
    · simp [hJ]
    · have hne : a z + J z ≠ a z := fun h => hJ (add_left_cancel (h.trans (add_zero _).symm))
      simpa only [shiftedField, add_sub_cancel_left] using (hz (a z + J z) (a z) hne).le
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (hφ z) hθ.deriv_nonpos) hflux

public theorem tendsto_zeroExtensionTruncation_of_neg {s : ℝ} (hs : s < 0) :
    Tendsto (fun ε => zeroExtensionTruncation ε s) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < -s :=
    (gt_mem_nhds (neg_pos.mpr hs)).filter_mono nhdsWithin_le_nhds
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin, hsmall] with ε hε hεs
  have hratio : 1 ≤ -s / ε := (one_le_div (show 0 < ε from hε)).mpr hεs.le
  simp only [zeroExtensionTruncation, positivePart, max_eq_left (neg_nonneg.mpr hs.le),
    min_eq_left hratio]

public theorem tendsto_zeroExtensionPrimitive {s : ℝ} (hs : s ≤ 0) :
    Tendsto (fun ε => zeroExtensionPrimitive ε s) (𝓝[>] (0 : ℝ)) (𝓝 s) := by
  have hlim := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (a := 0) (b := s) (μ := volume) (l := 𝓝[>] (0 : ℝ))
    (F := zeroExtensionTruncation) (f := fun _ => (1 : ℝ)) (fun _ => 1)
  rw [show (∫ _ in (0 : ℝ)..s, (1 : ℝ)) = s by simp [intervalIntegral.integral_const]] at hlim
  apply hlim
  · exact Eventually.of_forall fun ε =>
      (continuous_const.min (((continuous_neg : Continuous fun r : ℝ => -r).max
        continuous_const).div_const ε)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    refine ae_of_all _ fun r _ => ?_
    have hnonneg : 0 ≤ zeroExtensionTruncation ε r :=
      le_min zero_le_one (div_nonneg (le_max_right (-r) 0) (show 0 ≤ ε from hε.le))
    rw [Real.norm_of_nonneg hnonneg]
    exact min_le_left _ _
  · exact continuous_const.intervalIntegrable _ _
  · filter_upwards [(volume : Measure ℝ).ae_ne 0] with r hr hmem
    rw [uIoc_of_ge hs] at hmem
    exact tendsto_zeroExtensionTruncation_of_neg (lt_of_le_of_ne hmem.2 hr)

/-- The A.3 primitive and cutoff limits, together with vanishing flux on the zero set. -/
theorem zero_extension_truncation_limits {n : ℕ} (p : Exponent) (A : StructureOperator n)
    (U : Set (Space n × ℝ)) (hU : IsOpen U) (w : (Space n × ℝ → ℝ))
    (a J : (Space n × ℝ → HilbertVec n)) (hG : HasCoherentSpatialGradient p U w J)
    (hnp : ∀ᵐ z ∂(volume.restrict U), w z ≤ 0) :
    (∀ᵐ z ∂(volume.restrict U),
      Tendsto (fun ε => zeroExtensionPrimitive ε (w z)) (𝓝[>] (0 : ℝ)) (𝓝 (w z)) ∧
      Tendsto (fun ε => zeroExtensionTruncation ε (w z)) (𝓝[>] (0 : ℝ))
        (𝓝 ({y | w y < 0}.indicator (fun _ => (1 : ℝ)) z))) ∧
    ∀ᵐ z ∂(volume.restrict U), w z = 0 → shiftedField A a z (J z) = 0 := by
  constructor
  · filter_upwards [hnp] with z hz
    refine ⟨tendsto_zeroExtensionPrimitive hz, ?_⟩
    rcases hz.lt_or_eq with hneg | hzero
    · rw [indicator_of_mem (show z ∈ {y | w y < 0} from hneg)]
      exact tendsto_zeroExtensionTruncation_of_neg hneg
    · simp [hzero, zeroExtensionTruncation, positivePart]
  · filter_upwards [Equation.LocalEnergy.Weak.ae_coherent_gradient_eq_zero_on_level hU hG 0]
      with z hz hw
    simp [shiftedField, hz hw]

/-- Restricting both incoming traces to the same section contracts their squared distance. -/
theorem correction_switch_squared_contraction {n : ℕ} (D₀ Dnew : Set (Space n))
    (hnew : MeasurableSet Dnew) (w₁ w₂ : ValueLp D₀) :
    (∫ x in D₀, (Dnew.indicator (w₁ : Space n → ℝ) x -
      Dnew.indicator (w₂ : Space n → ℝ) x) ^ (2 : ℕ)) ≤
      ∫ x in D₀, (w₁ x - w₂ x) ^ (2 : ℕ) := by
  have hsq : Integrable (fun x => (w₁ x - w₂ x) ^ (2 : ℕ)) (spatialMeasure D₀) :=
    ((Lp.memLp w₁).sub (Lp.memLp w₂)).integrable_sq
  calc
    _ = ∫ x in D₀, Dnew.indicator (fun x => (w₁ x - w₂ x) ^ (2 : ℕ)) x := by
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        by_cases hx : x ∈ Dnew
        · simp only [indicator_of_mem hx]
        · simp only [indicator_of_notMem hx, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    _ ≤ _ := integral_mono (hsq.indicator hnew) hsq fun x => by
      by_cases hx : x ∈ Dnew
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx]
        exact sq_nonneg _

private theorem slab_window_integral {b c a d : ℝ} (f : ℝ → ℝ)
    (ha : b ≤ a) (hd : d ≤ c) (had : a ≤ d) :
    (∫ t : Time b c, (Ioo a d).indicator f t.val ∂timeMeasure b c) =
      ∫ r in a..d, f r := by
  rw [timeMeasure, integral_subtype_comap measurableSet_Ioo, integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr (Ioo_subset_Ioo ha hd),
    intervalIntegral.integral_of_le had, integral_Ioc_eq_integral_Ioo]

/-- At one switch, the one-sided time-window averages recover the jump of the actual pivots. -/
theorem joined_slab_time_trace_pairing {n : ℕ} (D₀ : Set (Space n))
    (hD₀ : Bornology.IsBounded D₀) (b s c : ℝ) (hbs : b < s) (hsc : s < c)
    (wLeft : HPath D₀ b s) (wRight : HPath D₀ s c)
    (φ : Analysis.smoothTestSubmodule (spaceTimeCylinder D₀ b c)) :
    Tendsto (fun ε : ℝ => (1 / ε) *
      ((∫ (t : Time s c), (Ioo s (s+ε)).indicator
        (fun r => ∫ x in D₀, wRight.interior t x * φ.val (x,r)) t.val ∂timeMeasure s c) -
      (∫ (t : Time b s), (Ioo (s-ε) s).indicator
        (fun r => ∫ x in D₀, wLeft.interior t x * φ.val (x,r)) t.val ∂timeMeasure b s)))
      (𝓝[>] 0) (𝓝 (∫ x in D₀,
        (wRight (initialTime hsc) x - wLeft (terminalTime hbs) x) * φ.val (x,s))) := by
  obtain ⟨H, rfl⟩ : ∃ H, c = b + H := ⟨c - b, by ring⟩
  obtain ⟨Q, hQc, hQ, _⟩ :=
    Obstacle.Internal.Resolutivity.Dirichlet.dd2_smooth_test_value_path_C1 hD₀ φ
  have hpair (v : ValueLp D₀) (r : ℝ) :
      inner ℝ v (Q r) = ∫ x in D₀, v x * φ.val (x,r) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hQ r] with x hx
    rw [Real.inner_apply, hx, mul_comm]
  let f {a d : ℝ} (had : a < d) (w : HPath D₀ a d) (r : ℝ) :=
    inner ℝ (w (projIcc a d had.le r)) (Q r)
  have hf {a d : ℝ} (had : a < d) (w : HPath D₀ a d) : Continuous (f had w) :=
    (w.continuous.comp continuous_projIcc).inner hQc.continuous
  let fR := f hsc wRight
  let fL := f hbs wLeft
  have hinterior {a d : ℝ} (had : a < d) (w : HPath D₀ a d) (t : Time a d) :
      f had w t.val = ∫ x in D₀, w.interior t x * φ.val (x,t.val) := by
    change inner ℝ (w (projIcc a d had.le t.val)) (Q t.val) = _
    have hproj : projIcc a d had.le t.val = Time.toClosed t :=
      projIcc_of_mem had.le (show t.val ∈ Icc a d from (Time.toClosed t).property)
    rw [hproj, hpair]
    rfl
  have hR : Tendsto (fun ε : ℝ => (1 / ε) * ∫ r in s..s+ε, fR r)
      (𝓝[>] 0) (𝓝 (fR s)) := by
    have hc := hf hsc wRight
    have h := intervalIntegral.integral_hasDerivAt_right (a := s) (b := s)
      (hc.intervalIntegrable _ _) hc.aestronglyMeasurable.stronglyMeasurableAtFilter
      hc.continuousAt
    simpa only [smul_eq_mul, intervalIntegral.integral_same, sub_zero, one_div] using
      h.tendsto_slope_zero_right
  have hL : Tendsto (fun ε : ℝ => (1 / ε) * ∫ r in s-ε..s, fL r)
      (𝓝[>] 0) (𝓝 (fL s)) := by
    have hc := hf hbs wLeft
    have h := intervalIntegral.integral_hasDerivAt_left (a := s) (b := s)
      (hc.intervalIntegrable _ _) hc.aestronglyMeasurable.stronglyMeasurableAtFilter
      hc.continuousAt
    have hd := h.comp_of_eq 0 ((hasDerivAt_const (x := (0 : ℝ)) s).sub (hasDerivAt_id 0))
      (by simp)
    have havg : HasDerivAt (fun ε : ℝ => ∫ r in s-ε..s, fL r) (fL s) 0 := by
      simpa only [Function.comp_def, Pi.sub_apply, id_eq, sub_zero, zero_sub, mul_neg_one, neg_neg] using hd
    simpa only [zero_add, sub_zero, smul_eq_mul, intervalIntegral.integral_same, one_div] using
      havg.tendsto_slope_zero_right
  have hend : fR s - fL s = ∫ x in D₀,
      (wRight (initialTime hsc) x - wLeft (terminalTime hbs) x) * φ.val (x,s) := by
    have hprojR : projIcc s (b + H) hsc.le s = initialTime hsc :=
      projIcc_of_mem hsc.le (initialTime hsc).property
    have hprojL : projIcc b s hbs.le s = terminalTime hbs :=
      projIcc_of_mem hbs.le (terminalTime hbs).property
    simp only [fR, fL, f, hprojR, hprojL, ← inner_sub_left]
    rw [hpair]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (wRight (initialTime hsc)) (wLeft (terminalTime hbs))]
      with x hx
    rw [hx, Pi.sub_apply]
  rw [← hend]
  refine (hR.sub hL).congr' ?_
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < min (s-b) (b+H-s) :=
    (gt_mem_nhds (lt_min (sub_pos.mpr hbs) (sub_pos.mpr hsc))).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hsmall] with ε hε hsmall
  have hpos : 0 < ε := hε
  have hleft := (lt_min_iff.mp hsmall).1
  have hright := (lt_min_iff.mp hsmall).2
  have hwin {a d : ℝ} (had : a < d) (w : HPath D₀ a d) (l u : ℝ) :
      (∫ t : Time a d, (Ioo l u).indicator
        (fun r => ∫ x in D₀, w.interior t x * φ.val (x,r)) t.val ∂timeMeasure a d) =
      ∫ t : Time a d, (Ioo l u).indicator (f had w) t.val ∂timeMeasure a d := by
    apply integral_congr_ae
    exact ae_of_all _ fun t => by
      by_cases ht : t.val ∈ Ioo l u
      · simpa only [indicator_of_mem ht] using (hinterior had w t).symm
      · simp only [indicator_of_notMem ht]
  rw [hwin hsc, hwin hbs,
    slab_window_integral fR le_rfl (by linarith only [hright]) (by linarith only [hpos]),
    slab_window_integral fL (by linarith only [hleft]) le_rfl (by linarith only [hpos]), mul_sub]

open Equation.LocalEnergy.Weak (HasEnergyOn cylinderMeasure)
open Equation.Internal.LocalEnergy.Weak (ae_timeMeasure_iff ae_spatial_sections)
open FunctionSpaces.Internal
  (sourceMixedInclusion sourceMixedPositivePart sourceMixedPositivePart_spec
    source_A5_positivePart_continuity)

private theorem slab_cylinder_measure_eq {n : ℕ} (D : Set (Space n)) (b c : ℝ) :
    cylinderMeasure D b c = volume.restrict (spaceTimeCylinder D b c) := by
  rw [cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
  rfl

private theorem zero_slab_energy {n : ℕ} (p : Exponent) (D : Set (Space n)) (b c : ℝ) :
    HasEnergyOn p D b c 0 0 := by
  refine ⟨MemLp.zero, MemLp.zero, ae_of_all _ ?_⟩
  intro t i φ _ _ _
  simp

private theorem shifted_zero_supersolution {n : ℕ} (p : Exponent) (A : StructureOperator n)
    (U : Set (Space n × ℝ)) (hU : IsOpen U) (a : Space n × ℝ → HilbertVec n)
    (q : Space n × ℝ → ℝ) (hq : MemLp q ∞ (volume.restrict U))
    (hqneg : ∀ᵐ z ∂volume.restrict U, q z ≤ 0) :
    PParabolic.Coefficient.IsWeakSupersolutionWith p (shiftedField A a) U 0 0 q := by
  have he : Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U 0 0 :=
    ⟨aestronglyMeasurable_zero, aestronglyMeasurable_zero,
      fun D _ _ b c _ _ => zero_slab_energy p D b c⟩
  have hzero (φ : Analysis.smoothTestSubmodule U) :
      PParabolic.Coefficient.weakIntegrand (shiftedField A a) 0 0 φ = 0 := by
    funext z
    simp [PParabolic.Coefficient.weakIntegrand, shiftedField]
  refine ⟨⟨hU, he.localBochnerSobolev, he.coherent, fun φ => ?_, hq⟩, ?_⟩
  · rw [hzero]
    exact integrable_zero _ _ _
  · intro φ hφ
    rw [hzero]
    change (∫ z in U, q z * φ.val z) ≤ ∫ _ in U, (0 : ℝ)
    rw [integral_zero]
    exact integral_nonpos_of_ae (hqneg.mono fun z hz => mul_nonpos_of_nonpos_of_nonneg hz (hφ z))

private theorem correction_slab_nonpositive {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    (ν Λ : ℝ) (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    {D : Set (Space n)} {hD : IsOpen D} (hDb : Bornology.IsBounded D)
    {b c : ℝ} (hbc : b < c) (a : Space n × ℝ → HilbertVec n)
    (ha : MemLp a p.q (volume.restrict (spaceTimeCylinder D b c)))
    (q : Space n × ℝ → ℝ) (hq : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D b c), q z ≤ 0)
    (W : CorrectionSlab p hD b c) (hW : W.Solves A a q)
    (hini : ∀ᵐ x ∂spatialMeasure D, W.path (initialTime hbc) x ≤ 0) :
    (∀ᵐ z ∂volume.restrict (spaceTimeCylinder D b c), W.value z ≤ 0) ∧
      ∀ t : ClosedTime b c, ∀ᵐ x ∂spatialMeasure D, W.path t x ≤ 0 := by
  let s (t : Time b c) := sourceMixedPositivePart hn p hD (W.profile t)
  have hc := (source_A5_positivePart_continuity hn p hD (c - b) (sub_pos.mpr hbc)).1
  have hs : MemLp s p.q (timeMeasure b c) :=
    W.profile_memLp.of_le (hc.comp_aestronglyMeasurable W.profile_memLp.aestronglyMeasurable)
      (ae_of_all _ fun t => (sourceMixedPositivePart_spec hn p hD (W.profile t)).2.2.2)
  have hspos : ∀ᵐ t ∂timeMeasure b c,
      (sourceMixedInclusion p hD (s t) : Space n → ℝ) =ᵐ[spatialMeasure D]
        fun x => positivePart (W.path.interior t x) := by
    filter_upwards [W.profile_eq] with t ht
    change ((s t).val.snd : Space n → ℝ) =ᵐ[spatialMeasure D] _
    change (W.profile t).val.snd = W.path.interior t at ht
    exact (sourceMixedPositivePart_spec hn p hD (W.profile t)).1.trans
      (ae_of_all _ fun x => congrArg (fun v : ValueLp D => positivePart (v x)) ht)
  have hq' := hq
  rw [← slab_cylinder_measure_eq] at hq'
  have hqtime : ∀ᵐ t ∂timeMeasure b c, ∀ᵐ x ∂spatialMeasure D, q (x,t.val) ≤ 0 :=
    ae_timeMeasure_iff.mpr (ae_spatial_sections hq')
  obtain ⟨hraw, hclosed⟩ :=
    mixed_weak_cylinder_order hn p ν Λ A D hD hDb b c hbc 0 le_rfl a ha W.value 0 W.gradient 0
      W.energy (zero_slab_energy p D b c) W.path W.derivative W.derivative_memLp
      W.derivative_eq s hs hspos hini (by simpa only [Pi.zero_apply, sub_zero] using W.value_eq)
      (by
        intro φ ψ hφ _ hψ
        apply integral_nonpos_of_ae
        unfold CorrectionSlab.Solves at hW
        filter_upwards [hW, hqtime, hψ] with t ht hqt hψt
        simp only [zero_mul, add_zero, Pi.zero_apply, add_zero, shiftedField] at *
        rw [(ht (ψ t)).2.2]
        apply integral_nonpos_of_ae
        filter_upwards [hqt, hψt] with x hx hxe
        exact mul_nonpos_of_nonpos_of_nonneg hx (hxe.symm ▸ hφ (x,t.val)))
  exact ⟨hraw, hclosed⟩

private theorem correction_slab_subset_carrier {n : ℕ} {b c : ℝ}
    (O : CorrectionPartition b c n) (i : Fin O.slabCount) :
    spaceTimeCylinder (O.sectionAt i) (O.time i.castSucc) (O.time i.succ) ⊆ O.carrier := by
  rintro ⟨x, t⟩ ⟨hx, ht⟩
  obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hx
  exact Set.mem_iUnion.mpr ⟨j.val, hxj, j.property.1.trans_lt ht.1, ht.2.trans_le j.property.2⟩

set_option linter.unusedVariables false in
/-- Each correction starts below the zero supersolution and retains this order across switches. -/
theorem successive_corrections_nonpositive {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    (ν Λ : ℝ) (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (D₀ : Set (Space n)) (b T : ℝ)
    (hD₀ : ∃ r : ℝ, 0 < r ∧ D₀ = euclideanBall r) (hT : 0 < T)
    (O : CorrectionPartition b (b + T) n)
    (hO : closure O.carrier ⊆ (spaceTimeCylinder D₀ b (b + T)))
    (a : (Space n × ℝ → HilbertVec n))
    (ha : MemLp a p.q (volume.restrict (spaceTimeCylinder D₀ b (b + T))))
    (q : (Space n × ℝ → ℝ)) (hq : MemLp q ∞ (volume.restrict (spaceTimeCylinder D₀ b (b + T))))
    (hqneg : ∀ᵐ z ∂(volume.restrict (spaceTimeCylinder D₀ b (b + T))), q z ≤ 0)
    (W : CorrectionSlabs p O) (hW : IsInteriorCorrection p A O a q W) :
    (∀ i : Fin O.slabCount, PParabolic.Coefficient.IsWeakSupersolutionWith p (shiftedField A a)
      (spaceTimeCylinder (O.sectionAt i) (O.time i.castSucc) (O.time i.succ)) 0 0 q) ∧
      ∀ᵐ z ∂(volume.restrict (spaceTimeCylinder D₀ b (b + T))), W.value z ≤ 0 := by
  let U (i : Fin O.slabCount) :=
    spaceTimeCylinder (O.sectionAt i) (O.time i.castSucc) (O.time i.succ)
  have hU (i : Fin O.slabCount) : IsOpen (U i) :=
    (O.isOpen_sectionAt i).prod isOpen_Ioo
  have hsub (i : Fin O.slabCount) : U i ⊆ spaceTimeCylinder D₀ b (b + T) :=
    (correction_slab_subset_carrier O i).trans (subset_closure.trans hO)
  have hstrict (i : Fin O.slabCount) : O.time i.castSucc < O.time i.succ :=
    O.timeStrict (Fin.castSucc_lt_succ (i := i))
  have hD₀b : Bornology.IsBounded D₀ := by
    obtain ⟨r, _, rfl⟩ := hD₀
    exact Analysis.isBounded_euclideanBall r
  have hbound (i : Fin O.slabCount) : Bornology.IsBounded (O.sectionAt i) := by
    obtain ⟨t, ht⟩ := exists_between (hstrict i)
    exact hD₀b.subset fun x hx => (hsub i (show (x,t) ∈ U i from ⟨hx, ht⟩)).1
  have hμ (i : Fin O.slabCount) :
      volume.restrict (U i) ≤ volume.restrict (spaceTimeCylinder D₀ b (b + T)) :=
    Measure.restrict_mono (hsub i) le_rfl
  have hs (i : Fin O.slabCount) :
      (∀ᵐ z ∂volume.restrict (U i), (W i).value z ≤ 0) ∧
      ∀ t : ClosedTime (O.time i.castSucc) (O.time i.succ),
        ∀ᵐ x ∂spatialMeasure (O.sectionAt i), (W i).path t x ≤ 0 := by
    generalize hk : i.val = k
    induction k generalizing i with
    | zero =>
      apply correction_slab_nonpositive hn p ν Λ A (hbound _) (hstrict _) a
        (ha.mono_measure (hμ _)) q (ae_mono (hμ _) hqneg) _ (hW.1 _)
      rw [hW.2.1 _ hk]
      exact (Lp.coeFn_zero ℝ 2 (spatialMeasure (O.sectionAt _))).mono fun x hx => hx.le
    | succ k ih =>
      let j : Fin O.slabCount := ⟨k, by have := i.isLt; omega⟩
      apply correction_slab_nonpositive hn p ν Λ A (hbound _) (hstrict _) a
        (ha.mono_measure (hμ _)) q (ae_mono (hμ _) hqneg) _ (hW.1 _)
      have hout := (ih j rfl).2 (terminalTime (hstrict j))
      have hkeep := hW.2.2 j i hk.symm
      have hgood := (ae_restrict_iff' (O.isOpen_sectionAt j).measurableSet).mp hout
      filter_upwards [hkeep, ae_mono Measure.restrict_le_self hgood] with x hx hgoodx
      rw [hx]
      by_cases hmem : x ∈ O.sectionAt j
      · rw [indicator_of_mem hmem]
        exact hgoodx hmem
      · rw [indicator_of_notMem hmem]
  refine ⟨fun i => shifted_zero_supersolution p A (U i) (hU i) a q
    (hq.mono_measure (hμ i)) (ae_mono (hμ i) hqneg), ?_⟩
  have hglobal : ∀ᵐ z ∂volume, ∀ i : Fin O.slabCount, z ∈ U i → (W i).value z ≤ 0 :=
    Filter.eventually_all.mpr fun i => (ae_restrict_iff' (hU i).measurableSet).mp (hs i).1
  filter_upwards [ae_mono Measure.restrict_le_self hglobal] with z hz
  change (∑ i : Fin O.slabCount, (U i).indicator (W i).value z) ≤ 0
  exact Finset.sum_nonpos fun i _ => by
    by_cases hzi : z ∈ U i
    · rw [indicator_of_mem hzi]
      exact hz i hzi
    · rw [indicator_of_notMem hzi]

open FunctionSpaces (ZeroTraceClass)
open FunctionSpaces.DirichletSpace (zeroExtension_indicator_ae zeroExtensionWitness)

private theorem slab_zero_extension_memLp {n : ℕ} {D D₀ : Set (Space n)} (hD : IsOpen D)
    {E : Type*} [NormedAddCommGroup E] {r : ℝ≥0∞} (u : Lp E r (spatialMeasure D)) :
    MemLp (D.indicator (u : Space n → E)) r (spatialMeasure D₀) :=
  ((memLp_indicator_iff_restrict hD.measurableSet.nullMeasurableSet).mpr (Lp.memLp u)).restrict D₀

public noncomputable def slab_zeroExtensionLp {n : ℕ} {D D₀ : Set (Space n)} (hD : IsOpen D)
    {E : Type*} [NormedAddCommGroup E] {r : ℝ≥0∞} (u : Lp E r (spatialMeasure D)) :
    Lp E r (spatialMeasure D₀) :=
  (show MemLp (D.indicator (u : Space n → E)) r (spatialMeasure D₀) by
    exact slab_zero_extension_memLp hD u).toLp _

public theorem slab_zeroExtensionLp_ae {n : ℕ} {D D₀ : Set (Space n)} (hD : IsOpen D)
    {E : Type*} [NormedAddCommGroup E] {r : ℝ≥0∞} (u : Lp E r (spatialMeasure D)) :
    (slab_zeroExtensionLp (D₀ := D₀) hD u : Space n → E) =ᵐ[spatialMeasure D₀]
      D.indicator (u : Space n → E) :=
  (slab_zero_extension_memLp hD u).coeFn_toLp

public theorem slab_zeroExtensionLp_norm {n : ℕ} {D D₀ : Set (Space n)}
    (hD : IsOpen D) (hsub : D ⊆ D₀) {E : Type*} [NormedAddCommGroup E] {r : ℝ≥0∞}
    [Fact (1 ≤ r)] (u : Lp E r (spatialMeasure D)) :
    ‖slab_zeroExtensionLp hD (D₀ := D₀) u‖ = ‖u‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (slab_zeroExtensionLp_ae hD u),
    eLpNorm_indicator_eq_eLpNorm_restrict hD.measurableSet.nullMeasurableSet]
  change (eLpNorm _ r ((volume.restrict D₀).restrict D)).toReal =
    (eLpNorm _ r (volume.restrict D)).toReal
  rw [Measure.restrict_restrict_of_subset hsub]

private theorem slab_zero_extension_lp_continuous {n : ℕ} {D D₀ : Set (Space n)}
    (hD : IsOpen D) (hsub : D ⊆ D₀) {E : Type*} [NormedAddCommGroup E] {r : ℝ≥0∞}
    [Fact (1 ≤ r)] :
    Continuous (slab_zeroExtensionLp hD (D₀ := D₀) :
      Lp E r (spatialMeasure D) → Lp E r (spatialMeasure D₀)) := by
  apply Isometry.continuous
  apply Isometry.of_dist_eq
  intro u v
  have hdiff : slab_zeroExtensionLp hD (D₀ := D₀) (u - v) =
      slab_zeroExtensionLp hD u - slab_zeroExtensionLp hD v := by
    apply Lp.ext
    filter_upwards [slab_zeroExtensionLp_ae hD (u - v), slab_zeroExtensionLp_ae hD u,
      slab_zeroExtensionLp_ae hD v, Lp.coeFn_sub (slab_zeroExtensionLp hD u)
        (slab_zeroExtensionLp hD v),
      zeroExtension_indicator_ae (hoU := hD) (D := D₀) (Lp.coeFn_sub u v)]
        with x huv hu hv hxy hi
    rw [huv, hi, hxy, Pi.sub_apply, hu, hv]
    by_cases hx : x ∈ D
    · simp only [indicator_of_mem hx, Pi.sub_apply]
    · simp only [indicator_of_notMem hx, sub_self]
  rw [dist_eq_norm, dist_eq_norm, ← hdiff, slab_zeroExtensionLp_norm hD hsub]

public noncomputable def slab_zeroTraceExtension {n : ℕ} {p : Exponent} {D D₀ : Set (Space n)}
    (hD : IsOpen D) (hD₀ : IsOpen D₀) (hsub : D ⊆ D₀) (u : ZeroTraceClass p hD) :
    ZeroTraceClass p hD₀ := by
  refine ⟨WithLp.toLp p.q (slab_zeroExtensionLp hD u.val.fst,
    slab_zeroExtensionLp hD u.val.snd), ?_⟩
  obtain ⟨w, hw, hwg⟩ := u.property
  refine ⟨zeroExtensionWitness (p := p) (hoU := hD) hsub w, ?_, ?_⟩
  · exact (slab_zeroExtensionLp_ae hD u.val.fst).trans (zeroExtension_indicator_ae (hoU := hD) hw)
  · apply (slab_zeroExtensionLp_ae hD u.val.snd).trans
    filter_upwards [zeroExtension_indicator_ae (hoU := hD) (D := D₀) hwg] with x hx
    rw [hx]
    by_cases hm : x ∈ D
    · simp [zeroExtensionWitness, indicator_of_mem hm]
    · simp [zeroExtensionWitness, indicator_of_notMem hm, HilbertVec.ofVec_zero]

set_option linter.unusedVariables false in
/-- Zero extension in space carries the closed Hilbert path and both raw energy fields. -/
theorem correction_spatial_energy_zero_extension {n : ℕ} (p : Exponent)
    (D : Set (Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D) (b c : ℝ) (hbc : b < c)
    (D₀ : Set (Space n)) (hD₀ : IsOpen D₀) (hDb₀ : Bornology.IsBounded D₀) (hsub : D ⊆ D₀)
    (W : CorrectionSlab p hD b c) (hD₀b : Bornology.IsBounded D₀) :
    ∃ (P : HPath D₀ b c) (s : Time b c → MixedGraph p hD₀),
      (∀ t : ClosedTime b c, (P t : Space n → ℝ) =ᵐ[spatialMeasure D₀]
        D.indicator (W.path t : Space n → ℝ)) ∧
      MemLp s p.q (timeMeasure b c) ∧
      (∀ᵐ t ∂timeMeasure b c, sourceMixedInclusion p hD₀ (s t) = P.interior t) ∧
      (∀ᵐ t ∂timeMeasure b c, (fun x => (s t).val.fst.val.snd x) =ᵐ[spatialMeasure D₀]
        fun x => D.indicator (fun x => W.gradient (x,t.val)) x) ∧
      HasEnergyOn p D₀ b c ((spaceTimeCylinder D b c).indicator W.value)
        ((spaceTimeCylinder D b c).indicator W.gradient) := by
  let e (v : MixedGraph p hD) : MixedGraph p hD₀ :=
    ⟨WithLp.toLp 1 (slab_zeroTraceExtension hD hD₀ hsub v.val.fst,
      slab_zeroExtensionLp hD v.val.snd),
      (slab_zeroExtensionLp_ae hD v.val.fst.val.fst).trans
        ((zeroExtension_indicator_ae (hoU := hD) v.property).trans
          (slab_zeroExtensionLp_ae hD v.val.snd).symm)⟩
  let s := e ∘ W.profile
  let P : HPath D₀ b c := ⟨fun t => slab_zeroExtensionLp hD (W.path t),
    (slab_zero_extension_lp_continuous hD hsub).comp W.path.continuous⟩
  have hec : Continuous e := by
    apply Continuous.subtype_mk
    apply (WithLp.prod_continuous_toLp 1 _ _).comp
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      apply (WithLp.prod_continuous_toLp p.q _ _).comp
      apply Continuous.prodMk
      · exact (slab_zero_extension_lp_continuous hD hsub).comp
          ((WithLp.continuous_fst p.q _ _).comp
            (continuous_subtype_val.comp ((WithLp.continuous_fst 1 _ _).comp continuous_subtype_val)))
      · exact (slab_zero_extension_lp_continuous hD hsub).comp
          ((WithLp.continuous_snd p.q _ _).comp
            (continuous_subtype_val.comp ((WithLp.continuous_fst 1 _ _).comp continuous_subtype_val)))
    · exact (slab_zero_extension_lp_continuous hD hsub).comp
        ((WithLp.continuous_snd 1 _ _).comp continuous_subtype_val)
  have hen (v : MixedGraph p hD) : ‖e v‖ = ‖v‖ := by
    rw [FunctionSpaces.Internal.sourceMixedGraph_norm p hD₀,
      FunctionSpaces.Internal.sourceMixedGraph_norm p hD]
    congr 1
    · change ‖(slab_zeroTraceExtension hD hD₀ hsub v.val.fst).val‖ = ‖v.val.fst.val‖
      have hpos : 0 < p.q.toReal := by rw [Exponent.q_toReal]; exact p.pos
      rw [WithLp.prod_norm_eq_add hpos, WithLp.prod_norm_eq_add hpos]
      change (‖slab_zeroExtensionLp hD (D₀ := D₀) v.val.fst.val.fst‖ ^ p.q.toReal +
        ‖slab_zeroExtensionLp hD (D₀ := D₀) v.val.fst.val.snd‖ ^ p.q.toReal) ^ (1 / p.q.toReal) = _
      rw [slab_zeroExtensionLp_norm hD hsub, slab_zeroExtensionLp_norm hD hsub]
    · exact slab_zeroExtensionLp_norm hD hsub v.val.snd
  have hs : MemLp s p.q (timeMeasure b c) :=
    W.profile_memLp.of_le (hec.comp_aestronglyMeasurable W.profile_memLp.aestronglyMeasurable)
      (ae_of_all _ fun t => (hen (W.profile t)).le)
  refine ⟨P, s, fun t => slab_zeroExtensionLp_ae hD (W.path t), hs, ?_, ?_, ?_⟩
  · filter_upwards [W.profile_eq] with t ht
    exact congrArg (slab_zeroExtensionLp hD) ht
  · filter_upwards [W.gradient_eq] with t ht
    exact (slab_zeroExtensionLp_ae hD (W.profile t).val.fst.val.snd).trans
      (zeroExtension_indicator_ae (hoU := hD) ht.symm)
  · have hm : MeasurableSet (spaceTimeCylinder D b c) := hD.measurableSet.prod measurableSet_Ioo
    have hQ : spaceTimeCylinder D b c ⊆ spaceTimeCylinder D₀ b c := prod_mono hsub Subset.rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [slab_cylinder_measure_eq, memLp_indicator_iff_restrict hm.nullMeasurableSet,
        Measure.restrict_restrict_of_subset hQ, ← slab_cylinder_measure_eq]
      exact W.energy.value_memLp
    · rw [slab_cylinder_measure_eq, memLp_indicator_iff_restrict hm.nullMeasurableSet,
        Measure.restrict_restrict_of_subset hQ, ← slab_cylinder_measure_eq]
      exact W.energy.gradient_memLp
    · apply (ae_timeMeasure_iff (b := b) (T := c) (P := fun t =>
          FunctionSpaces.HasWeakGradientOn D₀
            (fun x => (spaceTimeCylinder D b c).indicator W.value (x,t))
            (fun x i => (spaceTimeCylinder D b c).indicator W.gradient (x,t) i))).mp
      filter_upwards [W.value_eq, W.profile_eq, W.gradient_eq] with τ hv hp hg
      let t := τ.val
      have ht := τ.property
      obtain ⟨w, hwv, hwg⟩ := (W.profile τ).val.fst.property
      change (W.profile τ).val.snd = W.path.interior τ at hp
      have hcommon : ((W.profile τ).val.fst.val.fst : Space n → ℝ) =ᵐ[spatialMeasure D]
          (W.profile τ).val.snd := (W.profile τ).property
      have hval : (fun x => W.value (x,t)) =ᵐ[spatialMeasure D] w.toFun :=
        hv.trans ((by rw [← hp]; exact hcommon.symm :
          (W.path.interior τ : Space n → ℝ) =ᵐ[spatialMeasure D]
            (W.profile τ).val.fst.val.fst).trans hwv)
      have hgrad : (fun x => W.gradient (x,t)) =ᵐ[spatialMeasure D]
          fun x => HilbertVec.ofVec (w.grad x) := hg.trans hwg
      have hsval := zeroExtension_indicator_ae (hoU := hD) (D := D₀) hval
      have hsgrad := zeroExtension_indicator_ae (hoU := hD) (D := D₀) hgrad
      let w₀ := zeroExtensionWitness (p := p) (hoU := hD) hsub w
      apply FunctionSpaces.HasWeakGradientOn.Internal.congr_ae _ _ w₀.hasWeakGradient
      · filter_upwards [hsval] with x hx
        change D.indicator w.toFun x = _
        rw [← hx]
        by_cases hxD : x ∈ D
        · rw [indicator_of_mem hxD, indicator_of_mem (show (x,t) ∈ spaceTimeCylinder D b c from ⟨hxD, ht⟩)]
        · rw [indicator_of_notMem hxD,
            indicator_of_notMem (show (x,t) ∉ spaceTimeCylinder D b c from fun hz => hxD hz.1)]
      · intro i
        filter_upwards [hsgrad] with x hx
        by_cases hxD : x ∈ D
        · rw [indicator_of_mem hxD, indicator_of_mem hxD] at hx
          rw [indicator_of_mem (show (x,t) ∈ spaceTimeCylinder D b c from ⟨hxD, ht⟩), hx]
          simp [w₀, zeroExtensionWitness, indicator_of_mem hxD]
        · rw [indicator_of_notMem (show (x,t) ∉ spaceTimeCylinder D b c from fun hz => hxD hz.1)]
          simp [w₀, zeroExtensionWitness, indicator_of_notMem hxD]

open Equation.LocalEnergy.Weak.Trace (closedWindowInclusion restrictPath timeWindowInclusion)
open Equation.Internal.LocalEnergy.Weak.Trace
  (continuous_timeWindowInclusion map_timeWindowInclusion quasiMeasurePreserving_timeWindowInclusion)
open Existence.Internal.Resolutivity.Dirichlet (HasDD2GraphDerivative)

private theorem time_window_integral_of_supported {b c a d : ℝ} (ha : b ≤ a) (hd : d ≤ c)
    (F : Time b c → ℝ) (hF : ∀ τ, τ.val ∉ Ioo a d → F τ = 0) :
    (∫ τ, F (timeWindowInclusion ha hd τ) ∂timeMeasure a d) =
      ∫ τ, F τ ∂timeMeasure b c := by
  let G (t : ℝ) := if ht : t ∈ Ioo b c then F ⟨t, ht⟩ else 0
  have hG : ∀ t, t ∉ Ioo a d → G t = 0 := by
    intro t ht
    by_cases h : t ∈ Ioo b c
    · exact (dif_pos h).trans (hF ⟨t, h⟩ ht)
    · exact dif_neg h
  have hG' : ∀ t, t ∉ Ioo b c → G t = 0 := fun t ht => dif_neg ht
  have h₁ (τ : Time a d) : F (timeWindowInclusion ha hd τ) = G τ.val := by
    dsimp only [G]
    rw [dif_pos (Ioo_subset_Ioo ha hd τ.property)]
    rfl
  have h₂ (τ : Time b c) : F τ = G τ.val := by
    dsimp only [G]
    rw [dif_pos τ.property]
  simp_rw [h₁, h₂]
  rw [timeMeasure, timeMeasure, integral_subtype_comap measurableSet_Ioo,
    integral_subtype_comap measurableSet_Ioo, setIntegral_eq_integral_of_forall_compl_eq_zero hG,
    setIntegral_eq_integral_of_forall_compl_eq_zero hG']

private theorem memLp_time_window {b c a d : ℝ} (ha : b ≤ a) (hd : d ≤ c)
    {E : Type*} [NormedAddCommGroup E] {q : ℝ≥0∞}
    {f : Time b c → E} (hf : MemLp f q (timeMeasure b c)) :
    MemLp (f ∘ timeWindowInclusion ha hd) q (timeMeasure a d) := by
  have hm : (timeMeasure a d).map (timeWindowInclusion ha hd) ≤ timeMeasure b c := by
    rw [map_timeWindowInclusion ha hd]
    exact Measure.restrict_le_self
  exact (hf.mono_measure hm).comp_of_map (continuous_timeWindowInclusion ha hd).measurable.aemeasurable

private theorem graph_derivative_time_window {n : ℕ} {p : Exponent} {D : Set (Space n)}
    {hD : IsOpen D} {b c a d : ℝ} (ha : b ≤ a) (hd : d ≤ c) (W : CorrectionSlab p hD b c) :
    HasDD2GraphDerivative p hD (restrictPath W.path ha hd)
      (W.derivative ∘ timeWindowInclusion ha hd) := by
  constructor
  intro v φ hφ hc hs
  have h₁ := time_window_integral_of_supported ha hd
    (fun τ => inner ℝ (W.path.interior τ) (sourceMixedInclusion p hD v) * deriv φ τ.val)
    (fun τ hτ => by
      have hz : deriv φ τ.val = 0 :=
        Function.notMem_support.mp (fun h => hτ (hs (support_deriv_subset h)))
      rw [hz, mul_zero])
  have h₂ := time_window_integral_of_supported ha hd (fun τ => W.derivative τ v * φ τ.val)
    (fun τ hτ => by rw [image_eq_zero_of_notMem_tsupport (fun h => hτ (hs h)), mul_zero])
  exact h₁.trans ((W.derivative_eq.test v φ hφ hc (hs.trans (Ioo_subset_Ioo ha hd))).trans
    (congrArg Neg.neg h₂.symm))

public noncomputable abbrev restrict_correction_slab {n : ℕ} {p : Exponent} {D : Set (Space n)}
    {hD : IsOpen D} {b c a d : ℝ} (ha : b ≤ a) (hd : d ≤ c) (W : CorrectionSlab p hD b c) :
    CorrectionSlab p hD a d where
  value := W.value
  gradient := W.gradient
  path := restrictPath W.path ha hd
  profile := W.profile ∘ timeWindowInclusion ha hd
  derivative := W.derivative ∘ timeWindowInclusion ha hd
  profile_memLp := by exact memLp_time_window ha hd W.profile_memLp
  derivative_memLp := by
    exact memLp_time_window (E := StrongDual ℝ (MixedGraph p hD))
      (q := p.dual.q) (f := W.derivative) ha hd W.derivative_memLp
  energy := HasEnergyOn.Internal.restrict W.energy Subset.rfl (Ioo_subset_Ioo ha hd)
  derivative_eq := by exact graph_derivative_time_window ha hd W
  profile_eq := (quasiMeasurePreserving_timeWindowInclusion ha hd).ae W.profile_eq
  value_eq := (quasiMeasurePreserving_timeWindowInclusion ha hd).ae W.value_eq
  gradient_eq := (quasiMeasurePreserving_timeWindowInclusion ha hd).ae W.gradient_eq

private theorem restrict_correction_slab_spec {n : ℕ} {p : Exponent}
    {D E : Set (Space n)} {hD : IsOpen D} {hE : IsOpen E} {b c a d : ℝ}
    (hDE : E = D) (ha : b ≤ a) (hd : d ≤ c)
    (A : StructureOperator n) (f : Space n × ℝ → HilbertVec n) (q : Space n × ℝ → ℝ)
    (W : CorrectionSlab p hD b c) (hW : W.Solves A f q) :
    ∃ V : CorrectionSlab p hE a d, V.Solves A f q ∧
      ∀ (t : ClosedTime a d) (t' : ClosedTime b c), t.val = t'.val →
        (V.path t : Space n → ℝ) =ᵐ[spatialMeasure E] (W.path t' : Space n → ℝ) := by
  subst E
  refine ⟨restrict_correction_slab ha hd W, ?_, ?_⟩
  · exact (quasiMeasurePreserving_timeWindowInclusion ha hd).ae hW
  · intro t t' htt'
    have heq : closedWindowInclusion ha hd t = t' := Subtype.ext htt'
    change (W.path (closedWindowInclusion ha hd t) : Space n → ℝ) =ᵐ[spatialMeasure D] _
    rw [heq]

private theorem no_partition_endpoint_in_slab {n : ℕ} {b c : ℝ}
    (O : CorrectionPartition b c n) (i : Fin O.slabCount) {t : ℝ}
    (ht : t ∈ Ioo (O.time i.castSucc) (O.time i.succ)) : t ∉ range O.time := by
  rintro ⟨j, rfl⟩
  have h₁ := O.timeStrict.lt_iff_lt.mp ht.1
  have h₂ := O.timeStrict.lt_iff_lt.mp ht.2
  change i.val < j.val at h₁
  change j.val < i.val + 1 at h₂
  omega

private theorem correction_section_iff_fiber {n : ℕ} {b c : ℝ}
    (O : CorrectionPartition b c n) (i : Fin O.slabCount) {t : ℝ}
    (ht : t ∈ Ioo (O.time i.castSucc) (O.time i.succ)) (x : Space n) :
    x ∈ O.sectionAt i ↔ (x,t) ∈ O.carrier := by
  constructor
  · intro hx
    obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨j.val, hxj, j.property.1.trans_lt ht.1, ht.2.trans_le j.property.2⟩
  · intro hx
    obtain ⟨j, hspace, hlo, hhi⟩ := Set.mem_iUnion.mp hx
    have hjlo : O.bottom j ≤ O.time i.castSucc := by
      by_contra! h
      exact no_partition_endpoint_in_slab O i ⟨h, hlo.trans ht.2⟩ (O.bottom_mem j)
    have hjhi : O.time i.succ ≤ O.top j := by
      by_contra! h
      exact no_partition_endpoint_in_slab O i ⟨ht.1.trans hhi, h⟩ (O.top_mem j)
    exact Set.mem_iUnion.mpr ⟨⟨j, hjlo, hjhi⟩, hspace⟩

private theorem partition_exists_slab_of_not_endpoint {n : ℕ} {b c : ℝ}
    (O : CorrectionPartition b c n) {t : ℝ} (ht : t ∈ Ioo b c) (he : t ∉ range O.time) :
    ∃ j : Fin O.slabCount, t ∈ Ioo (O.time j.castSucc) (O.time j.succ) := by
  let P (k : ℕ) := ∃ i : Fin (O.slabCount + 1), i.val = k ∧ t < O.time i
  have hP : ∃ k, P k := ⟨O.slabCount, Fin.last _, rfl, O.top_eq.symm ▸ ht.2⟩
  obtain ⟨i, hi, hti⟩ := Nat.find_spec hP
  have hi₀ : i.val ≠ 0 := by
    intro hz
    have hi0 : i = 0 := Fin.ext hz
    rw [hi0, O.bottom_eq] at hti
    exact (not_lt_of_ge ht.1.le) hti
  let j : Fin O.slabCount := ⟨i.val - 1, by have := i.isLt; omega⟩
  have hji : j.succ = i := Fin.ext (by change i.val - 1 + 1 = i.val; omega)
  have hbelow : O.time j.castSucc ≤ t := by
    by_contra! h
    exact (Nat.find_min hP (m := j.val) (by change i.val - 1 < _; omega)) ⟨j.castSucc, rfl, h⟩
  exact ⟨j, hbelow.lt_of_ne (fun eq => he ⟨j.castSucc, eq⟩), hji ▸ hti⟩

private def refineCorrectionPartition {n : ℕ} {b c : ℝ} {m : ℕ}
    (O : CorrectionPartition b c n) (T : Fin (m + 1) → ℝ) (hT : StrictMono T)
    (hb : T 0 = b) (hc : T (Fin.last m) = c) (hsub : range O.time ⊆ range T) :
    CorrectionPartition b c n where
  boxCount := O.boxCount
  lo := O.lo
  hi := O.hi
  bottom := O.bottom
  top := O.top
  spatialStrict := O.spatialStrict
  temporalStrict := O.temporalStrict
  slabCount := m
  time := T
  timeStrict := hT
  bottom_eq := hb
  top_eq := hc
  bottom_mem j := hsub (O.bottom_mem j)
  top_mem j := hsub (O.top_mem j)

private theorem refine_slab_section {n : ℕ} {b c : ℝ} (O P : CorrectionPartition b c n)
    (hcarrier : P.carrier = O.carrier) (hsub : range O.time ⊆ range P.time)
    (k : Fin P.slabCount) :
    ∃ j : Fin O.slabCount, O.time j.castSucc ≤ P.time k.castSucc ∧
        P.time k.succ ≤ O.time j.succ ∧ P.sectionAt k = O.sectionAt j := by
  obtain ⟨t, ht⟩ := exists_between (P.timeStrict (Fin.castSucc_lt_succ (i := k)))
  have hb : b ≤ P.time k.castSucc := by
    exact P.bottom_eq.ge.trans (P.timeStrict.monotone (Fin.zero_le _))
  have hc : P.time k.succ ≤ c := by
    exact (P.timeStrict.monotone (Fin.le_last _)).trans P.top_eq.le
  have he := no_partition_endpoint_in_slab P k ht
  obtain ⟨j, hj⟩ := partition_exists_slab_of_not_endpoint O
    ⟨hb.trans_lt ht.1, ht.2.trans_le hc⟩ (fun h => he (hsub h))
  have hleft : O.time j.castSucc ≤ P.time k.castSucc := by
    by_contra! h
    exact no_partition_endpoint_in_slab P k ⟨h, hj.1.trans ht.2⟩ (hsub (mem_range_self j.castSucc))
  have hright : P.time k.succ ≤ O.time j.succ := by
    by_contra! h
    exact no_partition_endpoint_in_slab P k ⟨ht.1.trans hj.2, h⟩ (hsub (mem_range_self j.succ))
  refine ⟨j, hleft, hright, Set.ext fun x => ?_⟩
  rw [correction_section_iff_fiber P k ht x, correction_section_iff_fiber O j hj x, hcarrier]

private theorem old_path_at_refined_switch {n : ℕ} {p : Exponent} {A : StructureOperator n}
    {b c l m r : ℝ} {a : Space n × ℝ → HilbertVec n} {q : Space n × ℝ → ℝ}
    {O : CorrectionPartition b c n} {W : CorrectionSlabs p O}
    (hW : IsInteriorCorrection p A O a q W) {i j : Fin O.slabCount}
    (hlm : l < m) (hmr : m < r)
    (hli : O.time i.castSucc ≤ l) (him : m ≤ O.time i.succ)
    (hmj : O.time j.castSucc ≤ m) (hjr : r ≤ O.time j.succ)
    (ti : ClosedTime (O.time i.castSucc) (O.time i.succ))
    (tj : ClosedTime (O.time j.castSucc) (O.time j.succ))
    (hti : ti.val = m) (htj : tj.val = m) :
    ((W j).path tj : Space n → ℝ) =ᵐ[spatialMeasure (O.sectionAt j)]
      (O.sectionAt i).indicator ((W i).path ti : Space n → ℝ) := by
  by_cases h : i = j
  · subst j
    have he : ti = tj := Subtype.ext (hti.trans htj.symm)
    subst tj
    filter_upwards [ae_restrict_mem (μ := volume) (O.isOpen_sectionAt i).measurableSet] with x hx
    rw [indicator_of_mem hx]
  · have hij : i < j := by
      by_contra! hji
      have hji' : j.succ ≤ i.castSucc := by
        change j.val + 1 ≤ i.val
        have hne := Fin.val_ne_of_ne h
        change j.val ≤ i.val at hji
        omega
      exact (not_lt_of_ge ((O.timeStrict.monotone hji').trans hli)) (hlm.trans (hmr.trans_le hjr))
    have hj' : i.succ ≤ j.castSucc := by
      change i.val + 1 ≤ j.val
      exact hij
    have he : O.time i.succ = O.time j.castSucc :=
      (O.timeStrict.monotone hj').antisymm (hmj.trans him)
    have hnext : i.val + 1 = j.val := congrArg Fin.val (O.timeStrict.injective he)
    have hiEnd : ti = terminalTime (O.timeStrict (Fin.castSucc_lt_succ (i := i))) :=
      Subtype.ext (hti.trans (him.antisymm ((O.timeStrict.monotone hj').trans hmj)))
    have hjStart : tj = initialTime (O.timeStrict (Fin.castSucc_lt_succ (i := j))) :=
      Subtype.ext (htj.trans ((him.trans (O.timeStrict.monotone hj')).antisymm hmj))
    rw [hiEnd, hjStart]
    exact hW.2.2 i j hnext

private theorem refined_correction_slabs {n : ℕ} {p : Exponent} {A : StructureOperator n}
    {b c : ℝ} {a : Space n × ℝ → HilbertVec n} {q : Space n × ℝ → ℝ}
    (O P : CorrectionPartition b c n) (W : CorrectionSlabs p O)
    (hW : IsInteriorCorrection p A O a q W) (hcarrier : P.carrier = O.carrier)
    (hsub : range O.time ⊆ range P.time) :
    ∃ V : CorrectionSlabs p P, IsInteriorCorrection p A P a q V ∧
      ∀ k : Fin P.slabCount, ∃ j : Fin O.slabCount, O.time j.castSucc ≤ P.time k.castSucc ∧
        P.time k.succ ≤ O.time j.succ ∧ P.sectionAt k = O.sectionAt j ∧
        ∀ (t : ClosedTime (P.time k.castSucc) (P.time k.succ))
          (t' : ClosedTime (O.time j.castSucc) (O.time j.succ)), t.val = t'.val →
          ((V k).path t : Space n → ℝ) =ᵐ[spatialMeasure (P.sectionAt k)]
            ((W j).path t' : Space n → ℝ) := by
  classical
  choose j hleft hright hsec using refine_slab_section O P hcarrier hsub
  choose V hsolve hpath using fun k =>
    restrict_correction_slab_spec (hE := P.isOpen_sectionAt k) (hsec k) (hleft k) (hright k)
      A a q (W (j k)) (hW.1 (j k))
  have hP (k : Fin P.slabCount) : P.time k.castSucc < P.time k.succ :=
    P.timeStrict (Fin.castSucc_lt_succ (i := k))
  have hO (k : Fin O.slabCount) : O.time k.castSucc < O.time k.succ :=
    O.timeStrict (Fin.castSucc_lt_succ (i := k))
  refine ⟨V, ⟨hsolve, ?_, ?_⟩, fun k => ⟨j k, hleft k, hright k, hsec k, hpath k⟩⟩
  · intro k hk
    have hk0 : k.castSucc = 0 := Fin.ext hk
    have hb : P.time k.castSucc = b := (congrArg P.time hk0).trans P.bottom_eq
    have hjle : O.time (j k).castSucc ≤ O.time 0 :=
      (hleft k).trans (hb.trans O.bottom_eq.symm).le
    have hj0 : (j k).val = 0 := by
      have hval := O.timeStrict.le_iff_le.mp hjle
      change (j k).val ≤ 0 at hval
      exact Nat.eq_zero_of_le_zero hval
    have hjb : O.time (j k).castSucc = b :=
      (congrArg O.time (Fin.ext hj0)).trans O.bottom_eq
    apply Lp.ext
    have he := hpath k (initialTime (hP k)) (initialTime (hO (j k))) (hb.trans hjb.symm)
    rw [hW.2.1 (j k) hj0] at he
    have hzero : (fun _ : Space n => (0 : ℝ)) =ᵐ[spatialMeasure (P.sectionAt k)]
        ((0 : ValueLp (O.sectionAt (j k))) : Space n → ℝ) := by
      rw [hsec k]
      exact (Lp.coeFn_zero ℝ 2 (spatialMeasure (O.sectionAt (j k)))).symm
    exact (he.trans hzero.symm).trans (Lp.coeFn_zero ℝ 2 _).symm
  · intro k k' hkk'
    have htime : P.time k.succ = P.time k'.castSucc := congrArg P.time (Fin.ext hkk')
    let t := terminalTime (hP k)
    let t' := initialTime (hP k')
    let ti := closedWindowInclusion (hleft k) (hright k) t
    let tj := closedWindowInclusion (hleft k') (hright k') t'
    have htrace := old_path_at_refined_switch hW (hP k) (htime.symm ▸ hP k')
      (hleft k) (hright k) (htime.symm ▸ hleft k') (hright k') ti tj rfl htime.symm
    have hleftpath := hpath k t ti rfl
    have hrightpath := hpath k' t' tj rfl
    have hmask := zeroExtension_indicator_ae (hoU := P.isOpen_sectionAt k)
      (D := P.sectionAt k') hleftpath
    have htrace' :
        ((W (j k')).path tj : Space n → ℝ) =ᵐ[spatialMeasure (P.sectionAt k')]
          (P.sectionAt k).indicator ((W (j k)).path ti : Space n → ℝ) := by
      simpa only [hsec k, hsec k'] using htrace
    exact hrightpath.trans (htrace'.trans hmask.symm)

/-- The sorted union of switching times refines both corrections and preserves all slab traces. -/
theorem exists_aligned_correction_partitions {n : ℕ} (p : Exponent) (A : StructureOperator n)
    {b c : ℝ} (a : (Space n × ℝ → HilbertVec n)) (q : (Space n × ℝ → ℝ))
    (O₁ : CorrectionPartition b c n) (W₁ : CorrectionSlabs p O₁)
    (hW₁ : IsInteriorCorrection p A O₁ a q W₁) (O₂ : CorrectionPartition b c n)
    (W₂ : CorrectionSlabs p O₂) (hW₂ : IsInteriorCorrection p A O₂ a q W₂)
    (hsub : O₁.carrier ⊆ O₂.carrier) :
    ∃ (P₁ P₂ : CorrectionPartition b c n) (V₁ : CorrectionSlabs p P₁) (V₂ : CorrectionSlabs p P₂),
      P₁.carrier = O₁.carrier ∧ P₂.carrier = O₂.carrier ∧
      Set.range P₁.time = Set.range O₁.time ∪ Set.range O₂.time ∧
      Set.range P₂.time = Set.range P₁.time ∧
      (∀ (i : Fin P₁.slabCount) (j : Fin P₂.slabCount),
        P₁.time i.castSucc = P₂.time j.castSucc → P₁.sectionAt i ⊆ P₂.sectionAt j) ∧
      (∀ k : Fin P₁.slabCount, ∃ j : Fin O₁.slabCount,
        O₁.time j.castSucc ≤ P₁.time k.castSucc ∧ P₁.time k.succ ≤ O₁.time j.succ ∧
        P₁.sectionAt k = O₁.sectionAt j ∧
        ∀ (t : ClosedTime (P₁.time k.castSucc) (P₁.time k.succ))
          (t' : ClosedTime (O₁.time j.castSucc) (O₁.time j.succ)), t.val = t'.val →
          ((V₁ k).path t : Space n → ℝ) =ᵐ[spatialMeasure (P₁.sectionAt k)]
            ((W₁ j).path t' : Space n → ℝ)) ∧
      (∀ k : Fin P₂.slabCount, ∃ j : Fin O₂.slabCount,
        O₂.time j.castSucc ≤ P₂.time k.castSucc ∧ P₂.time k.succ ≤ O₂.time j.succ ∧
        P₂.sectionAt k = O₂.sectionAt j ∧
        ∀ (t : ClosedTime (P₂.time k.castSucc) (P₂.time k.succ))
          (t' : ClosedTime (O₂.time j.castSucc) (O₂.time j.succ)), t.val = t'.val →
          ((V₂ k).path t : Space n → ℝ) =ᵐ[spatialMeasure (P₂.sectionAt k)]
            ((W₂ j).path t' : Space n → ℝ)) ∧
      IsInteriorCorrection p A P₁ a q V₁ ∧ IsInteriorCorrection p A P₂ a q V₂ := by
  classical
  let S := Finset.univ.image O₁.time ∪ Finset.univ.image O₂.time
  have hS : (↑S : Set ℝ) = range O₁.time ∪ range O₂.time := by simp [S]
  have hb : b ∈ S := by
    change b ∈ (↑S : Set ℝ)
    rw [hS]
    exact Or.inl ⟨0, O₁.bottom_eq⟩
  have hc : c ∈ S := by
    change c ∈ (↑S : Set ℝ)
    rw [hS]
    exact Or.inl ⟨Fin.last _, O₁.top_eq⟩
  have hSbounds : (↑S : Set ℝ) ⊆ Icc b c := by
    have hbounds (O : CorrectionPartition b c n) (i : Fin (O.slabCount + 1)) :
        O.time i ∈ Icc b c :=
      ⟨O.bottom_eq.ge.trans (O.timeStrict.monotone (Fin.zero_le _)),
        (O.timeStrict.monotone (Fin.le_last _)).trans O.top_eq.le⟩
    rw [hS]
    rintro x (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact hbounds O₁ i
    · exact hbounds O₂ j
  let m := S.card - 1
  have hm : S.card = m + 1 := by
    have := Finset.card_pos.mpr ⟨b, hb⟩
    dsimp [m]
    omega
  let T := S.orderEmbOfFin hm
  have hT : range T = ↑S := Finset.range_orderEmbOfFin S hm
  obtain ⟨i, hi⟩ : b ∈ range T := hT.symm ▸ hb
  obtain ⟨j, hj⟩ : c ∈ range T := hT.symm ▸ hc
  have hbot : T 0 = b := le_antisymm ((T.monotone (Fin.zero_le i)).trans hi.le)
    (hSbounds (hT ▸ mem_range_self 0)).1
  have htop : T (Fin.last m) = c := le_antisymm
    (hSbounds (hT ▸ mem_range_self (Fin.last m))).2
    (hj.ge.trans (T.monotone (Fin.le_last j)))
  have ht₁ : range O₁.time ⊆ range T := by rw [hT, hS]; exact subset_union_left
  have ht₂ : range O₂.time ⊆ range T := by rw [hT, hS]; exact subset_union_right
  let P₁ := refineCorrectionPartition O₁ T T.strictMono hbot htop ht₁
  let P₂ := refineCorrectionPartition O₂ T T.strictMono hbot htop ht₂
  obtain ⟨V₁, hv₁, hpath₁⟩ := refined_correction_slabs O₁ P₁ W₁ hW₁ rfl ht₁
  obtain ⟨V₂, hv₂, hpath₂⟩ := refined_correction_slabs O₂ P₂ W₂ hW₂ rfl ht₂
  refine ⟨P₁, P₂, V₁, V₂, rfl, rfl, hT.trans hS, rfl, ?_, hpath₁, hpath₂, hv₁, hv₂⟩
  intro i j hij
  have hij' : i = j := Fin.castSucc_inj.mp (T.injective hij)
  subst j
  obtain ⟨t, ht⟩ := exists_between (T.strictMono (Fin.castSucc_lt_succ (i := i)))
  intro x hx
  exact (correction_section_iff_fiber P₂ i ht x).mpr
    (hsub ((correction_section_iff_fiber P₁ i ht x).mp hx))

section TruncationTest

open scoped NNReal BoundedContinuousFunction

open FunctionSpaces (ValueLp spatialMeasure)
open FunctionSpaces.Evolution
open FunctionSpaces.Internal.Evolution
open FunctionSpaces.Internal.Evolution.AbstractEnergy (hToDual hToDual_apply)
open Regularity.Internal.LocalEnergy.Nonlinear.Time (primitiveL1 primitivePairing primitiveEnergy
  continuous_primitiveL1 primitivePairing_primitiveL1 primitive_sub_bounds)
open Coefficient.Internal (HasPivotDerivative bochnerTimeDifferenceQuotients)

/-- Quotients of the smooth weight converge in the primitive pairing for both
the current and the translated continuous state. -/
private theorem weighted_correction_limit {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (B : Y →L[ℝ] X →L[ℝ] ℝ)
    {q : ℝ → Y} (hq : Differentiable ℝ q) {K : ℝ≥0} (hK : LipschitzWith K q)
    {R : ℝ → X} (hR : Continuous R) {s t : ℝ} (a : ℝ → ℝ)
    (ha : Tendsto a (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun h : ℝ =>
      ∫ x in Icc s t, B (h⁻¹ • (q (x+h) - q x)) (R (x + a h)))
      (𝓝[>] 0) (𝓝 (∫ x in Icc s t, B (deriv q x) (R x))) := by
  let μ := volume.restrict (Icc s t)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hR.continuousOn (s := Icc (s-1) (t+1)))
  have haSmall : ∀ᶠ h in 𝓝[>] (0 : ℝ), a h ∈ Ioo (-1 : ℝ) 1 :=
    ha (Ioo_mem_nhds (by norm_num) (by norm_num))
  apply tendsto_integral_filter_of_dominated_convergence (μ := μ) (fun _ => ‖B‖ * K * C)
  · exact Eventually.of_forall fun h => ((B.continuous.comp (((hq.continuous.comp
          (continuous_add_const h)).sub hq.continuous).const_smul h⁻¹)).clm_apply
        (hR.comp (continuous_add_const (a h)))).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin, haSmall] with h hh hsmall
    have hh' : 0 < h := hh
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with x hx
    have hr := hC (x + a h) ⟨by linarith only [hx.1, hsmall.1],
      by linarith only [hx.2, hsmall.2]⟩
    have hdiff : ‖q (x+h) - q x‖ ≤ (K : ℝ) * h := by
      simpa only [dist_eq_norm, add_sub_cancel_left, Real.norm_of_nonneg hh'.le] using hK.dist_le_mul (x+h) x
    have hquot : ‖h⁻¹ • (q (x+h) - q x)‖ ≤ (K : ℝ) := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh'.le)]
      calc
        _ ≤ h⁻¹ * ((K : ℝ) * h) := mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr hh'.le)
        _ = _ := by field_simp
    calc
      _ ≤ ‖B (h⁻¹ • (q (x+h) - q x))‖ * ‖R (x + a h)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖B‖ * K) * C := mul_le_mul
        ((B.le_opNorm _).trans (mul_le_mul_of_nonneg_left hquot (norm_nonneg B))) hr
        (norm_nonneg _) (by positivity)
  · exact integrable_const _
  · exact ae_of_all _ fun x => by
      have hRlim : Tendsto (fun h => R (x + a h)) (𝓝[>] 0) (𝓝 (R x)) :=
        (hR.tendsto x).comp (by simpa only [add_zero] using tendsto_const_nhds.add ha)
      have hd := (hq x).hasDerivAt.tendsto_slope_zero_right
      have hB : Continuous (fun z : Y × X => B z.1 z.2) :=
        (B.continuous.comp continuous_fst).clm_apply continuous_snd
      exact (hB.tendsto _).comp (hd.prodMk_nhds hRlim)

/-- The weighted convex primitive increment on a compact interior time window.
The two spatial convexity inequalities use tests at the current and shifted times. -/
public theorem weighted_pivot_increment {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {D : Set (Space n)} [IsFiniteMeasure (spatialMeasure D)] {b c : ℝ} (hbc : b < c)
    (p : Exponent) (j : V →L[ℝ] ValueLp D) (Z : HPath D b c)
    {d : Time b c → StrongDual ℝ V} (hd : MemLp d p.dual.q (timeMeasure b c))
    (hder : HasPivotDerivative j Z d)
    {w : Time b c → V} (hw : MemLp w p.q (timeMeasure b c))
    {J G : ℝ → ℝ} {M : ℝ≥0} (hJ : ∀ r, HasDerivAt J (G r) r)
    (hG : LipschitzWith M G) (hm : Monotone G)
    {q : ℝ → Space n →ᵇ ℝ} (hq : ContDiff ℝ 1 q) {K : ℝ≥0} (hqL : LipschitzWith K q)
    (hq₀ : ∀ r x, 0 ≤ q r x)
    (hwv : ∀ᵐ τ ∂timeMeasure b c, (j (w τ) : Space n → ℝ) =ᵐ[spatialMeasure D]
      fun x => q τ.val x * G (Z.interior τ x))
    {s t : ℝ} (hbs : b < s) (hst : s ≤ t) (htc : t < c) :
    let z := fun r => Z (projIcc b c hbc.le r)
    let R := fun r => primitiveL1 hJ hG (z r)
    let F := fun r => primitivePairing (q r) (R r)
    F t - F s = ∫ x in Icc s t,
      IntervalPartition.zeroExtend d x (IntervalPartition.zeroExtend w x) +
        primitivePairing (deriv q x) (R x) := by
  let z := fun r => Z (projIcc b c hbc.le r)
  let R := fun r => primitiveL1 hJ hG (z r)
  let B := primitivePairing (μ := spatialMeasure D)
  let F := fun r => B (q r) (R r)
  let W := IntervalPartition.zeroExtend w
  let Dd := IntervalPartition.zeroExtend d
  let μ := volume.restrict (Icc s t)
  let Q := fun (h x : ℝ) => h⁻¹ • hToDual j (z (x+h) - z x)
  let S := fun (h x : ℝ) => W (x+h)
  let E := fun (h x : ℝ) => h⁻¹ * (F (x+h) - F x)
  let C₀ := fun (h x : ℝ) => B (h⁻¹ • (q (x+h) - q x)) (R x)
  let C₁ := fun (h x : ℝ) => B (h⁻¹ • (q (x+h) - q x)) (R (x+h))
  let C := fun x => B (deriv q x) (R x)
  change F t - F s = ∫ x, Dd x (W x) + C x ∂μ
  have hz : Continuous z := Z.continuous.comp continuous_projIcc
  have hR : Continuous R := (continuous_primitiveL1 hJ hG hm).comp hz
  have hF : Continuous F := (B.continuous.comp hq.continuous).clm_apply hR
  have hW : MemLp W p.q volume := Internal.evolution_timeZeroExtend_memLp hw
  have hD : MemLp Dd p.dual.q volume := Internal.evolution_timeZeroExtend_memLp hd
  have hWμ : MemLp W p.q μ := hW.restrict _
  have hDμ : MemLp Dd p.dual.q μ := hD.restrict _
  have hQ (h : ℝ) : MemLp (Q h) p.dual.q μ :=
    Internal.evolution_continuous_memLp_on_Icc (by dsimp only [Q]; fun_prop) s t p.dual.q
  have hS (h : ℝ) : MemLp (S h) p.q μ :=
    (hW.comp_measurePreserving (measurePreserving_add_right volume h)).restrict _
  have hQl : Tendsto (fun h => eLpNorm (Q h - Dd) p.dual.q μ) (𝓝[>] 0) (𝓝 0) :=
    Internal.evolution_continuousPivot_difference hbc p j Z hd hder hbs hst htc
  have hSl : Tendsto (fun h => eLpNorm (S h - W) p.q μ) (𝓝[>] 0) (𝓝 0) :=
    ((bochnerTimeDifferenceQuotients b c hbc p.q p.q_one_lt.le p.q_lt_top.ne).2
      W (hW.restrict _) s t hbs hst htc).mono_left nhdsWithin_le_nhds
  have hlow := Internal.evolution_dual_pairing_integral_tendsto p hWμ hDμ (fun _ => hWμ) hQ
    (by simpa only [sub_self, eLpNorm_zero] using tendsto_const_nhds) hQl
  have hupp := Internal.evolution_dual_pairing_integral_tendsto p hWμ hDμ hS hQ hSl hQl
  have hC₀ : Tendsto (fun h => ∫ x, C₀ h x ∂μ) (𝓝[>] 0) (𝓝 (∫ x, C x ∂μ)) := by
    simpa only [C₀, C, add_zero] using weighted_correction_limit B
      (hq.differentiable (by norm_num)) hqL hR (s := s) (t := t) (fun _ => 0) tendsto_const_nhds
  have hC₁ : Tendsto (fun h => ∫ x, C₁ h x ∂μ) (𝓝[>] 0) (𝓝 (∫ x, C x ∂μ)) :=
    weighted_correction_limit B (hq.differentiable (by norm_num)) hqL hR id nhdsWithin_le_nhds
  have hCint : Integrable C μ :=
    (Internal.evolution_continuous_memLp_on_Icc ((B.continuous.comp
      (contDiff_one_iff_deriv.mp hq).2).clm_apply hR) s t 1).integrable le_rfl
  have hlim := Internal.evolution_integral_scalar_quotient_limit hF hst
  have hval : ∀ᵐ r ∂(volume : Measure ℝ), r ∈ Ioo b c →
      (j (W r) : Space n → ℝ) =ᵐ[spatialMeasure D] fun x => q r x * G (z r x) := by
    apply ae_mem_Ioo_imp_of_ae_timeMeasure
    filter_upwards [hwv] with τ hτ
    rw [show W τ.val = w τ from Internal.evolution_timeZeroExtend_coe w τ,
      show z τ.val = Z.interior τ from congrArg Z (projIcc_of_mem hbc.le
        (show τ.val ∈ Icc b c from (Time.toClosed τ).property))]
    exact hτ
  have hbounds (x y : ℝ) (v₀ v₁ : V)
      (hv₀ : (j v₀ : Space n → ℝ) =ᵐ[spatialMeasure D] fun ξ => q x ξ * G (z x ξ))
      (hv₁ : (j v₁ : Space n → ℝ) =ᵐ[spatialMeasure D] fun ξ => q y ξ * G (z y ξ)) :
      inner ℝ (z y - z x) (j v₀) ≤ B (q x) (R y) - B (q x) (R x) ∧
        B (q y) (R y) - B (q y) (R x) ≤ inner ℝ (z y - z x) (j v₁) := by
    simp only [B, R, primitivePairing_primitiveL1, primitiveEnergy, L2.inner_def]
    have hi (r u : ℝ) : Integrable (fun ξ => q r ξ * J (z u ξ)) (spatialMeasure D) := by
      apply (Regularity.Internal.LocalEnergy.Nonlinear.Time.integrable_primitive hJ hG (z u)).bdd_mul
        (q r).continuous.aestronglyMeasurable
      exact ae_of_all _ fun ξ => (q r).norm_coe_le_norm ξ
    have hip (v : V) := L2.integrable_inner (𝕜 := ℝ) (z y - z x) (j v)
    rw [← integral_sub (hi x y) (hi x x), ← integral_sub (hi y y) (hi y x)]
    constructor
    · apply integral_mono_ae (hip v₀) ((hi x y).sub (hi x x))
      filter_upwards [hv₀, Lp.coeFn_sub (z y) (z x)] with ξ hv hsub
      simp only [Real.inner_apply, hv, hsub, Pi.sub_apply, mul_left_comm (z y ξ - z x ξ),
        mul_comm (z y ξ - z x ξ), ← mul_sub]
      exact mul_le_mul_of_nonneg_left (primitive_sub_bounds hJ hm (z y ξ) (z x ξ)).1 (hq₀ x ξ)
    · apply integral_mono_ae ((hi y y).sub (hi y x)) (hip v₁)
      filter_upwards [hv₁, Lp.coeFn_sub (z y) (z x)] with ξ hv hsub
      simp only [Real.inner_apply, hv, hsub, Pi.sub_apply, mul_left_comm (z y ξ - z x ξ),
        mul_comm (z y ξ - z x ξ), ← mul_sub]
      exact mul_le_mul_of_nonneg_left (primitive_sub_bounds hJ hm (z y ξ) (z x ξ)).2 (hq₀ y ξ)
  have hevent : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      (∫ x, Q h x (W x) + C₁ h x ∂μ) ≤ ∫ x, E h x ∂μ ∧
      (∫ x, E h x ∂μ) ≤ ∫ x, Q h x (S h x) + C₀ h x ∂μ := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr htc))] with h hh hsmall
    have hpos : 0 < h := hh
    have hsmall' : h < c - t := hsmall
    have hshift := (measurePreserving_add_right volume h).quasiMeasurePreserving.ae hval
    have hpt : ∀ᵐ x ∂μ, Q h x (W x) + C₁ h x ≤ E h x ∧ E h x ≤ Q h x (S h x) + C₀ h x := by
      filter_upwards [ae_restrict_of_ae hval, ae_restrict_of_ae hshift,
        ae_restrict_mem measurableSet_Icc] with x hx hy hxt
      have h₀ : x ∈ Ioo b c := ⟨hbs.trans_le hxt.1, hxt.2.trans_lt htc⟩
      have h₁ : x+h ∈ Ioo b c := ⟨by linarith [h₀.1], by linarith [hxt.2]⟩
      obtain ⟨hl, hu⟩ := hbounds x (x+h) (W x) (W (x+h)) (hx h₀) (hy h₁)
      simp only [inner_sub_left] at hl hu
      dsimp only [Q, S, E, C₀, C₁, F]
      simp only [smul_apply, smul_eq_mul, hToDual_apply, map_smul, map_sub, sub_apply, ← mul_add]
      exact ⟨mul_le_mul_of_nonneg_left (by linarith only [hl]) (inv_nonneg.mpr hpos.le),
        mul_le_mul_of_nonneg_left (by linarith only [hu]) (inv_nonneg.mpr hpos.le)⟩
    have hQi₀ := Internal.evolution_dual_pairing_integrable p hWμ (hQ h)
    have hQi₁ := Internal.evolution_dual_pairing_integrable p (hS h) (hQ h)
    have hCi₀ : Integrable (C₀ h) μ :=
      (Internal.evolution_continuous_memLp_on_Icc (by dsimp only [C₀]; fun_prop) s t 1).integrable le_rfl
    have hCi₁ : Integrable (C₁ h) μ :=
      (Internal.evolution_continuous_memLp_on_Icc (by dsimp only [C₁]; fun_prop) s t 1).integrable le_rfl
    have hEi : Integrable (E h) μ :=
      (Internal.evolution_continuous_memLp_on_Icc (by dsimp only [E]; fun_prop) s t 1).integrable le_rfl
    exact ⟨integral_mono_ae (hQi₀.add hCi₁) hEi (hpt.mono fun _ hx => hx.1),
      integral_mono_ae hEi (hQi₁.add hCi₀) (hpt.mono fun _ hx => hx.2)⟩
  have hI₀ (h : ℝ) : Integrable (C₀ h) μ :=
    (Internal.evolution_continuous_memLp_on_Icc (by dsimp only [C₀]; fun_prop) s t 1).integrable le_rfl
  have hI₁ (h : ℝ) : Integrable (C₁ h) μ :=
    (Internal.evolution_continuous_memLp_on_Icc (by dsimp only [C₁]; fun_prop) s t 1).integrable le_rfl
  have hpair := tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (f := fun h => ∫ x, E h x ∂μ) (hlow.add hC₁) (hupp.add hC₀)
    (hevent.mono fun h hh => by
      rw [← integral_add (Internal.evolution_dual_pairing_integrable p hWμ (hQ h)) (hI₁ h)]
      exact hh.1)
    (hevent.mono fun h hh => by
      rw [← integral_add (Internal.evolution_dual_pairing_integrable p (hS h) (hQ h)) (hI₀ h)]
      exact hh.2)
  rw [integral_add (Internal.evolution_dual_pairing_integrable p hWμ hDμ) hCint]
  exact tendsto_nhds_unique hlim hpair

open Obstacle.Internal
  (sourceMixedNegativeLevelPart sourceMixedNegativeLevelPart_spec
    sourceMixedNegativeLevelPart_continuous)
open FunctionSpaces.Internal (sourceMixedGraph_norm)

private noncomputable def truncationClass {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    {D : Set (Space n)} (hD : IsOpen D) (ε : ℝ) (hε : 0 < ε) (v : MixedGraph p hD) :
    MixedGraph p hD :=
  ε⁻¹ • (sourceMixedNegativeLevelPart hn p hD ⟨0, Set.mem_Ici.mpr (le_refl (0 : ℝ))⟩ v -
    sourceMixedNegativeLevelPart hn p hD ⟨ε, hε.le⟩ v)

private theorem truncation_class_value {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    {D : Set (Space n)} (hD : IsOpen D) (ε : ℝ) (hε : 0 < ε) (v : MixedGraph p hD) :
    ((truncationClass hn p hD ε hε v).val.snd : Space n → ℝ) =ᵐ[spatialMeasure D]
      fun x => zeroExtensionTruncation ε (v.val.snd x) := by
  let L := sourceMixedNegativeLevelPart hn p hD ⟨0, Set.mem_Ici.mpr (le_refl (0 : ℝ))⟩ v
  let R := sourceMixedNegativeLevelPart hn p hD ⟨ε, hε.le⟩ v
  change (↑(ε⁻¹ • (L.val.snd - R.val.snd)) : Space n → ℝ) =ᵐ[spatialMeasure D] _
  filter_upwards [Lp.coeFn_smul ε⁻¹ (L.val.snd - R.val.snd), Lp.coeFn_sub L.val.snd R.val.snd,
    (sourceMixedNegativeLevelPart_spec hn p hD ⟨0, Set.mem_Ici.mpr (le_refl (0 : ℝ))⟩ v).1,
    (sourceMixedNegativeLevelPart_spec hn p hD ⟨ε, hε.le⟩ v).1] with x hx hsub hL hR
  change L.val.snd x = _ at hL
  change R.val.snd x = _ at hR
  rw [hx, Pi.smul_apply, smul_eq_mul, hsub, Pi.sub_apply, hL, hR]
  simp only [neg_zero, zero_sub, zeroExtensionTruncation, positivePart]
  let r := v.val.snd x
  change ε⁻¹ * (max (-r) 0 - max (-ε-r) 0) = min 1 (max (-r) 0 / ε)
  rcases le_total (-r) 0 with hr | hr
  · rw [max_eq_right hr, max_eq_right (by linarith only [hε, hr] : -ε-r ≤ 0)]
    simp
  · rw [max_eq_left hr]
    rcases le_total (-r) ε with hrε | hrε
    · rw [max_eq_right (by linarith only [hrε] : -ε-r ≤ 0), sub_zero,
        min_eq_right ((div_le_one hε).mpr hrε), div_eq_mul_inv, mul_comm]
    · rw [max_eq_left (by linarith only [hrε] : 0 ≤ -ε-r),
        show -r - (-ε-r) = ε by ring, inv_mul_cancel₀ hε.ne',
        min_eq_left ((one_le_div hε).mpr hrε)]

private theorem truncation_class_memLp {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {b c : ℝ} (ε : ℝ) (hε : 0 < ε) {v : Time b c → MixedGraph p hD}
    (hv : MemLp v p.q (timeMeasure b c)) :
    MemLp (fun t => truncationClass hn p hD ε hε (v t)) p.q (timeMeasure b c) := by
  have hm (r : Ici (0 : ℝ)) :
      MemLp (fun t => sourceMixedNegativeLevelPart hn p hD r (v t)) p.q (timeMeasure b c) := by
    have hc : Continuous (sourceMixedNegativeLevelPart hn p hD r) :=
      (sourceMixedNegativeLevelPart_continuous hn p hD hDb).comp (continuous_const.prodMk continuous_id)
    exact hv.of_le (hc.comp_aestronglyMeasurable hv.aestronglyMeasurable)
      (ae_of_all _ fun t => (sourceMixedNegativeLevelPart_spec hn p hD r (v t)).2.2.2)
  exact ((hm ⟨0, Set.mem_Ici.mpr (le_refl (0 : ℝ))⟩).sub (hm ⟨ε, hε.le⟩)).const_smul ε⁻¹

public theorem truncationPrimitive_hasDerivAt (ε s : ℝ) :
    HasDerivAt (zeroExtensionPrimitive ε) (zeroExtensionTruncation ε s) s := by
  have hc : Continuous (zeroExtensionTruncation ε) :=
    continuous_const.min (((continuous_neg : Continuous fun r : ℝ => -r).max
      continuous_const).div_const ε)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

public noncomputable def truncationSlope (ε r : ℝ) : ℝ :=
  if r < -ε then 0 else if r < 0 then -ε⁻¹ else 0

private theorem truncation_class_gradient {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    {D : Set (Space n)} (hD : IsOpen D) (ε : ℝ) (hε : 0 < ε) (v : MixedGraph p hD) :
    ((truncationClass hn p hD ε hε v).val.fst.val.snd : Space n → HilbertVec n)
      =ᵐ[spatialMeasure D] fun x => truncationSlope ε (v.val.snd x) • v.val.fst.val.snd x := by
  let L := sourceMixedNegativeLevelPart hn p hD ⟨0, Set.mem_Ici.mpr (le_refl (0 : ℝ))⟩ v
  let R := sourceMixedNegativeLevelPart hn p hD ⟨ε, hε.le⟩ v
  change (↑(ε⁻¹ • (L.val.fst.val.snd - R.val.fst.val.snd)) : Space n → HilbertVec n)
    =ᵐ[spatialMeasure D] _
  filter_upwards [Lp.coeFn_smul ε⁻¹ (L.val.fst.val.snd - R.val.fst.val.snd),
    Lp.coeFn_sub L.val.fst.val.snd R.val.fst.val.snd,
    (sourceMixedNegativeLevelPart_spec hn p hD ⟨0, Set.mem_Ici.mpr (le_refl (0 : ℝ))⟩ v).2.2.1,
    (sourceMixedNegativeLevelPart_spec hn p hD ⟨ε, hε.le⟩ v).2.2.1] with x hx hsub hL hR
  change L.val.fst.val.snd x = _ at hL
  change R.val.fst.val.snd x = _ at hR
  rw [hx, Pi.smul_apply, hsub, Pi.sub_apply, hL, hR]
  simp only [neg_zero]
  by_cases hr : v.val.snd x < -ε
  · have hn := hr.trans (neg_neg_of_pos hε)
    simp [truncationSlope, hr, hn]
  · by_cases hn : v.val.snd x < 0
    · simp [truncationSlope, hr, hn, neg_smul]
    · simp [truncationSlope, hr, hn]

/-- Apply the smooth space-time multiplier to the normalized zero-trace cap. -/
public theorem weighted_truncation_profile {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {b c : ℝ} (W : CorrectionSlab p hD b c) {U : Set (Space n × ℝ)}
    (φ : Analysis.smoothTestSubmodule U) (ε : ℝ) (hε : 0 < ε) :
    ∃ s : Time b c → MixedGraph p hD, MemLp s p.q (timeMeasure b c) ∧
      (∀ᵐ t ∂timeMeasure b c, (fun x => (s t).val.snd x) =ᵐ[spatialMeasure D]
        fun x => φ.val (x,t.val) * zeroExtensionTruncation ε (W.value (x,t.val))) ∧
      (∀ᵐ t ∂timeMeasure b c, ((s t).val.fst.val.snd : Space n → HilbertVec n)
        =ᵐ[spatialMeasure D] fun x =>
          (φ.val (x,t.val) * truncationSlope ε (W.value (x,t.val))) • W.gradient (x,t.val) +
          zeroExtensionTruncation ε (W.value (x,t.val)) •
            Equation.LocalEnergy.Weak.testSpatialGradient φ.val (x,t.val)) := by
  let v (t : Time b c) := truncationClass hn p hD ε hε (W.profile t)
  let μ := spatialMeasure D
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  have hv := truncation_class_memLp hn p hD hDb ε hε W.profile_memLp
  have hone : MemLp (fun _ : Space n => (1 : ℝ)) 2 μ := memLp_const _
  have hvbound (t : Time b c) :
      ‖FunctionSpaces.Internal.sourceMixedInclusion p hD (v t)‖ ≤ ‖hone.toLp _‖ := by
    change ‖(v t).val.snd‖ ≤ _
    have hbound : ∀ᵐ x ∂μ, ‖(v t).val.snd x‖ ≤ ‖(1 : ℝ)‖ := by
      filter_upwards [truncation_class_value hn p hD ε hε (W.profile t)] with x hx
      rw [hx, zeroExtensionTruncation, Real.norm_of_nonneg (le_min zero_le_one
        (div_nonneg (le_max_right _ _) hε.le)), norm_one]
      exact min_le_left _ _
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp hone)]
    exact ENNReal.toReal_mono hone.eLpNorm_lt_top.ne (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) hbound)
  obtain ⟨s, hs, hsv, hsg⟩ :=
    Dirichlet.Internal.Resolutivity.Dirichlet.bounded_graph_cutoff_mixed_path p hD hDb v hv _ hvbound
      φ.val φ.property.1 φ.property.2.1
  refine ⟨s, hs, ?_, ?_⟩
  · filter_upwards [hsv, W.profile_eq, W.value_eq] with t ht heq hv'
    change (W.profile t).val.snd = W.path.interior t at heq
    filter_upwards [ht, hv', truncation_class_value hn p hD ε hε (W.profile t)] with x hx hy hz
    rw [hx, hz, heq, hy]
  · filter_upwards [hsg, W.profile_eq, W.value_eq, W.gradient_eq] with t ht heq hw hg
    change (W.profile t).val.snd = W.path.interior t at heq
    filter_upwards [ht, hw, hg, truncation_class_value hn p hD ε hε (W.profile t),
      truncation_class_gradient hn p hD ε hε (W.profile t)] with x hx hval hgrad hvx hgx
    apply PiLp.ext
    intro i
    change ((s t).val.fst.val.snd x) i = _
    rw [hx i]
    change (v t).val.snd x = _ at hvx
    change (v t).val.fst.val.snd x = _ at hgx
    rw [hvx, hgx, heq, ← hval, ← hgrad]
    change _ = (φ.val (x,t.val) * truncationSlope ε (W.value (x,t.val))) *
      W.gradient (x,t.val) i + zeroExtensionTruncation ε (W.value (x,t.val)) *
        fderiv ℝ φ.val (x,t.val) (FunctionSpaces.Internal.basisVec i, 0)
    simp only [PiLp.smul_apply, smul_eq_mul, mul_assoc]


open FunctionSpaces.Internal (sourceMixedInclusion)
open Equation.LocalEnergy.Weak (cylinderMeasure testTimeDerivative)
open Equation.Internal.LocalEnergy.Weak (cappedPositivePart cappedPositivePart_lipschitz)
open Regularity.Internal.LocalEnergy.Upper.Energy (compactSection compactSection_C1)

public theorem truncation_slope_lipschitz (ε : ℝ) (hε : 0 < ε) :
    LipschitzWith ε⁻¹.toNNReal (fun r => -zeroExtensionTruncation ε r) := by
  have he (r : ℝ) : cappedPositivePart ε (-r) / ε = zeroExtensionTruncation ε r := by
    rw [cappedPositivePart, ← min_div_div_right hε.le, div_self hε.ne']
    rfl
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h := (cappedPositivePart_lipschitz ε).dist_le_mul (-x) (-y)
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, neg_sub_neg, norm_sub_rev y x] at h
  rw [dist_eq_norm, neg_sub_neg, norm_sub_rev, ← he, ← he, ← sub_div, norm_div,
    Real.norm_of_nonneg hε.le, Real.coe_toNNReal _ (inv_nonneg.mpr hε.le), ← div_eq_inv_mul, dist_eq_norm]
  exact div_le_div_of_nonneg_right h hε.le

public theorem abs_zeroExtensionPrimitive_le (ε : ℝ) (hε : 0 < ε) (x : ℝ) :
    ‖zeroExtensionPrimitive ε x‖ ≤ ‖x‖ := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := x) (C := 1) (f := zeroExtensionTruncation ε) fun r _ => by
      rw [zeroExtensionTruncation, Real.norm_of_nonneg
        (le_min zero_le_one (div_nonneg (le_max_right _ _) hε.le))]
      exact min_le_left _ _
  simpa only [zeroExtensionPrimitive, sub_zero, one_mul, Real.norm_eq_abs] using h

public theorem smooth_test_time_window {n : ℕ} {D : Set (Space n)} {b c : ℝ} (hbc : b < c)
    (φ : Analysis.smoothTestSubmodule (spaceTimeCylinder D b c)) :
    ∃ l r : ℝ, b < l ∧ l ≤ r ∧ r < c ∧
      ∀ z ∈ tsupport φ.val, z.2 ∈ Ioo l r := by
  have hc := φ.property.2.1
  have hsub := φ.property.2.2
  obtain ⟨a, ha, hla⟩ := hc.exists_forall_le'
    (continuous_snd.sub continuous_const).continuousOn (fun z hz => sub_pos.mpr (hsub hz).2.1)
  obtain ⟨d, hd, hld⟩ := hc.exists_forall_le'
    (continuous_const.sub continuous_snd).continuousOn (fun z hz => sub_pos.mpr (hsub hz).2.2)
  let δ := min (min a d) (c-b) / 4
  have hδ : 0 < δ := div_pos (lt_min (lt_min ha hd) (sub_pos.mpr hbc)) (by norm_num)
  have hmin₁ : 4 * δ ≤ min a d := by dsimp [δ]; linarith only [min_le_left (min a d) (c-b)]
  have hmin₂ : 4 * δ ≤ c - b := by dsimp [δ]; linarith only [min_le_right (min a d) (c-b)]
  refine ⟨b + δ, c - δ, by linarith only [hδ], by linarith only [hδ, hmin₂],
    by linarith only [hδ], fun z hz => ?_⟩
  have ha' : a ≤ z.2 - b := hla z hz
  have hd' : d ≤ c - z.2 := hld z hz
  exact ⟨by linarith only [hδ, hmin₁, min_le_left a d, ha'],
    by linarith only [hδ, hmin₁, min_le_right a d, hd']⟩

public theorem truncation_primitive_fubini {n : ℕ} (p : Exponent)
    {D : Set (Space n)} {b c : ℝ} (hDb : Bornology.IsBounded D)
    {w : Space n × ℝ → ℝ} (hw : MemLp w p.q (cylinderMeasure D b c))
    {ψ : Space n × ℝ → ℝ} (hψ : Continuous ψ) {C : ℝ} (hC₀ : 0 ≤ C)
    (hC : ∀ z, ‖ψ z‖ ≤ C) (ε : ℝ) (hε : 0 < ε) :
    (∫ τ : Time b c, ∫ x in D, ψ (x,τ.val) * zeroExtensionPrimitive ε (w (x,τ.val)) ∂volume
      ∂timeMeasure b c) =
      ∫ z in spaceTimeCylinder D b c, ψ z * zeroExtensionPrimitive ε (w z) := by
  let μ := spatialMeasure D
  let H := fun z => ψ z * zeroExtensionPrimitive ε (w z)
  have hμ : cylinderMeasure D b c = volume.restrict (spaceTimeCylinder D b c) := by
    rw [cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
    rfl
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo b c)) :=
    isFiniteMeasure_restrict.mpr (Metric.isBounded_Ioo b c).measure_lt_top.ne
  let : IsFiniteMeasure (cylinderMeasure D b c) :=
    inferInstanceAs (IsFiniteMeasure (μ.prod (volume.restrict (Ioo b c))))
  have hJ : Continuous (zeroExtensionPrimitive ε) :=
    continuous_iff_continuousAt.mpr fun x => (truncationPrimitive_hasDerivAt ε x).continuousAt
  have hH : Integrable H (cylinderMeasure D b c) := by
    apply ((hw.integrable p.q_one_lt.le).norm.const_mul C).mono'
    · exact hψ.aestronglyMeasurable.mul (hJ.comp_aestronglyMeasurable hw.aestronglyMeasurable)
    · exact ae_of_all _ fun z => by
        change ‖H z‖ ≤ C * ‖w z‖
        rw [show ‖H z‖ = ‖ψ z‖ * ‖zeroExtensionPrimitive ε (w z)‖ from norm_mul _ _]
        exact mul_le_mul (hC z) (abs_zeroExtensionPrimitive_le ε hε _) (norm_nonneg _) hC₀
  rw [← hμ]
  change (∫ τ : Time b c, ∫ x in D, H (x,τ.val) ∂volume ∂timeMeasure b c) =
    ∫ z, H z ∂μ.prod (volume.restrict (Ioo b c))
  calc
    _ = ∫ t in Ioo b c, ∫ x in D, H (x,t) ∂volume :=
      integral_subtype_comap (μ := volume) measurableSet_Ioo (fun t => ∫ x in D, H (x,t))
    _ = _ := (integral_prod_symm H hH).symm

set_option maxHeartbeats 600000 in
/-- The weighted nonpositive truncation test has the stated values, spatial gradient,
and time pairing on a correction slab. -/
theorem weighted_truncation_test_with_gradient {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {b c : ℝ} (hbc : b < c) {D₀ : Set (Space n)}
    (W : CorrectionSlab p hD b c)
    (φ : Analysis.smoothTestSubmodule (spaceTimeCylinder D₀ b c))
    (hφ : ∀ z, 0 ≤ φ.val z) (ε : ℝ) (hε : 0 < ε) :
    ∃ s : Time b c → MixedGraph p hD, MemLp s p.q (timeMeasure b c) ∧
      (∀ᵐ t ∂timeMeasure b c, (fun x => (s t).val.snd x) =ᵐ[spatialMeasure D]
        fun x => φ.val (x,t.val) * zeroExtensionTruncation ε (W.value (x,t.val))) ∧
      (∀ᵐ t ∂timeMeasure b c, ((s t).val.fst.val.snd : Space n → HilbertVec n)
        =ᵐ[spatialMeasure D] fun x =>
          (φ.val (x,t.val) * truncationSlope ε (W.value (x,t.val))) • W.gradient (x,t.val) +
          zeroExtensionTruncation ε (W.value (x,t.val)) •
            Equation.LocalEnergy.Weak.testSpatialGradient φ.val (x,t.val)) ∧
      (∫ t, W.derivative t (s t) ∂timeMeasure b c) =
        -(∫ z in (spaceTimeCylinder D b c),
          testTimeDerivative φ.val z * zeroExtensionPrimitive ε (W.value z)) := by
  obtain ⟨s, hs, hsv, hsg⟩ := weighted_truncation_profile hn p hD hDb W φ ε hε
  refine ⟨s, hs, hsv, hsg, ?_⟩
  let G := fun x => -zeroExtensionTruncation ε x
  let J := fun x => -zeroExtensionPrimitive ε x
  have hJ (x : ℝ) : HasDerivAt J (G x) x := (truncationPrimitive_hasDerivAt ε x).neg
  have hG := truncation_slope_lipschitz ε hε
  have hm : Monotone G := by
    intro x y hxy
    exact neg_le_neg (min_le_min le_rfl
      (div_le_div_of_nonneg_right (max_le_max (neg_le_neg hxy) le_rfl) hε.le))
  let μ := spatialMeasure D
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let f : CompactlySupportedContinuousMap (Space n × ℝ) ℝ := ⟨⟨φ.val, φ.property.1.continuous⟩, φ.property.2.1⟩
  let Q := compactSection f
  obtain ⟨hQc, hQd⟩ := compactSection_C1 f φ.property.1
  have hQ (t : ℝ) (x : Space n) : Q t x = φ.val (x,t) := rfl
  have hQder (t : ℝ) (x : Space n) : deriv Q t x = testTimeDerivative φ.val (x,t) := hQd t x
  have hdisc : Continuous (testTimeDerivative φ.val) :=
    (φ.property.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdc : HasCompactSupport (testTimeDerivative φ.val) :=
    φ.property.2.1.fderiv_apply ℝ (0,1)
  obtain ⟨C, hC⟩ := (hdc.isCompact_range hdisc).isBounded.exists_norm_le
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC _ (mem_range_self (0,0)))
  have hQlip : LipschitzWith C.toNNReal Q := by
    refine lipschitzWith_of_nnnorm_deriv_le (f := Q) (hQc.differentiable (by norm_num)) ?_
    intro t
    change ‖deriv Q t‖ ≤ (C.toNNReal : ℝ)
    rw [Real.coe_toNNReal _ hC₀]
    exact (BoundedContinuousFunction.norm_le hC₀).mpr (fun x => (hQder t x).symm ▸ hC _ (mem_range_self (x,t)))
  have hwv : ∀ᵐ τ ∂timeMeasure b c, (sourceMixedInclusion p hD (-s τ) : Space n → ℝ)
      =ᵐ[μ] fun x => Q τ.val x * G (W.path.interior τ x) := by
    filter_upwards [hsv, W.value_eq] with t ht he
    change (((-(s t).val.snd : ValueLp D)) : Space n → ℝ) =ᵐ[μ] _
    filter_upwards [Lp.coeFn_neg (s t).val.snd, ht, he] with x hx hval hWv
    rw [hx, Pi.neg_apply, hval, hWv, hQ, show G (W.path.interior t x) =
      -zeroExtensionTruncation ε (W.path.interior t x) from rfl, mul_neg]
  obtain ⟨l, r, hbl, hlr, hrc, hφsup⟩ := smooth_test_time_window hbc φ
  have hφz (t : ℝ) (ht : t ∉ Ioo l r) (x : Space n) :
      φ.val (x,t) = 0 ∧ testTimeDerivative φ.val (x,t) = 0 := by
    have hz : (x,t) ∉ tsupport φ.val := fun h => ht (hφsup (x,t) h)
    exact ⟨image_eq_zero_of_notMem_tsupport hz, by rw [testTimeDerivative,
      fderiv_of_notMem_tsupport ℝ hz, zero_apply]⟩
  let z := fun t => W.path (projIcc b c hbc.le t)
  let F := fun t => primitivePairing (Q t) (primitiveL1 hJ hG (z t))
  let C₁ := fun t => primitivePairing (deriv Q t) (primitiveL1 hJ hG (z t))
  let Dd := IntervalPartition.zeroExtend W.derivative
  let S := IntervalPartition.zeroExtend (fun t => -s t)
  have hDtime (τ : Time b c) : Dd τ.val = W.derivative τ :=
    Internal.evolution_timeZeroExtend_coe W.derivative τ
  have hStime (τ : Time b c) : S τ.val = -s τ :=
    Internal.evolution_timeZeroExtend_coe (fun t => -s t) τ
  have hinc := weighted_pivot_increment hbc p (sourceMixedInclusion p hD) W.path
    W.derivative_memLp W.derivative_eq.test hs.neg hJ hG hm hQc hQlip
    (fun t x => hφ (x,t)) hwv hbl hlr hrc
  change F r - F l = ∫ t in Icc l r, Dd t (S t) + C₁ t at hinc
  have hzero (t : ℝ) (ht : t ∉ Ioo l r) : F t = 0 ∧ C₁ t = 0 := by
    have hq0 : Q t = 0 := by ext x; exact (hφz t ht x).1
    have hd0 : deriv Q t = 0 := by ext x; exact (hQder t x).trans (hφz t ht x).2
    exact ⟨by simp [F, hq0], by simp [C₁, hd0]⟩
  rw [(hzero r (fun h => lt_irrefl _ h.2)).1, (hzero l (fun h => lt_irrefl _ h.1)).1, sub_self] at hinc
  have hszero : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ Icc l r → S t = 0 := by
    have hs' : ∀ᵐ t ∂volume, t ∈ Ioo b c → t ∉ Icc l r → S t = 0 := by
      apply ae_mem_Ioo_imp_of_ae_timeMeasure
      filter_upwards [hsv] with τ hτ hnmem
      rw [hStime τ, neg_eq_zero]
      apply (FunctionSpaces.Internal.sourceMixedInclusion_injective p hD)
      rw [map_zero]
      apply Lp.ext
      filter_upwards [hτ, Lp.coeFn_zero ℝ 2 μ] with x hx hz
      change ((s τ).val.snd : Space n → ℝ) x = (0 : ValueLp D) x
      rw [hx, hz, Pi.zero_apply, (hφz τ.val (fun h => hnmem (Ioo_subset_Icc_self h)) x).1, zero_mul]
    filter_upwards [hs'] with t ht htr
    by_cases h : t ∈ Ioo b c
    · exact ht h htr
    · exact dif_neg h
  have hsum : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ Icc l r → Dd t (S t) + C₁ t = 0 := by
    filter_upwards [hszero] with t ht htr
    rw [ht htr, map_zero, (hzero t (fun h => htr (Ioo_subset_Icc_self h))).2, add_zero]
  have htest (τ : Time b c) :
      Dd τ.val (S τ.val) + C₁ τ.val = -W.derivative τ (s τ) +
        C₁ τ.val := by
    apply congrArg (fun v : ℝ => v + C₁ τ.val)
    calc
      Dd τ.val (S τ.val) = W.derivative τ (S τ.val) :=
        congrArg (fun L : StrongDual ℝ (MixedGraph p hD) => L (S τ.val)) (hDtime τ)
      _ = W.derivative τ (-s τ) := congrArg (fun v : MixedGraph p hD => W.derivative τ v) (hStime τ)
      _ = -W.derivative τ (s τ) := (W.derivative τ).map_neg (s τ)
  have hwhole : (∫ τ : Time b c, -W.derivative τ (s τ) + C₁ τ.val ∂timeMeasure b c) = 0 := by
    rw [setIntegral_eq_integral_of_ae_compl_eq_zero hsum] at hinc
    have hsum' : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ Ioo b c → Dd t (S t) + C₁ t = 0 :=
      hsum.mono fun t ht hn => ht (fun h => hn ⟨hbl.trans_le h.1, h.2.trans_lt hrc⟩)
    rw [← setIntegral_eq_integral_of_ae_compl_eq_zero hsum'] at hinc
    rw [← integral_subtype_comap measurableSet_Ioo] at hinc
    exact (integral_congr_ae (ae_of_all _ htest)).symm.trans hinc.symm
  have hdi : Integrable (fun τ : Time b c => -W.derivative τ (s τ)) (timeMeasure b c) :=
    (Internal.evolution_dual_pairing_integrable p hs W.derivative_memLp).neg
  have hCcont : Continuous C₁ :=
    (primitivePairing.continuous.comp (contDiff_one_iff_deriv.mp hQc).2).clm_apply
      ((continuous_primitiveL1 hJ hG hm).comp (W.path.continuous.comp continuous_projIcc))
  have hCi := (Internal.evolution_continuous_memLp_on_Icc hCcont b c 1).mono_measure
    (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
  have hCi' : Integrable (fun τ : Time b c => C₁ τ.val) (timeMeasure b c) :=
    (Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mpr hCi).integrable le_rfl
  have hneg : (∫ τ : Time b c, -W.derivative τ (s τ) ∂timeMeasure b c) =
      -(∫ τ : Time b c, W.derivative τ (s τ) ∂timeMeasure b c) :=
    integral_neg (fun τ : Time b c => W.derivative τ (s τ))
  rw [integral_add hdi hCi', hneg] at hwhole
  have hCeq : (∫ τ : Time b c, C₁ τ.val ∂timeMeasure b c) =
      -(∫ τ : Time b c, ∫ x in D,
        testTimeDerivative φ.val (x,τ.val) * zeroExtensionPrimitive ε (W.value (x,τ.val)) ∂volume
          ∂timeMeasure b c) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [W.value_eq] with τ hv
    change primitivePairing (deriv Q τ.val) (primitiveL1 hJ hG (z τ.val)) = _
    rw [primitivePairing_primitiveL1, primitiveEnergy,
      show z τ.val = W.path.interior τ from congrArg W.path
        (projIcc_of_mem hbc.le (show τ.val ∈ Icc b c from (Time.toClosed τ).property)),
      ← integral_neg]
    apply integral_congr_ae
    filter_upwards [hv] with x hx
    rw [hQder, hx]
    simp only [J, mul_neg]
  rw [hCeq] at hwhole
  have hprod := truncation_primitive_fubini p hDb W.energy.value_memLp hdisc hC₀
    (fun z => hC _ (mem_range_self z)) ε hε
  linarith only [hwhole, hprod]

set_option linter.unusedVariables false in
/-- The nonpositive truncation with the joint smooth test is an admissible slab test. -/
theorem zero_extension_truncation_test {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (D : Set (Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D) (b c : ℝ) (hbc : b < c)
    (D₀ : Set (Space n)) (hD₀ : IsOpen D₀) (hDb₀ : Bornology.IsBounded D₀) (hsub : D ⊆ D₀)
    (a : (Space n × ℝ → HilbertVec n)) (ha : MemLp a p.q (volume.restrict (spaceTimeCylinder D b c)))
    (q : (Space n × ℝ → ℝ)) (hq : MemLp q ∞ (volume.restrict (spaceTimeCylinder D b c)))
    (W : CorrectionSlab p hD b c) (hW : W.Solves A a q)
    (φ : Analysis.smoothTestSubmodule (spaceTimeCylinder D₀ b c))
    (hφ : ∀ z, 0 ≤ φ.val z) (ε : ℝ) (hε : 0 < ε) :
    ∃ s : Time b c → MixedGraph p hD, MemLp s p.q (timeMeasure b c) ∧
      (∀ᵐ t ∂timeMeasure b c, (fun x => (s t).val.snd x) =ᵐ[spatialMeasure D]
        fun x => φ.val (x,t.val) * zeroExtensionTruncation ε (W.value (x,t.val))) ∧
      (∫ t, W.derivative t (s t) ∂timeMeasure b c) =
        -(∫ z in (spaceTimeCylinder D b c),
          testTimeDerivative φ.val z * zeroExtensionPrimitive ε (W.value z)) := by
  obtain ⟨s, hs, hsv, _, hst⟩ := weighted_truncation_test_with_gradient hn p hD hDb hbc W φ hφ ε hε
  exact ⟨s, hs, hsv, hst⟩

end TruncationTest

theorem nonnegative_correction_switch_jump {n : ℕ}
    (D₀ Dold Dnew : Set (Space n)) (wold wnew : ValueLp D₀)
    (hold : ∀ᵐ x ∂spatialMeasure D₀, x ∉ Dold → wold x = 0)
    (hnew : (wnew : Space n → ℝ) =ᵐ[spatialMeasure D₀] Dnew.indicator (wold : Space n → ℝ))
    (hnp : ∀ᵐ x ∂spatialMeasure D₀, wold x ≤ 0) :
    ∀ᵐ x ∂spatialMeasure D₀,
      wnew x - wold x = -(Dold \ Dnew).indicator (wold : Space n → ℝ) x ∧
      0 ≤ wnew x - wold x := by
  filter_upwards [hold, hnew, hnp] with x hx he hn
  change wnew x = Dnew.indicator (wold : Space n → ℝ) x at he
  rw [he]
  by_cases hmem : x ∈ Dnew
  · rw [indicator_of_mem hmem, indicator_of_notMem (fun hd : x ∈ Dold \ Dnew => hd.2 hmem),
      sub_self, neg_zero]
    exact ⟨rfl, le_rfl⟩
  · rw [indicator_of_notMem hmem, zero_sub]
    refine ⟨?_, neg_nonneg.mpr hn⟩
    by_cases hOld : x ∈ Dold
    · rw [indicator_of_mem (show x ∈ Dold \ Dnew from ⟨hOld, hmem⟩)]
    · rw [indicator_of_notMem (fun hd : x ∈ Dold \ Dnew => hOld hd.1), hx hOld]

theorem nested_switch_restriction_order {n : ℕ}
    (D₀ D₁ D₂ : Set (Space n)) (hD : D₁ ⊆ D₂) (w₁ w₂ : ValueLp D₀)
    (hord : ∀ᵐ x ∂spatialMeasure D₀, w₂ x ≤ w₁ x ∧ w₁ x ≤ 0) :
    D₂.indicator (w₂ : Space n → ℝ) ≤ᵐ[spatialMeasure D₀] D₁.indicator (w₁ : Space n → ℝ) := by
  filter_upwards [hord] with x hx
  by_cases h₁ : x ∈ D₁
  · rw [indicator_of_mem h₁, indicator_of_mem (hD h₁)]
    exact hx.1
  · rw [indicator_of_notMem h₁]
    by_cases h₂ : x ∈ D₂
    · rw [indicator_of_mem h₂]
      exact hx.1.trans hx.2
    · rw [indicator_of_notMem h₂]

open Equation.LocalEnergy.Weak (testSpatialGradient testTimeDerivative)
open PParabolic.Coefficient (weakIntegrand)

public theorem slab_integral_fubini {n : ℕ} {D : Set (Space n)} {b c : ℝ}
    (f : Space n × ℝ → ℝ)
    (hf : Integrable f (volume.restrict (spaceTimeCylinder D b c))) :
    (∫ z in spaceTimeCylinder D b c, f z) =
      ∫ t : Time b c, (∫ x in D, f (x,t.val)) ∂timeMeasure b c := by
  rw [← slab_cylinder_measure_eq] at hf ⊢
  rw [FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp
    (fun t => ∫ x in D, f (x,t))]
  exact integral_prod_symm f hf

public theorem slab_integrable_sections {n : ℕ} {D : Set (Space n)} {b c : ℝ}
    {f : Space n × ℝ → ℝ}
    (hf : Integrable f (volume.restrict (spaceTimeCylinder D b c))) :
    Integrable (fun t : Time b c => ∫ x in D, f (x,t.val)) (timeMeasure b c) ∧
      ∀ᵐ t ∂timeMeasure b c, Integrable (fun x => f (x,t.val)) (spatialMeasure D) := by
  rw [← slab_cylinder_measure_eq] at hf
  change Integrable f ((spatialMeasure D).prod (volume.restrict (Ioo b c))) at hf
  refine ⟨?_, ae_timeMeasure_iff.mpr hf.prod_left_ae⟩
  exact memLp_one_iff_integrable.mp
    (Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mpr
      (memLp_one_iff_integrable.mpr hf.integral_prod_right))

public theorem zeroExtensionTruncation_norm_le {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    ‖zeroExtensionTruncation ε r‖ ≤ 1 := by
  rw [zeroExtensionTruncation, Real.norm_of_nonneg
    (le_min zero_le_one (div_nonneg (le_max_right _ _) hε.le))]
  exact min_le_left _ _

private theorem truncation_slope_flux_sign {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    (ν Λ : ℝ) (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (a J : Space n × ℝ → HilbertVec n) (w φ : Space n × ℝ → ℝ)
    (hφ : ∀ z, 0 ≤ φ z) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ z, φ z * truncationSlope ε (w z) * inner ℝ (shiftedField A a z (J z)) (J z) ≤ 0 := by
  have hmid : deriv (zeroExtensionTruncation ε) (-ε/2) = -ε⁻¹ := by
    have hlinear : zeroExtensionTruncation ε =ᶠ[𝓝 (-ε/2)] fun r => -r / ε := by
      filter_upwards [Ioo_mem_nhds (show -ε < -ε/2 by linarith only [hε])
        (show -ε/2 < 0 by linarith only [hε])] with r hr
      rw [zeroExtensionTruncation, positivePart, max_eq_left (neg_nonneg.mpr hr.2.le),
        min_eq_right ((div_le_one hε).mpr (by linarith only [hr.1]))]
    rw [hlinear.deriv_eq]
    exact (by simpa [div_eq_mul_inv] using (hasDerivAt_id (-ε/2)).neg.div_const ε :
      HasDerivAt (fun r : ℝ => -r / ε) (-ε⁻¹) (-ε/2)).deriv
  filter_upwards [zero_extension_truncation_flux_sign hn p ν Λ A a (fun _ => -ε/2) φ J hφ ε hε]
    with z hz
  change φ z * deriv (zeroExtensionTruncation ε) (-ε/2) *
    inner ℝ (shiftedField A a z (J z)) (J z) ≤ 0 at hz
  rw [hmid] at hz
  unfold truncationSlope
  split_ifs <;> first | exact hz | simp

private theorem slab_truncation_inequality {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    (ν Λ : ℝ) (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    {D D₀ : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {b c : ℝ} (hbc : b < c) (a : Space n × ℝ → HilbertVec n) (q : Space n × ℝ → ℝ)
    (W : CorrectionSlab p hD b c) (hW : W.Solves A a q)
    (φ : Analysis.smoothTestSubmodule (spaceTimeCylinder D₀ b c))
    (hφ : ∀ z, 0 ≤ φ.val z) {ε : ℝ} (hε : 0 < ε)
    (hB : Integrable (fun z => zeroExtensionTruncation ε (W.value z) *
        inner ℝ (shiftedField A a z (W.gradient z)) (testSpatialGradient φ.val z))
      (volume.restrict (spaceTimeCylinder D b c)))
    (hQ : Integrable (fun z => zeroExtensionTruncation ε (W.value z) * (q z * φ.val z))
      (volume.restrict (spaceTimeCylinder D b c))) :
    (∫ z in spaceTimeCylinder D b c, zeroExtensionTruncation ε (W.value z) * (q z * φ.val z)) ≤
      -(∫ z in spaceTimeCylinder D b c, testTimeDerivative φ.val z *
        zeroExtensionPrimitive ε (W.value z)) +
      ∫ z in spaceTimeCylinder D b c, zeroExtensionTruncation ε (W.value z) *
        inner ℝ (shiftedField A a z (W.gradient z)) (testSpatialGradient φ.val z) := by
  obtain ⟨s, hs, hsv, hsg, hst⟩ :=
    weighted_truncation_test_with_gradient hn p hD hDb hbc W φ hφ ε hε
  have hflux : ∀ᵐ t ∂timeMeasure b c, ∀ᵐ x ∂spatialMeasure D,
      φ.val (x,t.val) * truncationSlope ε (W.value (x,t.val)) *
        inner ℝ (shiftedField A a (x,t.val) (W.gradient (x,t.val))) (W.gradient (x,t.val)) ≤ 0 := by
    refine (ae_timeMeasure_iff (P := fun t => ∀ᵐ x ∂spatialMeasure D,
      φ.val (x,t) * truncationSlope ε (W.value (x,t)) *
        inner ℝ (shiftedField A a (x,t) (W.gradient (x,t))) (W.gradient (x,t)) ≤ 0)).mpr ?_
    apply ae_spatial_sections (P := fun z => φ.val z * truncationSlope ε (W.value z) *
      inner ℝ (shiftedField A a z (W.gradient z)) (W.gradient z) ≤ 0)
    change ∀ᵐ z ∂cylinderMeasure D b c, _
    rw [slab_cylinder_measure_eq]
    exact ae_mono Measure.restrict_le_self
      (truncation_slope_flux_sign hn p ν Λ A a W.gradient W.value φ.val hφ hε)
  obtain ⟨hBt, hBx⟩ := slab_integrable_sections hB
  have hle : ∀ᵐ t ∂timeMeasure b c,
      (∫ x in D, zeroExtensionTruncation ε (W.value (x,t.val)) * (q (x,t.val) * φ.val (x,t.val))) ≤
        W.derivative t (s t) +
          ∫ x in D, zeroExtensionTruncation ε (W.value (x,t.val)) *
            inner ℝ (shiftedField A a (x,t.val) (W.gradient (x,t.val)))
              (testSpatialGradient φ.val (x,t.val)) := by
    filter_upwards [hW, hsv, hsg, hBx, hflux] with t ht htval htgrad hBi hfi
    obtain ⟨hFi, _, hEq⟩ := ht (s t)
    have hsource : (∫ x in D, q (x,t.val) * (s t).val.snd x) =
        ∫ x in D, zeroExtensionTruncation ε (W.value (x,t.val)) *
          (q (x,t.val) * φ.val (x,t.val)) := by
      apply integral_congr_ae
      filter_upwards [htval] with x hx
      rw [hx]
      ring
    rw [← hsource, ← hEq]
    apply add_le_add_right
    apply integral_mono_ae hFi hBi
    filter_upwards [htgrad, hfi] with x hx hfx
    rw [hx, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    exact add_le_of_nonpos_left hfx
  rw [slab_integral_fubini _ hQ, slab_integral_fubini _ hB, ← hst]
  rw [← integral_add (FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p W.derivative_memLp hs) hBt]
  exact integral_mono_ae (slab_integrable_sections hQ).1
    ((FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p W.derivative_memLp hs).add hBt) hle

public theorem truncation_integral_tendsto {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u f g : α → ℝ} (hu : AEStronglyMeasurable u μ) (hf : Integrable f μ)
    (hlim : ∀ᵐ z ∂μ, Tendsto (fun ε => zeroExtensionTruncation ε (u z) * f z)
      (𝓝[>] (0 : ℝ)) (𝓝 (g z))) :
    Tendsto (fun ε => ∫ z, zeroExtensionTruncation ε (u z) * f z ∂μ) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ z, g z ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun ε z => zeroExtensionTruncation ε (u z) * f z)
    (fun z => ‖f z‖) ?_ ?_ hf.norm hlim
  · exact Eventually.of_forall fun ε =>
      ((continuous_const.min (((continuous_neg : Continuous fun r : ℝ => -r).max
        continuous_const).div_const ε)).comp_aestronglyMeasurable hu).mul hf.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact ae_of_all _ fun z => by
      calc
        ‖zeroExtensionTruncation ε (u z) * f z‖ = ‖zeroExtensionTruncation ε (u z)‖ * ‖f z‖ := norm_mul _ _
        _ ≤ 1 * ‖f z‖ := mul_le_mul_of_nonneg_right (zeroExtensionTruncation_norm_le hε _) (norm_nonneg _)
        _ = _ := one_mul _

set_option linter.unusedVariables false in
/-- Spatial zero extension of a nonpositive slab satisfies the two A.3 test inequalities. -/
theorem zero_extended_slab_test_inequalities {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    (ν Λ : ℝ) (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (D : Set (Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (b c : ℝ) (hbc : b < c) (D₀ : Set (Space n)) (hD₀ : IsOpen D₀)
    (hDb₀ : Bornology.IsBounded D₀) (hsub : D ⊆ D₀)
    (a : (Space n × ℝ → HilbertVec n))
    (ha : MemLp a p.q (volume.restrict (spaceTimeCylinder D₀ b c)))
    (q : (Space n × ℝ → ℝ)) (hq : MemLp q ∞ (volume.restrict (spaceTimeCylinder D₀ b c)))
    (hqneg : ∀ᵐ z ∂(volume.restrict (spaceTimeCylinder D₀ b c)), q z ≤ 0)
    (W : CorrectionSlab p hD b c) (hW : W.Solves A a q)
    (hWneg : ∀ᵐ z ∂(volume.restrict (spaceTimeCylinder D b c)), W.value z ≤ 0)
    (φ : Analysis.smoothTestSubmodule (spaceTimeCylinder D₀ b c)) (hφ : ∀ z, 0 ≤ φ.val z) :
    let w := (spaceTimeCylinder D b c).indicator W.value;
    let J := (spaceTimeCylinder D b c).indicator W.gradient;
    (∫ z in (spaceTimeCylinder D₀ b c), q z * φ.val z) ≤
      (∫ z in (spaceTimeCylinder D₀ b c), {z | w z < 0}.indicator q z * φ.val z) ∧
    (∫ z in (spaceTimeCylinder D₀ b c), {z | w z < 0}.indicator q z * φ.val z) ≤
      ∫ z in (spaceTimeCylinder D₀ b c), weakIntegrand (shiftedField A a) w J φ z := by
  intro w J
  let U := spaceTimeCylinder D b c
  let U₀ := spaceTimeCylinder D₀ b c
  let μ := (volume : Measure (Space n × ℝ)).restrict U
  let μ₀ := (volume : Measure (Space n × ℝ)).restrict U₀
  let S := {z | W.value z < 0}
  let S₀ := {z | w z < 0}
  have hU : IsOpen U := hD.prod isOpen_Ioo
  have hUsub : U ⊆ U₀ := Set.prod_mono hsub Subset.rfl
  have hμ : μ ≤ μ₀ := Measure.restrict_mono_set _ hUsub
  have hw : w =ᵐ[μ] W.value := (ae_restrict_mem hU.measurableSet).mono fun _ hz => indicator_of_mem hz _
  have hJ : J =ᵐ[μ] W.gradient := (ae_restrict_mem hU.measurableSet).mono fun _ hz => indicator_of_mem hz _
  have hQ₀ : Integrable (fun z => q z * φ.val z) μ₀ :=
    PParabolic.Coefficient.integrable_source_mul_test hq φ
  have hQ : Integrable (fun z => q z * φ.val z) μ := hQ₀.mono_measure hμ
  have hQcut : ∀ z, S₀.indicator q z * φ.val z = S₀.indicator (fun y => q y * φ.val y) z := by
    intro z
    by_cases hz : z ∈ S₀ <;> simp [indicator_of_mem, indicator_of_notMem, hz]
  obtain ⟨_, _, _, _, _, _, hE⟩ :=
    correction_spatial_energy_zero_extension p D hD hDb b c hbc D₀ hD₀ hDb₀ hsub W hDb₀
  have hw₀ : AEStronglyMeasurable w μ₀ := by
    change AEStronglyMeasurable _ (volume.restrict (spaceTimeCylinder D₀ b c))
    rw [← slab_cylinder_measure_eq]
    exact hE.value_memLp.aestronglyMeasurable
  have hS₀ : NullMeasurableSet S₀ μ₀ := hw₀.nullMeasurableSet_lt aestronglyMeasurable_const
  have hQC₀ : Integrable (fun z => S₀.indicator q z * φ.val z) μ₀ := by
    simpa only [hQcut] using hQ₀.indicator₀ hS₀
  refine ⟨integral_mono_ae hQ₀ hQC₀ ?_, ?_⟩
  · filter_upwards [hqneg] with z hz
    by_cases hz' : z ∈ S₀
    · rw [indicator_of_mem hz']
    · rw [indicator_of_notMem hz', zero_mul]
      exact mul_nonpos_of_nonpos_of_nonneg hz (hφ z)
  have hSC : (fun z => S₀.indicator q z * φ.val z) =ᵐ[μ] fun z => S.indicator q z * φ.val z := by
    filter_upwards [hw] with z hz
    by_cases h : W.value z < 0
    · rw [indicator_of_mem (show z ∈ S₀ from hz.trans_lt h), indicator_of_mem (show z ∈ S from h)]
    · rw [indicator_of_notMem (show z ∉ S₀ by change ¬w z < 0; rw [hz]; exact h),
        indicator_of_notMem (show z ∉ S from h)]
  have hQCoff (z : Space n × ℝ) (hz : z ∉ U) : S₀.indicator q z * φ.val z = 0 := by
    rw [indicator_of_notMem (show z ∉ S₀ by
      change ¬ U.indicator W.value z < 0
      rw [indicator_of_notMem hz]
      exact lt_irrefl _), zero_mul]
  have hIoff (z : Space n × ℝ) (hz : z ∉ U) : weakIntegrand (shiftedField A a) w J φ z = 0 := by
    have hzv : w z = 0 := indicator_of_notMem hz _
    have hzg : J z = 0 := indicator_of_notMem hz _
    simp [weakIntegrand, shiftedField, hzv, hzg]
  change (∫ z, S₀.indicator q z * φ.val z ∂μ₀) ≤
    ∫ z, weakIntegrand (shiftedField A a) w J φ z ∂μ₀
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := μ₀) hQCoff,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := μ₀) hIoff,
    Measure.restrict_restrict hU.measurableSet, inter_eq_left.mpr hUsub,
    integral_congr_ae hSC]
  have hweak : weakIntegrand (shiftedField A a) w J φ =ᵐ[μ]
      weakIntegrand (shiftedField A a) W.value W.gradient φ := by
    filter_upwards [hw, hJ] with z hzv hzg
    simp only [weakIntegrand, hzv, hzg]
  rw [integral_congr_ae hweak]
  let F (z : Space n × ℝ) := shiftedField A a z (W.gradient z)
  let B (z : Space n × ℝ) := inner ℝ (F z) (testSpatialGradient φ.val z)
  let Q (z : Space n × ℝ) := q z * φ.val z
  let T (z : Space n × ℝ) := testTimeDerivative φ.val z
  have hVm : MemLp W.value p.q μ := by
    change MemLp _ p.q (volume.restrict (spaceTimeCylinder D b c))
    rw [← slab_cylinder_measure_eq]
    exact W.energy.value_memLp
  have hGm : MemLp W.gradient p.q μ := by
    change MemLp _ p.q (volume.restrict (spaceTimeCylinder D b c))
    rw [← slab_cylinder_measure_eq]
    exact W.energy.gradient_memLp
  have hV := hVm.aestronglyMeasurable
  have hF : MemLp F p.dual.q μ := Internal.memLp_shiftedField p (ν := ν) (Λ := Λ) A
    Measure.restrict_le_self a (ha.mono_measure hμ) hGm
  have hB : Integrable B μ := Analysis.Internal.integrable_dual_inner p hF
    (Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient φ.property.1 φ.property.2.1 p.q _)
  let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  have hT : Integrable (fun z => T z * W.value z) μ :=
    (hVm.integrable_mul
      (Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative φ.property.1 φ.property.2.1 p.dual.q _)).congr
        (ae_of_all _ fun z => mul_comm _ _)
  obtain ⟨hlim, hzero⟩ := zero_extension_truncation_limits p A U hU W.value a W.gradient
    (HasEnergyOn.Internal.toLocalEnergy W.energy).open_carriers.2 hWneg
  have hQlim : Tendsto (fun ε => ∫ z, zeroExtensionTruncation ε (W.value z) * Q z ∂μ)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ z, S.indicator q z * φ.val z ∂μ)) := by
    apply truncation_integral_tendsto hV hQ
    filter_upwards [hlim] with z hz
    have heq : S.indicator (fun _ => (1 : ℝ)) z * Q z = S.indicator q z * φ.val z := by
      by_cases h : z ∈ S <;> simp [indicator_of_mem, indicator_of_notMem, h, Q]
    have ht := hz.2.mul (tendsto_const_nhds (x := Q z) (f := 𝓝[>] (0 : ℝ)))
    change Tendsto _ _ (𝓝 (S.indicator (fun _ => (1 : ℝ)) z * Q z)) at ht
    rwa [heq] at ht
  have hBlim : Tendsto (fun ε => ∫ z, zeroExtensionTruncation ε (W.value z) * B z ∂μ)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ z, B z ∂μ)) := by
    apply truncation_integral_tendsto hV hB
    filter_upwards [hlim, hzero, hWneg] with z hz hf hnz
    have heq : S.indicator (fun _ => (1 : ℝ)) z * B z = B z := by
      rcases hnz.lt_or_eq with hnz | hnz
      · rw [indicator_of_mem (show z ∈ S from hnz), one_mul]
      · simp [B, F, hf hnz, hnz, S]
    have ht := hz.2.mul (tendsto_const_nhds (x := B z) (f := 𝓝[>] (0 : ℝ)))
    change Tendsto _ _ (𝓝 (S.indicator (fun _ => (1 : ℝ)) z * B z)) at ht
    rwa [heq] at ht
  have hTlim : Tendsto (fun ε => ∫ z, T z * zeroExtensionPrimitive ε (W.value z) ∂μ)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ z, T z * W.value z ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (F := fun ε z => T z * zeroExtensionPrimitive ε (W.value z))
      (fun z => ‖T z * W.value z‖) ?_ ?_ hT.norm ?_
    · have hTc : Continuous T :=
        (φ.property.1.continuous_fderiv (by simp)).clm_apply (continuous_const (y := (0,1)))
      exact Eventually.of_forall fun ε => hTc.aestronglyMeasurable.mul
          ((continuous_iff_continuousAt.mpr fun x =>
            (truncationPrimitive_hasDerivAt ε x).continuousAt).comp_aestronglyMeasurable hV)
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact ae_of_all _ fun z => by
        rw [norm_mul, norm_mul, Real.norm_eq_abs (zeroExtensionPrimitive ε (W.value z)), Real.norm_eq_abs (W.value z)]
        exact mul_le_mul_of_nonneg_left (abs_zeroExtensionPrimitive_le ε hε _) (norm_nonneg _)
    · filter_upwards [hlim] with z hz
      exact (tendsto_const_nhds (x := T z)).mul hz.1
  have hθm (ε : ℝ) : AEStronglyMeasurable (fun z => zeroExtensionTruncation ε (W.value z)) μ :=
    (continuous_const.min (((continuous_neg : Continuous fun r : ℝ => -r).max
      continuous_const).div_const ε)).comp_aestronglyMeasurable hV
  have hi := le_of_tendsto_of_tendsto hQlim (hTlim.neg.add hBlim) (by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact slab_truncation_inequality hn p ν Λ A hD hDb hbc a q W hW φ hφ hε
      (hB.bdd_mul (hθm ε) (ae_of_all _ fun z => zeroExtensionTruncation_norm_le hε _))
      (hQ.bdd_mul (hθm ε) (ae_of_all _ fun z => zeroExtensionTruncation_norm_le hε _)))
  refine hi.trans_eq ?_
  have hEq : weakIntegrand (shiftedField A a) W.value W.gradient φ =
      fun z => -(T z * W.value z) + B z := by
    funext z
    dsimp [weakIntegrand, T, B, F]
    ring
  rw [hEq]
  change _ = ∫ z, (-(fun z => T z * W.value z)) z + B z ∂μ
  rw [integral_add hT.neg hB, integral_neg']

private theorem correction_closed_fiber_subset {n : ℕ} {b c : ℝ}
    (O : CorrectionPartition b c n) (i : Fin O.slabCount) {t : ℝ}
    (ht : t ∈ Icc (O.time i.castSucc) (O.time i.succ)) :
    {x | (x,t) ∈ O.carrier} ⊆ O.sectionAt i := by
  intro x hx
  obtain ⟨j, hspace, hlo, hhi⟩ := Set.mem_iUnion.mp hx
  have hjlo : O.bottom j ≤ O.time i.castSucc := by
    by_contra! h
    exact no_partition_endpoint_in_slab O i ⟨h, hlo.trans_le ht.2⟩ (O.bottom_mem j)
  have hjhi : O.time i.succ ≤ O.top j := by
    by_contra! h
    exact no_partition_endpoint_in_slab O i ⟨ht.1.trans_lt hhi, h⟩ (O.top_mem j)
  exact Set.mem_iUnion.mpr ⟨⟨j, hjlo, hjhi⟩, hspace⟩

private theorem correction_slab_time_disjoint {n : ℕ} {b c : ℝ}
    (O : CorrectionPartition b c n) :
    Pairwise (fun i j : Fin O.slabCount =>
      Disjoint (Ioo (O.time i.castSucc) (O.time i.succ)) (Ioo (O.time j.castSucc) (O.time j.succ))) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro t hi hj
  rcases lt_or_gt_of_ne hij with h | h
  · have hh : i.succ ≤ j.castSucc := by
      change i.val + 1 ≤ j.val
      exact h
    exact (hi.2.trans_le (O.timeStrict.monotone hh)).not_ge hj.1.le
  · have hh : j.succ ≤ i.castSucc := by
      change j.val + 1 ≤ i.val
      exact h
    exact (hj.2.trans_le (O.timeStrict.monotone hh)).not_ge hi.1.le

private theorem correction_slab_time_bounds {n : ℕ} {b c : ℝ}
    (O : CorrectionPartition b c n) (i : Fin O.slabCount) :
    b ≤ O.time i.castSucc ∧ O.time i.succ ≤ c := by
  exact ⟨O.bottom_eq.ge.trans (O.timeStrict.monotone (Fin.zero_le _)),
    (O.timeStrict.monotone (Fin.le_last _)).trans O.top_eq.le⟩

private theorem correction_slab_value_gradient_eq {n : ℕ} {p : Exponent} {b c : ℝ}
    {O : CorrectionPartition b c n} (W : CorrectionSlabs p O) (i : Fin O.slabCount)
    {t : ℝ} (ht : t ∈ Ioo (O.time i.castSucc) (O.time i.succ)) (x : Space n) :
    W.value (x,t) = (O.sectionAt i).indicator (fun y => (W i).value (y,t)) x ∧
    W.gradient (x,t) = (O.sectionAt i).indicator (fun y => (W i).gradient (y,t)) x := by
  have hother (j : Fin O.slabCount) (hj : j ≠ i) :
      (x,t) ∉ spaceTimeCylinder (O.sectionAt j) (O.time j.castSucc) (O.time j.succ) :=
    fun h => (Set.disjoint_left.mp (correction_slab_time_disjoint O hj)) h.2 ht
  have hmain (v : Fin O.slabCount → Space n × ℝ → ℝ) :
      (∑ j : Fin O.slabCount, (spaceTimeCylinder (O.sectionAt j) (O.time j.castSucc)
        (O.time j.succ)).indicator (v j) (x,t)) =
        (O.sectionAt i).indicator (fun y => v i (y,t)) x := by
    rw [Finset.sum_eq_single i (fun j _ hj => indicator_of_notMem (hother j hj) _) (by simp)]
    by_cases hx : x ∈ O.sectionAt i
    · rw [indicator_of_mem (show (x,t) ∈ spaceTimeCylinder (O.sectionAt i) _ _ from ⟨hx, ht⟩),
        indicator_of_mem hx]
    · rw [indicator_of_notMem (fun hz : (x,t) ∈ spaceTimeCylinder (O.sectionAt i) _ _ => hx hz.1),
        indicator_of_notMem hx]
  refine ⟨hmain (fun i => (W i).value), ?_⟩
  unfold CorrectionSlabs.gradient
  rw [Finset.sum_eq_single i (fun j _ hj => indicator_of_notMem (hother j hj) _) (by simp)]
  by_cases hx : x ∈ O.sectionAt i
  · rw [indicator_of_mem (show (x,t) ∈ spaceTimeCylinder (O.sectionAt i) _ _ from ⟨hx, ht⟩),
      indicator_of_mem hx]
  · rw [indicator_of_notMem (fun hz : (x,t) ∈ spaceTimeCylinder (O.sectionAt i) _ _ => hx hz.1),
      indicator_of_notMem hx]

private theorem correction_slab_time_ae {n : ℕ} {b c : ℝ} (O : CorrectionPartition b c n) :
    ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo b c),
      ∃ i : Fin O.slabCount, t ∈ Ioo (O.time i.castSucc) (O.time i.succ) := by
  have hnull : (volume : Measure ℝ) (range O.time) = 0 := (finite_range O.time).measure_zero _
  have hn : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ range O.time := by
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq] using hnull
  filter_upwards [ae_mono Measure.restrict_le_self hn, ae_restrict_mem (μ := volume) measurableSet_Ioo]
    with t ht ht'
  exact partition_exists_slab_of_not_endpoint O ht' ht

private theorem correction_joined_energy {n : ℕ} (p : Exponent) {b c : ℝ}
    {D₀ : Set (Space n)} (hD₀ : IsOpen D₀) (hDb₀ : Bornology.IsBounded D₀)
    (O : CorrectionPartition b c n) (hO : O.carrier ⊆ spaceTimeCylinder D₀ b c)
    (W : CorrectionSlabs p O) : HasEnergyOn p D₀ b c W.value W.gradient := by
  let C (i : Fin O.slabCount) := spaceTimeCylinder (O.sectionAt i) (O.time i.castSucc) (O.time i.succ)
  let μ := (volume : Measure (Space n × ℝ)).restrict (spaceTimeCylinder D₀ b c)
  have hC (i : Fin O.slabCount) : C i ⊆ spaceTimeCylinder D₀ b c :=
    (correction_slab_subset_carrier O i).trans hO
  have hCm (i : Fin O.slabCount) : MeasurableSet (C i) :=
    (O.isOpen_sectionAt i).measurableSet.prod measurableSet_Ioo
  have hμ (i : Fin O.slabCount) : μ.restrict (C i) = volume.restrict (C i) := by
    change ((volume : Measure (Space n × ℝ)).restrict _).restrict _ = _
    rw [Measure.restrict_restrict (hCm i), inter_eq_left.mpr (hC i)]
  have he (i : Fin O.slabCount) :
      HasEnergyOn p D₀ (O.time i.castSucc) (O.time i.succ)
        ((C i).indicator (W i).value) ((C i).indicator (W i).gradient) := by
    have hlt : O.time i.castSucc < O.time i.succ := O.timeStrict Fin.castSucc_lt_succ
    have hsub : O.sectionAt i ⊆ D₀ := fun x hx =>
      (hC i (show (x, (O.time i.castSucc + O.time i.succ) / 2) ∈ C i from
        ⟨hx, by constructor <;> linarith only [hlt]⟩)).1
    exact (correction_spatial_energy_zero_extension p _ (O.isOpen_sectionAt i) (hDb₀.subset hsub)
      _ _ hlt D₀ hD₀ hDb₀ hsub (W i) hDb₀).choose_spec.choose_spec.2.2.2.2
  have him {E : Type} [NormedAddCommGroup E] (f : Fin O.slabCount → Space n × ℝ → E)
      (hf : ∀ i, MemLp (f i) p.q (volume.restrict (C i))) :
      MemLp (fun z => ∑ i, (C i).indicator (f i) z) p.q μ := by
    apply memLp_finsetSum (f := fun i => (C i).indicator (f i))
    intro i _
    rw [memLp_indicator_iff_restrict (hCm i).nullMeasurableSet, hμ]
    exact hf i
  refine ⟨?_, ?_, ?_⟩
  · rw [slab_cylinder_measure_eq]
    exact him (fun i => (W i).value) fun i => slab_cylinder_measure_eq _ _ _ ▸ (W i).energy.value_memLp
  · rw [slab_cylinder_measure_eq]
    exact him (fun i => (W i).gradient) fun i => slab_cylinder_measure_eq _ _ _ ▸ (W i).energy.gradient_memLp
  · have hi : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo b c), ∀ i : Fin O.slabCount,
        t ∈ Ioo (O.time i.castSucc) (O.time i.succ) →
          FunctionSpaces.HasWeakGradientOn D₀
            (fun x => (C i).indicator (W i).value (x,t))
            (fun x j => (C i).indicator (W i).gradient (x,t) j) := by
      rw [ae_all_iff]
      intro i
      exact ae_mono Measure.restrict_le_self
        ((ae_restrict_iff' measurableSet_Ioo).mp (he i).weakGradient)
    filter_upwards [hi, correction_slab_time_ae O] with t ht ⟨i, hi⟩
    convert ht i hi using 1
    · funext x
      rw [(correction_slab_value_gradient_eq W i hi x).1]
      by_cases hx : x ∈ O.sectionAt i
      · rw [indicator_of_mem hx, indicator_of_mem (show (x,t) ∈ C i from ⟨hx, hi⟩)]
      · rw [indicator_of_notMem hx, indicator_of_notMem (fun hz : (x,t) ∈ C i => hx hz.1)]
    · funext x j
      rw [(correction_slab_value_gradient_eq W i hi x).2]
      by_cases hx : x ∈ O.sectionAt i
      · rw [indicator_of_mem hx, indicator_of_mem (show (x,t) ∈ C i from ⟨hx, hi⟩)]
      · rw [indicator_of_notMem hx, indicator_of_notMem (fun hz : (x,t) ∈ C i => hx hz.1)]

private theorem correction_slab_smooth_cutoff {n : ℕ} {b c : ℝ}
    (O : CorrectionPartition b c n) (i : Fin O.slabCount) {D₀ : Set (Space n)}
    (hO : O.carrier ⊆ spaceTimeCylinder D₀ b c) (φ : Analysis.smoothTestSubmodule O.carrier) :
    ∃ ψ : Analysis.smoothTestSubmodule (spaceTimeCylinder (O.sectionAt i) b c),
      ∀ z : Space n × ℝ, z.2 ∈ Icc (O.time i.castSucc) (O.time i.succ) →
        ψ.val =ᶠ[𝓝 z] φ.val := by
  let L := tsupport φ.val ∩ Prod.snd ⁻¹' Icc (O.time i.castSucc) (O.time i.succ)
  let K := Prod.fst '' L
  have hL : IsCompact L := φ.property.2.1.inter_right (isClosed_Icc.preimage continuous_snd)
  have hK : IsCompact K := hL.image continuous_fst
  have hSub : K ⊆ O.sectionAt i := by
    rintro x ⟨⟨y,t⟩, ⟨hy, ht⟩, rfl⟩
    exact correction_closed_fiber_subset O i ht (φ.property.2.2 hy)
  obtain ⟨χ, hχ, _, hχs, _, hχK⟩ :=
    PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hK (O.isOpen_sectionAt i) hSub
  let ψ (z : Space n × ℝ) := χ z.1 * φ.val z
  have hsφ : tsupport ψ ⊆ tsupport φ.val := tsupport_mul_subset_right
  have hsχ : tsupport ψ ⊆ Prod.fst ⁻¹' tsupport χ := by
    apply closure_minimal _ (isClosed_tsupport _ |>.preimage continuous_fst)
    intro z hz
    apply subset_tsupport
    intro h
    exact hz (show ψ z = 0 by simp [ψ, h])
  refine ⟨⟨ψ, (hχ.comp contDiff_fst).mul φ.property.1,
    φ.property.2.1.of_isClosed_subset (isClosed_tsupport _) hsφ,
    fun z hz => ⟨hχs (hsχ hz), (hO (φ.property.2.2 (hsφ hz))).2⟩⟩, ?_⟩
  intro z ht
  change ψ =ᶠ[𝓝 z] φ.val
  by_cases hz : z ∈ tsupport φ.val
  · have hk : z.1 ∈ K := ⟨z, ⟨hz, ht⟩, rfl⟩
    have hχz : ∀ᶠ x in 𝓝 z.1, χ x = 1 := hχK.filter_mono (nhds_le_nhdsSet hk)
    filter_upwards [continuous_fst.continuousAt.eventually hχz] with y hy
    simp [ψ, hy]
  · have hφz := (notMem_tsupport_iff_eventuallyEq.mp hz)
    filter_upwards [hφz] with y hy
    simp [ψ, show φ.val y = 0 from hy]

set_option maxHeartbeats 600000 in
private theorem correction_slab_test_pairing {n : ℕ} {p : Exponent} {A : StructureOperator n}
    {ν Λ : ℝ} [IsResolutivityStructure p ν Λ A]
    {D : Set (Space n)} {hD : IsOpen D} (hDb : Bornology.IsBounded D)
    {b c l r : ℝ} (hlr : l < r) (hl : b ≤ l) (hr : r ≤ c)
    (a : Space n × ℝ → HilbertVec n) (q : Space n × ℝ → ℝ)
    (ha : MemLp a p.q (volume.restrict (spaceTimeCylinder D l r)))
    (hq : MemLp q ∞ (volume.restrict (spaceTimeCylinder D l r)))
    (W : CorrectionSlab p hD l r) (hW : W.Solves A a q)
    (φ : Analysis.smoothTestSubmodule (spaceTimeCylinder D b c)) :
    (∫ z in spaceTimeCylinder D l r, weakIntegrand (shiftedField A a) W.value W.gradient φ.val z) =
      (∫ z in spaceTimeCylinder D l r, q z * φ.val z) -
        ((∫ x in D, W.path (terminalTime hlr) x * φ.val (x,r)) -
         (∫ x in D, W.path (initialTime hlr) x * φ.val (x,l))) := by
  obtain ⟨H, rfl⟩ : ∃ H, c = b + H := ⟨c-b, by ring⟩
  obtain ⟨L, rfl⟩ : ∃ L, r = l + L := ⟨r-l, by ring⟩
  have hL : 0 < L := by linarith only [hlr]
  obtain ⟨ψ, hψ, hψv, hψg⟩ :=
    Obstacle.Internal.Resolutivity.Dirichlet.dd2_smooth_joint_test_in_X p hD hDb φ
  let v := ψ ∘ timeWindowInclusion hl hr
  have hv := memLp_time_window hl hr hψ
  obtain ⟨Q, hQc, hQ, hQd⟩ :=
    Obstacle.Internal.Resolutivity.Dirichlet.dd2_smooth_test_value_path_C1 hDb φ
  obtain ⟨E, hE, hEv, hEd⟩ :=
    Obstacle.Internal.Resolutivity.Dirichlet.dd2_C1_value_path_graph_dual p hD (a := l) (H := L) Q hQc
  let V : HPath D l (l+L) := ⟨fun t => Q t.val, hQc.continuous.comp continuous_subtype_val⟩
  have hrep : ∀ᵐ t ∂timeMeasure l (l+L), sourceMixedInclusion p hD (v t) = V.interior t :=
    ae_of_all _ fun t => Lp.ext ((hψv (timeWindowInclusion hl hr t)).trans (hQ t.val).symm)
  have hprod := Obstacle.Internal.Resolutivity.Dirichlet.dd2_graph_path_product p hD hL
    W.profile v W.path V W.derivative E W.profile_memLp hv W.derivative_memLp hE W.profile_eq
    hrep W.derivative_eq ⟨hEd⟩ (initialTime hlr) (terminalTime hlr) hlr.le
  simp only [timeSliceMeasure_initialTime_terminalTime] at hprod
  have htrace (t : ClosedTime l (l+L)) :
      inner ℝ (W.path t) (V t) = ∫ x in D, W.path t x * φ.val (x,t.val) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hQ t.val] with x hx
    change inner ℝ (W.path t x) (Q t.val x) = _
    rw [Real.inner_apply, hx, mul_comm]
  let μ := (volume : Measure (Space n × ℝ)).restrict (spaceTimeCylinder D l (l+L))
  let T (z : Space n × ℝ) := W.value z * testTimeDerivative φ.val z
  let F (z : Space n × ℝ) := shiftedField A a z (W.gradient z)
  let B (z : Space n × ℝ) := inner ℝ (F z) (testSpatialGradient φ.val z)
  let S (z : Space n × ℝ) := q z * φ.val z
  have hpair : (∫ t, E t (W.profile t) ∂timeMeasure l (l+L)) =
      ∫ t : Time l (l+L), (∫ x in D, T (x,t.val)) ∂timeMeasure l (l+L) := by
    apply integral_congr_ae
    filter_upwards [W.profile_eq, W.value_eq] with t hp hw
    rw [hEv, hp, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hQd t.val, hw] with x hx hwx
    simp only [hx, hwx, T, Real.inner_apply, mul_comm]
  let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  have hTv : MemLp W.value p.q μ := by
    change MemLp _ p.q (volume.restrict (spaceTimeCylinder D l (l+L)))
    rw [← slab_cylinder_measure_eq]
    exact W.energy.value_memLp
  have hT : Integrable T μ := hTv.integrable_mul
    (Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative φ.property.1 φ.property.2.1 p.dual.q _)
  have hG : MemLp W.gradient p.q μ := by
    change MemLp _ p.q (volume.restrict (spaceTimeCylinder D l (l+L)))
    rw [← slab_cylinder_measure_eq]
    exact W.energy.gradient_memLp
  have hF : MemLp F p.dual.q μ := Internal.memLp_shiftedField p (ν := ν) (Λ := Λ) A
    Measure.restrict_le_self a ha hG
  have hB : Integrable B μ := Analysis.Internal.integrable_dual_inner p hF
    (Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient φ.property.1 φ.property.2.1 p.q _)
  have hS : Integrable S μ := hq.integrable_mul (memLp_one_iff_integrable.mpr
    ((φ.property.1.continuous.integrable_of_hasCompactSupport φ.property.2.1).mono_measure
      Measure.restrict_le_self))
  have hsol : ∀ᵐ t ∂timeMeasure l (l+L), W.derivative t (v t) + (∫ x in D, B (x,t.val)) =
      ∫ x in D, S (x,t.val) := by
    filter_upwards [hW] with t ht
    have hf : (∫ x in D, inner ℝ (F (x,t.val)) ((v t).val.fst.val.snd x)) =
        ∫ x in D, B (x,t.val) := integral_congr_ae
      ((hψg (timeWindowInclusion hl hr t)).mono fun x hx => congrArg (inner ℝ (F (x,t.val))) hx)
    have hq' : (∫ x in D, q (x,t.val) * (v t).val.snd x) = ∫ x in D, S (x,t.val) :=
      integral_congr_ae ((hψv (timeWindowInclusion hl hr t)).mono fun x hx =>
        congrArg (fun r : ℝ => q (x,t.val) * r) hx)
    rw [← hf, ← hq']
    exact (ht (v t)).2.2
  have heq := integral_congr_ae hsol
  rw [integral_add (FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p W.derivative_memLp hv)
    (slab_integrable_sections hB).1, ← slab_integral_fubini _ hB, ← slab_integral_fubini _ hS] at heq
  rw [htrace, htrace, hpair, ← slab_integral_fubini _ hT] at hprod
  have hInt : weakIntegrand (shiftedField A a) W.value W.gradient φ.val = -T + B := by
    funext z
    change -W.value z * testTimeDerivative φ.val z + B z =
      -(W.value z * testTimeDerivative φ.val z) + B z
    rw [neg_mul]
  rw [hInt]
  change (∫ z, (-T) z + B z ∂μ) = _
  rw [integral_add hT.neg hB, integral_neg']
  change (∫ x in D, W.path (terminalTime hlr) x * φ.val (x,l+L)) -
    (∫ x in D, W.path (initialTime hlr) x * φ.val (x,l)) =
    (∫ t, W.derivative t (v t) ∂timeMeasure l (l+L)) + ∫ z, T z ∂μ at hprod
  change (∫ t, W.derivative t (v t) ∂timeMeasure l (l+L)) + (∫ z, B z ∂μ) =
    ∫ z, S z ∂μ at heq
  change -(∫ z, T z ∂μ) + (∫ z, B z ∂μ) = (∫ z, S z ∂μ) -
    ((∫ x in D, W.path (terminalTime hlr) x * φ.val (x,l+L)) -
      (∫ x in D, W.path (initialTime hlr) x * φ.val (x,l)))
  linarith only [hprod, heq]

private theorem correction_trace_integral_restrict {n : ℕ} {D E : Set (Space n)}
    (hE : MeasurableSet E) (hED : E ⊆ D) {f : Space n → ℝ}
    (hf : ∀ x ∉ E, f x = 0) : (∫ x in D, f x) = ∫ x in E, f x := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := spatialMeasure D) hf,
    spatialMeasure, Measure.restrict_restrict hE, inter_eq_left.mpr hED]

private theorem correction_sum_endpoint_differences {m : ℕ} (u v : Fin m → ℝ)
    (hu : ∀ i, i.val = 0 → u i = 0) (hv : ∀ i, i.val + 1 = m → v i = 0)
    (h : ∀ i j, i.val + 1 = j.val → v i = u j) :
    (∑ i, (v i - u i)) = 0 := by
  cases m with
  | zero => simp
  | succ m =>
    rw [Finset.sum_sub_distrib, Fin.sum_univ_castSucc v, Fin.sum_univ_succ u]
    rw [hu 0 rfl, hv (Fin.last m) rfl]
    simp only [add_zero, zero_add, sub_eq_zero]
    exact Finset.sum_congr rfl fun i _ => h i.castSucc i.succ rfl

set_option maxHeartbeats 800000 in
set_option linter.unusedVariables false in
/-- The restart retains the two traces on the interior fiber, giving weak equality on the box union. -/
theorem successive_correction_interior_weak_equality {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    (ν Λ : ℝ) (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (D₀ : Set (Space n)) (b T : ℝ)
    (hD₀ : ∃ r : ℝ, 0 < r ∧ D₀ = euclideanBall r) (hT : 0 < T)
    (O : CorrectionPartition b (b + T) n) (hO : closure O.carrier ⊆ (spaceTimeCylinder D₀ b (b + T)))
    (a : (Space n × ℝ → HilbertVec n))
    (ha : MemLp a p.q (volume.restrict (spaceTimeCylinder D₀ b (b + T))))
    (q : (Space n × ℝ → ℝ)) (hq : MemLp q ∞ (volume.restrict (spaceTimeCylinder D₀ b (b + T))))
    (hqneg : ∀ᵐ z ∂(volume.restrict (spaceTimeCylinder D₀ b (b + T))), q z ≤ 0)
    (W : CorrectionSlabs p O) (hW : IsInteriorCorrection p A O a q W) :
    (∀ i j : Fin O.slabCount, i.val + 1 = j.val →
      (fun x => (W j).path (initialTime (O.timeStrict (Fin.castSucc_lt_succ (i := j)))) x)
        =ᵐ[spatialMeasure {x | (x, O.time j.castSucc) ∈ O.carrier}]
      fun x => (W i).path (terminalTime (O.timeStrict (Fin.castSucc_lt_succ (i := i)))) x) ∧
    PParabolic.Coefficient.IsWeakSolutionWith p (shiftedField A a) O.carrier W.value W.gradient q := by
  have hopen : IsOpen O.carrier := isOpen_iUnion fun j =>
    (Equation.Internal.Comparison.spatialBox_isOpen (O.lo j) (O.hi j)).prod isOpen_Ioo
  have hsub := subset_closure.trans hO
  have hspace : IsOpen D₀ ∧ Bornology.IsBounded D₀ := by
    obtain ⟨r, _, rfl⟩ := hD₀
    exact ⟨Analysis.isOpen_euclideanBall _, Analysis.isBounded_euclideanBall _⟩
  let C (i : Fin O.slabCount) := spaceTimeCylinder (O.sectionAt i) (O.time i.castSucc) (O.time i.succ)
  let Fib (t : ℝ) := {x : Space n | (x,t) ∈ O.carrier}
  have hFib (t : ℝ) : IsOpen (Fib t) := hopen.preimage (continuous_id.prodMk continuous_const)
  have hl (i : Fin O.slabCount) : O.time i.castSucc < O.time i.succ := O.timeStrict Fin.castSucc_lt_succ
  let ini (i : Fin O.slabCount) := (W i).path (initialTime (hl i))
  let ter (i : Fin O.slabCount) := (W i).path (terminalTime (hl i))
  have hswt (i j : Fin O.slabCount) (hij : i.val + 1 = j.val) :
      O.time i.succ = O.time j.castSucc := congrArg O.time (Fin.ext hij)
  have hleft (i : Fin O.slabCount) : Fib (O.time i.castSucc) ⊆ O.sectionAt i :=
    correction_closed_fiber_subset O i ⟨le_rfl, (hl i).le⟩
  have hright (i : Fin O.slabCount) : Fib (O.time i.succ) ⊆ O.sectionAt i :=
    correction_closed_fiber_subset O i ⟨(hl i).le, le_rfl⟩
  have htrace (i j : Fin O.slabCount) (hij : i.val + 1 = j.val) :
      (fun x => ini j x) =ᵐ[spatialMeasure (Fib (O.time j.castSucc))] fun x => ter i x := by
    have hi : Fib (O.time j.castSucc) ⊆ O.sectionAt i := by
      rw [← hswt i j hij]
      exact hright i
    filter_upwards [ae_mono (Measure.restrict_mono_set _ (hleft j)) (hW.2.2 i j hij),
      ae_restrict_mem (μ := volume) (hFib _).measurableSet] with x hx hxf
    exact hx.trans (indicator_of_mem (hi hxf) _)
  refine ⟨htrace, ?_⟩
  have hE := correction_joined_energy p hspace.1 hspace.2 O hsub W
  have hCarr := (HasEnergyOn.Internal.toLocalEnergy hE).open_carriers.2
  have hmono : volume.restrict O.carrier ≤ volume.restrict (spaceTimeCylinder D₀ b (b + T)) :=
    Measure.restrict_mono_set _ hsub
  have hv₀ := hE.value_memLp
  have hg₀ := hE.gradient_memLp
  rw [slab_cylinder_measure_eq] at hv₀ hg₀
  have hv := hv₀.mono_measure hmono
  have hg := hg₀.mono_measure hmono
  have hCarr' : HasCoherentSpatialGradient p O.carrier W.value W.gradient := by
    refine ⟨hg.aestronglyMeasurable, fun D hD l r hlr hc hC => ?_⟩
    exact hCarr.2 D hD l r hlr hc (hC.trans hsub)
  have hraw := Equation.Internal.Comparison.coherentGradient_hasRawEnergy hv.aestronglyMeasurable hCarr'
  have hqO := hq.mono_measure hmono
  have hF := Internal.memLp_shiftedField p (ν := ν) (Λ := Λ) A Measure.restrict_le_self a (ha.mono_measure hmono) hg
  have hdata : PParabolic.Coefficient.WeakData p (shiftedField A a) O.carrier W.value W.gradient q := by
    refine ⟨hopen, hraw.localBochnerSobolev, hraw.coherent, fun ψ => ?_, hqO⟩
    let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
    exact (hv.neg.integrable_mul
      (Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative ψ.property.1 ψ.property.2.1 p.dual.q _)).add
        (Analysis.Internal.integrable_dual_inner p hF
          (Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient ψ.property.1 ψ.property.2.1 p.q _))
  refine ⟨hdata, fun φ => ?_⟩
  have hCin (i : Fin O.slabCount) : C i ⊆ O.carrier := correction_slab_subset_carrier O i
  have hCm (i : Fin O.slabCount) : MeasurableSet (C i) :=
    (O.isOpen_sectionAt i).measurableSet.prod measurableSet_Ioo
  have hDisj : Pairwise (fun i j => Disjoint (C i) (C j)) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun z hi hj =>
      Set.disjoint_left.mp (correction_slab_time_disjoint O hij) hi.2 hj.2
  have hcover : O.carrier =ᵐ[(volume : Measure (Space n × ℝ))] ⋃ i, C i := by
    have hn : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ range O.time := by
      rw [ae_iff]
      simpa only [not_not, ofPred_mem_eq] using ((finite_range O.time).measure_zero (volume : Measure ℝ))
    have hzn : ∀ᵐ z : Space n × ℝ, z.2 ∉ range O.time := by
      rw [Measure.volume_eq_prod]
      exact Measure.quasiMeasurePreserving_snd.ae hn
    filter_upwards [hzn] with z hz
    change z ∈ O.carrier ↔ z ∈ ⋃ i, C i
    constructor
    · intro hzO
      obtain ⟨i, hi⟩ := partition_exists_slab_of_not_endpoint O (hsub hzO).2 hz
      exact mem_iUnion.mpr ⟨i, (correction_section_iff_fiber O i hi z.1).mpr hzO, hi⟩
    · exact fun hzC => let ⟨i, hi⟩ := mem_iUnion.mp hzC; hCin i hi
  have hp (f : Space n × ℝ → ℝ) (hf : Integrable f (volume.restrict O.carrier)) :
      (∫ z in O.carrier, f z) = ∑ i, ∫ z in C i, f z := by
    rw [setIntegral_congr_set hcover]
    exact integral_iUnion_fintype hCm hDisj fun i => hf.mono_measure (Measure.restrict_mono_set _ (hCin i))
  let P (i : Fin O.slabCount) := ∫ x in O.sectionAt i, ini i x * φ.val (x,O.time i.castSucc)
  let R (i : Fin O.slabCount) := ∫ x in O.sectionAt i, ter i x * φ.val (x,O.time i.succ)
  have hφout (z : Space n × ℝ) (hz : z ∉ O.carrier) : φ.val z = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hz' => hz (φ.property.2.2 hz'))
  have hPR (i j : Fin O.slabCount) (hij : i.val + 1 = j.val) : R i = P j := by
    have hi := hright i
    have hj := hleft j
    have hi' := correction_trace_integral_restrict (hFib _).measurableSet hi
      (f := fun x => ter i x * φ.val (x,O.time i.succ))
      (fun x hx => mul_eq_zero_of_right _ (hφout _ hx))
    have hj' := correction_trace_integral_restrict (hFib _).measurableSet hj
      (f := fun x => ini j x * φ.val (x,O.time j.castSucc))
      (fun x hx => mul_eq_zero_of_right _ (hφout _ hx))
    change (∫ x in O.sectionAt i, _) = ∫ x in O.sectionAt j, _
    rw [hi', hj', hswt i j hij]
    exact integral_congr_ae ((htrace i j hij).symm.mono fun x hx =>
      congrArg (fun y : ℝ => y * φ.val (x,O.time j.castSucc)) hx)
  have hP (i : Fin O.slabCount) (hi : i.val = 0) : P i = 0 := by
    have ht : O.time i.castSucc = b := (congrArg O.time (Fin.ext hi)).trans O.bottom_eq
    dsimp only [P]
    rw [ht]
    have hz (x : Space n) : φ.val (x,b) = 0 := hφout _ (fun h => lt_irrefl _ (hsub h).2.1)
    simp only [hz, mul_zero, integral_zero]
  have hR (i : Fin O.slabCount) (hi : i.val + 1 = O.slabCount) : R i = 0 := by
    have ht : O.time i.succ = b + T := (congrArg O.time (Fin.ext hi)).trans O.top_eq
    dsimp only [R]
    rw [ht]
    have hz (x : Space n) : φ.val (x,b+T) = 0 := hφout _ (fun h => lt_irrefl _ (hsub h).2.2)
    simp only [hz, mul_zero, integral_zero]
  have hsum := correction_sum_endpoint_differences P R hP hR hPR
  have hi (i : Fin O.slabCount) :
      (∫ z in C i, weakIntegrand (shiftedField A a) W.value W.gradient φ.val z) =
        (∫ z in C i, q z * φ.val z) - (R i - P i) := by
    have hbound : Bornology.IsBounded (O.sectionAt i) := hspace.2.subset fun x hx =>
      let ⟨t, ht⟩ := exists_between (hl i)
      (hsub (hCin i (show (x,t) ∈ C i from ⟨hx, ht⟩))).1
    have hiμ := Measure.restrict_mono_set (volume : Measure (Space n × ℝ)) ((hCin i).trans hsub)
    obtain ⟨ψ, hψ⟩ := correction_slab_smooth_cutoff O i hsub φ
    obtain ⟨hlo, hhi⟩ := correction_slab_time_bounds O i
    have he := correction_slab_test_pairing (ν := ν) (Λ := Λ) hbound (hl i) hlo hhi a q
      (ha.mono_measure hiμ) (hq.mono_measure hiμ) (W i) (hW.1 i) ψ
    have hv (z : Space n × ℝ) (hz : z.2 ∈ Icc (O.time i.castSucc) (O.time i.succ)) :
        ψ.val z = φ.val z := (hψ z hz).eq_of_nhds
    have hg (z : Space n × ℝ) (hz : z.2 ∈ Icc (O.time i.castSucc) (O.time i.succ)) :
        testSpatialGradient ψ.val z = testSpatialGradient φ.val z := by
      apply PiLp.ext
      intro j
      change fderiv ℝ ψ.val z _ = fderiv ℝ φ.val z _
      rw [(hψ z hz).fderiv_eq]
    have ht (z : Space n × ℝ) (hz : z.2 ∈ Icc (O.time i.castSucc) (O.time i.succ)) :
        testTimeDerivative ψ.val z = testTimeDerivative φ.val z := by
      unfold testTimeDerivative
      rw [(hψ z hz).fderiv_eq]
    change (∫ z in C i, weakIntegrand (shiftedField A a) (W i).value (W i).gradient ψ.val z) =
      (∫ z in C i, q z * ψ.val z) - _ at he
    rw [setIntegral_congr_fun (hCm i) (g := fun z => q z * φ.val z)
      (fun z hz => congrArg (q z * ·) (hv z (Ioo_subset_Icc_self hz.2)))] at he
    have hR' : (∫ x in O.sectionAt i, ter i x * ψ.val (x,O.time i.succ)) = R i := by
      apply integral_congr_ae
      exact ae_of_all _ fun x => congrArg (ter i x * ·)
        (hv (x,O.time i.succ) ⟨(hl i).le, le_rfl⟩)
    have hP' : (∫ x in O.sectionAt i, ini i x * ψ.val (x,O.time i.castSucc)) = P i := by
      apply integral_congr_ae
      exact ae_of_all _ fun x => congrArg (ini i x * ·)
        (hv (x,O.time i.castSucc) ⟨le_rfl, (hl i).le⟩)
    rw [← hR', ← hP', ← he]
    apply setIntegral_congr_fun (hCm i)
    rintro ⟨x,t⟩ hz
    have hw := correction_slab_value_gradient_eq W i hz.2 x
    have hx : x ∈ O.sectionAt i := hz.1
    simp only [indicator_of_mem hx] at hw
    simp only [weakIntegrand, hw.1, hw.2, hg _ (Ioo_subset_Icc_self hz.2),
      ht _ (Ioo_subset_Icc_self hz.2)]
  rw [hp _ (hdata.integrableTests φ), hp _ (PParabolic.Coefficient.integrable_source_mul_test hqO φ)]
  simp_rw [hi]
  rw [Finset.sum_sub_distrib, hsum, sub_zero]


private noncomputable def correctionRamp (a k t : ℝ) : ℝ :=
  Real.smoothTransition ((t - a) / k)

private theorem correction_ramp_smooth (a k : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (correctionRamp a k) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const k)

private theorem correction_ramp_deriv (a k t : ℝ) :
    deriv (correctionRamp a k) t = deriv Real.smoothTransition ((t-a)/k) / k := by
  have hd : HasDerivAt (fun r : ℝ => (r-a)/k) (1/k) t := by
    simpa only [id_eq] using ((hasDerivAt_id t).sub_const a).div_const k
  change deriv (Real.smoothTransition ∘ fun r : ℝ => (r-a)/k) t = _
  rw [(((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp) _).hasDerivAt.comp t hd).deriv]
  ring

private theorem correction_ramp_deriv_zero {a k t : ℝ}
    (ht : (t-a)/k < 0 ∨ 1 < (t-a)/k) :
    deriv (correctionRamp a k) t = 0 := by
  rw [correction_ramp_deriv]
  suffices deriv Real.smoothTransition ((t-a)/k) = 0 by rw [this, zero_div]
  rcases ht with h | h
  · have he : Real.smoothTransition =ᶠ[𝓝 ((t-a)/k)] fun _ => (0 : ℝ) :=
      (eventually_lt_nhds h).mono fun _ hx => Real.smoothTransition.zero_of_nonpos hx.le
    rw [he.deriv_eq, deriv_const]
  · have he : Real.smoothTransition =ᶠ[𝓝 ((t-a)/k)] fun _ => (1 : ℝ) :=
      (eventually_gt_nhds h).mono fun _ hx => Real.smoothTransition.one_of_one_le hx.le
    rw [he.deriv_eq, deriv_const]

private noncomputable def correctionWindow (l r ε t : ℝ) : ℝ :=
  correctionRamp (l+ε) ε t * correctionRamp (r-ε) (-ε) t

private theorem correction_window_smooth (l r ε : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (correctionWindow l r ε) :=
  (correction_ramp_smooth _ _).mul (correction_ramp_smooth _ _)

private theorem correction_window_range (l r ε t : ℝ) :
    correctionWindow l r ε t ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)⟩

private theorem correction_window_support {l r ε : ℝ} (hε : 0 < ε) :
    tsupport (correctionWindow l r ε) ⊆ Icc (l+ε) (r-ε) := by
  apply closure_minimal _ isClosed_Icc
  intro t ht
  by_contra ht'
  apply ht
  rcases not_and_or.mp (show ¬ (l+ε ≤ t ∧ t ≤ r-ε) from ht') with hl | hr
  · unfold correctionWindow correctionRamp
    rw [Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_ge hl)) hε.le), zero_mul]
  · unfold correctionWindow correctionRamp
    rw [Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (le_of_not_ge hr)) (neg_nonpos.mpr hε.le)),
      mul_zero]

private theorem correction_window_one {l r ε t : ℝ} (hε : 0 < ε)
    (hl : l+2*ε ≤ t) (hr : t ≤ r-2*ε) : correctionWindow l r ε t = 1 := by
  have hL : 1 ≤ (t-(l+ε))/ε := (le_div_iff₀ hε).mpr (by linarith)
  have hR : 1 ≤ (t-(r-ε))/(-ε) := (le_div_iff_of_neg (neg_neg_of_pos hε)).mpr (by linarith)
  simp only [correctionWindow, correctionRamp, Real.smoothTransition.one_of_one_le hL,
    Real.smoothTransition.one_of_one_le hR, mul_one]

private theorem correction_window_deriv {l r ε t : ℝ} (hε : 0 < ε)
    (hgap : 4*ε < r-l) :
    deriv (correctionWindow l r ε) t =
      deriv (correctionRamp (l+ε) ε) t + deriv (correctionRamp (r-ε) (-ε)) t := by
  change deriv (correctionRamp (l+ε) ε * correctionRamp (r-ε) (-ε)) t = _
  rw [deriv_mul
    ((correction_ramp_smooth _ _).differentiable (by simp) t)
    ((correction_ramp_smooth _ _).differentiable (by simp) t)]
  have hL : correctionRamp (l+ε) ε t * deriv (correctionRamp (r-ε) (-ε)) t =
      deriv (correctionRamp (r-ε) (-ε)) t := by
    by_cases h : l+2*ε ≤ t
    · rw [show correctionRamp (l+ε) ε t = 1 from
        Real.smoothTransition.one_of_one_le ((le_div_iff₀ hε).mpr (by linarith)), one_mul]
    · rw [correction_ramp_deriv_zero (Or.inr
        ((lt_div_iff_of_neg (neg_neg_of_pos hε)).mpr (by linarith))), mul_zero]
  have hR : deriv (correctionRamp (l+ε) ε) t * correctionRamp (r-ε) (-ε) t =
      deriv (correctionRamp (l+ε) ε) t := by
    by_cases h : t ≤ r-2*ε
    · rw [show correctionRamp (r-ε) (-ε) t = 1 from Real.smoothTransition.one_of_one_le
        ((le_div_iff_of_neg (neg_neg_of_pos hε)).mpr (by linarith)), mul_one]
    · rw [correction_ramp_deriv_zero (Or.inr ((lt_div_iff₀ hε).mpr (by linarith))), zero_mul]
  rw [hL, hR]

private theorem correction_ramp_pairing {l r a k : ℝ} (hk : k ≠ 0)
    (ha : a ∈ Ioo l r) (hak : a+k ∈ Ioo l r) (f : ℝ → ℝ) :
    (∫ t in Ioo l r, deriv (correctionRamp a k) t * f t) =
       (if 0 < k then 1 else -1) *
         (∫ s in (0 : ℝ)..1, deriv Real.smoothTransition s * f (a+k*s)) := by
  let g (t : ℝ) := deriv (correctionRamp a k) t * f t
  have hs : Icc (min a (a+k)) (max a (a+k)) ⊆ Ioo l r := by
    intro t ht
    exact ⟨(lt_min ha.1 hak.1).trans_le ht.1, ht.2.trans_lt (max_lt ha.2 hak.2)⟩
  have hz (t : ℝ) (ht : t ∉ Icc (min a (a+k)) (max a (a+k))) : g t = 0 := by
    have hh : (t-a)/k < 0 ∨ 1 < (t-a)/k := by
      rcases lt_or_gt_of_ne hk with hn | hp
      · rw [min_eq_right (by linarith), max_eq_left (by linarith)] at ht
        rcases not_and_or.mp ht with h | h
        · exact Or.inr ((lt_div_iff_of_neg hn).mpr (by linarith))
        · exact Or.inl ((div_lt_iff_of_neg hn).mpr (by linarith))
      · rw [min_eq_left (by linarith), max_eq_right (by linarith)] at ht
        rcases not_and_or.mp ht with h | h
        · exact Or.inl ((div_lt_iff₀ hp).mpr (by linarith))
        · exact Or.inr ((lt_div_iff₀ hp).mpr (by linarith))
    simp only [g, correction_ramp_deriv_zero hh, zero_mul]
  have he : (∫ t in Ioo l r, g t) = ∫ t in Icc (min a (a+k)) (max a (a+k)), g t := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume.restrict (Ioo l r)) hz,
      Measure.restrict_restrict isClosed_Icc.measurableSet, inter_eq_left.mpr hs]
  have hchange := intervalIntegral.integral_comp_mul_add g (a := 0) (b := 1) hk a
  simp only [mul_zero, zero_add, mul_one, smul_eq_mul] at hchange
  have hprod (s : ℝ) : g (k*s+a) = k⁻¹ * (deriv Real.smoothTransition s * f (a+k*s)) := by
    have hh : (k*s+a-a)/k = s := by field_simp; ring
    dsimp only [g]
    rw [correction_ramp_deriv, hh, add_comm (k*s) a]
    ring
  simp_rw [hprod] at hchange
  rw [intervalIntegral.integral_const_mul, add_comm k a] at hchange
  have hchange' := mul_left_cancel₀ (inv_ne_zero hk) hchange
  change (∫ t in Ioo l r, g t) = _
  rw [he, hchange']
  rcases lt_or_gt_of_ne hk with hn | hp
  · rw [intervalIntegral.integral_of_ge (by linarith : a+k ≤ a),
      min_eq_right (by linarith : a+k ≤ a), max_eq_left (by linarith : a+k ≤ a),
      ← integral_Icc_eq_integral_Ioc]
    simp only [if_neg hn.not_gt]
    ring
  · rw [intervalIntegral.integral_of_le (by linarith : a ≤ a+k),
      min_eq_left (by linarith : a ≤ a+k), max_eq_right (by linarith : a ≤ a+k),
      ← integral_Icc_eq_integral_Ioc]
    simp only [if_pos hp, one_mul]

private theorem correction_window_pairing_limit {l r : ℝ} (hlr : l < r)
    {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun ε => ∫ t in Ioo l r, deriv (correctionWindow l r ε) t * f t)
      (𝓝[>] (0 : ℝ)) (𝓝 (f l - f r)) := by
  have hcont (a : ℝ) (k : ℝ) : Continuous (fun ε : ℝ =>
      ∫ s in (0 : ℝ)..1, deriv Real.smoothTransition s * f (a+k*ε+k*ε*s)) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    have hθ : Continuous (deriv Real.smoothTransition) :=
      (Real.smoothTransition.contDiff (n := ⊤)).continuous_deriv (by simp)
    exact (hθ.comp continuous_snd).mul (hf.comp (by fun_prop))
  have hone : (∫ s in (0 : ℝ)..1, deriv Real.smoothTransition s) = 1 := by
    rw [intervalIntegral.integral_deriv_eq_sub
      (fun x _ => (Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp) x)
      (((Real.smoothTransition.contDiff (n := ⊤)).continuous_deriv (by simp)).intervalIntegrable 0 1),
      Real.smoothTransition.one, Real.smoothTransition.zero, sub_zero]
  have hlim (a : ℝ) (k : ℝ) : Tendsto (fun ε : ℝ =>
      ∫ s in (0 : ℝ)..1, deriv Real.smoothTransition s * f (a+k*ε+k*ε*s))
      (𝓝[>] 0) (𝓝 (f a)) := by
    have ht := (hcont a k).continuousAt (x := 0) |>.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa only [mul_zero, zero_mul, add_zero, intervalIntegral.integral_mul_const, hone, one_mul] using ht
  refine ((hlim l 1).sub (hlim r (-1))).congr' ?_
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < (r-l)/4 :=
    (eventually_lt_nhds (show 0 < (r-l)/4 by linarith)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hsmall] with ε hε hsmall
  have hpos : 0 < ε := hε
  have hc (a k : ℝ) : IntegrableOn (fun t => deriv (correctionRamp a k) t * f t) (Ioo l r) :=
    (((correction_ramp_smooth a k).continuous_deriv (by simp)).mul hf).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  simp_rw [correction_window_deriv hpos (by linarith : 4*ε < r-l), add_mul]
  rw [integral_add (hc _ _) (hc _ _),
    correction_ramp_pairing hpos.ne' (by constructor <;> linarith) (by constructor <;> linarith),
    correction_ramp_pairing (neg_ne_zero.mpr hpos.ne') (by constructor <;> linarith)
      (by constructor <;> linarith)]
  simp only [if_pos hpos, if_neg (neg_nonpos.mpr hpos.le).not_gt, one_mul, neg_mul, sub_eq_add_neg]

private theorem correction_window_integral_limit {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {l r : ℝ} {τ : X → ℝ} (hτm : Measurable τ)
    (hτ : ∀ᵐ z ∂μ, τ z ∈ Ioo l r) {g : X → ℝ} (hg : Integrable g μ) :
    Tendsto (fun ε => ∫ z, correctionWindow l r ε (τ z) * g z ∂μ)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ z, g z ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun z => ‖g z‖) ?_ ?_ hg.norm ?_
  · exact Eventually.of_forall fun ε => ((correction_window_smooth l r ε).continuous.measurable.comp hτm).aestronglyMeasurable.mul hg.aestronglyMeasurable
  · exact Eventually.of_forall fun ε => ae_of_all _ fun z => by
      rw [norm_mul, Real.norm_of_nonneg (correction_window_range l r ε _).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (correction_window_range l r ε _).2
  · filter_upwards [hτ] with z hz
    refine tendsto_const_nhds.congr' ?_
    have hε : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < min (τ z-l) (r-τ z) / 2 :=
      (eventually_lt_nhds (show 0 < min (τ z-l) (r-τ z) / 2 from
        div_pos (lt_min (sub_pos.mpr hz.1) (sub_pos.mpr hz.2)) (by norm_num))).filter_mono
        nhdsWithin_le_nhds
    filter_upwards [hε, self_mem_nhdsWithin] with ε he hp
    rw [correction_window_one (show 0 < ε from hp)
      (by linarith only [he, min_le_left (τ z-l) (r-τ z)])
      (by linarith only [he, min_le_right (τ z-l) (r-τ z)]), one_mul]

set_option maxHeartbeats 450000 in
private theorem correction_slab_full_window {n : ℕ} {D : Set (Space n)} {l r : ℝ}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) (hlr : l < r)
    {b c : ℝ} (φ : Analysis.smoothTestSubmodule (spaceTimeCylinder D b c))
    (hφ : ∀ z, 0 ≤ φ.val z) (B : StructureOperator n)
    (w : Space n × ℝ → ℝ) (J : Space n × ℝ → HilbertVec n) (q : Space n × ℝ → ℝ)
    (P : HPath D l r)
    (hP : ∀ᵐ t ∂timeMeasure l r, (fun x => w (x,t.val)) =ᵐ[spatialMeasure D] P.interior t)
    (hw : Integrable (fun z => w z * φ.val z) (volume.restrict (spaceTimeCylinder D l r)))
    (hI : Integrable (weakIntegrand B w J φ) (volume.restrict (spaceTimeCylinder D l r)))
    (hQ : Integrable (fun z => q z * φ.val z) (volume.restrict (spaceTimeCylinder D l r)))
    (htest : ∀ ψ : Analysis.smoothTestSubmodule (spaceTimeCylinder D l r), (∀ z, 0 ≤ ψ.val z) →
      (∫ z in spaceTimeCylinder D l r, q z * ψ.val z) ≤
        ∫ z in spaceTimeCylinder D l r, weakIntegrand B w J ψ z) :
    (∫ z in spaceTimeCylinder D l r, q z * φ.val z) +
      (∫ x in D, P (initialTime hlr) x * φ.val (x,l)) -
      (∫ x in D, P (terminalTime hlr) x * φ.val (x,r)) ≤
      ∫ z in spaceTimeCylinder D l r, weakIntegrand B w J φ z := by
  let μ := (volume : Measure (Space n × ℝ)).restrict (spaceTimeCylinder D l r)
  let g (z : Space n × ℝ) := q z * φ.val z - weakIntegrand B w J φ z
  let v (z : Space n × ℝ) := w z * φ.val z
  have hτ : ∀ᵐ z ∂μ, z.2 ∈ Ioo l r :=
    (ae_restrict_mem (hD.measurableSet.prod measurableSet_Ioo)).mono fun _ hz => hz.2
  have hg := correction_window_integral_limit (l := l) (r := r) measurable_snd hτ (hQ.sub hI)
  obtain ⟨H, rfl⟩ : ∃ H, c = b + H := ⟨c-b, by ring⟩
  obtain ⟨Q, hQc, hQrep, _⟩ :=
    Obstacle.Internal.Resolutivity.Dirichlet.dd2_smooth_test_value_path_C1 hDb φ
  -- Represent the cutoff derivative term by a continuous Hilbert pairing in time.
  let f (t : ℝ) := inner ℝ (P (projIcc l r hlr.le t)) (Q t)
  have hf : Continuous f := (P.continuous.comp continuous_projIcc).inner hQc.continuous
  have hslice (s : ClosedTime l r) : f s.val = ∫ x in D, P s x * φ.val (x,s.val) := by
    dsimp only [f]
    rw [show projIcc l r hlr.le s.val = s from projIcc_of_mem hlr.le s.property, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hQrep s.val] with x hx
    change inner ℝ (P s x) (Q s.val x) = _
    rw [Real.inner_apply, hx, mul_comm]
  have hderiv (ε : ℝ) : Integrable (fun z => deriv (correctionWindow l r ε) z.2 * v z) μ := by
    have hc := (correction_window_smooth l r ε).continuous_deriv (by simp)
    obtain ⟨K, hK⟩ := (isCompact_Icc (a := l) (b := r)).exists_bound_of_continuousOn hc.continuousOn
    exact hw.bdd_mul (hc.comp continuous_snd).aestronglyMeasurable
      (hτ.mono fun z hz => hK z.2 (Ioo_subset_Icc_self hz))
  have hpair (ε : ℝ) : (∫ z, deriv (correctionWindow l r ε) z.2 * v z ∂μ) =
      ∫ t in Ioo l r, deriv (correctionWindow l r ε) t * f t := by
    rw [slab_integral_fubini _ (hderiv ε),
      ← FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp]
    apply integral_congr_ae
    filter_upwards [hP] with t ht
    have he := hslice (Time.toClosed t)
    change f t.val = ∫ x in D, P.interior t x * φ.val (x,t.val) at he
    rw [he, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ht] with x hx
    change deriv (correctionWindow l r ε) t.val * (w (x,t.val) * φ.val (x,t.val)) = _
    rw [hx]
  have hlim := correction_window_pairing_limit hlr hf
  have hle : (∫ z, g z ∂μ) ≤ -(f l - f r) := by
    apply le_of_tendsto_of_tendsto hg hlim.neg
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have he : 0 < ε := hε
    let χ := correctionWindow l r ε
    let ψ (z : Space n × ℝ) := χ z.2 * φ.val z
    have hχ := correction_window_smooth l r ε
    have hψc : ContDiff ℝ (⊤ : ℕ∞) ψ := (hχ.comp contDiff_snd).mul φ.property.1
    have hψs : tsupport ψ ⊆ tsupport φ.val ∩ Prod.snd ⁻¹' tsupport χ := by
      apply closure_minimal _ (isClosed_tsupport φ.val |>.inter ((isClosed_tsupport χ).preimage continuous_snd))
      intro z hz
      exact ⟨subset_tsupport _ (right_ne_zero_of_mul hz),
        subset_tsupport _ (left_ne_zero_of_mul hz)⟩
    let Ψ : Analysis.smoothTestSubmodule (spaceTimeCylinder D l r) :=
      ⟨ψ, hψc, φ.property.2.1.isCompact.of_isClosed_subset (isClosed_tsupport ψ) (hψs.trans inter_subset_left),
        fun z hz => ⟨(φ.property.2.2 (hψs hz).1).1, by
          have ht := correction_window_support he (hψs hz).2
          exact ⟨by linarith only [he, ht.1], by linarith only [he, ht.2]⟩⟩⟩
    have hqχ : Integrable (fun z : Space n × ℝ => χ z.2 * (q z * φ.val z)) μ :=
      hQ.bdd_mul (hχ.continuous.comp continuous_snd).aestronglyMeasurable
        (ae_of_all _ fun z => by
          rw [Real.norm_of_nonneg (correction_window_range l r ε z.2).1]
          exact (correction_window_range l r ε z.2).2)
    have hIχ : Integrable (fun z : Space n × ℝ => χ z.2 * weakIntegrand B w J φ z) μ :=
      hI.bdd_mul (hχ.continuous.comp continuous_snd).aestronglyMeasurable
        (ae_of_all _ fun z => by
          rw [Real.norm_of_nonneg (correction_window_range l r ε z.2).1]
          exact (correction_window_range l r ε z.2).2)
    have hT := htest Ψ fun z => mul_nonneg (correction_window_range l r ε z.2).1 (hφ z)
    change (∫ z, q z * ψ z ∂μ) ≤ ∫ z, weakIntegrand B w J ψ z ∂μ at hT
    have hqe : (fun z => q z * ψ z) = fun z => χ z.2 * (q z * φ.val z) := by
      funext z
      dsimp only [ψ]
      ring
    have hie : weakIntegrand B w J ψ = fun z =>
        χ z.2 * weakIntegrand B w J φ z - deriv χ z.2 * v z := by
      funext z
      simp only [weakIntegrand, ψ,
        Equation.LocalEnergy.Weak.testTimeDerivative_mul_time χ φ.val hχ φ.property.1,
        Equation.LocalEnergy.Weak.testSpatialGradient_mul_time χ φ.val hχ φ.property.1,
        inner_smul_right, v]
      ring
    rw [hqe, hie, integral_sub hIχ (hderiv ε)] at hT
    change (∫ z, χ z.2 * g z ∂μ) ≤ -(∫ t in Ioo l r, deriv χ t * f t)
    simp_rw [g, mul_sub]
    rw [integral_sub hqχ hIχ, ← hpair ε]
    linarith only [hT]
  have hl := hslice (initialTime hlr)
  have hr := hslice (terminalTime hlr)
  change f l = _ at hl
  change f r = _ at hr
  rw [hl, hr, integral_sub hQ hI] at hle
  change _ ≤ -((∫ x in D, P (initialTime hlr) x * φ.val (x,l)) -
    ∫ x in D, P (terminalTime hlr) x * φ.val (x,r)) at hle
  linarith only [hle]

private theorem correction_sum_endpoint_nonpos {m : ℕ} (u v : Fin m → ℝ)
    (hu : ∀ i, i.val = 0 → u i = 0) (hv : ∀ i, i.val + 1 = m → v i = 0)
    (h : ∀ i j, i.val + 1 = j.val → v i ≤ u j) :
    (∑ i, (v i - u i)) ≤ 0 := by
  cases m with
  | zero => simp
  | succ m =>
    rw [Finset.sum_sub_distrib, Fin.sum_univ_castSucc v, Fin.sum_univ_succ u,
      hu 0 rfl, hv (Fin.last m) rfl, add_zero, zero_add, sub_nonpos]
    exact Finset.sum_le_sum fun i _ => h i.castSucc i.succ rfl

set_option maxHeartbeats 900000 in
/-- The nonnegative restart jumps preserve the slab supersolution inequality. -/
theorem successive_correction_distributional_inequality {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    (ν Λ : ℝ) (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (D₀ : Set (Space n)) (b T : ℝ)
    (hD₀ : ∃ r : ℝ, 0 < r ∧ D₀ = euclideanBall r) (hT : 0 < T)
    (O : CorrectionPartition b (b + T) n) (hO : closure O.carrier ⊆ (spaceTimeCylinder D₀ b (b + T)))
    (a : (Space n × ℝ → HilbertVec n)) (ha : MemLp a p.q (volume.restrict (spaceTimeCylinder D₀ b (b + T))))
    (q : (Space n × ℝ → ℝ)) (hq : MemLp q ∞ (volume.restrict (spaceTimeCylinder D₀ b (b + T))))
    (hqneg : ∀ᵐ z ∂(volume.restrict (spaceTimeCylinder D₀ b (b + T))), q z ≤ 0)
    (W : CorrectionSlabs p O) (hW : IsInteriorCorrection p A O a q W) :
    PParabolic.Coefficient.IsWeakSupersolutionWith p (shiftedField A a) (spaceTimeCylinder D₀ b (b + T)) W.value W.gradient q := by
  have hsub := subset_closure.trans hO
  obtain ⟨hopen, hbound⟩ : IsOpen D₀ ∧ Bornology.IsBounded D₀ := by
    obtain ⟨r, _, rfl⟩ := hD₀
    exact ⟨Analysis.isOpen_euclideanBall r, Analysis.isBounded_euclideanBall r⟩
  let U := spaceTimeCylinder D₀ b (b+T)
  let C (i : Fin O.slabCount) := spaceTimeCylinder D₀ (O.time i.castSucc) (O.time i.succ)
  let S (i : Fin O.slabCount) := spaceTimeCylinder (O.sectionAt i) (O.time i.castSucc) (O.time i.succ)
  have hl (i : Fin O.slabCount) : O.time i.castSucc < O.time i.succ :=
    O.timeStrict Fin.castSucc_lt_succ
  have hSin (i : Fin O.slabCount) : S i ⊆ U := (correction_slab_subset_carrier O i).trans hsub
  have hsec (i : Fin O.slabCount) : O.sectionAt i ⊆ D₀ := by
    intro x hx
    obtain ⟨t, ht⟩ := exists_between (hl i)
    exact (hSin i (show (x,t) ∈ S i from ⟨hx, ht⟩)).1
  have hCin (i : Fin O.slabCount) : C i ⊆ U := by
    intro z hz
    obtain ⟨hb, hc⟩ := correction_slab_time_bounds O i
    exact ⟨hz.1, hb.trans_lt hz.2.1, hz.2.2.trans_le hc⟩
  have hE := correction_joined_energy p hopen hbound O hsub W
  have hraw := (HasEnergyOn.Internal.toLocalEnergy hE).open_carriers
  have hv := hE.value_memLp
  have hg := hE.gradient_memLp
  rw [slab_cylinder_measure_eq] at hv hg
  have hF := Internal.memLp_shiftedField p (ν := ν) (Λ := Λ) A Measure.restrict_le_self a ha hg
  let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  have hdata : PParabolic.Coefficient.WeakData p (shiftedField A a) U W.value W.gradient q := by
    refine ⟨hopen.prod isOpen_Ioo, hraw.1, hraw.2, fun ψ => ?_, hq⟩
    exact (hv.neg.integrable_mul
      (Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative ψ.property.1 ψ.property.2.1 p.dual.q _)).add
        (Analysis.Internal.integrable_dual_inner p hF
          (Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient ψ.property.1 ψ.property.2.1 p.q _))
  have hwn := (successive_corrections_nonpositive hn p ν Λ A D₀ b T hD₀ hT O hO a ha q hq hqneg W hW).2
  have hnS (i : Fin O.slabCount) : ∀ᵐ z ∂volume.restrict (S i), (W i).value z ≤ 0 := by
    filter_upwards [ae_mono (Measure.restrict_mono_set _ (hSin i)) hwn,
      ae_restrict_mem ((O.isOpen_sectionAt i).measurableSet.prod measurableSet_Ioo)] with z hz hs
    have he := (correction_slab_value_gradient_eq W i hs.2 z.1).1
    rw [indicator_of_mem hs.1] at he
    exact he ▸ hz
  have hnEnd (i : Fin O.slabCount) : ∀ᵐ x ∂spatialMeasure (O.sectionAt i),
      (W i).path (terminalTime (hl i)) x ≤ 0 := by
    let V : HPath (O.sectionAt i) (O.time i.castSucc) (O.time i.succ) := ⟨fun _ => 0, continuous_const⟩
    have hV : ∀ᵐ t ∂timeMeasure (O.time i.castSucc) (O.time i.succ),
        (fun _ : Space n => (0 : ℝ)) =ᵐ[spatialMeasure (O.sectionAt i)] V.interior t :=
      ae_of_all _ fun _ => (Lp.coeFn_zero ℝ 2 (spatialMeasure (O.sectionAt i))).symm
    have hWi := (W i).energy.value_memLp
    rw [slab_cylinder_measure_eq] at hWi
    have he := ae_time_order_on_closed_slab _ (O.isOpen_sectionAt i) _ _ (hl i)
      (W i).path V (W i).value 0 hWi.aestronglyMeasurable aestronglyMeasurable_zero
      (W i).value_eq hV (hnS i) (terminalTime (hl i))
    filter_upwards [he, Lp.coeFn_zero ℝ 2 (spatialMeasure (O.sectionAt i))] with x hx h0
    exact hx.trans_eq h0
  let P (i : Fin O.slabCount) : HPath D₀ (O.time i.castSucc) (O.time i.succ) :=
    ⟨fun t => slab_zeroExtensionLp (O.isOpen_sectionAt i) ((W i).path t),
      (slab_zero_extension_lp_continuous (O.isOpen_sectionAt i) (hsec i)).comp (W i).path.continuous⟩
  have hP (i : Fin O.slabCount) (t : ClosedTime (O.time i.castSucc) (O.time i.succ)) :
      (P i t : Space n → ℝ) =ᵐ[spatialMeasure D₀]
        (O.sectionAt i).indicator ((W i).path t : Space n → ℝ) :=
    slab_zeroExtensionLp_ae (O.isOpen_sectionAt i) _
  let ini (i : Fin O.slabCount) := P i (initialTime (hl i))
  let ter (i : Fin O.slabCount) := P i (terminalTime (hl i))
  have hjump (i j : Fin O.slabCount) (hij : i.val + 1 = j.val) :
      ∀ᵐ x ∂spatialMeasure D₀, ter i x ≤ ini j x := by
    have hnew := zeroExtension_indicator_ae (hoU := O.isOpen_sectionAt j) (D := D₀) (hW.2.2 i j hij)
    have hreplace := (ae_restrict_iff' (O.isOpen_sectionAt j).measurableSet).mp
      (ae_mono (Measure.restrict_mono_set _ (hsec j)) (hP i (terminalTime (hl i))))
    have he : (ini j : Space n → ℝ) =ᵐ[spatialMeasure D₀]
        (O.sectionAt j).indicator (ter i : Space n → ℝ) := by
      filter_upwards [hP j (initialTime (hl j)), hnew, ae_mono Measure.restrict_le_self hreplace]
        with x h₁ h₂ h₃
      rw [h₁, h₂]
      by_cases hx : x ∈ O.sectionAt j
      · rw [indicator_of_mem hx, indicator_of_mem hx]
        exact (h₃ hx).symm
      · rw [indicator_of_notMem hx, indicator_of_notMem hx]
    have hn' := ae_mono (μ := spatialMeasure D₀) (ν := (volume : Measure (Space n))) Measure.restrict_le_self
      ((ae_restrict_iff' (μ := (volume : Measure (Space n))) (O.isOpen_sectionAt i).measurableSet).mp (hnEnd i))
    have hneg : ∀ᵐ x ∂spatialMeasure D₀, ter i x ≤ 0 := by
      filter_upwards [hP i (terminalTime (hl i)), hn'] with x hx hn
      change ter i x = _ at hx
      rw [hx]
      by_cases h : x ∈ O.sectionAt i
      · rw [indicator_of_mem h]; exact hn h
      · rw [indicator_of_notMem h]
    have hoff : ∀ᵐ x ∂spatialMeasure D₀, x ∉ O.sectionAt i → ter i x = 0 :=
      (hP i (terminalTime (hl i))).mono fun x hx hs => hx.trans (indicator_of_notMem hs _)
    exact (nonnegative_correction_switch_jump D₀ _ _ (ter i) (ini j) hoff he hneg).mono
      fun _ hx => sub_nonneg.mp hx.2
  refine ⟨hdata, fun φ hφ => ?_⟩
  have hCm (i : Fin O.slabCount) : MeasurableSet (C i) := hopen.measurableSet.prod measurableSet_Ioo
  have hDisj : Pairwise (fun i j => Disjoint (C i) (C j)) :=
    fun _ _ hij => Set.disjoint_left.mpr fun _ hi hj =>
      Set.disjoint_left.mp (correction_slab_time_disjoint O hij) hi.2 hj.2
  have hcover : U =ᵐ[(volume : Measure (Space n × ℝ))] ⋃ i, C i := by
    have hn : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ range O.time := by
      rw [ae_iff]
      simpa only [not_not, ofPred_mem_eq] using ((finite_range O.time).measure_zero (volume : Measure ℝ))
    have hzn : ∀ᵐ z : Space n × ℝ, z.2 ∉ range O.time := by
      rw [Measure.volume_eq_prod]
      exact Measure.quasiMeasurePreserving_snd.ae hn
    filter_upwards [hzn] with z hz
    change z ∈ U ↔ z ∈ ⋃ i, C i
    constructor
    · intro hzU
      obtain ⟨i, hi⟩ := partition_exists_slab_of_not_endpoint O hzU.2 hz
      exact mem_iUnion.mpr ⟨i, hzU.1, hi⟩
    · exact fun hzC => let ⟨i, hi⟩ := mem_iUnion.mp hzC; hCin i hi
  have hμ (i : Fin O.slabCount) :
      volume.restrict (C i) ≤ volume.restrict U := Measure.restrict_mono_set _ (hCin i)
  have hsplit (f : Space n × ℝ → ℝ) (hf : Integrable f (volume.restrict U)) :
      (∫ z in U, f z) = ∑ i, ∫ z in C i, f z := by
    rw [setIntegral_congr_set hcover]
    exact integral_iUnion_fintype hCm hDisj fun i => hf.mono_measure (hμ i)
  let L (i : Fin O.slabCount) := ∫ x in D₀, ini i x * φ.val (x,O.time i.castSucc)
  let R (i : Fin O.slabCount) := ∫ x in D₀, ter i x * φ.val (x,O.time i.succ)
  have hφout (z : Space n × ℝ) (hz : z ∉ U) : φ.val z = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hz' => hz (φ.property.2.2 hz'))
  have hL (i : Fin O.slabCount) (hi : i.val = 0) : L i = 0 := by
    have ht : O.time i.castSucc = b := (congrArg O.time (Fin.ext hi)).trans O.bottom_eq
    dsimp only [L]
    rw [ht]
    have hz (x : Space n) : φ.val (x,b) = 0 := hφout _ (fun h => lt_irrefl _ h.2.1)
    simp only [hz, mul_zero, integral_zero]
  have hR (i : Fin O.slabCount) (hi : i.val + 1 = O.slabCount) : R i = 0 := by
    have ht : O.time i.succ = b + T := (congrArg O.time (Fin.ext hi)).trans O.top_eq
    dsimp only [R]
    rw [ht]
    have hz (x : Space n) : φ.val (x,b+T) = 0 := hφout _ (fun h => lt_irrefl _ h.2.2)
    simp only [hz, mul_zero, integral_zero]
  have hLR (i j : Fin O.slabCount) (hij : i.val + 1 = j.val) : R i ≤ L j := by
    have ht : O.time i.succ = O.time j.castSucc := congrArg O.time (Fin.ext hij)
    have hp (s : ℝ) : MemLp (fun x : Space n => φ.val (x,s)) 2 (spatialMeasure D₀) := by
      have hc : Continuous (fun x : Space n => φ.val (x,s)) :=
        φ.property.1.continuous.comp (continuous_id.prodMk continuous_const)
      have hs : HasCompactSupport (fun x : Space n => φ.val (x,s)) := by
        apply HasCompactSupport.of_support_subset_isCompact (φ.property.2.1.isCompact.image continuous_fst)
        intro x hx
        exact ⟨(x,s), subset_tsupport _ hx, rfl⟩
      exact (hc.memLp_of_hasCompactSupport hs).restrict _
    dsimp only [R, L]
    rw [ht]
    apply integral_mono_ae ((Lp.memLp (ter i)).integrable_mul (hp _))
      ((Lp.memLp (ini j)).integrable_mul (hp _))
    exact (hjump i j hij).mono fun x hx => mul_le_mul_of_nonneg_right hx (hφ _)
  have hsum := correction_sum_endpoint_nonpos L R hL hR hLR
  have hqφ := PParabolic.Coefficient.integrable_source_mul_test hq φ
  have hvφ : Integrable (fun z => W.value z * φ.val z) (volume.restrict U) :=
    hv.integrable_mul ((φ.property.1.continuous.memLp_of_hasCompactSupport (p := p.dual.q) φ.property.2.1).restrict _)
  have htest (i : Fin O.slabCount) :
      (∫ z in C i, q z * φ.val z) + L i - R i ≤
        ∫ z in C i, weakIntegrand (shiftedField A a) W.value W.gradient φ z := by
    have hpoint (z : Space n × ℝ) (hz : z ∈ C i) :
        W.value z = (S i).indicator (W i).value z ∧ W.gradient z = (S i).indicator (W i).gradient z := by
      rcases z with ⟨x,t⟩
      obtain ⟨h₁, h₂⟩ := correction_slab_value_gradient_eq W i hz.2 x
      by_cases hx : x ∈ O.sectionAt i
      · have ht : (x,t) ∈ S i := ⟨hx, hz.2⟩
        simpa only [indicator_of_mem hx, indicator_of_mem ht] using And.intro h₁ h₂
      · have ht : (x,t) ∉ S i := fun ht => hx ht.1
        simpa only [indicator_of_notMem hx, indicator_of_notMem ht] using And.intro h₁ h₂
    have hrep : ∀ᵐ t ∂timeMeasure (O.time i.castSucc) (O.time i.succ),
        (fun x => W.value (x,t.val)) =ᵐ[spatialMeasure D₀] (P i).interior t := by
      filter_upwards [(W i).value_eq] with t ht
      have hi := zeroExtension_indicator_ae (hoU := O.isOpen_sectionAt i) (D := D₀) ht
      filter_upwards [hi, hP i (Time.toClosed t)] with x he hp
      exact ((correction_slab_value_gradient_eq W i t.property x).1.trans he).trans hp.symm
    apply correction_slab_full_window hopen hbound (hl i) φ hφ (shiftedField A a)
      W.value W.gradient q (P i) hrep (hvφ.mono_measure (hμ i))
      ((hdata.integrableTests φ).mono_measure (hμ i)) (hqφ.mono_measure (hμ i))
    intro ψ hψ
    obtain ⟨h₁, h₂⟩ := zero_extended_slab_test_inequalities hn p ν Λ A _
      (O.isOpen_sectionAt i) (hbound.subset (hsec i)) _ _ (hl i) D₀ hopen hbound (hsec i)
      a (ha.mono_measure (hμ i)) q (hq.mono_measure (hμ i)) (ae_mono (hμ i) hqneg)
      (W i) (hW.1 i) (hnS i) ψ hψ
    refine (h₁.trans h₂).trans_eq ?_
    apply setIntegral_congr_fun (hCm i)
    intro z hz
    rw [weakIntegrand, weakIntegrand, (hpoint z hz).1, (hpoint z hz).2]
  rw [hsplit _ hqφ, hsplit _ (hdata.integrableTests φ)]
  have H := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin O.slabCount))) => htest i
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib] at H
  rw [Finset.sum_sub_distrib] at hsum
  linarith only [H, hsum]

public theorem correction_scalar_interval_inequality {b c : ℝ} {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : IntegrableOn g (Ioo b c))
    (hweak : ∀ θ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) θ → HasCompactSupport θ →
      tsupport θ ⊆ Ioo b c → (∀ t, 0 ≤ θ t) →
      (∫ t in Ioo b c, -(deriv θ t * f t) + θ t * g t) ≤ 0)
    {l r : ℝ} (hl : b ≤ l) (hr : r ≤ c) (hlr : l < r) :
    f r - f l + (∫ t in l..r, g t) ≤ 0 := by
  let I := Ioo l r
  have hI : I ⊆ Ioo b c := Ioo_subset_Ioo hl hr
  have hgi := hg.mono_set hI
  have hGL := correction_window_integral_limit (l := l) (r := r)
    (X := ℝ) (μ := volume.restrict I) (τ := id) measurable_id
    (ae_restrict_mem measurableSet_Ioo) hgi
  have hFL := correction_window_pairing_limit hlr hf
  have h : -(f l - f r) + (∫ t in I, g t) ≤ 0 := by
    apply le_of_tendsto (hFL.neg.add hGL)
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have he : 0 < ε := hε
    let θ := correctionWindow l r ε
    have hθc : ContDiff ℝ (⊤ : ℕ∞) θ := correction_window_smooth _ _ _
    have hθs : tsupport θ ⊆ I := fun t ht => by
      have hh := correction_window_support he ht
      exact ⟨by linarith only [hh.1, he], by linarith only [hh.2, he]⟩
    have hθb : HasCompactSupport θ :=
      isCompact_Icc.of_isClosed_subset (isClosed_tsupport θ) (correction_window_support he)
    have h0 := hweak θ hθc hθb (hθs.trans hI) fun t => (correction_window_range l r ε t).1
    have hoff (t : ℝ) (ht : t ∉ I) : -(deriv θ t * f t) + θ t * g t = 0 := by
      have hs : t ∉ tsupport θ := mt (fun h => hθs h) ht
      rw [deriv_of_notMem_tsupport hs, image_eq_zero_of_notMem_tsupport hs, zero_mul,
        neg_zero, zero_mul, add_zero]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume.restrict (Ioo b c)) hoff,
      Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr hI] at h0
    have hi₁ : IntegrableOn (fun t => -(deriv θ t * f t)) I :=
      (((hθc.continuous_deriv (by simp)).mul hf).neg).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hi₂ : IntegrableOn (fun t => θ t * g t) I :=
      hgi.bdd_mul hθc.continuous.aestronglyMeasurable (ae_of_all _ fun t => by
        rw [Real.norm_of_nonneg (correction_window_range l r ε t).1]
        exact (correction_window_range l r ε t).2)
    rw [integral_add hi₁ hi₂, integral_neg] at h0
    exact h0
  rw [intervalIntegral.integral_of_le hlr.le, ← restrict_Ioo_eq_restrict_Ioc]
  linarith only [h]

open Equation.Internal.LocalEnergy.Weak.Trace (productTest contDiff_productTest
  hasCompactSupport_productTest tsupport_productTest productTest_timeDerivative
  productTest_spatialGradient)
open FunctionSpaces.Internal.Evolution.AbstractEnergy (hToDual hToDual_apply)
open FunctionSpaces.Internal.Evolution (integral_timeMeasure_comp)
open FunctionSpaces.Internal (sourceMixedInclusion sourceMixedInclusion_injective)
open Equation.Internal.LocalEnergy.Weak (ae_timeMeasure_iff ae_spatial_sections)
open FunctionSpaces.Internal (sourceMixedPositivePart sourceMixedPositivePart_spec source_A5_positivePart_continuity)

set_option maxHeartbeats 450000 in
private theorem correction_mixed_tensor_interval {n : ℕ} (p : Exponent) {D : Set (Space n)}
    (hD : IsOpen D) {b c : ℝ} (hbc : b < c) (P : HPath D b c)
    (v : Space n × ℝ → ℝ) (F : Space n × ℝ → HilbertVec n)
    (hv : MemLp v p.q (volume.restrict (spaceTimeCylinder D b c)))
    (hF : MemLp F p.dual.q (volume.restrict (spaceTimeCylinder D b c)))
    (hP : ∀ᵐ t ∂timeMeasure b c, (fun x => v (x,t.val)) =ᵐ[spatialMeasure D] P.interior t)
    (G : ℝ → StrongDual ℝ (MixedGraph p hD)) (hG : MemLp G p.dual.q volume)
    (hGrep : ∀ᵐ t ∂timeMeasure b c, ∀ w : MixedGraph p hD,
      G t.val w = ∫ x in D, inner ℝ (F (x,t.val)) (w.val.fst.val.snd x))
    (hweak : ∀ ψ : Analysis.smoothTestSubmodule (spaceTimeCylinder D b c), (∀ z, 0 ≤ ψ.val z) →
      (∫ z in spaceTimeCylinder D b c, -v z * testTimeDerivative ψ.val z +
        inner ℝ (F z) (testSpatialGradient ψ.val z)) ≤ 0)
    (w : MixedGraph p hD) {ζ : Space n → ℝ} (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ)
    (hcζ : HasCompactSupport ζ) (hsζ : tsupport ζ ⊆ D) (hζpos : ∀ x, 0 ≤ ζ x)
    (hwv : (w.val.snd : Space n → ℝ) =ᵐ[spatialMeasure D] ζ)
    (hwg : (w.val.fst.val.snd : Space n → HilbertVec n) =ᵐ[spatialMeasure D]
      FunctionSpaces.smoothSpatialGradient ζ)
    {l r : ℝ} (hl : b ≤ l) (hr : r ≤ c) (hlr : l < r) :
    inner ℝ (P (projIcc b c hbc.le r) - P (projIcc b c hbc.le l)) (sourceMixedInclusion p hD w) +
      (∫ t in l..r, G t w) ≤ 0 := by
  let g (t : ℝ) := G t w
  let f (t : ℝ) := inner ℝ (P (projIcc b c hbc.le t)) (sourceMixedInclusion p hD w)
  have hf : Continuous f := (P.continuous.comp continuous_projIcc).inner continuous_const
  have hg : IntegrableOn g (Ioo b c) :=
    ((ContinuousLinearMap.apply ℝ ℝ w).comp_memLp' (hG.restrict (Ioo b c))).integrable
      p.dual.q_one_lt.le
  suffices hh : ∀ θ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) θ → HasCompactSupport θ →
      tsupport θ ⊆ Ioo b c → (∀ t, 0 ≤ θ t) →
      (∫ t in Ioo b c, -(deriv θ t * f t) + θ t * g t) ≤ 0 by
    simpa only [f, g, inner_sub_left] using
      correction_scalar_interval_inequality (b := b) (c := c) (f := f) (g := g) hf hg hh hl hr hlr
  intro θ hθ hcθ hsθ hθpos
  let ψ : Analysis.smoothTestSubmodule (spaceTimeCylinder D b c) :=
    ⟨productTest ζ θ, contDiff_productTest hζ hθ, hasCompactSupport_productTest hcζ hcθ,
      tsupport_productTest.trans (prod_mono hsζ hsθ)⟩
  let μ := (volume : Measure (Space n × ℝ)).restrict (spaceTimeCylinder D b c)
  let a (z : Space n × ℝ) := -v z * testTimeDerivative ψ.val z
  let j (z : Space n × ℝ) := inner ℝ (F z) (testSpatialGradient ψ.val z)
  let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  have ha : Integrable a μ := hv.neg.integrable_mul
    (Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative ψ.property.1 ψ.property.2.1 p.dual.q _)
  have hj : Integrable j μ := Analysis.Internal.integrable_dual_inner p hF
    (Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient ψ.property.1 ψ.property.2.1 p.q _)
  rw [← integral_timeMeasure_comp]
  refine Eq.trans_le (integral_congr_ae (g := fun t : Time b c => ∫ x in D, a (x,t.val) + j (x,t.val)) ?_) ?_
  · filter_upwards [hP, hGrep, (slab_integrable_sections ha).2, (slab_integrable_sections hj).2]
      with t ht htG htA htJ
    have hproj : projIcc b c hbc.le t.val = Time.toClosed t :=
      projIcc_of_mem hbc.le (Time.toClosed t).property
    change -(deriv θ t.val * f t.val) + θ t.val * g t.val =
      ∫ x in D, a (x,t.val) + j (x,t.val)
    rw [integral_add htA htJ]
    have hA : (∫ x in D, a (x,t.val)) = -(deriv θ t.val * f t.val) := by
      dsimp only [f]
      rw [hproj, L2.inner_def, ← integral_const_mul, ← integral_neg]
      apply integral_congr_ae
      filter_upwards [ht, hwv] with x hx hzx
      change -v (x,t.val) * testTimeDerivative (productTest ζ θ) (x,t.val) =
        -(deriv θ t.val * inner ℝ (P.interior t x) (w.val.snd x))
      rw [productTest_timeDerivative hζ hθ, hx, Real.inner_apply, hzx]
      ring
    have hJ : (∫ x in D, j (x,t.val)) = θ t.val * g t.val := by
      dsimp only [g]
      rw [htG, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hwg] with x hx
      simp only [j, ψ, productTest_spatialGradient hζ hθ, inner_smul_right, ← hx]
    rw [hA, hJ]
  · change (∫ t : Time b c, (∫ x in D, (a+j) (x,t.val)) ∂timeMeasure b c) ≤ 0
    rw [← slab_integral_fubini _ (ha.add hj)]
    exact hweak ψ fun z => mul_nonneg (hζpos z.1) (hθpos z.2)

open Equation.Internal.LocalEnergy.Weak.Testing (backwardTimeAverage memLp_backwardTimeAverage)
open FunctionSpaces.Internal.Evolution
open scoped InnerProductSpace

private theorem correction_backward_average_window {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] {h : ℝ} (hh : 0 < h) (g : ℝ → V) (x : ℝ) :
    backwardTimeAverage h g x = h⁻¹ • ∫ s in x-h..x, g s := by
  rw [backwardTimeAverage, ← intervalIntegral.integral_of_le hh.le,
    intervalIntegral.integral_comp_sub_left, sub_zero]

set_option maxHeartbeats 1200000 in
private theorem correction_positive_energy_interval {n : ℕ} (p : Exponent) {D : Set (Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) {b c : ℝ} (hbc : b < c)
    (P : HPath D b c) (v : Space n × ℝ → ℝ) (F : Space n × ℝ → HilbertVec n)
    (hv : MemLp v p.q (volume.restrict (spaceTimeCylinder D b c)))
    (hF : MemLp F p.dual.q (volume.restrict (spaceTimeCylinder D b c)))
    (hP : ∀ᵐ t ∂timeMeasure b c, (fun x => v (x,t.val)) =ᵐ[spatialMeasure D] P.interior t)
    (G : ℝ → StrongDual ℝ (MixedGraph p hD)) (hG : MemLp G p.dual.q volume)
    (hGrep : ∀ᵐ t ∂timeMeasure b c, ∀ w : MixedGraph p hD,
      G t.val w = ∫ x in D, inner ℝ (F (x,t.val)) (w.val.fst.val.snd x))
    (hweak : ∀ ψ : Analysis.smoothTestSubmodule (spaceTimeCylinder D b c), (∀ z, 0 ≤ ψ.val z) →
      (∫ z in spaceTimeCylinder D b c, -v z * testTimeDerivative ψ.val z +
        inner ℝ (F z) (testSpatialGradient ψ.val z)) ≤ 0)
    (w : Time b c → MixedGraph p hD) (hw : MemLp w p.q (timeMeasure b c))
    (hwP : ∀ᵐ t ∂timeMeasure b c, sourceMixedInclusion p hD (w t) = Lp.posPart (P.interior t))
    {l r : ℝ} (hl : b < l) (hr : r < c) (hlr : l ≤ r) :
    let E (t : ℝ) := (1 / 2 : ℝ) * ‖Lp.posPart (P (projIcc b c hbc.le t))‖ ^ 2
    E r - E l + (∫ t in Icc l r, G t (IntervalPartition.zeroExtend w t)) ≤ 0 := by
  obtain ⟨H, rfl⟩ : ∃ H, c = b + H := ⟨c-b, by ring⟩
  let j := sourceMixedInclusion p hD
  let Z (x : ℝ) := P (projIcc b (b+H) hbc.le x)
  let E (t : ℝ) := (1 / 2 : ℝ) * ‖Lp.posPart (Z t)‖ ^ 2
  let w₀ := IntervalPartition.zeroExtend w
  let I := Icc l r
  let μ := (volume : Measure ℝ).restrict I
  have hw₀ : MemLp w₀ p.q volume := Internal.evolution_timeZeroExtend_memLp hw
  have hI : I ⊆ Ioo b (b+H) := fun x hx => ⟨hl.trans_le hx.1, hx.2.trans_lt hr⟩
  have hproj (t : Time b (b+H)) : Z t.val = P.interior t :=
    congrArg P (projIcc_of_mem hbc.le (Time.toClosed t).property)
  have hw₀P : ∀ᵐ t ∂μ, j (w₀ t) = Lp.posPart (Z t) := by
    refine ae_restrict_of_ae_restrict_of_subset hI (ae_timeMeasure_iff.mp ?_)
    filter_upwards [hwP] with t ht
    simpa only [w₀, Internal.evolution_timeZeroExtend_coe, hproj] using ht
  let ε (k : ℕ) := ((l-b)/2) * (1 / ((k : ℝ) + 1))
  have hε (k : ℕ) : 0 < ε k :=
    mul_pos (by linarith) (one_div_pos.mpr (by positivity))
  have hεsmall (k : ℕ) : ε k < l-b := by
    have hh : 1 / ((k : ℝ)+1) ≤ 1 := div_le_one_of_le₀ (by simp) (by positivity)
    have h := mul_le_of_le_one_right (show 0 ≤ (l-b)/2 by linarith) hh
    dsimp only [ε]
    linarith
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ((l-b)/2)
  let Gε (k : ℕ) := backwardTimeAverage (ε k) G
  let e (k : ℕ) (x : ℝ) : StrongDual ℝ (MixedGraph p hD) :=
    (ε k)⁻¹ • hToDual j (Z x - Z (x-ε k)) + Gε k x
  have hZ : Continuous Z := P.continuous.comp continuous_projIcc
  have hec (k : ℕ) : Continuous (e k) := by
    have hc : Continuous (fun x : ℝ => hToDual j (Z x - Z (x-ε k))) :=
      (hToDual j).continuous.comp (hZ.sub (hZ.comp (continuous_id.sub continuous_const)))
    exact (hc.const_smul ((ε k)⁻¹)).add
      (Equation.Internal.LocalEnergy.Weak.Testing.continuous_backwardTimeAverage p.dual hG (hε k))
  have hwpos : ∀ᵐ t ∂timeMeasure b (b+H), ∀ᵐ x ∂spatialMeasure D, 0 ≤ (w t).val.snd x := by
    filter_upwards [hwP] with t ht
    change (w t).val.snd = _ at ht
    rw [ht]
    exact (Lp.coeFn_posPart (P.interior t)).mono fun x hx => hx.symm ▸ le_max_right _ _
  have htest (k : ℕ) :
      (∫ x, e k x (w₀ x) ∂μ) ≤ 0 := by
    let d (t : Time b (b+H)) := I.indicator (e k) t.val
    have hm : MemLp d p.dual.q (timeMeasure b (b+H)) := by
      have hh := (Internal.evolution_continuous_memLp_on_Icc (hec k) l r p.dual.q)
      exact Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mpr
        (((memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr hh).restrict _)
    let K : Set (Time b (b+H)) := Subtype.val ⁻¹' I
    have hK : MeasurableSet K := measurable_subtype_coe measurableSet_Icc
    let s := K.indicator w
    have hs := hw.indicator hK.nullMeasurableSet
    have hspos : ∀ᵐ t ∂timeMeasure b (b+H), ∀ᵐ x ∂spatialMeasure D, 0 ≤ (s t).val.snd x := by
      filter_upwards [hwpos] with t ht
      by_cases hi : t ∈ K
      · simpa only [s, indicator_of_mem hi] using ht
      · rw [show s t = 0 from indicator_of_notMem hi _]
        exact (Lp.coeFn_zero ℝ 2 (spatialMeasure D)).mono fun x hx => hx.ge
    have htest' : ∀ (φ : Analysis.smoothTestSubmodule (spaceTimeCylinder D b (b+H)))
        (ψ : Time b (b+H) → MixedGraph p hD), (∀ z, 0 ≤ φ.val z) →
        MemLp ψ p.q (timeMeasure b (b+H)) →
        (∀ᵐ t ∂timeMeasure b (b+H), (fun x => (ψ t).val.snd x) =ᵐ[spatialMeasure D]
          fun x => φ.val (x,t.val)) →
        (∫ t, d t (ψ t) ∂timeMeasure b (b+H)) ≤ 0 := by
      intro φ ψ hφ _ hψ
      apply integral_nonpos_of_ae
      obtain ⟨χ, _, hχv, hχg⟩ :=
        Obstacle.Internal.Resolutivity.Dirichlet.dd2_smooth_joint_test_in_X p hD hDb φ
      filter_upwards [hψ] with t ht
      change d t (ψ t) ≤ 0
      by_cases hi : t.val ∈ I
      · rw [show d t = e k t.val from indicator_of_mem hi _]
        have heq : ψ t = χ t :=
          sourceMixedInclusion_injective p hD (Lp.ext (ht.trans (hχv t).symm))
        rw [heq]
        let ζ (x : Space n) := φ.val (x,t.val)
        have he := φ.property.1.comp (contDiff_id.prodMk (contDiff_const (c := t.val)))
        have hc : HasCompactSupport ζ := by
          apply HasCompactSupport.of_support_subset_isCompact (φ.property.2.1.isCompact.image continuous_fst)
          intro x hx
          exact ⟨(x,t.val), subset_tsupport _ hx, rfl⟩
        have hζs : tsupport ζ ⊆ D := by
          have hh : tsupport ζ ⊆ (fun x : Space n => (x,t.val)) ⁻¹' tsupport φ.val :=
            closure_minimal (fun x hx => subset_tsupport _ hx)
              ((isClosed_tsupport φ.val).preimage (continuous_id.prodMk continuous_const))
          exact fun x hx => (φ.property.2.2 (hh hx)).1
        have hgrad : ((χ t).val.fst.val.snd : Space n → HilbertVec n) =ᵐ[spatialMeasure D]
            FunctionSpaces.smoothSpatialGradient ζ :=
          (hχg t).mono fun x hx => hx.trans
            (Equation.LocalEnergy.Weak.smoothSpatialGradient_slice_eq_testSpatialGradient
              (φ.property.1.differentiable (by simp)) x t.val).symm
        have hinc := correction_mixed_tensor_interval p hD hbc P v F hv hF hP G hG hGrep hweak
          (χ t) he hc hζs (fun x => hφ (x,t.val)) (hχv t) hgrad
          (l := t.val-ε k) (r := t.val) (by linarith only [hi.1, hεsmall k])
          t.property.2.le (by linarith only [hε k])
        have hh := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (hε k).le) hinc
        have hGi : IntervalIntegrable G volume (t.val-ε k) t.val := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (sub_le_self _ (hε k).le)]
          exact (hG.restrict _).integrable p.dual.q_one_lt.le
        have havg : Gε k t.val (χ t) = (ε k)⁻¹ * ∫ s in t.val-ε k..t.val, G s (χ t) := by
          change backwardTimeAverage (ε k) G t.val (χ t) = _
          rw [correction_backward_average_window (hε k), smul_apply,
            ContinuousLinearMap.intervalIntegral_apply hGi]
          rfl
        simpa only [e, Z, j, add_apply, smul_apply,
          hToDual_apply, smul_eq_mul, havg, ← mul_add] using hh
      · simp only [d, indicator_of_notMem hi, zero_apply, le_refl]
    have HD := mixed_nonnegative_test_density p D hD hDb b (b+H) hbc 0 MemLp.zero d hm
      (by
        intro φ ψ hφ hψ hrep
        simpa only [Pi.zero_apply, inner_zero_left, integral_zero, add_zero] using
          htest' φ ψ hφ hψ hrep)
      s hs hspos l r hl hr (ae_of_all _ fun t ht => indicator_of_notMem (show t ∉ K from ht) w)
    have hμeq : (volume.restrict (Ioo b (b+H))).restrict I = μ :=
      Measure.restrict_restrict_of_subset hI
    rw [← hμeq, ← integral_indicator measurableSet_Icc,
      ← integral_timeMeasure_comp (fun x => I.indicator (fun y => e k y (w₀ y)) x)]
    refine Eq.trans_le (integral_congr_ae (g := fun t => d t (s t) +
      (∫ x in D, inner ℝ (0 : HilbertVec n) ((s t).val.fst.val.snd x))) ?_) HD
    filter_upwards with t
    by_cases hi : t.val ∈ I
    · have hk : t ∈ K := hi
      simp only [d, s, w₀, Internal.evolution_timeZeroExtend_coe, indicator_of_mem hi, indicator_of_mem hk,
        inner_zero_left, integral_zero, add_zero]
    · simp only [d, indicator_of_notMem hi, zero_apply, inner_zero_left, integral_zero, add_zero]
  have hElim : Tendsto (fun k => ∫ x, (ε k)⁻¹ * (E x-E (x-ε k)) ∂μ)
      atTop (𝓝 (E r-E l)) := by
    have hEc : Continuous E := continuous_const.mul
      ((Lp.continuous_posPart.comp hZ).norm.pow 2)
    have hh := (Internal.evolution_integral_scalar_quotient_limit (hEc.comp continuous_neg)
      (s := -r) (t := -l) (neg_le_neg hlr)).comp
      (tendsto_nhdsWithin_iff.mpr ⟨hεlim, Eventually.of_forall hε⟩)
    simp only [Function.comp_def, neg_neg] at hh
    rw [← neg_sub (E l) (E r)]
    apply hh.neg.congr
    intro k
    let g (x : ℝ) := (ε k)⁻¹ * (E (-(x+ε k)) - E (-x))
    change -(∫ x in Icc (-r) (-l), g x) = ∫ x in Icc l r, (ε k)⁻¹ * (E x-E (x-ε k))
    rw [integral_Icc_eq_integral_Ioc (x := -r) (y := -l),
      ← intervalIntegral.integral_of_le (neg_le_neg hlr),
      integral_Icc_eq_integral_Ioc (x := l) (y := r), ← intervalIntegral.integral_of_le hlr,
      ← intervalIntegral.integral_comp_neg g (a := l) (b := r), ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only [g]
    rw [neg_neg, show -(-x + ε k) = x-ε k by ring]
    ring
  have hGlim₀ := Wiener.LocalEnergy.Weak.Testing.tendsto_eLpNorm_backwardTimeAverage_sub
    p.dual hG hε hεlim
  have hGlim : Tendsto (fun k => eLpNorm (Gε k - G) p.dual.q μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hGlim₀
      (fun _ => zero_le) (fun _ => eLpNorm_mono_measure _ Measure.restrict_le_self)
  have hmG (k : ℕ) : MemLp (Gε k) p.dual.q μ :=
    (memLp_backwardTimeAverage p.dual hG (hε k)).restrict _
  have hpair := Internal.evolution_dual_pairing_integral_tendsto p (hw₀.restrict I) (hG.restrict I)
    (fun _ : ℕ => hw₀.restrict I) hmG
    (by simpa only [sub_self, eLpNorm_zero] using tendsto_const_nhds) hGlim
  apply le_of_tendsto (hElim.add hpair)
  refine Eventually.of_forall fun k => ?_
  have hEint : Integrable (fun x => (ε k)⁻¹ * (E x-E (x-ε k))) μ := by
    have hc : Continuous E := continuous_const.mul ((Lp.continuous_posPart.comp hZ).norm.pow 2)
    exact (Internal.evolution_continuous_memLp_on_Icc
      ((hc.sub (hc.comp (continuous_id.sub continuous_const))).const_mul ((ε k)⁻¹))
      l r 1).integrable le_rfl
  have hi (d : ℝ → StrongDual ℝ (MixedGraph p hD)) (hd : MemLp d p.dual.q μ) :
      Integrable (fun x => d x (w₀ x)) μ := Internal.evolution_dual_pairing_integrable p (hw₀.restrict I) hd
  have hGi : Integrable (fun x => Gε k x (w₀ x)) μ := hi _ (hmG k)
  have hei : Integrable (fun x => e k x (w₀ x)) μ :=
    hi _ (Internal.evolution_continuous_memLp_on_Icc (hec k) l r p.dual.q)
  change (∫ x, (ε k)⁻¹ * (E x-E (x-ε k)) ∂μ) + (∫ x, Gε k x (w₀ x) ∂μ) ≤ 0
  rw [← integral_add hEint hGi]
  refine (integral_mono_ae (hEint.add hGi) hei ?_).trans (htest k)
  filter_upwards [hw₀P] with x hx
  obtain ⟨_, _, _, hE⟩ := Coefficient.Internal.positivePartEnergyDifferentiability D hD.measurableSet
  have hconv := (hE (Z x) (Z (x-ε k)-Z x)).2.1
  rw [add_sub_cancel, inner_sub_right] at hconv
  have hle : E x-E (x-ε k) ≤ inner ℝ (Z x-Z (x-ε k)) (Lp.posPart (Z x)) := by
    rw [inner_sub_left, real_inner_comm (Lp.posPart (Z x)) (Z x),
      real_inner_comm (Lp.posPart (Z x)) (Z (x-ε k))]
    dsimp only [E]
    linarith only [hconv]
  simp only [e, add_apply, smul_apply, smul_eq_mul,
    hToDual_apply, hx, Pi.add_apply, add_le_add_iff_right]
  exact mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (hε k).le)

set_option maxHeartbeats 1300000 in
/-- The positive part on the larger slab uses the two actual Hilbert paths. -/
theorem nested_slab_endpoint_positive_part_test {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    (ν Λ : ℝ) (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (D : Set (Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D) (b c : ℝ) (hbc : b < c)
    (D₁ : Set (Space n)) (hD₁ : IsOpen D₁) (hsub : D₁ ⊆ D)
    (a : (Space n × ℝ → HilbertVec n)) (ha : MemLp a p.q (volume.restrict (spaceTimeCylinder D b c)))
    (q : (Space n × ℝ → ℝ)) (hq : MemLp q ∞ (volume.restrict (spaceTimeCylinder D b c)))
    (W : CorrectionSlab p hD b c) (hW : W.Solves A a q) (W₁ : CorrectionSlab p hD₁ b c)
    (U₁ : HPath D b c)
    (hU₁ : ∀ t, (U₁ t : Space n → ℝ) =ᵐ[spatialMeasure D] D₁.indicator (W₁.path t : Space n → ℝ))
    (hW₁ : PParabolic.Coefficient.IsWeakSupersolutionWith p (shiftedField A a)
      (spaceTimeCylinder D b c) ((spaceTimeCylinder D₁ b c).indicator W₁.value)
      ((spaceTimeCylinder D₁ b c).indicator W₁.gradient) q)
    (hbottom : ∀ᵐ x ∂spatialMeasure D, W.path (initialTime hbc) x ≤ U₁ (initialTime hbc) x) :
    ∀ᵐ t ∂timeMeasure b c,
      (∫ x in D, (positivePart (W.path.interior t x - U₁.interior t x)) ^ (2 : ℕ)) / 2 +
      (∫ z in (spaceTimeCylinder D b t.val) ∩ {z | (spaceTimeCylinder D₁ b c).indicator W₁.value z < W.value z},
        inner ℝ (shiftedField A a z (W.gradient z) -
          shiftedField A a z ((spaceTimeCylinder D₁ b c).indicator W₁.gradient z))
          (W.gradient z - (spaceTimeCylinder D₁ b c).indicator W₁.gradient z)) ≤ 0 := by
  let Q := spaceTimeCylinder D b c
  let Q₁ := spaceTimeCylinder D₁ b c
  let μ := (volume : Measure (Space n × ℝ)).restrict Q
  let u := Q₁.indicator W₁.value
  let J := Q₁.indicator W₁.gradient
  let v := W.value - u
  let Y := W.gradient - J
  let F (z : Space n × ℝ) := shiftedField A a z (W.gradient z) - shiftedField A a z (J z)
  obtain ⟨P₁, s₁, hP₁, hs₁, hs₁v, hs₁g, hE⟩ :=
    correction_spatial_energy_zero_extension p D₁ hD₁ (hDb.subset hsub) b c hbc D hD hDb hsub W₁ hDb
  have hPeq : P₁ = U₁ := by
    ext t : 1
    exact Lp.ext ((hP₁ t).trans (hU₁ t).symm)
  rw [hPeq] at hs₁v
  let P : HPath D b c := W.path - U₁
  have hu : ∀ᵐ t ∂timeMeasure b c, (fun x => u (x,t.val)) =ᵐ[spatialMeasure D] U₁.interior t := by
    filter_upwards [W₁.value_eq] with t ht
    filter_upwards [zeroExtension_indicator_ae (hoU := hD₁) (D := D) ht, hU₁ (Time.toClosed t)]
      with x hx hxe
    have hi : u (x,t.val) = D₁.indicator (fun y => W₁.value (y,t.val)) x := by
      by_cases h : x ∈ D₁
      · rw [show u (x,t.val) = _ from indicator_of_mem (show (x,t.val) ∈ Q₁ from ⟨h,t.property⟩) _,
          indicator_of_mem h]
      · rw [show u (x,t.val) = _ from indicator_of_notMem
          (show (x,t.val) ∉ Q₁ from fun hz => h hz.1) _, indicator_of_notMem h]
    exact (hi.trans hx).trans hxe.symm
  have hP : ∀ᵐ t ∂timeMeasure b c, (fun x => v (x,t.val)) =ᵐ[spatialMeasure D] P.interior t := by
    filter_upwards [W.value_eq, hu] with t ht hu'
    exact (ht.sub hu').trans (Lp.coeFn_sub (W.path.interior t) (U₁.interior t)).symm
  have hv : MemLp v p.q μ := by
    rw [show μ = cylinderMeasure D b c from (slab_cylinder_measure_eq D b c).symm]
    exact W.energy.value_memLp.sub hE.value_memLp
  have hY₀ := W.energy.gradient_memLp
  have hY₁ := hE.gradient_memLp
  rw [slab_cylinder_measure_eq] at hY₀ hY₁
  have hY : MemLp Y p.q μ := hY₀.sub hY₁
  have hF : MemLp F p.dual.q μ :=
    (Internal.memLp_shiftedField p (ν := ν) (Λ := Λ) A Measure.restrict_le_self a ha hY₀).sub
      (Internal.memLp_shiftedField p (ν := ν) (Λ := Λ) A Measure.restrict_le_self a ha hY₁)
  have hweak (ψ : Analysis.smoothTestSubmodule Q) (hψ : ∀ z, 0 ≤ ψ.val z) :
      (∫ z in Q, -v z * testTimeDerivative ψ.val z + inner ℝ (F z) (testSpatialGradient ψ.val z)) ≤ 0 := by
    have H := correction_slab_test_pairing (ν := ν) (Λ := Λ) hDb hbc le_rfl le_rfl a q ha hq W hW ψ
    have hzero (x : Space n × ℝ) (ht : x ∉ Q) : ψ.val x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hz => ht (ψ.property.2.2 hz))
    have ha₀ (x : Space n) : ψ.val (x,b) = 0 := hzero _ (by simp [Q, spaceTimeCylinder])
    have ha₁ (x : Space n) : ψ.val (x,c) = 0 := hzero _ (by simp [Q, spaceTimeCylinder])
    simp only [ha₀, ha₁, mul_zero, integral_zero, sub_zero] at H
    have hS := hW₁.2 ψ hψ
    have he : (fun z => -v z * testTimeDerivative ψ.val z + inner ℝ (F z) (testSpatialGradient ψ.val z)) =
        fun z => weakIntegrand (shiftedField A a) W.value W.gradient ψ z -
          weakIntegrand (shiftedField A a) u J ψ z := by
      funext z
      simp only [weakIntegrand, Pi.sub_apply, F, v, inner_sub_left]
      ring
    rw [he, integral_sub _ (hW₁.1.integrableTests ψ), H]
    · exact sub_nonpos.mpr hS
    · let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
      have hV₀ := W.energy.value_memLp
      rw [slab_cylinder_measure_eq] at hV₀
      exact (hV₀.neg.integrable_mul
        (Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative ψ.property.1 ψ.property.2.1 p.dual.q _)).add
        (Analysis.Internal.integrable_dual_inner p
          (Internal.memLp_shiftedField p (ν := ν) (Λ := Λ) A Measure.restrict_le_self a ha hY₀)
          (Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient ψ.property.1 ψ.property.2.1 p.q _))
  let : IsFiniteMeasure (spatialMeasure D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  obtain ⟨FF, hFF, hFFrep⟩ := PParabolic.Analysis.Internal.exists_lp_sections
    (μ := spatialMeasure D) (ν := volume.restrict (Ioo b c)) p.dual F
      (show MemLp F p.dual.q (cylinderMeasure D b c) from by
        rw [slab_cylinder_measure_eq]; exact hF)
  obtain ⟨g, hg, hgrepr⟩ :=
    FunctionSpaces.Internal.Resolutivity.Dirichlet.exists_source_graph_flux_dual p hD
      (fun t : Time b c => FF t.val) (Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mpr hFF)
  let G := IntervalPartition.zeroExtend (fun t => -g t)
  have hG := Internal.evolution_timeZeroExtend_memLp hg.neg
  have hGrep : ∀ᵐ t ∂timeMeasure b c, ∀ w : MixedGraph p hD,
      G t.val w = ∫ x in D, inner ℝ (F (x,t.val)) (w.val.fst.val.snd x) := by
    filter_upwards [ae_timeMeasure_iff.mpr hFFrep] with t ht
    intro w
    have he : G t.val = -g t := Internal.evolution_timeZeroExtend_coe _ t
    rw [he, neg_apply, hgrepr, neg_neg]
    exact integral_congr_ae (ht.mono fun x hx => congrArg (fun y => inner ℝ y (w.val.fst.val.snd x)) hx)
  let s := W.profile - s₁
  let w (t : Time b c) := sourceMixedPositivePart hn p hD (s t)
  have hs : MemLp s p.q (timeMeasure b c) := W.profile_memLp.sub hs₁
  have hw : MemLp w p.q (timeMeasure b c) := by
    have hc := (source_A5_positivePart_continuity hn p hD (c-b) (sub_pos.mpr hbc)).1
    exact hs.of_le (hc.comp_aestronglyMeasurable hs.aestronglyMeasurable)
      (ae_of_all _ fun t => (sourceMixedPositivePart_spec hn p hD (s t)).2.2.2)
  have hsP : ∀ᵐ t ∂timeMeasure b c, sourceMixedInclusion p hD (s t) = P.interior t := by
    filter_upwards [W.profile_eq, hs₁v] with t ht ht₁
    simp only [s, Pi.sub_apply, map_sub, ht, ht₁]
    rfl
  have hwP : ∀ᵐ t ∂timeMeasure b c, sourceMixedInclusion p hD (w t) = Lp.posPart (P.interior t) := by
    filter_upwards [hsP] with t ht
    apply Lp.ext
    have he := (sourceMixedPositivePart_spec hn p hD (s t)).1
    rw [show (s t).val.snd = P.interior t from ht] at he
    exact he.trans (Lp.coeFn_posPart (P.interior t)).symm
  let R (z : Space n × ℝ) := {y | 0 < v y}.indicator (fun y => inner ℝ (F y) (Y y)) z
  have hRi : Integrable R μ :=
    (Analysis.Internal.integrable_dual_inner p hF hY).indicator₀
      (aestronglyMeasurable_const.nullMeasurableSet_lt hv.aestronglyMeasurable)
  have hwg : ∀ᵐ t ∂timeMeasure b c, ∀ᵐ x ∂spatialMeasure D,
      (w t).val.fst.val.snd x = if 0 < v (x,t.val) then Y (x,t.val) else 0 := by
    filter_upwards [W.gradient_eq, hs₁g, hP, hsP] with t ht ht₁ hp hsp
    have hcomp : ((s t).val.fst.val.fst : Space n → ℝ) =ᵐ[spatialMeasure D] (s t).val.snd :=
      (s t).property
    have hsx := (hcomp.trans (show
        ((s t).val.snd : Space n → ℝ) =ᵐ[spatialMeasure D] P.interior t from
      ae_of_all _ fun x => congrArg (fun z : ValueLp D => z x) hsp)).trans hp.symm
    have hsy : ((s t).val.fst.val.snd : Space n → HilbertVec n) =ᵐ[spatialMeasure D]
        fun x => Y (x,t.val) := by
      have hJ (x : Space n) : J (x,t.val) = D₁.indicator (fun y => W₁.gradient (y,t.val)) x := by
        by_cases hx : x ∈ D₁
        · rw [show J (x,t.val) = _ from indicator_of_mem (show (x,t.val) ∈ Q₁ from ⟨hx,t.property⟩) _,
            indicator_of_mem hx]
        · rw [show J (x,t.val) = _ from indicator_of_notMem
            (show (x,t.val) ∉ Q₁ from fun hz => hx hz.1) _, indicator_of_notMem hx]
      exact (Lp.coeFn_sub (W.profile t).val.fst.val.snd (s₁ t).val.fst.val.snd).trans
        (ht.symm.sub (ht₁.trans (ae_of_all _ fun x => (hJ x).symm)))
    filter_upwards [(sourceMixedPositivePart_spec hn p hD (s t)).2.2.1, hsx, hsy] with x hx hxv hxg
    simp only [w, hx, FunctionSpaces.SobolevTruncation.levelGradient, indicator_apply, mem_ofPred_eq, hxv, hxg]
  have hmatch : ∀ᵐ t ∂timeMeasure b c, G t.val (w t) = ∫ x in D, R (x,t.val) := by
    filter_upwards [hGrep, hwg] with t ht hg'
    rw [ht]
    apply integral_congr_ae
    filter_upwards [hg'] with x hx
    by_cases h : 0 < v (x,t.val)
    · rw [if_pos h] at hx
      simp only [hx, R, indicator_of_mem (show (x,t.val) ∈ {y | 0 < v y} from h)]
    · rw [if_neg h] at hx
      simp only [hx, inner_zero_right, R, indicator_of_notMem (show (x,t.val) ∉ {y | 0 < v y} from h)]
  let E (t : ℝ) := (1 / 2 : ℝ) * ‖Lp.posPart (P (projIcc b c hbc.le t))‖ ^ 2
  let d (t : ℝ) := G t (IntervalPartition.zeroExtend w t)
  have hd : Integrable d volume := Internal.evolution_dual_pairing_integrable p (Internal.evolution_timeZeroExtend_memLp hw) hG
  have hEcont : Continuous E := continuous_const.mul
    ((Lp.continuous_posPart.comp (P.continuous.comp continuous_projIcc)).norm.pow 2)
  have hEnd (t : Time b c) : E t.val + (∫ r in b..t.val, d r) ≤ E b := by
    have hdcont : Continuous (fun l : ℝ => ∫ r in l..t.val, d r) := by
      have hh := intervalIntegral.continuous_primitive (f := d) (μ := volume)
        (fun _ _ => hd.intervalIntegrable) t.val
      exact hh.neg.congr fun l => (intervalIntegral.integral_symm (a := t.val) (b := l)).symm
    have hc : Continuous (fun l : ℝ => E t.val - E l + (∫ r in l..t.val, d r)) :=
      (continuous_const.sub hEcont).add hdcont
    have hweak' : Ioo b t.val ⊆ {l | E t.val - E l + (∫ r in l..t.val, d r) ≤ 0} := by
      intro l hl
      have hh := correction_positive_energy_interval p hD hDb hbc P v F hv hF hP
        G hG hGrep hweak w hw hwP hl.1 t.property.2 hl.2.le
      change E t.val - E l + (∫ r in Icc l t.val, d r) ≤ 0 at hh
      change E t.val - E l + (∫ r in l..t.val, d r) ≤ 0
      rw [intervalIntegral.integral_of_le hl.2.le, ← integral_Icc_eq_integral_Ioc]
      exact hh
    have hb' : b ∈ closure (Ioo b t.val) := by
      rw [closure_Ioo t.property.1.ne]
      exact ⟨le_rfl, t.property.1.le⟩
    have h0 := (closure_minimal hweak' (isClosed_le hc continuous_const)) hb'
    change E t.val - E b + (∫ r in b..t.val, d r) ≤ 0 at h0
    linarith only [h0]
  have hEvalue (t : ClosedTime b c) :
      E t.val = (∫ x in D, positivePart (W.path t x - U₁ t x) ^ (2 : ℕ)) / 2 := by
    have hp : projIcc b c hbc.le t.val = t := projIcc_of_mem hbc.le t.property
    change (1 / 2 : ℝ) * ‖Lp.posPart (P (projIcc b c hbc.le t.val))‖ ^ 2 = _
    rw [hp, ← show Analysis.Internal.Analysis.positivePartEnergy (P t) 0 =
      (1 / 2 : ℝ) * ‖Lp.posPart (P t)‖ ^ 2 from by
        simp only [Analysis.Internal.Analysis.positivePartEnergy, sub_zero],
      Analysis.Internal.Analysis.positivePartEnergy_eq_integral_max, integral_const_mul]
    rw [div_eq_mul_inv, one_mul, mul_comm ((2 : ℝ)⁻¹)]
    apply congrArg (· * (2 : ℝ)⁻¹)
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_zero ℝ 2 (spatialMeasure D), Lp.coeFn_sub (W.path t) (U₁ t)]
      with x hx hsub'
    change (max ((P t) x - (0 : ValueLp D) x) 0) ^ (2 : ℕ) = _
    have hzero : (0 : ValueLp D) x = 0 := hx
    have hvalue : (P t) x = W.path t x - U₁ t x := hsub'
    simp only [hvalue, hzero, sub_zero, positivePart]
  have hEb : E b = 0 := by
    rw [show E b = E (initialTime hbc).val from rfl, hEvalue]
    have hh : (∫ x in D, positivePart (W.path (initialTime hbc) x - U₁ (initialTime hbc) x) ^ (2 : ℕ)) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hbottom] with x hx
      simp only [positivePart, max_eq_right (sub_nonpos.mpr hx), zero_pow (by decide : (2 : ℕ) ≠ 0), Pi.zero_apply]
    rw [hh, zero_div]
  refine ae_of_all _ fun t => ?_
  have hI : Ioo b t.val ⊆ Ioo b c := Ioo_subset_Ioo le_rfl t.property.2.le
  have hRt : Integrable R (volume.restrict (spaceTimeCylinder D b t.val)) :=
    hRi.mono_measure (Measure.restrict_mono_set _ (prod_mono Subset.rfl hI))
  have hdt : (∫ r in b..t.val, d r) = ∫ z in spaceTimeCylinder D b t.val, R z := by
    rw [intervalIntegral.integral_of_le t.property.1.le, ← restrict_Ioo_eq_restrict_Ioc]
    rw [← slab_cylinder_measure_eq] at hRt ⊢
    change (∫ x in Ioo b t.val, d x) = ∫ z, R z ∂(spatialMeasure D).prod (volume.restrict (Ioo b t.val))
    rw [integral_prod_symm _ (show Integrable R ((spatialMeasure D).prod (volume.restrict (Ioo b t.val))) from hRt)]
    apply integral_congr_ae
    apply ae_restrict_of_ae_restrict_of_subset hI
    apply ae_timeMeasure_iff.mp
    filter_upwards [hmatch] with r hr'
    simpa only [d, Internal.evolution_timeZeroExtend_coe] using hr'
  have hend := hEnd t
  rw [show E t.val = E (Time.toClosed t).val from rfl, hEvalue, hdt, hEb] at hend
  have hset : {z | 0 < v z} = {z | Q₁.indicator W₁.value z < W.value z} := by
    ext z
    change 0 < W.value z - u z ↔ u z < W.value z
    exact sub_pos
  have hSm : NullMeasurableSet {z | 0 < v z} (volume.restrict (spaceTimeCylinder D b t.val)) :=
    aestronglyMeasurable_const.nullMeasurableSet_lt
      (hv.mono_measure (Measure.restrict_mono_set _ (prod_mono Subset.rfl hI))).aestronglyMeasurable
  rw [show (∫ z in spaceTimeCylinder D b t.val, R z) =
      ∫ z in (spaceTimeCylinder D b t.val) ∩ {z | 0 < v z}, inner ℝ (F z) (Y z) from by
    exact (integral_indicator₀ hSm).trans (by rw [Measure.restrict_restrict₀ hSm, inter_comm]), hset] at hend
  exact hend

/-- Order propagates across a nested slab and to both closed-time traces. -/
theorem nested_slab_correction_order {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    (ν Λ : ℝ) (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (D : Set (Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D) (b c : ℝ) (hbc : b < c)
    (D₁ : Set (Space n)) (hD₁ : IsOpen D₁) (hsub : D₁ ⊆ D)
    (a : (Space n × ℝ → HilbertVec n)) (ha : MemLp a p.q (volume.restrict (spaceTimeCylinder D b c)))
    (q : (Space n × ℝ → ℝ)) (hq : MemLp q ∞ (volume.restrict (spaceTimeCylinder D b c)))
    (W : CorrectionSlab p hD b c) (hW : W.Solves A a q) (W₁ : CorrectionSlab p hD₁ b c)
    (U₁ : HPath D b c)
    (hU₁ : ∀ t, (U₁ t : Space n → ℝ) =ᵐ[spatialMeasure D] D₁.indicator (W₁.path t : Space n → ℝ))
    (hW₁ : PParabolic.Coefficient.IsWeakSupersolutionWith p (shiftedField A a)
      (spaceTimeCylinder D b c) ((spaceTimeCylinder D₁ b c).indicator W₁.value)
      ((spaceTimeCylinder D₁ b c).indicator W₁.gradient) q)
    (hbottom : ∀ᵐ x ∂spatialMeasure D, W.path (initialTime hbc) x ≤ U₁ (initialTime hbc) x) :
    W.value ≤ᵐ[volume.restrict (spaceTimeCylinder D b c)] (spaceTimeCylinder D₁ b c).indicator W₁.value ∧
      ∀ t : ClosedTime b c, ∀ᵐ x ∂spatialMeasure D, W.path t x ≤ U₁ t x := by
  let Q₁ := spaceTimeCylinder D₁ b c
  let u := Q₁.indicator W₁.value
  let J := Q₁.indicator W₁.gradient
  let F (z : Space n × ℝ) :=
    inner ℝ (shiftedField A a z (W.gradient z) - shiftedField A a z (J z))
      (W.gradient z - J z)
  have hF : ∀ᵐ z, 0 ≤ F z := by
    filter_upwards [Internal.shiftedField_strict_mono p (ν := ν) (Λ := Λ) A le_rfl a] with z hz
    by_cases h : W.gradient z = J z
    · simp [F, h]
    · exact (hz _ _ h).le
  let P : HPath D b c := W.path - U₁
  let Ppos : HPath D b c :=
    ⟨fun t => Lp.posPart (P t), Lp.continuous_posPart.comp P.continuous⟩
  have hE (t : ClosedTime b c) :
      (1 / 2 : ℝ) * ‖Ppos t‖ ^ 2 =
        (∫ x in D, positivePart (W.path t x - U₁ t x) ^ (2 : ℕ)) / 2 := by
    change (1 / 2 : ℝ) * ‖Lp.posPart (P t)‖ ^ 2 = _
    rw [← show Analysis.Internal.Analysis.positivePartEnergy (P t) 0 =
        (1 / 2 : ℝ) * ‖Lp.posPart (P t)‖ ^ 2 from by
          simp only [Analysis.Internal.Analysis.positivePartEnergy, sub_zero],
      Analysis.Internal.Analysis.positivePartEnergy_eq_integral_max, integral_const_mul]
    rw [div_eq_mul_inv, one_mul, mul_comm ((2 : ℝ)⁻¹)]
    apply congrArg (· * (2 : ℝ)⁻¹)
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_zero ℝ 2 (spatialMeasure D), Lp.coeFn_sub (W.path t) (U₁ t)]
      with x hx hd
    change max ((P t) x - (0 : ValueLp D) x) 0 ^ (2 : ℕ) = _
    rw [show (0 : ValueLp D) x = 0 from hx, sub_zero,
      show (P t) x = W.path t x - U₁ t x from hd, positivePart]
  have hbound : ∀ᵐ t ∂timeMeasure b c, ‖Ppos (Time.toClosed t)‖ ≤ 0 := by
    filter_upwards [nested_slab_endpoint_positive_part_test hn p ν Λ A D hD hDb b c hbc
      D₁ hD₁ hsub a ha q hq W hW W₁ U₁ hU₁ hW₁ hbottom] with t ht
    have hflux : 0 ≤ ∫ z in (spaceTimeCylinder D b t.val) ∩ {z | u z < W.value z}, F z :=
      integral_nonneg_of_ae (ae_restrict_of_ae hF)
    have henergy : (1 / 2 : ℝ) * ‖Ppos (Time.toClosed t)‖ ^ 2 ≤ 0 := by
      rw [hE]
      exact (le_add_of_nonneg_right hflux).trans ht
    by_contra! hpos
    exact (not_lt_of_ge henergy) (mul_pos (by norm_num) (pow_pos hpos 2))
  have hclosed := FunctionSpaces.Internal.Evolution.norm_closedPath_le_of_ae hbc Ppos 0 hbound
  have horder (t : ClosedTime b c) : ∀ᵐ x ∂spatialMeasure D, W.path t x ≤ U₁ t x := by
    have hz : Lp.posPart (P t) = 0 := norm_eq_zero.mp (le_antisymm (hclosed t) (norm_nonneg _))
    filter_upwards [Lp.ext_iff.mp hz, Lp.coeFn_zero ℝ 2 (spatialMeasure D),
      Lp.coeFn_posPart (P t), Lp.coeFn_sub (W.path t) (U₁ t)] with x hx h0 hpos hdiff
    have hz' : (0 : ValueLp D) x = 0 := h0
    have hmax : max (W.path t x - U₁ t x) 0 = 0 := by
      simpa only [show (P t) x = W.path t x - U₁ t x from hdiff]
        using hpos.symm.trans (hx.trans hz')
    exact sub_nonpos.mp ((le_max_left _ _).trans_eq hmax)
  refine ⟨?_, horder⟩
  rw [← slab_cylinder_measure_eq]
  have hum : MemLp u p.q (cylinderMeasure D b c) := by
    change MemLp (Q₁.indicator W₁.value) p.q (cylinderMeasure D b c)
    have hm : MeasurableSet Q₁ := hD₁.measurableSet.prod measurableSet_Ioo
    have hQ : Q₁ ⊆ spaceTimeCylinder D b c := prod_mono hsub Subset.rfl
    rw [slab_cylinder_measure_eq, memLp_indicator_iff_restrict hm.nullMeasurableSet,
      Measure.restrict_restrict_of_subset hQ, ← slab_cylinder_measure_eq D₁ b c]
    exact W₁.energy.value_memLp
  apply Internal.raw_order_of_spatial_sections W.energy.value_memLp.aestronglyMeasurable
    hum.aestronglyMeasurable
  apply ae_timeMeasure_iff.mp
  filter_upwards [W.value_eq, W₁.value_eq] with t hval hval₁
  filter_upwards [hval, FunctionSpaces.DirichletSpace.zeroExtension_indicator_ae
    (hoU := hD₁) (D := D) hval₁, hU₁ (Time.toClosed t), horder (Time.toClosed t)]
    with x hx hx₁ hUx hle
  have hu : u (x,t.val) = D₁.indicator (fun y => W₁.value (y,t.val)) x := by
    by_cases hxD : x ∈ D₁
    · have hmem : (x,t.val) ∈ Q₁ := ⟨hxD, t.property⟩
      simp only [u, indicator_of_mem hmem, indicator_of_mem hxD]
    · have hnotMem : (x,t.val) ∉ Q₁ := fun hz => hxD hz.1
      simp only [u, indicator_of_notMem hnotMem, indicator_of_notMem hxD]
  have hu₁ := hu.trans (hx₁.trans hUx.symm)
  exact hx.trans_le (hle.trans_eq hu₁.symm)

private theorem restriction_preserves_correction_value {n : ℕ} {p : Exponent}
    {D E : Set (Space n)} {hD : IsOpen D} {hE : IsOpen E} {l r b c : ℝ}
    (W : CorrectionSlab p hD b c) (V : CorrectionSlab p hE l r)
    (hl : b ≤ l) (hr : r ≤ c) (hsec : E = D)
    (hpath : ∀ (t : ClosedTime l r) (s : ClosedTime b c), t.val = s.val →
      (V.path t : Space n → ℝ) =ᵐ[spatialMeasure E] (W.path s : Space n → ℝ)) :
    V.value =ᵐ[volume.restrict (spaceTimeCylinder E l r)] W.value := by
  subst E
  rw [← slab_cylinder_measure_eq]
  have hmeasV := V.energy.value_memLp.aestronglyMeasurable
  have hmeasW :=
    (HasEnergyOn.Internal.restrict W.energy Subset.rfl (Ioo_subset_Ioo hl hr)).value_memLp.aestronglyMeasurable
  have heq : ∀ᵐ t ∂volume.restrict (Ioo l r), ∀ᵐ x ∂spatialMeasure D,
      V.value (x, t) = W.value (x, t) := by
    apply ae_timeMeasure_iff.mp
    filter_upwards [V.value_eq, (quasiMeasurePreserving_timeWindowInclusion hl hr).ae W.value_eq]
      with t hV hW
    have hp := hpath (Time.toClosed t) (Time.toClosed (timeWindowInclusion hl hr t)) rfl
    exact hV.trans (hp.trans hW.symm)
  apply EventuallyLE.antisymm
  · exact Internal.raw_order_of_spatial_sections hmeasV hmeasW (heq.mono fun _ h => h.mono fun _ h' => h'.le)
  · exact Internal.raw_order_of_spatial_sections hmeasW hmeasV (heq.mono fun _ h => h.mono fun _ h' => h'.ge)

private theorem aligned_refinement_value_eq {n : ℕ} {p : Exponent} {b c : ℝ}
    (D : Set (Space n)) (hD : IsOpen D) (O P : CorrectionPartition b c n)
    (W : CorrectionSlabs p O) (V : CorrectionSlabs p P)
    (href : ∀ k : Fin P.slabCount, ∃ j : Fin O.slabCount,
      O.time j.castSucc ≤ P.time k.castSucc ∧ P.time k.succ ≤ O.time j.succ ∧
      P.sectionAt k = O.sectionAt j ∧
      ∀ (t : ClosedTime (P.time k.castSucc) (P.time k.succ))
        (t' : ClosedTime (O.time j.castSucc) (O.time j.succ)), t.val = t'.val →
        ((V k).path t : Space n → ℝ) =ᵐ[spatialMeasure (P.sectionAt k)]
          ((W j).path t' : Space n → ℝ)) :
    V.value =ᵐ[volume.restrict (spaceTimeCylinder D b c)] W.value := by
  choose j hl hr hsec hpath using href
  have hraw (k : Fin P.slabCount) : ∀ᵐ z ∂(volume : Measure (Space n × ℝ)),
      z ∈ spaceTimeCylinder (P.sectionAt k) (P.time k.castSucc) (P.time k.succ) →
        (V k).value z = (W (j k)).value z :=
    (ae_restrict_iff' ((P.isOpen_sectionAt k).measurableSet.prod measurableSet_Ioo)).mp
      (restriction_preserves_correction_value (W (j k)) (V k) (hl k) (hr k) (hsec k) (hpath k))
  -- The open refined slabs cover the time window off the finitely many endpoints.
  have ht : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ range P.time := by
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq] using ((finite_range P.time).measure_zero (volume : Measure ℝ))
  have hz : ∀ᵐ z ∂(volume : Measure (Space n × ℝ)), z.2 ∉ range P.time := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_snd.ae ht
  filter_upwards [ae_mono Measure.restrict_le_self hz, ae_restrict_mem (hD.measurableSet.prod measurableSet_Ioo),
    ae_mono Measure.restrict_le_self (Filter.eventually_all.mpr hraw)] with z hz hzD h
  obtain ⟨k, hk⟩ := partition_exists_slab_of_not_endpoint P hzD.2 hz
  have hj : z.2 ∈ Ioo (O.time (j k).castSucc) (O.time (j k).succ) :=
    Ioo_subset_Ioo (hl k) (hr k) hk
  rw [(correction_slab_value_gradient_eq V k hk z.1).1,
    (correction_slab_value_gradient_eq W (j k) hj z.1).1]
  by_cases hx : z.1 ∈ P.sectionAt k
  · have hx' : z.1 ∈ O.sectionAt (j k) := hsec k ▸ hx
    rw [indicator_of_mem hx, indicator_of_mem hx']
    exact h k ⟨hx, hk⟩
  · have hx' : z.1 ∉ O.sectionAt (j k) := hsec k ▸ hx
    rw [indicator_of_notMem hx, indicator_of_notMem hx']

private theorem compare_nested_correction_slabs {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    (ν Λ : ℝ) (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    {D₁ D₂ : Set (Space n)} (hD₁ : IsOpen D₁) (hD₂ : IsOpen D₂)
    (hDb₂ : Bornology.IsBounded D₂) (hsub : D₁ ⊆ D₂) {l r : ℝ} (hlr : l < r)
    (a : Space n × ℝ → HilbertVec n)
    (ha : MemLp a p.q (volume.restrict (spaceTimeCylinder D₂ l r)))
    (q : Space n × ℝ → ℝ) (hq : MemLp q ∞ (volume.restrict (spaceTimeCylinder D₂ l r)))
    (hqneg : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D₂ l r), q z ≤ 0)
    (V₁ : CorrectionSlab p hD₁ l r) (hV₁ : V₁.Solves A a q)
    (hVneg : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D₁ l r), V₁.value z ≤ 0)
    (V₂ : CorrectionSlab p hD₂ l r) (hV₂ : V₂.Solves A a q)
    (hini : (V₂.path (initialTime hlr) : Space n → ℝ) ≤ᵐ[spatialMeasure D₂]
      D₁.indicator (V₁.path (initialTime hlr) : Space n → ℝ)) :
    V₂.value ≤ᵐ[volume.restrict (spaceTimeCylinder D₂ l r)]
      (spaceTimeCylinder D₁ l r).indicator V₁.value ∧
    (V₂.path (terminalTime hlr) : Space n → ℝ) ≤ᵐ[spatialMeasure D₂]
      D₁.indicator (V₁.path (terminalTime hlr) : Space n → ℝ) := by
  have hDb₁ := hDb₂.subset hsub
  obtain ⟨U, _, hU, _, _, _, hE⟩ :=
    correction_spatial_energy_zero_extension p D₁ hD₁ hDb₁ l r hlr D₂ hD₂ hDb₂ hsub V₁ hDb₂
  let Q₁ := spaceTimeCylinder D₁ l r
  let Q₂ := spaceTimeCylinder D₂ l r
  let w := Q₁.indicator V₁.value
  let J := Q₁.indicator V₁.gradient
  obtain ⟨hraw, hgrad⟩ := (HasEnergyOn.Internal.toLocalEnergy hE).open_carriers
  have hv := hE.value_memLp
  have hg := hE.gradient_memLp
  rw [slab_cylinder_measure_eq] at hv hg
  have hF := Internal.memLp_shiftedField p (ν := ν) (Λ := Λ) A Measure.restrict_le_self a ha hg
  let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  have hweak : PParabolic.Coefficient.IsWeakSupersolutionWith p (shiftedField A a) Q₂ w J q := by
    refine ⟨⟨hD₂.prod isOpen_Ioo, hraw, hgrad, fun ψ => ?_, hq⟩, fun φ hφ => ?_⟩
    · exact (hv.neg.integrable_mul
        (Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative ψ.property.1 ψ.property.2.1 p.dual.q _)).add
        (Analysis.Internal.integrable_dual_inner p hF
          (Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient ψ.property.1 ψ.property.2.1 p.q _))
    · obtain ⟨haq, htest⟩ := zero_extended_slab_test_inequalities hn p ν Λ A D₁ hD₁ hDb₁ l r hlr
        D₂ hD₂ hDb₂ hsub a ha q hq hqneg V₁ hV₁ hVneg φ hφ
      exact haq.trans htest
  have hini' := hini.trans_eq (hU (initialTime hlr)).symm
  obtain ⟨horder, hclosed⟩ := nested_slab_correction_order hn p ν Λ A D₂ hD₂ hDb₂ l r hlr
    D₁ hD₁ hsub a ha q hq V₂ hV₂ V₁ U hU hweak hini'
  refine ⟨horder, ?_⟩
  filter_upwards [hclosed (terminalTime hlr), hU (terminalTime hlr)] with x hx he
  exact hx.trans_eq he

private theorem correction_slab_terminal_nonpositive {n : ℕ} {p : Exponent}
    {D : Set (Space n)} (hD : IsOpen D) {l r : ℝ} (hlr : l < r)
    (V : CorrectionSlab p hD l r)
    (hneg : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D l r), V.value z ≤ 0) :
    ∀ᵐ x ∂spatialMeasure D, V.path (terminalTime hlr) x ≤ 0 := by
  let Z : HPath D l r := ⟨fun _ => 0, continuous_const⟩
  have hZ : ∀ᵐ t ∂timeMeasure l r, (fun _ : Space n => (0 : ℝ)) =ᵐ[spatialMeasure D] Z.interior t :=
    ae_of_all _ fun _ => (Lp.coeFn_zero ℝ 2 (spatialMeasure D)).symm
  have hv := V.energy.value_memLp
  rw [slab_cylinder_measure_eq] at hv
  have he := ae_time_order_on_closed_slab D hD l r hlr V.path Z V.value 0
    hv.aestronglyMeasurable aestronglyMeasurable_zero V.value_eq hZ hneg (terminalTime hlr)
  filter_upwards [he, Lp.coeFn_zero ℝ 2 (spatialMeasure D)] with x hx hzero
  exact hx.trans_eq hzero

private theorem nested_correction_restart_order {n : ℕ}
    {E₁ E₂ D₁ D₂ : Set (Space n)} (hE₁ : IsOpen E₁) (hE₂ : IsOpen E₂) (hD₁ : IsOpen D₁) (hD₂ : IsOpen D₂)
    (hE : E₁ ⊆ E₂) (hD : D₁ ⊆ D₂) (w₁ : ValueLp E₁) (w₂ : ValueLp E₂)
    (v₁ : ValueLp D₁) (v₂ : ValueLp D₂)
    (hord : (w₂ : Space n → ℝ) ≤ᵐ[spatialMeasure E₂] E₁.indicator (w₁ : Space n → ℝ))
    (hnonpos : ∀ᵐ x ∂spatialMeasure E₁, w₁ x ≤ 0)
    (hv₁ : (v₁ : Space n → ℝ) =ᵐ[spatialMeasure D₁] E₁.indicator (w₁ : Space n → ℝ))
    (hv₂ : (v₂ : Space n → ℝ) =ᵐ[spatialMeasure D₂] E₂.indicator (w₂ : Space n → ℝ)) :
    (v₂ : Space n → ℝ) ≤ᵐ[spatialMeasure D₂] D₁.indicator (v₁ : Space n → ℝ) := by
  let u₁ : ValueLp D₂ := slab_zeroExtensionLp hE₁ w₁
  let u₂ : ValueLp D₂ := slab_zeroExtensionLp hE₂ w₂
  have he₁ : (u₁ : Space n → ℝ) =ᵐ[spatialMeasure D₂] E₁.indicator (w₁ : Space n → ℝ) :=
    slab_zeroExtensionLp_ae hE₁ w₁
  have he₂ : (u₂ : Space n → ℝ) =ᵐ[spatialMeasure D₂] E₂.indicator (w₂ : Space n → ℝ) :=
    slab_zeroExtensionLp_ae hE₂ w₂
  have hord' := (ae_restrict_iff' (μ := (volume : Measure (Space n))) hE₂.measurableSet).mp hord
  have hnonpos' := (ae_restrict_iff' (μ := (volume : Measure (Space n))) hE₁.measurableSet).mp hnonpos
  have hout : ∀ᵐ x ∂spatialMeasure D₂, u₂ x ≤ u₁ x ∧ u₁ x ≤ 0 := by
    filter_upwards [he₁, he₂, ae_mono Measure.restrict_le_self hord',
      ae_mono Measure.restrict_le_self hnonpos'] with x h₁ h₂ hle hneg
    change u₁ x = _ at h₁
    change u₂ x = _ at h₂
    rw [h₁, h₂]
    constructor
    · by_cases hx : x ∈ E₂
      · rw [indicator_of_mem hx]
        exact hle hx
      · rw [indicator_of_notMem hx, indicator_of_notMem (fun hx₁ => hx (hE hx₁))]
    · by_cases hx : x ∈ E₁
      · rw [indicator_of_mem hx]
        exact hneg hx
      · rw [indicator_of_notMem hx]
  have he₁' : (u₁ : Space n → ℝ) =ᵐ[spatialMeasure D₁] E₁.indicator (w₁ : Space n → ℝ) :=
    ae_mono (Measure.restrict_mono_set _ hD) he₁
  have hv₁' : D₁.indicator (v₁ : Space n → ℝ) =ᵐ[spatialMeasure D₂]
      D₁.indicator (u₁ : Space n → ℝ) :=
    zeroExtension_indicator_ae (hoU := hD₁) (hv₁.trans he₁'.symm)
  have hv₂' : (v₂ : Space n → ℝ) =ᵐ[spatialMeasure D₂] D₂.indicator (u₂ : Space n → ℝ) := by
    filter_upwards [hv₂.trans he₂.symm, ae_restrict_mem (μ := volume) hD₂.measurableSet] with x he hx
    rw [indicator_of_mem hx]
    exact he
  exact hv₂'.trans_le ((nested_switch_restriction_order D₂ D₁ D₂ hD u₁ u₂ hout).trans_eq hv₁'.symm)

private theorem aligned_correction_value_order {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    (ν Λ : ℝ) (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (D : Set (Space n)) (b c : ℝ) (hDb : Bornology.IsBounded D)
    (P₁ P₂ : CorrectionPartition b c n)
    (hP₂ : P₂.carrier ⊆ spaceTimeCylinder D b c) (hclock : range P₂.time = range P₁.time)
    (hsections : ∀ (i : Fin P₁.slabCount) (j : Fin P₂.slabCount),
      P₁.time i.castSucc = P₂.time j.castSucc → P₁.sectionAt i ⊆ P₂.sectionAt j)
    (a : Space n × ℝ → HilbertVec n)
    (ha : MemLp a p.q (volume.restrict (spaceTimeCylinder D b c)))
    (q : Space n × ℝ → ℝ) (hq : MemLp q ∞ (volume.restrict (spaceTimeCylinder D b c)))
    (hqneg : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D b c), q z ≤ 0)
    (V₁ : CorrectionSlabs p P₁) (hV₁ : IsInteriorCorrection p A P₁ a q V₁)
    (V₂ : CorrectionSlabs p P₂) (hV₂ : IsInteriorCorrection p A P₂ a q V₂)
    (hnonpos : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D b c), V₁.value z ≤ 0) :
    V₂.value ≤ᵐ[volume.restrict (spaceTimeCylinder D b c)] V₁.value := by
  classical
  have himage : Finset.univ.image P₂.time = Finset.univ.image P₁.time := by
    apply Finset.coe_injective
    simpa only [Finset.coe_image, Finset.coe_univ, image_univ] using hclock
  have hm : P₂.slabCount = P₁.slabCount := by
    have hc := congrArg Finset.card himage
    rw [Finset.card_image_of_injective _ P₂.timeStrict.injective,
      Finset.card_image_of_injective _ P₁.timeStrict.injective, Finset.card_univ,
      Finset.card_univ, Fintype.card_fin, Fintype.card_fin] at hc
    exact Nat.succ.inj hc
  -- Equal endpoint ranges identify the two increasing time maps.
  rcases P₁ with ⟨N₁, lo₁, hi₁, bot₁, top₁, hs₁, ht₁, m₁, τ₁, hτ₁, hb₁, hc₁, hbot₁, htop₁⟩
  rcases P₂ with ⟨N₂, lo₂, hi₂, bot₂, top₂, hs₂, ht₂, m₂, τ₂, hτ₂, hb₂, hc₂, hbot₂, htop₂⟩
  change m₂ = m₁ at hm
  subst m₂
  have hτ : τ₂ = τ₁ := (hτ₂.range_inj hτ₁).mp hclock
  subst τ₂
  let P₁ : CorrectionPartition b c n :=
    ⟨N₁, lo₁, hi₁, bot₁, top₁, hs₁, ht₁, m₁, τ₁, hτ₁, hb₁, hc₁, hbot₁, htop₁⟩
  let P₂ : CorrectionPartition b c n :=
    ⟨N₂, lo₂, hi₂, bot₂, top₂, hs₂, ht₂, m₁, τ₁, hτ₂, hb₂, hc₂, hbot₂, htop₂⟩
  let Q₁ (i : Fin m₁) := spaceTimeCylinder (P₁.sectionAt i) (τ₁ i.castSucc) (τ₁ i.succ)
  let Q₂ (i : Fin m₁) := spaceTimeCylinder (P₂.sectionAt i) (τ₁ i.castSucc) (τ₁ i.succ)
  have hsect (i : Fin m₁) : P₁.sectionAt i ⊆ P₂.sectionAt i := hsections i i rfl
  have hlr (i : Fin m₁) : τ₁ i.castSucc < τ₁ i.succ := hτ₁ Fin.castSucc_lt_succ
  have hQ₂ (i : Fin m₁) : Q₂ i ⊆ spaceTimeCylinder D b c :=
    (correction_slab_subset_carrier P₂ i).trans hP₂
  have hμ (i : Fin m₁) : volume.restrict (Q₂ i) ≤ volume.restrict (spaceTimeCylinder D b c) :=
    Measure.restrict_mono_set _ (hQ₂ i)
  have hbound₂ (i : Fin m₁) : Bornology.IsBounded (P₂.sectionAt i) := by
    obtain ⟨t, ht⟩ := exists_between (hlr i)
    exact hDb.subset fun x hx => (hQ₂ i (show (x,t) ∈ Q₂ i from ⟨hx, ht⟩)).1
  have hneg (i : Fin m₁) : ∀ᵐ z ∂volume.restrict (Q₁ i), (V₁ i).value z ≤ 0 := by
    have hQsub : Q₁ i ⊆ Q₂ i := prod_mono (hsect i) Subset.rfl
    have hsub := hQsub.trans (hQ₂ i)
    filter_upwards [ae_mono (Measure.restrict_mono_set _ hsub) hnonpos,
      ae_restrict_mem ((P₁.isOpen_sectionAt i).measurableSet.prod measurableSet_Ioo)] with z hz hs
    have he := (correction_slab_value_gradient_eq V₁ i hs.2 z.1).1
    rw [indicator_of_mem hs.1] at he
    exact he ▸ hz
  have hstep (i : Fin m₁) :=
    compare_nested_correction_slabs hn p ν Λ A (P₁.isOpen_sectionAt i) (P₂.isOpen_sectionAt i)
      (hbound₂ i) (hsect i) (hlr i) a (ha.mono_measure (hμ i)) q (hq.mono_measure (hμ i))
      (ae_mono (hμ i) hqneg) (V₁ i) (hV₁.1 i) (hneg i) (V₂ i) (hV₂.1 i)
  have horder (i : Fin m₁) :
      (V₂ i).value ≤ᵐ[volume.restrict (Q₂ i)] (Q₁ i).indicator (V₁ i).value ∧
      ((V₂ i).path (terminalTime (hlr i)) : Space n → ℝ) ≤ᵐ[spatialMeasure (P₂.sectionAt i)]
        (P₁.sectionAt i).indicator ((V₁ i).path (terminalTime (hlr i)) : Space n → ℝ) := by
    generalize hk : i.val = k
    induction k generalizing i with
    | zero =>
      apply hstep i
      rw [hV₁.2.1 i hk, hV₂.2.1 i hk]
      have hzero := zeroExtension_indicator_ae (hoU := P₁.isOpen_sectionAt i)
        (D := P₂.sectionAt i) (Lp.coeFn_zero ℝ 2 (spatialMeasure (P₁.sectionAt i)))
      filter_upwards [hzero, Lp.coeFn_zero ℝ 2 (spatialMeasure (P₂.sectionAt i))] with x hx hx'
      change (0 : ValueLp (P₂.sectionAt i)) x ≤
        (P₁.sectionAt i).indicator ((0 : ValueLp (P₁.sectionAt i)) : Space n → ℝ) x
      rw [hx', hx, indicator_zero', Pi.zero_apply]
    | succ k ih =>
      let j : Fin m₁ := ⟨k, by have := i.isLt; omega⟩
      apply hstep i
      have hterminal := correction_slab_terminal_nonpositive (P₁.isOpen_sectionAt j) (hlr j) (V₁ j) (hneg j)
      exact nested_correction_restart_order (P₁.isOpen_sectionAt j) (P₂.isOpen_sectionAt j)
        (P₁.isOpen_sectionAt i) (P₂.isOpen_sectionAt i) (hsect j) (hsect i) _ _ _ _
        (ih j rfl).2 hterminal
        (hV₁.2.2 j i hk.symm) (hV₂.2.2 j i hk.symm)
  have hall (i : Fin m₁) : ∀ᵐ z ∂(volume : Measure (Space n × ℝ)),
      (Q₂ i).indicator (V₂ i).value z ≤ (Q₁ i).indicator (V₁ i).value z := by
    have hqsub : Q₁ i ⊆ Q₂ i := prod_mono (hsect i) Subset.rfl
    filter_upwards [(ae_restrict_iff' ((P₂.isOpen_sectionAt i).measurableSet.prod measurableSet_Ioo)).mp
      (horder i).1] with z hz
    by_cases h : z ∈ Q₂ i
    · exact (indicator_of_mem h _).trans_le (hz h)
    · rw [indicator_of_notMem h, indicator_of_notMem (fun hz₁ => h (hqsub hz₁))]
  filter_upwards [ae_mono Measure.restrict_le_self (Filter.eventually_all.mpr hall)] with z hz
  exact Finset.sum_le_sum fun i _ => hz i

/-- The order on nested correction domains propagates through the common time refinement. -/
theorem nested_successive_correction_order {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    (ν Λ : ℝ) (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (D₀ : Set (Space n)) (b T : ℝ)
    (hD₀ : ∃ r : ℝ, 0 < r ∧ D₀ = euclideanBall r) (hT : 0 < T)
    (O₁ : CorrectionPartition b (b + T) n)
    (hO₁ : closure O₁.carrier ⊆ (spaceTimeCylinder D₀ b (b + T)))
    (O₂ : CorrectionPartition b (b + T) n)
    (hO₂ : closure O₂.carrier ⊆ (spaceTimeCylinder D₀ b (b + T)))
    (hsub : O₁.carrier ⊆ O₂.carrier)
    (a : (Space n × ℝ → HilbertVec n))
    (ha : MemLp a p.q (volume.restrict (spaceTimeCylinder D₀ b (b + T))))
    (q : (Space n × ℝ → ℝ)) (hq : MemLp q ∞ (volume.restrict (spaceTimeCylinder D₀ b (b + T))))
    (hqneg : ∀ᵐ z ∂(volume.restrict (spaceTimeCylinder D₀ b (b + T))), q z ≤ 0)
    (W₁ : CorrectionSlabs p O₁) (hW₁ : IsInteriorCorrection p A O₁ a q W₁)
    (W₂ : CorrectionSlabs p O₂) (hW₂ : IsInteriorCorrection p A O₂ a q W₂) :
    ∀ᵐ z ∂(volume.restrict (spaceTimeCylinder D₀ b (b + T))), W₂.value z ≤ W₁.value z ∧ W₁.value z ≤ 0 := by
  obtain ⟨P₁, P₂, V₁, V₂, _, hcarrier₂, _, hclock, hsections, hpath₁, hpath₂, hV₁, hV₂⟩ :=
    exists_aligned_correction_partitions p A a q O₁ W₁ hW₁ O₂ W₂ hW₂ hsub
  obtain ⟨hopen, hbound⟩ : IsOpen D₀ ∧ Bornology.IsBounded D₀ := by
    obtain ⟨r, _, rfl⟩ := hD₀
    exact ⟨Analysis.isOpen_euclideanBall r, Analysis.isBounded_euclideanBall r⟩
  have he₁ := aligned_refinement_value_eq D₀ hopen O₁ P₁ W₁ V₁ hpath₁
  have he₂ := aligned_refinement_value_eq D₀ hopen O₂ P₂ W₂ V₂ hpath₂
  have hnonpos : W₁.value ≤ᵐ[volume.restrict (spaceTimeCylinder D₀ b (b + T))] 0 :=
    (successive_corrections_nonpositive hn p ν Λ A D₀ b T hD₀ hT O₁ hO₁
      a ha q hq hqneg W₁ hW₁).2
  have hP₂ : P₂.carrier ⊆ spaceTimeCylinder D₀ b (b + T) := hcarrier₂.symm ▸ subset_closure.trans hO₂
  have horder := aligned_correction_value_order hn p ν Λ A D₀ b (b + T) hbound P₁ P₂ hP₂
    hclock hsections a ha q hq hqneg V₁ hV₁ V₂ hV₂ (he₁.trans_le hnonpos)
  exact ((he₂.symm.trans_le horder).trans_eq he₁).and hnonpos

private theorem exists_correction_power_flux_extension {n : ℕ} (hn : 1 ≤ n)
    (p : Exponent) (ν Λ : ℝ) (D₀ : Set (Space n)) (b T : ℝ)
    (hD₀ : ∃ r : ℝ, 0 < r ∧ D₀ = euclideanBall r) (hT : 0 < T)
    (A : StructureOperator n)
    (hA : IsLocalResolutivityStructure p ν Λ (spaceTimeCylinder D₀ b (b + T)) A) :
    ∃ B : StructureOperator n, IsResolutivityStructure p ν Λ B ∧
      FieldsAgree (spaceTimeCylinder D₀ b (b + T)) A B := by
  obtain ⟨r, hr, rfl⟩ := hD₀
  have hopen : IsOpen (spaceTimeCylinder (euclideanBall r : Set (Space n)) b (b + T)) :=
    (Analysis.isOpen_euclideanBall r).prod isOpen_Ioo
  have hzero : (0 : Space n) ∈ euclideanBall r := by
    simpa [euclideanBall, Analysis.spatialLength_eq_norm] using hr
  obtain ⟨t, ht⟩ := exists_between (lt_add_of_pos_right b hT)
  obtain ⟨B, _, _, hB, hAB⟩ :=
    exists_powerFluxExtension_resolutivity hn p ν Λ _ hopen ⟨(0,t), hzero, ht⟩ A hA
  exact ⟨powerFluxExtension p Λ _ B, hB, hAB⟩

private theorem correction_shifted_fields_agree {n : ℕ} {U : Set (Space n × ℝ)}
    {A B : StructureOperator n} (hAB : FieldsAgree U A B) (a : Space n × ℝ → HilbertVec n) :
    FieldsAgree U (shiftedField A a) (shiftedField B a) :=
  Filter.Eventually.mono hAB fun z hz ξ => by
    simp only [shiftedField, hz]

private theorem interior_correction_congr_field {n : ℕ} {p : Exponent} {A B : StructureOperator n}
    {U : Set (Space n × ℝ)} (hAB : FieldsAgree U A B) {b c : ℝ}
    {O : CorrectionPartition b c n} (hO : O.carrier ⊆ U)
    {a : Space n × ℝ → HilbertVec n} {q : Space n × ℝ → ℝ} {W : CorrectionSlabs p O}
    (hW : IsInteriorCorrection p A O a q W) : IsInteriorCorrection p B O a q W := by
  refine ⟨fun i => ?_, hW.2⟩
  have hslab := correction_shifted_fields_agree
    (FieldsAgree.mono hAB ((correction_slab_subset_carrier O i).trans hO)) a
  change (∀ᵐ z ∂volume.restrict (spaceTimeCylinder (O.sectionAt i)
    (O.time i.castSucc) (O.time i.succ)), ∀ ξ, shiftedField A a z ξ = shiftedField B a z ξ) at hslab
  rw [← slab_cylinder_measure_eq] at hslab
  have hsections := ae_timeMeasure_iff.mpr (ae_spatial_sections hslab)
  have hsol := hW.1 i
  unfold CorrectionSlab.Solves at hsol ⊢
  filter_upwards [hsections, hsol] with t ht hsol
  intro ψ
  have hpair : (fun x => inner ℝ (shiftedField A a (x,t.val) ((W i).gradient (x,t.val)))
      (ψ.val.fst.val.snd x)) =ᵐ[spatialMeasure (O.sectionAt i)]
      (fun x => inner ℝ (shiftedField B a (x,t.val) ((W i).gradient (x,t.val)))
        (ψ.val.fst.val.snd x)) :=
    ht.mono fun x hx => congrArg (fun J => inner ℝ J (ψ.val.fst.val.snd x)) (hx _)
  obtain ⟨hf, hq, hb⟩ := hsol ψ
  exact ⟨hf.congr hpair, hq, (congrArg ((W i).derivative t ψ + ·)
    (integral_congr_ae hpair)).symm.trans hb⟩

set_option linter.unusedVariables false in
/-- Zero extension of the successive correction and comparison on nested correction domains. -/
theorem coefficient_correction_zero_extension {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (D₀ : Set (Space n)) (b T : ℝ) (hD₀ : ∃ r : ℝ, 0 < r ∧ D₀ = euclideanBall r) (hT : 0 < T)
    (A : StructureOperator n)
    (hA : IsLocalResolutivityStructure p ν Λ (spaceTimeCylinder D₀ b (b + T)) A)
    (O : CorrectionPartition b (b + T) n) (hO : closure O.carrier ⊆ (spaceTimeCylinder D₀ b (b + T)))
    (a : (Space n × ℝ → HilbertVec n))
    (ha : MemLp a p.q (volume.restrict (spaceTimeCylinder D₀ b (b + T))))
    (q : (Space n × ℝ → ℝ)) (hq : MemLp q ∞ (volume.restrict (spaceTimeCylinder D₀ b (b + T))))
    (hqneg : ∀ᵐ z ∂(volume.restrict (spaceTimeCylinder D₀ b (b + T))), q z ≤ 0)
    (W : CorrectionSlabs p O) (hW : IsInteriorCorrection p A O a q W) :
    (PParabolic.Coefficient.IsWeakSupersolutionWith p (shiftedField A a)
      (spaceTimeCylinder D₀ b (b + T)) W.value W.gradient q ∧
      PParabolic.Coefficient.IsWeakSolutionWith p (shiftedField A a) O.carrier W.value W.gradient q) ∧
    ∀ (O₁ : CorrectionPartition b (b + T) n)
      (hO₁ : closure O₁.carrier ⊆ (spaceTimeCylinder D₀ b (b + T)))
      (O₂ : CorrectionPartition b (b + T) n)
      (hO₂ : closure O₂.carrier ⊆ (spaceTimeCylinder D₀ b (b + T))),
      O₁.carrier ⊆ O₂.carrier → ∀ (W₁ : CorrectionSlabs p O₁) (hW₁ : IsInteriorCorrection p A O₁ a q W₁)
        (W₂ : CorrectionSlabs p O₂) (hW₂ : IsInteriorCorrection p A O₂ a q W₂),
      W₂.value ≤ᵐ[volume.restrict (spaceTimeCylinder D₀ b (b + T))] W₁.value := by
  obtain ⟨B, hB, hAB⟩ := exists_correction_power_flux_extension hn p ν Λ D₀ b T hD₀ hT A hA
  let : IsResolutivityStructure p ν Λ B := hB
  have hW' := interior_correction_congr_field hAB (subset_closure.trans hO) hW
  have hBA := correction_shifted_fields_agree
    (show FieldsAgree _ B A from Filter.Eventually.mono hAB fun _ hz ξ => (hz ξ).symm) a
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact (successive_correction_distributional_inequality hn p ν Λ B D₀ b T hD₀ hT O hO a ha q hq
      hqneg W hW').congr_field hBA
  · exact (successive_correction_interior_weak_equality hn p ν Λ B D₀ b T hD₀ hT O hO a ha q hq
      hqneg W hW').2.congr_field (FieldsAgree.mono hBA (subset_closure.trans hO))
  · intro O₁ hO₁ O₂ hO₂ hsub W₁ hW₁ W₂ hW₂
    exact (nested_successive_correction_order hn p ν Λ B D₀ b T hD₀ hT O₁ hO₁ O₂ hO₂ hsub a ha q hq
      hqneg W₁ (interior_correction_congr_field hAB (subset_closure.trans hO₁) hW₁)
      W₂ (interior_correction_congr_field hAB (subset_closure.trans hO₂) hW₂)).mono fun _ hz => hz.1

open FunctionSpaces.Internal (sourceMixedAdjoint)
open Existence.Internal.Resolutivity.Dirichlet
  (dd2_graphDerivative_sub orderedLift_hpath_and_timeDerivative
    source_orderedLift_positivePart_graph_export)

public theorem correction_affine_barrier_energy {n : ℕ} (p : Exponent) {D : Set (Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) {b c B M : ℝ} (hB : B ≤ b) (hM : 0 ≤ M) :
    HasEnergyOn p D b c (fun z => -M * (z.2 - B)) 0 := by
  let : IsFiniteMeasure (spatialMeasure D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  have hf : Continuous (fun z : Space n × ℝ => -M * (z.2 - B)) :=
    continuous_const.mul (continuous_snd.sub continuous_const)
  let : IsFiniteMeasure (volume.restrict (Ioo b c)) :=
    isFiniteMeasure_restrict.mpr (Metric.isBounded_Ioo b c).measure_lt_top.ne
  let : IsFiniteMeasure (cylinderMeasure D b c) :=
    inferInstanceAs (IsFiniteMeasure ((spatialMeasure D).prod (volume.restrict (Ioo b c))))
  refine ⟨MemLp.of_bound hf.aestronglyMeasurable (M * (c - B)) ?_, MemLp.zero, ?_⟩
  · rw [slab_cylinder_measure_eq]
    filter_upwards [ae_restrict_mem (hD.measurableSet.prod measurableSet_Ioo)] with z hz
    have ht : 0 ≤ z.2 - B := sub_nonneg.mpr (hB.trans hz.2.1.le)
    change ‖-M * (z.2 - B)‖ ≤ M * (c - B)
    rw [Real.norm_eq_abs, neg_mul, abs_neg, abs_of_nonneg (mul_nonneg hM ht)]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right hz.2.2.le B) hM
  · refine ae_of_all _ fun t => ?_
    change FunctionSpaces.HasWeakGradientOn D (fun _ => -M * (t - B)) (fun _ _ => 0)
    have hg : (fun x i => fderiv ℝ (fun _ : Space n => -M * (t - B)) x
        (FunctionSpaces.Internal.basisVec i)) = (fun _ _ => 0) := by
      funext x i
      rw [fderiv_const_apply, zero_apply]
    rw [← hg]
    exact FunctionSpaces.Internal.BoundaryTrace.hasWeakGradientOn_globalSmooth (D := D) contDiff_const

private theorem correction_affine_barrier_residual {n : ℕ} (p : Exponent)
    {D : Set (Space n)} {hD : IsOpen D} (hDb : Bornology.IsBounded D) {b c : ℝ}
    (A : StructureOperator n) (a : Space n × ℝ → HilbertVec n)
    (q : Space n × ℝ → ℝ) (W : CorrectionSlab p hD b c) (hW : W.Solves A a q)
    (M : ℝ) (hq : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D b c), -M ≤ q z)
    (l : Time b c → StrongDual ℝ (MixedGraph p hD))
    (hlpair : ∀ t (g : MixedGraph p hD), l t g = ∫ x in D, -M * g.val.snd x)
    (ψ : Time b c → MixedGraph p hD)
    (hψ : ∀ᵐ t ∂timeMeasure b c, ∀ᵐ x ∂spatialMeasure D, 0 ≤ (ψ t).val.snd x) :
    ∀ᵐ t ∂timeMeasure b c, (l t (ψ t) - W.derivative t (ψ t)) +
      (∫ x in D, inner ℝ (A (x,t.val) (a (x,t.val)) -
        A (x,t.val) (a (x,t.val) + W.gradient (x,t.val))) ((ψ t).val.fst.val.snd x)) ≤ 0 := by
  let : IsFiniteMeasure (spatialMeasure D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  have hqtime : ∀ᵐ t ∂timeMeasure b c, ∀ᵐ x ∂spatialMeasure D, -M ≤ q (x,t.val) :=
    ae_timeMeasure_iff.mpr (ae_spatial_sections ((slab_cylinder_measure_eq D b c).symm ▸ hq))
  unfold CorrectionSlab.Solves at hW
  filter_upwards [hW, hqtime, hψ] with t ht hqt hψt
  let g := ψ t
  have htest : (∫ x in D, -M * g.val.snd x) ≤ ∫ x in D, q (x,t.val) * g.val.snd x := by
    have hg : Integrable (g.val.snd : Space n → ℝ) (spatialMeasure D) :=
      (Lp.memLp g.val.snd).integrable (by norm_num)
    apply integral_mono_ae (hg.const_mul _) (ht g).2.1
    filter_upwards [hqt, hψt] with x hx hxe
    exact mul_le_mul_of_nonneg_right hx hxe
  have hflux : (∫ x in D, inner ℝ (A (x,t.val) (a (x,t.val)) -
      A (x,t.val) (a (x,t.val) + W.gradient (x,t.val))) (g.val.fst.val.snd x)) =
      -(∫ x in D, inner ℝ (shiftedField A a (x,t.val) (W.gradient (x,t.val)))
        (g.val.fst.val.snd x)) := by
    rw [← integral_neg]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by simp only [← inner_neg_left, shiftedField, neg_sub]
  change (l t g - W.derivative t g) + _ ≤ 0
  rw [hflux, hlpair, ← sub_eq_add_neg, sub_sub, (ht g).2.2]
  exact sub_nonpos.mpr htest

/-- Compare a correction on its actual closed slab with the affine lower barrier. -/
public theorem correction_slab_affine_lower {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    {D : Set (Space n)} {hD : IsOpen D} (hDb : Bornology.IsBounded D)
    {b c : ℝ} (hbc : b < c) (a : Space n × ℝ → HilbertVec n)
    (ha : MemLp a p.q (volume.restrict (spaceTimeCylinder D b c)))
    (q : Space n × ℝ → ℝ) (W : CorrectionSlab p hD b c) (hW : W.Solves A a q)
    (B M : ℝ) (hB : B ≤ b) (hM : 0 ≤ M)
    (hq : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D b c), -M ≤ q z)
    (hini : ∀ᵐ x ∂spatialMeasure D, -M * (b - B) ≤ W.path (initialTime hbc) x) :
    (∀ᵐ z ∂volume.restrict (spaceTimeCylinder D b c), -M * (z.2 - B) ≤ W.value z) ∧
      ∀ t : ClosedTime b c, ∀ᵐ x ∂spatialMeasure D, -M * (t.val - B) ≤ W.path t x := by
  let f (z : Space n × ℝ) := -M * (z.2 - B)
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := by dsimp only [f]; fun_prop
  let F : Existence.Replacement.SmoothLifting D b c :=
    ⟨f, univ, isOpen_univ, subset_univ _, hf.contDiffOn⟩
  obtain ⟨L, Ld, _, hL, hLd, _⟩ := orderedLift_hpath_and_timeDerivative hD hDb F
  let : NormedSpace ℝ (MixedGraph p hD) := FunctionSpaces.mixedGraph_timeNormedSpace p hD
  let hDual : NormedAddCommGroup (StrongDual ℝ (MixedGraph p hD)) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let J (t : ClosedTime b c) : StrongDual ℝ (MixedGraph p hD) := sourceMixedAdjoint p hD (Ld t)
  let l (t : Time b c) : StrongDual ℝ (MixedGraph p hD) := J (Time.toClosed t)
  have hJ : Continuous J := (sourceMixedAdjoint p hD).continuous.comp Ld.continuous
  have hl : MemLp l p.dual.q (timeMeasure b c) :=
    @Internal.memLp_interior_of_continuous_closed _ hDual b c J hJ p.dual.q
  have hLder : HasDD2GraphDerivative p hD L l := by
    constructor
    intro v θ hθ hcθ hsθ
    exact neg_eq_iff_eq_neg.mp
      (Dirichlet.Internal.Resolutivity.Dirichlet.original_lift_graph_weak_time_derivative
        p hD hDb F L Ld hL hLd v θ hθ hcθ hsθ).symm
  let P := L - W.path
  let e := l - W.derivative
  have hPval (t : ClosedTime b c) :
      ∀ᵐ x ∂spatialMeasure D, P t x = -M * (t.val - B) - W.path t x := by
    filter_upwards [hL t, Lp.coeFn_sub (L t) (W.path t)] with x hx hsub
    change L t x = -M * (t.val - B) at hx
    change (L t - W.path t) x = _
    rw [hsub, Pi.sub_apply, hx]
  obtain ⟨s, _, hs, _, hsp, _, _, _⟩ :=
    source_orderedLift_positivePart_graph_export hn hD hDb hbc p F
      (-W.profile) W.profile_memLp.neg
      (fun t _ _ => mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hM)
        (sub_nonneg.mpr (hB.trans t.property.1))) L hL
  have hspos : ∀ᵐ t ∂timeMeasure b c,
      (sourceMixedInclusion p hD (s t) : Space n → ℝ) =ᵐ[spatialMeasure D]
        fun x => positivePart (P.interior t x) := by
    filter_upwards [W.profile_eq] with t ht
    have heq : sourceMixedInclusion p hD ((-W.profile) t) + L.interior t = P.interior t := by
      change sourceMixedInclusion p hD (-W.profile t) + L.interior t =
        L.interior t - W.path.interior t
      rw [map_neg, ht, neg_add_eq_sub]
    change ((s t).val.snd : Space n → ℝ) =ᵐ[spatialMeasure D] _
    rw [hsp t, heq]
    exact Lp.coeFn_posPart _
  have hpini : ∀ᵐ x ∂spatialMeasure D, P (initialTime hbc) x ≤ 0 := by
    filter_upwards [hPval (initialTime hbc), hini] with x hx hi
    rw [hx]
    exact sub_nonpos.mpr hi
  have hvals : ∀ᵐ t ∂timeMeasure b c, (fun x => f (x,t.val) - W.value (x,t.val))
      =ᵐ[spatialMeasure D] (P.interior t : Space n → ℝ) := by
    filter_upwards [W.value_eq] with t ht
    filter_upwards [ht, hPval (Time.toClosed t)] with x hx hz
    change -M * (t.val - B) - W.value (x,t.val) = _
    rw [hx]
    exact hz.symm
  have hlpair (t : Time b c) (ψ : MixedGraph p hD) :
      l t ψ = ∫ x in D, -M * ψ.val.snd x := by
    change inner ℝ (Ld.interior t) (sourceMixedInclusion p hD ψ) = _
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hLd (Time.toClosed t)] with x hx
    change Ld.interior t x = fderiv ℝ f (x,t.val) (0,1) at hx
    have hdf : fderiv ℝ f (x,t.val) (0,1) = -M := by
      dsimp only [f]
      rw [fderiv_const_mul (differentiableAt_snd.sub_const B), fderiv_sub_const, fderiv_snd]
      simp
    change ψ.val.snd x * Ld.interior t x = _
    rw [hx, hdf, mul_comm]
  obtain ⟨hraw, hclosed⟩ := mixed_weak_cylinder_order hn p ν Λ A D hD hDb b c hbc
    0 le_rfl a ha f W.value 0 W.gradient (correction_affine_barrier_energy p hD hDb hB hM) W.energy
    P e (hl.sub W.derivative_memLp)
    (dd2_graphDerivative_sub p hD L W.path l W.derivative hl W.derivative_memLp hLder W.derivative_eq)
    s hs hspos hpini hvals (by
      intro φ ψ hφ _ hψ
      simp only [zero_mul, add_zero, Pi.zero_apply, add_zero]
      apply integral_nonpos_of_ae
      apply correction_affine_barrier_residual p hDb A a q W hW M hq l hlpair ψ
      filter_upwards [hψ] with t ht
      filter_upwards [ht] with x hx
      change (ψ t).val.snd x = φ.val (x,t.val) at hx
      rw [hx]
      exact hφ (x,t.val))
  refine ⟨hraw, fun t => ?_⟩
  filter_upwards [hclosed t, hPval t] with x hx hv
  exact sub_nonpos.mp (hv ▸ hx)

/-- Propagate the affine lower barrier through the same trace restrictions as the correction. -/
private theorem successive_correction_lower_bound {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    (ν Λ : ℝ) (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (D₀ : Set (Space n)) (hD₀ : Bornology.IsBounded D₀) {b c : ℝ}
    (O : CorrectionPartition b c n) (hO : O.carrier ⊆ spaceTimeCylinder D₀ b c)
    (a : Space n × ℝ → HilbertVec n) (ha : MemLp a p.q (volume.restrict (spaceTimeCylinder D₀ b c)))
    (q : Space n × ℝ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hq : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D₀ b c), -M ≤ q z)
    (W : CorrectionSlabs p O) (hW : IsInteriorCorrection p A O a q W) :
    ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D₀ b c), -M * (c - b) ≤ W.value z := by
  let U (i : Fin O.slabCount) :=
    spaceTimeCylinder (O.sectionAt i) (O.time i.castSucc) (O.time i.succ)
  have hsub (i : Fin O.slabCount) : U i ⊆ spaceTimeCylinder D₀ b c :=
    (correction_slab_subset_carrier O i).trans hO
  have hμ (i : Fin O.slabCount) :
      volume.restrict (U i) ≤ volume.restrict (spaceTimeCylinder D₀ b c) :=
    Measure.restrict_mono_set _ (hsub i)
  have hstrict (i : Fin O.slabCount) : O.time i.castSucc < O.time i.succ :=
    O.timeStrict Fin.castSucc_lt_succ
  have hbounded (i : Fin O.slabCount) : Bornology.IsBounded (O.sectionAt i) := by
    obtain ⟨t, ht⟩ := exists_between (hstrict i)
    exact hD₀.subset fun x hx => (hsub i (show (x,t) ∈ U i from ⟨hx, ht⟩)).1
  have hstep (i : Fin O.slabCount) :=
    correction_slab_affine_lower hn p ν Λ A (hbounded i) (hstrict i) a
      (ha.mono_measure (hμ i)) q (W i) (hW.1 i) b M (correction_slab_time_bounds O i).1 hM
      (ae_mono (hμ i) hq)
  have hbounds (i : Fin O.slabCount) :
      (∀ᵐ z ∂volume.restrict (U i), -M * (z.2 - b) ≤ (W i).value z) ∧
        ∀ t : ClosedTime (O.time i.castSucc) (O.time i.succ),
          ∀ᵐ x ∂spatialMeasure (O.sectionAt i), -M * (t.val - b) ≤ (W i).path t x := by
    generalize hk : i.val = k
    induction k generalizing i with
    | zero =>
      apply hstep i
      rw [hW.2.1 i hk]
      have hbi : O.time i.castSucc = b := (congrArg O.time (Fin.ext hk)).trans O.bottom_eq
      change (∀ᵐ x ∂spatialMeasure (O.sectionAt i),
        -M * (O.time i.castSucc - b) ≤ (0 : ValueLp (O.sectionAt i)) x)
      rw [hbi]
      filter_upwards [Lp.coeFn_zero ℝ 2 (spatialMeasure (O.sectionAt i))] with x hx
      simp only [hx, Pi.zero_apply, sub_self, mul_zero, le_refl]
    | succ k ih =>
      let j : Fin O.slabCount := ⟨k, by have := i.isLt; omega⟩
      apply hstep i
      have hout := (ih j rfl).2 (terminalTime (hstrict j))
      have hkeep := hW.2.2 j i hk.symm
      have hgood := (ae_restrict_iff' (O.isOpen_sectionAt j).measurableSet).mp hout
      have htime : O.time j.succ = O.time i.castSucc := congrArg O.time (Fin.ext hk.symm)
      filter_upwards [hkeep, ae_mono Measure.restrict_le_self hgood] with x hx hgoodx
      rw [hx]
      by_cases hmem : x ∈ O.sectionAt j
      · rw [indicator_of_mem hmem]
        change -M * (O.time i.castSucc - b) ≤ (W j).path (terminalTime (hstrict j)) x
        rw [← htime]
        exact hgoodx hmem
      · rw [indicator_of_notMem hmem]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hM)
          (sub_nonneg.mpr (correction_slab_time_bounds O i).1)
  have hall : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D₀ b c),
      ∀ i : Fin O.slabCount, z ∈ U i → -M * (z.2 - b) ≤ (W i).value z :=
    ae_all_iff.2 fun i => ae_mono Measure.restrict_le_self
      ((ae_restrict_iff' ((O.isOpen_sectionAt i).measurableSet.prod measurableSet_Ioo)).mp (hbounds i).1)
  have hbc : b ≤ c := O.bottom_eq.ge.trans
    ((O.timeStrict.monotone (Fin.zero_le (Fin.last O.slabCount))).trans O.top_eq.le)
  filter_upwards [hall] with z hz
  by_cases hs : ∃ i, z ∈ U i
  · obtain ⟨i, hi⟩ := hs
    have he := (correction_slab_value_gradient_eq W i hi.2 z.1).1
    rw [indicator_of_mem hi.1] at he
    rcases z with ⟨x,t⟩
    rw [he]
    exact (mul_le_mul_of_nonpos_left (sub_le_sub_right (hsub i hi).2.2.le b)
      (neg_nonpos.mpr hM)).trans (hz i hi)
  · have hzero : W.value z = 0 := Finset.sum_eq_zero fun i _ =>
      indicator_of_notMem (fun hi : z ∈ U i => hs ⟨i, hi⟩) _
    rw [hzero]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hM) (sub_nonneg.mpr hbc)

/-- Nested corrections with the same background and source have a finite decreasing limit. -/
theorem exists_finite_monotone_correction_limit {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (D₀ : Set (Space n)) (b T : ℝ) (hD₀ : ∃ r : ℝ, 0 < r ∧ D₀ = euclideanBall r) (hT : 0 < T)
    (A : StructureOperator n)
    (hA : IsLocalResolutivityStructure p ν Λ (spaceTimeCylinder D₀ b (b + T)) A)
    (O : ℕ → CorrectionPartition b (b + T) n)
    (hO : ∀ j, closure (O j).carrier ⊆ (spaceTimeCylinder D₀ b (b + T)))
    (hnest : Monotone fun j => (O j).carrier)
    (a : (Space n × ℝ → HilbertVec n))
    (ha : MemLp a p.q (volume.restrict (spaceTimeCylinder D₀ b (b + T))))
    (q : (Space n × ℝ → ℝ)) (hq : MemLp q ∞ (volume.restrict (spaceTimeCylinder D₀ b (b + T))))
    (hqneg : ∀ᵐ z ∂(volume.restrict (spaceTimeCylinder D₀ b (b + T))), q z ≤ 0)
    (W : ∀ j, CorrectionSlabs p (O j)) (hW : ∀ j, IsInteriorCorrection p A (O j) a q (W j)) :
    ∃ w : (Space n × ℝ → ℝ), ∀ᵐ z ∂(volume.restrict (spaceTimeCylinder D₀ b (b + T))),
      Antitone (fun j => (W j).value z) ∧ Tendsto (fun j => (W j).value z) atTop (𝓝 (w z)) ∧
      -T * lpNorm q ∞ (volume.restrict (spaceTimeCylinder D₀ b (b + T))) ≤ w z ∧ w z ≤ 0 ∧
      ∀ j, -T * lpNorm q ∞ (volume.restrict (spaceTimeCylinder D₀ b (b + T))) ≤ (W j).value z ∧
        (W j).value z ≤ 0 := by
  let Q := spaceTimeCylinder D₀ b (b + T)
  let μ := volume.restrict Q
  let M := lpNorm q ∞ μ
  have hD₀b : Bornology.IsBounded D₀ := by
    obtain ⟨r, _, rfl⟩ := hD₀
    exact Analysis.isBounded_euclideanBall r
  have hqbound : ∀ᵐ z ∂μ, -M ≤ q z := by
    filter_upwards [ae_le_lpNorm_exponent_top hq] with z hz
    linarith only [(neg_le_abs (q z)).trans hz]
  obtain ⟨B, hB, hAB⟩ := exists_correction_power_flux_extension hn p ν Λ D₀ b T hD₀ hT A hA
  let : IsResolutivityStructure p ν Λ B := hB
  have hW' (j : ℕ) := interior_correction_congr_field hAB (subset_closure.trans (hO j)) (hW j)
  have hstep : ∀ᵐ z ∂μ, ∀ j, (W (j + 1)).value z ≤ (W j).value z ∧ (W j).value z ≤ 0 :=
    ae_all_iff.2 fun j => nested_successive_correction_order hn p ν Λ B D₀ b T hD₀ hT
      (O j) (hO j) (O (j + 1)) (hO (j + 1)) (hnest (Nat.le_succ j)) a ha q hq hqneg
      (W j) (hW' j) (W (j + 1)) (hW' (j + 1))
  have hlower : ∀ᵐ z ∂μ, ∀ j, -T * M ≤ (W j).value z := by
    apply ae_all_iff.2
    intro j
    have hl := successive_correction_lower_bound hn p ν Λ B D₀ hD₀b (O j)
      (subset_closure.trans (hO j)) a ha q M lpNorm_nonneg hqbound (W j) (hW' j)
    simpa only [add_sub_cancel_left, neg_mul, mul_comm M T] using hl
  refine ⟨fun z => ⨅ j, (W j).value z, ?_⟩
  filter_upwards [hstep, hlower] with z hz hlow
  have hanti : Antitone (fun j => (W j).value z) := antitone_nat_of_succ_le fun j => (hz j).1
  have hbdd : BddBelow (range fun j => (W j).value z) :=
    ⟨-T * M, forall_mem_range.mpr hlow⟩
  exact ⟨hanti, tendsto_atTop_ciInf hanti hbdd, le_ciInf hlow,
    (ciInf_le hbdd 0).trans (hz 0).2, fun j => ⟨hlow j, (hz j).2⟩⟩

end PParabolic.Coefficient.Internal
