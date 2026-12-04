/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
public import PParabolic.Comparison.DifferenceEnergy.L2Sections
public import PParabolic.Equation.Weak.AveragedResidual.Pairing
public import PParabolic.Equation.Weak.Basic.Adapters
public import PParabolic.Equation.Weak.TruncatedEnergy
public import PParabolic.FunctionSpaces.GelfandTriple.AbstractEnergy.WidthFamily
public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
public import PParabolic.Supersolutions.Majorants
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Capped energy estimates for weak comparison arguments.-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology
open PParabolic.Equation.Internal.LocalEnergy.Weak

namespace PParabolic.Equation.LocalEnergy.Weak
/-- The normalized capped energy has the convex secant bound needed by the cap test. -/
theorem cappedPositiveEnergy_sub_le (k r s : ℝ) :
    cappedPositiveEnergy k s - cappedPositiveEnergy k r ≤
      (s-r)*cappedPositivePart k s := by
  have hc := (cappedPositivePart_lipschitz k).continuous
  have hm : Monotone (cappedPositivePart k) := by
    intro x y hxy
    exact min_le_min le_rfl (max_le_max hxy le_rfl)
  have he := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 r) (hc.intervalIntegrable (μ := volume) r s)
  change cappedPositiveEnergy k r + (∫ t in r..s, cappedPositivePart k t) =
    cappedPositiveEnergy k s at he
  rcases le_total r s with hrs | hsr
  · have hi := intervalIntegral.integral_mono_on hrs
      (hc.intervalIntegrable (μ := volume) r s)
      (continuous_const.intervalIntegrable (μ := volume) r s)
      (fun t ht => hm ht.2)
    rw [intervalIntegral.integral_const] at hi
    simp only [smul_eq_mul] at hi
    linarith only [hi, he]
  · have hi := intervalIntegral.integral_mono_on hsr
      (continuous_const.intervalIntegrable (μ := volume) s r)
      (hc.intervalIntegrable (μ := volume) s r)
      (fun t ht => hm ht.1)
    rw [intervalIntegral.integral_const] at hi
    rw [intervalIntegral.integral_symm] at he
    simp only [smul_eq_mul] at hi
    nlinarith only [hi, he]
end PParabolic.Equation.LocalEnergy.Weak

namespace PParabolic.Equation.LocalEnergy.Weak
/-- The true backward difference pairing converges by translation and dominated
convergence, with no time path for the integrand.-/
theorem tendsto_backward_primitive_pairing
    {α : Type*} [MeasurableSpace α] [TopologicalSpace α] [BorelSpace α]
    (μx : Measure α) [SFinite μx]
    (E : α × ℝ → ℝ) (hE : Integrable E (μx.prod volume))
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ 1 θ) (hcθ : HasCompactSupport θ) :
    Tendsto
      (fun h : ℝ => ∫ y, h⁻¹*(E y-E (y.1,y.2-h))*θ y.2 ∂μx.prod volume)
      (𝓝[>] 0)
      (𝓝 (-(∫ y, E y*deriv θ y.2 ∂μx.prod volume))) := by
  let μ := μx.prod (volume : Measure ℝ)
  obtain ⟨C, hC⟩ := hcθ.deriv.exists_bound_of_continuous (hθ.continuous_deriv le_rfl)
  obtain ⟨B, hB⟩ := hcθ.exists_bound_of_continuous hθ.continuous
  have hdiff (t : ℝ) : HasDerivAt θ (deriv θ t) t :=
    (hθ.differentiable (by simp) t).hasDerivAt
  have hquot (h : ℝ) (hh : h ≠ 0) (t : ℝ) :
      ‖h⁻¹*(θ (t+h)-θ t)‖ ≤ C := by
    have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (s := (univ : Set ℝ)) (f := θ) (f' := deriv θ)
      (fun t _ => (hdiff t).hasDerivWithinAt)
      (fun t _ => by simpa only [Real.norm_eq_abs] using hC t)
      convex_univ (mem_univ t) (mem_univ (t+h))
    rw [add_sub_cancel_left] at hm
    calc
      _ = ‖h‖⁻¹*‖θ (t+h)-θ t‖ := by rw [norm_mul,norm_inv]
      _ ≤ ‖h‖⁻¹*(C*‖h‖) :=
        mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr (norm_nonneg _))
      _ = C := by rw [mul_left_comm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hh),mul_one]
  have hlim : Tendsto
      (fun h : ℝ => ∫ y, E y*(h⁻¹*(θ (y.2+h)-θ y.2)) ∂μ)
      (𝓝[>] 0) (𝓝 (∫ y, E y*deriv θ y.2 ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun y => ‖E y‖*C)
    · exact Eventually.of_forall fun h => hE.1.mul
        ((continuous_const.mul ((hθ.continuous.comp
          (continuous_snd.add continuous_const)).sub
          (hθ.continuous.comp continuous_snd))).aestronglyMeasurable)
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact Eventually.of_forall fun y => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hquot h (ne_of_gt hh) y.2) (norm_nonneg _)
    · exact hE.norm.mul_const C
    · exact Eventually.of_forall fun y => by
        simpa only [smul_eq_mul] using
          tendsto_const_nhds.mul ((hdiff y.2).tendsto_slope_zero_right)
  have heq (h : ℝ) :
      (∫ y, h⁻¹*(E y-E (y.1,y.2-h))*θ y.2 ∂μ) =
        -(∫ y, E y*(h⁻¹*(θ (y.2+h)-θ y.2)) ∂μ) := by
    have hbase : Integrable (fun y => E y*θ y.2) μ :=
      hE.mul_bdd (hθ.continuous.comp continuous_snd).aestronglyMeasurable
        (Eventually.of_forall fun y => hB y.2)
    have hshift :=
      _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.spatialTimeTranslate_measurePreserving
        μx (-h)
    have hshiftE : Integrable (fun y => E (y.1,y.2-h)) μ := by
      simpa only [sub_eq_add_neg, Function.comp_def] using
        hshift.integrable_comp_of_integrable hE
    have hback : Integrable (fun y => E (y.1,y.2-h)*θ y.2) μ :=
      hshiftE.mul_bdd (hθ.continuous.comp continuous_snd).aestronglyMeasurable
        (Eventually.of_forall fun y => hB y.2)
    have hfwd : Integrable (fun y => E y*θ (y.2+h)) μ :=
      hE.mul_bdd
        (hθ.continuous.comp (continuous_snd.add continuous_const)).aestronglyMeasurable
        (Eventually.of_forall fun y => hB (y.2+h))
    have htrans :
        (∫ y, E (y.1,y.2-h)*θ y.2 ∂μ) = ∫ y, E y*θ (y.2+h) ∂μ := by
      have ht :=
        _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.spatialTimeTranslate_measurePreserving
          μx h
      have hemb : MeasurableEmbedding (fun y : α × ℝ => (y.1,y.2+h)) :=
        (MeasurableEquiv.prodCongr (MeasurableEquiv.refl α)
          (MeasurableEquiv.addRight h)).measurableEmbedding
      simpa only [Function.comp_def, add_sub_cancel_right, Prod.mk.eta] using
        (ht.integral_comp hemb (fun y => E (y.1,y.2-h)*θ y.2)).symm
    have he1 :
        (fun y : α × ℝ => h⁻¹*(E y-E (y.1,y.2-h))*θ y.2) =
          fun y => h⁻¹*(E y*θ y.2-E (y.1,y.2-h)*θ y.2) := by
      funext y
      ring
    have he2 :
        (fun y : α × ℝ => E y*(h⁻¹*(θ (y.2+h)-θ y.2))) =
          fun y => h⁻¹*(E y*θ (y.2+h)-E y*θ y.2) := by
      funext y
      ring
    rw [he1, he2, integral_const_mul, integral_const_mul,
      integral_sub hbase hback, integral_sub hfwd hbase, htrans]
    ring
  exact hlim.neg.congr (fun h => (heq h).symm)
end PParabolic.Equation.LocalEnergy.Weak

namespace PParabolic.Equation.LocalEnergy.Weak
/-- This is the signed capped distribution condition used in the argument. -/
def SignedCapDistribution {n : ℕ} (D : Set (_root_.PParabolic.Space n)) (b T k : ℝ)
    (Q : _root_.PParabolic.Space n × ℝ → ℝ)
    (GQ F : _root_.PParabolic.Space n × ℝ → _root_.PParabolic.HilbertVec n)
    (R : _root_.PParabolic.Space n × ℝ → ℝ) : Prop :=
  let μ := _root_.PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T
  let C := fun y => cappedPositivePart k (Q y)
  let GC := fun y => if 0 < Q y ∧ Q y < k then GQ y else 0
  Integrable (fun y => cappedPositiveEnergy k (Q y)) μ ∧
  Integrable (fun y => inner ℝ (F y) (GC y)) μ ∧
  Integrable (fun y => R y * C y) μ ∧
  ∀ θ : ℝ → ℝ, ContDiff ℝ 1 θ → HasCompactSupport θ →
    tsupport θ ⊆ Ioo b T → (∀ t, 0 ≤ θ t ∧ θ t ≤ 1) →
    (∫ y, inner ℝ (F y) (θ y.2 • GC y) ∂μ) ≤
      (∫ y, cappedPositiveEnergy k (Q y) * deriv θ y.2 ∂μ) +
        ∫ y, R y * (θ y.2 * C y) ∂μ
end PParabolic.Equation.LocalEnergy.Weak

namespace PParabolic.Equation.LocalEnergy.Weak
/-- This is the literal initial capped-energy average condition. -/
def BottomCapAverage {n : ℕ} (D : Set (_root_.PParabolic.Space n)) (b T k : ℝ)
    (Q : _root_.PParabolic.Space n × ℝ → ℝ) : Prop :=
  let E := fun t => ∫ x, cappedPositiveEnergy k (Q (x, t))
      ∂(volume.restrict D)
  Tendsto (fun δ : ℝ => δ⁻¹ * (∫ t in Ioo b (b + δ), E t
      ∂volume.restrict (Ioo b T))) (𝓝[>] 0) (𝓝 0)
end PParabolic.Equation.LocalEnergy.Weak

namespace PParabolic.Equation.LocalEnergy.Weak
/-- One positive cap detects the order once its distributional energy is forced to
vanish.
-/
theorem ae_nonpos_of_signedCapDistribution :
    ∀ {n : ℕ} (D : Set (_root_.PParabolic.Space n)) {b T k : ℝ}, b < T → 0 < k →
      ∀ (Q : _root_.PParabolic.Space n × ℝ → ℝ)
        (GQ F : _root_.PParabolic.Space n × ℝ → _root_.PParabolic.HilbertVec n)
        (R : _root_.PParabolic.Space n × ℝ → ℝ),
        _root_.PParabolic.Equation.LocalEnergy.Weak.SignedCapDistribution D b T k Q GQ F R →
        _root_.PParabolic.Equation.LocalEnergy.Weak.BottomCapAverage D b T k Q →
        (∀ᵐ y ∂_root_.PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, R y ≤ 0) →
        (∀ᵐ y ∂_root_.PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T,
          0 ≤ inner ℝ (F y)
            (if 0 < Q y ∧ Q y < k then GQ y else 0)) →
        ∀ᵐ y ∂_root_.PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, Q y ≤ 0 := by
  intro n D b T k hbt hk Q GQ F R hdist hbottom hR hflux
  rcases hdist with ⟨hEi, hFi, hRi, hdist⟩
  let μ := _root_.PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T
  let E := fun t : ℝ => ∫ x, cappedPositiveEnergy k (Q (x, t))
      ∂(volume.restrict D)
  have hEint : Integrable E (volume.restrict (Ioo b T)) := hEi.integral_prod_right
  have hE0 : ∀ t, 0 ≤ E t := fun t => integral_nonneg fun x =>
    cappedPositiveEnergy_nonneg hk.le _
  have hweak : ∀ θ : ℝ → ℝ, ContDiff ℝ 1 θ → HasCompactSupport θ →
      tsupport θ ⊆ Ioo b T → (∀ t, 0 ≤ θ t ∧ θ t ≤ 1) →
      0 ≤ ∫ t in Ioo b T, E t * deriv θ t := by
    intro θ hθ hcθ hsθ hθ01
    have hleft : 0 ≤ ∫ y, inner ℝ (F y)
        (θ y.2 • (if 0 < Q y ∧ Q y < k then GQ y else 0)) ∂μ := by
      apply integral_nonneg_of_ae
      filter_upwards [hflux] with y hy
      rw [real_inner_smul_right]
      exact mul_nonneg (hθ01 y.2).1 hy
    have hright : (∫ y, R y * (θ y.2 * cappedPositivePart k (Q y)) ∂μ) ≤ 0 := by
      apply integral_nonpos_of_ae
      filter_upwards [hR] with y hy
      exact mul_nonpos_of_nonpos_of_nonneg hy
        (mul_nonneg (hθ01 y.2).1 (le_min hk.le (le_max_right _ _)))
    have h := hdist θ hθ hcθ hsθ hθ01
    have hnonneg : 0 ≤ ∫ y, cappedPositiveEnergy k (Q y) * deriv θ y.2 ∂μ := by
      linarith only [h, hleft, hright]
    obtain ⟨C, hC⟩ := hcθ.deriv.exists_bound_of_continuous
      (hθ.continuous_deriv le_rfl)
    have hC' : ∀ t, ‖deriv θ t‖ ≤ C := fun t => by
      simpa only [Real.norm_eq_abs] using hC t
    have hFubini := _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spatial_profile_mul
      D b T (fun y => cappedPositiveEnergy k (Q y)) hEi
      (deriv θ) (measurable_deriv θ) C hC'
    rw [← hFubini.2.2]
    exact hnonneg
  have hterm := _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.ae_terminal_energy_of_capped_distribution
    (K := fun _ => 0) (H := fun _ => 0) hbt hEint
    (integrable_zero ℝ ℝ (volume.restrict (Ioo b T)))
    (integrable_zero ℝ ℝ (volume.restrict (Ioo b T))) hE0 hbottom
    (fun θ hθ hcθ hsθ hθ01 => by
      simpa only [zero_mul, integral_zero, add_zero] using hweak θ hθ hcθ hsθ hθ01)
  have hEle : ∀ᵐ t ∂volume.restrict (Ioo b T), E t ≤ 0 := by
    filter_upwards [hterm] with t ht
    simpa only [zero_mul, integral_zero, add_zero] using ht.2.2
  have hmass : (∫ y, cappedPositiveEnergy k (Q y) ∂μ) ≤ 0 := by
    change (∫ y, cappedPositiveEnergy k (Q y)
      ∂(volume.restrict D).prod (volume.restrict (Ioo b T))) ≤ 0
    rw [integral_prod_symm _ hEi]
    exact integral_nonpos_of_ae hEle
  have hcap0 : ∀ y, 0 ≤ cappedPositiveEnergy k (Q y) :=
    fun y => cappedPositiveEnergy_nonneg hk.le _
  have hmass0 : (∫ y, cappedPositiveEnergy k (Q y) ∂μ) = 0 :=
    le_antisymm hmass (integral_nonneg hcap0)
  have hae := (integral_eq_zero_iff_of_nonneg hcap0 hEi).mp hmass0
  filter_upwards [hae] with y hy
  by_contra hnot
  have hpos := _root_.PParabolic.Supersolutions.Internal.Comparison.cappedPositiveEnergy_pos
    hk (lt_of_not_ge hnot)
  exact hpos.ne' hy
end PParabolic.Equation.LocalEnergy.Weak

namespace PParabolic.Equation.LocalEnergy.Weak
private theorem bottom_average_of_ae_smallness
    {b T : ℝ} (hbt : b < T) (F : _root_.PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (hF : Integrable F (_root_.PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hFnonneg : ∀ t, 0 ≤ F t)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ᵐ t ∂_root_.PParabolic.FunctionSpaces.Evolution.timeMeasure b T, t.val < b + δ → F t < ε) :
    Tendsto (fun δ : ℝ => δ⁻¹ *
      (∫ t in Ioo b (b+δ),
        _root_.PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend F t
        ∂volume.restrict (Ioo b T))) (𝓝[>] 0) (𝓝 0) := by
  let F0 := _root_.PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend F
  have hF0 : Integrable F0 volume :=
    _root_.PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.R2WorkConvolution.width_extension_integrable hF
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨δ₀, hδ₀, hnear⟩ := hsmall (ε / 2) (by linarith)
  have hδpos : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  have hδsmall : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), δ < min δ₀ (T - b) :=
    (eventually_lt_nhds (lt_min hδ₀ (sub_pos.mpr hbt))).filter_mono nhdsWithin_le_nhds
  filter_upwards [hδpos, hδsmall] with δ hδ hδsmall'
  have hδT : δ < T - b := lt_of_lt_of_le hδsmall' (min_le_right _ _)
  have hsubset : Ioo b (b + δ) ⊆ Ioo b T := by
    intro t ht
    exact ⟨ht.1, by linarith only [ht.2, hδT]⟩
  have hnearR : ∀ᵐ t ∂volume.restrict (Ioo b T),
      t < b + δ₀ → F0 t < ε / 2 := by
    rw [ae_restrict_iff_subtype measurableSet_Ioo]
    filter_upwards [hnear] with t ht htime
    simpa [F0, _root_.PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend,
      t.property] using ht htime
  have hbound : ∀ᵐ t ∂volume.restrict (Ioo b T),
      t ∈ Ioo b (b + δ) → F0 t ≤ ε / 2 := by
    filter_upwards [hnearR] with t ht hcollar
    have htδ : t < b + δ₀ := by
      have hδ₀' : δ < δ₀ := lt_of_lt_of_le hδsmall' (min_le_left _ _)
      linarith only [hcollar.2, hδ₀']
    exact (ht htδ).le
  have hsubsetmeas : MeasurableSet (Ioo b (b + δ)) := measurableSet_Ioo
  have hrestrict : (volume.restrict (Ioo b T)).restrict (Ioo b (b + δ)) =
      volume.restrict (Ioo b (b + δ)) := by
    rw [Measure.restrict_restrict hsubsetmeas, inter_eq_left.mpr hsubset]
  have hI : (∫ t in Ioo b (b + δ), F0 t ∂volume.restrict (Ioo b T)) =
      ∫ t in Ioo b (b + δ), F0 t ∂volume := by
    rw [hrestrict]
  have hFset : IntegrableOn F0 (Ioo b (b + δ)) volume := hF0.integrableOn
  have hconst : IntegrableOn (fun _ : ℝ => ε / 2) (Ioo b (b + δ)) volume :=
    integrableOn_const measure_Ioo_lt_top.ne (by simp)
  have hboundC := hbound.filter_mono (ae_mono (Measure.restrict_mono_set volume hsubset))
  have hboundS : ∀ᵐ t ∂volume.restrict (Ioo b (b + δ)), F0 t ≤ ε / 2 := by
    filter_upwards [hboundC, ae_restrict_mem measurableSet_Ioo] with t ht hmem
    exact ht hmem
  have hmono := integral_mono_ae hFset hconst hboundS
  have hconstval' : (∫ t in Ioo b (b + δ), (ε / 2) ∂volume) = (ε / 2) * δ := by
    simp [hδ.le]
    ring
  have hle : (∫ t in Ioo b (b + δ), F0 t ∂volume.restrict (Ioo b T)) ≤ (ε / 2) * δ := by
    rw [hI]
    exact hmono.trans_eq hconstval'
  have hF0nonneg : ∀ t : ℝ, 0 ≤ F0 t := by
    intro t
    by_cases ht : t ∈ Ioo b T
    · simp only [F0, _root_.PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend,
        dif_pos ht]
      exact hFnonneg ⟨t, ht⟩
    · simp [F0, _root_.PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend, ht]
  have hnonneg : 0 ≤ ∫ t in Ioo b (b + δ), F0 t ∂volume.restrict (Ioo b T) :=
    integral_nonneg_of_ae (Eventually.of_forall hF0nonneg)
  have hdiv : δ⁻¹ *
      (∫ t in Ioo b (b + δ), F0 t ∂volume.restrict (Ioo b T)) ≤ ε / 2 := by
    have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hδ.le)
    rw [show δ⁻¹ * ((ε / 2) * δ) = ε / 2 by field_simp [ne_of_gt hδ]] at hmul
    exact hmul
  have hdist : dist (δ⁻¹ *
      (∫ t in Ioo b (b + δ), F0 t ∂volume.restrict (Ioo b T))) 0 ≤ ε / 2 := by
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hδ.le) hnonneg)]
    exact hdiv
  exact lt_of_le_of_lt hdist (by linarith)
end PParabolic.Equation.LocalEnergy.Weak

namespace PParabolic.Equation.LocalEnergy.Weak
/-- for the raw energy and any zero-initial continuous H path dominating its positive part,
the capped energy has vanishing initial average.-/
theorem bottomCapAverage_of_zero_initial_path :
    ∀ {n : ℕ} (p : _root_.PParabolic.Exponent) (D : Set (_root_.PParabolic.Space n))
      (_hb : Bornology.IsBounded D) {b T k : ℝ} (hbt : b < T), 0 < k →
      ∀ (Q : _root_.PParabolic.Space n × ℝ → ℝ)
        (GQ : _root_.PParabolic.Space n × ℝ → _root_.PParabolic.HilbertVec n),
        _root_.PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T Q GQ →
        ∀ P : _root_.PParabolic.FunctionSpaces.Evolution.HPath D b T,
          P (_root_.PParabolic.FunctionSpaces.Evolution.initialTime hbt) = 0 →
          (∀ᵐ t ∂_root_.PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
            ∀ᵐ x ∂_root_.PParabolic.FunctionSpaces.spatialMeasure D,
              max (Q (x, t.val)) 0 ≤ P.interior t x) →
          let E := fun t : ℝ => ∫ x,
            _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy k (Q (x, t))
            ∂volume.restrict D
          Tendsto (fun δ : ℝ => δ⁻¹ *
            (∫ t in Ioo b (b + δ), E t ∂volume.restrict (Ioo b T))) (𝓝[>] 0) (𝓝 0) := by
  intro n p D hb b T k hbt hk Q GQ hQE P hP0 hdom
  let μx := volume.restrict D
  let μ := _root_.PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T
  let E := fun t : ℝ => ∫ x,
    _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy k (Q (x, t)) ∂μx
  let Et := fun t : _root_.PParabolic.FunctionSpaces.Evolution.Time b T => E t.val
  let : IsFiniteMeasure μx := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo b T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo b T))))
  have hEi : Integrable
      (fun y => _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy k (Q y)) μ := by
    have hm := _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_cappedPositiveEnergy
      hQE.value_memLp.neg 0 k hk.le
    have hm' : MemLp
        (fun y => _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy k (Q y))
        p.q μ := by
      simpa only [Pi.neg_apply, zero_sub, neg_neg] using hm
    exact hm'.integrable p.q_one_lt.le
  have hEreal : Integrable E (volume.restrict (Ioo b T)) := hEi.integral_prod_right
  have hEt : Integrable Et (_root_.PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    apply memLp_one_iff_integrable.mp
    exact _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mpr
      (memLp_one_iff_integrable.mpr hEreal)
  have hEslices : ∀ᵐ t ∂_root_.PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      Integrable (fun x =>
        _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy k (Q (x, t.val))) μx :=
    _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr hEi.prod_left_ae
  have hbound : ∀ᵐ t ∂_root_.PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      E t.val ≤ (1 / 2 : ℝ) * ‖P.interior t‖ ^ 2 := by
    filter_upwards [hdom, hEslices] with t ht hslice
    have hsq : Integrable (fun x => (P.interior t x) ^ 2) μx := by
      simpa only [Real.norm_eq_abs, sq_abs] using (Lp.memLp (P.interior t)).integrable_sq
    have hhalf := hsq.const_mul (1 / 2 : ℝ)
    have hpoint : ∀ᵐ x ∂μx,
        _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy k (Q (x, t.val)) ≤
          (1 / 2 : ℝ) * (P.interior t x) ^ 2 := by
      filter_upwards [ht] with x hx
      have hc := _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_le_quadratic
        hk.le (Q (x, t.val))
      have hm : 0 ≤ max (Q (x, t.val)) 0 := le_max_right _ _
      have hs := sq_le_sq₀ hm (hm.trans hx) |>.2 hx
      linarith only [hc, hs]
    have hi := integral_mono_ae hslice hhalf hpoint
    have hn : (∫ x, (P.interior t x) ^ 2 ∂μx) = ‖P.interior t‖ ^ 2 := by
      have hh := _root_.PParabolic.Comparison.Internal.norm_sq_toLp_two μx (Lp.memLp (P.interior t))
      simpa only [Lp.toLp_coeFn, Real.norm_eq_abs, sq_abs] using hh.symm
    simpa only [E, integral_const_mul, hn] using hi
  have hsmall : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ᵐ t ∂_root_.PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        t.val < b + δ → Et t < ε := by
    intro ε hε
    obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp
      (P.continuous.continuousAt (x := _root_.PParabolic.FunctionSpaces.Evolution.initialTime hbt))
      (Real.sqrt ε) (Real.sqrt_pos.mpr hε)
    refine ⟨δ, hδ, ?_⟩
    filter_upwards [hbound] with t ht htime
    have hd : dist (_root_.PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
        (_root_.PParabolic.FunctionSpaces.Evolution.initialTime hbt) < δ := by
      change dist t.val b < δ
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr t.property.1)]
      linarith only [htime]
    have hn := hclose hd
    rw [hP0, dist_zero_right] at hn
    have hs : ‖P.interior t‖ ^ 2 < ε := by
      rw [← Real.sq_sqrt hε.le]
      exact sq_lt_sq₀ (norm_nonneg _) (Real.sqrt_pos.mpr hε).le |>.2 hn
    change E t.val < ε
    nlinarith only [ht, hs]
  have hbottom := _root_.PParabolic.Equation.LocalEnergy.Weak.bottom_average_of_ae_smallness hbt Et hEt
    (fun t => integral_nonneg fun x =>
      _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_nonneg hk.le _) hsmall
  change Tendsto (fun δ : ℝ => δ⁻¹ *
    (∫ t in Ioo b (b + δ), E t ∂volume.restrict (Ioo b T))) (𝓝[>] 0) (𝓝 0)
  apply hbottom.congr
  intro δ
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae
    (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo)] with t ht
  simp only [_root_.PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend,
    dif_pos ht, Et]
end PParabolic.Equation.LocalEnergy.Weak
