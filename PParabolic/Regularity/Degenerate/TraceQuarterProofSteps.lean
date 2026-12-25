/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.IntrinsicOneStepReduction
public import PParabolic.Equation.Weak.TruncatedEnergy
public import PParabolic.Regularity.Degenerate.PositiveLevelPersistence
import PParabolic.Regularity.Degenerate.LogarithmicBandsReceiver
import PParabolic.Regularity.Hot.OneStep
import PParabolic.Regularity.Upper.Energy.Trace
import PParabolic.Regularity.Degenerate.ExponentialSupersolutionTransport
import PParabolic.Equation.Weak.TruncatedEnergyOpen
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Degenerate
end Wiener.LocalEnergy.Degenerate
namespace Wiener.LocalEnergy.Scaling
end Wiener.LocalEnergy.Scaling
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.Raw
end Wiener.LocalEnergy.Weak.Raw
namespace Wiener.LocalEnergy.Weak.Raw.IsWeakSupersolutionOn
end Wiener.LocalEnergy.Weak.Raw.IsWeakSupersolutionOn

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal

namespace Wiener.LocalEnergy.Weak.Raw
/-- Pointwise changes outside the open source leave the original weak data unchanged. -/
theorem _root_.PParabolic.IsWeakSupersolutionWith.congr_on {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u v : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.IsWeakSupersolutionWith p U u G) (hU : MeasurableSet U)
    (heq : EqOn u v U) : PParabolic.IsWeakSupersolutionWith p U v G := by
  have hae : u =ᵐ[volume.restrict U] v := by
    filter_upwards [ae_restrict_mem hU] with z hz
    exact heq hz
  refine ⟨⟨hu.1.1.congr hae, hu.1.2.1, ?_⟩, ?_⟩
  · intro D hD hc a b hab hQ
    have he := hu.1.2.2 D hD hc a b hab hQ
    apply (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := he) _ EventuallyEq.rfl)
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
    filter_upwards [ae_restrict_mem (hD.measurableSet.prod measurableSet_Ioo)] with z hz
    exact heq (hQ ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩)
  · intro φ hφ
    have hi := hu.2 φ hφ
    apply hi.trans_eq
    apply integral_congr_ae
    filter_upwards [hae] with z hz
    simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, hz]
end Wiener.LocalEnergy.Weak.Raw

namespace Wiener.LocalEnergy.Scaling
/-- The exact essential initial-time filter under a positive affine clock. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Scaling.tendsto_affineTime_initialTrace_horizon (s : ℝ) {τ T : ℝ} (hτ : 0 < τ) :
    Tendsto (PParabolic.Equation.LocalEnergy.Scaling.affineTime s τ) (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter 0 T)
      (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s (s+τ*T)) := by
  have hmaps : MapsTo (PParabolic.Equation.LocalEnergy.Scaling.affineTime s τ) (Ioo (0:ℝ) T) (Ioo s (s+τ*T)) := by
    intro t ht
    exact ⟨lt_add_of_pos_right s (mul_pos hτ ht.1),
      by
        dsimp only [PParabolic.Equation.LocalEnergy.Scaling.affineTime]
        linarith only [mul_lt_mul_of_pos_left ht.2 hτ]⟩
  have hc : Continuous (PParabolic.Equation.LocalEnergy.Scaling.affineTime s τ) := by unfold PParabolic.Equation.LocalEnergy.Scaling.affineTime; fun_prop
  have ht : Tendsto (PParabolic.Equation.LocalEnergy.Scaling.affineTime s τ) (𝓝[Ioo (0:ℝ) T] 0)
      (𝓝[Ioo s (s+τ*T)] s) := by
    simpa only [PParabolic.Equation.LocalEnergy.Scaling.affineTime, mul_zero, add_zero] using
      (hc.continuousAt (x := 0)).continuousWithinAt.tendsto_nhdsWithin hmaps
  have hae := Measure.tendsto_ae_map (PParabolic.Equation.Internal.LocalEnergy.Scaling.measurable_affineTime s τ).aemeasurable
    (μ := (volume : Measure ℝ))
  rw [PParabolic.Equation.Internal.LocalEnergy.Scaling.map_affineTime_volume s hτ,
    Measure.ae_ennreal_smul_measure_eq (by positivity)] at hae
  exact tendsto_inf.mpr ⟨ht.mono_left (PParabolic.Equation.Internal.LocalEnergy.Weak.initialTraceFilter_le_nhdsWithin 0 T),
    hae.mono_left (PParabolic.Equation.Internal.LocalEnergy.Weak.initialTraceFilter_le_ae 0 T)⟩
end Wiener.LocalEnergy.Scaling

namespace Wiener.LocalEnergy.Degenerate
/-- Essential convergence at the initial endpoint gives its right Lebesgue average. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.right_average_of_essential_initial_trace {T : ℝ} (hT : 0 < T)
    (f : ℝ → ℝ≥0∞) (hf : Tendsto f (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter 0 T) (𝓝 0)) :
    Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹*∫⁻ t in Ioo 0 h, f t)
      (𝓝[>] 0) (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  have he := ENNReal.tendsto_nhds_zero.mp hf ε hε
  change ∀ᶠ t in 𝓝[Ioo (0:ℝ) T] 0 ⊓ ae volume, f t ≤ ε at he
  obtain ⟨A,hA,B,hB,hsmall⟩ := Filter.eventually_inf.mp he
  obtain ⟨V,hV,hVA⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hA
  obtain ⟨d,hd,hdV⟩ := Metric.mem_nhds_iff.mp hV
  let e := min d T
  have hepos : 0 < e := lt_min hd hT
  filter_upwards [Ioo_mem_nhdsGT hepos] with h hh
  have hsmallAE : ∀ᵐ t ∂volume.restrict (Ioo 0 h), f t ≤ ε := by
    filter_upwards [ae_restrict_of_ae hB, ae_restrict_mem measurableSet_Ioo] with t htB ht
    apply hsmall t ⟨hVA ⟨hdV ?_, ht.1, ?_⟩, htB⟩
    · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact ht.2.trans (hh.2.trans_le (min_le_left d T))
    · exact ht.2.trans (hh.2.trans_le (min_le_right d T))
  calc
    _ ≤ ENNReal.ofReal h⁻¹*∫⁻ _t in Ioo 0 h, ε :=
      mul_le_mul' le_rfl (lintegral_mono_ae hsmallAE)
    _ = ε := by
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]
      calc
        ENNReal.ofReal h⁻¹*(ε*ENNReal.ofReal h) =
            (ENNReal.ofReal h⁻¹*ENNReal.ofReal h)*ε := by ac_rfl
        _ = ε := by
          rw [← ENNReal.ofReal_mul (inv_pos.mpr hh.1).le,
            inv_mul_cancel₀ hh.1.ne', ENNReal.ofReal_one, one_mul]
end Wiener.LocalEnergy.Degenerate

namespace Wiener.LocalEnergy.Scaling
/-- The actual L2 trace under a positive spatial and temporal affine change. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Scaling.initial_trace_affine_l2_horizon {n : ℕ} (y : PParabolic.Space n) (s : ℝ)
    {r τ : ℝ} (hr : 0 < r) (hτ : 0 < τ) (N T : ℝ)
    (D : Set (PParabolic.Space n)) (u : PParabolic.Space n × ℝ → ℝ) (u0 : PParabolic.Space n → ℝ)
    (ht : Tendsto (fun t => eLpNorm (fun x => u (x,t)-u0 x) 2 (volume.restrict D))
      (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s (s+τ*T)) (𝓝 0)) :
    Tendsto (fun t => eLpNorm
      (fun x => PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s r τ N u (x,t)-N⁻¹*u0 (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r x)) 2
      (volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r ⁻¹' D)))
      (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter 0 T) (𝓝 0) := by
  let B : ℝ≥0∞ := ENNReal.ofReal ((r^n)⁻¹)^(1/(2:ℝ≥0∞).toReal)
  have hB : B ≠ (∞ : ℝ≥0∞) := ENNReal.rpow_ne_top_of_nonneg
    (by norm_num : (0:ℝ) ≤ 1/(2:ℝ≥0∞).toReal) ENNReal.ofReal_ne_top
  have heq (t : ℝ) :
      eLpNorm (fun x => PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s r τ N u (x,t)-N⁻¹*u0 (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r x)) 2
        (volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r ⁻¹' D)) =
      ‖N⁻¹‖ₑ*(B*eLpNorm (fun x => u (x,s+τ*t)-u0 x) 2 (volume.restrict D)) := by
    have hfun : (fun x => PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s r τ N u (x,t)-N⁻¹*u0 (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r x)) =
        N⁻¹ • ((fun x => u (x,s+τ*t)-u0 x) ∘ PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r) := by
      funext x
      simp only [PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue, PParabolic.Equation.LocalEnergy.Scaling.affineSpace, Pi.smul_apply, smul_eq_mul,
        Function.comp_apply, mul_sub]
    rw [hfun, eLpNorm_const_smul, PParabolic.Equation.Internal.LocalEnergy.Scaling.eLpNorm_affineSpace y hr]
  have hlim := ht.comp (PParabolic.Regularity.Internal.LocalEnergy.Scaling.tendsto_affineTime_initialTrace_horizon s hτ)
  have h₁ := ENNReal.Tendsto.const_mul hlim
    (Or.inr hB : (0:ℝ≥0∞) ≠ 0 ∨ B ≠ ∞)
  have h₂ := ENNReal.Tendsto.const_mul h₁
    (Or.inr enorm_ne_top : B*(0:ℝ≥0∞) ≠ 0 ∨ ‖N⁻¹‖ₑ ≠ ∞)
  simpa only [heq, Function.comp_apply, PParabolic.Equation.LocalEnergy.Scaling.affineTime, mul_zero] using h₂

/-- Positivity and the original essential bound transport on the exact cylinder. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Scaling.scaled_nonneg_memLp_on_ball {n : ℕ} (y : PParabolic.Space n) (s : ℝ)
    {r τ N : ℝ} (hr : 0 < r) (hτ : 0 < τ) (hN : 0 < N) (R T : ℝ)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hnon : ∀ᵐ z ∂volume.restrict
      (PParabolic.FunctionSpaces.quantitativePhysicalBall y (r*R) ×ˢ Ioo s (s+τ*T)), 0 ≤ u z)
    (hbound : MemLp u ∞ (volume.restrict
      (PParabolic.FunctionSpaces.quantitativePhysicalBall y (r*R) ×ˢ Ioo s (s+τ*T)))) :
    (∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall (n := n) R ×ˢ Ioo 0 T),
      0 ≤ PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s r τ N u z) ∧
    MemLp (PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s r τ N u) ∞
      (volume.restrict (PParabolic.euclideanBall (n := n) R ×ˢ Ioo 0 T)) := by
  have hi := PParabolic.Equation.Internal.LocalEnergy.Scaling.ae_affineSpaceTime_iff y s hr hτ (PParabolic.FunctionSpaces.quantitativePhysicalBall y (r*R))
    (Ioo (s+τ*0) (s+τ*T)) (fun z => 0 ≤ u z)
  rw [PParabolic.Equation.Internal.LocalEnergy.Scaling.affineSpace_preimage_ball y hr, PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTime_preimage_Ioo s hτ] at hi
  simp only [mul_zero, add_zero, Measure.prod_restrict, ← Measure.volume_eq_prod] at hi
  have hn := hi.mpr hnon
  have hmem := (PParabolic.Equation.Internal.LocalEnergy.Scaling.memLp_affineSpaceTime_iff y s hr hτ (PParabolic.FunctionSpaces.quantitativePhysicalBall y (r*R))
    (Ioo (s+τ*0) (s+τ*T)) u ∞).mpr (by
      simpa only [mul_zero, add_zero, Measure.prod_restrict, ← Measure.volume_eq_prod] using hbound)
  rw [PParabolic.Equation.Internal.LocalEnergy.Scaling.affineSpace_preimage_ball y hr, PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTime_preimage_Ioo s hτ] at hmem
  simp only [Measure.prod_restrict, ← Measure.volume_eq_prod] at hmem
  refine ⟨?_, ?_⟩
  · filter_upwards [hn] with z hz
    exact mul_nonneg (inv_pos.mpr hN).le hz
  · change MemLp (N⁻¹ • (u ∘ PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y s r τ)) ∞ _
    exact hmem.const_smul N⁻¹
end Wiener.LocalEnergy.Scaling

namespace Wiener.LocalEnergy.Weak.Trace
open Wiener.Evolution
/-- A represented continuous L2 path has the actual essential initial trace. -/
private theorem initial_l2_trace_of_hpath {n : ℕ} {D : Set (PParabolic.Space n)} {s b : ℝ}
    (hsb : s < b) (P : PParabolic.FunctionSpaces.Evolution.HPath D s b) (u : PParabolic.Space n × ℝ → ℝ) (u0 : PParabolic.Space n → ℝ)
    (hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure s b,
      (P.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => u (x,t.val))
    (hzero : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime s b, t.val=s →
      (P t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] u0) :
    Tendsto (fun t => eLpNorm (fun x => u (x,t)-u0 x) 2 (PParabolic.FunctionSpaces.spatialMeasure D))
      (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s b) (𝓝 0) := by
  let F : ℝ → PParabolic.FunctionSpaces.ValueLp D := IccExtend hsb.le P
  have hF : Continuous F := P.continuous.Icc_extend'
  have h0 : F s = P (PParabolic.FunctionSpaces.Evolution.initialTime hsb) := congrArg P
    (projIcc_of_mem hsb.le ⟨le_rfl,hsb.le⟩)
  have hz : (F s : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] u0 := by
    rw [h0]
    exact hzero (PParabolic.FunctionSpaces.Evolution.initialTime hsb) rfl
  have ht : Tendsto F (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s b) (𝓝 (F s)) :=
    hF.continuousAt.tendsto.mono_left
      ((PParabolic.Equation.Internal.LocalEnergy.Weak.initialTraceFilter_le_nhdsWithin s b).trans nhdsWithin_le_nhds)
  have hh := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' F (F s)).mp ht
  have hshare' : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure s b,
      (F t.val : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => u (x,t.val) := by
    filter_upwards [hshare] with t ht
    have he : F t.val = P.interior t := congrArg P
      (projIcc_of_mem hsb.le ⟨t.property.1.le,t.property.2.le⟩)
    rwa [he]
  have hs := (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff (P := fun t : ℝ =>
    (F t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => u (x,t))).mp hshare'
  have hs' := hs.filter_mono
    (PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Singular.initialTraceFilter_le_ae_restrict (a := s) (b := b))
  apply hh.congr'
  filter_upwards [hs'] with t ht
  apply eLpNorm_congr_ae
  filter_upwards [ht, hz] with x hx hz
  change F t x-F s x = u (x,t)-u0 x
  rw [hx,hz]

/-- Local prescribed paths all give the same initial trace on the source horizon. -/
private theorem initial_l2_trace_of_local_hpaths {n : ℕ} {D : Set (PParabolic.Space n)} {s T : ℝ}
    (hsT : s < T) (u : PParabolic.Space n × ℝ → ℝ) (u0 : PParabolic.Space n → ℝ)
    (hpaths : ∀ b : ℝ, s < b → b < T → ∃ P : PParabolic.FunctionSpaces.Evolution.HPath D s b,
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure s b,
        (P.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => u (x,t.val)) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime s b, t.val=s →
        (P t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] u0)) :
    Tendsto (fun t => eLpNorm (fun x => u (x,t)-u0 x) 2 (PParabolic.FunctionSpaces.spatialMeasure D))
      (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s T) (𝓝 0) := by
  let b := (s+T)/2
  have hsb : s < b := by dsimp only [b]; linarith only [hsT]
  have hbT : b < T := by dsimp only [b]; linarith only [hsT]
  obtain ⟨P,hP,hP0⟩ := hpaths b hsb hbT
  have hf : PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s T = PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s b := by
    rw [PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter, PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter,
      nhdsWithin_Ioo_eq_nhdsGT hsT, nhdsWithin_Ioo_eq_nhdsGT hsb]
  rw [hf]
  exact initial_l2_trace_of_hpath hsb P u u0 hP hP0
end Wiener.LocalEnergy.Weak.Trace

namespace Wiener.LocalEnergy.Degenerate
/-- The smooth interior windows increase as both endpoint collars shrink. -/
private theorem endpoint_window_mono {s t e d x : ℝ} (he : 0 < e) (hd : 0 < d)
    (hde : d ≤ e) (hx : x ∈ Ioo s t) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow s (t-2*e) e x ≤
      PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow s (t-2*d) d x := by
  have htop := div_le_div_of_nonneg_left (sub_nonneg.mpr hx.2.le) hd hde
  have hbottom := div_le_div_of_nonneg_left (sub_nonneg.mpr hx.1.le) hd hde
  have harg (a : ℝ) (ha : a ≠ 0) :
      1+(t-2*a-x)/a = (t-x)/a-1 ∧
      1+(s+a-x)/a = 2-(x-s)/a := by
    constructor <;> field_simp <;> ring
  dsimp only [PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow]
  rw [(harg e he.ne').1, (harg e he.ne').2,
    (harg d hd.ne').1, (harg d hd.ne').2]
  exact sub_le_sub (Real.smoothTransition.monotone (by linarith only [htop]))
    (Real.smoothTransition.monotone (by linarith only [hbottom]))

/-- Every original interior point eventually lies in the plateau of the windows. -/
private theorem endpoint_window_tendsto {s t x : ℝ} (hx : x ∈ Ioo s t)
    {e : ℕ → ℝ} (he : ∀ j, 0 < e j) (het : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun j => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow s (t-2*e j) (e j) x)
      atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [het.eventually (gt_mem_nhds (half_pos (sub_pos.mpr hx.1))),
    het.eventually (gt_mem_nhds (half_pos (sub_pos.mpr hx.2)))] with j hj0 hj1
  have htop : 1 ≤ 1+(t-2*e j-x)/e j := by
    apply le_add_of_nonneg_right
    apply div_nonneg _ (he j).le
    linarith only [hj1]
  have hbottom : 1+(s+e j-x)/e j ≤ 0 := by
    have hh : (s+e j-x)/e j ≤ -1 := (div_le_iff₀ (he j)).mpr (by linarith only [hj0])
    linarith only [hh]
  simp only [PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow,
    Real.smoothTransition.one_of_one_le htop,
    Real.smoothTransition.zero_of_nonpos hbottom, sub_zero]

/-- Monotone convergence retains the full extended gradient integral at open endpoints. -/
private theorem lintegral_endpoint_window_exhaustion {n : ℕ} (D : Set (PParabolic.Space n))
    (hD : MeasurableSet D) (s t : ℝ) (A : PParabolic.Space n × ℝ → ℝ)
    (hA : AEStronglyMeasurable A (volume.restrict (D ×ˢ Ioo s t)))
    (hA0 : ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo s t), 0 ≤ A z)
    {e : ℕ → ℝ} (he : ∀ j, 0 < e j) (hea : Antitone e)
    (het : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun j => ∫⁻ z in D ×ˢ Ioo s t,
      ENNReal.ofReal (A z*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow s (t-2*e j) (e j) z.2))
      atTop (𝓝 (∫⁻ z in D ×ˢ Ioo s t, ENNReal.ofReal (A z))) := by
  apply lintegral_tendsto_of_tendsto_of_monotone
  · intro j
    exact (hA.mul (((PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow_contDiff s (t-2*e j) (e j)).continuous.comp
      continuous_snd).aestronglyMeasurable)).aemeasurable.ennreal_ofReal
  · filter_upwards [hA0, ae_restrict_mem (hD.prod measurableSet_Ioo)] with z hz hzQ
    intro i j hij
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (endpoint_window_mono (he i) (he j) (hea hij) hzQ.2) hz)
  · filter_upwards [ae_restrict_mem (hD.prod measurableSet_Ioo)] with z hz
    have ht := (endpoint_window_tendsto hz.2 he het).const_mul (A z)
    simpa only [mul_one, Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht

/-- A finite boundary term and monotone bulk limits preserve the endpoint inequality. -/
private theorem endpoint_lintegral_of_integral_bounds {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : ℕ → α → ℝ} {A : α → ℝ≥0∞}
    (hf : ∀ j, Integrable (f j) μ) (hf0 : ∀ j, ∀ᵐ z ∂μ, 0 ≤ f j z)
    (hlim : Tendsto (fun j => ∫⁻ z, ENNReal.ofReal (f j z) ∂μ) atTop (𝓝 (∫⁻ z, A z ∂μ)))
    {d : ℕ → ℝ} {c0 c1 B : ℝ} (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1) (hB : 0 ≤ B)
    (hd : Tendsto d atTop (𝓝 (c0-c1)))
    (hbound : ∀ j, (∫ z, f j z ∂μ) ≤ d j+B) :
    ENNReal.ofReal c1+(∫⁻ z, A z ∂μ) ≤ ENNReal.ofReal c0+ENNReal.ofReal B := by
  have hi (j : ℕ) : ENNReal.ofReal c1+(∫⁻ z, ENNReal.ofReal (f j z) ∂μ) ≤
      ENNReal.ofReal (c1+d j+B) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hf j) (hf0 j),
      ← ENNReal.ofReal_add hc1 (integral_nonneg_of_ae (hf0 j))]
    apply ENNReal.ofReal_le_ofReal
    linarith only [hbound j]
  have hleft := (tendsto_const_nhds (x := ENNReal.ofReal c1)).add hlim
  have hright := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    ((hd.const_add c1).add_const B)
  have hh := le_of_tendsto_of_tendsto hleft hright (Eventually.of_forall hi)
  simpa only [show c1+(c0-c1)+B = c0+B by ring,
    ENNReal.ofReal_add hc0 hB] using hh
end Wiener.LocalEnergy.Degenerate

namespace Wiener.LocalEnergy.Degenerate
/-- A compact temporal support transports an actual integrable profile between source windows. -/
private theorem integrable_and_integral_of_time_support {n : ℕ} {D : Set (PParabolic.Space n)}
    (hD : MeasurableSet D) {s t a b : ℝ} (hI : Ioo a b ⊆ Ioo s t)
    (f : PParabolic.Space n × ℝ → ℝ) (hf : Integrable f (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b))
    (hs : ∀ z, z.2 ∉ Ioo a b → f z=0) :
    Integrable f (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t) ∧
      (∫ z, f z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t) =
      ∫ z, f z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b := by
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t
  have hrestrict : μ.restrict (D ×ˢ Ioo a b) = PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b :=
    PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_restrict_inner (Set.prod_mono_right hI)
  have hzero : ∀ᵐ z ∂μ, z ∉ D ×ˢ Ioo a b → f z=0 := by
    have hmem : ∀ᵐ z ∂μ, z ∈ D ×ˢ Ioo s t := by
      dsimp only [μ]
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact ae_restrict_mem (hD.prod measurableSet_Ioo)
    filter_upwards [hmem] with z hz hnot
    exact hs z (fun ht => hnot ⟨hz.1,ht⟩)
  have hfi : IntegrableOn f (D ×ˢ Ioo a b) μ := by
    change Integrable f (μ.restrict (D ×ˢ Ioo a b))
    rwa [hrestrict]
  refine ⟨hfi.integrable_of_ae_notMem_eq_zero hzero, ?_⟩
  rw [← hrestrict]
  exact (setIntegral_eq_integral_of_ae_compl_eq_zero hzero).symm

/-- The endpoint lower-truncation inequality on the literal open source interval.
The gradient integral is extended; the proof obtains it by monotone exhaustion. -/
private theorem exists_extended_negative_truncation_endpoint_constant (p : PParabolic.Exponent) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (U : Set (PParabolic.Space n × ℝ))
      (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p U u G →
      ∀ (D : Set (PParabolic.Space n)), IsOpen D → IsCompact (closure D) →
      ∀ s t : ℝ, s < t → closure D ×ˢ Ioo s t ⊆ U →
      (∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t, 0 ≤ u z) →
      ∀ (f : PParabolic.Space n → ℝ) (L : NNReal), ContDiff ℝ (⊤ : ℕ∞) f →
      HasCompactSupport f → tsupport f ⊆ D → LipschitzWith L f →
      (∀ x, 0 ≤ f x ∧ f x ≤ 1) → ∀ k : ℝ, 0 < k →
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice D u s 1 → PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice D u t (-1) →
      (∫⁻ x in D, ENNReal.ofReal ((f x)^p.val*(max (k-u (x,t)) 0)^2))+
        (∫⁻ z, ENNReal.ofReal ((f z.1)^p.val*‖if u z < k then -G z else 0‖^p.val)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t) ≤
      (∫⁻ x in D, ENNReal.ofReal ((f x)^p.val*(max (k-u (x,s)) 0)^2))+
        ENNReal.ofReal C*(∫⁻ z, ENNReal.ofReal
          ((max (k-u z) 0)^p.val*‖PParabolic.FunctionSpaces.smoothSpatialGradient f z.1‖^p.val)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t) := by
  obtain ⟨C,hC,hdistribution⟩ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_lower_truncation_gradient_distribution_constant p
  refine ⟨C,hC,?_⟩
  intro n U u G hu D hD hc s t hst hQ hnon f L hf hcf hsf hLf hf01 k hk hs ht
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t
  have hDf : volume D ≠ ∞ := (hc.isBounded.subset subset_closure).measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hDf
  let : IsFiniteMeasure (volume.restrict (Ioo s t)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo s t))))
  have hDU : D ×ˢ Ioo s t ⊆ U := (Set.prod_mono subset_closure subset_rfl).trans hQ
  have hum : AEStronglyMeasurable u μ := by
    have hh := hu.1.1.mono_measure (Measure.restrict_mono hDU le_rfl)
    simpa only [μ, PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod] using hh
  have hgm : AEStronglyMeasurable G μ := by
    have hh := hu.1.2.1.mono_measure (Measure.restrict_mono hDU le_rfl)
    simpa only [μ, PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod] using hh
  let F : ℝ → ℝ := fun a => ∫ x in D, (min k (max (k-u (x,a)) 0))^2*(f x)^p.val
  have hF : Integrable F (volume.restrict (Ioo s t)) :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.integrable_capped_quadratic_profile hDf hk.le p.pos.le u hum f hf.continuous hf01
  have hw : AEStronglyMeasurable (fun x => (f x)^p.val) (volume.restrict D) :=
    (hf.continuous.rpow_const (fun _ => Or.inr p.pos.le)).aestronglyMeasurable
  have hw01 : ∀ᵐ x ∂volume.restrict D, 0 ≤ (f x)^p.val ∧ (f x)^p.val ≤ 1 :=
    Eventually.of_forall fun x => ⟨Real.rpow_nonneg (hf01 x).1 _,
      Real.rpow_le_one (hf01 x).1 (hf01 x).2 p.pos.le⟩
  have humeas : AEStronglyMeasurable u (volume.restrict (D ×ˢ Ioo s t)) := by
    simpa only [μ, PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod] using hum
  have hnonreal : ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo s t), 0 ≤ u z := by
    simpa only [μ, PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod] using hnon
  have hright := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.capped_energy_right_trace_on_source D hD.measurableSet hDf hst hk.le u humeas hs _ hw hw01
  have hleft := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.capped_energy_left_trace_on_source D hD.measurableSet hDf hst hk.le u humeas ht _ hw hw01
  obtain ⟨hR,hL⟩ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.tendsto_source_endpoint_kernels hst F hF hright hleft
  let A : PParabolic.Space n × ℝ → ℝ := fun z =>
    (if u z < k then ‖G z‖^p.val else 0)*(f z.1)^p.val
  let S : PParabolic.Space n × ℝ → ℝ := fun z =>
    (max (k-u z) 0)^p.val*‖PParabolic.FunctionSpaces.smoothSpatialGradient f z.1‖^p.val
  have hA0 (z) : 0 ≤ A z := by
    dsimp only [A]
    exact mul_nonneg (by split_ifs <;> positivity) (Real.rpow_nonneg (hf01 z.1).1 _)
  have hAm : AEStronglyMeasurable A μ := by
    have hm : Measurable (fun q : ℝ × PParabolic.HilbertVec n => if q.1 < k then ‖q.2‖^p.val else 0) :=
      Measurable.ite (measurableSet_lt measurable_fst measurable_const)
        (measurable_snd.norm.pow_const _) measurable_const
    exact ((hm.comp_aemeasurable (hum.aemeasurable.prodMk hgm.aemeasurable)).mul
      (((hf.continuous.rpow_const (fun _ => Or.inr p.pos.le)).comp continuous_fst).aemeasurable)).aestronglyMeasurable
  have hSm : AEStronglyMeasurable S μ := by
    have hcdef : Continuous (fun a : ℝ => (max (k-a) 0)^p.val) :=
      ((continuous_const.sub continuous_id).max continuous_const).rpow_const (fun _ => Or.inr p.pos.le)
    exact (hcdef.comp_aestronglyMeasurable hum).mul
      (((PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient (hf.of_le (by simp))).norm.rpow_const
        (fun _ => Or.inr p.pos.le)).comp continuous_fst).aestronglyMeasurable
  have hS0 (z) : 0 ≤ S z := by dsimp only [S]; positivity
  have hgrad : Integrable (fun x => ‖PParabolic.FunctionSpaces.smoothSpatialGradient f x‖^p.val) (volume.restrict D) := by
    simpa only [p.q_toReal] using
      (PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p (D := D) hf hcf).integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
  have hSi : Integrable S μ := by
    have hdom : Integrable (fun z : PParabolic.Space n × ℝ => k^p.val*‖PParabolic.FunctionSpaces.smoothSpatialGradient f z.1‖^p.val) μ := by
      change Integrable (fun z : PParabolic.Space n × ℝ => k^p.val*‖PParabolic.FunctionSpaces.smoothSpatialGradient f z.1‖^p.val)
        ((volume.restrict D).prod (volume.restrict (Ioo s t)))
      have htime1 : Integrable (fun _a : ℝ => (1:ℝ)) (volume.restrict (Ioo s t)) := integrable_const 1
      convert (hgrad.const_mul (k^p.val)).mul_prod htime1 using 1
      funext z
      exact (mul_one _).symm
    apply hdom.mono' hSm
    filter_upwards [hnon] with z hz
    rw [Real.norm_of_nonneg (hS0 z)]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (le_max_right _ _)
      (max_le (by linarith only [hz]) hk.le) p.pos.le) (Real.rpow_nonneg (norm_nonneg _) _)
  let e : ℕ → ℝ := fun j => ((t-s)/16)*(((j+1:ℕ):ℝ))⁻¹
  have he (j) : 0 < e j := mul_pos (div_pos (sub_pos.mpr hst) (by norm_num)) (inv_pos.mpr (by positivity))
  have hea : Antitone e := by
    intro i j hij
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hij 1)) (div_pos (sub_pos.mpr hst) (by norm_num)).le
  have het : Tendsto e atTop (𝓝 0) := by
    have hh := (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).const_mul ((t-s)/16)
    simpa only [mul_zero, Function.comp_def] using hh
  have hegap (j) : 4*e j < t-s := by
    have hle : e j ≤ (t-s)/16 := by
      have hi : (((j+1:ℕ):ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le j))
      exact (mul_le_mul_of_nonneg_left hi (by positivity)).trans_eq (mul_one _)
    linarith only [hle,hst]
  let θ : ℕ → ℝ → ℝ := fun j => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow s (t-2*e j) (e j)
  have hθ01 (j) : ∀ a, 0 ≤ θ j a ∧ θ j a ≤ 1 :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow_unit_interval (a := s) (τ := t-2*e j)
      (he j) (by linarith only [hegap j,he j])
  have hAi (j) : Integrable (fun z => A z*θ j z.2) μ ∧
      (∫ z, A z*θ j z.2 ∂μ) ≤
        (∫ a in Ioo s t, F a*deriv (θ j) a)+C*(∫ z, S z ∂μ) := by
    let a := s+e j/2
    let b := t-e j/2
    let c := t-3*e j/4
    have hab : a < b := by dsimp only [a,b]; linarith only [he j,hegap j]
    have hcb : c < b := by dsimp only [c,b]; linarith only [he j]
    have hQab : closure D ×ˢ Icc a b ⊆ U := by
      intro z hz
      apply hQ ⟨hz.1, ?_⟩
      dsimp only [a,b] at hz
      constructor <;> linarith only [hz.2.1,hz.2.2,he j]
    have hI : Ioo a b ⊆ Ioo s t := by
      intro v hv
      dsimp only [a,b] at hv
      constructor <;> linarith only [hv.1,hv.2,he j]
    have hθ : ContDiff ℝ 1 (θ j) :=
      (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow_contDiff s (t-2*e j) (e j)).of_le (by simp)
    have hsθ : tsupport (θ j) ⊆ Icc (s+e j) (t-e j) := by
      simpa only [show t-2*e j+e j=t-e j by ring] using
        PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow_support (a := s) (τ := t-2*e j)
          (he j) (by linarith only [hegap j,he j])
    have hsθc : tsupport (θ j) ⊆ Ioo a c := by
      intro v hv
      have hh := hsθ hv
      dsimp only [a,c]
      constructor <;> linarith only [hh.1,hh.2,he j]
    have hsθb : tsupport (θ j) ⊆ Ioo a b :=
      hsθc.trans (Ioo_subset_Ioo le_rfl hcb.le)
    have hcθ : HasCompactSupport (θ j) :=
      isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hsθ
    have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b ≤ μ :=
      Measure.prod_mono le_rfl (Measure.restrict_mono hI le_rfl)
    obtain ⟨hA,hP,hS,hsign⟩ := hdistribution n U u G hu D hD hc a b c hab hcb hQab
      (hnon.filter_mono (ae_mono hμ)) f L hf hcf hsf hLf hf01
      (θ j) hθ hcθ hsθc (hθ01 j) k hk
    obtain ⟨hAi,hAeq⟩ := integrable_and_integral_of_time_support hD.measurableSet hI
      (fun z => A z*θ j z.2) hA (fun z hz => by
        rw [image_eq_zero_of_notMem_tsupport (fun hh => hz (hsθb hh)),mul_zero])
    let P : PParabolic.Space n × ℝ → ℝ := fun z => (max (k-u z) 0)^2*(f z.1)^p.val*deriv (θ j) z.2
    obtain ⟨hPi,hPeq⟩ := integrable_and_integral_of_time_support hD.measurableSet hI P hP
      (fun z hz => by dsimp only [P]; rw [deriv_of_notMem_tsupport (fun hh => hz (hsθb hh)),mul_zero])
    obtain ⟨hSji,hSjeq⟩ := integrable_and_integral_of_time_support hD.measurableSet hI
      (fun z => S z*θ j z.2) hS (fun z hz => by
        rw [image_eq_zero_of_notMem_tsupport (fun hh => hz (hsθb hh)),mul_zero])
    have hPcap : P =ᵐ[μ] (fun z => (min k (max (k-u z) 0))^2*(f z.1)^p.val*deriv (θ j) z.2) := by
      filter_upwards [hnon] with z hz
      rw [min_eq_right (max_le (by linarith only [hz]) hk.le)]
    have hPc := hPi.congr hPcap
    have hPF : (∫ z, P z ∂μ) = ∫ a in Ioo s t, F a*deriv (θ j) a := by
      rw [integral_congr_ae hPcap]
      change (∫ z, (min k (max (k-u z) 0))^2*(f z.1)^p.val*deriv (θ j) z.2
        ∂(volume.restrict D).prod (volume.restrict (Ioo s t))) = _
      rw [integral_prod_symm _ hPc]
      simp_rw [integral_mul_const]
      rfl
    have hSbound : (∫ z, S z*θ j z.2 ∂μ) ≤ ∫ z, S z ∂μ :=
      integral_mono_ae hSji hSi (Eventually.of_forall fun z =>
        mul_le_of_le_one_right (hS0 z) (hθ01 j z.2).2)
    refine ⟨hAi, ?_⟩
    rw [← hAeq, ← hPeq, ← hSjeq, hPF] at hsign
    exact hsign.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hSbound hC.le))
  have het' : Tendsto e atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨het, Eventually.of_forall he⟩
  have hd : Tendsto (fun j => ∫ a in Ioo s t, F a*deriv (θ j) a) atTop (𝓝 (F s-F t)) := by
    have hh := (hR.sub hL).comp het'
    convert hh using 1
    funext j
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.integral_cappedEnergyTimeWindow_deriv (he j) hF).2.2
  have hAm' : AEStronglyMeasurable A (volume.restrict (D ×ˢ Ioo s t)) := by
    simpa only [μ, PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod] using hAm
  have hAlim := lintegral_endpoint_window_exhaustion D hD.measurableSet s t A hAm'
    (Eventually.of_forall hA0) he hea het
  have hAlim' : Tendsto (fun j => ∫⁻ z, ENNReal.ofReal (A z*θ j z.2) ∂μ)
      atTop (𝓝 (∫⁻ z, ENNReal.ofReal (A z) ∂μ)) := by
    simpa only [μ, PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod] using hAlim
  have hFs0 : 0 ≤ F s := integral_nonneg (fun x => mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hf01 x).1 _))
  have hFt0 : 0 ≤ F t := integral_nonneg (fun x => mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hf01 x).1 _))
  have hB0 : 0 ≤ C*(∫ z, S z ∂μ) := mul_nonneg hC.le (integral_nonneg hS0)
  have hfinal := endpoint_lintegral_of_integral_bounds (fun j => (hAi j).1)
    (fun j => Eventually.of_forall fun z => mul_nonneg (hA0 z) (hθ01 j z.2).1)
    hAlim' hFs0 hFt0 hB0 hd (fun j => (hAi j).2)
  have hendpoint (a : ℝ) (hm : MemLp (fun x => u (x,a)) 2 (volume.restrict D))
      (hn : ∀ᵐ x ∂volume.restrict D, 0 ≤ u (x,a)) :
      ENNReal.ofReal (F a) = ∫⁻ x in D, ENNReal.ofReal ((f x)^p.val*(max (k-u (x,a)) 0)^2) := by
    have hcapm : AEStronglyMeasurable (fun x => (min k (max (k-u (x,a)) 0))^2*(f x)^p.val)
        (volume.restrict D) :=
      ((PParabolic.Regularity.Internal.LocalEnergy.Degenerate.capped_quadratic_deficit_lipschitz hk.le).continuous.comp_aestronglyMeasurable hm.aestronglyMeasurable).mul hw
    have hcapI : Integrable (fun x => (min k (max (k-u (x,a)) 0))^2*(f x)^p.val)
        (volume.restrict D) := by
      apply (integrable_const (k^2)).mono' hcapm
      filter_upwards [hw01] with x hx
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hx.1)]
      exact (mul_le_of_le_one_right (sq_nonneg _) hx.2).trans
        (pow_le_pow_left₀ (le_min hk.le (le_max_right _ _)) (min_le_left _ _) 2)
    rw [ofReal_integral_eq_lintegral_ofReal hcapI
      (Eventually.of_forall fun x => mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hf01 x).1 _))]
    apply lintegral_congr_ae
    filter_upwards [hn] with x hx
    rw [min_eq_right (max_le (by linarith only [hx]) hk.le),mul_comm]
  rw [hendpoint s hs.1 (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.nonneg_right_l2_slice D s t hst u hnonreal hs.1
      (by simpa only [zero_add,one_mul] using hs.2)),
    hendpoint t ht.1 (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.nonneg_left_l2_slice D s t hst u hnonreal ht.1
      (by simpa only [neg_one_mul, sub_eq_add_neg] using ht.2)),
    ENNReal.ofReal_mul hC.le, ofReal_integral_eq_lintegral_ofReal hSi (Eventually.of_forall hS0)] at hfinal
  convert hfinal using 1
  congr 1
  apply lintegral_congr
  intro z
  dsimp only [A]
  by_cases hz : u z < k
  · simp only [if_pos hz,norm_neg,mul_comm]
  · simp only [if_neg hz,norm_zero,Real.zero_rpow p.pos.ne',zero_mul,mul_zero]
end Wiener.LocalEnergy.Degenerate

namespace Wiener.LocalEnergy.Weak.Raw
/-- A change of the raw representative on a global null set preserves the literal source. -/
private theorem IsWeakSupersolutionOn.congr_ae_global {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u v : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.IsWeakSupersolutionWith p U u G) (heq : u =ᵐ[volume] v) :
    PParabolic.IsWeakSupersolutionWith p U v G := by
  have hUeq := heq.filter_mono (ae_mono (Measure.restrict_le_self : volume.restrict U ≤ volume))
  refine ⟨⟨hu.1.1.congr hUeq, hu.1.2.1, ?_⟩, ?_⟩
  · intro D hD hc a b hab hQ
    apply (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := (hu.1.2.2 D hD hc a b hab hQ)) _ EventuallyEq.rfl)
    apply heq.filter_mono
    apply ae_mono
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact Measure.restrict_le_self
  · intro φ hφ
    apply (hu.2 φ hφ).trans_eq
    apply integral_congr_ae
    filter_upwards [hUeq] with z hz
    simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, hz]
end Wiener.LocalEnergy.Weak.Raw

namespace Wiener.LocalEnergy.Weak.Trace
open Wiener.Evolution
/-- A null real-time slice is null for full space-time volume. -/
private theorem ae_spacetime_time_ne {n : ℕ} (a : ℝ) :
    ∀ᵐ z : PParabolic.Space n × ℝ ∂volume, z.2 ≠ a := by
  have htime : ∀ᵐ t : ℝ ∂volume, t ≠ a := by
    simp only [ae_iff,not_not]
    exact measure_singleton a
  have hh : ∀ᵐ z ∂(volume : Measure (PParabolic.Space n)).prod (volume : Measure ℝ), z.2 ≠ a :=
    Measure.quasiMeasurePreserving_snd.ae htime
  simpa only [Measure.volume_eq_prod] using hh

/-- The actual initial value of an H path is a right L2 Lebesgue slice. -/
private theorem initial_l2_lebesgue_slice_of_hpath {n : ℕ} {D : Set (PParabolic.Space n)} {s b : ℝ}
    (hsb : s < b) (P : PParabolic.FunctionSpaces.Evolution.HPath D s b) (u : PParabolic.Space n × ℝ → ℝ)
    (hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure s b,
      (P.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => u (x,t.val))
    (hzero : (fun x => u (x,s)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (P (PParabolic.FunctionSpaces.Evolution.initialTime hsb) : PParabolic.Space n → ℝ)) :
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice D u s 1 := by
  have hinit : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime s b, t.val=s →
      (P t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => u (x,s) := by
    intro t ht
    have he : t = PParabolic.FunctionSpaces.Evolution.initialTime hsb := Subtype.ext ht
    rw [he]
    exact hzero.symm
  have htr := initial_l2_trace_of_hpath hsb P u (fun x => u (x,s)) hshare hinit
  have htime := PParabolic.Regularity.Internal.LocalEnergy.Scaling.tendsto_affineTime_initialTrace_horizon s (τ := 1) (T := b-s) zero_lt_one
  have htime' : Tendsto (fun a : ℝ => s+a) (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter 0 (b-s))
      (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s b) := by
    have hfun : PParabolic.Equation.LocalEnergy.Scaling.affineTime s 1 = fun a : ℝ => s+a := by
      funext a
      simp only [PParabolic.Equation.LocalEnergy.Scaling.affineTime,one_mul]
    rw [hfun] at htime
    simpa only [one_mul,add_sub_cancel] using htime
  have htr' := htr.comp htime'
  refine ⟨(Lp.memLp (P (PParabolic.FunctionSpaces.Evolution.initialTime hsb))).ae_eq hzero.symm, ?_⟩
  simpa only [one_mul,Function.comp_apply] using
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.right_average_of_essential_initial_trace (sub_pos.mpr hsb) _ htr'

/-- The actual terminal value of an H path is a left L2 Lebesgue slice. -/
private theorem terminal_l2_lebesgue_slice_of_hpath {n : ℕ} {D : Set (PParabolic.Space n)} {s b : ℝ}
    (hsb : s < b) (P : PParabolic.FunctionSpaces.Evolution.HPath D s b) (u : PParabolic.Space n × ℝ → ℝ)
    (hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure s b,
      (P.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => u (x,t.val))
    (htop : (fun x => u (x,b)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (P (PParabolic.FunctionSpaces.Evolution.terminalTime hsb) : PParabolic.Space n → ℝ)) :
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice D u b (-1) := by
  let F : ℝ → PParabolic.FunctionSpaces.ValueLp D := IccExtend hsb.le P
  have hF : Continuous F := P.continuous.Icc_extend'
  have htopF : F b = P (PParabolic.FunctionSpaces.Evolution.terminalTime hsb) := congrArg P
    (projIcc_of_mem hsb.le ⟨hsb.le,le_rfl⟩)
  have hcont : Continuous (fun a : ℝ => F (b-a)) := hF.comp (continuous_const.sub continuous_id)
  have ht : Tendsto (fun a : ℝ => F (b-a)) (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter 0 (b-s))
      (𝓝 (P (PParabolic.FunctionSpaces.Evolution.terminalTime hsb))) := by
    simpa only [sub_zero, htopF] using hcont.continuousAt.tendsto.mono_left
      ((PParabolic.Equation.Internal.LocalEnergy.Weak.initialTraceFilter_le_nhdsWithin 0 (b-s)).trans nhdsWithin_le_nhds)
  have hh := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'
    (fun a : ℝ => F (b-a)) (P (PParabolic.FunctionSpaces.Evolution.terminalTime hsb))).mp ht
  have hshareF : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure s b,
      (F t.val : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => u (x,t.val) := by
    filter_upwards [hshare] with t ht
    have he : F t.val = P.interior t := congrArg P
      (projIcc_of_mem hsb.le ⟨t.property.1.le,t.property.2.le⟩)
    rwa [he]
  have hreal := (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff (P := fun t : ℝ =>
    (F t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => u (x,t))).mp hshareF
  have hreflect := (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measurePreserving_left_collar s b).quasiMeasurePreserving.ae hreal
  have hsec := hreflect.filter_mono
    (PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Singular.initialTraceFilter_le_ae_restrict (a := 0) (b := b-s))
  have htrace : Tendsto (fun a : ℝ => eLpNorm (fun x => u (x,b-a)-u (x,b)) 2 (PParabolic.FunctionSpaces.spatialMeasure D))
      (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter 0 (b-s)) (𝓝 0) := by
    apply hh.congr'
    filter_upwards [hsec] with a ha
    apply eLpNorm_congr_ae
    filter_upwards [ha,htop] with x hx htopx
    change F (b-a) x-P (PParabolic.FunctionSpaces.Evolution.terminalTime hsb) x = u (x,b-a)-u (x,b)
    rw [hx,htopx]
  refine ⟨(Lp.memLp (P (PParabolic.FunctionSpaces.Evolution.terminalTime hsb))).ae_eq htop.symm, ?_⟩
  simpa only [neg_one_mul,sub_eq_add_neg] using
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.right_average_of_essential_initial_trace (sub_pos.mpr hsb) _ htrace
end Wiener.LocalEnergy.Weak.Trace

namespace Wiener.LocalEnergy.Degenerate
open Wiener.Evolution
/-- The open-source endpoint estimate for every supplied path and each positive closed subwindow. -/
private theorem exists_hpath_negative_truncation_endpoint_constant (p : PParabolic.Exponent) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (U : Set (PParabolic.Space n × ℝ))
      (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p U u G →
      ∀ (D : Set (PParabolic.Space n)), IsOpen D → IsCompact (closure D) →
      ∀ s b : ℝ, s < b → closure D ×ˢ Ioo s b ⊆ U →
      (∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s b, 0 ≤ u z) →
      ∀ (P : PParabolic.FunctionSpaces.Evolution.HPath D s b) (u0 : PParabolic.Space n → ℝ),
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure s b,
        (P.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => u (x,t.val)) →
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime s b, t.val=s → (P t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] u0) →
      ∀ (f : PParabolic.Space n → ℝ) (L : NNReal), ContDiff ℝ (⊤ : ℕ∞) f →
      HasCompactSupport f → tsupport f ⊆ D → LipschitzWith L f →
      (∀ x, 0 ≤ f x ∧ f x ≤ 1) → ∀ k : ℝ, 0 < k →
      ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime s b, s < t.val →
      (∫⁻ x in D, ENNReal.ofReal ((f x)^p.val*(max (k-P t x) 0)^2))+
        (∫⁻ z, ENNReal.ofReal ((f z.1)^p.val*‖if u z < k then -G z else 0‖^p.val)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t.val) ≤
      (∫⁻ x in D, ENNReal.ofReal ((f x)^p.val*(max (k-u0 x) 0)^2))+
        ENNReal.ofReal C*(∫⁻ z, ENNReal.ofReal
          ((max (k-u z) 0)^p.val*‖PParabolic.FunctionSpaces.smoothSpatialGradient f z.1‖^p.val)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t.val) := by
  obtain ⟨C,hC,hendpoint⟩ := exists_extended_negative_truncation_endpoint_constant p
  refine ⟨C,hC,?_⟩
  intro n U u G hu D hD hc s b hsb hQ hnon P u0 hshare hzero f L hf hcf hsf hLf hf01 k hk t hst
  let Q : PParabolic.FunctionSpaces.Evolution.HPath D s t.val := PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath P le_rfl t.property.2
  have hshareQ : ∀ᵐ a ∂PParabolic.FunctionSpaces.Evolution.timeMeasure s t.val,
      (Q.interior a : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => u (x,a.val) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.quasiMeasurePreserving_timeWindowInclusion le_rfl t.property.2).ae hshare
  have hQzero : (Q (PParabolic.FunctionSpaces.Evolution.initialTime hst) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] u0 :=
    hzero _ rfl
  have hQtop : Q (PParabolic.FunctionSpaces.Evolution.terminalTime hst) = P t := congrArg P (Subtype.ext rfl)
  let v : PParabolic.Space n × ℝ → ℝ := fun z =>
    if z.2=s then u0 z.1 else if z.2=t.val then P t z.1 else u z
  have hae : u =ᵐ[volume] v := by
    filter_upwards [Weak.Trace.ae_spacetime_time_ne (n := n) s,
      Weak.Trace.ae_spacetime_time_ne (n := n) t.val] with z hz0 hz1
    simp only [v,if_neg hz0,if_neg hz1]
  have hvraw := (Wiener.LocalEnergy.Weak.Raw.IsWeakSupersolutionOn.congr_ae_global (hu := hu) hae)
  have hshareV : ∀ᵐ a ∂PParabolic.FunctionSpaces.Evolution.timeMeasure s t.val,
      (Q.interior a : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => v (x,a.val) := by
    filter_upwards [hshareQ] with a ha
    simpa only [v,if_neg a.property.1.ne',if_neg a.property.2.ne] using ha
  have hvzero (x) : v (x,s)=u0 x := if_pos rfl
  have hvtop (x) : v (x,t.val)=P t x := by
    dsimp only [v]
    rw [if_neg hst.ne',if_pos rfl]
  have hvbottom : (fun x => v (x,s)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (Q (PParabolic.FunctionSpaces.Evolution.initialTime hst) : PParabolic.Space n → ℝ) := by
    simpa only [hvzero] using hQzero.symm
  have hvterminal : (fun x => v (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (Q (PParabolic.FunctionSpaces.Evolution.terminalTime hst) : PParabolic.Space n → ℝ) := by
    rw [hQtop]
    exact Eventually.of_forall hvtop
  have hvs := Weak.Trace.initial_l2_lebesgue_slice_of_hpath hst Q v hshareV hvbottom
  have hvt := Weak.Trace.terminal_l2_lebesgue_slice_of_hpath hst Q v hshareV hvterminal
  have hI : Ioo s t.val ⊆ Ioo s b := Ioo_subset_Ioo le_rfl t.property.2
  have hQst : closure D ×ˢ Ioo s t.val ⊆ U := (Set.prod_mono_right hI).trans hQ
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t.val ≤ PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s b :=
    Measure.prod_mono le_rfl (Measure.restrict_mono hI le_rfl)
  have hae' : u =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t.val] v := by
    apply hae.filter_mono
    apply ae_mono
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
    exact Measure.restrict_le_self
  have hvnon : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t.val, 0 ≤ v z := by
    filter_upwards [hnon.filter_mono (ae_mono hμ),hae'] with z hz he
    rwa [← he]
  have he := hendpoint n U v G hvraw D hD hc s t.val hst hQst hvnon
    f L hf hcf hsf hLf hf01 k hk hvs hvt
  simp only [hvzero,hvtop] at he
  convert he using 1
  · congr 1
    apply lintegral_congr_ae
    filter_upwards [hae'] with z hz
    rw [hz]
  · congr 2
    apply lintegral_congr_ae
    filter_upwards [hae'] with z hz
    rw [hz]
end Wiener.LocalEnergy.Degenerate

namespace Wiener.LocalEnergy.Degenerate
/-- Positive-level persistence needs the source only through its actual horizon. -/
private theorem exists_local_horizon_positive_level_persistence_constant (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r k gamma s H : ℝ) (y : PParabolic.Space n),
      0 < r → 0 < k → 0 < gamma → gamma ≤ 1 →
      ∀ (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ)
        (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n), IsOpen U →
      (PParabolic.FunctionSpaces.quantitativePhysicalBall y (2*r) ×ˢ Ioo s H) ⊆ U →
      PParabolic.IsWeakSupersolutionWith p U u G →
      (∀ᵐ z ∂volume.restrict U, 0 ≤ u z) →
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r/2)) u s 1 →
      ENNReal.ofReal gamma * volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y r) ≤
        volume {x | x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall y r ∧ k < u (x,s)} →
      ∀ tau : ℝ, tau ∈ Ioo s (s+k^(2-p.val)*gamma^(p.val+1)*r^p.val/C) →
      tau < H → PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r/2)) u tau (-1) →
      ENNReal.ofReal (gamma/8) * volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y r) ≤
        volume {x | x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall y r ∧ gamma*k/8 < u (x,tau)} := by
  have hppos : 0 < p.val := lt_trans (by norm_num : (0:ℝ) < 2) hp
  have hendpoint :
    ∃ C : ℝ, 0 < C ∧ ∀ (r k gamma s H : ℝ) (y : PParabolic.Space n),
      0 < r → 0 < k → 0 < gamma → gamma ≤ 1 →
      ∀ (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ)
        (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n), IsOpen U →
      (PParabolic.FunctionSpaces.quantitativePhysicalBall y (2*r) ×ˢ Ioo s H) ⊆ U →
      PParabolic.IsWeakSupersolutionWith p U u G →
      (∀ᵐ z ∂volume.restrict U, 0 ≤ u z) →
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r/2)) u s 1 →
      ENNReal.ofReal gamma * volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y r) ≤
        volume {x | x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall y r ∧ k < u (x,s)} →
      ∀ tau : ℝ, tau ∈ Ioo s (s+k^(2-p.val)*gamma^(p.val+1)*r^p.val/C) →
      tau < H → PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r/2)) u tau (-1) →
      (∫ x in PParabolic.FunctionSpaces.quantitativePhysicalBall y r, (max (k-u (x,tau)) 0)^2) ≤
        (1-gamma/2)*k^2*(volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y r)).toReal := by
    have hcomparison :
      ∃ A : ℝ, 0 < A ∧ ∀ (r k gamma s H : ℝ) (y : PParabolic.Space n),
        0 < r → 0 < k → 0 < gamma → gamma ≤ 1 →
        ∀ (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ)
          (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n), IsOpen U →
        (PParabolic.FunctionSpaces.quantitativePhysicalBall y (2*r) ×ˢ
          Ioo s H) ⊆ U →
        PParabolic.IsWeakSupersolutionWith p U u G →
        (∀ᵐ z ∂volume.restrict U, 0 ≤ u z) →
        PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r/2)) u s 1 →
        ∀ tau : ℝ, tau ∈ Ioo s (s+k^(2-p.val)*gamma^(p.val+1)*r^p.val/(4*A*(5*(n : ℝ))^p.val)) →
        tau < H → PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r/2)) u tau (-1) →
        (∫ x in PParabolic.FunctionSpaces.quantitativePhysicalBall y r, (max (k-u (x,tau)) 0)^2) ≤
          (∫ x in PParabolic.FunctionSpaces.quantitativePhysicalBall y ((1+gamma/(5*(n : ℝ)))*r), (max (k-u (x,s)) 0)^2) +
            A*k^p.val*(tau-s)/((gamma/(5*(n : ℝ)))*r)^p.val*
              (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y r)).toReal := by
      obtain ⟨Ctest,hCtest,henergy⟩ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_negative_truncation_endpoint_constant p
      obtain ⟨K,hK,hcutoff⟩ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_positive_level_spatial_cutoff n
      let A := (Ctest+1)*(K+1)^p.val*((2 : ℝ)^n+1)
      have hA : 0 < A := by dsimp only [A]; positivity
      refine ⟨A,hA,?_⟩
      intro r k gamma s H y hr hk hg hg1 U u G _hU hcover hu hnon hs tau ht htH hgood
      let D := PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r/2)
      let eps := gamma/(5*(n : ℝ))
      let R := (1+eps)*r
      have hnR : (2:ℝ) ≤ n := by exact_mod_cast hn
      have hn0 : 0 < 5*(n : ℝ) := by linarith only [hnR]
      have heps : 0 < eps := div_pos hg hn0
      have heps_small : eps < 1/2 := by
        apply (div_lt_iff₀ hn0).mpr
        linarith only [hg1,hnR]
      have hR : r < R := by dsimp only [R]; nlinarith only [heps,hr]
      have hRD : R < 3*r/2 := by dsimp only [R]; nlinarith only [heps_small,hr]
      have hBsub : PParabolic.FunctionSpaces.quantitativePhysicalBall y r ⊆ D := by
        intro x hx
        exact (show PParabolic.spatialLength (x-y) < r from hx).trans (by linarith only [hr])
      have hRsub : PParabolic.FunctionSpaces.quantitativePhysicalBall y R ⊆ D := by
        intro x hx
        exact (show PParabolic.spatialLength (x-y) < R from hx).trans hRD
      have hcl : closure D ⊆ PParabolic.FunctionSpaces.quantitativePhysicalBall y (2*r) := by
        have hlen : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength (x-y)) := by
          simp only [PParabolic.Analysis.spatialLength_eq_norm]
          exact ((PParabolic.HilbertVec.ofVecL n).continuous.comp (continuous_id.sub continuous_const)).norm
        have hclosed : closure D ⊆ {x | PParabolic.spatialLength (x-y) ≤ 3*r/2} :=
          closure_minimal (fun _ hx => (show PParabolic.spatialLength (_-y) < 3*r/2 from hx).le)
            (isClosed_le hlen continuous_const)
        exact fun x hx => (hclosed hx).trans_lt (by linarith only [hr] : 3*r/2 < 2*r)
      have hQ : closure D ×ˢ Ioo s tau ⊆ U :=
        (Set.prod_mono hcl (Ioo_subset_Ioo le_rfl htH.le)).trans hcover
      have hDU : D ×ˢ Ioo s tau ⊆ U := (Set.prod_mono subset_closure subset_rfl).trans hQ
      have hnsource : ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo s tau), 0 ≤ u z :=
        hnon.filter_mono (ae_mono (Measure.restrict_mono hDU le_rfl))
      have hnon' : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s tau, 0 ≤ u z := by
        simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod] using hnsource
      obtain ⟨f,L,hf,_hcf,hL,hf01,hfone,hsf,hgrad⟩ := hcutoff y r R hr hR
      have hB : 0 ≤ K/(R-r) := div_nonneg hK.le (sub_pos.mpr hR).le
      have hcompact : IsCompact (closure D) :=
        (PParabolic.FunctionSpaces.Internal.isBounded_quantitativePhysicalBall y (3*r/2)).isCompact_closure
      have henergy' := henergy n U u G hu D (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall y (3*r/2))
        hcompact s tau ht.1 hQ hnon' f L hf hL hf01 (hsf.trans hRsub)
          (K/(R-r)) hB hgrad k hk hs hgood
      have hDf : volume D ≠ ∞ := (PParabolic.FunctionSpaces.Internal.isBounded_quantitativePhysicalBall y (3*r/2)).measure_lt_top.ne
      let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hDf
      have hcS := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.integrable_capped_quadratic (volume.restrict D) hk.le (fun x => u (x,s)) hs.1.aestronglyMeasurable
      have hcT := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.integrable_capped_quadratic (volume.restrict D) hk.le (fun x => u (x,tau)) hgood.1.aestronglyMeasurable
      have hfzero : ∀ x ∉ PParabolic.FunctionSpaces.quantitativePhysicalBall y R, f x = 0 := by
        intro x hx
        exact image_eq_zero_of_notMem_tsupport (fun ht => hx (hsf ht))
      have hsandT := (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cutoff_energy_sandwich (volume.restrict D)
        (PParabolic.FunctionSpaces.quantitativePhysicalBall y r) (PParabolic.FunctionSpaces.quantitativePhysicalBall y R)
        (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall y r).measurableSet
        (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall y R).measurableSet
        (fun x => (min k (max (k-u (x,tau)) 0))^2) f hppos hcT
        (Eventually.of_forall fun _ => sq_nonneg _) hf.continuous.aestronglyMeasurable hf01 hfone hfzero).1
      have hsandS := (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cutoff_energy_sandwich (volume.restrict D)
        (PParabolic.FunctionSpaces.quantitativePhysicalBall y r) (PParabolic.FunctionSpaces.quantitativePhysicalBall y R)
        (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall y r).measurableSet
        (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall y R).measurableSet
        (fun x => (min k (max (k-u (x,s)) 0))^2) f p.pos hcS
        (Eventually.of_forall fun _ => sq_nonneg _) hf.continuous.aestronglyMeasurable hf01 hfone hfzero).2
      rw [Measure.restrict_restrict (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall y r).measurableSet,
        inter_eq_left.mpr hBsub] at hsandT
      rw [Measure.restrict_restrict (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall y R).measurableSet,
        inter_eq_left.mpr hRsub] at hsandS
      have hrightOrder : ∀ᵐ x ∂volume.restrict D, 0 ≤ u (x,s) := by
        apply PParabolic.Regularity.Internal.LocalEnergy.Degenerate.nonneg_right_l2_slice D s tau ht.1 u hnsource hs.1
        simpa only [one_mul] using hs.2
      have hleftOrder : ∀ᵐ x ∂volume.restrict D, 0 ≤ u (x,tau) := by
        apply PParabolic.Regularity.Internal.LocalEnergy.Degenerate.nonneg_left_l2_slice D s tau ht.1 u hnsource hgood.1
        simpa only [neg_one_mul,← sub_eq_add_neg] using hgood.2
      have htermEq : (∫ x in PParabolic.FunctionSpaces.quantitativePhysicalBall y r, (min k (max (k-u (x,tau)) 0))^2) =
          ∫ x in PParabolic.FunctionSpaces.quantitativePhysicalBall y r, (max (k-u (x,tau)) 0)^2 := by
        apply integral_congr_ae
        filter_upwards [hleftOrder.filter_mono (ae_mono (Measure.restrict_mono hBsub le_rfl))] with x hx
        rw [min_eq_right (max_le (by linarith only [hx]) hk.le)]
      have hbotEq : (∫ x in PParabolic.FunctionSpaces.quantitativePhysicalBall y R, (min k (max (k-u (x,s)) 0))^2) =
          ∫ x in PParabolic.FunctionSpaces.quantitativePhysicalBall y R, (max (k-u (x,s)) 0)^2 := by
        apply integral_congr_ae
        filter_upwards [hrightOrder.filter_mono (ae_mono (Measure.restrict_mono hRsub le_rfl))] with x hx
        rw [min_eq_right (max_le (by linarith only [hx]) hk.le)]
      rw [htermEq] at hsandT
      rw [hbotEq] at hsandS
      have hcompare : (∫ x in PParabolic.FunctionSpaces.quantitativePhysicalBall y r, (max (k-u (x,tau)) 0)^2) ≤
          (∫ x in PParabolic.FunctionSpaces.quantitativePhysicalBall y R, (max (k-u (x,s)) 0)^2)+
            Ctest*k^p.val*(K/(R-r))^p.val*(volume D).toReal*(tau-s) := by
        linarith only [hsandT,hsandS,henergy']
      have herror : Ctest*k^p.val*(K/(R-r))^p.val*(volume D).toReal*(tau-s) ≤
          A*k^p.val*(tau-s)/(eps*r)^p.val*(volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y r)).toReal := by
        have hd : R-r = eps*r := by dsimp only [R]; ring
        have hVol : (volume D).toReal ≤ (2:ℝ)^n*(volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y r)).toReal := by
          calc
            _ ≤ (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y (2*r))).toReal := ENNReal.toReal_mono
              (PParabolic.FunctionSpaces.Internal.isBounded_quantitativePhysicalBall y (2*r)).measure_lt_top.ne
                (measure_mono (subset_closure.trans hcl))
            _ = _ := by
              rw [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.volume_physical_ball_homothety y r (2:ℝ) (by norm_num),ENNReal.toReal_mul,
                ENNReal.toReal_ofReal (pow_nonneg (by norm_num) n)]
        have hcoeff : Ctest*K^p.val*(2:ℝ)^n ≤ A := by
          apply mul_le_mul
          · exact mul_le_mul (le_add_of_nonneg_right zero_le_one)
              (Real.rpow_le_rpow hK.le (le_add_of_nonneg_right zero_le_one) p.pos.le)
                (Real.rpow_nonneg hK.le _) (by linarith only [hCtest])
          · exact le_add_of_nonneg_right zero_le_one
          · exact pow_nonneg (by norm_num) n
          · exact mul_nonneg (by linarith only [hCtest]) (Real.rpow_nonneg (by linarith only [hK]) _)
        have hfactor : 0 ≤ k^p.val*(tau-s)/(eps*r)^p.val*(volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y r)).toReal := by
          exact mul_nonneg (div_nonneg (mul_nonneg (Real.rpow_nonneg hk.le _)
            (sub_pos.mpr ht.1).le) (Real.rpow_nonneg (mul_pos heps hr).le _)) ENNReal.toReal_nonneg
        rw [hd,Real.div_rpow hK.le (mul_pos heps hr).le]
        calc
          _ ≤ Ctest*k^p.val*(K^p.val/(eps*r)^p.val)*
              ((2:ℝ)^n*(volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y r)).toReal)*(tau-s) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hVol (mul_nonneg
                (mul_nonneg hCtest.le (Real.rpow_nonneg hk.le _))
                  (div_nonneg (Real.rpow_nonneg hK.le _) (Real.rpow_nonneg (mul_pos heps hr).le _))))
              (sub_pos.mpr ht.1).le
          _ = (Ctest*K^p.val*(2:ℝ)^n)*(k^p.val*(tau-s)/(eps*r)^p.val*
              (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y r)).toReal) := by ring
          _ ≤ A*(k^p.val*(tau-s)/(eps*r)^p.val*(volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y r)).toReal) :=
            mul_le_mul_of_nonneg_right hcoeff hfactor
          _ = _ := by ring
      exact hcompare.trans (add_le_add le_rfl herror)
    obtain ⟨A,hA,hcomp⟩ := hcomparison
    let C := 4*A*(5*(n : ℝ))^p.val
    have hn0 : 0 < n := lt_of_lt_of_le (by norm_num) hn
    have hC : 0 < C := mul_pos (mul_pos (by norm_num) hA)
      (Real.rpow_pos_of_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr hn0)) _)
    refine ⟨C,hC,?_⟩
    intro r k gamma s H y hr hk hg hg1 U u G hU hcover hu hnon hs hdonor tau ht htH hgood
    have he := hcomp r k gamma s H y hr hk hg hg1 U u G hU hcover hu hnon hs tau ht htH hgood
    obtain ⟨_hi,hinit⟩ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.positive_level_initial_shell_energy hn r k gamma s H y hr hk hg hg1
      (ht.1.trans htH) U u hcover hnon hs hdonor
    have htime : tau-s ≤ k^(2-p.val)*gamma^(p.val+1)*r^p.val/(4*A*(5*(n : ℝ))^p.val) := by
      have hh : tau < s+k^(2-p.val)*gamma^(p.val+1)*r^p.val/(4*A*(5*(n : ℝ))^p.val) := ht.2
      linarith only [hh]
    have herror := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.positive_level_intrinsic_error hn0 p.val A r k gamma (tau-s) hA hr hk hg htime
    have herr := mul_le_mul_of_nonneg_right herror
      (ENNReal.toReal_nonneg (a := volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y r)))
    linarith only [he,hinit,herr]
  obtain ⟨C,hC,hterminal⟩ := hendpoint
  refine ⟨C,hC,?_⟩
  intro r k gamma s H y hr hk hg hg1 U u G hU hcover hu hnon hs hdonor tau ht htH hgood
  have he := hterminal r k gamma s H y hr hk hg hg1 U u G hU hcover
    hu hnon hs hdonor tau ht htH hgood
  have havg : Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹*
      ∫⁻ a in Ioo 0 h, eLpNorm (fun x => u (x,tau-a)-u (x,tau)) 2
        (volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r/2)))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [neg_one_mul, ← sub_eq_add_neg] using hgood.2
  obtain ⟨hm,hnon_tau⟩ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.positive_level_terminal_slice r s tau H y hr ht.1 htH U u
    hcover hnon hgood.1 havg
  let mu : Measure (PParabolic.Space n) := volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall y r)
  let : IsFiniteMeasure mu := isFiniteMeasure_restrict.mpr
    (PParabolic.FunctionSpaces.Internal.isBounded_quantitativePhysicalBall y r).measure_lt_top.ne
  have h := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.positive_level_measure_of_quadratic_energy mu (fun x => u (x,tau)) gamma k
    hg hg1 hk hm hnon_tau (by simpa only [mu, Measure.restrict_apply_univ] using he)
  have hmu : mu {x | gamma*k/8 < u (x,tau)} =
      volume {x | x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall y r ∧ gamma*k/8 < u (x,tau)} := by
    dsimp only [mu]
    rw [Measure.restrict_apply' (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall y r).measurableSet]
    congr 1
    ext x
    exact and_comm
  simpa only [hmu, mu, Measure.restrict_apply_univ] using h
end Wiener.LocalEnergy.Degenerate

namespace Wiener.LocalEnergy.Degenerate
private theorem exists_small_clock_unit_positive_level_persistence {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ A : ℝ, 0 < A ∧ ∀ cp : ℝ, 0 < cp → cp*A ≤ 1 →
    ∀ δ : ℝ, δ ∈ Ioo 0 1 →
      let S0 := cp*δ^(p.val+1)
      ∀ N H : ℝ, 0 < N → N^(2-p.val)*S0 < H →
      let S := N^(2-p.val)*S0
      ∀ (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      IsOpen U → PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo 0 H ⊆ U →
      PParabolic.IsWeakSupersolutionWith p U u G →
      (∀ᵐ z ∂volume.restrict U, 0 ≤ u z) →
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.euclideanBall (n := n) 3) u 0 1 →
      ENNReal.ofReal δ*volume (PParabolic.euclideanBall (n := n) 1) ≤
        volume {x : PParabolic.Space n | x ∈ PParabolic.euclideanBall 1 ∧ N < u (x,0)} →
      ∀ t ∈ Ioo 0 S, PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.euclideanBall (n := n) 3) u t (-1) →
      ENNReal.ofReal (δ/8)*volume (PParabolic.euclideanBall (n := n) 1) ≤
        volume {x : PParabolic.Space n | x ∈ PParabolic.euclideanBall 1 ∧ δ*N/8 < u (x,t)} := by
  obtain ⟨A,hA,hpers⟩ := exists_local_horizon_positive_level_persistence_constant n hn p hp
  refine ⟨A,hA,?_⟩
  intro cp hcp hcpA δ hδ
  dsimp only
  intro N H hN hH U u G hU hsub hsuper hnon hbottom hlevel t ht hterminal
  have hball (r : ℝ) : PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) r = PParabolic.euclideanBall (n := n) r := by
    ext x
    simp only [PParabolic.FunctionSpaces.quantitativePhysicalBall,PParabolic.euclideanBall,sub_zero,mem_ofPred_eq]
  have hballsub : PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) (3*1/2) ⊆ PParabolic.euclideanBall (n := n) 3 := by
    rw [hball]
    intro x hx
    change PParabolic.spatialLength x < 3
    change PParabolic.spatialLength x < 3*1/2 at hx
    linarith only [hx]
  have hdomain : PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) (2*1) ×ˢ Ioo 0 H ⊆ U := by
    rw [hball]
    intro z hz
    apply hsub
    refine ⟨?_,hz.2⟩
    change PParabolic.spatialLength z.1 < 4
    have hx : PParabolic.spatialLength z.1 < 2*1 := hz.1
    linarith only [hx]
  have hcpinv : cp ≤ A⁻¹ := by
    rw [← one_div]
    exact (le_div_iff₀ hA).mpr hcpA
  have hbound : N^(2-p.val)*(cp*δ^(p.val+1)) ≤
      N^(2-p.val)*δ^(p.val+1)/A := by
    have hh := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hcpinv (Real.rpow_nonneg hδ.1.le (p.val+1)))
      (Real.rpow_nonneg hN.le (2-p.val))
    calc
      _ ≤ N^(2-p.val)*(A⁻¹*δ^(p.val+1)) := hh
      _ = _ := by ring
  have htime : 0+N^(2-p.val)*δ^(p.val+1)*(1:ℝ)^p.val/A =
      N^(2-p.val)*δ^(p.val+1)/A := by rw [Real.one_rpow]; ring
  have hlevel' : ENNReal.ofReal δ*volume (PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) 1) ≤
      volume {x : PParabolic.Space n | x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall 0 1 ∧ N < u (x,0)} := by
    simpa only [hball] using hlevel
  have ht' : t ∈ Ioo 0 (0+N^(2-p.val)*δ^(p.val+1)*(1:ℝ)^p.val/A) := by
    rw [htime]
    exact ⟨ht.1,ht.2.trans_le hbound⟩
  have hresult := hpers 1 N δ 0 H 0 zero_lt_one hN hδ.1 hδ.2.le U u G hU hdomain hsuper hnon
    (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.l2_lebesgue_slice_mono hballsub hbottom) hlevel' t ht' (ht.2.trans hH)
    (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.l2_lebesgue_slice_mono hballsub hterminal)
  simpa only [hball] using hresult

private theorem exists_small_clock_original_persistent_separator {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ A C : ℝ, 0 < A ∧ 0 < C ∧ ∀ cp : ℝ, 0 < cp → cp*A ≤ 1 →
    ∀ δ : ℝ, δ ∈ Ioo 0 1 →
      let S0 := cp*δ^(p.val+1)
      ∀ N H : ℝ, 0 < N → N^(2-p.val)*S0 < H →
      let S := N^(2-p.val)*S0
      let L := δ*N/8
      ∀ (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      IsOpen U → PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo 0 H ⊆ U →
      PParabolic.IsWeakSupersolutionWith p U u G →
      (∀ᵐ z ∂volume.restrict U, 0 ≤ u z) →
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.euclideanBall (n := n) 3) u 0 1 →
      ENNReal.ofReal δ*volume (PParabolic.euclideanBall (n := n) 1) ≤
        volume {x : PParabolic.Space n | x ∈ PParabolic.euclideanBall 1 ∧ N < u (x,0)} →
      ∀ (φ : PParabolic.Space n → ℝ) (K : ℝ) (Klip : NNReal),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ PParabolic.euclideanBall (n := n) 2 →
      LipschitzWith Klip φ → (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) →
      (∀ x ∈ PParabolic.euclideanBall (n := n) 1, φ x=1) →
      0 ≤ K → (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient φ x‖ ≤ K) →
      ∃ tstar ∈ Ioo (S/2) S,
        PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.euclideanBall (n := n) 3) u tstar 1 ∧
        PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.euclideanBall (n := n) 3) u tstar (-1) ∧
        let f := fun x => 1-min 1 (2*max (L-u (x,tstar)) 0/L)
        let ψ := fun x => φ x*f x
        let Ψ := fun x => f x • PParabolic.FunctionSpaces.smoothSpatialGradient φ x+
          (2*φ x/L) • (if L/2 < u (x,tstar) ∧ u (x,tstar) < L then G (x,tstar) else 0)
        HasCompactSupport ψ ∧ tsupport ψ ⊆ PParabolic.euclideanBall (n := n) 2 ∧
        MemLp ψ p.q (volume.restrict (PParabolic.euclideanBall (n := n) 3)) ∧
        MemLp Ψ p.q (volume.restrict (PParabolic.euclideanBall (n := n) 3)) ∧
        PParabolic.FunctionSpaces.HasWeakGradientOn (PParabolic.euclideanBall (n := n) 3) ψ (fun x => (Ψ x).toVec) ∧
        (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) ∧ (∀ x, ψ x ≠ 0 → L/2 < u (x,tstar)) ∧
        ENNReal.ofReal (δ/8)*volume (PParabolic.euclideanBall (n := n) 1) ≤
          volume {x : PParabolic.Space n | x ∈ PParabolic.euclideanBall 1 ∧ ψ x=1} ∧
        (∫⁻ x in PParabolic.euclideanBall (n := n) 3, ENNReal.ofReal (‖Ψ x‖^p.val)) ≤
          (2 : ℝ≥0∞)^p.val*((ENNReal.ofReal K)^p.val*volume (PParabolic.euclideanBall (n := n) 3)+
            (ENNReal.ofReal (2/L))^p.val*
              (ENNReal.ofReal (2*L^2*(volume (PParabolic.euclideanBall (n := n) 3)).toReal+
                C*L^p.val*S*(∫ x in PParabolic.euclideanBall (n := n) 3, ‖PParabolic.FunctionSpaces.smoothSpatialGradient φ x‖^p.val))/
                ENNReal.ofReal (S/2))) := by
  obtain ⟨A,hA,hpersistence⟩ := exists_small_clock_unit_positive_level_persistence hn p hp
  obtain ⟨C,hC,henergy⟩ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_separator_source_energy_constant p
  refine ⟨A,C,hA,hC,?_⟩
  intro cp hcp hcpA δ hδ
  dsimp only
  intro N H hN hH U u G hU hcover hu hnon hbottom hlevel φ K Klip hφ hcφ hsφ hlip hφ01 hφone hK hgradφ
  let S0 := cp*δ^(p.val+1)
  let S := N^(2-p.val)*S0
  let L := δ*N/8
  let D := PParabolic.euclideanBall (n := n) 3
  have hS : 0 < S := mul_pos (Real.rpow_pos_of_pos hN _) (mul_pos hcp (Real.rpow_pos_of_pos hδ.1 _))
  have hL : 0 < L := div_pos (mul_pos hδ.1 hN) (by norm_num)
  have hD : IsOpen D := PParabolic.Analysis.isOpen_euclideanBall _
  have hbD : Bornology.IsBounded D := PParabolic.Analysis.isBounded_euclideanBall _
  have hcD : IsCompact (closure D) := hbD.isCompact_closure
  have hclose : closure D ⊆ PParabolic.euclideanBall (n := n) 4 := by
    have hcont : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
      simpa only [PParabolic.Analysis.spatialLength_eq_norm,PParabolic.HilbertVec.ofVecL_apply] using (PParabolic.HilbertVec.ofVecL n).continuous.norm
    have hsubD : D ⊆ {x : PParabolic.Space n | PParabolic.spatialLength x ≤ 3} := by
      intro x hx
      change PParabolic.spatialLength x < 3 at hx
      exact hx.le
    have hcl : closure D ⊆ {x : PParabolic.Space n | PParabolic.spatialLength x ≤ 3} :=
      closure_minimal hsubD (isClosed_le hcont continuous_const)
    intro x hx
    change PParabolic.spatialLength x < 4
    exact (hcl hx).trans_lt (by norm_num)
  have hsource : closure D ×ˢ Ioo 0 H ⊆ U := (Set.prod_mono hclose subset_rfl).trans hcover
  have hlocal : closure D ×ˢ Icc (S/2) S ⊆ U := by
    intro y hy
    exact hsource ⟨hy.1,(half_pos hS).trans_le hy.2.1,hy.2.2.trans_lt hH⟩
  have hE := hu.1.2.2 D hD hcD (S/2) S (by linarith only [hS]) hlocal
  have hDf : volume D ≠ (∞ : ℝ≥0∞) := hbD.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hDf
  let : IsFiniteMeasure (volume.restrict (Ioo (S/2) S)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D (S/2) S) := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo (S/2) S))))
  have hp2 : (2 : ℝ≥0∞) ≤ p.q := by
    rw [show (2 : ℝ≥0∞)=ENNReal.ofReal (2 : ℝ) by norm_num]
    exact ENNReal.ofReal_le_ofReal hp.le
  have hgood := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.ae_original_l2_lebesgue_slices D hDf (S/2) S u (hE.value_memLp.mono_exponent hp2)
  have hsφD : tsupport φ ⊆ D := fun x hx => lt_of_lt_of_le (hsφ hx) (by norm_num : (2 : ℝ) ≤ 3)
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D (S/2) S
  let W := fun y : PParabolic.Space n × ℝ => ENNReal.ofReal (φ y.1^p.val*‖if u y < L then -G y else 0‖^p.val)
  let F := fun t => ∫⁻ x in D, W (x,t)
  have hmask : NullMeasurableSet {y : PParabolic.Space n × ℝ | u y < L} μ :=
    nullMeasurableSet_lt hE.value_memLp.aestronglyMeasurable.aemeasurable aemeasurable_const
  have hgm : AEStronglyMeasurable (fun y : PParabolic.Space n × ℝ => if u y < L then -G y else 0) μ :=
    hE.gradient_memLp.aestronglyMeasurable.neg.indicator₀ hmask
  have hW : AEMeasurable W μ :=
    ((((hφ.continuous.comp continuous_fst).aemeasurable.pow_const p.val).mul
      (hgm.norm.aemeasurable.pow_const p.val)).ennreal_ofReal)
  have hF : AEMeasurable F (volume.restrict (Ioo (S/2) S)) := hW.lintegral_prod_left'
  have hP : ∀ᵐ t ∂volume.restrict (Ioo (S/2) S),
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice D u t 1 ∧ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice D u t (-1)) ∧
      MemLp (fun x => u (x,t)) p.q (volume.restrict D) ∧
      MemLp (fun x => G (x,t)) p.q (volume.restrict D) ∧
      PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => u (x,t)) (fun x => (G (x,t)).toVec) := by
    filter_upwards [hgood,PParabolic.Analysis.Internal.ae_memLp_sections p hE.value_memLp,PParabolic.Analysis.Internal.ae_memLp_sections p hE.gradient_memLp,
      hE.weakGradient] with t ht hv hg hw
    exact ⟨ht,hv,hg,hw⟩
  obtain ⟨tstar,htstar,hgoodstar,hFstar⟩ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_energy_selected_good_slice S hS F _ hF hP
  have htotal := henergy n U u G hu D hD hcD S H hS hH hsource hnon φ Klip hφ hcφ hsφD hlip hφ01 L hL
  have htotal' : (∫⁻ t in Ioo (S/2) S, F t) ≤
      ENNReal.ofReal (2*L^2*(volume D).toReal+C*L^p.val*S*(∫ x in D, ‖PParabolic.FunctionSpaces.smoothSpatialGradient φ x‖^p.val)) := by
    change (∫⁻ y, W y ∂(volume.restrict D).prod (volume.restrict (Ioo (S/2) S))) ≤ _ at htotal
    rwa [lintegral_prod_symm _ hW] at htotal
  obtain ⟨hcψ,hsψ,hψ,hΨ,hwψ,hψ01,hψone,_hψzero,hψpos⟩ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.separator_at_sobolev_slice p hD hbD
    hgoodstar.2.1 hgoodstar.2.2.1 hgoodstar.2.2.2 L hL φ (hφ.of_le (by simp)) hcφ hsφD hφ01
  refine ⟨tstar,htstar,hgoodstar.1.1,hgoodstar.1.2,hcψ,hsψ.trans hsφ,hψ,hΨ,hwψ,hψ01,hψpos,?_,?_⟩
  · have hdonor := hpersistence cp hcp hcpA δ hδ N H hN hH U u G hU hcover hu hnon hbottom hlevel tstar
      ⟨(half_pos hS).trans htstar.1,htstar.2⟩ hgoodstar.1.2
    exact hdonor.trans (measure_mono (fun x hx => ⟨hx.1,hψone x (hφone x hx.1) hx.2.le⟩))
  · have hh := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.separator_gradient_energy_bound p (volume.restrict D) L K hL hK
      (fun x => u (x,tstar)) φ (fun x => G (x,tstar)) (fun x => (hφ01 x).1) hgradφ
    rw [Measure.restrict_apply_univ] at hh
    apply hh.trans
    apply mul_le_mul_right
    apply add_le_add le_rfl
    apply mul_le_mul_right
    exact hFstar.trans (ENNReal.div_le_div_right htotal' _)

end Wiener.LocalEnergy.Degenerate

namespace Wiener.LocalEnergy.Degenerate
/-- A supported density has the same extended integral on nested spatial sets. -/
private theorem set_lintegral_eq_on_supported_subset {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {D E : Set α} (hED : E ⊆ D) (f : α → ℝ≥0∞)
    (hz : ∀ x, x ∉ E → f x=0) : (∫⁻ x in D, f x ∂μ) = ∫⁻ x in E, f x ∂μ := by
  have hs : Function.support f ⊆ E := by
    intro x hx
    by_contra h
    exact hx (hz x h)
  exact (setLIntegral_eq_of_support_subset (hs.trans hED)).trans
    (setLIntegral_eq_of_support_subset hs).symm

/-- Spatial support also localizes the exact open-cylinder extended integral. -/
private theorem cylinder_lintegral_eq_on_supported_subset {n : ℕ}
    {D E : Set (PParabolic.Space n)} (hE : MeasurableSet E) (hED : E ⊆ D)
    (s t : ℝ) (f : PParabolic.Space n × ℝ → ℝ≥0∞)
    (hz : ∀ z, z.1 ∉ E → f z=0) :
    (∫⁻ z, f z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t) = ∫⁻ z, f z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure E s t := by
  have hs : Function.support f ⊆ E ×ˢ (univ : Set ℝ) := by
    intro z hz'
    exact ⟨by by_contra h; exact hz' (hz z h), mem_univ _⟩
  have hrestrict : (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t).restrict (E ×ˢ (univ : Set ℝ)) =
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure E s t := by
    simp only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
    rw [Measure.restrict_restrict (hE.prod MeasurableSet.univ)]
    congr 1
    rw [prod_inter_prod, inter_eq_left.mpr hED, univ_inter]
  rw [← hrestrict]
  exact (setLIntegral_eq_of_support_subset hs).symm

open Wiener.Evolution
/-- Negative truncation at every path endpoint, with the physical source radii and horizon. -/
private theorem exists_physical_hpath_negative_truncation_endpoint_constant (p : PParabolic.Exponent) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (r s H : ℝ) (y : PParabolic.Space n), 0 < r →
    ∀ U : Set (PParabolic.Space n × ℝ), IsOpen U →
    PParabolic.FunctionSpaces.quantitativePhysicalBall y (4*r) ×ˢ Ioo s H ⊆ U →
    ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (u0 : PParabolic.Space n → ℝ),
    PParabolic.IsWeakSupersolutionWith p U u G →
    (∀ᵐ z ∂volume.restrict U, 0 ≤ u z) →
    ∀ b : ℝ, s < b → b ≤ H → ∀ P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r)) s b,
    (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure s b,
      (P.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r))]
        fun x => u (x,t.val)) →
    (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime s b, t.val=s →
      (P t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r))] u0) →
    ∀ f : PParabolic.Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
      tsupport f ⊆ PParabolic.FunctionSpaces.quantitativePhysicalBall y (2*r) → (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
    ∀ k : ℝ, 0 < k → ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime s b,
    (∫⁻ x in PParabolic.FunctionSpaces.quantitativePhysicalBall y (2*r), ENNReal.ofReal ((f x)^p.val*(max (k-P t x) 0)^2))+
      (∫⁻ z in PParabolic.FunctionSpaces.quantitativePhysicalBall y (2*r) ×ˢ Ioo s t.val,
        ENNReal.ofReal ((f z.1)^p.val*‖if u z < k then -G z else 0‖^p.val)) ≤
    (∫⁻ x in PParabolic.FunctionSpaces.quantitativePhysicalBall y (2*r), ENNReal.ofReal ((f x)^p.val*(max (k-u0 x) 0)^2))+
      ENNReal.ofReal C*(∫⁻ z in PParabolic.FunctionSpaces.quantitativePhysicalBall y (2*r) ×ˢ Ioo s t.val,
        ENNReal.ofReal ((max (k-u z) 0)^p.val*
          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (fun z : PParabolic.Space n × ℝ => f z.1) z‖^p.val)) := by
  obtain ⟨C,hC,hendpoint⟩ := exists_hpath_negative_truncation_endpoint_constant p
  refine ⟨C,hC,?_⟩
  intro n r s H y hr U _hU hcontain u G u0 hu hnon b hsb hbH P hshare hzero f hf hcf hsf hf01 k hk t
  let D := PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r)
  let E := PParabolic.FunctionSpaces.quantitativePhysicalBall y (2*r)
  have hED : E ⊆ D := by
    intro x hx
    exact (show PParabolic.spatialLength (x-y) < 2*r from hx).trans (by linarith only [hr])
  have hclose : closure D ⊆ PParabolic.FunctionSpaces.quantitativePhysicalBall y (4*r) := by
    have hlen : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength (x-y)) := by
      simp only [PParabolic.Analysis.spatialLength_eq_norm]
      exact ((PParabolic.HilbertVec.ofVecL n).continuous.comp (continuous_id.sub continuous_const)).norm
    have hh : closure D ⊆ {x | PParabolic.spatialLength (x-y) ≤ 3*r} :=
      closure_minimal (fun _ hx => (show PParabolic.spatialLength (_-y) < 3*r from hx).le)
        (isClosed_le hlen continuous_const)
    exact fun x hx => (hh hx).trans_lt (show 3*r < 4*r by linarith only [hr])
  have hQ : closure D ×ˢ Ioo s b ⊆ U :=
    (Set.prod_mono hclose (Ioo_subset_Ioo le_rfl hbH)).trans hcontain
  have hDU : D ×ˢ Ioo s b ⊆ U := (Set.prod_mono subset_closure subset_rfl).trans hQ
  have hnonD : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s b, 0 ≤ u z := by
    have hh := hnon.filter_mono (ae_mono (Measure.restrict_mono hDU le_rfl))
    simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod] using hh
  by_cases hst : s < t.val
  · obtain ⟨L,hLf⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hcf hf (by simp)
    have he := hendpoint n U u G hu D (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall y (3*r))
      (PParabolic.FunctionSpaces.Internal.isBounded_quantitativePhysicalBall y (3*r)).isCompact_closure s b hsb hQ hnonD
      P u0 hshare hzero f L hf hcf (hsf.trans hED) hLf hf01 k hk t hst
    have hfzero (x : PParabolic.Space n) (hx : x ∉ E) : f x=0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hx (hsf h))
    have hgradzero (x : PParabolic.Space n) (hx : x ∉ E) : PParabolic.FunctionSpaces.smoothSpatialGradient f x=0 := by
      apply PiLp.ext
      intro i
      change fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i)=0
      rw [fderiv_of_notMem_tsupport ℝ (fun h => hx (hsf h))]
      rfl
    have henergy (v : PParabolic.Space n → ℝ) :
        (∫⁻ x in D, ENNReal.ofReal ((f x)^p.val*(max (k-v x) 0)^2)) =
          ∫⁻ x in E, ENNReal.ofReal ((f x)^p.val*(max (k-v x) 0)^2) :=
      set_lintegral_eq_on_supported_subset hED _ (fun x hx => by
        rw [hfzero x hx,Real.zero_rpow p.pos.ne',zero_mul,ENNReal.ofReal_zero])
    have hgradient :
        (∫⁻ z, ENNReal.ofReal ((f z.1)^p.val*‖if u z < k then -G z else 0‖^p.val)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t.val) =
        ∫⁻ z, ENNReal.ofReal ((f z.1)^p.val*‖if u z < k then -G z else 0‖^p.val)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure E s t.val :=
      cylinder_lintegral_eq_on_supported_subset (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall y (2*r)).measurableSet
        hED s t.val _ (fun z hz => by
          rw [hfzero z.1 hz,Real.zero_rpow p.pos.ne',zero_mul,ENNReal.ofReal_zero])
    have herror :
        (∫⁻ z, ENNReal.ofReal ((max (k-u z) 0)^p.val*‖PParabolic.FunctionSpaces.smoothSpatialGradient f z.1‖^p.val)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t.val) =
        ∫⁻ z, ENNReal.ofReal ((max (k-u z) 0)^p.val*‖PParabolic.FunctionSpaces.smoothSpatialGradient f z.1‖^p.val)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure E s t.val :=
      cylinder_lintegral_eq_on_supported_subset (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall y (2*r)).measurableSet
        hED s t.val _ (fun z hz => by
          rw [hgradzero z.1 hz,norm_zero,Real.zero_rpow p.pos.ne',mul_zero,ENNReal.ofReal_zero])
    rw [henergy, henergy, hgradient, herror] at he
    have hstationary (z : PParabolic.Space n × ℝ) :
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (fun z : PParabolic.Space n × ℝ => f z.1) z = PParabolic.FunctionSpaces.smoothSpatialGradient f z.1 :=
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.stationary_test_derivatives hf z).1
    simp_rw [hstationary]
    simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod] using he
  · have hts : t.val=s := le_antisymm (le_of_not_gt hst) t.property.1
    simp only [hts,Ioo_self,prod_empty,Measure.restrict_empty,lintegral_zero_measure,mul_zero,add_zero]
    apply le_of_eq
    apply lintegral_congr_ae
    have hz := (hzero t hts).filter_mono (ae_mono (Measure.restrict_mono hED le_rfl))
    filter_upwards [hz] with x hx
    rw [hx]
end Wiener.LocalEnergy.Degenerate

namespace Wiener.LocalEnergy.Degenerate
/-- For p > 2 and positive clock and threshold constants, a fixed reduction of the initial
superlevel fraction aligns the band clock with the persistence threshold uniformly in the
nonnegative initial fraction. -/
private theorem exists_band_fraction_with_small_initial_clock (p : PParabolic.Exponent) (hp : 2 < p.val)
    (cpB A : ℝ) (hB : 0 < cpB) (hA : 0 < A) :
    ∃ β cp : ℝ, β ∈ Ioo 0 1 ∧ 0 < cp ∧ cp*A ≤ 1 ∧
      ∀ α : ℝ, 0 ≤ α → cpB*(β*α)^(p.val+1)=cp*α^(p.val+1) := by
  let β : ℝ := (2*(1+cpB*A))⁻¹
  let cp : ℝ := cpB*β^(p.val+1)
  have hBA : 0 < cpB*A := mul_pos hB hA
  have hden : 0 < 2*(1+cpB*A) := by linarith only [hBA]
  have hβ : 0 < β := inv_pos.mpr hden
  have hβ1 : β < 1 := by
    dsimp only [β]
    rw [inv_lt_one₀ hden]
    linarith only [hBA]
  have hcp : 0 < cp := mul_pos hB (Real.rpow_pos_of_pos hβ _)
  have hpow : β^(p.val+1) ≤ β := by
    calc
      _ ≤ β^(1:ℝ) := Real.rpow_le_rpow_of_exponent_ge hβ hβ1.le (by linarith only [hp])
      _ = β := Real.rpow_one _
  have hsmall : cp*A ≤ 1 := by
    calc
      cp*A ≤ cpB*β*A := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow hB.le) hA.le
      _ = (cpB*A)/(2*(1+cpB*A)) := by dsimp only [β]; ring
      _ ≤ 1 := (div_le_one hden).mpr (by linarith only [hBA])
  refine ⟨β,cp,⟨hβ,hβ1⟩,hcp,hsmall,?_⟩
  intro α hα
  rw [Real.mul_rpow hβ.le hα]
  exact (mul_assoc _ _ _).symm
end Wiener.LocalEnergy.Degenerate

namespace Wiener.LocalEnergy.Scaling
/-- Both one-sided L2 Lebesgue slices transport through the actual affine cylinder map. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Scaling.l2_lebesgue_slice_scaled {n : ℕ} (y : PParabolic.Space n) (s : ℝ)
    {r τ : ℝ} (hr : 0 < r) (hτ : 0 < τ) (N t d : ℝ)
    (D : Set (PParabolic.Space n)) (u : PParabolic.Space n × ℝ → ℝ)
    (hs : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice D u (s+τ*t) d) :
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r ⁻¹' D) (PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s r τ N u) t d := by
  let B : ℝ≥0∞ := ENNReal.ofReal ((r^n)⁻¹)^(1/(2:ℝ≥0∞).toReal)
  let c : ℝ≥0∞ := ‖N⁻¹‖ₑ*B
  have hB : B ≠ (∞ : ℝ≥0∞) := ENNReal.rpow_ne_top_of_nonneg
    (by norm_num : (0:ℝ) ≤ 1/(2:ℝ≥0∞).toReal) ENNReal.ofReal_ne_top
  have hc : c ≠ ∞ := ENNReal.mul_ne_top enorm_ne_top hB
  have hnorm (a : ℝ) :
      eLpNorm (fun x => PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s r τ N u (x,t+d*a)-PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s r τ N u (x,t)) 2
        (volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r ⁻¹' D)) =
      c*eLpNorm (fun x => u (x,s+τ*t+d*(τ*a))-u (x,s+τ*t)) 2 (volume.restrict D) := by
    have heq : (fun x => PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s r τ N u (x,t+d*a)-PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s r τ N u (x,t)) =
        N⁻¹ • ((fun x => u (x,s+τ*t+d*(τ*a))-u (x,s+τ*t)) ∘ PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r) := by
      funext x
      simp only [PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue,PParabolic.Equation.LocalEnergy.Scaling.affineSpace,Pi.smul_apply,smul_eq_mul,Function.comp_apply,mul_sub]
      rw [show s+τ*(t+d*a)=s+τ*t+d*(τ*a) by ring]
    rw [heq,eLpNorm_const_smul,PParabolic.Equation.Internal.LocalEnergy.Scaling.eLpNorm_affineSpace y hr]
    exact (mul_assoc _ _ _).symm
  refine ⟨?_,?_⟩
  · have hm := ((PParabolic.Equation.Internal.LocalEnergy.Scaling.memLp_affineSpace_iff y hr D (fun x => u (x,s+τ*t)) 2).mpr hs.1).const_smul N⁻¹
    convert hm using 1
    funext x
    rfl
  · simp_rw [hnorm]
    exact PParabolic.Regularity.Internal.LocalEnergy.Degenerate.tendsto_lebesgue_average_time_dilation τ hτ c hc
      (fun a => eLpNorm (fun x => u (x,s+τ*t+d*a)-u (x,s+τ*t)) 2 (volume.restrict D)) hs.2

/-- The affine slice transport is reversible with the same raw endpoint value. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Scaling.l2_lebesgue_slice_of_scaled {n : ℕ} (y : PParabolic.Space n) (s : ℝ)
    {r τ N : ℝ} (hr : 0 < r) (hτ : 0 < τ) (hN : 0 < N) (t d : ℝ)
    (D : Set (PParabolic.Space n)) (u : PParabolic.Space n × ℝ → ℝ)
    (hs : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r ⁻¹' D)
      (PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s r τ N u) t d) :
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice D u (s+τ*t) d := by
  let yi : PParabolic.Space n := -(r⁻¹ • y)
  let si : ℝ := -s/τ
  have htime : si+τ⁻¹*(s+τ*t)=t := by dsimp only [si]; field_simp; ring
  have hspace : PParabolic.Equation.LocalEnergy.Scaling.affineSpace yi r⁻¹ ⁻¹' (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r ⁻¹' D)=D := by
    rw [show PParabolic.Equation.LocalEnergy.Scaling.affineSpace yi r⁻¹=(PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph y hr).symm from PParabolic.Regularity.LocalEnergy.Scaling.inverse_affineSpace_eq y hr]
    ext x
    change (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph y hr) ((PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph y hr).symm x) ∈ D ↔ x∈D
    rw [(PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph y hr).apply_symm_apply]
  have hback : PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue yi si r⁻¹ τ⁻¹ N⁻¹ (PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s r τ N u)=u := by
    funext z
    have hx : y+r • (yi+r⁻¹ • z.1)=z.1 := by
      dsimp only [yi]
      rw [smul_add,smul_neg,smul_smul,smul_smul,mul_inv_cancel₀ hr.ne',one_smul,one_smul]
      exact add_neg_cancel_left y z.1
    have ht : s+τ*(si+τ⁻¹*z.2)=z.2 := by dsimp only [si]; field_simp; ring
    simp only [PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue,inv_inv,hx,ht,← mul_assoc,mul_inv_cancel₀ hN.ne',one_mul]
  have hh := PParabolic.Regularity.Internal.LocalEnergy.Scaling.l2_lebesgue_slice_scaled yi si (inv_pos.mpr hr) (inv_pos.mpr hτ)
    N⁻¹ (s+τ*t) d (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r ⁻¹' D) (PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s r τ N u)
    (by simpa only [htime] using hs)
  rwa [hspace,hback] at hh

/-- Exact affine transport of arbitrary extended spatial integrals. -/
private theorem lintegral_affineSpace {n : ℕ} (y : PParabolic.Space n) {r : ℝ} (hr : 0 < r)
    (D : Set (PParabolic.Space n)) (f : PParabolic.Space n → ℝ≥0∞) :
    (∫⁻ x in PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r ⁻¹' D, f (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r x)) =
      ENNReal.ofReal ((r^n)⁻¹)*(∫⁻ x in D, f x) := by
  have hm := lintegral_map_equiv (μ := volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r ⁻¹' D)) f
    (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceEquiv y hr)
  simp only [PParabolic.Equation.LocalEnergy.Scaling.coe_affineSpaceEquiv] at hm
  rw [← hm,PParabolic.Equation.LocalEnergy.Scaling.map_affineSpace_restrict y hr,lintegral_smul_measure,smul_eq_mul]

/-- The actual Euclidean gradient obeys the affine chain rule. -/
private theorem smoothSpatialGradient_comp_affine {n : ℕ} (y : PParabolic.Space n) (r : ℝ)
    {f : PParabolic.Space n → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x : PParabolic.Space n) :
    PParabolic.FunctionSpaces.smoothSpatialGradient (f ∘ PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r) x = r • PParabolic.FunctionSpaces.smoothSpatialGradient f (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r x) := by
  have hlin : HasFDerivAt (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r) (r • ContinuousLinearMap.id ℝ (PParabolic.Space n)) x := by
    change HasFDerivAt (fun z : PParabolic.Space n => y+r • z)
      (r • ContinuousLinearMap.id ℝ (PParabolic.Space n)) x
    exact ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul r).const_add y
  have hd := ((hf.differentiable (by simp) _).hasFDerivAt.comp x hlin).fderiv
  apply PiLp.ext
  intro i
  change fderiv ℝ (f ∘ PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r) x (PParabolic.FunctionSpaces.Internal.basisVec i) = r*fderiv ℝ f (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r x) (PParabolic.FunctionSpaces.Internal.basisVec i)
  rw [hd]
  change fderiv ℝ f (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r x) (r • PParabolic.FunctionSpaces.Internal.basisVec i) = _
  rw [map_smul,smul_eq_mul]
end Wiener.LocalEnergy.Scaling

namespace Wiener.LocalEnergy.Scaling
/-- The inverse spatial chart has exactly the original physical ball as its carrier. -/
private theorem inverse_affineSpace_preimage_ball {n : ℕ} (y : PParabolic.Space n) {r : ℝ}
    (hr : 0 < r) (R : ℝ) :
    PParabolic.Equation.LocalEnergy.Scaling.affineSpace (-(r⁻¹ • y)) r⁻¹ ⁻¹' PParabolic.euclideanBall (n := n) R =
      PParabolic.FunctionSpaces.quantitativePhysicalBall y (r*R) := by
  rw [PParabolic.Regularity.LocalEnergy.Scaling.inverse_affineSpace_eq y hr, ← PParabolic.Equation.Internal.LocalEnergy.Scaling.affineSpace_preimage_ball y hr R]
  ext x
  change (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph y hr) ((PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph y hr).symm x) ∈
    PParabolic.FunctionSpaces.quantitativePhysicalBall y (r*R) ↔ x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall y (r*R)
  rw [(PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph y hr).apply_symm_apply]

/-- The physical Sobolev separator has its exact r^(n-p) gradient energy. -/
private theorem sobolev_profile_from_unit_ball {n : ℕ} (p : PParabolic.Exponent) (y : PParabolic.Space n)
    {r : ℝ} (hr : 0 < r) (f : PParabolic.Space n → ℝ) (g : PParabolic.Space n → PParabolic.HilbertVec n)
    (hf : MemLp f p.q (volume.restrict (PParabolic.euclideanBall (n := n) 2)))
    (hg : MemLp g p.q (volume.restrict (PParabolic.euclideanBall (n := n) 2)))
    (hw : PParabolic.FunctionSpaces.HasWeakGradientOn (PParabolic.euclideanBall 2) f (fun x => (g x).toVec))
    (C : ℝ) (henergy : (∫⁻ x in PParabolic.euclideanBall (n := n) 2,
      ENNReal.ofReal (‖g x‖^p.val)) ≤ ENNReal.ofReal C) :
    let i := PParabolic.Equation.LocalEnergy.Scaling.affineSpace (-(r⁻¹ • y)) r⁻¹
    MemLp (f ∘ i) p.q (volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall y (2*r))) ∧
    MemLp (fun x => r⁻¹ • g (i x)) p.q (volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall y (2*r))) ∧
    PParabolic.FunctionSpaces.HasWeakGradientOn (PParabolic.FunctionSpaces.quantitativePhysicalBall y (2*r)) (f ∘ i)
      (fun x => (r⁻¹ • g (i x)).toVec) ∧
    (∫⁻ x in PParabolic.FunctionSpaces.quantitativePhysicalBall y (2*r), ENNReal.ofReal (‖r⁻¹ • g (i x)‖^p.val)) ≤
      ENNReal.ofReal (C*r^((n:ℝ)-p.val)) := by
  dsimp only
  let yi : PParabolic.Space n := -(r⁻¹ • y)
  let i := PParabolic.Equation.LocalEnergy.Scaling.affineSpace yi r⁻¹
  have hir : 0 < r⁻¹ := inv_pos.mpr hr
  have hD : PParabolic.Equation.LocalEnergy.Scaling.affineSpace yi r⁻¹ ⁻¹' PParabolic.euclideanBall (n := n) 2 =
      PParabolic.FunctionSpaces.quantitativePhysicalBall y (2*r) := by
    simpa only [mul_comm r 2] using inverse_affineSpace_preimage_ball y hr 2
  have hfm := (PParabolic.Equation.Internal.LocalEnergy.Scaling.memLp_affineSpace_iff yi hir (PParabolic.euclideanBall (n := n) 2) f p.q).mpr hf
  have hgm := ((PParabolic.Equation.Internal.LocalEnergy.Scaling.memLp_affineSpace_iff yi hir (PParabolic.euclideanBall (n := n) 2) g p.q).mpr hg).const_smul r⁻¹
  rw [hD] at hfm hgm
  have hw' := PParabolic.Equation.Internal.LocalEnergy.Scaling.hasWeakGradientOn_scaled (K := 1) hw yi hir zero_lt_one
  simp only [inv_one,one_mul,div_one] at hw'
  change PParabolic.FunctionSpaces.HasWeakGradientOn (PParabolic.Equation.LocalEnergy.Scaling.affineSpace yi r⁻¹ ⁻¹' PParabolic.euclideanBall (n := n) 2)
    (f ∘ i) (fun x => (r⁻¹ • g (i x)).toVec) at hw'
  rw [hD] at hw'
  refine ⟨hfm, hgm, hw', ?_⟩
  have hnorm (x : PParabolic.Space n) : ENNReal.ofReal (‖r⁻¹ • g (i x)‖^p.val) =
      ENNReal.ofReal ((r⁻¹)^p.val)*ENNReal.ofReal (‖g (i x)‖^p.val) := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hir,Real.mul_rpow hir.le (norm_nonneg _),
      ENNReal.ofReal_mul (Real.rpow_nonneg hir.le _)]
  have hJac := lintegral_affineSpace yi hir (PParabolic.euclideanBall (n := n) 2)
    (fun x => ENNReal.ofReal (‖g x‖^p.val))
  rw [hD] at hJac
  have hfactor : (r⁻¹)^p.val*((r⁻¹)^n)⁻¹=r^((n:ℝ)-p.val) := by
    rw [Real.rpow_sub hr,Real.rpow_natCast,Real.inv_rpow hr.le,inv_pow,inv_inv]
    exact (div_eq_inv_mul _ _).symm
  calc
    _ = ENNReal.ofReal ((r⁻¹)^p.val)*(ENNReal.ofReal (((r⁻¹)^n)⁻¹)*
        ∫⁻ x in PParabolic.euclideanBall (n := n) 2, ENNReal.ofReal (‖g x‖^p.val)) := by
      change (∫⁻ x in PParabolic.FunctionSpaces.quantitativePhysicalBall y (2*r), ENNReal.ofReal (‖r⁻¹ • g (i x)‖^p.val)) = _
      simp_rw [hnorm]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,hJac]
    _ = ENNReal.ofReal (r^((n:ℝ)-p.val))*(∫⁻ x in PParabolic.euclideanBall (n := n) 2,
        ENNReal.ofReal (‖g x‖^p.val)) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hir.le _), hfactor]
    _ ≤ ENNReal.ofReal (r^((n:ℝ)-p.val))*ENNReal.ofReal C := mul_le_mul' le_rfl henergy
    _ = _ := by rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _),mul_comm]
end Wiener.LocalEnergy.Scaling

namespace Wiener.LocalEnergy.Degenerate
/-- The literal separator profile is unchanged by a positive amplitude normalization. -/
private theorem separator_factor_amplitude (α N a : ℝ) (hα : 0 < α) (hN : 0 < N) :
    1-min 1 (2*max (α/8-a/N) 0/(α/8)) =
      1-min 1 (2*max (α*N/8-a) 0/(α*N/8)) := by
  apply congrArg (fun z : ℝ => 1-min 1 z)
  have he : α/8-a/N = (α*N/8-a)/N := by field_simp
  have hm : max (α/8-a/N) 0 = max (α*N/8-a) 0/N := by
    rw [he]
    simpa only [zero_div] using max_div_div_right hN.le (α*N/8-a) 0
  rw [hm]
  field_simp [hα.ne',hN.ne']

/-- Returning a raw trace representative from its single prescribed initial slice
preserves both later one-sided L2 Lebesgue slices. -/
private theorem l2_lebesgue_slice_remove_initial_value {n : ℕ} (D : Set (PParabolic.Space n))
    (u : PParabolic.Space n × ℝ → ℝ) (u0 : PParabolic.Space n → ℝ) (s t d : ℝ)
    (ht : t ≠ s) (hd : d ≠ 0)
    (h : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice D (fun z => if z.2=s then u0 z.1 else u z) t d) :
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice D u t d := by
  have hnorm (a : ℝ) (ha : a ≠ (s-t)/d) :
      eLpNorm (fun x => (if t+d*a=s then u0 x else u (x,t+d*a))-
        (if t=s then u0 x else u (x,t))) 2 (volume.restrict D) =
      eLpNorm (fun x => u (x,t+d*a)-u (x,t)) 2 (volume.restrict D) := by
    have hne : t+d*a ≠ s := by
      intro he
      apply ha
      apply (eq_div_iff hd).mpr
      linarith only [he]
    simp only [if_neg hne,if_neg ht]
  refine ⟨?_,?_⟩
  · simpa only [if_neg ht] using h.1
  · apply h.2.congr'
    filter_upwards with a
    congr 1
    apply lintegral_congr_ae
    have hne : ∀ᵐ v : ℝ ∂volume, v ≠ (s-t)/d := by
      simp only [ae_iff,not_not]
      exact measure_singleton _
    filter_upwards [ae_restrict_of_ae hne] with v hv
    exact hnorm v hv
end Wiener.LocalEnergy.Degenerate

namespace Wiener.LocalEnergy.Degenerate
open Scaling
/-- The small-clock separator on the original arbitrary physical cylinder. -/
private theorem exists_physical_small_clock_separator {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ A K : ℝ, 0 < A ∧ 0 < K ∧ ∀ cp : ℝ, 0 < cp → cp*A ≤ 1 →
    ∀ α : ℝ, α ∈ Ioo 0 1 → ∃ C : ℝ, 0 < C ∧
    ∀ (N r s : ℝ) (y : PParabolic.Space n), 0 < N → 0 < r → ∀ H : ℝ, cp*α^(p.val+1) < H →
    let τ := N^(2-p.val)*r^p.val
    let S := τ*(cp*α^(p.val+1))
    let L := α*N/8
    let B := fun ρ : ℝ => PParabolic.FunctionSpaces.quantitativePhysicalBall y ρ
    ∀ U : Set (PParabolic.Space n × ℝ), IsOpen U → B (4*r) ×ˢ Ioo s (s+τ*H) ⊆ U →
    ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
    PParabolic.IsWeakSupersolutionWith p U u G →
    (∀ᵐ z ∂volume.restrict U, 0 ≤ u z) → MemLp u ∞ (volume.restrict U) →
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (B (3*r)) u s 1 →
    ENNReal.ofReal α*volume (B r) ≤ volume {x | x∈B r ∧ N<u (x,s)} →
    ∃ (φ : PParabolic.Space n → ℝ) (tstar : ℝ) (Ψ : PParabolic.Space n → PParabolic.HilbertVec n),
      ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ B (2*r) ∧
      (∀ x, 0 ≤ φ x ∧ φ x ≤ 1 ∧
        ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (fun z : PParabolic.Space n × ℝ => φ z.1) (x,0)‖ ≤ K/r) ∧
      (∀ x∈B r, φ x=1) ∧ tstar∈Ioo (s+S/2) (s+S) ∧
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (B (3*r)) u tstar 1 ∧
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (B (3*r)) u tstar (-1) ∧
      let ψ := fun x => φ x*(1-min 1 (2*max (L-u (x,tstar)) 0/L))
      MemLp ψ p.q (volume.restrict (B (2*r))) ∧
      MemLp Ψ p.q (volume.restrict (B (2*r))) ∧
      PParabolic.FunctionSpaces.HasWeakGradientOn (B (2*r)) ψ (fun x => (Ψ x).toVec) ∧
      (∫⁻ x in B (2*r), ENNReal.ofReal (‖Ψ x‖^p.val)) ≤ ENNReal.ofReal (C*r^((n:ℝ)-p.val)) ∧
      ENNReal.ofReal (α/8)*volume (B r) ≤ volume {x | x∈B r ∧ ψ x=1} := by
  obtain ⟨A,E0,hA,hE0,hsep⟩ := exists_small_clock_original_persistent_separator hn p hp
  obtain ⟨K,hK,hcut⟩ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_positive_level_spatial_cutoff n
  obtain ⟨φn,Lip,hφn,hcφn,hLip,hφn01,hφn1,hsφn,hgradn⟩ :=
    hcut (0 : PParabolic.Space n) 1 2 zero_lt_one (by norm_num)
  have hball (R : ℝ) : PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) R=PParabolic.euclideanBall (n := n) R := by
    ext x
    simp only [PParabolic.FunctionSpaces.quantitativePhysicalBall,PParabolic.euclideanBall,sub_zero,mem_ofPred_eq]
  rw [hball] at hsφn hφn1
  have hgradn' (x) : ‖PParabolic.FunctionSpaces.smoothSpatialGradient φn x‖ ≤ K := by
    simpa only [show (2:ℝ)-1=1 by norm_num,div_one] using hgradn x
  let V : ℝ := (volume (PParabolic.euclideanBall (n := n) 3)).toReal
  let E : ℝ := ∫ x in PParabolic.euclideanBall (n := n) 3, ‖PParabolic.FunctionSpaces.smoothSpatialGradient φn x‖^p.val
  have hE : 0 ≤ E := integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  refine ⟨A,K,hA,hK,?_⟩
  intro cp hcp hcpA α hα
  let C0 : ℝ := (2:ℝ)^p.val*(K^p.val*V+(2:ℝ)^p.val*
    (4*V*(α/8)^(2-p.val)/(cp*α^(p.val+1))+2*E0*E))
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hα0 : 0 < α := hα.1
  have hC0 : 0 ≤ C0 := by dsimp only [C0]; positivity
  refine ⟨C0+1,by linarith only [hC0],?_⟩
  intro N r s y hN hr H hSH
  dsimp only
  intro U _hU hcontain u G hu hnon hbound hslice hdonor
  let τ := N^(2-p.val)*r^p.val
  have hτ : 0 < τ := mul_pos (Real.rpow_pos_of_pos hN _) (Real.rpow_pos_of_pos hr _)
  have hQopen : IsOpen (PParabolic.FunctionSpaces.quantitativePhysicalBall y (r*4) ×ˢ Ioo s (s+τ*H)) :=
    (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall y (r*4)).prod isOpen_Ioo
  have hQsub : PParabolic.FunctionSpaces.quantitativePhysicalBall y (r*4) ×ˢ Ioo s (s+τ*H) ⊆ U := by
    simpa only [mul_comm r 4] using hcontain
  have hraw := PParabolic.IsWeakSupersolutionWith.restrict_open hu hQsub hQopen
  have hscale : τ*N^(p.val-2)/r^p.val=1 := by
    dsimp only [τ]
    rw [mul_assoc,mul_comm (r^p.val) _,← mul_assoc,PParabolic.Regularity.Internal.LocalEnergy.Degenerate.intrinsic_time_amplitude_balance p.val N hN,one_mul]
    exact div_self (Real.rpow_pos_of_pos hr p.val).ne'
  let v := PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s r τ N u
  let Gn := PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y s r τ N G
  have hvraw : PParabolic.IsWeakSupersolutionWith p (PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo 0 H) v Gn := by
    apply PParabolic.Regularity.Internal.LocalEnergy.Scaling.raw_supersolution_scaled_ball p y s hr hτ hN hscale
    simpa only [mul_zero,add_zero] using hraw
  obtain ⟨hvnon,hvbound⟩ := PParabolic.Regularity.Internal.LocalEnergy.Scaling.scaled_nonneg_memLp_on_ball y s hr hτ hN 4 H u
    (hnon.filter_mono (ae_mono (Measure.restrict_mono hQsub le_rfl)))
    (hbound.mono_measure (Measure.restrict_mono hQsub le_rfl))
  have hpre3 : PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r ⁻¹' PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r)=PParabolic.euclideanBall (n := n) 3 := by
    simpa only [mul_comm r 3] using PParabolic.Equation.Internal.LocalEnergy.Scaling.affineSpace_preimage_ball y hr 3
  have hvbottom : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.euclideanBall (n := n) 3) v 0 1 := by
    have hh := PParabolic.Regularity.Internal.LocalEnergy.Scaling.l2_lebesgue_slice_scaled y s hr hτ N 0 1 (PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r)) u
      (by simpa only [mul_zero,add_zero] using hslice)
    rwa [hpre3] at hh
  have hlevel := PParabolic.Regularity.Internal.LocalEnergy.Scaling.initial_donor_affine y s τ α N hr hN u hdonor
  have hnresult := hsep cp hcp hcpA α hα 1 H (by norm_num)
    (by simpa only [Real.one_rpow,one_mul] using hSH)
    (PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo 0 H) v Gn
    ((PParabolic.Analysis.isOpen_euclideanBall 4).prod isOpen_Ioo) subset_rfl hvraw hvnon hvbottom hlevel
    φn K Lip hφn hcφn hsφn hLip hφn01 hφn1 hK.le hgradn'
  simp only [Real.one_rpow,one_mul,mul_one] at hnresult
  obtain ⟨tn,htn,hgoodR,hgoodL,_hcψ,_hsψ,hψn,hΨn,hwψn,_hψ01,_hψpos,hplateau,hbudget⟩ := hnresult
  let Ln := α/8
  let fn : PParabolic.Space n → ℝ := fun x => 1-min 1 (2*max (Ln-v (x,tn)) 0/Ln)
  let ψn : PParabolic.Space n → ℝ := fun x => φn x*fn x
  let Ψn : PParabolic.Space n → PParabolic.HilbertVec n := fun x => fn x • PParabolic.FunctionSpaces.smoothSpatialGradient φn x+
    (2*φn x/Ln) • (if Ln/2 < v (x,tn) ∧ v (x,tn) < Ln then Gn (x,tn) else 0)
  change MemLp ψn p.q (volume.restrict (PParabolic.euclideanBall (n := n) 3)) at hψn
  change MemLp Ψn p.q (volume.restrict (PParabolic.euclideanBall (n := n) 3)) at hΨn
  change PParabolic.FunctionSpaces.HasWeakGradientOn (PParabolic.euclideanBall 3) ψn (fun x => (Ψn x).toVec) at hwψn
  have hDf : volume (PParabolic.euclideanBall (n := n) 3) ≠ ∞ := (PParabolic.Analysis.isBounded_euclideanBall 3).measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (PParabolic.euclideanBall (n := n) 3)) := isFiniteMeasure_restrict.mpr hDf
  have hreal := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.separator_energy_uniform_real_bound (volume.restrict (PParabolic.euclideanBall (n := n) 3))
    p α 1 cp K E E0 hα.1 zero_lt_one hcp hK.le hE hE0.le hΨn (by
      simpa only [Real.one_rpow,one_mul,mul_one,Measure.restrict_apply_univ] using hbudget)
  have hreal' : (∫ x in PParabolic.euclideanBall (n := n) 3, ‖Ψn x‖^p.val) ≤ C0 := by
    simpa only [Measure.restrict_apply_univ] using hreal
  have h23 : PParabolic.euclideanBall (n := n) 2 ⊆ PParabolic.euclideanBall 3 := by
    intro x hx
    exact (show PParabolic.spatialLength x < 2 from hx).trans (by norm_num : (2:ℝ)<3)
  have hGbound : (∫⁻ x in PParabolic.euclideanBall (n := n) 2, ENNReal.ofReal (‖Ψn x‖^p.val)) ≤ ENNReal.ofReal C0 := by
    apply (lintegral_mono' (Measure.restrict_mono h23 le_rfl) (fun _ => le_rfl)).trans
    rw [← ofReal_integral_eq_lintegral_ofReal
      (by simpa only [p.q_toReal] using hΨn.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne)
      (Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)]
    exact ENNReal.ofReal_le_ofReal hreal'
  let yi : PParabolic.Space n := -(r⁻¹ • y)
  let i := PParabolic.Equation.LocalEnergy.Scaling.affineSpace yi r⁻¹
  let φ := φn ∘ i
  let Ψ : PParabolic.Space n → PParabolic.HilbertVec n := fun x => r⁻¹ • Ψn (i x)
  let tp := s+τ*tn
  let e := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph y hr
  have hi : i=e.symm := PParabolic.Regularity.LocalEnergy.Scaling.inverse_affineSpace_eq y hr
  have hInv (x : PParabolic.Space n) : PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r (i x)=x := by rw [hi]; exact e.apply_symm_apply x
  have hDom (R : ℝ) : i ⁻¹' PParabolic.euclideanBall (n := n) R=PParabolic.FunctionSpaces.quantitativePhysicalBall y (r*R) :=
    inverse_affineSpace_preimage_ball y hr R
  have hvInv (x : PParabolic.Space n) : v (i x,tn)=u (x,tp)/N := by
    change N⁻¹*u (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r (i x),s+τ*tn)=_
    rw [hInv,inv_mul_eq_div]
  have hψeq : (fun x => φ x*(1-min 1 (2*max (α*N/8-u (x,tp)) 0/(α*N/8)))) = ψn ∘ i := by
    funext x
    dsimp only [φ,ψn,fn,Function.comp_apply,Ln]
    rw [hvInv]
    rw [separator_factor_amplitude α N (u (x,tp)) hα.1 hN]
  obtain ⟨hψP,hΨP,hwP,hbudgetP⟩ := sobolev_profile_from_unit_ball p y hr ψn Ψn
    (hψn.mono_measure (Measure.restrict_mono h23 le_rfl))
    (hΨn.mono_measure (Measure.restrict_mono h23 le_rfl))
    (PParabolic.FunctionSpaces.Internal.CompactSobolev.weakGradient_mono h23 hwψn) C0 hGbound
  have hφ : ContDiff ℝ (⊤ : ℕ∞) φ := by
    apply hφn.comp
    change ContDiff ℝ (⊤ : ℕ∞) (fun x : PParabolic.Space n => yi+r⁻¹ • x)
    fun_prop
  have hcφ : HasCompactSupport φ := by
    change HasCompactSupport (φn ∘ i)
    rw [hi]
    exact hcφn.comp_homeomorph e.symm
  have hsφ : tsupport φ ⊆ PParabolic.FunctionSpaces.quantitativePhysicalBall y (2*r) := by
    change tsupport (φn ∘ i) ⊆ _
    rw [hi,tsupport_comp_eq_preimage]
    intro x hx
    have hh' : i x∈tsupport φn := by rw [hi]; exact hx
    have hh : i x∈PParabolic.euclideanBall (n := n) 2 := hsφn hh' 
    have hd := Set.ext_iff.mp (hDom 2) x
    simpa only [mul_comm r 2] using hd.mp hh
  have hφbounds (x) : 0 ≤ φ x ∧ φ x ≤ 1 ∧
      ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (fun z : PParabolic.Space n × ℝ => φ z.1) (x,0)‖ ≤ K/r := by
    refine ⟨(hφn01 (i x)).1,(hφn01 (i x)).2,?_⟩
    rw [(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.stationary_test_derivatives hφ (x,0)).1]
    change ‖PParabolic.FunctionSpaces.smoothSpatialGradient (φn ∘ PParabolic.Equation.LocalEnergy.Scaling.affineSpace yi r⁻¹) x‖ ≤ _
    rw [smoothSpatialGradient_comp_affine yi r⁻¹ hφn x,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
    exact (mul_le_mul_of_nonneg_left (hgradn' (i x)) (inv_pos.mpr hr).le).trans_eq (div_eq_inv_mul K r).symm
  have hφone : ∀ x∈PParabolic.FunctionSpaces.quantitativePhysicalBall y r, φ x=1 := by
    intro x hx
    apply hφn1 (i x)
    have hd := Set.ext_iff.mp (hDom 1) x
    exact hd.mpr (by simpa only [mul_one] using hx)
  have htime : tp∈Ioo (s+τ*(cp*α^(p.val+1))/2) (s+τ*(cp*α^(p.val+1))) := by
    constructor
    · have hh := mul_lt_mul_of_pos_left htn.1 hτ
      dsimp only [tp]
      linarith only [hh]
    · exact add_lt_add_right (mul_lt_mul_of_pos_left htn.2 hτ) s
  have hgoodPR : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r)) u tp 1 := by
    apply PParabolic.Regularity.Internal.LocalEnergy.Scaling.l2_lebesgue_slice_of_scaled y s hr hτ hN tn 1
    rwa [hpre3]
  have hgoodPL : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r)) u tp (-1) := by
    apply PParabolic.Regularity.Internal.LocalEnergy.Scaling.l2_lebesgue_slice_of_scaled y s hr hτ hN tn (-1)
    rwa [hpre3]
  refine ⟨φ,tp,Ψ,hφ,hcφ,hsφ,hφbounds,hφone,htime,hgoodPR,hgoodPL,?_,hΨP,?_,?_,?_⟩
  · rw [hψeq]
    exact hψP
  · rw [hψeq]
    exact hwP
  · exact hbudgetP.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) (Real.rpow_nonneg hr.le _)))
  · let An : Set (PParabolic.Space n) := {x | x∈PParabolic.euclideanBall 1 ∧ ψn x=1}
    have hset : i ⁻¹' An = {x | x∈PParabolic.FunctionSpaces.quantitativePhysicalBall y r ∧ ψn (i x)=1} := by
      ext x
      have hd := Set.ext_iff.mp (hDom 1) x
      simpa only [An,mem_preimage,mem_ofPred_eq,mul_one] using and_congr hd Iff.rfl
    have hvolA := PParabolic.Equation.Internal.LocalEnergy.Scaling.volume_preimage_affineSpace yi (inv_pos.mpr hr) An
    have hvolB := PParabolic.Equation.Internal.LocalEnergy.Scaling.volume_preimage_affineSpace yi (inv_pos.mpr hr) (PParabolic.euclideanBall (n := n) 1)
    rw [hset] at hvolA
    rw [hDom,mul_one] at hvolB
    simp_rw [show ∀ x, φ x*(1-min 1 (2*max (α*N/8-u (x,tp)) 0/(α*N/8)))=ψn (i x) by
      intro x
      exact congrFun hψeq x]
    change ENNReal.ofReal (α/8)*volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y r) ≤
      volume {x | x∈PParabolic.FunctionSpaces.quantitativePhysicalBall y r ∧ ψn (i x)=1}
    rw [hvolA,hvolB]
    calc
      _ = ENNReal.ofReal (((r⁻¹)^n)⁻¹)*(ENNReal.ofReal (α/8)*volume (PParabolic.euclideanBall (n := n) 1)) := by ac_rfl
      _ ≤ _ := mul_le_mul' le_rfl hplateau
end Wiener.LocalEnergy.Degenerate

namespace Wiener.LocalEnergy.Degenerate
open Wiener.Evolution
/-- Initial L2 paths, endpoint negative tests, a later separator and the factor-four clock. -/
private theorem exists_trace_testing_separator_and_quarter_clock {n : ℕ} (_hn : 2 ≤ n)
    (p : PParabolic.Exponent) (_hp : 2 < p.val) :
    ∃ cp a Cp : ℝ, 0 < cp ∧ 0 < a ∧ 0 < Cp ∧
    ∀ α : ℝ, α ∈ Ioo 0 1 → ∃ (C c κ : ℝ) (M0 : ℕ),
    0 < C ∧ 0 < c ∧ 0 < κ ∧ 0 < M0 ∧
    let S0 := cp*α^(p.val+1)
    ∀ M : ℕ, M0 ≤ M →
    let T := (2:ℝ)^(1+(M:ℝ)*(p.val-2))
    let Qκ := fun t : ℝ => (Real.exp (κ*(p.val-2)*t)-1)/(κ*(p.val-2))
    let TD := S0+Qκ (c^(2-p.val)*7*T/2)
    let μ := c*(2:ℝ)^(-(M:ℝ)-1)*Real.exp (-κ*c^(2-p.val)*7*T/2)
    2 ≤ TD ∧ 0 < μ ∧ S0+Qκ (c^(2-p.val)*3*T) ≤ TD/4 ∧
    ∀ (N r s : ℝ) (y : PParabolic.Space n), 0 < N → 0 < r →
    let D := TD*N^(2-p.val)*r^p.val
    let S := S0*N^(2-p.val)*r^p.val
    let L := α*N/8
    let B := fun ρ : ℝ => {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < ρ}
    ∀ U : Set (PParabolic.Space n × ℝ), IsOpen U → B (4*r) ×ˢ Ioo s (s+D) ⊆ U →
    ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (u0 : PParabolic.Space n → ℝ),
    PParabolic.IsWeakSupersolutionWith p U u G →
    (∀ᵐ z ∂volume.restrict U, 0 ≤ u z) → MemLp u ∞ (volume.restrict U) →
    (∀ ρ : ℝ, 0 < ρ → ρ < 4*r →
      MemLp u0 2 (volume.restrict (B ρ)) ∧
      ∀ b : ℝ, s < b → b < s+D → ∃ P : PParabolic.FunctionSpaces.Evolution.HPath (B ρ) s b,
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure s b,
          (P.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (B ρ)] fun x => u (x,t.val)) ∧
        (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime s b, t.val=s →
          (P t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (B ρ)] u0)) →
    ENNReal.ofReal α*volume (B r) ≤ volume {x : PParabolic.Space n | x ∈ B r ∧ N < u0 x} →
    (∀ ρ : ℝ, 0 < ρ → ρ < 4*r →
      Tendsto (fun t => eLpNorm (fun x => u (x,t)-u0 x) 2 (volume.restrict (B ρ)))
        (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s (s+D)) (𝓝 0)) ∧
    (∀ b : ℝ, s < b → b ≤ s+D → ∀ (P : PParabolic.FunctionSpaces.Evolution.HPath (B (3*r)) s b),
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure s b,
        (P.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (B (3*r))] fun x => u (x,t.val)) →
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime s b, t.val=s →
        (P t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (B (3*r))] u0) →
      ∀ (φ : PParabolic.Space n → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ B (2*r) → (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) →
      ∀ k : ℝ, 0 < k → ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime s b,
      (∫⁻ x in B (2*r), ENNReal.ofReal ((φ x)^p.val*(max (k-P t x) 0)^2)) +
        ENNReal.ofReal a*(∫⁻ z in B (2*r) ×ˢ Ioo s t.val,
          ENNReal.ofReal ((φ z.1)^p.val*‖if u z < k then -G z else 0‖^p.val)) ≤
      (∫⁻ x in B (2*r), ENNReal.ofReal ((φ x)^p.val*(max (k-u0 x) 0)^2)) +
        ENNReal.ofReal Cp*(∫⁻ z in B (2*r) ×ˢ Ioo s t.val,
          ENNReal.ofReal ((max (k-u z) 0)^p.val*
            ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (fun z : PParabolic.Space n × ℝ => φ z.1) z‖^p.val))) ∧
    (∃ (φ : PParabolic.Space n → ℝ) (tstar : ℝ) (Ψ : PParabolic.Space n → PParabolic.HilbertVec n),
      ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ B (2*r) ∧
      (∀ x, 0 ≤ φ x ∧ φ x ≤ 1 ∧
        ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (fun z : PParabolic.Space n × ℝ => φ z.1) (x,0)‖ ≤ Cp/r) ∧
      (∀ x ∈ B r, φ x=1) ∧
      tstar ∈ Ioo (s+S/2) (s+S) ∧
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (B (3*r)) u tstar 1 ∧
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (B (3*r)) u tstar (-1) ∧
      let ψ := fun x => φ x*(1-min 1 (2*max (L-u (x,tstar)) 0/L))
      MemLp ψ p.q (volume.restrict (B (2*r))) ∧
      MemLp Ψ p.q (volume.restrict (B (2*r))) ∧
      PParabolic.FunctionSpaces.HasWeakGradientOn (B (2*r)) ψ (fun x => (Ψ x).toVec) ∧
      (∫⁻ x in B (2*r), ENNReal.ofReal (‖Ψ x‖^p.val)) ≤ ENNReal.ofReal (C*r^((n:ℝ)-p.val)) ∧
      ENNReal.ofReal (α/8)*volume (B r) ≤ volume {x : PParabolic.Space n | x ∈ B r ∧ ψ x=1}) ∧
    Ioo (s+D/4) (s+D) ⊆
      Ioo (s+N^(2-p.val)*r^p.val*(S0+Qκ (c^(2-p.val)*3*T)))
        (s+N^(2-p.val)*r^p.val*(S0+Qκ (c^(2-p.val)*7*T/2))) ∧
    (∀ᵐ z ∂volume.restrict (B (2*r) ×ˢ Ioo (s+D/4) (s+D)), μ*N ≤ u z) ∧
    (∀ᵐ z ∂volume.restrict (B (2*r) ×ˢ Ioo (s+D/2) (s+D)), μ*N ≤ u z) := by
  have hn := _hn
  have hp := _hp
  obtain ⟨A,K,hA,hK,hSep⟩ := exists_physical_small_clock_separator hn p hp
  obtain ⟨CE,hCE,hEnd⟩ := exists_physical_hpath_negative_truncation_endpoint_constant p
  obtain ⟨Cn,hCn,hBands⟩ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_band_receiver_and_inverse_clock_chain (n := n) hn
  obtain ⟨J,centers,radii,tops,η,Cvol,cpB,Ccut,Cenergy,
    hJ,hη,hCvol,hcpB,hCcut,hCenergy,_hgeo,_htop,_hcover,_hrecv,hBandsα⟩ := hBands p hp
  obtain ⟨β,cp,hβ,hcp,hcpA,hSidentity⟩ :=
    exists_band_fraction_with_small_initial_clock p hp cpB A hcpB hA
  let Cp := CE+K+1
  have hCp : 0 < Cp := by dsimp only [Cp]; linarith only [hCE,hK]
  have hKle : K ≤ Cp := by dsimp only [Cp]; linarith only [hCE]
  have hEle : CE ≤ Cp := by dsimp only [Cp]; linarith only [hK]
  refine ⟨cp,1,Cp,hcp,by norm_num,hCp,?_⟩
  intro α hα
  let δ := β*α
  have hδ : δ ∈ Ioo 0 1 := ⟨mul_pos hβ.1 hα.1,
    (mul_lt_mul_of_pos_right hβ.2 hα.1).trans (by simpa only [one_mul] using hα.2)⟩
  have hδα : δ ≤ α := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hβ.2.le hα.1.le
  obtain ⟨C,c,c1,ν,κ,M0,hC,hc,hc1,hν,hκ,hκeq,hM0,hDepth⟩ := hBandsα δ hδ
  obtain ⟨_hPoincare,hDepth⟩ := hDepth
  obtain ⟨Cs,hCs,hSepα⟩ := hSep cp hcp hcpA α hα
  refine ⟨Cs,c,κ,M0,hCs,hc,hκ,hM0,?_⟩
  dsimp only
  intro M hM
  obtain ⟨hTid,hTD,hμ,hplace4,_hplace2,_hsmall,hForN⟩ := hDepth M hM
  have hS0 : cpB*δ^(p.val+1)=cp*α^(p.val+1) := hSidentity α hα.1.le
  rw [hTid] at hTD hμ hplace4 hForN
  rw [hS0] at hTD hplace4 hForN
  let T : ℝ := (2:ℝ)^(1+(M:ℝ)*(p.val-2))
  let Qκ : ℝ → ℝ := fun t => (Real.exp (κ*(p.val-2)*t)-1)/(κ*(p.val-2))
  let S0 := cp*α^(p.val+1)
  let TD := S0+Qκ (c^(2-p.val)*7*T/2)
  let μ := c*(2:ℝ)^(-(M:ℝ)-1)*Real.exp (-κ*c^(2-p.val)*7*T/2)
  change 2 ≤ TD at hTD
  change 0 < μ at hμ
  change S0+Qκ (c^(2-p.val)*3*T) ≤ TD/4 at hplace4
  have hTDpos : 0 < TD := lt_of_lt_of_le (by norm_num) hTD
  have hTpos : 0 < T := Real.rpow_pos_of_pos (by norm_num) _
  have hQlo : 0 < Qκ (c^(2-p.val)*3*T) := by
    have hden : 0 < κ*(p.val-2) := mul_pos hκ (sub_pos.mpr hp)
    have harg : 0 < c^(2-p.val)*3*T := by positivity
    exact div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hden harg))) hden
  have hSH : S0 < TD := by linarith only [hplace4,hQlo,hTDpos]
  refine ⟨hTD,hμ,hplace4,?_⟩
  intro N r s y hN hr U hU hcontain u G u0 hu hnon hbound hpaths hdonor
  let τ := N^(2-p.val)*r^p.val
  let D := TD*N^(2-p.val)*r^p.val
  have hτ : 0 < τ := mul_pos (Real.rpow_pos_of_pos hN _) (Real.rpow_pos_of_pos hr _)
  have hD : 0 < D := mul_pos (mul_pos hTDpos (Real.rpow_pos_of_pos hN _)) (Real.rpow_pos_of_pos hr _)
  have hDtime : D=τ*TD := by dsimp only [D,τ]; ring
  have hsTop : s < s+D := lt_add_of_pos_right s hD
  have htrace : ∀ ρ : ℝ, 0 < ρ → ρ < 4*r →
      Tendsto (fun t => eLpNorm (fun x => u (x,t)-u0 x) 2
        (volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall y ρ)))
        (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s (s+D)) (𝓝 0) := by
    intro ρ hρ hρr
    exact Weak.Trace.initial_l2_trace_of_local_hpaths hsTop u u0 (hpaths ρ hρ hρr).2
  let uf : PParabolic.Space n × ℝ → ℝ := fun z => if z.2=s then u0 z.1 else u z
  have hae : u =ᵐ[volume] uf := by
    filter_upwards [Weak.Trace.ae_spacetime_time_ne (n := n) s] with z hz
    exact (if_neg hz).symm
  have haeU := hae.filter_mono (ae_mono (Measure.restrict_le_self : volume.restrict U ≤ volume))
  have hufraw := (Wiener.LocalEnergy.Weak.Raw.IsWeakSupersolutionOn.congr_ae_global (hu := hu) hae)
  have hufnon : ∀ᵐ z ∂volume.restrict U, 0 ≤ uf z := by
    filter_upwards [hnon,haeU] with z hz he
    rwa [← he]
  have hufbound := hbound.ae_eq haeU
  let b := (s+(s+D))/2
  have hsb : s < b := by dsimp only [b]; linarith only [hD]
  have hbTop : b < s+D := by dsimp only [b]; linarith only [hD]
  obtain ⟨P,hP,hP0⟩ := (hpaths (3*r) (by positivity) (by linarith only [hr])).2 b hsb hbTop
  have hPuf : ∀ᵐ a ∂PParabolic.FunctionSpaces.Evolution.timeMeasure s b,
      (P.interior a : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r))]
        fun x => uf (x,a.val) := by
    filter_upwards [hP] with a ha
    simpa only [PParabolic.FunctionSpaces.quantitativePhysicalBall,uf,if_neg a.property.1.ne'] using ha
  have huf0 : (fun x => uf (x,s)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r))]
      (P (PParabolic.FunctionSpaces.Evolution.initialTime hsb) : PParabolic.Space n → ℝ) := by
    simpa only [PParabolic.FunctionSpaces.quantitativePhysicalBall,uf,if_pos rfl] using (hP0 (PParabolic.FunctionSpaces.Evolution.initialTime hsb) rfl).symm
  have hslicef := Weak.Trace.initial_l2_lebesgue_slice_of_hpath hsb P uf hPuf huf0
  have hdonorf : ENNReal.ofReal α*volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y r) ≤
      volume {x | x∈PParabolic.FunctionSpaces.quantitativePhysicalBall y r ∧ N<uf (x,s)} := by
    simpa only [PParabolic.FunctionSpaces.quantitativePhysicalBall,uf,if_pos rfl] using hdonor
  have hcontain' : PParabolic.FunctionSpaces.quantitativePhysicalBall y (4*r) ×ˢ Ioo s (s+τ*TD) ⊆ U := by
    change {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 4*r} ×ˢ Ioo s (s+D) ⊆ U at hcontain
    simpa only [PParabolic.FunctionSpaces.quantitativePhysicalBall,hDtime] using hcontain
  have hsepResult := hSepα N r s y hN hr TD hSH U hU hcontain' uf G
    hufraw hufnon hufbound hslicef hdonorf
  obtain ⟨φ,tstar,Ψ,hφ,hcφ,hsφ,hφbounds,hφone,htstar,hgoodR,hgoodL,hψ,hΨ,hw,hbudget,hplateau⟩ := hsepResult
  have hSpos : 0 < τ*S0 := mul_pos hτ (mul_pos hcp (Real.rpow_pos_of_pos hα.1 _))
  have htstars : s < tstar := by linarith only [htstar.1,hSpos]
  have hfilled (x : PParabolic.Space n) : uf (x,tstar)=u (x,tstar) := if_neg htstars.ne'
  simp_rw [hfilled] at hψ hw hplateau
  have hgoodR' := l2_lebesgue_slice_remove_initial_value (PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r))
    u u0 s tstar 1 htstars.ne' one_ne_zero hgoodR
  have hgoodL' := l2_lebesgue_slice_remove_initial_value (PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r))
    u u0 s tstar (-1) htstars.ne' (by norm_num) hgoodL
  have hSepFinal : ∃ (φ : PParabolic.Space n → ℝ) (tstar : ℝ) (Ψ : PParabolic.Space n → PParabolic.HilbertVec n),
      ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ PParabolic.FunctionSpaces.quantitativePhysicalBall y (2*r) ∧
      (∀ x, 0 ≤ φ x ∧ φ x ≤ 1 ∧ ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (fun z : PParabolic.Space n × ℝ => φ z.1) (x,0)‖ ≤ Cp/r) ∧
      (∀ x∈PParabolic.FunctionSpaces.quantitativePhysicalBall y r, φ x=1) ∧
      tstar∈Ioo (s+S0*N^(2-p.val)*r^p.val/2) (s+S0*N^(2-p.val)*r^p.val) ∧
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r)) u tstar 1 ∧
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r)) u tstar (-1) ∧
      let ψ := fun x => φ x*(1-min 1 (2*max (α*N/8-u (x,tstar)) 0/(α*N/8)))
      MemLp ψ p.q (volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall y (2*r))) ∧
      MemLp Ψ p.q (volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall y (2*r))) ∧
      PParabolic.FunctionSpaces.HasWeakGradientOn (PParabolic.FunctionSpaces.quantitativePhysicalBall y (2*r)) ψ (fun x => (Ψ x).toVec) ∧
      (∫⁻ x in PParabolic.FunctionSpaces.quantitativePhysicalBall y (2*r), ENNReal.ofReal (‖Ψ x‖^p.val)) ≤ ENNReal.ofReal (Cs*r^((n:ℝ)-p.val)) ∧
      ENNReal.ofReal (α/8)*volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y r) ≤
        volume {x | x∈PParabolic.FunctionSpaces.quantitativePhysicalBall y r ∧ ψ x=1} := by
    refine ⟨φ,tstar,Ψ,hφ,hcφ,hsφ,?_,hφone,?_,hgoodR',hgoodL',hψ,hΨ,hw,hbudget,hplateau⟩
    · intro x
      exact ⟨(hφbounds x).1,(hφbounds x).2.1,
        (hφbounds x).2.2.trans (div_le_div_of_nonneg_right hKle hr.le)⟩
    · have hS : τ*(cp*α^(p.val+1))=S0*N^(2-p.val)*r^p.val := by dsimp only [τ,S0]; ring
      change tstar∈Ioo (s+τ*(cp*α^(p.val+1))/2) (s+τ*(cp*α^(p.val+1))) at htstar
      simpa only [hS] using htstar
  have hQopen : IsOpen (PParabolic.FunctionSpaces.quantitativePhysicalBall y (r*4) ×ˢ Ioo s (s+τ*TD)) :=
    (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall y (r*4)).prod isOpen_Ioo
  have hQsub : PParabolic.FunctionSpaces.quantitativePhysicalBall y (r*4) ×ˢ Ioo s (s+τ*TD) ⊆ U := by
    simpa only [mul_comm r 4] using hcontain'
  have hraw := PParabolic.IsWeakSupersolutionWith.restrict_open hufraw hQsub hQopen
  have hscale : τ*N^(p.val-2)/r^p.val=1 := by
    dsimp only [τ]
    rw [mul_assoc,mul_comm (r^p.val) _,← mul_assoc,PParabolic.Regularity.Internal.LocalEnergy.Degenerate.intrinsic_time_amplitude_balance p.val N hN,one_mul]
    exact div_self (Real.rpow_pos_of_pos hr p.val).ne'
  let v := PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s r τ N uf
  let Gn := PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y s r τ N G
  have hvraw : PParabolic.IsWeakSupersolutionWith p (PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo 0 TD) v Gn := by
    apply PParabolic.Regularity.Internal.LocalEnergy.Scaling.raw_supersolution_scaled_ball p y s hr hτ hN hscale
    simpa only [mul_zero,add_zero] using hraw
  obtain ⟨hvnon,hvbound⟩ := PParabolic.Regularity.Internal.LocalEnergy.Scaling.scaled_nonneg_memLp_on_ball y s hr hτ hN 4 TD uf
    (hufnon.filter_mono (ae_mono (Measure.restrict_mono hQsub le_rfl)))
    (hufbound.mono_measure (Measure.restrict_mono hQsub le_rfl))
  have hpre3 : PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r ⁻¹' PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r)=PParabolic.euclideanBall (n := n) 3 := by
    simpa only [mul_comm r 3] using PParabolic.Equation.Internal.LocalEnergy.Scaling.affineSpace_preimage_ball y hr 3
  have hvbottom : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.euclideanBall (n := n) 3) v 0 1 := by
    have hh := PParabolic.Regularity.Internal.LocalEnergy.Scaling.l2_lebesgue_slice_scaled y s hr hτ N 0 1
      (PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r)) uf (by simpa only [PParabolic.FunctionSpaces.quantitativePhysicalBall,mul_zero,add_zero] using hslicef)
    rwa [hpre3] at hh
  have hlevelα := PParabolic.Regularity.Internal.LocalEnergy.Scaling.initial_donor_affine y s τ α N hr hN uf hdonorf
  have hlevelδ : ENNReal.ofReal δ*volume (PParabolic.euclideanBall (n := n) 1) ≤
      volume {x | x∈PParabolic.euclideanBall 1 ∧ 1<v (x,0)} :=
    (mul_le_mul' (ENNReal.ofReal_le_ofReal hδα) le_rfl).trans hlevelα
  have hUnbox : PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo 0 (1^(2-p.val)*TD) ⊆
      PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo 0 TD := by
    simp only [Real.one_rpow,one_mul,subset_refl]
  have hband := hForN 1 zero_lt_one _ ((PParabolic.Analysis.isOpen_euclideanBall 4).prod isOpen_Ioo)
    hUnbox v Gn hvraw hvnon hvbound hvbottom hlevelδ
  rcases hband with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hquarter⟩
  have hqn : ∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall (n := n) 2 ×ˢ Ioo (TD/4) TD), μ ≤ v z := by
    simpa only [Real.one_rpow,one_mul,mul_one] using hquarter
  have hback := PParabolic.Regularity.Internal.LocalEnergy.Scaling.receiver_order_affine y s hr hτ hN (TD/4) TD μ uf hqn
  have hlo : s+τ*(TD/4)=s+D/4 := by rw [hDtime]; ring
  have hhi : s+τ*TD=s+D := by rw [hDtime]
  have hquarterf : ∀ᵐ z ∂volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall y (2*r) ×ˢ Ioo (s+D/4) (s+D)), μ*N ≤ uf z := by
    simpa only [mul_comm r 2,hlo,hhi] using hback
  have hquarterFinal : ∀ᵐ z ∂volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall y (2*r) ×ˢ Ioo (s+D/4) (s+D)), μ*N ≤ u z := by
    filter_upwards [hquarterf,ae_restrict_mem ((PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall y (2*r)).prod isOpen_Ioo).measurableSet]
      with z hz hzQ
    have hzs : s < z.2 := by linarith only [hzQ.2.1,hD]
    simpa only [uf,if_neg hzs.ne'] using hz
  refine ⟨htrace,?_,hSepFinal,?_,hquarterFinal,?_⟩
  · intro b hsb hbD P hP hP0 φ hφ hcφ hsφ hφ01 k hk t
    have he := hEnd n r s (s+D) y hr U hU hcontain u G u0 hu hnon b hsb hbD
      P hP hP0 φ hφ hcφ hsφ hφ01 k hk t
    have hh := he.trans (add_le_add le_rfl (mul_le_mul' (ENNReal.ofReal_le_ofReal hEle) le_rfl))
    simp only [ENNReal.ofReal_one,one_mul]
    exact hh
  · intro t ht
    have hleft := mul_le_mul_of_nonneg_left hplace4 hτ.le
    constructor
    · change s+τ*(S0+Qκ (c^(2-p.val)*3*T)) < t
      have htt : s+D/4 < t := ht.1
      rw [hDtime] at htt
      linarith only [hleft,htt]
    · change t < s+τ*TD
      have htt : t<s+D := ht.2
      simpa only [hDtime] using htt
  · apply hquarterFinal.filter_mono
    apply ae_mono
    apply Measure.restrict_mono _ le_rfl
    apply Set.prod_mono_right
    apply Ioo_subset_Ioo _ le_rfl
    linarith only [hD]
end Wiener.LocalEnergy.Degenerate
