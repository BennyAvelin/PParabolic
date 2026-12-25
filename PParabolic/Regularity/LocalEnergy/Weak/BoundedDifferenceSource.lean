/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import Mathlib.Analysis.Calculus.Deriv.Prod
public import PParabolic.Equation.Weak.RawOpen
public import PParabolic.Equation.Weak.DifferenceTruncation
public import PParabolic.Equation.Weak.AveragedResidual.Pairing
public import PParabolic.Equation.Weak.Density.Nonnegative
import PParabolic.Analysis.BanachLpMollification
import PParabolic.Equation.Weak.WeakMinLimit
import PParabolic.Equation.Weak.Renormalized.RawAverages
import PParabolic.Regularity.Continuity.LocalSourceBounds
import PParabolic.Equation.Weak.SignedTruncationSource
import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.SmoothDensity.Localization
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import PParabolic.FunctionSpaces.GelfandTriple.GelfandTimeSmoothing
import PParabolic.Equation.Operator.Euler.FluxCalculus
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.Density
end Wiener.LocalEnergy.Weak.Density
namespace Wiener.LocalEnergy.Weak.HasEnergyOn
end Wiener.LocalEnergy.Weak.HasEnergyOn
namespace Wiener.LocalEnergy.Weak.Raw
end Wiener.LocalEnergy.Weak.Raw
namespace Wiener.LocalEnergy.Weak.Raw.HasEnergyOnOpen
end Wiener.LocalEnergy.Weak.Raw.HasEnergyOnOpen
namespace Wiener.LocalEnergy.Weak.Raw.IsWeakSupersolutionOn
end Wiener.LocalEnergy.Weak.Raw.IsWeakSupersolutionOn

public section
noncomputable section
open Set MeasureTheory
open scoped Topology
namespace Wiener.LocalEnergy.Weak

/-- A compact unit-window kernel has support in the corresponding scaled window. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.scaledCompactKernel_support_subset {κ : ℝ → ℝ} {h : ℝ} (hh : 0 < h)
    (hκ : tsupport κ ⊆ Icc (-1) 1) :
    Function.support (fun t : ℝ => h⁻¹ * κ (t / h)) ⊆ Icc (-h) h := by
  intro t ht
  have hne : h⁻¹ * κ (t / h) ≠ 0 := Function.mem_support.mp ht
  by_contra hnot
  have hbad : t < -h ∨ h < t := by simpa only [mem_Icc, not_and_or, not_le] using hnot
  have hgt : h < |t| := by
    rcases hbad with hleft | hright
    · rw [abs_of_neg (lt_trans hleft (neg_neg_of_pos hh))]
      linarith
    · rw [abs_of_pos (lt_trans hh hright)]
      exact hright
  have hratio : 1 < |t / h| := by
    rw [abs_div, abs_of_pos hh]
    exact (one_lt_div hh).2 hgt
  have hnotS : t / h ∉ tsupport κ := by
    intro hS
    have hbounds := hκ hS
    have habs : |t / h| ≤ 1 := abs_le.mpr hbounds
    exact (not_lt_of_ge habs) hratio
  have hval : κ (t / h) = 0 := by
    by_contra hval
    have hs : t / h ∈ Function.support κ := Function.mem_support.mpr hval
    exact hnotS ((subset_tsupport κ) hs)
  exact hne (by simp [hval])

/-- A time convolution of a zero extension agrees on an inner compact set with
convolution of the original representative when the translated points remain
inside the open source. This is the common locality step for scalar and vector
coefficients. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.compact_time_convolution_zero_extension_locality
    {n : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {U C C' : Set (PParabolic.Space n × ℝ)} (hC' : C' ⊆ U) {h : ℝ} {k : ℝ → ℝ}
    (hk : Function.support k ⊆ Icc (-h) h)
    (hbuffer : ∀ z ∈ C, ∀ t, |t| ≤ h → (z.1, z.2 - t) ∈ C')
    (f : PParabolic.Space n × ℝ → X) :
    ∀ z ∈ C,
      (∫ t : ℝ, k t • (U.indicator f) (z.1, z.2-t)) =
        ∫ t : ℝ, k t • f (z.1, z.2-t) := by
  intro z hz
  apply integral_congr_ae
  filter_upwards [] with t
  by_cases hkt : k t = 0
  · simp [hkt]
  · have hts : t ∈ Function.support k := Function.mem_support.mpr hkt
    have ht : |t| ≤ h := abs_le.mpr (hk hts)
    have hy : (z.1, z.2-t) ∈ U := hC' (hbuffer z hz t ht)
    rw [Set.indicator_of_mem hy]

end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
open ContinuousLinearMap Filter
open scoped ENNReal Convolution

/-- Probability Jensen and Tonelli give the BanachLpMollification average
bound on the original general carrier. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.probability_average_eLpNorm_le {A B X : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {μ : Measure A} {ν : Measure B} [SFinite μ] [IsProbabilityMeasure ν]
    (p : PParabolic.Exponent) {F : A × B → X}
    (hF : AEStronglyMeasurable F (μ.prod ν)) {C : ℝ≥0∞}
    (hC : ∀ᵐ s ∂ν, eLpNorm (fun t => F (t, s)) p.q μ ≤ C) :
    eLpNorm (fun t => ∫ s, F (t, s) ∂ν) p.q μ ≤ C := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal
    (show p.q ≠ 0 from ne_of_gt (ENNReal.ofReal_pos.mpr p.pos))
    (show p.q ≠ ∞ from ENNReal.ofReal_ne_top) hF.integral_prod_right', p.q_toReal, one_div]
  apply (ENNReal.rpow_inv_le_iff p.pos).2
  calc
    ∫⁻ t, ‖∫ s, F (t, s) ∂ν‖ₑ ^ p.val ∂μ ≤
        ∫⁻ t, ∫⁻ s, ‖F (t, s)‖ₑ ^ p.val ∂ν ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hF.prodMk_left] with t ht
      have hn : ‖∫ s, F (t, s) ∂ν‖ₑ ≤ eLpNorm (fun s => F (t, s)) p.q ν :=
        (enorm_integral_le_lintegral_enorm _).trans
          (by simpa only [eLpNorm_one_eq_lintegral_eNorm ht] using
            eLpNorm_le_eLpNorm_of_exponent_le (μ := ν) (f := fun s => F (t,s)) (show 1 ≤ p.q from Fact.out))
      convert ENNReal.rpow_le_rpow hn p.pos.le using 1
      rw [eLpNorm_eq_eLpNorm'
        (show p.q ≠ 0 from ne_of_gt (ENNReal.ofReal_pos.mpr p.pos))
        (show p.q ≠ ∞ from ENNReal.ofReal_ne_top) ht,
        p.q_toReal, ← lintegral_rpow_eNorm_eq_rpow_eLpNorm' p.pos]
    _ = ∫⁻ s, ∫⁻ t, ‖F (t, s)‖ₑ ^ p.val ∂μ ∂ν :=
      lintegral_lintegral_swap (hF.enorm.pow_const _)
    _ ≤ ∫⁻ _s, C ^ p.val ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [hC,hF.prodMk_right] with s hs hm
      rw [eLpNorm_eq_eLpNorm' (show p.q ≠ 0 from ne_of_gt (ENNReal.ofReal_pos.mpr p.pos))
        (show p.q ≠ ∞ from ENNReal.ofReal_ne_top) hm, p.q_toReal] at hs
      rw [lintegral_rpow_enorm_eq_rpow_eLpNorm' p.pos]
      exact ENNReal.rpow_le_rpow hs p.pos.le
    _ = C ^ p.val := by simp only [lintegral_const, measure_univ, mul_one]

/-- The time shear preserves the original joint product measure, including
nonseparable Banach-valued almost-everywhere representatives. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.aestronglyMeasurable_joint_time_sub {α X : Type*} [MeasurableSpace α]
    [NormedAddCommGroup X] (μ : Measure α) [SFinite μ] (ν : Measure ℝ) [SFinite ν]
    {f : α × ℝ → X} (hf : AEStronglyMeasurable f (μ.prod volume)) :
    AEStronglyMeasurable (fun z : (α × ℝ) × ℝ => f (z.1.1, z.1.2-z.2))
      ((μ.prod volume).prod ν) := by
  have hAssoc := measurePreserving_prodAssoc μ (volume : Measure ℝ) ν
  have hAssocInv := hAssoc.symm MeasurableEquiv.prodAssoc
  have hShear := hAssocInv.comp
    (((MeasurePreserving.id μ).prod (measurePreserving_sub_prod (volume : Measure ℝ) ν)).comp hAssoc)
  have ht := hf.comp_fst.comp_measurePreserving hShear
  exact ht

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.compact_scalar_kernel_probability {κ : ℝ → ℝ} (hc : Continuous κ)
    (hs : HasCompactSupport κ) (hn : ∀ s, 0 ≤ κ s) (hi : ∫ s, κ s = 1) :
    IsProbabilityMeasure (volume.withDensity (fun s => ENNReal.ofReal (κ s))) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hc.integrable_of_hasCompactSupport hs)
      (Eventually.of_forall hn), hi, ENNReal.ofReal_one]

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.compact_scalar_kernel_integral {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {κ : ℝ → ℝ} (hc : Continuous κ) (hn : ∀ s, 0 ≤ κ s) (g : ℝ → X) :
    (∫ s, g s ∂(volume.withDensity (fun s => ENNReal.ofReal (κ s)))) =
      ∫ s, κ s • g s := by
  rw [integral_withDensity_eq_integral_toReal_smul hc.measurable.ennreal_ofReal
    (Eventually.of_forall fun s => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hn _)]

/-- Literal fiberwise time convolution contracts the full spacetime Lp norm
and belongs to that class. No space-time representative is changed. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.memLp_joint_time_convolution {α X : Type*} [MeasurableSpace α]
    [NormedAddCommGroup X] [NormedSpace ℝ X] (μ : Measure α) [SFinite μ]
    (p : PParabolic.Exponent) {f : α × ℝ → X} (hf : MemLp f p.q (μ.prod volume))
    {κ : ℝ → ℝ} (hc : Continuous κ) (hs : HasCompactSupport κ)
    (hn : ∀ s, 0 ≤ κ s) (hi : ∫ s, κ s = 1) :
    MemLp (fun z : α × ℝ => ∫ s, κ s • f (z.1,z.2-s)) p.q (μ.prod volume) ∧
      eLpNorm (fun z : α × ℝ => ∫ s, κ s • f (z.1,z.2-s)) p.q (μ.prod volume) ≤
        eLpNorm f p.q (μ.prod volume) := by
  let ν := volume.withDensity (fun s => ENNReal.ofReal (κ s))
  let : IsProbabilityMeasure ν := PParabolic.Regularity.Internal.LocalEnergy.Weak.compact_scalar_kernel_probability hc hs hn hi
  have hprod := PParabolic.Regularity.Internal.LocalEnergy.Weak.aestronglyMeasurable_joint_time_sub μ ν hf.aestronglyMeasurable
  have hshift (s : ℝ) : MeasurePreserving (fun z : α × ℝ => (z.1,z.2-s))
      (μ.prod volume) (μ.prod volume) := by
    simpa only [sub_eq_add_neg] using PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.spatialTimeTranslate_measurePreserving μ (-s)
  have hbound := PParabolic.Regularity.Internal.LocalEnergy.Weak.probability_average_eLpNorm_le p hprod
    (C := eLpNorm f p.q (μ.prod volume)) (Eventually.of_forall fun s =>
      (eLpNorm_comp_measurePreserving hf.aestronglyMeasurable (hshift s)).le)
  have heq (z : α × ℝ) : (∫ s, f (z.1,z.2-s) ∂ν) = ∫ s, κ s • f (z.1,z.2-s) :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.compact_scalar_kernel_integral hc hn _
  have hmeas := hprod.integral_prod_right'
  simp_rw [heq] at hbound hmeas
  exact ⟨(memLp_iff_eLpNorm_of_ne_zero p.q_ne_zero).2 (hbound.trans_lt hf.eLpNorm_lt_top), hbound⟩

/-- The literal time convolutions converge in the full joint Lp norm. The
same theorem handles scalar values, physical gradients and original fluxes. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.tendsto_eLpNorm_joint_time_convolution_sub {α X : Type*} [MeasurableSpace α]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (μ : Measure α) [SFinite μ] (p : PParabolic.Exponent)
    {f : α × ℝ → X} (hf : MemLp f p.q (μ.prod volume))
    {κ : ℕ → ℝ → ℝ} {r : ℕ → ℝ}
    (hc : ∀ j, Continuous (κ j)) (hs : ∀ j, HasCompactSupport (κ j))
    (hn : ∀ j s, 0 ≤ κ j s) (hi : ∀ j, ∫ s, κ j s = 1)
    (hr : Tendsto r atTop (𝓝 0)) (hκr : ∀ j s, κ j s ≠ 0 → |s| ≤ r j) :
    Tendsto (fun j => eLpNorm (fun z : α × ℝ =>
      (∫ s, κ j s • f (z.1,z.2-s))-f z) p.q (μ.prod volume)) atTop (𝓝 0) := by
  have hp0 : p.q ≠ 0 := p.q_ne_zero
  have hpt : p.q ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have heq (g : ℝ → X) (hg : AEStronglyMeasurable g volume) : (∫⁻ t, ‖g t‖ₑ ^ p.val) = (eLpNorm g p.q volume)^p.val := by
    rw [eLpNorm_eq_eLpNorm' hp0 hpt hg, p.q_toReal,
      lintegral_rpow_enorm_eq_rpow_eLpNorm' p.pos]
  have hpower : Integrable (fun y => ‖f y‖^p.val) (μ.prod volume) := by
    have hp := hf.norm_rpow hp0 hpt
    exact memLp_one_iff_integrable.mp (by simpa only [p.q_toReal] using hp)
  have hsec := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_memLp_time_fibers μ p hf
  let A := fun j (z : α × ℝ) => ∫ s, κ j s • f (z.1,z.2-s)
  have hA (j : ℕ) : MemLp (A j) p.q (μ.prod volume) :=
    (PParabolic.Regularity.Internal.LocalEnergy.Weak.memLp_joint_time_convolution μ p hf (hc j) (hs j) (hn j) (hi j)).1
  let P := fun j x => ∫⁻ t, ‖A j (x,t)-f (x,t)‖ₑ ^ p.val
  let B := fun x => (2 : ℝ≥0∞)^p.val * ∫⁻ t, ‖f (x,t)‖ₑ ^ p.val
  have hPm (j : ℕ) : AEMeasurable (P j) μ :=
    (((hA j).aestronglyMeasurable.sub hf.aestronglyMeasurable).enorm.pow_const p.val).lintegral_prod_right'
  have hBfin : ∫⁻ x, B x ∂μ ≠ (∞ : ℝ≥0∞) := by
    rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg p.pos.le (by norm_num)),
      ← lintegral_prod _ (hf.aestronglyMeasurable.enorm.pow_const p.val)]
    exact ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg p.pos.le (by norm_num))
      (by simpa only [p.q_toReal] using
        (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp0 hpt hf.eLpNorm_lt_top).ne)
  have hbound (j : ℕ) : P j ≤ᵐ[μ] B := by
    filter_upwards [hsec] with x hx
    have hcsec : MemLp (κ j ⋆[lsmul ℝ ℝ, volume] (fun t => f (x,t))) p.q volume :=
      PParabolic.Analysis.Internal.memLp_convolution p hx (hc j) (hs j) (hn j) (hi j)
    have hcBound := PParabolic.Analysis.Internal.eLpNorm_convolution_le p hx (hc j) (hs j) (hn j) (hi j)
    have hm : AEStronglyMeasurable (fun t => A j (x,t)-f (x,t)) volume :=
      hcsec.aestronglyMeasurable.sub hx.aestronglyMeasurable
    rw [show P j x = (eLpNorm (fun t => A j (x,t)-f (x,t)) p.q volume)^p.val from heq _ hm]
    have hb := eLpNorm_sub_le (μ := volume) (f := fun t => A j (x,t)) (g := fun t => f (x,t)) (show 1 ≤ p.q from Fact.out)
    calc
      _ ≤ (eLpNorm (fun t => A j (x,t)) p.q volume + eLpNorm (fun t => f (x,t)) p.q volume)^p.val :=
        ENNReal.rpow_le_rpow hb p.pos.le
      _ ≤ (2*eLpNorm (fun t => f (x,t)) p.q volume)^p.val := by
        apply ENNReal.rpow_le_rpow _ p.pos.le
        simpa only [A, convolution, lsmul_apply, two_mul] using! add_le_add hcBound le_rfl
      _ = B x := by rw [ENNReal.mul_rpow_of_nonneg _ _ p.pos.le, ← heq _ hx.aestronglyMeasurable]
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun j => P j x) atTop (𝓝 0) := by
    filter_upwards [hsec] with x hx
    have ht := PParabolic.Analysis.Internal.tendsto_eLpNorm_convolution_sub p hx hc hs hn hi hr hκr
    have hrt := (ENNReal.continuous_rpow_const (y := p.val)).tendsto 0 |>.comp ht
    have hm (j : ℕ) : AEStronglyMeasurable (fun t => A j (x,t)-f (x,t)) volume :=
      ((PParabolic.Analysis.Internal.memLp_convolution p hx (hc j) (hs j) (hn j) (hi j)).sub hx).aestronglyMeasurable
    simpa only [P, heq _ (hm _), A, Function.comp_def, convolution, lsmul_apply, ENNReal.zero_rpow_of_pos p.pos] using! hrt
  have hlin : Tendsto (fun j => ∫⁻ x, P j x ∂μ) atTop (𝓝 0) := by
    simpa only [lintegral_zero] using
      tendsto_lintegral_of_dominated_convergence' B hPm hbound hBfin hlim
  have hroot := (ENNReal.continuous_rpow_const (y := 1/p.val)).tendsto 0 |>.comp hlin
  have hprod (j : ℕ) : eLpNorm (fun y => A j y-f y) p.q (μ.prod volume) =
      (∫⁻ x, P j x ∂μ)^(1/p.val) := by
    have hm : AEStronglyMeasurable (fun y => A j y - f y) (μ.prod volume) :=
      ((hA j).sub hf).aestronglyMeasurable
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hm, p.q_toReal]
    exact congrArg (fun z : ℝ≥0∞ => z^(1/p.val))
      (lintegral_prod _ (((hA j).aestronglyMeasurable.sub hf.aestronglyMeasurable).enorm.pow_const p.val))
  simpa only [Function.comp_def, ← hprod, ENNReal.zero_rpow_of_pos (one_div_pos.mpr p.pos)] using hroot

end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
open ContinuousLinearMap Filter
open scoped ENNReal Convolution

/-- Scaling retains all normalization properties of the literal kernel. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.scaledCompactKernel_probability_data {κ : ℝ → ℝ}
    (hc : Continuous κ) (hs : HasCompactSupport κ)
    (hn : ∀ t, 0 ≤ κ t) (hi : ∫ t, κ t = 1) {h : ℝ} (hh : 0 < h) :
    Continuous (fun t : ℝ => h⁻¹*κ (t/h)) ∧
    HasCompactSupport (fun t : ℝ => h⁻¹*κ (t/h)) ∧
    (∀ t : ℝ, 0 ≤ h⁻¹*κ (t/h)) ∧ (∫ t : ℝ, h⁻¹*κ (t/h)) = 1 := by
  have hcomp : HasCompactSupport (fun t : ℝ => κ (t/h)) := by
    simpa only [div_eq_mul_inv, smul_eq_mul, mul_comm] using
      hs.comp_smul (c := h⁻¹) (inv_ne_zero hh.ne')
  refine ⟨continuous_const.mul (hc.comp (continuous_id.div_const h)), ?_,
    (fun t => mul_nonneg (inv_nonneg.mpr hh.le) (hn _)), ?_⟩
  · change HasCompactSupport ((fun _ : ℝ => h⁻¹) * (fun t : ℝ => κ (t/h)))
    exact hcomp.mul_left
  · rw [integral_const_mul, Measure.integral_comp_div κ h, abs_of_pos hh,
      smul_eq_mul, hi, mul_one, inv_mul_cancel₀ hh.ne']

/-- Strong convergence and membership of the prescribed zero-extended time
convolution on an inner compact set, using the original compact buffer. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.compact_time_convolution_memLp_tendsto {n : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] (p : PParabolic.Exponent)
    {U C C' : Set (PParabolic.Space n × ℝ)} (hC : IsCompact C) (hC' : IsCompact C')
    (hCC' : C ⊆ C') (hC'U : C' ⊆ U) {h0 : ℝ} (hh0 : 0 < h0)
    (hbuffer : ∀ z ∈ C, ∀ t : ℝ, |t| ≤ h0 → (z.1,z.2-t) ∈ C')
    {κ : ℝ → ℝ} (hc : Continuous κ) (hs : HasCompactSupport κ)
    (hks : tsupport κ ⊆ Icc (-1) 1) (hn : ∀ t, 0 ≤ κ t) (hi : ∫ t, κ t = 1)
    {f : PParabolic.Space n × ℝ → X} (hf : MemLp f p.q (volume.restrict C')) :
    let kh := fun h t : ℝ => h⁻¹*κ (t/h)
    let A := fun h (z : PParabolic.Space n × ℝ) => ∫ t : ℝ, kh h t • (U.indicator f) (z.1,z.2-t)
    (∀ h ∈ Ioo 0 h0, MemLp (A h) p.q (volume.restrict C)) ∧
    Tendsto (fun h => eLpNorm (fun z => A h z-f z) p.q (volume.restrict C))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let kh := fun h t : ℝ => h⁻¹*κ (t/h)
  let A := fun h (z : PParabolic.Space n × ℝ) => ∫ t : ℝ, kh h t • (U.indicator f) (z.1,z.2-t)
  let v := C'.indicator f
  let B := fun h (z : PParabolic.Space n × ℝ) => ∫ t : ℝ, kh h t • v (z.1,z.2-t)
  have hv : MemLp v p.q volume := (memLp_indicator_iff_restrict hC'.measurableSet.nullMeasurableSet).mpr hf
  have hprops (h : ℝ) (hh : 0 < h) := PParabolic.Regularity.Internal.LocalEnergy.Weak.scaledCompactKernel_probability_data hc hs hn hi hh
  have hB (h : ℝ) (hh : 0 < h) : MemLp (B h) p.q volume := by
    have ht := (PParabolic.Regularity.Internal.LocalEnergy.Weak.memLp_joint_time_convolution (volume : Measure (PParabolic.Space n)) p
      (by simpa only [← Measure.volume_eq_prod] using hv)
      (hprops h hh).1 (hprops h hh).2.1 (hprops h hh).2.2.1 (hprops h hh).2.2.2).1
    simpa only [B, kh, ← Measure.volume_eq_prod] using ht
  have hEq (h : ℝ) (hh : h ∈ Ioo 0 h0) (z : PParabolic.Space n × ℝ) (hz : z ∈ C) :
      B h z = A h z := by
    have hk := PParabolic.Regularity.Internal.LocalEnergy.Weak.scaledCompactKernel_support_subset hh.1 hks
    have hbh : ∀ z ∈ C, ∀ t : ℝ, |t| ≤ h → (z.1,z.2-t) ∈ C' :=
      fun z hz t ht => hbuffer z hz t (ht.trans hh.2.le)
    have hUeq := PParabolic.Regularity.Internal.LocalEnergy.Weak.compact_time_convolution_zero_extension_locality hC'U hk hbh f z hz
    have hCeq := PParabolic.Regularity.Internal.LocalEnergy.Weak.compact_time_convolution_zero_extension_locality (Subset.rfl : C' ⊆ C') hk hbh f z hz
    exact hCeq.trans hUeq.symm
  have hAt (h : ℝ) (hh : h ∈ Ioo 0 h0) : MemLp (A h) p.q (volume.restrict C) := by
    apply ((hB h hh.1).restrict C).ae_eq
    filter_upwards [ae_restrict_mem hC.measurableSet] with z hz
    exact hEq h hh z hz
  have hglobal : Tendsto (fun h => eLpNorm (fun z => B h z-v z) p.q volume)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.tendsto_right_of_positive_sequences
    intro s hsp hst
    have ht := PParabolic.Regularity.Internal.LocalEnergy.Weak.tendsto_eLpNorm_joint_time_convolution_sub (volume : Measure (PParabolic.Space n)) p
      (by simpa only [← Measure.volume_eq_prod] using hv)
      (κ := fun j => kh (s j)) (r := s)
      (fun j => (hprops (s j) (hsp j)).1)
      (fun j => (hprops (s j) (hsp j)).2.1)
      (fun j => (hprops (s j) (hsp j)).2.2.1)
      (fun j => (hprops (s j) (hsp j)).2.2.2) hst
      (fun j t ht => abs_le.mpr (PParabolic.Regularity.Internal.LocalEnergy.Weak.scaledCompactKernel_support_subset (hsp j) hks
        (Function.mem_support.mpr ht)))
    simpa only [← Measure.volume_eq_prod] using ht
  have hlocal : Tendsto (fun h => eLpNorm (fun z => B h z-v z) p.q (volume.restrict C))
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hglobal (fun _ => zero_le)
      (fun _ => eLpNorm_mono_measure _ Measure.restrict_le_self)
  refine ⟨hAt, hlocal.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hh0)] with h hh hhsmall
  apply eLpNorm_congr_ae
  filter_upwards [ae_restrict_mem hC.measurableSet] with z hz
  rw [hEq h ⟨hh, hhsmall⟩ z hz, show v z = f z from indicator_of_mem (hCC' hz) f]

end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
open Filter
open scoped ENNReal BoundedContinuousFunction

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen.sub {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u v : PParabolic.Space n × ℝ → ℝ}
    {G H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G) (hv : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U v H) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U (fun z => u z-v z) (fun z => G z-H z) := by
  refine ⟨hu.1.sub hv.1, hu.2.1.sub hv.2.1, ?_⟩
  intro D hD hc a b hab hDU
  have hEu := hu.2.2 D hD hc a b hab hDU
  have hEv := hv.2.2 D hD hc a b hab hDU
  refine ⟨hEu.value_memLp.sub hEv.value_memLp,
    hEu.gradient_memLp.sub hEv.gradient_memLp, ?_⟩
  have hbD : Bornology.IsBounded D := hc.isBounded.subset subset_closure
  let : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hbD.measure_lt_top.ne
  filter_upwards [PParabolic.Analysis.Internal.ae_memLp_sections p hEu.value_memLp,
    PParabolic.Analysis.Internal.ae_memLp_sections p hEv.value_memLp, PParabolic.Analysis.Internal.ae_memLp_sections p hEu.gradient_memLp,
    PParabolic.Analysis.Internal.ae_memLp_sections p hEv.gradient_memLp, hEu.weakGradient, hEv.weakGradient]
    with t hut hvt hGt hHt hwu hwv
  have hneg : PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => -v (x,t)) (fun x i => -(H (x,t)) i) := by
    simpa only [smul_eq_mul, neg_one_mul] using PParabolic.FunctionSpaces.Internal.weakGradient_smul (-1) hwv
  have hsum := PParabolic.FunctionSpaces.Internal.weakGradient_add_of_memLp hD p hut hvt.neg
    (fun i => hGt.eval_piLp i) (fun i => (hHt.eval_piLp i).neg) hwu hneg
  simpa only [Pi.neg_apply, sub_eq_add_neg, PiLp.add_apply, PiLp.neg_apply] using hsum

/-- Assuming `hu` and `hv` give raw local energy on `U`, and `hwt` and `hDt`
give the stated strong convergence, the band-truncated gradients converge
strongly on `K`. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen.signed_mask_tendsto_compact {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    {u v : PParabolic.Space n × ℝ → ℝ} {G H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G) (hv : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U v H)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K) (hKU : K ⊆ U) (ε : ℝ)
    {ws : ℕ → PParabolic.Space n × ℝ → ℝ} {Ds : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hws : ∀ j, AEStronglyMeasurable (ws j) (volume.restrict K))
    (hDs : ∀ j, AEStronglyMeasurable (Ds j) (volume.restrict K))
    (hwt : Tendsto (fun j => eLpNorm (fun z => ws j z-(u z-v z)) p.q
      (volume.restrict K)) atTop (𝓝 0))
    (hDt : Tendsto (fun j => eLpNorm (fun z => Ds j z-(G z-H z)) p.q
      (volume.restrict K)) atTop (𝓝 0)) :
    Tendsto (fun j => eLpNorm (fun z =>
      (if |ws j z| < ε then Ds j z else 0) -
      (if |u z-v z| < ε then G z-H z else 0)) p.q (volume.restrict K)) atTop (𝓝 0) := by
  have hw := hu.sub hv
  have hm := hw.memLp_compact hU hK hKU
  have hzL := hw.gradient_zero_on_level_compact hU K hK hKU (-ε)
  have hzR := hw.gradient_zero_on_level_compact hU K hK hKU ε
  have hz : ∀ᵐ z ∂volume.restrict K,
      (u z-v z = -ε ∨ u z-v z = ε) → G z-H z = 0 := by
    filter_upwards [hzL, hzR] with z hl hr hz
    exact hz.elim hl hr
  simpa only [abs_lt] using
    PParabolic.Equation.Internal.LocalEnergy.Weak.tendsto_eLpNorm_band_gradient p hm.1.aestronglyMeasurable hm.2 (-ε) ε hz hws hDs hwt hDt

/-- Continuous bilinear Holder pairing, on the same arbitrary measure carrier. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.tendsto_integral_inner_of_strong_pair
    {α ι : Type*} [MeasurableSpace α] {μ : Measure α} {l : Filter ι}
    {n : ℕ} (p : PParabolic.Exponent)
    {F D : α → PParabolic.HilbertVec n} {Fs Ds : ι → α → PParabolic.HilbertVec n}
    (hF : MemLp F p.dual.q μ) (hD : MemLp D p.q μ)
    (hFs : ∀ j, MemLp (Fs j) p.dual.q μ) (hDs : ∀ j, MemLp (Ds j) p.q μ)
    (hFt : Tendsto (fun j => eLpNorm (fun z => Fs j z-F z) p.dual.q μ) l (𝓝 0))
    (hDt : Tendsto (fun j => eLpNorm (fun z => Ds j z-D z) p.q μ) l (𝓝 0)) :
    Tendsto (fun j => ∫ z, inner ℝ (Fs j z) (Ds j z) ∂μ) l
      (𝓝 (∫ z, inner ℝ (F z) (D z) ∂μ)) := by
  let P := PParabolic.Analysis.Internal.fluxLpPairing (μ := μ) (n := n) p
  have hFl := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' Fs hFs F hF).2 hFt
  have hDl := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' Ds hDs D hD).2 hDt
  have heq (A B : α → PParabolic.HilbertVec n) (hA : MemLp A p.dual.q μ) (hB : MemLp B p.q μ) :
      P (hA.toLp A) (hB.toLp B) = ∫ z, inner ℝ (A z) (B z) ∂μ := by
    rw [PParabolic.Analysis.Internal.fluxLpPairing_apply]
    apply integral_congr_ae
    filter_upwards [hA.coeFn_toLp, hB.coeFn_toLp] with z hzA hzB
    rw [hzA, hzB]
  have ht := (P.continuous₂.tendsto (hF.toLp F, hD.toLp D)).comp (hFl.prodMk_nhds hDl)
  simpa only [Function.comp_def, Function.uncurry_apply_pair, heq] using ht

/-- The fixed-level cutoff pairing limit follows from the three strong norms.
This is a convergence theorem for actual coefficients; it asserts no convolution identity. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen.signed_cutoff_pairing_tendsto_compact {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    {u v : PParabolic.Space n × ℝ → ℝ} {G H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G) (hv : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U v H)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K) (hKU : K ⊆ U)
    (ζ : (PParabolic.Space n × ℝ) →ᵇ ℝ) (ε : ℝ)
    {ws : ℕ → PParabolic.Space n × ℝ → ℝ} {Ds Fs : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hws : ∀ j, MemLp (ws j) p.q (volume.restrict K))
    (hDs : ∀ j, MemLp (Ds j) p.q (volume.restrict K))
    (hFs : ∀ j, MemLp (Fs j) p.dual.q (volume.restrict K))
    (hwt : Tendsto (fun j => eLpNorm (fun z => ws j z-(u z-v z)) p.q
      (volume.restrict K)) atTop (𝓝 0))
    (hDt : Tendsto (fun j => eLpNorm (fun z => Ds j z-(G z-H z)) p.q
      (volume.restrict K)) atTop (𝓝 0))
    (hFt : Tendsto (fun j => eLpNorm (fun z => Fs j z-(PParabolic.Equation.pFlux p (G z)-PParabolic.Equation.pFlux p (H z)))
      p.dual.q (volume.restrict K)) atTop (𝓝 0)) :
    Integrable (fun z => ζ z*(if |u z-v z| < ε then
      inner ℝ (PParabolic.Equation.pFlux p (G z)-PParabolic.Equation.pFlux p (H z)) (G z-H z) else 0)) (volume.restrict K) ∧
    Tendsto (fun j => ∫ z in K, ζ z*inner ℝ (Fs j z)
      (if |ws j z| < ε then Ds j z else 0)) atTop
      (𝓝 (∫ z in K, ζ z*(if |u z-v z| < ε then
        inner ℝ (PParabolic.Equation.pFlux p (G z)-PParabolic.Equation.pFlux p (H z)) (G z-H z) else 0))) := by
  let μ := volume.restrict K
  let F := fun z => PParabolic.Equation.pFlux p (G z)-PParabolic.Equation.pFlux p (H z)
  let D := fun z => if |u z-v z| < ε then G z-H z else 0
  let Dseq := fun j z => if |ws j z| < ε then Ds j z else 0
  have hG := (hu.memLp_compact hU hK hKU).2
  have hH := (hv.memLp_compact hU hK hKU).2
  have hF : MemLp F p.dual.q μ := (PParabolic.Equation.Internal.memLp_pFlux p hG).sub (PParabolic.Equation.Internal.memLp_pFlux p hH)
  have hm := ((hu.sub hv).memLp_compact hU hK hKU).1
  have hD : MemLp D p.q μ := by
    apply (hG.sub hH).norm.mono'
      ((hG.sub hH).aestronglyMeasurable.indicator₀ (nullMeasurableSet_lt hm.aestronglyMeasurable.norm.aemeasurable aemeasurable_const))
    filter_upwards with z
    exact norm_indicator_le_norm_self (s := {z | |u z - v z| < ε}) (fun z => G z - H z) z
  have hDseq (j : ℕ) : MemLp (Dseq j) p.q μ := by
    apply (hDs j).norm.mono'
      ((hDs j).aestronglyMeasurable.indicator₀ (nullMeasurableSet_lt (hws j).aestronglyMeasurable.norm.aemeasurable aemeasurable_const))
    filter_upwards with z
    exact norm_indicator_le_norm_self (s := {z | |ws j z| < ε}) (Ds j) z
  have hζ : MemLp (ζ : PParabolic.Space n × ℝ → ℝ) ∞ μ :=
    memLp_top_of_bound ζ.continuous.aestronglyMeasurable ‖ζ‖
      (Eventually.of_forall fun z => ζ.norm_coe_le_norm z)
  have hmask := hu.signed_mask_tendsto_compact hU hv K hK hKU ε
    (fun j => (hws j).aestronglyMeasurable) (fun j => (hDs j).aestronglyMeasurable) hwt hDt
  have hweighted : Tendsto (fun j => eLpNorm
      (fun z => ζ z • Dseq j z-ζ z • D z) p.q μ) atTop (𝓝 0) := by
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_eLpNorm_of_norm_le_mul hmask (C := ‖ζ‖)
    · intro j
      filter_upwards with z
      rw [← smul_sub, norm_smul]
      exact mul_le_mul_of_nonneg_right (ζ.norm_coe_le_norm z) (norm_nonneg _)
    · intro j
      exact ((hζ.smul (r := p.q) (hDseq j)).sub (hζ.smul (r := p.q) hD)).aestronglyMeasurable
  have hi := PParabolic.Analysis.Internal.integrable_dual_inner p hF (hζ.smul hD)
  have ht := PParabolic.Regularity.Internal.LocalEnergy.Weak.tendsto_integral_inner_of_strong_pair p hF (hζ.smul hD)
    hFs (fun j => hζ.smul (hDseq j)) hFt hweighted
  have htarget (z : PParabolic.Space n × ℝ) : inner ℝ (F z) (D z) =
      if |u z-v z| < ε then inner ℝ (F z) (G z-H z) else 0 := by
    dsimp only [D]
    split_ifs <;> simp only [inner_zero_right]
  change Integrable (fun z => inner ℝ (F z) (ζ z • D z)) μ at hi
  change Tendsto (fun j => ∫ z, inner ℝ (Fs j z) (ζ z • Dseq j z) ∂μ) atTop
    (𝓝 (∫ z, inner ℝ (F z) (ζ z • D z) ∂μ)) at ht
  simp only [inner_smul_right, htarget] at hi ht
  exact ⟨hi, ht⟩

/-- The limiting signed pairing is a genuine integrable scalar function. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen.signed_cutoff_integrable_compact {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    {u v : PParabolic.Space n × ℝ → ℝ} {G H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G) (hv : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U v H)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K) (hKU : K ⊆ U)
    (ζ : (PParabolic.Space n × ℝ) →ᵇ ℝ) (ε : ℝ) :
    Integrable (fun z => ζ z*(if |u z-v z| < ε then
      inner ℝ (PParabolic.Equation.pFlux p (G z)-PParabolic.Equation.pFlux p (H z)) (G z-H z) else 0)) (volume.restrict K) := by
  have hm := (hu.sub hv).memLp_compact hU hK hKU
  have hG := (hu.memLp_compact hU hK hKU).2
  have hH := (hv.memLp_compact hU hK hKU).2
  have hF : MemLp (fun z => PParabolic.Equation.pFlux p (G z)-PParabolic.Equation.pFlux p (H z)) p.dual.q
      (volume.restrict K) := (PParabolic.Equation.Internal.memLp_pFlux p hG).sub (PParabolic.Equation.Internal.memLp_pFlux p hH)
  apply (hu.signed_cutoff_pairing_tendsto_compact hU hv K hK hKU ζ ε
    (fun _ : ℕ => hm.1) (fun _ : ℕ => hm.2) (fun _ : ℕ => hF) ?_ ?_ ?_).1
  all_goals
    simpa only [sub_self, eLpNorm_zero'] using
      (tendsto_const_nhds (x := (0 : ℝ≥0∞)) (f := (atTop : Filter ℕ)))

/-- The literal right-hand time-parameter limits need memberships only on the
source collar. No values are replaced outside that collar. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen.signed_cutoff_limits_right_compact {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    {u v : PParabolic.Space n × ℝ → ℝ} {G H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G) (hv : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U v H)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K) (hKU : K ⊆ U)
    (ζ : (PParabolic.Space n × ℝ) →ᵇ ℝ) (ε h0 : ℝ) (hh0 : 0 < h0)
    {ws : ℝ → PParabolic.Space n × ℝ → ℝ} {Ds Fs : ℝ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hm : ∀ h ∈ Ioo 0 h0, MemLp (ws h) p.q (volume.restrict K) ∧
      MemLp (Ds h) p.q (volume.restrict K) ∧ MemLp (Fs h) p.dual.q (volume.restrict K))
    (hwt : Tendsto (fun h => eLpNorm (fun z => ws h z-(u z-v z)) p.q
      (volume.restrict K)) (𝓝[>] 0) (𝓝 0))
    (hDt : Tendsto (fun h => eLpNorm (fun z => Ds h z-(G z-H z)) p.q
      (volume.restrict K)) (𝓝[>] 0) (𝓝 0))
    (hFt : Tendsto (fun h => eLpNorm (fun z => Fs h z-(PParabolic.Equation.pFlux p (G z)-PParabolic.Equation.pFlux p (H z)))
      p.dual.q (volume.restrict K)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun h => eLpNorm (fun z =>
      (if |ws h z| < ε then Ds h z else 0) -
      (if |u z-v z| < ε then G z-H z else 0)) p.q (volume.restrict K)) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun h => ∫ z in K, ζ z*inner ℝ (Fs h z)
      (if |ws h z| < ε then Ds h z else 0)) (𝓝[>] 0)
      (𝓝 (∫ z in K, ζ z*(if |u z-v z| < ε then
        inner ℝ (PParabolic.Equation.pFlux p (G z)-PParabolic.Equation.pFlux p (H z)) (G z-H z) else 0))) := by
  constructor
  · apply PParabolic.Equation.Internal.LocalEnergy.Weak.tendsto_right_of_positive_sequences
    intro s hs hst
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hst.eventually (gt_mem_nhds hh0))
    have hsN (j : ℕ) : s (j+N) ∈ Ioo 0 h0 :=
      ⟨hs _, hN _ (Nat.le_add_left N j)⟩
    have hsNt : Tendsto (fun j => s (j+N)) atTop (𝓝[>] (0:ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hst.comp (tendsto_add_atTop_nat N),
        Eventually.of_forall fun j => (hsN j).1⟩
    apply (tendsto_add_atTop_iff_nat N).1
    exact hu.signed_mask_tendsto_compact hU hv K hK hKU ε
      (fun j => (hm _ (hsN j)).1.aestronglyMeasurable) (fun j => (hm _ (hsN j)).2.1.aestronglyMeasurable)
      (hwt.comp hsNt) (hDt.comp hsNt)
  · apply PParabolic.Equation.Internal.LocalEnergy.Weak.tendsto_right_of_positive_sequences
    intro s hs hst
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hst.eventually (gt_mem_nhds hh0))
    have hsN (j : ℕ) : s (j+N) ∈ Ioo 0 h0 :=
      ⟨hs _, hN _ (Nat.le_add_left N j)⟩
    have hsNt : Tendsto (fun j => s (j+N)) atTop (𝓝[>] (0:ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hst.comp (tendsto_add_atTop_nat N),
        Eventually.of_forall fun j => (hsN j).1⟩
    apply (tendsto_add_atTop_iff_nat N).1
    exact (hu.signed_cutoff_pairing_tendsto_compact hU hv K hK hKU ζ ε
      (fun j => (hm _ (hsN j)).1) (fun j => (hm _ (hsN j)).2.1)
      (fun j => (hm _ (hsN j)).2.2) (hwt.comp hsNt) (hDt.comp hsNt) (hFt.comp hsNt)).2

end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
open Filter
open scoped ENNReal BoundedContinuousFunction

/-- Membership and all three strong coefficient limits for the exact
zero-extended scalar, designated-gradient and original-flux convolutions. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen.difference_convolution_coefficients {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    {u v : PParabolic.Space n × ℝ → ℝ} {G H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G) (hv : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U v H)
    {C C' : Set (PParabolic.Space n × ℝ)} (hC : IsCompact C) (hC' : IsCompact C')
    (hCC' : C ⊆ C') (hC'U : C' ⊆ U) {h0 : ℝ} (hh0 : 0 < h0)
    (hbuffer : ∀ z ∈ C, ∀ t : ℝ, |t| ≤ h0 → (z.1,z.2-t) ∈ C')
    {κ : ℝ → ℝ} (hc : Continuous κ) (hs : HasCompactSupport κ)
    (hks : tsupport κ ⊆ Icc (-1) 1) (hn : ∀ t, 0 ≤ κ t) (hi : ∫ t, κ t = 1) :
    let w := fun z => u z-v z
    let F := fun z => PParabolic.Equation.pFlux p (G z)-PParabolic.Equation.pFlux p (H z)
    let kh := fun h t : ℝ => h⁻¹*κ (t/h)
    let wh := fun (h : ℝ) (z : PParabolic.Space n × ℝ) => ∫ t : ℝ, kh h t*(U.indicator w) (z.1,z.2-t)
    let Gh := fun (h : ℝ) (z : PParabolic.Space n × ℝ) => ∫ t : ℝ, kh h t • (U.indicator (G-H)) (z.1,z.2-t)
    let Fh := fun (h : ℝ) (z : PParabolic.Space n × ℝ) => ∫ t : ℝ, kh h t • (U.indicator F) (z.1,z.2-t)
    (∀ h ∈ Ioo 0 h0, MemLp (wh h) p.q (volume.restrict C) ∧
      MemLp (Gh h) p.q (volume.restrict C) ∧ MemLp (Fh h) p.dual.q (volume.restrict C)) ∧
    Tendsto (fun h => eLpNorm (fun z => wh h z-w z) p.q (volume.restrict C)) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun h => eLpNorm (fun z => Gh h z-(G z-H z)) p.q (volume.restrict C)) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun h => eLpNorm (fun z => Fh h z-F z) p.dual.q (volume.restrict C)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨hup, hGp⟩ := hu.memLp_compact hU hC' hC'U
  obtain ⟨hvp, hHp⟩ := hv.memLp_compact hU hC' hC'U
  have hw : MemLp (fun z => u z-v z) p.q (volume.restrict C') := by
    simpa only [Pi.sub_apply] using! hup.sub hvp
  have hD : MemLp (G-H) p.q (volume.restrict C') := hGp.sub hHp
  have hF : MemLp (fun z => PParabolic.Equation.pFlux p (G z)-PParabolic.Equation.pFlux p (H z)) p.dual.q (volume.restrict C') := by
    simpa only [Pi.sub_apply] using! (PParabolic.Equation.Internal.memLp_pFlux p hGp).sub (PParabolic.Equation.Internal.memLp_pFlux p hHp)
  obtain ⟨hwm, hwt⟩ := PParabolic.Regularity.Internal.LocalEnergy.Weak.compact_time_convolution_memLp_tendsto p hC hC' hCC' hC'U hh0
    hbuffer hc hs hks hn hi hw
  obtain ⟨hDm, hDt⟩ := PParabolic.Regularity.Internal.LocalEnergy.Weak.compact_time_convolution_memLp_tendsto p hC hC' hCC' hC'U hh0
    hbuffer hc hs hks hn hi hD
  obtain ⟨hFm, hFt⟩ := PParabolic.Regularity.Internal.LocalEnergy.Weak.compact_time_convolution_memLp_tendsto p.dual hC hC' hCC' hC'U hh0
    hbuffer hc hs hks hn hi hF
  simp only [smul_eq_mul] at hwm hwt
  exact ⟨fun h hh => ⟨hwm h hh, hDm h hh, hFm h hh⟩, hwt, hDt, hFt⟩

/-- The actual convolved coefficients, rather than supplied convergence
hypotheses, give the signed masked-gradient and mixed-flux limits. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen.difference_convolution_signed_limits {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    {u v : PParabolic.Space n × ℝ → ℝ} {G H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G) (hv : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U v H)
    {C C' : Set (PParabolic.Space n × ℝ)} (hC : IsCompact C) (hC' : IsCompact C')
    (hCC' : C ⊆ C') (hC'U : C' ⊆ U) {h0 : ℝ} (hh0 : 0 < h0)
    (hbuffer : ∀ z ∈ C, ∀ t : ℝ, |t| ≤ h0 → (z.1,z.2-t) ∈ C')
    {κ : ℝ → ℝ} (hc : Continuous κ) (hs : HasCompactSupport κ)
    (hks : tsupport κ ⊆ Icc (-1) 1) (hn : ∀ t, 0 ≤ κ t) (hi : ∫ t, κ t = 1)
    (ζ : (PParabolic.Space n × ℝ) →ᵇ ℝ) (ε : ℝ) :
    let w := fun z => u z-v z
    let F := fun z => PParabolic.Equation.pFlux p (G z)-PParabolic.Equation.pFlux p (H z)
    let kh := fun h t : ℝ => h⁻¹*κ (t/h)
    let wh := fun (h : ℝ) (z : PParabolic.Space n × ℝ) => ∫ t : ℝ, kh h t*(U.indicator w) (z.1,z.2-t)
    let Gh := fun (h : ℝ) (z : PParabolic.Space n × ℝ) => ∫ t : ℝ, kh h t • (U.indicator (G-H)) (z.1,z.2-t)
    let Fh := fun (h : ℝ) (z : PParabolic.Space n × ℝ) => ∫ t : ℝ, kh h t • (U.indicator F) (z.1,z.2-t)
    Tendsto (fun h => eLpNorm (fun z =>
      (if |wh h z| < ε then Gh h z else 0) - (if |w z| < ε then G z-H z else 0))
      p.q (volume.restrict C)) (𝓝[>] 0) (𝓝 0) ∧
    Integrable (fun z => ζ z*(if |w z| < ε then inner ℝ (F z) (G z-H z) else 0))
      (volume.restrict C) ∧
    Tendsto (fun h => ∫ z in C, ζ z*inner ℝ (Fh h z)
      (if |wh h z| < ε then Gh h z else 0)) (𝓝[>] 0)
      (𝓝 (∫ z in C, ζ z*(if |w z| < ε then inner ℝ (F z) (G z-H z) else 0))) := by
  obtain ⟨hm, hwt, hDt, hFt⟩ := hu.difference_convolution_coefficients hU hv hC hC'
    hCC' hC'U hh0 hbuffer hc hs hks hn hi
  have ht := hu.signed_cutoff_limits_right_compact hU hv C hC (hCC'.trans hC'U) ζ ε h0 hh0
    hm hwt hDt hFt
  exact ⟨ht.1, hu.signed_cutoff_integrable_compact hU hv C hC (hCC'.trans hC'U) ζ ε, ht.2⟩

end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
open Filter
open scoped ENNReal

/-- The exact subtype pushforward used by the source convolution has no
more mass on the inner compact set than the original measure on its buffer. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.scaled_time_convolved_measure_mass_le {n : ℕ}
    {U C C' : Set (PParabolic.Space n × ℝ)} (hC : IsCompact C)
    (ρ : Measure U) [SFinite ρ] {h0 : ℝ} (_hh0 : 0 < h0)
    (hbuffer : ∀ z ∈ C, ∀ t : ℝ, |t| ≤ h0 → (z.1,z.2-t) ∈ C')
    {κ : ℝ → ℝ} (hc : Continuous κ) (hs : HasCompactSupport κ)
    (hks : tsupport κ ⊆ Icc (-1) 1) (hn : ∀ t, 0 ≤ κ t) (hi : ∫ t, κ t = 1)
    {h : ℝ} (hh : h ∈ Ioo 0 h0) :
    Measure.map (fun z : U × ℝ => (z.1.val.1,z.1.val.2+z.2))
      (ρ.prod ((volume : Measure ℝ).withDensity
        (fun t => ENNReal.ofReal (h⁻¹*κ (t/h))))) C ≤ ρ (Subtype.val ⁻¹' C') := by
  let k : ℝ → ℝ := fun t => h⁻¹*κ (t/h)
  let ν := (volume : Measure ℝ).withDensity (fun t => ENNReal.ofReal (k t))
  let τ : U × ℝ → PParabolic.Space n × ℝ := fun z => (z.1.val.1,z.1.val.2+z.2)
  obtain ⟨hkc, hksupp, hk0, hkint⟩ := PParabolic.Regularity.Internal.LocalEnergy.Weak.scaledCompactKernel_probability_data hc hs hn hi hh.1
  let : IsProbabilityMeasure ν := PParabolic.Regularity.Internal.LocalEnergy.Weak.compact_scalar_kernel_probability hkc hksupp hk0 hkint
  have hν : ∀ᵐ t ∂ν, |t| ≤ h0 := by
    apply (ae_withDensity_iff hkc.measurable.ennreal_ofReal).2
    apply Eventually.of_forall
    intro t ht
    have hkt : k t ≠ 0 := fun hz => ht (by
      change ENNReal.ofReal (k t) = 0
      rw [hz, ENNReal.ofReal_zero])
    have hb := PParabolic.Regularity.Internal.LocalEnergy.Weak.scaledCompactKernel_support_subset hh.1 hks (Function.mem_support.mpr hkt)
    exact (abs_le.mpr hb).trans hh.2.le
  have hτ : Measurable τ := by fun_prop
  have hprod := (Measure.quasiMeasurePreserving_snd (μ := ρ) (ν := ν)).ae hν
  have hmono : τ ⁻¹' C ≤ᵐ[ρ.prod ν] (Subtype.val ⁻¹' C') ×ˢ (univ : Set ℝ) := by
    filter_upwards [hprod] with z hz hzC
    refine ⟨?_, mem_univ _⟩
    have ht := hbuffer (τ z) hzC z.2 hz
    change z.1.val ∈ C'
    simpa only [τ, add_sub_cancel_right, Prod.mk.eta] using ht
  change Measure.map τ (ρ.prod ν) C ≤ _
  rw [Measure.map_apply hτ hC.measurableSet]
  calc
    (ρ.prod ν) (τ ⁻¹' C) ≤ (ρ.prod ν) ((Subtype.val ⁻¹' C') ×ˢ (univ : Set ℝ)) :=
      measure_mono_ae hmono
    _ = ρ (Subtype.val ⁻¹' C') := by rw [Measure.prod_prod, measure_univ, mul_one]

end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
open Filter
open scoped ENNReal ContDiff BoundedContinuousFunction

/-- Fubini for the actual time convolution paired with a compact spatial test. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.integral_spatial_time_convolution_mul {n : ℕ} {D : Set (PParabolic.Space n)}
    {f : PParabolic.Space n × ℝ → ℝ}
    (hf : Integrable f ((volume.restrict D).prod volume))
    {k : ℝ → ℝ} (hk : Continuous k) (hkc : HasCompactSupport k)
    (q : PParabolic.Space n → ℝ) (hq : Continuous q) (hcq : HasCompactSupport q) (t : ℝ) :
    (∫ x in D, (∫ s : ℝ, k s * f (x,t-s)) * q x) =
      ∫ s : ℝ, k s * ∫ x in D, f (x,t-s) * q x := by
  let μ := volume.restrict D
  have hshift : MeasurePreserving (fun z : PParabolic.Space n × ℝ => (z.1,t-z.2))
      (μ.prod volume) (μ.prod volume) :=
    (MeasurePreserving.id μ).prod (volume.measurePreserving_sub_left t)
  have hi := hshift.integrable_comp_of_integrable hf
  obtain ⟨Bk,hBk⟩ := hk.bounded_above_of_compact_support hkc
  obtain ⟨Bq,hBq⟩ := hq.bounded_above_of_compact_support hcq
  have hkt : MemLp (fun z : PParabolic.Space n × ℝ => k z.2) ∞ (μ.prod volume) :=
    memLp_top_of_bound (hk.comp continuous_snd).aestronglyMeasurable Bk
      (Eventually.of_forall fun z => hBk z.2)
  have hqt : MemLp (fun z : PParabolic.Space n × ℝ => q z.1) ∞ (μ.prod volume) :=
    memLp_top_of_bound (hq.comp continuous_fst).aestronglyMeasurable Bq
      (Eventually.of_forall fun z => hBq z.1)
  have hp : Integrable (fun z : PParabolic.Space n × ℝ => k z.2 * f (z.1,t-z.2) * q z.1)
      (μ.prod volume) := by
    have hv := (hi.smul_of_top_right hkt).smul_of_top_right hqt
    convert hv using 1
    funext z
    change k z.2 * f (z.1,t-z.2) * q z.1 = q z.1 * (k z.2 * f (z.1,t-z.2))
    ring
  simp_rw [← integral_mul_const]
  rw [integral_integral_swap hp]
  apply integral_congr_ae
  filter_upwards [] with s
  simp_rw [mul_assoc]
  rw [integral_const_mul]

/-- Spatial weak differentiation commutes with a compact scalar time kernel
on a genuine temporally extended raw energy cylinder. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.source_time_convolution_weakGradient {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {a b : ℝ}
    {f : PParabolic.Space n × ℝ → ℝ} {g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hb : Bornology.IsBounded D) (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b f g)
    {k : ℝ → ℝ} (hk : Continuous k) (hkc : HasCompactSupport k) (t : ℝ) :
    PParabolic.FunctionSpaces.HasWeakGradientOn D
      (fun x => ∫ s : ℝ, k s * PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b f (x,t-s))
      (fun x i => ∫ s : ℝ, k s *
        PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b (fun z => g z i) (x,t-s)) := by
  let : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo a b))))
  have hfi : Integrable (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b f)
      ((volume.restrict D).prod volume) :=
    memLp_one_iff_integrable.mp (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp f
      (memLp_one_iff_integrable.mpr (hE.value_memLp.integrable p.q_one_lt.le)))
  have hgi (i : Fin n) : Integrable
      (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b (fun z => g z i))
      ((volume.restrict D).prod volume) :=
    memLp_one_iff_integrable.mp (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp _
      (memLp_one_iff_integrable.mpr
        ((hE.gradient_memLp.eval_piLp i).integrable p.q_one_lt.le)))
  have hw := (volume.measurePreserving_sub_left t).quasiMeasurePreserving.ae
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.sourceExtension_weakGradient hE)
  intro i φ hφ hcφ hsφ
  have hd : Continuous (fun x => fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i)) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdc : HasCompactSupport (fun x => fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i)) :=
    hcφ.fderiv_apply ℝ (PParabolic.FunctionSpaces.Internal.basisVec i)
  rw [PParabolic.Regularity.Internal.LocalEnergy.Weak.integral_spatial_time_convolution_mul hfi hk hkc _ hd hdc,
    PParabolic.Regularity.Internal.LocalEnergy.Weak.integral_spatial_time_convolution_mul (hgi i) hk hkc φ hφ.continuous hcφ,
    ← integral_neg]
  apply integral_congr_ae
  filter_upwards [hw] with s hs
  rw [hs i φ hφ hcφ hsφ, mul_neg]

/-- The compact buffer contains each expanded
closed cylinder, without an additional domain assumption. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.time_buffer_expanded_cylinder {n : ℕ} {C C' : Set (PParabolic.Space n × ℝ)}
    {D : Set (PParabolic.Space n)} {a b h0 : ℝ} (hab : a < b) (hh0 : 0 ≤ h0)
    (hQ : closure D ×ˢ Icc a b ⊆ C)
    (hb : ∀ z ∈ C, ∀ s : ℝ, |s| ≤ h0 → (z.1,z.2-s) ∈ C') :
    closure D ×ˢ Icc (a-h0) (b+h0) ⊆ C' := by
  rintro ⟨x,t⟩ ⟨hx,ht⟩
  let r := max a (min t b)
  have hr : r ∈ Icc a b := ⟨le_max_left _ _, max_le hab.le (min_le_right _ _)⟩
  have hs : |r-t| ≤ h0 := by
    rw [abs_le]
    constructor
    · have hrt : t-h0 ≤ r := by
        apply le_max_of_le_right
        exact le_min (by linarith only [hh0]) (by linarith only [ht.2])
      linarith only [hrt]
    · have hrt : r ≤ t+h0 := max_le (by linarith only [ht.1])
        ((min_le_left _ _).trans (by linarith only [hh0]))
      linarith only [hrt]
  have he := hb (x,r) (hQ ⟨hx,hr⟩) (r-t) hs
  simpa only [sub_sub_cancel] using he

end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
open Filter
open scoped ENNReal ContDiff BoundedContinuousFunction

/-- The vector Bochner convolution has the coordinate spatial gradient;
coordinate transport is established on genuine integrable spatial fibers. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.source_time_convolution_vector_weakGradient {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {a b : ℝ}
    {f : PParabolic.Space n × ℝ → ℝ} {g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hb : Bornology.IsBounded D) (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b f g)
    {k : ℝ → ℝ} (hk : Continuous k) (hkc : HasCompactSupport k) (t : ℝ) :
    PParabolic.FunctionSpaces.HasWeakGradientOn D
      (fun x => ∫ s : ℝ, k s * PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b f (x,t-s))
      (fun x i => (∫ s : ℝ, k s •
        ((univ ×ˢ Ioo a b).indicator g) (x,t-s)) i) := by
  let μ := volume.restrict D
  let ge := (univ ×ˢ Ioo a b).indicator g
  let : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo a b))))
  have hge : Integrable ge (μ.prod volume) := by
    have hm : MemLp g 1 (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) :=
      memLp_one_iff_integrable.mpr (hE.gradient_memLp.integrable p.q_one_lt.le)
    apply memLp_one_iff_integrable.mp
    apply (memLp_indicator_iff_restrict (MeasurableSet.univ.prod measurableSet_Ioo).nullMeasurableSet).2
    rw [← Measure.prod_restrict, Measure.restrict_univ]
    exact hm
  have hshift : MeasurePreserving (fun z : PParabolic.Space n × ℝ => (z.1,t-z.2))
      (μ.prod volume) (μ.prod volume) :=
    (MeasurePreserving.id μ).prod (volume.measurePreserving_sub_left t)
  obtain ⟨B,hB⟩ := hk.bounded_above_of_compact_support hkc
  have hkt : MemLp (fun z : PParabolic.Space n × ℝ => k z.2) ∞ (μ.prod volume) :=
    memLp_top_of_bound (hk.comp continuous_snd).aestronglyMeasurable B
      (Eventually.of_forall fun z => hB z.2)
  have hi : Integrable (fun z : PParabolic.Space n × ℝ => k z.2 • ge (z.1,t-z.2))
      (μ.prod volume) := by
    simpa only [Function.comp_def] using!
      (hshift.integrable_comp_of_integrable hge).smul_of_top_right hkt
  apply (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := (PParabolic.Regularity.Internal.LocalEnergy.Weak.source_time_convolution_weakGradient hb hE hk hkc t))
    (Eventually.of_forall fun _ => rfl))
  intro i
  filter_upwards [hi.prod_right_ae] with x hx
  rw [eval_integral_piLp (fun j => hx.eval_piLp j)]
  apply integral_congr_ae
  filter_upwards [] with s
  simp only [PiLp.smul_apply, smul_eq_mul, ge, PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension]
  by_cases ht : (x,t-s) ∈ univ ×ˢ Ioo a b
  · rw [indicator_of_mem ht, indicator_of_mem ht]
  · rw [indicator_of_notMem ht, indicator_of_notMem ht]
    rfl

/-- The actual zero-extended convolution agrees with a source-cylinder
extension on the target cylinder, for scalar or vector coefficients. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.time_convolution_source_cylinder_locality {n : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Set (PParabolic.Space n × ℝ)} {D : Set (PParabolic.Space n)} {a b h0 h : ℝ}
    (hQ : closure D ×ˢ Icc (a-h0) (b+h0) ⊆ U)
    (hh : h ∈ Ioo 0 h0) {k : ℝ → ℝ}
    (hk : Function.support k ⊆ Icc (-h) h) (f : PParabolic.Space n × ℝ → X)
    {x : PParabolic.Space n} (hx : x ∈ D) {t : ℝ} (ht : t ∈ Ioo a b) :
    (∫ s : ℝ, k s • (U.indicator f) (x,t-s)) =
      ∫ s : ℝ, k s • ((univ ×ˢ Ioo (a-h0) (b+h0)).indicator f) (x,t-s) := by
  apply integral_congr_ae
  filter_upwards [] with s
  by_cases hs : k s = 0
  · simp only [hs, zero_smul]
  · have hs' := hk (Function.mem_support.mpr hs)
    have htime : t-s ∈ Ioo (a-h0) (b+h0) := by
      constructor <;> linarith only [hs'.1,hs'.2,ht.1,ht.2,hh.2]
    have hx' : x ∈ closure D := subset_closure hx
    rw [indicator_of_mem (hQ ⟨hx',htime.1.le,htime.2.le⟩),
      indicator_of_mem (show (x,t-s) ∈ univ ×ˢ Ioo (a-h0) (b+h0) from
        ⟨mem_univ x,htime⟩)]

/-- Literal time convolution preserves the full raw spatial energy carrier
on the interior of the compact buffer. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen.time_convolution_hasEnergy {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G)
    {C C' : Set (PParabolic.Space n × ℝ)} (hC : IsCompact C) (hC' : IsCompact C')
    (hCC' : C ⊆ C') (hC'U : C' ⊆ U) {h0 : ℝ} (hh0 : 0 < h0)
    (hbuffer : ∀ z ∈ C, ∀ t : ℝ, |t| ≤ h0 → (z.1,z.2-t) ∈ C')
    {κ : ℝ → ℝ} (hc : Continuous κ) (hs : HasCompactSupport κ)
    (hks : tsupport κ ⊆ Icc (-1) 1) (hn : ∀ t, 0 ≤ κ t) (hi : ∫ t, κ t = 1)
    {h : ℝ} (hh : h ∈ Ioo 0 h0) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (interior C)
      (fun z => ∫ t : ℝ, (h⁻¹*κ (t/h)) * (U.indicator u) (z.1,z.2-t))
      (fun z => ∫ t : ℝ, (h⁻¹*κ (t/h)) • (U.indicator G) (z.1,z.2-t)) := by
  obtain ⟨hum,hGm⟩ := hu.memLp_compact hU hC' hC'U
  have hv := (PParabolic.Regularity.Internal.LocalEnergy.Weak.compact_time_convolution_memLp_tendsto p hC hC' hCC' hC'U hh0
    hbuffer hc hs hks hn hi hum).1 h hh
  have hg := (PParabolic.Regularity.Internal.LocalEnergy.Weak.compact_time_convolution_memLp_tendsto p hC hC' hCC' hC'U hh0
    hbuffer hc hs hks hn hi hGm).1 h hh
  simp only [smul_eq_mul] at hv
  have hμ : volume.restrict (interior C) ≤ volume.restrict C :=
    Measure.restrict_mono interior_subset le_rfl
  refine ⟨hv.aestronglyMeasurable.mono_measure hμ, hg.aestronglyMeasurable.mono_measure hμ, ?_⟩
  intro D hD hcD a b hab hQ
  have hQC : closure D ×ˢ Icc a b ⊆ C := hQ.trans interior_subset
  have hQU : closure D ×ˢ Icc (a-h0) (b+h0) ⊆ U :=
    (PParabolic.Regularity.Internal.LocalEnergy.Weak.time_buffer_expanded_cylinder hab hh0.le hQC hbuffer).trans hC'U
  have hab' : a-h0 < b+h0 := by linarith only [hab,hh0]
  have hE := hu.2.2 D hD hcD (a-h0) (b+h0) hab' hQU
  have hν : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b ≤ volume.restrict C := by
    rw [show PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b = volume.restrict (D ×ˢ Ioo a b) from
      Measure.prod_restrict D (Ioo a b)]
    have hsub : D ×ˢ Ioo a b ⊆ C := by
      intro z hz
      exact hQC ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩
    exact Measure.restrict_mono hsub le_rfl
  refine ⟨hv.mono_measure hν,hg.mono_measure hν,?_⟩
  have hkp := PParabolic.Regularity.Internal.LocalEnergy.Weak.scaledCompactKernel_probability_data hc hs hn hi hh.1
  have hks' := PParabolic.Regularity.Internal.LocalEnergy.Weak.scaledCompactKernel_support_subset hh.1 hks
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hw := PParabolic.Regularity.Internal.LocalEnergy.Weak.source_time_convolution_vector_weakGradient
    (hcD.isBounded.subset subset_closure) hE hkp.1 hkp.2.1 t
  apply (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := hw))
  · filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    have he := PParabolic.Regularity.Internal.LocalEnergy.Weak.time_convolution_source_cylinder_locality hQU hh hks' u hx ht
    simpa only [smul_eq_mul, PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension] using he.symm
  · intro i
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    exact congrArg (fun v : PParabolic.HilbertVec n => v i)
      (PParabolic.Regularity.Internal.LocalEnergy.Weak.time_convolution_source_cylinder_locality hQU hh hks' G hx ht).symm

end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
open ContinuousLinearMap

/-- Differentiating the time convolution at fixed scale moves the derivative to
its smooth compact kernel, with the exact h⁻² coefficient in the source. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.hasDerivAt_scaled_time_convolution
    {κ f : ℝ → ℝ} (hκ : ContDiff ℝ (⊤ : ℕ∞) κ)
    (hκc : HasCompactSupport κ) (hf : LocallyIntegrable f)
    {h : ℝ} (hh : 0 < h) (t : ℝ) :
    HasDerivAt (fun t => ∫ s : ℝ, h⁻¹ * κ (s / h) * f (t - s))
      (∫ s : ℝ, (h⁻¹)^2 * deriv κ (s / h) * f (t - s)) t := by
  let k : ℝ → ℝ := fun s => h⁻¹ * κ (s / h)
  have hcomp : HasCompactSupport (fun s : ℝ => κ (s / h)) := by
    simpa only [div_eq_mul_inv, smul_eq_mul, mul_comm] using
      hκc.comp_smul (c := h⁻¹) (inv_ne_zero hh.ne')
  have hcomp' : HasCompactSupport ((fun _ : ℝ => h⁻¹) * (fun s => κ (s / h))) :=
    hcomp.mul_left
  have hkcomp : HasCompactSupport k := by
    change HasCompactSupport ((fun _ : ℝ => h⁻¹) * (fun s => κ (s / h)))
    exact hcomp'
  have hconst : ContDiff ℝ (⊤ : ℕ∞) (fun _ : ℝ => h⁻¹) := contDiff_const
  have harg : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => s / h) := contDiff_id.div_const h
  have hkcontDiff : ContDiff ℝ (⊤ : ℕ∞) k := by
    change ContDiff ℝ (⊤ : ℕ∞) ((fun _ : ℝ => h⁻¹) * (κ ∘ fun s => s / h))
    exact hconst.mul (hκ.comp harg)
  have hkC1 : ContDiff ℝ 1 k := hkcontDiff.of_le (by simp)
  have hkderiv : ∀ s, deriv k s = (h⁻¹)^2 * deriv κ (s / h) := by
    intro s
    have hs : HasDerivAt (fun x : ℝ => x / h) h⁻¹ s := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id s).div_const h
    have hκs : HasDerivAt κ (deriv κ (s / h)) (s / h) :=
      (hκ.differentiable (by simp) (s / h)).hasDerivAt
    have hks := (hκs.comp s hs).const_mul h⁻¹
    have hks' := hks.deriv
    calc
      deriv k s = h⁻¹ * (deriv κ (s / h) * h⁻¹) := by
        simpa only [k, Function.comp_apply, smul_eq_mul] using hks'
      _ = (h⁻¹)^2 * deriv κ (s / h) := by ring
  have hconv := hkcomp.hasDerivAt_convolution_left (lsmul ℝ ℝ) hkC1 hf t
  change HasDerivAt
    (fun t : ℝ => ∫ s : ℝ, k s * f (t - s))
    (∫ s : ℝ, deriv k s * f (t - s)) t at hconv
  convert hconv using 1
  apply integral_congr_ae
  filter_upwards [ae_of_all volume fun s => hkderiv s] with s hs
  rw [hs]

end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
open Filter
open scoped ENNReal ContDiff BoundedContinuousFunction

/-- Actual convolution of a bounded measurable joint representative is
jointly essentially bounded, including signed kernels. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.joint_time_convolution_bound {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SFinite μ] {f : α × ℝ → ℝ}
    (hf : AEStronglyMeasurable f (μ.prod volume)) {A : ℝ}
    (hA : ∀ᵐ z ∂μ.prod volume, ‖f z‖ ≤ A)
    {k : ℝ → ℝ} (hk : Continuous k) (hkc : HasCompactSupport k) :
    AEStronglyMeasurable (fun z : α × ℝ => ∫ s : ℝ, k s*f (z.1,z.2-s)) (μ.prod volume) ∧
    (∀ᵐ z ∂μ.prod volume, ‖∫ s : ℝ, k s*f (z.1,z.2-s)‖ ≤
      A*(∫ s : ℝ, ‖k s‖)) ∧
    MemLp (fun z : α × ℝ => ∫ s : ℝ, k s*f (z.1,z.2-s)) ∞ (μ.prod volume) := by
  have hsub := PParabolic.Regularity.Internal.LocalEnergy.Weak.aestronglyMeasurable_joint_time_sub μ (volume : Measure ℝ) hf
  have hm : AEStronglyMeasurable (fun z : (α × ℝ) × ℝ => k z.2*f (z.1.1,z.1.2-z.2))
      ((μ.prod volume).prod volume) :=
    (hk.stronglyMeasurable.comp_measurable measurable_snd).aestronglyMeasurable.mul hsub
  have hmi := hm.integral_prod_right'
  have hx : ∀ᵐ x ∂μ, ∀ t : ℝ,
      ‖∫ s : ℝ, k s*f (x,t-s)‖ ≤ A*(∫ s : ℝ, ‖k s‖) := by
    filter_upwards [Measure.ae_ae_of_ae_prod hA] with x hx
    intro t
    have hxt := (volume.measurePreserving_sub_left t).quasiMeasurePreserving.ae hx
    have hb := norm_integral_le_of_norm_le ((hk.integrable_of_hasCompactSupport hkc).norm.mul_const A)
      (f := fun s : ℝ => k s*f (x,t-s)) (by
        filter_upwards [hxt] with s hs
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left hs (norm_nonneg _))
    rw [integral_mul_const] at hb
    simpa only [mul_comm] using hb
  have hb : ∀ᵐ z ∂μ.prod volume, ‖∫ s : ℝ, k s*f (z.1,z.2-s)‖ ≤
      A*(∫ s : ℝ, ‖k s‖) := by
    have hp := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := (volume : Measure ℝ))).ae hx
    filter_upwards [hp] with z hz
    exact hz z.2
  exact ⟨hmi,hb,memLp_top_of_bound hmi _ hb⟩

/-- Compact zero extension retains the original almost-everywhere bound. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.compact_indicator_ae_bound {n : ℕ} {U J : Set (PParabolic.Space n × ℝ)}
    (hJ : IsCompact J) (hJU : J ⊆ U) {f : PParabolic.Space n × ℝ → ℝ} {A : ℝ}
    (hA : 0 ≤ A) (hf : ∀ᵐ z ∂volume.restrict U, ‖f z‖ ≤ A) :
    ∀ᵐ z ∂volume, ‖J.indicator f z‖ ≤ A := by
  have hr := (ae_restrict_iff' hJ.measurableSet).mp
    (ae_mono (Measure.restrict_mono hJU le_rfl) hf)
  filter_upwards [hr] with z hz
  by_cases h : z ∈ J
  · simpa only [indicator_of_mem h] using hz h
  · simpa only [indicator_of_notMem h, norm_zero] using hA

/-- Scalar compact-buffer locality is an equality on an open time
neighborhood, so it transports the actual temporal derivative as well. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.compact_time_convolution_extension_eventuallyEq {n : ℕ}
    {U C C' : Set (PParabolic.Space n × ℝ)} (hC'U : C' ⊆ U)
    {h0 h : ℝ} (hh : h ∈ Ioo 0 h0)
    (hb : ∀ z ∈ C, ∀ s : ℝ, |s| ≤ h0 → (z.1,z.2-s) ∈ C')
    {κ : ℝ → ℝ} (hks : tsupport κ ⊆ Icc (-1) 1)
    (f : PParabolic.Space n × ℝ → ℝ) {z : PParabolic.Space n × ℝ} (hz : z ∈ C) :
    (fun t : ℝ => ∫ s : ℝ, (h⁻¹*κ (s/h))*(U.indicator f) (z.1,t-s)) =ᶠ[𝓝 z.2]
      (fun t : ℝ => ∫ s : ℝ, (h⁻¹*κ (s/h))*(C'.indicator f) (z.1,t-s)) := by
  have he : 0 < h0-h := sub_pos.mpr hh.2
  filter_upwards [Metric.ball_mem_nhds z.2 he] with t ht
  apply integral_congr_ae
  filter_upwards [] with s
  by_cases hk : h⁻¹*κ (s/h) = 0
  · simp only [hk,zero_mul]
  · have hs := PParabolic.Regularity.Internal.LocalEnergy.Weak.scaledCompactKernel_support_subset hh.1 hks (Function.mem_support.mpr hk)
    have ht' : |t-z.2| < h0-h := by simpa only [Metric.mem_ball,Real.dist_eq] using ht
    have hsum : |s+(z.2-t)| ≤ h0 := by
      calc
        |s+(z.2-t)| ≤ |s|+|z.2-t| := abs_add_le _ _
        _ ≤ h+|z.2-t| := add_le_add (abs_le.mpr hs) le_rfl
        _ ≤ h0 := by rw [abs_sub_comm z.2 t]; linarith only [ht']
    have hm := hb z hz (s+(z.2-t)) hsum
    have hEq : z.2-(s+(z.2-t)) = t-s := by ring
    rw [hEq] at hm
    rw [indicator_of_mem hm,indicator_of_mem (hC'U hm)]

/-- The literal kernel derivative has the same compact-window support. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.scaled_deriv_kernel_support {κ : ℝ → ℝ}
    (hks : tsupport κ ⊆ Icc (-1) 1) {h : ℝ} (hh : 0 < h) :
    Function.support (fun s : ℝ => (h⁻¹)^2*deriv κ (s/h)) ⊆ Icc (-h) h := by
  intro s hs
  have hn : deriv κ (s/h) ≠ 0 := (mul_ne_zero_iff.mp (Function.mem_support.mp hs)).2
  have hm : s/h ∈ tsupport κ := support_deriv_subset (Function.mem_support.mpr hn)
  have hb := hks hm
  constructor
  · have ht : -1*h ≤ (s/h)*h := mul_le_mul_of_nonneg_right hb.1 hh.le
    simpa only [div_mul_cancel₀ s hh.ne',neg_one_mul] using ht
  · have ht : (s/h)*h ≤ 1*h := mul_le_mul_of_nonneg_right hb.2 hh.le
    simpa only [div_mul_cancel₀ s hh.ne',one_mul] using ht

end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
open Filter
open scoped ENNReal ContDiff BoundedContinuousFunction

/-- Any compact-window kernel transports the original bound to the actual
zero-extended convolution on C. No global bound on the original carrier is required. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.compact_time_convolution_bounded {n : ℕ} {p : PParabolic.Exponent}
    {U C C' : Set (PParabolic.Space n × ℝ)} (hC : IsCompact C) (hC' : IsCompact C')
    (hC'U : C' ⊆ U) {f : PParabolic.Space n × ℝ → ℝ}
    (hf : MemLp f p.q (volume.restrict C')) {A : ℝ} (hA : 0 ≤ A)
    (hbound : ∀ᵐ z ∂volume.restrict U, ‖f z‖ ≤ A)
    {h0 h : ℝ} (hh : h ∈ Ioo 0 h0)
    (hb : ∀ z ∈ C, ∀ s : ℝ, |s| ≤ h0 → (z.1,z.2-s) ∈ C')
    {k : ℝ → ℝ} (hk : Continuous k) (hkc : HasCompactSupport k)
    (hks : Function.support k ⊆ Icc (-h) h) :
    MemLp (fun z : PParabolic.Space n × ℝ => ∫ s : ℝ, k s*(U.indicator f) (z.1,z.2-s)) ∞
      (volume.restrict C) ∧
    (∀ᵐ z ∂volume.restrict C, ‖∫ s : ℝ, k s*(U.indicator f) (z.1,z.2-s)‖ ≤
      A*(∫ s : ℝ, ‖k s‖)) := by
  let v := C'.indicator f
  have hv : MemLp v p.q volume := (memLp_indicator_iff_restrict hC'.measurableSet.nullMeasurableSet).2 hf
  have hbr := PParabolic.Regularity.Internal.LocalEnergy.Weak.compact_indicator_ae_bound hC' hC'U hA hbound
  rw [Measure.volume_eq_prod] at hv hbr
  obtain ⟨_,hB,hL⟩ := PParabolic.Regularity.Internal.LocalEnergy.Weak.joint_time_convolution_bound (volume : Measure (PParabolic.Space n)) hv.aestronglyMeasurable hbr hk hkc
  have hwin : ∀ z ∈ C, ∀ s : ℝ, |s| ≤ h → (z.1,z.2-s) ∈ C' :=
    fun z hz s hs => hb z hz s (hs.trans hh.2.le)
  have heq : (fun z : PParabolic.Space n × ℝ => ∫ s : ℝ, k s*v (z.1,z.2-s)) =ᵐ[volume.restrict C]
      (fun z : PParabolic.Space n × ℝ => ∫ s : ℝ, k s*(U.indicator f) (z.1,z.2-s)) := by
    filter_upwards [ae_restrict_mem hC.measurableSet] with z hz
    have he1 := PParabolic.Regularity.Internal.LocalEnergy.Weak.compact_time_convolution_zero_extension_locality hC'U hks hwin f z hz
    have he2 := PParabolic.Regularity.Internal.LocalEnergy.Weak.compact_time_convolution_zero_extension_locality (Subset.rfl : C' ⊆ C') hks hwin f z hz
    simpa only [smul_eq_mul] using he2.trans he1.symm
  rw [← Measure.volume_eq_prod] at hB hL
  refine ⟨(hL.restrict C).ae_eq heq,?_⟩
  filter_upwards [ae_restrict_of_ae hB,heq] with z hz hez
  rw [← hez]
  exact hz

/-- Boundedness and the literal temporal derivative of the actual convolved
raw state follow from its original local energy and bounded range. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen.time_convolution_bounded_derivative {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G)
    {C C' : Set (PParabolic.Space n × ℝ)} (hC : IsCompact C) (hC' : IsCompact C')
    (hC'U : C' ⊆ U) {h0 : ℝ}
    (hbuffer : ∀ z ∈ C, ∀ t : ℝ, |t| ≤ h0 → (z.1,z.2-t) ∈ C')
    {κ : ℝ → ℝ} (hc : ContDiff ℝ (⊤ : ℕ∞) κ) (hs : HasCompactSupport κ)
    (hks : tsupport κ ⊆ Icc (-1) 1) (hn : ∀ t, 0 ≤ κ t) (hi : ∫ t, κ t = 1)
    {A : ℝ} (hA : 0 ≤ A) (hbound : ∀ᵐ z ∂volume.restrict U, ‖u z‖ ≤ A)
    {h : ℝ} (hh : h ∈ Ioo 0 h0) :
    let wh := fun z : PParabolic.Space n × ℝ => ∫ t : ℝ, (h⁻¹*κ (t/h))*(U.indicator u) (z.1,z.2-t)
    let dh := fun z : PParabolic.Space n × ℝ => ∫ t : ℝ, (h⁻¹)^2*deriv κ (t/h)*(U.indicator u) (z.1,z.2-t)
    MemLp wh ∞ (volume.restrict C) ∧ MemLp dh ∞ (volume.restrict C) ∧
    (∀ᵐ z ∂volume.restrict C, ‖wh z‖ ≤ A) ∧
    (∀ᵐ z ∂volume.restrict C, HasDerivAt (fun t => wh (z.1,t)) (dh z) z.2) := by
  dsimp only
  have hum := (hu.memLp_compact hU hC' hC'U).1
  have hprops := PParabolic.Regularity.Internal.LocalEnergy.Weak.scaledCompactKernel_probability_data hc.continuous hs hn hi hh.1
  obtain ⟨hwm,hwb⟩ := PParabolic.Regularity.Internal.LocalEnergy.Weak.compact_time_convolution_bounded hC hC' hC'U hum hA hbound hh hbuffer
    hprops.1 hprops.2.1 (PParabolic.Regularity.Internal.LocalEnergy.Weak.scaledCompactKernel_support_subset hh.1 hks)
  have hdc : Continuous (fun t : ℝ => (h⁻¹)^2*deriv κ (t/h)) :=
    continuous_const.mul ((hc.continuous_deriv (by simp)).comp (continuous_id.div_const h))
  have hds : HasCompactSupport (fun t : ℝ => (h⁻¹)^2*deriv κ (t/h)) := by
    have hs' : HasCompactSupport (fun t : ℝ => deriv κ (t/h)) := by
      simpa only [div_eq_mul_inv,smul_eq_mul,mul_comm] using
        hs.deriv.comp_smul (c := h⁻¹) (inv_ne_zero hh.1.ne')
    exact hs'.mul_left
  obtain ⟨hdm,_⟩ := PParabolic.Regularity.Internal.LocalEnergy.Weak.compact_time_convolution_bounded hC hC' hC'U hum hA hbound hh hbuffer
    hdc hds (PParabolic.Regularity.Internal.LocalEnergy.Weak.scaled_deriv_kernel_support hks hh.1)
  have hnorm : ∫ t : ℝ, ‖h⁻¹*κ (t/h)‖ = 1 := by
    have hnn := hprops.2.2.1
    simp_rw [Real.norm_eq_abs,abs_of_nonneg (hnn _)]
    exact hprops.2.2.2
  refine ⟨hwm,hdm,by simpa only [hnorm,mul_one] using hwb,?_⟩
  let v := C'.indicator u
  have hv : MemLp v p.q volume := (memLp_indicator_iff_restrict hC'.measurableSet.nullMeasurableSet).2 hum
  rw [Measure.volume_eq_prod] at hv
  have hxf := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_memLp_time_fibers (volume : Measure (PParabolic.Space n)) p hv
  have hprod := (Measure.quasiMeasurePreserving_fst
    (μ := (volume : Measure (PParabolic.Space n))) (ν := (volume : Measure ℝ))).ae hxf
  rw [← Measure.volume_eq_prod] at hprod
  filter_upwards [ae_restrict_of_ae hprod,ae_restrict_mem hC.measurableSet] with z hz hzC
  have hd := PParabolic.Regularity.Internal.LocalEnergy.Weak.hasDerivAt_scaled_time_convolution hc hs (hz.locallyIntegrable p.q_one_lt.le) hh.1 z.2
  have hwin : ∀ z ∈ C, ∀ s : ℝ, |s| ≤ h → (z.1,z.2-s) ∈ C' :=
    fun z hz s hs => hbuffer z hz s (hs.trans hh.2.le)
  have he1 := PParabolic.Regularity.Internal.LocalEnergy.Weak.compact_time_convolution_zero_extension_locality hC'U
    (PParabolic.Regularity.Internal.LocalEnergy.Weak.scaled_deriv_kernel_support hks hh.1) hwin u z hzC
  have he2 := PParabolic.Regularity.Internal.LocalEnergy.Weak.compact_time_convolution_zero_extension_locality (Subset.rfl : C' ⊆ C')
    (PParabolic.Regularity.Internal.LocalEnergy.Weak.scaled_deriv_kernel_support hks hh.1) hwin u z hzC
  have hdeq : (∫ t : ℝ, (h⁻¹)^2*deriv κ (t/h)*v (z.1,z.2-t)) =
      ∫ t : ℝ, (h⁻¹)^2*deriv κ (t/h)*(U.indicator u) (z.1,z.2-t) := by
    simpa only [smul_eq_mul] using he2.trans he1.symm
  rw [hdeq] at hd
  exact hd.congr_of_eventuallyEq
    (PParabolic.Regularity.Internal.LocalEnergy.Weak.compact_time_convolution_extension_eventuallyEq hC'U hh hbuffer hks u hzC)

end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
open Filter
open scoped ENNReal ContDiff BoundedContinuousFunction

/-- The time shear used in convolution preserves the full triple product
measure. Its third coordinate (the kernel variable) is unchanged. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.measurePreserving_joint_time_sub {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SFinite μ] (ν : Measure ℝ) [SFinite ν] :
    MeasurePreserving (fun z : (α × ℝ) × ℝ => ((z.1.1,z.1.2-z.2),z.2))
      ((μ.prod volume).prod ν) ((μ.prod volume).prod ν) := by
  have ha := measurePreserving_prodAssoc μ (volume : Measure ℝ) ν
  exact (ha.symm MeasurableEquiv.prodAssoc).comp
    (((MeasurePreserving.id μ).prod (measurePreserving_sub_prod (volume : Measure ℝ) ν)).comp ha)

/-- Actual spacetime convolution duality, with Fubini justified by the
original L1 coefficient and the bounded smooth test. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.integral_joint_time_convolution_mul {n : ℕ}
    {f : PParabolic.Space n × ℝ → ℝ} (hf : Integrable f volume)
    {k : ℝ → ℝ} (hk : Integrable k volume)
    (q : (PParabolic.Space n × ℝ) →ᵇ ℝ) :
    Integrable (fun z : PParabolic.Space n × ℝ => (∫ s : ℝ, k s*f (z.1,z.2-s))*q z) volume ∧
    Integrable (fun s : ℝ => k s*(∫ z : PParabolic.Space n × ℝ, f z*q (z.1,z.2+s))) volume ∧
    (∫ z : PParabolic.Space n × ℝ, (∫ s : ℝ, k s*f (z.1,z.2-s))*q z) =
      ∫ s : ℝ, k s*(∫ z : PParabolic.Space n × ℝ, f z*q (z.1,z.2+s)) := by
  have hfp := hf.mul_prod hk
  rw [Measure.volume_eq_prod] at hfp
  have hs := (PParabolic.Regularity.Internal.LocalEnergy.Weak.measurePreserving_joint_time_sub (volume : Measure (PParabolic.Space n)) (volume : Measure ℝ)).integrable_comp_of_integrable hfp
  rw [← Measure.volume_eq_prod] at hs
  have hqt : MemLp (fun z : (PParabolic.Space n × ℝ) × ℝ => q z.1) ∞ (volume.prod volume) :=
    memLp_top_of_bound (q.continuous.comp continuous_fst).aestronglyMeasurable ‖q‖
      (Eventually.of_forall fun z => q.norm_coe_le_norm z.1)
  have hp : Integrable (fun z : (PParabolic.Space n × ℝ) × ℝ => k z.2*f (z.1.1,z.1.2-z.2)*q z.1)
      (volume.prod volume) := by
    have hv := hs.smul_of_top_right hqt
    convert hv using 1
    funext z
    change k z.2*f (z.1.1,z.1.2-z.2)*q z.1 = q z.1*(f (z.1.1,z.1.2-z.2)*k z.2)
    ring
  have heq (s : ℝ) : (∫ z : PParabolic.Space n × ℝ, k s*f (z.1,z.2-s)*q z) =
      k s*∫ z : PParabolic.Space n × ℝ, f z*q (z.1,z.2+s) := by
    simp_rw [mul_assoc]
    rw [integral_const_mul]
    congr 1
    have hm := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.spatialTimeTranslate_measurePreserving
      (volume : Measure (PParabolic.Space n)) s
    have hemb : MeasurableEmbedding (fun z : PParabolic.Space n × ℝ => (z.1,z.2+s)) :=
      ((MeasurableEquiv.refl (PParabolic.Space n)).prodCongr (MeasurableEquiv.addRight s)).measurableEmbedding
    have he := hm.integral_comp hemb (fun z : PParabolic.Space n × ℝ => f (z.1,z.2-s)*q z)
    rw [← Measure.volume_eq_prod] at he
    simpa only [add_sub_cancel_right,Prod.mk.eta] using he.symm
  have hleft : Integrable (fun z : PParabolic.Space n × ℝ => (∫ s : ℝ, k s*f (z.1,z.2-s))*q z) volume := by
    simpa only [integral_mul_const] using! hp.integral_prod_left
  have hright := hp.integral_prod_right
  simp_rw [heq] at hright
  refine ⟨hleft,hright,?_⟩
  simp_rw [← integral_mul_const]
  rw [integral_integral_swap hp]
  simp_rw [heq]

end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
open Filter
open scoped ENNReal ContDiff BoundedContinuousFunction

/-- A bounded smooth test supported in a finite-measure set is integrable,
with its genuine measure action bounded by the support mass. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.bounded_supported_test_integral {n : ℕ} (ρ : Measure (PParabolic.Space n × ℝ))
    {C : Set (PParabolic.Space n × ℝ)} (_hC : MeasurableSet C) (hρ : ρ C < (∞ : ℝ≥0∞))
    {q : PParabolic.Space n × ℝ → ℝ} (hq : Continuous q) (hs : Function.support q ⊆ C)
    {A : ℝ} (hbound : ∀ z, |q z| ≤ A) :
    Integrable q ρ ∧ |∫ z, q z ∂ρ| ≤ A*(ρ C).toReal := by
  let : IsFiniteMeasure (ρ.restrict C) := ⟨by rw [Measure.restrict_apply_univ]; exact hρ⟩
  have hm : MemLp q 1 (ρ.restrict C) :=
    MemLp.of_bound hq.aestronglyMeasurable A (Eventually.of_forall fun z => by
      simpa only [Real.norm_eq_abs] using hbound z)
  have hi := memLp_one_iff_integrable.mp hm
  have hi' : Integrable q ρ := (integrableOn_iff_integrable_of_support_subset hs).mp hi
  have heq : (∫ z in C, q z ∂ρ) = ∫ z, q z ∂ρ := setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun z hz => Function.notMem_support.mp (fun h => hz (hs h)))
  have hb := norm_integral_le_of_norm_le_const (μ := ρ.restrict C) (f := q) (C := A)
    (Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hbound z)
  rw [heq] at hb
  refine ⟨hi',?_⟩
  simpa only [Real.norm_eq_abs,Measure.real,Measure.restrict_apply_univ,mul_comm] using hb

/-- The literal source-measure convolution acts on an original smooth test
by the corresponding shifted source integral. Both integrability and Fubini
are proved from original local finiteness and the compact buffer. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.scaled_time_convolved_measure_action {n : ℕ}
    {U C C' : Set (PParabolic.Space n × ℝ)} (hC : IsCompact C) (hC' : IsCompact C')
    (hC'U : C' ⊆ U) (ρ : Measure U) [IsLocallyFiniteMeasure ρ]
    {h0 : ℝ} (hh0 : 0 < h0)
    (hbuffer : ∀ z ∈ C, ∀ t : ℝ, |t| ≤ h0 → (z.1,z.2-t) ∈ C')
    {κ : ℝ → ℝ} (hc : Continuous κ) (hs : HasCompactSupport κ)
    (hks : tsupport κ ⊆ Icc (-1) 1) (hn : ∀ t, 0 ≤ κ t) (hi : ∫ t, κ t = 1)
    {h : ℝ} (hh : h ∈ Ioo 0 h0) (φ : PParabolic.Analysis.smoothTestSubmodule (interior C))
    {A : ℝ} (hbound : ∀ z, |φ.val z| ≤ A) :
    let mh := Measure.map (fun z : U × ℝ => (z.1.val.1,z.1.val.2+z.2))
      (ρ.prod ((volume : Measure ℝ).withDensity (fun t => ENNReal.ofReal (h⁻¹*κ (t/h)))))
    Integrable φ.val mh ∧
    (∫ z, φ.val z ∂mh) =
      ∫ s : ℝ, (h⁻¹*κ (s/h))*(∫ z : U, φ.val (z.val.1,z.val.2+s) ∂ρ) ∧
    |∫ z, φ.val z ∂mh| ≤ A*(ρ (Subtype.val ⁻¹' C')).toReal := by
  let k : ℝ → ℝ := fun s => h⁻¹*κ (s/h)
  let ν := (volume : Measure ℝ).withDensity (fun s => ENNReal.ofReal (k s))
  let τ : U × ℝ → PParabolic.Space n × ℝ := fun z => (z.1.val.1,z.1.val.2+z.2)
  let mh := Measure.map τ (ρ.prod ν)
  have hJ : IsCompact (Subtype.val ⁻¹' C' : Set U) :=
    (Topology.IsEmbedding.subtypeVal).isInducing.isCompact_preimage' hC'
      (by simpa only [Subtype.range_coe_subtype,Set.ofPred_mem_eq] using hC'U)
  have hρJ := hJ.measure_lt_top (μ := ρ)
  have hmle : mh C ≤ ρ (Subtype.val ⁻¹' C') :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.scaled_time_convolved_measure_mass_le hC ρ hh0 hbuffer hc hs hks hn hi hh
  have hmfin : mh C < (∞ : ℝ≥0∞) := hmle.trans_lt hρJ
  have hφC : Function.support φ.val ⊆ C :=
    ((subset_tsupport φ.val).trans φ.property.2.2).trans interior_subset
  obtain ⟨hφi,hφb⟩ := PParabolic.Regularity.Internal.LocalEnergy.Weak.bounded_supported_test_integral mh hC.measurableSet hmfin
    φ.property.1.continuous hφC hbound
  have hτ : Measurable τ := by fun_prop
  have hφm : AEStronglyMeasurable φ.val mh := φ.property.1.continuous.aestronglyMeasurable
  have hip : Integrable (fun z : U × ℝ => φ.val (τ z)) (ρ.prod ν) :=
    (integrable_map_measure hφm hτ.aemeasurable).mp hφi
  have hprops := PParabolic.Regularity.Internal.LocalEnergy.Weak.scaledCompactKernel_probability_data hc hs hn hi hh.1
  let : IsProbabilityMeasure ν := PParabolic.Regularity.Internal.LocalEnergy.Weak.compact_scalar_kernel_probability hprops.1 hprops.2.1
    hprops.2.2.1 hprops.2.2.2
  refine ⟨hφi,?_,?_⟩
  · change (∫ z, φ.val z ∂Measure.map τ (ρ.prod ν)) = _
    rw [integral_map hτ.aemeasurable hφm,integral_prod_symm _ hip]
    exact PParabolic.Regularity.Internal.LocalEnergy.Weak.compact_scalar_kernel_integral hprops.1 hprops.2.2.1 _
  · apply hφb.trans
    have hA : 0 ≤ A := (abs_nonneg (φ.val 0)).trans (hbound 0)
    exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hρJ.ne hmle) hA

end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
open Filter
open scoped ENNReal ContDiff BoundedContinuousFunction

/-- Vector convolution duality uses genuine Bochner fibers and the bounded
physical gradient test; no coordinate representative is selected. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.integral_joint_time_convolution_inner {n : ℕ}
    {F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n} (hF : Integrable F volume)
    {k : ℝ → ℝ} (hk : Integrable k volume)
    (q : (PParabolic.Space n × ℝ) →ᵇ PParabolic.HilbertVec n) :
    Integrable (fun z : PParabolic.Space n × ℝ =>
      inner ℝ (∫ s : ℝ, k s • F (z.1,z.2-s)) (q z)) volume ∧
    Integrable (fun s : ℝ => k s*(∫ z : PParabolic.Space n × ℝ, inner ℝ (F z) (q (z.1,z.2+s)))) volume ∧
    (∫ z : PParabolic.Space n × ℝ, inner ℝ (∫ s : ℝ, k s • F (z.1,z.2-s)) (q z)) =
      ∫ s : ℝ, k s*(∫ z : PParabolic.Space n × ℝ, inner ℝ (F z) (q (z.1,z.2+s))) := by
  have hfp := hk.smul_prod hF
  have hfp' := hfp.swap
  rw [Measure.volume_eq_prod] at hfp'
  have hs := (PParabolic.Regularity.Internal.LocalEnergy.Weak.measurePreserving_joint_time_sub (volume : Measure (PParabolic.Space n))
    (volume : Measure ℝ)).integrable_comp_of_integrable hfp'
  rw [← Measure.volume_eq_prod] at hs
  have hs' : Integrable (fun z : (PParabolic.Space n × ℝ) × ℝ => k z.2 • F (z.1.1,z.1.2-z.2))
      (volume.prod volume) := by simpa only [Function.comp_def] using! hs
  have hp : Integrable (fun z : (PParabolic.Space n × ℝ) × ℝ =>
      inner ℝ (k z.2 • F (z.1.1,z.1.2-z.2)) (q z.1)) (volume.prod volume) := by
    apply (hs'.norm.mul_const ‖q‖).mono'
      (hs'.1.inner (q.continuous.comp continuous_fst).aestronglyMeasurable)
    apply Eventually.of_forall
    intro z
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (q.norm_coe_le_norm z.1) (norm_nonneg _))
  have hAe : (fun z : PParabolic.Space n × ℝ =>
      ∫ s : ℝ, inner ℝ (k s • F (z.1,z.2-s)) (q z)) =ᵐ[volume]
      (fun z : PParabolic.Space n × ℝ => inner ℝ (∫ s : ℝ, k s • F (z.1,z.2-s)) (q z)) := by
    filter_upwards [hs'.prod_right_ae] with z hz
    simpa only [real_inner_comm] using integral_inner (𝕜 := ℝ) hz (q z)
  have heq (s : ℝ) : (∫ z : PParabolic.Space n × ℝ, inner ℝ (k s • F (z.1,z.2-s)) (q z)) =
      k s*∫ z : PParabolic.Space n × ℝ, inner ℝ (F z) (q (z.1,z.2+s)) := by
    simp_rw [real_inner_smul_left]
    rw [integral_const_mul]
    congr 1
    have hm := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.spatialTimeTranslate_measurePreserving
      (volume : Measure (PParabolic.Space n)) s
    have hemb : MeasurableEmbedding (fun z : PParabolic.Space n × ℝ => (z.1,z.2+s)) :=
      ((MeasurableEquiv.refl (PParabolic.Space n)).prodCongr (MeasurableEquiv.addRight s)).measurableEmbedding
    have he := hm.integral_comp hemb (fun z : PParabolic.Space n × ℝ => inner ℝ (F (z.1,z.2-s)) (q z))
    rw [← Measure.volume_eq_prod] at he
    simpa only [add_sub_cancel_right,Prod.mk.eta] using he.symm
  have hi := hp.integral_prod_left.congr hAe
  have hir := hp.integral_prod_right
  simp_rw [heq] at hir
  refine ⟨hi,hir,?_⟩
  rw [← integral_congr_ae hAe,integral_integral_swap hp]
  simp_rw [heq]

end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
open Filter
open scoped ENNReal ContDiff BoundedContinuousFunction

/-- A kernel shift of the original target test is an actual source test,
with its exact time and physical spatial derivatives. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.exists_time_shifted_source_test {n : ℕ}
    {U C C' : Set (PParabolic.Space n × ℝ)} (hC'U : C' ⊆ U) {h0 : ℝ}
    (hbuffer : ∀ z ∈ C, ∀ t : ℝ, |t| ≤ h0 → (z.1,z.2-t) ∈ C')
    (φ : PParabolic.Analysis.smoothTestSubmodule (interior C)) {s : ℝ} (hs : |s| ≤ h0) :
    ∃ ψ : PParabolic.Analysis.smoothTestSubmodule U,
      (∀ z, ψ.val z = φ.val (z.1,z.2+s)) ∧ tsupport ψ.val ⊆ C' ∧
      (∀ z, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z = PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val (z.1,z.2+s)) ∧
      (∀ z, PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z = PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val (z.1,z.2+s)) := by
  let σ := Homeomorph.addRight ((0,s) : PParabolic.Space n × ℝ)
  have hadd (z : PParabolic.Space n × ℝ) : z+(0,s) = (z.1,z.2+s) :=
    Prod.ext (add_zero z.1) rfl
  have hψ : ContDiff ℝ (⊤ : ℕ∞) (φ.val ∘ σ) :=
    φ.property.1.comp (contDiff_id.add contDiff_const)
  have hcψ : HasCompactSupport (φ.val ∘ σ) := φ.property.2.1.comp_homeomorph σ
  have hsψ : tsupport (φ.val ∘ σ) ⊆ C' := by
    rw [tsupport_comp_eq_preimage φ.val σ]
    intro z hz
    have hzC : σ z ∈ C := interior_subset (φ.property.2.2 hz)
    have hb := hbuffer (σ z) hzC s hs
    change ((z+(0,s)).1,(z+(0,s)).2-s) ∈ C' at hb
    rw [hadd] at hb
    simpa only [add_sub_cancel_right,Prod.mk.eta] using hb
  let ψ : PParabolic.Analysis.smoothTestSubmodule U := ⟨φ.val ∘ σ,hψ,hcψ,hsψ.trans hC'U⟩
  have heq (z : PParabolic.Space n × ℝ) : ψ.val z = φ.val (z.1,z.2+s) := by
    change φ.val (z+(0,s)) = _
    rw [hadd]
  refine ⟨ψ,heq,hsψ,?_,?_⟩
  · intro z
    change fderiv ℝ (fun y => φ.val (y+(0,s))) z (0,1) = _
    rw [fderiv_comp_add_right,hadd]
    rfl
  · intro z
    apply PiLp.ext
    intro i
    change fderiv ℝ (fun y => φ.val (y+(0,s))) z (PParabolic.FunctionSpaces.Internal.basisVec i,0) = _
    rw [fderiv_comp_add_right,hadd]
    rfl

end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
open Filter
open scoped ENNReal ContDiff BoundedContinuousFunction

/-- The original residual identity for a shifted test is exactly the
compact-extension coefficient pairing. This is an equality of actual source
integrals, before any passage to nonsmooth tests. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.shifted_source_residual_pairing {n : ℕ} {p : PParabolic.Exponent}
    {U C C' : Set (PParabolic.Space n × ℝ)} (hC'U : C' ⊆ U) {h0 : ℝ}
    (hbuffer : ∀ z ∈ C, ∀ t : ℝ, |t| ≤ h0 → (z.1,z.2-t) ∈ C')
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n} (μ : Measure U)
    (hrep : ∀ ψ : PParabolic.Analysis.smoothTestSubmodule U,
      (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ z) = ∫ z : U, ψ.val z.val ∂μ)
    (φ : PParabolic.Analysis.smoothTestSubmodule (interior C)) {s : ℝ} (hs : |s| ≤ h0) :
    (∫ z : PParabolic.Space n × ℝ, -(C'.indicator u z)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val (z.1,z.2+s) +
      inner ℝ (C'.indicator (fun z => PParabolic.Equation.pFlux p (G z)) z)
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val (z.1,z.2+s))) =
      ∫ z : U, φ.val (z.val.1,z.val.2+s) ∂μ := by
  obtain ⟨ψ,heq,hsψ,hdt,hdg⟩ := PParabolic.Regularity.Internal.LocalEnergy.Weak.exists_time_shifted_source_test hC'U hbuffer φ hs
  have he (z : PParabolic.Space n × ℝ) :
      -(C'.indicator u z)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val (z.1,z.2+s) +
      inner ℝ (C'.indicator (fun z => PParabolic.Equation.pFlux p (G z)) z)
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val (z.1,z.2+s)) = PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ z := by
    rw [← hdt,← hdg]
    by_cases hz : z ∈ C'
    · simp only [indicator_of_mem hz,PParabolic.Equation.LocalEnergy.Weak.weakIntegrand]
    · have hnot : z ∉ tsupport ψ.val := fun h => hz (hsψ h)
      have hfd : fderiv ℝ ψ.val z = 0 := fderiv_of_notMem_tsupport ℝ hnot
      have hgrad : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z = 0 := by
        apply PiLp.ext
        intro i
        change fderiv ℝ ψ.val z (PParabolic.FunctionSpaces.Internal.basisVec i,0) = 0
        rw [hfd,zero_apply]
      simp only [indicator_of_notMem hz,PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative,hfd,zero_apply,hgrad,
        neg_zero,mul_zero,add_zero,PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,inner_zero_right]
  simp_rw [he]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)
    (fun z hz => PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u G ψ.val
      (fun h => hz (ψ.property.2.2 h))),hrep ψ]
  apply integral_congr_ae
  filter_upwards [] with z
  exact heq z.val

/-- Assuming `hu` is a raw weak supersolution on `U`, it determines a locally
finite regular measure and the convolution distribution equation on the
compact target collar. -/
theorem _root_.PParabolic.IsWeakSupersolutionWith.Internal.time_convolution_distribution {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.IsWeakSupersolutionWith p U u G)
    {C C' : Set (PParabolic.Space n × ℝ)} (hC : IsCompact C) (hC' : IsCompact C')
    (hC'U : C' ⊆ U) {h0 : ℝ} (hh0 : 0 < h0)
    (hbuffer : ∀ z ∈ C, ∀ t : ℝ, |t| ≤ h0 → (z.1,z.2-t) ∈ C')
    {κ : ℝ → ℝ} (hc : Continuous κ) (hs : HasCompactSupport κ)
    (hks : tsupport κ ⊆ Icc (-1) 1) (hn : ∀ t, 0 ≤ κ t) (hi : ∫ t, κ t = 1)
    :
    ∃ μ : Measure U, IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      (∀ ψ : PParabolic.Analysis.smoothTestSubmodule U,
        (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ z) = ∫ z : U, ψ.val z.val ∂μ) ∧
    ∀ h ∈ Ioo 0 h0,
    let wh := fun z : PParabolic.Space n × ℝ => ∫ s : ℝ, (h⁻¹*κ (s/h))*(U.indicator u) (z.1,z.2-s)
    let Fh := fun z : PParabolic.Space n × ℝ => ∫ s : ℝ,
      (h⁻¹*κ (s/h)) • (U.indicator (fun z => PParabolic.Equation.pFlux p (G z))) (z.1,z.2-s)
    let mh := Measure.map (fun z : U × ℝ => (z.1.val.1,z.1.val.2+z.2))
      (μ.prod ((volume : Measure ℝ).withDensity (fun t => ENNReal.ofReal (h⁻¹*κ (t/h)))))
    ∀ φ : PParabolic.Analysis.smoothTestSubmodule (interior C),
      Integrable (fun z => -(wh z)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z+
        inner ℝ (Fh z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) (volume.restrict C) ∧
      Integrable φ.val mh ∧
      (∫ z in C, -(wh z)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z+
        inner ℝ (Fh z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) = ∫ z, φ.val z ∂mh := by
  obtain ⟨_,μ,hμl,hμr,hrep⟩ := (PParabolic.IsWeakSupersolutionWith.Internal.exists_measure_original_gradient (hu := hu) hU)
  let : IsLocallyFiniteMeasure μ := hμl
  refine ⟨μ,hμl,hμr,hrep,?_⟩
  intro h hh
  dsimp only
  intro φ
  let k : ℝ → ℝ := fun s => h⁻¹*κ (s/h)
  let v := C'.indicator u
  let F := C'.indicator (fun z => PParabolic.Equation.pFlux p (G z))
  let V := fun z : PParabolic.Space n × ℝ => ∫ s : ℝ, k s*v (z.1,z.2-s)
  let A := fun z : PParabolic.Space n × ℝ => ∫ s : ℝ, k s • F (z.1,z.2-s)
  let : IsFiniteMeasure (volume.restrict C') :=
    isFiniteMeasure_restrict.mpr hC'.measure_lt_top.ne
  obtain ⟨hum,hGm⟩ := hu.1.memLp_compact hU hC' hC'U
  have hv : Integrable v volume :=
    (integrable_indicator_iff hC'.measurableSet).2 (hum.integrable p.q_one_lt.le)
  have hF : Integrable F volume :=
    (integrable_indicator_iff hC'.measurableSet).2
      ((PParabolic.Equation.Internal.memLp_pFlux p hGm).integrable p.dual.q_one_lt.le)
  have hkprops := PParabolic.Regularity.Internal.LocalEnergy.Weak.scaledCompactKernel_probability_data hc hs hn hi hh.1
  have hk : Integrable k volume := hkprops.1.integrable_of_hasCompactSupport hkprops.2.1
  have hct : Continuous (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val) :=
    (φ.property.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcgt : Continuous (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.continuous_testSpatialGradient_C1 (φ.property.1.of_le (by simp))
  have hsct : HasCompactSupport (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val) :=
    φ.property.2.1.fderiv_apply ℝ (0,1)
  have hscg : HasCompactSupport (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.hasCompactSupport_testSpatialGradient φ.property.2.1
  obtain ⟨Bt,hBt⟩ := hct.bounded_above_of_compact_support hsct
  obtain ⟨Bg,hBg⟩ := hcgt.bounded_above_of_compact_support hscg
  let qt := BoundedContinuousFunction.ofNormedAddCommGroup _ hct Bt hBt
  let qg := BoundedContinuousFunction.ofNormedAddCommGroup _ hcgt Bg hBg
  obtain ⟨hit,hirt,het⟩ := PParabolic.Regularity.Internal.LocalEnergy.Weak.integral_joint_time_convolution_mul hv hk qt
  obtain ⟨hig,hirg,heg⟩ := PParabolic.Regularity.Internal.LocalEnergy.Weak.integral_joint_time_convolution_inner hF hk qg
  simp only [qt,qg,BoundedContinuousFunction.coe_ofNormedAddCommGroup] at hit hirt het hig hirg heg
  change Integrable (fun z => V z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z) volume at hit
  change Integrable (fun z => inner ℝ (A z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) volume at hig
  have hpair : Integrable (fun z => -(V z)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z+
      inner ℝ (A z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) volume := by
    simpa only [qt,qg,BoundedContinuousFunction.coe_ofNormedAddCommGroup,neg_mul] using! hit.neg.add hig
  have hpint : (∫ z, -(V z)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z+inner ℝ (A z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) =
      ∫ s : ℝ, k s * ∫ z : PParabolic.Space n × ℝ, -v z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val (z.1,z.2+s)+
        inner ℝ (F z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val (z.1,z.2+s)) := by
    have hitn : Integrable (fun z => -(V z)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z) volume := by
      simpa only [neg_mul] using! hit.neg
    rw [integral_add hitn hig]
    simp_rw [neg_mul,integral_neg]
    have hirtn : Integrable (fun s : ℝ => -(k s*(∫ z : PParabolic.Space n × ℝ, v z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val (z.1,z.2+s)))) volume := by
      simpa only [Pi.neg_apply] using! hirt.neg
    rw [het,heg,← integral_neg,← integral_add hirtn hirg]
    apply integral_congr_ae
    filter_upwards [] with s
    have ht : Integrable (fun z : PParabolic.Space n × ℝ => v z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val (z.1,z.2+s)) volume := by
      have htop : MemLp (fun z : PParabolic.Space n × ℝ => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val (z.1,z.2+s)) ∞ volume :=
        memLp_top_of_bound (hct.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))).aestronglyMeasurable
          Bt (Eventually.of_forall fun z => hBt _)
      simpa only [smul_eq_mul,mul_comm] using! hv.smul_of_top_right htop
    have hg : Integrable (fun z : PParabolic.Space n × ℝ => inner ℝ (F z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val (z.1,z.2+s))) volume := by
      apply (hF.norm.mul_const Bg).mono'
        (hF.1.inner (hcgt.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))).aestronglyMeasurable)
      exact Eventually.of_forall fun z => (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hBg _) (norm_nonneg _))
    have htn : Integrable (fun z : PParabolic.Space n × ℝ => -(v z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val (z.1,z.2+s))) volume := by
      simpa only [Pi.neg_apply] using! ht.neg
    rw [integral_add htn hg,integral_neg]
    ring
  have hsrc : (∫ s : ℝ, k s * ∫ z : PParabolic.Space n × ℝ, -v z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val (z.1,z.2+s)+
        inner ℝ (F z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val (z.1,z.2+s))) =
      ∫ s : ℝ, k s*(∫ z : U, φ.val (z.val.1,z.val.2+s) ∂μ) := by
    apply integral_congr_ae
    filter_upwards [] with s
    by_cases hzero : k s = 0
    · simp only [hzero,zero_mul]
    · have hbs := PParabolic.Regularity.Internal.LocalEnergy.Weak.scaledCompactKernel_support_subset hh.1 hks (Function.mem_support.mpr hzero)
      rw [PParabolic.Regularity.Internal.LocalEnergy.Weak.shifted_source_residual_pairing hC'U hbuffer μ hrep φ
        ((abs_le.mpr hbs).trans hh.2.le)]
  have hφb : ∀ z, |φ.val z| ≤ ‖PParabolic.Analysis.Internal.PotentialTheory.smoothTestToBCF φ‖ := fun z => by
    simpa only [Real.norm_eq_abs,PParabolic.Analysis.Internal.PotentialTheory.smoothTestToBCF_apply] using
      (PParabolic.Analysis.Internal.PotentialTheory.smoothTestToBCF φ).norm_coe_le_norm z
  obtain ⟨hmi,hmact,_⟩ := PParabolic.Regularity.Internal.LocalEnergy.Weak.scaled_time_convolved_measure_action hC hC' hC'U μ hh0 hbuffer
    hc hs hks hn hi hh φ hφb
  have hloc {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      (f : PParabolic.Space n × ℝ → X) (z : PParabolic.Space n × ℝ) (hz : z ∈ C) :
      (∫ s : ℝ, k s • (C'.indicator f) (z.1,z.2-s)) =
      ∫ s : ℝ, k s • (U.indicator f) (z.1,z.2-s) := by
    have hwin : ∀ z ∈ C, ∀ s : ℝ, |s| ≤ h → (z.1,z.2-s) ∈ C' :=
      fun z hz s hs => hbuffer z hz s (hs.trans hh.2.le)
    have he1 := PParabolic.Regularity.Internal.LocalEnergy.Weak.compact_time_convolution_zero_extension_locality hC'U
      (PParabolic.Regularity.Internal.LocalEnergy.Weak.scaledCompactKernel_support_subset hh.1 hks) hwin f z hz
    have he2 := PParabolic.Regularity.Internal.LocalEnergy.Weak.compact_time_convolution_zero_extension_locality (Subset.rfl : C' ⊆ C')
      (PParabolic.Regularity.Internal.LocalEnergy.Weak.scaledCompactKernel_support_subset hh.1 hks) hwin f z hz
    exact he2.trans he1.symm
  have hEq : (fun z => -(V z)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z+inner ℝ (A z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) =ᵐ[volume.restrict C]
      (fun z => -(∫ s : ℝ, k s*(U.indicator u) (z.1,z.2-s))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z+
        inner ℝ (∫ s : ℝ, k s • (U.indicator (fun z => PParabolic.Equation.pFlux p (G z))) (z.1,z.2-s))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) := by
    filter_upwards [ae_restrict_mem hC.measurableSet] with z hz
    have he := hloc u z hz
    simp only [smul_eq_mul] at he
    rw [show V z = _ from he,show A z = _ from hloc (fun z => PParabolic.Equation.pFlux p (G z)) z hz]
  refine ⟨(hpair.restrict (s := C)).congr hEq,hmi,?_⟩
  rw [← integral_congr_ae hEq]
  have hext : (∫ z in C, -(V z)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z+inner ℝ (A z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) =
      ∫ z, -(V z)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z+inner ℝ (A z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    have hnφ : z ∉ tsupport φ.val := fun h => hz (interior_subset (φ.property.2.2 h))
    have hfd := fderiv_of_notMem_tsupport ℝ hnφ
    have hgr : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z = 0 := by
      apply PiLp.ext
      intro i
      change fderiv ℝ φ.val z (PParabolic.FunctionSpaces.Internal.basisVec i,0) = 0
      rw [hfd,zero_apply]
    simp only [PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative,hfd,zero_apply,hgr,mul_zero,inner_zero_right,add_zero]
  exact hext.trans (hpint.trans (hsrc.trans hmact.symm))

end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
open ContinuousLinearMap
open scoped Convolution
@[expose] def _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.scaledTimeConvolution (κ f : ℝ → ℝ) (h : ℝ) : ℝ → ℝ :=
  fun t => ∫ s : ℝ, h⁻¹ * κ (s / h) * f (t - s)

@[expose] def _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.scaledTimeConvolutionDerivative (κ f : ℝ → ℝ) (h : ℝ) : ℝ → ℝ :=
  fun t => ∫ s : ℝ, (h⁻¹)^2 * deriv κ (s / h) * f (t - s)

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.signedPrimitive_hasDerivAt (e r : ℝ) :
    HasDerivAt (PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive e) (PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e r) r := by
  have hcont : Continuous (PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e) :=
    ((LipschitzWith.id.min_const e).const_max (-e)).continuous
  exact intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable 0 r) (hcont.stronglyMeasurableAtFilter _ _)
    hcont.continuousAt

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.signedPrimitive_contDiff_one (e : ℝ) :
    ContDiff ℝ 1 (PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive e) := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun r => (PParabolic.Regularity.Internal.LocalEnergy.Weak.signedPrimitive_hasDerivAt e r).differentiableAt, ?_⟩
  have hd : deriv (PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive e) = PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e :=
    funext fun r => (PParabolic.Regularity.Internal.LocalEnergy.Weak.signedPrimitive_hasDerivAt e r).deriv
  rw [hd]
  exact ((LipschitzWith.id.min_const e).const_max (-e)).continuous

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.scaled_time_convolution_contDiff
    {κ f : ℝ → ℝ} (hκ : ContDiff ℝ (⊤ : ℕ∞) κ)
    (hκc : HasCompactSupport κ) (hf : LocallyIntegrable f)
    {h : ℝ} (hh : 0 < h) :
    ContDiff ℝ (⊤ : ℕ∞) (PParabolic.Regularity.Internal.LocalEnergy.Weak.scaledTimeConvolution κ f h) := by
  let k : ℝ → ℝ := fun s => h⁻¹ * κ (s / h)
  have hcomp : HasCompactSupport (fun s : ℝ => κ (s / h)) := by
    simpa only [div_eq_mul_inv, smul_eq_mul, mul_comm] using
      hκc.comp_smul (c := h⁻¹) (inv_ne_zero hh.ne')
  have hkcomp' : HasCompactSupport ((fun _ : ℝ => h⁻¹) * (fun s => κ (s / h))) :=
    hcomp.mul_left
  have hkcomp : HasCompactSupport k := by
    change HasCompactSupport ((fun _ : ℝ => h⁻¹) * (fun s => κ (s / h)))
    exact hkcomp'
  have hkcontDiff : ContDiff ℝ (⊤ : ℕ∞) k := by
    change ContDiff ℝ (⊤ : ℕ∞) ((fun _ : ℝ => h⁻¹) * (κ ∘ fun s => s / h))
    exact contDiff_const.mul (hκ.comp (contDiff_id.div_const h))
  change ContDiff ℝ (⊤ : ℕ∞) (k ⋆[lsmul ℝ ℝ, volume] f)
  exact hkcomp.contDiff_convolution_left (lsmul ℝ ℝ) hkcontDiff hf

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.integral_signed_primitive_by_parts
    {W D ζ : ℝ → ℝ} (hW : ContDiff ℝ (⊤ : ℕ∞) W)
    (hD : ∀ t, HasDerivAt W (D t) t)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hζc : HasCompactSupport ζ)
    (e : ℝ) :
    (∫ t : ℝ, D t * ζ t * PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e (W t)) =
      -∫ t : ℝ, PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive e (W t) * deriv ζ t := by
  let P : ℝ → ℝ := fun t => ζ t * PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive e (W t)
  have hW1 : ContDiff ℝ 1 W := hW.of_le (by simp)
  have hζ1 : ContDiff ℝ 1 ζ := hζ.of_le (by simp)
  have hP : ContDiff ℝ 1 P := by
    dsimp [P]
    exact hζ1.mul ((PParabolic.Regularity.Internal.LocalEnergy.Weak.signedPrimitive_contDiff_one e).comp hW1)
  have hPc : HasCompactSupport P := by
    dsimp [P]
    exact hζc.mul_right
  have hPcont : Continuous P := hP.continuous
  have hPderiv : Continuous (deriv P) := hP.continuous_deriv (by norm_num)
  have hPint : Integrable P volume := hPcont.integrable_of_hasCompactSupport hPc
  have hPderivInt : Integrable (deriv P) volume :=
    hPderiv.integrable_of_hasCompactSupport hPc.deriv
  have hzero : (∫ t : ℝ, deriv P t) = 0 :=
    integral_eq_zero_of_hasDerivAt_of_integrable
      (fun t => (hP.differentiable one_ne_zero t).hasDerivAt) hPderivInt hPint
  have hformula (t : ℝ) : deriv P t =
      deriv ζ t * PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive e (W t) +
        ζ t * PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e (W t) * D t := by
    have hζt : HasDerivAt ζ (deriv ζ t) t :=
      (hζ.differentiable (by simp) t).hasDerivAt
    have hHt : HasDerivAt (fun x => PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive e (W x))
        (PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e (W t) * D t) t :=
      (PParabolic.Regularity.Internal.LocalEnergy.Weak.signedPrimitive_hasDerivAt e (W t)).comp t (hD t)
    have hprod := hζt.mul hHt
    change deriv (ζ * fun x => PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive e (W x)) t = _
    rw [hprod.deriv]
    ring
  have hleft : Integrable
      (fun t : ℝ => deriv ζ t * PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive e (W t)) volume := by
    have hc : HasCompactSupport
        (fun t : ℝ => deriv ζ t * PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive e (W t)) := by
      change HasCompactSupport (deriv ζ * fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive e (W t))
      exact hζc.deriv.mul_right
    have hcont : Continuous
        (fun t : ℝ => deriv ζ t * PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive e (W t)) :=
      (hζ.continuous_deriv (by simp)).mul
        ((PParabolic.Regularity.Internal.LocalEnergy.Weak.signedPrimitive_contDiff_one e).continuous.comp hW.continuous)
    exact hcont.integrable_of_hasCompactSupport hc
  have hright : Integrable
      (fun t : ℝ => ζ t * PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e (W t) * D t) volume := by
    have hζT : HasCompactSupport (fun t : ℝ =>
        ζ t * PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e (W t)) := hζc.mul_right
    have hc : HasCompactSupport
        (fun t : ℝ => ζ t * PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e (W t) * D t) := hζT.mul_right
    have hDcont : Continuous D := by
      have heq : D = deriv W := funext fun t => (hD t).deriv.symm
      rw [heq]
      exact hW.continuous_deriv (by simp)
    have hcont : Continuous
        (fun t : ℝ => ζ t * PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e (W t) * D t) :=
      (hζ.continuous.mul (((LipschitzWith.id.min_const e).const_max (-e)).continuous.comp
        hW.continuous)).mul hDcont
    exact hcont.integrable_of_hasCompactSupport hc
  have hz := hzero
  rw [show (fun t : ℝ => deriv P t) =
      (fun t => deriv ζ t * PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive e (W t) +
        ζ t * PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e (W t) * D t) from funext hformula,
    integral_add hleft hright] at hz
  have hresult : (∫ t : ℝ, ζ t * PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e (W t) * D t) =
      -(∫ t : ℝ, deriv ζ t * PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive e (W t)) := by linarith
  calc
    _ = ∫ t : ℝ, ζ t * PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e (W t) * D t := by
      apply integral_congr_ae
      filter_upwards [] with t
      ring
    _ = -(∫ t : ℝ, deriv ζ t * PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive e (W t)) := hresult
    _ = -∫ t : ℝ, PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive e (W t) * deriv ζ t := by
      congr 1
      apply integral_congr_ae
      filter_upwards [] with t
      ring

private theorem signed_primitive_time_error_bound
    {W ζ : ℝ → ℝ} (hW : ContDiff ℝ (⊤ : ℕ∞) W)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hζc : HasCompactSupport ζ)
    {e B : ℝ} (he : 0 < e)
    (hWb : ∀ t, |W t| ≤ B) :
    |∫ t : ℝ, PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive e (W t) * deriv ζ t| ≤
      e * B * ∫ t : ℝ, |deriv ζ t| := by
  have hHnonneg (t : ℝ) : 0 ≤ PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive e (W t) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.source_signed_truncation_calculus e he).1 (W t) |>.1
  have hHbound (t : ℝ) : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive e (W t) ≤ e * B :=
    ((PParabolic.Equation.Internal.LocalEnergy.Weak.source_signed_truncation_calculus e he).1 (W t)).2.trans
      (mul_le_mul_of_nonneg_left (hWb t) he.le)
  have hI : Integrable
      (fun t : ℝ => PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive e (W t) * deriv ζ t) volume := by
    have hc : HasCompactSupport
        (fun t : ℝ => PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive e (W t) * deriv ζ t) := by
      change HasCompactSupport (PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive e ∘ W * deriv ζ)
      exact hζc.deriv.mul_left
    have hcont : Continuous
        (fun t : ℝ => PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive e (W t) * deriv ζ t) :=
      ((PParabolic.Regularity.Internal.LocalEnergy.Weak.signedPrimitive_contDiff_one e).continuous.comp hW.continuous).mul
        (hζ.continuous_deriv (by simp))
    exact hcont.integrable_of_hasCompactSupport hc
  have hmajor : Integrable
      (fun t : ℝ => e * B * |deriv ζ t|) volume := by
    have hc : HasCompactSupport (fun t : ℝ => e * B * |deriv ζ t|) :=
      (hζc.deriv.norm).mul_left
    have hcont : Continuous (fun t : ℝ => e * B * |deriv ζ t|) :=
      continuous_const.mul ((hζ.continuous_deriv (by simp)).norm)
    exact hcont.integrable_of_hasCompactSupport hc
  have hpoint (t : ℝ) :
      |PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive e (W t) * deriv ζ t| ≤ e * B * |deriv ζ t| := by
    rw [abs_mul, abs_of_nonneg (hHnonneg t)]
    exact mul_le_mul_of_nonneg_right (hHbound t) (abs_nonneg _)
  calc
    |∫ t : ℝ, PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive e (W t) * deriv ζ t| ≤
        ∫ t : ℝ, |PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive e (W t) * deriv ζ t| :=
      abs_integral_le_integral_abs
    _ ≤ ∫ t : ℝ, e * B * |deriv ζ t| := integral_mono hI.norm hmajor hpoint
    _ = e * B * ∫ t : ℝ, |deriv ζ t| := by rw [integral_const_mul]

private theorem scaled_time_convolution_signed_primitive_by_parts
    {κ f ζ : ℝ → ℝ} (hκ : ContDiff ℝ (⊤ : ℕ∞) κ)
    (hκc : HasCompactSupport κ) (hf : LocallyIntegrable f)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hζc : HasCompactSupport ζ)
    {h e : ℝ} (hh : 0 < h) :
    (∫ t : ℝ, PParabolic.Regularity.Internal.LocalEnergy.Weak.scaledTimeConvolutionDerivative κ f h t * ζ t *
      PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e (PParabolic.Regularity.Internal.LocalEnergy.Weak.scaledTimeConvolution κ f h t)) =
      -∫ t : ℝ, PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive e (PParabolic.Regularity.Internal.LocalEnergy.Weak.scaledTimeConvolution κ f h t) * deriv ζ t := by
  apply PParabolic.Regularity.Internal.LocalEnergy.Weak.integral_signed_primitive_by_parts
    (PParabolic.Regularity.Internal.LocalEnergy.Weak.scaled_time_convolution_contDiff hκ hκc hf hh)
  · intro t
    exact PParabolic.Regularity.Internal.LocalEnergy.Weak.hasDerivAt_scaled_time_convolution hκ hκc hf hh t
  · exact hζ
  · exact hζc

end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
open Filter
open scoped ENNReal ContDiff BoundedContinuousFunction

/-- Classical compact testing of the smooth temporal convolution, on each
actual integrable fiber. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.integral_smooth_time_test_by_parts {W D q : ℝ → ℝ}
    (hW : ContDiff ℝ (⊤ : ℕ∞) W) (hD : ∀ t, HasDerivAt W (D t) t)
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hcq : HasCompactSupport q) :
    (∫ t : ℝ, D t*q t) = -∫ t : ℝ, W t*deriv q t := by
  let P := W*q
  have hP : ContDiff ℝ 1 P := (hW.mul hq).of_le (by simp)
  have hcP : HasCompactSupport P := hcq.mul_left
  have hDcont : Continuous D := by
    rw [show D = deriv W from funext fun t => (hD t).deriv.symm]
    exact hW.continuous_deriv (by simp)
  have hiD : Integrable (fun t => D t*q t) volume :=
    (hDcont.mul hq.continuous).integrable_of_hasCompactSupport hcq.mul_left
  have hiW : Integrable (fun t => W t*deriv q t) volume :=
    (hW.continuous.mul (hq.continuous_deriv (by simp))).integrable_of_hasCompactSupport hcq.deriv.mul_left
  have hPi : Integrable P volume := hP.continuous.integrable_of_hasCompactSupport hcP
  have hPdi : Integrable (deriv P) volume := (hP.continuous_deriv (by simp)).integrable_of_hasCompactSupport hcP.deriv
  have hz := integral_eq_zero_of_hasDerivAt_of_integrable
    (fun t => (hP.differentiable one_ne_zero t).hasDerivAt) hPdi hPi
  have hd (t : ℝ) : deriv P t = D t*q t+W t*deriv q t :=
    ((hD t).mul (hq.differentiable (by simp) t).hasDerivAt).deriv
  rw [show deriv P = fun t => D t*q t+W t*deriv q t from funext hd,
    integral_add hiD hiW] at hz
  linarith only [hz]

/-- Whole-spacetime temporal integration by parts for the literal compact
kernel convolution. Original bounded raw data supply all integrability;
only the convolution is differentiated. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.integral_global_convolution_time_test {n : ℕ} (p : PParabolic.Exponent)
    {v : PParabolic.Space n × ℝ → ℝ} (hv : MemLp v p.q volume)
    {A : ℝ} (hbound : ∀ᵐ z ∂volume, ‖v z‖ ≤ A)
    {κ : ℝ → ℝ} (hc : ContDiff ℝ (⊤ : ℕ∞) κ) (hs : HasCompactSupport κ)
    {h : ℝ} (hh : 0 < h) (q : PParabolic.Space n × ℝ → ℝ)
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hcq : HasCompactSupport q) :
    let V := fun z : PParabolic.Space n × ℝ => PParabolic.Regularity.Internal.LocalEnergy.Weak.scaledTimeConvolution κ (fun t => v (z.1,t)) h z.2
    let D := fun z : PParabolic.Space n × ℝ => PParabolic.Regularity.Internal.LocalEnergy.Weak.scaledTimeConvolutionDerivative κ (fun t => v (z.1,t)) h z.2
    Integrable (fun z => D z*q z) volume ∧
    Integrable (fun z => V z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q z) volume ∧
    (∫ z, D z*q z) = -∫ z, V z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q z := by
  dsimp only
  let k := fun s : ℝ => h⁻¹*κ (s/h)
  let dk := fun s : ℝ => (h⁻¹)^2*deriv κ (s/h)
  have hk : Continuous k := continuous_const.mul (hc.continuous.comp (continuous_id.div_const h))
  have hkc : HasCompactSupport k := by
    have hh' := hs.comp_smul (c := h⁻¹) (inv_ne_zero hh.ne')
    have hc' : HasCompactSupport (fun s : ℝ => κ (s/h)) := by
      simpa only [div_eq_mul_inv,smul_eq_mul,mul_comm] using hh'
    exact hc'.mul_left
  have hdk : Continuous dk := continuous_const.mul ((hc.continuous_deriv (by simp)).comp (continuous_id.div_const h))
  have hdkc : HasCompactSupport dk := by
    have hc' : HasCompactSupport (fun s : ℝ => deriv κ (s/h)) := by
      simpa only [div_eq_mul_inv,smul_eq_mul,mul_comm] using
        hs.deriv.comp_smul (c := h⁻¹) (inv_ne_zero hh.ne')
    exact hc'.mul_left
  have hvp := hv
  have hbp := hbound
  rw [Measure.volume_eq_prod] at hvp hbp
  have hV := (PParabolic.Regularity.Internal.LocalEnergy.Weak.joint_time_convolution_bound (volume : Measure (PParabolic.Space n)) hvp.aestronglyMeasurable hbp hk hkc).2.2
  have hD := (PParabolic.Regularity.Internal.LocalEnergy.Weak.joint_time_convolution_bound (volume : Measure (PParabolic.Space n)) hvp.aestronglyMeasurable hbp hdk hdkc).2.2
  rw [← Measure.volume_eq_prod] at hV hD
  have hqi : Integrable q volume := hq.continuous.integrable_of_hasCompactSupport hcq
  have hqti : Integrable (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q) volume :=
    ((hq.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hcq.fderiv_apply ℝ (0,1))
  have hiD : Integrable (fun z : PParabolic.Space n × ℝ =>
      PParabolic.Regularity.Internal.LocalEnergy.Weak.scaledTimeConvolutionDerivative κ (fun t => v (z.1,t)) h z.2*q z) volume := by
    simpa only [smul_eq_mul,mul_comm,PParabolic.Regularity.Internal.LocalEnergy.Weak.scaledTimeConvolutionDerivative,dk] using! hqi.smul_of_top_right hD
  have hiV : Integrable (fun z : PParabolic.Space n × ℝ =>
      PParabolic.Regularity.Internal.LocalEnergy.Weak.scaledTimeConvolution κ (fun t => v (z.1,t)) h z.2*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q z) volume := by
    simpa only [smul_eq_mul,mul_comm,PParabolic.Regularity.Internal.LocalEnergy.Weak.scaledTimeConvolution,k] using! hqti.smul_of_top_right hV
  refine ⟨hiD,hiV,?_⟩
  rw [Measure.volume_eq_prod] at hiD hiV ⊢
  rw [integral_prod _ hiD,integral_prod _ hiV,← integral_neg]
  apply integral_congr_ae
  filter_upwards [PParabolic.Equation.Internal.LocalEnergy.Weak.ae_memLp_time_fibers (volume : Measure (PParabolic.Space n)) p hvp] with x hx
  have hqx : ContDiff ℝ (⊤ : ℕ∞) (fun t => q (x,t)) :=
    hq.comp (contDiff_const.prodMk contDiff_id)
  have hqcx : HasCompactSupport (fun t => q (x,t)) := PParabolic.Equation.Internal.LocalEnergy.Weak.hasCompactSupport_time_section hcq x
  have hdt (t : ℝ) : deriv (fun s => q (x,s)) t = PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q (x,t) := by
    exact ((hq.differentiable (by simp) (x,t)).hasFDerivAt.comp_hasDerivAt t
      (HasDerivAt.prodMk (hasDerivAt_const t x) (hasDerivAt_id t))).deriv
  simpa only [hdt,PParabolic.Regularity.Internal.LocalEnergy.Weak.scaledTimeConvolutionDerivative] using PParabolic.Regularity.Internal.LocalEnergy.Weak.integral_smooth_time_test_by_parts
    (PParabolic.Regularity.Internal.LocalEnergy.Weak.scaled_time_convolution_contDiff hc hs (hx.locallyIntegrable p.q_one_lt.le) hh)
    (PParabolic.Regularity.Internal.LocalEnergy.Weak.hasDerivAt_scaled_time_convolution hc hs (hx.locallyIntegrable p.q_one_lt.le) hh)
    hqx hqcx

end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
open Filter
open scoped ENNReal ContDiff BoundedContinuousFunction

/-- Buffer locality identifies a compact extension with the actual original
zero extension, including vector coefficients and signed kernels. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.compact_time_convolution_extension_eq {n : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {U C C' : Set (PParabolic.Space n × ℝ)} (hC'U : C' ⊆ U) {h0 h : ℝ}
    (hh : h ∈ Ioo 0 h0)
    (hb : ∀ z ∈ C, ∀ t : ℝ, |t| ≤ h0 → (z.1,z.2-t) ∈ C')
    {k : ℝ → ℝ} (hks : Function.support k ⊆ Icc (-h) h)
    (f : PParabolic.Space n × ℝ → X) {z : PParabolic.Space n × ℝ} (hz : z ∈ C) :
    (∫ s : ℝ, k s • (C'.indicator f) (z.1,z.2-s)) =
      ∫ s : ℝ, k s • (U.indicator f) (z.1,z.2-s) := by
  have hwin : ∀ z ∈ C, ∀ s : ℝ, |s| ≤ h → (z.1,z.2-s) ∈ C' :=
    fun z hz s hs => hb z hz s (hs.trans hh.2.le)
  exact (PParabolic.Regularity.Internal.LocalEnergy.Weak.compact_time_convolution_zero_extension_locality (Subset.rfl : C' ⊆ C') hks hwin f z hz).trans
    (PParabolic.Regularity.Internal.LocalEnergy.Weak.compact_time_convolution_zero_extension_locality hC'U hks hwin f z hz).symm

/-- The derivative coefficient of the original raw convolution has the
correct joint smooth-test action. The source itself has no time derivative. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen.time_convolution_time_test {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G)
    {C C' : Set (PParabolic.Space n × ℝ)} (hC : IsCompact C) (hC' : IsCompact C')
    (hC'U : C' ⊆ U) {h0 : ℝ}
    (hbuffer : ∀ z ∈ C, ∀ t : ℝ, |t| ≤ h0 → (z.1,z.2-t) ∈ C')
    {κ : ℝ → ℝ} (hc : ContDiff ℝ (⊤ : ℕ∞) κ) (hs : HasCompactSupport κ)
    (hks : tsupport κ ⊆ Icc (-1) 1)
    {A : ℝ} (hbound : ∀ᵐ z ∂volume.restrict U, ‖u z‖ ≤ A) (hA : 0 ≤ A)
    {h : ℝ} (hh : h ∈ Ioo 0 h0) (φ : PParabolic.Analysis.smoothTestSubmodule (interior C)) :
    let wh := fun z : PParabolic.Space n × ℝ => ∫ t : ℝ, (h⁻¹*κ (t/h))*(U.indicator u) (z.1,z.2-t)
    let dh := fun z : PParabolic.Space n × ℝ => ∫ t : ℝ, (h⁻¹)^2*deriv κ (t/h)*(U.indicator u) (z.1,z.2-t)
    Integrable (fun z => dh z*φ.val z) (volume.restrict C) ∧
    Integrable (fun z => wh z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z) (volume.restrict C) ∧
    (∫ z in C, dh z*φ.val z) = -∫ z in C, wh z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z := by
  dsimp only
  let v := C'.indicator u
  let V := fun z : PParabolic.Space n × ℝ => PParabolic.Regularity.Internal.LocalEnergy.Weak.scaledTimeConvolution κ (fun t => v (z.1,t)) h z.2
  let D := fun z : PParabolic.Space n × ℝ => PParabolic.Regularity.Internal.LocalEnergy.Weak.scaledTimeConvolutionDerivative κ (fun t => v (z.1,t)) h z.2
  have hv : MemLp v p.q volume := (memLp_indicator_iff_restrict hC'.measurableSet.nullMeasurableSet).2
    (hu.memLp_compact hU hC' hC'U).1
  have hvb := PParabolic.Regularity.Internal.LocalEnergy.Weak.compact_indicator_ae_bound hC' hC'U hA hbound
  obtain ⟨hiD,hiV,he⟩ := PParabolic.Regularity.Internal.LocalEnergy.Weak.integral_global_convolution_time_test p hv hvb hc hs hh.1
    φ.val φ.property.1 φ.property.2.1
  have heV (z : PParabolic.Space n × ℝ) (hz : z ∈ C) : V z =
      ∫ t : ℝ, (h⁻¹*κ (t/h))*(U.indicator u) (z.1,z.2-t) := by
    simpa only [smul_eq_mul,V,PParabolic.Regularity.Internal.LocalEnergy.Weak.scaledTimeConvolution] using
      PParabolic.Regularity.Internal.LocalEnergy.Weak.compact_time_convolution_extension_eq hC'U hh hbuffer
        (PParabolic.Regularity.Internal.LocalEnergy.Weak.scaledCompactKernel_support_subset hh.1 hks) u hz
  have heD (z : PParabolic.Space n × ℝ) (hz : z ∈ C) : D z =
      ∫ t : ℝ, (h⁻¹)^2*deriv κ (t/h)*(U.indicator u) (z.1,z.2-t) := by
    simpa only [smul_eq_mul,D,PParabolic.Regularity.Internal.LocalEnergy.Weak.scaledTimeConvolutionDerivative] using
      PParabolic.Regularity.Internal.LocalEnergy.Weak.compact_time_convolution_extension_eq hC'U hh hbuffer
        (PParabolic.Regularity.Internal.LocalEnergy.Weak.scaled_deriv_kernel_support hks hh.1) u hz
  have hED : (fun z => D z*φ.val z) =ᵐ[volume.restrict C]
      (fun z => (∫ t : ℝ, (h⁻¹)^2*deriv κ (t/h)*(U.indicator u) (z.1,z.2-t))*φ.val z) := by
    filter_upwards [ae_restrict_mem hC.measurableSet] with z hz
    rw [heD z hz]
  have hEV : (fun z => V z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z) =ᵐ[volume.restrict C]
      (fun z => (∫ t : ℝ, (h⁻¹*κ (t/h))*(U.indicator u) (z.1,z.2-t))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z) := by
    filter_upwards [ae_restrict_mem hC.measurableSet] with z hz
    rw [heV z hz]
  refine ⟨hiD.restrict.congr hED,hiV.restrict.congr hEV,?_⟩
  rw [← integral_congr_ae hED,← integral_congr_ae hEV]
  have hDC : (∫ z in C, D z*φ.val z) = ∫ z, D z*φ.val z := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    rw [image_eq_zero_of_notMem_tsupport (fun h => hz (interior_subset (φ.property.2.2 h))),mul_zero]
  have hVC : (∫ z in C, V z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z) = ∫ z, V z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    have hnφ : z ∉ tsupport φ.val := fun h => hz (interior_subset (φ.property.2.2 h))
    rw [PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative,fderiv_of_notMem_tsupport ℝ hnφ,zero_apply,mul_zero]
  rw [hDC,hVC]
  exact he

end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
open Filter
open scoped ENNReal ContDiff BoundedContinuousFunction

/-- The actual derivative and flux convolutions satisfy the original
supersolution's weak PDE, for one original representing measure at every width. -/
theorem _root_.PParabolic.IsWeakSupersolutionWith.Internal.time_convolution_equation {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.IsWeakSupersolutionWith p U u G)
    {C C' : Set (PParabolic.Space n × ℝ)} (hC : IsCompact C) (hC' : IsCompact C')
    (hC'U : C' ⊆ U) {h0 : ℝ} (hh0 : 0 < h0)
    (hbuffer : ∀ z ∈ C, ∀ t : ℝ, |t| ≤ h0 → (z.1,z.2-t) ∈ C')
    {κ : ℝ → ℝ} (hc : ContDiff ℝ (⊤ : ℕ∞) κ) (hs : HasCompactSupport κ)
    (hks : tsupport κ ⊆ Icc (-1) 1) (hn : ∀ t, 0 ≤ κ t) (hi : ∫ t, κ t = 1)
    {A : ℝ} (hbound : ∀ᵐ z ∂volume.restrict U, ‖u z‖ ≤ A) (hA : 0 ≤ A) :
    ∃ μ : Measure U, IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      (∀ ψ : PParabolic.Analysis.smoothTestSubmodule U,
        (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ z) = ∫ z : U, ψ.val z.val ∂μ) ∧
    ∀ h ∈ Ioo 0 h0,
    let dh := fun z : PParabolic.Space n × ℝ => ∫ t : ℝ, (h⁻¹)^2*deriv κ (t/h)*(U.indicator u) (z.1,z.2-t)
    let Fh := fun z : PParabolic.Space n × ℝ => ∫ s : ℝ,
      (h⁻¹*κ (s/h)) • (U.indicator (fun z => PParabolic.Equation.pFlux p (G z))) (z.1,z.2-s)
    let mh := Measure.map (fun z : U × ℝ => (z.1.val.1,z.1.val.2+z.2))
      (μ.prod ((volume : Measure ℝ).withDensity (fun t => ENNReal.ofReal (h⁻¹*κ (t/h)))))
    ∀ φ : PParabolic.Analysis.smoothTestSubmodule (interior C),
      Integrable (fun z => dh z*φ.val z+inner ℝ (Fh z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) (volume.restrict C) ∧
      Integrable φ.val mh ∧
      (∫ z in C, dh z*φ.val z+inner ℝ (Fh z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) = ∫ z, φ.val z ∂mh := by
  obtain ⟨μ,hμl,hμr,hrep,hdis⟩ := (PParabolic.IsWeakSupersolutionWith.Internal.time_convolution_distribution (hu := hu) hU hC hC' hC'U hh0
    hbuffer hc.continuous hs hks hn hi)
  refine ⟨μ,hμl,hμr,hrep,?_⟩
  intro h hh
  dsimp only
  intro φ
  obtain ⟨hid,hmi,he⟩ := hdis h hh φ
  obtain ⟨hiD,hiV,ht⟩ := hu.1.time_convolution_time_test hU hC hC' hC'U hbuffer hc hs hks hbound hA hh φ
  let W := fun z : PParabolic.Space n × ℝ => ∫ s : ℝ, (h⁻¹*κ (s/h))*(U.indicator u) (z.1,z.2-s)
  let D := fun z : PParabolic.Space n × ℝ => ∫ s : ℝ, (h⁻¹)^2*deriv κ (s/h)*(U.indicator u) (z.1,z.2-s)
  let F := fun z : PParabolic.Space n × ℝ => ∫ s : ℝ, (h⁻¹*κ (s/h)) •
    (U.indicator (fun z => PParabolic.Equation.pFlux p (G z))) (z.1,z.2-s)
  have hiF : Integrable (fun z => inner ℝ (F z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) (volume.restrict C) := by
    convert! hid.add hiV using 1
    funext z
    change inner ℝ (F z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z) =
      (-(W z)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z+inner ℝ (F z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z))+
        W z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z
    ring
  have hinV : Integrable (fun z => -(W z)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z) (volume.restrict C) := by
    simpa only [neg_mul] using! hiV.neg
  refine ⟨hiD.add hiF,hmi,?_⟩
  rw [integral_add hiD hiF,ht]
  rw [integral_add hinV hiF] at he
  simpa only [neg_mul,integral_neg] using he

/-- The literal local time convolution commutes with subtraction. All
Bochner subtraction identities hold on genuinely integrable joint fibers. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.compact_time_convolution_sub_ae {n : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] (p : PParabolic.Exponent)
    {U C C' : Set (PParabolic.Space n × ℝ)} (hC : IsCompact C) (hC' : IsCompact C')
    (hC'U : C' ⊆ U) {h0 h : ℝ} (hh : h ∈ Ioo 0 h0)
    (hb : ∀ z ∈ C, ∀ t : ℝ, |t| ≤ h0 → (z.1,z.2-t) ∈ C')
    {k : ℝ → ℝ} (hk : Continuous k) (hkc : HasCompactSupport k)
    (hks : Function.support k ⊆ Icc (-h) h)
    {f g : PParabolic.Space n × ℝ → X} (hf : MemLp f p.q (volume.restrict C'))
    (hg : MemLp g p.q (volume.restrict C')) :
    (fun z : PParabolic.Space n × ℝ => ∫ s : ℝ, k s • (U.indicator (f-g)) (z.1,z.2-s)) =ᵐ[volume.restrict C]
      (fun z => (∫ s : ℝ, k s • (U.indicator f) (z.1,z.2-s))-
        (∫ s : ℝ, k s • (U.indicator g) (z.1,z.2-s))) := by
  let : IsFiniteMeasure (volume.restrict C') := isFiniteMeasure_restrict.mpr hC'.measure_lt_top.ne
  have hfi : Integrable (C'.indicator f) volume :=
    (integrable_indicator_iff hC'.measurableSet).2 (hf.integrable p.q_one_lt.le)
  have hgi : Integrable (C'.indicator g) volume :=
    (integrable_indicator_iff hC'.measurableSet).2 (hg.integrable p.q_one_lt.le)
  have hk' := hk.integrable_of_hasCompactSupport hkc (μ := (volume : Measure ℝ))
  have hfprod := (hk'.smul_prod hfi).swap
  have hgprod := (hk'.smul_prod hgi).swap
  rw [Measure.volume_eq_prod] at hfprod hgprod
  have hfs := (PParabolic.Regularity.Internal.LocalEnergy.Weak.measurePreserving_joint_time_sub (volume : Measure (PParabolic.Space n)) (volume : Measure ℝ)).integrable_comp_of_integrable hfprod
  have hgs := (PParabolic.Regularity.Internal.LocalEnergy.Weak.measurePreserving_joint_time_sub (volume : Measure (PParabolic.Space n)) (volume : Measure ℝ)).integrable_comp_of_integrable hgprod
  rw [← Measure.volume_eq_prod] at hfs hgs
  filter_upwards [ae_restrict_of_ae hfs.prod_right_ae,ae_restrict_of_ae hgs.prod_right_ae,
    ae_restrict_mem hC.measurableSet] with z hfz hgz hz
  have he := PParabolic.Regularity.Internal.LocalEnergy.Weak.compact_time_convolution_extension_eq hC'U hh hb hks (f-g) hz
  have hef := PParabolic.Regularity.Internal.LocalEnergy.Weak.compact_time_convolution_extension_eq hC'U hh hb hks f hz
  have heg := PParabolic.Regularity.Internal.LocalEnergy.Weak.compact_time_convolution_extension_eq hC'U hh hb hks g hz
  rw [← he,← hef,← heg]
  calc
    _ = ∫ s : ℝ, k s • (C'.indicator f) (z.1,z.2-s)-k s • (C'.indicator g) (z.1,z.2-s) := by
      apply integral_congr_ae
      filter_upwards [] with s
      by_cases hm : (z.1,z.2-s) ∈ C'
      · rw [indicator_of_mem hm,indicator_of_mem hm,indicator_of_mem hm]
        change k s • (f (z.1,z.2-s)-g (z.1,z.2-s)) = _
        exact smul_sub _ _ _
      · rw [indicator_of_notMem hm,indicator_of_notMem hm,indicator_of_notMem hm]
        simp only [smul_zero,sub_self]
    _ = _ := integral_sub hfz hgz

end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
open Filter
open scoped ENNReal ContDiff BoundedContinuousFunction

/-- Original bounded raw supersolutions supply the literal Difference PDE
coefficients, their spatial and temporal transport, and both convolved source
measures. One pair of original representing measures works for every width. -/
theorem _root_.PParabolic.IsWeakSupersolutionWith.Internal.difference_convolution_transport {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    {u v : PParabolic.Space n × ℝ → ℝ} {G H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.IsWeakSupersolutionWith p U u G) (hv : PParabolic.IsWeakSupersolutionWith p U v H)
    {M : ℝ} (hM : 0 ≤ M)
    (hub : ∀ᵐ z ∂volume.restrict U, 0 ≤ u z ∧ u z ≤ M)
    (hvb : ∀ᵐ z ∂volume.restrict U, 0 ≤ v z ∧ v z ≤ M)
    {C C' : Set (PParabolic.Space n × ℝ)} (hC : IsCompact C) (hC' : IsCompact C')
    (hCC' : C ⊆ C') (hC'U : C' ⊆ U) {h0 : ℝ} (hh0 : 0 < h0)
    (hbuffer : ∀ z ∈ C, ∀ t : ℝ, |t| ≤ h0 → (z.1,z.2-t) ∈ C')
    {κ : ℝ → ℝ} (hc : ContDiff ℝ (⊤ : ℕ∞) κ) (hs : HasCompactSupport κ)
    (hks : tsupport κ ⊆ Icc (-1) 1) (hn : ∀ t, 0 ≤ κ t) (hi : ∫ t, κ t = 1) :
    ∃ μ ν : Measure U,
      IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧ IsLocallyFiniteMeasure ν ∧ Measure.Regular ν ∧
      (∀ ψ : PParabolic.Analysis.smoothTestSubmodule U,
        (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ z) = ∫ z : U, ψ.val z.val ∂μ) ∧
      (∀ ψ : PParabolic.Analysis.smoothTestSubmodule U,
        (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v H ψ z) = ∫ z : U, ψ.val z.val ∂ν) ∧
    let w := fun z => u z-v z
    let F := fun z => PParabolic.Equation.pFlux p (G z)-PParabolic.Equation.pFlux p (H z)
    let kh := fun h t : ℝ => h⁻¹*κ (t/h)
    let wh := fun (h : ℝ) (z : PParabolic.Space n × ℝ) => ∫ t : ℝ, kh h t*(U.indicator w) (z.1,z.2-t)
    let Gh := fun (h : ℝ) (z : PParabolic.Space n × ℝ) => ∫ t : ℝ, kh h t • (U.indicator (G-H)) (z.1,z.2-t)
    let Fh := fun (h : ℝ) (z : PParabolic.Space n × ℝ) => ∫ t : ℝ, kh h t • (U.indicator F) (z.1,z.2-t)
    let dh := fun (h : ℝ) (z : PParabolic.Space n × ℝ) => ∫ t : ℝ, (h⁻¹)^2*deriv κ (t/h)*(U.indicator w) (z.1,z.2-t)
    let mh := fun (ρ : Measure U) (h : ℝ) =>
      Measure.map (fun z : U × ℝ => (z.1.val.1,z.1.val.2+z.2))
        (ρ.prod ((volume : Measure ℝ).withDensity (fun t => ENNReal.ofReal (kh h t))))
    ∀ h ∈ Ioo 0 h0,
      PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (interior C) (wh h) (Gh h) ∧
      MemLp (wh h) ∞ (volume.restrict C) ∧ MemLp (dh h) ∞ (volume.restrict C) ∧
      (∀ᵐ z ∂volume.restrict C, ‖wh h z‖ ≤ 2*M) ∧
      (∀ᵐ z ∂volume.restrict C, HasDerivAt (fun t => wh h (z.1,t)) (dh h z) z.2) ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule (interior C),
        Integrable (fun z => dh h z*φ.val z+inner ℝ (Fh h z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) (volume.restrict C) ∧
        Integrable φ.val (mh μ h) ∧ Integrable φ.val (mh ν h) ∧
        (∫ z in C, dh h z*φ.val z+inner ℝ (Fh h z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) =
          (∫ z, φ.val z ∂mh μ h)-(∫ z, φ.val z ∂mh ν h)) := by
  have hun : ∀ᵐ z ∂volume.restrict U, ‖u z‖ ≤ M := by
    filter_upwards [hub] with z hz
    simpa only [Real.norm_eq_abs,abs_of_nonneg hz.1] using hz.2
  have hvn : ∀ᵐ z ∂volume.restrict U, ‖v z‖ ≤ M := by
    filter_upwards [hvb] with z hz
    simpa only [Real.norm_eq_abs,abs_of_nonneg hz.1] using hz.2
  obtain ⟨μ,hμl,hμr,hμrep,hμeq⟩ := (PParabolic.IsWeakSupersolutionWith.Internal.time_convolution_equation (hu := hu) hU hC hC' hC'U hh0 hbuffer hc hs hks hn hi hun hM)
  obtain ⟨ν,hνl,hνr,hνrep,hνeq⟩ := (PParabolic.IsWeakSupersolutionWith.Internal.time_convolution_equation (hu := hv) hU hC hC' hC'U hh0 hbuffer hc hs hks hn hi hvn hM)
  refine ⟨μ,ν,hμl,hμr,hνl,hνr,hμrep,hνrep,?_⟩
  dsimp only
  intro h hh
  have hw := hu.1.sub hv.1
  have hwn : ∀ᵐ z ∂volume.restrict U, ‖u z-v z‖ ≤ 2*M := by
    filter_upwards [hun,hvn] with z huz hvz
    exact (norm_sub_le _ _).trans (by linarith only [huz,hvz])
  have hE := hw.time_convolution_hasEnergy hU hC hC' hCC' hC'U hh0 hbuffer hc.continuous hs hks hn hi hh
  obtain ⟨hwm,hdm,hwb,hwd⟩ := hw.time_convolution_bounded_derivative hU hC hC' hC'U hbuffer hc hs hks hn hi
    (mul_nonneg (by norm_num) hM) hwn hh
  refine ⟨?_,hwm,hdm,hwb,hwd,?_⟩
  · simpa only [Pi.sub_apply] using! hE
  · intro φ
    obtain ⟨hiu,hmiu,heu⟩ := hμeq h hh φ
    obtain ⟨hiv,hmiv,hev⟩ := hνeq h hh φ
    obtain ⟨hup,hGp⟩ := hu.1.memLp_compact hU hC' hC'U
    obtain ⟨hvp,hHp⟩ := hv.1.memLp_compact hU hC' hC'U
    have hk := PParabolic.Regularity.Internal.LocalEnergy.Weak.scaledCompactKernel_probability_data hc.continuous hs hn hi hh.1
    have hdk : Continuous (fun s : ℝ => (h⁻¹)^2*deriv κ (s/h)) :=
      continuous_const.mul ((hc.continuous_deriv (by simp)).comp (continuous_id.div_const h))
    have hdkc : HasCompactSupport (fun s : ℝ => (h⁻¹)^2*deriv κ (s/h)) := by
      have hh' : HasCompactSupport (fun s : ℝ => deriv κ (s/h)) := by
        simpa only [div_eq_mul_inv,smul_eq_mul,mul_comm] using
          hs.deriv.comp_smul (c := h⁻¹) (inv_ne_zero hh.1.ne')
      exact hh'.mul_left
    have hD := PParabolic.Regularity.Internal.LocalEnergy.Weak.compact_time_convolution_sub_ae p hC hC' hC'U hh hbuffer hdk hdkc
      (PParabolic.Regularity.Internal.LocalEnergy.Weak.scaled_deriv_kernel_support hks hh.1) hup hvp
    have hF := PParabolic.Regularity.Internal.LocalEnergy.Weak.compact_time_convolution_sub_ae p.dual hC hC' hC'U hh hbuffer hk.1 hk.2.1
      (PParabolic.Regularity.Internal.LocalEnergy.Weak.scaledCompactKernel_support_subset hh.1 hks)
      (PParabolic.Equation.Internal.memLp_pFlux p hGp) (PParabolic.Equation.Internal.memLp_pFlux p hHp)
    simp only [smul_eq_mul] at hD
    rw [show u-v = (fun z => u z-v z) from by funext z; rfl] at hD
    rw [show ((fun z => PParabolic.Equation.pFlux p (G z))-(fun z => PParabolic.Equation.pFlux p (H z))) =
      (fun z => PParabolic.Equation.pFlux p (G z)-PParabolic.Equation.pFlux p (H z)) from by funext z; rfl] at hF
    have hEq : (fun z =>
        ((∫ s : ℝ, (h⁻¹)^2*deriv κ (s/h)*(U.indicator u) (z.1,z.2-s))*φ.val z+
          inner ℝ (∫ s : ℝ, (h⁻¹*κ (s/h)) • (U.indicator (fun z => PParabolic.Equation.pFlux p (G z))) (z.1,z.2-s)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z))-
        ((∫ s : ℝ, (h⁻¹)^2*deriv κ (s/h)*(U.indicator v) (z.1,z.2-s))*φ.val z+
          inner ℝ (∫ s : ℝ, (h⁻¹*κ (s/h)) • (U.indicator (fun z => PParabolic.Equation.pFlux p (H z))) (z.1,z.2-s)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z))) =ᵐ[volume.restrict C]
        (fun z => (∫ s : ℝ, (h⁻¹)^2*deriv κ (s/h)*(U.indicator (fun z => u z-v z)) (z.1,z.2-s))*φ.val z+
          inner ℝ (∫ s : ℝ, (h⁻¹*κ (s/h)) • (U.indicator (fun z => PParabolic.Equation.pFlux p (G z)-PParabolic.Equation.pFlux p (H z))) (z.1,z.2-s))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) := by
      filter_upwards [hD,hF] with z hzD hzF
      rw [hzD,hzF,inner_sub_left]
      ring
    refine ⟨?_,hmiu,hmiv,?_⟩
    · exact (hiu.sub hiv).congr hEq
    · rw [← integral_congr_ae hEq,integral_sub hiu hiv,heu,hev]

end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
open Filter
open scoped ENNReal ContDiff BoundedContinuousFunction

/-- The signed truncation rule on the raw energy carrier needs no PDE or
supersolution hypothesis. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen.signedTruncation {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G) {e : ℝ} (he : 0 < e) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U (fun z => PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e (u z))
      (fun z => if |u z| < e then G z else 0) := by
  have hmask : NullMeasurableSet {z | |u z| < e} (volume.restrict U) :=
    nullMeasurableSet_lt hu.1.norm.aemeasurable aemeasurable_const
  have hgm : AEStronglyMeasurable (fun z => if |u z| < e then G z else 0) (volume.restrict U) :=
    hu.2.1.indicator₀ hmask
  have hzero : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e 0 = 0 := by
    simp only [PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation,min_eq_left he.le,max_eq_right (neg_nonpos.mpr he.le)]
  refine ⟨(PParabolic.Equation.Internal.LocalEnergy.Weak.signedTruncation_lipschitz e).continuous.comp_aestronglyMeasurable hu.1,hgm,?_⟩
  intro D hD hcD a b hab hQU
  have hE := hu.2.2 D hD hcD a b hab hQU
  have hgLp : MemLp (fun z => if |u z| < e then G z else 0) p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := by
    have hm : AEStronglyMeasurable (fun z => if |u z| < e then G z else 0) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) :=
      hE.gradient_memLp.aestronglyMeasurable.indicator₀
        (nullMeasurableSet_lt hE.value_memLp.aestronglyMeasurable.norm.aemeasurable aemeasurable_const)
    apply hE.gradient_memLp.norm.mono' hm
    exact Eventually.of_forall fun z => by split_ifs; exact le_rfl; simpa only [norm_zero] using norm_nonneg (G z)
  refine ⟨(PParabolic.Equation.Internal.LocalEnergy.Weak.signedTruncation_lipschitz e).comp_memLp hzero hE.value_memLp,hgLp,?_⟩
  have hbD := hcD.isBounded.subset subset_closure
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hbD.measure_lt_top.ne
  filter_upwards [PParabolic.Analysis.Internal.ae_memLp_sections p hE.value_memLp,PParabolic.Analysis.Internal.ae_memLp_sections p hE.gradient_memLp,hE.weakGradient]
    with t hut hGt hwt
  let w : PParabolic.FunctionSpaces.W1pFunction D p.q :=
    { toFun := fun x => u (x,t)
      grad := fun x i => G (x,t) i
      memLp := hut
      gradMemLp := fun i => hGt.eval_piLp i
      hasWeakGradient := hwt }
  have hw := PParabolic.Equation.Internal.LocalEnergy.Weak.signed_truncation_weakGradient p D hD hbD w e he
  apply (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := hw) EventuallyEq.rfl)
  intro i
  exact Eventually.of_forall fun x => by
    change (if |u (x,t)| < e then G (x,t) i else 0) = (if |u (x,t)| < e then G (x,t) else 0) i
    split_ifs <;> rfl

end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
open Filter
open scoped ENNReal ContDiff BoundedContinuousFunction

/-- Multiplication by a genuine compact joint smooth cutoff preserves the
raw spatial energy and gives its literal product-rule physical gradient. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen.smooth_mul {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G) (ζ : PParabolic.Space n × ℝ → ℝ)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hcζ : HasCompactSupport ζ) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U (fun z => ζ z*u z)
      (fun z => ζ z • G z+u z • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z) := by
  have hζm : AEStronglyMeasurable ζ (volume.restrict U) := hζ.continuous.aestronglyMeasurable
  have hgζm : AEStronglyMeasurable (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ) (volume.restrict U) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.continuous_testSpatialGradient_C1 (hζ.of_le (by simp))).aestronglyMeasurable
  refine ⟨hζm.mul hu.1,(hζm.smul hu.2.1).add (hu.1.smul hgζm),?_⟩
  intro D hD hcD a b hab hQU
  have hE := hu.2.2 D hD hcD a b hab hQU
  have hbD := hcD.isBounded.subset subset_closure
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hbD.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo a b))))
  have hqm : MemLp ζ ∞ (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := hζ.continuous.memLp_of_hasCompactSupport hcζ
  have hdqm : MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ) ∞ (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient hζ hcζ _ _
  have hval : MemLp (fun z => ζ z*u z) p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := hqm.mul hE.value_memLp
  have hgrad : MemLp (fun z => ζ z • G z+u z • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z) p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := by
    have h₁ : MemLp (fun z => ζ z • G z) p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := hqm.smul hE.gradient_memLp
    have h₂ : MemLp (fun z => u z • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z) p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := hE.value_memLp.smul hdqm
    convert! h₁.add h₂ using 1
  refine ⟨hval,hgrad,?_⟩
  filter_upwards [PParabolic.Analysis.Internal.ae_memLp_sections p hE.value_memLp,PParabolic.Analysis.Internal.ae_memLp_sections p hE.gradient_memLp,hE.weakGradient]
    with t hut hGt hwt
  let w : PParabolic.FunctionSpaces.W1pFunction D p.q :=
    { toFun := fun x => u (x,t)
      grad := fun x i => G (x,t) i
      memLp := hut
      gradMemLp := fun i => hGt.eval_piLp i
      hasWeakGradient := hwt }
  have hsec : ContDiff ℝ (⊤ : ℕ∞) (fun x => ζ (x,t)) :=
    hζ.comp (contDiff_id.prodMk contDiff_const)
  have hw := PParabolic.FunctionSpaces.Internal.BoundaryTrace.weakGradient_compactSmooth_mul p hD w hsec
  apply (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := hw) EventuallyEq.rfl)
  intro i
  exact Eventually.of_forall fun x => by
    change ζ (x,t)*G (x,t) i+u (x,t)*fderiv ℝ (fun y => ζ (y,t)) x (PParabolic.FunctionSpaces.Internal.basisVec i) = _
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.fderiv_spatial_section (hζ.differentiable (by simp))]
    rfl

/-- The actual signed convolved test has the required spatial energy and
gradient, derived from raw source energy. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen.signed_convolution_test_energy {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    {u v : PParabolic.Space n × ℝ → ℝ} {G H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G) (hv : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U v H)
    {C C' : Set (PParabolic.Space n × ℝ)} (hC : IsCompact C) (hC' : IsCompact C')
    (hCC' : C ⊆ C') (hC'U : C' ⊆ U) {h0 : ℝ} (hh0 : 0 < h0)
    (hbuffer : ∀ z ∈ C, ∀ t : ℝ, |t| ≤ h0 → (z.1,z.2-t) ∈ C')
    {κ : ℝ → ℝ} (hc : Continuous κ) (hs : HasCompactSupport κ)
    (hks : tsupport κ ⊆ Icc (-1) 1) (hn : ∀ t, 0 ≤ κ t) (hi : ∫ t, κ t = 1)
    (ζ : PParabolic.Space n × ℝ → ℝ) (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hcζ : HasCompactSupport ζ)
    {h : ℝ} (hh : h ∈ Ioo 0 h0) {e : ℝ} (he : 0 < e) :
    let w := fun z => u z-v z
    let wh := fun z : PParabolic.Space n × ℝ => ∫ t : ℝ, (h⁻¹*κ (t/h))*(U.indicator w) (z.1,z.2-t)
    let Gh := fun z : PParabolic.Space n × ℝ => ∫ t : ℝ, (h⁻¹*κ (t/h)) • (U.indicator (G-H)) (z.1,z.2-t)
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (interior C) (fun z => ζ z*PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e (wh z))
      (fun z => ζ z • (if |wh z| < e then Gh z else 0)+PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e (wh z) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z) := by
  have hw := (hu.sub hv).time_convolution_hasEnergy hU hC hC' hCC' hC'U hh0 hbuffer hc hs hks hn hi hh
  have ht := (hw.signedTruncation he).smooth_mul ζ hζ hcζ
  simpa only [Pi.sub_apply] using! ht

end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
open Filter
open scoped ENNReal ContDiff BoundedContinuousFunction

/-- The actual compact signed test has genuine global value and gradient
memberships and the pointwise bound required by bounded joint density. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen.signed_convolution_test_data {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    {u v : PParabolic.Space n × ℝ → ℝ} {G H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G) (hv : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U v H)
    {C C' : Set (PParabolic.Space n × ℝ)} (hC : IsCompact C) (hC' : IsCompact C')
    (hCC' : C ⊆ C') (hC'U : C' ⊆ U) {h0 : ℝ} (hh0 : 0 < h0)
    (hbuffer : ∀ z ∈ C, ∀ t : ℝ, |t| ≤ h0 → (z.1,z.2-t) ∈ C')
    {κ : ℝ → ℝ} (hc : Continuous κ) (hs : HasCompactSupport κ)
    (hks : tsupport κ ⊆ Icc (-1) 1) (hn : ∀ t, 0 ≤ κ t) (hi : ∫ t, κ t = 1)
    (ζ : (PParabolic.Space n × ℝ) →ᵇ ℝ) (hζ : ContDiff ℝ (⊤ : ℕ∞) (ζ : PParabolic.Space n × ℝ → ℝ))
    (hcζ : HasCompactSupport (ζ : PParabolic.Space n × ℝ → ℝ)) (hsζ : tsupport (ζ : PParabolic.Space n × ℝ → ℝ) ⊆ interior C)
    {h : ℝ} (hh : h ∈ Ioo 0 h0) {e : ℝ} (he : 0 < e) :
    let w := fun z => u z-v z
    let wh := fun z : PParabolic.Space n × ℝ => ∫ t : ℝ, (h⁻¹*κ (t/h))*(U.indicator w) (z.1,z.2-t)
    let Gh := fun z : PParabolic.Space n × ℝ => ∫ t : ℝ, (h⁻¹*κ (t/h)) • (U.indicator (G-H)) (z.1,z.2-t)
    let f := fun z => ζ z*PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e (wh z)
    let g := fun z => ζ z • (if |wh z| < e then Gh z else 0)+PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e (wh z) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (interior C) f g ∧ MemLp f p.q volume ∧ MemLp f 2 volume ∧ MemLp g p.q volume ∧
    (Function.support f ⊆ tsupport (ζ : PParabolic.Space n × ℝ → ℝ)) ∧
    (Function.support g ⊆ tsupport (ζ : PParabolic.Space n × ℝ → ℝ)) ∧ (∀ z, |f z| ≤ e*‖ζ‖) := by
  dsimp only
  let wh := fun z : PParabolic.Space n × ℝ => ∫ t : ℝ, (h⁻¹*κ (t/h))*(U.indicator (fun z => u z-v z)) (z.1,z.2-t)
  let Gh := fun z : PParabolic.Space n × ℝ => ∫ t : ℝ, (h⁻¹*κ (t/h)) • (U.indicator (G-H)) (z.1,z.2-t)
  let f := fun z => ζ z*PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e (wh z)
  let g := fun z => ζ z • (if |wh z| < e then Gh z else 0)+PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e (wh z) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z
  have ht := hu.signed_convolution_test_energy hU hv hC hC' hCC' hC'U hh0 hbuffer hc hs hks hn hi
    ζ hζ hcζ hh he
  have hfs : Function.support f ⊆ tsupport (ζ : PParabolic.Space n × ℝ → ℝ) := by
    intro z hz
    exact subset_tsupport _ (left_ne_zero_of_mul hz)
  have hgs : Function.support g ⊆ tsupport (ζ : PParabolic.Space n × ℝ → ℝ) := by
    intro z hz
    by_contra hnζ
    have hzζ := image_eq_zero_of_notMem_tsupport hnζ
    have hd : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z = 0 := by
      apply PiLp.ext
      intro i
      change fderiv ℝ (ζ : PParabolic.Space n × ℝ → ℝ) z (PParabolic.FunctionSpaces.Internal.basisVec i,0) = 0
      rw [fderiv_of_notMem_tsupport ℝ hnζ,zero_apply]
    exact hz (by simp only [g,hzζ,zero_smul,hd,smul_zero,add_zero])
  have hfb (z : PParabolic.Space n × ℝ) : |f z| ≤ e*‖ζ‖ := by
    have hT : |PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e (wh z)| ≤ e := by
      rw [abs_le]
      exact ⟨le_max_left _ _,max_le (by linarith only [he]) (min_le_right _ _)⟩
    calc
      |f z| = |ζ z| * |PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e (wh z)| := abs_mul _ _
      _ ≤ ‖ζ‖*e := mul_le_mul (by simpa only [Real.norm_eq_abs] using ζ.norm_coe_le_norm z) hT
        (abs_nonneg _) (norm_nonneg _)
      _ = e*‖ζ‖ := mul_comm _ _
  have hp := ht.memLp_compact isOpen_interior hcζ hsζ
  have hfp : MemLp f p.q volume := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.memLp_global_of_support hcζ.measurableSet hp.1 hfs
  have hgp : MemLp g p.q volume := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.memLp_global_of_support hcζ.measurableSet hp.2 hgs
  let : IsFiniteMeasure (volume.restrict (tsupport (ζ : PParabolic.Space n × ℝ → ℝ))) :=
    isFiniteMeasure_restrict.mpr hcζ.measure_lt_top.ne
  have hf2 : MemLp f 2 (volume.restrict (tsupport (ζ : PParabolic.Space n × ℝ → ℝ))) :=
    MemLp.of_bound hp.1.aestronglyMeasurable (e*‖ζ‖) (Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hfb z)
  exact ⟨ht,hfp,PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.memLp_global_of_support hcζ.measurableSet hf2 hfs,hgp,hfs,hgs,hfb⟩

end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
open Filter
open scoped ENNReal ContDiff BoundedContinuousFunction

/-- Joint spatial testing on one source cylinder follows from its actual
almost-everywhere spatial sections and genuine Bochner integrability. -/
theorem _root_.PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.integral_spatial_test_global {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {a b : ℝ} {f : PParabolic.Space n × ℝ → ℝ}
    {g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n} (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b f g)
    (hf : MemLp f 2 volume) (hg : MemLp g p.q volume)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hcψ : HasCompactSupport ψ) (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder D a b) (i : Fin n) :
    (∫ z, f z*fderiv ℝ ψ z (PParabolic.FunctionSpaces.Internal.basisVec i,0)) = -(∫ z, g z i*ψ z) := by
  have hd : Continuous (fun z => fderiv ℝ ψ z (PParabolic.FunctionSpaces.Internal.basisVec i,0)) :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdc : HasCompactSupport (fun z => fderiv ℝ ψ z (PParabolic.FunctionSpaces.Internal.basisVec i,0)) :=
    hcψ.fderiv_apply ℝ (PParabolic.FunctionSpaces.Internal.basisVec i,0)
  have hl : Integrable (fun z => f z*fderiv ℝ ψ z (PParabolic.FunctionSpaces.Internal.basisVec i,0)) volume :=
    hf.integrable_mul (hd.memLp_of_hasCompactSupport hdc : MemLp _ 2 volume)
  let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  have hr : Integrable (fun z => g z i*ψ z) volume :=
    (hg.eval_piLp i).integrable_mul (hψ.continuous.memLp_of_hasCompactSupport hcψ : MemLp _ p.dual.q volume)
  have hL : (∫ z in PParabolic.spaceTimeCylinder D a b, f z*fderiv ℝ ψ z (PParabolic.FunctionSpaces.Internal.basisVec i,0)) =
      ∫ z, f z*fderiv ℝ ψ z (PParabolic.FunctionSpaces.Internal.basisVec i,0) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    rw [fderiv_of_notMem_tsupport ℝ (fun h => hz (hsψ h)),zero_apply,mul_zero]
  have hR : (∫ z in PParabolic.spaceTimeCylinder D a b, g z i*ψ z) = ∫ z, g z i*ψ z := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    rw [image_eq_zero_of_notMem_tsupport (fun h => hz (hsψ h)),mul_zero]
  rw [← hL,← hR]
  rw [show (volume : Measure (PParabolic.Space n × ℝ)).restrict (PParabolic.spaceTimeCylinder D a b) = PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b from
    (Measure.prod_restrict D (Ioo a b)).symm]
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b ≤ (volume : Measure (PParabolic.Space n × ℝ)) :=
    Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
  have hl' := hl.mono_measure hμ
  have hr' := hr.mono_measure hμ
  simp only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure] at hl' hr' ⊢
  rw [integral_prod_symm _ hl',integral_prod_symm _ hr',← integral_neg]
  apply integral_congr_ae
  filter_upwards [hE.weakGradient] with t ht
  have hsect : ContDiff ℝ (⊤ : ℕ∞) (fun x => ψ (x,t)) :=
    hψ.comp (contDiff_id.prodMk contDiff_const)
  have hsecS : tsupport (fun x => ψ (x,t)) ⊆ D := by
    intro x hx
    exact (hsψ (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tsupport_spatial_section_subset ψ t hx)).1
  have he := ht i (fun x => ψ (x,t)) hsect
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.hasCompactSupport_spatial_section hcψ t) hsecS
  simpa only [PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.fderiv_spatial_section (hψ.differentiable (by simp))] using he

/-- Assuming `hE` gives raw local energy on `U`, and `f` and `g` satisfy the
stated support and Lᵖ conditions, their spatial distribution identity holds
globally. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen.compact_spatialDistribution {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    {f : PParabolic.Space n × ℝ → ℝ} {g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hE : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U f g)
    {K : Set (PParabolic.Space n × ℝ)} (hK : IsCompact K) (hKU : K ⊆ U)
    (hfS : Function.support f ⊆ K) (hgS : Function.support g ⊆ K)
    (hf : MemLp f 2 volume) (hg : MemLp g p.q volume) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Density.HasSpatialDistributionGradient f g := by
  classical
  obtain ⟨q,hq,hcq,hsq,hq01,hqK⟩ := PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hK hU hKU
  choose D a b hD hc hab hQ hy using PParabolic.Equation.Internal.LocalEnergy.Weak.exists_point_interior_cylinder hU
  let V : U → Set (PParabolic.Space n × ℝ) := fun y => PParabolic.spaceTimeCylinder (D y) (a y) (b y)
  have ho (y : U) : IsOpen (V y) := (hD y).prod isOpen_Ioo
  have hb (y : U) : Bornology.IsBounded (V y) := by
    apply ((hc y).prod isCompact_Icc).isBounded.subset
    intro z hz
    exact ⟨subset_closure hz.1,hz.2.1.le,hz.2.2.le⟩
  have hcover : tsupport q ⊆ ⋃ y : U, V y := by
    intro z hz
    exact mem_iUnion.mpr ⟨⟨z,hsq hz⟩,hy ⟨z,hsq hz⟩⟩
  obtain ⟨s,hs⟩ := hcq.elim_finite_subcover V ho hcover
  let I := {y : U // y ∈ s}
  let : Fintype I := inferInstanceAs (Fintype {y // y ∈ s})
  have hcoverI : tsupport q ⊆ ⋃ i : I, V i.val := by
    intro z hz
    obtain ⟨y,hy,hzy⟩ := mem_iUnion₂.mp (hs hz)
    exact mem_iUnion.mpr ⟨⟨y,hy⟩,hzy⟩
  obtain ⟨χ,hχ,hcχ,hsχ,_,hχ1⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.exists_joint_finite_smooth_partition hcq
    (fun i : I => V i.val) (fun i => ho i.val) (fun i => hb i.val) hcoverI
  intro j φ hφ hcφ
  let ψ : I → PParabolic.Space n × ℝ → ℝ := fun i z => χ i z*q z*φ z
  have hψ (i : I) : ContDiff ℝ (⊤ : ℕ∞) (ψ i) := ((hχ i).mul hq).mul hφ
  have hcψ (i : I) : HasCompactSupport (ψ i) := ((hcχ i).mul_right).mul_right
  have hsψ (i : I) : tsupport (ψ i) ⊆ V i.val :=
    tsupport_mul_subset_left.trans (tsupport_mul_subset_left.trans (hsχ i))
  have hsum : (∑ i, ψ i) = fun z => q z*φ z := by
    funext z
    simp only [Finset.sum_apply,ψ]
    rw [← Finset.sum_mul,← Finset.sum_mul]
    by_cases hz : z ∈ tsupport q
    · rw [hχ1 z hz,one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hz,mul_zero,zero_mul]
  have hdsum (z : PParabolic.Space n × ℝ) :
      ∑ i, fderiv ℝ (ψ i) z (PParabolic.FunctionSpaces.Internal.basisVec j,0) = fderiv ℝ (fun y => q y*φ y) z (PParabolic.FunctionSpaces.Internal.basisVec j,0) := by
    have hd := congrArg (fun r => fderiv ℝ r z) hsum
    rw [fderiv_sum (fun i _ => (hψ i).differentiable (by simp) z)] at hd
    simpa only [sum_apply] using congrArg (fun L => L (PParabolic.FunctionSpaces.Internal.basisVec j,0)) hd
  have hL (i : I) : Integrable (fun z => f z*fderiv ℝ (ψ i) z (PParabolic.FunctionSpaces.Internal.basisVec j,0)) volume :=
    hf.integrable_mul (((hψ i).continuous_fderiv (by simp)).clm_apply continuous_const |>.memLp_of_hasCompactSupport
      ((hcψ i).fderiv_apply ℝ (PParabolic.FunctionSpaces.Internal.basisVec j,0)) : MemLp _ 2 volume)
  let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  have hR (i : I) : Integrable (fun z => g z j*ψ i z) volume :=
    (hg.eval_piLp j).integrable_mul ((hψ i).continuous.memLp_of_hasCompactSupport (hcψ i) : MemLp _ p.dual.q volume)
  have hloc (i : I) := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.integral_spatial_test_global (hE := (hE.2.2 (D i.val) (hD i.val) (hc i.val) (a i.val) (b i.val) (hab i.val) (hQ i.val)))
    hf hg (ψ i) (hψ i) (hcψ i) (hsψ i) j)
  have hpair : (∫ z, f z*fderiv ℝ (fun y => q y*φ y) z (PParabolic.FunctionSpaces.Internal.basisVec j,0)) =
      -(∫ z, g z j*(q z*φ z)) := by
    simp_rw [← hdsum,Finset.mul_sum]
    have hval (z : PParabolic.Space n × ℝ) : q z*φ z = ∑ i, ψ i z := by
      simpa only [Finset.sum_apply] using (congrFun hsum z).symm
    simp_rw [hval,Finset.mul_sum]
    rw [integral_finsetSum Finset.univ (fun i _ => hL i),
      integral_finsetSum Finset.univ (fun i _ => hR i),← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun i _ => hloc i)
  have hleft : (fun z => f z*fderiv ℝ φ z (PParabolic.FunctionSpaces.Internal.basisVec j,0)) =
      (fun z => f z*fderiv ℝ (fun y => q y*φ y) z (PParabolic.FunctionSpaces.Internal.basisVec j,0)) := by
    funext z
    by_cases hz : z ∈ K
    · have heq : (fun y => q y*φ y) =ᶠ[𝓝 z] φ := by
        filter_upwards [hqK.filter_mono (nhds_le_nhdsSet hz)] with y hy
        rw [hy,one_mul]
      rw [heq.fderiv_eq]
    · rw [Function.notMem_support.mp (fun h => hz (hfS h)),zero_mul,zero_mul]
  have hright : (fun z => g z j*φ z) = (fun z => g z j*(q z*φ z)) := by
    funext z
    by_cases hz : z ∈ K
    · rw [hqK.self_of_nhdsSet z hz,one_mul]
    · have hg0 := Function.notMem_support.mp (fun h => hz (hgS h))
      rw [hg0]
      simp only [PiLp.zero_apply,zero_mul]
  rw [hleft,hright]
  exact hpair

end Wiener.LocalEnergy.Weak

open Set MeasureTheory Filter ContinuousLinearMap
open scoped Convolution Pointwise
local notation "tendsto_eLpNorm_convolution_sub" => (PParabolic.Analysis.Internal.SpatialLpMollification.tendsto_eLpNorm_convolution_sub)
open scoped Lean.Elab.Command in
@[local app_unexpander PParabolic.Analysis.Internal.SpatialLpMollification.tendsto_eLpNorm_convolution_sub]
private aux_def unexpand Wiener.SpatialLpMollification.tendsto_eLpNorm_convolution_sub : Lean.PrettyPrinter.Unexpander := fun
  | `($f:ident) => Lean.withRef f `(tendsto_eLpNorm_convolution_sub)
  | _ => throw ()
namespace Wiener.LocalEnergy.Weak

/-- Spatial mollification by the nonnegative unit-mass kernel preserves
any pointwise absolute bound on an actual Lp representative. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.spatial_smooth_abs_le_of_bound {d : ℕ} (p : PParabolic.Exponent)
    {f : PParabolic.Space d → ℝ} (hf : MemLp f p.q volume) {B : ℝ}
    (hfb : ∀ y, |f y| ≤ B)
    (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) (x : PParabolic.Space d) :
    |PParabolic.Analysis.Internal.SpatialLpMollification.smooth r f x| ≤ B := by
  let κ := PParabolic.Analysis.Internal.SpatialLpMollification.kernel d r
  have hκcont : Continuous κ := PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_kernel d r |>.continuous
  have hκc : HasCompactSupport κ := PParabolic.Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel d r
  have hκ0 : ∀ y, 0 ≤ κ y := PParabolic.Analysis.Internal.SpatialLpMollification.kernel_nonneg d r
  have hκi : (∫ y : PParabolic.Space d, κ y) = 1 := PParabolic.Analysis.Internal.SpatialLpMollification.integral_kernel d r
  have hκint : Integrable κ volume := hκcont.integrable_of_hasCompactSupport hκc
  have hconv : MeasureTheory.ConvolutionExists κ f
      (ContinuousLinearMap.lsmul ℝ ℝ) volume := by
    exact PParabolic.Analysis.Internal.SpatialLpMollification.convolutionExists_of_memLp p hf hκcont hκc
  have hI : Integrable (fun y : PParabolic.Space d => κ y * f (x-y)) volume := by
    simpa only [ConvolutionExistsAt, ContinuousLinearMap.lsmul_apply, smul_eq_mul] using hconv x
  have hpoint : ∀ y : PParabolic.Space d, |κ y * f (x-y)| ≤ κ y * B := by
    intro y
    rw [abs_mul, abs_of_nonneg (hκ0 y)]
    exact mul_le_mul_of_nonneg_left (hfb (x-y)) (hκ0 y)
  calc
    |PParabolic.Analysis.Internal.SpatialLpMollification.smooth r f x| =
        |∫ y : PParabolic.Space d, κ y * f (x-y)| := rfl
    _ ≤ ∫ y : PParabolic.Space d, |κ y * f (x-y)| := abs_integral_le_integral_abs
    _ ≤ ∫ y : PParabolic.Space d, κ y * B :=
      integral_mono hI.norm (hκint.mul_const B) hpoint
    _ = B := by rw [integral_mul_const, hκi, one_mul]

/-- Joint spacetime mollification preserves the same bound by transport through
the volume-preserving spacetime coordinate equivalence. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.jointSmooth_abs_le_of_bound {n : ℕ} (p : PParabolic.Exponent)
    {f : PParabolic.Space n × ℝ → ℝ} (hf : MemLp f p.q volume) {B : ℝ}
    (hfb : ∀ z, |f z| ≤ B) (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius)
    (z : PParabolic.Space n × ℝ) :
    |PParabolic.Equation.Internal.LocalEnergy.Weak.Density.jointSmooth r f z| ≤ B := by
  let e := PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate (n := n)
  change |PParabolic.Analysis.Internal.SpatialLpMollification.smooth r
      (fun y => f (e.symm y)) (e z)| ≤ B
  exact PParabolic.Regularity.Internal.LocalEnergy.Weak.spatial_smooth_abs_le_of_bound p
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_symmPullback_memLp hf)
    (fun y => hfb (e.symm y)) r (e z)

namespace Density
open SpatialLpMollification

private theorem tsupport_kernel_subset_closedBall {d : ℕ} (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) :
    tsupport (PParabolic.Analysis.Internal.SpatialLpMollification.kernel d r) ⊆ Metric.closedBall (0 : PParabolic.Space d) r.val := by
  apply closure_minimal
  · intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    exact PParabolic.Analysis.Internal.SpatialLpMollification.norm_le_radius_of_kernel_ne_zero r hx
  · exact Metric.isClosed_closedBall

private theorem closedBall_add_subset_cthickening {d : ℕ} {K : Set (PParabolic.Space d)}
    {a δ : ℝ} (had : a ≤ δ) :
    Metric.closedBall (0 : PParabolic.Space d) a + K ⊆ Metric.cthickening δ K := by
  rintro x ⟨y, hy, z, hz, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hy
  rw [Metric.mem_cthickening_iff]
  calc
    Metric.infEDist (y + z) K ≤ edist (y + z) z :=
      Metric.infEDist_le_edist_of_mem hz
    _ = ENNReal.ofReal ‖y‖ := by simp [edist_dist, dist_eq_norm]
    _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal (hy.trans had)

private theorem support_smooth_subset {d : ℕ} {f : PParabolic.Space d → ℝ} {K : Set (PParabolic.Space d)}
    (hf : Function.support f ⊆ K) (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) :
    Function.support (PParabolic.Analysis.Internal.SpatialLpMollification.smooth r f) ⊆ Metric.closedBall (0 : PParabolic.Space d) r.val + K :=
  (support_convolution_subset (L := lsmul ℝ ℝ)).trans
    (add_subset_add ((subset_tsupport _).trans (tsupport_kernel_subset_closedBall r)) hf)

/-- A radius sequence tending to zero that always stays inside a fixed compact buffer. -/
@[expose] def _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedBufferRadius (δ : ℝ) (hδ : 0 < δ) (k : ℕ) : PParabolic.Analysis.Internal.SpatialLpMollification.Radius :=
  ⟨min (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k).val (δ / 2), lt_min (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k).property (half_pos hδ)⟩

/-- The literal jointly smoothed sequence for signed-test density. -/
@[expose] def _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedJointSmoothSequence {n : ℕ} (f : PParabolic.Space n × ℝ → ℝ)
    (δ : ℝ) (hδ : 0 < δ) : ℕ → PParabolic.Space n × ℝ → ℝ :=
  fun k => PParabolic.Equation.Internal.LocalEnergy.Weak.Density.jointSmooth (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedBufferRadius δ hδ k) f

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedBufferRadius_tendsto (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun k => (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedBufferRadius δ hδ k).val) atTop (𝓝 0) := by
  have hm := PParabolic.Analysis.Internal.SpatialLpMollification.tendsto_sequenceRadius.min
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => δ / 2) atTop (𝓝 (δ / 2)))
  simpa [PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedBufferRadius, min_eq_left (le_of_lt (half_pos hδ))] using hm

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedJointSmoothSequence_contDiff_compact {n : ℕ} (p : PParabolic.Exponent)
    (K : Set (PParabolic.Space n × ℝ)) (f : PParabolic.Space n × ℝ → ℝ)
    (hK : IsCompact K) (hsupport : Function.support f ⊆ K)
    (hf : MemLp f p.q volume) (δ : ℝ) (hδ : 0 < δ) (k : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedJointSmoothSequence f δ hδ k) ∧
      HasCompactSupport (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedJointSmoothSequence f δ hδ k) := by
  let e := PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate (n := n)
  let fc : PParabolic.Space (n + 1) → ℝ := fun y => f (e.symm y)
  let Kc : Set (PParabolic.Space (n + 1)) := e '' K
  have hfc : MemLp fc p.q volume := PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_symmPullback_memLp hf
  have hKc : IsCompact Kc := hK.image e.continuous
  have hfcSupport : Function.support fc ⊆ Kc := by
    intro y hy
    exact ⟨e.symm y, hsupport hy, e.apply_symm_apply y⟩
  let r := PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedBufferRadius δ hδ k
  let ψc := PParabolic.Analysis.Internal.SpatialLpMollification.smooth r fc
  have hregularC : ContDiff ℝ (⊤ : ℕ∞) ψc := PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_smooth p hfc r
  have hcompactC : HasCompactSupport ψc :=
    (PParabolic.Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel (n + 1) r).convolution (L := lsmul ℝ ℝ)
      (HasCompactSupport.of_support_subset_isCompact hKc hfcSupport)
  have hregular : ContDiff ℝ (⊤ : ℕ∞) (fun z => ψc (e z)) := hregularC.comp e.contDiff
  have hcompact : HasCompactSupport (fun z => ψc (e z)) :=
    hcompactC.comp_homeomorph e.toHomeomorph
  constructor
  · exact hregular
  · exact hcompact

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedJointSmoothSequence_support {n : ℕ}
    (Ω K : Set (PParabolic.Space n × ℝ)) (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (f : PParabolic.Space n × ℝ → ℝ) (hsupport : Function.support f ⊆ K)
    (δ : ℝ) (hδ : 0 < δ) (hδΩ : Metric.cthickening δ (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate '' K) ⊆
      (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate '' Ω)) (k : ℕ) :
    tsupport (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedJointSmoothSequence f δ hδ k) ⊆ Ω := by
  let e := PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate (n := n)
  let fc : PParabolic.Space (n + 1) → ℝ := fun y => f (e.symm y)
  let Kc : Set (PParabolic.Space (n + 1)) := e '' K
  let Ωc : Set (PParabolic.Space (n + 1)) := e '' Ω
  have hKc : IsCompact Kc := hK.image e.continuous
  have hΩc : IsOpen Ωc := e.toHomeomorph.isOpenMap Ω hΩ
  have hKcΩ : Kc ⊆ Ωc := Set.image_mono hKΩ
  have hfcSupport : Function.support fc ⊆ Kc := by
    intro y hy
    exact ⟨e.symm y, hsupport hy, e.apply_symm_apply y⟩
  let r := PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedBufferRadius δ hδ k
  let ψc := PParabolic.Analysis.Internal.SpatialLpMollification.smooth r fc
  have hvalueSupport : Function.support ψc ⊆ Metric.closedBall (0 : PParabolic.Space (n+1)) r.val + Kc :=
    Wiener.LocalEnergy.Weak.Density.support_smooth_subset hfcSupport r
  have hrδ : r.val ≤ δ := (min_le_right _ _).trans (half_le_self hδ.le)
  have hsup : Function.support ψc ⊆ Metric.cthickening δ Kc :=
    hvalueSupport.trans (Wiener.LocalEnergy.Weak.Density.closedBall_add_subset_cthickening hrδ)
  have hinsideC : tsupport ψc ⊆ Ωc :=
    (closure_minimal hsup Metric.isClosed_cthickening).trans hδΩ
  intro z hz
  change z ∈ tsupport (ψc ∘ e.toHomeomorph) at hz
  rw [tsupport_comp_eq_preimage ψc e.toHomeomorph] at hz
  obtain ⟨z', hzΩ, hzEq⟩ := hinsideC hz
  exact (e.injective hzEq) ▸ hzΩ

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedJointSmoothSequence_abs_le {n : ℕ} (p : PParabolic.Exponent)
    {f : PParabolic.Space n × ℝ → ℝ} (hf : MemLp f p.q volume) {B : ℝ}
    (hfb : ∀ z, |f z| ≤ B) (δ : ℝ) (hδ : 0 < δ) (k : ℕ)
    (z : PParabolic.Space n × ℝ) :
    |PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedJointSmoothSequence f δ hδ k z| ≤ B := by
  exact PParabolic.Regularity.Internal.LocalEnergy.Weak.jointSmooth_abs_le_of_bound p hf hfb (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedBufferRadius δ hδ k) z

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedJointSmoothSequence_tendsto_value {n : ℕ} (p : PParabolic.Exponent)
    {f : PParabolic.Space n × ℝ → ℝ} (hf : MemLp f p.q volume)
    (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun k => eLpNorm
      (fun z => PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedJointSmoothSequence f δ hδ k z - f z) p.q volume)
      atTop (𝓝 0) := by
  let e := PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate (n := n)
  let fc : PParabolic.Space (n + 1) → ℝ := fun y => f (e.symm y)
  have hfc : MemLp fc p.q volume := PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_symmPullback_memLp hf
  have hvalueC : Tendsto (fun k => eLpNorm
      (fun y => PParabolic.Analysis.Internal.SpatialLpMollification.smooth (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedBufferRadius δ hδ k) fc y - fc y) p.q volume)
      atTop (𝓝 0) := by
    apply tendsto_eLpNorm_convolution_sub p hfc
      (fun k => PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_kernel (n+1) (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedBufferRadius δ hδ k) |>.continuous)
      (fun k => PParabolic.Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel (n+1) (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedBufferRadius δ hδ k))
      (fun k => PParabolic.Analysis.Internal.SpatialLpMollification.kernel_nonneg (n+1) (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedBufferRadius δ hδ k))
      (fun k => PParabolic.Analysis.Internal.SpatialLpMollification.integral_kernel (n+1) (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedBufferRadius δ hδ k))
      (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedBufferRadius_tendsto δ hδ)
    intro k y hy
    exact PParabolic.Analysis.Internal.SpatialLpMollification.norm_le_radius_of_kernel_ne_zero (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedBufferRadius δ hδ k) hy
  have heq (k : ℕ) : eLpNorm
      (fun z => PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedJointSmoothSequence f δ hδ k z - f z) p.q volume =
      eLpNorm (fun y => PParabolic.Analysis.Internal.SpatialLpMollification.smooth (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedBufferRadius δ hδ k) fc y - fc y) p.q volume := by
    have h := PParabolic.Equation.Internal.LocalEnergy.Weak.Density.eLpNorm_comp_spaceTimeCoordinate (q := p.q)
      (f := fun y => PParabolic.Analysis.Internal.SpatialLpMollification.smooth (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedBufferRadius δ hδ k) fc y - fc y)
      ((PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_smooth p hfc (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedBufferRadius δ hδ k)).continuous.aestronglyMeasurable.sub
        hfc.aestronglyMeasurable)
    simpa only [PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedJointSmoothSequence, PParabolic.Equation.Internal.LocalEnergy.Weak.Density.jointSmooth, fc, e,
      PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm_apply_apply] using h
  exact hvalueC.congr (fun k => (heq k).symm)

private theorem boundedJointSmoothSequence_tendsto_gradient {n : ℕ} (p : PParabolic.Exponent)
    {f : PParabolic.Space n × ℝ → ℝ} {g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hf : MemLp f 2 volume) (hg : MemLp g p.q volume)
    (hweak : PParabolic.Equation.Internal.LocalEnergy.Weak.Density.HasSpatialDistributionGradient f g)
    (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun k => eLpNorm
      (fun z => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedJointSmoothSequence f δ hδ k) z - g z)
      p.q volume) atTop (𝓝 0) := by
  let e := PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate (n := n)
  let fc : PParabolic.Space (n + 1) → ℝ := fun y => f (e.symm y)
  let gc : PParabolic.Space (n + 1) → PParabolic.HilbertVec n := fun y => g (e.symm y)
  have hfc : MemLp fc 2 volume := PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_symmPullback_memLp hf
  have hgc : MemLp gc p.q volume := PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_symmPullback_memLp hg
  have hgradC : Tendsto (fun k => eLpNorm
      (fun y => PParabolic.Analysis.Internal.SpatialLpMollification.smooth (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedBufferRadius δ hδ k) gc y - gc y) p.q volume)
      atTop (𝓝 0) := by
    apply tendsto_eLpNorm_convolution_sub p hgc
      (fun k => PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_kernel (n+1) (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedBufferRadius δ hδ k) |>.continuous)
      (fun k => PParabolic.Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel (n+1) (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedBufferRadius δ hδ k))
      (fun k => PParabolic.Analysis.Internal.SpatialLpMollification.kernel_nonneg (n+1) (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedBufferRadius δ hδ k))
      (fun k => PParabolic.Analysis.Internal.SpatialLpMollification.integral_kernel (n+1) (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedBufferRadius δ hδ k))
      (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedBufferRadius_tendsto δ hδ)
    intro k y hy
    exact PParabolic.Analysis.Internal.SpatialLpMollification.norm_le_radius_of_kernel_ne_zero (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedBufferRadius δ hδ k) hy
  have heq (k : ℕ) : eLpNorm
      (fun z => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedJointSmoothSequence f δ hδ k) z - g z)
      p.q volume = eLpNorm
      (fun y => PParabolic.Analysis.Internal.SpatialLpMollification.smooth (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedBufferRadius δ hδ k) gc y - gc y) p.q volume := by
    have h := PParabolic.Equation.Internal.LocalEnergy.Weak.Density.eLpNorm_comp_spaceTimeCoordinate (q := p.q)
      (f := fun y => PParabolic.Analysis.Internal.SpatialLpMollification.smooth (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedBufferRadius δ hδ k) gc y - gc y)
      ((PParabolic.Analysis.Internal.SpatialLpMollification.memLp_smooth p hgc (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedBufferRadius δ hδ k)).aestronglyMeasurable.sub
        hgc.aestronglyMeasurable)
    have hformula (z : PParabolic.Space n × ℝ) :
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedJointSmoothSequence f δ hδ k) z =
          PParabolic.Analysis.Internal.SpatialLpMollification.smooth (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedBufferRadius δ hδ k) gc (e z) :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.Density.testSpatialGradient_smooth_pullback p hf hg hweak (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedBufferRadius δ hδ k) z
    change eLpNorm (fun z => PParabolic.Analysis.Internal.SpatialLpMollification.smooth (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedBufferRadius δ hδ k) gc (e z) - gc (e z))
      p.q volume = _ at h
    simp_rw [← hformula] at h
    simpa only [gc, e, PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm_apply_apply] using h
  exact hgradC.congr (fun k => (heq k).symm)

/-- Assemble the signed bounded density statements into one actual sequence of
smooth tests supported in the prescribed open buffer. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.exists_boundedJointSmoothSequence_tests {n : ℕ} (p : PParabolic.Exponent)
    (Ω K : Set (PParabolic.Space n × ℝ)) (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {f : PParabolic.Space n × ℝ → ℝ} {g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hsupport : Function.support f ⊆ K) (hf : MemLp f p.q volume)
    (hf2 : MemLp f 2 volume) (hg : MemLp g p.q volume)
    (hweak : PParabolic.Equation.Internal.LocalEnergy.Weak.Density.HasSpatialDistributionGradient f g) {B : ℝ}
    (hfb : ∀ z, |f z| ≤ B) (δ : ℝ) (hδ : 0 < δ)
    (hδΩ : Metric.cthickening δ (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate '' K) ⊆
      (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate '' Ω)) :
    ∃ φ : ℕ → PParabolic.Analysis.smoothTestSubmodule Ω,
      (∀ j z, |(φ j).val z| ≤ B) ∧
      (∀ j, tsupport (φ j).val ⊆ Ω) ∧
      Tendsto (fun j => eLpNorm (fun z => (φ j).val z - f z) p.q volume)
        atTop (𝓝 0) ∧
      Tendsto (fun j => eLpNorm
        (fun z => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ j) z - g z) p.q volume)
        atTop (𝓝 0) := by
  let ψ : ℕ → PParabolic.Space n × ℝ → ℝ := fun j => PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedJointSmoothSequence f δ hδ j
  let φ : ℕ → PParabolic.Analysis.smoothTestSubmodule Ω := fun j =>
    ⟨ψ j,
      (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedJointSmoothSequence_contDiff_compact p K f hK hsupport hf δ hδ j).1,
      (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedJointSmoothSequence_contDiff_compact p K f hK hsupport hf δ hδ j).2,
      PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedJointSmoothSequence_support Ω K hΩ hK hKΩ f hsupport δ hδ hδΩ j⟩
  refine ⟨φ, ?_, ?_, ?_, ?_⟩
  · intro j z
    exact PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedJointSmoothSequence_abs_le p hf hfb δ hδ j z
  · intro j
    exact (φ j).property.2.2
  · simpa only [φ, ψ] using PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedJointSmoothSequence_tendsto_value p hf δ hδ
  · simpa only [φ, ψ] using
      Wiener.LocalEnergy.Weak.Density.boundedJointSmoothSequence_tendsto_gradient p hf2 hg hweak δ hδ

end Density
end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
open Filter
open scoped ENNReal ContDiff BoundedContinuousFunction

/-- Raw compact signed tests produce a bounded jointly smooth approximation
sequence in the original value and physical gradient exponents. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen.signed_convolution_test_approximation {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    {u v : PParabolic.Space n × ℝ → ℝ} {G H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G) (hv : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U v H)
    {C C' : Set (PParabolic.Space n × ℝ)} (hC : IsCompact C) (hC' : IsCompact C')
    (hCC' : C ⊆ C') (hC'U : C' ⊆ U) {h0 : ℝ} (hh0 : 0 < h0)
    (hbuffer : ∀ z ∈ C, ∀ t : ℝ, |t| ≤ h0 → (z.1,z.2-t) ∈ C')
    {κ : ℝ → ℝ} (hc : Continuous κ) (hs : HasCompactSupport κ)
    (hks : tsupport κ ⊆ Icc (-1) 1) (hn : ∀ t, 0 ≤ κ t) (hi : ∫ t, κ t = 1)
    (ζ : (PParabolic.Space n × ℝ) →ᵇ ℝ) (hζ : ContDiff ℝ (⊤ : ℕ∞) (ζ : PParabolic.Space n × ℝ → ℝ))
    (hcζ : HasCompactSupport (ζ : PParabolic.Space n × ℝ → ℝ)) (hsζ : tsupport (ζ : PParabolic.Space n × ℝ → ℝ) ⊆ interior C)
    {h : ℝ} (hh : h ∈ Ioo 0 h0) {e : ℝ} (he : 0 < e) :
    let w := fun z => u z-v z
    let wh := fun z : PParabolic.Space n × ℝ => ∫ t : ℝ, (h⁻¹*κ (t/h))*(U.indicator w) (z.1,z.2-t)
    let Gh := fun z : PParabolic.Space n × ℝ => ∫ t : ℝ, (h⁻¹*κ (t/h)) • (U.indicator (G-H)) (z.1,z.2-t)
    let f := fun z => ζ z*PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e (wh z)
    let g := fun z => ζ z • (if |wh z| < e then Gh z else 0)+PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e (wh z) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z
    PParabolic.Equation.Internal.LocalEnergy.Weak.Density.HasSpatialDistributionGradient f g ∧
    ∃ φ : ℕ → PParabolic.Analysis.smoothTestSubmodule (interior C),
      (∀ j z, |(φ j).val z| ≤ e*‖ζ‖) ∧ (∀ j, tsupport (φ j).val ⊆ C) ∧
      Tendsto (fun j => eLpNorm (fun z => (φ j).val z-f z) p.q volume) atTop (𝓝 0) ∧
      Tendsto (fun j => eLpNorm (fun z => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ j).val z-g z) p.q volume) atTop (𝓝 0) := by
  obtain ⟨hE,hfp,hf2,hgp,hfs,hgs,hfb⟩ := hu.signed_convolution_test_data hU hv hC hC' hCC' hC'U
    hh0 hbuffer hc hs hks hn hi ζ hζ hcζ hsζ hh he
  have hw := hE.compact_spatialDistribution isOpen_interior hcζ hsζ hfs hgs hf2 hgp
  refine ⟨hw,?_⟩
  let ec := PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate (n := n)
  have hcK := hcζ.image ec.continuous
  have hoΩ : IsOpen (ec '' interior C) := ec.isOpenMap _ isOpen_interior
  have hKΩ : ec '' tsupport (ζ : PParabolic.Space n × ℝ → ℝ) ⊆ ec '' interior C := image_mono hsζ
  obtain ⟨δ,hδ,hδΩ⟩ := hcK.exists_cthickening_subset_open hoΩ hKΩ
  obtain ⟨φ,hφb,hφs,hφv,hφg⟩ := PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.exists_boundedJointSmoothSequence_tests p
    (interior C) (tsupport (ζ : PParabolic.Space n × ℝ → ℝ)) isOpen_interior hcζ hsζ
    hfs hfp hf2 hgp hw hfb δ hδ hδΩ
  exact ⟨φ,hφb,(fun j => (hφs j).trans interior_subset),hφv,hφg⟩

end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
open Filter
open scoped ENNReal ContDiff BoundedContinuousFunction

/-- Local restriction preserves strong Lp convergence of genuine measurable
representatives. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.tendsto_eLpNorm_restrict_of_global {α ι X : Type*} [MeasurableSpace α]
    [NormedAddCommGroup X] {μ : Measure α} {r : ℝ≥0∞} {l : Filter ι}
    {f : ι → α → X} (_hf : ∀ i, AEStronglyMeasurable (f i) μ)
    (ht : Tendsto (fun i => eLpNorm (f i) r μ) l (𝓝 0)) (C : Set α) :
    Tendsto (fun i => eLpNorm (f i) r (μ.restrict C)) l (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => zero_le) (fun i => eLpNorm_mono_measure (f i) Measure.restrict_le_self)

/-- A bounded temporal coefficient takes genuine strong Lp approximation to
strong L1 approximation on the compact testing set. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.tendsto_eLpNorm_bounded_coefficient_mul {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] (p : PParabolic.Exponent) {l : Filter ι}
    {D f : α → ℝ} {fs : ι → α → ℝ} (hD : MemLp D ∞ μ)
    (hf : MemLp f p.q μ) (hfs : ∀ i, MemLp (fs i) p.q μ)
    (ht : Tendsto (fun i => eLpNorm (fun x => fs i x-f x) p.q μ) l (𝓝 0)) :
    Tendsto (fun i => eLpNorm (fun x => D x*(fs i x-f x)) 1 μ) l (𝓝 0) := by
  have hDd : MemLp D p.dual.q μ := hD.mono_exponent le_top
  let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  have hmul := ENNReal.Tendsto.const_mul (a := eLpNorm D p.dual.q μ) ht (Or.inr hDd.eLpNorm_ne_top)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [mul_zero] using hmul) (fun _ => zero_le)
  intro i
  simpa only [Pi.smul_apply,smul_eq_mul] using!
    (eLpNorm_smul_le_mul_eLpNorm (p := p.dual.q) (q := p.q) (r := 1)
      hDd.aestronglyMeasurable ((hfs i).sub hf).aestronglyMeasurable)

/-- Strong value and physical-gradient approximation gives the exact action
limit for the actual bounded temporal and dual-integrable flux coefficients. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.bounded_coefficient_test_action_tendsto {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {n : ℕ} (p : PParabolic.Exponent) {l : Filter ι}
    {D f : α → ℝ} {F g : α → PParabolic.HilbertVec n} {fs : ι → α → ℝ} {gs : ι → α → PParabolic.HilbertVec n}
    (hD : MemLp D ∞ μ) (hF : MemLp F p.dual.q μ)
    (hf : MemLp f p.q μ) (hg : MemLp g p.q μ)
    (hfs : ∀ i, MemLp (fs i) p.q μ) (hgs : ∀ i, MemLp (gs i) p.q μ)
    (htf : Tendsto (fun i => eLpNorm (fun x => fs i x-f x) p.q μ) l (𝓝 0))
    (htg : Tendsto (fun i => eLpNorm (fun x => gs i x-g x) p.q μ) l (𝓝 0)) :
    Integrable (fun x => D x*f x+inner ℝ (F x) (g x)) μ ∧
    (∀ i, Integrable (fun x => D x*fs i x+inner ℝ (F x) (gs i x)) μ) ∧
    Tendsto (fun i => eLpNorm (fun x => D x*(fs i x-f x)) 1 μ) l (𝓝 0) ∧
    Tendsto (fun i => ∫ x, D x*fs i x+inner ℝ (F x) (gs i x) ∂μ) l
      (𝓝 (∫ x, D x*f x+inner ℝ (F x) (g x) ∂μ)) := by
  have hDd : MemLp D p.dual.q μ := hD.mono_exponent le_top
  let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  have hDi : Integrable (fun x => D x*f x) μ := hDd.integrable_mul hf
  have hDsi (i : ι) : Integrable (fun x => D x*fs i x) μ := hDd.integrable_mul (hfs i)
  have hFi : Integrable (fun x => inner ℝ (F x) (g x)) μ := PParabolic.Analysis.Internal.integrable_dual_inner p hF hg
  have hFsi (i : ι) : Integrable (fun x => inner ℝ (F x) (gs i x)) μ := PParabolic.Analysis.Internal.integrable_dual_inner p hF (hgs i)
  have htD := PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.tendsto_integral_mul_fixed_eventually p hDd hf (Eventually.of_forall hfs) htf
  have hz : eLpNorm (fun x : α => F x-F x) p.dual.q μ = 0 := by
    rw [show (fun x : α => F x-F x) = (0 : α → PParabolic.HilbertVec n) from by funext x; exact sub_self _]
    exact eLpNorm_zero
  have hzt : Tendsto (fun _ : ι => eLpNorm (fun x : α => F x-F x) p.dual.q μ) l (𝓝 0) := by
    rw [hz]
    exact tendsto_const_nhds
  have htF := PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.tendsto_integral_dual_inner_of_eLpNorm p (l := l) (μ := μ) (n := n)
    (Fs := fun _ : ι => F) (Vs := gs) hF hg
    (Eventually.of_forall fun i => ⟨hF,hgs i⟩) hzt htg
  refine ⟨hDi.add hFi,(fun i => (hDsi i).add (hFsi i)),
    PParabolic.Regularity.Internal.LocalEnergy.Weak.tendsto_eLpNorm_bounded_coefficient_mul p hD hf hfs htf,?_⟩
  simpa only [integral_add (hDsi _) (hFsi _),integral_add hDi hFi] using htD.add htF

end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
open Filter
open scoped ENNReal ContDiff BoundedContinuousFunction

/-- Bounded smooth approximation of the actual signed convolution test,
including the actual dh-weighted L1 error and its full left-action limit. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen.signed_convolution_action_approximation {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    {u v : PParabolic.Space n × ℝ → ℝ} {G H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G) (hv : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U v H)
    {M : ℝ} (hM : 0 ≤ M)
    (hub : ∀ᵐ z ∂volume.restrict U, 0 ≤ u z ∧ u z ≤ M)
    (hvb : ∀ᵐ z ∂volume.restrict U, 0 ≤ v z ∧ v z ≤ M)
    {C C' : Set (PParabolic.Space n × ℝ)} (hC : IsCompact C) (hC' : IsCompact C')
    (hCC' : C ⊆ C') (hC'U : C' ⊆ U) {h0 : ℝ} (hh0 : 0 < h0)
    (hbuffer : ∀ z ∈ C, ∀ t : ℝ, |t| ≤ h0 → (z.1,z.2-t) ∈ C')
    {κ : ℝ → ℝ} (hc : ContDiff ℝ (⊤ : ℕ∞) κ) (hs : HasCompactSupport κ)
    (hks : tsupport κ ⊆ Icc (-1) 1) (hn : ∀ t, 0 ≤ κ t) (hi : ∫ t, κ t = 1)
    (ζ : (PParabolic.Space n × ℝ) →ᵇ ℝ) (hζ : ContDiff ℝ (⊤ : ℕ∞) (ζ : PParabolic.Space n × ℝ → ℝ))
    (hcζ : HasCompactSupport (ζ : PParabolic.Space n × ℝ → ℝ)) (hsζ : tsupport (ζ : PParabolic.Space n × ℝ → ℝ) ⊆ interior C)
    {h : ℝ} (hh : h ∈ Ioo 0 h0) {e : ℝ} (he : 0 < e) :
    let w := fun z => u z-v z
    let F := fun z => PParabolic.Equation.pFlux p (G z)-PParabolic.Equation.pFlux p (H z)
    let wh := fun z : PParabolic.Space n × ℝ => ∫ t : ℝ, (h⁻¹*κ (t/h))*(U.indicator w) (z.1,z.2-t)
    let Gh := fun z : PParabolic.Space n × ℝ => ∫ t : ℝ, (h⁻¹*κ (t/h)) • (U.indicator (G-H)) (z.1,z.2-t)
    let Fh := fun z : PParabolic.Space n × ℝ => ∫ t : ℝ, (h⁻¹*κ (t/h)) • (U.indicator F) (z.1,z.2-t)
    let dh := fun z : PParabolic.Space n × ℝ => ∫ t : ℝ, (h⁻¹)^2*deriv κ (t/h)*(U.indicator w) (z.1,z.2-t)
    let f := fun z => ζ z*PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e (wh z)
    let g := fun z => ζ z • (if |wh z| < e then Gh z else 0)+PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e (wh z) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z
    Integrable (fun z => dh z*f z+inner ℝ (Fh z) (g z)) (volume.restrict C) ∧
    ∃ φ : ℕ → PParabolic.Analysis.smoothTestSubmodule (interior C),
      (∀ j z, |(φ j).val z| ≤ e*‖ζ‖) ∧ (∀ j, tsupport (φ j).val ⊆ C) ∧
      Tendsto (fun j => eLpNorm (fun z => (φ j).val z-f z) p.q (volume.restrict C)) atTop (𝓝 0) ∧
      Tendsto (fun j => eLpNorm (fun z => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ j).val z-g z) p.q (volume.restrict C)) atTop (𝓝 0) ∧
      Tendsto (fun j => eLpNorm (fun z => dh z*((φ j).val z-f z)) 1 (volume.restrict C)) atTop (𝓝 0) ∧
      (∀ j, Integrable (fun z => dh z*(φ j).val z+inner ℝ (Fh z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ j).val z)) (volume.restrict C)) ∧
      Tendsto (fun j => ∫ z in C, dh z*(φ j).val z+inner ℝ (Fh z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ j).val z)) atTop
        (𝓝 (∫ z in C, dh z*f z+inner ℝ (Fh z) (g z))) := by
  obtain ⟨hE,hfp,hf2,hgp,hfs,hgs,hfb⟩ := hu.signed_convolution_test_data hU hv hC hC' hCC' hC'U
    hh0 hbuffer hc.continuous hs hks hn hi ζ hζ hcζ hsζ hh he
  obtain ⟨_,φ,hφb,hφs,hφv,hφg⟩ := hu.signed_convolution_test_approximation hU hv hC hC' hCC' hC'U
    hh0 hbuffer hc.continuous hs hks hn hi ζ hζ hcζ hsζ hh he
  have hw := hu.sub hv
  have hwn : ∀ᵐ z ∂volume.restrict U, ‖u z-v z‖ ≤ 2*M := by
    filter_upwards [hub,hvb] with z huz hvz
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith only [huz.1,huz.2,hvz.1,hvz.2,hM]
  obtain ⟨_,hDm,_,_⟩ := hw.time_convolution_bounded_derivative hU hC hC' hC'U hbuffer hc hs hks hn hi
    (mul_nonneg (by norm_num) hM) hwn hh
  have hcoeff := (hu.difference_convolution_coefficients hU hv hC hC' hCC' hC'U hh0 hbuffer hc.continuous hs hks hn hi).1 h hh
  have hφm (j : ℕ) : MemLp (φ j).val p.q volume :=
    (φ j).property.1.continuous.memLp_of_hasCompactSupport (φ j).property.2.1
  have hφgm (j : ℕ) : MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ j).val) p.q volume :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient (φ j).property.1 (φ j).property.2.1 _ _
  have hvloc := PParabolic.Regularity.Internal.LocalEnergy.Weak.tendsto_eLpNorm_restrict_of_global (fun j => ((hφm j).sub hfp).aestronglyMeasurable) hφv C
  have hgloc := PParabolic.Regularity.Internal.LocalEnergy.Weak.tendsto_eLpNorm_restrict_of_global (fun j => ((hφgm j).sub hgp).aestronglyMeasurable) hφg C
  let : IsFiniteMeasure (volume.restrict C) := isFiniteMeasure_restrict.mpr hC.measure_lt_top.ne
  obtain ⟨hact,hacts,hDconv,hconv⟩ := PParabolic.Regularity.Internal.LocalEnergy.Weak.bounded_coefficient_test_action_tendsto p hDm hcoeff.2.2
    (hfp.restrict C) (hgp.restrict C) (fun j => (hφm j).restrict C) (fun j => (hφgm j).restrict C)
    hvloc hgloc
  exact ⟨hact,φ,hφb,hφs,hvloc,hgloc,hDconv,hacts,hconv⟩

end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
open Filter
open scoped ENNReal ContDiff BoundedContinuousFunction

/-- Two genuine bounded smooth measure actions are controlled by their
actual compact masses. No nonsmooth representative is integrated. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.bounded_difference_measure_action {n : ℕ} (μ ν : Measure (PParabolic.Space n × ℝ))
    {C : Set (PParabolic.Space n × ℝ)} (hC : MeasurableSet C)
    (hμ : μ C < (∞ : ℝ≥0∞)) (hν : ν C < (∞ : ℝ≥0∞))
    {q : PParabolic.Space n × ℝ → ℝ} (hq : Continuous q) (hsq : Function.support q ⊆ C)
    {A : ℝ} (hbound : ∀ z, |q z| ≤ A) :
    Integrable q μ ∧ Integrable q ν ∧
    |(∫ z, q z ∂μ)-(∫ z, q z ∂ν)| ≤ A*(μ C+ν C).toReal := by
  obtain ⟨hqiμ,hbμ⟩ := PParabolic.Regularity.Internal.LocalEnergy.Weak.bounded_supported_test_integral μ hC hμ hq hsq hbound
  obtain ⟨hqiν,hbν⟩ := PParabolic.Regularity.Internal.LocalEnergy.Weak.bounded_supported_test_integral ν hC hν hq hsq hbound
  refine ⟨hqiμ,hqiν,?_⟩
  calc
    _ ≤ |∫ z, q z ∂μ|+|∫ z, q z ∂ν| := abs_sub _ _
    _ ≤ A*(μ C).toReal+A*(ν C).toReal := add_le_add hbμ hbν
    _ = A*(μ C+ν C).toReal := by rw [ENNReal.toReal_add hμ.ne hν.ne,mul_add]

/-- Original local finiteness and the buffer make each literal
convolved measure finite on C. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.scaled_time_convolved_measure_finite {n : ℕ}
    {U C C' : Set (PParabolic.Space n × ℝ)} (hC : IsCompact C) (hC' : IsCompact C')
    (hC'U : C' ⊆ U) (ρ : Measure U) [IsLocallyFiniteMeasure ρ]
    {h0 : ℝ} (hh0 : 0 < h0)
    (hbuffer : ∀ z ∈ C, ∀ t : ℝ, |t| ≤ h0 → (z.1,z.2-t) ∈ C')
    {κ : ℝ → ℝ} (hc : Continuous κ) (hs : HasCompactSupport κ)
    (hks : tsupport κ ⊆ Icc (-1) 1) (hn : ∀ t, 0 ≤ κ t) (hi : ∫ t, κ t = 1)
    {h : ℝ} (hh : h ∈ Ioo 0 h0) :
    (Measure.map (fun z : U × ℝ => (z.1.val.1,z.1.val.2+z.2))
      (ρ.prod ((volume : Measure ℝ).withDensity (fun t => ENNReal.ofReal (h⁻¹*κ (t/h)))))) C < (∞ : ℝ≥0∞) := by
  have hJ : IsCompact (Subtype.val ⁻¹' C' : Set U) :=
    (Topology.IsEmbedding.subtypeVal).isInducing.isCompact_preimage' hC'
      (by simpa only [Subtype.range_coe_subtype,Set.ofPred_mem_eq] using hC'U)
  exact (PParabolic.Regularity.Internal.LocalEnergy.Weak.scaled_time_convolved_measure_mass_le hC ρ hh0 hbuffer hc hs hks hn hi hh).trans_lt hJ.measure_lt_top

end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
open Filter
open scoped ENNReal ContDiff BoundedContinuousFunction

/-- Bounded smooth tests of the actual difference convolution, their measure
actions and their complete left-action limit. Only smooth representatives
are integrated against the source measures. -/
theorem _root_.PParabolic.IsWeakSupersolutionWith.Internal.difference_signed_test_actions {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    {u v : PParabolic.Space n × ℝ → ℝ} {G H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.IsWeakSupersolutionWith p U u G) (hv : PParabolic.IsWeakSupersolutionWith p U v H)
    {M : ℝ} (hM : 0 ≤ M)
    (hub : ∀ᵐ z ∂volume.restrict U, 0 ≤ u z ∧ u z ≤ M)
    (hvb : ∀ᵐ z ∂volume.restrict U, 0 ≤ v z ∧ v z ≤ M)
    {C C' : Set (PParabolic.Space n × ℝ)} (hC : IsCompact C) (hC' : IsCompact C')
    (hCC' : C ⊆ C') (hC'U : C' ⊆ U) {h0 : ℝ} (hh0 : 0 < h0)
    (hbuffer : ∀ z ∈ C, ∀ t : ℝ, |t| ≤ h0 → (z.1,z.2-t) ∈ C')
    {κ : ℝ → ℝ} (hc : ContDiff ℝ (⊤ : ℕ∞) κ) (hs : HasCompactSupport κ)
    (hks : tsupport κ ⊆ Icc (-1) 1) (hn : ∀ t, 0 ≤ κ t) (hi : ∫ t, κ t = 1)
    (ζ : (PParabolic.Space n × ℝ) →ᵇ ℝ) (hζ : ContDiff ℝ (⊤ : ℕ∞) (ζ : PParabolic.Space n × ℝ → ℝ))
    (hcζ : HasCompactSupport (ζ : PParabolic.Space n × ℝ → ℝ)) (hsζ : tsupport (ζ : PParabolic.Space n × ℝ → ℝ) ⊆ interior C) :
    ∃ μ ν : Measure U,
      IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧ IsLocallyFiniteMeasure ν ∧ Measure.Regular ν ∧
      (∀ ψ : PParabolic.Analysis.smoothTestSubmodule U,
        (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ z) = ∫ z : U, ψ.val z.val ∂μ) ∧
      (∀ ψ : PParabolic.Analysis.smoothTestSubmodule U,
        (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v H ψ z) = ∫ z : U, ψ.val z.val ∂ν) ∧
    let w := fun z => u z-v z
    let F := fun z => PParabolic.Equation.pFlux p (G z)-PParabolic.Equation.pFlux p (H z)
    let kh := fun h t : ℝ => h⁻¹*κ (t/h)
    let wh := fun (h : ℝ) (z : PParabolic.Space n × ℝ) => ∫ t : ℝ, kh h t*(U.indicator w) (z.1,z.2-t)
    let Gh := fun (h : ℝ) (z : PParabolic.Space n × ℝ) => ∫ t : ℝ, kh h t • (U.indicator (G-H)) (z.1,z.2-t)
    let Fh := fun (h : ℝ) (z : PParabolic.Space n × ℝ) => ∫ t : ℝ, kh h t • (U.indicator F) (z.1,z.2-t)
    let dh := fun (h : ℝ) (z : PParabolic.Space n × ℝ) => ∫ t : ℝ, (h⁻¹)^2*deriv κ (t/h)*(U.indicator w) (z.1,z.2-t)
    let mh := fun (ρ : Measure U) (h : ℝ) =>
      Measure.map (fun z : U × ℝ => (z.1.val.1,z.1.val.2+z.2))
        (ρ.prod ((volume : Measure ℝ).withDensity (fun t => ENNReal.ofReal (kh h t))))
    ∀ h ∈ Ioo 0 h0, ∀ e : ℝ, 0 < e →
    let f := fun z => ζ z*PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e (wh h z)
    let g := fun z => ζ z • (if |wh h z| < e then Gh h z else 0)+PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e (wh h z) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z
    Integrable (fun z => dh h z*f z+inner ℝ (Fh h z) (g z)) (volume.restrict C) ∧
    ∃ φ : ℕ → PParabolic.Analysis.smoothTestSubmodule (interior C),
      (∀ j z, |(φ j).val z| ≤ e*‖ζ‖) ∧ (∀ j, tsupport (φ j).val ⊆ C) ∧
      Tendsto (fun j => eLpNorm (fun z => (φ j).val z-f z) p.q (volume.restrict C)) atTop (𝓝 0) ∧
      Tendsto (fun j => eLpNorm (fun z => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ j).val z-g z) p.q (volume.restrict C)) atTop (𝓝 0) ∧
      Tendsto (fun j => eLpNorm (fun z => dh h z*((φ j).val z-f z)) 1 (volume.restrict C)) atTop (𝓝 0) ∧
      (∀ j, Integrable (φ j).val (mh μ h) ∧ Integrable (φ j).val (mh ν h) ∧
        Integrable (fun z => dh h z*(φ j).val z+inner ℝ (Fh h z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ j).val z)) (volume.restrict C) ∧
        (∫ z in C, dh h z*(φ j).val z+inner ℝ (Fh h z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ j).val z)) =
          (∫ z, (φ j).val z ∂mh μ h)-(∫ z, (φ j).val z ∂mh ν h) ∧
        |(∫ z, (φ j).val z ∂mh μ h)-(∫ z, (φ j).val z ∂mh ν h)| ≤ e*‖ζ‖*(mh μ h C+mh ν h C).toReal) ∧
      Tendsto (fun j => ∫ z in C, dh h z*(φ j).val z+inner ℝ (Fh h z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ j).val z)) atTop
        (𝓝 (∫ z in C, dh h z*f z+inner ℝ (Fh h z) (g z))) ∧
      |∫ z in C, dh h z*f z+inner ℝ (Fh h z) (g z)| ≤
        e*‖ζ‖*(mh μ h C+mh ν h C).toReal := by
  obtain ⟨μ,ν,hμl,hμr,hνl,hνr,hμrep,hνrep,htr⟩ := (PParabolic.IsWeakSupersolutionWith.Internal.difference_convolution_transport (hu := hu) hU hv hM hub hvb
    hC hC' hCC' hC'U hh0 hbuffer hc hs hks hn hi)
  let : IsLocallyFiniteMeasure μ := hμl
  let : IsLocallyFiniteMeasure ν := hνl
  refine ⟨μ,ν,hμl,hμr,hνl,hνr,hμrep,hνrep,?_⟩
  dsimp only
  intro h hh e he
  obtain ⟨hact,φ,hφb,hφs,hφv,hφg,hφD,hacts,hconv⟩ := hu.1.signed_convolution_action_approximation hU hv.1
    hM hub hvb hC hC' hCC' hC'U hh0 hbuffer hc hs hks hn hi ζ hζ hcζ hsζ hh he
  obtain ⟨_,_,_,_,_,heq⟩ := htr h hh
  have hmμ := PParabolic.Regularity.Internal.LocalEnergy.Weak.scaled_time_convolved_measure_finite hC hC' hC'U μ hh0 hbuffer hc.continuous hs hks hn hi hh
  have hmν := PParabolic.Regularity.Internal.LocalEnergy.Weak.scaled_time_convolved_measure_finite hC hC' hC'U ν hh0 hbuffer hc.continuous hs hks hn hi hh
  have hmeas (j : ℕ) := PParabolic.Regularity.Internal.LocalEnergy.Weak.bounded_difference_measure_action _ _ hC.measurableSet hmμ hmν
    (φ j).property.1.continuous ((subset_tsupport _).trans (hφs j)) (hφb j)
  refine ⟨hact,φ,hφb,hφs,hφv,hφg,hφD,?_,hconv,?_⟩
  · intro j
    exact ⟨(hmeas j).1,(hmeas j).2.1,hacts j,(heq (φ j)).2.2.2,(hmeas j).2.2⟩
  · apply le_of_tendsto ((continuous_abs.tendsto _).comp hconv)
    exact Eventually.of_forall fun j => by
      dsimp only [Function.comp_apply]
      rw [(heq (φ j)).2.2.2]
      exact (hmeas j).2.2

end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
open Filter
open scoped ENNReal ContDiff BoundedContinuousFunction

/-- Joint signed primitive testing for genuine bounded compact-kernel
convolutions. Fubini and all primitive/temporal integrability are conclusions. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.integral_global_signed_convolution_primitive {n : ℕ} (p : PParabolic.Exponent)
    {v : PParabolic.Space n × ℝ → ℝ} (hv : MemLp v p.q volume)
    {A : ℝ} (hbound : ∀ᵐ z ∂volume, ‖v z‖ ≤ A)
    {κ : ℝ → ℝ} (hc : ContDiff ℝ (⊤ : ℕ∞) κ) (hs : HasCompactSupport κ)
    (hn : ∀ t, 0 ≤ κ t) (hi : ∫ t, κ t = 1)
    {h e : ℝ} (hh : 0 < h) (he : 0 < e)
    (ζ : PParabolic.Space n × ℝ → ℝ) (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hcζ : HasCompactSupport ζ) :
    let V := fun z : PParabolic.Space n × ℝ => PParabolic.Regularity.Internal.LocalEnergy.Weak.scaledTimeConvolution κ (fun t => v (z.1,t)) h z.2
    let D := fun z : PParabolic.Space n × ℝ => PParabolic.Regularity.Internal.LocalEnergy.Weak.scaledTimeConvolutionDerivative κ (fun t => v (z.1,t)) h z.2
    Integrable (fun z => D z*ζ z*PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e (V z)) volume ∧
    Integrable (fun z => PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive e (V z)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z) volume ∧
    (∫ z, D z*ζ z*PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e (V z)) =
      -∫ z, PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive e (V z)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z ∧
    |∫ z, D z*ζ z*PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e (V z)| ≤ A*e*(∫ z, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z|) := by
  dsimp only
  let V := fun z : PParabolic.Space n × ℝ => PParabolic.Regularity.Internal.LocalEnergy.Weak.scaledTimeConvolution κ (fun t => v (z.1,t)) h z.2
  let D := fun z : PParabolic.Space n × ℝ => PParabolic.Regularity.Internal.LocalEnergy.Weak.scaledTimeConvolutionDerivative κ (fun t => v (z.1,t)) h z.2
  have hp := PParabolic.Regularity.Internal.LocalEnergy.Weak.scaledCompactKernel_probability_data hc.continuous hs hn hi hh
  have hvp := hv
  have hbp := hbound
  rw [Measure.volume_eq_prod] at hvp hbp
  obtain ⟨hVm,hVb,hVtop⟩ := PParabolic.Regularity.Internal.LocalEnergy.Weak.joint_time_convolution_bound (volume : Measure (PParabolic.Space n)) hvp.aestronglyMeasurable hbp hp.1 hp.2.1
  have hknorm : (∫ t : ℝ, ‖h⁻¹*κ (t/h)‖) = 1 := by
    simp_rw [Real.norm_eq_abs,abs_of_nonneg (hp.2.2.1 _)]
    exact hp.2.2.2
  simp only [hknorm,mul_one] at hVb
  have hdk : Continuous (fun s : ℝ => (h⁻¹)^2*deriv κ (s/h)) :=
    continuous_const.mul ((hc.continuous_deriv (by simp)).comp (continuous_id.div_const h))
  have hdkc : HasCompactSupport (fun s : ℝ => (h⁻¹)^2*deriv κ (s/h)) := by
    have hds : HasCompactSupport (fun s : ℝ => deriv κ (s/h)) := by
      simpa only [div_eq_mul_inv,smul_eq_mul,mul_comm] using
        hs.deriv.comp_smul (c := h⁻¹) (inv_ne_zero hh.ne')
    exact hds.mul_left
  have hDtop := (PParabolic.Regularity.Internal.LocalEnergy.Weak.joint_time_convolution_bound (volume : Measure (PParabolic.Space n)) hvp.aestronglyMeasurable hbp hdk hdkc).2.2
  rw [← Measure.volume_eq_prod] at hVm hVb hVtop hDtop
  have hTbound (r : ℝ) : |PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e r| ≤ e := by
    rw [abs_le]
    exact ⟨le_max_left _ _,max_le (by linarith only [he]) (min_le_right _ _)⟩
  have hTtop : MemLp (fun z => PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e (V z)) ∞ volume :=
    memLp_top_of_bound ((PParabolic.Equation.Internal.LocalEnergy.Weak.signedTruncation_lipschitz e).continuous.comp_aestronglyMeasurable hVm) e
      (Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hTbound (V z))
  have hHb : ∀ᵐ z ∂volume, ‖PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive e (V z)‖ ≤ A*e := by
    filter_upwards [hVb] with z hz
    have hcalc := (PParabolic.Equation.Internal.LocalEnergy.Weak.source_signed_truncation_calculus e he).1 (V z)
    rw [Real.norm_eq_abs,abs_of_nonneg hcalc.1]
    change ‖V z‖ ≤ A at hz
    rw [Real.norm_eq_abs] at hz
    exact hcalc.2.trans ((mul_le_mul_of_nonneg_left hz he.le).trans_eq (mul_comm e A))
  have hHtop : MemLp (fun z => PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive e (V z)) ∞ volume :=
    memLp_top_of_bound ((PParabolic.Regularity.Internal.LocalEnergy.Weak.signedPrimitive_contDiff_one e).continuous.comp_aestronglyMeasurable hVm) (A*e) hHb
  have hζi : Integrable ζ volume := hζ.continuous.integrable_of_hasCompactSupport hcζ
  have hζti : Integrable (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ) volume :=
    ((hζ.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hcζ.fderiv_apply ℝ (0,1))
  have hiT : Integrable (fun z => ζ z*PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e (V z)) volume := by
    simpa only [smul_eq_mul,mul_comm] using! hζi.smul_of_top_right hTtop
  have hiD : Integrable (fun z => D z*ζ z*PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e (V z)) volume := by
    simpa only [PParabolic.Regularity.Internal.LocalEnergy.Weak.scaledTimeConvolutionDerivative,D,smul_eq_mul,mul_assoc] using!
      hiT.smul_of_top_right hDtop
  have hiH : Integrable (fun z => PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive e (V z)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z) volume := by
    simpa only [smul_eq_mul] using! hζti.smul_of_top_right hHtop
  have hEq : (∫ z, D z*ζ z*PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e (V z)) =
      -∫ z, PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive e (V z)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z := by
    rw [Measure.volume_eq_prod] at hiD hiH ⊢
    rw [integral_prod _ hiD,integral_prod _ hiH,← integral_neg]
    apply integral_congr_ae
    filter_upwards [PParabolic.Equation.Internal.LocalEnergy.Weak.ae_memLp_time_fibers (volume : Measure (PParabolic.Space n)) p hvp] with x hx
    have hζx : ContDiff ℝ (⊤ : ℕ∞) (fun t => ζ (x,t)) :=
      hζ.comp (contDiff_const.prodMk contDiff_id)
    have hdt (t : ℝ) : deriv (fun s => ζ (x,s)) t = PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ (x,t) :=
      ((hζ.differentiable (by simp) (x,t)).hasFDerivAt.comp_hasDerivAt t
        (HasDerivAt.prodMk (hasDerivAt_const t x) (hasDerivAt_id t))).deriv
    simpa only [hdt,V,D] using Wiener.LocalEnergy.Weak.scaled_time_convolution_signed_primitive_by_parts hc hs
      (hx.locallyIntegrable p.q_one_lt.le) hζx (PParabolic.Equation.Internal.LocalEnergy.Weak.hasCompactSupport_time_section hcζ x) hh
  refine ⟨hiD,hiH,hEq,?_⟩
  rw [hEq,abs_neg]
  have hmajor := norm_integral_le_of_norm_le (hζti.norm.const_mul (A*e))
    (f := fun z => PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive e (V z)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z) (by
      filter_upwards [hHb] with z hz
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hz (norm_nonneg _))
  simpa only [integral_const_mul,Real.norm_eq_abs] using hmajor

end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
open Filter
open scoped ENNReal ContDiff BoundedContinuousFunction

/-- Original-gradient representing measures are unique on the original open
set. This aligns uniform source-mass witnesses with the convolution witnesses. -/
theorem _root_.PParabolic.IsWeakSupersolutionWith.Internal.original_measure_eq {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.IsWeakSupersolutionWith p U u G)
    (μ ν : Measure U) (hμl : IsLocallyFiniteMeasure μ) (hμr : Measure.Regular μ)
    (hνl : IsLocallyFiniteMeasure ν) (hνr : Measure.Regular ν)
    (hμrep : ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
      (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ z) = ∫ z : U, φ.val z.val ∂μ)
    (hνrep : ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
      (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ z) = ∫ z : U, φ.val z.val ∂ν) : μ = ν := by
  obtain ⟨A,_,_,_,huniq⟩ := PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p hU u hu.1.hasLocalBochnerSobolev
  obtain ⟨H,hH,_,⟨ρ,hρ,hρuniq⟩,_,_⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.exists_source_residual_measure p U hU u (PParabolic.IsWeakSupersolutionWith.Internal.toOpenSupersolution (hu := hu))
  have hG := hu.1.hasCoherentSpatialGradient
  have hAG := (huniq G hG.1 hG.2).2
  have hAH := (huniq H hH.1 hH.2).2
  have heq (φ : PParabolic.Analysis.smoothTestSubmodule U) :
      (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ z) = ∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ z :=
    (hAH φ φ.property.1 φ.property.2.1 φ.property.2.2).2.2.symm.trans
      (hAG φ φ.property.1 φ.property.2.1 φ.property.2.2).2.2
  have hμ : μ = ρ := hρuniq μ ⟨hμl,hμr,fun φ => (heq φ).trans (hμrep φ)⟩
  have hν : ν = ρ := hρuniq ν ⟨hνl,hνr,fun φ => (heq φ).trans (hνrep φ)⟩
  exact hμ.trans hν.symm

/-- The uniform original-gradient source-mass constant controls every
representing measure, including the exact witnesses used for convolution. -/
theorem _root_.PParabolic.IsWeakSupersolutionWith.Internal.uniform_source_mass_all_original_measures
    {n : ℕ} {p : PParabolic.Exponent} {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    (M : ℝ) {K : Set (PParabolic.Space n × ℝ)} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n},
      PParabolic.IsWeakSupersolutionWith p U u G →
      (∀ᵐ z ∂volume.restrict U, 0 ≤ u z) → (∀ᵐ z ∂volume.restrict U, u z ≤ M) →
      ∀ μ : Measure U, IsLocallyFiniteMeasure μ → Measure.Regular μ →
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
        (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ z) = ∫ z : U, φ.val z.val ∂μ) →
      μ (Subtype.val ⁻¹' K) ≤ ENNReal.ofReal B := by
  obtain ⟨B,hB,hall⟩ := PParabolic.IsWeakSupersolutionWith.Internal.uniform_original_gradient_source_mass_compact (p := p) hU M hK hKU
  refine ⟨B,hB,?_⟩
  intro u G hu hu0 huM μ hμl hμr hμrep
  obtain ⟨ν,hνl,hνr,hνrep,hνb⟩ := hall hu hu0 huM
  rw [(PParabolic.IsWeakSupersolutionWith.Internal.original_measure_eq (hu := hu) hU μ ν hμl hμr hνl hνr hμrep hνrep)]
  exact hνb

end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
open Filter
open scoped ENNReal ContDiff BoundedContinuousFunction

/-- The actual raw-source convolution has the joint signed primitive identity
and epsilon-linear temporal error on the original compact collar. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen.signed_convolution_primitive {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G)
    {C C' : Set (PParabolic.Space n × ℝ)} (hC : IsCompact C) (hC' : IsCompact C')
    (hC'U : C' ⊆ U) {h0 : ℝ}
    (hbuffer : ∀ z ∈ C, ∀ t : ℝ, |t| ≤ h0 → (z.1,z.2-t) ∈ C')
    {κ : ℝ → ℝ} (hc : ContDiff ℝ (⊤ : ℕ∞) κ) (hs : HasCompactSupport κ)
    (hks : tsupport κ ⊆ Icc (-1) 1) (hn : ∀ t, 0 ≤ κ t) (hi : ∫ t, κ t = 1)
    {A : ℝ} (hA : 0 ≤ A) (hbound : ∀ᵐ z ∂volume.restrict U, ‖u z‖ ≤ A)
    (ζ : PParabolic.Space n × ℝ → ℝ) (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hcζ : HasCompactSupport ζ)
    (hsζ : tsupport ζ ⊆ interior C) {h e : ℝ} (hh : h ∈ Ioo 0 h0) (he : 0 < e) :
    let wh := fun z : PParabolic.Space n × ℝ => ∫ t : ℝ, (h⁻¹*κ (t/h))*(U.indicator u) (z.1,z.2-t)
    let dh := fun z : PParabolic.Space n × ℝ => ∫ t : ℝ, (h⁻¹)^2*deriv κ (t/h)*(U.indicator u) (z.1,z.2-t)
    Integrable (fun z => dh z*ζ z*PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e (wh z)) (volume.restrict C) ∧
    Integrable (fun z => PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive e (wh z)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z) (volume.restrict C) ∧
    (∫ z in C, dh z*ζ z*PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e (wh z)) =
      -∫ z in C, PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive e (wh z)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z ∧
    |∫ z in C, dh z*ζ z*PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e (wh z)| ≤ A*e*(∫ z in C, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z|) := by
  dsimp only
  let v := C'.indicator u
  let V := fun z : PParabolic.Space n × ℝ => PParabolic.Regularity.Internal.LocalEnergy.Weak.scaledTimeConvolution κ (fun t => v (z.1,t)) h z.2
  let D := fun z : PParabolic.Space n × ℝ => PParabolic.Regularity.Internal.LocalEnergy.Weak.scaledTimeConvolutionDerivative κ (fun t => v (z.1,t)) h z.2
  have hv : MemLp v p.q volume := (memLp_indicator_iff_restrict hC'.measurableSet.nullMeasurableSet).2
    (hu.memLp_compact hU hC' hC'U).1
  have hvb := PParabolic.Regularity.Internal.LocalEnergy.Weak.compact_indicator_ae_bound hC' hC'U hA hbound
  obtain ⟨hiD,hiH,hEq,hErr⟩ := PParabolic.Regularity.Internal.LocalEnergy.Weak.integral_global_signed_convolution_primitive p hv hvb hc hs hn hi hh.1 he ζ hζ hcζ
  have hVD (z : PParabolic.Space n × ℝ) (hz : z ∈ C) :
      V z = (∫ t : ℝ, (h⁻¹*κ (t/h))*(U.indicator u) (z.1,z.2-t)) ∧
      D z = (∫ t : ℝ, (h⁻¹)^2*deriv κ (t/h)*(U.indicator u) (z.1,z.2-t)) := by
    constructor
    · simpa only [V,PParabolic.Regularity.Internal.LocalEnergy.Weak.scaledTimeConvolution,smul_eq_mul] using
        PParabolic.Regularity.Internal.LocalEnergy.Weak.compact_time_convolution_extension_eq hC'U hh hbuffer (PParabolic.Regularity.Internal.LocalEnergy.Weak.scaledCompactKernel_support_subset hh.1 hks) u hz
    · simpa only [D,PParabolic.Regularity.Internal.LocalEnergy.Weak.scaledTimeConvolutionDerivative,smul_eq_mul] using
        PParabolic.Regularity.Internal.LocalEnergy.Weak.compact_time_convolution_extension_eq hC'U hh hbuffer (PParabolic.Regularity.Internal.LocalEnergy.Weak.scaled_deriv_kernel_support hks hh.1) u hz
  have hED : (fun z => D z*ζ z*PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e (V z)) =ᵐ[volume.restrict C]
      (fun z => (∫ t : ℝ, (h⁻¹)^2*deriv κ (t/h)*(U.indicator u) (z.1,z.2-t))*ζ z*
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e (∫ t : ℝ, (h⁻¹*κ (t/h))*(U.indicator u) (z.1,z.2-t))) := by
    filter_upwards [ae_restrict_mem hC.measurableSet] with z hz
    rw [(hVD z hz).1,(hVD z hz).2]
  have hEH : (fun z => PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive e (V z)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z) =ᵐ[volume.restrict C]
      (fun z => PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive e (∫ t : ℝ, (h⁻¹*κ (t/h))*(U.indicator u) (z.1,z.2-t))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z) := by
    filter_upwards [ae_restrict_mem hC.measurableSet] with z hz
    rw [(hVD z hz).1]
  have hDfull : (∫ z in C, D z*ζ z*PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e (V z)) =
      ∫ z, D z*ζ z*PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e (V z) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    rw [image_eq_zero_of_notMem_tsupport (fun h => hz (interior_subset (hsζ h))),mul_zero,zero_mul]
  have hHfull : (∫ z in C, PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive e (V z)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z) =
      ∫ z, PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive e (V z)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    rw [PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative,fderiv_of_notMem_tsupport ℝ (fun h => hz (interior_subset (hsζ h))),zero_apply,mul_zero]
  have htfull : (∫ z in C, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z|) = ∫ z, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z| := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    rw [PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative,fderiv_of_notMem_tsupport ℝ (fun h => hz (interior_subset (hsζ h))),zero_apply,abs_zero]
  refine ⟨hiD.restrict.congr hED,hiH.restrict.congr hEH,?_,?_⟩
  · rw [← integral_congr_ae hED,← integral_congr_ae hEH,hDfull,hHfull]
    exact hEq
  · rw [← integral_congr_ae hED,hDfull,htfull]
    exact hErr

end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
open Filter
open scoped ENNReal ContDiff BoundedContinuousFunction

/-- Probability time convolution contracts the genuine joint L1 norm. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.memLp_joint_time_convolution_one {α X : Type*} [MeasurableSpace α]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (μ : Measure α) [SFinite μ] {f : α × ℝ → X} (hf : Integrable f (μ.prod volume))
    {κ : ℝ → ℝ} (hc : Continuous κ) (hs : HasCompactSupport κ)
    (hn : ∀ s, 0 ≤ κ s) (hi : ∫ s, κ s = 1) :
    MemLp (fun z : α × ℝ => ∫ s : ℝ, κ s • f (z.1,z.2-s)) 1 (μ.prod volume) ∧
    eLpNorm (fun z : α × ℝ => ∫ s : ℝ, κ s • f (z.1,z.2-s)) 1 (μ.prod volume) ≤
      eLpNorm f 1 (μ.prod volume) := by
  let ν := volume.withDensity (fun s => ENNReal.ofReal (κ s))
  let : IsProbabilityMeasure ν := PParabolic.Regularity.Internal.LocalEnergy.Weak.compact_scalar_kernel_probability hc hs hn hi
  have hm := PParabolic.Regularity.Internal.LocalEnergy.Weak.aestronglyMeasurable_joint_time_sub μ ν hf.1
  have hshift (s : ℝ) : MeasurePreserving (fun z : α × ℝ => (z.1,z.2-s))
      (μ.prod volume) (μ.prod volume) := by
    simpa only [sub_eq_add_neg] using PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.spatialTimeTranslate_measurePreserving μ (-s)
  have hB : eLpNorm (fun z : α × ℝ => ∫ s, f (z.1,z.2-s) ∂ν) 1 (μ.prod volume) ≤
      eLpNorm f 1 (μ.prod volume) := by
    rw [eLpNorm_one_eq_lintegral_eNorm hm.integral_prod_right',eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable]
    calc
      _ ≤ ∫⁻ z, ∫⁻ s, ‖f (z.1,z.2-s)‖ₑ ∂ν ∂μ.prod volume :=
        lintegral_mono fun z => enorm_integral_le_lintegral_enorm _
      _ = ∫⁻ s, ∫⁻ z, ‖f (z.1,z.2-s)‖ₑ ∂μ.prod volume ∂ν :=
        lintegral_lintegral_swap hm.enorm
      _ = ∫⁻ _s, ∫⁻ z, ‖f z‖ₑ ∂μ.prod volume ∂ν := by
        apply lintegral_congr
        intro s
        exact (hshift s).lintegral_comp_emb
          ((MeasurableEquiv.refl α).prodCongr (MeasurableEquiv.addRight (-s))).measurableEmbedding (fun z : α × ℝ => ‖f z‖ₑ)
      _ = _ := by simp only [lintegral_const,measure_univ,mul_one]
  have heq (z : α × ℝ) : (∫ s, f (z.1,z.2-s) ∂ν) = ∫ s, κ s • f (z.1,z.2-s) :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.compact_scalar_kernel_integral hc hn _
  have hmeas := hm.integral_prod_right'
  simp_rw [heq] at hB hmeas
  exact ⟨(memLp_iff_eLpNorm_of_ne_zero one_ne_zero).2
    (hB.trans_lt (memLp_one_iff_integrable.mpr hf).eLpNorm_lt_top), hB⟩

/-- The raw local convolution has the source L1 bound on the buffer, with no
assumption of a globally integrable original zero extension. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.compact_time_convolution_one_bound {n : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {U C C' : Set (PParabolic.Space n × ℝ)} (hC : IsCompact C) (hC' : IsCompact C')
    (hC'U : C' ⊆ U) {f : PParabolic.Space n × ℝ → X} (hf : Integrable f (volume.restrict C'))
    {h0 h : ℝ} (hh : h ∈ Ioo 0 h0)
    (hb : ∀ z ∈ C, ∀ t : ℝ, |t| ≤ h0 → (z.1,z.2-t) ∈ C')
    {κ : ℝ → ℝ} (hc : Continuous κ) (hs : HasCompactSupport κ)
    (hks : tsupport κ ⊆ Icc (-1) 1) (hn : ∀ s, 0 ≤ κ s) (hi : ∫ s, κ s = 1) :
    MemLp (fun z : PParabolic.Space n × ℝ => ∫ s : ℝ, (h⁻¹*κ (s/h)) • (U.indicator f) (z.1,z.2-s)) 1 (volume.restrict C) ∧
    eLpNorm (fun z : PParabolic.Space n × ℝ => ∫ s : ℝ, (h⁻¹*κ (s/h)) • (U.indicator f) (z.1,z.2-s)) 1 (volume.restrict C) ≤
      eLpNorm f 1 (volume.restrict C') := by
  let v := C'.indicator f
  have hv : Integrable v volume := (integrable_indicator_iff hC'.measurableSet).2 hf
  have hp := PParabolic.Regularity.Internal.LocalEnergy.Weak.scaledCompactKernel_probability_data hc hs hn hi hh.1
  rw [Measure.volume_eq_prod] at hv
  obtain ⟨hVm,hVb⟩ := PParabolic.Regularity.Internal.LocalEnergy.Weak.memLp_joint_time_convolution_one (volume : Measure (PParabolic.Space n)) hv hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
  rw [← Measure.volume_eq_prod] at hVm hVb
  have heq : (fun z : PParabolic.Space n × ℝ => ∫ s : ℝ, (h⁻¹*κ (s/h)) • v (z.1,z.2-s)) =ᵐ[volume.restrict C]
      (fun z : PParabolic.Space n × ℝ => ∫ s : ℝ, (h⁻¹*κ (s/h)) • (U.indicator f) (z.1,z.2-s)) := by
    filter_upwards [ae_restrict_mem hC.measurableSet] with z hz
    exact PParabolic.Regularity.Internal.LocalEnergy.Weak.compact_time_convolution_extension_eq hC'U hh hb (PParabolic.Regularity.Internal.LocalEnergy.Weak.scaledCompactKernel_support_subset hh.1 hks) f hz
  refine ⟨(hVm.restrict C).ae_eq heq,?_⟩
  rw [← eLpNorm_congr_ae heq]
  exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
    (hVb.trans_eq (eLpNorm_indicator_eq_eLpNorm_restrict hC'.measurableSet.nullMeasurableSet))

/-- A rough all-p flux growth bound, valid also below the quadratic exponent. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.norm_pFlux_le_one_add_power {n : ℕ} (p : PParabolic.Exponent) (x : PParabolic.HilbertVec n) :
    ‖PParabolic.Equation.pFlux p x‖ ≤ 1+‖x‖^p.val := by
  rw [PParabolic.Equation.Internal.norm_pFlux]
  by_cases hx : ‖x‖ ≤ 1
  · exact (Real.rpow_le_one (norm_nonneg _) hx (by linarith only [p.one_lt])).trans
      (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _))
  · exact (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hx) (by linarith : p.val-1 ≤ p.val)).trans
      (le_add_of_nonneg_left (by norm_num))

/-- Fixed original local energy bounds yield a uniform L1 flux-difference
constant, chosen before either original supersolution. -/
theorem _root_.PParabolic.IsWeakSupersolutionWith.Internal.uniform_flux_difference_one_bound
    {n : ℕ} {p : PParabolic.Exponent} {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U) (M : ℝ)
    {K : Set (PParabolic.Space n × ℝ)} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {u v : PParabolic.Space n × ℝ → ℝ} {G H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n},
      PParabolic.IsWeakSupersolutionWith p U u G → PParabolic.IsWeakSupersolutionWith p U v H →
      (∀ᵐ z ∂volume.restrict U, 0 ≤ u z ∧ u z ≤ M) →
      (∀ᵐ z ∂volume.restrict U, 0 ≤ v z ∧ v z ≤ M) →
      MemLp (fun z => PParabolic.Equation.pFlux p (G z)-PParabolic.Equation.pFlux p (H z)) 1 (volume.restrict K) ∧
      eLpNorm (fun z => PParabolic.Equation.pFlux p (G z)-PParabolic.Equation.pFlux p (H z)) 1 (volume.restrict K) ≤ ENNReal.ofReal B := by
  obtain ⟨A,hA,hall⟩ := PParabolic.IsWeakSupersolutionWith.Internal.uniform_gradient_bound_compact (p := p) hU M hK hKU
  let V : ℝ := (volume K).toReal
  let B := 2*(V+A)
  have hB : 0 ≤ B := mul_nonneg (by norm_num) (add_nonneg ENNReal.toReal_nonneg hA)
  refine ⟨B,hB,?_⟩
  intro u v G H hu hv hub hvb
  let : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  have hG := (hu.1.memLp_compact hU hK hKU).2
  have hH := (hv.1.memLp_compact hU hK hKU).2
  have hF : Integrable (fun z => PParabolic.Equation.pFlux p (G z)-PParabolic.Equation.pFlux p (H z)) (volume.restrict K) :=
    ((PParabolic.Equation.Internal.memLp_pFlux p hG).sub (PParabolic.Equation.Internal.memLp_pFlux p hH)).integrable p.dual.q_one_lt.le
  have hpow (J : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (hJ : MemLp J p.q (volume.restrict K)) :
      Integrable (fun z => ‖J z‖^p.val) (volume.restrict K) := by
    have hh := hJ.norm_rpow p.q_ne_zero ENNReal.ofReal_ne_top
    exact memLp_one_iff_integrable.mp (by simpa only [p.q_toReal] using hh)
  have hpowB (w : PParabolic.Space n × ℝ → ℝ) (J : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
      (hw : PParabolic.IsWeakSupersolutionWith p U w J)
      (hb : ∀ᵐ z ∂volume.restrict U, 0 ≤ w z ∧ w z ≤ M)
      (hJ : MemLp J p.q (volume.restrict K)) : (∫ z in K, ‖J z‖^p.val) ≤ A := by
    apply (ENNReal.ofReal_le_ofReal_iff hA).mp
    rw [ofReal_integral_eq_lintegral_ofReal (hpow J hJ)
      (Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)]
    exact hall hw (hb.mono fun _ hz => hz.1) (hb.mono fun _ hz => hz.2)
  have hpoint (z : PParabolic.Space n × ℝ) : ‖PParabolic.Equation.pFlux p (G z)-PParabolic.Equation.pFlux p (H z)‖ ≤
      (1+‖G z‖^p.val)+(1+‖H z‖^p.val) :=
    (norm_sub_le _ _).trans (add_le_add (PParabolic.Regularity.Internal.LocalEnergy.Weak.norm_pFlux_le_one_add_power p _) (PParabolic.Regularity.Internal.LocalEnergy.Weak.norm_pFlux_le_one_add_power p _))
  have hconst : Integrable (fun _ : PParabolic.Space n × ℝ => (1 : ℝ)) (volume.restrict K) := integrable_const _
  have hiG : Integrable (fun z => 1+‖G z‖^p.val) (volume.restrict K) := by
    simpa only [Pi.add_apply] using! hconst.add (hpow G hG)
  have hiH : Integrable (fun z => 1+‖H z‖^p.val) (volume.restrict K) := by
    simpa only [Pi.add_apply] using! hconst.add (hpow H hH)
  have hiSum : Integrable (fun z => (1+‖G z‖^p.val)+(1+‖H z‖^p.val)) (volume.restrict K) := by
    simpa only [Pi.add_apply] using! hiG.add hiH
  have hreal : (∫ z in K, ‖PParabolic.Equation.pFlux p (G z)-PParabolic.Equation.pFlux p (H z)‖) ≤ B := by
    apply (integral_mono_ae hF.norm hiSum (Eventually.of_forall hpoint)).trans
    rw [integral_add hiG hiH,integral_add hconst (hpow G hG),integral_add hconst (hpow H hH)]
    have hvol : (∫ _z in K, (1 : ℝ)) = V := by simp only [integral_const,Measure.restrict_apply_univ,Measure.real,smul_eq_mul,mul_one,V]
    rw [hvol]
    dsimp only [B]
    linarith only [hpowB u G hu hub hG,hpowB v H hv hvb hH]
  refine ⟨memLp_one_iff_integrable.mpr hF,?_⟩
  rw [eLpNorm_one_eq_lintegral_eNorm hF.aestronglyMeasurable,← ofReal_integral_norm_eq_lintegral_eNorm hF]
  exact ENNReal.ofReal_le_ofReal hreal

end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
open Filter
open scoped ENNReal ContDiff BoundedContinuousFunction

/-- The convolved flux has a single L1 bound fixed before the original pair
of supersolutions and before the convolution width. -/
theorem _root_.PParabolic.IsWeakSupersolutionWith.Internal.uniform_convolved_flux_one_bound
    {n : ℕ} {p : PParabolic.Exponent} {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U) (M : ℝ)
    {C C' : Set (PParabolic.Space n × ℝ)} (hC : IsCompact C) (hC' : IsCompact C') (hC'U : C' ⊆ U)
    {h0 : ℝ} (hb : ∀ z ∈ C, ∀ t : ℝ, |t| ≤ h0 → (z.1,z.2-t) ∈ C')
    {κ : ℝ → ℝ} (hc : Continuous κ) (hs : HasCompactSupport κ)
    (hks : tsupport κ ⊆ Icc (-1) 1) (hn : ∀ s, 0 ≤ κ s) (hi : ∫ s, κ s = 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {u v : PParabolic.Space n × ℝ → ℝ} {G H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n},
      PParabolic.IsWeakSupersolutionWith p U u G → PParabolic.IsWeakSupersolutionWith p U v H →
      (∀ᵐ z ∂volume.restrict U, 0 ≤ u z ∧ u z ≤ M) →
      (∀ᵐ z ∂volume.restrict U, 0 ≤ v z ∧ v z ≤ M) → ∀ h ∈ Ioo 0 h0,
      let Fh := fun z : PParabolic.Space n × ℝ => ∫ t : ℝ, (h⁻¹*κ (t/h)) •
        (U.indicator (fun z => PParabolic.Equation.pFlux p (G z)-PParabolic.Equation.pFlux p (H z))) (z.1,z.2-t)
      MemLp Fh 1 (volume.restrict C) ∧ eLpNorm Fh 1 (volume.restrict C) ≤ ENNReal.ofReal B := by
  obtain ⟨B,hB,hall⟩ := PParabolic.IsWeakSupersolutionWith.Internal.uniform_flux_difference_one_bound (p := p) hU M hC' hC'U
  refine ⟨B,hB,?_⟩
  intro u v G H hu hv hub hvb h hh
  obtain ⟨hF,hFb⟩ := hall hu hv hub hvb
  obtain ⟨hFm,hFmb⟩ := PParabolic.Regularity.Internal.LocalEnergy.Weak.compact_time_convolution_one_bound hC hC' hC'U
    (memLp_one_iff_integrable.mp hF) hh hb hc hs hks hn hi
  exact ⟨hFm,hFmb.trans hFb⟩

/-- Assuming `hF` gives L¹ membership of `F` and `hw` gives almost everywhere
strong measurability of `w`, the signed cutoff-flux error is integrable and
satisfies the stated L¹ bound. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.signed_flux_cutoff_bound {n : ℕ} {μ : Measure (PParabolic.Space n × ℝ)}
    {F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n} (hF : MemLp F 1 μ)
    {w : PParabolic.Space n × ℝ → ℝ} (hw : AEStronglyMeasurable w μ)
    (dζ : (PParabolic.Space n × ℝ) →ᵇ PParabolic.HilbertVec n) {e : ℝ} (he : 0 < e) :
    Integrable (fun z => PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e (w z)*inner ℝ (F z) (dζ z)) μ ∧
    |∫ z, PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e (w z)*inner ℝ (F z) (dζ z) ∂μ| ≤
      e*(eLpNorm F 1 μ).toReal*‖dζ‖ := by
  have hiF := memLp_one_iff_integrable.mp hF
  have hm := ((PParabolic.Equation.Internal.LocalEnergy.Weak.signedTruncation_lipschitz e).continuous.comp_aestronglyMeasurable hw).mul
    (hF.aestronglyMeasurable.inner dζ.continuous.aestronglyMeasurable)
  have hpoint (z : PParabolic.Space n × ℝ) :
      ‖PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e (w z)*inner ℝ (F z) (dζ z)‖ ≤ (e*‖dζ‖)*‖F z‖ := by
    have hT : |PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e (w z)| ≤ e := by
      rw [abs_le]
      exact ⟨le_max_left _ _,max_le (by linarith only [he]) (min_le_right _ _)⟩
    rw [norm_mul,Real.norm_eq_abs]
    calc
      _ ≤ e*(‖F z‖*‖dζ‖) := mul_le_mul hT
        ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (dζ.norm_coe_le_norm z) (norm_nonneg _)))
        (norm_nonneg _) he.le
      _ = _ := by ring
  have hmajor := hiF.norm.const_mul (e*‖dζ‖)
  have hint := hmajor.mono' hm (Eventually.of_forall hpoint)
  refine ⟨hint,?_⟩
  have hb := norm_integral_le_of_norm_le hmajor (Eventually.of_forall hpoint)
  rw [integral_const_mul,integral_norm_eq_lintegral_enorm hiF.1,← eLpNorm_one_eq_lintegral_eNorm hF.aestronglyMeasurable] at hb
  simpa only [Real.norm_eq_abs,mul_assoc,mul_comm,mul_left_comm] using hb

end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
open Filter
open scoped ENNReal ContDiff BoundedContinuousFunction

/-- Assuming each pair with its gradients is a raw weak supersolution on `U`
and both values lie in `[0,M]` almost everywhere, one constant bounds the
signed action by `B * e`, uniformly over the pair, averaging width, and
positive truncation level. -/
theorem _root_.PParabolic.IsWeakSupersolutionWith.Internal.uniform_signed_convolution_action_bound
    {n : ℕ} {p : PParabolic.Exponent} {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    (M : ℝ) (hM : 0 ≤ M)
    {C C' : Set (PParabolic.Space n × ℝ)} (hC : IsCompact C) (hC' : IsCompact C')
    (hCC' : C ⊆ C') (hC'U : C' ⊆ U) {h0 : ℝ} (hh0 : 0 < h0)
    (hbuffer : ∀ z ∈ C, ∀ t : ℝ, |t| ≤ h0 → (z.1,z.2-t) ∈ C')
    {κ : ℝ → ℝ} (hc : ContDiff ℝ (⊤ : ℕ∞) κ) (hs : HasCompactSupport κ)
    (hks : tsupport κ ⊆ Icc (-1) 1) (hn : ∀ t, 0 ≤ κ t) (hi : ∫ t, κ t = 1)
    (ζ : (PParabolic.Space n × ℝ) →ᵇ ℝ) (hζ : ContDiff ℝ (⊤ : ℕ∞) (ζ : PParabolic.Space n × ℝ → ℝ))
    (hcζ : HasCompactSupport (ζ : PParabolic.Space n × ℝ → ℝ)) (hsζ : tsupport (ζ : PParabolic.Space n × ℝ → ℝ) ⊆ interior C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {u v : PParabolic.Space n × ℝ → ℝ} {G H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n},
      PParabolic.IsWeakSupersolutionWith p U u G → PParabolic.IsWeakSupersolutionWith p U v H →
      (∀ᵐ z ∂volume.restrict U, 0 ≤ u z ∧ u z ≤ M) →
      (∀ᵐ z ∂volume.restrict U, 0 ≤ v z ∧ v z ≤ M) →
    let w := fun z => u z-v z
    let F := fun z => PParabolic.Equation.pFlux p (G z)-PParabolic.Equation.pFlux p (H z)
    let kh := fun h t : ℝ => h⁻¹*κ (t/h)
    let wh := fun (h : ℝ) (z : PParabolic.Space n × ℝ) => ∫ t : ℝ, kh h t*(U.indicator w) (z.1,z.2-t)
    let Gh := fun (h : ℝ) (z : PParabolic.Space n × ℝ) => ∫ t : ℝ, kh h t • (U.indicator (G-H)) (z.1,z.2-t)
    let Fh := fun (h : ℝ) (z : PParabolic.Space n × ℝ) => ∫ t : ℝ, kh h t • (U.indicator F) (z.1,z.2-t)
    let dh := fun (h : ℝ) (z : PParabolic.Space n × ℝ) => ∫ t : ℝ, (h⁻¹)^2*deriv κ (t/h)*(U.indicator w) (z.1,z.2-t)
    ∀ h ∈ Ioo 0 h0, ∀ e : ℝ, 0 < e →
    let f := fun z => ζ z*PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e (wh h z)
    let g := fun z => ζ z • (if |wh h z| < e then Gh h z else 0)+PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e (wh h z) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z
    Integrable (fun z => dh h z*f z+inner ℝ (Fh h z) (g z)) (volume.restrict C) ∧
    |∫ z in C, dh h z*f z+inner ℝ (Fh h z) (g z)| ≤ B*e := by
  obtain ⟨A,hA,hall⟩ := PParabolic.IsWeakSupersolutionWith.Internal.uniform_source_mass_all_original_measures (p := p) hU M hC' hC'U
  refine ⟨2*A*‖ζ‖,mul_nonneg (mul_nonneg (by norm_num) hA) (norm_nonneg _),?_⟩
  intro u v G H hu hv hub hvb
  obtain ⟨μ,ν,hμl,hμr,hνl,hνr,hμrep,hνrep,hacts⟩ := (PParabolic.IsWeakSupersolutionWith.Internal.difference_signed_test_actions (hu := hu) hU hv hM hub hvb
    hC hC' hCC' hC'U hh0 hbuffer hc hs hks hn hi ζ hζ hcζ hsζ)
  let : IsLocallyFiniteMeasure μ := hμl
  let : IsLocallyFiniteMeasure ν := hνl
  have hμA := hall hu (hub.mono fun _ hz => hz.1) (hub.mono fun _ hz => hz.2) μ hμl hμr hμrep
  have hνA := hall hv (hvb.mono fun _ hz => hz.1) (hvb.mono fun _ hz => hz.2) ν hνl hνr hνrep
  dsimp only
  intro h hh e he
  obtain ⟨hacti,φ,hφb,hφs,hφv,hφg,hφD,hφact,hφconv,hfinal⟩ := hacts h hh e he
  have hmμ := PParabolic.Regularity.Internal.LocalEnergy.Weak.scaled_time_convolved_measure_mass_le hC μ hh0 hbuffer hc.continuous hs hks hn hi hh
  have hmν := PParabolic.Regularity.Internal.LocalEnergy.Weak.scaled_time_convolved_measure_mass_le hC ν hh0 hbuffer hc.continuous hs hks hn hi hh
  have hmass := add_le_add (hmμ.trans hμA) (hmν.trans hνA)
  have hrhs : ENNReal.ofReal A+ENNReal.ofReal A = ENNReal.ofReal (2*A) := by
    rw [two_mul,ENNReal.ofReal_add hA hA]
  rw [hrhs] at hmass
  have hmreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmass
  rw [ENNReal.toReal_ofReal (mul_nonneg (by norm_num) hA)] at hmreal
  refine ⟨hacti,hfinal.trans ?_⟩
  have hb := mul_le_mul_of_nonneg_left hmreal (mul_nonneg he.le (norm_nonneg ζ))
  convert hb using 1
  ring

end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
open Filter
open scoped ENNReal ContDiff BoundedContinuousFunction

/-- Uniform signed testing, primitive integration and the cutoff error give
the actual weighted convolved difference-energy bound. -/
theorem _root_.PParabolic.IsWeakSupersolutionWith.Internal.uniform_weighted_convolution_bound
    {n : ℕ} {p : PParabolic.Exponent} {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    (M : ℝ) (hM : 0 ≤ M)
    {C C' : Set (PParabolic.Space n × ℝ)} (hC : IsCompact C) (hC' : IsCompact C')
    (hCC' : C ⊆ C') (hC'U : C' ⊆ U) {h0 : ℝ} (hh0 : 0 < h0)
    (hbuffer : ∀ z ∈ C, ∀ t : ℝ, |t| ≤ h0 → (z.1,z.2-t) ∈ C')
    {κ : ℝ → ℝ} (hc : ContDiff ℝ (⊤ : ℕ∞) κ) (hs : HasCompactSupport κ)
    (hks : tsupport κ ⊆ Icc (-1) 1) (hn : ∀ t, 0 ≤ κ t) (hi : ∫ t, κ t = 1)
    (ζ : (PParabolic.Space n × ℝ) →ᵇ ℝ) (hζ : ContDiff ℝ (⊤ : ℕ∞) (ζ : PParabolic.Space n × ℝ → ℝ))
    (hcζ : HasCompactSupport (ζ : PParabolic.Space n × ℝ → ℝ)) (hsζ : tsupport (ζ : PParabolic.Space n × ℝ → ℝ) ⊆ interior C)
    (dζ : (PParabolic.Space n × ℝ) →ᵇ PParabolic.HilbertVec n) (hdζ : ∀ z, dζ z = PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {u v : PParabolic.Space n × ℝ → ℝ} {G H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n},
      PParabolic.IsWeakSupersolutionWith p U u G → PParabolic.IsWeakSupersolutionWith p U v H →
      (∀ᵐ z ∂volume.restrict U, 0 ≤ u z ∧ u z ≤ M) →
      (∀ᵐ z ∂volume.restrict U, 0 ≤ v z ∧ v z ≤ M) →
    let w := fun z => u z-v z
    let F := fun z => PParabolic.Equation.pFlux p (G z)-PParabolic.Equation.pFlux p (H z)
    let wh := fun (h : ℝ) (z : PParabolic.Space n × ℝ) => ∫ t : ℝ, (h⁻¹*κ (t/h))*(U.indicator w) (z.1,z.2-t)
    let Gh := fun (h : ℝ) (z : PParabolic.Space n × ℝ) => ∫ t : ℝ, (h⁻¹*κ (t/h)) • (U.indicator (G-H)) (z.1,z.2-t)
    let Fh := fun (h : ℝ) (z : PParabolic.Space n × ℝ) => ∫ t : ℝ, (h⁻¹*κ (t/h)) • (U.indicator F) (z.1,z.2-t)
    ∀ h ∈ Ioo 0 h0, ∀ e : ℝ, 0 < e →
      Integrable (fun z => ζ z*inner ℝ (Fh h z) (if |wh h z| < e then Gh h z else 0)) (volume.restrict C) ∧
      |∫ z in C, ζ z*inner ℝ (Fh h z) (if |wh h z| < e then Gh h z else 0)| ≤ B*e := by
  obtain ⟨Ba,hBa,hact⟩ := PParabolic.IsWeakSupersolutionWith.Internal.uniform_signed_convolution_action_bound (p := p) hU M hM
    hC hC' hCC' hC'U hh0 hbuffer hc hs hks hn hi ζ hζ hcζ hsζ
  obtain ⟨Bf,hBf,hflux⟩ := PParabolic.IsWeakSupersolutionWith.Internal.uniform_convolved_flux_one_bound (p := p) hU M
    hC hC' hC'U hbuffer hc.continuous hs hks hn hi
  let T := ∫ z in C, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z|
  let B := Ba+2*M*T+Bf*‖dζ‖
  have hT : 0 ≤ T := integral_nonneg fun _ => abs_nonneg _
  have hB : 0 ≤ B := add_nonneg (add_nonneg hBa (mul_nonneg (mul_nonneg (by norm_num) hM) hT))
    (mul_nonneg hBf (norm_nonneg _))
  refine ⟨B,hB,?_⟩
  intro u v G H hu hv hub hvb
  dsimp only
  intro h hh e he
  let W := fun z : PParabolic.Space n × ℝ => ∫ t : ℝ, (h⁻¹*κ (t/h))*(U.indicator (fun z => u z-v z)) (z.1,z.2-t)
  let Q := fun z : PParabolic.Space n × ℝ => ∫ t : ℝ, (h⁻¹*κ (t/h)) • (U.indicator (G-H)) (z.1,z.2-t)
  let F := fun z : PParabolic.Space n × ℝ => ∫ t : ℝ, (h⁻¹*κ (t/h)) •
    (U.indicator (fun z => PParabolic.Equation.pFlux p (G z)-PParabolic.Equation.pFlux p (H z))) (z.1,z.2-t)
  let D := fun z : PParabolic.Space n × ℝ => ∫ t : ℝ, (h⁻¹)^2*deriv κ (t/h)*(U.indicator (fun z => u z-v z)) (z.1,z.2-t)
  let f := fun z => ζ z*PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e (W z)
  let g := fun z => ζ z • (if |W z| < e then Q z else 0)+PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e (W z) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z
  let E := fun z => ζ z*inner ℝ (F z) (if |W z| < e then Q z else 0)
  let X := fun z => PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e (W z)*inner ℝ (F z) (dζ z)
  obtain ⟨hiA,hbA⟩ := hact hu hv hub hvb h hh e he
  obtain ⟨hF1,hFbound⟩ := hflux hu hv hub hvb h hh
  have hm := (hu.1.difference_convolution_coefficients hU hv.1 hC hC' hCC' hC'U hh0 hbuffer hc.continuous hs hks hn hi).1 h hh
  obtain ⟨hiX,hbX⟩ := PParabolic.Regularity.Internal.LocalEnergy.Weak.signed_flux_cutoff_bound hF1 hm.1.aestronglyMeasurable dζ he
  have hwn : ∀ᵐ z ∂volume.restrict U, ‖u z-v z‖ ≤ 2*M := by
    filter_upwards [hub,hvb] with z huz hvz
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith only [huz.1,huz.2,hvz.1,hvz.2,hM]
  obtain ⟨hiT,hiH,hprim,hbT⟩ := (hu.1.sub hv.1).signed_convolution_primitive hU hC hC' hC'U hbuffer hc hs hks hn hi
    (mul_nonneg (by norm_num) hM) hwn ζ hζ hcζ hsζ hh he
  have hiTime : Integrable (fun z => D z*f z) (volume.restrict C) := by
    apply hiT.congr
    exact Eventually.of_forall fun z => by
      change D z*ζ z*PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e (W z) = D z*(ζ z*PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e (W z))
      ring
  have hTime : |∫ z in C, D z*f z| ≤ 2*M*e*T := by
    have heq : (∫ z in C, D z*f z) = ∫ z in C, D z*ζ z*PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e (W z) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by dsimp only [f]; ring
    rw [heq]
    exact hbT
  obtain ⟨_,_,_,hgp,_,_,_⟩ := hu.1.signed_convolution_test_data hU hv.1 hC hC' hCC' hC'U hh0 hbuffer
    hc.continuous hs hks hn hi ζ hζ hcζ hsζ hh he
  have hiFg : Integrable (fun z => inner ℝ (F z) (g z)) (volume.restrict C) :=
    PParabolic.Analysis.Internal.integrable_dual_inner p hm.2.2 (hgp.restrict C)
  have hsplit (z : PParabolic.Space n × ℝ) : inner ℝ (F z) (g z) = E z+X z := by
    dsimp only [g,E,X]
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,← hdζ z]
  have hiE : Integrable E (volume.restrict C) := by
    apply (hiFg.sub hiX).congr
    exact Eventually.of_forall fun z => by
      change inner ℝ (F z) (g z)-X z = E z
      rw [hsplit]
      ring
  have htotal : (∫ z in C, E z) = (∫ z in C, D z*f z+inner ℝ (F z) (g z))-
      (∫ z in C, D z*f z)-(∫ z in C, X z) := by
    rw [integral_add hiTime hiFg]
    simp_rw [hsplit]
    rw [integral_add hiE hiX]
    ring
  have hX : |∫ z in C, X z| ≤ e*Bf*‖dζ‖ := by
    apply hbX.trans
    have hb := ENNReal.toReal_mono ENNReal.ofReal_ne_top hFbound
    rw [ENNReal.toReal_ofReal hBf] at hb
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb he.le) (norm_nonneg _)
  refine ⟨hiE,?_⟩
  rw [htotal]
  calc
    _ ≤ |(∫ z in C, D z*f z+inner ℝ (F z) (g z))-(∫ z in C, D z*f z)|+|∫ z in C, X z| := abs_sub _ _
    _ ≤ (|∫ z in C, D z*f z+inner ℝ (F z) (g z)|+|∫ z in C, D z*f z|)+|∫ z in C, X z| :=
      add_le_add (abs_sub _ _) le_rfl
    _ ≤ (Ba*e+2*M*e*T)+e*Bf*‖dζ‖ := add_le_add (add_le_add hbA hTime) hX
    _ = B*e := by dsimp only [B]; ring

end Wiener.LocalEnergy.Weak

open scoped Topology ENNReal ContDiff BoundedContinuousFunction CompactlySupported
namespace Wiener.LocalEnergy.Weak

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.exists_difference_convolution_geometry {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    {K : Set (PParabolic.Space n × ℝ)} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ (ζ : (PParabolic.Space n × ℝ) →ᵇ ℝ) (dζ : (PParabolic.Space n × ℝ) →ᵇ PParabolic.HilbertVec n)
      (C C' : Set (PParabolic.Space n × ℝ)) (κ : ℝ → ℝ) (h0 : ℝ),
      ContDiff ℝ (⊤ : ℕ∞) (ζ : PParabolic.Space n × ℝ → ℝ) ∧ HasCompactSupport (ζ : PParabolic.Space n × ℝ → ℝ) ∧
      (∀ z, dζ z = PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z) ∧
      (∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1) ∧ (∀ z ∈ K, ζ z = 1) ∧
      tsupport (ζ : PParabolic.Space n × ℝ → ℝ) ⊆ interior C ∧ K ⊆ interior C ∧
      IsCompact C ∧ C ⊆ interior C' ∧ IsCompact C' ∧ C' ⊆ U ∧
      ContDiff ℝ (⊤ : ℕ∞) κ ∧ HasCompactSupport κ ∧ tsupport κ ⊆ Icc (-1) 1 ∧
      (∀ t, 0 ≤ κ t) ∧ (∫ t : ℝ, κ t) = 1 ∧ 0 < h0 ∧
      (∀ z ∈ C, ∀ t : ℝ, |t| ≤ h0 → (z.1,z.2-t) ∈ C') ∧
      Integrable (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ) (volume.restrict C) := by
  obtain ⟨q, hq, hcq, hqU, hq01, hqK⟩ := PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hK hU hKU
  let ζc : C_c(PParabolic.Space n × ℝ, ℝ) := ⟨⟨q, hq.continuous⟩, hcq⟩
  let ζ := ζc.toBoundedContinuousFunction
  have hqd : ContDiff ℝ 1 q := hq.of_le (by simp)
  let dc : C_c(PParabolic.Space n × ℝ, PParabolic.HilbertVec n) :=
    ⟨⟨PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient q, PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.continuous_testSpatialGradient_C1 hqd⟩,
      PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.hasCompactSupport_testSpatialGradient hcq⟩
  let dζ := dc.toBoundedContinuousFunction
  obtain ⟨C, hC, hQC, hCU⟩ := exists_compact_between (hcq.union hK) hU
    (union_subset hqU hKU)
  obtain ⟨C', hC', hCC', hC'U⟩ := exists_compact_between hC hU hCU
  obtain ⟨δ, hδ, hδC⟩ := hC.exists_cthickening_subset_open isOpen_interior hCC'
  let κ := PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ⟨1, zero_lt_one⟩
  refine ⟨ζ, dζ, C, C', κ, δ, hq, hcq, (fun _ => rfl), hq01, ?_,
    (fun z hz => hQC (Or.inl hz)), (fun z hz => hQC (Or.inr hz)), hC, hCC', hC', hC'U,
    PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeKernel _, PParabolic.FunctionSpaces.Internal.Evolution.hasCompactSupport_timeKernel _, ?_,
    PParabolic.FunctionSpaces.Internal.Evolution.timeKernel_nonneg _, PParabolic.FunctionSpaces.Internal.Evolution.integral_timeKernel _, hδ, ?_, ?_⟩
  · intro z hz
    exact hqK.self_of_nhdsSet z hz
  · apply closure_minimal
    · rw [PParabolic.FunctionSpaces.Internal.Evolution.support_timeKernel]
      exact Ioo_subset_Icc_self
    · exact isClosed_Icc
  · intro z hz t ht
    apply interior_subset (hδC (Metric.mem_cthickening_of_dist_le (z.1,z.2-t) z δ C hz ?_))
    simpa only [Prod.dist_eq, dist_self, Real.dist_eq, sub_sub_cancel_left, abs_neg,
      max_eq_right (abs_nonneg t)] using ht
  · have ht : Continuous (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q) :=
      (hqd.continuous_fderiv (by norm_num)).clm_apply continuous_const
    exact ht.continuousOn.integrableOn_compact hC
end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
open Filter
open scoped ENNReal ContDiff BoundedContinuousFunction

/-- A nonnegative weighted band integral controls the original band integral
on K when the actual cutoff is one there. Null measurability is derived from
the original raw local value, without choosing a measurable replacement. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.compact_band_integral_le_cutoff {n : ℕ}
    {K C : Set (PParabolic.Space n × ℝ)} (hK : IsCompact K) (hC : IsCompact C) (hKC : K ⊆ C)
    {w r : PParabolic.Space n × ℝ → ℝ} (hw : AEStronglyMeasurable w (volume.restrict C))
    (hr : ∀ z, 0 ≤ r z) (ζ : (PParabolic.Space n × ℝ) →ᵇ ℝ)
    (hζ0 : ∀ z, 0 ≤ ζ z) (hζK : ∀ z ∈ K, ζ z = 1) (e : ℝ)
    (hi : Integrable (fun z => ζ z*(if |w z| < e then r z else 0)) (volume.restrict C)) :
    (∫ z in K ∩ {z | |w z| < e}, r z) ≤
      ∫ z in C, ζ z*(if |w z| < e then r z else 0) := by
  have hwg : AEStronglyMeasurable (C.indicator w) volume := by
    exact (aestronglyMeasurable_indicator_iff hC.measurableSet).2 hw
  have hband : NullMeasurableSet {z | |C.indicator w z| < e} volume :=
    nullMeasurableSet_lt hwg.norm.aemeasurable aemeasurable_const
  have htarget : NullMeasurableSet (K ∩ {z | |w z| < e}) volume := by
    have heq : K ∩ {z | |w z| < e} = K ∩ {z | |C.indicator w z| < e} := by
      ext z
      by_cases hz : z ∈ K
      · simp only [mem_inter_iff,mem_ofPred_eq,indicator_of_mem (hKC hz)]
      · simp only [mem_inter_iff,hz,false_and]
    rw [heq]
    exact hK.measurableSet.nullMeasurableSet.inter hband
  have he : (∫ z in K ∩ {z | |w z| < e}, r z) =
      ∫ z in K ∩ {z | |w z| < e}, ζ z*(if |w z| < e then r z else 0) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem₀ htarget] with z hz
    rw [hζK z hz.1,if_pos (show |w z| < e from hz.2),one_mul]
  rw [he]
  apply setIntegral_mono_set hi
  · exact Eventually.of_forall fun z => mul_nonneg (hζ0 z) (by split_ifs; exact hr z; exact le_rfl)
  · exact Eventually.of_forall fun z hz => hKC hz.1

/-- Uniform on the entire class of bounded supersolutions, rather than a fixed pair. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.exists_bounded_difference_truncation_constant_general {n : ℕ} (_hn : 1 ≤ n)
    (p : PParabolic.Exponent) (U : Set (PParabolic.Space n × ℝ)) (_hU : IsOpen U) (M : ℝ)
    (K : Set (PParabolic.Space n × ℝ)) (_hK : IsCompact K) (_hKU : K ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (u v : PParabolic.Space n × ℝ → ℝ) (G H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
    PParabolic.IsWeakSupersolutionWith p U u G → PParabolic.IsWeakSupersolutionWith p U v H →
    (∀ᵐ z ∂volume.restrict U, 0 ≤ u z ∧ u z ≤ M) →
    (∀ᵐ z ∂volume.restrict U, 0 ≤ v z ∧ v z ≤ M) →
    ∀ ε : ℝ, ε ∈ Ioo 0 1 →
    Integrable (fun z => inner ℝ (PParabolic.Equation.pFlux p (G z)-PParabolic.Equation.pFlux p (H z)) (G z-H z))
      (volume.restrict (K ∩ {z | |u z-v z| < ε})) ∧
    (∫ z in K ∩ {z | |u z-v z| < ε},
      inner ℝ (PParabolic.Equation.pFlux p (G z)-PParabolic.Equation.pFlux p (H z)) (G z-H z)) ≤ C*ε := by
  by_cases hM : 0 ≤ M
  · obtain ⟨ζ,dζ,C,C',κ,h0,hζ,hcζ,hdζ,hζ01,hζK,hsζ,hKC,hC,hCC',hC',hC'U,hκ,hcκ,hκS,hκ0,hκ1,hh0,hbuffer,hζt⟩ :=
      PParabolic.Regularity.Internal.LocalEnergy.Weak.exists_difference_convolution_geometry _hU _hK _hKU
    obtain ⟨B,hB,hall⟩ := PParabolic.IsWeakSupersolutionWith.Internal.uniform_weighted_convolution_bound (p := p) _hU M hM
      hC hC' (hCC'.trans interior_subset) hC'U hh0 hbuffer hκ hcκ hκS hκ0 hκ1 ζ hζ hcζ hsζ dζ hdζ
    refine ⟨B,hB,?_⟩
    intro u v G H hu hv hub hvb e he
    have hcoef := hu.1.difference_convolution_coefficients _hU hv.1 hC hC' (hCC'.trans interior_subset)
      hC'U hh0 hbuffer hκ.continuous hcκ hκS hκ0 hκ1
    have hlim := hu.1.difference_convolution_signed_limits _hU hv.1 hC hC' (hCC'.trans interior_subset)
      hC'U hh0 hbuffer hκ.continuous hcκ hκS hκ0 hκ1 ζ e
    have hepos : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h := self_mem_nhdsWithin
    have hesmall : ∀ᶠ h in 𝓝[>] (0 : ℝ), h < h0 :=
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hh0)
    have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ), h ∈ Ioo 0 h0 := hepos.and hesmall
    have hBd := le_of_tendsto hlim.2.2 (hev.mono fun h hh =>
      (le_abs_self _).trans (hall hu hv hub hvb h hh e he.1).2)
    have hG := (hu.1.memLp_compact _hU _hK _hKU).2
    have hH := (hv.1.memLp_compact _hU _hK _hKU).2
    have hpair : Integrable (fun z => inner ℝ (PParabolic.Equation.pFlux p (G z)-PParabolic.Equation.pFlux p (H z)) (G z-H z)) (volume.restrict K) := by
      have hh := (PParabolic.Equation.Internal.integrable_pFlux_inner p hG (hG.sub hH)).sub (PParabolic.Equation.Internal.integrable_pFlux_inner p hH (hG.sub hH))
      simpa only [Pi.sub_apply,inner_sub_left] using! hh
    have hbandInt := hpair.mono_measure
      (Measure.restrict_mono (inter_subset_left : K ∩ {z | |u z-v z| < e} ⊆ K) le_rfl)
    have hwm := ((hu.1.sub hv.1).memLp_compact _hU hC ((hCC'.trans interior_subset).trans hC'U)).1.aestronglyMeasurable
    have hpos (z : PParabolic.Space n × ℝ) : 0 ≤ inner ℝ (PParabolic.Equation.pFlux p (G z)-PParabolic.Equation.pFlux p (H z)) (G z-H z) :=
      PParabolic.Equation.Internal.pFlux_monotone p _ _
    refine ⟨hbandInt,?_⟩
    exact (PParabolic.Regularity.Internal.LocalEnergy.Weak.compact_band_integral_le_cutoff _hK hC (hKC.trans interior_subset) hwm hpos ζ
      (fun z => (hζ01 z).1) hζK e hlim.2.1).trans hBd
  · refine ⟨0,le_rfl,?_⟩
    intro u v G H hu hv hub hvb e he
    have hfalse : ∀ᵐ z ∂volume.restrict U, False := hub.mono fun z hz => by
      have hh := hz.1.trans hz.2
      exact hM hh
    have hzU : (volume : Measure (PParabolic.Space n × ℝ)).restrict U = 0 :=
      MeasureTheory.ae_eq_bot.mp (Filter.eventually_false_iff_eq_bot.mp hfalse)
    have hzK : (volume : Measure (PParabolic.Space n × ℝ)).restrict (K ∩ {z | |u z-v z| < e}) = 0 := by
      apply le_antisymm
      · exact (Measure.restrict_mono ((inter_subset_left : K ∩ {z | |u z-v z| < e} ⊆ K).trans _hKU) le_rfl).trans_eq hzU
      · exact Measure.zero_le _
    simp only [hzK,integrable_zero_measure,integral_zero_measure,zero_mul,le_refl,and_self]

/-- The `2 ≤ n` form of `exists_bounded_difference_truncation_constant_general`. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.exists_bounded_difference_truncation_constant {n : ℕ} (_hn : 2 ≤ n)
    (p : PParabolic.Exponent) (U : Set (PParabolic.Space n × ℝ)) (_hU : IsOpen U) (M : ℝ)
    (K : Set (PParabolic.Space n × ℝ)) (_hK : IsCompact K) (_hKU : K ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (u v : PParabolic.Space n × ℝ → ℝ) (G H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
    PParabolic.IsWeakSupersolutionWith p U u G → PParabolic.IsWeakSupersolutionWith p U v H →
    (∀ᵐ z ∂volume.restrict U, 0 ≤ u z ∧ u z ≤ M) →
    (∀ᵐ z ∂volume.restrict U, 0 ≤ v z ∧ v z ≤ M) →
    ∀ ε : ℝ, ε ∈ Ioo 0 1 →
    Integrable (fun z => inner ℝ (PParabolic.Equation.pFlux p (G z)-PParabolic.Equation.pFlux p (H z)) (G z-H z))
      (volume.restrict (K ∩ {z | |u z-v z| < ε})) ∧
    (∫ z in K ∩ {z | |u z-v z| < ε},
      inner ℝ (PParabolic.Equation.pFlux p (G z)-PParabolic.Equation.pFlux p (H z)) (G z-H z)) ≤ C*ε :=
  PParabolic.Regularity.Internal.LocalEnergy.Weak.exists_bounded_difference_truncation_constant_general (by omega) p U _hU M K _hK _hKU
end Wiener.LocalEnergy.Weak
