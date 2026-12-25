/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
public import PParabolic.Equation.Weak.RawOpen
public import Mathlib.MeasureTheory.Measure.Support
public import PParabolic.FunctionSpaces.GelfandTriple.GelfandTimeSmoothing
public import PParabolic.Equation.Weak.Renormalized.SpatialDistribution
import PParabolic.Regularity.LocalEnergy.Weak.BoundedDifferenceSource

/-! Signed shifted pairings for weak local-energy data with separated support.-/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set MeasureTheory
open scoped Topology ENNReal ContDiff BoundedContinuousFunction

namespace PParabolic.Equation.LocalEnergy.Weak

/-- time convolution of the signed Riesz identity has nonpositive action on every
nonnegative test whose full translated support misses the source carrier.-/
theorem weak_pairing_nonpos_of_separated_support {n : ℕ} (p : Exponent)
    (D : Set (Space n)) (hDopen : IsOpen D) (_hDbounded : Bornology.IsBounded D)
    (b T : ℝ) (_hT : b < T)
    (w : Space n × ℝ → ℝ)
    (hw : MemLp w p.q (volume.restrict (D ×ˢ Ioo b T)))
    (hwBound : MemLp w (∞ : ℝ≥0∞) (volume.restrict (D ×ˢ Ioo b T)))
    (A : Space n × ℝ → HilbertVec n)
    (hA : MemLp A p.dual.q (volume.restrict (D ×ˢ Ioo b T)))
    (K : Set (Space n × ℝ)) (_hKcompact : IsCompact K)
    (_hKU : K ⊆ D ×ˢ Ioi b)
    (ν μ : Measure (D ×ˢ Ioi b))
    [IsLocallyFiniteMeasure ν] [Measure.Regular ν]
    [IsLocallyFiniteMeasure μ] [Measure.Regular μ]
    (hνsupport : ν.support ⊆ Subtype.val ⁻¹' K)
    (hidentity : ∀ f : Analysis.smoothTestSubmodule (D ×ˢ Ioo b T),
      Integrable (fun z =>
        -w z * Equation.LocalEnergy.Weak.testTimeDerivative f.val z +
          inner ℝ (A z) (Equation.LocalEnergy.Weak.testSpatialGradient f.val z))
        (volume.restrict (D ×ˢ Ioo b T)) ∧
      Integrable (fun z : D ×ˢ Ioi b => f.val z.val) ν ∧
      Integrable (fun z : D ×ˢ Ioi b => f.val z.val) μ ∧
      (∫ z in D ×ˢ Ioo b T,
        -w z * Equation.LocalEnergy.Weak.testTimeDerivative f.val z +
          inner ℝ (A z) (Equation.LocalEnergy.Weak.testSpatialGradient f.val z)) =
        (∫ z : D ×ˢ Ioi b, f.val z.val ∂ν) -
          ∫ z : D ×ˢ Ioi b, f.val z.val ∂μ)
    {h : ℝ} (hh : h ∈ Ioo 0 ((T - b) / 2))
    (f : Analysis.smoothTestSubmodule (D ×ˢ Ioo (b + h) (T - h)))
    (hf_nonneg : ∀ z, 0 ≤ f.val z)
    (hsep : tsupport f.val ∩
      {y | ∃ z ∈ K, ∃ s : ℝ, |s| ≤ h ∧ y = (z.1, z.2 + s)} = ∅) :
    let κ := PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ⟨h, hh.1⟩
    let Hh : Space n × ℝ → ℝ := fun z =>
      ∫ s : ℝ, deriv κ s * (D ×ˢ Ioo b T).indicator w (z.1, z.2 - s)
    let Ah : Space n × ℝ → HilbertVec n := fun z =>
      ∫ s : ℝ, κ s • (D ×ˢ Ioo b T).indicator A (z.1, z.2 - s)
    (∫ z in D ×ˢ Ioo (b + h) (T - h),
      Hh z * f.val z + inner ℝ (Ah z)
        (Equation.LocalEnergy.Weak.testSpatialGradient f.val z)) ≤ 0 := by
  let Q : Set (Space n × ℝ) := D ×ˢ Ioo b T
  let Qh : Set (Space n × ℝ) := D ×ˢ Ioo (b + h) (T - h)
  let Kh : Set (Space n × ℝ) :=
    {y | ∃ z ∈ K, ∃ s : ℝ, |s| ≤ h ∧ y = (z.1, z.2 + s)}
  let κ : ℝ → ℝ := PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ⟨h, hh.1⟩
  let WQ : Space n × ℝ → ℝ := fun z =>
    ∫ s : ℝ, κ s * Q.indicator w (z.1, z.2 - s)
  let DQ : Space n × ℝ → ℝ := fun z =>
    ∫ s : ℝ, deriv κ s * Q.indicator w (z.1, z.2 - s)
  let AQ : Space n × ℝ → HilbertVec n := fun z =>
    ∫ s : ℝ, κ s • Q.indicator A (z.1, z.2 - s)
  let R : ℝ → ℝ := fun s =>
    -(∫ z : Space n × ℝ, Q.indicator w z *
      Equation.LocalEnergy.Weak.testTimeDerivative f.val (z.1, z.2 + s)) +
      ∫ z : Space n × ℝ, inner ℝ (Q.indicator A z)
        (Equation.LocalEnergy.Weak.testSpatialGradient f.val (z.1, z.2 + s))
  have hQmeas : MeasurableSet Q := (hDopen.prod isOpen_Ioo).measurableSet
  have hQbounded : Bornology.IsBounded Q := _hDbounded.prod (Metric.isBounded_Ioo b T)
  let : IsFiniteMeasure (volume.restrict Q) :=
    isFiniteMeasure_restrict.mpr hQbounded.measure_lt_top.ne
  have hess : eLpNormEssSup w (volume.restrict Q) < (⊤ : ℝ≥0∞) := by
    simpa only [eLpNorm_exponent_top hwBound.aestronglyMeasurable] using hwBound.eLpNorm_lt_top
  obtain ⟨B, hB⟩ := (eLpNormEssSup_lt_top_iff_isBoundedUnder).mp hess
  have hB' : ∀ᵐ z ∂(volume.restrict Q), ‖w z‖ ≤ (B : ℝ) := by
    filter_upwards [hB] with z hz
    exact_mod_cast hz
  have hBvol : ∀ᵐ z ∂volume, z ∈ Q → ‖w z‖ ≤ (B : ℝ) :=
    (ae_restrict_iff' hQmeas).mp hB'
  have hwBoundVol : ∀ᵐ z ∂volume, ‖Q.indicator w z‖ ≤ max (B : ℝ) 0 := by
    filter_upwards [hBvol] with z hz
    by_cases hzQ : z ∈ Q
    · simpa only [Set.indicator_of_mem hzQ] using (hz hzQ).trans (le_max_left _ _)
    · simp [Set.indicator_of_notMem hzQ]
  have hwQ : MemLp (Q.indicator w) p.q volume :=
    (memLp_indicator_iff_restrict hQmeas.nullMeasurableSet).2 hw
  have hAint : Integrable (Q.indicator A) volume :=
    (integrable_indicator_iff hQmeas).2 (hA.integrable p.dual.q_one_lt.le)
  have hwint : Integrable (Q.indicator w) volume :=
    (integrable_indicator_iff hQmeas).2 (hw.integrable p.q_one_lt.le)
  have hkcont : ContDiff ℝ (⊤ : ℕ∞) κ :=
    PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeKernel ⟨h, hh.1⟩
  have hkcompact : HasCompactSupport κ :=
    PParabolic.FunctionSpaces.Internal.Evolution.hasCompactSupport_timeKernel ⟨h, hh.1⟩
  have hks : tsupport κ ⊆ Icc (-h) h := by
    change closure (Function.support (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel
      ⟨h, hh.1⟩)) ⊆ Icc (-h) h
    apply closure_minimal ?_ isClosed_Icc
    rw [PParabolic.FunctionSpaces.Internal.Evolution.support_timeKernel]
    exact Ioo_subset_Icc_self
  have hkint : Integrable κ volume := hkcont.continuous.integrable_of_hasCompactSupport hkcompact
  have hKernelNonneg (s : ℝ) : 0 ≤ κ s :=
    PParabolic.FunctionSpaces.Internal.Evolution.timeKernel_nonneg ⟨h, hh.1⟩ s

  have hct : Continuous (Equation.LocalEnergy.Weak.testTimeDerivative f.val) :=
    (f.property.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcgt : Continuous (Equation.LocalEnergy.Weak.testSpatialGradient f.val) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.continuous_testSpatialGradient_C1
      (f.property.1.of_le (by simp))
  have hsct : HasCompactSupport (Equation.LocalEnergy.Weak.testTimeDerivative f.val) :=
    f.property.2.1.fderiv_apply ℝ (0, 1)
  have hscg : HasCompactSupport (Equation.LocalEnergy.Weak.testSpatialGradient f.val) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.hasCompactSupport_testSpatialGradient
      f.property.2.1
  obtain ⟨Bt, hBt⟩ := hct.bounded_above_of_compact_support hsct
  obtain ⟨Bg, hBg⟩ := hcgt.bounded_above_of_compact_support hscg
  let qt : (Space n × ℝ) →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup _ hct Bt hBt
  let qg : (Space n × ℝ) →ᵇ HilbertVec n :=
    BoundedContinuousFunction.ofNormedAddCommGroup _ hcgt Bg hBg

  have htestC (s : ℝ) (hs : |s| ≤ h) :
      ∃ ψ : Analysis.smoothTestSubmodule Q,
        (∀ z, ψ.val z = f.val (z.1, z.2 + s)) ∧
        (∀ z, Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z =
          Equation.LocalEnergy.Weak.testTimeDerivative f.val (z.1, z.2 + s)) ∧
        (∀ z, Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z =
          Equation.LocalEnergy.Weak.testSpatialGradient f.val (z.1, z.2 + s)) := by
    let σ := Homeomorph.addRight ((0, s) : Space n × ℝ)
    have hadd (z : Space n × ℝ) : z + (0, s) = (z.1, z.2 + s) :=
      Prod.ext (add_zero z.1) rfl
    have hcont : ContDiff ℝ (⊤ : ℕ∞) (f.val ∘ σ) :=
      f.property.1.comp (contDiff_id.add contDiff_const)
    have hcompact : HasCompactSupport (f.val ∘ σ) := f.property.2.1.comp_homeomorph σ
    have hsupport : tsupport (f.val ∘ σ) ⊆ Q := by
      rw [tsupport_comp_eq_preimage f.val σ]
      intro z hz
      have hzQh : σ z ∈ Qh := f.property.2.2 hz
      have hzadd : σ z = (z.1, z.2 + s) := hadd z
      have hx : z.1 ∈ D := by simpa only [hzadd] using hzQh.1
      have hsl : -h ≤ s := (abs_le.mp hs).1
      have hsr : s ≤ h := (abs_le.mp hs).2
      have hlow : b + h < z.2 + s := by simpa only [hzadd] using hzQh.2.1
      have hhigh : z.2 + s < T - h := by simpa only [hzadd] using hzQh.2.2
      refine ⟨hx, ?_⟩
      constructor <;> linarith
    let ψ : Analysis.smoothTestSubmodule Q := ⟨f.val ∘ σ, hcont, hcompact, hsupport⟩
    have heq (z : Space n × ℝ) : ψ.val z = f.val (z.1, z.2 + s) := by
      change f.val (z + (0, s)) = _
      rw [hadd]
    refine ⟨ψ, heq, ?_, ?_⟩
    · intro z
      change fderiv ℝ (fun y => f.val (y + (0, s))) z (0, 1) = _
      rw [fderiv_comp_add_right, hadd]
      rfl
    · intro z
      apply PiLp.ext
      intro i
      change fderiv ℝ (fun y => f.val (y + (0, s))) z
        (FunctionSpaces.Internal.basisVec i, 0) = _
      rw [fderiv_comp_add_right, hadd]
      rfl

  have hRnonpos : ∀ s, |s| ≤ h → R s ≤ 0 := by
    intro s hs
    obtain ⟨ψ, hψ, hψt, hψx⟩ := htestC s hs
    obtain ⟨hIsum, hIν, hIμ, hEq⟩ := hidentity ψ
    have hshiftTime : Continuous (fun z : Space n × ℝ =>
        qt (z.1, z.2 + s)) := qt.continuous.comp
          (continuous_fst.prodMk (continuous_snd.add continuous_const))
    have hIt : Integrable
        (fun z => -w z * Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z)
        (volume.restrict Q) := by
      have hb : ∀ᵐ z ∂volume.restrict Q,
          ‖qt (z.1, z.2 + s)‖ ≤ ‖qt‖ :=
        Filter.Eventually.of_forall (fun z => qt.norm_coe_le_norm (z.1, z.2 + s))
      simpa only [hψt, qt, BoundedContinuousFunction.coe_ofNormedAddCommGroup,
        Pi.neg_apply] using
        ((hw.integrable p.q_one_lt.le).neg.mul_bdd
          hshiftTime.aestronglyMeasurable hb)
    have hIx : Integrable
        (fun z => inner ℝ (A z)
          (Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z))
        (volume.restrict Q) := by
      have hSub := hIsum.sub hIt
      change Integrable (fun z =>
        (-w z * Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z +
          inner ℝ (A z) (Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z)) -
          (-w z * Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z))
        (volume.restrict Q) at hSub
      simpa only [add_sub_cancel_left] using hSub
    have hψK : ∀ z : D ×ˢ Ioi b, z.val ∈ K → ψ.val z.val = 0 := by
      intro z hz
      rw [hψ]
      have hyKh : (z.val.1, z.val.2 + s) ∈ Kh := ⟨z.val, hz, s, hs, rfl⟩
      have hynot : (z.val.1, z.val.2 + s) ∉ tsupport f.val := by
        intro hy
        have hmem : (z.val.1, z.val.2 + s) ∈ tsupport f.val ∩ Kh := ⟨hy, hyKh⟩
        have hmem' : (z.val.1, z.val.2 + s) ∈ tsupport f.val ∩
            {y | ∃ z ∈ K, ∃ r : ℝ, |r| ≤ h ∧ y = (z.1, z.2 + r)} := by
          simpa only [Kh] using hmem
        have hempty := hsep ▸ hmem'
        exact hempty.elim
      by_contra hne
      have hne' : f.val (z.val.1, z.val.2 + s) ≠ 0 := by
        simpa only [hψ] using hne
      exact hynot (subset_tsupport f.val (Function.mem_support.mpr hne'))
    have hνzero : (∫ z : D ×ˢ Ioi b, ψ.val z.val ∂ν) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [Measure.support_mem_ae (μ := ν)] with z hz
      exact hψK z (hνsupport hz)
    have hμnonneg : 0 ≤ ∫ z : D ×ˢ Ioi b, ψ.val z.val ∂μ :=
      integral_nonneg (fun z => by rw [hψ z]; exact hf_nonneg _)
    have hRident : R s =
        (∫ z in Q, -w z * Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z +
          inner ℝ (A z) (Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z)) := by
      have htimeInt :
          (∫ z : Space n × ℝ, Q.indicator w z *
            Equation.LocalEnergy.Weak.testTimeDerivative f.val (z.1, z.2 + s)) =
          ∫ z in Q, w z * Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z := by
        calc
          _ = ∫ z : Space n × ℝ, Q.indicator
              (fun z => w z * Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z) z := by
            congr 1
            funext z
            by_cases hz : z ∈ Q <;> simp [Set.indicator, hz, hψt]
          _ = _ := integral_indicator hQmeas
      have hspaceInt :
          (∫ z : Space n × ℝ, inner ℝ (Q.indicator A z)
            (Equation.LocalEnergy.Weak.testSpatialGradient f.val (z.1, z.2 + s))) =
          ∫ z in Q, inner ℝ (A z) (Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z) := by
        calc
          _ = ∫ z : Space n × ℝ, Q.indicator
              (fun z => inner ℝ (A z) (Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z)) z := by
            congr 1
            funext z
            by_cases hz : z ∈ Q <;> simp [Set.indicator, hz, hψx]
          _ = _ := integral_indicator hQmeas
      have htimeNeg :
          (∫ z in Q, -w z * Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z) =
          -∫ z in Q, w z * Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z := by
        rw [← integral_neg]
        congr 1
        funext z
        ring
      dsimp only [R]
      rw [integral_add hIt hIx, htimeNeg, ← htimeInt, ← hspaceInt]
    rw [hRident, hEq, hνzero]
    linarith

  have hRnonposKernel : (fun s => κ s * R s) ≤ᵐ[volume] 0 := by
    filter_upwards [] with s
    by_cases hs : |s| ≤ h
    · exact mul_nonpos_of_nonneg_of_nonpos (hKernelNonneg s) (hRnonpos s hs)
    · have hkzero : κ s = 0 := by
        by_contra hne
        have hs' : s ∈ Function.support κ := Function.mem_support.mpr hne
        exact hs (abs_le.mpr (hks (subset_tsupport κ hs')))
      simp [hkzero]

  have hparts :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.integral_global_convolution_time_test
      p hwQ hwBoundVol hkcont hkcompact (by norm_num : (0 : ℝ) < 1) f.val
      f.property.1 f.property.2.1
  have htimeByParts : (∫ z, DQ z * f.val z) =
      -∫ z, WQ z * Equation.LocalEnergy.Weak.testTimeDerivative f.val z := by
    have hDscale (z : Space n × ℝ) :
        PParabolic.Regularity.Internal.LocalEnergy.Weak.scaledTimeConvolutionDerivative κ
          (fun t => Q.indicator w (z.1, t)) 1 z.2 = DQ z := by
      simp [DQ, PParabolic.Regularity.Internal.LocalEnergy.Weak.scaledTimeConvolutionDerivative]
    have hWscale (z : Space n × ℝ) :
        PParabolic.Regularity.Internal.LocalEnergy.Weak.scaledTimeConvolution κ
          (fun t => Q.indicator w (z.1, t)) 1 z.2 = WQ z := by
      simp [WQ, PParabolic.Regularity.Internal.LocalEnergy.Weak.scaledTimeConvolution]
    simpa only [hDscale, hWscale] using hparts.2.2

  have hglobalConvolution :
      (∫ z, DQ z * f.val z + inner ℝ (AQ z)
        (Equation.LocalEnergy.Weak.testSpatialGradient f.val z)) =
      ∫ s : ℝ, κ s * R s := by
    have htime :=
      PParabolic.Regularity.Internal.LocalEnergy.Weak.integral_joint_time_convolution_mul
        hwint hkint qt
    have hspace :=
      PParabolic.Regularity.Internal.LocalEnergy.Weak.integral_joint_time_convolution_inner
        hAint hkint qg
    have htimeEq : (∫ z, WQ z * Equation.LocalEnergy.Weak.testTimeDerivative f.val z) =
        ∫ s : ℝ, κ s * (∫ z : Space n × ℝ, Q.indicator w z *
          Equation.LocalEnergy.Weak.testTimeDerivative f.val (z.1, z.2 + s)) := by
      simpa only [WQ, qt, BoundedContinuousFunction.coe_ofNormedAddCommGroup] using htime.2.2
    have hspaceEq : (∫ z, inner ℝ (AQ z)
          (Equation.LocalEnergy.Weak.testSpatialGradient f.val z)) =
        ∫ s : ℝ, κ s * (∫ z : Space n × ℝ, inner ℝ (Q.indicator A z)
          (Equation.LocalEnergy.Weak.testSpatialGradient f.val (z.1, z.2 + s))) := by
      simpa only [AQ, qg, BoundedContinuousFunction.coe_ofNormedAddCommGroup] using hspace.2.2
    have hDscale (z : Space n × ℝ) :
        PParabolic.Regularity.Internal.LocalEnergy.Weak.scaledTimeConvolutionDerivative κ
          (fun t => Q.indicator w (z.1, t)) 1 z.2 = DQ z := by
      simp [DQ, PParabolic.Regularity.Internal.LocalEnergy.Weak.scaledTimeConvolutionDerivative]
    have hDint : Integrable (fun z => DQ z * f.val z) volume := by
      simpa only [hDscale] using hparts.1
    have hGint : Integrable (fun z => inner ℝ (AQ z)
        (Equation.LocalEnergy.Weak.testSpatialGradient f.val z)) volume := by
      simpa only [AQ, qg, BoundedContinuousFunction.coe_ofNormedAddCommGroup] using hspace.1
    have hri' : Integrable (fun s => κ s *
        (∫ z : Space n × ℝ, Q.indicator w z *
          Equation.LocalEnergy.Weak.testTimeDerivative f.val (z.1, z.2 + s))) volume := by
      simpa only [qt, BoundedContinuousFunction.coe_ofNormedAddCommGroup] using htime.2.1
    have hgi' : Integrable (fun s => κ s *
        (∫ z : Space n × ℝ, inner ℝ (Q.indicator A z)
          (Equation.LocalEnergy.Weak.testSpatialGradient f.val (z.1, z.2 + s)))) volume := by
      simpa only [qg, BoundedContinuousFunction.coe_ofNormedAddCommGroup] using hspace.2.1
    calc
      _ = (-(∫ z, WQ z * Equation.LocalEnergy.Weak.testTimeDerivative f.val z)) +
          (∫ z, inner ℝ (AQ z) (Equation.LocalEnergy.Weak.testSpatialGradient f.val z)) := by
        rw [integral_add hDint hGint, htimeByParts]
      _ = (-(∫ s : ℝ, κ s * (∫ z : Space n × ℝ, Q.indicator w z *
            Equation.LocalEnergy.Weak.testTimeDerivative f.val (z.1, z.2 + s)))) +
          (∫ s : ℝ, κ s * (∫ z : Space n × ℝ, inner ℝ (Q.indicator A z)
            (Equation.LocalEnergy.Weak.testSpatialGradient f.val (z.1, z.2 + s)))) := by
        exact congrArg₂ (fun x y : ℝ => x + y) (congrArg Neg.neg htimeEq) hspaceEq
      _ = ∫ s : ℝ, κ s * R s := by
        calc
          (-(∫ s : ℝ, κ s * (∫ z : Space n × ℝ, Q.indicator w z *
              Equation.LocalEnergy.Weak.testTimeDerivative f.val (z.1, z.2 + s)))) +
            (∫ s : ℝ, κ s * (∫ z : Space n × ℝ, inner ℝ (Q.indicator A z)
              (Equation.LocalEnergy.Weak.testSpatialGradient f.val (z.1, z.2 + s)))) =
              ∫ s : ℝ, (-(κ s * (∫ z : Space n × ℝ, Q.indicator w z *
                Equation.LocalEnergy.Weak.testTimeDerivative f.val (z.1, z.2 + s))) +
                κ s * (∫ z : Space n × ℝ, inner ℝ (Q.indicator A z)
                  (Equation.LocalEnergy.Weak.testSpatialGradient f.val (z.1, z.2 + s)))) := by
            calc
              _ = (∫ s : ℝ, -(κ s * (∫ z : Space n × ℝ, Q.indicator w z *
                    Equation.LocalEnergy.Weak.testTimeDerivative f.val (z.1, z.2 + s)))) +
                  (∫ s : ℝ, κ s * (∫ z : Space n × ℝ, inner ℝ (Q.indicator A z)
                    (Equation.LocalEnergy.Weak.testSpatialGradient f.val (z.1, z.2 + s)))) := by
                rw [← integral_neg]
              _ = ∫ s : ℝ, (-(κ s * (∫ z : Space n × ℝ, Q.indicator w z *
                    Equation.LocalEnergy.Weak.testTimeDerivative f.val (z.1, z.2 + s))) +
                  κ s * (∫ z : Space n × ℝ, inner ℝ (Q.indicator A z)
                    (Equation.LocalEnergy.Weak.testSpatialGradient f.val (z.1, z.2 + s)))) :=
                (integral_add hri'.neg hgi').symm
          _ = ∫ s : ℝ, κ s * R s := by
            apply integral_congr_ae
            filter_upwards [] with s
            dsimp only [R]
            ring

  have htargetGlobal :
      (∫ z in Qh, DQ z * f.val z + inner ℝ (AQ z)
        (Equation.LocalEnergy.Weak.testSpatialGradient f.val z)) =
      ∫ z, DQ z * f.val z + inner ℝ (AQ z)
        (Equation.LocalEnergy.Weak.testSpatialGradient f.val z) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    have hn : z ∉ tsupport f.val := fun hs => hz (f.property.2.2 hs)
    have hfz : f.val z = 0 := image_eq_zero_of_notMem_tsupport hn
    have hfd := fderiv_of_notMem_tsupport ℝ hn
    have hg : Equation.LocalEnergy.Weak.testSpatialGradient f.val z = 0 := by
      apply PiLp.ext
      intro i
      change fderiv ℝ f.val z (FunctionSpaces.Internal.basisVec i, 0) = 0
      rw [hfd, zero_apply]
    simp [hfz, hg]

  have hnonpos : ∫ s : ℝ, κ s * R s ≤ 0 := integral_nonpos_of_ae hRnonposKernel
  calc
    (∫ z in Qh, DQ z * f.val z + inner ℝ (AQ z)
      (Equation.LocalEnergy.Weak.testSpatialGradient f.val z)) = ∫ s : ℝ, κ s * R s :=
        htargetGlobal.trans hglobalConvolution
    _ ≤ 0 := hnonpos

end PParabolic.Equation.LocalEnergy.Weak

end
