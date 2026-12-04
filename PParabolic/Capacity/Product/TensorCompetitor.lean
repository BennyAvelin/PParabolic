/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.Cutoff.ClockInterval
public import PParabolic.Analysis.Cutoff.SpatialDilation
public import PParabolic.Elliptic.Capacity.SmoothTestEnergy
public import PParabolic.Equation.Weak.Trace.ProductTest
import PParabolic.Elliptic.Capacity.LocalizedTests
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Smooth tensor competitors with separated spatial and time costs. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set MeasureTheory
open Filter
open scoped ENNReal ContDiff Topology

noncomputable section

namespace PParabolic.Capacity.Internal

private theorem tensor_time_lintegral_bound (p : PParabolic.Exponent)
    (S C : ℝ)
    (hηsmooth : ContDiff ℝ (⊤ : ℕ∞) (PParabolic.Analysis.Internal.clockIntervalCutoff S))
    (hηcompact : HasCompactSupport (PParabolic.Analysis.Internal.clockIntervalCutoff S))
    (hηcost : (∫ t in Ioi (0 : ℝ),
        |PParabolic.Analysis.Internal.clockIntervalCutoff S t| ^ p.val ∂volume) ≤ C * S) :
    (∫⁻ t in Ioi (0 : ℝ),
      ENNReal.ofReal |PParabolic.Analysis.Internal.clockIntervalCutoff S t| ^ p.val ∂volume) ≤
        ENNReal.ofReal (C * S) := by
  let f : ℝ → ℝ := fun t => |PParabolic.Analysis.Internal.clockIntervalCutoff S t| ^ p.val
  have hfcont : Continuous f := by
    dsimp [f]
    exact (_root_.continuous_abs.comp hηsmooth.continuous).rpow_const
      (fun _ => Or.inr p.pos.le)
  have hfcompact : HasCompactSupport f := by
    dsimp [f]
    have hzero : (0 : ℝ) ^ p.val = 0 := Real.zero_rpow (ne_of_gt p.pos)
    exact (hηcompact.comp_left (g := fun y : ℝ => |y|) abs_zero).comp_left
      (g := fun y : ℝ => y ^ p.val) hzero
  have hfint : Integrable f (volume.restrict (Ioi (0 : ℝ))) :=
    (hfcont.integrable_of_hasCompactSupport hfcompact).mono_measure Measure.restrict_le_self
  have hfnonneg : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] f :=
    Eventually.of_forall fun t => Real.rpow_nonneg (abs_nonneg _) _
  have hconvert := ofReal_integral_eq_lintegral_ofReal hfint hfnonneg
  have hpoint : (fun t => ENNReal.ofReal |PParabolic.Analysis.Internal.clockIntervalCutoff S t| ^ p.val) =
      (fun t => ENNReal.ofReal (f t)) := by
    funext t
    dsimp [f]
    exact ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) p.pos.le
  calc
    (∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal |PParabolic.Analysis.Internal.clockIntervalCutoff S t| ^ p.val ∂volume) =
        ENNReal.ofReal (∫ t in Ioi (0 : ℝ), f t ∂volume) := by
          change (∫⁻ t, (fun t => ENNReal.ofReal
            |PParabolic.Analysis.Internal.clockIntervalCutoff S t| ^ p.val) t ∂volume.restrict (Ioi (0 : ℝ))) = _
          rw [hpoint]
          exact hconvert.symm
    _ ≤ ENNReal.ofReal (C * S) := ENNReal.ofReal_le_ofReal (by simpa [f] using hηcost)

private theorem tensor_spatial_cost {n : ℕ} (p : PParabolic.Exponent)
    (g : PParabolic.Space n → ℝ) (η : ℝ → ℝ) (R : ℝ)
    (hg : ContDiff ℝ (∞ : ℕ∞ω) g) (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (A B : ℝ) (hAnonneg : 0 ≤ A)
    (hG : (∫⁻ x, ENNReal.ofReal
        ‖PParabolic.FunctionSpaces.smoothSpatialGradient g x‖ ^ p.val ∂volume) ≤
      ENNReal.ofReal A)
    (hT : (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal |η t| ^ p.val ∂volume) ≤
      ENNReal.ofReal B) :
    (∫⁻ z in PParabolic.euclideanBall R ×ˢ Ioi (0 : ℝ),
      ENNReal.ofReal ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
        (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest g η) z‖ ^ p.val
        ∂volume) ≤ ENNReal.ofReal (A * B) := by
  let X : PParabolic.Space n → ℝ≥0∞ := fun x =>
    ENNReal.ofReal ‖PParabolic.FunctionSpaces.smoothSpatialGradient g x‖ ^ p.val
  let T : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal |η t| ^ p.val
  let F : PParabolic.Space n × ℝ → ℝ≥0∞ := fun z =>
    ENNReal.ofReal ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
      (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest g η) z‖ ^ p.val
  have hgradcont : Continuous (PParabolic.FunctionSpaces.smoothSpatialGradient g) :=
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient
      (hg.of_le (by norm_num))
  have hηcont : Continuous η := hη.continuous
  have hXmeas : Measurable X := by
    dsimp [X]
    fun_prop
  have hTmeas : Measurable T := by
    dsimp [T]
    fun_prop
  have hfactor (x : PParabolic.Space n) (t : ℝ) :
      F (x, t) = X x * T t := by
    have hgrad :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest_spatialGradient
        hg hη (x, t)
    dsimp [F, X, T]
    rw [hgrad, norm_smul, Real.norm_eq_abs]
    calc
      ENNReal.ofReal (|η t| *
          ‖PParabolic.FunctionSpaces.smoothSpatialGradient g x‖) ^ p.val =
        ENNReal.ofReal ((|η t| *
          ‖PParabolic.FunctionSpaces.smoothSpatialGradient g x‖) ^ p.val) :=
            ENNReal.ofReal_rpow_of_nonneg
              (mul_nonneg (abs_nonneg _) (norm_nonneg _)) p.pos.le
      _ = ENNReal.ofReal (|η t| ^ p.val *
          ‖PParabolic.FunctionSpaces.smoothSpatialGradient g x‖ ^ p.val) := by
            rw [Real.mul_rpow (abs_nonneg _) (norm_nonneg _)]
      _ = ENNReal.ofReal (|η t| ^ p.val) *
          ENNReal.ofReal (‖PParabolic.FunctionSpaces.smoothSpatialGradient g x‖ ^ p.val) :=
            ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _)
      _ = X x * T t := by
            rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) p.pos.le,
              ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) p.pos.le]
            dsimp [X, T]
            ac_rfl
  have hproduct :
      (∫⁻ z in PParabolic.euclideanBall R ×ˢ Ioi (0 : ℝ), F z ∂volume) =
        (∫⁻ x in PParabolic.euclideanBall R, X x ∂volume) *
          ∫⁻ t in Ioi (0 : ℝ), T t ∂volume := by
    change (∫⁻ z in PParabolic.euclideanBall R ×ˢ Ioi (0 : ℝ),
      F z ∂(volume.prod volume)) = _
    rw [← Measure.prod_restrict]
    have hfun : F = fun z => X z.1 * T z.2 := by
      funext z
      exact hfactor z.1 z.2
    rw [hfun]
    exact MeasureTheory.lintegral_prod_mul
      (μ := volume.restrict (PParabolic.euclideanBall R))
      (ν := volume.restrict (Ioi (0 : ℝ)))
      (f := X) (g := T) hXmeas.aemeasurable hTmeas.aemeasurable
  have hXball :
      (∫⁻ x in PParabolic.euclideanBall R, X x ∂volume) ≤
        ∫⁻ x, X x ∂volume := setLIntegral_le_lintegral _ _
  have hXbound :
      (∫⁻ x in PParabolic.euclideanBall R, X x ∂volume) ≤ ENNReal.ofReal A :=
    hXball.trans hG
  calc
    (∫⁻ z in PParabolic.euclideanBall R ×ˢ Ioi (0 : ℝ), F z ∂volume) =
        (∫⁻ x in PParabolic.euclideanBall R, X x ∂volume) *
          ∫⁻ t in Ioi (0 : ℝ), T t ∂volume := hproduct
    _ ≤ ENNReal.ofReal A * ENNReal.ofReal B :=
      mul_le_mul hXbound hT (by positivity) (by positivity)
    _ = ENNReal.ofReal (A * B) := (ENNReal.ofReal_mul hAnonneg).symm

/-- Select the owned thresholded
spatial factor and clock-scale temporal cutoff once, and use their tensor as
the smooth compactly supported competitor on the normalized continuation. -/
theorem exists_stationary_variational_tensor {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (hpn : p.val < (n : ℝ)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (r : ℝ), 0 < r → ∀ (H : Set (PParabolic.Space n)), IsCompact H →
        H ⊆ {x | PParabolic.spatialLength x ≤ r} →
        ∀ (R : ℝ), 2 * r < R → ∀ (S : ℝ), 0 < S →
        ∀ (f : {u : PParabolic.Space n → ℝ //
          ContDiff ℝ (∞ : ℕ∞ω) u ∧ HasCompactSupport u ∧
            tsupport u ⊆ Set.univ ∧ ∀ x ∈ H, 1 ≤ u x}),
          let v : PParabolic.Space n → ℝ :=
            PParabolic.Analysis.Internal.scaledBallCutoff (n := n) r * f.val
          let g : PParabolic.Space n → ℝ := fun x =>
            Real.smoothTransition (2 * v x - 1)
          let η : ℝ → ℝ := PParabolic.Analysis.Internal.clockIntervalCutoff S
          let V : PParabolic.Space n × ℝ → ℝ :=
            PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest g η
          ContDiff ℝ (∞ : ℕ∞ω) V ∧
            HasCompactSupport V ∧
            tsupport V ⊆ PParabolic.euclideanBall R ×ˢ (Set.univ : Set ℝ) ∧
            (∀ z, 0 ≤ V z) ∧
            (∀ x ∈ H, ∀ t ∈ Set.Icc S (3 * S), 1 ≤ V (x, t)) ∧
            ContDiff ℝ (∞ : ℕ∞ω) g ∧
            HasCompactSupport g ∧
            tsupport g ⊆ PParabolic.euclideanBall (2 * r) ∧
            (∀ x ∈ H, g x = 1) ∧
            (∀ x, g x ∈ Set.Icc 0 1) ∧
            PParabolic.GeneralReference.smoothSpatialEnergy p g ≤
              C * PParabolic.GeneralReference.smoothSpatialEnergy p f.val ∧
            (∫ x, |g x| ^ p.conjugate ∂volume) ≤
              C * r ^ p.val * PParabolic.GeneralReference.smoothSpatialEnergy p f.val ∧
            ContDiff ℝ (⊤ : ℕ∞) η ∧
            HasCompactSupport η ∧
            tsupport η ⊆ Set.Icc (S / 2) (4 * S) ∧
            (∀ t, η t ∈ Set.Icc 0 1) ∧
            (∀ t ∈ Set.Icc S (3 * S), η t = 1) ∧
            (∫ t in Ioi (0 : ℝ), |η t| ^ p.val ∂volume) ≤ C * S ∧
            eLpNorm (deriv η) (ENNReal.ofReal (p.conjugate))
              (volume.restrict (Ioi (0 : ℝ))) ≤
              ENNReal.ofReal (C * S ^ (1 / p.conjugate - 1)) ∧
            (∫⁻ z in PParabolic.euclideanBall R ×ˢ Ioi (0 : ℝ),
              ENNReal.ofReal ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient V z‖ ^
                p.val ∂volume) ≤
              ENNReal.ofReal (C * S *
                PParabolic.GeneralReference.smoothSpatialEnergy p f.val) := by
  obtain ⟨Csp, hCsp, hthreshold⟩ :=
    PParabolic.GeneralReference.exists_thresholded_elliptic_capacity_test hn p hp hpn
  obtain ⟨Ctm, hCtm, htime⟩ :=
    PParabolic.Analysis.Internal.exists_clock_interval_cutoff_bounds p.val hp
  let C : ℝ := (Csp + 1) * (Ctm + 1)
  have hC : 0 < C := by
    dsimp [C]
    positivity
  have hCspC : Csp ≤ C := by
    dsimp [C]
    nlinarith
  have hCtmC : Ctm ≤ C := by
    dsimp [C]
    nlinarith
  have hCproduct : Csp * Ctm ≤ C := by
    dsimp [C]
    nlinarith
  refine ⟨C, hC, ?_⟩
  intro r hr H hH hHr R hR S hS f
  dsimp only
  let v : PParabolic.Space n → ℝ :=
    PParabolic.Analysis.Internal.scaledBallCutoff (n := n) r * f.val
  let g : PParabolic.Space n → ℝ := fun x => Real.smoothTransition (2 * v x - 1)
  let η : ℝ → ℝ := PParabolic.Analysis.Internal.clockIntervalCutoff S
  let V : PParabolic.Space n × ℝ → ℝ :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest g η
  obtain ⟨hgsm, hgcompact, hgsupport, hgone, hgrange, hgenergy, hgLp⟩ :=
    hthreshold r hr H hH hHr f
  obtain ⟨hηsm, hηrange, hηsupport, hηcompact, hηone, hηcost, hηderiv⟩ := htime S hS
  have hgsm' : ContDiff ℝ (∞ : ℕ∞ω) g := by simpa only [g] using hgsm
  have hgone' : ∀ x ∈ H, g x = 1 := by simpa only [g] using hgone
  have hηsm' : ContDiff ℝ (⊤ : ℕ∞) η := by simpa only [η] using hηsm
  have hηone' : ∀ t ∈ Set.Icc S (3 * S), η t = 1 := by
    simpa only [η] using hηone
  have hVsm : ContDiff ℝ (∞ : ℕ∞ω) V := by
    change ContDiff ℝ (∞ : ℕ∞ω)
      (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest g η)
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.contDiff_productTest
      hgsm' hηsm'
  have hVcompact : HasCompactSupport V := by
    change HasCompactSupport
      (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest g η)
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.hasCompactSupport_productTest
      hgcompact hηcompact
  have hVsupport : tsupport V ⊆
      PParabolic.euclideanBall R ×ˢ (Set.univ : Set ℝ) := by
    change tsupport
      (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest g η) ⊆ _
    calc
      _ ⊆ tsupport g ×ˢ tsupport η :=
        PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.tsupport_productTest
      _ ⊆ PParabolic.euclideanBall (2 * r) ×ˢ (Set.univ : Set ℝ) :=
        Set.prod_mono hgsupport (Set.subset_univ _)
      _ ⊆ PParabolic.euclideanBall R ×ˢ (Set.univ : Set ℝ) := by
        apply Set.prod_mono
        · intro x hx
          change PParabolic.spatialLength x < 2 * r at hx
          change PParabolic.spatialLength x < R
          exact lt_trans hx (by linarith)
        · exact Set.Subset.rfl
  have hVnonneg : ∀ z, 0 ≤ V z := by
    intro z
    change 0 ≤ g z.1 * η z.2
    exact mul_nonneg (hgrange z.1).1 (hηrange z.2).1
  have hVone : ∀ x ∈ H, ∀ t ∈ Set.Icc S (3 * S), 1 ≤ V (x, t) := by
    intro x hx t ht
    change 1 ≤ g x * η t
    rw [hgone' x hx, hηone' t ht]
    norm_num
  have henergyG := PParabolic.GeneralReference.smooth_spatial_energy_lt_top_and_of_real_eq
    p g hgsm' hgcompact
  have hEnergyNonneg :
      0 ≤ PParabolic.GeneralReference.smoothSpatialEnergy p f.val := by
    change 0 ≤ (PParabolic.GeneralReference.smoothSpatialEnergyENNReal p f.val).toReal
    exact ENNReal.toReal_nonneg
  have henergyGBound :
      (∫⁻ x, ENNReal.ofReal
        ‖PParabolic.FunctionSpaces.smoothSpatialGradient g x‖ ^ p.val ∂volume) ≤
        ENNReal.ofReal (Csp *
          PParabolic.GeneralReference.smoothSpatialEnergy p f.val) := by
    change PParabolic.GeneralReference.smoothSpatialEnergyENNReal p g ≤ _
    rw [← henergyG.2.2]
    exact ENNReal.ofReal_le_ofReal hgenergy
  have htimeExtended := tensor_time_lintegral_bound p S Ctm
    hηsm' hηcompact hηcost
  have hAbase : 0 ≤ Csp *
      PParabolic.GeneralReference.smoothSpatialEnergy p f.val :=
    mul_nonneg hCsp.le hEnergyNonneg
  have hcostBase := tensor_spatial_cost p g η R hgsm' hηsm'
    (Csp * PParabolic.GeneralReference.smoothSpatialEnergy p f.val)
    (Ctm * S) hAbase henergyGBound htimeExtended
  have henergyGFinal :
      PParabolic.GeneralReference.smoothSpatialEnergy p g ≤
        C * PParabolic.GeneralReference.smoothSpatialEnergy p f.val := by
    exact le_trans hgenergy (mul_le_mul_of_nonneg_right hCspC hEnergyNonneg)
  have hLpGFinal :
      (∫ x, |g x| ^ p.conjugate ∂volume) ≤
        C * r ^ p.val * PParabolic.GeneralReference.smoothSpatialEnergy p f.val := by
    have hCoeff : Csp * r ^ p.val ≤ C * r ^ p.val :=
      mul_le_mul_of_nonneg_right hCspC (Real.rpow_nonneg hr.le _)
    have hBound : Csp * r ^ p.val *
        PParabolic.GeneralReference.smoothSpatialEnergy p f.val ≤
          C * r ^ p.val * PParabolic.GeneralReference.smoothSpatialEnergy p f.val := by
      calc
        Csp * r ^ p.val *
            PParabolic.GeneralReference.smoothSpatialEnergy p f.val =
          (Csp * r ^ p.val) *
            PParabolic.GeneralReference.smoothSpatialEnergy p f.val := by ring
        _ ≤ (C * r ^ p.val) *
            PParabolic.GeneralReference.smoothSpatialEnergy p f.val :=
          mul_le_mul_of_nonneg_right hCoeff hEnergyNonneg
        _ = C * r ^ p.val *
            PParabolic.GeneralReference.smoothSpatialEnergy p f.val := by ring
    exact le_trans hgLp hBound
  have hηcostFinal :
      (∫ t in Ioi (0 : ℝ), |η t| ^ p.val ∂volume) ≤ C * S := by
    exact le_trans hηcost (mul_le_mul_of_nonneg_right hCtmC hS.le)
  have hηderivFinal :
      eLpNorm (deriv η) (ENNReal.ofReal (p.conjugate))
          (volume.restrict (Ioi (0 : ℝ))) ≤
        ENNReal.ofReal (C * S ^ (1 / p.conjugate - 1)) := by
    have hηderiv' :
        eLpNorm (deriv η) (ENNReal.ofReal (p.val / (p.val - 1)))
            (volume.restrict (Ioi (0 : ℝ))) ≤
          ENNReal.ofReal (Ctm * S ^ (1 / (p.val / (p.val - 1)) - 1)) := by
      exact hηderiv
    have hq : p.conjugate = p.val / (p.val - 1) := rfl
    rw [hq]
    calc
      eLpNorm (deriv η) (ENNReal.ofReal (p.val / (p.val - 1)))
          (volume.restrict (Ioi (0 : ℝ))) ≤
        ENNReal.ofReal (Ctm * S ^ (1 / (p.val / (p.val - 1)) - 1)) := hηderiv'
      _ ≤ ENNReal.ofReal (C * S ^ (1 / (p.val / (p.val - 1)) - 1)) := by
        apply ENNReal.ofReal_le_ofReal
        exact mul_le_mul_of_nonneg_right hCtmC
          (Real.rpow_nonneg hS.le _)
  have hcostFinal :
      (∫⁻ z in PParabolic.euclideanBall R ×ˢ Ioi (0 : ℝ),
        ENNReal.ofReal ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient V z‖ ^
          p.val ∂volume) ≤
        ENNReal.ofReal (C * S *
          PParabolic.GeneralReference.smoothSpatialEnergy p f.val) := by
    have hprod : Csp * PParabolic.GeneralReference.smoothSpatialEnergy p f.val *
        (Ctm * S) ≤ C * S *
          PParabolic.GeneralReference.smoothSpatialEnergy p f.val := by
      have hbase : 0 ≤ S * PParabolic.GeneralReference.smoothSpatialEnergy p f.val :=
        mul_nonneg hS.le hEnergyNonneg
      calc
        Csp * PParabolic.GeneralReference.smoothSpatialEnergy p f.val * (Ctm * S) =
            (Csp * Ctm) *
              (S * PParabolic.GeneralReference.smoothSpatialEnergy p f.val) := by ring
        _ ≤ C * (S * PParabolic.GeneralReference.smoothSpatialEnergy p f.val) :=
          mul_le_mul_of_nonneg_right hCproduct hbase
        _ = C * S * PParabolic.GeneralReference.smoothSpatialEnergy p f.val := by ring
    change (∫⁻ z in PParabolic.euclideanBall R ×ˢ Ioi (0 : ℝ),
      ENNReal.ofReal ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
        (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest g η) z‖ ^ p.val
        ∂volume) ≤ _
    calc
      _ ≤ ENNReal.ofReal
          (Csp * PParabolic.GeneralReference.smoothSpatialEnergy p f.val * (Ctm * S)) :=
        hcostBase
      _ ≤ ENNReal.ofReal
          (C * S * PParabolic.GeneralReference.smoothSpatialEnergy p f.val) :=
        ENNReal.ofReal_le_ofReal hprod
  exact ⟨hVsm, hVcompact, hVsupport, hVnonneg, hVone,
    hgsm', hgcompact, hgsupport, hgone, hgrange,
    henergyGFinal, hLpGFinal,
    hηsm', hηcompact, hηsupport, hηrange, hηone,
    hηcostFinal, hηderivFinal, hcostFinal⟩

end PParabolic.Capacity.Internal

end
