/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.Cutoff.SpatialDilation
public import PParabolic.Elliptic.Capacity.SmoothTestEnergy
import PParabolic.FunctionSpaces.Sobolev.Multiplier.SmoothSobolevMultiplier
import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.Balls
import PParabolic.Regularity.Power.PowerFamily
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Localized smooth tests and thresholded competitors for elliptic capacity. -/

public section



set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace PParabolic.GeneralReference

namespace LocalizedEllipticCapacityTest

private theorem smooth_spatial_gradient_mul {n : ℕ}
    {f g : PParabolic.Space n → ℝ}
    (hf : ContDiff ℝ (∞ : ℕ∞ω) f) (hg : ContDiff ℝ (∞ : ℕ∞ω) g)
    (x : PParabolic.Space n) :
    PParabolic.FunctionSpaces.smoothSpatialGradient (f * g) x =
      f x • PParabolic.FunctionSpaces.smoothSpatialGradient g x +
        g x • PParabolic.FunctionSpaces.smoothSpatialGradient f x := by
  apply PiLp.ext
  intro i
  simp only [PParabolic.FunctionSpaces.smoothSpatialGradient,
    PParabolic.HilbertVec.ofVec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [fderiv_mul (hf.differentiable (by simp)).differentiableAt
    (hg.differentiable (by simp)).differentiableAt]
  rfl

private theorem spatial_energy_eq_lp_norm_rpow {n : ℕ}
    (p : PParabolic.Exponent) (f : PParabolic.Space n → ℝ)
    (hf : ContDiff ℝ (∞ : ℕ∞ω) f) (hfc : HasCompactSupport f) :
    PParabolic.GeneralReference.smoothSpatialEnergy p f =
      lpNorm (PParabolic.FunctionSpaces.smoothSpatialGradient f) p.q volume ^ p.val := by
  have hgrad : MemLp (PParabolic.FunctionSpaces.smoothSpatialGradient f) p.q volume := by
    simpa only [Measure.restrict_univ] using
      PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p
        (D := Set.univ) hf hfc
  have hlin :
      (∫⁻ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient f x‖ₑ ^ p.val ∂volume) =
        eLpNorm' (PParabolic.FunctionSpaces.smoothSpatialGradient f) p.val volume ^ p.val :=
    lintegral_rpow_enorm_eq_rpow_eLpNorm' p.pos
  have henergy :
      PParabolic.GeneralReference.smoothSpatialEnergyENNReal p f =
        eLpNorm (PParabolic.FunctionSpaces.smoothSpatialGradient f) p.q volume ^ p.val := by
    change
      (∫⁻ x, ENNReal.ofReal
        ‖PParabolic.FunctionSpaces.smoothSpatialGradient f x‖ ^ p.val ∂volume) = _
    calc
      _ = ∫⁻ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient f x‖ₑ ^ p.val ∂volume := by
        congr 1
        funext x
        simp
      _ = eLpNorm' (PParabolic.FunctionSpaces.smoothSpatialGradient f) p.val volume ^ p.val := hlin
      _ = eLpNorm (PParabolic.FunctionSpaces.smoothSpatialGradient f) p.q volume ^ p.val := by
        congr 1
        rw [← p.q_toReal]
        exact (eLpNorm_eq_eLpNorm' p.q_ne_zero p.q_lt_top.ne).symm
  change (PParabolic.GeneralReference.smoothSpatialEnergyENNReal p f).toReal = _
  rw [henergy, ← ENNReal.toReal_rpow, toReal_eLpNorm hgrad.aestronglyMeasurable]

private theorem lp_norm_rpow_eq_integral_abs {n : ℕ}
    (p : PParabolic.Exponent) (f : PParabolic.Space n → ℝ)
    (hf : AEStronglyMeasurable f volume) :
    lpNorm f p.q volume ^ p.val = ∫ x, |f x| ^ p.val ∂volume := by
  rw [lpNorm_eq_integral_norm_rpow_toReal p.q_ne_zero p.q_lt_top.ne hf, p.q_toReal]
  have hnonneg : 0 ≤ ∫ x, ‖f x‖ ^ p.val ∂volume :=
    integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
  rw [← Real.rpow_mul hnonneg (p.val⁻¹) p.val,
    inv_mul_cancel₀ (ne_of_gt p.pos), Real.rpow_one]
  simp only [Real.norm_eq_abs]

end LocalizedEllipticCapacityTest

open LocalizedEllipticCapacityTest

/-- The fixed scaled cutoff localizes each whole-space homogeneous elliptic-capacity
test to the ball containing the compact set, with one uniform energy and value
bound. The same localized test is used in both estimates. -/
theorem exists_localized_elliptic_capacity_test {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (hpn : p.val < (n : ℝ)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (r : ℝ), 0 < r → ∀ (H : Set (PParabolic.Space n)), IsCompact H →
        H ⊆ {x | PParabolic.spatialLength x ≤ r} →
        ∀ (f : {g : PParabolic.Space n → ℝ //
          ContDiff ℝ (∞ : ℕ∞ω) g ∧ HasCompactSupport g ∧
          tsupport g ⊆ Set.univ ∧ ∀ x ∈ H, 1 ≤ g x}),
          let v : PParabolic.Space n → ℝ :=
            PParabolic.Analysis.Internal.scaledBallCutoff (n := n) r * f.val
          ContDiff ℝ (∞ : ℕ∞ω) v ∧
            HasCompactSupport v ∧
            tsupport v ⊆ PParabolic.euclideanBall (n := n) (2 * r) ∧
            (∀ x, PParabolic.spatialLength x ≤ r → v x = f.val x) ∧
            PParabolic.GeneralReference.smoothSpatialEnergy p v ≤
              C * PParabolic.GeneralReference.smoothSpatialEnergy p f.val ∧
            (∫ x, |v x| ^ p.val ∂volume) ≤
              C * r ^ p.val * PParabolic.GeneralReference.smoothSpatialEnergy p f.val := by
  obtain ⟨Clp, hClp, hSob⟩ :=
    PParabolic.FunctionSpaces.Internal.exists_lp_norm_le_radius_mul_gradient_norm hn p hp hpn
  obtain ⟨Cχ, hCχ, hCut⟩ :=
    PParabolic.Analysis.Internal.scaled_ball_cutoff_spec (n := n)
  let L : ℝ := Clp
  let D : ℝ := 1 + Cχ * L
  let C : ℝ := max (D ^ p.val) (L ^ p.val)
  have hL : 0 < L := by
    dsimp [L]
    exact_mod_cast hClp
  have hLnonneg : 0 ≤ L := hL.le
  have hD : 0 < D := by
    dsimp [D]
    positivity
  have hDnonneg : 0 ≤ D := hD.le
  have hC : 0 < C := by
    dsimp [C]
    exact (Real.rpow_pos_of_pos hD p.val).trans_le (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro r hr H hH hHr f
  let χ : PParabolic.Space n → ℝ :=
    PParabolic.Analysis.Internal.scaledBallCutoff (n := n) r
  let B : Set (PParabolic.Space n) := PParabolic.euclideanBall (2 * r)
  let v : PParabolic.Space n → ℝ := χ * f.val
  obtain ⟨hχsmooth, hχcompact, hχsupport, hχ01, hχone, hχgrad, hχgradBound⟩ := hCut r hr
  have hχsmooth' : ContDiff ℝ (∞ : ℕ∞ω) χ := by
    simpa only [χ] using hχsmooth
  have hχcontinuous : Continuous χ := hχsmooth'.continuous
  have hf : ContDiff ℝ (∞ : ℕ∞ω) f.val := f.property.1
  have hfc : HasCompactSupport f.val := f.property.2.1
  have hfcontinuous : Continuous f.val := hf.continuous
  have hvsmooth : ContDiff ℝ (∞ : ℕ∞ω) v := by
    dsimp [v]
    exact hχsmooth'.mul hf
  have hvcompact : HasCompactSupport v := by
    dsimp [v]
    exact hχcompact.mul_right
  have hvsupport : tsupport v ⊆ B := by
    dsimp [v, B]
    exact (tsupport_mul_subset_left).trans hχsupport
  have hv_eq : ∀ x, PParabolic.spatialLength x ≤ r → v x = f.val x := by
    intro x hx
    dsimp [v, χ]
    rw [hχone x hx, one_mul]
  have hχgradcont : Continuous
      (PParabolic.FunctionSpaces.smoothSpatialGradient χ) :=
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient
      (hχsmooth'.of_le (by norm_num))
  have hfgradcont : Continuous
      (PParabolic.FunctionSpaces.smoothSpatialGradient f.val) :=
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient
      (hf.of_le (by norm_num))
  have hvgradcont : Continuous
      (PParabolic.FunctionSpaces.smoothSpatialGradient v) :=
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient
      (hvsmooth.of_le (by norm_num))
  let gradf := PParabolic.FunctionSpaces.smoothSpatialGradient f.val
  let gradχ := PParabolic.FunctionSpaces.smoothSpatialGradient χ
  let gradv := PParabolic.FunctionSpaces.smoothSpatialGradient v
  let first : PParabolic.Space n → PParabolic.HilbertVec n := fun x => χ x • gradf x
  let cross : PParabolic.Space n → PParabolic.HilbertVec n := fun x => f.val x • gradχ x
  have hgradFormula : gradv = first + cross := by
    funext x
    dsimp [gradv, first, cross, gradf, gradχ, v]
    exact smooth_spatial_gradient_mul hχsmooth' hf x
  have hgradfMem : MemLp gradf p.q volume := by
    simpa only [gradf, Measure.restrict_univ] using
      PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p
        (D := Set.univ) hf hfc
  have hgradvMem : MemLp gradv p.q volume := by
    simpa only [gradv, Measure.restrict_univ] using
      PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p
        (D := Set.univ) hvsmooth hvcompact
  have hχbound (x : PParabolic.Space n) : ‖χ x‖ ≤ 1 := by
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [(hχ01 x).1], (hχ01 x).2⟩
  have hfirstBound : eLpNorm first p.q volume ≤ eLpNorm gradf p.q volume := by
    calc
      eLpNorm first p.q volume ≤
          (1 : ℝ≥0) • eLpNorm gradf p.q volume :=
        eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
          (Filter.Eventually.of_forall fun x => by
            calc
              ‖first x‖₊ ≤ ‖χ x‖₊ * ‖gradf x‖₊ := by
                simpa [first] using nnnorm_smul_le (χ x) (gradf x)
              _ ≤ 1 * ‖gradf x‖₊ := by
                exact mul_le_mul_of_nonneg_right
                  (by exact_mod_cast hχbound x) (by positivity))
          p.q
      _ = eLpNorm gradf p.q volume := by simp
  have hfirstAesm : AEStronglyMeasurable first volume := by
    exact (hχcontinuous.smul hfgradcont).aestronglyMeasurable
  have hfirstMem : MemLp first p.q volume := by
    refine ⟨hfirstAesm, ?_⟩
    exact lt_of_le_of_lt hfirstBound hgradfMem.eLpNorm_lt_top
  have hgradχBound (x : PParabolic.Space n) : ‖gradχ x‖ ≤ Cχ / r := by
    simpa [gradχ, χ] using hχgradBound x
  have hgradχTop : eLpNorm gradχ ∞ (volume.restrict B) ≤ ENNReal.ofReal (Cχ / r) := by
    rw [eLpNorm_exponent_top]
    apply eLpNormEssSup_le_of_ae_bound
    exact Eventually.of_forall hgradχBound
  have hcrossSupport : Function.support cross ⊆ B := by
    intro x hx
    by_contra hxB
    have hxχ : x ∉ tsupport χ := by
      intro hxχ
      exact hxB (hχsupport hxχ)
    have hxgrad : x ∉ tsupport gradχ := by
      intro hxgrad
      exact hxχ
        (PParabolic.Regularity.Internal.LocalEnergy.Power.tsupport_smoothSpatialGradient_subset
          χ hxgrad)
    have hgradZero : gradχ x = 0 :=
      image_eq_zero_of_notMem_tsupport hxgrad
    have hcrossZero : cross x = 0 := by
      simp [cross, hgradZero]
    exact hx hcrossZero
  have hcrossAesm : AEStronglyMeasurable cross volume := by
    exact (hfcontinuous.smul hχgradcont).aestronglyMeasurable
  have hcrossAesmB : AEStronglyMeasurable cross (volume.restrict B) :=
    hcrossAesm.restrict
  have hcrossBoundB :
      eLpNorm cross p.q (volume.restrict B) ≤
        eLpNorm f.val p.q (volume.restrict B) * eLpNorm gradχ ∞ (volume.restrict B) := by
    simpa [cross] using eLpNorm_le_eLpNorm_mul_eLpNorm_top
      (p := p.q) (f := f.val) (hf := hfcontinuous.aestronglyMeasurable.restrict)
      (g := gradχ) (b := fun a b => a • b) (c := 1)
      (Filter.Eventually.of_forall fun x => by
        simpa [mul_assoc] using nnnorm_smul_le (f.val x) (gradχ x))
  have hlocalENN :
      eLpNorm f.val p.q (volume.restrict B) ≤
        (Clp : ℝ≥0∞) * ENNReal.ofReal r * eLpNorm gradf p.q volume := by
    simpa only [B, PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero] using
      hSob r hr f.val hf hfc
  have hfMemB : MemLp f.val p.q (volume.restrict B) :=
    (hfcontinuous.memLp_of_hasCompactSupport hfc).restrict B
  have hLlocal : lpNorm f.val p.q (volume.restrict B) ≤
      L * r * lpNorm gradf p.q volume := by
    apply (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (mul_nonneg hLnonneg hr.le) lpNorm_nonneg)).mp
    calc
      ENNReal.ofReal (lpNorm f.val p.q (volume.restrict B)) =
          eLpNorm f.val p.q (volume.restrict B) := ofReal_lpNorm hfMemB
      _ ≤ (Clp : ℝ≥0∞) * ENNReal.ofReal r * eLpNorm gradf p.q volume := hlocalENN
      _ = ENNReal.ofReal (L * r * lpNorm gradf p.q volume) := by
        rw [← ofReal_lpNorm hgradfMem]
        rw [show (Clp : ℝ≥0∞) = ENNReal.ofReal L by simp [L]]
        rw [← ENNReal.ofReal_mul hLnonneg]
        rw [← ENNReal.ofReal_mul (mul_nonneg hLnonneg hr.le)]
  have hgradχNonneg : 0 ≤ Cχ / r := div_nonneg hCχ hr.le
  have hcrossBoundB' :
      eLpNorm cross p.q (volume.restrict B) ≤
        ENNReal.ofReal (Cχ / r * lpNorm f.val p.q (volume.restrict B)) := by
    calc
      eLpNorm cross p.q (volume.restrict B) ≤
          eLpNorm f.val p.q (volume.restrict B) * eLpNorm gradχ ∞ (volume.restrict B) :=
        hcrossBoundB
      _ ≤ eLpNorm f.val p.q (volume.restrict B) * ENNReal.ofReal (Cχ / r) :=
        mul_le_mul_of_nonneg_left hgradχTop (by positivity)
      _ = ENNReal.ofReal (Cχ / r * lpNorm f.val p.q (volume.restrict B)) := by
        rw [← ofReal_lpNorm hfMemB]
        simp [ENNReal.ofReal_mul, hgradχNonneg]
        rw [mul_comm]
  have hcrossMemB : MemLp cross p.q (volume.restrict B) := by
    refine ⟨hcrossAesmB, ?_⟩
    exact lt_of_le_of_lt hcrossBoundB' ENNReal.ofReal_lt_top
  have hcrossSupportNorm :
      eLpNorm cross p.q (volume.restrict B) = eLpNorm cross p.q volume :=
    eLpNorm_restrict_eq_of_support_subset hcrossSupport
  have hcrossMem : MemLp cross p.q volume := by
    refine ⟨hcrossAesm, ?_⟩
    rw [← hcrossSupportNorm]
    exact hcrossMemB.eLpNorm_lt_top
  have hcrossLpB : lpNorm cross p.q (volume.restrict B) ≤
      Cχ / r * lpNorm f.val p.q (volume.restrict B) := by
    apply (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg hgradχNonneg lpNorm_nonneg)).mp
    calc
      ENNReal.ofReal (lpNorm cross p.q (volume.restrict B)) =
          eLpNorm cross p.q (volume.restrict B) := ofReal_lpNorm hcrossMemB
      _ ≤ ENNReal.ofReal (Cχ / r * lpNorm f.val p.q (volume.restrict B)) := hcrossBoundB'
  have hcrossLp : lpNorm cross p.q volume = lpNorm cross p.q (volume.restrict B) := by
    rw [← toReal_eLpNorm hcrossAesm, ← toReal_eLpNorm hcrossAesmB,
      hcrossSupportNorm]
  have hfirstLp : lpNorm first p.q volume ≤ lpNorm gradf p.q volume := by
    rw [← toReal_eLpNorm hfirstAesm, ← toReal_eLpNorm hgradfMem.aestronglyMeasurable]
    exact ENNReal.toReal_mono hgradfMem.eLpNorm_ne_top hfirstBound
  have hpone : (1 : ℝ≥0∞) ≤ p.q := by
    let pN : ℝ≥0 := ⟨p.val, p.pos.le⟩
    have hpN : (1 : ℝ≥0) ≤ pN := by
      exact_mod_cast (show (1 : ℝ) ≤ p.val by linarith)
    have hpNq : (pN : ℝ≥0∞) = p.q := by
      calc
        (pN : ℝ≥0∞) = ENNReal.ofReal (pN : ℝ) :=
          (ENNReal.ofReal_eq_coe_nnreal pN.property).symm
        _ = ENNReal.ofReal p.val := by rfl
        _ = p.q := rfl
    rw [← hpNq]
    exact ENNReal.coe_le_coe.mpr hpN
  have hgradLp : lpNorm gradv p.q volume ≤
      D * lpNorm gradf p.q volume := by
    rw [hgradFormula]
    calc
      lpNorm (first + cross) p.q volume ≤
          lpNorm first p.q volume + lpNorm cross p.q volume :=
        lpNorm_add_le hfirstMem hpone
      _ ≤ lpNorm gradf p.q volume +
          (Cχ / r * lpNorm f.val p.q (volume.restrict B)) := by
        rw [hcrossLp]
        exact add_le_add hfirstLp hcrossLpB
      _ ≤ lpNorm gradf p.q volume +
          (Cχ / r * (L * r * lpNorm gradf p.q volume)) :=
        add_le_add le_rfl
          (mul_le_mul_of_nonneg_left hLlocal hgradχNonneg)
      _ = D * lpNorm gradf p.q volume := by
        dsimp [D, L]
        field_simp [hr.ne']
  have hLpV : lpNorm v p.q volume ≤ L * r * lpNorm gradf p.q volume := by
    have hvnorm : ∀ x, ‖v x‖ ≤ ‖f.val x‖ := by
      intro x
      dsimp [v, χ]
      have hχabs : |χ x| ≤ 1 := by
        simpa [Real.norm_eq_abs] using hχbound x
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) hχabs
    have hvLpRestricted :
        lpNorm v p.q (volume.restrict B) ≤ lpNorm f.val p.q (volume.restrict B) := by
      calc
        lpNorm v p.q (volume.restrict B) ≤
            lpNorm (fun x => ‖f.val x‖) p.q (volume.restrict B) :=
          lpNorm_mono_real hfMemB.norm (fun x => hvnorm x)
        _ = lpNorm f.val p.q (volume.restrict B) := by
          exact lpNorm_norm (hfMemB.aestronglyMeasurable) p.q
    have hvLpEq : lpNorm v p.q volume = lpNorm v p.q (volume.restrict B) := by
      have hvsup : Function.support v ⊆ B := (subset_tsupport v).trans hvsupport
      rw [← toReal_eLpNorm (hvsmooth.continuous.aestronglyMeasurable),
        ← toReal_eLpNorm (hvsmooth.continuous.aestronglyMeasurable.restrict),
        eLpNorm_restrict_eq_of_support_subset hvsup]
    exact hvLpEq ▸ hvLpRestricted.trans hLlocal
  have hEnergyF := spatial_energy_eq_lp_norm_rpow p f.val hf hfc
  have hEnergyV := spatial_energy_eq_lp_norm_rpow p v hvsmooth hvcompact
  have hEnergyNonneg :
      0 ≤ PParabolic.GeneralReference.smoothSpatialEnergy p f.val := by
    rw [hEnergyF]
    exact Real.rpow_nonneg lpNorm_nonneg _
  have hGradEstimate :
      PParabolic.GeneralReference.smoothSpatialEnergy p v ≤
        D ^ p.val * PParabolic.GeneralReference.smoothSpatialEnergy p f.val := by
    rw [hEnergyV, hEnergyF]
    calc
      lpNorm gradv p.q volume ^ p.val ≤
          (D * lpNorm gradf p.q volume) ^ p.val :=
        Real.rpow_le_rpow lpNorm_nonneg hgradLp p.pos.le
      _ = D ^ p.val * lpNorm gradf p.q volume ^ p.val := by
        rw [Real.mul_rpow hDnonneg lpNorm_nonneg]
  have hValueEstimate :
      (∫ x, |v x| ^ p.val ∂volume) ≤
        L ^ p.val * r ^ p.val *
          PParabolic.GeneralReference.smoothSpatialEnergy p f.val := by
    rw [← lp_norm_rpow_eq_integral_abs p v
      (hvsmooth.continuous.aestronglyMeasurable), hEnergyF]
    calc
      lpNorm v p.q volume ^ p.val ≤
          (L * r * lpNorm gradf p.q volume) ^ p.val :=
        Real.rpow_le_rpow lpNorm_nonneg hLpV p.pos.le
      _ = L ^ p.val * r ^ p.val * lpNorm gradf p.q volume ^ p.val := by
        rw [show L * r * lpNorm gradf p.q volume =
            (L * r) * lpNorm gradf p.q volume by ring,
          Real.mul_rpow (mul_nonneg hLnonneg hr.le) lpNorm_nonneg,
          Real.mul_rpow hLnonneg hr.le]
  have hEnergyFinal :
      PParabolic.GeneralReference.smoothSpatialEnergy p v ≤
        C * PParabolic.GeneralReference.smoothSpatialEnergy p f.val :=
    hGradEstimate.trans <| mul_le_mul_of_nonneg_right
      (le_max_left (D ^ p.val) (L ^ p.val)) hEnergyNonneg
  have hValueFinal :
      (∫ x, |v x| ^ p.val ∂volume) ≤
        C * r ^ p.val * PParabolic.GeneralReference.smoothSpatialEnergy p f.val := by
    calc
      _ ≤ L ^ p.val * r ^ p.val *
          PParabolic.GeneralReference.smoothSpatialEnergy p f.val := hValueEstimate
      _ = L ^ p.val * (r ^ p.val *
          PParabolic.GeneralReference.smoothSpatialEnergy p f.val) := by ring
      _ ≤ C * (r ^ p.val *
          PParabolic.GeneralReference.smoothSpatialEnergy p f.val) := by
        exact mul_le_mul_of_nonneg_right (le_max_right (D ^ p.val) (L ^ p.val))
          (mul_nonneg (Real.rpow_nonneg hr.le _) hEnergyNonneg)
      _ = C * r ^ p.val *
          PParabolic.GeneralReference.smoothSpatialEnergy p f.val := by
        ring
  dsimp [v, χ]
  exact ⟨hvsmooth, hvcompact, by simpa [B] using hvsupport, hv_eq,
    hEnergyFinal, hValueFinal⟩

namespace ThresholdedEllipticCapacityTest

private def thresholdScalar (t : ℝ) : ℝ := Real.smoothTransition (2 * t - 1)

private theorem threshold_scalar_smooth :
    ContDiff ℝ (∞ : ℕ∞ω) thresholdScalar := by
  unfold thresholdScalar
  exact Real.smoothTransition.contDiff.comp (by fun_prop)

private theorem threshold_scalar_range (t : ℝ) :
    0 ≤ thresholdScalar t ∧ thresholdScalar t ≤ 1 := by
  exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private theorem threshold_scalar_one {t : ℝ} (h : 1 ≤ t) :
    thresholdScalar t = 1 := by
  unfold thresholdScalar
  apply Real.smoothTransition.one_of_one_le
  linarith

private theorem threshold_scalar_zero_of_le_half {t : ℝ} (h : t ≤ 1 / 2) :
    thresholdScalar t = 0 := by
  unfold thresholdScalar
  apply Real.smoothTransition.zero_of_nonpos
  linarith

private theorem threshold_scalar_deriv_bounded :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t, |deriv thresholdScalar t| ≤ M := by
  have hderiv_zero (t : ℝ) (ht : t ∉ Set.Icc (1 / 2 : ℝ) 1) :
      deriv thresholdScalar t = 0 := by
    have hcases : t < 1 / 2 ∨ 1 < t := by
      simpa only [Set.mem_Icc, not_and_or, not_le] using ht
    rcases hcases with ht | ht
    · have hloc : thresholdScalar =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds ht] with y hy
        have hy' : y < (1 / 2 : ℝ) := by simpa using hy
        exact threshold_scalar_zero_of_le_half (t := y) hy'.le
      exact hloc.deriv_eq.trans (deriv_const t 0)
    · have hloc : thresholdScalar =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds ht] with y hy
        have hy' : (1 : ℝ) < y := by simpa using hy
        exact threshold_scalar_one (t := y) hy'.le
      exact hloc.deriv_eq.trans (deriv_const t 1)
  have hc : HasCompactSupport (deriv thresholdScalar) := by
    apply (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 1)).of_isClosed_subset
      isClosed_closure
    apply closure_minimal _ isClosed_Icc
    intro t ht
    by_contra hnot
    exact ht (hderiv_zero t hnot)
  obtain ⟨M, hM⟩ :=
    ((show ContDiff ℝ ∞ thresholdScalar from threshold_scalar_smooth).continuous_deriv
      (by norm_num)).norm.bddAbove_range_of_hasCompactSupport hc.norm
  have hM' (t : ℝ) : |deriv thresholdScalar t| ≤ M := by
    simpa only [Real.norm_eq_abs] using hM (Set.mem_range_self t)
  refine ⟨max M 0, le_max_right _ _, ?_⟩
  intro t
  exact (hM' t).trans (le_max_left _ _)

private theorem threshold_scalar_gradient {n : ℕ} {v : PParabolic.Space n → ℝ}
    (hv : ContDiff ℝ (∞ : ℕ∞ω) v) (x : PParabolic.Space n) :
    PParabolic.FunctionSpaces.smoothSpatialGradient (thresholdScalar ∘ v) x =
      deriv thresholdScalar (v x) • PParabolic.FunctionSpaces.smoothSpatialGradient v x := by
  apply PiLp.ext
  intro i
  simp only [PParabolic.FunctionSpaces.smoothSpatialGradient,
    PParabolic.HilbertVec.ofVec, PiLp.smul_apply, smul_eq_mul]
  have hcomp : fderiv ℝ (thresholdScalar ∘ v) x =
      (fderiv ℝ thresholdScalar (v x)).comp (fderiv ℝ v x) :=
    fderiv_comp x
      (threshold_scalar_smooth.differentiable (by simp) (v x))
      (hv.differentiable (by simp) x)
  rw [hcomp]
  have hscalar : fderiv ℝ thresholdScalar (v x) =
      (deriv thresholdScalar (v x)) • ContinuousLinearMap.id ℝ ℝ := by
    apply ContinuousLinearMap.ext
    intro y
    calc
      fderiv ℝ thresholdScalar (v x) y =
          fderiv ℝ thresholdScalar (v x) (y • (1 : ℝ)) := by simp
      _ = y • fderiv ℝ thresholdScalar (v x) 1 := map_smul _ _ _
      _ = deriv thresholdScalar (v x) * y := by
        change y * fderiv ℝ thresholdScalar (v x) 1 =
          fderiv ℝ thresholdScalar (v x) 1 * y
        ring
  rw [hscalar]
  simp [smul_eq_mul]

private theorem energy_eq_integral {n : ℕ} (p : PParabolic.Exponent)
    (f : PParabolic.Space n → ℝ) (hf : ContDiff ℝ (∞ : ℕ∞ω) f)
    (hfc : HasCompactSupport f) :
    PParabolic.GeneralReference.smoothSpatialEnergy p f =
      ∫ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient f x‖ ^ p.val := by
  let G := PParabolic.FunctionSpaces.smoothSpatialGradient f
  have hG : MemLp G p.q volume := by
    simpa only [G, Measure.restrict_univ] using
      PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p
        (D := Set.univ) hf hfc
  have hGcont : Continuous G :=
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient
      (hf.of_le (by norm_num))
  have hGcompact : HasCompactSupport G :=
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.hasCompactSupport_spatialGradient hfc
  have hnormcont : Continuous (fun x => ‖G x‖ ^ p.val) :=
    (Real.continuous_rpow_const p.pos.le).comp hGcont.norm
  have hnormcompact : HasCompactSupport (fun x => ‖G x‖ ^ p.val) := by
    have hz : (0 : ℝ) ^ p.val = 0 := Real.zero_rpow (ne_of_gt p.pos)
    have hnorm : HasCompactSupport (fun x => ‖G x‖) :=
      hGcompact.comp_left (g := fun z : PParabolic.HilbertVec n => ‖z‖)
        (norm_zero : ‖(0 : PParabolic.HilbertVec n)‖ = 0)
    exact hnorm.comp_left (g := fun z : ℝ => z ^ p.val) hz
  have hnormInt : Integrable (fun x => ‖G x‖ ^ p.val) volume :=
    hnormcont.integrable_of_hasCompactSupport hnormcompact
  have hnormNonneg : 0 ≤ᵐ[volume] fun x => ‖G x‖ ^ p.val :=
    Eventually.of_forall fun x => Real.rpow_nonneg (norm_nonneg _) _
  have hconvert := ofReal_integral_eq_lintegral_ofReal hnormInt hnormNonneg
  have hpoint :
      (fun x => ENNReal.ofReal ‖G x‖ ^ p.val) =
        (fun x => ENNReal.ofReal (‖G x‖ ^ p.val)) := by
    funext x
    exact ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (G x)) p.pos.le
  change (∫⁻ x, ENNReal.ofReal ‖G x‖ ^ p.val).toReal = _
  rw [hpoint, ← hconvert]
  exact ENNReal.toReal_ofReal (integral_nonneg_of_ae hnormNonneg)

end ThresholdedEllipticCapacityTest

open ThresholdedEllipticCapacityTest

/-- Threshold the fixed localized
competitor once, obtaining both costs for the same smooth compactly supported
test and charging only the original homogeneous energy. -/
theorem exists_thresholded_elliptic_capacity_test {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (hpn : p.val < (n : ℝ)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (r : ℝ), 0 < r → ∀ (H : Set (PParabolic.Space n)), IsCompact H →
        H ⊆ {x | PParabolic.spatialLength x ≤ r} →
        ∀ (f : {u : PParabolic.Space n → ℝ //
          ContDiff ℝ (∞ : ℕ∞ω) u ∧ HasCompactSupport u ∧
            tsupport u ⊆ Set.univ ∧ ∀ x ∈ H, 1 ≤ u x}),
          let v : PParabolic.Space n → ℝ :=
            PParabolic.Analysis.Internal.scaledBallCutoff (n := n) r * f.val
          let g : PParabolic.Space n → ℝ := fun x =>
            Real.smoothTransition (2 * v x - 1)
          ContDiff ℝ (∞ : ℕ∞ω) g ∧
            HasCompactSupport g ∧
            tsupport g ⊆ PParabolic.euclideanBall (n := n) (2 * r) ∧
            (∀ x ∈ H, g x = 1) ∧
            (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧
            PParabolic.GeneralReference.smoothSpatialEnergy p g ≤
              C * PParabolic.GeneralReference.smoothSpatialEnergy p f.val ∧
            (∫ x, |g x| ^ (p.val / (p.val - 1))) ≤
              C * r ^ p.val * PParabolic.GeneralReference.smoothSpatialEnergy p f.val := by
  obtain ⟨Cloc, hCloc, hloc⟩ :=
    PParabolic.GeneralReference.exists_localized_elliptic_capacity_test hn p hp hpn
  obtain ⟨M, hMnonneg, hM⟩ := threshold_scalar_deriv_bounded
  let q : ℝ := p.val / (p.val - 1)
  let C : ℝ := max (M ^ p.val * Cloc) (2 ^ p.val * Cloc)
  have hq : 0 < q := by
    dsimp [q]
    apply div_pos p.pos
    linarith
  have h2p : 0 < (2 : ℝ) ^ p.val :=
    Real.rpow_pos_of_pos (by norm_num) p.val
  have hC : 0 < C := by
    dsimp [C]
    exact lt_of_lt_of_le (mul_pos h2p hCloc) (le_max_right _ _)
  refine ⟨C, hC, ?_⟩
  intro r hr H hH hHr f
  dsimp only
  let v : PParabolic.Space n → ℝ :=
    PParabolic.Analysis.Internal.scaledBallCutoff (n := n) r * f.val
  let g : PParabolic.Space n → ℝ := fun x => Real.smoothTransition (2 * v x - 1)
  obtain ⟨hvsm, hvcompact, hvsupport, hveq, hvEnergy, hvLp⟩ :=
    hloc r hr H hH hHr f
  have hvsmooth : ContDiff ℝ (∞ : ℕ∞ω) v := by
    simpa only [v] using hvsm
  have hgsm : ContDiff ℝ (∞ : ℕ∞ω) g := by
    change ContDiff ℝ (∞ : ℕ∞ω) (thresholdScalar ∘ v)
    exact threshold_scalar_smooth.comp hvsmooth
  have hgcompact : HasCompactSupport g := by
    change HasCompactSupport (thresholdScalar ∘ v)
    exact hvcompact.comp_left (threshold_scalar_zero_of_le_half (t := 0) (by norm_num))
  have hgsupport : tsupport g ⊆ PParabolic.euclideanBall (n := n) (2 * r) := by
    change tsupport (thresholdScalar ∘ v) ⊆ _
    exact (tsupport_comp_subset
      (threshold_scalar_zero_of_le_half (t := 0) (by norm_num)) v).trans hvsupport
  have hgone : ∀ x ∈ H, g x = 1 := by
    intro x hx
    change thresholdScalar (v x) = 1
    apply threshold_scalar_one
    calc
      1 ≤ f.val x := f.property.2.2.2 x hx
      _ = v x := (hveq x (hHr hx)).symm
  have hgrange (x : PParabolic.Space n) : 0 ≤ g x ∧ g x ≤ 1 := by
      change 0 ≤ thresholdScalar (v x) ∧ thresholdScalar (v x) ≤ 1
      exact threshold_scalar_range _
  have hgradformula (x : PParabolic.Space n) :
      PParabolic.FunctionSpaces.smoothSpatialGradient g x =
        deriv thresholdScalar (v x) •
          PParabolic.FunctionSpaces.smoothSpatialGradient v x := by
    exact threshold_scalar_gradient hvsmooth x
  have hgradbound (x : PParabolic.Space n) :
      ‖PParabolic.FunctionSpaces.smoothSpatialGradient g x‖ ≤
        M * ‖PParabolic.FunctionSpaces.smoothSpatialGradient v x‖ := by
    rw [hgradformula, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)
  have hEgeq := energy_eq_integral p g hgsm hgcompact
  have hEveq := energy_eq_integral p v hvsmooth hvcompact
  have hgradgcont : Continuous (PParabolic.FunctionSpaces.smoothSpatialGradient g) :=
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient
      (hgsm.of_le (by norm_num))
  have hgradvcont : Continuous (PParabolic.FunctionSpaces.smoothSpatialGradient v) :=
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient
      (hvsmooth.of_le (by norm_num))
  have hpowgcont : Continuous
      (fun x => ‖PParabolic.FunctionSpaces.smoothSpatialGradient g x‖ ^ p.val) :=
    (Real.continuous_rpow_const p.pos.le).comp hgradgcont.norm
  have hpowvcont : Continuous
      (fun x => ‖PParabolic.FunctionSpaces.smoothSpatialGradient v x‖ ^ p.val) :=
    (Real.continuous_rpow_const p.pos.le).comp hgradvcont.norm
  have hzeroPow : (0 : ℝ) ^ p.val = 0 := Real.zero_rpow (ne_of_gt p.pos)
  have hpowgcompact : HasCompactSupport
      (fun x => ‖PParabolic.FunctionSpaces.smoothSpatialGradient g x‖ ^ p.val) :=
    ((PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.hasCompactSupport_spatialGradient
      hgcompact).comp_left (g := fun z : PParabolic.HilbertVec n => ‖z‖)
      (norm_zero : ‖(0 : PParabolic.HilbertVec n)‖ = 0)).comp_left
        (g := fun z : ℝ => z ^ p.val) hzeroPow
  have hpowvcompact : HasCompactSupport
      (fun x => ‖PParabolic.FunctionSpaces.smoothSpatialGradient v x‖ ^ p.val) :=
    ((PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.hasCompactSupport_spatialGradient
      hvcompact).comp_left (g := fun z : PParabolic.HilbertVec n => ‖z‖)
      (norm_zero : ‖(0 : PParabolic.HilbertVec n)‖ = 0)).comp_left
        (g := fun z : ℝ => z ^ p.val) hzeroPow
  have hpowgInt : Integrable
      (fun x => ‖PParabolic.FunctionSpaces.smoothSpatialGradient g x‖ ^ p.val) volume :=
    hpowgcont.integrable_of_hasCompactSupport hpowgcompact
  have hpowvInt : Integrable
      (fun x => ‖PParabolic.FunctionSpaces.smoothSpatialGradient v x‖ ^ p.val) volume :=
    hpowvcont.integrable_of_hasCompactSupport hpowvcompact
  have hgradPower (x : PParabolic.Space n) :
      ‖PParabolic.FunctionSpaces.smoothSpatialGradient g x‖ ^ p.val ≤
        M ^ p.val * ‖PParabolic.FunctionSpaces.smoothSpatialGradient v x‖ ^ p.val := by
    calc
      _ ≤ (M * ‖PParabolic.FunctionSpaces.smoothSpatialGradient v x‖) ^ p.val :=
        Real.rpow_le_rpow (norm_nonneg _) (hgradbound x) p.pos.le
      _ = _ := Real.mul_rpow hMnonneg (norm_nonneg _)
  have hEnergyRaw :
      (∫ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient g x‖ ^ p.val) ≤
        M ^ p.val *
          ∫ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient v x‖ ^ p.val := by
    calc
      _ ≤ ∫ x, M ^ p.val *
          ‖PParabolic.FunctionSpaces.smoothSpatialGradient v x‖ ^ p.val :=
        integral_mono_ae hpowgInt (hpowvInt.const_mul (M ^ p.val))
          (Eventually.of_forall hgradPower)
      _ = _ := by rw [integral_const_mul]
  have hEnergy :
      PParabolic.GeneralReference.smoothSpatialEnergy p g ≤
        C * PParabolic.GeneralReference.smoothSpatialEnergy p f.val := by
    calc
      _ = ∫ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient g x‖ ^ p.val := hEgeq
      _ ≤ M ^ p.val *
          ∫ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient v x‖ ^ p.val := hEnergyRaw
      _ = M ^ p.val * PParabolic.GeneralReference.smoothSpatialEnergy p v := by
        rw [← hEveq]
      _ ≤ M ^ p.val *
          (Cloc * PParabolic.GeneralReference.smoothSpatialEnergy p f.val) :=
        mul_le_mul_of_nonneg_left hvEnergy (Real.rpow_nonneg hMnonneg p.val)
      _ = (M ^ p.val * Cloc) *
          PParabolic.GeneralReference.smoothSpatialEnergy p f.val := by ring
      _ ≤ C * PParabolic.GeneralReference.smoothSpatialEnergy p f.val := by
        apply mul_le_mul_of_nonneg_right
          (le_max_left _ _) (PParabolic.GeneralReference.smooth_spatial_energy_lt_top_and_of_real_eq p f.val f.property.1 f.property.2.1).2.1
  have hvalEnergyNonneg :
      0 ≤ PParabolic.GeneralReference.smoothSpatialEnergy p f.val :=
    (PParabolic.GeneralReference.smooth_spatial_energy_lt_top_and_of_real_eq p f.val f.property.1 f.property.2.1).2.1
  have hvaluePowerBound (x : PParabolic.Space n) :
      |g x| ^ q ≤ 2 ^ p.val * |v x| ^ p.val := by
    by_cases hgx : g x = 0
    · rw [hgx, abs_zero, Real.zero_rpow (ne_of_gt hq)]
      positivity
    · have hleft : |g x| ^ q ≤ 1 := by
        have hgabs : |g x| ≤ 1 := by
          rw [abs_of_nonneg (hgrange x).1]
          exact (hgrange x).2
        calc
          |g x| ^ q ≤ 1 ^ q := Real.rpow_le_rpow (abs_nonneg _) hgabs hq.le
          _ = 1 := by simp
      have hvpos : 1 / 2 < v x := by
        by_contra hnot
        have hzero : g x = 0 := by
          change thresholdScalar (v x) = 0
          exact threshold_scalar_zero_of_le_half (le_of_not_gt hnot)
        exact hgx hzero
      have hvlarge : 1 ≤ 2 * |v x| := by
        rw [abs_of_pos (lt_trans (by norm_num) hvpos)]
        linarith
      have hplarge : 1 ≤ (2 * |v x|) ^ p.val := by
        have h := Real.rpow_le_rpow (by norm_num) hvlarge p.pos.le
        rw [Real.one_rpow] at h
        exact h
      have hprod : (2 * |v x|) ^ p.val = 2 ^ p.val * |v x| ^ p.val :=
        Real.mul_rpow (by norm_num) (abs_nonneg _)
      exact hleft.trans (hplarge.trans_eq hprod)
  have hzq : (0 : ℝ) ^ q = 0 := Real.zero_rpow (ne_of_gt hq)
  have hzp : (0 : ℝ) ^ p.val = 0 := Real.zero_rpow (ne_of_gt p.pos)
  have hgValueCompact : HasCompactSupport (fun x => |g x| ^ q) :=
    (hgcompact.comp_left (g := fun y : ℝ => |y|) abs_zero).comp_left
      (g := fun y : ℝ => y ^ q) hzq
  have hvValueCompact : HasCompactSupport (fun x => |v x| ^ p.val) :=
    (hvcompact.comp_left (g := fun y : ℝ => |y|) abs_zero).comp_left
      (g := fun y : ℝ => y ^ p.val) hzp
  have hgValueCont : Continuous (fun x => |g x| ^ q) :=
    (Real.continuous_rpow_const hq.le).comp hgsm.continuous.abs
  have hvValueCont : Continuous (fun x => |v x| ^ p.val) :=
    (Real.continuous_rpow_const p.pos.le).comp hvsmooth.continuous.abs
  have hgValueInt : Integrable (fun x => |g x| ^ q) volume :=
    hgValueCont.integrable_of_hasCompactSupport hgValueCompact
  have hvValueInt : Integrable (fun x => |v x| ^ p.val) volume :=
    hvValueCont.integrable_of_hasCompactSupport hvValueCompact
  have hscaledValueInt : Integrable (fun x => 2 ^ p.val * |v x| ^ p.val) volume :=
    hvValueInt.const_mul (2 ^ p.val)
  have hvalueInt :
      (∫ x, |g x| ^ q) ≤ 2 ^ p.val * ∫ x, |v x| ^ p.val := by
    calc
      _ ≤ ∫ x, 2 ^ p.val * |v x| ^ p.val :=
        integral_mono_ae hgValueInt hscaledValueInt (Eventually.of_forall hvaluePowerBound)
      _ = _ := integral_const_mul _ _
  have hLp :
      (∫ x, |g x| ^ q) ≤
        C * r ^ p.val * PParabolic.GeneralReference.smoothSpatialEnergy p f.val := by
    calc
      _ ≤ 2 ^ p.val * (Cloc * r ^ p.val *
          PParabolic.GeneralReference.smoothSpatialEnergy p f.val) :=
        hvalueInt.trans (mul_le_mul_of_nonneg_left hvLp
          (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _))
      _ = (2 ^ p.val * Cloc) * r ^ p.val *
          PParabolic.GeneralReference.smoothSpatialEnergy p f.val := by ring
      _ ≤ C * r ^ p.val *
          PParabolic.GeneralReference.smoothSpatialEnergy p f.val := by
        apply mul_le_mul_of_nonneg_right
        · exact mul_le_mul_of_nonneg_right (le_max_right _ _)
            (Real.rpow_nonneg hr.le _)
        · exact hvalEnergyNonneg
  exact ⟨hgsm, hgcompact, hgsupport, hgone, hgrange, hEnergy, hLp⟩

end PParabolic.GeneralReference

end
