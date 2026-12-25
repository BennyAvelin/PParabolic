/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.Cutoff.SpatialDilation
public import PParabolic.FunctionSpaces.Sobolev.SupportedSmoothClasses
public import PParabolic.GeneralReference.EllipticCapacity

import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.ENNReal.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import PParabolic.Equation.Scaling.Measure

/-! Smooth whole-space energy for compactly supported smooth spatial tests and its dilation law. -/

@[expose] public section
noncomputable section

namespace PParabolic.GeneralReference

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory
open scoped ENNReal ContDiff


/-- The whole-space extended spatial gradient energy of a smooth test. -/
def smoothSpatialEnergyENNReal {n : ℕ} (p : Exponent) (f : Space n → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal ‖FunctionSpaces.smoothSpatialGradient f x‖ ^ p.val

end

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory
open scoped ENNReal ContDiff


/-- The real spatial gradient energy obtained from the extended energy. -/
def smoothSpatialEnergy {n : ℕ} (p : Exponent) (f : Space n → ℝ) : ℝ :=
  (PParabolic.GeneralReference.smoothSpatialEnergyENNReal p f).toReal

end

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory
open scoped ENNReal ContDiff


/-- Every smooth compactly supported spatial test has finite extended energy,
and its real energy converts back exactly. -/
theorem smooth_spatial_energy_lt_top_and_of_real_eq {n : ℕ} (p : Exponent) (f : Space n → ℝ)
    (hf : ContDiff ℝ (∞ : ℕ∞ω) f) (hfc : HasCompactSupport f) :
    PParabolic.GeneralReference.smoothSpatialEnergyENNReal p f < ⊤ ∧
      0 ≤ PParabolic.GeneralReference.smoothSpatialEnergy p f ∧
      ENNReal.ofReal (PParabolic.GeneralReference.smoothSpatialEnergy p f) = PParabolic.GeneralReference.smoothSpatialEnergyENNReal p f := by
  let g := FunctionSpaces.smoothSpatialGradient f
  have hgrad : MemLp g p.q volume := by
    simpa only [Measure.restrict_univ] using
      (FunctionSpaces.Internal.memLp_smoothSpatialGradient p (D := Set.univ) hf hfc)
  have hnorm' : eLpNorm' g p.val volume < ⊤ := by
    rw [← p.q_toReal, ← eLpNorm_eq_eLpNorm' p.q_ne_zero p.q_lt_top.ne hgrad.aestronglyMeasurable]
    exact hgrad.eLpNorm_lt_top
  have hlin : (∫⁻ x, ‖g x‖ₑ ^ p.val) = eLpNorm' g p.val volume ^ p.val :=
    lintegral_rpow_enorm_eq_rpow_eLpNorm' p.pos
  have henergy : PParabolic.GeneralReference.smoothSpatialEnergyENNReal p f < ⊤ := by
    change (∫⁻ x, ENNReal.ofReal ‖FunctionSpaces.smoothSpatialGradient f x‖ ^ p.val) < ⊤
    rw [show (fun x => ENNReal.ofReal ‖FunctionSpaces.smoothSpatialGradient f x‖ ^ p.val) =
        (fun x => ‖g x‖ₑ ^ p.val) by
          funext x
          simp [g]]
    rw [hlin]
    exact ENNReal.rpow_lt_top_of_nonneg p.pos.le hnorm'.ne
  refine ⟨henergy, ?_, ?_⟩
  · exact ENNReal.toReal_nonneg
  · exact ENNReal.ofReal_toReal henergy.ne

end

section
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal


private theorem lintegral_dilation {n : ℕ} {r : ℝ} (hr : 0 < r)
    (f : PParabolic.Space n → ℝ≥0∞) :
    ∫⁻ x, f (r⁻¹ • x) = ENNReal.ofReal (r ^ n) * ∫⁻ x, f x := by
  let s : ℝ := r⁻¹
  have hs : 0 < s := inv_pos.mpr hr
  have he : (fun x : PParabolic.Space n =>
      PParabolic.Equation.LocalEnergy.Scaling.affineSpace 0 s x) =
      (fun x => r⁻¹ • x) := by
    funext x
    simp [PParabolic.Equation.LocalEnergy.Scaling.affineSpace, s]
  have hm := lintegral_map_equiv
    (μ := volume.restrict
      (PParabolic.Equation.LocalEnergy.Scaling.affineSpace 0 s ⁻¹'
        (Set.univ : Set (PParabolic.Space n))))
    f (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceEquiv 0 hs)
  simp only [Set.preimage_univ, Measure.restrict_univ,
    PParabolic.Equation.LocalEnergy.Scaling.coe_affineSpaceEquiv] at hm
  have hmap :
      Measure.map (PParabolic.Equation.LocalEnergy.Scaling.affineSpace
        (n := n) (0 : PParabolic.Space n) s) (volume : Measure (PParabolic.Space n)) =
        ENNReal.ofReal ((s ^ n)⁻¹) • (volume : Measure (PParabolic.Space n)) := by
    simpa only [Set.preimage_univ, Measure.restrict_univ] using
      PParabolic.Equation.LocalEnergy.Scaling.map_affineSpace_restrict
        (0 : PParabolic.Space n) hs Set.univ
  have hpow : (s ^ n)⁻¹ = r ^ n := by
    dsimp [s]
    rw [inv_pow, inv_inv]
  calc
    ∫⁻ x, f (r⁻¹ • x) =
        ∫⁻ x, f (PParabolic.Equation.LocalEnergy.Scaling.affineSpace 0 s x) := by
          congr 1
          funext x
          exact congrArg f (congrFun he x).symm
    _ = ∫⁻ y, f y ∂Measure.map
          (PParabolic.Equation.LocalEnergy.Scaling.affineSpace 0 s) volume := hm.symm
    _ = ∫⁻ y, f y ∂(ENNReal.ofReal ((s ^ n)⁻¹) • volume) := by rw [hmap]
    _ = ENNReal.ofReal (r ^ n) * ∫⁻ y, f y := by
          rw [lintegral_smul_measure, smul_eq_mul, hpow]

end

section
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal


private theorem scaled_energy_density {n : ℕ} (p : PParabolic.Exponent)
    {r : ℝ} (hr : 0 < r)
    (hchain : ∀ x,
      PParabolic.FunctionSpaces.smoothSpatialGradient
          (PParabolic.Analysis.Internal.scaledBallCutoff (n := n) r) x =
        r⁻¹ • PParabolic.FunctionSpaces.smoothSpatialGradient
          (PParabolic.Analysis.Internal.unitBallCutoff n) (r⁻¹ • x))
    (x : PParabolic.Space n) :
    ENNReal.ofReal ‖PParabolic.FunctionSpaces.smoothSpatialGradient
        (PParabolic.Analysis.Internal.scaledBallCutoff (n := n) r) x‖ ^ p.val =
      ENNReal.ofReal ((r⁻¹) ^ p.val) *
        ENNReal.ofReal ‖PParabolic.FunctionSpaces.smoothSpatialGradient
          (PParabolic.Analysis.Internal.unitBallCutoff n) (r⁻¹ • x)‖ ^ p.val := by
  have hrinv : 0 ≤ r⁻¹ := (inv_pos.mpr hr).le
  calc
    ENNReal.ofReal ‖PParabolic.FunctionSpaces.smoothSpatialGradient
        (PParabolic.Analysis.Internal.scaledBallCutoff (n := n) r) x‖ ^ p.val =
      ENNReal.ofReal ((r⁻¹ * ‖PParabolic.FunctionSpaces.smoothSpatialGradient
        (PParabolic.Analysis.Internal.unitBallCutoff n) (r⁻¹ • x)‖) ^ p.val) := by
          rw [hchain x, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
            ← ENNReal.ofReal_rpow_of_nonneg
              (mul_nonneg hrinv (norm_nonneg _)) p.pos.le]
    _ = ENNReal.ofReal ((r⁻¹) ^ p.val *
          ‖PParabolic.FunctionSpaces.smoothSpatialGradient
            (PParabolic.Analysis.Internal.unitBallCutoff n) (r⁻¹ • x)‖ ^ p.val) := by
          rw [Real.mul_rpow hrinv (norm_nonneg _)]
    _ = ENNReal.ofReal ((r⁻¹) ^ p.val) *
          ENNReal.ofReal (‖PParabolic.FunctionSpaces.smoothSpatialGradient
            (PParabolic.Analysis.Internal.unitBallCutoff n) (r⁻¹ • x)‖ ^ p.val) :=
          ENNReal.ofReal_mul (Real.rpow_nonneg hrinv _)
    _ = ENNReal.ofReal ((r⁻¹) ^ p.val) *
          ENNReal.ofReal ‖PParabolic.FunctionSpaces.smoothSpatialGradient
            (PParabolic.Analysis.Internal.unitBallCutoff n) (r⁻¹ • x)‖ ^ p.val := by
          rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) p.pos.le]

end

section
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal


private theorem scaled_extended_energy {n : ℕ} (p : PParabolic.Exponent)
    {r : ℝ} (hr : 0 < r)
    (hchain : ∀ x,
      PParabolic.FunctionSpaces.smoothSpatialGradient
          (PParabolic.Analysis.Internal.scaledBallCutoff (n := n) r) x =
        r⁻¹ • PParabolic.FunctionSpaces.smoothSpatialGradient
          (PParabolic.Analysis.Internal.unitBallCutoff n) (r⁻¹ • x)) :
    PParabolic.GeneralReference.smoothSpatialEnergyENNReal (n := n) p (PParabolic.Analysis.Internal.scaledBallCutoff (n := n) r) =
      ENNReal.ofReal (r ^ ((n : ℝ) - p.val)) *
        PParabolic.GeneralReference.smoothSpatialEnergyENNReal (n := n) p (PParabolic.Analysis.Internal.unitBallCutoff n) := by
  let f : PParabolic.Space n → ℝ≥0∞ := fun x =>
    ENNReal.ofReal ‖PParabolic.FunctionSpaces.smoothSpatialGradient
      (PParabolic.Analysis.Internal.unitBallCutoff n) x‖ ^ p.val
  let c : ℝ≥0∞ := ENNReal.ofReal ((r⁻¹) ^ p.val)
  have hpower : r ^ ((n : ℝ) - p.val) = (r ^ n) * (r⁻¹) ^ p.val := by
    rw [sub_eq_add_neg, Real.rpow_add hr, Real.rpow_natCast,
      Real.rpow_neg_eq_inv_rpow]
  have hcoeff :
      ENNReal.ofReal ((r⁻¹) ^ p.val) * ENNReal.ofReal (r ^ n) =
        ENNReal.ofReal (r ^ ((n : ℝ) - p.val)) := by
    calc
      ENNReal.ofReal ((r⁻¹) ^ p.val) * ENNReal.ofReal (r ^ n) =
          ENNReal.ofReal (r ^ n) * ENNReal.ofReal ((r⁻¹) ^ p.val) := mul_comm _ _
      _ = ENNReal.ofReal ((r ^ n) * (r⁻¹) ^ p.val) := by
            rw [← ENNReal.ofReal_mul (pow_nonneg hr.le n)]
      _ = ENNReal.ofReal (r ^ ((n : ℝ) - p.val)) :=
            congrArg ENNReal.ofReal hpower.symm
  change (∫⁻ x, ENNReal.ofReal ‖PParabolic.FunctionSpaces.smoothSpatialGradient
        (PParabolic.Analysis.Internal.scaledBallCutoff (n := n) r) x‖ ^ p.val) =
      ENNReal.ofReal (r ^ ((n : ℝ) - p.val)) *
        ∫⁻ x, ENNReal.ofReal ‖PParabolic.FunctionSpaces.smoothSpatialGradient
          (PParabolic.Analysis.Internal.unitBallCutoff n) x‖ ^ p.val
  calc
    (∫⁻ x, ENNReal.ofReal ‖PParabolic.FunctionSpaces.smoothSpatialGradient
        (PParabolic.Analysis.Internal.scaledBallCutoff (n := n) r) x‖ ^ p.val) =
      ∫⁻ x, c * f (r⁻¹ • x) := by
        apply lintegral_congr
        intro x
        exact scaled_energy_density p hr hchain x
    _ = c * ∫⁻ x, f (r⁻¹ • x) :=
          lintegral_const_mul' c _ ENNReal.ofReal_ne_top
    _ = c * (ENNReal.ofReal (r ^ n) * ∫⁻ x, f x) := by
          rw [lintegral_dilation hr f]
    _ = (c * ENNReal.ofReal (r ^ n)) * ∫⁻ x, f x := by rw [mul_assoc]
    _ = ENNReal.ofReal (r ^ ((n : ℝ) - p.val)) *
          ∫⁻ x, ENNReal.ofReal ‖PParabolic.FunctionSpaces.smoothSpatialGradient
            (PParabolic.Analysis.Internal.unitBallCutoff n) x‖ ^ p.val := by
          rw [hcoeff]

end

section
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal


/-- The fixed spatial cutoff has the exact homogeneous energy scaling under
every positive dilation, in both extended and real energy; see (manuscript,
`sec:g-rough-sec`). -/
theorem scaled_cutoff_energy_eq {n : ℕ} (p : PParabolic.Exponent)
    {r : ℝ} (hr : 0 < r) :
    PParabolic.GeneralReference.smoothSpatialEnergyENNReal p (PParabolic.Analysis.Internal.scaledBallCutoff (n := n) r) =
        ENNReal.ofReal (r ^ ((n : ℝ) - p.val)) *
          PParabolic.GeneralReference.smoothSpatialEnergyENNReal p (PParabolic.Analysis.Internal.unitBallCutoff n) ∧
      PParabolic.GeneralReference.smoothSpatialEnergy p (PParabolic.Analysis.Internal.scaledBallCutoff (n := n) r) =
        r ^ ((n : ℝ) - p.val) * PParabolic.GeneralReference.smoothSpatialEnergy p (PParabolic.Analysis.Internal.unitBallCutoff n) := by
  have hscales := (Classical.choose_spec
    (PParabolic.Analysis.Internal.scaled_ball_cutoff_spec (n := n))).2
  rcases hscales r hr with ⟨hsmooth, hcompact, _, _, _, hchain, _⟩
  have hunit := PParabolic.Analysis.Internal.unit_ball_cutoff_spec n
  have hscaledConv := PParabolic.GeneralReference.smooth_spatial_energy_lt_top_and_of_real_eq p
    (PParabolic.Analysis.Internal.scaledBallCutoff (n := n) r) hsmooth hcompact
  have hunitConv := PParabolic.GeneralReference.smooth_spatial_energy_lt_top_and_of_real_eq p
    (PParabolic.Analysis.Internal.unitBallCutoff n) hunit.1 hunit.2.1
  have hext := scaled_extended_energy p hr hchain
  refine ⟨hext, ?_⟩
  have hofReal :
      ENNReal.ofReal (PParabolic.GeneralReference.smoothSpatialEnergy p (PParabolic.Analysis.Internal.scaledBallCutoff (n := n) r)) =
        ENNReal.ofReal (r ^ ((n : ℝ) - p.val) *
          PParabolic.GeneralReference.smoothSpatialEnergy p (PParabolic.Analysis.Internal.unitBallCutoff n)) := by
    rw [hscaledConv.2.2, hext,
      ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), ← hunitConv.2.2]
  have hreal := congrArg ENNReal.toReal hofReal
  rw [ENNReal.toReal_ofReal hscaledConv.2.1,
    ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_nonneg hr.le _)
      hunitConv.2.1)] at hreal
  exact hreal

end
end PParabolic.GeneralReference

end
