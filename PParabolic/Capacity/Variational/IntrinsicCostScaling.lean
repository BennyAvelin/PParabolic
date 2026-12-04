/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Equation.Scaling.IntrinsicValue
public import PParabolic.Capacity.Variational.TruncatedCost
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PParabolic.Equation.Scaling.Integrals
import PParabolic.Equation.Weak.Testing.TestDerivatives

/-! Exact scaling laws for the finite-cylinder intrinsic gradient and dual costs. -/

public section

open MeasureTheory Set
open scoped ENNReal ContDiff

noncomputable section

namespace PParabolic.GeneralReference

/-- The spatial-gradient cost of a positively dilated, scalar-multiplied
pushed test. -/
theorem intrinsicGradientCost_smul_pushedTest {n : ℕ}
    (p : PParabolic.Exponent) (D : Set (PParabolic.Space n))
    (b T s : ℝ) (hs : 0 < s) (A : ℝ) (hA : 0 < A)
    (φ : PParabolic.Space n × ℝ → ℝ)
    (hφ : ContDiff ℝ (∞ : ℕ∞ω) φ) (hcφ : HasCompactSupport φ) :
    intrinsicGradientCost p D b (b + s * (T - b))
        (A • PParabolic.Equation.LocalEnergy.Scaling.pushedTest
          (0 : PParabolic.Space n) (b * (1 - s)) 1 s φ) =
      ENNReal.ofReal (s * A ^ p.val) *
        intrinsicGradientCost p D b T φ := by
  let F := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime
    (0 : PParabolic.Space n) (b * (1 - s)) 1 s
  let ψ := A • PParabolic.Equation.LocalEnergy.Scaling.pushedTest
    (0 : PParabolic.Space n) (b * (1 - s)) 1 s φ
  let e := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph
    (0 : PParabolic.Space n) (b * (1 - s)) (R := (1 : ℝ)) (T := s)
    (by norm_num) hs
  have he : PParabolic.Equation.LocalEnergy.Scaling.pushedTest
      (0 : PParabolic.Space n) (b * (1 - s)) 1 s φ = φ ∘ e.symm := by
    funext z
    rw [Function.comp_apply,
      PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph_symm_apply]
    rfl
  have hpush : ContDiff ℝ (∞ : ℕ∞ω)
      (PParabolic.Equation.LocalEnergy.Scaling.pushedTest
        (0 : PParabolic.Space n) (b * (1 - s)) 1 s φ) := by
    unfold PParabolic.Equation.LocalEnergy.Scaling.pushedTest
    exact hφ.comp (by fun_prop)
  have hψ : ContDiff ℝ (∞ : ℕ∞ω) ψ := by
    dsimp [ψ]
    exact hpush.const_smul A
  have hcψ : HasCompactSupport ψ := by
    dsimp [ψ]
    rw [he]
    exact hcφ.comp_homeomorph e.symm |>.smul_left
  have hgrad (z : PParabolic.Space n × ℝ) :
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ z =
        A • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ
          (e.symm z) := by
    rw [show ψ = A • PParabolic.Equation.LocalEnergy.Scaling.pushedTest
        (0 : PParabolic.Space n) (b * (1 - s)) 1 s φ by rfl]
    rw [PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient_const_smul A _ hpush z]
    rw [PParabolic.Equation.Internal.LocalEnergy.Scaling.testSpatialGradient_pushedTest
      (0 : PParabolic.Space n) (b * (1 - s)) 1 s hφ z]
    have he' : e.symm z =
        ((1 : ℝ)⁻¹ • (z.1 - (0 : PParabolic.Space n)),
          (z.2 - b * (1 - s)) / s) := by
      simp [e, PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph_symm_apply]
    rw [he']
    simp
  have hchange :
      (∫ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ (F z)‖ ^ p.val
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) =
      s⁻¹ * (∫ z,
        ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ z‖ ^ p.val
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
          D b (b + s * (T - b))) := by
    have h := PParabolic.Equation.Internal.LocalEnergy.Scaling.integral_affineSpaceTime
      (0 : PParabolic.Space n) (b * (1 - s)) (R := (1 : ℝ)) (T := s)
      (by norm_num) hs D (Set.Ioo b (b + s * (T - b)))
      (fun z => ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ z‖ ^ p.val)
    have hspace : PParabolic.Equation.LocalEnergy.Scaling.affineSpace
        (0 : PParabolic.Space n) 1 ⁻¹' D = D := by
      rw [show PParabolic.Equation.LocalEnergy.Scaling.affineSpace
          (0 : PParabolic.Space n) 1 = id by
            funext x
            simp [PParabolic.Equation.LocalEnergy.Scaling.affineSpace]]
      rfl
    have htime : PParabolic.Equation.LocalEnergy.Scaling.affineTime
        (b * (1 - s)) s ⁻¹' Set.Ioo b (b + s * (T - b)) = Set.Ioo b T := by
      rw [PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTime_preimage_Ioo_inv
        (b * (1 - s)) hs]
      congr 1
      · field_simp [ne_of_gt hs]
        ring
      · field_simp [ne_of_gt hs]
        ring
    rw [hspace, htime] at h
    simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
      one_pow, one_mul] using h
  have hpoint (z : PParabolic.Space n × ℝ) :
      ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ (F z)‖ ^ p.val =
        A ^ p.val * ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z‖ ^ p.val := by
    rw [hgrad]
    have hF : F z = e z := rfl
    rw [hF, e.symm_apply_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hA,
      Real.mul_rpow hA.le (norm_nonneg _)]
  have hreal :
      (∫ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ z‖ ^ p.val
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b
          (b + s * (T - b))) =
      s * A ^ p.val * (∫ z,
        ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z‖ ^ p.val
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
    have hchange' :
        (∫ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ z‖ ^ p.val
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b
            (b + s * (T - b))) =
        s * (∫ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ (F z)‖ ^ p.val
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
      rw [hchange]
      field_simp [ne_of_gt hs]
    calc
      _ = s * (∫ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ (F z)‖ ^ p.val
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := hchange'
      _ = s * (∫ z, A ^ p.val *
          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z‖ ^ p.val
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
        congr 1
        apply integral_congr_ae
        filter_upwards with z
        exact hpoint z
      _ = s * A ^ p.val * (∫ z,
          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z‖ ^ p.val
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
        rw [integral_const_mul]
        ring
  rw [PParabolic.GeneralReference.intrinsicGradientCost_eq_ofReal_integral p D b
      (b + s * (T - b)) ψ hψ hcψ,
    PParabolic.GeneralReference.intrinsicGradientCost_eq_ofReal_integral p D b T φ
      hφ hcφ, hreal]
  rw [ENNReal.ofReal_mul (mul_nonneg hs.le (Real.rpow_nonneg hA.le _))]

/-- Power identities for the intrinsic time and test normalizations. -/
theorem intrinsic_scaling_rpow_identities
    (p : PParabolic.Exponent) (lam : ℝ) (hlam : 0 < lam) :
    let s := lam ^ (p.val - 2)
    let a := lam ^ ((2 - p.val) / p.val)
    let aInv := lam ^ ((p.val - 2) / p.val)
    0 < s ∧ 0 < a ∧ 0 < aInv ∧
      s * a ^ p.val = 1 ∧ s⁻¹ * aInv ^ p.val = 1 ∧ a * aInv = 1 ∧
      (lam⁻¹ * a) ^ p.dual.val = lam ^ (-2 : ℝ) ∧
      (lam * aInv) ^ p.dual.val = lam ^ (2 : ℝ) := by
  dsimp
  have hs : 0 < lam ^ (p.val - 2) := Real.rpow_pos_of_pos hlam _
  have ha : 0 < lam ^ ((2 - p.val) / p.val) := Real.rpow_pos_of_pos hlam _
  have haInv : 0 < lam ^ ((p.val - 2) / p.val) := Real.rpow_pos_of_pos hlam _
  have hpow : (lam ^ ((2 - p.val) / p.val)) ^ p.val =
      lam ^ (2 - p.val) := by
    rw [← Real.rpow_mul hlam.le]
    congr 1
    field_simp [p.pos.ne']
  have hpowInv : (lam ^ ((p.val - 2) / p.val)) ^ p.val =
      lam ^ (p.val - 2) := by
    rw [← Real.rpow_mul hlam.le]
    congr 1
    field_simp [p.pos.ne']
  have hunit : lam ^ (p.val - 2) *
      (lam ^ ((2 - p.val) / p.val)) ^ p.val = 1 := by
    rw [hpow, ← Real.rpow_add hlam]
    rw [show p.val - 2 + (2 - p.val) = 0 by ring, Real.rpow_zero]
  have hunitInv : (lam ^ (p.val - 2))⁻¹ *
      (lam ^ ((p.val - 2) / p.val)) ^ p.val = 1 := by
    rw [hpowInv, ← Real.rpow_neg hlam.le, ← Real.rpow_add hlam]
    rw [show -(p.val - 2) + (p.val - 2) = 0 by ring, Real.rpow_zero]
  have hprod : lam ^ ((2 - p.val) / p.val) *
      lam ^ ((p.val - 2) / p.val) = 1 := by
    rw [← Real.rpow_add hlam]
    rw [show (2 - p.val) / p.val + (p.val - 2) / p.val = 0 by
      field_simp [p.pos.ne']
      ring_nf]
    exact Real.rpow_zero lam
  have hinvpow : lam⁻¹ = lam ^ (-1 : ℝ) := by
    symm
    rw [Real.rpow_neg hlam.le, Real.rpow_one]
  have hcoef : lam⁻¹ * lam ^ ((2 - p.val) / p.val) =
      lam ^ (-2 / p.dual.val) := by
    rw [hinvpow, ← Real.rpow_add hlam]
    congr 1
    rw [PParabolic.Exponent.dual_val, PParabolic.Exponent.conjugate]
    field_simp [p.pos.ne', p.one_lt.ne']
    ring
  have hcoefInv : lam * lam ^ ((p.val - 2) / p.val) =
      lam ^ (2 / p.dual.val) := by
    calc
      lam * lam ^ ((p.val - 2) / p.val) =
          lam ^ (1 : ℝ) * lam ^ ((p.val - 2) / p.val) := by rw [Real.rpow_one]
      _ = lam ^ (1 + (p.val - 2) / p.val) := by rw [← Real.rpow_add hlam]
      _ = lam ^ (2 / p.dual.val) := by
        congr 1
        rw [PParabolic.Exponent.dual_val, PParabolic.Exponent.conjugate]
        field_simp [p.pos.ne', p.one_lt.ne']
        ring
  have hcoefpow : (lam⁻¹ * lam ^ ((2 - p.val) / p.val)) ^ p.dual.val =
      lam ^ (-2 : ℝ) := by
    rw [hcoef, ← Real.rpow_mul hlam.le]
    congr 1
    field_simp [p.dual.pos.ne']
    have hqne : p.dual.val ≠ 0 := p.dual.pos.ne'
    rw [div_self hqne]
  have hcoefInvpow : (lam * lam ^ ((p.val - 2) / p.val)) ^ p.dual.val =
      lam ^ (2 : ℝ) := by
    rw [hcoefInv, ← Real.rpow_mul hlam.le]
    congr 1
    field_simp [p.dual.pos.ne']
    have hqne : p.dual.val ≠ 0 := p.dual.pos.ne'
    rw [div_self hqne]
  exact ⟨hs, ha, haInv, hunit, hunitInv, hprod, hcoefpow, hcoefInvpow⟩

/-- The spatial-gradient cost scales by the inverse square of the intrinsic
height. -/
theorem intrinsicGradientCost_intrinsicScaledValue {n : ℕ}
    (p : PParabolic.Exponent) (D : Set (PParabolic.Space n))
    (b T lam : ℝ) (hlam : 0 < lam)
    (v : PParabolic.Space n × ℝ → ℝ)
    (hv : ContDiff ℝ (∞ : ℕ∞ω) v) (hcv : HasCompactSupport v) :
    intrinsicGradientCost p D b
        (b + lam ^ (p.val - 2) * (T - b))
        (PParabolic.Equation.LocalEnergy.Scaling.intrinsicScaledValue p b lam v) =
      ENNReal.ofReal (lam ^ (-2 : ℝ)) *
        intrinsicGradientCost p D b T v := by
  let s := lam ^ (p.val - 2)
  have hs : 0 < s := Real.rpow_pos_of_pos hlam _
  have hinvpow : lam⁻¹ = lam ^ (-1 : ℝ) := by
    symm
    rw [Real.rpow_neg hlam.le, Real.rpow_one]
  have hcoeff : s * (lam⁻¹) ^ p.val = lam ^ (-2 : ℝ) := by
    dsimp [s]
    rw [hinvpow, ← Real.rpow_mul hlam.le, ← Real.rpow_add hlam]
    congr 1
    ring
  change intrinsicGradientCost p D b (b + s * (T - b))
      ((lam⁻¹) • PParabolic.Equation.LocalEnergy.Scaling.pushedTest
        (0 : PParabolic.Space n) (b * (1 - s)) 1 s v) = _
  rw [PParabolic.GeneralReference.intrinsicGradientCost_smul_pushedTest p D b T s hs lam⁻¹
    (inv_pos.mpr hlam) v hv hcv, hcoeff]

/-- The normalized smooth-test dual cost scales by the inverse square of the
intrinsic height. -/
theorem intrinsicDualCost_intrinsicScaledValue {n : ℕ}
    (p : PParabolic.Exponent) (_hp : 2 < p.val)
    (D : Set (PParabolic.Space n)) (b T : ℝ) (_hbt : b < T)
    (lam : ℝ) (hlam : 0 < lam)
    (v : PParabolic.Space n × ℝ → ℝ)
    (_hv : ContDiff ℝ (∞ : ℕ∞ω) v) (_hcv : HasCompactSupport v) :
    intrinsicDualCost p D b
        (b + lam ^ (p.val - 2) * (T - b))
        (PParabolic.Equation.LocalEnergy.Scaling.intrinsicScaledValue p b lam v) =
      ENNReal.ofReal (lam ^ (-2 : ℝ)) *
        intrinsicDualCost p D b T v := by
  let s := lam ^ (p.val - 2)
  let a := lam ^ ((2 - p.val) / p.val)
  let aInv := lam ^ ((p.val - 2) / p.val)
  let Tnew := b + s * (T - b)
  have hids := PParabolic.GeneralReference.intrinsic_scaling_rpow_identities p lam hlam
  rcases hids with ⟨hs0, ha0, haInv0, hunit0, hunitInv0, hprod0,
    hcoefpow0, hcoefInvpow0⟩
  have hs : 0 < s := by simpa [s] using hs0
  have ha : 0 < a := by simpa [a] using ha0
  have haInv : 0 < aInv := by simpa [aInv] using haInv0
  have hunit : s * a ^ p.val = 1 := by simpa [s, a] using hunit0
  have hunitInv : s⁻¹ * aInv ^ p.val = 1 := by
    simpa [s, aInv] using hunitInv0
  have hprod : a * aInv = 1 := by simpa [a, aInv] using hprod0
  have hcoefpow : (lam⁻¹ * a) ^ p.dual.val = lam ^ (-2 : ℝ) := by
    simpa [a] using hcoefpow0
  have hcoefInvpow : (lam * aInv) ^ p.dual.val = lam ^ (2 : ℝ) := by
    simpa [aInv] using hcoefInvpow0
  have hconvert (c x : ℝ) (hc : 0 ≤ c) :
      ENNReal.ofReal |c * x| ^ p.dual.val =
        ENNReal.ofReal (c ^ p.dual.val) * ENNReal.ofReal |x| ^ p.dual.val := by
    calc
      ENNReal.ofReal |c * x| ^ p.dual.val =
          ENNReal.ofReal (|c * x| ^ p.dual.val) :=
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) p.dual.pos.le
      _ = ENNReal.ofReal (c ^ p.dual.val * |x| ^ p.dual.val) := by
        congr 2
        rw [abs_mul, abs_of_nonneg hc, Real.mul_rpow hc (abs_nonneg x)]
      _ = ENNReal.ofReal (c ^ p.dual.val) * ENNReal.ofReal (|x| ^ p.dual.val) := by
        rw [ENNReal.ofReal_mul (Real.rpow_nonneg hc _)]
      _ = ENNReal.ofReal (c ^ p.dual.val) * ENNReal.ofReal |x| ^ p.dual.val := by
        rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg x) p.dual.pos.le]
  have hTback : b + s⁻¹ * (Tnew - b) = T := by
    dsimp [Tnew, s]
    field_simp [hs.ne']
    ring
  let TestOld := IntrinsicTestClass p D b T
  let TestNew := IntrinsicTestClass p D b Tnew
  let pairOld := fun (ψ : TestOld) =>
    ∫ z, v z *
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val.val z
      ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T
  let pairNew := fun (ψ : TestNew) =>
    ∫ z, PParabolic.Equation.LocalEnergy.Scaling.intrinsicScaledValue p b lam v z *
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val.val z
      ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b Tnew
  let termOld := fun ψ => ENNReal.ofReal |pairOld ψ| ^ p.dual.val
  let termNew := fun ψ => ENNReal.ofReal |pairNew ψ| ^ p.dual.val
  let scaleCost : ℝ≥0∞ := ENNReal.ofReal (lam ^ (-2 : ℝ))
  let scaleCostInv : ℝ≥0∞ := ENNReal.ofReal (lam ^ (2 : ℝ))
  have hscaleCostInv : scaleCost * scaleCostInv = 1 := by
    have hreal : lam ^ (-2 : ℝ) * lam ^ (2 : ℝ) = 1 := by
      rw [← Real.rpow_add hlam]
      rw [show (-2 : ℝ) + 2 = 0 by ring, Real.rpow_zero]
    calc
      scaleCost * scaleCostInv =
          ENNReal.ofReal (lam ^ (-2 : ℝ) * lam ^ (2 : ℝ)) := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hlam.le _)]
      _ = 1 := by rw [hreal, ENNReal.ofReal_one]
  let forward : TestOld → TestNew := fun ψ => by
    let push := PParabolic.Equation.LocalEnergy.Scaling.pushedTest
      (0 : PParabolic.Space n) (b * (1 - s)) 1 s ψ.val.val
    have hpush := PParabolic.Equation.LocalEnergy.Scaling.pushedTest_mem_smoothTestSubmodule_timeDilation D b T s hs ψ.val
    have hmem : a • push ∈
        PParabolic.Analysis.smoothTestSubmodule
          (PParabolic.spaceTimeCylinder D b Tnew) := by
      exact (PParabolic.Analysis.smoothTestSubmodule
        (PParabolic.spaceTimeCylinder D b Tnew)).smul_mem a hpush
    have hcost := PParabolic.GeneralReference.intrinsicGradientCost_smul_pushedTest p D b T s hs a ha
      ψ.val.val ψ.val.property.1 ψ.val.property.2.1
    refine ⟨⟨a • push, hmem⟩, ?_⟩
    calc
      intrinsicGradientCost p D b Tnew (a • push) =
          ENNReal.ofReal (s * a ^ p.val) *
            intrinsicGradientCost p D b T ψ.val.val := by
              simpa [Tnew] using hcost
      _ = intrinsicGradientCost p D b T ψ.val.val := by
        rw [hunit]
        simp
      _ ≤ 1 := ψ.property
  let backward : TestNew → TestOld := fun ψ => by
    let sInv := s⁻¹
    let push := PParabolic.Equation.LocalEnergy.Scaling.pushedTest
      (0 : PParabolic.Space n) (b * (1 - sInv)) 1 sInv ψ.val.val
    have hsInv : 0 < sInv := inv_pos.mpr hs
    have hpush := PParabolic.Equation.LocalEnergy.Scaling.pushedTest_mem_smoothTestSubmodule_timeDilation D b Tnew sInv hsInv ψ.val
    have hmem : aInv • push ∈
        PParabolic.Analysis.smoothTestSubmodule
          (PParabolic.spaceTimeCylinder D b T) := by
      have hmem' : aInv • push ∈
          PParabolic.Analysis.smoothTestSubmodule
            (PParabolic.spaceTimeCylinder D b (b + sInv * (Tnew - b))) := by
        dsimp [push]
        exact (PParabolic.Analysis.smoothTestSubmodule
          (PParabolic.spaceTimeCylinder D b (b + sInv * (Tnew - b)))).smul_mem
          aInv hpush
      simpa only [sInv, hTback] using hmem'
    have hcost := PParabolic.GeneralReference.intrinsicGradientCost_smul_pushedTest p D b Tnew sInv hsInv
      aInv haInv ψ.val.val ψ.val.property.1 ψ.val.property.2.1
    have hcost' : intrinsicGradientCost p D b T
        (aInv • push) = ENNReal.ofReal (sInv * aInv ^ p.val) *
          intrinsicGradientCost p D b Tnew ψ.val.val := by
      simpa only [push, sInv, hTback] using hcost
    refine ⟨⟨aInv • push, hmem⟩, ?_⟩
    calc
      intrinsicGradientCost p D b T (aInv • push) =
          ENNReal.ofReal (sInv * aInv ^ p.val) *
            intrinsicGradientCost p D b Tnew ψ.val.val := hcost'
      _ = intrinsicGradientCost p D b Tnew ψ.val.val := by
        rw [hunitInv]
        simp
      _ ≤ 1 := ψ.property
  have hpairForward (ψ : TestOld) :
      pairNew (forward ψ) = (lam⁻¹ * a) * pairOld ψ := by
    dsimp [pairNew, pairOld, forward, TestOld, TestNew,
      IntrinsicTestClass]
    simpa [PParabolic.Equation.LocalEnergy.Scaling.intrinsicScaledValue] using
      PParabolic.Equation.LocalEnergy.Scaling.integral_mul_testTimeDerivative_pushedTest D b T s hs lam⁻¹ a v ψ.val
  have hpairBackward (ψ : TestNew) :
      pairOld (backward ψ) = (lam * aInv) * pairNew ψ := by
    let sInv := s⁻¹
    have hsInv : 0 < sInv := inv_pos.mpr hs
    let F := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime
      (0 : PParabolic.Space n) (b * (1 - s)) 1 s
    have hbackCoord (z : PParabolic.Space n × ℝ) :
        ((1 : ℝ)⁻¹ • (z.1 - (0 : PParabolic.Space n)),
          (z.2 - b * (1 - sInv)) / sInv) = F z := by
      dsimp [F, sInv, PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime,
        PParabolic.Equation.LocalEnergy.Scaling.affineSpace,
        PParabolic.Equation.LocalEnergy.Scaling.affineTime]
      apply Prod.ext
      · simp
      · dsimp [sInv]
        field_simp [hs.ne', inv_ne_zero hs.ne']
        ring
    have hsourceBack (z : PParabolic.Space n × ℝ) :
        lam * PParabolic.Equation.LocalEnergy.Scaling.pushedTest
          (0 : PParabolic.Space n) (b * (1 - sInv)) 1 sInv
          (PParabolic.Equation.LocalEnergy.Scaling.intrinsicScaledValue p b lam v) z = v z := by
      unfold PParabolic.Equation.LocalEnergy.Scaling.pushedTest
        PParabolic.Equation.LocalEnergy.Scaling.intrinsicScaledValue
      rw [hbackCoord z]
      have hforwardCoord :
          ((1 : ℝ)⁻¹ • ((F z).1 - (0 : PParabolic.Space n)),
            ((F z).2 - b * (1 - s)) / s) = z := by
        simpa [F] using
          PParabolic.Equation.LocalEnergy.Scaling.inverse_affineSpaceTime_apply
            (0 : PParabolic.Space n) (b * (1 - s)) (R := (1 : ℝ)) (T := s)
            (by norm_num) hs z
      have hforwardCancel :
          PParabolic.Equation.LocalEnergy.Scaling.pushedTest
            (0 : PParabolic.Space n) (b * (1 - s)) 1 s v (F z) = v z := by
        unfold PParabolic.Equation.LocalEnergy.Scaling.pushedTest
        rw [hforwardCoord]
      change lam * (lam⁻¹ * PParabolic.Equation.LocalEnergy.Scaling.pushedTest
        (0 : PParabolic.Space n) (b * (1 - s)) 1 s v (F z)) = v z
      rw [hforwardCancel]
      field_simp
    have hpair := PParabolic.Equation.LocalEnergy.Scaling.integral_mul_testTimeDerivative_pushedTest D b Tnew sInv hsInv
      lam aInv (PParabolic.Equation.LocalEnergy.Scaling.intrinsicScaledValue p b lam v) ψ.val
    calc
      pairOld (backward ψ) =
          (∫ z, (lam * PParabolic.Equation.LocalEnergy.Scaling.pushedTest
            (0 : PParabolic.Space n) (b * (1 - sInv)) 1 sInv
            (PParabolic.Equation.LocalEnergy.Scaling.intrinsicScaledValue p b lam v) z) *
            PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
              (aInv • PParabolic.Equation.LocalEnergy.Scaling.pushedTest
                (0 : PParabolic.Space n) (b * (1 - sInv)) 1 sInv ψ.val.val) z
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
              dsimp [pairOld, backward, TestOld, TestNew,
                IntrinsicTestClass]
              apply integral_congr_ae
              filter_upwards with z
              rw [hsourceBack]
      _ = lam * aInv * pairNew ψ := by
        simpa only [sInv, hTback, pairNew] using hpair
  have htermForward (ψ : TestOld) :
      termNew (forward ψ) = scaleCost * termOld ψ := by
    change ENNReal.ofReal |pairNew (forward ψ)| ^ p.dual.val =
      scaleCost * (ENNReal.ofReal |pairOld ψ| ^ p.dual.val)
    rw [hpairForward ψ]
    rw [hconvert (lam⁻¹ * a) (pairOld ψ)
      (mul_nonneg (le_of_lt (inv_pos.mpr hlam)) ha.le)]
    rw [hcoefpow]
  have htermBackwardOriginal (ψ : TestNew) :
      termOld (backward ψ) = scaleCostInv * termNew ψ := by
    change ENNReal.ofReal |pairOld (backward ψ)| ^ p.dual.val =
      scaleCostInv * (ENNReal.ofReal |pairNew ψ| ^ p.dual.val)
    rw [hpairBackward ψ]
    rw [hconvert (lam * aInv) (pairNew ψ)
      (mul_nonneg hlam.le haInv.le)]
    rw [hcoefInvpow]
  have htermBackward (ψ : TestNew) :
      termNew ψ = scaleCost * termOld (backward ψ) := by
    calc
      termNew ψ = 1 * termNew ψ := (one_mul _).symm
      _ = (scaleCost * scaleCostInv) * termNew ψ := by rw [hscaleCostInv]
      _ = scaleCost * (scaleCostInv * termNew ψ) := by rw [mul_assoc]
      _ = scaleCost * termOld (backward ψ) := by rw [← htermBackwardOriginal ψ]
  have hdual :
      intrinsicDualCost p D b Tnew
          (PParabolic.Equation.LocalEnergy.Scaling.intrinsicScaledValue p b lam v) =
        scaleCost * intrinsicDualCost p D b T v := by
    change (⨆ ψ : TestNew, termNew ψ) =
      scaleCost * (⨆ ψ : TestOld, termOld ψ)
    apply le_antisymm
    · refine iSup_le fun ψ => ?_
      calc
        termNew ψ = scaleCost * termOld (backward ψ) := htermBackward ψ
        _ ≤ scaleCost * (⨆ ψ : TestOld, termOld ψ) := by
          calc
            scaleCost * termOld (backward ψ) =
                termOld (backward ψ) * scaleCost := mul_comm _ _
            _ ≤ (⨆ ψ : TestOld, termOld ψ) * scaleCost :=
              mul_le_mul_left (le_iSup_of_le (backward ψ) le_rfl) scaleCost
            _ = scaleCost * (⨆ ψ : TestOld, termOld ψ) := mul_comm _ _
    · calc
        scaleCost * (⨆ ψ : TestOld, termOld ψ) =
            ⨆ ψ : TestOld, scaleCost * termOld ψ := ENNReal.mul_iSup _ _
        _ ≤ ⨆ ψ : TestNew, termNew ψ := by
          refine iSup_le fun ψ => ?_
          exact le_iSup_of_le (forward ψ) (by rw [htermForward])
  change intrinsicDualCost p D b
      (b + lam ^ (p.val - 2) * (T - b))
      (PParabolic.Equation.LocalEnergy.Scaling.intrinsicScaledValue p b lam v) =
    ENNReal.ofReal (lam ^ (-2 : ℝ)) * intrinsicDualCost p D b T v at hdual
  exact hdual

end PParabolic.GeneralReference
end
