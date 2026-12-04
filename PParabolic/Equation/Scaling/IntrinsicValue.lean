/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Equation.Scaling.Tests
import PParabolic.Equation.Scaling.Integrals
import PParabolic.Equation.Weak.Testing.TestDerivatives
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Intrinsic value scaling and its action on smooth test functions. -/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace PParabolic.Equation.LocalEnergy.Scaling

/-- Divide the profile by its intrinsic height `lam` and rescale time about
the cylinder bottom `b` to define its intrinsic normalization. -/
def intrinsicScaledValue {n : ℕ} (p : PParabolic.Exponent)
    (b lam : ℝ) (φ : PParabolic.Space n × ℝ → ℝ) : PParabolic.Space n × ℝ → ℝ :=
  fun z => lam⁻¹ * PParabolic.Equation.LocalEnergy.Scaling.pushedTest
    (0 : PParabolic.Space n) (b * (1 - lam ^ (p.val - 2))) 1
    (lam ^ (p.val - 2)) φ z

/-- A positive time dilation about the bottom of a cylinder preserves smooth
test membership after transporting the cylinder endpoint. -/
theorem pushedTest_mem_smoothTestSubmodule_timeDilation {n : ℕ}
    (D : Set (PParabolic.Space n)) (b T s : ℝ) (hs : 0 < s)
    (φ : PParabolic.Analysis.smoothTestSubmodule
      (PParabolic.spaceTimeCylinder D b T)) :
    PParabolic.Equation.LocalEnergy.Scaling.pushedTest
        (0 : PParabolic.Space n) (b * (1 - s)) 1 s φ.val ∈
      PParabolic.Analysis.smoothTestSubmodule
        (PParabolic.spaceTimeCylinder D b (b + s * (T - b))) := by
  let e := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph
    (0 : PParabolic.Space n) (b * (1 - s)) (R := (1 : ℝ)) (T := s)
    (by norm_num) hs
  let F := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime
    (0 : PParabolic.Space n) (b * (1 - s)) 1 s
  have he : PParabolic.Equation.LocalEnergy.Scaling.pushedTest
      (0 : PParabolic.Space n) (b * (1 - s)) 1 s φ.val = φ.val ∘ e.symm := by
    funext z
    rw [Function.comp_apply,
      PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph_symm_apply]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · unfold PParabolic.Equation.LocalEnergy.Scaling.pushedTest
    exact φ.property.1.comp (by fun_prop)
  · rw [he]
    exact φ.property.2.1.comp_homeomorph e.symm
  · rw [he, tsupport_comp_eq_preimage]
    intro z hz
    change e.symm z ∈ tsupport φ.val at hz
    have hzold : e.symm z ∈ PParabolic.spaceTimeCylinder D b T :=
      φ.property.2.2 hz
    have hpreimage : F ⁻¹'
        PParabolic.spaceTimeCylinder D b (b + s * (T - b)) =
          PParabolic.spaceTimeCylinder D b T := by
      rw [PParabolic.Equation.Internal.LocalEnergy.Scaling.affine_cylinder_preimage
        (0 : PParabolic.Space n) (b * (1 - s)) hs D b (b + s * (T - b))]
      have hb : (b - b * (1 - s)) / s = b := by
        field_simp [ne_of_gt hs]
        ring
      have hT : (b + s * (T - b) - b * (1 - s)) / s = T := by
        field_simp [ne_of_gt hs]
        ring
      rw [show PParabolic.Equation.LocalEnergy.Scaling.affineSpace
          (0 : PParabolic.Space n) 1 = id by
            funext x
            simp [PParabolic.Equation.LocalEnergy.Scaling.affineSpace]]
      simp [PParabolic.spaceTimeCylinder, hb, hT]
    have hpre : e.symm z ∈ F ⁻¹'
        PParabolic.spaceTimeCylinder D b (b + s * (T - b)) := by
      rw [hpreimage]
      exact hzold
    change F (e.symm z) ∈
      PParabolic.spaceTimeCylinder D b (b + s * (T - b)) at hpre
    have hFe : F (e.symm z) = z := by
      change e (e.symm z) = z
      exact e.apply_symm_apply z
    simpa [hFe] using hpre

/-- The time derivative pairing transforms under dilation about the bottom of
a cylinder and scalar multiplication of the pushed test. -/
theorem integral_mul_testTimeDerivative_pushedTest {n : ℕ}
    (D : Set (PParabolic.Space n)) (b T s : ℝ) (hs : 0 < s)
    (C A : ℝ) (v : PParabolic.Space n × ℝ → ℝ)
    (ψ : PParabolic.Analysis.smoothTestSubmodule
      (PParabolic.spaceTimeCylinder D b T)) :
    (∫ z, (C * PParabolic.Equation.LocalEnergy.Scaling.pushedTest
        (0 : PParabolic.Space n) (b * (1 - s)) 1 s v z) *
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
          (A • PParabolic.Equation.LocalEnergy.Scaling.pushedTest
            (0 : PParabolic.Space n) (b * (1 - s)) 1 s ψ.val) z
      ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b
        (b + s * (T - b))) =
      C * A * (∫ z, v z *
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
  let F := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime
    (0 : PParabolic.Space n) (b * (1 - s)) 1 s
  have hInv (z : PParabolic.Space n × ℝ) :
      ((1 : ℝ)⁻¹ • ((F z).1 - (0 : PParabolic.Space n)),
        ((F z).2 - b * (1 - s)) / s) = z := by
    simpa [F] using
      PParabolic.Equation.LocalEnergy.Scaling.inverse_affineSpaceTime_apply
        (0 : PParabolic.Space n) (b * (1 - s)) (R := (1 : ℝ)) (T := s)
        (by norm_num) hs z
  have hψsmooth : ContDiff ℝ (∞ : ℕ∞ω)
      (PParabolic.Equation.LocalEnergy.Scaling.pushedTest
        (0 : PParabolic.Space n) (b * (1 - s)) 1 s ψ.val) := by
    unfold PParabolic.Equation.LocalEnergy.Scaling.pushedTest
    exact ψ.property.1.comp (by fun_prop)
  have hpoint (z : PParabolic.Space n × ℝ) :
      (C * PParabolic.Equation.LocalEnergy.Scaling.pushedTest
          (0 : PParabolic.Space n) (b * (1 - s)) 1 s v (F z)) *
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
          (A • PParabolic.Equation.LocalEnergy.Scaling.pushedTest
            (0 : PParabolic.Space n) (b * (1 - s)) 1 s ψ.val) (F z) =
      C * A * s⁻¹ * (v z *
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z) := by
    have hsource : PParabolic.Equation.LocalEnergy.Scaling.pushedTest
        (0 : PParabolic.Space n) (b * (1 - s)) 1 s v (F z) = v z := by
      unfold PParabolic.Equation.LocalEnergy.Scaling.pushedTest
      rw [hInv z]
    have htime : PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
        (A • PParabolic.Equation.LocalEnergy.Scaling.pushedTest
          (0 : PParabolic.Space n) (b * (1 - s)) 1 s ψ.val) (F z) =
        A * s⁻¹ * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z := by
      rw [PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative_const_smul
        A _ hψsmooth]
      rw [PParabolic.Equation.Internal.LocalEnergy.Scaling.testTimeDerivative_pushedTest
        (0 : PParabolic.Space n) (b * (1 - s)) 1 s ψ.property.1 (F z)]
      rw [hInv z]
      ring
    rw [hsource, htime]
    ring
  let g := fun z => (C * PParabolic.Equation.LocalEnergy.Scaling.pushedTest
        (0 : PParabolic.Space n) (b * (1 - s)) 1 s v z) *
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
        (A • PParabolic.Equation.LocalEnergy.Scaling.pushedTest
          (0 : PParabolic.Space n) (b * (1 - s)) 1 s ψ.val) z
  have hchange :
      (∫ z, g (F z)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) =
      s⁻¹ * (∫ z, g z
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
          D b (b + s * (T - b))) := by
    have h := PParabolic.Equation.Internal.LocalEnergy.Scaling.integral_affineSpaceTime
      (0 : PParabolic.Space n) (b * (1 - s)) (R := (1 : ℝ)) (T := s)
      (by norm_num) hs D (Set.Ioo b (b + s * (T - b))) g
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
  have hchange' :
      (∫ z, g z
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
          D b (b + s * (T - b))) =
        s * (∫ z, g (F z)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
    calc
      _ = s * (s⁻¹ * (∫ z, g z
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
            D b (b + s * (T - b)))) := by field_simp [ne_of_gt hs]
      _ = s * (∫ z, g (F z)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
        rw [← hchange]
  calc
    _ = s * (∫ z, C * A * s⁻¹ * (v z *
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
      rw [hchange']
      congr 1
      apply integral_congr_ae
      filter_upwards with z
      exact hpoint z
    _ = C * A * (∫ z, v z *
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
      rw [integral_const_mul]
      field_simp [ne_of_gt hs]

end PParabolic.Equation.LocalEnergy.Scaling

end noncomputable section
end public section
