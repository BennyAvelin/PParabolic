/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Weak.OpenDomain

/-! A nonzero residual for a zero coherent gradient rules out weak solvability.-/

public section

open Set MeasureTheory
open scoped Topology

namespace PParabolic

/-- A zero coherent gradient and a nonzero test residual are incompatible
with weak solvability on an open cylinder.
-/
theorem not_isWeakSolution_of_nonzero_test_integral {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (a b : ℝ) (hD : IsOpen D)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hLocal : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p
      (PParabolic.spaceTimeCylinder D a b) u)
    (hZero : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
      (PParabolic.spaceTimeCylinder D a b) u (fun _ => 0))
    (φ : PParabolic.Analysis.smoothTestSubmodule
      (PParabolic.spaceTimeCylinder D a b)) (hφ : 0 < ∫ z, φ.val z)
    (c : ℝ) (hc : c ≠ 0)
    (hres : (∫ z in PParabolic.spaceTimeCylinder D a b,
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u
        (fun _ => 0) φ.val z) = c * ∫ z, φ.val z) :
    ¬ PParabolic.IsWeakSolution p (PParabolic.spaceTimeCylinder D a b) u := by
  intro hsol
  obtain ⟨_, ⟨G, hG, hsol⟩⟩ := hsol
  have hLocal' : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p
      (D ×ˢ Ioo a b) u := by
    simpa only [PParabolic.spaceTimeCylinder] using hLocal
  obtain ⟨G₀, hG₀m, hG₀E, _hG₀i, huniq⟩ :=
    PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient
      p (hD.prod isOpen_Ioo) u hLocal'
  have hGuniq := huniq G hG.1 hG.2
  have h0uniq := huniq (fun _ => (0 : PParabolic.HilbertVec n))
    hZero.1 hZero.2
  have htestG := hGuniq.2 φ.val φ.property.1 φ.property.2.1 φ.property.2.2
  have htest0 := h0uniq.2 φ.val φ.property.1 φ.property.2.1 φ.property.2.2
  have hIntEq :
      (∫ z in PParabolic.spaceTimeCylinder D a b,
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z) =
      ∫ z in PParabolic.spaceTimeCylinder D a b,
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u (fun _ => 0) φ.val z := by
    calc
      _ = ∫ z in PParabolic.spaceTimeCylinder D a b,
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G₀ φ.val z := htestG.2.2.symm
      _ = ∫ z in PParabolic.spaceTimeCylinder D a b,
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u (fun _ => 0) φ.val z := htest0.2.2
  have hprod : c * ∫ z, φ.val z ≠ 0 := mul_ne_zero hc (ne_of_gt hφ)
  apply hprod
  calc
    c * ∫ z, φ.val z = ∫ z in PParabolic.spaceTimeCylinder D a b,
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u (fun _ => 0) φ.val z := hres.symm
    _ = ∫ z in PParabolic.spaceTimeCylinder D a b,
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z := hIntEq.symm
    _ = 0 := hsol φ

end PParabolic
