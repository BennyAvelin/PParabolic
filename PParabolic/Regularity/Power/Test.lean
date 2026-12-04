/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Power.Extension
public import PParabolic.FunctionSpaces.Sobolev.Nonlinear.Test
public import PParabolic.FunctionSpaces.Sobolev.Multiplier.PowerCutoff
public import PParabolic.Equation.Evolution.Equation
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Power
end Wiener.LocalEnergy.Power


/- The power Dirichlet test and its physical gradient. The test is constructed
without assuming test membership or a product chain rule. -/

public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Wiener.LocalEnergy.Power

/-- Produce the literal power test on a bounded positive Sobolev state. The
cutoff may be an arbitrary time slice of a joint space-time cutoff. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Power.exists_power_test {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (z : PParabolic.Sobolev p ho) {eps M : ℝ} (heps : 0 < eps)
    (hrange : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 1 ≤ z.val.fst x ∧ z.val.fst x ≤ M)
    (chi : PParabolic.Space n → ℝ) (hchi : ContDiff ℝ (⊤ : ℕ∞) chi)
    (hcchi : HasCompactSupport chi) (hschi : tsupport chi ⊆ D)
    (hchi0 : ∀ x, 0 ≤ chi x) :
    ∃ w : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      ((w.scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => chi x ^ p.val * z.val.fst x ^ eps) ∧
      ((w.gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => (eps * z.val.fst x ^ (eps - 1) * chi x ^ p.val) • z.val.snd x +
          (p.val * chi x ^ (p.val - 1) * z.val.fst x ^ eps) •
            PParabolic.FunctionSpaces.smoothSpatialGradient chi x) ∧
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ w.scalarLp x) := by
  obtain ⟨J, G, A, _, hG, _, _, _, hA, hagree⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Power.exists_power_extension heps (le_max_left 1 M)
  let q := PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoff p chi
  have hq : ContDiff ℝ 1 q := PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.contDiff_powerCutoff p hchi
  have hcq : HasCompactSupport q := PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.hasCompactSupport_powerCutoff p hcchi
  have hsq : tsupport q ⊆ D := (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.tsupport_powerCutoff_subset p chi).trans hschi
  let w := PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.test hn hb q hq hcq hsq G hG hA z
  have hv := PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.test_value_ae hn hb q hq hcq hsq G hG hA z
  have hg := PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.test_gradient_ae hn hb q hq hcq hsq G hG hA z
  have hscalar : (w.scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => chi x ^ p.val * z.val.fst x ^ eps := by
    filter_upwards [hv, hrange] with x hx hxr
    change w.scalarLp x = _ at hx
    rw [hx, (hagree _ ⟨hxr.1, hxr.2.trans (le_max_right 1 M)⟩).2.1]
    rfl
  refine ⟨w, hscalar, ?_, ?_⟩
  · filter_upwards [hg, hrange] with x hx hxr
    change w.gradientLp x = _ at hx
    have ha := hagree _ ⟨hxr.1, hxr.2.trans (le_max_right 1 M)⟩
    rw [hx, ha.2.1, ha.2.2]
    change (chi x ^ p.val * (eps * z.val.fst x ^ (eps - 1))) • z.val.snd x +
      z.val.fst x ^ eps • PParabolic.FunctionSpaces.smoothSpatialGradient (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoff p chi) x = _
    rw [PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.gradient_powerCutoff p hchi, smul_smul,
      show chi x ^ p.val * (eps * z.val.fst x ^ (eps - 1)) =
        eps * z.val.fst x ^ (eps - 1) * chi x ^ p.val by ring,
      show z.val.fst x ^ eps * (p.val * chi x ^ (p.val - 1)) =
        p.val * chi x ^ (p.val - 1) * z.val.fst x ^ eps by ring]
  · filter_upwards [hscalar, hrange] with x hx hxr
    rw [hx]
    exact mul_nonneg (Real.rpow_nonneg (hchi0 x) _)
      (Real.rpow_nonneg (zero_le_one.trans hxr.1) _)

end Wiener.LocalEnergy.Power
