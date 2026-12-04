/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Weak.Basic.Definitions
import Mathlib.MeasureTheory.Integral.Bochner.Basic
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Power
end Wiener.LocalEnergy.Power


/-! The source's literal bottom-vanishing cutoff produces all bottom-zero
energy and error densities; no initial trace or derivative witness is used. -/

public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology

namespace Wiener.LocalEnergy.Power

/-- Equality to zero on an open neighborhood forces the actual derivative
to vanish, even without a differentiability premise. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Power.fderiv_eq_zero_of_eq_zero_on_open {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {S : Set X} {f : X → ℝ}
    (hS : IsOpen S) (hzero : ∀ x ∈ S, f x = 0) {y : X} (hy : y ∈ S) :
    fderiv ℝ f y = 0 := by
  have heq : f =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
    filter_upwards [hS.mem_nhds hy] with x hx
    exact hzero x hx
  have hd0 : fderiv ℝ (fun _ : X => (0 : ℝ)) y = 0 :=
    (hasFDerivAt_const (0 : ℝ) y).fderiv
  exact (heq.fderiv_eq (𝕜 := ℝ)).trans hd0

/-- All four literal time-slice densities vanish throughout the bottom-zero
neighborhood. This supplies the bottom condition for scalar distribution
comparison while retaining the source's absence of an original time trace. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Power.power_slices_bottom_zero {n : ℕ} (p : PParabolic.Exponent)
    {U : Set (PParabolic.Space n)} {a d eps : ℝ}
    (hU : IsOpen U) {v phi : PParabolic.Space n × ℝ → ℝ} {g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hzero : ∀ y ∈ U ×ˢ Ioo a d, phi y = 0) {t : ℝ} (ht : t ∈ Ioo a d) :
    (∫ x in U, v (x,t) ^ (1 + eps) * phi (x,t) ^ p.val) = 0 ∧
    (∫ x in U, v (x,t) ^ (eps - 1) * ‖g (x,t)‖ ^ p.val * phi (x,t) ^ p.val) = 0 ∧
    (∫ x in U, v (x,t) ^ (p.val - 1 + eps) * ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi (x,t)‖ ^ p.val) = 0 ∧
    (∫ x in U, v (x,t) ^ (p.val - 1 + eps) * |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi (x,t)|) = 0 := by
  have hder (x : PParabolic.Space n) (hx : x ∈ U) : fderiv ℝ phi (x,t) = 0 :=
    PParabolic.Regularity.Internal.LocalEnergy.Power.fderiv_eq_zero_of_eq_zero_on_open (hU.prod isOpen_Ioo) hzero ⟨hx,ht⟩
  have hgrad (x : PParabolic.Space n) (hx : x ∈ U) : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi (x,t) = 0 := by
    apply PiLp.ext
    intro i
    change fderiv ℝ phi (x,t) (PParabolic.FunctionSpaces.Internal.basisVec i,0) = 0
    rw [hder x hx]
    rfl
  have htime (x : PParabolic.Space n) (hx : x ∈ U) : PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi (x,t) = 0 := by
    change fderiv ℝ phi (x,t) (0,1) = 0
    rw [hder x hx]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
    dsimp only [Pi.zero_apply]
    rw [hzero (x,t) ⟨hx,ht⟩, Real.zero_rpow p.pos.ne', mul_zero]
  · apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
    dsimp only [Pi.zero_apply]
    rw [hzero (x,t) ⟨hx,ht⟩, Real.zero_rpow p.pos.ne', mul_zero]
  · apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
    dsimp only [Pi.zero_apply]
    rw [hgrad x hx, norm_zero, Real.zero_rpow p.pos.ne', mul_zero]
  · apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
    dsimp only [Pi.zero_apply]
    rw [htime x hx, abs_zero, mul_zero]

end Wiener.LocalEnergy.Power
