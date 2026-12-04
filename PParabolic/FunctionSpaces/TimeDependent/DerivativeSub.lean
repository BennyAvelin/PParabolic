/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.TimeDependent.HPathJointRepresentatives
public import PParabolic.FunctionSpaces.GelfandTriple.GelfandEnergyLimit
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution
namespace Wiener.Evolution.HasDistributionalTimeDerivative
end Wiener.Evolution.HasDistributionalTimeDerivative


public section
noncomputable section
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal Topology ContDiff
namespace Wiener.Evolution
variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T M : ℝ}
  {g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ}

private theorem integrable_continuous_time_mul {f : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ}
    (hf : Integrable f (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Integrable (fun t => f t * φ t.val) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ.continuousOn
  exact hf.mul_bdd (hφ.comp continuous_subtype_val).aestronglyMeasurable
    (Eventually.of_forall fun t => hC t.val ⟨t.property.1.le, t.property.2.le⟩)

private theorem integrable_path_inner (u : PParabolic.FunctionSpaces.Evolution.HPath D b T) (v : PParabolic.FunctionSpaces.ValueLp D) :
    Integrable (fun t => inner ℝ (u.interior t) v) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  have hi := (innerSL ℝ v).integrable_comp ((u.memLp_interior 1).integrable le_rfl)
  simpa only [innerSL_apply_apply, real_inner_comm] using hi

/-- Subtraction preserves the original distributional derivative predicate.
Every subtracted integral is proved integrable from the original profiles.
-/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative.sub
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {u₁ u₂ : PParabolic.FunctionSpaces.Evolution.HPath D b T}
    {d₁ d₂ : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (h₁ : PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp u₁ d₁)
    (h₂ : PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp u₂ d₂)
    (hd₁ : MemLp d₁ p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hd₂ : MemLp d₂ p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp (u₁ - u₂) (fun t => d₁ t - d₂ t) := by
  intro v φ hφ hc hs
  have hi₁ := Wiener.Evolution.integrable_continuous_time_mul
    (Wiener.Evolution.integrable_path_inner u₁ (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v))
    (hφ.continuous_deriv (by norm_num))
  have hi₂ := Wiener.Evolution.integrable_continuous_time_mul
    (Wiener.Evolution.integrable_path_inner u₂ (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v))
    (hφ.continuous_deriv (by norm_num))
  have hj₁ := Wiener.Evolution.integrable_continuous_time_mul
    (PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p hd₁ (memLp_const v)) hφ.continuous
  have hj₂ := Wiener.Evolution.integrable_continuous_time_mul
    (PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p hd₂ (memLp_const v)) hφ.continuous
  have he₁ := h₁ v φ hφ hc hs
  have he₂ := h₂ v φ hφ hc hs
  change (∫ t, inner ℝ (u₁.interior t - u₂.interior t)
    (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) = _
  simp_rw [inner_sub_left, sub_mul]
  rw [integral_sub hi₁ hi₂]
  have hright : (∫ t, (d₁ t - d₂ t) v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      (∫ t, d₁ t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) -
      (∫ t, d₂ t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    change (∫ t, (d₁ t v - d₂ t v) * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) = _
    simp_rw [sub_mul]
    exact integral_sub hj₁ hj₂
  rw [hright, he₁, he₂]
  ring
end Wiener.Evolution
