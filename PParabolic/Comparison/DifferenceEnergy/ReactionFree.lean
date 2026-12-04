/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.GeneralReference.ReferenceDomain

import PParabolic.Existence.Reaction.LinearizedEnergyIdentity
import PParabolic.FunctionSpaces.TimeDependent.DerivativeSub

/-! # Reaction-free difference energy
The difference of two energy paths satisfies the closed-pair energy identity under the individual paths' energy and distributional time-derivative assumptions.-/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ENNReal

namespace PParabolic.Comparison.Internal

/-- The difference of two actual energy paths has the closed-pair energy identity
without any common reaction premise; the closed-pair construction and uniqueness
follow from the energy-path interface.
-/
theorem reaction_free_difference_energy_identity
    {n : ℕ} (hn : 2 ≤ n) {p : PParabolic.Exponent} (hp₂ : 2 < p.val)
    (D : PParabolic.GeneralReference.ReferenceDomain n) {b τ : ℝ} (hbt : b < τ)
    {W₁ W₂ : PParabolic.FunctionSpaces.Evolution.HPath D.carrier b τ}
    {z₁ z₂ : PParabolic.FunctionSpaces.Evolution.Time b τ →
      PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1}
    {d₁ d₂ : PParabolic.FunctionSpaces.Evolution.Time b τ →
      PParabolic.FunctionSpaces.Evolution.DirichletDual hn p D.geometry.1 D.geometry.2.2.1}
    (hz₁ : MemLp z₁ p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ))
    (hz₂ : MemLp z₂ p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ))
    (hd₁ : MemLp d₁ p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ))
    (hd₂ : MemLp d₂ p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ))
    (hshared₁ : (fun t => PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
      (PParabolic.old_energy_exponent_bridge hn hp₂) (z₁ t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b τ]
        W₁.interior)
    (hshared₂ : (fun t => PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
      (PParabolic.old_energy_exponent_bridge hn hp₂) (z₂ t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b τ]
        W₂.interior)
    (hderiv₁ : PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p
      D.geometry.1 D.geometry.2.2.1 (PParabolic.old_energy_exponent_bridge hn hp₂) W₁ d₁)
    (hderiv₂ : PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p
      D.geometry.1 D.geometry.2.2.1 (PParabolic.old_energy_exponent_bridge hn hp₂) W₂ d₂) :
    Integrable (fun t => (d₁ t - d₂ t) (z₁ t - z₂ t))
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ) ∧
      ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b τ, s.val ≤ t.val →
        (1 / 2 : ℝ) * ‖(W₁ - W₂) t‖ ^ 2 - (1 / 2 : ℝ) * ‖(W₁ - W₂) s‖ ^ 2 =
          ∫ σ, (d₁ σ - d₂ σ) (z₁ σ - z₂ σ)
            ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  let hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val :=
    PParabolic.old_energy_exponent_bridge hn hp₂
  have hshared : (fun t => PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
      hp (z₁ t - z₂ t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b τ]
        (W₁ - W₂).interior := by
    filter_upwards [hshared₁, hshared₂] with t ht₁ ht₂
    rw [PParabolic.FunctionSpaces.DirichletSpace.toValueLp_sub, ht₁, ht₂]
    rfl
  have hdiff := PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative.sub
    hp hderiv₁ hderiv₂ hd₁ hd₂
  exact PParabolic.Existence.Internal.Evolution.raw_energy_identity_of_distributional_derivative
    hp hbt (hz₁.sub hz₂) (hd₁.sub hd₂) hshared hdiff

end PParabolic.Comparison.Internal
end
