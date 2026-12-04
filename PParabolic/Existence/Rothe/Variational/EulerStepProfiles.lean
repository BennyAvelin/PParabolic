/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.TimeDependent.StepProfiles
public import PParabolic.Existence.Rothe.Variational.EulerPowerBounds
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletBanach
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution


/-! Actual constant time profiles of the same original-reaction Euler chain.
No affine path, distributional derivative, or limiting evolution is asserted. -/

@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace Wiener.Evolution

variable {n : ℕ} {D : Set (PParabolic.Space n)} {b T : ℝ}

/-- The H profile takes the next Euler knot throughout its literal source cell. -/
def _root_.PParabolic.Existence.Internal.Evolution.eulerHStepProfile (hbt : b < T) {K : ℕ} (hK : 0 < K)
    (u : Fin (K + 1) → PParabolic.FunctionSpaces.ValueLp D) : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.ValueLp D :=
  PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK (fun k => u k.succ)

@[simp] theorem _root_.PParabolic.Existence.Internal.Evolution.eulerHStepProfile_apply (hbt : b < T) {K : ℕ} (hK : 0 < K)
    (u : Fin (K + 1) → PParabolic.FunctionSpaces.ValueLp D) (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
    PParabolic.Existence.Internal.Evolution.eulerHStepProfile hbt hK u t = u (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hK t).succ := rfl

variable (hn : 2 ≤ n) (ho : IsOpen D) (hb : Bornology.IsBounded D) (p : PParabolic.Exponent)

/-- Source V and dual step profiles with integral estimates from an actual Euler chain.
Constants precede the interval, mesh, arbitrary H initial datum, and real reaction bound.
The literal equations and the action on every V test use the same witnesses. -/
private theorem exists_uniform_euler_step_profile_estimate_constants :
    ∃ C₁ C Cδ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C ∧ 0 ≤ Cδ ∧
      ∀ (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
      (_hDboundary : PParabolic.Analysis.HasLipschitzBoundary D) (b T : ℝ) (hbt : b < T)
      (q : PParabolic.FunctionSpaces.ValueLp D) (M : ℝ) (g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ),
      PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T M g → ∀ (K : ℕ) (hK : 0 < K),
      ∃ (u : Fin (K + 1) → PParabolic.FunctionSpaces.ValueLp D) (w : Fin K → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
        (d : Fin K → StrongDual ℝ (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)),
        PParabolic.Existence.Internal.IsFiniteDirichletEulerChain hn ho hb p hp (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K) q
          (PParabolic.Existence.Internal.Evolution.uniformCellReaction hbt hK g) u ∧
        (∀ k, u k.succ = (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w k)) hp) ∧
          PParabolic.Existence.Internal.SatisfiesDirichletEulerEquation hn ho hb p hp (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K)
            (u k.castSucc) (PParabolic.Existence.Internal.Evolution.uniformCellReaction hbt hK g k) (w k)) ∧
        (∀ k v, d k v = (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K)⁻¹ *
          inner ℝ (u k.succ - u k.castSucc) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp))) ∧
        (∀ k v, d k v +
          (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((w k).gradientLp x)) (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
          ∫ x, (∫ τ, g x τ (u k.succ x) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
            (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ)) /
            PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K *
            (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) ∧
        (∀ t, (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK w t)) hp) = PParabolic.Existence.Internal.Evolution.eulerHStepProfile hbt hK u t) ∧
        (∀ t v, PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK d t v = (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K)⁻¹ *
          inner ℝ (u (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hK t).succ -
            u (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hK t).castSucc) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp))) ∧
        (∀ r : ℝ≥0∞, MemLp (PParabolic.Existence.Internal.Evolution.eulerHStepProfile hbt hK u) r (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
          MemLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK w) r (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
          MemLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK d) r (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) ∧
        (∀ t, ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK d t‖ ≤
          ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK w t‖ ^ (p.val - 1) + C₁ * |M|) ∧
        (∀ t, ‖PParabolic.Existence.Internal.Evolution.eulerHStepProfile hbt hK u t‖ ^ 2 ≤
          ‖q‖ ^ 2 + C * (T - b) * |M| ^ p.conjugate) ∧
        (∑ k : Fin K, ‖u k.succ - u k.castSucc‖ ^ 2) ≤
          ‖q‖ ^ 2 + C * (T - b) * |M| ^ p.conjugate ∧
        (∫ t, ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK w t‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
          ‖q‖ ^ 2 + C * (T - b) * |M| ^ p.conjugate ∧
        (∫ t, ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK d t‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
          Cδ * (‖q‖ ^ 2 + (T - b) * |M| ^ p.conjugate) := by
  obtain ⟨C₁, C, Cδ, hC₁, hC, hCδ, hE⟩ :=
    PParabolic.Existence.Internal.Evolution.exists_uniform_euler_power_estimate_constants hn ho hb p
  refine ⟨C₁, C, Cδ, hC₁, hC, hCδ, ?_⟩
  intro hp hDboundary b T hbt q M g hg K hK
  obtain ⟨u, w, d, hu, hw, hd, hnorm, hH, hJ, hV, hD⟩ :=
    hE hp hDboundary b T hbt q M g hg K hK
  refine ⟨u, w, d, hu, hw, hd, ?_, ?_, ?_, ?_, ?_, ?_, hJ, ?_, ?_⟩
  · intro k v
    rw [hd]
    have he := (hw k).2 v
    rw [← (hw k).1] at he
    simpa only [PParabolic.Existence.Internal.Evolution.uniformCellReaction_eq] using he
  · intro t
    exact ((hw (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hK t)).1).symm
  · intro t v
    exact hd (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hK t) v
  · intro r
    exact ⟨PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hbt hK (fun k => u k.succ) r,
      PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hbt hK w r, PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hbt hK d r⟩
  · intro t
    exact hnorm (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hK t)
  · intro t
    exact hH (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hK t).succ
  · rw [PParabolic.FunctionSpaces.Internal.Evolution.integral_norm_rpow_uniformStepProfile]
    exact hV
  · rw [PParabolic.FunctionSpaces.Internal.Evolution.integral_norm_rpow_uniformStepProfile]
    exact hD

end Wiener.Evolution
end
