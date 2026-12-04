/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.ShiftedDualProfileSource
public import PParabolic.FunctionSpaces.Sobolev.Replacement.FullGradient
public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal ContDiff
open Wiener.Evolution
namespace Wiener.Replacement

private theorem source_shifted_dual_full_lifting_contract (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (hn : 2 ≤ n)
      (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D),
      ContDiff ℝ 1 (PParabolic.Equation.pFlux (n := n) p) ∧
      fderiv ℝ (PParabolic.Equation.pFlux (n := n) p) 0 = 0 ∧
      (∀ ξ : PParabolic.HilbertVec n, ξ ≠ 0 → ∀ h : PParabolic.HilbertVec n,
        fderiv ℝ (PParabolic.Equation.pFlux p) ξ h = ‖ξ‖^(p.val-2) • h +
          ((p.val-2) * ‖ξ‖^(p.val-4) * inner ℝ ξ h) • ξ) ∧
      (∀ ξ : PParabolic.HilbertVec n, ‖fderiv ℝ (PParabolic.Equation.pFlux p) ξ‖ ≤ (p.val-1)*‖ξ‖^(p.val-2)) ∧
      (∀ b c : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D),
        ‖PParabolic.Equation.Internal.pFluxLp p b-PParabolic.Equation.Internal.pFluxLp p c‖ ≤ C*(‖b‖+‖c‖)^(p.val-2)*‖b-c‖) ∧
      Continuous (PParabolic.Equation.Internal.pFluxLp (μ := PParabolic.FunctionSpaces.spatialMeasure D) (n := n) p) ∧
      ‖PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual (hn := hn) (p := p) (ho := ho) (hb := hb)‖ ≤ 1 ∧
      ∀ (b T : ℝ) (_hbt : b < T)
        (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho),
        MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) →
        let a := fun t => (z t).val.snd
        MemLp a p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
        (∃ g : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T),
          ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
            (fun x => g (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (z t).val.snd) ∧
        ∀ w : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
        let F := fun t => PParabolic.Equation.Internal.pFluxLp p (a t + w.gradientLp) - PParabolic.Equation.Internal.pFluxLp p (a t)
        let K := PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual (hn := hn) (p := p) (ho := ho) (hb := hb)
        AEStronglyMeasurable F (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
        MemLp F p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
        MemLp (fun t => K (F t)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
        (∀ t, ‖F t‖ ≤ C*(‖a t‖^(p.val-1)+‖w‖^(p.val-1))) ∧
        ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val < t.val →
          Integrable (fun r => K (F r)) (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
          (∀ φ : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
            ((t.val-s.val)⁻¹ • ∫ r, K (F r) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) φ =
              (t.val-s.val)⁻¹ * ∫ r, ∫ x,
                inner ℝ (PParabolic.Equation.pFlux p (a r x+w.gradientLp x)-PParabolic.Equation.pFlux p (a r x))
                  (φ.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
          ‖(t.val-s.val)⁻¹ • ∫ r, K (F r) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t‖ ≤
            C * (t.val-s.val)⁻¹ * ∫ r, (‖a r‖^(p.val-1)+‖w‖^(p.val-1))
              ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  obtain ⟨C, hC, hcontract⟩ := PParabolic.Existence.Internal.Replacement.source_shifted_dual_profile_contract p hp
  refine ⟨C, hC, ?_⟩
  intro n hn D ho hb
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hcontract n hn D ho hb
  refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_⟩
  intro b T hbt z hz
  have hg : MemLp (fun t => (z t).val.snd) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    (PParabolic.Sobolev.gradientContinuousLinearMap (p := p) (ho := ho)).comp_memLp' hz
  exact ⟨hg, PParabolic.FunctionSpaces.Internal.Replacement.exists_full_joint_gradient hb z hz, h8 b T hbt _ hg⟩

end Wiener.Replacement
