/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ForcedFlux.LocalGradientTransfer
public import PParabolic.Regularity.Degenerate.ReplacementFlux.Flux
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.FullComparison
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter
namespace Wiener.Necessity
open Evolution
/-- Original common initial/lateral data identify both homogeneous candidates,
then actual raw value coherence identifies their physical local gradients. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.homogeneous_replacement_gradient_match {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (R : ℝ) (hR : 0 < R) (b T : ℝ) (hbt : b < T) :
    let D := PParabolic.euclideanBall (n := n) (4*R)
    let ho := PParabolic.Analysis.isOpen_euclideanBall (n := n) (4*R)
    let hb := PParabolic.Analysis.isBounded_euclideanBall (n := n) (4*R)
    ∀ (hp : 2*(n:ℝ)/((n:ℝ)+2)<p.val) (u v w : PParabolic.FunctionSpaces.Evolution.HPath D b T),
    (v (PParabolic.FunctionSpaces.Evolution.initialTime hbt)=u (PParabolic.FunctionSpaces.Evolution.initialTime hbt) ∧ PParabolic.FunctionSpaces.Internal.Legacy.Evolution.HasLateralAgreement hn p ho hb hp v u ∧
      ∃ z d, PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp v z d ∧
        PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp (fun _ => 0) z d) →
    (w (PParabolic.FunctionSpaces.Evolution.initialTime hbt)=u (PParabolic.FunctionSpaces.Evolution.initialTime hbt) ∧ PParabolic.FunctionSpaces.Internal.Legacy.Evolution.HasLateralAgreement hn p ho hb hp w u ∧
      ∃ z d, PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp w z d ∧
        PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp (fun _ => 0) z d) →
    ∀ (V W : PParabolic.Space n × ℝ → ℝ) (G H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V G →
    PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p D b T W H →
    (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (v.interior t : PParabolic.Space n → ℝ)) →
    (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (fun x => W (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (w.interior t : PParabolic.Space n → ℝ)) →
    G =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (2*R)) b T] H := by
  dsimp only
  intro hp u v w hv hw V W G H hV hW hsV hsW
  have hpath := PParabolic.Existence.Internal.Replacement.homogeneous_candidate_eq hp hbt u v w hv hw
  subst w
  have hs : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (4*R))] (fun x => W (x,t.val)) := by
    filter_upwards [hsV,hsW] with t ht hs
    exact ht.trans hs.symm
  have hsmV := (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.memLp_on_spaceTime hV.value_memLp).aestronglyMeasurable
  have hsmW : AEStronglyMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => W (y.1,y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (4*R)) b T) :=
    ((PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime (n := n) b T).aestronglyMeasurable_map_iff).mp
      (by rw [PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure]; exact hW.value_aestronglyMeasurable)
  have hlo := PParabolic.Regularity.Internal.Necessity.ae_prod_le_of_ae_sections (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (4*R))) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
    (fun y => V (y.1,y.2.val)) (fun y => W (y.1,y.2.val)) hsmV hsmW
    (hs.mono fun _ ht => ht.mono fun _ hx => hx.le)
  have hhi := PParabolic.Regularity.Internal.Necessity.ae_prod_le_of_ae_sections (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (4*R))) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
    (fun y => W (y.1,y.2.val)) (fun y => V (y.1,y.2.val)) hsmW hsmV
    (hs.mono fun _ ht => ht.mono fun _ hx => hx.ge)
  have he : V =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (4*R)) b T] W := by
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mp
    filter_upwards [hlo,hhi] with y hy hz
    exact le_antisymm hy hz
  exact PParabolic.Regularity.Internal.Necessity.replacement_local_gradient_transfer p R hR b T V W G H hV hW he
end Wiener.Necessity
