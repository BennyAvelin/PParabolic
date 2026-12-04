/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Replacement.Order.BoundaryNorm
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.Order.UpperComparison
public import PParabolic.Existence.Rothe.Variational.AffineDerivativeCompactness
public section
noncomputable section
open Set MeasureTheory Filter Wiener
open Wiener.Evolution Wiener.BoundaryTrace
open scoped Topology ENNReal
namespace Wiener.Replacement

private theorem energy_dirichlet_order_shift
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (D : Set (PParabolic.Space n))
    (ho : IsOpen D) (hb : Bornology.IsBounded D) (hl : PParabolic.Analysis.HasLipschitzBoundary D)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) (b T : ℝ) (hbt : b < T)
    (u1 u2 : PParabolic.FunctionSpaces.Evolution.HPath D b T) (z1 z2 : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
    (d1 d2 : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (h1 : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp u1 z1 d1)
    (h2 : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp u2 z2 d2)
    (he1 : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp (fun _ => 0) z1 d1)
    (he2 : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp (fun _ => 0) z2 d2)
    (k : ℝ)
    (htrace : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ xi ∂PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D,
      PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl (z1 t) xi ≤ PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl (z2 t) xi+k)
    (hi : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, u1 (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x ≤ u2 (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x+k) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, u1 t x ≤ u2 t x+k) ∧
      (∫ x, (max (u1 t x-u2 t x-k) 0)^2 ∂PParabolic.FunctionSpaces.spatialMeasure D) = 0 := by
  exact PParabolic.Equation.Internal.Replacement.full_energy_ordered_spatialTrace_shift hn p D ho hb hl hp b T hbt u1 u2 z1 z2 d1 d2 h1 h2 he1 he2 k htrace hi

private theorem energy_dirichlet_uniform_contraction
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (D : Set (PParabolic.Space n))
    (ho : IsOpen D) (hb : Bornology.IsBounded D) (hl : PParabolic.Analysis.HasLipschitzBoundary D)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) (b T : ℝ) (hbt : b < T)
    (u1 u2 : PParabolic.FunctionSpaces.Evolution.HPath D b T) (z1 z2 : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
    (d1 d2 : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (h1 : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp u1 z1 d1)
    (h2 : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp u2 z2 d2)
    (he1 : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp (fun _ => 0) z1 d1)
    (he2 : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp (fun _ => 0) z2 d2) :
    let B := PParabolic.Equation.Internal.Replacement.parabolicTraceNorm hn p D ho hb hl b T z1 z2
      (u1 (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) (u2 (PParabolic.FunctionSpaces.Evolution.initialTime hbt))
    (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, eLpNorm (fun x => u1 t x-u2 t x) ⊤ (PParabolic.FunctionSpaces.spatialMeasure D) ≤ B) ∧
    ∃ (U1 U2 : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) (G1 G2 : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n),
      StronglyMeasurable U1 ∧ StronglyMeasurable U2 ∧
      StronglyMeasurable G1 ∧ StronglyMeasurable G2 ∧
      MemLp U1 p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧ MemLp U2 p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
      MemLp G1 p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧ MemLp G2 p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        ((fun x => U1 (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (u1.interior t : PParabolic.Space n → ℝ)) ∧
        ((fun x => U2 (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (u2.interior t : PParabolic.Space n → ℝ)) ∧
        ((fun x => U1 (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((z1 t).val.fst : PParabolic.Space n → ℝ)) ∧
        ((fun x => U2 (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((z2 t).val.fst : PParabolic.Space n → ℝ)) ∧
        ((fun x => G1 (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((z1 t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n)) ∧
        ((fun x => G2 (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((z2 t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n)) ∧
        PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => U1 (x,t)) (fun x i => G1 (x,t) i) ∧
        PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => U2 (x,t)) (fun x i => G2 (x,t) i)) ∧
      eLpNorm (fun y => U1 y-U2 y) ⊤ (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ≤ B := by
  exact PParabolic.Equation.Internal.Replacement.full_energy_boundary_norm_contraction_with_representatives hn p D ho hb hl hp b T hbt u1 u2 z1 z2 d1 d2 h1 h2 he1 he2

end Wiener.Replacement
