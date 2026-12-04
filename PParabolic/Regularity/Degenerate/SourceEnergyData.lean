/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.TimeDependent.FullEnergy
public import PParabolic.Equation.Weak.RawOpen
public import PParabolic.Analysis.Geometry.EuclideanBall
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Degenerate
end Wiener.LocalEnergy.Degenerate

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Wiener.LocalEnergy.Degenerate
open Wiener.Evolution

/-- The predicate that local source-energy data consist of full Sobolev
profiles, continuous L² paths, L^(p') distributional derivatives, and raw
value/gradient identification. It includes no PDE sign, comparison, estimate,
or order. -/
@[expose] def _root_.PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 * (n : ℝ) / ((n : ℝ)+2) < p.val)
    (A : Set (PParabolic.Space n)) (b T : ℝ)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) : Prop :=
  ∀ (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D),
    IsCompact (closure D) → closure D ⊆ A →
    ∀ a c : ℝ, b < a → a < c → c < T →
      ∃ (P : PParabolic.FunctionSpaces.Evolution.HPath D a c) (z : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.Sobolev p ho)
        (d : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb),
        PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp P z d ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
          (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (P.interior t : PParabolic.Space n → ℝ) ∧
          (fun x => G (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
            ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n))
end Wiener.LocalEnergy.Degenerate
