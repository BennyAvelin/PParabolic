/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.Analysis.EssentialLowerLimit
public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.Equation.Weak.TraceFilter
public import PParabolic.FunctionSpaces.API.EnergyWitnessAndLateralAgreement
public import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.Balls
public import PParabolic.Regularity.Degenerate.Plateau.ExistsPlateauLoss
public import PParabolic.Regularity.Degenerate.Plateau.ExistsPlateauLossOfEnergyTrace
public import PParabolic.Regularity.Degenerate.Plateau.ExistsPlateauPersistence
public import PParabolic.Regularity.Degenerate.Plateau.ExistsPlateauPersistenceOfEnergyTrace
public import PParabolic.Regularity.Degenerate.Plateau.HasInitialTraceAtLeastOfContinuousOn
public import PParabolic.Regularity.Degenerate.Plateau.HasPlateauDeficitTraceOfInitialTraceAtLeast
public import PParabolic.Regularity.Degenerate.Plateau.HasPlateauSourceEnergyOfEnergyWitness
public import PParabolic.Supersolutions.API.HasComparisonInitialTraceAtLeast
public import PParabolic.Supersolutions.Classes
public import PParabolic.Supersolutions.LocalEnergy.Degenerate.PlateauPersistence

/-! Comparator solution declarations for Plateau. -/

@[expose] public section

namespace PParabolic.Comparator.Plateau
end PParabolic.Comparator.Plateau

namespace PParabolic

section solution_001

open Set MeasureTheory Filter

open scoped Topology ENNReal

open PParabolic

theorem _root_.PParabolic.Comparator.Plateau.exists_plateau_persistence {n : ℕ} (_hn : 2 ≤ n)
    (p : Exponent) (_hp : 2 < p.val) :
    ∃ κ : ℝ, 0 < κ ∧
      (∀ (x0 : Space n) (R b s S : ℝ), 0 < R → 0 < b → s < S →
        ∀ v : Space n × ℝ → ℝ,
        IsWeakSupersolution p
          (spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S) v →
        (∃ M : ℝ, ∀ᵐ y ∂volume.restrict
          (spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S),
          0 ≤ v y ∧ v y ≤ M) →
        HasInitialTraceAtLeast x0 R b s S v →
        ∀ z : spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S,
          spatialLength (z.val.1-x0) < R/2 →
          z.val.2 < s+κ*b^(2-p.val)*R^p.val →
          (b : EReal) ≤ essLiminf
            (spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S) v z) ∧
      (∀ (x0 : Space n) (R b s S : ℝ), 0 < R → 0 < b → s < S →
        ∀ v : Space n × ℝ → EReal,
        IsSuperparabolic p
          (spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S) v →
        (∀ y ∈ spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S,
          0 ≤ v y) →
        HasComparisonInitialTraceAtLeast x0 R b s S v →
        ∀ z : spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S,
          spatialLength (z.val.1-x0) < R/2 →
          z.val.2 < s+κ*b^(2-p.val)*R^p.val → (b : EReal) ≤ v z.val) := by
  first | exact PParabolic.exists_plateau_persistence | (apply PParabolic.exists_plateau_persistence; all_goals assumption)

end solution_001

end PParabolic

namespace PParabolic.Comparator.Plateau

end PParabolic.Comparator.Plateau

namespace PParabolic

section solution_002

open Set MeasureTheory Filter

open scoped Topology ENNReal

open PParabolic

theorem _root_.PParabolic.Comparator.Plateau.exists_plateau_loss {n : ℕ} (_hn : 2 ≤ n)
    (p : Exponent) (_hp : p.val < 2) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x0 : Space n) (R b s S : ℝ), 0 < R → 0 < b → s < S →
      ∀ v : Space n × ℝ → ℝ,
      IsWeakSupersolution p
        (spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S) v →
      (∃ M : ℝ, ∀ᵐ y ∂volume.restrict
        (spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S),
        0 ≤ v y ∧ v y ≤ M) →
      HasInitialTraceAtLeast x0 R b s S v →
      ∀ z : spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S,
        spatialLength (z.val.1-x0) ≤ R/2 →
        ((b-C*((z.val.2-s)/R^p.val)^(1/(2-p.val)) : ℝ) : EReal) ≤
          essLiminf (spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S) v z := by
  first | exact PParabolic.exists_plateau_loss | (apply PParabolic.exists_plateau_loss; all_goals assumption)

end solution_002

end PParabolic

namespace PParabolic.Comparator.Plateau

end PParabolic.Comparator.Plateau

namespace PParabolic

section solution_003

open Set MeasureTheory Filter

open scoped Topology ENNReal

open PParabolic

theorem _root_.PParabolic.Comparator.Plateau.has_initial_trace_at_least_of_continuousOn {n : ℕ}
    (x0 : Space n) (R b s S : ℝ) (_hR : 0 < R) (_hsS : s < S)
    (v : Space n × ℝ → ℝ)
    (_hv : ContinuousOn v
      (FunctionSpaces.quantitativePhysicalBall x0 R ×ˢ Ico s S))
    (_hbottom : ∀ x ∈ FunctionSpaces.quantitativePhysicalBall x0 R, b ≤ v (x,s)) :
    HasInitialTraceAtLeast x0 R b s S v := by
  first | exact PParabolic.has_initial_trace_at_least_of_continuousOn | (apply PParabolic.has_initial_trace_at_least_of_continuousOn; all_goals assumption)

end solution_003

end PParabolic

namespace PParabolic.Comparator.Plateau

end PParabolic.Comparator.Plateau

namespace PParabolic

section solution_004

open Set MeasureTheory Filter

open scoped Topology ENNReal

open PParabolic

theorem _root_.PParabolic.Comparator.Plateau.has_plateau_deficit_trace_of_initial_trace_at_least {n : ℕ}
    (p : Exponent) (R b s S : ℝ) (_hR : 0 < R) (_hb : 0 < b) (_hsS : s < S)
    (v : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (_hv : IsWeakSupersolutionWith p (euclideanBall R ×ˢ Ioo s S) v G)
    (_hnonneg : ∀ᵐ y ∂volume.restrict (euclideanBall R ×ˢ Ioo s S), 0 ≤ v y)
    (_htrace : HasInitialTraceAtLeast (0 : Space n) R b s S v) :
    Regularity.Internal.LocalEnergy.HasPlateauDeficitTrace R b s S v := by
  first | exact PParabolic.has_plateau_deficit_trace_of_initial_trace_at_least | (apply PParabolic.has_plateau_deficit_trace_of_initial_trace_at_least; all_goals assumption)

end solution_004

end PParabolic

namespace PParabolic.Comparator.Plateau

end PParabolic.Comparator.Plateau

namespace PParabolic

section solution_005

open Set MeasureTheory Filter

open scoped Topology ENNReal

open PParabolic

theorem _root_.PParabolic.Comparator.Plateau.has_plateau_source_energy_of_energy_witness {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsEnergyExponent n p) (R s S : ℝ)
    (P : FunctionSpaces.Evolution.HPath (euclideanBall (n := n) R) s S)
    (z : FunctionSpaces.Evolution.Time s S → Sobolev p (Analysis.isOpen_euclideanBall R))
    (d : FunctionSpaces.Evolution.Time s S →
      FunctionSpaces.Evolution.DirichletDual hn p (Analysis.isOpen_euclideanBall R)
        (Analysis.isBounded_euclideanBall R))
    (_hfull : FunctionSpaces.Evolution.IsEnergyWitness hn p
      (Analysis.isOpen_euclideanBall R) (Analysis.isBounded_euclideanBall R) hp P z d)
    (v : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (_hvalue : ∀ᵐ t ∂FunctionSpaces.Evolution.timeMeasure s S,
      (fun x => v (x,t.val)) =ᵐ[FunctionSpaces.spatialMeasure (euclideanBall R)]
        (P.interior t : Space n → ℝ))
    (_hgradient : ∀ᵐ t ∂FunctionSpaces.Evolution.timeMeasure s S,
      (fun x => G (x,t.val)) =ᵐ[FunctionSpaces.spatialMeasure (euclideanBall R)]
        ((z t).val.snd : Space n → HilbertVec n)) :
    Regularity.Internal.LocalEnergy.HasPlateauSourceEnergy hn p R s S v G := by
  first | exact PParabolic.has_plateau_source_energy_of_energy_witness | (apply PParabolic.has_plateau_source_energy_of_energy_witness; all_goals assumption)

end solution_005

end PParabolic

namespace PParabolic.Comparator.Plateau

end PParabolic.Comparator.Plateau

namespace PParabolic

section solution_006

open Set MeasureTheory Filter

open scoped Topology ENNReal

open PParabolic

theorem _root_.PParabolic.Comparator.Plateau.exists_plateau_persistence_of_energy_trace {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (_hp : 2 < p.val) :
    ∃ κ : ℝ, 0 < κ ∧
      ∀ (x0 : Space n) (R b s S : ℝ), 0 < R → 0 < b → s < S →
      ∀ (v : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
      IsWeakSupersolutionWith p
        (spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S) v G →
      (∃ M : ℝ, ∀ᵐ y ∂volume.restrict
        (spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S),
        0 ≤ v y ∧ v y ≤ M) →
      Regularity.Internal.LocalEnergy.HasPlateauSourceEnergy hn p R s S
        (fun y => v (x0+y.1,y.2)) (fun y => G (x0+y.1,y.2)) →
      -- Deficit-trace premise (manuscript, `suff:persistence`).
      Regularity.Internal.LocalEnergy.HasPlateauDeficitTrace R b s S (fun y => v (x0+y.1,y.2)) →
      ∀ z : spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S,
        spatialLength (z.val.1-x0) < R/2 →
        z.val.2 < s+κ*b^(2-p.val)*R^p.val →
        (b : EReal) ≤ essLiminf
          (spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S) v z := by
  first | exact PParabolic.exists_plateau_persistence_of_energy_trace | (apply PParabolic.exists_plateau_persistence_of_energy_trace; all_goals assumption)

end solution_006

end PParabolic

namespace PParabolic.Comparator.Plateau

end PParabolic.Comparator.Plateau

namespace PParabolic

section solution_007

open Set MeasureTheory Filter

open scoped Topology ENNReal

open PParabolic

theorem _root_.PParabolic.Comparator.Plateau.exists_plateau_loss_of_energy_trace {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (_hp : p.val < 2) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x0 : Space n) (R b s S : ℝ), 0 < R → 0 < b → s < S →
      ∀ (v : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
      IsWeakSupersolutionWith p
        (spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S) v G →
      (∃ M : ℝ, ∀ᵐ y ∂volume.restrict
        (spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S),
        0 ≤ v y ∧ v y ≤ M) →
      Regularity.Internal.LocalEnergy.HasPlateauSourceEnergy hn p R s S
        (fun y => v (x0+y.1,y.2)) (fun y => G (x0+y.1,y.2)) →
      -- Deficit-trace premise (manuscript, `suff:persistence`).
      Regularity.Internal.LocalEnergy.HasPlateauDeficitTrace R b s S (fun y => v (x0+y.1,y.2)) →
      ∀ z : spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S,
        spatialLength (z.val.1-x0) ≤ R/2 →
        ((b-C*((z.val.2-s)/R^p.val)^(1/(2-p.val)) : ℝ) : EReal) ≤
          essLiminf (spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S) v z := by
  first | exact PParabolic.exists_plateau_loss_of_energy_trace | (apply PParabolic.exists_plateau_loss_of_energy_trace; all_goals assumption)

end solution_007

end PParabolic

namespace PParabolic.Comparator.Plateau

end PParabolic.Comparator.Plateau
