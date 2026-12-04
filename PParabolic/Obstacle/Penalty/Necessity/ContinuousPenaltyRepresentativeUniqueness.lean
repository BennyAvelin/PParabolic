/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Penalty.SmoothTranslations
public import PParabolic.Obstacle.Penalty.PenalizationContinuityForWienerCriteria
public import PParabolic.Obstacle.Penalty.Sufficiency.JointRepresentative
public import PParabolic.Supersolutions.LocalEnergy.Weak.CanonicalSource
public import PParabolic.Obstacle.Penalty.Necessity.ContinuousPenaltySupremum
public import PParabolic.Obstacle.Penalty.Degenerate.PenaltyStabilization
public import PParabolic.Supersolutions.RieszMeasure.SourceSupport
public import PParabolic.Obstacle.Penalty.ContinuationObstacle
public import PParabolic.Obstacle.Penalty.ContinuousBallObstacle
public import PParabolic.Obstacle.Penalty.NecessityPositivePartContinuation
public import PParabolic.Obstacle.Penalty.WeakMajorant
public import PParabolic.Supersolutions.ConstantFutureExtension
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Evolution
open Wiener.Evolution.Penalty
open scoped Topology ENNReal

private theorem ae_cylinder_le_of_sections {n : ℕ}
    (D : Set (PParabolic.Space n)) (b T : ℝ) (v w : PParabolic.Space n × ℝ → ℝ)
    (hv : AEStronglyMeasurable v (volume.restrict (PParabolic.spaceTimeCylinder D b T)))
    (hw : AEStronglyMeasurable w (volume.restrict (PParabolic.spaceTimeCylinder D b T)))
    (hs : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, v (x,t.val) ≤ w (x,t.val)) :
    ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder D b T), v z ≤ w z := by
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T =
      volume.restrict (PParabolic.spaceTimeCylinder D b T) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
    rfl
  have hvm : AEStronglyMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => v (y.1,y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime (n := n) b T).aestronglyMeasurable_map_iff.mp
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure,hμ]
    exact hv
  have hwm : AEStronglyMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => w (y.1,y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime (n := n) b T).aestronglyMeasurable_map_iff.mp
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure,hμ]
    exact hw
  have hprod := PParabolic.Regularity.Internal.Necessity.ae_prod_le_of_ae_sections (PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
    (fun y => v (y.1,y.2.val)) (fun y => w (y.1,y.2.val)) hvm hwm hs
  rw [← hμ]
  exact PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mp hprod

/-- Two continuous physical representatives of one energy path agree at
all interior points, not merely almost everywhere. -/
private theorem continuous_representatives_of_same_energy_path_private {n : ℕ}
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (b T : ℝ)
    (P : PParabolic.FunctionSpaces.Evolution.HPath D b T) (u v : PParabolic.Space n × ℝ → ℝ)
    (hu : ContinuousOn u (PParabolic.spaceTimeCylinder D b T))
    (hv : ContinuousOn v (PParabolic.spaceTimeCylinder D b T))
    (hurep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (P.interior t : PParabolic.Space n → ℝ))
    (hvrep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => v (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (P.interior t : PParabolic.Space n → ℝ)) :
    EqOn u v (PParabolic.spaceTimeCylinder D b T) := by
  let Q := PParabolic.spaceTimeCylinder D b T
  have hQ : IsOpen Q := hD.prod isOpen_Ioo
  have hum : AEStronglyMeasurable u (volume.restrict Q) := hu.aestronglyMeasurable hQ.measurableSet
  have hvm : AEStronglyMeasurable v (volume.restrict Q) := hv.aestronglyMeasurable hQ.measurableSet
  have hs : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      u (x,t.val) = v (x,t.val) := by
    filter_upwards [hurep,hvrep] with t ht ht'
    exact ht.trans ht'.symm
  have hlo := ae_cylinder_le_of_sections D b T u v hum hvm (hs.mono fun _ h => h.mono fun _ he => he.le)
  have hhi := ae_cylinder_le_of_sections D b T v u hvm hum (hs.mono fun _ h => h.mono fun _ he => he.ge)
  have he : u =ᵐ[volume.restrict Q] v := by
    filter_upwards [hlo,hhi] with z hz hz'
    exact le_antisymm hz hz'
  exact Measure.eqOn_open_of_ae_eq he hQ hu hv
/-- Assuming `hP` and `hQ` are energy solutions for the same zero-data clipped
penalty problem, and `hu`, `hv`, `hurep`, and `hvrep` give continuous
representatives of their paths, the representatives agree on the open cylinder. -/
theorem _root_.PParabolic.Obstacle.Internal.Necessity.continuous_penalty_representatives_unique {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (b T a : ℝ) (hbt : b < T) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ)
    (hψb : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a) (N : ℕ)
    (P Q : PParabolic.FunctionSpaces.Evolution.HPath D b T) (u v : PParabolic.Space n × ℝ → ℝ)
    (hP : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p hD hDb hp hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) P)
    (hQ : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p hD hDb hp hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) Q)
    (hu : ContinuousOn u (PParabolic.spaceTimeCylinder D b T))
    (hv : ContinuousOn v (PParabolic.spaceTimeCylinder D b T))
    (hurep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (P.interior t : PParabolic.Space n → ℝ))
    (hvrep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => v (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (Q.interior t : PParabolic.Space n → ℝ)) :
    EqOn u v (PParabolic.spaceTimeCylinder D b T) := by
  have hg := PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_bounded_reaction (D := D) (b := b) (T := T) N a ha ψ hψ hψb
  have he : P = Q := PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution.eq hp hbt hg hP hQ
  apply Wiener.Necessity.continuous_representatives_of_same_energy_path_private D hD b T Q u v hu hv
  · simpa only [he] using hurep
  · exact hvrep
end Wiener.Necessity
