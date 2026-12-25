/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.LocalEnergy.Weak.AveragedResidual.BoundedMajorant
public import PParabolic.Regularity.LocalEnergy.Weak.AveragedResidual.SourceResidual
public import PParabolic.Existence.Reaction.IntervalPreservation

/-! The bounded-source residual bridge for the finite-cap comparison argument. -/

public section
noncomputable section
open Set MeasureTheory Filter Wiener Wiener.Evolution
open scoped ENNReal Topology ContDiff

namespace Wiener.Evolution.Penalty

/-- Assuming `hu` is an evolution witness with the source-interval bound
`huInterval`, and `hv`, `hve`, and `hvb` provide the comparison supersolution,
energy, and order bounds, the clipped functions satisfy the bounded-majorant
residual inequality, including the reaction term, on every nonnegative smooth
joint test. -/
private theorem weakMajorant_bounded_source_residual
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) (b T a M : ℝ) (hbt : b < T)
    (ha : 0 ≤ a) (g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ)
    (hg : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T M g)
    (u : PParabolic.FunctionSpaces.Evolution.HPath D b T) (_hu0 : u (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = 0)
    (huInterval : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ u t x ∧ u t x ≤ a)
    (zu : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (du : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp g u zu du)
    (ψ v : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hψa : ∀ z, ψ z ≤ a)
    (hv : PParabolic.IsWeakSupersolution p
      (PParabolic.spaceTimeCylinder D b T) v)
    (hve : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T v G)
    (hvb : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T,
      0 ≤ v z ∧ ψ z ≤ v z) :
    ∃ (U : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T U Gu ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (u.interior t : PParabolic.Space n → ℝ) ∧
        (fun x => Gu (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          ((zu t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n)) ∧
      PParabolic.IsWeakSupersolutionWith p
        (PParabolic.spaceTimeCylinder D b T) (fun z => min (v z) a) Gv ∧
      (∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T,
        ‖U z-min (v z) a‖ ≤ a) ∧
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T),
        (∀ y, 0 ≤ φ.val y) →
        Integrable (fun y => -(U y-min (v y) a)*
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y+
          inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y))
          (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ∧
        Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
          g y.1 y.2 (U (y.1,y.2.val))*φ.val (y.1,y.2.val))
          (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
        (∫ y, -(U y-min (v y) a)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y+
          inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ≤
        ∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T,
          g y.1 y.2 (U (y.1,y.2.val))*φ.val (y.1,y.2.val)
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
  have hmeasure : volume.restrict (PParabolic.spaceTimeCylinder D b T) =
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T := by
    rw [PParabolic.spaceTimeCylinder,PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
      Measure.volume_eq_prod,Measure.prod_restrict]
  have hvb' : ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder D b T),
      0 ≤ v z ∧ ψ z ≤ v z := by
    simpa only [hmeasure] using hvb
  obtain ⟨hvbar,_hEbar,hvbarBounds⟩ :=
    PParabolic.Obstacle.Internal.Evolution.Penalty.weakMajorant_bounded_majorant p ho hb b T a ha ψ v G
      hv hve hψa hvb'
  obtain ⟨U,Gu,Gv,hU,hshare,hvbarRaw,hres⟩ :=
    hu.exists_difference_residual_nonpos hp hbt hg (fun z => min (v z) a) hvbar
  have horder : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      0 ≤ u.interior t x ∧ u.interior t x ≤ a := by
    filter_upwards [Eventually.of_forall (fun t : PParabolic.FunctionSpaces.Evolution.Time b T =>
      huInterval (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))] with t ht
    simpa only [PParabolic.FunctionSpaces.Evolution.HPath.interior] using ht
  have hUtime : MemLp (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => U (y.1,y.2.val))
      p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff).2 hU.value_memLp
  have hUboundTime := PParabolic.Existence.Internal.Evolution.ae_spaceTime_interval_of_slices
    (D := D) (b := b) (T := T) hb u a hUtime.aestronglyMeasurable
      (hshare.mono fun _ ht => ht.1) horder
  have hUbound := (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff
      (P := fun z => 0 ≤ U z ∧ U z ≤ a)).mp hUboundTime
  have hvbarBounds' : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T,
      0 ≤ min (v z) a ∧ min (v z) a ≤ a ∧ ψ z ≤ min (v z) a := by
    simpa only [hmeasure] using hvbarBounds
  have hdiffbound : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T,
      ‖U z-min (v z) a‖ ≤ a := by
    filter_upwards [hUbound,hvbarBounds'] with z hz hbz
    have hnorm : |U z-min (v z) a| ≤ a := by
      rw [abs_le]
      constructor <;> linarith [hz.1,hz.2,hbz.1,hbz.2.1]
    simpa only [Real.norm_eq_abs] using hnorm
  refine ⟨U,Gu,Gv,hU,hshare,hvbarRaw,hdiffbound,?_⟩
  intro φ hφ0
  exact hres φ hφ0

/-- Assuming `huSol` solves the clipped-penalty evolution and `hv`, `hve`, and
`hv0` give the nonnegative comparison supersolution and its local energy, the
source and capped comparison functions satisfy the stated forced residual
inequality. -/
private theorem penalty_solution_bounded_source_residual
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (D : Set (PParabolic.Space n))
    (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) (b T a : ℝ) (hbt : b < T)
    (ha : 0 ≤ a) (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ)
    (hbψ : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a) (N : ℕ) (u : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (huSol : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u)
    (v : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hv : PParabolic.IsWeakSupersolution p
      (PParabolic.spaceTimeCylinder D b T) v)
    (hve : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T v G)
    (hv0 : ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder D b T), 0 ≤ v z) :
    ∃ (zu : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
      (U : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T U Gu ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (u.interior t : PParabolic.Space n → ℝ) ∧
        (fun x => Gu (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          ((zu t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n)) ∧
      PParabolic.IsWeakSupersolutionWith p
        (PParabolic.spaceTimeCylinder D b T) (fun z => min (v z) a) Gv ∧
      (∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T,
        ‖U z-min (v z) a‖ ≤ a) ∧
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T),
        (∀ y, 0 ≤ φ.val y) →
        Integrable (fun y => -(U y-min (v y) a)*
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y+
          inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y))
          (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ∧
        Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
          PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ y.1 y.2 (U (y.1,y.2.val))*φ.val (y.1,y.2.val))
          (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
        (∫ y, -(U y-min (v y) a)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y+
          inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ≤
        ∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T,
          PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ y.1 y.2 (U (y.1,y.2.val))*φ.val (y.1,y.2.val)
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
  have huInterval := PParabolic.Obstacle.Internal.Evolution.Penalty.penalty_solution_source_interval hn p D ho hb hp b T a hbt ha
    ψ hψ hbψ N u huSol
  obtain ⟨hu0,zu,du,hu⟩ := huSol
  have hreaction := PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_bounded_reaction (D := D) (b := b) (T := T)
    N a ha ψ hψ hbψ
  have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T =
      volume.restrict (PParabolic.spaceTimeCylinder D b T) :=
    Measure.prod_restrict D (Ioo b T)
  have hvb : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T,
      0 ≤ v z ∧ (0 : ℝ) ≤ v z := by
    simpa only [hmeasure] using hv0.mono fun _ hz => ⟨hz,hz⟩
  obtain ⟨U,Gu,Gv,hU,hshare,hraw,hbound,hres⟩ :=
    weakMajorant_bounded_source_residual hn p (D := D) ho hb hp b T a ((N : ℝ)*a)
      hbt ha (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) hreaction u hu0 huInterval zu du hu
      (fun _ => 0) v G (fun _ => ha) hv hve hvb
  exact ⟨zu,U,Gu,Gv,hU,hshare,hraw,hbound,hres⟩

end Wiener.Evolution.Penalty
