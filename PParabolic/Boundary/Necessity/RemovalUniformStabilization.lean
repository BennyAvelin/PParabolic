/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Necessity.RemovalPenaltyConvergence
public import PParabolic.Capacity.CompactCapacity
import PParabolic.Capacity.WholeSpace.WholeSpaceStabilization
public import PParabolic.Boundary.Necessity.ForcedDifference
import PParabolic.Boundary.Necessity.RemovalRetainedObstacleComposition
public import PParabolic.Boundary.Barriers.Degenerate.Reception.Endpoints
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set Filter Wiener
open Wiener.Evolution Wiener.Evolution.Penalty
open scoped Topology

/-- The three original ball penalties have their canonical locally uniform
limits in the prescribed ball continuation. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.removal_three_ball_penalty_limits
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (R : ℝ) (hR : 0 < R) (b c a : ℝ) (hbc : b < c) (ha : 0 ≤ a)
    (ψ φ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ) (hφ : Continuous φ)
    (hcψ : HasCompactSupport ψ) (hcφ : HasCompactSupport φ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hsφ : tsupport φ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hψbounds : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (hφbounds : ∀ z, 0 ≤ φ z ∧ φ z ≤ a) :
    let Ω := PParabolic.Analysis.Comparison.continuationCylinder R b
    let Good := fun ξ : PParabolic.Space n × ℝ → ℝ =>
      ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val,
      ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R b,
      ∃ u : ℕ → PParabolic.Space n × ℝ → ℝ,
      ∃ U : PParabolic.Space n × ℝ → ℝ,
        (∀ j T (hT : b < T),
          PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
            (PParabolic.Analysis.isBounded_euclideanBall R) hpE hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ξ)
            (paths j T hT)) ∧
        (∀ j T (hT : b < T),
          ContinuousOn (u j) (closure (PParabolic.euclideanBall R) ×ˢ Icc b T) ∧
          (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
            (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
              (PParabolic.FunctionSpaces.Evolution.HPath.interior (paths j T hT) t : PParabolic.Space n → ℝ))) ∧
        (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ Ω →
          TendstoUniformlyOn (fun j z => u j z) U atTop K) ∧
        (∀ z ∈ Ω,
          PParabolic.Analysis.Comparison.lowerRegularization Ω (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ξ) z =
            (U z : EReal))
    Good ψ ∧ Good φ ∧ Good (fun z => max (ψ z) (φ z)) := by
  have hsupport : tsupport (fun z => max (ψ z) (φ z)) ⊆ tsupport ψ ∪ tsupport φ := by
    apply closure_minimal
    · exact (Function.support_max ψ φ).trans (union_subset_union subset_closure subset_closure)
    · exact (isClosed_tsupport ψ).union (isClosed_tsupport φ)
  have hcompact : HasCompactSupport (fun z => max (ψ z) (φ z)) :=
    (hcψ.union hcφ).of_isClosed_subset (isClosed_tsupport (fun z => max (ψ z) (φ z))) hsupport
  have hsub : tsupport (fun z => max (ψ z) (φ z)) ⊆
      PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c :=
    hsupport.trans (union_subset hsψ hsφ)
  refine ⟨PParabolic.Capacity.Internal.Legacy.Necessity.continuous_obstacle_penalties_converge_to_reduction hn p hp R hR b c a hbc ha
      ψ hψ hcψ hsψ hψbounds,
    PParabolic.Capacity.Internal.Legacy.Necessity.continuous_obstacle_penalties_converge_to_reduction hn p hp R hR b c a hbc ha
      φ hφ hcφ hsφ hφbounds, ?_⟩
  apply PParabolic.Capacity.Internal.Legacy.Necessity.continuous_obstacle_penalties_converge_to_reduction hn p hp R hR b c a hbc ha
    (fun z => max (ψ z) (φ z)) (hψ.max hφ) hcompact hsub
  intro z
  exact ⟨le_max_of_le_left (hψbounds z).1, max_le (hψbounds z).2 (hφbounds z).2⟩
end Wiener.Necessity

open Set MeasureTheory Filter Wiener Wiener.Evolution
open scoped ENNReal Topology
namespace Wiener.Necessity
open Wiener.Evolution.Penalty Wiener.LocalEnergy.Weak
theorem _root_.PParabolic.Boundary.Internal.Necessity.removal_ball_raw_reactions_and_source_capacity
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (R b T a tstar : ℝ) (hR : 0 < R) (hbt : b < T) (ha : 0 < a)
    (ψ φ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ) (hφ : Continuous φ)
    (hcψ : HasCompactSupport ψ) (hcφ : HasCompactSupport φ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)
    (hsφ : tsupport φ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)
    (hψbounds : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a)
    (hφbounds : ∀ y, 0 ≤ φ y ∧ φ y ≤ a)
    (hend : ∀ y, tstar < y.2 → φ y = 0) (j : ℕ) :
    let D := PParabolic.euclideanBall (n := n) R
    let Q := PParabolic.spaceTimeCylinder D b T
    ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val,
    ∃ (u z v : PParabolic.FunctionSpaces.Evolution.HPath D b T) (U Z V : PParabolic.Space n × ℝ → ℝ)
      (GU GZ GV : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
        hpE hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) u ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
        hpE hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) φ) z ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
        hpE hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) (fun y => max (ψ y) (φ y))) v ∧
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T U GU ∧
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T Z GZ ∧
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V GV ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (u.interior t : PParabolic.Space n → ℝ) ∧
        (fun x => Z (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (z.interior t : PParabolic.Space n → ℝ) ∧
        (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (v.interior t : PParabolic.Space n → ℝ)) ∧
      (∀ η : PParabolic.Analysis.smoothTestSubmodule Q,
        (∫ y in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U GU η y) =
          ∫ y in Q, ((j+1:ℕ) : ℝ) * max (ψ y - max (U y) 0) 0 * η.val y) ∧
      (∀ η : PParabolic.Analysis.smoothTestSubmodule Q,
        (∫ y in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p Z GZ η y) =
          ∫ y in Q, ((j+1:ℕ) : ℝ) * max (φ y - max (Z y) 0) 0 * η.val y) ∧
      (∀ η : PParabolic.Analysis.smoothTestSubmodule Q,
        (∫ y in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V GV η y) =
          ∫ y in Q, ((j+1:ℕ) : ℝ) * max (max (ψ y) (φ y) - max (V y) 0) 0 * η.val y) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        U (x,t.val) ≤ V (x,t.val) ∧ Z (x,t.val) ≤ V (x,t.val) ∧
        ((j+1:ℕ) : ℝ) * max (max (ψ (x,t.val)) (φ (x,t.val)) - max (V (x,t.val)) 0) 0 ≤
          ((j+1:ℕ) : ℝ) * max (ψ (x,t.val) - max (U (x,t.val)) 0) 0 +
          ((j+1:ℕ) : ℝ) * max (φ (x,t.val) - max (Z (x,t.val)) 0) 0 ∧
        (tstar < t.val →
          ((j+1:ℕ) : ℝ) * max (max (ψ (x,t.val)) (φ (x,t.val)) - max (V (x,t.val)) 0) 0 ≤
            ((j+1:ℕ) : ℝ) * max (ψ (x,t.val) - max (U (x,t.val)) 0) 0)) ∧
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 0 ≤ V y-U y) ∧
      MemLp (fun y => ((j+1:ℕ) : ℝ) * max (φ y-max (Z y) 0) 0)
        (⊤ : ℝ≥0∞) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ∧
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 0 ≤ ((j+1:ℕ) : ℝ) * max (φ y-max (Z y) 0) 0) ∧
      MemLp (fun y => ((j+1:ℕ) : ℝ) * max (max (ψ y) (φ y)-max (V y) 0) 0 -
        ((j+1:ℕ) : ℝ) * max (ψ y-max (U y) 0) 0) p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ∧
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T,
        ((j+1:ℕ) : ℝ) * max (max (ψ y) (φ y)-max (V y) 0) 0 -
          ((j+1:ℕ) : ℝ) * max (ψ y-max (U y) 0) 0 ≤
            ((j+1:ℕ) : ℝ) * max (φ y-max (Z y) 0) 0) ∧
      (∀ η : PParabolic.Analysis.smoothTestSubmodule Q,
        (∫ y, -(V y-U y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
          inner ℝ (PParabolic.Equation.pFlux p (GV y)-PParabolic.Equation.pFlux p (GU y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) =
        ∫ y, (((j+1:ℕ) : ℝ) * max (max (ψ y) (φ y)-max (V y) 0) 0 -
          ((j+1:ℕ) : ℝ) * max (ψ y-max (U y) 0) 0)*η.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ∧
      (∀ η : PParabolic.Analysis.smoothTestSubmodule Q, (∀ y, 0 ≤ η.val y) →
        (∀ y ∈ tsupport η.val, tstar < y.2) →
        (∫ y, -(V y-U y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
          inner ℝ (PParabolic.Equation.pFlux p (GV y)-PParabolic.Equation.pFlux p (GU y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ≤ 0) ∧
      (∀ η : PParabolic.Analysis.smoothTestSubmodule Q, (∀ y, 0 ≤ η.val y) →
        (∫ y, -(V y-U y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
          inner ℝ (PParabolic.Equation.pFlux p (GV y)-PParabolic.Equation.pFlux p (GU y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ≤
        ∫ y, (((j+1:ℕ):ℝ)*max (φ y-max (Z y) 0) 0)*η.val y
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        (x,t.val) ∉ tsupport φ →
        ((j+1:ℕ):ℝ)*max (max (ψ (x,t.val)) (φ (x,t.val)) - max (V (x,t.val)) 0) 0 ≤
          ((j+1:ℕ):ℝ)*max (ψ (x,t.val) - max (U (x,t.val)) 0) 0) ∧
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T,
        (0 ≤ U y ∧ U y ≤ a) ∧ (0 ≤ Z y ∧ Z y ≤ a) ∧ (0 ≤ V y ∧ V y ≤ a)) ∧
      (∀ y, 0 ≤ ((j+1:ℕ):ℝ)*max (φ y-max (Z y) 0) 0 ∧
        ((j+1:ℕ):ℝ)*max (φ y-max (Z y) 0) 0 ≤ ((j+1:ℕ):ℝ)*a) ∧
      (∀ y, y ∉ tsupport φ → ((j+1:ℕ):ℝ)*max (φ y-max (Z y) 0) 0 = 0) ∧
      (∫⁻ y, ENNReal.ofReal (((j+1:ℕ):ℝ)*max (φ y-max (Z y) 0) 0)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ≤
        PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp2)
          ⟨R,b,T,a,tsupport φ,hR,hbt,ha,hcφ,hsφ⟩ := by
  obtain ⟨hpE,u,z,v,U,Z,V,GU,GZ,GV,hu,hz,hv,hEU,hEZ,hEV,hsections,
      heqU,heqZ,heqV,horder,hpositive,hZlp,hZnonneg,hflp,hfle,hweak,hunforced⟩ :=
    PParabolic.Boundary.Internal.Necessity.removal_penalty_raw_unforced_source hn p hp2 R b T a tstar hR hbt ha.le
      ψ φ hψ hφ hψbounds hφbounds hend (j+1)
  have hZ : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => Z (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
        (z.interior t : PParabolic.Space n → ℝ) := by
    filter_upwards [hsections] with t ht
    exact ht.2.1
  have hcap := PParabolic.Boundary.Internal.Necessity.removal_raw_penalty_source_capacity_bound hn p hp2 R b T a hR hbt ha
    φ hφ hcφ hsφ hφbounds j hpE z hz Z GZ hEZ hZ
  have hforced (η : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T))
      (hη : ∀ y, 0 ≤ η.val y) :
      (∫ y, -(V y-U y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
        inner ℝ (PParabolic.Equation.pFlux p (GV y)-PParabolic.Equation.pFlux p (GU y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R) b T) ≤
      ∫ y, (((j+1:ℕ):ℝ)*max (φ y-max (Z y) 0) 0)*η.val y
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R) b T := by
    let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) R) b T
    let : IsFiniteMeasure (volume.restrict (PParabolic.euclideanBall (n := n) R)) :=
      isFiniteMeasure_restrict.mpr (PParabolic.Analysis.isBounded_euclideanBall (n := n) R).measure_lt_top.ne
    let : IsFiniteMeasure μ := by
      change IsFiniteMeasure ((volume.restrict (PParabolic.euclideanBall (n := n) R)).prod (volume.restrict (Ioo b T)))
      infer_instance
    have hηp : MemLp η.val p.q μ :=
      η.property.1.continuous.memLp_of_hasCompactSupport η.property.2.1
    have hη1 : MemLp η.val 1 μ :=
      η.property.1.continuous.memLp_of_hasCompactSupport η.property.2.1
    let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
    have hi := hflp.integrable_mul hηp
    have hj := hZlp.integrable_mul hη1
    rw [hweak η]
    apply integral_mono_ae hi hj
    filter_upwards [hfle] with y hy
    exact mul_le_mul_of_nonneg_right hy (hη y)
  have hoff : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
      (x,t.val) ∉ tsupport φ →
      ((j+1:ℕ):ℝ)*max (max (ψ (x,t.val)) (φ (x,t.val)) - max (V (x,t.val)) 0) 0 ≤
        ((j+1:ℕ):ℝ)*max (ψ (x,t.val) - max (U (x,t.val)) 0) 0 := by
    filter_upwards [horder] with t ht
    filter_upwards [ht] with x hx hnot
    have hzero : φ (x,t.val) = 0 := image_eq_zero_of_notMem_tsupport hnot
    rw [hzero, max_eq_left (hψbounds (x,t.val)).1]
    exact mul_le_mul_of_nonneg_left
      (max_le_max (sub_le_sub_left (max_le_max hx.1 le_rfl) _) le_rfl)
      (Nat.cast_nonneg (j+1))
  have hU : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
        (u.interior t : PParabolic.Space n → ℝ) := by
    filter_upwards [hsections] with t ht
    exact ht.1
  have hV : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
        (v.interior t : PParabolic.Space n → ℝ) := by
    filter_upwards [hsections] with t ht
    exact ht.2.2
  have hsupport : tsupport (fun y => max (ψ y) (φ y)) ⊆ tsupport ψ ∪ tsupport φ := by
    apply closure_minimal
    · exact (Function.support_max ψ φ).trans (union_subset_union subset_closure subset_closure)
    · exact (isClosed_tsupport ψ).union (isClosed_tsupport φ)
  have hcχ : HasCompactSupport (fun y => max (ψ y) (φ y)) :=
    (hcψ.union hcφ).of_isClosed_subset (isClosed_tsupport (fun y => max (ψ y) (φ y))) hsupport
  have hsχ : tsupport (fun y => max (ψ y) (φ y)) ⊆
      PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T := hsupport.trans (union_subset hsψ hsφ)
  have hχa (y : PParabolic.Space n × ℝ) : 0 ≤ max (ψ y) (φ y) ∧ max (ψ y) (φ y) ≤ a :=
    ⟨le_max_of_le_left (hψbounds y).1, max_le (hψbounds y).2 (hφbounds y).2⟩
  have hUbounds := PParabolic.Boundary.Internal.Necessity.removal_actual_raw_penalty_bounds hn p hp2 R b T a hR hbt ha.le
    ψ hψ hcψ hsψ hψbounds (j+1) hpE u hu U GU hEU hU
  have hZbounds := PParabolic.Boundary.Internal.Necessity.removal_actual_raw_penalty_bounds hn p hp2 R b T a hR hbt ha.le
    φ hφ hcφ hsφ hφbounds (j+1) hpE z hz Z GZ hEZ hZ
  have hVbounds := PParabolic.Boundary.Internal.Necessity.removal_actual_raw_penalty_bounds hn p hp2 R b T a hR hbt ha.le
    (fun y => max (ψ y) (φ y)) (hψ.max hφ) hcχ hsχ hχa (j+1) hpE v hv V GV hEV hV
  have hallbounds : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R) b T,
      (0 ≤ U y ∧ U y ≤ a) ∧ (0 ≤ Z y ∧ Z y ≤ a) ∧ (0 ≤ V y ∧ V y ≤ a) := by
    filter_upwards [hUbounds,hZbounds,hVbounds] with y h1 h2 h3
    exact ⟨h1,h2,h3⟩
  have hreact (y : PParabolic.Space n × ℝ) :
      0 ≤ ((j+1:ℕ):ℝ)*max (φ y-max (Z y) 0) 0 ∧
      ((j+1:ℕ):ℝ)*max (φ y-max (Z y) 0) 0 ≤ ((j+1:ℕ):ℝ)*a := by
    have hnon : (0:ℝ) ≤ (j+1:ℕ) := Nat.cast_nonneg (j+1)
    have hmax : max (φ y-max (Z y) 0) 0 ≤ a := by
      apply max_le
      · linarith [le_max_right (Z y) 0, (hφbounds y).2]
      · exact ha.le
    exact ⟨mul_nonneg hnon (le_max_right _ _), mul_le_mul_of_nonneg_left hmax hnon⟩
  have hreactoff (y : PParabolic.Space n × ℝ) (hy : y ∉ tsupport φ) :
      ((j+1:ℕ):ℝ)*max (φ y-max (Z y) 0) 0 = 0 := by
    have hz : φ y = 0 := image_eq_zero_of_notMem_tsupport hy
    have hmax : max (φ y-max (Z y) 0) 0 = 0 := by
      apply max_eq_right
      linarith [le_max_right (Z y) 0]
    rw [hmax, mul_zero]
  exact ⟨hpE,u,z,v,U,Z,V,GU,GZ,GV,hu,hz,hv,hEU,hEZ,hEV,hsections,
    heqU,heqZ,heqV,horder,hpositive,hZlp,hZnonneg,hflp,hfle,hweak,hunforced,hforced,
    hoff,hallbounds,hreact,hreactoff,hcap⟩
end Wiener.Necessity

namespace Wiener.Necessity
open Wiener.Evolution.Penalty Wiener.LocalEnergy.Weak

private theorem removal_identification_ae_sections {n : ℕ}
    (D : Set (PParabolic.Space n)) (b T : ℝ) (f g : PParabolic.Space n × ℝ → ℝ)
    (hf : AEStronglyMeasurable f (volume.restrict (PParabolic.spaceTimeCylinder D b T)))
    (hg : AEStronglyMeasurable g (volume.restrict (PParabolic.spaceTimeCylinder D b T)))
    (hfg : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => f (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => g (x,t.val)) :
    f =ᵐ[volume.restrict (PParabolic.spaceTimeCylinder D b T)] g := by
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T =
      volume.restrict (PParabolic.spaceTimeCylinder D b T) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
    rfl
  have hfm : AEStronglyMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => f (y.1,y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime (n := n) b T).aestronglyMeasurable_map_iff.mp
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure,hμ]
    exact hf
  have hgm : AEStronglyMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => g (y.1,y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime (n := n) b T).aestronglyMeasurable_map_iff.mp
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure,hμ]
    exact hg
  have hprod := PParabolic.Regularity.Internal.Necessity.ae_prod_le_of_ae_sections (PParabolic.FunctionSpaces.spatialMeasure D)
    (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) (fun y => f (y.1,y.2.val)) (fun y => g (y.1,y.2.val)) hfm hgm
    (hfg.mono fun _ h => h.mono fun _ hx => hx.le)
  have hprod' := PParabolic.Regularity.Internal.Necessity.ae_prod_le_of_ae_sections (PParabolic.FunctionSpaces.spatialMeasure D)
    (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) (fun y => g (y.1,y.2.val)) (fun y => f (y.1,y.2.val)) hgm hfm
    (hfg.mono fun _ h => h.mono fun _ hx => hx.ge)
  rw [← hμ]
  exact PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mp (by
    filter_upwards [hprod,hprod'] with y hy hy'
    exact le_antisymm hy hy')


/-- A raw representative of the actual penalty path agrees on almost every
slice with the continuous penalty in the canonical convergent family. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.removal_raw_identifies_continuous_penalty
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (R b T a : ℝ) (hR : 0 < R) (hbt : b < T) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)
    (hψa : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) (j : ℕ)
    (hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (v : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T)
    (hv : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hpE hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) v)
    (V : PParabolic.Space n × ℝ → ℝ) (GV : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hEV : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall R) b T V GV)
    (hV : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
        (v.interior t : PParabolic.Space n → ℝ)) :
    let Ω := PParabolic.Analysis.Comparison.continuationCylinder R b
    ∃ hpE' : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val,
    ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R b,
    ∃ u : ℕ → PParabolic.Space n × ℝ → ℝ,
    ∃ U : PParabolic.Space n × ℝ → ℝ,
      (∀ k S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) hpE' hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (k+1) ψ) (paths k S hS)) ∧
      (∀ k S (hS : b < S),
        ContinuousOn (u k) (closure (PParabolic.euclideanBall R) ×ˢ Icc b S) ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S,
          (fun x => u k (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
            (PParabolic.FunctionSpaces.Evolution.HPath.interior (paths k S hS) t : PParabolic.Space n → ℝ))) ∧
      (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ Ω →
        TendstoUniformlyOn (fun k y => u k y) U atTop K) ∧
      (∀ y ∈ Ω, PParabolic.Analysis.Comparison.lowerRegularization Ω (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ψ) y =
        (U y : EReal)) ∧
      v = paths j T hbt ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
          fun x => u j (x,t.val)) ∧
      V =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R) b T] u j := by
  obtain ⟨hpE',paths,u,U,hsol,hrep,hconv,hU⟩ :=
    PParabolic.Capacity.Internal.Legacy.Necessity.continuous_obstacle_penalties_converge_to_reduction hn p hp R hR b T a hbt ha
      ψ hψ hcψ hsψ hψa
  have hg := PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_bounded_reaction (D := PParabolic.euclideanBall R) (b := b) (T := T)
    (j+1) a ha ψ hψ hψa
  have hvpath : v = paths j T hbt := hv.eq hpE hbt hg (hsol j T hbt)
  have hsections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
        fun x => u j (x,t.val) := by
    filter_upwards [hV,(hrep j T hbt).2] with t hVt hut
    exact hVt.trans (by rw [hvpath]; exact hut.symm)
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) R) b T =
      volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
    rfl
  have hVm : AEStronglyMeasurable V (volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)) := by
    rw [← hμ]
    exact hEV.value_memLp.aestronglyMeasurable
  have hQopen : IsOpen (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b T) :=
    (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
  have hsubset : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b T ⊆
      closure (PParabolic.euclideanBall R) ×ˢ Icc b T := by
    intro y hy
    exact ⟨subset_closure hy.1, le_of_lt hy.2.1, le_of_lt hy.2.2⟩
  have hum : AEStronglyMeasurable (u j)
      (volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)) :=
    ((hrep j T hbt).1.mono hsubset).aestronglyMeasurable hQopen.measurableSet
  have hfull : V =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R) b T] u j := by
    rw [hμ]
    exact Wiener.Necessity.removal_identification_ae_sections (PParabolic.euclideanBall R) b T V (u j) hVm hum hsections
  exact ⟨hpE',paths,u,U,hsol,hrep,hconv,hU,hvpath,hsections,hfull⟩
end Wiener.Necessity

namespace Wiener.Necessity
open Wiener.Evolution.Penalty Wiener.LocalEnergy.Weak

theorem _root_.PParabolic.Boundary.Internal.Necessity.removal_ball_identified_penalty_families
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (R b T a tstar : ℝ) (hR : 0 < R) (hbt : b < T) (ha : 0 < a)
    (ψ φ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ) (hφ : Continuous φ)
    (hcψ : HasCompactSupport ψ) (hcφ : HasCompactSupport φ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)
    (hsφ : tsupport φ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)
    (hψbounds : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a)
    (hφbounds : ∀ y, 0 ≤ φ y ∧ φ y ≤ a)
    (hend : ∀ y, tstar < y.2 → φ y = 0) (j : ℕ) :
    let D := PParabolic.euclideanBall (n := n) R
    let Q := PParabolic.spaceTimeCylinder D b T
    ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val,
    ∃ (u z v : PParabolic.FunctionSpaces.Evolution.HPath D b T) (U Z V : PParabolic.Space n × ℝ → ℝ)
      (GU GZ GV : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
        hpE hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) u ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
        hpE hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) φ) z ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
        hpE hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) (fun y => max (ψ y) (φ y))) v ∧
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T U GU ∧
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T Z GZ ∧
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V GV ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (u.interior t : PParabolic.Space n → ℝ) ∧
        (fun x => Z (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (z.interior t : PParabolic.Space n → ℝ) ∧
        (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (v.interior t : PParabolic.Space n → ℝ)) ∧
      (∀ η : PParabolic.Analysis.smoothTestSubmodule Q,
        (∫ y in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U GU η y) =
          ∫ y in Q, ((j+1:ℕ) : ℝ) * max (ψ y - max (U y) 0) 0 * η.val y) ∧
      (∀ η : PParabolic.Analysis.smoothTestSubmodule Q,
        (∫ y in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p Z GZ η y) =
          ∫ y in Q, ((j+1:ℕ) : ℝ) * max (φ y - max (Z y) 0) 0 * η.val y) ∧
      (∀ η : PParabolic.Analysis.smoothTestSubmodule Q,
        (∫ y in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V GV η y) =
          ∫ y in Q, ((j+1:ℕ) : ℝ) * max (max (ψ y) (φ y) - max (V y) 0) 0 * η.val y) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        U (x,t.val) ≤ V (x,t.val) ∧ Z (x,t.val) ≤ V (x,t.val) ∧
        ((j+1:ℕ) : ℝ) * max (max (ψ (x,t.val)) (φ (x,t.val)) - max (V (x,t.val)) 0) 0 ≤
          ((j+1:ℕ) : ℝ) * max (ψ (x,t.val) - max (U (x,t.val)) 0) 0 +
          ((j+1:ℕ) : ℝ) * max (φ (x,t.val) - max (Z (x,t.val)) 0) 0 ∧
        (tstar < t.val →
          ((j+1:ℕ) : ℝ) * max (max (ψ (x,t.val)) (φ (x,t.val)) - max (V (x,t.val)) 0) 0 ≤
            ((j+1:ℕ) : ℝ) * max (ψ (x,t.val) - max (U (x,t.val)) 0) 0)) ∧
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 0 ≤ V y-U y) ∧
      MemLp (fun y => ((j+1:ℕ) : ℝ) * max (φ y-max (Z y) 0) 0)
        (⊤ : ℝ≥0∞) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ∧
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 0 ≤ ((j+1:ℕ) : ℝ) * max (φ y-max (Z y) 0) 0) ∧
      MemLp (fun y => ((j+1:ℕ) : ℝ) * max (max (ψ y) (φ y)-max (V y) 0) 0 -
        ((j+1:ℕ) : ℝ) * max (ψ y-max (U y) 0) 0) p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ∧
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T,
        ((j+1:ℕ) : ℝ) * max (max (ψ y) (φ y)-max (V y) 0) 0 -
          ((j+1:ℕ) : ℝ) * max (ψ y-max (U y) 0) 0 ≤
            ((j+1:ℕ) : ℝ) * max (φ y-max (Z y) 0) 0) ∧
      (∀ η : PParabolic.Analysis.smoothTestSubmodule Q,
        (∫ y, -(V y-U y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
          inner ℝ (PParabolic.Equation.pFlux p (GV y)-PParabolic.Equation.pFlux p (GU y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) =
        ∫ y, (((j+1:ℕ) : ℝ) * max (max (ψ y) (φ y)-max (V y) 0) 0 -
          ((j+1:ℕ) : ℝ) * max (ψ y-max (U y) 0) 0)*η.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ∧
      (∀ η : PParabolic.Analysis.smoothTestSubmodule Q, (∀ y, 0 ≤ η.val y) →
        (∀ y ∈ tsupport η.val, tstar < y.2) →
        (∫ y, -(V y-U y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
          inner ℝ (PParabolic.Equation.pFlux p (GV y)-PParabolic.Equation.pFlux p (GU y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ≤ 0) ∧
      (∀ η : PParabolic.Analysis.smoothTestSubmodule Q, (∀ y, 0 ≤ η.val y) →
        (∫ y, -(V y-U y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
          inner ℝ (PParabolic.Equation.pFlux p (GV y)-PParabolic.Equation.pFlux p (GU y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ≤
        ∫ y, (((j+1:ℕ):ℝ)*max (φ y-max (Z y) 0) 0)*η.val y
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        (x,t.val) ∉ tsupport φ →
        ((j+1:ℕ):ℝ)*max (max (ψ (x,t.val)) (φ (x,t.val)) - max (V (x,t.val)) 0) 0 ≤
          ((j+1:ℕ):ℝ)*max (ψ (x,t.val) - max (U (x,t.val)) 0) 0) ∧
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T,
        (0 ≤ U y ∧ U y ≤ a) ∧ (0 ≤ Z y ∧ Z y ≤ a) ∧ (0 ≤ V y ∧ V y ≤ a)) ∧
      (∀ y, 0 ≤ ((j+1:ℕ):ℝ)*max (φ y-max (Z y) 0) 0 ∧
        ((j+1:ℕ):ℝ)*max (φ y-max (Z y) 0) 0 ≤ ((j+1:ℕ):ℝ)*a) ∧
      (∀ y, y ∉ tsupport φ → ((j+1:ℕ):ℝ)*max (φ y-max (Z y) 0) 0 = 0) ∧
      (∫⁻ y, ENNReal.ofReal (((j+1:ℕ):ℝ)*max (φ y-max (Z y) 0) 0)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ≤
        PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp2)
          ⟨R,b,T,a,tsupport φ,hR,hbt,ha,hcφ,hsφ⟩ ∧
      (let Ω := PParabolic.Analysis.Comparison.continuationCylinder R b
      let Family := fun (ξ W : PParabolic.Space n × ℝ → ℝ) (w : PParabolic.FunctionSpaces.Evolution.HPath D b T) =>
        ∃ hpE' : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val,
        ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R b,
        ∃ f : ℕ → PParabolic.Space n × ℝ → ℝ,
        ∃ P : PParabolic.Space n × ℝ → ℝ,
          (∀ k S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
            (PParabolic.Analysis.isBounded_euclideanBall R) hpE' hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (k+1) ξ) (paths k S hS)) ∧
          (∀ k S (hS : b < S),
            ContinuousOn (f k) (closure (PParabolic.euclideanBall R) ×ˢ Icc b S) ∧
            (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S,
              (fun x => f k (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
                (PParabolic.FunctionSpaces.Evolution.HPath.interior (paths k S hS) t : PParabolic.Space n → ℝ))) ∧
          (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ Ω →
            TendstoUniformlyOn (fun k y => f k y) P atTop K) ∧
          (∀ y ∈ Ω, PParabolic.Analysis.Comparison.lowerRegularization Ω (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ξ) y =
            (P y : EReal)) ∧
          w = paths j T hbt ∧
          (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
            (fun x => W (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => f j (x,t.val)) ∧
          W =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T] f j
      Family ψ U u ∧ Family φ Z z ∧ Family (fun y => max (ψ y) (φ y)) V v) ∧
      (∀ y, ((j+1:ℕ):ℝ)*max (max (ψ y) (φ y)-max (V y) 0) 0 =
        ((j+1:ℕ):ℝ)*max (max (ψ y-max (V y) 0) 0) (max (φ y-max (V y) 0) 0)) := by
  obtain ⟨hpE,u,z,v,U,Z,V,GU,GZ,GV,hu,hz,hv,hEU,hEZ,hEV,hsections,
      heqU,heqZ,heqV,horder,hpositive,hZlp,hZnonneg,hflp,hfle,hweak,hunforced,hforced,
      hoff,hallbounds,hreact,hreactoff,hcap⟩ :=
    PParabolic.Boundary.Internal.Necessity.removal_ball_raw_reactions_and_source_capacity hn p hp2 R b T a tstar hR hbt ha
      ψ φ hψ hφ hcψ hcφ hsψ hsφ hψbounds hφbounds hend j
  have hU : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
        (u.interior t : PParabolic.Space n → ℝ) := hsections.mono fun _ h => h.1
  have hZ : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => Z (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
        (z.interior t : PParabolic.Space n → ℝ) := hsections.mono fun _ h => h.2.1
  have hV : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
        (v.interior t : PParabolic.Space n → ℝ) := hsections.mono fun _ h => h.2.2
  have hsupport : tsupport (fun y => max (ψ y) (φ y)) ⊆ tsupport ψ ∪ tsupport φ := by
    apply closure_minimal
    · exact (Function.support_max ψ φ).trans (union_subset_union subset_closure subset_closure)
    · exact (isClosed_tsupport ψ).union (isClosed_tsupport φ)
  have hcχ : HasCompactSupport (fun y => max (ψ y) (φ y)) :=
    (hcψ.union hcφ).of_isClosed_subset (isClosed_tsupport (fun y => max (ψ y) (φ y))) hsupport
  have hsχ : tsupport (fun y => max (ψ y) (φ y)) ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T :=
    hsupport.trans (union_subset hsψ hsφ)
  have hχa (y : PParabolic.Space n × ℝ) : 0 ≤ max (ψ y) (φ y) ∧ max (ψ y) (φ y) ≤ a :=
    ⟨le_max_of_le_left (hψbounds y).1, max_le (hψbounds y).2 (hφbounds y).2⟩
  refine ⟨hpE,u,z,v,U,Z,V,GU,GZ,GV,hu,hz,hv,hEU,hEZ,hEV,hsections,
    heqU,heqZ,heqV,horder,hpositive,hZlp,hZnonneg,hflp,hfle,hweak,hunforced,hforced,
    hoff,hallbounds,hreact,hreactoff,hcap,?_⟩
  refine ⟨⟨PParabolic.Boundary.Internal.Necessity.removal_raw_identifies_continuous_penalty hn p hp2 R b T a hR hbt ha.le
      ψ hψ hcψ hsψ hψbounds j hpE u hu U GU hEU hU,
    PParabolic.Boundary.Internal.Necessity.removal_raw_identifies_continuous_penalty hn p hp2 R b T a hR hbt ha.le
      φ hφ hcφ hsφ hφbounds j hpE z hz Z GZ hEZ hZ,
    PParabolic.Boundary.Internal.Necessity.removal_raw_identifies_continuous_penalty hn p hp2 R b T a hR hbt ha.le
      (fun y => max (ψ y) (φ y)) (hψ.max hφ) hcχ hsχ hχa j hpE v hv V GV hEV hV⟩, ?_⟩
  intro y
  have heq : max (max (ψ y) (φ y)-max (V y) 0) 0 =
      max (max (ψ y-max (V y) 0) 0) (max (φ y-max (V y) 0) 0) := by
    rcases le_total (ψ y) (φ y) with h | h
    · rw [max_eq_right h, max_eq_right (max_le_max (sub_le_sub_right h _) le_rfl)]
    · rw [max_eq_left h, max_eq_left (max_le_max (sub_le_sub_right h _) le_rfl)]
  exact congrArg (fun q : ℝ => ((j+1:ℕ):ℝ)*q) heq
end Wiener.Necessity

namespace Wiener.Necessity
open Wiener.Evolution.Penalty Wiener.LocalEnergy.Weak

private theorem removal_pointwise_order_from_sections {n : ℕ}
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


private theorem removal_continuous_ae_order {n : ℕ}
    (R b T : ℝ) (f g : PParabolic.Space n × ℝ → ℝ)
    (hf : ContinuousOn f (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T))
    (hg : ContinuousOn g (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T))
    (h : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R) b T, f y ≤ g y) :
    ∀ y ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T, f y ≤ g y := by
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) R) b T =
      volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
    rfl
  have hzero : (fun y => max (f y-g y) 0) =ᵐ[
      volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)] (fun _ => (0 : ℝ)) := by
    rw [← hμ]
    filter_upwards [h] with y hy
    exact max_eq_right (sub_nonpos.mpr hy)
  have hQ : IsOpen (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b T) :=
    (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
  have hc : ContinuousOn (fun y => max (f y-g y) 0) (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) :=
    continuous_max.comp_continuousOn ((hf.sub hg).prodMk continuousOn_const)
  have hpoint := Measure.eqOn_open_of_ae_eq hzero hQ hc continuousOn_const
  intro y hy
  have hle := le_max_left (f y-g y) 0
  have heq : max (f y-g y) 0 = 0 := hpoint hy
  rw [heq] at hle
  exact sub_nonpos.mp hle

/-- Pointwise comparison and literal source domination for the continuous
representatives of the three actual penalty paths in the prescribed ball. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.removal_ball_continuous_pointwise_sources
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (R b T a tstar : ℝ) (hR : 0 < R) (hbt : b < T) (ha : 0 < a)
    (ψ φ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ) (hφ : Continuous φ)
    (hcψ : HasCompactSupport ψ) (hcφ : HasCompactSupport φ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)
    (hsφ : tsupport φ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)
    (hψbounds : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a)
    (hφbounds : ∀ y, 0 ≤ φ y ∧ φ y ≤ a)
    (hend : ∀ y, tstar < y.2 → φ y = 0) (j : ℕ) :
    let D := PParabolic.euclideanBall (n := n) R
    let Q := PParabolic.spaceTimeCylinder D b T
    ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val,
    ∃ (u z v : PParabolic.FunctionSpaces.Evolution.HPath D b T) (U Z V : PParabolic.Space n × ℝ → ℝ),
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
        hpE hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) u ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
        hpE hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) φ) z ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
        hpE hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) (fun y => max (ψ y) (φ y))) v ∧
      ContinuousOn U Q ∧ ContinuousOn Z Q ∧ ContinuousOn V Q ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (u.interior t : PParabolic.Space n → ℝ) ∧
        (fun x => Z (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (z.interior t : PParabolic.Space n → ℝ) ∧
        (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (v.interior t : PParabolic.Space n → ℝ)) ∧
      (∀ y ∈ Q, (0 ≤ U y ∧ U y ≤ a) ∧ (0 ≤ Z y ∧ Z y ≤ a) ∧
        (0 ≤ V y ∧ V y ≤ a) ∧ U y ≤ V y ∧ Z y ≤ V y ∧
        ((j+1:ℕ):ℝ)*max (max (ψ y) (φ y)-V y) 0 =
          ((j+1:ℕ):ℝ)*max (max (ψ y-V y) 0) (max (φ y-V y) 0) ∧
        ((j+1:ℕ):ℝ)*max (max (ψ y) (φ y)-V y) 0 ≤
          ((j+1:ℕ):ℝ)*max (ψ y-U y) 0 + ((j+1:ℕ):ℝ)*max (φ y-Z y) 0 ∧
        (y ∉ tsupport φ → ((j+1:ℕ):ℝ)*max (max (ψ y) (φ y)-V y) 0 ≤
          ((j+1:ℕ):ℝ)*max (ψ y-U y) 0)) := by
  obtain ⟨hpE,u,z,v,U,Z,V,GU,GZ,GV,hu,hz,hv,hEU,hEZ,hEV,hsections,
    _heqU,_heqZ,_heqV,horder,hpositive,_hZlp,_hZnonneg,_hflp,_hfle,_hweak,_hunforced,
    _hforced,_hoff,hallbounds,_hreact,_hreactoff,_hcap,hfamilies,_hscalar⟩ :=
    PParabolic.Boundary.Internal.Necessity.removal_ball_identified_penalty_families hn p hp2 R b T a tstar hR hbt ha
      ψ φ hψ hφ hcψ hcφ hsψ hsφ hψbounds hφbounds hend j
  obtain ⟨⟨_hpU,_pU,fU,_PU,_solU,hrepU,_convU,_redU,_pathU,hsecU,hglobalU⟩,
    ⟨_hpZ,_pZ,fZ,_PZ,_solZ,hrepZ,_convZ,_redZ,_pathZ,hsecZ,hglobalZ⟩,
    ⟨_hpV,_pV,fV,_PV,_solV,hrepV,_convV,_redV,_pathV,hsecV,hglobalV⟩⟩ := hfamilies
  let D := PParabolic.euclideanBall (n := n) R
  let Q := PParabolic.spaceTimeCylinder D b T
  have hQopen : IsOpen Q := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
  have hsub : Q ⊆ closure D ×ˢ Icc b T := by
    intro y hy
    exact ⟨subset_closure hy.1, le_of_lt hy.2.1, le_of_lt hy.2.2⟩
  have hUc : ContinuousOn (fU j) Q := ((hrepU j T hbt).1).mono hsub
  have hZc : ContinuousOn (fZ j) Q := ((hrepZ j T hbt).1).mono hsub
  have hVc : ContinuousOn (fV j) Q := ((hrepV j T hbt).1).mono hsub
  have hZm : AEStronglyMeasurable (fZ j) (volume.restrict Q) :=
    hZc.aestronglyMeasurable hQopen.measurableSet
  have hVm : AEStronglyMeasurable (fV j) (volume.restrict Q) :=
    hVc.aestronglyMeasurable hQopen.measurableSet
  have hZVsec : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      fZ j (x,t.val) ≤ fV j (x,t.val) := by
    filter_upwards [horder,hsecZ,hsecV] with t ho hz' hv'
    filter_upwards [ho,hz',hv'] with x hx hz'' hv''
    rw [hz'',hv''] at hx
    exact hx.2.1
  have hZVae' := Wiener.Necessity.removal_pointwise_order_from_sections D b T (fZ j) (fV j) hZm hVm hZVsec
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T = volume.restrict Q := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
    rfl
  have hZVae : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, fZ j y ≤ fV j y := by
    rw [hμ]
    exact hZVae'
  have hUVae : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, fU j y ≤ fV j y := by
    filter_upwards [hpositive,hglobalU,hglobalV] with y hp hu' hv'
    rw [hu',hv'] at hp
    exact sub_nonneg.mp hp
  have hbnd : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T,
      (0 ≤ fU j y ∧ fU j y ≤ a) ∧ (0 ≤ fZ j y ∧ fZ j y ≤ a) ∧
        (0 ≤ fV j y ∧ fV j y ≤ a) := by
    filter_upwards [hallbounds,hglobalU,hglobalZ,hglobalV] with y hb hu' hz' hv'
    simpa only [hu',hz',hv'] using hb
  have hUV := Wiener.Necessity.removal_continuous_ae_order R b T (fU j) (fV j) hUc hVc hUVae
  have hZV := Wiener.Necessity.removal_continuous_ae_order R b T (fZ j) (fV j) hZc hVc hZVae
  have h0U := Wiener.Necessity.removal_continuous_ae_order R b T (fun _ => 0) (fU j)
    continuousOn_const hUc (hbnd.mono fun _ h => h.1.1)
  have haU := Wiener.Necessity.removal_continuous_ae_order R b T (fU j) (fun _ => a)
    hUc continuousOn_const (hbnd.mono fun _ h => h.1.2)
  have h0Z := Wiener.Necessity.removal_continuous_ae_order R b T (fun _ => 0) (fZ j)
    continuousOn_const hZc (hbnd.mono fun _ h => h.2.1.1)
  have haZ := Wiener.Necessity.removal_continuous_ae_order R b T (fZ j) (fun _ => a)
    hZc continuousOn_const (hbnd.mono fun _ h => h.2.1.2)
  have h0V := Wiener.Necessity.removal_continuous_ae_order R b T (fun _ => 0) (fV j)
    continuousOn_const hVc (hbnd.mono fun _ h => h.2.2.1)
  have haV := Wiener.Necessity.removal_continuous_ae_order R b T (fV j) (fun _ => a)
    hVc continuousOn_const (hbnd.mono fun _ h => h.2.2.2)
  refine ⟨hpE,u,z,v,fU j,fZ j,fV j,hu,hz,hv,hUc,hZc,hVc,?_,?_⟩
  · filter_upwards [hsections,hsecU,hsecZ,hsecV] with t hs hu' hz' hv'
    exact ⟨hu'.symm.trans hs.1,hz'.symm.trans hs.2.1,hv'.symm.trans hs.2.2⟩
  · intro y hy
    have hUVy := hUV y hy
    have hZVy := hZV y hy
    have hnN : (0:ℝ) ≤ (j+1:ℕ) := Nat.cast_nonneg (j+1)
    have heq : max (max (ψ y) (φ y)-fV j y) 0 =
        max (max (ψ y-fV j y) 0) (max (φ y-fV j y) 0) := by
      rcases le_total (ψ y) (φ y) with h | h
      · rw [max_eq_right h, max_eq_right (max_le_max (sub_le_sub_right h _) le_rfl)]
      · rw [max_eq_left h, max_eq_left (max_le_max (sub_le_sub_right h _) le_rfl)]
    have hdom : max (max (ψ y) (φ y)-fV j y) 0 ≤
        max (ψ y-fU j y) 0 + max (φ y-fZ j y) 0 := by
      rw [heq]
      have h1 := max_le_max (sub_le_sub_left hUVy (ψ y)) (le_refl (0:ℝ))
      have h2 := max_le_max (sub_le_sub_left hZVy (φ y)) (le_refl (0:ℝ))
      have h1n : 0 ≤ max (ψ y-fU j y) 0 := le_max_right _ _
      have h2n : 0 ≤ max (φ y-fZ j y) 0 := le_max_right _ _
      exact max_le (le_trans h1 (le_add_of_nonneg_right h2n))
        (le_trans h2 (le_add_of_nonneg_left h1n))
    refine ⟨⟨h0U y hy,haU y hy⟩,⟨h0Z y hy,haZ y hy⟩,⟨h0V y hy,haV y hy⟩,
      hUVy,hZVy,congrArg (fun q : ℝ => ((j+1:ℕ):ℝ)*q) heq,?_,?_⟩
    · nlinarith [mul_le_mul_of_nonneg_left hdom hnN]
    · intro hnot
      have hφ0 : φ y = 0 := image_eq_zero_of_notMem_tsupport hnot
      rw [hφ0, max_eq_left (hψbounds y).1]
      exact mul_le_mul_of_nonneg_left (max_le_max (sub_le_sub_left hUVy _) le_rfl) hnN
end Wiener.Necessity

namespace Wiener.Necessity
open Wiener.Evolution.Penalty Wiener.LocalEnergy.Weak
open Wiener.LocalEnergy.Degenerate

/-- A single auxiliary ball stabilizes all three bounded obstacle penalties on
one horizon, uniformly over their nonnegative penalty parameters. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.removal_three_obstacles_common_stabilizing_ball
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (R a b t₁ t₂ T : ℝ) (hR : 0 < R) (hbt₁ : b < t₁)
    (ht₁t₂ : t₁ ≤ t₂) (ht₂T : t₂ < T)
    (ψ φ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ) (hφ : Continuous φ)
    (hψa : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) (hφa : ∀ y, 0 ≤ φ y ∧ φ y ≤ a)
    (hsψ : tsupport ψ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂)
    (hsφ : tsupport φ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂) :
    ∃ L : ℝ, 0 < L ∧ PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b T + 2 < L ∧
    ∀ (L' : ℝ) (hLL' : L ≤ L') (N : ℝ), 0 ≤ N →
      let hpE := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.degenerate_energy_embedding n p hp
      let hbt := hbt₁.trans (ht₁t₂.trans_lt ht₂T)
      let Good := fun ξ : PParabolic.Space n × ℝ → ℝ =>
        ∃ P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L) b T,
          PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
            hpE hbt 0 (fun x t s => N * max (ξ (x,t.val)-max s 0) 0) P ∧
          PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')
            hpE hbt 0 (fun x t s => N * max (ξ (x,t.val)-max s 0) 0)
            (P.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
              (fun _ hx => lt_of_lt_of_le hx hLL')) ∧
          ∀ Q : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L') b T,
            PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')
              hpE hbt 0 (fun x t s => N * max (ξ (x,t.val)-max s 0) 0) Q →
            P.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
              (fun _ hx => lt_of_lt_of_le hx hLL') = Q ∧
            ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
              (PParabolic.euclideanBall L).indicator (P t : PParabolic.Space n → ℝ) =ᵐ[volume]
                (PParabolic.euclideanBall L').indicator (Q t : PParabolic.Space n → ℝ)
      Good ψ ∧ Good φ ∧ Good (fun y => max (ψ y) (φ y)) := by
  let L := max (PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b T + 3) 1
  have hL : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b T + 2 < L := by
    dsimp [L]
    linarith [le_max_left (PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b T + 3) (1:ℝ)]
  have hLpos : 0 < L := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hsupport : tsupport (fun y => max (ψ y) (φ y)) ⊆ tsupport ψ ∪ tsupport φ := by
    apply closure_minimal
    · exact (Function.support_max ψ φ).trans (union_subset_union subset_closure subset_closure)
    · exact (isClosed_tsupport ψ).union (isClosed_tsupport φ)
  have hsχ : tsupport (fun y => max (ψ y) (φ y)) ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂ :=
    hsupport.trans (union_subset hsψ hsφ)
  have hχa (y : PParabolic.Space n × ℝ) : 0 ≤ max (ψ y) (φ y) ∧ max (ψ y) (φ y) ≤ a :=
    ⟨le_max_of_le_left (hψa y).1, max_le (hψa y).2 (hφa y).2⟩
  refine ⟨L,hLpos,hL,?_⟩
  intro L' hLL' N hN
  obtain ⟨_hψfamilies,hψstab,_hψrest⟩ := PParabolic.Capacity.Internal.Necessity.whole_space_stabilization_source hn ⟨p,hp⟩
    R L L' a b t₁ t₂ T hR hbt₁ ht₁t₂ ht₂T hL hLL' ψ hψ hψa hsψ
  obtain ⟨_hφfamilies,hφstab,_hφrest⟩ := PParabolic.Capacity.Internal.Necessity.whole_space_stabilization_source hn ⟨p,hp⟩
    R L L' a b t₁ t₂ T hR hbt₁ ht₁t₂ ht₂T hL hLL' φ hφ hφa hsφ
  obtain ⟨_hχfamilies,hχstab,_hχrest⟩ := PParabolic.Capacity.Internal.Necessity.whole_space_stabilization_source hn ⟨p,hp⟩
    R L L' a b t₁ t₂ T hR hbt₁ ht₁t₂ ht₂T hL hLL'
      (fun y => max (ψ y) (φ y)) (hψ.max hφ) hχa hsχ
  exact ⟨hψstab N hN,hφstab N hN,hχstab N hN⟩
end Wiener.Necessity

namespace Wiener.Necessity
open Wiener.Evolution.Penalty Wiener.LocalEnergy.Weak Wiener.LocalEnergy.Degenerate

/-- On the common stabilizing ball, each of the three actual penalty paths
is fixed before the larger comparison ball is selected. -/
private theorem removal_three_obstacles_stabilized_paths
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (R a b t₁ t₂ T : ℝ) (hR : 0 < R) (hbt₁ : b < t₁)
    (ht₁t₂ : t₁ ≤ t₂) (ht₂T : t₂ < T)
    (ψ φ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ) (hφ : Continuous φ)
    (hψa : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) (hφa : ∀ y, 0 ≤ φ y ∧ φ y ≤ a)
    (hsψ : tsupport ψ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂)
    (hsφ : tsupport φ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂) :
    ∃ L : ℝ, 0 < L ∧ ∀ (N : ℝ), 0 ≤ N →
      let hpE := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.degenerate_energy_embedding n p hp
      let hbt := hbt₁.trans (ht₁t₂.trans_lt ht₂T)
      let Good := fun ξ : PParabolic.Space n × ℝ → ℝ =>
        ∃ P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L) b T,
          PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
            hpE hbt 0 (fun x t s => N * max (ξ (x,t.val)-max s 0) 0) P ∧
          ∀ (L' : ℝ) (hLL' : L ≤ L'),
            PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')
              hpE hbt 0 (fun x t s => N * max (ξ (x,t.val)-max s 0) 0)
              (P.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
                (fun _ hx => lt_of_lt_of_le hx hLL')) ∧
            ∀ Q : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L') b T,
              PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')
                hpE hbt 0 (fun x t s => N * max (ξ (x,t.val)-max s 0) 0) Q →
              P.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
                (fun _ hx => lt_of_lt_of_le hx hLL') = Q ∧
              ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
                (PParabolic.euclideanBall L).indicator (P t : PParabolic.Space n → ℝ) =ᵐ[volume]
                  (PParabolic.euclideanBall L').indicator (Q t : PParabolic.Space n → ℝ)
      Good ψ ∧ Good φ ∧ Good (fun y => max (ψ y) (φ y)) := by
  obtain ⟨L,hLpos,hL,_hcommon⟩ := PParabolic.Boundary.Internal.Necessity.removal_three_obstacles_common_stabilizing_ball
    hn p hp R a b t₁ t₂ T hR hbt₁ ht₁t₂ ht₂T ψ φ hψ hφ hψa hφa hsψ hsφ
  have hsupport : tsupport (fun y => max (ψ y) (φ y)) ⊆ tsupport ψ ∪ tsupport φ := by
    apply closure_minimal
    · exact (Function.support_max ψ φ).trans (union_subset_union subset_closure subset_closure)
    · exact (isClosed_tsupport ψ).union (isClosed_tsupport φ)
  have hsχ : tsupport (fun y => max (ψ y) (φ y)) ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂ :=
    hsupport.trans (union_subset hsψ hsφ)
  have hχa (y : PParabolic.Space n × ℝ) : 0 ≤ max (ψ y) (φ y) ∧ max (ψ y) (φ y) ≤ a :=
    ⟨le_max_of_le_left (hψa y).1, max_le (hψa y).2 (hφa y).2⟩
  refine ⟨L,hLpos,?_⟩
  intro N hN
  have hfixed (ξ : PParabolic.Space n × ℝ → ℝ) (hξ : Continuous ξ)
      (hξa : ∀ y, 0 ≤ ξ y ∧ ξ y ≤ a)
      (hsξ : tsupport ξ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂) :
      ∃ P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L) b T,
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
          (PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.degenerate_energy_embedding n p hp) (hbt₁.trans (ht₁t₂.trans_lt ht₂T)) 0
          (fun x t s => N * max (ξ (x,t.val)-max s 0) 0) P ∧
        ∀ (L' : ℝ) (hLL' : L ≤ L'),
          PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')
            (PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.degenerate_energy_embedding n p hp) (hbt₁.trans (ht₁t₂.trans_lt ht₂T)) 0
            (fun x t s => N * max (ξ (x,t.val)-max s 0) 0)
            (P.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
              (fun _ hx => lt_of_lt_of_le hx hLL')) ∧
          ∀ Q : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L') b T,
            PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')
              (PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.degenerate_energy_embedding n p hp) (hbt₁.trans (ht₁t₂.trans_lt ht₂T)) 0
              (fun x t s => N * max (ξ (x,t.val)-max s 0) 0) Q →
            P.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
              (fun _ hx => lt_of_lt_of_le hx hLL') = Q ∧
            ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
              (PParabolic.euclideanBall L).indicator (P t : PParabolic.Space n → ℝ) =ᵐ[volume]
                (PParabolic.euclideanBall L').indicator (Q t : PParabolic.Space n → ℝ) := by
    obtain ⟨_families,stab,_rest⟩ := PParabolic.Capacity.Internal.Necessity.whole_space_stabilization_source hn ⟨p,hp⟩
      R L L a b t₁ t₂ T hR hbt₁ ht₁t₂ ht₂T hL le_rfl ξ hξ hξa hsξ
    obtain ⟨P,hP,_hext,_huniq⟩ := stab N hN
    refine ⟨P,hP,?_⟩
    intro L' hLL'
    obtain ⟨families',stab',_rest'⟩ := PParabolic.Capacity.Internal.Necessity.whole_space_stabilization_source hn ⟨p,hp⟩
      R L L' a b t₁ t₂ T hR hbt₁ ht₁t₂ ht₂T hL hLL' ξ hξ hξa hsξ
    obtain ⟨P',hP',hExt',huniq'⟩ := stab' N hN
    obtain ⟨_pf,_qf,_hpsol,_hqsol,hunique,_restfamily⟩ := families' N hN
    have heq : P' = P :=
      (hunique T (hbt₁.trans (ht₁t₂.trans_lt ht₂T)) P' hP').trans
        ((hunique T (hbt₁.trans (ht₁t₂.trans_lt ht₂T)) P hP).symm)
    subst P'
    exact ⟨hExt',huniq'⟩
  exact ⟨hfixed ψ hψ hψa hsψ,hfixed φ hφ hφa hsφ,
    hfixed (fun y => max (ψ y) (φ y)) (hψ.max hφ) hχa hsχ⟩
end Wiener.Necessity

namespace Wiener.Necessity
open Wiener.Evolution.Penalty Wiener.LocalEnergy.Weak Wiener.LocalEnergy.Degenerate

/-- One radius and one sequence of each actual penalty solution stabilize on
the whole horizon, uniformly over all positive integer penalty indices. -/
private theorem removal_three_uniform_stabilized_families
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (R a b t₁ t₂ T : ℝ) (hR : 0 < R) (hbt₁ : b < t₁)
    (ht₁t₂ : t₁ ≤ t₂) (ht₂T : t₂ < T)
    (ψ φ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ) (hφ : Continuous φ)
    (hψa : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) (hφa : ∀ y, 0 ≤ φ y ∧ φ y ≤ a)
    (hsψ : tsupport ψ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂)
    (hsφ : tsupport φ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂) :
    ∃ L : ℝ, 0 < L ∧
    ∃ u z v : ℕ → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L) b T,
      let hpE := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.degenerate_energy_embedding n p hp
      let hbt := hbt₁.trans (ht₁t₂.trans_lt ht₂T)
      let Good := fun (ξ : PParabolic.Space n × ℝ → ℝ) (paths : ℕ → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L) b T) =>
        ∀ j : ℕ,
          PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
            hpE hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ξ) (paths j) ∧
          ∀ (L' : ℝ) (hLL' : L ≤ L'),
            PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')
              hpE hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ξ)
              ((paths j).spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
                (fun _ hx => lt_of_lt_of_le hx hLL')) ∧
            ∀ Q : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L') b T,
              PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')
                hpE hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ξ) Q →
              (paths j).spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
                (fun _ hx => lt_of_lt_of_le hx hLL') = Q ∧
              ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
                (PParabolic.euclideanBall L).indicator (paths j t : PParabolic.Space n → ℝ) =ᵐ[volume]
                  (PParabolic.euclideanBall L').indicator (Q t : PParabolic.Space n → ℝ)
      Good ψ u ∧ Good φ z ∧ Good (fun y => max (ψ y) (φ y)) v := by
  classical
  obtain ⟨L,hL,hfamilies⟩ := removal_three_obstacles_stabilized_paths
    hn p hp R a b t₁ t₂ T hR hbt₁ ht₁t₂ ht₂T ψ φ hψ hφ hψa hφa hsψ hsφ
  have hex (j : ℕ) := hfamilies ((j+1:ℕ):ℝ) (Nat.cast_nonneg (j+1))
  choose u hu using fun j : ℕ => (hex j).1
  choose z hz using fun j : ℕ => (hex j).2.1
  choose v hv using fun j : ℕ => (hex j).2.2
  exact ⟨L,hL,u,z,v,hu,hz,hv⟩
end Wiener.Necessity

namespace Wiener.Necessity
open Wiener.Evolution.Penalty Wiener.LocalEnergy.Weak Wiener.LocalEnergy.Degenerate

private theorem removal_global_common_slab {n : ℕ}
    (b T : ℝ) (hbT : b < T)
    (ψ φ : PParabolic.Space n × ℝ → ℝ) (hcψ : HasCompactSupport ψ) (hcφ : HasCompactSupport φ)
    (hsψ : tsupport ψ ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioo b T)
    (hsφ : tsupport φ ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioo b T) :
    ∃ R t₁ t₂ : ℝ, 0 < R ∧ b < t₁ ∧ t₁ ≤ t₂ ∧ t₂ < T ∧
      tsupport ψ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂ ∧
      tsupport φ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂ := by
  let K : Set (PParabolic.Space n × ℝ) := tsupport ψ ∪ tsupport φ
  have hK : IsCompact K := hcψ.union hcφ
  have hKsub : K ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioo b T := union_subset hsψ hsφ
  have hlen : Continuous (fun y : PParabolic.Space n × ℝ => PParabolic.spatialLength y.1) := by
    have hc : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
      simpa only [PParabolic.Analysis.spatialLength_eq_norm,PParabolic.HilbertVec.ofVecL_apply] using
        (PParabolic.HilbertVec.ofVecL n).continuous.norm
    exact hc.comp continuous_fst
  by_cases hne : K.Nonempty
  · obtain ⟨z,hz,hmax⟩ := hK.exists_isMaxOn hne hlen.continuousOn
    obtain ⟨l,hl,hmin⟩ := hK.exists_isMinOn hne continuous_snd.continuousOn
    obtain ⟨v,hv,htop⟩ := hK.exists_isMaxOn hne continuous_snd.continuousOn
    have hbl : b < l.2 := (hKsub hl).2.1
    have hvT : v.2 < T := (hKsub hv).2.2
    have hlv : l.2 ≤ v.2 := htop hl
    let R : ℝ := PParabolic.spatialLength z.1+1
    let t₁ : ℝ := (b+l.2)/2
    let t₂ : ℝ := (v.2+T)/2
    have hlen0 : 0 ≤ PParabolic.spatialLength z.1 := by rw [PParabolic.Analysis.spatialLength_eq_norm]; exact norm_nonneg _
    have hR : 0 < R := by dsimp [R]; linarith
    have hbt₁ : b < t₁ := by dsimp [t₁]; linarith
    have ht₁t₂ : t₁ ≤ t₂ := by dsimp [t₁,t₂]; linarith
    have ht₂T : t₂ < T := by dsimp [t₂]; linarith
    have hKslab : K ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂ := by
      intro y hy
      have hsp := hmax hy
      have hlo := hmin hy
      have hhi := htop hy
      change PParabolic.spatialLength y.1 ≤ PParabolic.spatialLength z.1 at hsp
      change l.2 ≤ y.2 at hlo
      change y.2 ≤ v.2 at hhi
      refine ⟨?_,?_,?_⟩
      · change PParabolic.spatialLength y.1 < R
        dsimp [R]
        linarith
      · dsimp [t₁]
        linarith
      · dsimp [t₂]
        linarith
    exact ⟨R,t₁,t₂,hR,hbt₁,ht₁t₂,ht₂T,
      subset_union_left.trans hKslab,subset_union_right.trans hKslab⟩
  · let t₁ : ℝ := (2*b+T)/3
    let t₂ : ℝ := (b+2*T)/3
    have hKempty : K = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have hsψ' : tsupport ψ = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro y hy
      have : y ∈ K := Or.inl hy
      simp [hKempty] at this
    have hsφ' : tsupport φ = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro y hy
      have : y ∈ K := Or.inr hy
      simp [hKempty] at this
    refine ⟨1,t₁,t₂,by norm_num,by dsimp [t₁]; linarith,
      by dsimp [t₁,t₂]; linarith,by dsimp [t₂]; linarith,?_,?_⟩
    · rw [hsψ']
      exact empty_subset _
    · rw [hsφ']
      exact empty_subset _


private theorem removal_global_later_horizon {n : ℕ}
    (D : Set (PParabolic.Space n)) (b T c : ℝ) (hbT : b < T) (_hbc : b < c)
    (ψ φ : PParabolic.Space n × ℝ → ℝ) (hcψ : HasCompactSupport ψ) (hcφ : HasCompactSupport φ)
    (hsψ : tsupport ψ ⊆ D ×ˢ Ioi b) (hsφ : tsupport φ ⊆ D ×ˢ Ioi b) :
    ∃ S : ℝ, T < S ∧ c < S ∧ b < S ∧
      tsupport ψ ⊆ PParabolic.spaceTimeCylinder D b S ∧ tsupport φ ⊆ PParabolic.spaceTimeCylinder D b S := by
  let K : Set (PParabolic.Space n × ℝ) := tsupport ψ ∪ tsupport φ
  have hK : IsCompact K := hcψ.union hcφ
  obtain ⟨B,hB⟩ := hK.bddAbove_image continuous_snd.continuousOn
  let S : ℝ := max (max (T+1) (c+1)) (B+1)
  have hTS : T < S := by dsimp [S]; linarith [le_max_left (T+1) (c+1),le_max_left (max (T+1) (c+1)) (B+1)]
  have hcS : c < S := by dsimp [S]; linarith [le_max_right (T+1) (c+1),le_max_left (max (T+1) (c+1)) (B+1)]
  have hBS : B < S := by dsimp [S]; linarith [le_max_right (max (T+1) (c+1)) (B+1)]
  refine ⟨S,hTS,hcS,hbT.trans hTS,?_,?_⟩
  · intro y hy
    have hyK : y ∈ K := Or.inl hy
    exact ⟨(hsψ hy).1,(hsψ hy).2,lt_of_le_of_lt (hB ⟨y,hyK,rfl⟩) hBS⟩
  · intro y hy
    have hyK : y ∈ K := Or.inr hy
    exact ⟨(hsφ hy).1,(hsφ hy).2,lt_of_le_of_lt (hB ⟨y,hyK,rfl⟩) hBS⟩


/-- Original compact whole-space obstacles have a common stabilizing ball
and three fixed penalty sequences on a horizon beyond the requested time. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.removal_original_obstacles_uniform_stabilization
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (a b T : ℝ) (hbT : b < T)
    (ψ φ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ) (hφ : Continuous φ)
    (hcψ : HasCompactSupport ψ) (hcφ : HasCompactSupport φ)
    (hψa : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) (hφa : ∀ y, 0 ≤ φ y ∧ φ y ≤ a)
    (hsψ : tsupport ψ ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioi b)
    (hsφ : tsupport φ ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioi b) :
    ∃ S : ℝ, T < S ∧
    ∃ R t₁ t₂ : ℝ, ∃ _hR : 0 < R, ∃ hbt₁ : b < t₁,
      ∃ ht₁t₂ : t₁ ≤ t₂, ∃ ht₂S : t₂ < S,
      tsupport ψ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂ ∧
      tsupport φ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂ ∧
    ∃ L : ℝ, 0 < L ∧
    ∃ u z v : ℕ → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L) b S,
      let hpE := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.degenerate_energy_embedding n p hp
      let hbt := hbt₁.trans (ht₁t₂.trans_lt ht₂S)
      let Good := fun (ξ : PParabolic.Space n × ℝ → ℝ) (paths : ℕ → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L) b S) =>
        ∀ j : ℕ,
          PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
            hpE hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ξ) (paths j) ∧
          ∀ (L' : ℝ) (hLL' : L ≤ L'),
            PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')
              hpE hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ξ)
              ((paths j).spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
                (fun _ hx => lt_of_lt_of_le hx hLL')) ∧
            ∀ Q : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L') b S,
              PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')
                hpE hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ξ) Q →
              (paths j).spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
                (fun _ hx => lt_of_lt_of_le hx hLL') = Q ∧
              ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b S,
                (PParabolic.euclideanBall L).indicator (paths j t : PParabolic.Space n → ℝ) =ᵐ[volume]
                  (PParabolic.euclideanBall L').indicator (Q t : PParabolic.Space n → ℝ)
      Good ψ u ∧ Good φ z ∧ Good (fun y => max (ψ y) (φ y)) v := by
  obtain ⟨S,hTS,_hTS',hbS,hsψS,hsφS⟩ := Wiener.Necessity.removal_global_later_horizon
    (univ : Set (PParabolic.Space n)) b T T hbT hbT ψ φ hcψ hcφ hsψ hsφ
  have hsψS' : tsupport ψ ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioo b S := hsψS
  have hsφS' : tsupport φ ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioo b S := hsφS
  obtain ⟨R,t₁,t₂,hR,hbt₁,ht₁t₂,ht₂S,hsψslab,hsφslab⟩ :=
    Wiener.Necessity.removal_global_common_slab b S hbS ψ φ hcψ hcφ hsψS' hsφS'
  refine ⟨S,hTS,R,t₁,t₂,hR,hbt₁,ht₁t₂,ht₂S,hsψslab,hsφslab,?_⟩
  exact Wiener.Necessity.removal_three_uniform_stabilized_families hn p hp R a b t₁ t₂ S hR
    hbt₁ ht₁t₂ ht₂S ψ φ hψ hφ hψa hφa hsψslab hsφslab
end Wiener.Necessity
