/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.RegSol
public import PParabolic.Obstacle.Shifted.StrongShiftedFluxConvergence
import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.CommonWeakLimitData
public import PParabolic.Equation.Weak.Basic.Definitions
import PParabolic.Obstacle.Shifted.ObstacleExistenceAndStability.Composition
public import PParabolic.Obstacle.Shifted.ObstacleExistenceAndStability.SourceFamily
import PParabolic.Obstacle.Shifted.ObstacleExistenceAndStability.ConstructionInputs
import PParabolic.Obstacle.Shifted.ObstacleExistenceAndStability.SourceExistence
import PParabolic.Obstacle.Shifted.ObstacleExistenceAndStability.SourceUniqueness
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Obstacle
open MeasureTheory Filter Wiener
open scoped ENNReal Topology
local notation "C30Delta" => {δ : NNReal // 0 < δ ∧ δ ≤ 1}

private def c30_regularized_family_from_source_parents
    (p : PParabolic.Exponent) (n : ℕ)
 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n :=
  { solution := fun g data b δ => Classical.choice
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30_regularized_solution_exists p n (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data b δ)) }

/-- Construct a regularized family and identify its approximation limits. -/
private theorem c30_step1_full_approximation_identification
    (p : PParabolic.Exponent) (n : ℕ)
 :
    ∃ R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n, ∃ F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n,
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalSmoothPin p n F R ∧ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Step1PhysicalLimits p n F ∧
      (∀ (hp : p.val ≤ 2) (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g)
        (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g),
        Tendsto (fun δ : C30Delta =>
          let δ' : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p := ⟨δ.val, by simpa only [if_pos hp] using δ.property⟩
          PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data b δ' (R.solution g data b δ'))
          (comap (Subtype.val : C30Delta → NNReal) (nhdsWithin 0 (Set.Ioi 0)))
          (𝓝 (F.limit g data b.coefficient).U) ∧
        Tendsto (fun δ : C30Delta =>
          let δ' : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p := ⟨δ.val, by simpa only [if_pos hp] using δ.property⟩
          (R.solution g data b δ').maps.G (R.solution g data b δ').lim.u)
          (comap (Subtype.val : C30Delta → NNReal) (nhdsWithin 0 (Set.Ioi 0)))
          (𝓝 ((F.limit g data b.coefficient).G (F.limit g data b.coefficient).u))) ∧
      (∀ (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g)
        (a : Lp (PParabolic.HilbertVec n) p.q g.μ)
        (out : PParabolic.FunctionSpaces.Evolution.HPath g.D 0 g.T × Lp (PParabolic.HilbertVec n) p.q g.μ),
        (∀ seq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g a,
          (∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
            ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T,
              ‖(F.limit g data (seq.fields k).coefficient).U t - out.1 t‖ < ε) ∧
          Tendsto (fun k =>
            (F.limit g data (seq.fields k).coefficient).G
              (F.limit g data (seq.fields k).coefficient).u) atTop (𝓝 out.2)) →
        out = ((F.limit g data a).U, (F.limit g data a).G (F.limit g data a).u)) := by
  let R := c30_regularized_family_from_source_parents p n
  exact ⟨R, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30_identification_of_regularized_source_data p n R⟩

/-- Uniform obstacle-solution estimates and stability for the source data. -/
theorem _root_.PParabolic.Obstacle.Internal.Legacy.Resolutivity.Obstacle.c30_obstacle_solutions_and_stability
    (p : PParabolic.Exponent) (n : ℕ)
 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30ParentStatement p n := by
  let R := Wiener.Resolutivity.Obstacle.c30_regularized_family_from_source_parents p n
  obtain ⟨Cen, Cst, hCen, hCst, F, hClaims, hPin, hRegularized⟩ :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30_claims_of_regularized_family p n R
  exact ⟨Cen, Cst, hCen, hCst, F, R, hClaims, hPin, hRegularized⟩

end Wiener.Resolutivity.Obstacle
end
