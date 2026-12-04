/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.TimeSplicedComparison.RegSolMapIdentity
public import PParabolic.Existence.Rothe.Legacy.SmoothObstacleAdmissibility
import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.RegSolUniqueWeak
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
open MeasureTheory Wiener
open scoped ENNReal
noncomputable section
namespace Wiener.Resolutivity.Obstacle
attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC9Module

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_regsol_common_time_data {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (N : Set (PParabolic.Space n × ℝ)) (hN : IsOpen N)
    (B : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (hB : ContDiffOn ℝ (⊤ : ℕ∞) B N)
    (hC : closure (PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder d.center d.radius d.T) ⊆ N)
    (sigma : NNReal) (hsigma : if p.val ≤ 2 then 0 < sigma ∧ sigma ≤ 1 else sigma = 0)
    (s₁ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d) (s₂ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (({ neighborhood := N, isOpen_neighborhood := hN, field := B, smooth := hB, covers := hC, memLp := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_smooth_background_memLp d N hN B hB hC } : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d).data ⟨sigma, hsigma⟩)) :
    let u : Fin 2 → d.X := ![s₁.lim.u, s₂.lim.u]
    let f : Fin 2 → d.XStar := ![s₁.lim.du, s₂.lim.du]
    let U : Fin 2 → ℝ → d.H := ![s₁.ULimit, s₂.ULimit]
    (∀ i, ContinuousOn (U i) (Set.Icc 0 d.T)) ∧
    (∀ i, U i 0 = 0) ∧
    (∀ i, ∀ᵐ r ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      U i r = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (u i) r) ∧
    (∀ i, PParabolic.Existence.Internal.Resolutivity.Obstacle.c3EvolutionDerivativeIdentity d (u i) (f i)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact s₁.selected.c11_body.2.2.2.2.2.1
    · exact s₂.selected.c11_body.2.2.2.2.2.1
  · intro i
    fin_cases i
    · exact s₁.selected.c11_body.2.2.2.2.2.2.1
    · exact s₂.selected.c11_body.2.2.2.2.2.2.1
  · intro i
    fin_cases i
    · exact s₁.selected.c11_body.2.2.2.2.2.2.2.1
    · exact s₂.selected.c11_body.2.2.2.2.2.2.2.1
  · intro i
    fin_cases i
    · exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_rgu1_c14_weak_to_c3 d s₁.lim.u s₁.lim.du
        s₁.selected.c11_body.2.2.2.2.2.2.2.2.2.1
    · exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_rgu1_c14_weak_to_c3 d s₂.lim.u s₂.lim.du
        s₂.selected.c11_body.2.2.2.2.2.2.2.2.2.1

end Wiener.Resolutivity.Obstacle
end
