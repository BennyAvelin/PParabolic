/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.EulerBarDualIntegrability
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Averaging contractions and uniform dual budgets for the abstract Euler family. -/

@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section

namespace Wiener.Existence.Rothe

open Wiener.Resolutivity.Obstacle

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerDualBudgetT15GraphNormedAddCommGroup {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.V :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerDualBudgetT15GraphNormedSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.V :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerDualBudgetT15DualNormedAddCommGroup {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup (StrongDual ℝ d.V) :=
  PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerDualBudgetT15DualNormedSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ (StrongDual ℝ d.V) :=
  PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d

/-- The `L¹` norm of the piecewise cell-average dual path is contractive. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerPPath_L1_contraction {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N)
    (f : ℝ → StrongDual ℝ d.V)
    (hf : Integrable f (PParabolic.FunctionSpaces.timeMeasure d.T)) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      ‖PParabolic.Existence.Internal.Existence.Rothe.eulerPPath d N hN f t.val‖ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
    ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, ‖f t.val‖
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T := by
  let emb := MeasurableEmbedding.subtype_coe
    (s := Set.Ioo (0 : ℝ) d.T) measurableSet_Ioo
  have hmap : (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T).map
      (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → ℝ) = PParabolic.FunctionSpaces.timeMeasure d.T := by
    rw [PParabolic.FunctionSpaces.Evolution.timeMeasure, map_comap_subtype_coe measurableSet_Ioo]
    rfl
  have hf' : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => f t.val)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := by
    rw [← hmap, emb.integrable_map_iff] at hf
    exact hf
  have h := @PParabolic.Existence.Internal.Existence.Rothe.eulerUniformAverageL1 (StrongDual ℝ d.V)
    (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d)
    (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d) inferInstance d.T d.T_pos N hN
    (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => f t.val) hf'
  calc
    _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
        ‖@PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile (StrongDual ℝ d.V)
          (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d)
          (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d) 0 d.T d.T_pos N hN
          (fun s : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => f s.val) t‖
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun t =>
        congrArg (fun x : StrongDual ℝ d.V => ‖x‖)
          (PParabolic.Existence.Internal.Existence.Rothe.eulerPPath_eq_uniform d N hN f t)
    _ ≤ _ := h

/-- The essential supremum norm of the piecewise cell-average dual path is contractive. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerPPath_Linf_contraction {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N)
    (f : ℝ → StrongDual ℝ d.V)
    (hf : MemLp f (∞ : ℝ≥0∞) (PParabolic.FunctionSpaces.timeMeasure d.T)) :
    eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.Existence.Internal.Existence.Rothe.eulerPPath d N hN f t.val)
        ∞ (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
      eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => f t.val)
        ∞ (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := by
  let emb := MeasurableEmbedding.subtype_coe
    (s := Set.Ioo (0 : ℝ) d.T) measurableSet_Ioo
  have hmap : (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T).map
      (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → ℝ) = PParabolic.FunctionSpaces.timeMeasure d.T := by
    rw [PParabolic.FunctionSpaces.Evolution.timeMeasure, map_comap_subtype_coe measurableSet_Ioo]
    rfl
  have hf' : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => f t.val) ∞
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := by
    rw [← hmap, emb.memLp_map_measure_iff] at hf
    exact hf
  have h := @PParabolic.Existence.Internal.Existence.Rothe.eulerUniformAverageLinf (StrongDual ℝ d.V)
    (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d)
    (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d) inferInstance d.T d.T_pos N hN
    (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => f t.val) hf'
  have he : eLpNorm
      (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.Existence.Internal.Existence.Rothe.eulerPPath d N hN f t.val)
        ∞ (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) =
      eLpNorm (@PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile (StrongDual ℝ d.V)
        (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d)
        (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d) 0 d.T d.T_pos N hN
        (fun s : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => f s.val)) ∞
        (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := by
    apply eLpNorm_congr_ae
    exact Filter.Eventually.of_forall fun t => PParabolic.Existence.Internal.Existence.Rothe.eulerPPath_eq_uniform d N hN f t
  exact he.le.trans h

/-- The averaged actual Euler operator has a conjugate-power integral bound uniform in the
penalty parameter, grid, and knot values for fixed evolution data. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerUniformPAtBarIntegralGrowth {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (epsilon : ℝ) (he : 0 < epsilon)
      (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V),
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
        PParabolic.Existence.Internal.Existence.Rothe.eulerPAtBarNorm d epsilon he N hN u t.val ^ p.conjugate
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
        C * (d.T + ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
          ‖PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u t.val‖ ^ p.val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := by
  exact PParabolic.Existence.Internal.Existence.Rothe.eulerPAtBarIntegralGrowth d

/-- The discrete derivative has a conjugate-power integral bound when the averaged Euler
equations hold. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerUniformDStepIntegralGrowth {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (epsilon : ℝ) (he : 0 < epsilon)
      (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V),
      (∀ k : Fin N,
        PParabolic.Existence.Internal.Existence.Rothe.eulerDCell d N hN u k + PParabolic.Existence.Internal.Existence.Rothe.eulerBCellAverage d epsilon he N hN u k =
          PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
              d.T (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d)) k) →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
        PParabolic.Existence.Internal.Existence.Rothe.eulerDStepNorm d N hN u t.val ^ p.conjugate
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
      (2 : ℝ) ^ p.conjugate *
        ((∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
          PParabolic.Existence.Internal.Existence.Rothe.eulerQNorm d t.val ^ p.conjugate
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) + C *
          (d.T + ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
            ‖PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u t.val‖ ^ p.val
              ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) := by
  exact PParabolic.Existence.Internal.Existence.Rothe.eulerDStepIntegralGrowth d

end Wiener.Existence.Rothe
end
