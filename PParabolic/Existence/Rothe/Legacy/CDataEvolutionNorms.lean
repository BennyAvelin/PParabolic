/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Legacy.EulerScheme
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


/-! Compatibility of the fixed-data graph norms with the canonical evolution norms. -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace Wiener.Resolutivity.Obstacle

local notation "EData" => (PParabolic.RotheData)
open scoped Lean.Elab.Command in
@[local app_unexpander PParabolic.RotheData]
private aux_def unexpand Wiener.Existence.Rothe.EvolutionData : Lean.PrettyPrinter.Unexpander := fun
  | `($f:ident) => Lean.withRef f `(EData)
  | _ => throw ()

/-- The two graph norm structures have the same projections. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEvolution_graphNormedAddCommGroup {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedAddCommGroup d =
      PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphNormedAddCommGroup p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) := rfl

/-- The dual norm is the canonical operator norm along either instance path. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEvolution_dualNormedAddCommGroup {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d =
      PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup (↑d : PParabolic.RotheData n p) := rfl

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEvolution_graph_norm {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (v : d.V) :
    @norm d.V (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedAddCommGroup d).toNorm v =
      @norm (↑d : PParabolic.RotheData n p).V
        (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphNormedAddCommGroup p
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)).toNorm v := rfl

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEvolution_dual_norm {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (v : StrongDual ℝ d.V) :
    @norm (StrongDual ℝ d.V) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d).toNorm v =
      @norm (StrongDual ℝ (↑d : PParabolic.RotheData n p).V)
        (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup
          (↑d : PParabolic.RotheData n p)).toNorm v := rfl

/-- The extended dual norm agrees along both normed-group paths. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEvolution_dual_enorm {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (v : StrongDual ℝ d.V) :
    (letI := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d; ‖v‖ₑ) =
      (letI := PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup
        (↑d : PParabolic.RotheData n p); ‖v‖ₑ) := rfl

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEvolution_dual_nnnorm {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (v : StrongDual ℝ d.V) :
    (letI := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d; ‖v‖₊) =
      (letI := PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup
        (↑d : PParabolic.RotheData n p); ‖v‖₊) := rfl

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEvolution_dual_memLp {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (q : ℝ≥0∞)
    (f : α → StrongDual ℝ d.V) :
    (letI := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d; MemLp f q μ) ↔
      (letI := PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup
        (↑d : PParabolic.RotheData n p); MemLp f q μ) := Iff.rfl

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEvolution_dual_eLpNorm {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (q : ℝ≥0∞)
    (f : α → StrongDual ℝ d.V) :
    (letI := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d; eLpNorm f q μ) =
      (letI := PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup
        (↑d : PParabolic.RotheData n p); eLpNorm f q μ) := rfl

/-- Both constructions use the same Bochner integral, including its norm and topology. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEvolution_dual_integral {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → StrongDual ℝ d.V) :
    @integral α (StrongDual ℝ d.V) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d) inferInstance μ f =
    @integral α (StrongDual ℝ (↑d : PParabolic.RotheData n p).V)
      (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup (↑d : PParabolic.RotheData n p))
      (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace (↑d : PParabolic.RotheData n p))
      inferInstance μ f := rfl

/-- The primal time norm uses the canonical Lp construction on the graph norm. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEvolution_timePrimalNormedAddCommGroup {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d = @Lp.instNormedAddCommGroup ℝ (↑d : PParabolic.RotheData n p).V
      inferInstance p.q (PParabolic.FunctionSpaces.timeMeasure d.T)
      (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphNormedAddCommGroup p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) ⟨p.q_one_lt.le⟩ := rfl

/-- Lifting either dual norm to time Lp gives the same normed-group structure. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEvolution_timeDualNormedAddCommGroup {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) :
    @Lp.instNormedAddCommGroup ℝ (StrongDual ℝ d.V) inferInstance p.dual.q
      (PParabolic.FunctionSpaces.timeMeasure d.T) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d)
      ⟨p.dual.q_one_lt.le⟩ =
    @Lp.instNormedAddCommGroup ℝ (StrongDual ℝ (↑d : PParabolic.RotheData n p).V) inferInstance p.dual.q
      (PParabolic.FunctionSpaces.timeMeasure d.T)
      (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup (↑d : PParabolic.RotheData n p))
      ⟨p.dual.q_one_lt.le⟩ := rfl

/-- Transport the entire source class before taking its cell average. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEvolution_qCellAverage {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) (k : Fin N) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)) k =
    PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage (↑d : PParabolic.RotheData n p) N hN
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
        (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection (↑d : PParabolic.RotheData n p))) k := by
  exact congrArg (fun f : d.XStar => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN f.val k)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.qTimeDual_toEvolutionData d)

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEvolution_step {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N+1) → d.V) (k : Fin N)
    (h : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDCell d N hN u k + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBCellAverage d epsilon he N hN u k =
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)) k) :
    PParabolic.Existence.Internal.Existence.Rothe.eulerDCell (↑d : PParabolic.RotheData n p) N hN u k +
        PParabolic.Existence.Internal.Existence.Rothe.eulerBCellAverage (↑d : PParabolic.RotheData n p) epsilon he N hN u k =
      PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage (↑d : PParabolic.RotheData n p) N hN
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
          (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection (↑d : PParabolic.RotheData n p))) k := by
  have hl := congrArg₂ (fun a b : StrongDual ℝ d.V => a + b)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDCell_eq_eulerDCell d N hN u k)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.eulerBCellAverage_toEvolutionData d epsilon he N hN u k)
  exact hl.symm.trans (h.trans (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEvolution_qCellAverage d N hN k))


end Wiener.Resolutivity.Obstacle
