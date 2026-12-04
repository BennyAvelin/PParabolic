/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.EulerCellCoercivity
public import PParabolic.Existence.Rothe.EulerCellAverageContinuity
public import PParabolic.Existence.Rothe.EulerCellMonotonicity
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Existence of the actual averaged Euler cell solutions and schemes. -/

@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Wiener.Existence.Rothe

open Wiener.Resolutivity.Obstacle

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCellSolverGraphNormedAddCommGroup
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    NormedAddCommGroup d.V :=
  PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphNormedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCellSolverGraphNormedSpace
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    NormedSpace ℝ d.V :=
  PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphNormedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCellSolverDualNormedAddCommGroup
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    NormedAddCommGroup (StrongDual ℝ d.V) := by
  exact @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ d.V ℝ
    (inferInstance : NormedAddCommGroup d.V) inferInstance inferInstance inferInstance
    (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphNormedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    inferInstance (RingHom.id ℝ) inferInstance

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCellSolverDualNormedSpace
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    NormedSpace ℝ (StrongDual ℝ d.V) := by
  exact @ContinuousLinearMap.toNormedSpace ℝ ℝ d.V ℝ
    (inferInstance : SeminormedAddCommGroup d.V)
    inferInstance inferInstance inferInstance
    (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphNormedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    inferInstance (RingHom.id ℝ) inferInstance ℝ inferInstance inferInstance inferInstance

/-- The stationary monotone-operator theorem with a positive pivot term. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.stationary_with_pivot {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] [TopologicalSpace.SeparableSpace V]
    (href : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V))
    (L : V →L[ℝ] StrongDual ℝ V) (B : V → StrongDual ℝ V)
    (hL : ∀ v, 0 ≤ L v v)
    (hmono : ∀ v w, 0 ≤ (B v - B w) (v-w))
    (hcont : Continuous B)
    (hbounded : ∀ R : ℝ, 0 ≤ R → ∃ C : ℝ, ∀ v, ‖v‖ ≤ R → ‖B v‖ ≤ C)
    (hcoercive : ∀ M : ℝ, ∃ R : ℝ, 0 < R ∧ ∀ v : V, R ≤ ‖v‖ →
      M ≤ ((L v + B v) v) / ‖v‖) :
    ∀ f : StrongDual ℝ V, ∃ v : V, L v + B v = f := by
  apply PParabolic.Analysis.Internal.Resolutivity.Obstacle.exists_stationary_monotone_solution href (fun v => L v + B v)
  · intro v w
    have h1 := hL (v-w)
    have h2 := hmono v w
    have hLdiff : L v - L w = L (v-w) := (L.map_sub v w).symm
    have heq : (L v + B v - (L w + B w)) (v-w) =
        L (v-w) (v-w) + (B v - B w) (v-w) := by
      rw [show L v + B v - (L w + B w) =
          (L v - L w) + (B v - B w) by abel,
        hLdiff, add_apply]
    rw [heq]
    linarith only [h1, h2]
  · exact L.continuous.add hcont
  · intro R hR
    obtain ⟨C, hC⟩ := hbounded R hR
    refine ⟨‖L‖ * R + C, ?_⟩
    intro v hv
    calc
      ‖L v + B v‖ ≤ ‖L v‖ + ‖B v‖ := norm_add_le _ _
      _ ≤ ‖L‖ * R + C := add_le_add
        ((L.le_opNorm v).trans
          (mul_le_mul_of_nonneg_left hv (norm_nonneg L))) (hC v hv)
  · exact hcoercive

/-- The stationary theorem constructs a solution for any dual forcing. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.euler_exists_cell_aux {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (k : Fin N)
    (f : StrongDual ℝ d.V) :
    ∃ u : d.V,
      (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)⁻¹ • PParabolic.Existence.Internal.Existence.Rothe.eulerPivot d
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) u) +
        PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he u) k = f := by
  letI : CompleteSpace d.V :=
    PParabolic.FunctionSpaces.Internal.sourceMixedGraph_complete p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  letI : TopologicalSpace.SeparableSpace d.V :=
    (PParabolic.Existence.Internal.Existence.Rothe.euler_graph_reflexive_separable d).2.some
  have href := (PParabolic.Existence.Internal.Existence.Rothe.euler_graph_reflexive_separable d).1
  let τ := PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN
  have hτ : 0 < τ := div_pos d.T_pos (by exact_mod_cast hN)
  let j := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  let L : d.V →L[ℝ] StrongDual ℝ d.V := (τ⁻¹ • PParabolic.Existence.Internal.Existence.Rothe.eulerPivot d).comp j
  let B : d.V → StrongDual ℝ d.V := fun v =>
    PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he v) k
  have hL : ∀ v : d.V, 0 ≤ L v v := by
    intro v
    change 0 ≤ τ⁻¹ * PParabolic.Existence.Internal.Existence.Rothe.eulerPivot d (j v) v
    rw [PParabolic.Existence.Internal.Existence.Rothe.euler_pivot_self]
    positivity
  have hm : ∀ v w : d.V, 0 ≤ (B v - B w) (v-w) := by
    intro v w
    exact PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage_monotone d epsilon he N hN k v w
  have hb : Continuous B := by
    dsimp [B]
    exact PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage_continuous_actual d epsilon he N hN k
  have hbounded : ∀ R : ℝ, 0 ≤ R → ∃ C : ℝ,
      ∀ v : d.V, ‖v‖ ≤ R → ‖B v‖ ≤ C := by
    intro R hR
    obtain ⟨C, _, hC⟩ :=
      PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage_bounded d epsilon he N hN k R hR
    exact ⟨C, hC⟩
  have hco : ∀ M : ℝ, ∃ R : ℝ, 0 < R ∧ ∀ v : d.V,
      R ≤ ‖v‖ → M ≤ ((L v + B v) v) / ‖v‖ := by
    intro M
    obtain ⟨R, hR, hRbound⟩ :=
      PParabolic.Existence.Internal.Existence.Rothe.euler_cell_coercive d epsilon he N hN k M
    refine ⟨R, hR, ?_⟩
    intro v hv
    have hh := hRbound v hv
    change M ≤ (τ⁻¹ * PParabolic.Existence.Internal.Existence.Rothe.eulerPivot d (j v) v + B v v) / ‖v‖ at hh
    change M ≤ (τ⁻¹ * PParabolic.Existence.Internal.Existence.Rothe.eulerPivot d (j v) v + B v v) / ‖v‖
    exact hh
  exact @PParabolic.Existence.Internal.Existence.Rothe.stationary_with_pivot d.V
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_complete p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    (PParabolic.Existence.Internal.Existence.Rothe.euler_graph_reflexive_separable d).2.some
    href L B hL hm hb hbounded hco f

/-- Shift a solution of a translated equation back to the desired forcing. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.exists_shifted_solution {V H W : Type*} [AddCommGroup H]
    [AddCommGroup W] (j : V → H) (T : H →+ W) (B : V → W)
    (q : W) (g : H) (h : ∃ u, T (j u) + B u = q + T g) :
    ∃ u, T (j u - g) + B u = q := by
  obtain ⟨u, hu⟩ := h
  refine ⟨u, ?_⟩
  rw [map_sub, sub_add_eq_add_sub]
  exact sub_eq_of_eq_add hu

/-- Solve a cell with a prescribed value datum and dual forcing. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.euler_exists_cell_forcing {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (k : Fin N)
    (g : PParabolic.FunctionSpaces.ValueLp (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain d.center d.radius))
    (q : StrongDual ℝ d.V) :
    ∃ u : d.V,
      (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)⁻¹ • PParabolic.Existence.Internal.Existence.Rothe.eulerPivot d
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) u - g) +
        PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he u) k = q := by
  let τ := PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN
  let j := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  let B : d.V → StrongDual ℝ d.V := fun v =>
    PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he v) k
  have hsolution : ∃ u : d.V,
      τ⁻¹ • PParabolic.Existence.Internal.Existence.Rothe.eulerPivot d (j u) + B u =
        q + τ⁻¹ • PParabolic.Existence.Internal.Existence.Rothe.eulerPivot d g :=
    PParabolic.Existence.Internal.Existence.Rothe.euler_exists_cell_aux d epsilon he N hN k
      (q + τ⁻¹ • PParabolic.Existence.Internal.Existence.Rothe.eulerPivot d g)
  exact PParabolic.Existence.Internal.Existence.Rothe.exists_shifted_solution j (τ⁻¹ • PParabolic.Existence.Internal.Existence.Rothe.eulerPivot d).toAddMonoidHom
    B q g hsolution

/-- Solve an Euler cell with the averaged source as forcing. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.euler_exists_cell {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (k : Fin N)
    (g : PParabolic.FunctionSpaces.ValueLp (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain d.center d.radius)) :
    ∃ u : d.V,
      (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)⁻¹ • PParabolic.Existence.Internal.Existence.Rothe.eulerPivot d
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) u - g) +
        PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he u) k =
          PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p
              (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
              (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d)) k := by
  exact PParabolic.Existence.Internal.Existence.Rothe.euler_exists_cell_forcing d epsilon he N hN k g
    (PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
        (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d)) k)

/-- Recursively choose a solution of each member of a finite sequence of
successor-step relations. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.finite_step_recursion {V : Type*} [Zero V]
    (N : ℕ) (hN : 1 ≤ N) (P : Fin N → V → V → Prop)
    (hstep : ∀ k : Fin N, ∀ v : V, ∃ w : V, P k v w) :
    ∃ u : Fin (N+1) → V, u 0 = 0 ∧
      ∀ k : Fin N, P k (u k.castSucc) (u k.succ) := by
  classical
  let chooseStep : Fin N → V → V := fun k v => Classical.choose (hstep k v)
  have chooseSpec : ∀ k v, P k v (chooseStep k v) :=
    fun k v => Classical.choose_spec (hstep k v)
  let f : ℕ → V := Nat.rec 0
    (fun m v => chooseStep ⟨min m (N-1), by omega⟩ v)
  refine ⟨fun j => f j.val, rfl, ?_⟩
  intro k
  have he : (⟨min k.val (N-1), by omega⟩ : Fin N) = k := by
    apply Fin.ext
    exact Nat.min_eq_left (by omega)
  change P k (f k.val) (f (k.val+1))
  change P k (f k.val)
    (chooseStep ⟨min k.val (N-1), by omega⟩ (f k.val))
  rw [he]
  exact chooseSpec k (f k.val)

/-- Solve a successor Euler step based at an arbitrary previous knot. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.euler_exists_graph_step {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (k : Fin N) (v : d.V) :
    ∃ w : d.V,
      (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)⁻¹ • PParabolic.Existence.Internal.Existence.Rothe.eulerPivot d
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (w-v)) +
        PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he w) k =
          PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p
              (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
              (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d)) k := by
  let j := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  let q : StrongDual ℝ d.V := PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d)) k
  obtain ⟨w, hw⟩ := PParabolic.Existence.Internal.Existence.Rothe.euler_exists_cell d epsilon he N hN k (j v)
  refine ⟨w, ?_⟩
  change (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)⁻¹ • PParabolic.Existence.Internal.Existence.Rothe.eulerPivot d (j (w-v)) +
    PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he w) k = q
  have hmap : j (w-v) = j w - j v := j.map_sub w v
  have heq :
      (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)⁻¹ • PParabolic.Existence.Internal.Existence.Rothe.eulerPivot d (j (w-v)) +
          PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he w) k =
        (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)⁻¹ • PParabolic.Existence.Internal.Existence.Rothe.eulerPivot d (j w - j v) +
          PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he w) k :=
    congrArg (fun y => (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)⁻¹ • PParabolic.Existence.Internal.Existence.Rothe.eulerPivot d y +
      PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he w) k) hmap
  exact heq.trans hw

/-- Starting from zero, all knots of the actual abstract Euler scheme exist. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.euler_exists_scheme {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) :
    ∃ u : Fin (N+1) → d.V, u 0 = 0 ∧ ∀ k : Fin N,
      PParabolic.Existence.Internal.Existence.Rothe.eulerDCell d N hN u k + PParabolic.Existence.Internal.Existence.Rothe.eulerBCellAverage d epsilon he N hN u k =
        PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
            (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d)) k := by
  let q : Fin N → StrongDual ℝ d.V := fun k => PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d)) k
  let P : Fin N → d.V → d.V → Prop := fun k v w =>
    (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)⁻¹ • PParabolic.Existence.Internal.Existence.Rothe.eulerPivot d
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (w-v)) +
      PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he w) k = q k
  have hstep : ∀ k : Fin N, ∀ v : d.V, ∃ w : d.V, P k v w := by
    intro k v
    exact PParabolic.Existence.Internal.Existence.Rothe.euler_exists_graph_step d epsilon he N hN k v
  obtain ⟨u, hu0, hu⟩ := PParabolic.Existence.Internal.Existence.Rothe.finite_step_recursion N hN P hstep
  refine ⟨u, hu0, ?_⟩
  intro k
  exact hu k

end Wiener.Existence.Rothe
end
