/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.EulerOperator
public import PParabolic.Analysis.LpDuality.Representation
public import PParabolic.Equation.Operator.VectorMinty
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Bases
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Generic time cells and common good times for the Euler evolution. -/

@[expose] public section
open MeasureTheory Filter Topology
open scoped ENNReal Topology
noncomputable section

namespace Wiener.Existence.Rothe

open Wiener.Resolutivity.Obstacle
open scoped Wiener.Existence.Rothe

local instance _root_.PParabolic.Existence.Internal.instEulerScheme46945a04 (p : PParabolic.Exponent) : ENNReal.HolderConjugate p.dual.q p.q :=
  p.holder_conjugate.symm

local instance _root_.PParabolic.Existence.Internal.instEulerScheme03e97983 (p : PParabolic.Exponent) : Fact (1 ≤ p.q) := ⟨p.q_one_lt.le⟩

local instance _root_.PParabolic.Existence.Internal.instEulerScheme8f71fa22 (p : PParabolic.Exponent) : Fact (1 ≤ p.dual.q) := ⟨p.dual.q_one_lt.le⟩

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.evolutionEulerSchemeESeminormedAddMonoid {E : Type*}
    [SeminormedAddGroup E] : ESeminormedAddMonoid E := by
  refine ⟨?_, ?_⟩
  · simp [enorm_eq_nnnorm]
  · intro x y
    calc
      ‖x + y‖ₑ = ↑‖x + y‖₊ := enorm_eq_nnnorm _
      _ ≤ ↑(‖x‖₊ + ‖y‖₊) := ENNReal.coe_le_coe.mpr (nnnorm_add_le x y)
      _ = ↑‖x‖₊ + ↑‖y‖₊ := by rw [ENNReal.coe_add]
      _ = ‖x‖ₑ + ‖y‖ₑ := by simp only [enorm_eq_nnnorm]

scoped instance _root_.PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphNormedAddCommGroup {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedAddCommGroup (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD

scoped instance _root_.PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphNormedSpace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.evolutionDataGraphNormedAddCommGroup {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.V :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.evolutionDataGraphNormedSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.V :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

-- Use the canonical operator structure so its topology and algebra projections match
-- the instances used by indicators and finite-sum integrability.
scoped instance _root_.PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    NormedAddCommGroup (StrongDual ℝ d.V) :=
  ContinuousLinearMap.toNormedAddCommGroup

scoped instance _root_.PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    NormedSpace ℝ (StrongDual ℝ d.V) := by
  letI : NormedAddCommGroup d.V :=
    PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  letI : NormedSpace ℝ d.V :=
    PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  exact @ContinuousLinearMap.toNormedSpace ℝ ℝ d.V ℝ
    (inferInstance : SeminormedAddCommGroup d.V)
    inferInstance inferInstance inferInstance
    (inferInstance : NormedSpace ℝ d.V)
    inferInstance (RingHom.id ℝ) inferInstance ℝ inferInstance inferInstance inferInstance

scoped instance _root_.PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualContinuousENorm {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : ContinuousENorm (StrongDual ℝ d.V) :=
  SeminormedAddGroup.toESeminormedAddMonoid.toContinuousENorm

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualESeminormedAddMonoid {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : ESeminormedAddMonoid (StrongDual ℝ d.V) :=
  @PParabolic.Existence.Internal.Existence.Rothe.evolutionEulerSchemeESeminormedAddMonoid (StrongDual ℝ d.V) inferInstance

/-- The canonical graph-dual topology associated to an evolution record. -/
@[instance_reducible] def _root_.PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualTopology {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : TopologicalSpace (StrongDual ℝ d.V) := by
  let hD := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  letI : NormedAddCommGroup d.V := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D) hD
  letI : NormedSpace ℝ d.V := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D) hD
  letI : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d
  exact inferInstance

/-- The graph-dual continuous enorm, with its topology made explicit. -/
@[instance_reducible] def _root_.PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualENorm {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    @ContinuousENorm (StrongDual ℝ d.V) (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualTopology d) := by
  letI : TopologicalSpace (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualTopology d
  letI : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d
  exact SeminormedAddGroup.toESeminormedAddMonoid.toContinuousENorm

/-- The Euler time step `T/N`. -/
def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerTau {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) (N : ℕ)
    (_hN : 1 ≤ N) : ℝ := d.T / (N : ℝ)

/-- The source time cell `((k-1)τ,kτ]`, indexed from zero in Lean. -/
def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCell {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) (N : ℕ)
    (hN : 1 ≤ N) (k : Fin N) : Set ℝ :=
  Set.Ioc ((k.val : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)
    (((k.val + 1 : ℕ) : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)

/-- A positive time up to the `m`th grid point lies in one of the first `m` cells. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.euler_grid_cover (tau : ℝ) :
    ∀ m : ℕ, ∀ t : ℝ, 0 < t → t ≤ (m : ℝ) * tau →
      ∃ k : Fin m, (k.val : ℝ) * tau < t ∧
        t ≤ ((k.val + 1 : ℕ) : ℝ) * tau := by
  intro m
  induction m with
  | zero =>
      intro t ht0 htm
      have hzero : t ≤ 0 := by simpa using htm
      linarith
  | succ m ih =>
      intro t ht0 htm
      by_cases hm : t ≤ (m : ℝ) * tau
      · obtain ⟨k, hklo, hkhi⟩ := ih t ht0 hm
        refine ⟨k.castSucc, ?_, ?_⟩
        · simpa using hklo
        · simpa using hkhi
      · have hklo : (m : ℝ) * tau < t := lt_of_not_ge hm
        refine ⟨⟨m, Nat.lt_succ_self m⟩, ?_, ?_⟩
        · simpa using hklo
        · simpa [Nat.cast_succ] using htm

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.euler_tau_mul_N {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N) :
    (N : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN = d.T := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  simp only [PParabolic.Existence.Internal.Existence.Rothe.eulerTau]
  field_simp [ne_of_gt hNpos]

/-- The source cells cover the open time interval `(0,T)`. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCell_cover {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (N : ℕ) (hN : 1 ≤ N) (t : Set.Ioo (0 : ℝ) d.T) :
    ∃ k : Fin N, t.1 ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have htau : 0 < PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN := div_pos d.T_pos hNpos
  have hmul := PParabolic.Existence.Internal.Existence.Rothe.euler_tau_mul_N d N hN
  have htop : t.1 ≤ (N : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN := by
    rw [hmul]
    exact t.2.2.le
  obtain ⟨k, hklo, hkhi⟩ :=
    PParabolic.Existence.Internal.Existence.Rothe.euler_grid_cover (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN) N t.1 t.2.1 htop
  exact ⟨k, hklo, hkhi⟩

/-- The source cells cover `(0,T]`, including the right endpoint. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCell_cover_Ioc {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (N : ℕ) (hN : 1 ≤ N) (t : Set.Ioc (0 : ℝ) d.T) :
    ∃ k : Fin N, t.1 ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have htau : 0 < PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN := div_pos d.T_pos hNpos
  have hmul := PParabolic.Existence.Internal.Existence.Rothe.euler_tau_mul_N d N hN
  have htop : t.1 ≤ (N : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN := by
    rw [hmul]
    exact t.2.2
  obtain ⟨k, hklo, hkhi⟩ :=
    PParabolic.Existence.Internal.Existence.Rothe.euler_grid_cover (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN) N t.1 t.2.1 htop
  exact ⟨k, hklo, hkhi⟩

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCell_other_not_mem {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N)
    (htau : 0 < PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN) (k j : Fin N) (hkj : k ≠ j) (t : ℝ)
    (htk : (k.val : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN < t ∧
      t ≤ ((k.val + 1 : ℕ) : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN) :
    t ∉ PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN j := by
  intro htj
  have hji : k.val ≠ j.val := by
    intro h
    exact hkj (Fin.ext h)
  have horder : k.val < j.val ∨ j.val < k.val := by omega
  rcases horder with hkj' | hjk'
  · have hstep : k.val + 1 ≤ j.val := by omega
    have hstepR : ((k.val + 1 : ℕ) : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast hstep
    have hgap : ((k.val + 1 : ℕ) : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN ≤
        (j.val : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN :=
      mul_le_mul_of_nonneg_right hstepR htau.le
    have hjlo : (j.val : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN < t := by
      simpa [PParabolic.Existence.Internal.Existence.Rothe.eulerCell] using htj.1
    have hkup : t ≤ ((k.val + 1 : ℕ) : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN := htk.2
    linarith
  · have hstep : j.val + 1 ≤ k.val := by omega
    have hstepR : ((j.val + 1 : ℕ) : ℝ) ≤ (k.val : ℝ) := by exact_mod_cast hstep
    have hgap : ((j.val + 1 : ℕ) : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN ≤
        (k.val : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN :=
      mul_le_mul_of_nonneg_right hstepR htau.le
    have hjup : t ≤ ((j.val + 1 : ℕ) : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN := by
      simpa [PParabolic.Existence.Internal.Existence.Rothe.eulerCell] using htj.2
    have hklo : (k.val : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN < t := htk.1
    linarith

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.euler_cellwise_const_apply {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N) {E : Type*}
    [AddCommMonoid E] (a : Fin N → E) (t : ℝ) (k : Fin N)
    (ht : t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k) (htau : 0 < PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN) :
    (∑ j : Fin N, (PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN j).indicator (fun _ : ℝ => a j) t) = a k := by
  classical
  rw [Finset.sum_eq_single k]
  · simp [ht]
  · intro j _ hne
    have hnot := PParabolic.Existence.Internal.Existence.Rothe.eulerCell_other_not_mem d N hN htau k j (Ne.symm hne) t
      (by simpa [PParabolic.Existence.Internal.Existence.Rothe.eulerCell] using ht)
    simp [hnot]
  · intro h
    exact (h (Finset.mem_univ _)).elim

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.euler_cellwise_fun_apply {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N) {E : Type*}
    [AddCommMonoid E] (f : Fin N → ℝ → E) (t : ℝ) (k : Fin N)
    (ht : t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k) (htau : 0 < PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN) :
    (∑ j : Fin N, (PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN j).indicator (f j) t) = f k t := by
  classical
  rw [Finset.sum_eq_single k]
  · simp [ht]
  · intro j _ hne
    have hnot := PParabolic.Existence.Internal.Existence.Rothe.eulerCell_other_not_mem d N hN htau k j (Ne.symm hne) t
      (by simpa [PParabolic.Existence.Internal.Existence.Rothe.eulerCell] using ht)
    simp [hnot]
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- The source cell average of a graph-dual-valued time function. -/
noncomputable def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N)
    (f : ℝ → StrongDual ℝ d.V) (k : Fin N) : StrongDual ℝ d.V := by
  letI : NormedAddCommGroup (StrongDual ℝ d.V) :=
    PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d
  letI : NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d
  exact (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)⁻¹ •
    @MeasureTheory.integral ℝ (StrongDual ℝ d.V)
      (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d) (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d)
      (inferInstance : MeasurableSpace ℝ)
      ((PParabolic.FunctionSpaces.timeMeasure d.T).restrict (PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k)) f

/-- The bounded source `q` on the product measure cylinder. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerQProduct_memLp {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    MemLp (fun y : PParabolic.Space n × ℝ => d.q y) ∞ (PParabolic.Existence.Rothe.productMeasure d) := by
  rw [← PParabolic.Existence.Rothe.cylinder_measure_eq d]
  exact Lp.memLp d.q

noncomputable def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerQProduct {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    Lp ℝ ∞ (PParabolic.Existence.Rothe.productMeasure d) :=
  (PParabolic.Existence.Internal.Existence.Rothe.eulerQProduct_memLp d).toLp (fun y => d.q y)

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerQProduct_ae {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    (PParabolic.Existence.Internal.Existence.Rothe.eulerQProduct d : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Rothe.productMeasure d] fun y => d.q y := by
  exact (PParabolic.Existence.Internal.Existence.Rothe.eulerQProduct_memLp d).coeFn_toLp

/-- The time-dual section associated with the product representative of `q`. -/
noncomputable def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerQSection {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :=
  PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6BoundedOutput d.dimension_pos p
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (PParabolic.Existence.Internal.Existence.Rothe.domain_bounded d)
    (PParabolic.Existence.Internal.Existence.Rothe.domain_measure_pos d) d.T d.T_pos (PParabolic.Existence.Internal.Existence.Rothe.eulerQProduct d)

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerQSection_source {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    PParabolic.Existence.Internal.sourceA6ResidualPairing p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
      (PParabolic.Existence.Internal.Existence.Rothe.eulerQProduct d)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
        (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d)) := by
  exact (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6BoundedOutput_spec d.dimension_pos p
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (PParabolic.Existence.Internal.Existence.Rothe.domain_bounded d)
    (PParabolic.Existence.Internal.Existence.Rothe.domain_measure_pos d) d.T d.T_pos (PParabolic.Existence.Internal.Existence.Rothe.eulerQProduct d)).1

/-- The piecewise-constant path value on one source cell. -/
def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerBarCell {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) (N : ℕ)
    (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) (k : Fin N) :
    PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k → d.V := fun _ => u k.succ

/-- The piecewise-constant source path has the stated value on every cell. -/
@[simp] theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerBarCell_apply {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V)
    (k : Fin N) (t : PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k) :
    PParabolic.Existence.Internal.Existence.Rothe.eulerBarCell d N hN u k t = u k.succ := rfl

/-- The piecewise-constant path, restricted to each source cell. -/
def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerBar {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) (N : ℕ)
    (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) :
    (k : Fin N) → PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k → d.V :=
  fun k t => PParabolic.Existence.Internal.Existence.Rothe.eulerBarCell d N hN u k t

/-- The affine interpolation between consecutive source knots on `[0,1]`. -/
def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerHatUnitSegment {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (N : ℕ) (u : Fin (N + 1) → d.V) (k : Fin N) (theta : ℝ) : d.H :=
  PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k.castSucc) +
    theta • (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
      (u k.succ) - PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
      (u k.castSucc))

/-- The affine interpolation takes the left knot at parameter zero. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerHatUnitSegment_left {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (N : ℕ) (u : Fin (N + 1) → d.V) (k : Fin N) :
    PParabolic.Existence.Internal.Existence.Rothe.eulerHatUnitSegment d N u k 0 =
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k.castSucc) := by
  simp [PParabolic.Existence.Internal.Existence.Rothe.eulerHatUnitSegment]
  rfl

/-- The affine interpolation takes the right knot at parameter one. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerHatUnitSegment_right {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (N : ℕ) (u : Fin (N + 1) → d.V) (k : Fin N) :
    PParabolic.Existence.Internal.Existence.Rothe.eulerHatUnitSegment d N u k 1 =
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k.succ) := by
  simp [PParabolic.Existence.Internal.Existence.Rothe.eulerHatUnitSegment]
  rfl

/-- The affine source path on one source time cell. -/
def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerHatSegment {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) (N : ℕ)
    (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) (k : Fin N) : ℝ → d.H :=
  fun t => PParabolic.Existence.Internal.Existence.Rothe.eulerHatUnitSegment d N u k
    ((t - (k.val : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN) / PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)

/-- The piecewise-affine interpolation, restricted to each closed source cell. -/
def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerHat {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) (N : ℕ)
    (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) :
    (k : Fin N) → Set.Icc ((k.val : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)
      (((k.val + 1 : ℕ) : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN) → d.H :=
  fun k t => PParabolic.Existence.Internal.Existence.Rothe.eulerHatSegment d N hN u k t.1

/-- The constant derivative on an affine source segment. -/
def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerHatSlope {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) (N : ℕ)
    (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) (k : Fin N) : d.H :=
  (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)⁻¹ • PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k.succ - u k.castSucc)

/-- The affine source segment is differentiable with the stated constant
slope, at every time. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerHatSegment_hasDerivAt {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V)
    (k : Fin N) (t : ℝ) :
    HasDerivAt (PParabolic.Existence.Internal.Existence.Rothe.eulerHatSegment d N hN u k)
      (PParabolic.Existence.Internal.Existence.Rothe.eulerHatSlope d N hN u k) t := by
  let tau := PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN
  let left := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    (u k.castSucc)
  let right := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    (u k.succ)
  let start := (k.val : ℝ) * tau
  have htau : tau ≠ 0 := by
    dsimp [tau, PParabolic.Existence.Internal.Existence.Rothe.eulerTau]
    exact ne_of_gt (div_pos d.T_pos (by exact_mod_cast hN))
  have htheta :
      HasDerivAt (fun s : ℝ => (s - start) / tau) tau⁻¹ t := by
    simpa [one_div] using ((hasDerivAt_id t).sub_const start).div_const tau
  have hsegment :
      HasDerivAt (fun s : ℝ => left + ((s - start) / tau) • (right - left))
        (tau⁻¹ • (right - left)) t := by
    exact HasDerivAt.const_add left (htheta.smul_const (right - left))
  have hfun : PParabolic.Existence.Internal.Existence.Rothe.eulerHatSegment d N hN u k =
      (fun s : ℝ => left + ((s - start) / tau) • (right - left)) := by
    funext s
    simp [PParabolic.Existence.Internal.Existence.Rothe.eulerHatSegment, PParabolic.Existence.Internal.Existence.Rothe.eulerHatUnitSegment, tau, left, right, start]
    rfl
  rw [hfun]
  change HasDerivAt (fun s : ℝ => left + ((s - start) / tau) • (right - left))
    (tau⁻¹ • PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
      (u k.succ - u k.castSucc)) t
  have hdiff : PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
      (u k.succ - u k.castSucc) = right - left := by
    dsimp [right, left]
    exact (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)).map_sub _ _
  rw [hdiff]
  exact hsegment

/-- The derivative of each source affine segment is its explicit slope. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerHatSegment_deriv {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V)
    (k : Fin N) (t : ℝ) :
    deriv (PParabolic.Existence.Internal.Existence.Rothe.eulerHatSegment d N hN u k) t = PParabolic.Existence.Internal.Existence.Rothe.eulerHatSlope d N hN u k :=
  (PParabolic.Existence.Internal.Existence.Rothe.eulerHatSegment_hasDerivAt d N hN u k t).deriv

/-- The dual pivot applied to the slope on one time cell. -/
noncomputable def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerDCell {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) (k : Fin N) :
    StrongDual ℝ d.V :=
  (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)⁻¹ • PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
      (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
        (u k.succ - u k.castSucc))

/-- `d_N` is the pivot image of the affine segment derivative. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerDCell_eq_pivotHatSlope {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V)
    (k : Fin N) :
    PParabolic.Existence.Internal.Existence.Rothe.eulerDCell d N hN u k = PParabolic.Existence.Internal.Existence.Rothe.eulerPivot d (PParabolic.Existence.Internal.Existence.Rothe.eulerHatSlope d N hN u k) := by
  change (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)⁻¹ • PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
      (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
        (u k.succ - u k.castSucc)) =
    PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
      ((PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)⁻¹ • PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k.succ - u k.castSucc))
  exact ((PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)).map_smul
    _ _).symm

/-- The derivative represented by its constant value on each source cell. -/
def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerD {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) (N : ℕ)
    (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) :
    (k : Fin N) → PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k → StrongDual ℝ d.V :=
  fun k _ => PParabolic.Existence.Internal.Existence.Rothe.eulerDCell d N hN u k

/-! Whole-line representatives and their restrictions to source time carriers. -/

noncomputable def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerPPath {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (N : ℕ) (hN : 1 ≤ N) (f : ℝ → StrongDual ℝ d.V) :
    ℝ → StrongDual ℝ d.V :=
  fun t => ∑ k : Fin N,
    (PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k).indicator
      (fun _ : ℝ => PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN f k) t

def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerPSource {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (N : ℕ) (hN : 1 ≤ N) (f : ℝ → StrongDual ℝ d.V) :
    Set.Ioc (0 : ℝ) d.T → StrongDual ℝ d.V :=
  fun t => PParabolic.Existence.Internal.Existence.Rothe.eulerPPath d N hN f t.1

def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) : ℝ → d.V :=
  fun t => ∑ k : Fin N,
    (PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k).indicator (fun _ : ℝ => u k.succ) t

def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerBarSource {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) :
    Set.Ioc (0 : ℝ) d.T → d.V :=
  fun t => PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u t.1

/-- The source cell average `b_N=P_N[B(.,bar u_N)]` on one cell. -/
noncomputable def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerBCellAverage {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) (k : Fin N) :
    StrongDual ℝ d.V :=
  PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he (u k.succ)) k

/-- The source cellwise-constant path `b_N=P_N[B(.,bar u_N)]`. -/
def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerBN {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) :
    (k : Fin N) → PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k → StrongDual ℝ d.V :=
  fun k _ => PParabolic.Existence.Internal.Existence.Rothe.eulerBCellAverage d epsilon he N hN u k

/-- On each cell, `b_N` is exactly the average of the operator at the value of
`bar u_N` on that cell. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerBN_cell {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) (k : Fin N) (t : PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k) :
    PParabolic.Existence.Internal.Existence.Rothe.eulerBN d epsilon he N hN u k t =
      PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he
        (PParabolic.Existence.Internal.Existence.Rothe.eulerBar d N hN u k t)) k := by
  simp [PParabolic.Existence.Internal.Existence.Rothe.eulerBN, PParabolic.Existence.Internal.Existence.Rothe.eulerBCellAverage, PParabolic.Existence.Internal.Existence.Rothe.eulerBar, PParabolic.Existence.Internal.Existence.Rothe.eulerBarCell]

/-- The time section `B(.,bar u_N)` on the source interval `(0,T]`. -/
noncomputable def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarSource {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) :
    Set.Ioc (0 : ℝ) d.T → StrongDual ℝ d.V :=
  fun t => PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he (PParabolic.Existence.Internal.Existence.Rothe.eulerBarSource d N hN u t) t.1

/-- A measurable representative of `B(.,bar u_N)` on the whole real line. -/
noncomputable def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarPath {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) :
    ℝ → StrongDual ℝ d.V :=
  fun t => ∑ k : Fin N,
    (PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k).indicator
      (PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he (u k.succ)) t

/-- The actual source time function `b_N=P_N[B(.,bar u_N)]` on `(0,T]`. -/
def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerBSource {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) :
    Set.Ioc (0 : ℝ) d.T → StrongDual ℝ d.V :=
  PParabolic.Existence.Internal.Existence.Rothe.eulerPSource d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarPath d epsilon he N hN u)

noncomputable def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) :
    ℝ → StrongDual ℝ d.V :=
  fun t => ∑ k : Fin N,
    (PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k).indicator
      (fun _ : ℝ => PParabolic.Existence.Internal.Existence.Rothe.eulerDCell d N hN u k) t

def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerDSource {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) :
    Set.Ioc (0 : ℝ) d.T → StrongDual ℝ d.V :=
  fun t => PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath d N hN u t.1

noncomputable def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) : ℝ → d.H := by
  classical
  exact fun t => if ht0 : t ≤ 0 then
      PParabolic.Existence.Internal.Existence.Rothe.eulerHatUnitSegment d N u ⟨0, by omega⟩ 0
    else if htT : d.T ≤ t then
      PParabolic.Existence.Internal.Existence.Rothe.eulerHatUnitSegment d N u ⟨N - 1, by omega⟩ 1
    else
      ∑ k : Fin N,
        (PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k).indicator (PParabolic.Existence.Internal.Existence.Rothe.eulerHatSegment d N hN u k) t

/-- The source piecewise-affine path `hat u_N` on `[0,T]`. -/
def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerHatSource {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) :
    Set.Icc (0 : ℝ) d.T → d.H :=
  fun t => PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u t.1

noncomputable def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerDPath {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) :
    ℝ → StrongDual ℝ d.V :=
  fun t => PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    (deriv (PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u) t)

/-- The derivative path on the open source interval `(0,T)`. -/
noncomputable def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerDerivativeSource {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) : Set.Ioo (0 : ℝ) d.T → StrongDual ℝ d.V :=
  fun t => PParabolic.Existence.Internal.Existence.Rothe.eulerDPath d N hN u t.1

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath_cell {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) (k : Fin N) (t : ℝ)
    (ht : t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k) :
    PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath d N hN u t = PParabolic.Existence.Internal.Existence.Rothe.eulerDCell d N hN u k := by
  unfold PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath
  exact PParabolic.Existence.Internal.Existence.Rothe.euler_cellwise_const_apply d N hN _ t k ht
    (div_pos d.T_pos (by exact_mod_cast hN))

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerDSource_cell {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) (k : Fin N) (t : Set.Ioc (0 : ℝ) d.T)
    (ht : t.1 ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k) :
    PParabolic.Existence.Internal.Existence.Rothe.eulerDSource d N hN u t = (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)⁻¹ •
      PParabolic.Existence.Internal.Existence.Rothe.eulerPivot d (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k.succ - u k.castSucc)) := by
  exact PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath_cell d N hN u k t.1 ht

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerPPath_cell {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N)
    (f : ℝ → StrongDual ℝ d.V) (k : Fin N) (t : ℝ)
    (ht : t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k) :
    PParabolic.Existence.Internal.Existence.Rothe.eulerPPath d N hN f t = PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN f k := by
  unfold PParabolic.Existence.Internal.Existence.Rothe.eulerPPath
  exact PParabolic.Existence.Internal.Existence.Rothe.euler_cellwise_const_apply d N hN _ t k ht
    (div_pos d.T_pos (by exact_mod_cast hN))

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerPSource_cell {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N)
    (f : ℝ → StrongDual ℝ d.V) (k : Fin N) (t : Set.Ioc (0 : ℝ) d.T)
    (ht : t.1 ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k) :
    PParabolic.Existence.Internal.Existence.Rothe.eulerPSource d N hN f t = PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN f k :=
  PParabolic.Existence.Internal.Existence.Rothe.eulerPPath_cell d N hN f k t.1 ht

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerPPath_integrable {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N)
    (f : ℝ → StrongDual ℝ d.V) :
    Integrable (PParabolic.Existence.Internal.Existence.Rothe.eulerPPath d N hN f) (PParabolic.FunctionSpaces.timeMeasure d.T) := by
  classical
  letI : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hterm : ∀ k : Fin N,
      Integrable ((PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k).indicator
        (fun _ : ℝ => PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN f k))
        (PParabolic.FunctionSpaces.timeMeasure d.T) := by
    intro k
    exact (integrable_const _).indicator measurableSet_Ioc
  unfold PParabolic.Existence.Internal.Existence.Rothe.eulerPPath
  exact integrable_finsetSum Finset.univ (fun k _ => hterm k)

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerBarSource_cell {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) (k : Fin N) (t : Set.Ioc (0 : ℝ) d.T)
    (ht : t.1 ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k) :
    PParabolic.Existence.Internal.Existence.Rothe.eulerBarSource d N hN u t = u k.succ := by
  unfold PParabolic.Existence.Internal.Existence.Rothe.eulerBarSource PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt
  exact PParabolic.Existence.Internal.Existence.Rothe.euler_cellwise_const_apply d N hN _ t.1 k ht
    (div_pos d.T_pos (by exact_mod_cast hN))

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt_stronglyMeasurable {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) : StronglyMeasurable (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u) := by
  classical
  letI : NormedAddCommGroup (StrongDual ℝ d.V) :=
    PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d
  unfold PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt
  exact Finset.stronglyMeasurable_fun_sum _ fun k _ =>
    stronglyMeasurable_const.indicator measurableSet_Ioc

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarPath_cell {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V)
    (k : Fin N) (t : ℝ) (ht : t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k) :
    PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarPath d epsilon he N hN u t = PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he (u k.succ) t := by
  unfold PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarPath
  exact PParabolic.Existence.Internal.Existence.Rothe.euler_cellwise_fun_apply d N hN _ t k ht
    (div_pos d.T_pos (by exact_mod_cast hN))

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarPath_integrable {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) :
    Integrable (PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarPath d epsilon he N hN u) (PParabolic.FunctionSpaces.timeMeasure d.T) := by
  classical
  have hterm : ∀ k : Fin N,
      Integrable ((PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k).indicator
        (PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he (u k.succ))) (PParabolic.FunctionSpaces.timeMeasure d.T) := by
    intro k
    exact (PParabolic.Existence.Internal.Existence.Rothe.eulerB_integrable d epsilon he (u k.succ)).indicator measurableSet_Ioc
  unfold PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarPath
  exact integrable_finsetSum Finset.univ (fun k _ => hterm k)

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarSource_eq_path {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V)
    (t : Set.Ioc (0 : ℝ) d.T) :
    PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarSource d epsilon he N hN u t =
      PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarPath d epsilon he N hN u t.1 := by
  obtain ⟨k, hcell⟩ := PParabolic.Existence.Internal.Existence.Rothe.eulerCell_cover_Ioc d N hN t
  rw [PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarSource, PParabolic.Existence.Internal.Existence.Rothe.eulerBarSource_cell d N hN u k t hcell,
    PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarPath_cell d epsilon he N hN u k t.1 hcell]

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerBSource_cell {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V)
    (k : Fin N) (t : Set.Ioc (0 : ℝ) d.T)
    (ht : t.1 ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k) :
    PParabolic.Existence.Internal.Existence.Rothe.eulerBSource d epsilon he N hN u t =
      PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarPath d epsilon he N hN u) k := by
  exact PParabolic.Existence.Internal.Existence.Rothe.eulerPSource_cell d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarPath d epsilon he N hN u) k t ht

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt_cell {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) (k : Fin N) (t : ℝ)
    (ht : t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k) (htT : t < d.T) :
    PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u t = PParabolic.Existence.Internal.Existence.Rothe.eulerHatSegment d N hN u k t := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have htau : 0 < PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN := div_pos d.T_pos hNpos
  change (k.val : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN < t ∧
      t ≤ ((k.val + 1 : ℕ) : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN at ht
  have ht0 : 0 < t := by
    have hk0 : 0 ≤ (k.val : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN :=
      mul_nonneg (Nat.cast_nonneg _) htau.le
    linarith
  unfold PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt
  simp only [dif_neg (not_le_of_gt ht0), dif_neg (not_le_of_gt htT)]
  exact PParabolic.Existence.Internal.Existence.Rothe.euler_cellwise_fun_apply d N hN _ t k ht htau

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerHatSource_restrict {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) (t : Set.Icc (0 : ℝ) d.T) :
    PParabolic.Existence.Internal.Existence.Rothe.eulerHatSource d N hN u t = PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u t.1 := rfl

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt_atKnot {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) (j : Fin (N + 1)) :
    PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u ((j.val : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN) =
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u j) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have htau : 0 < PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN := div_pos d.T_pos hNpos
  have hmul := PParabolic.Existence.Internal.Existence.Rothe.euler_tau_mul_N d N hN
  by_cases hj0 : j.val = 0
  · have hj : j = 0 := Fin.ext hj0
    subst j
    have htime0 : ((0 : Fin (N + 1)).val : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN = 0 := by simp
    have hpath : PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u 0 =
        PParabolic.Existence.Internal.Existence.Rothe.eulerHatUnitSegment d N u ⟨0, by omega⟩ 0 := by
      unfold PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt
      simp only [dif_pos (show (0 : ℝ) ≤ 0 from le_rfl)]
    rw [htime0]
    have hfin : (⟨0, by omega⟩ : Fin N).castSucc = (0 : Fin (N + 1)) := by
      apply Fin.ext
      rfl
    change PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u 0 =
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u 0)
    rw [hpath, PParabolic.Existence.Internal.Existence.Rothe.eulerHatUnitSegment_left]
    exact congrArg
      (fun i : Fin (N + 1) =>
        PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u i)) hfin
  · by_cases hjN : j.val = N
    · have hj : j = Fin.last N := Fin.ext hjN
      subst j
      have hlastval : (Fin.last N).val = N := rfl
      have htime : ((Fin.last N).val : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN = d.T := by
        rw [hlastval]
        exact hmul
      have hpath : PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u d.T =
          PParabolic.Existence.Internal.Existence.Rothe.eulerHatUnitSegment d N u ⟨N - 1, by omega⟩ 1 := by
        unfold PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt
        simp only [dif_neg (not_le_of_gt d.T_pos), dif_pos (le_rfl : d.T ≤ d.T)]
      have hpath_at_time :
          PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u
              (((Fin.last N).val : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN) =
            PParabolic.Existence.Internal.Existence.Rothe.eulerHatUnitSegment d N u ⟨N - 1, by omega⟩ 1 :=
        (congrArg (PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u) htime).trans hpath
      have hfin : (⟨N - 1, by omega⟩ : Fin N).succ = Fin.last N := by
        apply Fin.ext
        simp only [Fin.val_succ, Fin.val_last]
        omega
      have hright : PParabolic.Existence.Internal.Existence.Rothe.eulerHatUnitSegment d N u ⟨N - 1, by omega⟩ 1 =
          PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
            (u (⟨N - 1, by omega⟩ : Fin N).succ) :=
        PParabolic.Existence.Internal.Existence.Rothe.eulerHatUnitSegment_right d N u ⟨N - 1, by omega⟩
      have hlast :
          PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
            (u (⟨N - 1, by omega⟩ : Fin N).succ) =
          PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u (Fin.last N)) :=
        congrArg
          (fun i : Fin (N + 1) =>
            PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u i)) hfin
      exact hpath_at_time.trans (hright.trans hlast)
    · have hjpos : 0 < j.val := by omega
      have hjlt : j.val < N := by omega
      let k : Fin N := ⟨j.val - 1, by omega⟩
      have hkval : k.val + 1 = j.val := by dsimp [k]; omega
      have hkvalR : ((k.val + 1 : ℕ) : ℝ) = (j.val : ℝ) := by
        exact_mod_cast hkval
      have hcell : (j.val : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k := by
        change (k.val : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN <
            (j.val : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN ∧
          (j.val : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN ≤
            ((k.val + 1 : ℕ) : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN
        constructor
        · have hklt : k.val < j.val := by omega
          exact mul_lt_mul_of_pos_right (by exact_mod_cast hklt) htau
        · rw [hkvalR]
      have htT : (j.val : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN < d.T := by
        rw [← hmul]
        exact mul_lt_mul_of_pos_right (by exact_mod_cast hjlt) htau
      have hpath := PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt_cell d N hN u k _ hcell htT
      have hparam :
          ((j.val : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN -
            (k.val : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN) / PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN = 1 := by
        rw [← hkvalR]
        calc
          (((k.val + 1 : ℕ) : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN -
              (k.val : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN) / PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN =
            PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN / PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN := by
              congr 1
              push_cast
              ring
          _ = 1 := div_self (ne_of_gt htau)
      have hksucc : k.succ = j := by
        apply Fin.ext
        dsimp [k]
        omega
      rw [hpath]
      have hright : PParabolic.Existence.Internal.Existence.Rothe.eulerHatUnitSegment d N u k 1 =
          PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k.succ) :=
        PParabolic.Existence.Internal.Existence.Rothe.eulerHatUnitSegment_right d N u k
      have hfirst : PParabolic.Existence.Internal.Existence.Rothe.eulerHatUnitSegment d N u k
          (((j.val : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN -
            (k.val : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN) / PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN) =
          PParabolic.Existence.Internal.Existence.Rothe.eulerHatUnitSegment d N u k 1 := congrArg (PParabolic.Existence.Internal.Existence.Rothe.eulerHatUnitSegment d N u k) hparam
      have hlast : PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          (u k.succ) =
          PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u j) :=
        congrArg
          (fun i : Fin (N + 1) =>
            PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u i)) hksucc
      exact hfirst.trans (hright.trans hlast)

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerHatUnitSegment_glue {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (u : Fin (N + 1) → d.V)
    (k : Fin N) (hk : k.val + 1 < N) :
    PParabolic.Existence.Internal.Existence.Rothe.eulerHatUnitSegment d N u k 1 =
      PParabolic.Existence.Internal.Existence.Rothe.eulerHatUnitSegment d N u (⟨k.val + 1, hk⟩ : Fin N) 0 := by
  rw [PParabolic.Existence.Internal.Existence.Rothe.eulerHatUnitSegment_right, PParabolic.Existence.Internal.Existence.Rothe.eulerHatUnitSegment_left]
  have hfin : k.succ = (⟨k.val + 1, hk⟩ : Fin N).castSucc := by
    apply Fin.ext
    rfl
  exact congrArg
    (fun i : Fin (N + 1) =>
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u i)) hfin

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt_hasDerivAt {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) (k : Fin N) (t : ℝ)
    (ht : t ∈ Set.Ioo ((k.val : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)
      (((k.val + 1 : ℕ) : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)) :
    HasDerivAt (PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u)
      (PParabolic.Existence.Internal.Existence.Rothe.eulerHatSlope d N hN u k) t := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have htau : 0 < PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN := div_pos d.T_pos hNpos
  have hmul := PParabolic.Existence.Internal.Existence.Rothe.euler_tau_mul_N d N hN
  change (k.val : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN < t ∧
      t < ((k.val + 1 : ℕ) : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN at ht
  have hupperIndex : k.val + 1 ≤ N := Nat.succ_le_of_lt k.isLt
  have hupperIndexR : ((k.val + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast hupperIndex
  have hupperT : ((k.val + 1 : ℕ) : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN ≤ d.T := by
    rw [← hmul]
    exact mul_le_mul_of_nonneg_right hupperIndexR htau.le
  have htT : t < d.T := lt_of_lt_of_le ht.2 hupperT
  have hevent : ∀ᶠ s in nhds t,
      PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u s = PParabolic.Existence.Internal.Existence.Rothe.eulerHatSegment d N hN u k s := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    have hscell : s ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k := by
      change (k.val : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN < s ∧
        s ≤ ((k.val + 1 : ℕ) : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN
      exact ⟨hs.1, le_of_lt hs.2⟩
    have hsT : s < d.T := lt_of_lt_of_le hs.2 hupperT
    exact PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt_cell d N hN u k s hscell hsT
  exact (PParabolic.Existence.Internal.Existence.Rothe.eulerHatSegment_hasDerivAt d N hN u k t).congr_of_eventuallyEq hevent

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt_deriv_ae_cell {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) (k : Fin N) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k →
        PParabolic.Existence.Internal.Existence.Rothe.eulerDPath d N hN u t = PParabolic.Existence.Internal.Existence.Rothe.eulerDCell d N hN u k := by
  have hnot : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      t ≠ ((k.val + 1 : ℕ) : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN := by
    rw [ae_iff]
    simp [PParabolic.FunctionSpaces.timeMeasure, measure_singleton]
  filter_upwards [hnot] with t hne
  intro htcell
  change (k.val : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN < t ∧
    t ≤ ((k.val + 1 : ℕ) : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN at htcell
  have htupper : t < ((k.val + 1 : ℕ) : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN :=
    lt_of_le_of_ne htcell.2 hne
  have hder := PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt_hasDerivAt d N hN u k t
    ⟨htcell.1, htupper⟩
  calc
    PParabolic.Existence.Internal.Existence.Rothe.eulerDPath d N hN u t =
        PParabolic.Existence.Internal.Existence.Rothe.eulerPivot d (deriv (PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u) t) := rfl
    _ = PParabolic.Existence.Internal.Existence.Rothe.eulerPivot d (PParabolic.Existence.Internal.Existence.Rothe.eulerHatSlope d N hN u k) :=
      congrArg (PParabolic.Existence.Internal.Existence.Rothe.eulerPivot d) hder.deriv
    _ = PParabolic.Existence.Internal.Existence.Rothe.eulerDCell d N hN u k :=
      (PParabolic.Existence.Internal.Existence.Rothe.eulerDCell_eq_pivotHatSlope d N hN u k).symm

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt_differentiable_ae {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      ∃ k : Fin N,
        t ∈ Set.Ioo ((k.val : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)
          (((k.val + 1 : ℕ) : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN) ∧
        HasDerivAt (PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u)
          (PParabolic.Existence.Internal.Existence.Rothe.eulerHatSlope d N hN u k) t := by
  have hnot_each : ∀ k : Fin N, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      t ≠ ((k.val + 1 : ℕ) : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN := by
    intro k
    rw [ae_iff]
    simp [PParabolic.FunctionSpaces.timeMeasure, measure_singleton]
  have hnot_all : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ k : Fin N,
      t ≠ ((k.val + 1 : ℕ) : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN :=
    ae_all_iff.mpr hnot_each
  have hsource : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, t ∈ Set.Ioo (0 : ℝ) d.T :=
    self_mem_ae_restrict measurableSet_Ioo
  filter_upwards [hnot_all, hsource] with t hnot ht
  obtain ⟨k, hcell⟩ := PParabolic.Existence.Internal.Existence.Rothe.eulerCell_cover d N hN ⟨t, ht.1, ht.2⟩
  change (k.val : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN < t ∧
    t ≤ ((k.val + 1 : ℕ) : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN at hcell
  have htupper : t < ((k.val + 1 : ℕ) : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN :=
    lt_of_le_of_ne hcell.2 (hnot k)
  refine ⟨k, ⟨hcell.1, htupper⟩, ?_⟩
  exact PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt_hasDerivAt d N hN u k t ⟨hcell.1, htupper⟩

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath_eq_deriv_ae {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath d N hN u t =
        PParabolic.Existence.Internal.Existence.Rothe.eulerPivot d (deriv (PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u) t) := by
  filter_upwards [PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt_differentiable_ae d N hN u] with t h
  obtain ⟨k, ht, hder⟩ := h
  have hc : t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k := ⟨ht.1, ht.2.le⟩
  calc
    PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath d N hN u t = PParabolic.Existence.Internal.Existence.Rothe.eulerDCell d N hN u k :=
      PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath_cell d N hN u k t hc
    _ = PParabolic.Existence.Internal.Existence.Rothe.eulerPivot d (PParabolic.Existence.Internal.Existence.Rothe.eulerHatSlope d N hN u k) :=
      PParabolic.Existence.Internal.Existence.Rothe.eulerDCell_eq_pivotHatSlope d N hN u k
    _ = PParabolic.Existence.Internal.Existence.Rothe.eulerPivot d (deriv (PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u) t) :=
      congrArg (PParabolic.Existence.Internal.Existence.Rothe.eulerPivot d) hder.deriv.symm

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerDSource_eq_deriv_ae {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      ∀ ht : t ∈ Set.Ioc (0 : ℝ) d.T,
        PParabolic.Existence.Internal.Existence.Rothe.eulerDSource d N hN u ⟨t, ht⟩ =
          PParabolic.Existence.Internal.Existence.Rothe.eulerPivot d (deriv (PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u) t) := by
  filter_upwards [PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath_eq_deriv_ae d N hN u] with t ht
  intro htime
  exact ht

noncomputable def _root_.PParabolic.Existence.Internal.Existence.Rothe.evolutionVectorDenseSet (n : ℕ) : Set (PParabolic.HilbertVec n) :=
  Classical.choose (TopologicalSpace.exists_countable_dense (PParabolic.HilbertVec n))

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.evolutionVectorDenseSet_spec (n : ℕ) :
    (PParabolic.Existence.Internal.Existence.Rothe.evolutionVectorDenseSet n).Countable ∧ Dense (PParabolic.Existence.Internal.Existence.Rothe.evolutionVectorDenseSet n) :=
  Classical.choose_spec (TopologicalSpace.exists_countable_dense (PParabolic.HilbertVec n))

/-- The common full-measure set of times where all field data needed for a
spatial Carathéodory section are simultaneously available.  Measurability is
recorded first on one countable dense vector set; continuity then gives it for
every vector. -/
def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) : Set ℝ :=
  {t | t ∈ Set.Ioc (0 : ℝ) d.T ∧
    MemLp (fun x : PParabolic.Space n => d.coefficient (x,t)) ∞ (PParabolic.FunctionSpaces.spatialMeasure d.D) ∧
    AEStronglyMeasurable (fun x : PParabolic.Space n => d.psiExtension (x,t))
      (PParabolic.FunctionSpaces.spatialMeasure d.D) ∧
    (∀ z : {z : PParabolic.HilbertVec n // z ∈ PParabolic.Existence.Internal.Existence.Rothe.evolutionVectorDenseSet n},
      AEStronglyMeasurable (fun x : PParabolic.Space n => PParabolic.RotheData.fullF d (x,t) z.val)
        (PParabolic.FunctionSpaces.spatialMeasure d.D)) ∧
    (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D, Continuous (PParabolic.RotheData.fullF d (x,t))) ∧
    (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D, ∀ z,
      ‖PParabolic.RotheData.fullF d (x,t) z‖ ≤ d.C * (d.G + ‖z‖) ^ (p.val - 1)) ∧
    (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D, ∀ z w,
      0 ≤ inner ℝ (PParabolic.RotheData.fullF d (x,t) z - PParabolic.RotheData.fullF d (x,t) w)
        (z - w)) ∧
    (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D, ∀ z,
      d.c * ‖z‖ ^ p.val - d.C * d.B ≤
        inner ℝ (PParabolic.RotheData.fullF d (x,t) z) z)}

private theorem ae_spatial_sections {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) {P : PParabolic.Space n × ℝ → Prop}
    (hP : ∀ᵐ y ∂PParabolic.Existence.Rothe.productMeasure d, P y) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D, P (x,t) := by
  letI : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Existence.Rothe.domain_bounded d).measure_lt_top.ne
  letI : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  exact Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap
      (μ := PParabolic.FunctionSpaces.timeMeasure d.T) (ν := PParabolic.FunctionSpaces.spatialMeasure d.D)).quasiMeasurePreserving.ae hP)

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerSpatialSections_ae {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) {P : PParabolic.Space n × ℝ → Prop}
    (hP : ∀ᵐ y ∂PParabolic.Existence.Rothe.productMeasure d, P y) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D, P (x,t) :=
  Wiener.Existence.Rothe.ae_spatial_sections d hP

private theorem fullF_section_aestronglyMeasurable_ae {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (z : PParabolic.HilbertVec n) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      AEStronglyMeasurable (fun x : PParabolic.Space n => PParabolic.RotheData.fullF d (x,t) z)
        (PParabolic.FunctionSpaces.spatialMeasure d.D) := by
  letI : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Existence.Rothe.domain_bounded d).measure_lt_top.ne
  letI : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  exact (PParabolic.Existence.Internal.Existence.Rothe.fullF_aestronglyMeasurable d z).prodMk_right

private theorem fullF_section_measurable_of_dense {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (t : ℝ)
    (hdense : ∀ z : {z : PParabolic.HilbertVec n // z ∈ PParabolic.Existence.Internal.Existence.Rothe.evolutionVectorDenseSet n},
      AEStronglyMeasurable (fun x : PParabolic.Space n => PParabolic.RotheData.fullF d (x,t) z.val)
        (PParabolic.FunctionSpaces.spatialMeasure d.D))
    (hcont : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D, Continuous (PParabolic.RotheData.fullF d (x,t)))
    (z : PParabolic.HilbertVec n) :
    AEStronglyMeasurable (fun x : PParabolic.Space n => PParabolic.RotheData.fullF d (x,t) z)
      (PParabolic.FunctionSpaces.spatialMeasure d.D) := by
  classical
  let S := PParabolic.Existence.Internal.Existence.Rothe.evolutionVectorDenseSet n
  let hS := PParabolic.Existence.Internal.Existence.Rothe.evolutionVectorDenseSet_spec n
  have hzmem : z ∈ closure S := hS.2 z
  have hnebot : NeBot (𝓝 z ⊓ Filter.principal S) := by
    have hwithin : NeBot (𝓝[S] z) := mem_closure_iff_nhdsWithin_neBot.mp hzmem
    simpa [nhdsWithin] using hwithin
  letI : NeBot (𝓝 z ⊓ Filter.principal S) := hnebot
  obtain ⟨s, hs⟩ := Filter.exists_seq_tendsto (𝓝 z ⊓ Filter.principal S)
  have hSnonempty : S.Nonempty := by
    by_contra h
    have hEq : S = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    have hzcl : z ∈ closure S := hS.2 z
    simpa [hEq] using hzcl
  let s₀ := Classical.choose hSnonempty
  have hsS : ∀ᶠ k : ℕ in atTop, s k ∈ S := by
    exact hs.eventually
      ((Filter.eventually_mem_principal S).filter_mono inf_le_right)
  let s' : ℕ → PParabolic.HilbertVec n := fun k => if hk : s k ∈ S then s k else s₀
  have hs'mem : ∀ k, s' k ∈ S := by
    intro k
    by_cases hk : s k ∈ S
    · simp [s', hk]
    · simp only [s', dif_neg hk]
      exact Classical.choose_spec hSnonempty
  have hs'eventually : s' =ᶠ[atTop] s := by
    filter_upwards [hsS] with k hk
    simp [s', hk]
  have hs'tendsto : Tendsto s' atTop (𝓝 z) :=
    (hs.mono_right inf_le_left).congr' hs'eventually.symm
  apply aestronglyMeasurable_of_tendsto_ae atTop
    (fun k => hdense ⟨s' k, hs'mem k⟩) ?_
  filter_upwards [hcont] with x hx
  exact (hx.tendsto z).comp hs'tendsto

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime_field_section_measurable {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (t : ℝ) (ht : t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime d) (z : PParabolic.HilbertVec n) :
    AEStronglyMeasurable (fun x : PParabolic.Space n => PParabolic.RotheData.fullF d (x,t) z)
      (PParabolic.FunctionSpaces.spatialMeasure d.D) := by
  rcases ht with ⟨_, _, _, hdense, hcont, _, _, _⟩
  exact Wiener.Existence.Rothe.fullF_section_measurable_of_dense d t hdense hcont z

/-- Almost every source time is a common good time.  The proof intersects the
Fubini sections for the obstacle, the coefficient, the field on a countable
dense set, and the field's a.e. continuity, growth and monotonicity sets. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime_ae {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime d := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let ν := PParabolic.FunctionSpaces.timeMeasure d.T
  let μν := PParabolic.Existence.Rothe.productMeasure d
  letI : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Existence.Rothe.domain_bounded d).measure_lt_top.ne
  letI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  letI : IsFiniteMeasure μν := by
    change IsFiniteMeasure (PParabolic.Existence.Rothe.productMeasure d)
    rw [← PParabolic.Existence.Rothe.cylinder_measure_eq d]
    exact PParabolic.Existence.Internal.Existence.Rothe.cylinder_finite d
  have hcoeff : MemLp d.coefficient ∞ μν := PParabolic.Existence.Internal.Existence.Rothe.coefficient_memLp_product d
  have hcoeffBound : ∀ᵐ y ∂μν, ‖d.coefficient y‖ ≤ lpNorm d.coefficient ∞ μν :=
    ae_le_lpNorm_exponent_top hcoeff
  have hcoeffBoundSections := Wiener.Existence.Rothe.ae_spatial_sections d hcoeffBound
  have hcoeffMeasSections := hcoeff.aestronglyMeasurable.prodMk_right
  have hpsiSections := (PParabolic.Existence.Internal.Existence.Rothe.psi_aestronglyMeasurable_product d).prodMk_right
  have hcontSections := Wiener.Existence.Rothe.ae_spatial_sections d (PParabolic.Existence.Internal.Existence.Rothe.fullF_continuous_ae d)
  have hgrowthSections := Wiener.Existence.Rothe.ae_spatial_sections d (PParabolic.Existence.Internal.Existence.Rothe.fullF_growth_ae d)
  have hmonoSections := Wiener.Existence.Rothe.ae_spatial_sections d (PParabolic.Existence.Internal.Existence.Rothe.fullF_monotone_ae d)
  have hcoerciveSections := Wiener.Existence.Rothe.ae_spatial_sections d (PParabolic.Existence.Internal.Existence.Rothe.fullF_coercive_ae d)
  have hdenseSections :
      ∀ᵐ t ∂ν, ∀ z : {z : PParabolic.HilbertVec n // z ∈ PParabolic.Existence.Internal.Existence.Rothe.evolutionVectorDenseSet n},
        AEStronglyMeasurable (fun x : PParabolic.Space n => PParabolic.RotheData.fullF d (x,t) z.val) μ := by
    letI : Countable {z : PParabolic.HilbertVec n // z ∈ PParabolic.Existence.Internal.Existence.Rothe.evolutionVectorDenseSet n} :=
      (PParabolic.Existence.Internal.Existence.Rothe.evolutionVectorDenseSet_spec n).1.to_subtype
    exact ae_all_iff.mpr fun z => Wiener.Existence.Rothe.fullF_section_aestronglyMeasurable_ae d z.val
  have hsource : ∀ᵐ t ∂ν, t ∈ Set.Ioc (0 : ℝ) d.T := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with t ht
    exact ⟨ht.1, ht.2.le⟩
  filter_upwards [hsource, hcoeffMeasSections, hcoeffBoundSections, hpsiSections,
    hdenseSections, hcontSections, hgrowthSections, hmonoSections, hcoerciveSections]
    with t ht hcm hcb hps hdense hc hg hm hco
  have hcoeffLp : MemLp (fun x : PParabolic.Space n => d.coefficient (x,t)) ∞ μ :=
    MemLp.of_bound (hcm.mono fun x hx => hx) (lpNorm d.coefficient ∞ μν) hcb
  exact ⟨ht, hcoeffLp, hps, hdense, hc, hg, hm, hco⟩

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCommonFlux_growth_bound {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (t : ℝ) (ht : t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime d) :
    ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D, ∀ z,
      ‖PParabolic.RotheData.fullF d (x,t) z‖ ≤
        (d.C * (2 : ℝ) ^ (p.val - 1)) *
          (d.G ^ (p.val - 1) + ‖z‖ ^ (p.val - 1)) := by
  let r : ℝ := p.val - 1
  have hr : 0 < r := sub_pos.mpr p.one_lt
  rcases ht with ⟨_, _, _, _, _, hgrowth, _⟩
  filter_upwards [hgrowth] with x hx
  intro z
  have hsum := PParabolic.Existence.Internal.Existence.Rothe.evolution_rpow_sum_estimate r d.G ‖z‖ hr d.G_nonneg (norm_nonneg z)
  calc
    ‖PParabolic.RotheData.fullF d (x,t) z‖ ≤ d.C * (d.G + ‖z‖) ^ r := by
      simpa only [r] using hx z
    _ ≤ d.C * ((2 : ℝ) ^ r * (d.G ^ r + ‖z‖ ^ r)) :=
      mul_le_mul_of_nonneg_left hsum d.C_pos.le
    _ = (d.C * (2 : ℝ) ^ r) * (d.G ^ r + ‖z‖ ^ r) := by ring

/-- The fixed-time flux density in the spatial dual Lebesgue space. -/
noncomputable def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCommonFluxAtTime {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (t : ℝ) (ht : t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime d) (v : d.V) :
    Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D) := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let _ : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Existence.Rothe.domain_bounded d).measure_lt_top.ne
  let G : PParabolic.Space n → PParabolic.HilbertVec n → PParabolic.HilbertVec n :=
    fun x z => PParabolic.RotheData.fullF d (x,t) z
  have hm : ∀ z, AEStronglyMeasurable (fun x => G x z) μ :=
    fun z => PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime_field_section_measurable d t ht z
  have hc := ht.2.2.2.2.1
  let r : ℝ := p.val - 1
  let g : PParabolic.Space n → ℝ := fun _ => d.G ^ r
  let C' : ℝ := d.C * (2 : ℝ) ^ r
  have hg : MemLp g p.dual.q μ := memLp_const _
  have hbound : ∀ᵐ x ∂μ, ∀ z, ‖G x z‖ ≤ C' * (g x + ‖z‖ ^ r) := by
    filter_upwards [PParabolic.Existence.Internal.Existence.Rothe.eulerCommonFlux_growth_bound d t ht] with x hx
    intro z
    simpa [G, C', g, r] using hx z
  exact PParabolic.Analysis.Internal.vectorNemytskii p G hm hc g hg C' hbound (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v)

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCommonFluxAtTime_ae {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (t : ℝ) (ht : t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime d) (v : d.V) :
    (PParabolic.Existence.Internal.Existence.Rothe.eulerCommonFluxAtTime d t ht v : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure d.D] fun x => PParabolic.RotheData.fullF d (x,t) (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v x) := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let _ : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Existence.Rothe.domain_bounded d).measure_lt_top.ne
  let G : PParabolic.Space n → PParabolic.HilbertVec n → PParabolic.HilbertVec n :=
    fun x z => PParabolic.RotheData.fullF d (x,t) z
  have hm : ∀ z, AEStronglyMeasurable (fun x => G x z) μ :=
    fun z => PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime_field_section_measurable d t ht z
  have hc := ht.2.2.2.2.1
  let r : ℝ := p.val - 1
  let g : PParabolic.Space n → ℝ := fun _ => d.G ^ r
  let C' : ℝ := d.C * (2 : ℝ) ^ r
  have hg : MemLp g p.dual.q μ := memLp_const _
  have hbound : ∀ᵐ x ∂μ, ∀ z, ‖G x z‖ ≤ C' * (g x + ‖z‖ ^ r) := by
    filter_upwards [PParabolic.Existence.Internal.Existence.Rothe.eulerCommonFlux_growth_bound d t ht] with x hx
    intro z
    simpa [G, C', g, r] using hx z
  unfold PParabolic.Existence.Internal.Existence.Rothe.eulerCommonFluxAtTime
  change (PParabolic.Analysis.Internal.vectorNemytskii p G hm hc g hg C' hbound (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v) :
    PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[μ] _
  exact PParabolic.Analysis.Internal.coeFn_vectorNemytskii p G hm hc g hg C' hbound (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v)

/-- The capped-penalty density at a common source time. -/
noncomputable def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCommonPenaltyAtTime {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon) (t : ℝ)
    (ht : t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime d) (v : d.V) :
    Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D) := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Existence.Rothe.domain_bounded d).measure_lt_top.ne
  let h := fun x : PParabolic.Space n => d.coefficient (x,t)
  let psi := fun x : PParabolic.Space n => d.psiExtension (x,t)
  let hD := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let u := PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD v
  rcases ht with ⟨_, hh, hpsi, _, _, _, _⟩
  have hraw := PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyRaw_memLp_top p epsilon he h psi hh hpsi u
  exact (hraw.mono_exponent le_top).toLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyRaw p epsilon h psi u)

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCommonPenaltyAtTime_ae {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon) (t : ℝ)
    (ht : t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime d) (v : d.V) :
    (PParabolic.Existence.Internal.Existence.Rothe.eulerCommonPenaltyAtTime d epsilon he t ht v : PParabolic.Space n → ℝ) =ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure d.D] PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyRaw p epsilon
        (fun x : PParabolic.Space n => d.coefficient (x,t))
        (fun x : PParabolic.Space n => d.psiExtension (x,t))
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Existence.Rothe.domain_bounded d).measure_lt_top.ne
  let h := fun x : PParabolic.Space n => d.coefficient (x,t)
  let psi := fun x : PParabolic.Space n => d.psiExtension (x,t)
  let hD := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let u := PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD v
  rcases ht with ⟨_, hh, hpsi, _, _, _, _⟩
  have hraw := PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyRaw_memLp_top p epsilon he h psi hh hpsi u
  change (((hraw.mono_exponent le_top).toLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyRaw p epsilon h psi u) :
    Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D)) : PParabolic.Space n → ℝ) =ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure d.D] PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyRaw p epsilon h psi u
  exact (hraw.mono_exponent le_top).coeFn_toLp

/-- The flux component as a continuous spatial functional on the source graph. -/
noncomputable def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerSpatialFluxAction {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p)
    (g : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D)) : StrongDual ℝ d.V :=
  PParabolic.Existence.Internal.Existence.Rothe.spatialFluxMap d g

private theorem eulerSpatialFluxAction_apply {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p)
    (g : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D)) (w : d.V) :
    PParabolic.Existence.Internal.Existence.Rothe.eulerSpatialFluxAction d g w = PParabolic.Analysis.Internal.fluxLpPairing p g (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d w) :=
  PParabolic.Existence.Internal.Existence.Rothe.spatialFluxMap_apply d g w

/-- The penalty component as a continuous spatial functional on the source graph. -/
noncomputable def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCommonPenaltyActionAtTime {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon) (t : ℝ)
    (ht : t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime d) (v : d.V) : StrongDual ℝ d.V :=
  (PParabolic.Analysis.Internal.LpDuality.integralPairing p
    (PParabolic.Existence.Internal.Existence.Rothe.eulerCommonPenaltyAtTime d epsilon he t ht v)).comp
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))

/-- The pointwise source Euler operator on the common good-time set. -/
noncomputable def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon) (t : ℝ)
    (ht : t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime d) (v : d.V) : StrongDual ℝ d.V :=
  PParabolic.Existence.Internal.Existence.Rothe.eulerSpatialFluxAction d (PParabolic.Existence.Internal.Existence.Rothe.eulerCommonFluxAtTime d t ht v) +
    PParabolic.Existence.Internal.Existence.Rothe.eulerCommonPenaltyActionAtTime d epsilon he t ht v

/-- The integrand for the spatial pairing of the source Euler operator. -/
def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerBPairingIntegrand {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (epsilon : ℝ) (v w : d.V) (t : ℝ) : PParabolic.Space n → ℝ := by
  let hD := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  exact fun x =>
    inner ℝ (PParabolic.RotheData.fullF d (x,t) (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v x)) (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d w x) +
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon (fun y => d.coefficient y) (x,t)
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD v x -
          d.psiExtension (x,t)) *
        PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD w x

/-- On one common full-measure set of times, every spatial Euler pairing is
integrable and represents the source Euler operator. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerB_aePairing {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (v : d.V) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ w : d.V,
      Integrable (PParabolic.Existence.Internal.Existence.Rothe.eulerBPairingIntegrand d epsilon v w t)
        (PParabolic.FunctionSpaces.spatialMeasure d.D) ∧
      PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he v t w =
        ∫ x, PParabolic.Existence.Internal.Existence.Rothe.eulerBPairingIntegrand d epsilon v w t x
          ∂PParabolic.FunctionSpaces.spatialMeasure d.D := by
  have hflux := PParabolic.Existence.Internal.Existence.Rothe.eulerFluxTimeDual_aePairing_all d v
  have hpen := PParabolic.Existence.Internal.Existence.Rothe.eulerPenaltyTimeDual_aePairing_all d epsilon he v
  have hsum : (PParabolic.Existence.Internal.Existence.Rothe.eulerBClass d epsilon he v :
      ℝ → StrongDual ℝ d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T] fun t =>
        (PParabolic.Existence.Internal.Existence.Rothe.eulerPenaltyTimeDual d epsilon he v : ℝ → StrongDual ℝ d.V) t +
          (PParabolic.Existence.Internal.Existence.Rothe.eulerFluxTimeDual d v : ℝ → StrongDual ℝ d.V) t := by
    change ((PParabolic.Existence.Internal.Existence.Rothe.eulerPenaltyTimeDual d epsilon he v +
        PParabolic.Existence.Internal.Existence.Rothe.eulerFluxTimeDual d v : d.XStar) : ℝ → StrongDual ℝ d.V) =ᵐ[
          PParabolic.FunctionSpaces.timeMeasure d.T] _
    exact Lp.coeFn_add (PParabolic.Existence.Internal.Existence.Rothe.eulerPenaltyTimeDual d epsilon he v)
      (PParabolic.Existence.Internal.Existence.Rothe.eulerFluxTimeDual d v)
  have hsumB : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he v t =
        (PParabolic.Existence.Internal.Existence.Rothe.eulerPenaltyTimeDual d epsilon he v : ℝ → StrongDual ℝ d.V) t +
          (PParabolic.Existence.Internal.Existence.Rothe.eulerFluxTimeDual d v : ℝ → StrongDual ℝ d.V) t := by
    filter_upwards [hsum] with t ht
    simpa only [PParabolic.Existence.Internal.Existence.Rothe.eulerB.eq_def] using ht
  filter_upwards [hflux, hpen, hsumB] with t hflux_t hpen_t hB
  intro w
  rcases hflux_t w with ⟨hfluxInt, hfluxEq⟩
  rcases hpen_t w with ⟨hpenInt, hpenEq⟩
  let fluxIntegrand : PParabolic.Space n → ℝ := fun x =>
    inner ℝ (PParabolic.RotheData.fullF d (x,t) (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v x))
      (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d w x)
  let penaltyIntegrand : PParabolic.Space n → ℝ := fun x =>
    PParabolic.Existence.Internal.Existence.Rothe.eulerBeta d epsilon (x,t)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x -
        d.psiExtension (x,t)) *
      PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w x
  have hsumInt : Integrable (fun x => fluxIntegrand x + penaltyIntegrand x)
      (PParabolic.FunctionSpaces.spatialMeasure d.D) := hfluxInt.add hpenInt
  have hsumInt' : Integrable
      (PParabolic.Existence.Internal.Existence.Rothe.eulerBPairingIntegrand d epsilon v w t) (PParabolic.FunctionSpaces.spatialMeasure d.D) := by
    simpa [PParabolic.Existence.Internal.Existence.Rothe.eulerBPairingIntegrand, PParabolic.Existence.Internal.Existence.Rothe.eulerBeta, fluxIntegrand, penaltyIntegrand]
      using hsumInt
  refine ⟨hsumInt', ?_⟩
  calc
    PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he v t w =
        (PParabolic.Existence.Internal.Existence.Rothe.eulerPenaltyTimeDual d epsilon he v : ℝ → StrongDual ℝ d.V) t w +
          (PParabolic.Existence.Internal.Existence.Rothe.eulerFluxTimeDual d v : ℝ → StrongDual ℝ d.V) t w := by
      exact congrArg (fun F : StrongDual ℝ d.V => F w) hB
    _ = (∫ x, penaltyIntegrand x ∂PParabolic.FunctionSpaces.spatialMeasure d.D) +
          ∫ x, fluxIntegrand x ∂PParabolic.FunctionSpaces.spatialMeasure d.D :=
      congrArg₂ (fun a b : ℝ => a + b) hpenEq hfluxEq
    _ = (∫ x, fluxIntegrand x ∂PParabolic.FunctionSpaces.spatialMeasure d.D) +
          ∫ x, penaltyIntegrand x ∂PParabolic.FunctionSpaces.spatialMeasure d.D := add_comm _ _
    _ = ∫ x, PParabolic.Existence.Internal.Existence.Rothe.eulerBPairingIntegrand d epsilon v w t x
        ∂PParabolic.FunctionSpaces.spatialMeasure d.D := by
      rw [← integral_add hfluxInt hpenInt]
      rfl

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCommonFluxAtTime_apply {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (t : ℝ) (ht : t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime d)
    (v w : d.V) :
    PParabolic.Existence.Internal.Existence.Rothe.eulerSpatialFluxAction d (PParabolic.Existence.Internal.Existence.Rothe.eulerCommonFluxAtTime d t ht v) w =
      ∫ x, inner ℝ
        (PParabolic.RotheData.fullF d (x,t) (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v x)) (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d w x)
        ∂PParabolic.FunctionSpaces.spatialMeasure d.D := by
  rw [Wiener.Existence.Rothe.eulerSpatialFluxAction_apply]
  rw [PParabolic.Analysis.Internal.fluxLpPairing_apply]
  apply integral_congr_ae
  filter_upwards [PParabolic.Existence.Internal.Existence.Rothe.eulerCommonFluxAtTime_ae d t ht v] with x hx
  exact congrArg (fun z : PParabolic.HilbertVec n => inner ℝ z (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d w x)) hx

private theorem eulerCommonPenaltyActionAtTime_apply {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon) (t : ℝ)
    (ht : t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime d) (v w : d.V) :
    PParabolic.Existence.Internal.Existence.Rothe.eulerCommonPenaltyActionAtTime d epsilon he t ht v w =
      PParabolic.Analysis.Internal.LpDuality.integralPairing p
        (PParabolic.Existence.Internal.Existence.Rothe.eulerCommonPenaltyAtTime d epsilon he t ht v)
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) := rfl

private theorem eulerCommonBAtTime_apply_add {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon) (t : ℝ)
    (ht : t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime d) (v w : d.V) :
    PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime d epsilon he t ht v w =
      PParabolic.Existence.Internal.Existence.Rothe.eulerSpatialFluxAction d (PParabolic.Existence.Internal.Existence.Rothe.eulerCommonFluxAtTime d t ht v) w +
        PParabolic.Existence.Internal.Existence.Rothe.eulerCommonPenaltyActionAtTime d epsilon he t ht v w := rfl

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime_apply {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon) (t : ℝ)
    (ht : t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime d) (v w : d.V) :
    Integrable (PParabolic.Existence.Internal.Existence.Rothe.eulerBPairingIntegrand d epsilon v w t) (PParabolic.FunctionSpaces.spatialMeasure d.D) ∧
      PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime d epsilon he t ht v w =
        ∫ x, PParabolic.Existence.Internal.Existence.Rothe.eulerBPairingIntegrand d epsilon v w t x ∂PParabolic.FunctionSpaces.spatialMeasure d.D := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let _ : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Existence.Rothe.domain_bounded d).measure_lt_top.ne
  let flux := PParabolic.Existence.Internal.Existence.Rothe.eulerCommonFluxAtTime d t ht v
  let penalty := PParabolic.Existence.Internal.Existence.Rothe.eulerCommonPenaltyAtTime d epsilon he t ht v
  let value := PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w
  let rawPenalty := fun x : PParabolic.Space n => PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyRaw p epsilon
    (fun x => d.coefficient (x,t)) (fun x => d.psiExtension (x,t))
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) x
  have hfluxAe := PParabolic.Existence.Internal.Existence.Rothe.eulerCommonFluxAtTime_ae d t ht v
  have hfluxInt : Integrable (fun x : PParabolic.Space n =>
      inner ℝ (flux x) (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d w x)) μ :=
    PParabolic.Analysis.Internal.integrable_dual_inner p (Lp.memLp flux) (Lp.memLp (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d w))
  have hpenInt : Integrable (fun x : PParabolic.Space n => penalty x * value x) μ :=
    (Lp.memLp penalty).integrable_mul (Lp.memLp value)
  have hpenAe : (penalty : PParabolic.Space n → ℝ) =ᵐ[μ] rawPenalty :=
    PParabolic.Existence.Internal.Existence.Rothe.eulerCommonPenaltyAtTime_ae d epsilon he t ht v
  have hfluxRawInt : Integrable (fun x : PParabolic.Space n =>
      inner ℝ (PParabolic.RotheData.fullF d (x,t) (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v x))
        (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d w x)) μ := by
    apply hfluxInt.congr
    filter_upwards [hfluxAe] with x hx
    exact congrArg (fun z : PParabolic.HilbertVec n => inner ℝ z (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d w x)) hx
  have hpenRawInt : Integrable (fun x : PParabolic.Space n => rawPenalty x * value x) μ := by
    apply hpenInt.congr
    filter_upwards [hpenAe] with x hx
    rw [← hx]
  have hsumInt : Integrable (PParabolic.Existence.Internal.Existence.Rothe.eulerBPairingIntegrand d epsilon v w t) μ := by
    apply hfluxInt.add hpenRawInt |>.congr
    filter_upwards [hfluxAe] with x hx
    change inner ℝ (flux x) (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d w x) + rawPenalty x * value x = _
    rw [hx]
    simp [PParabolic.Existence.Internal.Existence.Rothe.eulerBPairingIntegrand, rawPenalty, value, PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyRaw]
    exact Or.inl rfl
  refine ⟨hsumInt, ?_⟩
  have hfluxPair : PParabolic.Existence.Internal.Existence.Rothe.eulerSpatialFluxAction d flux w =
      ∫ x, inner ℝ (PParabolic.RotheData.fullF d (x,t) (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v x))
        (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d w x) ∂μ := by
    change PParabolic.Analysis.Internal.fluxLpPairing p flux (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d w) = _
    rw [PParabolic.Analysis.Internal.fluxLpPairing_apply]
    apply integral_congr_ae
    filter_upwards [hfluxAe] with x hx
    exact congrArg (fun z : PParabolic.HilbertVec n => inner ℝ z (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d w x)) hx
  have hpenPair : PParabolic.Existence.Internal.Existence.Rothe.eulerCommonPenaltyActionAtTime d epsilon he t ht v w =
      ∫ x, rawPenalty x * value x ∂μ := by
    calc
      _ = PParabolic.Analysis.Internal.LpDuality.integralPairing p penalty value :=
        Wiener.Existence.Rothe.eulerCommonPenaltyActionAtTime_apply d epsilon he t ht v w
      _ = ∫ x, penalty x * value x ∂μ :=
        PParabolic.Analysis.Internal.LpDuality.integralPairing_apply p penalty value
      _ = ∫ x, rawPenalty x * value x ∂μ := by
        apply integral_congr_ae
        filter_upwards [hpenAe] with x hx
        rw [← hx]
  calc
    PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime d epsilon he t ht v w =
        PParabolic.Existence.Internal.Existence.Rothe.eulerSpatialFluxAction d flux w +
          PParabolic.Existence.Internal.Existence.Rothe.eulerCommonPenaltyActionAtTime d epsilon he t ht v w :=
      Wiener.Existence.Rothe.eulerCommonBAtTime_apply_add d epsilon he t ht v w
    _ = (∫ x, inner ℝ (PParabolic.RotheData.fullF d (x,t) (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v x))
          (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d w x) ∂μ) + ∫ x, rawPenalty x * value x ∂μ :=
      congrArg₂ (fun a b : ℝ => a + b) hfluxPair hpenPair
    _ = ∫ x, PParabolic.Existence.Internal.Existence.Rothe.eulerBPairingIntegrand d epsilon v w t x ∂μ := by
      rw [← integral_add hfluxRawInt hpenRawInt]
      rfl

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCommonPenaltyAtTime_continuous {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon) (t : ℝ)
    (ht : t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime d) :
    Continuous (PParabolic.Existence.Internal.Existence.Rothe.eulerCommonPenaltyAtTime d epsilon he t ht) := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Existence.Rothe.domain_bounded d).measure_lt_top.ne
  let h := fun x : PParabolic.Space n => d.coefficient (x,t)
  let psi := fun x : PParabolic.Space n => d.psiExtension (x,t)
  have hh := ht.2.1
  have hpsi := ht.2.2.1
  let P := PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyOutputDual p epsilon he h psi hh hpsi
  have hP : Continuous P := PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyOutputDual_continuous p epsilon he h psi hh hpsi
  have heq : PParabolic.Existence.Internal.Existence.Rothe.eulerCommonPenaltyAtTime d epsilon he t ht =
      P ∘ PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) := by
    funext v
    apply Lp.ext
    filter_upwards [PParabolic.Existence.Internal.Existence.Rothe.eulerCommonPenaltyAtTime_ae d epsilon he t ht v,
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyOutputDual_ae p epsilon he h psi hh hpsi
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v)] with x h1 h2
    exact h1.trans h2.symm
  rw [heq]
  exact hP.comp (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)).continuous

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCommonFluxAtTime_continuous {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (t : ℝ) (ht : t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime d) :
    Continuous (PParabolic.Existence.Internal.Existence.Rothe.eulerCommonFluxAtTime d t ht) := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let _ : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Existence.Rothe.domain_bounded d).measure_lt_top.ne
  let G : PParabolic.Space n → PParabolic.HilbertVec n → PParabolic.HilbertVec n :=
    fun x z => PParabolic.RotheData.fullF d (x,t) z
  have hm : ∀ z, AEStronglyMeasurable (fun x => G x z) μ :=
    fun z => PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime_field_section_measurable d t ht z
  have hc := ht.2.2.2.2.1
  let r : ℝ := p.val - 1
  let g : PParabolic.Space n → ℝ := fun _ => d.G ^ r
  let C' : ℝ := d.C * (2 : ℝ) ^ r
  have hg : MemLp g p.dual.q μ := memLp_const _
  have hbound : ∀ᵐ x ∂μ, ∀ z, ‖G x z‖ ≤ C' * (g x + ‖z‖ ^ r) := by
    filter_upwards [PParabolic.Existence.Internal.Existence.Rothe.eulerCommonFlux_growth_bound d t ht] with x hx
    intro z
    simpa [G, C', g, r] using hx z
  let N := PParabolic.Analysis.Internal.vectorNemytskii p G hm hc g hg C' hbound
  have hN : Continuous N := PParabolic.Equation.Internal.vectorNemytskii_continuous p G hm hc g hg C' hbound
  have heq : PParabolic.Existence.Internal.Existence.Rothe.eulerCommonFluxAtTime d t ht = N ∘ PParabolic.Existence.Internal.Existence.Rothe.gradientMap d := by
    funext v
    apply Lp.ext
    filter_upwards [PParabolic.Existence.Internal.Existence.Rothe.eulerCommonFluxAtTime_ae d t ht v,
      PParabolic.Analysis.Internal.coeFn_vectorNemytskii p G hm hc g hg C' hbound (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v)] with x h1 h2
    exact h1.trans h2.symm
  rw [heq]
  exact hN.comp (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d).continuous

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCLMNormedSpace (E F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedSpace ℝ (E →L[ℝ] F) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ)
    (E := E) (F := F) (𝕜' := ℝ)

noncomputable def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerDualPrecomposition
    {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (T : U →L[ℝ] V) :
    StrongDual ℝ V →L[ℝ] StrongDual ℝ U :=
  (ContinuousLinearMap.compL ℝ U V ℝ).flip T

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime_continuous {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon) (t : ℝ)
    (ht : t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime d) :
    Continuous (PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime d epsilon he t ht) := by
  let hD := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  letI : NormedAddCommGroup d.V := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
  letI : NormedSpace ℝ d.V := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
  letI : NormedAddCommGroup (StrongDual ℝ d.V) :=
    PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d
  letI : NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d
  let PValue := PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  let P : Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D) →L[ℝ] StrongDual ℝ d.V :=
    (PParabolic.Existence.Internal.Existence.Rothe.eulerDualPrecomposition PValue).comp
      ((ContinuousLinearMap.mul ℝ ℝ).lpPairing
        (PParabolic.FunctionSpaces.spatialMeasure d.D) p.dual.q p.q)
  have hpen : Continuous (fun v => PParabolic.Existence.Internal.Existence.Rothe.eulerCommonPenaltyActionAtTime d epsilon he t ht v) := by
    have h := P.continuous.comp (PParabolic.Existence.Internal.Existence.Rothe.eulerCommonPenaltyAtTime_continuous d epsilon he t ht)
    convert h using 1
    rfl
  have hflux : Continuous (fun v => PParabolic.Existence.Internal.Existence.Rothe.eulerSpatialFluxAction d
      (PParabolic.Existence.Internal.Existence.Rothe.eulerCommonFluxAtTime d t ht v)) := by
    have h := (PParabolic.Existence.Internal.Existence.Rothe.spatialFluxMap d).continuous.comp
      (PParabolic.Existence.Internal.Existence.Rothe.eulerCommonFluxAtTime_continuous d t ht)
    exact h
  exact hflux.add hpen

/-- The common good-time set gives the spatial source formula simultaneously
for every pair of graph inputs. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCommonPairing_ae {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      ∃ ht : t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime d,
        ∀ v w : d.V,
          Integrable (PParabolic.Existence.Internal.Existence.Rothe.eulerBPairingIntegrand d epsilon v w t)
            (PParabolic.FunctionSpaces.spatialMeasure d.D) ∧
          PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime d epsilon he t ht v w =
            ∫ x, PParabolic.Existence.Internal.Existence.Rothe.eulerBPairingIntegrand d epsilon v w t x
              ∂PParabolic.FunctionSpaces.spatialMeasure d.D := by
  filter_upwards [PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime_ae d] with t ht
  refine ⟨ht, ?_⟩
  intro v w
  exact PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime_apply d epsilon he t ht v w


/-- The pointwise source operator is represented by the common-time operator
for almost every time, for each input; the common source formula itself is
valid for all inputs on the one previously fixed good-time set. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime_eq_operator_ae {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon) (v : d.V) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      ∀ ht : t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime d,
        PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime d epsilon he t ht v =
          PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he v t := by
  filter_upwards [PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime_ae d, PParabolic.Existence.Internal.Existence.Rothe.eulerB_aePairing d epsilon he v]
    with t ht hp
  intro htime
  apply ContinuousLinearMap.ext
  intro w
  calc
    PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime d epsilon he t htime v w =
        ∫ x, PParabolic.Existence.Internal.Existence.Rothe.eulerBPairingIntegrand d epsilon v w t x
          ∂PParabolic.FunctionSpaces.spatialMeasure d.D :=
      (PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime_apply d epsilon he t htime v w).2
    _ = PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he v t w := (hp w).2.symm

/-- The literal source Euler scheme relation: `u₀=0` and the displayed
V-dual equation on every source time cell. -/
def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerSchemeRelation {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) : Prop :=
  u 0 = PParabolic.Existence.Internal.Existence.Rothe.eulerU0 d ∧ ∀ k : Fin N,
    PParabolic.Existence.Internal.Existence.Rothe.eulerDCell d N hN u k +
      PParabolic.Existence.Internal.Existence.Rothe.eulerBCellAverage d epsilon he N hN u k =
        PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
            (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d)) k

/-- All source identities and the exact scheme relation for the Euler data. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerSchemeData_core_spec {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) :
    ((∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      ∃ ht : t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime d,
        ∀ v w : d.V,
          Integrable (PParabolic.Existence.Internal.Existence.Rothe.eulerBPairingIntegrand d epsilon v w t)
            (PParabolic.FunctionSpaces.spatialMeasure d.D) ∧
          PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime d epsilon he t ht v w =
            ∫ x, PParabolic.Existence.Internal.Existence.Rothe.eulerBPairingIntegrand d epsilon v w t x
              ∂PParabolic.FunctionSpaces.spatialMeasure d.D) ∧
    (∀ v : d.V, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      ∀ ht : t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime d,
        PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime d epsilon he t ht v =
          PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he v t)) ∧
    (∀ y : PParabolic.Space n × ℝ, ∀ s : ℝ,
      PParabolic.Existence.Internal.Existence.Rothe.eulerBeta d epsilon y s = PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon d.coefficient y s) ∧
    PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN = d.T / (N : ℝ) ∧
    (∀ k : Fin N, PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k =
      Set.Ioc ((k.val : ℝ) * (d.T / (N : ℝ)))
        (((k.val + 1 : ℕ) : ℝ) * (d.T / (N : ℝ)))) ∧
    (PParabolic.Existence.Internal.Existence.Rothe.eulerQProduct d : PParabolic.Space n × ℝ → ℝ) =ᵐ[volume.restrict d.Q]
      (d.q : PParabolic.Space n × ℝ → ℝ) ∧
    PParabolic.Existence.Internal.sourceA6ResidualPairing p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
      (PParabolic.Existence.Internal.Existence.Rothe.eulerQProduct d)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
        (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d)) ∧
    PParabolic.Existence.Internal.Existence.Rothe.eulerU0 d = (0 : d.V) ∧
    (∀ f : ℝ → StrongDual ℝ d.V, ∀ k : Fin N,
      letI : NormedAddCommGroup (StrongDual ℝ d.V) :=
        PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d
      letI : NormedSpace ℝ (StrongDual ℝ d.V) :=
        PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d
      PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN f k =
        (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)⁻¹ •
          @MeasureTheory.integral ℝ (StrongDual ℝ d.V)
            (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d)
            (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d)
            (inferInstance : MeasurableSpace ℝ)
            ((PParabolic.FunctionSpaces.timeMeasure d.T).restrict (PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k)) f) ∧
    (∀ k : Fin N, ∀ t : PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k,
      PParabolic.Existence.Internal.Existence.Rothe.eulerBar d N hN u k t = u k.succ) ∧
    (∀ k : Fin N, ∀ t : ℝ,
      PParabolic.Existence.Internal.Existence.Rothe.eulerHatSegment d N hN u k t =
        PParabolic.Existence.Internal.Existence.Rothe.eulerHatUnitSegment d N u k
          ((t - (k.val : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN) / PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)) ∧
    (∀ k : Fin N, ∀ t : Set.Icc ((k.val : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)
        (((k.val + 1 : ℕ) : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN),
      PParabolic.Existence.Internal.Existence.Rothe.eulerHat d N hN u k t = PParabolic.Existence.Internal.Existence.Rothe.eulerHatSegment d N hN u k t.val) ∧
    (∀ k : Fin N,
      PParabolic.Existence.Internal.Existence.Rothe.eulerHatUnitSegment d N u k 0 =
        PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k.castSucc) ∧
      PParabolic.Existence.Internal.Existence.Rothe.eulerHatUnitSegment d N u k 1 =
        PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k.succ)) ∧
    (∀ k : Fin N, ∀ t : ℝ,
      HasDerivAt (PParabolic.Existence.Internal.Existence.Rothe.eulerHatSegment d N hN u k)
        (PParabolic.Existence.Internal.Existence.Rothe.eulerHatSlope d N hN u k) t) ∧
    (∀ k : Fin N, ∀ t : ℝ,
      PParabolic.Existence.Internal.Existence.Rothe.eulerDCell d N hN u k =
        PParabolic.Existence.Internal.Existence.Rothe.eulerPivot d (deriv (PParabolic.Existence.Internal.Existence.Rothe.eulerHatSegment d N hN u k) t)) ∧
    (∀ k : Fin N,
      PParabolic.Existence.Internal.Existence.Rothe.eulerDCell d N hN u k =
        (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)⁻¹ • PParabolic.Existence.Internal.Existence.Rothe.eulerPivot d
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
            (u k.succ - u k.castSucc))) ∧
    (∀ k : Fin N, ∀ t : PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k,
      PParabolic.Existence.Internal.Existence.Rothe.eulerBN d epsilon he N hN u k t =
        PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN
          (PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he (PParabolic.Existence.Internal.Existence.Rothe.eulerBar d N hN u k t)) k) ∧
    (PParabolic.Existence.Internal.Existence.Rothe.eulerSchemeRelation d epsilon he N hN u ↔
      (u 0 = (0 : d.V) ∧ ∀ k : Fin N,
        PParabolic.Existence.Internal.Existence.Rothe.eulerDCell d N hN u k +
          PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he (u k.succ)) k =
            PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN
              (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p
                (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d)) k)) := by
  refine ⟨?_, ?_, rfl, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · exact PParabolic.Existence.Internal.Existence.Rothe.eulerCommonPairing_ae d epsilon he
    · intro v
      exact PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime_eq_operator_ae d epsilon he v
  · intro y s
    rfl
  · intro k
    rfl
  · rw [PParabolic.Existence.Rothe.cylinder_measure_eq d]
    exact PParabolic.Existence.Internal.Existence.Rothe.eulerQProduct_ae d
  · exact PParabolic.Existence.Internal.Existence.Rothe.eulerQSection_source d
  · intro f k
    rfl
  · intro k t
    rfl
  · intro k t
    rfl
  · intro k t
    rfl
  · intro k
    exact ⟨PParabolic.Existence.Internal.Existence.Rothe.eulerHatUnitSegment_left d N u k,
      PParabolic.Existence.Internal.Existence.Rothe.eulerHatUnitSegment_right d N u k⟩
  · exact PParabolic.Existence.Internal.Existence.Rothe.eulerHatSegment_hasDerivAt d N hN u
  · intro k t
    rw [PParabolic.Existence.Internal.Existence.Rothe.eulerHatSegment_deriv]
    exact PParabolic.Existence.Internal.Existence.Rothe.eulerDCell_eq_pivotHatSlope d N hN u k
  · intro k
    rfl
  · exact PParabolic.Existence.Internal.Existence.Rothe.eulerBN_cell d epsilon he N hN u
  · rfl


/-- The complete source Euler data, with all time functions living on the
source interval carriers and the affine path glued through its knots. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerSchemeData_spec {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) :
(    ((∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      ∃ ht : t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime d,
        ∀ v w : d.V,
          Integrable (PParabolic.Existence.Internal.Existence.Rothe.eulerBPairingIntegrand d epsilon v w t)
            (PParabolic.FunctionSpaces.spatialMeasure d.D) ∧
          PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime d epsilon he t ht v w =
            ∫ x, PParabolic.Existence.Internal.Existence.Rothe.eulerBPairingIntegrand d epsilon v w t x
              ∂PParabolic.FunctionSpaces.spatialMeasure d.D) ∧
    (∀ v : d.V, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      ∀ ht : t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime d,
        PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime d epsilon he t ht v =
          PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he v t)) ∧
    (∀ y : PParabolic.Space n × ℝ, ∀ s : ℝ,
      PParabolic.Existence.Internal.Existence.Rothe.eulerBeta d epsilon y s = PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon d.coefficient y s) ∧
    PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN = d.T / (N : ℝ) ∧
    (∀ k : Fin N, PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k =
      Set.Ioc ((k.val : ℝ) * (d.T / (N : ℝ)))
        (((k.val + 1 : ℕ) : ℝ) * (d.T / (N : ℝ)))) ∧
    (PParabolic.Existence.Internal.Existence.Rothe.eulerQProduct d : PParabolic.Space n × ℝ → ℝ) =ᵐ[volume.restrict d.Q]
      (d.q : PParabolic.Space n × ℝ → ℝ) ∧
    PParabolic.Existence.Internal.sourceA6ResidualPairing p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
      (PParabolic.Existence.Internal.Existence.Rothe.eulerQProduct d)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
        (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d)) ∧
    PParabolic.Existence.Internal.Existence.Rothe.eulerU0 d = (0 : d.V) ∧
    (∀ f : ℝ → StrongDual ℝ d.V, ∀ k : Fin N,
      letI : NormedAddCommGroup (StrongDual ℝ d.V) :=
        PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d
      letI : NormedSpace ℝ (StrongDual ℝ d.V) :=
        PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d
      PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN f k =
        (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)⁻¹ •
          @MeasureTheory.integral ℝ (StrongDual ℝ d.V)
            (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d)
            (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d)
            (inferInstance : MeasurableSpace ℝ)
            ((PParabolic.FunctionSpaces.timeMeasure d.T).restrict (PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k)) f) ∧
    (∀ k : Fin N, ∀ t : PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k,
      PParabolic.Existence.Internal.Existence.Rothe.eulerBar d N hN u k t = u k.succ) ∧
    (∀ k : Fin N, ∀ t : ℝ,
      PParabolic.Existence.Internal.Existence.Rothe.eulerHatSegment d N hN u k t =
        PParabolic.Existence.Internal.Existence.Rothe.eulerHatUnitSegment d N u k
          ((t - (k.val : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN) / PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)) ∧
    (∀ k : Fin N, ∀ t : Set.Icc ((k.val : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)
        (((k.val + 1 : ℕ) : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN),
      PParabolic.Existence.Internal.Existence.Rothe.eulerHat d N hN u k t = PParabolic.Existence.Internal.Existence.Rothe.eulerHatSegment d N hN u k t.val) ∧
    (∀ k : Fin N,
      PParabolic.Existence.Internal.Existence.Rothe.eulerHatUnitSegment d N u k 0 =
        PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k.castSucc) ∧
      PParabolic.Existence.Internal.Existence.Rothe.eulerHatUnitSegment d N u k 1 =
        PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k.succ)) ∧
    (∀ k : Fin N, ∀ t : ℝ,
      HasDerivAt (PParabolic.Existence.Internal.Existence.Rothe.eulerHatSegment d N hN u k)
        (PParabolic.Existence.Internal.Existence.Rothe.eulerHatSlope d N hN u k) t) ∧
    (∀ k : Fin N, ∀ t : ℝ,
      PParabolic.Existence.Internal.Existence.Rothe.eulerDCell d N hN u k =
        PParabolic.Existence.Internal.Existence.Rothe.eulerPivot d (deriv (PParabolic.Existence.Internal.Existence.Rothe.eulerHatSegment d N hN u k) t)) ∧
    (∀ k : Fin N,
      PParabolic.Existence.Internal.Existence.Rothe.eulerDCell d N hN u k =
        (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)⁻¹ • PParabolic.Existence.Internal.Existence.Rothe.eulerPivot d
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
            (u k.succ - u k.castSucc))) ∧
    (∀ k : Fin N, ∀ t : PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k,
      PParabolic.Existence.Internal.Existence.Rothe.eulerBN d epsilon he N hN u k t =
        PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN
          (PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he (PParabolic.Existence.Internal.Existence.Rothe.eulerBar d N hN u k t)) k) ∧
    ((u 0 = PParabolic.Existence.Internal.Existence.Rothe.eulerU0 d ∧ ∀ k : Fin N,
      PParabolic.Existence.Internal.Existence.Rothe.eulerDCell d N hN u k +
        PParabolic.Existence.Internal.Existence.Rothe.eulerBCellAverage d epsilon he N hN u k =
          PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p
              (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d)) k) ↔
      (u 0 = (0 : d.V) ∧ ∀ k : Fin N,
        PParabolic.Existence.Internal.Existence.Rothe.eulerDCell d N hN u k +
          PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he (u k.succ)) k =
            PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN
              (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p
                (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d)) k))) ∧
    (∀ t : Set.Ioc (0 : ℝ) d.T,
      ∃ k : Fin N, t.1 ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k) ∧
    (∀ f : ℝ → StrongDual ℝ d.V, ∀ k : Fin N,
      ∀ t : Set.Ioc (0 : ℝ) d.T, t.1 ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k →
        PParabolic.Existence.Internal.Existence.Rothe.eulerPSource d N hN f t = PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN f k) ∧
    (∀ k : Fin N, ∀ t : Set.Ioc (0 : ℝ) d.T,
      t.1 ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k →
        PParabolic.Existence.Internal.Existence.Rothe.eulerBarSource d N hN u t = u k.succ) ∧
    StronglyMeasurable (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u) ∧
    (∀ t : Set.Icc (0 : ℝ) d.T,
      PParabolic.Existence.Internal.Existence.Rothe.eulerHatSource d N hN u t = PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u t.1) ∧
    (∀ k : Fin N, ∀ t : ℝ, t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k → t < d.T →
      PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u t = PParabolic.Existence.Internal.Existence.Rothe.eulerHatSegment d N hN u k t) ∧
    (∀ j : Fin (N + 1),
      PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u ((j.val : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN) =
        PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u j)) ∧
    (∀ k : Fin N, ∀ hk : k.val + 1 < N,
      PParabolic.Existence.Internal.Existence.Rothe.eulerHatUnitSegment d N u k 1 =
        PParabolic.Existence.Internal.Existence.Rothe.eulerHatUnitSegment d N u (⟨k.val + 1, hk⟩ : Fin N) 0) ∧
    (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      ∃ k : Fin N,
        t ∈ Set.Ioo ((k.val : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)
          (((k.val + 1 : ℕ) : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN) ∧
        HasDerivAt (PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u)
          (PParabolic.Existence.Internal.Existence.Rothe.eulerHatSlope d N hN u k) t) ∧
    (∀ t : Set.Ioo (0 : ℝ) d.T,
      PParabolic.Existence.Internal.Existence.Rothe.eulerDerivativeSource d N hN u t =
        PParabolic.Existence.Internal.Existence.Rothe.eulerPivot d (deriv (PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u) t.1)) ∧
    (∀ k : Fin N, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k →
        PParabolic.Existence.Internal.Existence.Rothe.eulerDPath d N hN u t =
          (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)⁻¹ • PParabolic.Existence.Internal.Existence.Rothe.eulerPivot d
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
              (u k.succ - u k.castSucc))) ∧
    (∀ v : d.V, Integrable (PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he v)
      (PParabolic.FunctionSpaces.timeMeasure d.T)) ∧
    Integrable (PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarPath d epsilon he N hN u)
      (PParabolic.FunctionSpaces.timeMeasure d.T) ∧
    (∀ t : Set.Ioc (0 : ℝ) d.T,
      PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarSource d epsilon he N hN u t =
        PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarPath d epsilon he N hN u t.1) ∧
    (∀ t : Set.Ioc (0 : ℝ) d.T,
      PParabolic.Existence.Internal.Existence.Rothe.eulerBSource d epsilon he N hN u t =
        PParabolic.Existence.Internal.Existence.Rothe.eulerPSource d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarPath d epsilon he N hN u) t) ∧
    Integrable (PParabolic.Existence.Internal.Existence.Rothe.eulerPPath d N hN
      (PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarPath d epsilon he N hN u)) (PParabolic.FunctionSpaces.timeMeasure d.T) ∧
    (∀ k : Fin N, ∀ t : Set.Ioc (0 : ℝ) d.T,
      t.1 ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k →
        PParabolic.Existence.Internal.Existence.Rothe.eulerBSource d epsilon he N hN u t =
          PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN
            (PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarPath d epsilon he N hN u) k) ∧
    (∀ k : Fin N, ∀ t : Set.Ioc (0 : ℝ) d.T,
      t.1 ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k →
        PParabolic.Existence.Internal.Existence.Rothe.eulerDSource d N hN u t =
          (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)⁻¹ • PParabolic.Existence.Internal.Existence.Rothe.eulerPivot d
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
              (u k.succ - u k.castSucc))) ∧
    (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath d N hN u t =
        PParabolic.Existence.Internal.Existence.Rothe.eulerPivot d (deriv (PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u) t)) ∧
    (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      ∀ ht : t ∈ Set.Ioc (0 : ℝ) d.T,
        PParabolic.Existence.Internal.Existence.Rothe.eulerDSource d N hN u ⟨t, ht⟩ =
          PParabolic.Existence.Internal.Existence.Rothe.eulerPivot d (deriv (PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u) t)) := by
  refine ⟨PParabolic.Existence.Internal.Existence.Rothe.eulerSchemeData_core_spec d epsilon he N hN u, ?_⟩
  refine ⟨PParabolic.Existence.Internal.Existence.Rothe.eulerCell_cover_Ioc d N hN, ?_⟩
  refine ⟨?_, ?_⟩
  · intro f k t ht
    exact PParabolic.Existence.Internal.Existence.Rothe.eulerPSource_cell d N hN f k t ht
  · refine ⟨PParabolic.Existence.Internal.Existence.Rothe.eulerBarSource_cell d N hN u, ?_⟩
    refine ⟨PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt_stronglyMeasurable d N hN u, ?_⟩
    refine ⟨PParabolic.Existence.Internal.Existence.Rothe.eulerHatSource_restrict d N hN u, ?_⟩
    refine ⟨?_, ?_⟩
    · intro k t ht htT
      exact PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt_cell d N hN u k t ht htT
    · refine ⟨PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt_atKnot d N hN u, ?_⟩
      refine ⟨?_, ?_⟩
      · intro k hk
        exact PParabolic.Existence.Internal.Existence.Rothe.eulerHatUnitSegment_glue d N u k hk
      · refine ⟨PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt_differentiable_ae d N hN u, ?_⟩
        refine ⟨?_, ?_⟩
        · intro t
          rfl
        · refine ⟨?_, ?_⟩
          · intro k
            filter_upwards [PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt_deriv_ae_cell d N hN u k]
              with t hder
            intro ht
            calc
              PParabolic.Existence.Internal.Existence.Rothe.eulerDPath d N hN u t = PParabolic.Existence.Internal.Existence.Rothe.eulerDCell d N hN u k := hder ht
              _ = (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)⁻¹ • PParabolic.Existence.Internal.Existence.Rothe.eulerPivot d
                  (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
                    (u k.succ - u k.castSucc)) := rfl
          · refine ⟨?_, ?_⟩
            · intro v
              exact PParabolic.Existence.Internal.Existence.Rothe.eulerB_integrable d epsilon he v
            · refine ⟨PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarPath_integrable d epsilon he N hN u, ?_⟩
              refine ⟨PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarSource_eq_path d epsilon he N hN u, ?_⟩
              refine ⟨?_, ?_⟩
              · intro t
                rfl
              · refine ⟨PParabolic.Existence.Internal.Existence.Rothe.eulerPPath_integrable d N hN
                  (PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarPath d epsilon he N hN u), ?_⟩
                exact ⟨PParabolic.Existence.Internal.Existence.Rothe.eulerBSource_cell d epsilon he N hN u,
                  PParabolic.Existence.Internal.Existence.Rothe.eulerDSource_cell d N hN u,
                  PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath_eq_deriv_ae d N hN u,
                  PParabolic.Existence.Internal.Existence.Rothe.eulerDSource_eq_deriv_ae d N hN u⟩

end Wiener.Existence.Rothe
end
