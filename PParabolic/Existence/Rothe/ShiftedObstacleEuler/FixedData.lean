/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.ShiftedObstacleEuler.Types
public import PParabolic.Existence.Rothe.EulerEnergy
public import PParabolic.Existence.Rothe.EulerUniformControls
import PParabolic.Existence.Rothe.EulerInterpolants
import PParabolic.Existence.Rothe.EulerErrorLp
import PParabolic.Existence.Rothe.EulerQIntegral
import PParabolic.Existence.Rothe.EulerQSourceBound
import PParabolic.Existence.Rothe.EulerFieldRepresentatives
import PParabolic.Existence.Rothe.EulerUniqueSteps
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Energy and source bounds for abstract Euler evolution with fixed data. -/

@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section

namespace Wiener.Existence.Rothe

open Wiener.Resolutivity.Obstacle

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.c6FixedDataRealLE : LE ℝ := Real.partialOrder.toLE

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.c6FixedDataGraphAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.V :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.c6FixedDataGraphSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.V :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.c6FixedDataDualAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup (StrongDual ℝ d.V) :=
  ContinuousLinearMap.toNormedAddCommGroup

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.c6FixedDataDualSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ (StrongDual ℝ d.V) :=
  PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d

/-- A positive coercivity constant and a nonnegative defect constant for the energy estimate. -/
structure _root_.PParabolic.Existence.Internal.Existence.Rothe.C6FluxWitness (p : PParabolic.Exponent) where
  cp : ℝ
  Cp : ℝ
  cp_pos : 0 < cp
  Cp_nonneg : 0 ≤ Cp

/-- Decreasing the coercivity constant and increasing the defect preserves the pair. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.c6FluxWitness_weaken (p : PParabolic.Exponent) (cpE CpE : ℝ)
    (hcpE : 0 < cpE) (hCpE : 0 ≤ CpE) :
    ∃ w : PParabolic.Existence.Internal.Existence.Rothe.C6FluxWitness p, w.cp ≤ cpE ∧ CpE ≤ w.Cp := by
  refine ⟨⟨cpE / 2, CpE, by linarith, hCpE⟩, by linarith, le_rfl⟩

/-- The graph norm estimate obtained from a nonnegative energy budget. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.c6_rpow_of_root_bound (p W x : ℝ) (hp : 0 < p) (hW : 0 ≤ W)
    (hx : 0 ≤ x) (h : x ≤ W ^ (1 / p)) : x ^ p ≤ W := by
  calc
    x ^ p ≤ (W ^ (1 / p)) ^ p := Real.rpow_le_rpow hx h hp.le
    _ = W := by rw [one_div, Real.rpow_inv_rpow hW hp.ne']

/-- The actual Euler sequence together with its two energy budgets. -/
structure _root_.PParabolic.Existence.Internal.Existence.Rothe.C6EnergySelection {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
    (w : PParabolic.Existence.Internal.Existence.Rothe.C6FluxWitness p) (CE : ℝ) where
  u : Fin (N + 1) → d.V
  relation : PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerC6EulerRelation d epsilon he N hN u
  cell_energy : ∀ k : Fin N,
    PParabolic.Existence.Internal.Existence.Rothe.eulerCellKnotEnergy d N u k +
      PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * (w.cp * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d (u k.succ)‖ ^ p.val) ≤
    PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * ((PParabolic.FunctionSpaces.spatialMeasure d.D).real Set.univ * w.Cp) +
      PParabolic.Existence.Internal.Existence.Rothe.eulerCellPhysicalLoad d (u k.succ) N hN k
  bounds : PParabolic.Existence.Internal.Existence.Rothe.eulerC6KnotMaximum d N hN u + PParabolic.Existence.Internal.Existence.Rothe.eulerC6KnotIncrements d N u ≤ CE ∧
    PParabolic.Existence.Internal.Existence.Rothe.eulerC6KnotIncrements d N u ≤ CE

/-- Halving the knot and jump energies gives bounds for the squared inclusion values. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.c6EnergyHalves {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) (W : ℝ)
    (hk : ∀ j, PParabolic.Existence.Internal.Existence.Rothe.eulerKnotHalf d N u j ≤ W)
    (hj : (∑ k : Fin N, PParabolic.Existence.Internal.Existence.Rothe.eulerJumpHalf d N u k) ≤ W) :
    (Finset.univ.sup' ⟨⟨0, lt_of_lt_of_le Nat.zero_lt_one hN⟩,
        Finset.mem_univ _⟩
        (fun k : Fin N =>
          ‖PParabolic.Existence.Internal.Existence.Rothe.eulerC6HInclusion d (u k.succ)‖ ^ 2) +
      ∑ k : Fin N,
        ‖PParabolic.Existence.Internal.Existence.Rothe.eulerC6HInclusion d (u k.succ - u k.castSucc)‖ ^ 2 ≤ 4 * W) ∧
    (∑ k : Fin N,
      ‖PParabolic.Existence.Internal.Existence.Rothe.eulerC6HInclusion d (u k.succ - u k.castSucc)‖ ^ 2 ≤ 2 * W) := by
  have hmax :
      Finset.univ.sup' ⟨⟨0, lt_of_lt_of_le Nat.zero_lt_one hN⟩,
        Finset.mem_univ _⟩
        (fun k : Fin N => ‖PParabolic.Existence.Internal.Existence.Rothe.eulerC6HInclusion d (u k.succ)‖ ^ 2) ≤ 2 * W := by
    apply Finset.sup'_le
    intro k _
    change ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k.succ)‖ ^ 2 ≤ 2 * W
    have h := hk k.succ
    dsimp only [PParabolic.Existence.Internal.Existence.Rothe.eulerKnotHalf] at h
    have hh := (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mp h
    change @LE.le ℝ PParabolic.Existence.Internal.Existence.Rothe.c6FixedDataRealLE _ _ at hh
    calc
      _ ≤ W * 2 := hh
      _ = 2 * W := by ring
  have hsum :
      (∑ k : Fin N,
        ‖PParabolic.Existence.Internal.Existence.Rothe.eulerC6HInclusion d (u k.succ - u k.castSucc)‖ ^ 2) =
      2 * ∑ k : Fin N, PParabolic.Existence.Internal.Existence.Rothe.eulerJumpHalf d N u k := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp only [PParabolic.Existence.Internal.Existence.Rothe.eulerJumpHalf, PParabolic.Existence.Internal.Existence.Rothe.eulerC6HInclusion_apply]
    have hmap := (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)).map_sub (u k.succ) (u k.castSucc)
    rw [hmap]
    ring_nf
    rfl
  have hsumle :
      (∑ k : Fin N,
        ‖PParabolic.Existence.Internal.Existence.Rothe.eulerC6HInclusion d (u k.succ - u k.castSucc)‖ ^ 2) ≤ 2 * W := by
    rw [hsum]
    exact mul_le_mul_of_nonneg_left hj (by norm_num)
  constructor
  · linarith only [hmax, hsumle]
  · exact hsumle

/-- A weaker coercivity coefficient and a larger integrated defect preserve a cell estimate. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.c6CellEnergy_weaken {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) (k : Fin N)
    (cpE CpE : ℝ) (w : PParabolic.Existence.Internal.Existence.Rothe.C6FluxWitness p)
    (hcp : w.cp ≤ cpE) (hCp : CpE ≤ w.Cp)
    (hcell : PParabolic.Existence.Internal.Existence.Rothe.eulerCellKnotEnergy d N u k +
        PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * (cpE * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d (u k.succ)‖ ^ p.val) ≤
      PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * ((PParabolic.FunctionSpaces.spatialMeasure d.D).real Set.univ * CpE) +
        PParabolic.Existence.Internal.Existence.Rothe.eulerCellPhysicalLoad d (u k.succ) N hN k) :
    PParabolic.Existence.Internal.Existence.Rothe.eulerCellKnotEnergy d N u k +
        PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * (w.cp * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d (u k.succ)‖ ^ p.val) ≤
      PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * ((PParabolic.FunctionSpaces.spatialMeasure d.D).real Set.univ * w.Cp) +
        PParabolic.Existence.Internal.Existence.Rothe.eulerCellPhysicalLoad d (u k.succ) N hN k := by
  have hgrad : 0 ≤ ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d (u k.succ)‖ ^ p.val :=
    Real.rpow_nonneg (norm_nonneg _) _
  have htau : 0 ≤ PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN :=
    (div_pos d.T_pos (by exact_mod_cast hN)).le
  have hleft :
      PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * (w.cp * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d (u k.succ)‖ ^ p.val) ≤
        PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * (cpE * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d (u k.succ)‖ ^ p.val) := by
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hcp hgrad) htau
  have hmeasure : 0 ≤ (PParabolic.FunctionSpaces.spatialMeasure d.D).real Set.univ := by positivity
  have hright :
      PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * ((PParabolic.FunctionSpaces.spatialMeasure d.D).real Set.univ * CpE) ≤
        PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * ((PParabolic.FunctionSpaces.spatialMeasure d.D).real Set.univ * w.Cp) := by
    have hfactor : 0 ≤ PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * (PParabolic.FunctionSpaces.spatialMeasure d.D).real Set.univ :=
      mul_nonneg htau hmeasure
    calc
      _ = (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * (PParabolic.FunctionSpaces.spatialMeasure d.D).real Set.univ) * CpE := by ring
      _ ≤ (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * (PParabolic.FunctionSpaces.spatialMeasure d.D).real Set.univ) * w.Cp :=
        mul_le_mul_of_nonneg_left hCp hfactor
      _ = _ := by ring
  linarith only [hleft, hcell, hright]

/-- Uniform bounds for the Euler energy knots and increments for one data record. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.c6EnergyBudget_from_node {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    ∃ w : PParabolic.Existence.Internal.Existence.Rothe.C6FluxWitness p, ∃ CE : ℝ, 0 ≤ CE ∧
      ∀ (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N),
        Nonempty (PParabolic.Existence.Internal.Existence.Rothe.C6EnergySelection d epsilon he N hN w CE) := by
  obtain ⟨K, B, C, D, E, F, G, J, Z,
    hK, hB, hC, hD, hE, hF, hG, hJ, hZ, hfinite, hfamily⟩ := PParabolic.Existence.Internal.Existence.Rothe.eulerEnergyNode d
  obtain ⟨w, hwcp, hwCp⟩ :=
    PParabolic.Existence.Internal.Existence.Rothe.c6FluxWitness_weaken p d.c (d.C * d.B) d.c_pos
      (mul_nonneg d.C_pos.le d.B_nonneg)
  let CE : ℝ := 4 * (d.T * (B + K))
  have hW : 0 ≤ d.T * (B + K) :=
    mul_nonneg d.T_pos.le (add_nonneg hB hK)
  have hCE : 0 ≤ CE := by dsimp [CE]; positivity
  refine ⟨w, CE, hCE, ?_⟩
  intro epsilon he N hN
  obtain ⟨u, hu⟩ := hfamily epsilon he N hN
  have hg := hu.1
  have h0 := hg.1
  have hstep := hg.2.1
  have hcell := hg.2.2.1
  have hknot := hg.2.2.2.1
  have hjump := hg.2.2.2.2.1
  have hb := PParabolic.Existence.Internal.Existence.Rothe.c6EnergyHalves d N hN u (d.T * (B + K)) hknot hjump
  have hi : PParabolic.Existence.Internal.Existence.Rothe.eulerC6KnotIncrements d N u ≤ CE := by
    change (∑ k : Fin N,
      ‖PParabolic.Existence.Internal.Existence.Rothe.eulerC6HInclusion d (u k.succ - u k.castSucc)‖ ^ 2) ≤ CE
    dsimp [CE]
    exact hb.2.trans (by nlinarith only [hW])
  have hm : PParabolic.Existence.Internal.Existence.Rothe.eulerC6KnotMaximum d N hN u + PParabolic.Existence.Internal.Existence.Rothe.eulerC6KnotIncrements d N u ≤ CE := by
    simpa only [CE, PParabolic.Existence.Internal.Existence.Rothe.eulerC6KnotMaximum, PParabolic.Existence.Internal.Existence.Rothe.eulerC6KnotIncrements,
      PParabolic.Existence.Internal.Existence.Rothe.eulerC6HInclusion] using hb.1
  have hcommon : ∀ k : Fin N,
      PParabolic.Existence.Internal.Existence.Rothe.eulerCellKnotEnergy d N u k +
        PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * (w.cp * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d (u k.succ)‖ ^ p.val) ≤
      PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * ((PParabolic.FunctionSpaces.spatialMeasure d.D).real Set.univ * w.Cp) +
        PParabolic.Existence.Internal.Existence.Rothe.eulerCellPhysicalLoad d (u k.succ) N hN k := by
    intro k
    exact PParabolic.Existence.Internal.Existence.Rothe.c6CellEnergy_weaken d N hN u k d.c (d.C * d.B) w hwcp hwCp (hcell k)
  exact ⟨⟨u, ⟨h0, hstep⟩, hcommon, ⟨hm, hi⟩⟩⟩

/-- The essential bound for the independent nonnegative penalty coefficient. -/
def _root_.PParabolic.Existence.Internal.Existence.Rothe.c6SourceCoefficientBound {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : ℝ :=
  ‖d.coefficient_memLp.toLp d.coefficient‖

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.c6SourceCoefficientBound_valid {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    ∀ᵐ y ∂PParabolic.Existence.Rothe.productMeasure d, d.coefficient y ≤ PParabolic.Existence.Internal.Existence.Rothe.c6SourceCoefficientBound d := by
  have hnorm : ∀ᵐ y ∂PParabolic.Existence.Rothe.productMeasure d,
      ‖d.coefficient y‖ ≤ PParabolic.Existence.Internal.Existence.Rothe.c6SourceCoefficientBound d := by
    rw [← PParabolic.Existence.Rothe.cylinder_measure_eq d]
    filter_upwards
      [PParabolic.Existence.Internal.Existence.Rothe.cData_linf_ae_bound (d.coefficient_memLp.toLp d.coefficient),
        d.coefficient_memLp.coeFn_toLp] with y hy heq
    rw [heq] at hy
    exact hy
  filter_upwards [hnorm] with y hy
  exact (le_abs_self _).trans hy

noncomputable def _root_.PParabolic.Existence.Internal.Existence.Rothe.c6SourceFluxWitness (p : PParabolic.Exponent) {n : ℕ}
    (d : PParabolic.RotheData n p) : PParabolic.Existence.Internal.Existence.Rothe.C6FluxWitness p :=
  Classical.choose (PParabolic.Existence.Internal.Existence.Rothe.c6EnergyBudget_from_node d)

noncomputable def _root_.PParabolic.Existence.Internal.Existence.Rothe.c6SourceEnergyBound (p : PParabolic.Exponent) {n : ℕ}
    (d : PParabolic.RotheData n p) : ℝ :=
  Classical.choose (Classical.choose_spec (PParabolic.Existence.Internal.Existence.Rothe.c6EnergyBudget_from_node d))

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.c6SourceEnergyBound_nonneg (p : PParabolic.Exponent) {n : ℕ}
    (d : PParabolic.RotheData n p) : 0 ≤ PParabolic.Existence.Internal.Existence.Rothe.c6SourceEnergyBound p d :=
  (Classical.choose_spec (Classical.choose_spec (PParabolic.Existence.Internal.Existence.Rothe.c6EnergyBudget_from_node d))).1

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.c6SourceEnergySelection (p : PParabolic.Exponent) {n : ℕ}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) :
    Nonempty (PParabolic.Existence.Internal.Existence.Rothe.C6EnergySelection d epsilon he N hN
      (PParabolic.Existence.Internal.Existence.Rothe.c6SourceFluxWitness p d) (PParabolic.Existence.Internal.Existence.Rothe.c6SourceEnergyBound p d)) :=
  (Classical.choose_spec
    (Classical.choose_spec (PParabolic.Existence.Internal.Existence.Rothe.c6EnergyBudget_from_node d))).2
    epsilon he N hN

/-- The forcing integral is controlled by the source norm of one evolution record. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerQ_integral_bound {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, PParabolic.Existence.Internal.Existence.Rothe.eulerQNorm d t.val ^ p.conjugate
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
    (d.T ^ (1 / p.dual.q.toReal) *
      ((volume d.D).toReal ^ (1 / (2 : ℝ)) * ‖d.q‖)) ^ p.conjugate := by
  rw [PParabolic.Existence.Internal.Existence.Rothe.eulerQ_integral_identity d]
  exact Real.rpow_le_rpow (norm_nonneg _) (PParabolic.Existence.Internal.Existence.Rothe.eulerQSource_norm_bound d)
    (by simpa only [PParabolic.Exponent.dual_val] using p.dual.pos.le)

/-- The forcing bound with its geometric parameters and source norm named explicitly. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerQ_integral_bound_of_source {n : ℕ} {p : PParabolic.Exponent}
    (center : PParabolic.Space n) (radius T Q : ℝ) (d : PParabolic.RotheData n p)
    (hc : d.center = center) (hr : d.radius = radius) (ht : d.T = T)
    (hq : ‖d.q‖ = Q) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, PParabolic.Existence.Internal.Existence.Rothe.eulerQNorm d t.val ^ p.conjugate
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
    (T ^ (1 / p.dual.q.toReal) *
      ((volume (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain center radius)).toReal ^ (1 / (2 : ℝ)) * Q)) ^ p.conjugate := by
  have h := PParabolic.Existence.Internal.Existence.Rothe.eulerQ_integral_bound d
  simpa only [PParabolic.RotheData.D, hc, hr, ht, hq] using h

/-- The affine interpolation, represented in `d.X`, has the expected inclusion path. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.hatPathId {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V)
    (f : ℝ → d.V) (hf : MemLp f p.q (PParabolic.FunctionSpaces.timeMeasure d.T))
    (hfeq : ∀ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      f t.val = PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN u
        (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) :
    PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerC6HatPathID d N hN u (hf.toLp f) := by
  constructor
  have hm : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, t ∈ Set.Ioo (0 : ℝ) d.T :=
    self_mem_ae_restrict measurableSet_Ioo
  filter_upwards [hf.coeFn_toLp, hm] with t ht hmem
  rw [ht, hfeq ⟨t, hmem⟩]
  exact (PParabolic.Existence.Internal.Existence.Rothe.eulerHatPath_eq_graphAffine d N hN u ⟨t, hmem⟩).symm

/-- The right-continuous Euler path, represented in `d.X`. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.barPathId {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V)
    (hb : MemLp (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u) p.q (PParabolic.FunctionSpaces.timeMeasure d.T)) :
    PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerC6BarPathID d N hN u (hb.toLp _) := ⟨hb.coeFn_toLp⟩

/-- The interpolation error has its canonical source-time `L²` representative. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.errorOutput {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) :
    Nonempty (PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerErrorOutput d N hN u) := by
  let f := fun t => PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u t -
    PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
      (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u t)
  let hf := PParabolic.Existence.Internal.Existence.Rothe.eulerError_memLp d N hN u
  have hp : (hf.toLp f : ℝ → PParabolic.FunctionSpaces.ValueLp d.D) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T] f :=
    hf.coeFn_toLp
  have he : ‖hf.toLp f‖ ^ 2 = (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN / 3) *
      PParabolic.Existence.Internal.Existence.Rothe.eulerC6KnotIncrements d N u := by
    simpa only [PParabolic.Existence.Internal.Existence.Rothe.eulerC6KnotIncrements, PParabolic.Existence.Internal.Existence.Rothe.eulerC6HInclusion] using
      PParabolic.Existence.Internal.Existence.Rothe.eulerError_norm_sq d N hN u
  exact ⟨⟨hf.toLp f, hp, he⟩⟩

/-- The space-time flux representative and its norm budget form a flux output. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.fluxOutput {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) (CI : ℝ)
    (dual : PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerDualOutput d epsilon he N hN u)
    (hf : MemLp (PParabolic.Existence.Internal.Existence.Rothe.eulerBarFlux d N hN u) p.dual.q (PParabolic.Existence.Rothe.productMeasure d))
    (hbound : PParabolic.Existence.Internal.Existence.Rothe.eulerC6DualNorm d dual.b.value +
      PParabolic.Existence.Internal.Existence.Rothe.eulerC6DualNorm d dual.dOutput.value + ‖hf.toLp (PParabolic.Existence.Internal.Existence.Rothe.eulerBarFlux d N hN u)‖ ≤ CI) :
    Nonempty (PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerFluxOutput d epsilon he N hN u CI dual) :=
  ⟨⟨hf.toLp _, hf.coeFn_toLp, hbound⟩⟩

/-- The discrete derivative equals source minus averaged penalty almost everywhere. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.derivativeDecomposition {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) (hu : PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerC6EulerRelation d epsilon he N hN u) :
    PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath d N hN u =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      (fun t => PParabolic.Existence.Internal.Existence.Rothe.eulerPPath d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerC6QDualElement d) t -
        PParabolic.Existence.Internal.Existence.Rothe.eulerPPath d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarPath d epsilon he N hN u) t) := by
  have hm : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, t ∈ Set.Ioo (0 : ℝ) d.T :=
    self_mem_ae_restrict measurableSet_Ioo
  filter_upwards [hm] with t ht
  let tt : Set.Ioc (0 : ℝ) d.T := ⟨t, ht.1, ht.2.le⟩
  exact PParabolic.Existence.Internal.Existence.Rothe.eulerDerivativeIdentity d epsilon he N hN u hu.cell_eq tt

/-- The two time-dual paths and their derivative decomposition form one output. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.dualOutput {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) (hu : PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerC6EulerRelation d epsilon he N hN u)
    (hb : MemLp (PParabolic.Existence.Internal.Existence.Rothe.eulerPPath d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarPath d epsilon he N hN u))
      p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T))
    (hd : MemLp (PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath d N hN u) p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T)) :
    ∃ dual : PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerDualOutput d epsilon he N hN u,
      dual.b.value = hb.toLp _ ∧ dual.dOutput.value = hd.toLp _ := by
  let b : PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerBPathOutput d epsilon he N hN u :=
    ⟨hb.toLp _, hb.coeFn_toLp⟩
  let dd : PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerDPathOutput d epsilon he N hN u :=
    ⟨hd.toLp _, hd.coeFn_toLp⟩
  have hdecomp := PParabolic.Existence.Internal.Existence.Rothe.derivativeDecomposition d epsilon he N hN u hu
  have hp : PParabolic.Existence.Internal.Existence.Rothe.eulerC6DualToFun d dd.value =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      (fun t => PParabolic.Existence.Internal.Existence.Rothe.eulerPPath d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerC6QDualElement d) t -
        PParabolic.Existence.Internal.Existence.Rothe.eulerPPath d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarPath d epsilon he N hN u) t) :=
    dd.stepPath.trans hdecomp
  exact ⟨⟨b, dd, ⟨hp⟩⟩, rfl, rfl⟩

/-- Assemble dual, flux, and interpolation-error outputs from their integrability bounds. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.fluxStageOne {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) (hu : PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerC6EulerRelation d epsilon he N hN u)
    (CI : ℝ)
    (hb : MemLp (PParabolic.Existence.Internal.Existence.Rothe.eulerPPath d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarPath d epsilon he N hN u))
      p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T))
    (hd : MemLp (PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath d N hN u) p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T))
    (hf : MemLp (PParabolic.Existence.Internal.Existence.Rothe.eulerBarFlux d N hN u) p.dual.q (PParabolic.Existence.Rothe.productMeasure d))
    (hbound : ‖hb.toLp _‖ + ‖hd.toLp _‖ + ‖hf.toLp _‖ ≤ CI) :
    Nonempty (PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerInterpolantFluxOutput d epsilon he N hN u CI) := by
  let hex := PParabolic.Existence.Internal.Existence.Rothe.dualOutput d epsilon he N hN u hu hb hd
  let dual := Classical.choose hex
  have hdual := Classical.choose_spec hex
  have hnorm : PParabolic.Existence.Internal.Existence.Rothe.eulerC6DualNorm d dual.b.value +
      PParabolic.Existence.Internal.Existence.Rothe.eulerC6DualNorm d dual.dOutput.value + ‖hf.toLp _‖ ≤ CI := by
    rw [hdual.1, hdual.2]
    exact hbound
  let fl := Classical.choice (PParabolic.Existence.Internal.Existence.Rothe.fluxOutput d epsilon he N hN u CI dual hf hnorm)
  let err := Classical.choice (PParabolic.Existence.Internal.Existence.Rothe.errorOutput d N hN u)
  exact ⟨⟨dual, fl, err⟩⟩

def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerC6ThinBudget {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (K B C : ℝ) : ℝ :=
  C * ((d.T * (B + K)) / (d.c / 2) +
    d.T * (2 * (d.T * (B + K))) ^ (p.val / 2))

/-- An Euler path and bounds for its interpolants, flux and dual terms on one mesh. -/
def _root_.PParabolic.Existence.Internal.Existence.Rothe.ThinAt {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (W D F J : ℝ) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) : Prop :=
  ∃ u : Fin (N + 1) → d.V,
    PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerC6EulerRelation d epsilon he N hN u ∧
    (∃ hb : MemLp (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u) p.q (PParabolic.FunctionSpaces.timeMeasure d.T),
      ‖hb.toLp _‖ ≤ W ^ (1 / p.val)) ∧
    (∃ f : ℝ → d.V, ∃ hf : MemLp f p.q (PParabolic.FunctionSpaces.timeMeasure d.T),
      (∀ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
        f t.val = PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN u
          (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ∧
      ‖hf.toLp f‖ ≤ W ^ (1 / p.val)) ∧
    MemLp (PParabolic.Existence.Internal.Existence.Rothe.eulerBarFlux d N hN u) p.dual.q (PParabolic.Existence.Rothe.productMeasure d) ∧
    (∫ y, ‖PParabolic.Existence.Internal.Existence.Rothe.eulerBarFlux d N hN u y‖ ^ p.conjugate ∂PParabolic.Existence.Rothe.productMeasure d) ≤ J * (d.T + W) ∧
    (∃ hb : MemLp (PParabolic.Existence.Internal.Existence.Rothe.eulerPPath d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarPath d epsilon he N hN u))
      p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T),
      ‖hb.toLp _‖ ≤ (D * (d.T + W)) ^ (1 / p.conjugate)) ∧
    (∃ hd : MemLp (PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath d N hN u) p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T),
      ‖hd.toLp _‖ ≤ ((2 : ℝ) ^ p.conjugate *
        ((∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
          PParabolic.Existence.Internal.Existence.Rothe.eulerQNorm d t.val ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) +
          F * (d.T + W))) ^ (1 / p.conjugate))

/-- An Euler path with bounds for the knot energies, jumps, interpolants, flux and dual terms. -/
def _root_.PParabolic.Existence.Internal.Existence.Rothe.RawAt {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (K B C D F J : ℝ) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) : Prop :=
  let W := PParabolic.Existence.Internal.Existence.Rothe.eulerC6ThinBudget d K B C
  ∃ u : Fin (N + 1) → d.V,
    PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerC6EulerRelation d epsilon he N hN u ∧
    (∀ j, PParabolic.Existence.Internal.Existence.Rothe.eulerKnotHalf d N u j ≤ d.T * (B + K)) ∧
    (∑ k : Fin N, PParabolic.Existence.Internal.Existence.Rothe.eulerJumpHalf d N u k) ≤ d.T * (B + K) ∧
    (∃ hb : MemLp (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u) p.q (PParabolic.FunctionSpaces.timeMeasure d.T),
      ‖hb.toLp _‖ ≤ W ^ (1 / p.val)) ∧
    (∃ f : ℝ → d.V, ∃ hf : MemLp f p.q (PParabolic.FunctionSpaces.timeMeasure d.T),
      (∀ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
        f t.val = PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN u
          (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ∧
      ‖hf.toLp f‖ ≤ W ^ (1 / p.val)) ∧
    MemLp (PParabolic.Existence.Internal.Existence.Rothe.eulerBarFlux d N hN u) p.dual.q (PParabolic.Existence.Rothe.productMeasure d) ∧
    (∫ y, ‖PParabolic.Existence.Internal.Existence.Rothe.eulerBarFlux d N hN u y‖ ^ p.conjugate ∂PParabolic.Existence.Rothe.productMeasure d) ≤ J * (d.T + W) ∧
    (∃ hb : MemLp (PParabolic.Existence.Internal.Existence.Rothe.eulerPPath d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarPath d epsilon he N hN u))
      p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T),
      ‖hb.toLp _‖ ≤ (D * (d.T + W)) ^ (1 / p.conjugate)) ∧
    (∃ hd : MemLp (PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath d N hN u) p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T),
      ‖hd.toLp _‖ ≤ ((2 : ℝ) ^ p.conjugate *
        ((∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
          PParabolic.Existence.Internal.Existence.Rothe.eulerQNorm d t.val ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) +
          F * (d.T + W))) ^ (1 / p.conjugate))

/-- The Euler energy bounds imply the interpolant, flux and dual bounds on the same mesh. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.thinOfRaw {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (K B C D F J : ℝ) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (raw : PParabolic.Existence.Internal.Existence.Rothe.RawAt d K B C D F J epsilon he N hN) :
    PParabolic.Existence.Internal.Existence.Rothe.ThinAt d (PParabolic.Existence.Internal.Existence.Rothe.eulerC6ThinBudget d K B C) D F J epsilon he N hN := by
  obtain ⟨u, hu, _hknot, _hjump, hb, hf, hflux, hfluxBound, hdualB, hdualD⟩ := raw
  exact ⟨u, hu, hb, hf, hflux, hfluxBound, hdualB, hdualD⟩

/-- Mesh- and penalty-independent bounds for the given evolution data. -/
def _root_.PParabolic.Existence.Internal.Existence.Rothe.ThinStatement {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) : Prop :=
  ∃ K B C D F J : ℝ, 0 ≤ K ∧ 0 ≤ B ∧ 0 ≤ C ∧ 0 ≤ D ∧ 0 ≤ F ∧ 0 ≤ J ∧
    ∀ (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N),
      PParabolic.Existence.Internal.Existence.Rothe.ThinAt d (PParabolic.Existence.Internal.Existence.Rothe.eulerC6ThinBudget d K B C) D F J epsilon he N hN

/-- The Euler interpolants give the knot, jump, path, flux and dual bounds for every mesh. -/
private theorem rawAt_of_interpolantsNode {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    ∃ K B C D F J : ℝ, 0 ≤ K ∧ 0 ≤ B ∧ 0 ≤ C ∧ 0 ≤ D ∧ 0 ≤ F ∧ 0 ≤ J ∧
      ∀ (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N),
        PParabolic.Existence.Internal.Existence.Rothe.RawAt d K B C D F J epsilon he N hN := by
  obtain ⟨K, B, C, D, E, F, G, J, Z,
    hK, hB, hC, hD, hE, hF, hG, hJ, hZ, _hfinite, hfamily⟩ :=
    PParabolic.Existence.Internal.Existence.Rothe.eulerInterpolantsNode d
  refine ⟨K, B, C, D, F, J, hK, hB, hC, hD, hF, hJ, ?_⟩
  intro epsilon he N hN
  rcases hfamily epsilon he N hN with
    ⟨u, hdata, _hinterpolation, hsource, _herror, hdual⟩
  obtain ⟨hb, hbBound⟩ := hsource.2.1
  obtain ⟨f, hf, hfEq, _hfHat, hfBound⟩ := hsource.2.2.1
  have hflux : MemLp (PParabolic.Existence.Internal.Existence.Rothe.eulerBarFlux d N hN u) p.dual.q (PParabolic.Existence.Rothe.productMeasure d) := by
    change MemLp (fun y => PParabolic.RotheData.fullF d y
      (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u y.2) y.1))
      p.dual.q (PParabolic.Existence.Rothe.productMeasure d)
    exact hsource.2.2.2.1
  have hfluxBound :
      (∫ y, ‖PParabolic.Existence.Internal.Existence.Rothe.eulerBarFlux d N hN u y‖ ^ p.conjugate ∂PParabolic.Existence.Rothe.productMeasure d) ≤
        J * (d.T + PParabolic.Existence.Internal.Existence.Rothe.eulerC6ThinBudget d K B C) := by
    simpa only [PParabolic.Existence.Internal.Existence.Rothe.eulerBarFlux, PParabolic.Existence.Internal.Existence.Rothe.eulerC6ThinBudget] using hsource.2.2.2.2.1
  obtain ⟨hdualB, hdualBBound⟩ := hdual.2.2.2.2.1
  obtain ⟨hdualD, hdualDBound⟩ := hdual.2.2.2.2.2
  refine ⟨u, ⟨hdata.1, hdata.2.1⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    exact hdata.2.2.2.1 j
  · exact hdata.2.2.2.2.1
  · exact ⟨hb, hbBound⟩
  · exact ⟨f, hf, hfEq, hfBound⟩
  · exact hflux
  · exact hfluxBound
  · exact ⟨hdualB, hdualBBound⟩
  · exact ⟨hdualD, hdualDBound⟩

/-- The fixed-data path and output bounds follow from the abstract statement. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.thinStatement {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    PParabolic.Existence.Internal.Existence.Rothe.ThinStatement d := by
  obtain ⟨K, B, C, D, F, J, hK, hB, hC, hD, hF, hJ, hfamily⟩ :=
    Wiener.Existence.Rothe.rawAt_of_interpolantsNode d
  refine ⟨K, B, C, D, F, J, hK, hB, hC, hD, hF, hJ, ?_⟩
  intro epsilon he N hN
  exact PParabolic.Existence.Internal.Existence.Rothe.thinOfRaw d K B C D F J epsilon he N hN
    (hfamily epsilon he N hN)

/-- The interpolant, flux and dual bounds are uniform over meshes and positive penalty parameters. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.c6ExtractEuler {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    PParabolic.Existence.Internal.Existence.Rothe.ThinStatement d :=
  PParabolic.Existence.Internal.Existence.Rothe.thinStatement d

/-- Two vectors bounded by the same powered graph budget consume at most twice that budget. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.twoGraphNorms {E : Type*} [NormedAddCommGroup E]
    (r W : ℝ) (hr : 0 < r) (hW : 0 ≤ W) (x y : E)
    (hx : ‖x‖ ≤ W ^ (1 / r)) (hy : ‖y‖ ≤ W ^ (1 / r)) :
    ‖x‖ ^ r + ‖y‖ ^ r ≤ 2 * W := by
  have h1 := PParabolic.Existence.Internal.Existence.Rothe.c6_rpow_of_root_bound r W ‖x‖ hr hW (norm_nonneg _) hx
  have h2 := PParabolic.Existence.Internal.Existence.Rothe.c6_rpow_of_root_bound r W ‖y‖ hr hW (norm_nonneg _) hy
  rw [two_mul]
  exact add_le_add h1 h2

/-- The two interpolant graph norms are controlled by their common budget. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.graphNormBudget {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (x y : d.X) (W : ℝ) (hW : 0 ≤ W)
    (hx : ‖x‖ ≤ W ^ (1 / p.val)) (hy : ‖y‖ ≤ W ^ (1 / p.val)) :
    ‖x‖ ^ p.val + ‖y‖ ^ p.val ≤ 2 * W :=
  PParabolic.Existence.Internal.Existence.Rothe.twoGraphNorms p.val W p.pos hW x y hx hy

/-- Realize the bar and affine paths in the source graph space with the budget they inherit. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.graphPathFromSource {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) (W : ℝ) (hW : 0 ≤ W)
    (hb : MemLp (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u) p.q (PParabolic.FunctionSpaces.timeMeasure d.T))
    (hbn : ‖hb.toLp (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u)‖ ≤ W ^ (1 / p.val))
    (f : ℝ → d.V) (hf : MemLp f p.q (PParabolic.FunctionSpaces.timeMeasure d.T))
    (hfeq : ∀ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      f t.val = PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN u
        (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
    (hfn : ‖hf.toLp f‖ ≤ W ^ (1 / p.val)) :
    ∃ (barX hatX : d.X), PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerC6BarPathID d N hN u barX ∧
      PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerC6HatPathID d N hN u hatX ∧
      ‖barX‖ ^ p.val + ‖hatX‖ ^ p.val ≤ 2 * W := by
  let barX : d.X := hb.toLp _
  let hatX : d.X := hf.toLp f
  have hbar : PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerC6BarPathID d N hN u barX := PParabolic.Existence.Internal.Existence.Rothe.barPathId d N hN u hb
  have hhat : PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerC6HatPathID d N hN u hatX := PParabolic.Existence.Internal.Existence.Rothe.hatPathId d N hN u f hf hfeq
  have hnorm : ‖barX‖ ^ p.val + ‖hatX‖ ^ p.val ≤ 2 * W :=
    PParabolic.Existence.Internal.Existence.Rothe.graphNormBudget d barX hatX W hW hbn hfn
  exact ⟨barX, hatX, hbar, hhat, hnorm⟩

/-- The selected Euler family, graph paths, and interpolant output for one mesh. -/
def _root_.PParabolic.Existence.Internal.Existence.Rothe.SelectionData {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N) (CI : ℝ) : Prop :=
  ∃ u : Fin (N + 1) → d.V, PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerC6EulerRelation d epsilon he N hN u ∧
    (∃ (barX hatX : d.X), PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerC6BarPathID d N hN u barX ∧
      PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerC6HatPathID d N hN u hatX ∧
      Real.rpow ‖barX‖ p.val + Real.rpow ‖hatX‖ p.val ≤ CI) ∧
    Nonempty (PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerInterpolantFluxOutput d epsilon he N hN u CI)

/-- Transfer path and flux outputs from any selected Euler family to the fixed family. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.selectionTransfer {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N) (CI : ℝ)
    (u : Fin (N + 1) → d.V) (hu : PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerC6EulerRelation d epsilon he N hN u)
    (hs : PParabolic.Existence.Internal.Existence.Rothe.SelectionData d epsilon he N hN CI) :
    (∃ (barX hatX : d.X), PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerC6BarPathID d N hN u barX ∧
      PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerC6HatPathID d N hN u hatX ∧
      Real.rpow ‖barX‖ p.val + Real.rpow ‖hatX‖ p.val ≤ CI) ∧
    Nonempty (PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerInterpolantFluxOutput d epsilon he N hN u CI) := by
  obtain ⟨v, hv, hp, hf⟩ := hs
  have hz : u 0 = v 0 := hu.initial_eq.trans hv.initial_eq.symm
  have huv : u = v := PParabolic.Existence.Internal.Existence.Rothe.euler_family_unique d epsilon he N hN u v hz hu.cell_eq hv.cell_eq
  subst v
  exact ⟨hp, hf⟩

/-- Selections at every mesh define the two interpolant stages for one fixed datum. -/
noncomputable def _root_.PParabolic.Existence.Internal.Existence.Rothe.witnessOfSelections {n : ℕ} (p : PParabolic.Exponent)
    (d : PParabolic.RotheData n p) (CI : ℝ)
    (h : ∀ (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N),
      PParabolic.Existence.Internal.Existence.Rothe.SelectionData d epsilon he N hN CI) : PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerInterpolantWitness p d CI where
  pathStage := ⟨fun epsilon he N hN u hu =>
    (PParabolic.Existence.Internal.Existence.Rothe.selectionTransfer d epsilon he N hN CI u hu (h epsilon he N hN)).1⟩
  fluxStage := ⟨fun epsilon he N hN u hu _barX _hatX _hbar _hhat =>
    Classical.choice (PParabolic.Existence.Internal.Existence.Rothe.selectionTransfer d epsilon he N hN CI u hu (h epsilon he N hN)).2⟩

/-- Assemble graph-path and flux outputs from their integrability and norm bounds. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.selectionFromComponents {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) (hu : PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerC6EulerRelation d epsilon he N hN u)
    (W CI : ℝ) (hW : 0 ≤ W) (hWC : 2 * W ≤ CI)
    (hbar : MemLp (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u) p.q (PParabolic.FunctionSpaces.timeMeasure d.T))
    (hbarNorm : ‖hbar.toLp _‖ ≤ W ^ (1 / p.val))
    (f : ℝ → d.V) (hf : MemLp f p.q (PParabolic.FunctionSpaces.timeMeasure d.T))
    (hfEq : ∀ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      f t.val = PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN u
        (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
    (hfNorm : ‖hf.toLp f‖ ≤ W ^ (1 / p.val))
    (hb : MemLp (PParabolic.Existence.Internal.Existence.Rothe.eulerPPath d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarPath d epsilon he N hN u))
      p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T))
    (hd : MemLp (PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath d N hN u) p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T))
    (hflux : MemLp (PParabolic.Existence.Internal.Existence.Rothe.eulerBarFlux d N hN u) p.dual.q (PParabolic.Existence.Rothe.productMeasure d))
    (hNorm : ‖hb.toLp _‖ + ‖hd.toLp _‖ + ‖hflux.toLp _‖ ≤ CI) :
    PParabolic.Existence.Internal.Existence.Rothe.SelectionData d epsilon he N hN CI := by
  obtain ⟨barX, hatX, hbarId, hhatId, hgraph⟩ :=
    PParabolic.Existence.Internal.Existence.Rothe.graphPathFromSource d N hN u W hW hbar hbarNorm f hf hfEq hfNorm
  have hstage := PParabolic.Existence.Internal.Existence.Rothe.fluxStageOne d epsilon he N hN u hu CI hb hd hflux hNorm
  exact ⟨u, hu, ⟨barX, hatX, hbarId, hhatId, hgraph.trans hWC⟩, hstage⟩

/-- Convert separate dual and flux budgets into a single interpolant selection. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.selectionFromBudgets {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) (hu : PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerC6EulerRelation d epsilon he N hN u)
    (W CI BB DD FF : ℝ) (hW : 0 ≤ W) (hWC : 2 * W ≤ CI)
    (hSum : BB ^ (1 / p.conjugate) + DD ^ (1 / p.conjugate) +
      FF ^ (1 / p.conjugate) ≤ CI)
    (hbar : MemLp (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u) p.q (PParabolic.FunctionSpaces.timeMeasure d.T))
    (hbarNorm : ‖hbar.toLp _‖ ≤ W ^ (1 / p.val))
    (f : ℝ → d.V) (hf : MemLp f p.q (PParabolic.FunctionSpaces.timeMeasure d.T))
    (hfEq : ∀ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      f t.val = PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN u
        (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
    (hfNorm : ‖hf.toLp f‖ ≤ W ^ (1 / p.val))
    (hb : MemLp (PParabolic.Existence.Internal.Existence.Rothe.eulerPPath d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarPath d epsilon he N hN u))
      p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T))
    (hbNorm : ‖hb.toLp _‖ ≤ BB ^ (1 / p.conjugate))
    (hd : MemLp (PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath d N hN u) p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T))
    (hdNorm : ‖hd.toLp _‖ ≤ DD ^ (1 / p.conjugate))
    (hflux : MemLp (PParabolic.Existence.Internal.Existence.Rothe.eulerBarFlux d N hN u) p.dual.q (PParabolic.Existence.Rothe.productMeasure d))
    (hfluxNorm : ‖hflux.toLp _‖ ≤ FF ^ (1 / p.conjugate)) :
    PParabolic.Existence.Internal.Existence.Rothe.SelectionData d epsilon he N hN CI := by
  have hNorm : ‖hb.toLp _‖ + ‖hd.toLp _‖ + ‖hflux.toLp _‖ ≤ CI :=
    (add_le_add (add_le_add hbNorm hdNorm) hfluxNorm).trans hSum
  exact PParabolic.Existence.Internal.Existence.Rothe.selectionFromComponents d epsilon he N hN u hu W CI hW hWC
    hbar hbarNorm f hf hfEq hfNorm hb hd hflux hNorm

/-- Increase the forcing integral in the derivative estimate without changing its other terms. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.derivativeScalarBound (q a Q F S x : ℝ)
    (hq : 0 < q) (ha : 0 ≤ a) (hF : 0 ≤ F) (hS : 0 ≤ S) (haQ : a ≤ Q)
    (hx : x ≤ ((2 : ℝ) ^ q * (a + F * S)) ^ (1 / q)) :
    x ≤ ((2 : ℝ) ^ q * (Q + F * S)) ^ (1 / q) := by
  have hbase : 0 ≤ (2 : ℝ) ^ q * (a + F * S) := by positivity
  have hcmp : (2 : ℝ) ^ q * (a + F * S) ≤ (2 : ℝ) ^ q * (Q + F * S) :=
    mul_le_mul_of_nonneg_left (add_le_add haQ (le_refl (F * S)))
      (Real.rpow_nonneg (by norm_num) _)
  exact hx.trans (Real.rpow_le_rpow hbase hcmp (by positivity))

/-- Build the fixed-data selection using the source, path and flux integral bounds. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.selectionFromRaw {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) (hu : PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerC6EulerRelation d epsilon he N hN u)
    (W CI BB F FF QI : ℝ) (hW : 0 ≤ W) (hF : 0 ≤ F)
    (hWC : 2 * W ≤ CI)
    (hSum : BB ^ (1 / p.conjugate) +
      ((2 : ℝ) ^ p.conjugate * (QI + F * (d.T + W))) ^ (1 / p.conjugate) +
      FF ^ (1 / p.conjugate) ≤ CI)
    (hQ : (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      PParabolic.Existence.Internal.Existence.Rothe.eulerQNorm d t.val ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤ QI)
    (hbar : MemLp (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u) p.q (PParabolic.FunctionSpaces.timeMeasure d.T))
    (hbarNorm : ‖hbar.toLp _‖ ≤ W ^ (1 / p.val))
    (f : ℝ → d.V) (hf : MemLp f p.q (PParabolic.FunctionSpaces.timeMeasure d.T))
    (hfEq : ∀ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      f t.val = PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN u
        (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
    (hfNorm : ‖hf.toLp f‖ ≤ W ^ (1 / p.val))
    (hb : MemLp (PParabolic.Existence.Internal.Existence.Rothe.eulerPPath d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarPath d epsilon he N hN u))
      p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T))
    (hbNorm : ‖hb.toLp _‖ ≤ BB ^ (1 / p.conjugate))
    (hd : MemLp (PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath d N hN u) p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T))
    (hdNorm : ‖hd.toLp _‖ ≤ ((2 : ℝ) ^ p.conjugate *
      ((∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
        PParabolic.Existence.Internal.Existence.Rothe.eulerQNorm d t.val ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) +
        F * (d.T + W))) ^ (1 / p.conjugate))
    (hflux : MemLp (PParabolic.Existence.Internal.Existence.Rothe.eulerBarFlux d N hN u) p.dual.q (PParabolic.Existence.Rothe.productMeasure d))
    (hfluxInt : (∫ y, ‖PParabolic.Existence.Internal.Existence.Rothe.eulerBarFlux d N hN u y‖ ^ p.conjugate ∂PParabolic.Existence.Rothe.productMeasure d) ≤ FF) :
    PParabolic.Existence.Internal.Existence.Rothe.SelectionData d epsilon he N hN CI := by
  have hqi : 0 ≤ (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      PParabolic.Existence.Internal.Existence.Rothe.eulerQNorm d t.val ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) :=
    integral_nonneg (fun _ => Real.rpow_nonneg (norm_nonneg _) _)
  have hp : 0 < p.conjugate := by simpa only [PParabolic.Exponent.dual_val] using p.dual.pos
  have hd' := PParabolic.Existence.Internal.Existence.Rothe.derivativeScalarBound p.conjugate _ QI F (d.T + W) ‖hd.toLp _‖
    hp hqi hF (add_nonneg d.T_pos.le hW) hQ hdNorm
  have hfluxNorm := PParabolic.Existence.Internal.Existence.Rothe.eulerFluxRepresentative d N hN u FF hflux hfluxInt
  exact PParabolic.Existence.Internal.Existence.Rothe.selectionFromBudgets d epsilon he N hN u hu W CI BB
    ((2 : ℝ) ^ p.conjugate * (QI + F * (d.T + W))) FF hW hWC hSum
    hbar hbarNorm f hf hfEq hfNorm hb hbNorm hd hd' hflux hfluxNorm

/-- Every mesh for one fixed evolution record admits one common selection budget. -/
abbrev _root_.PParabolic.Existence.Internal.Existence.Rothe.SourceSelectionsType {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) : Prop :=
  ∃ CI : ℝ, 0 ≤ CI ∧ ∀ (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N),
    PParabolic.Existence.Internal.Existence.Rothe.SelectionData d epsilon he N hN CI

/-- The abstract fixed-data energy and source bounds provide all mesh selections. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.sourceSelections {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    PParabolic.Existence.Internal.Existence.Rothe.SourceSelectionsType d := by
  obtain ⟨K, B, C, D, F, J, hK, hB, hC, hD, hF, hJ, hfamily⟩ := PParabolic.Existence.Internal.Existence.Rothe.c6ExtractEuler d
  let W : ℝ := PParabolic.Existence.Internal.Existence.Rothe.eulerC6ThinBudget d K B C
  let QI : ℝ := (d.T ^ (1 / p.dual.q.toReal) *
    ((volume d.D).toReal ^ (1 / (2 : ℝ)) * ‖d.q‖)) ^ p.conjugate
  let BB : ℝ := D * (d.T + W)
  let DD : ℝ := (2 : ℝ) ^ p.conjugate * (QI + F * (d.T + W))
  let FF : ℝ := J * (d.T + W)
  let CI : ℝ := 2 * W + BB ^ (1 / p.conjugate) +
    DD ^ (1 / p.conjugate) + FF ^ (1 / p.conjugate)
  have hW : 0 ≤ W := by
    dsimp only [W, PParabolic.Existence.Internal.Existence.Rothe.eulerC6ThinBudget]
    have hden : 0 < d.c / 2 := by linarith [d.c_pos]
    have hsum : 0 ≤ B + K := add_nonneg hB hK
    have htime : 0 ≤ d.T * (B + K) := mul_nonneg d.T_pos.le hsum
    have hbase : 0 ≤ 2 * (d.T * (B + K)) := mul_nonneg (by norm_num) htime
    have hp : 0 ≤ (2 * (d.T * (B + K))) ^ (p.val / 2) :=
      Real.rpow_nonneg hbase _
    exact mul_nonneg hC (add_nonneg (div_nonneg htime hden.le)
      (mul_nonneg d.T_pos.le hp))
  have hQI : 0 ≤ QI := by
    dsimp only [QI]
    apply Real.rpow_nonneg
    exact mul_nonneg (Real.rpow_nonneg d.T_pos.le _)
      (mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
        (norm_nonneg d.q))
  have hBB : 0 ≤ BB := by
    dsimp only [BB]
    exact mul_nonneg hD (add_nonneg d.T_pos.le hW)
  have hDD : 0 ≤ DD := by
    dsimp only [DD]
    apply mul_nonneg (Real.rpow_nonneg (by norm_num) _)
    exact add_nonneg hQI (mul_nonneg hF (add_nonneg d.T_pos.le hW))
  have hFF : 0 ≤ FF := by
    dsimp only [FF]
    exact mul_nonneg hJ (add_nonneg d.T_pos.le hW)
  have hCI : 0 ≤ CI := by
    dsimp only [CI]
    have hBB' : 0 ≤ BB ^ (1 / p.conjugate) := Real.rpow_nonneg hBB _
    have hDD' : 0 ≤ DD ^ (1 / p.conjugate) := Real.rpow_nonneg hDD _
    have hFF' : 0 ≤ FF ^ (1 / p.conjugate) := Real.rpow_nonneg hFF _
    exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) hW)
      hBB') hDD') hFF'
  have hq := PParabolic.Existence.Internal.Existence.Rothe.eulerQ_integral_bound d
  have hqI : (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      PParabolic.Existence.Internal.Existence.Rothe.eulerQNorm d t.val ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤ QI := by
    simpa only [QI] using hq
  refine ⟨CI, hCI, ?_⟩
  intro epsilon he N hN
  obtain ⟨u, hu, hbar, hf, hflux, hfluxInt, hb, hd⟩ := hfamily epsilon he N hN
  obtain ⟨hbar, hbarNorm⟩ := hbar
  obtain ⟨f, hf, hfEq, hfNorm⟩ := hf
  obtain ⟨hb, hbNorm⟩ := hb
  obtain ⟨hd, hdNorm⟩ := hd
  have hWC : 2 * W ≤ CI := by
    dsimp only [CI]
    have h1 : 0 ≤ BB ^ (1 / p.conjugate) := Real.rpow_nonneg hBB _
    have h2 : 0 ≤ DD ^ (1 / p.conjugate) := Real.rpow_nonneg hDD _
    have h3 : 0 ≤ FF ^ (1 / p.conjugate) := Real.rpow_nonneg hFF _
    linarith only [h1, h2, h3]
  have hSum : BB ^ (1 / p.conjugate) +
      ((2 : ℝ) ^ p.conjugate * (QI + F * (d.T + W))) ^ (1 / p.conjugate) +
      FF ^ (1 / p.conjugate) ≤ CI := by
    dsimp only [CI, DD]
    have hz : 0 ≤ 2 * W := by positivity
    linarith only [hz]
  exact PParabolic.Existence.Internal.Existence.Rothe.selectionFromRaw d epsilon he N hN u hu W CI BB F FF QI hW hF hWC hSum hqI
    hbar hbarNorm f hf hfEq hfNorm hb hbNorm hd hdNorm hflux hfluxInt

/-- Scale the error energy by the time step and absorb it into the combined budget. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.evolutionEulerC6ScaleBound {S CE CI tau : ℝ}
    (hS : S ≤ CE) (hCE : 0 ≤ CE) (hCI : 0 ≤ CI) (htau : 0 < tau) :
    (tau / 3) * S ≤ (CE + CI) * tau := by
  have hfac : 0 ≤ tau / 3 := div_nonneg htau.le (by norm_num)
  have hScaled := mul_le_mul_of_nonneg_left hS hfac
  calc
    (tau / 3) * S ≤ (tau / 3) * CE := hScaled
    _ = (CE * tau) / 3 := by ring
    _ ≤ CE * tau := div_le_self (mul_nonneg hCE htau.le) (by norm_num)
    _ ≤ (CE + CI) * tau := by
      have hCIprod : 0 ≤ CI * tau := mul_nonneg hCI htau.le
      nlinarith

/-- Combine the Euler path and its representatives with their energy bounds. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.evolutionEulerC6Pack {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (HInclusion : d.V → PParabolic.FunctionSpaces.ValueLp d.D)
    (EulerRelation : ∀ (epsilon : ℝ) (_he : 0 < epsilon)
      (N : ℕ) (_hN : 1 ≤ N) (_u : Fin (N + 1) → d.V), Prop)
    (BarPathID : ∀ (N : ℕ) (_hN : 1 ≤ N)
      (_u : Fin (N + 1) → d.V), d.X → Prop)
    (HatPathID : ∀ (N : ℕ) (_hN : 1 ≤ N)
      (_u : Fin (N + 1) → d.V), d.X → Prop)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N) (CE CI : ℝ)
    (u : Fin (N + 1) → d.V) (barX hatX : d.X) (bN dN : d.XStar)
    (flux : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Rothe.productMeasure d))
    (err : Lp (PParabolic.FunctionSpaces.ValueLp d.D) 2 (PParabolic.FunctionSpaces.timeMeasure d.T))
    (hu : EulerRelation epsilon he N hN u)
    (hbar : BarPathID N hN u barX) (hhat : HatPathID N hN u hatX)
    (hb : (bN : ℝ → StrongDual ℝ d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      PParabolic.Existence.Internal.Existence.Rothe.eulerPPath d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarPath d epsilon he N hN u))
    (hd : (dN : ℝ → StrongDual ℝ d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath d N hN u)
    (hflux : (flux : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Rothe.productMeasure d]
      PParabolic.Existence.Internal.Existence.Rothe.eulerBarFlux d N hN u)
    (herr : (err : ℝ → PParabolic.FunctionSpaces.ValueLp d.D) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      (fun t => PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u t -
        HInclusion (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u t)))
    (hCE : 0 ≤ CE) (hCI : 0 ≤ CI)
    (hEnergy : Finset.univ.sup' ⟨⟨0, lt_of_lt_of_le Nat.zero_lt_one hN⟩,
        Finset.mem_univ _⟩
        (fun k : Fin N => ‖HInclusion (u k.succ)‖ ^ 2) +
      ∑ k : Fin N, ‖HInclusion (u k.succ - u k.castSucc)‖ ^ 2 +
      Real.rpow ‖barX‖ p.val + Real.rpow ‖hatX‖ p.val ≤ CE + CI)
    (hSum : ∑ k : Fin N,
      ‖HInclusion (u k.succ - u k.castSucc)‖ ^ 2 ≤ CE)
    (hInterpolantBound : ‖bN‖ + ‖dN‖ + ‖flux‖ ≤ CI)
    (hErrorEq : ‖err‖ ^ 2 = (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN / 3) *
      ∑ k : Fin N, ‖HInclusion (u k.succ - u k.castSucc)‖ ^ 2) :
    ∃ (u : Fin (N + 1) → d.V) (barX hatX : d.X) (bN dN : d.XStar)
      (flux : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Rothe.productMeasure d))
      (err : Lp (PParabolic.FunctionSpaces.ValueLp d.D) 2 (PParabolic.FunctionSpaces.timeMeasure d.T)),
      EulerRelation epsilon he N hN u ∧ BarPathID N hN u barX ∧
      HatPathID N hN u hatX ∧
      (bN : ℝ → StrongDual ℝ d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
        PParabolic.Existence.Internal.Existence.Rothe.eulerPPath d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarPath d epsilon he N hN u) ∧
      (dN : ℝ → StrongDual ℝ d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T] PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath d N hN u ∧
      (flux : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Rothe.productMeasure d] PParabolic.Existence.Internal.Existence.Rothe.eulerBarFlux d N hN u ∧
      (err : ℝ → PParabolic.FunctionSpaces.ValueLp d.D) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
        (fun t => PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u t -
          HInclusion (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u t)) ∧
      (Finset.univ.sup' ⟨⟨0, lt_of_lt_of_le Nat.zero_lt_one hN⟩,
          Finset.mem_univ _⟩
          (fun k : Fin N => ‖HInclusion (u k.succ)‖ ^ 2) +
        ∑ k : Fin N, ‖HInclusion (u k.succ - u k.castSucc)‖ ^ 2 +
        Real.rpow ‖barX‖ p.val + Real.rpow ‖hatX‖ p.val ≤ CE + CI) ∧
      ‖bN‖ + ‖dN‖ + ‖flux‖ ≤ CE + CI ∧
      ‖err‖ ^ 2 ≤ (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN / 3) *
        ∑ k : Fin N, ‖HInclusion (u k.succ - u k.castSucc)‖ ^ 2 ∧
      (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN / 3) *
        ∑ k : Fin N, ‖HInclusion (u k.succ - u k.castSucc)‖ ^ 2 ≤
          (CE + CI) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN := by
  have htau : 0 < PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN :=
    div_pos d.T_pos (by exact_mod_cast hN)
  have hLast := PParabolic.Existence.Internal.Existence.Rothe.evolutionEulerC6ScaleBound hSum hCE hCI htau
  refine ⟨u, barX, hatX, bN, dN, flux, err,
    hu, hbar, hhat, hb, hd, hflux, herr, ?_, ?_, ?_, ?_⟩
  · exact hEnergy
  · calc
      ‖bN‖ + ‖dN‖ + ‖flux‖ ≤ CI := hInterpolantBound
      _ ≤ CE + CI := le_add_of_nonneg_left hCE
  · exact hErrorEq.le
  · exact hLast

/-- The Euler path, its representatives and their bounds for fixed evolution data and a fixed mesh. -/
structure _root_.PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerC6At {n : ℕ} (p : PParabolic.Exponent) (d : PParabolic.RotheData n p)
    (HInclusion : d.V → PParabolic.FunctionSpaces.ValueLp d.D)
    (EulerRelation : ∀ (epsilon : ℝ) (_he : 0 < epsilon)
      (N : ℕ) (_hN : 1 ≤ N) (_u : Fin (N + 1) → d.V), Prop)
    (BarPathID : ∀ (N : ℕ) (_hN : 1 ≤ N)
      (_u : Fin (N + 1) → d.V), d.X → Prop)
    (HatPathID : ∀ (N : ℕ) (_hN : 1 ≤ N)
      (_u : Fin (N + 1) → d.V), d.X → Prop)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N) (C : ℝ) : Prop where
  source_at :
    ∃ (u : Fin (N + 1) → d.V) (barX hatX : d.X) (bN dN : d.XStar)
      (flux : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Rothe.productMeasure d))
      (err : Lp (PParabolic.FunctionSpaces.ValueLp d.D) 2 (PParabolic.FunctionSpaces.timeMeasure d.T)),
      EulerRelation epsilon he N hN u ∧ BarPathID N hN u barX ∧
      HatPathID N hN u hatX ∧
      (bN : ℝ → StrongDual ℝ d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
        PParabolic.Existence.Internal.Existence.Rothe.eulerPPath d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarPath d epsilon he N hN u) ∧
      (dN : ℝ → StrongDual ℝ d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T] PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath d N hN u ∧
      (flux : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Rothe.productMeasure d] PParabolic.Existence.Internal.Existence.Rothe.eulerBarFlux d N hN u ∧
      (err : ℝ → PParabolic.FunctionSpaces.ValueLp d.D) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
        (fun t => PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u t -
          HInclusion (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u t)) ∧
      Finset.univ.sup' ⟨⟨0, lt_of_lt_of_le Nat.zero_lt_one hN⟩,
          Finset.mem_univ _⟩
          (fun k : Fin N => ‖HInclusion (u k.succ)‖ ^ 2) +
        ∑ k : Fin N, ‖HInclusion (u k.succ - u k.castSucc)‖ ^ 2 +
        Real.rpow ‖barX‖ p.val + Real.rpow ‖hatX‖ p.val ≤ C ∧
      ‖bN‖ + ‖dN‖ + ‖flux‖ ≤ C ∧
      ‖err‖ ^ 2 ≤ (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN / 3) *
        ∑ k : Fin N, ‖HInclusion (u k.succ - u k.castSucc)‖ ^ 2 ∧
      (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN / 3) *
        ∑ k : Fin N, ‖HInclusion (u k.succ - u k.castSucc)‖ ^ 2 ≤
          C * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN

/-- Assemble one fixed Euler selection with the path and flux stages. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.c6BoundFromOneSelection {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (CE CI : ℝ) (hCE : 0 ≤ CE) (hCI : 0 ≤ CI)
    (interpolants : PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerInterpolantWitness p d CI)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
    (selected : PParabolic.Existence.Internal.Existence.Rothe.C6EnergySelection d epsilon he N hN (PParabolic.Existence.Internal.Existence.Rothe.c6SourceFluxWitness p d) CE) :
    PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerC6At p d (PParabolic.Existence.Internal.Existence.Rothe.eulerC6HInclusion d)
      (fun epsilon he N hN u => PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerC6EulerRelation d epsilon he N hN u)
      (fun N hN u barX => PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerC6BarPathID d N hN u barX)
      (fun N hN u hatX => PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerC6HatPathID d N hN u hatX)
      epsilon he N hN (CE + CI) := by
  refine ⟨?_⟩
  let HInclusion : d.V → PParabolic.FunctionSpaces.ValueLp d.D := PParabolic.Existence.Internal.Existence.Rothe.eulerC6HInclusion d
  let EulerRelation : ∀ (epsilon : ℝ) (_he : 0 < epsilon)
      (N : ℕ) (_hN : 1 ≤ N) (_u : Fin (N + 1) → d.V), Prop :=
    fun epsilon he N hN u => PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerC6EulerRelation d epsilon he N hN u
  let BarPathID : ∀ (N : ℕ) (_hN : 1 ≤ N)
      (_u : Fin (N + 1) → d.V), d.X → Prop :=
    fun N hN u barX => PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerC6BarPathID d N hN u barX
  let HatPathID : ∀ (N : ℕ) (_hN : 1 ≤ N)
      (_u : Fin (N + 1) → d.V), d.X → Prop :=
    fun N hN u hatX => PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerC6HatPathID d N hN u hatX
  let u : Fin (N + 1) → d.V := selected.u
  have hu : EulerRelation epsilon he N hN u := selected.relation
  have hPathFields := interpolants.pathStage.estimate epsilon he N hN u hu
  rcases hPathFields with ⟨barX, hatX, hbarWitness, hhatWitness, hbarhat⟩
  have hbar := hbarWitness.holds
  have hhat := hhatWitness.holds
  let output := interpolants.fluxStage.estimate epsilon he N hN u hu
    barX hatX hbarWitness hhatWitness
  let bN : d.XStar := output.dual.b.value
  let dN : d.XStar := output.dual.dOutput.value
  let flux := output.flux.flux
  let err := output.error.err
  have hb : (bN : ℝ → StrongDual ℝ d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      PParabolic.Existence.Internal.Existence.Rothe.eulerPPath d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarPath d epsilon he N hN u) := by
    simpa [PParabolic.Existence.Internal.Existence.Rothe.eulerC6DualToFun, bN] using output.dual.b.path
  have hd : (dN : ℝ → StrongDual ℝ d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath d N hN u := by
    simpa [PParabolic.Existence.Internal.Existence.Rothe.eulerC6DualToFun, dN] using output.dual.dOutput.stepPath
  have hflux := output.flux.path
  have herr := output.error.path
  have hinterpolantBound : ‖bN‖ + ‖dN‖ + ‖flux‖ ≤ CI := by
    simpa [PParabolic.Existence.Internal.Existence.Rothe.eulerC6DualNorm, bN, dN] using output.flux.norm_bound
  have hErrorEq := output.error.exact_error
  have hKnot : Finset.univ.sup'
      ⟨⟨0, lt_of_lt_of_le Nat.zero_lt_one hN⟩, Finset.mem_univ _⟩
      (fun k : Fin N => ‖HInclusion (u k.succ)‖ ^ 2) +
      ∑ k : Fin N, ‖HInclusion (u k.succ - u k.castSucc)‖ ^ 2 ≤ CE := by
    change PParabolic.Existence.Internal.Existence.Rothe.eulerC6KnotMaximum d N hN u + PParabolic.Existence.Internal.Existence.Rothe.eulerC6KnotIncrements d N u ≤ CE
    exact selected.bounds.1
  have hsum : ∑ k : Fin N, ‖HInclusion (u k.succ - u k.castSucc)‖ ^ 2 ≤ CE := by
    change PParabolic.Existence.Internal.Existence.Rothe.eulerC6KnotIncrements d N u ≤ CE
    exact selected.bounds.2
  have hEnergy : Finset.univ.sup'
      ⟨⟨0, lt_of_lt_of_le Nat.zero_lt_one hN⟩, Finset.mem_univ _⟩
      (fun k : Fin N => ‖HInclusion (u k.succ)‖ ^ 2) +
      ∑ k : Fin N, ‖HInclusion (u k.succ - u k.castSucc)‖ ^ 2 +
      Real.rpow ‖barX‖ p.val + Real.rpow ‖hatX‖ p.val ≤ CE + CI := by
    calc
      _ = (Finset.univ.sup'
            ⟨⟨0, lt_of_lt_of_le Nat.zero_lt_one hN⟩, Finset.mem_univ _⟩
            (fun k : Fin N => ‖HInclusion (u k.succ)‖ ^ 2) +
          ∑ k : Fin N, ‖HInclusion (u k.succ - u k.castSucc)‖ ^ 2) +
          (Real.rpow ‖barX‖ p.val + Real.rpow ‖hatX‖ p.val) := by ring
      _ ≤ CE + CI := add_le_add hKnot hbarhat
  exact PParabolic.Existence.Internal.Existence.Rothe.evolutionEulerC6Pack d HInclusion EulerRelation BarPathID HatPathID
    epsilon he N hN CE CI u barX hatX bN dN flux err hu hbarWitness hhatWitness
    hb hd hflux herr
    hCE hCI hEnergy hsum hinterpolantBound hErrorEq

set_option maxHeartbeats 10000000
/-- Existence and uniform energy bounds for the Euler paths for fixed evolution data. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.c6EulerExistenceAndBounds {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (epsilon : ℝ) (he : 0 < epsilon)
      (N : ℕ) (hN : 1 ≤ N),
      PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerC6At p d (PParabolic.Existence.Internal.Existence.Rothe.eulerC6HInclusion d)
        (fun epsilon he N hN u => PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerC6EulerRelation d epsilon he N hN u)
        (fun N hN u barX => PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerC6BarPathID d N hN u barX)
        (fun N hN u hatX => PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerC6HatPathID d N hN u hatX)
        epsilon he N hN C := by
  obtain ⟨CI, hCI, hSelections⟩ := PParabolic.Existence.Internal.Existence.Rothe.sourceSelections d
  let CE := PParabolic.Existence.Internal.Existence.Rothe.c6SourceEnergyBound p d
  have hCE : 0 ≤ CE := PParabolic.Existence.Internal.Existence.Rothe.c6SourceEnergyBound_nonneg p d
  let interpolants : PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerInterpolantWitness p d CI :=
    PParabolic.Existence.Internal.Existence.Rothe.witnessOfSelections p d CI hSelections
  refine ⟨CE + CI, add_nonneg hCE hCI, ?_⟩
  intro epsilon he N hN
  have selected : Nonempty
      (PParabolic.Existence.Internal.Existence.Rothe.C6EnergySelection d epsilon he N hN (PParabolic.Existence.Internal.Existence.Rothe.c6SourceFluxWitness p d) CE) :=
    PParabolic.Existence.Internal.Existence.Rothe.c6SourceEnergySelection p d epsilon he N hN
  exact PParabolic.Existence.Internal.Existence.Rothe.c6BoundFromOneSelection d CE CI hCE hCI interpolants epsilon he N hN
    (Classical.choice selected)

end Wiener.Existence.Rothe
end
