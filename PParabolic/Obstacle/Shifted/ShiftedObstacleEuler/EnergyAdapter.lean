/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.ShiftedObstacleEuler.Types
public import PParabolic.Obstacle.Shifted.ShiftedObstacleEuler.CellWeaken
import PParabolic.Obstacle.Shifted.EulerEnergy
import PParabolic.Existence.Rothe.Legacy.EulerCellSteps
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
noncomputable section
open MeasureTheory
namespace Wiener.Resolutivity.Obstacle
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6EnergyGraphAdd {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup d.V :=
  PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedAddCommGroup d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6EnergyGraphSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ d.V :=
  PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedSpace d

private theorem c6EnergyHalves {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) (W : ℝ)
    (hk : ∀ j, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerKnotHalf d N u j ≤ W)
    (hj : (∑ k : Fin N, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerJumpHalf d N u k) ≤ W) :
    (Finset.univ.sup' ⟨⟨0, lt_of_lt_of_le Nat.zero_lt_one hN⟩, Finset.mem_univ _⟩
      (fun k : Fin N => ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k.succ)‖ ^ 2) +
    ∑ k : Fin N, ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
      (u k.succ - u k.castSucc)‖ ^ 2 ≤ 4 * W) ∧
    (∑ k : Fin N, ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
      (u k.succ - u k.castSucc)‖ ^ 2 ≤ 2 * W) := by
  have hmax : Finset.univ.sup' ⟨⟨0, lt_of_lt_of_le Nat.zero_lt_one hN⟩, Finset.mem_univ _⟩
      (fun k : Fin N => ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k.succ)‖ ^ 2) ≤ 2 * W := by
    apply Finset.sup'_le
    intro k _
    change ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k.succ)‖ ^ 2 ≤ 2 * W
    have h := hk k.succ
    dsimp only [PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerKnotHalf] at h
    have hh := (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mp h
    linarith only [hh]
  have hsum : (∑ k : Fin N, ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
      (u k.succ - u k.castSucc)‖ ^ 2) = 2 * ∑ k : Fin N, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerJumpHalf d N u k := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp only [PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerJumpHalf]
    have hmap := (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)).map_sub (u k.succ) (u k.castSucc)
    rw [hmap]
    ring
  have hsumle : (∑ k : Fin N, ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
      (u k.succ - u k.castSucc)‖ ^ 2) ≤ 2 * W := by
    rw [hsum]
    exact mul_le_mul_of_nonneg_left hj (by norm_num)
  constructor
  · linarith only [hmax, hsumle]
  · exact hsumle


/-- The actual Euler sequence together with its two energy budgets. -/
structure _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C6EnergySelection {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
    (w : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C6FluxWitness p) (CE : ℝ) where
  u : Fin (N+1) → d.V
  relation : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerC6EulerRelation d epsilon he N hN u
  cell_energy : ∀ k : Fin N,
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerCellKnotEnergy d N u k +
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN * (w.cp * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u k.succ)‖ ^ p.val) ≤
    (∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
      ∫ x, w.Cp * (‖d.aExtension (x,t)‖ ^ p.val + (d.delta : ℝ) ^ p.val)
        ∂PParabolic.FunctionSpaces.spatialMeasure d.D ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerCellPhysicalLoad d (u k.succ) N hN k
  bounds : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6KnotMaximum d N hN u + PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6KnotIncrements d N u ≤ CE ∧
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6KnotIncrements d N u ≤ CE

/-- Uniform bounds for the Euler energy knots and increments. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6EnergyBudget_from_node (p : PParabolic.Exponent) :
    ∃ w : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C6FluxWitness p, ∀ {n : ℕ} (_hn : 1 ≤ n)
    (center : PParabolic.Space n) (radius A Delta H Q T : ℝ)
    (_hA : 0 ≤ A) (_hDelta : 0 ≤ Delta) (_hH : 0 ≤ H) (_hT : 0 ≤ T),
    ∃ CE : ℝ, 0 ≤ CE ∧ ∀ (d : PParabolic.ShiftedObstacleData n p),
      d.center = center → d.radius = radius → d.T = T → (d.delta : ℝ) ≤ Delta →
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, ‖d.aExtension y‖ ≤ A) →
      ‖(PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient_memLp d).toLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d)‖ ≤ H → ‖d.q‖ ≤ Q →
      ∀ (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N),
      Nonempty (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C6EnergySelection d epsilon he N hN w CE) := by
  let hnode0 := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerEnergyNode p
  let hnode1 := Classical.choose_spec hnode0
  let hnode2 := Classical.choose_spec hnode1
  let cpE := Classical.choose hnode0
  let CpE := Classical.choose hnode1
  let hflux := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6FluxWitness_weaken p cpE CpE hnode2.1 hnode2.2.1
  let w := Classical.choose hflux
  have hwcp : w.cp ≤ cpE := (Classical.choose_spec hflux).1
  have hwCp : CpE ≤ w.Cp := (Classical.choose_spec hflux).2
  refine ⟨w, ?_⟩
  intro n hn center radius A Delta H Q T hA hDelta hH hT
  let hkb := hnode2.2.2 (n := n) hn center radius A Delta H Q hA hDelta hH
  obtain ⟨K, B, C, D, E, F, G, J, Z, hK, hB, hC, hD, hE, hF, hG, hJ, hZ, hfam⟩ := hkb
  have hW : 0 ≤ T * (B + K) := mul_nonneg hT (add_nonneg hB hK)
  refine ⟨4 * (T * (B + K)), by positivity, ?_⟩
  intro d hc hr ht hdelta ha hh hq epsilon he N hN
  have hseq := (hfam d hc hr hdelta ha hh hq).2 epsilon he N hN
  obtain ⟨u, hu⟩ := hseq
  have hg := hu.1
  have h0 := hg.1
  have hstep := hg.2.1
  have hcell := hg.2.2.1
  have hknot := hg.2.2.2.1
  have hjump := hg.2.2.2.2.1
  have hb := Wiener.Resolutivity.Obstacle.c6EnergyHalves d N hN u (d.T * (B + K)) hknot hjump
  rw [ht] at hb
  have hi : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6KnotIncrements d N u ≤ 4 * (T * (B + K)) := by
    change (∑ k : Fin N, ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k.succ - u k.castSucc)‖ ^ 2) ≤ _
    linarith only [hb.2, hW]
  have hm : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6KnotMaximum d N hN u + PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6KnotIncrements d N u ≤
      4 * (T * (B + K)) := by
    simpa only [PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6KnotMaximum, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6KnotIncrements,
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6HInclusion] using hb.1
  have hcommon : ∀ k : Fin N,
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerCellKnotEnergy d N u k +
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN * (w.cp * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u k.succ)‖ ^ p.val) ≤
    (∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
      ∫ x, w.Cp * (‖d.aExtension (x,t)‖ ^ p.val + (d.delta : ℝ) ^ p.val)
        ∂PParabolic.FunctionSpaces.spatialMeasure d.D ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerCellPhysicalLoad d (u k.succ) N hN k := by
    intro k
    exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6CellEnergy_weaken d N hN u k cpE CpE w hwcp hwCp (hcell k)
  exact ⟨⟨u, ⟨h0, hstep⟩, hcommon, ⟨hm, hi⟩⟩⟩


/-- A bound determined solely by the source coefficient on the cylinder. -/
def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6SourceCoefficientBound {n : ℕ} (center : PParabolic.Space n) (radius T : ℝ)
    (aQ : {y : PParabolic.Space n × ℝ // y ∈ PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder center radius T} → PParabolic.HilbertVec n) : ℝ :=
  max 0 (sSup (Set.range (fun y => ‖aQ y‖)))

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6SourceCoefficientBound_valid {n : ℕ} {p : PParabolic.Exponent}
    (center : PParabolic.Space n) (radius T : ℝ)
    (aQ : {y : PParabolic.Space n × ℝ // y ∈ PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder center radius T} → PParabolic.HilbertVec n)
    (d : PParabolic.ShiftedObstacleData n p) (hc : d.center = center) (hr : d.radius = radius) (ht : d.T = T)
    (ha : ∀ y : {y : PParabolic.Space n × ℝ // y ∈ PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder center radius T},
      d.aExtension y.1 = aQ y) :
    ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, ‖d.aExtension y‖ ≤ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6SourceCoefficientBound center radius T aQ := by
  have hQ : d.Q = PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder center radius T := by
    unfold PParabolic.ShiftedObstacleData.Q
    rw [hc, hr, ht]
  obtain ⟨M, H, hM, hH, hb, hh⟩ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEuler_coefficient_bounds d
  have hbounded : BddAbove (Set.range (fun y => ‖aQ y‖)) := by
    refine ⟨M, ?_⟩
    rintro r ⟨y, rfl⟩
    change ‖aQ y‖ ≤ M
    rw [← ha y]
    apply hb y.1
    apply subset_closure
    rw [hQ]
    exact y.2
  have hmeas : MeasurableSet d.Q := by
    change MeasurableSet (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain d.center d.radius ×ˢ Set.Ioo 0 d.T)
    exact ((PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius).prod isOpen_Ioo).measurableSet
  change ∀ᵐ y ∂((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)), _
  rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
  filter_upwards [ae_restrict_mem hmeas] with y hy
  have hy' : y ∈ PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder center radius T := by rwa [← hQ]
  let z : {y : PParabolic.Space n × ℝ // y ∈ PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder center radius T} := ⟨y, hy'⟩
  have hz : ‖aQ z‖ ≤ sSup (Set.range (fun y => ‖aQ y‖)) :=
    le_csSup hbounded ⟨z, rfl⟩
  calc
    ‖d.aExtension y‖ = ‖aQ z‖ := congrArg norm (ha z)
    _ ≤ sSup (Set.range (fun y => ‖aQ y‖)) := hz
    _ ≤ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6SourceCoefficientBound center radius T aQ := le_max_right _ _


/-- The exponent-dependent coercivity witness used by the source cell estimates. -/
noncomputable def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6SourceFluxWitness (p : PParabolic.Exponent) : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C6FluxWitness p :=
  Classical.choose (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6EnergyBudget_from_node p)

/-- The energy bound selected by the theorem for the source controls. -/
noncomputable def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6SourceEnergyBound (p : PParabolic.Exponent) {n : ℕ} (hn : 1 ≤ n)
    (center : PParabolic.Space n) (radius T : ℝ) (hT : 0 < T)
    (aQ : {y : PParabolic.Space n × ℝ // y ∈ PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder center radius T} → PParabolic.HilbertVec n)
    (delta : NNReal) (qNorm hNorm : ℝ) : ℝ :=
  Classical.choose ((Classical.choose_spec (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6EnergyBudget_from_node p)) hn center radius
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6SourceCoefficientBound center radius T aQ) (delta : ℝ) (max 0 hNorm) qNorm T
    (le_max_left _ _) (NNReal.coe_nonneg delta) (le_max_left _ _) hT.le)

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6SourceEnergyBound_nonneg (p : PParabolic.Exponent) {n : ℕ} (hn : 1 ≤ n)
    (center : PParabolic.Space n) (radius T : ℝ) (hT : 0 < T)
    (aQ : {y : PParabolic.Space n × ℝ // y ∈ PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder center radius T} → PParabolic.HilbertVec n)
    (delta : NNReal) (qNorm hNorm : ℝ) :
    0 ≤ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6SourceEnergyBound p hn center radius T hT aQ delta qNorm hNorm :=
  (Classical.choose_spec ((Classical.choose_spec (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6EnergyBudget_from_node p)) hn center radius
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6SourceCoefficientBound center radius T aQ) (delta : ℝ) (max 0 hNorm) qNorm T
    (le_max_left _ _) (NNReal.coe_nonneg delta) (le_max_left _ _) hT.le)).1

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6SourceEnergySelection (p : PParabolic.Exponent) {n : ℕ} (hn : 1 ≤ n)
    (center : PParabolic.Space n) (radius T : ℝ) (hT : 0 < T)
    (aQ : {y : PParabolic.Space n × ℝ // y ∈ PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder center radius T} → PParabolic.HilbertVec n)
    (delta : NNReal) (qNorm hNorm : ℝ)
    (d : PParabolic.ShiftedObstacleData n p) (hc : d.center = center) (hr : d.radius = radius) (ht : d.T = T)
    (ha : ∀ y : {y : PParabolic.Space n × ℝ // y ∈ PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder center radius T},
      d.aExtension y.1 = aQ y)
    (hdelta : d.delta = delta)
    (hh : ‖(PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient_memLp d).toLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d)‖ = hNorm)
    (hq : ‖d.q‖ = qNorm)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N) :
    Nonempty (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C6EnergySelection d epsilon he N hN (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6SourceFluxWitness p)
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6SourceEnergyBound p hn center radius T hT aQ delta qNorm hNorm)) := by
  have hs := (Classical.choose_spec ((Classical.choose_spec (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6EnergyBudget_from_node p)) hn center radius
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6SourceCoefficientBound center radius T aQ) (delta : ℝ) (max 0 hNorm) qNorm T
    (le_max_left _ _) (NNReal.coe_nonneg delta) (le_max_left _ _) hT.le)).2
  have hda : (d.delta : ℝ) ≤ (delta : ℝ) :=
    le_of_eq (congrArg (fun x : NNReal => (x : ℝ)) hdelta)
  exact hs d hc hr ht hda (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6SourceCoefficientBound_valid center radius T aQ d hc hr ht ha)
    ((le_of_eq hh).trans (le_max_right _ _)) (le_of_eq hq) epsilon he N hN

end Wiener.Resolutivity.Obstacle
end
