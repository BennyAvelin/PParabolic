/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Scaling.IntrinsicGeometry
public import PParabolic.Capacity.CompactReduction
public import PParabolic.Regularity.Entropy.Estimate.LocalGeometry
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set Wiener Wiener.Sufficiency Wiener.Necessity Wiener.Capacity Wiener.Comparison Wiener.PotentialTheory
namespace Wiener.Necessity

@[expose] def _root_.PParabolic.potentialScale (p : PParabolic.Exponent) (j : ℕ) : ℝ :=
  (PParabolic.intrinsicTime j) ^ (1 / (2 * p.val))

theorem _root_.PParabolic.Boundary.Necessity.potentialScale_pos (p : PParabolic.Exponent) (j : ℕ) : 0 < PParabolic.potentialScale p j := by
  unfold PParabolic.potentialScale PParabolic.intrinsicTime
  positivity

@[expose] def _root_.PParabolic.potentialTestSet {n : ℕ} (p : PParabolic.Exponent)
    (Θ : Set (PParabolic.Space n × ℝ)) (j : ℕ) : Set (PParabolic.Space n × ℝ) :=
  Θᶜ ∩ closure (PParabolic.euclideanBall (PParabolic.potentialScale p j) ×ˢ
    Ioo (-2 * PParabolic.intrinsicTime j - 2 * PParabolic.intrinsicTime j) (-2 * PParabolic.intrinsicTime j))

theorem _root_.PParabolic.Boundary.Internal.Necessity.potentialTestSet_compact {n : ℕ} (p : PParabolic.Exponent)
    (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ) (j : ℕ) :
    IsCompact (PParabolic.potentialTestSet p Θ j) := by
  let R := PParabolic.potentialScale p j
  let s := PParabolic.intrinsicTime j
  have hc : IsCompact (closure (PParabolic.euclideanBall (n := n) R) ×ˢ Icc (-2*s-2*s) (-2*s)) :=
    (PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.isCompact_closure_euclideanBall n R).prod isCompact_Icc
  have hsub : closure (PParabolic.euclideanBall (n := n) R ×ˢ Ioo (-2*s-2*s) (-2*s)) ⊆
      closure (PParabolic.euclideanBall R) ×ˢ Icc (-2*s-2*s) (-2*s) := by
    apply closure_minimal
    · exact fun _ hz => ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩
    · exact isClosed_closure.prod isClosed_Icc
  apply hc.of_isClosed_subset
  · exact hΘ.isClosed_compl.inter isClosed_closure
  · exact fun _ hz => hsub hz.2

theorem _root_.PParabolic.Boundary.Internal.Necessity.potentialTestSet_subset {n : ℕ} (p : PParabolic.Exponent)
    (Θ : Set (PParabolic.Space n × ℝ)) (j : ℕ) :
    PParabolic.potentialTestSet p Θ j ⊆ PParabolic.spaceTimeCylinder
      (PParabolic.euclideanBall (2 * PParabolic.potentialScale p j)) (-5 * PParabolic.intrinsicTime j) (PParabolic.intrinsicTime j) := by
  let R := PParabolic.potentialScale p j
  let s := PParabolic.intrinsicTime j
  have hR : 0 < R := PParabolic.Boundary.Necessity.potentialScale_pos p j
  have hs : 0 < s := by dsimp [s, PParabolic.intrinsicTime]; positivity
  have hlenc : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply] using (PParabolic.HilbertVec.ofVecL n).continuous.norm
  have hsub : closure (PParabolic.euclideanBall (n := n) R ×ˢ Ioo (-2*s-2*s) (-2*s)) ⊆
      {x : PParabolic.Space n | PParabolic.spatialLength x ≤ R} ×ˢ Icc (-2*s-2*s) (-2*s) := by
    apply closure_minimal
    · exact fun _ hz => ⟨(show PParabolic.spatialLength _ < R from hz.1).le, hz.2.1.le, hz.2.2.le⟩
    · exact (isClosed_Iic.preimage hlenc).prod isClosed_Icc
  intro z hz
  have hh := hsub hz.2
  change PParabolic.spatialLength z.1 < 2*R ∧ -5*s < z.2 ∧ z.2 < s
  change PParabolic.spatialLength z.1 ≤ R ∧ -2*s-2*s ≤ z.2 ∧ z.2 ≤ -2*s at hh
  constructor
  · linarith [hh.1]
  · constructor <;> linarith [hh.2.1, hh.2.2]

@[expose] def _root_.PParabolic.Boundary.Internal.Necessity.potentialTestData {n : ℕ} (p : PParabolic.Exponent)
    (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ) (a : ℝ) (ha : 0 < a) (j : ℕ) : PParabolic.CapacityDatum n :=
  { radius := 2 * PParabolic.potentialScale p j
    bottom := -5 * PParabolic.intrinsicTime j
    top := PParabolic.intrinsicTime j
    height := a
    compactSet := PParabolic.potentialTestSet p Θ j
    radius_pos := by have h := PParabolic.Boundary.Necessity.potentialScale_pos p j; positivity
    bottom_lt_top := by
      have h : 0 < PParabolic.intrinsicTime j := by unfold PParabolic.intrinsicTime; positivity
      linarith
    height_pos := ha
    isCompact := PParabolic.Boundary.Internal.Necessity.potentialTestSet_compact p Θ hΘ j
    subset := PParabolic.Boundary.Internal.Necessity.potentialTestSet_subset p Θ j }

theorem _root_.PParabolic.Boundary.Internal.Necessity.potential_origin_mem {n : ℕ} (p : PParabolic.Exponent)
    (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ) (a : ℝ) (ha : 0 < a) (j : ℕ) :
    (0 : PParabolic.Space n × ℝ) ∈ PParabolic.Capacity.cylinder (PParabolic.Boundary.Internal.Necessity.potentialTestData p Θ hΘ a ha j) := by
  have hR := PParabolic.Boundary.Necessity.potentialScale_pos p j
  have hs : 0 < PParabolic.intrinsicTime j := by unfold PParabolic.intrinsicTime; positivity
  change PParabolic.spatialLength (0 : PParabolic.Space n) < 2 * PParabolic.potentialScale p j ∧
    -5 * PParabolic.intrinsicTime j < (0 : ℝ) ∧ (0 : ℝ) < PParabolic.intrinsicTime j
  have hz : PParabolic.spatialLength (0 : PParabolic.Space n) = 0 := by
    rw [PParabolic.Analysis.spatialLength_eq_norm]
    change ‖(0 : PParabolic.HilbertVec n)‖ = 0
    exact norm_zero
  rw [hz]
  constructor
  · linarith
  · constructor <;> linarith

@[expose] def _root_.PParabolic.potentialWienerTerm {n : ℕ} (p : PParabolic.Exponent)
    (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ) (a : ℝ) (ha : 0 < a) (j : ℕ) : ℝ :=
  (PParabolic.capacitaryPotential p (PParabolic.Boundary.Internal.Necessity.potentialTestData p Θ hΘ a ha j)
    ⟨0, PParabolic.Boundary.Internal.Necessity.potential_origin_mem p Θ hΘ a ha j⟩).toReal / a

theorem _root_.PParabolic.Boundary.Internal.Necessity.potential_value_bounds {n : ℕ} (p : PParabolic.Exponent)
    (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ) (a : ℝ) (ha : 0 < a) (j : ℕ) :
    0 ≤ PParabolic.capacitaryPotential p (PParabolic.Boundary.Internal.Necessity.potentialTestData p Θ hΘ a ha j) ⟨0, PParabolic.Boundary.Internal.Necessity.potential_origin_mem p Θ hΘ a ha j⟩ ∧
    PParabolic.capacitaryPotential p (PParabolic.Boundary.Internal.Necessity.potentialTestData p Θ hΘ a ha j) ⟨0, PParabolic.Boundary.Internal.Necessity.potential_origin_mem p Θ hΘ a ha j⟩ ≤ (a : EReal) := by
  exact (PParabolic.Capacity.Internal.Legacy.Capacity.compact_reduction_bounds p (PParabolic.Boundary.Internal.Necessity.potentialTestData p Θ hΘ a ha j)).2.2.2.2 _

end Wiener.Necessity
end
