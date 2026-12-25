/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

import PParabolic.Capacity.Compact.EmptySet
public import PParabolic.GeneralReference.ParabolicCapacity

/-! Data and degenerate-radius cases for the pure time-slice argument. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open Set MeasureTheory
open scoped ENNReal Topology

namespace PParabolic.Internal.TierC.CapacityTimeSlice

/-- (arXiv:2610.26466v1, `lem:capacity-time-slice`):
the spatial datum `a * 1_F` is an actual `L²` trace class on the reference
domain, including empty and zero-radius ball images. -/
theorem pure_zero_old_potential_initial_datum {n : ℕ}
    (D : GeneralReference.ReferenceDomain n) (a : ℝ)
    (x0 : Space n) (ρ : ℝ)
    (hF : HilbertVec.toVec '' Metric.closedBall (HilbertVec.ofVec x0) ρ ⊆ D.carrier) :
    ∃ g : FunctionSpaces.ValueLp D.carrier,
      (g : Space n → ℝ) =ᵐ[FunctionSpaces.spatialMeasure D.carrier]
        (HilbertVec.toVec '' Metric.closedBall (HilbertVec.ofVec x0) ρ).indicator
          (fun _ => a) := by
  classical
  let F : Set (Space n) :=
    HilbertVec.toVec '' Metric.closedBall (HilbertVec.ofVec x0) ρ
  have hFcompact : IsCompact F := by
    dsimp [F]
    exact (isCompact_closedBall (HilbertVec.ofVec x0) ρ).image
      (HilbertVec.continuousLinearEquivVec n).continuous
  have hFmeas : MeasurableSet F := hFcompact.measurableSet
  let μ : Measure (Space n) := FunctionSpaces.spatialMeasure D.carrier
  have hμF : μ F = volume F := by
    change (volume.restrict D.carrier) F = volume F
    rw [Measure.restrict_apply hFmeas]
    congr 1
    exact Set.inter_eq_left.mpr hF
  have hFfinite : μ F ≠ ∞ := by
    rw [hμF]
    exact hFcompact.measure_ne_top
  have hmem : MemLp (F.indicator fun _ : Space n => a) 2 μ :=
    memLp_indicator_const 2 hFmeas.nullMeasurableSet a (Or.inr hFfinite)
  refine ⟨hmem.toLp _, ?_⟩
  exact hmem.coeFn_toLp

/-- (arXiv:2610.26466v1, `lem:capacity-time-slice`):
when `ρ < 0`, the source ball image is empty and the empty-obstacle
theorem gives zero capacity. -/
theorem pure_zero_old_potential_negative_radius {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (Q : GeneralReference.ReferenceCylinder n) (a : ℝ) (ha : 0 < a)
    (T : ℝ) (hT : T ∈ Ioo Q.bottom Q.top) (x0 : Space n) (ρ : ℝ)
    (hρ : ρ < 0)
    (hF : HilbertVec.toVec '' Metric.closedBall (HilbertVec.ofVec x0) ρ ⊆ Q.domain.carrier) :
    let F := HilbertVec.toVec '' Metric.closedBall (HilbertVec.ofVec x0) ρ
    let d : GeneralReference.CapacityDatum n :=
      { Q with
        height := a
        height_pos := ha
        compactSet := F ×ˢ ({T} : Set ℝ)
        isCompact := by
          change IsCompact
            ((HilbertVec.toVec '' Metric.closedBall (HilbertVec.ofVec x0) ρ) ×ˢ ({T} : Set ℝ))
          let f : HilbertVec n → Space n := HilbertVec.continuousLinearEquivVec n
          have hf : f = HilbertVec.toVec := by
            funext y
            rfl
          rw [← hf]
          exact ((isCompact_closedBall (HilbertVec.ofVec x0) ρ).image
            (HilbertVec.continuousLinearEquivVec n).continuous).prod isCompact_singleton
        subset := by
          rintro ⟨x,t⟩ ⟨hx,ht⟩
          have ht' : t = T := ht
          subst t
          exact ⟨hF hx, hT⟩ }
    (GeneralReference.parabolicCapacity hn p hp d).toReal = a * (volume F).toReal := by
  classical
  let F : Set (Space n) :=
    HilbertVec.toVec '' Metric.closedBall (HilbertVec.ofVec x0) ρ
  have hball : Metric.closedBall (HilbertVec.ofVec x0) ρ = ∅ := by
    ext y
    simp only [Metric.mem_closedBall, Set.mem_empty_iff_false]
    constructor
    · intro hy
      have hdist : 0 ≤ dist y (HilbertVec.ofVec x0) := dist_nonneg
      linarith
    · intro hy
      cases hy
  have hFempty : F = ∅ := by
    simp [F, hball]
  have hFraw :
      HilbertVec.toVec '' Metric.closedBall (HilbertVec.ofVec x0) ρ = ∅ := by
    simp [hball]
  have hFcompact : IsCompact F := by
    dsimp [F]
    exact (isCompact_closedBall (HilbertVec.ofVec x0) ρ).image
      (HilbertVec.continuousLinearEquivVec n).continuous
  have hK :
      ({ Q with
        height := a
        height_pos := ha
        compactSet := F ×ˢ ({T} : Set ℝ)
        isCompact := hFcompact.prod isCompact_singleton,
        subset := by
          rintro ⟨x,t⟩ ⟨hx,ht⟩
          have ht' : t = T := ht
          subst t
          exact ⟨hF hx, hT⟩ } : GeneralReference.CapacityDatum n).compactSet = ∅ := by
    simp [hFempty]
  have hzero := PParabolic.GeneralReference.potential_measure_capacity_eq_zero_of_empty hn p hp _ hK
  dsimp only
  rw [hzero.2.2]
  simp [hFraw]

end PParabolic.Internal.TierC.CapacityTimeSlice
