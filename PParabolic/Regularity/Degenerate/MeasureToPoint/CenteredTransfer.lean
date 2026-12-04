/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.MeasureToPoint.BackwardConclusion
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Degenerate
end Wiener.LocalEnergy.Degenerate

/-! The centered transfer with explicit constants. -/
public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Wiener.LocalEnergy.Degenerate

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_measureToPoint_centered_threshold (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (a M : ℝ) (ha : 0 < a) (ha1 : a < 1) (hM : 0 < M) :
    ∃ ν : ℝ, 0 < ν ∧ ν < 1 ∧
      ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      ∀ (x₀ : PParabolic.Space n) (t₀ r μ : ℝ), 0 < r →
      closure (PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder x₀ t₀ r p) ⊆ U →
      ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p U u G →
      (∀ᵐ y ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder x₀ t₀ r p), μ ≤ u y) →
      volume {y | y ∈ PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder x₀ t₀ r p ∧ u y ≤ μ+M} ≤
        ENNReal.ofReal ν * volume (PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder x₀ t₀ r p) →
      ∀ᵐ y ∂volume.restrict
        (PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder x₀ t₀ (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointCenteredFactor p*r) p), μ+a*M ≤ u y := by
  obtain ⟨νb,hνb,hνb1,hback⟩ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_measureToPoint_backward n hn p a M ha ha1 hM
  let ν := (1/2:ℝ)^((n:ℝ)+p.val)*νb/2
  have hd : 0 < (n:ℝ)+p.val := add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) p.pos
  have hρ0 : 0 < (1/2:ℝ)^((n:ℝ)+p.val) := Real.rpow_pos_of_pos (by norm_num) _
  have hρ1 : (1/2:ℝ)^((n:ℝ)+p.val) < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hd
  have hν : 0 < ν := div_pos (mul_pos hρ0 hνb) (by norm_num)
  have hν1 : ν < 1 := by
    have h := mul_le_of_le_one_left hνb.le hρ1.le
    dsimp only [ν]
    linarith only [h,hνb1]
  refine ⟨ν,hν,hν1,?_⟩
  intro U hU x₀ t₀ r μ hr hQ u G hu hfloor hsmall
  let R := r/2
  let τ := t₀+Real.rpow (3*r/8) p.val/2
  have hR : 0 < R := div_pos hr (by norm_num)
  have houter : closure (PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder x₀ τ R p) ⊆ PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder x₀ t₀ r p :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPoint_shifted_outer_closure_subset p x₀ t₀ hr
  have houter' : PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder x₀ τ R p ⊆ PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder x₀ t₀ r p :=
    subset_closure.trans houter
  have hQsmall : closure (PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder x₀ τ R p) ⊆ U :=
    houter.trans (subset_closure.trans hQ)
  have hfloorSmall : ∀ᵐ y ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder x₀ τ R p), μ ≤ u y :=
    (Measure.absolutelyContinuous_of_le (Measure.restrict_mono_set volume houter')).ae_le hfloor
  have hrad0 : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius 0 = 1 := by norm_num [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius]
  have hlevel0 : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLevel μ M a 0 = μ+M := by
    dsimp only [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLevel]
    simp only [pow_zero,div_one]
    ring
  have hQ0 : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardNestedCylinder x₀ τ R p 0 =
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x₀ τ R p := by
    simp only [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardNestedCylinder,PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder,hrad0,mul_one]
  have hlow : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLowSet x₀ τ R p u μ M a 0 ⊆
      {y | y ∈ PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder x₀ t₀ r p ∧ u y ≤ μ+M} := by
    intro y hy
    have hyQ : y ∈ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x₀ τ R p := by rw [← hQ0]; exact hy.1
    have hyCentered : y ∈ PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder x₀ τ R p :=
      ⟨hyQ.1,hyQ.2.1,hyQ.2.2.trans (lt_add_of_pos_right _ (Real.rpow_pos_of_pos hR _))⟩
    have hlevel := hy.2
    rw [hlevel0] at hlevel
    exact ⟨houter' hyCentered,hlevel.le⟩
  have hratio : volume (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x₀ τ R p) =
      ENNReal.ofReal ((1/2:ℝ)^((n:ℝ)+p.val)/2) * volume (PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder x₀ t₀ r p) := by
    have h := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPoint_backward_centered_volume_ratio p x₀ t₀ τ hr (by norm_num : (0:ℝ)<1/2)
    simpa only [show r*(1/2:ℝ) = r/2 by ring,Real.rpow_eq_pow] using h
  have hmass : ENNReal.ofReal ν*volume (PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder x₀ t₀ r p) =
      ENNReal.ofReal νb*volume (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardNestedCylinder x₀ τ R p 0) := by
    rw [hQ0,hratio,← mul_assoc,← ENNReal.ofReal_mul hνb.le]
    congr 1
    congr 1
    dsimp only [ν]
    ring
  have hsmallBack : volume (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLowSet x₀ τ R p u μ M a 0) ≤
      ENNReal.ofReal νb*volume (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardNestedCylinder x₀ τ R p 0) :=
    (measure_mono hlow).trans (hsmall.trans_eq hmass)
  have h := hback U hU x₀ τ R μ hR hQsmall u G hu hfloorSmall hsmallBack
  have hwidth : 3*R/4 = 3*r/8 := by dsimp only [R]; ring
  rw [hwidth] at h
  exact (Measure.absolutelyContinuous_of_le (Measure.restrict_mono_set volume
    (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPoint_centered_inner_subset p x₀ t₀ hr))).ae_le h

end Wiener.LocalEnergy.Degenerate
