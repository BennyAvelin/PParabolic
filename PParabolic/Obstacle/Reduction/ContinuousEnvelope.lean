/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.Geometry.ComparisonTopology
public import PParabolic.GeneralReference.Balayage
public import PParabolic.Supersolutions.Majorants
public import PParabolic.Obstacle.Reduction.BoundedReduction
public import PParabolic.Capacity.ReductionAndPenaltyConvergence

import PParabolic.Capacity.Capacity.BoundedReductionEnvelope
import PParabolic.Obstacle.Capacity.SuperToWeak
import PParabolic.Supersolutions.Comparison.TranslationRestriction

/-! Finite bounds and representative properties for continuous-obstacle balayage reductions. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open Set Filter
open scoped Topology ENNReal

namespace PParabolic.GeneralReference

private theorem admissible_radius {n : ℕ}
    {U : Set (Space n × ℝ)} (hU : IsOpen U) (z : Space n × ℝ) (hz : z ∈ U) :
    ∃ r : ℝ, 0 < r ∧ Analysis.Internal.Comparison.spaceTimeBall z r ⊆ U := by
  exact Analysis.Internal.Comparison.spaceTimeBall_small z (hU.mem_nhds hz)

private theorem finite_bounds_of_upper_bound {n : ℕ}
    (p : Exponent) (D : GeneralReference.ReferenceDomain n) (b : ℝ)
    (ψ : GeneralReference.ObstacleDatum D b) (a : ℝ) (ha : 0 ≤ a)
    (hψ : ∀ y : Space n × ℝ, ψ.function y ≤ a) :
    ∀ z : GeneralReference.continuation D b,
      (0 : EReal) ≤ GeneralReference.balayage p D b ψ z ∧
        GeneralReference.balayage p D b ψ z ≤ (a : EReal) := by
  let U : Set (Space n × ℝ) := GeneralReference.continuation D b
  have hU : IsOpen U := by
    change IsOpen (D.carrier ×ˢ Ioi b)
    exact D.geometry.1.prod isOpen_Ioi
  have hψU : ∀ y ∈ U, 0 ≤ ψ.function y ∧ ψ.function y ≤ a := by
    intro y hy
    exact ⟨ψ.nonneg y, hψ y⟩
  have hformula := Obstacle.Internal.Comparison.bounded_reduction_source
    p U hU a ha ψ.function hψU
  have hraw_nonneg (y : Space n × ℝ) (hy : y ∈ U) :
      (0 : EReal) ≤ Supersolutions.Comparison.pointwiseReduction p U ψ.function y := by
    change (0 : EReal) ≤
      (⨅ v : Supersolutions.Comparison.pointwiseMajorants p U ψ.function, v.val y)
    apply le_iInf
    intro v
    exact (v.property.2 y hy).1
  have hraw_le (y : Space n × ℝ) (hy : y ∈ U) :
      Supersolutions.Comparison.pointwiseReduction p U ψ.function y ≤ (a : EReal) := by
    change (⨅ v : Supersolutions.Comparison.pointwiseMajorants p U ψ.function, v.val y) ≤ _
    exact iInf_le_of_le ⟨fun _ => (a : EReal), hformula.1.1⟩ le_rfl
  have hreg_minor :=
    (Analysis.Internal.Comparison.lowerRegularization_is_lsc_envelope U hU
      (Supersolutions.Comparison.pointwiseReduction p U ψ.function)).2.1
  intro z
  have hz : z.val ∈ U := z.property
  have hnonneg : (0 : EReal) ≤ GeneralReference.balayage p D b ψ z := by
    change (0 : EReal) ≤ Analysis.Comparison.lowerRegularization U
      (Supersolutions.Comparison.pointwiseReduction p U ψ.function) z.val
    obtain ⟨r, hr, hsub⟩ := admissible_radius hU z.val hz
    refine le_iSup_of_le ⟨r, hr, hsub⟩ ?_
    apply le_iInf
    intro y
    exact hraw_nonneg y.val (hsub y.property)
  have hupper : GeneralReference.balayage p D b ψ z ≤ (a : EReal) := by
    change Analysis.Comparison.lowerRegularization U
      (Supersolutions.Comparison.pointwiseReduction p U ψ.function) z.val ≤ _
    exact (hreg_minor z.val hz).trans (hraw_le z.val hz)
  exact ⟨hnonneg, hupper⟩

/-- (manuscript, `def:reduction`): the literal balayage has pointwise finite nonnegative bounds,
including every supplied nonnegative obstacle upper bound. -/
theorem exists_finite_balayage_bounds {n : ℕ} (_hn : 2 ≤ n) (p : Exponent)
    (_hp : IsWienerExponent n p) (D : GeneralReference.ReferenceDomain n)
    (b : ℝ) (ψ : GeneralReference.ObstacleDatum D b) :
    ∃ a : ℝ, 0 ≤ a ∧
      (∀ y : Space n × ℝ, ψ.function y ≤ a) ∧
      (∀ z : GeneralReference.continuation D b,
        (0 : EReal) ≤ GeneralReference.balayage p D b ψ z ∧
          GeneralReference.balayage p D b ψ z ≤ (a : EReal)) ∧
      (∀ c : ℝ, 0 ≤ c → (∀ y : Space n × ℝ, ψ.function y ≤ c) →
        ∀ z : GeneralReference.continuation D b,
          (0 : EReal) ≤ GeneralReference.balayage p D b ψ z ∧
            GeneralReference.balayage p D b ψ z ≤ (c : EReal)) := by
  obtain ⟨M, hM⟩ := ψ.bounded
  let a : ℝ := max 0 M
  have ha : 0 ≤ a := le_max_left _ _
  have hψa (y : Space n × ℝ) : ψ.function y ≤ a :=
    (hM (mem_range_self y)).trans (le_max_right _ _)
  refine ⟨a, ha, hψa, finite_bounds_of_upper_bound p D b ψ a ha hψa, ?_⟩
  intro c hc hψc
  exact finite_bounds_of_upper_bound p D b ψ c hc hψc

/-- (manuscript, `def:reduction`): one ambient real representative of the literal continuation
balayage is comparison-superparabolic and weak, nonnegative, and bounded by every supplied
obstacle upper bound. -/
theorem exists_bounded_weakSupersolution_eq_balayage {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p)
    (D : GeneralReference.ReferenceDomain n) (b : ℝ)
    (ψ : GeneralReference.ObstacleDatum D b) :
    ∃ u : Space n × ℝ → ℝ,
      (∀ z : GeneralReference.continuation D b,
        (u z.val : EReal) = GeneralReference.balayage p D b ψ z) ∧
      IsSuperparabolic p (GeneralReference.continuation D b) (fun z => (u z : EReal)) ∧
      IsWeakSupersolution p (GeneralReference.continuation D b) u ∧
      (∀ z : GeneralReference.continuation D b, 0 ≤ u z.val) ∧
      (∀ c : ℝ, (∀ y : Space n × ℝ, ψ.function y ≤ c) →
        ∀ z : GeneralReference.continuation D b, u z.val ≤ c) := by
  classical
  let U : Set (Space n × ℝ) := GeneralReference.continuation D b
  have hU : IsOpen U := by
    change IsOpen (D.carrier ×ˢ Ioi b)
    exact D.geometry.1.prod isOpen_Ioi
  obtain ⟨A, hA, hψA, hfinite, hfiniteAll⟩ :=
    exists_finite_balayage_bounds hn p hp D b ψ
  have hψU : ∀ z ∈ U, 0 ≤ ψ.function z ∧ ψ.function z ≤ A := by
    intro z hz
    exact ⟨ψ.nonneg z, hψA z⟩
  have hcanonical :=
    PParabolic.Capacity.Internal.Evolution.Penalty.bounded_reduction_envelope_regularization_source
      p U hU A hA ψ.function hψU
  have hbalEq (z : Space n × ℝ) (hz : z ∈ U) :
      PParabolic.boundedBalayage p U ψ.function A z =
        GeneralReference.balayage p D b ψ ⟨z, hz⟩ := by
    change PParabolic.boundedBalayage p U ψ.function A z =
      Analysis.Comparison.lowerRegularization U
        (Supersolutions.Comparison.pointwiseReduction p U ψ.function) z
    exact hcanonical z hz
  let u : Space n × ℝ → ℝ := fun z =>
    if hz : z ∈ U then (GeneralReference.balayage p D b ψ ⟨z, hz⟩).toReal else 0
  have hcoe (z : Space n × ℝ) (hz : z ∈ U) :
      (u z : EReal) = GeneralReference.balayage p D b ψ ⟨z, hz⟩ := by
    dsimp [u]
    rw [dif_pos hz]
    exact EReal.coe_toReal
      (ne_top_of_le_ne_top (EReal.coe_ne_top A) (hfinite ⟨z, hz⟩).2)
      (ne_of_gt ((EReal.bot_lt_coe 0).trans_le (hfinite ⟨z, hz⟩).1))
  have hrealBounds (c : ℝ) (hc : 0 ≤ c)
      (hψc : ∀ y : Space n × ℝ, ψ.function y ≤ c)
      (z : GeneralReference.continuation D b) :
      0 ≤ u z.val ∧ u z.val ≤ c := by
    have hb := hfiniteAll c hc hψc z
    constructor
    · apply EReal.coe_le_coe_iff.mp
      rw [hcoe z.val z.property]
      simpa only [EReal.coe_zero] using hb.1
    · apply EReal.coe_le_coe_iff.mp
      rw [hcoe z.val z.property]
      exact hb.2
  have hsuperBal : IsSuperparabolic p U (PParabolic.boundedBalayage p U ψ.function A) :=
    (PParabolic.Capacity.Internal.Legacy.Comparison.bounded_reduction_envelope_source
      hn p hp U hU A hA ψ.function hψU).1
  have hsuper : IsSuperparabolic p U (fun z => (u z : EReal)) := by
    apply PParabolic.IsSuperparabolic.congr_on hsuperBal
    intro z hz
    calc
      PParabolic.boundedBalayage p U ψ.function A z =
          GeneralReference.balayage p D b ψ ⟨z, hz⟩ := hbalEq z hz
      _ = (u z : EReal) := (hcoe z hz).symm
  have hlocal : ∀ z ∈ U, ∃ V : Set (Space n × ℝ), V ∈ 𝓝 z ∧
      ∃ M : ℝ, ∀ y ∈ V ∩ U, |u y| ≤ M := by
    intro z hz
    refine ⟨U, hU.mem_nhds hz, A, ?_⟩
    intro y hy
    have hb := hrealBounds A hA hψA ⟨y, hy.2⟩
    rw [abs_of_nonneg hb.1]
    exact hb.2
  have hweak : IsWeakSupersolution p U u :=
    IsSuperparabolic.isWeakSupersolution hn p hp U hU u hsuper hlocal
  refine ⟨u, ?_, hsuper, hweak, ?_, ?_⟩
  · intro z
    exact hcoe z.val z.property
  · intro z
    exact (hrealBounds A hA hψA z).1
  · intro c hψc z
    have hc : 0 ≤ c := (ψ.nonneg (0, 0)).trans (hψc (0, 0))
    exact (hrealBounds c hc hψc z).2

/-- A continuous obstacle lies below its literal lower-regularized full-majorant
infimum, and that infimum lies below every full majorant. -/
theorem obstacle_le_and_le_majorants_of_envelope_formula {n : ℕ} (p : Exponent)
    (Ω : Set (Space n × ℝ)) (hΩ : IsOpen Ω)
    (ψ u : Space n × ℝ → ℝ) (hψ : Continuous ψ)
    (hformula : ∀ z ∈ Ω, (u z : EReal) =
      Analysis.Comparison.lowerRegularization Ω
        (Supersolutions.Comparison.pointwiseReduction p Ω ψ) z) :
    (∀ z ∈ Ω, ψ z ≤ u z) ∧
    (∀ v ∈ Supersolutions.Comparison.pointwiseMajorants p Ω ψ,
      ∀ z ∈ Ω, (u z : EReal) ≤ v z) := by
  have henv := Analysis.Internal.Comparison.lowerRegularization_is_lsc_envelope
    Ω hΩ (Supersolutions.Comparison.pointwiseReduction p Ω ψ)
  constructor
  · intro z hz
    apply EReal.coe_le_coe_iff.mp
    rw [hformula z hz]
    apply henv.2.2 (fun y => (ψ y : EReal))
      (continuous_coe_real_ereal.comp_continuousOn hψ.continuousOn).lowerSemicontinuousOn
      (fun y hy => ?_) z hz
    apply le_iInf
    intro v
    exact (v.property.2 y hy).2
  · intro v hv z hz
    rw [hformula z hz]
    exact (henv.2.1 z hz).trans (iInf_le_of_le
      (⟨v, hv⟩ : Supersolutions.Comparison.pointwiseMajorants p Ω ψ) le_rfl)

end PParabolic.GeneralReference
