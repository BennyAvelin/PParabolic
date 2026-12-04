/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Perron.Resolutivity.Argument.FCorrectionInterface
import PParabolic.Perron.Resolutivity.Argument.FPositiveSource
import Mathlib.Order.Filter.Defs
import PParabolic.Perron.Resolutivity.Argument.NegativeApproximationValueLimits
import PParabolic.Perron.Resolutivity.Argument.NegativeApproximationBarriers
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Argument
end Wiener.Resolutivity.Argument


@[expose] public section

open Wiener Wiener.Resolutivity.Obstacle MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace Wiener.Resolutivity.Argument

/-- The actual decreasing negative source values vanish outside the source
open set, so their pointwise infimum representatives do as well. -/
theorem _root_.PParabolic.Perron.Internal.Resolutivity.Argument.negative_f7c_outside_zero
    {n : ℕ} (p : PParabolic.Exponent) (d : PParabolic.ShiftedObstacleData n p) (Θ : Set (PParabolic.Space n × ℝ))
    (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d) (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d)
    (Cen Cst : ℝ) (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (h30 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalClaims p n Cen Cst F ∧
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalSmoothPin p n F R ∧ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalRegularizedClaims p n R)
    (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d) (hW : W = PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F)
    (H : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ns : ℕ → ℕ) 
    (h6a : PParabolic.Perron.Internal.Resolutivity.Argument.positiveLimitBody d W c.minusH c.ψ D.gradient c.h c.M c.ρ H)
    (h6d : StrictMono ns ∧
      PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundBody d W c.minusH (fun j => c.ψ (ns j)) D.gradient H)
    (hc : PParabolic.Perron.Internal.Resolutivity.Argument.initialCorrectionChoicesBody d Θ D c) :
    (∀ j, ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      z ∉ Θ →
        sInf (Set.range fun m =>
          PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1 z) = 0 ∧
        Tendsto (fun m => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1 z)
          atTop (𝓝 0)) ∧
    (∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      z ∉ Θ →
        sInf (Set.range fun m =>
          PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2 z) = 0 ∧
        Tendsto (fun m => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2 z)
          atTop (𝓝 0)) := by
  have _hsourceLimits := PParabolic.Perron.Internal.Resolutivity.Argument.negative_f7a_value_limits p d Θ D c Cen Cst F R h30 W hW H ns h6a h6d hc
  have hbar := PParabolic.Perron.Internal.Resolutivity.Argument.negative_c12b_barriers p d Θ D c Cen Cst F R h30 W hW H ns h6a h6d hc
  rcases hc with ⟨_, _, _, _, hcut, _⟩
  rcases hcut with ⟨_, _, _, _, hρ, _, _, _⟩
  have hρzero (m : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∉ Θ) : c.ρ (ns m) z = 0 := by
    have hsupport : tsupport (c.ρ (ns m)) ⊆ Θ := (hρ (ns m)).2.2.2.1
    by_contra hne
    apply hz
    exact hsupport (subset_tsupport (f := c.ρ (ns m)) hne)
  have hzero₁ (j m : ℕ) : ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      z ∉ Θ → PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1 z = 0 := by
    filter_upwards [hbar j m] with z hz
    intro hzΘ
    have hρz := hρzero m z hzΘ
    have hnonneg : 0 ≤ PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1 z := by
      have h := hz.1
      rw [hρz] at h
      simpa using h
    exact le_antisymm hz.2.1 hnonneg
  have hzero₂ (m : ℕ) : ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      z ∉ Θ → PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2 z = 0 := by
    filter_upwards [hbar 0 m] with z hz
    intro hzΘ
    have hρz := hρzero m z hzΘ
    have hnonneg : 0 ≤ PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2 z := by
      have h := hz.2.2.2.1
      rw [hρz] at h
      simpa using h
    exact le_antisymm hz.2.2.2.2.1 hnonneg
  have hzero₁all (j : ℕ) : ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      z ∉ Θ → ∀ m, PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1 z = 0 := by
    filter_upwards [ae_all_iff.mpr (fun m => hzero₁ j m)] with z hz
    intro hzΘ m
    exact hz m hzΘ
  have hzero₂all : ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      z ∉ Θ → ∀ m, PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2 z = 0 := by
    filter_upwards [ae_all_iff.mpr hzero₂] with z hz
    intro hzΘ m
    exact hz m hzΘ
  refine ⟨?_, ?_⟩
  · intro j
    filter_upwards [hzero₁all j] with z hz
    intro hzΘ
    have hrange : Set.range (fun m =>
        PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1 z) = ({0} : Set ℝ) := by
      ext x
      simp only [Set.mem_range, Set.mem_singleton_iff]
      constructor
      · rintro ⟨m, rfl⟩
        exact hz hzΘ m
      · intro hx
        subst x
        exact ⟨0, hz hzΘ 0⟩
    rw [hrange]
    constructor
    · simp
    · have hseq : (fun m => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1 z) =
          fun _ => (0 : ℝ) := funext (hz hzΘ)
      rw [hseq]
      exact tendsto_const_nhds
  · filter_upwards [hzero₂all] with z hz
    intro hzΘ
    have hrange : Set.range (fun m =>
        PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2 z) = ({0} : Set ℝ) := by
      ext x
      simp only [Set.mem_range, Set.mem_singleton_iff]
      constructor
      · rintro ⟨m, rfl⟩
        exact hz hzΘ m
      · intro hx
        subst x
        exact ⟨0, hz hzΘ 0⟩
    rw [hrange]
    constructor
    · simp
    · have hseq : (fun m => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2 z) =
          fun _ => (0 : ℝ) := funext (hz hzΘ)
      rw [hseq]
      exact tendsto_const_nhds

end Wiener.Resolutivity.Argument
end
