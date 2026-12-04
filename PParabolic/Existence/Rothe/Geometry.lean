/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Data
import Mathlib.MeasureTheory.Measure.OpenPos
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Geometry and measure facts for the Rothe cylinder. -/

@[expose] public section
open MeasureTheory
noncomputable section

namespace Wiener.Existence.Rothe

open Wiener.Resolutivity.Obstacle Set

/-- Product measure on the evolution cylinder. -/
abbrev _root_.PParabolic.Existence.Rothe.productMeasure {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :=
  (PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)

/-- Translation identifies the spatial source domain with its Euclidean ball. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.domain_eq_translate_ball {n : ℕ} (center : PParabolic.Space n) (radius : ℝ) :
    PParabolic.Existence.Resolutivity.Obstacle.cDataDomain center radius = (fun x : PParabolic.Space n => x + center) '' PParabolic.euclideanBall radius := by
  ext x
  constructor
  · intro hx
    refine ⟨x - center, hx, ?_⟩
    simp
  · rintro ⟨z, hz, rfl⟩
    simpa [PParabolic.Existence.Resolutivity.Obstacle.cDataDomain] using hz

/-- The evolution spatial domain is bounded. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.domain_bounded {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    Bornology.IsBounded d.D := by
  change Bornology.IsBounded (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain d.center d.radius)
  rw [PParabolic.Existence.Internal.Existence.Rothe.domain_eq_translate_ball]
  exact (LipschitzWith.mk_one (fun x y : PParabolic.Space n => by simp)).isBounded_image
    (PParabolic.Analysis.isBounded_euclideanBall d.radius)

/-- The evolution cylinder is bounded and has compact closure. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.cylinder_bounded {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    Bornology.IsBounded d.Q := by
  change Bornology.IsBounded (d.D ×ˢ Ioo 0 d.T)
  exact (PParabolic.Existence.Internal.Existence.Rothe.domain_bounded d).prod (Metric.isBounded_Ioo 0 d.T)

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.cylinder_closure_compact {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    IsCompact (closure d.Q) :=
  (PParabolic.Existence.Internal.Existence.Rothe.cylinder_bounded d).isCompact_closure

/-- A continuous scalar field on the closed evolution cylinder has a uniform bound. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.continuous_norm_bound_of_closure {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (f : PParabolic.Space n × ℝ → ℝ)
    (hf : ContinuousOn f (closure d.Q)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ closure d.Q, ‖f y‖ ≤ C := by
  let g : PParabolic.Space n × ℝ → ℝ := fun y => ‖f y‖
  have hg : ContinuousOn g (closure d.Q) := hf.norm
  have himage : IsCompact (g '' closure d.Q) :=
    (PParabolic.Existence.Internal.Existence.Rothe.cylinder_closure_compact d).image_of_continuousOn hg
  obtain ⟨C, hC⟩ := himage.bddAbove
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro y hy
  have hmem : g y ∈ g '' closure d.Q := ⟨y, hy, rfl⟩
  exact (hC hmem).trans (le_max_left _ _)

/-- The evolution cylinder is open. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.cylinder_open {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) : IsOpen d.Q := by
  change IsOpen (d.D ×ˢ Ioo 0 d.T)
  exact (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius).prod isOpen_Ioo

/-- Product Lebesgue measure on the evolution cylinder agrees with restricted volume. -/
theorem _root_.PParabolic.Existence.Rothe.cylinder_measure_eq {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    volume.restrict d.Q = PParabolic.Existence.Rothe.productMeasure d := by
  change volume.restrict (d.D ×ˢ Ioo 0 d.T) =
    (PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)
  rw [PParabolic.FunctionSpaces.spatialMeasure, PParabolic.FunctionSpaces.timeMeasure, Measure.prod_restrict,
    ← Measure.volume_eq_prod]

/-- The evolution spatial domain has positive measure. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.domain_measure_pos {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    0 < volume d.D := by
  have hopenpos : Measure.IsOpenPosMeasure (volume : Measure (PParabolic.Space n)) :=
    (MeasureTheory.isAddHaarMeasure_volume_pi (Fin n)).toIsOpenPosMeasure
  have hne : volume d.D ≠ 0 :=
    hopenpos.open_pos d.D (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) ⟨d.center, by
      change PParabolic.spatialLength (d.center - d.center) < d.radius
      simpa [PParabolic.spatialLength] using d.radius_pos⟩
  exact hne.bot_lt

/-- Restricted volume on the evolution cylinder is finite. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.cylinder_finite {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    IsFiniteMeasure (volume.restrict d.Q) :=
  isFiniteMeasure_restrict.mpr
    ((PParabolic.Existence.Internal.Existence.Rothe.cylinder_bounded d).measure_lt_top (μ := volume)).ne

end Wiener.Existence.Rothe
end
