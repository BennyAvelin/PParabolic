/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.Continuation
public import PParabolic.GeneralReference.OfBall
import PParabolic.Analysis.Geometry.ComparisonGeometry

/-! Construction of large-radius capacity data for a compact set. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace PParabolic.GeneralReference

/-- Given a compact enclosure, construct matching ball data at each larger radius with a common finite top and fixed bottom. -/
theorem exists_capacityDatum_ball_of_large_radius {n : ℕ}
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (a : ℝ) (ha : 0 < a) (z : PParabolic.Space n × ℝ) (b₀ : ℝ)
    (hb₀ : ∀ y ∈ K, b₀ < y.2) (hbz : b₀ < z.2) :
    ∃ (r₀ tStar : ℝ), 0 < r₀ ∧ b₀ < tStar ∧
      ∀ R : ℝ, r₀ < R →
        ∃ d : PParabolic.CapacityDatum n,
          d.radius = R ∧ d.bottom = b₀ ∧ d.top = tStar ∧
          d.height = a ∧ d.compactSet = K ∧
          z ∈ PParabolic.GeneralReference.cylinder
            (PParabolic.GeneralReference.ofBall d).toReferenceCylinder ∧
          PParabolic.GeneralReference.continuation
              (PParabolic.GeneralReference.ofBall d).domain d.bottom =
            PParabolic.euclideanBall R ×ˢ Ioi b₀ := by
  obtain ⟨r₀, _bStar, tStar, hr₀, henclose⟩ :=
    PParabolic.Analysis.Comparison.exists_spatial_and_time_bounds_of_isCompact K hK z
  have hzEnclose := henclose z (by simp)
  have hbTop : b₀ < tStar := lt_trans hbz hzEnclose.2.2
  refine ⟨r₀, tStar, hr₀, hbTop, ?_⟩
  intro R hR
  have hRpos : 0 < R := lt_trans hr₀ hR
  let d : PParabolic.CapacityDatum n :=
    { radius := R
      bottom := b₀
      top := tStar
      height := a
      compactSet := K
      radius_pos := hRpos
      bottom_lt_top := hbTop
      height_pos := ha
      isCompact := hK
      subset := by
        intro y hy
        have hyEnclose := henclose y (by simp [hy])
        change y.1 ∈ PParabolic.euclideanBall R ∧ y.2 ∈ Ioo b₀ tStar
        constructor
        · change PParabolic.spatialLength y.1 < R
          exact lt_trans hyEnclose.1 hR
        · exact ⟨hb₀ y hy, hyEnclose.2.2⟩ }
  refine ⟨d, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · change z.1 ∈ PParabolic.euclideanBall R ∧ z.2 ∈ Ioo b₀ tStar
    constructor
    · change PParabolic.spatialLength z.1 < R
      exact lt_trans hzEnclose.1 hR
    · exact ⟨hbz, hzEnclose.2.2⟩
  · change
      PParabolic.euclideanBall d.radius ×ˢ Ioi d.bottom =
        PParabolic.euclideanBall R ×ˢ Ioi b₀
    rw [show d.radius = R by rfl, show d.bottom = b₀ by rfl]

end PParabolic.GeneralReference
