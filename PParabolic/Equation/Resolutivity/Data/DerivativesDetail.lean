/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Equation.Resolutivity.Data.DifferenceQuotients
public import PParabolic.Equation.Resolutivity.Data.DirectionalBound
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Data
end Wiener.Resolutivity.Data


/-!
The representatives are the coordinate difference quotient limits of the
clamped extension.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology ContDiff NNReal

namespace Wiener.Resolutivity.Data

private theorem clampedTimeRealLipschitz_detail (T : ℝ) :
    LipschitzWith 1 (fun t : ℝ => min (max t 0) T) := by
  simpa [min_comm] using (LipschitzWith.id.max_const 0).const_min T

private theorem clampedTimeLipschitz_detail {T : ℝ} (hT : 0 < T) :
    LipschitzWith 1 (PParabolic.Equation.Internal.Resolutivity.Data.clampedTime hT) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  change dist (min (max s 0) T) (min (max t 0) T) ≤
    (1 : ℝ≥0) * dist s t
  simpa only [NNReal.coe_one] using
    (clampedTimeRealLipschitz_detail T).dist_le_mul s t

private theorem temporalDifferenceQuotient_abs_le_detail
    {n : ℕ} {T Lt : ℝ} (hT : 0 < T) (hLt : 0 ≤ Lt)
    (F : PParabolic.Space n × Icc (0 : ℝ) T → ℝ)
    (htime : ∀ x s t, dist (F (x, s)) (F (x, t)) ≤ Lt * dist s t)
    (z : PParabolic.Space n × ℝ) (k : ℕ) :
    |PParabolic.Equation.Internal.Resolutivity.Data.temporalForwardDifferenceQuotient (PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F) k z| ≤ Lt := by
  let δ : ℝ := 1 / ((k : ℝ) + 1)
  have hδ : 0 < δ := by positivity
  have hclamp :
      dist (PParabolic.Equation.Internal.Resolutivity.Data.clampedTime hT (z.2 + δ)) (PParabolic.Equation.Internal.Resolutivity.Data.clampedTime hT z.2) ≤ δ := by
    calc
      dist (PParabolic.Equation.Internal.Resolutivity.Data.clampedTime hT (z.2 + δ)) (PParabolic.Equation.Internal.Resolutivity.Data.clampedTime hT z.2) ≤
          (1 : ℝ≥0) * dist (z.2 + δ) z.2 :=
        (clampedTimeLipschitz_detail hT).dist_le_mul (z.2 + δ) z.2
      _ = δ := by
        simp only [NNReal.coe_one, one_mul, Real.dist_eq]
        rw [show z.2 + δ - z.2 = δ by ring, abs_of_pos hδ]
  have hnum :
      |F (z.1, PParabolic.Equation.Internal.Resolutivity.Data.clampedTime hT (z.2 + δ)) -
          F (z.1, PParabolic.Equation.Internal.Resolutivity.Data.clampedTime hT z.2)| ≤ Lt * δ := by
    have hsource := htime z.1 (PParabolic.Equation.Internal.Resolutivity.Data.clampedTime hT (z.2 + δ))
      (PParabolic.Equation.Internal.Resolutivity.Data.clampedTime hT z.2)
    calc
      _ = dist (F (z.1, PParabolic.Equation.Internal.Resolutivity.Data.clampedTime hT (z.2 + δ)))
          (F (z.1, PParabolic.Equation.Internal.Resolutivity.Data.clampedTime hT z.2)) := by rw [Real.dist_eq]
      _ ≤ Lt * dist (PParabolic.Equation.Internal.Resolutivity.Data.clampedTime hT (z.2 + δ)) (PParabolic.Equation.Internal.Resolutivity.Data.clampedTime hT z.2) := hsource
      _ ≤ Lt * δ := mul_le_mul_of_nonneg_left hclamp hLt
  have hquot : PParabolic.Equation.Internal.Resolutivity.Data.temporalForwardDifferenceQuotient (PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F) k z =
      (F (z.1, PParabolic.Equation.Internal.Resolutivity.Data.clampedTime hT (z.2 + δ)) -
        F (z.1, PParabolic.Equation.Internal.Resolutivity.Data.clampedTime hT z.2)) / δ := by
    simp [PParabolic.Equation.Internal.Resolutivity.Data.temporalForwardDifferenceQuotient, PParabolic.Equation.Internal.Resolutivity.Data.forwardDifferenceQuotient,
      PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension, δ]
  rw [hquot, abs_div, abs_of_pos hδ]
  exact (div_le_iff₀ hδ).2 hnum

/-- Jointly Borel representatives of the spatial and time derivatives, with the weak
identities and bounds for those quotient-limit fields. -/
theorem _root_.PParabolic.Equation.Internal.Resolutivity.Data.jointly_borel_spatial_time_derivatives {n : ℕ} {T Lx Lt : ℝ}
    (hT : 0 < T) (hLx : 0 ≤ Lx) (hLt : 0 ≤ Lt)
    (F : PParabolic.Space n × Icc (0 : ℝ) T → ℝ)
    (hF : Continuous F)
    (hsp : ∀ t x y, dist (F (x, t)) (F (y, t)) ≤
      Lx * ‖PParabolic.HilbertVec.ofVec (x - y)‖)
    (htime : ∀ x s t, dist (F (x, s)) (F (x, t)) ≤ Lt * dist s t) :
    let Fbar := PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F
    let a := PParabolic.Equation.Internal.Resolutivity.Data.spatialDifferenceQuotientLimit Fbar
    let b := PParabolic.Equation.Internal.Resolutivity.Data.temporalDifferenceQuotientLimit Fbar
    Measurable a ∧ Measurable b ∧
    (∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)), ‖a z‖ ≤ Lx) ∧
    (∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)), |b z| ≤ Lt) ∧
    (∀ t : Icc (0 : ℝ) T, ∀ i : Fin n,
      PParabolic.FunctionSpaces.Internal.HasWeakPartialDerivOn Set.univ i (fun x => F (x, t))
        (fun x => a (x, t) i)) ∧
    (∀ φ : PParabolic.Space n × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ (Set.univ : Set (PParabolic.Space n)) ×ˢ Ioo (0 : ℝ) T →
      (∫ z, Fbar z * fderiv ℝ φ z (0, 1)
        ∂(volume : Measure (PParabolic.Space n × ℝ))) =
        -(∫ z, b z * φ z ∂(volume : Measure (PParabolic.Space n × ℝ)))) ∧
    (∀ D : Set (PParabolic.Space n), IsOpen D → Bornology.IsBounded D →
      MemLp a (⊤ : ENNReal) (volume.restrict (D ×ˢ Ioo (0 : ℝ) T)) ∧
      MemLp b (⊤ : ENNReal) (volume.restrict (D ×ˢ Ioo (0 : ℝ) T))) := by
  let Fbar : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F
  let a : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := PParabolic.Equation.Internal.Resolutivity.Data.spatialDifferenceQuotientLimit Fbar
  let b : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.Resolutivity.Data.temporalDifferenceQuotientLimit Fbar
  dsimp only
  have hDQ := PParabolic.Equation.Internal.Resolutivity.Data.difference_quotients_borel_weak_derivatives
    hT hLx hLt F hF hsp htime
  have hDir := PParabolic.Equation.Internal.Resolutivity.Data.directional_difference_quotients_and_sharp_bound
    hT hLx hLt F hF hsp htime
  rcases hDQ with ⟨haMeas, hbMeas, _hFbar, _hspLimit, hspWeak,
    htimeLimit, htimeWeak⟩
  have haBound : ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)), ‖a z‖ ≤ Lx :=
    hDir.2.2.1
  have hbBound : ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)), |b z| ≤ Lt := by
    filter_upwards [htimeLimit] with z hz
    have hnorm : Tendsto
        (fun k => ‖PParabolic.Equation.Internal.Resolutivity.Data.temporalForwardDifferenceQuotient Fbar k z‖) atTop
        (𝓝 ‖b z‖) := hz.norm
    have hq : ∀ k, ‖PParabolic.Equation.Internal.Resolutivity.Data.temporalForwardDifferenceQuotient Fbar k z‖ ≤ Lt := by
      intro k
      simpa only [Real.norm_eq_abs, Fbar] using
        Wiener.Resolutivity.Data.temporalDifferenceQuotient_abs_le_detail hT hLt F htime z k
    have hle : ‖b z‖ ≤ Lt :=
      le_of_tendsto hnorm (Filter.Eventually.of_forall hq)
    simpa only [Real.norm_eq_abs] using hle
  refine ⟨haMeas, hbMeas, haBound, hbBound, hspWeak, ?_, ?_⟩
  · intro φ hφ hcompact hsupport
    simpa only [Fbar, b] using htimeWeak φ hφ hcompact hsupport
  · intro D hD _hDbdd
    let S : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo (0 : ℝ) T
    have hS : MeasurableSet S := (hD.prod isOpen_Ioo).measurableSet
    have haBoundS : ∀ᵐ z ∂(volume.restrict S), ‖a z‖ ≤ Lx := by
      exact (ae_restrict_iff' hS).2 <| haBound.mono fun _ hz _ => hz
    have hbBoundS : ∀ᵐ z ∂(volume.restrict S), |b z| ≤ Lt := by
      exact (ae_restrict_iff' hS).2 <| hbBound.mono fun _ hz _ => hz
    constructor
    · exact memLp_top_of_bound haMeas.aestronglyMeasurable Lx haBoundS
    · exact memLp_top_of_bound hbMeas.aestronglyMeasurable Lt hbBoundS

end Wiener.Resolutivity.Data
