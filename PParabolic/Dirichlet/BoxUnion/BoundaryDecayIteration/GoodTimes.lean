/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.Times
import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.Orthant
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section

namespace Wiener.Resolutivity.Dirichlet
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal

/-- An affine reflection preserves both one-sided L¹ slice conditions. -/
private theorem dd34_reflected_good_slice {n : ℕ} (v : PParabolic.Space n × ℝ → ℝ)
    (x : PParabolic.Space n) (r H s : ℝ) (hr : 0 < r)
    (hInt : Integrable (fun y : PParabolic.Space n => v (y,s)) (volume.restrict (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x r)))
    (hTrace : ∀ e : ℝ, 0 < e → ∃ d : ℝ, 0 < d ∧ ∀ h : ℝ, 0 < h → h < d →
      (∫ t in Ioo s (s+h), ∫ y in PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x r, |v (y,t)-v (y,s)|) < e*h) :
    Integrable (fun y : PParabolic.Space n => H-v (y,s)) (volume.restrict (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x r)) ∧
    (∀ e : ℝ, 0 < e → ∃ d : ℝ, 0 < d ∧ ∀ h : ℝ, 0 < h → h < d →
      (∫ t in Ioo s (s+h), ∫ y in PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x r,
        |(H-v (y,t))-(H-v (y,s))|) < e*h) := by
  have hfinite : volume (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x r) ≠ ⊤ := by rw [PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.volume_cube x hr]; exact ENNReal.ofReal_ne_top
  constructor
  · exact (integrableOn_const hfinite).sub hInt
  · intro e he
    obtain ⟨d, hd, h⟩ := hTrace e he
    refine ⟨d, hd, ?_⟩
    intro a ha had
    have heq : (∫ t in Ioo s (s+a), ∫ y in PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x r,
      |(H-v (y,t))-(H-v (y,s))|) =
      (∫ t in Ioo s (s+a), ∫ y in PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x r, |v (y,t)-v (y,s)|) := by
      apply integral_congr_ae
      filter_upwards with t
      apply integral_congr_ae
      filter_upwards with y
      have he : (H-v (y,t))-(H-v (y,s)) = -(v (y,t)-v (y,s)) := by ring
      rw [he, abs_neg]
    rw [heq]
    exact h a ha had

set_option linter.dupNamespace false in
/-- Given the exterior orthant, local Bochner Sobolev regularity and the slice hypotheses on the
fitted compact cylinder, choose an increasing sequence with both reflected slice conditions and
the stated superlevel measure bound for the reflected truncation at each selected time. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_select_reflected_donor_times {n : ℕ} (p : PParabolic.Exponent)
    {Q : Set (PParabolic.Space n × ℝ)} (D : Set (PParabolic.Space n)) (u : PParabolic.Space n × ℝ → ℝ)
    (k : ℝ) (x : PParabolic.Space n) (r H t₀ T rstar : ℝ) (sign : Fin n → ℝ)
    (hr : 0 < r) (hT : 0 < T) (hrstar : r < rstar)
    (hsign : ∀ i, sign i = -1 ∨ sign i = 1)
    (horth : ∀ y : PParabolic.Space n,
      (∀ i, 0 < sign i*(y i-x i) ∧ sign i*(y i-x i) < rstar) → y ∉ D)
    (hLocal : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p Q
      (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k))
    (hLeb : (fun (Q' : Set (PParabolic.Space n × ℝ)) (v' : PParabolic.Space n × ℝ → ℝ) =>
    ∀ (x' : PParabolic.Space n) (r' a' b' : ℝ), 0 < r' → a' < b' →
      Metric.closedBall x' r' ×ˢ Set.Icc a' b' ⊆ Q' →
      ∀ᵐ s' ∂(volume : Measure ℝ).restrict (Set.Ioo a' b'),
        Tendsto (fun h : ℝ => (2*h)⁻¹ *
          ∫ t in Set.Ioo (s'-h) (s'+h),
            ∫ x in Metric.closedBall x' r', |v' (x,t)-v' (x,s')|)
          (nhdsWithin 0 (Ioi 0)) (𝓝 0)) Q (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k))
    (hcompact : IsCompact (closure (PParabolic.spaceTimeCylinder
      (Metric.ball x (2*r)) (t₀-2*T) (t₀-T))))
    (hinside : closure (PParabolic.spaceTimeCylinder
      (Metric.ball x (2*r)) (t₀-2*T) (t₀-T)) ⊆ Q)
    (hGood : ∀ {n : ℕ} (p : PParabolic.Exponent) {Q : Set (PParabolic.Space n × ℝ)} (v : PParabolic.Space n × ℝ → ℝ),
      PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p Q v →
      (fun (Q' : Set (PParabolic.Space n × ℝ)) (v' : PParabolic.Space n × ℝ → ℝ) =>
    ∀ (x' : PParabolic.Space n) (r' a' b' : ℝ), 0 < r' → a' < b' →
      Metric.closedBall x' r' ×ˢ Set.Icc a' b' ⊆ Q' →
      ∀ᵐ s' ∂(volume : Measure ℝ).restrict (Set.Ioo a' b'),
        Tendsto (fun h : ℝ => (2*h)⁻¹ *
          ∫ t in Set.Ioo (s'-h) (s'+h),
            ∫ x in Metric.closedBall x' r', |v' (x,t)-v' (x,s')|)
          (nhdsWithin 0 (Ioi 0)) (𝓝 0)) Q v →
      ∀ (x : PParabolic.Space n) {r a b : ℝ}, 0 < r → a < b →
      IsCompact (closure (PParabolic.spaceTimeCylinder (Metric.ball x (2*r)) a b)) →
      closure (PParabolic.spaceTimeCylinder (Metric.ball x (2*r)) a b) ⊆ Q →
      ∀ᵐ s ∂(volume : Measure ℝ).restrict (Ioo a b),
        Integrable (fun y : PParabolic.Space n => v (y,s)) (volume.restrict (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x r)) ∧
        (∀ e : ℝ, 0 < e → ∃ d : ℝ, 0 < d ∧ ∀ h : ℝ, 0 < h → h < d →
          (∫ t in Ioo s (s+h), ∫ y in PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x r, |v (y,t)-v (y,s)|) < e*h)) :
    (volume (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x r ∩ {y : PParabolic.Space n |
      ∀ i, 0 < sign i*(y i-x i) ∧ sign i*(y i-x i) < rstar})).toReal =
        (1/2:ℝ)^n * (volume (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x r)).toReal ∧
    ∃ s : ℕ → ℝ, StrictMono s ∧ Tendsto s atTop (𝓝 (t₀-T)) ∧
      ∀ m, t₀-2*T < s m ∧ s m < t₀-T ∧
        Integrable (fun y : PParabolic.Space n => H-PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k (y,s m))
          (volume.restrict (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x r)) ∧
        (∀ e : ℝ, 0 < e → ∃ d : ℝ, 0 < d ∧ ∀ h : ℝ, 0 < h → h < d →
          (∫ t in Ioo (s m) (s m+h), ∫ y in PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x r,
            |(H-PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k (y,t))-
              (H-PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k (y,s m))|) < e*h) ∧
        (1/2:ℝ)^(n+1) * (volume (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x r)).toReal ≤
          volume.real (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x r ∩ {y | H ≤ H-PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k (y,s m)}) := by
  refine ⟨PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_exterior_orthant_measure x hr rstar hrstar sign hsign, ?_⟩
  have hab : t₀-2*T < t₀-T := by linarith
  have hgood := hGood p (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k) hLocal hLeb x hr hab hcompact hinside
  obtain ⟨s, hmono, hlim, hs⟩ := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_select_good_times hT (by ring) _ hgood
  refine ⟨s, hmono, hlim, ?_⟩
  intro m
  obtain ⟨hl, hu, hi, ht⟩ := hs m
  have href := Wiener.Resolutivity.Dirichlet.dd34_reflected_good_slice (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k) x r H (s m) hr hi ht
  exact ⟨hl,hu,href.1,href.2,PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_orthant_positive_donor x hr sign hsign D rstar hrstar horth u k H (s m)⟩

end Wiener.Resolutivity.Dirichlet
