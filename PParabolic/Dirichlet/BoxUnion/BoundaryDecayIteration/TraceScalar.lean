/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.ProductLp
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
namespace Wiener.Resolutivity.Dirichlet
open Set MeasureTheory Filter Wiener
open scoped Topology

theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_centered_to_right (s : ℝ) (f : ℝ → ℝ)
    (hnonneg : ∀ t, 0 ≤ f t) (d₀ : ℝ) (hd₀ : 0 < d₀)
    (hint : IntegrableOn f (Ioo (s-d₀) (s+d₀)))
    (hlim : Tendsto (fun h : ℝ => (2*h)⁻¹ * ∫ t in Ioo (s-h) (s+h), f t)
      (nhdsWithin 0 (Ioi 0)) (𝓝 0)) :
    ∀ e : ℝ, 0 < e → ∃ d : ℝ, 0 < d ∧ ∀ h : ℝ, 0 < h → h < d →
      (∫ t in Ioo s (s+h), f t) < e*h := by
  intro e he
  have hnear : ∀ᶠ h : ℝ in 𝓝[>] 0,
      (2*h)⁻¹ * (∫ t in Ioo (s-h) (s+h), f t) < e/2 := by
    exact hlim.eventually (Iio_mem_nhds (by linarith : (0:ℝ) < e/2))
  rcases Metric.nhdsWithin_basis_ball.mem_iff.mp hnear with ⟨δ,hδ,hδprop⟩
  let d := min δ d₀
  have hd : 0 < d := lt_min hδ hd₀
  refine ⟨d,hd,?_⟩
  intro h hh hsmall
  have hhδ : h < δ := lt_of_lt_of_le hsmall (min_le_left _ _)
  have hhd₀ : h < d₀ := lt_of_lt_of_le hsmall (min_le_right _ _)
  have havg : (2*h)⁻¹ * (∫ t in Ioo (s-h) (s+h), f t) < e/2 := by
    apply hδprop
    exact ⟨by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hh] using hhδ, hh⟩
  have hsub : Ioo (s-h) (s+h) ⊆ Ioo (s-d₀) (s+d₀) := by
    intro t ht
    constructor <;> linarith [ht.1,ht.2]
  have hi : IntegrableOn f (Ioo (s-h) (s+h)) := hint.mono_set hsub
  have hsm : Ioo s (s+h) ⊆ Ioo (s-h) (s+h) := by
    intro t ht
    constructor <;> linarith [ht.1,ht.2]
  have hle : (∫ t in Ioo s (s+h), f t) ≤ ∫ t in Ioo (s-h) (s+h), f t :=
    integral_mono_measure (Measure.restrict_mono hsm le_rfl) (Eventually.of_forall hnonneg) hi
  have hmul := mul_lt_mul_of_pos_left havg (show 0 < 2*h by positivity)
  have hright : (∫ t in Ioo (s-h) (s+h), f t) < e*h := by
    have heq : (2*h) * ((2*h)⁻¹ * (∫ t in Ioo (s-h) (s+h), f t)) =
        ∫ t in Ioo (s-h) (s+h), f t := by field_simp
    nlinarith [hmul, heq]
  linarith
end Wiener.Resolutivity.Dirichlet
