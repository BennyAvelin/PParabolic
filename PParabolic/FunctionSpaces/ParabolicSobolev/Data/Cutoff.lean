/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.ParabolicSobolev.Data.SmoothCutoff
public import PParabolic.FunctionSpaces.ParabolicSobolev.Data.CutoffBounds
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity


@[expose] public section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace Wiener.Resolutivity

/-- The cutoff polynomial construction from the source, with one compact spatial
support valid at every time and uniform bounds on the source interval. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Resolutivity.exists_spaceTime_polynomial_cutoff
    {n : ℕ} (p : PParabolic.Exponent) (_hn : 1 ≤ n)
    (x : PParabolic.Space n) (r T : ℝ) (_hr : 0 < r) (_hT : 0 < T)
    (P : MvPolynomial (Fin n ⊕ Unit) ℝ) :
    ∃ G : PParabolic.Space n × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) G ∧
      (∃ K : Set (PParabolic.Space n), IsCompact K ∧
        ∀ t y, y ∉ K → G (y,t) = 0) ∧
      (∀ᶠ z in 𝓝ˢ (closure ({y : PParabolic.Space n | PParabolic.spatialLength (y - x) < r}) ×ˢ Icc (0 : ℝ) T),
        G z = MvPolynomial.eval (Sum.elim z.1 (fun _ => z.2)) P) ∧
      (∃ C₀ C₁ C₂ C₃ : ℝ,
        (0 ≤ C₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ C₃) ∧
        (∀ z, z.2 ∈ Icc (0 : ℝ) T → ‖G z‖ ≤ C₀) ∧
        (∀ z, z.2 ∈ Icc (0 : ℝ) T →
          ‖PParabolic.HilbertVec.ofVec
            (fun i => fderiv ℝ G z (PParabolic.FunctionSpaces.Internal.basisVec i, 0))‖ ≤ C₁) ∧
        (∀ z, z.2 ∈ Icc (0 : ℝ) T →
          ‖fderiv ℝ G z (0, 1)‖ ≤ C₂) ∧
        (∀ t, t ∈ Icc (0 : ℝ) T →
          ∫ y, ‖PParabolic.HilbertVec.ofVec
            (fun i => fderiv ℝ G (y,t) (PParabolic.FunctionSpaces.Internal.basisVec i, 0))‖ ^ p.val
              ∂volume ≤ C₃)) := by
  obtain ⟨χ, G, K, C₀, C₁, C₂, C₃, hχ, hχc, hχone, hG, hproduct,
      hproductNear, hK, hKts, hKzero, hGbound, hGgrad, hGtime,
      hC, henergy, _henergyExact⟩ :=
    PParabolic.FunctionSpaces.Internal.Resolutivity.exists_spaceTime_polynomial_cutoff_bounds p _hn x r T _hT P
  exact ⟨G, hG, ⟨K, hK, hKzero⟩, hproductNear,
    ⟨C₀, C₁, C₂, C₃, hC, hGbound, hGgrad, hGtime, henergy⟩⟩

/-- A smooth space-time function can be cut off in space to a smooth function with compact
spatial support that agrees with it near `closure B(x, r) × [0, T]`; the spatial cutoff in Step 1
of the proof of `lem:r-data`. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Resolutivity.exists_spaceTime_smooth_cutoff
    {n : ℕ} (x : PParabolic.Space n) (r T : ℝ)
    {G₁ : PParabolic.Space n × ℝ → ℝ} (hG₁ : ContDiff ℝ (⊤ : ℕ∞) G₁) :
    ∃ G : PParabolic.Space n × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) G ∧
      (∃ K : Set (PParabolic.Space n), IsCompact K ∧
        ∀ t y, y ∉ K → G (y,t) = 0) ∧
      (∀ᶠ z in 𝓝ˢ (closure ({y : PParabolic.Space n | PParabolic.spatialLength (y - x) < r}) ×ˢ Icc (0 : ℝ) T),
        G z = G₁ z) := by
  obtain ⟨χ, hχ, hχcompact, hχone⟩ :=
    PParabolic.FunctionSpaces.Internal.exists_smooth_cutoff_near_ball_closure x r
  refine ⟨fun z => χ z.1 * G₁ z, (hχ.comp contDiff_fst).mul hG₁,
    ⟨tsupport χ, hχcompact.isCompact, ?_⟩, ?_⟩
  · intro t y hy
    change χ y * G₁ (y, t) = 0
    rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  · apply eventually_nhdsSet_iff_forall.mpr
    intro z hz
    have hχlocal : ∀ᶠ y in 𝓝 z.1, χ y = 1 :=
      (eventually_nhdsSet_iff_forall.mp hχone) z.1 hz.1
    have hχlift : ∀ᶠ w in 𝓝 z, χ w.1 = 1 :=
      continuous_fst.continuousAt.tendsto.eventually hχlocal
    filter_upwards [hχlift] with w hw
    rw [hw, one_mul]

end Wiener.Resolutivity
