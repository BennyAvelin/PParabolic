/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- Applies full-range regularity to the Dirichlet replacement sequence. -/
module
public import PParabolic.Equation.Weak.OpenDomain
import PParabolic.Obstacle.Resolutivity.Dirichlet.FullRangeRegularity
import PParabolic.Obstacle.Resolutivity.Regularity.FullRangeRegularity
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Perron
end Wiener.Resolutivity.Perron

public section
noncomputable section

open Set MeasureTheory
open Wiener.LocalEnergy.Weak

namespace Wiener.Resolutivity.Perron

/-- Each solution is its own unique continuous representative, and full-range
regularity gives them one common modulus on each compact
subset. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Perron.dp12_common_compact_modulus_and_representatives
    {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {Ω : Set (PParabolic.Space n × ℝ)} (hΩ : IsOpen Ω)
    (M : ℝ) (hM : 0 ≤ M)
    (u : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hu : ∀ j, ContinuousOn (u j) Ω ∧ PParabolic.IsWeakSolution p Ω (u j))
    (hbound : ∀ j z, z ∈ Ω → |u j z| ≤ M) :
    ∃ v : ℕ → PParabolic.Space n × ℝ → ℝ,
      (∀ j, ContinuousOn (v j) Ω ∧
        v j =ᵐ[volume.restrict Ω] u j) ∧
      (∀ j x, x ∈ Ω → v j x = u j x) ∧
      (∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ Ω →
        ∀ ε : ℝ, 0 < ε →
          ∃ δ : ℝ, 0 < δ ∧
            ∀ j x, x ∈ E → ∀ y, y ∈ E →
              dist x y < δ → |u j x - u j y| < ε) := by
  have hboundAE : ∀ j, ∀ᵐ z ∂volume.restrict Ω, |u j z| ≤ M := by
    intro j
    rw [ae_restrict_iff' hΩ.measurableSet]
    filter_upwards with z hz
    exact hbound j z hz
  have hlocal :
      ∀ j, ∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ Ω →
        ∃ M' : ℝ, 0 ≤ M' ∧
          ∀ᵐ z ∂volume.restrict E, |u j z| ≤ M' := by
    intro j E hE hEΩ
    refine ⟨M, hM, ?_⟩
    exact ae_mono (Measure.restrict_mono hEΩ le_rfl) (hboundAE j)
  obtain ⟨_, hfamily⟩ :=
    PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dd37_full_range_continuous_representative.{0}
      hn p Ω hΩ (u 0) (hu 0).2 (hlocal 0)
  have hrep : ∀ j, ∃ w : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn w Ω ∧ w =ᵐ[volume.restrict Ω] u j := by
    intro j
    obtain ⟨hsingle, _⟩ :=
      PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dd37_full_range_continuous_representative.{0}
        hn p Ω hΩ (u j) (hu j).2 (hlocal j)
    obtain ⟨w, hw, hwae, _⟩ := hsingle
    exact ⟨w, hw, hwae⟩
  let v : ℕ → PParabolic.Space n × ℝ → ℝ := fun j => Classical.choose (hrep j)
  have hv (j : ℕ) :
      ContinuousOn (v j) Ω ∧ v j =ᵐ[volume.restrict Ω] u j :=
    Classical.choose_spec (hrep j)
  obtain ⟨_, ⟨_, ⟨hUnique, _⟩⟩⟩ :=
    PParabolic.Obstacle.Internal.Resolutivity.Regularity.boundedHomogeneousRegularity_full_range hn p
  have hpointwise : ∀ j x, x ∈ Ω → v j x = u j x := by
    intro j x hx
    exact hUnique Ω hΩ (u j) (v j) (u j) (hv j).1 (hv j).2 (hu j).1
      Filter.EventuallyEq.rfl x hx
  refine ⟨v, hv, hpointwise, ?_⟩
  intro E hE hEΩ ε hε
  obtain ⟨vE, hvE, hmodulus⟩ :=
    hfamily ℕ u (fun j => (hu j).2) hlocal E Ω hE hEΩ hΩ subset_rfl
      M hM hboundAE
  obtain ⟨δ, hδ, hmod⟩ := hmodulus ε hε
  refine ⟨δ, hδ, ?_⟩
  intro j x hx y hy hxy
  have hsame : ∀ z ∈ Ω, vE j z = v j z := by
    intro z hz
    exact (hvE j).2.2 (v j) (hv j).1 (hv j).2 z hz
  calc
    |u j x - u j y| = |vE j x - vE j y| := by
      rw [← hpointwise j x (hEΩ hx), ← hsame x (hEΩ hx),
        ← hpointwise j y (hEΩ hy), ← hsame y (hEΩ hy)]
    _ < ε := hmod j x hx y hy hxy

end Wiener.Resolutivity.Perron
