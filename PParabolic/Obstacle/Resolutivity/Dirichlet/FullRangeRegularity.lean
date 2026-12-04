/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
public import PParabolic.Equation.Weak.OpenDomain
import PParabolic.Obstacle.Resolutivity.Regularity.FullRangeRegularity
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section

open Set MeasureTheory
open Wiener.LocalEnergy.Weak
open Wiener.Resolutivity.Regularity

namespace Wiener.Resolutivity.Dirichlet

private theorem weakSolution_restrict_open {n : ℕ} {p : PParabolic.Exponent}
    {U V : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    (hVU : V ⊆ U) (hu : PParabolic.IsWeakSolution p U u) : PParabolic.IsWeakSolution p V u := by
  obtain ⟨hLocal, G, hG, heq⟩ := hu
  have hLocalV : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p V u := by
    refine ⟨hLocal.1.mono_measure (Measure.restrict_mono hVU le_rfl), ?_⟩
    intro D hD b T hb hcyl hsub
    exact hLocal.2 D hD b T hb hcyl (hsub.trans hVU)
  have hGV : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p V u G := by
    refine ⟨hG.1.mono_measure (Measure.restrict_mono hVU le_rfl), ?_⟩
    intro D hD b T hb hcyl hsub
    exact hG.2 D hD b T hb hcyl (hsub.trans hVU)
  refine ⟨hLocalV, G, hGV, ?_⟩
  intro φ
  let ψ : PParabolic.Analysis.smoothTestSubmodule U :=
    ⟨φ.val, φ.property.1, φ.property.2.1, φ.property.2.2.trans hVU⟩
  have hV :
      (∫ z in V, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z) =
        ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
      p u G φ.val (fun hm => hz (φ.property.2.2 hm))
  have hU :
      (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ.val z) =
        ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
      p u G φ.val (fun hm => hz (hVU (φ.property.2.2 hm)))
  rw [hV, ← hU]
  exact heq ψ

/-- Full-range continuous representative and common local modulus for weak
solutions on the cylinder. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dd37_full_range_continuous_representative
    {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → ℝ) (hu : PParabolic.IsWeakSolution p U u)
    (hLocalBound : ∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ U →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ z ∂volume.restrict E, |u z| ≤ M) :
    (∃ v : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn v U ∧ v =ᵐ[volume.restrict U] u ∧
        ∀ w : PParabolic.Space n × ℝ → ℝ,
          ContinuousOn w U → w =ᵐ[volume.restrict U] u →
            ∀ x ∈ U, v x = w x) ∧
    (∀ (ι : Type*) (uι : ι → PParabolic.Space n × ℝ → ℝ),
      (∀ i, PParabolic.IsWeakSolution p U (uι i)) →
      (_hLocalι : ∀ i, ∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ U →
        ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ z ∂volume.restrict E, |uι i z| ≤ M) →
      ∀ (E V : Set (PParabolic.Space n × ℝ)), IsCompact E → E ⊆ V → IsOpen V → V ⊆ U →
      ∀ M : ℝ, 0 ≤ M →
        (∀ i, ∀ᵐ z ∂volume.restrict V, |uι i z| ≤ M) →
      ∃ vι : ι → PParabolic.Space n × ℝ → ℝ,
        (∀ i, ContinuousOn (vι i) U ∧
          vι i =ᵐ[volume.restrict U] uι i ∧
          ∀ w : PParabolic.Space n × ℝ → ℝ,
            ContinuousOn w U → w =ᵐ[volume.restrict U] uι i →
              ∀ x ∈ U, vι i x = w x) ∧
        ∀ ε : ℝ, 0 < ε →
        ∃ δ : ℝ, 0 < δ ∧
          ∀ i, ∀ x ∈ E, ∀ y ∈ E, dist x y < δ → |vι i x - vι i y| < ε) := by
  obtain ⟨hreg, ⟨hrepresentative, ⟨hunique, _⟩⟩⟩ :=
    PParabolic.Obstacle.Internal.Resolutivity.Regularity.boundedHomogeneousRegularity_full_range hn p
  constructor
  · obtain ⟨v, hv, hvae, _hsolution⟩ := hrepresentative U hU u hu hLocalBound
    refine ⟨v, hv, hvae, ?_⟩
    intro w hwC hwAE
    exact hunique U hU u v w hv hvae hwC hwAE
  · intro ι uι huι _hLocalι E V hE hEV hV hVU M hM hBound
    classical
    have hrep (i : ι) : ∃ v : PParabolic.Space n × ℝ → ℝ,
        ContinuousOn v U ∧ v =ᵐ[volume.restrict U] uι i ∧
          ∀ w : PParabolic.Space n × ℝ → ℝ,
            ContinuousOn w U → w =ᵐ[volume.restrict U] uι i →
              ∀ x ∈ U, v x = w x := by
      obtain ⟨v, hv, hvae, _⟩ := hrepresentative U hU (uι i) (huι i) (_hLocalι i)
      refine ⟨v, hv, hvae, ?_⟩
      intro w hwC hwAE
      exact hunique U hU (uι i) v w hv hvae hwC hwAE
    let vι : ι → PParabolic.Space n × ℝ → ℝ := fun i => Classical.choose (hrep i)
    have hvι (i : ι) : ContinuousOn (vι i) U ∧
        vι i =ᵐ[volume.restrict U] uι i ∧
        ∀ w : PParabolic.Space n × ℝ → ℝ,
          ContinuousOn w U → w =ᵐ[volume.restrict U] uι i →
            ∀ x ∈ U, vι i x = w x := Classical.choose_spec (hrep i)
    refine ⟨vι, hvι, ?_⟩
    intro ε hε
    obtain ⟨δ, hδ, hmodulus⟩ := hreg.2.1 V hV E hE hEV M hM ε hε
    refine ⟨δ, hδ, ?_⟩
    intro i x hx y hy hxy
    obtain ⟨w, hwae, hwP, hwmod⟩ := hmodulus (uι i)
      (Wiener.Resolutivity.Dirichlet.weakSolution_restrict_open hVU (huι i)) (hBound i)
    have hsame : ∀ z ∈ V, w z = vι i z :=
      hunique V hV (uι i) w (vι i) hwP.1 hwae
        ((hvι i).1.mono hVU)
        (ae_mono (Measure.restrict_mono hVU le_rfl) (hvι i).2.1)
    calc
      |vι i x - vι i y| = |w x - w y| := by
        rw [← hsame x (hEV hx), ← hsame y (hEV hy)]
      _ < ε := hwmod x hx y hy hxy

end Wiener.Resolutivity.Dirichlet
