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

namespace Wiener.Resolutivity.Dirichlet

private theorem restrict_weakSolution_open {n : ℕ} {p : PParabolic.Exponent}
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

/-- The source solution has a unique continuous representative on its open
domain, equal to the original solution almost everywhere. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dd37_continuous_representative
    {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → ℝ) (hu : PParabolic.IsWeakSolution p U u)
    (hLocalBound : ∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ U →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ z ∂volume.restrict E, |u z| ≤ M) :
    ∃ v : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn v U ∧ v =ᵐ[volume.restrict U] u ∧
        PParabolic.IsPParabolic p U v ∧
        ∀ w : PParabolic.Space n × ℝ → ℝ,
          ContinuousOn w U → w =ᵐ[volume.restrict U] u →
            ∀ x ∈ U, v x = w x := by
  obtain ⟨_, ⟨hrepresentative, ⟨hunique, _⟩⟩⟩ :=
    PParabolic.Obstacle.Internal.Resolutivity.Regularity.boundedHomogeneousRegularity_full_range hn p
  obtain ⟨v, hv, hvae, hP⟩ := hrepresentative U hU u hu hLocalBound
  exact ⟨v, hv, hvae, hP,
    fun w hwC hwAE => hunique U hU u v w hv hvae hwC hwAE⟩

/-- On a fixed larger open neighborhood, the full-range modulus is selected
from only the structural data and applies uniformly to every eligible family.
The conclusion also includes restriction and representative-identification
properties. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dd37_common_modulus_on_neighborhood
    {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (E V : Set (PParabolic.Space n × ℝ)) (hE : IsCompact E) (hEV : E ⊆ V)
    (hV : IsOpen V)
    (M ε : ℝ) (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U → V ⊆ U →
      ∀ (ι : Type*) (uι : ι → PParabolic.Space n × ℝ → ℝ),
        (∀ i, PParabolic.IsWeakSolution p U (uι i)) →
        (∀ i, ∀ F : Set (PParabolic.Space n × ℝ), IsCompact F → F ⊆ U →
          ∃ M' : ℝ, 0 ≤ M' ∧
            ∀ᵐ z ∂volume.restrict F, |uι i z| ≤ M') →
        (∀ i, ∀ᵐ z ∂volume.restrict V, |uι i z| ≤ M) →
        ∃ (vι wι : ι → PParabolic.Space n × ℝ → ℝ),
          (∀ i, ContinuousOn (vι i) U ∧
            vι i =ᵐ[volume.restrict U] uι i ∧
            PParabolic.IsPParabolic p U (vι i) ∧
            ∀ w : PParabolic.Space n × ℝ → ℝ,
              ContinuousOn w U → w =ᵐ[volume.restrict U] uι i →
                ∀ x ∈ U, vι i x = w x) ∧
          (∀ i, PParabolic.IsWeakSolution p V (uι i)) ∧
          (∀ i, ∀ F : Set (PParabolic.Space n × ℝ), IsCompact F → F ⊆ V →
            ∃ M' : ℝ, 0 ≤ M' ∧
              ∀ᵐ z ∂volume.restrict F, |uι i z| ≤ M') ∧
          (∀ i, ContinuousOn (wι i) V ∧ PParabolic.IsPParabolic p V (wι i) ∧
            wι i =ᵐ[volume.restrict V] uι i) ∧
          (∀ i x, x ∈ V → wι i x = vι i x) ∧
          ∀ i x y, x ∈ E → y ∈ E → dist x y < δ →
            |vι i x - vι i y| < ε := by
  classical
  obtain ⟨hreg, ⟨_, ⟨hunique, _⟩⟩⟩ :=
    PParabolic.Obstacle.Internal.Resolutivity.Regularity.boundedHomogeneousRegularity_full_range hn p
  obtain ⟨δ, hδ, hmodulus⟩ := hreg.2.1 V hV E hE hEV M hM ε hε
  refine ⟨δ, hδ, ?_⟩
  intro U hU hVU ι uι huι hLocalBound hBound
  have hRepU (i : ι) :
      ∃ v : PParabolic.Space n × ℝ → ℝ,
        ContinuousOn v U ∧ v =ᵐ[volume.restrict U] uι i ∧
          PParabolic.IsPParabolic p U v ∧
          ∀ w : PParabolic.Space n × ℝ → ℝ,
            ContinuousOn w U → w =ᵐ[volume.restrict U] uι i →
              ∀ x ∈ U, v x = w x := by
    exact PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dd37_continuous_representative hn p U hU (uι i) (huι i)
      (hLocalBound i)
  let vι : ι → PParabolic.Space n × ℝ → ℝ := fun i => Classical.choose (hRepU i)
  have hvι (i : ι) :
      ContinuousOn (vι i) U ∧
        vι i =ᵐ[volume.restrict U] uι i ∧
          PParabolic.IsPParabolic p U (vι i) ∧
          ∀ w : PParabolic.Space n × ℝ → ℝ,
            ContinuousOn w U → w =ᵐ[volume.restrict U] uι i →
              ∀ x ∈ U, vι i x = w x := Classical.choose_spec (hRepU i)
  have hRepV (i : ι) :
      ∃ w : PParabolic.Space n × ℝ → ℝ,
        ContinuousOn w V ∧ PParabolic.IsPParabolic p V w ∧
          w =ᵐ[volume.restrict V] uι i ∧
          ∀ x ∈ E, ∀ y ∈ E, dist x y < δ → |w x - w y| < ε := by
    obtain ⟨w, hwae, hwP, hwmod⟩ :=
      hmodulus (uι i) (Wiener.Resolutivity.Dirichlet.restrict_weakSolution_open hVU (huι i)) (hBound i)
    exact ⟨w, hwP.1, hwP, hwae, hwmod⟩
  let wι : ι → PParabolic.Space n × ℝ → ℝ := fun i => Classical.choose (hRepV i)
  have hwι (i : ι) :
      ContinuousOn (wι i) V ∧ PParabolic.IsPParabolic p V (wι i) ∧
        wι i =ᵐ[volume.restrict V] uι i ∧
        ∀ x ∈ E, ∀ y ∈ E, dist x y < δ → |wι i x - wι i y| < ε :=
    Classical.choose_spec (hRepV i)
  have hLocalBoundV :
      ∀ i, ∀ F : Set (PParabolic.Space n × ℝ), IsCompact F → F ⊆ V →
        ∃ M' : ℝ, 0 ≤ M' ∧
          ∀ᵐ z ∂volume.restrict F, |uι i z| ≤ M' := by
    intro i F hF hFV
    obtain ⟨M', hM'0, hM'⟩ := hLocalBound i F hF (hFV.trans hVU)
    exact ⟨M', hM'0, hM'⟩
  refine ⟨vι, wι, hvι, ?_, hLocalBoundV, ?_, ?_, ?_⟩
  · intro i
    exact Wiener.Resolutivity.Dirichlet.restrict_weakSolution_open hVU (huι i)
  · intro i
    exact ⟨(hwι i).1, (hwι i).2.1, (hwι i).2.2.1⟩
  · intro i x hx
    exact hunique V hV (uι i) (wι i) (vι i)
      (hwι i).1 (hwι i).2.2.1
      ((hvι i).1.mono hVU)
      (ae_mono (Measure.restrict_mono hVU le_rfl) (hvι i).2.1)
      x hx
  · intro i x y hx hy hxy
    have hxEq := hunique V hV (uι i) (wι i) (vι i)
      (hwι i).1 (hwι i).2.2.1
      ((hvι i).1.mono hVU)
      (ae_mono (Measure.restrict_mono hVU le_rfl) (hvι i).2.1)
    rw [← hxEq x (hEV hx), ← hxEq y (hEV hy)]
    exact (hwι i).2.2.2 x hx y hy hxy

/-- Full-range interior-continuity application of the regularity
result to the original project weak solution and to bounded families. -/
private theorem dd37_full_range_interior_continuity_application
    {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → ℝ) (hu : PParabolic.IsWeakSolution p U u)
    (hLocalBound : ∀ F : Set (PParabolic.Space n × ℝ), IsCompact F → F ⊆ U →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ z ∂volume.restrict F, |u z| ≤ M) :
    (∃ v : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn v U ∧ v =ᵐ[volume.restrict U] u ∧
        PParabolic.IsPParabolic p U v ∧
        ∀ w : PParabolic.Space n × ℝ → ℝ,
          ContinuousOn w U → w =ᵐ[volume.restrict U] u →
            ∀ x ∈ U, v x = w x) ∧
    (∀ (ι : Type*) (uι : ι → PParabolic.Space n × ℝ → ℝ),
      (∀ i, PParabolic.IsWeakSolution p U (uι i)) →
      (∀ i, ∀ F : Set (PParabolic.Space n × ℝ), IsCompact F → F ⊆ U →
        ∃ M' : ℝ, 0 ≤ M' ∧
          ∀ᵐ z ∂volume.restrict F, |uι i z| ≤ M') →
      ∀ (E V : Set (PParabolic.Space n × ℝ)), IsCompact E → E ⊆ V → IsOpen V → V ⊆ U →
      ∀ M : ℝ, 0 ≤ M →
        (∀ i, ∀ᵐ z ∂volume.restrict V, |uι i z| ≤ M) →
      ∀ ε : ℝ, 0 < ε →
        ∃ δ : ℝ, 0 < δ ∧
          ∃ vι : ι → PParabolic.Space n × ℝ → ℝ,
            (∀ i, ContinuousOn (vι i) U ∧
              vι i =ᵐ[volume.restrict U] uι i ∧
              PParabolic.IsPParabolic p U (vι i) ∧
              ∀ w : PParabolic.Space n × ℝ → ℝ,
                ContinuousOn w U → w =ᵐ[volume.restrict U] uι i →
                  ∀ x ∈ U, vι i x = w x) ∧
            ∀ i x y, x ∈ E → y ∈ E → dist x y < δ →
              |vι i x - vι i y| < ε) := by
  refine ⟨PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dd37_continuous_representative hn p U hU u hu hLocalBound, ?_⟩
  intro ι uι huι hLocalι E V hE hEV hV hVU M hM hBound ε hε
  obtain ⟨δ, hδ, hfamily⟩ :=
    PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dd37_common_modulus_on_neighborhood hn p E V hE hEV hV M ε hM hε
  obtain ⟨vι, _wι, hrep, _hweakV, _hLocalV, _hrepV, _heq, hmod⟩ :=
    hfamily U hU hVU ι uι huι hLocalι hBound
  exact ⟨δ, hδ, vι, hrep, hmod⟩

end Wiener.Resolutivity.Dirichlet
