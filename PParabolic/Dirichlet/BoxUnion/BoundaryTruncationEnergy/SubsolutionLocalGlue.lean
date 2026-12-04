/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.OpenDomain
import PParabolic.Equation.Weak.Affine.AddConstant
import Mathlib.Topology.Compactness.Lindelof
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak


public section
noncomputable section
open Set MeasureTheory Filter
namespace Wiener.LocalEnergy.Weak

theorem _root_.PParabolic.Dirichlet.Internal.LocalEnergy.Weak.subsolution_of_compact_local_data {n : ℕ} (p : PParabolic.Exponent)
    (Ω : Set (PParabolic.Space n × ℝ)) (_hΩ : IsOpen Ω)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hlocal : ∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ Ω →
      ∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧ K ⊆ V ∧ V ⊆ Ω ∧
        PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p V u ∧
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p V u G ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule V, (∀ z, 0 ≤ φ.val z) →
          (∫ z in V, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ z) ≤ 0) :
    PParabolic.IsWeakSubsolution p Ω u ∧ PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω u G := by
  classical
  have hex : ∀ x : Ω, ∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧ (x : PParabolic.Space n × ℝ) ∈ V ∧ V ⊆ Ω ∧
      PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p V u ∧ PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p V u G := by
    intro x
    obtain ⟨V,hV,hx,hVΩ,hu,hG,_⟩ := hlocal {x.val} isCompact_singleton (singleton_subset_iff.mpr x.property)
    exact ⟨V,hV,hx (by simp),hVΩ,hu,hG⟩
  choose V hVo hxV hVΩ hVu hVG using hex
  have hwhole : Ω ⊆ ⋃ x : Ω, V x := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,hxV ⟨x,hx⟩⟩
  obtain ⟨s,hs,hsub⟩ := (HereditarilyLindelofSpace.isLindelof Ω).elim_countable_subcover V hVo hwhole
  let I := s
  let : Countable I := hs.to_subtype
  have hcover : Ω = ⋃ i : I, V i.val := by
    apply subset_antisymm
    · intro x hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hsub hx)
      obtain ⟨his,hxV⟩ := mem_iUnion.mp hi
      exact mem_iUnion.mpr ⟨⟨i,his⟩,hxV⟩
    · exact iUnion_subset (fun i => hVΩ i.val)
  have hu : AEStronglyMeasurable u (volume.restrict Ω) := by
    rw [hcover]
    exact aestronglyMeasurable_iUnion_iff.mpr (fun i => (hVu i.val).1)
  have hg : AEStronglyMeasurable G (volume.restrict Ω) := by
    rw [hcover]
    exact aestronglyMeasurable_iUnion_iff.mpr (fun i => (hVG i.val).1)
  have hp : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p Ω u := by
    refine ⟨hu, ?_⟩
    intro D hD b T hbT hc hDQ
    obtain ⟨V',_hV',hKV,_hV'Ω,hu',_hG',_hs⟩ := hlocal (closure (PParabolic.spaceTimeCylinder D b T)) hc hDQ
    exact hu'.2 D hD b T hbT hc hKV
  have hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω u G := by
    refine ⟨hg, ?_⟩
    intro D hD b T hbT hc hDQ
    obtain ⟨V',_hV',hKV,_hV'Ω,_hu',hG',_hs⟩ := hlocal (closure (PParabolic.spaceTimeCylinder D b T)) hc hDQ
    exact hG'.2 D hD b T hbT hc hKV
  refine ⟨⟨hp,G,hG,?_⟩,hG⟩
  intro φ hφ
  obtain ⟨V',_hV',hKV,_hV'Ω,_hu',_hG',hs⟩ := hlocal (tsupport φ.val) φ.property.2.1 φ.property.2.2
  let φ' : PParabolic.Analysis.smoothTestSubmodule V' := ⟨φ.val,φ.property.1,φ.property.2.1,hKV⟩
  have hh := hs φ' hφ
  have heqΩ : (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z) = ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u G φ.val (fun hm => hz (φ.property.2.2 hm))
  have heqV : (∫ z in V', PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z) = ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u G φ.val (fun hm => hz (hKV hm))
  rw [heqΩ, ← heqV]
  exact hh

end Wiener.LocalEnergy.Weak
end
