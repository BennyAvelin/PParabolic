/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.Capacity.ParabolicCapacityEqSup.HeightSourceProfiles
public import PParabolic.Equation.Weak.LocalSobolevCoherence

/-! # Height source energy

The finite-horizon energy realization for source profiles in the parabolic
capacity comparison.
-/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set MeasureTheory Filter
open scoped Topology

namespace PParabolic.Internal.TierC.ParabolicCapacityEqSup


private theorem hasEnergyOn_coherent {n : ℕ} (p : Exponent)
    (D : Set (Space n)) (_hD : IsOpen D) (b T : ℝ)
    (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (hE : Equation.LocalEnergy.Weak.HasEnergyOn p D b T u G) :
    Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
      (PParabolic.spaceTimeCylinder D b T) u G := by
  let Q := PParabolic.spaceTimeCylinder D b T
  refine ⟨?_, ?_⟩
  · have hμ : Equation.LocalEnergy.Weak.cylinderMeasure D b T = volume.restrict Q := by
      rw [Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
      rfl
    exact hμ ▸ hE.gradient_memLp.aestronglyMeasurable
  · intro E hEopen s t hst hc hs
    by_cases hEn : E.Nonempty
    · obtain ⟨x, hx⟩ := hEn
      have hcl : closure (PParabolic.spaceTimeCylinder E s t) =
          closure E ×ˢ Icc s t := by
        rw [PParabolic.spaceTimeCylinder, closure_prod_eq, closure_Ioo hst.ne]
      have hleft : (x,s) ∈ closure (PParabolic.spaceTimeCylinder E s t) := by
        rw [hcl]
        exact ⟨subset_closure hx, left_mem_Icc.mpr hst.le⟩
      have hright : (x,t) ∈ closure (PParabolic.spaceTimeCylinder E s t) := by
        rw [hcl]
        exact ⟨subset_closure hx, right_mem_Icc.mpr hst.le⟩
      have hleftQ := hs hleft
      have hrightQ := hs hright
      have hED : E ⊆ D := by
        intro y hy
        have hmid : s < (s+t)/2 ∧ (s+t)/2 < t := by constructor <;> linarith
        have hpoint : (y,(s+t)/2) ∈ PParabolic.spaceTimeCylinder E s t := ⟨hy,hmid⟩
        exact (hs (subset_closure hpoint)).1
      have hbt : b < s := hleftQ.2.1
      have htT : t < T := hrightQ.2.2
      exact Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict hE hED
        (fun _ hz => ⟨hbt.trans hz.1, hz.2.trans htT⟩)
    · have hEempty : E = ∅ := Set.not_nonempty_iff_eq_empty.mp hEn
      subst E
      have hμ : Equation.LocalEnergy.Weak.cylinderMeasure (∅ : Set (Space n)) s t = 0 := by
        simp only [Equation.LocalEnergy.Weak.cylinderMeasure, Measure.restrict_empty, Measure.zero_prod]
      refine ⟨?_, ?_, ?_⟩
      · rw [hμ]
        exact memLp_measure_zero
      · rw [hμ]
        exact memLp_measure_zero
      · filter_upwards with τ
        intro i φ _ _ _
        simp

/-- Each finite-horizon
zero-trace profile supplies full-domain `HasEnergyOn` data for the one gradient
already fixed by the source class. The source-mass inequality is separate. -/
theorem hasEnergyOn_finite_horizon_of_source_profiles {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (d : GeneralReference.CapacityDatum n)
    (ν : Measure (GeneralReference.continuation d.domain d.bottom))
    (u : Space n × ℝ → ℝ)
    (hA : (ν, u) ∈ sourceFiniteProfileClass p d) :
    ∃ G : Space n × ℝ → HilbertVec n,
      Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
        (GeneralReference.continuation d.domain d.bottom) u G ∧
      ∀ T : ℝ, d.bottom < T →
        Equation.LocalEnergy.Weak.HasEnergyOn p d.domain.carrier d.bottom T u G := by
  rcases (PParabolic.Internal.TierC.ParabolicCapacityEqSup.source_finite_profile_class hn p hp d ν u).mp hA with
    ⟨_hνlocal, _hνregular, _hsupport, _hbound, hlocal,
      ⟨G, hG, _hsource, _htrace, hprofiles⟩⟩
  refine ⟨G, hG, ?_⟩
  intro T hT
  obtain ⟨w, hw, hwu⟩ := hprofiles T hT
  let hD : IsOpen d.domain.carrier := d.domain.geometry.1
  let hbD : Bornology.IsBounded d.domain.carrier := d.domain.geometry.2.2.1
  let Ω := GeneralReference.continuation d.domain d.bottom
  let Q := PParabolic.spaceTimeCylinder d.domain.carrier d.bottom T
  let z : ℝ → PParabolic.Sobolev p hD :=
    fun t => FunctionSpaces.ZeroTraceClass.toSobolev p hD (w t)
  have hz : MemLp z p.q (volume.restrict (Ioo d.bottom T)) :=
    (FunctionSpaces.ZeroTraceClass.toSobolev p hD).toContinuousLinearMap.comp_memLp' hw
  have hzu : ∀ᵐ t ∂volume.restrict (Ioo d.bottom T),
      ((z t).val.fst : Space n → ℝ) =ᵐ[volume.restrict d.domain.carrier]
        fun x => u (x,t) := by
    filter_upwards [hwu] with t ht
    exact ht
  have hmeasU : AEStronglyMeasurable u (volume.restrict Q) := by
    have hQΩ : Q ⊆ Ω := by
      intro y hy
      exact ⟨hy.1,hy.2.1⟩
    exact hlocal.1.mono_measure (Measure.restrict_mono hQΩ le_rfl)
  have hμ : Equation.LocalEnergy.Weak.cylinderMeasure d.domain.carrier d.bottom T =
      volume.restrict Q := by
    rw [Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
    rfl
  obtain ⟨G₀, hE₀⟩ :=
    (Equation.Internal.SobolevFoundations.local_profile_iff_energy p hD hbD
      d.bottom T u (hμ.symm ▸ hmeasU)).mp ⟨z, hz, hzu⟩
  have hQΩ : Q ⊆ Ω := by
    intro y hy
    exact ⟨hy.1,hy.2.1⟩
  have hQopen : IsOpen Q := hD.prod isOpen_Ioo
  have hlocalQ : Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p Q u := by
    refine ⟨hmeasU, ?_⟩
    intro E hEopen s t hst hc hs
    exact hlocal.2 E hEopen s t hst hc (hs.trans hQΩ)
  have hGQ : Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q u G := by
    refine ⟨hG.1.mono_measure (Measure.restrict_mono hQΩ le_rfl), ?_⟩
    intro E hEopen s t hst hc hs
    exact hG.2 E hEopen s t hst hc (hs.trans hQΩ)
  have hG₀Q := hasEnergyOn_coherent p d.domain.carrier hD d.bottom T u G₀ hE₀
  obtain ⟨Gstar, hGstarM, _hGstarEnergy, _hGstarPair, hGstarUnique⟩ :=
    Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p hQopen u hlocalQ
  have hG₀ae : G₀ =ᵐ[volume.restrict Q] G := by
    exact (hGstarUnique G₀ hG₀Q.1 hG₀Q.2).1.symm.trans
      (hGstarUnique G hGQ.1 hGQ.2).1
  have hG₀ae' : G₀ =ᵐ[Equation.LocalEnergy.Weak.cylinderMeasure d.domain.carrier d.bottom T] G := by
    rw [show Equation.LocalEnergy.Weak.cylinderMeasure d.domain.carrier d.bottom T = volume.restrict Q from by
      rw [Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
      rfl]
    exact hG₀ae
  exact Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae hE₀ EventuallyEq.rfl hG₀ae'


end PParabolic.Internal.TierC.ParabolicCapacityEqSup
