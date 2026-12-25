/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.Equation.Weak.RawOpen

import PParabolic.Equation.Weak.SignAndConstants

/-! Locality and representative invariance for weak solutions and local energy. -/

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal

namespace PParabolic

/-- A function that agrees pointwise on an open set with a weak solution is also a weak solution there. -/
theorem IsWeakSolution.congr_on {n : ℕ} {p : Exponent}
    {U : Set (Space n × ℝ)} (hU : IsOpen U)
    (f g : Space n × ℝ → ℝ) (hf : IsWeakSolution p U f)
    (hfg : ∀ z ∈ U, f z = g z) : IsWeakSolution p U g := by
  rcases hf with ⟨hloc, G, hG, heq⟩
  have hAE : f =ᵐ[volume.restrict U] g := by
    filter_upwards [ae_restrict_mem hU.measurableSet] with z hz
    exact hfg z hz
  have hfull (D : Set (Space n)) (hD : IsOpen D) (a b : ℝ)
      (hab : a < b) (hc : IsCompact (closure (spaceTimeCylinder D a b)))
      (hs : closure (spaceTimeCylinder D a b) ⊆ U) :
      Equation.LocalEnergy.Weak.HasEnergyOn p D a b g G := by
    have hμ : Equation.LocalEnergy.Weak.cylinderMeasure D a b =
        (volume : Measure (Space n × ℝ)).restrict
          (spaceTimeCylinder D a b) := by
      change (volume.restrict D).prod (volume.restrict (Set.Ioo a b)) =
        (volume : Measure (Space n × ℝ)).restrict (D ×ˢ Set.Ioo a b)
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    have hAE : f =ᵐ[
        Equation.LocalEnergy.Weak.cylinderMeasure D a b] g := by
      rw [hμ]
      filter_upwards [ae_restrict_mem (hD.measurableSet.prod measurableSet_Ioo)] with z hz
      exact hfg z (hs (subset_closure hz))
    exact Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae
      (h := hG.2 D hD a b hab hc hs) hAE EventuallyEq.rfl
  refine ⟨⟨hloc.1.congr hAE, ?_⟩, G, ⟨hG.1, ?_⟩, ?_⟩
  · intro D hD a b hab hc hs
    obtain ⟨z, hz, hshare⟩ :=
      Equation.LocalEnergy.Weak.HasEnergyOn.Internal.exists_profile
        (h := hfull D hD a b hab hc hs) hD
        (Equation.Internal.Comparison.spatial_bounded_of_compact_cylinder hab hc)
    exact ⟨z, hz, hshare.mono (fun _ h => h.1)⟩
  · intro D hD a b hab hc hs
    exact hfull D hD a b hab hc hs
  · intro φ
    have hEq : Equation.LocalEnergy.Weak.weakIntegrand p f G φ.val =ᵐ[
        volume.restrict U]
        Equation.LocalEnergy.Weak.weakIntegrand p g G φ.val := by
      filter_upwards [hAE] with y hy
      simp only [Equation.LocalEnergy.Weak.weakIntegrand, hy]
    rw [← integral_congr_ae hEq]
    exact heq φ

/-- A coherent spatial gradient for `u` is also coherent for `v` when they agree almost everywhere for the restricted volume on `U`. -/
theorem Equation.LocalEnergy.Weak.HasCoherentSpatialGradient.congr_value_ae
    {n : ℕ} {p : Exponent} {U : Set (Space n × ℝ)} {u v : Space n × ℝ → ℝ}
    {G : Space n × ℝ → HilbertVec n}
    (hG : Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u G)
    (huv : u =ᵐ[volume.restrict U] v) :
    Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U v G := by
  refine ⟨hG.1, ?_⟩
  intro D hD b c hbc hc hclosure
  have hμ : Equation.LocalEnergy.Weak.cylinderMeasure D b c =
      (volume : Measure (Space n × ℝ)).restrict (spaceTimeCylinder D b c) := by
    change (volume.restrict D).prod (volume.restrict (Ioo b c)) =
      (volume : Measure (Space n × ℝ)).restrict (D ×ˢ Ioo b c)
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hEq : u =ᵐ[Equation.LocalEnergy.Weak.cylinderMeasure D b c] v := by
    rw [hμ]
    have hC : spaceTimeCylinder D b c ⊆ U :=
      (subset_closure.trans hclosure)
    exact ae_mono (Measure.restrict_mono hC le_rfl) huv
  exact Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae
    (h := hG.2 D hD b c hbc hc hclosure) hEq EventuallyEq.rfl

/-- Energy on one open time cylinder supplies a coherent gradient on the full
space-time cylinder. -/
theorem Equation.LocalEnergy.Weak.HasEnergyOn.hasCoherentSpatialGradient
    {n : ℕ} (p : Exponent) (D : Set (Space n)) (b c : ℝ)
    (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (hE : Equation.LocalEnergy.Weak.HasEnergyOn p D b c u G) :
    Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
      (spaceTimeCylinder D b c) u G := by
  let Q := spaceTimeCylinder D b c
  refine ⟨?_, ?_⟩
  · have hμ : Equation.LocalEnergy.Weak.cylinderMeasure D b c =
        volume.restrict Q := by
      rw [Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
      rfl
    exact hμ ▸ hE.gradient_memLp.aestronglyMeasurable
  · intro E hEopen s t hst hc hs
    by_cases hEn : E.Nonempty
    · obtain ⟨x, hx⟩ := hEn
      have hcl : closure (spaceTimeCylinder E s t) = closure E ×ˢ Icc s t := by
        rw [spaceTimeCylinder, closure_prod_eq, closure_Ioo hst.ne]
      have hleft : (x, s) ∈ closure (spaceTimeCylinder E s t) := by
        rw [hcl]
        exact ⟨subset_closure hx, left_mem_Icc.mpr hst.le⟩
      have hright : (x, t) ∈ closure (spaceTimeCylinder E s t) := by
        rw [hcl]
        exact ⟨subset_closure hx, right_mem_Icc.mpr hst.le⟩
      have hleftQ := hs hleft
      have hrightQ := hs hright
      have hED : E ⊆ D := by
        intro y hy
        have hmid : s < (s + t) / 2 ∧ (s + t) / 2 < t := by
          constructor <;> linarith
        have hpoint : (y, (s + t) / 2) ∈ spaceTimeCylinder E s t := ⟨hy, hmid⟩
        exact (hs (subset_closure hpoint)).1
      have hbs : b < s := hleftQ.2.1
      have htc : t < c := hrightQ.2.2
      exact Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict hE hED
        (fun _ hz => ⟨hbs.trans hz.1, hz.2.trans htc⟩)
    · have hEempty : E = ∅ := Set.not_nonempty_iff_eq_empty.mp hEn
      subst E
      have hμ : Equation.LocalEnergy.Weak.cylinderMeasure (∅ : Set (Space n)) s t = 0 := by
        simp only [Equation.LocalEnergy.Weak.cylinderMeasure, Measure.restrict_empty,
          Measure.zero_prod]
      refine ⟨?_, ?_, ?_⟩
      · rw [hμ]
        exact memLp_measure_zero
      · rw [hμ]
        exact memLp_measure_zero
      · filter_upwards with τ
        intro i φ _
        simp

/-- Restrict a weak solution on `V` to a subset `W`. -/
theorem IsWeakSolution.restrict_open {n : ℕ} {p : Exponent}
    {V W : Set (Space n × ℝ)} (hWV : W ⊆ V)
    (u : Space n × ℝ → ℝ) (hu : IsWeakSolution p V u) :
    IsWeakSolution p W u := by
  obtain ⟨hlocal, G, hG, heq⟩ := hu
  refine ⟨⟨hlocal.1.mono_measure (Measure.restrict_mono hWV le_rfl), ?_⟩,
    G, ⟨hG.1.mono_measure (Measure.restrict_mono hWV le_rfl), ?_⟩, ?_⟩
  · intro D hD a b hab hcompact hDW
    exact hlocal.2 D hD a b hab hcompact (hDW.trans hWV)
  · intro D hD a b hab hcompact hDW
    exact hG.2 D hD a b hab hcompact (hDW.trans hWV)
  · intro φ
    let Φ : Analysis.smoothTestSubmodule V :=
      ⟨φ.val, φ.property.1, φ.property.2.1, φ.property.2.2.trans hWV⟩
    have hzeroW (z : Space n × ℝ) (hz : z ∉ W) :
        Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z = 0 :=
      Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
        p u G φ.val (fun hzφ => hz (φ.property.2.2 hzφ))
    have hzeroV (z : Space n × ℝ) (hz : z ∉ V) :
        Equation.LocalEnergy.Weak.weakIntegrand p u G Φ.val z = 0 :=
      Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
        p u G Φ.val (fun hzφ => hz (Φ.property.2.2 hzφ))
    have hEq :
        (∫ z in W, Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z ∂volume) =
          ∫ z in V, Equation.LocalEnergy.Weak.weakIntegrand p u G Φ.val z ∂volume := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzeroW,
        setIntegral_eq_integral_of_forall_compl_eq_zero hzeroV]
    rw [hEq]
    exact heq Φ

/-- A coherent spatial gradient for `u` is also coherent for `v` when they agree pointwise on `U`. -/
theorem Equation.LocalEnergy.Weak.HasCoherentSpatialGradient.congr_on
    {n : ℕ} (p : Exponent) (U : Set (Space n × ℝ)) {u v : Space n × ℝ → ℝ}
    {G : Space n × ℝ → HilbertVec n}
    (hG : Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u G)
    (huv : ∀ z ∈ U, u z = v z) :
    Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U v G := by
  refine ⟨hG.1, ?_⟩
  intro D hD a b hab hcompact hsubset
  have hmeas : MeasurableSet (D ×ˢ Ioo a b) := hD.measurableSet.prod measurableSet_Ioo
  have hclosure : closure (spaceTimeCylinder D a b) = closure D ×ˢ Icc a b := by
    rw [spaceTimeCylinder, closure_prod_eq, closure_Ioo hab.ne]
  rw [hclosure] at hsubset
  have hsubset' : closure (spaceTimeCylinder D a b) ⊆ U := by
    rw [hclosure]
    exact hsubset
  have hval : u =ᵐ[Equation.LocalEnergy.Weak.cylinderMeasure D a b] v := by
    rw [Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict,
      ← Measure.volume_eq_prod]
    filter_upwards [ae_restrict_mem hmeas] with z hz
    exact huv z (hsubset ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩)
  exact Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae
    (hG.2 D hD a b hab hcompact hsubset') hval EventuallyEq.rfl

/-- Raw local energy on `U` is preserved under almost-everywhere equality for the restricted volume on `U`. -/
theorem Equation.LocalEnergy.Weak.raw_energy_congr_ae_open
    {n : ℕ} {p : Exponent} {U : Set (Space n × ℝ)}
    {u v : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (h : Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G)
    (huv : u =ᵐ[volume.restrict U] v) :
    Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U v G := by
  refine ⟨h.1.congr huv, h.2.1, ?_⟩
  intro D hD hDc a b hab hDU
  have hC : spaceTimeCylinder D a b ⊆ U := by
    intro z hz
    exact hDU ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩
  have hmeasure : Equation.LocalEnergy.Weak.cylinderMeasure D a b ≤
      volume.restrict U := by
    rw [Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
    exact Measure.restrict_mono hC le_rfl
  have hAE : u =ᵐ[Equation.LocalEnergy.Weak.cylinderMeasure D a b] v :=
    huv.filter_mono (ae_mono hmeasure)
  exact Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae
    (h := h.2.2 D hD hDc a b hab hDU) hAE EventuallyEq.rfl

end PParabolic
