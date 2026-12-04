/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialGlobalRieszSpatial
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open Wiener.LocalEnergy.Weak Wiener.Comparison
open scoped ENNReal Topology
namespace Wiener.Necessity

/-- Assuming the finite-horizon stabilization hypothesis `hstable`, the
zero-extended potential has a global coherent gradient realizing the Riesz
identity for every smooth test supported before `T`. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.compactPotential_horizon_riesz_glue {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (d : PParabolic.CapacityDatum n) (T : ℝ)
    (hT : T < d.top) (μ : Measure (PParabolic.Space n × ℝ))
    (hstable : ∃ R₀ : ℝ, ∀ e : PParabolic.CapacityDatum n,
      e.compactSet = d.compactSet → e.height = d.height → e.bottom = d.bottom →
      R₀ ≤ e.radius → T < e.top →
      (∀ z, z.2 ≤ T →
        (z.2 ≤ d.bottom ∨ z.1 ∉ PParabolic.euclideanBall e.radius →
          (if z.2 ≤ d.bottom then 0 else (PParabolic.euclideanBall d.radius).indicator
            (fun x => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d)
              (x,z.2)).toReal) z.1) = 0) ∧
        (d.bottom < z.2 → z.1 ∈ PParabolic.euclideanBall e.radius →
          (if z.2 ≤ d.bottom then 0 else (PParabolic.euclideanBall d.radius).indicator
            (fun x => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d)
              (x,z.2)).toReal) z.1) =
            (PParabolic.balayage p e.radius e.bottom (PParabolic.Capacity.obstacle e) z).toReal)) ∧
      Measure.map (Subtype.val : PParabolic.Capacity.cylinder e → PParabolic.Space n × ℝ)
        (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p (Or.inr hp) e) = μ) :
    let P : PParabolic.Space n × ℝ → ℝ := fun z => if z.2 ≤ d.bottom then 0 else
      (PParabolic.euclideanBall d.radius).indicator
        (fun x => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d)
          (x,z.2)).toReal) z.1
    ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Set.univ P G ∧
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule Set.univ,
        tsupport φ.val ⊆ Set.univ ×ˢ Iio T →
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val) (volume.restrict Set.univ) ∧
        (∫ z in Set.univ, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val z) = ∫ z, φ.val z ∂μ := by
  classical
  dsimp only
  let P : PParabolic.Space n × ℝ → ℝ := fun z => if z.2 ≤ d.bottom then 0 else
    (PParabolic.euclideanBall d.radius).indicator
      (fun x => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d)
        (x,z.2)).toReal) z.1
  obtain ⟨G,hG,hInt⟩ := PParabolic.Capacity.Internal.Necessity.compactPotential_global_coherent_gradient hn p hp d
  have hlocal := PParabolic.Capacity.Internal.Necessity.compactPotential_global_localSobolev hn p hp d
  obtain ⟨R₀,hR₀⟩ := hstable
  let U : Set (PParabolic.Space n × ℝ) := Set.univ ×ˢ Iio T
  have hU : IsOpen U := isOpen_univ.prod isOpen_Iio
  have hUuniv : U ⊆ Set.univ := subset_univ U
  have hlocalU : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p U P := by
    refine ⟨hlocal.1.mono_measure (Measure.restrict_mono hUuniv le_rfl), ?_⟩
    intro D hD b c hbc hc hs
    exact hlocal.2 D hD b c hbc hc (hs.trans hUuniv)
  have hGU : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U P G := by
    refine ⟨hG.1.mono_measure (Measure.restrict_mono hUuniv le_rfl), ?_⟩
    intro D hD b c hbc hc hs
    exact hG.2 D hD b c hbc hc (hs.trans hUuniv)
  refine ⟨G,hG,?_⟩
  intro φ hφU
  have hlen : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm,PParabolic.HilbertVec.ofVecL_apply] using
      (PParabolic.HilbertVec.ofVecL n).continuous.norm
  obtain ⟨B,hB⟩ := (φ.property.2.1.image (hlen.comp continuous_fst)).bddAbove
  let R := max (max d.radius R₀) B + 1
  have hdR : d.radius ≤ R := by dsimp [R]; linarith [le_max_left d.radius R₀,le_max_left (max d.radius R₀) B]
  have hR₀R : R₀ ≤ R := by dsimp [R]; linarith [le_max_right d.radius R₀,le_max_left (max d.radius R₀) B]
  have hBR : B < R := by dsimp [R]; linarith [le_max_right (max d.radius R₀) B]
  let e : PParabolic.CapacityDatum n := { d with
    radius := R
    radius_pos := d.radius_pos.trans_le hdR
    subset := by
      intro z hz
      have hz' := d.subset hz
      exact ⟨hz'.1.trans_le hdR,hz'.2⟩ }
  have heData := hR₀ e rfl rfl rfl hR₀R hT
  let V : PParabolic.Space n × ℝ → ℝ := fun z => if z.2 ≤ e.bottom then 0 else
    (PParabolic.euclideanBall e.radius).indicator
      (fun x => (PParabolic.balayage p e.radius e.bottom (PParabolic.Capacity.obstacle e)
        (x,z.2)).toReal) z.1
  have hPV (z : PParabolic.Space n × ℝ) (hz : z ∈ U) : P z = V z := by
    have hs := heData.1 z hz.2.le
    by_cases ht : z.2 ≤ d.bottom
    · simp [P,V,e,ht]
    · by_cases hx : z.1 ∈ PParabolic.euclideanBall e.radius
      · have hP := hs.2 (lt_of_not_ge ht) hx
        change P z = (PParabolic.balayage p e.radius e.bottom (PParabolic.Capacity.obstacle e) z).toReal at hP
        simpa only [V, if_neg (show ¬ z.2 ≤ e.bottom by simpa [e] using ht),
          indicator_of_mem hx] using hP
      · have hP := hs.1 (Or.inr hx)
        change P z = 0 at hP
        simpa only [V, if_neg (show ¬ z.2 ≤ e.bottom by simpa [e] using ht),
          indicator_of_notMem hx] using hP
  obtain ⟨H,hH,hHrep⟩ := PParabolic.Capacity.Internal.Necessity.compactPotential_global_riesz_spatial hn p hp e
  have hHU : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U P H := by
    refine ⟨hH.1.mono_measure (Measure.restrict_mono hUuniv le_rfl), ?_⟩
    intro D hD b c hbc hc hs
    have he := hH.2 D hD b c hbc hc (hs.trans hUuniv)
    apply (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := he) _ EventuallyEq.rfl)
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
    filter_upwards [ae_restrict_mem (hD.prod isOpen_Ioo).measurableSet] with z hz
    exact (hPV z (hs (subset_closure hz))).symm
  obtain ⟨J,_hJm,_hJE,_hJi,huniq⟩ :=
    PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p hU P hlocalU
  have hJG := (huniq G hGU.1 hGU.2).1
  have hJH := (huniq H hHU.1 hHU.2).1
  have hGH : G =ᵐ[volume.restrict U] H := hJG.symm.trans hJH
  have hpair : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val =ᵐ[volume.restrict U]
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V H φ.val := by
    filter_upwards [hGH,ae_restrict_mem hU.measurableSet] with z hzG hzU
    simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,hPV z hzU,hzG]
  have hφe : tsupport φ.val ⊆ PParabolic.euclideanBall e.radius ×ˢ Iio e.top := by
    intro z hz
    have hzB : PParabolic.spatialLength z.1 ≤ B := hB ⟨z,hz,rfl⟩
    have hzT := (hφU hz).2
    exact ⟨hzB.trans_lt hBR,hzT.trans hT⟩
  have hzeroP (z : PParabolic.Space n × ℝ) (hz : z ∉ U) : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val z = 0 :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p P G φ.val (fun h => hz (hφU h))
  have hzeroV (z : PParabolic.Space n × ℝ) (hz : z ∉ U) : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V H φ.val z = 0 :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p V H φ.val (fun h => hz (hφU h))
  refine ⟨hInt φ,?_⟩
  calc
    (∫ z in Set.univ, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val z) =
        ∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val z := by
          rw [Measure.restrict_univ, ← setIntegral_eq_integral_of_forall_compl_eq_zero hzeroP]
    _ = ∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V H φ.val z := integral_congr_ae hpair
    _ = ∫ z in Set.univ, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V H φ.val z := by
          rw [Measure.restrict_univ, setIntegral_eq_integral_of_forall_compl_eq_zero hzeroV]
    _ = ∫ z, φ.val z ∂μ := by
      have h := (hHrep φ hφe).2
      rw [heData.2] at h
      exact h

end Wiener.Necessity
end
