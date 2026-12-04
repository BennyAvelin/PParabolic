/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialGlobalProfile
public import PParabolic.Capacity.IntrinsicCapacity
public import PParabolic.Capacity.Capacity.ReductionRieszSupport
public import PParabolic.Supersolutions.Properties
public import PParabolic.Capacity.CompactGlobalMeasure
public import PParabolic.Analysis.SmoothCompactCutoff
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

/-- The zero extension of the literal compact potential has one coherent
spatial gradient and finite weak pairings on the whole space-time domain. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.compactPotential_global_coherent_gradient {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (d : PParabolic.CapacityDatum n) :
    let P : PParabolic.Space n × ℝ → ℝ := fun z => if z.2 ≤ d.bottom then 0 else
      (PParabolic.euclideanBall d.radius).indicator
        (fun x => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d)
          (x,z.2)).toReal) z.1
    ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Set.univ P G ∧
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule Set.univ,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val) (volume.restrict Set.univ) := by
  dsimp only
  let P : PParabolic.Space n × ℝ → ℝ := fun z => if z.2 ≤ d.bottom then 0 else
    (PParabolic.euclideanBall d.radius).indicator
      (fun x => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d)
        (x,z.2)).toReal) z.1
  obtain ⟨G, hGm, hGE, hInt, _hUnique⟩ :=
    PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p isOpen_univ P
      (PParabolic.Capacity.Internal.Necessity.compactPotential_global_localSobolev hn p hp d)
  refine ⟨G, ⟨hGm, ?_⟩, ?_⟩
  · intro D hD b T hbt hc hs
    exact (hGE D hD b T hbt hc hs).1
  · intro φ
    exact hInt φ.val φ.property.1 φ.property.2.1 φ.property.2.2



/-- The global gradient of the zero-extended compact potential has the actual
finite-cylinder Riesz representation on every test supported in that cylinder. -/
private theorem compactPotential_global_cylinder_riesz {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (d : PParabolic.CapacityDatum n) :
    let P : PParabolic.Space n × ℝ → ℝ := fun z => if z.2 ≤ d.bottom then 0 else
      (PParabolic.euclideanBall d.radius).indicator
        (fun x => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d)
          (x,z.2)).toReal) z.1
    ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Set.univ P G ∧
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.cylinder d),
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val) (volume.restrict Set.univ) ∧
        (∫ z in Set.univ, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val z) =
          ∫ z : PParabolic.Capacity.cylinder d, φ.val z.val ∂
            (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p (Or.inr hp) d) := by
  dsimp only
  let P : PParabolic.Space n × ℝ → ℝ := fun z => if z.2 ≤ d.bottom then 0 else
    (PParabolic.euclideanBall d.radius).indicator
      (fun x => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d)
        (x,z.2)).toReal) z.1
  let V : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  let Q := PParabolic.Capacity.cylinder d
  let U := PParabolic.Capacity.continuation d
  have hQ : IsOpen Q := (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioo
  have hU : IsOpen U := (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi
  have hQU : Q ⊆ U := by
    intro z hz
    exact ⟨hz.1,hz.2.1⟩
  have hPV (z : PParabolic.Space n × ℝ) (hz : z ∈ Q) : P z = V z := by
    simp only [P,V,if_neg (not_le_of_gt hz.2.1),indicator_of_mem hz.1]
  obtain ⟨G,hG,hInt⟩ := PParabolic.Capacity.Internal.Necessity.compactPotential_global_coherent_gradient hn p hp d
  have hGQ : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q V G := by
    refine ⟨hG.1.mono_measure (Measure.restrict_mono (subset_univ Q) le_rfl), ?_⟩
    intro D hD b T hbt hc hs
    have hE := hG.2 D hD b T hbt hc (hs.trans (subset_univ Q))
    apply (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := hE) _ EventuallyEq.rfl)
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
    filter_upwards [ae_restrict_mem (hD.prod isOpen_Ioo).measurableSet] with z hz
    exact hPV z (hs (subset_closure hz))
  have hLocalU : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p U V :=
    (PParabolic.Capacity.Internal.Necessity.compactPotential_properties hn p (Or.inr hp) d).1.1
  have hLocalQ : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p Q V := by
    refine ⟨hLocalU.1.mono_measure (Measure.restrict_mono hQU le_rfl), ?_⟩
    intro D hD b T hbt hc hs
    exact hLocalU.2 D hD b T hbt hc (hs.trans hQU)
  have hspec := PParabolic.Capacity.Internal.Sufficiency.compactReductionFiniteCylinderRieszMeasure_characterization hn p (Or.inr hp) d
  obtain ⟨H,hH,hrep⟩ := hspec.2.2.1.2.2
  refine ⟨G,hG,?_⟩
  intro φ
  let φU : PParabolic.Analysis.smoothTestSubmodule Set.univ :=
    ⟨φ.val,φ.property.1,φ.property.2.1,subset_univ _⟩
  refine ⟨hInt φU, ?_⟩
  have hpair := PParabolic.Capacity.Internal.Capacity.weakPairing_eq_of_coherent_spatial_gradients
    p Q hQ V hLocalQ G H hGQ hH φ
  have hzero (z : PParabolic.Space n × ℝ) (hz : z ∉ Q) : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val z = 0 :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p P G φ.val
      (fun hz' => hz (φ.property.2.2 hz'))
  have hPQ : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val =ᵐ[volume.restrict Q]
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V G φ.val := by
    filter_upwards [ae_restrict_mem hQ.measurableSet] with z hz
    simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,hPV z hz]
  calc
    (∫ z in Set.univ, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val z) =
        ∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val z := by
          rw [Measure.restrict_univ, ← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    _ = ∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V G φ.val z := integral_congr_ae hPQ
    _ = ∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V H φ.val z := hpair
    _ = ∫ z : Q, φ.val z.val ∂
        (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p (Or.inr hp) d) := (hrep φ).2



/-- The global coherent gradient used for the finite-cylinder Riesz identity
vanishes almost everywhere on an actual source-free initial strip. -/
private theorem compactPotential_global_initial_strip {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (d : PParabolic.CapacityDatum n) :
    let P : PParabolic.Space n × ℝ → ℝ := fun z => if z.2 ≤ d.bottom then 0 else
      (PParabolic.euclideanBall d.radius).indicator
        (fun x => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d)
          (x,z.2)).toReal) z.1
    ∃ (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (ε : ℝ),
      0 < ε ∧ PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Set.univ P G ∧
      (∀ z, z.2 < d.bottom + ε → P z = 0) ∧
      G =ᵐ[volume.restrict (Set.univ ×ˢ Set.Iio (d.bottom + ε))] (fun _ => 0) ∧
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.cylinder d),
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val) (volume.restrict Set.univ) ∧
        (∫ z in Set.univ, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val z) =
          ∫ z : PParabolic.Capacity.cylinder d, φ.val z.val ∂
            (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p (Or.inr hp) d) := by
  dsimp only
  let P : PParabolic.Space n × ℝ → ℝ := fun z => if z.2 ≤ d.bottom then 0 else
    (PParabolic.euclideanBall d.radius).indicator
      (fun x => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d)
        (x,z.2)).toReal) z.1
  obtain ⟨G,hG,hrep⟩ := compactPotential_global_cylinder_riesz hn p hp d
  obtain ⟨ε,hε,hstrip⟩ := (PParabolic.Capacity.Internal.Necessity.compactPotential_properties hn p (Or.inr hp) d).2.2.2.2.1
  have hPzero (z : PParabolic.Space n × ℝ) (hz : z.2 < d.bottom + ε) : P z = 0 := by
    by_cases ht : z.2 ≤ d.bottom
    · simp [P,ht]
    · by_cases hx : z.1 ∈ PParabolic.euclideanBall d.radius
      · simp only [P,if_neg ht,indicator_of_mem hx]
        exact hstrip z.1 hx z.2 ⟨lt_of_not_ge ht,hz⟩
      · simp [P,ht,hx]
  let U : Set (PParabolic.Space n × ℝ) := Set.univ ×ˢ Set.Iio (d.bottom + ε)
  have hU : IsOpen U := isOpen_univ.prod isOpen_Iio
  have hUuniv : U ⊆ Set.univ := subset_univ U
  have hLocal := PParabolic.Capacity.Internal.Necessity.compactPotential_global_localSobolev hn p hp d
  have hLocalU : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p U P := by
    refine ⟨hLocal.1.mono_measure (Measure.restrict_mono hUuniv le_rfl), ?_⟩
    intro D hD b T hbt hc hs
    exact hLocal.2 D hD b T hbt hc (hs.trans hUuniv)
  have hGU : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U P G := by
    refine ⟨hG.1.mono_measure (Measure.restrict_mono hUuniv le_rfl), ?_⟩
    intro D hD b T hbt hc hs
    exact hG.2 D hD b T hbt hc (hs.trans hUuniv)
  have hZero : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U P (fun _ => 0) := by
    refine ⟨aestronglyMeasurable_const, ?_⟩
    intro D hD b T hbt hc hs
    have hE := PParabolic.Equation.Internal.Comparison.constant_energy p
      (PParabolic.Equation.Internal.Comparison.spatial_bounded_of_compact_cylinder hbt hc) b T 0
    apply (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := hE) _ EventuallyEq.rfl)
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
    filter_upwards [ae_restrict_mem (hD.prod isOpen_Ioo).measurableSet] with z hz
    exact (hPzero z (hs (subset_closure hz)).2).symm
  obtain ⟨H,_hHm,_hHE,_hHi,huniq⟩ :=
    PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p hU P hLocalU
  have hHG := (huniq G hGU.1 hGU.2).1
  have hH0 := (huniq (fun _ => 0) hZero.1 hZero.2).1
  exact ⟨G, ε, hε, hG, hPzero, hHG.symm.trans hH0, hrep⟩



/-- The actual zero-extended compact potential represents its global finite
Riesz measure on all tests whose spatial support lies inside the reference ball
and whose support ends before the artificial top. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.compactPotential_global_riesz_spatial {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (d : PParabolic.CapacityDatum n) :
    let P : PParabolic.Space n × ℝ → ℝ := fun z => if z.2 ≤ d.bottom then 0 else
      (PParabolic.euclideanBall d.radius).indicator
        (fun x => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d)
          (x,z.2)).toReal) z.1
    let μ := Measure.map (Subtype.val : PParabolic.Capacity.cylinder d → PParabolic.Space n × ℝ)
      (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p (Or.inr hp) d)
    ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Set.univ P G ∧
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule Set.univ,
        tsupport φ.val ⊆ PParabolic.euclideanBall d.radius ×ˢ Iio d.top →
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val) (volume.restrict Set.univ) ∧
        (∫ z in Set.univ, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val z) = ∫ z, φ.val z ∂μ := by
  classical
  dsimp only
  let P : PParabolic.Space n × ℝ → ℝ := fun z => if z.2 ≤ d.bottom then 0 else
    (PParabolic.euclideanBall d.radius).indicator
      (fun x => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d)
        (x,z.2)).toReal) z.1
  let μ : Measure (PParabolic.Space n × ℝ) := Measure.map (Subtype.val : PParabolic.Capacity.cylinder d → PParabolic.Space n × ℝ)
    (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p (Or.inr hp) d)
  let Q := PParabolic.Capacity.cylinder d
  have hQ : IsOpen Q := (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioo
  obtain ⟨G, ε, hε, hG, hPzero, hGzero, hrep⟩ :=
    Wiener.Necessity.compactPotential_global_initial_strip hn p hp d
  have hlocal := PParabolic.Capacity.Internal.Necessity.compactPotential_global_localSobolev hn p hp d
  obtain ⟨_H,_hHm,_hHE,_hHi,huniq⟩ :=
    PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p isOpen_univ P hlocal
  have hμzero : μ d.compactSetᶜ = 0 :=
    (PParabolic.Capacity.Internal.Capacity.compact_finite_riesz_global_measure hn p (Or.inr hp) d).2.2.2.1
  have hμae : ∀ᵐ z ∂μ, z ∈ d.compactSet := ae_iff.mpr hμzero
  let A : Set ℝ := (Prod.snd '' d.compactSet) ∪ Icc (d.bottom + ε / 2) (max (d.bottom + ε / 2) d.top)
  have hAcompact : IsCompact A := (d.isCompact.image continuous_snd).union isCompact_Icc
  have hAb : A ⊆ Ioi d.bottom := by
    intro t ht
    rcases ht with ⟨z,hz,rfl⟩ | ht
    · exact (d.subset hz).2.1
    · change d.bottom < t
      have := ht.1
      linarith
  obtain ⟨θ,hθ,_hcθ,hsθ,_hθrange,hθone⟩ :=
    PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hAcompact isOpen_Ioi hAb
  have hθK (z : PParabolic.Space n × ℝ) (hz : z ∈ d.compactSet) : θ z.2 = 1 :=
    hθone.self_of_nhdsSet z.2 (Or.inl ⟨z,hz,rfl⟩)
  let S : Set (PParabolic.Space n × ℝ) := Set.univ ×ˢ Iio (d.bottom + ε)
  have hS : MeasurableSet S := (isOpen_univ.prod isOpen_Iio).measurableSet
  have hGzero' : ∀ᵐ z ∂volume, z ∈ S → G z = 0 :=
    (ae_restrict_iff' hS).1 hGzero
  refine ⟨G,hG,?_⟩
  intro φ hφsp
  let ψ : PParabolic.Space n × ℝ → ℝ := fun z => φ.val z * θ z.2
  have hψsmooth : ContDiff ℝ (⊤ : ℕ∞) ψ :=
    φ.property.1.mul (hθ.comp contDiff_snd)
  have hψcompact : HasCompactSupport ψ := φ.property.2.1.mul_right
  have hθsupp : tsupport (fun z : PParabolic.Space n × ℝ => θ z.2) ⊆ Set.univ ×ˢ tsupport θ := by
    apply closure_minimal _ (isClosed_univ.prod (isClosed_tsupport θ))
    intro z hz
    exact ⟨mem_univ _, subset_tsupport θ hz⟩
  have hψQ : tsupport ψ ⊆ Q := by
    intro z hz
    have hzφ : z ∈ tsupport φ.val := tsupport_mul_subset_left hz
    have hzθ : z.2 ∈ tsupport θ := (hθsupp (tsupport_mul_subset_right hz)).2
    exact ⟨(hφsp hzφ).1, hsθ hzθ, (hφsp hzφ).2⟩
  let ψQ : PParabolic.Analysis.smoothTestSubmodule Q := ⟨ψ,hψsmooth,hψcompact,hψQ⟩
  have hpair : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val =ᵐ[volume]
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G ψ := by
    filter_upwards [hGzero'] with z hzG
    by_cases hzstrip : z.2 < d.bottom + ε
    · have hpz := hPzero z hzstrip
      change P z = 0 at hpz
      have hgz := hzG ⟨mem_univ _,hzstrip⟩
      simp [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,hpz,hgz,PParabolic.Equation.Internal.pFlux_zero]
    · by_cases hzφ : z ∈ tsupport φ.val
      · have hztime := (hφsp hzφ).2
        have hzA : z.2 ∈ A := Or.inr ⟨by linarith, le_trans hztime.le (le_max_right _ _)⟩
        have hθnear : θ =ᶠ[𝓝 z.2] (fun _ => (1 : ℝ)) :=
          hθone.filter_mono (nhds_le_nhdsSet hzA)
        have hψnear : ψ =ᶠ[𝓝 z] φ.val := by
          filter_upwards [continuous_snd.continuousAt.tendsto.eventually hθnear] with y hy
          simp [ψ,hy]
        have hd : fderiv ℝ ψ z = fderiv ℝ φ.val z := hψnear.fderiv_eq
        simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative,PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient,hd]
      · have hzψ : z ∉ tsupport ψ := fun hz => hzφ (tsupport_mul_subset_left hz)
        rw [PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p P G φ.val hzφ,
          PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p P G ψ hzψ]
  have hμeq : (∫ z, ψ z ∂μ) = ∫ z, φ.val z ∂μ := by
    apply integral_congr_ae
    filter_upwards [hμae] with z hz
    simp [ψ,hθK z hz]
  have hQemb : MeasurableEmbedding (Subtype.val : Q → PParabolic.Space n × ℝ) :=
    MeasurableEmbedding.subtype_coe hQ.measurableSet
  have hmap : (∫ z, ψ z ∂μ) =
      ∫ z : Q, ψ z.val ∂(PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p (Or.inr hp) d) :=
    hQemb.integral_map ψ
  refine ⟨(huniq G hG.1 hG.2).2 φ.val φ.property.1 φ.property.2.1 φ.property.2.2 |>.1, ?_⟩
  calc
    (∫ z in Set.univ, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val z) =
        ∫ z in Set.univ, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G ψ z := by
          simpa only [Measure.restrict_univ] using integral_congr_ae hpair
    _ = ∫ z : Q, ψ z.val ∂
        (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p (Or.inr hp) d) := (hrep ψQ).2
    _ = ∫ z, ψ z ∂μ := hmap.symm
    _ = ∫ z, φ.val z ∂μ := hμeq


end Wiener.Necessity
end
