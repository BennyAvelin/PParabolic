/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

import PParabolic.Analysis.TestFunctions.SmoothFunctionalMeasure
import PParabolic.Analysis.TestFunctions.SmoothTestWeakConvergence
public import PParabolic.Equation.Weak.Basic.Definitions
public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.Supersolutions.API.RieszMeasureAndTruncation
import PParabolic.Analysis.TestFunctions.PositiveSmoothOrder
import PParabolic.Equation.Weak.Basic.Integrability
import PParabolic.Equation.Weak.EnergyPassage.LocalGradientStability
import PParabolic.Equation.Weak.LocalSobolevCoherence
import PParabolic.Equation.Weak.RawEnergyAdapters
import PParabolic.Equation.Weak.PrimitiveDifference.Cutoff
import PParabolic.Regularity.Moser.Cutoff.Measures

/-! Riesz measure identities and convergence from signed smooth test limits. -/

public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Topology CompactlySupported

namespace PParabolic.Capacity.Internal

/-- A precompact spacetime cylinder contained in an open carrier. -/
private structure SignedTestInteriorCylinder {n : ℕ}
    (U : Set (PParabolic.Space n × ℝ)) where
  D : Set (PParabolic.Space n)
  b : ℝ
  T : ℝ
  hD : IsOpen D
  hbT : b < T
  compact : IsCompact (closure (PParabolic.spaceTimeCylinder D b T))
  subset : closure (PParabolic.spaceTimeCylinder D b T) ⊆ U

/-- Every point of an open spacetime set lies in a precompact open cylinder. -/
private theorem point_precompact_cylinder {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    {y : PParabolic.Space n × ℝ} (hy : y ∈ U) :
    ∃ (D : Set (PParabolic.Space n)) (b T : ℝ), IsOpen D ∧ b < T ∧
      IsCompact (closure (PParabolic.spaceTimeCylinder D b T)) ∧
      closure (PParabolic.spaceTimeCylinder D b T) ⊆ U ∧
      y ∈ PParabolic.spaceTimeCylinder D b T := by
  obtain ⟨V, W, hV, hyV, hW, hyW, hVW⟩ := mem_nhds_prod_iff'.mp (hU.mem_nhds hy)
  obtain ⟨D, hD, hxD, hDV, hcD⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton : IsCompact ({y.1} : Set (PParabolic.Space n))) hV
    (singleton_subset_iff.mpr hyV)
  obtain ⟨a, c, ⟨hac, htc⟩, hacW⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hW.mem_nhds hyW)
  let b := (a + y.2) / 2
  let T := (y.2 + c) / 2
  have hb : b < y.2 := by dsimp [b]; linarith only [hac]
  have hT : y.2 < T := by dsimp [T]; linarith only [htc]
  have hclosed :
      closure (PParabolic.spaceTimeCylinder D b T) = closure D ×ˢ Icc b T := by
    rw [PParabolic.spaceTimeCylinder, closure_prod_eq, closure_Ioo (hb.trans hT).ne]
  refine ⟨D, b, T, hD, hb.trans hT, ?_, ?_, ?_⟩
  · rw [hclosed]
    exact hcD.prod isCompact_Icc
  · rw [hclosed]
    intro z hz
    apply hVW
    refine ⟨hDV hz.1, hacW ?_⟩
    dsimp [b, T] at hz
    exact ⟨by linarith only [hac, hz.2.1], by linarith only [htc, hz.2.2]⟩
  · exact ⟨hxD (mem_singleton _), hb, hT⟩

/-- A coherent local gradient supplies the local Bochner profiles needed for
Riesz uniqueness.  -/
private theorem localBochner_of_coherentGradient {n : ℕ}
    (p : PParabolic.Exponent) (U : Set (PParabolic.Space n × ℝ))
    (hU : IsOpen U) (u : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u G) :
    PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p U u := by
  classical
  let C (r : SignedTestInteriorCylinder U) :=
    PParabolic.spaceTimeCylinder r.D r.b r.T
  have hCop (r : SignedTestInteriorCylinder U) : IsOpen (C r) := r.hD.prod isOpen_Ioo
  have hCsub (r : SignedTestInteriorCylinder U) : C r ⊆ U := subset_closure.trans r.subset
  have hwhole : U ⊆ ⋃ r : SignedTestInteriorCylinder U, C r := by
    intro y hy
    obtain ⟨D, b, T, hD, hbT, hc, hs, hym⟩ :=
      point_precompact_cylinder hU hy
    exact mem_iUnion.mpr ⟨⟨D, b, T, hD, hbT, hc, hs⟩, hym⟩
  obtain ⟨s, hs, hsub⟩ :=
    (HereditarilyLindelofSpace.isLindelof U).elim_countable_subcover C hCop hwhole
  let I := s
  let _ : Countable I := hs.to_subtype
  have hcover : U = ⋃ i : I, C i.val := by
    apply subset_antisymm
    · intro y hy
      obtain ⟨r, hr⟩ := mem_iUnion.mp (hsub hy)
      obtain ⟨hrs, hyr⟩ := mem_iUnion.mp hr
      exact mem_iUnion.mpr ⟨⟨r, hrs⟩, hyr⟩
    · exact iUnion_subset (fun i => hCsub i.val)
  have hlocalAEM (i : I) :
      AEStronglyMeasurable u (volume.restrict (C i.val)) := by
    let r := i.val
    have hE := hG.2 r.D r.hD r.b r.T r.hbT r.compact r.subset
    rw [← PParabolic.Regularity.LocalEnergy.Moser.cylinderMeasure_eq_volume_restrict]
    exact hE.value_memLp.aestronglyMeasurable
  have huAEM : AEStronglyMeasurable u (volume.restrict U) := by
    rw [hcover, aestronglyMeasurable_iUnion_iff]
    exact hlocalAEM
  refine ⟨huAEM, ?_⟩
  intro D hD a b hab hc hsub
  have hclosed :
      closure (PParabolic.spaceTimeCylinder D a b) = closure D ×ˢ Icc a b := by
    rw [PParabolic.spaceTimeCylinder, closure_prod_eq, closure_Ioo hab.ne]
  have hDc : IsCompact (closure D) := by
    have hh := hc.image continuous_fst
    rw [hclosed, Set.fst_image_prod _ (nonempty_Icc.mpr hab.le)] at hh
    exact hh
  have hDbounded : Bornology.IsBounded D := hDc.isBounded.subset subset_closure
  have hE := hG.2 D hD a b hab hc hsub
  exact (PParabolic.Equation.Internal.SobolevFoundations.local_profile_iff_energy
    p hD hDbounded a b u hE.value_memLp.aestronglyMeasurable).mpr ⟨G, hE⟩

/-- Transfer a supplied Riesz representation to any other coherent gradient
of the same real representative. -/
private theorem riesz_identity_for_gradient {n : ℕ}
    {p : PParabolic.Exponent} {U : Set (PParabolic.Space n × ℝ)}
    (hU : IsOpen U) {u : PParabolic.Space n × ℝ → ℝ}
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u G)
    (μ : Measure U) (hμ : PParabolic.IsRieszMeasure p U u μ) :
    ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ)
        (volume.restrict U) ∧
      Integrable (fun z : U => φ.val z.val) μ ∧
      (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ z) =
        ∫ z : U, φ.val z.val ∂μ := by
  obtain ⟨hμloc, hμreg, G₀, hG₀, hrep⟩ := hμ
  let hlocal := localBochner_of_coherentGradient p U hU u G₀ hG₀
  obtain ⟨J, hJm, hJE, hJI, huniq⟩ :=
    PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient
      p hU u hlocal
  have hG₀eq := huniq G₀ hG₀.1 hG₀.2
  have hGeq := huniq G hG.1 hG.2
  have hEq : G₀ =ᵐ[volume.restrict U] G := hG₀eq.1.symm.trans hGeq.1
  let : IsLocallyFiniteMeasure μ := hμloc
  intro φ
  have hAE :
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G₀ φ =ᵐ[volume.restrict U]
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ := by
    filter_upwards [hEq] with z hz
    simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, hz]
  exact ⟨(hrep φ).1.congr hAE,
    PParabolic.Analysis.Internal.PotentialTheory.SmoothFunctionalMeasure.integrable_restrictSmoothTest μ φ,
    (integral_congr_ae hAE.symm).trans (hrep φ).2⟩

/--  (arXiv:2610.26466v1, `subsec:capacity-foundations`) (manuscript, `subsec:penalization`):
for the original locally bounded weak family and its supplied Radon Riesz
measures, one fixed limit gradient carries the full signed-test identity and
the actual measures converge on every compact smooth test. -/
theorem exists_coherent_gradient_with_signed_test_convergence_of_local_ae_limit
    {n : ℕ} {p : PParabolic.Exponent}
    (hn : 2 ≤ n) (hp : PParabolic.IsWienerExponent n p)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (v : ℕ → PParabolic.Space n × ℝ → ℝ)
    (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hweak : ∀ j, PParabolic.IsWeakSupersolutionWith p U (v j) (G j))
    (hbound : ∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ U →
      ∃ lower upper : ℝ, ∀ j, ∀ᵐ z ∂volume.restrict K,
        lower ≤ v j z ∧ v j z ≤ upper)
    (hlim : ∀ᵐ z ∂volume.restrict U,
      Tendsto (fun j => v j z) atTop (𝓝 (u z)))
    (μ : Measure U) (ν : ℕ → Measure U)
    (hμ : PParabolic.IsRieszMeasure p U u μ)
    (hν : ∀ j, PParabolic.IsRieszMeasure p U (v j) (ν j)) :
    ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u H ∧
      (∀ j, ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (v j) (G j) φ)
          (volume.restrict U) ∧
        Integrable (fun z : U => φ.val z.val) (ν j) ∧
        (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (v j) (G j) φ z) =
          ∫ z : U, φ.val z.val ∂(ν j)) ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ)
          (volume.restrict U) ∧
        Integrable (fun z : U => φ.val z.val) μ ∧
        (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ z) =
          ∫ z : U, φ.val z.val ∂μ) ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
        Tendsto (fun j => ∫ z in U,
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (v j) (G j) φ z)
          atTop (𝓝 (∫ z in U,
            PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ z)) ∧
        Tendsto (fun j => ∫ z : U, φ.val z.val ∂(ν j)) atTop
          (𝓝 (∫ z : U, φ.val z.val ∂μ))) := by
  obtain ⟨H, hH, hstable⟩ :=
    PParabolic.Equation.LocalEnergy.Weak.exists_coherent_gradient_of_local_ae_limit hn hp U hU v G u hweak hbound hlim
  have hlimitRiesz := riesz_identity_for_gradient hU H hH μ hμ
  have hseqRiesz (j : ℕ) :=
    riesz_identity_for_gradient hU (G j) (hweak j).1.coherent (ν j) (hν j)
  refine ⟨H, hH, hseqRiesz, hlimitRiesz, ?_⟩
  intro φ
  let K := tsupport φ.val
  have hK : IsCompact K := φ.property.2.1
  have hKU : K ⊆ U := φ.property.2.2
  let : IsFiniteMeasure (volume.restrict K) :=
    isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  have hstableK := hstable K hK hKU
  obtain ⟨_, _, hvalue, _, _, _, _, _, hpair, _⟩ := hstableK
  let dt := PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val
  let W := PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val
  have hdtCont : Continuous dt :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.continuous_timeDerivative
      (φ.property.1.of_le (by simp))
  have hdtMem : MemLp dt 1 (volume.restrict K) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative
      φ.property.1 φ.property.2.1 1 volume).restrict K
  have hdtInt : Integrable dt (volume.restrict K) := hdtMem.integrable (by norm_num)
  have hW : MemLp W p.q (volume.restrict K) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient
      φ.property.1 φ.property.2.1 p.q volume).restrict K
  obtain ⟨hfluxJ, hfluxH, hfluxConv⟩ := hpair W hW
  obtain ⟨lower, upper, hbounds⟩ := hbound K hK hKU
  let C := max |lower| |upper|
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let timeJ (j : ℕ) : PParabolic.Space n × ℝ → ℝ :=
    fun z => -(v j z) * dt z
  let timeH : PParabolic.Space n × ℝ → ℝ := fun z => -(u z) * dt z
  have htimeMeas (j : ℕ) : AEStronglyMeasurable (timeJ j)
      (volume.restrict K) := by
    have hv : AEStronglyMeasurable (v j) (volume.restrict K) :=
      (hweak j).1.1.mono_measure (Measure.restrict_mono hKU le_rfl)
    exact hv.neg.mul hdtCont.aestronglyMeasurable
  have htimeHMeas : AEStronglyMeasurable timeH (volume.restrict K) := by
    have hlimK := ae_mono (Measure.restrict_mono hKU le_rfl) hlim
    have hu : AEStronglyMeasurable u (volume.restrict K) :=
      aestronglyMeasurable_of_tendsto_ae atTop
        (fun j => (hweak j).1.1.mono_measure (Measure.restrict_mono hKU le_rfl)) hlimK
    exact hu.neg.mul hdtCont.aestronglyMeasurable
  have htimeDom (j : ℕ) : ∀ᵐ z ∂volume.restrict K,
      ‖timeJ j z‖ ≤ C * |dt z| := by
    filter_upwards [hbounds j] with z hz
    have hlo : -C ≤ lower := by
      have := abs_le.mp (le_max_left |lower| |upper|)
      dsimp [C]
      linarith
    have hup : upper ≤ C := by
      have := abs_le.mp (le_max_right |lower| |upper|)
      dsimp [C]
      linarith
    have hvabs : |v j z| ≤ C := abs_le.mpr ⟨hlo.trans hz.1, hz.2.trans hup⟩
    dsimp [timeJ]
    rw [abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_right hvabs (abs_nonneg _)
  have htimeBase : Integrable (fun z => C * |dt z|) (volume.restrict K) := by
    exact hdtInt.norm.const_mul C
  have htimeJInt (j : ℕ) : Integrable (timeJ j) (volume.restrict K) :=
    htimeBase.mono' (htimeMeas j) (htimeDom j)
  have htimeHBound : ∀ᵐ z ∂volume.restrict K,
      ‖timeH z‖ ≤ C * |dt z| := by
    have hlimK := ae_mono (Measure.restrict_mono hKU le_rfl) hlim
    filter_upwards [ae_all_iff.mpr hbounds, hlimK] with z hz hconv
    have hlo : -C ≤ lower := by
      have := abs_le.mp (le_max_left |lower| |upper|)
      dsimp [C]
      linarith
    have hup : upper ≤ C := by
      have := abs_le.mp (le_max_right |lower| |upper|)
      dsimp [C]
      linarith
    have hrange : ∀ᶠ j : ℕ in atTop, v j z ∈ Icc lower upper :=
      Eventually.of_forall fun j => ⟨(hz j).1, (hz j).2⟩
    have huRange : u z ∈ Icc lower upper :=
      isClosed_Icc.mem_of_tendsto hconv hrange
    have hloU : lower ≤ u z := huRange.1
    have huU : u z ≤ upper := huRange.2
    have huabs : |u z| ≤ C := abs_le.mpr ⟨hlo.trans hloU, huU.trans hup⟩
    dsimp [timeH]
    rw [abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_right huabs (abs_nonneg _)
  have htimeHInt : Integrable timeH (volume.restrict K) :=
    htimeBase.mono' htimeHMeas htimeHBound
  have htimeConv : Tendsto (fun j => ∫ z, timeJ j z ∂volume.restrict K)
      atTop (𝓝 (∫ z, timeH z ∂volume.restrict K)) := by
    have hlimK := ae_mono (Measure.restrict_mono hKU le_rfl) hlim
    have hpoint : ∀ᵐ z ∂volume.restrict K,
        Tendsto (fun j => timeJ j z) atTop (𝓝 (timeH z)) := by
      filter_upwards [hlimK] with z hz
      simpa [timeJ, timeH, dt, mul_neg] using hz.mul_const (-dt z)
    exact tendsto_integral_of_dominated_convergence
      (fun z => C * |dt z|) htimeMeas htimeBase htimeDom hpoint
  let fluxJ (j : ℕ) : PParabolic.Space n × ℝ → ℝ :=
    fun z => inner ℝ (PParabolic.Equation.pFlux p (G j z)) (W z)
  let fluxH : PParabolic.Space n × ℝ → ℝ :=
    fun z => inner ℝ (PParabolic.Equation.pFlux p (H z)) (W z)
  have hdecompJ (j : ℕ) :
      (∫ z in K, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
        (v j) (G j) φ.val z) =
        (∫ z, timeJ j z ∂volume.restrict K) +
          ∫ z, fluxJ j z ∂volume.restrict K := by
    have hadd := integral_add (htimeJInt j) (hfluxJ j)
    simpa [timeJ, fluxJ, dt, W, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand]
      using hadd
  have hdecompH :
      (∫ z in K, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ.val z) =
        (∫ z, timeH z ∂volume.restrict K) +
          ∫ z, fluxH z ∂volume.restrict K := by
    have hadd := integral_add htimeHInt hfluxH
    simpa [timeH, fluxH, dt, W, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand]
      using hadd
  have hconvK : Tendsto (fun j =>
      ∫ z in K, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
        (v j) (G j) φ.val z) atTop
      (𝓝 (∫ z in K, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ.val z)) := by
    simpa only [hdecompJ, hdecompH] using htimeConv.add hfluxConv
  have hwholeJ (j : ℕ) :
      (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
        (v j) (G j) φ.val z) =
        (∫ z in K, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
          (v j) (G j) φ.val z) := by
    have hUeq := setIntegral_eq_integral_of_forall_compl_eq_zero
      (f := PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (v j) (G j) φ.val)
      (s := U) (μ := volume)
      (fun z hz => PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
        p (v j) (G j) φ.val (fun hm => hz (hKU hm)))
    have hKeq := setIntegral_eq_integral_of_forall_compl_eq_zero
      (f := PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (v j) (G j) φ.val)
      (s := K) (μ := volume)
      (fun z hz => PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
        p (v j) (G j) φ.val hz)
    exact hUeq.trans hKeq.symm
  have hwholeH :
      (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ.val z) =
        (∫ z in K, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ.val z) := by
    have hUeq := setIntegral_eq_integral_of_forall_compl_eq_zero
      (f := PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ.val)
      (s := U) (μ := volume)
      (fun z hz => PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
        p u H φ.val (fun hm => hz (hKU hm)))
    have hKeq := setIntegral_eq_integral_of_forall_compl_eq_zero
      (f := PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ.val)
      (s := K) (μ := volume)
      (fun z hz => PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
        p u H φ.val hz)
    exact hUeq.trans hKeq.symm
  have hconvU : Tendsto (fun j => ∫ z in U,
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (v j) (G j) φ.val z)
      atTop (𝓝 (∫ z in U,
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ.val z)) := by
    have hconv' := Filter.Tendsto.congr' (Eventually.of_forall fun j => (hwholeJ j).symm) hconvK
    rw [hwholeH]
    exact hconv'
  have htestJ (j : ℕ) := (hseqRiesz j φ).2.2
  have htestH := (hlimitRiesz φ).2.2
  refine ⟨hconvU, ?_⟩
  have hmeasureConv : Tendsto (fun j => ∫ z : U, φ.val z.val ∂(ν j)) atTop
      (𝓝 (∫ z : U, φ.val z.val ∂μ)) := by
    simpa only [htestH] using
      Filter.Tendsto.congr' (Eventually.of_forall fun j => htestJ j) hconvU
  exact hmeasureConv



/-- A positive smooth cutoff controls the masses of a compact set by its integral. -/
private theorem cutoff_local_mass_bound {n : ℕ}
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (μi : ℕ → Measure U) (μ : Measure U)
    [∀ i, IsLocallyFiniteMeasure (μi i)] [IsLocallyFiniteMeasure μ]
    (hlim : ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
      Tendsto (fun i => ∫ z : U, φ.val z.val ∂μi i) atTop
        (𝓝 (∫ z : U, φ.val z.val ∂μ))) :
    ∀ L : Set U, IsCompact L →
      ∃ χ : PParabolic.Analysis.smoothTestSubmodule U,
        (∀ z, 0 ≤ χ.val z) ∧
        (∀ᶠ x in 𝓝ˢ (Subtype.val '' L), χ.val x = 1) ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ i, (μi i).real L ≤ C := by
  intro L hL
  let K : Set (PParabolic.Space n × ℝ) := Subtype.val '' L
  have hK : IsCompact K := hL.image continuous_subtype_val
  have hKU : K ⊆ U := by
    rintro x ⟨z, hz, rfl⟩
    exact z.property
  obtain ⟨χ, hχ01, hχone⟩ :=
    PParabolic.Analysis.Internal.PotentialTheory.exists_smoothTest_cutoff hU hK hKU
  have hone (z : U) (hz : z ∈ L) : χ.val z.val = 1 := by
    apply hχone.self_of_nhdsSet
    exact ⟨z, hz, rfl⟩
  have hseq := hlim χ
  obtain ⟨B, hB⟩ := hseq.bddAbove_range
  refine ⟨χ, fun z => (hχ01 z).1, hχone, max 0 B, le_max_left _ _, ?_⟩
  intro i
  let ν := μi i
  have hχint : Integrable (fun z : U => χ.val z.val) ν :=
    PParabolic.Analysis.Internal.PotentialTheory.SmoothFunctionalMeasure.integrable_restrictSmoothTest
      ν χ
  have hmono :
      (∫ z : U, χ.val z.val ∂ν.restrict L) ≤ ∫ z : U, χ.val z.val ∂ν :=
    integral_mono_measure Measure.restrict_le_self
      (ae_of_all _ (fun z => (hχ01 z.val).1)) hχint
  have hleft : (∫ z : U, χ.val z.val ∂ν.restrict L) = ν.real L := by
    calc
      _ = ∫ z : U, (1 : ℝ) ∂ν.restrict L := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem hL.isClosed.measurableSet] with z hz
        exact hone z hz
      _ = ν.real L := by simp [measureReal_def]
  have hmass : ν.real L ≤ ∫ z : U, χ.val z.val ∂ν := hleft.symm ▸ hmono
  have hBi : (∫ z : U, χ.val z.val ∂ν) ≤ B := hB (Set.mem_range_self i)
  exact (hmass.trans hBi).trans (le_max_right _ _)

/--  (arXiv:2610.26466v1, `subsec:capacity-foundations`) (manuscript, `subsec:penalization`):
for the original weak family, gradients, and supplied Riesz measures, retain the
signed-test limit, derive uniform local masses from positive smooth plateaus, and
obtain convergence on every continuous compactly supported test to the same measure. -/
theorem tendsto_vaguely_of_local_ae_limit {n : ℕ} {p : PParabolic.Exponent}
    (hn : 2 ≤ n) (hp : PParabolic.IsWienerExponent n p)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (v : ℕ → PParabolic.Space n × ℝ → ℝ)
    (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hweak : ∀ j, PParabolic.IsWeakSupersolutionWith p U (v j) (G j))
    (hbound : ∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ U →
      ∃ lower upper : ℝ, ∀ j, ∀ᵐ z ∂volume.restrict K,
        lower ≤ v j z ∧ v j z ≤ upper)
    (hlim : ∀ᵐ z ∂volume.restrict U,
      Tendsto (fun j => v j z) atTop (𝓝 (u z)))
    (μ : Measure U) (ν : ℕ → Measure U)
    (hμ : PParabolic.IsRieszMeasure p U u μ)
    (hν : ∀ j, PParabolic.IsRieszMeasure p U (v j) (ν j)) :
    ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u H ∧
      (∀ j, ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (v j) (G j) φ)
          (volume.restrict U) ∧
        Integrable (fun z : U => φ.val z.val) (ν j) ∧
        (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (v j) (G j) φ z) =
          ∫ z : U, φ.val z.val ∂(ν j)) ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ)
          (volume.restrict U) ∧
        Integrable (fun z : U => φ.val z.val) μ ∧
        (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ z) =
          ∫ z : U, φ.val z.val ∂μ) ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
        Tendsto (fun j => ∫ z in U,
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (v j) (G j) φ z)
          atTop (𝓝 (∫ z in U,
            PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ z)) ∧
        Tendsto (fun j => ∫ z : U, φ.val z.val ∂(ν j)) atTop
          (𝓝 (∫ z : U, φ.val z.val ∂μ))) ∧
      (∀ L : Set U, IsCompact L →
        ∃ χ : PParabolic.Analysis.smoothTestSubmodule U,
          (∀ z, 0 ≤ χ.val z) ∧
          (∀ᶠ x in 𝓝ˢ (Subtype.val '' L), χ.val x = 1) ∧
          ∃ C : ℝ, 0 ≤ C ∧ ∀ j, (ν j).real L ≤ C) ∧
      (∀ f : C_c(U, ℝ),
        Tendsto (fun j => ∫ z : U, f z ∂(ν j)) atTop
          (𝓝 (∫ z : U, f z ∂μ))) := by
  obtain ⟨H, hH, hνRiesz, hμRiesz, hconv⟩ :=
    exists_coherent_gradient_with_signed_test_convergence_of_local_ae_limit
      hn hp U hU v G u hweak hbound hlim μ ν hμ hν
  have hmeasureconv : ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
      Tendsto (fun j => ∫ z : U, φ.val z.val ∂(ν j)) atTop
        (𝓝 (∫ z : U, φ.val z.val ∂μ)) := fun φ => (hconv φ).2
  have hlocal := @cutoff_local_mass_bound n U hU ν μ
    (fun j => (hν j).1) hμ.1 hmeasureconv
  have hmassBound : ∀ K : Set U, IsCompact K →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ j, (ν j).real K ≤ C := by
    intro K hK
    obtain ⟨_, _, _, C, hC, hCbound⟩ := hlocal K hK
    exact ⟨C, hC, hCbound⟩
  have hvague :=
    @PParabolic.Analysis.Internal.PotentialTheory.smooth_test_convergence_to_continuous_test n
      U hU ν μ (fun j => (hν j).1) hμ.1 hmassBound hmeasureconv
  exact ⟨H, hH, hνRiesz, hμRiesz, hconv, hlocal, hvague⟩

end PParabolic.Capacity.Internal
