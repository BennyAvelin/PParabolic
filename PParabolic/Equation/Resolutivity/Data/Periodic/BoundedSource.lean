/- ----------------------------------------------------------------------------
Copyright (c) 2026 Benny Avelin. All rights reserved.
Authors: Benny Avelin
-----------------------------------------------------------------------------/

module

public import PParabolic.Equation.Resolutivity.Data.Periodic.SpaceTimeFlux
import PParabolic.Equation.Resolutivity.Data.DerivativesDetail
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Topology.Covering.AddCircle

@[expose] public section

open MeasureTheory Set Topology
open scoped ENNReal

noncomputable section

namespace PParabolic.Equation.Internal.Resolutivity.Periodic

open PParabolic.FunctionSpaces.Internal.Periodic
open PParabolic.FunctionSpaces
open PParabolic.FunctionSpaces.Internal
open PParabolic.Equation.Internal.Resolutivity.Data

private theorem clampedTime_lipschitz_for_bounded_source {T : ℝ} (hT : 0 < T) :
    LipschitzWith 1 (PParabolic.Equation.Internal.Resolutivity.Data.clampedTime hT) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  change dist (min (max s 0) T) (min (max t 0) T) ≤
    (1 : ℝ) * dist s t
  simpa [min_comm] using
    (LipschitzWith.id.max_const (0 : ℝ)).const_min T |>.dist_le_mul s t

private theorem compact_continuous_norm_bound_bounded_source
    {X : Type*} [TopologicalSpace X] {E : Type*} [NormedAddCommGroup E]
    {K : Set X} (hK : IsCompact K) {f : X → E} (hf : Continuous f) :
    ∃ C : ℝ, ∀ x ∈ K, ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hK.bddAbove_image ((continuous_norm.comp hf).continuousOn)
  exact ⟨C, fun x hx => hC ⟨x, hx, rfl⟩⟩

private theorem sourceSpatialGradient_continuous_bounded_source {n : ℕ}
    {φ : Space n × ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    Continuous (PParabolic.Equation.Internal.Resolutivity.Data.sourceSpatialGradient φ) := by
  change Continuous (fun z => HilbertVec.ofVec (fun i =>
    (fderiv ℝ φ z) (PParabolic.FunctionSpaces.Internal.basisVec i, 0)))
  exact (HilbertVec.ofVecL n).continuous.comp
    (continuous_pi fun i =>
      (hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const)

private theorem sourceSpatialGradient_zero_off_bounded_source_support {n : ℕ}
    {φ : Space n × ℝ → ℝ} (z : Space n × ℝ) (hz : z ∉ tsupport φ) :
    PParabolic.Equation.Internal.Resolutivity.Data.sourceSpatialGradient φ z = 0 := by
  apply PiLp.ext
  intro i
  simp [PParabolic.Equation.Internal.Resolutivity.Data.sourceSpatialGradient,
    fderiv_of_notMem_tsupport ℝ hz]

theorem torus_chart_bounded_source {n : ℕ} {ℓ T lam M Lx Lt : ℝ} [Fact (0 < ℓ)] {p : Exponent}
    (hT : 0 < T) (hlam : 0 < lam) (hLx : 0 ≤ Lx) (hLt : 0 ≤ Lt)
    {G : FlatTorus n ℓ × Icc (0 : ℝ) T → ℝ} (hG : Continuous G) (hM : ∀ z, |G z| ≤ M)
    (S : ResolventSlab p T lam G M Lx Lt)
    (c : Space n) {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hsub : D ⊆ cube ℓ c) :
    let Q := D ×ˢ Ioo (0 : ℝ) T
    let F := pullbackSlab S.rep
    let Fbar := clampedExtension hT F
    let Gbar := clampedExtension hT (pullbackSlab G)
    let a := spatialDifferenceQuotientLimit Fbar
    let b := temporalDifferenceQuotientLimit Fbar
    let source := fun z => b z - (Fbar z - Gbar z) / lam
    Continuous F ∧ Measurable a ∧
    MemLp Fbar ⊤ (volume.restrict Q) ∧ MemLp a ⊤ (volume.restrict Q) ∧
    MemLp a p.q (volume.restrict Q) ∧ MemLp b ⊤ (volume.restrict Q) ∧
    (∀ t : Icc (0 : ℝ) T, ∀ i : Fin n,
      HasWeakPartialDerivOn D i (fun x => F (x,t)) (fun x => a (x,t) i)) ∧
    (∀ φ : Space n × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Q →
      -(∫ z in Q, Fbar z * fderiv ℝ φ z (0,1) ∂volume) =
        ∫ z in Q, b z * φ z ∂volume) ∧
    Measurable source ∧
    (∀ φ : Space n × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Q →
      (∫ z in Q, (-Fbar z * fderiv ℝ φ z (0,1) +
        inner ℝ (pFlux p (a z)) (sourceSpatialGradient φ z)) ∂volume) =
        ∫ z in Q, source z * φ z ∂volume) ∧
    (∀ᵐ z ∂(volume.restrict Q), |source z| ≤ Lt + 2 * M / lam) := by
  let Q : Set (Space n × ℝ) := D ×ˢ Ioo (0 : ℝ) T
  let F : Space n × Icc (0 : ℝ) T → ℝ := pullbackSlab S.rep
  let Fbar : Space n × ℝ → ℝ :=
    PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F
  let Gbar : Space n × ℝ → ℝ :=
    PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT
      (pullbackSlab G)
  let a : Space n × ℝ → HilbertVec n :=
    PParabolic.Equation.Internal.Resolutivity.Data.spatialDifferenceQuotientLimit Fbar
  let b : Space n × ℝ → ℝ :=
    PParabolic.Equation.Internal.Resolutivity.Data.temporalDifferenceQuotientLimit Fbar
  let source : Space n × ℝ → ℝ := fun z => b z - (Fbar z - Gbar z) / lam
  change Continuous F ∧ Measurable a ∧
    MemLp Fbar ⊤ (volume.restrict Q) ∧ MemLp a ⊤ (volume.restrict Q) ∧
    MemLp a p.q (volume.restrict Q) ∧ MemLp b ⊤ (volume.restrict Q) ∧
    (∀ t : Icc (0 : ℝ) T, ∀ i : Fin n,
      PParabolic.FunctionSpaces.Internal.HasWeakPartialDerivOn D i
        (fun x => F (x,t)) (fun x => a (x,t) i)) ∧
    (∀ φ : Space n × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Q →
      -(∫ z in Q, Fbar z * fderiv ℝ φ z (0,1) ∂volume) =
        ∫ z in Q, b z * φ z ∂volume) ∧
    Measurable source ∧
    (∀ φ : Space n × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Q →
      (∫ z in Q, (-Fbar z * fderiv ℝ φ z (0,1) +
        inner ℝ (pFlux p (a z))
          (PParabolic.Equation.Internal.Resolutivity.Data.sourceSpatialGradient φ z))
          ∂volume) =
        ∫ z in Q, source z * φ z ∂volume) ∧
    (∀ᵐ z ∂(volume.restrict Q), |source z| ≤ Lt + 2 * M / lam)
  let μx : Measure (Space n) := volume.restrict D
  let μt : Measure ℝ := volume.restrict (Ioo (0 : ℝ) T)
  have hμxFinite : IsFiniteMeasure μx := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  have htimeVol : volume (Ioo (0 : ℝ) T) < ⊤ := by
    calc
      volume (Ioo (0 : ℝ) T) ≤ volume (Icc (0 : ℝ) T) :=
        measure_mono Ioo_subset_Icc_self
      _ < ⊤ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) T)).measure_lt_top
  have hμtFinite : IsFiniteMeasure μt := isFiniteMeasure_restrict.mpr htimeVol.ne
  haveI : IsFiniteMeasure μx := hμxFinite
  haveI : IsFiniteMeasure μt := hμtFinite
  have hQmeas : MeasurableSet Q := hD.measurableSet.prod isOpen_Ioo.measurableSet
  have hprodMeasure : μx.prod μt = volume.restrict Q := by
    dsimp [μx, μt, Q]
    simpa only [Measure.volume_eq_prod] using
      (Measure.prod_restrict (μ := (volume : Measure (Space n)))
        (ν := (volume : Measure ℝ)) D (Ioo (0 : ℝ) T))
  haveI : IsFiniteMeasure (volume.restrict Q) := by
    rw [← hprodMeasure]
    infer_instance
  have hregular := pullback_slab_regular S hLx
  have hFcont : Continuous F := by simpa [F] using hregular.1
  have hsp : ∀ t x y, dist (F (x,t)) (F (y,t)) ≤
      Lx * ‖HilbertVec.ofVec (x-y)‖ := by
    simpa [F] using hregular.2.1
  have htime : ∀ x s t, dist (F (x,s)) (F (x,t)) ≤ Lt * dist s t := by
    simpa [F] using hregular.2.2
  have hjoint := PParabolic.Equation.Internal.Resolutivity.Data.jointly_borel_spatial_time_derivatives
    hT hLx hLt F hFcont hsp htime
  rcases hjoint with ⟨haMeas, hbMeas, haBound, hbBound, hweak, htimeWeak, hmemLp⟩
  have hmemLpQ := hmemLp D hD hDb
  have hFbarCont : Continuous Fbar := by
    have hclamp : Continuous (fun z : Space n × ℝ =>
        (z.1, PParabolic.Equation.Internal.Resolutivity.Data.clampedTime hT z.2)) := by
      exact Continuous.prodMk continuous_fst
        ((clampedTime_lipschitz_for_bounded_source hT).continuous.comp continuous_snd)
    exact hFcont.comp hclamp
  have hquot : Continuous (quotient ℓ : Space n → FlatTorus n ℓ) := by
    exact continuous_pi fun i =>
      (AddCircle.isLocalHomeomorph_coe ℓ).continuous.comp (continuous_apply i)
  have hGpullCont : Continuous (pullbackSlab G) := by
    change Continuous (fun z : Space n × Icc (0 : ℝ) T =>
      G (quotient ℓ z.1, z.2))
    exact hG.comp (Continuous.prodMk (hquot.comp continuous_fst) continuous_snd)
  have hclampCont : Continuous (fun z : Space n × ℝ =>
      (z.1, PParabolic.Equation.Internal.Resolutivity.Data.clampedTime hT z.2)) := by
    exact Continuous.prodMk continuous_fst
      ((clampedTime_lipschitz_for_bounded_source hT).continuous.comp continuous_snd)
  have hGbarCont : Continuous Gbar := hGpullCont.comp hclampCont
  have hFbarAbs (z : Space n × ℝ) : |Fbar z| ≤ M := by
    simpa [Fbar, PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension,
      F, pullbackSlab] using S.abs_rep_le
        (quotient ℓ z.1, PParabolic.Equation.Internal.Resolutivity.Data.clampedTime hT z.2)
  have hGbarAbs (z : Space n × ℝ) : |Gbar z| ≤ M := by
    simpa [Gbar, PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension,
      pullbackSlab] using hM
        (quotient ℓ z.1, PParabolic.Equation.Internal.Resolutivity.Data.clampedTime hT z.2)
  have hM0 : 0 ≤ M := by
    let t0 : Icc (0 : ℝ) T := ⟨0, by
      simp only [Set.mem_Icc]
      exact ⟨le_rfl, hT.le⟩⟩
    exact le_trans (abs_nonneg (G (0,t0))) (hM (0,t0))
  have hFbarBoundQ : ∀ᵐ z ∂(volume.restrict Q), ‖Fbar z‖ ≤ M := by
    rw [ae_restrict_iff' hQmeas]
    exact Filter.Eventually.of_forall fun z _ => by
      simpa [Real.norm_eq_abs] using hFbarAbs z
  have hFbarMem : MemLp Fbar ⊤ (volume.restrict Q) :=
    MemLp.of_bound hFbarCont.aestronglyMeasurable.restrict M hFbarBoundQ
  have haBoundQ : ∀ᵐ z ∂(volume.restrict Q), ‖a z‖ ≤ Lx := by
    rw [ae_restrict_iff' hQmeas]
    filter_upwards [haBound] with z hz hzQ
    simpa [a, Fbar] using hz
  have haMeasQ : AEStronglyMeasurable a (volume.restrict Q) :=
    haMeas.aestronglyMeasurable.restrict
  have haMemP : MemLp a p.q (volume.restrict Q) :=
    MemLp.of_bound haMeasQ Lx haBoundQ
  have hweakD (t : Icc (0 : ℝ) T) (i : Fin n) :
      PParabolic.FunctionSpaces.Internal.HasWeakPartialDerivOn D i
        (fun x => F (x,t)) (fun x => a (x,t) i) := by
    intro ψ hψ hψc hψD
    have hglobal : (∫ x, F (x,t) * (fderiv ℝ ψ x)
        (PParabolic.FunctionSpaces.Internal.basisVec i) ∂volume) =
        -(∫ x, a (x,t) i * ψ x ∂volume) := by
      simpa only [Measure.restrict_univ] using hweak t i ψ hψ hψc (subset_univ _)
    have hderivzero (x : Space n) (hx : x ∉ D) :
        (fderiv ℝ ψ x) (PParabolic.FunctionSpaces.Internal.basisVec i) = 0 := by
      have hnot : x ∉ tsupport ψ := fun hmem => hx (hψD hmem)
      rw [fderiv_of_notMem_tsupport ℝ hnot]
      simp
    have hψzero (x : Space n) (hx : x ∉ D) : ψ x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hmem => hx (hψD hmem))
    have hleft : (∫ x in D, F (x,t) * (fderiv ℝ ψ x)
        (PParabolic.FunctionSpaces.Internal.basisVec i) ∂volume) =
        ∫ x, F (x,t) * (fderiv ℝ ψ x)
          (PParabolic.FunctionSpaces.Internal.basisVec i) ∂volume :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [hderivzero x hx, mul_zero]
    have hright : (∫ x in D, a (x,t) i * ψ x ∂volume) =
        ∫ x, a (x,t) i * ψ x ∂volume :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [hψzero x hx, mul_zero]
    calc
      (∫ x in D, F (x,t) * (fderiv ℝ ψ x)
          (PParabolic.FunctionSpaces.Internal.basisVec i) ∂volume) =
        ∫ x, F (x,t) * (fderiv ℝ ψ x)
          (PParabolic.FunctionSpaces.Internal.basisVec i) ∂volume := hleft
      _ = -(∫ x, a (x,t) i * ψ x ∂volume) := hglobal
      _ = -(∫ x in D, a (x,t) i * ψ x ∂volume) := by rw [← hright]
  have htimeD : ∀ φ : Space n × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Q →
      -(∫ z in Q, Fbar z * fderiv ℝ φ z (0,1) ∂volume) =
        ∫ z in Q, b z * φ z ∂volume := by
    intro φ hφ hφc hφQ
    have hQsub : Q ⊆ (Set.univ : Set (Space n)) ×ˢ Ioo (0 : ℝ) T := by
      intro z hz
      rcases Set.mem_prod.mp hz with ⟨hx, ht⟩
      exact ⟨Set.mem_univ _, ht⟩
    have hbase := htimeWeak φ hφ hφc (hφQ.trans hQsub)
    have hFzero (z : Space n × ℝ) (hz : z ∉ Q) :
        Fbar z * fderiv ℝ φ z (0,1) = 0 := by
      have hzK : z ∉ tsupport φ := fun hzK => hz (hφQ hzK)
      have hderiv := fderiv_of_notMem_tsupport ℝ hzK
      simp [hderiv]
    have hbzero (z : Space n × ℝ) (hz : z ∉ Q) : b z * φ z = 0 := by
      have hzK : z ∉ tsupport φ := fun hzK => hz (hφQ hzK)
      simp [image_eq_zero_of_notMem_tsupport hzK]
    have hFset : (∫ z in Q, Fbar z * fderiv ℝ φ z (0,1) ∂volume) =
        ∫ z, Fbar z * fderiv ℝ φ z (0,1) ∂volume :=
      setIntegral_eq_integral_of_forall_compl_eq_zero hFzero
    have hbset : (∫ z in Q, b z * φ z ∂volume) =
        ∫ z, b z * φ z ∂volume :=
      setIntegral_eq_integral_of_forall_compl_eq_zero hbzero
    rw [hFset, hbset]
    linarith [hbase]
  have hsourceMeas : Measurable source := by
    dsimp [source]
    exact hbMeas.sub ((hFbarCont.measurable.sub hGbarCont.measurable).div_const lam)
  have hsourceBoundGlobal : ∀ᵐ z ∂(volume : Measure (Space n × ℝ)),
      |source z| ≤ Lt + 2 * M / lam := by
    filter_upwards [hbBound] with z hb
    dsimp [source]
    have hdiff : |(Fbar z - Gbar z) / lam| ≤ 2 * M / lam := by
      rw [abs_div, abs_of_pos hlam]
      calc
        |Fbar z - Gbar z| / lam ≤ (|Fbar z| + |Gbar z|) / lam := by
          gcongr
          exact abs_sub _ _
        _ ≤ (M + M) / lam := div_le_div_of_nonneg_right
          (add_le_add (hFbarAbs z) (hGbarAbs z)) (le_of_lt hlam)
        _ = 2 * M / lam := by ring
    calc
      |b z - (Fbar z - Gbar z) / lam| ≤ |b z| + |(Fbar z - Gbar z) / lam| := abs_sub _ _
      _ ≤ Lt + 2 * M / lam := add_le_add hb hdiff
  have hsourceBoundQ : ∀ᵐ z ∂(volume.restrict Q),
      |source z| ≤ Lt + 2 * M / lam := by
    rw [ae_restrict_iff' hQmeas]
    filter_upwards [hsourceBoundGlobal] with z hz hzQ
    exact hz
  have hsliceFlux := torus_flux_chart_spacetime hT hlam hLx hLt hG S c hD hDb hsub
  have hfluxIntegrable (φ : Space n × ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
      (hφc : HasCompactSupport φ) :
      Integrable (fun z => inner ℝ (pFlux p (a z))
        (PParabolic.Equation.Internal.Resolutivity.Data.sourceSpatialGradient φ z))
        (volume.restrict Q) := by
    have hgradCont := sourceSpatialGradient_continuous_bounded_source hφ
    obtain ⟨Craw, hCraw⟩ := compact_continuous_norm_bound_bounded_source
      hφc.isCompact hgradCont
    let C : ℝ := |Craw| + 1
    have hCpos : 0 ≤ C := by dsimp [C]; positivity
    have hgradBound (z : Space n × ℝ) :
        ‖PParabolic.Equation.Internal.Resolutivity.Data.sourceSpatialGradient φ z‖ ≤ C := by
      by_cases hz : z ∈ tsupport φ
      · dsimp [C]
        calc
          _ ≤ Craw := hCraw z hz
          _ ≤ |Craw| + 1 := by linarith [le_abs_self Craw]
      · rw [sourceSpatialGradient_zero_off_bounded_source_support z hz]
        simpa only [norm_zero] using hCpos
    have hgradMeas : AEStronglyMeasurable
        (PParabolic.Equation.Internal.Resolutivity.Data.sourceSpatialGradient φ)
        (volume.restrict Q) := hgradCont.aestronglyMeasurable.restrict
    have hgradBoundQ : ∀ᵐ z ∂(volume.restrict Q),
        ‖PParabolic.Equation.Internal.Resolutivity.Data.sourceSpatialGradient φ z‖ ≤ C :=
      Filter.Eventually.of_forall hgradBound
    have hgradMem : MemLp
        (PParabolic.Equation.Internal.Resolutivity.Data.sourceSpatialGradient φ) p.q
        (volume.restrict Q) := MemLp.of_bound hgradMeas C hgradBoundQ
    exact PParabolic.Equation.Internal.integrable_pFlux_inner p haMemP hgradMem
  have htestCombined : ∀ φ : Space n × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Q →
      (∫ z in Q, (-Fbar z * fderiv ℝ φ z (0,1) +
        inner ℝ (pFlux p (a z))
          (PParabolic.Equation.Internal.Resolutivity.Data.sourceSpatialGradient φ z))
          ∂volume) = ∫ z in Q, source z * φ z ∂volume := by
    intro φ hφ hφc hφQ
    have htime := htimeD φ hφ hφc hφQ
    have hflux := hsliceFlux φ hφ hφc hφQ
    let dφ : Space n × ℝ → ℝ := fun z => fderiv ℝ φ z (0,1)
    let fluxφ : Space n × ℝ → ℝ := fun z => inner ℝ (pFlux p (a z))
      (PParabolic.Equation.Internal.Resolutivity.Data.sourceSpatialGradient φ z)
    let diffφ : Space n × ℝ → ℝ := fun z => ((Fbar z - Gbar z) / lam) * φ z
    let bφ : Space n × ℝ → ℝ := fun z => b z * φ z
    let sourceφ : Space n × ℝ → ℝ := fun z => source z * φ z
    have hφCont : Continuous φ := hφ.continuous
    have hK : IsCompact (tsupport φ) := hφc.isCompact
    obtain ⟨Cφraw, hCφraw⟩ := compact_continuous_norm_bound_bounded_source hK hφCont
    let Cφ : ℝ := |Cφraw| + 1
    have hCφpos : 0 ≤ Cφ := by dsimp [Cφ]; positivity
    have hφBound (z : Space n × ℝ) : ‖φ z‖ ≤ Cφ := by
      by_cases hz : z ∈ tsupport φ
      · dsimp [Cφ]
        calc
          _ ≤ Cφraw := hCφraw z hz
          _ ≤ |Cφraw| + 1 := by linarith [le_abs_self Cφraw]
      · have hzero : φ z = 0 := image_eq_zero_of_notMem_tsupport hz
        rw [hzero, norm_zero]
        exact hCφpos
    have hbφMeas : AEStronglyMeasurable bφ (volume.restrict Q) := by
      change AEStronglyMeasurable (fun z => b z * φ z) (volume.restrict Q)
      exact hbMeas.aestronglyMeasurable.restrict.mul hφCont.measurable.aestronglyMeasurable.restrict
    have hbφBound : ∀ᵐ z ∂(volume.restrict Q), ‖bφ z‖ ≤ Lt * Cφ := by
      rw [ae_restrict_iff' hQmeas]
      filter_upwards [hbBound] with z hb hzQ
      dsimp [bφ]
      change |b z * φ z| ≤ Lt * Cφ
      rw [abs_mul]
      have hφabs : |φ z| ≤ Cφ := by simpa [Real.norm_eq_abs] using hφBound z
      exact mul_le_mul hb hφabs (abs_nonneg _) hLt
    have hbφInt : Integrable bφ (volume.restrict Q) :=
      Integrable.of_bound hbφMeas _ hbφBound
    have hdiffMeas : AEStronglyMeasurable diffφ (volume.restrict Q) := by
      change AEStronglyMeasurable (fun z => ((Fbar z - Gbar z) / lam) * φ z)
        (volume.restrict Q)
      exact (((hFbarCont.measurable.sub hGbarCont.measurable).div_const lam).mul
        hφCont.measurable).aestronglyMeasurable.restrict
    have hdiffBound : ∀ᵐ z ∂(volume.restrict Q),
        ‖diffφ z‖ ≤ (2 * M / lam) * Cφ := by
      rw [ae_restrict_iff' hQmeas]
      filter_upwards [] with z hzQ
      dsimp [diffφ]
      rw [abs_mul, abs_div, abs_of_pos hlam]
      have hdiff : |Fbar z - Gbar z| ≤ 2 * M := by
        calc
          _ ≤ |Fbar z| + |Gbar z| := abs_sub _ _
          _ ≤ M + M := add_le_add (hFbarAbs z) (hGbarAbs z)
          _ = 2 * M := by ring
      have hφabs : |φ z| ≤ Cφ := by simpa [Real.norm_eq_abs] using hφBound z
      exact mul_le_mul (div_le_div_of_nonneg_right hdiff (le_of_lt hlam)) hφabs
        (abs_nonneg _) (by positivity)
    have hdiffInt : Integrable diffφ (volume.restrict Q) :=
      Integrable.of_bound hdiffMeas _ hdiffBound
    have hsourceInt : Integrable sourceφ (volume.restrict Q) := by
      have hsourceAE : sourceφ =ᵐ[volume.restrict Q]
          (fun z => bφ z - diffφ z) := by
        filter_upwards [] with z
        dsimp [sourceφ, bφ, diffφ, source]
        ring
      exact (hbφInt.sub hdiffInt).congr hsourceAE.symm
    have hFbarMeasQ : AEStronglyMeasurable Fbar (volume.restrict Q) :=
      hFbarCont.aestronglyMeasurable.restrict
    have hderivCont : Continuous dφ := by
      change Continuous (fun z => (fderiv ℝ φ z) (0,1))
      exact (hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const
    obtain ⟨CdRaw, hCdRaw⟩ := compact_continuous_norm_bound_bounded_source
      hK hderivCont
    let Cd : ℝ := |CdRaw| + 1
    have hCdpos : 0 ≤ Cd := by dsimp [Cd]; positivity
    have hderivBound (z : Space n × ℝ) :
        ‖dφ z‖ ≤ Cd := by
      by_cases hz : z ∈ tsupport φ
      · dsimp [Cd]
        calc
          _ ≤ CdRaw := hCdRaw z hz
          _ ≤ |CdRaw| + 1 := by linarith [le_abs_self CdRaw]
      · have hzderiv : dφ z = 0 := by
          dsimp [dφ]
          exact congrArg (fun L : Space n × ℝ →L[ℝ] ℝ => L (0,1))
            (fderiv_of_notMem_tsupport ℝ hz)
        simp [hzderiv]
        exact hCdpos
    have hFtimeMeas : AEStronglyMeasurable (fun z => Fbar z * dφ z)
        (volume.restrict Q) := hFbarMeasQ.mul hderivCont.measurable.aestronglyMeasurable.restrict
    have hFtimeBound : ∀ᵐ z ∂(volume.restrict Q),
        ‖Fbar z * dφ z‖ ≤ M * Cd := by
      rw [ae_restrict_iff' hQmeas]
      filter_upwards [] with z hzQ
      rw [norm_mul]
      have hFbound : ‖Fbar z‖ ≤ M := by simpa [Real.norm_eq_abs] using hFbarAbs z
      exact mul_le_mul hFbound (hderivBound z) (norm_nonneg _) hM0
    have hFtimeInt : Integrable (fun z => Fbar z * dφ z) (volume.restrict Q) :=
      Integrable.of_bound hFtimeMeas _ hFtimeBound
    have hfluxInt : Integrable fluxφ (volume.restrict Q) := by
      change Integrable (fun z => inner ℝ (pFlux p (a z))
        (PParabolic.Equation.Internal.Resolutivity.Data.sourceSpatialGradient φ z))
        (volume.restrict Q)
      exact hfluxIntegrable φ hφ hφc
    have hFtimeNegInt : Integrable (fun z => -Fbar z * dφ z)
        (volume.restrict Q) := by
      apply hFtimeInt.neg.congr
      filter_upwards [] with z
      simp only [Pi.neg_apply]
      ring
    have hsumInt : Integrable (fun z => -Fbar z * dφ z + fluxφ z)
        (volume.restrict Q) := hFtimeNegInt.add hfluxInt
    have htimeNeg : (∫ z in Q, -Fbar z * dφ z ∂volume) =
        -(∫ z in Q, Fbar z * dφ z ∂volume) := by
      rw [← integral_neg]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun z => by ring
    have hsourceEq : (∫ z in Q, sourceφ z ∂volume) =
        (∫ z in Q, bφ z ∂volume) - (∫ z in Q, diffφ z ∂volume) := by
      rw [← integral_sub hbφInt hdiffInt]
      apply integral_congr_ae
      filter_upwards [] with z
      dsimp [sourceφ, bφ, diffφ, source]
      ring
    calc
      (∫ z in Q, -Fbar z * dφ z + fluxφ z ∂volume) =
          (∫ z in Q, -Fbar z * dφ z ∂volume) +
            (∫ z in Q, fluxφ z ∂volume) := integral_add hFtimeNegInt hfluxInt
      _ = -(∫ z in Q, Fbar z * dφ z ∂volume) +
            (∫ z in Q, fluxφ z ∂volume) := by rw [htimeNeg]
      _ = (∫ z in Q, bφ z ∂volume) -
            (∫ z in Q, diffφ z ∂volume) := by rw [htime, hflux]; ring
      _ = (∫ z in Q, sourceφ z ∂volume) := by
        simpa only [sourceφ] using hsourceEq.symm
  have hsourceBound : ∀ᵐ z ∂(volume.restrict Q), |source z| ≤ Lt + 2 * M / lam :=
    hsourceBoundQ
  refine ⟨hFcont, haMeas, hFbarMem, hmemLpQ.1, haMemP, hmemLpQ.2, hweakD,
    htimeD, hsourceMeas, htestCombined, hsourceBound⟩

end PParabolic.Equation.Internal.Resolutivity.Periodic

end
