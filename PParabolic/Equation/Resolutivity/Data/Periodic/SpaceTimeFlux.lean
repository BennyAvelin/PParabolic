/- ----------------------------------------------------------------------------
Copyright (c) 2026 Benny Avelin. All rights reserved.
Authors: Benny Avelin
-----------------------------------------------------------------------------/

module

public import PParabolic.Equation.Resolutivity.Data.Periodic.SliceEuler
public import PParabolic.Equation.Resolutivity.Data.SliceFubini
import PParabolic.Equation.Resolutivity.Data.DerivativesDetail
import PParabolic.Equation.Operator.Euler.FluxPairing
import Mathlib.Topology.Covering.AddCircle

@[expose] public section

open MeasureTheory Set Topology
open scoped ENNReal

noncomputable section

namespace PParabolic.Equation.Internal.Resolutivity.Periodic

open PParabolic.FunctionSpaces.Internal.Periodic
open PParabolic.Equation.Internal.Resolutivity.Data

private theorem clampedTime_lipschitz_for_chart {T : ℝ} (hT : 0 < T) :
    LipschitzWith 1 (PParabolic.Equation.Internal.Resolutivity.Data.clampedTime hT) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  change dist (min (max s 0) T) (min (max t 0) T) ≤
    (1 : ℝ) * dist s t
  simpa [min_comm] using
    (LipschitzWith.id.max_const (0 : ℝ)).const_min T |>.dist_le_mul s t

private theorem compact_continuous_norm_bound
    {X : Type*} [TopologicalSpace X] {E : Type*} [NormedAddCommGroup E]
    {K : Set X} (hK : IsCompact K) {f : X → E} (hf : Continuous f) :
    ∃ C : ℝ, ∀ x ∈ K, ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hK.bddAbove_image ((continuous_norm.comp hf).continuousOn)
  exact ⟨C, fun x hx => hC ⟨x, hx, rfl⟩⟩

private theorem integrable_of_ae_bound_zero_outside_compact
    {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [T2Space X]
    [BorelSpace X] [LocallyCompactSpace X] {μ : Measure X}
    [IsLocallyFiniteMeasure μ] {f : X → ℝ} {K : Set X}
    (hK : IsCompact K) (hf : AEStronglyMeasurable f μ) (C : ℝ)
    (hbound : ∀ᵐ x ∂μ, ‖f x‖ ≤ C)
    (hzero : ∀ x, x ∉ K → f x = 0) : Integrable f μ := by
  have hKmeas : MeasurableSet K := hK.isClosed.measurableSet
  have hKfinite : μ K < (⊤ : ℝ≥0∞) := hK.measure_lt_top
  have hKfin : IsFiniteMeasure (μ.restrict K) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hKfinite⟩
  have hboundK : ∀ᵐ x ∂μ.restrict K, ‖f x‖ ≤ C := by
    rw [ae_restrict_iff' hKmeas]
    filter_upwards [hbound] with x hx hxK
    exact hx
  have hKInt : Integrable f (μ.restrict K) :=
    @Integrable.of_bound X ℝ _ _ (μ.restrict K) hKfin f hf.restrict C hboundK
  have hInd : Integrable (K.indicator f) μ :=
    (integrable_indicator_iff hKmeas).2 hKInt
  have hEq : f =ᵐ[μ] K.indicator f := by
    filter_upwards with x
    by_cases hx : x ∈ K
    · simp [hx]
    · simp [hx, hzero x hx]
  exact hInd.congr hEq.symm

private theorem sourceSpatialGradient_continuous_chart {n : ℕ}
    {φ : Space n × ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    Continuous (PParabolic.Equation.Internal.Resolutivity.Data.sourceSpatialGradient φ) := by
  change Continuous (fun z => HilbertVec.ofVec (fun i =>
    (fderiv ℝ φ z) (PParabolic.FunctionSpaces.Internal.basisVec i, 0)))
  exact (PParabolic.HilbertVec.ofVecL n).continuous.comp
    (continuous_pi fun i =>
      (hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const)

private theorem sourceSpatialGradient_zero_off_chart_support {n : ℕ}
    {φ : Space n × ℝ → ℝ} (z : Space n × ℝ)
    (hz : z ∉ tsupport φ) :
    PParabolic.Equation.Internal.Resolutivity.Data.sourceSpatialGradient φ z = 0 := by
  apply PiLp.ext
  intro i
  simp [PParabolic.Equation.Internal.Resolutivity.Data.sourceSpatialGradient,
    fderiv_of_notMem_tsupport ℝ hz]

theorem torus_flux_chart_spacetime {n : ℕ} {ℓ T lam M Lx Lt : ℝ} [Fact (0 < ℓ)] {p : Exponent}
    (hT : 0 < T) (hlam : 0 < lam) (hLx : 0 ≤ Lx) (hLt : 0 ≤ Lt)
    {G : FlatTorus n ℓ × Icc (0 : ℝ) T → ℝ} (hG : Continuous G)
    (S : ResolventSlab p T lam G M Lx Lt)
    (c : Space n) {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hsub : D ⊆ cube ℓ c) :
    let Q := D ×ˢ Ioo (0 : ℝ) T
    let Fbar := clampedExtension hT (pullbackSlab S.rep)
    let Gbar := clampedExtension hT (pullbackSlab G)
    let a := spatialDifferenceQuotientLimit Fbar
    ∀ φ : Space n × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Q →
      (∫ z in Q, inner ℝ (pFlux p (a z)) (sourceSpatialGradient φ z) ∂volume) =
        -(∫ z in Q, ((Fbar z - Gbar z) / lam) * φ z ∂volume) := by
  let Q : Set (Space n × ℝ) := D ×ˢ Ioo (0 : ℝ) T
  let Fbar : Space n × ℝ → ℝ :=
    PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT
      (pullbackSlab S.rep)
  let Gbar : Space n × ℝ → ℝ :=
    PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT
      (pullbackSlab G)
  let a : Space n × ℝ → HilbertVec n :=
    PParabolic.Equation.Internal.Resolutivity.Data.spatialDifferenceQuotientLimit Fbar
  change ∀ φ : Space n × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
    tsupport φ ⊆ Q →
      (∫ z in Q, inner ℝ (pFlux p (a z))
        (PParabolic.Equation.Internal.Resolutivity.Data.sourceSpatialGradient φ z) ∂volume) =
        -(∫ z in Q, ((Fbar z - Gbar z) / lam) * φ z ∂volume)
  intro φ hφ hφc hφQ
  let μx : Measure (Space n) := volume.restrict D
  let μt : Measure ℝ := volume.restrict (Ioo (0 : ℝ) T)
  have hμxFinite : IsFiniteMeasure μx := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  have htimeVol : volume (Ioo (0 : ℝ) T) < ⊤ := by
    calc
      volume (Ioo (0 : ℝ) T) ≤ volume (Icc (0 : ℝ) T) :=
        measure_mono (Ioo_subset_Icc_self)
      _ < ⊤ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) T)).measure_lt_top
  have hμtFinite : IsFiniteMeasure μt := isFiniteMeasure_restrict.mpr htimeVol.ne
  letI : IsFiniteMeasure μx := hμxFinite
  letI : IsFiniteMeasure μt := hμtFinite
  have hQmeas : MeasurableSet Q := hD.measurableSet.prod isOpen_Ioo.measurableSet
  have hprodMeasure : μx.prod μt = volume.restrict Q := by
    dsimp [μx, μt, Q]
    simpa only [Measure.volume_eq_prod] using
      (Measure.prod_restrict (μ := (volume : Measure (Space n)))
        (ν := (volume : Measure ℝ)) D (Ioo (0 : ℝ) T))
  have hquot : Continuous (quotient ℓ : Space n → FlatTorus n ℓ) := by
    exact continuous_pi fun i =>
      (AddCircle.isLocalHomeomorph_coe ℓ).continuous.comp (continuous_apply i)
  have hregular := pullback_slab_regular S hLx
  let F : Space n × Icc (0 : ℝ) T → ℝ := pullbackSlab S.rep
  have hsp : ∀ t x y, dist (F (x,t)) (F (y,t)) ≤
      Lx * ‖HilbertVec.ofVec (x-y)‖ := by
    simpa [F] using hregular.2.1
  have htime : ∀ x s t, dist (F (x,s)) (F (x,t)) ≤ Lt * dist s t := by
    simpa [F] using hregular.2.2
  have hjoint := PParabolic.Equation.Internal.Resolutivity.Data.jointly_borel_spatial_time_derivatives
    hT hLx hLt F (by simpa [F] using hregular.1) hsp htime
  rcases hjoint with ⟨haMeas, _, haBound, _, _, _, _⟩
  have hclampCont : Continuous (fun z : Space n × ℝ =>
      (z.1, PParabolic.Equation.Internal.Resolutivity.Data.clampedTime hT z.2)) :=
    Continuous.prodMk continuous_fst
      ((clampedTime_lipschitz_for_chart hT).continuous.comp continuous_snd)
  have hFbarCont : Continuous Fbar := hregular.1.comp hclampCont
  have hGpullCont : Continuous (pullbackSlab G) := by
    change Continuous (fun z : Space n × Icc (0 : ℝ) T =>
      G (quotient ℓ z.1, z.2))
    exact hG.comp (Continuous.prodMk (hquot.comp continuous_fst) continuous_snd)
  have hGbarCont : Continuous Gbar := hGpullCont.comp hclampCont
  let K : Set (Space n × ℝ) := tsupport φ
  have hK : IsCompact K := hφc.isCompact
  have hφCont : Continuous φ := hφ.continuous
  have hgradCont := sourceSpatialGradient_continuous_chart hφ
  have hgradZero (z : Space n × ℝ) (hz : z ∉ K) :
      PParabolic.Equation.Internal.Resolutivity.Data.sourceSpatialGradient φ z = 0 :=
    sourceSpatialGradient_zero_off_chart_support z hz
  obtain ⟨Cφraw, hCφraw⟩ := compact_continuous_norm_bound hK hφCont
  let Cφ : ℝ := |Cφraw| + 1
  have hCφpos : 0 ≤ Cφ := by dsimp [Cφ]; positivity
  have hφBound (z : Space n × ℝ) : ‖φ z‖ ≤ Cφ := by
    by_cases hz : z ∈ K
    · dsimp [Cφ]
      calc
        _ ≤ Cφraw := hCφraw z hz
        _ ≤ |Cφraw| + 1 := by linarith [le_abs_self Cφraw]
    · have hzero : φ z = 0 := image_eq_zero_of_notMem_tsupport hz
      rw [hzero, norm_zero]
      exact hCφpos
  obtain ⟨CFraw, hCFraw⟩ := compact_continuous_norm_bound hK hFbarCont
  let CF : ℝ := |CFraw| + 1
  have hCFpos : 0 ≤ CF := by dsimp [CF]; positivity
  have hFbarBound (z : Space n × ℝ) (hz : z ∈ K) : ‖Fbar z‖ ≤ CF := by
    dsimp [CF]
    calc
      _ ≤ CFraw := hCFraw z hz
      _ ≤ |CFraw| + 1 := by linarith [le_abs_self CFraw]
  obtain ⟨CGraw, hCGraw⟩ := compact_continuous_norm_bound hK hGbarCont
  let CG : ℝ := |CGraw| + 1
  have hCGpos : 0 ≤ CG := by dsimp [CG]; positivity
  have hGbarBound (z : Space n × ℝ) (hz : z ∈ K) : ‖Gbar z‖ ≤ CG := by
    dsimp [CG]
    calc
      _ ≤ CGraw := hCGraw z hz
      _ ≤ |CGraw| + 1 := by linarith [le_abs_self CGraw]
  obtain ⟨CgradRaw, hCgradRaw⟩ :=
    compact_continuous_norm_bound hK hgradCont
  let Cgrad : ℝ := |CgradRaw| + 1
  have hCgradpos : 0 ≤ Cgrad := by dsimp [Cgrad]; positivity
  have hgradBound (z : Space n × ℝ) :
      ‖PParabolic.Equation.Internal.Resolutivity.Data.sourceSpatialGradient φ z‖ ≤ Cgrad := by
    by_cases hz : z ∈ K
    · dsimp [Cgrad]
      calc
        _ ≤ CgradRaw := hCgradRaw z hz
        _ ≤ |CgradRaw| + 1 := by linarith [le_abs_self CgradRaw]
    · rw [hgradZero z hz]
      simp only [norm_zero]
      exact hCgradpos
  have hfluxMeas : Measurable (fun z : Space n × ℝ => pFlux p (a z)) :=
    (PParabolic.Equation.Internal.continuous_pFlux p).measurable.comp haMeas
  have hfluxBound : ∀ᵐ z ∂(volume : Measure (Space n × ℝ)),
      ‖pFlux p (a z)‖ ≤ Lx ^ (p.val - 1) := by
    filter_upwards [haBound] with z hz
    rw [PParabolic.Equation.Internal.norm_pFlux]
    exact Real.rpow_le_rpow (norm_nonneg _) hz (sub_pos.mpr p.one_lt).le
  let hfluxFun : Space n × ℝ → ℝ := fun z =>
    inner ℝ (pFlux p (a z))
      (PParabolic.Equation.Internal.Resolutivity.Data.sourceSpatialGradient φ z)
  let hsourceFun : Space n × ℝ → ℝ := fun z => ((Fbar z - Gbar z) / lam) * φ z
  have hfluxAES : AEStronglyMeasurable hfluxFun (volume : Measure (Space n × ℝ)) := by
    simpa [hfluxFun] using hfluxMeas.aestronglyMeasurable.inner hgradCont.aestronglyMeasurable
  have hfluxBoundAE : ∀ᵐ z ∂(volume : Measure (Space n × ℝ)),
      ‖hfluxFun z‖ ≤ (Lx ^ (p.val - 1)) * Cgrad := by
    filter_upwards [hfluxBound] with z hz
    dsimp [hfluxFun]
    calc
      |inner ℝ (pFlux p (a z))
          (PParabolic.Equation.Internal.Resolutivity.Data.sourceSpatialGradient φ z)| =
          ‖inner ℝ (pFlux p (a z))
            (PParabolic.Equation.Internal.Resolutivity.Data.sourceSpatialGradient φ z)‖ := by
              rw [Real.norm_eq_abs]
      _ ≤ ‖pFlux p (a z)‖ *
          ‖PParabolic.Equation.Internal.Resolutivity.Data.sourceSpatialGradient φ z‖ :=
        norm_inner_le_norm _ _
      _ ≤ (Lx ^ (p.val - 1)) * Cgrad := by
        exact mul_le_mul hz (hgradBound z) (norm_nonneg _) (by positivity)
  have hsourceAES : AEStronglyMeasurable hsourceFun (volume : Measure (Space n × ℝ)) := by
    change AEStronglyMeasurable (fun z => ((Fbar z - Gbar z) / lam) * φ z)
      (volume : Measure (Space n × ℝ))
    exact (((hFbarCont.measurable.sub hGbarCont.measurable).div_const lam).mul
      hφCont.measurable).aestronglyMeasurable
  have hsourceBoundAE : ∀ᵐ z ∂(volume : Measure (Space n × ℝ)),
      ‖hsourceFun z‖ ≤ ((CF + CG) / lam) * Cφ := by
    filter_upwards [] with z
    by_cases hz : z ∈ K
    · dsimp [hsourceFun]
      rw [abs_mul, abs_div, abs_of_pos hlam]
      have hφabs : |φ z| ≤ Cφ := by simpa [Real.norm_eq_abs] using hφBound z
      have hdiff : |Fbar z - Gbar z| ≤ CF + CG := by
        calc
          _ ≤ |Fbar z| + |Gbar z| := abs_sub _ _
          _ = ‖Fbar z‖ + ‖Gbar z‖ := by rw [Real.norm_eq_abs, Real.norm_eq_abs]
          _ ≤ CF + CG := add_le_add (hFbarBound z hz) (hGbarBound z hz)
      exact mul_le_mul
        (div_le_div_of_nonneg_right hdiff (le_of_lt hlam)) hφabs
        (abs_nonneg _) (by positivity)
    · have hzero : φ z = 0 := image_eq_zero_of_notMem_tsupport hz
      simp [hsourceFun, hzero]
      positivity
  have hfluxBoundQ : ∀ᵐ z ∂(volume.restrict Q),
      ‖hfluxFun z‖ ≤ (Lx ^ (p.val - 1)) * Cgrad := by
    rw [ae_restrict_iff' hQmeas]
    filter_upwards [hfluxBoundAE] with z hz hzQ
    exact hz
  have hsourceBoundQ : ∀ᵐ z ∂(volume.restrict Q),
      ‖hsourceFun z‖ ≤ ((CF + CG) / lam) * Cφ := by
    rw [ae_restrict_iff' hQmeas]
    filter_upwards [hsourceBoundAE] with z hz hzQ
    exact hz
  have hfluxProdMeas : AEStronglyMeasurable hfluxFun (μx.prod μt) := by
    rw [hprodMeasure]
    exact hfluxAES.restrict
  have hsourceProdMeas : AEStronglyMeasurable hsourceFun (μx.prod μt) := by
    rw [hprodMeasure]
    exact hsourceAES.restrict
  have hfluxProdBound : ∀ᵐ z ∂(μx.prod μt),
      ‖hfluxFun z‖ ≤ (Lx ^ (p.val - 1)) * Cgrad := by
    rw [hprodMeasure]
    exact hfluxBoundQ
  have hsourceProdBound : ∀ᵐ z ∂(μx.prod μt),
      ‖hsourceFun z‖ ≤ ((CF + CG) / lam) * Cφ := by
    rw [hprodMeasure]
    exact hsourceBoundQ
  have hfluxInt : Integrable hfluxFun (μx.prod μt) :=
    Integrable.of_bound hfluxProdMeas _ hfluxProdBound
  have hsourceInt : Integrable hsourceFun (μx.prod μt) :=
    Integrable.of_bound hsourceProdMeas _ hsourceProdBound
  have hslice : ∀ t : ℝ,
      (∫ x in D, hfluxFun (x,t) ∂volume) =
        -(∫ x in D, hsourceFun (x,t) ∂volume) := by
    intro t
    by_cases ht : t ∈ Ioo (0 : ℝ) T
    · let ts : Icc (0 : ℝ) T := ⟨t, Ioo_subset_Icc_self ht⟩
      let ψ : Space n → ℝ := fun x => φ (x,t)
      have hsliceφ := PParabolic.Equation.Internal.Resolutivity.Data.slice_contDiff_compact
        hφ hφc t
      have hψD : tsupport ψ ⊆ D := by
        intro x hx
        have hmap : Continuous (fun y : Space n => (y,t)) := by fun_prop
        have hxK : (x,t) ∈ K := by
          have hcomp := tsupport_comp_subset_preimage (g := φ)
            (f := fun y : Space n => (y,t)) hmap
          exact hcomp hx
        have hxQ := hφQ hxK
        exact (Set.mem_prod.mp hxQ).1
      have hchart := torus_euler_chart_slice hlam S c hD hsub ts ψ
        hsliceφ.1 hsliceφ.2 hψD
      have hpull := pullback_slab_quotient_gradient hT hLx hLt S c hD hDb hsub ts
      have hpull' : (fun x => a (x,t)) =ᵐ[volume.restrict D]
          (fun x => gradient (S.graphAt ts) (quotient ℓ x)) := by
        change (fun x => PParabolic.Equation.Internal.Resolutivity.Data.spatialDifferenceQuotientLimit
          (PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT
            (pullbackSlab S.rep)) (x,t)) =ᵐ[volume.restrict D] _
        exact hpull
      have hgradSlice (x : Space n) :
          PParabolic.FunctionSpaces.smoothSpatialGradient ψ x =
            PParabolic.Equation.Internal.Resolutivity.Data.sourceSpatialGradient φ (x,t) := by
        apply PiLp.ext
        intro i
        simp [ψ, PParabolic.FunctionSpaces.smoothSpatialGradient,
          PParabolic.Equation.Internal.Resolutivity.Data.sourceSpatialGradient,
          PParabolic.Equation.Internal.Resolutivity.Data.fderiv_slice_apply hφ t x i]
      have hfluxLocal : (fun x => hfluxFun (x,t)) =ᵐ[volume.restrict D]
          (fun x => inner ℝ (pFlux p (gradient (S.graphAt ts) (quotient ℓ x)))
            (PParabolic.FunctionSpaces.smoothSpatialGradient ψ x)) := by
        filter_upwards [hpull'] with x hx
        change inner ℝ (pFlux p (a (x,t)))
            (PParabolic.Equation.Internal.Resolutivity.Data.sourceSpatialGradient φ (x,t)) =
          inner ℝ (pFlux p (gradient (S.graphAt ts) (quotient ℓ x)))
            (PParabolic.FunctionSpaces.smoothSpatialGradient ψ x)
        rw [hx]
        exact congrArg (fun w : HilbertVec n => inner ℝ
          (pFlux p (gradient (S.graphAt ts) (quotient ℓ x))) w) (hgradSlice x).symm
      have hfluxD := integral_congr_ae hfluxLocal
      have hclamp : PParabolic.Equation.Internal.Resolutivity.Data.clampedTime hT t = ts := by
        apply Subtype.ext
        change min (max t 0) T = t
        rw [max_eq_left ht.1.le, min_eq_left ht.2.le]
      have hbarF (x : Space n) : Fbar (x,t) = pullbackSlab S.rep (x,ts) := by
        simp [Fbar, PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension,
          hclamp]
      have hbarG (x : Space n) : Gbar (x,t) = pullbackSlab G (x,ts) := by
        simp [Gbar, PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension,
          hclamp]
      have hsourceD : (∫ x in D, hsourceFun (x,t) ∂volume) =
          ∫ x in D, ((pullbackSlab S.rep (x,ts) - pullbackSlab G (x,ts)) / lam) * ψ x
            ∂volume := by
        apply setIntegral_congr_fun hD.measurableSet
        intro x hx
        change ((Fbar (x,t) - Gbar (x,t)) / lam) * φ (x,t) =
          ((pullbackSlab S.rep (x,ts) - pullbackSlab G (x,ts)) / lam) * ψ x
        rw [hbarF x, hbarG x]
      calc
        (∫ x in D, hfluxFun (x,t) ∂volume) =
            ∫ x in D, inner ℝ (pFlux p (gradient (S.graphAt ts) (quotient ℓ x)))
              (PParabolic.FunctionSpaces.smoothSpatialGradient ψ x) ∂volume := hfluxD
        _ = -(∫ x in D,
            ((pullbackSlab S.rep (x,ts) - pullbackSlab G (x,ts)) / lam) * ψ x ∂volume) := hchart
        _ = -(∫ x in D, hsourceFun (x,t) ∂volume) := by rw [hsourceD]
    · have hnotK (x : Space n) : (x,t) ∉ K := by
        intro hxK
        exact ht ((Set.mem_prod.mp (hφQ hxK)).2)
      have hφzero (x : Space n) : φ (x,t) = 0 :=
        image_eq_zero_of_notMem_tsupport (hnotK x)
      have hgradzero (x : Space n) :
          PParabolic.Equation.Internal.Resolutivity.Data.sourceSpatialGradient φ (x,t) = 0 :=
        sourceSpatialGradient_zero_off_chart_support (x,t) (hnotK x)
      simp [hfluxFun, hsourceFun, hφzero, hgradzero]
  have hfluxFubini := integral_prod_symm hfluxFun hfluxInt
  have hsourceFubini := integral_prod_symm hsourceFun hsourceInt
  have hfluxIter :
      (∫ z in Q, hfluxFun z ∂volume) =
        ∫ t in Ioo (0 : ℝ) T, ∫ x in D, hfluxFun (x,t) ∂volume ∂volume := by
    calc
      _ = ∫ z, hfluxFun z ∂(volume.restrict Q) := rfl
      _ = ∫ z, hfluxFun z ∂(μx.prod μt) := by rw [hprodMeasure]
      _ = ∫ t in Ioo (0 : ℝ) T, ∫ x in D, hfluxFun (x,t) ∂volume ∂volume := hfluxFubini
  have hsourceIter :
      (∫ z in Q, hsourceFun z ∂volume) =
        ∫ t in Ioo (0 : ℝ) T, ∫ x in D, hsourceFun (x,t) ∂volume ∂volume := by
    calc
      _ = ∫ z, hsourceFun z ∂(volume.restrict Q) := rfl
      _ = ∫ z, hsourceFun z ∂(μx.prod μt) := by rw [hprodMeasure]
      _ = ∫ t in Ioo (0 : ℝ) T, ∫ x in D, hsourceFun (x,t) ∂volume ∂volume := hsourceFubini
  have hiter :
      (∫ t in Ioo (0 : ℝ) T, ∫ x in D, hfluxFun (x,t) ∂volume ∂volume) =
        -(∫ t in Ioo (0 : ℝ) T, ∫ x in D, hsourceFun (x,t) ∂volume ∂volume) := by
    calc
      _ = ∫ t in Ioo (0 : ℝ) T, -(∫ x in D, hsourceFun (x,t) ∂volume) ∂volume := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall hslice
      _ = -(∫ t in Ioo (0 : ℝ) T, ∫ x in D, hsourceFun (x,t) ∂volume ∂volume) :=
        integral_neg _
  calc
    (∫ z in Q, hfluxFun z ∂volume) =
        ∫ t in Ioo (0 : ℝ) T, ∫ x in D, hfluxFun (x,t) ∂volume ∂volume := hfluxIter
    _ = -(∫ t in Ioo (0 : ℝ) T, ∫ x in D, hsourceFun (x,t) ∂volume ∂volume) := hiter
    _ = -(∫ z in Q, hsourceFun z ∂volume) := by rw [← hsourceIter]

end PParabolic.Equation.Internal.Resolutivity.Periodic

end
