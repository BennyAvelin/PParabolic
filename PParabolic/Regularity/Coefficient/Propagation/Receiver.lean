/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import PParabolic.Regularity.Coefficient.Propagation.FinitePropagation
public import PParabolic.Analysis.Geometry.EssentialLowerLimitTranslation
public import PParabolic.Analysis.PositivePartEnergy
public import PParabolic.Equation.Coefficient.Weak
public import PParabolic.Equation.Weak.AveragedResidual.Quotient
public import PParabolic.Equation.Weak.Basic.DownwardJump
public import PParabolic.Equation.Weak.CarrierAdapters
public import PParabolic.Equation.Weak.WeakTruncation
public import PParabolic.Equation.Weak.Renormalized.GradientLimits
public import PParabolic.Equation.Weak.Testing.ScalarPrimitive
public import PParabolic.FunctionSpaces.Sobolev.Nonlinear.Test
public import PParabolic.Analysis.SmoothApproximation.TransitionPrimitive
public import PParabolic.Regularity.Degenerate.Plateau.ExistsPlateauPersistence
public import PParabolic.Regularity.Plateau.EnergyPaths
public import PParabolic.Regularity.Singular.Lower.RawOrder
public import PParabolic.Supersolutions.API.HasInitialTraceAtLeast

/-! # Preservation and reception of a lower bound

The deficit route of `lem:persistence`, with the receiver for `lem:reception`
and the synchronization windows for `eq:weak-harnack`.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology ContDiff InnerProductSpace

namespace PParabolic.Coefficient.Propagation

open Equation.LocalEnergy.Weak (cylinderMeasure initialTraceFilter)
open Equation.Internal.LocalEnergy.Weak.AveragedResidual
  (sourceTimeExtension sourceTimeExtension_memLp forwardDifferenceQuotient)
open FunctionSpaces
open FunctionSpaces.Evolution (HPath ClosedTime)
open Analysis.Internal (movingTimeAverage)

open PParabolic.Coefficient.Propagation.Internal (propagationTime FinitePropagationAt)


open Equation.Internal.LocalEnergy.Weak (ae_spatial_sections)

/-- A positive-radius trace ball in `lem:persistence` has positive spatial volume. -/
private theorem volume_quantitativePhysicalBall_pos {n : ℕ} (x₀ : Space n) {r : ℝ}
    (hr : 0 < r) : 0 < (volume : Measure (Space n)) (quantitativePhysicalBall x₀ r) :=
  (FunctionSpaces.Internal.isOpen_quantitativePhysicalBall x₀ r).measure_pos volume
    ⟨x₀, by simpa [quantitativePhysicalBall, Analysis.spatialLength_eq_norm] using hr⟩

/-- Positive part of the deficit below a floor (`lem:persistence`). -/
def deficit {X : Type*} (b : ℝ) (v : X → ℝ) : X → ℝ := fun z => max (b - v z) 0

/-- Spatial gradient associated to the deficit below a floor (`lem:persistence`). -/
def deficitGradient {n : ℕ} (b : ℝ) (v : Space n × ℝ → ℝ)
    (G : Space n × ℝ → HilbertVec n) : Space n × ℝ → HilbertVec n :=
  fun z => if v z < b then -G z else 0

/-- The Sobolev and integrability data of the deficit with its masked gradient (`lem:persistence`). -/
theorem deficit_weakData {n : ℕ} (p : Exponent) {ν Λ : ℝ} (A : StructureOperator n)
    [IsPStructure p ν Λ A] {U : Set (Space n × ℝ)}
    {v : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hv : WeakData p A U v G 0) (b : ℝ) :
    WeakData p A U (deficit b v) (deficitGradient b v G) 0 := by
  have hm := WeakData.of_rawEnergy (p := p) (ν := ν) (Λ := Λ) (A := A) hv.isOpen
    (hv.rawEnergy.min_const b) hv.source_memLp
  have hn := (hm.neg (ν := ν) (Λ := Λ)).add_const b
  have hval : (fun z => (-(fun y => min (v y) b)) z + b) = deficit b v := by
    funext z
    change -min (v z) b + b = max (b - v z) 0
    rcases le_total (v z) b with h | h
    · rw [min_eq_left h, max_eq_left (sub_nonneg.mpr h)]
      ring
    · rw [min_eq_right h, max_eq_right (sub_nonpos.mpr h)]
      ring
  have hgrad : -(fun z => if v z < b then G z else 0) = deficitGradient b v G := by
    funext z
    by_cases h : v z < b <;> simp [deficitGradient, h]
  simpa only [hval, hgrad, neg_zero] using hn

/-- Bounds of the deficit for a nonnegative state (`lem:persistence`). -/
theorem deficit_bounds {b v : ℝ} (hb : 0 ≤ b) (hv : 0 ≤ v) :
    0 ≤ max (b - v) 0 ∧ max (b - v) 0 ≤ b :=
  ⟨le_max_right _ _, max_le (sub_le_self _ hv) hb⟩

/-- An initial floor attained in L² gives a zero deficit trace (`lem:persistence`). -/
theorem deficit_zeroTrace_of_l2 {n : ℕ} {D : Set (Space n)} {s S b : ℝ}
    {v : Space n × ℝ → ℝ} {v₀ : Space n → ℝ}
    (hD : 0 < (volume : Measure (Space n)) D) (hsS : s < S)
    (hv₀ : AEStronglyMeasurable v₀ (volume.restrict D))
    (hfloor : ∀ᵐ x ∂volume.restrict D, b ≤ v₀ x)
    (htrace : Tendsto (fun t => eLpNorm (fun x => v (x,t) - v₀ x) 2 (volume.restrict D))
      (initialTraceFilter s S) (𝓝 0)) :
    HasZeroInitialTrace D s S (deficit b v) := by
  refine ⟨hD, hsS, ?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htrace
    (Eventually.of_forall fun _ => zero_le)
  filter_upwards [htrace.eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < ⊤ by simp))]
    with t ht
  have hm := (aestronglyMeasurable_of_eLpNorm_lt_top ht).add hv₀
  have hv : AEStronglyMeasurable (fun x => v (x,t)) (volume.restrict D) := by
    exact hm.congr (Eventually.of_forall fun x => sub_add_cancel (v (x,t)) (v₀ x))
  apply eLpNorm_mono_ae
    (((continuous_const.sub continuous_id).max continuous_const :
      Continuous (fun r : ℝ => max (b - r) 0)).comp_aestronglyMeasurable hv)
  filter_upwards [hfloor] with x hx
  change ‖deficit b v (x,t)‖ ≤ ‖v (x,t) - v₀ x‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ deficit b v (x,t) from le_max_right _ _)]
  exact max_le ((sub_le_sub_right hx _).trans (by simpa only [neg_sub] using neg_le_abs (v (x,t) - v₀ x))) (abs_nonneg _)

/-- Nonnegative forcing gives the homogeneous supersolution inequality (`lem:persistence`). -/
theorem homogeneous_supersolution_of_nonneg_source {n : ℕ} {p : Exponent}
    {A : StructureOperator n} {U : Set (Space n × ℝ)} {u f : Space n × ℝ → ℝ}
    {G : Space n × ℝ → HilbertVec n}
    (hu : IsWeakSupersolutionWith p A U u G f)
    (hf : ∀ᵐ z ∂volume.restrict U, 0 ≤ f z) :
    IsWeakSupersolutionWith p A U u G := by
  refine ⟨{ hu.1 with source_memLp := MemLp.zero }, ?_⟩
  intro φ hφ
  have hnon : 0 ≤ ∫ z in U, f z * φ.val z := by
    apply integral_nonneg_of_ae
    exact hf.mono fun z hz => mul_nonneg hz (hφ z)
  simpa only [Pi.zero_apply, zero_mul, integral_zero] using hnon.trans (hu.2 φ hφ)

/-- Bounded measurable slices with a pointwise right trace on a common good
set give the requisite essential L² trace of the deficit on a spatial set (`lem:persistence`). -/
theorem deficit_zeroTrace_of_ae_right_limit {n : ℕ} {D : Set (Space n)}
    [IsFiniteMeasure (volume.restrict D)] {s S b : ℝ}
    (hD : 0 < (volume : Measure (Space n)) D) (hsS : s < S) (hb : 0 < b)
    {v : Space n × ℝ → ℝ} {v₀ : Space n → ℝ}
    (E : Set ℝ) (hE : volume Eᶜ = 0)
    (hMeas : ∀ t ∈ E ∩ Ioo s S,
      AEStronglyMeasurable (fun x => v (x,t)) (volume.restrict D))
    (hNonneg : ∀ t ∈ E ∩ Ioo s S, ∀ᵐ x ∂volume.restrict D, 0 ≤ v (x,t))
    (hLimit : ∀ᵐ x ∂volume.restrict D,
      Tendsto (fun t => v (x,t)) (𝓝[E ∩ Ioo s S] s) (𝓝 (v₀ x)))
    (hFloor : ∀ᵐ x ∂volume.restrict D, b ≤ v₀ x) :
    HasZeroInitialTrace D s S (deficit b v) := by
  refine ⟨hD, hsS, ?_⟩
  let μ := volume.restrict D
  let l := 𝓝[E ∩ Ioo s S] s
  let F := fun t (x : Space n) => ‖deficit b v (x,t)‖ₑ ^ (2 : ℝ)
  have hm : ∀ᶠ t in l, AEMeasurable (F t) μ := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hd := ((continuous_const.sub continuous_id).max continuous_const :
        Continuous (fun r : ℝ => max (b - r) 0)).comp_aestronglyMeasurable (hMeas t ht)
    exact hd.enorm.pow_const _
  have hbound : ∀ᶠ t in l, ∀ᵐ x ∂μ, F t x ≤ ENNReal.ofReal b ^ (2 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    filter_upwards [hNonneg t ht] with x hx
    apply ENNReal.rpow_le_rpow _ (by norm_num)
    rw [Real.enorm_eq_ofReal (show 0 ≤ deficit b v (x,t) from le_max_right _ _)]
    exact ENNReal.ofReal_le_ofReal (max_le (sub_le_self _ hx) hb.le)
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun t => F t x) l (𝓝 0) := by
    filter_upwards [hLimit, hFloor] with x hx ho
    have hd : Tendsto (fun t => deficit b v (x,t)) l (𝓝 0) := by
      have h := ( (tendsto_const_nhds : Tendsto (fun _ : ℝ => b) l (𝓝 b)).sub hx).max
        (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) l (𝓝 0))
      simpa only [deficit, max_eq_right (sub_nonpos.mpr ho)] using
        (h : Tendsto (fun t => max (b - v (x,t)) 0) l (𝓝 (max (b - v₀ x) 0)))
    have hen : Tendsto (fun t => ‖deficit b v (x,t)‖ₑ) l (𝓝 (0 : ℝ≥0∞)) := by
      simpa only [enorm_zero, Function.comp_def] using (continuous_enorm.tendsto (0 : ℝ)).comp hd
    have he := (ENNReal.continuous_rpow_const (y := (2 : ℝ))).tendsto (0 : ℝ≥0∞)
    simpa only [F, Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)] using he.comp hen
  have hfin : (∫⁻ _ : Space n, ENNReal.ofReal b ^ (2 : ℝ) ∂μ) ≠ ⊤ := by
    simp [lintegral_const, ENNReal.mul_ne_top, measure_ne_top]
  have hi := tendsto_lintegral_filter_of_dominated_convergence'
    (μ := μ) (f := fun _ => 0) (fun _ => ENNReal.ofReal b ^ (2 : ℝ)) hm hbound hfin hlim
  have hn : Tendsto (fun t => eLpNorm (fun x => deficit b v (x,t)) 2 μ) l (𝓝 0) := by
    simp only [lintegral_zero] at hi
    have hh := (ENNReal.continuous_rpow_const (y := (1/2 : ℝ))).tendsto (0 : ℝ≥0∞) |>.comp hi
    refine (by simpa only [Function.comp_def,
      ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1/2)] using hh :
        Tendsto (fun t => (∫⁻ x, F t x ∂μ) ^ (1 / 2 : ℝ)) l (𝓝 0)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hd : AEStronglyMeasurable (fun x => deficit b v (x,t)) μ :=
      ((continuous_const.sub continuous_id).max continuous_const :
        Continuous (fun r : ℝ => max (b - r) 0)).comp_aestronglyMeasurable (hMeas t ht)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by simp : (2 : ℝ≥0∞) ≠ ⊤) hd, ENNReal.toReal_ofNat]
  apply hn.mono_left
  change initialTraceFilter s S ≤ 𝓝[E ∩ Ioo s S] s
  rw [nhdsWithin_inter]
  apply le_inf
  · rw [nhdsWithin, le_inf_iff]
    exact ⟨le_trans inf_le_left nhdsWithin_le_nhds,
      Filter.le_principal_iff.mpr
        (Equation.Internal.LocalEnergy.Weak.initialTraceFilter_le_ae s S (mem_ae_iff.mpr hE))⟩
  · exact Equation.Internal.LocalEnergy.Weak.initialTraceFilter_le_nhdsWithin s S

/-- The right L² trace follows from the actual identified bottom and a.e.
agreement on a shorter continuous path (`lem:persistence`). -/
theorem essential_l2_trace_of_hpath {n : ℕ} {D : Set (Space n)} {s c T : ℝ}
    (_hD : 0 < (volume : Measure (Space n)) D) (hsc : s < c) (_hsT : s < T)
    (u : Space n × ℝ → ℝ) (P : HPath D s c)
    (hbottom : IsIdentifiedSlice u P (FunctionSpaces.Evolution.initialTime hsc))
    (hinterior : ∀ᵐ t ∂FunctionSpaces.Evolution.timeMeasure s c,
      IsIdentifiedSlice u P (FunctionSpaces.Evolution.Time.toClosed t)) :
    MemLp (fun x => u (x,s)) 2 (spatialMeasure D) ∧
      Tendsto (fun t => eLpNorm (fun x => u (x,t) - u (x,s)) 2 (spatialMeasure D))
        (initialTraceFilter s T) (𝓝 0) := by
  refine ⟨hbottom.memLp, ?_⟩
  let ext : ℝ → ValueLp D := IccExtend hsc.le P
  have hext : Continuous ext := P.continuous.Icc_extend'
  have hb : ext s = P (FunctionSpaces.Evolution.initialTime hsc) :=
    IccExtend_of_mem hsc.le P (left_mem_Icc.mpr hsc.le)
  have hrep : ∀ᵐ t ∂volume.restrict (Ioo s c),
      (fun x => u (x,t)) =ᵐ[spatialMeasure D] (ext t : Space n → ℝ) := by
    apply (ae_restrict_iff_subtype measurableSet_Ioo).mpr
    filter_upwards [hinterior] with t ht
    rw [show ext t.val = P (FunctionSpaces.Evolution.Time.toClosed t) from
      IccExtend_of_mem hsc.le P (Ioo_subset_Icc_self t.property)]
    exact ht
  have himp := (ae_restrict_iff' measurableSet_Ioo).mp hrep
  have hI : Ioo s c ∈ initialTraceFilter s T := by
    apply Equation.Internal.LocalEnergy.Weak.initialTraceFilter_le_nhdsWithin
    have hl := self_mem_nhdsWithin (a := s) (s := Ioo s T)
    have hr : Iio c ∈ 𝓝[Ioo s T] s := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hsc)
    filter_upwards [hl, hr] with t ht htc
    exact ⟨ht.1, htc⟩
  have hfun : (fun t => eLpNorm (fun x => u (x,t) - u (x,s)) 2 (spatialMeasure D))
      =ᶠ[initialTraceFilter s T] (fun t => ‖ext t - ext s‖ₑ) := by
    filter_upwards [hI, Equation.Internal.LocalEnergy.Weak.initialTraceFilter_le_ae s T himp] with t ht hrep
    rw [Lp.enorm_def]
    apply eLpNorm_congr_ae
    have hb' : (fun x => u (x,s)) =ᵐ[spatialMeasure D] (ext s : Space n → ℝ) := by
      rw [hb]
      exact hbottom
    exact ((hrep ht).sub hb').trans (Lp.coeFn_sub _ _).symm
  have hcont : Continuous fun t => ‖ext t - ext s‖ₑ :=
    (hext.sub continuous_const).enorm
  have htend : Tendsto (fun t => ‖ext t - ext s‖ₑ) (𝓝 s) (𝓝 0) := by
    have hh := hcont.continuousAt (x := s)
    change Tendsto (fun t => ‖ext t - ext s‖ₑ) (𝓝 s) (𝓝 ‖ext s - ext s‖ₑ) at hh
    simpa only [sub_self, enorm_zero] using hh
  exact (htend.mono_left (le_trans
    (Equation.Internal.LocalEnergy.Weak.initialTraceFilter_le_nhdsWithin s T)
    nhdsWithin_le_nhds)).congr' hfun.symm

/-- An almost-everywhere initial lower bound on the ball and locally identified L² paths on all
smaller concentric balls give the corresponding initial trace floor. -/
theorem initial_floor_of_local_paths {n : ℕ} {R b s T : ℝ} {x₀ : Space n}
    (_hR : 0 < R) (hsT : s < T)
    (u : Space n × ℝ → ℝ)
    (hfloor : ∀ᵐ x ∂volume.restrict (quantitativePhysicalBall x₀ R), b ≤ u (x,s))
    (hpath : ∀ r, 0 < r → r < R →
      ∃ (c : ℝ) (hsc : s < c) (P : HPath (quantitativePhysicalBall x₀ r) s c),
        IsIdentifiedSlice u P (FunctionSpaces.Evolution.initialTime hsc) ∧
          ∀ᵐ t ∂FunctionSpaces.Evolution.timeMeasure s c,
            IsIdentifiedSlice u P (FunctionSpaces.Evolution.Time.toClosed t)) :
    HasInitialTraceAtLeast x₀ R b s T u := by
  refine ⟨fun x => u (x,s), ?_, Or.inl ?_⟩
  · intro r _hr hrR
    exact ae_mono (Measure.restrict_mono (fun _ hx => lt_trans hx hrR) le_rfl) hfloor
  · intro r hr hrR
    obtain ⟨c, hsc, P, hb, hi⟩ := hpath r hr hrR
    exact essential_l2_trace_of_hpath (volume_quantitativePhysicalBall_pos x₀ hr) hsc hsT u P hb hi

/-- Both initial-value branches of `lem:persistence` give an essential
local zero trace of the deficit on every strict inner ball. -/
theorem deficit_zeroInitialTrace_of_initialFloor {n : ℕ} {x₀ : Space n}
    {R b s T : ℝ} {v : Space n × ℝ → ℝ} (_hR : 0 < R) (hb : 0 < b) (hsT : s < T)
    (htrace : HasInitialTraceAtLeast x₀ R b s T v)
    (hm : AEStronglyMeasurable v (volume.restrict (spaceTimeCylinder (quantitativePhysicalBall x₀ R) s T)))
    (hv : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (quantitativePhysicalBall x₀ R) s T), 0 ≤ v z) :
    ∀ r, 0 < r → r < R → HasZeroInitialTrace (quantitativePhysicalBall x₀ r) s T (deficit b v) := by
  obtain ⟨v₀, hfloor, hL2 | ⟨E, hE, hPoint⟩⟩ := htrace
  · intro r hr hrR
    exact deficit_zeroTrace_of_l2 (volume_quantitativePhysicalBall_pos x₀ hr) hsT
      (hL2 r hr hrR).1.aestronglyMeasurable (hfloor r hr hrR) (hL2 r hr hrR).2
  · intro r hr hrR
    let D := quantitativePhysicalBall x₀ r
    have hsub : spaceTimeCylinder D s T ⊆ spaceTimeCylinder (quantitativePhysicalBall x₀ R) s T :=
      Set.prod_mono (quantitativePhysicalBall_mono x₀ hrR.le) subset_rfl
    have hμ : cylinderMeasure D s T = volume.restrict (spaceTimeCylinder D s T) :=
      Measure.prod_restrict D (Ioo s T)
    have hmv : AEStronglyMeasurable v (cylinderMeasure D s T) :=
      hμ ▸ hm.mono_measure (Measure.restrict_mono hsub le_rfl)
    have hnon : ∀ᵐ z ∂cylinderMeasure D s T, 0 ≤ v z :=
      hμ ▸ ae_mono (Measure.restrict_mono hsub le_rfl) hv
    let good := {t : ℝ | t ∈ Ioo s T →
      AEStronglyMeasurable (fun x => v (x,t)) (volume.restrict D) ∧
        ∀ᵐ x ∂volume.restrict D, 0 ≤ v (x,t)}
    have hg : ∀ᵐ t ∂volume, t ∈ good :=
      (ae_restrict_iff' measurableSet_Ioo).mp (hmv.prodMk_right.and (ae_spatial_sections hnon))
    let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr
      (FunctionSpaces.Internal.isBounded_quantitativePhysicalBall x₀ r).measure_lt_top.ne
    refine deficit_zeroTrace_of_ae_right_limit (volume_quantitativePhysicalBall_pos x₀ hr)
      hsT hb (E ∩ good) ?_
      (fun t ht => (ht.1.2 ht.2).1) (fun t ht => (ht.1.2 ht.2).2) ?_ (hfloor r hr hrR)
    · apply mem_ae_iff.mp
      exact inter_mem (mem_ae_iff.mpr hE) hg
    · filter_upwards [hPoint r hr hrR] with x hx
      exact hx.mono_left (nhdsWithin_mono _ fun _ ht => ⟨ht.1.1, ht.2⟩)

open Equation.LocalEnergy.Weak (HasEnergyOn testSpatialGradient testTimeDerivative)
open Equation.Internal.LocalEnergy.Weak (memLp_joint_vector_average
  movingTimeAverage_hilbertVec_coord_ae)
open Equation.Internal.LocalEnergy.Weak.Renormalized (averagedValue averagedGradient
  averaged_hasEnergyOn nonlinearValue nonlinearGradient continuous_testSpatialGradient_C1
  memLp_testSpatialGradient_C1 tsupport_spatial_section_subset hasCompactSupport_spatial_section
  fderiv_spatial_section)

/-- The compact smooth state multiplier used for the deficit in
`lem:persistence` is a legitimate test of the actual averaged equation. -/
private theorem integral_forward_nonlinear_nonpos {n : ℕ} (hn : 2 ≤ n) {p : Exponent}
    (hp : 2 < p.val) {D : Set (Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {a c d e h : ℝ} (hh : 0 < h) (had : a ≤ d) (hde : d < e) (hec : e ≤ c - h)
    {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    {ν Λ : ℝ} {A : StructureOperator n} [IsPStructure p ν Λ A]
    (hu : IsWeakSubsolutionWith p A (spaceTimeCylinder D a c) u G)
    (hE : HasEnergyOn p D a c u G)
    {φ : Space n × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcφ : HasCompactSupport φ)
    (hsφ : tsupport φ ⊆ spaceTimeCylinder D d e) (hφ0 : ∀ z, 0 ≤ φ z)
    {N J : ℝ → ℝ} (hN : ContDiff ℝ 1 N) (hJ : ContDiff ℝ 1 J)
    (hder : ∀ r, HasDerivAt J (N r) r) (hN0 : ∀ r, 0 ≤ N r) (hN1 : ∀ r, N r ≤ 1)
    {L : ℝ} (hL : ∀ r, |deriv N r| ≤ L) :
    let V := averagedValue h a c u
    let H := averagedGradient h a c G
    let Fh := fun z : Space n × ℝ => movingTimeAverage h
      (fun r => (Ioo a c).indicator (fun r => A (z.1,r) (G (z.1,r))) r) z.2;
    -(∫ z, J (V z) * testTimeDerivative φ z ∂cylinderMeasure D d e) +
      (∫ z, inner ℝ (Fh z) (nonlinearGradient φ N V H z) ∂cylinderMeasure D d e) ≤ 0 := by
  dsimp only
  let μx := volume.restrict D
  let μt := volume.restrict (Ioo d e)
  let μ := cylinderMeasure D d e
  let : IsFiniteMeasure μx := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure μt := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (μx.prod μt))
  let V := averagedValue h a c u
  let H := averagedGradient h a c G
  let f := sourceTimeExtension a c u
  let Q := forwardDifferenceQuotient h f
  let F : Space n × ℝ → HilbertVec n :=
    (Set.univ ×ˢ Ioo a c).indicator (fun z => A z (G z))
  let Fh : Space n × ℝ → HilbertVec n := fun z => movingTimeAverage h
    (fun r => (Ioo a c).indicator (fun r => A (z.1,r) (G (z.1,r))) r) z.2
  let hφ1 := hφ.of_le (show (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by simp)
  have hF : MemLp F p.dual.q (μx.prod volume) := by
    change MemLp ((Set.univ ×ˢ Ioo a c).indicator (fun z => A z (G z))) p.dual.q _
    rw [memLp_indicator_iff_restrict (MeasurableSet.univ.prod measurableSet_Ioo).nullMeasurableSet,
      ← Measure.prod_restrict (μ := μx) (ν := volume), Measure.restrict_univ]
    exact memLp_flux_on_cylinder p (ν := ν) (Λ := Λ) A hE.gradient_memLp
  have hμ : μ ≤ μx.prod volume := Measure.prod_mono le_rfl Measure.restrict_le_self
  have hFh : MemLp Fh p.dual.q μ := by
    apply ((memLp_joint_vector_average μx p.dual hF hh).mono_measure hμ).ae_eq
    filter_upwards with z
    apply congrArg (fun F => movingTimeAverage h F z.2)
    funext r
    by_cases hr : r ∈ Ioo a c <;> simp [F,hr]
  have hAv := averaged_hasEnergyOn hb hE hh d e
  have hf := sourceTimeExtension_memLp u hE.value_memLp
  have hQ := (Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_forwardDifferenceQuotient hf h).mono_measure hμ
  have hNb : MemLp (fun z => N (V z)) p.q μ :=
    MemLp.of_bound (hN.continuous.comp_aestronglyMeasurable hAv.value_memLp.aestronglyMeasurable) 1
      (Eventually.of_forall fun z => by rw [Real.norm_of_nonneg (hN0 _)]; exact hN1 _)
  have hpq : p.dual.q ≤ p.q := by
    apply ENNReal.ofReal_le_ofReal
    rw [Exponent.dual_val]
    exact div_le_self p.pos.le (by linarith : 1 ≤ p.val - 1)
  have hφtop : MemLp φ ⊤ μ := hφ.continuous.memLp_of_hasCompactSupport hcφ
  have hNVp : MemLp (nonlinearValue φ N V) p.q μ := by
    change MemLp (φ * fun z => N (V z)) p.q μ
    exact MemLp.mul (p := ⊤) (q := p.q) (r := p.q) hφtop hNb
  have hNV := hNVp.mono_exponent hpq
  have hmain := FunctionSpaces.Internal.memLp_deriv_smul_of_global_deriv_bound
    hAv.value_memLp.aestronglyMeasurable hAv.gradient_memLp hN hL
  have hg : MemLp (nonlinearGradient φ N V H) p.q μ := by
    have hg₁ : MemLp (fun z => φ z • (deriv N (V z) • H z)) p.q μ := hφtop.smul hmain
    have hg₂ : MemLp (fun z => N (V z) • testSpatialGradient φ z) p.q μ :=
      hNb.smul (memLp_testSpatialGradient_C1 hφ1 hcφ ⊤ μ)
    apply (hg₁.add hg₂).ae_eq
    filter_upwards with z
    change φ z • (deriv N (V z) • H z) + N (V z) • testSpatialGradient φ z =
      nonlinearGradient φ N V H z
    rw [nonlinearGradient, smul_smul]
  let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  have hi : Integrable (fun z => Q z * nonlinearValue φ N V z) μ := hQ.integrable_mul hNV
  have hj : Integrable (fun z => inner ℝ (Fh z) (nonlinearGradient φ N V H z)) μ :=
    Analysis.Internal.integrable_dual_inner p hFh hg
  have hq := localAveragedTestingAt (ν := ν) (Λ := Λ) (A := A) hn hp
    D ho hb a c h u G hh ((had.trans_lt hde).trans_le hec) hu hE.value_memLp hE.gradient_memLp
  have hq' := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo had hec) hq
  obtain ⟨z, _, hzs⟩ := HasEnergyOn.Internal.exists_profile (h := hAv) ho hb
  have hs : ∀ᵐ b ∂μt,
      (∫ x, Q (x,b) * nonlinearValue φ N V (x,b) ∂μx) +
        (∫ x, inner ℝ (Fh (x,b)) (nonlinearGradient φ N V H (x,b)) ∂μx) ≤ 0 := by
    filter_upwards [hq', hzs] with b hb' hzb
    let ψ : Space n → ℝ := fun x => φ (x,b)
    have hψ : ContDiff ℝ 1 ψ := hφ1.comp (contDiff_id.prodMk contDiff_const)
    have hcψ := hasCompactSupport_spatial_section hcφ b
    have hsψ : tsupport ψ ⊆ D := fun x hx =>
      (hsφ (tsupport_spatial_section_subset φ b hx)).1
    let w := FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.test
      hn hb ψ hψ hcψ hsψ N hN hL (z b)
    have hw : w.scalarLp =ᵐ[μx] fun x => nonlinearValue φ N V (x,b) := by
      filter_upwards [FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.test_value_ae
        hn hb ψ hψ hcψ hsψ N hN hL (z b), hzb.1] with x hx hx'
      simpa only [ψ, nonlinearValue, hx'] using hx
    have hwg : w.gradientLp =ᵐ[μx] fun x => nonlinearGradient φ N V H (x,b) := by
      filter_upwards [FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.test_gradient_ae
        hn hb ψ hψ hcψ hsψ N hN hL (z b), hzb.1, hzb.2] with x hx hvx hgx
      have hGrad : smoothSpatialGradient ψ x = testSpatialGradient φ (x,b) := by
        apply PiLp.ext
        intro i
        exact fderiv_spatial_section (hφ.differentiable (by simp)) x b _
      simpa only [ψ, nonlinearGradient, hvx, hgx, hGrad] using hx
    have hw0 : ∀ᵐ x ∂μx, 0 ≤ w.scalarLp x := hw.mono fun x hx =>
      by rw [hx]; exact mul_nonneg (hφ0 (x,b)) (hN0 _)
    have hx := (hb' w hw0).2.2
    change (∫ x, Q (x,b) * w.scalarLp x ∂μx) +
      (∫ x, inner ℝ (Fh (x,b)) (w.gradientLp x) ∂μx) ≤ 0 at hx
    rw [integral_congr_ae (hw.mono fun _ hx => congrArg (_ * ·) hx),
      integral_congr_ae (hwg.mono fun _ hx => congrArg (inner ℝ _) hx)] at hx
    exact hx
  have hle := integral_nonpos_of_ae hs
  rw [integral_add hi.integral_prod_right hj.integral_prod_right,
    ← integral_prod_symm _ hi, ← integral_prod_symm _ hj] at hle
  have hψt : MemLp (testTimeDerivative φ) ⊤ μ :=
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hcφ.fderiv_apply ℝ (0,1))
  have hJV : MemLp (fun z => J (V z)) p.q μ :=
    FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.memLp_comp hAv.value_memLp hJ
      (fun r => by rw [(hder r).deriv, abs_of_nonneg (hN0 _)]; exact hN1 _)
  have hJi : Integrable (fun z => J (V z) * testTimeDerivative φ z) μ :=
    (hJV.integrable p.q_one_lt.le).mul_of_top_left hψt
  have htime : (∫ z, Q z * nonlinearValue φ N V z ∂μ) =
      -(∫ z, J (V z) * testTimeDerivative φ z ∂μ) := by
    change (∫ z, Q z * nonlinearValue φ N V z ∂μx.prod μt) =
      -(∫ z, J (V z) * testTimeDerivative φ z ∂μx.prod μt)
    rw [integral_prod _ hi, integral_prod _ hJi, ← integral_neg]
    apply integral_congr_ae
    filter_upwards [Equation.Internal.LocalEnergy.Weak.ae_memLp_time_fibers μx p hf] with x hx
    let ψ : ℝ → ℝ := fun t => φ (x,t)
    have hψ : ContDiff ℝ 1 ψ := hφ1.comp (contDiff_const.prodMk contDiff_id)
    have hψd : ψ d = 0 := by
      change φ (x,d) = 0
      exact image_eq_zero_of_notMem_tsupport (fun hz => (lt_irrefl d) (hsφ hz).2.1)
    have hψe : ψ e = 0 := by
      change φ (x,e) = 0
      exact image_eq_zero_of_notMem_tsupport (fun hz => (lt_irrefl e) (hsφ hz).2.2)
    have h := Equation.Internal.LocalEnergy.Weak.Testing.integral_steklov_nonlinear_time
      (hx.locallyIntegrable p.q_one_lt.le) hJ hh
      (hψ.contDiffOn.absolutelyContinuousOnInterval (a := d) (b := e))
    rw [hψd, hψe, mul_zero, mul_zero, sub_self, zero_sub, intervalIntegral.integral_of_le hde.le,
      intervalIntegral.integral_of_le hde.le, ← restrict_Ioo_eq_restrict_Ioc] at h
    have hderJ : deriv J = N := funext fun r => (hder r).deriv
    have hderψ : deriv ψ = fun b => testTimeDerivative φ (x,b) :=
      funext fun b => (PParabolic.Equation.Internal.LocalEnergy.Weak.testTimeDerivative_eq_deriv_section hφ x b).symm
    rw [hderJ, hderψ] at h
    convert h using 1
    · apply integral_congr_ae
      filter_upwards with b
      simp only [Q, V, forwardDifferenceQuotient, averagedValue, nonlinearValue, ψ]
      ring
    · rfl
  change (∫ z, Q z * nonlinearValue φ N V z ∂μ) +
    (∫ z, inner ℝ (Fh z) (nonlinearGradient φ N V H z) ∂μ) ≤ 0 at hle
  exact htime ▸ hle

/-- Strong convergence of the two chain-rule gradient terms at a fixed
smooth level in the proof of `lem:persistence`. -/
theorem tendsto_nonlinearGradient_of_strong {n : ℕ} (p : Exponent)
    {μ : Measure (Space n × ℝ)} {φ : Space n × ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hcφ : HasCompactSupport φ)
    {N : ℝ → ℝ} (hN : ContDiff ℝ 1 N) {L : ℝ} (hL : ∀ s, |deriv N s| ≤ L)
    {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    {v : ℕ → Space n × ℝ → ℝ} {H : ℕ → Space n × ℝ → HilbertVec n}
    (hu : AEStronglyMeasurable u μ) (hG : MemLp G p.q μ)
    (hv : ∀ j, AEStronglyMeasurable (v j) μ) (hH : ∀ j, MemLp (H j) p.q μ)
    (hvlim : Tendsto (fun j => eLpNorm (v j - u) p.q μ) atTop (𝓝 0))
    (hHlim : Tendsto (fun j => eLpNorm (H j - G) p.q μ) atTop (𝓝 0)) :
    Tendsto (fun j => eLpNorm (nonlinearGradient φ N (v j) (H j) -
      nonlinearGradient φ N u G) p.q μ) atTop (𝓝 0) := by
  let dφ := testSpatialGradient φ
  have hdφ := continuous_testSpatialGradient_C1 hφ
  obtain ⟨C, hC⟩ := hφ.continuous.norm.bddAbove_range_of_hasCompactSupport hcφ.norm
  obtain ⟨B, hB⟩ := hdφ.norm.bddAbove_range_of_hasCompactSupport
    (Equation.Internal.LocalEnergy.Weak.Renormalized.hasCompactSupport_testSpatialGradient hcφ).norm
  have hpt := FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.tendsto_deriv_smul p
    hv hu hH hG hvlim hHlim hN hL
  let f (j : ℕ) (z : Space n × ℝ) :=
    φ z • (deriv N (v j z) • H j z - deriv N (u z) • G z)
  let g (j : ℕ) (z : Space n × ℝ) := (N (v j z) - N (u z)) • dφ z
  have h₁ := Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_eLpNorm_of_norm_le_mul
    hpt (C := C) (f := f) (fun j => Eventually.of_forall fun z => by
      dsimp only [f]
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hC (mem_range_self _)) (norm_nonneg _))
  have hL0 := FunctionSpaces.Internal.deriv_bound_nonneg hL
  have h₂ := Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_eLpNorm_of_norm_le_mul
    hvlim (C := L * B) (f := g) (fun j => Eventually.of_forall fun z => by
      have h := (FunctionSpaces.Internal.lipschitzWith_of_global_deriv_bound hN hL).dist_le_mul
        (v j z) (u z)
      have hh : ‖N (v j z) - N (u z)‖ ≤ L * ‖v j z - u z‖ := by
        simpa only [Real.dist_eq, Real.norm_eq_abs, Real.coe_toNNReal _ hL0] using h
      dsimp only [g, Pi.sub_apply]
      rw [norm_smul]
      exact (mul_le_mul hh (hB (mem_range_self _)) (norm_nonneg _) (by positivity)).trans_eq (by ring))
  have hderc := hN.continuous_deriv (by norm_num)
  have hfm (j : ℕ) : AEStronglyMeasurable (f j) μ :=
    hφ.continuous.aestronglyMeasurable.smul
      (((hderc.comp_aestronglyMeasurable (hv j)).smul (hH j).aestronglyMeasurable).sub
        ((hderc.comp_aestronglyMeasurable hu).smul hG.aestronglyMeasurable))
  have hgm (j : ℕ) : AEStronglyMeasurable (g j) μ :=
    ((hN.continuous.comp_aestronglyMeasurable (hv j)).sub
      (hN.continuous.comp_aestronglyMeasurable hu)).smul hdφ.aestronglyMeasurable
  apply (Analysis.Internal.tendsto_eLpNorm_add_zero p.q_one_lt.le hfm hgm
    (h₁ hfm) (h₂ hgm)).congr
  intro j
  apply eLpNorm_congr_ae
  filter_upwards with z
  change f j z + g j z = nonlinearGradient φ N (v j) (H j) z - nonlinearGradient φ N u G z
  dsimp only [f, g, nonlinearGradient, dφ]
  rw [smul_sub, sub_smul, smul_smul, smul_smul]
  abel

/-- At each fixed smooth level the original coefficient flux is recovered
before discarding the coercive term in the proof of `lem:persistence`. -/
private theorem renormalized_nonpos {n : ℕ} (hn : 2 ≤ n) {p : Exponent}
    (hp : 2 < p.val) {D : Set (Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {a c d e : ℝ} (had : a ≤ d) (hde : d < e) (hec : e < c)
    {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    {ν Λ : ℝ} {A : StructureOperator n} [IsPStructure p ν Λ A]
    (hu : IsWeakSubsolutionWith p A (spaceTimeCylinder D a c) u G)
    (hE : HasEnergyOn p D a c u G)
    {φ : Space n × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcφ : HasCompactSupport φ)
    (hsφ : tsupport φ ⊆ spaceTimeCylinder D d e) (hφ0 : ∀ z, 0 ≤ φ z)
    {N J : ℝ → ℝ} (hN : ContDiff ℝ 1 N) (hJ : ContDiff ℝ 1 J)
    (hder : ∀ r, HasDerivAt J (N r) r) (hN0 : ∀ r, 0 ≤ N r) (hN1 : ∀ r, N r ≤ 1)
    {L : ℝ} (hL : ∀ r, |deriv N r| ≤ L) :
    -(∫ z, J (u z) * testTimeDerivative φ z ∂cylinderMeasure D d e) +
      (∫ z, inner ℝ (A z (G z)) (nonlinearGradient φ N u G z) ∂cylinderMeasure D d e) ≤ 0 := by
  let μx := volume.restrict D
  let μt := volume.restrict (Ioo d e)
  let μ := cylinderMeasure D d e
  let : IsFiniteMeasure μx := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure μt := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (μx.prod μt))
  let ε (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  have hepos (j : ℕ) : 0 < ε j := by dsimp [ε]; positivity
  have helim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let V (j : ℕ) := averagedValue (ε j) a c u
  let H (j : ℕ) := averagedGradient (ε j) a c G
  let Fh (j : ℕ) (z : Space n × ℝ) := movingTimeAverage (ε j)
    (fun r => (Ioo a c).indicator (fun r => A (z.1,r) (G (z.1,r))) r) z.2
  obtain ⟨hFm, hVt, hHt, hFt⟩ := tendsto_forwardAverages_on_cylinder ho had hec.le
    (ν := ν) (Λ := Λ) (A := A) hE.value_memLp hE.gradient_memLp hepos helim
  have hEz (j : ℕ) := averaged_hasEnergyOn hb hE (hepos j) d e
  have hsub : μ ≤ cylinderMeasure D a c :=
    Measure.prod_mono le_rfl (Measure.restrict_mono (Ioo_subset_Ioo had hec.le) le_rfl)
  have hUm := hE.value_memLp.mono_measure hsub
  have hGm := hE.gradient_memLp.mono_measure hsub
  have hFm₀ := (memLp_flux_on_cylinder p (ν := ν) (Λ := Λ) A hE.gradient_memLp).mono_measure hsub
  have hφ1 := hφ.of_le (show (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by simp)
  have hφtop : MemLp φ ⊤ μ := hφ.continuous.memLp_of_hasCompactSupport hcφ
  have hdφtop := memLp_testSpatialGradient_C1 hφ1 hcφ ⊤ μ
  have hgm {v : Space n × ℝ → ℝ} {g : Space n × ℝ → HilbertVec n}
      (hv : MemLp v p.q μ) (hg : MemLp g p.q μ) : MemLp (nonlinearGradient φ N v g) p.q μ := by
    have h₁ : MemLp (fun z => φ z • (deriv N (v z) • g z)) p.q μ :=
      hφtop.smul (FunctionSpaces.Internal.memLp_deriv_smul_of_global_deriv_bound hv.aestronglyMeasurable hg hN hL)
    have h₂ : MemLp (fun z => N (v z) • testSpatialGradient φ z) p.q μ :=
      (FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.memLp_comp hv hN hL).smul hdφtop
    apply (h₁.add h₂).ae_eq
    filter_upwards with z
    change φ z • (deriv N (v z) • g z) + N (v z) • testSpatialGradient φ z =
      nonlinearGradient φ N v g z
    rw [nonlinearGradient, smul_smul]
  have hgt := tendsto_nonlinearGradient_of_strong p hφ1 hcφ hN hL hUm.aestronglyMeasurable hGm
    (fun j => (hEz j).value_memLp.aestronglyMeasurable) (fun j => (hEz j).gradient_memLp) hVt hHt
  have hflux := Regularity.Internal.LocalEnergy.Weak.tendsto_integral_inner_of_strong_pair p
    hFm₀ (hgm hUm hGm) hFm (fun j => hgm (hEz j).value_memLp (hEz j).gradient_memLp) hFt hgt
  have hJ' (r : ℝ) : |deriv J r| ≤ 1 := by rw [(hder r).deriv, abs_of_nonneg (hN0 _)]; exact hN1 _
  have hJt := Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_eLpNorm_of_norm_le_mul
    hVt (C := 1) (f := fun j z => J (V j z) - J (u z))
    (fun j => Eventually.of_forall fun z => by
      have hh := (FunctionSpaces.Internal.lipschitzWith_of_global_deriv_bound hJ hJ').dist_le_mul
        (V j z) (u z)
      simpa only [Real.dist_eq, Real.norm_eq_abs, NNReal.coe_one, Real.toNNReal_one,
        Pi.sub_apply, one_mul] using hh)
    (fun j => (hJ.continuous.comp_aestronglyMeasurable (hEz j).value_memLp.aestronglyMeasurable).sub
      (hJ.continuous.comp_aestronglyMeasurable hUm.aestronglyMeasurable))
  have hdt : MemLp (testTimeDerivative φ) p.dual.q μ :=
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hcφ.fderiv_apply ℝ (0,1))
  have ht := Regularity.Internal.LocalEnergy.Weak.Raw.tendsto_integral_mul_fixed_eventually p
    hdt (FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.memLp_comp hUm hJ hJ')
    (Eventually.of_forall fun j => FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.memLp_comp
      (hEz j).value_memLp hJ hJ') hJt
  have ht' : Tendsto (fun j => -(∫ z, J (V j z) * testTimeDerivative φ z ∂μ)) atTop
      (𝓝 (-(∫ z, J (u z) * testTimeDerivative φ z ∂μ))) := by simpa only [mul_comm] using ht.neg
  apply le_of_tendsto (ht'.add hflux)
  filter_upwards [helim.eventually (gt_mem_nhds (sub_pos.mpr hec))] with j hj
  exact integral_forward_nonlinear_nonpos hn hp ho hb (hepos j) had hde (by linarith)
    (ν := ν) (Λ := Λ) hu hE hφ hcφ hsφ hφ0 hN hJ hder hN0 hN1 hL

/-- The primitive of the smooth positive multiplier used in `lem:persistence`
approximates the positive part with error at most the transition width. -/
private theorem integral_smoothTransition_bounds {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    let J := ∫ t in (0 : ℝ)..r, Real.smoothTransition (t / ε)
    0 ≤ J ∧ J ≤ max r 0 ∧ max r 0 - ε ≤ J := by
  let N := fun t => Real.smoothTransition (t / ε)
  have hc : Continuous N := Real.smoothTransition.continuous.comp (continuous_id.div_const ε)
  have hN0 (t : ℝ) : 0 ≤ N t := Real.smoothTransition.nonneg _
  have hN1 (t : ℝ) : N t ≤ 1 := Real.smoothTransition.le_one _
  change 0 ≤ (∫ t in (0 : ℝ)..r, N t) ∧ (∫ t in (0 : ℝ)..r, N t) ≤ max r 0 ∧
    max r 0 - ε ≤ (∫ t in (0 : ℝ)..r, N t)
  rcases le_or_gt r 0 with hr | hr
  · have hzero : (∫ t in (0 : ℝ)..r, N t) = 0 := by
      rw [intervalIntegral.integral_symm, neg_eq_zero]
      rw [intervalIntegral.integral_of_le hr]
      apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc r 0) measurableSet_Ioc] with t ht
      exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ht.2 hε.le)
    simp [hzero, max_eq_right hr, hε.le]
  · have h0 := intervalIntegral.integral_nonneg_of_forall hr.le hN0 (μ := volume)
    have h1 : (∫ t in (0 : ℝ)..r, N t) ≤ r := by
      calc
        _ ≤ ∫ _ in (0 : ℝ)..r, (1 : ℝ) :=
          intervalIntegral.integral_mono_on hr.le (hc.intervalIntegrable _ _)
            (intervalIntegrable_const) (fun t _ => hN1 t)
        _ = _ := by simp
    rw [max_eq_left hr.le]
    refine ⟨h0, h1, ?_⟩
    by_cases h : r ≤ ε
    · exact (sub_nonpos.mpr h).trans h0
    have hh : ε ≤ r := le_of_not_ge h
    have htail : (∫ t in ε..r, N t) = r - ε := by
      calc
        _ = ∫ _ in ε..r, (1 : ℝ) := intervalIntegral.integral_congr fun t ht =>
          Real.smoothTransition.one_of_one_le ((le_div_iff₀ hε).mpr
            (by rw [one_mul, ← min_eq_left hh]; exact ht.1))
        _ = _ := by simp
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 ε) (hc.intervalIntegrable ε r), htail]
    exact le_add_of_nonneg_left (intervalIntegral.integral_nonneg_of_forall hε.le hN0)

/-- Passage through the smooth levels for the reflected subsolution in
`lem:persistence`. Coercivity is used on the original gradient and flux. -/
private theorem integral_positivePart_nonpos {n : ℕ} (hn : 2 ≤ n) {p : Exponent}
    (hp : 2 < p.val) {D : Set (Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {a c e : ℝ} (hae : a < e) (hec : e < c)
    {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    {ν Λ : ℝ} {A : StructureOperator n} [IsPStructure p ν Λ A]
    (hu : IsWeakSubsolutionWith p A (spaceTimeCylinder D a c) u G)
    (hE : HasEnergyOn p D a c u G)
    {φ : Space n × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcφ : HasCompactSupport φ)
    (hsφ : tsupport φ ⊆ spaceTimeCylinder D a e) (hφ0 : ∀ z, 0 ≤ φ z) :
    (∫ z, weakIntegrand A (fun z => max (u z) 0) (fun z => if 0 < u z then G z else 0)
      φ z ∂cylinderMeasure D a e) ≤ 0 := by
  let μ := cylinderMeasure D a e
  have hμ : μ ≤ volume := by
    rw [show μ = volume.restrict (spaceTimeCylinder D a e) from Measure.prod_restrict D (Ioo a e)]
    exact Measure.restrict_le_self
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a e)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs
    (IsFiniteMeasure ((spatialMeasure D).prod (volume.restrict (Ioo a e))))
  have hsub : μ ≤ cylinderMeasure D a c :=
    Measure.prod_mono le_rfl (Measure.restrict_mono (Ioo_subset_Ioo_right hec.le) le_rfl)
  let ε (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  have hepos (j : ℕ) : 0 < ε j := by dsimp [ε]; positivity
  have helim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let N (j : ℕ) (r : ℝ) := Real.smoothTransition (r / ε j)
  let J (j : ℕ) (r : ℝ) := ∫ t in (0 : ℝ)..r, N j t
  let F : Space n × ℝ → HilbertVec n := fun z => A z (G z)
  let dφ := testSpatialGradient φ
  let dₜφ := testTimeDerivative φ
  have hN (j : ℕ) : ContDiff ℝ 1 (N j) :=
    Real.smoothTransition.contDiff.comp (contDiff_id.div_const _)
  have hN0 (j : ℕ) (r : ℝ) : 0 ≤ N j r := Real.smoothTransition.nonneg _
  have hN1 (j : ℕ) (r : ℝ) : N j r ≤ 1 := Real.smoothTransition.le_one _
  have hder (j : ℕ) (r : ℝ) : HasDerivAt (J j) (N j r) r :=
    intervalIntegral.integral_hasDerivAt_right
      ((hN j).continuous.intervalIntegrable _ _)
      ((hN j).continuous.stronglyMeasurableAtFilter volume (𝓝 r)) (hN j).continuous.continuousAt
  have hJ (j : ℕ) : ContDiff ℝ 1 (J j) := by
    apply contDiff_one_iff_deriv.mpr
    refine ⟨fun r => (hder j r).differentiableAt, ?_⟩
    rw [show deriv (J j) = N j from funext (fun r => (hder j r).deriv)]
    exact (hN j).continuous
  have hNₘ (j : ℕ) : Monotone (N j) :=
    fun r s hrs => Real.smoothTransition.monotone (div_le_div_of_nonneg_right hrs (hepos j).le)
  obtain ⟨L, hL0, hL⟩ := Analysis.exists_nonneg_bound_abs_deriv_smoothTransition
  have hNder (j : ℕ) (r : ℝ) : |deriv (N j) r| ≤ L / ε j := by
    have hdiff : Differentiable ℝ Real.smoothTransition :=
      (Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable (by simp)
    have h := (hdiff (r / ε j)).hasDerivAt.comp r
      ((hasDerivAt_id r).div_const (ε j))
    change HasDerivAt (N j) (deriv Real.smoothTransition (r / ε j) * (1 / ε j)) r at h
    rw [h.deriv, abs_mul, abs_of_pos (one_div_pos.mpr (hepos j)), ← div_eq_mul_one_div]
    exact div_le_div_of_nonneg_right (hL _) (hepos j).le
  have hUm := hE.value_memLp.mono_measure hsub
  have hGm := hE.gradient_memLp.mono_measure hsub
  have hFm := (memLp_flux_on_cylinder p (ν := ν) (Λ := Λ) A hE.gradient_memLp).mono_measure hsub
  have hφ1 := hφ.of_le (show (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by simp)
  have hi := Analysis.Internal.integrable_dual_inner p hFm
    (memLp_testSpatialGradient_C1 hφ1 hcφ p.q μ)
  have hdt : MemLp dₜφ ⊤ μ :=
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hcφ.fderiv_apply ℝ (0,1))
  let S (j : ℕ) (z : Space n × ℝ) := N j (u z) * inner ℝ (F z) (dφ z)
  let B (j : ℕ) (z : Space n × ℝ) := φ z * deriv (N j) (u z) * inner ℝ (F z) (G z)
  have hS (j : ℕ) : Integrable (S j) μ := hi.norm.mono'
    (((hN j).continuous.comp_aestronglyMeasurable hUm.aestronglyMeasurable).mul hi.1)
    (Eventually.of_forall fun z => by
      dsimp only [S]
      rw [norm_mul, Real.norm_of_nonneg (hN0 j _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (hN1 j _))
  have hB (j : ℕ) : Integrable (B j) μ := by
    have hm := FunctionSpaces.Internal.memLp_deriv_smul_of_global_deriv_bound hUm.aestronglyMeasurable hGm (hN j) (hNder j)
    have hf := Analysis.Internal.integrable_dual_inner p hFm
      ((hφ.continuous.memLp_of_hasCompactSupport hcφ : MemLp φ ⊤ μ).smul hm)
    apply hf.congr
    filter_upwards with z
    change inner ℝ (F z) (φ z • (deriv (N j) (u z) • G z)) = B j z
    rw [smul_smul, inner_smul_right]
  have hB0 (j : ℕ) : 0 ≤ ∫ z, B j z ∂μ := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_mono hμ (IsPStructure.coercive (p := p) (ν := ν) (Λ := Λ) (𝒜 := A))]
      with z hz
    exact mul_nonneg (mul_nonneg (hφ0 _) ((hNₘ j).deriv_nonneg))
      ((mul_nonneg (IsPStructure.ν_pos (p := p) (ν := ν) (Λ := Λ) (𝒜 := A)).le (Real.rpow_nonneg (norm_nonneg _) _)).trans (hz (G z)))
  have hsign (j : ℕ) : -(∫ z, J j (u z) * dₜφ z ∂μ) + ∫ z, S j z ∂μ ≤ 0 := by
    have h := renormalized_nonpos hn hp ho hb le_rfl hae hec (ν := ν) (Λ := Λ)
      hu hE hφ hcφ hsφ hφ0 (hN j) (hJ j) (hder j) (hN0 j) (hN1 j) (hNder j)
    have heq : (fun z => inner ℝ (F z) (nonlinearGradient φ (N j) u G z)) = B j + S j := by
      funext z
      simp only [nonlinearGradient, inner_add_right, inner_smul_right, Pi.add_apply, B, S, dφ]
    rw [heq] at h
    change -(∫ z, J j (u z) * dₜφ z ∂μ) + (∫ z, B j z + S j z ∂μ) ≤ 0 at h
    rw [integral_add (hB j) (hS j)] at h
    linarith only [h, hB0 j]
  have hJlim (r : ℝ) : Tendsto (fun j => J j r) atTop (𝓝 (max r 0)) := by
    have hbelow : Tendsto (fun j => max r 0 - ε j) atTop (𝓝 (max r 0)) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := max r 0)).sub helim
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le hbelow tendsto_const_nhds
    · exact fun j => (integral_smoothTransition_bounds (hepos j) r).2.2
    · exact fun j => (integral_smoothTransition_bounds (hepos j) r).2.1
  have hNlim (r : ℝ) : Tendsto (fun j => N j r) atTop (𝓝 (if 0 < r then 1 else 0)) := by
    by_cases hr : 0 < r
    · rw [if_pos hr]
      apply tendsto_const_nhds.congr'
      filter_upwards [helim.eventually (gt_mem_nhds hr)] with j hj
      exact (Real.smoothTransition.one_of_one_le ((le_div_iff₀ (hepos j)).2
        (by simpa only [one_mul] using hj.le))).symm
    · rw [if_neg hr]
      exact tendsto_const_nhds.congr fun j =>
        (Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
          (le_of_not_gt hr) (hepos j).le)).symm
  have ht := tendsto_integral_filter_of_dominated_convergence
    (fun z => ‖u z‖ * ‖dₜφ z‖)
    (Eventually.of_forall fun j => ((hJ j).continuous.comp_aestronglyMeasurable hUm.aestronglyMeasurable).mul hdt.aestronglyMeasurable)
    (Eventually.of_forall fun j => Eventually.of_forall fun z => by
      change ‖J j (u z) * dₜφ z‖ ≤ _
      have hJ0 : 0 ≤ J j (u z) := (integral_smoothTransition_bounds (hepos j) (u z)).1
      rw [norm_mul, Real.norm_of_nonneg hJ0]
      exact mul_le_mul_of_nonneg_right
        ((integral_smoothTransition_bounds (hepos j) (u z)).2.1.trans
          (max_le (by exact le_abs_self _) (norm_nonneg _))) (norm_nonneg _))
    ((hUm.integrable p.q_one_lt.le).norm.mul_of_top_left hdt.norm)
    (Eventually.of_forall fun z => (hJlim (u z)).mul tendsto_const_nhds)
  have hs := tendsto_integral_filter_of_dominated_convergence
    (fun z => ‖inner ℝ (F z) (dφ z)‖) (Eventually.of_forall fun j => (hS j).1)
    (Eventually.of_forall fun j => Eventually.of_forall fun z => by
      dsimp only [S]
      rw [norm_mul, Real.norm_of_nonneg (hN0 j _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (hN1 j _))
    hi.norm (Eventually.of_forall fun z => (hNlim (u z)).mul tendsto_const_nhds)
  have hlimit := le_of_tendsto (ht.neg.add hs) (Eventually.of_forall hsign)
  have hIt : Integrable (fun z => -(max (u z) 0 * dₜφ z)) μ := by
    apply ((hUm.integrable p.q_one_lt.le).norm.mul_of_top_left hdt.norm).mono'
    · exact (((continuous_id.max continuous_const).comp_aestronglyMeasurable hUm.aestronglyMeasurable).mul hdt.aestronglyMeasurable).neg
    · filter_upwards with z
      simp only [norm_neg, norm_mul, Real.norm_of_nonneg (le_max_right (u z) 0)]
      exact mul_le_mul_of_nonneg_right (max_le (le_abs_self _) (norm_nonneg _)) (norm_nonneg _)
  have hIs : Integrable (fun z => (if 0 < u z then 1 else 0) * inner ℝ (F z) (dφ z)) μ := by
    have hm := hUm.aemeasurable
    have hmask : AEMeasurable (fun z => if 0 < u z then (1 : ℝ) else 0) μ := by
      have hs : MeasurableSet {z | 0 < hm.mk u z} :=
        measurableSet_lt measurable_const hm.measurable_mk
      refine ((measurable_const (a := (1 : ℝ))).indicator hs).aemeasurable.congr ?_
      filter_upwards [hm.ae_eq_mk] with z hz
      by_cases h : 0 < u z <;> simp [← hz, h]
    apply hi.norm.mono' (hmask.aestronglyMeasurable.mul hi.1)
    filter_upwards with z
    by_cases hz : 0 < u z <;> simp [hz]
  have heq :
      weakIntegrand A (fun z => max (u z) 0) (fun z => if 0 < u z then G z else 0) φ =ᵐ[μ]
        fun z => -(max (u z) 0 * dₜφ z) +
          (if 0 < u z then 1 else 0) * inner ℝ (F z) (dφ z) := by
    filter_upwards [ae_mono hμ (ae_flux_zero p (ν := ν) (Λ := Λ) A)] with z hz
    by_cases hh : 0 < u z <;> simp [weakIntegrand, F, dₜφ, dφ, hh, hz, neg_mul]
  rw [integral_congr_ae heq, integral_add hIt hIs, integral_neg]
  exact hlimit

/-- Reflection and truncation in `lem:persistence` use the same coefficient field and gradient. -/
private theorem deficit_subsolution {n : ℕ} (hn : 2 ≤ n) {p : Exponent} (hp : 2 < p.val)
    {ν Λ : ℝ} {A : StructureOperator n} [IsPStructure p ν Λ A]
    {x₀ : Space n} {R b s T : ℝ} {v : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hsT : s < T)
    (hv : IsWeakSupersolutionWith p A (spaceTimeCylinder (quantitativePhysicalBall x₀ R) s T) v G) :
    IsWeakSubsolutionWith p A (spaceTimeCylinder (quantitativePhysicalBall x₀ R) s T)
      (deficit b v) (deficitGradient b v G) := by
  let Q := spaceTimeCylinder (quantitativePhysicalBall x₀ R) s T
  refine ⟨deficit_weakData p (ν := ν) (Λ := Λ) A hv.1 b, ?_⟩
  intro φ hφ0
  simp only [Pi.zero_apply, zero_mul, integral_zero]
  have hD := FunctionSpaces.Internal.isOpen_quantitativePhysicalBall x₀ R
  obtain ⟨D, ho, hcD, hDQ, a, e, hsa, hae, heT, hsφ⟩ :=
    Equation.Internal.LocalEnergy.Weak.exists_enclosing_subcylinder hD hsT
      φ.property.2.1.isCompact φ.property.2.2
  let c := (e + T) / 2
  have hec : e < c := by dsimp [c]; linarith
  have hcT : c < T := by dsimp [c]; linarith
  have hinc : closure D ×ˢ Icc a c ⊆ Q := by
    intro z hz
    exact ⟨hDQ hz.1, hsa.trans_le hz.2.1, hz.2.2.trans_lt hcT⟩
  let f := fun z => b - v z
  have hu : IsWeakSubsolutionWith p A Q f (-G) := by
    simpa only [neg_zero] using hv.const_sub (ν := ν) (Λ := Λ) b
  have hE := hu.1.rawEnergy.2.2 D ho hcD a c (hae.trans hec) hinc
  have hsub : spaceTimeCylinder D a c ⊆ Q :=
    (Set.prod_mono subset_closure Ioo_subset_Icc_self).trans hinc
  have h := integral_positivePart_nonpos hn hp ho (hcD.isBounded.subset subset_closure)
    hae hec (ν := ν) (Λ := Λ) (hu.restrict (ho.prod isOpen_Ioo) hsub) hE
    φ.property.1 φ.property.2.1 hsφ hφ0
  have heq : (fun z => if 0 < f z then (-G) z else 0) = deficitGradient b v G := by
    funext z
    simp only [f, sub_pos, deficitGradient, Pi.neg_apply]
  rw [heq] at h
  change (∫ z, weakIntegrand A (deficit b v) (deficitGradient b v G) φ.val z
    ∂cylinderMeasure D a e) ≤ 0 at h
  rw [show cylinderMeasure D a e = volume.restrict (spaceTimeCylinder D a e)
    from Measure.prod_restrict D (Ioo a e)] at h
  let ψ : Analysis.smoothTestSubmodule (spaceTimeCylinder D a e) :=
    ⟨φ.val, φ.property.1, φ.property.2.1, hsφ⟩
  exact (integral_weakIntegrand_of_subset (u := deficit b v) (G := deficitGradient b v G)
    (A := A) ((Set.prod_mono subset_rfl (Ioo_subset_Ioo_right hec.le)).trans hsub) ψ) ▸ h

/-- The nonnegative reflected deficit in `lem:persistence` is a subsolution
for the same ambient field, with the original gradient masked at the floor. -/
theorem reflectedDeficitAt {n : ℕ} (hn : 2 ≤ n) {p : Exponent} (hp : 2 < p.val)
    {ν Λ : ℝ} {A : StructureOperator n} [IsPStructure p ν Λ A] :
    ∀ (x₀ : Space n) (R b s T : ℝ) (v : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
      0 < R → 0 < b → s < T →
      let Q := spaceTimeCylinder (quantitativePhysicalBall x₀ R) s T
      IsWeakSupersolutionWith p A Q v G →
      (∀ᵐ z ∂volume.restrict Q, 0 ≤ v z) →
      HasInitialTraceAtLeast x₀ R b s T v →
      IsWeakSubsolutionWith p A Q (deficit b v) (deficitGradient b v G) ∧
      (∀ᵐ z ∂volume.restrict Q, 0 ≤ deficit b v z ∧ deficit b v z ≤ b) ∧
      (∀ r, 0 < r → r < R → HasZeroInitialTrace (quantitativePhysicalBall x₀ r) s T (deficit b v)) := by
  intro x₀ R b s T v G hR hb hsT Q hv hnon htrace
  exact ⟨deficit_subsolution hn hp (ν := ν) (Λ := Λ) hsT hv,
    hnon.mono (fun _ hz => deficit_bounds hb.le hz),
    deficit_zeroInitialTrace_of_initialFloor hR hb hsT htrace hv.1.rawEnergy.1 hnon⟩

/-- Persistence of a floor in product order, for the canonical value, and on identified pivots (`lem:persistence`). -/
private def PlateauAt {n : ℕ} (p : Exponent) (A : StructureOperator n) (κ : ℝ) : Prop :=
  ∀ (x₀ : Space n) (R b s T : ℝ) (v : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
    0 < R → 0 < b → s < T →
    let Q := spaceTimeCylinder (quantitativePhysicalBall x₀ R) s T
    let D := quantitativePhysicalBall x₀ (R/2)
    let stop := min T (s + propagationTime p κ b R)
    IsWeakSupersolutionWith p A Q v G →
    (∃ M, ∀ᵐ z ∂volume.restrict Q, 0 ≤ v z ∧ v z ≤ M) →
    HasInitialTraceAtLeast x₀ R b s T v →
    (∀ᵐ z ∂volume.restrict (spaceTimeCylinder D s stop), b ≤ v z) ∧
    (∀ z : Q, z.val ∈ spaceTimeCylinder D s stop → (b : EReal) ≤ essLiminf Q v z) ∧
    (∀ c, s < c → c < T → c ≤ stop → ∀ P : HPath D s c,
      (∀ᵐ t ∂Evolution.timeMeasure s c, IsIdentifiedSlice v P (Evolution.Time.toClosed t)) →
      ∀ t : ClosedTime s c, ∀ᵐ x ∂spatialMeasure D, b ≤ P t x)

/-- A bounded nonnegative weak supersolution with zero initial deficit traces on smaller concentric
balls has the plateau lower bound on the intrinsic half-radius window, almost everywhere and for
the canonical representative, with the corresponding identified-slice bound. -/
private def DeficitTracePlateauAt {n : ℕ} (p : Exponent) (A : StructureOperator n) (κ : ℝ) : Prop :=
  ∀ (x₀ : Space n) (R b s T : ℝ) (v : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
    0 < R → 0 < b → s < T →
    let Q := spaceTimeCylinder (quantitativePhysicalBall x₀ R) s T
    let D := quantitativePhysicalBall x₀ (R/2)
    let stop := min T (s + propagationTime p κ b R)
    IsWeakSupersolutionWith p A Q v G →
    (∃ M, ∀ᵐ z ∂volume.restrict Q, 0 ≤ v z ∧ v z ≤ M) →
    (∀ r, 0 < r → r < R → HasZeroInitialTrace (quantitativePhysicalBall x₀ r) s T (deficit b v)) →
    (∀ᵐ z ∂volume.restrict (spaceTimeCylinder D s stop), b ≤ v z) ∧
    (∀ z : Q, z.val ∈ spaceTimeCylinder D s stop → (b : EReal) ≤ essLiminf Q v z) ∧
    (∀ c, s < c → c < T → c ≤ stop → ∀ P : HPath D s c,
      (∀ᵐ t ∂Evolution.timeMeasure s c, IsIdentifiedSlice v P (Evolution.Time.toClosed t)) →
      ∀ t : ClosedTime s c, ∀ᵐ x ∂spatialMeasure D, b ≤ P t x)

/-- Reception's closed receiver is strictly inside the open plateau (`lem:reception`). -/
private def ReceptionAt {n : ℕ} (p : Exponent) (A : StructureOperator n) (κ : ℝ) : Prop :=
  ∀ (L r q σ T : ℝ) (v : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
    4 < L → 0 < r → 0 < q → 2 ≤ κ * (2 * L) ^ p.val →
    let s := q ^ (2 - p.val) * r ^ p.val
    let Q := spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) (4 * L * r)) σ T
    (-(9/2 : ℝ) * s < σ) → σ < -s → s/2 < T →
    IsWeakSupersolutionWith p A Q v G →
    (∃ M, ∀ᵐ z ∂volume.restrict Q, 0 ≤ v z ∧ v z ≤ M) →
    HasInitialTraceAtLeast (0 : Space n) (4 * L * r) (2 * q) σ T v →
    ∀ (z : Q), z.val ∈ (quantitativePhysicalBall (0 : Space n) (2 * L * r) ×ˢ Icc (-s) (s/2)) →
      ((2 * q : ℝ) : EReal) ≤ essLiminf Q v z

/-- The displayed receiver time may equal the intrinsic cutoff inside the ambient domain.
The path here is the original path restricted to B₂ and the closed time window (`eq:weak-harnack`). -/
private def CommonReceiverAt {n : ℕ} (p : Exponent) (A : StructureOperator n) (κ : ℝ) : Prop :=
  ∀ (H τ S b : ℝ) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (P : HPath (quantitativePhysicalBall (0 : Space n) ((4 : ℝ)/2)) τ S),
    τ < S → S < H → 0 < b → S ≤ τ + propagationTime p κ b 4 →
    let Q := spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) 4) τ H
    IsWeakSupersolutionWith p A Q u G →
    (∃ M, ∀ᵐ z ∂volume.restrict Q, 0 ≤ u z ∧ u z ≤ M) →
    HasInitialTraceAtLeast (0 : Space n) 4 b τ H u →
    (∀ᵐ t ∂Evolution.timeMeasure τ S, IsIdentifiedSlice u P (Evolution.Time.toClosed t)) →
    ∀ t : ClosedTime τ S, t.val = S → IsIdentifiedSlice u P t →
      ∀ᵐ x ∂volume.restrict (quantitativePhysicalBall (0 : Space n) ((4 : ℝ)/2)), b ≤ u (x,S)

/-- Cold takes t₁ = τ or T_c, hot takes t₁ = T_h and its lowered height.
The exact pivot endpoint is provided separately by CommonReceiverAt (`eq:weak-harnack`). -/
private def SynchronizationAt {n : ℕ} (p : Exponent) (A : StructureOperator n) (κ : ℝ) : Prop :=
  ∀ (H τ b t₁ t₂ : ℝ) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
    0 < b → τ ≤ t₁ → t₁ < t₂ → t₂ ≤ min H (τ + propagationTime p κ b 4) →
    let Q := spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) 4) τ H
    IsWeakSupersolutionWith p A Q u G →
    (∃ M, ∀ᵐ z ∂volume.restrict Q, 0 ≤ u z ∧ u z ≤ M) →
    HasInitialTraceAtLeast (0 : Space n) 4 b τ H u →
    ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) ((4 : ℝ)/2)) t₁ t₂), b ≤ u z

/-- Canonical floor (`lem:persistence`). -/
theorem canonical_floor {n : ℕ} {D : Set (Space n)} {Q : Set (Space n × ℝ)}
    {s c b : ℝ} {v : Space n × ℝ → ℝ} (ho : IsOpen D) (_hQ : IsOpen Q)
    (hfloor : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D s c), b ≤ v z)
    (z : Q) (hz : z.val ∈ spaceTimeCylinder D s c) :
    (b : EReal) ≤ essLiminf Q v z :=
  Analysis.Internal.LocalEnergy.Singular.Lower.le_canonicalLower_of_ae_nhds Q v z b
    (spaceTimeCylinder D s c) ((ho.prod isOpen_Ioo).mem_nhds hz)
    (ae_mono (Measure.restrict_mono Subset.rfl Measure.restrict_le_self) hfloor)

/-- Projects a product lower bound to the actual pivot on every closed slice (`lem:persistence`). -/
theorem closed_path_floor {n : ℕ} {D : Set (Space n)} [IsFiniteMeasure (spatialMeasure D)]
    {s c b : ℝ} {v : Space n × ℝ → ℝ} (hsc : s < c) (P : HPath D s c)
    (hId : ∀ᵐ t ∂FunctionSpaces.Evolution.timeMeasure s c,
      IsIdentifiedSlice v P (FunctionSpaces.Evolution.Time.toClosed t))
    (hfloor : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D s c), b ≤ v z) :
    ∀ t : ClosedTime s c, ∀ᵐ x ∂spatialMeasure D, b ≤ P t x := by
  let k : ValueLp D := (memLp_const (μ := spatialMeasure D) (p := 2) b).toLp (fun _ => b)
  have hk : (k : Space n → ℝ) =ᵐ[spatialMeasure D] fun _ => b := MemLp.coeFn_toLp _
  rw [← PParabolic.Regularity.LocalEnergy.Singular.Lower.cylinderMeasure_eq_restrict] at hfloor
  have hsec := (ae_restrict_iff_subtype measurableSet_Ioo).mp (Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hfloor)
  have horder := Analysis.Internal.Analysis.order_closed_paths_of_ae hsc
    (fun _ => k) P continuous_const P.continuous
    (by
      filter_upwards [hsec, hId] with t ht hrep
      filter_upwards [ht, hrep, hk] with x hx hr hconst
      rw [hconst]
      exact hx.trans_eq (show v (x, t.val) = P (FunctionSpaces.Evolution.Time.toClosed t) x from hr))
  intro t
  filter_upwards [horder t, hk] with x hx hconst
  simpa only [hconst] using hx

/-- The intrinsic duration on the larger reception ball (`lem:reception`). -/
theorem reception_clock (p : Exponent) {κ L r q : ℝ}
    (hL : 0 < L) (hr : 0 < r) (hq : 0 < q)
    (hclock : 2 ≤ κ * (2 * L) ^ p.val) :
    8 * (q ^ (2 - p.val) * r ^ p.val) ≤
      κ * (2 * q) ^ (2 - p.val) * (4 * L * r) ^ p.val := by
  have htwo : 0 ≤ (2 : ℝ) := by norm_num
  have hpow : (2 : ℝ) ^ (2 - p.val) * (2 : ℝ) ^ p.val = 4 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), sub_add_cancel]
    norm_num
  have hsplit : κ * (2 * q) ^ (2 - p.val) * (4 * L * r) ^ p.val =
      4 * (κ * (2 * L) ^ p.val) * (q ^ (2 - p.val) * r ^ p.val) := by
    rw [show 4 * L * r = (2 * (2 * L)) * r by ring,
      Real.mul_rpow htwo hq.le, Real.mul_rpow (by positivity : 0 ≤ 2 * (2 * L)) hr.le,
      Real.mul_rpow htwo (by positivity : 0 ≤ 2 * L)]
    calc
      _ = ((2 : ℝ) ^ (2 - p.val) * (2 : ℝ) ^ p.val) *
          (κ * (2 * L) ^ p.val) * (q ^ (2 - p.val) * r ^ p.val) := by ring
      _ = _ := by rw [hpow]
  rw [hsplit]
  exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (Real.rpow_nonneg hq.le _) (Real.rpow_nonneg hr.le _))

/-- The plateau gives the floor at the displayed receiver time (`eq:weak-harnack`). -/
private theorem common_receiver_of_plateau {n : ℕ} {p : Exponent} {A : StructureOperator n} {κ : ℝ}
    (hplateau : PlateauAt p A κ) : CommonReceiverAt p A κ := by
  intro H τ S b u G P hτS hSH hb hclock Q huv hbdd htrace hid t ht hidt
  have h := hplateau 0 4 b τ H u G (by norm_num) hb (hτS.trans hSH)
  have hP := (h huv hbdd htrace).2.2 S hτS hSH (le_min hSH.le hclock) P hid t
  change (fun x => u (x,t.val)) =ᵐ[spatialMeasure (quantitativePhysicalBall (0 : Space n) ((4 : ℝ)/2))]
    (P t : Space n → ℝ) at hidt
  filter_upwards [hP, hidt] with x hx hxe
  simpa only [← ht, hxe] using hx

/-- The plateau gives the product floor on a synchronization window (`eq:weak-harnack`). -/
private theorem synchronization_of_plateau {n : ℕ} {p : Exponent} {A : StructureOperator n} {κ : ℝ}
    (hplateau : PlateauAt p A κ) : SynchronizationAt p A κ := by
  intro H τ b t₁ t₂ u G hb hτ h12 h₂ Q hweak hbdd htrace
  have hτH := (lt_of_le_of_lt hτ h12).trans_le (h₂.trans (min_le_left _ _))
  have h := hplateau 0 4 b τ H u G (by norm_num) hb hτH
  exact ae_mono (Measure.restrict_mono (Set.prod_mono subset_rfl (Ioo_subset_Ioo hτ h₂)) le_rfl)
    (h hweak hbdd htrace).1

/-- The plateau supplies the floor on the closed reception window (`lem:reception`). -/
private theorem reception_of_plateau {n : ℕ} {p : Exponent} {A : StructureOperator n} {κ : ℝ}
    (hplateau : PlateauAt p A κ) : ReceptionAt p A κ := by
  intro L r q σ T v G hL hr hq hclock s Q hσ₀ hσ₁ hT hv hbdd htrace z hz
  have hs : 0 < s := mul_pos (Real.rpow_pos_of_pos hq _) (Real.rpow_pos_of_pos hr _)
  have hσT : σ < T := by linarith only [hs, hσ₁, hT]
  have hR : 0 < 4 * L * r := by positivity
  have hb : 0 < 2 * q := by positivity
  have hd := reception_clock p (show 0 < L by linarith) hr hq hclock
  have hplateau' := (hplateau 0 (4 * L * r) (2 * q) σ T v G hR hb hσT hv hbdd htrace).2.1
  apply hplateau' z
  refine ⟨?_, hσ₁.trans_le hz.2.1, lt_min (hz.2.2.trans_lt hT) ?_⟩
  · have heq : 4 * L * r / 2 = 2 * L * r := by ring
    change z.val.1 ∈ quantitativePhysicalBall (0 : Space n) (4 * L * r / 2)
    rw [heq]
    exact hz.1
  · have hd' : 8 * s ≤ propagationTime p κ (2*q) (4*L*r) := hd
    exact hz.2.2.trans_lt (by linarith only [hσ₀, hs, hd'])

/-- Finite propagation applied to the reflected deficit preserves the floor (`lem:persistence`). -/
private theorem plateau_of_propagation {n : ℕ} (hn : 2 ≤ n) {p : Exponent} (hp : 2 < p.val)
    {ν Λ : ℝ} {A : StructureOperator n} [IsPStructure p ν Λ A] {κ : ℝ}
    (hprop : FinitePropagationAt p A κ) : DeficitTracePlateauAt p A κ := by
  intro x₀ R b s T v G hR hb hsT Q D stop hv hBound htrace
  obtain ⟨M, hM⟩ := hBound
  have hw := deficit_subsolution hn hp (ν := ν) (Λ := Λ) (b := b) hsT hv
  have hzero := hprop x₀ R b s T (deficit b v) (deficitGradient b v G) hR hb hsT hw
    (hM.mono fun _ hz => deficit_bounds hb.le hz.1) htrace
  have hfloor : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D s stop), b ≤ v z :=
    hzero.mono fun z hz => sub_nonpos.mp ((le_max_left (b-v z) 0).trans_eq hz)
  refine ⟨hfloor, ?_, ?_⟩
  · intro z hz
    exact canonical_floor (FunctionSpaces.Internal.isOpen_quantitativePhysicalBall x₀ (R/2))
      ((FunctionSpaces.Internal.isOpen_quantitativePhysicalBall x₀ R).prod isOpen_Ioo)
      hfloor z hz
  · intro c hsc hcT hcstop P hid
    let : IsFiniteMeasure (spatialMeasure D) := by
      change IsFiniteMeasure (volume.restrict D)
      exact isFiniteMeasure_restrict.mpr
        (FunctionSpaces.Internal.isBounded_quantitativePhysicalBall x₀ (R/2)).measure_lt_top.ne
    have hcyl : spaceTimeCylinder D s c ⊆ spaceTimeCylinder D s stop :=
      Set.prod_mono subset_rfl (Ioo_subset_Ioo le_rfl hcstop)
    exact closed_path_floor hsc P hid (ae_mono (Measure.restrict_mono hcyl le_rfl) hfloor)

/-- One structural clock provides `lem:persistence`, the persistence step in
`lem:reception`, and the two synchronization outputs for `eq:weak-harnack`. -/
theorem exists_plateau_receiver_clock (n : ℕ) (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (A : StructureOperator n) [IsPStructure p ν Λ A],
      (∀ (x₀ : Space n) (R b s T : ℝ) (v : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
        0 < R → 0 < b → s < T →
        let Q := spaceTimeCylinder (quantitativePhysicalBall x₀ R) s T
        let D := quantitativePhysicalBall x₀ (R/2)
        let stop := min T (s + κ * b ^ (2 - p.val) * R ^ p.val)
        IsWeakSupersolutionWith p A Q v G →
        (∃ M, ∀ᵐ z ∂volume.restrict Q, 0 ≤ v z ∧ v z ≤ M) →
        HasInitialTraceAtLeast x₀ R b s T v →
        (∀ᵐ z ∂volume.restrict (spaceTimeCylinder D s stop), b ≤ v z) ∧
        (∀ z : Q, z.val ∈ spaceTimeCylinder D s stop → (b : EReal) ≤ essLiminf Q v z) ∧
        (∀ c, s < c → c < T → c ≤ stop → ∀ P : HPath D s c,
          (∀ᵐ t ∂Evolution.timeMeasure s c, IsIdentifiedSlice v P (Evolution.Time.toClosed t)) →
          ∀ t : ClosedTime s c, ∀ᵐ x ∂spatialMeasure D, b ≤ P t x)) ∧
      (∀ (L r q σ T : ℝ) (v : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
        4 < L → 0 < r → 0 < q → 2 ≤ κ * (2 * L) ^ p.val →
        let s := q ^ (2 - p.val) * r ^ p.val
        let Q := spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) (4 * L * r)) σ T
        (-(9/2 : ℝ) * s < σ) → σ < -s → s/2 < T →
        IsWeakSupersolutionWith p A Q v G →
        (∃ M, ∀ᵐ z ∂volume.restrict Q, 0 ≤ v z ∧ v z ≤ M) →
        HasInitialTraceAtLeast (0 : Space n) (4 * L * r) (2 * q) σ T v →
        ∀ (z : Q), z.val ∈ (quantitativePhysicalBall (0 : Space n) (2 * L * r) ×ˢ Icc (-s) (s/2)) →
          ((2 * q : ℝ) : EReal) ≤ essLiminf Q v z) ∧
      (∀ (H τ S b : ℝ) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
        (P : HPath (quantitativePhysicalBall (0 : Space n) ((4 : ℝ)/2)) τ S),
        τ < S → S < H → 0 < b → S ≤ τ + κ * b ^ (2 - p.val) * (4 : ℝ) ^ p.val →
        let Q := spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) 4) τ H
        IsWeakSupersolutionWith p A Q u G →
        (∃ M, ∀ᵐ z ∂volume.restrict Q, 0 ≤ u z ∧ u z ≤ M) →
        HasInitialTraceAtLeast (0 : Space n) 4 b τ H u →
        (∀ᵐ t ∂Evolution.timeMeasure τ S, IsIdentifiedSlice u P (Evolution.Time.toClosed t)) →
        ∀ t : ClosedTime τ S, t.val = S → IsIdentifiedSlice u P t →
          ∀ᵐ x ∂volume.restrict (quantitativePhysicalBall (0 : Space n) ((4 : ℝ)/2)), b ≤ u (x,S)) ∧
      (∀ (H τ b t₁ t₂ : ℝ) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
        0 < b → τ ≤ t₁ → t₁ < t₂ → t₂ ≤ min H (τ + κ * b ^ (2 - p.val) * (4 : ℝ) ^ p.val) →
        let Q := spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) 4) τ H
        IsWeakSupersolutionWith p A Q u G →
        (∃ M, ∀ᵐ z ∂volume.restrict Q, 0 ≤ u z ∧ u z ≤ M) →
        HasInitialTraceAtLeast (0 : Space n) 4 b τ H u →
        ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) ((4 : ℝ)/2)) t₁ t₂), b ≤ u z) ∧
      (∀ (x₀ : Space n) (R b s T : ℝ) (v : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
        0 < R → 0 < b → s < T →
        let Q := spaceTimeCylinder (quantitativePhysicalBall x₀ R) s T
        let D := quantitativePhysicalBall x₀ (R/2)
        let stop := min T (s + κ * b ^ (2 - p.val) * R ^ p.val)
        IsWeakSupersolutionWith p A Q v G →
        (∃ M, ∀ᵐ z ∂volume.restrict Q, 0 ≤ v z ∧ v z ≤ M) →
        (∀ r, 0 < r → r < R → HasZeroInitialTrace (quantitativePhysicalBall x₀ r) s T (deficit b v)) →
        (∀ᵐ z ∂volume.restrict (spaceTimeCylinder D s stop), b ≤ v z) ∧
        (∀ z : Q, z.val ∈ spaceTimeCylinder D s stop → (b : EReal) ≤ essLiminf Q v z) ∧
        (∀ c, s < c → c < T → c ≤ stop → ∀ P : HPath D s c,
          (∀ᵐ t ∂Evolution.timeMeasure s c, IsIdentifiedSlice v P (Evolution.Time.toClosed t)) →
          ∀ t : ClosedTime s c, ∀ᵐ x ∂spatialMeasure D, b ≤ P t x)) := by
  obtain ⟨κ, hκ, hProp⟩ := exists_finitePropagationAt n hn p hp hν hΛ
  refine ⟨κ, hκ, ?_⟩
  intro A _
  have hDeficit := plateau_of_propagation hn hp (ν := ν) (Λ := Λ) (hProp A)
  have hPlateau : PlateauAt p A κ := by
    intro x₀ R b s T v G hR hb hsT Q D stop hv hBounds hTrace
    have hNonneg : ∀ᵐ z ∂volume.restrict Q, 0 ≤ v z := by
      obtain ⟨M, hM⟩ := hBounds
      exact hM.mono fun _ hz => hz.1
    exact hDeficit x₀ R b s T v G hR hb hsT hv hBounds
      (deficit_zeroInitialTrace_of_initialFloor hR hb hsT hTrace hv.1.rawEnergy.1 hNonneg)
  exact ⟨hPlateau, reception_of_plateau hPlateau, common_receiver_of_plateau hPlateau,
    synchronization_of_plateau hPlateau, hDeficit⟩

/-- In dimension at least two and for p > 2, a nonnegative bounded structural weak supersolution
on B₄ with an initial lower bound and local energy traces has the same lower bound almost
everywhere on the identified top slice of the B₂ path, for each such top time that is interior
to the larger cylinder and within the intrinsic window. -/
theorem ae_le_common_receiver_slice_of_local_paths (n : ℕ) (hn : 2 ≤ n)
    (p : Exponent) (hp : 2 < p.val) {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ κ : ℝ, 0 < κ ∧
    ∀ (A : StructureOperator n) [IsPStructure p ν Λ A] {H τ S b : ℝ}
      {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n},
      (hτS : τ < S) → S < H → 0 < b → S ≤ τ + κ * b ^ (2 - p.val) * (4 : ℝ) ^ p.val →
      IsWeakSupersolutionWith p A (spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) 4) τ H) u G →
      (∃ M, ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) 4) τ H),
        0 ≤ u z ∧ u z ≤ M) →
      (∀ᵐ x ∂spatialMeasure (quantitativePhysicalBall (0 : Space n) 4), b ≤ u (x,τ)) →
      (∀ r, 0 < r → r < 4 → ∃ (c : ℝ) (hτc : τ < c)
        (P : HPath (quantitativePhysicalBall (0 : Space n) r) τ c),
        IsIdentifiedSlice u P (Evolution.initialTime hτc) ∧
          ∀ᵐ t ∂Evolution.timeMeasure τ c, IsIdentifiedSlice u P (Evolution.Time.toClosed t)) →
      (P : HPath (quantitativePhysicalBall (0 : Space n) ((4 : ℝ) / 2)) τ S) →
      (∀ᵐ t ∂Evolution.timeMeasure τ S, IsIdentifiedSlice u P (Evolution.Time.toClosed t)) →
      IsIdentifiedSlice u P ⟨S, hτS.le, le_rfl⟩ →
      ∀ᵐ x ∂spatialMeasure (quantitativePhysicalBall (0 : Space n) ((4 : ℝ) / 2)), b ≤ u (x,S) := by
  obtain ⟨κ, hκ, h⟩ := exists_plateau_receiver_clock n hn p hp hν hΛ
  refine ⟨κ, hκ, ?_⟩
  intro A _ H τ S b u G hτS hSH hb hclock hu hBounds hFloor hPath P hId hTop
  exact (h A).2.2.1 H τ S b u G P hτS hSH hb hclock hu hBounds
    (initial_floor_of_local_paths (by norm_num) (hτS.trans hSH) u hFloor hPath)
    hId ⟨S, hτS.le, le_rfl⟩ rfl hTop

/-- At the p-Laplace field, the bounded canonical conclusion of `lem:persistence`. -/
theorem exists_bounded_plateau_persistence_pLaplace {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : 2 < p.val) :
    ∃ κ : ℝ, 0 < κ ∧
      (∀ (x0 : Space n) (R b s S : ℝ), 0 < R → 0 < b → s < S →
        ∀ v : Space n × ℝ → ℝ,
        PParabolic.IsWeakSupersolution p
          (spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S) v →
        (∃ M : ℝ, ∀ᵐ y ∂volume.restrict
          (spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S),
          0 ≤ v y ∧ v y ≤ M) →
        HasInitialTraceAtLeast x0 R b s S v →
        ∀ z : spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S,
          spatialLength (z.val.1-x0) < R/2 →
          z.val.2 < s+κ*b^(2-p.val)*R^p.val →
          (b : EReal) ≤ essLiminf
            (spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S) v z) := by
  obtain ⟨κ, hκ, h⟩ :=
    exists_plateau_receiver_clock n hn p hp (ν := 1) (Λ := 1) zero_lt_one zero_lt_one
  refine ⟨κ, hκ, ?_⟩
  intro x₀ R b s S hR hb hsS v hv hBounds hTrace z hz ht
  have ho : IsOpen (spaceTimeCylinder (quantitativePhysicalBall x₀ R) s S) :=
    (FunctionSpaces.Internal.isOpen_quantitativePhysicalBall x₀ R).prod isOpen_Ioo
  obtain ⟨G, hG⟩ := (isWeakSupersolution_pLaplace_of_isOpen ho).mpr hv
  exact ((h (pLaplace p)).1 x₀ R b s S v G hR hb hsS hG hBounds hTrace).2.1 z
    ⟨hz, z.property.2.1, lt_min z.property.2.2 ht⟩

/-- In dimension at least two and for p > 2, a common intrinsic time constant gives the estimate for
a nonnegative bounded p-Laplace weak supersolution with an initial trace floor
(forthcoming revision of arXiv:2610.26466, `lem:persistence` (i)) and for a nonnegative superparabolic function with a
comparison initial trace floor (arXiv:2610.26466v1, `lem:persistence` (i)). -/
theorem exists_plateau_persistence_pLaplace {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : 2 < p.val) :
    ∃ κ : ℝ, 0 < κ ∧
      (∀ (x0 : Space n) (R b s S : ℝ), 0 < R → 0 < b → s < S →
        ∀ v : Space n × ℝ → ℝ,
        PParabolic.IsWeakSupersolution p
          (spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S) v →
        (∃ M : ℝ, ∀ᵐ y ∂volume.restrict
          (spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S),
          0 ≤ v y ∧ v y ≤ M) →
        HasInitialTraceAtLeast x0 R b s S v →
        ∀ z : spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S,
          spatialLength (z.val.1-x0) < R/2 →
          z.val.2 < s+κ*b^(2-p.val)*R^p.val →
          (b : EReal) ≤ essLiminf
            (spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S) v z) ∧
      (∀ (x0 : Space n) (R b s S : ℝ), 0 < R → 0 < b → s < S →
        ∀ v : Space n × ℝ → EReal,
        IsSuperparabolic p
          (spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S) v →
        (∀ y ∈ spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S,
          0 ≤ v y) →
        HasComparisonInitialTraceAtLeast x0 R b s S v →
        ∀ z : spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S,
          spatialLength (z.val.1-x0) < R/2 →
          z.val.2 < s+κ*b^(2-p.val)*R^p.val → (b : EReal) ≤ v z.val) := by
  obtain ⟨κ, hκ, hbounded⟩ := exists_bounded_plateau_persistence_pLaplace hn p hp
  obtain ⟨κc, hκc, _, hcomparison⟩ := PParabolic.exists_plateau_persistence hn p hp
  refine ⟨min κ κc, lt_min hκ hκc, ?_, ?_⟩
  · intro x₀ R b s S hR hb hsS v hv hBounds hTrace z hz ht
    apply hbounded x₀ R b s S hR hb hsS v hv hBounds hTrace z hz
    exact ht.trans_le (by gcongr; exact min_le_left κ κc)
  · intro x₀ R b s S hR hb hsS v hv hNonneg hTrace z hz ht
    apply hcomparison x₀ R b s S hR hb hsS v hv hNonneg hTrace z hz
    exact ht.trans_le (by gcongr; exact min_le_right κ κc)

/-- In dimension at least two and for p > 2, a bounded nonnegative p-Laplace weak supersolution with
a gradient witness and centered initial deficit trace has the lower bound for its
essential-lower-limit representative on the intrinsic half-radius window (forthcoming revision of arXiv:2610.26466,
`lem:persistence` (i)). -/
theorem exists_plateau_persistence_of_energy_trace_pLaplace {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : 2 < p.val) :
    ∃ κ : ℝ, 0 < κ ∧
      ∀ (x0 : Space n) (R b s S : ℝ), 0 < R → 0 < b → s < S →
      ∀ (v : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p
        (spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S) v G →
      (∃ M : ℝ, ∀ᵐ y ∂volume.restrict
        (spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S),
        0 ≤ v y ∧ v y ≤ M) →
      -- Deficit-trace premise for the persistence estimate.
      Regularity.Internal.LocalEnergy.HasPlateauDeficitTrace R b s S (fun y => v (x0+y.1,y.2)) →
      ∀ z : spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S,
        spatialLength (z.val.1-x0) < R/2 →
        z.val.2 < s+κ*b^(2-p.val)*R^p.val →
        (b : EReal) ≤ essLiminf
          (spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S) v z := by
  obtain ⟨κ, hκ, h⟩ :=
    exists_plateau_receiver_clock n hn p hp (ν := 1) (Λ := 1) zero_lt_one zero_lt_one
  refine ⟨κ, hκ, ?_⟩
  intro x₀ R b s S hR hb hsS v G hv hBounds hTrace z hz ht
  obtain ⟨M, hM⟩ := hBounds
  let v₀ : Space n × ℝ → ℝ := fun y => v (x₀ + y.1, y.2)
  let G₀ : Space n × ℝ → HilbertVec n := fun y => G (x₀ + y.1, y.2)
  let Q₀ := spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) R) s S
  have ho : IsOpen Q₀ :=
    (FunctionSpaces.Internal.isOpen_quantitativePhysicalBall _ _).prod isOpen_Ioo
  obtain ⟨hv₀, hBounds₀⟩ :=
    PParabolic.IsWeakSupersolutionWith.Internal.translate_physicalBall_to_center_with_bounds
      p x₀ R s S M hR hsS v G hv hM
  have hWeak₀ : IsWeakSupersolutionWith p (pLaplace p) Q₀ v₀ G₀ :=
    (isWeakSupersolutionWith_pLaplace_of_isOpen ho).mpr hv₀
  have hTrace₀ (r : ℝ) (hr : 0 < r) (hrR : r < R) :
      HasZeroInitialTrace (quantitativePhysicalBall (0 : Space n) r) s S (deficit b v₀) := by
    refine ⟨volume_quantitativePhysicalBall_pos 0 hr, hsS, ?_⟩
    simpa only [deficit, v₀, FunctionSpaces.Internal.quantitativePhysicalBall_zero] using
      hTrace.initialTrace r hr hrR
  have hPersistence := (h (pLaplace p)).2.2.2.2 0 R b s S v₀ G₀ hR hb hsS
    hWeak₀ ⟨M, hBounds₀⟩ hTrace₀
  rw [← Analysis.LocalEnergy.Singular.Lower.essLiminf_translate_physicalBall x₀ R s S hR hsS v z]
  apply hPersistence.2.1
  refine ⟨?_, z.property.2.1, lt_min z.property.2.2 ht⟩
  simpa only [quantitativePhysicalBall, mem_ofPred_eq, sub_zero] using hz

-- Specialize the deficit-trace estimate to the persistence statement.
example {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val) :
    ∃ κ : ℝ, 0 < κ ∧
      ∀ (x₀ : Space n) (R b s S : ℝ), 0 < R → 0 < b → s < S →
      ∀ (v : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p
        (spaceTimeCylinder (quantitativePhysicalBall x₀ R) s S) v G →
      (∃ M : ℝ, ∀ᵐ y ∂volume.restrict (spaceTimeCylinder (quantitativePhysicalBall x₀ R) s S),
        0 ≤ v y ∧ v y ≤ M) →
      Regularity.Internal.LocalEnergy.HasPlateauSourceEnergy hn p R s S
        (fun y => v (x₀ + y.1, y.2)) (fun y => G (x₀ + y.1, y.2)) →
      Regularity.Internal.LocalEnergy.HasPlateauDeficitTrace R b s S (fun y => v (x₀ + y.1, y.2)) →
      ∀ z : spaceTimeCylinder (quantitativePhysicalBall x₀ R) s S,
        spatialLength (z.val.1 - x₀) < R / 2 →
        z.val.2 < s + κ * b ^ (2 - p.val) * R ^ p.val →
        (b : EReal) ≤ essLiminf (spaceTimeCylinder (quantitativePhysicalBall x₀ R) s S) v z := by
  obtain ⟨κ, hκ, h⟩ := exists_plateau_persistence_of_energy_trace_pLaplace hn p hp
  refine ⟨κ, hκ, ?_⟩
  intro x₀ R b s S hR hb hsS v G hv hBounds _ hTrace z hz ht
  exact h x₀ R b s S hR hb hsS v G hv hBounds hTrace z hz ht

end PParabolic.Coefficient.Propagation
