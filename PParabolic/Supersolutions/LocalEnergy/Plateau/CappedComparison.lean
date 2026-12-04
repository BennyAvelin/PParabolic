/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Weak.CarrierAdapters
public import PParabolic.Equation.API.ExplicitGradientWeakSolutions
public import PParabolic.Equation.Weak.TruncatedEnergy
import PParabolic.Equation.Weak.Trace.InitialTraceAverages
import PParabolic.Equation.Weak.Basic.Profiles
import PParabolic.Analysis.SmoothCompactCutoff
import PParabolic.Supersolutions.Comparison.ContinuousLocalComparison

/-! Reusable capped comparison estimates on a plateau.-/

public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal ContDiff

namespace PParabolic.Supersolutions.Internal.LocalEnergy

/-- The literal cap density is integrable and dominated
by the initial deficit; its literal spatial integral is nonnegative at every
time and has the stated deficit bound for almost every time.-/
theorem capped_deficit_energy_integrable_and_le {n : ℕ} (p : PParabolic.Exponent)
    (A D : Set (PParabolic.Space n)) (hA : IsOpen A) (_hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (hDA : closure D ⊆ A)
    (b s c S : ℝ) (hb : 0 < b) (_hsc : s < c) (hcS : c < S)
    (v h : PParabolic.Space n × ℝ → ℝ)
    (hv : PParabolic.IsWeakSupersolution p (PParabolic.spaceTimeCylinder A s S) v)
    (hh : PParabolic.IsWeakSubsolution p (PParabolic.spaceTimeCylinder A s S) h)
    (hv0 : ∀ᵐ y ∂volume.restrict (PParabolic.spaceTimeCylinder A s S), 0 ≤ v y)
    (hhb : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s c, h y ≤ b)
    (χ : PParabolic.Space n → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (_hcχ : HasCompactSupport χ) (_hsχ : tsupport χ ⊆ D)
    (hχ01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) :
    AEStronglyMeasurable
        (fun y => χ y.1 * PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1 (h y-v y))
        (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s c) ∧
    (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s c,
      0 ≤ χ y.1 * PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1 (h y-v y) ∧
      χ y.1 * PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1 (h y-v y) ≤ max (b-v y) 0 ∧
      max (b-v y) 0 ≤ b) ∧
    Integrable
      (fun y => χ y.1 * PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1 (h y-v y))
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s c) ∧
    (let F : ℝ → ℝ := fun t => ∫ x,
      χ x * PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1 (h (x,t)-v (x,t))
      ∂volume.restrict D
     Integrable F (volume.restrict (Ioo s c)) ∧
     (∀ t : ℝ, 0 ≤ F t) ∧
     (∀ᵐ t ∂volume.restrict (Ioo s c), F t ≤
       ∫ x, max (b-v (x,t)) 0 ∂volume.restrict D)) := by
  let U := PParabolic.spaceTimeCylinder A s S
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s c
  let ν := volume.restrict D
  let τ := volume.restrict (Ioo s c)
  let density : PParabolic.Space n × ℝ → ℝ := fun y =>
    χ y.1 * PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1 (h y-v y)
  let deficit : PParabolic.Space n × ℝ → ℝ := fun y => max (b-v y) 0
  let F : ℝ → ℝ := fun t => ∫ x, density (x,t) ∂ν

  have hU : IsOpen U := hA.prod isOpen_Ioo
  have hDA' : D ⊆ A := subset_closure.trans hDA
  have hsub : D ×ˢ Ioo s c ⊆ U := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    exact ⟨hDA' hx, ht.1, ht.2.trans hcS⟩
  have hμU : μ ≤ volume.restrict U := by
    dsimp only [μ]
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
    exact Measure.restrict_mono_set volume hsub

  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : IsFiniteMeasure τ := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := by
    change IsFiniteMeasure (ν.prod τ)
    infer_instance

  obtain ⟨G, hvraw⟩ :=
    (PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw
      p U hU v).mp hv
  have hvmU : AEStronglyMeasurable v (volume.restrict U) := hvraw.1.1
  have hvm : AEStronglyMeasurable v μ := hvmU.mono_measure hμU

  obtain ⟨H, hhraw⟩ :=
    (PParabolic.isWeakSubsolution_iff_existsWith p U hU h).mpr hh
  have hhmU : AEStronglyMeasurable h (volume.restrict U) := hhraw.1.1
  have hhm : AEStronglyMeasurable h μ := hhmU.mono_measure hμU

  have hv0μ : ∀ᵐ y ∂μ, 0 ≤ v y := ae_mono hμU hv0
  have hdiffm : AEStronglyMeasurable (fun y => h y-v y) μ := hhm.sub hvm
  have hcapm : AEStronglyMeasurable
      (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1 (h y-v y)) μ :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_contDiff 1).continuous
      |>.comp_aestronglyMeasurable hdiffm
  have hχm : AEStronglyMeasurable (fun y => χ y.1) μ :=
    (hχ.continuous.comp continuous_fst).aestronglyMeasurable
  have hdenm : AEStronglyMeasurable density μ := by
    exact hχm.mul hcapm

  have hpoint : ∀ᵐ y ∂μ,
      0 ≤ density y ∧ density y ≤ deficit y ∧ deficit y ≤ b := by
    filter_upwards [hv0μ, hhb] with y hv0y hhy
    have hcap0 : 0 ≤ PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1 (h y-v y) :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_nonneg zero_le_one _
    have hcap : PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1 (h y-v y) ≤
        max (h y-v y) 0 := by
      simpa only [one_mul] using
        (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_le_linear zero_le_one (h y-v y))
    have hcapb : PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1 (h y-v y) ≤
        max (b-v y) 0 := hcap.trans (max_le_max (sub_le_sub_right hhy _) le_rfl)
    have hχcap : density y ≤ PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1 (h y-v y) := by
      dsimp [density]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hχ01 y.1).2 hcap0
    have hdefb : max (b-v y) 0 ≤ b :=
      max_le (by linarith) hb.le
    refine ⟨?_, ?_, hdefb⟩
    · dsimp [density]
      exact mul_nonneg (hχ01 y.1).1 hcap0
    · exact hχcap.trans hcapb

  have hden : Integrable density μ := by
    apply (integrable_const b).mono' hdenm
    filter_upwards [hpoint] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg hy.1]
    exact hy.2.1.trans hy.2.2

  have hdefm : AEStronglyMeasurable deficit μ := by
    exact ((aemeasurable_const.sub hvm.aemeasurable).max aemeasurable_const).aestronglyMeasurable
  have hdef : Integrable deficit μ := by
    apply (integrable_const b).mono' hdefm
    filter_upwards [hv0μ] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    dsimp [deficit]
    exact max_le (by linarith) hb.le

  have hF : Integrable F τ := by
    change Integrable (fun t => ∫ x, density (x,t) ∂ν) τ
    exact hden.integral_prod_right

  have hpointT : ∀ᵐ t ∂τ, ∀ᵐ x ∂ν,
      0 ≤ density (x,t) ∧ density (x,t) ≤ deficit (x,t) ∧ deficit (x,t) ≤ b :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hpoint

  have hFle : ∀ᵐ t ∂τ, F t ≤ ∫ x, deficit (x,t) ∂ν := by
    filter_upwards [hden.prod_left_ae, hdef.prod_left_ae, hpointT] with t hden_t hdef_t hpoint_t
    have hmono : (∫ x, density (x,t) ∂ν) ≤ ∫ x, deficit (x,t) ∂ν :=
      integral_mono_ae hden_t hdef_t (hpoint_t.mono fun x hx => hx.2.1)
    exact hmono

  have hF_nonneg : ∀ t : ℝ, 0 ≤ F t := by
    intro t
    apply integral_nonneg
    intro x
    dsimp [density]
    exact mul_nonneg (hχ01 x).1
      (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_nonneg zero_le_one _)

  refine ⟨hdenm, ?_, hden, ?_⟩
  · filter_upwards [hpoint] with y hy
    exact hy
  · refine ⟨?_, hF_nonneg, ?_⟩
    · simpa only [F, μ, ν, τ, PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure] using hF
    · simpa only [F, deficit, μ, ν, τ, PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure] using hFle


/-- A nonempty compact temporal support has a strict enclosure inside its
original open interval, with an extra upper margin.-/
private theorem exists_Ioo_subset_of_compact_time_support {s c : ℝ} {θ : ℝ → ℝ}
    (hcθ : HasCompactSupport θ) (hsθ : tsupport θ ⊆ Ioo s c)
    (hne : (tsupport θ).Nonempty) :
    ∃ a d e : ℝ, s < a ∧ a < d ∧ d < e ∧ e < c ∧
      tsupport θ ⊆ Ioo a d := by
  obtain ⟨lo,hlo,hmin⟩ := hcθ.isCompact.exists_isMinOn hne continuous_id.continuousOn
  obtain ⟨hi,hhi,hmax⟩ := hcθ.isCompact.exists_isMaxOn hne continuous_id.continuousOn
  have hslo := (hsθ hlo).1
  have hhic := (hsθ hhi).2
  have hlohi : lo ≤ hi := hmin hhi
  refine ⟨(s+lo)/2,(hi+c)/2,((hi+c)/2+c)/2,?_,?_,?_,?_,?_⟩
  · linarith
  · linarith
  · linarith
  · linarith
  · intro t ht
    have hlot : lo ≤ t := hmin ht
    have hthi : t ≤ hi := hmax ht
    constructor <;> linarith

/-- (manuscript, `lem:persistence`): The literal capped-energy profile satisfies the
normalized compact C¹ distribution inequality on the full original interval.
-/
theorem integral_capped_energy_mul_deriv_nonneg_of_inactive_cutoff {n : ℕ} (p : PParabolic.Exponent)
    (A D : Set (PParabolic.Space n)) (hA : IsOpen A) (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (hDA : closure D ⊆ A)
    (b s c S : ℝ) (hb : 0 < b) (hsc : s < c) (hcS : c < S)
    (v h : PParabolic.Space n × ℝ → ℝ)
    (hv : PParabolic.IsWeakSupersolution p (PParabolic.spaceTimeCylinder A s S) v)
    (hh : PParabolic.IsWeakSubsolution p (PParabolic.spaceTimeCylinder A s S) h)
    (hv0 : ∀ᵐ y ∂volume.restrict (PParabolic.spaceTimeCylinder A s S), 0 ≤ v y)
    (hhb : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s c, h y ≤ b)
    (χ : PParabolic.Space n → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hcχ : HasCompactSupport χ) (hsχ : tsupport χ ⊆ D)
    (hχ01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hcut : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s c,
      PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart 1 (h y-v y) •
        PParabolic.FunctionSpaces.smoothSpatialGradient χ y.1 = 0) :
    ∀ θ : ℝ → ℝ, ContDiff ℝ 1 θ → HasCompactSupport θ →
      tsupport θ ⊆ Ioo s c → (∀ t, 0 ≤ θ t ∧ θ t ≤ 1) →
      0 ≤ ∫ t in Ioo s c,
        (∫ x, χ x *
          PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1 (h (x,t)-v (x,t))
          ∂volume.restrict D) * deriv θ t := by
  let F : ℝ → ℝ := fun t => ∫ x,
    χ x * PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1 (h (x,t)-v (x,t))
    ∂volume.restrict D
  have hcD : IsCompact (closure D) := hDb.isCompact_closure
  have hcap := PParabolic.Supersolutions.Internal.LocalEnergy.capped_deficit_energy_integrable_and_le p A D hA hD hDb hDA
    b s c S hb hsc hcS v h hv hh hv0 hhb χ hχ hcχ hsχ hχ01
  rcases hcap with ⟨_, _, hfi, _⟩
  intro θ hθ hcθ hsθ hθ01
  by_cases hempty : tsupport θ = ∅
  · have hz : θ = fun _ => 0 := by
      funext t
      apply Function.notMem_support.mp
      intro ht
      have hm := subset_tsupport θ ht
      rw [hempty] at hm
      exact hm
    simp only [hz, deriv_const, mul_zero, integral_zero, le_refl]
  obtain ⟨a,d,e,hsa,had,hde,hec,hsθ'⟩ :=
    exists_Ioo_subset_of_compact_time_support hcθ hsθ (nonempty_iff_ne_empty.mpr hempty)
  have hae : a < e := had.trans hde
  have htime : Ioo a e ⊆ Ioo s c := fun t ht =>
    ⟨hsa.trans ht.1, ht.2.trans hec⟩
  have hQ : closure D ×ˢ Icc a e ⊆ PParabolic.spaceTimeCylinder A s S := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    exact ⟨hDA hx, hsa.trans_le ht.1, ht.2.trans_lt (hec.trans hcS)⟩
  let η := PParabolic.Equation.Internal.LocalEnergy.Weak.tensorTest χ θ
  have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by norm_num)
  have hη1 : ContDiff ℝ 1 η := by
    change ContDiff ℝ 1 (fun y : PParabolic.Space n × ℝ => χ y.1 * θ y.2)
    exact (hχ1.comp contDiff_fst).mul (hθ.comp contDiff_snd)
  have hcη : HasCompactSupport η := by
    simpa only [η] using
      PParabolic.Equation.Internal.LocalEnergy.Weak.hasCompactSupport_tensorTest hcχ hcθ
  have hsη : tsupport η ⊆ PParabolic.spaceTimeCylinder D a d := by
    simpa only [η, PParabolic.spaceTimeCylinder] using
      (PParabolic.Equation.Internal.LocalEnergy.Weak.tsupport_tensorTest_subset χ θ).trans
        (prod_mono hsχ hsθ')
  have hη01 : ∀ y, 0 ≤ η y ∧ η y ≤ 1 := by
    intro y
    simp only [η, PParabolic.Equation.Internal.LocalEnergy.Weak.tensorTest]
    constructor
    · exact mul_nonneg (hχ01 y.1).1 (hθ01 y.2).1
    · calc
        χ y.1 * θ y.2 ≤ 1 * θ y.2 :=
          mul_le_mul_of_nonneg_right (hχ01 y.1).2 (hθ01 y.2).1
        _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left (hθ01 y.2).2 (by norm_num)
        _ = 1 := by ring
  have hcut' := ae_mono
    (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono subset_rfl htime) hcut
  obtain ⟨Gh,Gv,hGh,hGv,hEi,hNi,hres⟩ :=
    PParabolic.Supersolutions.Internal.Comparison.two_source_positive_cap_nonenergy_distribution
      p hh hv D hD hcD a e hae hQ 1 (by norm_num) d hde η hη1 hcη hsη hη01
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a e
  have hcutFlux : ∀ᵐ y ∂μ,
      PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart 1 (h y-v y) *
        inner ℝ (PParabolic.Equation.pFlux p (Gh y)-PParabolic.Equation.pFlux p (Gv y))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y) = 0 := by
    filter_upwards [hcut'] with y hy
    rw [show PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y =
        θ y.2 • PParabolic.FunctionSpaces.smoothSpatialGradient χ y.1 by
      simpa only [η] using
        PParabolic.Equation.Internal.LocalEnergy.Weak.testSpatialGradient_tensorTest hχ1 hθ y]
    rw [inner_smul_right]
    have hz := congrArg (fun w : PParabolic.HilbertVec n =>
      inner ℝ (PParabolic.Equation.pFlux p (Gh y)-PParabolic.Equation.pFlux p (Gv y)) w) hy
    simp only [inner_smul_right, inner_zero_right] at hz
    calc
      PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart 1 (h y-v y) *
          (θ y.2 * inner ℝ (PParabolic.Equation.pFlux p (Gh y)-PParabolic.Equation.pFlux p (Gv y))
            (PParabolic.FunctionSpaces.smoothSpatialGradient χ y.1)) =
        θ y.2 * (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart 1 (h y-v y) *
          inner ℝ (PParabolic.Equation.pFlux p (Gh y)-PParabolic.Equation.pFlux p (Gv y))
            (PParabolic.FunctionSpaces.smoothSpatialGradient χ y.1)) := by ring
      _ = θ y.2 * 0 := by rw [hz]
      _ = 0 := by ring
  have hflux :
      (∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart 1 (h y-v y) *
        inner ℝ (PParabolic.Equation.pFlux p (Gh y)-PParabolic.Equation.pFlux p (Gv y))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y) ∂μ) = 0 :=
    integral_eq_zero_of_ae hcutFlux
  have hscalar : 0 ≤
      ∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1 (h y-v y) *
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y ∂μ := by
    have hres' := hres
    rw [hflux] at hres'
    linarith only [hres']
  have htimeDeriv : ∀ y,
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y = χ y.1 * deriv θ y.2 := by
    intro y
    simpa only [η] using
      PParabolic.Equation.Internal.LocalEnergy.Weak.testTimeDerivative_tensorTest hχ1 hθ y
  let f : PParabolic.Space n × ℝ → ℝ := fun y =>
    χ y.1 * PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1 (h y-v y)
  have hfLocal : Integrable f μ :=
    hfi.mono_measure
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono subset_rfl htime)
  have hlocal : 0 ≤ ∫ y, f y * deriv θ y.2 ∂μ := by
    calc
      0 ≤ ∫ y,
          PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1 (h y-v y) *
            PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y ∂μ := hscalar
      _ = ∫ y, f y * deriv θ y.2 ∂μ := by
        apply integral_congr_ae
        filter_upwards with y
        rw [htimeDeriv y]
        dsimp only [f]
        ring
  obtain ⟨L,hL⟩ := hcθ.deriv.exists_bound_of_continuous
    (hθ.continuous_deriv le_rfl)
  have hL' : ∀ t, ‖deriv θ t‖ ≤ L := fun t => by
    simpa only [Real.norm_eq_abs] using hL t
  obtain ⟨_hi,_hFi,hFubini⟩ :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spatial_profile_mul
      D a e f hfLocal (deriv θ) (measurable_deriv θ) L hL'
  have hlocal' : 0 ≤ ∫ t in Ioo a e, F t * deriv θ t := by
    rw [← hFubini]
    exact hlocal
  have hsupport : Function.support (fun t => F t * deriv θ t) ⊆ Ioo a e := by
    intro t ht
    have hd : deriv θ t ≠ 0 := right_ne_zero_of_mul ht
    have hts := support_deriv_subset (Function.mem_support.mpr hd)
    have hh := hsθ' hts
    exact ⟨hh.1, hh.2.trans hde⟩
  have heq₁ : (∫ t in Ioo a e, F t * deriv θ t) = ∫ t, F t * deriv θ t := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    exact Function.notMem_support.mp (fun hm => ht (hsupport hm))
  have heq₂ : (∫ t in Ioo s c, F t * deriv θ t) = ∫ t, F t * deriv θ t := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    exact Function.notMem_support.mp (fun hm => ht (htime (hsupport hm)))
  change 0 ≤ ∫ t in Ioo s c, F t * deriv θ t
  rw [heq₂, ← heq₁]
  exact hlocal'

/-- The original L² deficit trace gives a vanishing
initial cap integral and hence a vanishing normalized bottom collar.-/
theorem tendsto_capped_energy_and_bottom_collar_of_deficit_trace {n : ℕ} (p : PParabolic.Exponent)
    (A D : Set (PParabolic.Space n)) (hA : IsOpen A) (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (hDA : closure D ⊆ A)
    (b s c S : ℝ) (hb : 0 < b) (hsc : s < c) (hcS : c < S)
    (v h : PParabolic.Space n × ℝ → ℝ)
    (hv : PParabolic.IsWeakSupersolution p (PParabolic.spaceTimeCylinder A s S) v)
    (hh : PParabolic.IsWeakSubsolution p (PParabolic.spaceTimeCylinder A s S) h)
    (hv0 : ∀ᵐ y ∂volume.restrict (PParabolic.spaceTimeCylinder A s S), 0 ≤ v y)
    (hhb : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s c, h y ≤ b)
    (htrace : Tendsto (fun t => eLpNorm (fun x => max (b-v (x,t)) 0) 2
      (volume.restrict D)) (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s S) (𝓝 0))
    (χ : PParabolic.Space n → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hcχ : HasCompactSupport χ) (hsχ : tsupport χ ⊆ D)
    (hχ01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) :
    let F : ℝ → ℝ := fun t => ∫ x,
      χ x * PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1
        (h (x,t)-v (x,t)) ∂volume.restrict D
    Tendsto F (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s S) (𝓝 0) ∧
    Tendsto (fun δ : ℝ => δ⁻¹ *
      (∫ t in Ioo s (s+δ), F t ∂volume.restrict (Ioo s c)))
      (𝓝[>] 0) (𝓝 0) := by
  let F : ℝ → ℝ := fun t => ∫ x,
    χ x * PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1
      (h (x,t)-v (x,t)) ∂volume.restrict D
  let deficit : ℝ → ℝ := fun t => ∫ x, max (b-v (x,t)) 0 ∂volume.restrict D
  have hcap := PParabolic.Supersolutions.Internal.LocalEnergy.capped_deficit_energy_integrable_and_le p A D hA hD hDb hDA
    b s c S hb hsc hcS v h hv hh hv0 hhb χ hχ hcχ hsχ hχ01
  rcases hcap with ⟨_, _, _, hFint, hFnonneg, hFle⟩
  have hdeficit : Tendsto deficit
      (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s S) (𝓝 0) := by
    simpa only [deficit] using
      (PParabolic.Equation.Internal.LocalEnergy.Weak.tendsto_integral_deficit_of_initialTrace p A D hA hD hDb
        (subset_closure.trans hDA) b s S (by linarith [hsc, hcS]) v hv htrace)
  have hI : Ioo s c ∈ 𝓝[Ioo s S] s := by
    apply mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    refine ⟨Ioo (s-1) c, Ioo_mem_nhds (by linarith) hsc, ?_⟩
    intro t ht
    exact ⟨ht.2.1, ht.1.2⟩
  have hFle' : ∀ᵐ t ∂volume, t ∈ Ioo s c → F t ≤ deficit t :=
    (ae_restrict_iff' measurableSet_Ioo).mp hFle
  have hupper : ∀ᶠ t in PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s S,
      F t ≤ deficit t := by
    change {t | F t ≤ deficit t} ∈ 𝓝[Ioo s S] s ⊓ ae volume
    refine Filter.eventually_inf.mpr ⟨Ioo s c, hI,
      {t | t ∈ Ioo s c → F t ≤ deficit t}, hFle', ?_⟩
    intro t ht
    exact ht.2 ht.1
  have hnonneg : ∀ᶠ t in PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s S,
      0 ≤ F t := Filter.Eventually.of_forall hFnonneg
  have hFlim : Tendsto F
      (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s S) (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ))
        (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s S) (𝓝 0))
      hdeficit
    · exact hnonneg
    · exact hupper
  have hF0 : ∀ᵐ t ∂volume.restrict (Ioo s c), 0 ≤ F t := by
    filter_upwards with t
    exact hFnonneg t
  have hcollar := PParabolic.Equation.Internal.LocalEnergy.Weak.tendsto_normalized_bottom_collar_of_initialTrace hsc hcS hFint hF0 hFlim
  exact ⟨hFlim, by simpa only [F] using hcollar⟩

/-- A zero inactive-cutoff flux makes the capped
comparison energy vanish, which gives the desired order on the unit plateau.-/
theorem ae_le_on_unit_cutoff_of_deficit_trace {n : ℕ} (p : PParabolic.Exponent)
    (A D : Set (PParabolic.Space n)) (hA : IsOpen A) (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (hDA : closure D ⊆ A)
    (b s c S : ℝ) (hb : 0 < b) (hsc : s < c) (hcS : c < S)
    (v h : PParabolic.Space n × ℝ → ℝ)
    (hv : PParabolic.IsWeakSupersolution p (PParabolic.spaceTimeCylinder A s S) v)
    (hh : PParabolic.IsWeakSubsolution p (PParabolic.spaceTimeCylinder A s S) h)
    (hv0 : ∀ᵐ y ∂volume.restrict (PParabolic.spaceTimeCylinder A s S), 0 ≤ v y)
    (hhb : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s c, h y ≤ b)
    (htrace : Tendsto (fun t => eLpNorm (fun x => max (b-v (x,t)) 0) 2
      (volume.restrict D)) (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s S) (𝓝 0))
    (χ : PParabolic.Space n → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hcχ : HasCompactSupport χ) (hsχ : tsupport χ ⊆ D)
    (hχ01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hcut : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s c,
      PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart 1 (h y-v y) •
        PParabolic.FunctionSpaces.smoothSpatialGradient χ y.1 = 0) :
    ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s c,
      χ y.1 = 1 → h y ≤ v y := by
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s c
  let F : ℝ → ℝ := fun t => ∫ x,
    χ x * PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1 (h (x,t)-v (x,t))
      ∂volume.restrict D
  have hcap := PParabolic.Supersolutions.Internal.LocalEnergy.capped_deficit_energy_integrable_and_le p A D hA hD hDb hDA
    b s c S hb hsc hcS v h hv hh hv0 hhb χ hχ hcχ hsχ hχ01
  rcases hcap with ⟨_hmeas, _hpoint, hfi, hFdata⟩
  rcases hFdata with ⟨hFint, hF0, _hFle⟩
  have hFi : Integrable F (volume.restrict (Ioo s c)) := by
    simpa only [F] using hFint
  have hFnonneg : ∀ t, 0 ≤ F t := by
    simpa only [F] using hF0

  have hcollar := PParabolic.Supersolutions.Internal.LocalEnergy.tendsto_capped_energy_and_bottom_collar_of_deficit_trace p A D hA hD hDb hDA
    b s c S hb hsc hcS v h hv hh hv0 hhb htrace χ hχ hcχ hsχ hχ01
  rcases hcollar with ⟨_hFlimit, hbottom⟩
  have hweak := PParabolic.Supersolutions.Internal.LocalEnergy.integral_capped_energy_mul_deriv_nonneg_of_inactive_cutoff p A D hA hD hDb hDA
    b s c S hb hsc hcS v h hv hh hv0 hhb χ hχ hcχ hsχ hχ01 hcut
  have hterm := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_terminal_energy_of_capped_distribution
    (K := fun _ => 0) (H := fun _ => 0) hsc hFi
    (integrable_zero ℝ ℝ (volume.restrict (Ioo s c)))
    (integrable_zero ℝ ℝ (volume.restrict (Ioo s c))) hFnonneg hbottom
    (fun θ hθ hcθ hsθ hθ01 => by
      simpa only [F, zero_mul, integral_zero, add_zero] using hweak θ hθ hcθ hsθ hθ01)
  have hFle0 : ∀ᵐ t ∂volume.restrict (Ioo s c), F t ≤ 0 := by
    filter_upwards [hterm] with t ht
    simpa only [zero_mul, integral_zero, add_zero] using ht.2.2

  have hf0 : ∀ y, 0 ≤ χ y.1 *
      PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1 (h y-v y) :=
    fun y => mul_nonneg (hχ01 y.1).1
      (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_nonneg zero_le_one _)
  have hmass : (∫ y,
      χ y.1 * PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1 (h y-v y)
        ∂μ) ≤ 0 := by
    change (∫ y,
      χ y.1 * PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1 (h y-v y)
        ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod (volume.restrict (Ioo s c))) ≤ 0
    rw [integral_prod_symm _ hfi]
    exact integral_nonpos_of_ae hFle0
  have hmass0 : (∫ y,
      χ y.1 * PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1 (h y-v y)
        ∂μ) = 0 := le_antisymm hmass (integral_nonneg hf0)
  have hae := (integral_eq_zero_iff_of_nonneg hf0 hfi).mp hmass0
  filter_upwards [hae] with y hy hχy
  change χ y.1 * PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1 (h y-v y) = 0 at hy
  rw [hχy, one_mul] at hy
  by_contra hnot
  have hpos := PParabolic.Supersolutions.Internal.Comparison.cappedPositiveEnergy_pos
    zero_lt_one (show 0 < h y-v y by linarith only [lt_of_not_ge hnot])
  exact hpos.ne' hy

end PParabolic.Supersolutions.Internal.LocalEnergy
