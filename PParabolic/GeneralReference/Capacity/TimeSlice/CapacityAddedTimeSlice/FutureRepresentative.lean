/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.Existence.Evolution.HomogeneousSemigroup
public import PParabolic.GeneralReference.Capacity.TimeSlice.CapacityTimeSlice.ContractionCoherence
import PParabolic.Supersolutions.Continuation.HomogeneousRay
import PParabolic.Equation.Weak.Basic.MeasureAdapters
import PParabolic.FunctionSpaces.TimeDependent.JointRepresentatives
import PParabolic.Regularity.Continuity.HomogeneousRegularity.Regularity
import PParabolic.Dirichlet.Comparison.ContinuousDirichlet.PoissonConstruction
import Mathlib.MeasureTheory.Function.UnifTight
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Proof-specific canonical future representative for capacity added-time-slice pasting. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open MeasureTheory Set Filter
open PParabolic.FunctionSpaces PParabolic.FunctionSpaces.Evolution
open scoped ENNReal Topology

namespace PParabolic.Internal.TierC.CapacityAddedTimeSlice

private theorem future_weak_solution {n : ℕ} (p : PParabolic.Exponent)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (T : ℝ)
    (Vg : PParabolic.Space n × ℝ → ℝ) (Kg : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hloc : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p
      (D.carrier ×ˢ Ioi T) Vg)
    (hcoh : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
      (D.carrier ×ˢ Ioi T) Vg (fun z => Kg z))
    (hfinite : ∀ c, T < c →
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule (D.carrier ×ˢ Ioo T c),
        (∫ z in D.carrier ×ˢ Ioo T c,
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p Vg (fun z => Kg z) φ.val z) = 0) :
    PParabolic.IsWeakSolution p (D.carrier ×ˢ Ioi T) Vg := by
  classical
  refine ⟨hloc, ⟨fun z => Kg z, hcoh, ?_⟩⟩
  intro φ
  let K := tsupport φ.val
  have hK : IsCompact K := φ.property.2.1.isCompact
  have hBdd : BddAbove ((fun z : PParabolic.Space n × ℝ => z.2) '' K) :=
    hK.bddAbove_image continuous_snd.continuousOn
  obtain ⟨B, hB⟩ := hBdd
  let c : ℝ := max B (T + 1) + 1
  have hc : T < c := by
    dsimp [c]
    have hT : T < T + 1 := by linarith
    linarith [le_max_right B (T + 1)]
  have hKAc : K ⊆ D.carrier ×ˢ Ioo T c := by
    intro z hz
    have hzA : z ∈ D.carrier ×ˢ Ioi T := φ.property.2.2 hz
    have hzt : z.2 ≤ B := hB ⟨z, hz, rfl⟩
    refine ⟨hzA.1, hzA.2, ?_⟩
    dsimp [c]
    have hBmax : B ≤ max B (T + 1) := le_max_left _ _
    linarith
  let φc : PParabolic.Analysis.smoothTestSubmodule (D.carrier ×ˢ Ioo T c) :=
    ⟨φ.val, φ.property.1, φ.property.2.1, hKAc⟩
  have hzeroA (z : PParabolic.Space n × ℝ) (hz : z ∉ D.carrier ×ˢ Ioi T) :
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p Vg (fun z => Kg z) φ.val z = 0 :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
      p Vg (fun z => Kg z) φ.val (fun hzφ => hz (φ.property.2.2 hzφ))
  have hzeroAc (z : PParabolic.Space n × ℝ) (hz : z ∉ D.carrier ×ˢ Ioo T c) :
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p Vg (fun z => Kg z) φ.val z = 0 :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
      p Vg (fun z => Kg z) φ.val (fun hzφ => hz (hKAc hzφ))
  calc
    (∫ z in D.carrier ×ˢ Ioi T,
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p Vg (fun z => Kg z) φ.val z) =
        ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p Vg (fun z => Kg z) φ.val z :=
      setIntegral_eq_integral_of_forall_compl_eq_zero hzeroA
    _ = ∫ z in D.carrier ×ˢ Ioo T c,
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p Vg (fun z => Kg z) φ.val z :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hzeroAc).symm
    _ = 0 := hfinite c hc φc

private theorem future_bounded_slice_path_continuous {n : ℕ}
    {D : Set (PParabolic.Space n)} {T a : ℝ} (hD : IsOpen D)
    [IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D)] (ha : 0 ≤ a)
    (f : Set.Ioi T → PParabolic.Space n → ℝ)
    (hf : ∀ t, MemLp (f t) 2 (PParabolic.FunctionSpaces.spatialMeasure D))
    (hbound : ∀ t x, x ∈ D → |f t x| ≤ a)
    (hpoint : ∀ x, x ∈ D → Continuous (fun t : Set.Ioi T => f t x)) :
    Continuous (fun t : Set.Ioi T => (hf t).toLp (f t)) := by
  rw [continuous_iff_continuousAt]
  intro t
  change Tendsto (fun s : Set.Ioi T => (hf s).toLp (f s)) (𝓝 t)
    (𝓝 ((hf t).toLp (f t)))
  rw [Filter.tendsto_iff_seq_tendsto]
  intro u hu
  let F : ℕ → PParabolic.Space n → ℝ := fun k => f (u k) 
  have hFAE (k : ℕ) : AEStronglyMeasurable (F k) (PParabolic.FunctionSpaces.spatialMeasure D) :=
    (hf (u k)).aestronglyMeasurable
  have hboundAE (k : ℕ) : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      |F k x| ≤ a := by
    filter_upwards [ae_restrict_mem hD.measurableSet]
      with x hx
    exact hbound (u k) x hx
  have hUI : UnifIntegrable F 2 (PParabolic.FunctionSpaces.spatialMeasure D) := by
    apply unifIntegrable_of (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by norm_num)
    · exact hFAE
    · intro ε hε
      let C : NNReal := Real.toNNReal a + 1
      refine ⟨C, ?_⟩
      intro k
      have htail : ({x | C ≤ ‖F k x‖₊}.indicator (F k)) =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure D] fun _ => (0 : ℝ) := by
        filter_upwards [hboundAE k] with x hx
        by_cases hC : C ≤ ‖F k x‖₊
        · have hnorm : ‖F k x‖₊ ≤ Real.toNNReal a := by
            rw [← NNReal.coe_le_coe, Real.coe_toNNReal a ha, coe_nnnorm, Real.norm_eq_abs]
            exact hx
          have hC' : Real.toNNReal a + 1 ≤ Real.toNNReal a := hC.trans hnorm
          exact False.elim (not_le_of_gt (lt_add_of_pos_right _ zero_lt_one) hC')
        · simp [Set.indicator, hC]
      rw [eLpNorm_congr_ae htail]
      simp
  have hTight : UnifTight F 2 (PParabolic.FunctionSpaces.spatialMeasure D) := by
    intro ε hε
    refine ⟨univ, measure_ne_top _ _, ?_⟩
    intro k
    simp
  have hpointAE : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      Tendsto (fun k => F k x) atTop (𝓝 (f t x)) := by
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    exact (hpoint x hx).continuousAt.tendsto.comp hu
  have hnorm := MeasureTheory.tendsto_Lp_of_tendsto_ae
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    hFAE (hf t) hUI hTight hpointAE
  exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' F (fun k => hf (u k)) (f t) (hf t)).2 hnorm

/-- One continuous homogeneous representative of the fixed raised ray agrees with
the raw future profile at every positive time.,

-/
theorem canonical_glue_future_representative {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : PParabolic.IsWienerExponent n p)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (T a : ℝ) (ha : 0 ≤ a)
    (g : PParabolic.FunctionSpaces.ValueLp D.carrier)
    (Vg : PParabolic.Space n × ℝ → ℝ)
    (Kg : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hloc : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p
      (D.carrier ×ˢ Ioi T) Vg)
    (hcoh : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
      (D.carrier ×ˢ Ioi T) Vg Kg)
    (hbound : ∀ᵐ z ∂volume.restrict (D.carrier ×ˢ Ioi T),
      0 ≤ Vg z ∧ Vg z ≤ a)
    (hfinite : ∀ c (hc : T < c),
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure T c,
        (fun x => Vg (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D.carrier]
          (PParabolic.Equation.Evolution.homogeneousPath hn p hp D T g c hc).interior t) ∧
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule (D.carrier ×ˢ Ioo T c),
        (∫ z in D.carrier ×ˢ Ioo T c,
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p Vg Kg φ.val z) = 0) :
    ∃ q : PParabolic.Space n × ℝ → ℝ,
      PParabolic.IsPParabolic p (D.carrier ×ˢ Ioi T) q ∧
      q =ᵐ[volume.restrict (D.carrier ×ˢ Ioi T)] Vg ∧
      (∀ z ∈ D.carrier ×ˢ Ioi T, 0 ≤ q z ∧ q z ≤ a) ∧
      ∀ (t : ℝ) (ht : T < t),
        (fun x => q (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D.carrier]
          PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T
            ⟨t - T, sub_nonneg.mpr ht.le⟩ g := by
  classical
  let A : Set (PParabolic.Space n × ℝ) := D.carrier ×ˢ Ioi T
  have hAopen : IsOpen A := D.geometry.1.prod isOpen_Ioi
  have hfiniteEq : ∀ c (hc : T < c),
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule (D.carrier ×ˢ Ioo T c),
        (∫ z in D.carrier ×ˢ Ioo T c,
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p Vg Kg φ.val z) = 0 :=
    fun c hc => (hfinite c hc).2
  have hweak : PParabolic.IsWeakSolution p A Vg :=
    future_weak_solution p D T Vg Kg hloc hcoh (fun c hc => hfiniteEq c hc)
  have hboundAbs : ∀ᵐ z ∂volume.restrict A, |Vg z| ≤ a := by
    filter_upwards [hbound] with z hz
    exact abs_le.mpr ⟨by linarith [hz.1], hz.2⟩
  have hpRange :
      ((2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val) :=
    (PParabolic.isWienerExponent_iff n p).mp hp
  obtain ⟨q, hqAE, hqP⟩ :=
    (PParabolic.Regularity.Internal.Legacy.LocalEnergy.Weak.bounded_homogeneous_regularity
      hn p hpRange).1 A hAopen Vg hweak a ha hboundAbs
  have hqBoundAE : ∀ᵐ z ∂volume.restrict A, 0 ≤ q z ∧ q z ≤ a := by
    filter_upwards [hqAE, hbound] with z hqz hz
    rw [hqz]
    exact hz
  have hqlo : ∀ z ∈ A, 0 ≤ q z :=
    PParabolic.Dirichlet.Internal.Comparison.continuous_ae_order_on_open_spacetime A hAopen (fun _ => 0) q continuousOn_const hqP.1
      (hqBoundAE.mono fun _ hz => hz.1)
  have hqhi : ∀ z ∈ A, q z ≤ a :=
    PParabolic.Dirichlet.Internal.Comparison.continuous_ae_order_on_open_spacetime A hAopen q (fun _ => a) hqP.1 continuousOn_const
      (hqBoundAE.mono fun _ hz => hz.2)
  have hqBound : ∀ z ∈ A, 0 ≤ q z ∧ q z ≤ a := fun z hz => ⟨hqlo z hz, hqhi z hz⟩
  have : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D.carrier) :=
    isFiniteMeasure_restrict.mpr D.geometry.2.2.1.measure_lt_top.ne
  let f : Set.Ioi T → PParabolic.Space n → ℝ := fun t x => q (x,t.val)
  have hf : ∀ t, MemLp (f t) 2 (PParabolic.FunctionSpaces.spatialMeasure D.carrier) := by
    intro t
    have hslice : ContinuousOn (fun x => q (x,t.val)) D.carrier := by
      exact hqP.1.comp (continuousOn_id.prodMk continuousOn_const)
        (fun x hx => ⟨hx, t.property⟩)
    have hmeas : AEStronglyMeasurable (f t) (PParabolic.FunctionSpaces.spatialMeasure D.carrier) := by
      exact hslice.aestronglyMeasurable D.geometry.1.measurableSet
    apply MemLp.of_bound hmeas a
    filter_upwards [ae_restrict_mem D.geometry.1.measurableSet] with x hx
    exact abs_le.mpr ⟨by linarith [(hqBound (x,t.val) ⟨hx,t.property⟩).1],
      (hqBound (x,t.val) ⟨hx,t.property⟩).2⟩
  have hboundf : ∀ t x, x ∈ D.carrier → |f t x| ≤ a := by
    intro t x hx
    exact abs_le.mpr ⟨by linarith [(hqBound (x,t.val) ⟨hx,t.property⟩).1],
      (hqBound (x,t.val) ⟨hx,t.property⟩).2⟩
  have hpoint : ∀ x, x ∈ D.carrier → Continuous (fun t : Set.Ioi T => f t x) := by
    intro x hx
    let ψ : Set.Ioi T → A := fun t => ⟨(x,t.val), ⟨hx,t.property⟩⟩
    have hψ : Continuous ψ := by
      apply (continuous_const.prodMk continuous_subtype_val).subtype_mk
    have hqRestrict : Continuous (A.domRestrict q) :=
      (continuousOn_iff_continuous_domRestrict).mp hqP.1
    change Continuous (fun t => (A.domRestrict q) (ψ t))
    exact hqRestrict.comp hψ
  let qLp : Set.Ioi T → PParabolic.FunctionSpaces.ValueLp D.carrier :=
    fun t => (hf t).toLp (f t)
  have hqLpCont : Continuous qLp :=
    future_bounded_slice_path_continuous D.geometry.1 ha f hf hboundf hpoint
  obtain ⟨V, _hVinit, hVcont, hVsem, hVfinite⟩ :=
    PParabolic.Supersolutions.Internal.Continuation.exists_homogeneous_ray_path hn p hp D T g
  refine ⟨q, hqP, hqAE, hqBound, ?_⟩
  intro t ht
  let c : ℝ := t + 1
  let s : ℝ := (T + t) / 2
  have hTc : T < c := by dsimp [c]; linarith
  have hTs : T < s := by dsimp [s]; linarith
  have hst : s < t := by dsimp [s]; linarith
  have htc : t < c := by dsimp [c]; linarith
  have hsc : s < c := hst.trans htc
  obtain ⟨_z, _d, _U, _G, _hw, _hrep, _henergy, hpath⟩ := hVfinite c hTc
  have hqAEc : q =ᵐ[volume.restrict (D.carrier ×ˢ Ioo T c)] Vg := by
    have hAcA : D.carrier ×ˢ Ioo T c ⊆ A := by
      intro z hz
      exact ⟨hz.1, (Set.mem_Ioo.mp hz.2).1⟩
    have hrestrict := ae_mono (Measure.restrict_mono hAcA le_rfl) hqAE
    change ∀ᵐ z ∂volume.restrict (D.carrier ×ˢ Ioo T c), q z = Vg z at hrestrict
    exact hrestrict
  have hCM : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier T c =
      volume.restrict (D.carrier ×ˢ Ioo T c) := by
    change (volume.restrict D.carrier).prod (volume.restrict (Ioo T c)) = _
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hqSpaceTime :
      ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier T c,
        q (y.1,y.2.val) = Vg (y.1,y.2.val) := by
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff
      (D := D.carrier) (b := T) (T := c)
      (P := fun z => q z = Vg z)).mpr
    rw [hCM]
    exact hqAEc
  have hqSections :=
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_spatial_sections hqSpaceTime
  have hclass : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure T c,
      qLp ⟨τ.val, τ.property.1⟩ =
        V ⟨τ.val, le_of_lt τ.property.1⟩ := by
    filter_upwards [hqSections, (hfinite c hTc).1] with τ hqτ hsecτ
    have hqRaw : qLp ⟨τ.val, τ.property.1⟩ =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x => q (x,τ.val) :=
      (hf ⟨τ.val, τ.property.1⟩).coeFn_toLp
    have hrawPath : (fun x => q (x,τ.val)) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D.carrier]
        (PParabolic.Equation.Evolution.homogeneousPath hn p hp D T g c hTc).interior τ := by
      filter_upwards [hqτ, hsecτ] with x hq hsec
      exact hq.trans hsec
    have hclassPath : qLp ⟨τ.val, τ.property.1⟩ =
        (PParabolic.Equation.Evolution.homogeneousPath hn p hp D T g c hTc).interior τ := by
      apply Lp.ext
      filter_upwards [hqRaw, hrawPath] with x hq hpathx
      exact hq.trans hpathx
    calc
      qLp ⟨τ.val, τ.property.1⟩ =
          (PParabolic.Equation.Evolution.homogeneousPath hn p hp D T g c hTc).interior τ := hclassPath
      _ = V ⟨τ.val, le_of_lt τ.property.1⟩ := (hpath τ).symm
  let qReal : ℝ → PParabolic.FunctionSpaces.ValueLp D.carrier := fun r =>
    if h : T < r then qLp ⟨r,h⟩ else 0
  let vReal : ℝ → PParabolic.FunctionSpaces.ValueLp D.carrier := fun r =>
    if h : T ≤ r then V ⟨r,h⟩ else 0
  have hreal : ∀ᵐ r ∂volume.restrict (Ioo T c), qReal r = vReal r := by
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff
      (b := T) (T := c) (P := fun r => qReal r = vReal r)).mp
    filter_upwards [hclass] with τ hτ
    have hτT : T < τ.val := τ.property.1
    have hτTl : T ≤ τ.val := hτT.le
    simpa [qReal, vReal, hτT, hτTl] using hτ
  have hrealSC : ∀ᵐ r ∂volume.restrict (Ioo s c), qReal r = vReal r :=
    ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_left hTs.le) le_rfl) hreal
  have hclassSC : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure s c,
      qReal τ.val = vReal τ.val :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff
      (b := s) (T := c) (P := fun r => qReal r = vReal r)).mpr hrealSC
  have hqpathCont : Continuous (fun u : PParabolic.FunctionSpaces.Evolution.ClosedTime s c =>
      qLp ⟨u.val, lt_of_lt_of_le hTs u.property.1⟩) := by
    apply hqLpCont.comp
    exact continuous_subtype_val.subtype_mk
      (fun u => lt_of_lt_of_le hTs u.property.1)
  have hvpathCont : Continuous (fun u : PParabolic.FunctionSpaces.Evolution.ClosedTime s c =>
      V ⟨u.val, le_trans hTs.le u.property.1⟩) := by
    apply hVcont.comp
    exact continuous_subtype_val.subtype_mk
      (fun u => le_trans hTs.le u.property.1)
  let qpath : PParabolic.FunctionSpaces.Evolution.HPath D.carrier s c :=
    ⟨fun u => qLp ⟨u.val, lt_of_lt_of_le hTs u.property.1⟩, hqpathCont⟩
  let vpath : PParabolic.FunctionSpaces.Evolution.HPath D.carrier s c :=
    ⟨fun u => V ⟨u.val, le_trans hTs.le u.property.1⟩, hvpathCont⟩
  have hpathsAE :
      (fun u : PParabolic.FunctionSpaces.Evolution.Time s c =>
        qpath (PParabolic.FunctionSpaces.Evolution.Time.toClosed u)) =ᵐ[
          PParabolic.FunctionSpaces.Evolution.timeMeasure s c]
      (fun u => vpath (PParabolic.FunctionSpaces.Evolution.Time.toClosed u)) := by
    filter_upwards [hclassSC] with u hu
    have huT : T < u.val := lt_trans hTs u.property.1
    have huTl : T ≤ u.val := huT.le
    have hq : qReal u.val = qLp ⟨u.val, huT⟩ := by simp [qReal, huT]
    have hv : vReal u.val = V ⟨u.val, huTl⟩ := by simp [vReal, huTl]
    rw [hq, hv] at hu
    simpa [qpath, vpath, PParabolic.FunctionSpaces.Evolution.Time.toClosed] using hu
  have hpathsEq :=
    PParabolic.FunctionSpaces.Internal.Evolution.closedTime_path_eq_of_ae_eq
      hsc qpath vpath hpathsAE
  have htarget := congrArg (fun w : PParabolic.FunctionSpaces.Evolution.HPath D.carrier s c =>
      w ⟨t, le_of_lt hst, htc.le⟩) hpathsEq
  have hqLpV : qLp ⟨t,ht⟩ = V ⟨t,ht.le⟩ := by
    simpa [qpath, vpath] using htarget
  have hVsemT : V ⟨t,ht.le⟩ =
      PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T
        ⟨t - T, sub_nonneg.mpr ht.le⟩ g := by
    simpa using hVsem ⟨t,ht.le⟩
  filter_upwards [(hf ⟨t,ht⟩).coeFn_toLp] with x hcoe
  calc
    q (x,t) = qLp ⟨t,ht⟩ x := hcoe.symm
    _ = PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T
        ⟨t - T, sub_nonneg.mpr ht.le⟩ g x := by
      rw [hqLpV, hVsemT]

end PParabolic.Internal.TierC.CapacityAddedTimeSlice
