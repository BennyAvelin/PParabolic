/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.Continuation
public import PParabolic.Equation.Weak.LocalSobolevCoherence
public import PParabolic.Equation.Operator.Euler.FluxPairing
public import PParabolic.Equation.Weak.Renormalized.SpatialDistribution
import PParabolic.GeneralReference.Geometry.CompactInteriorCutoff
import PParabolic.FunctionSpaces.Sobolev.Truncation.Localization
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Topology.Order.Compact

/-! # Obstacle energy local data

This module packages supplied obstacle solution data and constructs the
localized profiles and gradients used in the local energy argument.
-/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
-- The local profile-to-cutoff proof performs several nested AE transports.
set_option maxHeartbeats 400000

noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff

namespace PParabolic.GeneralReference

/-- The fixed source data used by the local core
construction. It records only the supplied bounded weak solution, coherent
spatial gradient, initial zero strip, and time-uniform truncation collar. -/
structure ObstacleEnergyData {n : ℕ} (p : Exponent) (D : GeneralReference.ReferenceDomain n)
    (b a : ℝ) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) : Prop where
  nonneg : 0 ≤ a
  weak : IsWeakSupersolution p (GeneralReference.continuation D b) u
  bound : ∀ z ∈ GeneralReference.continuation D b, 0 ≤ u z ∧ u z ≤ a
  gradient : Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
    (GeneralReference.continuation D b) u G
  initial : ∃ d : ℝ, 0 < d ∧
    ∀ x ∈ D.carrier, ∀ t ∈ Ioo b (b + d), u (x, t) = 0
  collar : ∀ η : ℝ, 0 < η → ∃ N : Set (Space n),
    IsOpen N ∧ frontier D.carrier ⊆ N ∧
      ∀ x ∈ D.carrier, x ∈ N → ∀ t, b < t → u (x, t) ≤ η

/-- All localized value, physical-gradient, flux, and
support witnesses needed by the subsequent capped-test construction. -/
structure ObstacleEnergyCore {n : ℕ} (p : Exponent) (D : GeneralReference.ReferenceDomain n)
    (b R a ε : ℝ) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) where
  f : Space n × ℝ → ℝ
  H : Space n × ℝ → HilbertVec n
  F : Space n × ℝ → HilbertVec n
  A : Set (Space n × ℝ)
  B : Set (Space n × ℝ)
  compactA : IsCompact A
  openB : IsOpen B
  compactB : IsCompact (closure B)
  AB : A ⊆ B
  BU : closure B ⊆ GeneralReference.continuation D b
  compactf : HasCompactSupport f
  f2 : MemLp f 2 volume
  Hp : MemLp H p.q volume
  Fdual : MemLp F p.dual.q volume
  spatial : Equation.Internal.LocalEnergy.Weak.Density.HasSpatialDistributionGradient f H
  sections : ∀ᵐ t ∂(volume : Measure ℝ), FunctionSpaces.HasWeakGradientOn univ
    (fun x => f (x, t)) (fun x i => H (x, t) i)
  range : ∀ z, 0 ≤ f z ∧ f z ≤ a
  past : ∀ z, z.2 ≤ b → f z = 0
  outside : ∀ z, z.1 ∉ D.carrier → f z = 0
  agreement : EqOn f u B ∧ EqOn H G B ∧
    EqOn F (fun z => Equation.pFlux p (G z)) B
  high : ∀ z, z.2 ∈ Icc b (R + 1) → ε / 2 < f z → z ∈ A
  truncation : ∀ z ∈ D.carrier ×ˢ Ioo b R,
    max (f z - ε) 0 = max (u z - ε) 0
  active : ∀ z ∈ D.carrier ×ˢ Ioo b R, ε < u z →
    f z = u z ∧ H z = G z ∧ F z = Equation.pFlux p (G z)
  integrableDissipation : Integrable (fun z =>
    if ε < u z then ‖G z‖ ^ p.val else 0)
    (volume.restrict (D.carrier ×ˢ Ioo b R))

private theorem memLp_bounded_compact {n : ℕ} (q : ℝ≥0∞)
    {f : Space n × ℝ → ℝ} {K : Set (Space n × ℝ)} (hK : IsCompact K)
    (hsupp : Function.support f ⊆ K) (hf : AEStronglyMeasurable f volume)
    (M : ℝ) (hM : ∀ z, ‖f z‖ ≤ M) : MemLp f q volume := by
  let : IsFiniteMeasure (volume.restrict K) :=
    isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  have hfr : MemLp f q (volume.restrict K) :=
    MemLp.of_bound hf.restrict M (Eventually.of_forall hM)
  have hi := (memLp_indicator_iff_restrict hK.measurableSet).2 hfr
  apply hi.ae_eq
  filter_upwards with z
  by_cases hz : z ∈ K
  · exact Set.indicator_of_mem hz f
  · rw [Set.indicator_of_notMem hz]
    exact (Function.notMem_support.mp (fun h => hz (hsupp h))).symm

private theorem time_cutoff {b d R : ℝ} (hd : 0 < d) :
    ∃ ζ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ζ ∧ HasCompactSupport ζ ∧
      tsupport ζ ⊆ Ioo (b + d / 4) (R + 3) ∧
      (∀ t, 0 ≤ ζ t ∧ ζ t ≤ 1) ∧
      ∀ t ∈ Icc (b + d / 2) (R + 2), ζ t = 1 := by
  have hKopen : Icc (b + d / 2) (R + 2) ⊆ Ioo (b + d / 4) (R + 3) := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨ζ, hζ, hcζ, hsζ, hζ01, hζone⟩ :=
    Analysis.Internal.exists_smooth_compact_cutoff isCompact_Icc isOpen_Ioo hKopen
  refine ⟨ζ, hζ, hcζ, hsζ, ?_, ?_⟩
  · intro t
    exact ⟨(hζ01 t).1, (hζ01 t).2⟩
  · intro t ht
    exact hζone.self_of_nhdsSet t ht

/-- Construct the complete qualitative local energy
core from one buffered interior cylinder and the supplied source data. -/
theorem obstacle_energy_local_core
    {n : ℕ} (p : Exponent) (D : GeneralReference.ReferenceDomain n)
    (b a : ℝ) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (hdata : ObstacleEnergyData p D b a u G) (R ε : ℝ) (hbR : b < R) (hε : 0 < ε) :
    Nonempty (ObstacleEnergyCore p D b R a ε u G) := by
  classical
  obtain ⟨X, V, η, hXcompact, hVopen, hXV, hVcompact, hVclosureD,
    hηsmooth, hηcompact, hηsupport, hη01, hηone, hsmall⟩ :=
      exists_compact_interior_cutoff_of_uniform_collar D b u hdata.collar ε hε
  obtain ⟨dRaw, hdRaw, hinitialRaw⟩ := hdata.initial
  have hRb : 0 < R - b := sub_pos.mpr hbR
  let d : ℝ := min dRaw (R - b) / 2
  have hd : 0 < d := by
    dsimp [d]
    exact half_pos (lt_min hdRaw hRb)
  have hdle : d ≤ dRaw := by
    dsimp [d]
    nlinarith [min_le_left dRaw (R - b)]
  have hinitial : ∀ x ∈ D.carrier, ∀ t ∈ Ioo b (b + d), u (x, t) = 0 := by
    intro x hx t ht
    exact hinitialRaw x hx t ⟨ht.1, ht.2.trans_le (by linarith)⟩
  obtain ⟨ζ, hζsmooth, hζcompact, hζsupport, hζ01, hζone⟩ :=
    time_cutoff (b := b) (R := R) hd
  obtain ⟨O, hOopen, hηO, hOsubset, hOcompact⟩ :=
    exists_open_between_and_isCompact_closure hηcompact D.geometry.1 hηsupport
  let s : ℝ := b + d / 8
  let T₀ : ℝ := R + 4
  have hs : b < s := by dsimp [s]; linarith
  have hdb : d < R - b := by
    dsimp [d]
    nlinarith [min_le_right dRaw (R - b)]
  have hsT₀ : s < T₀ := by dsimp [s, T₀]; linarith
  let Q : Set (Space n × ℝ) := spaceTimeCylinder O s T₀
  have hQeq : closure Q = closure O ×ˢ Icc s T₀ := by
    change closure (spaceTimeCylinder O s T₀) = closure O ×ˢ Icc s T₀
    rw [spaceTimeCylinder, closure_prod_eq, closure_Ioo hsT₀.ne]
  have hQcompact : IsCompact (closure Q) := by
    rw [hQeq]
    exact hOcompact.prod isCompact_Icc
  have hQU : closure Q ⊆ GeneralReference.continuation D b := by
    rw [hQeq]
    intro z hz
    exact ⟨hOsubset hz.1, lt_of_lt_of_le hs hz.2.1⟩
  have hQopen : IsOpen Q := by
    change IsOpen (spaceTimeCylinder O s T₀)
    rw [spaceTimeCylinder]
    exact hOopen.prod isOpen_Ioo
  have henergy : Equation.LocalEnergy.Weak.HasEnergyOn p O s T₀ u G :=
    hdata.gradient.2 O hOopen s T₀ hsT₀ hQcompact hQU
  let ζfun : Space n × ℝ → ℝ := fun z => ζ z.2
  let c : Space n × ℝ → ℝ := fun z => η z.1 * ζ z.2
  let Kc : Set (Space n × ℝ) := tsupport η ×ˢ tsupport ζ
  have hKc : IsCompact Kc := hηcompact.prod hζcompact
  have hKcsubsetQ : Kc ⊆ Q := by
    change tsupport η ×ˢ tsupport ζ ⊆ spaceTimeCylinder O s T₀
    rintro z ⟨hx, ht⟩
    change z.1 ∈ O ∧ z.2 ∈ Ioo s T₀
    exact ⟨hηO hx, ⟨by dsimp [s]; linarith [(hζsupport ht).1],
      by dsimp [T₀]; linarith [(hζsupport ht).2]⟩⟩
  have hccont : Continuous c := hηsmooth.continuous.comp continuous_fst |>.mul
    (hζsmooth.continuous.comp continuous_snd)
  have hcsuppC : Function.support c ⊆ Kc := by
    have hsup : Function.support c ⊆ tsupport η ×ˢ tsupport ζ := by
      intro z hz
      simp only [Function.mem_support] at hz
      exact ⟨subset_closure (by simpa [c] using (mul_ne_zero_iff.mp hz).1),
        subset_closure (by simpa [c] using (mul_ne_zero_iff.mp hz).2)⟩
    exact hsup
  have hck : HasCompactSupport c :=
    hKc.of_isClosed_subset isClosed_closure (closure_minimal hcsuppC hKc.isClosed)
  have hcsupp : tsupport c ⊆ Q := by
    exact (closure_minimal hcsuppC hKc.isClosed).trans hKcsubsetQ
  let f : Space n × ℝ → ℝ := fun z => c z * Q.indicator u z
  let H : Space n × ℝ → HilbertVec n := fun z => HilbertVec.ofVec (fun i =>
    (ζ z.2 * fderiv ℝ η z.1 (FunctionSpaces.Internal.basisVec i)) * Q.indicator u z +
      (ζ z.2 * η z.1) * (Q.indicator G z).ofLp i)
  let F : Space n × ℝ → HilbertVec n := fun z =>
    c z • Equation.pFlux p (Q.indicator G z)
  have hQmeas : MeasurableSet Q := hQopen.measurableSet
  have hmeasure : Equation.LocalEnergy.Weak.cylinderMeasure O s T₀ =
      (volume : Measure (Space n × ℝ)).restrict Q := by
    rw [Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
    rfl
  have huQ : MemLp (Q.indicator u) p.q volume := by
    rw [memLp_indicator_iff_restrict hQmeas]
    simpa only [hmeasure] using henergy.value_memLp
  have hGQ : MemLp (Q.indicator G) p.q volume := by
    rw [memLp_indicator_iff_restrict hQmeas]
    simpa only [hmeasure] using henergy.gradient_memLp
  have hpfluxQ : MemLp (fun z => Equation.pFlux p (Q.indicator G z)) p.dual.q volume :=
    Equation.Internal.memLp_pFlux p hGQ
  have hQuMeas : AEStronglyMeasurable (Q.indicator u) volume := huQ.1
  have hQGMeas : AEStronglyMeasurable (Q.indicator G) volume := hGQ.1
  have hUcont : AEStronglyMeasurable (fun z : Space n × ℝ => ζ z.2) volume :=
    (hζsmooth.continuous.comp continuous_snd).aestronglyMeasurable
  have hηcont : AEStronglyMeasurable (fun z : Space n × ℝ => η z.1) volume :=
    (hηsmooth.continuous.comp continuous_fst).aestronglyMeasurable
  have hηtop : MemLp (fun z : Space n × ℝ => η z.1) ∞ volume :=
    memLp_top_of_bound hηcont 1 (Eventually.of_forall fun z : Space n × ℝ => by
      have hz := hη01 z.1
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩)
  have hζtop : MemLp (fun z : Space n × ℝ => ζ z.2) ∞ volume :=
    memLp_top_of_bound hUcont 1 (Eventually.of_forall fun z : Space n × ℝ => by
      have hz := hζ01 z.2
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩)
  have hctop : MemLp c ∞ volume := by
    change MemLp ((fun z : Space n × ℝ => η z.1) *
      (fun z : Space n × ℝ => ζ z.2)) ∞ volume
    exact hζtop.mul' (p := ∞) (q := ∞) (r := ∞) hηtop
  have hfmeas : AEStronglyMeasurable f volume :=
    (hctop.aestronglyMeasurable.mul hQuMeas)
  have hfbound : ∀ z, ‖f z‖ ≤ a := by
    intro z
    by_cases hz : z ∈ Q
    · have hzU : z ∈ GeneralReference.continuation D b := hQU (subset_closure hz)
      have hu := hdata.bound z hzU
      have hc0 : 0 ≤ c z := mul_nonneg (hη01 z.1).1 (hζ01 z.2).1
      have hc1 : c z ≤ 1 := by
        nlinarith [hη01 z.1, hζ01 z.2]
      change ‖c z * Q.indicator u z‖ ≤ a
      rw [Set.indicator_of_mem hz, Real.norm_eq_abs]
      rw [abs_of_nonneg (mul_nonneg hc0 hu.1)]
      nlinarith [mul_le_mul_of_nonneg_left hu.2 hc0]
    · simp [f, hz, hdata.nonneg]
  have hfsupp : Function.support f ⊆ Kc := by
    intro z hz
    have hz' : c z ≠ 0 := by
      intro hzero
      exact hz (by simp [f, hzero])
    exact ⟨subset_closure (by
      have hne := (mul_ne_zero_iff.mp hz').1
      simpa using hne), subset_closure (by
      have hne := (mul_ne_zero_iff.mp hz').2
      simpa using hne)⟩
  have hfcompact : HasCompactSupport f :=
    hKc.of_isClosed_subset isClosed_closure (closure_minimal hfsupp hKc.isClosed)
  have hf2 : MemLp f 2 volume :=
    memLp_bounded_compact 2 hKc hfsupp hfmeas a hfbound
  have hderivηcont (i : Fin n) : Continuous (fun z : Space n × ℝ =>
      fderiv ℝ η z.1 (FunctionSpaces.Internal.basisVec i)) :=
    (hηsmooth.continuous_fderiv (by norm_num)).clm_apply continuous_const |>.comp continuous_fst
  have hderivηbound (i : Fin n) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Space n,
      ‖fderiv ℝ η z (FunctionSpaces.Internal.basisVec i)‖ ≤ C := by
    let g : Space n → ℝ := fun x => ‖fderiv ℝ η x (FunctionSpaces.Internal.basisVec i)‖
    have hgcont : Continuous g :=
      (hηsmooth.continuous_fderiv (by norm_num)).clm_apply continuous_const |>.norm
    have hgc : HasCompactSupport g :=
      (hηcompact.fderiv_apply (𝕜 := ℝ) (FunctionSpaces.Internal.basisVec i)).norm
    obtain ⟨C, hC⟩ := hgcont.bddAbove_range_of_hasCompactSupport hgc
    have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hC (Set.mem_range_self (0 : Space n)))
    refine ⟨C, hC0, ?_⟩
    intro z
    exact hC (Set.mem_range_self z)
  have hderivTop (i : Fin n) : MemLp
      (fun z : Space n × ℝ => fderiv ℝ η z.1 (FunctionSpaces.Internal.basisVec i)) ∞ volume := by
    obtain ⟨C, hC0, hC⟩ := hderivηbound i
    exact memLp_top_of_bound (hderivηcont i).aestronglyMeasurable C
      (Eventually.of_forall fun z => hC z.1)
  have hgradTerm (i : Fin n) : MemLp
      (fun z : Space n × ℝ => (ζ z.2 * fderiv ℝ η z.1
        (FunctionSpaces.Internal.basisVec i)) * Q.indicator u z) p.q volume := by
    have hcoef : MemLp (fun z : Space n × ℝ => ζ z.2 * fderiv ℝ η z.1
        (FunctionSpaces.Internal.basisVec i)) ∞ volume := by
      exact hderivTop i |>.mul' (p := ∞) (q := ∞) (r := ∞) hζtop
    exact huQ.mul' (p := ∞) (q := p.q) (r := p.q) hcoef
  have hvalueTerm (i : Fin n) : MemLp
      (fun z : Space n × ℝ => (ζ z.2 * η z.1) * (Q.indicator G z).ofLp i) p.q volume := by
    have hcoef : MemLp (fun z : Space n × ℝ => ζ z.2 * η z.1) ∞ volume := by
      exact hηtop |>.mul' (p := ∞) (q := ∞) (r := ∞) hζtop
    exact (hGQ.eval_piLp i).mul' (p := ∞) (q := p.q) (r := p.q) hcoef
  have hHlp : MemLp H p.q volume := by
    apply MemLp.of_eval_piLp
    intro i
    have h1 := hgradTerm i
    have h2 := hvalueTerm i
    exact h1.add h2
  have hFlp : MemLp F p.dual.q volume := by
    change MemLp (fun z => c z • Equation.pFlux p (Q.indicator G z)) p.dual.q volume
    exact hpfluxQ.smul (p := ∞) (q := p.dual.q) (r := p.dual.q) hctop
  have hObounded : Bornology.IsBounded O := hOcompact.isBounded.subset subset_closure
  obtain ⟨profile, hprofileLp, hprofile⟩ :=
    Equation.LocalEnergy.Weak.HasEnergyOn.Internal.exists_profile hOopen hObounded henergy
  have hprofileGlobal : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Ioo s T₀ →
      ((profile t).val.fst : Space n → ℝ) =ᵐ[volume.restrict O]
        (fun x => u (x, t)) ∧
      ((profile t).val.snd : Space n → HilbertVec n) =ᵐ[volume.restrict O]
        (fun x => G (x, t)) := by
    exact (ae_restrict_iff' measurableSet_Ioo).mp hprofile
  let w : ℝ → FunctionSpaces.W1pFunction O p.q := fun t =>
    FunctionSpaces.Internal.Replacement.Order.classWitness (profile t)
  have hsections : ∀ᵐ t ∂(volume : Measure ℝ),
      FunctionSpaces.HasWeakGradientOn (univ : Set (Space n))
      (fun x => f (x, t)) (fun x i => H (x, t) i) := by
    have hζoutside : ∀ t, t ∉ Ioo s T₀ → ζ t = 0 := by
      intro t ht
      by_contra hne
      have hts : t ∈ tsupport ζ := subset_closure (Function.mem_support.mpr hne)
      have hi := hζsupport hts
      simp only [mem_Ioo] at ht hi
      rcases hi with ⟨hi₁, hi₂⟩
      by_cases hlow : s < t
      · have hup : T₀ ≤ t := by
          by_contra hnot
          exact ht ⟨hlow, lt_of_not_ge hnot⟩
        dsimp [s, T₀] at *
        linarith
      · have hup : t ≤ s := le_of_not_gt hlow
        dsimp [s, T₀] at *
        linarith
    have hzero : FunctionSpaces.HasWeakGradientOn (univ : Set (Space n))
        (fun _ : Space n => (0 : ℝ)) (fun _ : Space n => fun _ : Fin n => (0 : ℝ)) := by
      intro i φ hφ hcφ hsφ
      simp
    filter_upwards [hprofileGlobal] with t htprofile
    by_cases ht : t ∈ Ioo s T₀
    · have hprof := htprofile ht
      let v := FunctionSpaces.Internal.Replacement.Order.cutoffW1p p hOopen (w t)
        hηsmooth hηcompact hηO
      have hweakV : FunctionSpaces.HasWeakGradientOn univ
          (fun x => ζ t * v.toFun x) (fun x i => ζ t * v.grad x i) := by
        simpa only [smul_eq_mul] using
          FunctionSpaces.Internal.weakGradient_smul (ζ t) v.hasWeakGradient
      have hηzero : ∀ x, x ∉ O → η x = 0 := by
        intro x hx
        apply image_eq_zero_of_notMem_tsupport
        intro hm
        exact hx (hηO hm)
      have hηderivzero : ∀ x i, x ∉ O →
          fderiv ℝ η x (FunctionSpaces.Internal.basisVec i) = 0 := by
        intro x i hx
        have hxη : x ∉ tsupport η := fun hm => hx (hηO hm)
        have hηloc : η =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
          filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hxη] with y hy
          exact image_eq_zero_of_notMem_tsupport hy
        have hderiv : fderiv ℝ η x = fderiv ℝ (fun _ : Space n => (0 : ℝ)) x :=
          hηloc.fderiv_eq
        rw [hderiv]
        simp
      have hprofValue := (ae_restrict_iff' hOopen.measurableSet).mp hprof.1
      have hprofGrad := (ae_restrict_iff' hOopen.measurableSet).mp hprof.2
      have hvalue : (fun x => f (x, t)) =ᵐ[volume] (fun x => ζ t * v.toFun x) := by
        filter_upwards [hprofValue] with x hx
        by_cases hxO : x ∈ O
        · have hxQ : (x, t) ∈ Q := by
            change x ∈ O ∧ t ∈ Ioo s T₀
            exact ⟨hxO, ht⟩
          have hxv : (w t).toFun x = u (x, t) := by
            exact hx hxO
          change c (x, t) * Q.indicator u (x, t) = ζ t * v.toFun x
          rw [Set.indicator_of_mem hxQ]
          change (η x * ζ t) * u (x, t) = ζ t *
            (η x * O.indicator (w t).toFun x)
          rw [Set.indicator_of_mem hxO, hxv]
          ring
        · have hq : (x, t) ∉ Q := by
            change ¬ (x ∈ O ∧ t ∈ Ioo s T₀)
            exact fun h => hxO h.1
          change c (x, t) * Q.indicator u (x, t) = ζ t * v.toFun x
          rw [Set.indicator_of_notMem hq, mul_zero]
          have hv0 : v.toFun x = 0 := by
            change η x * O.indicator (w t).toFun x = 0
            rw [hηzero x hxO]
            simp
          simp [hv0]
      have hgrad : ∀ i : Fin n,
          (fun x => H (x, t) i) =ᵐ[volume] (fun x => ζ t * v.grad x i) := by
        intro i
        filter_upwards [hprofValue, hprofGrad] with x hxv hxg
        by_cases hxO : x ∈ O
        · have hxQ : (x, t) ∈ Q := by
            change x ∈ O ∧ t ∈ Ioo s T₀
            exact ⟨hxO, ht⟩
          have hxvp : (w t).toFun x = u (x, t) := hxv hxO
          have hxgp : (w t).grad x i = G (x, t) i := by
            exact congrArg (fun g : HilbertVec n => g i) (hxg hxO)
          change (ζ t * fderiv ℝ η x (FunctionSpaces.Internal.basisVec i)) *
                Q.indicator u (x, t) + (ζ t * η x) * (Q.indicator G (x, t)).ofLp i =
            ζ t * v.grad x i
          rw [Set.indicator_of_mem hxQ, Set.indicator_of_mem hxQ]
          change (ζ t * fderiv ℝ η x (FunctionSpaces.Internal.basisVec i)) * u (x, t) +
                (ζ t * η x) * G (x, t) i = ζ t *
                  (fderiv ℝ η x (FunctionSpaces.Internal.basisVec i) * O.indicator (w t).toFun x +
                    η x * O.indicator (fun y => (w t).grad y i) x)
          rw [Set.indicator_of_mem hxO, Set.indicator_of_mem hxO, hxvp, hxgp]
          ring
        · have hq : (x, t) ∉ Q := by
            change ¬ (x ∈ O ∧ t ∈ Ioo s T₀)
            exact fun h => hxO h.1
          change (ζ t * fderiv ℝ η x (FunctionSpaces.Internal.basisVec i)) *
                Q.indicator u (x, t) + (ζ t * η x) * (Q.indicator G (x, t)).ofLp i =
            ζ t * v.grad x i
          rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem hq]
          change (ζ t * fderiv ℝ η x (FunctionSpaces.Internal.basisVec i)) * 0 +
                (ζ t * η x) * 0 = ζ t *
                  (fderiv ℝ η x (FunctionSpaces.Internal.basisVec i) * O.indicator (w t).toFun x +
                    η x * O.indicator (fun y => (w t).grad y i) x)
          rw [Set.indicator_of_notMem hxO, Set.indicator_of_notMem hxO,
            hηzero x hxO, hηderivzero x i hxO]
          simp
      have hvalueU : (fun x => ζ t * v.toFun x) =ᵐ[volume.restrict univ]
          (fun x => f (x, t)) := by simpa only [Measure.restrict_univ] using hvalue.symm
      have hgradU : ∀ i : Fin n,
          (fun x => ζ t * v.grad x i) =ᵐ[volume.restrict univ]
            (fun x => H (x, t) i) := by
        intro i
        simpa only [Measure.restrict_univ] using (hgrad i).symm
      exact FunctionSpaces.HasWeakGradientOn.Internal.congr_ae
        (U := (univ : Set (Space n)))
        (u := fun x => ζ t * v.toFun x) (v := fun x => f (x, t))
        (Du := fun x i => ζ t * v.grad x i) (Dv := fun x i => H (x, t) i)
        hvalueU hgradU hweakV
    · have hζ0 := hζoutside t ht
      have hvalue : (fun x => f (x, t)) =ᵐ[volume] (fun _ => (0 : ℝ)) := by
        filter_upwards with x
        simp [f, c, hζ0]
      have hgrad : ∀ i : Fin n,
          (fun x => H (x, t) i) =ᵐ[volume] (fun _ => (0 : ℝ)) := by
        intro i
        filter_upwards with x
        simp [H, hζ0]
      have hvalueU : (fun x : Space n => (0 : ℝ)) =ᵐ[volume.restrict univ]
          (fun x => f (x, t)) := by simpa only [Measure.restrict_univ] using hvalue.symm
      have hgradU : ∀ i : Fin n,
          (fun x : Space n => (0 : ℝ)) =ᵐ[volume.restrict univ]
            (fun x => H (x, t) i) := by
        intro i
        simpa only [Measure.restrict_univ] using (hgrad i).symm
      exact FunctionSpaces.HasWeakGradientOn.Internal.congr_ae
        (U := (univ : Set (Space n)))
        (u := fun x : Space n => (0 : ℝ)) (v := fun x => f (x, t))
        (Du := fun x i => (0 : ℝ)) (Dv := fun x i => H (x, t) i)
        hvalueU hgradU hzero
  have hspatial : Equation.Internal.LocalEnergy.Weak.Density.HasSpatialDistributionGradient f H :=
    Equation.Internal.LocalEnergy.Weak.Renormalized.spatialDistribution_of_ae_sections
      p hf2 hHlp hsections
  let A : Set (Space n × ℝ) := X ×ˢ Icc (b + d) (R + 1)
  let B : Set (Space n × ℝ) := V ×ˢ Ioo (b + d / 2) (R + 2)
  have htimeB : b + d / 2 < R + 2 := by linarith [hdb]
  have hAcompact : IsCompact A := by
    dsimp [A]
    exact hXcompact.prod isCompact_Icc
  have hBopen : IsOpen B := by
    dsimp [B]
    exact hVopen.prod isOpen_Ioo
  have hBclosure : closure B = closure V ×ˢ Icc (b + d / 2) (R + 2) := by
    dsimp [B]
    rw [closure_prod_eq, closure_Ioo htimeB.ne]
  have hBcompact : IsCompact (closure B) := by
    rw [hBclosure]
    exact hVcompact.prod isCompact_Icc
  have hAB : A ⊆ B := by
    rintro z ⟨hx, ht⟩
    refine ⟨hXV hx, ?_⟩
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hBU : closure B ⊆ GeneralReference.continuation D b := by
    rw [hBclosure, GeneralReference.continuation]
    have hbD : b < b + d / 2 := by linarith [hd]
    rintro z ⟨hx, ht⟩
    exact ⟨hVclosureD hx, lt_of_lt_of_le hbD ht.1⟩
  have hVsubO : V ⊆ O := by
    intro x hx
    have hone : η x = 1 := hηone x (subset_closure hx)
    have hsupp : x ∈ Function.support η := Function.mem_support.mpr (by rw [hone]; norm_num)
    exact hηO (subset_closure hsupp)
  have hζoneV : ∀ t ∈ Ioo (b + d / 2) (R + 2), ζ t = 1 := by
    intro t ht
    exact hζone t ⟨le_of_lt ht.1, le_of_lt ht.2⟩
  have hηderivV : ∀ x ∈ V, ∀ i : Fin n,
      fderiv ℝ η x (FunctionSpaces.Internal.basisVec i) = 0 := by
    intro x hx i
    have hηloc : η =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := by
      filter_upwards [hVopen.mem_nhds hx] with y hy
      exact hηone y (subset_closure hy)
    have hderiv : fderiv ℝ η x = fderiv ℝ (fun _ : Space n => (1 : ℝ)) x :=
      hηloc.fderiv_eq
    rw [hderiv]
    simp
  have hBQ : B ⊆ Q := by
    rintro z ⟨hx, ht⟩
    change z.1 ∈ O ∧ z.2 ∈ Ioo s T₀
    refine ⟨hVsubO hx, ?_⟩
    dsimp [s, T₀]
    exact ⟨by linarith [ht.1, hd], by linarith [ht.2]⟩
  have hagreement : EqOn f u B ∧ EqOn H G B ∧
      EqOn F (fun z => Equation.pFlux p (G z)) B := by
    refine ⟨?_, ?_, ?_⟩
    · intro z hz
      have hxη : η z.1 = 1 := hηone z.1 (subset_closure hz.1)
      have hζz : ζ z.2 = 1 := hζoneV z.2 hz.2
      have hQz := hBQ hz
      simp [f, c, Set.indicator_of_mem hQz, hxη, hζz]
    · intro z hz
      have hxη : η z.1 = 1 := hηone z.1 (subset_closure hz.1)
      have hζz : ζ z.2 = 1 := hζoneV z.2 hz.2
      have hQz := hBQ hz
      apply PiLp.ext
      intro i
      simp [H, Set.indicator_of_mem hQz, hxη, hζz, hηderivV z.1 hz.1 i]
    · intro z hz
      have hxη : η z.1 = 1 := hηone z.1 (subset_closure hz.1)
      have hζz : ζ z.2 = 1 := hζoneV z.2 hz.2
      have hQz := hBQ hz
      simp [F, c, Set.indicator_of_mem hQz, hxη, hζz]
  have hrange : ∀ z, 0 ≤ f z ∧ f z ≤ a := by
    intro z
    by_cases hzQ : z ∈ Q
    · have hzU : z ∈ GeneralReference.continuation D b := hQU (subset_closure hzQ)
      have hu := hdata.bound z hzU
      have hc0 : 0 ≤ c z := mul_nonneg (hη01 z.1).1 (hζ01 z.2).1
      have hc1 : c z ≤ 1 := by
        dsimp [c]
        calc
          η z.1 * ζ z.2 ≤ η z.1 * 1 :=
            mul_le_mul_of_nonneg_left (hζ01 z.2).2 (hη01 z.1).1
          _ = η z.1 := mul_one _
          _ ≤ 1 := (hη01 z.1).2
      change 0 ≤ c z * Q.indicator u z ∧ c z * Q.indicator u z ≤ a
      rw [Set.indicator_of_mem hzQ]
      constructor
      · exact mul_nonneg hc0 hu.1
      · calc
          c z * u z ≤ 1 * u z := mul_le_mul_of_nonneg_right hc1 hu.1
          _ = u z := one_mul _
          _ ≤ a := hu.2
    · simp [f, hzQ, hdata.nonneg]
  have hpast : ∀ z, z.2 ≤ b → f z = 0 := by
    intro z htb
    have hzQ : z ∉ Q := by
      intro hzQ
      change z.1 ∈ O ∧ z.2 ∈ Ioo s T₀ at hzQ
      exact (not_lt_of_ge htb) (lt_trans hs hzQ.2.1)
    simp [f, hzQ]
  have houtside : ∀ z, z.1 ∉ D.carrier → f z = 0 := by
    intro z hzD
    have hzQ : z ∉ Q := by
      intro hzQ
      change z.1 ∈ O ∧ z.2 ∈ Ioo s T₀ at hzQ
      exact hzD (hOsubset (subset_closure hzQ.1))
    simp [f, hzQ]
  have hfuQ : ∀ z ∈ Q, f z ≤ u z := by
    intro z hzQ
    have hzU : z ∈ GeneralReference.continuation D b := hQU (subset_closure hzQ)
    have hu := hdata.bound z hzU
    have hc1 : c z ≤ 1 := by
      dsimp [c]
      calc
        η z.1 * ζ z.2 ≤ η z.1 * 1 :=
          mul_le_mul_of_nonneg_left (hζ01 z.2).2 (hη01 z.1).1
        _ = η z.1 := mul_one _
        _ ≤ 1 := (hη01 z.1).2
    change c z * Q.indicator u z ≤ u z
    rw [Set.indicator_of_mem hzQ]
    calc
      c z * u z ≤ 1 * u z := mul_le_mul_of_nonneg_right hc1 hu.1
      _ = u z := one_mul _
  have hhigh : ∀ z, z.2 ∈ Icc b (R + 1) → ε / 2 < f z → z ∈ A := by
    intro z ht hlevel
    have hzQ : z ∈ Q := by
      by_contra hznot
      have hf0 : f z = 0 := by simp [f, hznot]
      rw [hf0] at hlevel
      linarith
    change z.1 ∈ O ∧ z.2 ∈ Ioo s T₀ at hzQ
    have hxD : z.1 ∈ D.carrier := hOsubset (subset_closure hzQ.1)
    have hbt : b < z.2 := lt_trans hs hzQ.2.1
    have hfu := hfuQ z ⟨hzQ.1, hzQ.2⟩
    have huHalf : ε / 2 < u z := lt_of_lt_of_le hlevel hfu
    have hxX : z.1 ∈ X := by
      by_contra hxnot
      have hsmallz := hsmall z.1 hxD hxnot z.2 hbt
      linarith
    have htStart : b + d ≤ z.2 := by
      by_contra hnot
      have hu0 := hinitial z.1 hxD z.2 ⟨hbt, lt_of_not_ge hnot⟩
      rw [hu0] at huHalf
      linarith
    change z.1 ∈ X ∧ z.2 ∈ Icc (b + d) (R + 1)
    exact ⟨hxX, ⟨htStart, ht.2⟩⟩
  have htruncation : ∀ z ∈ D.carrier ×ˢ Ioo b R,
      max (f z - ε) 0 = max (u z - ε) 0 := by
    intro z hz
    rcases hz with ⟨hxD, ht⟩
    have hbt : b < z.2 := ht.1
    by_cases hxX : z.1 ∈ X
    · by_cases htStart : z.2 < b + d
      · have hu0 := hinitial z.1 hxD z.2 ⟨hbt, htStart⟩
        have hf0 : f z = 0 := by
          by_cases hzQ : z ∈ Q
          · change c z * Q.indicator u z = 0
            rw [Set.indicator_of_mem hzQ, hu0, mul_zero]
          · simp [f, hzQ]
        rw [hf0, hu0]
      · have htLarge : b + d ≤ z.2 := le_of_not_gt htStart
        have hxV : z.1 ∈ V := hXV hxX
        have hηx : η z.1 = 1 := hηone z.1 (subset_closure hxV)
        have hζt : ζ z.2 = 1 := hζone z.2 ⟨by linarith [htLarge], by linarith [ht.2]⟩
        have hzQ : z ∈ Q := by
          change z.1 ∈ O ∧ z.2 ∈ Ioo s T₀
          refine ⟨hVsubO hxV, ?_⟩
          dsimp [s, T₀]
          exact ⟨by linarith [htLarge], by linarith [ht.2]⟩
        have hfzu : f z = u z := by
          simp [f, c, Set.indicator_of_mem hzQ, hηx, hζt]
        rw [hfzu]
    · have huSmall := hsmall z.1 hxD hxX z.2 hbt
      have hfSmall : f z ≤ ε / 2 := by
        by_cases hzQ : z ∈ Q
        · exact (hfuQ z hzQ).trans huSmall
        · rw [show f z = 0 by simp [f, hzQ]]
          linarith [hε]
      rw [max_eq_right (by linarith [hε] : f z - ε ≤ 0),
        max_eq_right (by linarith [hε] : u z - ε ≤ 0)]
  have hactive : ∀ z ∈ D.carrier ×ˢ Ioo b R, ε < u z →
      f z = u z ∧ H z = G z ∧ F z = Equation.pFlux p (G z) := by
    intro z hz hεu
    rcases hz with ⟨hxD, ht⟩
    have hbt : b < z.2 := ht.1
    have hxX : z.1 ∈ X := by
      by_contra hxnot
      have hsmallz := hsmall z.1 hxD hxnot z.2 hbt
      linarith [hεu, hε]
    have htStart : b + d ≤ z.2 := by
      by_contra hnot
      have hu0 := hinitial z.1 hxD z.2 ⟨hbt, lt_of_not_ge hnot⟩
      rw [hu0] at hεu
      linarith
    have hzA : z ∈ A := by
      change z.1 ∈ X ∧ z.2 ∈ Icc (b + d) (R + 1)
      exact ⟨hxX, ⟨htStart, by linarith [ht.2]⟩⟩
    have hzB : z ∈ B := hAB hzA
    exact ⟨hagreement.1 hzB, hagreement.2.1 hzB, hagreement.2.2 hzB⟩
  let S : Set (Space n × ℝ) := D.carrier ×ˢ Ioo b R
  have hSU : S ⊆ GeneralReference.continuation D b := by
    rintro z ⟨hx, ht⟩
    exact ⟨hx, ht.1⟩
  have huS : AEStronglyMeasurable u (volume.restrict S) :=
    hdata.weak.1.1.mono_measure (Measure.restrict_mono hSU le_rfl)
  have hGS : AEStronglyMeasurable G (volume.restrict S) :=
    hdata.gradient.1.mono_measure (Measure.restrict_mono hSU le_rfl)
  let uRep := huS.mk u
  let GRep := hGS.mk G
  have huRep : StronglyMeasurable uRep := huS.stronglyMeasurable_mk
  have hGRep : StronglyMeasurable GRep := hGS.stronglyMeasurable_mk
  have hset : MeasurableSet {z | ε < uRep z} := by
    have hle : MeasurableSet {z | uRep z ≤ ε} :=
      huRep.measurableSet_le stronglyMeasurable_const
    have heq : {z | ε < uRep z} = {z | uRep z ≤ ε}ᶜ := by
      ext z
      simp
    rw [heq]
    exact hle.compl
  have htarget : AEStronglyMeasurable
      (fun z => if ε < u z then ‖G z‖ ^ p.val else 0) (volume.restrict S) := by
    have hrep : StronglyMeasurable
        (fun z => if ε < uRep z then ‖GRep z‖ ^ p.val else 0) :=
      StronglyMeasurable.ite hset
        ((Real.continuous_rpow_const p.pos.le).comp_stronglyMeasurable hGRep.norm)
        stronglyMeasurable_const
    have heq : (fun z => if ε < u z then ‖G z‖ ^ p.val else 0) =ᵐ[volume.restrict S]
        (fun z => if ε < uRep z then ‖GRep z‖ ^ p.val else 0) := by
      filter_upwards [huS.ae_eq_mk, hGS.ae_eq_mk] with z hu hg
      simp [uRep, GRep, hu, hg]
    exact hrep.aestronglyMeasurable.congr heq.symm
  have hpow : Integrable (fun z => ‖H z‖ ^ p.val) volume := by
    simpa only [p.q_toReal] using hHlp.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
  have hpowS : Integrable (fun z => ‖H z‖ ^ p.val) (volume.restrict S) := hpow.restrict
  have hdomin : ∀ᵐ z ∂(volume.restrict S),
      ‖(if ε < u z then ‖G z‖ ^ p.val else 0)‖ ≤ ‖H z‖ ^ p.val := by
    filter_upwards [ae_restrict_mem (show MeasurableSet S from
      (D.geometry.1.measurableSet.prod measurableSet_Ioo))] with z hz
    by_cases hεu : ε < u z
    · have hact := hactive z hz hεu
      rw [if_pos hεu, hact.2.1]
      rw [Real.norm_rpow_of_nonneg (norm_nonneg _)]
      simp only [norm_norm]
      exact le_rfl
    · simp only [if_neg hεu, norm_zero]
      exact Real.rpow_nonneg (norm_nonneg _) _
  have hintegrableDissipation : Integrable
      (fun z => if ε < u z then ‖G z‖ ^ p.val else 0) (volume.restrict S) :=
    hpowS.mono' htarget hdomin
  exact ⟨{
    f := f
    H := H
    F := F
    A := A
    B := B
    compactA := hAcompact
    openB := hBopen
    compactB := hBcompact
    AB := hAB
    BU := hBU
    compactf := hfcompact
    f2 := hf2
    Hp := hHlp
    Fdual := hFlp
    spatial := hspatial
    sections := hsections
    range := hrange
    past := hpast
    outside := houtside
    agreement := hagreement
    high := hhigh
    truncation := htruncation
    active := hactive
    integrableDissipation := hintegrableDissipation
  }⟩

end PParabolic.GeneralReference
