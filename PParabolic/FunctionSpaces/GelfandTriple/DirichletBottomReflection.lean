/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.FunctionSpaces.GelfandTriple.RayZeroExtension
public import PParabolic.FunctionSpaces.GelfandTriple.DirichletTimeReflection
public import PParabolic.FunctionSpaces.TimeDependent.RayCutoff
public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
public import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.TimeReflexivity
import PParabolic.FunctionSpaces.TimeDependent.TimeIntegral
import Mathlib.Tactic

/-! Bottom reflection for Dirichlet paths and their dual derivatives. -/

public section

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology

noncomputable section

namespace PParabolic.FunctionSpaces.DirichletSpace

private def bottomReflectValue {X : Type*} (b : ℝ) (u : ℝ → X) : ℝ → X :=
  fun t => if t < b then u (2 * b - t) else u t

private def bottomReflectDual {X : Type*} [Neg X] (b : ℝ) (u : ℝ → X) : ℝ → X :=
  fun t => if t < b then -u (2 * b - t) else u t

private theorem bottom_reflect_memLp
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (b : ℝ) (q : ℝ≥0∞) (u : ℝ → X) (hu : MemLp u q volume) :
    MemLp (bottomReflectValue b u) q volume := by
  have hcomp : MemLp (fun t => u (2 * b - t)) q volume :=
    hu.comp_measurePreserving (volume.measurePreserving_sub_left (2 * b))
  have hleft : MemLp ((Iio b).indicator (fun t => u (2 * b - t))) q volume := by
    rw [memLp_indicator_iff_restrict measurableSet_Iio.nullMeasurableSet]
    exact hcomp.mono_measure (Measure.restrict_le_self (s := Iio b))
  have hright : MemLp ((Ici b).indicator u) q volume := by
    rw [memLp_indicator_iff_restrict measurableSet_Ici.nullMeasurableSet]
    exact hu.mono_measure (Measure.restrict_le_self (s := Ici b))
  have hsum := hleft.add hright
  convert hsum using 1
  ext t
  by_cases ht : t < b
  · simp [bottomReflectValue, ht, Iio]
  · have htb : b ≤ t := le_of_not_gt ht
    simp [bottomReflectValue, ht, Ici, htb]

private theorem bottom_reflect_memLp_dual
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (b : ℝ) (q : ℝ≥0∞) (u : ℝ → X) (hu : MemLp u q volume) :
    MemLp (bottomReflectDual b u) q volume := by
  have hcomp : MemLp (fun t => u (2 * b - t)) q volume :=
    hu.comp_measurePreserving (volume.measurePreserving_sub_left (2 * b))
  have hleft : MemLp ((Iio b).indicator (fun t => -u (2 * b - t))) q volume := by
    rw [memLp_indicator_iff_restrict measurableSet_Iio.nullMeasurableSet]
    exact (hcomp.neg).mono_measure (Measure.restrict_le_self (s := Iio b))
  have hright : MemLp ((Ici b).indicator u) q volume := by
    rw [memLp_indicator_iff_restrict measurableSet_Ici.nullMeasurableSet]
    exact hu.mono_measure (Measure.restrict_le_self (s := Ici b))
  have hsum := hleft.add hright
  convert hsum using 1
  ext t
  by_cases ht : t < b
  · simp [bottomReflectDual, ht, Iio]
  · have htb : b ≤ t := le_of_not_gt ht
    simp [bottomReflectDual, ht, Ici, htb]

private theorem bottom_reflect_nonneg
    {X : Type*} [AddCommMonoid X] [PartialOrder X] [IsOrderedAddMonoid X]
    (b : ℝ) (u : ℝ → X) (hu : ∀ᵐ t ∂volume, 0 ≤ u t) :
    ∀ᵐ t ∂volume, 0 ≤ bottomReflectValue b u t := by
  have hcomp := (volume.measurePreserving_sub_left (2 * b)).quasiMeasurePreserving.ae hu
  filter_upwards [hu, hcomp] with t ht htr
  by_cases htb : t < b
  · simpa [bottomReflectValue, htb] using htr
  · simpa [bottomReflectValue, htb] using ht

private theorem bottom_reflect_integral_norm_rpow
    {X : Type*} [NormedAddCommGroup X]
    (b : ℝ) (u : ℝ → X) (r : ℝ) (hr : 0 < r)
    (hu : Integrable (fun t => ‖u t‖ ^ r) volume)
    (hzero : ∀ᵐ t ∂volume, t ∉ Ioi b → u t = 0) :
    (∫ t, ‖bottomReflectValue b u t‖ ^ r ∂volume) =
      2 * ∫ t, ‖u t‖ ^ r ∂volume := by
  let f : ℝ → ℝ := fun t => ‖u t‖ ^ r
  let g : ℝ → ℝ := (Ioi b).indicator f
  have hcomp : Integrable (fun t => g (2 * b - t)) volume :=
    (volume.measurePreserving_sub_left (2 * b)).integrable_comp_of_integrable
      (hu.indicator measurableSet_Ioi)
  have hleft : Integrable ((Iio b).indicator (fun t => f (2 * b - t))) volume := by
    have hh : Integrable ((Iio b).indicator (fun t => g (2 * b - t))) volume :=
      hcomp.indicator measurableSet_Iio
    apply hh.congr
    filter_upwards with t
    by_cases ht : t ∈ Iio b
    · have htb : 2 * b - t ∈ Ioi b := by
        change t < b at ht
        change b < 2 * b - t
        linarith
      rw [indicator_of_mem ht, indicator_of_mem ht]
      simp [g, htb]
    · have hnot : 2 * b - t ∉ Ioi b := by
        change ¬ b < 2 * b - t
        change ¬ t < b at ht
        linarith
      rw [indicator_of_notMem ht, indicator_of_notMem ht]
  have hright : Integrable ((Ici b).indicator f) volume :=
    hu.indicator measurableSet_Ici
  have hleftChange :
      (∫ t, (Iio b).indicator (fun t => f (2 * b - t)) t ∂volume) =
        ∫ t, g t ∂volume := by
    have hchange := (volume.measurePreserving_sub_left (2 * b)).integral_comp
      (Homeomorph.subLeft (2 * b)).measurableEmbedding g
    calc
      _ = ∫ t, g (2 * b - t) ∂volume := by
        apply integral_congr_ae
        filter_upwards with t
        by_cases ht : t ∈ Iio b
        · have htb : 2 * b - t ∈ Ioi b := by
            change t < b at ht
            change b < 2 * b - t
            linarith
          rw [indicator_of_mem ht]
          simp [g, htb]
        · have hnot : 2 * b - t ∉ Ioi b := by
            change ¬ b < 2 * b - t
            change ¬ t < b at ht
            linarith
          rw [indicator_of_notMem ht]
          change 0 = (Ioi b).indicator f (2 * b - t)
          exact (indicator_of_notMem hnot f).symm
      _ = _ := hchange
  have hg : g =ᵐ[volume] f := by
    filter_upwards [hzero] with t ht
    by_cases htb : t ∈ Ioi b
    · simp [g, htb]
    · have hval : u t = 0 := ht htb
      simp [g, htb, f, hval, Real.zero_rpow (ne_of_gt hr)]
  have hrightEq : (Ici b).indicator f =ᵐ[volume] f := by
    filter_upwards [hzero] with t ht
    by_cases htb : t ∈ Ici b
    · simp [htb]
    · have hnot : t ∉ Ioi b := by
        change ¬ b < t
        change ¬ b ≤ t at htb
        linarith
      have hval : u t = 0 := ht hnot
      have hfval : f t = 0 := by
        simp [f, hval, Real.zero_rpow (ne_of_gt hr)]
      rw [indicator_of_notMem htb, hfval]
  have hpw : (fun t => ‖bottomReflectValue b u t‖ ^ r) =ᵐ[volume]
      (fun t => (Iio b).indicator (fun s => f (2 * b - s)) t +
        (Ici b).indicator f t) := by
    filter_upwards with t
    by_cases ht : t < b
    · simp [bottomReflectValue, f, Iio, ht]
    · have htb : b ≤ t := le_of_not_gt ht
      simp [bottomReflectValue, f, Iio, Ici, ht, htb]
  calc
    _ = ∫ t, (Iio b).indicator (fun s => f (2 * b - s)) t +
        (Ici b).indicator f t ∂volume := integral_congr_ae hpw
    _ = ∫ t, (Iio b).indicator (fun s => f (2 * b - s)) t ∂volume +
        ∫ t, (Ici b).indicator f t ∂volume := integral_add hleft hright
    _ = ∫ t, f t ∂volume + ∫ t, f t ∂volume := by
      rw [hleftChange, integral_congr_ae hg, integral_congr_ae hrightEq]
    _ = 2 * ∫ t, f t ∂volume := by ring
    _ = _ := by rfl

private theorem exists_compact_test_plateau
    {a l u c : ℝ} (hal : a < l) (_hlu : l < u) (huc : u < c) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ Ioo a c ∧ (∀ t ∈ Icc l u, χ t = 1) := by
  let a' := (a + l) / 2
  let c' := (u + c) / 2
  let χ : ℝ → ℝ := fun t =>
    Real.smoothTransition ((t - a') / (l - a')) *
      (1 - Real.smoothTransition ((t - u) / (c' - u)))
  have ha' : a < a' := by dsimp [a']; linarith
  have ha'l : a' < l := by dsimp [a']; linarith
  have hu' : u < c' := by dsimp [c']; linarith
  have hc' : c' < c := by dsimp [c']; linarith
  have hcont : ContDiff ℝ (⊤ : ℕ∞) χ := by
    dsimp [χ]
    fun_prop
  have hsupport : Function.support χ ⊆ Icc a' c' := by
    intro t ht
    have hne : χ t ≠ 0 := by simpa [Function.mem_support] using ht
    constructor
    · by_contra hlt
      have ht' : (t - a') / (l - a') ≤ 0 := by
        apply (div_le_iff₀ (by linarith : 0 < l - a')).2
        linarith
      have hleft : Real.smoothTransition ((t - a') / (l - a')) = 0 :=
        Real.smoothTransition.zero_of_nonpos ht'
      simp [χ, hleft] at hne
    · by_contra hgt
      have ht' : 1 ≤ (t - u) / (c' - u) := by
        apply (le_div_iff₀ (by linarith : 0 < c' - u)).2
        linarith
      have hright : Real.smoothTransition ((t - u) / (c' - u)) = 1 :=
        Real.smoothTransition.one_of_one_le ht'
      simp [χ, hright] at hne
  have hcompact : HasCompactSupport χ := by
    apply HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    exact hsupport
  have htsupport : tsupport χ ⊆ Ioo a c := by
    rw [tsupport]
    exact (closure_minimal hsupport (isClosed_Icc)).trans (by
      intro t ht
      exact ⟨lt_of_lt_of_le ha' ht.1, lt_of_le_of_lt ht.2 hc'⟩)
  refine ⟨χ, hcont, hcompact, htsupport, ?_⟩
  intro t ht
  have hleft : 1 ≤ (t - a') / (l - a') := by
    apply (le_div_iff₀ (by linarith : 0 < l - a')).2
    dsimp [a']
    linarith [ht.1]
  have hright : (t - u) / (c' - u) ≤ 0 := by
    apply (div_le_iff₀ (by linarith : 0 < c' - u)).2
    dsimp [c']
    linarith [ht.2]
  simp [χ, Real.smoothTransition.one_of_one_le hleft,
    Real.smoothTransition.zero_of_nonpos hright]

private theorem bottom_reflection_primitive
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (p : PParabolic.Exponent) (b T : ℝ) (hbt : b < T)
    (j : X →L[ℝ] StrongDual ℝ X)
    (v : ℝ → X) (d : ℝ → StrongDual ℝ X)
    (hv : MemLp v p.q volume) (hd : MemLp d p.dual.q volume)
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    (hweak : ∀ (x : X) (φ : ℝ → ℝ)
      (_hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (_hc : HasCompactSupport φ),
      tsupport φ ⊆ Ioi b →
      (∫ t, (j (v t)) x * deriv φ t ∂volume) =
        -(∫ t, (d t) x * φ t ∂volume)) :
    ∃ U : ContinuousMap (PParabolic.FunctionSpaces.Evolution.ClosedTime b T)
        (StrongDual ℝ X),
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        j (v t.val) =
          U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ∧
      (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
        U t - U s = ∫ τ, d τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) := by
  have hvSub : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => v t.val)
      p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    have h := (hv.mono_measure (Measure.restrict_le_self (s := Ioo b T)))
    rw [← map_comap_subtype_coe measurableSet_Ioo,
      (MeasurableEmbedding.subtype_coe measurableSet_Ioo).memLp_map_measure_iff] at h
    exact h
  have hdSub : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => d t.val)
      p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    have h := (hd.mono_measure (Measure.restrict_le_self (s := Ioo b T)))
    rw [← map_comap_subtype_coe measurableSet_Ioo,
      (MeasurableEmbedding.subtype_coe measurableSet_Ioo).memLp_map_measure_iff] at h
    exact h
  have hvInt : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => v t.val)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    hvSub.integrable p.q_one_lt.le
  have hdInt : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => d t.val)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    hdSub.integrable p.dual.q_one_lt.le
  have hweakSub :
      ∀ (G : StrongDual ℝ (StrongDual ℝ X)) (φ : ℝ → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo b T →
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T,
          G (j (v t.val)) * deriv φ t.val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
          -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T,
            G (d t.val) * φ t.val
              ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    intro G φ hφ hc hs
    obtain ⟨x, hx⟩ := hX G
    have hGx (z : StrongDual ℝ X) : G z = z x := by
      rw [← hx]
      rfl
    have hdistG :
        (∫ t, G (j (v t)) * deriv φ t ∂volume) =
          -(∫ t, G (d t) * φ t ∂volume) := by
      calc
        _ = ∫ t, (j (v t)) x * deriv φ t ∂volume := by
          apply integral_congr_ae
          exact Eventually.of_forall fun t =>
            congrArg (fun z : ℝ => z * deriv φ t) (hGx (j (v t)))
        _ = -(∫ t, (d t) x * φ t ∂volume) := hweak x φ hφ hc
            (fun t ht => (hs ht).1)
        _ = _ := by
          congr 1
          apply integral_congr_ae
          exact Eventually.of_forall fun t =>
            congrArg (fun z : ℝ => z * φ t) (hGx (d t)).symm
    have hderivOutside (t : ℝ) (ht : t ∉ Ioo b T) : deriv φ t = 0 := by
      apply deriv_of_notMem_tsupport
      intro hmem
      exact ht (hs hmem)
    have hphiOutside (t : ℝ) (ht : t ∉ Ioo b T) : φ t = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hmem
      exact ht (hs hmem)
    have hleftZero (t : ℝ) (ht : t ∉ Ioo b T) :
        G (j (v t)) * deriv φ t = 0 := by rw [hderivOutside t ht, mul_zero]
    have hrightZero (t : ℝ) (ht : t ∉ Ioo b T) :
        G (d t) * φ t = 0 := by rw [hphiOutside t ht, mul_zero]
    calc
      _ = ∫ t in Ioo b T, G (j (v t)) * deriv φ t ∂volume := by
        exact integral_subtype_comap (μ := volume) measurableSet_Ioo
          (fun t : ℝ => G (j (v t)) * deriv φ t)
      _ = ∫ t, G (j (v t)) * deriv φ t ∂volume :=
        setIntegral_eq_integral_of_forall_compl_eq_zero hleftZero
      _ = -(∫ t, G (d t) * φ t ∂volume) := hdistG
      _ = -(∫ t in Ioo b T, G (d t) * φ t ∂volume) := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero hrightZero]
      _ = _ :=
        congrArg Neg.neg
          (integral_subtype_comap (μ := volume) measurableSet_Ioo
            (fun t : ℝ => G (d t) * φ t)).symm
  have hjuInt : Integrable
      (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => j (v t.val))
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    j.integrable_comp hvInt
  exact PParabolic.FunctionSpaces.Internal.Evolution.exists_continuous_representative_of_weak_derivative
    hbt hjuInt hdInt hweakSub

private instance instOrderedModuleValueLpBottomReflection
    {n : ℕ} {D : Set (PParabolic.Space n)} :
    IsOrderedModule ℝ (PParabolic.FunctionSpaces.ValueLp D) where
  smul_le_smul_of_nonneg_left := by
    intro a ha f g hfg
    rw [← MeasureTheory.Lp.coeFn_le] at hfg ⊢
    filter_upwards [hfg, MeasureTheory.Lp.coeFn_smul a f,
      MeasureTheory.Lp.coeFn_smul a g] with x hfgx hfx hgx
    rw [hfx, hgx]
    exact mul_le_mul_of_nonneg_left hfgx ha
  smul_le_smul_of_nonneg_right := by
    intro b hb a₁ a₂ ha
    rw [← MeasureTheory.Lp.coeFn_le]
    filter_upwards [MeasureTheory.Lp.coeFn_smul a₁ b,
      MeasureTheory.Lp.coeFn_smul a₂ b,
      (MeasureTheory.Lp.coeFn_nonneg b).2 hb] with x h₁ h₂ hbx
    rw [h₁, h₂]
    exact mul_le_mul_of_nonneg_right ha hbx

private theorem bottom_reflection_test_identity
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (b T : ℝ) (hbt : b < T)
    (j : X →L[ℝ] StrongDual ℝ X)
    (u : ℝ → X) (d : ℝ → StrongDual ℝ X)
    (U : ContinuousMap (PParabolic.FunctionSpaces.Evolution.ClosedTime b T)
      (StrongDual ℝ X))
    (hd : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => d t.val)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hU : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      j (u t.val) = U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
    (hinc : ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
      s.val ≤ t.val →
        U t - U s = ∫ τ, d τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ioo (2 * b - T) T)
    (x : X) :
    (∫ t, (j (bottomReflectValue b u t)) x * deriv φ t ∂volume) =
      -(∫ t, (bottomReflectDual b d t) x * φ t ∂volume) := by
  let a : ℝ := 2 * b - T
  let c : ℝ := 2 * T - b
  have hac : a < c := by dsimp [a, c]; linarith
  have hTc : T < c := by dsimp [c]; linarith
  let μ := PParabolic.FunctionSpaces.Evolution.timeMeasure a c
  have hpath := PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile_ae_path
    hbt U hd hU hinc
  have hderivφ (t : ℝ) (ht : t ∉ Ioo a T) : deriv φ t = 0 := by
    apply deriv_of_notMem_tsupport
    intro hmem
    exact ht (hs hmem)
  have hφzero (t : ℝ) (ht : t ∉ Ioo a T) : φ t = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    exact ht (hs hmem)
  have hvalueMiddle (t : PParabolic.FunctionSpaces.Evolution.Time a c)
      (ht : t.val ∈ Ioo a T) (htb : t.val ≠ b) :
      j (bottomReflectValue b u t.val) =
        PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile
          (fun s : PParabolic.FunctionSpaces.Evolution.Time b T => j (u s.val)) t := by
    by_cases hleft : t.val < b
    · have hreflect : 2 * b - t.val ∈ Ioo b T := by
        constructor <;> linarith [ht.1, hleft]
      have hmid : t.val ∉ Ioo b T := by
        intro h
        linarith [h.1, hleft]
      have hright : 2 * T - t.val ∉ Ioo b T := by
        intro h
        linarith [h.2, ht.2]
      simp [PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile,
        bottomReflectValue, hleft, hreflect, hmid, hright]
    · have hbl : b ≤ t.val := le_of_not_gt hleft
      have hstrict : b < t.val := by
        by_contra hnot
        have : t.val = b := by linarith [hbl]
        exact htb this
      have hmid : t.val ∈ Ioo b T := ⟨hstrict, ht.2⟩
      have hleft' : 2 * b - t.val ∉ Ioo b T := by
        intro h
        linarith [h.1, hbl]
      have hright : 2 * T - t.val ∉ Ioo b T := by
        intro h
        linarith [h.2, ht.2]
      simp [PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile,
        bottomReflectValue, hleft, hmid, hleft', hright]
  have hdualMiddle (t : PParabolic.FunctionSpaces.Evolution.Time a c)
      (ht : t.val ∈ Ioo a T) (htb : t.val ≠ b) :
      bottomReflectDual b d t.val =
        PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.derivative
          (fun s : PParabolic.FunctionSpaces.Evolution.Time b T => d s.val) t := by
    by_cases hleft : t.val < b
    · have hreflect : 2 * b - t.val ∈ Ioo b T := by
        constructor <;> linarith [ht.1, hleft]
      have hmid : t.val ∉ Ioo b T := by
        intro h
        linarith [h.1, hleft]
      have hright : 2 * T - t.val ∉ Ioo b T := by
        intro h
        linarith [h.2, ht.2]
      simp [PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.derivative,
        bottomReflectDual, hleft, hreflect, hmid, hright]
    · have hbl : b ≤ t.val := le_of_not_gt hleft
      have hstrict : b < t.val := by
        by_contra hnot
        have : t.val = b := by linarith [hbl]
        exact htb this
      have hmid : t.val ∈ Ioo b T := ⟨hstrict, ht.2⟩
      have hleft' : 2 * b - t.val ∉ Ioo b T := by
        intro h
        linarith [h.1, hbl]
      have hright : 2 * T - t.val ∉ Ioo b T := by
        intro h
        linarith [h.2, ht.2]
      simp [PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.derivative,
        bottomReflectDual, hleft, hmid, hleft', hright]
  have hpathProduct :
      (fun t : PParabolic.FunctionSpaces.Evolution.Time a c =>
        (j (bottomReflectValue b u t.val)) x * deriv φ t.val) =ᵐ[μ]
      (fun t =>
        (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.path hbt U
          (fun s : PParabolic.FunctionSpaces.Evolution.Time b T => d s.val)
          (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) x * deriv φ t.val) := by
    have hneB : ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time a c ∂μ, t.val ≠ b := by
      exact (ae_restrict_iff_subtype measurableSet_Ioo).mp
        ((volume.ae_ne b).filter_mono (ae_mono Measure.restrict_le_self))
    filter_upwards [hpath, hneB] with t htpath htb
    by_cases ht : t.val ∈ Ioo a T
    · rw [hvalueMiddle t ht htb, htpath]
    · simp [hderivφ t.val ht]
  have hderivativeProduct :
      (fun t : PParabolic.FunctionSpaces.Evolution.Time a c =>
        (bottomReflectDual b d t.val) x * φ t.val) =ᵐ[μ]
      (fun t =>
        (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.derivative
          (fun s : PParabolic.FunctionSpaces.Evolution.Time b T => d s.val) t) x * φ t.val) := by
    have hneB : ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time a c ∂μ, t.val ≠ b := by
      exact (ae_restrict_iff_subtype measurableSet_Ioo).mp
        ((volume.ae_ne b).filter_mono (ae_mono Measure.restrict_le_self))
    filter_upwards [hneB] with t htb
    by_cases ht : t.val ∈ Ioo a T
    · rw [hdualMiddle t ht htb]
    · rw [hφzero t.val ht]
      simp
  have hleftZero (t : ℝ) (ht : t ∉ Ioo a c) :
      (j (bottomReflectValue b u t)) x * deriv φ t = 0 := by
    rw [hderivφ t (fun h => ht ⟨h.1, lt_trans h.2 hTc⟩), mul_zero]
  have hrightZero (t : ℝ) (ht : t ∉ Ioo a c) :
      (bottomReflectDual b d t) x * φ t = 0 := by
    rw [hφzero t (fun h => ht ⟨h.1, lt_trans h.2 hTc⟩), mul_zero]
  have htest := PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.path_test_identity
    hbt U hd (ContinuousLinearMap.apply ℝ ℝ x) hφ hc
      (fun t ht => by
        have hst := hs ht
        exact ⟨hst.1, lt_trans hst.2 hTc⟩)
  calc
    _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time a c,
        (j (bottomReflectValue b u t.val)) x * deriv φ t.val ∂μ := by
          calc
            _ = ∫ t in Ioo a c,
                (j (bottomReflectValue b u t)) x * deriv φ t ∂volume :=
                  (setIntegral_eq_integral_of_forall_compl_eq_zero hleftZero).symm
            _ = _ := (PParabolic.FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp _).symm
    _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time a c,
        (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.path hbt U
          (fun s : PParabolic.FunctionSpaces.Evolution.Time b T => d s.val)
          (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) x * deriv φ t.val ∂μ :=
            integral_congr_ae hpathProduct
    _ = -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a c,
        (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.derivative
          (fun s : PParabolic.FunctionSpaces.Evolution.Time b T => d s.val) t) x *
          φ t.val ∂μ) := htest
    _ = -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a c,
        (bottomReflectDual b d t.val) x * φ t.val ∂μ) := by
          congr 1
          exact integral_congr_ae hderivativeProduct.symm
    _ = -(∫ t, (bottomReflectDual b d t) x * φ t ∂volume) := by
          congr 1
          calc
            _ = ∫ t in Ioo a c,
                (bottomReflectDual b d t) x * φ t ∂volume :=
                  PParabolic.FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp _
            _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero hrightZero

/--
Reflect the fixed terminal-zero-glued cutoff at the bottom, using its even
value profile and the odd reflection of its exact dual derivative. The full
line identity follows from the continuous dual primitive, with no bottom
trace assumption or reflection at the finite top. -/
theorem exists_bottom_reflection_of_rayCutoff
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hbD : Bornology.IsBounded D)
    (b : ℝ) (v : ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hbD)
    (hv : MemLp v p.q (PParabolic.FunctionSpaces.Evolution.rayVolume b))
    (L : StrongDual ℝ (Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hbD) p.q
      (PParabolic.FunctionSpaces.Evolution.rayVolume b)))
    (hweak : ∀ (x : PParabolic.FunctionSpaces.DirichletSpace hn p ho hbD)
      (φ : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ),
      tsupport φ ⊆ Ioi b →
      (∫ t, (PParabolic.FunctionSpaces.DirichletSpace.valueToDual
        (PParabolic.old_energy_exponent_bridge hn hp2) (v t)) x * deriv φ t
        ∂PParabolic.FunctionSpaces.Evolution.rayVolume b) =
        -L (PParabolic.FunctionSpaces.Internal.Evolution.rayScalarTestToLp p b φ x hφ hc))
    (hnonneg : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.rayVolume b,
      0 ≤ PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
        (PParabolic.old_energy_exponent_bridge hn hp2) (v t)) :
    ∃ d : Lp (StrongDual ℝ (PParabolic.FunctionSpaces.DirichletSpace hn p ho hbD))
        p.dual.q (PParabolic.FunctionSpaces.Evolution.rayVolume b),
      PParabolic.FunctionSpaces.Internal.BochnerFoundations.dualLpPairing p (PParabolic.FunctionSpaces.Evolution.rayVolume b) d = L ∧
      ‖d‖ = ‖L‖ ∧
      ∃ vR : ℝ → Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hbD) p.q
          (PParabolic.FunctionSpaces.Evolution.rayVolume b),
      ∃ dR : ℝ → Lp (StrongDual ℝ
          (PParabolic.FunctionSpaces.DirichletSpace hn p ho hbD)) p.dual.q
          (PParabolic.FunctionSpaces.Evolution.rayVolume b),
        (∀ R, 0 < R →
          (vR R : ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hbD) =ᵐ[
            PParabolic.FunctionSpaces.Evolution.rayVolume b]
            (fun t => PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff b R t • v t)) ∧
        (∀ R, 0 < R →
          (dR R : ℝ → StrongDual ℝ
            (PParabolic.FunctionSpaces.DirichletSpace hn p ho hbD)) =ᵐ[
              PParabolic.FunctionSpaces.Evolution.rayVolume b]
            (fun t => PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff b R t • d t +
              deriv (PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff b R) t •
                PParabolic.FunctionSpaces.DirichletSpace.valueToDual
              (PParabolic.old_energy_exponent_bridge hn hp2) (v t)) ∧
          MemLp (fun t => PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff b R t • v t)
            p.q (PParabolic.FunctionSpaces.Evolution.rayVolume b) ∧
          MemLp (fun t => PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff b R t • d t)
            p.dual.q (PParabolic.FunctionSpaces.Evolution.rayVolume b) ∧
          MemLp (fun t => deriv (PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff b R) t •
            PParabolic.FunctionSpaces.DirichletSpace.valueToDual
              (PParabolic.old_energy_exponent_bridge hn hp2) (v t))
            p.dual.q (PParabolic.FunctionSpaces.Evolution.rayVolume b) ∧
          (∀ (x : PParabolic.FunctionSpaces.DirichletSpace hn p ho hbD) (φ : ℝ → ℝ)
            (_hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (_hc : HasCompactSupport φ),
            tsupport φ ⊆ Ioi b →
            (∫ t, (PParabolic.FunctionSpaces.DirichletSpace.valueToDual
              (PParabolic.old_energy_exponent_bridge hn hp2) ((vR R) t)) x * deriv φ t
              ∂PParabolic.FunctionSpaces.Evolution.rayVolume b) =
              -(∫ t, ((dR R) t) x * φ t ∂PParabolic.FunctionSpaces.Evolution.rayVolume b))) ∧
        (∀ R, 0 < R → ∃ T : ℝ, b + 2 * R < T ∧
          ∃ vT : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hbD) p.q volume,
          ∃ dT : Lp (StrongDual ℝ
              (PParabolic.FunctionSpaces.DirichletSpace hn p ho hbD)) p.dual.q volume,
            (vT : ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hbD) =ᵐ[
              PParabolic.FunctionSpaces.Evolution.rayVolume b] (vR R : ℝ → _) ∧
            (dT : ℝ → StrongDual ℝ
              (PParabolic.FunctionSpaces.DirichletSpace hn p ho hbD)) =ᵐ[
                PParabolic.FunctionSpaces.Evolution.rayVolume b] (dR R : ℝ → _) ∧
            ‖vT‖ = ‖vR R‖ ∧ ‖dT‖ = ‖dR R‖ ∧
            ∃ vB : ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hbD,
            ∃ dB : ℝ → StrongDual ℝ
                (PParabolic.FunctionSpaces.DirichletSpace hn p ho hbD),
              (∀ t, vB t = if t < b then vT (2 * b - t) else vT t) ∧
              (∀ t, dB t = if t < b then -dT (2 * b - t) else dT t) ∧
              MemLp vB p.q volume ∧ MemLp dB p.dual.q volume ∧
              (∀ᵐ t ∂volume,
                0 ≤ PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
                  (PParabolic.old_energy_exponent_bridge hn hp2) (vB t)) ∧
              (∀ᵐ t ∂volume,
                t ∉ Icc (b - 2 * R) (b + 2 * R) → vB t = 0 ∧ dB t = 0) ∧
              (∀ᵐ t ∂volume.restrict (Ioi b), vB t = vT t ∧ dB t = dT t) ∧
              (∫ t, ‖vB t‖ ^ p.val ∂volume) =
                2 * ∫ t, ‖vT t‖ ^ p.val ∂volume ∧
              (∫ t, ‖dB t‖ ^ p.dual.val ∂volume) =
                2 * ∫ t, ‖dT t‖ ^ p.dual.val ∂volume ∧
              (∀ (x : PParabolic.FunctionSpaces.DirichletSpace hn p ho hbD)
                (φ : ℝ → ℝ) (_hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
                (_hc : HasCompactSupport φ),
                (∫ t, (PParabolic.FunctionSpaces.DirichletSpace.valueToDual
                  (PParabolic.old_energy_exponent_bridge hn hp2) (vB t)) x * deriv φ t
                  ∂volume) = -(∫ t, (dB t) x * φ t ∂volume))) := by
  let hp := PParabolic.old_energy_exponent_bridge hn hp2
  let X := PParabolic.FunctionSpaces.DirichletSpace hn p ho hbD
  let j : X →L[ℝ] StrongDual ℝ X := PParabolic.FunctionSpaces.DirichletSpace.valueToDual hp
  let J : X →L[ℝ] PParabolic.FunctionSpaces.ValueLp D :=
    PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap hp
  have hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X) :=
    PParabolic.FunctionSpaces.DirichletSpace.surjective_inclusionInDoubleDual
  obtain ⟨d, hpair, hnorm, vR, dR, hvR, hderivFamily, hterminal⟩ :=
    PParabolic.FunctionSpaces.Internal.Evolution.exists_terminal_zero_extension_of_rayCutoff p hp2 b j v hv hX L hweak
  refine ⟨d, hpair, hnorm, vR, dR, hvR, hderivFamily, ?_⟩
  intro R hR
  obtain ⟨T, htop, vT, dT, hvTray, hdTray, hvNorm, hdNorm, hdist,
    houtside, hstrip⟩ := hterminal R hR
  have hposR : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.rayVolume b, 0 ≤ J (vR R t) := by
    have hηv : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.rayVolume b,
        0 ≤ PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff b R t • J (v t) := by
      filter_upwards [hnonneg] with t ht
      apply smul_nonneg _ ht
      unfold PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff
      linarith [Real.smoothTransition.le_one ((t - (b + R)) / R)]
    filter_upwards [hηv, hvR R hR] with t ht hv'
    rw [hv', map_smul]
    exact ht
  have hposTray : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.rayVolume b, 0 ≤ J (vT t) := by
    filter_upwards [hposR, hvTray] with t ht heq
    rw [heq]
    exact ht
  have hposOnRay : ∀ᵐ t ∂volume, t ∈ Ioi b → 0 ≤ J (vT t) := by
    exact (ae_restrict_iff' measurableSet_Ioi).mp hposTray
  have hzeroValueIoi : ∀ᵐ t ∂volume, t ∉ Ioi b → vT t = 0 := by
    filter_upwards [houtside] with t ht hnot
    have hnotI : t ∉ Ioo b T := by
      intro h
      exact hnot h.1
    exact (ht hnotI).1
  have hzeroDualIoi : ∀ᵐ t ∂volume, t ∉ Ioi b → dT t = 0 := by
    filter_upwards [houtside] with t ht hnot
    have hnotI : t ∉ Ioo b T := by
      intro h
      exact hnot h.1
    exact (ht hnotI).2
  have hposFull : ∀ᵐ t ∂volume, 0 ≤ J (vT t) := by
    filter_upwards [hposOnRay, hzeroValueIoi] with t hp ht
    by_cases htb : t ∈ Ioi b
    · exact hp htb
    · rw [ht htb]
      simp
  have hstripV : ∀ᵐ t ∂volume, t ∈ Ioo (b + 2 * R) T → vT t = 0 := by
    have h := (ae_restrict_iff' measurableSet_Ioo).mp hstrip
    filter_upwards [h] with t ht
    intro hmem
    exact (ht hmem).1
  have hstripD : ∀ᵐ t ∂volume, t ∈ Ioo (b + 2 * R) T → dT t = 0 := by
    have h := (ae_restrict_iff' measurableSet_Ioo).mp hstrip
    filter_upwards [h] with t ht
    intro hmem
    exact (ht hmem).2
  have htailV : ∀ᵐ t ∂volume, b + 2 * R < t → vT t = 0 := by
    filter_upwards [hstripV, houtside] with t hs ho ht
    by_cases htT : t < T
    · exact hs ⟨ht, htT⟩
    · have hnot : t ∉ Ioo b T := by
        intro h
        exact (not_lt_of_ge (le_of_not_gt htT)) h.2
      exact (ho hnot).1
  have htailD : ∀ᵐ t ∂volume, b + 2 * R < t → dT t = 0 := by
    filter_upwards [hstripD, houtside] with t hs ho ht
    by_cases htT : t < T
    · exact hs ⟨ht, htT⟩
    · have hnot : t ∉ Ioo b T := by
        intro h
        exact (not_lt_of_ge (le_of_not_gt htT)) h.2
      exact (ho hnot).2
  have hsupportV : ∀ᵐ t ∂volume,
      t ∉ Icc (b - 2 * R) (b + 2 * R) →
        bottomReflectValue b (vT : ℝ → X) t = 0 := by
    have hleft :=
      (volume.measurePreserving_sub_left (2 * b)).quasiMeasurePreserving.ae htailV
    filter_upwards [htailV, hleft] with t hright hreflect hout
    have hout' : t < b - 2 * R ∨ b + 2 * R < t := by
      rcases lt_or_ge t (b - 2 * R) with hlo | hlow
      · exact Or.inl hlo
      · apply Or.inr
        apply lt_of_not_ge
        intro hupper
        exact hout ⟨hlow, hupper⟩
    by_cases htb : t < b
    · rcases hout' with hlo | hhi
      · have harg : b + 2 * R < 2 * b - t := by linarith
        simp [bottomReflectValue, htb, hreflect harg]
      · have hle : t ≤ b + 2 * R := by linarith
        exact False.elim ((not_lt_of_ge hle) hhi)
    · have hbt' : b ≤ t := le_of_not_gt htb
      rcases hout' with hlo | hhi
      · have hge : b - 2 * R < t := by linarith
        linarith
      · simp [bottomReflectValue, htb, hright hhi]
  have hsupportD : ∀ᵐ t ∂volume,
      t ∉ Icc (b - 2 * R) (b + 2 * R) →
        bottomReflectDual b (dT : ℝ → StrongDual ℝ X) t = 0 := by
    have hleft :=
      (volume.measurePreserving_sub_left (2 * b)).quasiMeasurePreserving.ae htailD
    filter_upwards [htailD, hleft] with t hright hreflect hout
    have hout' : t < b - 2 * R ∨ b + 2 * R < t := by
      rcases lt_or_ge t (b - 2 * R) with hlo | hlow
      · exact Or.inl hlo
      · apply Or.inr
        apply lt_of_not_ge
        intro hupper
        exact hout ⟨hlow, hupper⟩
    by_cases htb : t < b
    · rcases hout' with hlo | hhi
      · have harg : b + 2 * R < 2 * b - t := by linarith
        simp [bottomReflectDual, htb, hreflect harg]
      · have hle : t ≤ b + 2 * R := by linarith
        exact False.elim ((not_lt_of_ge hle) hhi)
    · have hbt' : b ≤ t := le_of_not_gt htb
      rcases hout' with hlo | hhi
      · have hge : b - 2 * R < t := by linarith
        linarith
      · simp [bottomReflectDual, htb, hright hhi]
  have hpowV : Integrable (fun t => ‖vT t‖ ^ p.val) volume := by
    simpa only [p.q_toReal] using
      (Lp.memLp vT).integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
  have hpowD : Integrable (fun t => ‖dT t‖ ^ p.dual.val) volume := by
    simpa only [p.dual.q_toReal] using
      (Lp.memLp dT).integrable_norm_rpow p.dual.q_ne_zero p.dual.q_lt_top.ne
  let vB : ℝ → X := bottomReflectValue b (vT : ℝ → X)
  let dB : ℝ → StrongDual ℝ X :=
    bottomReflectDual b (dT : ℝ → StrongDual ℝ X)
  have hvB : MemLp vB p.q volume :=
    bottom_reflect_memLp b p.q _ (Lp.memLp vT)
  have hdB : MemLp dB p.dual.q volume :=
    bottom_reflect_memLp_dual b p.dual.q _ (Lp.memLp dT)
  have hposB : ∀ᵐ t ∂volume, 0 ≤ J (vB t) := by
    have hposReflect := bottom_reflect_nonneg b (fun t => J (vT t)) hposFull
    filter_upwards [hposReflect] with t ht
    have heq : J (vB t) = bottomReflectValue b (fun s => J (vT s)) t := by
      by_cases htb : t < b <;>
        simp [vB, bottomReflectValue, htb, J]
    rw [heq]
    exact ht
  have hzeroVOutside : ∀ᵐ t ∂volume, t ∉ Ioi b → (vT : ℝ → X) t = 0 :=
    hzeroValueIoi
  have hzeroDOutside : ∀ᵐ t ∂volume,
      t ∉ Ioi b → (dT : ℝ → StrongDual ℝ X) t = 0 := hzeroDualIoi
  have hvFactor := bottom_reflect_integral_norm_rpow
    b (vT : ℝ → X) p.val p.pos hpowV hzeroVOutside
  have hdFactor := bottom_reflect_integral_norm_rpow
    b (dT : ℝ → StrongDual ℝ X) p.dual.val p.dual.pos hpowD hzeroDOutside
  have hdFactor' : (∫ t, ‖dB t‖ ^ p.dual.val ∂volume) =
      2 * ∫ t, ‖dT t‖ ^ p.dual.val ∂volume := by
    have hnormAE : (fun t => ‖dB t‖ ^ p.dual.val) =ᵐ[volume]
        (fun t => ‖bottomReflectValue b (dT : ℝ → StrongDual ℝ X) t‖ ^ p.dual.val) := by
      filter_upwards with t
      by_cases ht : t < b <;>
        simp [dB, bottomReflectDual, bottomReflectValue, ht]
    calc
      _ = ∫ t, ‖bottomReflectValue b (dT : ℝ → StrongDual ℝ X) t‖ ^ p.dual.val
          ∂volume := integral_congr_ae hnormAE
      _ = 2 * ∫ t, ‖dT t‖ ^ p.dual.val ∂volume := hdFactor
  have hrayAgree : ∀ᵐ t ∂volume.restrict (Ioi b), vB t = vT t ∧ dB t = dT t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change b < t at ht
    have hnot : ¬ t < b := by linarith
    simp [vB, dB, bottomReflectValue, bottomReflectDual, hnot]
  have hbt : b < T := by linarith [htop]
  have hprimitive := bottom_reflection_primitive p b T hbt j
    (vT : ℝ → X) (dT : ℝ → StrongDual ℝ X) (Lp.memLp vT) (Lp.memLp dT) hX
    (fun x φ hφ hc hs => hdist x φ hφ hc hs)
  rcases hprimitive with ⟨U, hU, hinc⟩
  have hdSub : MemLp
      (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => (dT : ℝ → StrongDual ℝ X) t.val)
      p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    have h := (Lp.memLp dT).mono_measure (Measure.restrict_le_self (s := Ioo b T))
    rw [← map_comap_subtype_coe measurableSet_Ioo,
      (MeasurableEmbedding.subtype_coe measurableSet_Ioo).memLp_map_measure_iff] at h
    exact h
  have hdInt : Integrable
      (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => (dT : ℝ → StrongDual ℝ X) t.val)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    hdSub.integrable p.dual.q_one_lt.le
  have hdistribution : ∀ (x : X) (φ : ℝ → ℝ)
      (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ),
      tsupport φ ⊆ Ioo (2 * b - T) T →
      (∫ t, (j (bottomReflectValue b (vT : ℝ → X) t)) x * deriv φ t ∂volume) =
        -(∫ t, (bottomReflectDual b (dT : ℝ → StrongDual ℝ X) t) x *
          φ t ∂volume) := by
    intro x φ hφ hc hs
    exact bottom_reflection_test_identity b T hbt j
      (vT : ℝ → X) (dT : ℝ → StrongDual ℝ X) U hdInt hU hinc hφ hc hs x
  have hpointV (t : ℝ) : vB t = if t < b then vT (2 * b - t) else vT t := rfl
  have hpointD (t : ℝ) : dB t = if t < b then -dT (2 * b - t) else dT t := rfl
  have hdistributionAll : ∀ (x : X) (φ : ℝ → ℝ)
      (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ),
      (∫ t, (j (vB t)) x * deriv φ t ∂volume) =
        -(∫ t, (dB t) x * φ t ∂volume) := by
    intro x φ hφ hc
    have hgap : 0 < T - (b + 2 * R) := by linarith [htop]
    obtain ⟨χ, hχ, hχc, hχsupport, hplateau⟩ :=
      exists_compact_test_plateau
        (a := 2 * b - T)
        (l := b - 2 * R - (T - (b + 2 * R)) / 2)
        (u := b + 2 * R + (T - (b + 2 * R)) / 2) (c := T)
        (by nlinarith [hgap, htop])
        (by nlinarith [hR, hgap])
        (by nlinarith [hgap])
    let ψ : ℝ → ℝ := fun t => χ t * φ t
    have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := by
      dsimp [ψ]
      exact hχ.mul hφ
    have hψc : HasCompactSupport ψ := by
      dsimp [ψ]
      exact hχc.mul_right
    have hψsupport : tsupport ψ ⊆ Ioo (2 * b - T) T := by
      exact tsupport_mul_subset_left.trans hχsupport
    have hcore : Icc (b - 2 * R) (b + 2 * R) ⊆
        Ioo (b - 2 * R - (T - (b + 2 * R)) / 2)
          (b + 2 * R + (T - (b + 2 * R)) / 2) := by
      intro t ht
      constructor <;> nlinarith [ht.1, ht.2, hgap]
    have hχone (t : ℝ) (ht : t ∈ Icc (b - 2 * R) (b + 2 * R)) : χ t = 1 :=
      hplateau t ⟨(hcore ht).1.le, (hcore ht).2.le⟩
    have hψvalue (t : ℝ) (ht : t ∈ Icc (b - 2 * R) (b + 2 * R)) : ψ t = φ t := by
      simp [ψ, hχone t ht]
    have hψderiv (t : ℝ) (ht : t ∈ Icc (b - 2 * R) (b + 2 * R)) :
        deriv ψ t = deriv φ t := by
      have ht' : b - 2 * R - (T - (b + 2 * R)) / 2 < t ∧
          t < b + 2 * R + (T - (b + 2 * R)) / 2 := hcore ht
      have heχ : χ =ᶠ[𝓝 t] fun _ => 1 := by
        filter_upwards [Ioo_mem_nhds ht'.1 ht'.2] with s hs
        exact hplateau s ⟨hs.1.le, hs.2.le⟩
      have heψ : ψ =ᶠ[𝓝 t] φ := by
        filter_upwards [heχ] with s hs
        simp [ψ, hs]
      simpa using heψ.deriv_eq
    have hleftCompare :
        (∫ t, (j (vB t)) x * deriv φ t ∂volume) =
          ∫ t, (j (vB t)) x * deriv ψ t ∂volume := by
      apply integral_congr_ae
      filter_upwards [hsupportV] with t ht
      by_cases hcoret : t ∈ Icc (b - 2 * R) (b + 2 * R)
      · rw [hψderiv t hcoret]
      · have hzero : vB t = 0 := by simpa [vB] using ht hcoret
        rw [hzero]
        simp
    have hrightCompare :
        (∫ t, (dB t) x * φ t ∂volume) =
          ∫ t, (dB t) x * ψ t ∂volume := by
      apply integral_congr_ae
      filter_upwards [hsupportD] with t ht
      by_cases hcoret : t ∈ Icc (b - 2 * R) (b + 2 * R)
      · rw [hψvalue t hcoret]
      · have hzero : dB t = 0 := by simpa [dB] using ht hcoret
        rw [hzero]
        simp
    have hψweak := hdistribution x ψ hψ hψc hψsupport
    calc
      _ = ∫ t, (j (vB t)) x * deriv ψ t ∂volume := hleftCompare
      _ = -(∫ t, (dB t) x * ψ t ∂volume) := hψweak
      _ = -(∫ t, (dB t) x * φ t ∂volume) := by rw [hrightCompare]
  refine ⟨T, htop, vT, dT, hvTray, hdTray, hvNorm, hdNorm, vB, dB,
    hpointV, hpointD, hvB, hdB, hposB, ?_, hrayAgree, hvFactor, hdFactor',
    hdistributionAll⟩
  filter_upwards [hsupportV, hsupportD] with t hv hd hout
  exact ⟨hv hout, hd hout⟩

end PParabolic.FunctionSpaces.DirichletSpace

end
