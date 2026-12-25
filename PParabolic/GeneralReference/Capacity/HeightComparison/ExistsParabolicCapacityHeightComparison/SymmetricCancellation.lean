/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
import PParabolic.FunctionSpaces.TimeDependent.SymmetricConvolution
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving
import Mathlib.MeasureTheory.Integral.Prod

public import PParabolic.Analysis.Euclidean
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! Proof-specific finite-window cancellation for a symmetric temporal convolution. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set MeasureTheory Filter ContinuousLinearMap
open scoped ENNReal Topology Convolution

namespace PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison

private theorem deriv_tsupport_subset (k : ℝ → ℝ) :
    tsupport (deriv k) ⊆ tsupport k := by
  change tsupport (fun t : ℝ => fderiv ℝ k t (1 : ℝ)) ⊆ tsupport k
  exact tsupport_fderiv_apply_subset (𝕜 := ℝ) (f := k) (v := (1 : ℝ))

private theorem kernel_nonzero_mem_window
    (k : ℝ → ℝ) (ε : ℝ) (hksupp : tsupport k ⊆ Ioo (-ε) ε)
    {s : ℝ} (hs : k s ≠ 0) : -ε < s ∧ s < ε := by
  have hmem : s ∈ tsupport k := subset_tsupport k (Function.mem_support.mpr hs)
  exact hksupp hmem

private theorem deriv_nonzero_mem_window
    (k : ℝ → ℝ) (ε : ℝ) (hksupp : tsupport k ⊆ Ioo (-ε) ε)
    {s : ℝ} (hs : deriv k s ≠ 0) : -ε < s ∧ s < ε := by
  have hmem : s ∈ tsupport (deriv k) :=
    subset_tsupport (deriv k) (Function.mem_support.mpr hs)
  exact hksupp (deriv_tsupport_subset k hmem)

private theorem double_convolution_derivative_eq_of_eq_on_window
    (f g k : ℝ → ℝ) (ε t : ℝ)
    (hksupp : tsupport k ⊆ Ioo (-ε) ε)
    (hEq : ∀ u, t - 2*ε ≤ u → u ≤ t + 2*ε → f u = g u) :
    (∫ v : ℝ, (∫ u : ℝ, f u * k (v-u)) * deriv k (t-v)) =
      (∫ v : ℝ, (∫ u : ℝ, g u * k (v-u)) * deriv k (t-v)) := by
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun v => by
    by_cases hv : deriv k (t-v) = 0
    · simp [hv]
    · have htv := deriv_nonzero_mem_window k ε hksupp hv
      have hinner : (∫ u : ℝ, f u * k (v-u)) =
          (∫ u : ℝ, g u * k (v-u)) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun u => by
          by_cases hu : k (v-u) = 0
          · simp [hu]
          · have huv := kernel_nonzero_mem_window k ε hksupp hu
            have hwindow : t - 2*ε ≤ u ∧ u ≤ t + 2*ε := by
              constructor <;> linarith
            change f u * k (v-u) = g u * k (v-u)
            rw [hEq u hwindow.1 hwindow.2]
      change (∫ u : ℝ, f u * k (v-u)) * deriv k (t-v) =
        (∫ u : ℝ, g u * k (v-u)) * deriv k (t-v)
      rw [hinner]

/- The carrier-level theorem below packages the preceding support lemmas. -/

/-- A bounded finite-time truncation cancels against the time
derivative of its literal symmetric double convolution, with pointwise kernel
bounds and the exact terminal support collar. -/
theorem symmetric_finite_time_cancellation {n : ℕ}
    (D : Set (Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (F : Space n × ℝ → ℝ) (hF : AEStronglyMeasurable F
      ((volume.restrict D).prod (volume : Measure ℝ)))
    (M : ℝ) (hM : 0 ≤ M)
    (hFbound : ∀ x ∈ D, ∀ t, |F (x,t)| ≤ M)
    (hFsections : ∀ x ∈ D,
      AEStronglyMeasurable (fun t : ℝ => F (x,t)) volume)
    (A R ε : ℝ) (_hAR : A ≤ R) (_hε : 0 < ε)
    (k : ℝ → ℝ) (hk : ContDiff ℝ (⊤ : ℕ∞) k)
    (hkc : HasCompactSupport k)
    (hksupp : tsupport k ⊆ Ioo (-ε) ε)
    (hknonneg : ∀ t, 0 ≤ k t)
    (hkmass : ∫ t, k t = 1)
    (heven : ∀ t, k (-t) = k t) :
    let X : Measure (Space n × ℝ) :=
      (volume.restrict D).prod (volume : Measure ℝ)
    let F_R : Space n × ℝ → ℝ := fun z =>
      (Icc A R).indicator (fun t => F (z.1,t)) z.2
    let JF : Space n × ℝ → ℝ := fun z =>
      ∫ v : ℝ, (∫ u : ℝ, F (z.1,u) * k (v-u)) * deriv k (z.2-v)
    let JF_R : Space n × ℝ → ℝ := fun z =>
      ∫ v : ℝ, (∫ u : ℝ, F_R (z.1,u) * k (v-u)) * deriv k (z.2-v)
    Integrable (fun z => F_R z * JF_R z) X ∧
      (∫ z, F_R z * JF_R z ∂X) = 0 ∧
      (∀ x ∈ D, ∀ t, |JF (x,t)| ≤ M * ∫ s, |deriv k s|) ∧
      (∀ x ∈ D, ∀ t, |JF_R (x,t)| ≤ M * ∫ s, |deriv k s|) ∧
      (∀ x ∈ D, ∀ t, A + 2*ε ≤ t → t ≤ R - 2*ε →
        JF_R (x,t) = JF (x,t)) ∧
      (∀ (_hFbelow : ∀ x ∈ D, ∀ s, s < A → F (x,s) = 0),
        ∀ x ∈ D, ∀ t, t ≤ R - 2*ε → JF_R (x,t) = JF (x,t)) := by
  classical
  dsimp only
  let μD : Measure (Space n) := volume.restrict D
  let X : Measure (Space n × ℝ) := μD.prod volume
  let F_R : Space n × ℝ → ℝ := fun z =>
    (Icc A R).indicator (fun t => F (z.1,t)) z.2
  let JF : Space n × ℝ → ℝ := fun z =>
    ∫ v : ℝ, (∫ u : ℝ, F (z.1,u) * k (v-u)) * deriv k (z.2-v)
  let JF_R : Space n × ℝ → ℝ := fun z =>
    ∫ v : ℝ, (∫ u : ℝ, F_R (z.1,u) * k (v-u)) * deriv k (z.2-v)
  have hDmeas : MeasurableSet D := hD.measurableSet
  have hFRmeas : AEStronglyMeasurable F_R X := by
    change AEStronglyMeasurable ((Prod.snd ⁻¹' Icc A R).indicator F) X
    exact hF.indicator (measurable_snd measurableSet_Icc)
  have hCFRmeas := PParabolic.FunctionSpaces.Internal.Evolution.aestronglyMeasurable_time_convolution μD F_R hFRmeas k hk.continuous
  have hJFRmeas := PParabolic.FunctionSpaces.Internal.Evolution.aestronglyMeasurable_time_convolution μD
    (fun z => ∫ s : ℝ, F_R (z.1,s) * k (z.2-s)) hCFRmeas (deriv k)
    (hk.continuous_deriv (by norm_num))
  have hprodmeas : AEStronglyMeasurable (fun z => F_R z * JF_R z) X := by
    exact hFRmeas.mul hJFRmeas
  have hXmem : ∀ᵐ z ∂X, z.1 ∈ D := by
    have hμmem : ∀ᵐ x ∂μD, x ∈ D := ae_restrict_mem hDmeas
    exact (Measure.quasiMeasurePreserving_fst
      (μ := μD) (ν := (volume : Measure ℝ))).ae hμmem
  have hJFbound (x : Space n) (hx : x ∈ D) (t : ℝ) :
      |JF (x,t)| ≤ M * ∫ s, |deriv k s| := by
    have hsec := hFsections x hx
    have hsecBound (s : ℝ) : |F (x,s)| ≤ M := hFbound x hx s
    exact PParabolic.FunctionSpaces.Internal.Evolution.abs_double_convolution_derivative_le (fun s => F (x,s)) hsec M
      hsecBound k hk hkc hknonneg hkmass t
  have hJF_R_bound (x : Space n) (hx : x ∈ D) (t : ℝ) :
      |JF_R (x,t)| ≤ M * ∫ s, |deriv k s| := by
    have hsec : AEStronglyMeasurable
        ((Icc A R).indicator (fun s => F (x,s))) volume :=
      (hFsections x hx).indicator measurableSet_Icc
    have hsecBound (s : ℝ) :
        |(Icc A R).indicator (fun s => F (x,s)) s| ≤ M := by
      by_cases hs : s ∈ Icc A R
      · rw [indicator_of_mem hs]
        exact hFbound x hx s
      · rw [indicator_of_notMem hs, abs_zero]
        exact hM
    simpa only [JF_R] using
      PParabolic.FunctionSpaces.Internal.Evolution.abs_double_convolution_derivative_le
        ((Icc A R).indicator (fun s => F (x,s))) hsec M hsecBound
        k hk hkc hknonneg hkmass t
  have hS : MeasurableSet (Set.univ ×ˢ Icc A R : Set (Space n × ℝ)) :=
    MeasurableSet.univ.prod measurableSet_Icc
  let S : Set (Space n × ℝ) := Set.univ ×ˢ Icc A R
  have hμDfinite : IsFiniteMeasure μD :=
    isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  have hμIfinite : IsFiniteMeasure (volume.restrict (Icc A R)) :=
    isFiniteMeasure_restrict.mpr (Metric.isBounded_Icc A R).measure_lt_top.ne
  have hXrestrict : X.restrict S = μD.prod (volume.restrict (Icc A R)) := by
    rw [← Measure.prod_restrict]
    simp
  have hXfinite : IsFiniteMeasure (X.restrict S) := by
    rw [hXrestrict]
    infer_instance
  have hboundprod : ∀ᵐ z ∂X.restrict S,
      ‖F_R z * JF_R z‖ ≤ M * (M * ∫ s, |deriv k s|) := by
    filter_upwards [hXmem.filter_mono (ae_mono Measure.restrict_le_self)] with z hz
    have hFt : |F_R z| ≤ M := by
      by_cases ht : z.2 ∈ Icc A R
      · rw [show F_R z = F (z.1,z.2) by simp [F_R, ht]]
        exact hFbound z.1 hz z.2
      · rw [show F_R z = 0 by simp [F_R, ht], abs_zero]
        exact hM
    have hJt := hJF_R_bound z.1 hz z.2
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul hFt hJt (abs_nonneg _) hM
  have hGmem : MemLp (fun z => F_R z * JF_R z) 1 (X.restrict S) := by
    apply MemLp.of_bound (hprodmeas.mono_measure (Measure.restrict_le_self))
      (M * (M * ∫ s, |deriv k s|)) hboundprod
  have hGonS : Integrable (fun z => F_R z * JF_R z) (X.restrict S) :=
    memLp_one_iff_integrable.mp hGmem
  have hGzeroOutside : S.indicator (fun z => F_R z * JF_R z) =
      (fun z => F_R z * JF_R z) := by
    funext z
    by_cases hz : z ∈ S
    · exact indicator_of_mem hz _
    · rw [indicator_of_notMem hz]
      have ht : z.2 ∉ Icc A R := by
        simpa only [S, mem_prod, mem_univ, true_and] using hz
      have hzero : F_R z = 0 := by simp [F_R, ht]
      simp [hzero]
  have hGint : Integrable (fun z => F_R z * JF_R z) X := by
    have hh : Integrable (S.indicator (fun z => F_R z * JF_R z)) X :=
      (integrable_indicator_iff hS).2 hGonS
    rw [hGzeroOutside] at hh
    exact hh
  have htimezero : ∀ᵐ x ∂μD,
      (∫ t : ℝ, F_R (x,t) * JF_R (x,t)) = 0 := by
    filter_upwards [ae_restrict_mem hDmeas] with x hx
    have hfsec : AEStronglyMeasurable (fun t : ℝ => F (x,t)) volume :=
      hFsections x hx
    have hbsec : ∀ t, |F (x,t)| ≤ M := fun t => hFbound x hx t
    have hcancel := PParabolic.FunctionSpaces.Evolution.integral_symmetric_derivative_pairing_eq_zero
      (fun t => F (x,t)) k hfsec M A R hM hbsec hk hkc hknonneg heven
    simpa only [F_R, JF_R, Set.indicator_apply, mem_Icc] using hcancel
  have hintegralzero : (∫ z, F_R z * JF_R z ∂X) = 0 := by
    rw [integral_prod _ hGint]
    rw [integral_congr_ae htimezero]
    simp
  have hwindow (x : Space n) (hx : x ∈ D) (t : ℝ)
      (htA : A + 2*ε ≤ t) (htR : t ≤ R - 2*ε) :
      JF_R (x,t) = JF (x,t) := by
    have hEq : ∀ u, t - 2*ε ≤ u → u ≤ t + 2*ε →
        F (x,u) = (Icc A R).indicator (fun s => F (x,s)) u := by
      intro u huL huR
      have huA : A ≤ u := by linarith
      have huR' : u ≤ R := by linarith
      have huIcc : u ∈ Icc A R := ⟨huA, huR'⟩
      rw [indicator_of_mem huIcc]
    exact (double_convolution_derivative_eq_of_eq_on_window
      (fun s => F (x,s)) (fun s => (Icc A R).indicator (fun u => F (x,u)) s)
      k ε t hksupp hEq).symm
  have hbelow (hFbelow : ∀ x ∈ D, ∀ s, s < A → F (x,s) = 0)
      (x : Space n) (hx : x ∈ D) (t : ℝ) (htR : t ≤ R-2*ε) :
      JF_R (x,t) = JF (x,t) := by
    have hEq : ∀ u, t - 2*ε ≤ u → u ≤ t + 2*ε →
        F (x,u) = (Icc A R).indicator (fun s => F (x,s)) u := by
      intro u _huL huR
      by_cases huA : u < A
      · have hnot : u ∉ Icc A R := by
          intro huIcc
          exact (not_le_of_gt huA) huIcc.1
        rw [hFbelow x hx u huA, indicator_of_notMem hnot]
      · have huAl : A ≤ u := le_of_not_gt huA
        have huRu : u ≤ R := by linarith
        have huIcc : u ∈ Icc A R := ⟨huAl, huRu⟩
        rw [indicator_of_mem huIcc]
    exact (double_convolution_derivative_eq_of_eq_on_window
      (fun s => F (x,s)) (fun s => (Icc A R).indicator (fun u => F (x,u)) s)
      k ε t hksupp hEq).symm
  refine ⟨hGint, hintegralzero, ?_, ?_, ?_, ?_⟩
  · intro x hx t
    exact hJFbound x hx t
  · intro x hx t
    exact hJF_R_bound x hx t
  · exact hwindow
  · exact hbelow

end PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison

end
