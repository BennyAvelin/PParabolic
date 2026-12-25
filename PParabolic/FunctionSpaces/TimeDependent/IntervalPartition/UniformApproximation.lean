/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
public import PParabolic.FunctionSpaces.TimeDependent.TimeAverageApproximation
import PParabolic.FunctionSpaces.TimeDependent.IntervalPartition.Banach
import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.FundamentalTheorem

/-! Quantitative approximation by uniform time-cell averages for paths with an integrable distributional derivative. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace PParabolic.FunctionSpaces.Internal.Evolution

private def uniformPartition {b T : ℝ} (hbt : b < T) {N : ℕ} (hN : 0 < N) :
    PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.Partition b T hbt := by
  classical
  refine {
    Cell := Fin N
    cellCountable := inferInstance
    left := fun k => PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.castSucc
    right := fun k => PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.succ
    positive := fun k => PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_castSucc_lt_succ hbt hN k
    disjoint := ?_
    cover := ?_ }
  · intro i j hij
    exact PParabolic.FunctionSpaces.Internal.Evolution.pairwiseDisjoint_uniformTime_cell hbt hN hij
  · exact Eventually.of_forall fun t => ⟨PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hN t,
      PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_mem hbt hN t⟩

private theorem eLpNorm_uniform_average_norm_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (p : PParabolic.Exponent) {b T : ℝ} (hbt : b < T) {N : ℕ} (hN : 0 < N)
    (f : PParabolic.FunctionSpaces.Evolution.Time b T → E)
    (hf : MemLp f p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    eLpNorm (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt hN
      (fun t => ‖f t‖)) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
      eLpNorm (fun t => ‖f t‖) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  classical
  let : Fact (1 ≤ p.q) := ⟨p.q_one_lt.le⟩
  let P := uniformPartition hbt hN
  let g : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun t => ‖f t‖
  have hg : MemLp g p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := hf.norm
  let gLp : Lp ℝ p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := hg.toLp g
  obtain ⟨E, hE, _⟩ :=
    PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.existsUnique_interval_average_family
      (X := ℝ) hbt p.q p.q_lt_top.ne
  have hcellAll : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ∀ k : Fin N, ∀ _ : t ∈ PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.cell P k,
        (E P gLp) t = (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.length P k)⁻¹ •
          ∫ s in PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.cell P k,
            gLp s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
    exact ae_all_iff.mpr fun k => (hE.2.1 P gLp k).2.1
  have hEq :
      (fun t => (E P gLp : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) t) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure b T]
      PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt hN g := by
    filter_upwards [hcellAll] with t hcells
    let k : Fin N := PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hN t
    have hk : t ∈ PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.cell P k := by
      change t ∈ PParabolic.FunctionSpaces.Internal.Evolution.timeSlice
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.castSucc)
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.succ)
      exact PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_mem hbt hN t
    have hpoint := hcells k hk
    change (E P gLp) t = PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hN
      (fun i => PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hbt hN g i) t
    rw [PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile_eq_on_cell hbt hN
      (fun i => PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hbt hN g i) k t hk]
    rw [hpoint]
    have hlen : PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.length P k =
        PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T N := by
      exact PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_succ_sub hbt hN k
    rw [hlen]
    unfold PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage
    congr 1
    change (∫ s in PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.cell P k,
        gLp s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      ∫ s in PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.cell P k,
        g s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T
    apply integral_congr_ae
    exact hg.coeFn_toLp.restrict
  have hcontract : ‖E P gLp‖ ≤ ‖gLp‖ := by
    calc
      _ ≤ ‖E P‖ * ‖gLp‖ := (E P).le_opNorm gLp
      _ ≤ 1 * ‖gLp‖ := mul_le_mul_of_nonneg_right (hE.1 P) (norm_nonneg _)
      _ = _ := one_mul _
  calc
    _ = eLpNorm (E P gLp) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
      eLpNorm_congr_ae hEq.symm
    _ = ‖E P gLp‖ₑ := (Lp.enorm_def (E P gLp)).symm
    _ ≤ ‖gLp‖ₑ := by rw [enorm_le_iff_norm_le]; exact hcontract
    _ = eLpNorm g p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
      Lp.enorm_toLp hg

/-- The literal uniform Bochner cell averages converge to the input in `L^p`,
with the exact mesh coefficient and the source weak-derivative premise. -/
theorem eLpNorm_uniformTimeAverageProfile_sub_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (r : PParabolic.Exponent) {b T : ℝ} (hbt : b < T) {N : ℕ} (hN : 0 < N)
    (v vprime : PParabolic.FunctionSpaces.Evolution.Time b T → E)
    (hv : MemLp v r.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hvprime : MemLp vprime r.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hder : ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo b T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T,
        deriv φ t.val • v t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T,
          φ t.val • vprime t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    eLpNorm (fun t => PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt hN v t - v t)
        r.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
      ENNReal.ofReal (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T N) *
        eLpNorm vprime r.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  let μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b T
  let h := PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T N
  let g : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun t => ‖vprime t‖
  have hvInt : Integrable v μ := hv.integrable r.q_one_lt.le
  have hvprimeInt : Integrable vprime μ := hvprime.integrable r.q_one_lt.le
  obtain ⟨U, _hUac, hUae, hUinc⟩ :=
    PParabolic.FunctionSpaces.Internal.Evolution.exists_absolutelyContinuous_representative_of_vector_test r hbt v vprime hv hvprime hder
  have hcellVar (k : Fin N) (s t : PParabolic.FunctionSpaces.Evolution.Time b T)
      (hs : s ∈ PParabolic.FunctionSpaces.Internal.Evolution.timeSlice
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.castSucc)
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.succ))
      (ht : t ∈ PParabolic.FunctionSpaces.Internal.Evolution.timeSlice
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.castSucc)
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.succ)) :
      ‖U s.val - U t.val‖ ≤
        ∫ τ, ‖vprime τ‖ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.castSucc)
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.succ) := by
    let a := PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.castSucc
    let c := PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.succ
    by_cases hst : s.val ≤ t.val
    · have hinc0 := hUinc (PParabolic.FunctionSpaces.Evolution.Time.toClosed s)
        (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) hst
      have hinc : U t.val - U s.val =
          ∫ τ, vprime τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
            (PParabolic.FunctionSpaces.Evolution.Time.toClosed s)
            (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) := by
        simpa only [PParabolic.FunctionSpaces.Evolution.Time.Internal.toClosed_val] using hinc0
      have hseg : PParabolic.FunctionSpaces.Internal.Evolution.timeSlice
          (PParabolic.FunctionSpaces.Evolution.Time.toClosed s)
          (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) ⊆
          PParabolic.FunctionSpaces.Internal.Evolution.timeSlice a c := by
        intro τ hτ
        exact ⟨lt_trans hs.1 hτ.1, hτ.2.trans ht.2⟩
      have hInt : IntegrableOn (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T => ‖vprime τ‖)
          (PParabolic.FunctionSpaces.Internal.Evolution.timeSlice a c) μ :=
        hvprimeInt.norm.integrableOn
      have hmono := setIntegral_mono_set hInt
        (Eventually.of_forall fun τ => norm_nonneg (vprime τ))
        (Eventually.of_forall hseg)
      have hnorm := norm_integral_le_integral_norm (f := vprime)
        (μ := PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
          (PParabolic.FunctionSpaces.Evolution.Time.toClosed s)
          (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
      have hrev : U s.val - U t.val = -(U t.val - U s.val) := by abel
      rw [hrev, norm_neg, hinc]
      calc
        _ ≤ ∫ τ, ‖vprime τ‖ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
            (PParabolic.FunctionSpaces.Evolution.Time.toClosed s)
            (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) := hnorm
        _ ≤ ∫ τ, ‖vprime τ‖ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure a c := by
          change (∫ τ in PParabolic.FunctionSpaces.Internal.Evolution.timeSlice
            (PParabolic.FunctionSpaces.Evolution.Time.toClosed s) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t),
            ‖vprime τ‖ ∂μ) ≤
            ∫ τ in PParabolic.FunctionSpaces.Internal.Evolution.timeSlice a c, ‖vprime τ‖ ∂μ
          exact hmono
    · have hts : t.val ≤ s.val := le_of_not_ge hst
      have hinc0 := hUinc (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
        (PParabolic.FunctionSpaces.Evolution.Time.toClosed s) hts
      have hinc : U s.val - U t.val =
          ∫ τ, vprime τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
            (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
            (PParabolic.FunctionSpaces.Evolution.Time.toClosed s) := by
        simpa only [PParabolic.FunctionSpaces.Evolution.Time.Internal.toClosed_val] using hinc0
      have hseg : PParabolic.FunctionSpaces.Internal.Evolution.timeSlice
          (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
          (PParabolic.FunctionSpaces.Evolution.Time.toClosed s) ⊆
          PParabolic.FunctionSpaces.Internal.Evolution.timeSlice a c := by
        intro τ hτ
        exact ⟨lt_trans ht.1 hτ.1, hτ.2.trans hs.2⟩
      have hInt : IntegrableOn (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T => ‖vprime τ‖)
          (PParabolic.FunctionSpaces.Internal.Evolution.timeSlice a c) μ :=
        hvprimeInt.norm.integrableOn
      have hmono := setIntegral_mono_set hInt
        (Eventually.of_forall fun τ => norm_nonneg (vprime τ))
        (Eventually.of_forall hseg)
      have hnorm := norm_integral_le_integral_norm (f := vprime)
        (μ := PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
          (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
          (PParabolic.FunctionSpaces.Evolution.Time.toClosed s))
      rw [hinc]
      calc
        _ ≤ ∫ τ, ‖vprime τ‖ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
            (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
            (PParabolic.FunctionSpaces.Evolution.Time.toClosed s) := hnorm
        _ ≤ ∫ τ, ‖vprime τ‖ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure a c := by
          change (∫ τ in PParabolic.FunctionSpaces.Internal.Evolution.timeSlice
            (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) (PParabolic.FunctionSpaces.Evolution.Time.toClosed s),
            ‖vprime τ‖ ∂μ) ≤
            ∫ τ in PParabolic.FunctionSpaces.Internal.Evolution.timeSlice a c, ‖vprime τ‖ ∂μ
          exact hmono
  have hpoint : ∀ᵐ t ∂μ,
      ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt hN v t - v t‖ ≤
        h * PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt hN g t := by
    change ∀ᵐ t ∂μ,
      ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hN
          (fun i => PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hbt hN v i) t - v t‖ ≤
        h * PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hN
          (fun i => PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hbt hN g i) t
    filter_upwards [hUae] with t ht
    let k := PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hN t
    have htk := PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_mem hbt hN t
    have hUaeCell : ∀ᵐ s ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.castSucc)
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.succ),
        v s = U s.val := by
      exact hUae.restrict
    have hpair : ∀ᵐ s ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.castSucc)
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.succ),
        ‖v t - v s‖ ≤ ∫ τ, ‖vprime τ‖ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.castSucc)
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.succ) := by
      filter_upwards [hUaeCell,
        ae_restrict_mem (PParabolic.FunctionSpaces.Internal.Evolution.measurableSet_timeSlice _ _)]
        with s hs hmem
      rw [ht, hs]
      exact hcellVar k t s htk hmem
    let : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.castSucc)
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.succ)) := by
      unfold PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
      infer_instance
    have hpairInt : Integrable (fun s => ‖v t - v s‖)
        (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.castSucc)
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.succ)) := by
      exact ((integrable_const _).sub hvInt.integrableOn).norm
    have hpairIntegral := integral_mono_ae hpairInt
      (integrable_const (∫ τ, ‖vprime τ‖ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.castSucc)
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.succ))) hpair
    have hmass := PParabolic.FunctionSpaces.Internal.Evolution.timeSliceMeasure_real_univ
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.castSucc)
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.succ)
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_castSucc_lt_succ hbt hN k).le
    rw [PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_succ_sub] at hmass
    have hpairIntegral' :
        (∫ s, ‖v t - v s‖ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.castSucc)
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.succ)) ≤
        h * (∫ τ, ‖vprime τ‖ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.castSucc)
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.succ)) := by
      calc
        _ ≤ ∫ _s, (∫ τ, ‖vprime τ‖ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
            (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.castSucc)
            (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.succ))
            ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
              (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.castSucc)
              (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.succ) := hpairIntegral
        _ = _ := by rw [integral_const, hmass, smul_eq_mul]
    have hnormavg := PParabolic.FunctionSpaces.Internal.Evolution.norm_sub_uniformTimeAverage_le
      hbt hN hvInt k t
    have hQg := PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile_eq_on_cell hbt hN
      (fun i => PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hbt hN g i) k t htk
    calc
      _ = ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hbt hN v k - v t‖ := by
        rw [PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile_eq_on_cell hbt hN
          (fun i => PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hbt hN v i) k t htk]
      _ ≤ h⁻¹ * ∫ s, ‖v t - v s‖ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.castSucc)
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.succ) := by
        simpa only [norm_sub_rev] using hnormavg
      _ ≤ h⁻¹ * (h * ∫ τ, ‖vprime τ‖ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.castSucc)
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.succ)) := by
        exact mul_le_mul_of_nonneg_left hpairIntegral'
          (inv_nonneg.mpr (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hbt hN).le)
      _ = h * PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hbt hN g k := by
        rw [PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage, smul_eq_mul]
        change h⁻¹ * (h *
          ∫ τ, ‖vprime τ‖ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
            (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.castSucc)
            (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.succ)) =
          h * (h⁻¹ * ∫ τ, ‖vprime τ‖ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
            (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.castSucc)
            (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.succ))
        field_simp [ne_of_gt (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hbt hN)]
      _ = h * PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hN
          (fun i => PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hbt hN g i) t := by
        rw [hQg]
  have hcontract := eLpNorm_uniform_average_norm_le r hbt hN vprime hvprime
  have hpoint' : ∀ᵐ t ∂μ,
      ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt hN v t - v t‖ ≤
        h * ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt hN g t‖ := by
    filter_upwards [hpoint] with t ht
    have hnonneg : 0 ≤ PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt hN g t := by
      let k := PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hN t
      rw [PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile,
        PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile_eq_on_cell hbt hN
          (fun i => PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hbt hN g i) k t
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_mem hbt hN t),
        PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hbt hN).le)
        (integral_nonneg fun _ => norm_nonneg _)
    simpa only [Real.norm_of_nonneg hnonneg] using ht
  have hprofile :
      AEStronglyMeasurable (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile
        hbt hN v) μ :=
    (PParabolic.FunctionSpaces.Internal.Evolution.stronglyMeasurable_uniformStepProfile hbt hN
      (fun i => PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hbt hN v i)).aestronglyMeasurable
  have hbound := eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (hprofile.sub hv.aestronglyMeasurable) hpoint' r.q
  calc
    _ ≤ ENNReal.ofReal h *
        eLpNorm (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt hN g)
          r.q μ := hbound
    _ ≤ ENNReal.ofReal h * eLpNorm g r.q μ :=
      mul_le_mul_of_nonneg_left hcontract bot_le
    _ = _ := by
      rw [eLpNorm_norm vprime hvprime.aestronglyMeasurable]

end PParabolic.FunctionSpaces.Internal.Evolution
