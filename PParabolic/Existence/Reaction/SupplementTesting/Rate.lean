/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.TimeDependent.TimeAverageApproximation
public import PParabolic.FunctionSpaces.GelfandTriple.SpatialDualOperators
public import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.FundamentalTheorem
import PParabolic.FunctionSpaces.TimeDependent.IntervalPartition.Banach
import PParabolic.Equation.Evolution.SpaceTimeDualOperators
import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.ProductAndPairing
import Mathlib.Analysis.Normed.Module.DoubleDual
public import PParabolic.Equation.Evolution.CellReaction
public import PParabolic.Equation.Operator.FluxLpContinuity
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution
namespace Wiener.Evolution.SupplementTesting
end Wiener.Evolution.SupplementTesting

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.Evolution.SupplementTesting


private theorem average_contraction
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (p : PParabolic.Exponent) {b T : ℝ} (hbt : b < T) {K : ℕ} (hK : 0 < K)
    (f : PParabolic.FunctionSpaces.Evolution.Time b T → X) (hf : MemLp f p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    ∃ hQ : MemLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt hK f) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
      ‖hQ.toLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt hK f)‖ ≤ ‖hf.toLp f‖ := by
  classical
  let P : PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.Partition b T hbt := {
    Cell := Fin K
    left := fun k => PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc
    right := fun k => PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ
    positive := PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_castSucc_lt_succ hbt hK
    disjoint := by
      intro k l hkl
      apply Set.disjoint_left.mpr
      intro t hk hl
      exact hkl (((PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_eq_iff hbt hK t k).mpr hk).symm.trans
        ((PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_eq_iff hbt hK t l).mpr hl))
    cover := ae_of_all _ fun t => ⟨PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hK t, PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_mem hbt hK t⟩ }
  have hlen (k : Fin K) : PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.length P k = PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K :=
    PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_succ_sub hbt hK k
  let hQ : MemLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt hK f) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hbt hK (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hbt hK f) p.q
  obtain ⟨E,hE,_hunique⟩ := PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.existsUnique_interval_average_family
    (X := X) hbt p.q ENNReal.ofReal_ne_top
  have heq : E P (hf.toLp f) = hQ.toLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt hK f) := by
    apply Lp.ext
    have hall := ae_all_iff.mpr fun k : Fin K => (hE.2.1 P (hf.toLp f) k).2.1
    filter_upwards [hall,hQ.coeFn_toLp] with t ht hQt
    rw [hQt]
    have hv := ht (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hK t) (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_mem hbt hK t)
    rw [hlen] at hv
    refine hv.trans ?_
    unfold PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage
    congr 1
    apply integral_congr_ae
    exact hf.coeFn_toLp.filter_mono (ae_mono Measure.restrict_le_self)
  refine ⟨hQ,?_⟩
  rw [← heq]
  exact ((E P).le_of_opNorm_le (hE.1 P) (hf.toLp f)).trans_eq (one_mul _)

private theorem cell_increment_bound
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {b T : ℝ} (hbt : b < T) {K : ℕ} (hK : 0 < K)
    (U : ℝ → X) (dv : PParabolic.FunctionSpaces.Evolution.Time b T → X) (hdv : Integrable dv (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hinc : ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
      U t.val - U s.val = ∫ τ, dv τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t)
    (k : Fin K) (s t : PParabolic.FunctionSpaces.Evolution.Time b T)
    (hs : s ∈ PParabolic.FunctionSpaces.Internal.Evolution.timeSlice (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ))
    (ht : t ∈ PParabolic.FunctionSpaces.Internal.Evolution.timeSlice (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ)) :
    ‖U s.val - U t.val‖ ≤ ∫ τ, ‖dv τ‖ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ) := by
  have horder (a c : PParabolic.FunctionSpaces.Evolution.Time b T) (hac : a.val ≤ c.val)
      (ha : a ∈ PParabolic.FunctionSpaces.Internal.Evolution.timeSlice (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ))
      (hc : c ∈ PParabolic.FunctionSpaces.Internal.Evolution.timeSlice (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ)) :
      ‖U c.val - U a.val‖ ≤ ∫ τ, ‖dv τ‖ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ) := by
    have hin : U c.val - U a.val = ∫ τ, dv τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.Time.toClosed a) (PParabolic.FunctionSpaces.Evolution.Time.toClosed c) := by
      simpa only [PParabolic.FunctionSpaces.Evolution.Time.Internal.toClosed_val] using hinc (PParabolic.FunctionSpaces.Evolution.Time.toClosed a) (PParabolic.FunctionSpaces.Evolution.Time.toClosed c) hac
    rw [hin]
    apply (norm_integral_le_integral_norm _).trans
    apply integral_mono_measure
    · apply Measure.restrict_mono_set
      intro τ hτ
      exact ⟨lt_trans ha.1 hτ.1, le_trans hτ.2 hc.2⟩
    · exact Eventually.of_forall fun τ => norm_nonneg (dv τ)
    · exact hdv.norm.mono_measure Measure.restrict_le_self
  rcases le_total t.val s.val with hts | hst
  · exact horder t s hts ht hs
  · rw [norm_sub_rev]
    exact horder s t hst hs ht

private theorem average_error_pointwise
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {b T : ℝ} (hbt : b < T) {K : ℕ} (hK : 0 < K)
    (v dv : PParabolic.FunctionSpaces.Evolution.Time b T → X) (hv : Integrable v (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hdv : Integrable dv (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (U : ℝ → X) (hU : v =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T] fun t => U t.val)
    (hinc : ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
      U t.val - U s.val = ∫ τ, dv τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt hK v t - v t‖ ≤
        PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K * PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt hK (fun s => ‖dv s‖) t := by
  filter_upwards [hU] with t htU
  let k := PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hK t
  let ν := PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ)
  let : IsFiniteMeasure ν := by dsimp only [ν,PParabolic.FunctionSpaces.Evolution.timeSliceMeasure]; infer_instance
  have hti : t ∈ PParabolic.FunctionSpaces.Internal.Evolution.timeSlice (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ) :=
    PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_mem hbt hK t
  have hb : ∀ᵐ s ∂ν, ‖v t - v s‖ ≤ ∫ τ, ‖dv τ‖ ∂ν := by
    filter_upwards [hU.filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem (PParabolic.FunctionSpaces.Internal.Evolution.measurableSet_timeSlice _ _)] with s hsU hs
    rw [htU,hsU]
    exact cell_increment_bound hbt hK U dv hdv hinc k t s hti hs
  have hi : Integrable (fun s => ‖v t - v s‖) ν :=
    ((integrable_const _).sub hv.integrableOn).norm
  have hmass : ν.real univ = PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K := by
    rw [PParabolic.FunctionSpaces.Internal.Evolution.timeSliceMeasure_real_univ _ _ (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_castSucc_lt_succ hbt hK k).le,
      PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_succ_sub]
  have hbound : (∫ s, ‖v t - v s‖ ∂ν) ≤
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K * ∫ τ, ‖dv τ‖ ∂ν := by
    have hc := integral_mono_ae hi (integrable_const (∫ τ, ‖dv τ‖ ∂ν)) hb
    rw [integral_const, hmass, smul_eq_mul] at hc
    exact hc
  calc
    ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt hK v t - v t‖ =
        ‖v t - PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hbt hK v k‖ := norm_sub_rev _ _
    _ ≤ (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K)⁻¹ * ∫ s, ‖v t - v s‖ ∂ν :=
      PParabolic.FunctionSpaces.Internal.Evolution.norm_sub_uniformTimeAverage_le hbt hK hv k t
    _ ≤ (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K)⁻¹ * (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K * ∫ τ, ‖dv τ‖ ∂ν) :=
      mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hbt hK).le)
    _ = PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K * PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt hK (fun s => ‖dv s‖) t := by
      unfold PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage
      simp only [smul_eq_mul]
      rw [inv_mul_cancel_left₀ (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hbt hK).ne',
        mul_inv_cancel_left₀ (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hbt hK).ne']

/-- Source Bochner W1p data imply the coefficient-one rate; FTC is produced internally. -/
theorem _root_.PParabolic.Existence.Internal.Evolution.SupplementTesting.bochner_cell_average_rate
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (p : PParabolic.Exponent) {b T : ℝ} (hbt : b < T) {K : ℕ} (hK : 0 < K)
    (v dv : PParabolic.FunctionSpaces.Evolution.Time b T → X)
    (hv : MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) (hdv : MemLp dv p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hweak : ∀ (L : StrongDual ℝ X) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Ioo b T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, L (v t) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, L (dv t) * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    ∃ hQ : MemLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt hK v) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
      ‖hQ.toLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt hK v) - hv.toLp v‖ ≤
        PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K * ‖hdv.toLp dv‖ := by
  have hh := PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hbt hK
  have hvint := hv.integrable (Fact.out : 1 ≤ p.q)
  have hdvint := hdv.integrable (Fact.out : 1 ≤ p.q)
  obtain ⟨U,_hAC,hU,_hderiv,hinc⟩ :=
    PParabolic.FunctionSpaces.Internal.BochnerFoundations.exists_absolutelyContinuous_representative hbt hvint hdvint hweak
  obtain ⟨hN,hcontract⟩ := Wiener.Evolution.SupplementTesting.average_contraction p hbt hK (fun t => ‖dv t‖) hdv.norm
  let hQ : MemLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt hK v) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hbt hK (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hbt hK v) p.q
  let hW := hQ.sub hv
  let hB := hN.const_smul (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K)
  have hNN (t : PParabolic.FunctionSpaces.Evolution.Time b T) : 0 ≤ PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt hK (fun t => ‖dv t‖) t := by
    unfold PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage
    change 0 ≤ (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K)⁻¹ * _
    exact mul_nonneg (inv_nonneg.mpr hh.le) (integral_nonneg fun _ => norm_nonneg _)
  have hpoint := Wiener.Evolution.SupplementTesting.average_error_pointwise hbt hK v dv hvint hdvint U hU hinc
  have hle : ‖hW.toLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt hK v - v)‖ ≤
      ‖hB.toLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K • PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt hK (fun t => ‖dv t‖))‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hW.coeFn_toLp,hB.coeFn_toLp,hpoint] with t hw hb ht
    rw [hw,hb]
    change ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt hK v t - v t‖ ≤
      ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K * PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt hK (fun t => ‖dv t‖) t‖
    rw [Real.norm_of_nonneg (mul_nonneg hh.le (hNN t))]
    exact ht
  have hn : ‖hdv.norm.toLp (fun t => ‖dv t‖)‖ = ‖hdv.toLp dv‖ := by
    rw [Lp.norm_toLp, Lp.norm_toLp, eLpNorm_norm dv hdv.aestronglyMeasurable]
  refine ⟨hQ,?_⟩
  calc
    ‖hQ.toLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt hK v) - hv.toLp v‖ =
        ‖hW.toLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt hK v - v)‖ := by
      rw [MemLp.toLp_sub hQ hv]
    _ ≤ ‖hB.toLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K • PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt hK (fun t => ‖dv t‖))‖ := hle
    _ = PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K * ‖hN.toLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt hK (fun t => ‖dv t‖))‖ := by
      rw [MemLp.toLp_const_smul, norm_smul, Real.norm_of_nonneg hh.le]
    _ ≤ PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K * ‖hdv.toLp dv‖ :=
      mul_le_mul_of_nonneg_left (hcontract.trans_eq hn) hh.le


/-- The three physical all-time test functionals with the precise source norm bounds. -/
private theorem rate_test_functionals
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (ho : IsOpen D) (hb : Bornology.IsBounded D) {b T : ℝ}
    (d : Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (Xi : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (r : Lp ℝ p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)) :
    ∃ Ld LX LR : StrongDual ℝ (Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)),
      ‖Ld‖ ≤ ‖d‖ ∧ ‖LX‖ ≤ ‖Xi‖ ∧
      ‖LR‖ ≤ PParabolic.FunctionSpaces.DirichletSpace.reactionDualConstant hn p ho hb * ‖r‖ ∧
      ∀ v : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
        Integrable (fun t => d t (v t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
        Integrable (fun t => ∫ x, inner ℝ (Xi (x,t)) ((v t).gradientLp x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
        Integrable (fun t => ∫ x, r (x,t) * (v t).scalarLp x
          ∂PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
        Ld v = (∫ t, d t (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
        LX v = (∫ t, ∫ x, inner ℝ (Xi (x,t)) ((v t).gradientLp x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
        LR v = (∫ t, ∫ x, r (x,t) * (v t).scalarLp x
          ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  let V := PParabolic.FunctionSpaces.DirichletSpace hn p ho hb
  let B : Lp V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) →L[ℝ]
      Lp (StrongDual ℝ V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) →L[ℝ] ℝ :=
    (NormedSpace.inclusionInDoubleDual ℝ V).lpPairing (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) p.q p.dual.q
  have hB (f : Lp (StrongDual ℝ V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
      (v : Lp V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
      B.flip f v = ∫ t, f t (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
    exact ContinuousLinearMap.lpPairing_eq_integral _ _ _
  have hnorm (f : Lp (StrongDual ℝ V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
      ‖B.flip f‖ ≤ ‖f‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f)
    intro v
    rw [hB, Real.norm_eq_abs]
    exact (PParabolic.FunctionSpaces.Internal.BochnerFoundations.bochner_holder_dual_pairing
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) p.q p.dual.q v f).2
  obtain ⟨AF, AR, hAF, hAR, hmaps⟩ := PParabolic.Equation.Internal.Evolution.exists_spaceTimeDensityToDual
    (hn := hn) (p := p) (ho := ho) (hb := hb) (b := b) (T := T)
  refine ⟨B.flip d, B.flip (AF Xi), B.flip (AR r), hnorm d, ?_, ?_, ?_⟩
  · exact (hnorm (AF Xi)).trans ((AF.le_of_opNorm_le hAF Xi).trans_eq (one_mul ‖Xi‖))
  · exact (hnorm (AR r)).trans (AR.le_of_opNorm_le hAR r)
  · intro v
    have hflux : (fun t => AF Xi t (v t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T]
        (fun t => ∫ x, inner ℝ (Xi (x,t)) ((v t).gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
      filter_upwards [(hmaps Xi r).2] with t ht
      exact (ht (v t)).2.2.1
    have hreact : (fun t => AR r t (v t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T]
        (fun t => ∫ x, r (x,t) * (v t).scalarLp x ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
      filter_upwards [(hmaps Xi r).2] with t ht
      exact (ht (v t)).2.2.2.1
    exact ⟨(PParabolic.FunctionSpaces.Internal.BochnerFoundations.bochner_holder_dual_pairing _ p.q p.dual.q v d).1,
      (PParabolic.FunctionSpaces.Internal.BochnerFoundations.bochner_holder_dual_pairing _ p.q p.dual.q v (AF Xi)).1.congr hflux,
      (PParabolic.FunctionSpaces.Internal.BochnerFoundations.bochner_holder_dual_pairing _ p.q p.dual.q v (AR r)).1.congr hreact,
      hB d v, (hB (AF Xi) v).trans (integral_congr_ae hflux),
      (hB (AR r) v).trans (integral_congr_ae hreact)⟩
/-- The same W1p rate controls all three actual physical replacement errors. -/
theorem _root_.PParabolic.Existence.Internal.Evolution.SupplementTesting.source_replacement_errors
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {b T : ℝ} (hbt : b < T) {K : ℕ} (hK : 0 < K)
    (v dv : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hv : MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) (hdv : MemLp dv p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hweak : ∀ (L : StrongDual ℝ (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo b T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, L (v t) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, L (dv t) * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (Xi : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n)
    (hXi : MemLp Xi p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (r : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (hr : MemLp r p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)) :
    let w := fun t => PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt hK v t - v t
    Integrable (fun t => d t (w t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
    Integrable (fun t => ∫ x, inner ℝ (Xi (x,t)) ((w t).gradientLp x)
      ∂PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
    Integrable (fun t => ∫ x, r (x,t) * (w t).scalarLp x
      ∂PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
    |∫ t, d t (w t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T| ≤
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K * ‖hd.toLp d‖ * ‖hdv.toLp dv‖ ∧
    |∫ t, ∫ x, inner ℝ (Xi (x,t)) ((w t).gradientLp x)
      ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T| ≤
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K * ‖hXi.toLp Xi‖ * ‖hdv.toLp dv‖ ∧
    |∫ t, ∫ x, r (x,t) * (w t).scalarLp x
      ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T| ≤
      PParabolic.FunctionSpaces.DirichletSpace.reactionDualConstant hn p ho hb * PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K *
        ‖hr.toLp r‖ * ‖hdv.toLp dv‖ := by
  dsimp only
  have hh := PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hbt hK
  obtain ⟨hQ,hRate⟩ := PParabolic.Existence.Internal.Evolution.SupplementTesting.bochner_cell_average_rate p hbt hK v dv hv hdv hweak
  let w := fun t => PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt hK v t - v t
  have hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := hQ.sub hv
  let W := hw.toLp w
  have hnW : ‖W‖ ≤ PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K * ‖hdv.toLp dv‖ := by
    change ‖(hQ.sub hv).toLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt hK v - v)‖ ≤ _
    rw [MemLp.toLp_sub hQ hv]
    exact hRate
  obtain ⟨Ld,LX,LR,hnd,hnX,hnR,hform⟩ := Wiener.Evolution.SupplementTesting.rate_test_functionals hn p ho hb
    (hd.toLp d) (hXi.toLp Xi) (hr.toLp r)
  obtain ⟨hid,hiX,hir,hfd,hfX,hfr⟩ := hform W
  have hsXi : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      hXi.toLp Xi (x,t) = Xi (x,t) :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hXi.coeFn_toLp)
  have hsr : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      hr.toLp r (x,t) = r (x,t) :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hr.coeFn_toLp)
  have hed : (fun t => hd.toLp d t (W t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T] (fun t => d t (w t)) := by
    filter_upwards [hd.coeFn_toLp,hw.coeFn_toLp] with t ht hw'
    change hd.toLp d t (hw.toLp w t) = _
    rw [ht,hw']
  have heX : (fun t => ∫ x, inner ℝ (hXi.toLp Xi (x,t)) ((W t).gradientLp x)
      ∂PParabolic.FunctionSpaces.spatialMeasure D) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T]
      (fun t => ∫ x, inner ℝ (Xi (x,t)) ((w t).gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
    filter_upwards [hsXi,hw.coeFn_toLp] with t ht hw'
    change (∫ x, inner ℝ (hXi.toLp Xi (x,t)) ((hw.toLp w t).gradientLp x)
      ∂PParabolic.FunctionSpaces.spatialMeasure D) = _
    rw [hw']
    apply integral_congr_ae
    filter_upwards [ht] with x hx
    rw [hx]
  have her : (fun t => ∫ x, hr.toLp r (x,t) * (W t).scalarLp x
      ∂PParabolic.FunctionSpaces.spatialMeasure D) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T]
      (fun t => ∫ x, r (x,t) * (w t).scalarLp x ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
    filter_upwards [hsr,hw.coeFn_toLp] with t ht hw'
    change (∫ x, hr.toLp r (x,t) * (hw.toLp w t).scalarLp x ∂PParabolic.FunctionSpaces.spatialMeasure D) = _
    rw [hw']
    apply integral_congr_ae
    filter_upwards [ht] with x hx
    rw [hx]
  have hdform : Ld W = ∫ t, d t (w t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := hfd.trans (integral_congr_ae hed)
  have hXform : LX W = ∫ t, ∫ x, inner ℝ (Xi (x,t)) ((w t).gradientLp x)
      ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := hfX.trans (integral_congr_ae heX)
  have hrform : LR W = ∫ t, ∫ x, r (x,t) * (w t).scalarLp x
      ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := hfr.trans (integral_congr_ae her)
  have hbound (L : StrongDual ℝ (Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
      (C : ℝ) (hC : 0 ≤ C) (hL : ‖L‖ ≤ C) :
      |L W| ≤ C * PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K * ‖hdv.toLp dv‖ := by
    calc
      |L W| = ‖L W‖ := Real.norm_eq_abs _ |>.symm
      _ ≤ C * ‖W‖ := L.le_of_opNorm_le hL W
      _ ≤ C * (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K * ‖hdv.toLp dv‖) := mul_le_mul_of_nonneg_left hnW hC
      _ = _ := (mul_assoc _ _ _).symm
  refine ⟨hid.congr hed,hiX.congr heX,hir.congr her,?_,?_,?_⟩
  · rw [← hdform]
    exact (hbound Ld ‖hd.toLp d‖ (norm_nonneg _) hnd).trans_eq (by rw [mul_comm ‖hd.toLp d‖])
  · rw [← hXform]
    exact (hbound LX ‖hXi.toLp Xi‖ (norm_nonneg _) hnX).trans_eq (by rw [mul_comm ‖hXi.toLp Xi‖])
  · rw [← hrform]
    apply (hbound LR (PParabolic.FunctionSpaces.DirichletSpace.reactionDualConstant hn p ho hb * ‖hr.toLp r‖)
      (mul_nonneg PParabolic.FunctionSpaces.DirichletSpace.reactionDualConstant_nonneg (norm_nonneg _)) hnR).trans_eq
    rw [mul_assoc (PParabolic.FunctionSpaces.DirichletSpace.reactionDualConstant hn p ho hb) ‖hr.toLp r‖,
      mul_comm ‖hr.toLp r‖ (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K),
      ← mul_assoc (PParabolic.FunctionSpaces.DirichletSpace.reactionDualConstant hn p ho hb)]

end Wiener.Evolution.SupplementTesting
