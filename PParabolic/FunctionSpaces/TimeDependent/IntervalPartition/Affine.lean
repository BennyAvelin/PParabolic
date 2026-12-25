/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.TimeDependent.TimeTranslationIntegrals
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletEhrling
public import PParabolic.FunctionSpaces.GelfandTriple.GelfandPrimitive
public import PParabolic.Analysis.UniformBoundInterpolation

import PParabolic.FunctionSpaces.GelfandTriple.GelfandEnergy
import Mathlib.Tactic
public import PParabolic.FunctionSpaces.TimeDependent.EvolutionSpaces
import PParabolic.FunctionSpaces.TimeDependent.TimeSliceMeasure
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution
namespace Wiener.Evolution.IntervalPartition
end Wiener.Evolution.IntervalPartition


/-! Uniform time translations for the original continuous energy histories.
V-star derivative yields every closed-time increment internally. Holder and
moving-window Fubini give the coefficient-rho dual norm bound; the original
Ehrling constant is fixed before all interval and history data. -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal
namespace Wiener.Evolution.IntervalPartition

@[expose] def _root_.PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.translatePath {n : ℕ} {D : Set (PParabolic.Space n)}
    {b T ρ : ℝ} (U : PParabolic.FunctionSpaces.Evolution.HPath D b T) (hρ : 0 ≤ ρ) (t : PParabolic.FunctionSpaces.Evolution.Time b (T-ρ)) : PParabolic.FunctionSpaces.ValueLp D :=
  U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.eulerTimeShift hρ t)) -
    U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.eulerTimeRestrict hρ t))

private theorem continuous_translatePath {n : ℕ} {D : Set (PParabolic.Space n)}
    {b T ρ : ℝ} (U : PParabolic.FunctionSpaces.Evolution.HPath D b T) (hρ : 0 ≤ ρ) :
    Continuous (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.translatePath U hρ) :=
  (U.continuous.comp ((PParabolic.FunctionSpaces.Internal.Evolution.continuous_timeToClosed b T).comp
    (PParabolic.FunctionSpaces.Internal.Evolution.continuous_eulerTimeShift hρ))).sub
  (U.continuous.comp ((PParabolic.FunctionSpaces.Internal.Evolution.continuous_timeToClosed b T).comp
    (PParabolic.FunctionSpaces.Internal.Evolution.continuous_eulerTimeRestrict hρ)))

private theorem closed_path_bound {E : Type*} [NormedAddCommGroup E]
    {b T K : ℝ} (hbt : b < T) (U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T,E))
    (hK : 0 ≤ K) (hbudget : eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ∞
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ ENNReal.ofReal K) : ∀ t, ‖U t‖ ≤ K := by
  let : (PParabolic.FunctionSpaces.Evolution.timeMeasure b T).IsOpenPosMeasure :=
    Measure.IsOpenPosMeasure.comap volume isOpen_Ioo.isOpenEmbedding_subtypeVal
  have hae : ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time b T ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ‖U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖ ≤ K := by
    have h := enorm_ae_le_eLpNormEssSup
      (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
    filter_upwards [h] with t ht
    have he : ‖U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖ₑ ≤ ENNReal.ofReal K := by
      have hm : AEStronglyMeasurable
          (fun t : PParabolic.FunctionSpaces.Evolution.Time b T =>
            U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
          (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
        (U.continuous.comp
        (PParabolic.FunctionSpaces.Internal.Evolution.continuous_timeToClosed b T)).aestronglyMeasurable
      rw [eLpNorm_exponent_top hm] at hbudget
      exact ht.trans hbudget
    exact (ENNReal.ofReal_le_ofReal_iff hK).mp (by simpa only [ofReal_norm] using he)
  have hd := Measure.dense_of_ae hae
  have hall (t : PParabolic.FunctionSpaces.Evolution.Time b T) : ‖U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖ ≤ K := by
    have hc : IsClosed {s : PParabolic.FunctionSpaces.Evolution.Time b T | ‖U (PParabolic.FunctionSpaces.Evolution.Time.toClosed s)‖ ≤ K} :=
      isClosed_le (U.continuous.comp (PParabolic.FunctionSpaces.Internal.Evolution.continuous_timeToClosed b T)).norm continuous_const
    have ht := hd t
    rwa [hc.closure_eq] at ht
  have hdense : DenseRange (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.FunctionSpaces.Evolution.Time.toClosed t) := by
    change DenseRange (Set.inclusion (Ioo_subset_Icc_self : Ioo b T ⊆ Icc b T))
    rw [denseRange_inclusion_iff, closure_Ioo hbt.ne]
  have hs : Set.range (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.FunctionSpaces.Evolution.Time.toClosed t) ⊆
      {t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T | ‖U t‖ ≤ K} := by
    rintro _ ⟨s,rfl⟩
    exact hall s
  exact fun t => (closure_minimal hs (isClosed_le U.continuous.norm continuous_const)) (hdense t)

private theorem path_increments
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D}
    {b T : ℝ} (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) (hbt : b < T)
    (U : PParabolic.FunctionSpaces.Evolution.HPath D b T) (A : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (hA : MemLp A p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hAH : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (A t)) hp) = PParabolic.FunctionSpaces.Evolution.HPath.interior U t)
    (hweak : PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp U d) :
    ∀ (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T), s.val ≤ t.val →
      PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (p := p) (ho := ho) (hb := hb) hp (U t-U s) =
        ∫ τ, d τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  let L := PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (p := p) (ho := ho) (hb := hb) hp
  have hw : ∀ (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo b T →
      (∫ t, inner ℝ ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (A t)) hp)) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp)) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        -(∫ t, d t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    intro v φ hφ hc hs
    rw [← hweak v φ hφ hc hs]
    apply integral_congr_ae
    filter_upwards [hAH] with t ht
    rw [ht]
  obtain ⟨W,hW,hinc⟩ := PParabolic.FunctionSpaces.Internal.Evolution.exists_continuous_gelfand_primitive hp hbt hA hd hw
  let V : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) :=
    ⟨fun t => L (U t), L.continuous.comp U.continuous⟩
  have hVW : V = W := by
    apply PParabolic.FunctionSpaces.Internal.Evolution.closedTime_path_eq_of_ae_eq hbt V W
    filter_upwards [hW,hAH] with t ht ha
    change L (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) = W (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
    rw [ha] at ht
    exact ht
  intro s t hst
  have hh := hinc s t hst
  rw [← hVW] at hh
  simpa only [V, ContinuousMap.coe_mk, map_sub] using hh


variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}

private theorem translation_memLp (U : PParabolic.FunctionSpaces.Evolution.HPath D b T) {K : ℝ}
    (hbound : ∀ t, ‖U t‖ ≤ K) {ρ : ℝ} (hρ : 0 ≤ ρ) (q : ℝ≥0∞) :
    MemLp (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.translatePath U hρ) q (PParabolic.FunctionSpaces.Evolution.timeMeasure b (T-ρ)) := by
  exact MemLp.of_bound (continuous_translatePath U hρ).aestronglyMeasurable (2*K)
    (Eventually.of_forall fun t => (norm_sub_le _ _).trans
      ((add_le_add (hbound _) (hbound _)).trans_eq (two_mul K).symm))

private theorem translation_dual_memLp
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) (U : PParabolic.FunctionSpaces.Evolution.HPath D b T) {K : ℝ}
    (hbound : ∀ t, ‖U t‖ ≤ K) {ρ : ℝ} (hρ : 0 ≤ ρ) (q : ℝ≥0∞) :
    MemLp (fun t => PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (p := p) (ho := ho) (hb := hb) hp
      (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.translatePath U hρ t)) q (PParabolic.FunctionSpaces.Evolution.timeMeasure b (T-ρ)) := by
  let L := PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (p := p) (ho := ho) (hb := hb) hp
  apply MemLp.of_bound (L.continuous.comp (continuous_translatePath U hρ)).aestronglyMeasurable
    (‖L‖*(2*K))
  exact Eventually.of_forall fun t => (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    ((norm_sub_le _ _).trans
      ((add_le_add (hbound _) (hbound _)).trans_eq (two_mul K).symm)) (norm_nonneg L))

/- The Holder/overlap calculation adapts the local baseline
EulerTimeTranslations.integral_rpow_dual_affineTimeTranslation_le,
with the actual distributional primitive replacing every finite-grid step. -/
private theorem translation_dual_bound
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) (U : PParabolic.FunctionSpaces.Evolution.HPath D b T) {K : ℝ}
    (hbound : ∀ t, ‖U t‖ ≤ K)
    (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hinc : ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
      PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (p := p) (ho := ho) (hb := hb) hp (U t-U s) =
        ∫ τ, d τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    eLpNorm (fun t => PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (p := p) (ho := ho) (hb := hb) hp
      (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.translatePath U hρ t)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b (T-ρ)) ≤
      ENNReal.ofReal ρ * eLpNorm d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  let L := PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (p := p) (ho := ho) (hb := hb) hp
  let f := fun τ => ‖d τ‖ ^ p.conjugate
  have hf : Integrable f (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    simpa only [PParabolic.Exponent.q_toReal, PParabolic.Exponent.dual_val] using
      hd.integrable_norm_rpow p.dual.q_ne_zero p.dual.q_lt_top.ne
  have hf0 (τ : PParabolic.FunctionSpaces.Evolution.Time b T) : 0 ≤ f τ := Real.rpow_nonneg (norm_nonneg _) _
  have hmem := translation_dual_memLp (hn := hn) (ho := ho) (hb := hb) hp U hbound hρ p.dual.q
  have hleft : Integrable (fun t => ‖L (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.translatePath U hρ t)‖ ^ p.conjugate)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b (T-ρ)) := by
    simpa only [PParabolic.Exponent.q_toReal, PParabolic.Exponent.dual_val] using
      hmem.integrable_norm_rpow p.dual.q_ne_zero p.dual.q_lt_top.ne
  have hpoint (t : PParabolic.FunctionSpaces.Evolution.Time b (T-ρ)) : ‖L (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.translatePath U hρ t)‖ ^ p.conjugate ≤
      ρ ^ (p.conjugate/p.val) * ∫ τ, f τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
        (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.eulerTimeRestrict hρ t)) (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.eulerTimeShift hρ t)) := by
    let s := PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.eulerTimeRestrict hρ t)
    let v := PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.eulerTimeShift hρ t)
    have hsv : s.val ≤ v.val := le_add_of_nonneg_right hρ
    let : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s v) := by unfold PParabolic.FunctionSpaces.Evolution.timeSliceMeasure; infer_instance
    have hh := integral_mul_le_Lp_mul_Lq_of_nonneg
      (μ := PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s v) p.real_holder_conjugate
      (f := fun _ : PParabolic.FunctionSpaces.Evolution.Time b T => (1:ℝ)) (g := fun τ => ‖d τ‖)
      (Eventually.of_forall fun _ => zero_le_one)
      (Eventually.of_forall fun _ => norm_nonneg _) (memLp_const 1)
      (hd.norm.restrict (PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s v))
    simp only [one_mul, Real.one_rpow, integral_const, smul_eq_mul, mul_one,
      PParabolic.FunctionSpaces.Internal.Evolution.timeSliceMeasure_real_univ s v hsv] at hh
    have hnorm : ‖L (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.translatePath U hρ t)‖ ≤
        ρ^(1/p.val) * (∫ τ, f τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s v)^(1/p.conjugate) := by
      have hi := hinc s v hsv
      change L (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.translatePath U hρ t) = _ at hi
      rw [hi]
      have hdiff : v.val-s.val = ρ := add_sub_cancel_left _ _
      rw [hdiff] at hh
      exact (norm_integral_le_integral_norm _).trans hh
    have h := Real.rpow_le_rpow (norm_nonneg _) hnorm p.real_holder_conjugate.symm.nonneg
    rw [Real.mul_rpow (Real.rpow_nonneg hρ _) (Real.rpow_nonneg (integral_nonneg hf0) _),
      ← Real.rpow_mul hρ, ← Real.rpow_mul (integral_nonneg hf0),
      one_div_mul_cancel p.real_holder_conjugate.symm.ne_zero, Real.rpow_one] at h
    have he : 1/p.val*p.conjugate = p.conjugate/p.val := by ring
    rw [he] at h
    exact h
  have hmoment : (∫ t, ‖L (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.translatePath U hρ t)‖^p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T-ρ)) ≤
      ρ^p.conjugate * ∫ τ, f τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
    calc
      _ ≤ ∫ t : PParabolic.FunctionSpaces.Evolution.Time b (T-ρ), ρ^(p.conjugate/p.val) *
          (∫ τ, f τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.eulerTimeRestrict hρ t))
            (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.eulerTimeShift hρ t))) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T-ρ) :=
        integral_mono hleft ((PParabolic.FunctionSpaces.Internal.Evolution.integrable_moving_timeSlice hf hρ).const_mul _) hpoint
      _ = ρ^(p.conjugate/p.val) * ∫ t : PParabolic.FunctionSpaces.Evolution.Time b (T-ρ),
          (∫ τ, f τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.eulerTimeRestrict hρ t))
            (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.eulerTimeShift hρ t))) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T-ρ) := integral_const_mul _ _
      _ ≤ ρ^(p.conjugate/p.val) * (ρ * ∫ τ, f τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
        mul_le_mul_of_nonneg_left (PParabolic.FunctionSpaces.Internal.Evolution.integral_moving_timeSlice_le hf hf0 hρ) (Real.rpow_nonneg hρ _)
      _ = _ := by
        have he : p.conjugate/p.val+1 = p.conjugate := by
          rw [p.real_holder_conjugate.symm.div_conj_eq_sub_one, sub_add_cancel]
        rw [← mul_assoc, ← Real.rpow_add_one' hρ (by rw [he]; exact p.real_holder_conjugate.symm.ne_zero), he]
  rw [hmem.eLpNorm_eq_integral_rpow_norm p.dual.q_ne_zero p.dual.q_lt_top.ne,
    hd.eLpNorm_eq_integral_rpow_norm p.dual.q_ne_zero p.dual.q_lt_top.ne]
  simp only [PParabolic.Exponent.q_toReal, PParabolic.Exponent.dual_val]
  rw [← ENNReal.ofReal_mul hρ]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (ρ^p.conjugate * ∫ τ, f τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)^p.conjugate⁻¹ :=
      Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) hmoment (inv_nonneg.mpr p.dual.pos.le)
    _ = _ := by
      rw [Real.mul_rpow (Real.rpow_nonneg hρ _) (integral_nonneg hf0),
        ← Real.rpow_mul hρ, mul_inv_cancel₀ p.real_holder_conjugate.symm.ne_zero, Real.rpow_one]


private theorem integral_norm_le_timeLp {E : Type*} [NormedAddCommGroup E]
    (q : PParabolic.Exponent) {b T : ℝ} (hbt : b < T) {f : PParabolic.FunctionSpaces.Evolution.Time b T → E}
    (hf : MemLp f q.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    (∫ t, ‖f t‖ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
      (T-b)^(1/q.conjugate) * (eLpNorm f q.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).toReal := by
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg
    (μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b T) q.real_holder_conjugate.symm
    (f := fun _ => (1:ℝ)) (g := fun t => ‖f t‖)
    (Eventually.of_forall fun _ => zero_le_one)
    (Eventually.of_forall fun _ => norm_nonneg _) (memLp_const 1) hf.norm
  rw [hf.eLpNorm_eq_integral_rpow_norm q.q_ne_zero q.q_lt_top.ne,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _)]
  simpa only [one_mul, Real.one_rpow, integral_const, smul_eq_mul, mul_one,
    Measure.real, PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_univ, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_pos.mpr hbt).le,
    PParabolic.Exponent.q_toReal, one_div] using hh

private theorem path_ehrling_integral
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) (hbt : b < T)
    {ε C K : ℝ} (hε : 0 ≤ ε) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hehrling : ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      ‖(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp)‖ ≤ ε*‖v‖ + C*‖PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (ho := ho) (hb := hb) hp ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp))‖)
    (U : PParabolic.FunctionSpaces.Evolution.HPath D b T) (A : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hA : MemLp A p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hAH : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (A t)) hp) = PParabolic.FunctionSpaces.Evolution.HPath.interior U t)
    (hbound : ∀ t, ‖U t‖ ≤ K)
    (hbudget : eLpNorm A p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ ENNReal.ofReal K)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (∫ t, ‖PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.translatePath U hρ t‖ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T-ρ)) ≤
      2*ε*K*(T-b)^(1/p.conjugate) + C*(T-b)^(1/p.val)*
        (eLpNorm (fun t => PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (ho := ho) (hb := hb) hp
          (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.translatePath U hρ t)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b (T-ρ))).toReal := by
  let L := PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (ho := ho) (hb := hb) hp
  let J := PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap (hn := hn) (p := p) (ho := ho) (hb := hb) hp
  have htrans := (translation_memLp U hbound hρ 1).integrable le_rfl
  have hdual := translation_dual_memLp (hn := hn) (ho := ho) (hb := hb) hp U hbound hρ p.dual.q
  by_cases hshort : b < T-ρ
  · have hshift := ae_of_ae_map (PParabolic.FunctionSpaces.Internal.Evolution.continuous_eulerTimeShift hρ).measurable.aemeasurable
      (ae_mono (PParabolic.FunctionSpaces.Internal.Evolution.map_eulerTimeShift_le hρ) hAH)
    have hrestrict := ae_of_ae_map (PParabolic.FunctionSpaces.Internal.Evolution.continuous_eulerTimeRestrict hρ).measurable.aemeasurable
      (ae_mono (PParabolic.FunctionSpaces.Internal.Evolution.map_eulerTimeRestrict_le hρ) hAH)
    have hpoint : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T-ρ), ‖PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.translatePath U hρ t‖ ≤
        ε*(‖A (PParabolic.FunctionSpaces.Internal.Evolution.eulerTimeShift hρ t)‖+‖A (PParabolic.FunctionSpaces.Internal.Evolution.eulerTimeRestrict hρ t)‖) +
          C*‖L (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.translatePath U hρ t)‖ := by
      filter_upwards [hshift,hrestrict] with t hs hr
      have hJ : J (A (PParabolic.FunctionSpaces.Internal.Evolution.eulerTimeShift hρ t)-A (PParabolic.FunctionSpaces.Internal.Evolution.eulerTimeRestrict hρ t)) = PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.translatePath U hρ t := by
        rw [map_sub]
        exact congrArg₂ (fun x y => x-y) hs hr
      have he := hehrling (A (PParabolic.FunctionSpaces.Internal.Evolution.eulerTimeShift hρ t)-A (PParabolic.FunctionSpaces.Internal.Evolution.eulerTimeRestrict hρ t))
      change ‖J _‖ ≤ ε*‖_‖+C*‖L (J _)‖ at he
      rw [hJ] at he
      exact he.trans (add_le_add (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hε) le_rfl)
    have hAi := (hA.integrable p.q_one_lt.le).norm
    have hiS := PParabolic.FunctionSpaces.Internal.Evolution.integrable_eulerTimeShift hAi hρ
    have hiR := PParabolic.FunctionSpaces.Internal.Evolution.integrable_eulerTimeRestrict hAi hρ
    have hDi := (hdual.integrable p.dual.q_one_lt.le).norm
    have hAnorm : (eLpNorm A p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).toReal ≤ K := by
      simpa only [ENNReal.toReal_ofReal hK] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hbudget
    have hAf := (integral_norm_le_timeLp p hbt hA).trans
      (mul_le_mul_of_nonneg_left hAnorm (Real.rpow_nonneg (sub_pos.mpr hbt).le _))
    have hDf : (∫ t, ‖L (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.translatePath U hρ t)‖ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T-ρ)) ≤
        (T-b)^(1/p.val) * (eLpNorm (fun t => L (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.translatePath U hρ t)) p.dual.q
          (PParabolic.FunctionSpaces.Evolution.timeMeasure b (T-ρ))).toReal := by
      have hh := integral_norm_le_timeLp p.dual hshort hdual
      rw [p.conjugate_conjugate] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (sub_pos.mpr hshort).le (by linarith only [hρ])
          (one_div_nonneg.mpr p.pos.le)) ENNReal.toReal_nonneg)
    calc
      _ ≤ ∫ t : PParabolic.FunctionSpaces.Evolution.Time b (T-ρ), ε*(‖A (PParabolic.FunctionSpaces.Internal.Evolution.eulerTimeShift hρ t)‖+‖A (PParabolic.FunctionSpaces.Internal.Evolution.eulerTimeRestrict hρ t)‖) +
          C*‖L (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.translatePath U hρ t)‖ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T-ρ) :=
        integral_mono_ae htrans.norm (((hiS.add hiR).const_mul ε).add (hDi.const_mul C)) hpoint
      _ = ε*((∫ t, ‖A (PParabolic.FunctionSpaces.Internal.Evolution.eulerTimeShift hρ t)‖ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T-ρ))+
          ∫ t, ‖A (PParabolic.FunctionSpaces.Internal.Evolution.eulerTimeRestrict hρ t)‖ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T-ρ)) +
          C*∫ t, ‖L (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.translatePath U hρ t)‖ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T-ρ) := by
        rw [integral_add (f := fun t => ε*(‖A (PParabolic.FunctionSpaces.Internal.Evolution.eulerTimeShift hρ t)‖+‖A (PParabolic.FunctionSpaces.Internal.Evolution.eulerTimeRestrict hρ t)‖))
          (g := fun t => C*‖L (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.translatePath U hρ t)‖)
          ((hiS.add hiR).const_mul ε) (hDi.const_mul C),
          integral_const_mul, integral_add hiS hiR, integral_const_mul]
      _ ≤ ε*((∫ t, ‖A t‖ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)+(∫ t, ‖A t‖ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) +
          C*((T-b)^(1/p.val) * (eLpNorm (fun t => L (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.translatePath U hρ t)) p.dual.q
            (PParabolic.FunctionSpaces.Evolution.timeMeasure b (T-ρ))).toReal) :=
        add_le_add (mul_le_mul_of_nonneg_left
          (add_le_add (PParabolic.FunctionSpaces.Internal.Evolution.integral_eulerTimeShift_le hAi (fun _ => norm_nonneg _) hρ)
            (PParabolic.FunctionSpaces.Internal.Evolution.integral_eulerTimeRestrict_le hAi (fun _ => norm_nonneg _) hρ)) hε)
          (mul_le_mul_of_nonneg_left hDf hC)
      _ ≤ ε*((T-b)^(1/p.conjugate)*K+(T-b)^(1/p.conjugate)*K) +
          C*((T-b)^(1/p.val) * (eLpNorm (fun t => L (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.translatePath U hρ t)) p.dual.q
            (PParabolic.FunctionSpaces.Evolution.timeMeasure b (T-ρ))).toReal) :=
        add_le_add (mul_le_mul_of_nonneg_left (add_le_add hAf hAf) hε) le_rfl
      _ = _ := by ring
  · have hzero : PParabolic.FunctionSpaces.Evolution.timeMeasure b (T-ρ) = 0 := by
      apply Measure.measure_univ_eq_zero.mp
      rw [PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_univ, Real.volume_Ioo, ENNReal.ofReal_eq_zero]
      linarith only [not_lt.mp hshort]
    rw [hzero, integral_zero_measure, eLpNorm_measure_zero, ENNReal.toReal_zero, mul_zero, add_zero]
    positivity


/-- Original continuous energy histories, with their actual distributional
Vstar derivative. No partition or affine representability is required. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.energy_time_translation_source
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (ho : IsOpen D) (hb : Bornology.IsBounded D) (_hl : PParabolic.Analysis.HasLipschitzBoundary D)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) :
    ∃ Cε : {ε : ℝ // 0 < ε} → ℝ, (∀ ε, 0 ≤ Cε ε) ∧
    ∀ (b T : ℝ) (_hbt : b < T)
    (U : ℕ → PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (A : ℕ → PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (d : ℕ → PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (_hA : ∀ j, MemLp (A j) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (_hd : ∀ j, MemLp (d j) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (_hAH : ∀ j, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (A j t)) hp) = PParabolic.FunctionSpaces.Evolution.HPath.interior (U j) t)
    (_hweak : ∀ j, PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp (U j) (d j))
    (K : ℝ) (_hK : 0 ≤ K)
    (_hbudget : ∀ j, eLpNorm (A j) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ ENNReal.ofReal K ∧
      eLpNorm (PParabolic.FunctionSpaces.Evolution.HPath.interior (U j)) ∞ (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ ENNReal.ofReal K ∧
      eLpNorm (d j) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ ENNReal.ofReal K),
    (∀ j (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T), s.val ≤ t.val →
      PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (p := p) (ho := ho) (hb := hb) hp
        (U j t-U j s) = ∫ τ, d j τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
    (∀ j (ρ : ℝ) (hρ : 0 ≤ ρ), eLpNorm
      (fun t => PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (p := p) (ho := ho) (hb := hb) hp
        (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.translatePath (U j) hρ t)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b (T-ρ)) ≤
      ENNReal.ofReal ρ * eLpNorm (d j) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) ∧
    (∀ ε : {ε : ℝ // 0 < ε}, ∀ j (ρ : ℝ) (hρ : 0 ≤ ρ),
      (∫ t, ‖PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.translatePath (U j) hρ t‖ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T-ρ)) ≤
        2*ε.val*K*(T-b)^(1/p.conjugate) + Cε ε*(T-b)^(1/p.val)*
          (eLpNorm (fun t => PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (p := p) (ho := ho) (hb := hb) hp
            (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.translatePath (U j) hρ t)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b (T-ρ))).toReal) ∧
    (∀ j (ρ : ℝ) (hρ : 0 ≤ ρ) t, ‖PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.translatePath (U j) hρ t‖ ≤ 2*K) ∧
    (∀ r : ℝ, 1 ≤ r → ∀ j (ρ : ℝ) (hρ : 0 ≤ ρ),
      (∫ t, ‖PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.translatePath (U j) hρ t‖^r ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T-ρ)) ≤
        (2*K)^(r-1) * ∫ t, ‖PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.translatePath (U j) hρ t‖ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T-ρ)) ∧
    (∀ r : ℝ, 1 ≤ r → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ δ ≤ T-b ∧
      ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ < δ → ∀ j,
        eLpNorm (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.translatePath (U j) hρ.le)
          (ENNReal.ofReal r) (PParabolic.FunctionSpaces.Evolution.timeMeasure b (T-ρ)) < ENNReal.ofReal ε)  := by
  classical
  have hex (ε : {ε : ℝ // 0 < ε}) := PParabolic.FunctionSpaces.DirichletSpace.exists_ehrling_constant
    (hn := hn) (ho := ho) (hb := hb) hp ε.val ε.property
  choose Cε hC hE using hex
  refine ⟨Cε,hC,?_⟩
  intro b T hbt U A d hA hd hAH hweak K hK hbudget
  have hpoint (j : ℕ) : ∀ t, ‖U j t‖ ≤ K :=
    Wiener.Evolution.IntervalPartition.closed_path_bound hbt (U j) hK (hbudget j).2.1
  have hinc (j : ℕ) := Wiener.Evolution.IntervalPartition.path_increments hp hbt (U j) (A j) (d j) (hA j) (hd j) (hAH j) (hweak j)
  have hdual (j : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ) :=
    Wiener.Evolution.IntervalPartition.translation_dual_bound hp (U j) (hpoint j) (d j) (hd j) (hinc j) hρ
  have hestimate (ε : {ε : ℝ // 0 < ε}) (j : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ) :=
    Wiener.Evolution.IntervalPartition.path_ehrling_integral hp hbt ε.property.le (hC ε) hK (hE ε)
      (U j) (A j) (hA j) (hAH j) (hpoint j) (hbudget j).1 hρ
  have hdisplacement (j : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ) (t : PParabolic.FunctionSpaces.Evolution.Time b (T-ρ)) :
      ‖PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.translatePath (U j) hρ t‖ ≤ 2*K :=
    (norm_sub_le _ _).trans ((add_le_add (hpoint j _) (hpoint j _)).trans_eq (two_mul K).symm)
  have hinterp (r : ℝ) (hr : 1 ≤ r) (j : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ) :=
    PParabolic.Analysis.Internal.integral_norm_rpow_le_bound_mul_integral_norm hr
      ((Wiener.Evolution.IntervalPartition.translation_memLp (U j) (hpoint j) hρ 1).integrable le_rfl).norm
      (Eventually.of_forall fun t => hdisplacement j ρ hρ t)
  refine ⟨hinc,hdual,hestimate,hdisplacement,hinterp,?_⟩
  have hL1mod : ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ δ ≤ T-b ∧
      ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ < δ → ∀ j,
        (∫ t, ‖PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.translatePath (U j) hρ.le t‖ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T-ρ)) ≤ η := by
    intro η hη
    let Vbound := 2*K*(T-b)^(1/p.conjugate)
    have hVbound : 0 ≤ Vbound := by dsimp only [Vbound]; positivity
    let eps : {ε : ℝ // 0 < ε} :=
      ⟨(η/2)/(Vbound+1), div_pos (half_pos hη) (by linarith only [hVbound])⟩
    have heps : eps.val * Vbound ≤ η/2 := by
      have heq : eps.val*(Vbound+1) = η/2 :=
        div_mul_cancel₀ _ (ne_of_gt (by linarith only [hVbound] : 0 < Vbound+1))
      rw [← heq]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) eps.property.le
    let Dbound := Cε eps*(T-b)^(1/p.val)*K
    have hDbound : 0 ≤ Dbound := by
      dsimp only [Dbound]
      exact mul_nonneg (mul_nonneg (hC eps) (Real.rpow_nonneg (sub_pos.mpr hbt).le _)) hK
    let δ := min ((η/2)/(Dbound+1)) (T-b)
    have hδ : 0 < δ := lt_min
      (div_pos (half_pos hη) (by linarith only [hDbound])) (sub_pos.mpr hbt)
    refine ⟨δ,hδ,min_le_right _ _,?_⟩
    intro ρ hρ hr j
    have hρδ : ρ < (η/2)/(Dbound+1) := hr.trans_le (min_le_left _ _)
    have hterm : Dbound*ρ ≤ η/2 := by
      have heq : (Dbound+1)*((η/2)/(Dbound+1)) = η/2 :=
        mul_div_cancel₀ _ (ne_of_gt (by linarith only [hDbound] : 0 < Dbound+1))
      rw [← heq]
      exact mul_le_mul (le_add_of_nonneg_right zero_le_one) hρδ.le hρ.le
        (by linarith only [hDbound] : 0 ≤ Dbound+1)
    have hnorm : (eLpNorm (fun t => PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual
        (hn := hn) (p := p) (ho := ho) (hb := hb) hp
        (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.translatePath (U j) hρ.le t)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b (T-ρ))).toReal ≤ ρ*K := by
      have he := (hdual j ρ hρ.le).trans
        (mul_le_mul le_rfl (hbudget j).2.2 zero_le zero_le)
      rw [← ENNReal.ofReal_mul hρ.le] at he
      simpa only [ENNReal.toReal_ofReal (mul_nonneg hρ.le hK)] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top he
    have hlast := (hestimate eps j ρ hρ.le).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hnorm
        (mul_nonneg (hC eps) (Real.rpow_nonneg (sub_pos.mpr hbt).le _))))
    have he : 2*eps.val*K*(T-b)^(1/p.conjugate) + Cε eps*(T-b)^(1/p.val)*(ρ*K) =
        eps.val*Vbound + Dbound*ρ := by dsimp only [Vbound,Dbound]; ring
    rw [he] at hlast
    exact hlast.trans (by linarith only [heps,hterm])
  intro r hr η hη
  have hrpos : 0 < r := zero_lt_one.trans_le hr
  let Q := (2*K)^(r-1)
  have hzero : Tendsto (fun x : ℝ => ENNReal.ofReal ((Q*x)^r⁻¹)) (𝓝 0) (𝓝 0) := by
    have hc := (((continuous_const : Continuous (fun _ : ℝ => Q)).mul continuous_id).tendsto (0 : ℝ)).rpow_const
      (Or.inr (inv_pos.mpr hrpos).le)
    simpa only [Pi.mul_apply, id_eq, mul_zero, Real.zero_rpow (inv_pos.mpr hrpos).ne', ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal hc
  have hηe : 0 < ENNReal.ofReal η := ENNReal.ofReal_pos.mpr hη
  obtain ⟨γ,hγ,hγbound⟩ := Metric.mem_nhds_iff.1 (hzero.eventually (gt_mem_nhds hηe))
  obtain ⟨δ,hδ,hδT,hδbound⟩ := hL1mod (γ/2) (half_pos hγ)
  refine ⟨δ,hδ,hδT,?_⟩
  intro ρ hρ hρδ j
  let I := ∫ t, ‖PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.translatePath (U j) hρ.le t‖ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T-ρ)
  have hI0 : 0 ≤ I := integral_nonneg fun _ => norm_nonneg _
  have hI : I ≤ γ/2 := hδbound ρ hρ hρδ j
  have hball : I ∈ Metric.ball (0:ℝ) γ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hI0]
    exact hI.trans_lt (half_lt_self hγ)
  have hupper : ENNReal.ofReal ((Q*I)^r⁻¹) < ENNReal.ofReal η := hγbound hball
  apply lt_of_le_of_lt _ hupper
  have hM := Wiener.Evolution.IntervalPartition.translation_memLp (U j) (hpoint j) hρ.le (ENNReal.ofReal r)
  rw [hM.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hrpos).ne' ENNReal.ofReal_ne_top]
  apply ENNReal.ofReal_le_ofReal
  simp only [ENNReal.toReal_ofReal hrpos.le]
  exact Real.rpow_le_rpow (integral_nonneg fun _ => by positivity)
    (hinterp r hr j ρ hρ.le) (inv_nonneg.mpr hrpos.le)

end Wiener.Evolution.IntervalPartition
end
