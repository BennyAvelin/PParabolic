/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.TimeDependent.TimeTranslationIntegrals
public import PParabolic.FunctionSpaces.TimeDependent.AffinePrimitive
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletEhrling
public import PParabolic.Existence.Rothe.Variational.EulerApproximationFamily
public import PParabolic.Analysis.UniformBoundInterpolation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution


/-! Exact dual time translations and uniform H moduli for the actual affine Euler families.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators ENNReal
namespace Wiener.Evolution
variable {b T : ℝ} {K : ℕ}
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The literal displacement at the two original times on the shortened interval. -/
def _root_.PParabolic.Existence.Internal.Evolution.affineTimeTranslation (hbt : b < T) (hK : 0 < K) (u : Fin (K + 1) → E)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (t : PParabolic.FunctionSpaces.Evolution.Time b (T - ρ)) : E :=
  PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt hK u (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.eulerTimeShift hρ t)) -
    PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt hK u (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.eulerTimeRestrict hρ t))

private theorem continuous_affineTimeTranslation (hbt : b < T) (hK : 0 < K)
    (u : Fin (K + 1) → E) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Continuous (PParabolic.Existence.Internal.Evolution.affineTimeTranslation hbt hK u hρ) :=
  ((PParabolic.FunctionSpaces.Internal.Evolution.continuous_affineProfile hbt hK u).comp
    ((PParabolic.FunctionSpaces.Internal.Evolution.continuous_timeToClosed b T).comp (PParabolic.FunctionSpaces.Internal.Evolution.continuous_eulerTimeShift hρ))).sub
    ((PParabolic.FunctionSpaces.Internal.Evolution.continuous_affineProfile hbt hK u).comp
      ((PParabolic.FunctionSpaces.Internal.Evolution.continuous_timeToClosed b T).comp (PParabolic.FunctionSpaces.Internal.Evolution.continuous_eulerTimeRestrict hρ)))

private theorem map_affineTimeTranslation (L : E →L[ℝ] F) (hbt : b < T) (hK : 0 < K)
    (u : Fin (K + 1) → E) {ρ : ℝ} (hρ : 0 ≤ ρ) (t : PParabolic.FunctionSpaces.Evolution.Time b (T - ρ)) :
    L (PParabolic.Existence.Internal.Evolution.affineTimeTranslation hbt hK u hρ t) =
      PParabolic.Existence.Internal.Evolution.affineTimeTranslation hbt hK (fun k => L (u k)) hρ t := by
  rw [PParabolic.Existence.Internal.Evolution.affineTimeTranslation, map_sub, PParabolic.FunctionSpaces.Internal.Evolution.map_affineProfile, PParabolic.FunctionSpaces.Internal.Evolution.map_affineProfile]
  rfl

/-- A common knot bound controls every displacement, including endpoints of cells. -/
private theorem norm_affineTimeTranslation_le (hbt : b < T) (hK : 0 < K)
    (u : Fin (K + 1) → E) {Kbound : ℝ} (hu : ∀ k, ‖u k‖ ≤ Kbound)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (t : PParabolic.FunctionSpaces.Evolution.Time b (T - ρ)) :
    ‖PParabolic.Existence.Internal.Evolution.affineTimeTranslation hbt hK u hρ t‖ ≤ 2 * Kbound := by
  exact (norm_sub_le _ _).trans ((add_le_add
    (PParabolic.FunctionSpaces.Internal.Evolution.norm_affineProfile_le hbt hK u hu _) (PParabolic.FunctionSpaces.Internal.Evolution.norm_affineProfile_le hbt hK u hu _)).trans_eq
      (two_mul Kbound).symm)

/-- Fixed finite profiles have every time moment; this uses no mesh-uniform pointwise cap. -/
private theorem memLp_affineTimeTranslation (hbt : b < T) (hK : 0 < K)
    (u : Fin (K + 1) → E) {ρ : ℝ} (hρ : 0 ≤ ρ) (r : ℝ≥0∞) :
    MemLp (PParabolic.Existence.Internal.Evolution.affineTimeTranslation hbt hK u hρ) r (PParabolic.FunctionSpaces.Evolution.timeMeasure b (T - ρ)) := by
  have hbound (k : Fin (K + 1)) : ‖u k‖ ≤ ∑ l, ‖u l‖ :=
    Finset.single_le_sum (fun l _ => norm_nonneg (u l)) (Finset.mem_univ k)
  exact MemLp.of_bound (continuous_affineTimeTranslation hbt hK u hρ).aestronglyMeasurable
    (2 * ∑ l, ‖u l‖) (Eventually.of_forall fun t =>
      norm_affineTimeTranslation_le hbt hK u hbound hρ t)

private theorem integrable_norm_affineTimeTranslation (hbt : b < T) (hK : 0 < K)
    (u : Fin (K + 1) → E) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Integrable (fun t => ‖PParabolic.Existence.Internal.Evolution.affineTimeTranslation hbt hK u hρ t‖) (PParabolic.FunctionSpaces.Evolution.timeMeasure b (T - ρ)) :=
  ((memLp_affineTimeTranslation hbt hK u hρ 1).integrable le_rfl).norm

private theorem integrable_rpow_affineTimeTranslation (p : PParabolic.Exponent) (hbt : b < T) (hK : 0 < K)
    (u : Fin (K + 1) → E) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Integrable (fun t => ‖PParabolic.Existence.Internal.Evolution.affineTimeTranslation hbt hK u hρ t‖ ^ p.val)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b (T - ρ)) := by
  simpa only [PParabolic.Exponent.q, ENNReal.toReal_ofReal p.pos.le] using
    (memLp_affineTimeTranslation hbt hK u hρ p.q).integrable_norm_rpow
      (ENNReal.ofReal_pos.mpr p.pos).ne' ENNReal.ofReal_ne_top

private theorem euler_holder_conjugate (p : PParabolic.Exponent) : p.val.HolderConjugate p.conjugate :=
  Real.HolderConjugate.conjExponent p.one_lt

/-- The exponent identity responsible for the full power rho^p'. -/
private theorem conjugate_div_add_one (p : PParabolic.Exponent) : p.conjugate / p.val + 1 = p.conjugate := by
  rw [(euler_holder_conjugate p).symm.div_conj_eq_sub_one, sub_add_cancel]

omit [NormedSpace ℝ E] in
/-- Hölder on the actual source time measure, with coefficient one. -/
private theorem integral_norm_le_time_moment (p : PParabolic.Exponent) (hbt : b < T)
    {f : PParabolic.FunctionSpaces.Evolution.Time b T → E} (hf : MemLp f p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    (∫ t, ‖f t‖ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
      (T - b) ^ (1 / p.conjugate) * (∫ t, ‖f t‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ^ (1 / p.val) := by
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg
    (μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b T) (euler_holder_conjugate p).symm
    (f := fun _ => (1 : ℝ)) (g := fun t => ‖f t‖)
    (Eventually.of_forall fun _ => zero_le_one)
    (Eventually.of_forall fun _ => norm_nonneg _) (memLp_const 1) hf.norm
  simpa only [one_mul, Real.one_rpow, integral_const, smul_eq_mul, mul_one,
    Measure.real, PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_univ, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_pos.mpr hbt).le] using hh

/-- The V displacement has its source L1 bound using only the uniform V-power budget. -/
private theorem integral_norm_affineTimeTranslation_le (p : PParabolic.Exponent) (hbt : b < T) (hK : 0 < K)
    (v : Fin (K + 1) → E) {A : ℝ}
    (hA : (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt hK v (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖ ^ p.val
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ A) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (∫ t, ‖PParabolic.Existence.Internal.Evolution.affineTimeTranslation hbt hK v hρ t‖ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T - ρ)) ≤
      2 * (T - b) ^ (1 / p.conjugate) * A ^ (1 / p.val) := by
  let f := fun t : PParabolic.FunctionSpaces.Evolution.Time b T => ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt hK v (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖
  have hf : Integrable f (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    ((PParabolic.Existence.Internal.Evolution.memLp_affineProfile hbt hK v 1).integrable le_rfl).norm
  have hm := integral_norm_le_time_moment p hbt (PParabolic.Existence.Internal.Evolution.memLp_affineProfile hbt hK v p.q)
  have hm' : (∫ t, f t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ (T - b) ^ (1 / p.conjugate) * A ^ (1 / p.val) :=
    hm.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) hA (one_div_nonneg.mpr p.pos.le))
      (Real.rpow_nonneg (sub_pos.mpr hbt).le _))
  calc
    _ ≤ ∫ t : PParabolic.FunctionSpaces.Evolution.Time b (T - ρ), (f (PParabolic.FunctionSpaces.Internal.Evolution.eulerTimeShift hρ t) + f (PParabolic.FunctionSpaces.Internal.Evolution.eulerTimeRestrict hρ t))
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T - ρ) :=
      integral_mono (integrable_norm_affineTimeTranslation hbt hK v hρ)
        ((PParabolic.FunctionSpaces.Internal.Evolution.integrable_eulerTimeShift hf hρ).add (PParabolic.FunctionSpaces.Internal.Evolution.integrable_eulerTimeRestrict hf hρ))
        (fun _ => norm_sub_le _ _)
    _ = (∫ t, f (PParabolic.FunctionSpaces.Internal.Evolution.eulerTimeShift hρ t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T - ρ)) +
        ∫ t, f (PParabolic.FunctionSpaces.Internal.Evolution.eulerTimeRestrict hρ t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T - ρ) :=
      integral_add (PParabolic.FunctionSpaces.Internal.Evolution.integrable_eulerTimeShift hf hρ) (PParabolic.FunctionSpaces.Internal.Evolution.integrable_eulerTimeRestrict hf hρ)
    _ ≤ 2 * ∫ t, f t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
      rw [two_mul]
      exact add_le_add (PParabolic.FunctionSpaces.Internal.Evolution.integral_eulerTimeShift_le hf (fun _ => norm_nonneg _) hρ)
        (PParabolic.FunctionSpaces.Internal.Evolution.integral_eulerTimeRestrict_le hf (fun _ => norm_nonneg _) hρ)
    _ ≤ _ := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hm' (by norm_num : (0 : ℝ) ≤ 2)

variable {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
  (ho : IsOpen D) (hb : Bornology.IsBounded D)
  (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)

/-- The exact source strong-dual displacement estimate on the original shortened interval.
The derivative is the canonical inverse-mesh H jump mapped to the actual Dirichlet dual. -/
private theorem integral_rpow_dual_affineTimeTranslation_le (hbt : b < T) (hK : 0 < K)
    (u : Fin (K + 1) → PParabolic.FunctionSpaces.ValueLp D) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time b (T - ρ),
      ‖PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (ho := ho) (hb := hb) hp
        (PParabolic.Existence.Internal.Evolution.affineTimeTranslation hbt hK u hρ t)‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T - ρ)) ≤
      ρ ^ p.conjugate *
        ∫ τ, ‖PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative hn p ho hb hp hbt hK u τ‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
  let L := PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (ho := ho) (hb := hb) hp
  let f := fun τ => ‖PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative hn p ho hb hp hbt hK u τ‖ ^ p.conjugate
  have hf : Integrable f (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    simpa only [ENNReal.toReal_ofReal (euler_holder_conjugate p).symm.nonneg] using
      (PParabolic.FunctionSpaces.Internal.Evolution.memLp_affineDualDerivative_conjugate hn p ho hb hp hbt hK u).integrable_norm_rpow
        (ENNReal.ofReal_pos.mpr (euler_holder_conjugate p).symm.pos).ne' ENNReal.ofReal_ne_top
  have hf0 (τ : PParabolic.FunctionSpaces.Evolution.Time b T) : 0 ≤ f τ := Real.rpow_nonneg (norm_nonneg _) _
  have hleft : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b (T - ρ) =>
      ‖L (PParabolic.Existence.Internal.Evolution.affineTimeTranslation hbt hK u hρ t)‖ ^ p.conjugate)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b (T - ρ)) := by
    simp_rw [map_affineTimeTranslation]
    exact integrable_rpow_affineTimeTranslation ⟨p.conjugate, (euler_holder_conjugate p).symm.lt⟩ hbt hK _ hρ
  have hpoint (t : PParabolic.FunctionSpaces.Evolution.Time b (T - ρ)) :
      ‖L (PParabolic.Existence.Internal.Evolution.affineTimeTranslation hbt hK u hρ t)‖ ^ p.conjugate ≤
      ρ ^ (p.conjugate / p.val) * ∫ τ, f τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
        (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.eulerTimeRestrict hρ t)) (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.eulerTimeShift hρ t)) := by
    have hst : (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.eulerTimeRestrict hρ t)).val ≤
        (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.eulerTimeShift hρ t)).val := le_add_of_nonneg_right hρ
    have hh := PParabolic.FunctionSpaces.Internal.Evolution.norm_hToDual_affinePath_sub_le hn p ho hb hp hbt hK u
      (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.eulerTimeRestrict hρ t)) (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.eulerTimeShift hρ t)) hst
    change ‖L (PParabolic.Existence.Internal.Evolution.affineTimeTranslation hbt hK u hρ t)‖ ≤ _ at hh
    have hdiff : (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.eulerTimeShift hρ t)).val -
        (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.eulerTimeRestrict hρ t)).val = ρ := add_sub_cancel_left _ _
    rw [hdiff] at hh
    have h := Real.rpow_le_rpow (norm_nonneg _) hh (euler_holder_conjugate p).symm.nonneg
    rw [Real.mul_rpow (Real.rpow_nonneg hρ _) (Real.rpow_nonneg (integral_nonneg hf0) _),
      ← Real.rpow_mul hρ, ← Real.rpow_mul (integral_nonneg hf0),
      one_div_mul_cancel (euler_holder_conjugate p).symm.ne_zero, Real.rpow_one] at h
    have hexp : 1 / p.val * p.conjugate = p.conjugate / p.val := by ring
    rw [hexp] at h
    exact h
  calc
    _ ≤ ∫ t : PParabolic.FunctionSpaces.Evolution.Time b (T - ρ), ρ ^ (p.conjugate / p.val) *
        (∫ τ, f τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.eulerTimeRestrict hρ t))
          (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.eulerTimeShift hρ t))) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T - ρ) :=
      integral_mono hleft ((PParabolic.FunctionSpaces.Internal.Evolution.integrable_moving_timeSlice hf hρ).const_mul _) hpoint
    _ = ρ ^ (p.conjugate / p.val) * ∫ t : PParabolic.FunctionSpaces.Evolution.Time b (T - ρ),
        (∫ τ, f τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.eulerTimeRestrict hρ t))
          (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.eulerTimeShift hρ t))) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T - ρ) := integral_const_mul _ _
    _ ≤ ρ ^ (p.conjugate / p.val) * (ρ * ∫ τ, f τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
      mul_le_mul_of_nonneg_left (PParabolic.FunctionSpaces.Internal.Evolution.integral_moving_timeSlice_le hf hf0 hρ) (Real.rpow_nonneg hρ _)
    _ = _ := by
      have hc : p.conjugate / p.val + 1 ≠ 0 := by
        rw [conjugate_div_add_one]
        exact (euler_holder_conjugate p).symm.ne_zero
      rw [← mul_assoc, ← Real.rpow_add_one' hρ hc, conjugate_div_add_one]

/-- Hölder converts the proved strong-dual translation estimate to the source L1 estimate. -/
private theorem integral_norm_dual_affineTimeTranslation_le (hbt : b < T) (hK : 0 < K)
    (u : Fin (K + 1) → PParabolic.FunctionSpaces.ValueLp D) {B : ℝ}
    (hB : (∫ τ, ‖PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative hn p ho hb hp hbt hK u τ‖ ^ p.conjugate
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ B) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρT : ρ < T - b) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time b (T - ρ),
      ‖PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (ho := ho) (hb := hb) hp
        (PParabolic.Existence.Internal.Evolution.affineTimeTranslation hbt hK u hρ t)‖ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T - ρ)) ≤
      (T - b) ^ (1 / p.val) * ρ * B ^ (1 / p.conjugate) := by
  let L := PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (ho := ho) (hb := hb) hp
  let pd : PParabolic.Exponent := ⟨p.conjugate, (euler_holder_conjugate p).symm.lt⟩
  have hpd : pd.conjugate = p.val := (euler_holder_conjugate p).symm.conjugate_eq.symm
  have hshort : b < T - ρ := by linarith only [hρT]
  have hmoment := integral_norm_le_time_moment pd hshort
    (memLp_affineTimeTranslation hbt hK (fun k => L (u k)) hρ pd.q)
  rw [hpd] at hmoment
  have hpw := integral_rpow_dual_affineTimeTranslation_le hn p ho hb hp hbt hK u hρ
  have hbudget := hpw.trans (mul_le_mul_of_nonneg_left hB (Real.rpow_nonneg hρ _))
  have hB0 : 0 ≤ B := (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _).trans hB
  have hroot : (ρ ^ p.conjugate * B) ^ (1 / p.conjugate) =
      ρ * B ^ (1 / p.conjugate) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hρ _) hB0, ← Real.rpow_mul hρ,
      mul_one_div_cancel (euler_holder_conjugate p).symm.ne_zero, Real.rpow_one]
  simp_rw [← map_affineTimeTranslation] at hmoment
  calc
    _ ≤ (T - ρ - b) ^ (1 / p.val) *
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time b (T - ρ), ‖L (PParabolic.Existence.Internal.Evolution.affineTimeTranslation hbt hK u hρ t)‖ ^ p.conjugate
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T - ρ)) ^ (1 / p.conjugate) := hmoment
    _ ≤ (T - b) ^ (1 / p.val) * (ρ ^ p.conjugate * B) ^ (1 / p.conjugate) := by
      apply mul_le_mul
      · exact Real.rpow_le_rpow (sub_pos.mpr hshort).le
          (by linarith only [hρ] : T - ρ - b ≤ T - b) (one_div_nonneg.mpr p.pos.le)
      · exact Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)
          hbudget (euler_holder_conjugate p).symm.one_div_nonneg
      · exact Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) _
      · exact Real.rpow_nonneg (sub_pos.mpr hbt).le _
    _ = _ := by rw [hroot, mul_assoc]

/-- One actual Dirichlet Ehrling constant controls every finite mesh and shift.
Only the two source norm budgets enter the resulting estimate. -/
private theorem exists_affineTimeTranslation_H_estimate (hbt : b < T) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : ℕ) (hK : 0 < K)
      (v : Fin (K + 1) → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (A B : ℝ),
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt hK v (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖ ^ p.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ A →
      (∫ t, ‖PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative hn p ho hb hp hbt hK (fun k => (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v k)) hp)) t‖ ^
        p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ B →
      ∀ (ρ : ℝ) (hρ : 0 ≤ ρ), ρ < T - b →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b (T - ρ), ‖PParabolic.Existence.Internal.Evolution.affineTimeTranslation hbt hK
        (fun k => (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v k)) hp)) hρ t‖ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T - ρ)) ≤
        ε * (2 * (T - b) ^ (1 / p.conjugate) * A ^ (1 / p.val)) +
          C * ((T - b) ^ (1 / p.val) * ρ * B ^ (1 / p.conjugate)) := by
  obtain ⟨C, hC, hE⟩ := PParabolic.FunctionSpaces.DirichletSpace.exists_ehrling_constant
    (hn := hn) (ho := ho) (hb := hb) hp ε hε
  refine ⟨C, hC, ?_⟩
  intro K hK v A B hA hB ρ hρ hρT
  let J := PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap (hn := hn) (ho := ho) (hb := hb) hp
  let L := PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (ho := ho) (hb := hb) hp
  have hpoint (t : PParabolic.FunctionSpaces.Evolution.Time b (T - ρ)) :
      ‖PParabolic.Existence.Internal.Evolution.affineTimeTranslation hbt hK (fun k => (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v k)) hp)) hρ t‖ ≤
      ε * ‖PParabolic.Existence.Internal.Evolution.affineTimeTranslation hbt hK v hρ t‖ +
        C * ‖L (PParabolic.Existence.Internal.Evolution.affineTimeTranslation hbt hK (fun k => (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v k)) hp)) hρ t)‖ := by
    have he := hE (PParabolic.Existence.Internal.Evolution.affineTimeTranslation hbt hK v hρ t)
    change ‖J (PParabolic.Existence.Internal.Evolution.affineTimeTranslation hbt hK v hρ t)‖ ≤
      ε * ‖PParabolic.Existence.Internal.Evolution.affineTimeTranslation hbt hK v hρ t‖ +
        C * ‖L (J (PParabolic.Existence.Internal.Evolution.affineTimeTranslation hbt hK v hρ t))‖ at he
    simpa only [map_affineTimeTranslation, J, PParabolic.FunctionSpaces.DirichletSpace.toValueContinuousLinearMap_apply] using he
  have hdual : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b (T - ρ) =>
      ‖L (PParabolic.Existence.Internal.Evolution.affineTimeTranslation hbt hK (fun k => (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v k)) hp)) hρ t)‖)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b (T - ρ)) := by
    simp_rw [map_affineTimeTranslation]
    exact integrable_norm_affineTimeTranslation hbt hK _ hρ
  calc
    _ ≤ ∫ t : PParabolic.FunctionSpaces.Evolution.Time b (T - ρ), (ε * ‖PParabolic.Existence.Internal.Evolution.affineTimeTranslation hbt hK v hρ t‖ +
        C * ‖L (PParabolic.Existence.Internal.Evolution.affineTimeTranslation hbt hK (fun k => (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v k)) hp)) hρ t)‖)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T - ρ) :=
      integral_mono (integrable_norm_affineTimeTranslation hbt hK _ hρ)
        (((integrable_norm_affineTimeTranslation hbt hK v hρ).const_mul ε).add
          (hdual.const_mul C)) hpoint
    _ = ε * (∫ t, ‖PParabolic.Existence.Internal.Evolution.affineTimeTranslation hbt hK v hρ t‖ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T - ρ)) +
        C * ∫ t, ‖L (PParabolic.Existence.Internal.Evolution.affineTimeTranslation hbt hK (fun k => (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v k)) hp)) hρ t)‖
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T - ρ) := by
      rw [integral_add ((integrable_norm_affineTimeTranslation hbt hK v hρ).const_mul ε)
        (hdual.const_mul C), integral_const_mul, integral_const_mul]
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_left (integral_norm_affineTimeTranslation_le p hbt hK v hA hρ) hε.le)
      (mul_le_mul_of_nonneg_left (integral_norm_dual_affineTimeTranslation_le hn p ho hb hp
        hbt hK _ hB hρ hρT) hC)

/-- A single L1(H) translation modulus precedes every mesh index.
The hypotheses are precisely uniform affine V and canonical dual-derivative budgets. -/
theorem _root_.PParabolic.Existence.Internal.Evolution.uniform_affineTimeTranslation_H_modulus (hbt : b < T)
    (v : (j : ℕ) → Fin ((j + 1) + 1) → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (A B : ℝ)
    (hV : ∀ j, (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T,
      ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt (Nat.succ_pos j) (v j) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ A)
    (hD : ∀ j, (∫ t, ‖PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative hn p ho hb hp hbt (Nat.succ_pos j)
      (fun k => (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v j k)) hp)) t‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ B) :
    ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ < min δ (T - b) → ∀ j : ℕ,
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time b (T - ρ), ‖PParabolic.Existence.Internal.Evolution.affineTimeTranslation hbt (Nat.succ_pos j)
          (fun k => (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v j k)) hp)) hρ.le t‖ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T - ρ)) ≤ η := by
  intro η hη
  have hA : 0 ≤ A := (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _).trans (hV 0)
  have hB : 0 ≤ B := (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _).trans (hD 0)
  let Vbound := 2 * (T - b) ^ (1 / p.conjugate) * A ^ (1 / p.val)
  have hVbound : 0 ≤ Vbound := mul_nonneg
    (mul_nonneg (by norm_num) (Real.rpow_nonneg (sub_pos.mpr hbt).le _)) (Real.rpow_nonneg hA _)
  let ε := (η / 2) / (Vbound + 1)
  have hε : 0 < ε := div_pos (half_pos hη) (by linarith only [hVbound])
  have heq : ε * (Vbound + 1) = η / 2 :=
    div_mul_cancel₀ _ (ne_of_gt (by linarith only [hVbound] : 0 < Vbound + 1))
  have heps : ε * Vbound ≤ η / 2 := by
    rw [← heq]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hε.le
  obtain ⟨C, hC, hestimate⟩ := Wiener.Evolution.exists_affineTimeTranslation_H_estimate hn p ho hb hp hbt ε hε
  let Dbound := C * (T - b) ^ (1 / p.val) * B ^ (1 / p.conjugate)
  have hDbound : 0 ≤ Dbound := mul_nonneg
    (mul_nonneg hC (Real.rpow_nonneg (sub_pos.mpr hbt).le _)) (Real.rpow_nonneg hB _)
  let δ := (η / 2) / (Dbound + 1)
  have hδ : 0 < δ := div_pos (half_pos hη) (by linarith only [hDbound])
  have hδeq : (Dbound + 1) * δ = η / 2 :=
    mul_div_cancel₀ _ (ne_of_gt (by linarith only [hDbound] : 0 < Dbound + 1))
  refine ⟨δ, hδ, ?_⟩
  intro ρ hρ hr j
  have hρδ : ρ < δ := lt_of_lt_of_le hr (min_le_left _ _)
  have hρT : ρ < T - b := lt_of_lt_of_le hr (min_le_right _ _)
  have hterm : Dbound * ρ ≤ η / 2 := by
    rw [← hδeq]
    exact mul_le_mul (le_add_of_nonneg_right zero_le_one) hρδ.le hρ.le
      (by linarith only [hDbound] : 0 ≤ Dbound + 1)
  have hh := hestimate (j + 1) (Nat.succ_pos j) (v j) A B (hV j) (hD j) ρ hρ.le hρT
  have he : C * ((T - b) ^ (1 / p.val) * ρ * B ^ (1 / p.conjugate)) = Dbound * ρ := by
    dsimp only [Dbound]
    ring
  rw [he] at hh
  exact hh.trans (by change ε * Vbound + Dbound * ρ ≤ η; linarith only [heps, hterm])

/-- The exact source interpolation inequality, for every real finite r >= 1. -/
private theorem integral_rpow_affineTimeTranslation_H_le (hbt : b < T) (hK : 0 < K)
    (u : Fin (K + 1) → PParabolic.FunctionSpaces.ValueLp D) {Kbound r : ℝ} (hr : 1 ≤ r)
    (hu : ∀ k, ‖u k‖ ≤ Kbound) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (∫ t, ‖PParabolic.Existence.Internal.Evolution.affineTimeTranslation hbt hK u hρ t‖ ^ r ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T - ρ)) ≤
      (2 * Kbound) ^ (r - 1) *
        ∫ t, ‖PParabolic.Existence.Internal.Evolution.affineTimeTranslation hbt hK u hρ t‖ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T - ρ) :=
  PParabolic.Analysis.Internal.integral_norm_rpow_le_bound_mul_integral_norm hr
    (integrable_norm_affineTimeTranslation hbt hK u hρ)
    (Eventually.of_forall fun t => norm_affineTimeTranslation_le hbt hK u hu hρ t)

/-- Uniform H knot norms upgrade the common L1 modulus to every finite real H moment.
Kbound is the H norm bound; there is no spatial value cap or restriction p >= 2. -/
private theorem uniform_affineTimeTranslation_H_rpow_modulus (hbt : b < T)
    (v : (j : ℕ) → Fin ((j + 1) + 1) → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (A B Kbound : ℝ)
    (hV : ∀ j, (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T,
      ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt (Nat.succ_pos j) (v j) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ A)
    (hD : ∀ j, (∫ t, ‖PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative hn p ho hb hp hbt (Nat.succ_pos j)
      (fun k => (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v j k)) hp)) t‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ B)
    (hH : ∀ j k, ‖(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v j k)) hp)‖ ≤ Kbound) :
    ∀ r : ℝ, 1 ≤ r → ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ < min δ (T - b) → ∀ j : ℕ,
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time b (T - ρ), ‖PParabolic.Existence.Internal.Evolution.affineTimeTranslation hbt (Nat.succ_pos j)
          (fun k => (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v j k)) hp)) hρ.le t‖ ^ r ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T - ρ)) ≤ η := by
  intro r hr η hη
  have hK : 0 ≤ Kbound := (norm_nonneg _).trans (hH 0 0)
  let Q := (2 * Kbound) ^ (r - 1)
  have hQ : 0 ≤ Q := Real.rpow_nonneg (mul_nonneg (by norm_num) hK) _
  have hQ1 : 0 < Q + 1 := by linarith only [hQ]
  obtain ⟨δ, hδ, hmod⟩ := PParabolic.Existence.Internal.Evolution.uniform_affineTimeTranslation_H_modulus hn p ho hb hp hbt v A B hV hD
    (η / (Q + 1)) (div_pos hη hQ1)
  refine ⟨δ, hδ, fun ρ hρ hρδ j => ?_⟩
  calc
    _ ≤ Q * ∫ t, ‖PParabolic.Existence.Internal.Evolution.affineTimeTranslation hbt (Nat.succ_pos j)
        (fun k => (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v j k)) hp)) hρ.le t‖ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T - ρ) :=
      integral_rpow_affineTimeTranslation_H_le hbt (Nat.succ_pos j) _ hr (hH j) hρ.le
    _ ≤ Q * (η / (Q + 1)) := mul_le_mul_of_nonneg_left (hmod ρ hρ hρδ j) hQ
    _ ≤ (Q + 1) * (η / (Q + 1)) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (div_pos hη hQ1).le
    _ = η := mul_div_cancel₀ _ hQ1.ne'

/-- One Euler family has common translation moduli for its V approximants, H knots,
V steps, and dual steps. The initial datum is arbitrary in H, and the initial V
norms enter only through the mesh-weighted bound. -/
private theorem exists_euler_family_translation_moduli
    (hDboundary : PParabolic.Analysis.HasLipschitzBoundary D) (b T : ℝ) (hbt : b < T)
    (q₀ : PParabolic.FunctionSpaces.ValueLp D) (M : ℝ) (g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ)
    (hg : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T M g) :
    ∃ A B Kbound : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ Kbound ∧
    ∃ (v₀ : ℕ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
      (u : (j : ℕ) → Fin ((j + 1) + 1) → PParabolic.FunctionSpaces.ValueLp D)
      (w : (j : ℕ) → Fin (j + 1) → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
      (d : (j : ℕ) → Fin (j + 1) → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb),
    let Vknots := fun j => Fin.cases (v₀ j) (w j)
    (∀ j, PParabolic.Existence.Internal.IsFiniteDirichletEulerChain hn ho hb p hp (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (j + 1))
      ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v₀ j)) hp)) (PParabolic.Existence.Internal.Evolution.uniformCellReaction hbt (Nat.succ_pos j) g) (u j)) ∧
    (∀ j k, u j k.succ = (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w j k)) hp) ∧
      PParabolic.Existence.Internal.SatisfiesDirichletEulerEquation hn ho hb p hp (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (j + 1)) (u j k.castSucc)
        (PParabolic.Existence.Internal.Evolution.uniformCellReaction hbt (Nat.succ_pos j) g k) (w j k)) ∧
    (∀ j k v, d j k v = (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (j + 1))⁻¹ *
      inner ℝ (u j k.succ - u j k.castSucc) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp))) ∧
    Tendsto (fun j => (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v₀ j)) hp)) atTop (nhds q₀) ∧
    Tendsto (fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (j + 1) * ‖v₀ j‖ ^ p.val) atTop (nhds 0) ∧
    (∀ j (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T),
      (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt (Nat.succ_pos j) (Vknots j) t)) hp) =
        PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt (Nat.succ_pos j) (u j) t) ∧
    (∀ j, PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative hn p ho hb hp hbt (Nat.succ_pos j) (u j) =
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos j) (d j)) ∧
    (∀ j, (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt (Nat.succ_pos j) (Vknots j) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖ ^
      p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ A) ∧
    (∀ j, (∫ t, ‖PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative hn p ho hb hp hbt (Nat.succ_pos j) (u j) t‖ ^
      p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ B) ∧
    (∀ j k, ‖u j k‖ ≤ Kbound) ∧
    (∀ j (ρ : ℝ) (hρ : 0 ≤ ρ),
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b (T - ρ),
        ‖PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (ho := ho) (hb := hb) hp
          (PParabolic.Existence.Internal.Evolution.affineTimeTranslation hbt (Nat.succ_pos j) (u j) hρ t)‖ ^ p.conjugate
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T - ρ)) ≤ ρ ^ p.conjugate * B) ∧
    (∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ < min δ (T - b) → ∀ j : ℕ,
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time b (T - ρ), ‖PParabolic.Existence.Internal.Evolution.affineTimeTranslation hbt (Nat.succ_pos j) (u j) hρ.le t‖
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T - ρ)) ≤ η) ∧
    (∀ r : ℝ, 1 ≤ r → ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ < min δ (T - b) → ∀ j : ℕ,
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time b (T - ρ), ‖PParabolic.Existence.Internal.Evolution.affineTimeTranslation hbt (Nat.succ_pos j) (u j) hρ.le t‖ ^ r
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T - ρ)) ≤ η) := by
  obtain ⟨C₁, C, Cδ, Binit, hC₁, hC, hCδ, hBinit, v₀, u, w, d, hfamily⟩ :=
    PParabolic.Existence.Internal.Evolution.exists_euler_approximation_family hn ho hb p hp hDboundary b T hbt q₀ M g hg
  dsimp only at hfamily
  obtain ⟨_, _, hinit, hweighted, _, _, hchain, hstep, haction, _, _, hJhat, _, _, _, _, _,
    hknots, _, _, _, _, hD, hVhat, _⟩ := hfamily
  let Vknots : (j : ℕ) → Fin ((j + 1) + 1) → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb :=
    fun j k => Fin.cases (v₀ j) (w j) k
  let E := (‖q₀‖ + 1) ^ 2 + C * (T - b) * |M| ^ p.conjugate
  let A := (2 : ℝ) ^ (p.val - 1) * (Binit + 2 * E)
  let B := Cδ * ((‖q₀‖ + 1) ^ 2 + (T - b) * |M| ^ p.conjugate)
  have hA0 : 0 ≤ A := (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _).trans (hVhat 0)
  have hB0 : 0 ≤ B := (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _).trans (hD 0)
  have hVknots (j : ℕ) (k : Fin ((j + 1) + 1)) : (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (Vknots j k)) hp) = u j k := by
    refine Fin.cases ?_ (fun k => ?_) k
    · exact (hchain j).1.symm
    · exact (hstep j k).1.symm
  have hfun (j : ℕ) : (fun k => (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (Vknots j k)) hp)) = u j := funext (hVknots j)
  have hcanonical (j : ℕ) : PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative hn p ho hb hp hbt (Nat.succ_pos j) (u j) =
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos j) (d j) := by
    rw [PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative, PParabolic.Existence.Internal.Evolution.affineDualSlopes_eq_of_action hn p ho hb hp (u j) (d j) (haction j)]
  have hDcanonical (j : ℕ) :
      (∫ t, ‖PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative hn p ho hb hp hbt (Nat.succ_pos j) (u j) t‖ ^ p.conjugate
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ B := by rw [hcanonical]; exact hD j
  have hDknots (j : ℕ) :
      (∫ t, ‖PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative hn p ho hb hp hbt (Nat.succ_pos j)
        (fun k => (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (Vknots j k)) hp)) t‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ B := by
    rw [hfun]; exact hDcanonical j
  have hH (j : ℕ) (k : Fin ((j + 1) + 1)) : ‖u j k‖ ≤ Real.sqrt E :=
    Real.le_sqrt_of_sq_le (hknots j k)
  have hHknots (j : ℕ) (k : Fin ((j + 1) + 1)) :
      ‖(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (Vknots j k)) hp)‖ ≤ Real.sqrt E := by rw [hVknots]; exact hH j k
  have hmod := PParabolic.Existence.Internal.Evolution.uniform_affineTimeTranslation_H_modulus hn p ho hb hp hbt Vknots A B hVhat hDknots
  have hrmod := uniform_affineTimeTranslation_H_rpow_modulus hn p ho hb hp hbt Vknots A B
    (Real.sqrt E) hVhat hDknots hHknots
  simp_rw [hfun] at hmod hrmod
  refine ⟨A, B, Real.sqrt E, hA0, hB0, Real.sqrt_nonneg E, v₀, u, w, d, ?_⟩
  dsimp only
  refine ⟨hchain, hstep, haction, hinit, hweighted, hJhat, hcanonical, hVhat, hDcanonical,
    hH, ?_, hmod, hrmod⟩
  intro j ρ hρ
  exact (integral_rpow_dual_affineTimeTranslation_le hn p ho hb hp hbt (Nat.succ_pos j) (u j) hρ).trans
    (mul_le_mul_of_nonneg_left (hDcanonical j) (Real.rpow_nonneg hρ _))

end Wiener.Evolution
end
