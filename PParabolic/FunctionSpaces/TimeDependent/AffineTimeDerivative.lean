/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.TimeDependent.AffineProfiles
public import PParabolic.FunctionSpaces.TimeDependent.TimeIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
public import PParabolic.FunctionSpaces.GelfandTriple.GelfandCore
public import PParabolic.Analysis.EuclideanMidpointCauchy
public import PParabolic.Analysis.LipschitzBoundary
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Data.Real.ConjExponents
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PParabolic.Analysis.QuadraticMidpointCauchy
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletL1
public import PParabolic.FunctionSpaces.Sobolev.Energy.SpaceOperations
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution


/-! The distributional dual derivative of the actual continuous affine H path.
The knots belong only to H. The derivative is the canonical H-to-V* image of
its cell slopes, on the original open time carrier. -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal
namespace Wiener.Evolution

variable {b T : ℝ} {K : ℕ}

private theorem sum_node_differences (a : Fin (K + 1) → ℝ) :
    (∑ k : Fin K, (a k.succ - a k.castSucc)) = a (Fin.last K) - a 0 := by
  have h₁ := Fin.sum_univ_succ a
  have h₂ := Fin.sum_univ_castSucc a
  rw [Finset.sum_sub_distrib]
  linarith only [h₁, h₂]

private theorem integrable_step_mul_continuous (hbt : b < T) (hK : 0 < K)
    (d : Fin K → ℝ) (φ : ℝ → ℝ) (hφ : Continuous φ) :
    Integrable (fun t => PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK d t * φ t.val) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ.continuousOn
  exact (PParabolic.FunctionSpaces.Internal.Evolution.integrable_uniformStepProfile hbt hK d).mul_bdd
    (hφ.comp continuous_subtype_val).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => hC t.val ⟨t.property.1.le, t.property.2.le⟩)

/-- The scalar compact-time-test identity for arbitrary real affine knots. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.integral_affineProfile_mul_deriv (hbt : b < T) (hK : 0 < K)
    (u : Fin (K + 1) → ℝ) (φ : ℝ → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hsupp : tsupport φ ⊆ Ioo b T) :
    (∫ t, PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt hK u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      -(∫ t, PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK
        (fun k => (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K)⁻¹ * (u k.succ - u k.castSucc)) t * φ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  let d : Fin K → ℝ := fun k => (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K)⁻¹ * (u k.succ - u k.castSucc)
  have hdφ : Continuous (deriv φ) := hφ.continuous_deriv (by simp)
  have hdiffφ (x : ℝ) : HasDerivAt φ (deriv φ x) x :=
    (hφ.differentiable (by simp) x).hasDerivAt
  have hleft : Integrable
      (fun t => PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt hK u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) * deriv φ t.val)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    PParabolic.FunctionSpaces.Internal.Evolution.integrable_timeMeasure_of_continuous_closed _
      ((PParabolic.FunctionSpaces.Internal.Evolution.continuous_affineProfile hbt hK u).mul (hdφ.comp continuous_subtype_val))
  have hright := Wiener.Evolution.integrable_step_mul_continuous hbt hK d φ hφ.continuous
  have hcell (k : Fin K) :
      (∫ t, PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt hK u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) * deriv φ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ)) =
      u k.succ * φ (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ).val -
        u k.castSucc * φ (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc).val -
      (∫ t, PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK d t * φ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ)) := by
    let a := (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc).val
    let c := (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ).val
    let L : ℝ → ℝ := fun x => u k.castSucc +
      ((x - a) / PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K) * (u k.succ - u k.castSucc)
    have hL (x : ℝ) : HasDerivAt L (d k) x := by
      simpa only [L, d, one_div, id_eq] using!
        ((((hasDerivAt_id x).sub_const a).div_const (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K)).mul_const
          (u k.succ - u k.castSucc)).const_add (u k.castSucc)
    have hc : a ≤ c := (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_castSucc_lt_succ hbt hK k).le
    have hLa : L a = u k.castSucc := by simp only [L, sub_self, zero_div, zero_mul, add_zero]
    have hLc : L c = u k.succ := by
      change u k.castSucc + ((PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ).val -
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc).val) / PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K *
        (u k.succ - u k.castSucc) = u k.succ
      rw [PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_succ_sub, div_self (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hbt hK).ne']
      ring
    have hleftcell :
        (∫ t, PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt hK u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) * deriv φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ)) =
        ∫ x in a..c, L x * deriv φ x := by
      rw [← PParabolic.FunctionSpaces.Internal.Evolution.integral_timeSliceMeasure_comp _ _ hc]
      apply setIntegral_congr_fun (PParabolic.FunctionSpaces.Internal.Evolution.measurableSet_timeSlice _ _)
      intro t ht
      dsimp only
      rw [PParabolic.FunctionSpaces.Internal.Evolution.affineProfile_eq_left_add hbt hK u k (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) ht.1.le ht.2]
      rfl
    have hrightcell :
        (∫ t, PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK d t * φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ)) =
        ∫ x in a..c, d k * φ x := by
      rw [← PParabolic.FunctionSpaces.Internal.Evolution.integral_timeSliceMeasure_comp _ _ hc]
      apply setIntegral_congr_fun (PParabolic.FunctionSpaces.Internal.Evolution.measurableSet_timeSlice _ _)
      intro t ht
      dsimp only
      rw [PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile_eq_on_cell hbt hK d k t ht]
    rw [hleftcell, hrightcell]
    have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun x _ => hL x) (fun x _ => hdiffφ x)
      (intervalIntegrable_const : IntervalIntegrable (fun _ => d k) volume a c)
      (hdφ.intervalIntegrable a c)
    rw [hLa, hLc] at hparts
    exact hparts
  rw [PParabolic.FunctionSpaces.Internal.Evolution.integral_eq_sum_timeSlice hbt hK _ hleft,
    PParabolic.FunctionSpaces.Internal.Evolution.integral_eq_sum_timeSlice hbt hK _ hright]
  simp_rw [hcell]
  rw [Finset.sum_sub_distrib, Wiener.Evolution.sum_node_differences
    (fun j => u j * φ (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK j).val)]
  have hbφ : φ b = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro h
    exact (lt_irrefl b) (hsupp h).1
  have hTφ : φ T = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro h
    exact (lt_irrefl T) (hsupp h).2
  simp only [PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_last, PParabolic.FunctionSpaces.Internal.Evolution.terminalTime_val, PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_zero, PParabolic.FunctionSpaces.Internal.Evolution.initialTime_val,
    hbφ, hTφ, mul_zero, sub_self, zero_sub]

/-- Pairing the actual H path with a fixed H vector commutes with affine interpolation. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.inner_affinePath {n : ℕ} {D : Set (PParabolic.Space n)} (hbt : b < T) (hK : 0 < K)
    (u : Fin (K + 1) → PParabolic.FunctionSpaces.ValueLp D) (v : PParabolic.FunctionSpaces.ValueLp D) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) :
    inner ℝ (PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt hK u t) v =
      PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt hK (fun j => inner ℝ (u j) v) t := by
  simp only [PParabolic.FunctionSpaces.Internal.Evolution.affinePath_apply, PParabolic.FunctionSpaces.Internal.Evolution.affineProfile, inner_add_left, sum_inner,
    real_inner_smul_left, inner_sub_left, smul_eq_mul]

variable {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
  (ho : IsOpen D) (hb : Bornology.IsBounded D)
  (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)

/-- The literal inverse-step H differences, mapped by the canonical H-to-V* operator. -/
def _root_.PParabolic.FunctionSpaces.Internal.Evolution.affineDualSlopes (b T : ℝ) {K : ℕ} (u : Fin (K + 1) → PParabolic.FunctionSpaces.ValueLp D) :
    Fin K → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb :=
  fun k => PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual hp
    ((PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K)⁻¹ • (u k.succ - u k.castSucc))

/-- The canonical dual derivative on the original open interval, with the source cell convention. -/
def _root_.PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative (hbt : b < T) (hK : 0 < K)
    (u : Fin (K + 1) → PParabolic.FunctionSpaces.ValueLp D) : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb :=
  PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK (PParabolic.FunctionSpaces.Internal.Evolution.affineDualSlopes hn p ho hb hp b T u)

/-- The exact H pairing and inverse-step normalization, for arbitrary H knots. -/
@[simp] theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.affineDualSlopes_apply (u : Fin (K + 1) → PParabolic.FunctionSpaces.ValueLp D) (k : Fin K)
    (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    PParabolic.FunctionSpaces.Internal.Evolution.affineDualSlopes hn p ho hb hp b T u k v =
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K)⁻¹ * inner ℝ (u k.succ - u k.castSucc)
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) := by
  rw [PParabolic.FunctionSpaces.Internal.Evolution.affineDualSlopes, PParabolic.FunctionSpaces.DirichletSpace.hToDual_apply, real_inner_smul_left]

/-- Evaluating the derivative against a V test is the literal scalar slope profile. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative_apply (hbt : b < T) (hK : 0 < K)
    (u : Fin (K + 1) → PParabolic.FunctionSpaces.ValueLp D) (t : PParabolic.FunctionSpaces.Evolution.Time b T) (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative hn p ho hb hp hbt hK u t v =
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK
        (fun k => (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K)⁻¹ *
          (inner ℝ (u k.succ) (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) -
            inner ℝ (u k.castSucc) (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v))) t := by
  simp only [PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative, PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile_apply, PParabolic.FunctionSpaces.Internal.Evolution.affineDualSlopes_apply,
    inner_sub_left]

/-- Finite-valued canonical derivatives belong to every time Lp space, including infinity. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.memLp_affineDualDerivative (hbt : b < T) (hK : 0 < K)
    (u : Fin (K + 1) → PParabolic.FunctionSpaces.ValueLp D) (r : ℝ≥0∞) :
    MemLp (PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative hn p ho hb hp hbt hK u) r (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
  PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hbt hK (PParabolic.FunctionSpaces.Internal.Evolution.affineDualSlopes hn p ho hb hp b T u) r

/-- The source Hölder-conjugate membership requires no bound on the arbitrary H knots. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.memLp_affineDualDerivative_conjugate (hbt : b < T) (hK : 0 < K)
    (u : Fin (K + 1) → PParabolic.FunctionSpaces.ValueLp D) :
    MemLp (PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative hn p ho hb hp hbt hK u)
      (ENNReal.ofReal p.conjugate) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
  PParabolic.FunctionSpaces.Internal.Evolution.memLp_affineDualDerivative hn p ho hb hp hbt hK u _

/-- The actual continuous affine H path has its canonical distributional dual derivative.
No knot is required to belong to V; all spatial tests retain the original value map J. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.hasDistributionalTimeDerivative_affinePath (hbt : b < T) (hK : 0 < K)
    (u : Fin (K + 1) → PParabolic.FunctionSpaces.ValueLp D) :
    PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp (PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt hK u)
      (PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative hn p ho hb hp hbt hK u) := by
  intro v φ hφ _hcompact hsupp
  simp_rw [PParabolic.FunctionSpaces.Evolution.HPath.interior, PParabolic.FunctionSpaces.Internal.Evolution.inner_affinePath, PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative_apply]
  exact PParabolic.FunctionSpaces.Internal.Evolution.integral_affineProfile_mul_deriv hbt hK
    (fun j => inner ℝ (u j) (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v)) φ hφ hsupp

end Wiener.Evolution
end
