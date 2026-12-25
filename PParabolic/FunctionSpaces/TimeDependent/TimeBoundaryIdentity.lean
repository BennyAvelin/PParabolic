/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- Scalar integration by parts on the real line gives both endpoint terms. -/
module

public import PParabolic.FunctionSpaces.TimeDependent.DistributionalPrimitive
public import PParabolic.FunctionSpaces.GelfandTriple.GelfandEnergy
public import PParabolic.FunctionSpaces.TimeDependent.EvolutionSpaces
import PParabolic.FunctionSpaces.TimeDependent.TimeIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm


/-! Full endpoint integration by parts for the original continuous H path.
The compact distributional tests determine each scalar observation up to a
constant; continuity fixes both endpoint traces. No H derivative is assumed. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace Wiener.Evolution
variable {b T : ℝ}

private def realLift (d : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) (x : ℝ) : ℝ :=
  if hx : x ∈ Ioo b T then d ⟨x, hx⟩ else 0

private theorem realLift_coe (d : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
    realLift d t.val = d t := by
  simp only [realLift, dif_pos t.property]

private theorem integral_comp (f : ℝ → ℝ) :
    (∫ t, f t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) = ∫ x in Ioo b T, f x :=
  integral_subtype_comap measurableSet_Ioo f

private theorem integral_slice (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (hst : s.val ≤ t.val)
    (f : ℝ → ℝ) :
    (∫ τ, f τ.val ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) = ∫ x in s.val..t.val, f x := by
  change (∫ τ in PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t, f τ.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) = _
  rw [← integral_indicator (PParabolic.FunctionSpaces.Internal.Evolution.measurableSet_timeSlice s t)]
  have hi : (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T => (PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t).indicator (fun τ => f τ.val) τ) =
      fun τ => (Ioc s.val t.val).indicator f τ.val := by
    funext τ
    exact Set.indicator_comp_right (s := Ioc s.val t.val)
      (g := f) (x := τ) (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
  rw [hi, integral_comp, setIntegral_indicator measurableSet_Ioc,
    intervalIntegral.integral_of_le hst]
  apply setIntegral_congr_set
  filter_upwards [Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ)) (a := s.val) (b := t.val)] with x hx
  change (x ∈ Ioo b T ∩ Ioc s.val t.val) ↔ x ∈ Ioc s.val t.val
  constructor
  · exact And.right
  · intro h
    have h' := (hx).mpr h
    exact ⟨⟨lt_of_le_of_lt s.property.1 h'.1,
      lt_of_lt_of_le h'.2 t.property.2⟩, h⟩

private theorem integrableOn_realLift {d : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ}
    (hd : Integrable d (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) : IntegrableOn (realLift d) (Ioo b T) := by
  change Integrable (realLift d) (volume.restrict (Ioo b T))
  rw [← map_comap_subtype_coe measurableSet_Ioo]
  apply (MeasurableEmbedding.subtype_coe measurableSet_Ioo).integrable_map_iff.mpr
  simpa only [Function.comp_def, realLift_coe, PParabolic.FunctionSpaces.Evolution.timeMeasure] using hd

private theorem intervalIntegrable_realLift {d : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ}
    (hd : Integrable d (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) (hbt : b < T) :
    IntervalIntegrable (realLift d) volume b T := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hbt.le, integrableOn_Ioc_iff_integrableOn_Ioo]
  exact integrableOn_realLift hd

private theorem primitive_eq_intervalIntegral (hbt : b < T) (d : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) : PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hbt d t = ∫ x in b..t.val, realLift d x := by
  change _ = ∫ x in (PParabolic.FunctionSpaces.Evolution.initialTime hbt).val..t.val, realLift d x
  rw [PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive, ← integral_slice (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t t.property.1]
  apply integral_congr_ae
  exact Eventually.of_forall fun τ => (realLift_coe d τ).symm

private theorem integrable_closed (f : PParabolic.FunctionSpaces.Evolution.ClosedTime b T → ℝ) (hf : Continuous f) :
    Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => f (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  obtain ⟨C, hC⟩ := (isCompact_range hf).isBounded.exists_norm_le
  exact (integrable_const C).mono'
    (hf.comp (PParabolic.FunctionSpaces.Internal.Evolution.continuous_timeToClosed b T)).aestronglyMeasurable
    (Eventually.of_forall fun t => hC _ (mem_range_self (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))


/-- A scalar continuous weak path has the literal primitive increments at every closed time. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.scalar_path_eq_add_bochnerPrimitive (hbt : b < T)
    (u : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ℝ)) {d : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ}
    (hd : Integrable d (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo b T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, d t * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    ∀ t, u t = u (PParabolic.FunctionSpaces.Evolution.initialTime hbt) + PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hbt d t := by
  have hfull : ∀ (L : ℝ →L[ℝ] ℝ) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Ioo b T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, L (u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, L (d t) * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    intro L φ hφ hc hs
    have hL (x : ℝ) : L x = L 1 * x := by
      simpa only [smul_eq_mul, mul_one, mul_comm] using L.map_smul x 1
    have h₁ : (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => L (u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) * deriv φ t.val) =
        fun t => L 1 * (u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) * deriv φ t.val) := by
      funext t
      rw [hL]
      ring
    have h₂ : (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => L (d t) * φ t.val) =
        fun t => L 1 * (d t * φ t.val) := by
      funext t
      rw [hL]
      ring
    rw [h₁, h₂, integral_const_mul, integral_const_mul, hweak φ hφ hc hs, mul_neg]
  obtain ⟨c, hc⟩ := PParabolic.FunctionSpaces.Internal.Evolution.exists_ae_eq_add_bochnerPrimitive hbt
    (Wiener.Evolution.integrable_closed _ u.continuous) hd hfull
  let w : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ℝ) := ⟨fun t => c + PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hbt d t,
    continuous_const.add (PParabolic.FunctionSpaces.Internal.Evolution.continuous_bochnerPrimitive hbt hd)⟩
  have he : u = w := PParabolic.FunctionSpaces.Internal.Evolution.closedTime_path_eq_of_ae_eq hbt u w hc
  have hi : u (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = c := by
    rw [he]
    change c + PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hbt d (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = c
    rw [PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive_initial, add_zero]
  intro t
  rw [hi, he]
  rfl

/-- Full scalar integration by parts, retaining both closed endpoint terms. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.scalar_path_integral_mul_deriv_boundary (hbt : b < T)
    (u : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ℝ)) {d : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ}
    (hd : Integrable d (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo b T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, d t * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      u (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) * φ T - u (PParabolic.FunctionSpaces.Evolution.initialTime hbt) * φ b -
        ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, d t * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
  let f := Wiener.Evolution.realLift d
  let F : ℝ → ℝ := fun x => u (PParabolic.FunctionSpaces.Evolution.initialTime hbt) + ∫ s in b..x, f s
  have hf := Wiener.Evolution.intervalIntegrable_realLift hd hbt
  have hF : AbsolutelyContinuousOnInterval F b T :=
    ((contDiff_const : ContDiff ℝ (1 : ℕ∞) (fun _ : ℝ => u (PParabolic.FunctionSpaces.Evolution.initialTime hbt))).contDiffOn.absolutelyContinuousOnInterval).add
      (hf.absolutelyContinuousOnInterval_intervalIntegral (left_mem_uIcc : b ∈ uIcc b T))
  have hφac := (hφ.of_le (by norm_num)).contDiffOn.absolutelyContinuousOnInterval
    (a := b) (b := T)
  have hparts := hF.integral_mul_deriv_eq_deriv_mul hφac
  have hFd : (∫ x in b..T, deriv F x * φ x) = ∫ x in b..T, f x * φ x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [(IntervalIntegrable.ae_hasDerivAt_integral hf)] with x hx hxmem
    have hx' := (hx (uIoc_subset_uIcc hxmem) b left_mem_uIcc).const_add (u (PParabolic.FunctionSpaces.Evolution.initialTime hbt))
    rw [hx'.deriv]
  rw [hFd] at hparts
  have hFu (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) : F t.val = u t := by
    rw [PParabolic.FunctionSpaces.Internal.Evolution.scalar_path_eq_add_bochnerPrimitive hbt u hd hweak t,
      Wiener.Evolution.primitive_eq_intervalIntegral]
  have hleft : (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) * deriv φ t.val) =
      fun t => F t.val * deriv φ t.val := by
    funext t
    exact congrArg (fun z => z * deriv φ t.val) (hFu (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)).symm
  have hright : (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => d t * φ t.val) =
      fun t => f t.val * φ t.val := by
    funext t
    exact congrArg (fun z => z * φ t.val) (Wiener.Evolution.realLift_coe d t).symm
  rw [hleft, hright, Wiener.Evolution.integral_comp (fun x => F x * deriv φ x),
    Wiener.Evolution.integral_comp (fun x => f x * φ x),
    ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hbt.le, ← intervalIntegral.integral_of_le hbt.le]
  have hT : F T = u (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) := hFu (PParabolic.FunctionSpaces.Evolution.terminalTime hbt)
  have hb : F b = u (PParabolic.FunctionSpaces.Evolution.initialTime hbt) := hFu (PParabolic.FunctionSpaces.Evolution.initialTime hbt)
  rw [hT, hb] at hparts
  exact hparts

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D}

/-- Both full boundary-test integrands are integrable; no trace integrability is assumed. -/
private theorem HPath_boundary_test_integrable
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    (U : PParabolic.FunctionSpaces.Evolution.HPath D b T) {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (hd : Integrable d (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior U t)
      (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) * deriv φ t.val) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
    Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => d t v * φ t.val) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  constructor
  · exact integrable_closed _ ((U.continuous.inner continuous_const).mul
      ((hφ.continuous_deriv (by simp)).comp continuous_subtype_val))
  · exact (PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive_test_integrable hbt hd (ContinuousLinearMap.apply ℝ ℝ v) hφ).2

/-- Every original V observation of a continuous H path obeys the full boundary
identity for every smooth real test, derived from the original compact tests. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.integral_inner_HPath_mul_deriv_boundary
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    (U : PParabolic.FunctionSpaces.Evolution.HPath D b T) {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (hd : Integrable d (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hweak : PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp U d)
    (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior U t) (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) *
      deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      inner ℝ (U (PParabolic.FunctionSpaces.Evolution.terminalTime hbt)) (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) * φ T -
      inner ℝ (U (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) * φ b -
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, d t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
  let u : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ℝ) := ⟨fun t => inner ℝ (U t) (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v),
    U.continuous.inner continuous_const⟩
  have hdv : Integrable (fun t => d t v) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    (ContinuousLinearMap.apply ℝ ℝ v).integrable_comp hd
  exact PParabolic.FunctionSpaces.Internal.Evolution.scalar_path_integral_mul_deriv_boundary hbt u hdv (hweak v) hφ

end Wiener.Evolution
end


noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace PParabolic.FunctionSpaces.Internal.Evolution

variable {n : ℕ} {hn : 2 ≤ n} {D : Set (PParabolic.Space n)}
  {p : PParabolic.Exponent} {ho : IsOpen D} {hb : Bornology.IsBounded D}
  {b T : ℝ}

private def scalarDerivativeLift
    (g : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) (x : ℝ) : ℝ :=
  if hx : x ∈ Ioo b T then g ⟨x, hx⟩ else 0

private theorem scalarDerivativeLift_coe
    (g : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
    scalarDerivativeLift g t.val = g t := by
  simp only [scalarDerivativeLift, dif_pos t.property]

private theorem integrableOn_scalarDerivativeLift
    {g : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ}
    (hg : Integrable g (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    IntegrableOn (scalarDerivativeLift g) (Ioo b T) := by
  change Integrable (scalarDerivativeLift g) (volume.restrict (Ioo b T))
  rw [← map_comap_subtype_coe measurableSet_Ioo]
  apply (MeasurableEmbedding.subtype_coe measurableSet_Ioo).integrable_map_iff.mpr
  simpa only [Function.comp_def, scalarDerivativeLift_coe,
    PParabolic.FunctionSpaces.Evolution.timeMeasure] using hg

private theorem intervalIntegrable_scalarDerivativeLift
    {g : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ}
    (hg : Integrable g (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hbt : b < T) :
    IntervalIntegrable (scalarDerivativeLift g) volume b T := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hbt.le,
    integrableOn_Ioc_iff_integrableOn_Ioo]
  exact integrableOn_scalarDerivativeLift hg

private theorem scalarPrimitive_eq_intervalIntegral (hbt : b < T)
    (g : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) :
    PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hbt g t =
      ∫ x in b..t.val, scalarDerivativeLift g x := by
  change _ = ∫ x in (PParabolic.FunctionSpaces.Evolution.initialTime hbt).val..t.val,
    scalarDerivativeLift g x
  rw [PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive,
    ← PParabolic.FunctionSpaces.Internal.Evolution.integral_timeSliceMeasure_comp (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t t.property.1]
  apply integral_congr_ae
  exact Eventually.of_forall fun τ => (scalarDerivativeLift_coe g τ).symm

/-- For the original continuous H path, every scalar observation has the full
boundary formula against a C¹ test on the closed interval. -/
theorem integral_inner_mul_deriv_eq_boundary_sub
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    (u : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (d : Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hweak : PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative
      hn p ho hb hp u (fun t => d t))
    (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (eta : ℝ → ℝ) (heta : ContDiffOn ℝ 1 eta (Icc b T)) :
    -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T,
        inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior u t)
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) *
        derivWithin eta (Icc b T) t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      inner ℝ (u (PParabolic.FunctionSpaces.Evolution.initialTime hbt))
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) * eta b -
      inner ℝ (u (PParabolic.FunctionSpaces.Evolution.terminalTime hbt))
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) * eta T +
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, d t v * eta t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
  let μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b T
  let value := PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v
  let f : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ℝ) :=
    ⟨fun t => inner ℝ (u t) value, u.continuous.inner continuous_const⟩
  let g : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun t => d t v
  have hd : Integrable (fun t => d t) μ :=
    (Lp.memLp d).integrable p.dual.q_one_lt.le
  have hdg : Integrable g μ := (ContinuousLinearMap.apply ℝ ℝ v).integrable_comp hd
  have hprimitive := PParabolic.FunctionSpaces.Internal.Evolution.scalar_path_eq_add_bochnerPrimitive
    hbt f hdg (hweak v)
  let F : ℝ → ℝ := fun x => f (PParabolic.FunctionSpaces.Evolution.initialTime hbt) +
    ∫ s in b..x, scalarDerivativeLift g s
  have hLift := intervalIntegrable_scalarDerivativeLift hdg hbt
  have hF : AbsolutelyContinuousOnInterval F b T := by
    have hconstOn : ContDiffOn ℝ 1
        (fun _ : ℝ => f (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) (uIcc b T) :=
      (contDiff_const : ContDiff ℝ (1 : ℕ∞)
        (fun _ : ℝ => f (PParabolic.FunctionSpaces.Evolution.initialTime hbt))).contDiffOn.mono
          (by exact Set.subset_univ _)
    have hconst : AbsolutelyContinuousOnInterval
        (fun _ : ℝ => f (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) b T :=
      hconstOn.absolutelyContinuousOnInterval
    change AbsolutelyContinuousOnInterval
      ((fun _ : ℝ => f (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) +
        fun x => ∫ s in b..x, scalarDerivativeLift g s) b T
    exact hconst.add
      (hLift.absolutelyContinuousOnInterval_intervalIntegral (left_mem_uIcc : b ∈ uIcc b T))
  have heta' : ContDiffOn ℝ 1 eta (uIcc b T) := by
    simpa only [uIcc_of_le hbt.le] using heta
  have heta : AbsolutelyContinuousOnInterval eta b T :=
    heta'.absolutelyContinuousOnInterval (a := b) (b := T)
  have hparts := hF.integral_mul_deriv_eq_deriv_mul heta
  have hFd : (∫ x in b..T, deriv F x * eta x) =
      ∫ x in b..T, scalarDerivativeLift g x * eta x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [(IntervalIntegrable.ae_hasDerivAt_integral hLift)] with x hx hxmem
    have hx' := (hx (uIoc_subset_uIcc hxmem) b left_mem_uIcc).const_add
      (f (PParabolic.FunctionSpaces.Evolution.initialTime hbt))
    rw [hx'.deriv]
  rw [hFd] at hparts
  have hpath (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) : F t.val = f t := by
    calc
      F t.val = f (PParabolic.FunctionSpaces.Evolution.initialTime hbt) +
          ∫ x in b..t.val, scalarDerivativeLift g x := rfl
      _ = f (PParabolic.FunctionSpaces.Evolution.initialTime hbt) +
          PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hbt g t :=
        congrArg _ (scalarPrimitive_eq_intervalIntegral hbt g t).symm
      _ = f t := (hprimitive t).symm
  have hleftAe :
      (fun t : PParabolic.FunctionSpaces.Evolution.Time b T =>
        inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior u t) value *
          derivWithin eta (Icc b T) t.val) =ᵐ[μ]
      (fun t => F t.val * deriv eta t.val) := by
    filter_upwards [] with t
    have hval : inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior u t) value =
        F t.val := by
      change f (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) = F t.val
      exact (hpath (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)).symm
    rw [hval, derivWithin_of_mem_nhds (Icc_mem_nhds t.property.1 t.property.2)]
  have hrightAe :
      (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => d t v * eta t.val) =ᵐ[μ]
      (fun t => scalarDerivativeLift g t.val * eta t.val) := by
    filter_upwards [] with t
    simp [g, scalarDerivativeLift_coe]
  have hleft :
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T,
        inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior u t) value *
          derivWithin eta (Icc b T) t.val ∂μ) = ∫ x in b..T, F x * deriv eta x := by
    rw [integral_congr_ae hleftAe]
    change (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T,
      F t.val * deriv eta t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) = _
    calc
      _ = ∫ x in Ioo b T, F x * deriv eta x :=
        integral_subtype_comap measurableSet_Ioo (fun x => F x * deriv eta x)
      _ = ∫ x in b..T, F x * deriv eta x := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hbt.le]
  have hright :
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, d t v * eta t.val ∂μ) =
        ∫ x in b..T, scalarDerivativeLift g x * eta x := by
    rw [integral_congr_ae hrightAe]
    change (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T,
      scalarDerivativeLift g t.val * eta t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) = _
    calc
      _ = ∫ x in Ioo b T, scalarDerivativeLift g x * eta x :=
        integral_subtype_comap measurableSet_Ioo
          (fun x => scalarDerivativeLift g x * eta x)
      _ = ∫ x in b..T, scalarDerivativeLift g x * eta x := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hbt.le]
  have hbF : F b = inner ℝ (u (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) value := by
    have h := hpath (PParabolic.FunctionSpaces.Evolution.initialTime hbt)
    have h' : F b = f (PParabolic.FunctionSpaces.Evolution.initialTime hbt) := by
      simpa only [PParabolic.FunctionSpaces.Internal.Evolution.initialTime_val] using h
    calc
      F b = f (PParabolic.FunctionSpaces.Evolution.initialTime hbt) := h'
      _ = inner ℝ (u (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) value := rfl
  have hTF : F T = inner ℝ (u (PParabolic.FunctionSpaces.Evolution.terminalTime hbt)) value := by
    have h := hpath (PParabolic.FunctionSpaces.Evolution.terminalTime hbt)
    have h' : F T = f (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) := by
      simpa only [PParabolic.FunctionSpaces.Internal.Evolution.terminalTime_val] using h
    calc
      F T = f (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) := h'
      _ = inner ℝ (u (PParabolic.FunctionSpaces.Evolution.terminalTime hbt)) value := rfl
  rw [hleft, hright]
  rw [hTF, hbF] at hparts
  linarith

/-- When the C¹ test
vanishes near the terminal time, the terminal boundary term is zero. -/
theorem integral_inner_mul_deriv_of_vanish_near_terminal
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    (u : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (d : Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hweak : PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative
      hn p ho hb hp u (fun t => d t))
    (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (eta : ℝ → ℝ) (heta : ContDiffOn ℝ 1 eta (Icc b T))
    (hvanish : ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Icc (T - ε) T, eta t = 0) :
    -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T,
        inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior u t)
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) *
        derivWithin eta (Icc b T) t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      inner ℝ (u (PParabolic.FunctionSpaces.Evolution.initialTime hbt))
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) * eta b +
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, d t v * eta t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
  obtain ⟨ε, hε, hzero⟩ := hvanish
  have hT : eta T = 0 := hzero T ⟨by linarith, le_rfl⟩
  rw [integral_inner_mul_deriv_eq_boundary_sub hp hbt u d hweak v eta heta, hT, mul_zero, sub_zero]


end PParabolic.FunctionSpaces.Internal.Evolution
end
