/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/-
Real-line integral adapters and scalar primitive integration-by-parts proof adapted
from PParabolic/FunctionSpaces/TimeDependent/TimeBoundaryIdentity.lean (Benny Avelin, 2026); integrability
adapters adapted from PParabolic/FunctionSpaces/TimeDependent/DistributionalPrimitive.lean (same author).
-/
module
public import PParabolic.Analysis.ConjugateExponent
public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.FundamentalTheorem
import PParabolic.FunctionSpaces.TimeDependent.TimeBoundaryIdentity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution
namespace Wiener.Evolution.AbstractEnergy
end Wiener.Evolution.AbstractEnergy


/-! Initial traces for arbitrary real dense continuous Hilbert embeddings.
The original scalar compact-test derivative supplies an actual absolutely continuous
dual-space path, all closed-time values and increments. C¹ tests on the closed
interval retain both endpoint terms and identify the original initial H value.
-/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.Evolution.AbstractEnergy


private def included {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (j : V →L[ℝ] H) :
    H →L[ℝ] StrongDual ℝ V :=
  ((ContinuousLinearMap.compL ℝ V H ℝ).flip j).comp (innerSL ℝ)

private theorem memLp_closed_path {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {a b : ℝ} (q : ℝ≥0∞) (u : C(PParabolic.FunctionSpaces.Evolution.ClosedTime a b, X)) :
    MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
  obtain ⟨C, hC⟩ := (isCompact_range u.continuous).isBounded.exists_norm_le
  exact MemLp.of_bound
    (u.continuous.comp (PParabolic.FunctionSpaces.Internal.Evolution.continuous_timeToClosed a b)).aestronglyMeasurable C
    (Eventually.of_forall fun t => hC _ (mem_range_self (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))

private theorem integrable_time_smul {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {a b : ℝ} {h : PParabolic.FunctionSpaces.Evolution.Time a b → X}
    (hh : Integrable h (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => g t.val • h t) (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
  exact hh.bdd_smul C (hg.comp continuous_subtype_val).aestronglyMeasurable
    (Eventually.of_forall fun t => hC t.val ⟨t.property.1.le, t.property.2.le⟩)

/-- Actual dual-space AC representative, including everywhere agreement and all increments. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.exists_initialTrace_dual_representative
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (j : V →L[ℝ] H) (hinj : Function.Injective j) (hdense : DenseRange j)
    {a b : ℝ} (hab : a < b) (p : PParabolic.Exponent)
    (u : C(PParabolic.FunctionSpaces.Evolution.ClosedTime a b, H)) {f : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ V}
    (hf : MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hweak : ∀ (v : V) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ (u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (j v) * deriv φ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) = -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, f t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :
    ∃ U : ℝ → StrongDual ℝ V, AbsolutelyContinuousOnInterval U a b ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, ∀ v : V, U t.val v = inner ℝ (u t) (j v)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, HasDerivAt U (f t) t.val) ∧
      ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, s.val ≤ t.val →
        U t.val - U s.val = ∫ τ, f τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  have _hinj := hinj
  have _hdense := hdense
  let J : H →L[ℝ] StrongDual ℝ V := Wiener.Evolution.AbstractEnergy.included j
  let w : C(PParabolic.FunctionSpaces.Evolution.ClosedTime a b, StrongDual ℝ V) :=
    ⟨fun t => J (u t), J.continuous.comp u.continuous⟩
  have hwl := Wiener.Evolution.AbstractEnergy.memLp_closed_path p.dual.q w
  have hw := MemLp.integrable p.dual.q_one_lt.le hwl
  have hfi : Integrable f (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := MemLp.integrable p.dual.q_one_lt.le hf
  have hfull : ∀ (L : StrongDual ℝ (StrongDual ℝ V)) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, L (w (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, L (f t) * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
    intro L φ hφ hc hs
    have hwi := Wiener.Evolution.AbstractEnergy.integrable_time_smul hw (hφ.continuous_deriv (by simp))
    have hdi := Wiener.Evolution.AbstractEnergy.integrable_time_smul hfi hφ.continuous
    have hvec : (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, deriv φ t.val • w (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) = -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, φ t.val • f t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
      apply ContinuousLinearMap.ext
      intro v
      let ev : StrongDual ℝ V →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
      change ev (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, deriv φ t.val • w (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) = ev (-(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, φ t.val • f t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
      rw [← ev.integral_comp_comm hwi, map_neg, ← ev.integral_comp_comm hdi]
      simpa only [ev, ContinuousLinearMap.apply_apply, map_smul, smul_eq_mul,
        w, J, Wiener.Evolution.AbstractEnergy.included, ContinuousMap.coe_mk, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply,
        innerSL_apply_apply, mul_comm] using hweak v φ hφ hc hs
    have hL := congrArg L hvec
    rw [map_neg, ← L.integral_comp_comm hwi, ← L.integral_comp_comm hdi] at hL
    simpa only [map_smul, smul_eq_mul, mul_comm] using hL
  obtain ⟨U, hU, heq, hder, hinc⟩ :=
    PParabolic.FunctionSpaces.Internal.BochnerFoundations.exists_absolutelyContinuous_representative hab hw hfi hfull
  let Uc : C(PParabolic.FunctionSpaces.Evolution.ClosedTime a b, StrongDual ℝ V) :=
    ⟨fun t => U t.val, hU.continuousOn.comp_continuous continuous_subtype_val
      (by simpa only [uIcc_of_le hab.le] using fun (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b) => t.property)⟩
  have hevery : w = Uc := PParabolic.FunctionSpaces.Internal.Evolution.closedTime_path_eq_of_ae_eq hab w Uc heq
  refine ⟨U, hU, ?_, hder, hinc⟩
  intro t v
  have ht := congrArg (fun z : C(PParabolic.FunctionSpaces.Evolution.ClosedTime a b, StrongDual ℝ V) => z t v) hevery
  exact ht.symm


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
    have h' := hx.mpr h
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

private theorem scalar_boundary_C1 (hbt : b < T)
    (u : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ℝ)) {d : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ}
    (hd : Integrable d (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo b T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, d t * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 1 φ (Icc b T)) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      u (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) * φ T - u (PParabolic.FunctionSpaces.Evolution.initialTime hbt) * φ b -
        ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, d t * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
  let f := realLift d
  let F : ℝ → ℝ := fun x => u (PParabolic.FunctionSpaces.Evolution.initialTime hbt) + ∫ s in b..x, f s
  have hf := intervalIntegrable_realLift hd hbt
  have hF : AbsolutelyContinuousOnInterval F b T :=
    ((contDiff_const : ContDiff ℝ (1 : ℕ∞) (fun _ : ℝ => u (PParabolic.FunctionSpaces.Evolution.initialTime hbt))).contDiffOn.absolutelyContinuousOnInterval).add
      (hf.absolutelyContinuousOnInterval_intervalIntegral (left_mem_uIcc : b ∈ uIcc b T))
  have hφac := (show ContDiffOn ℝ 1 φ (uIcc b T) from
    by simpa only [uIcc_of_le hbt.le] using hφ).absolutelyContinuousOnInterval
  have hparts := hF.integral_mul_deriv_eq_deriv_mul hφac
  have hFd : (∫ x in b..T, deriv F x * φ x) = ∫ x in b..T, f x * φ x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [(IntervalIntegrable.ae_hasDerivAt_integral hf)] with x hx hxmem
    have hx' := (hx (uIoc_subset_uIcc hxmem) b left_mem_uIcc).const_add (u (PParabolic.FunctionSpaces.Evolution.initialTime hbt))
    rw [hx'.deriv]
  rw [hFd] at hparts
  have hFu (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) : F t.val = u t := by
    rw [PParabolic.FunctionSpaces.Internal.Evolution.scalar_path_eq_add_bochnerPrimitive hbt u hd hweak t,
      primitive_eq_intervalIntegral]
  have hleft : (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) * deriv φ t.val) =
      fun t => F t.val * deriv φ t.val := by
    funext t
    exact congrArg (fun z => z * deriv φ t.val) (hFu (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)).symm
  have hright : (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => d t * φ t.val) =
      fun t => f t.val * φ t.val := by
    funext t
    exact congrArg (fun z => z * φ t.val) (realLift_coe d t).symm
  rw [hleft, hright, integral_comp (fun x => F x * deriv φ x),
    integral_comp (fun x => f x * φ x),
    ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hbt.le, ← intervalIntegral.integral_of_le hbt.le]
  have hT : F T = u (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) := hFu (PParabolic.FunctionSpaces.Evolution.terminalTime hbt)
  have hb : F b = u (PParabolic.FunctionSpaces.Evolution.initialTime hbt) := hFu (PParabolic.FunctionSpaces.Evolution.initialTime hbt)
  rw [hT, hb] at hparts
  exact hparts

/-- Integration by parts for every C¹ closed-interval test, retaining both endpoints. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.integral_inner_mul_deriv_boundary_C1
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (j : V →L[ℝ] H) (hinj : Function.Injective j) (hdense : DenseRange j)
    {a b : ℝ} (hab : a < b) (p : PParabolic.Exponent)
    (u : C(PParabolic.FunctionSpaces.Evolution.ClosedTime a b, H)) {f : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ V}
    (hf : MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hweak : ∀ (v : V) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ (u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (j v) * deriv φ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) = -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, f t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (v : V) {η : ℝ → ℝ} (hη : ContDiffOn ℝ 1 η (Icc a b)) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ (u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (j v) * deriv η t.val
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
      inner ℝ (u (PParabolic.FunctionSpaces.Evolution.terminalTime hab)) (j v) * η b -
      inner ℝ (u (PParabolic.FunctionSpaces.Evolution.initialTime hab)) (j v) * η a -
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, f t v * η t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
  let w : C(PParabolic.FunctionSpaces.Evolution.ClosedTime a b, ℝ) :=
    ⟨fun t => inner ℝ (u t) (j v), u.continuous.inner continuous_const⟩
  have hfi : Integrable f (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := MemLp.integrable p.dual.q_one_lt.le hf
  have hv : Integrable (fun t => f t v) (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    (ContinuousLinearMap.apply ℝ ℝ v).integrable_comp hfi
  have _hinj := hinj
  have _hdense := hdense
  exact Wiener.Evolution.AbstractEnergy.scalar_boundary_C1 hab w hv (hweak v) hη

/-- The source all-C¹ terminal-vanishing boundary identity identifies the initial H value. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.initial_eq_of_C1_boundary_identity
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (j : V →L[ℝ] H) (hinj : Function.Injective j) (hdense : DenseRange j)
    {a b : ℝ} (hab : a < b) (p : PParabolic.Exponent)
    (u : C(PParabolic.FunctionSpaces.Evolution.ClosedTime a b, H)) {f : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ V}
    (hf : MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hweak : ∀ (v : V) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ (u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (j v) * deriv φ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) = -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, f t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (u₀ : H)
    (hboundary : ∀ (v : V) (η : ℝ → ℝ), ContDiffOn ℝ 1 η (Icc a b) →
      (∃ c ∈ Ioo a b, EqOn η (fun _ => 0) (Icc c b)) →
      -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ (u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (j v) * deriv η t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        inner ℝ u₀ (j v) * η a + ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, f t v * η t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :
    u (PParabolic.FunctionSpaces.Evolution.initialTime hab) = u₀ := by
  let η : ContDiffBump (a : ℝ) :=
    ⟨(b - a) / 4, (b - a) / 2, by linarith only [hab], by linarith only [hab]⟩
  have hη : ContDiffOn ℝ 1 (η : ℝ → ℝ) (Icc a b) := η.contDiff.contDiffOn
  have hηa : η a = 1 := η.one_of_mem_closedBall (by
    simpa only [Metric.mem_closedBall, dist_self] using η.rIn_pos.le)
  have hηnear : ∃ c ∈ Ioo a b, EqOn (η : ℝ → ℝ) (fun _ => 0) (Icc c b) := by
    refine ⟨(a + b) / 2, ⟨by linarith only [hab], by linarith only [hab]⟩, ?_⟩
    intro x hx
    apply η.zero_of_le_dist
    rw [Real.dist_eq, abs_of_nonneg (by linarith only [hx.1, hab] : 0 ≤ x - a)]
    change (b - a) / 2 ≤ x - a
    linarith only [hx.1]
  have hηb : η b = 0 := hηnear.choose_spec.2 ⟨hηnear.choose_spec.1.2.le, le_rfl⟩
  have hv (v : V) : inner ℝ (u (PParabolic.FunctionSpaces.Evolution.initialTime hab)) (j v) = inner ℝ u₀ (j v) := by
    have hactual := PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.integral_inner_mul_deriv_boundary_C1 j hinj hdense hab p u hf hweak v hη
    have hgiven := hboundary v η hη hηnear
    simp only [hηa, hηb, mul_zero, mul_one, zero_sub] at hactual hgiven
    linarith only [hactual, hgiven]
  apply ext_inner_right ℝ
  intro h
  exact hdense.induction_on h
    (isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id))
    hv

end Wiener.Evolution.AbstractEnergy
end
