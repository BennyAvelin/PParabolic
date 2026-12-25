/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Comparison.DifferenceEnergy.Tensors
public import PParabolic.Comparison.DifferenceEnergy.PositiveSimple
public import Mathlib.Topology.Algebra.Monoid
namespace Wiener
end Wiener

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology BigOperators
namespace Wiener
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Smooth nonnegative scalar time tensors with spatial values in a prescribed set. -/
@[expose] def _root_.PParabolic.Comparison.Internal.smoothScalarTensorSet (p : PParabolic.Exponent) (b T : ℝ) (A : Set E) :
    Set (Lp E p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :=
  {U | ∃ v ∈ A, ∃ (theta : ℝ → ℝ) (ht : ContDiff ℝ (⊤ : ℕ∞) theta)
      (hc : HasCompactSupport theta), tsupport theta ⊆ Ioo b T ∧
      (∀ t, 0 ≤ theta t) ∧ U = PParabolic.Comparison.Internal.scalarTimeTensor p b T v (PParabolic.Comparison.Internal.smoothTimeClass p b T theta ht hc)}

/-- Actual positive scalar tensors can be approximated simultaneously in their two factors. -/
private theorem scalar_tensor_mem_smooth_closure (p : PParabolic.Exponent) (b T : ℝ) (hbt : b < T)
    (A : Set E) (v : E) (hv : v ∈ closure A)
    (a : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) (ha : MemLp a p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (ha0 : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, 0 ≤ a t) :
    PParabolic.Comparison.Internal.scalarTimeTensor p b T v (ha.toLp a) ∈ closure (PParabolic.Comparison.Internal.smoothScalarTensorSet p b T A) := by
  obtain ⟨vseq,hvseq,hvlim⟩ := mem_closure_iff_seq_limit.mp hv
  obtain ⟨theta,ht,hlim⟩ := PParabolic.Comparison.Internal.exists_nonneg_scalar_smooth_sequence p b T hbt a ha ha0
  have htm (k : ℕ) : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => theta k t.val) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mpr
        (((ht k).1.continuous.memLp_of_hasCompactSupport (ht k).2.1).restrict (Ioo b T))
  have hthetaLim := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ htm a ha).mpr hlim
  have hconv := ((PParabolic.Comparison.Internal.scalarTimeTensor (E := E) p b T).continuous₂.tendsto
    (v,ha.toLp a)).comp (hvlim.prodMk_nhds hthetaLim)
  apply mem_closure_of_tendsto hconv
  exact Eventually.of_forall (fun k =>
    ⟨vseq k,hvseq k,theta k,(ht k).1,(ht k).2.1,(ht k).2.2.1,(ht k).2.2.2,rfl⟩)

/-- The literal finite fiber decomposition of a simple Banach-valued profile. -/
private theorem simple_scalar_tensor_decomposition (p : PParabolic.Exponent) (b T : ℝ)
    (s : SimpleFunc (PParabolic.FunctionSpaces.Evolution.Time b T) E)
    (hs : MemLp s p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    ∃ a : s.range → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ,
      ∃ ha : ∀ i, MemLp (a i) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
      (∀ i t, 0 ≤ a i t) ∧
      hs.toLp s = ∑ i : s.range, PParabolic.Comparison.Internal.scalarTimeTensor p b T i.val ((ha i).toLp (a i)) := by
  classical
  let a : s.range → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun i =>
    {t | s t = i.val}.indicator (fun _ => (1 : ℝ))
  have ha (i : s.range) : MemLp (a i) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    (memLp_const (1 : ℝ)).indicator (s.measurableSet_fiber i.val).nullMeasurableSet
  refine ⟨a,ha,fun i t => indicator_nonneg (fun _ _ => zero_le_one) t,?_⟩
  have hpoint (t : PParabolic.FunctionSpaces.Evolution.Time b T) : (∑ i : s.range, a i t • i.val) = s t := by
    let j : s.range := ⟨s t,s.mem_range_self t⟩
    rw [Finset.sum_eq_single j]
    · change {r | s r = s t}.indicator (fun _ => (1 : ℝ)) t • s t = s t
      rw [indicator_of_mem (show t ∈ {r | s r = s t} from rfl),one_smul]
    · intro i _ hij
      have hi : s t ≠ i.val := fun he => hij (Subtype.ext he.symm)
      have hz : a i t = 0 := indicator_of_notMem (show t ∉ {r | s r = i.val} from hi) _
      rw [hz,zero_smul]
    · intro h
      exact False.elim (h (Finset.mem_univ j))
  apply Lp.ext
  have he : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ i : s.range,
      PParabolic.Comparison.Internal.scalarTimeTensor p b T i.val ((ha i).toLp (a i)) t = a i t • i.val :=
    eventually_all.mpr (fun i => PParabolic.Comparison.Internal.scalarTimeTensor_coeFn p b T i.val (a i) (ha i))
  filter_upwards [hs.coeFn_toLp,Lp.coeFn_fun_finsetSum Finset.univ
    (fun i : s.range => PParabolic.Comparison.Internal.scalarTimeTensor p b T i.val ((ha i).toLp (a i))),he] with t ht hsum heq
  rw [ht,hsum]
  simp_rw [heq]
  exact (hpoint t).symm

/-- Positive simple approximation and factorwise smooth density give the full time-profile density. -/
theorem _root_.PParabolic.Comparison.Internal.cone_profile_mem_smooth_tensor_sum_closure [SecondCountableTopology E]
    (p : PParabolic.Exponent) (b T : ℝ) (hbt : b < T) (A C : Set E) (hC0 : 0 ∈ C)
    (hCA : C ⊆ closure A) (Z : PParabolic.FunctionSpaces.Evolution.Time b T → E)
    (hZ : MemLp Z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hZC : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, Z t ∈ C) :
    hZ.toLp Z ∈ closure (AddSubmonoid.closure (PParabolic.Comparison.Internal.smoothScalarTensorSet p b T A) :
      Set (Lp E p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))) := by
  classical
  let S := AddSubmonoid.closure (PParabolic.Comparison.Internal.smoothScalarTensorSet p b T A)
  obtain ⟨s,hs,hsC,hlim⟩ := PParabolic.Comparison.Internal.exists_cone_simple_approximation
    (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) p C hC0 Z hZ hZC
  have hsimple (k : ℕ) : (hs k).toLp (s k) ∈ S.topologicalClosure := by
    obtain ⟨a,ha,ha0,he⟩ := Wiener.simple_scalar_tensor_decomposition p b T (s k) (hs k)
    rw [he]
    apply AddSubmonoid.sum_mem
    intro i _
    apply closure_mono (show PParabolic.Comparison.Internal.smoothScalarTensorSet p b T A ⊆ (S : Set _) from
      AddSubmonoid.subset_closure)
    apply Wiener.scalar_tensor_mem_smooth_closure p b T hbt A i.val
    · obtain ⟨t,ht⟩ := (s k).mem_range.mp i.property
      rw [← ht]
      exact hCA (hsC k t)
    · exact Eventually.of_forall (ha0 i)
  exact isClosed_closure.mem_of_tendsto
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hs Z hZ).mpr hlim)
    (Eventually.of_forall hsimple)
/-- A continuous linear residual extends from the actual positive smooth tensors to every positive profile. -/
private theorem cone_profile_residual_nonpos [SecondCountableTopology E]
    (p : PParabolic.Exponent) (b T : ℝ) (hbt : b < T) (A C : Set E) (hC0 : 0 ∈ C)
    (hCA : C ⊆ closure A) (Z : PParabolic.FunctionSpaces.Evolution.Time b T → E)
    (hZ : MemLp Z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hZC : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, Z t ∈ C)
    (R : Lp E p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) →L[ℝ] ℝ)
    (hR : ∀ U ∈ PParabolic.Comparison.Internal.smoothScalarTensorSet p b T A, R U ≤ 0) : R (hZ.toLp Z) ≤ 0 := by
  let S : AddSubmonoid (Lp E p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :=
    { carrier := {U | R U ≤ 0}
      zero_mem' := by
        change R 0 ≤ 0
        rw [map_zero]
      add_mem' := fun hU hV => by
        change R (_+_) ≤ 0
        rw [map_add]
        exact add_nonpos hU hV }
  have hsub : AddSubmonoid.closure (PParabolic.Comparison.Internal.smoothScalarTensorSet p b T A) ≤ S :=
    AddSubmonoid.closure_le.mpr hR
  have hc : IsClosed (S : Set (Lp E p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))) := by
    change IsClosed (R ⁻¹' Iic (0 : ℝ))
    exact isClosed_Iic.preimage R.continuous
  exact (closure_minimal hsub hc)
    (PParabolic.Comparison.Internal.cone_profile_mem_smooth_tensor_sum_closure p b T hbt A C hC0 hCA Z hZ hZC)
end Wiener
