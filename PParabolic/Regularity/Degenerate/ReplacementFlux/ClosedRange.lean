/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.TimeDependent.FullEnergy
public import Mathlib.MeasureTheory.Function.LpOrder
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Topology.DenseEmbedding
public import PParabolic.Equation.Evolution.Equation
namespace Wiener
end Wiener

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace Wiener

/-- A continuous source path inherits closed target constraints from its
actual almost-everywhere interior values, including both time endpoints. -/
theorem _root_.PParabolic.Regularity.Internal.closed_path_mem_of_ae_interior {E : Type*} [TopologicalSpace E]
    {b T : ℝ} (hbt : b < T) (P : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T,E))
    {S : Set E} (hS : IsClosed S)
    (h : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, P (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) ∈ S) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, P t ∈ S := by
  let : Measure.IsOpenPosMeasure (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    Measure.IsOpenPosMeasure.comap volume isOpen_Ioo.isOpenEmbedding_subtypeVal
  have hclosed : IsClosed {t : PParabolic.FunctionSpaces.Evolution.Time b T | P (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) ∈ S} :=
    hS.preimage (P.continuous.comp (PParabolic.FunctionSpaces.Internal.Evolution.continuous_timeToClosed b T))
  have heq : {t : PParabolic.FunctionSpaces.Evolution.Time b T | P (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) ∈ S} = univ :=
    hclosed.closure_eq.symm.trans (Measure.dense_of_ae h).closure_eq
  have hi (t : PParabolic.FunctionSpaces.Evolution.Time b T) : P (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) ∈ S := by
    have ht : t ∈ (univ : Set (PParabolic.FunctionSpaces.Evolution.Time b T)) := mem_univ _
    rwa [← heq] at ht
  have hd : DenseRange (PParabolic.FunctionSpaces.Evolution.Time.toClosed : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.ClosedTime b T) := by
    apply (denseRange_inclusion_iff Ioo_subset_Icc_self).mpr
    rw [closure_Ioo hbt.ne]
  intro t
  exact hd.induction_on t (hS.preimage P.continuous) hi

/-- Original bounded nonnegative H sections retain their same range at every
closed time. No endpoint bound or pointwise representative is supplied. -/
theorem _root_.PParabolic.Regularity.Internal.hPath_closed_range {n : ℕ} {D : Set (PParabolic.Space n)} {b T M : ℝ}
    [IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D)] (hbt : b < T) (P : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (hr : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      0 ≤ PParabolic.FunctionSpaces.Evolution.HPath.interior P t x ∧ PParabolic.FunctionSpaces.Evolution.HPath.interior P t x ≤ M) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ P t x ∧ P t x ≤ M := by
  let C : PParabolic.FunctionSpaces.ValueLp D := Lp.const 2 (PParabolic.FunctionSpaces.spatialMeasure D) M
  have hC : (C : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun _ => M := Lp.coeFn_const 2 _ M
  have hs : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      P (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) ∈ Icc (0 : PParabolic.FunctionSpaces.ValueLp D) C := by
    filter_upwards [hr] with t ht
    refine ⟨(Lp.coeFn_nonneg _).mp (ht.mono fun _ hx => hx.1), (Lp.coeFn_le _ _).mp ?_⟩
    filter_upwards [ht,hC] with x hx hc
    rw [hc]
    exact hx.2
  have hall := PParabolic.Regularity.Internal.closed_path_mem_of_ae_interior hbt P isClosed_Icc hs
  intro t
  filter_upwards [(Lp.coeFn_nonneg (P t)).mpr (hall t).1,
    (Lp.coeFn_le (P t) C).mpr (hall t).2,hC] with x hx hxc hc
  exact ⟨hx,by rwa [hc] at hxc⟩
end Wiener
