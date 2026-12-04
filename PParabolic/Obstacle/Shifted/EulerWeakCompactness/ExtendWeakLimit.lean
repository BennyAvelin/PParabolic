/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.FunctionSpaces.TimeDependent.AffineProfiles
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
import PParabolic.Existence.Rothe.Legacy.RotheTracesBase
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.TraceFunctionalConvergence
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Obstacle
open MeasureTheory Filter
open scoped Topology

private theorem c11ExtensionSourceAe {H : Type*} {T : ℝ} {f g : ℝ → H}
    (h : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => f t.val) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T]
      (fun t => g t.val)) : f =ᵐ[PParabolic.FunctionSpaces.timeMeasure T] g := by
  rw [← (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeSubtypeMeasurePreserving T).map_eq]
  exact (MeasurableEmbedding.subtype_coe measurableSet_Ioo).ae_map_iff.mpr h

/-- Extend the given limit path and keep its source class, initial value and
weak traces for the same given sequence and index map. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11_trace_extend_weak_limit
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T : ℝ} (hT : 0 < T) (J : V →L[ℝ] H) (hJ : DenseRange J)
    (f : ℝ → H) (A : ℕ → C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, H))
    (A0 : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, H)) (B : ℝ)
    (U : ℕ → ℝ → H) (σ : ℕ → ℕ)
    (hbound : ∀ j t, ‖A j t‖ ≤ B)
    (hdense : ∀ (v : V) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T),
      Tendsto (fun j => inner ℝ (A j t) (J v)) atTop
        (𝓝 (inner ℝ (A0 t) (J v))))
    (hseq : ∀ j (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T), U (σ j) t.val = A j t)
    (hzero : A0 (PParabolic.FunctionSpaces.Evolution.initialTime hT) = 0)
    (hae : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => f t.val) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T]
      (fun t => A0 (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))) :
    ∃ ULimit : ℝ → H,
      ContinuousOn ULimit (Set.Icc 0 T) ∧ ULimit 0 = 0 ∧
      ULimit =ᵐ[PParabolic.FunctionSpaces.timeMeasure T] f ∧
      (∀ t, 0 ≤ t → t ≤ T → ∀ L : StrongDual ℝ H,
        Tendsto (fun j => L (U (σ j) t)) atTop (𝓝 (L (ULimit t)))) := by
  let clamp : ℝ → PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T := fun t =>
    ⟨min T (max 0 t), le_min hT.le (le_max_left 0 t), min_le_left _ _⟩
  have hcont : Continuous clamp :=
    (continuous_const.min (continuous_const.max continuous_id)).subtype_mk
      (fun t => ⟨le_min hT.le (le_max_left 0 t), min_le_left _ _⟩)
  have hclosed (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T) : clamp t.val = t := by
    apply Subtype.ext
    change min T (max 0 t.val) = t.val
    rw [max_eq_right t.property.1, min_eq_right t.property.2]
  have htime (t : PParabolic.FunctionSpaces.Evolution.Time 0 T) : clamp t.val = PParabolic.FunctionSpaces.Evolution.Time.toClosed t := by
    apply Subtype.ext
    change min T (max 0 t.val) = t.val
    rw [max_eq_right t.property.1.le, min_eq_right t.property.2.le]
  have hstart : clamp 0 = PParabolic.FunctionSpaces.Evolution.initialTime hT := by
    apply Subtype.ext
    change min T (max 0 0) = 0
    rw [max_self, min_eq_right hT.le]
  let ULimit : ℝ → H := fun t => A0 (clamp t)
  have hLimitCont : Continuous ULimit := A0.continuous.comp hcont
  have hLimitZero : ULimit 0 = 0 := (congrArg A0 hstart).trans hzero
  have hLimitClosed (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T) : ULimit t.val = A0 t :=
    congrArg A0 (hclosed t)
  have hTimeAE : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => ULimit t.val) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T] (fun t => f t.val) := by
    filter_upwards [hae] with t ht
    exact (congrArg A0 (htime t)).trans ht.symm
  have hSource : ULimit =ᵐ[PParabolic.FunctionSpaces.timeMeasure T] f := Wiener.Resolutivity.Obstacle.c11ExtensionSourceAe hTimeAE
  have hFunctional := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11_trace_functional_convergence J hJ A A0 B hbound hdense
  refine ⟨ULimit, hLimitCont.continuousOn, hLimitZero, hSource, ?_⟩
  intro t ht0 htT L
  let ct : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T := ⟨t, ht0, htT⟩
  have hTerms : (fun j => L (U (σ j) t)) = (fun j => L (A j ct)) :=
    funext fun j => congrArg L (hseq j ct)
  have hLimit : L (ULimit t) = L (A0 ct) := congrArg L (hLimitClosed ct)
  rw [hTerms, hLimit]
  exact hFunctional ct L

end Wiener.Resolutivity.Obstacle
end
