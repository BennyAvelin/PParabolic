/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Map

/-! Open and closed time reflections and the induced measure-preserving maps. -/

@[expose] public section
noncomputable section
section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology
namespace PParabolic.FunctionSpaces.Evolution
/-- The literal reflection of the open time interval, with formula
`t ↦ b + τ - t`. -/
def timeReflectionOpen (b τ : ℝ) (_hbt : b < τ) :
    PParabolic.FunctionSpaces.Evolution.Time b τ ≃
      PParabolic.FunctionSpaces.Evolution.Time b τ where
  toFun t := ⟨b + τ - t.val, by
    constructor <;> linarith only [t.property.1, t.property.2]
  ⟩
  invFun t := ⟨b + τ - t.val, by
    constructor <;> linarith only [t.property.1, t.property.2]
  ⟩
  left_inv t := by
    apply Subtype.ext
    change b + τ - (b + τ - t.val) = t.val
    ring
  right_inv t := by
    apply Subtype.ext
    change b + τ - (b + τ - t.val) = t.val
    ring

end PParabolic.FunctionSpaces.Evolution
end

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology
namespace PParabolic.FunctionSpaces.Evolution
/-- The open reflection has the stated pointwise formula. -/
@[simp] theorem timeReflectionOpen_apply (b τ : ℝ) (hbt : b < τ)
    (t : PParabolic.FunctionSpaces.Evolution.Time b τ) :
    (timeReflectionOpen b τ hbt t).val = b + τ - t.val := rfl

end PParabolic.FunctionSpaces.Evolution
end

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology
namespace PParabolic.FunctionSpaces.Evolution
/-- Applying the open reflection twice is exactly the identity. -/
@[simp] theorem timeReflectionOpen_apply_apply (b τ : ℝ) (hbt : b < τ)
    (t : PParabolic.FunctionSpaces.Evolution.Time b τ) :
    timeReflectionOpen b τ hbt (timeReflectionOpen b τ hbt t) = t := by
  apply Subtype.ext
  change b + τ - (b + τ - t.val) = t.val
  ring

end PParabolic.FunctionSpaces.Evolution
end

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology
namespace PParabolic.FunctionSpaces.Evolution
/-- The literal continuous reflection of the closed time interval, including
its endpoints. -/
def timeReflectionClosed (b τ : ℝ) (_hbt : b < τ) :
    PParabolic.FunctionSpaces.Evolution.ClosedTime b τ ≃ₜ
      PParabolic.FunctionSpaces.Evolution.ClosedTime b τ where
  toEquiv := {
    toFun := fun t => ⟨b + τ - t.val, by
      constructor <;> linarith only [t.property.1, t.property.2]
    ⟩
    invFun := fun t => ⟨b + τ - t.val, by
      constructor <;> linarith only [t.property.1, t.property.2]
    ⟩
    left_inv := fun t => by
      apply Subtype.ext
      change b + τ - (b + τ - t.val) = t.val
      ring
    right_inv := fun t => by
      apply Subtype.ext
      change b + τ - (b + τ - t.val) = t.val
      ring
  }
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

end PParabolic.FunctionSpaces.Evolution
end

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology
namespace PParabolic.FunctionSpaces.Evolution
/-- Pointwise formula for reflection on closed time. -/
@[simp] theorem timeReflectionClosed_apply (b τ : ℝ) (hbt : b < τ)
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b τ) :
    (timeReflectionClosed b τ hbt t).val = b + τ - t.val := rfl

end PParabolic.FunctionSpaces.Evolution
end

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology
namespace PParabolic.FunctionSpaces.Evolution
/-- The closed reflection sends the initial endpoint exactly to the terminal one. -/
@[simp] theorem timeReflectionClosed_initial (b τ : ℝ) (hbt : b < τ) :
    timeReflectionClosed b τ hbt
      (PParabolic.FunctionSpaces.Evolution.initialTime hbt) =
    PParabolic.FunctionSpaces.Evolution.terminalTime hbt := by
  apply Subtype.ext
  simp [PParabolic.FunctionSpaces.Evolution.initialTime,
    PParabolic.FunctionSpaces.Evolution.terminalTime]

end PParabolic.FunctionSpaces.Evolution
end

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology
namespace PParabolic.FunctionSpaces.Evolution
/-- The closed reflection sends the terminal endpoint exactly to the initial one. -/
@[simp] theorem timeReflectionClosed_terminal (b τ : ℝ) (hbt : b < τ) :
    timeReflectionClosed b τ hbt
      (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) =
    PParabolic.FunctionSpaces.Evolution.initialTime hbt := by
  apply Subtype.ext
  simp [PParabolic.FunctionSpaces.Evolution.initialTime,
    PParabolic.FunctionSpaces.Evolution.terminalTime]

end PParabolic.FunctionSpaces.Evolution
end

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology
namespace PParabolic.FunctionSpaces.Evolution
/-- The closed reflection agrees with the open reflection on interior times. -/
theorem timeReflectionClosed_toClosed (b τ : ℝ) (hbt : b < τ)
    (t : PParabolic.FunctionSpaces.Evolution.Time b τ) :
    timeReflectionClosed b τ hbt
      (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) =
    PParabolic.FunctionSpaces.Evolution.Time.toClosed
      (timeReflectionOpen b τ hbt t) := by
  apply Subtype.ext
  rfl

end PParabolic.FunctionSpaces.Evolution
end

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology
namespace PParabolic.FunctionSpaces.Evolution
/-- The literal open-interval reflection preserves its restricted Lebesgue measure. -/
theorem measurePreserving_timeReflectionOpen (b τ : ℝ) (hbt : b < τ) :
    MeasurePreserving (timeReflectionOpen b τ hbt)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ) := by
  let r := timeReflectionOpen b τ hbt
  have hrmeas : Measurable r :=
    (measurable_const.sub measurable_subtype_coe).subtype_mk
  refine ⟨hrmeas, ?_⟩
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hrmeas hs,
    PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_apply b τ
      (r ⁻¹' s) (hs.preimage hrmeas),
    PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_apply b τ s hs]
  let A : Set ℝ := (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time b τ → ℝ) '' s
  have hA : MeasurableSet A := by
    exact (MeasurableEmbedding.subtype_coe measurableSet_Ioo).measurableSet_image' hs
  have hImage : (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time b τ → ℝ) ''
      (r ⁻¹' s) = (fun x : ℝ => b + τ - x) ⁻¹' A := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨r t, ht, rfl⟩
    · rintro ⟨t, ht, htx⟩
      refine ⟨r t, ?_, ?_⟩
      · change r (r t) ∈ s
        change timeReflectionOpen b τ hbt
          (timeReflectionOpen b τ hbt t) ∈ s
        rw [timeReflectionOpen_apply_apply]
        exact ht
      · change b + τ - t.val = x
        linarith only [htx]
  rw [hImage]
  let mpr : MeasurePreserving (fun x : ℝ => b + τ - x) (volume : Measure ℝ) volume :=
    (volume : Measure ℝ).measurePreserving_sub_left (b + τ)
  calc
    volume ((fun x : ℝ => b + τ - x) ⁻¹' A) = (Measure.map (fun x : ℝ => b + τ - x) volume) A :=
      (Measure.map_apply mpr.measurable hA).symm
    _ = volume A := congrArg (fun μ : Measure ℝ => μ A) mpr.map_eq

end PParabolic.FunctionSpaces.Evolution
end
end
