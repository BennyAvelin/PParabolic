/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Coefficient.Resolutivity.Corrections

/-!
Defines `MixedSlabBalance` for a correction on a slab with a spatial lift and a Hilbert
reaction term. The functions `zeroExtensionTruncation` and `zeroExtensionPrimitive`
provide the truncation and its time primitive for the zero-extension test.
-/

@[expose] public section

open Set MeasureTheory
open scoped ENNReal

namespace PParabolic.Coefficient.Internal

open FunctionSpaces (ValueLp spatialMeasure)
open FunctionSpaces.Evolution
open FunctionSpaces.Internal (sourceMixedInclusion)
open Equation.LocalEnergy.Weak (cylinderMeasure)
open Existence.Internal.Resolutivity.Dirichlet (HasDD2GraphDerivative)

variable {n : ℕ}

/-- The nonnegative part of a real value. -/
abbrev positivePart (r : ℝ) : ℝ := max r 0

/-- Mixed balance with a smooth or rough spatial lift and a nonnegative Hilbert reaction.
The flux vector on the right is zero for a smooth lift. For a rough shifted problem it
is the field evaluated on the background. -/
def MixedSlabBalance {p : Exponent} {D : Set (Space n)} {hD : IsOpen D} {b c : ℝ}
    (W : CorrectionSlab p hD b c) (A : StructureOperator n)
    (a J : Space n × ℝ → HilbertVec n) (q : Space n × ℝ → ℝ) (α : ℝ) : Prop :=
  ∀ᵐ t ∂timeMeasure b c, ∀ ψ : MixedGraph p hD,
    let h := fun x => ψ.val.fst.val.snd x
    let ψ₀ := fun x => ψ.val.snd x
    let flux := fun x => A (x,t.val) (a (x,t.val) + W.gradient (x,t.val)) - J (x,t.val)
    Integrable (fun x => inner ℝ (flux x) (h x)) (spatialMeasure D) ∧
    Integrable (fun x => q (x,t.val) * ψ₀ x) (spatialMeasure D) ∧
    W.derivative t ψ + (∫ x in D, inner ℝ (flux x) (h x)) +
      α * inner ℝ (W.path.interior t) (sourceMixedInclusion p hD ψ) =
        ∫ x in D, q (x,t.val) * ψ₀ x

/-- The nonpositive-truncation test in A.3. -/
noncomputable def zeroExtensionTruncation (ε s : ℝ) : ℝ :=
  min 1 (positivePart (-s) / ε)

/-- The time primitive for the nonpositive-truncation test. -/
noncomputable def zeroExtensionPrimitive (ε s : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..s, zeroExtensionTruncation ε r

end PParabolic.Coefficient.Internal
