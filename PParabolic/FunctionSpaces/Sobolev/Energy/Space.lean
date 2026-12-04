/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/-
The mixed carrier records the value and gradient classes. Its construction uses
representative conditions, elementary Lp bridges, and Sobolev definitions from
CoarseGraining (Apache-2.0).
-/
module

public import PParabolic.Analysis.Exponent
public import PParabolic.FunctionSpaces.Sobolev.SobolevWitness
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
namespace Wiener
end Wiener
namespace Wiener.EnergySpace
end Wiener.EnergySpace


/-!
# Classes for the zero-trace Euler step

The value and Euclidean gradient are equivalence classes. The approximation
sequence is existential evidence, not part of equality of elements. This file
does not postulate a normed-space, completeness, or embedding instance.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Wiener

/-- Spatial Lebesgue measure restricted to the domain. -/
abbrev _root_.PParabolic.FunctionSpaces.spatialMeasure {n : ℕ} (D : Set (PParabolic.Space n)) := volume.restrict D

/-- The L² value class, also used for arbitrary previous-step data. -/
abbrev _root_.PParabolic.FunctionSpaces.ValueLp {n : ℕ} (D : Set (PParabolic.Space n)) := Lp ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)

/-- The Lp gradient class with its Euclidean target norm. -/
abbrev _root_.PParabolic.FunctionSpaces.GradientLp {n : ℕ} (p : PParabolic.Exponent) (D : Set (PParabolic.Space n)) :=
  Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)

/-- Both classes are represented by one genuine zero-trace Sobolev witness. -/
def _root_.PParabolic.FunctionSpaces.Internal.RepresentsZeroTrace {n : ℕ} (p : PParabolic.Exponent) (D : Set (PParabolic.Space n))
    (z : PParabolic.FunctionSpaces.GradientLp p D × PParabolic.FunctionSpaces.ValueLp D) : Prop :=
  ∃ w : PParabolic.FunctionSpaces.W10pFunction D p.q,
    (z.2 : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] w.toW1pFunction.toFun ∧
    (z.1 : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => PParabolic.HilbertVec.ofVec (w.toW1pFunction.grad x)

/-- The concrete zero-trace Lp-gradient/L²-value graph as a type of classes. -/
abbrev _root_.PParabolic.FunctionSpaces.EnergySpace {n : ℕ} (p : PParabolic.Exponent) (D : Set (PParabolic.Space n)) :=
  {z : PParabolic.FunctionSpaces.GradientLp p D × PParabolic.FunctionSpaces.ValueLp D // PParabolic.FunctionSpaces.Internal.RepresentsZeroTrace p D z}

namespace EnergySpace

/-- The L² class of the value. -/
abbrev _root_.PParabolic.FunctionSpaces.EnergySpace.value {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} (w : PParabolic.FunctionSpaces.EnergySpace p D) :
    PParabolic.FunctionSpaces.ValueLp D := w.val.2

/-- The Euclidean-gradient Lp class. -/
abbrev _root_.PParabolic.FunctionSpaces.EnergySpace.gradient {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} (w : PParabolic.FunctionSpaces.EnergySpace p D) :
    PParabolic.FunctionSpaces.GradientLp p D := w.val.1

/-- Equality of both mathematical classes determines the graph element. -/
@[ext] theorem _root_.PParabolic.FunctionSpaces.EnergySpace.ext {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {w z : PParabolic.FunctionSpaces.EnergySpace p D} (hvalue : w.value = z.value)
    (hgradient : w.gradient = z.gradient) : w = z := by
  apply Subtype.ext
  exact Prod.ext hgradient hvalue

/-- The defining representation is literal; it is not an assumed theorem bundle. -/
theorem _root_.PParabolic.FunctionSpaces.EnergySpace.represents {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    (w : PParabolic.FunctionSpaces.EnergySpace p D) :
    ∃ u : PParabolic.FunctionSpaces.W10pFunction D p.q,
      (w.value : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] u.toW1pFunction.toFun ∧
      (w.gradient : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => PParabolic.HilbertVec.ofVec (u.toW1pFunction.grad x) := w.property

/-- The raw representative actually belongs to L² because it represents that class. -/
theorem _root_.PParabolic.FunctionSpaces.EnergySpace.raw_representation {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    (w : PParabolic.FunctionSpaces.EnergySpace p D) :
    ∃ u : PParabolic.FunctionSpaces.W10pFunction D p.q,
      MemLp u.toW1pFunction.toFun 2 (PParabolic.FunctionSpaces.spatialMeasure D) ∧
      (w.value : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] u.toW1pFunction.toFun ∧
      (w.gradient : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => PParabolic.HilbertVec.ofVec (u.toW1pFunction.grad x) := by
  obtain ⟨u, hv, hg⟩ := w.represents
  exact ⟨u, (memLp_congr_ae hv).mp (Lp.memLp w.value), hv, hg⟩

/-- Coordinate membership transfers to the genuine Euclidean target. -/
theorem _root_.PParabolic.FunctionSpaces.EnergySpace.witness_gradient_memLp {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (w : PParabolic.FunctionSpaces.W10pFunction D p.q) :
    MemLp (fun x => PParabolic.HilbertVec.ofVec (w.toW1pFunction.grad x)) p.q
      (PParabolic.FunctionSpaces.spatialMeasure D) := by
  have hcoord : MemLp w.toW1pFunction.grad p.q (PParabolic.FunctionSpaces.spatialMeasure D) :=
    memLp_pi_iff.mpr w.toW1pFunction.gradMemLp
  exact (PParabolic.HilbertVec.ofVecL n).comp_memLp' hcoord

/-- A genuine witness with L² value gives a graph element without assuming membership. -/
noncomputable def _root_.PParabolic.FunctionSpaces.EnergySpace.ofWitness {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (w : PParabolic.FunctionSpaces.W10pFunction D p.q) (hw : MemLp w.toW1pFunction.toFun 2 (PParabolic.FunctionSpaces.spatialMeasure D)) :
    PParabolic.FunctionSpaces.EnergySpace p D :=
  ⟨((PParabolic.FunctionSpaces.EnergySpace.witness_gradient_memLp p w).toLp _, hw.toLp _),
    ⟨w, hw.coeFn_toLp, (PParabolic.FunctionSpaces.EnergySpace.witness_gradient_memLp p w).coeFn_toLp⟩⟩

/-- The constructor keeps the actual value representative. -/
theorem _root_.PParabolic.FunctionSpaces.EnergySpace.value_ofWitness {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (w : PParabolic.FunctionSpaces.W10pFunction D p.q) (hw : MemLp w.toW1pFunction.toFun 2 (PParabolic.FunctionSpaces.spatialMeasure D)) :
    ((PParabolic.FunctionSpaces.EnergySpace.ofWitness p w hw).value : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      w.toW1pFunction.toFun := hw.coeFn_toLp

/-- The constructor keeps the actual Euclidean gradient representative. -/
theorem _root_.PParabolic.FunctionSpaces.EnergySpace.gradient_ofWitness {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (w : PParabolic.FunctionSpaces.W10pFunction D p.q) (hw : MemLp w.toW1pFunction.toFun 2 (PParabolic.FunctionSpaces.spatialMeasure D)) :
    ((PParabolic.FunctionSpaces.EnergySpace.ofWitness p w hw).gradient : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => PParabolic.HilbertVec.ofVec (w.toW1pFunction.grad x) :=
  (PParabolic.FunctionSpaces.EnergySpace.witness_gradient_memLp p w).coeFn_toLp

/-- On an open domain, the value class determines the weak-gradient class. -/
theorem _root_.PParabolic.FunctionSpaces.EnergySpace.value_injective {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    Function.Injective (PParabolic.FunctionSpaces.EnergySpace.value (p := p) (D := D)) := by
  intro w z hvalue
  obtain ⟨u, hwv, hwg⟩ := w.represents
  obtain ⟨v, hzv, hzg⟩ := z.represents
  have huv : u.toW1pFunction.toFun =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] v.toW1pFunction.toFun :=
    hwv.symm.trans (hvalue ▸ hzv)
  have hvweak : PParabolic.FunctionSpaces.HasWeakGradientOn D u.toW1pFunction.toFun v.toW1pFunction.grad :=
    PParabolic.FunctionSpaces.Internal.weakGradient_congr_ae huv.symm (fun _ => Filter.EventuallyEq.rfl)
      v.toW1pFunction.hasWeakGradient
  have hcoords := PParabolic.FunctionSpaces.Internal.weakGradient_eq_ae_of_memLp p hD
    u.toW1pFunction.gradMemLp v.toW1pFunction.gradMemLp
    u.toW1pFunction.hasWeakGradient hvweak
  apply PParabolic.FunctionSpaces.EnergySpace.ext hvalue
  apply Lp.ext
  filter_upwards [hwg, hzg, Filter.eventually_all.mpr hcoords] with x hu hv hc
  rw [hu, hv]
  apply PiLp.ext
  exact hc

end EnergySpace
end Wiener
end
