/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Coefficient.Foundations.ShiftedField
public import PParabolic.Equation.Coefficient.Weak
public import PParabolic.Existence.Resolutivity.Dirichlet.OrderedLiftComparison.EnergyObjects
public import PParabolic.Analysis.API.Vocabulary

/-!
Defines `CorrectionPartition`, `CorrectionSlab`, and the interior correction condition `IsInteriorCorrection`.
The theorem `interior_correction_spec` gives the mixed slab equations, the initial zero trace,
and the zero-extension trace conditions at slab switches.
-/

@[expose] public section

open Set MeasureTheory
open scoped ENNReal

namespace PParabolic.Coefficient.Internal

open Analysis.Comparison (comparisonBox spatialBox)
open FunctionSpaces (ValueLp spatialMeasure)
open FunctionSpaces.Evolution
open FunctionSpaces.Internal (sourceMixedInclusion)
open Existence.Internal.Resolutivity.Dirichlet (HasDD2GraphDerivative)
open Equation.LocalEnergy.Weak (HasEnergyOn)

variable {n : ℕ}

/-- A finite family of open boxes and a partition of the physical reference interval `[b, c]`.
The partition includes every box endpoint and permits empty sections on the outer slabs. -/
structure CorrectionPartition (b c : ℝ) (n : ℕ) where
  boxCount : ℕ
  lo : Fin boxCount → Space n
  hi : Fin boxCount → Space n
  bottom : Fin boxCount → ℝ
  top : Fin boxCount → ℝ
  spatialStrict : ∀ j i, lo j i < hi j i
  temporalStrict : ∀ j, bottom j < top j
  slabCount : ℕ
  time : Fin (slabCount + 1) → ℝ
  timeStrict : StrictMono time
  bottom_eq : time 0 = b
  top_eq : time (Fin.last slabCount) = c
  bottom_mem : ∀ j : Fin boxCount, bottom j ∈ range time
  top_mem : ∀ j : Fin boxCount, top j ∈ range time

namespace CorrectionPartition

variable {b c : ℝ} (O : CorrectionPartition b c n)

/-- The union includes all points of any open box that crosses a switching time. -/
def carrier : Set (Space n × ℝ) :=
  ⋃ j, comparisonBox (O.lo j) (O.hi j) (O.bottom j) (O.top j)

/-- Each open slab has the same spatial section at all its times. -/
def sectionAt (i : Fin O.slabCount) : Set (Space n) :=
  ⋃ j : {j : Fin O.boxCount // O.bottom j ≤ O.time i.castSucc ∧ O.time i.succ ≤ O.top j},
    spatialBox (O.lo j) (O.hi j)

theorem isOpen_sectionAt (i : Fin O.slabCount) : IsOpen (O.sectionAt i) :=
  isOpen_iUnion fun _ => Equation.Internal.Comparison.spatialBox_isOpen _ _

end CorrectionPartition

-- Elaborate the generated SizeOf instance separately from the structure.
set_option genSizeOf false in
/-- Raw values, their coherent gradient, and the mixed energy trajectory on a physical slab. -/
structure CorrectionSlab (p : Exponent) {D : Set (Space n)} (hD : IsOpen D) (b c : ℝ) where
  value : Space n × ℝ → ℝ
  gradient : Space n × ℝ → HilbertVec n
  path : HPath D b c
  profile : Time b c → MixedGraph p hD
  derivative : Time b c → StrongDual ℝ (MixedGraph p hD)
  profile_memLp : MemLp profile p.q (timeMeasure b c)
  derivative_memLp : MemLp derivative p.dual.q (timeMeasure b c)
  energy : HasEnergyOn p D b c value gradient
  derivative_eq : HasDD2GraphDerivative p hD path derivative
  profile_eq : ∀ᵐ t ∂timeMeasure b c, sourceMixedInclusion p hD (profile t) = path.interior t
  value_eq : ∀ᵐ t ∂timeMeasure b c,
    (fun x => value (x,t.val)) =ᵐ[spatialMeasure D] (path.interior t : Space n → ℝ)
  gradient_eq : ∀ᵐ t ∂timeMeasure b c,
    (fun x => gradient (x,t.val)) =ᵐ[spatialMeasure D]
      ((profile t).val.fst.val.snd : Space n → HilbertVec n)

deriving instance SizeOf for CorrectionSlab

/-- The slab equation as a mixed-dual balance with common scalar source. -/
def CorrectionSlab.Solves {p : Exponent} {D : Set (Space n)} {hD : IsOpen D} {b c : ℝ}
    (W : CorrectionSlab p hD b c) (A : StructureOperator n)
    (a : Space n × ℝ → HilbertVec n) (q : Space n × ℝ → ℝ) : Prop :=
  ∀ᵐ t ∂timeMeasure b c, ∀ ψ : MixedGraph p hD,
    Integrable (fun x => inner ℝ (shiftedField A a (x,t.val) (W.gradient (x,t.val)))
      (ψ.val.fst.val.snd x)) (spatialMeasure D) ∧
    Integrable (fun x => q (x,t.val) * ψ.val.snd x) (spatialMeasure D) ∧
    W.derivative t ψ +
      (∫ x in D, inner ℝ (shiftedField A a (x,t.val) (W.gradient (x,t.val)))
        (ψ.val.fst.val.snd x)) = ∫ x in D, q (x,t.val) * ψ.val.snd x

/-- The spatial sections, including an empty section, keep their own Hilbert pivot. -/
abbrev CorrectionSlabs (p : Exponent) {b c : ℝ} (O : CorrectionPartition b c n) :=
  (i : Fin O.slabCount) →
    CorrectionSlab p (O.isOpen_sectionAt i) (O.time i.castSucc) (O.time i.succ)

/-- Slab solutions start at zero and retain the prior zero extension on the new section. -/
def IsInteriorCorrection (p : Exponent) (A : StructureOperator n) {b c : ℝ}
    (O : CorrectionPartition b c n) (a : Space n × ℝ → HilbertVec n)
    (q : Space n × ℝ → ℝ) (W : CorrectionSlabs p O) : Prop :=
  (∀ i, (W i).Solves A a q) ∧
    (∀ i : Fin O.slabCount, i.val = 0 →
      (W i).path (initialTime (O.timeStrict (Fin.castSucc_lt_succ (i := i)))) = 0) ∧
    ∀ i j : Fin O.slabCount, i.val + 1 = j.val →
      ((W j).path (initialTime (O.timeStrict (Fin.castSucc_lt_succ (i := j)))) :
        Space n → ℝ) =ᵐ[spatialMeasure (O.sectionAt j)]
        (O.sectionAt i).indicator
          ((W i).path (terminalTime (O.timeStrict (Fin.castSucc_lt_succ (i := i)))) : Space n → ℝ)

/-- The slab equations and trace conditions for `eq:resol-coefficient-correction` (forthcoming
revision of arXiv:2610.26466). -/
theorem interior_correction_spec {n : ℕ} (p : Exponent) (A : StructureOperator n) {b c : ℝ}
    (O : CorrectionPartition b c n) (a : Space n × ℝ → HilbertVec n)
    (q : Space n × ℝ → ℝ) (W : CorrectionSlabs p O) :
    IsInteriorCorrection p A O a q W ↔
      (∀ i, (W i).Solves A a q) ∧
      (∀ i : Fin O.slabCount, i.val = 0 →
        (W i).path (initialTime (O.timeStrict (Fin.castSucc_lt_succ (i := i)))) = 0) ∧
      ∀ i j : Fin O.slabCount, i.val + 1 = j.val →
        ((W j).path (initialTime (O.timeStrict (Fin.castSucc_lt_succ (i := j)))) :
          Space n → ℝ) =ᵐ[spatialMeasure (O.sectionAt j)]
          (O.sectionAt i).indicator
            ((W i).path (terminalTime (O.timeStrict (Fin.castSucc_lt_succ (i := i)))) :
              Space n → ℝ) :=
  Iff.rfl

namespace CorrectionSlabs

variable {p : Exponent} {b c : ℝ} {O : CorrectionPartition b c n} (W : CorrectionSlabs p O)

/-- Slab-wise zero extension of the values. The finite set of switch times is volume-null. -/
noncomputable def value (z : Space n × ℝ) : ℝ :=
  ∑ i : Fin O.slabCount, (spaceTimeCylinder (O.sectionAt i) (O.time i.castSucc)
    (O.time i.succ)).indicator (W i).value z

/-- The same zero extension applied to the spatial gradients. -/
noncomputable def gradient (z : Space n × ℝ) : HilbertVec n :=
  ∑ i : Fin O.slabCount, (spaceTimeCylinder (O.sectionAt i) (O.time i.castSucc)
    (O.time i.succ)).indicator (W i).gradient z

end CorrectionSlabs

end PParabolic.Coefficient.Internal
