/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Capacity.Coefficient.Measure
public import PParabolic.Perron.Coefficient.Vocabulary

/-!
Defines the receiving slice measure, section mass, upper essential-limit
representative, local continuous L² paths, frontier distance, and time convolution.
-/

@[expose] public section
set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace PParabolic.Coefficient.Internal

open FunctionSpaces FunctionSpaces.Evolution

variable {n : ℕ}

/-- The ambient time-zero measure with spatial density on the receiving ball. -/
def sliceAtom (B : Set (Space n)) (density : Space n → ℝ) :
    Measure (Space n × ℝ) :=
  Measure.map (fun x => (x, (0 : ℝ)))
    ((volume.restrict B).withDensity (fun x => ENNReal.ofReal (density x)))

/-- The spatial section at an absolute time, integrated over the indicated base. -/
def realSliceMass (D : Set (Space n)) (u : Space n × ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in D, u (x, t)

/-- The upper essential-limit representative of a real function on the domain. -/
def upperRepresentative (U : Set (Space n × ℝ)) (u : Space n × ℝ → ℝ)
    (z : U) : EReal :=
  -essLiminf U (-u) z

/-- The local continuous L² time sections in the DGV solution class. -/
def HasLocalL2Path (U : Set (Space n × ℝ)) (u : Space n × ℝ → ℝ) : Prop :=
  ∀ (D : Set (Space n)), IsOpen D → IsCompact (closure D) →
    ∀ (s t : ℝ), s < t → closure D ×ˢ Icc s t ⊆ U →
      ∃ P : HPath D s t, ∀ τ : ClosedTime s t, IsIdentifiedSlice u P τ

/-- The uniform distance of two continuous data on the full frontier. -/
def frontierDistance (Θ : PerronDomain n) (f g : C(frontier Θ.carrier, ℝ)) : ℝ :=
  sSup (Set.range fun z => |f z - g z|)

/-- Time convolution of a function extended by zero off the test domain. -/
def timeConvolution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set (Space n × ℝ)) (κ : ℝ → ℝ) (u : Space n × ℝ → E)
    (h : ℝ) (z : Space n × ℝ) : E :=
  ∫ s : ℝ, (h⁻¹ * κ (s / h)) • (U.indicator u) (z.1, z.2 - s)

end PParabolic.Coefficient.Internal
