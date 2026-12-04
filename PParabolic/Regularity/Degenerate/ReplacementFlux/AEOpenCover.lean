/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
open MeasureTheory Set Filter
namespace Wiener.Necessity

/-- AE estimates on an open cover glue on a Lindelof set. The countable
subcover is constructed, so no uncountable intersection of full-measure sets
or continuity of the estimated function is required. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.ae_restrict_of_open_cover {X ι : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X)
    (S : Set X) (hS : IsLindelof S) (hSm : MeasurableSet S)
    (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) (hcover : S ⊆ ⋃ i, U i)
    (P : X → Prop) (hP : ∀ i, ∀ᵐ x ∂μ.restrict (U i), P x) :
    ∀ᵐ x ∂μ.restrict S, P x := by
  obtain ⟨K,hK,hcov⟩ := hS.elim_countable_subcover U hU hcover
  have ha : ∀ᵐ x ∂μ, ∀ i ∈ K, x ∈ U i → P x :=
    (ae_ball_iff hK).mpr (fun i _ => (ae_restrict_iff' (hU i).measurableSet).mp (hP i))
  apply (ae_restrict_iff' hSm).mpr
  filter_upwards [ha] with x hx hxS
  obtain ⟨i,hi,hiU⟩ := mem_iUnion₂.mp (hcov hxS)
  exact hx i hi hiU
end Wiener.Necessity
