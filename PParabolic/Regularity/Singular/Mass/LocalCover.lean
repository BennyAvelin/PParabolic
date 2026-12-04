/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.Balls
import Mathlib.Topology.Compactness.Lindelof
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular


/-! Countable local-ball transfer of almost-everywhere annular estimates. -/

public section
noncomputable section
open MeasureTheory Set
namespace Wiener.LocalEnergy.Singular

/-- Local essential bounds with a uniform radius give an essential bound on
an arbitrary spatial set. The countable subcover removes the exceptional
sets rigorously; no pointwise representative is selected. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.mass_ae_of_physical_ball_neighborhoods {n : ℕ} (A : Set (PParabolic.Space n))
    {r : ℝ} (hr : 0 < r) (P : PParabolic.Space n → Prop)
    (hlocal : ∀ x0 ∈ A, ∀ᵐ x ∂volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 r), P x) :
    ∀ᵐ x ∂volume.restrict A, P x := by
  let U : A → Set (PParabolic.Space n) := fun x => PParabolic.FunctionSpaces.quantitativePhysicalBall x.val r
  have hcover : A ⊆ ⋃ x : A, U x := by
    intro x hx
    apply mem_iUnion.mpr
    refine ⟨⟨x,hx⟩,?_⟩
    change PParabolic.spatialLength (x-x) < r
    rw [sub_self,PParabolic.Analysis.spatialLength_eq_norm]
    change ‖(0 : PParabolic.HilbertVec n)‖ < r
    rw [norm_zero]
    exact hr
  obtain ⟨S,hS,hcov⟩ := (HereditarilyLindelofSpace.isLindelof A).elim_countable_subcover
    U (fun x => PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall x.val r) hcover
  have hall := (ae_restrict_biUnion_iff (μ := (volume : Measure (PParabolic.Space n))) U hS P).mpr
    (fun x _ => hlocal x.val x.property)
  exact ae_mono (Measure.restrict_mono hcov le_rfl) hall

end Wiener.LocalEnergy.Singular
