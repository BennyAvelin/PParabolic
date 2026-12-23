/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Supersolutions.Classes
public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.Equation.Weak.TraceFilter
public import PParabolic.Analysis.EssentialLowerLimit
public import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.Balls
public import PParabolic.Supersolutions.API.HasComparisonInitialTraceAtLeast

import PParabolic.Regularity.Degenerate.Plateau.ExistsPlateauPersistence.BoundedWeakComparison

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal

namespace PParabolic.Internal.TierB

/-- Proof module for the persistence theorem, (manuscript, `lem:persistence`) (manuscript,
`lem:persistence`; `subsec:preservation-lower`). The bounded-weak persistence export fixes the
intrinsic constant once; the clipped superparabolic representative then supplies the canonical
comparison bound with that same constant (the superparabolic clause of
arXiv:2610.26466v1, `lem:persistence`). -/
theorem exists_plateau_persistence {n : ℕ} (_hn : 2 ≤ n)
    (p : Exponent) (_hp : 2 < p.val) :
    ∃ κ : ℝ, 0 < κ ∧
      (∀ (x0 : Space n) (R b s S : ℝ), 0 < R → 0 < b → s < S →
        ∀ v : Space n × ℝ → ℝ,
        IsWeakSupersolution p
          (spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S) v →
        (∃ M : ℝ, ∀ᵐ y ∂volume.restrict
          (spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S),
          0 ≤ v y ∧ v y ≤ M) →
        HasInitialTraceAtLeast x0 R b s S v →
        ∀ z : spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S,
          spatialLength (z.val.1-x0) < R/2 →
          z.val.2 < s+κ*b^(2-p.val)*R^p.val →
          (b : EReal) ≤ essLiminf
            (spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S) v z) ∧
      (∀ (x0 : Space n) (R b s S : ℝ), 0 < R → 0 < b → s < S →
        ∀ v : Space n × ℝ → EReal,
        IsSuperparabolic p
          (spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S) v →
        (∀ y ∈ spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S,
          0 ≤ v y) →
        HasComparisonInitialTraceAtLeast x0 R b s S v →
        ∀ z : spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S,
          spatialLength (z.val.1-x0) < R/2 →
          z.val.2 < s+κ*b^(2-p.val)*R^p.val → (b : EReal) ≤ v z.val) := by
  obtain ⟨κ, hκ, hweak⟩ := _root_.PParabolic.Internal.TierB.ExistsPlateauPersistence.exists_bounded_weak_plateau_persistence _hn p _hp
  refine ⟨κ, hκ, hweak, ?_⟩
  intro x0 R b s S hR hb hsS v hv hv0 htrace z hzspace hzt
  let Q : Set (Space n × ℝ) :=
    spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S
  let u : Space n × ℝ → ℝ := fun y => (min (v y) (b : EReal)).toReal
  have hclip := _root_.PParabolic.Internal.TierB.ExistsPlateauPersistence.isWeakSupersolution_clip_with_trace_and_canonical_order _hn p _hp x0 R b s S hR hb hsS v hv hv0 htrace
  rcases hclip with ⟨huweak, hubounds, hutrace, hcanonical⟩
  have hQmeas : MeasurableSet Q := by
    dsimp [Q, spaceTimeCylinder]
    exact (FunctionSpaces.Internal.isOpen_quantitativePhysicalBall x0 R).prod
      isOpen_Ioo |>.measurableSet
  have hubounded : ∀ᵐ y ∂volume.restrict Q, 0 ≤ u y ∧ u y ≤ b := by
    filter_upwards [ae_restrict_mem hQmeas] with y hy
    exact hubounds y hy
  have hlower :
      (b : EReal) ≤ essLiminf Q u z :=
    hweak x0 R b s S hR hb hsS u huweak ⟨b, hubounded⟩ hutrace z hzspace hzt
  calc
    (b : EReal) ≤ essLiminf Q u z := hlower
    _ = (u z.val : EReal) := (hcanonical z).1.symm
    _ ≤ v z.val := (hcanonical z).2

end PParabolic.Internal.TierB
