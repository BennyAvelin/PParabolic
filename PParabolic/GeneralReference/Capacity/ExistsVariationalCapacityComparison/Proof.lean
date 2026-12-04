/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.LipschitzBoundary
public import PParabolic.Capacity.API.ParabolicCapacity
public import PParabolic.Capacity.API.IntrinsicWienerMeasure
public import PParabolic.Supersolutions.API.RieszMeasureAndTruncation
public import PParabolic.FunctionSpaces.Sobolev.SobolevZero
public import PParabolic.FunctionSpaces.Sobolev.SupportedSmoothClasses
public import PParabolic.GeneralReference.Capacity.CapacitaryMeasureCharacterization
public import PParabolic.Capacity.Variational.MassBound
import PParabolic.Capacity.Variational.RayComparison
public import PParabolic.GeneralReference.CapacitaryMeasure
public import PParabolic.GeneralReference.CapacityDatum
public import PParabolic.GeneralReference.ParabolicCapacity
public import PParabolic.GeneralReference.VariationalCapacity

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff NNReal CompactlySupported

namespace PParabolic.Internal.TierC

/-- The infinite-horizon variational capacity and parabolic capacity are comparable with one constant depending only on `n` and `p`. -/
theorem exists_variationalCapacity_comparison {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 1 < C ∧ ∀ (d : GeneralReference.CapacityDatum n), d.height = 1 →
      let V := GeneralReference.variationalCapacity p hp d.domain d.bottom d.compactSet d.isCompact
        (fun _ hz => ⟨(d.subset hz).1, (d.subset hz).2.1⟩)
      V ≤ ENNReal.ofReal C * GeneralReference.parabolicCapacity hn p (Or.inr hp) d ∧
      GeneralReference.parabolicCapacity hn p (Or.inr hp) d ≤ ENNReal.ofReal C * V := by
  obtain ⟨C₁, hC₁, h₁⟩ := PParabolic.GeneralReference.exists_variationalCapacity_le_mul_parabolicCapacity_unitHeight hn p hp
  obtain ⟨C₂, hC₂, h₂⟩ := PParabolic.GeneralReference.exists_parabolicCapacity_le_mul_variationalCapacity_unitHeight hn p hp
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left C₁ C₂), ?_⟩
  intro d hd
  dsimp only
  constructor
  · calc
      GeneralReference.variationalCapacity p hp d.domain d.bottom d.compactSet d.isCompact
          (fun _ hz => ⟨(d.subset hz).1, (d.subset hz).2.1⟩) ≤
        ENNReal.ofReal C₁ * GeneralReference.parabolicCapacity hn p (Or.inr hp) d := h₁ d hd
      _ ≤ ENNReal.ofReal (max C₁ C₂) * GeneralReference.parabolicCapacity hn p (Or.inr hp) d := by
        gcongr
        exact le_max_left C₁ C₂
  · calc
      GeneralReference.parabolicCapacity hn p (Or.inr hp) d ≤
        ENNReal.ofReal C₂ * GeneralReference.variationalCapacity p hp d.domain d.bottom d.compactSet
          d.isCompact (fun _ hz => ⟨(d.subset hz).1, (d.subset hz).2.1⟩) := h₂ d hd
      _ ≤ ENNReal.ofReal (max C₁ C₂) * GeneralReference.variationalCapacity p hp d.domain d.bottom
          d.compactSet d.isCompact (fun _ hz => ⟨(d.subset hz).1, (d.subset hz).2.1⟩) := by
        gcongr
        exact le_max_right C₁ C₂

end PParabolic.Internal.TierC
