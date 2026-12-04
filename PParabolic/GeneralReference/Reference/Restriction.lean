/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.GeneralReference.CapacityDatum
public import PParabolic.GeneralReference.Continuation
public import PParabolic.GeneralReference.CompactObstacle
public import PParabolic.GeneralReference.Balayage
public import PParabolic.Supersolutions.Classes

import PParabolic.GeneralReference.Reference.ContinuationGeometry
import PParabolic.Supersolutions.Comparison.TranslationRestriction

/-!
# Restriction and order for reference reductions

This file proves that compact-obstacle majorants and reductions respect
inclusion of reference continuations, and compares their lower regularizations.
-/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set
open scoped Topology ENNReal

namespace PParabolic.GeneralReference

/-- The literal compact-obstacle indicators agree for identical compact sets and heights. -/
theorem indicator_eq_of_compactSet_eq_of_height_eq {n : ℕ}
    (d e : CapacityDatum n)
    (hK : d.compactSet = e.compactSet) (ha : d.height = e.height) :
    d.compactSet.indicator (fun _ : Space n × ℝ => d.height) =
      e.compactSet.indicator (fun _ : Space n × ℝ => e.height) := by
  rw [hK, ha]

/-- The corresponding `compactObstacle` functions are literally equal. -/
theorem compactObstacle_function_eq_of_compactSet_eq_of_height_eq {n : ℕ}
    (d e : CapacityDatum n)
    (hK : d.compactSet = e.compactSet) (ha : d.height = e.height) :
    (compactObstacle d).function = (compactObstacle e).function := by
  change d.compactSet.indicator (fun _ : Space n × ℝ => d.height) =
    e.compactSet.indicator (fun _ : Space n × ℝ => e.height)
  exact indicator_eq_of_compactSet_eq_of_height_eq d e hK ha

/-- Every nonnegative superparabolic majorant
on the larger actual continuation remains an admissible majorant on the
smaller actual continuation when the compact obstacle is the same. (manuscript, `eq:domain-capacity`) -/
theorem mem_pointwiseMajorants_of_continuation_subset {n : ℕ} (_hn : 2 ≤ n)
    (p : Exponent) (_hp : IsWienerExponent n p)
    (d e : CapacityDatum n)
    (hK : d.compactSet = e.compactSet) (ha : d.height = e.height)
    (hU : continuation d.domain d.bottom ⊆ continuation e.domain e.bottom)
    (v : Space n × ℝ → EReal)
    (hv : v ∈ Supersolutions.Comparison.pointwiseMajorants p
      (continuation e.domain e.bottom) (compactObstacle e).function) :
    v ∈ Supersolutions.Comparison.pointwiseMajorants p
      (continuation d.domain d.bottom) (compactObstacle d).function := by
  have hVopen := isOpen_continuation d.domain d.bottom
  refine ⟨PParabolic.IsSuperparabolic.restrict_open hv.1 hVopen hU, ?_⟩
  intro z hz
  obtain ⟨hnonneg, hmajorizes⟩ := hv.2 z (hU hz)
  refine ⟨hnonneg, ?_⟩
  rw [compactObstacle_function_eq_of_compactSet_eq_of_height_eq d e hK ha]
  exact hmajorizes

/-- Under a fixed compact obstacle and height, inclusion of the actual continuation
references orders their raw pointwise reductions on the smaller reference. -/
theorem pointwiseReduction_le_of_continuation_subset {n : ℕ} (_hn : 2 ≤ n)
    (p : Exponent) (_hp : IsWienerExponent n p)
    (d e : CapacityDatum n)
    (hK : d.compactSet = e.compactSet) (ha : d.height = e.height)
    (hU : continuation d.domain d.bottom ⊆ continuation e.domain e.bottom) :
    ∀ z ∈ continuation d.domain d.bottom,
      Supersolutions.Comparison.pointwiseReduction p
          (continuation d.domain d.bottom) (compactObstacle d).function z ≤
        Supersolutions.Comparison.pointwiseReduction p
          (continuation e.domain e.bottom) (compactObstacle e).function z := by
  intro z hz
  change (⨅ v : Supersolutions.Comparison.pointwiseMajorants p
      (continuation d.domain d.bottom) (compactObstacle d).function, v.val z) ≤
    ⨅ v : Supersolutions.Comparison.pointwiseMajorants p
      (continuation e.domain e.bottom) (compactObstacle e).function, v.val z
  apply le_iInf
  intro v
  let w : Supersolutions.Comparison.pointwiseMajorants p
      (continuation d.domain d.bottom) (compactObstacle d).function :=
    ⟨v.val, mem_pointwiseMajorants_of_continuation_subset _hn p _hp d e hK ha hU
      v.val v.property⟩
  exact iInf_le_of_le w le_rfl

/-- Under the same compact obstacle and height,
inclusion of the actual continuation references orders their Euclidean-ball
lower regularizations on the smaller reference. (manuscript, `thm:upper-main`) -/
theorem balayage_le_of_continuation_subset {n : ℕ} (_hn : 2 ≤ n)
    (p : Exponent) (_hp : IsWienerExponent n p)
    (d e : CapacityDatum n)
    (hK : d.compactSet = e.compactSet) (ha : d.height = e.height)
    (hU : continuation d.domain d.bottom ⊆ continuation e.domain e.bottom) :
    ∀ z : continuation d.domain d.bottom,
      balayage p d.domain d.bottom (compactObstacle d) z ≤
        balayage p e.domain e.bottom (compactObstacle e) ⟨z.val, hU z.property⟩ := by
  intro z
  change (⨆ ρ : {r : ℝ // 0 < r ∧
      Analysis.Internal.Comparison.spaceTimeBall z.val r ⊆
        continuation d.domain d.bottom},
      Analysis.Internal.Comparison.ballInfimum
        (Supersolutions.Comparison.pointwiseReduction p
          (continuation d.domain d.bottom) (compactObstacle d).function) z.val ρ) ≤
    ⨆ ρ : {r : ℝ // 0 < r ∧
      Analysis.Internal.Comparison.spaceTimeBall z.val r ⊆
        continuation e.domain e.bottom},
      Analysis.Internal.Comparison.ballInfimum
        (Supersolutions.Comparison.pointwiseReduction p
          (continuation e.domain e.bottom) (compactObstacle e).function) z.val ρ
  apply iSup_le
  intro ρ
  let ρ' : {r : ℝ // 0 < r ∧
      Analysis.Internal.Comparison.spaceTimeBall z.val r ⊆
        continuation e.domain e.bottom} :=
    ⟨ρ.val, ρ.property.1, ρ.property.2.trans hU⟩
  apply le_iSup_of_le ρ'
  apply le_iInf
  intro y
  calc
    (⨅ w : Analysis.Internal.Comparison.spaceTimeBall z.val ρ.val,
        Supersolutions.Comparison.pointwiseReduction p
          (continuation d.domain d.bottom) (compactObstacle d).function w.val) ≤
      Supersolutions.Comparison.pointwiseReduction p
        (continuation d.domain d.bottom) (compactObstacle d).function y.val := iInf_le _ y
    _ ≤ Supersolutions.Comparison.pointwiseReduction p
        (continuation e.domain e.bottom) (compactObstacle e).function y.val :=
      pointwiseReduction_le_of_continuation_subset _hn p _hp d e hK ha hU y.val
        (ρ.property.2 y.property)

/-- The raw reduction on a finite continuation is bounded by the whole-space raw
reduction for the same compact obstacle. -/
theorem pointwiseReduction_continuation_le_univ
    {n : ℕ} (p : Exponent) (d : CapacityDatum n)
    (z : continuation d.domain d.bottom) :
    Supersolutions.Comparison.pointwiseReduction p
        (continuation d.domain d.bottom)
        (d.compactSet.indicator (fun _ : Space n × ℝ => d.height)) z.val ≤
      Supersolutions.Comparison.pointwiseReduction p Set.univ
        (d.compactSet.indicator (fun _ : Space n × ℝ => d.height)) z.val := by
  change (⨅ v : Supersolutions.Comparison.pointwiseMajorants p
      (continuation d.domain d.bottom)
      (d.compactSet.indicator (fun _ : Space n × ℝ => d.height)), v.val z.val) ≤
    ⨅ v : Supersolutions.Comparison.pointwiseMajorants p Set.univ
      (d.compactSet.indicator (fun _ : Space n × ℝ => d.height)), v.val z.val
  apply le_iInf
  intro v
  have hvRestr : v.val ∈ Supersolutions.Comparison.pointwiseMajorants p
      (continuation d.domain d.bottom)
      (d.compactSet.indicator (fun _ : Space n × ℝ => d.height)) := by
    refine ⟨PParabolic.IsSuperparabolic.restrict_open v.property.1
      (isOpen_continuation d.domain d.bottom) (Set.subset_univ _), ?_⟩
    intro y hy
    exact v.property.2 y (Set.mem_univ y)
  exact iInf_le_of_le ⟨v.val, hvRestr⟩ le_rfl

end PParabolic.GeneralReference
