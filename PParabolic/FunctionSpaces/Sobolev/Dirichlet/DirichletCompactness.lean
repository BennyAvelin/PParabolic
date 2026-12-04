/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/-
The compactness argument uses the Dirichlet L¹ and higher-integrability estimates.
The metric sequential compactness and compact-operator APIs are from Mathlib,
licensed under Apache-2.0.
-/
module

public import PParabolic.Analysis.API.ExponentGuards

public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletL1Compactness
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletCompactnessUpgrade
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.SpecificLimits.Basic
namespace Wiener
end Wiener
namespace Wiener.DirichletSpace
end Wiener.DirichletSpace


/-! Compactness of the actual source Dirichlet embedding into H = L²(D).

The L¹ finite-cover estimate and higher-integrability upgrade provide the
compactness inputs. The canonical value map and the Euclidean
gradient norm are unchanged. Only relative compactness of bounded images is
asserted; no closedness of the image of a closed ball is asserted.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace Wiener.DirichletSpace

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D}

/-- Every sequence bounded in the original gradient norm has an actual strong
H limit along strictly increasing indices, throughout the strict source range.
The ambient L¹ total boundedness is produced here, rather than assumed. -/
private theorem exists_toValueLp_subseq_tendsto
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (v : ℕ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (R : ℝ) (hR : ∀ j, ‖v j‖ ≤ R) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ q : PParabolic.FunctionSpaces.ValueLp D,
      Tendsto (fun j => (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v (σ j))) hp)) atTop (𝓝 q) := by
  exact PParabolic.FunctionSpaces.DirichletSpace.exists_toValueLp_subseq_tendsto_of_totallyBounded_zeroExtension hp v R hR
    (PParabolic.FunctionSpaces.DirichletSpace.totallyBounded_range_toZeroExtensionL1 v R hR)

/-- The closure in H of the actual image of the source unit ball is compact. -/
private theorem isCompact_closure_image_toValueContinuousLinearMap_unitBall
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) :
    IsCompact (closure ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap (hn := hn) (ho := ho) (hb := hb) hp) ''
      Metric.closedBall 0 (1 : ℝ))) := by
  classical
  let J := PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap (hn := hn) (ho := ho) (hb := hb) hp
  let S := J '' Metric.closedBall 0 (1 : ℝ)
  apply IsSeqCompact.isCompact
  intro y hy
  have happrox (j : ℕ) : ∃ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      ‖v‖ ≤ 1 ∧ dist (y j) (J v) < 1 / ((j : ℝ) + 1) := by
    obtain ⟨z, hz, hdist⟩ := Metric.mem_closure_iff.mp (hy j)
      (1 / ((j : ℝ) + 1)) (one_div_pos.mpr (by positivity))
    obtain ⟨v, hv, rfl⟩ := hz
    exact ⟨v, by simpa only [Metric.mem_closedBall, dist_zero_right] using hv, hdist⟩
  choose v hv hdist using happrox
  obtain ⟨σ, hσ, q, hq⟩ := exists_toValueLp_subseq_tendsto hp v 1 hv
  have hJ : Tendsto (fun j => J (v (σ j))) atTop (𝓝 q) := hq
  have hqmem : q ∈ closure S := isClosed_closure.mem_of_tendsto hJ
    (Eventually.of_forall fun j => subset_closure ⟨v (σ j),
      by simpa only [Metric.mem_closedBall, dist_zero_right] using hv (σ j), rfl⟩)
  refine ⟨q, hqmem, σ, hσ, ?_⟩
  have herror : Tendsto (fun j => dist (J (v (σ j))) (y (σ j))) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => dist_nonneg) (fun j => ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hσ.tendsto_atTop)
    rw [dist_comm]
    exact (hdist (σ j)).le
  exact hJ.congr_dist herror

/-- The source embedding V → H is a compact operator, with no additional
compactness, reflexivity, bounded-value, or positive-volume premise. -/
theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.isCompactOperator_toValueContinuousLinearMap
    (hp : PParabolic.IsEnergyExponent n p) :
    IsCompactOperator (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap (hn := hn) (ho := ho) (hb := hb) hp) := by
  exact (isCompactOperator_iff_isCompact_closure_image_closedBall
    (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap (hn := hn) (ho := ho) (hb := hb) hp).toLinearMap
    zero_lt_one).mpr (Wiener.DirichletSpace.isCompact_closure_image_toValueContinuousLinearMap_unitBall hp)

/-- Every bounded subset of the actual source space has compact image closure in H. -/
private theorem isCompact_closure_image_toValueContinuousLinearMap
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {s : Set (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)} (hs : Bornology.IsBounded s) :
    IsCompact (closure ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap hp) '' s)) :=
  (PParabolic.FunctionSpaces.DirichletSpace.isCompactOperator_toValueContinuousLinearMap hp).isCompact_closure_image_of_bounded
    (f := (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap hp).toLinearMap) hs

end Wiener.DirichletSpace
