/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Topology.Instances.EReal.Lemmas
public import PParabolic.Analysis.Euclidean

/-! Metric charts and measure transformations for the parabolic sum metric. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace PParabolic.Analysis.Comparison
open Filter
open scoped Topology
/-- The physical space-time chart for the sum metric; see
(manuscript, `full:thm:weak-harnack`). -/
def spaceTimeSumMetricChart (n : ℕ) :
    WithLp 1 (PParabolic.HilbertVec n × ℝ) ≃ₜ PParabolic.Space n × ℝ :=
  (WithLp.homeomorphProd 1 (PParabolic.HilbertVec n) ℝ).trans
    ((PParabolic.HilbertVec.continuousLinearEquivVec n).toHomeomorph.prodCongr
      (Homeomorph.refl ℝ))

/-- Restriction of the fixed chart to the inverse image of `Q`; see
(manuscript, `full:thm:weak-harnack`). -/
def spaceTimeSumMetricSubtypeHomeomorph {n : ℕ}
    (Q : Set (PParabolic.Space n × ℝ)) :
    {z : WithLp 1 (PParabolic.HilbertVec n × ℝ) // PParabolic.Analysis.Comparison.spaceTimeSumMetricChart n z ∈ Q} ≃ₜ
      {z : PParabolic.Space n × ℝ // z ∈ Q} :=
  (PParabolic.Analysis.Comparison.spaceTimeSumMetricChart n).subtype (fun _ => Iff.rfl)

private theorem sum_metric_spatial_distance {n : ℕ}
    (x y : PParabolic.HilbertVec n) :
    PParabolic.spatialLength
        (PParabolic.HilbertVec.continuousLinearEquivVec n x -
          PParabolic.HilbertVec.continuousLinearEquivVec n y) = dist x y := by
  rw [PParabolic.Analysis.spatialLength_eq_norm, dist_eq_norm]
  change ‖PParabolic.HilbertVec.ofVecL n
      (PParabolic.HilbertVec.toVec x - PParabolic.HilbertVec.toVec y)‖ =
    ‖x - y‖
  rw [map_sub]
  simp only [PParabolic.HilbertVec.ofVecL_apply, PParabolic.HilbertVec.ofVec_toVec]

/-- The inverse-image carrier is open and nonempty, and the fixed subtype
homeomorphism preserves the sum metric, neighborhoods, and lower
semicontinuity; see (manuscript, `full:thm:weak-harnack`). -/
theorem spaceTimeSumMetric_subtype_properties {n : ℕ} {Q : Set (PParabolic.Space n × ℝ)}
    (hQopen : IsOpen Q) (hQnonempty : Q.Nonempty) :
    IsOpen ((PParabolic.Analysis.Comparison.spaceTimeSumMetricChart n) ⁻¹' Q) ∧
    Nonempty {z : WithLp 1 (PParabolic.HilbertVec n × ℝ) //
      PParabolic.Analysis.Comparison.spaceTimeSumMetricChart n z ∈ Q} ∧
    (∀ x y : {z : WithLp 1 (PParabolic.HilbertVec n × ℝ) //
        PParabolic.Analysis.Comparison.spaceTimeSumMetricChart n z ∈ Q},
      dist x y =
        PParabolic.spatialLength
          ((PParabolic.Analysis.Comparison.spaceTimeSumMetricChart n x).1 - (PParabolic.Analysis.Comparison.spaceTimeSumMetricChart n y).1) +
          |(PParabolic.Analysis.Comparison.spaceTimeSumMetricChart n x).2 - (PParabolic.Analysis.Comparison.spaceTimeSumMetricChart n y).2|) ∧
    (∀ x (V : Set {z : PParabolic.Space n × ℝ // z ∈ Q}),
      V ∈ 𝓝 (PParabolic.Analysis.Comparison.spaceTimeSumMetricSubtypeHomeomorph Q x) ↔
        (PParabolic.Analysis.Comparison.spaceTimeSumMetricSubtypeHomeomorph Q) ⁻¹' V ∈ 𝓝 x) ∧
    (∀ f : {z : PParabolic.Space n × ℝ // z ∈ Q} → EReal,
      LowerSemicontinuous f ↔
        LowerSemicontinuous (f ∘ PParabolic.Analysis.Comparison.spaceTimeSumMetricSubtypeHomeomorph Q)) := by
  let h := PParabolic.Analysis.Comparison.spaceTimeSumMetricSubtypeHomeomorph Q
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact hQopen.preimage (PParabolic.Analysis.Comparison.spaceTimeSumMetricChart n).continuous
  · rcases hQnonempty with ⟨z, hz⟩
    exact ⟨h.symm ⟨z, hz⟩⟩
  · intro x y
    change dist x.1 y.1 = _
    rw [WithLp.prod_dist_eq_of_L1]
    change dist x.1.fst y.1.fst + dist x.1.snd y.1.snd =
      PParabolic.spatialLength
        (PParabolic.HilbertVec.continuousLinearEquivVec n x.1.fst -
          PParabolic.HilbertVec.continuousLinearEquivVec n y.1.fst) +
        |x.1.snd - y.1.snd|
    rw [sum_metric_spatial_distance, Real.dist_eq]
  · intro x V
    change V ∈ 𝓝 (h x) ↔ h ⁻¹' V ∈ 𝓝 x
    constructor
    · intro hV
      exact h.continuous.continuousAt (x := x) hV
    · intro hV
      have hV' : h.symm ⁻¹' (h ⁻¹' V) ∈ 𝓝 (h x) :=
        h.symm.continuous.continuousAt (x := h x) hV
      simpa only [Set.preimage_preimage, Function.comp_def,
        Homeomorph.apply_symm_apply, Set.preimage_id'] using hV'
  · intro f
    constructor
    · intro hf
      exact hf.comp h.continuous
    · intro hf
      change LowerSemicontinuous (f ∘ h) at hf
      have hf' := hf.comp h.symm.continuous
      simpa only [Function.comp_def, h.apply_symm_apply] using hf'
end PParabolic.Analysis.Comparison

end
