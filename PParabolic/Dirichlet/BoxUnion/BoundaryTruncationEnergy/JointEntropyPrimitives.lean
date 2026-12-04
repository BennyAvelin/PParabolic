/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.PrimitiveIntegrable
import PParabolic.FunctionSpaces.TimeDependent.HPathJointRepresentatives
import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.ProductAndPairing
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Set Filter MeasureTheory Wiener Wiener.Evolution
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- A continuous source L² path has one joint representative whose smooth
and limiting entropy primitives are integrable on the actual finite cylinder. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_source_joint_entropy_primitives {n : ℕ} {D : Set (PParabolic.Space n)}
    (hDb : Bornology.IsBounded D) {b T : ℝ} (Z : PParabolic.FunctionSpaces.Evolution.HPath D b T) :
    ∃ S : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ,
      Measurable S ∧ MemLp S 2 (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => S (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] Z.interior t) ∧
      (∀ ε : ℝ, 0 < ε →
        Integrable (fun y => ∫ r in (0 : ℝ)..S y, PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε r)
          (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
        ∀ δ : ℝ, 0 < δ → Integrable (fun y => ∫ r in (0 : ℝ)..S y, PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ r)
          (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)) ∧
      ∀ (weight : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) (C : ℝ), 0 ≤ C →
        Measurable weight → (∀ y, ‖weight y‖ ≤ C) → ∀ ε : ℝ, 0 < ε →
        Integrable (fun y => weight y * (∫ r in (0 : ℝ)..S y, PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε r))
          (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
        (∀ δ : ℝ, 0 < δ → Integrable (fun y => weight y *
          (∫ r in (0 : ℝ)..S y, PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ r)) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)) ∧
        Tendsto (fun δ : ℝ => ∫ y, weight y * (∫ r in (0 : ℝ)..S y, PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ r)
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) (nhdsWithin 0 (Ioi 0))
          (𝓝 (∫ y, weight y * (∫ r in (0 : ℝ)..S y, PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε r)
            ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)) := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    inferInstanceAs (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
  have hZ := Z.memLp_interior 2
  obtain ⟨e,_he,hs⟩ := PParabolic.FunctionSpaces.Internal.BochnerFoundations.exists_spaceTimeLp_isometry D b T (E := ℝ) 2 (by norm_num)
  let S : Lp ℝ 2 (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := e.symm (hZ.toLp Z.interior)
  have hsections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => S (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] Z.interior t := by
    filter_upwards [hs (hZ.toLp Z.interior), hZ.coeFn_toLp] with t ht heq
    exact ht.symm.trans (Eventually.of_forall fun x => congrFun (congrArg (fun v : PParabolic.FunctionSpaces.ValueLp D => (v : PParabolic.Space n → ℝ)) heq) x)
  have hint : Integrable (fun y => |S y|) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    simpa only [Real.norm_eq_abs] using ((Lp.memLp S).integrable (by norm_num)).norm
  refine ⟨S,(Lp.stronglyMeasurable S).measurable,Lp.memLp S,hsections,?_⟩
  constructor
  · intro ε hε
    have hp := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropy_primitive_weighted_measurable_limit (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)
      S (fun _ => 1) (Lp.stronglyMeasurable S).measurable measurable_const (by simpa using hint) hε
    constructor
    · simpa using hp.1
    · intro δ hδ
      simpa using hp.2.1 δ hδ
  · intro weight C hC hweight hbound ε hε
    have hdom : Integrable (fun y => |weight y| * |S y|) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
      have hm : AEStronglyMeasurable (fun y => |weight y| * |S y|) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
        change AEStronglyMeasurable (fun y => ‖weight y‖ * ‖S y‖) _
        exact (hweight.norm.mul (Lp.stronglyMeasurable S).measurable.norm).aestronglyMeasurable
      apply (hint.const_mul C).mono' hm
      filter_upwards with y
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
      exact mul_le_mul_of_nonneg_right (by simpa only [Real.norm_eq_abs] using hbound y) (abs_nonneg _)
    exact PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropy_primitive_weighted_measurable_limit (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)
      S weight (Lp.stronglyMeasurable S).measurable hweight hdom hε

end Wiener.Resolutivity.Dirichlet
end
