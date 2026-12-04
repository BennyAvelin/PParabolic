/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Comparison.DifferenceEnergy.ScalarTensorDensity
namespace Wiener
end Wiener

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology BigOperators
namespace Wiener
/-- The literal nonnegative compact smooth spatial elements of the actual mixed graph. -/
@[expose] def _root_.PParabolic.Comparison.Internal.nonnegativeSmoothMixedGraphs {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : Set (PParabolic.Comparison.Internal.zeroTraceL2Graph p hD) :=
  {v | ∃ (psi : PParabolic.Space n → ℝ) (hp : ContDiff ℝ (⊤ : ℕ∞) psi)
    (hc : HasCompactSupport psi) (hs : tsupport psi ⊆ D),
    (∀ x, 0 ≤ psi x) ∧ v = PParabolic.Comparison.Internal.supportedSmoothMixedGraph p hD psi hp hc hs}

/-- No source assumption is added: spatial positive graph density supplies this closure membership. -/
private theorem positive_graph_mem_smooth_closure {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (v : PParabolic.Comparison.Internal.zeroTraceL2Graph p hD)
    (hv : ∀ᵐ x ∂volume.restrict D, 0 ≤ v.val.2 x) :
    v ∈ closure (PParabolic.Comparison.Internal.nonnegativeSmoothMixedGraphs p hD) := by
  obtain ⟨psi,hp,hc,hs,hp0,hlim⟩ := PParabolic.Comparison.Internal.exists_nonneg_supportedSmooth_graph_tendsto p D hD v hv
  exact mem_closure_of_tendsto hlim
    (Eventually.of_forall (fun k => ⟨psi k,hp k,hc k,hs k,hp0 k,rfl⟩))

local instance _root_.PParabolic.Comparison.Internal.timeDensityGraphNormedAddCommGroup {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : NormedAddCommGroup (PParabolic.Comparison.Internal.zeroTraceL2Graph p hD) := inferInstance
local instance _root_.PParabolic.Comparison.Internal.timeDensityGraphNormedSpace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : NormedSpace ℝ (PParabolic.Comparison.Internal.zeroTraceL2Graph p hD) := inferInstance

/-- Every genuine positive graph profile is approximable by finite positive compact smooth tensors. -/
theorem _root_.PParabolic.Comparison.Internal.positive_graph_profile_mem_smooth_tensor_sum_closure {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (b T : ℝ) (hbt : b < T)
    (Z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Comparison.Internal.zeroTraceL2Graph p hD)
    (hZ : MemLp Z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hZ0 : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ∀ᵐ x ∂volume.restrict D, 0 ≤ (Z t).val.2 x) :
    hZ.toLp Z ∈ closure
      (AddSubmonoid.closure (PParabolic.Comparison.Internal.smoothScalarTensorSet p b T (PParabolic.Comparison.Internal.nonnegativeSmoothMixedGraphs p hD)) :
        Set (Lp (PParabolic.Comparison.Internal.zeroTraceL2Graph p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))) := by
  let : Fact (p.q ≠ ∞) := ⟨p.q_lt_top.ne⟩
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let : IsSeparable (volume.restrict D) := inferInstance
  let : SecondCountableTopology (Lp ℝ p.q (volume.restrict D)) := inferInstance
  let : SecondCountableTopology (Lp (PParabolic.HilbertVec n) p.q (volume.restrict D)) := inferInstance
  let : SecondCountableTopology (PParabolic.FunctionSpaces.SobolevLpPair p D) := inferInstance
  let : SecondCountableTopology (PParabolic.FunctionSpaces.ZeroTraceClass p hD) := inferInstance
  let : SecondCountableTopology (Lp ℝ 2 (volume.restrict D)) := inferInstance
  let : SecondCountableTopology (PParabolic.Comparison.Internal.zeroTraceL2Graph p hD) := inferInstance
  let C : Set (PParabolic.Comparison.Internal.zeroTraceL2Graph p hD) := {z | ∀ᵐ x ∂volume.restrict D, 0 ≤ z.val.2 x}
  have hC0 : (0 : PParabolic.Comparison.Internal.zeroTraceL2Graph p hD) ∈ C := by
    change ∀ᵐ x ∂volume.restrict D, 0 ≤ (0 : PParabolic.Comparison.Internal.zeroTraceL2Graph p hD).val.2 x
    change ∀ᵐ x ∂volume.restrict D, 0 ≤ (0 : Lp ℝ 2 (volume.restrict D)) x
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict D)] with x hx
    rw [hx]
    exact le_refl (0 : ℝ)
  exact @PParabolic.Comparison.Internal.cone_profile_mem_smooth_tensor_sum_closure (PParabolic.Comparison.Internal.zeroTraceL2Graph p hD)
    inferInstance inferInstance inferInstance p b T hbt
    (PParabolic.Comparison.Internal.nonnegativeSmoothMixedGraphs p hD) C hC0
    (fun v hv => Wiener.positive_graph_mem_smooth_closure p D hD v hv) Z hZ hZ0
end Wiener
