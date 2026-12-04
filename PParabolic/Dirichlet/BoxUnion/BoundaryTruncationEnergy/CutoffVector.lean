/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.FixedCutoffGraphLimit
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.EnergyBound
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
local instance _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.graphNAG {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedAddCommGroup (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
local instance _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.graphNS {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p hD
local instance _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.graphCS {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    CompleteSpace (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_complete p hD

private theorem dd36_cutoff_gradient_vector {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    {b T : ℝ} (φ : PParabolic.Space n × ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (P w : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.MixedGraph p hD)
    (hg : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, ∀ i : Fin n,
      (w t).val.fst.val.snd x i = φ (x,t.val) * (P t).val.fst.val.snd x i +
        (P t).val.snd x * fderiv ℝ φ (x,t.val) (PParabolic.FunctionSpaces.Internal.basisVec i,0)) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ((w t).val.fst.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
        φ (x,t.val) • (P t).val.fst.val.snd x + (P t).val.fst.val.fst x •
          PParabolic.FunctionSpaces.smoothSpatialGradient (fun y => φ (y,t.val)) x := by
  filter_upwards [hg] with t ht
  filter_upwards [ht,(P t).property] with x hx hp
  rw [PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_spatial_gradient_time_section φ hφ t.val x]
  apply PiLp.ext
  intro i
  change (w t).val.fst.val.snd x i = φ (x,t.val) * (P t).val.fst.val.snd x i +
    (P t).val.fst.val.fst x * fderiv ℝ φ (x,t.val) (PParabolic.FunctionSpaces.Internal.basisVec i,0)
  rw [hp]
  exact hx i

/-- The smooth cutoff of the bounded graph path, with a vector product gradient. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_bounded_graph_cutoff_vector {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {b T : ℝ} (P : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.MixedGraph p hD)
    (hP : MemLp P p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (B : ℝ) (hB : ∀ t, ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (P t)‖ ≤ B)
    (φ : PParabolic.Space n × ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hcφ : HasCompactSupport φ) :
    ∃ w : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.MixedGraph p hD,
      MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        ((w t).val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => φ (x,t.val) * (P t).val.snd x) ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        ((w t).val.fst.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
          φ (x,t.val) • (P t).val.fst.val.snd x + (P t).val.fst.val.fst x •
            PParabolic.FunctionSpaces.smoothSpatialGradient (fun y => φ (y,t.val)) x := by
  obtain ⟨w,hw,hwv,hwg⟩ := @PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.bounded_graph_cutoff_mixed_path n p D hD hDb b T P hP B hB φ hφ hcφ
  exact ⟨w,hw,hwv,Wiener.Resolutivity.Dirichlet.dd36_cutoff_gradient_vector p hD φ hφ P w hwg⟩

end Wiener.Resolutivity.Dirichlet
end
