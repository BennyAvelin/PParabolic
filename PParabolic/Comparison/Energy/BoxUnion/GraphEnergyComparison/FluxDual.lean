/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.ParabolicSobolev.PositivePart
public import PParabolic.Equation.Operator.FluxLpContinuity
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet


@[expose] public section
noncomputable section
open Wiener MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.Resolutivity.Dirichlet

/-- Every Lp' spatial flux induces its exact continuous functional on the
source mixed graph via the original Sobolev gradient. -/
theorem _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.source_spatial_flux_to_dual {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (F : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D)) :
    ∃ q : StrongDual ℝ (PParabolic.MixedGraph p hD), ∀ v : PParabolic.MixedGraph p hD,
      q v = ∫ x, inner ℝ (F x) (v.val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
  let _ : NormedAddCommGroup (PParabolic.MixedGraph p hD) := inferInstance
  let _ : NormedSpace ℝ (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
  let G : PParabolic.MixedGraph p hD →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D) :=
    (WithLp.sndL p.q ℝ _ _).comp ((PParabolic.FunctionSpaces.Internal.sobolevGraph p hD).subtypeL.comp (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD))
  let q : StrongDual ℝ (PParabolic.MixedGraph p hD) := (PParabolic.Analysis.Internal.fluxLpPairing p F).comp G
  refine ⟨q,?_⟩
  intro v
  change PParabolic.Analysis.Internal.fluxLpPairing p F (G v) = _
  rw [PParabolic.Analysis.Internal.fluxLpPairing_apply]
  rfl
end Wiener.Resolutivity.Dirichlet
end
