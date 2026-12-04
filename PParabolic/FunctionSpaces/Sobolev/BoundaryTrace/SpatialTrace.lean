/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.TraceMap.Operator
public import PParabolic.FunctionSpaces.Sobolev.Replacement.FullDifference
import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.TraceKernel

/-! The spatial trace of a Dirichlet-space element embedded in the full Sobolev space. -/

public section

/-- The spatial trace of a Dirichlet-space element embedded in the full Sobolev space is zero. -/
theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.spatialTrace_toSobolevContinuousLinearMap
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hl : PParabolic.Analysis.HasLipschitzBoundary D)
    (z : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl
      (PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap z) = 0 := by
  apply LinearMap.mem_ker.mp
  rw [PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace_ker hn p ho hb hl]
  change z.toClass.val ∈ PParabolic.FunctionSpaces.zeroTraceGraph p ho
  exact z.toClass.property
