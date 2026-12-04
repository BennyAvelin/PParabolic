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
public import PParabolic.GeneralReference.ReferenceCylinder
public import PParabolic.GeneralReference.Cylinder
public import PParabolic.GeneralReference.ObstacleDatum

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff NNReal CompactlySupported

namespace PParabolic.GeneralReference

/-- Finite top and a prescribed bound are input data; reduction still uses the continuation. -/
def obstacleOfCylinder {n : ℕ} (Q : ReferenceCylinder n) (a : ℝ)
    (ψ : Space n × ℝ → ℝ) (hψ0 : ∀ z, 0 ≤ ψ z) (hψa : ∀ z, ψ z ≤ a)
    (hcompact : HasCompactSupport ψ) (hsupport : tsupport ψ ⊆ cylinder Q) :
    ObstacleDatum Q.domain Q.bottom where
  function := ψ
  nonneg := hψ0
  bounded := by
    refine ⟨a, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact hψa z
  compactSupport := hcompact
  support_subset := fun _ hz => ⟨(hsupport hz).1, (hsupport hz).2.1⟩

end PParabolic.GeneralReference
