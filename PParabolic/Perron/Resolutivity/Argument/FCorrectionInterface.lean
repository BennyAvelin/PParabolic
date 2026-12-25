/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.SmoothApproximationIndependence.PhysicalRegularizedClaims
public import PParabolic.Perron.Perron.EnvelopeOrderAndFiniteness
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.ScalarPenaltyProperties
import PParabolic.Equation.Operator.Euler.Equation
import PParabolic.Analysis.TestFunctions.SmoothTest
import PParabolic.Equation.Weak.Basic.Definitions
public import PParabolic.Equation.Weak.RawOpen
import PParabolic.Equation.Weak.OpenDomain
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Argument
end Wiener.Resolutivity.Argument

@[expose] public section
noncomputable section
open Wiener Wiener.Resolutivity.Obstacle MeasureTheory Filter Set
open scoped ENNReal Topology
namespace Wiener.Resolutivity.Obstacle


end Wiener.Resolutivity.Obstacle

namespace Wiener.Resolutivity.Argument

attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology

local instance _root_.PParabolic.Perron.Internal.Resolutivity.Argument.sourceEnergyModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)

-- Elaborate the generated SizeOf instance separately from the structure.
set_option genSizeOf false in
/-- Smooth nonpositive obstacles on the fixed source cylinder. -/
structure _root_.PParabolic.Perron.Internal.Resolutivity.Argument.SourceObstacle {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) where
  val : PParabolic.Space n × ℝ → ℝ
  smooth : ContDiff ℝ (⊤ : ℕ∞) val
  compact : HasCompactSupport val
  support : tsupport val ⊆ d.Q
  nonpos : ∀ z ∈ d.Q, val z ≤ 0

deriving instance SizeOf for PParabolic.Perron.Internal.Resolutivity.Argument.SourceObstacle

/-- The source q ranges over all nonpositive L-infinity equivalence classes. -/
abbrev _root_.PParabolic.Perron.Internal.Resolutivity.Argument.SourceForce {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :=
  {q : Lp ℝ ⊤ (volume.restrict d.Q) // ∀ᵐ z ∂(volume.restrict d.Q), q z ≤ 0}

def _root_.PParabolic.Perron.Internal.Resolutivity.Argument.withObstacleAndForce {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (q : PParabolic.Perron.Internal.Resolutivity.Argument.SourceForce d) (ψ : PParabolic.Perron.Internal.Resolutivity.Argument.SourceObstacle d) : PParabolic.ShiftedObstacleData n p :=
  { d with
    psiExtension := ψ.val
    psiExtension_smooth := ψ.smooth
    psiExtension_compact := ψ.compact
    psiExtension_support := ψ.support
    psi_nonpos := ψ.nonpos
    q := q.val
    q_nonpos := q.property }

set_option genSizeOf false in
/-- The zero-trace energy element, its continuous L2 path, and its joint
product maps. -/
structure _root_.PParabolic.Perron.Internal.Resolutivity.Argument.SourceEnergy {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) where
  maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d
  value : d.X
  path : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolPathType d

deriving instance SizeOf for PParabolic.Perron.Internal.Resolutivity.Argument.SourceEnergy

def _root_.PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue {n : ℕ} {p : PParabolic.Exponent} {d : PParabolic.ShiftedObstacleData n p}
    (u : PParabolic.Perron.Internal.Resolutivity.Argument.SourceEnergy d) : Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := u.maps.P u.value

def _root_.PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient {n : ℕ} {p : PParabolic.Exponent} {d : PParabolic.ShiftedObstacleData n p}
    (u : PParabolic.Perron.Internal.Resolutivity.Argument.SourceEnergy d) : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := u.maps.G u.value

/-- The statement that the source paths converge uniformly in the `H` norm on the closed interval. -/
def _root_.PParabolic.Perron.Internal.Resolutivity.Argument.uniformPathConvergence {n : ℕ} {p : PParabolic.Exponent} {d : PParabolic.ShiftedObstacleData n p}
    (u : ℕ → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolPathType d) (v : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolPathType d) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, ‖u k t - v t‖ < ε

/-- The statement that the jointly measurable value and gradient maps satisfy the section identities. -/
def _root_.PParabolic.Perron.Internal.Resolutivity.Argument.sourceSections {n : ℕ} {p : PParabolic.Exponent} {d : PParabolic.ShiftedObstacleData n p}
    (u : PParabolic.Perron.Internal.Resolutivity.Argument.SourceEnergy d) : Prop :=
  Nonempty (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMapSections d u.maps)

/-- The statement that the path agrees with the source energy value and has zero initial trace. -/
def _root_.PParabolic.Perron.Internal.Resolutivity.Argument.sourcePathIdentity {n : ℕ} {p : PParabolic.Exponent} {d : PParabolic.ShiftedObstacleData n p}
    (u : PParabolic.Perron.Internal.Resolutivity.Argument.SourceEnergy d) : Prop :=
  Nonempty (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolPathAgreement d u.value u.path) ∧
    u.path (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) = 0

set_option genSizeOf false in
/-- One joint source value-gradient representation, with no path assumed. -/
structure _root_.PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) where
  maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d
  value : d.X

deriving instance SizeOf for PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner

def _root_.PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue {n : ℕ} {p : PParabolic.Exponent} {d : PParabolic.ShiftedObstacleData n p}
    (u : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) : Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := u.maps.P u.value

def _root_.PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient {n : ℕ} {p : PParabolic.Exponent} {d : PParabolic.ShiftedObstacleData n p}
    (u : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
  u.maps.G u.value

/-- A single obstacle family, indexed by all three original source data. -/
abbrev _root_.PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :=
  PParabolic.Perron.Internal.Resolutivity.Argument.SourceForce d → PParabolic.Perron.Internal.Resolutivity.Argument.SourceObstacle d → Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) →
    PParabolic.Perron.Internal.Resolutivity.Argument.SourceEnergy d

/-- Literal geometry of the given source cylinder; no source object is selected. -/
def _root_.PParabolic.Perron.Internal.Resolutivity.Argument.sourceGeometryOfData {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n :=
  ⟨d.dimension_pos, d.center, d.radius, d.radius_pos, d.T, d.T_pos⟩

/-- The same force and obstacle at that literal geometry. -/
def _root_.PParabolic.Perron.Internal.Resolutivity.Argument.sourceDatumOfData {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum (PParabolic.Perron.Internal.Resolutivity.Argument.sourceGeometryOfData d) :=
  ⟨d.q, d.q_nonpos, d.psiExtension, d.psiExtension_smooth,
    d.psiExtension_compact, d.psiExtension_support, d.psi_nonpos⟩

/-- The obstacle family has the same force, obstacle, value, joint gradient, and path
as the given physical correction family. -/
def _root_.PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d :=
  fun q ψ a =>
    let d' := PParabolic.Perron.Internal.Resolutivity.Argument.withObstacleAndForce d q ψ
    let g := PParabolic.Perron.Internal.Resolutivity.Argument.sourceGeometryOfData d'
    let data := PParabolic.Perron.Internal.Resolutivity.Argument.sourceDatumOfData d'
    let u := F.limit g data a
    ⟨⟨F.valueMap g, u.G⟩, u.u, u.U⟩

/-- The finite positive correction and its physical joint gradient. -/
def _root_.PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue {n : ℕ} {p : PParabolic.Exponent} {d : PParabolic.ShiftedObstacleData n p}
    (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d) (minusH : PParabolic.Perron.Internal.Resolutivity.Argument.SourceForce d)
    (ψ : ℕ → PParabolic.Perron.Internal.Resolutivity.Argument.SourceObstacle d) (gradF : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (j : ℕ) : Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
  -PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (W minusH (ψ j) (-gradF))

def _root_.PParabolic.Perron.Internal.Resolutivity.Argument.positiveGradient {n : ℕ} {p : PParabolic.Exponent} {d : PParabolic.ShiftedObstacleData n p}
    (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d) (minusH : PParabolic.Perron.Internal.Resolutivity.Argument.SourceForce d)
    (ψ : ℕ → PParabolic.Perron.Internal.Resolutivity.Argument.SourceObstacle d) (gradF : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (j : ℕ) : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
  -PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (W minusH (ψ j) (-gradF))

def _root_.PParabolic.Perron.Internal.Resolutivity.Argument.backgroundSequence {n : ℕ} {p : PParabolic.Exponent} {d : PParabolic.ShiftedObstacleData n p}
    (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d) (minusH : PParabolic.Perron.Internal.Resolutivity.Argument.SourceForce d)
    (ψ : ℕ → PParabolic.Perron.Internal.Resolutivity.Argument.SourceObstacle d) (gradF : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (j : ℕ) : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
  gradF + PParabolic.Perron.Internal.Resolutivity.Argument.positiveGradient W minusH ψ gradF j

def _root_.PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit {n : ℕ} {p : PParabolic.Exponent} {d : PParabolic.ShiftedObstacleData n p}
    (gradF : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (H : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
  gradF + PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient H

/-- Both negative corrections use the same q and the same obstacle ψ m. -/
private def negativePair {n : ℕ} {p : PParabolic.Exponent} {d : PParabolic.ShiftedObstacleData n p}
    (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d) (q : PParabolic.Perron.Internal.Resolutivity.Argument.SourceForce d) (ψ : ℕ → PParabolic.Perron.Internal.Resolutivity.Argument.SourceObstacle d)
    (aj : ℕ → Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (a : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (j m : ℕ) :
      PParabolic.Perron.Internal.Resolutivity.Argument.SourceEnergy d × PParabolic.Perron.Internal.Resolutivity.Argument.SourceEnergy d :=
  (W q (ψ m) (aj j), W q (ψ m) a)

/-- The common finite-q norm appearing in the source. -/
def _root_.PParabolic.Perron.Internal.Resolutivity.Argument.sourceForceNorm {n : ℕ} {p : PParabolic.Exponent} {d : PParabolic.ShiftedObstacleData n p}
    (q : PParabolic.Perron.Internal.Resolutivity.Argument.SourceForce d) : ℝ := ‖q.val‖

def _root_.PParabolic.Perron.Internal.Resolutivity.Argument.sourceGradientNorm {n : ℕ} {p : PParabolic.Exponent} {d : PParabolic.ShiftedObstacleData n p}
    (u : PParabolic.Perron.Internal.Resolutivity.Argument.SourceEnergy d) : ℝ := ‖PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u‖

/-- The pointwise increment error using the joint gradient maps. -/
def _root_.PParabolic.Perron.Internal.Resolutivity.Argument.sourceFluxError {n : ℕ} {p : PParabolic.Exponent} {d : PParabolic.ShiftedObstacleData n p}
    (a b : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (u : PParabolic.Perron.Internal.Resolutivity.Argument.SourceEnergy d) (z : PParabolic.Space n × ℝ) : PParabolic.HilbertVec n :=
  PParabolic.Equation.pFlux p (a z + PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u z) - PParabolic.Equation.pFlux p (a z) -
    PParabolic.Equation.pFlux p (b z + PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u z) + PParabolic.Equation.pFlux p (b z)

/-- The norm of the actual source increment error, in L^(p'). -/
def _root_.PParabolic.Perron.Internal.Resolutivity.Argument.sourceFluxErrorNorm {n : ℕ} {p : PParabolic.Exponent} {d : PParabolic.ShiftedObstacleData n p}
    (a b : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (u : PParabolic.Perron.Internal.Resolutivity.Argument.SourceEnergy d)
    (_finite : MemLp (PParabolic.Perron.Internal.Resolutivity.Argument.sourceFluxError a b u) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) : ℝ :=
  (eLpNorm (PParabolic.Perron.Internal.Resolutivity.Argument.sourceFluxError a b u) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal

def _root_.PParabolic.Perron.Internal.Resolutivity.Argument.sourceEquationIntegrand {n : ℕ} {p : PParabolic.Exponent} {d : PParabolic.ShiftedObstacleData n p}
    (q : PParabolic.Perron.Internal.Resolutivity.Argument.SourceForce d) (a : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (u : PParabolic.Perron.Internal.Resolutivity.Argument.SourceEnergy d) (φ : PParabolic.Space n × ℝ → ℝ) (z : PParabolic.Space n × ℝ) : ℝ :=
  -(PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue u z) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z +
    inner ℝ (PParabolic.Equation.pFlux p (a z + PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u z) - PParabolic.Equation.pFlux p (a z))
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z) - q.val z * φ z

/-- The statement that this fixed family satisfies the barriers, zero-trace conditions, and energy bound. -/
def _root_.PParabolic.Perron.Internal.Resolutivity.Argument.obstacleBounds {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d) (Cen : ℝ) : Prop :=
  ∀ (q : PParabolic.Perron.Internal.Resolutivity.Argument.SourceForce d) (ψ : PParabolic.Perron.Internal.Resolutivity.Argument.SourceObstacle d)
    (a : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)),
    let u := W q ψ a
    PParabolic.Perron.Internal.Resolutivity.Argument.sourceSections u ∧ PParabolic.Perron.Internal.Resolutivity.Argument.sourcePathIdentity u ∧
    (∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      ψ.val z ≤ PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue u z ∧ PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue u z ≤ 0 ∧
      -(z.2 * PParabolic.Perron.Internal.Resolutivity.Argument.sourceForceNorm q) ≤ PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue u z) ∧
    (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T,
      ‖u.path t‖ ^ 2 + Real.rpow (PParabolic.Perron.Internal.Resolutivity.Argument.sourceGradientNorm u) p.val ≤
        Cen * (Real.rpow ‖a‖ p.val + d.T * (PParabolic.Perron.Internal.Resolutivity.Argument.sourceForceNorm q)^2 *
          (volume d.Q).toReal)) ∧
    (2 < p.val → ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T,
      ‖u.path t‖ ^ 2 + Real.rpow (PParabolic.Perron.Internal.Resolutivity.Argument.sourceGradientNorm u) p.val ≤
        Cen * (d.T * (PParabolic.Perron.Internal.Resolutivity.Argument.sourceForceNorm q)^2 * (volume d.Q).toReal))

/-- The statement that the obstacles are ordered for the same force, background, and family. -/
def _root_.PParabolic.Perron.Internal.Resolutivity.Argument.obstacleMonotonicity {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d) : Prop :=
  ∀ (q : PParabolic.Perron.Internal.Resolutivity.Argument.SourceForce d) (ψ₁ ψ₂ : PParabolic.Perron.Internal.Resolutivity.Argument.SourceObstacle d)
    (a : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)),
    (∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, ψ₁.val z ≤ ψ₂.val z) →
    ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (W q ψ₁ a) z ≤ PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (W q ψ₂ a) z

/-- The statement that the distributional inequality and equation hold on the inactive plateau. -/
def _root_.PParabolic.Perron.Internal.Resolutivity.Argument.obstacleEquations {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d) : Prop :=
  ∀ (q : PParabolic.Perron.Internal.Resolutivity.Argument.SourceForce d) (ψ : PParabolic.Perron.Internal.Resolutivity.Argument.SourceObstacle d)
    (a : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)),
    (∀ φ : PParabolic.Analysis.smoothTestSubmodule d.Q, (∀ z, 0 ≤ φ.val z) →
      Integrable (PParabolic.Perron.Internal.Resolutivity.Argument.sourceEquationIntegrand q a (W q ψ a) φ.val)
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
      0 ≤ ∫ z, PParabolic.Perron.Internal.Resolutivity.Argument.sourceEquationIntegrand q a (W q ψ a) φ.val z
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
    (∀ O : Set (PParabolic.Space n × ℝ), IsOpen O → O ⊆ d.Q → ∀ M : ℝ,
      d.T * PParabolic.Perron.Internal.Resolutivity.Argument.sourceForceNorm q < M → (∀ z ∈ O, ψ.val z = -M) →
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule O,
        Integrable (PParabolic.Perron.Internal.Resolutivity.Argument.sourceEquationIntegrand q a (W q ψ a) φ.val)
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
        (∫ z, PParabolic.Perron.Internal.Resolutivity.Argument.sourceEquationIntegrand q a (W q ψ a) φ.val z
          ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) = 0)

/-- The statement that the stability inequalities hold with the quantifiers in the stated order. -/
def _root_.PParabolic.Perron.Internal.Resolutivity.Argument.obstacleStability {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d) (Cst : ℝ) : Prop :=
  (p.val ≤ 2 → ∀ K B : ℝ, 0 ≤ K → 0 ≤ B →
    ∃ C : ℝ, 0 < C ∧ ∀ (q : PParabolic.Perron.Internal.Resolutivity.Argument.SourceForce d) (ψ : PParabolic.Perron.Internal.Resolutivity.Argument.SourceObstacle d)
      (a b : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)),
      PParabolic.Perron.Internal.Resolutivity.Argument.sourceForceNorm q ≤ K → ‖a‖ + ‖b‖ ≤ B →
      ∃ herr : MemLp (PParabolic.Perron.Internal.Resolutivity.Argument.sourceFluxError a b (W q ψ b)) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
      ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T,
        ‖(W q ψ a).path t - (W q ψ b).path t‖ ^ 2 +
          ‖PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (W q ψ a) - PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (W q ψ b)‖ ^ 2 ≤
            C * (PParabolic.Perron.Internal.Resolutivity.Argument.sourceFluxErrorNorm a b (W q ψ b) herr) ^ 2) ∧
  (2 < p.val → ∀ (q : PParabolic.Perron.Internal.Resolutivity.Argument.SourceForce d) (ψ : PParabolic.Perron.Internal.Resolutivity.Argument.SourceObstacle d)
    (a b : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)),
    ∃ herr : MemLp (PParabolic.Perron.Internal.Resolutivity.Argument.sourceFluxError a b (W q ψ b)) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T,
      ‖(W q ψ a).path t - (W q ψ b).path t‖ ^ 2 +
        Real.rpow (‖PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (W q ψ a) -
          PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (W q ψ b)‖) p.val ≤
        Cst * Real.rpow (PParabolic.Perron.Internal.Resolutivity.Argument.sourceFluxErrorNorm a b (W q ψ b) herr) p.conjugate)



/-- The statement that the cutoff-family conditions hold at the given witnesses. -/
def _root_.PParabolic.Perron.Internal.Resolutivity.Argument.cutoffFamilyBody {n : ℕ} (Θ Q : Set (PParabolic.Space n × ℝ))
    (K : ℕ → Set (PParabolic.Space n × ℝ))
    (η ρ : ℕ → PParabolic.Space n × ℝ → ℝ) : Prop :=
  (∀ j, IsCompact (K j) ∧ K j ⊆ Θ) ∧ Monotone K ∧
  (∀ E, IsCompact E → E ⊆ Θ → ∃ j, E ⊆ interior (K j)) ∧
  (∀ j, ContDiff ℝ (⊤ : ℕ∞) (η j) ∧ HasCompactSupport (η j) ∧
    tsupport (η j) ⊆ Θ ∧ (∀ z, η j z ∈ Icc 0 1) ∧
    ∀ᶠ z in 𝓝ˢ (K j), η j z = 1) ∧
  (∀ j, ρ j = (fun z => 1 - ∏ i ∈ Finset.range j, (1 - η i z)) ∧
    ContDiff ℝ (⊤ : ℕ∞) (ρ j) ∧ HasCompactSupport (ρ j) ∧
    tsupport (ρ j) ⊆ Θ ∧ (∀ z, ρ j z ∈ Icc 0 1)) ∧
  Monotone ρ ∧
  (∀ E, IsCompact E → E ⊆ Θ → ∃ j, ∀ᶠ z in 𝓝ˢ E,
    ∀ m, j ≤ m → ρ m z = 1) ∧
  (∀ j, tsupport (ρ j) ⊆ Q)


/-- Value and gradient section identities for a source limit. -/
def _root_.PParabolic.Perron.Internal.Resolutivity.Argument.bochnerSections {n : ℕ} {p : PParabolic.Exponent} {d : PParabolic.ShiftedObstacleData n p}
    (u : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) : Prop := Nonempty (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMapSections d u.maps)

/-- The statement that the positive-limit conditions hold for the fixed finite correction family. -/
def _root_.PParabolic.Perron.Internal.Resolutivity.Argument.positiveLimitBody {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d) (minusH : PParabolic.Perron.Internal.Resolutivity.Argument.SourceForce d)
    (ψ : ℕ → PParabolic.Perron.Internal.Resolutivity.Argument.SourceObstacle d) (gradF : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (h M : ℝ) (ρ : ℕ → PParabolic.Space n × ℝ → ℝ) (H : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) : Prop :=
  PParabolic.Perron.Internal.Resolutivity.Argument.bochnerSections H ∧
  (∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
    (∀ j, 0 ≤ PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue W minusH ψ gradF j z ∧
      PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue W minusH ψ gradF j z ≤ M * ρ j z ∧
      PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue W minusH ψ gradF j z ≤ h * z.2) ∧
    Monotone (fun j => PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue W minusH ψ gradF j z) ∧
    Tendsto (fun j => PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue W minusH ψ gradF j z) atTop
      (𝓝 (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue H z)) ∧
    0 ≤ PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue H z ∧ PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue H z ≤ h * z.2) ∧
  (∀ r : ℝ≥0∞, 1 ≤ r → r ≠ ∞ →
    MemLp (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue H) r (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
    ∀ j, MemLp (PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue W minusH ψ gradF j) r (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) ∧
  (∀ r : ℝ≥0∞, 1 ≤ r → r ≠ ∞ →
    Tendsto (fun j => eLpNorm
      (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue W minusH ψ gradF j z - PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue H z)
      r (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) atTop (𝓝 0)) ∧
  (∃ B : ℝ, 0 ≤ B ∧ ‖PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient H‖ ≤ B ∧ ∀ j,
    ‖PParabolic.Perron.Internal.Resolutivity.Argument.positiveGradient W minusH ψ gradF j‖ ≤ B)


/-- The statement that the same source family converges pointwise and has uniform norm bounds
for the given gradients and cutoffs. -/
def _root_.PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundBody {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d) (minusH : PParabolic.Perron.Internal.Resolutivity.Argument.SourceForce d)
    (ψ : ℕ → PParabolic.Perron.Internal.Resolutivity.Argument.SourceObstacle d) (gradF : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (H : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) : Prop :=
  (∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
    Tendsto (fun j => PParabolic.Perron.Internal.Resolutivity.Argument.backgroundSequence W minusH ψ gradF j z) atTop
      (𝓝 (PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit gradF H z))) ∧
  ∃ B : ℝ, 0 ≤ B ∧ ∀ j, ‖PParabolic.Perron.Internal.Resolutivity.Argument.backgroundSequence W minusH ψ gradF j‖ ≤ B


/-- L²(Q) value difference of the two actual source corrections. -/
def _root_.PParabolic.Perron.Internal.Resolutivity.Argument.sourcePairValueL2 {n : ℕ} {p : PParabolic.Exponent} {d : PParabolic.ShiftedObstacleData n p}
    (u v : PParabolic.Perron.Internal.Resolutivity.Argument.SourceEnergy d)
    (_finite : MemLp (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue u z - PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue v z)
      2 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) : ℝ :=
  (eLpNorm (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue u z - PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue v z)
    2 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal


/-- The statement that the fixed negative corrections converge to their limits and satisfy the
stated bounds. -/
def _root_.PParabolic.Perron.Internal.Resolutivity.Argument.negativeLimitBody {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d) (q : PParabolic.Perron.Internal.Resolutivity.Argument.SourceForce d) (ψ : ℕ → PParabolic.Perron.Internal.Resolutivity.Argument.SourceObstacle d)
    (aj : ℕ → Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (a : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (wt : ℕ → PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (w : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) : Prop :=
  (∀ j, PParabolic.Perron.Internal.Resolutivity.Argument.bochnerSections (wt j)) ∧ PParabolic.Perron.Internal.Resolutivity.Argument.bochnerSections w ∧
  (∀ r : ℝ≥0∞, 1 ≤ r → r ≠ ∞ →
    (∀ j m, MemLp (PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (W q (ψ m) (aj j))) r (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) ∧
    (∀ m, MemLp (PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (W q (ψ m) a)) r (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) ∧
    (∀ j, MemLp (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue (wt j)) r (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) ∧
    MemLp (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue w) r (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) ∧
  (∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
    (∀ j, Antitone (fun m => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (W q (ψ m) (aj j)) z) ∧
      Tendsto (fun m => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (W q (ψ m) (aj j)) z) atTop
        (𝓝 (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue (wt j) z))) ∧
    Antitone (fun m => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (W q (ψ m) a) z) ∧
    Tendsto (fun m => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (W q (ψ m) a) z) atTop
      (𝓝 (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue w z))) ∧
  (∀ r : ℝ≥0∞, 1 ≤ r → r ≠ ∞ →
    (∀ j, Tendsto (fun m => eLpNorm
      (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (W q (ψ m) (aj j)) z - PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue (wt j) z)
      r (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) atTop (𝓝 0)) ∧
    Tendsto (fun m => eLpNorm
      (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (W q (ψ m) a) z - PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue w z)
      r (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) atTop (𝓝 0))


/-- The fixed F and its actual distributional derivatives on the source Q. -/
structure _root_.PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) where
  F : PParabolic.Space n × ℝ → ℝ
  timeDerivative : PParabolic.Space n × ℝ → ℝ
  gradient : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
  residual : PParabolic.Space n × ℝ → ℝ

/-- The statement that the fixed datum and its identified gradient satisfy the source admissibility conditions. -/
def _root_.PParabolic.Perron.Internal.Resolutivity.Argument.boundarySourceAdmissible {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d) : Prop :=
  ContinuousOn D.F (closure d.Q) ∧
  MemLp D.F ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
  MemLp D.timeDerivative ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
  MemLp (D.gradient : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
  MemLp D.residual ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
  (∀ φ : PParabolic.Analysis.smoothTestSubmodule d.Q,
    (∫ z, D.F z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
      -(∫ z, D.timeDerivative z * φ.val z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) ∧
  (∀ (i : Fin n) (φ : PParabolic.Analysis.smoothTestSubmodule d.Q),
    (∫ z, D.F z * fderiv ℝ φ.val z (PParabolic.FunctionSpaces.Internal.basisVec i, 0) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
      -(∫ z, D.gradient z i * φ.val z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) ∧
  (∀ φ : PParabolic.Analysis.smoothTestSubmodule d.Q,
    (∫ z, D.residual z * φ.val z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
      (∫ z, -D.F z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
        inner ℝ (PParabolic.Equation.pFlux p (D.gradient z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))

/-- The boundary restriction of F; its continuity is at the full boundary. -/
def _root_.PParabolic.Perron.Internal.Resolutivity.Argument.sourceBoundaryDatum {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (Θ : Set (PParabolic.Space n × ℝ)) (hΘQ : closure Θ ⊆ d.Q)
    (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d) (hD : PParabolic.Perron.Internal.Resolutivity.Argument.boundarySourceAdmissible d D) :
      C(frontier Θ, ℝ) :=
  ⟨fun ζ => D.F ζ.val,
    continuousOn_iff_continuous_domRestrict.mp
      (hD.1.mono (fun _ hz => subset_closure (hΘQ (frontier_subset_closure hz))))⟩

/-- The statement that the source positive corrections satisfy the local gradient estimate. -/
def _root_.PParabolic.Perron.Internal.Resolutivity.Argument.positiveLocalGradientBody {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (Θ : Set (PParabolic.Space n × ℝ)) (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d) (minusH : PParabolic.Perron.Internal.Resolutivity.Argument.SourceForce d)
    (ψ : ℕ → PParabolic.Perron.Internal.Resolutivity.Argument.SourceObstacle d) (gradF : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (H : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) : Prop :=
  ∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ Θ →
    Tendsto (fun j => eLpNorm
      (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.positiveGradient W minusH ψ gradF j z - PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient H z)
      p.q (volume.restrict K)) atTop (𝓝 0)



/-- The source choices fixed once after the datum and before the corrections. -/
structure _root_.PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) where
  h : ℝ
  M : ℝ
  q : PParabolic.Perron.Internal.Resolutivity.Argument.SourceForce d
  minusH : PParabolic.Perron.Internal.Resolutivity.Argument.SourceForce d
  K : ℕ → Set (PParabolic.Space n × ℝ)
  η : ℕ → PParabolic.Space n × ℝ → ℝ
  ρ : ℕ → PParabolic.Space n × ℝ → ℝ
  ψ : ℕ → PParabolic.Perron.Internal.Resolutivity.Argument.SourceObstacle d

/-- The statement that the source choices satisfy the conditions for the given physical correction family and cutoff family. -/
def _root_.PParabolic.Perron.Internal.Resolutivity.Argument.initialCorrectionChoicesBody {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (Θ : Set (PParabolic.Space n × ℝ)) (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d)
    (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d) : Prop :=
  c.h = 1 + (eLpNorm D.residual ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal ∧
  0 < c.h ∧
  (∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
    c.q.val z = -D.residual z - c.h ∧ c.q.val z ≤ -1 ∧ c.minusH.val z = -c.h) ∧
  1 + d.T * max c.h (PParabolic.Perron.Internal.Resolutivity.Argument.sourceForceNorm c.q) < c.M ∧
  PParabolic.Perron.Internal.Resolutivity.Argument.cutoffFamilyBody Θ d.Q c.K c.η c.ρ ∧
  ∀ j z, (c.ψ j).val z = -c.M * c.ρ j z


/-- The statement that each finite `H_j` satisfies the distributional supersolution inequality. -/
def _root_.PParabolic.Perron.Internal.Resolutivity.Argument.positiveReactionBody {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d) (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d)
    (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d) : Prop :=
  ∀ j (φ : PParabolic.Analysis.smoothTestSubmodule d.Q), (∀ z, 0 ≤ φ.val z) →
    Integrable (fun z => -PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue W c.minusH c.ψ D.gradient j z *
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
      inner ℝ (PParabolic.Equation.pFlux p (D.gradient z + PParabolic.Perron.Internal.Resolutivity.Argument.positiveGradient W c.minusH c.ψ D.gradient j z) -
        PParabolic.Equation.pFlux p (D.gradient z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z))
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
    (∫ z, -PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue W c.minusH c.ψ D.gradient j z *
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
      inner ℝ (PParabolic.Equation.pFlux p (D.gradient z + PParabolic.Perron.Internal.Resolutivity.Argument.positiveGradient W c.minusH c.ψ D.gradient j z) -
        PParabolic.Equation.pFlux p (D.gradient z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≤
      ∫ z, c.h * φ.val z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d

/-- The source reaction family acts on the actual smooth tests of Q. -/
abbrev _root_.PParabolic.Perron.Internal.Resolutivity.Argument.SourceReactionFamily {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :=
  ℕ → (PParabolic.Analysis.smoothTestSubmodule d.Q →ₗ[ℝ] ℝ)

/-- The statement that each `ν_j` is a positive linear distribution satisfying the displayed equation. -/
def _root_.PParabolic.Perron.Internal.Resolutivity.Argument.positiveReactionFunctionalBody {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d) (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d)
    (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d) (ν : PParabolic.Perron.Internal.Resolutivity.Argument.SourceReactionFamily d) : Prop :=
    (∀ j (φ : PParabolic.Analysis.smoothTestSubmodule d.Q), (∀ z, 0 ≤ φ.val z) → 0 ≤ ν j φ) ∧
    ∀ j (φ : PParabolic.Analysis.smoothTestSubmodule d.Q),
      Integrable (fun z => -PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue W c.minusH c.ψ D.gradient j z *
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
        inner ℝ (PParabolic.Equation.pFlux p (D.gradient z + PParabolic.Perron.Internal.Resolutivity.Argument.positiveGradient W c.minusH c.ψ D.gradient j z) -
          PParabolic.Equation.pFlux p (D.gradient z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z))
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
      (∫ z, -PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue W c.minusH c.ψ D.gradient j z *
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
        inner ℝ (PParabolic.Equation.pFlux p (D.gradient z + PParabolic.Perron.Internal.Resolutivity.Argument.positiveGradient W c.minusH c.ψ D.gradient j z) -
          PParabolic.Equation.pFlux p (D.gradient z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)
          ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
        (∫ z, c.h * φ.val z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) - ν j φ

/-- The statement that the positive limit satisfies the shifted equation. -/
def _root_.PParabolic.Perron.Internal.Resolutivity.Argument.positiveLimitEquationBody {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (Θ : Set (PParabolic.Space n × ℝ)) (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d) (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d)
    (H : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) : Prop :=
  PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Θ (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue H) (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient H) ∧
  ∀ φ : PParabolic.Analysis.smoothTestSubmodule Θ,
    Integrable (fun z => -PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue H z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
      inner ℝ (PParabolic.Equation.pFlux p (D.gradient z + PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient H z) - PParabolic.Equation.pFlux p (D.gradient z))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) (volume.restrict Θ) ∧
    (∫ z in Θ, -PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue H z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
      inner ℝ (PParabolic.Equation.pFlux p (D.gradient z + PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient H z) - PParabolic.Equation.pFlux p (D.gradient z))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) = ∫ z in Θ, c.h * φ.val z

/-- The statement that each finite source correction solves the inactive-plateau equation
on every compact subcylinder once its own fixed cutoff reaches one. -/
def _root_.PParabolic.Perron.Internal.Resolutivity.Argument.positiveFinitePlateauBody {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (Θ : Set (PParabolic.Space n × ℝ)) (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d) (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d)
    (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d) : Prop :=
  ∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ Θ →
    ∃ N : ℕ, ∀ j, N ≤ j → ∀ φ : PParabolic.Analysis.smoothTestSubmodule Θ, tsupport φ.val ⊆ K →
      Integrable (fun z => -PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue W c.minusH c.ψ D.gradient j z *
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
        inner ℝ (PParabolic.Equation.pFlux p (D.gradient z + PParabolic.Perron.Internal.Resolutivity.Argument.positiveGradient W c.minusH c.ψ D.gradient j z) -
          PParabolic.Equation.pFlux p (D.gradient z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z))
          (volume.restrict Θ) ∧
      (∫ z in Θ, -PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue W c.minusH c.ψ D.gradient j z *
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
        inner ℝ (PParabolic.Equation.pFlux p (D.gradient z + PParabolic.Perron.Internal.Resolutivity.Argument.positiveGradient W c.minusH c.ψ D.gradient j z) -
          PParabolic.Equation.pFlux p (D.gradient z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) =
        ∫ z in Θ, c.h * φ.val z

/-- The statement that the given source family and witnesses satisfy the full positive construction conditions. -/
def _root_.PParabolic.Perron.Internal.Resolutivity.Argument.positiveSourceBody {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (Θ : Set (PParabolic.Space n × ℝ)) (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d)
    (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d) (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d)
    (H : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ns : ℕ → ℕ) (ν : PParabolic.Perron.Internal.Resolutivity.Argument.SourceReactionFamily d) : Prop :=
  StrictMono ns ∧
      (∀ j, PParabolic.Perron.Internal.Resolutivity.Argument.sourceSections (W c.minusH (c.ψ j) (-D.gradient)) ∧
        PParabolic.Perron.Internal.Resolutivity.Argument.sourcePathIdentity (W c.minusH (c.ψ j) (-D.gradient)) ∧
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p d.Q
          (PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue W c.minusH c.ψ D.gradient j)
          (PParabolic.Perron.Internal.Resolutivity.Argument.positiveGradient W c.minusH c.ψ D.gradient j)) ∧
      PParabolic.Perron.Internal.Resolutivity.Argument.positiveLimitBody d W c.minusH c.ψ D.gradient c.h c.M c.ρ H ∧
      PParabolic.Perron.Internal.Resolutivity.Argument.positiveReactionBody d D c W ∧ PParabolic.Perron.Internal.Resolutivity.Argument.positiveReactionFunctionalBody d D c W ν ∧
      PParabolic.Perron.Internal.Resolutivity.Argument.positiveFinitePlateauBody d Θ D c W ∧
      PParabolic.Perron.Internal.Resolutivity.Argument.positiveLimitEquationBody d Θ D c H ∧
      PParabolic.Perron.Internal.Resolutivity.Argument.positiveLocalGradientBody d Θ W c.minusH c.ψ D.gradient H ∧
      (∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, z ∉ Θ → PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue H z = 0 ∧
        PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient H z = 0) ∧
      (∀ j, ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, z ∉ Θ →
        PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue W c.minusH c.ψ D.gradient j z = 0 ∧
        PParabolic.Perron.Internal.Resolutivity.Argument.positiveGradient W c.minusH c.ψ D.gradient j z = 0) ∧
        PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundBody d W c.minusH (fun j => c.ψ (ns j)) D.gradient H ∧
        Monotone (fun j => c.ρ (ns j)) ∧
        (∀ E, IsCompact E → E ⊆ Θ → ∃ j, ∀ᶠ z in 𝓝ˢ E,
          ∀ m, j ≤ m → c.ρ (ns m) z = 1)


/-- The positive-background sequence indexed by `j`. -/
def _root_.PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt {n : ℕ} {p : PParabolic.Exponent} {d : PParabolic.ShiftedObstacleData n p}
    (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d) (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d)
    (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d) (ns : ℕ → ℕ) (j : ℕ) :
      Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
  PParabolic.Perron.Internal.Resolutivity.Argument.backgroundSequence W c.minusH (fun i => c.ψ (ns i)) D.gradient j

/-- The exact pair of source negative obstacle solutions at indices j,m. -/
def _root_.PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt {n : ℕ} {p : PParabolic.Exponent} {d : PParabolic.ShiftedObstacleData n p}
    (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d) (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d)
    (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d) (H : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ns : ℕ → ℕ) (j m : ℕ) :
      PParabolic.Perron.Internal.Resolutivity.Argument.SourceEnergy d × PParabolic.Perron.Internal.Resolutivity.Argument.SourceEnergy d :=
  (W c.q (c.ψ (ns m)) (PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns j),
    W c.q (c.ψ (ns m)) (PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H))

/-- The shifted source equation on Θ, using the actual joint product gradient. -/
def _root_.PParabolic.Perron.Internal.Resolutivity.Argument.negativeLimitEquation {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (Θ : Set (PParabolic.Space n × ℝ)) (q : PParabolic.Perron.Internal.Resolutivity.Argument.SourceForce d)
    (a : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (u : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) : Prop :=
  PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Θ (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue u) (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient u) ∧
  ∀ φ : PParabolic.Analysis.smoothTestSubmodule Θ,
    Integrable (fun z => -PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue u z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
      inner ℝ (PParabolic.Equation.pFlux p (a z + PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient u z) - PParabolic.Equation.pFlux p (a z))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) (volume.restrict Θ) ∧
    Integrable (fun z => q.val z * φ.val z) (volume.restrict Θ) ∧
    (∫ z in Θ, -PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue u z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
      inner ℝ (PParabolic.Equation.pFlux p (a z + PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient u z) - PParabolic.Equation.pFlux p (a z))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) =
      ∫ z in Θ, q.val z * φ.val z

/-- The statement that every finite negative correction satisfies the inherited distributional
supersolution inequality for its source backgrounds. -/
def _root_.PParabolic.Perron.Internal.Resolutivity.Argument.negativeFiniteInequalityBody {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d) (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d)
    (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d) (H : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ns : ℕ → ℕ) : Prop :=
  ∀ j m (φ : PParabolic.Analysis.smoothTestSubmodule d.Q), (∀ z, 0 ≤ φ.val z) →
    let pair := PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m
    let aj := PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns j
    let a := PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H
    Integrable (PParabolic.Perron.Internal.Resolutivity.Argument.sourceEquationIntegrand c.q aj pair.1 φ.val) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
    Integrable (PParabolic.Perron.Internal.Resolutivity.Argument.sourceEquationIntegrand c.q a pair.2 φ.val) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
    0 ≤ ∫ z, PParabolic.Perron.Internal.Resolutivity.Argument.sourceEquationIntegrand c.q aj pair.1 φ.val z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d ∧
    0 ≤ ∫ z, PParabolic.Perron.Internal.Resolutivity.Argument.sourceEquationIntegrand c.q a pair.2 φ.val z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d

/-- The statement that the obstacle equation and stability estimates hold at each finite
negative solution on its own plateau. -/
def _root_.PParabolic.Perron.Internal.Resolutivity.Argument.negativeFinitePlateauBody {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (Θ : Set (PParabolic.Space n × ℝ)) (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d) (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d)
    (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d) (H : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ns : ℕ → ℕ) : Prop :=
  ∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ Θ →
    ∃ N : ℕ, ∀ m, N ≤ m → ∀ j (φ : PParabolic.Analysis.smoothTestSubmodule Θ), tsupport φ.val ⊆ K →
      let pair := PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m
      let aj := PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns j
      let a := PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H
      Integrable (PParabolic.Perron.Internal.Resolutivity.Argument.sourceEquationIntegrand c.q aj pair.1 φ.val) (volume.restrict Θ) ∧
      Integrable (PParabolic.Perron.Internal.Resolutivity.Argument.sourceEquationIntegrand c.q a pair.2 φ.val) (volume.restrict Θ) ∧
      (∫ z in Θ, PParabolic.Perron.Internal.Resolutivity.Argument.sourceEquationIntegrand c.q aj pair.1 φ.val z) = 0 ∧
      (∫ z in Θ, PParabolic.Perron.Internal.Resolutivity.Argument.sourceEquationIntegrand c.q a pair.2 φ.val z) = 0

/-- Conditions for the negative-source construction at the fixed positive family. -/
def _root_.PParabolic.Perron.Internal.Resolutivity.Argument.negativeSourceBody {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (Θ : Set (PParabolic.Space n × ℝ)) (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d)
    (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d) (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d)
    (H : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ns : ℕ → ℕ)
    (wt : ℕ → PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (w : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ms : ℕ → ℕ) : Prop :=
  StrictMono ms ∧
  (∀ j m, PParabolic.Perron.Internal.Resolutivity.Argument.sourceSections (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1 ∧
    PParabolic.Perron.Internal.Resolutivity.Argument.sourcePathIdentity (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1 ∧
    PParabolic.Perron.Internal.Resolutivity.Argument.sourceSections (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).2 ∧
    PParabolic.Perron.Internal.Resolutivity.Argument.sourcePathIdentity (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).2) ∧
  PParabolic.Perron.Internal.Resolutivity.Argument.negativeFiniteInequalityBody d D c W H ns ∧
  PParabolic.Perron.Internal.Resolutivity.Argument.negativeFinitePlateauBody d Θ D c W H ns ∧
  PParabolic.Perron.Internal.Resolutivity.Argument.negativeLimitBody d W c.q (fun m => c.ψ (ns m))
    (PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns) (PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H) wt w ∧
  (∀ j m, ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
    -c.M * c.ρ (ns m) z ≤ PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1 z ∧
    -c.M * c.ρ (ns m) z ≤ PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).2 z ∧
    -(d.T * PParabolic.Perron.Internal.Resolutivity.Argument.sourceForceNorm c.q) ≤ PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1 z ∧
    PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1 z ≤ 0 ∧
    -(d.T * PParabolic.Perron.Internal.Resolutivity.Argument.sourceForceNorm c.q) ≤ PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).2 z ∧
    PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).2 z ≤ 0) ∧
  (∀ j, ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
    -(d.T * PParabolic.Perron.Internal.Resolutivity.Argument.sourceForceNorm c.q) ≤ PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue (wt j) z ∧ PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue (wt j) z ≤ 0) ∧
  (∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
    -(d.T * PParabolic.Perron.Internal.Resolutivity.Argument.sourceForceNorm c.q) ≤ PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue w z ∧ PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue w z ≤ 0) ∧
  (∃ B : ℝ, 0 ≤ B ∧
    (∀ j m, ‖PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1‖ ≤ B ∧
      ‖PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).2‖ ≤ B) ∧
    (∀ j, ‖PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient (wt j)‖ ≤ B) ∧ ‖PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient w‖ ≤ B) ∧
  (∀ m, Tendsto (fun j => eLpNorm
      (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1 z -
        PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).2 z)
      2 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) atTop (𝓝 0)) ∧
  (∀ j, PParabolic.Perron.Internal.Resolutivity.Argument.negativeLimitEquation d Θ c.q (PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns j) (wt j)) ∧
  PParabolic.Perron.Internal.Resolutivity.Argument.negativeLimitEquation d Θ c.q (PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H) w ∧
  (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ Θ →
    Tendsto (fun m => eLpNorm
      (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2 z - PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient w z)
      p.q (volume.restrict K)) atTop (𝓝 0) ∧
    ∀ j, Tendsto (fun m => eLpNorm
      (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1 z - PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient (wt j) z)
      p.q (volume.restrict K)) atTop (𝓝 0)) ∧
  (∀ j, ∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)),
    Tendsto (fun m => L (PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1))
      atTop (𝓝 (L (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient (wt j))))) ∧
  (∀ j, ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, z ∉ Θ → PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue (wt j) z = 0) ∧
  (∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, z ∉ Θ → PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue w z = 0 ∧
    PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient w z = 0) ∧
  (∀ m, ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, z ∉ Θ →
    PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2 z = 0) ∧
  (∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
    Tendsto (fun m => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 (ms m)).2 z)
      atTop (𝓝 (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient w z)))


/-- Increment error with the source limit gradient rather than a finite solution. -/
def _root_.PParabolic.Perron.Internal.Resolutivity.Argument.limitFluxError {n : ℕ} {p : PParabolic.Exponent} {d : PParabolic.ShiftedObstacleData n p}
    (a b : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (u : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (z : PParabolic.Space n × ℝ) : PParabolic.HilbertVec n :=
  PParabolic.Equation.pFlux p (a z + PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient u z) - PParabolic.Equation.pFlux p (a z) -
    PParabolic.Equation.pFlux p (b z + PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient u z) + PParabolic.Equation.pFlux p (b z)

def _root_.PParabolic.Perron.Internal.Resolutivity.Argument.limitFluxErrorNorm {n : ℕ} {p : PParabolic.Exponent} {d : PParabolic.ShiftedObstacleData n p}
    (a b : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (u : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d)
    (_finite : MemLp (PParabolic.Perron.Internal.Resolutivity.Argument.limitFluxError a b u) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) : ℝ :=
  (eLpNorm (PParabolic.Perron.Internal.Resolutivity.Argument.limitFluxError a b u) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal

def _root_.PParabolic.Perron.Internal.Resolutivity.Argument.bochnerPairValueL2 {n : ℕ} {p : PParabolic.Exponent} {d : PParabolic.ShiftedObstacleData n p}
    (u v : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d)
    (_finite : MemLp (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue u z - PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue v z)
      2 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) : ℝ :=
  (eLpNorm (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue u z - PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue v z)
    2 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal

/-- The statement that both finite and limit estimates hold with one source constant in each range. -/
def _root_.PParabolic.Perron.Internal.Resolutivity.Argument.pairedSourceBody {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d) (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d) (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d)
    (H : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ns : ℕ → ℕ) (wt : ℕ → PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d)
    (w : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ms : ℕ → ℕ) (Csing Cdeg : ℝ) : Prop :=
  (∀ j m,
    let u := (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1
    let v := (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).2
    let aj := PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns j
    let a := PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H
    ∃ hval : MemLp (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue u z - PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue v z)
      2 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
    ∃ herr : MemLp (PParabolic.Perron.Internal.Resolutivity.Argument.sourceFluxError aj a v) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
    (p.val ≤ 2 → PParabolic.Perron.Internal.Resolutivity.Argument.sourcePairValueL2 u v hval ^ 2 +
      ‖PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u - PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient v‖ ^ 2 ≤
        Csing * (PParabolic.Perron.Internal.Resolutivity.Argument.sourceFluxErrorNorm aj a v herr) ^ 2) ∧
    (2 < p.val → PParabolic.Perron.Internal.Resolutivity.Argument.sourcePairValueL2 u v hval ^ 2 +
      Real.rpow ‖PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u - PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient v‖ p.val ≤
        Cdeg * Real.rpow (PParabolic.Perron.Internal.Resolutivity.Argument.sourceFluxErrorNorm aj a v herr) p.conjugate)) ∧
  (∀ j,
    let aj := PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns j
    let a := PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H
    ∃ hval : MemLp (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue (wt j) z - PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue w z)
      2 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
    ∃ herr : MemLp (PParabolic.Perron.Internal.Resolutivity.Argument.limitFluxError aj a w) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
    (p.val ≤ 2 → PParabolic.Perron.Internal.Resolutivity.Argument.bochnerPairValueL2 (wt j) w hval ^ 2 +
      ‖PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient (wt j) - PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient w‖ ^ 2 ≤
        Csing * (PParabolic.Perron.Internal.Resolutivity.Argument.limitFluxErrorNorm aj a w herr) ^ 2) ∧
    (2 < p.val → PParabolic.Perron.Internal.Resolutivity.Argument.bochnerPairValueL2 (wt j) w hval ^ 2 +
      Real.rpow ‖PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient (wt j) - PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient w‖ p.val ≤
        Cdeg * Real.rpow (PParabolic.Perron.Internal.Resolutivity.Argument.limitFluxErrorNorm aj a w herr) p.conjugate)) ∧
  (∀ j, ENNReal.ofReal ‖PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient (wt j) - PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient w‖ ≤
    Filter.liminf (fun m => ENNReal.ofReal
      ‖PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j (ms m)).1 -
        PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j (ms m)).2‖) atTop) ∧
  (∀ j, Tendsto (fun m => eLpNorm
    (fun z => (PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j (ms m)).1 z -
      PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j (ms m)).2 z) -
      (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue (wt j) z - PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue w z))
    2 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) atTop (𝓝 0)) ∧
  Tendsto (fun j => eLpNorm (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue (wt j) z - PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue w z)
    2 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) atTop (𝓝 0) ∧
  Tendsto (fun j => ‖PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient (wt j) - PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient w‖) atTop (𝓝 0)


/-- Source U_m and its identified original gradient. -/
def _root_.PParabolic.Perron.Internal.Resolutivity.Argument.sourceUpperValue {n : ℕ} {p : PParabolic.Exponent} {d : PParabolic.ShiftedObstacleData n p}
    (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d) (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d) (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d)
    (H : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ns : ℕ → ℕ) (m : ℕ) (z : PParabolic.Space n × ℝ) : ℝ :=
  D.F z + PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue H z + PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2 z

def _root_.PParabolic.Perron.Internal.Resolutivity.Argument.sourceUpperGradient {n : ℕ} {p : PParabolic.Exponent} {d : PParabolic.ShiftedObstacleData n p}
    (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d) (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d) (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d)
    (H : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ns : ℕ → ℕ) (m : ℕ) (z : PParabolic.Space n × ℝ) : PParabolic.HilbertVec n :=
  D.gradient z + PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient H z + PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2 z

/-- Source V_j and its identified original gradient. -/
def _root_.PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerValue {n : ℕ} {p : PParabolic.Exponent} {d : PParabolic.ShiftedObstacleData n p}
    (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d) (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d) (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d)
    (ns : ℕ → ℕ) (wt : ℕ → PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (j : ℕ) (z : PParabolic.Space n × ℝ) : ℝ :=
  D.F z + PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue W c.minusH c.ψ D.gradient (ns j) z + PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue (wt j) z

def _root_.PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerGradient {n : ℕ} {p : PParabolic.Exponent} {d : PParabolic.ShiftedObstacleData n p}
    (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d) (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d) (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d)
    (ns : ℕ → ℕ) (wt : ℕ → PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (j : ℕ) (z : PParabolic.Space n × ℝ) : PParabolic.HilbertVec n :=
  D.gradient z + PParabolic.Perron.Internal.Resolutivity.Argument.positiveGradient W c.minusH c.ψ D.gradient (ns j) z + PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient (wt j) z

/-- Regard a test supported in Θ as the same test on its containing Q. -/
def _root_.PParabolic.Perron.Internal.Resolutivity.Argument.includeSourceTest {n : ℕ} {Θ Q : Set (PParabolic.Space n × ℝ)} (hΘQ : Θ ⊆ Q)
    (φ : PParabolic.Analysis.smoothTestSubmodule Θ) : PParabolic.Analysis.smoothTestSubmodule Q :=
  ⟨φ.val, ⟨φ.property.1, φ.property.2.1, φ.property.2.2.trans hΘQ⟩⟩

/-- The statement that the displayed `V_j` equation uses the same `ν` as the positive construction. -/
def _root_.PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerReactionBody {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (Θ : Set (PParabolic.Space n × ℝ)) (hΘQ : closure Θ ⊆ d.Q)
    (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d) (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d) (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d)
    (ns : ℕ → ℕ) (ν : PParabolic.Perron.Internal.Resolutivity.Argument.SourceReactionFamily d) (wt : ℕ → PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) : Prop :=
  ∀ j (φ : PParabolic.Analysis.smoothTestSubmodule Θ),
    Integrable (fun z => -PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerValue D c W ns wt j z *
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
      inner ℝ (PParabolic.Equation.pFlux p (PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerGradient D c W ns wt j z))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) (volume.restrict Θ) ∧
    (∫ z in Θ, -PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerValue D c W ns wt j z *
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
      inner ℝ (PParabolic.Equation.pFlux p (PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerGradient D c W ns wt j z))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) =
      -ν (ns j) (PParabolic.Perron.Internal.Resolutivity.Argument.includeSourceTest (subset_closure.trans hΘQ) φ)

/-- The statement that the two fixed source competitor families, with raw gradients and canonical
representatives on `Θ`, belong to the full-boundary primed Perron classes. -/
def _root_.PParabolic.Perron.Internal.Resolutivity.Argument.competitorSourceBody {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (Θ : Set (PParabolic.Space n × ℝ)) (hΘQ : closure Θ ⊆ d.Q)
    (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d) (hD : PParabolic.Perron.Internal.Resolutivity.Argument.boundarySourceAdmissible d D)
    (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d) (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d)
    (H : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ns : ℕ → ℕ) (ν : PParabolic.Perron.Internal.Resolutivity.Argument.SourceReactionFamily d)
    (wt : ℕ → PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (upper lower : ℕ → PParabolic.Space n × ℝ → EReal) : Prop :=
  PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerReactionBody d Θ hΘQ D c W ns ν wt ∧
  (∀ m, PParabolic.IsWeakSupersolutionWith p Θ
    (PParabolic.Perron.Internal.Resolutivity.Argument.sourceUpperValue D c W H ns m) (PParabolic.Perron.Internal.Resolutivity.Argument.sourceUpperGradient D c W H ns m)) ∧
  (∀ j, PParabolic.IsWeakSupersolutionWith p Θ
    (fun z => -PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerValue D c W ns wt j z)
    (fun z => -PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerGradient D c W ns wt j z)) ∧
  (∀ m, ∃ B : ℝ, ∀ᵐ z ∂volume.restrict Θ, |PParabolic.Perron.Internal.Resolutivity.Argument.sourceUpperValue D c W H ns m z| ≤ B) ∧
  (∀ j, ∃ B : ℝ, ∀ᵐ z ∂volume.restrict Θ, |PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerValue D c W ns wt j z| ≤ B) ∧
  (∀ m (z : Θ), upper m z.val =
    PParabolic.essLiminf Θ (PParabolic.Perron.Internal.Resolutivity.Argument.sourceUpperValue D c W H ns m) z) ∧
  (∀ j (z : Θ), lower j z.val =
    -PParabolic.essLiminf Θ (fun y => -PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerValue D c W ns wt j y) z) ∧
  (∀ m, ∃ N : Set (PParabolic.Space n × ℝ), IsOpen N ∧ frontier Θ ⊆ N ∧
    ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, z ∈ N →
      PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2 z = 0 ∧
      D.F z ≤ PParabolic.Perron.Internal.Resolutivity.Argument.sourceUpperValue D c W H ns m z) ∧
  (∀ j, ∃ N : Set (PParabolic.Space n × ℝ), IsOpen N ∧ frontier Θ ⊆ N ∧
    ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, z ∈ N →
      PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue W c.minusH c.ψ D.gradient (ns j) z = 0 ∧
      PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerValue D c W ns wt j z ≤ D.F z) ∧
  (∀ m (ζ : frontier Θ),
    Filter.liminf (upper m) (𝓝[Θ] ζ.val) ≥
      (PParabolic.Perron.Internal.Resolutivity.Argument.sourceBoundaryDatum d Θ hΘQ D hD ζ : EReal)) ∧
  (∀ j (ζ : frontier Θ),
    Filter.limsup (lower j) (𝓝[Θ] ζ.val) ≤
      (PParabolic.Perron.Internal.Resolutivity.Argument.sourceBoundaryDatum d Θ hΘQ D hD ζ : EReal)) ∧
  (∀ m, upper m ∈ PParabolic.upperPerronClass p Θ
    (PParabolic.Perron.Internal.Resolutivity.Argument.sourceBoundaryDatum d Θ hΘQ D hD)) ∧
  (∀ j, lower j ∈ PParabolic.lowerPerronClass p Θ
    (PParabolic.Perron.Internal.Resolutivity.Argument.sourceBoundaryDatum d Θ hΘQ D hD))


/-- The statement that the upper Perron envelope for the fixed source boundary datum has the stated regularity. -/
private def upperSourceRegularity {n : ℕ} (p : PParabolic.Exponent) (Θ : Set (PParabolic.Space n × ℝ))
    (f : C(frontier Θ, ℝ)) : Prop :=
  (∀ z ∈ Θ, PParabolic.upperPerronEnvelope p Θ f z ≠ ⊥ ∧
    PParabolic.upperPerronEnvelope p Θ f z ≠ ⊤) ∧
  PParabolic.IsPParabolic p Θ
    (fun z => (PParabolic.upperPerronEnvelope p Θ f z).toReal) ∧
  (∀ z ∈ Θ,
    (((PParabolic.upperPerronEnvelope p Θ f z).toReal : ℝ) : EReal) =
      PParabolic.upperPerronEnvelope p Θ f z) ∧
  ∀ z ∈ Θ, ∀ r : ℝ, (r : EReal) = PParabolic.upperPerronEnvelope p Θ f z →
    r = (PParabolic.upperPerronEnvelope p Θ f z).toReal

/-- The statement that the lower and upper Perron envelopes agree almost everywhere with the given datum and fixed source limits. -/
def _root_.PParabolic.Perron.Internal.Resolutivity.Argument.sourceFixedDataBody {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (Θ : Set (PParabolic.Space n × ℝ)) (hΘQ : closure Θ ⊆ d.Q)
    (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d) (hD : PParabolic.Perron.Internal.Resolutivity.Argument.boundarySourceAdmissible d D)
    (H w : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) : Prop :=
  let f := PParabolic.Perron.Internal.Resolutivity.Argument.sourceBoundaryDatum d Θ hΘQ D hD
  (∀ z ∈ Θ, PParabolic.lowerPerronEnvelope p Θ f z =
    PParabolic.upperPerronEnvelope p Θ f z ∧
    PParabolic.lowerPerronEnvelope p Θ f z ≠ ⊥ ∧
    PParabolic.lowerPerronEnvelope p Θ f z ≠ ⊤) ∧
  (∀ᵐ z ∂volume.restrict Θ,
    (PParabolic.lowerPerronEnvelope p Θ f z).toReal =
      D.F z + PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue H z + PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue w z)

/-- The source-boundary conditions: one common full-measure set, the source
competitors' common limit, the squeeze, and pointwise equality. -/
def _root_.PParabolic.Perron.Internal.Resolutivity.Argument.sourceFixedDataDetailedBody {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (Θ : Set (PParabolic.Space n × ℝ)) (hΘQ : closure Θ ⊆ d.Q)
    (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d) (hD : PParabolic.Perron.Internal.Resolutivity.Argument.boundarySourceAdmissible d D)
    (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d) (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d)
    (H : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ns : ℕ → ℕ) (wt : ℕ → PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d)
    (w : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (upper lower : ℕ → PParabolic.Space n × ℝ → EReal) : Prop :=
  (∀ᵐ z ∂volume.restrict Θ,
    (∀ m, upper m z = (PParabolic.Perron.Internal.Resolutivity.Argument.sourceUpperValue D c W H ns m z : EReal)) ∧
    (∀ j, lower j z = (PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerValue D c W ns wt j z : EReal))) ∧
  (∃ js : ℕ → ℕ, StrictMono js ∧
    ∀ᵐ z ∂volume.restrict Θ,
      Tendsto (fun m => upper m z) atTop
        (𝓝 ((D.F z + PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue H z + PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue w z : ℝ) : EReal)) ∧
      Tendsto (fun j => lower (js j) z) atTop
        (𝓝 ((D.F z + PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue H z + PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue w z : ℝ) : EReal))) ∧
  (∀ᵐ z ∂volume.restrict Θ,
    ((D.F z + PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue H z + PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue w z : ℝ) : EReal) ≤
      PParabolic.lowerPerronEnvelope p Θ (PParabolic.Perron.Internal.Resolutivity.Argument.sourceBoundaryDatum d Θ hΘQ D hD) z ∧
    PParabolic.lowerPerronEnvelope p Θ (PParabolic.Perron.Internal.Resolutivity.Argument.sourceBoundaryDatum d Θ hΘQ D hD) z ≤
      PParabolic.upperPerronEnvelope p Θ (PParabolic.Perron.Internal.Resolutivity.Argument.sourceBoundaryDatum d Θ hΘQ D hD) z ∧
    PParabolic.upperPerronEnvelope p Θ (PParabolic.Perron.Internal.Resolutivity.Argument.sourceBoundaryDatum d Θ hΘQ D hD) z ≤
      ((D.F z + PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue H z + PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue w z : ℝ) : EReal)) ∧
  PParabolic.Perron.Internal.Resolutivity.Argument.sourceFixedDataBody d Θ hΘQ D hD H w


/-- The complete paired-source estimate for fixed `p`, `Cst`, and `T`. -/
private def pairedSourceProvider (p : PParabolic.Exponent) (n : ℕ) (Cst T : ℝ) : Prop :=
    ∃ Cdeg : ℝ, 0 < Cdeg ∧
    ∀ (_hn : 1 ≤ n) (d : PParabolic.ShiftedObstacleData n p) (_hTeq : d.T = T)
      (Θ : Set (PParabolic.Space n × ℝ)) (_hΘ : IsOpen Θ) (_hΘb : Bornology.IsBounded Θ)
      (_hΘQ : closure Θ ⊆ d.Q) (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d)
      (_hD : PParabolic.Perron.Internal.Resolutivity.Argument.boundarySourceAdmissible d D) (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d)
      (_hc : PParabolic.Perron.Internal.Resolutivity.Argument.initialCorrectionChoicesBody d Θ D c) (Cen : ℝ)
      (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
      (_h30 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalClaims p n Cen Cst F ∧ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalSmoothPin p n F R ∧
          PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalRegularizedClaims p n R)
      (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d) (_hW : W = PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F)
      (H : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ns : ℕ → ℕ) (ν : PParabolic.Perron.Internal.Resolutivity.Argument.SourceReactionFamily d) (_hpositive : PParabolic.Perron.Internal.Resolutivity.Argument.positiveSourceBody d Θ D c W H ns ν)
      (wt : ℕ → PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (w : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ms : ℕ → ℕ)
      (_hnegative : PParabolic.Perron.Internal.Resolutivity.Argument.negativeSourceBody d Θ D c W H ns wt w ms),
      ∃ Csing : ℝ, 0 < Csing ∧ PParabolic.Perron.Internal.Resolutivity.Argument.pairedSourceBody d D c W H ns wt w ms Csing Cdeg

/-- The full boundary resolutivity estimate for fixed `n`, `p`, and `Θ`. -/
def _root_.PParabolic.Perron.Internal.Resolutivity.Argument.fullBoundaryResolutivity {n : ℕ} (p : PParabolic.Exponent)
    (Θ : Set (PParabolic.Space n × ℝ)) : Prop :=
  ∀ (f : C(frontier Θ, ℝ)) (z : PParabolic.Space n × ℝ), z ∈ Θ →
    PParabolic.lowerPerronEnvelope p Θ f z =
      PParabolic.upperPerronEnvelope p Θ f z




/-- The literal time translation of the source domain. -/
def _root_.PParabolic.Perron.Internal.Resolutivity.Argument.translatedSourceDomain {n : ℕ} (τ : ℝ) (Θ : Set (PParabolic.Space n × ℝ)) :
    Set (PParabolic.Space n × ℝ) := (fun z : PParabolic.Space n × ℝ => (z.1, z.2 + τ)) '' Θ





end Wiener.Resolutivity.Argument
end
