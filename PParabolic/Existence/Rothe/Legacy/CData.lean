/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
public import PParabolic.Equation.Operator.Flux.Regularized
public import PParabolic.Analysis.Geometry.EuclideanBall
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle
namespace Wiener.Resolutivity.Obstacle.CData
end Wiener.Resolutivity.Obstacle.CData


/- The literal data in the shifted obstacle problem. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace Wiener.Resolutivity.Obstacle

/-- The source Euclidean ball with the given center and radius. -/
def _root_.PParabolic.Existence.Resolutivity.Obstacle.cDataDomain {n : ℕ} (center : PParabolic.Space n) (radius : ℝ) : Set (PParabolic.Space n) :=
  (fun x : PParabolic.Space n => x - center) ⁻¹' PParabolic.euclideanBall radius

private theorem cDataDomain_eq_preimage_euclideanBall {n : ℕ} (center : PParabolic.Space n)
    (radius : ℝ) :
    PParabolic.Existence.Resolutivity.Obstacle.cDataDomain center radius = (fun x : PParabolic.Space n => x - center) ⁻¹' PParabolic.euclideanBall radius := rfl

theorem _root_.PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen {n : ℕ} (center : PParabolic.Space n) (radius : ℝ) :
    IsOpen (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain center radius) := by
  unfold PParabolic.Existence.Resolutivity.Obstacle.cDataDomain
  exact (PParabolic.Analysis.isOpen_euclideanBall radius).preimage (by fun_prop)

/-- The source space-time cylinder `Q = D × (0,T)`. -/
def _root_.PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder {n : ℕ} (center : PParabolic.Space n) (radius T : ℝ) :
    Set (PParabolic.Space n × ℝ) := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain center radius ×ˢ Set.Ioo 0 T

/-- The data from the shifted-obstacle section, with its source range `n ≥ 1`. -/
structure _root_.PParabolic.ShiftedObstacleData (n : ℕ) (p : PParabolic.Exponent) where
  dimension_pos : 1 ≤ n
  center : PParabolic.Space n
  radius : ℝ
  radius_pos : 0 < radius
  T : ℝ
  T_pos : 0 < T
  aNeighborhood : Set (PParabolic.Space n × ℝ)
  aNeighborhood_open : IsOpen aNeighborhood
  aExtension : PParabolic.Space n × ℝ → PParabolic.HilbertVec n
  aExtension_smooth : ContDiffOn ℝ (⊤ : ℕ∞) aExtension aNeighborhood
  aNeighborhood_contains_closedCylinder :
    closure (PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder center radius T) ⊆ aNeighborhood
  psiExtension : PParabolic.Space n × ℝ → ℝ
  psiExtension_smooth : ContDiff ℝ (⊤ : ℕ∞) psiExtension
  psiExtension_compact : HasCompactSupport psiExtension
  psiExtension_support : tsupport psiExtension ⊆ PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder center radius T
  psi_nonpos : ∀ y ∈ PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder center radius T, psiExtension y ≤ 0
  q : Lp ℝ ⊤ (volume.restrict (PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder center radius T))
  q_nonpos : ∀ᵐ y ∂(volume.restrict (PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder center radius T)), q y ≤ 0
  delta : NNReal
  delta_range : if p.val ≤ 2 then 0 < delta ∧ delta ≤ 1 else delta = 0

namespace CData

/-- The source domain `D`. -/
def _root_.PParabolic.ShiftedObstacleData.D {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Set (PParabolic.Space n) :=
  PParabolic.Existence.Resolutivity.Obstacle.cDataDomain d.center d.radius

/-- The source cylinder `Q`. -/
def _root_.PParabolic.ShiftedObstacleData.Q {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Set (PParabolic.Space n × ℝ) :=
  PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder d.center d.radius d.T

/-- The source exponent `p' = p/(p-1)`. -/
private def pPrime {n : ℕ} {p : PParabolic.Exponent} (_d : PParabolic.ShiftedObstacleData n p) : ℝ :=
  p.val / (p.val - 1)

/-- The source Hilbert space `H=L²(D)`. -/
abbrev _root_.PParabolic.ShiftedObstacleData.H {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :=
  PParabolic.FunctionSpaces.ValueLp d.D

/-- The source graph space `V=W¹ᵖ₀(D)∩H`. -/
abbrev _root_.PParabolic.ShiftedObstacleData.V {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :=
  PParabolic.MixedGraph p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

/-- The source Bochner space `X=Lᵖ(0,T;V)`. -/
abbrev _root_.PParabolic.ShiftedObstacleData.X {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :=
  PParabolic.FunctionSpaces.Internal.sourceTimeV p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T

/-- The source dual Bochner space `X*=Lᵖ′(0,T;V*)`. -/
abbrev _root_.PParabolic.ShiftedObstacleData.XStar {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :=
  PParabolic.FunctionSpaces.Internal.sourceTimeDual p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T

/-- The source smooth coefficient `a` on `Q`, recovered from its smooth extension. -/
def _root_.PParabolic.ShiftedObstacleData.a {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : d.Q → PParabolic.HilbertVec n :=
  fun y => d.aExtension y

/-- The source obstacle `ψ` on `Q`, given by its compactly supported smooth extension. -/
def _root_.PParabolic.ShiftedObstacleData.psi {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : d.Q → ℝ :=
  fun y => d.psiExtension y

/-- The regularized flux `A_δ` from the source. -/
noncomputable def _root_.PParabolic.ShiftedObstacleData.A {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (z : PParabolic.HilbertVec n) : PParabolic.HilbertVec n := PParabolic.Equation.Internal.regularizedFlux p d.delta z

/-- The source shifted flux `F(x,t,z)=A_δ(a(x,t)+z)-A_δ(a(x,t))` on `Q`. -/
noncomputable def _root_.PParabolic.ShiftedObstacleData.F {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (y : d.Q) (z : PParabolic.HilbertVec n) : PParabolic.HilbertVec n :=
  d.A (d.a y + z) - d.A (d.a y)

end CData

end Wiener.Resolutivity.Obstacle

end
