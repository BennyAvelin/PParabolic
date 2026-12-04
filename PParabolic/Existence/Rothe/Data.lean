/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Legacy.CData
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe
namespace Wiener.Existence.Rothe.EvolutionData
end Wiener.Existence.Rothe.EvolutionData


/-!
# Data for the fixed-operator evolution problem

`EvolutionData n p` packages the domain, horizon, obstacle, source, penalty coefficient and
field of the monotone evolution problem solved by the Rothe scheme. The field only has to be a
Carathéodory function with uniform `p`-growth and coercivity, so shifted fields
`𝒜(z, a + ξ) - 𝒜(z, a)` of an `IsPStructure` operator with bounded background `a` are included.
The obstacle problem of the resolutivity proof is one instance; see
`PParabolic.ShiftedObstacleData.toEvolutionData`.
-/

@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section

namespace Wiener.Existence.Rothe

open Wiener.Resolutivity.Obstacle

/-- Data of a fixed-operator parabolic evolution problem on the cylinder `Q = D × (0,T)` over a
ball `D`: an obstacle `ψ`, a bounded source `q`, a bounded nonnegative penalty coefficient, and a
Carathéodory field `F(y, z)` with uniform `p`-growth and coercivity up to a constant defect.
Monotonicity, continuity in the vector and the bounds hold for almost every `y ∈ Q`. -/
structure _root_.PParabolic.RotheData (n : ℕ) (p : PParabolic.Exponent) where
  dimension_pos : 1 ≤ n
  center : PParabolic.Space n
  radius : ℝ
  radius_pos : 0 < radius
  T : ℝ
  T_pos : 0 < T
  psiExtension : PParabolic.Space n × ℝ → ℝ
  psi_measurable : AEStronglyMeasurable psiExtension
    (volume.restrict (PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder center radius T))
  q : Lp ℝ ⊤ (volume.restrict (PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder center radius T))
  coefficient : PParabolic.Space n × ℝ → ℝ
  coefficient_nonneg : ∀ y, 0 ≤ coefficient y
  coefficient_memLp : MemLp coefficient ⊤
    (volume.restrict (PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder center radius T))
  F : PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder center radius T → PParabolic.HilbertVec n → PParabolic.HilbertVec n
  F_measurable : ∀ z, AEStronglyMeasurable (fun y => F y z)
    (volume.comap (Subtype.val :
      PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder center radius T → PParabolic.Space n × ℝ))
  F_continuous : ∀ᵐ y ∂(volume.comap (Subtype.val :
    PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder center radius T → PParabolic.Space n × ℝ)), Continuous (F y)
  F_monotone : ∀ᵐ y ∂(volume.comap (Subtype.val :
    PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder center radius T → PParabolic.Space n × ℝ)), ∀ z w,
    0 ≤ inner ℝ (F y z - F y w) (z - w)
  c : ℝ
  C : ℝ
  G : ℝ
  B : ℝ
  c_pos : 0 < c
  C_pos : 0 < C
  G_nonneg : 0 ≤ G
  B_nonneg : 0 ≤ B
  F_growth : ∀ᵐ y ∂(volume.comap (Subtype.val :
    PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder center radius T → PParabolic.Space n × ℝ)), ∀ z,
    ‖F y z‖ ≤ C * (G + ‖z‖) ^ (p.val - 1)
  F_coercive : ∀ᵐ y ∂(volume.comap (Subtype.val :
    PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder center radius T → PParabolic.Space n × ℝ)), ∀ z,
    c * ‖z‖ ^ p.val - C * B ≤ inner ℝ (F y z) z

namespace EvolutionData
def _root_.PParabolic.RotheData.D {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) : Set (PParabolic.Space n) :=
  PParabolic.Existence.Resolutivity.Obstacle.cDataDomain d.center d.radius
def _root_.PParabolic.RotheData.Q {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) : Set (PParabolic.Space n × ℝ) :=
  PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder d.center d.radius d.T
abbrev _root_.PParabolic.RotheData.H {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) := PParabolic.FunctionSpaces.ValueLp d.D
abbrev _root_.PParabolic.RotheData.V {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :=
  PParabolic.MixedGraph p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
abbrev _root_.PParabolic.RotheData.X {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :=
  PParabolic.FunctionSpaces.Internal.sourceTimeV p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
abbrev _root_.PParabolic.RotheData.XStar {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :=
  PParabolic.FunctionSpaces.Internal.sourceTimeDual p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T

/-- The field extended by zero outside the cylinder, for integration over ambient space-time. -/
noncomputable def _root_.PParabolic.RotheData.fullF {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (y : PParabolic.Space n × ℝ) (z : PParabolic.HilbertVec n) : PParabolic.HilbertVec n := by
  classical
  exact if hy : y ∈ d.Q then d.F ⟨y, hy⟩ z else 0

end EvolutionData

end Wiener.Existence.Rothe
