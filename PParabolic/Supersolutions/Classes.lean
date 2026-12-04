/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.Analysis.Geometry.EuclideanBall
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Order.LiminfLimsup
public import PParabolic.Analysis.Geometry.ComparisonGeometry
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal
namespace Wiener.Comparison




/-- Literal comparison definition; extended values include +infinity but exclude -infinity. -/
@[expose] def _root_.PParabolic.IsSuperparabolic {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (v : PParabolic.Space n × ℝ → EReal) : Prop :=
  LowerSemicontinuousOn v U ∧ (∀ z ∈ U, v z ≠ ⊥) ∧
  U ⊆ closure {z | z ∈ U ∧ v z ≠ ⊤} ∧
  ∀ (a b : PParabolic.Space n) (s t : ℝ), (∀ i, a i < b i) → s < t →
    closure (PParabolic.Analysis.Comparison.comparisonBox a b s t) ⊆ U →
    ∀ h : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn h (closure (PParabolic.Analysis.Comparison.comparisonBox a b s t)) →
      PParabolic.IsPParabolic p (PParabolic.Analysis.Comparison.comparisonBox a b s t) h →
      (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary a b s t, (h z : EReal) ≤ v z) →
      ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBox a b s t, (h z : EReal) ≤ v z

@[expose] def _root_.PParabolic.IsSubparabolic {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (v : PParabolic.Space n × ℝ → EReal) : Prop :=
  PParabolic.IsSuperparabolic p U (fun z => -v z)

@[expose] def _root_.PParabolic.Supersolutions.Internal.Comparison.IsNecessitySuperparabolic {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (v : PParabolic.Space n × ℝ → EReal) : Prop :=
  PParabolic.IsSuperparabolic p U v

@[expose] def _root_.PParabolic.Supersolutions.Internal.Comparison.IsNecessitySubparabolic {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (v : PParabolic.Space n × ℝ → EReal) : Prop :=
  PParabolic.IsSubparabolic p U v

@[expose] def _root_.PParabolic.Supersolutions.Internal.Comparison.IsSufficiencySuperparabolic {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (v : PParabolic.Space n × ℝ → EReal) : Prop :=
  PParabolic.IsSuperparabolic p U v

@[expose] def _root_.PParabolic.Supersolutions.Internal.Comparison.IsSufficiencySubparabolic {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (v : PParabolic.Space n × ℝ → EReal) : Prop :=
  PParabolic.IsSubparabolic p U v

private theorem isNecessitySuperparabolic_iff {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (v : PParabolic.Space n × ℝ → EReal) :
    PParabolic.Supersolutions.Internal.Comparison.IsNecessitySuperparabolic p U v ↔ PParabolic.IsSuperparabolic p U v := Iff.rfl

private theorem isNecessitySubparabolic_iff {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (v : PParabolic.Space n × ℝ → EReal) :
    PParabolic.Supersolutions.Internal.Comparison.IsNecessitySubparabolic p U v ↔ PParabolic.IsSubparabolic p U v := Iff.rfl

private theorem isSufficiencySuperparabolic_iff {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (v : PParabolic.Space n × ℝ → EReal) :
    PParabolic.Supersolutions.Internal.Comparison.IsSufficiencySuperparabolic p U v ↔ PParabolic.IsSuperparabolic p U v := Iff.rfl

private theorem isSufficiencySubparabolic_iff {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (v : PParabolic.Space n × ℝ → EReal) :
    PParabolic.Supersolutions.Internal.Comparison.IsSufficiencySubparabolic p U v ↔ PParabolic.IsSubparabolic p U v := Iff.rfl

/-- Barrier family, with the full topological boundary and all separated heights. -/
@[expose] def _root_.PParabolic.Supersolutions.Internal.Comparison.IsBarrierFamily {n : ℕ} (p : PParabolic.Exponent)
    (Θ : Set (PParabolic.Space n × ℝ)) (ξ0 : PParabolic.Space n × ℝ)
    (w : ℕ → PParabolic.Space n × ℝ → EReal) : Prop :=
  (∀ j, (∀ z ∈ Θ, 0 < w j z) ∧ PParabolic.IsSuperparabolic p Θ (w j) ∧
    Tendsto (w j) (𝓝[Θ] ξ0) (𝓝 0)) ∧
  ∀ k : ℕ, 1 ≤ k → ∃ j : ℕ, ∀ ξ ∈ frontier Θ,
    1 / (k : ℝ) ≤ Real.sqrt (PParabolic.spatialLength (ξ.1 - ξ0.1) ^ 2 + (ξ.2 - ξ0.2) ^ 2) → (k : EReal) ≤ Filter.liminf (w j) (𝓝[Θ] ξ)

/-- Continuity is in the inherited extended-real order topology. -/
@[expose] def _root_.PParabolic.Supersolutions.Internal.Comparison.IsStrongBarrierFamily {n : ℕ} (p : PParabolic.Exponent)
    (Θ : Set (PParabolic.Space n × ℝ)) (ξ0 : PParabolic.Space n × ℝ)
    (w : ℕ → PParabolic.Space n × ℝ → EReal) : Prop :=
  PParabolic.Supersolutions.Internal.Comparison.IsBarrierFamily p Θ ξ0 w ∧
  (∀ j, ContinuousOn (w j) Θ) ∧
  ∃ d : PParabolic.Space n × ℝ → ℝ, ContinuousOn d (closure Θ) ∧
    (∀ z ∈ closure Θ, 0 ≤ d z ∧ (d z = 0 ↔ z = ξ0)) ∧
    ∀ k : ℕ, 1 ≤ k → ∃ j : ℕ, ∀ z ∈ Θ, ((k : ℝ) * d z : EReal) ≤ w j z




@[expose] def _root_.PParabolic.Supersolutions.Comparison.pointwiseMajorants {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (ψ : PParabolic.Space n × ℝ → ℝ) : Set (PParabolic.Space n × ℝ → EReal) :=
  {v | PParabolic.IsSuperparabolic p U v ∧ ∀ z ∈ U, 0 ≤ v z ∧ (ψ z : EReal) ≤ v z}

@[expose] def _root_.PParabolic.Supersolutions.Comparison.pointwiseReduction {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (ψ : PParabolic.Space n × ℝ → ℝ) (z : PParabolic.Space n × ℝ) : EReal :=
  ⨅ v : PParabolic.Supersolutions.Comparison.pointwiseMajorants p U ψ, v.val z



@[expose] def _root_.PParabolic.balayage {n : ℕ} (p : PParabolic.Exponent)
    (R b : ℝ) (ψ : PParabolic.Space n × ℝ → ℝ) (z : PParabolic.Space n × ℝ) : EReal :=
  PParabolic.Analysis.Comparison.lowerRegularization (PParabolic.Analysis.Comparison.continuationCylinder R b)
    (PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Analysis.Comparison.continuationCylinder R b) ψ) z

end Wiener.Comparison
