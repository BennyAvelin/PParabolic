/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Supersolutions.Classes
namespace Wiener
end Wiener
namespace Wiener.PotentialTheory
end Wiener.PotentialTheory

public section
noncomputable section
open Filter Set Wiener
open scoped Topology

namespace Wiener.PotentialTheory

/-- The upper Perron class: superparabolic functions on `U`, bounded below, whose
boundary liminf dominates the datum. This is the one literal definition; the
other Perron class names in the library are defined from it. -/
@[expose] def _root_.PParabolic.upperPerronClass {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (f : ContinuousMap (frontier U) ℝ) :
    Set (PParabolic.Space n × ℝ → EReal) :=
  {v | PParabolic.IsSuperparabolic p U v ∧
    (∃ c : ℝ, ∀ z ∈ U, (c : EReal) ≤ v z) ∧
    ∀ ζ : frontier U,
      Filter.liminf (fun z : PParabolic.Space n × ℝ => v z)
        (𝓝[U] (ζ : PParabolic.Space n × ℝ)) ≥ (f ζ : EReal)}

/-- The lower Perron class: subparabolic functions on `U`, bounded above, whose
boundary limsup is dominated by the datum. -/
@[expose] def _root_.PParabolic.lowerPerronClass {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (f : ContinuousMap (frontier U) ℝ) :
    Set (PParabolic.Space n × ℝ → EReal) :=
  {v | PParabolic.IsSubparabolic p U v ∧
    (∃ c : ℝ, ∀ z ∈ U, v z ≤ (c : EReal)) ∧
    ∀ ζ : frontier U,
      Filter.limsup (fun z : PParabolic.Space n × ℝ => v z)
        (𝓝[U] (ζ : PParabolic.Space n × ℝ)) ≤ (f ζ : EReal)}

/-- The upper Perron envelope: the pointwise infimum over the upper class. -/
@[expose] noncomputable def _root_.PParabolic.upperPerronEnvelope {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (f : ContinuousMap (frontier U) ℝ)
    (z : PParabolic.Space n × ℝ) : EReal :=
  ⨅ v : PParabolic.upperPerronClass p U f, v.1 z

/-- The lower Perron envelope: the pointwise supremum over the lower class. -/
@[expose] noncomputable def _root_.PParabolic.lowerPerronEnvelope {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (f : ContinuousMap (frontier U) ℝ)
    (z : PParabolic.Space n × ℝ) : EReal :=
  ⨆ v : PParabolic.lowerPerronClass p U f, v.1 z

/-- The literal upper Perron class.  Source applications take `U` to be nonempty, bounded, and open. -/
@[expose] def _root_.PParabolic.Perron.Internal.PotentialTheory.upperPerronClass {n : ℕ} (_hn : 2 ≤ n) (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (f : ContinuousMap (frontier U) ℝ) :
    Set (PParabolic.Space n × ℝ → EReal) :=
  PParabolic.upperPerronClass p U f

/-- The literal lower Perron class. -/
@[expose] def _root_.PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass {n : ℕ} (_hn : 2 ≤ n) (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (f : ContinuousMap (frontier U) ℝ) :
    Set (PParabolic.Space n × ℝ → EReal) :=
  PParabolic.lowerPerronClass p U f

/-- The extended-real upper Perron envelope, given by the literal infimum. -/
@[expose] noncomputable def _root_.PParabolic.Perron.Internal.PotentialTheory.upperPerronEnvelope {n : ℕ} (_hn : 2 ≤ n) (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (f : ContinuousMap (frontier U) ℝ)
    (z : PParabolic.Space n × ℝ) : EReal :=
  PParabolic.upperPerronEnvelope p U f z

/-- The extended-real lower Perron envelope, given by the literal supremum. -/
@[expose] noncomputable def _root_.PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope {n : ℕ} (_hn : 2 ≤ n) (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (f : ContinuousMap (frontier U) ℝ)
    (z : PParabolic.Space n × ℝ) : EReal :=
  PParabolic.lowerPerronEnvelope p U f z

/-- Boundary regularity in the source's approach filter, for every real
continuous boundary datum. -/
@[expose] def _root_.PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular {n : ℕ} (_hn : 2 ≤ n) (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (ζ : frontier U) : Prop :=
  ∀ f : ContinuousMap (frontier U) ℝ,
    Tendsto (PParabolic.Perron.Internal.PotentialTheory.upperPerronEnvelope _hn p U f)
      (𝓝[U] (ζ : PParabolic.Space n × ℝ)) (𝓝 (f ζ : EReal))

end Wiener.PotentialTheory

/-!
The upper and lower Perron classes correspond to the paper definitions and
form one shared package. Class membership uses the `IsSuperparabolic` and
`IsSubparabolic` carriers from `PParabolic.Supersolutions.Classes`, the source's real
one-sided bounds, and the one-sided boundary liminf/limsup conditions. The
explicit `2 ≤ n` binder records the standing dimension convention.
The envelopes are extended-real infima and suprema, and regularity is the
source limit through `U` for every continuous real boundary datum. This
module defines the Perron classes, envelopes, and regularity; order,
finiteness, resolutivity, and the regularity criteria are established in
later modules.
-/
