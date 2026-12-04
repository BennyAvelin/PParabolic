/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Infrastructure.Necessity.SourceRestrictionComparison
public import PParabolic.Existence.Reaction.IntervalPreservation
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section

open MeasureTheory Set Filter Wiener Wiener.Evolution Wiener.LocalEnergy.Weak
open Wiener.Replacement Wiener.LocalEnergy.Weak.Trace
open scoped ENNReal Topology

namespace Wiener.Necessity

/-- The actual restricted-source energy family remains between zero and
the original height on every finite continuation horizon. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.source_restriction_continuation_bound_source
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpStanding :
      (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R₀ R b₀ b c T₀ M a : ℝ) (hR : 0 < R)
    (hRclosure : closure (PParabolic.euclideanBall (n := n) R) ⊆ PParabolic.euclideanBall R₀)
    (hb₀b : b₀ < b) (hbc : b < c) (hcT₀ : c < T₀) (hM : 0 ≤ M)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (hKQ : K ⊆ {y | y.1 ∈ PParabolic.euclideanBall R ∧ b < y.2 ∧ y.2 < c})
    (f : PParabolic.Space n × ℝ → ℝ) (hfm : Measurable f)
    (hf : ∀ᵐ y ∂(volume.prod volume),
      y ∈ PParabolic.euclideanBall R₀ ×ˢ Ioo b₀ T₀ → 0 ≤ f y ∧ f y ≤ M)
    (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R₀) b₀ T₀)
    (z : PParabolic.FunctionSpaces.Evolution.Time b₀ T₀ → PParabolic.Sobolev p (PParabolic.Analysis.isOpen_euclideanBall R₀))
    (d : PParabolic.FunctionSpaces.Evolution.Time b₀ T₀ → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p (PParabolic.Analysis.isOpen_euclideanBall R₀)
      (PParabolic.Analysis.isBounded_euclideanBall R₀))
    (hP : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p (PParabolic.Analysis.isOpen_euclideanBall R₀)
      (PParabolic.Analysis.isBounded_euclideanBall R₀) (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hpStanding) P z d)
    (he : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p (PParabolic.Analysis.isOpen_euclideanBall R₀)
      (PParabolic.Analysis.isBounded_euclideanBall R₀) (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hpStanding)
      (fun y => f (y.1,y.2.val)) z d)
    (hbound : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b₀ T₀,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R₀),
        0 ≤ P.interior t x ∧ P.interior t x ≤ a) :
    ∃ bK : ℝ, b < bK ∧ bK < c ∧ (∀ y ∈ K, bK < y.2 ∧ y.2 < c) ∧
    ∃ vS : ∀ S : ℝ, c < S → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b S,
      (∀ S hS, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hpStanding)
        (hbc.trans hS) 0 (fun x t _ => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f (x,t.val)) (vS S hS)) ∧
      (∀ S hS, ∃ zS : PParabolic.FunctionSpaces.Evolution.Time b S → PParabolic.FunctionSpaces.DirichletSpace hn p
          (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R),
        ∃ dS : PParabolic.FunctionSpaces.Evolution.Time b S → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p
          (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R),
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
          (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hpStanding)
          (fun x t _ => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f (x,t.val)) (vS S hS) zS dS) ∧
      (∀ S₁ hS₁ S₂ hS₂ (t : ℝ) (htb : b ≤ t) (ht₁ : t ≤ S₁) (ht₂ : t ≤ S₂),
        vS S₁ hS₁ ⟨t,htb,ht₁⟩ = vS S₂ hS₂ ⟨t,htb,ht₂⟩) ∧
      (∃ v : ∀ t : ℝ, b ≤ t → PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall R),
        (∀ S hS, (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime b S => v t.val t.property.1) = vS S hS) ∧
        (∀ t hbt, t < bK → v t hbt = 0)) ∧
      (∀ S hS, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hpStanding)
        hS (vS S hS ⟨c,hbc.le,hS.le⟩) (fun _ _ _ => 0)
        (PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath (vS S hS) hbc.le le_rfl)) ∧
      (∀ S hS, ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b S, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
        0 ≤ vS S hS t x ∧ vS S hS t x ≤ a) := by
  classical
  let hp := PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hpStanding
  obtain ⟨bK, hbbK, hbKc, hmargin, vS, hfamily, hcompat, hcommon,
      hcompare, _hempty⟩ :=
    PParabolic.Capacity.Internal.Necessity.source_restriction_on_original_outer_cylinder hn p hp R₀ R b₀ b c T₀ M a
      hR hRclosure hb₀b hbc hcT₀ hM K hK hKQ f hfm hf P z d hP he hbound
  have hzero : ∀ x t, c ≤ t → PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f (x,t) = 0 := by
    intro x t hct
    have hnot : (x,t) ∉ K := by
      intro hk
      exact (not_lt_of_ge hct) (hKQ hk).2.2
    simp [PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity, hnot]
  refine ⟨bK, hbbK, hbKc, hmargin, vS, (fun S hS => (hfamily S hS).2),
    ?_, hcompat, hcommon, ?_, ?_⟩
  · intro S hS
    obtain ⟨_hinit, zS, dS, hW⟩ := (hfamily S hS).2
    exact ⟨zS, dS, hW⟩
  · intro S hS
    exact (hfamily S hS).2.homogeneous_continuation hbc.le hS hzero
  intro S hS
  have hpost := (hfamily S hS).2.homogeneous_continuation hbc.le hS hzero
  have hinit : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
      0 ≤ vS S hS ⟨c,hbc.le,hS.le⟩ x ∧ vS S hS ⟨c,hbc.le,hS.le⟩ x ≤ a := by
    filter_upwards [hcompare S hS ⟨c,hbc.le,le_rfl⟩] with x hx
    exact ⟨hx.1, hx.2.1.trans hx.2.2⟩
  have hzeroReaction : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction (PParabolic.euclideanBall (n := n) R) c S 0
      (fun _ _ _ => 0) := by
    refine ⟨⟨fun _ => measurable_const.nullMeasurable,
      Eventually.of_forall fun _ => continuous_const⟩, ?_⟩
    exact Eventually.of_forall fun _ => ⟨fun _ => by simp, antitone_const⟩
  have hpostbound := hpost.interval_invariant hp hS hzeroReaction hinit
    (Eventually.of_forall fun _ => le_rfl) (Eventually.of_forall fun _ => le_rfl)
  intro t
  by_cases htc : t.val ≤ c
  · filter_upwards [hcompare S hS ⟨t.val,t.property.1,htc⟩] with x hx
    exact ⟨hx.1,hx.2.1.trans hx.2.2⟩
  · have hct : c ≤ t.val := le_of_not_ge htc
    exact hpostbound ⟨t.val,hct,t.property.2⟩

end Wiener.Necessity
