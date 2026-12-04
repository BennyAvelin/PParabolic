/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Supersolutions.Capacity.CompactRieszMeasure
public import PParabolic.Supersolutions.Properties
public import PParabolic.Equation.Weak.WeakTruncation

/-! Riesz measures, negation, and the essential lower limit of a truncation. -/

@[expose] public section

open Set MeasureTheory
open scoped ENNReal Topology

noncomputable section

namespace PParabolic

/-- The distributional Riesz measure characterization, with no gradient fixed in advance. -/
def IsRieszMeasure {n : ℕ} (p : Exponent) (U : Set (Space n × ℝ))
    (u : Space n × ℝ → ℝ) (μ : Measure U) : Prop :=
  IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
    ∃ G : Space n × ℝ → HilbertVec n,
      Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u G ∧
      ∀ φ : Analysis.smoothTestSubmodule U,
        Integrable (Equation.LocalEnergy.Weak.weakIntegrand p u G φ) (volume.restrict U) ∧
        (∫ z in U, Equation.LocalEnergy.Weak.weakIntegrand p u G φ z) =
          ∫ z : U, φ.val z.val ∂μ

/-- The unique Riesz measure of a weak supersolution on an open set. -/
def rieszMeasure {n : ℕ} (p : Exponent) (U : Set (Space n × ℝ))
    (hU : IsOpen U) (u : Space n × ℝ → ℝ)
    (hu : IsWeakSupersolution p U u) : Measure U :=
  Classical.choose (existsUnique_rieszMeasure p U hU u hu).exists

/-- The Riesz measure satisfies the full distributional characterization. -/
theorem rieszMeasure_spec {n : ℕ} (p : Exponent) (U : Set (Space n × ℝ))
    (hU : IsOpen U) (u : Space n × ℝ → ℝ)
    (hu : IsWeakSupersolution p U u) :
    IsRieszMeasure p U u (rieszMeasure p U hU u hu) :=
  Classical.choose_spec (existsUnique_rieszMeasure p U hU u hu).exists

/-- Every measure satisfying the characterization equals the Riesz measure. -/
theorem rieszMeasure_unique {n : ℕ} (p : Exponent) (U : Set (Space n × ℝ))
    (hU : IsOpen U) (u : Space n × ℝ → ℝ)
    (hu : IsWeakSupersolution p U u) (ν : Measure U)
    (hν : IsRieszMeasure p U u ν) : ν = rieszMeasure p U hU u hu :=
  (existsUnique_rieszMeasure p U hU u hu).unique hν (rieszMeasure_spec p U hU u hu)

/-- The distributional characterization determines precisely the Riesz measure. -/
theorem rieszMeasure_characterization {n : ℕ} (p : Exponent) (U : Set (Space n × ℝ))
    (hU : IsOpen U) (u : Space n × ℝ → ℝ)
    (hu : IsWeakSupersolution p U u) (ν : Measure U) :
    IsRieszMeasure p U u ν ↔ ν = rieszMeasure p U hU u hu :=
  ⟨rieszMeasure_unique p U hU u hu ν, fun h => h.symm ▸ rieszMeasure_spec p U hU u hu⟩

/-- The negative of a superparabolic function is subparabolic. -/
theorem IsSuperparabolic.neg {n : ℕ} {p : Exponent} {U : Set (Space n × ℝ)}
    {u : Space n × ℝ → EReal} (hu : IsSuperparabolic p U u) :
    IsSubparabolic p U (fun z => -u z) :=
  (isSuperparabolic_iff_isSubparabolic_neg p U u).mp hu

/-- Taking the minimum with a constant commutes with the essential lower limit. -/
theorem IsWeakSupersolutionWith.essLiminf_min_const {n : ℕ} (p : Exponent)
    (U : Set (Space n × ℝ)) (hU : IsOpen U) (u : Space n × ℝ → ℝ)
    (G : Space n × ℝ → HilbertVec n) (hu : IsWeakSupersolutionWith p U u G)
    (k : ℝ) (z : U) :
    essLiminf U (fun y => min (u y) k) z = min (essLiminf U u z) (k : EReal) :=
  (Equation.Internal.Legacy.LocalEnergy.Weak.weak_truncation p U hU u G hu k).2 z

end PParabolic
