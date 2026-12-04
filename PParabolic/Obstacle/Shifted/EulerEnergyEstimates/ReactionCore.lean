/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Analysis.Exponent
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
import PParabolic.Existence.Rothe.Legacy.CData
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.ScalarPenaltyProperties
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.DualDifferenceLinearity
public import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.PenaltyDualProperties
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.Reaction
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Module.Basic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace Wiener.Resolutivity.Obstacle

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10ReactionCoreXModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10ReactionCoreDualFact {p : PParabolic.Exponent} : Fact (1 ≤ p.dual.q) :=
  ⟨p.dual.q_one_lt.le⟩

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10ReactionCoreHolder {p : PParabolic.Exponent} :
    ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10ReactionCoreDualAdd {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ) inferInstance

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10ReactionCoreDualSpace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedSpace ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD).toSeminormedAddCommGroup
    inferInstance inferInstance inferInstance (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD)
    inferInstance (RingHom.id ℝ) inferInstance ℝ inferInstance inferInstance inferInstance

private theorem c10Reaction_pairing_from_formula
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (h : PParabolic.Space n × ℝ → ℝ)
    (F : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (epsilon : ℝ)
    (B : d.X → PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualCarrier p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)
    (u v : d.X) (mu : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (reaction : d.XStar)
    (hBformula : (∫ t, PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (B u) t (v.val t)
        ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
      ∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y (F u y - d.psiExtension y) * F v y
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
    (hmuAE : (mu : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => -PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y (F u y - d.psiExtension y))
    (hreactionAE : reaction.val =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      fun t => -(PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (B u)).val t) :
    (∫ t, reaction.val t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
      ∫ y, mu y * F v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
  have hsectionPair :
      (fun t => reaction.val t (v.val t)) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
        fun t => -(PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (B u) t (v.val t)) := by
    filter_upwards [hreactionAE] with t ht
    exact congrArg (fun z : StrongDual ℝ d.V => z (v.val t)) ht
  have hproductPair :
      (fun y => mu y * F v y) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
        fun y => -(PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y (F u y - d.psiExtension y) * F v y) := by
    filter_upwards [hmuAE] with y hy
    calc
      mu y * F v y = (-PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y
          (F u y - d.psiExtension y)) * F v y :=
        congrArg (fun z : ℝ => z * F v y) hy
      _ = -(PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y (F u y - d.psiExtension y) * F v y) := by
        exact neg_mul _ _
  calc
    _ = ∫ t, -(PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (B u) t (v.val t))
          ∂PParabolic.FunctionSpaces.timeMeasure d.T := integral_congr_ae hsectionPair
    _ = -∫ t, PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (B u) t (v.val t)
          ∂PParabolic.FunctionSpaces.timeMeasure d.T :=
      integral_neg (fun t => PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (B u) t (v.val t))
    _ = -∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y (F u y - d.psiExtension y) *
          F v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := congrArg Neg.neg hBformula
    _ = ∫ y, mu y * F v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
      calc
        -(∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y (F u y - d.psiExtension y) *
            F v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
          ∫ y, -(PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y
            (F u y - d.psiExtension y) * F v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d :=
              (integral_neg (fun y => PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y
                (F u y - d.psiExtension y) * F v y)).symm
        _ = ∫ y, mu y * F v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d :=
          integral_congr_ae hproductPair.symm

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC10_step2_reaction_of_witness
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (h : PParabolic.Space n × ℝ → ℝ)
    (F : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hh : MemLp h ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (epsilon : ℝ) (he : 0 < epsilon) (u : d.X)
    (B : d.X → PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualCarrier p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)
    (g : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hg : (g : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y (F u y - d.psiExtension y))
    (hpair : PParabolic.Existence.Internal.sourceA6ResidualPairing p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T g
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (B u)))
    (hBformula : ∀ v, (∫ t, PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (B u) t (v.val t)
        ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
      ∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y (F u y - d.psiExtension y) * F v y
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :
    ∃ mu : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
    ∃ reaction : d.XStar,
      ((mu : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
        fun y => -PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y (F u y - d.psiExtension y)) ∧
      (∀ v : d.X,
        (∫ t, reaction.val t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
          ∫ y, mu y * F v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
      ‖mu‖ ≤ ‖hh.toLp h‖ ∧
      ‖reaction‖ ≤
        (d.T ^ (1 / p.dual.q.toReal) * (volume d.D).toReal ^ (1 / (2 : ℝ))) *
          ‖hh.toLp h‖ := by
  let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let μν := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  have hreactionBound := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10CappedReaction_dual_bound d.dimension_pos hD
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_measure_pos d) d.T d.T_pos h d.psiExtension
    hh epsilon he (F u) g hg
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D) hD d.T (B u)) hpair
  let mu : Lp ℝ ∞ μν := -g
  let reaction : d.XStar :=
    -PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D) hD d.T (B u)
  have hmuAE : (mu : PParabolic.Space n × ℝ → ℝ) =ᵐ[μν]
      fun y => -PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y (F u y - d.psiExtension y) := by
    filter_upwards [Lp.coeFn_neg g, hg] with y hneg hgy
    change mu y = -g y at hneg
    calc
      mu y = -g y := hneg
      _ = -PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y (F u y - d.psiExtension y) :=
        congrArg Neg.neg hgy
  have hmuNorm : ‖mu‖ ≤ ‖hh.toLp h‖ := by
    simpa [mu] using PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10PenaltyDensity_norm_bound d.T h d.psiExtension
      hh epsilon he (F u) g hg
  have hreactionNorm : ‖reaction‖ ≤
      (d.T ^ (1 / p.dual.q.toReal) * (volume d.D).toReal ^ (1 / (2 : ℝ))) *
        ‖hh.toLp h‖ := by
    simpa [reaction] using hreactionBound
  have hnegSection : reaction.val =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      fun t => -(PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D) hD d.T (B u)).val t :=
    Lp.coeFn_neg _
  have hreactionPair (v : d.X) :
      (∫ t, reaction.val t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
        ∫ y, mu y * F v y ∂μν :=
    Wiener.Resolutivity.Obstacle.c10Reaction_pairing_from_formula d h F epsilon B u v mu reaction (hBformula v)
      hmuAE hnegSection
  exact ⟨mu, reaction, hmuAE, hreactionPair, hmuNorm, hreactionNorm⟩

end Wiener.Resolutivity.Obstacle
end
