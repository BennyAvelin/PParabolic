/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- Convergence theorem for an arbitrary paired source family. -/
module
public import PParabolic.Obstacle.Shifted.SmoothApproximationIndependence.PhysicalRegularizedClaims
public import PParabolic.Perron.Perron.EnvelopeOrderAndFiniteness
public import PParabolic.Equation.Weak.RawOpen
import PParabolic.Perron.Resolutivity.Argument.PairedApproximationSuppliedFinite
import PParabolic.Perron.Resolutivity.Argument.PairedApproximationSuppliedLimit
import PParabolic.Perron.Resolutivity.Argument.PairedApproximationSuppliedLsc
import PParabolic.Perron.Resolutivity.Argument.PairedApproximationLimit
public import PParabolic.Perron.Resolutivity.Argument.FCorrectionInterface
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Argument
end Wiener.Resolutivity.Argument


@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Argument
open MeasureTheory Filter Wiener
open Wiener.Resolutivity.Obstacle
open scoped ENNReal Topology

/-- For every source data set satisfying `_h30`, `_hW`, `_hpositive`, and `_hnegative` and the
other displayed hypotheses, the finite and limit estimates, intermediate passages, and both
source-index limits hold together. -/
theorem _root_.PParabolic.Perron.Internal.Resolutivity.Argument.paired_source_convergence (p : PParabolic.Exponent) (n : ℕ) (Cst T : ℝ)
    (hCst : 0 < Cst) (hT : 0 < T) :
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
      (H : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ns : ℕ → ℕ) (ν : PParabolic.Perron.Internal.Resolutivity.Argument.SourceReactionFamily d)
      (_hpositive : PParabolic.Perron.Internal.Resolutivity.Argument.positiveSourceBody d Θ D c W H ns ν)
      (wt : ℕ → PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (w : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ms : ℕ → ℕ)
      (_hnegative : PParabolic.Perron.Internal.Resolutivity.Argument.negativeSourceBody d Θ D c W H ns wt w ms),
      ∃ Csing : ℝ, 0 < Csing ∧
        PParabolic.Perron.Internal.Resolutivity.Argument.pairedSourceBody d D c W H ns wt w ms Csing Cdeg := by
  rcases PParabolic.Perron.Internal.Resolutivity.Argument.paired_supplied_finite p n Cst T hCst hT with
    ⟨CdegFinite, hCdegFinite, hfiniteAll⟩
  rcases PParabolic.Perron.Internal.Resolutivity.Argument.paired_supplied_limit p n Cst T hCst hT with
    ⟨CdegLimit, hCdegLimit, hlimitAll⟩
  rcases PParabolic.Perron.Internal.Resolutivity.Argument.paired_supplied_F9 p n Cst T hCst hT with
    ⟨CdegF9, hCdegF9, hF9All⟩
  let Cdeg : ℝ := max (max CdegFinite CdegLimit) CdegF9
  have hCdeg : 0 < Cdeg := by
    dsimp [Cdeg]
    exact lt_of_lt_of_le hCdegFinite (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨Cdeg, hCdeg, ?_⟩
  intro hn d hTeq Θ hΘ hΘb hΘQ D hD c hc Cen F R _h30 W hW H ns ν hpositive
    wt w ms hnegative
  have h30app : PParabolic.Perron.Internal.Resolutivity.Argument.C30ApplicationInput p n Cen Cst F R := _h30
  have hfiniteData := hfiniteAll hn d hTeq Θ hΘ hΘb hΘQ D hD c hc Cen F R h30app
    W hW H ns ν hpositive wt w ms hnegative
  rcases hfiniteData with ⟨CsingFinite, hCsingFinite, hfiniteJ⟩
  have hlimitData := hlimitAll hn d hTeq Θ hΘ hΘb hΘQ D hD c hc Cen F R h30app
    W hW H ns ν hpositive wt w ms hnegative
  rcases hlimitData with ⟨CsingLimit, hCsingLimit, hlimitJ⟩
  have hF9 := hF9All hn d hTeq Θ hΘ hΘb hΘQ D hD c hc Cen F R h30app
    W hW H ns ν hpositive wt w ms hnegative
  have hlsc := PParabolic.Perron.Internal.Resolutivity.Argument.paired_lsc_supplied p n Cst T hCst hT hn d hTeq Θ hΘ hΘb hΘQ D hD c hc
    Cen F R h30app W hW H ns ν hpositive wt w ms hnegative
  let Csing : ℝ := max CsingFinite CsingLimit
  have hCsing : 0 < Csing := lt_of_lt_of_le hCsingFinite (le_max_left _ _)
  have hdegFinite : CdegFinite ≤ Cdeg := by
    dsimp [Cdeg]
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hdegLimit : CdegLimit ≤ Cdeg := by
    dsimp [Cdeg]
    exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hdegF9 : CdegF9 ≤ Cdeg := by
    dsimp [Cdeg]
    exact le_max_right _ _
  have hfiniteFinal : ∀ j m,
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
        Cdeg * Real.rpow (PParabolic.Perron.Internal.Resolutivity.Argument.sourceFluxErrorNorm aj a v herr) p.conjugate) := by
    intro j m
    rcases hfiniteJ j m with ⟨hval, herr, hlo, hhi⟩
    refine ⟨hval, herr, ?_, ?_⟩
    · intro hp
      have hsquare : 0 ≤ (PParabolic.Perron.Internal.Resolutivity.Argument.sourceFluxErrorNorm
          (PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns j) (PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H)
          (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).2 herr) ^ 2 := sq_nonneg _
      have hconst := mul_le_mul_of_nonneg_right (le_max_left CsingFinite CsingLimit) hsquare
      exact (hlo hp).trans hconst
    · intro hp
      have hbase : 0 ≤ PParabolic.Perron.Internal.Resolutivity.Argument.sourceFluxErrorNorm
          (PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns j) (PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H)
          (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).2 herr := by
        dsimp [PParabolic.Perron.Internal.Resolutivity.Argument.sourceFluxErrorNorm]
        exact ENNReal.toReal_nonneg
      have hpow : 0 ≤ Real.rpow (PParabolic.Perron.Internal.Resolutivity.Argument.sourceFluxErrorNorm
          (PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns j) (PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H)
          (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).2 herr) p.conjugate :=
        Real.rpow_nonneg hbase _
      have hconst := mul_le_mul_of_nonneg_right hdegFinite hpow
      exact (hhi hp).trans hconst
  have hlimitFinal : ∀ j,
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
        Cdeg * Real.rpow (PParabolic.Perron.Internal.Resolutivity.Argument.limitFluxErrorNorm aj a w herr) p.conjugate) := by
    intro j
    rcases hlimitJ j with ⟨hval, herr, hlo, hhi⟩
    refine ⟨hval, herr, ?_, ?_⟩
    · intro hp
      have hsquare : 0 ≤ (PParabolic.Perron.Internal.Resolutivity.Argument.limitFluxErrorNorm
          (PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns j) (PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H) w herr) ^ 2 :=
        sq_nonneg _
      have hconst := mul_le_mul_of_nonneg_right (le_max_right CsingFinite CsingLimit) hsquare
      exact (hlo hp).trans hconst
    · intro hp
      have hbase : 0 ≤ PParabolic.Perron.Internal.Resolutivity.Argument.limitFluxErrorNorm
          (PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns j) (PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H) w herr := by
        dsimp [PParabolic.Perron.Internal.Resolutivity.Argument.limitFluxErrorNorm]
        exact ENNReal.toReal_nonneg
      have hpow : 0 ≤ Real.rpow (PParabolic.Perron.Internal.Resolutivity.Argument.limitFluxErrorNorm
          (PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns j) (PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H) w herr)
          p.conjugate := Real.rpow_nonneg hbase _
      have hconst := mul_le_mul_of_nonneg_right hdegLimit hpow
      exact (hhi hp).trans hconst
  refine ⟨Csing, hCsing, ?_⟩
  exact ⟨hfiniteFinal, hlimitFinal, hlsc.1, hlsc.2, hF9.1, hF9.2⟩

end Wiener.Resolutivity.Argument
end
