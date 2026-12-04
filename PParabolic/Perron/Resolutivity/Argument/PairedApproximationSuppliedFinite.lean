/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- Apply the stability estimates to the supplied source-family witnesses. -/
module
import PParabolic.Perron.Resolutivity.Argument.FCorrectionInterface
public import PParabolic.Perron.Resolutivity.Argument.PairedApproximationBasicHelpers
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
open MeasureTheory Wiener
open Wiener.Resolutivity.Obstacle
open scoped ENNReal Topology

theorem _root_.PParabolic.Perron.Internal.Resolutivity.Argument.paired_supplied_finite (p : PParabolic.Exponent) (n : ℕ) (Cst T : ℝ)
    (hCst : 0 < Cst) (_hT : 0 < T) :
    ∃ Cdeg : ℝ, 0 < Cdeg ∧
    ∀ (_hn : 1 ≤ n) (d : PParabolic.ShiftedObstacleData n p) (_hTeq : d.T = T)
      (Θ : Set (PParabolic.Space n × ℝ)) (_hΘ : IsOpen Θ) (_hΘb : Bornology.IsBounded Θ)
      (_hΘQ : closure Θ ⊆ d.Q) (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d)
      (_hD : PParabolic.Perron.Internal.Resolutivity.Argument.boundarySourceAdmissible d D) (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d)
      (_hc : PParabolic.Perron.Internal.Resolutivity.Argument.initialCorrectionChoicesBody d Θ D c) (Cen : ℝ)
      (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
      (_h30 : PParabolic.Perron.Internal.Resolutivity.Argument.C30ApplicationInput p n Cen Cst F R)
      (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d) (_hW : W = PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F)
      (H : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ns : ℕ → ℕ) (ν : PParabolic.Perron.Internal.Resolutivity.Argument.SourceReactionFamily d)
      (_hpositive : PParabolic.Perron.Internal.Resolutivity.Argument.positiveSourceBody d Θ D c W H ns ν)
      (wt : ℕ → PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (w : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ms : ℕ → ℕ)
      (_hnegative : PParabolic.Perron.Internal.Resolutivity.Argument.negativeSourceBody d Θ D c W H ns wt w ms),
      ∃ Csing : ℝ, 0 < Csing ∧ ∀ j m,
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
  let Cdeg := max T 1 * Cst
  have hCdeg : 0 < Cdeg :=
    mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hCst
  refine ⟨Cdeg, hCdeg, ?_⟩
  intro hn d hTeq Θ hΘ hΘb hΘQ D hD c hc Cen F R h30 W hW H ns ν hpositive
    wt w ms hnegative
  subst W
  rcases hpositive with ⟨_, _, _, _, _, _, _, _, _, _, hbackground, _, _⟩
  rcases hbackground with ⟨_, ⟨Bseq, hBseq, hBseqNorm⟩⟩
  rcases hnegative with
    ⟨_, hsections, _, _, hnegativeLimit, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rcases hnegativeLimit with ⟨_, _, hLpAll, _, _⟩
  have hLp2 := hLpAll 2 (by norm_num) (by norm_num)
  by_cases hpLow : p.val ≤ 2
  · let K : ℝ := ‖c.q.val‖
    let B : ℝ := Bseq + ‖PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H‖
    have hK : 0 ≤ K := norm_nonneg _
    have hB : 0 ≤ B := add_nonneg hBseq (norm_nonneg _)
    obtain ⟨C0, hC0, hstable⟩ := h30.1.2.2.1 hpLow
      (PParabolic.Perron.Internal.Resolutivity.Argument.sourceGeometryOfData d) K B hK hB
    refine ⟨max T 1 * C0,
      mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hC0, ?_⟩
    intro j m
    let u := (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F) H ns j m).1
    let v := (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F) H ns j m).2
    let aj := PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F) ns j
    let a := PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H
    let hval : MemLp (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue u z - PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue v z)
        2 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := (hLp2.1 j m).sub (hLp2.2.1 m)
    have herr : MemLp (PParabolic.Perron.Internal.Resolutivity.Argument.sourceFluxError aj a v) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
      PParabolic.Perron.Internal.Resolutivity.Argument.sourceFluxError_memLp aj a v
    refine ⟨hval, herr, ?_, ?_⟩
    · intro _hp
      rcases hsections j m with ⟨hsecU, hpathU, hsecV, hpathV⟩
      let d' := PParabolic.Perron.Internal.Resolutivity.Argument.withObstacleAndForce d c.q (c.ψ (ns m))
      let data := PParabolic.Perron.Internal.Resolutivity.Argument.sourceDatumOfData d'
      have hq : ‖data.q‖ ≤ K := by
        dsimp [K, data, PParabolic.Perron.Internal.Resolutivity.Argument.sourceDatumOfData, d', PParabolic.Perron.Internal.Resolutivity.Argument.withObstacleAndForce]
        exact le_rfl
      have hnormAj : ‖aj‖ ≤ Bseq := by
        simpa [aj, PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt, PParabolic.Perron.Internal.Resolutivity.Argument.backgroundSequence, PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt] using hBseqNorm j
      have hnormAB : ‖aj‖ + ‖a‖ ≤ B := by
        dsimp [B, a]
        exact add_le_add hnormAj le_rfl
      have hst0 := hstable (PParabolic.Perron.Internal.Resolutivity.Argument.sourceDatumOfData d') hq aj a hnormAB
      have hst :
          (⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, ‖u.path t - v.path t‖ ^ (2 : ℕ)) +
            ‖PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u - PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient v‖ ^ (2 : ℕ) ≤
              C0 * ‖PParabolic.Perron.Internal.Resolutivity.Argument.sourceFluxLp aj a v‖ ^ 2 := by
        convert hst0 using 1 <;> rfl
      have hflux := PParabolic.Perron.Internal.Resolutivity.Argument.sourceFluxErrorNorm_eq_sourceFluxLp_norm aj a v herr
      have hst' :
          (⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, ‖u.path t - v.path t‖ ^ (2 : ℕ)) +
            ‖PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u - PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient v‖ ^ (2 : ℕ) ≤
              C0 * (PParabolic.Perron.Internal.Resolutivity.Argument.sourceFluxErrorNorm aj a v herr) ^ 2 := by
        rw [hflux]
        exact hst
      have hbound := PParabolic.Perron.Internal.Resolutivity.Argument.pair_low_estimate T C0 (PParabolic.Perron.Internal.Resolutivity.Argument.sourceFluxErrorNorm aj a v herr)
        hTeq u v hval hsecU hpathU hsecV hpathV hst'
      simpa [max_mul] using hbound
    · intro hpHigh
      exact False.elim (not_lt_of_ge hpLow hpHigh)
  · have hpHigh : 2 < p.val := lt_of_not_ge hpLow
    have hstable := h30.1.2.2.2 hpHigh
    refine ⟨Cdeg, hCdeg, ?_⟩
    intro j m
    let u := (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F) H ns j m).1
    let v := (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F) H ns j m).2
    let aj := PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F) ns j
    let a := PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H
    let hval : MemLp (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue u z - PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue v z)
        2 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := (hLp2.1 j m).sub (hLp2.2.1 m)
    have herr : MemLp (PParabolic.Perron.Internal.Resolutivity.Argument.sourceFluxError aj a v) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
      PParabolic.Perron.Internal.Resolutivity.Argument.sourceFluxError_memLp aj a v
    refine ⟨hval, herr, ?_, ?_⟩
    · intro hpLow'
      exact False.elim (hpLow hpLow')
    · intro _hpHigh'
      rcases hsections j m with ⟨hsecU, hpathU, hsecV, hpathV⟩
      let d' := PParabolic.Perron.Internal.Resolutivity.Argument.withObstacleAndForce d c.q (c.ψ (ns m))
      let data := PParabolic.Perron.Internal.Resolutivity.Argument.sourceDatumOfData d'
      have hst0 := hstable (PParabolic.Perron.Internal.Resolutivity.Argument.sourceGeometryOfData d') data aj a
      have hst :
          (⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, ‖u.path t - v.path t‖ ^ (2 : ℕ)) +
            Real.rpow ‖PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u - PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient v‖ p.val ≤
              Cst * Real.rpow ‖PParabolic.Perron.Internal.Resolutivity.Argument.sourceFluxLp aj a v‖ p.dual.val := by
        convert hst0 using 1 <;> rfl
      have hflux := PParabolic.Perron.Internal.Resolutivity.Argument.sourceFluxErrorNorm_eq_sourceFluxLp_norm aj a v herr
      have hst' :
          (⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, ‖u.path t - v.path t‖ ^ (2 : ℕ)) +
            Real.rpow ‖PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u - PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient v‖ p.val ≤
              Cst * Real.rpow (PParabolic.Perron.Internal.Resolutivity.Argument.sourceFluxErrorNorm aj a v herr) p.conjugate := by
        rw [hflux]
        simpa only [PParabolic.Exponent.dual_val] using hst
      have hbound := PParabolic.Perron.Internal.Resolutivity.Argument.pair_high_estimate T Cst (PParabolic.Perron.Internal.Resolutivity.Argument.sourceFluxErrorNorm aj a v herr)
        hTeq u v hval hsecU hpathU hsecV hpathV hst'
      simpa [Cdeg, max_mul] using hbound

end Wiener.Resolutivity.Argument
end
