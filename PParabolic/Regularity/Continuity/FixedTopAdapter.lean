/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Continuity.General.RegularityBackEnd
import PParabolic.Analysis.Geometry.EuclideanBall
import PParabolic.Regularity.Continuity.IntrinsicOscillationContraction
import PParabolic.Regularity.Continuity.IterationGeometry
import PParabolic.Regularity.Continuity.IterationStep
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Regularity
end Wiener.Resolutivity.Regularity

public section
noncomputable section

open Set MeasureTheory Wiener Wiener.LocalEnergy.Weak
open scoped ENNReal Topology

namespace Wiener.Resolutivity.Regularity

private theorem fixedTopIntervals_with_clock_identities_of_dr9_iteration_step
    {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent) :
    ∃ KD beta theta sigma q K : ℝ,
      (0 < KD ∧ beta ∈ Ioo 0 1 ∧ theta ∈ Ioo 0 1 ∧
        (∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
          ∀ u : PParabolic.Space n × ℝ → ℝ, PParabolic.IsWeakSolution p U u →
          ∀ (y : PParabolic.Space n) (e m r omega : ℝ), 0 < r → 0 < omega →
            let H : ℝ := KD * omega^(2-p.val) * r^p.val
            (closure {x : PParabolic.Space n | ‖x-y‖ < 16*r} ×ˢ Icc (e-H) e ⊆ U) →
            (∀ᵐ z ∂volume.restrict
              ({x : PParabolic.Space n | ‖x-y‖ < 16*r} ×ˢ Ioo (e-H) e),
              m ≤ u z ∧ u z ≤ m+omega) →
            ∃ m' : ℝ, ∀ᵐ z ∂volume.restrict
              ({x : PParabolic.Space n | ‖x-y‖ < 2*r} ×ˢ Ioo (e-beta*H) e),
              m' ≤ u z ∧ u z ≤ m' + theta*omega) ∧
        (∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
          ∀ u : PParabolic.Space n × ℝ → ℝ, PParabolic.IsWeakSolution p U u →
          ∀ (y : PParabolic.Space n) (e m r omega : ℝ), 0 < r → 0 < omega →
            let H : ℝ := KD * omega^(2-p.val) * r^p.val
            (closure {x : PParabolic.Space n | ‖x-y‖ < 16*r} ×ˢ Icc (e-H) e ⊆ U) →
            (∀ᵐ z ∂volume.restrict
              ({x : PParabolic.Space n | ‖x-y‖ < 16*r} ×ˢ Ioo (e-H) e), u z=m) →
            ∀ᵐ z ∂volume.restrict
              ({x : PParabolic.Space n | ‖x-y‖ < 2*r} ×ˢ Ioo (e-beta*H) e), u z=m)) ∧
      (0 < sigma ∧ sigma < (1/(2*Real.sqrt (n:ℝ)))/4 ∧ 8*sigma < 1 ∧
        theta^(2-p.val)*sigma^p.val < min beta (1/2) ∧
        theta^(2-p.val)*sigma^p.val < beta ∧
        theta^(2-p.val)*sigma^p.val < 1/2 ∧
        q=p.val+(2-p.val)*Real.log theta/Real.log sigma ∧ 1<q ∧
        K=KD*(1/(2*Real.sqrt (n:ℝ)))^p.val ∧ 0<K ∧
        ∀ (R0 omega0 top : ℝ) (x0 : PParabolic.Space n), 0<R0 → 0<omega0 →
          let R := fun j : ℕ => sigma^j*R0
          let omega := fun j : ℕ => theta^j*omega0
          let H := fun j : ℕ => K*(omega j)^(2-p.val)*(R j)^p.val
          let rho := theta^(2-p.val)*sigma^p.val
          let B := fun r : ℝ => {x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < r}
          (∀ j : ℕ,
            H j = H 0*rho^j ∧
            H j = H 0*(theta^(2-p.val)*sigma^p.val)^j ∧
            H j = H 0*(R j/R0)^q ∧
            H j = H 0*sigma^((j:ℝ)*q)) ∧
          ∀ U : Set (PParabolic.Space n × ℝ), IsOpen U →
          closure (B (8*R0)) ×ˢ Icc (top-H 0) top ⊆ U →
          ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
          PParabolic.Regularity.LocalEnergy.Weak.Raw.IsHomogeneousOn p U u G →
          (∀ᵐ z ∂volume.restrict U, |u z| ≤ omega0/2) →
          ∀ j, ∃ l h : ℝ, h-l=omega j ∧
            (j=0 → l=-omega0/2 ∧ h=omega0/2) ∧
            ∀ᵐ z ∂volume.restrict (B (8*R j) ×ˢ Ioo (top-H j) top),
              l ≤ u z ∧ u z ≤ h) := by
  have hStep := PParabolic.Regularity.Internal.Resolutivity.Regularity.exists_intrinsic_interval_step (n := n) p hn
  rcases hStep with ⟨KD', beta', theta', sigma', q', K', hDR9Data, hGeometryData, hMain⟩
  rcases hDR9Data with ⟨hKD', hbeta', htheta', hDR9Bound', hDR9Zero'⟩
  rcases hGeometryData with ⟨hsigma', hsigmac', hsigma8', hdecay', hq', hqpos', hK', hGeo'⟩
  have hdecayBeta : theta'^(2-p.val)*sigma'^p.val < beta' :=
    lt_of_lt_of_le hdecay' (min_le_left _ _)
  have hdecayHalf : theta'^(2-p.val)*sigma'^p.val < (1/2:ℝ) :=
    lt_of_lt_of_le hdecay' (min_le_right _ _)
  have hcpos' : 0 < (1/(2*Real.sqrt (n:ℝ))) := by positivity
  have hKpos' : 0 < K' := by
    rw [hK']
    exact mul_pos hKD' (Real.rpow_pos_of_pos hcpos' _)
  refine ⟨KD', beta', theta', sigma', q', K',
    ⟨hKD', hbeta', htheta', hDR9Bound', hDR9Zero'⟩, ?_⟩
  refine ⟨hsigma', hsigmac', hsigma8', hdecay', hdecayBeta, hdecayHalf,
    hq', hqpos', hK', hKpos', ?_⟩
  intro R0 omega0 top x0 hR0 homega0
  dsimp only
  let R : ℕ → ℝ := fun j => sigma'^j*R0
  let omega : ℕ → ℝ := fun j => theta'^j*omega0
  let H : ℕ → ℝ := fun j => K'*(omega j)^(2-p.val)*(R j)^p.val
  let B : ℝ → Set (PParabolic.Space n) := fun r => {x | PParabolic.spatialLength (x-x0) < r}
  refine ⟨?_, ?_⟩
  · intro j
    have hClock := (hGeo' R0 omega0 top x0 hR0 homega0).1 j
    rcases hClock with ⟨hDecayClock, hLogClock⟩
    have hRratio : R j / R0 = sigma'^j := by
      dsimp [R]
      field_simp [ne_of_gt hR0]
    have hpow (j : ℕ) : (sigma'^j : ℝ)^q' = sigma'^((j:ℝ)*q') := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hsigma')]
    refine ⟨hDecayClock, hDecayClock, ?_, hLogClock⟩
    calc
      H j = H 0*sigma'^((j:ℝ)*q') := hLogClock
      _ = H 0*(sigma'^j)^q' := by rw [hpow]
      _ = H 0*(R j/R0)^q' := by rw [hRratio]
  · intro U hU hOuter u G hRaw hBound j
    have hSourceSubset :
        (B (8*R0) ×ˢ Ioo (top-H 0) top) ⊆ U := by
      intro z hz
      apply hOuter
      exact ⟨subset_closure hz.1, ⟨hz.2.1.le, hz.2.2.le⟩⟩
    have hCurrent : ∀ᵐ z ∂volume.restrict
        (B (8*R0) ×ˢ Ioo (top-H 0) top),
        -omega0/2 ≤ u z ∧ u z ≤ (-omega0/2)+omega0 := by
      have hBound' := hBound.filter_mono
        (ae_mono (Measure.restrict_mono hSourceSubset le_rfl))
      filter_upwards [hBound'] with z hz
      have hz' := abs_le.mp hz
      exact ⟨by nlinarith [hz'.1], by nlinarith [hz'.2]⟩
    have hOuter' : closure {x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < 8*R0} ×ˢ
        Icc (top-K'*omega0^(2-p.val)*R0^p.val) top ⊆ U := by
      simpa only [B, H, omega, R, pow_zero, one_mul] using hOuter
    have hCurrent' : ∀ᵐ z ∂volume.restrict
        ({x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < 8*R0} ×ˢ
          Ioo (top-K'*omega0^(2-p.val)*R0^p.val) top),
        -omega0/2 ≤ u z ∧ u z ≤ (-omega0/2)+omega0 := by
      simpa only [B, H, omega, R, pow_zero, one_mul] using hCurrent
    have hResult := hMain U hU u G hRaw x0 top R0 omega0 (-omega0/2)
      hR0 homega0 hOuter' hCurrent'
    rcases hResult.2 with ⟨mseq, hmseq0, _hmseqWidth, N, hN, hGood⟩
    refine ⟨mseq j, mseq j + omega j, by ring, ?_, ?_⟩
    · intro hj0
      subst j
      constructor
      · simpa using hmseq0
      · calc
          mseq 0 + omega 0 = -omega0/2 + omega0 := by rw [hmseq0]; simp [omega]
          _ = omega0/2 := by ring
    · let S : Set (PParabolic.Space n × ℝ) := B (8*R j) ×ˢ Ioo (top-H j) top
      have hSopen : IsOpen S := by
        have hBopen : IsOpen (B (8*R j)) := by
          change IsOpen ((fun x : PParabolic.Space n => x-x0) ⁻¹' PParabolic.euclideanBall (8*R j))
          exact (PParabolic.Analysis.isOpen_euclideanBall (n := n) (8*R j)).preimage
            (continuous_id.sub continuous_const)
        simpa [S] using hBopen.prod isOpen_Ioo
      have hNae : ∀ᵐ z ∂volume.restrict S, z ∉ N := by
        apply ae_restrict_of_ae (s := S)
        rw [ae_iff]
        simpa using hN
      have hMem : ∀ᵐ z ∂volume.restrict S, z ∈ S := ae_restrict_mem hSopen.measurableSet
      filter_upwards [hNae, hMem] with z hzN hzS
      have hz := (hGood z hzN j).1 hzS
      exact ⟨hz.1, by simpa [omega] using hz.2⟩

theorem _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.fixedTopIntervals_of_dr9_iteration_step {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) : PParabolic.Regularity.Internal.LocalEnergy.Weak.fixedTopIntervals n p := by
  rcases Wiener.Resolutivity.Regularity.fixedTopIntervals_with_clock_identities_of_dr9_iteration_step hn p with
    ⟨KD, beta, theta, sigma, q, K,
      ⟨_hKD, _hbeta, htheta, _hDR9Bound, _hDR9Zero⟩,
      ⟨hsigma, _hsigmac, hsigma8, _hdecay, _hdecayBeta, hdecayHalf,
        hq, hqpos, _hK, hKpos, hBody⟩⟩
  refine ⟨K, theta, sigma, q, hKpos, htheta, hsigma, hsigma8,
    hdecayHalf, hq, hqpos, ?_⟩
  intro R0 omega0 top x0 hR0 homega0
  dsimp only
  intro U hU hOuter u G hRaw hBound j
  rcases (hBody R0 omega0 top x0 hR0 homega0).2 U hU hOuter u G hRaw hBound j with
    ⟨l, h, hwidth, _hInitial, hAE⟩
  exact ⟨l, h, hwidth, hAE⟩

end Wiener.Resolutivity.Regularity
