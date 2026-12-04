/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.IntrinsicOneStepReduction
public import PParabolic.Regularity.Degenerate.SeparatorNegativeMoments
public import PParabolic.Regularity.Degenerate.ExponentialSupersolutionTransport
public import PParabolic.Regularity.Degenerate.LogarithmicBandsReceiver
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Degenerate
end Wiener.LocalEnergy.Degenerate

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Wiener.LocalEnergy.Degenerate
/-- For every density fraction in `(0,1)`, some positive time and level constants
give a later lower bound for each bounded nonnegative weak supersolution with
the stated local energy paths, initial trace, and positive initial density. -/
theorem _root_.PParabolic.expansion_of_positivity {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∀ δ : ℝ, δ ∈ Ioo 0 1 → ∃ T μ : ℝ, 0 < T ∧ 0 < μ ∧
    ∀ (N : ℝ), 0 < N → ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
    PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo 0 (N^(2-p.val)*T) ⊆ U →
    ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
    PParabolic.IsWeakSupersolutionWith p U u G →
    (∀ᵐ z ∂volume.restrict U, 0 ≤ u z) → MemLp u ∞ (volume.restrict U) →
    PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp)
      (PParabolic.euclideanBall 4) 0 (N^(2-p.val)*T) u G →
    (∀ r : ℝ, 0 < r → r < 4 →
      MemLp (fun x => u (x,0)) 2 (volume.restrict (PParabolic.euclideanBall (n := n) r)) ∧
      Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
        ∫⁻ a in Ioo 0 h, eLpNorm (fun x => u (x,a)-u (x,0)) 2
          (volume.restrict (PParabolic.euclideanBall (n := n) r))) (𝓝[>] 0) (𝓝 0)) →
    ENNReal.ofReal δ * volume (PParabolic.euclideanBall (n := n) 1) ≤
      volume {x : PParabolic.Space n | x ∈ PParabolic.euclideanBall 1 ∧ N < u (x,0)} →
    ∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall (n := n) 2 ×ˢ
      Ioo (N^(2-p.val)*T/2) (N^(2-p.val)*T)), μ*N ≤ u z := by
  obtain ⟨Cn, hCn, hBands⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_band_receiver_and_inverse_clock_chain (n := n) hn
  obtain ⟨J, centers, radii, tops, η, Cvol, cp, Ccut, Cenergy,
      hJ, hη, hCvol, hcp, hCcut, hCenergy, _hgeo, _htops, _hcover,
      _hreceiver, hBandsδ⟩ := hBands p hp
  intro δ hδ
  obtain ⟨C, c, c1, ν, κ, M0, hC, hc, hc1, hν, hκ, hκeq, hM0, hDepth⟩ :=
    hBandsδ δ hδ
  obtain ⟨_hPoincare, hDepth⟩ := hDepth
  obtain ⟨_hTid, hTD, hμ, _hplace4, _hplace2, _hsmallDepth, hForN⟩ :=
    hDepth M0 (le_rfl)
  let k : ℕ → ℝ := fun j => (2:ℝ)^(-(j:ℝ))
  let Tband : ℝ := 2*(k M0)^(2-p.val)
  let Qκ : ℝ → ℝ := fun r => (Real.exp (κ*(p.val-2)*r)-1)/(κ*(p.val-2))
  let S0 : ℝ := cp*δ^(p.val+1)
  let Tδ : ℝ := S0+Qκ (c^(2-p.val)*7*Tband/2)
  let μ : ℝ := c*(2:ℝ)^(-(M0:ℝ)-1)*Real.exp (-κ*c^(2-p.val)*7*Tband/2)
  change 2 ≤ Tδ at hTD
  change 0 < μ at hμ
  have hTδ : 0 < Tδ := by linarith
  refine ⟨Tδ, μ, hTδ, hμ, ?_⟩
  intro N hN U hU hcontain u G hu hnon hbound henergy hzero hdonor
  let L : ℝ := N^(2-p.val)
  let un : PParabolic.Space n × ℝ → ℝ := fun z => u (z.1,L*z.2)/N
  let Gn : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => N⁻¹ • G (z.1,L*z.2)
  obtain ⟨hUnopen, hUnbox, hunraw, hunnon, hunbounded, hunpaths,
      hunzero, huntrace, hunfull, hdonorEq, hreceiver⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.one_step_intrinsic_reduction hn p hp N Tδ hN hTδ U hU hcontain
      u G hu hnon hbound henergy hzero
  have hUnbox1 : PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo 0 (1^(2-p.val)*Tδ) ⊆
      (fun z : PParabolic.Space n × ℝ => (z.1,L*z.2)) ⁻¹' U := by
    simpa only [Real.one_rpow, one_mul] using hUnbox
  have hDonorNorm : ENNReal.ofReal δ*volume (PParabolic.euclideanBall (n := n) 1) ≤
      volume {x : PParabolic.Space n | x ∈ PParabolic.euclideanBall 1 ∧ 1 < un (x,0)} := by
    rw [hdonorEq]
    exact hdonor
  have hslice : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.euclideanBall (n := n) 3) un 0 1 := by
    simpa only [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice, zero_add, one_mul] using
      hunzero 3 (by norm_num) (by norm_num)
  have hBandResult := hForN 1 (by norm_num) _ hUnopen hUnbox1 un Gn
    hunraw hunnon hunbounded hslice hDonorNorm
  rcases hBandResult with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hNormalOrder, _, _⟩
  have hNormalOrder' : ∀ᵐ z ∂volume.restrict
      (PParabolic.euclideanBall (n := n) 2 ×ˢ Ioo (Tδ/2) Tδ), μ ≤ un z := by
    simpa only [Real.one_rpow, one_mul, mul_one] using hNormalOrder
  exact (hreceiver μ).mp hNormalOrder'
end Wiener.LocalEnergy.Degenerate
