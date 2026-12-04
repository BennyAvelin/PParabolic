/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Elliptic.LocalEnergy.Degenerate.TailDecay
public import PParabolic.Elliptic.LocalEnergy.Degenerate.TailDecayEnergyTesting
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Degenerate
end Wiener.LocalEnergy.Degenerate
namespace Wiener.LocalEnergy.Degenerate.OriginalTailZeroLateralData
end Wiener.LocalEnergy.Degenerate.OriginalTailZeroLateralData


@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

namespace Wiener.LocalEnergy.Degenerate
open Wiener.Evolution Wiener.Replacement Wiener.LocalEnergy.Weak Wiener.LocalEnergy.Singular

/-- Assuming the original zero-lateral data (`hsource`), the p<2 solution
vanishes after a finite time on every interior horizon. The start time is any
time after `c`, and the torsion radius may be any radius outside the source ball. -/
private theorem OriginalTailZeroLateralData.singular_finite_horizon_extinction
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpLow : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val) (hpSingular : p.val < 2)
    (R R₁ c a : ℝ) (hR : 0 < R) (hRR₁ : R < R₁)
    (f : PParabolic.Space n × ℝ → ℝ)
    (hsource : PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.OriginalTailZeroLateralData hn p R c a f)
    (b T : ℝ) (hcb : c < b) (hbt : b < T) :
    let tExt : ℝ := b + R₁ ^ PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p *
      (a / (R₁ ^ PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p - R ^ PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p)) ^ (2 - p.val) /
        ((2 - p.val) * PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad n p)
    ∃ u₀ : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) R),
    ∃ uPath : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) R) b T,
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R)
        (PParabolic.Regularity.LocalEnergy.Singular.Lower.embedding_threshold n hn p hpLow)
        hbt u₀ (fun _ _ _ => 0) uPath ∧
      (∀ᵐ t ∂volume.restrict (Ioo b T), ∀ ht : t ∈ Ioo b T,
        (fun x : PParabolic.Space n => f (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
          (PParabolic.FunctionSpaces.Evolution.HPath.interior uPath ⟨t,ht.1,ht.2⟩ : PParabolic.Space n → ℝ)) ∧
      ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, tExt ≤ t.val → uPath t = 0 := by
  intro tExt
  have hpEnergy : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val :=
    PParabolic.Regularity.LocalEnergy.Singular.Lower.embedding_threshold n hn p hpLow
  have ha : 0 ≤ a := PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.tail_source_amplitude_nonneg hn p R c a hR f hsource
  have hdata := PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.OriginalTailZeroLateralData.toEvolutionHorizonData
    hn p R c a hR hpEnergy f hsource
  rcases hdata b hcb with ⟨u₀, hu₀, hHorizons⟩
  rcases hHorizons T hbt with ⟨uPath, hsol, hraw⟩
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall (n := n) R
  let K : ℝ := PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad n p
  let Tpower : ℝ := PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p
  let Mp : ℝ := R₁ ^ Tpower
  let gap : ℝ := Mp - R ^ Tpower
  let A : ℝ := a / gap
  have hR₁ : 0 < R₁ := lt_trans hR hRR₁
  have hM : 0 < Mp := by dsimp [Mp]; exact Real.rpow_pos_of_pos hR₁ _
  have hgap : 0 < gap := by
    dsimp [gap, Mp, Tpower]
    exact sub_pos.mpr (Real.rpow_lt_rpow hR.le hRR₁
      (lt_trans zero_lt_one (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower_gt_one p)))
  have hK : 0 < K := by dsimp [K]; exact PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad_pos hn p
  have hA : 0 ≤ A := by dsimp [A]; exact div_nonneg ha hgap.le
  have hExt : tExt = b + Mp * A ^ (2 - p.val) / ((2-p.val)*K) := by
    dsimp [tExt, Mp, A, gap, Tpower, K]
  have hBzero (t : ℝ) (ht : tExt ≤ t) :
      PParabolic.Elliptic.Internal.LocalEnergy.Singular.singularTailAmplitude hn p hpSingular R R₁ a b hR hRR₁ ha t = 0 := by
    have hz := PParabolic.Regularity.Internal.LocalEnergy.Singular.singularAmplitude_zero_after p hpSingular Mp K A hM hK hA b t
      (by rw [hExt] at ht; exact ht)
    simpa [PParabolic.Elliptic.Internal.LocalEnergy.Singular.singularTailAmplitude, Mp, K, A, gap, Tpower] using hz
  have hcomp := PParabolic.Elliptic.Internal.LocalEnergy.Singular.original_singular_torsion_comparison_arbitrary_radius
    hn p hpSingular hpEnergy R R₁ a b T hR hRR₁ ha hbt u₀ uPath hsol hu₀
  have hreaction : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T 0 (fun _ _ _ => (0 : ℝ)) := by
    refine ⟨⟨fun _ => measurable_const.nullMeasurable,
      Eventually.of_forall fun _ => continuous_const⟩, ?_⟩
    exact Eventually.of_forall fun _ => ⟨fun _ => by simp, antitone_const⟩
  have hnonneg := PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution.interval_invariant hpEnergy hbt hreaction
    hsol hu₀ (Eventually.of_forall fun _ => le_rfl) (Eventually.of_forall fun _ => le_rfl)
  refine ⟨u₀, uPath, hsol, hraw, ?_⟩
  intro t ht
  apply Lp.ext
  filter_upwards [hcomp t, hnonneg t,
    Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with x hle hge hz
  have hle' : uPath t x ≤ 0 := by
    rw [hBzero t ht] at hle
    simpa [PParabolic.Elliptic.Internal.LocalEnergy.Singular.singularTailAmplitude] using hle
  have hge' : 0 ≤ uPath t x := hge.1
  exact (le_antisymm hle' hge').trans hz.symm

private theorem OriginalTailZeroLateralData.full_tail_decay_at_radius
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpRange : 2 < p.val ∨
      (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2))
    (R R₁ c a : ℝ) (hR : 0 < R) (hRR₁ : R < R₁)
    (f : PParabolic.Space n × ℝ → ℝ)
    (hsource : PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.OriginalTailZeroLateralData hn p R c a f) :
    ∃ V : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn V (PParabolic.euclideanBall (n := n) R ×ˢ Ioi c) ∧
      V =ᵐ[volume.restrict (PParabolic.euclideanBall (n := n) R ×ˢ Ioi c)] f ∧
      Tendsto (fun t : ℝ => sSup ((fun x : PParabolic.Space n => V (x,t)) ''
        PParabolic.euclideanBall (n := n) R)) atTop (𝓝 0) := by
  have ha : 0 ≤ a := PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.tail_source_amplitude_nonneg hn p R c a hR f hsource
  let sourceData := hsource
  rcases sourceData with ⟨G, hlocal, hgrad, heq, hbound, _hprofiles⟩
  let hf : PParabolic.IsWeakSolution p (PParabolic.euclideanBall (n := n) R ×ˢ Ioi c) f :=
    ⟨hlocal, G, hgrad, heq⟩
  rcases hpRange with hpDegenerate | ⟨hpLow, hpSingular⟩
  · have hcrit : 2 * (n : ℝ) / ((n : ℝ) + 2) < 2 := by
      apply (div_lt_iff₀ (by positivity : 0 < (n : ℝ) + 2)).2
      nlinarith
    have hpEnergy : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val :=
      lt_trans hcrit hpDegenerate
    have hdata := PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.OriginalTailZeroLateralData.toEvolutionHorizonData
      hn p R c a hR hpEnergy f hsource
    exact PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.original_degenerate_tail_sup_tendsto_zero_from_evolution_horizons
      hn p hpDegenerate hpEnergy R R₁ c a hR hRR₁ ha f hf hbound hdata
  · have hpEnergy : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val :=
      PParabolic.Regularity.LocalEnergy.Singular.Lower.embedding_threshold n hn p hpLow
    have hdata := PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.OriginalTailZeroLateralData.toEvolutionHorizonData
      hn p R c a hR hpEnergy f hsource
    exact PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.original_singular_tail_sup_tendsto_zero_from_evolution_horizons
      hn p hpLow hpSingular R R₁ c a hR hRR₁ ha f hf hbound hdata

/-- Assuming the original zero-lateral data (`hsource`), the full tail-decay
conclusion holds with an auxiliary torsion radius strictly outside the original
ball. -/
theorem _root_.PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.OriginalTailZeroLateralData.full_tail_decay
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpRange : 2 < p.val ∨
      (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2))
    (R c a : ℝ) (hR : 0 < R)
    (f : PParabolic.Space n × ℝ → ℝ)
    (hsource : PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.OriginalTailZeroLateralData hn p R c a f) :
    ∃ V : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn V (PParabolic.euclideanBall (n := n) R ×ˢ Ioi c) ∧
      V =ᵐ[volume.restrict (PParabolic.euclideanBall (n := n) R ×ˢ Ioi c)] f ∧
      Tendsto (fun t : ℝ => sSup ((fun x : PParabolic.Space n => V (x,t)) ''
        PParabolic.euclideanBall (n := n) R)) atTop (𝓝 0) := by
  have hR₁ : R < R + 1 := by linarith
  exact Wiener.LocalEnergy.Degenerate.OriginalTailZeroLateralData.full_tail_decay_at_radius
    hn p hpRange R (R+1) c a hR hR₁ f hsource

end Wiener.LocalEnergy.Degenerate
end
