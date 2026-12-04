/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.Euclidean
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Function.L2Space
import PParabolic.FunctionSpaces.ParabolicSobolev.Data.Anchor
import PParabolic.FunctionSpaces.ParabolicSobolev.Data.MollifierTranslation
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Data
end Wiener.Resolutivity.Data


public section
noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Wiener.Resolutivity.Data

private theorem repDetail_sqrt_integral_eq_eLpNorm_toReal
    {n : ℕ} {f : PParabolic.Space n → ℝ}
    (hf : MemLp f 2 volume) :
    Real.sqrt (∫ x, |f x| ^ (2:ℝ) ∂volume) =
      (eLpNorm f 2 volume).toReal := by
  have hfiAbs : Integrable (fun x => |f x| ^ (2:ℝ)) volume := by
    have h := hf.integrable_norm_rpow (by norm_num) (by norm_num)
    have htwo : (2:ℝ≥0∞).toReal = (2:ℝ) := by norm_num
    simpa only [Real.norm_eq_abs, htwo] using h
  have hfi : Integrable (fun x => f x ^ 2) volume := by
    simpa only [Real.rpow_two, sq_abs] using hfiAbs
  have hsquare : (∫ x, f x ^ 2 ∂volume) = ‖hf.toLp f‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx]
    simp
  have hpower : (∫ x, |f x| ^ (2:ℝ) ∂volume) =
      (∫ x, f x ^ 2 ∂volume) := by
    apply integral_congr_ae
    filter_upwards [] with x
    rw [Real.rpow_two, sq_abs]
  rw [hpower, hsquare, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
  rw [Lp.norm_def]
  exact congrArg ENNReal.toReal (eLpNorm_congr_ae hf.coeFn_toLp)

/-- The every-shift essential translation bound has a unique Euclidean-Lipschitz
representative; an essential comparison with any continuous representative is
pointwise everywhere. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Resolutivity.Data.translation_lipschitz_representative {n : ℕ} (hn : 1 ≤ n)
    (u : PParabolic.Space n → ℝ) (hu : MemLp u 2 volume)
    (L : ℝ) (hL : 0 ≤ L)
    (hshift : ∀ y : PParabolic.Space n, ∀ᵐ x ∂volume,
      |u (x+y)-u x| ≤ L*PParabolic.spatialLength y) :
    ∃ ubar : PParabolic.Space n → ℝ,
      (∀ x y, |ubar x-ubar y| ≤ L*PParabolic.spatialLength (x-y)) ∧
      Continuous ubar ∧ ubar =ᵐ[volume] u ∧
      (∀ w : PParabolic.Space n → ℝ,
        (∀ x y, |w x-w y| ≤ L*PParabolic.spatialLength (x-y)) →
        Continuous w → w =ᵐ[volume] u → w = ubar) ∧
      (∀ v : PParabolic.Space n → ℝ, Continuous v → ∀ M : ℝ,
        (∀ᵐ x ∂volume, |u x-v x| ≤ M) →
        ∀ x, |ubar x-v x| ≤ M) := by
  have huOfReal : MemLp u (ENNReal.ofReal 2) volume := by
    simpa using hu
  let p₂ : PParabolic.Exponent := ⟨2, by norm_num⟩
  have hu₂ : MemLp u p₂.q volume := by
    simpa [p₂, PParabolic.Exponent.q] using huOfReal
  let mollified : ℕ → PParabolic.Space n → ℝ := fun k =>
    PParabolic.Analysis.Internal.SpatialLpMollification.smooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k) u
  have hmoll := PParabolic.FunctionSpaces.Internal.Resolutivity.Data.mollifier_translation_bounds u hu L hL hshift
  have hcont : ∀ k, Continuous (mollified k) := by
    intro k
    exact (PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_smooth p₂ hu₂
      (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k)).continuous
  have hLip : ∀ k x y, |mollified k x-mollified k y| ≤
      (⟨L,hL⟩ : NNReal)*PParabolic.spatialLength (x-y) := by
    intro k x y
    have hxy : y + (x-y) = x := by abel
    simpa only [mollified, hxy, NNReal.coe_mk] using
      hmoll.1 (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k) (x-y) y
  have hLp : ∀ k, MemLp (mollified k) (ENNReal.ofReal 2) volume := by
    intro k
    simpa [mollified, p₂, PParabolic.Exponent.q] using
      (PParabolic.Analysis.Internal.SpatialLpMollification.memLp_smooth p₂ hu₂
        (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k))
  have hseqRadius : Tendsto (fun k => PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k)
      atTop (Filter.comap (fun r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius => r.val)
        (nhdsWithin (0:ℝ) (Set.Ioi 0))) := by
    rw [Filter.tendsto_comap_iff]
    change Tendsto (fun k => (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k).val)
      atTop (𝓝 0 ⊓ Filter.principal (Set.Ioi (0:ℝ)))
    apply Filter.tendsto_inf.2
    constructor
    · exact PParabolic.Analysis.Internal.SpatialLpMollification.tendsto_sequenceRadius
    · apply Filter.tendsto_principal.2
      exact Filter.Eventually.of_forall fun k =>
        (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k).property
  have htwo : (2:ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  have hconv : Tendsto
      (fun k => eLpNorm (fun x => mollified k x-u x) 2 volume)
      atTop (𝓝 0) := by
    change Tendsto
      (fun k => eLpNorm (fun x =>
        PParabolic.Analysis.Internal.SpatialLpMollification.smooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k) u x-u x)
        2 volume) atTop (𝓝 0)
    exact hmoll.2.comp hseqRadius
  have hconvReal : Tendsto
      (fun k => eLpNorm (fun x => mollified k x-u x) (ENNReal.ofReal 2) volume)
      atTop (𝓝 0) := by
    simpa only [htwo] using hconv
  have hL2 : ∀ k, Real.sqrt (∫ x, |mollified k x| ^ (2:ℝ) ∂volume) ≤
      (eLpNorm u (ENNReal.ofReal 2) volume).toReal := by
    intro k
    rw [Wiener.Resolutivity.Data.repDetail_sqrt_integral_eq_eLpNorm_toReal (by simpa using hLp k)]
    have hnorm : (eLpNorm (mollified k) 2 volume).toReal =
        (eLpNorm (mollified k) (ENNReal.ofReal 2) volume).toReal := by
      congr 1
      norm_num
    rw [hnorm]
    apply (ENNReal.toReal_le_toReal (hLp k).eLpNorm_lt_top.ne
      huOfReal.eLpNorm_lt_top.ne).2
    simpa [mollified, p₂, PParabolic.Exponent.q] using
      (PParabolic.Analysis.Internal.SpatialLpMollification.eLpNorm_smooth_le p₂ hu₂
        (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k))
  have hanchor := PParabolic.FunctionSpaces.Internal.Resolutivity.Data.anchor_and_diagonal_limit hn mollified ⟨L,hL⟩
    (eLpNorm u (ENNReal.ofReal 2) volume).toReal hcont hLip hLp hL2
  rcases hanchor with ⟨_, _, _, _, _, hfinal⟩
  have huLocal : ∀ R : ℝ, 0 < R →
      MemLp u (ENNReal.ofReal 2)
        (volume.restrict (PParabolic.euclideanBall (n := n) R)) := by
    intro R hR
    exact huOfReal.restrict (PParabolic.euclideanBall (n := n) R)
  have hconvLocal : ∀ R : ℝ, 0 < R →
      Tendsto (fun k => eLpNorm (fun x => mollified k x-u x)
        (ENNReal.ofReal 2) (volume.restrict (PParabolic.euclideanBall (n := n) R)))
        atTop (𝓝 0) := by
    intro R hR
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0))
      hconvReal
      (Filter.Eventually.of_forall fun _ => bot_le)
      (Filter.Eventually.of_forall fun k =>
        eLpNorm_mono_measure _ Measure.restrict_le_self)
  rcases hfinal u huLocal hconvLocal with
    ⟨ubar, σ, hσ, hbarLip, hbarCont, _huniform, _hbarLocal,
      hbarEq, _hdiag, hunique, _hsequence⟩
  refine ⟨ubar, hbarLip, hbarCont, hbarEq, ?_, ?_⟩
  · intro w hwLip hwCont hwEq
    apply hunique w hwLip hwCont
    intro R hR
    apply (ae_restrict_iff' (PParabolic.Analysis.isOpen_euclideanBall (n := n) R).measurableSet).2
    filter_upwards [hwEq] with x hx
    intro _
    exact hx
  · intro v hv M hcompare
    have hcompareBar : ∀ᵐ x ∂volume, |ubar x-v x| ≤ M := by
      filter_upwards [hbarEq, hcompare] with x hxu huv
      rw [hxu]
      exact huv
    have hcontinuousBar : Continuous (fun x => |ubar x-v x|) :=
      continuous_abs.comp (hbarCont.sub hv)
    intro x
    by_contra hx
    have hx' : M < |ubar x-v x| := lt_of_not_ge hx
    let U : Set (PParabolic.Space n) := {y | M < |ubar y-v y|}
    have hUopen : IsOpen U := by
      dsimp [U]
      exact isOpen_Ioi.preimage hcontinuousBar
    have hxU : x ∈ U := hx'
    have hUpos : 0 < volume U := hUopen.measure_pos volume ⟨x,hxU⟩
    have hbad : volume {y | ¬ |ubar y-v y| ≤ M} = 0 := ae_iff.mp hcompareBar
    have hUsub : U ⊆ {y | ¬ |ubar y-v y| ≤ M} := by
      intro y hy
      exact not_le_of_gt hy
    have hUzero : volume U = 0 := by
      apply le_antisymm
      · calc
          volume U ≤ volume {y | ¬ |ubar y-v y| ≤ M} := measure_mono hUsub
          _ = 0 := hbad
      · exact bot_le
    rw [hUzero] at hUpos
    exact (lt_irrefl 0 hUpos)
end Wiener.Resolutivity.Data
