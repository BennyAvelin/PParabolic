/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Analysis.QuantitativeSobolev.ParabolicSource
public import PParabolic.Regularity.Continuity.ParabolicSobolevZeroExtension
import PParabolic.Regularity.Continuity.ParabolicSobolevTimeIntegration
import PParabolic.FunctionSpaces.Sobolev.CompactSobolevZeroTrace
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Tactic
public import PParabolic.Analysis.Monotone.Nemytskii.Continuity
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Regularity
end Wiener.Resolutivity.Regularity


/-! The parabolic Sobolev inequality in every dimension. The one-dimensional
case follows by integrating the interval estimate in time. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Wiener.Resolutivity.Regularity

local instance _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.dr2FactQ (p : PParabolic.Exponent) : Fact (1 ≤ p.q) := ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.dr2FactDualQ (p : PParabolic.Exponent) : Fact (1 ≤ p.dual.q) :=
  ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.dr2Holder (p : PParabolic.Exponent) :
    ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
local instance _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.dr2HolderTriple (p : PParabolic.Exponent) :
    ENNReal.HolderTriple p.dual.q p.q 1 := by
  simpa only [PParabolic.Exponent.q, PParabolic.Exponent.dual_q] using p.holder_conjugate.symm


/-- Nemytskii continuity for the source power `|u|^(2/p')` from L² to Lᵖ′. -/
private theorem dr2_power_nemytskii_sequence (p : PParabolic.Exponent)
    (uₙ : ℕ → PParabolic.Space 1 → ℝ) (u : PParabolic.Space 1 → ℝ)
    (huₙ : ∀ k, AEStronglyMeasurable (uₙ k) volume)
    (hu : MemLp u 2 volume)
    (hconv : PParabolic.Analysis.Internal.Function.ConvergesTo uₙ u 2 volume) :
    (@PParabolic.Analysis.Internal.Function.ConvergesTo (PParabolic.Space 1) (@MeasurableSpace.pi (Fin 1) (fun a => ℝ) (fun a => Real.measurableSpace)) ℝ Real.normedAddCommGroup (fun k x => |uₙ k x| ^ (2 / p.conjugate))
      (fun x => |u x| ^ (2 / p.conjugate)) p.dual.q volume) := by
  let T : PParabolic.Space 1 → ℝ → ℝ := fun _ z => |z| ^ (2 / p.conjugate)
  have hT : (PParabolic.Analysis.Internal.Function.IsCaratheodory (f := T) volume) := by
    refine ⟨?_, ?_⟩
    · intro z
      exact stronglyMeasurable_const
    · filter_upwards [] with x
      change Continuous (fun z : ℝ => |z| ^ (2 / p.conjugate))
      exact (Real.continuous_rpow_const (div_nonneg (by norm_num)
        p.dual.pos.le)).comp continuous_abs
  have hexp : ((2 : ℝ≥0∞) / p.dual.q).toReal = 2 / p.conjugate := by
    rw [ENNReal.toReal_div, PParabolic.Exponent.dual_q, ENNReal.toReal_ofReal]
    · rfl
    · simpa only [PParabolic.Exponent.dual_val] using p.dual.pos.le
  have hgrowth : ∀ᵐ x ∂volume, ∀ z : ℝ,
      ‖T x z‖ ≤ |(0 : PParabolic.Space 1 → ℝ) x| + 1 * ‖z‖ ^ ((2 : ℝ≥0∞) / p.dual.q).toReal := by
    filter_upwards [] with x
    intro z
    have hnon : 0 ≤ |z| ^ (2 / p.conjugate) :=
      Real.rpow_nonneg (abs_nonneg z) _
    simp only [T, Pi.zero_apply, abs_zero, zero_add, one_mul,
      Real.norm_eq_abs, abs_of_nonneg hnon]
    rw [← Real.norm_eq_abs z, hexp]
  have hzero : MemLp (fun _ : PParabolic.Space 1 => (0 : ℝ)) p.dual.q volume := MemLp.zero
  exact hT.nemytskii_seqContinuous_of_aestronglyMeas_of_growth
    (by norm_num) (by norm_num) (p.dual.q_one_lt.le)
    (p.dual.q_lt_top.ne) hzero (by norm_num) hgrowth huₙ hu hconv


/-- Full positive-radius L² convergence implies full positive-radius Lᵖ′
convergence after applying the source power. -/
private theorem dr2_power_mollification_limit (p : PParabolic.Exponent) (F : PParabolic.Space 1 → ℝ)
    (hF : MemLp F 2 volume)
    (hvalue : Tendsto (fun δ : PParabolic.Analysis.Internal.SpatialLpMollification.Radius =>
      eLpNorm (PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ F - F) 2 volume)
      (Filter.comap (Subtype.val : PParabolic.Analysis.Internal.SpatialLpMollification.Radius → ℝ)
        (nhdsWithin 0 (Ioi 0))) (𝓝 0)) :
    Tendsto (fun δ : PParabolic.Analysis.Internal.SpatialLpMollification.Radius =>
      eLpNorm (fun x =>
        |PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ F x| ^ (2 / p.conjugate) -
          |F x| ^ (2 / p.conjugate)) p.dual.q volume)
      (Filter.comap (Subtype.val : PParabolic.Analysis.Internal.SpatialLpMollification.Radius → ℝ)
        (nhdsWithin 0 (Ioi 0))) (𝓝 0) := by
  apply Filter.tendsto_iff_seq_tendsto.mpr
  intro σ hσ
  have hconv : (PParabolic.Analysis.Internal.Function.ConvergesTo (f := (fun k : ℕ => PParabolic.Analysis.Internal.SpatialLpMollification.smooth (σ k) F))
      F 2 volume) := by
    change Tendsto (fun k : ℕ => eLpNorm
      (PParabolic.Analysis.Internal.SpatialLpMollification.smooth (σ k) F - F) 2 volume) atTop (𝓝 0)
    exact hvalue.comp hσ
  have hmeas : ∀ k : ℕ, AEStronglyMeasurable
      (PParabolic.Analysis.Internal.SpatialLpMollification.smooth (σ k) F) volume := by
    intro k
    let pTwo : PParabolic.Exponent := ⟨2, by norm_num⟩
    have hpTwo : pTwo.q = 2 := by simp [pTwo, PParabolic.Exponent.q]
    have hFtwo : MemLp F pTwo.q volume := by simpa only [hpTwo] using hF
    exact (PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_smooth pTwo hFtwo (σ k)).continuous.aestronglyMeasurable
  have h := dr2_power_nemytskii_sequence p
    (fun k => PParabolic.Analysis.Internal.SpatialLpMollification.smooth (σ k) F) F hmeas hF hconv
  change Tendsto (fun k : ℕ => eLpNorm
    (fun x => |PParabolic.Analysis.Internal.SpatialLpMollification.smooth (σ k) F x| ^ (2 / p.conjugate) -
      |F x| ^ (2 / p.conjugate)) p.dual.q volume) atTop (𝓝 0) at h
  exact h


/-- The source power maps L² into Lᵖ′. -/
private theorem dr2_power_memLp (p : PParabolic.Exponent) (u : PParabolic.Space 1 → ℝ)
    (hu : MemLp u 2 volume) :
    MemLp (fun x => |u x| ^ (2 / p.conjugate)) p.dual.q volume := by
  let T : PParabolic.Space 1 → ℝ → ℝ := fun _ z => |z| ^ (2 / p.conjugate)
  have hT : (PParabolic.Analysis.Internal.Function.IsCaratheodory (f := T) volume) := by
    refine ⟨fun _ => stronglyMeasurable_const, ?_⟩
    filter_upwards [] with x
    change Continuous (fun z : ℝ => |z| ^ (2 / p.conjugate))
    exact (Real.continuous_rpow_const (div_nonneg (by norm_num)
      p.dual.pos.le)).comp continuous_abs
  have hexp : ((2 : ℝ≥0∞) / p.dual.q).toReal = 2 / p.conjugate := by
    rw [ENNReal.toReal_div, PParabolic.Exponent.dual_q, ENNReal.toReal_ofReal]
    · rfl
    · simpa only [PParabolic.Exponent.dual_val] using p.dual.pos.le
  have hgrowth : ∀ᵐ x ∂volume, ∀ z : ℝ,
      ‖T x z‖ ≤ |(0 : PParabolic.Space 1 → ℝ) x| + 1 * ‖z‖ ^ ((2 : ℝ≥0∞) / p.dual.q).toReal := by
    filter_upwards [] with x
    intro z
    have hnon : 0 ≤ |z| ^ (2 / p.conjugate) :=
      Real.rpow_nonneg (abs_nonneg z) _
    simp only [T, Pi.zero_apply, abs_zero, zero_add, one_mul,
      Real.norm_eq_abs, abs_of_nonneg hnon]
    rw [← Real.norm_eq_abs z, hexp]
  exact hT.memLp_nemytskii_of_growth
    (by norm_num) (by norm_num) p.dual.q_one_lt.le p.dual.q_lt_top.ne
    MemLp.zero (by norm_num) hgrowth hu

/-- For the literal zero extensions F and G, the mixed integrals of the source
power of every mollification converge as the radius tends to zero. -/
private theorem dr2_mixed_integral_limit (a b : ℝ) (p : PParabolic.Exponent)
    (u : PParabolic.FunctionSpaces.W10pFunction (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b) p.q)
    (hL2 : MemLp u.toW1pFunction.toFun 2
      (volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b))) :
    let D : Set (PParabolic.Space 1) := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b
    let F : PParabolic.Space 1 → ℝ := D.indicator u.toW1pFunction.toFun
    let G : PParabolic.Space 1 → ℝ := D.indicator (fun x => u.toW1pFunction.grad x 0)
    Tendsto (fun δ : PParabolic.Analysis.Internal.SpatialLpMollification.Radius =>
      ∫⁻ y, ‖PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ F y‖ₑ ^ (2 / p.conjugate) *
        ‖PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ G y‖ₑ)
      (Filter.comap (Subtype.val : PParabolic.Analysis.Internal.SpatialLpMollification.Radius → ℝ)
        (nhdsWithin 0 (Ioi 0)))
      (𝓝 (∫⁻ y, ‖F y‖ₑ ^ (2 / p.conjugate) * ‖G y‖ₑ)) := by
  dsimp only
  let D : Set (PParabolic.Space 1) := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b
  let F : PParabolic.Space 1 → ℝ := D.indicator u.toW1pFunction.toFun
  let G : PParabolic.Space 1 → ℝ := D.indicator (fun x => u.toW1pFunction.grad x 0)
  let μf : Filter PParabolic.Analysis.Internal.SpatialLpMollification.Radius :=
    Filter.comap (Subtype.val : PParabolic.Analysis.Internal.SpatialLpMollification.Radius → ℝ)
      (nhdsWithin 0 (Ioi 0))
  have hDmeas : MeasurableSet D :=
    (isOpen_Ioo.preimage (continuous_apply 0)).measurableSet
  have hF2 : MemLp F 2 volume :=
    (memLp_indicator_iff_restrict hDmeas.nullMeasurableSet).2 hL2
  have hG : MemLp G p.q volume :=
    (memLp_indicator_iff_restrict hDmeas.nullMeasurableSet).2 (u.toW1pFunction.gradMemLp 0)
  let pTwo : PParabolic.Exponent := ⟨2, by norm_num⟩
  have hpTwo : pTwo.q = 2 := by simp [pTwo, PParabolic.Exponent.q]
  have hFtwo : MemLp F pTwo.q volume := by simpa only [hpTwo] using hF2
  have hM := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21_mollification_claim a b p u hL2
  have hPpower := dr2_power_mollification_limit p F hF2 hM.2.2.1
  have hP : MemLp (fun x => |F x| ^ (2 / p.conjugate)) p.dual.q volume :=
    dr2_power_memLp p F hF2
  have hPδ (δ : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) :
      MemLp (fun x => |PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ F x| ^
        (2 / p.conjugate)) p.dual.q volume := by
    exact dr2_power_memLp p (PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ F)
      (by simpa only [hpTwo] using PParabolic.Analysis.Internal.SpatialLpMollification.memLp_smooth pTwo hFtwo δ)
  have hPconv : Tendsto (fun δ : PParabolic.Analysis.Internal.SpatialLpMollification.Radius =>
      (hPδ δ).toLp (fun x => |PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ F x| ^
        (2 / p.conjugate))) μf
      (𝓝 (hP.toLp (fun x => |F x| ^ (2 / p.conjugate)))) := by
    exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
      (fun δ x => |PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ F x| ^ (2 / p.conjugate))
      hPδ (fun x => |F x| ^ (2 / p.conjugate)) hP).2 hPpower
  have hQδ (δ : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) :
      MemLp (fun x => |PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ G x|) p.q volume :=
    (PParabolic.Analysis.Internal.SpatialLpMollification.memLp_smooth p hG δ).norm
  have hQ : MemLp (fun x => |G x|) p.q volume := hG.norm
  have hQdiff : Tendsto (fun δ : PParabolic.Analysis.Internal.SpatialLpMollification.Radius =>
      eLpNorm (fun x => |PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ G x| - |G x|)
        p.q volume) μf (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hM.2.2.2
      (fun _ => zero_le)
    intro δ
    apply eLpNorm_mono_ae ((hQδ δ).sub hQ).aestronglyMeasurable
    filter_upwards [] with x
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using
      (abs_abs_sub_abs_le_abs_sub (PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ G x) (G x))
  have hQconv : Tendsto (fun δ : PParabolic.Analysis.Internal.SpatialLpMollification.Radius =>
      (hQδ δ).toLp (fun x => |PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ G x|)) μf
      (𝓝 (hQ.toLp (fun x => |G x|))) := by
    exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
      (fun δ x => |PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ G x|) hQδ
      (fun x => |G x|) hQ).2 hQdiff
  let μ : Measure (PParabolic.Space 1) := volume
  let A : Lp ℝ p.dual.q μ →L[ℝ]
      Lp ℝ p.q μ →L[ℝ] ℝ :=
    (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p.dual.q p.q
  let Iδ : PParabolic.Analysis.Internal.SpatialLpMollification.Radius → (Lp ℝ p.q μ →L[ℝ] ℝ) :=
    fun δ => A ((hPδ δ).toLp
      (fun x => |PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ F x| ^ (2 / p.conjugate)))
  let I : Lp ℝ p.q μ →L[ℝ] ℝ :=
    A (hP.toLp (fun x => |F x| ^ (2 / p.conjugate)))
  let qδ : PParabolic.Analysis.Internal.SpatialLpMollification.Radius → Lp ℝ p.q μ :=
    fun δ => (hQδ δ).toLp (fun x => |PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ G x|)
  let q : Lp ℝ p.q μ := hQ.toLp (fun x => |G x|)
  have hIconv : Tendsto Iδ μf (𝓝 I) := by
    exact (A.continuous.tendsto _).comp hPconv
  have hqconv : Tendsto qδ μf (𝓝 q) := hQconv
  have hnormI : Tendsto (fun δ => ‖Iδ δ‖) μf (𝓝 ‖I‖) :=
    continuous_norm.continuousAt.tendsto.comp hIconv
  have hnormqdiff : Tendsto (fun δ => ‖qδ δ - q‖) μf (𝓝 0) := by
    have hdiff : Tendsto (fun δ => qδ δ - q) μf (𝓝 0) := by
      simpa using hqconv.sub
        (tendsto_const_nhds : Tendsto (fun _ : PParabolic.Analysis.Internal.SpatialLpMollification.Radius => q) μf (𝓝 q))
    convert continuous_norm.continuousAt.tendsto.comp hdiff using 1 <;>
      ext <;> simp
  have hnormIdiff : Tendsto (fun δ => ‖Iδ δ - I‖) μf (𝓝 0) := by
    have hdiff : Tendsto (fun δ => Iδ δ - I) μf (𝓝 0) := by
      simpa using hIconv.sub
        (tendsto_const_nhds : Tendsto (fun _ : PParabolic.Analysis.Internal.SpatialLpMollification.Radius => I) μf (𝓝 I))
    convert continuous_norm.continuousAt.tendsto.comp hdiff using 1 <;>
      ext <;> simp
  have herr₁ : Tendsto (fun δ => ‖Iδ δ‖ * ‖qδ δ - q‖) μf (𝓝 0) := by
    simpa using hnormI.mul hnormqdiff
  have herr₂ : Tendsto (fun δ => ‖Iδ δ - I‖ * ‖q‖) μf (𝓝 0) := by
    simpa using hnormIdiff.mul (tendsto_const_nhds : Tendsto (fun _ : PParabolic.Analysis.Internal.SpatialLpMollification.Radius => ‖q‖) μf (𝓝 ‖q‖))
  have hterm₁ : Tendsto (fun δ => Iδ δ (qδ δ - q)) μf (𝓝 0) := by
    apply (tendsto_iff_norm_sub_tendsto_zero).2
    simpa only [sub_zero] using
      (squeeze_zero (fun δ => norm_nonneg (Iδ δ (qδ δ - q)))
        (fun δ => ContinuousLinearMap.le_opNorm (Iδ δ) (qδ δ - q)) herr₁)
  have hterm₂ : Tendsto (fun δ => (Iδ δ - I) q) μf (𝓝 0) := by
    apply (tendsto_iff_norm_sub_tendsto_zero).2
    simpa only [sub_zero] using
      (squeeze_zero (fun δ => norm_nonneg ((Iδ δ - I) q))
        (fun δ => ContinuousLinearMap.le_opNorm (Iδ δ - I) q) herr₂)
  have hpair : Tendsto (fun δ => Iδ δ (qδ δ)) μf (𝓝 (I q)) := by
    have heq : (fun δ => Iδ δ (qδ δ)) =
        (fun δ => (Iδ δ (qδ δ - q) + (Iδ δ - I) q) + I q) := by
      funext δ
      simp only [sub_apply, map_sub]
      abel
    rw [heq]
    simpa using (hterm₁.add hterm₂).add_const (I q)
  have hpairEq (δ : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) :
      Iδ δ (qδ δ) = ∫ x,
        |PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ F x| ^ (2 / p.conjugate) *
          |PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ G x| ∂volume := by
    change ((ContinuousLinearMap.mul ℝ ℝ).lpPairing volume p.dual.q p.q
      ((hPδ δ).toLp _) ((hQδ δ).toLp _)) = _
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [(hPδ δ).coeFn_toLp, (hQδ δ).coeFn_toLp] with x hpx hqx
    rw [hpx, hqx]
    rfl
  have hpairEqLimit : I q = ∫ x, |F x| ^ (2 / p.conjugate) * |G x| ∂volume := by
    change ((ContinuousLinearMap.mul ℝ ℝ).lpPairing volume p.dual.q p.q
      (hP.toLp _) (hQ.toLp _)) = _
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [hP.coeFn_toLp, hQ.coeFn_toLp] with x hpx hqx
    rw [hpx, hqx]
    rfl
  have hreal : Tendsto (fun δ : PParabolic.Analysis.Internal.SpatialLpMollification.Radius =>
      ∫ x, |PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ F x| ^ (2 / p.conjugate) *
        |PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ G x| ∂volume) μf
      (𝓝 (∫ x, |F x| ^ (2 / p.conjugate) * |G x| ∂volume)) := by
    simpa only [hpairEq, hpairEqLimit] using hpair
  have hprodInt (δ : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) :
      Integrable (fun x => |PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ F x| ^
        (2 / p.conjugate) * |PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ G x|) volume := by
    have hm : MemLp (fun x => |PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ F x| ^
        (2 / p.conjugate) * |PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ G x|) 1 volume :=
      (hPδ δ).mul (hQδ δ)
    exact memLp_one_iff_integrable.mp hm
  have hprodInt0 : Integrable (fun x => |F x| ^ (2 / p.conjugate) * |G x|) volume := by
    have hm : MemLp (fun x => |F x| ^ (2 / p.conjugate) * |G x|) 1 volume :=
      hP.mul hQ
    exact memLp_one_iff_integrable.mp hm
  have hpconj : 0 < p.conjugate := by
    rw [PParabolic.Exponent.conjugate]
    exact div_pos p.pos (sub_pos.mpr p.one_lt)
  have hpExp : 0 ≤ 2 / p.conjugate :=
    div_nonneg (by norm_num) hpconj.le
  have hlin (δ : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) :
      (∫⁻ y, ‖PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ F y‖ₑ ^ (2 / p.conjugate) *
        ‖PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ G y‖ₑ) =
      ENNReal.ofReal (∫ x,
        |PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ F x| ^ (2 / p.conjugate) *
          |PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ G x| ∂volume) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hprodInt δ)
      (Filter.Eventually.of_forall fun x =>
        mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (abs_nonneg _))]
    apply lintegral_congr_ae
    filter_upwards [] with x
    simp only [Real.enorm_eq_ofReal_abs]
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _)]
    rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hpExp]
  have hlin0 :
      (∫⁻ y, ‖F y‖ₑ ^ (2 / p.conjugate) * ‖G y‖ₑ) =
      ENNReal.ofReal (∫ x, |F x| ^ (2 / p.conjugate) * |G x| ∂volume) := by
    rw [ofReal_integral_eq_lintegral_ofReal hprodInt0
      (Filter.Eventually.of_forall fun x =>
        mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (abs_nonneg _))]
    apply lintegral_congr_ae
    filter_upwards [] with x
    simp only [Real.enorm_eq_ofReal_abs]
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _)]
    rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hpExp]
  have hofReal : Tendsto (fun δ : PParabolic.Analysis.Internal.SpatialLpMollification.Radius =>
      ENNReal.ofReal (∫ x,
        |PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ F x| ^ (2 / p.conjugate) *
          |PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ G x| ∂volume)) μf
      (𝓝 (ENNReal.ofReal (∫ x, |F x| ^ (2 / p.conjugate) * |G x| ∂volume))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
  change Tendsto (fun δ : PParabolic.Analysis.Internal.SpatialLpMollification.Radius =>
    ∫⁻ y, ‖PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ F y‖ₑ ^ (2 / p.conjugate) *
      ‖PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ G y‖ₑ) μf
    (𝓝 (∫⁻ y, ‖F y‖ₑ ^ (2 / p.conjugate) * ‖G y‖ₑ))
  convert hofReal using 1
  · funext δ
    exact hlin δ
  · rw [hlin0]

/-- The high-dimensional parabolic Sobolev inequality on the cube and its slices. -/
private theorem dr2_high_dimensional_claim (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Set (PParabolic.Space n)), IsOpen K →
    Bornology.IsBounded K → ∀ (a b : ℝ), a < b →
    let μx : Measure (PParabolic.Space n) := volume.restrict K
    let μt : Measure ℝ := volume.restrict (Ioo a b)
    ∀ (v : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      AEStronglyMeasurable v (μx.prod μt) →
      MemLp g p.q (μx.prod μt) →
      (∀ᵐ t ∂μt, ∃ u : PParabolic.FunctionSpaces.W10pFunction K p.q,
        (fun x => v (x,t)) =ᵐ[μx] u.toFun ∧
        (fun x => g (x,t)) =ᵐ[μx]
          (fun x => PParabolic.HilbertVec.ofVec (u.grad x)) ∧
        MemLp (fun x => v (x,t)) 2 μx) →
      essSup (fun t => ∫⁻ x, ‖v (x,t)‖ₑ ^ (2:ℝ) ∂μx) μt ≠ ⊤ →
      ((∫⁻ t, ∫⁻ x, ‖v (x,t)‖ₑ ^ (p.val*(n+2)/(n:ℝ)) ∂μx ∂μt) ≤
          ENNReal.ofReal C *
            (essSup (fun t => ∫⁻ x, ‖v (x,t)‖ₑ ^ (2:ℝ) ∂μx) μt) ^
              (p.val/(n:ℝ)) *
            (∫⁻ t, ∫⁻ x, ‖g (x,t)‖ₑ ^ p.val ∂μx ∂μt)) ∧
        (∫⁻ t, ∫⁻ x, ‖v (x,t)‖ₑ ^ (p.val*(n+2)/(n:ℝ)) ∂μx ∂μt) ≠ ⊤ := by
  obtain ⟨C,hC,hsource⟩ := PParabolic.Regularity.Internal.exists_parabolic_sobolev_finite_source n hn p
  refine ⟨C,hC,?_⟩
  intro K hKopen hKbounded a b hab
  dsimp only
  intro v g hv hg hslices hS
  let μx : Measure (PParabolic.Space n) := volume.restrict K
  let μt : Measure ℝ := volume.restrict (Ioo a b)
  have hpq0 : p.q ≠ 0 := by
    apply ne_of_gt
    simp only [PParabolic.Exponent.q, ENNReal.ofReal_pos]
    exact p.pos
  have hpqTop : p.q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hGmeas : AEMeasurable (fun z : PParabolic.Space n × ℝ => ‖g z‖ₑ ^ p.val)
      (μx.prod μt) := hg.aestronglyMeasurable.enorm.pow_const _
  have hGprod : (∫⁻ z, ‖g z‖ₑ ^ p.val ∂(μx.prod μt)) < ⊤ := by
    by_contra hnot
    have hEq : (∫⁻ z, ‖g z‖ₑ ^ p.val ∂(μx.prod μt)) = ⊤ :=
      top_unique (le_of_not_gt hnot)
    have hnorm := hg.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpq0 hpqTop hg.aestronglyMeasurable] at hnorm
    simp only [PParabolic.Exponent.q_toReal] at hnorm
    rw [hEq] at hnorm
    have htop : (⊤ : ℝ≥0∞) ^ (1 / p.val) = ⊤ :=
      ENNReal.top_rpow_of_pos (one_div_pos.mpr p.pos)
    rw [htop] at hnorm
    exact (lt_irrefl (⊤ : ℝ≥0∞)) hnorm
  have hGtime :
      (∫⁻ t, ∫⁻ x, ‖g (x,t)‖ₑ ^ p.val ∂μx ∂μt) < ⊤ := by
    calc
      _ = ∫⁻ z, ‖g z‖ₑ ^ p.val ∂(μx.prod μt) :=
        (lintegral_prod_symm _ hGmeas).symm
      _ < ⊤ := hGprod
  have hGtimeNe :
      (∫⁻ t, ∫⁻ x, ‖g (x,t)‖ₑ ^ p.val ∂μx ∂μt) ≠ ⊤ := ne_of_lt hGtime
  have hslices' : ∀ᵐ t ∂μt, ∃ u : PParabolic.FunctionSpaces.W10pFunction K p.q,
      (fun x => v (x,t)) =ᵐ[μx] u.toFun ∧
      (fun x => g (x,t)) =ᵐ[μx] (fun x => PParabolic.HilbertVec.ofVec (u.grad x)) := by
    filter_upwards [hslices] with t ht
    obtain ⟨u,hvSlice,hgSlice,_hL2⟩ := ht
    exact ⟨u,hvSlice,hgSlice⟩
  have hresult := hsource K hKopen hKbounded
    μt (fun t x => v (x,t)) (fun t x => g (x,t))
    hslices' hGtimeNe hS
  refine ⟨?_,hresult.2⟩
  calc
    _ ≤ ENNReal.ofReal C *
          (∫⁻ t, ∫⁻ x, ‖g (x,t)‖ₑ ^ p.val ∂μx ∂μt) *
          (essSup (fun t => ∫⁻ x, ‖v (x,t)‖ₑ ^ (2:ℝ) ∂μx) μt) ^
            (p.val/(n:ℝ)) := hresult.1
    _ = _ := by ac_rfl

/-- The source's two intermediate moment inequalities for one fixed
zero-trace slice and its literal zero extension. -/
private abbrev dr2ZeroExtensionIntegralChain (a b : ℝ) (p : PParabolic.Exponent)
    (u : PParabolic.FunctionSpaces.W10pFunction (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b) p.q) : Prop :=
    let D : Set (PParabolic.Space 1) := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b
    let F : PParabolic.Space 1 → ℝ := D.indicator u.toW1pFunction.toFun
    let G : PParabolic.Space 1 → ℝ := D.indicator (fun x => u.toW1pFunction.grad x 0)
    let M : ℝ≥0∞ := essSup (fun x => ‖F x‖ₑ) volume
    let B : ℝ≥0∞ := ∫⁻ x, ‖F x‖ₑ ^ (2:ℝ)
    let E : ℝ≥0∞ := ∫⁻ x, ‖G x‖ₑ ^ p.val
    (∫⁻ x, ‖F x‖ₑ ^ (3*p.val) ≤ M^(3*p.val-2)*B) ∧
      (M^(3*p.val-2)*B ≤
        ENNReal.ofReal (1+2/p.conjugate)^p.val * E * B^p.val)

private theorem dr2_zero_extension_integral_chain (a b : ℝ) (p : PParabolic.Exponent)
    (u : PParabolic.FunctionSpaces.W10pFunction (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b) p.q)
    (hL2 : MemLp u.toW1pFunction.toFun 2
      (volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b))) :
    dr2ZeroExtensionIntegralChain a b p u := by
  classical
  dsimp only [dr2ZeroExtensionIntegralChain]
  let D : Set (PParabolic.Space 1) := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b
  let F : PParabolic.Space 1 → ℝ := D.indicator u.toW1pFunction.toFun
  let G : PParabolic.Space 1 → ℝ := D.indicator (fun x => u.toW1pFunction.grad x 0)
  let M : ℝ≥0∞ := essSup (fun x => ‖F x‖ₑ) volume
  let B : ℝ≥0∞ := ∫⁻ x, ‖F x‖ₑ ^ (2:ℝ)
  let E : ℝ≥0∞ := ∫⁻ x, ‖G x‖ₑ ^ p.val
  let d : ℝ := 1 + 2 / p.conjugate
  let C : ℝ≥0∞ := ENNReal.ofReal d * E^(1/p.val) * B^(1/p.conjugate)
  have hDmeas : MeasurableSet D := by
    exact (isOpen_Ioo.preimage (continuous_apply 0)).measurableSet
  have hL2F : MemLp F 2 volume := by
    exact (memLp_indicator_iff_restrict hDmeas.nullMeasurableSet).2 hL2
  have hGp : MemLp G p.q volume := by
    exact (memLp_indicator_iff_restrict hDmeas.nullMeasurableSet).2
      (u.toW1pFunction.gradMemLp 0)
  have hpq0 : p.q ≠ 0 := by
    simp [PParabolic.Exponent.q, ENNReal.ofReal_eq_zero, not_le.mpr p.pos]
  have hpqtop : p.q ≠ ⊤ := by
    rw [PParabolic.Exponent.q]
    exact ENNReal.ofReal_ne_top
  have hEfinite : E < ⊤ := by
    have ht := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hpq0 hpqtop hGp.eLpNorm_lt_top
    simpa only [E, p.q_toReal] using ht
  have hBfinite : B < ⊤ := by
    have ht := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
      hL2F.eLpNorm_lt_top
    have h2real : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
    simpa only [B, h2real] using ht
  have hdpos : 0 < d := by
    dsimp [d, PParabolic.Exponent.conjugate]
    exact add_pos zero_lt_one (div_pos (by norm_num) (div_pos p.pos
      (sub_pos.mpr p.one_lt)))
  have hrpos : 0 < 3*p.val-2 := by linarith [p.one_lt]
  have hpd : p.val * d = 3*p.val-2 := by
    dsimp [d]
    have hconj : p.conjugate = p.val / (p.val-1) := rfl
    rw [hconj]
    field_simp [ne_of_gt p.pos, ne_of_gt (sub_pos.mpr p.one_lt)]
    ring
  have hdEq : d = 1 + 2*(p.val-1)/p.val := by
    dsimp [d, PParabolic.Exponent.conjugate]
    field_simp [ne_of_gt p.pos, ne_of_gt (sub_pos.mpr p.one_lt)]
  have hpoint := PParabolic.Regularity.Internal.w10p_one_dimensional_zero_extension_pointwise_holder
    a b p D rfl u hL2
  have hpoint' : ∀ᵐ x ∂volume,
      ‖F x‖ₑ ^ d ≤ C := by
    simpa only [F, G, E, B, d, C, hdEq] using hpoint
  have hCfinite : C < ⊤ := by
    dsimp [C]
    apply ENNReal.mul_lt_top
    · exact ENNReal.mul_lt_top (by
        exact ENNReal.ofReal_lt_top)
        (ENNReal.rpow_lt_top_of_nonneg (div_nonneg (by norm_num) p.pos.le)
          (ne_of_lt hEfinite))
    · exact ENNReal.rpow_lt_top_of_nonneg
        (div_nonneg (by norm_num) (by
          dsimp [PParabolic.Exponent.conjugate]
          exact (div_pos p.pos (sub_pos.mpr p.one_lt)).le))
        (ne_of_lt hBfinite)
  have hroot : (C^(1/d))^d = C := by
    rw [← ENNReal.rpow_mul]
    rw [one_div_mul_cancel (ne_of_gt hdpos), ENNReal.rpow_one]
  have hpointnorm : ∀ᵐ x ∂volume, ‖F x‖ₑ ≤ C^(1/d) := by
    filter_upwards [hpoint'] with x hx
    exact (ENNReal.rpow_le_rpow_iff hdpos).mp (by simpa only [hroot] using hx)
  have hMbound : M ≤ C^(1/d) := by
    exact essSup_le_of_ae_le _ hpointnorm
      (isCoboundedUnder_le_of_eventually_le _ (ae_of_all _ fun _ => bot_le))
  have hMpow : M^(3*p.val-2) ≤ C^p.val := by
    calc
      _ ≤ (C^(1/d))^(3*p.val-2) :=
        ENNReal.rpow_le_rpow hMbound hrpos.le
      _ = C^p.val := by
        rw [← ENNReal.rpow_mul]
        have hexp : (1/d)*(3*p.val-2) = p.val := by
          rw [← hpd]
          field_simp [ne_of_gt hdpos]
        rw [hexp]
  have hCpow : C^p.val = ENNReal.ofReal d^p.val * E * B^(p.val-1) := by
    dsimp [C]
    rw [ENNReal.mul_rpow_of_nonneg _ _ p.pos.le,
      ENNReal.mul_rpow_of_nonneg _ _ p.pos.le]
    rw [← ENNReal.rpow_mul, one_div_mul_cancel p.pos.ne', ENNReal.rpow_one]
    rw [← ENNReal.rpow_mul]
    have hexp : (1/p.conjugate)*p.val = p.val-1 := by
      dsimp [PParabolic.Exponent.conjugate]
      field_simp [ne_of_gt p.pos, ne_of_gt (sub_pos.mpr p.one_lt)]
    rw [hexp]
  have hBpow : B^(p.val-1)*B = B^p.val := by
    by_cases hBzero : B = 0
    · rw [hBzero, ENNReal.zero_rpow_of_pos (sub_pos.mpr p.one_lt),
        ENNReal.zero_rpow_of_pos p.pos]
      simp
    · calc
        B^(p.val-1)*B = B^(p.val-1+1) := by
          rw [ENNReal.rpow_add (x := B) (p.val-1) 1 hBzero (ne_of_lt hBfinite)]
          simp
        _ = B^p.val := by congr 1; ring
  have hCne : C^p.val ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg p.pos.le (ne_of_lt hCfinite)
  have hMpowne : M^(3*p.val-2) ≠ ⊤ :=
    ne_top_of_le_ne_top hCne hMpow
  have hMae : ∀ᵐ x ∂volume, ‖F x‖ₑ ≤ M := by
    exact ENNReal.ae_le_essSup (μ := volume) (fun x => ‖F x‖ₑ)
  have hsplit : ∀ x,
      ‖F x‖ₑ^(3*p.val) = ‖F x‖ₑ^(3*p.val-2) * ‖F x‖ₑ^(2:ℝ) := by
    intro x
    have hnormtop : ‖F x‖ₑ ≠ ⊤ := by
      rw [Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_ne_top
    by_cases hzero : ‖F x‖ₑ = 0
    · rw [hzero, ENNReal.zero_rpow_of_pos (mul_pos (by norm_num) p.pos),
        ENNReal.zero_rpow_of_pos hrpos, ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ)<2)]
      simp
    · calc
        ‖F x‖ₑ^(3*p.val) = ‖F x‖ₑ^(3*p.val-2+2) := by congr 1; ring
        _ = ‖F x‖ₑ^(3*p.val-2) * ‖F x‖ₑ^(2:ℝ) :=
          ENNReal.rpow_add (x := ‖F x‖ₑ) (3*p.val-2) 2 hzero hnormtop
  have hfirst : (∫⁻ x, ‖F x‖ₑ^(3*p.val)) ≤ M^(3*p.val-2)*B := by
    calc
      _ = ∫⁻ x, ‖F x‖ₑ^(3*p.val-2) * ‖F x‖ₑ^(2:ℝ) := by
        apply lintegral_congr_ae
        filter_upwards [] with x
        exact hsplit x
      _ ≤ ∫⁻ x, M^(3*p.val-2) * ‖F x‖ₑ^(2:ℝ) := by
        apply lintegral_mono_ae
        filter_upwards [hMae] with x hx
        gcongr
      _ = M^(3*p.val-2) * B := by
        rw [lintegral_const_mul' _ _ hMpowne]
  have hsecond : M^(3*p.val-2)*B ≤
      ENNReal.ofReal d^p.val * E * B^p.val := by
    calc
      _ ≤ C^p.val * B := by gcongr
      _ = ENNReal.ofReal d^p.val * E * B^p.val := by
        rw [hCpow]
        calc
          (ENNReal.ofReal d^p.val * E * B^(p.val-1))*B =
              ENNReal.ofReal d^p.val * E * (B^(p.val-1)*B) := by ac_rfl
          _ = _ := by rw [hBpow]
  exact ⟨hfirst, by simpa only [d] using hsecond⟩


/-- A single compactly supported smooth cutoff is one on a fixed compact
neighborhood of the zero extension and leaves every radius-at-most-one
mollification unchanged. -/
private def dr2FixedCutoffConclusion (a b : ℝ) (p : PParabolic.Exponent)
    (u : PParabolic.FunctionSpaces.W10pFunction (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b) p.q) : Prop :=
  ∃ χ : PParabolic.Space 1 → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧
    (∀ x ∈ Set.pi Set.univ (fun _ : Fin 1 => Icc a b), χ x = 1) ∧
    (∀ δ : PParabolic.Analysis.Internal.SpatialLpMollification.Radius, δ.val ≤ 1 →
      (fun x => χ x * PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ
        ((PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b).indicator u.toW1pFunction.toFun) x) =
      PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ
        ((PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b).indicator u.toW1pFunction.toFun) ∧
      HasCompactSupport (fun x => χ x * PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ
        ((PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b).indicator u.toW1pFunction.toFun) x))

private theorem dr2_fixed_cutoff (a b : ℝ) (p : PParabolic.Exponent)
    (u : PParabolic.FunctionSpaces.W10pFunction (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b) p.q) :
    dr2FixedCutoffConclusion a b p u := by
  classical
  let F : PParabolic.Space 1 → ℝ := (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b).indicator u.toW1pFunction.toFun
  let K : Set (PParabolic.Space 1) := Set.pi Set.univ (fun _ : Fin 1 => Icc a b)
  have hK : IsCompact K := by
    dsimp [K]
    exact isCompact_univ_pi (fun _ => isCompact_Icc)
  have hFK : Function.support F ⊆ K := by
    intro x hx
    have hFx : F x ≠ 0 := Function.mem_support.mp hx
    have hxD : x ∈ PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b := by
      by_contra hnot
      exact hFx (by simp [F, hnot])
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simpa only [K, Set.mem_pi, Set.mem_univ, true_implies] using
      (Ioo_subset_Icc_self hxD)
  have hthick : IsCompact (Metric.cthickening (1:ℝ) K) := hK.cthickening
  obtain ⟨R, hR⟩ := Bornology.IsBounded.subset_closedBall hthick.isBounded (0 : PParabolic.Space 1)
  let rr : ℝ := max R 0 + 1
  let χb : ContDiffBump (0 : PParabolic.Space 1) :=
    ⟨rr, rr+1, by dsimp [rr]; positivity, by dsimp [rr]; linarith⟩
  let χ : PParabolic.Space 1 → ℝ := χb
  have hrr : R ≤ rr := by
    dsimp [rr]
    exact (le_max_left R 0).trans (le_add_of_nonneg_right (by norm_num))
  have hball : Metric.cthickening (1:ℝ) K ⊆ Metric.closedBall (0 : PParabolic.Space 1) rr := by
    intro x hx
    have hxR := hR hx
    rw [Metric.mem_closedBall]
    simpa only [dist_zero_right] using hxR.trans hrr
  have hχK : ∀ x ∈ K, χ x = 1 := by
    intro x hx
    apply ContDiffBump.one_of_mem_closedBall χb
    have hxthick : x ∈ Metric.cthickening (1:ℝ) K :=
      Metric.mem_cthickening_of_dist_le x x 1 K hx (by simp)
    exact hball hxthick
  refine ⟨χ, ?_, ?_, hχK, ?_⟩
  · exact χb.contDiff
  · exact χb.hasCompactSupport
  · intro δ hδ
    have hts := PParabolic.FunctionSpaces.Internal.CompactSobolev.tsupport_smooth_subset_cthickening hFK δ
    have hmon : Metric.cthickening δ.val K ⊆ Metric.cthickening 1 K :=
      Metric.cthickening_mono hδ K
    have heq : (fun x => χ x * PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ F x) =
        PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ F := by
      funext x
      by_cases hx0 : PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ F x = 0
      · simp only [F, hx0, mul_zero]
      · have hxs : x ∈ Function.support (PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ F) :=
          Function.mem_support.mpr hx0
        have hxt : x ∈ tsupport (PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ F) := subset_closure hxs
        have hxk : x ∈ Metric.cthickening 1 K := hmon (hts hxt)
        have hxb := hball hxk
        change χb x * PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ F x = _
        rw [ContDiffBump.one_of_mem_closedBall χb hxb]
        simp only [F, one_mul]
    refine ⟨?_, ?_⟩
    · simpa only [F] using heq
    · have hχcompact : IsCompact (tsupport χ) := by
        exact χb.hasCompactSupport
      have hprod : Function.support
          (fun x => χ x * PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ F x) ⊆ tsupport χ := by
        intro x hx
        have hprodne : χ x * PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ F x ≠ 0 :=
          Function.mem_support.mp hx
        have hχne : χ x ≠ 0 := by
          intro hχzero
          apply hprodne
          simp [hχzero]
        exact subset_closure (Function.mem_support.mpr hχne)
      refine HasCompactSupport.intro hχcompact ?_
      intro x hx
      apply Function.notMem_support.mp
      intro hxs
      exact hx (hprod hxs)


/-- The measurable equivalence from `Space 1` to `ℝ`. -/
private def dr2OneToReal : PParabolic.Space 1 ≃ᵐ ℝ :=
  MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)

private def dr2OneHomeo : PParabolic.Space 1 ≃ₜ ℝ :=
  Homeomorph.piUnique (fun _ : Fin 1 => ℝ)

private theorem dr2OneToRealPreservesVolume :
    MeasurePreserving dr2OneToReal volume volume :=
  volume_preserving_piUnique (fun _ : Fin 1 => ℝ)

private theorem dr2OneToRealSymmApply (t : ℝ) (i : Fin 1) :
    dr2OneToReal.symm t i = t := by
  simp [dr2OneToReal]

private theorem dr2LinePullbackSmooth (f : PParabolic.Space 1 → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => f (dr2OneToReal.symm t)) := by
  have hm : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => fun _ : Fin 1 => t) := by
    fun_prop
  have he (t : ℝ) : dr2OneToReal.symm t = (fun _ : Fin 1 => t) := by
    ext i
    exact dr2OneToRealSymmApply t i
  have heq : (fun t : ℝ => f (dr2OneToReal.symm t)) =
      f ∘ (fun t : ℝ => fun _ : Fin 1 => t) := by
    funext t
    simp only [Function.comp_apply, he t]
  rw [heq]
  exact hf.comp hm

private theorem dr2DerivLinePullback (f : PParabolic.Space 1 → ℝ)
    (hf : Differentiable ℝ f) (t : ℝ) :
    deriv (fun s : ℝ => f (dr2OneToReal.symm s)) t =
      (fderiv ℝ f (dr2OneToReal.symm t)) (PParabolic.FunctionSpaces.Internal.basisVec 0) := by
  let L : ℝ →L[ℝ] PParabolic.Space 1 :=
    ContinuousLinearMap.pi fun _ : Fin 1 => ContinuousLinearMap.id ℝ ℝ
  let line : ℝ → PParabolic.Space 1 := fun s => L s
  have hline : HasFDerivAt line L t := L.hasFDerivAt
  have hcomp := (hf (dr2OneToReal.symm t)).hasFDerivAt.comp t hline
  have hcomp' : HasFDerivAt (fun s : ℝ => f (dr2OneToReal.symm s))
      (fderiv ℝ f (dr2OneToReal.symm t) ∘L L) t := by
    convert hcomp using 1 <;> rfl
  have hd := hcomp'.hasDerivAt
  have hL : L 1 = PParabolic.FunctionSpaces.Internal.basisVec 0 := by
    ext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simp [L, PParabolic.FunctionSpaces.Internal.basisVec]
  simpa only [Function.comp_apply, ContinuousLinearMap.comp_apply, hL] using hd.deriv

/-- Assuming the interval slice is in `L²` (`hL2`), every compactly supported
mollification of its zero extension satisfies the first Sobolev inequality,
with one cutoff fixed on the interval. -/
private theorem dr2_smooth_mollification_first_link (a b : ℝ) (p : PParabolic.Exponent)
    (u : PParabolic.FunctionSpaces.W10pFunction (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b) p.q)
    (hL2 : MemLp u.toW1pFunction.toFun 2
      (volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b))) :
    let D : Set (PParabolic.Space 1) := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b
    let F : PParabolic.Space 1 → ℝ := D.indicator u.toW1pFunction.toFun
    let G : PParabolic.Space 1 → ℝ := D.indicator (fun y => u.toW1pFunction.grad y 0)
    ∀ δ : PParabolic.Analysis.Internal.SpatialLpMollification.Radius, δ.val ≤ 1 → ∀ x : PParabolic.Space 1,
      ‖PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ F x‖ₑ ^ (1 + 2 / p.conjugate) ≤
        ENNReal.ofReal (1 + 2 / p.conjugate) *
          (∫⁻ y, ‖PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ F y‖ₑ ^
            (2 / p.conjugate) * ‖PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ G y‖ₑ) := by
  classical
  dsimp only
  let D : Set (PParabolic.Space 1) := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b
  let F : PParabolic.Space 1 → ℝ := D.indicator u.toW1pFunction.toFun
  let G : PParabolic.Space 1 → ℝ := D.indicator (fun y => u.toW1pFunction.grad y 0)
  have hDopen : IsOpen D := isOpen_Ioo.preimage (continuous_apply 0)
  have hDmeas : MeasurableSet D := hDopen.measurableSet
  have hF : MemLp F p.q volume :=
    (memLp_indicator_iff_restrict hDmeas.nullMeasurableSet).2 u.toW1pFunction.memLp
  have hG : MemLp G p.q volume :=
    (memLp_indicator_iff_restrict hDmeas.nullMeasurableSet).2 (u.toW1pFunction.gradMemLp 0)
  obtain ⟨χ, hχ, hχc, hχK, hcut⟩ := dr2_fixed_cutoff a b p u
  have hM := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21_mollification_claim a b p u hL2
  intro δ hδ x
  let f : PParabolic.Space 1 → ℝ := fun y => χ y * PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ F y
  have hfix := hcut δ hδ
  have heq : f = PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ F := by
    simpa only [f, F] using hfix.1
  have hδfacts := hM.1 δ.val δ.property
  have hFsm : ContDiff ℝ (⊤ : ℕ∞) (PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ F) := by
    simpa only [F] using hδfacts.1
  have hGsm : ContDiff ℝ (⊤ : ℕ∞) (PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ G) :=
    PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_smooth p hG δ
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := by
    dsimp [f]
    exact hχ.mul hFsm
  have hfc : HasCompactSupport f := by
    dsimp [f]
    simpa only [F] using hfix.2
  let g : ℝ → ℝ := fun t => f (dr2OneToReal.symm t)
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := dr2LinePullbackSmooth f hf
  have hgc : HasCompactSupport g := by
    change HasCompactSupport (f ∘ dr2OneHomeo.symm)
    exact hfc.comp_homeomorph dr2OneHomeo.symm
  have hderivReal (t : ℝ) : deriv g t =
      (fderiv ℝ f (dr2OneToReal.symm t)) (PParabolic.FunctionSpaces.Internal.basisVec 0) := by
    exact dr2DerivLinePullback f (hf.differentiable (by norm_num)) t
  have hderivF (y : PParabolic.Space 1) : (fderiv ℝ f y) (PParabolic.FunctionSpaces.Internal.basisVec 0) =
      PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ G y := by
    have hEqDeriv : fderiv ℝ f =
        fderiv ℝ (PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ F) :=
      congrArg (fun z : PParabolic.Space 1 → ℝ => fderiv ℝ z) heq
    rw [hEqDeriv]
    simpa only [F, G] using hδfacts.2.2 y
  have hx : g (dr2OneToReal x) = PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ F x := by
    change f (dr2OneToReal.symm (dr2OneToReal x)) = _
    rw [dr2OneToReal.symm_apply_apply]
    exact congrFun heq x
  have hgval (t : ℝ) : g t =
      PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ F (dr2OneToReal.symm t) := by
    dsimp only [g]
    exact congrFun heq (dr2OneToReal.symm t)
  have hfunMeas : Measurable (fun y : PParabolic.Space 1 =>
      ‖PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ F y‖ₑ ^ (2 / p.conjugate) *
        ‖PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ G y‖ₑ) := by
    exact (((hFsm.continuous.measurable.enorm).pow_const
      (2 / p.conjugate)).mul hGsm.continuous.measurable.enorm)
  have hInt : (∫⁻ t : ℝ, ‖g t‖ₑ ^ (2 / p.conjugate) * ‖deriv g t‖ₑ) =
      ∫⁻ y : PParabolic.Space 1,
        ‖PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ F y‖ₑ ^ (2 / p.conjugate) *
          ‖PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ G y‖ₑ := by
    calc
      _ = ∫⁻ t : ℝ,
          ‖PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ F (dr2OneToReal.symm t)‖ₑ ^
              (2 / p.conjugate) *
            ‖PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ G (dr2OneToReal.symm t)‖ₑ := by
        apply lintegral_congr_ae
        filter_upwards [] with t
        rw [hgval, hderivReal, hderivF]
      _ = _ := dr2OneToRealPreservesVolume.symm.lintegral_comp
        (f := fun y : PParabolic.Space 1 =>
          ‖PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ F y‖ₑ ^ (2 / p.conjugate) *
            ‖PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ G y‖ₑ) hfunMeas
  have hpoint := PParabolic.Regularity.Internal.one_dimensional_smooth_compact_fundamental_theorem_bound
    p g hg hgc (dr2OneToReal x)
  rw [hx, hInt] at hpoint
  exact hpoint

/-- Assuming the interval slice is in `L²` (`hL2`), the mixed integral of its
zero extension converges as the positive mollification radius tends to zero. -/
private theorem dr2_zero_extension_mixed_integral_limit (a b : ℝ) (p : PParabolic.Exponent)
    (u : PParabolic.FunctionSpaces.W10pFunction (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b) p.q)
    (hL2 : MemLp u.toW1pFunction.toFun 2
      (volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b))) :
    let D : Set (PParabolic.Space 1) := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b
    let F : PParabolic.Space 1 → ℝ := D.indicator u.toW1pFunction.toFun
    let G : PParabolic.Space 1 → ℝ := D.indicator (fun y => u.toW1pFunction.grad y 0)
    Tendsto (fun δ : PParabolic.Analysis.Internal.SpatialLpMollification.Radius =>
      ∫⁻ y, ‖PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ F y‖ₑ ^ (2 / p.conjugate) *
        ‖PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ G y‖ₑ)
      (Filter.comap (Subtype.val : PParabolic.Analysis.Internal.SpatialLpMollification.Radius → ℝ)
        (nhdsWithin 0 (Ioi 0)))
      (𝓝 (∫⁻ y, ‖F y‖ₑ ^ (2 / p.conjugate) * ‖G y‖ₑ)) := by
  classical
  dsimp only
  let D : Set (PParabolic.Space 1) := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b
  let F : PParabolic.Space 1 → ℝ := D.indicator u.toW1pFunction.toFun
  let G : PParabolic.Space 1 → ℝ := D.indicator (fun y => u.toW1pFunction.grad y 0)
  have hDmeas : MeasurableSet D := (isOpen_Ioo.preimage (continuous_apply 0)).measurableSet
  have hF : MemLp F 2 volume :=
    (memLp_indicator_iff_restrict hDmeas.nullMeasurableSet).2 hL2
  have hG : MemLp G p.q volume :=
    (memLp_indicator_iff_restrict hDmeas.nullMeasurableSet).2 (u.toW1pFunction.gradMemLp 0)
  have hM := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21_mollification_claim a b p u hL2
  exact dr2_mixed_integral_limit a b p u hL2

private abbrev dr2ZeroExtensionFirstLinkBundle (a b : ℝ) (p : PParabolic.Exponent)
    (u : PParabolic.FunctionSpaces.W10pFunction (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b) p.q) : Prop :=
  let D : Set (PParabolic.Space 1) := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b
  let F : PParabolic.Space 1 → ℝ := D.indicator u.toW1pFunction.toFun
  let G : PParabolic.Space 1 → ℝ := D.indicator (fun y => u.toW1pFunction.grad y 0)
  (∀ δ : PParabolic.Analysis.Internal.SpatialLpMollification.Radius, δ.val ≤ 1 → ∀ x : PParabolic.Space 1,
    ‖PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ F x‖ₑ ^ (1 + 2 / p.conjugate) ≤
      ENNReal.ofReal (1 + 2 / p.conjugate) *
        (∫⁻ y, ‖PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ F y‖ₑ ^
          (2 / p.conjugate) * ‖PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ G y‖ₑ)) ∧
  Tendsto (fun δ : PParabolic.Analysis.Internal.SpatialLpMollification.Radius =>
    ∫⁻ y, ‖PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ F y‖ₑ ^ (2 / p.conjugate) *
      ‖PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ G y‖ₑ)
    (Filter.comap (Subtype.val : PParabolic.Analysis.Internal.SpatialLpMollification.Radius → ℝ)
      (nhdsWithin 0 (Ioi 0)))
    (𝓝 (∫⁻ y, ‖F y‖ₑ ^ (2 / p.conjugate) * ‖G y‖ₑ)) ∧
  (∀ᵐ x ∂volume,
    ‖F x‖ₑ ^ (1 + 2 / p.conjugate) ≤
      ENNReal.ofReal (1 + 2 / p.conjugate) *
        (∫⁻ y, ‖F y‖ₑ ^ (2 / p.conjugate) * ‖G y‖ₑ))

/-- Assuming the interval slice is in `L²` (`hL2`), the zero extension
satisfies the stated almost-everywhere Sobolev bound. -/
private theorem dr2_zero_extension_first_link (a b : ℝ) (p : PParabolic.Exponent)
    (u : PParabolic.FunctionSpaces.W10pFunction (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b) p.q)
    (hL2 : MemLp u.toW1pFunction.toFun 2
      (volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b))) :
    let D : Set (PParabolic.Space 1) := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b
    let F : PParabolic.Space 1 → ℝ := D.indicator u.toW1pFunction.toFun
    let G : PParabolic.Space 1 → ℝ := D.indicator (fun y => u.toW1pFunction.grad y 0)
    ∀ᵐ x ∂volume,
      ‖F x‖ₑ ^ (1 + 2 / p.conjugate) ≤
        ENNReal.ofReal (1 + 2 / p.conjugate) *
          (∫⁻ y, ‖F y‖ₑ ^ (2 / p.conjugate) * ‖G y‖ₑ) := by
  classical
  dsimp only
  let D : Set (PParabolic.Space 1) := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b
  let F : PParabolic.Space 1 → ℝ := D.indicator u.toW1pFunction.toFun
  let G : PParabolic.Space 1 → ℝ := D.indicator (fun y => u.toW1pFunction.grad y 0)
  let μf : Filter PParabolic.Analysis.Internal.SpatialLpMollification.Radius :=
    Filter.comap (Subtype.val : PParabolic.Analysis.Internal.SpatialLpMollification.Radius → ℝ)
      (nhdsWithin 0 (Ioi 0))
  let d : ℝ := 1 + 2 / p.conjugate
  have hlim := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21_limit_passage_claim a b p u hL2
  obtain ⟨σ, hσ, hanti, hradius, hgradNorm, hvalueNorm, hae⟩ := hlim.2.1
  have hmixed := dr2_zero_extension_mixed_integral_limit a b p u hL2
  let r : ℕ → PParabolic.Analysis.Internal.SpatialLpMollification.Radius :=
    fun k => PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius (σ k)
  have hrWithin : Tendsto (fun k => (r k).val) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨hradius, Filter.Eventually.of_forall (fun k => (r k).property)⟩
  have hrFilter : Tendsto r atTop μf := by
    change Tendsto r atTop
      (Filter.comap (Subtype.val : PParabolic.Analysis.Internal.SpatialLpMollification.Radius → ℝ)
        (nhdsWithin 0 (Ioi 0)))
    apply (Filter.tendsto_comap_iff).2
    change Tendsto (fun k => (r k).val) atTop (nhdsWithin 0 (Ioi 0))
    exact hrWithin
  have hsmall : ∀ᶠ k : ℕ in atTop, (r k).val ≤ 1 := by
    filter_upwards [hradius.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1))]
      with k hk
    exact hk.le
  have hmixSeq := hmixed.comp hrFilter
  have hright : Tendsto (fun k : ℕ =>
      ENNReal.ofReal d *
        (∫⁻ y, ‖PParabolic.Analysis.Internal.SpatialLpMollification.smooth (r k) F y‖ₑ ^
          (2 / p.conjugate) * ‖PParabolic.Analysis.Internal.SpatialLpMollification.smooth (r k) G y‖ₑ))
      atTop (𝓝 (ENNReal.ofReal d *
        (∫⁻ y, ‖F y‖ₑ ^ (2 / p.conjugate) * ‖G y‖ₑ))) := by
    exact ENNReal.Tendsto.const_mul hmixSeq (Or.inr (ENNReal.ofReal_ne_top))
  filter_upwards [hae] with x hpoint
  have hcont : Continuous (fun z : ℝ => ENNReal.ofReal |z| ^ d) := by
    exact (ENNReal.continuous_rpow_const (y := d)).comp
      (ENNReal.continuous_ofReal.comp continuous_abs)
  have hleft : Tendsto (fun k : ℕ =>
      ‖PParabolic.Analysis.Internal.SpatialLpMollification.smooth (r k) F x‖ₑ ^ d)
      atTop (𝓝 (‖F x‖ₑ ^ d)) := by
    simpa only [Function.comp_def, r, F, D, Real.enorm_eq_ofReal_abs] using
      (hcont.continuousAt.tendsto.comp hpoint)
  have hineq : ∀ᶠ k : ℕ in atTop,
      ‖PParabolic.Analysis.Internal.SpatialLpMollification.smooth (r k) F x‖ₑ ^ d ≤
        ENNReal.ofReal d *
          (∫⁻ y, ‖PParabolic.Analysis.Internal.SpatialLpMollification.smooth (r k) F y‖ₑ ^
            (2 / p.conjugate) * ‖PParabolic.Analysis.Internal.SpatialLpMollification.smooth (r k) G y‖ₑ) := by
    filter_upwards [hsmall] with k hk
    exact dr2_smooth_mollification_first_link a b p u hL2 (r k) hk x
  have hpass := le_of_tendsto_of_tendsto hleft hright hineq
  simpa only [F, G, d] using hpass

private theorem dr2_zero_extension_first_link_bundle (a b : ℝ) (p : PParabolic.Exponent)
    (u : PParabolic.FunctionSpaces.W10pFunction (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b) p.q)
    (hL2 : MemLp u.toW1pFunction.toFun 2
      (volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b))) :
    dr2ZeroExtensionFirstLinkBundle a b p u := by
  classical
  dsimp only [dr2ZeroExtensionFirstLinkBundle]
  exact ⟨dr2_smooth_mollification_first_link a b p u hL2,
    dr2_zero_extension_mixed_integral_limit a b p u hL2,
    dr2_zero_extension_first_link a b p u hL2⟩

private theorem mixed_holder (p : PParabolic.Exponent) (F G : PParabolic.Space 1 → ℝ)
    (hF : AEStronglyMeasurable F volume) (hG : AEStronglyMeasurable G volume) :
    (∫⁻ y, ‖F y‖ₑ ^ (2 / p.conjugate) * ‖G y‖ₑ) ≤
      (∫⁻ y, ‖G y‖ₑ ^ p.val) ^ (1 / p.val) *
        (∫⁻ y, ‖F y‖ₑ ^ (2 : ℝ)) ^ (1 / p.conjugate) := by
  have hp' : 0 < p.conjugate := by
    dsimp [PParabolic.Exponent.conjugate]
    exact div_pos p.pos (sub_pos.mpr p.one_lt)
  have hdp : (2 / p.conjugate) * p.conjugate = 2 := by
    field_simp
  let A : PParabolic.Space 1 → ℝ≥0∞ := fun y => ‖G y‖ₑ
  let B : PParabolic.Space 1 → ℝ≥0∞ := fun y => ‖F y‖ₑ ^ (2 / p.conjugate)
  have hA : AEMeasurable A volume := hG.aemeasurable.enorm
  have hB : AEMeasurable B volume := by
    exact (ENNReal.continuous_rpow_const (y := 2 / p.conjugate)).measurable.comp_aemeasurable hF.aemeasurable.enorm
  have hhc : p.val.HolderConjugate p.conjugate := by
    simpa [PParabolic.Exponent.conjugate, Real.conjExponent] using
      (Real.HolderConjugate.conjExponent p.one_lt)
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hhc hA hB
  have hBq : (∫⁻ y, B y ^ p.conjugate) = ∫⁻ y, ‖F y‖ₑ ^ (2 : ℝ) := by
    apply lintegral_congr_ae
    filter_upwards [] with y
    change (‖F y‖ₑ ^ (2 / p.conjugate)) ^ p.conjugate = _
    rw [← ENNReal.rpow_mul, hdp]
  calc
    _ = ∫⁻ y, A y * B y := by simp [A, B, mul_comm]
    _ ≤ (∫⁻ y, A y ^ p.val) ^ (1 / p.val) *
          (∫⁻ y, B y ^ p.conjugate) ^ (1 / p.conjugate) := hh
    _ = _ := by rw [hBq]
private theorem mixed_holder_scaled (p : PParabolic.Exponent) (F G : PParabolic.Space 1 → ℝ)
    (hF : AEStronglyMeasurable F volume) (hG : AEStronglyMeasurable G volume) :
    ENNReal.ofReal (1 + 2 / p.conjugate) *
      (∫⁻ y, ‖F y‖ₑ ^ (2 / p.conjugate) * ‖G y‖ₑ) ≤
    ENNReal.ofReal (1 + 2 / p.conjugate) *
      (∫⁻ y, ‖G y‖ₑ ^ p.val) ^ (1 / p.val) *
      (∫⁻ y, ‖F y‖ₑ ^ (2 : ℝ)) ^ (1 / p.conjugate) := by
  calc
    _ ≤ ENNReal.ofReal (1 + 2 / p.conjugate) *
        ((∫⁻ y, ‖G y‖ₑ ^ p.val) ^ (1 / p.val) *
          (∫⁻ y, ‖F y‖ₑ ^ (2 : ℝ)) ^ (1 / p.conjugate)) := by
      gcongr
      exact mixed_holder p F G hF hG
    _ = _ := by ac_rfl

private abbrev dr2MixedHolderConclusion (a b : ℝ) (p : PParabolic.Exponent)
    (u : PParabolic.FunctionSpaces.W10pFunction (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b) p.q) : Prop :=
  let F := (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b).indicator u.toFun
  let G := (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b).indicator (fun x => u.grad x 0)
  ENNReal.ofReal (1 + 2 / p.conjugate) *
      (∫⁻ y, ‖F y‖ₑ ^ (2 / p.conjugate) * ‖G y‖ₑ) ≤
    ENNReal.ofReal (1 + 2 / p.conjugate) *
      (∫⁻ y, ‖G y‖ₑ ^ p.val) ^ (1 / p.val) *
      (∫⁻ y, ‖F y‖ₑ ^ (2 : ℝ)) ^ (1 / p.conjugate)

private theorem dr2_mixed_holder (a b : ℝ) (p : PParabolic.Exponent)
    (u : PParabolic.FunctionSpaces.W10pFunction (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b) p.q)
    (hL2 : MemLp u.toFun 2 (volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b))) :
    dr2MixedHolderConclusion a b p u := by
  have h := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21_zero_extension_claim a b p u hL2
  have hF := h.2.2.2.1.aestronglyMeasurable
  have hG : AEStronglyMeasurable ((PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b).indicator
      (fun x => u.grad x 0)) volume := by
    simpa only [Measure.restrict_univ] using (h.2.2.2.2.1 0).aestronglyMeasurable
  simpa only [dr2MixedHolderConclusion, Measure.restrict_univ] using
    mixed_holder_scaled p _ _ hF hG

private abbrev dr2OneDimensionalStatement (p : PParabolic.Exponent) : Prop :=
∀ (a₀ b₀ : ℝ), a₀ < b₀ → ∀ (a b : ℝ), a < b →
    let K : Set (PParabolic.Space 1) := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a₀ b₀
    let μx : Measure (PParabolic.Space 1) := volume.restrict K
    let μt : Measure ℝ := volume.restrict (Ioo a b)
    let μ : Measure (PParabolic.Space 1 × ℝ) := μx.prod μt
    ∀ (v : PParabolic.Space 1 × ℝ → ℝ) (g : PParabolic.Space 1 × ℝ → PParabolic.HilbertVec 1),
      AEStronglyMeasurable v μ → MemLp g p.q μ →
      (∀ᵐ t ∂μt, ∃ u : PParabolic.FunctionSpaces.W10pFunction K p.q,
        (fun x => v (x,t)) =ᵐ[μx] u.toFun ∧
        (fun x => g (x,t)) =ᵐ[μx]
          (fun x => PParabolic.HilbertVec.ofVec (u.grad x)) ∧
        MemLp (fun x => v (x,t)) 2 μx) →
      essSup (fun t => ∫⁻ x, ‖v (x,t)‖ₑ ^ (2:ℝ) ∂μx) μt ≠ ⊤ →
      (∀ᵐ t ∂μt,
        (∫⁻ x, ‖v (x,t)‖ₑ ^ (3*p.val) ∂μx ≤
          ENNReal.ofReal (1+2*(p.val-1)/p.val)^p.val *
            (∫⁻ x, ‖g (x,t) 0‖ₑ ^ p.val ∂μx) *
            (∫⁻ x, ‖v (x,t)‖ₑ ^ (2:ℝ) ∂μx)^p.val) ∧
        (ENNReal.ofReal (1+2*(p.val-1)/p.val)^p.val *
            (∫⁻ x, ‖g (x,t) 0‖ₑ ^ p.val ∂μx) *
            (∫⁻ x, ‖v (x,t)‖ₑ ^ (2:ℝ) ∂μx)^p.val ≤
          ENNReal.ofReal (1+2*(p.val-1)/p.val)^p.val *
            (essSup (fun t => ∫⁻ x, ‖v (x,t)‖ₑ ^ (2:ℝ) ∂μx) μt)^p.val *
            (∫⁻ x, ‖g (x,t) 0‖ₑ ^ p.val ∂μx))) ∧
      ((∫⁻ z, ‖v z‖ₑ ^ (3*p.val) ∂μ) ≤
        ENNReal.ofReal (1+2*(p.val-1)/p.val)^p.val *
          (essSup (fun t => ∫⁻ x, ‖v (x,t)‖ₑ ^ (2:ℝ) ∂μx) μt)^p.val *
          (∫⁻ z, ‖g z 0‖ₑ ^ p.val ∂μ) ∧
       (∫⁻ z, ‖v z‖ₑ ^ (3*p.val) ∂μ) < ⊤) ∧
      (∀ᵐ t ∂μt, ∃ u : PParabolic.FunctionSpaces.W10pFunction K p.q,
        (fun x => v (x,t)) =ᵐ[μx] u.toFun ∧
        (fun x => g (x,t)) =ᵐ[μx]
          (fun x => PParabolic.HilbertVec.ofVec (u.grad x)) ∧
        MemLp (fun x => v (x,t)) 2 μx ∧
        MemLp u.toFun 2 (volume.restrict K) ∧
        PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21ZeroExtensionConclusion a₀ b₀ p u ∧
        dr2FixedCutoffConclusion a₀ b₀ p u ∧
        PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21MollificationConclusion a₀ b₀ p u ∧
        PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21LimitPassageConclusion a₀ b₀ p u ∧
        dr2ZeroExtensionFirstLinkBundle a₀ b₀ p u ∧
        dr2MixedHolderConclusion a₀ b₀ p u ∧
        dr2ZeroExtensionIntegralChain a₀ b₀ p u) ∧
      (∀ᵐ t ∂μt,
        ∫⁻ x, ‖v (x,t)‖ₑ ^ (2:ℝ) ∂μx ≤
          essSup (fun t => ∫⁻ x, ‖v (x,t)‖ₑ ^ (2:ℝ) ∂μx) μt)

/-- The one-dimensional parabolic Sobolev inequality, including the slice and
Tonelli estimates. -/
private theorem dr2_one_dimensional_claim (p : PParabolic.Exponent) : dr2OneDimensionalStatement p := by
  intro a₀ b₀ hab₀ a b hab
  dsimp only
  intro v g hv hg hslices hS
  let D : Set (PParabolic.Space 1) := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a₀ b₀
  let μx : Measure (PParabolic.Space 1) := volume.restrict D
  let μt : Measure ℝ := volume.restrict (Ioo a b)
  let μ : Measure (PParabolic.Space 1 × ℝ) := μx.prod μt
  have hcoord : MemLp (fun z : PParabolic.Space 1 × ℝ => g z 0) p.q
      ((volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a₀ b₀)).prod
        (volume.restrict (Ioo a b))) := by
    have h := hg.continuousLinearMap_comp (PParabolic.FunctionSpaces.Internal.sobolevCoordinate (0 : Fin 1))
    have heq : (fun z : PParabolic.Space 1 × ℝ => PParabolic.FunctionSpaces.Internal.sobolevCoordinate (0 : Fin 1) (g z)) =
        (fun z => g z 0) := by
      funext z
      rfl
    rw [← heq]
    exact h
  have hslices' : ∀ᵐ t ∂μt,
      ∃ u : PParabolic.FunctionSpaces.W10pFunction (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a₀ b₀) p.q,
        (fun x => v (x,t)) =ᵐ[volume.restrict
          (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a₀ b₀)] u.toFun ∧
        (fun x => g (x,t) 0) =ᵐ[volume.restrict
          (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a₀ b₀)]
            (fun x => u.grad x 0) ∧
        MemLp (fun x => v (x,t)) 2 (volume.restrict
          (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a₀ b₀)) := by
    filter_upwards [hslices] with t ht
    obtain ⟨u,hvSlice,hgSlice,hL2⟩ := ht
    refine ⟨u,hvSlice,?_,hL2⟩
    filter_upwards [hgSlice] with x hx
    simpa using congrArg (fun y : PParabolic.HilbertVec 1 => y 0) hx
  have hline := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr22_time_slice_integrated_claim
    a₀ b₀ a b hab₀ hab p v
    (fun z => g z 0) hv hcoord hslices' hS
  have hdetails : ∀ᵐ t ∂μt,
      ∃ u : PParabolic.FunctionSpaces.W10pFunction (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a₀ b₀) p.q,
      (fun x => v (x,t)) =ᵐ[volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a₀ b₀)] u.toFun ∧
      (fun x => g (x,t)) =ᵐ[volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a₀ b₀)]
        (fun x => PParabolic.HilbertVec.ofVec (u.grad x)) ∧
      MemLp (fun x => v (x,t)) 2 (volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a₀ b₀)) ∧
      MemLp u.toFun 2 (volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a₀ b₀)) ∧
      PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21ZeroExtensionConclusion a₀ b₀ p u ∧
      dr2FixedCutoffConclusion a₀ b₀ p u ∧
      PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21MollificationConclusion a₀ b₀ p u ∧
      PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21LimitPassageConclusion a₀ b₀ p u ∧
      dr2ZeroExtensionFirstLinkBundle a₀ b₀ p u ∧
      dr2MixedHolderConclusion a₀ b₀ p u ∧
      dr2ZeroExtensionIntegralChain a₀ b₀ p u := by
    filter_upwards [hslices] with t ht
    obtain ⟨u,hvSlice,hgSlice,hL2⟩ := ht
    have huL2 : MemLp u.toFun 2 μx := MemLp.ae_eq hvSlice hL2
    exact ⟨u,hvSlice,hgSlice,hL2,
      huL2,
      PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21_zero_extension_claim a₀ b₀ p u huL2,
      dr2_fixed_cutoff a₀ b₀ p u,
      PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21_mollification_claim a₀ b₀ p u huL2,
      PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21_limit_passage_claim a₀ b₀ p u huL2,
      dr2_zero_extension_first_link_bundle a₀ b₀ p u huL2,
      dr2_mixed_holder a₀ b₀ p u huL2,
      dr2_zero_extension_integral_chain a₀ b₀ p u huL2⟩
  have hSbound : ∀ᵐ t ∂μt,
      ∫⁻ x, ‖v (x,t)‖ₑ ^ (2:ℝ) ∂μx ≤
        essSup (fun t => ∫⁻ x, ‖v (x,t)‖ₑ ^ (2:ℝ) ∂μx) μt :=
    ENNReal.ae_le_essSup (μ := μt)
      (fun t => ∫⁻ x, ‖v (x,t)‖ₑ ^ (2:ℝ) ∂μx)
  simpa only [μ, μx, D, μt] using ⟨hline.1, ⟨hline.2, ⟨hdetails, hSbound⟩⟩⟩

private theorem dr2_hilbert_norm_one (u : PParabolic.HilbertVec 1) : ‖u‖ = ‖u 0‖ := by
  rw [PiLp.norm_eq_sum (p := (2 : ENNReal))
    (by norm_num : 0 < (2 : ENNReal).toReal) u]
  simp only [ENNReal.toReal_ofNat, Finset.univ_unique, Finset.sum_singleton,
    Real.norm_eq_abs]
  rw [← Real.sqrt_eq_rpow]
  simp only [Fin.default_eq_zero]
  simpa using Real.sqrt_sq_eq_abs (|u.ofLp 0|)

/-- The composition of the two dimensional cases on the original cube and
time interval data. -/
private theorem dr2_compose_dimension_cases (n : ℕ) (hn : 1 ≤ n) (p : PParabolic.Exponent) :
    ∃ C : ℝ, 0 < C ∧ ((∀ (x₀ : PParabolic.Space n) (R : ℝ), 0 < R →
    ∀ (a b : ℝ), a < b →
    let K : Set (PParabolic.Space n) := {x | ∀ i, |x i - x₀ i| < R}
    let μx : Measure (PParabolic.Space n) := volume.restrict K
    let μt : Measure ℝ := volume.restrict (Ioo a b)
    let μ : Measure (PParabolic.Space n × ℝ) := μx.prod μt
    ∀ (v : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      AEStronglyMeasurable v μ → MemLp g p.q μ →
      (∀ᵐ t ∂μt, ∃ u : PParabolic.FunctionSpaces.W10pFunction K p.q,
        (fun x => v (x,t)) =ᵐ[μx] u.toFun ∧
        (fun x => g (x,t)) =ᵐ[μx]
          (fun x => PParabolic.HilbertVec.ofVec (u.grad x)) ∧
        MemLp (fun x => v (x,t)) 2 μx) →
      essSup (fun t => ∫⁻ x, ‖v (x,t)‖ₑ ^ (2:ℝ) ∂μx) μt ≠ ⊤ →
      (∫⁻ z, ‖v z‖ₑ ^ (p.val*(n+2)/(n:ℝ)) ∂μ ≤
          ENNReal.ofReal C *
            (essSup (fun t => ∫⁻ x, ‖v (x,t)‖ₑ ^ (2:ℝ) ∂μx) μt) ^
              (p.val/(n:ℝ)) *
            (∫⁻ z, ‖g z‖ₑ ^ p.val ∂μ))) ∧ dr2OneDimensionalStatement p) := by
  by_cases hn2 : 2 ≤ n
  · obtain ⟨C,hC,hmain⟩ := dr2_high_dimensional_claim n hn2 p
    refine ⟨C,hC,⟨?_,dr2_one_dimensional_claim p⟩⟩
    intro x₀ R hR a b hab
    dsimp only
    intro v g hv hg hslices hS
    let K : Set (PParabolic.Space n) := {x | ∀ i, |x i - x₀ i| < R}
    have hKopen : IsOpen K := by
      simp only [K, Set.ofPred_forall]
      exact isOpen_iInter_of_finite (fun i : Fin n =>
        isOpen_lt ((continuous_apply i).sub continuous_const).abs continuous_const)
    have hKbounded : Bornology.IsBounded K := by
      apply (isBounded_iff_forall_norm_le).2
      refine ⟨R+‖x₀‖, fun x hx => ?_⟩
      have hdiff : ‖x-x₀‖ ≤ R := by
        apply (pi_norm_le_iff_of_nonneg hR.le).2
        intro i
        simpa [Pi.sub_apply, Real.norm_eq_abs] using (hx i).le
      calc
        ‖x‖ = ‖(x-x₀)+x₀‖ := by rw [sub_add_cancel]
        _ ≤ ‖x-x₀‖ + ‖x₀‖ := norm_add_le _ _
        _ ≤ R + ‖x₀‖ := add_le_add_left hdiff _
    have hbound := hmain K hKopen hKbounded a b hab v g hv hg hslices hS
    have hVmeas : AEMeasurable
        (fun z : PParabolic.Space n × ℝ => ‖v z‖ₑ ^ (p.val*(n+2)/(n:ℝ)))
        ((volume.restrict K).prod (volume.restrict (Ioo a b))) :=
      hv.enorm.pow_const _
    have hVprod :
        (∫⁻ z, ‖v z‖ₑ ^ (p.val*(n+2)/(n:ℝ))
          ∂((volume.restrict K).prod (volume.restrict (Ioo a b)))) =
        ∫⁻ t, ∫⁻ x, ‖v (x,t)‖ₑ ^ (p.val*(n+2)/(n:ℝ))
          ∂volume.restrict K ∂volume.restrict (Ioo a b) :=
      lintegral_prod_symm _ hVmeas
    have hGmeas : AEMeasurable
        (fun z : PParabolic.Space n × ℝ => ‖g z‖ₑ ^ p.val)
        ((volume.restrict K).prod (volume.restrict (Ioo a b))) :=
      hg.aestronglyMeasurable.enorm.pow_const _
    have hGprod :
        (∫⁻ z, ‖g z‖ₑ ^ p.val
          ∂((volume.restrict K).prod (volume.restrict (Ioo a b)))) =
        ∫⁻ t, ∫⁻ x, ‖g (x,t)‖ₑ ^ p.val
          ∂volume.restrict K ∂volume.restrict (Ioo a b) :=
      lintegral_prod_symm _ hGmeas
    calc
      _ = ∫⁻ t, ∫⁻ x, ‖v (x,t)‖ₑ ^ (p.val*(n+2)/(n:ℝ))
            ∂volume.restrict K ∂volume.restrict (Ioo a b) := hVprod
      _ ≤ ENNReal.ofReal C *
            (essSup (fun t => ∫⁻ x, ‖v (x,t)‖ₑ ^ (2:ℝ)
              ∂volume.restrict K) (volume.restrict (Ioo a b))) ^
                (p.val/(n:ℝ)) *
            (∫⁻ t, ∫⁻ x, ‖g (x,t)‖ₑ ^ p.val
              ∂volume.restrict K ∂volume.restrict (Ioo a b)) := hbound.1
      _ = _ := by rw [← hGprod]
  · have hn1 : n = 1 := by omega
    subst n
    let d : ℝ := 1 + 2*(p.val-1)/p.val
    have hd : 0 < d := by
      have hpm : 0 < p.val - 1 := sub_pos.mpr p.one_lt
      have hfrac : 0 < 2*(p.val-1)/p.val :=
        div_pos (mul_pos (by norm_num) hpm) p.pos
      dsimp [d]
      linarith
    let C : ℝ := d ^ p.val
    have hC : 0 < C := by
      dsimp [C]
      exact Real.rpow_pos_of_pos hd _
    have hcoef : ENNReal.ofReal C = ENNReal.ofReal d ^ p.val := by
      dsimp [C]
      exact (ENNReal.ofReal_rpow_of_nonneg hd.le p.pos.le).symm
    refine ⟨C,hC,⟨?_,dr2_one_dimensional_claim p⟩⟩
    intro x₀ R hR a b hab
    dsimp only
    intro v g hv hg hslices hS
    let K : Set (PParabolic.Space 1) := {x | ∀ i, |x i - x₀ i| < R}
    let a₀ : ℝ := x₀ 0 - R
    let b₀ : ℝ := x₀ 0 + R
    have hKinterval : K = PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a₀ b₀ := by
      ext x
      simp only [K, a₀, b₀, Set.mem_ofPred_eq, PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain, Set.mem_Ioo]
      constructor
      · intro hx
        have hx0 := hx 0
        rw [abs_lt] at hx0
        constructor <;> linarith
      · rintro ⟨hlo,hhi⟩ i
        fin_cases i
        change |x 0 - x₀ 0| < R
        rw [abs_lt]
        constructor <;> linarith
    have hKliteral : {x : PParabolic.Space 1 | ∀ i, |x i - x₀ i| < R} =
        PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a₀ b₀ := by simpa only [K] using hKinterval
    rw [hKliteral] at hv hg hslices hS ⊢
    obtain ⟨_hSlices,⟨hBound,_hdetails⟩⟩ := dr2_one_dimensional_claim p
      a₀ b₀ (by dsimp [a₀,b₀]; linarith) a b hab v g hv hg hslices hS
    have hineq := hBound.1
    have hnorm : ∀ z : PParabolic.Space 1 × ℝ, ‖g z‖ₑ = ‖g z 0‖ₑ := by
      intro z
      calc
        ‖g z‖ₑ = ENNReal.ofReal ‖g z‖ := by simp
        _ = ENNReal.ofReal ‖g z 0‖ := congrArg ENNReal.ofReal
          (dr2_hilbert_norm_one (g z))
        _ = ‖g z 0‖ₑ := by rw [← ofReal_norm]
    have hE :
        (∫⁻ z, ‖g z‖ₑ ^ p.val
          ∂((volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a₀ b₀)).prod (volume.restrict (Ioo a b)))) =
        ∫⁻ z, ‖g z 0‖ₑ ^ p.val
          ∂((volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a₀ b₀)).prod (volume.restrict (Ioo a b))) := by
      apply lintegral_congr_ae
      filter_upwards with z
      rw [hnorm z]
    rw [← hE, ← hcoef] at hineq
    convert hineq using 1 <;> ring_nf

/-- The parabolic Sobolev inequality for every positive
dimension and every finite exponent above one. -/
theorem _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.exists_dr2_parabolic_sobolev (n : ℕ) (hn : 1 ≤ n) (p : PParabolic.Exponent) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : PParabolic.Space n) (R : ℝ), 0 < R →
    ∀ (a b : ℝ), a < b →
    let K : Set (PParabolic.Space n) := {x | ∀ i, |x i - x₀ i| < R}
    let μx : Measure (PParabolic.Space n) := volume.restrict K
    let μt : Measure ℝ := volume.restrict (Ioo a b)
    let μ : Measure (PParabolic.Space n × ℝ) := μx.prod μt
    ∀ (v : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      AEStronglyMeasurable v μ → MemLp g p.q μ →
      (∀ᵐ t ∂μt, ∃ u : PParabolic.FunctionSpaces.W10pFunction K p.q,
        (fun x => v (x,t)) =ᵐ[μx] u.toFun ∧
        (fun x => g (x,t)) =ᵐ[μx]
          (fun x => PParabolic.HilbertVec.ofVec (u.grad x)) ∧
        MemLp (fun x => v (x,t)) 2 μx) →
      essSup (fun t => ∫⁻ x, ‖v (x,t)‖ₑ ^ (2:ℝ) ∂μx) μt ≠ ⊤ →
      (∫⁻ z, ‖v z‖ₑ ^ (p.val*(n+2)/(n:ℝ)) ∂μ ≤
          ENNReal.ofReal C *
            (essSup (fun t => ∫⁻ x, ‖v (x,t)‖ₑ ^ (2:ℝ) ∂μx) μt) ^
              (p.val/(n:ℝ)) *
            (∫⁻ z, ‖g z‖ₑ ^ p.val ∂μ)) := by
  obtain ⟨C,hC,⟨hmain,_hOneDimensional⟩⟩ := Wiener.Resolutivity.Regularity.dr2_compose_dimension_cases n hn p
  exact ⟨C,hC,hmain⟩

end Wiener.Resolutivity.Regularity
end
