/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Continuity.LocalFluxBound
import PParabolic.Existence.Resolutivity.Argument.LocalDifferenceCoercivity
import PParabolic.Equation.Operator.Flux.Singular
import PParabolic.Regularity.Resolutivity.Flux.WeightedHolder
import PParabolic.Analysis.SmoothCompactCutoff
import PParabolic.Comparison.DifferenceEnergy.PowerCalculus
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Argument
end Wiener.Resolutivity.Argument


@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped ENNReal
open Topology
open Wiener.LocalEnergy.Weak

namespace Wiener.Resolutivity.Argument

private theorem memLp_top_ae_norm_bound {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α}
    {f : α → E} (hf : MemLp f ∞ μ) :
    ∀ᵐ x ∂μ, ‖f x‖ ≤ (eLpNorm f ∞ μ).toReal := by
  have htop : eLpNorm f ∞ μ ≠ ∞ := hf.eLpNorm_ne_top
  have heq : eLpNormEssSup f μ = ENNReal.ofReal (eLpNorm f ∞ μ).toReal := by
    calc
      eLpNormEssSup f μ = eLpNorm f ∞ μ := (eLpNorm_exponent_top).symm
      _ = _ := (ENNReal.ofReal_toReal htop).symm
  filter_upwards [enorm_ae_le_eLpNormEssSup f μ] with x hx
  have hx' : ‖f x‖ₑ ≤ ENNReal.ofReal (eLpNorm f ∞ μ).toReal := by
    simpa only [heq] using hx
  have hxreal := ENNReal.toReal_mono (by simp) hx'
  have hnon : 0 ≤ (eLpNorm f ∞ μ).toReal := ENNReal.toReal_nonneg
  simpa using hxreal

private theorem scalar_density_bound (p : PParabolic.Exponent)
    (a s : ℝ) (ha : 0 ≤ a) (hs : a ≤ s) :
    a ^ (2 : ℝ) / s ^ (2 - p.val) ≤ s ^ p.val := by
  have hs0 : 0 ≤ s := ha.trans hs
  by_cases hsz : s = 0
  · have : a = 0 := by linarith
    subst s
    subst a
    simp only [Real.zero_rpow (by norm_num : (2 : ℝ) ≠ 0), zero_div]
    exact Real.rpow_nonneg (le_rfl : 0 ≤ (0 : ℝ)) _
  have hsp : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hsz)
  have hd : 0 < s ^ (2 - p.val) := Real.rpow_pos_of_pos hsp _
  apply (div_le_iff₀ hd).2
  have hsq : a ^ (2 : ℝ) ≤ s ^ (2 : ℝ) :=
    Real.rpow_le_rpow ha hs (by norm_num)
  calc
    _ ≤ s ^ (2 : ℝ) := hsq
    _ = s ^ p.val * s ^ (2 - p.val) := by
      rw [← Real.rpow_add hsp]
      congr 1
      ring

private theorem p_rpow_integral_limit
    {ι : Type*} {l : Filter ι} {f : ι → ℝ} (p : PParabolic.Exponent)
    (hf : Tendsto f l (𝓝 0)) :
    Tendsto (fun i => f i ^ (1 / p.val)) l (𝓝 0) := by
  have hq : 0 ≤ 1 / p.val := div_nonneg (by norm_num) p.pos.le
  have hqne : 1 / p.val ≠ 0 := div_ne_zero one_ne_zero p.pos.ne'
  have hc : ContinuousAt (fun x : ℝ => x ^ (1 / p.val)) 0 :=
    (Real.continuous_rpow_const hq).continuousAt
  have h := hc.tendsto.comp hf
  rw [Real.zero_rpow hqne] at h
  change Tendsto (fun i => f i ^ (1 / p.val)) l (𝓝 0) at h
  exact h

/-- Assuming `hidentity` holds eventually and the stated energy and norm bounds, the local
gradient sequence is Cauchy in `L^p`. The cutoff equals one on the compact set, and the
uniform `L^p` bound for the source weight is included with the conclusion. -/
private theorem local_gradient_cauchy_fixed_cutoff {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) {Q U K : Set (PParabolic.Space n × ℝ)}
    (hU : IsOpen U) (hUQ : U ⊆ Q) (hK : IsCompact K) (hKQ : K ⊆ Q)
    (a : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (v : PParabolic.Space n × ℝ → ℝ)
    (vk : ℕ → PParabolic.Space n × ℝ → ℝ) (g : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (ha : MemLp a p.q (volume.restrict Q))
    (hv : MemLp v p.q (volume.restrict Q)) (_hv₂ : MemLp v 2 (volume.restrict Q))
    (hvk : ∀ k, MemLp (vk k) p.q (volume.restrict Q))
    (hvk₂ : ∀ k, MemLp (vk k) 2 (volume.restrict Q))
    (hg : ∀ k, MemLp (g k) p.q (volume.restrict Q))
    (B : ℝ) (hB : ∀ k, ‖(hg k).toLp (g k)‖ ≤ B)
    (hLp : Tendsto (fun k => eLpNorm (fun z => vk k z - v z) p.q
      (volume.restrict Q)) atTop (𝓝 0))
    (hL2 : Tendsto (fun k => eLpNorm (fun z => vk k z - v z) 2
      (volume.restrict Q)) atTop (𝓝 0))
    (henergy : ∀ k, PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Q (vk k) (g k))
    (η : PParabolic.Analysis.smoothTestSubmodule U)
    (hηK : ∀ z ∈ K, η.val z = 1)
    (hidentity : ∀ᶠ kl : ℕ × ℕ in atTop ×ˢ atTop,
      (∫ z, η.val z ^ 2 * inner ℝ
        (PParabolic.Equation.pFlux p (a z + g kl.1 z) - PParabolic.Equation.pFlux p (a z + g kl.2 z))
        (g kl.1 z - g kl.2 z) ∂(volume.restrict Q)) =
      (∫ z, η.val z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val z *
        (vk kl.1 z - vk kl.2 z) ^ 2 ∂(volume.restrict Q)) -
      2 * ∫ z, η.val z * (vk kl.1 z - vk kl.2 z) *
        inner ℝ (PParabolic.Equation.pFlux p (a z + g kl.1 z) - PParabolic.Equation.pFlux p (a z + g kl.2 z))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val z) ∂(volume.restrict Q)) :
    Tendsto (fun kl : ℕ × ℕ =>
      (eLpNorm (fun z => g kl.1 z - g kl.2 z) p.q
        (volume.restrict K)).toReal) (atTop ×ˢ atTop) (𝓝 0) ∧
      (∀ k l, MemLp (fun z => ‖a z + g k z‖ + ‖a z + g l z‖) p.q
        (volume.restrict Q)) ∧
      ∃ M : ℝ, ∀ k l,
        (eLpNorm (fun z => ‖a z + g k z‖ + ‖a z + g l z‖) p.q
          (volume.restrict Q)).toReal ≤ M := by
  let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict Q
  let μK : Measure (PParabolic.Space n × ℝ) := volume.restrict K
  let J : ℕ → ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun k l z =>
    PParabolic.Equation.pFlux p (a z + g k z) - PParabolic.Equation.pFlux p (a z + g l z)
  let d : ℕ → ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun k l z => g k z - g l z
  let θ : PParabolic.Space n × ℝ → ℝ := fun z => min 1 |η.val z|
  have hμKle : μK ≤ μ := by
    dsimp [μ, μK]
    exact Measure.restrict_mono hKQ le_rfl
  have hηc : ContDiff ℝ (⊤ : ℕ∞) η.val := η.property.1
  have hηsupp : HasCompactSupport η.val := η.property.2.1
  have hθc : Continuous θ := by
    dsimp [θ]
    exact continuous_const.min (continuous_abs.comp hηc.continuous)
  have hθsupp : HasCompactSupport θ := by
    change HasCompactSupport ((fun x : ℝ => min 1 |x|) ∘ η.val)
    have hzero : (fun x : ℝ => min 1 |x|) 0 = 0 := by norm_num
    apply hηsupp.mono
    exact Function.support_comp_subset hzero η.val
  have hθMem : MemLp θ ∞ μ := by
    have hθVol : MemLp θ ∞ volume := hθc.memLp_of_hasCompactSupport hθsupp
    dsimp [μ]
    exact hθVol.mono_measure Measure.restrict_le_self
  have hθrange (z : PParabolic.Space n × ℝ) : 0 ≤ θ z ∧ θ z ≤ 1 := by
    dsimp [θ]
    exact ⟨le_min (by norm_num) (abs_nonneg _), min_le_left _ _⟩
  have hθleη (z : PParabolic.Space n × ℝ) : θ z ≤ |η.val z| := by
    dsimp [θ]
    exact min_le_right _ _
  have hθK (z : PParabolic.Space n × ℝ) (hz : z ∈ K) : θ z = 1 := by
    simp [θ, hηK z hz]
  have hEtaTop : MemLp η.val ∞ μ := by
    have hηVol : MemLp η.val ∞ volume := hηc.continuous.memLp_of_hasCompactSupport hηsupp
    dsimp [μ]
    exact hηVol.mono_measure Measure.restrict_le_self
  obtain ⟨hFluxExists, hTimeRhs, hSpaceRhs, hRhs⟩ :=
    PParabolic.Regularity.Internal.Resolutivity.Argument.local_flux_bound_and_cutoff_rhs hn p hU hUQ a v vk g ha hv _hv₂ hvk hvk₂ hg B hB
      hLp hL2 henergy η
  obtain ⟨Cflux, hCflux, hFluxBound⟩ := hFluxExists
  have hpair : Tendsto (fun kl : ℕ × ℕ =>
      ∫ z, η.val z ^ 2 * inner ℝ (J kl.1 kl.2 z) (d kl.1 kl.2 z) ∂μ)
      (atTop ×ˢ atTop) (𝓝 0) := by
    have hEq : (fun kl : ℕ × ℕ =>
        (∫ z, η.val z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val z *
          (vk kl.1 z - vk kl.2 z) ^ 2 ∂μ) -
        2 * ∫ z, η.val z * (vk kl.1 z - vk kl.2 z) *
          inner ℝ (J kl.1 kl.2 z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val z) ∂μ) =ᶠ[atTop ×ˢ atTop]
      (fun kl : ℕ × ℕ =>
        ∫ z, η.val z ^ 2 * inner ℝ (J kl.1 kl.2 z) (d kl.1 kl.2 z) ∂μ) := by
      filter_upwards [hidentity] with kl hkl
      exact hkl.symm
    exact Filter.Tendsto.congr' hEq hRhs
  have hJMem (k l : ℕ) : MemLp (J k l) p.dual.q μ := by
    exact (hFluxBound k l).1
  have hEtaSqMem : MemLp (fun z => η.val z ^ (2 : ℝ)) ∞ μ := by
    have hm : MemLp (fun z => η.val z * η.val z) ∞ μ := hEtaTop.mul hEtaTop
    simpa [Real.rpow_natCast, pow_two] using hm
  have hthetaSqleEtaSq (z : PParabolic.Space n × ℝ) : θ z ^ 2 ≤ η.val z ^ 2 := by
    calc
      θ z ^ 2 ≤ |η.val z| ^ 2 := by
        have hdiff : 0 ≤ |η.val z| - θ z := sub_nonneg.mpr (hθleη z)
        have hsum : 0 ≤ |η.val z| + θ z :=
          add_nonneg (abs_nonneg _) (hθrange z).1
        nlinarith [mul_nonneg hdiff hsum]
      _ = η.val z ^ 2 := by simp
  have hthetaSqReal (z : PParabolic.Space n × ℝ) :
      θ z ^ (2 : ℝ) ≤ η.val z ^ (2 : ℝ) := by
    calc
      θ z ^ (2 : ℝ) = θ z ^ 2 := Real.rpow_natCast _ 2
      _ ≤ η.val z ^ 2 := hthetaSqleEtaSq z
      _ = η.val z ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
  have hInnerInt (k l : ℕ) :
      Integrable (fun z => inner ℝ (J k l z) (d k l z)) μ := by
    have hdMem : MemLp (d k l) p.q μ := (hg k).sub (hg l)
    have htriple : ENNReal.HolderTriple p.dual.q p.q 1 := p.holder_conjugate.symm
    have hprod : Integrable (fun z => ‖J k l z‖ * ‖d k l z‖) μ :=
      @MemLp.integrable_mul _ _ _ _ _ p.dual.q p.q _ _
        (hJMem k l).norm hdMem.norm htriple
    have hsmeas : AEStronglyMeasurable (fun z => inner ℝ (J k l z) (d k l z)) μ :=
      (hJMem k l).aestronglyMeasurable.inner hdMem.aestronglyMeasurable
    apply hprod.mono' hsmeas
    filter_upwards [] with z
    have hu := real_inner_le_norm (J k l z) (d k l z)
    have hl := real_inner_le_norm (-(J k l z)) (d k l z)
    have hl'' : -inner ℝ (J k l z) (d k l z) ≤
        ‖J k l z‖ * ‖d k l z‖ := by
      simpa only [inner_neg_left, norm_neg] using hl
    have hl' : -(‖J k l z‖ * ‖d k l z‖) ≤
        inner ℝ (J k l z) (d k l z) := by linarith
    have habs : |inner ℝ (J k l z) (d k l z)| ≤
        ‖J k l z‖ * ‖d k l z‖ := abs_le.mpr ⟨hl', hu⟩
    simpa only [Real.norm_eq_abs] using habs
  have hWeightedInnerMem (k l : ℕ) :
      MemLp (fun z => η.val z ^ (2 : ℝ) * inner ℝ (J k l z) (d k l z)) 1 μ := by
    have hi : MemLp (fun z => inner ℝ (J k l z) (d k l z)) 1 μ :=
      memLp_one_iff_integrable.mpr (hInnerInt k l)
    exact hi.mul hEtaSqMem
  have hWeightedInnerInt (k l : ℕ) :
      Integrable (fun z => η.val z ^ (2 : ℝ) * inner ℝ (J k l z) (d k l z)) μ :=
    memLp_one_iff_integrable.mp (hWeightedInnerMem k l)
  have hPairNonneg (kl : ℕ × ℕ) (z : PParabolic.Space n × ℝ) :
      0 ≤ inner ℝ (J kl.1 kl.2 z) (d kl.1 kl.2 z) := by
    by_cases hp : 2 < p.val
    · have hc := (PParabolic.Existence.Internal.Resolutivity.local_difference_coercivity p hp (a z) (g kl.1 z) (g kl.2 z)).1
      have hmono := (PParabolic.Existence.Internal.Resolutivity.local_difference_coercivity p hp (a z) (g kl.1 z) (g kl.2 z)).2
      exact le_trans (mul_nonneg hc.le (Real.rpow_nonneg (norm_nonneg _) _)) hmono
    · have hp' : p.val ≤ 2 := le_of_not_gt hp
      have hc := (PParabolic.Equation.Internal.singular_weighted_monotonicity p hp' hn (0 : NNReal)
        (a z + g kl.1 z) (a z + g kl.2 z)).1
      have hmono := (PParabolic.Equation.Internal.singular_weighted_monotonicity p hp' hn (0 : NNReal)
        (a z + g kl.1 z) (a z + g kl.2 z)).2
      have hmono' : (p.val - 1) * 2 ^ ((p.val - 2) / 2) *
          (‖g kl.1 z - g kl.2 z‖ ^ 2 /
            (‖a z + g kl.1 z‖ + ‖a z + g kl.2 z‖) ^ (2 - p.val)) ≤
          inner ℝ (J kl.1 kl.2 z) (d kl.1 kl.2 z) := by
        simpa only [J, d, PParabolic.Equation.Internal.regularizedFlux_zero_parameter, add_sub_add_left_eq_sub,
          NNReal.coe_zero, zero_add] using hmono
      have hnon : 0 ≤ ‖g kl.1 z - g kl.2 z‖ ^ 2 /
          (‖a z + g kl.1 z‖ + ‖a z + g kl.2 z‖) ^ (2 - p.val) := by
        positivity
      exact le_trans (mul_nonneg hc.le hnon) hmono'
  have hHnonneg (kl : ℕ × ℕ) :
      0 ≤ ∫ z, η.val z ^ 2 * inner ℝ (J kl.1 kl.2 z) (d kl.1 kl.2 z) ∂μ := by
    apply integral_nonneg
    intro z
    exact mul_nonneg (sq_nonneg _) (hPairNonneg kl z)
  let dθ : ℕ → ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun k l z => θ z • d k l z
  have hdθMem (k l : ℕ) : MemLp (dθ k l) p.q μ := by
    exact (hg k).sub (hg l) |>.smul hθMem
  have hdθMeas (k l : ℕ) : AEStronglyMeasurable (dθ k l) μ := (hdθMem k l).aestronglyMeasurable
  have hKLocalEq (kl : ℕ × ℕ) :
      d kl.1 kl.2 =ᵐ[μK] dθ kl.1 kl.2 := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    change d kl.1 kl.2 z = θ z • d kl.1 kl.2 z
    rw [hθK z hz]
    simp
  have hLocalLe (kl : ℕ × ℕ) :
      eLpNorm (d kl.1 kl.2) p.q μK ≤ eLpNorm (dθ kl.1 kl.2) p.q μ := by
    rw [eLpNorm_congr_ae (hKLocalEq kl)]
    exact eLpNorm_mono_measure _ hμKle
  let A : PParabolic.Space n × ℝ → ℝ := fun z => ‖a z‖
  let Gk : ℕ → PParabolic.Space n × ℝ → ℝ := fun k z => ‖g k z‖
  let R : ℕ → ℕ → PParabolic.Space n × ℝ → ℝ := fun k l z =>
    ‖a z + g k z‖ + ‖a z + g l z‖
  let Sbig : ℕ → ℕ → PParabolic.Space n × ℝ → ℝ := fun k l =>
    ((A + A) + Gk k) + Gk l
  have hA : MemLp A p.q μ := ha.norm
  have hAeq : lpNorm A p.q μ = lpNorm a p.q μ :=
    lpNorm_norm ha.aestronglyMeasurable p.q
  have hGk (k : ℕ) : MemLp (Gk k) p.q μ := (hg k).norm
  have hRMem (k l : ℕ) : MemLp (R k l) p.q μ := by
    exact ((ha.add (hg k)).norm).add ((ha.add (hg l)).norm)
  have hSbigMem (k l : ℕ) : MemLp (Sbig k l) p.q μ := by
    exact ((hA.add hA).add (hGk k)).add (hGk l)
  have hRnon (k l : ℕ) (z : PParabolic.Space n × ℝ) : 0 ≤ R k l z := by
    dsimp [R]
    positivity
  have hSbigNon (k l : ℕ) (z : PParabolic.Space n × ℝ) : 0 ≤ Sbig k l z := by
    dsimp [Sbig, A, Gk]
    positivity
  have hRleSbig (k l : ℕ) (z : PParabolic.Space n × ℝ) : R k l z ≤ Sbig k l z := by
    dsimp [R, Sbig, A, Gk]
    calc
      ‖a z + g k z‖ + ‖a z + g l z‖ ≤
          (‖a z‖ + ‖g k z‖) + (‖a z‖ + ‖g l z‖) :=
        add_le_add (norm_add_le _ _) (norm_add_le _ _)
      _ = (‖a z‖ + ‖a z‖ + ‖g k z‖) + ‖g l z‖ := by ring
  have hpq : 1 ≤ p.q := Fact.out
  have hSbigLpBound (k l : ℕ) :
      lpNorm (Sbig k l) p.q μ ≤ 2 * lpNorm A p.q μ + 2 * B := by
    have hAA : lpNorm (A + A) p.q μ ≤ lpNorm A p.q μ + lpNorm A p.q μ :=
      lpNorm_add_le hA hpq
    have hAAG : lpNorm ((A + A) + Gk k) p.q μ ≤
        lpNorm (A + A) p.q μ + lpNorm (Gk k) p.q μ :=
      lpNorm_add_le (hA.add hA) hpq
    have hS : lpNorm (Sbig k l) p.q μ ≤
        lpNorm ((A + A) + Gk k) p.q μ + lpNorm (Gk l) p.q μ :=
      lpNorm_add_le ((hA.add hA).add (hGk k)) hpq
    have hGkBound (j : ℕ) : lpNorm (Gk j) p.q μ ≤ B := by
      have hEq : lpNorm (Gk j) p.q μ = lpNorm (g j) p.q μ :=
        lpNorm_norm (hg j).aestronglyMeasurable p.q
      calc
        lpNorm (Gk j) p.q μ = lpNorm (g j) p.q μ := hEq
        _ = (eLpNorm (g j) p.q μ).toReal :=
          (toReal_eLpNorm (hg j).aestronglyMeasurable).symm
        _ = ‖(hg j).toLp (g j)‖ := (Lp.norm_toLp (g j) (hg j)).symm
        _ ≤ B := hB j
    calc
      lpNorm (Sbig k l) p.q μ ≤
          lpNorm ((A + A) + Gk k) p.q μ + lpNorm (Gk l) p.q μ := hS
      _ ≤ (lpNorm (A + A) p.q μ + lpNorm (Gk k) p.q μ) +
          lpNorm (Gk l) p.q μ := add_le_add hAAG le_rfl
      _ ≤ (lpNorm A p.q μ + lpNorm A p.q μ) + B + B := by
          gcongr <;> first | exact hAA | exact hGkBound _
      _ = 2 * lpNorm A p.q μ + 2 * B := by rw [hAeq]; ring
  have hLpAnon : 0 ≤ lpNorm a p.q μ := by
    rw [← toReal_eLpNorm ha.aestronglyMeasurable]
    exact ENNReal.toReal_nonneg
  have hBnon : 0 ≤ B := (norm_nonneg ((hg 0).toLp (g 0))).trans (hB 0)
  let M : ℝ := 2 * lpNorm a p.q μ + 2 * B
  have hMnon : 0 ≤ M := by dsimp [M]; positivity
  let Rrep : ℕ → ℕ → PParabolic.Space n × ℝ → ℝ := fun k l =>
    (hRMem k l).aestronglyMeasurable.mk (R k l)
  have hRrepMeas (k l : ℕ) : Measurable (Rrep k l) :=
    (hRMem k l).aestronglyMeasurable.measurable_mk
  have hRrepAE (k l : ℕ) : R k l =ᵐ[μ] Rrep k l :=
    (hRMem k l).aestronglyMeasurable.ae_eq_mk
  have hRrepMem (k l : ℕ) : MemLp (Rrep k l) p.q μ := by
    exact (memLp_congr_ae (hRrepAE k l)).mp (hRMem k l)
  have hRrepBound (k l : ℕ) : (eLpNorm (Rrep k l) p.q μ).toReal ≤ M := by
    have hmono : eLpNorm (R k l) p.q μ ≤ eLpNorm (Sbig k l) p.q μ := by
      apply eLpNorm_mono
      intro z
      rw [Real.norm_of_nonneg (hRnon k l z), Real.norm_of_nonneg (hSbigNon k l z)]
      exact hRleSbig k l z
    calc
      (eLpNorm (Rrep k l) p.q μ).toReal = (eLpNorm (R k l) p.q μ).toReal := by
        rw [eLpNorm_congr_ae (hRrepAE k l)]
      _ ≤ (eLpNorm (Sbig k l) p.q μ).toReal :=
        ENNReal.toReal_mono ((hSbigMem k l).eLpNorm_ne_top) hmono
      _ = lpNorm (Sbig k l) p.q μ :=
        toReal_eLpNorm (hSbigMem k l).aestronglyMeasurable
      _ ≤ M := by simpa only [M, hAeq] using hSbigLpBound k l
  have hdθR (k l : ℕ) : ∀ᵐ z ∂μ, ‖dθ k l z‖ ≤ Rrep k l z := by
    filter_upwards [hRrepAE k l] with z hrep
    rw [← hrep]
    have hnormθ : ‖θ z • d k l z‖ ≤ ‖d k l z‖ := by
      rw [norm_smul, Real.norm_of_nonneg (hθrange z).1]
      calc
        θ z * ‖d k l z‖ ≤ 1 * ‖d k l z‖ :=
          mul_le_mul_of_nonneg_right (hθrange z).2 (norm_nonneg _)
        _ = ‖d k l z‖ := one_mul _
    calc
      ‖dθ k l z‖ = ‖θ z • d k l z‖ := rfl
      _ ≤ ‖d k l z‖ := hnormθ
      _ = ‖(a z + g k z) - (a z + g l z)‖ := by
        congr 1
        simp [d, add_sub_add_left_eq_sub]
      _ ≤ R k l z := norm_sub_le _ _
  let H : ℕ × ℕ → ℝ := fun kl =>
    ∫ z, η.val z ^ (2 : ℝ) * inner ℝ (J kl.1 kl.2 z) (d kl.1 kl.2 z) ∂μ
  have hHeq : H = fun kl =>
      ∫ z, η.val z ^ 2 * inner ℝ (J kl.1 kl.2 z) (d kl.1 kl.2 z) ∂μ := by
    funext kl
    apply integral_congr_ae
    filter_upwards [] with z
    exact congrArg (fun x : ℝ => x * inner ℝ (J kl.1 kl.2 z) (d kl.1 kl.2 z))
      (Real.rpow_natCast (η.val z) 2)
  have hHlim : Tendsto H (atTop ×ˢ atTop) (𝓝 0) := by
    rw [hHeq]
    exact hpair
  have hHnon (kl : ℕ × ℕ) : 0 ≤ H kl := by
    apply integral_nonneg
    intro z
    have hηeq : η.val z ^ (2 : ℝ) = η.val z ^ 2 := Real.rpow_natCast _ 2
    have hηsq : 0 ≤ η.val z ^ (2 : ℝ) := by
      rw [hηeq]
      exact sq_nonneg _
    exact mul_nonneg hηsq (hPairNonneg kl z)
  have hpq0 : p.q ≠ 0 := (ENNReal.ofReal_pos.mpr p.pos).ne'
  have hpqTop : p.q ≠ ∞ := by simp [PParabolic.Exponent.q]
  have hGlobalLimit : Tendsto (fun kl : ℕ × ℕ =>
      (eLpNorm (dθ kl.1 kl.2) p.q μ).toReal) (atTop ×ˢ atTop) (𝓝 0) := by
    by_cases hp : 2 < p.val
    · let c : ℝ := (2 : ℝ) ^ (2 - p.val) / (p.val - 1)
      have hc : 0 < c := by
        dsimp [c]
        exact (PParabolic.Existence.Internal.Resolutivity.local_difference_coercivity p hp (0 : PParabolic.HilbertVec n) 0 0).1
      have hθpow (z : PParabolic.Space n × ℝ) : θ z ^ p.val ≤ θ z ^ (2 : ℝ) := by
        by_cases hz : θ z = 0
        · rw [hz]
          simp [Real.zero_rpow p.pos.ne', Real.zero_rpow (by norm_num : (2 : ℝ) ≠ 0)]
        · have hθpos : 0 < θ z := lt_of_le_of_ne (hθrange z).1 (Ne.symm hz)
          exact Real.rpow_le_rpow_of_exponent_ge
            (x := θ z) (y := p.val) (z := (2 : ℝ)) hθpos (hθrange z).2 (by linarith)
      have hnormθpow (kl : ℕ × ℕ) (z : PParabolic.Space n × ℝ) :
          ‖dθ kl.1 kl.2 z‖ ^ p.val =
            θ z ^ p.val * ‖d kl.1 kl.2 z‖ ^ p.val := by
        calc
          ‖dθ kl.1 kl.2 z‖ ^ p.val =
              (θ z * ‖d kl.1 kl.2 z‖) ^ p.val := by
                change ‖θ z • d kl.1 kl.2 z‖ ^ p.val = _
                rw [norm_smul, Real.norm_of_nonneg (hθrange z).1]
          _ = θ z ^ p.val * ‖d kl.1 kl.2 z‖ ^ p.val :=
            Real.mul_rpow (x := θ z) (y := ‖d kl.1 kl.2 z‖) (z := p.val)
              (hθrange z).1 (norm_nonneg _)
      have hFInt (kl : ℕ × ℕ) :
          Integrable (fun z => ‖dθ kl.1 kl.2 z‖ ^ p.val) μ := by
        simpa only [PParabolic.Exponent.q_toReal] using
          (hdθMem kl.1 kl.2).integrable_norm_rpow hpq0 hpqTop
      let F : ℕ × ℕ → ℝ := fun kl =>
        ∫ z, ‖dθ kl.1 kl.2 z‖ ^ p.val ∂μ
      have hFnon (kl : ℕ × ℕ) : 0 ≤ F kl := by
        apply integral_nonneg
        intro z
        exact Real.rpow_nonneg (norm_nonneg _) _
      have hFbound (kl : ℕ × ℕ) : c * F kl ≤ H kl := by
        have hPoint : ∀ z, c * ‖dθ kl.1 kl.2 z‖ ^ p.val ≤
            η.val z ^ (2 : ℝ) * inner ℝ (J kl.1 kl.2 z) (d kl.1 kl.2 z) := by
          intro z
          have hB9 := PParabolic.Existence.Internal.Resolutivity.local_difference_coercivity p hp (a z) (g kl.1 z) (g kl.2 z)
          have hcoerc : c * ‖d kl.1 kl.2 z‖ ^ p.val ≤
              inner ℝ (J kl.1 kl.2 z) (d kl.1 kl.2 z) := by
            simpa [c, J, d, add_sub_add_left_eq_sub] using hB9.2
          calc
            c * ‖dθ kl.1 kl.2 z‖ ^ p.val =
                c * (θ z ^ p.val * ‖d kl.1 kl.2 z‖ ^ p.val) := by rw [hnormθpow]
            _ ≤ c * (θ z ^ (2 : ℝ) * ‖d kl.1 kl.2 z‖ ^ p.val) := by
                apply mul_le_mul_of_nonneg_left
                · exact mul_le_mul_of_nonneg_right (hθpow z)
                    (Real.rpow_nonneg (norm_nonneg _) _)
                · exact le_of_lt hc
            _ = θ z ^ (2 : ℝ) * (c * ‖d kl.1 kl.2 z‖ ^ p.val) := by ring
            _ ≤ θ z ^ (2 : ℝ) * inner ℝ (J kl.1 kl.2 z) (d kl.1 kl.2 z) :=
              mul_le_mul_of_nonneg_left hcoerc (Real.rpow_nonneg (hθrange z).1 _)
            _ ≤ η.val z ^ (2 : ℝ) * inner ℝ (J kl.1 kl.2 z) (d kl.1 kl.2 z) :=
              mul_le_mul_of_nonneg_right (hthetaSqReal z) (hPairNonneg kl z)
        have hInt := integral_mono_ae ((hFInt kl).const_mul c)
          (hWeightedInnerInt kl.1 kl.2)
          (Filter.Eventually.of_forall hPoint)
        have hInt' : c * F kl ≤ H kl := by
          simpa only [F, H, integral_const_mul] using hInt
        exact hInt'
      have hFupper (kl : ℕ × ℕ) : F kl ≤ c⁻¹ * H kl := by
        have hmul := mul_le_mul_of_nonneg_left (hFbound kl) (inv_nonneg.mpr hc.le)
        calc
          F kl = c⁻¹ * (c * F kl) := by field_simp [hc.ne']
          _ ≤ c⁻¹ * H kl := hmul
      have hFupperLimit : Tendsto (fun kl : ℕ × ℕ => c⁻¹ * H kl)
          (atTop ×ˢ atTop) (𝓝 0) := by
        simpa only [mul_zero] using tendsto_const_nhds.mul hHlim
      have hFlim : Tendsto F (atTop ×ˢ atTop) (𝓝 0) := by
        apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          hFupperLimit
        · intro kl
          exact hFnon kl
        · intro kl
          exact hFupper kl
      have hNormFormula (kl : ℕ × ℕ) :
          (eLpNorm (dθ kl.1 kl.2) p.q μ).toReal = F kl ^ (1 / p.val) := by
        rw [toReal_eLpNorm (hdθMem kl.1 kl.2).aestronglyMeasurable]
        rw [lpNorm_eq_integral_norm_rpow_toReal hpq0 hpqTop
          (hdθMem kl.1 kl.2).aestronglyMeasurable]
        simp only [F, PParabolic.Exponent.q_toReal, one_div]
      have hRoot := p_rpow_integral_limit p hFlim
      simpa only [hNormFormula] using hRoot
    · have hp' : p.val ≤ 2 := le_of_not_gt hp
      let c : ℝ := (p.val - 1) * (2 : ℝ) ^ ((p.val - 2) / 2)
      have hc : 0 < c := by
        dsimp [c]
        exact (PParabolic.Equation.Internal.singular_weighted_monotonicity p hp' hn (0 : NNReal) 0 0).1
      let W : ℕ × ℕ → ℝ := fun kl =>
        ∫ z, PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p (dθ kl.1 kl.2 z) (Rrep kl.1 kl.2 z) ∂μ
      have hWnon (kl : ℕ × ℕ) : 0 ≤ W kl := by
        apply integral_nonneg
        intro z
        dsimp [PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity]
        positivity
      have hDensityInt (kl : ℕ × ℕ) :
          Integrable (fun z => PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p (dθ kl.1 kl.2 z)
            (Rrep kl.1 kl.2 z)) μ := by
        have hRint : Integrable (fun z => ‖Rrep kl.1 kl.2 z‖ ^ p.val) μ := by
          simpa only [PParabolic.Exponent.q_toReal] using
            (hRrepMem kl.1 kl.2).integrable_norm_rpow hpq0 hpqTop
        have hDensityMeas : AEStronglyMeasurable
            (fun z => PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p (dθ kl.1 kl.2 z)
              (Rrep kl.1 kl.2 z)) μ := by
          have hden : Measurable (fun z => (max (Rrep kl.1 kl.2 z) 0) ^ (2 - p.val)) :=
            (Real.continuous_rpow_const (sub_nonneg.mpr hp')).measurable.comp
              ((continuous_id.max continuous_const).measurable.comp (hRrepMeas kl.1 kl.2))
          have hnum : AEMeasurable (fun z => ‖dθ kl.1 kl.2 z‖ ^ (2 : ℝ)) μ :=
            (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 2)).measurable.comp_aemeasurable
              ((hdθMeas kl.1 kl.2).norm.aemeasurable)
          exact (hnum.div hden.aemeasurable).aestronglyMeasurable
        have hDensityBound : ∀ᵐ z ∂μ,
            ‖PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p (dθ kl.1 kl.2 z) (Rrep kl.1 kl.2 z)‖ ≤
              ‖Rrep kl.1 kl.2 z‖ ^ p.val := by
          filter_upwards [hdθR kl.1 kl.2] with z hz
          have hs : 0 ≤ Rrep kl.1 kl.2 z := (norm_nonneg _).trans hz
          have hscalar := scalar_density_bound p ‖dθ kl.1 kl.2 z‖
            (Rrep kl.1 kl.2 z) (norm_nonneg _) hz
          have hdennon : 0 ≤ PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p (dθ kl.1 kl.2 z)
              (Rrep kl.1 kl.2 z) := by
            dsimp [PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity]
            exact div_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
              (Real.rpow_nonneg (le_max_right _ _) _)
          change ‖PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p (dθ kl.1 kl.2 z)
              (Rrep kl.1 kl.2 z)‖ ≤ ‖Rrep kl.1 kl.2 z‖ ^ p.val
          rw [Real.norm_of_nonneg hdennon]
          simpa [PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity, max_eq_left hs, Real.norm_of_nonneg hs] using hscalar
        exact hRint.mono' hDensityMeas hDensityBound
      have hWupper (kl : ℕ × ℕ) : c * W kl ≤ H kl := by
        have hpoint : ∀ᵐ z ∂μ,
            c * PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p (dθ kl.1 kl.2 z) (Rrep kl.1 kl.2 z) ≤
              η.val z ^ (2 : ℝ) * inner ℝ (J kl.1 kl.2 z) (d kl.1 kl.2 z) := by
          have hraw (z : PParabolic.Space n × ℝ) :
              c * PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p (dθ kl.1 kl.2 z) (R kl.1 kl.2 z) ≤
                η.val z ^ (2 : ℝ) * inner ℝ (J kl.1 kl.2 z) (d kl.1 kl.2 z) := by
            let hB2 := PParabolic.Equation.Internal.singular_weighted_monotonicity p hp' hn (0 : NNReal)
              (a z + g kl.1 z) (a z + g kl.2 z)
            have hmono : c * PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p (d kl.1 kl.2 z) (R kl.1 kl.2 z) ≤
                inner ℝ (J kl.1 kl.2 z) (d kl.1 kl.2 z) := by
              have hR := hRnon kl.1 kl.2 z
              change c * (‖d kl.1 kl.2 z‖ ^ (2 : ℝ) /
                (max (R kl.1 kl.2 z) 0) ^ (2 - p.val)) ≤ _
              rw [max_eq_left hR]
              simpa [c, J, d, R, PParabolic.Equation.Internal.regularizedFlux_zero_parameter,
                add_sub_add_left_eq_sub, NNReal.coe_zero, zero_add] using hB2.2
            have hscale : PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p (dθ kl.1 kl.2 z) (R kl.1 kl.2 z) =
                θ z ^ (2 : ℝ) * PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p (d kl.1 kl.2 z) (R kl.1 kl.2 z) := by
              have hnorm : ‖θ z • d kl.1 kl.2 z‖ = θ z * ‖d kl.1 kl.2 z‖ := by
                rw [norm_smul, Real.norm_of_nonneg (hθrange z).1]
              change (‖θ z • d kl.1 kl.2 z‖ ^ (2 : ℝ) /
                (max (R kl.1 kl.2 z) 0) ^ (2 - p.val)) =
                θ z ^ (2 : ℝ) * (‖d kl.1 kl.2 z‖ ^ (2 : ℝ) /
                  (max (R kl.1 kl.2 z) 0) ^ (2 - p.val))
              rw [hnorm, Real.mul_rpow (x := θ z) (y := ‖d kl.1 kl.2 z‖)
                (z := (2 : ℝ)) (hθrange z).1 (norm_nonneg _)]
              ring
            calc
              c * PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p (dθ kl.1 kl.2 z) (R kl.1 kl.2 z) =
                  θ z ^ (2 : ℝ) * (c * PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p (d kl.1 kl.2 z) (R kl.1 kl.2 z)) := by
                    rw [hscale]
                    ring
              _ ≤ θ z ^ (2 : ℝ) * inner ℝ (J kl.1 kl.2 z) (d kl.1 kl.2 z) :=
                mul_le_mul_of_nonneg_left hmono (Real.rpow_nonneg (hθrange z).1 _)
              _ ≤ η.val z ^ (2 : ℝ) * inner ℝ (J kl.1 kl.2 z) (d kl.1 kl.2 z) :=
                mul_le_mul_of_nonneg_right (hthetaSqReal z) (hPairNonneg kl z)
          filter_upwards [hRrepAE kl.1 kl.2] with z hz
          rw [← hz]
          exact hraw z
        have hInt := integral_mono_ae
          ((hDensityInt kl).const_mul c) (hWeightedInnerInt kl.1 kl.2) hpoint
        simpa only [W, H, integral_const_mul] using hInt
      have hWupper' (kl : ℕ × ℕ) : W kl ≤ c⁻¹ * H kl := by
        have hmul := mul_le_mul_of_nonneg_left (hWupper kl) (inv_nonneg.mpr hc.le)
        calc
          W kl = c⁻¹ * (c * W kl) := by field_simp [hc.ne']
          _ ≤ c⁻¹ * H kl := hmul
      have hWupperLimit : Tendsto (fun kl : ℕ × ℕ => c⁻¹ * H kl)
          (atTop ×ˢ atTop) (𝓝 0) := by
        simpa only [mul_zero] using tendsto_const_nhds.mul hHlim
      have hWlim : Tendsto W (atTop ×ˢ atTop) (𝓝 0) := by
        apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          hWupperLimit
        · intro kl
          exact hWnon kl
        · intro kl
          exact hWupper' kl
      have hFactorBound (kl : ℕ × ℕ) :
          (eLpNorm (Rrep kl.1 kl.2) p.q μ).toReal ^ (2 - p.val) ≤ M ^ (2 - p.val) :=
        Real.rpow_le_rpow ENNReal.toReal_nonneg (hRrepBound kl.1 kl.2)
          (sub_nonneg.mpr hp')
      have hWeighted (kl : ℕ × ℕ) :
          (eLpNorm (dθ kl.1 kl.2) p.q μ).toReal ^ (2 : ℝ) ≤
            W kl * M ^ (2 - p.val) := by
        have hh := PParabolic.Regularity.Internal.Resolutivity.weighted_holder μ p hp' (dθ kl.1 kl.2) (Rrep kl.1 kl.2)
          (hdθMeas kl.1 kl.2) (hRrepMeas kl.1 kl.2)
          (by simpa only [PParabolic.Exponent.q_toReal] using
            (hdθMem kl.1 kl.2).integrable_norm_rpow hpq0 hpqTop)
          (by simpa only [PParabolic.Exponent.q_toReal] using
            (hRrepMem kl.1 kl.2).integrable_norm_rpow hpq0 hpqTop)
          (hdθR kl.1 kl.2)
        exact hh.trans (mul_le_mul_of_nonneg_left (hFactorBound kl)
          (hWnon kl))
      have hN2lim : Tendsto (fun kl : ℕ × ℕ =>
          (eLpNorm (dθ kl.1 kl.2) p.q μ).toReal ^ (2 : ℝ))
          (atTop ×ˢ atTop) (𝓝 0) := by
        have hupper : Tendsto (fun kl : ℕ × ℕ => W kl * M ^ (2 - p.val))
            (atTop ×ˢ atTop) (𝓝 0) := by
          simpa only [zero_mul] using hWlim.mul tendsto_const_nhds
        apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
        · intro kl
          positivity
        · intro kl
          exact hWeighted kl
      have hSqrt := hN2lim.sqrt
      have hGlobal : Tendsto (fun kl : ℕ × ℕ =>
          (eLpNorm (dθ kl.1 kl.2) p.q μ).toReal) (atTop ×ˢ atTop) (𝓝 0) := by
        have hEq (kl : ℕ × ℕ) :
            √((eLpNorm (dθ kl.1 kl.2) p.q μ).toReal ^ (2 : ℝ)) =
              (eLpNorm (dθ kl.1 kl.2) p.q μ).toReal := by
          have hx : 0 ≤ (eLpNorm (dθ kl.1 kl.2) p.q μ).toReal := ENNReal.toReal_nonneg
          have hpow := Real.rpow_natCast (eLpNorm (dθ kl.1 kl.2) p.q μ).toReal 2
          calc
            √((eLpNorm (dθ kl.1 kl.2) p.q μ).toReal ^ (2 : ℝ)) =
                √((eLpNorm (dθ kl.1 kl.2) p.q μ).toReal ^ 2) :=
              congrArg Real.sqrt hpow
            _ = (eLpNorm (dθ kl.1 kl.2) p.q μ).toReal := Real.sqrt_sq hx
        simpa only [hEq, Real.sqrt_zero] using hSqrt
      exact hGlobal
  have hLocalLimit : Tendsto (fun kl : ℕ × ℕ =>
      (eLpNorm (d kl.1 kl.2) p.q μK).toReal) (atTop ×ˢ atTop) (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      hGlobalLimit
    · intro kl
      exact ENNReal.toReal_nonneg
    · intro kl
      exact ENNReal.toReal_mono ((hdθMem kl.1 kl.2).eLpNorm_ne_top) (hLocalLe kl)
  have hUniformSourceWeightBound (k l : ℕ) :
      (eLpNorm (fun z => ‖a z + g k z‖ + ‖a z + g l z‖) p.q μ).toReal ≤ M := by
    change (eLpNorm (R k l) p.q μ).toReal ≤ M
    calc
      (eLpNorm (R k l) p.q μ).toReal = (eLpNorm (Rrep k l) p.q μ).toReal := by
        rw [eLpNorm_congr_ae (hRrepAE k l)]
      _ ≤ M := hRrepBound k l
  exact ⟨(by simpa only [μK, d] using hLocalLimit),
    (fun k l => hRMem k l), ⟨M, hUniformSourceWeightBound⟩⟩

/-- Assuming `hidentity` holds eventually for each smooth cutoff and the stated energy and
norm bounds, the gradients are locally Cauchy in `L^p` on every compact subset of `U`.
Their pairwise source weights belong to `L^p` with a uniform bound. -/
theorem _root_.PParabolic.Regularity.Internal.Resolutivity.Argument.local_gradient_cauchy_of_cutoff_identity {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) {Q U : Set (PParabolic.Space n × ℝ)}
    (hU : IsOpen U) (hUQ : U ⊆ Q)
    (a : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (v : PParabolic.Space n × ℝ → ℝ)
    (vk : ℕ → PParabolic.Space n × ℝ → ℝ) (g : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (ha : MemLp a p.q (volume.restrict Q))
    (hv : MemLp v p.q (volume.restrict Q)) (_hv₂ : MemLp v 2 (volume.restrict Q))
    (hvk : ∀ k, MemLp (vk k) p.q (volume.restrict Q))
    (hvk₂ : ∀ k, MemLp (vk k) 2 (volume.restrict Q))
    (hg : ∀ k, MemLp (g k) p.q (volume.restrict Q))
    (B : ℝ) (hB : ∀ k, ‖(hg k).toLp (g k)‖ ≤ B)
    (hLp : Tendsto (fun k => eLpNorm (fun z => vk k z - v z) p.q
      (volume.restrict Q)) atTop (𝓝 0))
    (hL2 : Tendsto (fun k => eLpNorm (fun z => vk k z - v z) 2
      (volume.restrict Q)) atTop (𝓝 0))
    (henergy : ∀ k, PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Q (vk k) (g k))
    (hidentity : ∀ η : PParabolic.Analysis.smoothTestSubmodule U,
      ∀ᶠ kl : ℕ × ℕ in atTop ×ˢ atTop,
        (∫ z, η.val z ^ 2 * inner ℝ
          (PParabolic.Equation.pFlux p (a z + g kl.1 z) - PParabolic.Equation.pFlux p (a z + g kl.2 z))
          (g kl.1 z - g kl.2 z) ∂(volume.restrict Q)) =
        (∫ z, η.val z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val z *
          (vk kl.1 z - vk kl.2 z) ^ 2 ∂(volume.restrict Q)) -
        2 * ∫ z, η.val z * (vk kl.1 z - vk kl.2 z) *
          inner ℝ (PParabolic.Equation.pFlux p (a z + g kl.1 z) - PParabolic.Equation.pFlux p (a z + g kl.2 z))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val z) ∂(volume.restrict Q)) :
    (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ U →
      Tendsto (fun kl : ℕ × ℕ =>
        (eLpNorm (fun z => g kl.1 z - g kl.2 z) p.q
          (volume.restrict K)).toReal) (atTop ×ˢ atTop) (𝓝 0)) ∧
    (∀ k l, MemLp (fun z => ‖a z + g k z‖ + ‖a z + g l z‖) p.q
      (volume.restrict Q)) ∧
    ∃ M : ℝ, ∀ k l,
      (eLpNorm (fun z => ‖a z + g k z‖ + ‖a z + g l z‖) p.q
        (volume.restrict Q)).toReal ≤ M := by
  have hAllK : ∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ U →
      Tendsto (fun kl : ℕ × ℕ =>
        (eLpNorm (fun z => g kl.1 z - g kl.2 z) p.q
          (volume.restrict K)).toReal) (atTop ×ˢ atTop) (𝓝 0) := by
    intro K hK hKU
    obtain ⟨χ, hχsmooth, hχcompact, hχsupport, _, hχnear⟩ :=
      PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hK hU hKU
    let η : PParabolic.Analysis.smoothTestSubmodule U := ⟨χ, hχsmooth, hχcompact, hχsupport⟩
    have hηK : ∀ z ∈ K, η.val z = 1 := by
      intro z hz
      have hfilter : 𝓝 z ≤ 𝓝ˢ K := by
        rw [← nhdsSet_singleton]
        exact nhdsSet_mono (Set.singleton_subset_iff.mpr hz)
      have hnearZ : ∀ᶠ x in 𝓝 z, χ x = 1 := hχnear.filter_mono hfilter
      have hx : χ z = 1 :=
        Filter.Eventually.self_of_nhds (x := z)
          (p := fun x : PParabolic.Space n × ℝ => χ x = 1) hnearZ
      change χ z = 1
      exact hx
    have hfixed := Wiener.Resolutivity.Argument.local_gradient_cauchy_fixed_cutoff hn p hU hUQ hK
      (hKU.trans hUQ) a v vk g ha hv _hv₂ hvk hvk₂ hg B hB hLp hL2
      henergy η hηK (hidentity η)
    exact hfixed.1
  let η₀ : PParabolic.Analysis.smoothTestSubmodule U := 0
  have hη₀empty : ∀ z ∈ (∅ : Set (PParabolic.Space n × ℝ)), η₀.val z = 1 := by
    intro z hz
    exact False.elim hz
  have hfixedEmpty := Wiener.Resolutivity.Argument.local_gradient_cauchy_fixed_cutoff hn p hU hUQ
    (K := (∅ : Set (PParabolic.Space n × ℝ))) isCompact_empty (Set.empty_subset Q)
    a v vk g ha hv _hv₂ hvk hvk₂ hg B hB hLp hL2 henergy η₀ hη₀empty
    (hidentity η₀)
  exact ⟨hAllK, hfixedEmpty.2.1, hfixedEmpty.2.2⟩

end Wiener.Resolutivity.Argument
end
