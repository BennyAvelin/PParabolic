/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.Euclidean
public import PParabolic.Analysis.Exponent
public import PParabolic.Equation.Operator.Euler.Equation
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import PParabolic.Analysis.TestFunctions.SmoothTest
public import PParabolic.Equation.Weak.RawOpen
import PParabolic.Equation.Operator.FluxLpContinuity
import PParabolic.Existence.Resolutivity.Flux.HolderAndDegenerate
import PParabolic.Regularity.Continuity.Argument.LocalCutoffIdentity
import PParabolic.Regularity.Continuity.Argument.LocalDifferenceFluxBound
import PParabolic.Equation.Operator.Flux.Singular
import PParabolic.Existence.Rothe.Variational.EulerDual
import PParabolic.Regularity.Continuity.LocalSourceBounds
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Argument
end Wiener.Resolutivity.Argument


@[expose] public section
noncomputable section

open MeasureTheory Filter
open Topology
open scoped ENNReal
open Wiener.LocalEnergy.Weak

namespace Wiener.Resolutivity.Argument

private theorem pFluxLp_sub_singular_local {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent) (hp : p.val ≤ 2)
    (u v : Lp (PParabolic.HilbertVec n) p.q μ) :
    ‖PParabolic.Equation.Internal.pFluxLp p u - PParabolic.Equation.Internal.pFluxLp p v‖ ≤
      (2 : ℝ) ^ (2 - p.val) * ‖u - v‖ ^ (p.val - 1) := by
  let E : Lp (PParabolic.HilbertVec n) p.dual.q μ := PParabolic.Equation.Internal.pFluxLp p u - PParabolic.Equation.Internal.pFluxLp p v
  let d : Lp (PParabolic.HilbertVec n) p.q μ := u - v
  let g : α → ℝ := fun x => ‖d x‖ ^ (p.val - 1)
  have hpoint : ∀ᵐ x ∂μ,
      ‖E x‖ ≤ (2 : ℝ) ^ (2 - p.val) * ‖g x‖ := by
    filter_upwards [PParabolic.Equation.Internal.coeFn_pFluxLp p u, PParabolic.Equation.Internal.coeFn_pFluxLp p v,
      Lp.coeFn_sub (PParabolic.Equation.Internal.pFluxLp p u) (PParabolic.Equation.Internal.pFluxLp p v),
      Lp.coeFn_sub u v] with x hu hv hEsub hd
    have h' := PParabolic.Equation.Internal.singular_flux_holder p hp (n := n) hn
      (0 : NNReal) (u x) (v x)
    have h : ‖PParabolic.Equation.pFlux p (u x) - PParabolic.Equation.pFlux p (v x)‖ ≤
        (2 : ℝ) ^ (2 - p.val) * ‖u x - v x‖ ^ (p.val - 1) := by
      simpa only [PParabolic.Equation.Internal.regularizedFlux_zero_parameter] using h'
    have hE : E x = PParabolic.Equation.pFlux p (u x) - PParabolic.Equation.pFlux p (v x) := by
      dsimp [E]
      calc
        _ = (PParabolic.Equation.Internal.pFluxLp p u) x - (PParabolic.Equation.Internal.pFluxLp p v) x := hEsub
        _ = _ := by rw [hu, hv]
    have hd' : d x = u x - v x := by
      simpa only [Pi.sub_apply] using hd
    have hg : ‖g x‖ = ‖d x‖ ^ (p.val - 1) := by
      dsimp [g]
      exact Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
    calc
      ‖E x‖ = ‖PParabolic.Equation.pFlux p (u x) - PParabolic.Equation.pFlux p (v x)‖ := congrArg norm hE
      _ ≤ (2 : ℝ) ^ (2 - p.val) * ‖u x - v x‖ ^ (p.val - 1) := h
      _ = (2 : ℝ) ^ (2 - p.val) * ‖d x‖ ^ (p.val - 1) := by rw [← hd']
      _ = (2 : ℝ) ^ (2 - p.val) * ‖g x‖ := by rw [hg]
  have hsmall := eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (f := fun x => E x) (g := g) (c := (2 : ℝ) ^ (2 - p.val)) (Lp.aestronglyMeasurable E) hpoint p.dual.q
  have hqpos : 0 < p.val - 1 := sub_pos.mpr p.one_lt
  have hexp : p.dual.q * ENNReal.ofReal (p.val - 1) = p.q := by
    rw [PParabolic.Exponent.dual_q, PParabolic.Exponent.q,
      ← ENNReal.ofReal_mul (le_of_lt (lt_trans zero_lt_one p.one_lt_conjugate))]
    congr 1
    dsimp [PParabolic.Exponent.conjugate]
    field_simp [ne_of_gt hqpos]
  have hpow := eLpNorm_norm_rpow (p := p.dual.q) (μ := μ) d (Lp.aestronglyMeasurable d) hqpos
  rw [hexp] at hpow
  have hsmall' : (eLpNorm g p.dual.q μ).toReal ≤ ‖d‖ ^ (p.val - 1) := by
    rw [hpow, ← ENNReal.toReal_rpow, Lp.norm_def]
  have hEtop : eLpNorm E p.dual.q μ ≠ ⊤ := (Lp.memLp E).eLpNorm_ne_top
  have hgtop : eLpNorm g p.dual.q μ ≠ ⊤ := by
    rw [hpow]
    exact ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr p.one_lt.le)
      ((Lp.memLp d).eLpNorm_ne_top)
  have hsmalltop : ENNReal.ofReal ((eLpNorm E p.dual.q μ).toReal) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (2 - p.val)) * eLpNorm g p.dual.q μ := by
    rw [ENNReal.ofReal_toReal hEtop]
    exact hsmall
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hgtop) hsmalltop
  have hc : 0 ≤ (2 : ℝ) ^ (2 - p.val) := Real.rpow_nonneg (by norm_num) _
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at hreal
  rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg] at hreal
  rw [← Lp.norm_def E] at hreal
  calc
    ‖E‖ ≤ (2 : ℝ) ^ (2 - p.val) * (eLpNorm g p.dual.q μ).toReal := hreal
    _ ≤ (2 : ℝ) ^ (2 - p.val) * ‖d‖ ^ (p.val - 1) :=
      mul_le_mul_of_nonneg_left hsmall' hc

private theorem source_flux_lp_uniform_bound {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (a : Lp (PParabolic.HilbertVec n) p.q μ) (g : ℕ → Lp (PParabolic.HilbertVec n) p.q μ)
    (B : ℝ) (hB : ∀ k, ‖g k‖ ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k l,
      ‖PParabolic.Equation.Internal.pFluxLp p (a + g k) - PParabolic.Equation.Internal.pFluxLp p (a + g l)‖ ≤ C := by
  by_cases hp : p.val ≤ 2
  · have hB0 : 0 ≤ B := (norm_nonneg (g 0)).trans (hB 0)
    let C : ℝ := (2 : ℝ) ^ (2 - p.val) * (2 * B) ^ (p.val - 1)
    have hC : 0 ≤ C := mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (Real.rpow_nonneg (mul_nonneg (by norm_num) hB0) _)
    refine ⟨C, hC, ?_⟩
    intro k l
    have hdiff : ‖(a + g k) - (a + g l)‖ ≤ 2 * B := by
      calc
        _ = ‖g k - g l‖ := by congr 1; abel
        _ ≤ ‖g k‖ + ‖g l‖ := norm_sub_le _ _
        _ ≤ B + B := add_le_add (hB k) (hB l)
        _ = 2 * B := by ring
    have h := pFluxLp_sub_singular_local hn p hp (a + g k) (a + g l)
    dsimp [C]
    exact h.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) hdiff (sub_nonneg.mpr p.one_lt.le))
      (Real.rpow_nonneg (by norm_num) _))
  · have hp' : 2 < p.val := lt_of_not_ge hp
    have h := PParabolic.Regularity.Internal.Resolutivity.local_difference_flux_uniform p hp' a g B hB
    obtain ⟨C, hC, hbound⟩ := h
    exact ⟨C, hC, fun k l => (hbound k l).1⟩

private theorem memLp_top_ae_norm_bound {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α}
    {f : α → E} (hf : MemLp f ∞ μ) :
    ∀ᵐ x ∂μ, ‖f x‖ ≤ (eLpNorm f ∞ μ).toReal := by
  have htop : eLpNorm f ∞ μ ≠ ∞ := hf.eLpNorm_ne_top
  have heq : eLpNormEssSup f μ = ENNReal.ofReal (eLpNorm f ∞ μ).toReal := by
    calc
      eLpNormEssSup f μ = eLpNorm f ∞ μ := (eLpNorm_exponent_top hf.aestronglyMeasurable).symm
      _ = _ := (ENNReal.ofReal_toReal htop).symm
  filter_upwards [enorm_ae_le_eLpNormEssSup f μ] with x hx
  have hx' : ‖f x‖ₑ ≤ ENNReal.ofReal (eLpNorm f ∞ μ).toReal := by
    simpa only [heq] using hx
  have hxreal := ENNReal.toReal_mono (by simp) hx'
  have hnon : 0 ≤ (eLpNorm f ∞ μ).toReal := ENNReal.toReal_nonneg
  simpa using hxreal

private theorem tendsto_integral_inner_of_uniform_flux_bound
    {α ι : Type*} [MeasurableSpace α] {μ : Measure α} {l : Filter ι}
    {n : ℕ} (p : PParabolic.Exponent) {J V : ι → α → PParabolic.HilbertVec n}
    (hJ : ∀ i, MemLp (J i) p.dual.q μ)
    (hV : ∀ i, MemLp (V i) p.q μ) (C : ℝ)
    (hJbound : ∀ i, (eLpNorm (J i) p.dual.q μ).toReal ≤ C)
    (hVt : Tendsto (fun i => eLpNorm (V i) p.q μ) l (𝓝 0)) :
    Tendsto (fun i => ∫ x, inner ℝ (J i x) (V i x) ∂μ) l (𝓝 0) := by
  let P := PParabolic.Analysis.Internal.fluxLpPairing (μ := μ) (n := n) p
  let jLp : ι → Lp (PParabolic.HilbertVec n) p.dual.q μ := fun i => (hJ i).toLp (J i)
  let vLp : ι → Lp (PParabolic.HilbertVec n) p.q μ := fun i => (hV i).toLp (V i)
  have hvNorm : Tendsto (fun i => ‖vLp i‖) l (𝓝 0) := by
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hVt
    simpa only [Function.comp_def, vLp, Lp.norm_toLp, ENNReal.toReal_zero] using h
  have hbound (i : ι) : ‖P (jLp i) (vLp i)‖ ≤
      ‖P‖ * C * ‖vLp i‖ := by
    calc
      _ ≤ ‖P (jLp i)‖ * ‖vLp i‖ := (P (jLp i)).le_opNorm _
      _ ≤ (‖P‖ * ‖jLp i‖) * ‖vLp i‖ :=
        mul_le_mul_of_nonneg_right (P.le_opNorm _) (norm_nonneg _)
      _ ≤ (‖P‖ * C) * ‖vLp i‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        have hjnorm : ‖jLp i‖ = (eLpNorm (J i) p.dual.q μ).toReal := by
          change ‖(hJ i).toLp (J i)‖ = _
          exact Lp.norm_toLp (J i) (hJ i)
        rw [hjnorm]
        exact mul_le_mul_of_nonneg_left (hJbound i) (norm_nonneg P)
      _ = _ := by ring
  have hboundt : Tendsto (fun i => ‖P‖ * C * ‖vLp i‖) l (𝓝 0) := by
    simpa only [mul_zero] using hvNorm.const_mul (‖P‖ * C)
  have hpair (i : ι) : P (jLp i) (vLp i) =
      ∫ x, inner ℝ (J i x) (V i x) ∂μ := by
    rw [PParabolic.Analysis.Internal.fluxLpPairing_apply]
    apply integral_congr_ae
    filter_upwards [(hJ i).coeFn_toLp, (hV i).coeFn_toLp] with x hxJ hxV
    rw [hxJ, hxV]
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm ?_ hboundt
  intro i
  calc
    ‖(∫ x, inner ℝ (J i x) (V i x) ∂μ) - 0‖ =
        ‖P (jLp i) (vLp i)‖ := by rw [← hpair i, sub_zero]
    _ ≤ ‖P‖ * C * ‖vLp i‖ := hbound i

private theorem tendsto_integral_mul_of_eLpNorm_zero
    {α ι : Type*} [MeasurableSpace α] {μ : Measure α} {l : Filter ι}
    {f g : ι → α → ℝ} (hf : ∀ i, MemLp (f i) 2 μ)
    (hg : ∀ i, MemLp (g i) 2 μ)
    (hft : Tendsto (fun i => eLpNorm (f i) 2 μ) l (𝓝 0))
    (hgt : Tendsto (fun i => eLpNorm (g i) 2 μ) l (𝓝 0)) :
    Tendsto (fun i => ∫ x, f i x * g i x ∂μ) l (𝓝 0) := by
  let P := (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ 2 2
  let fLp : ι → Lp ℝ 2 μ := fun i => (hf i).toLp (f i)
  let gLp : ι → Lp ℝ 2 μ := fun i => (hg i).toLp (g i)
  have hfNorm : Tendsto (fun i => ‖fLp i‖) l (𝓝 0) := by
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hft
    simpa only [Function.comp_def, fLp, Lp.norm_toLp, ENNReal.toReal_zero] using h
  have hgNorm : Tendsto (fun i => ‖gLp i‖) l (𝓝 0) := by
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hgt
    simpa only [Function.comp_def, gLp, Lp.norm_toLp, ENNReal.toReal_zero] using h
  have hbound (i : ι) : ‖P (fLp i) (gLp i)‖ ≤ ‖P‖ * ‖fLp i‖ * ‖gLp i‖ := by
    calc
      _ ≤ ‖P (fLp i)‖ * ‖gLp i‖ := (P (fLp i)).le_opNorm _
      _ ≤ (‖P‖ * ‖fLp i‖) * ‖gLp i‖ :=
        mul_le_mul_of_nonneg_right (P.le_opNorm _) (norm_nonneg _)
      _ = _ := by ring
  have hboundt : Tendsto (fun i => ‖P‖ * ‖fLp i‖ * ‖gLp i‖) l (𝓝 0) := by
    have hprod : Tendsto (fun i => ‖fLp i‖ * ‖gLp i‖) l (𝓝 0) := by
      simpa using hfNorm.mul hgNorm
    simpa only [mul_zero, mul_assoc] using hprod.const_mul ‖P‖
  have hpair (i : ι) : P (fLp i) (gLp i) = ∫ x, f i x * g i x ∂μ := by
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [(hf i).coeFn_toLp, (hg i).coeFn_toLp] with x hxF hxG
    simpa using congrArg₂ (fun a b : ℝ => a * b) hxF hxG
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm ?_ hboundt
  intro i
  calc
    ‖(∫ x, f i x * g i x ∂μ) - 0‖ = ‖P (fLp i) (gLp i)‖ := by
      rw [← hpair i, sub_zero]
    _ ≤ ‖P‖ * ‖fLp i‖ * ‖gLp i‖ := hbound i

theorem _root_.PParabolic.Regularity.Internal.Resolutivity.Argument.local_flux_bound_and_cutoff_rhs {n : ℕ} (_hn : 1 ≤ n)
    (p : PParabolic.Exponent) {Q U : Set (PParabolic.Space n × ℝ)} (_hU : IsOpen U) (_hUQ : U ⊆ Q)
    (a : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (v : PParabolic.Space n × ℝ → ℝ)
    (vk : ℕ → PParabolic.Space n × ℝ → ℝ) (g : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (ha : MemLp a p.q (volume.restrict Q))
    (hv : MemLp v p.q (volume.restrict Q))
    (_hv₂ : MemLp v 2 (volume.restrict Q))
    (hvk : ∀ k, MemLp (vk k) p.q (volume.restrict Q))
    (hvk₂ : ∀ k, MemLp (vk k) 2 (volume.restrict Q))
    (hg : ∀ k, MemLp (g k) p.q (volume.restrict Q))
    (B : ℝ) (hB : ∀ k, ‖(hg k).toLp (g k)‖ ≤ B)
    (hLp : Tendsto (fun k => eLpNorm (fun z => vk k z - v z) p.q
      (volume.restrict Q)) atTop (𝓝 0))
    (hL2 : Tendsto (fun k => eLpNorm (fun z => vk k z - v z) 2
      (volume.restrict Q)) atTop (𝓝 0))
    (_henergy : ∀ k, PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Q (vk k) (g k))
    (η : PParabolic.Analysis.smoothTestSubmodule U) :
    let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict Q
    let J : ℕ → ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun k l z =>
      PParabolic.Equation.pFlux p (a z + g k z) - PParabolic.Equation.pFlux p (a z + g l z)
    (∃ C : ℝ, 0 ≤ C ∧ ∀ k l,
      MemLp (J k l) p.dual.q μ ∧ (eLpNorm (J k l) p.dual.q μ).toReal ≤ C) ∧
    Tendsto (fun kl : ℕ × ℕ => ∫ z,
      η.val z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val z * (vk kl.1 z - vk kl.2 z) ^ 2 ∂μ)
      (atTop ×ˢ atTop) (𝓝 0) ∧
    Tendsto (fun kl : ℕ × ℕ => -2 * ∫ z,
      η.val z * (vk kl.1 z - vk kl.2 z) *
        inner ℝ (J kl.1 kl.2 z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val z) ∂μ)
      (atTop ×ˢ atTop) (𝓝 0) ∧
    Tendsto (fun kl : ℕ × ℕ =>
      (∫ z, η.val z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val z *
        (vk kl.1 z - vk kl.2 z) ^ 2 ∂μ) - 2 * ∫ z,
          η.val z * (vk kl.1 z - vk kl.2 z) *
            inner ℝ (J kl.1 kl.2 z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val z) ∂μ)
      (atTop ×ˢ atTop) (𝓝 0) := by
  dsimp only
  let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict Q
  let aLp : Lp (PParabolic.HilbertVec n) p.q μ := ha.toLp a
  let gLp : ℕ → Lp (PParabolic.HilbertVec n) p.q μ := fun k => (hg k).toLp (g k)
  let J : ℕ → ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun k l z =>
    PParabolic.Equation.pFlux p (a z + g k z) - PParabolic.Equation.pFlux p (a z + g l z)
  let JLp : ℕ → ℕ → Lp (PParabolic.HilbertVec n) p.dual.q μ := fun k l =>
    PParabolic.Equation.Internal.pFluxLp p (aLp + gLp k) - PParabolic.Equation.Internal.pFluxLp p (aLp + gLp l)
  have hB₀ : 0 ≤ B := (norm_nonneg (gLp 0)).trans (hB 0)
  obtain ⟨C, hC, hFluxBound⟩ :=
    Wiener.Resolutivity.Argument.source_flux_lp_uniform_bound _hn p aLp gLp B hB
  have hJae (k l : ℕ) : JLp k l =ᵐ[μ] J k l := by
    filter_upwards [PParabolic.Equation.Internal.coeFn_pFluxLp p (aLp + gLp k),
      PParabolic.Equation.Internal.coeFn_pFluxLp p (aLp + gLp l), Lp.coeFn_sub (PParabolic.Equation.Internal.pFluxLp p (aLp + gLp k))
        (PParabolic.Equation.Internal.pFluxLp p (aLp + gLp l)), Lp.coeFn_add aLp (gLp k),
      Lp.coeFn_add aLp (gLp l), ha.coeFn_toLp, (hg k).coeFn_toLp,
      (hg l).coeFn_toLp] with z hfk hfl hsub hk hl ha' hgk hgl
    have hsumk : (aLp + gLp k) z = a z + g k z := by
      rw [hk, Pi.add_apply, ha', hgk]
    have hsuml : (aLp + gLp l) z = a z + g l z := by
      rw [hl, Pi.add_apply, ha', hgl]
    have hfk' : PParabolic.Equation.Internal.pFluxLp p (aLp + gLp k) z =
        PParabolic.Equation.pFlux p (a z + g k z) := by
      exact hfk.trans (congrArg (PParabolic.Equation.pFlux p) hsumk)
    have hfl' : PParabolic.Equation.Internal.pFluxLp p (aLp + gLp l) z =
        PParabolic.Equation.pFlux p (a z + g l z) := by
      exact hfl.trans (congrArg (PParabolic.Equation.pFlux p) hsuml)
    change JLp k l z = J k l z
    simp only [JLp, J, Pi.sub_apply, hsub, hfk', hfl']
  have hJmem (k l : ℕ) : MemLp (J k l) p.dual.q μ := by
    exact (memLp_congr_ae (hJae k l).symm).2 (Lp.memLp (JLp k l))
  have hJnorm (k l : ℕ) : (eLpNorm (J k l) p.dual.q μ).toReal ≤ C := by
    have heq : (eLpNorm (J k l) p.dual.q μ).toReal = ‖JLp k l‖ := by
      rw [eLpNorm_congr_ae (hJae k l).symm, ← Lp.norm_def]
    rw [heq]
    exact hFluxBound k l
  have hFluxExport : ∃ C : ℝ, 0 ≤ C ∧ ∀ k l,
      MemLp (J k l) p.dual.q μ ∧ (eLpNorm (J k l) p.dual.q μ).toReal ≤ C :=
    ⟨C, hC, fun k l => ⟨hJmem k l, hJnorm k l⟩⟩
  have hDlim {r : ℝ≥0∞} (hr : 1 ≤ r)
      (hconv : Tendsto (fun k => eLpNorm (fun z => vk k z - v z) r μ)
        atTop (𝓝 0)) :
      Tendsto (fun kl : ℕ × ℕ => eLpNorm
        (fun z => vk kl.1 z - vk kl.2 z) r μ) (atTop ×ˢ atTop) (𝓝 0) := by
    have hsum : Tendsto (fun kl : ℕ × ℕ =>
        eLpNorm (fun z => vk kl.1 z - v z) r μ +
          eLpNorm (fun z => vk kl.2 z - v z) r μ) (atTop ×ˢ atTop) (𝓝 0) := by
      have hfst : Tendsto (fun kl : ℕ × ℕ => kl.1) (atTop ×ˢ atTop) atTop :=
        Filter.tendsto_fst
      have hsnd : Tendsto (fun kl : ℕ × ℕ => kl.2) (atTop ×ˢ atTop) atTop :=
        Filter.tendsto_snd
      have hfst := hconv.comp hfst
      have hsnd := hconv.comp hsnd
      simpa using hfst.add hsnd
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    · intro kl
      exact bot_le
    · intro kl
      have heq : (fun z => vk kl.1 z - vk kl.2 z) =
          fun z => (vk kl.1 z - v z) - (vk kl.2 z - v z) := by
        funext z
        ring
      change eLpNorm (fun z => vk kl.1 z - vk kl.2 z) r μ ≤ _
      calc
        _ = eLpNorm (fun z => (vk kl.1 z - v z) - (vk kl.2 z - v z)) r μ :=
          congrArg (fun f => eLpNorm f r μ) heq
        _ ≤ eLpNorm (vk kl.1 - v) r μ + eLpNorm (vk kl.2 - v) r μ :=
          eLpNorm_sub_le hr
  have hD₂ : Tendsto (fun kl : ℕ × ℕ => eLpNorm
      (fun z => vk kl.1 z - vk kl.2 z) 2 μ) (atTop ×ˢ atTop) (𝓝 0) :=
    hDlim (by norm_num) hL2
  have hDₚ : Tendsto (fun kl : ℕ × ℕ => eLpNorm
      (fun z => vk kl.1 z - vk kl.2 z) p.q μ) (atTop ×ˢ atTop) (𝓝 0) :=
    hDlim p.q_one_lt.le hLp
  have hηLp : MemLp η.val ∞ μ :=
    η.property.1.continuous.memLp_of_hasCompactSupport η.property.2.1
  have hηBound := Wiener.Resolutivity.Argument.memLp_top_ae_norm_bound hηLp
  have hdtLp := PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative η.property.1 η.property.2.1 ∞ μ
  have hdtBound := Wiener.Resolutivity.Argument.memLp_top_ae_norm_bound hdtLp
  have hgradLp := PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient η.property.1 η.property.2.1 ∞ μ
  have hgradBound := Wiener.Resolutivity.Argument.memLp_top_ae_norm_bound hgradLp
  let Cη : ℝ := (eLpNorm η.val ∞ μ).toReal
  let Cdt : ℝ := (eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val) ∞ μ).toReal
  let Cgrad : ℝ := (eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val) ∞ μ).toReal
  have hCη : 0 ≤ Cη := ENNReal.toReal_nonneg
  have hCdt : 0 ≤ Cdt := ENNReal.toReal_nonneg
  have hCgrad : 0 ≤ Cgrad := ENNReal.toReal_nonneg
  let d : ℕ × ℕ → PParabolic.Space n × ℝ → ℝ := fun kl z => vk kl.1 z - vk kl.2 z
  let t₁ : ℕ × ℕ → PParabolic.Space n × ℝ → ℝ := fun kl z =>
    PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val z * d kl z
  let t₂ : ℕ × ℕ → PParabolic.Space n × ℝ → ℝ := fun kl z => η.val z * d kl z
  let w : ℕ × ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun kl z =>
    (η.val z * d kl z) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val z
  have hdMem₂ (kl : ℕ × ℕ) : MemLp (d kl) 2 μ := by
    change MemLp (fun z => vk kl.1 z - vk kl.2 z) 2 μ
    exact (hvk₂ kl.1).sub (hvk₂ kl.2)
  have hdMemₚ (kl : ℕ × ℕ) : MemLp (d kl) p.q μ := by
    change MemLp (fun z => vk kl.1 z - vk kl.2 z) p.q μ
    exact (hvk kl.1).sub (hvk kl.2)
  have ht₁Mem (kl : ℕ × ℕ) : MemLp (t₁ kl) 2 μ := by
    have hscaled : MemLp (fun z => Cdt * d kl z) 2 μ := (hdMem₂ kl).const_smul Cdt
    apply hscaled.mono ((hdtLp.aestronglyMeasurable).mul (hdMem₂ kl).aestronglyMeasurable)
    filter_upwards [hdtBound] with z hz
    change ‖PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val z * d kl z‖ ≤ ‖Cdt * d kl z‖
    have hz' : |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val z| ≤ Cdt := by
      simpa only [Real.norm_eq_abs] using hz
    calc
      _ = |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val z| * ‖d kl z‖ := by
        simp only [norm_mul, Real.norm_eq_abs]
      _ ≤ Cdt * ‖d kl z‖ := mul_le_mul_of_nonneg_right hz' (norm_nonneg _)
      _ = ‖Cdt * d kl z‖ := by simp [norm_mul, Real.norm_eq_abs, abs_of_nonneg hCdt]
  have ht₂Mem (kl : ℕ × ℕ) : MemLp (t₂ kl) 2 μ := by
    have hscaled : MemLp (fun z => Cη * d kl z) 2 μ := (hdMem₂ kl).const_smul Cη
    apply hscaled.mono (η.property.1.continuous.aestronglyMeasurable.mul
      (hdMem₂ kl).aestronglyMeasurable)
    filter_upwards [hηBound] with z hz
    change ‖η.val z * d kl z‖ ≤ ‖Cη * d kl z‖
    have hz' : |η.val z| ≤ Cη := by simpa only [Real.norm_eq_abs] using hz
    calc
      _ = |η.val z| * ‖d kl z‖ := by simp only [norm_mul, Real.norm_eq_abs]
      _ ≤ Cη * ‖d kl z‖ := mul_le_mul_of_nonneg_right hz' (norm_nonneg _)
      _ = ‖Cη * d kl z‖ := by simp [norm_mul, Real.norm_eq_abs, abs_of_nonneg hCη]
  have hwMem (kl : ℕ × ℕ) : MemLp (w kl) p.q μ := by
    have hcoef : MemLp (fun z => η.val z * d kl z) p.q μ := by
      have hscaled : MemLp (fun z => Cη * d kl z) p.q μ := (hdMemₚ kl).const_smul Cη
      apply hscaled.mono (η.property.1.continuous.aestronglyMeasurable.mul
        (hdMemₚ kl).aestronglyMeasurable)
      filter_upwards [hηBound] with z hz
      change ‖η.val z * d kl z‖ ≤ ‖Cη * d kl z‖
      have hz' : |η.val z| ≤ Cη := by simpa only [Real.norm_eq_abs] using hz
      calc
        _ = |η.val z| * ‖d kl z‖ := by simp only [norm_mul, Real.norm_eq_abs]
        _ ≤ Cη * ‖d kl z‖ := mul_le_mul_of_nonneg_right hz' (norm_nonneg _)
        _ = ‖Cη * d kl z‖ := by simp [norm_mul, Real.norm_eq_abs, abs_of_nonneg hCη]
    exact hcoef.smul hgradLp
  have ht₁Lim : Tendsto (fun kl => eLpNorm (t₁ kl) 2 μ)
      (atTop ×ˢ atTop) (𝓝 0) := by
    apply PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.tendsto_eLpNorm_of_eventual_norm_le_mul (C := Cdt) hD₂
    · filter_upwards [] with kl
      filter_upwards [hdtBound] with z hz
      change ‖PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val z * d kl z‖ ≤ Cdt * ‖d kl z‖
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)
    · exact Eventually.of_forall fun kl => (ht₁Mem kl).aestronglyMeasurable
  have ht₂Lim : Tendsto (fun kl => eLpNorm (t₂ kl) 2 μ)
      (atTop ×ˢ atTop) (𝓝 0) := by
    apply PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.tendsto_eLpNorm_of_eventual_norm_le_mul (C := Cη) hD₂
    · filter_upwards [] with kl
      filter_upwards [hηBound] with z hz
      change ‖η.val z * d kl z‖ ≤ Cη * ‖d kl z‖
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)
    · exact Eventually.of_forall fun kl => (ht₂Mem kl).aestronglyMeasurable
  have hwLim : Tendsto (fun kl => eLpNorm (w kl) p.q μ)
      (atTop ×ˢ atTop) (𝓝 0) := by
    apply PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.tendsto_eLpNorm_of_eventual_norm_le_mul (C := Cη * Cgrad) hDₚ
    · filter_upwards [] with kl
      filter_upwards [hηBound, hgradBound] with z hηz hgz
      change ‖(η.val z * d kl z) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val z‖ ≤
        (Cη * Cgrad) * ‖d kl z‖
      have hηabs : |η.val z| ≤ Cη := by simpa only [Real.norm_eq_abs] using hηz
      calc
        _ = |η.val z * d kl z| * ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val z‖ := by
          simp only [norm_smul, Real.norm_eq_abs]
        _ = |η.val z| * ‖d kl z‖ * ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val z‖ := by
          rw [abs_mul, Real.norm_eq_abs]
        _ ≤ (Cη * ‖d kl z‖) * ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val z‖ := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hηabs (norm_nonneg _)) (norm_nonneg _)
        _ ≤ (Cη * ‖d kl z‖) * Cgrad :=
              mul_le_mul_of_nonneg_left hgz (mul_nonneg hCη (norm_nonneg _))
        _ = (Cη * Cgrad) * ‖d kl z‖ := by ring
    · exact Eventually.of_forall fun kl => (hwMem kl).aestronglyMeasurable
  have hTimeLim : Tendsto (fun kl => ∫ z, t₁ kl z * t₂ kl z ∂μ)
      (atTop ×ˢ atTop) (𝓝 0) :=
    Wiener.Resolutivity.Argument.tendsto_integral_mul_of_eLpNorm_zero ht₁Mem ht₂Mem ht₁Lim ht₂Lim
  have hFluxLim : Tendsto (fun kl => ∫ z, inner ℝ (JLp kl.1 kl.2 z) (w kl z) ∂μ)
      (atTop ×ˢ atTop) (𝓝 0) := by
    exact Wiener.Resolutivity.Argument.tendsto_integral_inner_of_uniform_flux_bound (α := PParabolic.Space n × ℝ)
      (ι := ℕ × ℕ) (μ := μ) (l := atTop ×ˢ atTop) (n := n) p
      (fun kl => Lp.memLp (JLp kl.1 kl.2)) hwMem C
      (fun kl => by
        calc
          (eLpNorm (JLp kl.1 kl.2) p.dual.q μ).toReal =
              ‖JLp kl.1 kl.2‖ := (Lp.norm_def (JLp kl.1 kl.2)).symm
          _ ≤ C := hFluxBound kl.1 kl.2) hwLim
  have hTimeEq (kl : ℕ × ℕ) :
      (∫ z, t₁ kl z * t₂ kl z ∂μ) =
        ∫ z, η.val z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val z * d kl z ^ 2 ∂μ := by
    apply integral_congr_ae
    filter_upwards [] with z
    dsimp [t₁, t₂, d]
    ring
  have hFluxEq (kl : ℕ × ℕ) :
      (∫ z, inner ℝ (JLp kl.1 kl.2 z) (w kl z) ∂μ) =
        ∫ z, η.val z * d kl z *
          inner ℝ (J kl.1 kl.2 z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val z) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hJae kl.1 kl.2] with z hz
    dsimp [w, d]
    rw [hz, inner_smul_right]
  have hTimeSource : Tendsto (fun kl : ℕ × ℕ =>
      ∫ z, η.val z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val z *
        (vk kl.1 z - vk kl.2 z) ^ 2 ∂μ) (atTop ×ˢ atTop) (𝓝 0) := by
    apply hTimeLim.congr'
    filter_upwards [] with kl
    rw [hTimeEq kl]
  have hFluxSource : Tendsto (fun kl : ℕ × ℕ => -2 * ∫ z,
      η.val z * (vk kl.1 z - vk kl.2 z) *
        inner ℝ (J kl.1 kl.2 z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val z) ∂μ)
      (atTop ×ˢ atTop) (𝓝 0) := by
    have h := hFluxLim.const_mul (-2)
    have h' : Tendsto (fun kl => -2 *
        ∫ z, inner ℝ (JLp kl.1 kl.2 z) (w kl z) ∂μ) (atTop ×ˢ atTop) (𝓝 0) := by
      simpa using h
    apply h'.congr'
    filter_upwards [] with kl
    rw [hFluxEq kl]
  have hsum : Tendsto (fun kl : ℕ × ℕ =>
      (∫ z, η.val z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val z *
        (vk kl.1 z - vk kl.2 z) ^ 2 ∂μ) - 2 * ∫ z,
          η.val z * (vk kl.1 z - vk kl.2 z) *
            inner ℝ (J kl.1 kl.2 z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val z) ∂μ)
      (atTop ×ˢ atTop) (𝓝 0) := by
    have hadd : Tendsto (fun kl : ℕ × ℕ =>
        (∫ z, η.val z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val z *
          (vk kl.1 z - vk kl.2 z) ^ 2 ∂μ) +
        (-2 * ∫ z, η.val z * (vk kl.1 z - vk kl.2 z) *
          inner ℝ (J kl.1 kl.2 z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val z) ∂μ))
        (atTop ×ˢ atTop) (𝓝 0) := by
      simpa using hTimeSource.add hFluxSource
    apply hadd.congr'
    filter_upwards [] with kl
    ring
  exact ⟨hFluxExport, hTimeSource, hFluxSource, hsum⟩

end Wiener.Resolutivity.Argument
end
