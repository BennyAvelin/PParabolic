/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Resolutivity.Argument.MollifiedProductTest
public import PParabolic.Regularity.Resolutivity.Argument.MollifierConvergence
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity


/-! Passing the mollified product identity to the original fields. -/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace Wiener.Resolutivity
open Wiener.LocalEnergy.Weak

private noncomputable def mollifierValue {n : ℕ} (U : Set (PParabolic.Space n × ℝ))
    (κ : ℝ → ℝ) (u : PParabolic.Space n × ℝ → ℝ) (h : ℝ) (z : PParabolic.Space n × ℝ) : ℝ :=
  ∫ s : ℝ, (h⁻¹ * κ (s / h)) * (U.indicator u) (z.1,z.2-s)

private noncomputable def mollifierVector {n : ℕ} (U : Set (PParabolic.Space n × ℝ))
    (κ : ℝ → ℝ) (F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (h : ℝ)
    (z : PParabolic.Space n × ℝ) : PParabolic.HilbertVec n :=
  ∫ s : ℝ, (h⁻¹ * κ (s / h)) • (U.indicator F) (z.1,z.2-s)

private theorem exists_norm_bound_of_continuous_compact_support
    {α E : Type*} [TopologicalSpace α] [NormedAddCommGroup E]
    {f : α → E} (hf : Continuous f) (hc : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C := by
  obtain ⟨B, hB⟩ := hf.norm.bounded_above_of_compact_support hc.norm
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  intro x
  have hbx : ‖f x‖ ≤ B := by simpa using hB x
  exact hbx.trans (le_max_left _ _)

private theorem tendsto_eLpNorm_smul_fixedCoefficient
    {α ι E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure α} {l : Filter ι} {r : ℝ≥0∞}
    {f : ι → α → E} {f₀ : α → E} {b : α → ℝ} (C : ℝ) (_hC : 0 ≤ C)
    (hb : ∀ x, |b x| ≤ C)
    (hm : AEStronglyMeasurable b μ)
    (hlim : Tendsto (fun i => eLpNorm (fun x => f i x - f₀ x) r μ) l (𝓝 0)) :
    Tendsto (fun i => eLpNorm (fun x => b x • f i x - b x • f₀ x) r μ)
      l (𝓝 0) := by
  apply PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.tendsto_eLpNorm_of_eventual_norm_le_mul (C := C) hlim
  · filter_upwards [] with i
    filter_upwards [] with x
    have he : b x • f i x - b x • f₀ x = b x • (f i x - f₀ x) := by rw [← smul_sub]
    rw [he, norm_smul, Real.norm_eq_abs]
    calc
      |b x| * ‖f i x - f₀ x‖ ≤ C * ‖f i x - f₀ x‖ :=
        mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)
      _ = C * ‖f i x - f₀ x‖ := rfl
  · filter_upwards [(tendsto_order.1 hlim).2 ∞ ENNReal.zero_lt_top] with i h
    have hi := aestronglyMeasurable_of_eLpNorm_lt_top h
    convert hm.smul hi using 1
    ext x
    exact (show b x • f i x - b x • f₀ x = b x • (f i x - f₀ x) by rw [← smul_sub])

private theorem tendsto_eLpNorm_smul_fixedCoefficient_ae
    {α ι E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure α} {l : Filter ι} {r : ℝ≥0∞}
    {f : ι → α → E} {f₀ : α → E} {b : α → ℝ} (C : ℝ) (_hC : 0 ≤ C)
    (hb : ∀ᵐ x ∂μ, |b x| ≤ C)
    (hm : AEStronglyMeasurable b μ)
    (hlim : Tendsto (fun i => eLpNorm (fun x => f i x - f₀ x) r μ) l (𝓝 0)) :
    Tendsto (fun i => eLpNorm (fun x => b x • f i x - b x • f₀ x) r μ)
      l (𝓝 0) := by
  apply PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.tendsto_eLpNorm_of_eventual_norm_le_mul (C := C) hlim
  · filter_upwards [] with i
    filter_upwards [hb] with x hx
    have he : b x • f i x - b x • f₀ x = b x • (f i x - f₀ x) := by rw [← smul_sub]
    rw [he, norm_smul, Real.norm_eq_abs]
    calc
      |b x| * ‖f i x - f₀ x‖ ≤ C * ‖f i x - f₀ x‖ :=
        mul_le_mul_of_nonneg_right hx (norm_nonneg _)
      _ = C * ‖f i x - f₀ x‖ := rfl
  · filter_upwards [(tendsto_order.1 hlim).2 ∞ ENNReal.zero_lt_top] with i h
    have hi := aestronglyMeasurable_of_eLpNorm_lt_top h
    convert hm.smul hi using 1
    ext x
    exact (show b x • f i x - b x • f₀ x = b x • (f i x - f₀ x) by rw [← smul_sub])

private theorem tendsto_eLpNorm_scalar_smul_fixedVector
    {α ι E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure α} {l : Filter ι} {r : ℝ≥0∞}
    {f : ι → α → ℝ} {f₀ : α → ℝ} {W : α → E}
    (C : ℝ) (_hC : 0 ≤ C) (hW : ∀ x, ‖W x‖ ≤ C)
    (hm : AEStronglyMeasurable W μ)
    (hlim : Tendsto (fun i => eLpNorm (fun x => f i x - f₀ x) r μ) l (𝓝 0)) :
    Tendsto (fun i => eLpNorm (fun x => f i x • W x - f₀ x • W x) r μ)
      l (𝓝 0) := by
  apply PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.tendsto_eLpNorm_of_eventual_norm_le_mul (C := C) hlim
  · filter_upwards [] with i
    filter_upwards [] with x
    have he : f i x • W x - f₀ x • W x = (f i x - f₀ x) • W x := by rw [← sub_smul]
    simp only [he, norm_smul, Real.norm_eq_abs]
    calc
      |f i x - f₀ x| * ‖W x‖ ≤ C * |f i x - f₀ x| := by
        calc
          |f i x - f₀ x| * ‖W x‖ ≤ |f i x - f₀ x| * C :=
            mul_le_mul_of_nonneg_left (hW x) (abs_nonneg _)
          _ = C * |f i x - f₀ x| := by ring
      _ = C * ‖f i x - f₀ x‖ := by rw [Real.norm_eq_abs]
  · filter_upwards [(tendsto_order.1 hlim).2 ∞ ENNReal.zero_lt_top] with i h
    have hi := aestronglyMeasurable_of_eLpNorm_lt_top h
    convert hi.smul hm using 1
    ext x
    exact (show f i x • W x - f₀ x • W x = (f i x - f₀ x) • W x by rw [← sub_smul])

private theorem tendsto_integral_mul_strong_pair_filter
    {α ι : Type*} [MeasurableSpace α] {μ : Measure α} {l : Filter ι}
    {F v : α → ℝ} {Fs vs : ι → α → ℝ} (p : PParabolic.Exponent)
    (hF : MemLp F p.dual.q μ) (hv : MemLp v p.q μ)
    (hFs : ∀ i, MemLp (Fs i) p.dual.q μ) (hvs : ∀ i, MemLp (vs i) p.q μ)
    (hFt : Tendsto (fun i => eLpNorm (fun y => Fs i y - F y) p.dual.q μ) l (𝓝 0))
    (hvt : Tendsto (fun i => eLpNorm (fun y => vs i y - v y) p.q μ) l (𝓝 0)) :
    Tendsto (fun i => ∫ y, Fs i y * vs i y ∂μ) l (𝓝 (∫ y, F y * v y ∂μ)) := by
  let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  let P := (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p.dual.q p.q
  have hFl := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' Fs hFs F hF).2 hFt
  have hvl := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' vs hvs v hv).2 hvt
  have heq (A B : α → ℝ) (hA : MemLp A p.dual.q μ) (hB : MemLp B p.q μ) :
      P (hA.toLp A) (hB.toLp B) = ∫ y, A y * B y ∂μ := by
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [hA.coeFn_toLp, hB.coeFn_toLp] with y hyA hyB
    change hA.toLp A y * hB.toLp B y = _
    rw [hyA, hyB]
  have ht := (P.continuous₂.tendsto (hF.toLp F, hv.toLp v)).comp
    (hFl.prodMk_nhds hvl)
  simpa only [Function.comp_def, Function.uncurry_apply_pair, heq] using ht

private theorem tendsto_integral_mul_L2_filter
    {α ι : Type*} [MeasurableSpace α] {μ : Measure α} {l : Filter ι}
    {F v : α → ℝ} {Fs vs : ι → α → ℝ}
    (hF : MemLp F 2 μ) (hv : MemLp v 2 μ)
    (hm : ∀ᶠ i in l, MemLp (Fs i) 2 μ ∧ MemLp (vs i) 2 μ)
    (hFt : Tendsto (fun i => eLpNorm (fun y => Fs i y - F y) 2 μ) l (𝓝 0))
    (hvt : Tendsto (fun i => eLpNorm (fun y => vs i y - v y) 2 μ) l (𝓝 0)) :
    Tendsto (fun i => ∫ y, Fs i y * vs i y ∂μ) l
      (𝓝 (∫ y, F y * v y ∂μ)) := by
  let : ENNReal.HolderConjugate 2 2 := by
    simpa only [ENNReal.ofReal_ofNat] using Real.HolderConjugate.two_two.ennrealOfReal
  let P := (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ 2 2
  let S : Set ι := {i | MemLp (Fs i) 2 μ ∧ MemLp (vs i) 2 μ}
  let lS : Filter S := l.comap Subtype.val
  have hS : Set.range (Subtype.val : S → ι) ∈ l := by
    rw [Subtype.range_coe]
    exact hm
  apply (Filter.tendsto_comap'_iff (m := fun i => ∫ y, Fs i y * vs i y ∂μ) hS).mp
  have hFl := (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
    (fun i : S => Fs i.val) (fun i => i.property.1) F hF).2
      (hFt.comp (Filter.tendsto_comap : Tendsto (Subtype.val : S → ι) lS l))
  have hvl := (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
    (fun i : S => vs i.val) (fun i => i.property.2) v hv).2
      (hvt.comp (Filter.tendsto_comap : Tendsto (Subtype.val : S → ι) lS l))
  have heq (A B : α → ℝ) (hA : MemLp A 2 μ) (hB : MemLp B 2 μ) :
      P (hA.toLp A) (hB.toLp B) = ∫ y, A y * B y ∂μ := by
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [hA.coeFn_toLp, hB.coeFn_toLp] with y hyA hyB
    change hA.toLp A y * hB.toLp B y = _
    rw [hyA,hyB]
  have ht := (P.continuous₂.tendsto (hF.toLp F,hv.toLp v)).comp
    (hFl.prodMk_nhds hvl)
  simpa only [Function.comp_def,Function.uncurry_apply_pair,heq] using ht

private structure MollifierLimitBase {n : ℕ} (p : PParabolic.Exponent)
    {C C' : Set (PParabolic.Space n × ℝ)} (h0 : ℝ)
    {u : PParabolic.Space n × ℝ → ℝ} {g J : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (wh : ℝ → PParabolic.Space n × ℝ → ℝ)
    (gh Jh : ℝ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n) where
  uLp : MemLp u p.q (volume.restrict C')
  gLp : MemLp g p.q (volume.restrict C')
  per : ∀ h, h ∈ Ioo 0 h0 →
    MemLp (wh h) 2 (volume.restrict C) ∧
    MemLp (wh h) p.q (volume.restrict C) ∧
    MemLp (gh h) p.q (volume.restrict C) ∧
    MemLp (Jh h) p.dual.q (volume.restrict C)
  valueL2 : Tendsto (fun h => eLpNorm (fun z => wh h z - u z) 2
    (volume.restrict C)) (𝓝[>] 0) (𝓝 0)
  valueLp : Tendsto (fun h => eLpNorm (fun z => wh h z - u z) p.q
    (volume.restrict C)) (𝓝[>] 0) (𝓝 0)
  gradientLp : Tendsto (fun h => eLpNorm (fun z => gh h z - g z) p.q
    (volume.restrict C)) (𝓝[>] 0) (𝓝 0)
  fluxLp : Tendsto (fun h => eLpNorm (fun z => Jh h z - J z) p.dual.q
    (volume.restrict C)) (𝓝[>] 0) (𝓝 0)

private theorem mollifier_limit_base {n : ℕ} (p : PParabolic.Exponent)
    (_hn : 1 ≤ n) {U C C' : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    (hC : IsCompact C) (hC' : IsCompact C') (hCC' : C ⊆ C') (hC'U : C' ⊆ U)
    {h0 : ℝ} (hh0 : 0 < h0)
    (hbuffer : ∀ z ∈ C, ∀ t : ℝ, |t| ≤ h0 → (z.1,z.2-t) ∈ C')
    {κ : ℝ → ℝ} (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hcκ : HasCompactSupport κ)
    (hks : tsupport κ ⊆ Icc (-1) 1) (hκn : ∀ t, 0 ≤ κ t) (hκi : ∫ t, κ t = 1)
    {u : PParabolic.Space n × ℝ → ℝ} {g J : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hEu : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u g)
    (hu2 : MemLp u 2 (volume.restrict C'))
    (hJ : MemLp J p.dual.q (volume.restrict C')) :
    let wh := fun h (z : PParabolic.Space n × ℝ) => mollifierValue U κ u h z
    let gh := fun h (z : PParabolic.Space n × ℝ) => mollifierVector U κ g h z
    let Jh := fun h (z : PParabolic.Space n × ℝ) => mollifierVector U κ J h z
    MollifierLimitBase (p := p) (C := C) (C' := C') (h0 := h0) (u := u) (g := g) (J := J) wh gh Jh := by
  classical
  obtain ⟨hup,hgp⟩ := hEu.memLp_compact hU hC' hC'U
  have hconv := PParabolic.Regularity.Internal.Resolutivity.local_mollifier_convergence p hC hC' hCC' hC'U hh0 hbuffer
    hκ hcκ hks hκn hκi hu2 hup hgp hJ
  dsimp only at hconv
  rcases hconv with ⟨hper,hL2,hLp,hgLp,hJLp⟩
  refine ⟨hup,hgp,?_,hL2,hLp,hgLp,hJLp⟩
  intro h hh
  exact ⟨(hper h hh).1,(hper h hh).2.1,(hper h hh).2.2.1,(hper h hh).2.2.2.1⟩

private theorem mollifier_left_limit {n : ℕ} (p : PParabolic.Exponent)
    {C C' : Set (PParabolic.Space n × ℝ)} (hCC' : C ⊆ C') {h0 : ℝ} (hh0 : 0 < h0)
    {u : PParabolic.Space n × ℝ → ℝ} {g J : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    {wh : ℝ → PParabolic.Space n × ℝ → ℝ} {gh Jh : ℝ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (base : MollifierLimitBase (p := p) (C := C) (C' := C') (h0 := h0) (u := u) (g := g) (J := J) wh gh Jh)
    (hJ : MemLp J p.dual.q (volume.restrict C'))
    (η : PParabolic.Analysis.smoothTestSubmodule (interior C)) :
    Tendsto (fun h => ∫ z in C, η.val z ^ 2 * inner ℝ (Jh h z) (gh h z))
      (𝓝[>] 0) (𝓝 (∫ z in C, η.val z ^ 2 * inner ℝ (J z) (g z))) := by
  classical
  let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict C
  let ζ : PParabolic.Space n × ℝ → ℝ := fun z => η.val z * η.val z
  have hηc : Continuous η.val := η.property.1.continuous
  have hηsupp : HasCompactSupport η.val := η.property.2.1
  have hζc : Continuous ζ := hηc.mul hηc
  have hζsupp : HasCompactSupport ζ := hηsupp.mul_left
  obtain ⟨Cζ,hCζ,hζbound⟩ := exists_norm_bound_of_continuous_compact_support hζc hζsupp
  have hζTop : MemLp ζ ∞ μ := (hζc.memLp_of_hasCompactSupport hζsupp).restrict C
  have hJC : MemLp J p.dual.q μ := hJ.mono_measure
    (Measure.restrict_mono hCC' le_rfl)
  have hGC : MemLp g p.q μ := base.gLp.mono_measure
    (Measure.restrict_mono hCC' le_rfl)
  let : ENNReal.HolderTriple ∞ p.q p.q :=
    (ENNReal.holderTriple_iff ∞ p.q p.q).2 (by simp)
  have hsmall : ∀ᶠ h in 𝓝[>] (0 : ℝ), h ∈ Ioo 0 h0 := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hh0).filter_mono nhdsWithin_le_nhds] with h hhpos hhlt
    exact ⟨hhpos,hhlt⟩
  have hJhMem : ∀ᶠ h in 𝓝[>] (0 : ℝ), MemLp (Jh h) p.dual.q μ := by
    filter_upwards [hsmall] with h hh
    exact (base.per h hh).2.2.2
  have hghWeightedMem : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      MemLp (fun z => ζ z • gh h z) p.q μ := by
    filter_upwards [hsmall] with h hh
    exact hζTop.smul (r := p.q) (base.per h hh).2.2.1
  have hghWeightedLimit : MemLp (fun z => ζ z • g z) p.q μ :=
    hζTop.smul (r := p.q) hGC
  have hghWeightedConv := tendsto_eLpNorm_smul_fixedCoefficient
    Cζ hCζ (fun z => by simpa only [Real.norm_eq_abs] using hζbound z) hζTop.aestronglyMeasurable base.gradientLp
  have hpairMem : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      MemLp (Jh h) p.dual.q μ ∧ MemLp (fun z => ζ z • gh h z) p.q μ :=
    hJhMem.and hghWeightedMem
  have hpair := PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.tendsto_integral_dual_inner_of_eLpNorm
    (p := p) (F := J) (V := fun z => ζ z • g z)
    (Fs := Jh) (Vs := fun h z => ζ z • gh h z) (μ := μ) (l := 𝓝[>] (0 : ℝ))
    hJC hghWeightedLimit hpairMem base.fluxLp hghWeightedConv
  have hseq : (fun h => ∫ z, inner ℝ (Jh h z) (ζ z • gh h z) ∂μ) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun h => ∫ z in C, η.val z ^ 2 * inner ℝ (Jh h z) (gh h z)) := by
    filter_upwards [] with h
    simp only [μ,ζ,inner_smul_right]
    apply integral_congr_ae
    filter_upwards [] with z
    ring
  have hlim : (∫ z, inner ℝ (J z) (ζ z • g z) ∂μ) =
      ∫ z in C, η.val z ^ 2 * inner ℝ (J z) (g z) := by
    simp only [μ,ζ,inner_smul_right]
    apply integral_congr_ae
    filter_upwards [] with z
    ring
  simpa only [hlim] using hpair.congr' hseq

private theorem mollifier_square_limit_core {n : ℕ} (p : PParabolic.Exponent)
    {C C' : Set (PParabolic.Space n × ℝ)} (hCC' : C ⊆ C') {h0 : ℝ} (hh0 : 0 < h0)
    {u : PParabolic.Space n × ℝ → ℝ} {g J : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    {wh : ℝ → PParabolic.Space n × ℝ → ℝ} {gh Jh : ℝ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (base : MollifierLimitBase (p := p) (C := C) (C' := C') (h0 := h0)
      (u := u) (g := g) (J := J) wh gh Jh)
    (hu2 : MemLp u 2 (volume.restrict C')) (b : PParabolic.Space n × ℝ → ℝ)
    (Cb : ℝ) (hCb : 0 ≤ Cb)
    (hbBound : ∀ᵐ z ∂(volume.restrict C), |b z| ≤ Cb)
    (hbTop : MemLp b ∞ (volume.restrict C)) :
    Tendsto (fun h => ∫ z in C, b z * (wh h z) ^ 2)
      (𝓝[>] 0) (𝓝 (∫ z in C, b z * (u z) ^ 2)) := by
  classical
  let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict C
  have hUC : MemLp u 2 μ := hu2.mono_measure (Measure.restrict_mono hCC' le_rfl)
  let : ENNReal.HolderTriple ∞ 2 2 :=
    (ENNReal.holderTriple_iff ∞ 2 2).2 (by simp)
  have hsmall : ∀ᶠ h in 𝓝[>] (0 : ℝ), h ∈ Ioo 0 h0 := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hh0).filter_mono nhdsWithin_le_nhds] with h hhpos hhlt
    exact ⟨hhpos,hhlt⟩
  have hVmem (h : ℝ) (hh : h ∈ Ioo 0 h0) : MemLp (b * wh h) 2 μ := by
    have hm := hbTop.smul (r := 2) (base.per h hh).1
    simpa only [smul_eq_mul] using hm
  have hVlim : MemLp (b * u) 2 μ := by
    have hm := hbTop.smul (r := 2) hUC
    simpa only [smul_eq_mul] using hm
  have hVconv := tendsto_eLpNorm_smul_fixedCoefficient_ae
    Cb hCb hbBound hbTop.aestronglyMeasurable base.valueL2
  have hpairMem : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      MemLp (wh h) 2 μ ∧ MemLp (b * wh h) 2 μ := by
    filter_upwards [hsmall] with h hh
    exact ⟨(base.per h hh).1,hVmem h hh⟩
  have hpair := tendsto_integral_mul_L2_filter
    (F := u) (v := b * u) (Fs := wh)
    (vs := fun h => b * wh h) (μ := μ) (l := 𝓝[>] (0 : ℝ))
    hUC hVlim hpairMem base.valueL2 hVconv
  have hseq : (fun h => ∫ z, wh h z * (b z * wh h z) ∂μ) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun h => ∫ z in C, b z * (wh h z) ^ 2) := by
    filter_upwards [] with h
    simp only [μ]
    apply integral_congr_ae
    filter_upwards [] with z
    ring
  have hlim : (∫ z, u z * (b * u) z ∂μ) = ∫ z in C, b z * (u z) ^ 2 := by
    simp only [μ]
    apply integral_congr_ae
    filter_upwards [] with z
    simp only [Pi.mul_apply]
    ring
  simpa only [hlim] using hpair.congr' hseq


private theorem mollifier_cross_limit_core {n : ℕ} (p : PParabolic.Exponent)
    {C C' : Set (PParabolic.Space n × ℝ)} (hCC' : C ⊆ C') {h0 : ℝ} (hh0 : 0 < h0)
    {u : PParabolic.Space n × ℝ → ℝ} {g J : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    {wh : ℝ → PParabolic.Space n × ℝ → ℝ} {gh Jh : ℝ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (base : MollifierLimitBase (p := p) (C := C) (C' := C') (h0 := h0)
      (u := u) (g := g) (J := J) wh gh Jh)
    (hJ : MemLp J p.dual.q (volume.restrict C'))
    (W : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (hWTop : MemLp W ∞ (volume.restrict C))
    (CW : ℝ) (hCW : 0 ≤ CW) (hWbound : ∀ z, ‖W z‖ ≤ CW)
    (a : ℝ → PParabolic.Space n × ℝ → ℝ) (a0 : PParabolic.Space n × ℝ → ℝ)
    (ha : MemLp a0 p.q (volume.restrict C))
    (haSeq : ∀ h, h ∈ Ioo 0 h0 → MemLp (a h) p.q (volume.restrict C))
    (haConv : Tendsto (fun h => eLpNorm (fun z => a h z - a0 z) p.q
      (volume.restrict C)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun h => ∫ z, inner ℝ (Jh h z) (a h z • W z) ∂(volume.restrict C))
      (𝓝[>] 0)
      (𝓝 (∫ z, inner ℝ (J z) (a0 z • W z) ∂(volume.restrict C))) := by
  classical
  let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict C
  have hJC : MemLp J p.dual.q μ := hJ.mono_measure
    (Measure.restrict_mono hCC' le_rfl)
  have hWmem (h : ℝ) (hh : h ∈ Ioo 0 h0) : MemLp (fun z => a h z • W z) p.q μ :=
    (haSeq h hh).smul (r := p.q) hWTop
  have hWlim : MemLp (fun z => a0 z • W z) p.q μ :=
    ha.smul (r := p.q) hWTop
  have hsmall : ∀ᶠ h in 𝓝[>] (0 : ℝ), h ∈ Ioo 0 h0 := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hh0).filter_mono nhdsWithin_le_nhds] with h hhpos hhlt
    exact ⟨hhpos,hhlt⟩
  have hWeventual : ∀ᶠ h in 𝓝[>] (0 : ℝ), MemLp (fun z => a h z • W z) p.q μ := by
    filter_upwards [hsmall] with h hh
    exact hWmem h hh
  have hWconv := tendsto_eLpNorm_scalar_smul_fixedVector
    CW hCW hWbound hWTop.aestronglyMeasurable haConv
  have hpairMem : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      MemLp (Jh h) p.dual.q μ ∧ MemLp (fun z => a h z • W z) p.q μ := by
    filter_upwards [hsmall] with h hh
    exact ⟨(base.per h hh).2.2.2,hWmem h hh⟩
  exact PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.tendsto_integral_dual_inner_of_eLpNorm
    (p := p) (F := J) (V := fun z => a0 z • W z) (Fs := Jh)
    (Vs := fun h z => a h z • W z) (μ := μ) (l := 𝓝[>] (0 : ℝ))
    hJC hWlim hpairMem base.fluxLp hWconv

private theorem mollifier_cross_limit {n : ℕ} (p : PParabolic.Exponent)
    {C C' : Set (PParabolic.Space n × ℝ)} (hCC' : C ⊆ C') {h0 : ℝ} (hh0 : 0 < h0)
    {u : PParabolic.Space n × ℝ → ℝ} {g J : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    {wh : ℝ → PParabolic.Space n × ℝ → ℝ} {gh Jh : ℝ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (base : MollifierLimitBase (p := p) (C := C) (C' := C') (h0 := h0)
      (u := u) (g := g) (J := J) wh gh Jh)
    (hJ : MemLp J p.dual.q (volume.restrict C'))
    (η : PParabolic.Analysis.smoothTestSubmodule (interior C)) :
    Tendsto (fun h => ∫ z in C, η.val z * wh h z *
      inner ℝ (Jh h z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val z))
      (𝓝[>] 0) (𝓝 (∫ z in C, η.val z * u z *
      inner ℝ (J z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val z))) := by
  classical
  let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict C
  let W : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val z
  let a : ℝ → PParabolic.Space n × ℝ → ℝ := fun h => η.val * wh h
  let a0 : PParabolic.Space n × ℝ → ℝ := η.val * u
  have hηc : Continuous η.val := η.property.1.continuous
  have hηsupp : HasCompactSupport η.val := η.property.2.1
  obtain ⟨Cη,hCη,hηnorm⟩ := exists_norm_bound_of_continuous_compact_support hηc hηsupp
  have hηbound : ∀ z, |η.val z| ≤ Cη := by
    intro z
    simpa only [Real.norm_eq_abs] using hηnorm z
  have hηTop : MemLp η.val ∞ μ := (hηc.memLp_of_hasCompactSupport hηsupp).restrict C
  have hWc : Continuous W :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.continuous_testSpatialGradient_C1
      (η.property.1.of_le (by simp))
  have hWsupp : HasCompactSupport W :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.hasCompactSupport_testSpatialGradient hηsupp
  obtain ⟨CW,hCW,hWnorm⟩ := exists_norm_bound_of_continuous_compact_support hWc hWsupp
  have hWbound : ∀ z, ‖W z‖ ≤ CW := hWnorm
  have hWTop : MemLp W ∞ μ :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient η.property.1 η.property.2.1 ∞ volume |>.restrict C
  let : ENNReal.HolderTriple ∞ p.q p.q :=
    (ENNReal.holderTriple_iff ∞ p.q p.q).2 (by simp)
  have haSeq (h : ℝ) (hh : h ∈ Ioo 0 h0) : MemLp (a h) p.q μ := by
    have hm := hηTop.smul (r := p.q) (base.per h hh).2.1
    change MemLp (a h) p.q μ
    simpa [a,smul_eq_mul] using hm
  have ha : MemLp a0 p.q μ := by
    have hm := hηTop.smul (r := p.q) (base.uLp.mono_measure (Measure.restrict_mono hCC' le_rfl))
    change MemLp a0 p.q μ
    simpa [a0,smul_eq_mul] using hm
  have haConv := tendsto_eLpNorm_smul_fixedCoefficient
    Cη hCη (fun z => by simpa only [Real.norm_eq_abs] using hηbound z) hηTop.aestronglyMeasurable base.valueLp
  have hcore := mollifier_cross_limit_core (n := n) (p := p) (C := C) (C' := C')
    (hCC' := hCC') (h0 := h0) (hh0 := hh0) (u := u) (g := g) (J := J)
    (wh := wh) (gh := gh) (Jh := Jh) base hJ W hWTop CW hCW hWbound a a0 ha haSeq haConv
  have hseq : (fun h => ∫ z, inner ℝ (Jh h z) (a h z • W z) ∂μ) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun h => ∫ z in C, η.val z * wh h z *
        inner ℝ (Jh h z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val z)) := by
    filter_upwards [] with h
    simp only [μ,a,W,inner_smul_right]
    apply integral_congr_ae
    filter_upwards [] with z
    simp only [Pi.mul_apply]
  have hlim : (∫ z, inner ℝ (J z) (a0 z • W z) ∂μ) =
      ∫ z in C, η.val z * u z * inner ℝ (J z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val z) := by
    simp only [μ,a0,W,inner_smul_right]
    apply integral_congr_ae
    filter_upwards [] with z
    simp only [Pi.mul_apply]
  simpa only [hlim,μ,a0,W,inner_smul_right,Pi.mul_apply] using hcore.congr' hseq

private theorem mollifier_product_identity_at_h {n : ℕ} (p : PParabolic.Exponent) (hn : 1 ≤ n)
    {U C C' : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    (hC : IsCompact C) (hC' : IsCompact C') (hCC' : C ⊆ C') (hC'U : C' ⊆ U)
    {h0 : ℝ} (hh0 : 0 < h0)
    (hbuffer : ∀ z ∈ C, ∀ t : ℝ, |t| ≤ h0 → (z.1,z.2-t) ∈ C')
    {κ : ℝ → ℝ} (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hcκ : HasCompactSupport κ)
    (hks : tsupport κ ⊆ Icc (-1) 1) (hκn : ∀ t, 0 ≤ κ t) (hκi : ∫ t, κ t = 1)
    {u : PParabolic.Space n × ℝ → ℝ} {g J : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hEu : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u g)
    (hu2 : MemLp u 2 (volume.restrict C'))
    (hJ : MemLp J p.dual.q (volume.restrict C'))
    (heq : ∀ ψ : PParabolic.Analysis.smoothTestSubmodule U,
      (∫ z in U, -u z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z +
        inner ℝ (J z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z)) = 0)
    (η : PParabolic.Analysis.smoothTestSubmodule (interior C)) (h : ℝ) (hh : h ∈ Ioo 0 h0) :
    let wh := fun z : PParabolic.Space n × ℝ => mollifierValue U κ u h z
    let gh := fun z : PParabolic.Space n × ℝ => mollifierVector U κ g h z
    let Jh := fun z : PParabolic.Space n × ℝ => mollifierVector U κ J h z
    let b := fun z : PParabolic.Space n × ℝ => η.val z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val z
    (∫ z in C, η.val z ^ 2 * inner ℝ (Jh z) (gh z)) =
      (∫ z in C, b z * (wh z) ^ 2) -
        2 * (∫ z in C, η.val z * wh z *
          inner ℝ (Jh z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val z)) := by
  classical
  let wh : PParabolic.Space n × ℝ → ℝ := fun z => mollifierValue U κ u h z
  let gh : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => mollifierVector U κ g h z
  let Jh : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => mollifierVector U κ J h z
  let b : PParabolic.Space n × ℝ → ℝ := fun z => η.val z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val z
  have hprod := PParabolic.Regularity.Internal.Resolutivity.mollified_product_test_step p hn hU hC hC' hCC' hC'U
    hh0 hbuffer hκ hcκ hks hκn hκi hEu hu2 hJ heq η (h := h) hh
  dsimp only [wh,gh,Jh] at hprod
  rcases hprod with ⟨_,_,_,_,_,_,_,_,_,_,_,hformula⟩
  simpa [b,wh,gh,Jh,mollifierValue,mollifierVector,pow_two] using hformula

private theorem testTimeCoefficient_bounds {n : ℕ} {C : Set (PParabolic.Space n × ℝ)}
    (η : PParabolic.Analysis.smoothTestSubmodule (interior C)) :
    ∃ Cb : ℝ, 0 ≤ Cb ∧
      (∀ᵐ z ∂(volume.restrict C),
        |η.val z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val z| ≤ Cb) ∧
      MemLp (fun z => η.val z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val z)
        ∞ (volume.restrict C) := by
  classical
  let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict C
  have hηc : Continuous η.val := η.property.1.continuous
  have hηsupp : HasCompactSupport η.val := η.property.2.1
  have hηTop : MemLp η.val ∞ μ :=
    (hηc.memLp_of_hasCompactSupport hηsupp).restrict C
  have hdtTop : MemLp (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val) ∞ μ :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative η.property.1 η.property.2.1 ∞ volume)
      |>.restrict C
  let : ENNReal.HolderTriple ∞ ∞ ∞ :=
    (ENNReal.holderTriple_iff ∞ ∞ ∞).2 (by simp)
  let b : PParabolic.Space n × ℝ → ℝ := fun z => η.val z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val z
  have hbTop : MemLp b ∞ μ := by
    change MemLp (η.val * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val) ∞ μ
    exact hηTop.mul (p := ∞) (q := ∞) (r := ∞) hdtTop
  have hessEq : eLpNormEssSup b μ = ENNReal.ofReal (eLpNorm b ∞ μ).toReal := by
    calc
      eLpNormEssSup b μ = eLpNorm b ∞ μ := (eLpNorm_exponent_top hbTop.aestronglyMeasurable).symm
      _ = ENNReal.ofReal (eLpNorm b ∞ μ).toReal :=
        (ENNReal.ofReal_toReal hbTop.eLpNorm_ne_top).symm
  let Cb : ℝ := (eLpNorm b ∞ μ).toReal
  have hCb : 0 ≤ Cb := ENNReal.toReal_nonneg
  have hbBound : ∀ᵐ z ∂μ, |b z| ≤ Cb := by
    filter_upwards [enorm_ae_le_eLpNormEssSup b μ] with z hz
    have hz' : ENNReal.ofReal |b z| ≤ ENNReal.ofReal Cb := by
      simpa only [Real.enorm_eq_ofReal_abs,hessEq] using hz
    exact (ENNReal.ofReal_le_ofReal_iff hCb).mp hz'
  exact ⟨Cb,hCb,by simpa only [b] using hbBound, by simpa only [μ,b] using hbTop⟩

private theorem mollifier_left_limit_source {n : ℕ} (p : PParabolic.Exponent) (hn : 1 ≤ n)
    {U C C' : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    (hC : IsCompact C) (hC' : IsCompact C') (hCC' : C ⊆ C') (hC'U : C' ⊆ U)
    {h0 : ℝ} (hh0 : 0 < h0)
    (hbuffer : ∀ z ∈ C, ∀ t : ℝ, |t| ≤ h0 → (z.1,z.2-t) ∈ C')
    {κ : ℝ → ℝ} (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hcκ : HasCompactSupport κ)
    (hks : tsupport κ ⊆ Icc (-1) 1) (hκn : ∀ t, 0 ≤ κ t) (hκi : ∫ t, κ t = 1)
    {u : PParabolic.Space n × ℝ → ℝ} {g J : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hEu : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u g)
    (hu2 : MemLp u 2 (volume.restrict C'))
    (hJ : MemLp J p.dual.q (volume.restrict C'))
    (_heq : ∀ ψ : PParabolic.Analysis.smoothTestSubmodule U,
      (∫ z in U, -u z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z +
        inner ℝ (J z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z)) = 0)
    (η : PParabolic.Analysis.smoothTestSubmodule (interior C)):
    let _wh := fun h (z : PParabolic.Space n × ℝ) => mollifierValue U κ u h z
    let gh := fun h (z : PParabolic.Space n × ℝ) => mollifierVector U κ g h z
    let Jh := fun h (z : PParabolic.Space n × ℝ) => mollifierVector U κ J h z
    Tendsto (fun h => ∫ z in C, η.val z ^ 2 * inner ℝ (Jh h z) (gh h z))
      (𝓝[>] 0) (𝓝 (∫ z in C, η.val z ^ 2 * inner ℝ (J z) (g z))) := by
  classical
  let wh : ℝ → PParabolic.Space n × ℝ → ℝ := fun h z => mollifierValue U κ u h z
  let gh : ℝ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun h z => mollifierVector U κ g h z
  let Jh : ℝ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun h z => mollifierVector U κ J h z
  have hbase : MollifierLimitBase (p := p) (C := C) (C' := C') (h0 := h0)
      (u := u) (g := g) (J := J) wh gh Jh :=
    mollifier_limit_base p hn hU hC hC' hCC' hC'U hh0 hbuffer
      hκ hcκ hks hκn hκi hEu hu2 hJ
  exact mollifier_left_limit p hCC' hh0 hbase hJ η

private theorem mollifier_square_limit_source {n : ℕ} (p : PParabolic.Exponent) (hn : 1 ≤ n)
    {U C C' : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    (hC : IsCompact C) (hC' : IsCompact C') (hCC' : C ⊆ C') (hC'U : C' ⊆ U)
    {h0 : ℝ} (hh0 : 0 < h0)
    (hbuffer : ∀ z ∈ C, ∀ t : ℝ, |t| ≤ h0 → (z.1,z.2-t) ∈ C')
    {κ : ℝ → ℝ} (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hcκ : HasCompactSupport κ)
    (hks : tsupport κ ⊆ Icc (-1) 1) (hκn : ∀ t, 0 ≤ κ t) (hκi : ∫ t, κ t = 1)
    {u : PParabolic.Space n × ℝ → ℝ} {g J : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hEu : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u g)
    (hu2 : MemLp u 2 (volume.restrict C'))
    (hJ : MemLp J p.dual.q (volume.restrict C'))
    (_heq : ∀ ψ : PParabolic.Analysis.smoothTestSubmodule U,
      (∫ z in U, -u z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z +
        inner ℝ (J z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z)) = 0)
    (η : PParabolic.Analysis.smoothTestSubmodule (interior C)):
    let wh := fun h (z : PParabolic.Space n × ℝ) => mollifierValue U κ u h z
    let _gh := fun h (z : PParabolic.Space n × ℝ) => mollifierVector U κ g h z
    let _Jh := fun h (z : PParabolic.Space n × ℝ) => mollifierVector U κ J h z
    let b := fun z : PParabolic.Space n × ℝ => η.val z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val z
    Tendsto (fun h => ∫ z in C, b z * (wh h z) ^ 2)
      (𝓝[>] 0) (𝓝 (∫ z in C, b z * (u z) ^ 2)) := by
  classical
  let wh : ℝ → PParabolic.Space n × ℝ → ℝ := fun h z => mollifierValue U κ u h z
  let gh : ℝ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun h z => mollifierVector U κ g h z
  let Jh : ℝ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun h z => mollifierVector U κ J h z
  have hbase : MollifierLimitBase (p := p) (C := C) (C' := C') (h0 := h0)
      (u := u) (g := g) (J := J) wh gh Jh :=
    mollifier_limit_base p hn hU hC hC' hCC' hC'U hh0 hbuffer
      hκ hcκ hks hκn hκi hEu hu2 hJ
  let b : PParabolic.Space n × ℝ → ℝ := fun z => η.val z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val z
  obtain ⟨Cb,hCb,hbBound,hbTop⟩ := testTimeCoefficient_bounds η
  have hsq := mollifier_square_limit_core p hCC' hh0 hbase hu2
    (fun z => η.val z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val z) Cb hCb hbBound hbTop
  simpa only [wh,b] using hsq

private theorem mollifier_cross_limit_source {n : ℕ} (p : PParabolic.Exponent) (hn : 1 ≤ n)
    {U C C' : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    (hC : IsCompact C) (hC' : IsCompact C') (hCC' : C ⊆ C') (hC'U : C' ⊆ U)
    {h0 : ℝ} (hh0 : 0 < h0)
    (hbuffer : ∀ z ∈ C, ∀ t : ℝ, |t| ≤ h0 → (z.1,z.2-t) ∈ C')
    {κ : ℝ → ℝ} (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hcκ : HasCompactSupport κ)
    (hks : tsupport κ ⊆ Icc (-1) 1) (hκn : ∀ t, 0 ≤ κ t) (hκi : ∫ t, κ t = 1)
    {u : PParabolic.Space n × ℝ → ℝ} {g J : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hEu : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u g)
    (hu2 : MemLp u 2 (volume.restrict C'))
    (hJ : MemLp J p.dual.q (volume.restrict C'))
    (_heq : ∀ ψ : PParabolic.Analysis.smoothTestSubmodule U,
      (∫ z in U, -u z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z +
        inner ℝ (J z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z)) = 0)
    (η : PParabolic.Analysis.smoothTestSubmodule (interior C)):
    let wh := fun h (z : PParabolic.Space n × ℝ) => mollifierValue U κ u h z
    let _gh := fun h (z : PParabolic.Space n × ℝ) => mollifierVector U κ g h z
    let Jh := fun h (z : PParabolic.Space n × ℝ) => mollifierVector U κ J h z
    Tendsto (fun h => ∫ z in C, η.val z * wh h z *
      inner ℝ (Jh h z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val z))
      (𝓝[>] 0) (𝓝 (∫ z in C, η.val z * u z *
      inner ℝ (J z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val z))) := by
  classical
  let wh : ℝ → PParabolic.Space n × ℝ → ℝ := fun h z => mollifierValue U κ u h z
  let gh : ℝ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun h z => mollifierVector U κ g h z
  let Jh : ℝ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun h z => mollifierVector U κ J h z
  have hbase : MollifierLimitBase (p := p) (C := C) (C' := C') (h0 := h0)
      (u := u) (g := g) (J := J) wh gh Jh :=
    mollifier_limit_base p hn hU hC hC' hCC' hC'U hh0 hbuffer
      hκ hcκ hks hκn hκi hEu hu2 hJ
  exact mollifier_cross_limit p hCC' hh0 hbase hJ η

private theorem mollifier_limit_terms {n : ℕ} (p : PParabolic.Exponent) (hn : 1 ≤ n)
    {U C C' : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    (hC : IsCompact C) (hC' : IsCompact C') (hCC' : C ⊆ C') (hC'U : C' ⊆ U)
    {h0 : ℝ} (hh0 : 0 < h0)
    (hbuffer : ∀ z ∈ C, ∀ t : ℝ, |t| ≤ h0 → (z.1,z.2-t) ∈ C')
    {κ : ℝ → ℝ} (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hcκ : HasCompactSupport κ)
    (hks : tsupport κ ⊆ Icc (-1) 1) (hκn : ∀ t, 0 ≤ κ t) (hκi : ∫ t, κ t = 1)
    {u : PParabolic.Space n × ℝ → ℝ} {g J : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hEu : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u g)
    (hu2 : MemLp u 2 (volume.restrict C'))
    (hJ : MemLp J p.dual.q (volume.restrict C'))
    (heq : ∀ ψ : PParabolic.Analysis.smoothTestSubmodule U,
      (∫ z in U, -u z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z +
        inner ℝ (J z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z)) = 0)
    (η : PParabolic.Analysis.smoothTestSubmodule (interior C)) :
    let wh := fun h (z : PParabolic.Space n × ℝ) => mollifierValue U κ u h z
    let gh := fun h (z : PParabolic.Space n × ℝ) => mollifierVector U κ g h z
    let Jh := fun h (z : PParabolic.Space n × ℝ) => mollifierVector U κ J h z
    let b := fun z : PParabolic.Space n × ℝ => η.val z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val z
    (Tendsto (fun h => ∫ z in C, η.val z ^ 2 * inner ℝ (Jh h z) (gh h z))
        (𝓝[>] 0) (𝓝 (∫ z in C, η.val z ^ 2 * inner ℝ (J z) (g z))) ∧
      Tendsto (fun h => ∫ z in C, b z * (wh h z) ^ 2)
        (𝓝[>] 0) (𝓝 (∫ z in C, b z * (u z) ^ 2)) ∧
      Tendsto (fun h => ∫ z in C, η.val z * wh h z *
          inner ℝ (Jh h z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val z))
        (𝓝[>] 0) (𝓝 (∫ z in C, η.val z * u z *
          inner ℝ (J z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val z)))) := by
  have hleft := mollifier_left_limit_source p hn hU hC hC' hCC' hC'U hh0 hbuffer
    hκ hcκ hks hκn hκi hEu hu2 hJ heq η
  have hsquare := mollifier_square_limit_source p hn hU hC hC' hCC' hC'U hh0 hbuffer
    hκ hcκ hks hκn hκi hEu hu2 hJ heq η
  have hcross := mollifier_cross_limit_source p hn hU hC hC' hCC' hC'U hh0 hbuffer
    hκ hcκ hks hκn hκi hEu hu2 hJ heq η
  exact ⟨hleft,hsquare,hcross⟩

theorem _root_.PParabolic.Regularity.Internal.Resolutivity.mollifier_limit_product_identity {n : ℕ} (p : PParabolic.Exponent) (hn : 1 ≤ n)
    {U C C' : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    (hC : IsCompact C) (hC' : IsCompact C') (hCC' : C ⊆ C') (hC'U : C' ⊆ U)
    {h0 : ℝ} (hh0 : 0 < h0)
    (hbuffer : ∀ z ∈ C, ∀ t : ℝ, |t| ≤ h0 → (z.1,z.2-t) ∈ C')
    {κ : ℝ → ℝ} (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hcκ : HasCompactSupport κ)
    (hks : tsupport κ ⊆ Icc (-1) 1) (hκn : ∀ t, 0 ≤ κ t) (hκi : ∫ t, κ t = 1)
    {u : PParabolic.Space n × ℝ → ℝ} {g J : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hEu : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u g)
    (hu2 : MemLp u 2 (volume.restrict C'))
    (hJ : MemLp J p.dual.q (volume.restrict C'))
    (heq : ∀ ψ : PParabolic.Analysis.smoothTestSubmodule U,
      (∫ z in U, -u z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z +
        inner ℝ (J z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z)) = 0)
    (η : PParabolic.Analysis.smoothTestSubmodule (interior C)) :
    let wh := fun h (z : PParabolic.Space n × ℝ) => ∫ s : ℝ,
      (h⁻¹ * κ (s / h)) * (U.indicator u) (z.1,z.2-s)
    let gh := fun h (z : PParabolic.Space n × ℝ) => ∫ s : ℝ,
      (h⁻¹ * κ (s / h)) • (U.indicator g) (z.1,z.2-s)
    let Jh := fun h (z : PParabolic.Space n × ℝ) => ∫ s : ℝ,
      (h⁻¹ * κ (s / h)) • (U.indicator J) (z.1,z.2-s)
    let b := fun z : PParabolic.Space n × ℝ => η.val z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val z
    (Tendsto (fun h => ∫ z in C, η.val z ^ 2 * inner ℝ (Jh h z) (gh h z))
        (𝓝[>] 0) (𝓝 (∫ z in C, η.val z ^ 2 * inner ℝ (J z) (g z))) ∧
      Tendsto (fun h => ∫ z in C, b z * (wh h z) ^ 2)
        (𝓝[>] 0) (𝓝 (∫ z in C, b z * (u z) ^ 2)) ∧
      Tendsto (fun h => ∫ z in C, η.val z * wh h z *
          inner ℝ (Jh h z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val z))
        (𝓝[>] 0) (𝓝 (∫ z in C, η.val z * u z *
          inner ℝ (J z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val z)))) ∧
      ((∫ z in C, η.val z ^ 2 * inner ℝ (J z) (g z)) =
        (∫ z in C, b z * (u z) ^ 2) -
          2 * (∫ z in C, η.val z * u z * inner ℝ (J z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val z))) := by
  classical
  let wh := fun h (z : PParabolic.Space n × ℝ) => Wiener.Resolutivity.mollifierValue U κ u h z
  let gh := fun h (z : PParabolic.Space n × ℝ) => Wiener.Resolutivity.mollifierVector U κ g h z
  let Jh := fun h (z : PParabolic.Space n × ℝ) => Wiener.Resolutivity.mollifierVector U κ J h z
  let b : PParabolic.Space n × ℝ → ℝ := fun z => η.val z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val z
  have hterms := Wiener.Resolutivity.mollifier_limit_terms p hn hU hC hC' hCC' hC'U hh0 hbuffer
    hκ hcκ hks hκn hκi hEu hu2 hJ heq η
  rcases hterms with ⟨hleft, hsquare, hcross⟩
  have hsourceIdentity (h : ℝ) (hh : h ∈ Ioo 0 h0) :
      (∫ z in C, η.val z ^ 2 * inner ℝ (Jh h z) (gh h z)) =
        (∫ z in C, b z * (wh h z) ^ 2) -
          2 * (∫ z in C, η.val z * wh h z *
            inner ℝ (Jh h z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val z)) := by
    simpa only [wh,gh,Jh,b] using
      Wiener.Resolutivity.mollifier_product_identity_at_h p hn hU hC hC' hCC' hC'U hh0 hbuffer
        hκ hcκ hks hκn hκi hEu hu2 hJ heq η h hh
  have htwo : Tendsto (fun _ : ℝ => (2 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 2) :=
    tendsto_const_nhds
  have hrhs : Tendsto (fun h => (∫ z in C, b z * (wh h z) ^ 2) -
      2 * (∫ z in C, η.val z * wh h z *
        inner ℝ (Jh h z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val z)))
      (𝓝[>] (0 : ℝ))
      (𝓝 ((∫ z in C, b z * (u z) ^ 2) -
        2 * (∫ z in C, η.val z * u z *
          inner ℝ (J z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val z)))) := by
    exact hsquare.sub (htwo.mul hcross)
  have hseqEq : (fun h => ∫ z in C,
      η.val z ^ 2 * inner ℝ (Jh h z) (gh h z)) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun h => (∫ z in C, b z * (wh h z) ^ 2) -
        2 * (∫ z in C, η.val z * wh h z *
          inner ℝ (Jh h z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val z))) := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hh0).filter_mono nhdsWithin_le_nhds] with h hhpos hhlt
    exact hsourceIdentity h ⟨hhpos,hhlt⟩
  have hleftRhs := hleft.congr' hseqEq
  have hidentity := tendsto_nhds_unique hleftRhs hrhs
  refine ⟨⟨hleft,hsquare,hcross⟩, ?_⟩
  simpa only [b] using hidentity

end Wiener.Resolutivity
