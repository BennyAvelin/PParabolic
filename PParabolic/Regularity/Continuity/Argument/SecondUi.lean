/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Continuity.Argument.SecondSetBound
public import Mathlib.MeasureTheory.Function.UniformIntegrable
import PParabolic.Regularity.Continuity.Argument.VitaliSecond
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity


@[expose] public section

namespace Wiener.Resolutivity

open MeasureTheory Filter
open scoped ENNReal Topology

private theorem rn68_second_exists_small_integral_of_integrable_nonneg
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : α → ℝ}
    (hg : Integrable g μ) (hgn : ∀ x, 0 ≤ g x) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ S, MeasurableSet S → μ S ≤ ENNReal.ofReal δ →
        ∫ x in S, g x ∂μ ≤ ε := by
  classical
  intro ε hε
  let tail : ℕ → α → ℝ := fun N x => max (g x - (N : ℝ)) 0
  have htailMeas (N : ℕ) : AEStronglyMeasurable (tail N) μ := by
    have hsub : AEStronglyMeasurable (fun x => g x - (N : ℝ)) μ :=
      hg.1.sub (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : α => (N : ℝ)) μ)
    have habs : AEStronglyMeasurable (fun x => |g x - (N : ℝ)|) μ := hsub.norm
    have hformula (x : α) : tail N x =
        ((g x - (N : ℝ)) + |g x - (N : ℝ)|) / 2 := by
      dsimp [tail]
      by_cases hx : g x - (N : ℝ) ≤ 0
      · rw [max_eq_right hx, abs_of_nonpos hx]
        ring
      · have hx' : 0 ≤ g x - (N : ℝ) := le_of_not_ge hx
        rw [max_eq_left hx', abs_of_nonneg hx']
        ring
    rw [show tail N = fun x =>
        ((g x - (N : ℝ)) + |g x - (N : ℝ)|) / 2 from funext hformula]
    have hadd := hsub.add habs
    have hmul : AEStronglyMeasurable
        (fun x => (2 : ℝ)⁻¹ * ((g x - (N : ℝ)) + |g x - (N : ℝ)|)) μ :=
      hadd.const_mul _
    convert hmul using 1
    ext x
    ring
  have htailBound : ∀ᶠ N : ℕ in atTop, ∀ᵐ x ∂μ, ‖tail N x‖ ≤ g x := by
    filter_upwards [] with N
    filter_upwards [] with x
    have hmax : 0 ≤ tail N x := le_max_right _ _
    rw [Real.norm_eq_abs, abs_of_nonneg hmax]
    change max (g x - (N : ℝ)) 0 ≤ g x
    exact max_le (sub_le_self _ (Nat.cast_nonneg N)) (hgn x)
  have htailPoint (x : α) : Tendsto (fun N : ℕ => tail N x) atTop (𝓝 0) := by
    have heq : (fun N : ℕ => tail N x) =ᶠ[atTop] fun _ => (0 : ℝ) := by
      filter_upwards [eventually_ge_atTop (Nat.ceil (g x))] with N hN
      have hNreal : (Nat.ceil (g x) : ℝ) ≤ N := by exact_mod_cast hN
      have hle : g x ≤ (N : ℝ) := (Nat.le_ceil (g x)).trans hNreal
      have hdiff : g x - (N : ℝ) ≤ 0 := by linarith
      change max (g x - (N : ℝ)) 0 = 0
      exact max_eq_right hdiff
    exact (tendsto_congr' heq.symm).mp tendsto_const_nhds
  have htailLimit : Tendsto (fun N : ℕ => ∫ x, tail N x ∂μ) atTop (𝓝 0) := by
    simpa [tail] using
      (tendsto_integral_filter_of_dominated_convergence (bound := g)
        (Filter.Eventually.of_forall htailMeas) htailBound hg (ae_of_all μ htailPoint))
  have hsmall : ∀ᶠ N : ℕ in atTop, ∫ x, tail N x ∂μ < ε / 2 := by
    have h := htailLimit.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 2))
    simpa using h
  obtain ⟨N, hN⟩ := hsmall.exists
  let δ : ℝ := ε / (2 * ((N : ℝ) + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hNdelta : (N : ℝ) * δ ≤ ε / 2 := by
    dsimp [δ]
    have hd : 0 < 2 * ((N : ℝ) + 1) := by positivity
    rw [← mul_div_assoc]
    exact (div_le_iff₀ hd).2 (by
      have hNle : (N : ℝ) ≤ (N : ℝ) + 1 := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hNle hε.le])
  refine ⟨δ, hδ, ?_⟩
  intro S hS hSμ
  have hSfinite : μ S < ⊤ := lt_of_le_of_lt hSμ (ENNReal.ofReal_lt_top)
  let μS := μ.restrict S
  have hμSuniv : μS Set.univ = μ S := by simp [μS]
  have hfiniteS : μS Set.univ < ⊤ := by rw [hμSuniv]; exact hSfinite
  have hSreal : (μ S).toReal ≤ δ := by
    rw [← ENNReal.toReal_ofReal hδ.le]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hSμ
  have htailInt : Integrable (tail N) μ := by
    apply hg.mono' (htailMeas N)
    filter_upwards [] with x
    have hmax : 0 ≤ tail N x := le_max_right _ _
    rw [Real.norm_eq_abs, abs_of_nonneg hmax]
    change max (g x - (N : ℝ)) 0 ≤ g x
    exact max_le (sub_le_self _ (Nat.cast_nonneg N)) (hgn x)
  have htailIntS : Integrable (tail N) μS := htailInt.restrict
  have hgS : Integrable g μS := hg.restrict
  have hconst : Integrable (fun _ : α => (N : ℝ)) μS :=
    (integrable_const_iff).2 (Or.inr ⟨hfiniteS⟩)
  have hpoint (x : α) : g x ≤ (N : ℝ) + tail N x := by
    dsimp [tail]
    by_cases hx : g x ≤ N
    · simp [hx]
    · have hx' : (N : ℝ) ≤ g x := le_of_not_ge hx
      simp only [max_eq_left (show g x - (N : ℝ) ≥ 0 by linarith)]
      linarith
  have hmono := integral_mono_ae hgS (hconst.add htailIntS)
    (Eventually.of_forall hpoint)
  have htailMeasure : ∫ x, tail N x ∂μS ≤ ∫ x, tail N x ∂μ :=
    integral_mono_measure Measure.restrict_le_self
      (Eventually.of_forall fun x => le_max_right _ _) htailInt
  have hconstInt : ∫ x, (N : ℝ) ∂μS = (N : ℝ) * (μ S).toReal := by
    rw [integral_const, smul_eq_mul]
    have hrealUniv : μS.real Set.univ = (μS Set.univ).toReal := rfl
    rw [hrealUniv, hμSuniv]
    ring
  calc
    ∫ x in S, g x ∂μ = ∫ x, g x ∂μS := rfl
    _ ≤ ∫ x, ((N : ℝ) + tail N x) ∂μS := hmono
    _ = (N : ℝ) * (μ S).toReal + ∫ x, tail N x ∂μS := by
      rw [integral_add hconst htailIntS, hconstInt]
    _ ≤ (N : ℝ) * δ + ∫ x, tail N x ∂μ := by
      exact add_le_add (mul_le_mul_of_nonneg_left hSreal (Nat.cast_nonneg N)) htailMeasure
    _ ≤ ε / 2 + ∫ x, tail N x ∂μ := add_le_add hNdelta le_rfl
    _ ≤ ε := le_of_lt (by linarith [hN])

private theorem rn68_second_exists_uniform_integral_bound_norm_sum
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {n : ℕ} (p : PParabolic.Exponent)
    (f g : α → PParabolic.HilbertVec n) (hseq : ℕ → α → PParabolic.HilbertVec n)
    (hf : MemLp f p.q μ) (hg : MemLp g p.q μ)
    (hseqLp : ∀ m, MemLp (hseq m) p.q μ)
    (hseqBound : ∃ B : ℝ, 0 ≤ B ∧ ∀ m,
      eLpNorm (hseq m) p.q μ ≤ ENNReal.ofReal B) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ m,
      ∫ x, (‖f x‖ + ‖g x‖ + ‖hseq m x‖) ^ p.val ∂μ ≤ M := by
  classical
  obtain ⟨B, hB0, hB⟩ := hseqBound
  let C : ℝ≥0∞ := eLpNorm f p.q μ + eLpNorm g p.q μ + ENNReal.ofReal B
  have hCtop : C ≠ ⊤ := by
    simp [C, hf.eLpNorm_ne_top, hg.eLpNorm_ne_top]
  have hpq0 : p.q ≠ 0 := by
    rw [PParabolic.Exponent.q]
    exact ENNReal.ofReal_ne_zero_iff.mpr p.pos
  have hpqTop : p.q ≠ ⊤ := by
    rw [PParabolic.Exponent.q]
    exact ENNReal.ofReal_ne_top
  let s (m : ℕ) : α → ℝ := fun x => ‖f x‖ + ‖g x‖ + ‖hseq m x‖
  have hsMem (m : ℕ) : MemLp (s m) p.q μ := by
    change MemLp ((fun x => ‖f x‖) + (fun x => ‖g x‖) +
      (fun x => ‖hseq m x‖)) p.q μ
    exact (hf.norm.add hg.norm).add (hseqLp m).norm
  have hsBound (m : ℕ) : eLpNorm (s m) p.q μ ≤ C := by
    change eLpNorm ((fun x => ‖f x‖) + (fun x => ‖g x‖) +
      (fun x => ‖hseq m x‖)) p.q μ ≤ C
    calc
      _ ≤ eLpNorm ((fun x => ‖f x‖) + (fun x => ‖g x‖)) p.q μ +
          eLpNorm (fun x => ‖hseq m x‖) p.q μ :=
        eLpNorm_add_le p.q_one_lt.le
      _ ≤ eLpNorm (fun x => ‖f x‖) p.q μ + eLpNorm (fun x => ‖g x‖) p.q μ +
          eLpNorm (fun x => ‖hseq m x‖) p.q μ := by
        exact add_le_add (eLpNorm_add_le p.q_one_lt.le) le_rfl
      _ ≤ C := by
        rw [eLpNorm_norm f hf.aestronglyMeasurable, eLpNorm_norm g hg.aestronglyMeasurable,
          eLpNorm_norm (hseq m) (hseqLp m).aestronglyMeasurable]
        simpa [C, add_assoc, add_comm, add_left_comm] using
          (add_le_add_left (hB m)
            (eLpNorm f p.q μ + eLpNorm g p.q μ))
  let M : ℝ := (C ^ p.val).toReal
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  have hCpowTop : C ^ p.val < ⊤ := ENNReal.rpow_lt_top_of_nonneg
    (le_of_lt p.pos) hCtop
  refine ⟨M, hM0, ?_⟩
  intro m
  have hsInt : Integrable (fun x => ‖s m x‖ ^ p.val) μ := by
    have h := (hsMem m).integrable_norm_rpow hpq0 hpqTop
    simpa only [p.q_toReal] using h
  have hmoment : ENNReal.ofReal (∫ x, s m x ^ p.val ∂μ) =
      (eLpNorm (s m) p.q μ) ^ p.val := by
    calc
      ENNReal.ofReal (∫ x, s m x ^ p.val ∂μ) =
          ENNReal.ofReal (∫ x, ‖s m x‖ ^ p.val ∂μ) := by
        congr 1
        apply integral_congr_ae
        filter_upwards [] with x
        rw [Real.norm_of_nonneg (by positivity : 0 ≤ s m x)]
      _ = ∫⁻ x, ‖s m x‖ₑ ^ p.val ∂μ :=
        (PParabolic.FunctionSpaces.Internal.lintegral_gradient_rpow_eq_ofReal_integral μ (s m) p.val
          (le_of_lt p.pos) hsInt).symm
      _ = (eLpNorm' (s m) p.val μ) ^ p.val :=
        lintegral_rpow_enorm_eq_rpow_eLpNorm' p.pos
      _ = (eLpNorm (s m) p.q μ) ^ p.val := by
        rw [← p.q_toReal, ← eLpNorm_eq_eLpNorm' hpq0 hpqTop (hsMem m).aestronglyMeasurable]
  have hpowBound : (eLpNorm (s m) p.q μ) ^ p.val ≤ C ^ p.val :=
    ENNReal.rpow_le_rpow (hsBound m) (le_of_lt p.pos)
  have hrealBound : (∫ x, s m x ^ p.val ∂μ) ≤ M := by
    have hle := ENNReal.toReal_mono hCpowTop.ne (hmoment.le.trans hpowBound)
    rw [ENNReal.toReal_ofReal] at hle
    · exact hle
    · apply integral_nonneg
      intro x
      exact Real.rpow_nonneg (by positivity) _
  simpa [s, M] using hrealBound

theorem _root_.PParabolic.Regularity.Internal.Resolutivity.second_ui_source_exports
    {n : ℕ} (p : PParabolic.Exponent) (hn : 1 ≤ n)
    (Q : Set (PParabolic.Space n × ℝ)) (hQ : MeasurableSet Q)
    [IsFiniteMeasure (volume.restrict Q)]
    (a : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (aj : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (ξ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (ha : MemLp a p.q (volume.restrict Q))
    (hξ : MemLp ξ p.q (volume.restrict Q))
    (haj : ∀ j, MemLp (aj j) p.q (volume.restrict Q))
    (hajBound : ∃ B : ℝ, 0 ≤ B ∧ ∀ j,
      eLpNorm (aj j) p.q (volume.restrict Q) ≤ ENNReal.ofReal B)
    (hajae : ∀ᵐ z ∂(volume.restrict Q),
      Tendsto (fun j => aj j z) atTop (𝓝 (a z))) :
    (p.val ≤ 2 → ∀ j z,
      ‖PParabolic.Regularity.Internal.Resolutivity.secondFluxError p a (aj j) ξ z‖ ^ p.conjugate ≤
        ((2 : ℝ) ^ (3 - p.val)) ^ p.conjugate * ‖ξ z‖ ^ p.val) ∧
    (2 < p.val → ∀ j S, MeasurableSet S → S ⊆ Q →
      ∫ z, ‖PParabolic.Regularity.Internal.Resolutivity.secondFluxError p a (aj j) ξ z‖ ^ p.conjugate
          ∂((volume.restrict Q).restrict S) ≤
        (2 * (p.val - 1)) ^ p.conjugate *
          (∫ z, ‖ξ z‖ ^ p.val ∂((volume.restrict Q).restrict S)) ^
            (1 / (p.val - 1)) *
          (∫ z, (‖aj j z‖ + ‖a z‖ + ‖ξ z‖) ^ p.val
            ∂((volume.restrict Q).restrict S)) ^ ((p.val - 2) / (p.val - 1))) ∧
    (p.val ≤ 2 → Integrable
      (fun z => ((2 : ℝ) ^ (3 - p.val)) ^ p.conjugate * ‖ξ z‖ ^ p.val)
      (volume.restrict Q)) ∧
    (2 < p.val →
      (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ S, MeasurableSet S →
        (volume.restrict Q) S ≤ ENNReal.ofReal δ →
        ∫ z in S, ‖ξ z‖ ^ p.val ∂(volume.restrict Q) ≤ ε) ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ j S, MeasurableSet S → S ⊆ Q →
        (∫ z, (‖aj j z‖ + ‖a z‖ + ‖ξ z‖) ^ p.val
          ∂((volume.restrict Q).restrict S)) ^ ((p.val - 2) / (p.val - 1)) ≤ M) ∧
    UniformIntegrable
      (fun j z => ‖PParabolic.Regularity.Internal.Resolutivity.secondFluxError p a (aj j) ξ z‖ ^ p.conjugate)
      1 (volume.restrict Q) ∧
    (∀ j, MemLp (fun z => PParabolic.Regularity.Internal.Resolutivity.secondFluxError p a (aj j) ξ z)
      (ENNReal.ofReal p.conjugate) (volume.restrict Q)) ∧
    (∀ᵐ z ∂(volume.restrict Q),
      Tendsto (fun j => PParabolic.Regularity.Internal.Resolutivity.secondFluxError p a (aj j) ξ z) atTop (𝓝 0)) ∧
    (∀ j z, PParabolic.Regularity.Internal.Resolutivity.secondFluxError p a (aj j) ξ z =
      (PParabolic.Equation.pFlux p (aj j z + ξ z) - PParabolic.Equation.pFlux p (a z + ξ z)) -
        (PParabolic.Equation.pFlux p (aj j z) - PParabolic.Equation.pFlux p (a z))) ∧
    ((∀ᵐ z ∂(volume.restrict Q),
        Tendsto (fun j => PParabolic.Equation.pFlux p (aj j z + ξ z) - PParabolic.Equation.pFlux p (a z + ξ z))
          atTop (𝓝 0)) ∧
      (∀ᵐ z ∂(volume.restrict Q),
        Tendsto (fun j => PParabolic.Equation.pFlux p (aj j z) - PParabolic.Equation.pFlux p (a z)) atTop (𝓝 0)) ∧
      (p.val = 2 → ∀ η j z, PParabolic.Regularity.Internal.Resolutivity.secondFluxError p a (aj j) η z = 0)) ∧
    Tendsto (fun j => eLpNorm
      (fun z => PParabolic.Regularity.Internal.Resolutivity.secondFluxError p a (aj j) ξ z)
      (ENNReal.ofReal p.conjugate) (volume.restrict Q)) atTop (𝓝 0) := by
  classical
  let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict Q
  have hbounds := fun j => PParabolic.Regularity.Internal.Resolutivity.second_set_flux_error_bounds p hn Q a (aj j) ξ
    ha (haj j) hξ
  have hξnorm : MemLp (fun z => ‖ξ z‖) p.q μ := by
    change MemLp (fun z => ‖ξ z‖) p.q (volume.restrict Q)
    exact hξ.norm
  have hpq0 : p.q ≠ 0 := by
    rw [PParabolic.Exponent.q]
    exact ENNReal.ofReal_ne_zero_iff.mpr p.pos
  have hpqTop : p.q ≠ ⊤ := by
    rw [PParabolic.Exponent.q]
    exact ENNReal.ofReal_ne_top
  have hξint : Integrable (fun z => ‖ξ z‖ ^ p.val) μ := by
    have h := hξnorm.integrable_norm_rpow hpq0 hpqTop
    simpa only [p.q_toReal, Real.norm_of_nonneg (norm_nonneg _)] using h
  have hsmall := Wiener.Resolutivity.rn68_second_exists_small_integral_of_integrable_nonneg hξint
    (fun z => Real.rpow_nonneg (norm_nonneg _) _)
  obtain ⟨M0, hM0, hsum⟩ := Wiener.Resolutivity.rn68_second_exists_uniform_integral_bound_norm_sum
    p a ξ aj ha hξ haj hajBound
  have hUI := PParabolic.Regularity.Internal.Resolutivity.second_absolute_continuity_uniform p hn Q hQ a ξ aj ha hξ haj hajBound
  have hV := PParabolic.Regularity.Internal.Resolutivity.second_vitali_limit p hn Q hQ a ξ aj ha hξ haj hajBound hajae
  have hbrackets :
      (∀ᵐ z ∂μ,
        Tendsto (fun j => PParabolic.Equation.pFlux p (aj j z + ξ z) - PParabolic.Equation.pFlux p (a z + ξ z))
          atTop (𝓝 0)) ∧
      (∀ᵐ z ∂μ,
        Tendsto (fun j => PParabolic.Equation.pFlux p (aj j z) - PParabolic.Equation.pFlux p (a z)) atTop (𝓝 0)) := by
    have hcont : Continuous (PParabolic.Equation.pFlux (n := n) p) := PParabolic.Equation.Internal.continuous_pFlux p
    constructor
    · filter_upwards [hajae] with z hz
      have hplus : Tendsto (fun j => PParabolic.Equation.pFlux p (aj j z + ξ z)) atTop
          (𝓝 (PParabolic.Equation.pFlux p (a z + ξ z))) :=
        hcont.continuousAt.tendsto.comp (hz.add tendsto_const_nhds)
      have hconst : Tendsto (fun _ : ℕ => PParabolic.Equation.pFlux p (a z + ξ z)) atTop
          (𝓝 (PParabolic.Equation.pFlux p (a z + ξ z))) := tendsto_const_nhds
      simpa using hplus.sub hconst
    · filter_upwards [hajae] with z hz
      have hbase : Tendsto (fun j => PParabolic.Equation.pFlux p (aj j z)) atTop
          (𝓝 (PParabolic.Equation.pFlux p (a z))) := hcont.continuousAt.tendsto.comp hz
      have hconst : Tendsto (fun _ : ℕ => PParabolic.Equation.pFlux p (a z)) atTop
          (𝓝 (PParabolic.Equation.pFlux p (a z))) := tendsto_const_nhds
      simpa using hbase.sub hconst
  refine ⟨?_, ?_, ?_, ?_, hUI, ?_, ?_, ?_, ?_, ?_⟩
  · intro hp j z
    exact (hbounds j).1 hp z
  · intro hp j S hS hSQ
    simpa [add_assoc, add_comm, add_left_comm] using
      (hbounds j).2 hp S hS hSQ
  · intro hp
    exact hξint.const_mul (((2 : ℝ) ^ (3 - p.val)) ^ p.conjugate)
  · intro hp
    have hpoweredBound : ∃ M : ℝ, 0 ≤ M ∧ ∀ j S, MeasurableSet S → S ⊆ Q →
        (∫ z, (‖aj j z‖ + ‖a z‖ + ‖ξ z‖) ^ p.val
          ∂((volume.restrict Q).restrict S)) ^ ((p.val - 2) / (p.val - 1)) ≤ M := by
      let β : ℝ := (p.val - 2) / (p.val - 1)
      refine ⟨(M0 + 1) ^ β, Real.rpow_nonneg (by positivity) _, ?_⟩
      intro j S hS hSQ
      have hmeasure : (volume.restrict Q).restrict S ≤ volume.restrict Q :=
        Measure.restrict_le_self
      have hInt : Integrable
          (fun z => (‖aj j z‖ + ‖a z‖ + ‖ξ z‖) ^ p.val) (volume.restrict Q) := by
        have hmem : MemLp
            (fun z => ‖a z‖ + ‖ξ z‖ + ‖aj j z‖) p.q (volume.restrict Q) := by
          exact (ha.norm.add hξ.norm).add (haj j).norm
        have h := hmem.integrable_norm_rpow hpq0 hpqTop
        have h' : Integrable
            (fun z => ‖‖a z‖ + ‖ξ z‖ + ‖aj j z‖‖ ^ p.val)
            (volume.restrict Q) := by
          simpa only [p.q_toReal] using h
        convert h' using 1
        ext z
        rw [Real.norm_of_nonneg (by positivity)]
        congr 1
        abel
      have hnonneg (z : PParabolic.Space n × ℝ) :
          0 ≤ (‖aj j z‖ + ‖a z‖ + ‖ξ z‖) ^ p.val :=
        Real.rpow_nonneg (by positivity) _
      have hsumSrc : ∫ z, (‖aj j z‖ + ‖a z‖ + ‖ξ z‖) ^ p.val
          ∂(volume.restrict Q) ≤ M0 := by
        have heq : (fun z => (‖aj j z‖ + ‖a z‖ + ‖ξ z‖) ^ p.val) =
            fun z => (‖a z‖ + ‖ξ z‖ + ‖aj j z‖) ^ p.val := by
          funext z
          congr 1
          abel
        rw [heq]
        exact hsum j
      have hraw : ∫ z, (‖aj j z‖ + ‖a z‖ + ‖ξ z‖) ^ p.val
          ∂((volume.restrict Q).restrict S) ≤ M0 := by
        calc
          _ ≤ ∫ z, (‖aj j z‖ + ‖a z‖ + ‖ξ z‖) ^ p.val
              ∂(volume.restrict Q) :=
            integral_mono_measure hmeasure (Eventually.of_forall hnonneg) hInt
          _ ≤ M0 := hsumSrc
      have hraw0 : 0 ≤ ∫ z, (‖aj j z‖ + ‖a z‖ + ‖ξ z‖) ^ p.val
          ∂((volume.restrict Q).restrict S) :=
        integral_nonneg (fun z => hnonneg z)
      have hβ : 0 ≤ β := by
        dsimp [β]
        have hnum : 0 < p.val - 2 := by linarith
        have hden : 0 < p.val - 1 := by linarith [p.one_lt]
        exact div_nonneg hnum.le hden.le
      exact Real.rpow_le_rpow hraw0 (hraw.trans (by linarith)) hβ
    refine ⟨?_, hpoweredBound⟩
    intro ε hε
    exact hsmall ε hε
  · exact hV.2.1
  · exact hV.1
  · intro j z
    exact hV.2.2.1 j z
  · refine ⟨hbrackets.1, hbrackets.2, ?_⟩
    intro hp2 η j z
    simp [PParabolic.Regularity.Internal.Resolutivity.secondFluxError, PParabolic.Equation.Internal.pFlux_eq_self_of_two p hp2]
  · exact hV.2.2.2.2

end Wiener.Resolutivity
