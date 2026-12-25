/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Continuity.Argument.SecondSetBound
public import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.Moments
import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Function.UniformIntegrable
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity


/-! Uniform integrability of the second fixed-gradient flux error. -/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace Wiener.Resolutivity

private theorem exists_small_integral_of_integrable_nonneg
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

private theorem exists_uniform_integral_bound_norm_sum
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

private theorem second_flux_error_power_memLp_one
    {n : ℕ} (p : PParabolic.Exponent) (Q : Set (PParabolic.Space n × ℝ))
    (a aj ξ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (ha : MemLp a p.q (volume.restrict Q))
    (haj : MemLp aj p.q (volume.restrict Q))
    (hξ : MemLp ξ p.q (volume.restrict Q)) :
    MemLp (fun z => ‖PParabolic.Regularity.Internal.Resolutivity.secondFluxError p a aj ξ z‖ ^ p.conjugate)
      1 (volume.restrict Q) := by
  have hp' : 0 < p.conjugate := div_pos p.pos (sub_pos.mpr p.one_lt)
  have herr : MemLp (PParabolic.Regularity.Internal.Resolutivity.secondFluxError p a aj ξ) (ENNReal.ofReal p.conjugate)
      (volume.restrict Q) := by
    have h1 := PParabolic.Equation.Internal.memLp_pFlux p (haj.add hξ)
    have h2 := PParabolic.Equation.Internal.memLp_pFlux p haj
    have h3 := PParabolic.Equation.Internal.memLp_pFlux p (ha.add hξ)
    have h4 := PParabolic.Equation.Internal.memLp_pFlux p ha
    have h12 : MemLp (fun z => PParabolic.Equation.pFlux p (aj z + ξ z) - PParabolic.Equation.pFlux p (aj z))
        (ENNReal.ofReal p.conjugate) (volume.restrict Q) := h1.sub h2
    have h34 : MemLp (fun z => PParabolic.Equation.pFlux p (a z + ξ z) - PParabolic.Equation.pFlux p (a z))
        (ENNReal.ofReal p.conjugate) (volume.restrict Q) := h3.sub h4
    change MemLp (fun z => (PParabolic.Equation.pFlux p (aj z + ξ z) - PParabolic.Equation.pFlux p (aj z)) -
      (PParabolic.Equation.pFlux p (a z + ξ z) - PParabolic.Equation.pFlux p (a z)))
      (ENNReal.ofReal p.conjugate) (volume.restrict Q)
    exact h12.sub h34
  have hh := herr.norm_rpow_div (q := ENNReal.ofReal p.conjugate)
    (Or.inl (ENNReal.ofReal_pos.mpr hp').ne') ENNReal.ofReal_ne_top
  have he : ENNReal.ofReal p.conjugate / ENNReal.ofReal p.conjugate = 1 := by
    rw [← ENNReal.ofReal_div_of_pos hp']
    simp [hp'.ne']
  rw [he] at hh
  simpa only [ENNReal.toReal_ofReal hp'.le] using hh

private theorem second_gradient_power_integrable
    {n : ℕ} (p : PParabolic.Exponent) (Q : Set (PParabolic.Space n × ℝ))
    (ξ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hξ : MemLp ξ p.q (volume.restrict Q)) :
    Integrable (fun z => ‖ξ z‖ ^ p.val) (volume.restrict Q) := by
  have hpq0 : p.q ≠ 0 := by
    rw [PParabolic.Exponent.q]
    exact ENNReal.ofReal_ne_zero_iff.mpr p.pos
  have hpqTop : p.q ≠ ⊤ := by
    rw [PParabolic.Exponent.q]
    exact ENNReal.ofReal_ne_top
  have hh := hξ.integrable_norm_rpow hpq0 hpqTop
  simpa only [p.q_toReal] using hh

theorem _root_.PParabolic.Regularity.Internal.Resolutivity.second_absolute_continuity_uniform
    {n : ℕ} (p : PParabolic.Exponent) (hn : 1 ≤ n) (Q : Set (PParabolic.Space n × ℝ))
    (hQ : MeasurableSet Q) (a ξ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (aj : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (ha : MemLp a p.q (volume.restrict Q))
    (hξ : MemLp ξ p.q (volume.restrict Q))
    (haj : ∀ m, MemLp (aj m) p.q (volume.restrict Q))
    (hajBound : ∃ B : ℝ, 0 ≤ B ∧ ∀ m,
      eLpNorm (aj m) p.q (volume.restrict Q) ≤ ENNReal.ofReal B) :
    UniformIntegrable
      (fun m z => ‖PParabolic.Regularity.Internal.Resolutivity.secondFluxError p a (aj m) ξ z‖ ^ p.conjugate)
      1 (volume.restrict Q) := by
  classical
  let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict Q
  let G : PParabolic.Space n × ℝ → ℝ := fun z => ‖ξ z‖ ^ p.val
  let F : ℕ → PParabolic.Space n × ℝ → ℝ := fun m z =>
    ‖PParabolic.Regularity.Internal.Resolutivity.secondFluxError p a (aj m) ξ z‖ ^ p.conjugate
  have hG : Integrable G μ := by
    exact Wiener.Resolutivity.second_gradient_power_integrable p Q ξ hξ
  have hGnonneg : ∀ z, 0 ≤ G z := by
    intro z
    exact Real.rpow_nonneg (norm_nonneg _) _
  have hFmem (m : ℕ) : MemLp (F m) 1 μ := by
    change MemLp (fun z => ‖PParabolic.Regularity.Internal.Resolutivity.secondFluxError p a (aj m) ξ z‖ ^ p.conjugate) 1 μ
    exact Wiener.Resolutivity.second_flux_error_power_memLp_one p Q a (aj m) ξ ha (haj m) hξ
  have hFint (m : ℕ) : Integrable (F m) μ :=
    memLp_one_iff_integrable.mp (hFmem m)
  have hpq0 : p.q ≠ 0 := by
    rw [PParabolic.Exponent.q]
    exact ENNReal.ofReal_ne_zero_iff.mpr p.pos
  have hpqTop : p.q ≠ ⊤ := by
    rw [PParabolic.Exponent.q]
    exact ENNReal.ofReal_ne_top
  have hsumBound : ∃ M : ℝ, 0 ≤ M ∧ ∀ m,
      ∫ z, (‖a z‖ + ‖aj m z‖ + ‖ξ z‖) ^ p.val ∂μ ≤ M := by
    obtain ⟨M, hM, hsum⟩ :=
      Wiener.Resolutivity.exists_uniform_integral_bound_norm_sum p a ξ aj ha hξ haj hajBound
    refine ⟨M, hM, ?_⟩
    intro m
    calc
      ∫ z, (‖a z‖ + ‖aj m z‖ + ‖ξ z‖) ^ p.val ∂μ =
          ∫ z, (‖a z‖ + ‖ξ z‖ + ‖aj m z‖) ^ p.val ∂μ := by
            congr 1
            funext z
            congr 1
            ring
      _ ≤ M := hsum m
  have hsecondBounds (m : ℕ) :=
    PParabolic.Regularity.Internal.Resolutivity.second_set_flux_error_bounds p hn Q a (aj m) ξ ha (haj m) hξ
  have hFae (m : ℕ) : AEStronglyMeasurable (F m) μ := (hFmem m).aestronglyMeasurable
  have hsmall : UnifIntegrable F 1 μ := by
    apply unifIntegrable_iff'.2
    intro εₑ hεₑ
    by_cases htop : εₑ = ∞
    · exact ⟨1, zero_lt_one, fun _ _ _ _ => htop ▸ le_top⟩
    let ε := εₑ.toReal
    have hε : 0 < ε := ENNReal.toReal_pos hεₑ.ne' htop
    by_cases hp : p.val ≤ 2
    · let c : ℝ := ((2 : ℝ) ^ (3 - p.val)) ^ p.conjugate
      have hc : 0 < c := by
        dsimp [c]
        positivity
      let τ : ℝ := ε / (c + 1)
      have hτ : 0 < τ := by
        dsimp [τ]
        exact div_pos hε (by linarith)
      obtain ⟨δ, hδ, hGsmall⟩ :=
        Wiener.Resolutivity.exists_small_integral_of_integrable_nonneg hG hGnonneg
          τ hτ
      refine ⟨ENNReal.ofReal δ, ENNReal.ofReal_pos.mpr hδ, ?_⟩
      intro m S hS hSμ
      let S' : Set (PParabolic.Space n × ℝ) := S ∩ Q
      have hS'meas : MeasurableSet S' := hS.inter hQ
      have hS'sub : S' ⊆ Q := by
        intro z hz
        exact hz.2
      have hS'μ : μ S' ≤ ENNReal.ofReal δ := by
        apply le_trans (measure_mono (by
          intro z hz
          exact hz.1))
        exact hSμ
      have hrestrict : μ.restrict S = μ.restrict S' := by
        dsimp [μ, S']
        rw [Measure.restrict_restrict hS, Measure.restrict_restrict hS'meas]
        congr 1
        ext z
        simp [S']
      have hFintS : Integrable (F m) (μ.restrict S') := (hFint m).restrict
      have hGintS : Integrable G (μ.restrict S') := hG.restrict
      have hpoint : ∀ z, F m z ≤ c * G z := by
        intro z
        simpa [F, G, c] using (hsecondBounds m).1 hp z
      have hmono : F m ≤ᵐ[μ.restrict S'] fun z => c * G z :=
        Filter.Eventually.of_forall hpoint
      have hrightInt : Integrable (fun z => c * G z) (μ.restrict S') :=
        hGintS.const_mul c
      have hint := integral_mono_ae hFintS hrightInt hmono
      have hsmallG := hGsmall S' hS'meas hS'μ
      have hreal : ∫ z, F m z ∂(μ.restrict S') ≤ ε := by
        calc
          _ ≤ c * ∫ z, G z ∂(μ.restrict S') := by
            calc
              _ ≤ ∫ z, c * G z ∂(μ.restrict S') := hint
              _ = c * ∫ z, G z ∂(μ.restrict S') := integral_const_mul c G
          _ ≤ ε := by
            calc
              c * ∫ z, G z ∂(μ.restrict S') ≤ c * τ :=
                mul_le_mul_of_nonneg_left hsmallG hc.le
              _ = c * (ε / (c + 1)) := by simp [τ]
              _ ≤ ε := by
                have hratio : c ≤ c + 1 := by linarith
                have hsmallε : 0 ≤ ε / (c + 1) := by positivity
                calc
                  c * (ε / (c + 1)) ≤ (c + 1) * (ε / (c + 1)) :=
                    mul_le_mul_of_nonneg_right hratio hsmallε
                  _ = ε := by field_simp [ne_of_gt (by linarith : 0 < c + 1)]
      have hnorm : eLpNorm (F m) 1 (μ.restrict S) =
          ENNReal.ofReal (∫ z, F m z ∂(μ.restrict S')) := by
        rw [hrestrict, eLpNorm_one_eq_lintegral_eNorm hFintS.aestronglyMeasurable,
          ← ofReal_integral_norm_eq_lintegral_enorm hFintS]
        congr 1
        apply integral_congr_ae
        filter_upwards [] with z
        rw [Real.norm_of_nonneg]
        exact Real.rpow_nonneg (norm_nonneg _) _
      rw [hnorm]
      simpa only [ε, ENNReal.ofReal_toReal htop] using ENNReal.ofReal_le_ofReal hreal
    · have hp' : 2 < p.val := lt_of_not_ge hp
      obtain ⟨M, hM, hsum⟩ := hsumBound
      let c : ℝ := (2 * (p.val - 1)) ^ p.conjugate
      let α : ℝ := 1 / (p.val - 1)
      let β : ℝ := (p.val - 2) / (p.val - 1)
      let K : ℝ := c * (M + 1) ^ β
      have hc : 0 < c := by
        dsimp [c]
        have hbase : 0 < 2 * (p.val - 1) := by linarith [p.one_lt]
        exact Real.rpow_pos_of_pos hbase _
      have hα : 0 < α := by
        dsimp [α]
        exact div_pos one_pos (sub_pos.mpr p.one_lt)
      have hβ : 0 < β := by
        dsimp [β]
        exact div_pos (by linarith [hp']) (by linarith [p.one_lt])
      have hK : 0 < K := by
        dsimp [K]
        have hM1 : 0 < M + 1 := by linarith
        exact mul_pos hc (Real.rpow_pos_of_pos hM1 _)
      let τ : ℝ := (ε / (K + 1)) ^ α⁻¹
      have hτ : 0 < τ := by
        dsimp [τ]
        exact Real.rpow_pos_of_pos (div_pos hε (by linarith)) _
      have hτpow : τ ^ α = ε / (K + 1) := by
        dsimp [τ]
        rw [← Real.rpow_mul (div_pos hε (by linarith)).le,
          inv_mul_cancel₀ hα.ne', Real.rpow_one]
      obtain ⟨δ, hδ, hGsmall⟩ :=
        Wiener.Resolutivity.exists_small_integral_of_integrable_nonneg hG hGnonneg τ hτ
      refine ⟨ENNReal.ofReal δ, ENNReal.ofReal_pos.mpr hδ, ?_⟩
      intro m S hS hSμ
      let S' : Set (PParabolic.Space n × ℝ) := S ∩ Q
      have hS'meas : MeasurableSet S' := hS.inter hQ
      have hS'sub : S' ⊆ Q := by
        intro z hz
        exact hz.2
      have hS'μ : μ S' ≤ ENNReal.ofReal δ := by
        apply le_trans (measure_mono (by
          intro z hz
          exact hz.1))
        exact hSμ
      have hrestrict : μ.restrict S = μ.restrict S' := by
        dsimp [μ, S']
        rw [Measure.restrict_restrict hS, Measure.restrict_restrict hS'meas]
        congr 1
        ext z
        simp [S']
      have hFintS : Integrable (F m) (μ.restrict S') := (hFint m).restrict
      have hGintS : Integrable G (μ.restrict S') := hG.restrict
      have hsmallG := hGsmall S' hS'meas hS'μ
      let d : PParabolic.Space n × ℝ → ℝ := fun z => ‖ξ z‖
      let V : PParabolic.Space n × ℝ → ℝ := fun z => ‖a z‖ + ‖aj m z‖ + ‖ξ z‖
      have hset : ∫ z, F m z ∂(μ.restrict S') ≤
          c * (∫ z, d z ^ p.val ∂(μ.restrict S')) ^ α *
            (∫ z, V z ^ p.val ∂(μ.restrict S')) ^ β := by
        simpa [F, d, V, μ, α, β, c] using
          (hsecondBounds m).2 hp' S' hS'meas hS'sub
      have hdEq : (fun z => d z ^ p.val) = G := by
        funext z
        rfl
      have hVnonneg : ∀ z, 0 ≤ V z := by
        intro z
        dsimp [V]
        positivity
      have hVint : Integrable (fun z => V z ^ p.val) μ := by
        have hv : Integrable
            (fun z => (‖a z‖ + ‖aj m z‖ + ‖ξ z‖) ^ p.val)
            (volume.restrict Q) := by
          have hh := ((ha.norm.add (haj m).norm).add hξ.norm).integrable_norm_rpow
            hpq0 hpqTop
          have hh' : Integrable
              (fun z => |‖a z‖ + ‖aj m z‖ + ‖ξ z‖| ^ p.val)
              (volume.restrict Q) := by
            simpa only [p.q_toReal, Real.norm_eq_abs, Pi.add_apply] using hh
          apply hh'.congr
          filter_upwards [] with z
          rw [abs_of_nonneg]
          positivity
        simpa [V, μ] using hv
      have hVintS : Integrable (fun z => V z ^ p.val) (μ.restrict S') := hVint.restrict
      have hVglobal : ∫ z, V z ^ p.val ∂(μ.restrict S') ≤ M := by
        calc
          _ ≤ ∫ z, V z ^ p.val ∂μ :=
            integral_mono_measure Measure.restrict_le_self
              (Filter.Eventually.of_forall fun z => Real.rpow_nonneg (by positivity) _)
              hVint
          _ ≤ M := by simpa [V] using hsum m
      have hA0 : 0 ≤ ∫ z, G z ∂(μ.restrict S') := integral_nonneg (fun z => hGnonneg z)
      have hB0 : 0 ≤ ∫ z, V z ^ p.val ∂(μ.restrict S') :=
        integral_nonneg (fun z => Real.rpow_nonneg (by positivity) _)
      have hA : ∫ z, d z ^ p.val ∂(μ.restrict S') ≤ τ := by
        simpa [hdEq] using hsmallG
      have hApow : (∫ z, d z ^ p.val ∂(μ.restrict S')) ^ α ≤ τ ^ α :=
        Real.rpow_le_rpow hA0 hA hα.le
      have hBpow : (∫ z, V z ^ p.val ∂(μ.restrict S')) ^ β ≤ (M + 1) ^ β :=
        Real.rpow_le_rpow hB0 (hVglobal.trans (by linarith)) hβ.le
      have hreal : ∫ z, F m z ∂(μ.restrict S') ≤ ε := by
        calc
          _ ≤ c * (∫ z, d z ^ p.val ∂(μ.restrict S')) ^ α *
              (∫ z, V z ^ p.val ∂(μ.restrict S')) ^ β := hset
          _ ≤ c * τ ^ α * (M + 1) ^ β := by
            calc
              c * (∫ z, d z ^ p.val ∂(μ.restrict S')) ^ α *
                  (∫ z, V z ^ p.val ∂(μ.restrict S')) ^ β
                ≤ c * τ ^ α * (∫ z, V z ^ p.val ∂(μ.restrict S')) ^ β :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hApow hc.le)
                    (Real.rpow_nonneg hB0 _)
              _ ≤ c * τ ^ α * (M + 1) ^ β :=
                mul_le_mul_of_nonneg_left hBpow
                    (mul_nonneg hc.le (Real.rpow_nonneg hτ.le _))
          _ = c * (ε / (K + 1)) * (M + 1) ^ β := by rw [hτpow]
          _ ≤ ε := by
            have hM1 : 0 ≤ (M + 1) ^ β := Real.rpow_nonneg (by linarith) _
            have hratio : c * (M + 1) ^ β / (K + 1) ≤ 1 := by
              rw [show c * (M + 1) ^ β = K from rfl]
              exact (div_le_iff₀ (by linarith [hK])).2 (by linarith [hK])
            have hden : K + 1 ≠ 0 := ne_of_gt (by linarith [hK])
            calc
              c * (ε / (K + 1)) * (M + 1) ^ β =
                  ε * (c * (M + 1) ^ β / (K + 1)) := by
                    field_simp [hden]
              _ ≤ ε := by
                simpa only [mul_one] using mul_le_mul_of_nonneg_left hratio hε.le
      have hnorm : eLpNorm (F m) 1 (μ.restrict S) =
          ENNReal.ofReal (∫ z, F m z ∂(μ.restrict S')) := by
        rw [hrestrict, eLpNorm_one_eq_lintegral_eNorm hFintS.aestronglyMeasurable,
          ← ofReal_integral_norm_eq_lintegral_enorm hFintS]
        congr 1
        apply integral_congr_ae
        filter_upwards [] with z
        rw [Real.norm_of_nonneg]
        exact Real.rpow_nonneg (norm_nonneg _) _
      rw [hnorm]
      simpa only [ε, ENNReal.ofReal_toReal htop] using ENNReal.ofReal_le_ofReal hreal
  have hGlobalBound : ∃ C : ℝ, 0 ≤ C ∧ ∀ m,
      eLpNorm (F m) 1 μ ≤ ENNReal.ofReal C := by
    by_cases hp : p.val ≤ 2
    · let c : ℝ := ((2 : ℝ) ^ (3 - p.val)) ^ p.conjugate
      have hc : 0 ≤ c := by dsimp [c]; positivity
      let C : ℝ := c * (∫ z, G z ∂μ)
      have hC : 0 ≤ C := by
        dsimp [C]
        exact mul_nonneg hc (integral_nonneg hGnonneg)
      refine ⟨C, hC, ?_⟩
      intro m
      have hpoint : ∀ z, F m z ≤ c * G z := by
        intro z
        simpa [F, G, c] using (hsecondBounds m).1 hp z
      have hmono : F m ≤ᵐ[μ] fun z => c * G z := Filter.Eventually.of_forall hpoint
      have hint := integral_mono_ae (hFint m) (hG.const_mul c) hmono
      have hreal : ∫ z, F m z ∂μ ≤ C := by
        calc
          _ ≤ ∫ z, c * G z ∂μ := hint
          _ = C := by simp [C, integral_const_mul]
      have hnorm : eLpNorm (F m) 1 μ = ENNReal.ofReal (∫ z, F m z ∂μ) := by
        rw [eLpNorm_one_eq_lintegral_eNorm (hFae m),
          ← ofReal_integral_norm_eq_lintegral_enorm (hFint m)]
        congr 1
        apply integral_congr_ae
        filter_upwards [] with z
        rw [Real.norm_of_nonneg]
        exact Real.rpow_nonneg (norm_nonneg _) _
      rw [hnorm]
      exact ENNReal.ofReal_le_ofReal hreal
    · have hp' : 2 < p.val := lt_of_not_ge hp
      obtain ⟨M, hM, hsum⟩ := hsumBound
      let α : ℝ := 1 / (p.val - 1)
      let β : ℝ := (p.val - 2) / (p.val - 1)
      let c : ℝ := (2 * (p.val - 1)) ^ p.conjugate
      let A : ℝ := ∫ z, G z ∂μ
      let Bm (m : ℕ) : ℝ := ∫ z, (‖a z‖ + ‖aj m z‖ + ‖ξ z‖) ^ p.val ∂μ
      let C : ℝ := c * A ^ α * (M + 1) ^ β
      have hA : 0 ≤ A := by dsimp [A]; exact integral_nonneg hGnonneg
      have hc : 0 ≤ c := by
        dsimp [c]
        exact (Real.rpow_pos_of_pos (by linarith [p.one_lt] : 0 < 2 * (p.val - 1)) _).le
      have hα : 0 < α := by dsimp [α]; exact div_pos one_pos (sub_pos.mpr p.one_lt)
      have hβ : 0 ≤ β := by
        dsimp [β]
        exact div_nonneg (by linarith [hp']) (by linarith [p.one_lt])
      have hC : 0 ≤ C := by
        dsimp [C]
        exact mul_nonneg (mul_nonneg hc (Real.rpow_nonneg hA _))
          (Real.rpow_nonneg (by linarith) _)
      refine ⟨C, hC, ?_⟩
      intro m
      have hset := (hsecondBounds m).2 hp' Q hQ (subset_rfl : Q ⊆ Q)
      have hrestrict : (volume.restrict Q).restrict Q = μ := by
        dsimp [μ]
        rw [Measure.restrict_restrict hQ]
        simp
      have hset' : ∫ z, F m z ∂μ ≤ c * A ^ α * Bm m ^ β := by
        change (∫ z, ‖PParabolic.Regularity.Internal.Resolutivity.secondFluxError p a (aj m) ξ z‖ ^ p.conjugate
            ∂((volume.restrict Q).restrict Q)) ≤
          c * (∫ z, ‖ξ z‖ ^ p.val ∂((volume.restrict Q).restrict Q)) ^ α *
            (∫ z, (‖a z‖ + ‖aj m z‖ + ‖ξ z‖) ^ p.val
              ∂((volume.restrict Q).restrict Q)) ^ β at hset
        rw [hrestrict] at hset
        exact hset
      have hBm : Bm m ≤ M := by simpa [Bm, μ] using hsum m
      have hBm0 : 0 ≤ Bm m := by
        dsimp [Bm]
        exact integral_nonneg (fun z => Real.rpow_nonneg (by positivity) _)
      have hBmPow : Bm m ^ β ≤ (M + 1) ^ β :=
        Real.rpow_le_rpow hBm0 (hBm.trans (by linarith)) hβ
      have hreal : ∫ z, F m z ∂μ ≤ C := by
        calc
          _ ≤ c * A ^ α * Bm m ^ β := hset'
          _ ≤ C := by
            dsimp [C]
            exact mul_le_mul_of_nonneg_left hBmPow
              (mul_nonneg hc (Real.rpow_nonneg hA _))
      have hnorm : eLpNorm (F m) 1 μ = ENNReal.ofReal (∫ z, F m z ∂μ) := by
        rw [eLpNorm_one_eq_lintegral_eNorm (hFae m),
          ← ofReal_integral_norm_eq_lintegral_enorm (hFint m)]
        congr 1
        apply integral_congr_ae
        filter_upwards [] with z
        rw [Real.norm_of_nonneg]
        exact Real.rpow_nonneg (norm_nonneg _) _
      rw [hnorm]
      exact ENNReal.ofReal_le_ofReal hreal
  change UniformIntegrable F 1 μ
  rcases hGlobalBound with ⟨C, hC, hBound⟩
  exact ⟨hsmall, (iSup_le hBound).trans_lt ENNReal.ofReal_lt_top⟩


end Wiener.Resolutivity
