/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Operator.FluxLpContinuity
import PParabolic.Equation.Operator.Flux.Singular
import PParabolic.Obstacle.Shifted.BackgroundFluxError
import PParabolic.Existence.Resolutivity.Flux.Segment
namespace Wiener
end Wiener


@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Wiener

/-- The zero-regularization shifted flux. -/
noncomputable def _root_.PParabolic.Obstacle.Internal.shiftedFluxLp {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {n : ℕ} (p : PParabolic.Exponent)
    (a z : Lp (PParabolic.HilbertVec n) p.q μ) : Lp (PParabolic.HilbertVec n) p.dual.q μ :=
  PParabolic.Equation.Internal.pFluxLp p (a + z) - PParabolic.Equation.Internal.pFluxLp p a

private theorem pFluxLp_sub_singular {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {n : ℕ} (p : PParabolic.Exponent) (hp : p.val ≤ 2)
    (u v : Lp (PParabolic.HilbertVec n) p.q μ) :
    ‖PParabolic.Equation.Internal.pFluxLp p u - PParabolic.Equation.Internal.pFluxLp p v‖ ≤
      (2 : ℝ) ^ (2 - p.val) * ‖u - v‖ ^ (p.val - 1) := by
  let E : Lp (PParabolic.HilbertVec n) p.dual.q μ := PParabolic.Equation.Internal.pFluxLp p u - PParabolic.Equation.Internal.pFluxLp p v
  let d : Lp (PParabolic.HilbertVec n) p.q μ := u - v
  let g : α → ℝ := fun x => ‖d x‖ ^ (p.val - 1)
  have hpoint : ∀ᵐ x ∂μ,
      ‖E x‖ ≤ (2 : ℝ) ^ (2 - p.val) * ‖g x‖ := by
    filter_upwards [PParabolic.Equation.Internal.coeFn_pFluxLp p u, PParabolic.Equation.Internal.coeFn_pFluxLp p v,
      Lp.coeFn_sub (PParabolic.Equation.Internal.pFluxLp p u) (PParabolic.Equation.Internal.pFluxLp p v), Lp.coeFn_sub u v]
      with x hu hv hEsub hd
    have h := PParabolic.Equation.Internal.pFlux_holder p hp (u x) (v x)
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
    (f := fun x => E x) (g := g) (c := (2 : ℝ) ^ (2 - p.val)) (Lp.memLp E).aestronglyMeasurable hpoint p.dual.q
  have hqpos : 0 < p.val - 1 := sub_pos.mpr p.one_lt
  have hexp : p.dual.q * ENNReal.ofReal (p.val - 1) = p.q := by
    rw [PParabolic.Exponent.dual_q, PParabolic.Exponent.q,
      ← ENNReal.ofReal_mul (le_of_lt (lt_trans zero_lt_one p.one_lt_conjugate))]
    congr 1
    dsimp [PParabolic.Exponent.conjugate]
    have hden : p.val - 1 ≠ 0 := ne_of_gt hqpos
    field_simp
  have hpow := eLpNorm_norm_rpow (p := p.dual.q) (μ := μ) d (Lp.memLp d).aestronglyMeasurable hqpos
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

/-- The (p>2) pointwise estimate obtained from the source segment formula. -/
private theorem pFlux_sub_endpoint_bound {n : ℕ} (p : PParabolic.Exponent) (hp : 2 < p.val)
    (x y : PParabolic.HilbertVec n) :
    ‖PParabolic.Equation.pFlux p x - PParabolic.Equation.pFlux p y‖ ≤
      (p.val - 1) * ‖x - y‖ * (‖x‖ + ‖y‖) ^ (p.val - 2) := by
  let d : PParabolic.HilbertVec n := x - y
  let z : ℝ → PParabolic.HilbertVec n := fun t => y + t • d
  have hseg := PParabolic.Existence.Internal.Resolutivity.pFlux_segment p (le_of_lt hp) y d
  rcases hseg with ⟨hzcont, _, _, _, _, hfund, _, hbound⟩
  have hepos : 0 < p.val - 2 := sub_pos.mpr hp
  have hpath : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖z t‖ ≤ ‖x‖ + ‖y‖ := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t ≤ 1 := ht.2
    have hrewrite : z t = (1 - t) • y + t • x := by
      dsimp [z, d]
      calc
        y + t • (x - y) = y + (t • x - t • y) := by rw [smul_sub]
        _ = (1 - t) • y + t • x := by module
    rw [hrewrite]
    calc
      ‖(1 - t) • y + t • x‖ ≤ ‖(1 - t) • y‖ + ‖t • x‖ := norm_add_le _ _
      _ = |1 - t| * ‖y‖ + |t| * ‖x‖ := by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ ‖y‖ + ‖x‖ := by rw [abs_of_nonneg (sub_nonneg.mpr ht1), abs_of_nonneg ht0]; nlinarith [norm_nonneg x, norm_nonneg y]
      _ = ‖x‖ + ‖y‖ := by ring
  have hpow : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖z t‖ ^ (p.val - 2) ≤ (‖x‖ + ‖y‖) ^ (p.val - 2) := by
    intro t ht
    exact Real.rpow_le_rpow (norm_nonneg _) (hpath t ht) hepos.le
  have hint : (∫ t : ℝ in 0..1, ‖z t‖ ^ (p.val - 2)) ≤
      (‖x‖ + ‖y‖) ^ (p.val - 2) := by
    calc
      _ ≤ ∫ t : ℝ in 0..1, (‖x‖ + ‖y‖) ^ (p.val - 2) :=
        intervalIntegral.integral_mono_on (by norm_num)
          (hzcont.intervalIntegrable (μ := volume) 0 1)
          (continuous_const.intervalIntegrable (μ := volume) 0 1) hpow
      _ = (‖x‖ + ‖y‖) ^ (p.val - 2) := by simp
  have hbound' : ‖PParabolic.Equation.pFlux p (y + d) - PParabolic.Equation.pFlux p y‖ ≤
      (p.val - 1) * ‖d‖ * (‖x‖ + ‖y‖) ^ (p.val - 2) := by
    calc
      _ ≤ (p.val - 1) * ‖d‖ * (∫ t : ℝ in 0..1, ‖z t‖ ^ (p.val - 2)) := hbound
      _ ≤ _ := mul_le_mul_of_nonneg_left hint
        (mul_nonneg (sub_nonneg.mpr (le_of_lt p.one_lt)) (norm_nonneg d))
  have hd : y + d = x := by dsimp [d]; abel
  rw [hd] at hbound'
  simpa only [d] using hbound'

private theorem pFluxLp_sub_degenerate {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {n : ℕ} (p : PParabolic.Exponent) (hp : 2 < p.val)
    (u v : Lp (PParabolic.HilbertVec n) p.q μ) :
    ‖PParabolic.Equation.Internal.pFluxLp p u - PParabolic.Equation.Internal.pFluxLp p v‖ ≤
      (p.val - 1) * ‖u - v‖ * (‖u‖ + ‖v‖) ^ (p.val - 2) := by
  let E : Lp (PParabolic.HilbertVec n) p.dual.q μ := PParabolic.Equation.Internal.pFluxLp p u - PParabolic.Equation.Internal.pFluxLp p v
  let d : Lp (PParabolic.HilbertVec n) p.q μ := u - v
  let S : α → ℝ := fun x => ‖u x‖ + ‖v x‖
  let e : ℝ := p.val - 2
  have hepos : 0 < e := by dsimp [e]; exact sub_pos.mpr hp
  have hSnon : ∀ x, 0 ≤ S x := by intro x; dsimp [S]; positivity
  have hS : MemLp S p.q μ := by
    dsimp [S]
    exact ((Lp.memLp u).norm.add (Lp.memLp v).norm)
  have hsval : 1 < p.val / e := by
    apply (lt_div_iff₀ hepos).2
    dsimp [e]
    nlinarith
  let s : PParabolic.Exponent := ⟨p.val / e, hsval⟩
  have hdiv : p.q / ENNReal.ofReal e = s.q := by
    dsimp [s, e, PParabolic.Exponent.q]
    rw [← ENNReal.ofReal_div_of_pos (sub_pos.mpr hp)]
  have hsExp : s.q * ENNReal.ofReal e = p.q := by
    dsimp [s, e, PParabolic.Exponent.q]
    rw [← ENNReal.ofReal_mul (div_nonneg p.pos.le (sub_nonneg.mpr hp.le))]
    congr 1
    field_simp [show p.val - 2 ≠ 0 by linarith]
  have htriple : ENNReal.HolderTriple p.q s.q p.dual.q := by
    refine ⟨?_⟩
    change (ENNReal.ofReal p.val)⁻¹ +
      (ENNReal.ofReal (p.val / e))⁻¹ = (ENNReal.ofReal p.conjugate)⁻¹
    rw [← ENNReal.ofReal_inv_of_pos p.pos,
      ← ENNReal.ofReal_inv_of_pos (lt_trans zero_lt_one hsval),
      ← ENNReal.ofReal_inv_of_pos (lt_trans zero_lt_one p.one_lt_conjugate)]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    dsimp [s, PParabolic.Exponent.conjugate, e]
    rw [inv_div, inv_div, ← one_div p.val]
    change 1 / p.val + (p.val - 2) / p.val = (p.val - 1) / p.val
    field_simp [ne_of_gt p.pos]
    ring
  have hSpow : MemLp (fun x => S x ^ e) s.q μ := by
    have hbase := hS.norm_rpow_div (q := ENNReal.ofReal e) (Or.inl p.q_ne_zero) ENNReal.ofReal_ne_top
    rw [hdiv, ENNReal.toReal_ofReal hepos.le] at hbase
    have hsm : AEStronglyMeasurable (fun x => S x ^ e) μ := by
      exact ((Real.continuous_rpow_const (le_of_lt hepos)).measurable.comp_aemeasurable
        hS.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    apply hbase.mono hsm
    filter_upwards with x
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hSnon x) e),
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg (S x)) e),
      Real.norm_of_nonneg (hSnon x)]
  have hpowEq : eLpNorm (fun x => S x ^ e) s.q μ = eLpNorm S p.q μ ^ e := by
    have hbase := eLpNorm_norm_rpow (p := s.q) (μ := μ) S hS.aestronglyMeasurable hepos
    have hae : (fun x => S x ^ e) =ᵐ[μ] fun x => ‖S x‖ ^ e := by
      filter_upwards with x
      rw [Real.norm_of_nonneg (hSnon x)]
    calc
      eLpNorm (fun x => S x ^ e) s.q μ = eLpNorm (fun x => ‖S x‖ ^ e) s.q μ :=
        eLpNorm_congr_ae hae
      _ = eLpNorm S (s.q * ENNReal.ofReal e) μ ^ e := hbase
      _ = eLpNorm S p.q μ ^ e := by rw [hsExp]
  have hUnorm : eLpNorm (fun x => ‖u x‖) p.q μ = ENNReal.ofReal ‖u‖ := by
    rw [eLpNorm_norm _ (Lp.memLp u).aestronglyMeasurable, Lp.norm_def u, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top u)]
  have hVnorm : eLpNorm (fun x => ‖v x‖) p.q μ = ENNReal.ofReal ‖v‖ := by
    rw [eLpNorm_norm _ (Lp.memLp v).aestronglyMeasurable, Lp.norm_def v, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top v)]
  have hsum := eLpNorm_add_le (μ := μ) (f := fun x => ‖u x‖) (g := fun x => ‖v x‖)
    (show 1 ≤ p.q from Fact.out)
  have hSbound : eLpNorm S p.q μ ≤ ENNReal.ofReal (‖u‖ + ‖v‖) := by
    change eLpNorm (fun x => ‖u x‖ + ‖v x‖) p.q μ ≤ _
    calc
      _ ≤ eLpNorm (fun x => ‖u x‖) p.q μ + eLpNorm (fun x => ‖v x‖) p.q μ := hsum
      _ = ENNReal.ofReal (‖u‖ + ‖v‖) := by
        rw [hUnorm, hVnorm, ← ENNReal.ofReal_add (norm_nonneg u) (norm_nonneg v)]
  have hSreal : (eLpNorm S p.q μ).toReal ≤ ‖u‖ + ‖v‖ := by
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hSbound
    simpa only [ENNReal.toReal_ofReal (add_nonneg (norm_nonneg u) (norm_nonneg v))] using hh
  have hpoint : ∀ᵐ x ∂μ,
      ‖E x‖ ≤ (p.val - 1) * (‖d x‖ * S x ^ e) := by
    filter_upwards [PParabolic.Equation.Internal.coeFn_pFluxLp p u, PParabolic.Equation.Internal.coeFn_pFluxLp p v,
      Lp.coeFn_sub (PParabolic.Equation.Internal.pFluxLp p u) (PParabolic.Equation.Internal.pFluxLp p v), Lp.coeFn_sub u v]
      with x hu hv hEsub hsub
    have h := pFlux_sub_endpoint_bound p hp (u x) (v x)
    have hE : E x = PParabolic.Equation.pFlux p (u x) - PParabolic.Equation.pFlux p (v x) := by
      dsimp [E]
      calc
        _ = (PParabolic.Equation.Internal.pFluxLp p u) x - (PParabolic.Equation.Internal.pFluxLp p v) x := hEsub
        _ = _ := by rw [hu, hv]
    have hsub' : d x = u x - v x := by
      simpa only [Pi.sub_apply] using hsub
    calc
      ‖E x‖ = ‖PParabolic.Equation.pFlux p (u x) - PParabolic.Equation.pFlux p (v x)‖ := congrArg norm hE
      _ ≤ (p.val - 1) * ‖u x - v x‖ * (‖u x‖ + ‖v x‖) ^ (p.val - 2) := h
      _ = (p.val - 1) * (‖d x‖ * S x ^ e) := by
        rw [hsub']
        dsimp [S, e]
        ring
  have hEprod := eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (f := fun x => E x) (g := fun x => ‖d x‖ * S x ^ e) (c := p.val - 1)
    (Lp.memLp E).aestronglyMeasurable (by
      filter_upwards [hpoint] with x hx
      have hnon : 0 ≤ ‖d x‖ * S x ^ e :=
        mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (hSnon x) _)
      simpa only [Real.norm_eq_abs, abs_of_nonneg hnon] using hx)
    p.dual.q
  have hHolder : eLpNorm (fun x => ‖d x‖ * S x ^ e) p.dual.q μ ≤
      eLpNorm d p.q μ * eLpNorm (fun x => S x ^ e) s.q μ := by
    simpa only [ENNReal.coe_one, one_mul, eLpNorm_norm _ (Lp.memLp d).aestronglyMeasurable] using
      (eLpNorm_le_eLpNorm_mul_eLpNorm (p := p.q) (q := s.q) (r := p.dual.q)
        (fun a b : ℝ => a * b) 1 (continuous_fst.mul continuous_snd)
        (Lp.memLp d).aestronglyMeasurable.norm hSpow.aestronglyMeasurable
        (Eventually.of_forall fun _ => by simp) (hpqr := htriple))
  have hEtop : eLpNorm E p.dual.q μ ≠ ⊤ := (Lp.memLp E).eLpNorm_ne_top
  have hdtop : eLpNorm d p.q μ ≠ ⊤ := (Lp.memLp d).eLpNorm_ne_top
  have hSpowtop : eLpNorm (fun x => S x ^ e) s.q μ ≠ ⊤ := hSpow.eLpNorm_ne_top
  have hprodtop : eLpNorm d p.q μ * eLpNorm (fun x => S x ^ e) s.q μ ≠ ⊤ :=
    ENNReal.mul_ne_top hdtop hSpowtop
  have hcpos : 0 < p.val - 1 := sub_pos.mpr p.one_lt
  have hc : 0 ≤ p.val - 1 := hcpos.le
  have hRtop : ENNReal.ofReal (p.val - 1) *
      (eLpNorm d p.q μ * eLpNorm (fun x => S x ^ e) s.q μ) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hprodtop
  have htot : eLpNorm E p.dual.q μ ≤ ENNReal.ofReal (p.val - 1) *
      (eLpNorm d p.q μ * eLpNorm (fun x => S x ^ e) s.q μ) := by
    calc
      _ ≤ ENNReal.ofReal (p.val - 1) * eLpNorm (fun x => ‖d x‖ * S x ^ e) p.dual.q μ := hEprod
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_left hHolder
          (show (0 : ENNReal) ≤ ENNReal.ofReal (p.val - 1) from bot_le)
        simpa only [ENNReal.coe_one, one_mul, eLpNorm_norm] using hh
  have hreal := ENNReal.toReal_mono hRtop htot
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc,
    ENNReal.toReal_mul, hpowEq, ← ENNReal.toReal_rpow] at hreal
  rw [← Lp.norm_def d] at hreal
  have hpowBound : (eLpNorm S p.q μ).toReal ^ e ≤ (‖u‖ + ‖v‖) ^ e :=
    Real.rpow_le_rpow ENNReal.toReal_nonneg hSreal (le_of_lt hepos)
  have hprodBound : ‖d‖ * (eLpNorm S p.q μ).toReal ^ e ≤
      ‖d‖ * (‖u‖ + ‖v‖) ^ e :=
    mul_le_mul_of_nonneg_left hpowBound (norm_nonneg d)
  rw [← Lp.norm_def E] at hreal
  calc
    ‖E‖ ≤ (p.val - 1) * (‖d‖ * (eLpNorm S p.q μ).toReal ^ e) := hreal
    _ ≤ (p.val - 1) * (‖d‖ * (‖u‖ + ‖v‖) ^ e) :=
      mul_le_mul_of_nonneg_left hprodBound hc
    _ = (p.val - 1) * ‖u - v‖ * (‖u‖ + ‖v‖) ^ (p.val - 2) := by
      dsimp [d, e]
      ring

private theorem shiftedFlux_error_singular {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {n : ℕ} (p : PParabolic.Exponent) (hp : p.val ≤ 2)
    (a₁ z₁ a z : Lp (PParabolic.HilbertVec n) p.q μ) :
    ‖PParabolic.Obstacle.Internal.shiftedFluxLp p a₁ z₁ - PParabolic.Obstacle.Internal.shiftedFluxLp p a z‖ ≤
      (2 : ℝ) ^ (2 - p.val) *
        (‖a₁ - a + z₁ - z‖ ^ (p.val - 1) + ‖a₁ - a‖ ^ (p.val - 1)) := by
  have h1 := pFluxLp_sub_singular p hp (a₁ + z₁) (a + z)
  have h2 := pFluxLp_sub_singular p hp a₁ a
  have hd : (a₁ + z₁) - (a + z) = a₁ - a + z₁ - z := by abel
  rw [hd] at h1
  change ‖(PParabolic.Equation.Internal.pFluxLp p (a₁ + z₁) - PParabolic.Equation.Internal.pFluxLp p a₁) -
      (PParabolic.Equation.Internal.pFluxLp p (a + z) - PParabolic.Equation.Internal.pFluxLp p a)‖ ≤ _
  calc
    _ = ‖(PParabolic.Equation.Internal.pFluxLp p (a₁ + z₁) - PParabolic.Equation.Internal.pFluxLp p (a + z)) -
        (PParabolic.Equation.Internal.pFluxLp p a₁ - PParabolic.Equation.Internal.pFluxLp p a)‖ := by congr 1; abel
    _ ≤ ‖PParabolic.Equation.Internal.pFluxLp p (a₁ + z₁) - PParabolic.Equation.Internal.pFluxLp p (a + z)‖ +
        ‖PParabolic.Equation.Internal.pFluxLp p a₁ - PParabolic.Equation.Internal.pFluxLp p a‖ := norm_sub_le _ _
    _ ≤ (2 : ℝ) ^ (2 - p.val) *
        ‖a₁ - a + z₁ - z‖ ^ (p.val - 1) +
        (2 : ℝ) ^ (2 - p.val) * ‖a₁ - a‖ ^ (p.val - 1) := add_le_add h1 h2
    _ = _ := by ring

private theorem shiftedFlux_error_degenerate {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {n : ℕ} (p : PParabolic.Exponent) (hp : 2 < p.val)
    (a₁ z₁ a z : Lp (PParabolic.HilbertVec n) p.q μ) :
    ‖PParabolic.Obstacle.Internal.shiftedFluxLp p a₁ z₁ - PParabolic.Obstacle.Internal.shiftedFluxLp p a z‖ ≤
      (p.val - 1) *
        (‖a₁ - a + z₁ - z‖ * (‖a₁ + z₁‖ + ‖a + z‖) ^ (p.val - 2) +
          ‖a₁ - a‖ * (‖a₁‖ + ‖a‖) ^ (p.val - 2)) := by
  have h1 := pFluxLp_sub_degenerate p hp (a₁ + z₁) (a + z)
  have h2 := pFluxLp_sub_degenerate p hp a₁ a
  have hd : (a₁ + z₁) - (a + z) = a₁ - a + z₁ - z := by abel
  rw [hd] at h1
  change ‖(PParabolic.Equation.Internal.pFluxLp p (a₁ + z₁) - PParabolic.Equation.Internal.pFluxLp p a₁) -
      (PParabolic.Equation.Internal.pFluxLp p (a + z) - PParabolic.Equation.Internal.pFluxLp p a)‖ ≤ _
  calc
    _ = ‖(PParabolic.Equation.Internal.pFluxLp p (a₁ + z₁) - PParabolic.Equation.Internal.pFluxLp p (a + z)) -
        (PParabolic.Equation.Internal.pFluxLp p a₁ - PParabolic.Equation.Internal.pFluxLp p a)‖ := by congr 1; abel
    _ ≤ ‖PParabolic.Equation.Internal.pFluxLp p (a₁ + z₁) - PParabolic.Equation.Internal.pFluxLp p (a + z)‖ +
        ‖PParabolic.Equation.Internal.pFluxLp p a₁ - PParabolic.Equation.Internal.pFluxLp p a‖ := norm_sub_le _ _
    _ ≤ _ := by
      have hsum := add_le_add h1 h2
      nlinarith only [hsum]

/-- The source split and the singular (L^{p'}) estimate. -/
private theorem strong_flux_C27_step1 (p : PParabolic.Exponent)
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {n : ℕ} (_hn : 1 ≤ n)
    (aSeq zSeq : ℕ → Lp (PParabolic.HilbertVec n) p.q μ)
    (a z : Lp (PParabolic.HilbertVec n) p.q μ)
    (_ha : Tendsto aSeq atTop (𝓝 a)) (_hz : Tendsto zSeq atTop (𝓝 z))
    (hp : p.val ≤ 2) (k : ℕ) :
    PParabolic.Obstacle.Internal.shiftedFluxLp p (aSeq k) (zSeq k) - PParabolic.Obstacle.Internal.shiftedFluxLp p a z =
      (PParabolic.Equation.Internal.pFluxLp p (aSeq k + zSeq k) - PParabolic.Equation.Internal.pFluxLp p (a + z)) -
        (PParabolic.Equation.Internal.pFluxLp p (aSeq k) - PParabolic.Equation.Internal.pFluxLp p a) ∧
    ‖PParabolic.Obstacle.Internal.shiftedFluxLp p (aSeq k) (zSeq k) - PParabolic.Obstacle.Internal.shiftedFluxLp p a z‖ ≤
      (2 : ℝ) ^ (2 - p.val) *
        (‖aSeq k - a + zSeq k - z‖ ^ (p.val - 1) +
          ‖aSeq k - a‖ ^ (p.val - 1)) := by
  constructor
  · simp only [PParabolic.Obstacle.Internal.shiftedFluxLp]
    abel
  · exact shiftedFlux_error_singular p hp (aSeq k) (zSeq k) a z

/-- The degenerate (L^{p'}) estimate and strong convergence. -/
theorem _root_.PParabolic.Obstacle.Internal.strong_flux_C27_step2 (p : PParabolic.Exponent)
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {n : ℕ} (_hn : 1 ≤ n)
    (aSeq zSeq : ℕ → Lp (PParabolic.HilbertVec n) p.q μ)
    (a z : Lp (PParabolic.HilbertVec n) p.q μ)
    (ha : Tendsto aSeq atTop (𝓝 a)) (hz : Tendsto zSeq atTop (𝓝 z)) :
    (∀ k, 2 < p.val →
      ‖PParabolic.Obstacle.Internal.shiftedFluxLp p (aSeq k) (zSeq k) - PParabolic.Obstacle.Internal.shiftedFluxLp p a z‖ ≤
        (p.val - 1) *
          (‖aSeq k - a + zSeq k - z‖ *
              (‖aSeq k + zSeq k‖ + ‖a + z‖) ^ (p.val - 2) +
            ‖aSeq k - a‖ * (‖aSeq k‖ + ‖a‖) ^ (p.val - 2))) ∧
    Tendsto (fun k => PParabolic.Obstacle.Internal.shiftedFluxLp p (aSeq k) (zSeq k)) atTop
      (𝓝 (PParabolic.Obstacle.Internal.shiftedFluxLp p a z)) := by
  have hplus : Tendsto (fun k => aSeq k + zSeq k) atTop (𝓝 (a + z)) := ha.add hz
  have harg : Tendsto (fun k => ‖aSeq k - a + zSeq k - z‖) atTop (𝓝 0) := by
    have h := tendsto_iff_norm_sub_tendsto_zero.mp hplus
    have heq : ∀ k, (aSeq k + zSeq k) - (a + z) = aSeq k - a + zSeq k - z := by
      intro k
      abel
    simpa only [heq] using h
  have ha0 : Tendsto (fun k => ‖aSeq k - a‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp ha
  have hpSingPow : Tendsto (fun k =>
      ‖aSeq k - a + zSeq k - z‖ ^ (p.val - 1)) atTop (𝓝 0) := by
    have hq := ((Real.continuous_rpow_const (sub_nonneg.mpr p.one_lt.le)).tendsto 0).comp harg
    change Tendsto (fun k => ‖aSeq k - a + zSeq k - z‖ ^ (p.val - 1)) atTop
      (𝓝 ((0 : ℝ) ^ (p.val - 1))) at hq
    simpa only [Real.zero_rpow (sub_pos.mpr p.one_lt).ne'] using hq
  have haSingPow : Tendsto (fun k => ‖aSeq k - a‖ ^ (p.val - 1)) atTop (𝓝 0) := by
    have hq := ((Real.continuous_rpow_const (sub_nonneg.mpr p.one_lt.le)).tendsto 0).comp ha0
    change Tendsto (fun k => ‖aSeq k - a‖ ^ (p.val - 1)) atTop
      (𝓝 ((0 : ℝ) ^ (p.val - 1))) at hq
    simpa only [Real.zero_rpow (sub_pos.mpr p.one_lt).ne'] using hq
  have hsingUpper : Tendsto (fun k => (2 : ℝ) ^ (2 - p.val) *
      (‖aSeq k - a + zSeq k - z‖ ^ (p.val - 1) +
        ‖aSeq k - a‖ ^ (p.val - 1))) atTop (𝓝 0) := by
    have hconst : Tendsto (fun _ : ℕ => (2 : ℝ) ^ (2 - p.val)) atTop
        (𝓝 ((2 : ℝ) ^ (2 - p.val))) := tendsto_const_nhds
    have h := hconst.mul (hpSingPow.add haSingPow)
    simpa only [zero_add, add_zero, zero_mul, mul_zero] using h
  have hnormPlus : Tendsto (fun k => ‖aSeq k + zSeq k‖) atTop (𝓝 ‖a + z‖) :=
    (continuous_norm.tendsto (a + z)).comp hplus
  have hnormA : Tendsto (fun k => ‖aSeq k‖) atTop (𝓝 ‖a‖) :=
    (continuous_norm.tendsto a).comp ha
  have hdegenUpper (hp : 2 < p.val) :
      Tendsto (fun k => (p.val - 1) *
        (‖aSeq k - a + zSeq k - z‖ *
            (‖aSeq k + zSeq k‖ + ‖a + z‖) ^ (p.val - 2) +
          ‖aSeq k - a‖ * (‖aSeq k‖ + ‖a‖) ^ (p.val - 2))) atTop (𝓝 0) := by
    have he : 0 < p.val - 2 := sub_pos.mpr hp
    have hsum1 : Tendsto (fun k => ‖aSeq k + zSeq k‖ + ‖a + z‖) atTop
        (𝓝 (‖a + z‖ + ‖a + z‖)) := hnormPlus.add tendsto_const_nhds
    have hsum2 : Tendsto (fun k => ‖aSeq k‖ + ‖a‖) atTop (𝓝 (‖a‖ + ‖a‖)) :=
      hnormA.add tendsto_const_nhds
    have hpow1 : Tendsto (fun k =>
        (‖aSeq k + zSeq k‖ + ‖a + z‖) ^ (p.val - 2)) atTop
        (𝓝 ((‖a + z‖ + ‖a + z‖) ^ (p.val - 2))) :=
      ((Real.continuous_rpow_const he.le).tendsto _).comp hsum1
    have hpow2 : Tendsto (fun k => (‖aSeq k‖ + ‖a‖) ^ (p.val - 2)) atTop
        (𝓝 ((‖a‖ + ‖a‖) ^ (p.val - 2))) :=
      ((Real.continuous_rpow_const he.le).tendsto _).comp hsum2
    have hterm1 : Tendsto (fun k => ‖aSeq k - a + zSeq k - z‖ *
        (‖aSeq k + zSeq k‖ + ‖a + z‖) ^ (p.val - 2)) atTop (𝓝 0) := by
      have h := harg.mul hpow1
      simpa only [zero_mul] using h
    have hterm2 : Tendsto (fun k => ‖aSeq k - a‖ *
        (‖aSeq k‖ + ‖a‖) ^ (p.val - 2)) atTop (𝓝 0) := by
      have h := ha0.mul hpow2
      simpa only [zero_mul] using h
    have hconst : Tendsto (fun _ : ℕ => p.val - 1) atTop (𝓝 (p.val - 1)) :=
      tendsto_const_nhds
    have h := hconst.mul (hterm1.add hterm2)
    simpa only [zero_add, add_zero, zero_mul, mul_zero] using h
  have hdegenEstimate : ∀ k, 2 < p.val →
      ‖PParabolic.Obstacle.Internal.shiftedFluxLp p (aSeq k) (zSeq k) - PParabolic.Obstacle.Internal.shiftedFluxLp p a z‖ ≤
        (p.val - 1) *
          (‖aSeq k - a + zSeq k - z‖ *
              (‖aSeq k + zSeq k‖ + ‖a + z‖) ^ (p.val - 2) +
            ‖aSeq k - a‖ * (‖aSeq k‖ + ‖a‖) ^ (p.val - 2)) := by
    intro k hp
    exact Wiener.shiftedFlux_error_degenerate p hp (aSeq k) (zSeq k) a z
  constructor
  · exact hdegenEstimate
  · by_cases hp : p.val ≤ 2
    · have hstep1 := Wiener.strong_flux_C27_step1 p _hn aSeq zSeq a z ha hz hp
      have hnorm : Tendsto
          (fun k => ‖PParabolic.Obstacle.Internal.shiftedFluxLp p (aSeq k) (zSeq k) - PParabolic.Obstacle.Internal.shiftedFluxLp p a z‖)
          atTop (𝓝 0) :=
        squeeze_zero (fun k => norm_nonneg _)
          (fun k => (hstep1 k).2) hsingUpper
      exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm
    · have hp' : 2 < p.val := lt_of_not_ge hp
      have hnorm : Tendsto
          (fun k => ‖PParabolic.Obstacle.Internal.shiftedFluxLp p (aSeq k) (zSeq k) - PParabolic.Obstacle.Internal.shiftedFluxLp p a z‖)
          atTop (𝓝 0) :=
        squeeze_zero (fun k => norm_nonneg _)
          (fun k => hdegenEstimate k hp') (hdegenUpper hp')
      exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm

/-- Strong convergence of the unregularized shifted flux in L^p. -/
theorem _root_.PParabolic.Obstacle.Internal.strong_flux_C27 (p : PParabolic.Exponent) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {α : Type*} [MeasurableSpace α] {μ : Measure α} {n : ℕ} (_hn : 1 ≤ n)
        (aSeq zSeq : ℕ → Lp (PParabolic.HilbertVec n) p.q μ)
        (a z : Lp (PParabolic.HilbertVec n) p.q μ),
        Tendsto aSeq atTop (𝓝 a) → Tendsto zSeq atTop (𝓝 z) →
        (∀ k,
          (p.val ≤ 2 →
            ‖PParabolic.Obstacle.Internal.shiftedFluxLp p (aSeq k) (zSeq k) - PParabolic.Obstacle.Internal.shiftedFluxLp p a z‖ ≤
              C * (‖aSeq k - a + zSeq k - z‖ ^ (p.val - 1) +
                ‖aSeq k - a‖ ^ (p.val - 1))) ∧
          (2 < p.val →
            ‖PParabolic.Obstacle.Internal.shiftedFluxLp p (aSeq k) (zSeq k) - PParabolic.Obstacle.Internal.shiftedFluxLp p a z‖ ≤
              C * (‖aSeq k - a + zSeq k - z‖ *
                  (‖aSeq k + zSeq k‖ + ‖a + z‖) ^ (p.val - 2) +
                ‖aSeq k - a‖ * (‖aSeq k‖ + ‖a‖) ^ (p.val - 2)))) ∧
        Tendsto (fun k => PParabolic.Obstacle.Internal.shiftedFluxLp p (aSeq k) (zSeq k)) atTop
          (𝓝 (PParabolic.Obstacle.Internal.shiftedFluxLp p a z)) := by
  let C : ℝ := max ((2 : ℝ) ^ (2 - p.val)) (p.val - 1)
  have hC1 : 0 < (2 : ℝ) ^ (2 - p.val) := Real.rpow_pos_of_pos (by norm_num) _
  have hC : 0 < C := lt_of_lt_of_le hC1 (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro α _ μ n _hn aSeq zSeq a z ha hz
  have hstep2 := PParabolic.Obstacle.Internal.strong_flux_C27_step2 p _hn aSeq zSeq a z ha hz
  constructor
  · intro k
    constructor
    · intro hp
      have h := Wiener.shiftedFlux_error_singular p hp (aSeq k) (zSeq k) a z
      have hnon : 0 ≤ ‖aSeq k - a + zSeq k - z‖ ^ (p.val - 1) +
          ‖aSeq k - a‖ ^ (p.val - 1) := by positivity
      change ‖PParabolic.Obstacle.Internal.shiftedFluxLp p (aSeq k) (zSeq k) - PParabolic.Obstacle.Internal.shiftedFluxLp p a z‖ ≤ _
      exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hnon)
    · intro hp
      have h := Wiener.shiftedFlux_error_degenerate p hp (aSeq k) (zSeq k) a z
      have hnon : 0 ≤
          ‖aSeq k - a + zSeq k - z‖ *
              (‖aSeq k + zSeq k‖ + ‖a + z‖) ^ (p.val - 2) +
            ‖aSeq k - a‖ * (‖aSeq k‖ + ‖a‖) ^ (p.val - 2) := by positivity
      change ‖PParabolic.Obstacle.Internal.shiftedFluxLp p (aSeq k) (zSeq k) - PParabolic.Obstacle.Internal.shiftedFluxLp p a z‖ ≤ _
      exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hnon)
  · exact hstep2.2

end Wiener
