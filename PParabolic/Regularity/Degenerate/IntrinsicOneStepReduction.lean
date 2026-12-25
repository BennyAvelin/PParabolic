/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Scaling.Equation
public import PParabolic.Equation.Scaling.InitialTrace
public import PParabolic.Equation.Weak.RawOpen
public import PParabolic.Equation.Weak.TraceFilter
public import PParabolic.Analysis.Geometry.EuclideanBall
public import PParabolic.Regularity.Degenerate.SourceEnergyData
public import PParabolic.FunctionSpaces.TimeDependent.TimeIntegral
import Mathlib.Analysis.Calculus.Deriv.Support
public import PParabolic.Equation.Evolution.CellReaction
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
open Scaling

/-- The intrinsic time factor satisfies the original equation's balance. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.intrinsic_time_amplitude_balance (p N : ℝ) (hN : 0 < N) :
    N^(2-p)*N^(p-2) = 1 := by
  rw [← Real.rpow_add hN, show 2-p+(p-2) = 0 by ring, Real.rpow_zero]

/-- Positive dilation sends the actual essential initial-time filter into its
original counterpart, on arbitrary positive time horizons. -/
private theorem tendsto_time_dilation_initialTrace {L T : ℝ} (hL : 0 < L) :
    Tendsto (fun t : ℝ => L*t) (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter 0 T)
      (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter 0 (L*T)) := by
  have hmaps : MapsTo (fun t : ℝ => L*t) (Ioo 0 T) (Ioo 0 (L*T)) := by
    intro t ht
    exact ⟨mul_pos hL ht.1, mul_lt_mul_of_pos_left ht.2 hL⟩
  have hc : Continuous (fun t : ℝ => L*t) := continuous_const.mul continuous_id
  have ht : Tendsto (fun t : ℝ => L*t) (𝓝[Ioo 0 T] 0) (𝓝[Ioo 0 (L*T)] 0) := by
    simpa only [mul_zero] using
      (hc.continuousAt (x := 0)).continuousWithinAt.tendsto_nhdsWithin hmaps
  have hae := Measure.tendsto_ae_map (measurable_const_mul L).aemeasurable
    (μ := (volume : Measure ℝ))
  rw [Real.map_volume_mul_left hL.ne',
    Measure.ae_ennreal_smul_measure_eq (by positivity)] at hae
  exact tendsto_inf.mpr ⟨ht.mono_left (PParabolic.Equation.Internal.LocalEnergy.Weak.initialTraceFilter_le_nhdsWithin 0 T),
    hae.mono_left (PParabolic.Equation.Internal.LocalEnergy.Weak.initialTraceFilter_le_ae 0 T)⟩

/-- The same extended Lq trace, with the exact amplitude division, transports
through the admissible-time filter. -/
private theorem initial_trace_time_dilation {n : ℕ} (D : Set (PParabolic.Space n)) (q : ℝ≥0∞)
    (N L T : ℝ) (hL : 0 < L) (u : PParabolic.Space n × ℝ → ℝ) (u0 : PParabolic.Space n → ℝ)
    (htrace : Tendsto (fun t => eLpNorm (fun x => u (x,t)-u0 x) q (volume.restrict D))
      (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter 0 (L*T)) (𝓝 0)) :
    Tendsto (fun t => eLpNorm (fun x => u (x,L*t)/N-u0 x/N) q (volume.restrict D))
      (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter 0 T) (𝓝 0) := by
  have heq (t : ℝ) : (fun x => u (x,L*t)/N-u0 x/N) =
      N⁻¹ • (fun x => u (x,L*t)-u0 x) := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
    ring
  simp_rw [heq, eLpNorm_const_smul]
  have h := ENNReal.Tendsto.const_mul (a := ‖N⁻¹‖ₑ)
    (htrace.comp (tendsto_time_dilation_initialTrace hL)) (Or.inr enorm_ne_top)
  simpa only [Function.comp_apply, mul_zero] using h

/-- Donor superlevel sets agree exactly, including the initial raw slice. -/
private theorem initial_donor_time_dilation {n : ℕ} (D : Set (PParabolic.Space n))
    (N L : ℝ) (hN : 0 < N) (u : PParabolic.Space n × ℝ → ℝ) :
    {x | x ∈ D ∧ 1 < u (x,L*0)/N} = {x | x ∈ D ∧ N < u (x,0)} := by
  ext x
  simp only [mem_ofPred_eq, mul_zero, lt_div_iff₀ hN, one_mul]

/-- Receiver lower bounds are equivalent on precisely the source windows. -/
private theorem receiver_order_time_dilation {n : ℕ} (D : Set (PParabolic.Space n))
    (N L T mu : ℝ) (hN : 0 < N) (hL : 0 < L) (u : PParabolic.Space n × ℝ → ℝ) :
    (∀ᵐ z ∂volume.restrict (D ×ˢ Ioo (T/2) T), mu ≤ u (z.1,L*z.2)/N) ↔
      (∀ᵐ z ∂volume.restrict (D ×ˢ Ioo (L*T/2) (L*T)), mu*N ≤ u z) := by
  have h := PParabolic.Equation.Internal.LocalEnergy.Scaling.ae_affineSpaceTime_iff (0 : PParabolic.Space n) 0 (zero_lt_one) hL D
    (Ioo (L*T/2) (L*T)) (fun z => mu*N ≤ u z)
  have ht : PParabolic.Equation.LocalEnergy.Scaling.affineTime 0 L ⁻¹' Ioo (L*T/2) (L*T) = Ioo (T/2) T := by
    rw [PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTime_preimage_Ioo_inv 0 hL]
    congr 1 <;> field_simp <;> ring
  have hs : PParabolic.Equation.LocalEnergy.Scaling.affineSpace (0 : PParabolic.Space n) 1 = id := by
    funext x
    simp only [PParabolic.Equation.LocalEnergy.Scaling.affineSpace, one_smul, zero_add, id_eq]
  rw [hs, Set.preimage_id, ht] at h
  simp only [Measure.volume_eq_prod, ← Measure.prod_restrict]
  simpa only [PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime, PParabolic.Equation.LocalEnergy.Scaling.affineTime, PParabolic.Equation.LocalEnergy.Scaling.affineSpace, zero_add, one_smul,
    le_div_iff₀ hN] using h

/-- The exact Jacobian of time dilation on an arbitrary open-source carrier. -/
private theorem map_time_dilation_restrict {n : ℕ} (L : ℝ) (hL : 0 < L)
    (U : Set (PParabolic.Space n × ℝ)) :
    Measure.map (fun z : PParabolic.Space n × ℝ => (z.1,L*z.2))
      (volume.restrict ((fun z : PParabolic.Space n × ℝ => (z.1,L*z.2)) ⁻¹' U)) =
      ENNReal.ofReal L⁻¹ • volume.restrict U := by
  have hg := PParabolic.Equation.LocalEnergy.Scaling.map_affineSpaceTime_restrict (0 : PParabolic.Space n) 0 zero_lt_one hL univ univ
  simp only [preimage_univ, Measure.restrict_univ, one_pow, one_mul,
    ← Measure.volume_eq_prod] at hg
  have he : PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) 0 1 L = fun z => (z.1,L*z.2) := by
    funext z
    simp only [PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime, PParabolic.Equation.LocalEnergy.Scaling.affineSpace, PParabolic.Equation.LocalEnergy.Scaling.affineTime, one_smul, zero_add]
  rw [he] at hg
  have hr := (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeEquiv (0 : PParabolic.Space n) 0 zero_lt_one hL).restrict_map volume U
  simp only [PParabolic.Equation.LocalEnergy.Scaling.coe_affineSpaceTimeEquiv, he] at hr
  rw [← hr, hg, Measure.restrict_smul]

/-- Nonnegative original data stay nonnegative on the exact preimage source. -/
private theorem nonneg_time_dilation {n : ℕ} (N L : ℝ) (hN : 0 < N) (hL : 0 < L)
    (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ)
    (hu : ∀ᵐ y ∂volume.restrict U, 0 ≤ u y) :
    ∀ᵐ z ∂volume.restrict ((fun z : PParabolic.Space n × ℝ => (z.1,L*z.2)) ⁻¹' U),
      0 ≤ u (z.1,L*z.2)/N := by
  have he : PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) 0 1 L = fun z => (z.1,L*z.2) := by
    funext z
    simp only [PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime, PParabolic.Equation.LocalEnergy.Scaling.affineSpace, PParabolic.Equation.LocalEnergy.Scaling.affineTime, one_smul, zero_add]
  have hm := (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeEquiv (0 : PParabolic.Space n) 0 zero_lt_one hL).measurableEmbedding.ae_map_iff
    (μ := volume.restrict ((fun z : PParabolic.Space n × ℝ => (z.1,L*z.2)) ⁻¹' U))
    (p := fun y => 0 ≤ u y)
  simp only [PParabolic.Equation.LocalEnergy.Scaling.coe_affineSpaceTimeEquiv, he] at hm
  rw [map_time_dilation_restrict L hL U, Measure.ae_ennreal_smul_measure_iff (by positivity)] at hm
  exact (hm.mp hu).mono (fun z hz => div_nonneg hz hN.le)

/-- Every finite-exponent or infinity membership transports on the actual
preimage of U, before the amplitude normalization is applied. -/
private theorem memLp_time_dilation {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    (L : ℝ) (hL : 0 < L) (U : Set (PParabolic.Space n × ℝ)) (q : ℝ≥0∞)
    (f : PParabolic.Space n × ℝ → E) (hf : MemLp f q (volume.restrict U)) :
    MemLp (fun z : PParabolic.Space n × ℝ => f (z.1,L*z.2)) q
      (volume.restrict ((fun z : PParabolic.Space n × ℝ => (z.1,L*z.2)) ⁻¹' U)) := by
  have he : PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) 0 1 L = fun z => (z.1,L*z.2) := by
    funext z
    simp only [PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime, PParabolic.Equation.LocalEnergy.Scaling.affineSpace, PParabolic.Equation.LocalEnergy.Scaling.affineTime, one_smul, zero_add]
  have hm := (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeEquiv (0 : PParabolic.Space n) 0 zero_lt_one hL).memLp_map_measure_iff
    (μ := volume.restrict ((fun z : PParabolic.Space n × ℝ => (z.1,L*z.2)) ⁻¹' U)) (g := f) (p := q)
  simp only [PParabolic.Equation.LocalEnergy.Scaling.coe_affineSpaceTimeEquiv, he] at hm
  rw [map_time_dilation_restrict L hL U] at hm
  exact hm.mp (hf.smul_measure ENNReal.ofReal_ne_top)

/-- Joint measurability transports on the complete preimage source. -/
private theorem aestronglyMeasurable_time_dilation {n : ℕ} {E : Type*} [TopologicalSpace E]
    (L : ℝ) (hL : 0 < L) (U : Set (PParabolic.Space n × ℝ)) (f : PParabolic.Space n × ℝ → E)
    (hf : AEStronglyMeasurable f (volume.restrict U)) :
    AEStronglyMeasurable (fun z : PParabolic.Space n × ℝ => f (z.1,L*z.2))
      (volume.restrict ((fun z : PParabolic.Space n × ℝ => (z.1,L*z.2)) ⁻¹' U)) := by
  have he : PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) 0 1 L = fun z => (z.1,L*z.2) := by
    funext z
    simp only [PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime, PParabolic.Equation.LocalEnergy.Scaling.affineSpace, PParabolic.Equation.LocalEnergy.Scaling.affineTime, one_smul, zero_add]
  have hm := (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeEquiv (0 : PParabolic.Space n) 0 zero_lt_one hL).measurableEmbedding.aestronglyMeasurable_map_iff
    (μ := volume.restrict ((fun z : PParabolic.Space n × ℝ => (z.1,L*z.2)) ⁻¹' U)) (g := f)
  simp only [PParabolic.Equation.LocalEnergy.Scaling.coe_affineSpaceTimeEquiv, he] at hm
  rw [map_time_dilation_restrict L hL U] at hm
  exact hm.mp (hf.smul_measure _)

/-- All local Raw Sobolev windows transport, on arbitrary open U, with no
new regularity hypothesis and the original designated gradient. -/
private theorem raw_energy_time_dilation {n : ℕ} (p : PParabolic.Exponent) (N L : ℝ)
    (hN : 0 < N) (hL : 0 < L) (U : Set (PParabolic.Space n × ℝ))
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p ((fun z : PParabolic.Space n × ℝ => (z.1,L*z.2)) ⁻¹' U)
      (fun z => u (z.1,L*z.2)/N) (fun z => N⁻¹ • G (z.1,L*z.2)) := by
  have hv := aestronglyMeasurable_time_dilation L hL U u hu.1
  have hg := aestronglyMeasurable_time_dilation L hL U G hu.2.1
  refine ⟨?_, hg.const_smul N⁻¹, ?_⟩
  · simpa only [div_eq_mul_inv] using hv.mul_const N⁻¹
  · intro D hD hc a c hac hDU
    have hDUL : closure D ×ˢ Icc (L*a) (L*c) ⊆ U := by
      intro y hy
      have ht : y.2/L ∈ Icc a c := by
        constructor
        · exact (le_div_iff₀ hL).mpr (by simpa only [mul_comm L] using hy.2.1)
        · exact (div_le_iff₀ hL).mpr (by simpa only [mul_comm L] using hy.2.2)
      have h := hDU (show (y.1,y.2/L) ∈ closure D ×ˢ Icc a c from ⟨hy.1, ht⟩)
      change (y.1,L*(y.2/L)) ∈ U at h
      simpa only [mul_div_cancel₀ _ hL.ne'] using h
    have hE := hu.2.2 D hD hc (L*a) (L*c) (mul_lt_mul_of_pos_left hac hL) hDUL
    have hs := PParabolic.Equation.Internal.LocalEnergy.Scaling.hasEnergyOn_scaled hE (0 : PParabolic.Space n) 0 zero_lt_one hL hN
    have he : PParabolic.Equation.LocalEnergy.Scaling.affineSpace (0 : PParabolic.Space n) 1 = id := by
      funext x
      simp only [PParabolic.Equation.LocalEnergy.Scaling.affineSpace, one_smul, zero_add, id_eq]
    have hv : PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue (0 : PParabolic.Space n) 0 1 L N u = fun z => u (z.1,L*z.2)/N := by
      funext z
      simp only [PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue, one_smul, zero_add, div_eq_mul_inv]
      ring
    have hg : PParabolic.Equation.LocalEnergy.Scaling.scaledGradient (0 : PParabolic.Space n) 0 1 L N G = fun z => N⁻¹ • G (z.1,L*z.2) := by
      funext z
      simp only [PParabolic.Equation.LocalEnergy.Scaling.scaledGradient, one_smul, zero_add, one_div]
    rw [hv, hg, he, Set.preimage_id] at hs
    simpa only [sub_zero, mul_div_cancel_left₀ _ hL.ne'] using hs

/-- Exact scalar-integral transport on the full preimage of arbitrary U. -/
private theorem integral_time_dilation {n : ℕ} (L : ℝ) (hL : 0 < L)
    (U : Set (PParabolic.Space n × ℝ)) (f : PParabolic.Space n × ℝ → ℝ) :
    (∫ z, f (z.1,L*z.2) ∂volume.restrict ((fun z : PParabolic.Space n × ℝ => (z.1,L*z.2)) ⁻¹' U)) =
      L⁻¹*∫ z, f z ∂volume.restrict U := by
  have hm := integral_map_equiv
    (μ := volume.restrict ((fun z : PParabolic.Space n × ℝ => (z.1,L*z.2)) ⁻¹' U))
    (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeEquiv (0 : PParabolic.Space n) 0 zero_lt_one hL) f
  have he : PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) 0 1 L = fun z => (z.1,L*z.2) := by
    funext z
    simp only [PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime, PParabolic.Equation.LocalEnergy.Scaling.affineSpace, PParabolic.Equation.LocalEnergy.Scaling.affineTime, one_smul, zero_add]
  simp only [PParabolic.Equation.LocalEnergy.Scaling.coe_affineSpaceTimeEquiv, he] at hm
  rw [← hm, map_time_dilation_restrict L hL U, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_pos.mpr hL).le, smul_eq_mul]

/-- Raw supersolutions transport on arbitrary preimage sources, with the
intrinsic coefficient derived in the proof and all original tests retained. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.raw_supersolution_time_dilation {n : ℕ} (p : PParabolic.Exponent) (N L : ℝ)
    (hN : 0 < N) (hL : 0 < L) (hscale : L*N^(p.val-2) = 1)
    (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (hu : PParabolic.IsWeakSupersolutionWith p U u G) :
    PParabolic.IsWeakSupersolutionWith p ((fun z : PParabolic.Space n × ℝ => (z.1,L*z.2)) ⁻¹' U)
      (fun z => u (z.1,L*z.2)/N) (fun z => N⁻¹ • G (z.1,L*z.2)) := by
  refine ⟨Wiener.LocalEnergy.Degenerate.raw_energy_time_dilation p N L hN hL U u G hu.1, ?_⟩
  intro phi hphi
  let e := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph (0 : PParabolic.Space n) 0 zero_lt_one hL
  have he : PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) 0 1 L = fun z => (z.1,L*z.2) := by
    funext z
    simp only [PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime, PParabolic.Equation.LocalEnergy.Scaling.affineSpace, PParabolic.Equation.LocalEnergy.Scaling.affineTime, one_smul, zero_add]
  have htest : PParabolic.Equation.LocalEnergy.Scaling.pushedTest (0 : PParabolic.Space n) 0 1 L phi = phi.val ∘ e.symm := by
    funext z
    rw [Function.comp_apply, PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph_symm_apply]
    rfl
  let psi : PParabolic.Analysis.smoothTestSubmodule U := ⟨PParabolic.Equation.LocalEnergy.Scaling.pushedTest (0 : PParabolic.Space n) 0 1 L phi, by
    refine ⟨?_, ?_, ?_⟩
    · unfold PParabolic.Equation.LocalEnergy.Scaling.pushedTest
      apply phi.property.1.comp
      fun_prop
    · rw [htest]
      exact phi.property.2.1.comp_homeomorph e.symm
    · rw [htest, tsupport_comp_eq_preimage]
      intro z hz
      have hm := phi.property.2.2 hz
      change (fun z : PParabolic.Space n × ℝ => (z.1,L*z.2)) (e.symm z) ∈ U at hm
      rw [← he] at hm
      change e (e.symm z) ∈ U at hm
      simpa only [e.apply_symm_apply] using hm⟩
  have hpsi : ∀ z, 0 ≤ psi.val z := fun z => hphi _
  have hs : L*N^(p.val-2)/(1 : ℝ)^p.val = 1 := by
    simpa only [Real.one_rpow, div_one] using hscale
  have hi (z : PParabolic.Space n × ℝ) :
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => u (z.1,L*z.2)/N)
        (fun z => N⁻¹ • G (z.1,L*z.2)) phi.val z =
      (L/N)*PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G psi.val (z.1,L*z.2) := by
    have h := PParabolic.Equation.Internal.LocalEnergy.Scaling.weakIntegrand_scaled p (0 : PParabolic.Space n) 0 zero_lt_one hL hN hs u G phi.property.1 z
    have hv : PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue (0 : PParabolic.Space n) 0 1 L N u = fun z => u (z.1,L*z.2)/N := by
      funext z
      simp only [PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue, one_smul, zero_add, div_eq_mul_inv]
      ring
    have hg : PParabolic.Equation.LocalEnergy.Scaling.scaledGradient (0 : PParabolic.Space n) 0 1 L N G = fun z => N⁻¹ • G (z.1,L*z.2) := by
      funext z
      simp only [PParabolic.Equation.LocalEnergy.Scaling.scaledGradient, one_smul, zero_add, one_div]
    rw [hv, hg, he] at h
    exact h
  simp_rw [hi]
  rw [integral_const_mul, Wiener.LocalEnergy.Degenerate.integral_time_dilation L hL U]
  exact mul_nonneg (div_pos hL hN).le (mul_nonneg (inv_pos.mpr hL).le (hu.2 psi hpsi))

/-- Exact extended-integral transport for the initial Lebesgue average. -/
private theorem lintegral_time_dilation (L : ℝ) (hL : 0 < L) (h : ℝ) (f : ℝ → ℝ≥0∞) :
    (∫⁻ t in Ioo 0 h, f (L*t)) = ENNReal.ofReal L⁻¹*∫⁻ t in Ioo 0 (L*h), f t := by
  have ht : PParabolic.Equation.LocalEnergy.Scaling.affineTime 0 L ⁻¹' Ioo 0 (L*h) = Ioo 0 h := by
    rw [PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTime_preimage_Ioo_inv 0 hL]
    simp only [sub_zero, zero_div, mul_div_cancel_left₀ _ hL.ne']
  have hm := lintegral_map_equiv (μ := volume.restrict (Ioo 0 h)) f (PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTimeEquiv 0 hL)
  simp only [PParabolic.Equation.Internal.LocalEnergy.Scaling.coe_affineTimeEquiv, PParabolic.Equation.LocalEnergy.Scaling.affineTime, zero_add] at hm
  rw [← hm]
  have hmap := PParabolic.Equation.Internal.LocalEnergy.Scaling.map_affineTime_restrict 0 hL (Ioo 0 (L*h))
  rw [ht] at hmap
  simpa only [PParabolic.Equation.LocalEnergy.Scaling.affineTime, zero_add, lintegral_smul_measure, smul_eq_mul] using
    congrArg (fun nu : Measure ℝ => ∫⁻ t, f t ∂nu) hmap

/-- One-sided Lebesgue averages remain zero after positive time dilation,
including an arbitrary finite amplitude factor in the extended norm. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.tendsto_lebesgue_average_time_dilation (L : ℝ) (hL : 0 < L)
    (c : ℝ≥0∞) (hc : c ≠ ∞) (f : ℝ → ℝ≥0∞)
    (hf : Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹*∫⁻ t in Ioo 0 h, f t)
      (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹*∫⁻ t in Ioo 0 h, c*f (L*t))
      (𝓝[>] 0) (𝓝 0) := by
  have hmaps : MapsTo (fun t : ℝ => L*t) (Ioi 0) (Ioi 0) :=
    fun t ht => mul_pos hL ht
  have hcL : Continuous (fun t : ℝ => L*t) := continuous_const.mul continuous_id
  have ht : Tendsto (fun t : ℝ => L*t) (𝓝[>] 0) (𝓝[>] 0) := by
    simpa only [mul_zero] using
      (hcL.continuousAt (x := (0 : ℝ))).continuousWithinAt.tendsto_nhdsWithin hmaps
  have heq : (fun h : ℝ => ENNReal.ofReal h⁻¹*∫⁻ t in Ioo 0 h, c*f (L*t)) =ᶠ[𝓝[>] 0]
      (fun h : ℝ => c*(ENNReal.ofReal (L*h)⁻¹*∫⁻ t in Ioo 0 (L*h), f t)) := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    rw [lintegral_const_mul' c _ hc, Wiener.LocalEnergy.Degenerate.lintegral_time_dilation L hL h f]
    calc
      _ = c*((ENNReal.ofReal h⁻¹*ENNReal.ofReal L⁻¹)*∫⁻ t in Ioo 0 (L*h), f t) := by ac_rfl
      _ = _ := by rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hh.le), ← mul_inv, mul_comm h L]
  have h := ENNReal.Tendsto.const_mul (a := c) (hf.comp ht) (Or.inr hc)
  apply Tendsto.congr' heq.symm
  simpa only [Function.comp_apply, mul_zero] using h

/-- The complete original strong Lebesgue slice transports, including actual
Lq membership of its raw initial value. -/
private theorem lebesgue_slice_time_dilation {n : ℕ} (D : Set (PParabolic.Space n)) (q : ℝ≥0∞)
    (N L : ℝ) (hL : 0 < L) (u : PParabolic.Space n × ℝ → ℝ)
    (hmem : MemLp (fun x => u (x,0)) q (volume.restrict D))
    (hzero : Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹*
      ∫⁻ t in Ioo 0 h, eLpNorm (fun x => u (x,t)-u (x,0)) q (volume.restrict D))
      (𝓝[>] 0) (𝓝 0)) :
    MemLp (fun x => u (x,L*0)/N) q (volume.restrict D) ∧
    Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹*
      ∫⁻ t in Ioo 0 h, eLpNorm (fun x => u (x,L*t)/N-u (x,L*0)/N) q (volume.restrict D))
      (𝓝[>] 0) (𝓝 0) := by
  have hvalue : (fun x => u (x,L*0)/N) = N⁻¹ • (fun x => u (x,0)) := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, mul_zero, div_eq_mul_inv, mul_comm N⁻¹]
  refine ⟨?_, ?_⟩
  · rw [hvalue]
    exact hmem.const_smul N⁻¹
  · have heq (t : ℝ) : (fun x => u (x,L*t)/N-u (x,L*0)/N) =
        N⁻¹ • (fun x => u (x,L*t)-u (x,0)) := by
      funext x
      simp only [Pi.smul_apply, smul_eq_mul, mul_zero, div_eq_mul_inv]
      ring
    simp_rw [heq, eLpNorm_const_smul]
    exact PParabolic.Regularity.Internal.LocalEnergy.Degenerate.tendsto_lebesgue_average_time_dilation L hL ‖N⁻¹‖ₑ enorm_ne_top
      (fun t => eLpNorm (fun x => u (x,t)-u (x,0)) q (volume.restrict D)) hzero

open Wiener.Evolution
/-- Positive dilation between the actual open time carriers. -/
@[expose] def _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.energyTimeDilation (L : ℝ) (hL : 0 < L) (a c : ℝ) :
    PParabolic.FunctionSpaces.Evolution.Time a c ≃ᵐ PParabolic.FunctionSpaces.Evolution.Time (L*a) (L*c) where
  toFun t := ⟨L*t.val, mul_lt_mul_of_pos_left t.property.1 hL,
    mul_lt_mul_of_pos_left t.property.2 hL⟩
  invFun t := ⟨t.val/L, (lt_div_iff₀ hL).mpr (by simpa only [mul_comm L] using t.property.1),
    (div_lt_iff₀ hL).mpr (by simpa only [mul_comm L] using t.property.2)⟩
  left_inv t := by apply Subtype.ext; exact mul_div_cancel_left₀ t.val hL.ne'
  right_inv t := by apply Subtype.ext; exact mul_div_cancel₀ t.val hL.ne'
  measurable_toFun := (measurable_const.mul measurable_subtype_coe).subtype_mk
  measurable_invFun := (measurable_subtype_coe.div_const L).subtype_mk

@[simp] theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.energyTimeDilation_val (L : ℝ) (hL : 0 < L) (a c : ℝ) (t : PParabolic.FunctionSpaces.Evolution.Time a c) :
    (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.energyTimeDilation L hL a c t).val = L*t.val := rfl

/-- Dilation of every closed time, including both source endpoints. -/
@[expose] def _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.energyClosedTimeDilation (L : ℝ) (hL : 0 < L) (a c : ℝ)
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c) : PParabolic.FunctionSpaces.Evolution.ClosedTime (L*a) (L*c) :=
  ⟨L*t.val, mul_le_mul_of_nonneg_left t.property.1 hL.le,
    mul_le_mul_of_nonneg_left t.property.2 hL.le⟩

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.continuous_energyClosedTimeDilation (L : ℝ) (hL : 0 < L) (a c : ℝ) :
    Continuous (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.energyClosedTimeDilation L hL a c) :=
  (continuous_const.mul continuous_subtype_val).subtype_mk _

/-- Exact Jacobian on the open interval's Lebesgue pullback measure. -/
private theorem map_energyTimeDilation (L : ℝ) (hL : 0 < L) (a c : ℝ) :
    Measure.map (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.energyTimeDilation L hL a c) (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) =
      ENNReal.ofReal L⁻¹ • PParabolic.FunctionSpaces.Evolution.timeMeasure (L*a) (L*c) := by
  apply (MeasurableEmbedding.subtype_coe (measurableSet_Ioo : MeasurableSet (Ioo (L*a) (L*c)))).map_injective
  rw [Measure.map_smul _ measurable_subtypeVal.aemeasurable]
  simp only [PParabolic.FunctionSpaces.Evolution.timeMeasure]
  rw [map_comap_subtype_coe measurableSet_Ioo]
  rw [Measure.map_map measurable_subtype_coe (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.energyTimeDilation L hL a c).measurable]
  have he : (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time (L*a) (L*c) → ℝ) ∘ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.energyTimeDilation L hL a c =
      (fun t : ℝ => L*t) ∘ (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time a c → ℝ) := rfl
  rw [he, ← Measure.map_map (measurable_const_mul L) measurable_subtype_coe,
    map_comap_subtype_coe measurableSet_Ioo]
  have h := PParabolic.Equation.Internal.LocalEnergy.Scaling.map_affineTime_restrict 0 hL (Ioo (L*a) (L*c))
  rw [PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTime_preimage_Ioo_inv 0 hL] at h
  have he : PParabolic.Equation.LocalEnergy.Scaling.affineTime 0 L = fun t : ℝ => L*t := by
    funext t
    exact zero_add _
  rw [he] at h
  simpa only [sub_zero, mul_div_cancel_left₀ _ hL.ne'] using h

/-- Full Bochner membership transports on the original open time carrier. -/
private theorem memLp_energyTimeDilation {E : Type*} [NormedAddCommGroup E]
    (L : ℝ) (hL : 0 < L) (a c : ℝ) (q : ℝ≥0∞)
    (f : PParabolic.FunctionSpaces.Evolution.Time (L*a) (L*c) → E) (hf : MemLp f q (PParabolic.FunctionSpaces.Evolution.timeMeasure (L*a) (L*c))) :
    MemLp (fun t => f (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.energyTimeDilation L hL a c t)) q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) := by
  have hm := (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.energyTimeDilation L hL a c).memLp_map_measure_iff
    (μ := PParabolic.FunctionSpaces.Evolution.timeMeasure a c) (g := f) (p := q)
  rw [map_energyTimeDilation L hL a c] at hm
  exact hm.mp (hf.smul_measure ENNReal.ofReal_ne_top)

/-- Almost-everywhere statements keep the same actual time representatives. -/
private theorem ae_energyTimeDilation (L : ℝ) (hL : 0 < L) (a c : ℝ)
    (P : PParabolic.FunctionSpaces.Evolution.Time (L*a) (L*c) → Prop) :
    (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c, P (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.energyTimeDilation L hL a c t)) ↔
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (L*a) (L*c), P t := by
  have hm := (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.energyTimeDilation L hL a c).measurableEmbedding.ae_map_iff
    (μ := PParabolic.FunctionSpaces.Evolution.timeMeasure a c) (p := P)
  rw [map_energyTimeDilation L hL a c, Measure.ae_ennreal_smul_measure_iff (by positivity)] at hm
  exact hm.symm

/-- Scalar observations obey the exact time change even without an assumed
integrability premise. -/
private theorem integral_energyTimeDilation (L : ℝ) (hL : 0 < L) (a c : ℝ)
    (f : PParabolic.FunctionSpaces.Evolution.Time (L*a) (L*c) → ℝ) :
    (∫ t, f (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.energyTimeDilation L hL a c t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c) =
      L⁻¹*∫ t, f t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (L*a) (L*c) := by
  rw [← integral_map_equiv (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.energyTimeDilation L hL a c) f,
    map_energyTimeDilation L hL a c, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_pos.mpr hL).le, smul_eq_mul]

/-- The normalized continuous L2 path retains both endpoint values. -/
@[expose] def _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.energyPathTimeDilation {n : ℕ} {D : Set (PParabolic.Space n)}
    (N L : ℝ) (hL : 0 < L) (a c : ℝ) (P : PParabolic.FunctionSpaces.Evolution.HPath D (L*a) (L*c)) : PParabolic.FunctionSpaces.Evolution.HPath D a c :=
  ⟨fun t => N⁻¹ • P (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.energyClosedTimeDilation L hL a c t),
    (P.continuous.comp (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.continuous_energyClosedTimeDilation L hL a c)).const_smul N⁻¹⟩

/-- Distributional time derivatives transport with the literal factor L/N. -/
private theorem distributional_derivative_energyTimeDilation {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2*(n : ℝ)/((n : ℝ)+2) < p.val)
    (N L : ℝ) (hL : 0 < L) (a c : ℝ) (P : PParabolic.FunctionSpaces.Evolution.HPath D (L*a) (L*c))
    (d : PParabolic.FunctionSpaces.Evolution.Time (L*a) (L*c) → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (hd : PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp P d) :
    PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.energyPathTimeDilation N L hL a c P)
      (fun t => (L/N) • d (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.energyTimeDilation L hL a c t)) := by
  intro v phi hphi hc hs
  let psi := fun t : ℝ => phi (t/L)
  let e := PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTimeHomeomorph 0 hL
  have he : psi = phi ∘ e.symm := by
    funext t
    rw [Function.comp_apply, PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTimeHomeomorph_symm_apply]
    simp only [psi, sub_zero]
  have hpsmooth : ContDiff ℝ (⊤ : ℕ∞) psi := by
    apply hphi.comp
    fun_prop
  have hpcompact : HasCompactSupport psi := by
    rw [he]
    exact hc.comp_homeomorph e.symm
  have hpsupp : tsupport psi ⊆ Ioo (L*a) (L*c) := by
    rw [he, tsupport_comp_eq_preimage]
    intro t ht
    have hm := hs ht
    have hm' : t/L ∈ Ioo a c := by
      rw [show e.symm t = (t-0)/L from PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTimeHomeomorph_symm_apply 0 hL t] at hm
      simpa only [sub_zero] using hm
    constructor
    · simpa only [mul_comm L] using (lt_div_iff₀ hL).mp hm'.1
    · simpa only [mul_comm L] using (div_lt_iff₀ hL).mp hm'.2
  have hdpsi (t : ℝ) : deriv psi t = L⁻¹*deriv phi (t/L) := by
    have h := ((hphi.differentiable (by simp)).differentiableAt (x := t/L)).hasDerivAt.comp t
      ((hasDerivAt_id t).div_const L)
    dsimp only [id_eq] at h
    change HasDerivAt psi _ t at h
    rw [h.deriv]
    ring
  have hval (t : PParabolic.FunctionSpaces.Evolution.Time a c) : psi (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.energyTimeDilation L hL a c t).val = phi t.val := by
    change phi ((PParabolic.Regularity.Internal.LocalEnergy.Degenerate.energyTimeDilation L hL a c t).val/L) = _
    rw [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.energyTimeDilation_val, mul_div_cancel_left₀ _ hL.ne']
  have hder (t : PParabolic.FunctionSpaces.Evolution.Time a c) : deriv psi (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.energyTimeDilation L hL a c t).val = L⁻¹*deriv phi t.val := by
    rw [hdpsi]
    rw [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.energyTimeDilation_val, mul_div_cancel_left₀ _ hL.ne']
  have hpinner (t : PParabolic.FunctionSpaces.Evolution.Time a c) :
      inner ℝ ((PParabolic.Regularity.Internal.LocalEnergy.Degenerate.energyPathTimeDilation N L hL a c P).interior t) (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v)*deriv phi t.val =
      (L/N)*(inner ℝ (P.interior (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.energyTimeDilation L hL a c t))
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v)*deriv psi (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.energyTimeDilation L hL a c t).val) := by
    rw [hder]
    change inner ℝ (N⁻¹ • P.interior (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.energyTimeDilation L hL a c t)) _ * _ = _
    rw [real_inner_smul_left]
    field_simp [hL.ne']
  have hdinner (t : PParabolic.FunctionSpaces.Evolution.Time a c) :
      ((L/N) • d (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.energyTimeDilation L hL a c t)) v*phi t.val =
      (L/N)*(d (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.energyTimeDilation L hL a c t) v*psi (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.energyTimeDilation L hL a c t).val) := by
    rw [hval]
    change (L/N)*(d (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.energyTimeDilation L hL a c t) v)*phi t.val = _
    ring
  simp_rw [hpinner, hdinner]
  rw [integral_const_mul, integral_const_mul,
    integral_energyTimeDilation L hL a c (fun t => inner ℝ (P.interior t)
      (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v)*deriv psi t.val),
    integral_energyTimeDilation L hL a c (fun t => d t v*psi t.val),
    hd v psi hpsmooth hpcompact hpsupp]
  ring

/-- The original full Sobolev and dual-time witness transports with its
continuous L2 path; no normalized witness is assumed. -/
private theorem full_energy_witness_time_dilation {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2*(n : ℝ)/((n : ℝ)+2) < p.val)
    (N L : ℝ) (hL : 0 < L) (a c : ℝ) (P : PParabolic.FunctionSpaces.Evolution.HPath D (L*a) (L*c))
    (z : PParabolic.FunctionSpaces.Evolution.Time (L*a) (L*c) → PParabolic.Sobolev p ho)
    (d : PParabolic.FunctionSpaces.Evolution.Time (L*a) (L*c) → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (hw : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp P z d) :
    PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.energyPathTimeDilation N L hL a c P)
      (fun t => N⁻¹ • z (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.energyTimeDilation L hL a c t))
      (fun t => (L/N) • d (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.energyTimeDilation L hL a c t)) := by
  refine ⟨(memLp_energyTimeDilation L hL a c p.q z hw.1).const_smul N⁻¹,
    (memLp_energyTimeDilation L hL a c _ d hw.2.1).const_smul (L/N), ?_,
    distributional_derivative_energyTimeDilation hn p ho hb hp N L hL a c P d hw.2.2.2⟩
  have hshare := (ae_energyTimeDilation L hL a c
    (fun t => (z t).val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (P.interior t : PParabolic.Space n → ℝ))).mpr hw.2.2.1
  filter_upwards [hshare] with t ht
  have hz : (((N⁻¹ • z (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.energyTimeDilation L hL a c t)).val.fst :
      Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D)) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        N⁻¹ • ((z (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.energyTimeDilation L hL a c t)).val.fst : PParabolic.Space n → ℝ) :=
    Lp.coeFn_smul N⁻¹ _
  have hP := Lp.coeFn_smul N⁻¹ (P.interior (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.energyTimeDilation L hL a c t))
  change _ =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
    ((N⁻¹ • P.interior (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.energyTimeDilation L hL a c t) : PParabolic.FunctionSpaces.ValueLp D) : PParabolic.Space n → ℝ)
  filter_upwards [hz, hP, ht] with x hzx hPx hx
  rw [hzx, hPx]
  simp only [Pi.smul_apply, smul_eq_mul, hx]

/-- Both raw representative identities transport on one common full-measure
set of normalized times. -/
private theorem raw_energy_representatives_time_dilation {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (N L : ℝ) (hL : 0 < L) (a c : ℝ)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (P : PParabolic.FunctionSpaces.Evolution.HPath D (L*a) (L*c)) (z : PParabolic.FunctionSpaces.Evolution.Time (L*a) (L*c) → PParabolic.Sobolev p ho)
    (hr : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (L*a) (L*c),
      (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (P.interior t : PParabolic.Space n → ℝ) ∧
      (fun x => G (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n)) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
      (fun x => u (x,L*t.val)/N) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        ((PParabolic.Regularity.Internal.LocalEnergy.Degenerate.energyPathTimeDilation N L hL a c P).interior t : PParabolic.Space n → ℝ) ∧
      (fun x => N⁻¹ • G (x,L*t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        ((N⁻¹ • z (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.energyTimeDilation L hL a c t)).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) := by
  have ht := (ae_energyTimeDilation L hL a c _).mpr hr
  filter_upwards [ht] with t ht
  constructor
  · have hP := Lp.coeFn_smul N⁻¹ (P.interior (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.energyTimeDilation L hL a c t))
    change _ =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      ((N⁻¹ • P.interior (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.energyTimeDilation L hL a c t) : PParabolic.FunctionSpaces.ValueLp D) : PParabolic.Space n → ℝ)
    filter_upwards [ht.1, hP] with x hx hPx
    rw [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.energyTimeDilation_val] at hx
    rw [hPx]
    simp only [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, hx, mul_comm N⁻¹]
  · have hz : (((N⁻¹ • z (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.energyTimeDilation L hL a c t)).val.snd :
        Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          N⁻¹ • ((z (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.energyTimeDilation L hL a c t)).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) :=
      Lp.coeFn_smul N⁻¹ _
    filter_upwards [ht.2, hz] with x hx hzx
    rw [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.energyTimeDilation_val] at hx
    rw [hzx]
    simp only [Pi.smul_apply, hx]

/-- Complete bounded-energy normalization, with actual local witness transport,
initial good-time data, nonnegativity, and the exact donor/receiver windows. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.one_step_intrinsic_reduction {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 < p.val)
    (N T : ℝ) (hN : 0 < N) (hT : 0 < T)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (hambient : PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo 0 (N^(2-p.val)*T) ⊆ U)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.IsWeakSupersolutionWith p U u G)
    (hnonneg : ∀ᵐ y ∂volume.restrict U, 0 ≤ u y)
    (hbounded : MemLp u ∞ (volume.restrict U))
    (henergy : PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp)
      (PParabolic.euclideanBall 4) 0 (N^(2-p.val)*T) u G)
    (hzero : ∀ r : ℝ, 0 < r → r < 4 →
      MemLp (fun x => u (x,0)) 2 (volume.restrict (PParabolic.euclideanBall (n := n) r)) ∧
      Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
        ∫⁻ a in Ioo 0 h, eLpNorm (fun x => u (x,a)-u (x,0)) 2
          (volume.restrict (PParabolic.euclideanBall (n := n) r))) (𝓝[>] 0) (𝓝 0)) :
    let L := N^(2-p.val)
    let un := fun z : PParabolic.Space n × ℝ => u (z.1,L*z.2)/N
    let Gn := fun z : PParabolic.Space n × ℝ => N⁻¹ • G (z.1,L*z.2)
    let Un := (fun z : PParabolic.Space n × ℝ => (z.1,L*z.2)) ⁻¹' U
    IsOpen Un ∧ (PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo 0 T ⊆ Un) ∧
    PParabolic.IsWeakSupersolutionWith p Un un Gn ∧
    (∀ᵐ y ∂volume.restrict Un, 0 ≤ un y) ∧ MemLp un ∞ (volume.restrict Un) ∧
    PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp)
      (PParabolic.euclideanBall 4) 0 T un Gn ∧
    (∀ r : ℝ, 0 < r → r < 4 →
      MemLp (fun x => un (x,0)) 2 (volume.restrict (PParabolic.euclideanBall (n := n) r)) ∧
      Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
        ∫⁻ a in Ioo 0 h, eLpNorm (fun x => un (x,a)-un (x,0)) 2
          (volume.restrict (PParabolic.euclideanBall (n := n) r))) (𝓝[>] 0) (𝓝 0)) ∧
    (∀ r : ℝ, 0 < r → r < 4 → ∀ u0 : PParabolic.Space n → ℝ,
      Tendsto (fun t => eLpNorm (fun x => u (x,t)-u0 x) 2
        (volume.restrict (PParabolic.euclideanBall (n := n) r)))
        (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter 0 (L*T)) (𝓝 0) →
      Tendsto (fun t => eLpNorm (fun x => un (x,t)-u0 x/N) 2
        (volume.restrict (PParabolic.euclideanBall (n := n) r)))
        (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter 0 T) (𝓝 0)) ∧
    (∀ (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
      (a c : ℝ) (P : PParabolic.FunctionSpaces.Evolution.HPath D (L*a) (L*c))
      (z : PParabolic.FunctionSpaces.Evolution.Time (L*a) (L*c) → PParabolic.Sobolev p ho)
      (d : PParabolic.FunctionSpaces.Evolution.Time (L*a) (L*c) → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb),
      IsCompact (closure D) → closure D ⊆ PParabolic.euclideanBall 4 →
      0 < a → a < c → c < T →
      PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp) P z d →
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (L*a) (L*c),
        (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (P.interior t : PParabolic.Space n → ℝ) ∧
        (fun x => G (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n)) →
      ∃ (Pn : PParabolic.FunctionSpaces.Evolution.HPath D a c) (zn : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.Sobolev p ho)
        (dn : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb),
        PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp) Pn zn dn ∧
        (∀ (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c) (t' : PParabolic.FunctionSpaces.Evolution.ClosedTime (L*a) (L*c)),
          t'.val = L*t.val → Pn t = N⁻¹ • P t') ∧
        (∀ (t : PParabolic.FunctionSpaces.Evolution.Time a c) (t' : PParabolic.FunctionSpaces.Evolution.Time (L*a) (L*c)), t'.val = L*t.val →
          zn t = N⁻¹ • z t' ∧ dn t = (L/N) • d t') ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
          (fun x => un (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (Pn.interior t : PParabolic.Space n → ℝ) ∧
          (fun x => Gn (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((zn t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n))) ∧
    {x : PParabolic.Space n | x ∈ PParabolic.euclideanBall 1 ∧ 1 < un (x,0)} =
      {x : PParabolic.Space n | x ∈ PParabolic.euclideanBall 1 ∧ N < u (x,0)} ∧
    (∀ mu : ℝ,
      (∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall (n := n) 2 ×ˢ Ioo (T/2) T), mu ≤ un z) ↔
      (∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall (n := n) 2 ×ˢ
        Ioo (L*T/2) (L*T)), mu*N ≤ u z)) := by
  have _ := hT
  dsimp only
  let L := N^(2-p.val)
  let un := fun z : PParabolic.Space n × ℝ => u (z.1,L*z.2)/N
  let Gn := fun z : PParabolic.Space n × ℝ => N⁻¹ • G (z.1,L*z.2)
  let Un := (fun z : PParabolic.Space n × ℝ => (z.1,L*z.2)) ⁻¹' U
  have hL : 0 < L := Real.rpow_pos_of_pos hN _
  have htransport : ∀ (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
      (a c : ℝ) (P : PParabolic.FunctionSpaces.Evolution.HPath D (L*a) (L*c))
      (z : PParabolic.FunctionSpaces.Evolution.Time (L*a) (L*c) → PParabolic.Sobolev p ho)
      (d : PParabolic.FunctionSpaces.Evolution.Time (L*a) (L*c) → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb),
      IsCompact (closure D) → closure D ⊆ PParabolic.euclideanBall 4 →
      0 < a → a < c → c < T →
      PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp) P z d →
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (L*a) (L*c),
        (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (P.interior t : PParabolic.Space n → ℝ) ∧
        (fun x => G (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n)) →
      ∃ (Pn : PParabolic.FunctionSpaces.Evolution.HPath D a c) (zn : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.Sobolev p ho)
        (dn : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb),
        PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp) Pn zn dn ∧
        (∀ (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c) (t' : PParabolic.FunctionSpaces.Evolution.ClosedTime (L*a) (L*c)),
          t'.val = L*t.val → Pn t = N⁻¹ • P t') ∧
        (∀ (t : PParabolic.FunctionSpaces.Evolution.Time a c) (t' : PParabolic.FunctionSpaces.Evolution.Time (L*a) (L*c)), t'.val = L*t.val →
          zn t = N⁻¹ • z t' ∧ dn t = (L/N) • d t') ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
          (fun x => un (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (Pn.interior t : PParabolic.Space n → ℝ) ∧
          (fun x => Gn (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((zn t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n)) := by
    intro D ho hb a c P z d _ _ _ _ _ hw hr
    refine ⟨PParabolic.Regularity.Internal.LocalEnergy.Degenerate.energyPathTimeDilation N L hL a c P,
      (fun t => N⁻¹ • z (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.energyTimeDilation L hL a c t)),
      (fun t => (L/N) • d (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.energyTimeDilation L hL a c t)),
      Wiener.LocalEnergy.Degenerate.full_energy_witness_time_dilation hn p ho hb (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp)
        N L hL a c P z d hw, ?_, ?_,
      Wiener.LocalEnergy.Degenerate.raw_energy_representatives_time_dilation p ho N L hL a c u G P z hr⟩
    · intro t t' ht'
      have he : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.energyClosedTimeDilation L hL a c t = t' := Subtype.ext ht'.symm
      change N⁻¹ • P (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.energyClosedTimeDilation L hL a c t) = _
      rw [he]
    · intro t t' ht'
      have he : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.energyTimeDilation L hL a c t = t' := Subtype.ext ht'.symm
      change N⁻¹ • z (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.energyTimeDilation L hL a c t) = _ ∧
        (L/N) • d (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.energyTimeDilation L hL a c t) = _
      rw [he]
      exact ⟨rfl,rfl⟩
  have hopen : IsOpen Un := hU.preimage
    (continuous_fst.prodMk (continuous_const.mul continuous_snd))
  have hcover : PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo 0 T ⊆ Un := by
    intro y hy
    exact hambient ⟨hy.1, mul_pos hL hy.2.1, mul_lt_mul_of_pos_left hy.2.2 hL⟩
  have hraw : PParabolic.IsWeakSupersolutionWith p Un un Gn :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.raw_supersolution_time_dilation p N L hN hL
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.intrinsic_time_amplitude_balance p.val N hN) U u G hu
  have hnon : ∀ᵐ y ∂volume.restrict Un, 0 ≤ un y :=
    Wiener.LocalEnergy.Degenerate.nonneg_time_dilation N L hN hL U u hnonneg
  have hbound : MemLp un ∞ (volume.restrict Un) := by
    have hm := (Wiener.LocalEnergy.Degenerate.memLp_time_dilation L hL U ∞ u hbounded).const_smul N⁻¹
    have he : N⁻¹ • (fun z : PParabolic.Space n × ℝ => u (z.1,L*z.2)) = un := by
      funext z
      simp only [un, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm N⁻¹]
    rw [he] at hm
    exact hm
  refine ⟨hopen, hcover, hraw, hnon, hbound, ?_, ?_, ?_, htransport, ?_, ?_⟩
  · intro D ho hb hcompact hD a c ha hac hc
    obtain ⟨P,z,d,hw,hr⟩ := henergy D ho hb hcompact hD (L*a) (L*c)
      (by simpa only [mul_zero] using mul_lt_mul_of_pos_left ha hL)
      (mul_lt_mul_of_pos_left hac hL) (mul_lt_mul_of_pos_left hc hL)
    obtain ⟨Pn,zn,dn,hnw,_,_,hnr⟩ := htransport D ho hb a c P z d hcompact hD ha hac hc hw hr
    exact ⟨Pn,zn,dn,hnw,hnr⟩
  · intro r hr hr4
    obtain ⟨hm,hz⟩ := hzero r hr hr4
    exact Wiener.LocalEnergy.Degenerate.lebesgue_slice_time_dilation (PParabolic.euclideanBall r) 2 N L hL u hm hz
  · intro r _ _ u0 ht
    exact Wiener.LocalEnergy.Degenerate.initial_trace_time_dilation (PParabolic.euclideanBall r) 2 N L T hL u u0 ht
  · exact Wiener.LocalEnergy.Degenerate.initial_donor_time_dilation (PParabolic.euclideanBall 1) N L hN u
  · intro mu
    exact Wiener.LocalEnergy.Degenerate.receiver_order_time_dilation (PParabolic.euclideanBall 2) N L T mu hN hL u
end Wiener.LocalEnergy.Degenerate
