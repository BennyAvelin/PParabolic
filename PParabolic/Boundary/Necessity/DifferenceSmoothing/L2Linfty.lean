/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Comparison.DifferenceEnergy.PowerSource
public import PParabolic.Comparison.DifferenceEnergy.PowerTrace
public import PParabolic.Regularity.Power.DistributionPrimitive
public import PParabolic.Equation.Scaling.Physical
public import PParabolic.Boundary.Necessity.DifferenceSmoothing.L2Decay
public import PParabolic.FunctionSpaces.Sobolev.ZeroTraceLinear
public import PParabolic.Regularity.Moser.Iteration.PowerLimit
public import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.BackgroundSubcriticalMoment
public import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.BackgroundHighExponentGN
public import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.Moments
public import PParabolic.Regularity.Power.Terminal
public import PParabolic.Regularity.Moser.Cutoff.Time
public import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.BackgroundNash
public import PParabolic.Regularity.LocalEnergy.Weak.BoundedDifferenceSource
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.CellAverages
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology BigOperators ContDiff Convolution
namespace Wiener.Necessity

/-- A genuine lower-time cutoff derives both the later energy bound and the
full later dissipation integral from the original scalar distribution inequality. -/
private theorem exists_distribution_time_energy_constant :
    ∃ A : ℝ, 0 < A ∧ ∀ (s r T k : ℝ), s < r → r < T → 0 < k →
      ∀ (E G : ℝ → ℝ), IntegrableOn E (Ioo s T) → IntegrableOn G (Ioo s T) →
      (∃ B : ℝ, ∀ᵐ t ∂volume.restrict (Ioo s T), 0 ≤ E t ∧ E t ≤ B) →
      (∀ᵐ t ∂volume.restrict (Ioo s T), 0 ≤ G t) →
      (∀ eta : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) eta → HasCompactSupport eta →
        tsupport eta ⊆ Ioo s T → (∀ t, 0 ≤ eta t) →
        (∫ t in Ioo s T, -E t*deriv eta t+k*G t*eta t) ≤ 0) →
      (∀ᵐ t ∂volume.restrict (Ioo r T), E t ≤ A/(r-s)*(∫ z in Ioo s T, E z)) ∧
      (∫ t in Ioo r T, G t) ≤ A/(k*(r-s))*(∫ z in Ioo s T, E z) := by
  obtain ⟨K,hK,hKbound⟩ := PParabolic.Regularity.Internal.LocalEnergy.Moser.exists_transition_derivative_bound
  let A : ℝ := 2*(K+1)
  have hA : 0 < A := by dsimp only [A];positivity
  refine ⟨A,hA,?_⟩
  intro s r T k hsr hrT hk E G hE hG hEb hG0 hweak
  let nu := volume.restrict (Ioo s T)
  let rho := PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff s r
  let L : ℝ := A/(r-s)
  have hL : 0 < L := div_pos hA (sub_pos.mpr hsr)
  have hrho := PParabolic.Regularity.Internal.LocalEnergy.Moser.contDiff_bottomCutoff s r
  have hrhob (t : ℝ) : 0 ≤ rho t ∧ rho t ≤ 1 := PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff_bounds s r t
  have hdrho (t : ℝ) : |deriv rho t| ≤ L := by
    apply (PParabolic.Regularity.Internal.LocalEnergy.Moser.abs_deriv_bottomCutoff_le hsr hKbound t).trans
    exact div_le_div_of_nonneg_right (by dsimp only [A];linarith) (sub_nonneg.mpr hsr.le)
  obtain ⟨B,hB⟩ := hEb
  have hE0 : ∀ᵐ t ∂nu, 0 ≤ E t := hB.mono fun _ ht => ht.1
  have hiρE : Integrable (fun t => rho t*E t) nu :=
    hE.bdd_mul hrho.continuous.aestronglyMeasurable
      (Eventually.of_forall fun t => by rw [Real.norm_of_nonneg (hrhob t).1];exact (hrhob t).2)
  have hiρG : Integrable (fun t => rho t*G t) nu :=
    hG.bdd_mul hrho.continuous.aestronglyMeasurable
      (Eventually.of_forall fun t => by rw [Real.norm_of_nonneg (hrhob t).1];exact (hrhob t).2)
  have hiρdE : Integrable (fun t => deriv rho t*E t) nu :=
    hE.bdd_mul (hrho.continuous_deriv (by simp)).aestronglyMeasurable
      (Eventually.of_forall fun t => by simpa only [Real.norm_eq_abs] using hdrho t)
  have hiF : Integrable (fun t => k*(rho t*G t)-deriv rho t*E t) nu :=
    (hiρG.const_mul k).sub hiρdE
  have hcutbound : ∀ᵐ t ∂nu, ‖rho t*E t‖ ≤ B := by
    filter_upwards [hB] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (hrhob t).1 ht.1)]
    exact (mul_le_of_le_one_left ht.1 (hrhob t).2).trans ht.2
  have hrhozero {t : ℝ} (ht : t < (s+r)/2) : rho t = 0 :=
    PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff_zero hsr ht.le
  have hrhodzero {t : ℝ} (ht : t < (s+r)/2) : deriv rho t = 0 := by
    have heq : rho =ᶠ[𝓝 t] fun _ => (0:ℝ) := by
      filter_upwards [eventually_lt_nhds ht] with z hz
      exact hrhozero hz
    simpa only [deriv_const] using heq.deriv_eq
  have hzeroE : ∀ᵐ t ∂volume.restrict (Ioo s ((s+r)/2)), rho t*E t = 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [hrhozero ht.2,zero_mul]
  have hzeroF : ∀ᵐ t ∂volume.restrict (Ioo s ((s+r)/2)),
      k*(rho t*G t)-deriv rho t*E t = 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [hrhozero ht.2,hrhodzero ht.2,zero_mul,mul_zero,zero_mul,sub_zero]
  have hcutweak (eta : ℝ → ℝ) (heta : ContDiff ℝ (⊤ : ℕ∞) eta)
      (hceta : HasCompactSupport eta) (hseta : tsupport eta ⊆ Ioo s T)
      (heta0 : ∀ t, 0 ≤ eta t) :
      (∫ t in Ioo s T, (k*(rho t*G t)-deriv rho t*E t)*eta t) ≤
        ∫ t in Ioo s T, (rho t*E t)*deriv eta t := by
    have hw := hweak (fun t => rho t*eta t) (hrho.mul heta) hceta.mul_left
      ((tsupport_mul_subset_right : tsupport (fun t => rho t*eta t) ⊆ tsupport eta).trans hseta)
      (fun t => mul_nonneg (hrhob t).1 (heta0 t))
    have hi1 : Integrable (fun t => (rho t*E t)*deriv eta t) nu := by
      obtain ⟨C,hC⟩ := (heta.continuous_deriv (by simp)).norm.bddAbove_range_of_hasCompactSupport hceta.deriv.norm
      exact hiρE.mul_bdd (heta.continuous_deriv (by simp)).aestronglyMeasurable
        (Eventually.of_forall fun t => hC (mem_range_self t))
    have hi2 : Integrable (fun t => (k*(rho t*G t)-deriv rho t*E t)*eta t) nu := by
      obtain ⟨C,hC⟩ := heta.continuous.norm.bddAbove_range_of_hasCompactSupport hceta.norm
      exact hiF.mul_bdd heta.continuous.aestronglyMeasurable
        (Eventually.of_forall fun t => hC (mem_range_self t))
    have heq : (fun t => -E t*deriv (fun t => rho t*eta t) t+k*G t*(rho t*eta t)) =
        fun t => (k*(rho t*G t)-deriv rho t*E t)*eta t-(rho t*E t)*deriv eta t := by
      funext t
      rw [deriv_fun_mul (hrho.differentiable (by simp) t) (heta.differentiable (by simp) t)]
      ring
    rw [heq,integral_sub hi2 hi1] at hw
    exact sub_nonpos.mp hw
  have hterminal := PParabolic.Regularity.Internal.LocalEnergy.Power.ae_terminal_bound_of_distribution
    (hsr.trans hrT) (by linarith : s < (s+r)/2) hiρE.aestronglyMeasurable hcutbound
    hiF hzeroE hzeroF hcutweak
  have hiρGI : IntervalIntegrable (fun t => rho t*G t) volume s T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (hsr.trans hrT).le).mpr hiρG
  have hiρdEI : IntervalIntegrable (fun t => deriv rho t*E t) volume s T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (hsr.trans hrT).le).mpr hiρdE
  have hρG0 : ∀ᵐ t ∂nu, 0 ≤ rho t*G t := hG0.mono fun t ht => mul_nonneg (hrhob t).1 ht
  have hsub {t : ℝ} (ht : t ∈ Ioo s T) : Ioo s t ⊆ Ioo s T :=
    fun _ hz => ⟨hz.1,hz.2.trans ht.2⟩
  have hterm (t : ℝ) (ht : t ∈ Ioo s T)
      (hh : rho t*E t+(∫ z in s..t, k*(rho z*G z)-deriv rho z*E z) ≤ 0) :
      rho t*E t+k*(∫ z in s..t, rho z*G z) ≤ L*(∫ z in Ioo s T, E z) := by
    have hmem : t ∈ uIcc s T := by simpa only [uIcc_of_le (hsr.trans hrT).le] using Ioo_subset_Icc_self ht
    have hi1 := hiρGI.mono_set (uIcc_subset_uIcc_left hmem)
    have hi2 := hiρdEI.mono_set (uIcc_subset_uIcc_left hmem)
    rw [intervalIntegral.integral_sub (hi1.const_mul k) hi2,intervalIntegral.integral_const_mul] at hh
    have hiEsmall : Integrable E (volume.restrict (Ioo s t)) :=
      hE.mono_set (hsub ht)
    have hiRsmall : Integrable (fun z => deriv rho z*E z) (volume.restrict (Ioo s t)) :=
      hiρdE.mono_measure (Measure.restrict_mono (hsub ht) le_rfl)
    have hpoint : ∀ᵐ z ∂volume.restrict (Ioo s t), deriv rho z*E z ≤ L*E z := by
      filter_upwards [ae_mono (Measure.restrict_mono (hsub ht) le_rfl) hE0] with z hz
      exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hdrho z)) hz
    have hI := integral_mono_ae hiRsmall (hiEsmall.const_mul L) hpoint
    rw [integral_const_mul] at hI
    have hmono := setIntegral_mono_set hE hE0 (hsub ht).eventuallySubset
    have hR : (∫ z in s..t, deriv rho z*E z) ≤ L*(∫ z in Ioo s T, E z) := by
      rw [intervalIntegral.integral_of_le ht.1.le,integral_Ioc_eq_integral_Ioo]
      exact hI.trans (mul_le_mul_of_nonneg_left hmono hL.le)
    linarith only [hh,hR]
  have hmain : ∀ᵐ t ∂nu,
      rho t*E t+k*(∫ z in s..t, rho z*G z) ≤ L*(∫ z in Ioo s T, E z) := by
    filter_upwards [hterminal,ae_restrict_mem measurableSet_Ioo] with t ht htI
    exact hterm t htI ht
  have hgradseg (t : ℝ) (ht : t ∈ Ioo s T) : 0 ≤ ∫ z in s..t, rho z*G z := by
    rw [intervalIntegral.integral_of_le ht.1.le,integral_Ioc_eq_integral_Ioo]
    exact integral_nonneg_of_ae (ae_mono (Measure.restrict_mono (hsub ht) le_rfl) hρG0)
  constructor
  · have hsubr : Ioo r T ⊆ Ioo s T := fun _ ht => ⟨hsr.trans ht.1,ht.2⟩
    filter_upwards [ae_mono (Measure.restrict_mono hsubr le_rfl) hmain,
      ae_restrict_mem measurableSet_Ioo] with t ht htI
    have hrho1 : rho t = 1 := PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff_one hsr htI.1.le
    rw [hrho1,one_mul] at ht
    have hn := mul_nonneg hk.le (hgradseg t (hsubr htI))
    exact (le_add_of_nonneg_right hn).trans ht
  · have hint : ∀ᵐ t ∂nu, (∫ z in s..t, rho z*G z) ≤ L/k*(∫ z in Ioo s T, E z) := by
      filter_upwards [hmain,hE0] with t ht htE
      have hterm0 := mul_nonneg (hrhob t).1 htE
      have hh : k*(∫ z in s..t, rho z*G z) ≤ L*(∫ z in Ioo s T, E z) := by linarith only [ht,hterm0]
      have hh' : (∫ z in s..t, rho z*G z) ≤ (L*(∫ z in Ioo s T, E z))/k :=
        (le_div_iff₀ hk).mpr (by nlinarith only [hh])
      simpa only [div_mul_eq_mul_div] using hh'
    have hfull := PParabolic.Regularity.Internal.LocalEnergy.Power.integral_full_le_of_ae_initial_integral_le
      (hsr.trans hrT) hiρGI hint
    have hsmall : (∫ t in Ioo r T, G t) ≤ ∫ t in s..T, rho t*G t := by
      rw [intervalIntegral.integral_of_le (hsr.trans hrT).le,integral_Ioc_eq_integral_Ioo]
      calc
        _ = ∫ t in Ioo r T, rho t*G t := by
          apply integral_congr_ae
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          have hrho1 : rho t = 1 := PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff_one hsr ht.1.le
          rw [hrho1,one_mul]
        _ ≤ _ := setIntegral_mono_set hiρG hρG0
          (show Ioo r T ⊆ Ioo s T from fun _ ht => ⟨hsr.trans ht.1,ht.2⟩).eventuallySubset
    have heq : L/k = A/(k*(r-s)) := by dsimp only [L];rw [div_div,mul_comm (r-s) k]
    exact hsmall.trans (heq ▸ hfull)

end Wiener.Necessity

namespace Wiener.Necessity

/-- The literal powered difference has a uniform finite spatial moment from
the original range and genuine original L2 bounds. -/
private lemma difference_uniform_power_moment_bound {n : ℕ} (D : Set (PParabolic.Space n)) (b T : ℝ)
    (u v : PParabolic.Space n × ℝ → ℝ)
    (hL2 : ∃ C : ℝ, ∀ᵐ t ∂volume.restrict (Ioo b T),
      MemLp (fun x => u (x,t)) 2 (volume.restrict D) ∧
      MemLp (fun x => v (x,t)) 2 (volume.restrict D) ∧
      (∫ x in D, |u (x,t)|^2)+(∫ x in D, |v (x,t)|^2) ≤ C)
    (hbounded : ∃ B : ℝ, ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T,
      0 ≤ v y-u y ∧ v y-u y ≤ B)
    (ell : ℝ) (hell : 2 ≤ ell) :
    ∃ C : ℝ, ∀ᵐ t ∂volume.restrict (Ioo b T),
      Integrable (fun x => (v (x,t)-u (x,t))^ell) (volume.restrict D) ∧
      0 ≤ (∫ x in D, (v (x,t)-u (x,t))^ell) ∧
      (∫ x in D, (v (x,t)-u (x,t))^ell) ≤ C := by
  obtain ⟨B,hB⟩ := hbounded
  obtain ⟨C,hC⟩ := PParabolic.Comparison.Internal.difference_uniform_slice_square_bound D b T u v hL2
  have hbs : ∀ᵐ t ∂volume.restrict (Ioo b T), ∀ᵐ x ∂volume.restrict D,
      0 ≤ v (x,t)-u (x,t) ∧ v (x,t)-u (x,t) ≤ B :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hB)
  let A := (max 1 B)^(ell-2)
  have hA : 0 ≤ A := Real.rpow_nonneg (by positivity) _
  refine ⟨A*C,?_⟩
  filter_upwards [hbs,hC] with t ht h2t
  have hi := PParabolic.Comparison.Internal.Necessity.integrable_bounded_nonneg_power (volume.restrict D) _ h2t.1 B ell hell ht
  have hp : ∀ᵐ x ∂volume.restrict D,
      (v (x,t)-u (x,t))^ell ≤ A*(v (x,t)-u (x,t))^2 := by
    filter_upwards [ht] with x hx
    have he := Real.rpow_add_of_nonneg hx.1 (by norm_num : (0:ℝ) ≤ 2)
      (sub_nonneg.mpr hell)
    rw [show (2:ℝ)+(ell-2)=ell by ring,Real.rpow_two] at he
    rw [he,mul_comm A]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hx.1 (hx.2.trans (le_max_right 1 B)) (sub_nonneg.mpr hell))
      (sq_nonneg _)
  have hI := integral_mono_ae hi (h2t.1.integrable_sq.const_mul A) hp
  rw [integral_const_mul] at hI
  exact ⟨hi,integral_nonneg_of_ae (ht.mono fun x hx => Real.rpow_nonneg hx.1 ell),
    hI.trans (mul_le_mul_of_nonneg_left h2t.2 hA)⟩

/-- Bounded source differences have the actual zero-trace powered slices with
their literal physical gradients, on the same arbitrary original domain. -/
private lemma difference_power_zeroTrace_slices {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (b T : ℝ)
    (u v : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hbounded : ∃ B : ℝ, ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T,
      0 ≤ v y-u y ∧ v y-u y ≤ B)
    (htrace : ∀ᵐ t ∂volume.restrict (Ioo b T), ∃ w : PParabolic.FunctionSpaces.W10pFunction D p.q,
      (fun x => v (x,t)-u (x,t)) =ᵐ[volume.restrict D] w.toFun ∧
      (fun x i => (Gv (x,t)-Gu (x,t)) i) =ᵐ[volume.restrict D] w.grad)
    (ell : ℝ) (hell : 2 ≤ ell) :
    ∀ᵐ t ∂volume.restrict (Ioo b T), ∃ z : PParabolic.FunctionSpaces.W10pFunction D p.q,
      (fun x => (v (x,t)-u (x,t))^((ell+p.val-2)/p.val)) =ᵐ[volume.restrict D] z.toFun ∧
      (fun x => (((ell+p.val-2)/p.val)*
        (v (x,t)-u (x,t))^((ell+p.val-2)/p.val-1)) • (Gv (x,t)-Gu (x,t))) =ᵐ[volume.restrict D]
        fun x => PParabolic.HilbertVec.ofVec (z.grad x) := by
  let r : ℝ := (ell+p.val-2)/p.val
  have hr : 1 ≤ r := (le_div_iff₀ p.pos).mpr (by linarith only [hell])
  obtain ⟨B,hB⟩ := hbounded
  have hbs : ∀ᵐ t ∂volume.restrict (Ioo b T), ∀ᵐ x ∂volume.restrict D,
      0 ≤ v (x,t)-u (x,t) ∧ v (x,t)-u (x,t) ≤ B :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hB)
  obtain ⟨F,hF,hF0,⟨A,hA⟩,hagree⟩ := PParabolic.Comparison.Internal.Necessity.exists_bounded_power_extension r (max B 0) hr
  filter_upwards [hbs,htrace] with t ht htr
  obtain ⟨w,hwt,hwg⟩ := htr
  obtain ⟨z,hzv,hzg⟩ := PParabolic.Comparison.Internal.exists_w10p_comp_c1_open D hD p w F hF hF0 A hA
  have hwb : ∀ᵐ x ∂volume.restrict D, w.toFun x ∈ Icc 0 (max B 0) := by
    filter_upwards [ht,hwt] with x hx he
    rw [← he]
    exact ⟨hx.1,hx.2.trans (le_max_left B 0)⟩
  refine ⟨z,?_,?_⟩
  · filter_upwards [hwt,hwb] with x hx hb
    rw [hzv]
    change (v (x,t)-u (x,t))^r = F (w.toFun x)
    rw [hx,(hagree _ hb).1]
  · filter_upwards [hwt,hwg,hwb] with x hx hg hb
    rw [hzg]
    apply PiLp.ext
    intro i
    change (r*(v (x,t)-u (x,t))^(r-1))*(Gv (x,t)-Gu (x,t)) i =
      deriv F (w.toFun x)*w.grad x i
    rw [hx,(hagree _ hb).2,congrFun hg i]

/-- Full integrability of the literal powered gradient is derived from raw
energy using a compact time function equal to one on the original interval. -/
private lemma difference_power_gradient_integrable_full {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (b T : ℝ)
    (u v : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T u Gu)
    (hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T v Gv)
    (hbounded : ∃ B : ℝ, ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T,
      0 ≤ v y-u y ∧ v y-u y ≤ B) (ell : ℝ) (hell : 2 ≤ ell) :
    Integrable (fun y : PParabolic.Space n × ℝ =>
      ‖(((ell+p.val-2)/p.val)*(v y-u y)^((ell+p.val-2)/p.val-1)) • (Gv y-Gu y)‖^p.val)
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
  obtain ⟨eta,heta,hceta,_hs,_hb,heta1⟩ := PParabolic.Analysis.Internal.exists_smooth_compact_cutoff
    (isCompact_Icc : IsCompact (Icc b T)) isOpen_univ (subset_univ (Icc b T))
  have hi := PParabolic.Comparison.Internal.Necessity.difference_power_gradient_integrable p n D b T u v Gu Gv hu hv hbounded
    ell hell eta heta hceta
  have hmem : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, y.2 ∈ Ioo b T := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict]
    exact (ae_restrict_mem (hD.measurableSet.prod measurableSet_Ioo)).mono fun _ hy => hy.2
  apply hi.congr
  filter_upwards [hmem] with y hy
  rw [subset_of_mem_nhdsSet heta1 (Ioo_subset_Icc_self hy),one_mul]

end Wiener.Necessity

namespace Wiener.Necessity

private lemma difference_power_inverse_coefficient_bound
    {p cp ell : ℝ} (hp : 2 < p) (hcp : 0 < cp) (hell : 2 ≤ ell) :
    (cp*(ell*(ell-1)/(ell+p-2)^p))⁻¹ ≤
      (2*(p/2)^p/cp)*ell^(p-2) := by
  have he : 0 < ell := lt_of_lt_of_le (by norm_num) hell
  have hem : 0 < ell-1 := by linarith only [hell]
  have hp0 : 0 < p := lt_trans (by norm_num) hp
  have hs : 0 < ell+p-2 := by linarith only [hell,hp0]
  have hlin : ell+p-2 ≤ (p/2)*ell := by
    have h := mul_nonneg (sub_nonneg.mpr hp.le) (sub_nonneg.mpr hell)
    nlinarith only [h]
  have hpow : (ell+p-2)^p ≤ (p/2)^p*ell^p := by
    simpa only [Real.mul_rpow (div_nonneg hp0.le (by norm_num : (0 : ℝ) ≤ 2)) he.le] using
      Real.rpow_le_rpow hs.le hlin hp0.le
  have hden : ell^2/2 ≤ ell*(ell-1) := by nlinarith only [hell,sq_nonneg (ell-2)]
  have hcancel : ell^(p-2)*ell^2 = ell^p := by
    rw [← Real.rpow_natCast,← Real.rpow_add he]
    congr 1
    ring
  have hratio : (ell+p-2)^p/(ell*(ell-1)) ≤ 2*(p/2)^p*ell^(p-2) := by
    apply (div_le_iff₀ (mul_pos he hem)).mpr
    calc
      _ ≤ (p/2)^p*ell^p := hpow
      _ = (2*(p/2)^p*ell^(p-2))*(ell^2/2) := by rw [← hcancel];ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hden (by positivity)
  rw [mul_inv_rev,inv_div]
  have hh := mul_le_mul_of_nonneg_right hratio (inv_nonneg.mpr hcp.le)
  simpa only [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hh

/-- Exact original-data power window bounds with the source ell^(p-2)
cost. No testing, energy or Sobolev estimate is supplied as a premise. -/
private theorem exists_original_difference_power_window_constant
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (D : Set (PParabolic.Space n)) (_hD : IsOpen D)
      (b T : ℝ) (_hbt : b < T)
      (u v : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T u Gu →
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T v Gv →
      (∃ B : ℝ, ∀ᵐ t ∂volume.restrict (Ioo b T),
        MemLp (fun x => u (x,t)) 2 (volume.restrict D) ∧
        MemLp (fun x => v (x,t)) 2 (volume.restrict D) ∧
        (∫ x in D, |u (x,t)|^2)+(∫ x in D, |v (x,t)|^2) ≤ B) →
      (∃ B : ℝ, ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T,
        0 ≤ v y-u y ∧ v y-u y ≤ B) →
      (∀ᵐ t ∂volume.restrict (Ioo b T), ∃ w : PParabolic.FunctionSpaces.W10pFunction D p.q,
        (fun x => v (x,t)-u (x,t)) =ᵐ[volume.restrict D] w.toFun ∧
        (fun x i => (Gv (x,t)-Gu (x,t)) i) =ᵐ[volume.restrict D] w.grad) →
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T),
        (∀ y, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) y) →
        (∫ y, -(v y-u y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y+
          inner ℝ (PParabolic.Equation.pFlux p (Gv y)-PParabolic.Equation.pFlux p (Gu y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ≤ 0) →
      ∀ (ell s r : ℝ), 2 ≤ ell → b ≤ s → s < r → r < T →
      let I := ∫ y, (v y-u y)^ell ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s T
      (∀ᵐ t ∂volume.restrict (Ioo r T),
        (∫ x in D, (v (x,t)-u (x,t))^ell) ≤ K*ell^(p.val-2)/(r-s)*I) ∧
      (∫ y, ‖(((ell+p.val-2)/p.val)*(v y-u y)^((ell+p.val-2)/p.val-1)) •
        (Gv y-Gu y)‖^p.val ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D r T) ≤
          K*ell^(p.val-2)/(r-s)*I := by
  obtain ⟨A,hA,HA⟩ := exists_distribution_time_energy_constant
  obtain ⟨cp,hcp,HP⟩ := PParabolic.Comparison.Internal.Necessity.difference_power_source p hp
  let Bp : ℝ := 2*(p.val/2)^p.val/cp
  have hBp : 0 < Bp := div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (half_pos p.pos) _)) hcp
  let K : ℝ := A*(1+Bp)
  have hK : 0 < K := mul_pos hA (by positivity)
  refine ⟨K,hK,?_⟩
  intro n D hD b T hbt u v Gu Gv hu hv hL2 hbounded htrace hres ell s r hell hbs hsr hrT
  dsimp only
  let E := fun t : ℝ => ∫ x in D, (v (x,t)-u (x,t))^ell
  let G := fun t : ℝ => ∫ x in D,
    ‖(((ell+p.val-2)/p.val)*(v (x,t)-u (x,t))^((ell+p.val-2)/p.val-1)) •
      (Gv (x,t)-Gu (x,t))‖^p.val
  let k : ℝ := cp*(ell*(ell-1)/(ell+p.val-2)^p.val)
  have he : 0 < ell := lt_of_lt_of_le (by norm_num) hell
  have hem : 0 < ell-1 := by linarith only [hell]
  have hsump : 0 < ell+p.val-2 := by linarith only [hell,p.pos]
  have hk : 0 < k := mul_pos hcp (div_pos (mul_pos he hem) (Real.rpow_pos_of_pos hsump _))
  have hsub : Ioo s T ⊆ Ioo b T := fun _ ht => ⟨hbs.trans_lt ht.1,ht.2⟩
  have hiWp := PParabolic.Comparison.Internal.Necessity.difference_power_value_integrable p n D b T u v Gu Gv hu hv hL2 hbounded ell hell
  have hiGp := difference_power_gradient_integrable_full p D hD b T u v Gu Gv hu hv hbounded ell hell
  have hiEfull : IntegrableOn E (Ioo b T) := hiWp.integral_prod_right
  have hiGfull : IntegrableOn G (Ioo b T) := hiGp.integral_prod_right
  have hiE : IntegrableOn E (Ioo s T) := hiEfull.mono_set hsub
  have hiG : IntegrableOn G (Ioo s T) := hiGfull.mono_set hsub
  obtain ⟨B,hB⟩ := difference_uniform_power_moment_bound D b T u v hL2 hbounded ell hell
  have hBsub : ∀ᵐ t ∂volume.restrict (Ioo s T),
      Integrable (fun x => (v (x,t)-u (x,t))^ell) (volume.restrict D) ∧
      0 ≤ E t ∧ E t ≤ B := ae_mono (Measure.restrict_mono hsub le_rfl) hB
  have hEb : ∃ B : ℝ, ∀ᵐ t ∂volume.restrict (Ioo s T), 0 ≤ E t ∧ E t ≤ B :=
    ⟨B,hBsub.mono fun _ ht => ht.2⟩
  have hG0 : ∀ᵐ t ∂volume.restrict (Ioo s T), 0 ≤ G t :=
    Eventually.of_forall fun t => integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
  have hweak (eta : ℝ → ℝ) (heta : ContDiff ℝ (⊤ : ℕ∞) eta)
      (hceta : HasCompactSupport eta) (hseta : tsupport eta ⊆ Ioo s T)
      (heta0 : ∀ t, 0 ≤ eta t) :
      (∫ t in Ioo s T, -E t*deriv eta t+k*G t*eta t) ≤ 0 := by
    have hpw := (HP n D hD b T hbt u v Gu Gv hu hv hL2 hbounded htrace hres
      ell hell eta heta hceta (hseta.trans hsub) heta0).2.2
    have hfzero {t : ℝ} (ht : t ∉ Ioo s T) : -E t*deriv eta t+k*G t*eta t = 0 := by
      have hzero : eta t = 0 := image_eq_zero_of_notMem_tsupport fun h => ht (hseta h)
      have hd : deriv eta t = 0 := image_eq_zero_of_notMem_tsupport fun h => ht (hseta (tsupport_deriv_subset h))
      rw [hzero,hd,mul_zero,mul_zero,add_zero]
    have heqs : (∫ t in Ioo s T, -E t*deriv eta t+k*G t*eta t) =
        ∫ t, -E t*deriv eta t+k*G t*eta t :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => hfzero ht
    have heqb : (∫ t in Ioo b T, -E t*deriv eta t+k*G t*eta t) =
        ∫ t, -E t*deriv eta t+k*G t*eta t :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => hfzero fun hs => ht (hsub hs)
    have heqform : (fun t => -E t*deriv eta t+k*G t*eta t) =
        fun t => -E t*deriv eta t+k*eta t*G t := by funext t;ring
    rw [heqs,← heqb,heqform]
    exact hpw
  obtain ⟨hEbnd,hGbnd⟩ := HA s r T k hsr hrT hk E G hiE hiG hEb hG0 hweak
  let I : ℝ := ∫ y, (v y-u y)^ell ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s T
  have hIeq : (∫ z in Ioo s T, E z) = I := by
    exact (integral_prod_symm _ (hiWp.mono_measure
      (Measure.prod_mono le_rfl (Measure.restrict_mono hsub le_rfl)))).symm
  rw [hIeq] at hEbnd hGbnd
  have hI0 : 0 ≤ I := by
    obtain ⟨B0,hB0⟩ := hbounded
    apply integral_nonneg_of_ae
    have hle : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s T ≤ PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T :=
      Measure.prod_mono le_rfl (Measure.restrict_mono hsub le_rfl)
    have hBsub : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s T,
        0 ≤ v y-u y ∧ v y-u y ≤ B0 := ae_mono hle hB0
    exact hBsub.mono fun _ ht => Real.rpow_nonneg ht.1 ell
  have helpow : 1 ≤ ell^(p.val-2) := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 1)
      (by linarith only [hell] : 1 ≤ ell) (sub_nonneg.mpr hp.le)
  have hAK : A ≤ K := by dsimp only [K];nlinarith only [hA,hBp]
  have hABK : A*Bp ≤ K := by dsimp only [K];linarith only [hA]
  have hcoeffE : A/(r-s) ≤ K*ell^(p.val-2)/(r-s) := by
    apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr hsr.le)
    exact hAK.trans (le_mul_of_one_le_right hK.le helpow)
  have hkinv := difference_power_inverse_coefficient_bound hp hcp hell
  change k⁻¹ ≤ Bp*ell^(p.val-2) at hkinv
  have hcoeffG : A/(k*(r-s)) ≤ K*ell^(p.val-2)/(r-s) := by
    have hmul : A*k⁻¹ ≤ (A*Bp)*ell^(p.val-2) := by
      calc
        _ ≤ A*(Bp*ell^(p.val-2)) := mul_le_mul_of_nonneg_left hkinv hA.le
        _ = _ := by ring
    have hmul' := hmul.trans (mul_le_mul_of_nonneg_right hABK (Real.rpow_nonneg he.le _))
    have heq1 : A/(k*(r-s)) = (A*k⁻¹)/(r-s) := by simp only [div_eq_mul_inv,mul_inv_rev];ring
    rw [heq1]
    exact div_le_div_of_nonneg_right hmul' (sub_nonneg.mpr hsr.le)
  constructor
  · exact hEbnd.mono fun _ ht => ht.trans (mul_le_mul_of_nonneg_right hcoeffE hI0)
  · have heqG : (∫ y, ‖(((ell+p.val-2)/p.val)*(v y-u y)^((ell+p.val-2)/p.val-1)) •
          (Gv y-Gu y)‖^p.val ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D r T) = ∫ t in Ioo r T, G t := by
      exact integral_prod_symm _ (hiGp.mono_measure
        (Measure.prod_mono le_rfl (Measure.restrict_mono
          (show Ioo r T ⊆ Ioo b T from fun _ ht => ⟨(hbs.trans_lt hsr).trans ht.1,ht.2⟩) le_rfl)))
    rw [heqG]
    exact hGbnd.trans (mul_le_mul_of_nonneg_right hcoeffG hI0)

end Wiener.Necessity

namespace Wiener.Necessity

/-- The same structural spatial constant works at every source iteration power. -/
private theorem exists_zeroTrace_power_spatial_gain_constant
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : Set (PParabolic.Space n)), IsOpen D →
      ∀ ell : ℝ, 2 ≤ ell →
      ∀ (f : PParabolic.Space n → ℝ) (g : PParabolic.Space n → PParabolic.HilbertVec n),
      (∀ᵐ x ∂volume.restrict D, 0 ≤ f x) →
      (∃ z : PParabolic.FunctionSpaces.W10pFunction D p.q,
        (fun x => (f x)^((ell+p.val-2)/p.val)) =ᵐ[volume.restrict D] z.toFun ∧
        g =ᵐ[volume.restrict D] fun x => PParabolic.HilbertVec.ofVec (z.grad x)) →
      Integrable (fun x => (f x)^ell) (volume.restrict D) →
      Integrable (fun x => (f x)^((1+p.val/(n:ℝ))*ell+p.val-2)) (volume.restrict D) →
      Integrable (fun x => ‖g x‖^p.val) (volume.restrict D) →
      (∫ x in D, (f x)^((1+p.val/(n:ℝ))*ell+p.val-2)) ≤
        C*(∫ x in D, ‖g x‖^p.val)*(∫ x in D, (f x)^ell)^(p.val/(n:ℝ)) := by
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have H : ∃ C : ℝ≥0, 0 < C ∧ ∀ (D : Set (PParabolic.Space n)), IsOpen D →
      ∀ d : ℝ, 1 ≤ d → d ≤ p.val → ∀ z : PParabolic.FunctionSpaces.W10pFunction D p.q,
      MemLp z.toFun (ENNReal.ofReal d) (volume.restrict D) →
      (∫⁻ x in D, ‖z.toFun x‖ₑ^(p.val+p.val*d/(n:ℝ))) ≤
        (C:ℝ≥0∞)*(∫⁻ x in D, ‖PParabolic.HilbertVec.ofVec (z.grad x)‖ₑ^p.val)*
        (∫⁻ x in D, ‖z.toFun x‖ₑ^d)^(p.val/(n:ℝ)) := by
    by_cases hpn : p.val < (n:ℝ)
    · obtain ⟨C,hC,HC⟩ := PParabolic.FunctionSpaces.Internal.exists_zeroTrace_subcritical_spatial_moment_constant hn p hpn
      exact ⟨C,hC,fun D hD d hd _ z hz => (HC D hD d (lt_of_lt_of_le zero_lt_one hd) z hz).2⟩
    · obtain ⟨C,hC,HC⟩ := PParabolic.FunctionSpaces.Internal.exists_zeroTrace_highExponent_gn_constant hn p (le_of_not_gt hpn)
      exact ⟨C,hC,fun D hD d hd hdp z hz => (HC d hd hdp D hD z hz).2⟩
  obtain ⟨C,hC,HC⟩ := H
  refine ⟨C,hC,?_⟩
  intro D hD ell hell f g hf0 htr hiell hinext hig
  obtain ⟨z,hz,hgz⟩ := htr
  let r : ℝ := (ell+p.val-2)/p.val
  let d : ℝ := ell/r
  let q : ℝ := (1+p.val/(n:ℝ))*ell+p.val-2
  have he : 0 < ell := lt_of_lt_of_le (by norm_num) hell
  have hr1 : 1 ≤ r := (le_div_iff₀ p.pos).mpr (by linarith only [hell])
  have hr : 0 < r := zero_lt_one.trans_le hr1
  have hd1 : 1 ≤ d := (le_div_iff₀ hr).mpr (by
    rw [one_mul]
    dsimp [r]
    apply (div_le_iff₀ p.pos).mpr
    have hh := mul_nonneg (by linarith only [hp] : 0 ≤ p.val-1)
      (by linarith only [hell] : 0 ≤ ell-1)
    nlinarith only [hh])
  have hdp : d ≤ p.val := (div_le_iff₀ hr).mpr (by dsimp [r];field_simp;linarith only [hp])
  have hd : 0 < d := zero_lt_one.trans_le hd1
  have hrd : r*d = ell := by dsimp [d];field_simp
  have hrq : r*(p.val+p.val*d/(n:ℝ)) = q := by
    calc
      _ = r*p.val+(r*d)*p.val/(n:ℝ) := by ring
      _ = q := by rw [hrd];dsimp [r,q];field_simp;ring
  have hmoment (a : ℝ) (ha : 0 ≤ a) :
      (∫⁻ x in D, ‖z.toFun x‖ₑ^a) = ∫⁻ x in D, ENNReal.ofReal ((f x)^(r*a)) := by
    apply lintegral_congr_ae
    filter_upwards [hf0,hz] with x hx heq
    rw [← heq,Real.enorm_eq_ofReal (Real.rpow_nonneg hx r),
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hx r) ha]
    rw [← Real.rpow_mul hx]
  have hm : (∫⁻ x in D, ‖z.toFun x‖ₑ^d) = ENNReal.ofReal (∫ x in D, (f x)^ell) := by
    rw [hmoment d hd.le,hrd]
    exact (ofReal_integral_eq_lintegral_ofReal hiell (hf0.mono fun _ hx => Real.rpow_nonneg hx _)).symm
  have hzmem : MemLp z.toFun (ENNReal.ofReal d) (volume.restrict D) := by
    apply (memLp_iff_eLpNorm_of_ne_zero (ENNReal.ofReal_pos.mpr hd).ne').2
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hd).ne'
      ENNReal.ofReal_ne_top z.memLp.aestronglyMeasurable, ENNReal.toReal_ofReal hd.le, hm]
    exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hd.le) ENNReal.ofReal_ne_top
  have hi := HC D hD d hd1 hdp z hzmem
  have hnex : (∫⁻ x in D, ‖z.toFun x‖ₑ^(p.val+p.val*d/(n:ℝ))) =
      ENNReal.ofReal (∫ x in D, (f x)^q) := by
    rw [hmoment _ (by positivity),hrq]
    exact (ofReal_integral_eq_lintegral_ofReal hinext (hf0.mono fun _ hx => Real.rpow_nonneg hx _)).symm
  have hgr : (∫⁻ x in D, ‖PParabolic.HilbertVec.ofVec (z.grad x)‖ₑ^p.val) =
      ENNReal.ofReal (∫ x in D, ‖g x‖^p.val) := by
    rw [← PParabolic.FunctionSpaces.Internal.lintegral_gradient_rpow_eq_ofReal_integral (volume.restrict D) g p.val p.pos.le hig]
    exact lintegral_congr_ae (hgz.mono fun x hx => by change ‖PParabolic.HilbertVec.ofVec (z.grad x)‖ₑ^p.val = ‖g x‖ₑ^p.val;rw [hx])
  rw [hnex,hgr,hm] at hi
  have hI0 : 0 ≤ ∫ x in D, (f x)^ell := integral_nonneg_of_ae (hf0.mono fun _ hx => Real.rpow_nonneg hx _)
  have hJ0 : 0 ≤ ∫ x in D, (f x)^q := integral_nonneg_of_ae (hf0.mono fun _ hx => Real.rpow_nonneg hx _)
  have hG0 : 0 ≤ ∫ x in D, ‖g x‖^p.val := integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
  have hi' := ENNReal.toReal_mono (by finiteness) hi
  simpa only [ENNReal.toReal_mul,ENNReal.coe_toReal,ENNReal.toReal_ofReal hJ0,
    ENNReal.toReal_ofReal hG0,← ENNReal.toReal_rpow,ENNReal.toReal_ofReal hI0] using hi'

end Wiener.Necessity

namespace Wiener.Necessity

private theorem exists_original_difference_power_gain_constant
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : Set (PParabolic.Space n)) (_hD : IsOpen D)
      (b T : ℝ) (_hbt : b < T)
      (u v : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T u Gu →
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T v Gv →
      (∃ B : ℝ, ∀ᵐ t ∂volume.restrict (Ioo b T),
        MemLp (fun x => u (x,t)) 2 (volume.restrict D) ∧
        MemLp (fun x => v (x,t)) 2 (volume.restrict D) ∧
        (∫ x in D, |u (x,t)|^2)+(∫ x in D, |v (x,t)|^2) ≤ B) →
      (∃ B : ℝ, ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T,
        0 ≤ v y-u y ∧ v y-u y ≤ B) →
      (∀ᵐ t ∂volume.restrict (Ioo b T), ∃ w : PParabolic.FunctionSpaces.W10pFunction D p.q,
        (fun x => v (x,t)-u (x,t)) =ᵐ[volume.restrict D] w.toFun ∧
        (fun x i => (Gv (x,t)-Gu (x,t)) i) =ᵐ[volume.restrict D] w.grad) →
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T),
        (∀ y, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) y) →
        (∫ y, -(v y-u y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y+
          inner ℝ (PParabolic.Equation.pFlux p (Gv y)-PParabolic.Equation.pFlux p (Gu y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ≤ 0) →
      ∀ (ell s r : ℝ), 2 ≤ ell → b ≤ s → s < r → r < T →
      (∫ y, (v y-u y)^((1+p.val/(n:ℝ))*ell+p.val-2)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D r T) ≤
        C*(ell^(p.val-2)/(r-s)*
          (∫ y, (v y-u y)^ell ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s T))^(1+p.val/(n:ℝ)) := by
  obtain ⟨K,hK,HK⟩ := exists_original_difference_power_window_constant p hp
  obtain ⟨Cs,hCs,HS⟩ := exists_zeroTrace_power_spatial_gain_constant hn p hp
  let theta : ℝ := p.val/(n:ℝ)
  let kappa : ℝ := 1+theta
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have htheta : 0 < theta := div_pos p.pos hn0
  refine ⟨Cs*K^kappa,mul_pos hCs (Real.rpow_pos_of_pos hK _),?_⟩
  intro D hD b T hbt u v Gu Gv hu hv hL2 hb htrace hres ell s r hell hbs hsr hrT
  let q : ℝ := (1+p.val/(n:ℝ))*ell+p.val-2
  let E := fun t : ℝ => ∫ x in D, (v (x,t)-u (x,t))^ell
  let G := fun t : ℝ => ∫ x in D,
    ‖(((ell+p.val-2)/p.val)*(v (x,t)-u (x,t))^((ell+p.val-2)/p.val-1)) •
      (Gv (x,t)-Gu (x,t))‖^p.val
  let I : ℝ := ∫ y, (v y-u y)^ell ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s T
  let H : ℝ := ell^(p.val-2)/(r-s)*I
  let A : ℝ := K*H
  have hq : 2 ≤ q := by
    have ht : 0 ≤ (p.val/(n:ℝ))*ell := mul_nonneg htheta.le (by linarith only [hell])
    dsimp [q];nlinarith only [ht,hell,hp]
  have hsub : Ioo r T ⊆ Ioo b T := fun _ ht => ⟨(hbs.trans_lt hsr).trans ht.1,ht.2⟩
  have hprod : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D r T ≤ PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T :=
    Measure.prod_mono le_rfl (Measure.restrict_mono hsub le_rfl)
  have hiEfull := PParabolic.Comparison.Internal.Necessity.difference_power_value_integrable p n D b T u v Gu Gv hu hv hL2 hb ell hell
  have hiQfull := PParabolic.Comparison.Internal.Necessity.difference_power_value_integrable p n D b T u v Gu Gv hu hv hL2 hb q hq
  have hiGfull := difference_power_gradient_integrable_full p D hD b T u v Gu Gv hu hv hb ell hell
  have hiQ := hiQfull.mono_measure hprod
  have hiG := hiGfull.mono_measure hprod
  have hiQt : IntegrableOn (fun t => ∫ x in D, (v (x,t)-u (x,t))^q) (Ioo r T) := hiQ.integral_prod_right
  have hiGt : IntegrableOn G (Ioo r T) := hiG.integral_prod_right
  have hb0 := hb
  obtain ⟨B,hB⟩ := hb
  have hBsp : ∀ᵐ t ∂volume.restrict (Ioo b T), ∀ᵐ x ∂volume.restrict D,
      0 ≤ v (x,t)-u (x,t) := by
    have h := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hB)
    exact h.mono fun _ ht => ht.mono fun _ hx => hx.1
  have hBsub : ∀ᵐ t ∂volume.restrict (Ioo r T), ∀ᵐ x ∂volume.restrict D,
      0 ≤ v (x,t)-u (x,t) := ae_mono (Measure.restrict_mono hsub le_rfl) hBsp
  have htrfull := difference_power_zeroTrace_slices p D hD b T u v Gu Gv hb0 htrace ell hell
  have htr : ∀ᵐ t ∂volume.restrict (Ioo r T), ∃ z : PParabolic.FunctionSpaces.W10pFunction D p.q,
      (fun x => (v (x,t)-u (x,t))^((ell+p.val-2)/p.val)) =ᵐ[volume.restrict D] z.toFun ∧
      (fun x => (((ell+p.val-2)/p.val)*(v (x,t)-u (x,t))^((ell+p.val-2)/p.val-1)) •
        (Gv (x,t)-Gu (x,t))) =ᵐ[volume.restrict D] fun x => PParabolic.HilbertVec.ofVec (z.grad x) :=
    ae_mono (Measure.restrict_mono hsub le_rfl) htrfull
  obtain ⟨hEbd,hGbd⟩ := HK n D hD b T hbt u v Gu Gv hu hv hL2 hb0 htrace hres ell s r hell hbs hsr hrT
  have hAeq : K*ell^(p.val-2)/(r-s)*I = A := by dsimp [A,H];ring
  change (∀ᵐ t ∂volume.restrict (Ioo r T), E t ≤ K*ell^(p.val-2)/(r-s)*I) at hEbd
  rw [hAeq] at hEbd
  change (∫ y, ‖(((ell+p.val-2)/p.val)*(v y-u y)^((ell+p.val-2)/p.val-1)) •
    (Gv y-Gu y)‖^p.val ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D r T) ≤ K*ell^(p.val-2)/(r-s)*I at hGbd
  rw [hAeq] at hGbd
  have hI0 : 0 ≤ I := by
    apply integral_nonneg_of_ae
    have hprod' : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s T ≤ PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T :=
      Measure.prod_mono le_rfl (Measure.restrict_mono (show Ioo s T ⊆ Ioo b T from fun _ ht => ⟨hbs.trans_lt ht.1,ht.2⟩) le_rfl)
    have hb' : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s T, 0 ≤ v y-u y ∧ v y-u y ≤ B := ae_mono hprod' hB
    exact hb'.mono fun _ hx => Real.rpow_nonneg hx.1 _
  have hH : 0 ≤ H := mul_nonneg (div_nonneg (Real.rpow_nonneg (by linarith only [hell]) _) (sub_nonneg.mpr hsr.le)) hI0
  have hA : 0 ≤ A := mul_nonneg hK.le hH
  have hpoint : ∀ᵐ t ∂volume.restrict (Ioo r T),
      (∫ x in D, (v (x,t)-u (x,t))^q) ≤ (Cs*A^theta)*G t := by
    have hiEs := (hiEfull.mono_measure hprod).prod_left_ae
    have hiQs := hiQ.prod_left_ae
    have hiGs := hiG.prod_left_ae
    filter_upwards [hBsub,htr,hEbd,hiEs,hiQs,hiGs] with t ht hzt hEt hiet hiqt higt
    have hs := HS D hD ell hell (fun x => v (x,t)-u (x,t))
      (fun x => (((ell+p.val-2)/p.val)*(v (x,t)-u (x,t))^((ell+p.val-2)/p.val-1)) •
        (Gv (x,t)-Gu (x,t))) ht hzt hiet hiqt higt
    have hE0 : 0 ≤ E t := integral_nonneg_of_ae (ht.mono fun _ hx => Real.rpow_nonneg hx _)
    have hG0 : 0 ≤ G t := integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
    calc
      _ ≤ Cs*G t*(E t)^theta := hs
      _ ≤ Cs*G t*A^theta := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hE0 hEt htheta.le) (mul_nonneg hCs.le hG0)
      _ = _ := by ring
  have hint := integral_mono_ae hiQt (hiGt.const_mul (Cs*A^theta)) hpoint
  rw [integral_const_mul] at hint
  have hGbd' : (∫ t in Ioo r T, G t) ≤ A := by
    rw [← integral_prod_symm _ hiG]
    exact hGbd
  have hIeq : (∫ t in Ioo r T, ∫ x in D, (v (x,t)-u (x,t))^q) =
      ∫ y, (v y-u y)^q ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D r T := (integral_prod_symm _ hiQ).symm
  rw [hIeq] at hint
  calc
    _ ≤ (Cs*A^theta)*(∫ t in Ioo r T, G t) := hint
    _ ≤ (Cs*A^theta)*A := mul_le_mul_of_nonneg_left hGbd' (by positivity)
    _ = (Cs*K^kappa)*H^kappa := by
      rw [show A = K*H from rfl,Real.mul_rpow hK.le hH]
      have hKpow : K^kappa = K^theta*K := by
        dsimp [kappa];rw [add_comm,Real.rpow_add hK,Real.rpow_one]
      have hHpow : H^kappa = H^theta*H := by
        dsimp [kappa];rw [add_comm,Real.rpow_add_of_nonneg hH htheta.le zero_le_one,Real.rpow_one]
      rw [hKpow,hHpow]
      ring

end Wiener.Necessity

namespace Wiener.Necessity

private theorem ae_le_exp_of_nonneg_log_integral_envelope
    {X : Type*} [MeasurableSpace X] {mu : Measure X}
    {nu : ℕ → Measure X} {f : X → ℝ} {m B : ℕ → ℝ} {L : ℝ}
    (hmeas : AEStronglyMeasurable f mu)
    (hsub : ∀ j, mu ≤ nu j)
    (hf : ∀ j, ∀ᵐ x ∂nu j, 0 ≤ f x)
    (hbase : Integrable (fun x => (f x)^2) mu)
    (hint : ∀ j, Integrable (fun x => (f x)^(m j)) (nu j))
    (hmpos : ∀ j, 0 < m j)
    (hmtop : Tendsto m atTop atTop)
    (hbound : ∀ᶠ j in atTop,
      Real.log (∫ x, (f x)^(m j) ∂nu j)/m j ≤ B j)
    (hB : Tendsto B atTop (𝓝 L)) :
    ∀ᵐ x ∂mu, f x ≤ Real.exp L := by
  apply eventually_le_const_iff_forall_gt_eventually_lt_const.mpr
  intro c hc
  have hcpos : 0 < c := lt_trans (Real.exp_pos L) hc
  rw [ae_iff]
  by_contra hmass
  let E : Set X := {x | c ≤ f x}
  have hE : NullMeasurableSet E mu :=
    nullMeasurableSet_le aemeasurable_const hmeas.aemeasurable
  have hE0 : mu E ≠ 0 := by
    simpa only [E, not_lt] using hmass
  have hEfin : mu E < ⊤ := by
    apply lt_of_le_of_lt (measure_mono (show E ⊆ {x | c^2 ≤ (f x)^2} from ?_))
      (hbase.measure_ge_lt_top (sq_pos_of_pos hcpos))
    intro x hx
    exact (sq_le_sq₀ hcpos.le (hcpos.le.trans hx)).mpr hx
  have : IsFiniteMeasure (mu.restrict E) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hEfin⟩
  have hmasspos : 0 < mu.real E :=
    ENNReal.toReal_pos hE0 hEfin.ne
  have hlower (j : ℕ) : c^(m j) * mu.real E ≤ ∫ x, (f x)^(m j) ∂nu j := by
    have hle : (mu.restrict E) ≤ nu j := le_trans Measure.restrict_le_self (hsub j)
    have hi := (hint j).mono_measure hle
    have hconst := integral_mono_ae (integrable_const (c^(m j))) hi
      ((ae_restrict_mem₀ hE).mono fun x hx =>
        Real.rpow_le_rpow hcpos.le hx (hmpos j).le)
    have hnonneg : 0 ≤ᵐ[nu j] (fun x => (f x)^(m j)) :=
      (hf j).mono fun x hx => Real.rpow_nonneg hx _
    have hmono := integral_mono_measure hle hnonneg (hint j)
    have hconst' : c^(m j) * mu.real E ≤ ∫ x, (f x)^(m j) ∂mu.restrict E := by
      simpa only [integral_const, Measure.real, Measure.restrict_apply_univ,
        smul_eq_mul, mul_comm] using hconst
    exact hconst'.trans hmono
  have hlog (j : ℕ) : Real.log c + Real.log (mu.real E)/m j ≤
      Real.log (∫ x, (f x)^(m j) ∂nu j)/m j := by
    have h := Real.log_le_log
      (mul_pos (Real.rpow_pos_of_pos hcpos _) hmasspos) (hlower j)
    rw [Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos hcpos _)) hmasspos.ne',
      Real.log_rpow hcpos] at h
    have hd := div_le_div_of_nonneg_right h (hmpos j).le
    have heq : Real.log c + Real.log (mu.real E)/m j =
        (m j*Real.log c + Real.log (mu.real E))/m j := by
      field_simp [(hmpos j).ne']
    rw [heq]
    exact hd
  have hzero : Tendsto (fun j => Real.log (mu.real E)/m j) atTop (𝓝 (0 : ℝ)) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hmtop) :
        Tendsto (fun j => Real.log (mu.real E)*(m j)⁻¹) atTop
          (𝓝 (Real.log (mu.real E)*0)))
  have hlim : Real.log c ≤ L := by
    apply le_of_tendsto_of_tendsto
      (show Tendsto (fun j => Real.log c+Real.log (mu.real E)/m j) atTop
        (𝓝 (Real.log c)) by simpa only [add_zero] using hzero.const_add (Real.log c)) hB
    exact hbound.mono fun j hj => (hlog j).trans hj
  have hlt : L < Real.log c := by
    simpa only [Real.log_exp] using
      (Real.log_lt_log (Real.exp_pos L) hc)
  exact (not_lt_of_ge hlim) hlt


end Wiener.Necessity

namespace Wiener.Necessity
open LocalEnergy.Moser.Iteration

/-- Convergence of the literal source affine-power recurrence, including zero
moments through max 1. The result supplies an envelope for the actual moments. -/
private theorem source_power_recurrence_envelope
    {a p rstar C : ℝ} (ha : 1 < a) (hp : 2 < p)
    (hrstar : rstar ≤ 0) (hC : 1 ≤ C) (E : ℕ → ℝ)
    (hE0 : E 0 ≤ 1) (hEnn : ∀ j, 0 ≤ E j)
    (hstep : ∀ j, E (j+1) ≤
      (C*(2:ℝ)^j*(PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.affineExponent a 2 rstar j)^(p-2))^a*(E j)^a) :
    ∃ B : ℕ → ℝ,
      (∀ j, Real.log (E j)/PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.affineExponent a 2 rstar j ≤ B j) ∧
      Tendsto B atTop (𝓝 (((Real.log C+(p-2)*Real.log (2-rstar))*a/(a-1)+
        (Real.log 2+(p-2)*Real.log a)*a/(a-1)^2)/(2-rstar))) := by
  let m := PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.affineExponent a 2 rstar
  let X : ℕ → ℝ := fun j => max 1 (E j)
  let U : ℝ := Real.log C+(p-2)*Real.log (2-rstar)
  let V : ℝ := Real.log 2+(p-2)*Real.log a
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hmstar : rstar < 2 := lt_of_le_of_lt hrstar (by norm_num)
  have hmb : 0 < 2-rstar := sub_pos.mpr hmstar
  have hm2 (j : ℕ) : 2 ≤ m j := PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.affineExponent_ge_initial ha.le hmstar.le j
  have hmp (j : ℕ) : 0 < m j := lt_of_lt_of_le (by norm_num) (hm2 j)
  have hX1 (j : ℕ) : 1 ≤ X j := le_max_left _ _
  have hXp (j : ℕ) : 0 < X j := zero_lt_one.trans_le (hX1 j)
  have hc (j : ℕ) : 1 ≤ C*2^j*(m j)^(p-2) := by
    have hm1 : 1 ≤ (m j)^(p-2) := Real.one_le_rpow (by linarith only [hm2 j]) (sub_nonneg.mpr hp.le)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (by norm_num))) hm1
  have hlogcost (j : ℕ) : Real.log (C*2^j*(m j)^(p-2)) ≤ U+(j:ℝ)*V := by
    have hmup : m j ≤ a^j*(2-rstar) := by dsimp [m,PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.affineExponent];linarith only [hrstar]
    have hlm := Real.log_le_log (hmp j) hmup
    rw [Real.log_mul (pow_pos ha0 j).ne' hmb.ne',Real.log_pow] at hlm
    rw [Real.log_mul (mul_pos (zero_lt_one.trans_le hC) (pow_pos (by norm_num) j)).ne'
      (Real.rpow_pos_of_pos (hmp j) _).ne',
      Real.log_mul (zero_lt_one.trans_le hC).ne' (by positivity),Real.log_pow,
      Real.log_rpow (hmp j)]
    have h := mul_le_mul_of_nonneg_left hlm (sub_nonneg.mpr hp.le)
    dsimp [U,V]
    nlinarith only [h]
  have hXstep (j : ℕ) : X (j+1) ≤
      (C*2^j*(m j)^(p-2))^a*(X j)^a := by
    apply max_le
    · exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (hc j) ha0.le) (Real.one_le_rpow (hX1 j) ha0.le)
    · exact (hstep j).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (hEnn j) (le_max_right _ _) ha0.le) (Real.rpow_nonneg (zero_lt_one.trans_le (hc j)).le a))
  have hlogstep (j : ℕ) : Real.log (X (j+1)) ≤ a*Real.log (X j)+a*(U+(j:ℝ)*V) := by
    have h := Real.log_le_log (hXp (j+1)) (hXstep j)
    rw [Real.log_mul (Real.rpow_pos_of_pos (zero_lt_one.trans_le (hc j)) _).ne'
      (Real.rpow_pos_of_pos (hXp j) _).ne',
      Real.log_rpow (zero_lt_one.trans_le (hc j)),Real.log_rpow (hXp j)] at h
    have hcost := mul_le_mul_of_nonneg_left (hlogcost j) ha0.le
    linarith only [h,hcost]
  have hsum := PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.hasSum_affine_log_cost ha U V
  obtain ⟨B,hB,hlim⟩ := PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.log_recurrence_envelope ha hmstar hmp (x := fun j => Real.log (X j)) hlogstep hsum.summable
  refine ⟨B,?_,?_⟩
  · intro j
    by_cases he : E j = 0
    · rw [he,Real.log_zero,zero_div]
      have hXlog : 0 ≤ Real.log (X j) := Real.log_nonneg (hX1 j)
      exact (div_nonneg hXlog (hmp j).le).trans (hB j)
    · exact (div_le_div_of_nonneg_right (Real.log_le_log (lt_of_le_of_ne (hEnn j) (Ne.symm he))
        (le_max_right _ _)) (hmp j).le).trans (hB j)
  · have hX0 : X 0 = 1 := max_eq_left hE0
    simpa only [hX0,Real.log_one,zero_add,hsum.tsum_eq] using hlim

end Wiener.Necessity

namespace Wiener.Necessity
open LocalEnergy.Moser.Iteration

/-- Literal time levels used in the source's unit-interval iteration. -/
@[expose] def _root_.PParabolic.Boundary.Internal.Necessity.differenceIterationTime (j : ℕ) : ℝ := (1-(1/2:ℝ)^j)/2

lemma _root_.PParabolic.Boundary.Internal.Necessity.differenceIterationTime_properties (j : ℕ) :
    0 ≤ PParabolic.Boundary.Internal.Necessity.differenceIterationTime j ∧ PParabolic.Boundary.Internal.Necessity.differenceIterationTime j < 1/2 ∧
    PParabolic.Boundary.Internal.Necessity.differenceIterationTime j < PParabolic.Boundary.Internal.Necessity.differenceIterationTime (j+1) ∧
    (PParabolic.Boundary.Internal.Necessity.differenceIterationTime (j+1)-PParabolic.Boundary.Internal.Necessity.differenceIterationTime j)⁻¹ = 4*2^j := by
  have hp : 0 < (1/2:ℝ)^j := pow_pos (by norm_num) j
  have hle : (1/2:ℝ)^j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hg : PParabolic.Boundary.Internal.Necessity.differenceIterationTime (j+1)-PParabolic.Boundary.Internal.Necessity.differenceIterationTime j = (1/2:ℝ)^j/4 := by
    dsimp [PParabolic.Boundary.Internal.Necessity.differenceIterationTime];rw [pow_succ];ring
  refine ⟨by dsimp [PParabolic.Boundary.Internal.Necessity.differenceIterationTime];linarith only [hle],
    by dsimp [PParabolic.Boundary.Internal.Necessity.differenceIterationTime];linarith only [hp],
    sub_pos.mp (hg ▸ div_pos hp (by norm_num)),?_⟩
  rw [hg,inv_div,one_div_pow,div_div_eq_mul_div,div_one]

private theorem exists_original_difference_unit_bound
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : Set (PParabolic.Space n)) (_hD : IsOpen D)
            (u v : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D 0 1 u Gu →
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D 0 1 v Gv →
      (∃ B : ℝ, ∀ᵐ t ∂volume.restrict (Ioo 0 1),
        MemLp (fun x => u (x,t)) 2 (volume.restrict D) ∧
        MemLp (fun x => v (x,t)) 2 (volume.restrict D) ∧
        (∫ x in D, |u (x,t)|^2)+(∫ x in D, |v (x,t)|^2) ≤ B) →
      (∃ B : ℝ, ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 1,
        0 ≤ v y-u y ∧ v y-u y ≤ B) →
      (∀ᵐ t ∂volume.restrict (Ioo 0 1), ∃ w : PParabolic.FunctionSpaces.W10pFunction D p.q,
        (fun x => v (x,t)-u (x,t)) =ᵐ[volume.restrict D] w.toFun ∧
        (fun x i => (Gv (x,t)-Gu (x,t)) i) =ᵐ[volume.restrict D] w.grad) →
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D 0 1),
        (∀ y, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) y) →
        (∫ y, -(v y-u y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y+
          inner ℝ (PParabolic.Equation.pFlux p (Gv y)-PParabolic.Equation.pFlux p (Gu y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 1) ≤ 0) →
      (∫ y, (v y-u y)^2 ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 1) ≤ 1 →
      ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D (1/2) 1, v y-u y ≤ C := by
  obtain ⟨Cg,hCg,HG⟩ := exists_original_difference_power_gain_constant hn p hp
  let a : ℝ := 1+p.val/(n:ℝ)
  let rstar : ℝ := -(n:ℝ)*(p.val-2)/p.val
  let C : ℝ := 4*(1+Cg)
  let ell := PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.affineExponent a 2 rstar
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have ha : 1 < a := by dsimp [a];linarith [div_pos p.pos hn0]
  have hrs : rstar ≤ 0 := by dsimp [rstar];exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hn0.le) (sub_nonneg.mpr hp.le)) p.pos.le
  have hC1 : 1 ≤ C := by dsimp [C];linarith only [hCg]
  let L : ℝ := (((Real.log C+(p.val-2)*Real.log (2-rstar))*a/(a-1)+
    (Real.log 2+(p.val-2)*Real.log a)*a/(a-1)^2)/(2-rstar))
  refine ⟨Real.exp L,Real.exp_pos L,?_⟩
  intro D hD u v Gu Gv hu hv hL2 hb htrace hres hinit
  let nu : ℕ → Measure (PParabolic.Space n × ℝ) := fun j =>
    PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D (PParabolic.Boundary.Internal.Necessity.differenceIterationTime j) 1
  let mu : Measure (PParabolic.Space n × ℝ) := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D (1/2) 1
  let E : ℕ → ℝ := fun j => ∫ y, (v y-u y)^(ell j) ∂nu j
  have hell2 (j : ℕ) : 2 ≤ ell j := PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.affineExponent_ge_initial ha.le (by linarith only [hrs]) j
  have hellp (j : ℕ) : 0 < ell j := lt_of_lt_of_le (by norm_num) (hell2 j)
  have hsub (j : ℕ) : nu j ≤ PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 1 :=
    Measure.prod_mono le_rfl (Measure.restrict_mono
      (show Ioo (PParabolic.Boundary.Internal.Necessity.differenceIterationTime j) 1 ⊆ Ioo 0 1 from fun _ ht =>
        ⟨(PParabolic.Boundary.Internal.Necessity.differenceIterationTime_properties j).1.trans_lt ht.1,ht.2⟩) le_rfl)
  have hmunu (j : ℕ) : mu ≤ nu j := Measure.prod_mono le_rfl (Measure.restrict_mono
    (show Ioo (1/2:ℝ) 1 ⊆ Ioo (PParabolic.Boundary.Internal.Necessity.differenceIterationTime j) 1 from fun _ ht =>
      ⟨(PParabolic.Boundary.Internal.Necessity.differenceIterationTime_properties j).2.1.trans ht.1,ht.2⟩) le_rfl)
  have hb0 := hb
  obtain ⟨B,hB⟩ := hb
  have hnn (j : ℕ) : ∀ᵐ y ∂nu j, 0 ≤ v y-u y := by
    have hB' : ∀ᵐ y ∂nu j, 0 ≤ v y-u y ∧ v y-u y ≤ B := ae_mono (hsub j) hB
    exact hB'.mono fun _ hy => hy.1
  have hEi (j : ℕ) : Integrable (fun y => (v y-u y)^(ell j)) (nu j) :=
    (PParabolic.Comparison.Internal.Necessity.difference_power_value_integrable p n D 0 1 u v Gu Gv hu hv hL2 hb0 (ell j) (hell2 j)).mono_measure (hsub j)
  have hEnn (j : ℕ) : 0 ≤ E j := integral_nonneg_of_ae ((hnn j).mono fun _ hy => Real.rpow_nonneg hy _)
  have hE0 : E 0 ≤ 1 := by simpa only [E,nu,ell,PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.affineExponent_zero,PParabolic.Boundary.Internal.Necessity.differenceIterationTime,pow_zero,sub_self,zero_div,Real.rpow_two] using hinit
  have hsucc (j : ℕ) : ell (j+1) = a*ell j+p.val-2 := by
    dsimp only [ell]
    rw [PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.affineExponent_succ]
    have heq : (1-a)*rstar = p.val-2 := by dsimp [a,rstar];field_simp;ring
    rw [heq];ring
  have hstep (j : ℕ) : E (j+1) ≤ (C*2^j*(ell j)^(p.val-2))^a*(E j)^a := by
    have ht := PParabolic.Boundary.Internal.Necessity.differenceIterationTime_properties j
    have ht' := PParabolic.Boundary.Internal.Necessity.differenceIterationTime_properties (j+1)
    have hg := HG D hD 0 1 (by norm_num) u v Gu Gv hu hv hL2 hb0 htrace hres
      (ell j) (PParabolic.Boundary.Internal.Necessity.differenceIterationTime j) (PParabolic.Boundary.Internal.Necessity.differenceIterationTime (j+1))
      (hell2 j) ht.1 ht.2.2.1 (ht'.2.1.trans (by norm_num))
    change (∫ y, (v y-u y)^(a*ell j+p.val-2) ∂nu (j+1)) ≤
      Cg*((ell j)^(p.val-2)/(PParabolic.Boundary.Internal.Necessity.differenceIterationTime (j+1)-PParabolic.Boundary.Internal.Necessity.differenceIterationTime j)*E j)^a at hg
    rw [← hsucc] at hg
    rw [div_eq_mul_inv,ht.2.2.2] at hg
    let H : ℝ := 4*2^j*(ell j)^(p.val-2)
    have hH : 0 ≤ H := mul_nonneg (by positivity) (Real.rpow_nonneg (hellp j).le _)
    have heq : (ell j)^(p.val-2)*(4*2^j)*E j = H*E j := by dsimp [H];ring
    rw [heq,Real.mul_rpow hH (hEnn j)] at hg
    have hcgb : Cg ≤ (1+Cg)^a := by
      have h1 : 1 ≤ 1+Cg := by linarith only [hCg]
      have hh := Real.rpow_le_rpow_of_exponent_le h1 ha.le
      rw [Real.rpow_one] at hh
      exact (by linarith only [hCg] : Cg ≤ 1+Cg).trans hh
    calc
      _ ≤ Cg*(H^a*(E j)^a) := hg
      _ ≤ (1+Cg)^a*(H^a*(E j)^a) := mul_le_mul_of_nonneg_right hcgb (mul_nonneg (Real.rpow_nonneg hH _) (Real.rpow_nonneg (hEnn j) _))
      _ = _ := by
        rw [← mul_assoc,← Real.mul_rpow (by linarith only [hCg] : 0 ≤ 1+Cg) hH]
        congr 2
        dsimp [C,H]
        ring
  obtain ⟨Q,hQ,hQlim⟩ := source_power_recurrence_envelope ha hp hrs hC1 E hE0 hEnn hstep
  have hbase : Integrable (fun y => (v y-u y)^2) mu := by
    simpa only [Real.rpow_two] using (PParabolic.Comparison.Internal.Necessity.difference_power_value_integrable p n D 0 1 u v Gu Gv hu hv hL2 hb0 2 (by norm_num)).mono_measure
      ((hmunu 0).trans (hsub 0))
  have hmeas : AEStronglyMeasurable (fun y => v y-u y) mu := by
    have hvmeas := hv.value_memLp.aestronglyMeasurable.sub hu.value_memLp.aestronglyMeasurable
    exact hvmeas.mono_measure ((hmunu 0).trans (hsub 0))
  exact ae_le_exp_of_nonneg_log_integral_envelope hmeas hmunu hnn hbase hEi hellp
    (PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.tendsto_affineExponent ha (by linarith only [hrs])) (Eventually.of_forall hQ) hQlim

end Wiener.Necessity

namespace Wiener.Necessity
open LocalEnergy.Scaling

/-- Affine spatial rescaling preserves actual zero trace, including on the
whole space, with its literal rescaled gradient. -/
private theorem exists_w10p_affine_scaled {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (w : PParabolic.FunctionSpaces.W10pFunction D p.q) (x0 : PParabolic.Space n) {R K : ℝ} (hR : 0 < R) (hK : 0 < K) :
    ∃ z : PParabolic.FunctionSpaces.W10pFunction (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D) p.q,
      z.toFun = (fun x => K⁻¹*w.toFun (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R x)) ∧
      z.grad = (fun x i => (R/K)*w.grad (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R x) i) := by
  let v : PParabolic.FunctionSpaces.W1pFunction (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D) p.q :=
    { toFun := fun x => K⁻¹*w.toFun (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R x)
      grad := fun x i => (R/K)*w.grad (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R x) i
      memLp := ((PParabolic.Equation.Internal.LocalEnergy.Scaling.memLp_affineSpace_iff x0 hR D w.toFun p.q).mpr w.memLp).const_smul K⁻¹
      gradMemLp := fun i => ((PParabolic.Equation.Internal.LocalEnergy.Scaling.memLp_affineSpace_iff x0 hR D (fun x => w.grad x i) p.q).mpr (w.gradMemLp i)).const_smul (R/K)
      hasWeakGradient := PParabolic.Equation.Internal.LocalEnergy.Scaling.hasWeakGradientOn_scaled w.hasWeakGradient x0 hR hK }
  let F : ℕ → PParabolic.Space n → ℝ := fun k x => K⁻¹*w.approx k (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R x)
  have hFder (k : ℕ) (x : PParabolic.Space n) (i : Fin n) :
      fderiv ℝ (F k) x (PParabolic.FunctionSpaces.Internal.basisVec i) = (R/K)*fderiv ℝ (w.approx k) (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R x) (PParabolic.FunctionSpaces.Internal.basisVec i) := by
    have hi := ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul R).const_add x0
    have hf := (((w.approx_smooth k).differentiable (by simp)) (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R x)).hasFDerivAt.comp x hi
    have hh := hf.const_mul K⁻¹
    rw [show fderiv ℝ (F k) x = K⁻¹ •
        ((fderiv ℝ (w.approx k) (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R x)).comp (R • ContinuousLinearMap.id ℝ (PParabolic.Space n))) from hh.fderiv]
    change K⁻¹*(fderiv ℝ (w.approx k) (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R x) (R • PParabolic.FunctionSpaces.Internal.basisVec i)) = _
    rw [map_smul,smul_eq_mul]
    simp only [div_eq_mul_inv];ring
  have hlimit (c : ℝ) (f : ℕ → PParabolic.Space n → ℝ)
      (hf : Tendsto (fun k => eLpNorm (f k) p.q (volume.restrict D)) atTop (𝓝 0)) :
      Tendsto (fun k => eLpNorm (fun x => c*f k (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R x)) p.q
        (volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D))) atTop (𝓝 0) := by
    have hfac : ENNReal.ofReal ((R^n)⁻¹)^(1/p.q.toReal) ≠ ⊤ := by
      exact ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr ENNReal.toReal_nonneg) ENNReal.ofReal_ne_top
    have h := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal ((R^n)⁻¹)^(1/p.q.toReal)) hf (Or.inr hfac)
    have hh := ENNReal.Tendsto.const_mul (a := ‖c‖ₑ) h (Or.inr enorm_ne_top)
    simp only [mul_zero] at hh
    apply hh.congr
    intro k
    rw [show (fun x => c*f k (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R x)) = c • (f k ∘ PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R) from rfl,
      eLpNorm_const_smul,PParabolic.Equation.Internal.LocalEnergy.Scaling.eLpNorm_affineSpace x0 hR]
  refine ⟨{ v with
    approx := F
    approx_smooth := fun k => (w.approx_smooth k).comp (by change ContDiff ℝ (⊤ : ℕ∞) (fun x : PParabolic.Space n => x0+R • x);fun_prop) |>.const_smul K⁻¹
    approx_hasCompactSupport := fun k => ((w.approx_hasCompactSupport k).comp_homeomorph
      (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph x0 hR)).mul_left
    approx_support_subset := fun k => ?_
    tendsto_approx := ?_
    tendsto_approx_grad := ?_ },rfl,rfl⟩
  · intro x hx
    apply w.approx_support_subset k
    have hx' : x ∈ closure (Function.support (F k)) := hx
    have hs : Function.support (F k) ⊆ (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R) ⁻¹' Function.support (w.approx k) := by
      intro y hy
      exact fun hz => hy (by change K⁻¹*w.approx k (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R y) = 0;rw [hz,mul_zero])
    have hh := closure_mono hs hx'
    have hhc : closure ((PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R) ⁻¹' Function.support (w.approx k)) =
        (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R) ⁻¹' closure (Function.support (w.approx k)) :=
      ((PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph x0 hR).preimage_closure (Function.support (w.approx k))).symm
    rw [hhc] at hh
    exact hh
  · have h := hlimit K⁻¹ (fun k x => w.approx k x-w.toFun x) w.tendsto_approx
    apply h.congr
    intro k
    congr 1
    funext x
    dsimp [F,v];ring
  · intro i
    have h := hlimit (R/K) (fun k x => fderiv ℝ (w.approx k) x (PParabolic.FunctionSpaces.Internal.basisVec i)-w.grad x i) (w.tendsto_approx_grad i)
    apply h.congr
    intro k
    congr 1
    funext x
    rw [hFder]
    dsimp [v];ring

end Wiener.Necessity

namespace Wiener.Necessity
open LocalEnergy.Scaling

/-- Intrinsic affine transport of the original mixed equation. Neither
potential is assumed to solve a separate parabolic equation. -/
private theorem mixed_difference_inequality_scaled {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (b c : ℝ)
    (u v : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hres : ∀ phi : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b c),
      (∀ z, 0 ≤ (phi : PParabolic.Space n × ℝ → ℝ) z) →
      (∫ z, -(v z-u z)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi z+
        inner ℝ (PParabolic.Equation.pFlux p (Gv z)-PParabolic.Equation.pFlux p (Gu z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c) ≤ 0)
    (x0 : PParabolic.Space n) (t0 : ℝ) {R T K : ℝ} (hR : 0 < R) (hT : 0 < T) (hK : 0 < K)
    (hscale : T*K^(p.val-2)/R^p.val = 1) :
    ∀ phi : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder
      (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D) ((b-t0)/T) ((c-t0)/T)),
      (∀ z, 0 ≤ (phi : PParabolic.Space n × ℝ → ℝ) z) →
      (∫ z, -(PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue x0 t0 R T K v z-PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue x0 t0 R T K u z)*
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi z+
        inner ℝ (PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient x0 t0 R T K Gv z)-
          PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient x0 t0 R T K Gu z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D) ((b-t0)/T) ((c-t0)/T)) ≤ 0 := by
  intro phi hphi
  let psi : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b c) :=
    ⟨PParabolic.Equation.LocalEnergy.Scaling.pushedTest x0 t0 R T phi,PParabolic.Equation.Internal.LocalEnergy.Scaling.pushedTest_mem x0 t0 hR hT D b c phi⟩
  let F : PParabolic.Space n × ℝ → ℝ := fun z => -(v z-u z)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative psi z+
    inner ℝ (PParabolic.Equation.pFlux p (Gv z)-PParabolic.Equation.pFlux p (Gu z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient psi z)
  have hpoint (z : PParabolic.Space n × ℝ) :
      -(PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue x0 t0 R T K v z-PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue x0 t0 R T K u z)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi z+
        inner ℝ (PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient x0 t0 R T K Gv z)-PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient x0 t0 R T K Gu z))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z) = (T/K)*F (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime x0 t0 R T z) := by
    calc
      _ = PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue x0 t0 R T K v)
          (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient x0 t0 R T K Gv) phi z-
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue x0 t0 R T K u)
          (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient x0 t0 R T K Gu) phi z := by
        simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,inner_sub_left];ring
      _ = _ := by
        rw [PParabolic.Equation.Internal.LocalEnergy.Scaling.weakIntegrand_scaled p x0 t0 hR hT hK hscale v Gv phi.property.1,
          PParabolic.Equation.Internal.LocalEnergy.Scaling.weakIntegrand_scaled p x0 t0 hR hT hK hscale u Gu phi.property.1]
        dsimp [F,psi,PParabolic.Equation.LocalEnergy.Weak.weakIntegrand]
        rw [inner_sub_left]
        ring
  simp_rw [hpoint]
  rw [integral_const_mul]
  have hi := PParabolic.Equation.Internal.LocalEnergy.Scaling.integral_affineSpaceTime x0 t0 hR hT D (Ioo b c) F
  rw [PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTime_preimage_Ioo_inv t0 hT] at hi
  change (∫ z, F (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime x0 t0 R T z)
    ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D) ((b-t0)/T) ((c-t0)/T)) =
      (R^n*T)⁻¹*(∫ z, F z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c) at hi
  rw [hi]
  exact mul_nonpos_of_nonneg_of_nonpos (div_pos hT hK).le
    (mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr (mul_pos (pow_pos hR n) hT)).le
      (hres psi (fun z => hphi _)))

end Wiener.Necessity

namespace Wiener.Necessity

/-- Exact intrinsic normalization from the source, with the amplitude fixed by
the physical duration and the nonzero L2 norm. -/
private theorem exists_difference_intrinsic_normalization {n p tau L : ℝ}
    (hn : 0 < n) (hp : 2 < p) (htau : 0 < tau) (hL : 0 < L) :
    ∃ a r : ℝ, 0 < a ∧ 0 < r ∧
      tau = a^(2-p)*r^p ∧ L = a*r^(n/2) ∧
      tau*a^(p-2)/r^p = 1 ∧
      a = tau^(-n/(n*(p-2)+2*p))*L^(2*p/(n*(p-2)+2*p)) := by
  let d : ℝ := n*(p-2)+2*p
  have hp0 : 0 < p := lt_trans (by norm_num) hp
  have hd : 0 < d := add_pos (mul_pos hn (sub_pos.mpr hp)) (mul_pos (by norm_num) hp0)
  let a : ℝ := tau^(-n/d)*L^(2*p/d)
  let r : ℝ := tau^(2/d)*L^(2*(p-2)/d)
  have ha : 0 < a := mul_pos (Real.rpow_pos_of_pos htau _) (Real.rpow_pos_of_pos hL _)
  have hr : 0 < r := mul_pos (Real.rpow_pos_of_pos htau _) (Real.rpow_pos_of_pos hL _)
  have hs : a^(2-p)*r^p = tau := by
    have he1 : (-n/d)*(2-p)+(2/d)*p = 1 := by field_simp [hd.ne'];dsimp [d];ring
    have he2 : (2*p/d)*(2-p)+(2*(p-2)/d)*p = 0 := by ring
    calc
      _ = tau^((-n/d)*(2-p)+(2/d)*p)*L^((2*p/d)*(2-p)+(2*(p-2)/d)*p) := by
        dsimp [a,r]
        rw [Real.mul_rpow (Real.rpow_pos_of_pos htau _).le (Real.rpow_pos_of_pos hL _).le,
          Real.mul_rpow (Real.rpow_pos_of_pos htau _).le (Real.rpow_pos_of_pos hL _).le,
          ← Real.rpow_mul htau.le,← Real.rpow_mul hL.le,← Real.rpow_mul htau.le,← Real.rpow_mul hL.le,
          Real.rpow_add htau,Real.rpow_add hL]
        ring
      _ = tau := by rw [he1,he2,Real.rpow_one,Real.rpow_zero,mul_one]
  have hm : a*r^(n/2) = L := by
    have he1 : -n/d+(2/d)*(n/2) = 0 := by ring
    have he2 : 2*p/d+(2*(p-2)/d)*(n/2) = 1 := by field_simp [hd.ne'];dsimp [d];ring
    calc
      _ = tau^(-n/d+(2/d)*(n/2))*L^(2*p/d+(2*(p-2)/d)*(n/2)) := by
        dsimp [a,r]
        rw [Real.mul_rpow (Real.rpow_pos_of_pos htau _).le (Real.rpow_pos_of_pos hL _).le,
          ← Real.rpow_mul htau.le,← Real.rpow_mul hL.le,Real.rpow_add htau,Real.rpow_add hL]
        ring
      _ = L := by rw [he1,he2,Real.rpow_zero,Real.rpow_one,one_mul]
  refine ⟨a,r,ha,hr,hs.symm,hm.symm,?_,rfl⟩
  rw [← hs]
  have hpow : a^(2-p)*a^(p-2) = 1 := by rw [← Real.rpow_add ha];ring_nf;rw [Real.rpow_zero]
  calc
    _ = (a^(2-p)*a^(p-2))*(r^p/(r^p)) := by ring
    _ = 1 := by rw [hpow,div_self (Real.rpow_pos_of_pos hr _).ne',mul_one]

end Wiener.Necessity

namespace Wiener.Necessity
open LocalEnergy.Scaling

private lemma integral_affine_scaled_square {n : ℕ} (D : Set (PParabolic.Space n)) (f : PParabolic.Space n → ℝ)
    {R K : ℝ} (hR : 0 < R) :
    (∫ x in PParabolic.Equation.LocalEnergy.Scaling.affineSpace (0 : PParabolic.Space n) R ⁻¹' D, (K⁻¹*f (PParabolic.Equation.LocalEnergy.Scaling.affineSpace 0 R x))^2) =
      (K⁻¹)^2*(R^n)⁻¹*(∫ x in D, (f x)^2) := by
  simp_rw [mul_pow]
  rw [integral_const_mul,PParabolic.Equation.Internal.LocalEnergy.Scaling.integral_affineSpace 0 hR D (fun x => (f x)^2)]
  ring

private lemma intrinsic_L2_factor {n : ℕ} {a r L : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hm : L = a*r^((n:ℝ)/2)) : (a⁻¹)^2*(r^n)⁻¹*L^2 = 1 := by
  have hrpow : (r^((n:ℝ)/2))^2 = r^n := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hr.le]
    rw [show (n:ℝ)/2*(2:ℕ) = (n:ℝ) by push_cast;ring,Real.rpow_natCast]
  rw [hm,mul_pow,hrpow]
  field_simp [ha.ne',hr.ne']

private theorem exists_original_difference_uniform_L2_smoothing_constant
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : Set (PParabolic.Space n)) (_hD : IsOpen D)
      (b T : ℝ) (_hbt : b < T)
      (u v : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T u Gu →
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T v Gv →
      (∃ B : ℝ, ∀ᵐ t ∂volume.restrict (Ioo b T),
        MemLp (fun x => u (x,t)) 2 (volume.restrict D) ∧
        MemLp (fun x => v (x,t)) 2 (volume.restrict D) ∧
        (∫ x in D, |u (x,t)|^2)+(∫ x in D, |v (x,t)|^2) ≤ B) →
      (∃ B : ℝ, ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T,
        0 ≤ v y-u y ∧ v y-u y ≤ B) →
      (∀ᵐ t ∂volume.restrict (Ioo b T), ∃ w : PParabolic.FunctionSpaces.W10pFunction D p.q,
        (fun x => v (x,t)-u (x,t)) =ᵐ[volume.restrict D] w.toFun ∧
        (fun x i => (Gv (x,t)-Gu (x,t)) i) =ᵐ[volume.restrict D] w.grad) →
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T),
        (∀ y, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) y) →
        (∫ y, -(v y-u y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y+
          inner ℝ (PParabolic.Equation.pFlux p (Gv y)-PParabolic.Equation.pFlux p (Gu y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ≤ 0) →
      ∀ L : ℝ, 0 < L →
      (∀ᵐ t ∂volume.restrict (Ioo b T), (∫ x in D, (v (x,t)-u (x,t))^2) ≤ L^2) →
      ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D ((b+T)/2) T,
        v y-u y ≤ C*(T-b)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+2*p.val))*
          L^(2*p.val/((n:ℝ)*(p.val-2)+2*p.val)) := by
  obtain ⟨C,hC,HC⟩ := exists_original_difference_unit_bound hn p hp
  refine ⟨C,hC,?_⟩
  intro D hD b T hbt u v Gu Gv hu hv hL2 hb htrace hres L hL hY
  let tau : ℝ := T-b
  have htau : 0 < tau := sub_pos.mpr hbt
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨a,r,ha,hr,hs,hm,hscale,haeq⟩ := exists_difference_intrinsic_normalization hn0 hp htau hL
  let Ds := PParabolic.Equation.LocalEnergy.Scaling.affineSpace (0 : PParabolic.Space n) r ⁻¹' D
  let U := PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue (0 : PParabolic.Space n) b r tau a u
  let V := PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue (0 : PParabolic.Space n) b r tau a v
  let G := PParabolic.Equation.LocalEnergy.Scaling.scaledGradient (0 : PParabolic.Space n) b r tau a Gu
  let H := PParabolic.Equation.LocalEnergy.Scaling.scaledGradient (0 : PParabolic.Space n) b r tau a Gv
  have htime0 : (b-b)/tau = 0 := by rw [sub_self,zero_div]
  have htime1 : (T-b)/tau = 1 := div_self htau.ne'
  have htimes : PParabolic.Equation.LocalEnergy.Scaling.affineTime b tau ⁻¹' Ioo b T = Ioo 0 1 := by
    rw [PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTime_preimage_Ioo_inv b htau,htime0,htime1]
  have hDs : IsOpen Ds := hD.preimage (by change Continuous (fun x : PParabolic.Space n => (0:PParabolic.Space n)+r • x);fun_prop)
  have hU : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p Ds 0 1 U G := by
    simpa only [htime0,htime1] using PParabolic.Equation.Internal.LocalEnergy.Scaling.hasEnergyOn_scaled hu 0 b hr htau ha
  have hV : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p Ds 0 1 V H := by
    simpa only [htime0,htime1] using PParabolic.Equation.Internal.LocalEnergy.Scaling.hasEnergyOn_scaled hv 0 b hr htau ha
  have hfactor : (a⁻¹)^2*(r^n)⁻¹*L^2 = 1 := intrinsic_L2_factor ha hr hm
  have hL2s : ∃ B : ℝ, ∀ᵐ t ∂volume.restrict (Ioo 0 1),
      MemLp (fun x => U (x,t)) 2 (volume.restrict Ds) ∧
      MemLp (fun x => V (x,t)) 2 (volume.restrict Ds) ∧
      (∫ x in Ds, |U (x,t)|^2)+(∫ x in Ds, |V (x,t)|^2) ≤ B := by
    obtain ⟨B,hB⟩ := hL2
    have ht := (PParabolic.Equation.Internal.LocalEnergy.Scaling.ae_affineTime_iff b htau (Ioo b T) _).mpr hB
    rw [htimes] at ht
    refine ⟨((a⁻¹)^2*(r^n)⁻¹)*B,?_⟩
    filter_upwards [ht] with t ht
    refine ⟨((PParabolic.Equation.Internal.LocalEnergy.Scaling.memLp_affineSpace_iff 0 hr D _ 2).mpr ht.1).const_smul a⁻¹,
      ((PParabolic.Equation.Internal.LocalEnergy.Scaling.memLp_affineSpace_iff 0 hr D _ 2).mpr ht.2.1).const_smul a⁻¹,?_⟩
    have hsu := integral_affine_scaled_square D (fun x => u (x,PParabolic.Equation.LocalEnergy.Scaling.affineTime b tau t)) (K := a) hr
    have hsv := integral_affine_scaled_square D (fun x => v (x,PParabolic.Equation.LocalEnergy.Scaling.affineTime b tau t)) (K := a) hr
    simp only [sq_abs] at ht
    simp only [sq_abs]
    change (∫ x in PParabolic.Equation.LocalEnergy.Scaling.affineSpace (0:PParabolic.Space n) r ⁻¹' D,
      (a⁻¹*u (PParabolic.Equation.LocalEnergy.Scaling.affineSpace 0 r x,PParabolic.Equation.LocalEnergy.Scaling.affineTime b tau t))^2)+
      (∫ x in PParabolic.Equation.LocalEnergy.Scaling.affineSpace (0:PParabolic.Space n) r ⁻¹' D,
      (a⁻¹*v (PParabolic.Equation.LocalEnergy.Scaling.affineSpace 0 r x,PParabolic.Equation.LocalEnergy.Scaling.affineTime b tau t))^2) ≤ _
    rw [hsu,hsv,← mul_add]
    exact mul_le_mul_of_nonneg_left ht.2.2 (by positivity)
  have hb0 := hb
  obtain ⟨B,hB⟩ := hb
  have hbs : ∃ B : ℝ, ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Ds 0 1,
      0 ≤ V y-U y ∧ V y-U y ≤ B := by
    have ht := (PParabolic.Equation.Internal.LocalEnergy.Scaling.ae_affineSpaceTime_iff 0 b hr htau D (Ioo b T) _).mpr hB
    rw [htimes] at ht
    refine ⟨a⁻¹*B,?_⟩
    filter_upwards [ht] with y hy
    have he : V y-U y = a⁻¹*(v (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime 0 b r tau y)-u (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime 0 b r tau y)) := by
      dsimp [U,V,PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue,PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime,PParabolic.Equation.LocalEnergy.Scaling.affineTime,PParabolic.Equation.LocalEnergy.Scaling.affineSpace];ring
    rw [he]
    exact ⟨mul_nonneg (inv_pos.mpr ha).le hy.1,mul_le_mul_of_nonneg_left hy.2 (inv_pos.mpr ha).le⟩
  have htrs : ∀ᵐ t ∂volume.restrict (Ioo 0 1), ∃ w : PParabolic.FunctionSpaces.W10pFunction Ds p.q,
      (fun x => V (x,t)-U (x,t)) =ᵐ[volume.restrict Ds] w.toFun ∧
      (fun x i => (H (x,t)-G (x,t)) i) =ᵐ[volume.restrict Ds] w.grad := by
    have ht := (PParabolic.Equation.Internal.LocalEnergy.Scaling.ae_affineTime_iff b htau (Ioo b T) _).mpr htrace
    rw [htimes] at ht
    filter_upwards [ht] with t ht
    obtain ⟨w,hw,hg⟩ := ht
    obtain ⟨z,hz,hzg⟩ := exists_w10p_affine_scaled p w 0 hr ha
    refine ⟨z,?_,?_⟩
    · have hx := (PParabolic.Equation.Internal.LocalEnergy.Scaling.ae_affineSpace_iff 0 hr D _).mpr hw
      filter_upwards [hx] with x hx
      rw [hz]
      change a⁻¹*v (PParabolic.Equation.LocalEnergy.Scaling.affineSpace 0 r x,PParabolic.Equation.LocalEnergy.Scaling.affineTime b tau t)-a⁻¹*u (PParabolic.Equation.LocalEnergy.Scaling.affineSpace 0 r x,PParabolic.Equation.LocalEnergy.Scaling.affineTime b tau t) = a⁻¹*w.toFun (PParabolic.Equation.LocalEnergy.Scaling.affineSpace 0 r x)
      rw [← hx]
      ring
    · have hx := (PParabolic.Equation.Internal.LocalEnergy.Scaling.ae_affineSpace_iff 0 hr D _).mpr hg
      filter_upwards [hx] with x hx
      rw [hzg]
      funext i
      change ((r/a) • Gv (PParabolic.Equation.LocalEnergy.Scaling.affineSpace 0 r x,PParabolic.Equation.LocalEnergy.Scaling.affineTime b tau t)-
        (r/a) • Gu (PParabolic.Equation.LocalEnergy.Scaling.affineSpace 0 r x,PParabolic.Equation.LocalEnergy.Scaling.affineTime b tau t)) i = (r/a)*w.grad (PParabolic.Equation.LocalEnergy.Scaling.affineSpace 0 r x) i
      rw [← congrFun hx i]
      simp only [PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,mul_sub]
  have hress : ∀ phi : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder Ds 0 1),
      (∀ y, 0 ≤ (phi : PParabolic.Space n × ℝ → ℝ) y) →
      (∫ y, -(V y-U y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi y+
        inner ℝ (PParabolic.Equation.pFlux p (H y)-PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Ds 0 1) ≤ 0 := by
    have hh := mixed_difference_inequality_scaled p D b T u v Gu Gv hres 0 b hr htau ha hscale
    rw [htime0,htime1] at hh
    exact hh
  have hYi := PParabolic.Comparison.Internal.Necessity.difference_power_value_integrable p n D b T u v Gu Gv hu hv hL2 hb0 2 (by norm_num)
  have hYiN : Integrable (fun y => (v y-u y)^(2:ℕ)) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
    simpa only [Real.rpow_two] using hYi
  have hYti : IntegrableOn (fun t => ∫ x in D, (v (x,t)-u (x,t))^2) (Ioo b T) := by
    exact hYiN.integral_prod_right
  have henergy : (∫ y, (v y-u y)^2 ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ≤ tau*L^2 := by
    have hh := integral_mono_ae hYti (integrableOn_const measure_Ioo_lt_top.ne) hY
    have hmeasure : (volume.restrict (Ioo b T)).real univ = tau := by
      rw [Measure.real,Measure.restrict_apply_univ,Real.volume_Ioo,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hbt.le)]
    rw [integral_const,hmeasure,smul_eq_mul] at hh
    exact (integral_prod_symm _ hYiN).le.trans hh
  have hinits : (∫ y, (V y-U y)^2 ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Ds 0 1) ≤ 1 := by
    have hi := PParabolic.Equation.Internal.LocalEnergy.Scaling.integral_affineSpaceTime 0 b hr htau D (Ioo b T) (fun y => (v y-u y)^2)
    rw [htimes] at hi
    change (∫ z, (v (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime 0 b r tau z)-u (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime 0 b r tau z))^2
      ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Ds 0 1) =
      (r^n*tau)⁻¹*(∫ z, (v z-u z)^2 ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) at hi
    have heq : (∫ y, (V y-U y)^2 ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Ds 0 1) =
        (a⁻¹)^2*(r^n*tau)⁻¹*(∫ y, (v y-u y)^2 ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
      calc
        _ = (a⁻¹)^2*(∫ y, (v (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime 0 b r tau y)-u (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime 0 b r tau y))^2
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Ds 0 1) := by
          rw [← integral_const_mul]
          congr 1;funext y;simp only [V,U,PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue,PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime,PParabolic.Equation.LocalEnergy.Scaling.affineSpace,PParabolic.Equation.LocalEnergy.Scaling.affineTime,zero_add];ring
        _ = _ := by rw [hi];ring
    rw [heq]
    calc
      _ ≤ (a⁻¹)^2*(r^n*tau)⁻¹*(tau*L^2) := mul_le_mul_of_nonneg_left henergy (by positivity)
      _ = 1 := by
        calc
          _ = (a⁻¹)^2*(r^n)⁻¹*L^2 := by rw [mul_inv_rev];field_simp
          _ = 1 := hfactor
  have hbound := HC Ds hDs U V G H hU hV hL2s hbs htrs hress hinits
  have hmid : PParabolic.Equation.LocalEnergy.Scaling.affineTime b tau ⁻¹' Ioo ((b+T)/2) T = Ioo (1/2) 1 := by
    rw [PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTime_preimage_Ioo_inv b htau,htime1]
    congr 1
    change (((b+T)/2-b)/(T-b)) = (1/2:ℝ)
    field_simp [sub_ne_zero.mpr hbt.ne'];ring
  have hphysical : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D ((b+T)/2) T, a⁻¹*(v y-u y) ≤ C := by
    apply (PParabolic.Equation.Internal.LocalEnergy.Scaling.ae_affineSpaceTime_iff 0 b hr htau D (Ioo ((b+T)/2) T) _).mp
    rw [hmid]
    exact hbound.mono fun y hy => by
      convert hy using 1
      simp only [U,V,PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue,PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime,PParabolic.Equation.LocalEnergy.Scaling.affineSpace,PParabolic.Equation.LocalEnergy.Scaling.affineTime,zero_add]
      ring
  filter_upwards [hphysical] with y hy
  have hh := mul_le_mul_of_nonneg_left hy ha.le
  rw [← mul_assoc,mul_inv_cancel₀ ha.ne',one_mul] at hh
  rw [haeq] at hh
  calc
    _ ≤ _ := hh
    _ = _ := by dsimp [tau];ring

end Wiener.Necessity
namespace Wiener.Necessity
end Wiener.Necessity

namespace Wiener.Necessity
open Evolution

/-- Raw distributional energies are ordered at almost every pair of times;
downward jumps are allowed and no continuity representative is imposed. -/
private theorem ae_antitone_of_distribution
    {Y : ℝ → ℝ} {b T : ℝ}
    (hY : IntegrableOn Y (Ioo b T))
    (hbound : ∃ B : ℝ, ∀ᵐ s ∂volume.restrict (Ioo b T), 0 ≤ Y s ∧ Y s ≤ B)
    (hweak : ∀ eta : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) eta → HasCompactSupport eta →
      tsupport eta ⊆ Ioo b T → (∀ s, 0 ≤ eta s) →
      (∫ s in Ioo b T, -Y s*deriv eta s) ≤ 0) :
    ∀ᵐ s ∂volume.restrict (Ioo b T), ∀ᵐ t ∂volume.restrict (Ioo b T),
      s < t → Y t ≤ Y s := by
  let p2 : PParabolic.Exponent := ⟨2,by norm_num⟩
  let W : ℝ → ℝ := (Ioo b T).indicator Y
  obtain ⟨B,hB⟩ := hbound
  have hBglobal := (ae_restrict_iff' measurableSet_Ioo).mp hB
  have hWbound : ∀ᵐ s ∂volume, 0 ≤ W s ∧ W s ≤ max B 0 := by
    filter_upwards [hBglobal] with s hs
    by_cases hsI : s ∈ Ioo b T
    · rw [show W s = Y s from indicator_of_mem hsI Y]
      exact ⟨(hs hsI).1,(hs hsI).2.trans (le_max_left B 0)⟩
    · rw [show W s = 0 from indicator_of_notMem hsI Y]
      exact ⟨le_rfl,le_max_right B 0⟩
  let : IsFiniteMeasure (volume.restrict (Ioo b T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hW2 : MemLp W p2.q volume := by
    apply (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr
    apply MemLp.of_bound hY.aestronglyMeasurable (max B 0)
    filter_upwards [hB] with s hs
    rw [Real.norm_of_nonneg hs.1]
    exact hs.2.trans (le_max_left B 0)
  have hWi : Integrable W volume := hY.integrable_indicator measurableSet_Ioo
  have hWloc : LocallyIntegrable W := hWi.locallyIntegrable
  have hregularized (ε : {r : ℝ // 0 < r}) (t : ℝ)
      (ht : t ∈ Ioo (b+ε.val) (T-ε.val)) : deriv (PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε W) t ≤ 0 := by
    have hweak' (eta : ℝ → ℝ) (he : ContDiff ℝ (⊤ : ℕ∞) eta) (hc : HasCompactSupport eta)
        (hs : tsupport eta ⊆ Ioo b T) (h0 : ∀ s, 0 ≤ eta s) :
        (∫ s in Ioo b T, -Y s*deriv eta s+(0:ℝ)*eta s) ≤ 0 := by
      simpa only [zero_mul,add_zero] using hweak eta he hc hs h0
    have hD := PParabolic.Boundary.Internal.Necessity.timeSmoothing_deriv_add_nonpos_of_distribution hY
      (integrableOn_zero : IntegrableOn (fun _ : ℝ => (0:ℝ)) (Ioo b T)) hweak' ε t ht
    simpa [PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing_eq_integral] using hD
  let ε : ℕ → {r : ℝ // 0 < r} := fun k => ⟨1/((k:ℝ)+1),by positivity⟩
  have hε : Tendsto (fun k => (ε k).val) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  let Ws : ℕ → ℝ → ℝ := fun k => PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing (ε k) W
  have hconv : Tendsto (fun k => eLpNorm (fun t => Ws k t-W t) p2.q volume) atTop (𝓝 0) := by
    apply PParabolic.Analysis.Internal.tendsto_eLpNorm_convolution_sub p2 hW2
      (fun k => (PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeKernel (ε k)).continuous)
      (fun k => PParabolic.FunctionSpaces.Internal.Evolution.hasCompactSupport_timeKernel (ε k))
      (fun k => PParabolic.FunctionSpaces.Internal.Evolution.timeKernel_nonneg (ε k)) (fun k => PParabolic.FunctionSpaces.Internal.Evolution.integral_timeKernel (ε k)) hε
    intro k s hs
    have hh : s ∈ Ioo (-(ε k).val) (ε k).val :=
      (congrArg (fun S : Set ℝ => s ∈ S) (PParabolic.FunctionSpaces.Internal.Evolution.support_timeKernel (ε k))).mp hs
    exact (abs_lt.mpr hh).le
  obtain ⟨σ,hσ,hlim⟩ := (tendstoInMeasure_of_tendsto_eLpNorm
    (ENNReal.ofReal_pos.mpr p2.pos).ne' hconv).exists_seq_tendsto_ae
  have hεσ : Tendsto (fun k => (ε (σ k)).val) atTop (𝓝 0) := hε.comp hσ.tendsto_atTop
  filter_upwards [ae_restrict_of_ae hlim,ae_restrict_mem measurableSet_Ioo] with s hslim hs
  filter_upwards [ae_restrict_of_ae hlim,ae_restrict_mem measurableSet_Ioo] with t htlim ht
  intro hst
  have hd : 0 < min (s-b) (T-t) := lt_min (sub_pos.mpr hs.1) (sub_pos.mpr ht.2)
  have horder : ∀ᶠ k in atTop, Ws (σ k) t ≤ Ws (σ k) s := by
    filter_upwards [hεσ.eventually (gt_mem_nhds hd)] with k hk
    have hsm := PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeSmoothing (ε (σ k)) hWloc
    have hdif : Differentiable ℝ (Ws (σ k)) := hsm.differentiable (by simp)
    have hanti : AntitoneOn (Ws (σ k)) (Icc s t) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hsm.continuous.continuousOn hdif.differentiableOn
      intro z hz
      apply hregularized
      have hzi := interior_subset hz
      constructor <;> linarith only [hzi.1,hzi.2,hk.trans_le (min_le_left _ _),hk.trans_le (min_le_right _ _)]
    exact hanti (left_mem_Icc.mpr hst.le) (right_mem_Icc.mpr hst.le) hst.le
  have hh := le_of_tendsto_of_tendsto htlim hslim horder
  change W t ≤ W s at hh
  simpa only [W,indicator_of_mem hs,indicator_of_mem ht] using hh

end Wiener.Necessity
namespace Wiener.Necessity
private theorem original_difference_L2_ae_antitone
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∀ (n : ℕ) (D : Set (PParabolic.Space n)) (_hD : IsOpen D)
      (b T : ℝ) (_hbt : b < T)
      (u v : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T u Gu →
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T v Gv →
      (∃ B : ℝ, ∀ᵐ t ∂volume.restrict (Ioo b T),
        MemLp (fun x => u (x,t)) 2 (volume.restrict D) ∧
        MemLp (fun x => v (x,t)) 2 (volume.restrict D) ∧
        (∫ x in D, |u (x,t)|^2)+(∫ x in D, |v (x,t)|^2) ≤ B) →
      (∃ B : ℝ, ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T,
        0 ≤ v y-u y ∧ v y-u y ≤ B) →
      (∀ᵐ t ∂volume.restrict (Ioo b T), ∃ w : PParabolic.FunctionSpaces.W10pFunction D p.q,
        (fun x => v (x,t)-u (x,t)) =ᵐ[volume.restrict D] w.toFun ∧
        (fun x i => (Gv (x,t)-Gu (x,t)) i) =ᵐ[volume.restrict D] w.grad) →
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T),
        (∀ y, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) y) →
        (∫ y, -(v y-u y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y+
          inner ℝ (PParabolic.Equation.pFlux p (Gv y)-PParabolic.Equation.pFlux p (Gu y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ≤ 0) →
      ∀ᵐ s ∂volume.restrict (Ioo b T), ∀ᵐ t ∂volume.restrict (Ioo b T), s < t →
        (∫ x in D, (v (x,t)-u (x,t))^2) ≤ ∫ x in D, (v (x,s)-u (x,s))^2 := by
  intro n D hD b T hbt u v Gu Gv hu hv hL2 hb htrace hres
  obtain ⟨cp,hcp,HP⟩ := PParabolic.Comparison.Internal.Necessity.difference_power_source p hp
  let E : ℝ → ℝ := fun t => ∫ x in D, (v (x,t)-u (x,t))^(2:ℝ)
  let G : ℝ → ℝ := fun t => ∫ x in D,
    ‖(((2+p.val-2)/p.val)*(v (x,t)-u (x,t))^((2+p.val-2)/p.val-1)) •
      (Gv (x,t)-Gu (x,t))‖^p.val
  let k : ℝ := cp*((2:ℝ)*(2-1)/(2+p.val-2)^p.val)
  have hk : 0 ≤ k := by
    dsimp [k]
    exact mul_nonneg hcp.le (div_nonneg (by norm_num) (Real.rpow_nonneg (by linarith [p.pos]) _))
  have hiE : IntegrableOn E (Ioo b T) :=
    (PParabolic.Comparison.Internal.Necessity.difference_power_value_integrable p n D b T u v Gu Gv hu hv hL2 hb 2 (by norm_num)).integral_prod_right
  have hiG : IntegrableOn G (Ioo b T) :=
    (difference_power_gradient_integrable_full p D hD b T u v Gu Gv hu hv hb 2 (by norm_num)).integral_prod_right
  obtain ⟨B,hB⟩ := difference_uniform_power_moment_bound D b T u v hL2 hb 2 (by norm_num)
  have hEb : ∃ B : ℝ, ∀ᵐ t ∂volume.restrict (Ioo b T), 0 ≤ E t ∧ E t ≤ B :=
    ⟨B,hB.mono fun _ ht => ht.2⟩
  have hweak (eta : ℝ → ℝ) (he : ContDiff ℝ (⊤ : ℕ∞) eta) (hc : HasCompactSupport eta)
      (hs : tsupport eta ⊆ Ioo b T) (h0 : ∀ t, 0 ≤ eta t) :
      (∫ t in Ioo b T, -E t*deriv eta t) ≤ 0 := by
    have hful := (HP n D hD b T hbt u v Gu Gv hu hv hL2 hb htrace hres 2 (by norm_num) eta he hc hs h0).2.2
    have heta : MemLp eta ∞ (volume.restrict (Ioo b T)) :=
      (he.continuous.memLp_of_hasCompactSupport hc).restrict _
    have hdeta : MemLp (deriv eta) ∞ (volume.restrict (Ioo b T)) :=
      ((he.continuous_deriv (by norm_num)).memLp_of_hasCompactSupport hc.deriv).restrict _
    have hneg : IntegrableOn (fun t => -E t*deriv eta t) (Ioo b T) := (hiE.neg.mul_of_top_right hdeta).congr (Eventually.of_forall fun t => mul_comm _ _)
    have hpos : IntegrableOn (fun t => k*eta t*G t) (Ioo b T) := by
      have hh := (hiG.mul_of_top_right heta).const_mul k
      exact hh.congr (Eventually.of_forall fun t => by change k*(eta t*G t) = k*eta t*G t;ring)
    apply le_trans (integral_mono_ae hneg (hneg.add hpos) ?_) hful
    exact Eventually.of_forall fun t => le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg hk (h0 t)) (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _))
  have hh := ae_antitone_of_distribution hiE hEb hweak
  simpa only [E,Real.rpow_two] using hh


end Wiener.Necessity

namespace Wiener.Necessity
private theorem exists_original_difference_uniform_L2_smoothing_constant_nonneg
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : Set (PParabolic.Space n)) (_hD : IsOpen D)
      (b T : ℝ) (_hbt : b < T)
      (u v : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T u Gu →
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T v Gv →
      (∃ B : ℝ, ∀ᵐ t ∂volume.restrict (Ioo b T),
        MemLp (fun x => u (x,t)) 2 (volume.restrict D) ∧
        MemLp (fun x => v (x,t)) 2 (volume.restrict D) ∧
        (∫ x in D, |u (x,t)|^2)+(∫ x in D, |v (x,t)|^2) ≤ B) →
      (∃ B : ℝ, ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T,
        0 ≤ v y-u y ∧ v y-u y ≤ B) →
      (∀ᵐ t ∂volume.restrict (Ioo b T), ∃ w : PParabolic.FunctionSpaces.W10pFunction D p.q,
        (fun x => v (x,t)-u (x,t)) =ᵐ[volume.restrict D] w.toFun ∧
        (fun x i => (Gv (x,t)-Gu (x,t)) i) =ᵐ[volume.restrict D] w.grad) →
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T),
        (∀ y, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) y) →
        (∫ y, -(v y-u y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y+
          inner ℝ (PParabolic.Equation.pFlux p (Gv y)-PParabolic.Equation.pFlux p (Gu y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ≤ 0) →
      ∀ L : ℝ, 0 ≤ L →
      (∀ᵐ t ∂volume.restrict (Ioo b T), (∫ x in D, (v (x,t)-u (x,t))^2) ≤ L^2) →
      ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D ((b+T)/2) T,
        v y-u y ≤ C*(T-b)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+2*p.val))*
          L^(2*p.val/((n:ℝ)*(p.val-2)+2*p.val)) := by
  obtain ⟨C,hC,HC⟩ := exists_original_difference_uniform_L2_smoothing_constant hn p hp
  refine ⟨C,hC,?_⟩
  intro D hD b T hbt u v Gu Gv hu hv hL2 hb htrace hres L hL hY
  rcases hL.eq_or_lt with hzero | hpos
  · subst L
    have hi : Integrable (fun y => (v y-u y)^(2:ℕ)) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
      simpa only [Real.rpow_two] using PParabolic.Comparison.Internal.Necessity.difference_power_value_integrable p n D b T u v Gu Gv hu hv hL2 hb 2 (by norm_num)
    have hiti : IntegrableOn (fun t => ∫ x in D, (v (x,t)-u (x,t))^2) (Ioo b T) := hi.integral_prod_right
    have hiz : Integrable (fun _ : ℝ => (0:ℝ)) (volume.restrict (Ioo b T)) := integrable_zero ℝ ℝ _
    have hceil : ∀ᵐ t ∂volume.restrict (Ioo b T), (∫ x in D, (v (x,t)-u (x,t))^(2:ℕ)) ≤ (0:ℝ) := by
      filter_upwards [hY] with t ht
      simpa only [zero_pow (by decide : (2:ℕ) ≠ 0)] using ht
    have hile := integral_mono_ae (f := fun t => ∫ x in D, (v (x,t)-u (x,t))^(2:ℕ))
      (g := fun _ : ℝ => (0:ℝ)) hiti hiz hceil
    have hI0 : (∫ y, (v y-u y)^2 ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) = 0 := by
      apply le_antisymm
      · exact (integral_prod_symm _ hi).le.trans (by simpa only [integral_zero] using hile)
      · exact integral_nonneg fun y => sq_nonneg _
    have hz : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, v y-u y = 0 := by
      have hh := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun y => sq_nonneg (v y-u y)) hi).mp hI0
      exact hh.mono fun y hy => by
        change (v y-u y)^2 = 0 at hy
        nlinarith only [hy]
    have hsub : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D ((b+T)/2) T ≤ PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T :=
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono (Subset.rfl) (show Ioo ((b+T)/2) T ⊆ Ioo b T from fun _ ht =>
        ⟨(by linarith only [hbt,ht.1]),ht.2⟩)
    have hz' : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D ((b+T)/2) T, v y-u y = 0 := ae_mono hsub hz
    have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hexp : 0 < 2*p.val/((n:ℝ)*(p.val-2)+2*p.val) := by
      exact div_pos (mul_pos (by norm_num) p.pos) (add_pos (mul_pos hn0 (sub_pos.mpr hp)) (mul_pos (by norm_num) p.pos))
    filter_upwards [hz'] with y hy
    rw [hy,Real.zero_rpow hexp.ne',mul_zero]
  · exact HC D hD b T hbt u v Gu Gv hu hv hL2 hb htrace hres L hpos hY

end Wiener.Necessity

namespace Wiener.Necessity

private lemma integral_mixed_difference_eq_integral {n : ℕ} (p : PParabolic.Exponent)
    (u v : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    {D : Set (PParabolic.Space n)} {b T : ℝ} {phi : PParabolic.Space n × ℝ → ℝ}
    (hs : tsupport phi ⊆ PParabolic.spaceTimeCylinder D b T) :
    (∫ y, -(v y-u y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi y+
      inner ℝ (PParabolic.Equation.pFlux p (Gv y)-PParabolic.Equation.pFlux p (Gu y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y)
      ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) =
    (∫ y, -(v y-u y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi y+
      inner ℝ (PParabolic.Equation.pFlux p (Gv y)-PParabolic.Equation.pFlux p (Gu y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y)
      ∂volume.prod volume) := by
  rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  have hn : y ∉ tsupport phi := fun hm => hy (hs hm)
  calc
    _ = PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v Gv phi y-PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u Gu phi y := by
      simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,inner_sub_left];ring
    _ = 0 := by
      rw [PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p v Gv phi hn,
        PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u Gu phi hn,sub_self]

private theorem mixed_difference_inequality_restrict {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (b T a c : ℝ) (hba : b ≤ a) (hcT : c ≤ T)
    (u v : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hres : ∀ phi : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T),
      (∀ y, 0 ≤ (phi : PParabolic.Space n × ℝ → ℝ) y) →
      (∫ y, -(v y-u y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi y+
        inner ℝ (PParabolic.Equation.pFlux p (Gv y)-PParabolic.Equation.pFlux p (Gu y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ≤ 0) :
    ∀ phi : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D a c),
      (∀ y, 0 ≤ (phi : PParabolic.Space n × ℝ → ℝ) y) →
      (∫ y, -(v y-u y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi y+
        inner ℝ (PParabolic.Equation.pFlux p (Gv y)-PParabolic.Equation.pFlux p (Gu y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c) ≤ 0 := by
  intro phi hphi
  have hs : tsupport (phi : PParabolic.Space n × ℝ → ℝ) ⊆ PParabolic.spaceTimeCylinder D b T := by
    intro y hy
    have ht := phi.property.2.2 hy
    exact ⟨ht.1,hba.trans_lt ht.2.1,ht.2.2.trans_le hcT⟩
  let psi : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T) :=
    ⟨phi.val,phi.property.1,phi.property.2.1,hs⟩
  rw [integral_mixed_difference_eq_integral p u v Gu Gv phi.property.2.2,
    ← integral_mixed_difference_eq_integral p u v Gu Gv hs]
  exact hres psi hphi

end Wiener.Necessity

namespace Wiener.Necessity
theorem _root_.PParabolic.Boundary.Internal.Necessity.exists_original_difference_L2_to_Linfty_constant
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : Set (PParabolic.Space n)) (_hD : IsOpen D)
      (b T : ℝ) (_hbt : b < T)
      (u v : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T u Gu →
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T v Gv →
      (∃ B : ℝ, ∀ᵐ t ∂volume.restrict (Ioo b T),
        MemLp (fun x => u (x,t)) 2 (volume.restrict D) ∧
        MemLp (fun x => v (x,t)) 2 (volume.restrict D) ∧
        (∫ x in D, |u (x,t)|^2)+(∫ x in D, |v (x,t)|^2) ≤ B) →
      (∃ B : ℝ, ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T,
        0 ≤ v y-u y ∧ v y-u y ≤ B) →
      (∀ᵐ t ∂volume.restrict (Ioo b T), ∃ w : PParabolic.FunctionSpaces.W10pFunction D p.q,
        (fun x => v (x,t)-u (x,t)) =ᵐ[volume.restrict D] w.toFun ∧
        (fun x i => (Gv (x,t)-Gu (x,t)) i) =ᵐ[volume.restrict D] w.grad) →
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T),
        (∀ y, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) y) →
        (∫ y, -(v y-u y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y+
          inner ℝ (PParabolic.Equation.pFlux p (Gv y)-PParabolic.Equation.pFlux p (Gu y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ≤ 0) →
      ∀ᵐ s ∂volume.restrict (Ioo b T), ∀ᵐ t ∂volume.restrict (Ioo s T),
        ∀ᵐ x ∂volume.restrict D,
          v (x,t)-u (x,t) ≤
            C*(t-s)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+2*p.val))*
              (eLpNorm (fun x => v (x,s)-u (x,s)) 2 (volume.restrict D)).toReal^
                (2*p.val/((n:ℝ)*(p.val-2)+2*p.val)) := by
  obtain ⟨C,hC,HC⟩ := Wiener.Necessity.exists_original_difference_uniform_L2_smoothing_constant_nonneg hn p hp
  refine ⟨C,hC,?_⟩
  intro D hD b T hbt u v Gu Gv hu hv hL2 hb htrace hres
  have horder := Wiener.Necessity.original_difference_L2_ae_antitone p hp n D hD b T hbt u v Gu Gv hu hv hL2 hb htrace hres
  obtain ⟨B2,hB2⟩ := PParabolic.Comparison.Internal.difference_uniform_slice_square_bound D b T u v hL2
  have hL20 := hL2
  filter_upwards [horder,hB2,ae_restrict_mem measurableSet_Ioo] with s hsorder hs2 hs
  let L : ℝ := (eLpNorm (fun x => v (x,s)-u (x,s)) 2 (volume.restrict D)).toReal
  have hL : 0 ≤ L := ENNReal.toReal_nonneg
  have hYeq : (∫ x in D, (v (x,s)-u (x,s))^2) = L^2 := by
    have hh := PParabolic.Boundary.Internal.Necessity.eLpNorm_toReal_power_eq_integral_norm (volume.restrict D) 2 (by norm_num) (by simpa using hs2.1)
    simpa only [Real.rpow_two,Real.norm_eq_abs,sq_abs,ENNReal.ofReal_ofNat,L] using hh.symm
  let alpha : ℝ := -(n:ℝ)/((n:ℝ)*(p.val-2)+2*p.val)
  let beta : ℝ := 2*p.val/((n:ℝ)*(p.val-2)+2*p.val)
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hd : 0 < (n:ℝ)*(p.val-2)+2*p.val := add_pos (mul_pos hn0 (sub_pos.mpr hp)) (mul_pos (by norm_num) p.pos)
  have halpha : alpha ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hn0.le) hd.le
  have hqbound (q : ℚ) (hsq : s < (q:ℝ)) (hqT : (q:ℝ) ≤ T) :
      ∀ᵐ t ∂volume.restrict (Ioo ((s+(q:ℝ))/2) (q:ℝ)), ∀ᵐ x ∂volume.restrict D,
        v (x,t)-u (x,t) ≤ C*((q:ℝ)-s)^alpha*L^beta := by
    have hsub : Ioo s (q:ℝ) ⊆ Ioo b T := fun _ ht => ⟨hs.1.trans ht.1,ht.2.trans_le hqT⟩
    have hprod := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono (Subset.rfl : D ⊆ D) hsub
    have huq := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict (h := hu) (Subset.rfl) hsub)
    have hvq := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict (h := hv) (Subset.rfl) hsub)
    have hL2q : ∃ B : ℝ, ∀ᵐ t ∂volume.restrict (Ioo s (q:ℝ)),
        MemLp (fun x => u (x,t)) 2 (volume.restrict D) ∧
        MemLp (fun x => v (x,t)) 2 (volume.restrict D) ∧
        (∫ x in D, |u (x,t)|^2)+(∫ x in D, |v (x,t)|^2) ≤ B := by
      obtain ⟨B,hB⟩ := hL20
      exact ⟨B,ae_mono (Measure.restrict_mono hsub le_rfl) hB⟩
    have hbq : ∃ B : ℝ, ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s (q:ℝ),
        0 ≤ v y-u y ∧ v y-u y ≤ B := by
      obtain ⟨B,hB⟩ := hb
      exact ⟨B,ae_mono hprod hB⟩
    have htrq : ∀ᵐ t ∂volume.restrict (Ioo s (q:ℝ)), ∃ w : PParabolic.FunctionSpaces.W10pFunction D p.q,
        (fun x => v (x,t)-u (x,t)) =ᵐ[volume.restrict D] w.toFun ∧
        (fun x i => (Gv (x,t)-Gu (x,t)) i) =ᵐ[volume.restrict D] w.grad :=
      ae_mono (Measure.restrict_mono hsub le_rfl) htrace
    have hYq : ∀ᵐ t ∂volume.restrict (Ioo s (q:ℝ)), (∫ x in D, (v (x,t)-u (x,t))^2) ≤ L^2 := by
      have ho : ∀ᵐ t ∂volume.restrict (Ioo s (q:ℝ)), s < t →
          (∫ x in D, (v (x,t)-u (x,t))^2) ≤ ∫ x in D, (v (x,s)-u (x,s))^2 :=
        ae_mono (Measure.restrict_mono hsub le_rfl) hsorder
      filter_upwards [ho,ae_restrict_mem measurableSet_Ioo] with t ht hmem
      exact (ht hmem.1).trans_eq hYeq
    have hq := HC D hD s q hsq u v Gu Gv huq hvq hL2q hbq htrq
      (Wiener.Necessity.mixed_difference_inequality_restrict p D b T s q hs.1.le hqT u v Gu Gv hres) L hL hYq
    exact Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hq)
  have hqeach (q : ℚ) : ∀ᵐ t ∂volume.restrict (Ioo s T),
      s < (q:ℝ) → (q:ℝ) ≤ T → t ∈ Ioo ((s+(q:ℝ))/2) (q:ℝ) →
      ∀ᵐ x ∂volume.restrict D, v (x,t)-u (x,t) ≤ C*((q:ℝ)-s)^alpha*L^beta := by
    by_cases hsq : s < (q:ℝ)
    · by_cases hqT : (q:ℝ) ≤ T
      · have hh := (ae_restrict_iff' measurableSet_Ioo).mp (hqbound q hsq hqT)
        filter_upwards [ae_restrict_of_ae hh] with t ht
        exact fun _ _ hmem => ht hmem
      · exact Eventually.of_forall fun _ _ h => (hqT h).elim
    · exact Eventually.of_forall fun _ h => (hsq h).elim
  filter_upwards [ae_all_iff.mpr hqeach,ae_restrict_mem measurableSet_Ioo] with t ht hmem
  have hgap : t < min (2*t-s) T := lt_min (by linarith only [hmem.1]) hmem.2
  obtain ⟨q,htq,hqhi⟩ := exists_rat_btwn hgap
  have hq2 := hqhi.trans_le (min_le_left _ _)
  have hqT := hqhi.trans_le (min_le_right _ _)
  have hsq : s < (q:ℝ) := hmem.1.trans htq
  have hmid : t ∈ Ioo ((s+(q:ℝ))/2) (q:ℝ) := ⟨by linarith only [hq2],htq⟩
  have hpoint := ht q hsq hqT.le hmid
  have htime : ((q:ℝ)-s)^alpha ≤ (t-s)^alpha :=
    Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hmem.1) (sub_le_sub_right htq.le s) halpha
  have hcoef : C*((q:ℝ)-s)^alpha*L^beta ≤ C*(t-s)^alpha*L^beta :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htime hC.le) (Real.rpow_nonneg hL _)
  exact hpoint.mono fun _ hx => hx.trans hcoef

end Wiener.Necessity

namespace Wiener.Necessity
private theorem exists_original_difference_L2_to_Linfty_norm_constant
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : Set (PParabolic.Space n)) (_hD : IsOpen D)
      (b T : ℝ) (_hbt : b < T)
      (u v : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T u Gu →
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T v Gv →
      (∃ B : ℝ, ∀ᵐ t ∂volume.restrict (Ioo b T),
        MemLp (fun x => u (x,t)) 2 (volume.restrict D) ∧
        MemLp (fun x => v (x,t)) 2 (volume.restrict D) ∧
        (∫ x in D, |u (x,t)|^2)+(∫ x in D, |v (x,t)|^2) ≤ B) →
      (∃ B : ℝ, ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T,
        0 ≤ v y-u y ∧ v y-u y ≤ B) →
      (∀ᵐ t ∂volume.restrict (Ioo b T), ∃ w : PParabolic.FunctionSpaces.W10pFunction D p.q,
        (fun x => v (x,t)-u (x,t)) =ᵐ[volume.restrict D] w.toFun ∧
        (fun x i => (Gv (x,t)-Gu (x,t)) i) =ᵐ[volume.restrict D] w.grad) →
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T),
        (∀ y, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) y) →
        (∫ y, -(v y-u y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y+
          inner ℝ (PParabolic.Equation.pFlux p (Gv y)-PParabolic.Equation.pFlux p (Gu y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ≤ 0) →
      ∀ᵐ s ∂volume.restrict (Ioo b T), ∀ᵐ t ∂volume.restrict (Ioo s T),
        eLpNorm (fun x => v (x,t)-u (x,t)) ∞ (volume.restrict D) ≤
          ENNReal.ofReal (C*(t-s)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+2*p.val))*
            (eLpNorm (fun x => v (x,s)-u (x,s)) 2 (volume.restrict D)).toReal^
              (2*p.val/((n:ℝ)*(p.val-2)+2*p.val))) := by
  obtain ⟨C,hC,HC⟩ := PParabolic.Boundary.Internal.Necessity.exists_original_difference_L2_to_Linfty_constant hn p hp
  refine ⟨C,hC,?_⟩
  intro D hD b T hbt u v Gu Gv hu hv hL2 hb htrace hres
  have hbound := HC D hD b T hbt u v Gu Gv hu hv hL2 hb htrace hres
  obtain ⟨B,hB⟩ := hb
  have hnnt : ∀ᵐ t ∂volume.restrict (Ioo b T), ∀ᵐ x ∂volume.restrict D,
      0 ≤ v (x,t)-u (x,t) := by
    have hh := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hB)
    exact hh.mono fun _ ht => ht.mono fun _ hx => hx.1
  filter_upwards [hbound,ae_restrict_mem measurableSet_Ioo] with s hs hmem
  have hnnsub : ∀ᵐ t ∂volume.restrict (Ioo s T), ∀ᵐ x ∂volume.restrict D,
      0 ≤ v (x,t)-u (x,t) := ae_mono (Measure.restrict_mono
        (show Ioo s T ⊆ Ioo b T from fun _ ht => ⟨hmem.1.trans ht.1,ht.2⟩) le_rfl) hnnt
  have hm : ∀ᵐ t ∂volume.restrict (Ioo b T),
      AEStronglyMeasurable (fun x => v (x,t)-u (x,t)) (volume.restrict D) := by
    exact (hv.value_memLp.aestronglyMeasurable.sub hu.value_memLp.aestronglyMeasurable).prodMk_right
  have hm' := ae_mono (Measure.restrict_mono
    (show Ioo s T ⊆ Ioo b T from fun _ ht => ⟨hmem.1.trans ht.1, ht.2⟩) le_rfl) hm
  filter_upwards [hs, hnnsub, hm'] with t ht hnnt hmeas
  rw [eLpNorm_exponent_top hmeas]
  apply eLpNormEssSup_le_of_ae_bound
  filter_upwards [ht,hnnt] with x hx hxn
  simpa only [Real.norm_eq_abs,abs_of_nonneg hxn] using hx

end Wiener.Necessity
