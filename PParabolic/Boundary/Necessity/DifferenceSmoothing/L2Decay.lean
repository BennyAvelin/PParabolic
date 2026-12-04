/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.BackgroundNash
public import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.Moments
public import PParabolic.Comparison.DifferenceEnergy.PowerSource
public import PParabolic.Regularity.Power.DistributionPrimitive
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

lemma _root_.PParabolic.Boundary.Internal.Necessity.eLpNorm_toReal_power_eq_integral_norm
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    (μ : Measure α) (r : ℝ) (hr : 0 < r) {f : α → E}
    (hf : MemLp f (ENNReal.ofReal r) μ) :
    (eLpNorm f (ENNReal.ofReal r) μ).toReal^r = ∫ x, ‖f x‖^r ∂μ := by
  have hi : Integrable (fun x => ‖f x‖^r) μ := by
    simpa only [ENNReal.toReal_ofReal hr.le] using
      hf.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top
  have hpow : eLpNorm f (ENNReal.ofReal r) μ ^ r = ∫⁻ x, ‖f x‖ₑ^r ∂μ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hr).ne'
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel hr.ne', ENNReal.rpow_one]
  rw [ENNReal.toReal_rpow, hpow,
    PParabolic.FunctionSpaces.Internal.lintegral_gradient_rpow_eq_ofReal_integral μ f r hr.le hi,
    ENNReal.toReal_ofReal (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) r)]

private lemma nash_source_exponents {n p : ℝ} (hn : 0 < n) (hp : 2 < p) :
    let θ := n*p/(2*(n*p+p-n))
    let lam := n*(p-2)+p
    0 < θ ∧ θ < 1 ∧ 0 < 1+lam/n ∧
      θ*(2*(1+lam/n)) = p ∧
      (1-θ)*(2*(1+lam/n)) = (lam+p)/n := by
  dsimp only
  have hp0 : 0 < p := lt_trans (by norm_num) hp
  have hd : 0 < n*p+p-n := by
    have hnp : 0 < n*(p-1) := mul_pos hn (by linarith only [hp])
    nlinarith only [hnp,hp0]
  have hl : 0 < n*(p-2)+p := add_pos (mul_pos hn (sub_pos.mpr hp)) hp0
  have hqeq : 2*(1+(n*(p-2)+p)/n) = 2*(n*p+p-n)/n := by
    field_simp [hn.ne']
    ring
  have hthetaeq : (n*p/(2*(n*p+p-n)))*(2*(1+(n*(p-2)+p)/n)) = p := by
    rw [hqeq]
    calc
      _ = p*((2*(n*p+p-n))*(2*(n*p+p-n))⁻¹)*(n*n⁻¹) := by
        simp only [div_eq_mul_inv]
        ring
      _ = p := by
        rw [mul_inv_cancel₀ (mul_ne_zero (by norm_num) hd.ne'),mul_inv_cancel₀ hn.ne']
        ring
  refine ⟨div_pos (mul_pos hn hp0) (mul_pos (by norm_num) hd), ?_, ?_, hthetaeq, ?_⟩
  · apply (div_lt_one (mul_pos (by norm_num : (0:ℝ)<2) hd)).mpr
    nlinarith only [hl,hp0]
  · exact add_pos zero_lt_one (div_pos hl hn)
  · calc
      _ = 2*(1+(n*(p-2)+p)/n) -
          (n*p/(2*(n*p+p-n)))*(2*(1+(n*(p-2)+p)/n)) := by ring
      _ = 2*(1+(n*(p-2)+p)/n)-p := by rw [hthetaeq]
      _ = (n*(p-2)+p+p)/n := by field_simp [hn.ne']; ring

/-- Nash gives the exact source lower diffusion power on every zero-trace
spatial domain. The constant is fixed before the domain and the original slice. -/
private theorem exists_zeroTrace_nash_lower_gradient_constant
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ c : ℝ, 0 < c ∧ ∀ (D : Set (PParabolic.Space n)), IsOpen D →
      ∀ (f : PParabolic.Space n → ℝ) (g : PParabolic.Space n → PParabolic.HilbertVec n),
      (∃ w : PParabolic.FunctionSpaces.W10pFunction D p.q,
        f =ᵐ[volume.restrict D] w.toFun ∧
        g =ᵐ[volume.restrict D] fun x => PParabolic.HilbertVec.ofVec (w.grad x)) →
      (∀ᵐ x ∂volume.restrict D, 0 ≤ f x) →
      ∀ M : ℝ, 0 < M →
      (∫⁻ x in D, ENNReal.ofReal (f x)) ≤ ENNReal.ofReal M →
      Integrable (fun x => (f x)^2) (volume.restrict D) ∧
      Integrable (fun x => ‖g x‖^p.val) (volume.restrict D) ∧
      c*M^(-(((n:ℝ)*(p.val-2)+p.val+p.val)/(n:ℝ)))*
        (∫ x in D, (f x)^2)^(1+((n:ℝ)*(p.val-2)+p.val)/(n:ℝ)) ≤
        ∫ x in D, ‖g x‖^p.val := by
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let θ : ℝ := (n:ℝ)*p.val/(2*((n:ℝ)*p.val+p.val-(n:ℝ)))
  let lam : ℝ := (n:ℝ)*(p.val-2)+p.val
  let q : ℝ := 1+lam/(n:ℝ)
  let m : ℝ := (lam+p.val)/(n:ℝ)
  obtain ⟨hθ0,hθ1,hq,hθeq,hβeq⟩ := nash_source_exponents hn0 hp
  change 0 < θ at hθ0
  change θ < 1 at hθ1
  change 0 < q at hq
  change θ*(2*q) = p.val at hθeq
  change (1-θ)*(2*q) = m at hβeq
  obtain ⟨C,hC,H⟩ := PParabolic.FunctionSpaces.Internal.exists_zeroTrace_nash_constant hn p hp
  let K : ℝ := (C:ℝ)^(2*q)
  have hC0 : 0 < (C:ℝ) := hC
  have hK : 0 < K := Real.rpow_pos_of_pos hC0 _
  refine ⟨K⁻¹, inv_pos.mpr hK, ?_⟩
  intro D hD f g htrace hf0 M hM hmass
  obtain ⟨w,hfw,hgw⟩ := htrace
  let μ := volume.restrict D
  have hwnn : ∀ᵐ x ∂μ, 0 ≤ w.toFun x := by
    filter_upwards [hf0,hfw] with x hx he
    rwa [← he]
  have hL1 : eLpNorm w.toFun 1 μ ≤ ENNReal.ofReal M := by
    rw [eLpNorm_one_eq_lintegral_enorm]
    calc
      _ = ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [hwnn,hfw] with x hx he
        rw [Real.enorm_eq_ofReal hx,← he]
      _ ≤ ENNReal.ofReal M := hmass
  have hw1 : MemLp w.toFun 1 μ :=
    ⟨w.memLp.1,hL1.trans_lt ENNReal.ofReal_lt_top⟩
  obtain ⟨hw2,hNash⟩ := H D hD w hw1
  have hwg : MemLp (fun x => PParabolic.HilbertVec.ofVec (w.grad x)) p.q μ :=
    MemLp.of_eval_piLp fun i => w.gradMemLp i
  have hRfin : (C:ℝ≥0∞) *
      eLpNorm (fun x => PParabolic.HilbertVec.ofVec (w.grad x)) p.q μ ^ θ *
      eLpNorm w.toFun 1 μ ^ (1-θ) ≠ ⊤ :=
    ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.coe_ne_top
        (ENNReal.rpow_ne_top_of_nonneg hθ0.le hwg.2.ne))
      (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hθ1.le) hw1.2.ne)
  have hN := ENNReal.toReal_mono hRfin hNash
  simp only [ENNReal.toReal_mul,← ENNReal.toReal_rpow,ENNReal.coe_toReal] at hN
  have hUM : (eLpNorm w.toFun 1 μ).toReal ≤ M := by
    simpa only [ENNReal.toReal_ofReal hM.le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hL1
  have hN' : (eLpNorm w.toFun 2 μ).toReal ≤
      (C:ℝ)*(eLpNorm (fun x => PParabolic.HilbertVec.ofVec (w.grad x)) p.q μ).toReal^θ * M^(1-θ) :=
    hN.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow ENNReal.toReal_nonneg hUM (sub_nonneg.mpr hθ1.le))
      (mul_nonneg C.coe_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)))
  have hPower := Real.rpow_le_rpow (z := 2*q) ENNReal.toReal_nonneg hN' (by positivity)
  rw [Real.mul_rpow (mul_nonneg C.coe_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _))
      (Real.rpow_nonneg hM.le _), Real.mul_rpow C.coe_nonneg
      (Real.rpow_nonneg ENNReal.toReal_nonneg _),
    ← Real.rpow_mul ENNReal.toReal_nonneg, ← Real.rpow_mul hM.le,hθeq,hβeq] at hPower
  have hiw : Integrable (fun x => (w.toFun x)^2) μ := hw2.integrable_sq
  have hig : Integrable (fun x => ‖PParabolic.HilbertVec.ofVec (w.grad x)‖^p.val) μ := by
    simpa only [PParabolic.Exponent.q_toReal] using hwg.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
  have hLsq : (eLpNorm w.toFun 2 μ).toReal^(2:ℝ) = ∫ x, (w.toFun x)^2 ∂μ := by
    have he := PParabolic.Boundary.Internal.Necessity.eLpNorm_toReal_power_eq_integral_norm μ 2 (by norm_num)
      (by simpa only [ENNReal.ofReal_ofNat] using hw2)
    simpa only [ENNReal.ofReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs] using he
  have hGpow : (eLpNorm (fun x => PParabolic.HilbertVec.ofVec (w.grad x)) p.q μ).toReal^p.val =
      ∫ x, ‖PParabolic.HilbertVec.ofVec (w.grad x)‖^p.val ∂μ :=
    PParabolic.Boundary.Internal.Necessity.eLpNorm_toReal_power_eq_integral_norm μ p.val p.pos hwg
  rw [Real.rpow_mul ENNReal.toReal_nonneg,hLsq,hGpow] at hPower
  have hfi : Integrable (fun x => (f x)^2) μ := hiw.congr (hfw.pow_const 2).symm
  have hgi : Integrable (fun x => ‖g x‖^p.val) μ :=
    hig.congr ((hgw.fun_comp norm).fun_comp (fun r : ℝ => r^p.val)).symm
  have hYeq : (∫ x, (w.toFun x)^2 ∂μ) = ∫ x, (f x)^2 ∂μ :=
    integral_congr_ae (hfw.pow_const 2).symm
  have hEeq : (∫ x, ‖PParabolic.HilbertVec.ofVec (w.grad x)‖^p.val ∂μ) = ∫ x, ‖g x‖^p.val ∂μ :=
    integral_congr_ae ((hgw.fun_comp norm).fun_comp (fun r : ℝ => r^p.val)).symm
  rw [hYeq,hEeq] at hPower
  refine ⟨hfi,hgi,?_⟩
  change K⁻¹*M^(-m)*(∫ x, (f x)^2 ∂μ)^q ≤ ∫ x, ‖g x‖^p.val ∂μ
  have hmul := mul_le_mul_of_nonneg_left hPower
    (mul_nonneg (inv_nonneg.mpr hK.le) (Real.rpow_nonneg hM.le (-m)))
  have hscale : (K⁻¹*M^(-m))*(K*(∫ x, ‖g x‖^p.val ∂μ)*M^m) =
      ∫ x, ‖g x‖^p.val ∂μ := by
    rw [Real.rpow_neg hM.le]
    field_simp [hK.ne', (Real.rpow_pos_of_pos hM m).ne']
  exact hmul.trans_eq hscale

/-- The Nash lower bound and the L² energy inequality imply the nonlinear ODE
for the original mixed difference. -/
private theorem exists_original_difference_nash_ode_constant
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ c : ℝ, 0 < c ∧ ∀ (D : Set (PParabolic.Space n)) (hD : IsOpen D)
      (b T : ℝ) (hbt : b < T)
      (u v : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T u Gu →
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T v Gv →
      (∃ C : ℝ, ∀ᵐ t ∂volume.restrict (Ioo b T),
        MemLp (fun x => u (x,t)) 2 (volume.restrict D) ∧
        MemLp (fun x => v (x,t)) 2 (volume.restrict D) ∧
        (∫ x in D, |u (x,t)|^2)+(∫ x in D, |v (x,t)|^2) ≤ C) →
      (∃ B : ℝ, ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T,
        0 ≤ v y-u y ∧ v y-u y ≤ B) →
      (∀ᵐ t ∂volume.restrict (Ioo b T), ∃ w : PParabolic.FunctionSpaces.W10pFunction D p.q,
        (fun x => v (x,t)-u (x,t)) =ᵐ[volume.restrict D] w.toFun ∧
        (fun x i => (Gv (x,t)-Gu (x,t)) i) =ᵐ[volume.restrict D] w.grad) →
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T),
        (∀ y, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) y) →
        (∫ y, -(v y-u y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y +
          inner ℝ (PParabolic.Equation.pFlux p (Gv y)-PParabolic.Equation.pFlux p (Gu y))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y)
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ≤ 0) →
      ∀ M : ℝ, 0 < M →
      (∀ᵐ t ∂volume.restrict (Ioo b T),
        (∫⁻ x in D, ENNReal.ofReal (v (x,t)-u (x,t))) ≤ ENNReal.ofReal M) →
      let lam := (n:ℝ)*(p.val-2)+p.val
      let Y := fun t : ℝ => ∫ x in D, (v (x,t)-u (x,t))^2
      IntegrableOn Y (Ioo b T) ∧
      IntegrableOn (fun t => (Y t)^(1+lam/(n:ℝ))) (Ioo b T) ∧
      (∃ B : ℝ, ∀ᵐ t ∂volume.restrict (Ioo b T), 0 ≤ Y t ∧ Y t ≤ B) ∧
      ∀ eta : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) eta → HasCompactSupport eta →
        tsupport eta ⊆ Ioo b T → (∀ t, 0 ≤ eta t) →
        (∫ t in Ioo b T, -Y t*deriv eta t +
          c*M^(-((lam+p.val)/(n:ℝ)))*(Y t)^(1+lam/(n:ℝ))*eta t) ≤ 0 := by
  obtain ⟨cN,hcN,HN⟩ := exists_zeroTrace_nash_lower_gradient_constant hn p hp
  obtain ⟨cp,hcp,HP⟩ := PParabolic.Comparison.Internal.Necessity.difference_power_source p hp
  let d : ℝ := cp*(2/p.val^p.val)
  have hd : 0 < d := mul_pos hcp (div_pos (by norm_num) (Real.rpow_pos_of_pos p.pos _))
  refine ⟨d*cN,mul_pos hd hcN,?_⟩
  intro D hD b T hbt u v Gu Gv hu hv hL2 hbounded htrace hres M hM hmass
  dsimp only
  let nu := volume.restrict (Ioo b T)
  let mu := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T
  let lam : ℝ := (n:ℝ)*(p.val-2)+p.val
  let q : ℝ := 1+lam/(n:ℝ)
  let m : ℝ := (lam+p.val)/(n:ℝ)
  let Y := fun t : ℝ => ∫ x in D, (v (x,t)-u (x,t))^2
  let E := fun t : ℝ => ∫ x in D, ‖Gv (x,t)-Gu (x,t)‖^p.val
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hq : 0 < q := (nash_source_exponents hn0 hp).2.2.1
  have hY0 (t : ℝ) : 0 ≤ Y t := integral_nonneg fun _ => sq_nonneg _
  obtain ⟨hu2,hv2⟩ := PParabolic.Comparison.Internal.Necessity.difference_originals_memLp_two p n D b T u v Gu Gv hu hv hL2
  have hiW : Integrable (fun y => (v y-u y)^2) mu := (hv2.sub hu2).integrable_sq
  have hiY : Integrable Y nu := hiW.integral_prod_right
  have hiG : Integrable (fun y : PParabolic.Space n × ℝ => ‖Gv y-Gu y‖^p.val) mu := by
    simpa only [PParabolic.Exponent.q_toReal,Pi.sub_apply] using
      (hv.gradient_memLp.sub hu.gradient_memLp).integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
  have hiE : Integrable E nu := hiG.integral_prod_right
  obtain ⟨B,hB⟩ := PParabolic.Comparison.Internal.difference_uniform_slice_square_bound D b T u v hL2
  have hYbound : ∀ᵐ t ∂nu, 0 ≤ Y t ∧ Y t ≤ B :=
    hB.mono fun t ht => ⟨hY0 t,ht.2⟩
  let : IsFiniteMeasure nu := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hiYq : Integrable (fun t => (Y t)^q) nu := by
    apply (integrable_const ((max B 0)^q)).mono'
      ((Real.continuous_rpow_const hq.le).comp_aestronglyMeasurable hiY.aestronglyMeasurable)
    filter_upwards [hYbound] with t ht
    rw [Real.norm_of_nonneg (Real.rpow_nonneg ht.1 _)]
    exact Real.rpow_le_rpow ht.1 (ht.2.trans (le_max_left B 0)) hq.le
  obtain ⟨B0,hB0⟩ := hbounded
  have hnn : ∀ᵐ t ∂nu, ∀ᵐ x ∂volume.restrict D, 0 ≤ v (x,t)-u (x,t) :=
    (Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hB0)).mono
      fun _ ht => ht.mono fun _ hx => hx.1
  have hpoint : ∀ᵐ t ∂nu, cN*M^(-m)*(Y t)^q ≤ E t := by
    filter_upwards [htrace,hnn,hmass] with t ht hnt hmt
    obtain ⟨w,hwt,hwg⟩ := ht
    have hg : (fun x => Gv (x,t)-Gu (x,t)) =ᵐ[volume.restrict D]
        fun x => PParabolic.HilbertVec.ofVec (w.grad x) := by
      filter_upwards [hwg] with x hx
      exact PiLp.ext (congrFun hx)
    exact (HN D hD _ _ ⟨w,hwt,hg⟩ hnt M hM hmt).2.2
  refine ⟨hiY,hiYq,⟨B,hYbound⟩,?_⟩
  intro eta heta hc hs heta0
  have hpower := (HP n D hD b T hbt u v Gu Gv hu hv hL2
    ⟨B0,hB0⟩ htrace hres 2 (by norm_num) eta heta hc hs heta0).2.2
  have hpadd : (2:ℝ)+p.val-2 = p.val := by ring
  have hratio : p.val/p.val = 1 := div_self p.pos.ne'
  simp only [hpadd,hratio,sub_self,Real.rpow_zero,one_mul,one_smul,Real.rpow_two,
    show (2:ℝ)*(2-1)=2 by norm_num] at hpower
  change (∫ t in Ioo b T, -Y t*deriv eta t+d*eta t*E t) ≤ 0 at hpower
  obtain ⟨Ceta,hCeta⟩ := heta.continuous.norm.bddAbove_range_of_hasCompactSupport hc.norm
  have hEeta : Integrable (fun t => d*eta t*E t) nu := by
    have hi := hiE.bdd_mul heta.continuous.aestronglyMeasurable
      (Eventually.of_forall fun t => hCeta (mem_range_self t))
    exact (hi.const_mul d).congr (Eventually.of_forall fun t => by ring)
  have hYqeta : Integrable (fun t => (d*cN)*M^(-m)*(Y t)^q*eta t) nu := by
    have hi := (hiYq.mul_bdd heta.continuous.aestronglyMeasurable
      (Eventually.of_forall fun t => hCeta (mem_range_self t))).const_mul ((d*cN)*M^(-m))
    exact hi.congr (Eventually.of_forall fun t => by ring)
  obtain ⟨Cd,hCd⟩ := (heta.continuous_deriv (by simp)).norm.bddAbove_range_of_hasCompactSupport hc.deriv.norm
  have htime : Integrable (fun t => -Y t*deriv eta t) nu :=
    hiY.neg.mul_bdd (heta.continuous_deriv (by simp)).aestronglyMeasurable
      (Eventually.of_forall fun t => hCd (mem_range_self t))
  apply le_trans (integral_mono_ae (htime.add hYqeta) (htime.add hEeta) ?_) hpower
  filter_upwards [hpoint] with t ht
  have hh := mul_le_mul_of_nonneg_left ht (mul_nonneg hd.le (heta0 t))
  change -Y t*deriv eta t+(d*cN)*M^(-m)*(Y t)^q*eta t ≤
    -Y t*deriv eta t+d*eta t*E t
  calc
    _ = -Y t*deriv eta t+d*eta t*(cN*M^(-m)*(Y t)^q) := by ring
    _ ≤ -Y t*deriv eta t+d*eta t*E t := by linarith only [hh]

end Wiener.Necessity

namespace Wiener.Necessity

lemma _root_.PParabolic.Boundary.Internal.Necessity.absolutelyContinuous_comp_lipschitzOn
    {Y F : ℝ → ℝ} {b T : ℝ} {S : Set ℝ} {K : ℝ≥0}
    (hY : AbsolutelyContinuousOnInterval Y b T)
    (hF : LipschitzOnWith K F S)
    (hmap : ∀ t ∈ uIcc b T, Y t ∈ S) :
    AbsolutelyContinuousOnInterval (fun t => F (Y t)) b T := by
  rw [absolutelyContinuousOnInterval_iff] at hY ⊢
  intro ε hε
  have hK : 0 < (K : ℝ) + 1 := by positivity
  obtain ⟨δ,hδ,H⟩ := hY (ε / ((K : ℝ) + 1)) (div_pos hε hK)
  refine ⟨δ,hδ,?_⟩
  intro E hE hlen
  calc
    _ ≤ ((K : ℝ) + 1) *
        ∑ i ∈ Finset.range E.1, dist (Y (E.2 i).1) (Y (E.2 i).2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      exact (hF.dist_le_mul _ (hmap _ (hE.1 i hi).1)
        _ (hmap _ (hE.1 i hi).2)).trans
        (mul_le_mul_of_nonneg_right (by linarith : (K : ℝ) ≤ (K : ℝ)+1)
          dist_nonneg)
    _ < ((K : ℝ) + 1) * (ε / ((K : ℝ) + 1)) :=
      mul_lt_mul_of_pos_left (H E hE hlen) hK
    _ = ε := mul_div_cancel₀ ε hK.ne'

/-- Integrating the scalar nonlinear dissipation discards the finite initial
energy. Positivity is needed only at the final time; the zero case is included. -/
private theorem scalar_power_decay_of_absolutelyContinuous
    {Y : ℝ → ℝ} {b t c a : ℝ} (hbt : b < t) (hc : 0 < c) (ha : 0 < a)
    (hY : AbsolutelyContinuousOnInterval Y b t)
    (hanti : AntitoneOn Y (Icc b t))
    (hnonneg : ∀ s ∈ Icc b t, 0 ≤ Y s)
    (hode : ∀ᵐ s ∂volume.restrict (Ioo b t),
      deriv Y s ≤ -c * (Y s)^(1+a)) :
    Y t ≤ (c*a*(t-b))^(-1/a) := by
  by_cases hzero : Y t = 0
  · rw [hzero]
    exact Real.rpow_nonneg (by positivity) _
  have hpos : 0 < Y t := (hnonneg t (right_mem_Icc.mpr hbt.le)).lt_of_ne' hzero
  have hmap : ∀ s ∈ Icc b t, Y s ∈ Icc (Y t) (Y b) := by
    intro s hs
    exact ⟨hanti hs (right_mem_Icc.mpr hbt.le) hs.2,
      hanti (left_mem_Icc.mpr hbt.le) hs hs.1⟩
  have hpow : ContDiffOn ℝ 1 (fun x : ℝ => x^(-a)) (Icc (Y t) (Y b)) := by
    intro x hx
    exact (Real.contDiffAt_rpow_const (n := 1)
      (Or.inl (ne_of_gt (hpos.trans_le hx.1)))).contDiffWithinAt
  obtain ⟨K,hK⟩ := hpow.exists_lipschitzOnWith (by norm_num) (convex_Icc _ _) isCompact_Icc
  let Z : ℝ → ℝ := fun s => (Y s)^(-a)
  have hmap' : ∀ s ∈ uIcc b t, Y s ∈ Icc (Y t) (Y b) := by
    simpa only [uIcc_of_le hbt.le] using hmap
  have hZ : AbsolutelyContinuousOnInterval Z b t :=
    PParabolic.Boundary.Internal.Necessity.absolutelyContinuous_comp_lipschitzOn (Y := Y) (F := fun x : ℝ => x^(-a))
      (b := b) (T := t) (S := Icc (Y t) (Y b)) (K := K) hY hK hmap'
  have hder : ∀ᵐ s ∂volume.restrict (Ioo b t), c*a ≤ deriv Z s := by
    filter_upwards [hode, ae_restrict_of_ae hY.ae_differentiableAt,
      ae_restrict_mem measurableSet_Ioo] with s hs hd hsI
    have hscc : s ∈ Icc b t := Ioo_subset_Icc_self hsI
    have hYs : 0 < Y s := hpos.trans_le (hmap s hscc).1
    have hdY := (hd (by simpa only [uIcc_of_le hbt.le] using hscc)).hasDerivAt
    have hdZ : HasDerivAt Z ((-a)*(Y s)^(-a-1)*deriv Y s) s :=
      (Real.hasDerivAt_rpow_const (Or.inl hYs.ne')).comp s hdY
    have hcancel : (Y s)^(-a-1)*(Y s)^(1+a) = 1 := by
      rw [← Real.rpow_add hYs, show -a-1+(1+a) = 0 by ring, Real.rpow_zero]
    have hcoef : (-a)*(Y s)^(-a-1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le)
        (Real.rpow_nonneg hYs.le _)
    rw [hdZ.deriv]
    calc
      c*a = a*c*((Y s)^(-a-1)*(Y s)^(1+a)) := by rw [hcancel]; ring
      _ = ((-a)*(Y s)^(-a-1))*(-c*(Y s)^(1+a)) := by ring
      _ ≤ ((-a)*(Y s)^(-a-1))*deriv Y s := mul_le_mul_of_nonpos_left hs hcoef
  have hZi : IntegrableOn (deriv Z) (Ioo b t) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hbt.le).mp hZ.intervalIntegrable_deriv
  have hconst : IntegrableOn (fun _ : ℝ => c*a) (Ioo b t) :=
    integrableOn_const measure_Ioo_lt_top.ne
  have hInt := integral_mono_ae hconst hZi hder
  have hFTC := hZ.integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le hbt.le, integral_Ioc_eq_integral_Ioo] at hFTC
  have hconstInt : (∫ s in Ioo b t, c*a) = c*a*(t-b) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hbt.le,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [hconstInt,hFTC] at hInt
  have hZb : 0 ≤ Z b := Real.rpow_nonneg (hnonneg b (left_mem_Icc.mpr hbt.le)) _
  have hbound : c*a*(t-b) ≤ (Y t)^(-a) := by
    change c*a*(t-b) ≤ Z t
    linarith only [hInt,hZb]
  have hbase : 0 < c*a*(t-b) := mul_pos (mul_pos hc ha) (sub_pos.mpr hbt)
  have hfinal := Real.rpow_le_rpow_of_nonpos hbase hbound
    (show -1/a ≤ 0 by exact div_nonpos_of_nonpos_of_nonneg (by norm_num) ha.le)
  rw [← Real.rpow_mul hpos.le,
    show (-a)*(-1/a) = 1 by field_simp [ha.ne'], Real.rpow_one] at hfinal
  exact hfinal

open Evolution

/-- The literal nonnegative unit-mass time kernel preserves positivity and
satisfies Jensen for the actual bounded scalar profile. -/
private lemma timeSmoothing_nonneg_power_le
    (p : PParabolic.Exponent) {W : ℝ → ℝ} (hW : AEStronglyMeasurable W volume)
    {B : ℝ} (hbound : ∀ᵐ s ∂volume, 0 ≤ W s ∧ W s ≤ B)
    (ε : {r : ℝ // 0 < r}) (t : ℝ) :
    0 ≤ PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε W t ∧
      (PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε W t)^p.val ≤ PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε (fun s => (W s)^p.val) t := by
  have hc := (PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeKernel ε).continuous
  have htrans : ∀ᵐ s ∂volume, 0 ≤ W (t-s) ∧ W (t-s) ≤ B :=
    (volume.measurePreserving_sub_left t).quasiMeasurePreserving.ae hbound
  have hpos : 0 ≤ PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε W t := by
    rw [PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing_eq_integral]
    apply integral_nonneg_of_ae
    filter_upwards [htrans] with s hs
    exact mul_nonneg (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel_nonneg ε s) hs.1
  refine ⟨hpos,?_⟩
  let ν := volume.withDensity (fun s => ENNReal.ofReal (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε s))
  let : IsProbabilityMeasure ν := PParabolic.Regularity.Internal.LocalEnergy.Weak.compact_scalar_kernel_probability
    hc (PParabolic.FunctionSpaces.Internal.Evolution.hasCompactSupport_timeKernel ε) (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel_nonneg ε) (PParabolic.FunctionSpaces.Internal.Evolution.integral_timeKernel ε)
  have hνac : ν ≪ volume := withDensity_absolutelyContinuous _ _
  have hcomp : AEStronglyMeasurable (fun s => W (t-s)) volume :=
    hW.comp_measurePreserving (volume.measurePreserving_sub_left t)
  have htransν : ∀ᵐ s ∂ν, 0 ≤ W (t-s) ∧ W (t-s) ≤ B := hνac.ae_le htrans
  have hmem : MemLp (fun s => W (t-s)) p.q ν :=
    MemLp.of_bound (hcomp.mono_ac hνac) B (htransν.mono
      fun s hs => by rw [Real.norm_of_nonneg hs.1];exact hs.2)
  have hJ := PParabolic.Existence.Internal.Replacement.norm_integral_rpow_le ν p hmem
  dsimp only [ν] at hJ
  rw [PParabolic.Regularity.Internal.LocalEnergy.Weak.compact_scalar_kernel_integral hc (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel_nonneg ε),
    PParabolic.Regularity.Internal.LocalEnergy.Weak.compact_scalar_kernel_integral hc (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel_nonneg ε)] at hJ
  simp only [smul_eq_mul] at hJ
  change ‖PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε W t‖^p.val ≤ _ at hJ
  rw [Real.norm_of_nonneg hpos] at hJ
  apply hJ.trans_eq
  change (∫ s, PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε s*‖W (t-s)‖^p.val) =
    ∫ s, PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε s*(W (t-s))^p.val
  apply integral_congr_ae
  filter_upwards [htrans] with s hs
  rw [Real.norm_of_nonneg hs.1]

/-- Smooth time regularization of a compact-test distributional inequality
on the actual open interval. No time representative of the input is assumed. -/
lemma _root_.PParabolic.Boundary.Internal.Necessity.timeSmoothing_deriv_add_nonpos_of_distribution
    {Y F : ℝ → ℝ} {b T : ℝ}
    (hY : IntegrableOn Y (Ioo b T)) (hF : IntegrableOn F (Ioo b T))
    (hweak : ∀ eta : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) eta → HasCompactSupport eta →
      tsupport eta ⊆ Ioo b T → (∀ s, 0 ≤ eta s) →
      (∫ s in Ioo b T, -Y s*deriv eta s+F s*eta s) ≤ 0)
    (ε : {r : ℝ // 0 < r}) (t : ℝ) (ht : t ∈ Ioo (b+ε.val) (T-ε.val)) :
    deriv (PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε ((Ioo b T).indicator Y)) t +
      PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε ((Ioo b T).indicator F) t ≤ 0 := by
  let W := (Ioo b T).indicator Y
  let V := (Ioo b T).indicator F
  have hWi : Integrable W volume := hY.integrable_indicator measurableSet_Ioo
  have hVi : Integrable V volume := hF.integrable_indicator measurableSet_Ioo
  let theta : ℝ → ℝ := fun s => PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε (t-s)
  have htheta : ContDiff ℝ (⊤ : ℕ∞) theta :=
    (PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeKernel ε).comp (contDiff_const.sub contDiff_id)
  have hctheta : HasCompactSupport theta :=
    (PParabolic.FunctionSpaces.Internal.Evolution.hasCompactSupport_timeKernel ε).comp_homeomorph (Homeomorph.subLeft t)
  have hsk : tsupport (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε) ⊆ Icc (-ε.val) ε.val := by
    apply closure_minimal
    · rw [PParabolic.FunctionSpaces.Internal.Evolution.support_timeKernel];exact Ioo_subset_Icc_self
    · exact isClosed_Icc
  have hstheta : tsupport theta ⊆ Ioo b T := by
    have heq : theta = PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε ∘ Homeomorph.subLeft t := rfl
    rw [heq,tsupport_comp_eq_preimage]
    intro s hs
    have hh := hsk hs
    change -ε.val ≤ t-s ∧ t-s ≤ ε.val at hh
    constructor <;> linarith only [ht.1,ht.2,hh.1,hh.2]
  have hdtheta (s : ℝ) : deriv theta s = -deriv (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε) (t-s) := by
    have hd := (((PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeKernel ε).differentiable (by simp)) (t-s)).hasDerivAt.comp s
      ((hasDerivAt_const s t).sub (hasDerivAt_id s))
    simpa only [theta,Function.comp_def,zero_sub,mul_neg_one] using hd.deriv
  have hraw := hweak theta htheta hctheta hstheta (fun s => PParabolic.FunctionSpaces.Internal.Evolution.timeKernel_nonneg ε (t-s))
  have hdk := (PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeKernel ε).continuous_deriv (by simp)
  obtain ⟨Cd,hCd⟩ := hdk.norm.bddAbove_range_of_hasCompactSupport
    (PParabolic.FunctionSpaces.Internal.Evolution.hasCompactSupport_timeKernel ε).deriv.norm
  obtain ⟨Ck,hCk⟩ := (PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeKernel ε).continuous.norm.bddAbove_range_of_hasCompactSupport
    (PParabolic.FunctionSpaces.Internal.Evolution.hasCompactSupport_timeKernel ε).norm
  have hi1 : Integrable (fun s => W s*deriv (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε) (t-s)) volume :=
    hWi.mul_bdd (hdk.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun s => hCd (mem_range_self (t-s)))
  have hi2 : Integrable (fun s => V s*PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε (t-s)) volume :=
    hVi.mul_bdd htheta.continuous.aestronglyMeasurable
      (Eventually.of_forall fun s => hCk (mem_range_self (t-s)))
  have heq : (Ioo b T).indicator (fun s => -Y s*deriv theta s+F s*theta s) =
      fun s => W s*deriv (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε) (t-s)+V s*PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε (t-s) := by
    funext s
    by_cases hs : s ∈ Ioo b T
    · simp only [W,V,indicator_of_mem hs]
      rw [hdtheta]
      change -Y s*(-deriv (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε) (t-s))+F s*PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε (t-s) = _
      ring
    · simp only [W,V,indicator_of_notMem hs,zero_mul,zero_add]
  rw [← integral_indicator measurableSet_Ioo,heq,integral_add hi1 hi2] at hraw
  have hdW : deriv (PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε W) t =
      ∫ s, W s*deriv (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε) (t-s) := by
    rw [(PParabolic.FunctionSpaces.Internal.Evolution.hasDerivAt_timeSmoothing ε hWi.locallyIntegrable t).deriv,convolution_eq_swap]
    apply integral_congr_ae
    exact Eventually.of_forall fun s => mul_comm _ _
  have hV : PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε V t = ∫ s, V s*PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε (t-s) := by
    change (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] V) t = _
    rw [convolution_eq_swap]
    apply integral_congr_ae
    exact Eventually.of_forall fun s => mul_comm _ _
  rw [hdW,hV]
  exact hraw

/-- The scalar decay estimate holds for bounded nonnegative distributional
subsolutions, including profiles with arbitrary downward time jumps. -/
private theorem scalar_power_decay_of_distribution
    {Y : ℝ → ℝ} {b T c a : ℝ} (hc : 0 < c) (ha : 0 < a)
    (hY : IntegrableOn Y (Ioo b T))
    (hYpow : IntegrableOn (fun s => (Y s)^(1+a)) (Ioo b T))
    (hbound : ∃ B : ℝ, ∀ᵐ s ∂volume.restrict (Ioo b T), 0 ≤ Y s ∧ Y s ≤ B)
    (hweak : ∀ eta : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) eta → HasCompactSupport eta →
      tsupport eta ⊆ Ioo b T → (∀ s, 0 ≤ eta s) →
      (∫ s in Ioo b T, -Y s*deriv eta s+c*(Y s)^(1+a)*eta s) ≤ 0) :
    ∀ᵐ t ∂volume.restrict (Ioo b T), Y t ≤ (c*a*(t-b))^(-1/a) := by
  let q : PParabolic.Exponent := ⟨1+a,by linarith only [ha]⟩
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
    apply (memLp_indicator_iff_restrict measurableSet_Ioo).mpr
    apply MemLp.of_bound hY.aestronglyMeasurable (max B 0)
    filter_upwards [hB] with s hs
    rw [Real.norm_of_nonneg hs.1]
    exact hs.2.trans (le_max_left B 0)
  have hWi : Integrable W volume := hY.integrable_indicator measurableSet_Ioo
  have hWloc : LocallyIntegrable W := hWi.locallyIntegrable
  have hpositive (ε : {r : ℝ // 0 < r}) (t : ℝ) : 0 ≤ PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε W t :=
    (timeSmoothing_nonneg_power_le q hWi.aestronglyMeasurable hWbound ε t).1
  have hregularized (ε : {r : ℝ // 0 < r}) (t : ℝ)
      (ht : t ∈ Ioo (b+ε.val) (T-ε.val)) :
      deriv (PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε W) t ≤ -c*(PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε W t)^(1+a) := by
    have hD := PParabolic.Boundary.Internal.Necessity.timeSmoothing_deriv_add_nonpos_of_distribution hY
      (hYpow.const_mul c) hweak ε t ht
    have hJ := (timeSmoothing_nonneg_power_le q hWi.aestronglyMeasurable hWbound ε t).2
    have hFun : (Ioo b T).indicator (fun s => c*(Y s)^(1+a)) =
        fun s => c*(W s)^(1+a) := by
      funext s
      by_cases hs : s ∈ Ioo b T
      · simp only [W,indicator_of_mem hs]
      · simp only [W,indicator_of_notMem hs,Real.zero_rpow (by linarith only [ha] : 1+a ≠ 0),mul_zero]
    have hSmul : PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε ((Ioo b T).indicator (fun s => c*(Y s)^(1+a))) t =
        c*PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε (fun s => (W s)^(1+a)) t := by
      rw [hFun,PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing_eq_integral,PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing_eq_integral,← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall fun s => by change PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε s*(c*(W (t-s))^(1+a)) = _;ring
    rw [hSmul] at hD
    have hJc := mul_le_mul_of_nonneg_left hJ hc.le
    change c*(PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε W t)^(1+a) ≤ c*PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε (fun s => (W s)^(1+a)) t at hJc
    linarith only [hD,hJc]
  have hdecay (ε : {r : ℝ // 0 < r}) (t : ℝ)
      (ht : t ∈ Ioo (b+2*ε.val) (T-2*ε.val)) :
      PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε W t ≤ (c*a*(t-(b+2*ε.val)))^(-1/a) := by
    have hsm := PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeSmoothing ε hWloc
    have hsmd : Differentiable ℝ (PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε W) := hsm.differentiable (by simp)
    have hD (s : ℝ) (hs : s ∈ Icc (b+2*ε.val) t) :
        deriv (PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε W) s ≤ -c*(PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε W s)^(1+a) := by
      apply hregularized ε s
      constructor <;> linarith only [hs.1,hs.2,ht.2,ε.property]
    have hanti : AntitoneOn (PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε W) (Icc (b+2*ε.val) t) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hsm.continuous.continuousOn hsmd.differentiableOn
      intro s hs
      have hh := hD s (interior_subset hs)
      have hnonneg := mul_nonneg hc.le (Real.rpow_nonneg (hpositive ε s) (1+a))
      linarith only [hh,hnonneg]
    have hAC : AbsolutelyContinuousOnInterval (PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε W) (b+2*ε.val) t :=
      ((hsm.of_le (by norm_num)) : ContDiff ℝ 1 (PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε W)).contDiffOn.absolutelyContinuousOnInterval
    apply scalar_power_decay_of_absolutelyContinuous ht.1 hc ha hAC hanti
      (fun s _ => hpositive ε s)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact hD s (Ioo_subset_Icc_self hs)
  let ε : ℕ → {r : ℝ // 0 < r} := fun k => ⟨1/((k:ℝ)+1),by positivity⟩
  have hε : Tendsto (fun k => (ε k).val) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  let Ws : ℕ → ℝ → ℝ := fun k => PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing (ε k) W
  have hm (k : ℕ) : MemLp (Ws k) p2.q volume :=
    PParabolic.Analysis.Internal.memLp_convolution p2 hW2 (PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeKernel _).continuous
      (PParabolic.FunctionSpaces.Internal.Evolution.hasCompactSupport_timeKernel _) (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel_nonneg _) (PParabolic.FunctionSpaces.Internal.Evolution.integral_timeKernel _)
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
    (ENNReal.ofReal_pos.mpr p2.pos).ne' (fun k => (hm k).1) hW2.1 hconv).exists_seq_tendsto_ae
  have hεσ : Tendsto (fun k => (ε (σ k)).val) atTop (𝓝 0) := hε.comp hσ.tendsto_atTop
  apply (ae_restrict_iff' measurableSet_Ioo).mpr
  filter_upwards [hlim] with t ht htI
  have hdelta : 0 < min ((t-b)/2) ((T-t)/2) :=
    lt_min (half_pos (sub_pos.mpr htI.1)) (half_pos (sub_pos.mpr htI.2))
  have hevent : ∀ᶠ k in atTop, Ws (σ k) t ≤ (c*a*(t-(b+2*(ε (σ k)).val)))^(-1/a) := by
    filter_upwards [hεσ.eventually (gt_mem_nhds hdelta)] with k hk
    apply hdecay (ε (σ k)) t
    have h1 := hk.trans_le (min_le_left _ _)
    have h2 := hk.trans_le (min_le_right _ _)
    constructor <;> linarith only [h1,h2]
  have htime : Tendsto (fun k => c*a*(t-(b+2*(ε (σ k)).val))) atTop (𝓝 (c*a*(t-b))) := by
    simpa only [mul_zero,add_zero] using
      (tendsto_const_nhds.sub (tendsto_const_nhds.add (hεσ.const_mul 2))).const_mul (c*a)
  have hpowlim := htime.rpow_const (p := -1/a)
    (Or.inl (mul_pos (mul_pos hc ha) (sub_pos.mpr htI.1)).ne')
  have hresult := le_of_tendsto_of_tendsto ht hpowlim hevent
  change W t ≤ (c*a*(t-b))^(-1/a) at hresult
  rwa [show W t = Y t from indicator_of_mem htI Y] at hresult

end Wiener.Necessity

namespace Wiener.Necessity

/-- The original two-potential difference satisfies a distributional nonlinear
ODE and a domain-independent L² decay estimate, with constants selected before
the spatial domain and data. -/
private theorem exists_original_difference_L2_decay
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (D : Set (PParabolic.Space n)) (_hD : IsOpen D) (b T : ℝ) (_hbt : b < T)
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
        (∫ y, -(v y-u y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y +
          inner ℝ (PParabolic.Equation.pFlux p (Gv y)-PParabolic.Equation.pFlux p (Gu y))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y)
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ≤ 0) →
      ∀ M : ℝ, 0 < M →
      (∀ᵐ t ∂volume.restrict (Ioo b T),
        (∫⁻ x in D, ENNReal.ofReal (v (x,t)-u (x,t))) ≤ ENNReal.ofReal M) →
      let lam := (n:ℝ)*(p.val-2)+p.val
      let Y := fun t : ℝ => ∫ x in D, (v (x,t)-u (x,t))^2
      (∀ eta : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) eta → HasCompactSupport eta →
        tsupport eta ⊆ Ioo b T → (∀ t, 0 ≤ eta t) →
        (∫ t in Ioo b T, -Y t*deriv eta t+
          c*M^(-((lam+p.val)/(n:ℝ)))*(Y t)^(1+lam/(n:ℝ))*eta t) ≤ 0) ∧
      (∀ᵐ t ∂volume.restrict (Ioo b T),
        Integrable (fun x => (v (x,t)-u (x,t))^2) (volume.restrict D) ∧
        Y t ≤ C*M^(1+p.val/lam)*(t-b)^(-(n:ℝ)/lam)) := by
  obtain ⟨c,hc,H⟩ := exists_original_difference_nash_ode_constant hn p hp
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  let lam : ℝ := (n:ℝ)*(p.val-2)+p.val
  have hlam : 0 < lam := add_pos (mul_pos hn0 (sub_pos.mpr hp)) p.pos
  let a : ℝ := lam/(n:ℝ)
  have ha : 0 < a := div_pos hlam hn0
  let C : ℝ := (c*a)^(-1/a)
  have hC : 0 < C := Real.rpow_pos_of_pos (mul_pos hc ha) _
  refine ⟨C,c,hC,hc,?_⟩
  intro D hD b T hbt u v Gu Gv hu hv hL2 hbounded htrace hres M hM hmass
  dsimp only
  let Y := fun t : ℝ => ∫ x in D, (v (x,t)-u (x,t))^2
  let m : ℝ := (lam+p.val)/(n:ℝ)
  obtain ⟨hiY,hiYq,hYbound,hODE⟩ := H D hD b T hbt u v Gu Gv hu hv hL2 hbounded htrace hres M hM hmass
  have heff : 0 < c*M^(-m) := mul_pos hc (Real.rpow_pos_of_pos hM _)
  have hdecay := scalar_power_decay_of_distribution heff ha hiY hiYq hYbound hODE
  obtain ⟨B,hB⟩ := PParabolic.Comparison.Internal.difference_uniform_slice_square_bound D b T u v hL2
  refine ⟨hODE,?_⟩
  filter_upwards [hdecay,hB,ae_restrict_mem measurableSet_Ioo] with t ht hslice htI
  refine ⟨hslice.1.integrable_sq,ht.trans_eq ?_⟩
  have halpha : -1/a = -(n:ℝ)/lam := by
    dsimp only [a]
    field_simp [hn0.ne',hlam.ne']
  have hexp : (-m)*(-1/a) = 1+p.val/lam := by
    dsimp only [m,a]
    field_simp [hn0.ne',hlam.ne']
  calc
    (c*M^(-m)*a*(t-b))^(-1/a) = ((c*a)*M^(-m)*(t-b))^(-1/a) := by congr 1;ring
    _ = (c*a)^(-1/a)*M^((-m)*(-1/a))*(t-b)^(-1/a) := by
      rw [Real.mul_rpow (mul_nonneg (mul_nonneg hc.le ha.le) (Real.rpow_nonneg hM.le _))
        (sub_nonneg.mpr htI.1.le), Real.mul_rpow (mul_nonneg hc.le ha.le)
        (Real.rpow_nonneg hM.le _),← Real.rpow_mul hM.le]
    _ = C*M^(1+p.val/lam)*(t-b)^(-(n:ℝ)/lam) := by
      change C*M^((-m)*(-1/a))*(t-b)^(-1/a) = _
      rw [hexp,halpha]

/-- The original L² estimate includes the zero-mass case through the
zero-mass reduction for the same source difference. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.exists_original_difference_L2_bound
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (D : Set (PParabolic.Space n)) (_hD : IsOpen D) (b T : ℝ) (_hbt : b < T)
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
        (∫ y, -(v y-u y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y +
          inner ℝ (PParabolic.Equation.pFlux p (Gv y)-PParabolic.Equation.pFlux p (Gu y))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y)
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ≤ 0) →
      ∀ M : ℝ, 0 ≤ M →
      (∀ᵐ t ∂volume.restrict (Ioo b T),
        (∫⁻ x in D, ENNReal.ofReal (v (x,t)-u (x,t))) ≤ ENNReal.ofReal M) →
      let lam := (n:ℝ)*(p.val-2)+p.val
      let Y := fun t : ℝ => ∫ x in D, (v (x,t)-u (x,t))^2
      ∀ᵐ t ∂volume.restrict (Ioo b T),
        Integrable (fun x => (v (x,t)-u (x,t))^2) (volume.restrict D) ∧
        Y t ≤ C*M^(1+p.val/lam)*(t-b)^(-(n:ℝ)/lam) := by
  obtain ⟨C,_c,hC,_hc,H⟩ := Wiener.Necessity.exists_original_difference_L2_decay hn p hp
  refine ⟨C,hC,?_⟩
  intro D hD b T hbt u v Gu Gv hu hv hL2 hbounded htrace hres M hM hmass
  dsimp only
  rcases hM.eq_or_lt with hM0 | hMpos
  · have hMz : M = 0 := hM0.symm
    obtain ⟨cp,_hcp,_hmono,HM⟩ := PParabolic.Comparison.Internal.Necessity.difference_mass_power_energy p hp
    have hz := (HM n D hD b T hbt u v Gu Gv M hu hv hL2 hbounded htrace hres hmass).1 hMz
    obtain ⟨B,hB⟩ := PParabolic.Comparison.Internal.difference_uniform_slice_square_bound D b T u v hL2
    have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hlam : 0 < (n:ℝ)*(p.val-2)+p.val := add_pos (mul_pos hn0 (sub_pos.mpr hp)) p.pos
    have hbeta : 0 < 1+p.val/((n:ℝ)*(p.val-2)+p.val) := add_pos zero_lt_one (div_pos p.pos hlam)
    filter_upwards [hz,hB] with t ht hbtwo
    refine ⟨hbtwo.1.integrable_sq,?_⟩
    have hYzero : (∫ x in D, (v (x,t)-u (x,t))^2) = 0 := by
      calc
        _ = ∫ x in D, (0:ℝ) := by
          apply integral_congr_ae
          filter_upwards [ht] with x hx
          rw [hx,sub_self,zero_pow (by norm_num : 2 ≠ 0)]
        _ = 0 := by simp only [integral_zero]
    rw [hYzero,hMz,Real.zero_rpow hbeta.ne',mul_zero,zero_mul]
  · exact (H D hD b T hbt u v Gu Gv hu hv hL2 hbounded htrace hres M hMpos hmass).2

end Wiener.Necessity
