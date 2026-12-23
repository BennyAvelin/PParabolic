/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Nonlinear.Time.PrimitiveEnergy

public import Mathlib.Analysis.InnerProductSpace.Dual

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
public import PParabolic.FunctionSpaces.Sobolev.Multiplier.PowerCutoff
import Mathlib.Analysis.Convex.Deriv

/-! Differentiability and Taylor estimates for nonlinear primitive energies. -/

public section
noncomputable section
open MeasureTheory Set Filter Wiener Wiener.Evolution
open scoped Topology ENNReal NNReal
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy_frechet_and_remainder
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (J G : ℝ → ℝ) (M : ℝ≥0) (hJ : ∀ s, HasDerivAt J (G s) s)
    (hG : LipschitzWith M G) (hm : Monotone G)
    (q : α → ℝ) (hq : Measurable q) (B : ℝ) (hB : 0 ≤ B)
    (hq0 : ∀ x, 0 ≤ q x) (hqb : ∀ x, q x ≤ B) :
    ∃ d : Lp ℝ 2 μ → (Lp ℝ 2 μ →L[ℝ] ℝ),
      Continuous d ∧ Continuous (PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy (μ := μ) q J) ∧
      (∀ h : Lp ℝ 2 μ, Integrable (fun x => q x * J (h x)) μ ∧
        MemLp (fun x => q x * G (h x)) 2 μ ∧
        HasFDerivAt (PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy (μ := μ) q J) (d h) h) ∧
      (∀ h k : Lp ℝ 2 μ, d h k = ∫ x, q x * G (h x) * k x ∂μ) ∧
      ∀ h k : Lp ℝ 2 μ,
        |PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy q J (h+k) - PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy q J h - d h k| ≤
          (1/2 : ℝ) * B * (M : ℝ) * ‖k‖^2 := by
  let C : ℝ := B+1
  have hC : 0 < C := by dsimp [C]; linarith
  let q' : α → ℝ := fun x => q x / C
  have hq' : Measurable q' := hq.div_const C
  have hq'0 (x : α) : 0 ≤ q' x := div_nonneg (hq0 x) hC.le
  have hq'1 (x : α) : q' x ≤ 1 := by
    apply (div_le_one hC).mpr
    exact (hqb x).trans (by dsimp [C]; linarith)
  let v : Lp ℝ 2 μ → Lp ℝ 2 μ := fun h => C •
    PParabolic.FunctionSpaces.Internal.LocalEnergy.weightedMul q' hq' hq'0 hq'1 (PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveSuperposition hG h)
  have hv : Continuous v := by
    dsimp only [v]
    exact ((PParabolic.FunctionSpaces.Internal.LocalEnergy.weightedMul (μ := μ) q' hq' hq'0 hq'1).continuous.comp
      (PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.continuous_primitiveSuperposition (μ := μ) hG)).const_smul C
  have hvval (h : Lp ℝ 2 μ) : (v h : α → ℝ) =ᵐ[μ] fun x => q x * G (h x) := by
    filter_upwards [Lp.coeFn_smul C (PParabolic.FunctionSpaces.Internal.LocalEnergy.weightedMul q' hq' hq'0 hq'1 (PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveSuperposition hG h)),
      PParabolic.FunctionSpaces.Internal.LocalEnergy.coeFn_weightedMul q' hq' hq'0 hq'1 (PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveSuperposition hG h),
      PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.coeFn_primitiveSuperposition hG h] with x hs hw hg
    dsimp only [v]
    rw [hs, Pi.smul_apply, hw, hg, smul_eq_mul]
    dsimp only [q']
    field_simp
  let d : Lp ℝ 2 μ → (Lp ℝ 2 μ →L[ℝ] ℝ) := fun h =>
    InnerProductSpace.toDual ℝ (Lp ℝ 2 μ) (v h)
  have hphi : PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy (μ := μ) q J = fun h => C * PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy q' J h := by
    funext h
    rw [PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy, PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    dsimp only [q']
    field_simp
  have hi (h : Lp ℝ 2 μ) : Integrable (fun x => q x * J (h x)) μ := by
    have ht := (PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.integrable_weighted_primitive hJ hG q' hq' hq'0 hq'1 h).const_mul C
    convert ht using 1
    funext x
    dsimp only [q']
    field_simp
  have hsupport (x y : Lp ℝ 2 μ) :
      inner ℝ (x-y) (v y) ≤ PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy q J x - PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy q J y ∧
      PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy q J x - PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy q J y ≤ inner ℝ (x-y) (v x) := by
    rw [PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy,PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy,← integral_sub (hi x) (hi y), L2.inner_def,L2.inner_def]
    constructor
    · apply integral_mono_ae (L2.integrable_inner (x-y) (v y)) ((hi x).sub (hi y))
      filter_upwards [Lp.coeFn_sub x y, hvval y] with a hs hv'
      simp only [hs, Pi.sub_apply, hv', Real.inner_apply]
      have ht := mul_le_mul_of_nonneg_left (PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitive_sub_bounds hJ hm (x a) (y a)).1 (hq0 a)
      nlinarith only [ht]
    · apply integral_mono_ae ((hi x).sub (hi y)) (L2.integrable_inner (x-y) (v x))
      filter_upwards [Lp.coeFn_sub x y, hvval x] with a hs hv'
      simp only [hs, Pi.sub_apply, hv', Real.inner_apply]
      have ht := mul_le_mul_of_nonneg_left (PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitive_sub_bounds hJ hm (x a) (y a)).2 (hq0 a)
      nlinarith only [ht]
  have htaylor (x k : ℝ) : |J (x+k)-J x-G x*k| ≤ (1/2:ℝ)*(M:ℝ)*k^2 := by
    let f : ℝ → ℝ := fun t => J (x+t*k)-J x-t*(G x*k)
    let g : ℝ → ℝ := fun t => (G (x+t*k)-G x)*k
    have hd (t : ℝ) : HasDerivAt f (g t) t := by
      convert (((hJ (x+t*k)).comp t (((hasDerivAt_id t).mul_const k).const_add x)).sub_const (J x)).sub
        ((hasDerivAt_id t).mul_const (G x*k)) using 1 <;> first | rfl | ring
    have hg : Continuous g := ((hG.continuous.comp
      (continuous_const.add (continuous_id.mul continuous_const))).sub continuous_const).mul continuous_const
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
      (fun t _ => hd t) (hg.intervalIntegrable 0 1)
    have hbound (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖g t‖ ≤ (M:ℝ)*t*k^2 := by
      dsimp only [g]
      rw [norm_mul]
      have hb := mul_le_mul_of_nonneg_right (hG.norm_sub_le (x+t*k) x) (norm_nonneg k)
      simp only [add_sub_cancel_left, norm_mul, Real.norm_of_nonneg ht.1] at hb
      calc
        _ ≤ ((M:ℝ)*(t*‖k‖))*‖k‖ := hb
        _ = _ := by simp only [Real.norm_eq_abs]; rw [← sq_abs k]; ring
    calc
      _ = ‖∫ t in (0:ℝ)..1, g t‖ := by
        rw [he]
        simp only [f,one_mul,zero_mul,add_zero,sub_zero,sub_self,Real.norm_eq_abs]
      _ ≤ ∫ t in (0:ℝ)..1, ‖g t‖ := intervalIntegral.norm_integral_le_integral_norm (by norm_num)
      _ ≤ ∫ t in (0:ℝ)..1, (M:ℝ)*t*k^2 := intervalIntegral.integral_mono_on
        (by norm_num) (hg.norm.intervalIntegrable 0 1)
        ((continuous_const.mul continuous_id |>.mul continuous_const).intervalIntegrable 0 1) hbound
      _ = _ := by
        rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, integral_id]
        norm_num only [one_pow,zero_pow,sub_zero]
        ring
  refine ⟨d, (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)).continuous.comp hv, ?_, ?_, ?_, ?_⟩
  · rw [hphi]
    exact continuous_const.mul (PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.continuous_primitiveEnergy hJ hG hm q' hq' hq'0 hq'1)
  · intro h
    refine ⟨hi h, (Lp.memLp (v h)).ae_eq (hvval h), ?_⟩
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    apply Asymptotics.IsLittleO.of_bound
    intro ε hε
    have hc : Continuous (fun k : Lp ℝ 2 μ => ‖v (h+k)-v h‖) :=
      ((hv.comp (continuous_const.add continuous_id)).sub continuous_const).norm
    have hsmall : ∀ᶠ k : Lp ℝ 2 μ in 𝓝 0, ‖v (h+k)-v h‖ < ε :=
      (hc.tendsto 0).eventually (gt_mem_nhds (by simpa only [add_zero,sub_self,norm_zero] using hε))
    filter_upwards [hsmall] with k hk
    have hb := hsupport (h+k) h
    simp only [add_sub_cancel_left] at hb
    have hcomm : inner ℝ (v h) k = inner ℝ k (v h) := real_inner_comm _ _
    have hlo : 0 ≤ PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy q J (h+k)-PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy q J h-inner ℝ (v h) k := by
      rw [hcomm]
      linarith only [hb.1]
    have hup : PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy q J (h+k)-PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy q J h-inner ℝ (v h) k ≤
        inner ℝ k (v (h+k)-v h) := by
      rw [inner_sub_right,hcomm]
      linarith only [hb.2]
    change ‖PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy q J (h+k)-PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy q J h-inner ℝ (v h) k‖ ≤ ε*‖k‖
    rw [Real.norm_of_nonneg hlo]
    exact hup.trans ((real_inner_le_norm _ _).trans (by
      simpa only [mul_comm ε] using mul_le_mul_of_nonneg_left hk.le (norm_nonneg k)))
  · intro h k
    change inner ℝ (v h) k = _
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hvval h] with x hx
    simp only [Real.inner_apply, hx]
  · intro h k
    have hip : Integrable (fun x => q x*G (h x)*k x) μ := by
      apply ((Lp.memLp (v h)).integrable_mul (Lp.memLp k)).congr
      exact (hvval h).mono fun x hx => by simp only [Pi.mul_apply,hx]
    have hdint : d h k = ∫ x, q x*G (h x)*k x ∂μ := by
      change inner ℝ (v h) k = _
      rw [L2.inner_def]
      apply integral_congr_ae
      exact (hvval h).mono fun x hx => by simp only [Real.inner_apply,hx]
    have he₁ := integral_sub (hi (h+k)) (hi h)
    have he₂ := integral_sub ((hi (h+k)).sub (hi h)) hip
    simp only [Pi.sub_apply] at he₁ he₂
    rw [hdint,PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy,PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy,← he₁,← he₂]
    have hie := ((hi (h+k)).sub (hi h)).sub hip
    have hisq : Integrable (fun x => (1/2:ℝ)*B*(M:ℝ)*(k x)^2) μ :=
      (Lp.memLp k).integrable_sq.const_mul _
    apply (abs_integral_le_integral_abs).trans
    apply (integral_mono_ae hie.abs hisq ?_).trans_eq
    · rw [integral_const_mul]
      have hsq : (∫ x, (k x)^2 ∂μ) = ‖k‖^2 := by
        simpa only [L2.inner_def,Real.inner_apply,pow_two] using (real_inner_self_eq_norm_sq k)
      rw [hsq]
    · filter_upwards [Lp.coeFn_add h k] with x hx
      simp only [Pi.sub_apply,hx,Pi.add_apply]
      calc
        |q x*J (h x+k x)-q x*J (h x)-q x*G (h x)*k x| =
            q x*|J (h x+k x)-J (h x)-G (h x)*k x| := by
          rw [← abs_of_nonneg (hq0 x),← abs_mul]
          congr 1
          rw [abs_of_nonneg (hq0 x)]
          ring
        _ ≤ q x*((1/2:ℝ)*(M:ℝ)*(k x)^2) := mul_le_mul_of_nonneg_left (htaylor (h x) (k x)) (hq0 x)
        _ ≤ B*((1/2:ℝ)*(M:ℝ)*(k x)^2) := mul_le_mul_of_nonneg_right (hqb x) (by positivity)
        _ = _ := by ring

namespace PParabolic

/-- On a bounded spatial set, the smooth cutoff valued in [0, 1] and convex primitive with C¹
derivative of bounded slope give a finite localized primitive on `ValueLp D` with its Fréchet
derivative and quadratic Taylor bound. It is continuous along the original closed L² path. -/
theorem Regularity.Internal.LocalEnergy.Nonlinear.Time.continuous_primitiveEnergy_and_derivative_bound
    {n : ℕ} (p : Exponent)
    {D : Set (Space n)} (hb : Bornology.IsBounded D)
    (δ τ : ℝ) (U : FunctionSpaces.Evolution.HPath D δ τ)
    (η : Space n → ℝ) (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1)
    (J G : ℝ → ℝ) (A : ℝ)
    (hJ : ∀ s, HasDerivAt J (G s) s)
    (hG : ContDiff ℝ 1 G)
    (hJconvex : ConvexOn ℝ univ J)
    (hA : 0 ≤ A) (hAbound : ∀ s, |deriv G s| ≤ A)
    (Q : FunctionSpaces.W1pFunction D ⊤)
    (hQval : Q.toFun = FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoff p η) :
    ∃ d : FunctionSpaces.ValueLp D → (FunctionSpaces.ValueLp D →L[ℝ] ℝ),
      Continuous d ∧
      Continuous (Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy
        (μ := FunctionSpaces.spatialMeasure D) Q.toFun J) ∧
      (∀ h : FunctionSpaces.ValueLp D,
        Integrable (fun x => Q.toFun x * J (h x)) (FunctionSpaces.spatialMeasure D) ∧
        MemLp (fun x => Q.toFun x * G (h x)) 2 (FunctionSpaces.spatialMeasure D) ∧
        HasFDerivAt
          (Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy
            (μ := FunctionSpaces.spatialMeasure D) Q.toFun J) (d h) h) ∧
      (∀ h k : FunctionSpaces.ValueLp D,
        d h k = ∫ x, Q.toFun x * G (h x) * k x ∂FunctionSpaces.spatialMeasure D) ∧
      (∀ h k : FunctionSpaces.ValueLp D,
        |Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy
            (μ := FunctionSpaces.spatialMeasure D) Q.toFun J (h + k) -
          Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy
            (μ := FunctionSpaces.spatialMeasure D) Q.toFun J h - d h k|
          ≤ (1 / 2 : ℝ) * A * ‖k‖ ^ 2) ∧
      Continuous (fun t : FunctionSpaces.Evolution.ClosedTime δ τ =>
        Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy
          (μ := FunctionSpaces.spatialMeasure D) Q.toFun J (U t)) := by
  have : IsFiniteMeasure (FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hQmeas : Measurable Q.toFun := by
    rw [hQval]
    exact (FunctionSpaces.Internal.LocalEnergy.Spatial.contDiff_powerCutoff p hη).continuous.measurable
  have hQnonneg : ∀ x, 0 ≤ Q.toFun x := by
    intro x
    rw [hQval]
    exact FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoff_nonneg p η
      (fun x => (hη01 x).1) x
  have hQle : ∀ x, Q.toFun x ≤ 1 := by
    intro x
    rw [hQval]
    exact FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoff_le_one p η
      (fun x => (hη01 x).1) (fun x => (hη01 x).2) x
  have hGlip : LipschitzWith A.toNNReal G :=
    FunctionSpaces.Internal.lipschitzWith_of_global_deriv_bound hG hAbound
  have hderivJ : deriv J = G := funext fun s => (hJ s).deriv
  have hGmonoOn : MonotoneOn (deriv J) univ :=
    hJconvex.monotoneOn_deriv (fun s _ => (hJ s).differentiableAt)
  have hGmono : Monotone G := by
    intro x y hxy
    rw [← (hJ x).deriv, ← (hJ y).deriv]
    exact hGmonoOn (mem_univ x) (mem_univ y) hxy
  obtain ⟨d, hd, hprimitiveContinuous, hdata, hformula, hremainder⟩ :=
    Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy_frechet_and_remainder
      (μ := FunctionSpaces.spatialMeasure D) J G A.toNNReal hJ hGlip hGmono
      Q.toFun hQmeas 1 (by norm_num) hQnonneg hQle
  have hAcoe : (A.toNNReal : ℝ) = A := Real.coe_toNNReal A hA
  refine ⟨d, hd, hprimitiveContinuous, hdata, hformula, ?_, ?_⟩
  · intro h k
    simpa only [mul_one, hAcoe] using hremainder h k
  · exact hprimitiveContinuous.comp U.continuous

end PParabolic
