/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Infrastructure.Necessity.BoxContactShrinkingTopCutoffs
public import PParabolic.Capacity.Infrastructure.Necessity.BoxContactFluxAndProductTests
public import PParabolic.Equation.Weak.Trace.ProductTest
public import PParabolic.Equation.Weak.PrimitiveDifference.Constant
public import PParabolic.Dirichlet.Comparison.OpenSetComparison
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology
open Wiener.Comparison Wiener.LocalEnergy.Weak
namespace Wiener.Necessity

private theorem box_contact_time_constant_cancellation {n : ℕ}
    (R b amp : ℝ) (η : PParabolic.Space n → ℝ) (θ : ℝ → ℝ)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hcη : HasCompactSupport η)
    (hsη : tsupport η ⊆ PParabolic.euclideanBall (n := n) R)
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hcθ : HasCompactSupport θ)
    (hsθ : tsupport θ ⊆ Set.Ioi b) :
    (∫ z in PParabolic.Analysis.Comparison.continuationCylinder R b, amp * (η z.1 * deriv θ z.2)) = 0 := by
  let q : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest η θ
  have hq : ContDiff ℝ (⊤ : ℕ∞) q := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.contDiff_productTest hη hθ
  have hq1 : ContDiff ℝ 1 q := hq.of_le (by norm_num)
  have hcq : HasCompactSupport q := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.hasCompactSupport_productTest hcη hcθ
  have hsq : tsupport q ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b := by
    intro z hz
    have hz' := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.tsupport_productTest (ψ := η) (φ := θ) hz
    exact ⟨hsη hz'.1, hsθ hz'.2⟩
  have hglobal := PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.integral_const_mul_timeDerivative_eq_zero
    hq1 hcq (Set.univ : Set (PParabolic.Space n)) amp
  have hglobal' : (∫ z, amp * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q z) = 0 := by
    simpa only [Measure.restrict_univ, ← Measure.volume_eq_prod] using hglobal
  have hzero (z : PParabolic.Space n × ℝ) (hz : z ∉ PParabolic.Analysis.Comparison.continuationCylinder R b) :
      amp * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q z = 0 := by
    unfold PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
    rw [fderiv_of_notMem_tsupport ℝ (fun hs => hz (hsq hs)), zero_apply, mul_zero]
  calc
    _ = ∫ z in PParabolic.Analysis.Comparison.continuationCylinder R b, amp * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q z := by
      apply integral_congr_ae
      filter_upwards with z
      rw [show q = PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest η θ from rfl,
        PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest_timeDerivative hη hθ]
    _ = ∫ z, amp * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q z :=
      setIntegral_eq_integral_of_forall_compl_eq_zero hzero
    _ = 0 := hglobal'


theorem _root_.PParabolic.Capacity.Internal.Necessity.box_contact_time_derivative_cancel_constant {n : ℕ}
    (R b amp : ℝ) (η : PParabolic.Space n → ℝ) (θ : ℝ → ℝ)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hcη : HasCompactSupport η)
    (hsη : tsupport η ⊆ PParabolic.euclideanBall (n := n) R)
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hcθ : HasCompactSupport θ)
    (hsθ : tsupport θ ⊆ Set.Ioi b)
    (P : PParabolic.Space n × ℝ → ℝ)
    (hPint : Integrable (fun z => P z * (η z.1 * deriv θ z.2))
      (volume.restrict (PParabolic.Analysis.Comparison.continuationCylinder R b))) :
    (∫ z in PParabolic.Analysis.Comparison.continuationCylinder R b, P z * (η z.1 * deriv θ z.2)) =
      ∫ z in PParabolic.Analysis.Comparison.continuationCylinder R b, (P z-amp) * (η z.1 * deriv θ z.2) := by
  let q : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest η θ
  have hq : ContDiff ℝ (⊤ : ℕ∞) q := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.contDiff_productTest hη hθ
  have hq1 : ContDiff ℝ 1 q := hq.of_le (by norm_num)
  have hcq : HasCompactSupport q := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.hasCompactSupport_productTest hcη hcθ
  have hglobal := PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.integrable_timeDerivative hq1 hcq
    (Set.univ : Set (PParabolic.Space n))
  have hglobal' : Integrable (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q) volume := by
    simpa only [Measure.restrict_univ, ← Measure.volume_eq_prod] using hglobal
  have hconst : Integrable (fun z : PParabolic.Space n × ℝ => amp * (η z.1 * deriv θ z.2))
      (volume.restrict (PParabolic.Analysis.Comparison.continuationCylinder R b)) := by
    apply ((hglobal'.const_mul amp).restrict).congr
    filter_upwards with z
    rw [show q = PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest η θ from rfl,
      PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest_timeDerivative hη hθ]
  have hfun : (fun z : PParabolic.Space n × ℝ => (P z-amp)*(η z.1*deriv θ z.2)) =
      (fun z => P z*(η z.1*deriv θ z.2) - amp*(η z.1*deriv θ z.2)) := by
    funext z
    ring
  rw [hfun, integral_sub hPint hconst,
    Wiener.Necessity.box_contact_time_constant_cancellation R b amp η θ hη hcη hsη hθ hcθ hsθ, sub_zero]


private theorem box_contact_cutoff_derivative_l1_bound
    (T h C : ℝ) (hh : 0 < h) (_hC : 0 ≤ C) (θ : ℝ → ℝ)
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hcθ : HasCompactSupport θ)
    (hsθ : tsupport θ ⊆ Set.Ioo (T-2*h) (T+2*h))
    (hderiv : ∀ t, |deriv θ t| ≤ C/h) :
    (∫ t, |deriv θ t|) ≤ 4*C := by
  have hi : Integrable (fun t => |deriv θ t|) := by
    exact ((hθ.continuous_deriv (by norm_num)).integrable_of_hasCompactSupport hcθ.deriv).abs
  have hzero (t : ℝ) (ht : t ∉ Set.Ioo (T-2*h) (T+2*h)) : |deriv θ t| = 0 := by
    have ht' : t ∉ tsupport θ := fun hs => ht (hsθ hs)
    have hd : deriv θ t = 0 := by
      rw [← fderiv_apply_one_eq_deriv, fderiv_of_notMem_tsupport ℝ ht', zero_apply]
    simp [hd]
  have hconst : IntegrableOn (fun _ : ℝ => C/h) (Set.Ioo (T-2*h) (T+2*h)) :=
    integrableOn_const (measure_Ioo_lt_top.ne)
  have hbound := integral_mono_ae hi.restrict hconst (ae_of_all _ hderiv)
  have heval : (∫ _t in Set.Ioo (T-2*h) (T+2*h), C/h) = 4*C := by
    simp only [integral_const, measureReal_def, Measure.restrict_apply_univ,
      Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith : 0 ≤ (T+2*h)-(T-2*h)),
      smul_eq_mul]
    field_simp
    ring
  calc
    _ = ∫ t in Set.Ioo (T-2*h) (T+2*h), |deriv θ t| :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm
    _ ≤ ∫ _t in Set.Ioo (T-2*h) (T+2*h), C/h := hbound
    _ = 4*C := heval


theorem _root_.PParabolic.Capacity.Internal.Necessity.box_contact_time_integral_oscillation_bound {n : ℕ}
    (R b amp ε h C : ℝ) (hε : 0 ≤ ε) (hh : 0 < h) (hC : 0 ≤ C)
    (η : PParabolic.Space n → ℝ) (θ : ℝ → ℝ)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hcη : HasCompactSupport η)
    (hsη : tsupport η ⊆ PParabolic.euclideanBall (n := n) R) (hηnonneg : ∀ x, 0 ≤ η x)
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hcθ : HasCompactSupport θ)
    (hsθ : tsupport θ ⊆ Set.Ioi b)
    (T : ℝ) (hsθh : tsupport θ ⊆ Set.Ioo (T-2*h) (T+2*h))
    (hderiv : ∀ t, |deriv θ t| ≤ C/h)
    (P : PParabolic.Space n × ℝ → ℝ)
    (hPint : Integrable (fun z => P z * (η z.1 * deriv θ z.2))
      (volume.restrict (PParabolic.Analysis.Comparison.continuationCylinder R b)))
    (hclose : ∀ z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b,
      η z.1 ≠ 0 → deriv θ z.2 ≠ 0 → |P z-amp| ≤ ε) :
    |∫ z in PParabolic.Analysis.Comparison.continuationCylinder R b, P z * (η z.1 * deriv θ z.2)| ≤
      4*C*ε*(∫ x, η x) := by
  let U : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder R b
  let q : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest η θ
  have hq : ContDiff ℝ (⊤ : ℕ∞) q := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.contDiff_productTest hη hθ
  have hq1 : ContDiff ℝ 1 q := hq.of_le (by norm_num)
  have hcq : HasCompactSupport q := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.hasCompactSupport_productTest hcη hcθ
  have hglobal := PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.integrable_timeDerivative hq1 hcq
    (Set.univ : Set (PParabolic.Space n))
  have hglobal' : Integrable (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q) volume := by
    simpa only [Measure.restrict_univ, ← Measure.volume_eq_prod] using hglobal
  have hconst : Integrable (fun z : PParabolic.Space n × ℝ => amp*(η z.1*deriv θ z.2))
      (volume.restrict U) := by
    apply ((hglobal'.const_mul amp).restrict).congr
    filter_upwards with z
    rw [show q = PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest η θ from rfl,
      PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest_timeDerivative hη hθ]
  have hQint : Integrable (fun z : PParabolic.Space n × ℝ => (P z-amp)*(η z.1*deriv θ z.2))
      (volume.restrict U) := by
    convert hPint.sub hconst using 1
    funext z
    simp only [Pi.sub_apply]
    ring
  have hηi : Integrable η volume := hη.continuous.integrable_of_hasCompactSupport hcη
  have hθi : Integrable (fun t => |deriv θ t|) volume :=
    ((hθ.continuous_deriv (by norm_num)).integrable_of_hasCompactSupport hcθ.deriv).abs
  have hprod : Integrable (fun z : PParabolic.Space n × ℝ => η z.1 * |deriv θ z.2|) volume := by
    simpa only [Measure.volume_eq_prod] using hηi.mul_prod hθi
  have hmajor : Integrable (fun z : PParabolic.Space n × ℝ => ε*(η z.1*|deriv θ z.2|))
      (volume.restrict U) := (hprod.const_mul ε).restrict
  have hpt : ∀ᵐ z ∂volume.restrict U,
      |(P z-amp)*(η z.1*deriv θ z.2)| ≤ ε*(η z.1*|deriv θ z.2|) := by
    filter_upwards [ae_restrict_mem ((PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi).measurableSet] with z hz
    by_cases hηz : η z.1 = 0
    · simp [hηz]
    by_cases hθz : deriv θ z.2 = 0
    · simp [hθz]
    have hc := hclose z hz hηz hθz
    rw [abs_mul, abs_mul, abs_of_nonneg (hηnonneg z.1)]
    nlinarith [abs_nonneg (deriv θ z.2), hηnonneg z.1,
      mul_nonneg (hηnonneg z.1) (abs_nonneg (deriv θ z.2))]
  have hzero (z : PParabolic.Space n × ℝ) (hz : z ∉ U) :
      ε*(η z.1*|deriv θ z.2|) = 0 := by
    by_cases hx : z.1 ∈ PParabolic.euclideanBall (n := n) R
    · have ht : z.2 ∉ Set.Ioi b := by
        intro ht
        exact hz ⟨hx,ht⟩
      have ht' : z.2 ∉ tsupport θ := fun hs => ht (hsθ hs)
      have hd : deriv θ z.2 = 0 := by
        rw [← fderiv_apply_one_eq_deriv, fderiv_of_notMem_tsupport ℝ ht', zero_apply]
      simp [hd]
    · have hηzero : η z.1 = 0 := image_eq_zero_of_notMem_tsupport (fun hs => hx (hsη hs))
      simp [hηzero]
  have hprodeq : (∫ z : PParabolic.Space n × ℝ, η z.1*|deriv θ z.2|) =
      (∫ x, η x) * ∫ t, |deriv θ t| := by
    rw [Measure.volume_eq_prod, integral_prod _ (by simpa only [← Measure.volume_eq_prod] using hprod)]
    simp_rw [integral_const_mul]
    rw [integral_mul_const]
  have hηnonnegInt : 0 ≤ ∫ x, η x := integral_nonneg hηnonneg
  have hL1 := Wiener.Necessity.box_contact_cutoff_derivative_l1_bound T h C hh hC θ hθ hcθ hsθh hderiv
  have hlim : |∫ z in U, (P z-amp)*(η z.1*deriv θ z.2)| ≤
      ε * ((∫ x, η x) * ∫ t, |deriv θ t|) := by
    calc
      _ ≤ ∫ z in U, |(P z-amp)*(η z.1*deriv θ z.2)| := by
        simpa only [Real.norm_eq_abs] using
          (norm_integral_le_integral_norm (μ := volume.restrict U)
            (fun z : PParabolic.Space n × ℝ => (P z-amp)*(η z.1*deriv θ z.2)))
      _ ≤ ∫ z in U, ε*(η z.1*|deriv θ z.2|) :=
        integral_mono_ae hQint.abs hmajor hpt
      _ = ∫ z : PParabolic.Space n × ℝ, ε*(η z.1*|deriv θ z.2|) :=
        setIntegral_eq_integral_of_forall_compl_eq_zero hzero
      _ = ε * ((∫ x, η x) * ∫ t, |deriv θ t|) := by
        rw [integral_const_mul, hprodeq]
  have hscaled := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hL1 hηnonnegInt) hε
  have hfinal : ε * ((∫ x, η x) * ∫ t, |deriv θ t|) ≤
      4*C*ε*(∫ x, η x) := by
    calc
      _ ≤ ε*((∫ x, η x)*(4*C)) := hscaled
      _ = 4*C*ε*(∫ x, η x) := by ring
  have heq := PParabolic.Capacity.Internal.Necessity.box_contact_time_derivative_cancel_constant R b amp η θ hη hcη hsη hθ hcθ hsθ P hPint
  exact (by rw [heq]; exact hlim.trans hfinal)


theorem _root_.PParabolic.Capacity.Internal.Necessity.box_contact_cutoff_volume_bound {n : ℕ} (D : Set (PParabolic.Space n))
    (hD : Bornology.IsBounded D) (η : PParabolic.Space n → ℝ)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hcη : HasCompactSupport η)
    (hsη : tsupport η ⊆ D) (hηle : ∀ x, η x ≤ 1) :
    (∫ x, η x) ≤ (volume D).toReal := by
  have hηi : Integrable η volume := hη.continuous.integrable_of_hasCompactSupport hcη
  have hzero (x : PParabolic.Space n) (hx : x ∉ D) : η x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hs => hx (hsη hs))
  have hconst : IntegrableOn (fun _ : PParabolic.Space n => (1 : ℝ)) D :=
    integrableOn_const hD.measure_lt_top.ne
  have hbound := integral_mono_ae hηi.restrict hconst (ae_of_all _ hηle)
  calc
    _ = ∫ x in D, η x := (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm
    _ ≤ ∫ _x in D, (1 : ℝ) := hbound
    _ = (volume D).toReal := by simp [integral_const, measureReal_def]

theorem _root_.PParabolic.Capacity.Internal.Necessity.box_contact_step3_source_cancellation_estimates {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b s T amp : ℝ) (hR : 0 < R) (hbs : b < s)
    (hsT : s < T) (hamp : 0 < amp) (lo hi : PParabolic.Space n)
    (hCInterior : (interior (Set.pi Set.univ
      (fun i : Fin n => Set.Icc (lo i) (hi i)))).Nonempty)
    (hCube : ∀ i j, hi i - lo i = hi j - lo j)
    (hCball : Set.pi Set.univ (fun i : Fin n => Set.Icc (lo i) (hi i)) ⊆
      PParabolic.euclideanBall (n := n) R) :
    let C : Set (PParabolic.Space n) := Set.pi Set.univ (fun i : Fin n => Set.Icc (lo i) (hi i))
    let ψ : PParabolic.Space n × ℝ → ℝ := (C ×ˢ Set.Icc s T).indicator (fun _ => amp)
    ∃ dlo dhi : PParabolic.Space n,
      (∀ i, dlo i < dhi i) ∧ (∀ i, dlo i < lo i ∧ hi i < dhi i) ∧
      (∀ i j, dhi i-dlo i = dhi j-dlo j) ∧
      IsCompact (closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi)) ∧ Bornology.IsBounded (PParabolic.Analysis.Comparison.spatialBox dlo dhi) ∧
      closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi) ⊆ PParabolic.euclideanBall (n := n) R ∧
      ∃ B : ℝ, 0 < B ∧ ∀ ε : ℝ, 0 < ε → ∃ (N : Set (PParabolic.Space n)) (δ : ℝ) (η : PParabolic.Space n → ℝ),
        IsOpen N ∧ C ⊆ N ∧ N ⊆ PParabolic.Analysis.Comparison.spatialBox dlo dhi ∧ 0 < δ ∧ b < T-δ ∧ T+δ < T+1 ∧
        (∀ x ∈ N, ∀ t ∈ Set.Ioo (T-δ) (T+δ),
          ((amp-ε : ℝ) : EReal) ≤ PParabolic.balayage p R b ψ (x,t) ∧
          PParabolic.balayage p R b ψ (x,t) ≤ (amp : EReal)) ∧
        (∀ x ∈ N, ∀ t ∈ Set.Ioo (T-δ) (T+δ),
          |(PParabolic.balayage p R b ψ (x,t)).toReal - amp| ≤ ε) ∧
        ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧ tsupport η ⊆ N ∧
        (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧ (∀ᶠ x in 𝓝ˢ C, η x = 1) ∧
        (∫ x, η x) ≤ (volume (PParabolic.Analysis.Comparison.spatialBox dlo dhi)).toReal ∧
        ∃ h : ℕ → ℝ, (∀ k, 0 < h k ∧ 2*h k < δ) ∧
          Tendsto h atTop (𝓝 0) ∧ ∃ θ : ℕ → ℝ → ℝ, ∀ k,
            ContDiff ℝ (⊤ : ℕ∞) (θ k) ∧ HasCompactSupport (θ k) ∧
            tsupport (θ k) ⊆ Set.Ioo (T-2*h k) (T+2*h k) ∧
            (∀ t ∈ Set.Icc (T-h k) (T+h k), θ k t = 1) ∧
            (∀ t, 0 ≤ θ k t ∧ θ k t ≤ 1) ∧
            (∀ t, |deriv (θ k) t| ≤ B/h k) ∧ (∫ t, deriv (θ k) t) = 0 ∧
            (∀ z : PParabolic.Space n × ℝ, η z.1 ≠ 0 → deriv (θ k) z.2 ≠ 0 →
              |(PParabolic.balayage p R b ψ z).toReal - amp| ≤ ε) ∧
            (∫ z in PParabolic.Analysis.Comparison.continuationCylinder R b,
                (PParabolic.balayage p R b ψ z).toReal * (η z.1 * deriv (θ k) z.2)) =
              ∫ z in PParabolic.Analysis.Comparison.continuationCylinder R b,
                ((PParabolic.balayage p R b ψ z).toReal - amp) * (η z.1 * deriv (θ k) z.2) ∧
            |∫ z in PParabolic.Analysis.Comparison.continuationCylinder R b,
                (PParabolic.balayage p R b ψ z).toReal * (η z.1 * deriv (θ k) z.2)| ≤
              4*B*ε*(∫ x, η x) ∧
            (∀ t, ‖θ k t‖ ≤ 1) ∧
            (∀ t, 2*h k ≤ |t-T| → θ k t = 0) := by
  obtain ⟨dlo,dhi,hD,hmargin,hcube,hcompact,hbounded,hball,B,hB,htube⟩ :=
    PParabolic.Capacity.Internal.Necessity.box_contact_step3_source_tube_with_shrinking_cutoffs hn p hp R b s T amp hR hbs hsT hamp lo hi hCInterior hCube hCball
  refine ⟨dlo,dhi,hD,hmargin,hcube,hcompact,hbounded,hball,B,hB,?_⟩
  intro ε hε
  obtain ⟨N,δ,η,hN,hCN,hND,hδ,hbt,htop,hreal,hclose,hη,hηc,hηsupp,hηbounds,hηone,h,hh,hlim,θ,hθ⟩ := htube ε hε
  have hηD : tsupport η ⊆ PParabolic.Analysis.Comparison.spatialBox dlo dhi := hηsupp.trans hND
  have hηball : tsupport η ⊆ PParabolic.euclideanBall (n := n) R := hηD.trans (subset_closure.trans hball)
  have hvol := PParabolic.Capacity.Internal.Necessity.box_contact_cutoff_volume_bound (PParabolic.Analysis.Comparison.spatialBox dlo dhi) hbounded η hη hηc hηD (fun x => (hηbounds x).2)
  refine ⟨N,δ,η,hN,hCN,hND,hδ,hbt,htop,hreal,hclose,hη,hηc,hηsupp,hηbounds,hηone,hvol,h,hh,hlim,θ,?_⟩
  intro k
  obtain ⟨hc,hcompact',hs,hplateau,hrange,hderiv,hzero,hpoint⟩ := hθ k
  have hsbot : tsupport (θ k) ⊆ Set.Ioi b := by
    intro t ht
    have hts := hs ht
    have hhsmall := (hh k).2
    change b < t
    linarith [hts.1]
  have hint := PParabolic.Capacity.Internal.Necessity.box_contact_step3_source_time_test_integrable hn p hp R b s T amp hR hbs hsT hamp lo hi hCball η (θ k) hη hηc hc hcompact'
  have hcancel := PParabolic.Capacity.Internal.Necessity.box_contact_time_derivative_cancel_constant R b amp η (θ k) hη hηc hηball hc hcompact' hsbot _ hint
  have hbound := PParabolic.Capacity.Internal.Necessity.box_contact_time_integral_oscillation_bound R b amp ε (h k) B hε.le (hh k).1 hB.le η (θ k) hη hηc hηball (fun x => (hηbounds x).1) hc hcompact' hsbot T hs hderiv _ hint (fun z _ => hpoint z)
  have hnorm : ∀ t, ‖θ k t‖ ≤ 1 := by
    intro t
    rw [Real.norm_eq_abs, abs_of_nonneg (hrange t).1]
    exact (hrange t).2
  have hvanish : ∀ t, 2*h k ≤ |t-T| → θ k t = 0 := by
    intro t hfar
    by_contra hne
    have ht := hs (subset_tsupport (θ k) hne)
    have hnear : |t-T| < 2*h k := by
      apply abs_lt.mpr
      constructor <;> linarith [ht.1,ht.2]
    linarith
  exact ⟨hc,hcompact',hs,hplateau,hrange,hderiv,hzero,hpoint,hcancel,hbound,hnorm,hvanish⟩

end Wiener.Necessity
end
