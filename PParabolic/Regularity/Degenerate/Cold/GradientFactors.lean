/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Hot.OneStep
public import PParabolic.Regularity.Hot.Delayed
public import PParabolic.Regularity.Degenerate.ColdTailMoment
public import PParabolic.Regularity.Continuity.LocalSourceBounds
public import PParabolic.Regularity.Degenerate.PlateauBoundaryLayer
public import PParabolic.Regularity.Degenerate.PlateauComplement
public import PParabolic.Regularity.Degenerate.PersistenceComposition
import PParabolic.Regularity.Singular.Necessity.ExcessShiftSmoothing
import PParabolic.Regularity.Singular.GoodBottomComparisonSource
import PParabolic.Equation.Weak.Affine.AddConstant
import PParabolic.Regularity.Moser.Cutoff.Product
import PParabolic.Regularity.Entropy.Calculus.Holder
import PParabolic.Regularity.Degenerate.Cold.NegativeEnergy
import PParabolic.Regularity.Degenerate.PositiveLevelPersistence
import PParabolic.Regularity.Power.Distribution
import PParabolic.Regularity.Degenerate.Cold.ScaledMoments
import PParabolic.Regularity.Degenerate.Cold.Moments
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Degenerate
end Wiener.LocalEnergy.Degenerate

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace Wiener.LocalEnergy.Degenerate

local notation3 "coldTail" => (fun {n : ℕ} (p sigma : ℝ) (u : PParabolic.Space n × ℝ → ℝ) =>
  ∀ k : ℝ, (8 : ℝ)^(1/sigma) ≤ k →
    ∀ᵐ t ∂volume.restrict (Ioo 0 ((2 : ℝ)^p)),
      volume {x : PParabolic.Space n | x ∈ PParabolic.euclideanBall 2 ∧ 8*k^(1+sigma) < u (x,t)} ≤
        ENNReal.ofReal (8*k^(-sigma))*volume (PParabolic.euclideanBall (n := n) 2))

local notation3 "coldMoment" => (fun {n : ℕ} (v : PParabolic.Space n × ℝ → ℝ) (R S q : ℝ) =>
  ∫ z in PParabolic.euclideanBall R ×ˢ Ioo 0 S, (v z)^q)


local notation3 "coldLocalL2Path" => (fun {n : ℕ} (D : Set (PParabolic.Space n)) (a b : ℝ)
    (v : PParabolic.Space n × ℝ → ℝ) =>
  ∀ E : Set (PParabolic.Space n), IsOpen E → IsCompact (closure E) → closure E ⊆ D →
    ∀ t ∈ Ico a b,
      MemLp (fun x => v (x,t)) 2 (volume.restrict E) ∧
      Tendsto (fun tau => eLpNorm (fun x => v (x,tau)-v (x,t)) 2
        (volume.restrict E)) (𝓝[Ico a b] t) (𝓝 0))

-- exponent selection, finite-measure power comparison,
-- literal affine pullback, reverse Holder, affine Jacobian, time restriction.
private theorem cold_gradient_exponent_bounds (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    let e := p.val/(2*(n : ℝ)*(p.val-1))
    0 < e ∧ e < 1 ∧
    (1+e)*(p.val-1) = p.val-1+p.val/(2*n) ∧
    p.val-2 < (1+e)*(p.val-1) ∧
    (1+e)*(p.val-1) < p.val-1+p.val/n ∧
    0 < p.val-1-e ∧ 0 < 1-e ∧
    p.val-1-e ≤ (1+e)*(p.val-1) ∧ 1-e ≤ (1+e)*(p.val-1) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hn2]
  have hp0 : 0 < p.val := by linarith only [hp]
  have hp1 : 0 < p.val-1 := by linarith only [hp]
  have hden : 0 < 2*(n : ℝ)*(p.val-1) := by positivity
  have he0 : 0 < p.val/(2*(n : ℝ)*(p.val-1)) := div_pos hp0 hden
  have he1 : p.val/(2*(n : ℝ)*(p.val-1)) < 1 := by
    apply (div_lt_one hden).2
    have hmul := mul_le_mul_of_nonneg_right hn2 hp1.le
    nlinarith only [hmul,hp]
  have heq : (1+p.val/(2*(n : ℝ)*(p.val-1)))*(p.val-1) =
      p.val-1+p.val/(2*n) := by
    field_simp [hn0.ne',hp1.ne']
  have hhalf : p.val/(2*(n : ℝ)) < p.val/n := by
    apply (div_lt_div_iff₀ (by positivity : 0 < 2*(n : ℝ)) hn0).2
    nlinarith only [mul_pos hp0 hn0]
  have hhalf0 : 0 < p.val/(2*(n : ℝ)) := div_pos hp0 (by positivity)
  refine ⟨he0,he1,heq,?_,?_,?_,?_,?_,?_⟩
  · rw [heq]
    linarith only [hhalf0]
  · rw [heq]
    linarith only [hhalf]
  · linarith only [hp,he1]
  · linarith only [he1]
  · rw [heq]
    linarith only [he0,hhalf0]
  · rw [heq]
    linarith only [hp,he0,hhalf0]


-- a single smooth cutoff on the source cylinders.

private theorem cold_gradient_cutoff (n : ℕ) :
    ∃ (C : ℝ) (phi : PParabolic.Space n × ℝ → ℝ), 0 < C ∧
      ContDiff ℝ (⊤ : ℕ∞) phi ∧ HasCompactSupport phi ∧
      (∃ K : ℝ≥0, LipschitzWith K phi) ∧
      (∀ z, 0 ≤ phi z ∧ phi z ≤ 1) ∧
      (∀ z ∈ PParabolic.euclideanBall (n := n) (5/4) ×ˢ Ioo 0 1, phi z = 1) ∧
      (∃ K : Set (PParabolic.Space n), IsCompact K ∧ K ⊆ PParabolic.euclideanBall (n := n) (3/2) ∧
        ∀ t ∈ Icc (0 : ℝ) 2, tsupport (fun x => phi (x,t)) ⊆ K) ∧
      (∀ x, phi (x,2) = 0) ∧
      (∀ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z‖ ≤ C ∧ |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi z| ≤ C) := by
  obtain ⟨K,hK0,hK⟩ := PParabolic.Regularity.Internal.LocalEnergy.Moser.exists_transition_derivative_bound
  let psi : PParabolic.Space n → ℝ := PParabolic.Regularity.Internal.LocalEnergy.Moser.spatialCutoff (5/4) (3/2)
  let theta : ℝ → ℝ := fun t => PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff (-1) 0 t*(1-PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff 1 2 t)
  let phi : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest psi theta
  let C : ℝ := 1+32*K+4*K
  have hC : 0 < C := by dsimp only [C]; positivity
  have hpsi : ContDiff ℝ (⊤ : ℕ∞) psi := PParabolic.Regularity.Internal.LocalEnergy.Moser.contDiff_spatialCutoff n (5/4) (3/2)
  have hpc : HasCompactSupport psi := PParabolic.Regularity.Internal.LocalEnergy.Moser.hasCompactSupport_spatialCutoff (by norm_num) (by norm_num)
  have htheta : ContDiff ℝ (⊤ : ℕ∞) theta :=
    (PParabolic.Regularity.Internal.LocalEnergy.Moser.contDiff_bottomCutoff (-1) 0).mul
      (contDiff_const.sub (PParabolic.Regularity.Internal.LocalEnergy.Moser.contDiff_bottomCutoff 1 2))
  have ht01 (t : ℝ) : 0 ≤ theta t ∧ theta t ≤ 1 := by
    obtain ⟨hL0,hL1⟩ := PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff_bounds (-1) 0 t
    obtain ⟨hU0,hU1⟩ := PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff_bounds 1 2 t
    exact ⟨mul_nonneg hL0 (sub_nonneg.mpr hU1),
      mul_le_one₀ hL1 (sub_nonneg.mpr hU1) (sub_le_self 1 hU0)⟩
  have htc : HasCompactSupport theta := by
    apply HasCompactSupport.of_support_subset_isCompact (K := Icc (-1 : ℝ) 2) isCompact_Icc
    intro t ht
    change theta t ≠ 0 at ht
    constructor
    · by_contra h
      have htlt : t < -1 := lt_of_not_ge h
      have hz := PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff_zero (by norm_num : (-1 : ℝ) < 0)
        (by linarith only [htlt] : t ≤ (-1+0 : ℝ)/2)
      exact ht (by dsimp only [theta]; rw [hz,zero_mul])
    · by_contra h
      have htgt : 2 < t := lt_of_not_ge h
      have ho := PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff_one (by norm_num : (1 : ℝ) < 2) htgt.le
      exact ht (by dsimp only [theta]; rw [ho,sub_self,mul_zero])
  have hphi : ContDiff ℝ (⊤ : ℕ∞) phi := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.contDiff_productTest hpsi htheta
  have hphic : HasCompactSupport phi := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.hasCompactSupport_productTest hpc htc
  obtain ⟨Lip,hLip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hphic hphi (by simp)
  have htd (t : ℝ) : |deriv theta t| ≤ 4*K := by
    have hL := PParabolic.Regularity.Internal.LocalEnergy.Moser.abs_deriv_bottomCutoff_le (by norm_num : (-1 : ℝ) < 0) hK t
    have hU := PParabolic.Regularity.Internal.LocalEnergy.Moser.abs_deriv_bottomCutoff_le (by norm_num : (1 : ℝ) < 2) hK t
    norm_num only [sub_neg_eq_add,zero_add,sub_self,add_zero,div_one,show (2 : ℝ)-1 = 1 by norm_num] at hL hU
    obtain ⟨hL0,hL1⟩ := PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff_bounds (-1) 0 t
    obtain ⟨hU0,hU1⟩ := PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff_bounds 1 2 t
    have hd : deriv theta t = deriv (PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff (-1) 0) t*(1-PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff 1 2 t)+
        PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff (-1) 0 t*(-deriv (PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff 1 2) t) := by
      exact ((((PParabolic.Regularity.Internal.LocalEnergy.Moser.contDiff_bottomCutoff (-1) 0).differentiable (by norm_num) t).hasDerivAt).mul
        ((((PParabolic.Regularity.Internal.LocalEnergy.Moser.contDiff_bottomCutoff 1 2).differentiable (by norm_num) t).hasDerivAt).const_sub 1)).deriv
    rw [hd]
    calc
      _ ≤ |deriv (PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff (-1) 0) t*(1-PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff 1 2 t)|+
          |PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff (-1) 0 t*(-deriv (PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff 1 2) t)| := abs_add_le _ _
      _ ≤ 2*K+2*K := by
        apply add_le_add
        · rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hU1)]
          simpa only [mul_one] using mul_le_mul hL (sub_le_self 1 hU0)
            (sub_nonneg.mpr hU1) (by positivity : 0 ≤ 2*K)
        · rw [abs_mul,abs_of_nonneg hL0,abs_neg]
          simpa only [one_mul] using mul_le_mul hL1 hU (abs_nonneg _) zero_le_one
      _ = 4*K := by ring
  refine ⟨C,phi,hC,hphi,hphic,⟨Lip,hLip⟩,?_,?_,?_,?_,?_⟩
  · intro z
    obtain ⟨hp0,hp1⟩ := PParabolic.Regularity.Internal.LocalEnergy.Moser.spatialCutoff_bounds (5/4) (3/2) z.1
    exact ⟨mul_nonneg hp0 (ht01 z.2).1,mul_le_one₀ hp1 (ht01 z.2).1 (ht01 z.2).2⟩
  · intro z hz
    have hpone := PParabolic.Regularity.Internal.LocalEnergy.Moser.spatialCutoff_one (by norm_num : (0 : ℝ) ≤ 5/4)
      (by norm_num : (5/4 : ℝ) < 3/2) (show PParabolic.spatialLength z.1 ≤ 5/4 from hz.1.le)
    have hLone := PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff_one (by norm_num : (-1 : ℝ) < 0) hz.2.1.le
    have hUzero := PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff_zero (by norm_num : (1 : ℝ) < 2)
      (by linarith only [hz.2.2] : z.2 ≤ (1+2 : ℝ)/2)
    dsimp only [phi,PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest,psi,theta]
    rw [hpone,hLone,hUzero]
    ring
  · refine ⟨tsupport psi,hpc.isCompact,PParabolic.Regularity.Internal.LocalEnergy.Moser.tsupport_spatialCutoff_subset (by norm_num) (by norm_num),?_⟩
    intro t _ht
    exact tsupport_mul_subset_left
  · intro x
    dsimp only [phi,PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest,theta]
    rw [PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff_one (by norm_num : (1 : ℝ) < 2) le_rfl,sub_self,mul_zero,mul_zero]
  · intro z
    constructor
    · rw [show phi = PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest psi theta by rfl,
        PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest_spatialGradient hpsi htheta,norm_smul,
        Real.norm_eq_abs,abs_of_nonneg (ht01 z.2).1]
      have hg : ‖PParabolic.FunctionSpaces.smoothSpatialGradient psi z.1‖ ≤ 32*K := by
        calc
          _ ≤ 8*K/((3/2 : ℝ)-(5/4)) :=
            PParabolic.Regularity.Internal.LocalEnergy.Moser.norm_smoothSpatialGradient_spatialCutoff_le hK0 hK (by norm_num) (by norm_num) z.1
          _ = 32*K := by ring
      have hb := mul_le_mul (ht01 z.2).2 hg (norm_nonneg _) zero_le_one
      dsimp only [C]
      nlinarith only [hb,hK0]
    · rw [show phi = PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest psi theta by rfl,
        PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest_timeDerivative hpsi htheta,abs_mul,
        abs_of_nonneg (PParabolic.Regularity.Internal.LocalEnergy.Moser.spatialCutoff_bounds (5/4) (3/2) z.1).1]
      have hb := mul_le_mul (PParabolic.Regularity.Internal.LocalEnergy.Moser.spatialCutoff_bounds (5/4) (3/2) z.1).2 (htd z.2)
        (abs_nonneg _) zero_le_one
      dsimp only [C]
      nlinarith only [hb,hK0]


-- Holder for the literal two bases, including finiteness.

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_weighted_gradient_holder {n : ℕ} (p : PParabolic.Exponent) (hp : 2 < p.val)
    (e : ℝ) (v : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (mu : Measure (PParabolic.Space n × ℝ)) (hv : ∀ᵐ z ∂mu, 1 ≤ v z)
    (hA : Integrable (fun z => ‖G z‖^p.val*(v z)^(-1-e)) mu)
    (hB : Integrable (fun z => (v z)^((1+e)*(p.val-1))) mu) :
    Integrable (fun z => ‖G z‖^(p.val-1)) mu ∧
    (∫ z, ‖G z‖^(p.val-1) ∂mu) ≤
      (∫ z, ‖G z‖^p.val*(v z)^(-1-e) ∂mu)^((p.val-1)/p.val)*
        (∫ z, (v z)^((1+e)*(p.val-1)) ∂mu)^(1/p.val) := by
  let a := (p.val-1)/p.val
  have hp0 : 0 < p.val := by linarith only [hp]
  have ha0 : 0 < a := div_pos (by linarith only [hp]) hp0
  have ha1 : a < 1 := (div_lt_one hp0).2 (by linarith only [hp])
  have hcomplement : 1-a = 1/p.val := by dsimp only [a]; field_simp; ring
  have hpa : p.val*a = p.val-1 := by
    dsimp only [a]
    field_simp
  have hecancel : (-1-e)*a+((1+e)*(p.val-1))*(1-a) = 0 := by
    dsimp only [a]
    field_simp
    ring
  have hA0 : ∀ᵐ z ∂mu, 0 ≤ ‖G z‖^p.val*(v z)^(-1-e) := by
    filter_upwards [hv] with z hz
    exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (by linarith only [hz]) _)
  have hB0 : ∀ᵐ z ∂mu, 0 ≤ (v z)^((1+e)*(p.val-1)) := by
    filter_upwards [hv] with z hz
    exact Real.rpow_nonneg (by linarith only [hz]) _
  have heq : (fun z => (‖G z‖^p.val*(v z)^(-1-e))^a*
      ((v z)^((1+e)*(p.val-1)))^(1-a)) =ᵐ[mu] fun z => ‖G z‖^(p.val-1) := by
    filter_upwards [hv] with z hz
    have hv0 : 0 ≤ v z := by linarith only [hz]
    have hvpos : 0 < v z := by linarith only [hz]
    rw [Real.mul_rpow (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg hv0 _),
      ← Real.rpow_mul (norm_nonneg _),← Real.rpow_mul hv0,← Real.rpow_mul hv0,
      mul_assoc,← Real.rpow_add hvpos,hecancel,Real.rpow_zero,mul_one,hpa]
  have hi := PParabolic.Regularity.Internal.LocalEnergy.Entropy.integrable_rpow_mul_rpow ha0 ha1 hA0 hB0 hA hB
  have hb := PParabolic.Regularity.Internal.LocalEnergy.Entropy.integral_rpow_mul_rpow_le ha0 ha1 hA0 hB0 hA hB
  refine ⟨hi.congr heq,?_⟩
  rw [integral_congr_ae heq] at hb
  simpa only [a,hcomplement] using hb

private theorem cold_moment_exponent_mono {n : ℕ} {hn : 2 ≤ n}
    {p : PParabolic.Exponent} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p 0 ((2 : ℝ)^p.val) u G)
    (R S q r : ℝ) (hR : R ≤ 8) (hS : S ≤ (2 : ℝ)^p.val)
    (hq : 0 ≤ q) (hqr : q ≤ r) :
    (∫ z in PParabolic.euclideanBall R ×ˢ Ioo 0 S, (u z+1)^q) ≤
      (∫ z in PParabolic.euclideanBall R ×ˢ Ioo 0 S, (u z+1)^r) := by
  have hiq := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_shifted_power_integrable hu R S q hR hS hq
  have hir := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_shifted_power_integrable hu R S r hR hS (hq.trans hqr)
  obtain ⟨_L,hL⟩ := hu.2.1
  have hQ : PParabolic.euclideanBall (n := n) R ×ˢ Ioo 0 S ⊆
      PParabolic.euclideanBall 8 ×ˢ Ioo 0 ((2 : ℝ)^p.val) := by
    intro z hz
    exact ⟨lt_of_lt_of_le hz.1 hR,hz.2.1,hz.2.2.trans_le hS⟩
  have hb := hL.filter_mono (ae_mono (Measure.restrict_mono hQ le_rfl))
  apply integral_mono_ae hiq hir
  filter_upwards [hb] with z hz
  exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hz.1]) hqr

-- all three source powers are controlled by one
-- genuinely integrable subcritical moment; v >= 1 handles the lower powers.

private theorem cold_gradient_power_moments (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (sigma : ℝ) (hsigma : 0 < sigma) :
    let e := p.val/(2*(n : ℝ)*(p.val-1))
    ∃ C : ℝ, 0 < C ∧ ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p 0 ((2 : ℝ)^p.val) u G →
      (∀ k : ℝ, (8 : ℝ)^(1/sigma) ≤ k →
        ∀ᵐ t ∂volume.restrict (Ioo 0 ((2 : ℝ)^p.val)),
          volume {x : PParabolic.Space n | x ∈ PParabolic.euclideanBall 2 ∧ 8*k^(1+sigma) < u (x,t)} ≤
            ENNReal.ofReal (8*k^(-sigma))*volume (PParabolic.euclideanBall (n := n) 2)) →
      IntegrableOn (fun z => (u z+1)^((1+e)*(p.val-1)))
        (PParabolic.euclideanBall (n := n) (5/4) ×ˢ Ioo 0 1) ∧
      IntegrableOn (fun z => (u z+1)^(p.val-1-e)+(u z+1)^(1-e))
        (PParabolic.euclideanBall (n := n) (3/2) ×ˢ Ioo 0 2) ∧
      (∫ z in PParabolic.euclideanBall (n := n) (5/4) ×ˢ Ioo 0 1, (u z+1)^((1+e)*(p.val-1))) ≤ C ∧
      (∫ z in PParabolic.euclideanBall (n := n) (3/2) ×ˢ Ioo 0 2,
        (u z+1)^(p.val-1-e)+(u z+1)^(1-e)) ≤ C := by
  let e := p.val/(2*(n : ℝ)*(p.val-1))
  let q := (1+e)*(p.val-1)
  obtain ⟨_he0,_he1,_heq,hqlo,hqhi,hα0,hβ0,hαq,hβq⟩ := cold_gradient_exponent_bounds n hn p hp
  obtain ⟨C0,hC0,hM⟩ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_cold_moment_constant n hn p hp sigma hsigma q hqlo hqhi
  refine ⟨2*C0+1,by positivity,?_⟩
  intro u G hu htail
  have hMq := hM u G hu htail
  have h2T : (2 : ℝ) ≤ (2 : ℝ)^p.val := by
    calc
      _ = (2 : ℝ)^(1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ (2 : ℝ)^p.val := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hp])
  have hiα := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_shifted_power_integrable hu (3/2) 2 (p.val-1-e) (by norm_num) h2T hα0.le
  have hiβ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_shifted_power_integrable hu (3/2) 2 (1-e) (by norm_num) h2T hβ0.le
  have hsub : PParabolic.euclideanBall (n := n) (5/4) ×ˢ Ioo (0 : ℝ) 1 ⊆ PParabolic.euclideanBall (3/2) ×ˢ Ioo (0 : ℝ) 2 := by
    intro z hz
    refine ⟨?_,hz.2.1,by linarith only [hz.2.2]⟩
    have hx : PParabolic.spatialLength z.1 < 5/4 := hz.1
    change PParabolic.spatialLength z.1 < 3/2
    linarith only [hx]
  refine ⟨hMq.1.mono_set hsub,hiα.add hiβ,?_,?_⟩
  · have hnon : ∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall (n := n) (3/2) ×ˢ Ioo 0 2),
        0 ≤ (u z+1)^q := by
      obtain ⟨_L,hL⟩ := hu.2.1
      have hQ : PParabolic.euclideanBall (n := n) (3/2) ×ˢ Ioo 0 2 ⊆ PParabolic.euclideanBall 8 ×ˢ Ioo 0 ((2 : ℝ)^p.val) := by
        intro z hz
        refine ⟨?_,hz.2.1,hz.2.2.trans_le h2T⟩
        have hx : PParabolic.spatialLength z.1 < 3/2 := hz.1
        change PParabolic.spatialLength z.1 < 8
        linarith only [hx]
      filter_upwards [hL.filter_mono (ae_mono (Measure.restrict_mono hQ le_rfl))] with z hz
      exact Real.rpow_nonneg (by linarith only [hz.1]) q
    have hbi := setIntegral_mono_set hMq.1 hnon (Eventually.of_forall hsub)
    have hbc : (∫ z in PParabolic.euclideanBall (n := n) (5/4) ×ˢ Ioo 0 1, (u z+1)^q) ≤ C0 := hbi.trans hMq.2
    exact hbc.trans (by linarith only [hC0])
  · rw [integral_add hiα hiβ]
    have hα := (cold_moment_exponent_mono hu (3/2) 2 (p.val-1-e) q (by norm_num) h2T hα0.le hαq).trans hMq.2
    have hβ := (cold_moment_exponent_mono hu (3/2) 2 (1-e) q (by norm_num) h2T hβ0.le hβq).trans hMq.2
    linarith only [hα,hβ]


-- keep the original lower trace path
-- explicit on the unscaled physical cylinder after shifting v=u+1.

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_unscaled_gradient_data {n : ℕ} {hn : 2 ≤ n}
    {p : PParabolic.Exponent} (hp : 2 < p.val) {u : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p 0 ((2 : ℝ)^p.val) u G) :
    PParabolic.IsWeakSupersolutionWith p
        (PParabolic.euclideanBall (n := n) (3/2) ×ˢ Ioo 0 2)
        (fun z => u z+1) G ∧
    PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp)
        (PParabolic.euclideanBall (n := n) (3/2)) 0 2 (fun z => u z+1) G ∧
    coldLocalL2Path (PParabolic.euclideanBall (n := n) (3/2)) 0 2 (fun z => u z+1) ∧
    ∃ L : ℝ, ∀ᵐ z ∂volume.restrict
        (PParabolic.euclideanBall (n := n) (3/2) ×ˢ Ioo 0 2),
      1 ≤ u z+1 ∧ u z+1 ≤ L := by
  have hT : (2 : ℝ) ≤ (2 : ℝ)^p.val := by
    calc
      2 = (2 : ℝ)^1 := by norm_num [Real.rpow_one]
      _ ≤ (2 : ℝ)^p.val := Real.rpow_le_rpow_of_exponent_le
        (by norm_num : (1 : ℝ) ≤ 2) (by linarith only [hp])
  have hball : PParabolic.euclideanBall (n := n) (3/2) ⊆ PParabolic.euclideanBall 8 := by
    intro x hx
    change PParabolic.spatialLength x < 8
    have hh : PParabolic.spatialLength x < 3/2 := hx
    linarith only [hh]
  have hQ : PParabolic.euclideanBall (n := n) (3/2) ×ˢ Ioo 0 2 ⊆
      PParabolic.euclideanBall 8 ×ˢ Ioo 0 ((2 : ℝ)^p.val) := by
    intro z hz
    exact ⟨hball hz.1, hz.2.1, hz.2.2.trans_le hT⟩
  have hraw := (hu.1.restrict_open hQ
    ((PParabolic.Analysis.isOpen_euclideanBall _).prod isOpen_Ioo))
  have hpaths8 := (PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace.Internal.local_source_energy_paths (hu := hu) hp)
  have hpaths : PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp)
      (PParabolic.euclideanBall (n := n) (3/2)) 0 2 u G := by
    intro D ho hb hDc hD3 a b ha hab hb2
    have hD8 : closure D ⊆ PParabolic.euclideanBall 8 := hD3.trans hball
    exact hpaths8 D ho hb hDc hD8 a b ha hab (lt_of_lt_of_le hb2 hT)
  have hshiftpaths := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_paths_add_const hpaths 1
  have hlocal : coldLocalL2Path (PParabolic.euclideanBall (n := n) (3/2)) 0 2 u := by
    intro E ho hc hE t ht
    have hE8 : closure E ⊆ PParabolic.euclideanBall 8 := hE.trans hball
    have htime : t ∈ Ico 0 ((2 : ℝ)^p.val) :=
      ⟨ht.1, lt_of_lt_of_le ht.2 hT⟩
    obtain ⟨hm,hlim⟩ := (PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace.Internal.l2_trace_on_compact (hu := hu) E hc hE8 t htime)
    have hI : Ico (0 : ℝ) 2 ⊆ Ico 0 ((2 : ℝ)^p.val) := by
      intro tau htau
      exact ⟨htau.1,lt_of_lt_of_le htau.2 hT⟩
    exact ⟨hm,hlim.mono_left (nhdsWithin_mono t hI)⟩
  have hlocalshift : coldLocalL2Path (PParabolic.euclideanBall (n := n) (3/2)) 0 2
      (fun z => u z+1) := by
    intro E ho hc hE t ht
    obtain ⟨hm,hlim⟩ := hlocal E ho hc hE t ht
    let : IsFiniteMeasure (volume.restrict E) := isFiniteMeasure_restrict.mpr
      ((hc.isBounded.subset subset_closure).measure_lt_top.ne)
    refine ⟨hm.add (memLp_const (1 : ℝ)),?_⟩
    have heq (tau : ℝ) :
        (fun x => (u (x,tau)+1)-(u (x,t)+1)) =
          (fun x => u (x,tau)-u (x,t)) := by
      funext x
      ring
    change Tendsto (fun tau => eLpNorm
      (fun x => (u (x,tau)+1)-(u (x,t)+1)) 2 (volume.restrict E))
      (𝓝[Ico 0 2] t) (𝓝 0)
    have hfun :
        (fun tau : ℝ => eLpNorm
          (fun x => u (x,tau)+1-(u (x,t)+1)) 2 (volume.restrict E)) =
        (fun tau : ℝ => eLpNorm
          (fun x => u (x,tau)-u (x,t)) 2 (volume.restrict E)) := by
      funext tau
      congr 1
      funext x
      ring
    rw [hfun]
    exact hlim
  obtain ⟨L,hL⟩ := hu.2.1
  have hL' := hL.filter_mono (ae_mono (Measure.restrict_mono hQ le_rfl))
  refine ⟨PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_raw_add_const hraw 1,hshiftpaths,hlocalshift,⟨L+1,?_⟩⟩
  filter_upwards [hL'] with z hz
  constructor <;> linarith only [hz.1,hz.2]


-- use the negative-energy composition, prove
-- both real right-hand integrals finite, extract finiteness of the extended
-- weighted gradient, and only then pass to its real integral.

private theorem cold_negative_weighted_gradient_bound (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (sigma : ℝ) (hsigma : 0 < sigma) :
    let e := p.val/(2*(n : ℝ)*(p.val-1))
    ∃ C : ℝ, 0 < C ∧ ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p 0 ((2 : ℝ)^p.val) u G →
      coldTail p.val sigma u →
      IntegrableOn (fun z => ‖G z‖^p.val*(u z+1)^(-1-e))
        (PParabolic.euclideanBall (n := n) (5/4) ×ˢ Ioo 0 1) ∧
      (∫ z in PParabolic.euclideanBall (n := n) (5/4) ×ˢ Ioo 0 1,
        ‖G z‖^p.val*(u z+1)^(-1-e)) ≤
        C*(∫ z in PParabolic.euclideanBall (n := n) (3/2) ×ˢ Ioo 0 2,
          (u z+1)^(p.val-1-e)+(u z+1)^(1-e)) := by
  let e : ℝ := p.val/(2*(n : ℝ)*(p.val-1))
  obtain ⟨he0,he1,_heq,_hqlo,_hqhi,hα0,hβ0,_hαq,_hβq⟩ :=
    cold_gradient_exponent_bounds n hn p hp
  obtain ⟨Cphi,phi,hCphi,hphi,hcompact,hLip,hphi01,hplateau,
      ⟨K,hKcompact,hKD,hKsupport⟩,htop,hderiv⟩ := cold_gradient_cutoff n
  obtain ⟨_Cmom,_hCmom,hMoments⟩ :=
    cold_gradient_power_moments n hn p hp sigma hsigma
  obtain ⟨Cne,hCne,hne⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_cold_negative_energy_constant n hn p hp
      (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp)
  have he : 0 < e := by simpa only [e] using he0
  have helt : e < 1 := by simpa only [e] using he1
  let D := PParabolic.euclideanBall (n := n) (3/2)
  let Q := D ×ˢ Ioo (0 : ℝ) 2
  let Q0 := PParabolic.euclideanBall (n := n) (5/4) ×ˢ Ioo (0 : ℝ) 1
  let cB : ℝ := Cne/e^(p.val-1)
  let cR : ℝ := Cne/(e*(1-e))
  let Cw : ℝ := (cB*Cphi^p.val+cR*(p.val*Cphi))/e
  have hcBpos : 0 < cB := by
    dsimp only [cB]
    exact div_pos hCne (Real.rpow_pos_of_pos he _)
  have hcRpos : 0 < cR := by
    dsimp only [cR]
    exact div_pos hCne (mul_pos he (sub_pos.mpr helt))
  have hCw : 0 < Cw := by
    dsimp only [Cw]
    apply div_pos
    · have hpow : 0 < Cphi^p.val := Real.rpow_pos_of_pos hCphi _
      exact add_pos (mul_pos hcBpos hpow)
        (mul_pos hcRpos (mul_pos (by linarith only [hp]) hCphi))
    · exact he
  refine ⟨Cw,hCw,?_⟩
  intro u G hu htail
  obtain ⟨_hBmoment,hSumInt,_hBbound,_hSumBound⟩ := hMoments u G hu htail
  let v : PParabolic.Space n × ℝ → ℝ := fun z => u z+1
  let W : PParabolic.Space n × ℝ → ℝ := fun z =>
    v z^((-e)-1)*‖G z‖^p.val*phi z^p.val
  let B : PParabolic.Space n × ℝ → ℝ := fun z =>
    v z^(p.val-1+(-e))*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z‖^p.val
  let R : PParabolic.Space n × ℝ → ℝ := fun z =>
    v z^(1+(-e))*max (-PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => phi y^p.val) z) 0
  have hT : (2 : ℝ) ≤ (2 : ℝ)^p.val := by
    calc
      2 = (2 : ℝ)^1 := by norm_num [Real.rpow_one]
      _ ≤ (2 : ℝ)^p.val := Real.rpow_le_rpow_of_exponent_le
        (by norm_num : (1 : ℝ) ≤ 2) (by linarith only [hp])
  have hQsub : Q0 ⊆ Q := by
    intro z hz
    refine ⟨?_,hz.2.1,by linarith only [hz.2.2]⟩
    have hx : PParabolic.spatialLength z.1 < 5/4 := hz.1
    change PParabolic.spatialLength z.1 < 3/2
    linarith only [hx]
  have hdata := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_unscaled_gradient_data hp hu
  rcases hdata with ⟨hraw,hpaths,hlocal,hbound⟩
  obtain ⟨L,hL⟩ := hbound
  have hφLip : ∃ K : ℝ≥0, LipschitzWith K phi := hLip
  have hφrange : ∀ z ∈ D ×ˢ Icc (0 : ℝ) 2, 0 ≤ phi z ∧ phi z ≤ 1 := by
    intro z _hz
    exact hphi01 z
  have hsupport : ∃ K : Set (PParabolic.Space n), IsCompact K ∧ K ⊆ D ∧
      ∀ t ∈ Icc (0 : ℝ) 2, tsupport (fun x => phi (x,t)) ⊆ K :=
    ⟨K,hKcompact,hKD,hKsupport⟩
  have htopD : ∀ x ∈ D, phi (x,2) = 0 := by
    intro x _hx
    exact htop x
  have hεlo : -1 < -e := by linarith only [helt]
  have hεhi : -e < 0 := by linarith only [he]
  have hNE0 := hne D (PParabolic.Analysis.isOpen_euclideanBall _) 0 2 (by norm_num) v G
    hraw hpaths hlocal ⟨L,hL⟩ (-e) hεlo hεhi phi hφLip hφrange
    hsupport htopD
  have hNE :
      ENNReal.ofReal e * (∫⁻ z in Q, ENNReal.ofReal (W z)) +
        essSup (fun t => ∫⁻ x in D,
          ENNReal.ofReal (v (x,t)^(1-e)*(phi (x,t))^p.val))
            (volume.restrict (Ioo (0 : ℝ) 2)) ≤
      ENNReal.ofReal cB * (∫⁻ z in Q, ENNReal.ofReal (B z)) +
        ENNReal.ofReal cR * (∫⁻ z in Q, ENNReal.ofReal (R z)) := by
    simpa [W,B,R,cB,cR,abs_of_neg hεhi,sub_eq_add_neg] using hNE0
  have hLext : ENNReal.ofReal e*(∫⁻ z in Q,ENNReal.ofReal (W z)) ≤
      ENNReal.ofReal cB*(∫⁻ z in Q,ENNReal.ofReal (B z))+
        ENNReal.ofReal cR*(∫⁻ z in Q,ENNReal.ofReal (R z)) :=
    (le_add_of_nonneg_right (bot_le : 0 ≤ essSup (fun t => ∫⁻ x in D,
      ENNReal.ofReal (v (x,t)^(1-e)*(phi (x,t))^p.val))
        (volume.restrict (Ioo (0 : ℝ) 2)))).trans hNE
  have hAlpha : IntegrableOn (fun z => v z^(p.val-1-e)) Q :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_shifted_power_integrable hu (3/2) 2 (p.val-1-e) (by norm_num) hT hα0.le
  have hBeta : IntegrableOn (fun z => v z^(1-e)) Q :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_shifted_power_integrable hu (3/2) 2 (1-e) (by norm_num) hT hβ0.le
  have hVmeas : AEStronglyMeasurable v (volume.restrict Q) := hraw.1.1
  have hGmeas : AEStronglyMeasurable G (volume.restrict Q) := hraw.1.2.1
  have hVnon : ∀ᵐ z ∂volume.restrict Q, 1 ≤ v z := hL.mono fun z hz => hz.1
  have hWmeas : AEStronglyMeasurable W (volume.restrict Q) := by
    dsimp only [W]
    exact ((((hVmeas.aemeasurable.pow_const ((-e)-1)).aestronglyMeasurable).mul
      ((hGmeas.norm.aemeasurable.pow_const p.val).aestronglyMeasurable)).mul
      ((hphi.continuous.aemeasurable.pow_const p.val).aestronglyMeasurable))
  have hWnon : ∀ᵐ z ∂volume.restrict Q, 0 ≤ W z := by
    filter_upwards [hL] with z hz
    dsimp only [W,v]
    exact mul_nonneg (mul_nonneg
      (Real.rpow_nonneg (by linarith only [hz.1]) _)
      (Real.rpow_nonneg (norm_nonneg _) _))
      (Real.rpow_nonneg (hphi01 z).1 _)
  have hAlpha0 : ∀ᵐ z ∂volume.restrict Q, 0 ≤ v z^(p.val-1-e) := by
    filter_upwards [hVnon] with z hz
    exact Real.rpow_nonneg (by linarith only [hz]) _
  have hBeta0 : ∀ᵐ z ∂volume.restrict Q, 0 ≤ v z^(1-e) := by
    filter_upwards [hVnon] with z hz
    exact Real.rpow_nonneg (by linarith only [hz]) _
  have hGradCont : Continuous (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.continuous_testSpatialGradient_C1 (hphi.of_le (by norm_num))
  have hGradFactorAem : AEStronglyMeasurable
      (fun z => ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z‖^p.val) (volume.restrict Q) :=
    ((hGradCont.norm.aemeasurable.pow_const p.val).aestronglyMeasurable)
  have hGradFactorBound : ∀ᵐ z ∂volume.restrict Q,
      ‖‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z‖^p.val‖ ≤ Cphi^p.val := by
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact Real.rpow_le_rpow (norm_nonneg _) (hderiv z).1 (by linarith only [hp])
  have hBint : IntegrableOn B Q := hAlpha.mul_bdd hGradFactorAem hGradFactorBound
  have hB0 : ∀ᵐ z ∂volume.restrict Q, 0 ≤ B z := by
    filter_upwards [hVnon] with z hz
    dsimp only [B,v]
    exact mul_nonneg (Real.rpow_nonneg (by linarith only [hz]) _)
      (Real.rpow_nonneg (norm_nonneg _) _)
  have hphi1 : ContDiff ℝ 1 phi := hphi.of_le (by norm_num)
  obtain ⟨hPowCont,_hPowComp,_hPowLip,_hPowGrad,hPowTime⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.source_cutoff_power_data p hphi hcompact hphi01
  have hTimeCont : Continuous
      (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => phi y^p.val)) :=
    (hPowCont.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hRFactorAem : AEStronglyMeasurable
      (fun z => max (-PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => phi y^p.val) z) 0)
        (volume.restrict Q) :=
    (hTimeCont.neg.max continuous_const).aestronglyMeasurable
  have hTimeFactorBound : ∀ᵐ z ∂volume.restrict Q,
      ‖max (-PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => phi y^p.val) z) 0‖ ≤ p.val*Cphi := by
    filter_upwards with z
    have hphiPow : 0 ≤ phi z^(p.val-1) ∧ phi z^(p.val-1) ≤ 1 := by
      constructor
      · exact Real.rpow_nonneg (hphi01 z).1 _
      · calc
          phi z^(p.val-1) ≤ (1 : ℝ)^(p.val-1) := Real.rpow_le_rpow
            (hphi01 z).1 (hphi01 z).2 (by linarith only [hp])
          _ = 1 := Real.one_rpow _
    rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
    calc
      max (-PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => phi y^p.val) z) 0 ≤
          |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => phi y^p.val) z| :=
        max_le (neg_le_abs _) (abs_nonneg _)
      _ = p.val*phi z^(p.val-1)*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi z| := by
        rw [hPowTime z,abs_mul,abs_mul,
          abs_of_pos (show 0 < p.val by linarith only [hp]),
          abs_of_nonneg hphiPow.1]
      _ ≤ p.val*Cphi := by
        have hmul : phi z^(p.val-1)*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi z| ≤ 1*Cphi :=
          mul_le_mul hphiPow.2 (hderiv z).2 (abs_nonneg _) (by norm_num)
        calc
          p.val*phi z^(p.val-1)*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi z| =
              p.val*(phi z^(p.val-1)*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi z|) := by ring
          _ ≤ p.val*(1*Cphi) := mul_le_mul_of_nonneg_left hmul (by linarith only [hp])
          _ = p.val*Cphi := by ring
  have hRint : IntegrableOn R Q := hBeta.mul_bdd hRFactorAem hTimeFactorBound
  have hR0 : ∀ᵐ z ∂volume.restrict Q, 0 ≤ R z := by
    filter_upwards [hVnon] with z hz
    dsimp only [R,v]
    exact mul_nonneg (Real.rpow_nonneg (by linarith only [hz]) _)
      (le_max_right _ _)
  have hBlin := ofReal_integral_eq_lintegral_ofReal hBint hB0
  have hRlin := ofReal_integral_eq_lintegral_ofReal hRint hR0
  have hRhs : ENNReal.ofReal cB*(∫⁻ z in Q,ENNReal.ofReal (B z))+
      ENNReal.ofReal cR*(∫⁻ z in Q,ENNReal.ofReal (R z)) < ∞ := by
    rw [←hBlin,←hRlin]
    exact ENNReal.add_lt_top.mpr ⟨
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩
  have hWlin : (∫⁻ z in Q,ENNReal.ofReal (W z)) < ∞ := by
    by_contra hnot
    have htop : (∫⁻ z in Q,ENNReal.ofReal (W z)) = ∞ := top_unique (not_lt.mp hnot)
    have htopmul : ENNReal.ofReal e*∞ = ∞ := by
      rw [ENNReal.mul_top (ENNReal.ofReal_pos.mpr he).ne']
    rw [htop,htopmul] at hLext
    exact (not_le_of_gt hRhs) hLext
  have hWint : IntegrableOn W Q := by
    refine ⟨hWmeas,(hasFiniteIntegral_iff_ofReal hWnon).mpr hWlin⟩
  have hWlinEq := ofReal_integral_eq_lintegral_ofReal hWint hWnon
  have hcB0 : 0 ≤ cB := le_of_lt (div_pos hCne (Real.rpow_pos_of_pos he _))
  have hcR0 : 0 ≤ cR := le_of_lt (div_pos hCne (mul_pos he (sub_pos.mpr helt)))
  have hWreal0 : 0 ≤ ∫ z in Q, W z := integral_nonneg_of_ae hWnon
  have hBreal0 : 0 ≤ ∫ z in Q, B z := integral_nonneg_of_ae hB0
  have hRreal0 : 0 ≤ ∫ z in Q, R z := integral_nonneg_of_ae hR0
  have hterms0 : 0 ≤ cB*(∫ z in Q,B z) ∧ 0 ≤ cR*(∫ z in Q,R z) :=
    ⟨mul_nonneg hcB0 hBreal0,mul_nonneg hcR0 hRreal0⟩
  have hNEreal := hLext
  rw [←hWlinEq,←hBlin,←hRlin,←ENNReal.ofReal_mul he.le,
    ←ENNReal.ofReal_mul hcB0,←ENNReal.ofReal_mul hcR0,
    ←ENNReal.ofReal_add hterms0.1 hterms0.2] at hNEreal
  have hsum0 : 0 ≤ cB*(∫ z in Q,B z)+cR*(∫ z in Q,R z) :=
    add_nonneg hterms0.1 hterms0.2
  have hNEreal' := (ENNReal.ofReal_le_ofReal_iff hsum0).mp hNEreal
  have hAlphaLe : (∫ z in Q,v z^(p.val-1-e)) ≤
      (∫ z in Q,v z^(p.val-1-e)+v z^(1-e)) := by
    apply integral_mono_ae hAlpha hSumInt
    filter_upwards [hBeta0] with z hz
    exact le_add_of_nonneg_right hz
  have hBetaLe : (∫ z in Q,v z^(1-e)) ≤
      (∫ z in Q,v z^(p.val-1-e)+v z^(1-e)) := by
    apply integral_mono_ae hBeta hSumInt
    filter_upwards [hAlpha0] with z hz
    exact le_add_of_nonneg_left hz
  have hBmajor : IntegrableOn
      (fun z => Cphi^p.val*v z^(p.val-1-e)) Q := hAlpha.const_mul (Cphi^p.val)
  have hBpoint : ∀ᵐ z ∂volume.restrict Q,
      B z ≤ Cphi^p.val*v z^(p.val-1-e) := by
    filter_upwards [hVnon] with z hz
    dsimp only [B,v]
    calc
      (u z + 1)^(p.val-1+(-e))*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z‖^p.val
          ≤ (u z + 1)^(p.val-1+(-e))*Cphi^p.val :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) (hderiv z).1
            (show 0 ≤ p.val by linarith only [hp]))
          (Real.rpow_nonneg (le_trans (by norm_num) hz) _)
      _ = Cphi^p.val*(u z + 1)^(p.val-1-e) := by ring
  have hBintle : (∫ z in Q,B z) ≤
      Cphi^p.val*(∫ z in Q,v z^(p.val-1-e)) := by
    calc
      _ ≤ ∫ z in Q,Cphi^p.val*v z^(p.val-1-e) := integral_mono_ae hBint hBmajor hBpoint
      _ = _ := by rw [integral_const_mul]
  have hRmajor : IntegrableOn (fun z => (p.val*Cphi)*v z^(1-e)) Q :=
    hBeta.const_mul (p.val*Cphi)
  have hRpoint : ∀ᵐ z ∂volume.restrict Q,
      R z ≤ (p.val*Cphi)*v z^(1-e) := by
    filter_upwards [hVnon,hTimeFactorBound] with z hz ht
    dsimp only [R,v]
    rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)] at ht
    calc
      (u z + 1)^(1+(-e))*max (-PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => phi y^p.val) z) 0
          ≤ (u z + 1)^(1+(-e))*(p.val*Cphi) :=
        mul_le_mul_of_nonneg_left ht
          (Real.rpow_nonneg (le_trans (by norm_num) hz) _)
      _ = (p.val*Cphi)*(u z + 1)^(1-e) := by ring
  have hRintle : (∫ z in Q,R z) ≤
      (p.val*Cphi)*(∫ z in Q,v z^(1-e)) := by
    calc
      _ ≤ ∫ z in Q,(p.val*Cphi)*v z^(1-e) := integral_mono_ae hRint hRmajor hRpoint
      _ = _ := by rw [integral_const_mul]
  have hSum0 : ∀ᵐ z ∂volume.restrict Q,
      0 ≤ v z^(p.val-1-e)+v z^(1-e) := by
    filter_upwards [hAlpha0,hBeta0] with z hα hβ
    exact add_nonneg hα hβ
  have hS : 0 ≤ ∫ z in Q,v z^(p.val-1-e)+v z^(1-e) :=
    integral_nonneg_of_ae hSum0
  have hNEbound : e*(∫ z in Q,W z) ≤
      (cB*Cphi^p.val+cR*(p.val*Cphi))*(∫ z in Q,
        v z^(p.val-1-e)+v z^(1-e)) := by
    calc
      _ ≤ cB*(∫ z in Q,B z)+cR*(∫ z in Q,R z) := hNEreal'
      _ ≤ cB*(Cphi^p.val*(∫ z in Q,v z^(p.val-1-e)))+
          cR*((p.val*Cphi)*(∫ z in Q,v z^(1-e))) := by
        exact add_le_add
          (mul_le_mul_of_nonneg_left hBintle hcB0)
          (mul_le_mul_of_nonneg_left hRintle hcR0)
      _ ≤ cB*(Cphi^p.val*(∫ z in Q,v z^(p.val-1-e)+v z^(1-e)))+
          cR*((p.val*Cphi)*(∫ z in Q,v z^(p.val-1-e)+v z^(1-e))) := by
        exact add_le_add
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hAlphaLe (Real.rpow_nonneg hCphi.le _)) hcB0)
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hBetaLe (mul_nonneg (by linarith only [hp]) hCphi.le)) hcR0)
      _ = _ := by ring
  have hWbound : (∫ z in Q,W z) ≤ Cw*(∫ z in Q,
      v z^(p.val-1-e)+v z^(1-e)) := by
    have hdiv : (∫ z in Q,W z) ≤
        ((cB*Cphi^p.val+cR*(p.val*Cphi))*(∫ z in Q,
          v z^(p.val-1-e)+v z^(1-e)))/e :=
      (le_div_iff₀ he).2 (by nlinarith only [hNEbound])
    calc
      _ ≤ _ := hdiv
      _ = _ := by
        dsimp only [Cw]
        field_simp [he.ne']
        
  have hWinner : IntegrableOn W Q0 := hWint.mono_set hQsub
  have hQ0meas : MeasurableSet Q0 :=
    ((PParabolic.Analysis.isOpen_euclideanBall _).prod isOpen_Ioo).measurableSet
  have hWcutEq : W =ᵐ[volume.restrict Q0]
      (fun z => ‖G z‖^p.val*(v z)^(-1-e)) := by
    filter_upwards [ae_restrict_mem hQ0meas] with z hz
    have hplateauz := hplateau z hz
    dsimp only [W]
    rw [hplateauz,Real.one_rpow,show (-e)-1 = -1-e by ring]
    ring
  have hAint : IntegrableOn
      (fun z => ‖G z‖^p.val*(v z)^(-1-e)) Q0 := hWinner.congr hWcutEq
  have hWbound' := hWbound
  have hCut := setIntegral_mono_set hWint hWnon (Eventually.of_forall hQsub)
  constructor
  · exact hAint
  · calc
      _ = ∫ z in Q0,W z := integral_congr_ae hWcutEq.symm
      _ ≤ ∫ z in Q,W z := hCut
      _ ≤ Cw*(∫ z in Q,v z^(p.val-1-e)+v z^(1-e)) := hWbound'

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_cold_gradient_factor_constant (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (sigma : ℝ) (hsigma : 0 < sigma) :
    let e := p.val/(2*(n : ℝ)*(p.val-1))
    ∃ C : ℝ, 0 < C ∧ 0 < e ∧ e < 1 ∧
      ∃ phi : PParabolic.Space n × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) phi ∧ (∀ z, 0 ≤ phi z ∧ phi z ≤ 1) ∧
      (∀ z ∈ PParabolic.euclideanBall (n := n) (5/4) ×ˢ Ioo 0 1, phi z = 1) ∧
      (∃ K : Set (PParabolic.Space n), IsCompact K ∧ K ⊆ PParabolic.euclideanBall (n := n) (3/2) ∧
        ∀ t ∈ Icc (0 : ℝ) 2, tsupport (fun x => phi (x,t)) ⊆ K) ∧
      (∀ x, phi (x,2) = 0) ∧
      (∀ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z‖ ≤ C ∧ abs (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi z) ≤ C) ∧
      ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p 0 ((2 : ℝ)^p.val) u G →
      coldTail p.val sigma u →
      let Q := PParabolic.euclideanBall (n := n) (5/4) ×ˢ Ioo 0 1
      let v := fun z => u z+1
      let A := ∫ z in Q, ‖G z‖^p.val*(v z)^(-1-e)
      let B := ∫ z in Q, (v z)^((1+e)*(p.val-1))
      IntegrableOn (fun z => ‖G z‖^p.val*(v z)^(-1-e)) Q ∧
      IntegrableOn (fun z => (v z)^((1+e)*(p.val-1))) Q ∧
      (1+e)*(p.val-1) = p.val-1+p.val/(2*n) ∧
      (1+e)*(p.val-1) < p.val-1+p.val/n ∧
      (∫ z in Q, ‖G z‖^(p.val-1)) ≤ A^((p.val-1)/p.val)*B^(1/p.val) ∧
      B ≤ C ∧
      A ≤ C*(∫ z in PParabolic.euclideanBall (n := n) (3/2) ×ˢ Ioo 0 2,
        (v z)^(p.val-1-e)+(v z)^(1-e)) ∧
      (∫ z in PParabolic.euclideanBall (n := n) (3/2) ×ˢ Ioo 0 2,
        (v z)^(p.val-1-e)+(v z)^(1-e)) ≤ C ∧
      (∫ z in Q, ‖G z‖^(p.val-1)) ≤ C := by
  let e := p.val/(2*(n : ℝ)*(p.val-1))
  obtain ⟨he0,he1,heq,hqlo,hqhi,_hα0,_hβ0,_hαq,_hβq⟩ :=
    Wiener.LocalEnergy.Degenerate.cold_gradient_exponent_bounds n hn p hp
  obtain ⟨Cphi,phi,hCphi,hphi,hcompact,hLip,hphi01,hplateau,
      ⟨K,hKcompact,hKD,hKsupport⟩,htop,hderiv⟩ := Wiener.LocalEnergy.Degenerate.cold_gradient_cutoff n
  obtain ⟨Cmom,hCmom,hMoments⟩ :=
    Wiener.LocalEnergy.Degenerate.cold_gradient_power_moments n hn p hp sigma hsigma
  obtain ⟨Cweighted,hCweighted,hWeighted⟩ :=
    Wiener.LocalEnergy.Degenerate.cold_negative_weighted_gradient_bound n hn p hp sigma hsigma
  let Hc := (Cweighted*Cmom)^((p.val-1)/p.val)*Cmom^(1/p.val)
  let C := Cphi+Cmom+Cweighted+Hc+1
  have hHc0 : 0 ≤ Hc := by
    dsimp only [Hc]
    exact mul_nonneg
      (Real.rpow_nonneg (mul_nonneg hCweighted.le hCmom.le) _)
      (Real.rpow_nonneg hCmom.le _)
  have hC : 0 < C := by dsimp only [C]; positivity
  have hCphiC : Cphi ≤ C := by dsimp only [C]; linarith
  have hCmomC : Cmom ≤ C := by dsimp only [C]; linarith
  have hCweightedC : Cweighted ≤ C := by dsimp only [C]; linarith
  have hHcC : Hc ≤ C := by dsimp only [C]; linarith
  have hSupport : ∃ K : Set (PParabolic.Space n), IsCompact K ∧
      K ⊆ PParabolic.euclideanBall (n := n) (3/2) ∧
      ∀ t ∈ Icc (0 : ℝ) 2, tsupport (fun x => phi (x,t)) ⊆ K :=
    ⟨K,hKcompact,hKD,hKsupport⟩
  refine ⟨C,hC,he0,he1,phi,hphi,hphi01,hplateau,hSupport,htop,?_,?_⟩
  · intro z
    exact ⟨(hderiv z).1.trans hCphiC,
      (hderiv z).2.trans hCphiC⟩
  · intro u G hu htail
    let Q0 := PParabolic.euclideanBall (n := n) (5/4) ×ˢ Ioo (0 : ℝ) 1
    let Q := PParabolic.euclideanBall (n := n) (3/2) ×ˢ Ioo (0 : ℝ) 2
    let v : PParabolic.Space n × ℝ → ℝ := fun z => u z+1
    let A := ∫ z in Q0, ‖G z‖^p.val*(v z)^(-1-e)
    let B := ∫ z in Q0, (v z)^((1+e)*(p.val-1))
    have hQsub : Q0 ⊆ Q := by
      intro z hz
      refine ⟨?_,hz.2.1,by linarith only [hz.2.2]⟩
      have hx : PParabolic.spatialLength z.1 < 5/4 := hz.1
      change PParabolic.spatialLength z.1 < 3/2
      linarith only [hx]
    rcases PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_unscaled_gradient_data hp hu with
      ⟨_hraw,_hpaths,_hlocal,⟨L,hL⟩⟩
    have hVnonQ : ∀ᵐ z ∂volume.restrict Q, 1 ≤ v z := by
      filter_upwards [hL] with z hz
      exact hz.1
    have hVnonQ0 : ∀ᵐ z ∂volume.restrict Q0, 1 ≤ v z := by
      have hL0 := hL.filter_mono
        (ae_mono (Measure.restrict_mono hQsub le_rfl))
      filter_upwards [hL0] with z hz
      exact hz.1
    obtain ⟨hBint,_hSumInt,hBbound,hSumBound⟩ := hMoments u G hu htail
    obtain ⟨hAint,hAweighted⟩ := hWeighted u G hu htail
    have hSum0 : ∀ᵐ z ∂volume.restrict Q, 0 ≤
        v z^(p.val-1-e)+v z^(1-e) := by
      filter_upwards [hVnonQ] with z hz
      exact add_nonneg (Real.rpow_nonneg (le_trans (by norm_num) hz) _)
        (Real.rpow_nonneg (le_trans (by norm_num) hz) _)
    have hSumNonneg : 0 ≤ ∫ z in Q, v z^(p.val-1-e)+v z^(1-e) :=
      integral_nonneg_of_ae hSum0
    have hSumBoundC : (∫ z in Q, v z^(p.val-1-e)+v z^(1-e)) ≤ C :=
      hSumBound.trans hCmomC
    have hAupper : A ≤ Cweighted*Cmom := by
      dsimp only [A]
      exact hAweighted.trans
        (mul_le_mul_of_nonneg_left hSumBound (le_of_lt hCweighted))
    have hA0 : 0 ≤ A := by
      dsimp only [A]
      apply integral_nonneg_of_ae
      filter_upwards [hVnonQ0] with z hz
      exact mul_nonneg
        (Real.rpow_nonneg (norm_nonneg _) _)
        (Real.rpow_nonneg (le_trans (by norm_num) hz) _)
    have hB0 : 0 ≤ B := by
      dsimp only [B]
      apply integral_nonneg_of_ae
      filter_upwards [hVnonQ0] with z hz
      exact Real.rpow_nonneg (le_trans (by norm_num) hz) _
    have hp0 : 0 < p.val := by linarith only [hp]
    have ha0 : 0 ≤ (p.val-1)/p.val :=
      div_nonneg (by linarith only [hp]) hp0.le
    have hb0 : 0 ≤ 1/p.val := div_nonneg (by norm_num) hp0.le
    have hApow : A^((p.val-1)/p.val) ≤
        (Cweighted*Cmom)^((p.val-1)/p.val) :=
      Real.rpow_le_rpow hA0 hAupper ha0
    have hBpow : B^(1/p.val) ≤ Cmom^(1/p.val) :=
      Real.rpow_le_rpow hB0 hBbound hb0
    have hProduct : A^((p.val-1)/p.val)*B^(1/p.val) ≤ Hc := by
      dsimp only [Hc]
      exact mul_le_mul hApow hBpow
        (Real.rpow_nonneg hB0 _)
        (Real.rpow_nonneg (mul_nonneg hCweighted.le hCmom.le) _)
    have hHolder := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_weighted_gradient_holder p hp e v G
      (volume.restrict Q0) hVnonQ0 hAint hBint
    have hHolderBound : (∫ z in Q0, ‖G z‖^(p.val-1)) ≤
        A^((p.val-1)/p.val)*B^(1/p.val) := by
      simpa only [A,B] using hHolder.2
    have hAfinal : A ≤ C*(∫ z in Q, v z^(p.val-1-e)+v z^(1-e)) := by
      dsimp only [A]
      exact hAweighted.trans
        (mul_le_mul_of_nonneg_right hCweightedC hSumNonneg)
    refine ⟨hAint,hBint,heq,hqhi,hHolderBound,?_,?_,?_,?_⟩
    · exact hBbound.trans hCmomC
    · exact hAfinal
    · exact hSumBoundC
    · calc
        (∫ z in Q0, ‖G z‖^(p.val-1)) ≤
            A^((p.val-1)/p.val)*B^(1/p.val) := hHolderBound
        _ ≤ Hc := hProduct
        _ ≤ C := hHcC

-- invoke Holder with the two finite factors from
-- GradientFactors to get genuine integrability of the lower gradient power.

end Wiener.LocalEnergy.Degenerate
