/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.RawOpen
public import PParabolic.Analysis.Geometry.EuclideanBall
public import PParabolic.Equation.Weak.Renormalized.Distribution
public import PParabolic.Equation.Weak.TruncatedEnergy
import PParabolic.Equation.Evolution.TruncationDissipativity
public import PParabolic.FunctionSpaces.Sobolev.Nonlinear.Bochner
public import PParabolic.FunctionSpaces.Sobolev.Multiplier.PowerCutoff
public import PParabolic.Equation.Weak.Trace.Profile
public import PParabolic.Equation.Weak.JointTest
import PParabolic.Regularity.Power.LipschitzCaccioppoliSource
import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.NonnegativeDensity
import PParabolic.FunctionSpaces.Sobolev.CompactSobolevZeroTrace
import PParabolic.Regularity.Caccioppoli.Integrability
public import PParabolic.Regularity.Degenerate.PositiveLevelPersistence
import PParabolic.Analysis.SmoothCompactCutoff
import PParabolic.FunctionSpaces.Sobolev.LipschitzSobolevComposition
import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.SmoothDensity.Localization
import PParabolic.Regularity.Singular.Lower.BallBoundary
import PParabolic.Analysis.LpSections
import PParabolic.Regularity.Hot.Delayed
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Degenerate
end Wiener.LocalEnergy.Degenerate
namespace Wiener.LocalEnergy.Degenerate.IsL2LebesgueSlice
end Wiener.LocalEnergy.Degenerate.IsL2LebesgueSlice

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff NNReal
namespace Wiener.LocalEnergy.Degenerate

/-- A genuine globally admissible convex primitive for the reflected
regularized negative-power test. On the whole nonpositive state half-line it
has the exact source formula; the global derivative bound depends only on rho,p. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_reflected_negative_power_extension (p ρ : ℝ) (hp : 2 < p) (hρ : 0 < ρ) :
    ∃ (J N : ℝ → ℝ) (A : ℝ),
      (∀ x, HasDerivAt J (N x) x) ∧ ContDiff ℝ 1 N ∧ Monotone N ∧
      ConvexOn ℝ univ J ∧ 0 ≤ A ∧ (∀ x, |deriv N x| ≤ A) ∧
      (∀ x, 0 < N x) ∧ ∀ x : ℝ, x ≤ 0 →
        J x = (ρ-x)^(2-p)/(p-2) ∧ N x = (ρ-x)^(1-p) ∧
          deriv N x = (p-1)*(ρ-x)^(-p) := by
  let K : ℝ → ℝ := fun x => (p-1)*(ρ-min x 0)^(-p)
  have hden (x : ℝ) : 0 < ρ-min x 0 := by
    have hm := min_le_right x (0:ℝ)
    linarith only [hm,hρ]
  have hK : Continuous K := continuous_const.mul
    ((continuous_const.sub (continuous_id.min continuous_const)).rpow_const
      (fun x => Or.inl (hden x).ne'))
  have hp1 : 0 < p-1 := by linarith only [hp]
  have hK0 (x : ℝ) : 0 ≤ K x := mul_nonneg hp1.le (Real.rpow_nonneg (hden x).le _)
  let N : ℝ → ℝ := fun x => ρ^(1-p)+∫ t in (0:ℝ)..x, K t
  have hN (x : ℝ) : HasDerivAt N (K x) x :=
    (intervalIntegral.integral_hasDerivAt_right (hK.intervalIntegrable 0 x)
      hK.aestronglyMeasurable.stronglyMeasurableAtFilter hK.continuousAt).const_add _
  have hNd : deriv N = K := funext (fun x => (hN x).deriv)
  have hNc : ContDiff ℝ 1 N := contDiff_one_iff_deriv.mpr
    ⟨fun x => (hN x).differentiableAt,hNd.symm ▸ hK⟩
  have hNm : Monotone N := monotone_of_hasDerivAt_nonneg hN hK0
  have hNeq (x : ℝ) (hx : x ≤ 0) : N x = (ρ-x)^(1-p) := by
    have hd (t : ℝ) (ht : t ∈ uIcc 0 x) :
        HasDerivAt (fun v : ℝ => (ρ-v)^(1-p)) (K t) t := by
      rw [uIcc_of_ge hx] at ht
      have hb : 0 < ρ-t := by linarith only [hρ,ht.2]
      have hd := ((hasDerivAt_const t ρ).sub (hasDerivAt_id t)).rpow_const
        (p := 1-p) (Or.inl hb.ne')
      simp only [Pi.sub_apply,id_eq] at hd
      rw [show 1-p-1 = -p by ring] at hd
      dsimp only [K]
      rw [min_eq_left ht.2]
      convert! hd using 1
      ring
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hK.intervalIntegrable 0 x)
    dsimp only [N]
    rw [hi,sub_zero]
    ring
  let J : ℝ → ℝ := fun x => ρ^(2-p)/(p-2)+∫ t in (0:ℝ)..x, N t
  have hJ (x : ℝ) : HasDerivAt J (N x) x :=
    (intervalIntegral.integral_hasDerivAt_right (hNc.continuous.intervalIntegrable 0 x)
      hNc.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hNc.continuous.continuousAt).const_add _
  have hJd : deriv J = N := funext (fun x => (hJ x).deriv)
  have hJc : ConvexOn ℝ univ J :=
    (hJd.symm ▸ hNm).convexOn_univ_of_deriv (fun x => (hJ x).differentiableAt)
  have hJeq (x : ℝ) (hx : x ≤ 0) : J x = (ρ-x)^(2-p)/(p-2) := by
    have hd (t : ℝ) (ht : t ∈ uIcc 0 x) :
        HasDerivAt (fun v : ℝ => (ρ-v)^(2-p)/(p-2)) (N t) t := by
      rw [uIcc_of_ge hx] at ht
      rw [hNeq t ht.2]
      have hb : 0 < ρ-t := by linarith only [hρ,ht.2]
      have hd := (((hasDerivAt_const t ρ).sub (hasDerivAt_id t)).rpow_const
        (p := 2-p) (Or.inl hb.ne')).div_const (p-2)
      simp only [Pi.sub_apply,id_eq] at hd
      rw [show 2-p-1 = 1-p by ring] at hd
      convert! hd using 1
      have hcoef : (0-1)*(2-p) = p-2 := by ring
      rw [hcoef,mul_div_cancel_left₀ _ (sub_pos.mpr hp).ne']
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hNc.continuous.intervalIntegrable 0 x)
    dsimp only [J]
    rw [hi,sub_zero]
    ring
  refine ⟨J,N,(p-1)*ρ^(-p),hJ,hNc,hNm,hJc,by positivity,?_,?_,?_⟩
  · intro x
    rw [hNd,abs_of_nonneg (hK0 x)]
    apply mul_le_mul_of_nonneg_left _ hp1.le
    apply Real.rpow_le_rpow_of_nonpos hρ
    · have hm := min_le_right x (0:ℝ)
      linarith only [hm]
    · linarith only [hp]
  · intro x
    rcases le_total x 0 with hx | hx
    · rw [hNeq x hx]
      exact Real.rpow_pos_of_pos (by linarith only [hρ,hx]) _
    · have hzero : N 0 = ρ^(1-p) := by dsimp only [N]; rw [intervalIntegral.integral_same,add_zero]
      exact (hzero.symm ▸ Real.rpow_pos_of_pos hρ (1-p)).trans_le (hNm hx)
  · intro x hx
    refine ⟨hJeq x hx,hNeq x hx,?_⟩
    rw [hNd]
    dsimp only [K]
    rw [min_eq_left hx]

/-- The monotone signed negative-power test and its convex primitive on the
original nonnegative state range, with globally admissible derivatives. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_negative_power_convex_extension (p ρ : ℝ) (hp : 2 < p) (hρ : 0 < ρ) :
    ∃ (J N : ℝ → ℝ) (A : ℝ),
      (∀ x, HasDerivAt J (N x) x) ∧ ContDiff ℝ 1 N ∧ Monotone N ∧
      ConvexOn ℝ univ J ∧ 0 ≤ A ∧ (∀ x, |deriv N x| ≤ A) ∧
      (∀ x, N x < 0) ∧ ∀ x : ℝ, 0 ≤ x →
        J x = (x+ρ)^(2-p)/(p-2) ∧ N x = -(x+ρ)^(1-p) ∧
          deriv N x = (p-1)*(x+ρ)^(-p) := by
  obtain ⟨J0,N0,A,hJ0,hN0,hmono,_hconv,hA0,hA,hpos,hagree⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_reflected_negative_power_extension p ρ hp hρ
  let J : ℝ → ℝ := fun x => J0 (-x)
  let N : ℝ → ℝ := fun x => -N0 (-x)
  have hJ (x : ℝ) : HasDerivAt J (N x) x := by
    convert! (hJ0 (-x)).comp x (hasDerivAt_neg x) using 1
    ring
  have hNc : ContDiff ℝ 1 N := (hN0.comp contDiff_neg).neg
  have hNm : Monotone N := by
    intro x y hxy
    exact neg_le_neg (hmono (neg_le_neg hxy))
  have hNd (x : ℝ) : HasDerivAt N (deriv N0 (-x)) x := by
    have h := (((hN0.differentiable (by norm_num)) (-x)).hasDerivAt.comp x (hasDerivAt_neg x)).neg
    convert! h using 1
    ring
  have hJd : deriv J = N := funext (fun x => (hJ x).deriv)
  refine ⟨J,N,A,hJ,hNc,hNm,
    (hJd.symm ▸ hNm).convexOn_univ_of_deriv (fun x => (hJ x).differentiableAt),hA0,?_,?_,?_⟩
  · intro x
    rw [(hNd x).deriv]
    exact hA (-x)
  · exact fun x => neg_lt_zero.mpr (hpos (-x))
  · intro x hx
    have h := hagree (-x) (neg_nonpos.mpr hx)
    refine ⟨?_,?_,?_⟩
    · simpa only [J,sub_neg_eq_add,add_comm ρ x] using h.1
    · simpa only [N,sub_neg_eq_add,add_comm ρ x] using congrArg Neg.neg h.2.1
    · rw [(hNd x).deriv]
      simpa only [sub_neg_eq_add,add_comm ρ x] using h.2.2

/-- The negative-power cutoff error has a constant independent of the
regularization parameter and the solution bound, including cutoff zeros. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_negative_power_cutoff_young_constant (p : PParabolic.Exponent) :
    ∃ C : ℝ, 0 < C ∧ ∀ v g z d : ℝ,
      0 < v → 0 ≤ g → 0 ≤ z → 0 ≤ d →
      p.val*v^(1-p.val)*g^(p.val-1)*z^(p.val-1)*d ≤
        (1/2:ℝ)*v^(-p.val)*g^p.val*z^p.val+C*d^p.val := by
  obtain ⟨C,hC,hY⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.exists_lower_cutoff_young_constant p p.val le_rfl
  refine ⟨C,hC,?_⟩
  intro v g z d hv hg hz hd
  have h := hY 1 (g/v) z d zero_le_one (div_nonneg hg hv.le) hz hd
  have he1 : (g/v)^(p.val-1) = v^(1-p.val)*g^(p.val-1) := by
    rw [Real.div_rpow hg hv.le,show 1-p.val = -(p.val-1) by ring,Real.rpow_neg hv.le]
    ring
  have he0 : (g/v)^p.val = v^(-p.val)*g^p.val := by
    rw [Real.div_rpow hg hv.le,Real.rpow_neg hv.le]
    ring
  simp only [mul_one,Real.one_rpow,sub_self,Real.rpow_zero,he1,he0] at h
  convert h using 1 <;> ring

/-- Uniform pointwise coercivity for the exact negative-power test gradient. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_negative_power_flux_lower_constant (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (A B : PParabolic.HilbertVec n) (v z : ℝ),
      0 < v → 0 ≤ z →
      (1/2:ℝ)*v^(-p.val)*‖A‖^p.val*z^p.val-C*‖B‖^p.val ≤
        inner ℝ (PParabolic.Equation.pFlux p A)
          ((z^p.val*((p.val-1)*v^(-p.val))) • A+
            (-v^(1-p.val)) • ((p.val*z^(p.val-1)) • B)) := by
  obtain ⟨C,hC,hY⟩ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_negative_power_cutoff_young_constant p
  refine ⟨C,hC,?_⟩
  intro n A B v z hv hz
  have hi : |inner ℝ (PParabolic.Equation.pFlux p A) B| ≤ ‖A‖^(p.val-1)*‖B‖ := by
    simpa only [PParabolic.Equation.Internal.norm_pFlux] using abs_real_inner_le_norm (PParabolic.Equation.pFlux p A) B
  have hcoeff : 0 ≤ v^(1-p.val)*(p.val*z^(p.val-1)) := by positivity
  have hcross := mul_le_mul_of_nonneg_left hi hcoeff
  have hy := hY v ‖A‖ z ‖B‖ hv (norm_nonneg _) hz (norm_nonneg _)
  have hneg := le_abs_self (inner ℝ (PParabolic.Equation.pFlux p A) B)
  have hcrosslow := mul_le_mul_of_nonneg_left hneg hcoeff
  have hself : inner ℝ (PParabolic.Equation.pFlux p A) A = ‖A‖^p.val := by
    rw [real_inner_comm,PParabolic.Equation.Internal.inner_self_pFlux]
  rw [inner_add_right,inner_smul_right,inner_smul_right,inner_smul_right,hself]
  have hbase : 0 ≤ v^(-p.val)*‖A‖^p.val*z^p.val := by positivity
  have hmargin := mul_nonneg (sub_nonneg.mpr hp.le) hbase
  nlinarith only [hy,hcross,hcrosslow,hmargin]

/-- At fixed positive rho, the separate weighted principal density is
integrable from the original Lp gradient; its finite bound is not assumed. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.integrable_negative_power_gradient {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} (p : PParabolic.Exponent)
    {v φ : α → ℝ} {G : α → E} {ρ : ℝ} (hρ : 0 < ρ)
    (hv : AEStronglyMeasurable v μ) (hG : MemLp G p.q μ)
    (hφ : AEStronglyMeasurable φ μ) (hvρ : ∀ᵐ y ∂μ, ρ ≤ v y)
    (hφ0 : ∀ᵐ y ∂μ, 0 ≤ φ y) (hφ1 : ∀ᵐ y ∂μ, φ y ≤ 1) :
    Integrable (fun y => v y^(-p.val)*‖G y‖^p.val*φ y^p.val) μ := by
  have hi : Integrable (fun y => ‖G y‖^p.val) μ := by
    simpa only [PParabolic.Exponent.q_toReal] using hG.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
  have hvm := (hv.aemeasurable.pow_const (-p.val)).aestronglyMeasurable
  have hpm := (hφ.aemeasurable.pow_const p.val).aestronglyMeasurable
  have hw : ∀ᵐ y ∂μ, ‖v y^(-p.val)*φ y^p.val‖ ≤ ρ^(-p.val) := by
    filter_upwards [hvρ,hφ0,hφ1] with y hy h0 h1
    have hv0 := hρ.le.trans hy
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hv0 _) (Real.rpow_nonneg h0 _))]
    calc
      _ ≤ ρ^(-p.val)*1 := mul_le_mul
        (Real.rpow_le_rpow_of_nonpos hρ hy (neg_nonpos.mpr p.pos.le))
        (Real.rpow_le_one h0 h1 p.pos.le) (Real.rpow_nonneg h0 _) (by positivity)
      _ = _ := mul_one _
  apply (hi.mul_bdd (hvm.mul hpm) hw).congr
  filter_upwards with y
  dsimp only [Pi.mul_apply]
  ring

/-- Genuine integrability of the complete physical flux, with its two
separate densities controlled before the uniform absorption step. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.integrable_negative_power_flux {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {n : ℕ} (p : PParabolic.Exponent)
    {v φ : α → ℝ} {G B : α → PParabolic.HilbertVec n} {ρ : ℝ} (hρ : 0 < ρ)
    (hv : AEStronglyMeasurable v μ) (hG : MemLp G p.q μ) (hB : MemLp B p.q μ)
    (hφ : AEStronglyMeasurable φ μ) (hvρ : ∀ᵐ y ∂μ, ρ ≤ v y)
    (hφ0 : ∀ᵐ y ∂μ, 0 ≤ φ y) (hφ1 : ∀ᵐ y ∂μ, φ y ≤ 1) :
    Integrable (fun y => inner ℝ (PParabolic.Equation.pFlux p (G y))
      ((φ y^p.val*((p.val-1)*v y^(-p.val))) • G y+
        (-v y^(1-p.val)) • ((p.val*φ y^(p.val-1)) • B y))) μ := by
  have hA := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.integrable_negative_power_gradient p hρ hv hG hφ hvρ hφ0 hφ1
  let w : α → ℝ := fun y => -v y^(1-p.val)*(p.val*φ y^(p.val-1))
  have hwm : AEStronglyMeasurable w μ :=
    ((hv.aemeasurable.pow_const (1-p.val)).aestronglyMeasurable.neg).mul
      ((hφ.aemeasurable.pow_const (p.val-1)).aestronglyMeasurable.const_mul p.val)
  have hwb : ∀ᵐ y ∂μ, ‖w y‖ ≤ ρ^(1-p.val)*p.val := by
    filter_upwards [hvρ,hφ0,hφ1] with y hy h0 h1
    have hv0 := hρ.le.trans hy
    change ‖-v y^(1-p.val)*(p.val*φ y^(p.val-1))‖ ≤ _
    rw [norm_mul,norm_neg,Real.norm_of_nonneg (Real.rpow_nonneg hv0 _),
      Real.norm_of_nonneg (mul_nonneg p.pos.le (Real.rpow_nonneg h0 _))]
    exact mul_le_mul
      (Real.rpow_le_rpow_of_nonpos hρ hy (sub_nonpos.mpr p.one_lt.le))
      ((mul_le_mul_of_nonneg_left (Real.rpow_le_one h0 h1 (sub_nonneg.mpr p.one_lt.le))
        p.pos.le).trans_eq (mul_one _))
      (mul_nonneg p.pos.le (Real.rpow_nonneg h0 _)) (by positivity)
  have hWB : MemLp (fun y => w y • B y) p.q μ := by
    apply hB.of_le_mul (hwm.smul hB.aestronglyMeasurable) (c := ρ^(1-p.val)*p.val)
    filter_upwards [hwb] with y hy
    change ‖w y • B y‖ ≤ _
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)
  apply ((hA.const_mul (p.val-1)).add (PParabolic.Equation.Internal.integrable_pFlux_inner p hG hWB)).congr
  filter_upwards with y
  dsimp only [Pi.add_apply]
  have hself : inner ℝ (PParabolic.Equation.pFlux p (G y)) (G y) = ‖G y‖^p.val := by
    rw [real_inner_comm,PParabolic.Equation.Internal.inner_self_pFlux]
  rw [inner_add_right,inner_smul_right,inner_smul_right,inner_smul_right,
    hself]
  dsimp only [w]
  rw [inner_smul_right]
  ring

/-- Spatial scalar rescaling retains the literal Euclidean gradient. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.smoothSpatialGradient_const_mul {n : ℕ} {φ : PParabolic.Space n → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (b : ℝ) (x : PParabolic.Space n) :
    PParabolic.FunctionSpaces.smoothSpatialGradient (fun x => b*φ x) x = b • PParabolic.FunctionSpaces.smoothSpatialGradient φ x := by
  apply PiLp.ext
  intro i
  change fderiv ℝ (fun x => b*φ x) x (PParabolic.FunctionSpaces.Internal.basisVec i) = b*fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i)
  rw [((hφ.differentiable (by norm_num) x).hasFDerivAt.const_mul b).fderiv]
  rfl

/-- Bounded nonnegative weights preserve real power-energy convergence under
strong Lp convergence. All finite integrals are established internally. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.tendsto_weighted_norm_rpow_integral {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} {q : ℝ≥0∞}
    (hq : 1 ≤ q) (hqt : q ≠ ⊤) {w : α → ℝ} {B : ℝ}
    (hw : AEStronglyMeasurable w μ) (hw0 : ∀ᵐ x ∂μ, 0 ≤ w x)
    (hwB : ∀ᵐ x ∂μ, w x ≤ B) {f : ℕ → α → E} {g : α → E}
    (hf : ∀ j, MemLp (f j) q μ) (hg : MemLp g q μ)
    (ht : Tendsto (fun j => eLpNorm (fun x => f j x-g x) q μ) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ x, w x*‖f j x‖^q.toReal ∂μ) atTop
      (𝓝 (∫ x, w x*‖g x‖^q.toReal ∂μ)) := by
  have hq0 : q ≠ 0 := ne_of_gt (zero_lt_one.trans_le hq)
  have hwb : ∀ᵐ x ∂μ, ‖w x‖ ≤ B := by
    filter_upwards [hw0,hwB] with x h0 hB
    simpa only [Real.norm_of_nonneg h0] using hB
  have hi (v : α → E) (hv : MemLp v q μ) :
      Integrable (fun x => w x*‖v x‖^q.toReal) μ :=
    (hv.integrable_norm_rpow hq0 hqt).bdd_mul hw hwb
  have hn (v : α → E) : ∀ᵐ x ∂μ, 0 ≤ w x*‖v x‖^q.toReal :=
    hw0.mono (fun _ hx => mul_nonneg hx (Real.rpow_nonneg (norm_nonneg _) _))
  have heq (v : α → E) (hv : MemLp v q μ) := ofReal_integral_eq_lintegral_ofReal (hi v hv) (hn v)
  have h := PParabolic.Regularity.Internal.LocalEnergy.Power.tendsto_weighted_norm_rpow_source hq hqt hw hw0 hwB hf hg ht
  simp_rw [← heq _ (hf _),← heq _ hg] at h
  have hreal := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp h
  dsimp only [Function.comp_def] at hreal
  simpa only [ENNReal.toReal_ofReal (integral_nonneg_of_ae (hn _))] using hreal

/-- Actual nonnegative smooth approximants of a compactly supported Sobolev
weight, retaining both its original scalar and physical-gradient Lp classes. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_nonneg_compact_sobolev_approximation {n : ℕ} (p : PParabolic.Exponent)
    {D K : Set (PParabolic.Space n)} (ho : IsOpen D) (z : PParabolic.Sobolev p ho)
    (hK : IsCompact K) (hKD : K ⊆ D)
    (hs : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, x ∉ K → z.val.fst x = 0)
    (hz0 : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ z.val.fst x) :
    ∃ φ : ℕ → PParabolic.Space n → ℝ,
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (φ j) ∧ HasCompactSupport (φ j) ∧
        tsupport (φ j) ⊆ D ∧ ∀ x, 0 ≤ φ j x) ∧
      Tendsto (fun j => eLpNorm (fun x => φ j x-z.val.fst x) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) atTop (𝓝 0) ∧
      Tendsto (fun j => eLpNorm (fun x => PParabolic.FunctionSpaces.smoothSpatialGradient (φ j) x-z.val.snd x)
        p.q (PParabolic.FunctionSpaces.spatialMeasure D)) atTop (𝓝 0) := by
  obtain ⟨v,hv,hg⟩ := PParabolic.Sobolev.mem_zeroTraceGraph_of_compact_ae_support p ho z hK hKD hs
  have hv0 : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ v.toFun x := by
    filter_upwards [hz0,hv] with x hx hvx
    rw [← hvx]
    exact hx
  obtain ⟨φ,hφ,hlim,hgrad⟩ := PParabolic.FunctionSpaces.Internal.BoundaryTrace.exists_nonneg_supportedSmooth_physical_approximation p ho v hv0
  refine ⟨φ,hφ,?_,?_⟩
  · apply hlim.congr
    intro j
    exact eLpNorm_congr_ae (EventuallyEq.rfl.sub hv.symm)
  · apply hgrad.congr
    intro j
    apply eLpNorm_congr_ae
    filter_upwards [hg] with x hx
    rw [hx]

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.negative_power_regularization_limit (u p : ℝ)
    (ρ : ℕ → ℝ) (hρ : Tendsto ρ atTop (𝓝 0)) :
    Tendsto (fun j => (ENNReal.ofReal (u+ρ j))^(2-p)) atTop
      (𝓝 ((ENNReal.ofReal u)^(2-p))) := by
  apply Filter.Tendsto.ennrpow_const
  exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (by simpa only [add_zero] using tendsto_const_nhds.add hρ)

/-- Monotone rho removal on the actual measure, including zero values of u.
This supplies only the limit passage; the tested energy estimate is separate. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.negative_power_regularization_lintegral {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (u w : α → ℝ) (p : ℝ) (hp : 2 < p)
    (hu : AEMeasurable u μ) (hw : AEMeasurable w μ) (hn : ∀ᵐ x ∂μ, 0 ≤ u x)
    (ρ : ℕ → ℝ) (hρpos : ∀ j, 0 < ρ j) (hρanti : Antitone ρ)
    (hρlim : Tendsto ρ atTop (𝓝 0)) :
    Tendsto (fun j => ∫⁻ x, ENNReal.ofReal ((u x+ρ j)^(2-p))*ENNReal.ofReal (w x) ∂μ)
      atTop (𝓝 (∫⁻ x, (ENNReal.ofReal (u x))^(2-p)*ENNReal.ofReal (w x) ∂μ)) := by
  have heq (j : ℕ) :
      (fun x => ENNReal.ofReal ((u x+ρ j)^(2-p))*ENNReal.ofReal (w x)) =ᵐ[μ]
      (fun x => (ENNReal.ofReal (u x+ρ j))^(2-p)*ENNReal.ofReal (w x)) := by
    filter_upwards [hn] with x hx
    rw [ENNReal.ofReal_rpow_of_pos (add_pos_of_nonneg_of_pos hx (hρpos j))]
  have hi (j : ℕ) := lintegral_congr_ae (heq j)
  simp_rw [hi]
  apply lintegral_tendsto_of_tendsto_of_monotone
  · intro j
    exact ((hu.add_const (ρ j)).ennreal_ofReal.pow_const (2-p)).mul hw.ennreal_ofReal
  · filter_upwards [hn] with x hx
    intro i j hij
    apply mul_le_mul_of_nonneg_right _ bot_le
    rw [ENNReal.ofReal_rpow_of_pos (add_pos_of_nonneg_of_pos hx (hρpos i)),
      ENNReal.ofReal_rpow_of_pos (add_pos_of_nonneg_of_pos hx (hρpos j))]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos
      (add_pos_of_nonneg_of_pos hx (hρpos j)) (by linarith only [hρanti hij]) (sub_neg.mpr hp).le)
  · exact ae_of_all _ (fun x =>
      (ENNReal.continuous_mul_const ENNReal.ofReal_ne_top).continuousAt.tendsto.comp
        (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.negative_power_regularization_limit (u x) p ρ hρlim))

/-- Scalar part of the separating function used in the persistence estimate. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.separator_profile_bounds (L u φ : ℝ) (hL : 0 < L)
    (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1) :
    0 ≤ φ*(1-min 1 (2*max (L-u) 0/L)) ∧
    φ*(1-min 1 (2*max (L-u) 0/L)) ≤ 1 := by
  have hz : 0 ≤ 2*max (L-u) 0/L := div_nonneg (by positivity) hL.le
  have hb : 0 ≤ 1-min 1 (2*max (L-u) 0/L) := sub_nonneg.mpr (min_le_left _ _)
  have ht : 1-min 1 (2*max (L-u) 0/L) ≤ 1 := by
    have hm := le_min (show (0:ℝ) ≤ 1 by norm_num) hz
    linarith only [hm]
  exact ⟨mul_nonneg hφ0 hb, (mul_le_mul hφ1 ht hb (by norm_num)).trans_eq (one_mul 1)⟩

/-- At the high level the separating profile is precisely its spatial cutoff. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.separator_profile_high (L u φ : ℝ) (hu : L ≤ u) :
    φ*(1-min 1 (2*max (L-u) 0/L)) = φ := by
  rw [max_eq_right (sub_nonpos.mpr hu)]
  simp only [mul_zero, zero_div, min_eq_right (show (0:ℝ) ≤ 1 by norm_num),
    sub_zero, mul_one]

/-- At the lower level the separating profile vanishes. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.separator_profile_low (L u φ : ℝ) (hL : 0 < L) (hu : u ≤ L/2) :
    φ*(1-min 1 (2*max (L-u) 0/L)) = 0 := by
  have hmax := le_max_left (L-u) 0
  have hratio : 1 ≤ 2*max (L-u) 0/L := (le_div_iff₀ hL).mpr (by linarith only [hu,hmax])
  rw [min_eq_left hratio, sub_self, mul_zero]

/-- The source's literal separating profile controls its initial negative
energy, including u=0, without a supplied lower-bound or energy estimate. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.separator_initial_negative_power_bound (p L u φ : ℝ) (hp : 2 < p)
    (hL : 0 < L) (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1) :
    (ENNReal.ofReal u)^(2-p)*
      ENNReal.ofReal ((φ*(1-min 1 (2*max (L-u) 0/L)))^p) ≤
        ENNReal.ofReal ((L/2)^(2-p)) := by
  by_cases hlo : u ≤ L/2
  · rw [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.separator_profile_low L u φ hL hlo,Real.zero_rpow (by linarith only [hp] : p ≠ 0),
      ENNReal.ofReal_zero,mul_zero]
    exact bot_le
  · have hLu : L/2 ≤ u := (lt_of_not_ge hlo).le
    have hL2 : 0 < L/2 := half_pos hL
    have hu : 0 < u := hL2.trans_le hLu
    have hψ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.separator_profile_bounds L u φ hL hφ0 hφ1
    have hψp : ENNReal.ofReal ((φ*(1-min 1 (2*max (L-u) 0/L)))^p) ≤ 1 :=
      ENNReal.ofReal_le_one.mpr (Real.rpow_le_one hψ.1 hψ.2 (by linarith only [hp]))
    rw [ENNReal.ofReal_rpow_of_pos hu]
    calc
      _ ≤ ENNReal.ofReal (u^(2-p))*1 := mul_le_mul_of_nonneg_left hψp bot_le
      _ = ENNReal.ofReal (u^(2-p)) := mul_one _
      _ ≤ _ := ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow_of_nonpos hL2 hLu (sub_nonpos.mpr hp.le))

/-- Integrated initial control for the literal source separator. No positive
state restriction is imposed on the zero-weight part of the domain. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.separator_initial_negative_power_lintegral_bound {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (u φ : α → ℝ) (p L : ℝ) (hp : 2 < p) (hL : 0 < L)
    (hφ0 : ∀ᵐ x ∂μ, 0 ≤ φ x) (hφ1 : ∀ᵐ x ∂μ, φ x ≤ 1) :
    (∫⁻ x, (ENNReal.ofReal (u x))^(2-p)*
      ENNReal.ofReal ((φ x*(1-min 1 (2*max (L-u x) 0/L)))^p) ∂μ) ≤
        ENNReal.ofReal ((L/2)^(2-p))*μ univ := by
  calc
    _ ≤ ∫⁻ _ : α, ENNReal.ofReal ((L/2)^(2-p)) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hφ0,hφ1] with x h0 h1
      exact PParabolic.Regularity.Internal.LocalEnergy.Degenerate.separator_initial_negative_power_bound p L (u x) (φ x) hp hL h0 h1
    _ = _ := lintegral_const _

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.negative_power_low_set_markov {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (u : α → ℝ) (hu : AEMeasurable u μ)
    (p a : ℝ) (hp : 2 < p) :
    (ENNReal.ofReal a)^(2-p)*μ {x | u x ≤ a} ≤
      ∫⁻ x, (ENNReal.ofReal (u x))^(2-p) ∂μ := by
  have hf : AEMeasurable (fun x => (ENNReal.ofReal (u x))^(2-p)) μ :=
    hu.ennreal_ofReal.pow_const (2-p)
  have hs : {x | u x ≤ a} ⊆ {x | (ENNReal.ofReal a)^(2-p) ≤
      (ENNReal.ofReal (u x))^(2-p)} := by
    intro x hx
    change (ENNReal.ofReal a)^(2-p) ≤ (ENNReal.ofReal (u x))^(2-p)
    simp only [show 2-p = -(p-2) by ring, ENNReal.rpow_neg]
    exact ENNReal.inv_le_inv.mpr
      (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hx) (sub_pos.mpr hp).le)
  exact (mul_le_mul_of_nonneg_left (measure_mono hs) bot_le).trans
    (mul_meas_ge_le_lintegral₀ hf ((ENNReal.ofReal a)^(2-p)))

/-- The Chebyshev threshold exponent is the source's reciprocal power. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.negative_power_chebyshev_threshold (D U p : ℝ) (hD : 0 < D)
    (hU : 0 < U) (hp : 2 < p) :
    ((2*D/U)^(-1/(p-2)))^(2-p) = 2*D/U := by
  rw [← Real.rpow_mul (by positivity : 0 ≤ 2*D/U)]
  have he : (-1/(p-2))*(2-p) = 1 := by
    calc
      _ = (p-2)/(p-2) := by ring
      _ = 1 := div_self (sub_pos.mpr hp).ne'
  rw [he, Real.rpow_one]

end Wiener.LocalEnergy.Degenerate

namespace Wiener.LocalEnergy.Degenerate

/-- The actual Raw supersolution gives the regularized negative-power
renormalized distribution on every compact interior cylinder. Time jumps are
allowed; no continuous path or derivative witness is a premise. -/
private theorem raw_negative_power_distribution {n : ℕ} {p : PParabolic.Exponent}
    (hp : 2 < p.val) {U : Set (PParabolic.Space n × ℝ)}
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.IsWeakSupersolutionWith p U u G)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hcD : IsCompact (closure D))
    (a b : ℝ) (hab : a < b) (hQ : closure D ×ˢ Icc a b ⊆ U)
    (M : ℝ) (hbound : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b, 0 ≤ u y ∧ u y ≤ M)
    (ρ : ℝ) (hρ : 0 < ρ)
    (q : PParabolic.Space n × ℝ → ℝ) (hq : ContDiff ℝ 1 q)
    (hcq : HasCompactSupport q) (hsq : tsupport q ⊆ PParabolic.spaceTimeCylinder D a b)
    (hq0 : ∀ y, 0 ≤ q y) :
    let f := fun y => -((u y+ρ)^(2-p.val)/(p.val-2))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q y +
      (p.val-1)*q y*(u y+ρ)^(-p.val)*‖G y‖^p.val -
      (u y+ρ)^(1-p.val)*inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient q y)
    Integrable f (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
      (∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ≤ 0 := by
  have H := hu.neg_local_subsolution D hD hcD a b hab hQ
  have hr : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b, -u y ∈ Icc (-M) 0 :=
    hbound.mono fun _ hy => ⟨neg_le_neg hy.2,neg_nonpos.mpr hy.1⟩
  obtain ⟨J,N,A,hJ,hN,_hmono,hconv,_hA0,hA,hpos,hagree⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_reflected_negative_power_extension p.val ρ hp hρ
  obtain ⟨hi,hineq⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.source_convex_renormalized_distribution_cylinder
    hD hab H hr q hq hcq hsq hq0 J N hJ hconv hN hA (fun r _ => (hpos r).le)
  have heq : PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.renormalizedIntegrand p J N
      (fun y => -u y) (fun y => -G y) q =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b]
      fun y => -((u y+ρ)^(2-p.val)/(p.val-2))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q y +
        (p.val-1)*q y*(u y+ρ)^(-p.val)*‖G y‖^p.val -
        (u y+ρ)^(1-p.val)*inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient q y) := by
    filter_upwards [hbound] with y hy
    obtain ⟨hJy,hNy,hNdy⟩ := hagree (-u y) (neg_nonpos.mpr hy.1)
    have hself : inner ℝ (PParabolic.Equation.pFlux p (G y)) (G y) = ‖G y‖^p.val :=
      (real_inner_comm _ _).trans (PParabolic.Equation.Internal.inner_self_pFlux p (G y))
    simp only [sub_neg_eq_add,add_comm ρ (u y)] at hJy hNy hNdy
    simp only [PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.renormalizedIntegrand,
      PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient,hJy,hNy,hNdy,
      PParabolic.Equation.Internal.Evolution.pFlux_neg,inner_neg_left,inner_add_right,
      inner_smul_right,inner_neg_right,hself]
    ring
  refine ⟨hi.congr heq,?_⟩
  rw [← integral_congr_ae heq]
  exact hineq

/-- Raw local spatial energy constructs the actual regularized negative-power
Dirichlet test and its Bochner membership on every compact interior window.
No continuous time path or full-energy derivative witness is required. -/
private theorem raw_negative_power_dirichlet_tests {n : ℕ} (hn : 2 ≤ n) {p : PParabolic.Exponent}
    (hp : 2 < p.val) {U : Set (PParabolic.Space n × ℝ)}
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.IsWeakSupersolutionWith p U u G)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hcD : IsCompact (closure D))
    (a b : ℝ) (hab : a < b) (hQ : closure D ×ˢ Icc a b ⊆ U)
    (hnon : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b, 0 ≤ u y)
    (ρ : ℝ) (hρ : 0 < ρ) (φ : PParabolic.Space n → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcφ : HasCompactSupport φ)
    (hsφ : tsupport φ ⊆ D) :
    ∃ w : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.DirichletSpace hn p hD
        (hcD.isBounded.subset subset_closure),
      MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        (w t).scalarLp x = (u (x,t.val)+ρ)^(1-p.val)*(φ x)^p.val ∧
        (w t).gradientLp x =
          ((1-p.val)*(u (x,t.val)+ρ)^(-p.val)*(φ x)^p.val) • G (x,t.val) +
          (p.val*(u (x,t.val)+ρ)^(1-p.val)*(φ x)^(p.val-1)) •
            PParabolic.FunctionSpaces.smoothSpatialGradient φ x := by
  let hb : Bornology.IsBounded D := hcD.isBounded.subset subset_closure
  have hE := hu.1.2.2 D hD hcD a b hab hQ
  obtain ⟨z0,hz0,hshare0⟩ := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.exists_profile (h := hE) hD hb)
  let z : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p hD := fun t => z0 t.val
  have hz : MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.memLp_on_time hz0
  have hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      ((z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => u (x,t.val)) ∧
      ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => G (x,t.val)) :=
    (ae_restrict_iff_subtype measurableSet_Ioo).mp hshare0
  have hnonT : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ u (x,t.val) :=
    (ae_restrict_iff_subtype measurableSet_Ioo).mp (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hnon)
  obtain ⟨J,N,A,_hJ,hN,_hmono,_hconv,_hA0,hA,_hneg,hagree⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_negative_power_convex_extension p.val ρ hp hρ
  let F : ℝ → ℝ := fun r => -N r
  have hF : ContDiff ℝ 1 F := hN.neg
  have hFd (r : ℝ) : deriv F r = -deriv N r :=
    ((hN.differentiable (by norm_num) r).hasDerivAt.neg).deriv
  have hFA : ∀ r, |deriv F r| ≤ A := by
    intro r
    rw [hFd,abs_neg]
    exact hA r
  have hFval (r : ℝ) (hr : 0 ≤ r) : F r = (r+ρ)^(1-p.val) := by
    dsimp only [F]
    rw [(hagree r hr).2.1,neg_neg]
  have hFder (r : ℝ) (hr : 0 ≤ r) : deriv F r = (1-p.val)*(r+ρ)^(-p.val) := by
    rw [hFd,(hagree r hr).2.2]
    ring
  let q := PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoff p φ
  have hq : ContDiff ℝ 1 q := PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.contDiff_powerCutoff p hφ
  have hcq : HasCompactSupport q := PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.hasCompactSupport_powerCutoff p hcφ
  have hsq : tsupport q ⊆ D := (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.tsupport_powerCutoff_subset p φ).trans hsφ
  let w := fun t => PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.test hn hb q hq hcq hsq F hF hFA (z t)
  have hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.memLp_test hn hb q hq hcq hsq F hF hFA hz
  refine ⟨w,hw,?_⟩
  filter_upwards [hshare,hnonT] with t ht hnt
  filter_upwards [PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.test_value_ae hn hb q hq hcq hsq F hF hFA (z t),
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.test_gradient_ae hn hb q hq hcq hsq F hF hFA (z t),
    ht.1,ht.2,hnt] with x hxv hxg hv hg hnux
  constructor
  · rw [hxv,hv,hFval _ hnux]
    change φ x^p.val*(u (x,t.val)+ρ)^(1-p.val) = _
    ring
  · rw [hxg,hv,hg,hFval _ hnux,hFder _ hnux,
      PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.gradient_powerCutoff p hφ,smul_smul]
    change ((φ x^p.val)*((1-p.val)*(u (x,t.val)+ρ)^(-p.val))) • G (x,t.val) +
      ((u (x,t.val)+ρ)^(1-p.val)*(p.val*φ x^(p.val-1))) • PParabolic.FunctionSpaces.smoothSpatialGradient φ x = _
    congr 1 <;> congr 1 <;> ring

/-- The general Raw carrier gives the negative-power tested-energy
distribution, retaining its favorable gradient term. The constant is uniform
in rho, the solution bound, the cutoff and the cylinder. -/
private theorem exists_raw_smooth_negative_power_distribution_constant
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (U : Set (PParabolic.Space n × ℝ))
      (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p U u G →
      ∀ (D : Set (PParabolic.Space n)) (_hD : IsOpen D), IsCompact (closure D) →
      ∀ a b : ℝ, a < b → closure D ×ˢ Icc a b ⊆ U →
      ∀ M : ℝ, (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b, 0 ≤ u y ∧ u y ≤ M) →
      ∀ ρ : ℝ, 0 < ρ → ∀ φ : PParabolic.Space n → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ D →
      (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) →
      ∀ θ : ℝ → ℝ, ContDiff ℝ 1 θ → HasCompactSupport θ →
      tsupport θ ⊆ Ioo a b → (∀ t, 0 ≤ θ t ∧ θ t ≤ 1) →
      let P := fun y : PParabolic.Space n × ℝ =>
        ((u y+ρ)^(2-p.val)/(p.val-2))*φ y.1^p.val*deriv θ y.2
      let A := fun y : PParabolic.Space n × ℝ =>
        (u y+ρ)^(-p.val)*‖G y‖^p.val*φ y.1^p.val*θ y.2
      let S := fun y : PParabolic.Space n × ℝ => ‖PParabolic.FunctionSpaces.smoothSpatialGradient φ y.1‖^p.val*θ y.2
      Integrable P (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
      Integrable A (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
      Integrable S (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
      (1/2:ℝ)*(∫ y, A y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ≤
        (∫ y, P y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)+
          C*(∫ y, S y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := by
  obtain ⟨C,hC,hY⟩ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_negative_power_flux_lower_constant p hp
  refine ⟨C,hC,?_⟩
  intro n U u G hu D hD hcD a b hab hQ M hbound ρ hρ φ hφ hcφ hsφ hφ01 θ hθ hcθ hsθ hθ01
  dsimp only
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b
  let hb : Bornology.IsBounded D := hcD.isBounded.subset subset_closure
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo a b))))
  have hE := hu.1.2.2 D hD hcD a b hab hQ
  let q := PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoff p φ
  have hq : ContDiff ℝ 1 q := PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.contDiff_powerCutoff p hφ
  have hcq : HasCompactSupport q := PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.hasCompactSupport_powerCutoff p hcφ
  have hsq : tsupport q ⊆ D := (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.tsupport_powerCutoff_subset p φ).trans hsφ
  have hjoint : ContDiff ℝ 1 (PParabolic.Equation.Internal.LocalEnergy.Weak.tensorTest q θ) :=
    (hq.comp contDiff_fst).mul (hθ.comp contDiff_snd)
  have hsjoint : tsupport (PParabolic.Equation.Internal.LocalEnergy.Weak.tensorTest q θ) ⊆ PParabolic.spaceTimeCylinder D a b :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.tsupport_tensorTest_subset q θ).trans (Set.prod_mono hsq hsθ)
  obtain ⟨hi,hsgn⟩ := raw_negative_power_distribution hp hu D hD hcD a b hab hQ M hbound
    ρ hρ (PParabolic.Equation.Internal.LocalEnergy.Weak.tensorTest q θ) hjoint (PParabolic.Equation.Internal.LocalEnergy.Weak.hasCompactSupport_tensorTest hcq hcθ)
    hsjoint (fun y => mul_nonneg (Real.rpow_nonneg (hφ01 y.1).1 _) (hθ01 y.2).1)
  let P := fun y : PParabolic.Space n × ℝ =>
    ((u y+ρ)^(2-p.val)/(p.val-2))*φ y.1^p.val*deriv θ y.2
  let A := fun y : PParabolic.Space n × ℝ => (u y+ρ)^(-p.val)*‖G y‖^p.val*φ y.1^p.val
  let S := fun y : PParabolic.Space n × ℝ => ‖PParabolic.FunctionSpaces.smoothSpatialGradient φ y.1‖^p.val
  let B := fun y : PParabolic.Space n × ℝ => inner ℝ (PParabolic.Equation.pFlux p (G y))
    ((φ y.1^p.val*((p.val-1)*(u y+ρ)^(-p.val))) • G y +
      (-(u y+ρ)^(1-p.val)) •
        ((p.val*φ y.1^(p.val-1)) • PParabolic.FunctionSpaces.smoothSpatialGradient φ y.1))
  have hφm : AEStronglyMeasurable (fun y : PParabolic.Space n × ℝ => φ y.1) μ :=
    (hφ.continuous.comp continuous_fst).aestronglyMeasurable
  have hvρ : ∀ᵐ y ∂μ, ρ ≤ u y+ρ := hbound.mono fun _ hy => le_add_of_nonneg_left hy.1
  have hφ0 : ∀ᵐ y : PParabolic.Space n × ℝ ∂μ, 0 ≤ φ y.1 := ae_of_all _ fun y => (hφ01 y.1).1
  have hφ1 : ∀ᵐ y : PParabolic.Space n × ℝ ∂μ, φ y.1 ≤ 1 := ae_of_all _ fun y => (hφ01 y.1).2
  have hAi : Integrable A μ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.integrable_negative_power_gradient p hρ
    (hE.value_memLp.aestronglyMeasurable.add_const ρ) hE.gradient_memLp hφm hvρ hφ0 hφ1
  have hgrad : MemLp (fun y : PParabolic.Space n × ℝ => PParabolic.FunctionSpaces.smoothSpatialGradient φ y.1) p.q μ := by
    obtain ⟨L,hL⟩ := (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient (hφ.of_le (by norm_num))).norm.bddAbove_range_of_hasCompactSupport
      (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.hasCompactSupport_spatialGradient hcφ).norm
    exact MemLp.of_bound
      ((PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient (hφ.of_le (by norm_num))).comp continuous_fst).aestronglyMeasurable
      L (ae_of_all _ fun y => hL (mem_range_self y.1))
  have hSi : Integrable S μ := by
    simpa only [PParabolic.Exponent.q_toReal] using hgrad.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
  have hBi : Integrable B μ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.integrable_negative_power_flux p hρ
    (hE.value_memLp.aestronglyMeasurable.add_const ρ) hE.gradient_memLp hgrad hφm hvρ hφ0 hφ1
  have hθm : AEStronglyMeasurable (fun y : PParabolic.Space n × ℝ => θ y.2) μ :=
    (hθ.continuous.comp continuous_snd).aestronglyMeasurable
  have hθB : ∀ᵐ y : PParabolic.Space n × ℝ ∂μ, ‖θ y.2‖ ≤ 1 :=
    ae_of_all _ fun y => (Real.norm_of_nonneg (hθ01 y.2).1).trans_le (hθ01 y.2).2
  have hAt : Integrable (fun y => A y*θ y.2) μ := hAi.mul_bdd hθm hθB
  have hSt : Integrable (fun y => S y*θ y.2) μ := hSi.mul_bdd hθm hθB
  have hBt : Integrable (fun y => B y*θ y.2) μ := hBi.mul_bdd hθm hθB
  have heq : (fun y => -((u y+ρ)^(2-p.val)/(p.val-2))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (PParabolic.Equation.Internal.LocalEnergy.Weak.tensorTest q θ) y +
      (p.val-1)*PParabolic.Equation.Internal.LocalEnergy.Weak.tensorTest q θ y*(u y+ρ)^(-p.val)*‖G y‖^p.val -
      (u y+ρ)^(1-p.val)*inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (PParabolic.Equation.Internal.LocalEnergy.Weak.tensorTest q θ) y)) =
      fun y => -P y+B y*θ y.2 := by
    funext y
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.testTimeDerivative_tensorTest hq hθ,
      PParabolic.Equation.Internal.LocalEnergy.Weak.testSpatialGradient_tensorTest hq hθ,PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.gradient_powerCutoff p hφ]
    have hself : inner ℝ (PParabolic.Equation.pFlux p (G y)) (G y) = ‖G y‖^p.val :=
      (real_inner_comm _ _).trans (PParabolic.Equation.Internal.inner_self_pFlux p (G y))
    simp only [B,P,q,PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoff,PParabolic.Equation.Internal.LocalEnergy.Weak.tensorTest,inner_add_right,
      inner_smul_right,hself]
    ring
  rw [heq] at hi hsgn
  have hPi : Integrable P μ := by
    convert (hi.sub hBt).neg using 1
    funext y
    dsimp only [Pi.neg_apply,Pi.sub_apply]
    ring
  have hsign : (∫ y, B y*θ y.2 ∂μ) ≤ ∫ y, P y ∂μ := by
    change (∫ y, -P y+B y*θ y.2 ∂μ) ≤ 0 at hsgn
    have hnegPi : Integrable (fun y => -P y) μ := hPi.neg
    rw [integral_add hnegPi hBt,integral_neg] at hsgn
    linarith only [hsgn]
  have hpoint : ∀ᵐ y ∂μ, (1/2:ℝ)*(A y*θ y.2)-C*(S y*θ y.2) ≤ B y*θ y.2 := by
    filter_upwards [hbound] with y hy
    have hh := mul_le_mul_of_nonneg_right
      (hY n (G y) (PParabolic.FunctionSpaces.smoothSpatialGradient φ y.1) (u y+ρ) (φ y.1)
        (add_pos_of_nonneg_of_pos hy.1 hρ) (hφ01 y.1).1) (hθ01 y.2).1
    dsimp only [A,B,S]
    nlinarith only [hh]
  have hint := integral_mono_ae ((hAt.const_mul (1/2)).sub (hSt.const_mul C)) hBt hpoint
  dsimp only [Pi.sub_apply] at hint
  rw [integral_sub (hAt.const_mul (1/2)) (hSt.const_mul C),integral_const_mul,integral_const_mul] at hint
  refine ⟨hPi,hAt,hSt,?_⟩
  linarith only [hint,hsign]

/-- A bounded scalar extension of the regularized negative endpoint energy
is globally Lipschitz, with the literal source formula on nonnegative states. -/
private theorem regularized_negative_energy_lipschitz (p ρ : ℝ) (hp : 2 < p) (hρ : 0 < ρ) :
    LipschitzWith (Real.toNNReal ((p-2)*ρ^(1-p)))
      (fun r : ℝ => (max r 0+ρ)^(2-p)) := by
  let K := Real.toNNReal ((p-2)*ρ^(1-p))
  have hK0 : 0 ≤ (p-2)*ρ^(1-p) := by positivity
  have hK : (K : ℝ) = (p-2)*ρ^(1-p) := Real.coe_toNNReal _ hK0
  have hd (x : ℝ) (hx : x ∈ Ici ρ) :
      HasDerivAt (fun v : ℝ => v^(2-p)) ((2-p)*x^(1-p)) x := by
    simpa only [id_eq,show 2-p-1 = 1-p by ring,one_mul] using
      (hasDerivAt_id x).rpow_const (p := 2-p) (Or.inl (hρ.trans_le hx).ne')
  have hl : LipschitzOnWith K (fun v : ℝ => v^(2-p)) (Ici ρ) := by
    apply (convex_Ici ρ).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun x hx => (hd x hx).hasDerivWithinAt)
    intro x hx
    change ‖(2-p)*x^(1-p)‖ ≤ (K : ℝ)
    rw [hK,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonpos (by linarith only [hp] : 2-p ≤ 0),
      abs_of_nonneg (Real.rpow_nonneg (hρ.le.trans hx) _)]
    have hpow := Real.rpow_le_rpow_of_nonpos hρ hx (by linarith only [hp] : 1-p ≤ 0)
    nlinarith only [hpow,mul_le_mul_of_nonneg_left hpow (sub_nonneg.mpr hp.le)]
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hx : max x 0+ρ ∈ Ici ρ := by
    change ρ ≤ max x 0+ρ
    exact le_add_of_nonneg_left (le_max_right x 0)
  have hy : max y 0+ρ ∈ Ici ρ := by
    change ρ ≤ max y 0+ρ
    exact le_add_of_nonneg_left (le_max_right y 0)
  have hm : dist (max x 0+ρ) (max y 0+ρ) ≤ dist x y := by
    rw [Real.dist_eq,Real.dist_eq,
      show max x 0+ρ-(max y 0+ρ) = max x 0-max y 0 by ring]
    exact abs_sup_sub_sup_le_abs x y 0
  exact (hl.dist_le_mul _ hx _ hy).trans (mul_le_mul_of_nonneg_left hm K.coe_nonneg)

/-- Weighted bounded Lipschitz scalar energies have quantitative L2
continuity on finite measure spaces. -/
private theorem bounded_lipschitz_integral_l2_bound {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (c : ℝ → ℝ) (K : ℝ≥0)
    (hc : LipschitzWith K c) (B : ℝ) (hB : ∀ r, ‖c r‖ ≤ B)
    (f g w : α → ℝ) (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) (hw : AEStronglyMeasurable w μ)
    (hw01 : ∀ᵐ x ∂μ, 0 ≤ w x ∧ w x ≤ 1) :
    ENNReal.ofReal |(∫ x, c (f x)*w x ∂μ)-(∫ x, c (g x)*w x ∂μ)| ≤
      ENNReal.ofReal (K : ℝ)*(μ univ)^((1:ℝ)/2)*eLpNorm (fun x => f x-g x) 2 μ := by
  have hi (v : α → ℝ) (hv : AEStronglyMeasurable v μ) : Integrable (fun x => c (v x)*w x) μ := by
    apply (integrable_const B).mono' ((hc.continuous.comp_aestronglyMeasurable hv).mul hw)
    filter_upwards [hw01] with x hx
    change ‖c (v x)*w x‖ ≤ B
    rw [norm_mul,Real.norm_of_nonneg hx.1]
    exact (mul_le_of_le_one_right (norm_nonneg _) hx.2).trans (hB _)
  have hd : ∀ᵐ x ∂μ, ‖c (f x)*w x-c (g x)*w x‖ₑ ≤ ENNReal.ofReal (K : ℝ)*‖f x-g x‖ₑ := by
    filter_upwards [hw01] with x hx
    rw [← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul K.coe_nonneg]
    apply ENNReal.ofReal_le_ofReal
    rw [← sub_mul,norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg hx.1]
    have hh := hc.dist_le_mul (f x) (g x)
    rw [Real.dist_eq,Real.dist_eq] at hh
    exact (mul_le_of_le_one_right (abs_nonneg _) hx.2).trans hh
  have hcomp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (1:ℝ≥0∞) ≤ 2) (hf.sub hg)
  have hpowers : (1:ℝ)/ENNReal.toReal 1-1/ENNReal.toReal 2 = (1:ℝ)/2 := by norm_num
  rw [hpowers] at hcomp
  change eLpNorm (fun x => f x-g x) 1 μ ≤
    eLpNorm (fun x => f x-g x) 2 μ*(μ univ)^((1:ℝ)/2) at hcomp
  rw [← integral_sub (hi f hf) (hi g hg),← Real.norm_eq_abs,ofReal_norm]
  calc
    _ ≤ ∫⁻ x, ‖c (f x)*w x-c (g x)*w x‖ₑ ∂μ := enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ x, ENNReal.ofReal (K : ℝ)*‖f x-g x‖ₑ ∂μ := lintegral_mono_ae hd
    _ = ENNReal.ofReal (K : ℝ)*eLpNorm (fun x => f x-g x) 1 μ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact congrArg (ENNReal.ofReal (K : ℝ) * ·) (eLpNorm_one_eq_lintegral_eNorm (hf.sub hg)).symm
    _ ≤ ENNReal.ofReal (K : ℝ)*(eLpNorm (fun x => f x-g x) 2 μ*(μ univ)^((1:ℝ)/2)) :=
      mul_le_mul' le_rfl hcomp
    _ = _ := by ac_rfl

/-- Strong one-sided L2 Lebesgue traces control every bounded Lipschitz
weighted scalar energy. -/
private theorem bounded_lipschitz_averaged_trace {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (c : ℝ → ℝ) (K : ℝ≥0)
    (hc : LipschitzWith K c) (B : ℝ) (hB : ∀ r, ‖c r‖ ≤ B)
    (f : α × ℝ → ℝ) (g w : α → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hg : AEStronglyMeasurable g μ) (hw : AEStronglyMeasurable w μ)
    (hw01 : ∀ᵐ x ∂μ, 0 ≤ w x ∧ w x ≤ 1)
    (hf : ∀ᵐ a ∂volume.restrict (Ioo 0 δ), AEStronglyMeasurable (fun x => f (x,a)) μ)
    (htrace : Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹*
      ∫⁻ a in Ioo 0 h, eLpNorm (fun x => f (x,a)-g x) 2 μ) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹*
      ∫⁻ a in Ioo 0 h, ENNReal.ofReal |(∫ x, c (f (x,a))*w x ∂μ)-
        (∫ x, c (g x)*w x ∂μ)|) (𝓝[>] 0) (𝓝 0) := by
  let C := ENNReal.ofReal (K : ℝ)*(μ univ)^((1:ℝ)/2)
  have hC : C ≠ (∞ : ℝ≥0∞) := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num : (0:ℝ) ≤ (1:ℝ)/2) (measure_ne_top _ _))
  have hlim := ENNReal.Tendsto.const_mul (a := C) htrace (Or.inr hC)
  simp only [mul_zero] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => bot_le)
  have hsmall : ∀ᶠ h : ℝ in 𝓝[>] 0, h < δ :=
    (eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds
  filter_upwards [hsmall] with h hh
  have hfm : ∀ᵐ a ∂volume.restrict (Ioo 0 h), AEStronglyMeasurable (fun x => f (x,a)) μ :=
    hf.filter_mono (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo le_rfl hh.le) le_rfl))
  have hb : (∫⁻ a in Ioo 0 h, ENNReal.ofReal |(∫ x, c (f (x,a))*w x ∂μ)-
      (∫ x, c (g x)*w x ∂μ)|) ≤ ∫⁻ a in Ioo 0 h, C*eLpNorm (fun x => f (x,a)-g x) 2 μ := by
    apply lintegral_mono_ae
    filter_upwards [hfm] with a ha
    exact bounded_lipschitz_integral_l2_bound μ c K hc B hB (fun x => f (x,a)) g w ha hg hw hw01
  calc
    _ ≤ ENNReal.ofReal h⁻¹*(∫⁻ a in Ioo 0 h, C*eLpNorm (fun x => f (x,a)-g x) 2 μ) :=
      mul_le_mul' le_rfl hb
    _ = C*(ENNReal.ofReal h⁻¹*(∫⁻ a in Ioo 0 h, eLpNorm (fun x => f (x,a)-g x) 2 μ)) := by
      rw [lintegral_const_mul' _ _ hC]
      ac_rfl

/-- A right strong L2 source slice controls bounded Lipschitz weighted
energies on the original interval. -/
private theorem bounded_lipschitz_right_trace {n : ℕ} (D : Set (PParabolic.Space n))
    (hDf : volume D ≠ (∞ : ℝ≥0∞)) {s t : ℝ} (hst : s < t)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hu : AEStronglyMeasurable u (volume.restrict (D ×ˢ Ioo s t)))
    (hs : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice D u s 1) (w : PParabolic.Space n → ℝ)
    (hw : AEStronglyMeasurable w (volume.restrict D))
    (hw01 : ∀ᵐ x ∂volume.restrict D, 0 ≤ w x ∧ w x ≤ 1)
    (c : ℝ → ℝ) (K : ℝ≥0) (hc : LipschitzWith K c) (B : ℝ) (hB : ∀ r, ‖c r‖ ≤ B) :
    Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹*
      ∫⁻ a in Ioo 0 h, ENNReal.ofReal |(∫ x in D, c (u (x,s+a))*w x)-
        (∫ x in D, c (u (x,s))*w x)|) (𝓝[>] 0) (𝓝 0) := by
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hDf
  have hp : AEStronglyMeasurable u ((volume.restrict D).prod (volume.restrict (Ioo s t))) := by
    simpa only [Measure.prod_restrict,← Measure.volume_eq_prod] using hu
  have hmaps : MapsTo (fun a : ℝ => s+a) (Ioo 0 (t-s)) (Ioo s t) := by
    intro a ha
    constructor <;> linarith only [ha.1,ha.2]
  have hmp := (measurePreserving_add_left (volume : Measure ℝ) s).quasiMeasurePreserving.restrict hmaps
  apply bounded_lipschitz_averaged_trace (volume.restrict D) c K hc B hB
    (fun z => u (z.1,s+z.2)) (fun x => u (x,s)) w (sub_pos.mpr hst)
    hs.1.aestronglyMeasurable hw hw01 (hmp.ae hp.prodMk_right)
  simpa only [one_mul] using hs.2

/-- The left source slice gives the corresponding terminal energy trace. -/
private theorem bounded_lipschitz_left_trace {n : ℕ} (D : Set (PParabolic.Space n))
    (hDf : volume D ≠ (∞ : ℝ≥0∞)) {s t : ℝ} (hst : s < t)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hu : AEStronglyMeasurable u (volume.restrict (D ×ˢ Ioo s t)))
    (ht : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice D u t (-1)) (w : PParabolic.Space n → ℝ)
    (hw : AEStronglyMeasurable w (volume.restrict D))
    (hw01 : ∀ᵐ x ∂volume.restrict D, 0 ≤ w x ∧ w x ≤ 1)
    (c : ℝ → ℝ) (K : ℝ≥0) (hc : LipschitzWith K c) (B : ℝ) (hB : ∀ r, ‖c r‖ ≤ B) :
    Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹*
      ∫⁻ a in Ioo 0 h, ENNReal.ofReal |(∫ x in D, c (u (x,t-a))*w x)-
        (∫ x in D, c (u (x,t))*w x)|) (𝓝[>] 0) (𝓝 0) := by
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hDf
  have hp : AEStronglyMeasurable u ((volume.restrict D).prod (volume.restrict (Ioo s t))) := by
    simpa only [Measure.prod_restrict,← Measure.volume_eq_prod] using hu
  have hmaps : MapsTo (fun a : ℝ => t-a) (Ioo 0 (t-s)) (Ioo s t) := by
    intro a ha
    constructor <;> linarith only [ha.1,ha.2]
  have hmp := (Measure.measurePreserving_sub_left (volume : Measure ℝ) t).quasiMeasurePreserving.restrict hmaps
  apply bounded_lipschitz_averaged_trace (volume.restrict D) c K hc B hB
    (fun z => u (z.1,t-z.2)) (fun x => u (x,t)) w (sub_pos.mpr hst)
    ht.1.aestronglyMeasurable hw hw01 (hmp.ae hp.prodMk_right)
  simpa only [neg_one_mul,sub_eq_add_neg] using ht.2

/-- Negative moments propagate between the prescribed Raw Lebesgue
endpoints. This is the original nonlinear PDE estimate, without an added
continuous energy-path hypothesis. -/
private theorem exists_raw_smooth_negative_power_endpoint_constant
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (U : Set (PParabolic.Space n × ℝ))
      (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p U u G →
      ∀ (D : Set (PParabolic.Space n)) (_hD : IsOpen D), IsCompact (closure D) →
      ∀ s t : ℝ, s < t → closure D ×ˢ Icc s t ⊆ U →
      ∀ M : ℝ, (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t, 0 ≤ u y ∧ u y ≤ M) →
      ∀ ρ : ℝ, 0 < ρ → ∀ φ : PParabolic.Space n → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ D →
      (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) →
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice D u s 1 → PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice D u t (-1) →
      (∫ x in D, (u (x,t)+ρ)^(2-p.val)*φ x^p.val) ≤
        (∫ x in D, (u (x,s)+ρ)^(2-p.val)*φ x^p.val)+
          C*(t-s)*(∫ x in D, ‖PParabolic.FunctionSpaces.smoothSpatialGradient φ x‖^p.val) := by
  obtain ⟨C,hC,hdistribution⟩ := exists_raw_smooth_negative_power_distribution_constant p hp
  have hp2 : 0 < p.val-2 := sub_pos.mpr hp
  refine ⟨(p.val-2)*C,mul_pos hp2 hC,?_⟩
  intro n U u G hu D hD hcD s t hst hQ M hbound ρ hρ φ hφ hcφ hsφ hφ01 hs ht
  let hb : Bornology.IsBounded D := hcD.isBounded.subset subset_closure
  have hDf : volume D ≠ (∞ : ℝ≥0∞) := hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hDf
  let : IsFiniteMeasure (volume.restrict (Ioo s t)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t
  let : IsFiniteMeasure μ := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo s t))))
  have hE := hu.1.2.2 D hD hcD s t hst hQ
  let c : ℝ → ℝ := fun r => (max r 0+ρ)^(2-p.val)
  let K := Real.toNNReal ((p.val-2)*ρ^(1-p.val))
  have hc : LipschitzWith K c := regularized_negative_energy_lipschitz p.val ρ hp hρ
  have hc0 (r : ℝ) : 0 ≤ c r := Real.rpow_nonneg (by positivity) _
  have hcB (r : ℝ) : ‖c r‖ ≤ ρ^(2-p.val) := by
    rw [Real.norm_of_nonneg (hc0 r)]
    apply Real.rpow_le_rpow_of_nonpos hρ
    · exact le_add_of_nonneg_left (le_max_right _ _)
    · linarith only [hp]
  let w : PParabolic.Space n → ℝ := fun x => φ x^p.val
  have hw : AEStronglyMeasurable w (volume.restrict D) :=
    (hφ.continuous.aemeasurable.pow_const p.val).aestronglyMeasurable
  have hw01 : ∀ᵐ x ∂volume.restrict D, 0 ≤ w x ∧ w x ≤ 1 := ae_of_all _ fun x =>
    ⟨Real.rpow_nonneg (hφ01 x).1 _,Real.rpow_le_one (hφ01 x).1 (hφ01 x).2 p.pos.le⟩
  have hwm : AEStronglyMeasurable (fun y : PParabolic.Space n × ℝ => w y.1) μ :=
    ((hφ.continuous.comp continuous_fst).aemeasurable.pow_const p.val).aestronglyMeasurable
  have hJ : Integrable (fun y : PParabolic.Space n × ℝ => c (u y)*w y.1) μ := by
    apply (integrable_const (ρ^(2-p.val))).mono'
      ((hc.continuous.comp_aestronglyMeasurable hE.value_memLp.aestronglyMeasurable).mul hwm)
    filter_upwards with y
    change ‖c (u y)*w y.1‖ ≤ _
    rw [norm_mul,Real.norm_of_nonneg (Real.rpow_nonneg (hφ01 y.1).1 _)]
    exact (mul_le_of_le_one_right (norm_nonneg _) (Real.rpow_le_one
      (hφ01 y.1).1 (hφ01 y.1).2 p.pos.le)).trans (hcB _)
  let F : ℝ → ℝ := fun a => ∫ x in D, c (u (x,a))*w x
  have hF : Integrable F (volume.restrict (Ioo s t)) := hJ.integral_prod_right
  have humeas : AEStronglyMeasurable u (volume.restrict (D ×ˢ Ioo s t)) := by
    simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod] using hE.value_memLp.aestronglyMeasurable
  have hright := bounded_lipschitz_right_trace D hDf hst u humeas hs w hw hw01 c K hc _ hcB
  have hleft := bounded_lipschitz_left_trace D hDf hst u humeas ht w hw hw01 c K hc _ hcB
  let Igrad : ℝ := ∫ x in D, ‖PParabolic.FunctionSpaces.smoothSpatialGradient φ x‖^p.val
  have hIgrad0 : 0 ≤ Igrad := integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
  have hend : F t ≤ F s+((p.val-2)*C*Igrad)*(t-s) := by
    apply PParabolic.Regularity.Internal.LocalEnergy.Degenerate.endpoint_comparison_of_tested_distribution hst
      (mul_nonneg (mul_pos hp2 hC).le hIgrad0) F hF hright hleft
    intro θ hθ hcθ hsθ hθ01
    obtain ⟨hPi,hAi,hSi,hsgn⟩ := hdistribution n U u G hu D hD hcD s t hst hQ
      M hbound ρ hρ φ hφ hcφ hsφ hφ01 θ hθ hcθ hsθ hθ01
    let P := fun y : PParabolic.Space n × ℝ => ((u y+ρ)^(2-p.val)/(p.val-2))*φ y.1^p.val*deriv θ y.2
    have hPc : P =ᵐ[μ] (fun y => (c (u y)*w y.1*deriv θ y.2)/(p.val-2)) := by
      filter_upwards [hbound] with y hy
      dsimp only [P,c,w]
      rw [max_eq_left hy.1]
      ring
    have hPfull : Integrable (fun y : PParabolic.Space n × ℝ => c (u y)*w y.1*deriv θ y.2) μ := by
      apply ((hPi.congr hPc).const_mul (p.val-2)).congr
      filter_upwards with y
      field_simp
    have hPEq : (∫ y, P y ∂μ) = (∫ a in Ioo s t, F a*deriv θ a)/(p.val-2) := by
      rw [integral_congr_ae hPc,integral_div]
      congr 1
      change (∫ y, c (u y)*w y.1*deriv θ y.2
        ∂(volume.restrict D).prod (volume.restrict (Ioo s t))) = _
      rw [integral_prod_symm _ hPfull]
      simp_rw [integral_mul_const]
      rfl
    have hSEq : (∫ y : PParabolic.Space n × ℝ, ‖PParabolic.FunctionSpaces.smoothSpatialGradient φ y.1‖^p.val*θ y.2 ∂μ) =
        Igrad*(∫ a in Ioo s t, θ a) := by
      change (∫ y : PParabolic.Space n × ℝ, ‖PParabolic.FunctionSpaces.smoothSpatialGradient φ y.1‖^p.val*θ y.2
        ∂(volume.restrict D).prod (volume.restrict (Ioo s t))) = _
      rw [integral_prod_symm _ hSi]
      simp_rw [integral_mul_const]
      exact integral_const_mul _ _
    have hA0 : 0 ≤ ∫ y : PParabolic.Space n × ℝ,
        (u y+ρ)^(-p.val)*‖G y‖^p.val*φ y.1^p.val*θ y.2 ∂μ := by
      apply integral_nonneg_of_ae
      filter_upwards [hbound] with y hy
      exact mul_nonneg (mul_nonneg (mul_nonneg
        (Real.rpow_nonneg (add_nonneg hy.1 hρ.le) _)
        (Real.rpow_nonneg (norm_nonneg _) _))
        (Real.rpow_nonneg (hφ01 y.1).1 _)) (hθ01 y.2).1
    have hzero : 0 ≤ (∫ y, P y ∂μ)+C*(∫ y : PParabolic.Space n × ℝ,
        ‖PParabolic.FunctionSpaces.smoothSpatialGradient φ y.1‖^p.val*θ y.2 ∂μ) :=
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 1/2) hA0).trans hsgn
    rw [hPEq,hSEq] at hzero
    calc
      0 ≤ (p.val-2)*((∫ a in Ioo s t, F a*deriv θ a)/(p.val-2)+
          C*(Igrad*(∫ a in Ioo s t, θ a))) := mul_nonneg hp2.le hzero
      _ = (∫ a in Ioo s t, F a*deriv θ a)+
          ((p.val-2)*C*Igrad)*(∫ a in Ioo s t, θ a) := by
        field_simp
  have hnonProd : ∀ᵐ y ∂volume.restrict (D ×ˢ Ioo s t), 0 ≤ u y := by
    simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod] using
      hbound.mono (fun _ hy => hy.1)
  have hsnon := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.nonneg_right_l2_slice D s t hst u hnonProd hs.1
    (by simpa only [one_mul] using hs.2)
  have htnon := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.nonneg_left_l2_slice D s t hst u hnonProd ht.1
    (by simpa only [neg_one_mul,sub_eq_add_neg] using ht.2)
  have hFs : F s = ∫ x in D, (u (x,s)+ρ)^(2-p.val)*φ x^p.val := by
    apply integral_congr_ae
    filter_upwards [hsnon] with x hx
    dsimp only [c,w]
    rw [max_eq_left hx]
  have hFt : F t = ∫ x in D, (u (x,t)+ρ)^(2-p.val)*φ x^p.val := by
    apply integral_congr_ae
    filter_upwards [htnon] with x hx
    dsimp only [c,w]
    rw [max_eq_left hx]
  rw [hFs,hFt] at hend
  convert hend using 1
  ring

/-- Homogeneity removes the upper bound on a nonnegative smooth cutoff
from the Raw endpoint propagation theorem. -/
private theorem exists_raw_nonneg_smooth_negative_power_endpoint_constant
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (U : Set (PParabolic.Space n × ℝ))
      (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p U u G →
      ∀ (D : Set (PParabolic.Space n)) (_hD : IsOpen D), IsCompact (closure D) →
      ∀ s t : ℝ, s < t → closure D ×ˢ Icc s t ⊆ U →
      ∀ M : ℝ, (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t, 0 ≤ u y ∧ u y ≤ M) →
      ∀ ρ : ℝ, 0 < ρ → ∀ φ : PParabolic.Space n → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ D →
      (∀ x, 0 ≤ φ x) →
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice D u s 1 → PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice D u t (-1) →
      (∫ x in D, (u (x,t)+ρ)^(2-p.val)*φ x^p.val) ≤
        (∫ x in D, (u (x,s)+ρ)^(2-p.val)*φ x^p.val)+
          C*(t-s)*(∫ x in D, ‖PParabolic.FunctionSpaces.smoothSpatialGradient φ x‖^p.val) := by
  obtain ⟨C,hC,henergy⟩ := exists_raw_smooth_negative_power_endpoint_constant p hp
  refine ⟨C,hC,?_⟩
  intro n U u G hu D hD hcD s t hst hQ M hbound ρ hρ φ hφ hcφ hsφ hφ0 hs ht
  obtain ⟨Mφ,hMφ⟩ := hφ.continuous.norm.bddAbove_range_of_hasCompactSupport hcφ.norm
  let b : ℝ := max 1 Mφ
  have hbpos : 0 < b := zero_lt_one.trans_le (le_max_left _ _)
  let χ : PParabolic.Space n → ℝ := fun x => b⁻¹*φ x
  have hχ : ContDiff ℝ (⊤ : ℕ∞) χ := contDiff_const.mul hφ
  have hcχ : HasCompactSupport χ := hcφ.mul_left
  have hsχ : tsupport χ ⊆ D := tsupport_mul_subset_right.trans hsφ
  have hχ0 (x : PParabolic.Space n) : 0 ≤ χ x := mul_nonneg (inv_nonneg.mpr hbpos.le) (hφ0 x)
  have hχ1 (x : PParabolic.Space n) : χ x ≤ 1 := by
    have hx : φ x ≤ b := (le_abs_self _).trans ((hMφ (mem_range_self x)).trans (le_max_right _ _))
    change b⁻¹*φ x ≤ 1
    rw [inv_mul_le_iff₀ hbpos,mul_one]
    exact hx
  have he := henergy n U u G hu D hD hcD s t hst hQ M hbound ρ hρ χ hχ hcχ hsχ
    (fun x => ⟨hχ0 x,hχ1 x⟩) hs ht
  have hbp : 0 < b^p.val := Real.rpow_pos_of_pos hbpos _
  have hprod : b^p.val*(b⁻¹)^p.val = 1 := by
    rw [← Real.mul_rpow hbpos.le (inv_nonneg.mpr hbpos.le),mul_inv_cancel₀ hbpos.ne',Real.one_rpow]
  have hscale (x : PParabolic.Space n) : b^p.val*(χ x)^p.val = φ x^p.val := by
    dsimp only [χ]
    rw [Real.mul_rpow (inv_nonneg.mpr hbpos.le) (hφ0 x),← mul_assoc,hprod,one_mul]
  have hvalInt (a : ℝ) :
      b^p.val*(∫ x in D, (u (x,a)+ρ)^(2-p.val)*χ x^p.val) =
        ∫ x in D, (u (x,a)+ρ)^(2-p.val)*φ x^p.val := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    rw [mul_left_comm (b^p.val),hscale]
  have hgrad (x : PParabolic.Space n) : b^p.val*‖PParabolic.FunctionSpaces.smoothSpatialGradient χ x‖^p.val =
      ‖PParabolic.FunctionSpaces.smoothSpatialGradient φ x‖^p.val := by
    rw [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.smoothSpatialGradient_const_mul hφ,norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hbpos.le),
      Real.mul_rpow (inv_nonneg.mpr hbpos.le) (norm_nonneg _),← mul_assoc,hprod,one_mul]
  have hgradInt : b^p.val*(∫ x in D, ‖PParabolic.FunctionSpaces.smoothSpatialGradient χ x‖^p.val) =
      ∫ x in D, ‖PParabolic.FunctionSpaces.smoothSpatialGradient φ x‖^p.val := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ hgrad)
  have hm := mul_le_mul_of_nonneg_left he hbp.le
  rw [mul_add,hvalInt t,hvalInt s] at hm
  calc
    _ ≤ (∫ x in D, (u (x,s)+ρ)^(2-p.val)*φ x^p.val)+
        C*(t-s)*(b^p.val*(∫ x in D, ‖PParabolic.FunctionSpaces.smoothSpatialGradient χ x‖^p.val)) := by
      nlinarith only [hm]
    _ = _ := by rw [hgradInt]

/-- The Raw negative-moment estimate extends to the actual compact Sobolev
separator weight by nonnegative supported smooth approximation. -/
private theorem exists_raw_sobolev_negative_power_endpoint_constant
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (U : Set (PParabolic.Space n × ℝ))
      (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p U u G →
      ∀ (D : Set (PParabolic.Space n)) (hD : IsOpen D), IsCompact (closure D) →
      ∀ s t : ℝ, s < t → closure D ×ˢ Icc s t ⊆ U →
      ∀ M : ℝ, (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t, 0 ≤ u y ∧ u y ≤ M) →
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice D u s 1 → PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice D u t (-1) →
      ∀ (z : PParabolic.Sobolev p hD) (K : Set (PParabolic.Space n)), IsCompact K → K ⊆ D →
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, x ∉ K → z.val.fst x = 0) →
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ z.val.fst x) →
      ∀ ρ : ℝ, 0 < ρ →
      Integrable (fun x => (u (x,s)+ρ)^(2-p.val)*(z.val.fst x)^p.val) (PParabolic.FunctionSpaces.spatialMeasure D) ∧
      Integrable (fun x => (u (x,t)+ρ)^(2-p.val)*(z.val.fst x)^p.val) (PParabolic.FunctionSpaces.spatialMeasure D) ∧
      (∫ x, (u (x,t)+ρ)^(2-p.val)*(z.val.fst x)^p.val ∂PParabolic.FunctionSpaces.spatialMeasure D) ≤
        (∫ x, (u (x,s)+ρ)^(2-p.val)*(z.val.fst x)^p.val ∂PParabolic.FunctionSpaces.spatialMeasure D)+
          C*(t-s)*(∫ x, ‖z.val.snd x‖^p.val ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
  obtain ⟨C,hC,henergy⟩ := exists_raw_nonneg_smooth_negative_power_endpoint_constant p hp
  refine ⟨C,hC,?_⟩
  intro n U u G hu D hD hcD s t hst hQ M hbound hs ht z K hK hKD hsupport hz0 ρ hρ
  have hnonProd : ∀ᵐ y ∂volume.restrict (D ×ˢ Ioo s t), 0 ≤ u y := by
    simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod] using
      hbound.mono (fun _ hy => hy.1)
  have hsnon := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.nonneg_right_l2_slice D s t hst u hnonProd hs.1
    (by simpa only [one_mul] using hs.2)
  have htnon := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.nonneg_left_l2_slice D s t hst u hnonProd ht.1
    (by simpa only [neg_one_mul,sub_eq_add_neg] using ht.2)
  obtain ⟨φ,hφ,hv,hg⟩ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_nonneg_compact_sobolev_approximation p hD z hK hKD hsupport hz0
  have hφLp (j : ℕ) : MemLp (φ j) p.q (PParabolic.FunctionSpaces.spatialMeasure D) :=
    ((hφ j).1.continuous.memLp_of_hasCompactSupport (hφ j).2.1).restrict D
  have hgradLp (j : ℕ) : MemLp (PParabolic.FunctionSpaces.smoothSpatialGradient (φ j)) p.q (PParabolic.FunctionSpaces.spatialMeasure D) :=
    PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p (hφ j).1 (hφ j).2.1
  have hweight (a : ℝ)
      (hm : AEStronglyMeasurable (fun x => u (x,a)) (PParabolic.FunctionSpaces.spatialMeasure D))
      (hn : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ u (x,a)) :
      AEStronglyMeasurable (fun x => (u (x,a)+ρ)^(2-p.val)) (PParabolic.FunctionSpaces.spatialMeasure D) ∧
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ (u (x,a)+ρ)^(2-p.val) ∧
        (u (x,a)+ρ)^(2-p.val) ≤ ρ^(2-p.val) := by
    refine ⟨((hm.add_const ρ).aemeasurable.pow_const _).aestronglyMeasurable,?_⟩
    filter_upwards [hn] with x hx
    exact ⟨Real.rpow_nonneg (add_nonneg hx hρ.le) _,
      Real.rpow_le_rpow_of_nonpos hρ (le_add_of_nonneg_left hx) (sub_nonpos.mpr hp.le)⟩
  have hI (a : ℝ)
      (hm : AEStronglyMeasurable (fun x => u (x,a)) (PParabolic.FunctionSpaces.spatialMeasure D))
      (hn : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ u (x,a)) :
      Integrable (fun x => (u (x,a)+ρ)^(2-p.val)*(z.val.fst x)^p.val) (PParabolic.FunctionSpaces.spatialMeasure D) := by
    have hi : Integrable (fun x => ‖z.val.fst x‖^p.val) (PParabolic.FunctionSpaces.spatialMeasure D) := by
      simpa only [PParabolic.Exponent.q_toReal] using
        (Lp.memLp z.val.fst).integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
    have hwB : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, ‖(u (x,a)+ρ)^(2-p.val)‖ ≤ ρ^(2-p.val) := by
      filter_upwards [(hweight a hm hn).2] with x hx
      simpa only [Real.norm_of_nonneg hx.1] using hx.2
    apply (hi.bdd_mul (hweight a hm hn).1 hwB).congr
    filter_upwards [hz0] with x hx
    rw [Real.norm_of_nonneg hx]
  have hE (a : ℝ)
      (hm : AEStronglyMeasurable (fun x => u (x,a)) (PParabolic.FunctionSpaces.spatialMeasure D))
      (hn : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ u (x,a)) :
      Tendsto (fun j => ∫ x, (u (x,a)+ρ)^(2-p.val)*(φ j x)^p.val ∂PParabolic.FunctionSpaces.spatialMeasure D)
        atTop (𝓝 (∫ x, (u (x,a)+ρ)^(2-p.val)*(z.val.fst x)^p.val ∂PParabolic.FunctionSpaces.spatialMeasure D)) := by
    have hwt := hweight a hm hn
    have hh := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.tendsto_weighted_norm_rpow_integral (Fact.out : 1 ≤ p.q) p.q_lt_top.ne
      hwt.1 (hwt.2.mono fun _ hx => hx.1) (hwt.2.mono fun _ hx => hx.2)
      hφLp (Lp.memLp z.val.fst) hv
    simp only [PParabolic.Exponent.q_toReal] at hh
    have heq : (∫ x, (u (x,a)+ρ)^(2-p.val)*‖z.val.fst x‖^p.val ∂PParabolic.FunctionSpaces.spatialMeasure D) =
        ∫ x, (u (x,a)+ρ)^(2-p.val)*(z.val.fst x)^p.val ∂PParabolic.FunctionSpaces.spatialMeasure D := by
      apply integral_congr_ae
      filter_upwards [hz0] with x hx
      rw [Real.norm_of_nonneg hx]
    rw [heq] at hh
    apply hh.congr
    intro j
    apply integral_congr_ae
    filter_upwards with x
    rw [Real.norm_of_nonneg ((hφ j).2.2.2 x)]
  have hgrad : Tendsto (fun j => ∫ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient (φ j) x‖^p.val ∂PParabolic.FunctionSpaces.spatialMeasure D)
      atTop (𝓝 (∫ x, ‖z.val.snd x‖^p.val ∂PParabolic.FunctionSpaces.spatialMeasure D)) := by
    have hh := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.tendsto_weighted_norm_rpow_integral (Fact.out : 1 ≤ p.q) p.q_lt_top.ne
      (w := fun _ : PParabolic.Space n => 1) (B := 1) aestronglyMeasurable_const
      (ae_of_all _ fun _ => zero_le_one) (ae_of_all _ fun _ => le_rfl)
      hgradLp (Lp.memLp z.val.snd) hg
    simpa only [PParabolic.Exponent.q_toReal,one_mul] using hh
  refine ⟨hI s hs.1.aestronglyMeasurable hsnon,hI t ht.1.aestronglyMeasurable htnon,?_⟩
  apply le_of_tendsto_of_tendsto' (hE t ht.1.aestronglyMeasurable htnon)
    ((hE s hs.1.aestronglyMeasurable hsnon).add (hgrad.const_mul (C*(t-s))))
  intro j
  exact henergy n U u G hu D hD hcD s t hst hQ M hbound ρ hρ (φ j)
    (hφ j).1 (hφ j).2.1 (hφ j).2.2.1 (hφ j).2.2.2 hs ht

/-- The Raw Sobolev-weight propagation estimate passes to the extended
negative energy as rho decreases to zero. Zeros retain infinite negative
power; no positive floor or finite initial negative energy is assumed. -/
private theorem exists_raw_sobolev_negative_power_extended_endpoint_constant
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (U : Set (PParabolic.Space n × ℝ))
      (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p U u G →
      ∀ (D : Set (PParabolic.Space n)) (hD : IsOpen D), IsCompact (closure D) →
      ∀ s t : ℝ, s < t → closure D ×ˢ Icc s t ⊆ U →
      ∀ M : ℝ, (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t, 0 ≤ u y ∧ u y ≤ M) →
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice D u s 1 → PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice D u t (-1) →
      ∀ (z : PParabolic.Sobolev p hD) (K : Set (PParabolic.Space n)), IsCompact K → K ⊆ D →
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, x ∉ K → z.val.fst x = 0) →
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ z.val.fst x) →
      (∫⁻ x, (ENNReal.ofReal (u (x,t)))^(2-p.val)*ENNReal.ofReal ((z.val.fst x)^p.val)
        ∂PParabolic.FunctionSpaces.spatialMeasure D) ≤
      (∫⁻ x, (ENNReal.ofReal (u (x,s)))^(2-p.val)*ENNReal.ofReal ((z.val.fst x)^p.val)
        ∂PParabolic.FunctionSpaces.spatialMeasure D)+
      ENNReal.ofReal (C*(t-s)*(∫ x, ‖z.val.snd x‖^p.val ∂PParabolic.FunctionSpaces.spatialMeasure D)) := by
  obtain ⟨C,hC,henergy⟩ := exists_raw_sobolev_negative_power_endpoint_constant p hp
  refine ⟨C,hC,?_⟩
  intro n U u G hu D hD hcD s t hst hQ M hbound hs ht z K hK hKD hsupport hz0
  have hnonProd : ∀ᵐ y ∂volume.restrict (D ×ˢ Ioo s t), 0 ≤ u y := by
    simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod] using
      hbound.mono (fun _ hy => hy.1)
  have hsnon := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.nonneg_right_l2_slice D s t hst u hnonProd hs.1
    (by simpa only [one_mul] using hs.2)
  have htnon := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.nonneg_left_l2_slice D s t hst u hnonProd ht.1
    (by simpa only [neg_one_mul,sub_eq_add_neg] using ht.2)
  let ρ : ℕ → ℝ := fun j => 1/((j:ℝ)+1)
  have hρpos (j : ℕ) : 0 < ρ j := by dsimp only [ρ]; positivity
  have hρanti : Antitone ρ := by
    intro i j hij
    apply one_div_le_one_div_of_le (by positivity)
    have hijR : (i:ℝ) ≤ (j:ℝ) := by exact_mod_cast hij
    linarith only [hijR]
  have hρlim : Tendsto ρ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hwm : AEMeasurable (fun x => (z.val.fst x)^p.val) (PParabolic.FunctionSpaces.spatialMeasure D) :=
    (Lp.memLp z.val.fst).aestronglyMeasurable.aemeasurable.pow_const _
  have hlims := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.negative_power_regularization_lintegral (PParabolic.FunctionSpaces.spatialMeasure D)
    (fun x => u (x,s)) (fun x => (z.val.fst x)^p.val) p.val hp hs.1.aestronglyMeasurable.aemeasurable hwm hsnon
    ρ hρpos hρanti hρlim
  have hlimt := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.negative_power_regularization_lintegral (PParabolic.FunctionSpaces.spatialMeasure D)
    (fun x => u (x,t)) (fun x => (z.val.fst x)^p.val) p.val hp ht.1.aestronglyMeasurable.aemeasurable hwm htnon
    ρ hρpos hρanti hρlim
  have henon (a : ℝ) (hn : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ u (x,a)) (j : ℕ) :
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ (u (x,a)+ρ j)^(2-p.val)*(z.val.fst x)^p.val := by
    filter_upwards [hn,hz0] with x hx hz
    exact mul_nonneg (Real.rpow_nonneg (add_nonneg hx (hρpos j).le) _) (Real.rpow_nonneg hz _)
  have heq (a : ℝ) (hn : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ u (x,a)) (j : ℕ)
      (hi : Integrable (fun x => (u (x,a)+ρ j)^(2-p.val)*(z.val.fst x)^p.val) (PParabolic.FunctionSpaces.spatialMeasure D)) :
      ENNReal.ofReal (∫ x, (u (x,a)+ρ j)^(2-p.val)*(z.val.fst x)^p.val ∂PParabolic.FunctionSpaces.spatialMeasure D) =
      ∫⁻ x, ENNReal.ofReal ((u (x,a)+ρ j)^(2-p.val))*ENNReal.ofReal ((z.val.fst x)^p.val)
        ∂PParabolic.FunctionSpaces.spatialMeasure D := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (henon a hn j)]
    apply lintegral_congr_ae
    filter_upwards [hn] with x hx
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (add_nonneg hx (hρpos j).le) _)]
  have herr : 0 ≤ C*(t-s)*(∫ x, ‖z.val.snd x‖^p.val ∂PParabolic.FunctionSpaces.spatialMeasure D) :=
    mul_nonneg (mul_nonneg hC.le (sub_nonneg.mpr hst.le))
      (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _)
  apply le_of_tendsto_of_tendsto' hlimt (hlims.add tendsto_const_nhds)
  intro j
  obtain ⟨hIs,hIt,he⟩ := henergy n U u G hu D hD hcD s t hst hQ M hbound hs ht z K hK hKD hsupport hz0
    (ρ j) (hρpos j)
  have hh := ENNReal.ofReal_le_ofReal he
  rw [ENNReal.ofReal_add (integral_nonneg_of_ae (henon s hsnon j)) herr,
    heq t htnon j hIt,heq s hsnon j hIs] at hh
  exact hh

/-- A literal global L-infinity source bound supplies the finite state
range used by the Raw renormalization argument on every contained cylinder. -/
private theorem raw_bounded_state_range {n : ℕ} {U : Set (PParabolic.Space n × ℝ)}
    {u : PParabolic.Space n × ℝ → ℝ} (hb : MemLp u ∞ (volume.restrict U))
    (hn : ∀ᵐ y ∂volume.restrict U, 0 ≤ u y) :
    ∃ M : ℝ, ∀ᵐ y ∂volume.restrict U, 0 ≤ u y ∧ u y ≤ M := by
  have htop : eLpNormEssSup u (volume.restrict U) < (∞ : ℝ≥0∞) := by
    simpa only [eLpNorm_exponent_top hb.aestronglyMeasurable] using hb.eLpNorm_lt_top
  obtain ⟨C,hC⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.mp htop
  refine ⟨(C : ℝ),?_⟩
  filter_upwards [hn,hC] with y hy hcy
  refine ⟨hy,?_⟩
  exact (le_abs_self (u y)).trans hcy

/-- The original Raw hypotheses yield a finite negative moment for
the literal separating function. Its initial negative energy is derived from
the source formula, including the zero-weight set. -/
private theorem exists_raw_literal_separator_negative_power_constant
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (U : Set (PParabolic.Space n × ℝ))
      (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p U u G →
      (∀ᵐ y ∂volume.restrict U, 0 ≤ u y) → MemLp u ∞ (volume.restrict U) →
      ∀ (D : Set (PParabolic.Space n)) (hD : IsOpen D), IsCompact (closure D) →
      ∀ s t : ℝ, s < t → closure D ×ˢ Icc s t ⊆ U →
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice D u s 1 → PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice D u t (-1) →
      ∀ L : ℝ, 0 < L → ∀ φ : PParabolic.Space n → ℝ,
      HasCompactSupport φ → tsupport φ ⊆ D → (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) →
      ∀ z : PParabolic.Sobolev p hD,
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, z.val.fst x =
        φ x*(1-min 1 (2*max (L-u (x,s)) 0/L))) →
      (∫⁻ x, (ENNReal.ofReal (u (x,t)))^(2-p.val)*ENNReal.ofReal ((z.val.fst x)^p.val)
        ∂PParabolic.FunctionSpaces.spatialMeasure D) ≤
      ENNReal.ofReal ((L/2)^(2-p.val))*(PParabolic.FunctionSpaces.spatialMeasure D) univ+
      ENNReal.ofReal (C*(t-s)*(∫ x, ‖z.val.snd x‖^p.val ∂PParabolic.FunctionSpaces.spatialMeasure D)) := by
  obtain ⟨C,hC,hprop⟩ := exists_raw_sobolev_negative_power_extended_endpoint_constant p hp
  refine ⟨C,hC,?_⟩
  intro n U u G hu hnon hbounded D hD hcD s t hst hQ hs ht L hL φ hcφ hsφ hφ01 z hz
  obtain ⟨M,hM⟩ := raw_bounded_state_range hbounded hnon
  have hcover : D ×ˢ Ioo s t ⊆ U :=
    (Set.prod_mono subset_closure Ioo_subset_Icc_self).trans hQ
  have hrange : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t, 0 ≤ u y ∧ u y ≤ M := by
    simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod] using
      hM.filter_mono (ae_mono (Measure.restrict_mono hcover le_rfl))
  have hsupport : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, x ∉ tsupport φ → z.val.fst x = 0 := by
    filter_upwards [hz] with x hx hxs
    rw [hx,image_eq_zero_of_notMem_tsupport hxs,zero_mul]
  have hz0 : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ z.val.fst x := by
    filter_upwards [hz] with x hx
    rw [hx]
    exact (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.separator_profile_bounds L (u (x,s)) (φ x) hL (hφ01 x).1 (hφ01 x).2).1
  have he := hprop n U u G hu D hD hcD s t hst hQ M hrange hs ht z (tsupport φ)
    hcφ.isCompact hsφ hsupport hz0
  have hi : (∫⁻ x, (ENNReal.ofReal (u (x,s)))^(2-p.val)*ENNReal.ofReal ((z.val.fst x)^p.val)
      ∂PParabolic.FunctionSpaces.spatialMeasure D) ≤ ENNReal.ofReal ((L/2)^(2-p.val))*(PParabolic.FunctionSpaces.spatialMeasure D) univ := by
    calc
      _ = ∫⁻ x, (ENNReal.ofReal (u (x,s)))^(2-p.val)*
          ENNReal.ofReal ((φ x*(1-min 1 (2*max (L-u (x,s)) 0/L)))^p.val) ∂PParabolic.FunctionSpaces.spatialMeasure D :=
        lintegral_congr_ae (hz.mono fun _ hx => by rw [hx])
      _ ≤ _ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.separator_initial_negative_power_lintegral_bound (PParabolic.FunctionSpaces.spatialMeasure D)
        (fun x => u (x,s)) φ p.val L hp hL
        (ae_of_all _ fun x => (hφ01 x).1) (ae_of_all _ fun x => (hφ01 x).2)
  exact he.trans (add_le_add hi le_rfl)

/-- The source Chebyshev level leaves at least half the separator plateau
strictly above it. The extended negative power includes zeros faithfully. -/
private theorem negative_moment_half_positive_set {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (A : Set α) (hA : NullMeasurableSet A μ)
    (hApos : 0 < μ A) (u ψ : α → ℝ) (hu : AEMeasurable u μ)
    (hψ : ∀ x ∈ A, ψ x = 1) (p D : ℝ) (hp : 2 < p) (hD : 0 < D)
    (hbudget : (∫⁻ x, (ENNReal.ofReal (u x))^(2-p)*ENNReal.ofReal ((ψ x)^p) ∂μ) ≤
      ENNReal.ofReal D) :
    let level := (2*D/(μ A).toReal)^(-1/(p-2))
    μ (A ∩ {x | u x ≤ level}) ≤ μ A/2 ∧
      μ A/2 ≤ μ (A ∩ {x | level < u x}) := by
  dsimp only
  let level := (2*D/(μ A).toReal)^(-1/(p-2))
  have hAf : μ A ≠ (∞ : ℝ≥0∞) := measure_ne_top _ _
  have hAr : 0 < (μ A).toReal := ENNReal.toReal_pos hApos.ne' hAf
  have hlevel : 0 < level := Real.rpow_pos_of_pos (div_pos (mul_pos (by norm_num) hD) hAr) _
  have henergy : (∫⁻ x, (ENNReal.ofReal (u x))^(2-p) ∂μ.restrict A) ≤ ENNReal.ofReal D := by
    calc
      _ = ∫⁻ x, (ENNReal.ofReal (u x))^(2-p)*ENNReal.ofReal ((ψ x)^p) ∂μ.restrict A := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem₀ hA] with x hx
        rw [hψ x hx,Real.one_rpow,ENNReal.ofReal_one,mul_one]
      _ ≤ ∫⁻ x, (ENNReal.ofReal (u x))^(2-p)*ENNReal.ofReal ((ψ x)^p) ∂μ :=
        setLIntegral_le_lintegral A _
      _ ≤ _ := hbudget
  have hm := (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.negative_power_low_set_markov (μ.restrict A) u hu.restrict p level hp).trans henergy
  rw [Measure.restrict_apply₀' hA,inter_comm,ENNReal.ofReal_rpow_of_pos hlevel,
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.negative_power_chebyshev_threshold D (μ A).toReal p hD hAr hp] at hm
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (div_pos (mul_pos (by norm_num) hD) hAr).le,
    ENNReal.toReal_ofReal hD.le] at hreal
  have hmul : 2*D*(μ (A ∩ {x | u x ≤ level})).toReal ≤ D*(μ A).toReal := by
    apply (div_le_iff₀ hAr).1
    simpa only [div_mul_eq_mul_div] using hreal
  have hlowReal : (μ (A ∩ {x | u x ≤ level})).toReal ≤ (μ A).toReal/2 := by
    have hh : 2*(μ (A ∩ {x | u x ≤ level})).toReal ≤ (μ A).toReal := by
      apply (mul_le_mul_iff_right₀ hD).mp
      nlinarith only [hmul]
    linarith only [hh]
  have hlow : μ (A ∩ {x | u x ≤ level}) ≤ μ A/2 := by
    apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (by finiteness)).mp
    simpa only [ENNReal.toReal_div,ENNReal.toReal_ofNat] using hlowReal
  refine ⟨hlow,?_⟩
  have hsplit : A = (A ∩ {x | u x ≤ level}) ∪ (A ∩ {x | level < u x}) := by
    ext x
    constructor
    · intro hx
      rcases le_or_gt (u x) level with hl | hl
      · exact Or.inl ⟨hx,hl⟩
      · exact Or.inr ⟨hx,hl⟩
    · intro hx
      rcases hx with hx | hx <;> exact hx.1
  have htotal : μ A ≤ μ (A ∩ {x | u x ≤ level})+μ (A ∩ {x | level < u x}) := by
    calc
      μ A = μ ((A ∩ {x | u x ≤ level}) ∪ (A ∩ {x | level < u x})) := congrArg μ hsplit
      _ ≤ _ := measure_union_le _ _
  apply ENNReal.le_of_add_le_add_left (a := μ A/2) (by finiteness)
  rw [ENNReal.add_halves]
  exact htotal.trans (add_le_add hlow le_rfl)

/-- The full positive-rho limit, including zero states. This is a genuine
right-filter limit, not only convergence along the chosen reciprocal sequence. -/
private theorem negative_power_regularization_lintegral_right_limit
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (u w : α → ℝ)
    (p : ℝ) (hp : 2 < p) (hu : AEMeasurable u μ) (hw : AEMeasurable w μ)
    (hn : ∀ᵐ x ∂μ, 0 ≤ u x) :
    Tendsto (fun ρ : ℝ => ∫⁻ x, ENNReal.ofReal ((u x+ρ)^(2-p))*ENNReal.ofReal (w x) ∂μ)
      (𝓝[>] 0) (𝓝 (∫⁻ x, (ENNReal.ofReal (u x))^(2-p)*ENNReal.ofReal (w x) ∂μ)) := by
  let F := fun ρ : ℝ => ∫⁻ x, ENNReal.ofReal ((u x+ρ)^(2-p))*ENNReal.ofReal (w x) ∂μ
  let E := ∫⁻ x, (ENNReal.ofReal (u x))^(2-p)*ENNReal.ofReal (w x) ∂μ
  let ρ : ℕ → ℝ := fun j => 1/((j:ℝ)+1)
  have hρpos (j : ℕ) : 0 < ρ j := by dsimp only [ρ]; positivity
  have hρanti : Antitone ρ := by
    intro i j hij
    apply one_div_le_one_div_of_le (by positivity)
    have hijR : (i:ℝ) ≤ (j:ℝ) := by exact_mod_cast hij
    linarith only [hijR]
  have hρlim : Tendsto ρ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hseq : Tendsto (fun j => F (ρ j)) atTop (𝓝 E) :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.negative_power_regularization_lintegral μ u w p hp hu hw hn ρ hρpos hρanti hρlim
  have hanti (r R : ℝ) (hr : 0 < r) (hrR : r ≤ R) : F R ≤ F r := by
    apply lintegral_mono_ae
    filter_upwards [hn] with x hx
    apply mul_le_mul_of_nonneg_right _ bot_le
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos
      (add_pos_of_nonneg_of_pos hx hr)
      (by linarith only [hrR] : u x+r ≤ u x+R) (sub_nonpos.mpr hp.le))
  have hupper (r : ℝ) (hr : 0 < r) : F r ≤ E := by
    apply lintegral_mono_ae
    filter_upwards [hn] with x hx
    rw [← ENNReal.ofReal_rpow_of_pos (add_pos_of_nonneg_of_pos hx hr)]
    apply mul_le_mul_of_nonneg_right _ bot_le
    simp only [show 2-p = -(p-2) by ring,ENNReal.rpow_neg]
    exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow
      (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hr.le)) (sub_pos.mpr hp).le)
  apply tendsto_order.2
  constructor
  · intro a ha
    obtain ⟨j,hj⟩ := (hseq.eventually (lt_mem_nhds ha)).exists
    have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, r < ρ j :=
      (eventually_lt_nhds (hρpos j)).filter_mono nhdsWithin_le_nhds
    filter_upwards [hsmall,self_mem_nhdsWithin] with r hsmall hr
    exact hj.trans_le (hanti r (ρ j) hr hsmall.le)
  · intro b hb
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (hupper r hr).trans_lt hb

end Wiener.LocalEnergy.Degenerate

namespace Wiener.LocalEnergy.Degenerate

/-- Shrinking collars exhaust the actual open source time interval. -/
private theorem tendsto_shrinking_source_window {s t : ℝ} (x : ℝ) (hx : x ∈ Ioo s t) :
    Tendsto (fun e : ℝ => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow s (t-2*e) e x)
      (𝓝[>] 0) (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  have hmin : 0 < min ((x-s)/3) ((t-x)/3) :=
    lt_min (div_pos (sub_pos.mpr hx.1) (by norm_num)) (div_pos (sub_pos.mpr hx.2) (by norm_num))
  filter_upwards [(eventually_lt_nhds hmin).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with e he he0
  have hu : 1 ≤ 1+(t-2*e-x)/e :=
    le_add_of_nonneg_right (div_nonneg (by linarith only [(lt_min_iff.mp he).2,show 0 < e from he0]) he0.le)
  have hd : 1+(s+e-x)/e ≤ 0 := by
    have hh : (s+e-x)/e ≤ -1 := (div_le_iff₀ he0).mpr
      (by linarith only [(lt_min_iff.mp he).1,show 0 < e from he0])
    linarith only [hh]
  rw [PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow,Real.smoothTransition.one_of_one_le hu,
    Real.smoothTransition.zero_of_nonpos hd,sub_zero]

/-- Endpoint transfer retains every integrable bulk term in the tested
source distribution. Only the prescribed one-sided energy traces are used. -/
private theorem retained_endpoint_comparison {s t c0 c1 : ℝ} (hst : s < t)
    (F K : ℝ → ℝ) (hF : Integrable F (volume.restrict (Ioo s t)))
    (hK : Integrable K (volume.restrict (Ioo s t)))
    (hright : Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹*
      ∫⁻ a in Ioo 0 h, ENNReal.ofReal |F (s+a)-c0|) (𝓝[>] 0) (𝓝 0))
    (hleft : Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹*
      ∫⁻ a in Ioo 0 h, ENNReal.ofReal |F (t-a)-c1|) (𝓝[>] 0) (𝓝 0))
    (hweak : ∀ θ : ℝ → ℝ, ContDiff ℝ 1 θ → HasCompactSupport θ →
      tsupport θ ⊆ Ioo s t → (∀ a, 0 ≤ θ a ∧ θ a ≤ 1) →
      (∫ a in Ioo s t, K a*θ a) ≤ ∫ a in Ioo s t, F a*deriv θ a) :
    c1+(∫ a in Ioo s t, K a) ≤ c0 := by
  obtain ⟨hR,hL⟩ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.tendsto_source_endpoint_kernels hst F hF hright hleft
  let θ := fun e : ℝ => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow s (t-2*e) e
  have hsmall : ∀ᶠ e : ℝ in 𝓝[>] 0, e < (t-s)/4 :=
    (eventually_lt_nhds (by linarith only [hst] : (0:ℝ) < (t-s)/4)).filter_mono nhdsWithin_le_nhds
  have hmeas : ∀ᶠ e : ℝ in 𝓝[>] 0,
      AEStronglyMeasurable (fun a => K a*θ e a) (volume.restrict (Ioo s t)) :=
    Eventually.of_forall fun e => hK.1.mul (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow_contDiff s (t-2*e) e).continuous.aestronglyMeasurable
  have hbound : ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ᵐ a ∂volume.restrict (Ioo s t),
      ‖K a*θ e a‖ ≤ ‖K a‖ := by
    filter_upwards [hsmall,self_mem_nhdsWithin] with e he he0
    have hgap : s+e ≤ t-2*e := by linarith only [he,show 0 < e from he0]
    filter_upwards with a
    rw [norm_mul,Real.norm_of_nonneg (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow_unit_interval he0 hgap a).1]
    exact mul_le_of_le_one_right (norm_nonneg _) (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow_unit_interval he0 hgap a).2
  have hpoint : ∀ᵐ a ∂volume.restrict (Ioo s t),
      Tendsto (fun e : ℝ => K a*θ e a) (𝓝[>] 0) (𝓝 (K a)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with a ha
    simpa only [mul_one] using (tendsto_shrinking_source_window a ha).const_mul (K a)
  have hbulk := tendsto_integral_filter_of_dominated_convergence (fun a => ‖K a‖)
    hmeas hbound hK.norm hpoint
  have hpair : Tendsto (fun e : ℝ => ∫ a in Ioo s t, F a*deriv (θ e) a)
      (𝓝[>] 0) (𝓝 (c0-c1)) := by
    apply (hR.sub hL).congr'
    filter_upwards [self_mem_nhdsWithin] with e he
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.integral_cappedEnergyTimeWindow_deriv he hF).2.2.symm
  have hle : ∀ᶠ e : ℝ in 𝓝[>] 0,
      (∫ a in Ioo s t, K a*θ e a) ≤ ∫ a in Ioo s t, F a*deriv (θ e) a := by
    filter_upwards [hsmall,self_mem_nhdsWithin] with e he he0
    obtain ⟨hθ,hcθ,hsθ,hθ01⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow_admissible (a := s) (τ := t-2*e) (b := t) he0
      (by linarith only [he,show 0 < e from he0]) (by linarith only [show 0 < e from he0])
    exact hweak _ hθ hcθ hsθ hθ01
  have hh := le_of_tendsto_of_tendsto hbulk hpair hle
  linarith only [hh]

/-- A C1 scalar function has a globally bounded-derivative C1 extension
agreeing in value and derivative on any compact interval. -/
private theorem exists_bounded_derivative_extension (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f)
    (a b : ℝ) :
    ∃ (F : ℝ → ℝ) (A : ℝ), ContDiff ℝ 1 F ∧ 0 ≤ A ∧
      (∀ r, |deriv F r| ≤ A) ∧
      ∀ r ∈ Icc a b, F r = f r ∧ deriv F r = deriv f r := by
  obtain ⟨χ,hχ,hcχ,_hsχ,_hχ01,hχ1⟩ :=
    PParabolic.Analysis.Internal.exists_smooth_compact_cutoff (K := Icc a b) (U := univ) isCompact_Icc isOpen_univ (subset_univ _)
  let F := χ*f
  have hF : ContDiff ℝ 1 F := (hχ.of_le (by norm_num)).mul hf
  have hcF : HasCompactSupport F := hcχ.mul_right
  obtain ⟨A,hA⟩ := (hF.continuous_deriv (by norm_num)).norm.bddAbove_range_of_hasCompactSupport hcF.deriv.norm
  refine ⟨F,max 0 A,hF,le_max_left _ _,?_,?_⟩
  · intro r
    exact (hA (mem_range_self r)).trans (le_max_right _ _)
  · intro r hr
    have he : F =ᶠ[𝓝 r] f := by
      have hnear := eventually_nhdsSet_iff_forall.mp hχ1 r hr
      filter_upwards [hnear] with x hx
      change χ x*f x = f x
      rw [hx,one_mul]
    exact ⟨he.eq_of_nhds,he.deriv_eq⟩

end Wiener.LocalEnergy.Degenerate

namespace Wiener.LocalEnergy.Degenerate

/-- Raw endpoint energy with its coercive bulk dissipation retained. -/
private theorem exists_raw_smooth_negative_power_retained_endpoint_constant
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (U : Set (PParabolic.Space n × ℝ))
      (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p U u G →
      ∀ (D : Set (PParabolic.Space n)) (_hD : IsOpen D), IsCompact (closure D) →
      ∀ s t : ℝ, s < t → closure D ×ˢ Icc s t ⊆ U →
      ∀ M : ℝ, (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t, 0 ≤ u y ∧ u y ≤ M) →
      ∀ ρ : ℝ, 0 < ρ → ∀ φ : PParabolic.Space n → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ D →
      (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) →
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice D u s 1 → PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice D u t (-1) →
      (∫ x in D, (u (x,t)+ρ)^(2-p.val)*φ x^p.val)+
        ((p.val-2)/2)*(∫ y : PParabolic.Space n × ℝ,
          (u y+ρ)^(-p.val)*‖G y‖^p.val*φ y.1^p.val ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t) ≤
        (∫ x in D, (u (x,s)+ρ)^(2-p.val)*φ x^p.val)+
          C*(t-s)*(∫ x in D, ‖PParabolic.FunctionSpaces.smoothSpatialGradient φ x‖^p.val) := by
  obtain ⟨C,hC,hdistribution⟩ := exists_raw_smooth_negative_power_distribution_constant p hp
  have hp2 : 0 < p.val-2 := sub_pos.mpr hp
  refine ⟨(p.val-2)*C,mul_pos hp2 hC,?_⟩
  intro n U u G hu D hD hcD s t hst hQ M hbound ρ hρ φ hφ hcφ hsφ hφ01 hs ht
  let hb : Bornology.IsBounded D := hcD.isBounded.subset subset_closure
  have hDf : volume D ≠ (∞ : ℝ≥0∞) := hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hDf
  let : IsFiniteMeasure (volume.restrict (Ioo s t)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t
  let : IsFiniteMeasure μ := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo s t))))
  have hE := hu.1.2.2 D hD hcD s t hst hQ
  let c : ℝ → ℝ := fun r => (max r 0+ρ)^(2-p.val)
  let K := Real.toNNReal ((p.val-2)*ρ^(1-p.val))
  have hc : LipschitzWith K c := regularized_negative_energy_lipschitz p.val ρ hp hρ
  have hc0 (r : ℝ) : 0 ≤ c r := Real.rpow_nonneg (by positivity) _
  have hcB (r : ℝ) : ‖c r‖ ≤ ρ^(2-p.val) := by
    rw [Real.norm_of_nonneg (hc0 r)]
    apply Real.rpow_le_rpow_of_nonpos hρ
    · exact le_add_of_nonneg_left (le_max_right _ _)
    · linarith only [hp]
  let w : PParabolic.Space n → ℝ := fun x => φ x^p.val
  have hw : AEStronglyMeasurable w (volume.restrict D) :=
    (hφ.continuous.aemeasurable.pow_const p.val).aestronglyMeasurable
  have hw01 : ∀ᵐ x ∂volume.restrict D, 0 ≤ w x ∧ w x ≤ 1 := ae_of_all _ fun x =>
    ⟨Real.rpow_nonneg (hφ01 x).1 _,Real.rpow_le_one (hφ01 x).1 (hφ01 x).2 p.pos.le⟩
  have hwm : AEStronglyMeasurable (fun y : PParabolic.Space n × ℝ => w y.1) μ :=
    ((hφ.continuous.comp continuous_fst).aemeasurable.pow_const p.val).aestronglyMeasurable
  have hJ : Integrable (fun y : PParabolic.Space n × ℝ => c (u y)*w y.1) μ := by
    apply (integrable_const (ρ^(2-p.val))).mono'
      ((hc.continuous.comp_aestronglyMeasurable hE.value_memLp.aestronglyMeasurable).mul hwm)
    filter_upwards with y
    change ‖c (u y)*w y.1‖ ≤ _
    rw [norm_mul,Real.norm_of_nonneg (Real.rpow_nonneg (hφ01 y.1).1 _)]
    exact (mul_le_of_le_one_right (norm_nonneg _) (Real.rpow_le_one
      (hφ01 y.1).1 (hφ01 y.1).2 p.pos.le)).trans (hcB _)
  let F : ℝ → ℝ := fun a => ∫ x in D, c (u (x,a))*w x
  have hF : Integrable F (volume.restrict (Ioo s t)) := hJ.integral_prod_right
  have humeas : AEStronglyMeasurable u (volume.restrict (D ×ˢ Ioo s t)) := by
    simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod] using hE.value_memLp.aestronglyMeasurable
  have hright := bounded_lipschitz_right_trace D hDf hst u humeas hs w hw hw01 c K hc _ hcB
  have hleft := bounded_lipschitz_left_trace D hDf hst u humeas ht w hw hw01 c K hc _ hcB
  let Igrad : ℝ := ∫ x in D, ‖PParabolic.FunctionSpaces.smoothSpatialGradient φ x‖^p.val
  have hIgrad0 : 0 ≤ Igrad := integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
  let A := fun y : PParabolic.Space n × ℝ => (u y+ρ)^(-p.val)*‖G y‖^p.val*φ y.1^p.val
  have hAi : Integrable A μ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.integrable_negative_power_gradient p hρ
    (hE.value_memLp.aestronglyMeasurable.add_const ρ) hE.gradient_memLp
    ((hφ.continuous.comp continuous_fst).aestronglyMeasurable)
    (hbound.mono fun _ hy => le_add_of_nonneg_left hy.1)
    (ae_of_all _ fun y => (hφ01 y.1).1) (ae_of_all _ fun y => (hφ01 y.1).2)
  let At := fun a : ℝ => ∫ x in D, A (x,a)
  have hAt : Integrable At (volume.restrict (Ioo s t)) := hAi.integral_prod_right
  let Kbulk := fun a : ℝ => ((p.val-2)/2)*At a-(p.val-2)*C*Igrad
  have hKbulk : Integrable Kbulk (volume.restrict (Ioo s t)) :=
    (hAt.const_mul ((p.val-2)/2)).sub (integrable_const _)
  have hend : F t+(∫ a in Ioo s t, Kbulk a) ≤ F s := by
    apply retained_endpoint_comparison hst F Kbulk hF hKbulk hright hleft
    intro θ hθ hcθ hsθ hθ01
    obtain ⟨hPi,hAi,hSi,hsgn⟩ := hdistribution n U u G hu D hD hcD s t hst hQ
      M hbound ρ hρ φ hφ hcφ hsφ hφ01 θ hθ hcθ hsθ hθ01
    let P := fun y : PParabolic.Space n × ℝ => ((u y+ρ)^(2-p.val)/(p.val-2))*φ y.1^p.val*deriv θ y.2
    have hPc : P =ᵐ[μ] (fun y => (c (u y)*w y.1*deriv θ y.2)/(p.val-2)) := by
      filter_upwards [hbound] with y hy
      dsimp only [P,c,w]
      rw [max_eq_left hy.1]
      ring
    have hPfull : Integrable (fun y : PParabolic.Space n × ℝ => c (u y)*w y.1*deriv θ y.2) μ := by
      apply ((hPi.congr hPc).const_mul (p.val-2)).congr
      filter_upwards with y
      field_simp
    have hPEq : (∫ y, P y ∂μ) = (∫ a in Ioo s t, F a*deriv θ a)/(p.val-2) := by
      rw [integral_congr_ae hPc,integral_div]
      congr 1
      change (∫ y, c (u y)*w y.1*deriv θ y.2
        ∂(volume.restrict D).prod (volume.restrict (Ioo s t))) = _
      rw [integral_prod_symm _ hPfull]
      simp_rw [integral_mul_const]
      rfl
    have hSEq : (∫ y : PParabolic.Space n × ℝ, ‖PParabolic.FunctionSpaces.smoothSpatialGradient φ y.1‖^p.val*θ y.2 ∂μ) =
        Igrad*(∫ a in Ioo s t, θ a) := by
      change (∫ y : PParabolic.Space n × ℝ, ‖PParabolic.FunctionSpaces.smoothSpatialGradient φ y.1‖^p.val*θ y.2
        ∂(volume.restrict D).prod (volume.restrict (Ioo s t))) = _
      rw [integral_prod_symm _ hSi]
      simp_rw [integral_mul_const]
      exact integral_const_mul _ _
    have hAEq : (∫ y : PParabolic.Space n × ℝ,
        (u y+ρ)^(-p.val)*‖G y‖^p.val*φ y.1^p.val*θ y.2 ∂μ) =
        ∫ a in Ioo s t, At a*θ a := by
      change (∫ y : PParabolic.Space n × ℝ, A y*θ y.2
        ∂(volume.restrict D).prod (volume.restrict (Ioo s t))) = _
      rw [integral_prod_symm _ hAi]
      simp_rw [integral_mul_const]
      rfl
    have hθbound : ∀ᵐ a ∂volume.restrict (Ioo s t), ‖θ a‖ ≤ 1 :=
      ae_of_all _ fun a => (Real.norm_of_nonneg (hθ01 a).1).trans_le (hθ01 a).2
    have hAtθ : Integrable (fun a => At a*θ a) (volume.restrict (Ioo s t)) :=
      hAt.mul_bdd hθ.continuous.aestronglyMeasurable hθbound
    have hθi : Integrable θ (volume.restrict (Ioo s t)) :=
      (hθ.continuous.integrableOn_Icc).mono_set Ioo_subset_Icc_self
    have hKEq : (∫ a in Ioo s t, Kbulk a*θ a) =
        ((p.val-2)/2)*(∫ a in Ioo s t, At a*θ a)-
          ((p.val-2)*C*Igrad)*(∫ a in Ioo s t, θ a) := by
      have hfun : (fun a => Kbulk a*θ a) = fun a =>
          ((p.val-2)/2)*(At a*θ a)-((p.val-2)*C*Igrad)*θ a := by
        funext a
        dsimp only [Kbulk]
        ring
      rw [hfun,integral_sub (hAtθ.const_mul _) (hθi.const_mul _),integral_const_mul,integral_const_mul]
    have hm := mul_le_mul_of_nonneg_left hsgn hp2.le
    change (p.val-2)*((1/2:ℝ)*(∫ y : PParabolic.Space n × ℝ,
      (u y+ρ)^(-p.val)*‖G y‖^p.val*φ y.1^p.val*θ y.2 ∂μ)) ≤
      (p.val-2)*((∫ y, P y ∂μ)+C*(∫ y : PParabolic.Space n × ℝ,
        ‖PParabolic.FunctionSpaces.smoothSpatialGradient φ y.1‖^p.val*θ y.2 ∂μ)) at hm
    rw [hAEq,hPEq,hSEq,mul_add] at hm
    have hcancel : (p.val-2)*((∫ a in Ioo s t, F a*deriv θ a)/(p.val-2)) =
        ∫ a in Ioo s t, F a*deriv θ a := by field_simp
    rw [hcancel] at hm
    rw [hKEq]
    nlinarith only [hm]
  have hnonProd : ∀ᵐ y ∂volume.restrict (D ×ˢ Ioo s t), 0 ≤ u y := by
    simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod] using
      hbound.mono (fun _ hy => hy.1)
  have hsnon := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.nonneg_right_l2_slice D s t hst u hnonProd hs.1
    (by simpa only [one_mul] using hs.2)
  have htnon := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.nonneg_left_l2_slice D s t hst u hnonProd ht.1
    (by simpa only [neg_one_mul,sub_eq_add_neg] using ht.2)
  have hFs : F s = ∫ x in D, (u (x,s)+ρ)^(2-p.val)*φ x^p.val := by
    apply integral_congr_ae
    filter_upwards [hsnon] with x hx
    dsimp only [c,w]
    rw [max_eq_left hx]
  have hFt : F t = ∫ x in D, (u (x,t)+ρ)^(2-p.val)*φ x^p.val := by
    apply integral_congr_ae
    filter_upwards [htnon] with x hx
    dsimp only [c,w]
    rw [max_eq_left hx]
  have hKint : (∫ a in Ioo s t, Kbulk a) =
      ((p.val-2)/2)*(∫ a in Ioo s t, At a)-(p.val-2)*C*Igrad*(t-s) := by
    rw [integral_sub (hAt.const_mul _) (integrable_const _),integral_const_mul]
    simp only [integral_const,Measure.real,Measure.restrict_apply_univ,Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_pos.mpr hst).le,smul_eq_mul]
    ring
  have hAint : (∫ y, A y ∂μ) = ∫ a in Ioo s t, At a := by
    change (∫ y, A y ∂(volume.restrict D).prod (volume.restrict (Ioo s t))) = _
    exact integral_prod_symm _ hAi
  rw [hFs,hFt,hKint,← hAint] at hend
  change (∫ x in D, (u (x,t)+ρ)^(2-p.val)*φ x^p.val)+
      ((p.val-2)/2)*(∫ y, A y ∂μ) ≤
    (∫ x in D, (u (x,s)+ρ)^(2-p.val)*φ x^p.val)+
      ((p.val-2)*C)*(t-s)*Igrad
  nlinarith only [hend]

end Wiener.LocalEnergy.Degenerate

namespace Wiener.LocalEnergy.Degenerate

/-- A bounded Sobolev profile times a fixed bounded compact Sobolev weight
is an actual Bochner Dirichlet profile, with the literal product gradient. -/
private theorem exists_compact_sobolev_product_profile
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (z : α → PParabolic.Sobolev p ho) (hz : MemLp z p.q μ)
    (b : PParabolic.Sobolev p ho) (K : Set (PParabolic.Space n)) (hK : IsCompact K) (hKD : K ⊆ D)
    (hb0 : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, x ∉ K → b.val.fst x = 0)
    (hb01 : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ b.val.fst x ∧ b.val.fst x ≤ 1)
    (B : ℝ) (_hB : 0 ≤ B)
    (hzB : ∀ᵐ t ∂μ, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, |(z t).val.fst x| ≤ B) :
    ∃ w : α → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb, MemLp w p.q μ ∧
      ∀ᵐ t ∂μ, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        (w t).scalarLp x = (z t).val.fst x*b.val.fst x ∧
        (w t).gradientLp x = b.val.fst x • (z t).val.snd x +
          (z t).val.fst x • b.val.snd x := by
  obtain ⟨F,A,hF,_hA0,hA,hagree⟩ := exists_bounded_derivative_extension
    (fun r : ℝ => r^2) (contDiff_id.pow 2) (-(B+1)) (B+1)
  have hFv (r : ℝ) (hr : r ∈ Icc (-(B+1)) (B+1)) : F r = r^2 := (hagree r hr).1
  have hFd (r : ℝ) (hr : r ∈ Icc (-(B+1)) (B+1)) : deriv F r = 2*r := by
    rw [(hagree r hr).2]
    simp
  let cp := fun t => PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.composition hb F hF hA (z t+b)
  let cm := fun t => PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.composition hb F hF hA (z t-b)
  let v := fun t => (1/4:ℝ) • (cp t-cm t)
  have hcp : MemLp cp p.q μ := PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.memLp_composition hb F hF hA (hz.add (memLp_const b))
  have hcm : MemLp cm p.q μ := PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.memLp_composition hb F hF hA (hz.sub (memLp_const b))
  have hv : MemLp v p.q μ := (hcp.sub hcm).const_smul (1/4:ℝ)
  have hvv (t : α) : (v t).val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => (1/4:ℝ)*(F ((z t).val.fst x+b.val.fst x)-F ((z t).val.fst x-b.val.fst x)) := by
    change ((1/4:ℝ) • ((cp t).val.fst-(cm t).val.fst) : Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] _
    filter_upwards [Lp.coeFn_smul (1/4:ℝ) ((cp t).val.fst-(cm t).val.fst),
      Lp.coeFn_sub (cp t).val.fst (cm t).val.fst,
      PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.composition_value_ae hb F hF hA (z t+b),
      PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.composition_value_ae hb F hF hA (z t-b),
      Lp.coeFn_add (z t).val.fst b.val.fst,Lp.coeFn_sub (z t).val.fst b.val.fst]
      with x hsm hsub hp hm hplus hminus
    rw [hsm]
    simp only [Pi.smul_apply,smul_eq_mul]
    rw [hsub]
    simp only [Pi.sub_apply]
    change (z t+b).val.fst x = (z t).val.fst x+b.val.fst x at hplus
    change (z t-b).val.fst x = (z t).val.fst x-b.val.fst x at hminus
    rw [hp,hm,hplus,hminus]
  have hvg (t : α) : (v t).val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => (1/4:ℝ) •
        (deriv F ((z t).val.fst x+b.val.fst x) • ((z t).val.snd x+b.val.snd x)-
          deriv F ((z t).val.fst x-b.val.fst x) • ((z t).val.snd x-b.val.snd x)) := by
    change ((1/4:ℝ) • ((cp t).val.snd-(cm t).val.snd) : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] _
    filter_upwards [Lp.coeFn_smul (1/4:ℝ) ((cp t).val.snd-(cm t).val.snd),
      Lp.coeFn_sub (cp t).val.snd (cm t).val.snd,
      PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.composition_gradient_ae hb F hF hA (z t+b),
      PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.composition_gradient_ae hb F hF hA (z t-b),
      Lp.coeFn_add (z t).val.fst b.val.fst,Lp.coeFn_sub (z t).val.fst b.val.fst,
      Lp.coeFn_add (z t).val.snd b.val.snd,Lp.coeFn_sub (z t).val.snd b.val.snd]
      with x hsm hsub hp hm hplus hminus hgplus hgminus
    rw [hsm]
    simp only [Pi.smul_apply]
    rw [hsub]
    simp only [Pi.sub_apply]
    change (z t+b).val.fst x = (z t).val.fst x+b.val.fst x at hplus
    change (z t-b).val.fst x = (z t).val.fst x-b.val.fst x at hminus
    change (z t+b).val.snd x = (z t).val.snd x+b.val.snd x at hgplus
    change (z t-b).val.snd x = (z t).val.snd x-b.val.snd x at hgminus
    rw [hp,hm,hplus,hminus,hgplus,hgminus]
  have hsupport (t : α) : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, x ∉ K → (v t).val.fst x = 0 := by
    filter_upwards [hvv t,hb0] with x hx hbzero hxK
    rw [hx,hbzero hxK,add_zero,sub_zero,sub_self,mul_zero]
  let wc : α → PParabolic.FunctionSpaces.ZeroTraceClass p ho := fun t =>
    ⟨(v t).val,PParabolic.Sobolev.mem_zeroTraceGraph_of_compact_ae_support p ho (v t) hK hKD (hsupport t)⟩
  have hwcsm : AEStronglyMeasurable wc μ := by
    have hvpair : AEStronglyMeasurable (fun t => (v t).val) μ :=
      continuous_subtype_val.comp_aestronglyMeasurable hv.aestronglyMeasurable
    exact (Topology.IsEmbedding.aestronglyMeasurable_comp_iff
      (f := wc) (g := (Subtype.val : PParabolic.FunctionSpaces.ZeroTraceClass p ho → PParabolic.FunctionSpaces.SobolevLpPair p D))
      Topology.IsEmbedding.subtypeVal).mp hvpair
  have hwc : MemLp wc p.q μ := hv.congr_norm hwcsm (ae_of_all _ fun _ => rfl)
  let w := fun t => (PParabolic.FunctionSpaces.DirichletSpace.classContinuousLinearEquiv
    (hn := hn) (p := p) (ho := ho) (hb := hb)).symm (wc t)
  have hw : MemLp w p.q μ := hwc.continuousLinearMap_comp
    (PParabolic.FunctionSpaces.DirichletSpace.classContinuousLinearEquiv (hn := hn) (p := p) (ho := ho) (hb := hb)).symm.toContinuousLinearMap
  refine ⟨w,hw,?_⟩
  filter_upwards [hzB] with t ht
  filter_upwards [hvv t,hvg t,hb01,ht] with x hxv hxg hbx hzx
  have hplus : (z t).val.fst x+b.val.fst x ∈ Icc (-(B+1)) (B+1) := by
    rcases abs_le.mp hzx with ⟨hl,hu⟩
    constructor <;> linarith only [hl,hu,hbx.1,hbx.2,_hB]
  have hminus : (z t).val.fst x-b.val.fst x ∈ Icc (-(B+1)) (B+1) := by
    rcases abs_le.mp hzx with ⟨hl,hu⟩
    constructor <;> linarith only [hl,hu,hbx.1,hbx.2,_hB]
  constructor
  · change (v t).val.fst x = _
    rw [hxv,hFv _ hplus,hFv _ hminus]
    ring
  · change (v t).val.snd x = _
    rw [hxg,hFd _ hplus,hFd _ hminus]
    apply PiLp.ext
    intro i
    simp only [PiLp.smul_apply,PiLp.add_apply,PiLp.sub_apply,smul_eq_mul]
    ring

end Wiener.LocalEnergy.Degenerate

namespace Wiener.LocalEnergy.Degenerate

/-- The exact regularized negative-power test for a compact Sobolev weight
is constructed on the original Raw carrier, including its Bochner class and
both literal physical product-gradient terms. -/
private theorem raw_negative_power_sobolev_dirichlet_tests
    {n : ℕ} (hn : 2 ≤ n) {p : PParabolic.Exponent} (hp : 2 < p.val)
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.IsWeakSupersolutionWith p U u G)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hcD : IsCompact (closure D))
    (s t : ℝ) (hst : s < t) (hQ : closure D ×ˢ Icc s t ⊆ U)
    (hnon : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t, 0 ≤ u y)
    (ψ : PParabolic.Sobolev p ho) (K : Set (PParabolic.Space n)) (hK : IsCompact K) (hKD : K ⊆ D)
    (hψs : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, x ∉ K → ψ.val.fst x = 0)
    (hψ01 : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ ψ.val.fst x ∧ ψ.val.fst x ≤ 1)
    (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ w : PParabolic.FunctionSpaces.Evolution.Time s t → PParabolic.FunctionSpaces.DirichletSpace hn p ho (hcD.isBounded.subset subset_closure),
      MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure s t) ∧
      ∀ᵐ a ∂PParabolic.FunctionSpaces.Evolution.timeMeasure s t, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        (w a).scalarLp x = (u (x,a.val)+ρ)^(1-p.val)*(ψ.val.fst x)^p.val ∧
        (w a).gradientLp x =
          ((1-p.val)*(u (x,a.val)+ρ)^(-p.val)*(ψ.val.fst x)^p.val) • G (x,a.val) +
          (p.val*(u (x,a.val)+ρ)^(1-p.val)*(ψ.val.fst x)^(p.val-1)) • ψ.val.snd x := by
  let hb : Bornology.IsBounded D := hcD.isBounded.subset subset_closure
  have hE := hu.1.2.2 D ho hcD s t hst hQ
  obtain ⟨z0,hz0,hshare0⟩ := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.exists_profile (h := hE) ho hb)
  let z : PParabolic.FunctionSpaces.Evolution.Time s t → PParabolic.Sobolev p ho := fun a => z0 a.val
  have hz : MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure s t) := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.memLp_on_time hz0
  have hshare : ∀ᵐ a ∂PParabolic.FunctionSpaces.Evolution.timeMeasure s t,
      ((z a).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => u (x,a.val)) ∧
      ((z a).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => G (x,a.val)) :=
    (ae_restrict_iff_subtype measurableSet_Ioo).mp hshare0
  have hnonT : ∀ᵐ a ∂PParabolic.FunctionSpaces.Evolution.timeMeasure s t, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ u (x,a.val) :=
    (ae_restrict_iff_subtype measurableSet_Ioo).mp (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hnon)
  obtain ⟨J,N,A,_hJ,hN,_hmono,_hconv,_hA0,hA,_hneg,hagree⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_negative_power_convex_extension p.val ρ hp hρ
  let F : ℝ → ℝ := fun r => -N r
  have hF : ContDiff ℝ 1 F := hN.neg
  have hFd (r : ℝ) : deriv F r = -deriv N r :=
    ((hN.differentiable (by norm_num) r).hasDerivAt.neg).deriv
  have hFA : ∀ r, |deriv F r| ≤ A := by intro r; rw [hFd,abs_neg]; exact hA r
  have hFval (r : ℝ) (hr : 0 ≤ r) : F r = (r+ρ)^(1-p.val) := by
    dsimp only [F]
    rw [(hagree r hr).2.1,neg_neg]
  have hFder (r : ℝ) (hr : 0 ≤ r) : deriv F r = (1-p.val)*(r+ρ)^(-p.val) := by
    rw [hFd,(hagree r hr).2.2]
    ring
  let az := fun a => PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.composition hb F hF hFA (z a)
  have haz : MemLp az p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure s t) :=
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.memLp_composition hb F hF hFA hz
  have hazB : ∀ᵐ a ∂PParabolic.FunctionSpaces.Evolution.timeMeasure s t, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      |(az a).val.fst x| ≤ ρ^(1-p.val) := by
    filter_upwards [hshare,hnonT] with a ha hna
    filter_upwards [PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.composition_value_ae hb F hF hFA (z a),ha.1,hna]
      with x hx hv hnux
    rw [hx,hv,hFval _ hnux,abs_of_pos (Real.rpow_pos_of_pos (add_pos_of_nonneg_of_pos hnux hρ) _)]
    exact Real.rpow_le_rpow_of_nonpos hρ (le_add_of_nonneg_left hnux) (by linarith only [hp])
  have hpow : ContDiff ℝ 1 (fun r : ℝ => r^p.val) :=
    (contDiff_id : ContDiff ℝ 1 (fun r : ℝ => r)).rpow_const_of_le (by simpa using p.one_lt.le)
  obtain ⟨P,B,hP,_hB0,hB,hPagree⟩ := exists_bounded_derivative_extension
    (fun r : ℝ => r^p.val) hpow 0 1
  have hPd (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) : deriv P r = p.val*r^(p.val-1) := by
    rw [(hPagree r hr).2]
    simpa only [id_eq,one_mul] using
      ((hasDerivAt_id r).rpow_const (p := p.val) (Or.inr p.one_lt.le)).deriv
  let b := PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.composition hb P hP hB ψ
  have hbval : b.val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => (ψ.val.fst x)^p.val := by
    filter_upwards [PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.composition_value_ae hb P hP hB ψ,hψ01] with x hx hr
    exact hx.trans (hPagree _ hr).1
  have hbgrad : b.val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => (p.val*(ψ.val.fst x)^(p.val-1)) • ψ.val.snd x := by
    filter_upwards [PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.composition_gradient_ae hb P hP hB ψ,hψ01] with x hx hr
    rw [hx,hPd _ hr]
  have hbs : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, x ∉ K → b.val.fst x = 0 := by
    filter_upwards [hbval,hψs] with x hx hs hxK
    rw [hx,hs hxK,Real.zero_rpow p.pos.ne']
  have hb01 : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ b.val.fst x ∧ b.val.fst x ≤ 1 := by
    filter_upwards [hbval,hψ01] with x hx hr
    rw [hx]
    exact ⟨Real.rpow_nonneg hr.1 _,Real.rpow_le_one hr.1 hr.2 p.pos.le⟩
  obtain ⟨w,hw,hproduct⟩ := exists_compact_sobolev_product_profile hn p ho hb az haz b K hK hKD
    hbs hb01 (ρ^(1-p.val)) (Real.rpow_pos_of_pos hρ _).le hazB
  refine ⟨w,hw,?_⟩
  filter_upwards [hproduct,hshare,hnonT] with a ha hshareA hnA
  filter_upwards [ha,hbval,hbgrad,
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.composition_value_ae hb F hF hFA (z a),
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.composition_gradient_ae hb F hF hFA (z a),
    hshareA.1,hshareA.2,hnA] with x hx hbv hbg hav hag huv hug hnux
  constructor
  · rw [hx.1,hav,hbv,huv,hFval _ hnux]
  · rw [hx.2,hbv,hbg,hav,hag,huv,hug,hFval _ hnux,hFder _ hnux,smul_smul,smul_smul]
    congr 1 <;> congr 1 <;> ring

end Wiener.LocalEnergy.Degenerate

namespace Wiener.LocalEnergy.Degenerate

/-- Homogeneous smooth retained energy has no imposed cutoff height bound. -/
private theorem exists_raw_nonneg_smooth_negative_power_retained_endpoint_constant
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (U : Set (PParabolic.Space n × ℝ))
      (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p U u G →
      ∀ (D : Set (PParabolic.Space n)) (_hD : IsOpen D), IsCompact (closure D) →
      ∀ s t : ℝ, s < t → closure D ×ˢ Icc s t ⊆ U →
      ∀ M : ℝ, (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t, 0 ≤ u y ∧ u y ≤ M) →
      ∀ ρ : ℝ, 0 < ρ → ∀ φ : PParabolic.Space n → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ D →
      (∀ x, 0 ≤ φ x) →
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice D u s 1 → PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice D u t (-1) →
      (∫ x in D, (u (x,t)+ρ)^(2-p.val)*φ x^p.val)+
        ((p.val-2)/2)*(∫ y : PParabolic.Space n × ℝ,
          (u y+ρ)^(-p.val)*‖G y‖^p.val*φ y.1^p.val ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t) ≤
        (∫ x in D, (u (x,s)+ρ)^(2-p.val)*φ x^p.val)+
          C*(t-s)*(∫ x in D, ‖PParabolic.FunctionSpaces.smoothSpatialGradient φ x‖^p.val) := by
  obtain ⟨C,hC,henergy⟩ := exists_raw_smooth_negative_power_retained_endpoint_constant p hp
  refine ⟨C,hC,?_⟩
  intro n U u G hu D hD hcD s t hst hQ M hbound ρ hρ φ hφ hcφ hsφ hφ0 hs ht
  obtain ⟨Mφ,hMφ⟩ := hφ.continuous.norm.bddAbove_range_of_hasCompactSupport hcφ.norm
  let b : ℝ := max 1 Mφ
  have hbpos : 0 < b := zero_lt_one.trans_le (le_max_left _ _)
  let χ : PParabolic.Space n → ℝ := fun x => b⁻¹*φ x
  have hχ : ContDiff ℝ (⊤ : ℕ∞) χ := contDiff_const.mul hφ
  have hcχ : HasCompactSupport χ := hcφ.mul_left
  have hsχ : tsupport χ ⊆ D := tsupport_mul_subset_right.trans hsφ
  have hχ0 (x : PParabolic.Space n) : 0 ≤ χ x := mul_nonneg (inv_nonneg.mpr hbpos.le) (hφ0 x)
  have hχ1 (x : PParabolic.Space n) : χ x ≤ 1 := by
    have hx : φ x ≤ b := (le_abs_self _).trans ((hMφ (mem_range_self x)).trans (le_max_right _ _))
    change b⁻¹*φ x ≤ 1
    rw [inv_mul_le_iff₀ hbpos,mul_one]
    exact hx
  have he := henergy n U u G hu D hD hcD s t hst hQ M hbound ρ hρ χ hχ hcχ hsχ
    (fun x => ⟨hχ0 x,hχ1 x⟩) hs ht
  have hbp : 0 < b^p.val := Real.rpow_pos_of_pos hbpos _
  have hprod : b^p.val*(b⁻¹)^p.val = 1 := by
    rw [← Real.mul_rpow hbpos.le (inv_nonneg.mpr hbpos.le),mul_inv_cancel₀ hbpos.ne',Real.one_rpow]
  have hscale (x : PParabolic.Space n) : b^p.val*(χ x)^p.val = φ x^p.val := by
    dsimp only [χ]
    rw [Real.mul_rpow (inv_nonneg.mpr hbpos.le) (hφ0 x),← mul_assoc,hprod,one_mul]
  have hvalInt (a : ℝ) :
      b^p.val*(∫ x in D, (u (x,a)+ρ)^(2-p.val)*χ x^p.val) =
        ∫ x in D, (u (x,a)+ρ)^(2-p.val)*φ x^p.val := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    rw [mul_left_comm (b^p.val),hscale]
  have hgrad (x : PParabolic.Space n) : b^p.val*‖PParabolic.FunctionSpaces.smoothSpatialGradient χ x‖^p.val =
      ‖PParabolic.FunctionSpaces.smoothSpatialGradient φ x‖^p.val := by
    rw [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.smoothSpatialGradient_const_mul hφ,norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hbpos.le),
      Real.mul_rpow (inv_nonneg.mpr hbpos.le) (norm_nonneg _),← mul_assoc,hprod,one_mul]
  have hgradInt : b^p.val*(∫ x in D, ‖PParabolic.FunctionSpaces.smoothSpatialGradient χ x‖^p.val) =
      ∫ x in D, ‖PParabolic.FunctionSpaces.smoothSpatialGradient φ x‖^p.val := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ hgrad)
  have hbulkInt : b^p.val*(∫ y : PParabolic.Space n × ℝ,
      (u y+ρ)^(-p.val)*‖G y‖^p.val*χ y.1^p.val ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t) =
      ∫ y : PParabolic.Space n × ℝ, (u y+ρ)^(-p.val)*‖G y‖^p.val*φ y.1^p.val ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    calc
      _ = ((u y+ρ)^(-p.val)*‖G y‖^p.val)*(b^p.val*χ y.1^p.val) := by ring
      _ = _ := by rw [hscale]
  have hm := mul_le_mul_of_nonneg_left he hbp.le
  rw [mul_add,mul_add,hvalInt t,hvalInt s] at hm
  calc
    _ = (∫ x in D, (u (x,t)+ρ)^(2-p.val)*φ x^p.val)+
        b^p.val*(((p.val-2)/2)*(∫ y : PParabolic.Space n × ℝ,
          (u y+ρ)^(-p.val)*‖G y‖^p.val*χ y.1^p.val ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t)) := by
      rw [← hbulkInt]
      ring
    _ ≤ _ := hm
    _ = _ := by
      rw [← hgradInt]
      ring


/-- Fixed positive regularization makes every finite Sobolev-weight moment
integrable on the original spatial measure. -/
private theorem integrable_regularized_negative_moment {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (p : PParabolic.Exponent) (hp : 2 < p.val) (v w : α → ℝ)
    (hv : AEStronglyMeasurable v μ) (hn : ∀ᵐ x ∂μ, 0 ≤ v x)
    (hw : MemLp w p.q μ) (hw0 : ∀ᵐ x ∂μ, 0 ≤ w x)
    (ρ : ℝ) (hρ : 0 < ρ) :
    Integrable (fun x => (v x+ρ)^(2-p.val)*(w x)^p.val) μ := by
  have hi : Integrable (fun x => ‖w x‖^p.val) μ := by
    simpa only [PParabolic.Exponent.q_toReal] using hw.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
  have hwm : AEStronglyMeasurable (fun x => (v x+ρ)^(2-p.val)) μ :=
    ((hv.add_const ρ).aemeasurable.pow_const _).aestronglyMeasurable
  have hwb : ∀ᵐ x ∂μ, ‖(v x+ρ)^(2-p.val)‖ ≤ ρ^(2-p.val) := by
    filter_upwards [hn] with x hx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (add_nonneg hx hρ.le) _)]
    exact Real.rpow_le_rpow_of_nonpos hρ (le_add_of_nonneg_left hx) (sub_nonpos.mpr hp.le)
  apply (hi.bdd_mul hwm hwb).congr
  filter_upwards [hw0] with x hx
  rw [Real.norm_of_nonneg hx]

/-- Fatou transfers retained energy when the endpoint and error terms
converge, allowing only a lower bound for the bulk limit. -/
private theorem retained_energy_of_ae_limit {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : ℕ → α → ℝ≥0∞) (g : α → ℝ≥0∞)
    (hf : ∀ j, AEMeasurable (f j) μ)
    (hfg : ∀ᵐ x ∂μ, Tendsto (fun j => f j x) atTop (𝓝 (g x)))
    (E R : ℕ → ℝ≥0∞) (e r : ℝ≥0∞)
    (hE : Tendsto E atTop (𝓝 e)) (hR : Tendsto R atTop (𝓝 r))
    (hbound : ∀ᶠ j in atTop, E j+(∫⁻ x, f j x ∂μ) ≤ R j) :
    e+(∫⁻ x, g x ∂μ) ≤ r := by
  have hfatou : (∫⁻ x, g x ∂μ) ≤ liminf (fun j => ∫⁻ x, f j x ∂μ) atTop := by
    calc
      _ = ∫⁻ x, liminf (fun j => f j x) atTop ∂μ :=
        lintegral_congr_ae (hfg.mono fun _ hx => hx.liminf_eq.symm)
      _ ≤ _ := lintegral_liminf_le' hf
  calc
    _ ≤ liminf E atTop+liminf (fun j => ∫⁻ x, f j x ∂μ) atTop := by
      rw [hE.liminf_eq]
      exact add_le_add le_rfl hfatou
    _ ≤ liminf (fun j => E j+∫⁻ x, f j x ∂μ) atTop :=
      PParabolic.Regularity.Internal.LocalEnergy.Power.le_liminf_add_ennreal_source _ _
    _ ≤ liminf R atTop := liminf_le_liminf hbound
    _ = r := hR.liminf_eq

/-- A bounded nonnegative multiplier also retains integrability of the
regularized principal energy, without a unit-height restriction. -/
private theorem integrable_negative_power_gradient_bounded {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} (p : PParabolic.Exponent)
    {v φ : α → ℝ} {G : α → E} {ρ B : ℝ} (hρ : 0 < ρ)
    (hv : AEStronglyMeasurable v μ) (hG : MemLp G p.q μ)
    (hφ : AEStronglyMeasurable φ μ) (hvρ : ∀ᵐ y ∂μ, ρ ≤ v y)
    (hφ0 : ∀ᵐ y ∂μ, 0 ≤ φ y) (hφB : ∀ᵐ y ∂μ, φ y ≤ B) (_hB : 0 ≤ B) :
    Integrable (fun y => v y^(-p.val)*‖G y‖^p.val*φ y^p.val) μ := by
  have hi : Integrable (fun y => ‖G y‖^p.val) μ := by
    simpa only [PParabolic.Exponent.q_toReal] using hG.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
  have hvm := (hv.aemeasurable.pow_const (-p.val)).aestronglyMeasurable
  have hpm := (hφ.aemeasurable.pow_const p.val).aestronglyMeasurable
  have hw : ∀ᵐ y ∂μ, ‖v y^(-p.val)*φ y^p.val‖ ≤ ρ^(-p.val)*B^p.val := by
    filter_upwards [hvρ,hφ0,hφB] with y hy h0 h1
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (hρ.le.trans hy) _)
      (Real.rpow_nonneg h0 _))]
    exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hρ hy (neg_nonpos.mpr p.pos.le))
      (Real.rpow_le_rpow h0 h1 p.pos.le) (Real.rpow_nonneg h0 _) (Real.rpow_nonneg hρ.le _)
  apply (hi.mul_bdd (hvm.mul hpm) hw).congr
  filter_upwards with y
  dsimp only [Pi.mul_apply]
  ring

/-- The retained endpoint estimate passes to the actual compact Sobolev
weight. Its bulk energy is a lintegral; Fatou does not assume finite energy
for the limiting weight. -/
private theorem exists_raw_sobolev_negative_power_retained_endpoint_constant
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (U : Set (PParabolic.Space n × ℝ))
      (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p U u G →
      ∀ (D : Set (PParabolic.Space n)) (hD : IsOpen D), IsCompact (closure D) →
      ∀ s t : ℝ, s < t → closure D ×ˢ Icc s t ⊆ U →
      ∀ M : ℝ, (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t, 0 ≤ u y ∧ u y ≤ M) →
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice D u s 1 → PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice D u t (-1) →
      ∀ (z : PParabolic.Sobolev p hD) (K : Set (PParabolic.Space n)), IsCompact K → K ⊆ D →
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, x ∉ K → z.val.fst x = 0) →
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ z.val.fst x) →
      ∀ ρ : ℝ, 0 < ρ →
      (∫⁻ x, ENNReal.ofReal ((u (x,t)+ρ)^(2-p.val)*(z.val.fst x)^p.val) ∂PParabolic.FunctionSpaces.spatialMeasure D)+
        ENNReal.ofReal ((p.val-2)/2)*(∫⁻ y : PParabolic.Space n × ℝ,
          ENNReal.ofReal ((u y+ρ)^(-p.val)*‖G y‖^p.val*(z.val.fst y.1)^p.val)
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t) ≤
      (∫⁻ x, ENNReal.ofReal ((u (x,s)+ρ)^(2-p.val)*(z.val.fst x)^p.val) ∂PParabolic.FunctionSpaces.spatialMeasure D)+
        ENNReal.ofReal (C*(t-s))*(∫⁻ x, ENNReal.ofReal (‖z.val.snd x‖^p.val) ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
  obtain ⟨C,hC,henergy⟩ := exists_raw_nonneg_smooth_negative_power_retained_endpoint_constant p hp
  refine ⟨C,hC,?_⟩
  intro n U u G hu D hD hcD s t hst hQ M hbound hs ht z K hK hKD hsupport hz0 ρ hρ
  have hnonProd : ∀ᵐ y ∂volume.restrict (D ×ˢ Ioo s t), 0 ≤ u y := by
    simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod] using
      hbound.mono (fun _ hy => hy.1)
  have hsnon := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.nonneg_right_l2_slice D s t hst u hnonProd hs.1
    (by simpa only [one_mul] using hs.2)
  have htnon := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.nonneg_left_l2_slice D s t hst u hnonProd ht.1
    (by simpa only [neg_one_mul,sub_eq_add_neg] using ht.2)
  obtain ⟨φ,hφ,hv,hg⟩ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_nonneg_compact_sobolev_approximation p hD z hK hKD hsupport hz0
  have hφLp (j : ℕ) : MemLp (φ j) p.q (PParabolic.FunctionSpaces.spatialMeasure D) :=
    ((hφ j).1.continuous.memLp_of_hasCompactSupport (hφ j).2.1).restrict D
  have hgradLp (j : ℕ) : MemLp (PParabolic.FunctionSpaces.smoothSpatialGradient (φ j)) p.q (PParabolic.FunctionSpaces.spatialMeasure D) :=
    PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p (hφ j).1 (hφ j).2.1
  have hweight (a : ℝ)
      (hm : AEStronglyMeasurable (fun x => u (x,a)) (PParabolic.FunctionSpaces.spatialMeasure D))
      (hn : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ u (x,a)) :
      AEStronglyMeasurable (fun x => (u (x,a)+ρ)^(2-p.val)) (PParabolic.FunctionSpaces.spatialMeasure D) ∧
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ (u (x,a)+ρ)^(2-p.val) ∧
        (u (x,a)+ρ)^(2-p.val) ≤ ρ^(2-p.val) := by
    refine ⟨((hm.add_const ρ).aemeasurable.pow_const _).aestronglyMeasurable,?_⟩
    filter_upwards [hn] with x hx
    exact ⟨Real.rpow_nonneg (add_nonneg hx hρ.le) _,
      Real.rpow_le_rpow_of_nonpos hρ (le_add_of_nonneg_left hx) (sub_nonpos.mpr hp.le)⟩
  have hI (a : ℝ)
      (hm : AEStronglyMeasurable (fun x => u (x,a)) (PParabolic.FunctionSpaces.spatialMeasure D))
      (hn : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ u (x,a)) :
      Integrable (fun x => (u (x,a)+ρ)^(2-p.val)*(z.val.fst x)^p.val) (PParabolic.FunctionSpaces.spatialMeasure D) := by
    have hi : Integrable (fun x => ‖z.val.fst x‖^p.val) (PParabolic.FunctionSpaces.spatialMeasure D) := by
      simpa only [PParabolic.Exponent.q_toReal] using
        (Lp.memLp z.val.fst).integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
    have hwB : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, ‖(u (x,a)+ρ)^(2-p.val)‖ ≤ ρ^(2-p.val) := by
      filter_upwards [(hweight a hm hn).2] with x hx
      simpa only [Real.norm_of_nonneg hx.1] using hx.2
    apply (hi.bdd_mul (hweight a hm hn).1 hwB).congr
    filter_upwards [hz0] with x hx
    rw [Real.norm_of_nonneg hx]
  have hE (a : ℝ)
      (hm : AEStronglyMeasurable (fun x => u (x,a)) (PParabolic.FunctionSpaces.spatialMeasure D))
      (hn : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ u (x,a)) :
      Tendsto (fun j => ∫ x, (u (x,a)+ρ)^(2-p.val)*(φ j x)^p.val ∂PParabolic.FunctionSpaces.spatialMeasure D)
        atTop (𝓝 (∫ x, (u (x,a)+ρ)^(2-p.val)*(z.val.fst x)^p.val ∂PParabolic.FunctionSpaces.spatialMeasure D)) := by
    have hwt := hweight a hm hn
    have hh := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.tendsto_weighted_norm_rpow_integral (Fact.out : 1 ≤ p.q) p.q_lt_top.ne
      hwt.1 (hwt.2.mono fun _ hx => hx.1) (hwt.2.mono fun _ hx => hx.2)
      hφLp (Lp.memLp z.val.fst) hv
    simp only [PParabolic.Exponent.q_toReal] at hh
    have heq : (∫ x, (u (x,a)+ρ)^(2-p.val)*‖z.val.fst x‖^p.val ∂PParabolic.FunctionSpaces.spatialMeasure D) =
        ∫ x, (u (x,a)+ρ)^(2-p.val)*(z.val.fst x)^p.val ∂PParabolic.FunctionSpaces.spatialMeasure D := by
      apply integral_congr_ae
      filter_upwards [hz0] with x hx
      rw [Real.norm_of_nonneg hx]
    rw [heq] at hh
    apply hh.congr
    intro j
    apply integral_congr_ae
    filter_upwards with x
    rw [Real.norm_of_nonneg ((hφ j).2.2.2 x)]
  have hgrad : Tendsto (fun j => ∫ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient (φ j) x‖^p.val ∂PParabolic.FunctionSpaces.spatialMeasure D)
      atTop (𝓝 (∫ x, ‖z.val.snd x‖^p.val ∂PParabolic.FunctionSpaces.spatialMeasure D)) := by
    have hh := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.tendsto_weighted_norm_rpow_integral (Fact.out : 1 ≤ p.q) p.q_lt_top.ne
      (w := fun _ : PParabolic.Space n => 1) (B := 1) aestronglyMeasurable_const
      (ae_of_all _ fun _ => zero_le_one) (ae_of_all _ fun _ => le_rfl)
      hgradLp (Lp.memLp z.val.snd) hg
    simpa only [PParabolic.Exponent.q_toReal,one_mul] using hh

  have hfinite : volume D ≠ (∞ : ℝ≥0∞) := hcD.isBounded.subset subset_closure |>.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hfinite
  let : IsFiniteMeasure (volume.restrict (Ioo s t)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hdata := hu.1.2.2 D hD hcD s t hst hQ
  have hpn : 0 ≤ (p.val-2)/2 := by linarith only [hp]
  have hcn : 0 ≤ C*(t-s) := mul_nonneg hC.le (sub_nonneg.mpr hst.le)
  have hnon (a : ℝ) (hn : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ u (x,a))
      (v : PParabolic.Space n → ℝ) (hv0 : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ v x) :
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ (u (x,a)+ρ)^(2-p.val)*v x^p.val := by
    filter_upwards [hn,hv0] with x hx hvx
    exact mul_nonneg (Real.rpow_nonneg (add_nonneg hx hρ.le) _) (Real.rpow_nonneg hvx _)
  have hconv := tendstoInMeasure_of_tendsto_eLpNorm p.q_ne_zero hv
  obtain ⟨σ,hσ,hσae⟩ := hconv.exists_seq_tendsto_ae
  have hprod : ∀ᵐ y : PParabolic.Space n × ℝ ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t,
      Tendsto (fun j => φ (σ j) y.1) atTop (𝓝 (z.val.fst y.1)) :=
    (Measure.quasiMeasurePreserving_fst (μ := PParabolic.FunctionSpaces.spatialMeasure D)
      (ν := volume.restrict (Ioo s t))).ae hσae
  let f := fun j (y : PParabolic.Space n × ℝ) => ENNReal.ofReal ((p.val-2)/2)*
    ENNReal.ofReal ((u y+ρ)^(-p.val)*‖G y‖^p.val*(φ (σ j) y.1)^p.val)
  let g := fun y : PParabolic.Space n × ℝ => ENNReal.ofReal ((p.val-2)/2)*
    ENNReal.ofReal ((u y+ρ)^(-p.val)*‖G y‖^p.val*(z.val.fst y.1)^p.val)
  have hfm (j : ℕ) : AEMeasurable (f j) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t) := by
    exact aemeasurable_const.mul (((hdata.value_memLp.aestronglyMeasurable.aemeasurable.add_const ρ).pow_const _ |>.mul
      (hdata.gradient_memLp.aestronglyMeasurable.norm.aemeasurable.pow_const _)).mul
      (((hφ (σ j)).1.continuous.comp continuous_fst).aemeasurable.pow_const _)).ennreal_ofReal
  have hfg : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t,
      Tendsto (fun j => f j y) atTop (𝓝 (g y)) := by
    filter_upwards [hprod] with y hy
    exact ENNReal.Tendsto.const_mul
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_const_nhds.mul (hy.rpow_const (Or.inr p.pos.le))))
      (Or.inr ENNReal.ofReal_ne_top)
  have hsEq := ofReal_integral_eq_lintegral_ofReal (hI s hs.1.aestronglyMeasurable hsnon) (hnon s hsnon _ hz0)
  have htEq := ofReal_integral_eq_lintegral_ofReal (hI t ht.1.aestronglyMeasurable htnon) (hnon t htnon _ hz0)
  have hgI : Integrable (fun x => ‖z.val.snd x‖^p.val) (PParabolic.FunctionSpaces.spatialMeasure D) := by
    simpa only [PParabolic.Exponent.q_toReal] using
      (Lp.memLp z.val.snd).integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
  have hgEq := ofReal_integral_eq_lintegral_ofReal hgI
    (ae_of_all _ fun x => Real.rpow_nonneg (norm_nonneg (z.val.snd x)) _)
  have herr : 0 ≤ C*(t-s)*(∫ x, ‖z.val.snd x‖^p.val ∂PParabolic.FunctionSpaces.spatialMeasure D) :=
    mul_nonneg hcn (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _)
  have hlim := retained_energy_of_ae_limit (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t) f g hfm hfg
    (fun j => ENNReal.ofReal (∫ x, (u (x,t)+ρ)^(2-p.val)*(φ (σ j) x)^p.val ∂PParabolic.FunctionSpaces.spatialMeasure D))
    (fun j => ENNReal.ofReal ((∫ x, (u (x,s)+ρ)^(2-p.val)*(φ (σ j) x)^p.val ∂PParabolic.FunctionSpaces.spatialMeasure D)+
      C*(t-s)*(∫ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient (φ (σ j)) x‖^p.val ∂PParabolic.FunctionSpaces.spatialMeasure D)))
    _ _
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((hE t ht.1.aestronglyMeasurable htnon).comp hσ.tendsto_atTop))
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (((hE s hs.1.aestronglyMeasurable hsnon).add (hgrad.const_mul (C*(t-s)))).comp hσ.tendsto_atTop))
    (Eventually.of_forall fun j => by
      obtain ⟨B,hB⟩ := (hφ (σ j)).1.continuous.norm.bddAbove_range_of_hasCompactSupport
        (hφ (σ j)).2.1.norm
      have hBB : 0 ≤ max 0 B := le_max_left _ _
      have hbulk := integrable_negative_power_gradient_bounded p hρ
        (hdata.value_memLp.aestronglyMeasurable.add_const ρ) hdata.gradient_memLp
        ((hφ (σ j)).1.continuous.comp continuous_fst).aestronglyMeasurable
        (hbound.mono fun _ hy => le_add_of_nonneg_left hy.1)
        (ae_of_all _ fun y => (hφ (σ j)).2.2.2 y.1)
        (ae_of_all _ fun y => (le_abs_self _).trans ((hB (mem_range_self y.1)).trans (le_max_right _ _))) hBB
      have hbulk0 : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t,
          0 ≤ (u y+ρ)^(-p.val)*‖G y‖^p.val*(φ (σ j) y.1)^p.val := by
        filter_upwards [hbound] with y hy
        exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (add_nonneg hy.1 hρ.le) _)
          (Real.rpow_nonneg (norm_nonneg _) _)) (Real.rpow_nonneg ((hφ (σ j)).2.2.2 y.1) _)
      simp only [Function.comp_apply] at hbulk
      have hbEq := ofReal_integral_eq_lintegral_ofReal hbulk hbulk0
      have hbNon := integral_nonneg_of_ae hbulk0
      have htNon := integral_nonneg_of_ae (hnon t htnon _ (ae_of_all _ (hφ (σ j)).2.2.2))
      have hh := ENNReal.ofReal_le_ofReal
        (henergy n U u G hu D hD hcD s t hst hQ M hbound ρ hρ (φ (σ j))
          (hφ (σ j)).1 (hφ (σ j)).2.1 (hφ (σ j)).2.2.1 (hφ (σ j)).2.2.2 hs ht)
      rw [ENNReal.ofReal_add htNon (mul_nonneg hpn hbNon),ENNReal.ofReal_mul hpn,hbEq] at hh
      simpa only [f,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] using hh)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hlim
  rw [htEq,ENNReal.ofReal_add (integral_nonneg_of_ae (hnon s hsnon _ hz0)) herr,
    hsEq,ENNReal.ofReal_mul hcn,hgEq] at hlim
  exact hlim

/-- Centered strong averages control both original one-sided collars. -/
private theorem one_sided_averages_of_centered (f : ℝ → ℝ≥0∞) (t : ℝ)
    (hf : Tendsto (fun h : ℝ => ENNReal.ofReal ((2*h)⁻¹)*
      ∫⁻ s in Ioo (t-h) (t+h), f s) (𝓝[>] 0) (𝓝 0)) :
    (Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹*∫⁻ a in Ioo 0 h, f (t+a))
      (𝓝[>] 0) (𝓝 0)) ∧
    (Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹*∫⁻ a in Ioo 0 h, f (t-a))
      (𝓝[>] 0) (𝓝 0)) := by
  have hbound := ENNReal.Tendsto.const_mul (a := 2) hf (Or.inr (by norm_num))
  simp only [mul_zero] at hbound
  have hfactor (h : ℝ) (hh : 0 < h) :
      ENNReal.ofReal h⁻¹ = 2*ENNReal.ofReal ((2*h)⁻¹) := by
    rw [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
    congr 1
    field_simp
  constructor
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
      (Eventually.of_forall fun _ => bot_le)
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hr := (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measurePreserving_right_collar t (t+h)).lintegral_comp_emb
      (Homeomorph.addLeft t).measurableEmbedding f
    simp only [add_sub_cancel_left] at hr
    rw [hr,hfactor h hh,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ bot_le
    apply mul_le_mul_of_nonneg_left _ bot_le
    exact lintegral_mono_set (by
      intro a ha
      exact ⟨by linarith only [ha.1,show 0<h from hh],ha.2⟩)
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
      (Eventually.of_forall fun _ => bot_le)
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hl := (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measurePreserving_left_collar (t-h) t).lintegral_comp_emb
      (Homeomorph.subLeft t).measurableEmbedding f
    simp only [sub_sub_cancel] at hl
    rw [hl,hfactor h hh,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ bot_le
    apply mul_le_mul_of_nonneg_left _ bot_le
    exact lintegral_mono_set (by
      intro a ha
      exact ⟨ha.1,by linarith only [ha.2,show 0<h from hh]⟩)

/-- Product L2 data have both one-sided strong L2 Lebesgue slices almost
at every time. This uses the original product representative. -/
private theorem ae_two_sided_l2_lebesgue_slice {n : ℕ} (D : Set (PParabolic.Space n))
    (hDf : volume D < (∞ : ℝ≥0∞)) (a b : ℝ) (u : PParabolic.Space n × ℝ → ℝ)
    (hu : MemLp u 2 (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)) :
    ∀ᵐ t ∂volume.restrict (Ioo a b),
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice D u t 1 ∧ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice D u t (-1) := by
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hDf.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let two : PParabolic.Exponent := ⟨2,by norm_num⟩
  have htwo : two.q = 2 := by norm_num [two,PParabolic.Exponent.q]
  have hu' : MemLp u two.q ((volume.restrict D).prod (volume.restrict (Ioo a b))) := by
    simpa only [htwo,PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure] using hu
  obtain ⟨F,hF,hsec⟩ := PParabolic.Analysis.Internal.exists_lp_sections two u hu'
  let V := (Ioo a b).indicator F
  have hV : Integrable V volume :=
    (integrable_indicator_iff measurableSet_Ioo).mpr (hF.integrable (by norm_num [htwo]))
  have hdiff := (IsUnifLocDoublingMeasure.vitaliFamily volume 0).ae_tendsto_lintegral_enorm_sub_div_of_integrable hV
  filter_upwards [ae_restrict_of_ae hdiff,hsec,ae_restrict_mem measurableSet_Ioo]
    with t ht hft hti
  have hballs := IsUnifLocDoublingMeasure.tendsto_closedBall_filterAt volume
    (fun _ : ℝ => t) id tendsto_id (K := 0) (x := t) (by
      filter_upwards [] with h
      simp only [zero_mul,Metric.mem_closedBall,dist_self,le_refl])
  have hlim := ht.comp hballs
  have hcenter : Tendsto (fun h : ℝ => ENNReal.ofReal ((2*h)⁻¹)*
      ∫⁻ s in Ioo (t-h) (t+h), ‖V s-V t‖ₑ) (𝓝[>] 0) (𝓝 0) := by
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin] with h hh
    dsimp only [Function.comp_apply,id_eq]
    rw [Real.closedBall_eq_Icc,← restrict_Ioo_eq_restrict_Icc,Real.volume_Icc,
      show t+h-(t-h)=2*h by ring,
      ENNReal.ofReal_inv_of_pos (mul_pos (by norm_num) hh),div_eq_mul_inv,mul_comm]
  have hcenterU : Tendsto (fun h : ℝ => ENNReal.ofReal ((2*h)⁻¹)*
      ∫⁻ s in Ioo (t-h) (t+h), eLpNorm (fun x => u (x,s)-u (x,t)) 2 (volume.restrict D))
      (𝓝[>] 0) (𝓝 0) := by
    apply hcenter.congr'
    have hdist : 0 < min (t-a) (b-t) := lt_min (sub_pos.mpr hti.1) (sub_pos.mpr hti.2)
    filter_upwards [(eventually_lt_nhds hdist).filter_mono nhdsWithin_le_nhds]
      with h hh
    have hsub : Ioo (t-h) (t+h) ⊆ Ioo a b := by
      intro r hr
      exact ⟨by linarith only [hr.1,hh.trans_le (min_le_left _ _)],
        by linarith only [hr.2,hh.trans_le (min_le_right _ _)]⟩
    congr 1
    apply lintegral_congr_ae
    have hsec' := hsec.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
    filter_upwards [hsec',ae_restrict_mem measurableSet_Ioo] with r hfr hr
    rw [show V r=F r from indicator_of_mem (hsub hr) F,
      show V t=F t from indicator_of_mem hti F,Lp.enorm_def]
    calc
      _ = eLpNorm (fun x => u (x,r)-u (x,t)) two.q (volume.restrict D) := by
        apply eLpNorm_congr_ae
        filter_upwards [Lp.coeFn_sub (F r) (F t),hfr,hft] with x hx hxr hxt
        simp only [Pi.sub_apply] at hx
        rw [hx,hxr,hxt]
      _ = _ := by rw [htwo]
  have hmem : MemLp (fun x => u (x,t)) 2 (volume.restrict D) := by
    have hh := (memLp_congr_ae hft).mp (Lp.memLp (F t))
    simpa only [htwo] using hh
  obtain ⟨hr,hl⟩ := one_sided_averages_of_centered
    (fun s => eLpNorm (fun x => u (x,s)-u (x,t)) 2 (volume.restrict D)) t hcenterU
  exact ⟨⟨hmem,by simpa only [one_mul] using hr⟩,
    ⟨hmem,by simpa only [neg_one_mul,sub_eq_add_neg] using hl⟩⟩
/-- The original Raw PDE controls the retained lower-truncation gradient.
The cap is removed using source nonnegativity, without dropping its energy. -/
private theorem exists_negative_truncation_retained_gradient_constant (p : PParabolic.Exponent) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (U : Set (PParabolic.Space n × ℝ))
      (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p U u G →
      ∀ (D : Set (PParabolic.Space n)) (_hD : IsOpen D), IsCompact (closure D) →
      ∀ a b c : ℝ, a < b → c < b → closure D ×ˢ Icc a b ⊆ U →
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b, 0 ≤ u y) →
      ∀ (zeta : PParabolic.Space n × ℝ → ℝ) (L : NNReal), LipschitzWith L zeta →
      (∀ y, 0 ≤ zeta y ∧ zeta y ≤ 1) →
      ∀ θ : ℝ → ℝ, ContDiff ℝ 1 θ → HasCompactSupport θ →
      (∀ t, 0 ≤ θ t ∧ θ t ≤ 1) →
      tsupport (fun y => zeta y^p.val*θ y.2) ⊆ PParabolic.spaceTimeCylinder D a c →
      ∀ k : ℝ, 0 < k →
      let P := fun y => (max (k-u y) 0)^2*zeta y^p.val*deriv θ y.2
      let T := fun y => (max (k-u y) 0)^2*(θ y.2*p.val*zeta y^(p.val-1))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative zeta y
      let S := fun y => (max (k-u y) 0)^p.val*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta y‖^p.val*θ y.2
      let A := fun y => ‖if u y < k then -G y else 0‖^p.val*zeta y^p.val*θ y.2
      Integrable A (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
      Integrable P (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧ Integrable T (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
      Integrable S (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
      (∫ y, A y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ≤ (∫ y, P y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)+(∫ y, T y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)+
        C*(∫ y, S y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := by
  obtain ⟨C,hC,hY⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.exists_capped_flux_absorption_constant p p.val le_rfl
  refine ⟨2*C,mul_pos (by norm_num) hC,?_⟩
  intro n U u G hu D hD hc a b c hab hcb hQ hnon zeta L hζ hζ01 θ hθ hcθ hθ01 hs k hk
  let mu := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b
  let η := fun y => zeta y^p.val*θ y.2
  let M := 2*k
  have hM : 0 < M := mul_pos (by norm_num) hk
  have hb : Bornology.IsBounded D := hc.isBounded.subset subset_closure
  have hE := hu.1.2.2 D hD hc a b hab hQ
  obtain ⟨⟨Lη,hLη⟩,hη01⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.source_cutoff_product_lipschitz hζ hζ01 p.one_lt.le θ hθ hcθ hθ01
  have hcη : HasCompactSupport η :=
    (hc.prod isCompact_Icc).of_isClosed_subset isClosed_closure
      (hs.trans (Set.prod_mono subset_closure Ioo_subset_Icc_self))
  obtain ⟨hIsT,hIA,hIsX,hsign⟩ := (PParabolic.IsWeakSupersolutionWith.Internal.capped_lipschitz_distribution (hu := hu) D hD hc a b hab hQ k M hM c hcb
    η Lη hLη hcη hs hη01)
  let P := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-u y)*zeta y^p.val*deriv θ y.2
  let T := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-u y)*(θ y.2*p.val*zeta y^(p.val-1))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative zeta y
  let A := fun y => (if k-M < u y ∧ u y < k then ‖G y‖^p.val else 0)*η y
  let X := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-u y)*(θ y.2*p.val*zeta y^(p.val-1))*
    inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta y)
  let S := fun y => (max (k-u y) 0)^p.val*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta y‖^p.val*θ y.2
  obtain ⟨hP,hT,hS'⟩ := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.lower_cutoff_energy_terms (hE := hE) hb zeta L hζ hζ01 p.val le_rfl θ hθ hcθ hθ01 k M hM)
  have hS : Integrable S mu := by
    simpa only [sub_self,Real.rpow_zero,mul_one] using hS'
  have hmu : mu ≤ (volume : Measure (PParabolic.Space n × ℝ)) := by
    rw [show mu = volume.restrict (PParabolic.spaceTimeCylinder D a b) by
      dsimp only [mu,PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,PParabolic.spaceTimeCylinder]
      rw [Measure.prod_restrict,Measure.volume_eq_prod]]
    exact Measure.restrict_le_self
  have hder := ae_mono hmu (PParabolic.Equation.Internal.LocalEnergy.Weak.source_cutoff_product_derivatives hζ p.val p.one_lt.le θ hθ)
  have hTf : (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-u y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y) =ᵐ[mu]
      (fun y => P y+T y) := by
    filter_upwards [hder] with y hy
    rw [hy.2]
    dsimp only [P,T]
    ring
  have hXf : (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-u y)*inner ℝ (PParabolic.Equation.pFlux p (G y))
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y)) =ᵐ[mu] X := by
    filter_upwards [hder] with y hy
    rw [hy.1,real_inner_smul_right]
    dsimp only [X]
    ring
  have hX : Integrable X mu := hIsX.congr hXf
  have hA : Integrable A mu := hIA
  have hsign' : (∫ y, A y ∂mu) ≤ (∫ y, P y ∂mu)+(∫ y, T y ∂mu)+(∫ y, X y ∂mu) := by
    rw [integral_congr_ae hTf,integral_add hP hT,integral_congr_ae hXf] at hsign
    exact hsign
  have hbound : ∀ᵐ y ∂mu, X y ≤ (1/2:ℝ)*A y+C*S y := by
    filter_upwards [hnon] with y hy
    have htail : ¬ M ≤ max (k-u y) 0 := by
      have hw : max (k-u y) 0 ≤ k := max_le (by linarith only [hy]) hk.le
      dsimp only [M]
      linarith only [hw,hk]
    have hh := hY n (G y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta y) k (u y) M (zeta y) (θ y.2)
      hM (hζ01 y).1 (hθ01 y.2).1 (hθ01 y.2).2
    simpa only [if_neg htail,add_zero,sub_self,Real.rpow_zero,mul_one,A,X,S,η,mul_assoc] using hh
  have hint := integral_mono_ae hX ((hA.const_mul (1/2)).add (hS.const_mul C)) hbound
  change (∫ y, X y ∂mu) ≤ ∫ y, (1/2:ℝ)*A y+C*S y ∂mu at hint
  rw [integral_add (hA.const_mul (1/2)) (hS.const_mul C),integral_const_mul,integral_const_mul] at hint
  have hcore : (∫ y, A y ∂mu) ≤ 2*((∫ y, P y ∂mu)+(∫ y, T y ∂mu)+C*(∫ y, S y ∂mu)) := by
    linarith only [hsign',hint]
  let P2 := fun y => (max (k-u y) 0)^2*zeta y^p.val*deriv θ y.2
  let T2 := fun y => (max (k-u y) 0)^2*(θ y.2*p.val*zeta y^(p.val-1))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative zeta y
  have hquad : ∀ᵐ y ∂mu, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-u y) = (max (k-u y) 0)^2/2 := by
    filter_upwards [hnon] with y hy
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_eq_quadratic hM.le (by dsimp only [M]; linarith only [hy,hk])
  have hP2 : P2 =ᵐ[mu] (fun y => 2*P y) := by
    filter_upwards [hquad] with y hy
    dsimp only [P2,P]
    rw [hy]
    ring
  have hT2 : T2 =ᵐ[mu] (fun y => 2*T y) := by
    filter_upwards [hquad] with y hy
    dsimp only [T2,T]
    rw [hy]
    ring
  let A2 := fun y => ‖if u y < k then -G y else 0‖^p.val*zeta y^p.val*θ y.2
  have hA2 : A =ᵐ[mu] A2 := by
    filter_upwards [hnon] with y hy
    have hlo : k-M < u y := by dsimp only [M]; linarith only [hy,hk]
    dsimp only [A,A2,η]
    simp only [hlo,true_and]
    by_cases hku : u y < k
    · rw [if_pos hku,if_pos hku,norm_neg]
      ring
    · rw [if_neg hku,if_neg hku,norm_zero,Real.zero_rpow p.pos.ne']
      ring
  refine ⟨hA.congr hA2,(hP.const_mul 2).congr hP2.symm,(hT.const_mul 2).congr hT2.symm,hS,?_⟩
  change (∫ y, A2 y ∂mu) ≤ (∫ y, P2 y ∂mu)+(∫ y, T2 y ∂mu)+(2*C)*(∫ y, S y ∂mu)
  rw [integral_congr_ae hP2,integral_congr_ae hT2,integral_const_mul,integral_const_mul,← integral_congr_ae hA2]
  linarith only [hcore]

/-- Original Raw supersolutions give retained gradient bounds for the actual
interior endpoint windows. The global weighted density is genuinely integrable,
although no unweighted gradient energy at the source bottom is assumed. -/
private theorem exists_negative_truncation_window_gradient_constant (p : PParabolic.Exponent) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (U : Set (PParabolic.Space n × ℝ))
      (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p U u G →
      ∀ (D : Set (PParabolic.Space n)), IsOpen D → IsCompact (closure D) →
      ∀ (s tau : ℝ), s < tau → closure D ×ˢ Ioo s tau ⊆ U →
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s tau, 0 ≤ u y) →
      ∀ (f : PParabolic.Space n → ℝ) (L : NNReal), ContDiff ℝ (⊤ : ℕ∞) f →
      LipschitzWith L f → (∀ x, 0 ≤ f x ∧ f x ≤ 1) → tsupport f ⊆ D →
      ∀ B : ℝ, 0 ≤ B → (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient f x‖ ≤ B) →
      ∀ k : ℝ, 0 < k →
      let F := fun t => ∫ x in D, (min k (max (k-u (x,t)) 0))^2*(f x)^p.val
      Integrable F (volume.restrict (Ioo s tau)) ∧
      ∀ e : ℝ, 0 < e → 4*e < tau-s →
      let θ := PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow s (tau-2*e) e
      Integrable (fun z => ‖if u z < k then -G z else 0‖^p.val*(f z.1)^p.val*θ z.2)
        (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s tau) ∧
      (∫ z, ‖if u z < k then -G z else 0‖^p.val*(f z.1)^p.val*θ z.2 ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s tau) ≤
        (∫ t in Ioo s tau, F t*deriv θ t)+C*k^p.val*B^p.val*(volume D).toReal*(tau-s) := by

  obtain ⟨C,hC,hinterior⟩ := exists_negative_truncation_retained_gradient_constant p
  refine ⟨C,hC,?_⟩
  intro n U u G hu D hD hc s tau hst hQ hnon f L hf hL hf01 hsf B hB hgrad k hk
  have hDf : volume D ≠ (∞ : ℝ≥0∞) := (hc.isBounded.subset subset_closure).measure_lt_top.ne
  have hDU : D ×ˢ Ioo s tau ⊆ U := (Set.prod_mono subset_closure subset_rfl).trans hQ
  have humeas : AEStronglyMeasurable u (volume.restrict (D ×ˢ Ioo s tau)) :=
    hu.1.1.mono_measure (Measure.restrict_mono hDU le_rfl)
  have humeas' : AEStronglyMeasurable u (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s tau) := by
    simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,
      ← Measure.volume_eq_prod] using humeas
  let F := fun t => ∫ x in D, (min k (max (k-u (x,t)) 0))^2*(f x)^p.val
  have hF : Integrable F (volume.restrict (Ioo s tau)) :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.integrable_capped_quadratic_profile hDf hk.le p.pos.le u humeas' f hf.continuous hf01
  refine ⟨hF,?_⟩
  intro e he hgap
  let a := s+e/2
  let b := tau-e/2
  let c := tau-3*e/4
  let θ := PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow s (tau-2*e) e
  have hab : a < b := by dsimp only [a,b]; linarith only [he,hgap]
  have hcb : c < b := by dsimp only [c,b]; linarith only [he]
  have hθgap : s+e ≤ tau-2*e := by linarith only [he,hgap]
  have hθ : ContDiff ℝ 1 θ := (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow_contDiff s (tau-2*e) e).of_le (by simp)
  have hsθ : tsupport θ ⊆ Icc (s+e) (tau-e) := by
    simpa only [show tau-2*e+e=tau-e by ring] using PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow_support he hθgap
  have hsθ' : tsupport θ ⊆ Ioo a c := by
    intro t ht
    have hh := hsθ ht
    dsimp only [a,c]
    constructor <;> linarith only [hh.1,hh.2,he]
  have hcθ : HasCompactSupport θ := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hsθ
  have hθ01 := PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow_unit_interval he hθgap
  have hlocal : closure D ×ˢ Icc a b ⊆ U := by
    intro z hz
    apply hQ
    refine ⟨hz.1,?_⟩
    dsimp only [a,b] at hz
    constructor <;> linarith only [hz.2.1,hz.2.2,he]
  have hmu : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b ≤ PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s tau := by
    apply Measure.prod_mono le_rfl
    apply Measure.restrict_mono _ le_rfl
    intro t ht
    dsimp only [a,b] at ht
    constructor <;> linarith only [ht.1,ht.2,he]
  let zeta := fun z : PParabolic.Space n × ℝ => f z.1
  have hζ : LipschitzWith L zeta := by
    change LipschitzWith L (f ∘ Prod.fst)
    exact (mul_one L) ▸ hL.comp LipschitzWith.prod_fst
  have hsprod : tsupport (fun z => zeta z^p.val*θ z.2) ⊆ PParabolic.spaceTimeCylinder D a c := by
    apply closure_minimal _ ((isClosed_tsupport f).prod (isClosed_tsupport θ)) |>.trans
      (Set.prod_mono hsf hsθ')
    intro z hz
    have hfz : f z.1 ≠ 0 := by
      intro hzero
      exact hz (by dsimp only [zeta]; rw [hzero,Real.zero_rpow p.pos.ne',zero_mul])
    exact ⟨subset_tsupport _ hfz,subset_tsupport _ (right_ne_zero_of_mul hz)⟩
  obtain ⟨hA,hP,hT,hS,hsign⟩ := hinterior n U u G hu D hD hc a b c hab hcb hlocal
    (hnon.filter_mono (ae_mono hmu)) zeta L hζ (fun z => hf01 z.1) θ hθ hcθ hθ01 hsprod k hk
  have hTzero : (∫ z, (max (k-u z) 0)^2*(θ z.2*p.val*zeta z^(p.val-1))*
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative zeta z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards with z
    rw [(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.stationary_test_derivatives hf z).2,mul_zero]
    rfl
  rw [hTzero,add_zero] at hsign
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hDf
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo a b))))
  have hcap : (fun z => (max (k-u z) 0)^2*zeta z^p.val*deriv θ z.2) =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b]
      (fun z => (min k (max (k-u z) 0))^2*zeta z^p.val*deriv θ z.2) := by
    filter_upwards [hnon.filter_mono (ae_mono hmu)] with z hz
    rw [min_eq_right (max_le (by linarith only [hz]) hk.le)]
  have hPc := hP.congr hcap
  have hPeq : (∫ z, (max (k-u z) 0)^2*zeta z^p.val*deriv θ z.2 ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) =
      ∫ t in Ioo s tau, F t*deriv θ t := by
    rw [integral_congr_ae hcap]
    change (∫ z, (min k (max (k-u z) 0))^2*zeta z^p.val*deriv θ z.2
      ∂(volume.restrict D).prod (volume.restrict (Ioo a b))) = _
    rw [integral_prod_symm _ hPc]
    change (∫ t in Ioo a b, ∫ x in D, (min k (max (k-u (x,t)) 0))^2*(f x)^p.val*deriv θ t) = _
    simp_rw [integral_mul_const]
    apply PParabolic.Regularity.Internal.LocalEnergy.Degenerate.integral_time_derivative_localization F θ
    · exact hsθ'.trans (Ioo_subset_Ioo le_rfl (by dsimp only [b,c]; linarith only [he]))
    · exact hsθ.trans (by intro t ht; constructor <;> linarith only [ht.1,ht.2,he])
  have hSbound : (∫ z, (max (k-u z) 0)^p.val*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta z‖^p.val*θ z.2
      ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ≤ k^p.val*B^p.val*(volume D).toReal*(tau-s) := by
    have hpoint : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b,
        (max (k-u z) 0)^p.val*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta z‖^p.val*θ z.2 ≤ k^p.val*B^p.val := by
      filter_upwards [hnon.filter_mono (ae_mono hmu)] with z hz
      have hwk : max (k-u z) 0 ≤ k := max_le (by linarith only [hz]) hk.le
      have hg : ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta z‖ ≤ B := by
        rw [(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.stationary_test_derivatives hf z).1]
        exact hgrad z.1
      exact (mul_le_of_le_one_right (mul_nonneg (Real.rpow_nonneg (le_max_right _ _) _)
        (Real.rpow_nonneg (norm_nonneg _) _)) (hθ01 z.2).2).trans
          (mul_le_mul (Real.rpow_le_rpow (le_max_right _ _) hwk p.pos.le)
            (Real.rpow_le_rpow (norm_nonneg _) hg p.pos.le)
            (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg hk.le _))
    have hh := integral_mono_ae hS (integrable_const (k^p.val*B^p.val)) hpoint
    have heq : (∫ _z : PParabolic.Space n × ℝ, k^p.val*B^p.val ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) =
        k^p.val*B^p.val*(volume D).toReal*(b-a) := by
      simp only [integral_const,Measure.real,PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,← Set.univ_prod_univ,
        Measure.prod_prod,Measure.restrict_apply_univ,ENNReal.toReal_mul,Real.volume_Ioo,
        ENNReal.toReal_ofReal (sub_pos.mpr hab).le,smul_eq_mul]
      ring
    rw [heq] at hh
    apply hh.trans
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg
      (mul_nonneg (Real.rpow_nonneg hk.le _) (Real.rpow_nonneg hB _)) ENNReal.toReal_nonneg)
    dsimp only [a,b]
    linarith only [he]
  let Aθ := fun z : PParabolic.Space n × ℝ => ‖if u z < k then -G z else 0‖^p.val*(f z.1)^p.val*θ z.2
  have hsA : Function.support Aθ ⊆ PParabolic.spaceTimeCylinder D a b := by
    intro z hz
    have hfz : f z.1 ≠ 0 := by
      intro hzero
      exact hz (by dsimp only [Aθ]; rw [hzero,Real.zero_rpow p.pos.ne',mul_zero,zero_mul])
    have htθ : z.2 ∈ tsupport θ := subset_tsupport _ (right_ne_zero_of_mul hz)
    exact ⟨hsf (subset_tsupport _ hfz),
      hsθ'.trans (Ioo_subset_Ioo le_rfl (by dsimp only [c,b]; linarith only [he])) htθ⟩
  have hAvol : Integrable Aθ volume := by
    apply (integrableOn_iff_integrable_of_support_subset hsA).mp
    simpa only [Aθ,zeta,IntegrableOn,PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,PParabolic.spaceTimeCylinder,Measure.prod_restrict,← Measure.volume_eq_prod] using hA
  have hsAG : Function.support Aθ ⊆ PParabolic.spaceTimeCylinder D s tau := hsA.trans (by
    intro z hz
    refine ⟨hz.1,?_⟩
    dsimp only [a,b] at hz
    constructor <;> linarith only [hz.2.1,hz.2.2,he])
  have hAlocal : (∫ z, Aθ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) = ∫ z, Aθ z := by
    simp only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
    change (∫ z in PParabolic.spaceTimeCylinder D a b, Aθ z) = _
    exact setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun z hz => by by_contra hn; exact hz (hsA hn))
  have hAglobal : (∫ z, Aθ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s tau) = ∫ z, Aθ z := by
    simp only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
    change (∫ z in PParabolic.spaceTimeCylinder D s tau, Aθ z) = _
    exact setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun z hz => by by_contra hn; exact hz (hsAG hn))
  have hAeq : (∫ z, Aθ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) =
      ∫ z, Aθ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s tau := hAlocal.trans hAglobal.symm
  change (∫ z, Aθ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ≤ _ at hsign
  rw [hAeq,hPeq] at hsign
  have hh := mul_le_mul_of_nonneg_left hSbound hC.le
  have heq : C*(k^p.val*B^p.val*(volume D).toReal*(tau-s)) =
      C*k^p.val*B^p.val*(volume D).toReal*(tau-s) := by ring
  rw [heq] at hh
  refine ⟨?_,?_⟩
  · simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,PParabolic.spaceTimeCylinder,Measure.prod_restrict,← Measure.volume_eq_prod]
      using (hAvol.restrict : Integrable Aθ (volume.restrict (PParabolic.spaceTimeCylinder D s tau)))
  · change (∫ z, Aθ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s tau) ≤ _
    linarith only [hsign,hh]

/-- The two-sided shrinking collars exhaust the exact open source interval. -/
private theorem tendsto_source_gradient_window {S : ℝ} (_hS : 0 < S)
    {e : ℕ → ℝ} (he : ∀ j, 0 < e j) (hlim : Tendsto e atTop (𝓝 0))
    (t : ℝ) (ht : t ∈ Ioo 0 S) :
    Tendsto (fun j => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow 0 (S-2*e j) (e j) t) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  have hmin : 0 < min (t/3) ((S-t)/3) := lt_min (div_pos ht.1 (by norm_num)) (div_pos (sub_pos.mpr ht.2) (by norm_num))
  filter_upwards [hlim.eventually (gt_mem_nhds hmin)] with j hj
  have hu : 1 ≤ 1+(S-2*e j-t)/e j :=
    le_add_of_nonneg_right (div_nonneg (by linarith only [(lt_min_iff.mp hj).2,he j]) (he j).le)
  have hd : 1+(0+e j-t)/e j ≤ 0 := by
    have hh : (0+e j-t)/e j ≤ -1 := (div_le_iff₀ (he j)).mpr
      (by linarith only [(lt_min_iff.mp hj).1,he j])
    linarith only [hh]
  rw [PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow,Real.smoothTransition.one_of_one_le hu,
    Real.smoothTransition.zero_of_nonpos hd,sub_zero]

/-- The actual Raw PDE and prescribed initial averaged L2 trace produce the
open-interval retained lower-truncation gradient budget. No energy or terminal
trace is supplied, and no post-top value is used. -/
private theorem exists_initial_trace_truncation_gradient_constant (p : PParabolic.Exponent) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (U : Set (PParabolic.Space n × ℝ))
      (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p U u G →
      ∀ (D : Set (PParabolic.Space n)), IsOpen D → IsCompact (closure D) →
      ∀ S : ℝ, 0 < S → closure D ×ˢ Ioo 0 S ⊆ U →
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 S, 0 ≤ u y) →
      ∀ (f : PParabolic.Space n → ℝ) (L : NNReal), ContDiff ℝ (⊤ : ℕ∞) f →
      LipschitzWith L f → (∀ x, 0 ≤ f x ∧ f x ≤ 1) → tsupport f ⊆ D →
      ∀ B : ℝ, 0 ≤ B → (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient f x‖ ≤ B) →
      ∀ k : ℝ, 0 < k → PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice D u 0 1 →
      (∫⁻ z,
        ENNReal.ofReal (‖if u z < k then -G z else 0‖^p.val*(f z.1)^p.val) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 S) ≤
      ENNReal.ofReal ((∫ x in D, (min k (max (k-u (x,0)) 0))^2*(f x)^p.val)+
        C*k^p.val*B^p.val*(volume D).toReal*S) := by
  obtain ⟨C,hC,hwindow⟩ := exists_negative_truncation_window_gradient_constant p
  refine ⟨C,hC,?_⟩
  intro n U u G hu D hD hc S hS hQ hnon f L hf hL hf01 hsf B hB hgrad k hk htrace
  let F := fun t => ∫ x in D, (min k (max (k-u (x,t)) 0))^2*(f x)^p.val
  let E := C*k^p.val*B^p.val*(volume D).toReal*S
  let A := fun z : PParabolic.Space n × ℝ => ‖if u z < k then -G z else 0‖^p.val*(f z.1)^p.val
  obtain ⟨hF,hw⟩ := hwindow n U u G hu D hD hc 0 S hS hQ hnon f L hf hL hf01 hsf B hB hgrad k hk
  have hDf : volume D ≠ (∞ : ℝ≥0∞) := (hc.isBounded.subset subset_closure).measure_lt_top.ne
  have humeas : AEStronglyMeasurable u (volume.restrict (D ×ˢ Ioo 0 S)) :=
    hu.1.1.mono_measure (Measure.restrict_mono ((Set.prod_mono subset_closure subset_rfl).trans hQ) le_rfl)
  have hfm : AEStronglyMeasurable (fun x => (f x)^p.val) (volume.restrict D) :=
    (hf.continuous.rpow_const (fun _ => Or.inr p.pos.le)).aestronglyMeasurable
  have hf01p : ∀ᵐ x ∂volume.restrict D, 0 ≤ (f x)^p.val ∧ (f x)^p.val ≤ 1 :=
    ae_of_all _ (fun x => ⟨Real.rpow_nonneg (hf01 x).1 _,Real.rpow_le_one (hf01 x).1 (hf01 x).2 p.pos.le⟩)
  have hright := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.capped_energy_right_trace_on_source D hD.measurableSet hDf hS hk.le u humeas htrace _ hfm hf01p
  have hR := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.tendsto_right_endpoint_kernel hS F hF (by simpa only [zero_add] using hright)
  let e : ℕ → ℝ := fun j => (S/16)*(1/((j:ℝ)+1))
  have he (j : ℕ) : 0 < e j := by dsimp only [e]; positivity
  have hsmall (j : ℕ) : 4*e j < S := by
    have hden : (1:ℝ) ≤ (j:ℝ)+1 := by
      have hn : (0:ℝ) ≤ (j:ℝ) := Nat.cast_nonneg j
      linarith only [hn]
    have hrec : 1/((j:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr hden
    have hh := mul_le_mul_of_nonneg_left hrec (show 0 ≤ S/16 by positivity)
    dsimp only [e]
    linarith only [hh,hS]
  have helim : Tendsto e atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (S/16)
  have heright : Tendsto e atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨helim,Eventually.of_forall he⟩
  let θ := fun j => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow 0 (S-2*e j) (e j)
  have hθ01 (j : ℕ) : ∀ t, 0 ≤ θ j t ∧ θ j t ≤ 1 :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow_unit_interval (he j) (by linarith only [hsmall j,he j])
  have hAi (j : ℕ) : Integrable (fun z => A z*θ j z.2) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 S) :=
    (hw (e j) (he j) (by simpa only [sub_zero] using hsmall j)).1
  have hA0 (z : PParabolic.Space n × ℝ) : 0 ≤ A z :=
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (hf01 z.1).1 _)
  have hF0 (t : ℝ) : 0 ≤ F t := integral_nonneg (fun x =>
    mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hf01 x).1 _))
  have hbound (j : ℕ) : (∫⁻ z, ENNReal.ofReal (A z*θ j z.2) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 S) ≤
      ENNReal.ofReal ((∫ t in Ioo 0 S, F t*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel (e j) (e j-t))+E) := by
    have hh := (hw (e j) (he j) (by simpa only [sub_zero] using hsmall j)).2
    rw [(PParabolic.Equation.Internal.LocalEnergy.Weak.integral_cappedEnergyTimeWindow_deriv (he j) hF).2.2] at hh
    have hL0 : 0 ≤ ∫ t in Ioo 0 S, F t*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel (e j) (S-2*e j-t) :=
      integral_nonneg (fun t => mul_nonneg (hF0 t) (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel_nonneg (he j) _))
    have hbnd : (∫ z, A z*θ j z.2 ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 S) ≤
        (∫ t in Ioo 0 S, F t*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel (e j) (e j-t))+E := by
      simpa only [zero_add,sub_zero] using (by linarith only [hh,hL0] :
        (∫ z, A z*θ j z.2 ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 S) ≤
        (∫ t in Ioo 0 S, F t*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel (e j) (0+e j-t))+
          C*k^p.val*B^p.val*(volume D).toReal*(S-0))
    rw [← ofReal_integral_eq_lintegral_ofReal (hAi j)
      (ae_of_all _ (fun z => mul_nonneg (hA0 z) (hθ01 j z.2).1))]
    exact ENNReal.ofReal_le_ofReal hbnd
  have hlim : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 S,
      Tendsto (fun j => ENNReal.ofReal (A z*θ j z.2)) atTop (𝓝 (ENNReal.ofReal (A z))) := by
    have hmem : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 S, z ∈ D ×ˢ Ioo 0 S := by
      simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod] using
        ae_restrict_mem (hD.measurableSet.prod measurableSet_Ioo)
    filter_upwards [hmem] with z hz
    have ht := (tendsto_source_gradient_window hS he helim z.2 hz.2).const_mul (A z)
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (by simpa only [mul_one] using ht)
  have hbudget := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((hR.comp heright).add_const E)
  calc
    _ = ∫⁻ z, liminf (fun j => ENNReal.ofReal (A z*θ j z.2)) atTop ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 S :=
      lintegral_congr_ae (hlim.mono (fun _ hz => hz.liminf_eq.symm))
    _ ≤ liminf (fun j => ∫⁻ z, ENNReal.ofReal (A z*θ j z.2) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 S) atTop :=
      lintegral_liminf_le' (fun j => (hAi j).1.aemeasurable.ennreal_ofReal)
    _ ≤ liminf (fun j => ENNReal.ofReal ((∫ t in Ioo 0 S,
        F t*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel (e j) (e j-t))+E)) atTop :=
      liminf_le_liminf (Eventually.of_forall hbound)
    _ = _ := hbudget.liminf_eq

/-- A structural quadratic-plus-intrinsic budget, with no initial
gradient or quadratic-energy bound as an added premise. -/
private theorem exists_initial_trace_truncation_uniform_budget_constant (p : PParabolic.Exponent) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (U : Set (PParabolic.Space n × ℝ))
      (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p U u G →
      ∀ (D : Set (PParabolic.Space n)), IsOpen D → IsCompact (closure D) →
      ∀ S : ℝ, 0 < S → closure D ×ˢ Ioo 0 S ⊆ U →
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 S, 0 ≤ u y) →
      ∀ (f : PParabolic.Space n → ℝ) (L : NNReal), ContDiff ℝ (⊤ : ℕ∞) f →
      LipschitzWith L f → (∀ x, 0 ≤ f x ∧ f x ≤ 1) → tsupport f ⊆ D →
      ∀ B : ℝ, 0 ≤ B → (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient f x‖ ≤ B) →
      ∀ k : ℝ, 0 < k → PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice D u 0 1 →
      (∫⁻ z,
        ENNReal.ofReal (‖if u z < k then -G z else 0‖^p.val*(f z.1)^p.val) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 S) ≤
      ENNReal.ofReal (C*(k^2+k^p.val*B^p.val*S)*(volume D).toReal) := by
  obtain ⟨C,hC,henergy⟩ := exists_initial_trace_truncation_gradient_constant p
  refine ⟨max 1 C,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro n U u G hu D hD hc S hS hQ hnon f L hf hL hf01 hsf B hB hgrad k hk htrace
  have h := henergy n U u G hu D hD hc S hS hQ hnon f L hf hL hf01 hsf B hB hgrad k hk htrace
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr
    (hc.isBounded.subset subset_closure).measure_lt_top.ne
  have hpm : AEStronglyMeasurable (fun x => (f x)^p.val) (volume.restrict D) :=
    (hf.continuous.rpow_const (fun _ => Or.inr p.pos.le)).aestronglyMeasurable
  have hpb : ∀ᵐ x ∂volume.restrict D, ‖(f x)^p.val‖ ≤ 1 := ae_of_all _ (fun x => by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hf01 x).1 _)]
    exact Real.rpow_le_one (hf01 x).1 (hf01 x).2 p.pos.le)
  have hi := (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.integrable_capped_quadratic (volume.restrict D) hk.le
    (fun x => u (x,0)) htrace.1.aestronglyMeasurable).mul_bdd hpm hpb
  have hinit : (∫ x in D, (min k (max (k-u (x,0)) 0))^2*(f x)^p.val) ≤
      k^2*(volume D).toReal := by
    have hbnd := integral_mono_ae hi (integrable_const (k^2)) (ae_of_all _ (fun x => by
      calc
        _ ≤ k^2*1 := mul_le_mul
          (pow_le_pow_left₀ (le_min hk.le (le_max_right _ _)) (min_le_left _ _) 2)
          (Real.rpow_le_one (hf01 x).1 (hf01 x).2 p.pos.le)
          (Real.rpow_nonneg (hf01 x).1 _) (sq_nonneg _)
        _ = _ := mul_one _))
    simpa only [integral_const,Measure.real,Measure.restrict_apply_univ,smul_eq_mul,mul_comm] using hbnd
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  have hstart := mul_le_mul_of_nonneg_right (le_max_left (1:ℝ) C)
    (mul_nonneg (sq_nonneg k) (show 0 ≤ (volume D).toReal from ENNReal.toReal_nonneg))
  have herror := mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) C)
    (mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hk.le p.val) (Real.rpow_nonneg hB p.val)) hS.le)
      (show 0 ≤ (volume D).toReal from ENNReal.toReal_nonneg))
  nlinarith only [hinit,hstart,herror]

/-- Select a point of a positive-measure set where a measurable extended energy
is bounded by its normalized integral. -/
private theorem exists_time_in_positive_set_with_lintegral_budget
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (E : Set α)
    (f : α → ℝ≥0∞) (B : ℝ)
    (hμ : 0 < μ E) (hμtop : μ E ≠ (∞ : ℝ≥0∞))
    (hf : AEMeasurable f (μ.restrict E))
    (hbudget : ∫⁻ t in E, f t ∂μ ≤ ENNReal.ofReal B) :
    ∃ t ∈ E, f t ≤ ENNReal.ofReal B / μ E := by
  obtain ⟨t, ht, havg⟩ := exists_le_setLAverage hμ.ne' hμtop hf
  refine ⟨t, ht, havg.trans ?_⟩
  rw [setLAverage_eq]
  exact ENNReal.div_le_div_right hbudget _

/-- Literal boundedness on the open Raw carrier gives both trace directions
on every finite spatial section contained in that carrier. -/
private theorem raw_bounded_ae_two_sided_l2_slices {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    (hb : MemLp u ∞ (volume.restrict U)) (D : Set (PParabolic.Space n))
    (hDf : volume D < (∞ : ℝ≥0∞)) (a b : ℝ)
    (hDU : D ×ˢ Ioo a b ⊆ U) :
    ∀ᵐ t ∂volume.restrict (Ioo a b),
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice D u t 1 ∧ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice D u t (-1) := by
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hDf.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo a b))))
  have hbounded : MemLp u ∞ (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := by
    simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod] using
      hb.mono_measure (Measure.restrict_mono hDU le_rfl)
  exact ae_two_sided_l2_lebesgue_slice D hDf a b u (hbounded.mono_exponent le_top)

/-- The same full-measure time set carries both original trace directions,
the designated gradient, and its actual spatial weak-gradient identity. -/
private theorem raw_ae_good_spatial_slices {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.IsWeakSupersolutionWith p U u G)
    (hb : MemLp u ∞ (volume.restrict U))
    (D B : Set (PParabolic.Space n)) (hD : IsOpen D) (hcD : IsCompact (closure D))
    (hB : volume B < (∞ : ℝ≥0∞)) (a b : ℝ) (hab : a < b)
    (hDU : closure D ×ˢ Icc a b ⊆ U) (hBU : B ×ˢ Ioo a b ⊆ U) :
    ∀ᵐ t ∂volume.restrict (Ioo a b),
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice B u t 1 ∧ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice B u t (-1)) ∧
      MemLp (fun x => u (x,t)) p.q (volume.restrict D) ∧
      MemLp (fun x => G (x,t)) p.q (volume.restrict D) ∧
      PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => u (x,t)) (fun x => (G (x,t)).toVec) := by
  let : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr (hcD.isBounded.subset subset_closure).measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hE := hu.1.2.2 D hD hcD a b hab hDU
  filter_upwards [raw_bounded_ae_two_sided_l2_slices hb B hB a b hBU,
    PParabolic.Analysis.Internal.ae_memLp_sections p hE.value_memLp,
    PParabolic.Analysis.Internal.ae_memLp_sections p hE.gradient_memLp,hE.weakGradient] with t htrace hv hg hw
  exact ⟨htrace,hv,hg,hw⟩

/-- A full-measure condition can be imposed on the quantitative source
selection without losing the original normalized integral budget. -/
private theorem exists_good_time_with_lintegral_budget
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (E : Set α)
    (hE : MeasurableSet E) (P : α → Prop) (hP : ∀ᵐ t ∂μ.restrict E, P t)
    (f : α → ℝ≥0∞) (B : ℝ) (hμ : 0 < μ E) (hμtop : μ E ≠ (∞ : ℝ≥0∞))
    (hf : AEMeasurable f (μ.restrict E))
    (hbudget : ∫⁻ t in E, f t ∂μ ≤ ENNReal.ofReal B) :
    ∃ t ∈ E, P t ∧ f t ≤ ENNReal.ofReal B / μ E := by
  let E' := E ∩ {t | P t}
  have hPAE := (ae_restrict_iff' hE).mp hP
  have hEq : E' =ᵐ[μ] E := by
    filter_upwards [hPAE] with t ht
    exact ⟨fun h => h.1, fun h => ⟨h, ht h⟩⟩
  have hmeasure : μ E' = μ E := measure_congr hEq
  obtain ⟨t,ht,hbound⟩ := exists_time_in_positive_set_with_lintegral_budget μ E' f B
    (hmeasure.symm ▸ hμ) (hmeasure.symm ▸ hμtop)
    (hf.mono_measure (Measure.restrict_mono inter_subset_left le_rfl))
    ((lintegral_mono_set inter_subset_left).trans hbudget)
  rw [hmeasure] at hbound
  exact ⟨t,ht.1,ht.2,hbound⟩

/-- Measurability of the literal lower-truncation gradient energy, before
selection. This keeps the designated Raw gradient on its strict active set. -/
private theorem aemeasurable_lower_truncation_gradient_energy {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {n : ℕ} (p : PParabolic.Exponent) (k : ℝ) (u φ : α → ℝ)
    (G : α → PParabolic.HilbertVec n) (hu : AEMeasurable u μ) (hG : AEMeasurable G μ)
    (hφ : AEMeasurable φ μ) :
    AEMeasurable (fun y => ENNReal.ofReal (‖if u y < k then -G y else 0‖^p.val*φ y^p.val)) μ := by
  have hm : Measurable (fun y : ℝ × PParabolic.HilbertVec n => if y.1 < k then -y.2 else 0) :=
    Measurable.ite (measurableSet_lt measurable_fst measurable_const) measurable_snd.neg measurable_const
  exact (((hm.comp_aemeasurable (hu.prodMk hG)).norm.pow_const _).mul (hφ.pow_const _)).ennreal_ofReal

/-- Same-slice selection on the original Raw carrier. Both trace directions,
the original spatial gradient, and the quantitative retained-gradient budget
are obtained simultaneously from the source data. -/
private theorem exists_raw_later_slice_with_truncation_budget (p : PParabolic.Exponent) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (U : Set (PParabolic.Space n × ℝ))
      (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p U u G →
      (∀ᵐ y ∂volume.restrict U, 0 ≤ u y) → MemLp u ∞ (volume.restrict U) →
      ∀ (D B : Set (PParabolic.Space n)), IsOpen D → IsCompact (closure D) →
      volume B < (∞ : ℝ≥0∞) → ∀ S H : ℝ, 0 < S → S < H →
      closure D ×ˢ Ioo 0 H ⊆ U → B ×ˢ Ioo 0 H ⊆ U →
      ∀ (f : PParabolic.Space n → ℝ) (L : NNReal), ContDiff ℝ (⊤ : ℕ∞) f →
      LipschitzWith L f → (∀ x, 0 ≤ f x ∧ f x ≤ 1) → tsupport f ⊆ D →
      ∀ M : ℝ, 0 ≤ M → (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient f x‖ ≤ M) →
      ∀ k : ℝ, 0 < k → PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice D u 0 1 →
      ∃ tstar ∈ Ioo (S/2) S,
        (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice B u tstar 1 ∧ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice B u tstar (-1)) ∧
        MemLp (fun x => u (x,tstar)) p.q (volume.restrict D) ∧
        MemLp (fun x => G (x,tstar)) p.q (volume.restrict D) ∧
        PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => u (x,tstar)) (fun x => (G (x,tstar)).toVec) ∧
        (∫⁻ x in D, ENNReal.ofReal (‖if u (x,tstar) < k then -G (x,tstar) else 0‖^p.val*(f x)^p.val)) ≤
          ENNReal.ofReal (2*C*(k^2+k^p.val*M^p.val*S)*(volume D).toReal/S) := by
  obtain ⟨C,hC,henergy⟩ := exists_initial_trace_truncation_uniform_budget_constant p
  refine ⟨C,hC,?_⟩
  intro n U u G hu hnon hbounded D B hD hcD hB S H hS hSH hDU hBU f L hf hL hf01 hsf M hM hgrad k hk htrace
  have hcover : D ×ˢ Ioo 0 S ⊆ U :=
    (Set.prod_mono subset_closure (Ioo_subset_Ioo le_rfl hSH.le)).trans hDU
  have hnonQ : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 S, 0 ≤ u y := by
    simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod] using
      hnon.filter_mono (ae_mono (Measure.restrict_mono hcover le_rfl))
  have hclosed : closure D ×ˢ Ioo 0 S ⊆ U :=
    (Set.prod_mono subset_rfl (Ioo_subset_Ioo le_rfl hSH.le)).trans hDU
  have hbudget := henergy n U u G hu D hD hcD S hS hclosed hnonQ f L hf hL hf01 hsf M hM hgrad k hk htrace
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 S
  have hum : AEMeasurable u μ := by
    simpa only [μ,PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod] using
      (hu.1.1.mono_measure (Measure.restrict_mono hcover le_rfl)).aemeasurable
  have hGm : AEMeasurable G μ := by
    simpa only [μ,PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod] using
      (hu.1.2.1.mono_measure (Measure.restrict_mono hcover le_rfl)).aemeasurable
  let A := fun y : PParabolic.Space n × ℝ => ENNReal.ofReal (‖if u y < k then -G y else 0‖^p.val*(f y.1)^p.val)
  have hAm : AEMeasurable A μ := aemeasurable_lower_truncation_gradient_energy p k u
    (fun y => f y.1) G hum hGm (hf.continuous.comp continuous_fst).aemeasurable
  let F := fun t : ℝ => ∫⁻ x in D, A (x,t)
  let E := Ioo (S/2) S
  have hEsub : E ⊆ Ioo 0 S := by
    intro t ht
    exact ⟨by linarith only [ht.1,hS],ht.2⟩
  have hFm : AEMeasurable F (volume.restrict (Ioo 0 S)) := hAm.lintegral_prod_left'
  have hFbudget : ∫⁻ t in E, F t ≤ ENNReal.ofReal (C*(k^2+k^p.val*M^p.val*S)*(volume D).toReal) := by
    calc
      _ ≤ ∫⁻ t in Ioo 0 S, F t := lintegral_mono_set hEsub
      _ = ∫⁻ y, A y ∂μ := (lintegral_prod_symm A hAm).symm
      _ ≤ _ := hbudget
  have hab : S/4 < (S+H)/2 := by linarith only [hS,hSH]
  have hsub : Icc (S/4) ((S+H)/2) ⊆ Ioo 0 H := by
    intro t ht
    exact ⟨by linarith only [ht.1,hS],by linarith only [ht.2,hSH]⟩
  have hgood := raw_ae_good_spatial_slices hu hbounded D B hD hcD hB (S/4) ((S+H)/2)
    hab ((Set.prod_mono subset_rfl hsub).trans hDU)
    ((Set.prod_mono subset_rfl (Ioo_subset_Ioo le_rfl (le_refl _))).trans
      ((Set.prod_mono subset_rfl (Ioo_subset_Icc_self.trans hsub)).trans hBU))
  have hEsmall : E ⊆ Ioo (S/4) ((S+H)/2) := by
    intro t ht
    exact ⟨by linarith only [ht.1,hS],by linarith only [ht.2,hSH]⟩
  have hEP : ∀ᵐ t ∂volume.restrict E,
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice B u t 1 ∧ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice B u t (-1)) ∧
      MemLp (fun x => u (x,t)) p.q (volume.restrict D) ∧
      MemLp (fun x => G (x,t)) p.q (volume.restrict D) ∧
      PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => u (x,t)) (fun x => (G (x,t)).toVec) :=
    hgood.filter_mono (ae_mono (Measure.restrict_mono hEsmall le_rfl))
  have hEvol : volume E = ENNReal.ofReal (S/2) := by
    rw [Real.volume_Ioo,show S-S/2=S/2 by ring]
  obtain ⟨tstar,htstar,hprops,hbound⟩ := exists_good_time_with_lintegral_budget volume E
    measurableSet_Ioo _ hEP F _ (by rw [hEvol]; exact ENNReal.ofReal_pos.mpr (by linarith only [hS]))
    (by rw [hEvol]; exact ENNReal.ofReal_ne_top)
    (hFm.mono_measure (Measure.restrict_mono hEsub le_rfl)) hFbudget
  refine ⟨tstar,htstar,hprops.1,hprops.2.1,hprops.2.2.1,hprops.2.2.2,hbound.trans_eq ?_⟩
  rw [hEvol,← ENNReal.ofReal_div_of_pos (by linarith only [hS] : 0 < S/2)]
  congr 1
  field_simp

/-- The deterministic source decay threshold lies below the Chebyshev level.
The constants use only the structural energy coefficient and the fixed lower
bound for the plateau measure. -/
private theorem deterministic_negative_moment_threshold
    (p C m N S t d v : ℝ) (hp : 2 < p) (hC : 0 < C) (hm : 0 < m)
    (hN : 0 < N) (hSt : S ≤ t) (hd : 0 < d) (hmv : m ≤ v)
    (hbudget : d ≤ C*N^(2-p)+C*(t-S)) :
    (2*C/m)^(-1/(p-2))*N*(1+N^(p-2)*(t-S))^(-1/(p-2)) ≤
      (2*d/v)^(-1/(p-2)) := by
  have hv : 0 < v := hm.trans_le hmv
  have hpow : 0 < 1+N^(p-2)*(t-S) :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (Real.rpow_pos_of_pos hN _).le (sub_nonneg.mpr hSt))
  have hrecip : N^(2-p)*N^(p-2) = 1 := by
    rw [← Real.rpow_add hN,show (2-p)+(p-2)=0 by ring,Real.rpow_zero]
  have hident : N^(2-p)*(1+N^(p-2)*(t-S)) = N^(2-p)+(t-S) := by
    calc
      _ = N^(2-p)+(N^(2-p)*N^(p-2))*(t-S) := by ring
      _ = _ := by rw [hrecip,one_mul]
  have hupper : 2*d/v ≤ (2*C/m)*N^(2-p)*(1+N^(p-2)*(t-S)) := by
    calc
      _ ≤ 2*(C*N^(2-p)+C*(t-S))/v := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hbudget (by norm_num)) hv.le
      _ ≤ 2*(C*N^(2-p)+C*(t-S))/m := div_le_div_of_nonneg_left
        (by positivity) hm hmv
      _ = (2*C/m)*(N^(2-p)+(t-S)) := by ring
      _ = _ := by rw [← hident]; ring
  have hexp : (2-p)*(-1/(p-2)) = 1 := by
    calc
      _ = (p-2)/(p-2) := by ring
      _ = 1 := div_self (sub_pos.mpr hp).ne'

  have hscale : ((2*C/m)*N^(2-p)*(1+N^(p-2)*(t-S)))^(-1/(p-2)) =
      (2*C/m)^(-1/(p-2))*N*(1+N^(p-2)*(t-S))^(-1/(p-2)) := by
    rw [Real.mul_rpow (mul_nonneg (by positivity) (Real.rpow_nonneg hN.le _)) hpow.le,
      Real.mul_rpow (by positivity : 0 ≤ 2*C/m) (Real.rpow_nonneg hN.le _),
      ← Real.rpow_mul hN.le,hexp,Real.rpow_one]
  rw [← hscale]
  exact Real.rpow_le_rpow_of_nonpos (div_pos (by positivity) hv) hupper (by
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (sub_pos.mpr hp).le)

/-- A half-plateau lower bound transfers to the larger source ball at any
smaller deterministic threshold. -/
private theorem positive_measure_of_half_plateau {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (A B : Set α) (hAB : A ⊆ B)
    (u : α → ℝ) (threshold level m : ℝ) (hlevel : threshold ≤ level)
    (hm : ENNReal.ofReal m ≤ μ A)
    (hhalf : μ A/2 ≤ μ (A ∩ {x | level < u x})) :
    ENNReal.ofReal (m/2) ≤ μ {x | x ∈ B ∧ threshold < u x} := by
  calc
    _ = ENNReal.ofReal m/2 := by rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2)]; norm_num
    _ ≤ μ A/2 := ENNReal.div_le_div_right hm _
    _ ≤ μ (A ∩ {x | level < u x}) := hhalf
    _ ≤ _ := measure_mono (show A ∩ {x | level < u x} ⊆ {x | x ∈ B ∧ threshold < u x} from
      fun _ hx => ⟨hAB hx.1,hlevel.trans_lt hx.2⟩)

/-- A fixed positive spatial fraction, independent of the selected plateau. -/
private theorem fixed_fraction_from_positive_measure
    (m V : ℝ) (hm : 0 < m) (hV : 0 < V) :
    let ν := min (1/2) (m/(2*V))
    ν ∈ Ioo 0 1 ∧ ENNReal.ofReal ν*ENNReal.ofReal V ≤ ENNReal.ofReal (m/2) := by
  dsimp only
  have hν : 0 < min (1/2) (m/(2*V)) := lt_min (by norm_num) (by positivity)
  refine ⟨⟨hν,(min_le_left _ _).trans_lt (by norm_num)⟩,?_⟩
  rw [← ENNReal.ofReal_mul hν.le]
  apply ENNReal.ofReal_le_ofReal
  have hh := mul_le_mul_of_nonneg_right (min_le_right (1/2) (m/(2*V))) hV.le
  have heq : m/(2*V)*V=m/2 := by field_simp
  exact hh.trans_eq heq

/-- Restriction preserves the literal one-sided strong L2 Lebesgue trace. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice.mono {n : ℕ} {D E : Set (PParabolic.Space n)}
    {u : PParabolic.Space n × ℝ → ℝ} {t direction : ℝ}
    (h : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice E u t direction) (hDE : D ⊆ E) :
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice D u t direction := by
  refine ⟨h.1.mono_measure (Measure.restrict_mono hDE le_rfl),?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h.2
    (fun _ => bot_le)
  intro r
  apply mul_le_mul_of_nonneg_left _ bot_le
  apply lintegral_mono
  intro a
  exact eLpNorm_mono_measure _ (Measure.restrict_mono hDE le_rfl)

/-- The literal separator has the source negative-moment and half-plateau
bounds at almost every later original time. All endpoint trace predicates
are produced from the Raw bounded carrier, rather than added as time-path data. -/
private theorem exists_raw_literal_separator_ae_decay_constant (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (U : Set (PParabolic.Space n × ℝ))
      (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p U u G →
      (∀ᵐ y ∂volume.restrict U, 0 ≤ u y) → MemLp u ∞ (volume.restrict U) →
      ∀ (D : Set (PParabolic.Space n)) (hD : IsOpen D), IsCompact (closure D) → 0 < volume D →
      ∀ s H : ℝ, 0 < s → s < H → closure D ×ˢ Ioo 0 H ⊆ U →
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice D u s 1 → ∀ L : ℝ, 0 < L →
      ∀ φ : PParabolic.Space n → ℝ, HasCompactSupport φ → tsupport φ ⊆ D →
      (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) → ∀ z : PParabolic.Sobolev p hD,
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, z.val.fst x = φ x*(1-min 1 (2*max (L-u (x,s)) 0/L))) →
      ∀ A : Set (PParabolic.Space n), NullMeasurableSet A (PParabolic.FunctionSpaces.spatialMeasure D) →
      0 < (PParabolic.FunctionSpaces.spatialMeasure D) A → (∀ x ∈ A, z.val.fst x=1) →
      let d := fun t => (L/2)^(2-p.val)*(volume D).toReal+
        C*(t-s)*(∫ x, ‖z.val.snd x‖^p.val ∂PParabolic.FunctionSpaces.spatialMeasure D)
      let level := fun t => (2*d t/((PParabolic.FunctionSpaces.spatialMeasure D) A).toReal)^(-1/(p.val-2))
      ∀ᵐ t ∂volume.restrict (Ioo s H),
        (∫⁻ x, (ENNReal.ofReal (u (x,t)))^(2-p.val)*ENNReal.ofReal ((z.val.fst x)^p.val)
          ∂PParabolic.FunctionSpaces.spatialMeasure D) ≤ ENNReal.ofReal (d t) ∧
        (PParabolic.FunctionSpaces.spatialMeasure D) (A ∩ {x | u (x,t) ≤ level t}) ≤ (PParabolic.FunctionSpaces.spatialMeasure D) A/2 ∧
        (PParabolic.FunctionSpaces.spatialMeasure D) A/2 ≤ (PParabolic.FunctionSpaces.spatialMeasure D) (A ∩ {x | level t < u (x,t)}) := by
  obtain ⟨C,hC,hprop⟩ := exists_raw_literal_separator_negative_power_constant p hp
  refine ⟨C,hC,?_⟩
  intro n U u G hu hnon hbounded D hD hcD hDpos s H hs hsH hcover hslice L hL φ hcφ hsφ hφ z hz A hA hApos hplateau
  dsimp only
  let : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr (hcD.isBounded.subset subset_closure).measure_lt_top.ne
  have hDf : volume D ≠ (∞ : ℝ≥0∞) := (hcD.isBounded.subset subset_closure).measure_lt_top.ne
  have hDr : 0 < (volume D).toReal := ENNReal.toReal_pos hDpos.ne' hDf
  have hgrad : 0 ≤ ∫ x, ‖z.val.snd x‖^p.val ∂PParabolic.FunctionSpaces.spatialMeasure D :=
    integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
  have hinit : 0 < (L/2)^(2-p.val)*(volume D).toReal :=
    mul_pos (Real.rpow_pos_of_pos (by linarith only [hL]) _) hDr
  have htraces := raw_bounded_ae_two_sided_l2_slices hbounded D (lt_top_iff_ne_top.mpr hDf)
    0 H ((Set.prod_mono subset_closure subset_rfl).trans hcover)
  have hstsub : Ioo s H ⊆ Ioo 0 H := Ioo_subset_Ioo hs.le le_rfl
  filter_upwards [htraces.filter_mono (ae_mono (Measure.restrict_mono hstsub le_rfl)),
    ae_restrict_mem measurableSet_Ioo] with t ht hti
  have hQ : closure D ×ˢ Icc s t ⊆ U :=
    (Set.prod_mono subset_rfl (by
      intro r hr
      exact ⟨hs.trans_le hr.1,hr.2.trans_lt hti.2⟩)).trans hcover
  have he := hprop n U u G hu hnon hbounded D hD hcD s t hti.1 hQ hslice ht.2 L hL φ hcφ hsφ hφ z hz
  have htime : 0 ≤ C*(t-s) := mul_nonneg hC.le (sub_nonneg.mpr hti.1.le)
  have herr : 0 ≤ C*(t-s)*(∫ x, ‖z.val.snd x‖^p.val ∂PParabolic.FunctionSpaces.spatialMeasure D) := mul_nonneg htime hgrad
  have heq : ENNReal.ofReal ((L/2)^(2-p.val))*(PParabolic.FunctionSpaces.spatialMeasure D) univ =
      ENNReal.ofReal ((L/2)^(2-p.val)*(volume D).toReal) := by
    rw [PParabolic.FunctionSpaces.spatialMeasure,Measure.restrict_apply_univ,ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _),
      ENNReal.ofReal_toReal hDf]
  rw [heq,← ENNReal.ofReal_add hinit.le herr] at he
  refine ⟨he,?_⟩
  exact negative_moment_half_positive_set (PParabolic.FunctionSpaces.spatialMeasure D) A hA hApos
    (fun x => u (x,t)) z.val.fst ht.2.1.aestronglyMeasurable.aemeasurable hplateau p.val _ hp
    (add_pos_of_pos_of_nonneg hinit herr) he

/-- A deliberately nonoptimal structural power bound for the physical
Euclidean sum, sufficient for the separating-function energy. -/
private theorem norm_add_rpow_structural {E : Type*} [NormedAddCommGroup E]
    (A B : E) (p : ℝ) (hp : 0 ≤ p) :
    ‖A+B‖^p ≤ 2^p*(‖A‖^p+‖B‖^p) := by
  have hsum : ‖A+B‖ ≤ 2*max ‖A‖ ‖B‖ := by
    have hA := le_max_left ‖A‖ ‖B‖
    have hB := le_max_right ‖A‖ ‖B‖
    exact (norm_add_le _ _).trans (by linarith only [hA,hB])
  have hmax : (max ‖A‖ ‖B‖)^p ≤ ‖A‖^p+‖B‖^p := by
    rcases le_total ‖A‖ ‖B‖ with h | h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _)
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _)
  calc
    _ ≤ (2*max ‖A‖ ‖B‖)^p := Real.rpow_le_rpow (norm_nonneg _) hsum hp
    _ = 2^p*(max ‖A‖ ‖B‖)^p := Real.mul_rpow (by norm_num) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left hmax (by positivity)

/-- Pointwise separating-function energy with its exact active-set
physical gradient. No bound for the separator gradient is assumed. -/
private theorem separator_gradient_rpow_bound {n : ℕ} (p L v φ K : ℝ)
    (hp : 0 < p) (hL : 0 < L) (hφ0 : 0 ≤ φ) (_hφ1 : φ ≤ 1)
    (_hK : 0 ≤ K) (A G : PParabolic.HilbertVec n) (hA : ‖A‖ ≤ K) :
    ‖(1-min 1 (2*max (L-v) 0/L)) • A+
        (2*φ/L) • (if L/2 < v ∧ v < L then G else 0)‖^p ≤
      2^p*(K^p+(2/L)^p*(φ^p*‖if v < L then -G else 0‖^p)) := by
  have hprof := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.separator_profile_bounds L v 1 hL (by norm_num) (by norm_num)
  simp only [one_mul] at hprof
  have hfirst : ‖(1-min 1 (2*max (L-v) 0/L)) • A‖^p ≤ K^p := by
    apply Real.rpow_le_rpow (norm_nonneg _) _ hp.le
    rw [norm_smul,Real.norm_of_nonneg hprof.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hprof.2).trans hA
  have hactive : ‖if L/2 < v ∧ v < L then G else 0‖ ≤ ‖if v < L then -G else 0‖ := by
    by_cases h : L/2 < v ∧ v < L
    · rw [if_pos h,if_pos h.2,norm_neg]
    · simp only [h,if_false,norm_zero]
      exact norm_nonneg _
  have hsecond : ‖(2*φ/L) • (if L/2 < v ∧ v < L then G else 0)‖^p ≤
      (2/L)^p*(φ^p*‖if v < L then -G else 0‖^p) := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),
      Real.mul_rpow (by positivity : 0 ≤ 2*φ/L) (norm_nonneg _)]
    have hfactor : (2*φ/L)^p = (2/L)^p*φ^p := by
      rw [show 2*φ/L=(2/L)*φ by ring,Real.mul_rpow (by positivity) hφ0]
    rw [hfactor,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hactive hp.le)
      (Real.rpow_nonneg hφ0 _)
  exact (norm_add_rpow_structural _ _ p hp.le).trans
    (mul_le_mul_of_nonneg_left (add_le_add hfirst hsecond) (by positivity))

/-- Integrated separating-function energy from the actual slice truncation
budget. The favorable active-set gradient is retained literally. -/
private theorem separator_gradient_lintegral_budget {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {n : ℕ} (p L K : ℝ) (hp : 0 < p) (hL : 0 < L) (hK : 0 ≤ K)
    (u φ : α → ℝ) (A G Ψ : α → PParabolic.HilbertVec n)
    (hφ : ∀ᵐ x ∂μ, 0 ≤ φ x ∧ φ x ≤ 1) (hA : ∀ᵐ x ∂μ, ‖A x‖ ≤ K)
    (hΨ : ∀ᵐ x ∂μ, Ψ x=(1-min 1 (2*max (L-u x) 0/L)) • A x+
      (2*φ x/L) • (if L/2 < u x ∧ u x < L then G x else 0)) :
    (∫⁻ x, ENNReal.ofReal (‖Ψ x‖^p) ∂μ) ≤ ENNReal.ofReal (2^p)*
      (ENNReal.ofReal (K^p)*μ univ+ENNReal.ofReal ((2/L)^p)*
        (∫⁻ x, ENNReal.ofReal ((φ x)^p*‖if u x < L then -G x else 0‖^p) ∂μ)) := by
  have hb : (∫⁻ x, ENNReal.ofReal (‖Ψ x‖^p) ∂μ) ≤
      ∫⁻ x, ENNReal.ofReal (2^p)*
        (ENNReal.ofReal (K^p)+ENNReal.ofReal ((2/L)^p)*
          ENNReal.ofReal ((φ x)^p*‖if u x < L then -G x else 0‖^p)) ∂μ := by
    apply lintegral_mono_ae
    filter_upwards [hφ,hA,hΨ] with x hφx hAx hΨx
    have hh := ENNReal.ofReal_le_ofReal (separator_gradient_rpow_bound p L (u x) (φ x) K
      hp hL hφx.1 hφx.2 hK (A x) (G x) hAx)
    have hφ0 := hφx.1
    rw [← hΨx,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by positivity)] at hh
    exact hh
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_add_left measurable_const _,lintegral_const,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hb
  exact hb
@[expose] def _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.separatorProfile (L r : ℝ) : ℝ :=
  1 - min 1 (2 * max (L-r) 0 / L)

private theorem separatorProfile_lipschitz (L : ℝ) (hL : 0 < L) :
    LipschitzWith (Real.toNNReal (2/L)) (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.separatorProfile L) := by
  let K : ℝ≥0 := Real.toNNReal (2/L)
  have hK : (K : ℝ) = 2/L := Real.coe_toNNReal (2/L) (div_nonneg (by positivity) hL.le)
  have hbase : LipschitzWith 1 (fun r : ℝ => max (L-r) 0) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, Real.dist_eq]
    have hh := abs_sup_sub_sup_le_abs (L-x) (L-y) 0
    calc
      |max (L-x) 0 - max (L-y) 0| ≤ |(L-x)-(L-y)| := hh
      _ = |y-x| := by congr 1; ring
      _ = |x-y| := by rw [show y-x = -(x-y) by ring, abs_neg]
      _ = (1:ℝ≥0) * |x-y| := by simp
  have hscale : LipschitzWith K (fun r : ℝ => (2/L) * max (L-r) 0) := by
    have hs := (lipschitzWith_smul (2/L)).comp hbase
    have hnorm : ‖(2/L : ℝ)‖₊ = K := by
      apply NNReal.coe_injective
      change ‖(2/L : ℝ)‖ = (K : ℝ)
      rw [Real.norm_eq_abs, abs_of_pos (div_pos (by positivity) hL), hK]
    simpa only [Function.comp_def, hnorm, one_mul, mul_one, smul_eq_mul] using hs
  have hmin : LipschitzWith K
      (fun r : ℝ => min 1 ((2/L) * max (L-r) 0)) := by
    have hm := (LipschitzWith.const (1:ℝ)).min hscale
    simpa [K, max_eq_right (show (0:ℝ≥0) ≤ K from bot_le)] using hm
  have hprofile : LipschitzWith K
      (fun r : ℝ => 1-min 1 ((2/L) * max (L-r) 0)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hh := hmin.dist_le_mul x y
    rw [Real.dist_eq] at hh ⊢
    calc
      |(1-min 1 ((2/L)*max (L-x) 0)) - (1-min 1 ((2/L)*max (L-y) 0))| =
          |min 1 ((2/L)*max (L-x) 0) - min 1 ((2/L)*max (L-y) 0)| := by
            rw [show (1-min 1 ((2/L)*max (L-x) 0)) -
              (1-min 1 ((2/L)*max (L-y) 0)) =
                -(min 1 ((2/L)*max (L-x) 0) - min 1 ((2/L)*max (L-y) 0)) by ring,
              abs_neg]
      _ ≤ (K:ℝ) * |x-y| := hh
  have heq : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.separatorProfile L = fun r : ℝ => 1-min 1 ((2/L) * max (L-r) 0) := by
    funext r
    simp only [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.separatorProfile]
    congr 1
    field_simp
  rw [heq]
  exact hprofile

private theorem separatorProfile_zero (L : ℝ) (hL : 0 < L) : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.separatorProfile L 0 = 0 := by
  rw [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.separatorProfile, sub_zero, max_eq_left hL.le]
  have hdiv : 2 * L / L = 2 := by field_simp
  rw [hdiv]
  norm_num

private theorem separatorProfile_low (L r : ℝ) (hL : 0 < L) (hr : r ≤ L/2) :
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.separatorProfile L r = 0 := by
  have hmax : max (L-r) 0 = L-r := max_eq_left (by linarith)
  have hratio : 1 ≤ 2*(L-r)/L := (le_div_iff₀ hL).2 (by nlinarith)
  rw [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.separatorProfile, hmax, min_eq_left hratio, sub_self]

private theorem separatorProfile_mid (L r : ℝ) (hL : 0 < L)
    (hlo : L/2 < r) (hhi : r < L) :
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.separatorProfile L r = 2*r/L-1 := by
  have hmax : max (L-r) 0 = L-r := max_eq_left (by linarith)
  have hratio : 2*(L-r)/L ≤ 1 := (div_le_iff₀ hL).2 (by nlinarith)
  rw [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.separatorProfile, hmax, min_eq_right hratio]
  field_simp
  ring

private theorem separatorProfile_high (L r : ℝ) (_hL : 0 < L) (hr : L ≤ r) :
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.separatorProfile L r = 1 := by
  rw [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.separatorProfile, max_eq_right (by linarith : L-r ≤ 0)]
  simp

private theorem separatorProfile_deriv_low (L r : ℝ) (hL : 0 < L) (hr : r < L/2) :
    deriv (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.separatorProfile L) r = 0 := by
  have hN : Iio (L/2) ∈ 𝓝 r := isOpen_Iio.mem_nhds hr
  have he : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.separatorProfile L =ᶠ[𝓝 r] fun _ : ℝ => 0 := by
    filter_upwards [hN] with y hy
    exact separatorProfile_low L y hL hy.le
  have hd := he.deriv_eq
  simpa only [deriv_const] using hd

private theorem separatorProfile_deriv_mid (L r : ℝ) (hL : 0 < L)
    (hlo : L/2 < r) (hhi : r < L) :
    deriv (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.separatorProfile L) r = 2/L := by
  have hN : Ioo (L/2) L ∈ 𝓝 r := isOpen_Ioo.mem_nhds ⟨hlo,hhi⟩
  have he : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.separatorProfile L =ᶠ[𝓝 r] fun y : ℝ => 2*y/L-1 := by
    filter_upwards [hN] with y hy
    exact separatorProfile_mid L y hL hy.1 hy.2
  have hlin : deriv (fun y : ℝ => 2*y/L-1) r = 2/L := by
    have hlin' := (((hasDerivAt_id r).const_mul (2/L)).sub_const 1)
    have hfun : (fun y : ℝ => 2*y/L-1) = fun y => (2/L)*y-1 := by
      funext y
      ring
    rw [hfun]
    calc
      deriv (fun y : ℝ => (2/L)*y-1) r = (2/L)*1 := hlin'.deriv
      _ = 2/L := by ring
  rw [he.deriv_eq, hlin]

private theorem separatorProfile_deriv_high (L r : ℝ) (hL : 0 < L) (hr : L < r) :
    deriv (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.separatorProfile L) r = 0 := by
  have hN : Ioi L ∈ 𝓝 r := isOpen_Ioi.mem_nhds hr
  have he : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.separatorProfile L =ᶠ[𝓝 r] fun _ : ℝ => 1 := by
    filter_upwards [hN] with y hy
    exact separatorProfile_high L y hL hy.le
  have hd := he.deriv_eq
  simpa only [deriv_const] using hd

private theorem separatorProfile_gradient_derivative
    {n : ℕ} {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hl : PParabolic.Analysis.HasLipschitzBoundary D) (p : PParabolic.Exponent)
    (u : PParabolic.FunctionSpaces.W1pFunction D p.q) (L : ℝ) (hL : 0 < L) :
    ∀ᵐ x ∂volume.restrict D, ∀ i,
      deriv (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.separatorProfile L) (u.toFun x) * u.grad x i =
        (2/L) * (if L/2 < u.toFun x ∧ u.toFun x < L then u.grad x i else 0) := by
  have hzero :=
    (PParabolic.FunctionSpaces.Internal.lipschitz_sobolev_composition D hD hb hl p u (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.separatorProfile L)
      (Real.toNNReal (2/L)) (separatorProfile_lipschitz L hL)).2.1
  filter_upwards [hzero (L/2), hzero L] with x hhalf htop
  intro i
  rcases lt_trichotomy (u.toFun x) (L/2) with hlo | heqlo | hhi
  · have hfalse : ¬ (L/2 < u.toFun x ∧ u.toFun x < L) := by
      intro hh
      exact (not_lt_of_ge hlo.le) hh.1
    rw [separatorProfile_deriv_low L _ hL hlo]
    simp only [hfalse, if_false, mul_zero, zero_mul]
  · have hg := congrFun (hhalf heqlo) i
    rw [heqlo, hg]
    simp
  · rcases lt_trichotomy (u.toFun x) L with hmid | heqhi | hhigh
    · have htrue : L/2 < u.toFun x ∧ u.toFun x < L := ⟨hhi,hmid⟩
      rw [separatorProfile_deriv_mid L _ hL hhi hmid]
      simp [htrue]
    · have hg := congrFun (htop heqhi) i
      rw [heqhi, hg]
      simp
    · have hfalse : ¬ (L/2 < u.toFun x ∧ u.toFun x < L) := by
        intro hh
        exact (not_lt_of_ge hhigh.le) hh.2
      rw [separatorProfile_deriv_high L _ hL hhigh]
      simp only [hfalse, if_false, mul_zero, zero_mul]

private theorem exists_w1p_separator_product
    {n : ℕ} {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hl : PParabolic.Analysis.HasLipschitzBoundary D) (p : PParabolic.Exponent)
    (u : PParabolic.FunctionSpaces.W1pFunction D p.q) (L : ℝ) (hL : 0 < L)
    (φ : PParabolic.Space n → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hcφ : HasCompactSupport φ) :
    ∃ w : PParabolic.FunctionSpaces.W1pFunction D p.q,
      w.toFun = (fun x => φ x * PParabolic.Regularity.Internal.LocalEnergy.Degenerate.separatorProfile L (u.toFun x)) ∧
      ∀ᵐ x ∂volume.restrict D, ∀ i,
        w.grad x i =
          φ x * deriv (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.separatorProfile L) (u.toFun x) * u.grad x i +
            PParabolic.Regularity.Internal.LocalEnergy.Degenerate.separatorProfile L (u.toFun x) * fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i) := by
  obtain ⟨v, hv, hvg⟩ :=
    (PParabolic.FunctionSpaces.Internal.lipschitz_sobolev_composition D hD hb hl p u (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.separatorProfile L)
      (Real.toNNReal (2/L)) (separatorProfile_lipschitz L hL)).1
  let w := PParabolic.FunctionSpaces.Internal.BoundaryTrace.compactSmooth_mul p hD v φ hφ hcφ
  refine ⟨w, ?_, ?_⟩
  · funext x
    change φ x * v.toFun x = φ x * PParabolic.Regularity.Internal.LocalEnergy.Degenerate.separatorProfile L (u.toFun x)
    rw [hv]
    simp only [Function.comp_apply]
  · filter_upwards [hvg] with x hx
    intro i
    change φ x * v.grad x i + v.toFun x * fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i) = _
    rw [hx i, hv]
    simp only [Function.comp_apply]
    ring

private theorem exists_w1p_separator_source_gradient
    {n : ℕ} {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hl : PParabolic.Analysis.HasLipschitzBoundary D) (p : PParabolic.Exponent)
    (u : PParabolic.FunctionSpaces.W1pFunction D p.q) (L : ℝ) (hL : 0 < L)
    (φ : PParabolic.Space n → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hcφ : HasCompactSupport φ) :
    ∃ w : PParabolic.FunctionSpaces.W1pFunction D p.q,
      w.toFun = (fun x => φ x * PParabolic.Regularity.Internal.LocalEnergy.Degenerate.separatorProfile L (u.toFun x)) ∧
      ∀ᵐ x ∂volume.restrict D,
        PParabolic.HilbertVec.ofVec (w.grad x) =
          PParabolic.Regularity.Internal.LocalEnergy.Degenerate.separatorProfile L (u.toFun x) • PParabolic.FunctionSpaces.smoothSpatialGradient φ x +
            (2*φ x/L) •
              (if L/2 < u.toFun x ∧ u.toFun x < L then
                PParabolic.HilbertVec.ofVec (u.grad x) else 0) := by
  obtain ⟨w, hwval, hwgrad⟩ :=
    exists_w1p_separator_product hD hb hl p u L hL φ hφ hcφ
  have hderiv := separatorProfile_gradient_derivative hD hb hl p u L hL
  refine ⟨w, hwval, ?_⟩
  filter_upwards [hwgrad, hderiv] with x hx hg
  apply PiLp.ext
  intro i
  simp only [PParabolic.HilbertVec.ofVec, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, PParabolic.FunctionSpaces.smoothSpatialGradient]
  have hcoord : (if L/2 < u.toFun x ∧ u.toFun x < L then
      PParabolic.HilbertVec.ofVec (u.grad x) else 0) i =
        if L/2 < u.toFun x ∧ u.toFun x < L then u.grad x i else 0 := by
    by_cases hh : L/2 < u.toFun x ∧ u.toFun x < L
    · simp [hh, PParabolic.HilbertVec.ofVec]
    · simp [hh]
  rw [hx i, mul_assoc, hg i, hcoord]
  ring


/-- The actual selected spatial representative supplies a full Sobolev
separator class and its literal physical product gradient. -/
private theorem exists_literal_separator_sobolev_class {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hl : PParabolic.Analysis.HasLipschitzBoundary D) (u : PParabolic.Space n → ℝ) (G : PParabolic.Space n → PParabolic.HilbertVec n)
    (hu : MemLp u p.q (volume.restrict D)) (hG : MemLp G p.q (volume.restrict D))
    (hw : PParabolic.FunctionSpaces.HasWeakGradientOn D u (fun x => (G x).toVec))
    (L : ℝ) (hL : 0 < L) (φ : PParabolic.Space n → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcφ : HasCompactSupport φ) :
    ∃ z : PParabolic.Sobolev p ho,
      (∀ᵐ x ∂volume.restrict D, z.val.fst x=φ x*(1-min 1 (2*max (L-u x) 0/L))) ∧
      (∀ᵐ x ∂volume.restrict D, z.val.snd x=
        (1-min 1 (2*max (L-u x) 0/L)) • PParabolic.FunctionSpaces.smoothSpatialGradient φ x+
          (2*φ x/L) • (if L/2 < u x ∧ u x < L then G x else 0)) := by
  let v : PParabolic.FunctionSpaces.W1pFunction D p.q :=
    { toFun := u
      grad := fun x => (G x).toVec
      memLp := hu
      gradMemLp := fun i => hG.eval_piLp i
      hasWeakGradient := hw }
  obtain ⟨w,hwval,hwgrad⟩ := exists_w1p_separator_source_gradient ho hb hl p v L hL φ hφ hcφ
  have hgw : MemLp (fun x => PParabolic.HilbertVec.ofVec (w.grad x)) p.q (volume.restrict D) :=
    MemLp.of_eval_piLp w.gradMemLp
  let q : PParabolic.FunctionSpaces.SobolevLpPair p D := WithLp.toLp p.q
    (w.memLp.toLp w.toFun,hgw.toLp (fun x => PParabolic.HilbertVec.ofVec (w.grad x)))
  have hqv : (q.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] w.toFun := w.memLp.coeFn_toLp
  have hqg : (q.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict D]
      (fun x => PParabolic.HilbertVec.ofVec (w.grad x)) := hgw.coeFn_toLp
  have hq : PParabolic.FunctionSpaces.Internal.IsSobolevPair p D q :=
    (PParabolic.FunctionSpaces.Internal.isSobolevPair_iff_exists_w1p p q).mpr ⟨w,hqv,hqg⟩
  refine ⟨⟨q,hq⟩,?_,?_⟩
  · filter_upwards [hqv] with x hx
    rw [hx,hwval]
    rfl
  · filter_upwards [hqg,hwgrad] with x hx hg
    rw [hx,hg]
    change PParabolic.Regularity.Internal.LocalEnergy.Degenerate.separatorProfile L (u x) • PParabolic.FunctionSpaces.smoothSpatialGradient φ x+
      (2*φ x/L) • (if L/2 < u x ∧ u x < L then PParabolic.HilbertVec.ofVec ((G x).toVec) else 0)=_
    rw [PParabolic.HilbertVec.ofVec_toVec]
    rfl

/-- The source intrinsic powers cancel from the separator slice budget. -/
private theorem intrinsic_separator_budget_identity (p a N S0 : ℝ)
    (ha : 0 < a) (hN : 0 < N) (hS0 : 0 < S0) :
    let L := a*N
    let S := N^(2-p)*S0
    (2/L)^p*((L^2+L^p*S)/S) = 2^p*(a^(2-p)/S0+1) := by
  dsimp only
  have hL : 0 < a*N := mul_pos ha hN
  have hLp : (a*N)^p ≠ 0 := (Real.rpow_pos_of_pos hL _).ne'
  have hNp : N^(2-p) ≠ 0 := (Real.rpow_pos_of_pos hN _).ne'
  have hpower : (a*N)^(2-p) = (a*N)^2/(a*N)^p := by
    rw [Real.rpow_sub hL,Real.rpow_two]
  have hscale : (a*N)^2 = a^(2-p)*N^(2-p)*(a*N)^p := by
    rw [Real.mul_rpow ha.le hN.le] at hpower
    exact (eq_div_iff hLp).mp hpower |>.symm
  rw [Real.div_rpow (by norm_num : (0:ℝ) ≤ 2) hL.le]
  field_simp
  nlinarith only [hscale]

/-- The initial separator negative moment has the exact intrinsic height
factor used in the deterministic source energy. -/
private theorem intrinsic_separator_initial_energy (p a N : ℝ) (ha : 0 < a) (hN : 0 < N) :
    (a*N/2)^(2-p) = (a/2)^(2-p)*N^(2-p) := by
  rw [show a*N/2=(a/2)*N by ring,Real.mul_rpow (by positivity) hN.le]

/-- A structural choice of the common separator coefficient bounds its
linear moment at the persistence top, independently of the solution height. -/
private theorem separator_linear_energy_at_persistence_top
    (p C A N S0 tstar : ℝ) (hC : 0 ≤ C) (hA : A ≤ C/2)
    (hN : 0 < N) (hS0 : S0 ≤ 1/2) (htstar : 0 ≤ tstar) :
    A*N^(2-p)+C*(N^(2-p)*S0-tstar) ≤ C*N^(2-p) := by
  have hNp := (Real.rpow_pos_of_pos hN (2-p)).le
  have hfirst := mul_le_mul_of_nonneg_right hA hNp
  have hsecond := mul_le_mul_of_nonneg_left hS0 hNp
  have hthird := mul_le_mul_of_nonneg_left hsecond hC
  have htime := mul_nonneg hC htstar
  nlinarith only [hfirst,hthird,htime]
/-- A one-sided L2 Lebesgue slice remains a slice after spatial restriction. -/
private theorem IsL2LebesgueSlice.mono_spatial {n : ℕ} {D E : Set (PParabolic.Space n)}
    {u : PParabolic.Space n × ℝ → ℝ} {t direction : ℝ}
    (hDE : D ⊆ E) (h : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice E u t direction) :
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice D u t direction := by
  let hμ : volume.restrict D ≤ volume.restrict E := Measure.restrict_mono hDE le_rfl
  refine ⟨h.1.mono_measure hμ, ?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h.2
  · intro z
    exact bot_le
  · intro z
    have hinner : (∫⁻ a in Ioo 0 z,
        eLpNorm (fun x => u (x,t+direction*a)-u (x,t)) 2
          (volume.restrict D)) ≤
        ∫⁻ a in Ioo 0 z,
          eLpNorm (fun x => u (x,t+direction*a)-u (x,t)) 2
            (volume.restrict E) := by
      apply lintegral_mono
      intro a
      exact eLpNorm_mono_measure _ hμ
    calc
      ENNReal.ofReal z⁻¹ * _ ≤ ENNReal.ofReal z⁻¹ * _ := by gcongr
      _ = _ := rfl

/-- The Raw positive-level persistence estimate applies on any carrier
containing the radius-four cylinder. The resulting good-time slices lie in the
initial ball. -/
private theorem raw_positive_level_persistence_unit {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ cp : ℝ, 0 < cp ∧ ∀ δ : ℝ, δ ∈ Ioo 0 1 →
      ∀ N H : ℝ, 0 < N → N^(2-p.val)*(cp*δ^(p.val+1)) < H →
      ∀ U : Set (PParabolic.Space n × ℝ), IsOpen U →
        PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo (0:ℝ) H ⊆ U →
      ∀ u : PParabolic.Space n × ℝ → ℝ, ∀ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.IsWeakSupersolutionWith p U u G →
        (∀ᵐ z ∂volume.restrict U, 0 ≤ u z) →
        PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.euclideanBall (n := n) 3) u 0 1 →
        ENNReal.ofReal δ * volume (PParabolic.euclideanBall (n := n) 1) ≤
          volume {x : PParabolic.Space n | x ∈ PParabolic.euclideanBall 1 ∧ N < u (x,0)} →
        ∀ t ∈ Ioo (0:ℝ) (N^(2-p.val)*(cp*δ^(p.val+1))),
          PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.euclideanBall (n := n) 3) u t (-1) →
          ENNReal.ofReal (δ/8) * volume (PParabolic.euclideanBall (n := n) 1) ≤
            volume {x : PParabolic.Space n | x ∈ PParabolic.euclideanBall 1 ∧ δ*N/8 < u (x,t)} := by
  obtain ⟨C,hC,hpersist⟩ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_positive_level_persistence_constant n hn p hp
  refine ⟨C⁻¹, inv_pos.mpr hC, ?_⟩
  intro δ hδ N H hN hS U hU hcover u G hraw hnonneg hs hseed t ht hgood
  have hCne : C ≠ 0 := ne_of_gt hC
  have hendpoint : N^(2-p.val)*(C⁻¹*δ^(p.val+1)) =
      N^(2-p.val)*δ^(p.val+1)/C := by
    field_simp [hCne]
  have hsourceEnd :
      N^(2-p.val)*δ^(p.val+1)/C < H := by
    calc
      _ = N^(2-p.val)*(C⁻¹*δ^(p.val+1)) := hendpoint.symm
      _ < H := hS
  have hcover2 :
      PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) (2*(1:ℝ)) ×ˢ
        Ioo (0:ℝ) (N^(2-p.val)*δ^(p.val+1)*(1:ℝ)^p.val/C) ⊆ U := by
    intro z hz
    apply hcover
    refine ⟨?_, ?_⟩
    · have hx2 : z.1 ∈ PParabolic.euclideanBall (n := n) 2 := by
        simpa only [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero, mul_one] using hz.1
      change PParabolic.spatialLength z.1 < 4
      change PParabolic.spatialLength z.1 < 2 at hx2
      linarith
    · have hzt : z.2 ∈ Ioo (0:ℝ) (N^(2-p.val)*δ^(p.val+1)/C) := by
        simpa only [Real.one_rpow, mul_one] using hz.2
      exact ⟨hzt.1, lt_trans hzt.2 hsourceEnd⟩
  have hsSmall : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
      (PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) (3*(1:ℝ)/2)) u 0 1 := by
    apply IsL2LebesgueSlice.mono_spatial ?_ hs
    intro x hx
    rw [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero] at hx
    change PParabolic.spatialLength x < 3*(1:ℝ)/2 at hx
    change PParabolic.spatialLength x < 3
    linarith
  have hgoodSmall : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
      (PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) (3*(1:ℝ)/2)) u t (-1) := by
    apply IsL2LebesgueSlice.mono_spatial ?_ hgood
    intro x hx
    rw [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero] at hx
    change PParabolic.spatialLength x < 3*(1:ℝ)/2 at hx
    change PParabolic.spatialLength x < 3
    linarith
  have htSource : t ∈ Ioo (0:ℝ)
      (N^(2-p.val)*δ^(p.val+1)*(1:ℝ)^p.val/C) := by
    simpa only [Real.one_rpow, mul_one, hendpoint] using ht
  have hout := hpersist 1 N δ 0 (0 : PParabolic.Space n)
    (by norm_num) hN hδ.1 (le_of_lt hδ.2) U u G hU
    (by simpa only [zero_add] using hcover2) hraw hnonneg hsSmall
    (by simpa only [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero] using hseed)
    t (by simpa only [zero_add] using htSource) hgoodSmall
  simpa only [Real.one_rpow, mul_one, hendpoint, PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero] using hout

/-- Same-slice selection on the original Raw carrier. Both trace directions,
the original spatial gradient, and the quantitative retained-gradient budget
are obtained simultaneously from the source data. -/
private theorem exists_raw_later_slice_in_terminal_fraction (p : PParabolic.Exponent)
    (η : ℝ) (hη : η ∈ Ioo 0 (1/2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (U : Set (PParabolic.Space n × ℝ))
      (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p U u G →
      (∀ᵐ y ∂volume.restrict U, 0 ≤ u y) → MemLp u ∞ (volume.restrict U) →
      ∀ (D B : Set (PParabolic.Space n)), IsOpen D → IsCompact (closure D) →
      volume B < (∞ : ℝ≥0∞) → ∀ S H : ℝ, 0 < S → S < H →
      closure D ×ˢ Ioo 0 H ⊆ U → B ×ˢ Ioo 0 H ⊆ U →
      ∀ (f : PParabolic.Space n → ℝ) (L : NNReal), ContDiff ℝ (⊤ : ℕ∞) f →
      LipschitzWith L f → (∀ x, 0 ≤ f x ∧ f x ≤ 1) → tsupport f ⊆ D →
      ∀ M : ℝ, 0 ≤ M → (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient f x‖ ≤ M) →
      ∀ k : ℝ, 0 < k → PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice D u 0 1 →
      ∃ tstar ∈ Ioo ((1-η)*S) S,
        (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice B u tstar 1 ∧ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice B u tstar (-1)) ∧
        MemLp (fun x => u (x,tstar)) p.q (volume.restrict D) ∧
        MemLp (fun x => G (x,tstar)) p.q (volume.restrict D) ∧
        PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => u (x,tstar)) (fun x => (G (x,tstar)).toVec) ∧
        (∫⁻ x in D, ENNReal.ofReal (‖if u (x,tstar) < k then -G (x,tstar) else 0‖^p.val*(f x)^p.val)) ≤
          ENNReal.ofReal (C*(k^2+k^p.val*M^p.val*S)*(volume D).toReal/(η*S)) := by
  have hηpos := hη.1
  obtain ⟨C,hC,henergy⟩ := exists_initial_trace_truncation_uniform_budget_constant p
  refine ⟨C,hC,?_⟩
  intro n U u G hu hnon hbounded D B hD hcD hB S H hS hSH hDU hBU f L hf hL hf01 hsf M hM hgrad k hk htrace
  have hcover : D ×ˢ Ioo 0 S ⊆ U :=
    (Set.prod_mono subset_closure (Ioo_subset_Ioo le_rfl hSH.le)).trans hDU
  have hnonQ : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 S, 0 ≤ u y := by
    simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod] using
      hnon.filter_mono (ae_mono (Measure.restrict_mono hcover le_rfl))
  have hclosed : closure D ×ˢ Ioo 0 S ⊆ U :=
    (Set.prod_mono subset_rfl (Ioo_subset_Ioo le_rfl hSH.le)).trans hDU
  have hbudget := henergy n U u G hu D hD hcD S hS hclosed hnonQ f L hf hL hf01 hsf M hM hgrad k hk htrace
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 S
  have hum : AEMeasurable u μ := by
    simpa only [μ,PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod] using
      (hu.1.1.mono_measure (Measure.restrict_mono hcover le_rfl)).aemeasurable
  have hGm : AEMeasurable G μ := by
    simpa only [μ,PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod] using
      (hu.1.2.1.mono_measure (Measure.restrict_mono hcover le_rfl)).aemeasurable
  let A := fun y : PParabolic.Space n × ℝ => ENNReal.ofReal (‖if u y < k then -G y else 0‖^p.val*(f y.1)^p.val)
  have hAm : AEMeasurable A μ := aemeasurable_lower_truncation_gradient_energy p k u
    (fun y => f y.1) G hum hGm (hf.continuous.comp continuous_fst).aemeasurable
  let F := fun t : ℝ => ∫⁻ x in D, A (x,t)
  let E := Ioo ((1-η)*S) S
  have hleft : S/2 ≤ (1-η)*S := by nlinarith only [hη.2,hS]
  have hEsub : E ⊆ Ioo 0 S := by
    intro t ht
    exact ⟨by linarith only [ht.1,hS,hleft],ht.2⟩
  have hFm : AEMeasurable F (volume.restrict (Ioo 0 S)) := hAm.lintegral_prod_left'
  have hFbudget : ∫⁻ t in E, F t ≤ ENNReal.ofReal (C*(k^2+k^p.val*M^p.val*S)*(volume D).toReal) := by
    calc
      _ ≤ ∫⁻ t in Ioo 0 S, F t := lintegral_mono_set hEsub
      _ = ∫⁻ y, A y ∂μ := (lintegral_prod_symm A hAm).symm
      _ ≤ _ := hbudget
  have hab : S/4 < (S+H)/2 := by linarith only [hS,hSH]
  have hsub : Icc (S/4) ((S+H)/2) ⊆ Ioo 0 H := by
    intro t ht
    exact ⟨by linarith only [ht.1,hS,hleft],by linarith only [ht.2,hSH]⟩
  have hgood := raw_ae_good_spatial_slices hu hbounded D B hD hcD hB (S/4) ((S+H)/2)
    hab ((Set.prod_mono subset_rfl hsub).trans hDU)
    ((Set.prod_mono subset_rfl (Ioo_subset_Ioo le_rfl (le_refl _))).trans
      ((Set.prod_mono subset_rfl (Ioo_subset_Icc_self.trans hsub)).trans hBU))
  have hEsmall : E ⊆ Ioo (S/4) ((S+H)/2) := by
    intro t ht
    exact ⟨by linarith only [ht.1,hS,hleft],by linarith only [ht.2,hSH]⟩
  have hEP : ∀ᵐ t ∂volume.restrict E,
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice B u t 1 ∧ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice B u t (-1)) ∧
      MemLp (fun x => u (x,t)) p.q (volume.restrict D) ∧
      MemLp (fun x => G (x,t)) p.q (volume.restrict D) ∧
      PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => u (x,t)) (fun x => (G (x,t)).toVec) :=
    hgood.filter_mono (ae_mono (Measure.restrict_mono hEsmall le_rfl))
  have hEvol : volume E = ENNReal.ofReal (η*S) := by
    rw [Real.volume_Ioo,show S-(1-η)*S=η*S by ring]
  obtain ⟨tstar,htstar,hprops,hbound⟩ := exists_good_time_with_lintegral_budget volume E
    measurableSet_Ioo _ hEP F _ (by rw [hEvol]; exact ENNReal.ofReal_pos.mpr (by positivity))
    (by rw [hEvol]; exact ENNReal.ofReal_ne_top)
    (hFm.mono_measure (Measure.restrict_mono hEsub le_rfl)) hFbudget
  refine ⟨tstar,htstar,hprops.1,hprops.2.1,hprops.2.2.1,hprops.2.2.2,hbound.trans_eq ?_⟩
  rw [hEvol,← ENNReal.ofReal_div_of_pos (by positivity : 0 < η*S)]


/-- Spatial radius inclusion for the literal Euclidean balls. -/
private theorem source_ball_mono {n : ℕ} {r R : ℝ} (h : r ≤ R) :
    PParabolic.euclideanBall (n := n) r ⊆ PParabolic.euclideanBall R := fun _ hx => hx.trans_le h

/-- Strict radius buffer supplies the closure containment used by interior tests. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.source_ball_closure_subset {n : ℕ} {r R : ℝ} (h : r < R) :
    closure (PParabolic.euclideanBall (n := n) r) ⊆ PParabolic.euclideanBall R := by
  have hc : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm,PParabolic.HilbertVec.ofVecL_apply] using (PParabolic.HilbertVec.ofVecL n).continuous.norm
  have he : closure (PParabolic.euclideanBall (n := n) r) ⊆ {x | PParabolic.spatialLength x ≤ r} :=
    closure_minimal (fun x hx => (show PParabolic.spatialLength x < r from hx).le) (isClosed_le hc continuous_const)
  exact fun _ hx => (he hx).trans_lt h

/-- Positive radii have genuine positive finite source volume. -/
private theorem source_ball_volume_positive {n : ℕ} {r : ℝ} (hr : 0 < r) :
    0 < volume (PParabolic.euclideanBall (n := n) r) := by
  apply (PParabolic.Analysis.isOpen_euclideanBall r).measure_pos volume
  refine ⟨0,?_⟩
  simpa [PParabolic.euclideanBall,PParabolic.spatialLength,PParabolic.HilbertVec.ofVec] using hr

open Wiener.Evolution
/-- The same later good slice produces the separator and all negative-moment outputs. -/
private theorem exists_separator_and_negative_moment_chain {n : ℕ} (_hn : 2 ≤ n)
    (p : PParabolic.Exponent) (_hp : 2 < p.val) :
    ∃ cp Cp a : ℝ, 0 < cp ∧ 0 < Cp ∧ 0 < a ∧
    ∀ δ : ℝ, δ ∈ Ioo 0 1 → ∃ C c0 c1 ν : ℝ,
    0 < C ∧ 0 < c0 ∧ 0 < c1 ∧ ν ∈ Ioo 0 1 ∧
    let S0 := cp*δ^(p.val+1)
    ∀ N H : ℝ, 0 < N → N^(2-p.val)*S0 < H →
    let S := N^(2-p.val)*S0
    let L := δ*N/8
    ∀ U : Set (PParabolic.Space n × ℝ), IsOpen U → PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo 0 H ⊆ U →
    ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
    PParabolic.IsWeakSupersolutionWith p U u G →
    (∀ᵐ z ∂volume.restrict U, 0 ≤ u z) → MemLp u ∞ (volume.restrict U) →
    let good := fun t : ℝ => PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.euclideanBall (n := n) 3) u t 1 ∧
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.euclideanBall (n := n) 3) u t (-1)
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.euclideanBall (n := n) 3) u 0 1 → ENNReal.ofReal δ * volume (PParabolic.euclideanBall (n := n) 1) ≤
      volume {x : PParabolic.Space n | x ∈ PParabolic.euclideanBall 1 ∧ N < u (x,0)} →
    ∃ (φ : PParabolic.Space n → ℝ) (tstar : ℝ) (Ψ : PParabolic.Space n → PParabolic.HilbertVec n),
    ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ PParabolic.euclideanBall 2 ∧
    (∀ x, 0 ≤ φ x ∧ φ x ≤ 1 ∧
      ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (fun z : PParabolic.Space n × ℝ => φ z.1) (x,0)‖ ≤ Cp) ∧ (∀ x ∈ PParabolic.euclideanBall 1, φ x=1) ∧
    tstar ∈ Ioo (S/2) S ∧ good tstar ∧
    MemLp (fun x => G (x,tstar)) p.q (volume.restrict (PParabolic.euclideanBall (n := n) 2)) ∧
    PParabolic.FunctionSpaces.HasWeakGradientOn (PParabolic.euclideanBall 2) (fun x => u (x,tstar)) (fun x => (G (x,tstar)).toVec) ∧
    (∫⁻ x in PParabolic.euclideanBall (n := n) 2,
      ENNReal.ofReal ((φ x)^p.val*‖if u (x,tstar) < L then -G (x,tstar) else 0‖^p.val)) ≤
        ENNReal.ofReal (2*Cp*(L^2+L^p.val*S)/S) ∧
    S0/2 ≤ tstar/N^(2-p.val) ∧ tstar/N^(2-p.val) ≤ S0 ∧
    (∀ t ∈ Ioo 0 S, good t → ENNReal.ofReal (δ/8)*volume (PParabolic.euclideanBall (n := n) 1) ≤
      volume {x : PParabolic.Space n | x ∈ PParabolic.euclideanBall 1 ∧ L < u (x,t)}) ∧
    (∫⁻ z in PParabolic.euclideanBall (n := n) 2 ×ˢ Ioo 0 S,
      ENNReal.ofReal ((φ z.1)^p.val *
        ‖if u z < L then -G z else 0‖^p.val)) ≤ ENNReal.ofReal (Cp*(L^2+L^p.val*S)) ∧
    let ψ := fun x => φ x*(1-min 1 (2*max (L-u (x,tstar)) 0/L))
    HasCompactSupport ψ ∧ tsupport ψ ⊆ PParabolic.euclideanBall 2 ∧
    MemLp ψ p.q (volume.restrict (PParabolic.euclideanBall (n := n) 2)) ∧
    MemLp Ψ p.q (volume.restrict (PParabolic.euclideanBall (n := n) 2)) ∧
    PParabolic.FunctionSpaces.HasWeakGradientOn (PParabolic.euclideanBall 2) ψ (fun x => (Ψ x).toVec) ∧
    (∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall (n := n) 2),
      Ψ x = (1-min 1 (2*max (L-u (x,tstar)) 0/L)) •
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (fun z : PParabolic.Space n × ℝ => φ z.1) (x,0) +
          (2*φ x/L) • (if L/2 < u (x,tstar) ∧ u (x,tstar) < L then G (x,tstar) else 0)) ∧
    (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) ∧
    (∀ x ∈ PParabolic.euclideanBall 1, L ≤ u (x,tstar) → ψ x=1) ∧
    (∀ x ∈ PParabolic.euclideanBall 2, u (x,tstar) ≤ L/2 → ψ x=0) ∧
    (∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall (n := n) 2), ψ x ≠ 0 → L/2 ≤ u (x,tstar)) ∧
    (∫⁻ x in PParabolic.euclideanBall (n := n) 2, ENNReal.ofReal (‖Ψ x‖^p.val)) ≤ ENNReal.ofReal C ∧
    ENNReal.ofReal (δ/8)*volume (PParabolic.euclideanBall (n := n) 1) ≤
      volume {x : PParabolic.Space n | x ∈ PParabolic.euclideanBall 1 ∧ ψ x=1} ∧
    let A := {x : PParabolic.Space n | x ∈ PParabolic.euclideanBall 1 ∧ ψ x=1}
    let D := fun t => (L/2)^(2-p.val)*(volume (PParabolic.euclideanBall (n := n) 2)).toReal+C*(t-tstar)
    let level := fun t => (2*D t/(volume A).toReal)^(-1/(p.val-2))
    let threshold := fun t => c0*N*(1+c1*N^(p.val-2)*(t-S))^(-1/(p.val-2))
    (∀ t ∈ Ioo tstar H, good t → ∀ ρ : ℝ, 0 < ρ →
      ∃ z : PParabolic.FunctionSpaces.Evolution.Time tstar t → PParabolic.FunctionSpaces.DirichletSpace _hn p (PParabolic.Analysis.isOpen_euclideanBall 2) (PParabolic.Analysis.isBounded_euclideanBall 2),
        MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure tstar t) ∧
        (∀ᵐ a ∂PParabolic.FunctionSpaces.Evolution.timeMeasure tstar t, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) 2),
          (z a).scalarLp x=(u (x,a.val)+ρ)^(1-p.val)*(ψ x)^p.val ∧
          (z a).gradientLp x =
            ((1-p.val)*(u (x,a.val)+ρ)^(-p.val)*(ψ x)^p.val) • G (x,a.val) +
              (p.val*(u (x,a.val)+ρ)^(1-p.val)*(ψ x)^(p.val-1)) • Ψ x)) ∧
    (∀ t ∈ Ioo tstar H, good t → ∀ ρ : ℝ, 0 < ρ →
      (∫⁻ x in PParabolic.euclideanBall (n := n) 2,
        ENNReal.ofReal ((u (x,t)+ρ)^(2-p.val)*(ψ x)^p.val)) +
      ENNReal.ofReal a * (∫⁻ z in PParabolic.euclideanBall (n := n) 2 ×ˢ Ioo tstar t,
        ENNReal.ofReal ((u z+ρ)^(-p.val)*‖G z‖^p.val*(ψ z.1)^p.val)) ≤
      (∫⁻ x in PParabolic.euclideanBall (n := n) 2,
        ENNReal.ofReal ((u (x,tstar)+ρ)^(2-p.val)*(ψ x)^p.val)) +
      ENNReal.ofReal (Cp*(t-tstar)) *
        (∫⁻ x in PParabolic.euclideanBall (n := n) 2, ENNReal.ofReal (‖Ψ x‖^p.val))) ∧
    (∀ t ∈ Ioo tstar H, good t →
      (∫⁻ x in PParabolic.euclideanBall (n := n) 2,
        (ENNReal.ofReal (u (x,t)))^(2-p.val)*ENNReal.ofReal ((ψ x)^p.val)) ≤ ENNReal.ofReal (D t)) ∧
    (∀ t ∈ Ioo tstar H, good t →
      Tendsto (fun ρ : ℝ => ∫⁻ x in PParabolic.euclideanBall (n := n) 2,
        ENNReal.ofReal ((u (x,t)+ρ)^(2-p.val)*(ψ x)^p.val)) (𝓝[>] 0)
        (𝓝 (∫⁻ x in PParabolic.euclideanBall (n := n) 2,
          (ENNReal.ofReal (u (x,t)))^(2-p.val)*ENNReal.ofReal ((ψ x)^p.val)))) ∧
    D S ≤ C*N^(2-p.val) ∧
    (∀ t ∈ Ioo S H, D t=D S+C*(t-S)) ∧
    (∀ᵐ t ∂volume.restrict (Ioo S H),
      threshold t ≤ level t ∧
      volume (A ∩ {x | u (x,t) ≤ level t}) ≤ volume A/2 ∧
      ENNReal.ofReal ν*volume (PParabolic.euclideanBall (n := n) 3) ≤
        volume {x : PParabolic.Space n | x ∈ PParabolic.euclideanBall 3 ∧ threshold t < u (x,t)}) := by
  obtain ⟨cp,hcp,hpersist⟩ := raw_positive_level_persistence_unit _hn p _hp
  obtain ⟨K,hK,hcut⟩ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_positive_level_spatial_cutoff n
  obtain ⟨φ,Lφ,hφ,hcφ,hLip,hφ01,hφone,hsφ,hgradφ⟩ :=
    hcut 0 1 2 (by norm_num) (by norm_num)
  simp only [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero,
    show (2:ℝ)-1=1 by norm_num,div_one] at hφone hsφ hgradφ
  obtain ⟨Ct,hCt,htrunc⟩ := exists_initial_trace_truncation_uniform_budget_constant p
  obtain ⟨Cr,hCr,hret⟩ := exists_raw_sobolev_negative_power_retained_endpoint_constant p _hp
  obtain ⟨Ce,hCe,hprop⟩ := exists_raw_literal_separator_negative_power_constant p _hp
  let η : ℝ := min (1/4) (1/(4*cp))
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hηsmall : η < 1/2 := (min_le_left _ _).trans_lt (by norm_num)
  have hηcp : η*cp ≤ 1/4 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 4*cp)).mp (min_le_right (1/4) (1/(4*cp)))
    dsimp only [η]
    linarith only [hh]
  obtain ⟨Cs,hCs,hselect⟩ := exists_raw_later_slice_in_terminal_fraction p η ⟨hη0,hηsmall⟩
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) 2)) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Analysis.isBounded_euclideanBall 2).measure_lt_top.ne
  let V2 := (volume (PParabolic.euclideanBall (n := n) 2)).toReal
  have hV2 : 0 < V2 := ENNReal.toReal_pos
    (source_ball_volume_positive (n := n) (by norm_num : (0:ℝ)<2)).ne'
    (PParabolic.Analysis.isBounded_euclideanBall 2).measure_lt_top.ne
  let B := (max Ct Cs)*(1+K^p.val)*V2
  have hB : 0 < B := by dsimp only [B]; positivity
  let Cp := max 1 (max K (max Cr (max Ce (B/η))))
  have hCp : 0 < Cp := zero_lt_one.trans_le (le_max_left _ _)
  have hKCp : K ≤ Cp := (le_max_left _ _).trans (le_max_right _ _)
  have hCrCp : Cr ≤ Cp := (le_max_left _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))
  have hCeCp : Ce ≤ Cp := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hBCp : B/η ≤ Cp := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  refine ⟨cp,Cp,(p.val-2)/2,hcp,hCp,by linarith only [_hp],?_⟩
  intro δ hδ
  have hd0 := hδ.1
  have hd1 := hδ.2
  let S0 := cp*δ^(p.val+1)
  have hS0 : 0 < S0 := mul_pos hcp (Real.rpow_pos_of_pos hδ.1 _)
  have hS0cp : S0 ≤ cp := mul_le_of_le_one_right hcp.le
    (Real.rpow_le_one hδ.1.le hδ.2.le (by linarith only [p.pos]))
  let Q := 2^p.val*(K^p.val*V2+2*Cp*2^p.val*((δ/8)^(2-p.val)/S0+1))
  have hQ0 : 0 ≤ Q := by dsimp only [Q]; positivity
  let A0 := (δ/16)^(2-p.val)*V2
  have hA0 : 0 < A0 := mul_pos (Real.rpow_pos_of_pos (by positivity) _) hV2
  let C := max 1 (max Q (max (Ce*Q) (2*A0)))
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  have hQC : Q ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCeQC : Ce*Q ≤ C := (le_max_left _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))
  have hA0C : 2*A0 ≤ C := (le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))
  let V1 := (volume (PParabolic.euclideanBall (n := n) 1)).toReal
  let V3 := (volume (PParabolic.euclideanBall (n := n) 3)).toReal
  have hV1 : 0 < V1 := ENNReal.toReal_pos
    (source_ball_volume_positive (n := n) (by norm_num : (0:ℝ)<1)).ne'
    (PParabolic.Analysis.isBounded_euclideanBall 1).measure_lt_top.ne
  have hV3 : 0 < V3 := ENNReal.toReal_pos
    (source_ball_volume_positive (n := n) (by norm_num : (0:ℝ)<3)).ne'
    (PParabolic.Analysis.isBounded_euclideanBall 3).measure_lt_top.ne
  let m := (δ/8)*V1
  have hm : 0 < m := mul_pos (by positivity) hV1
  let c0 := (2*C/m)^(-1/(p.val-2))
  let ν := min (1/2) (m/(2*V3))
  obtain ⟨hν,hνbound⟩ := fixed_fraction_from_positive_measure m V3 hm hV3
  refine ⟨C,c0,1,ν,hC,Real.rpow_pos_of_pos (by positivity) _,by norm_num,hν,?_⟩
  dsimp only
  intro N H hN hSH U hU hcover u G hu hnon hbounded htrace hseed
  let S := N^(2-p.val)*S0
  let L := δ*N/8
  have hNpow : 0 < N^(2-p.val) := Real.rpow_pos_of_pos hN _
  have hS : 0 < S := mul_pos hNpow hS0
  have hL : 0 < L := by dsimp only [L]; positivity
  have hH : 0 < H := hS.trans hSH
  have h23 : PParabolic.euclideanBall (n := n) 2 ⊆ PParabolic.euclideanBall 3 := source_ball_mono (by norm_num)
  have h13 : PParabolic.euclideanBall (n := n) 1 ⊆ PParabolic.euclideanBall 3 := source_ball_mono (by norm_num)
  have h12 : PParabolic.euclideanBall (n := n) 1 ⊆ PParabolic.euclideanBall 2 := source_ball_mono (by norm_num)
  have h34 : PParabolic.euclideanBall (n := n) 3 ⊆ PParabolic.euclideanBall 4 := source_ball_mono (by norm_num)
  have hc2 := (PParabolic.Analysis.isBounded_euclideanBall (n := n) 2).isCompact_closure
  have hc24 : closure (PParabolic.euclideanBall (n := n) 2) ⊆ PParabolic.euclideanBall 4 :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.source_ball_closure_subset (by norm_num)
  have hDU : closure (PParabolic.euclideanBall (n := n) 2) ×ˢ Ioo 0 H ⊆ U :=
    (Set.prod_mono hc24 subset_rfl).trans hcover
  have hBU : PParabolic.euclideanBall (n := n) 3 ×ˢ Ioo 0 H ⊆ U :=
    (Set.prod_mono h34 subset_rfl).trans hcover
  have hnonQ : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) 2) 0 S, 0 ≤ u y := by
    simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod] using
      hnon.filter_mono (ae_mono (Measure.restrict_mono
        ((Set.prod_mono (subset_closure.trans hc24) (Ioo_subset_Ioo le_rfl hSH.le)).trans hcover) le_rfl))
  have hs2 := htrace.mono h23
  have hgrad : ∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient φ x‖ ≤ K := hgradφ
  have hbudget := htrunc n U u G hu (PParabolic.euclideanBall 2) (PParabolic.Analysis.isOpen_euclideanBall 2) hc2
    S hS ((Set.prod_mono subset_rfl (Ioo_subset_Ioo le_rfl hSH.le)).trans hDU)
    hnonQ φ Lφ hφ hLip hφ01 hsφ K hK.le hgrad L hL hs2
  obtain ⟨tstar,htstar,hgood,hut,hGt,hwt,hslice⟩ := hselect n U u G hu hnon hbounded
    (PParabolic.euclideanBall 2) (PParabolic.euclideanBall 3) (PParabolic.Analysis.isOpen_euclideanBall 2) hc2
    (PParabolic.Analysis.isBounded_euclideanBall 3).measure_lt_top S H hS hSH hDU hBU
    φ Lφ hφ hLip hφ01 hsφ K hK.le hgrad L hL hs2
  have htlo : S/2 < tstar := lt_of_le_of_lt
    (by nlinarith only [hηsmall,hS]) htstar.1
  have htpos : 0 < tstar := (by linarith only [hS] : 0 < S/2).trans htlo
  have htH : tstar < H := htstar.2.trans hSH
  have hcommon (c : ℝ) (hc : c ≤ max Ct Cs) :
      c*(L^2+L^p.val*K^p.val*S)*V2 ≤ B*(L^2+L^p.val*S) := by
    have hbase := mul_le_mul_of_nonneg_right hc
      (show 0 ≤ (L^2+L^p.val*K^p.val*S)*V2 by positivity)
    have hrest : 0 ≤ (max Ct Cs)*V2*(K^p.val*L^2+L^p.val*S) := by positivity
    dsimp only [B]
    nlinarith only [hbase,hrest]
  have hBη : B ≤ Cp*η := (div_le_iff₀ hη0).mp hBCp
  have hBsmall : B ≤ Cp := hBη.trans (mul_le_of_le_one_right hCp.le (by linarith only [hηsmall]))
  have hslice' : (∫⁻ x in PParabolic.euclideanBall (n := n) 2,
      ENNReal.ofReal ((φ x)^p.val*‖if u (x,tstar)<L then -G (x,tstar) else 0‖^p.val)) ≤
      ENNReal.ofReal (2*Cp*(L^2+L^p.val*S)/S) := by
    simp_rw [mul_comm ((φ _)^p.val)]
    refine hslice.trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ ≤ B*(L^2+L^p.val*S)/(η*S) := div_le_div_of_nonneg_right
        (hcommon Cs (le_max_right _ _)) (by positivity)
      _ ≤ Cp*(L^2+L^p.val*S)/S := by
        apply (div_le_div_iff₀ (by positivity : 0<η*S) hS).mpr
        have hh := mul_le_mul_of_nonneg_right hBη
          (show 0 ≤ (L^2+L^p.val*S)*S by positivity)
        nlinarith only [hh]
      _ ≤ _ := div_le_div_of_nonneg_right (by
        have hh : 0 ≤ Cp*(L^2+L^p.val*S) := by positivity
        linarith only [hh]) hS.le
  have hbudget' : (∫⁻ z in PParabolic.euclideanBall (n := n) 2 ×ˢ Ioo 0 S,
      ENNReal.ofReal ((φ z.1)^p.val*‖if u z<L then -G z else 0‖^p.val)) ≤
      ENNReal.ofReal (Cp*(L^2+L^p.val*S)) := by
    have he : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) 2) 0 S =
      volume.restrict (PParabolic.euclideanBall 2 ×ˢ Ioo 0 S) := by
        rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
    rw [he] at hbudget
    simp_rw [mul_comm ((φ _)^p.val)]
    exact hbudget.trans (ENNReal.ofReal_le_ofReal ((hcommon Ct (le_max_left _ _)).trans
      (mul_le_mul_of_nonneg_right hBsmall (by positivity))))
  have hpersist' : ∀ t ∈ Ioo 0 S,
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.euclideanBall 3) u t 1 ∧ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.euclideanBall 3) u t (-1)) →
      ENNReal.ofReal (δ/8)*volume (PParabolic.euclideanBall (n := n) 1) ≤
        volume {x | x∈PParabolic.euclideanBall 1 ∧ L<u (x,t)} := by
    intro t ht hg
    exact hpersist δ hδ N H hN hSH U hU hcover u G hu hnon htrace hseed t ht hg.2
  obtain ⟨z,hzv,hzg⟩ := exists_literal_separator_sobolev_class p (PParabolic.euclideanBall 2)
    (PParabolic.Analysis.isOpen_euclideanBall 2) (PParabolic.Analysis.isBounded_euclideanBall 2)
    (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall (by norm_num))
    (fun x => u (x,tstar)) (fun x => G (x,tstar)) hut hGt hwt L hL φ hφ hcφ
  let Ψ : PParabolic.Space n → PParabolic.HilbertVec n := z.val.snd
  let ψ : PParabolic.Space n → ℝ := fun x => φ x*(1-min 1 (2*max (L-u (x,tstar)) 0/L))
  have hψbounds (x : PParabolic.Space n) : 0 ≤ ψ x ∧ ψ x ≤ 1 :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.separator_profile_bounds L _ _ hL (hφ01 x).1 (hφ01 x).2
  have hψone (x : PParabolic.Space n) (hx : x ∈ PParabolic.euclideanBall 1) (hl : L ≤ u (x,tstar)) : ψ x=1 := by
    rw [show ψ x=φ x by exact PParabolic.Regularity.Internal.LocalEnergy.Degenerate.separator_profile_high L _ _ hl,hφone x hx]
  have hψzero (x : PParabolic.Space n) (hl : u (x,tstar) ≤ L/2) : ψ x=0 :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.separator_profile_low L _ _ hL hl
  have hcψ : HasCompactSupport ψ := hcφ.mul_right
  have hsψ : tsupport ψ ⊆ PParabolic.euclideanBall 2 := tsupport_mul_subset_left.trans hsφ
  have hψLp : MemLp ψ p.q (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 2)) :=
    (memLp_congr_ae hzv).mp (Lp.memLp z.val.fst)
  have hΨLp : MemLp Ψ p.q (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 2)) := Lp.memLp z.val.snd
  have hψweak : PParabolic.FunctionSpaces.HasWeakGradientOn (PParabolic.euclideanBall 2) ψ (fun x => (Ψ x).toVec) :=
    (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := z.property) hzv (fun _ => EventuallyEq.rfl))
  have hΨformula : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 2), Ψ x=
      (1-min 1 (2*max (L-u (x,tstar)) 0/L)) •
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (fun y : PParabolic.Space n × ℝ => φ y.1) (x,0)+
      (2*φ x/L) • (if L/2<u (x,tstar) ∧ u (x,tstar)<L then G (x,tstar) else 0) := by
    filter_upwards [hzg] with x hx
    rw [(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.stationary_test_derivatives hφ (x,0)).1]
    exact hx
  have hΨbudget0 := separator_gradient_lintegral_budget (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 2))
    p.val L K p.pos hL hK.le (fun x => u (x,tstar)) φ (PParabolic.FunctionSpaces.smoothSpatialGradient φ)
    (fun x => G (x,tstar)) Ψ (ae_of_all _ hφ01) (ae_of_all _ hgrad) hzg
  have hΨbudget : (∫⁻ x in PParabolic.euclideanBall (n := n) 2, ENNReal.ofReal (‖Ψ x‖^p.val)) ≤ ENNReal.ofReal Q := by
    refine hΨbudget0.trans ?_
    have hv : (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) 2)) univ = ENNReal.ofReal V2 := by
      rw [PParabolic.FunctionSpaces.spatialMeasure,Measure.restrict_apply_univ,ENNReal.ofReal_toReal
        (PParabolic.Analysis.isBounded_euclideanBall 2).measure_lt_top.ne]
    rw [hv]
    calc
      _ ≤ ENNReal.ofReal (2^p.val)*(ENNReal.ofReal (K^p.val)*ENNReal.ofReal V2+
          ENNReal.ofReal ((2/L)^p.val)*ENNReal.ofReal (2*Cp*(L^2+L^p.val*S)/S)) := by
        gcongr
      _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hi := intrinsic_separator_budget_identity p.val (δ/8) N S0 (by positivity) hN hS0
        dsimp only at hi
        have hLeq : (δ/8)*N=L := by dsimp only [L];ring
        rw [hLeq] at hi
        change (2/L)^p.val*((L^2+L^p.val*S)/S)=_ at hi
        dsimp only [Q]
        calc
          _ = 2^p.val*(K^p.val*V2+2*Cp*((2/L)^p.val*((L^2+L^p.val*S)/S))) := by ring
          _ = _ := by rw [hi];ring
  have hψsupport : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 2), x ∉ tsupport φ → z.val.fst x=0 := by
    filter_upwards [hzv] with x hx hxs
    rw [hx,image_eq_zero_of_notMem_tsupport hxs,zero_mul]
  have hz01 : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 2), 0 ≤ z.val.fst x ∧ z.val.fst x ≤ 1 := by
    filter_upwards [hzv] with x hx
    rw [hx]
    exact hψbounds x
  have hΨC : (∫⁻ x in PParabolic.euclideanBall (n := n) 2, ENNReal.ofReal (‖Ψ x‖^p.val)) ≤ ENNReal.ofReal C :=
    hΨbudget.trans (ENNReal.ofReal_le_ofReal hQC)
  have hψnonzero : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 2), ψ x ≠ 0 → L/2 ≤ u (x,tstar) :=
    ae_of_all _ fun x hne => le_of_not_gt (fun hx => hne (hψzero x hx.le))
  let A := {x : PParabolic.Space n | x ∈ PParabolic.euclideanBall 1 ∧ ψ x=1}
  have hA2 : A ⊆ PParabolic.euclideanBall (n := n) 2 := fun _ hx => h12 hx.1
  have hA3 : A ⊆ PParabolic.euclideanBall (n := n) 3 := fun _ hx => h13 hx.1
  have hAμ : (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) 2)) A=volume A := by
    rw [PParabolic.FunctionSpaces.spatialMeasure,Measure.restrict_apply' (PParabolic.Analysis.isOpen_euclideanBall 2).measurableSet,
      inter_eq_left.mpr hA2]
  have hAmeas : NullMeasurableSet A (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 2)) :=
    (PParabolic.Analysis.isOpen_euclideanBall 1).measurableSet.nullMeasurableSet.inter
      (nullMeasurableSet_eq_fun hψLp.aestronglyMeasurable.aemeasurable aemeasurable_const)
  have hAseed : ENNReal.ofReal (δ/8)*volume (PParabolic.euclideanBall (n := n) 1) ≤ volume A :=
    (hpersist' tstar ⟨htpos,htstar.2⟩ hgood).trans (measure_mono fun x hx =>
      ⟨hx.1,hψone x hx.1 hx.2.le⟩)
  have hmA : ENNReal.ofReal m ≤ volume A := by
    have hV : ENNReal.ofReal V1=volume (PParabolic.euclideanBall (n := n) 1) :=
      ENNReal.ofReal_toReal (PParabolic.Analysis.isBounded_euclideanBall 1).measure_lt_top.ne
    simpa only [m,ENNReal.ofReal_mul (by positivity : 0 ≤ δ/8),hV] using hAseed
  have hApos : 0 < volume A := (ENNReal.ofReal_pos.mpr hm).trans_le hmA
  have hAf : volume A ≠ (∞ : ℝ≥0∞) :=
    ((measure_mono hA2).trans_lt (PParabolic.Analysis.isBounded_euclideanBall 2).measure_lt_top).ne
  have hmAr : m ≤ (volume A).toReal := by
    have hh := ENNReal.toReal_mono hAf hmA
    simpa only [ENNReal.toReal_ofReal hm.le] using hh
  have hAr : 0 < (volume A).toReal := hm.trans_le hmAr
  have hIg : Integrable (fun x => ‖Ψ x‖^p.val) (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 2)) := by
    simpa only [PParabolic.Exponent.q_toReal] using hΨLp.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
  let Ig := ∫ x, ‖Ψ x‖^p.val ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 2)
  have hIg0 : 0 ≤ Ig := integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  have hIgeq : ENNReal.ofReal Ig=∫⁻ x in PParabolic.euclideanBall (n := n) 2, ENNReal.ofReal (‖Ψ x‖^p.val) :=
    ofReal_integral_eq_lintegral_ofReal hIg (ae_of_all _ fun _ => Real.rpow_nonneg (norm_nonneg _) _)
  have hIgQ : Ig ≤ Q := by
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hΨbudget
    rw [← hIgeq,ENNReal.toReal_ofReal hIg0,ENNReal.toReal_ofReal hQ0] at hh
    exact hh
  have hCeIg : Ce*Ig ≤ C := (mul_le_mul_of_nonneg_left hIgQ hCe.le).trans hCeQC
  have hclosure (t : ℝ) (ht : t ∈ Ioo tstar H) : closure (PParabolic.euclideanBall (n := n) 2) ×ˢ Icc tstar t ⊆ U := by
    apply (Set.prod_mono hc24 ?_).trans hcover
    exact fun _ hr => ⟨htpos.trans_le hr.1,hr.2.trans_lt ht.2⟩
  obtain ⟨M,hM⟩ := raw_bounded_state_range hbounded hnon
  have hrange (t : ℝ) (ht : t ∈ Ioo tstar H) :
      ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) 2) tstar t, 0 ≤ u y ∧ u y ≤ M := by
    simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod] using
      hM.filter_mono (ae_mono (Measure.restrict_mono
        ((Set.prod_mono subset_closure Ioo_subset_Icc_self).trans (hclosure t ht)) le_rfl))
  have hregEq (t ρ : ℝ) :
      (∫⁻ x, ENNReal.ofReal ((u (x,t)+ρ)^(2-p.val)*(z.val.fst x)^p.val)
        ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) 2)) =
      ∫⁻ x in PParabolic.euclideanBall (n := n) 2, ENNReal.ofReal ((u (x,t)+ρ)^(2-p.val)*(ψ x)^p.val) :=
    lintegral_congr_ae (hzv.mono fun _ hx => by dsimp only;rw [hx])
  have hextEq (t : ℝ) :
      (∫⁻ x, (ENNReal.ofReal (u (x,t)))^(2-p.val)*ENNReal.ofReal ((z.val.fst x)^p.val)
        ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) 2)) =
      ∫⁻ x in PParabolic.euclideanBall (n := n) 2, (ENNReal.ofReal (u (x,t)))^(2-p.val)*ENNReal.ofReal ((ψ x)^p.val) :=
    lintegral_congr_ae (hzv.mono fun _ hx => by dsimp only;rw [hx])
  have hbulkEq (t ρ : ℝ) :
      (∫⁻ y : PParabolic.Space n × ℝ, ENNReal.ofReal ((u y+ρ)^(-p.val)*‖G y‖^p.val*(z.val.fst y.1)^p.val)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) 2) tstar t) =
      ∫⁻ y in PParabolic.euclideanBall (n := n) 2 ×ˢ Ioo tstar t,
        ENNReal.ofReal ((u y+ρ)^(-p.val)*‖G y‖^p.val*(ψ y.1)^p.val) := by
    have hpv := (Measure.quasiMeasurePreserving_fst (μ := PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) 2))
      (ν := volume.restrict (Ioo tstar t))).ae hzv
    have he : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) 2) tstar t =
        volume.restrict (PParabolic.euclideanBall 2 ×ˢ Ioo tstar t) := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
    rw [← he]
    exact lintegral_congr_ae (hpv.mono fun _ hx => by dsimp only;rw [hx])
  have htests (t : ℝ) (ht : t ∈ Ioo tstar H) (ρ : ℝ) (hρ : 0 < ρ) :=
    raw_negative_power_sobolev_dirichlet_tests _hn _hp hu (PParabolic.euclideanBall 2) (PParabolic.Analysis.isOpen_euclideanBall 2)
      hc2 tstar t ht.1 (hclosure t ht) ((hrange t ht).mono fun _ hx => hx.1)
      z (tsupport φ) hcφ.isCompact hsφ hψsupport hz01 ρ hρ
  have hretained (t : ℝ) (ht : t ∈ Ioo tstar H)
      (hg : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.euclideanBall 3) u t 1 ∧ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.euclideanBall 3) u t (-1))
      (ρ : ℝ) (hρ : 0 < ρ) :
      (∫⁻ x in PParabolic.euclideanBall (n := n) 2, ENNReal.ofReal ((u (x,t)+ρ)^(2-p.val)*(ψ x)^p.val))+
      ENNReal.ofReal ((p.val-2)/2)*(∫⁻ y in PParabolic.euclideanBall (n := n) 2 ×ˢ Ioo tstar t,
        ENNReal.ofReal ((u y+ρ)^(-p.val)*‖G y‖^p.val*(ψ y.1)^p.val)) ≤
      (∫⁻ x in PParabolic.euclideanBall (n := n) 2, ENNReal.ofReal ((u (x,tstar)+ρ)^(2-p.val)*(ψ x)^p.val))+
      ENNReal.ofReal (Cp*(t-tstar))*(∫⁻ x in PParabolic.euclideanBall (n := n) 2, ENNReal.ofReal (‖Ψ x‖^p.val)) := by
    have he := hret n U u G hu (PParabolic.euclideanBall 2) (PParabolic.Analysis.isOpen_euclideanBall 2) hc2 tstar t ht.1
      (hclosure t ht) M (hrange t ht) (hgood.1.mono h23) (hg.2.mono h23)
      z (tsupport φ) hcφ.isCompact hsφ hψsupport (hz01.mono fun _ hx => hx.1) ρ hρ
    rw [hregEq t ρ,hregEq tstar ρ,hbulkEq t ρ] at he
    exact he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCrCp (sub_nonneg.mpr ht.1.le))) bot_le))
  let D := fun t : ℝ => (L/2)^(2-p.val)*V2+C*(t-tstar)
  have hDpos (t : ℝ) (ht : tstar ≤ t) : 0 < D t :=
    add_pos_of_pos_of_nonneg (mul_pos (Real.rpow_pos_of_pos (by positivity) _) hV2)
      (mul_nonneg hC.le (sub_nonneg.mpr ht))
  have hmoment (t : ℝ) (ht : t ∈ Ioo tstar H)
      (hg : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.euclideanBall 3) u t 1 ∧ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.euclideanBall 3) u t (-1)) :
      (∫⁻ x in PParabolic.euclideanBall (n := n) 2,
        (ENNReal.ofReal (u (x,t)))^(2-p.val)*ENNReal.ofReal ((ψ x)^p.val)) ≤ ENNReal.ofReal (D t) := by
    have he := hprop n U u G hu hnon hbounded (PParabolic.euclideanBall 2) (PParabolic.Analysis.isOpen_euclideanBall 2) hc2
      tstar t ht.1 (hclosure t ht) (hgood.1.mono h23) (hg.2.mono h23) L hL φ hcφ hsφ hφ01 z hzv
    rw [hextEq t] at he
    have hV : (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) 2)) univ = ENNReal.ofReal V2 := by
      rw [PParabolic.FunctionSpaces.spatialMeasure,Measure.restrict_apply_univ,ENNReal.ofReal_toReal (PParabolic.Analysis.isBounded_euclideanBall 2).measure_lt_top.ne]
    rw [hV,← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity : 0 ≤ L/2) _)] at he
    refine he.trans ?_
    have htime : 0 ≤ t-tstar := sub_nonneg.mpr ht.1.le
    have herr : Ce*(t-tstar)*Ig ≤ C*(t-tstar) := by
      have hh := mul_le_mul_of_nonneg_right hCeIg htime
      nlinarith only [hh]
    exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal herr) |>.trans_eq
      (ENNReal.ofReal_add (by positivity) (mul_nonneg hC.le htime)).symm
  have hrholimit (t : ℝ) (ht : t ∈ Ioo tstar H)
      (hg : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.euclideanBall 3) u t 1 ∧ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.euclideanBall 3) u t (-1)) :
      Tendsto (fun ρ : ℝ => ∫⁻ x in PParabolic.euclideanBall (n := n) 2,
        ENNReal.ofReal ((u (x,t)+ρ)^(2-p.val)*(ψ x)^p.val)) (𝓝[>] 0)
      (𝓝 (∫⁻ x in PParabolic.euclideanBall (n := n) 2,
        (ENNReal.ofReal (u (x,t)))^(2-p.val)*ENNReal.ofReal ((ψ x)^p.val))) := by
    have hnonprod : ∀ᵐ y ∂volume.restrict (PParabolic.euclideanBall (n := n) 2 ×ˢ Ioo tstar t), 0 ≤ u y := by
      simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod] using
        (hrange t ht).mono (fun _ hx => hx.1)
    have hnon_t := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.nonneg_left_l2_slice (PParabolic.euclideanBall 2) tstar t ht.1 u hnonprod
      (hg.2.mono h23).1 (by simpa only [neg_one_mul,sub_eq_add_neg] using (hg.2.mono h23).2)
    have he := negative_power_regularization_lintegral_right_limit (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 2))
      (fun x => u (x,t)) (fun x => (ψ x)^p.val) p.val _hp (hg.2.mono h23).1.aestronglyMeasurable.aemeasurable
      (hψLp.aestronglyMeasurable.aemeasurable.pow_const _) hnon_t
    have heq (ρ : ℝ) : (∫⁻ x in PParabolic.euclideanBall (n := n) 2,
        ENNReal.ofReal ((u (x,t)+ρ)^(2-p.val)*(ψ x)^p.val)) =
      ∫⁻ x, ENNReal.ofReal ((u (x,t)+ρ)^(2-p.val))*ENNReal.ofReal ((ψ x)^p.val)
        ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) 2) := by
      apply lintegral_congr_ae
      exact ae_of_all _ fun x => ENNReal.ofReal_mul' (Real.rpow_nonneg (hψbounds x).1 _)
    simp_rw [← heq] at he
    exact he
  have hgap : S-tstar ≤ N^(2-p.val)/4 := by
    have he := mul_le_mul_of_nonneg_left hS0cp hη0.le
    have he' : η*S0 ≤ 1/4 := he.trans hηcp
    have hh := mul_le_mul_of_nonneg_left he' hNpow.le
    change N^(2-p.val)*S0-tstar ≤ N^(2-p.val)/4
    have ht : (1-η)*(N^(2-p.val)*S0) < tstar := htstar.1
    nlinarith only [hh,ht]
  have hinit : (L/2)^(2-p.val)*V2=A0*N^(2-p.val) := by
    have hL2 : L/2=(δ/16)*N := by dsimp only [L];ring
    rw [hL2,Real.mul_rpow (by positivity : 0 ≤ δ/16) hN.le]
    dsimp only [A0]
    ring
  have hDS : D S ≤ C*N^(2-p.val) := by
    have hh := mul_le_mul_of_nonneg_left hgap hC.le
    have ha := mul_le_mul_of_nonneg_right hA0C hNpow.le
    dsimp only [D]
    rw [hinit]
    nlinarith only [hh,ha,mul_pos hC hNpow]
  have hDlinear (t : ℝ) : D t=D S+C*(t-S) := by dsimp only [D];ring
  have hgoodAE := raw_bounded_ae_two_sided_l2_slices hbounded (PParabolic.euclideanBall 3)
    (PParabolic.Analysis.isBounded_euclideanBall 3).measure_lt_top 0 H hBU
  have hfinal : ∀ᵐ t ∂volume.restrict (Ioo S H),
      c0*N*(1+1*N^(p.val-2)*(t-S))^(-1/(p.val-2)) ≤ (2*D t/(volume A).toReal)^(-1/(p.val-2)) ∧
      volume (A ∩ {x | u (x,t) ≤ (2*D t/(volume A).toReal)^(-1/(p.val-2))}) ≤ volume A/2 ∧
      ENNReal.ofReal ν*volume (PParabolic.euclideanBall (n := n) 3) ≤
        volume {x | x∈PParabolic.euclideanBall 3 ∧ c0*N*(1+1*N^(p.val-2)*(t-S))^(-1/(p.val-2))<u (x,t)} := by
    filter_upwards [hgoodAE.filter_mono (ae_mono (Measure.restrict_mono
      (Ioo_subset_Ioo hS.le le_rfl) le_rfl)),ae_restrict_mem measurableSet_Ioo] with t hg ht
    have hst : tstar < t := htstar.2.trans ht.1
    have he := hmoment t ⟨hst,ht.2⟩ hg
    have hbound : D t ≤ C*N^(2-p.val)+C*(t-S) := by
      rw [hDlinear]
      exact add_le_add hDS le_rfl
    have hlevel := deterministic_negative_moment_threshold p.val C m N S t (D t) (volume A).toReal
      _hp hC hm hN ht.1.le (hDpos t hst.le) hmAr hbound
    simp only [one_mul] at *
    have hplateau : ∀ x ∈ A, ψ x=1 := fun _ hx => hx.2
    have hh := negative_moment_half_positive_set (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 2)) A hAmeas
      (by rw [hAμ];exact hApos) (fun x => u (x,t)) ψ (hg.2.mono h23).1.aestronglyMeasurable.aemeasurable
      hplateau p.val (D t) _hp (hDpos t hst.le) he
    dsimp only at hh
    rw [hAμ] at hh
    have hrestrict (E : Set (PParabolic.Space n)) :
        (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) 2)) (A ∩ E)=volume (A ∩ E) := by
      rw [PParabolic.FunctionSpaces.spatialMeasure,Measure.restrict_apply' (PParabolic.Analysis.isOpen_euclideanBall 2).measurableSet,
        inter_eq_left.mpr (inter_subset_left.trans hA2)]
    rw [hrestrict,hrestrict] at hh
    refine ⟨hlevel,hh.1,?_⟩
    have hV : volume (PParabolic.euclideanBall (n := n) 3)=ENNReal.ofReal V3 :=
      (ENNReal.ofReal_toReal (PParabolic.Analysis.isBounded_euclideanBall 3).measure_lt_top.ne).symm
    calc
      _ ≤ ENNReal.ofReal (m/2) := by rw [hV];exact hνbound
      _ = ENNReal.ofReal m/2 := by rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2)];norm_num
      _ ≤ volume A/2 := ENNReal.div_le_div_right hmA _
      _ ≤ volume (A ∩ {x | (2*D t/(volume A).toReal)^(-1/(p.val-2))<u (x,t)}) := hh.2
      _ ≤ _ := measure_mono (show A ∩ {x | (2*D t/(volume A).toReal)^(-1/(p.val-2))<u (x,t)} ⊆
        {x | x∈PParabolic.euclideanBall 3 ∧ c0*N*(1+N^(p.val-2)*(t-S))^(-1/(p.val-2))<u (x,t)} from
          fun _ hx => ⟨hA3 hx.1,hlevel.trans_lt hx.2⟩)
  refine ⟨φ,tstar,Ψ,hφ,hcφ,hsφ,?_,hφone,⟨htlo,htstar.2⟩,hgood,hGt,hwt,hslice',?_,?_,
    hpersist',hbudget',hcψ,hsψ,hψLp,hΨLp,hψweak,hΨformula,hψbounds,hψone,
    (fun x _ hx => hψzero x hx),hψnonzero,hΨC,hAseed,?_,hretained,hmoment,hrholimit,hDS,
    (fun t _ => hDlinear t),hfinal⟩
  · intro x
    exact ⟨(hφ01 x).1,(hφ01 x).2,by rw [(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.stationary_test_derivatives hφ (x,0)).1];exact (hgrad x).trans hKCp⟩
  · apply (le_div_iff₀ hNpow).mpr
    have hh : N^(2-p.val)*S0/2 < tstar := htlo
    nlinarith only [hh]
  · apply (div_le_iff₀ hNpow).mpr
    have hh : tstar < N^(2-p.val)*S0 := htstar.2
    nlinarith only [hh]
  · intro t ht _hg ρ hρ
    obtain ⟨w,hw,hform⟩ := htests t ht ρ hρ
    refine ⟨w,hw,?_⟩
    filter_upwards [hform] with a ha
    filter_upwards [ha,hzv] with x hx hv
    rw [hv] at hx
    exact hx
end Wiener.LocalEnergy.Degenerate
