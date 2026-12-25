/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
public import PParabolic.Regularity.Singular.Extinction.Barrier
public import PParabolic.Equation.Weak.Basic.Definitions
public import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.SmoothDensity.Restriction
public import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
public import PParabolic.FunctionSpaces.Sobolev.GlobalSobolevChain
public import PParabolic.FunctionSpaces.Sobolev.CompactSobolevLocality
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Group.Measure
public import PParabolic.Regularity.Moser.Cutoff.Measures
public import PParabolic.Equation.Scaling.Definitions
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal ContDiff
namespace Wiener.LocalEnergy.Singular
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.torsion_weak_pLaplacian_all_exponents {n : ℕ} (p : PParabolic.Exponent)
    (R : ℝ) (φ : PParabolic.Space n → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ PParabolic.euclideanBall R) :
    (∫ x, inner ℝ (PParabolic.Equation.pFlux p (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionGradient p x)) (PParabolic.FunctionSpaces.smoothSpatialGradient φ x)
      ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)) =
      PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad n p * ∫ x, φ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R) := by
  have hcoord (i : Fin n) :
      (∫ x, x i * fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i) ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)) =
        -(∫ x, φ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)) := by
    have hc : ContDiff ℝ ∞ (fun x : PParabolic.Space n => x i) := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).contDiff
    have h := PParabolic.FunctionSpaces.Internal.BoundaryTrace.hasWeakGradientOn_globalSmooth (D := PParabolic.euclideanBall R) hc i φ hφ hφc hφs
    have hd (x : PParabolic.Space n) : fderiv ℝ (fun x : PParabolic.Space n => x i) x (PParabolic.FunctionSpaces.Internal.basisVec i) = 1 := by
      change fderiv ℝ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) x
        (PParabolic.FunctionSpaces.Internal.basisVec i) = 1
      rw [ContinuousLinearMap.fderiv]
      simp [PParabolic.FunctionSpaces.Internal.basisVec]
    simpa only [hd, one_mul] using h
  have hi (i : Fin n) : Integrable (fun x : PParabolic.Space n => x i * fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i))
      (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)) := by
    have hc : Continuous (fun x : PParabolic.Space n => x i * fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i)) :=
      (continuous_apply i).mul ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
    exact (hc.integrable_of_hasCompactSupport
      (hφc.fderiv_apply (𝕜 := ℝ) (PParabolic.FunctionSpaces.Internal.basisVec i)).mul_left).restrict
  have he (x : PParabolic.Space n) :
      inner ℝ (PParabolic.Equation.pFlux p (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionGradient p x)) (PParabolic.FunctionSpaces.smoothSpatialGradient φ x) =
        -(PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p ^ (p.val - 1)) *
          ∑ i, x i * fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i) := by
    rw [PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionGradient_flux, inner_smul_left]
    simp only [conj_trivial, PParabolic.FunctionSpaces.smoothSpatialGradient, ← PParabolic.Analysis.Internal.spatialPairing_eq_inner,
      PParabolic.Analysis.Internal.spatialPairing]
  simp_rw [he]
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => hi i)]
  simp_rw [hcoord]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad
  ring

end Wiener.LocalEnergy.Singular
namespace Wiener.LocalEnergy
open Singular
/-- Literal degenerate formula, used only on its mathematical range p>2, a>0. -/
@[expose] def _root_.PParabolic.Regularity.Internal.LocalEnergy.degenerateTorsionAmplitude (p : PParabolic.Exponent) (M k A c t : ℝ) : ℝ :=
  (A^(2-p.val)+(p.val-2)*k*(t-c)/M)^(-1/(p.val-2))
/-- The positive degenerate branch solves the scalar torsion ODE on its continuation interval. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.degenerateTorsionAmplitude_ode (p : PParabolic.Exponent) (hp : 2 < p.val)
    (M k A c t : ℝ) (hM : 0 < M) (hk : 0 < k) (hA : 0 < A) (ht : c ≤ t) :
    HasDerivAt (PParabolic.Regularity.Internal.LocalEnergy.degenerateTorsionAmplitude p M k A c)
      (-(k/M)*(PParabolic.Regularity.Internal.LocalEnergy.degenerateTorsionAmplitude p M k A c t)^(p.val-1)) t := by
  have hd : 0 < p.val-2 := sub_pos.mpr hp
  let L : ℝ → ℝ := fun s => A^(2-p.val)+(p.val-2)*k*(s-c)/M
  have hLpos : 0 < L t :=
    add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hA _)
      (div_nonneg (mul_nonneg (mul_nonneg hd.le hk.le) (sub_nonneg.mpr ht)) hM.le)
  have hL : HasDerivAt L ((p.val-2)*k/M) t := by
    simpa only [L, zero_add, mul_one, id_eq] using
      ((((hasDerivAt_id t).sub_const c).const_mul ((p.val-2)*k)).div_const M).const_add
        (A^(2-p.val))
  have hD := hL.rpow_const (p := -1/(p.val-2)) (Or.inl hLpos.ne')
  change HasDerivAt (PParabolic.Regularity.Internal.LocalEnergy.degenerateTorsionAmplitude p M k A c) _ t at hD
  convert hD using 1
  unfold PParabolic.Regularity.Internal.LocalEnergy.degenerateTorsionAmplitude
  rw [← Real.rpow_mul hLpos.le]
  have he : (-1/(p.val-2))*(p.val-1) = -1/(p.val-2)-1 := by field_simp; ring
  rw [he]
  field_simp [hd.ne', hM.ne']

/-- The initial value is exact, without selecting any amplitude witness. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.degenerateTorsionAmplitude_initial (p : PParabolic.Exponent) (hp : 2 < p.val)
    (M k A c : ℝ) (hA : 0 < A) :
    PParabolic.Regularity.Internal.LocalEnergy.degenerateTorsionAmplitude p M k A c c = A := by
  unfold PParabolic.Regularity.Internal.LocalEnergy.degenerateTorsionAmplitude
  rw [sub_self, mul_zero, zero_div, add_zero, ← Real.rpow_mul hA.le]
  have he : (2-p.val)*(-1/(p.val-2)) = 1 := by
    field_simp [(sub_pos.mpr hp).ne']
    ring
  rw [he, Real.rpow_one]

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.degenerateTorsionAmplitude_time (p : PParabolic.Exponent) (hp : 2 < p.val)
    (M k A c : ℝ) (hM : 0 < M) (hk : 0 < k) (hA : 0 < A) :
    PParabolic.Regularity.Internal.LocalEnergy.degenerateTorsionAmplitude p M k A c c = A ∧
    (∀ t, c ≤ t → 0 ≤ PParabolic.Regularity.Internal.LocalEnergy.degenerateTorsionAmplitude p M k A c t) ∧
    AntitoneOn (PParabolic.Regularity.Internal.LocalEnergy.degenerateTorsionAmplitude p M k A c) (Ici c) ∧
    Tendsto (PParabolic.Regularity.Internal.LocalEnergy.degenerateTorsionAmplitude p M k A c) atTop (𝓝 0) := by
  have hd : 0 < p.val-2 := sub_pos.mpr hp
  let rate : ℝ := (p.val-2)*k/M
  have hr : 0 < rate := div_pos (mul_pos hd hk) hM
  let L : ℝ → ℝ := fun t => A^(2-p.val)+rate*(t-c)
  have hbase (t : ℝ) (ht : c ≤ t) : 0 < L t :=
    add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hA _)
      (mul_nonneg hr.le (sub_nonneg.mpr ht))
  have he (t : ℝ) : PParabolic.Regularity.Internal.LocalEnergy.degenerateTorsionAmplitude p M k A c t = L t ^ (-1/(p.val-2)) := by
    unfold PParabolic.Regularity.Internal.LocalEnergy.degenerateTorsionAmplitude L rate
    congr 1
    ring
  refine ⟨PParabolic.Regularity.Internal.LocalEnergy.degenerateTorsionAmplitude_initial p hp M k A c hA, ?_, ?_, ?_⟩
  · intro t ht
    rw [he]
    exact Real.rpow_nonneg (hbase t ht).le _
  · intro x hx y hy hxy
    rw [he, he]
    apply Real.rpow_le_rpow_of_nonpos (hbase x hx)
    · dsimp only [L]
      exact add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub_right hxy c) hr.le) _
    · exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hd.le
  · have hlim : Tendsto L atTop atTop := by
      apply tendsto_atTop.mpr
      intro b
      filter_upwards [eventually_ge_atTop (c+(b-A^(2-p.val))/rate)] with t ht
      have hb : (b-A^(2-p.val))/rate ≤ t-c := by linarith only [ht]
      have hh := (div_le_iff₀ hr).mp hb
      dsimp only [L]
      linarith only [hh]
    have hh := (tendsto_rpow_neg_atTop (one_div_pos.mpr hd)).comp hlim
    convert hh using 1
    funext t
    rw [he, Function.comp_apply, neg_div]

private theorem torsionGradient_continuous_all_exponents {n : ℕ} (p : PParabolic.Exponent) :
    Continuous (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionGradient (n := n) p) := by
  have hc := (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile_contDiff_one (n := n) p 0).continuous_fderiv (by norm_num)
  have hv : Continuous (fun x : PParabolic.Space n => fun i : Fin n =>
      fderiv ℝ (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p 0) x (PParabolic.FunctionSpaces.Internal.basisVec i)) :=
    continuous_pi fun i => hc.clm_apply continuous_const
  have he : PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionGradient (n := n) p = fun x => PParabolic.HilbertVec.ofVec
      (fun i => fderiv ℝ (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p 0) x (PParabolic.FunctionSpaces.Internal.basisVec i)) := by
    funext x
    apply PiLp.ext
    intro i
    exact (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile_fderiv_basis p 0 x i).symm
  rw [he]
  exact (PParabolic.HilbertVec.ofVecL n).continuous.comp hv

private theorem torsion_tensor_localEnergy {n : ℕ} (p : PParabolic.Exponent) (R R1 c T : ℝ)
    (B : ℝ → ℝ) (hBm : Measurable B) (hBc : ContinuousOn B (Ici c)) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p (PParabolic.euclideanBall (n := n) R) c T
      (fun y => B y.2*PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R1 y.1)
      (fun y => B y.2 • PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionGradient p y.1) := by
  have hF := (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile_contDiff_one (n := n) p R1).continuous
  have hG := torsionGradient_continuous_all_exponents (n := n) p
  refine ⟨((hBm.comp measurable_snd).aestronglyMeasurable.mul
      (hF.comp continuous_fst).aestronglyMeasurable),
    ((hBm.comp measurable_snd).aestronglyMeasurable.smul
      (hG.comp continuous_fst).aestronglyMeasurable), ?_⟩
  intro U hU hc hUD a b hca hab hbT
  have hbU := hc.isBounded.subset (subset_closure (s := U))
  let : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.mpr hbU.measure_lt_top.ne
  have hBcont : ContinuousOn B (Icc a b) := hBc.mono fun t ht => hca.le.trans ht.1
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hBcont
  have hBLp : MemLp B ∞ (volume.restrict (Ioo a b)) :=
    MemLp.of_bound hBm.aestronglyMeasurable.restrict C
      ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => hC t ⟨ht.1.le,ht.2.le⟩)
  have hFp : MemLp (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile (n := n) p R1) p.q (volume.restrict U) :=
    PParabolic.Regularity.Internal.LocalEnergy.Singular.memLp_of_continuous_bounded hU hbU hF p.q
  have hGp : MemLp (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionGradient (n := n) p) p.q (volume.restrict U) :=
    PParabolic.Regularity.Internal.LocalEnergy.Singular.memLp_of_continuous_bounded hU hbU hG p.q
  have hv : MemLp (fun y : PParabolic.Space n × ℝ => B y.2*PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R1 y.1)
      p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a b) :=
    (hBLp.comp_snd (volume.restrict U)).mul (hFp.comp_fst (volume.restrict (Ioo a b)))
  have hg : MemLp (fun y : PParabolic.Space n × ℝ => B y.2 • PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionGradient p y.1)
      p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a b) :=
    (hBLp.comp_snd (volume.restrict U)).smul (hGp.comp_fst (volume.restrict (Ioo a b)))
  refine ⟨hv,hg,Eventually.of_forall fun t => ?_⟩
  have hw : PParabolic.FunctionSpaces.HasWeakGradientOn U (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile (n := n) p R1)
      (fun x i => fderiv ℝ (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R1) x (PParabolic.FunctionSpaces.Internal.basisVec i)) :=
    PParabolic.FunctionSpaces.Internal.CompactSobolev.weakGradient_mono (subset_univ U)
      (fun i => PParabolic.FunctionSpaces.Internal.HasWeakPartialDerivOn.of_contDiff_univ (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile_contDiff_one p R1))
  have hs := PParabolic.FunctionSpaces.Internal.weakGradient_smul (B t) hw
  simpa only [smul_eq_mul, PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile_fderiv_basis, PiLp.smul_apply] using hs

private theorem integral_mul_smooth_test_derivative {n : ℕ}
    (f f' phi : PParabolic.Space n × ℝ → ℝ) (v : PParabolic.Space n × ℝ)
    (hf : Continuous f) (hf' : Continuous f') (hp : ContDiff ℝ ∞ phi)
    (hc : HasCompactSupport phi)
    (hd : ∀ y ∈ tsupport phi, HasLineDerivAt ℝ f (f' y) y v) :
    (∫ y, f y * fderiv ℝ phi y v) = -(∫ y, f' y * phi y) := by
  let : Measure.IsAddHaarMeasure (volume : Measure (PParabolic.Space n × ℝ)) :=
    inferInstanceAs (Measure.IsAddHaarMeasure
      ((volume : Measure (PParabolic.Space n)).prod (volume : Measure ℝ)))
  have hi1 := (hf'.mul hp.continuous).integrable_of_hasCompactSupport hc.mul_left
    (μ := volume)
  have hi2 := (hf.mul ((hp.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport
    (hc.fderiv_apply (𝕜 := ℝ) v).mul_left (μ := volume)
  have hi3 := (hf.mul hp.continuous).integrable_of_hasCompactSupport hc.mul_left
    (μ := volume)
  exact integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℝ) hi1 hi2 hi3 hd
    (fun y _ => ((hp.differentiable (by simp)) y).hasFDerivAt.hasLineDerivAt v)

private theorem torsion_tensor_weak_supersolution {n : ℕ} (p : PParabolic.Exponent)
    (R R1 c T : ℝ) (hR : 0 < R) (hRR1 : R < R1)
    (B : ℝ → ℝ) (hB : Continuous B) (hpos : ∀ t, 0 ≤ B t)
    (hode : ∀ t, c < t → HasDerivAt B
      (-(PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad n p/(R1^PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p))*B t^(p.val-1)) t)
    (phi : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) c T))
    (hphi : ∀ y, 0 ≤ phi.val y) :
    0 ≤ ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
      (fun y => B y.2*PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R1 y.1)
      (fun y => B y.2 • PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionGradient p y.1) phi.val y
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R) c T := by
  let F := PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile (n := n) p R1
  let k := PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad n p
  let M := R1^PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p
  let q : ℝ → ℝ := fun t => B t^(p.val-1)
  have hq : Continuous q := hB.rpow_const (fun t => Or.inr (sub_pos.mpr p.one_lt).le)
  have hF : Continuous F := (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile_contDiff_one p R1).continuous
  have htime : (∫ y : PParabolic.Space n × ℝ, B y.2*F y.1*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi.val y) =
      -(∫ y, (-(k/M)*q y.2*F y.1)*phi.val y) := by
    apply integral_mul_smooth_test_derivative
      (fun y => B y.2*F y.1) (fun y => -(k/M)*q y.2*F y.1) phi.val (0,1)
      ((hB.comp continuous_snd).mul (hF.comp continuous_fst))
      ((continuous_const.mul (hq.comp continuous_snd)).mul (hF.comp continuous_fst))
      phi.property.1 phi.property.2.1
    intro y hy
    have ht := (phi.property.2.2 hy).2.1
    have hb0 : HasDerivAt B (-(k/M)*q y.2) (y.2+0) := by
      simpa only [add_zero] using hode y.2 ht
    have hd := (hb0.comp_const_add y.2 0).mul_const (F y.1)
    simpa [HasLineDerivAt, Prod.fst, Prod.snd, smul_eq_mul] using hd
  have hspace (i : Fin n) :
      (∫ y : PParabolic.Space n × ℝ, q y.2*y.1 i*fderiv ℝ phi.val y (PParabolic.FunctionSpaces.Internal.basisVec i,0)) =
        -(∫ y, q y.2*phi.val y) := by
    apply integral_mul_smooth_test_derivative (fun y => q y.2*y.1 i) (fun y => q y.2)
      phi.val (PParabolic.FunctionSpaces.Internal.basisVec i,0)
      ((hq.comp continuous_snd).mul ((continuous_apply i).comp continuous_fst))
      (hq.comp continuous_snd) phi.property.1 phi.property.2.1
    intro y _
    change HasDerivAt (fun r : ℝ => q ((y+r • (PParabolic.FunctionSpaces.Internal.basisVec i,0)).2)*
      (y+r • (PParabolic.FunctionSpaces.Internal.basisVec i,0)).1 i) (q y.2) 0
    simpa [Prod.fst, Prod.snd, smul_eq_mul, PParabolic.FunctionSpaces.Internal.basisVec] using
      ((hasDerivAt_id (0:ℝ)).const_add (y.1 i)).const_mul (q y.2)
  have hflux (y : PParabolic.Space n × ℝ) : PParabolic.Equation.pFlux p (B y.2 • PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionGradient p y.1) =
      q y.2 • PParabolic.Equation.pFlux p (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionGradient p y.1) := by
    rcases eq_or_lt_of_le (hpos y.2) with hz | hp
    · simp only [← hz, zero_smul, PParabolic.Equation.Internal.pFlux_zero, q,
        Real.zero_rpow (sub_pos.mpr p.one_lt).ne']
    · exact PParabolic.Equation.Internal.LocalEnergy.Scaling.pFlux_smul_pos p hp _
  have he (y : PParabolic.Space n × ℝ) : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
      (fun y => B y.2*F y.1) (fun y => B y.2 • PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionGradient p y.1) phi.val y =
      -(B y.2*F y.1*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi.val y) -
      (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p^(p.val-1))*∑ i : Fin n,
        q y.2*y.1 i*fderiv ℝ phi.val y (PParabolic.FunctionSpaces.Internal.basisVec i,0) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, hflux, PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionGradient_flux]
    simp only [inner_smul_left, conj_trivial, smul_smul, PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient,
      ← PParabolic.Analysis.Internal.spatialPairing_eq_inner, PParabolic.Analysis.Internal.spatialPairing]
    have hsum : (∑ i : Fin n, q y.2*y.1 i*fderiv ℝ phi.val y (PParabolic.FunctionSpaces.Internal.basisVec i,0)) =
        q y.2*∑ i : Fin n, y.1 i*fderiv ℝ phi.val y (PParabolic.FunctionSpaces.Internal.basisVec i,0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hsum]
    ring
  have hi (i : Fin n) : Integrable
      (fun y : PParabolic.Space n × ℝ => q y.2*y.1 i*fderiv ℝ phi.val y (PParabolic.FunctionSpaces.Internal.basisVec i,0)) :=
    (((hq.comp continuous_snd).mul ((continuous_apply i).comp continuous_fst)).mul
      ((phi.property.1.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport
      (phi.property.2.1.fderiv_apply (𝕜 := ℝ) (PParabolic.FunctionSpaces.Internal.basisVec i,0)).mul_left
  have hit : Integrable (fun y : PParabolic.Space n × ℝ => B y.2*F y.1*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi.val y) :=
    (((hB.comp continuous_snd).mul (hF.comp continuous_fst)).mul
      ((phi.property.1.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport
      (phi.property.2.1.fderiv_apply (𝕜 := ℝ) (0,1)).mul_left
  have hfull : (∫ y : PParabolic.Space n × ℝ, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
      (fun y => B y.2*F y.1) (fun y => B y.2 • PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionGradient p y.1) phi.val y) =
      ∫ y, k*q y.2*(1-F y.1/M)*phi.val y := by
    simp_rw [he]
    have hsub := integral_sub hit.neg ((integrable_finsetSum Finset.univ (fun i _ => hi i)).const_mul
      (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p^(p.val-1)))
    simp only [Pi.neg_apply] at hsub
    rw [hsub, integral_neg, htime, neg_neg, integral_const_mul,
      integral_finsetSum _ (fun i _ => hi i)]
    simp_rw [hspace]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have halg (z : ℝ) : PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p^(p.val-1)*((n:ℝ)* -z) =
        (-(PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p^(p.val-1))*(n:ℝ))*z := by ring
    rw [halg, ← integral_const_mul, ← integral_sub]
    · apply integral_congr_ae
      filter_upwards with y
      dsimp only [k, PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad]
      ring
    · exact ((continuous_const.mul (hq.comp continuous_snd)).mul (hF.comp continuous_fst)).mul
        phi.property.1.continuous |>.integrable_of_hasCompactSupport phi.property.2.1.mul_left
    · exact (((hq.comp continuous_snd).mul phi.property.1.continuous).integrable_of_hasCompactSupport
        phi.property.2.1.mul_left).const_mul _
  rw [PParabolic.Regularity.LocalEnergy.Moser.cylinderMeasure_eq_volume_restrict]
  have hzero (y : PParabolic.Space n × ℝ) (hy : y ∉ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) c T) :
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun y => B y.2*F y.1)
        (fun y => B y.2 • PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionGradient p y.1) phi.val y = 0 := by
    have hs : y ∉ tsupport phi.val := fun h => hy (phi.property.2.2 h)
    have hg0 : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi.val y = 0 := by
      unfold PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
      rw [fderiv_of_notMem_tsupport ℝ hs]
      rfl
    have ht0 : PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi.val y = 0 := by
      unfold PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
      rw [fderiv_of_notMem_tsupport ℝ hs]
      rfl
    rw [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, hg0, ht0, mul_zero, inner_zero_right, add_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero, hfull]
  apply integral_nonneg
  intro y
  change 0 ≤ k*q y.2*(1-F y.1/M)*phi.val y
  by_cases hs : y ∈ tsupport phi.val
  · have hy := phi.property.2.2 hs
    have hM : 0 < M := Real.rpow_pos_of_pos (hR.trans hRR1) _
    have hfac : 0 ≤ 1-F y.1/M := sub_nonneg.mpr ((div_le_one hM).mpr
      (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile_bounds p hR hRR1 hy.1).2)
    exact mul_nonneg (mul_nonneg (mul_nonneg (by dsimp only [k,PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad]; exact mul_nonneg (Nat.cast_nonneg n) (Real.rpow_nonneg (zero_lt_one.trans (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower_gt_one p)).le _))
      (Real.rpow_nonneg (hpos _) _)) hfac) (hphi y)
  · rw [image_eq_zero_of_notMem_tsupport hs, mul_zero]

/-- Positive dimension suffices for strict positivity of the literal torsion load. -/
private theorem torsionLoad_pos_of_one_le {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent) :
    0 < PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad n p := by
  unfold PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad
  exact mul_pos (Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn))
    (Real.rpow_pos_of_pos (zero_lt_one.trans (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower_gt_one p)) _)

/-- Both exponent ranges, arbitrary R1>R, actual raw weak supersolution. -/
private theorem torsion_ode_supersolutions_pos_dimension {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (R R1 a c : ℝ) (hR : 0 < R) (hRR1 : R < R1) (ha : 0 ≤ a)
    (hpCases : p.val < 2 ∨ 2 < p.val) :
    let D := PParabolic.euclideanBall (n := n) R
    let M := R1^PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p
    let m := M-R^PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p
    let k := PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad n p
    (∀ x ∈ D, 0 < m ∧ m ≤ PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R1 x ∧ PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R1 x ≤ M) ∧
    (∀ (phi : PParabolic.Space n → ℝ), ContDiff ℝ ∞ phi → HasCompactSupport phi → tsupport phi ⊆ D →
      (∫ x, inner ℝ (PParabolic.Equation.pFlux p (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionGradient p x))
        (PParabolic.FunctionSpaces.smoothSpatialGradient phi x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
        k*∫ x, phi x ∂PParabolic.FunctionSpaces.spatialMeasure D) ∧
    (∀ B : ℝ → ℝ,
      ((a = 0 ∧ B = 0) ∨
       (2 < p.val ∧ 0 < a ∧ B = PParabolic.Regularity.Internal.LocalEnergy.degenerateTorsionAmplitude p M k (a/m) c) ∨
       (p.val < 2 ∧ B = fun t =>
         (max ((a/m)^(2-p.val)-(2-p.val)*k*(t-c)/M) 0)^(1/(2-p.val)))) →
      B c = a/m ∧
      (∀ t, c ≤ t → 0 ≤ B t) ∧ AntitoneOn B (Ici c) ∧
      Tendsto B atTop (𝓝 0) ∧
      (p.val < 2 → ∃ te, c ≤ te ∧ ∀ t, te ≤ t → B t = 0) ∧
      (∀ t, c < t → HasDerivAt B (-(k/M)*B t^(p.val-1)) t) ∧
      (∀ T, c < T →
        PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p D c T
          (fun y => B y.2*PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R1 y.1)
          (fun y => B y.2 • PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionGradient p y.1) ∧
        ∀ phi : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D c T),
          (∀ y, 0 ≤ (phi : PParabolic.Space n × ℝ → ℝ) y) →
          0 ≤ ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
            (fun y => B y.2*PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R1 y.1)
            (fun y => B y.2 • PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionGradient p y.1) phi y
              ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D c T) ∧
      (∀ t x, c < t → x ∈ D →
        deriv B t*PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R1 x+k*B t^(p.val-1) =
          k*B t^(p.val-1)*(1-PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R1 x/M) ∧
        0 ≤ k*B t^(p.val-1)*(1-PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R1 x/M))) := by
  dsimp only
  have _ := hpCases
  have hR1 : 0 < R1 := hR.trans hRR1
  have hd : 0 < PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p := (zero_lt_one.trans (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower_gt_one p))
  have hm : 0 < R1^PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p-R^PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p :=
    sub_pos.mpr (Real.rpow_lt_rpow hR.le hRR1 hd)
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    exact ⟨hm, PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile_bounds p hR hRR1 hx⟩
  · intro phi hphi hc hs
    exact PParabolic.Regularity.Internal.LocalEnergy.Singular.torsion_weak_pLaplacian_all_exponents p R phi hphi hc hs
  · intro B hB
    have hM : 0 < R1^PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p := Real.rpow_pos_of_pos hR1 _
    have hk : 0 < PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad n p := torsionLoad_pos_of_one_le hn p
    have hA : 0 ≤ a/(R1^PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p-R^PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p) := div_nonneg ha hm.le
    have htime :
        B c = a/(R1^PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p-R^PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p) ∧
        (∀ t, c ≤ t → 0 ≤ B t) ∧ AntitoneOn B (Ici c) ∧
        Tendsto B atTop (𝓝 0) ∧
        (p.val < 2 → ∃ te, c ≤ te ∧ ∀ t, te ≤ t → B t = 0) ∧
        (∀ t, c < t → HasDerivAt B
          (-(PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad n p/(R1^PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p))*B t^(p.val-1)) t) := by
      rcases hB with ⟨ha0,rfl⟩ | ⟨hp,haPos,rfl⟩ | ⟨hp,rfl⟩
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [ha0, zero_div, Pi.zero_apply]
        · intro t _; exact le_rfl
        · intro x _ y _ _; exact le_rfl
        · exact tendsto_const_nhds
        · intro _; exact ⟨c, le_rfl, fun t _ => rfl⟩
        · intro t _
          change HasDerivAt (fun _ : ℝ => (0:ℝ))
            (-(PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad n p/(R1^PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p))*(0:ℝ)^(p.val-1)) t
          rw [Real.zero_rpow (sub_pos.mpr p.one_lt).ne', mul_zero]
          exact hasDerivAt_const t 0
      · have hAp : 0 < a/(R1^PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p-R^PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p) := div_pos haPos hm
        obtain ⟨hi,hpos,hanti,hlim⟩ := PParabolic.Regularity.Internal.LocalEnergy.degenerateTorsionAmplitude_time p hp
          (R1^PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p) (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad n p)
          (a/(R1^PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p-R^PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p)) c hM hk hAp
        refine ⟨hi,hpos,hanti,hlim,?_,?_⟩
        · intro hlt; exact False.elim ((not_lt_of_ge hp.le) hlt)
        · intro t ht
          exact PParabolic.Regularity.Internal.LocalEnergy.degenerateTorsionAmplitude_ode p hp _ _ _ c t hM hk hAp ht.le
      · let S := PParabolic.Regularity.Internal.LocalEnergy.Singular.singularAmplitude p hp (R1^PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p) (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad n p)
          (a/(R1^PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p-R^PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p)) hM hk hA c
        have hode (t : ℝ) : HasDerivAt S
            (-(PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad n p/(R1^PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p))*S t^(p.val-1)) t :=
          PParabolic.Regularity.Internal.LocalEnergy.Singular.singularAmplitude_ode p hp _ _ _ c t hM hk hA
        have hpos (t : ℝ) : 0 ≤ S t := PParabolic.Regularity.Internal.LocalEnergy.Singular.singularAmplitude_nonneg p hp _ _ _ hM hk hA c t
        let te := c+(R1^PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p)*(a/(R1^PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p-R^PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p))^(2-p.val)/
          ((2-p.val)*PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad n p)
        have hte : c ≤ te := le_add_of_nonneg_right
          (div_nonneg (mul_nonneg hM.le (Real.rpow_nonneg hA _))
            (mul_nonneg (sub_pos.mpr hp).le hk.le))
        have hz (t : ℝ) (ht : te ≤ t) : S t = 0 :=
          PParabolic.Regularity.Internal.LocalEnergy.Singular.singularAmplitude_zero_after p hp _ _ _ hM hk hA c t ht
        have hanti : Antitone S := antitone_of_hasDerivAt_nonpos hode (fun t =>
          mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_pos hk hM).le)
            (Real.rpow_nonneg (hpos t) _))
        have hlim : Tendsto S atTop (𝓝 0) := by
          apply tendsto_const_nhds.congr'
          filter_upwards [eventually_ge_atTop te] with t ht
          exact (hz t ht).symm
        exact ⟨PParabolic.Regularity.Internal.LocalEnergy.Singular.singularAmplitude_initial p hp _ _ _ hM hk hA c,
          fun t _ => hpos t, hanti.antitoneOn (Ici c), hlim,
          fun _ => ⟨te,hte,hz⟩, fun t _ => hode t⟩
    obtain ⟨hinit,hpos,hanti,hlim,hext,hode⟩ := htime
    refine ⟨hinit,hpos,hanti,hlim,hext,hode,?_,?_⟩
    · have hBm : Measurable B := by
        rcases hB with ⟨_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,rfl⟩
        · exact measurable_const
        · unfold PParabolic.Regularity.Internal.LocalEnergy.degenerateTorsionAmplitude
          fun_prop
        · fun_prop
      have hBc : ContinuousOn B (Ici c) := by
        rcases hB with ⟨_,rfl⟩ | ⟨hp,haPos,rfl⟩ | ⟨hp,rfl⟩
        · exact continuousOn_const
        · intro t ht
          exact (PParabolic.Regularity.Internal.LocalEnergy.degenerateTorsionAmplitude_ode p hp _ _ _ c t hM hk
            (div_pos haPos hm) ht).continuousAt.continuousWithinAt
        · exact (PParabolic.Regularity.Internal.LocalEnergy.Singular.singularAmplitude_continuous p hp _ _ _ hM hk hA c).continuousOn
      intro T hcT
      refine ⟨torsion_tensor_localEnergy p R R1 c T B hBm hBc, ?_⟩
      intro phi hphi
      let Bt : ℝ → ℝ := fun t => B (max t c)
      have hBt : Continuous Bt := hBc.comp_continuous
        (continuous_id.max continuous_const) (fun t => le_max_right t c)
      have hBte (t : ℝ) (ht : c ≤ t) : Bt t = B t := by
        dsimp only [Bt]
        rw [max_eq_left ht]
      have hBtpos (t : ℝ) : 0 ≤ Bt t := hpos _ (le_max_right t c)
      have hBtode (t : ℝ) (ht : c < t) : HasDerivAt Bt
          (-(PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad n p/(R1^PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p))*Bt t^(p.val-1)) t := by
        have hEq : Bt =ᶠ[𝓝 t] B := by
          filter_upwards [eventually_gt_nhds ht] with r hr
          exact hBte r hr.le
        rw [hBte t ht.le]
        exact (hode t ht).congr_of_eventuallyEq hEq
      have hi := torsion_tensor_weak_supersolution p R R1 c T hR hRR1 Bt hBt hBtpos hBtode phi hphi
      convert hi using 1
      apply integral_congr_ae
      rw [PParabolic.Regularity.LocalEnergy.Moser.cylinderMeasure_eq_volume_restrict]
      filter_upwards [ae_restrict_mem ((PParabolic.Analysis.isOpen_euclideanBall (n := n) R).measurableSet.prod measurableSet_Ioo)]
        with y hy
      simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, hBte y.2 hy.2.1.le]
    · intro t x ht hx
      have hF := (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile_bounds p hR hRR1 hx).2
      have hfac : 0 ≤ 1-PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R1 x/(R1^PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p) :=
        sub_nonneg.mpr ((div_le_one hM).mpr hF)
      constructor
      · rw [(hode t ht).deriv]
        ring
      · exact mul_nonneg (mul_nonneg hk.le (Real.rpow_nonneg (hpos t ht.le) _)) hfac
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.torsion_ode_supersolutions {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (R R1 a c : ℝ) (hR : 0 < R) (hRR1 : R < R1) (ha : 0 ≤ a)
    (hpCases : p.val < 2 ∨ 2 < p.val) :
    let D := PParabolic.euclideanBall (n := n) R
    let M := R1^PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p
    let m := M-R^PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p
    let k := PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad n p
    (∀ x ∈ D, 0 < m ∧ m ≤ PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R1 x ∧ PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R1 x ≤ M) ∧
    (∀ (phi : PParabolic.Space n → ℝ), ContDiff ℝ ∞ phi → HasCompactSupport phi → tsupport phi ⊆ D →
      (∫ x, inner ℝ (PParabolic.Equation.pFlux p (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionGradient p x))
        (PParabolic.FunctionSpaces.smoothSpatialGradient phi x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
        k*∫ x, phi x ∂PParabolic.FunctionSpaces.spatialMeasure D) ∧
    (∀ B : ℝ → ℝ,
      ((a = 0 ∧ B = 0) ∨
       (2 < p.val ∧ 0 < a ∧ B = PParabolic.Regularity.Internal.LocalEnergy.degenerateTorsionAmplitude p M k (a/m) c) ∨
       (p.val < 2 ∧ B = fun t =>
         (max ((a/m)^(2-p.val)-(2-p.val)*k*(t-c)/M) 0)^(1/(2-p.val)))) →
      B c = a/m ∧
      (∀ t, c ≤ t → 0 ≤ B t) ∧ AntitoneOn B (Ici c) ∧
      Tendsto B atTop (𝓝 0) ∧
      (p.val < 2 → ∃ te, c ≤ te ∧ ∀ t, te ≤ t → B t = 0) ∧
      (∀ t, c < t → HasDerivAt B (-(k/M)*B t^(p.val-1)) t) ∧
      (∀ T, c < T →
        PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p D c T
          (fun y => B y.2*PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R1 y.1)
          (fun y => B y.2 • PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionGradient p y.1) ∧
        ∀ phi : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D c T),
          (∀ y, 0 ≤ (phi : PParabolic.Space n × ℝ → ℝ) y) →
          0 ≤ ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
            (fun y => B y.2*PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R1 y.1)
            (fun y => B y.2 • PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionGradient p y.1) phi y
              ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D c T) ∧
      (∀ t x, c < t → x ∈ D →
        deriv B t*PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R1 x+k*B t^(p.val-1) =
          k*B t^(p.val-1)*(1-PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R1 x/M) ∧
        0 ≤ k*B t^(p.val-1)*(1-PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R1 x/M))) := by
  exact Wiener.LocalEnergy.torsion_ode_supersolutions_pos_dimension (le_trans (by norm_num : 1 ≤ 2) hn)
    p R R1 a c hR hRR1 ha hpCases

private theorem torsion_amplitude_joint_continuity {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (R R1 a c : ℝ) (hR : 0 < R) (hRR1 : R < R1) (ha : 0 ≤ a)
    (hpCases : p.val < 2 ∨ 2 < p.val) :
    let D := PParabolic.euclideanBall (n := n) R
    let M := R1^PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p
    let m := M-R^PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p
    let k := PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad n p
    ∀ B : ℝ → ℝ,
      ((a = 0 ∧ B = 0) ∨
       (2 < p.val ∧ 0 < a ∧ B = PParabolic.Regularity.Internal.LocalEnergy.degenerateTorsionAmplitude p M k (a/m) c) ∨
       (p.val < 2 ∧ B = fun t =>
         (max ((a/m)^(2-p.val)-(2-p.val)*k*(t-c)/M) 0)^(1/(2-p.val)))) →
      ContinuousOn B (Ici c) ∧
      ContinuousOn (fun y : PParabolic.Space n × ℝ => B y.2*PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R1 y.1)
        (D ×ˢ Ici c) := by
  have _ := hn
  have _ := hpCases
  dsimp only
  have hR1 : 0 < R1 := hR.trans hRR1
  have hm : 0 < R1^PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p-R^PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p :=
    sub_pos.mpr (Real.rpow_lt_rpow hR.le hRR1
      (zero_lt_one.trans (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower_gt_one p)))
  have hM : 0 < R1^PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p := Real.rpow_pos_of_pos hR1 _
  have hk : 0 < PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad n p := torsionLoad_pos_of_one_le hn p
  have hA : 0 ≤ a/(R1^PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p-R^PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p) := div_nonneg ha hm.le
  intro B hB
  have hBc : ContinuousOn B (Ici c) := by
    rcases hB with ⟨_,rfl⟩ | ⟨hp,haPos,rfl⟩ | ⟨hp,rfl⟩
    · exact continuousOn_const
    · intro t ht
      exact (PParabolic.Regularity.Internal.LocalEnergy.degenerateTorsionAmplitude_ode p hp _ _ _ c t hM hk
        (div_pos haPos hm) ht).continuousAt.continuousWithinAt
    · exact (PParabolic.Regularity.Internal.LocalEnergy.Singular.singularAmplitude_continuous p hp _ _ _ hM hk hA c).continuousOn
  refine ⟨hBc, ?_⟩
  exact (hBc.comp continuous_snd.continuousOn (mapsTo_snd_prod)).mul
    (((PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile_contDiff_one p R1).continuous.comp continuous_fst).continuousOn)

/-- Full torsion calculation and continuity for the same literal amplitude. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.torsion_ode_supersolutions_continuous {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (R R1 a c : ℝ) (hR : 0 < R) (hRR1 : R < R1) (ha : 0 ≤ a)
    (hpCases : p.val < 2 ∨ 2 < p.val) :
    let D := PParabolic.euclideanBall (n := n) R
    let M := R1^PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p
    let m := M-R^PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p
    let k := PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad n p
    (∀ x ∈ D, 0 < m ∧ m ≤ PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R1 x ∧ PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R1 x ≤ M) ∧
    (∀ (phi : PParabolic.Space n → ℝ), ContDiff ℝ ∞ phi → HasCompactSupport phi → tsupport phi ⊆ D →
      (∫ x, inner ℝ (PParabolic.Equation.pFlux p (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionGradient p x))
        (PParabolic.FunctionSpaces.smoothSpatialGradient phi x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
        k*∫ x, phi x ∂PParabolic.FunctionSpaces.spatialMeasure D) ∧
    (∀ B : ℝ → ℝ,
      ((a = 0 ∧ B = 0) ∨
       (2 < p.val ∧ 0 < a ∧ B = PParabolic.Regularity.Internal.LocalEnergy.degenerateTorsionAmplitude p M k (a/m) c) ∨
       (p.val < 2 ∧ B = fun t =>
         (max ((a/m)^(2-p.val)-(2-p.val)*k*(t-c)/M) 0)^(1/(2-p.val)))) →
      (B c = a/m ∧
      (∀ t, c ≤ t → 0 ≤ B t) ∧ AntitoneOn B (Ici c) ∧
      Tendsto B atTop (𝓝 0) ∧
      (p.val < 2 → ∃ te, c ≤ te ∧ ∀ t, te ≤ t → B t = 0) ∧
      (∀ t, c < t → HasDerivAt B (-(k/M)*B t^(p.val-1)) t) ∧
      (∀ T, c < T →
        PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p D c T
          (fun y => B y.2*PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R1 y.1)
          (fun y => B y.2 • PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionGradient p y.1) ∧
        ∀ phi : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D c T),
          (∀ y, 0 ≤ (phi : PParabolic.Space n × ℝ → ℝ) y) →
          0 ≤ ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
            (fun y => B y.2*PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R1 y.1)
            (fun y => B y.2 • PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionGradient p y.1) phi y
              ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D c T) ∧
      (∀ t x, c < t → x ∈ D →
        deriv B t*PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R1 x+k*B t^(p.val-1) =
          k*B t^(p.val-1)*(1-PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R1 x/M) ∧
        0 ≤ k*B t^(p.val-1)*(1-PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R1 x/M))) ∧
      ContinuousOn B (Ici c) ∧
      ContinuousOn (fun y : PParabolic.Space n × ℝ => B y.2*PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R1 y.1)
        (D ×ˢ Ici c)) := by
  dsimp only
  have hcalc := Wiener.LocalEnergy.torsion_ode_supersolutions_pos_dimension hn p R R1 a c hR hRR1 ha hpCases
  refine ⟨hcalc.1,hcalc.2.1,?_⟩
  intro B hB
  exact ⟨hcalc.2.2 B hB,
    Wiener.LocalEnergy.torsion_amplitude_joint_continuity hn p R R1 a c hR hRR1 ha hpCases B hB⟩
end Wiener.LocalEnergy
