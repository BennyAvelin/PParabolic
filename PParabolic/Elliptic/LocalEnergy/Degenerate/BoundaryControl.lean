/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.API.Vocabulary
public import PParabolic.Elliptic.PoissonTimeData
public import PParabolic.Regularity.Singular.Extinction.TimeCalculus
public import PParabolic.Equation.Evolution.PositivePartEnergyComparison
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.FullLift
public import PParabolic.Existence.Reaction.JointEnergyIdentity
public import PParabolic.Existence.CauchyDirichlet.HomogeneousOrder
public import PParabolic.Equation.Evolution.TruncationDissipativity
public import PParabolic.Regularity.Singular.Lower.BallBoundary
public import PParabolic.Equation.Weak.Basic.MeasureAdapters
public import PParabolic.Existence.Rothe.Variational.AffineDerivativeCompactness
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
open Wiener.Evolution Wiener.Replacement Wiener.Replacement.Order
open Wiener.Comparison

/-- The dimensional constant in the source stationary torsion formula. -/
@[expose] def _root_.PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.ballTorsionConstant (n : ℕ) (p : PParabolic.Exponent) : ℝ :=
  ((1 / (n : ℝ)) ^ (1 / (p.val - 1))) / (p.val / (p.val - 1))

/-- Stationary torsion function on a ball. -/
@[expose] def _root_.PParabolic.Elliptic.LocalEnergy.Degenerate.ballTorsion {n : ℕ} (p : PParabolic.Exponent) (R F : ℝ) (x : PParabolic.Space n) : ℝ :=
  PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.ballTorsionConstant n p * F ^ (1 / (p.val - 1)) *
    (R ^ (p.val / (p.val - 1)) - PParabolic.spatialLength x ^ (p.val / (p.val - 1)))

theorem _root_.PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.ballTorsionConstant_pos {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) :
    0 < PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.ballTorsionConstant n p := by
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  exact div_pos (Real.rpow_pos_of_pos (one_div_pos.mpr hn0) _)
    (div_pos p.pos (sub_pos.mpr p.one_lt))

theorem _root_.PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.ballTorsion_coefficient_flux {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {F : ℝ} (hF : 0 ≤ F) :
    ((PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.ballTorsionConstant n p * F ^ (1 / (p.val - 1))) *
      (p.val / (p.val - 1))) ^ (p.val - 1) = F / (n : ℝ) := by
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hq : 0 < p.val / (p.val - 1) := div_pos p.pos (sub_pos.mpr p.one_lt)
  have he : (1 / (p.val - 1)) * (p.val - 1) = 1 := by
    field_simp [ne_of_gt (sub_pos.mpr p.one_lt)]
  have hmul : PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.ballTorsionConstant n p * F ^ (1 / (p.val - 1)) *
      (p.val / (p.val - 1)) =
      (1 / (n : ℝ)) ^ (1 / (p.val - 1)) * F ^ (1 / (p.val - 1)) := by
    calc
      _ = (PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.ballTorsionConstant n p * (p.val / (p.val - 1))) * F ^ (1 / (p.val - 1)) := by ring
      _ = _ := by unfold PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.ballTorsionConstant; rw [div_mul_cancel₀ _ hq.ne']
  rw [hmul, Real.mul_rpow (Real.rpow_nonneg (one_div_pos.mpr hn0).le _)
    (Real.rpow_nonneg hF _), ← Real.rpow_mul (one_div_pos.mpr hn0).le,
    ← Real.rpow_mul hF, he, Real.rpow_one, Real.rpow_one]
  ring

theorem _root_.PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.ballTorsion_contDiff_one {n : ℕ} (p : PParabolic.Exponent) (R F : ℝ) :
    ContDiff ℝ 1 (PParabolic.Elliptic.LocalEnergy.Degenerate.ballTorsion (n := n) p R F) := by
  have h := PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile_contDiff_one (n := n) p R
  exact contDiff_const.mul h

theorem _root_.PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.ballTorsion_nonneg {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {R F : ℝ} (hF : 0 ≤ F) {x : PParabolic.Space n} (hx : x ∈ PParabolic.euclideanBall R) :
    0 ≤ PParabolic.Elliptic.LocalEnergy.Degenerate.ballTorsion p R F x := by
  have hx0 : 0 ≤ PParabolic.spatialLength x := by rw [PParabolic.Analysis.spatialLength_eq_norm]; exact norm_nonneg _
  exact mul_nonneg (mul_nonneg (PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.ballTorsionConstant_pos hn p).le
    (Real.rpow_nonneg hF _)) (sub_nonneg.mpr (Real.rpow_le_rpow hx0 hx.le
      (lt_trans zero_lt_one (PParabolic.Equation.Internal.Comparison.bottom_power_exponent_one_lt p)).le))

/-- The literal C1 gradient, including the centre of the ball. -/
private theorem ballTorsion_gradient {n : ℕ} (p : PParabolic.Exponent) (R F : ℝ) (x : PParabolic.Space n) :
    PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ (PParabolic.Elliptic.LocalEnergy.Degenerate.ballTorsion p R F) x (PParabolic.FunctionSpaces.Internal.basisVec i)) =
      (PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.ballTorsionConstant n p * F ^ (1 / (p.val - 1))) • PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionGradient p x := by
  apply PiLp.ext
  intro i
  have hd := (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile_contDiff_one (n := n) p R).differentiable
    (by norm_num)
  change fderiv ℝ (fun y => (PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.ballTorsionConstant n p * F ^ (1 / (p.val - 1))) *
      PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R y) x (PParabolic.FunctionSpaces.Internal.basisVec i) = _
  rw [fderiv_const_mul hd.differentiableAt]
  change (PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.ballTorsionConstant n p * F ^ (1 / (p.val - 1))) *
    fderiv ℝ (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R) x (PParabolic.FunctionSpaces.Internal.basisVec i) = _
  rw [PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile_fderiv_basis]
  rfl

theorem _root_.PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.pFlux_smul_nonneg {n : ℕ} (p : PParabolic.Exponent) {c : ℝ} (hc : 0 ≤ c)
    (v : PParabolic.HilbertVec n) : PParabolic.Equation.pFlux p (c • v) = c ^ (p.val - 1) • PParabolic.Equation.pFlux p v := by
  by_cases hz : c = 0
  · subst c
    simp [PParabolic.Equation.Internal.pFlux_zero, Real.zero_rpow (sub_pos.mpr p.one_lt).ne']
  have hcp : 0 < c := lt_of_le_of_ne hc (Ne.symm hz)
  unfold PParabolic.Equation.pFlux
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc, Real.mul_rpow hc (norm_nonneg _),
    smul_smul, smul_smul]
  congr 1
  rw [mul_assoc, mul_comm (‖v‖ ^ (p.val - 2)) c, ← mul_assoc,
    ← Real.rpow_add_one hcp.ne']
  congr 2
  ring

private theorem ballTorsion_flux {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (R F : ℝ) (hF : 0 ≤ F) (x : PParabolic.Space n) :
    PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ (PParabolic.Elliptic.LocalEnergy.Degenerate.ballTorsion p R F) x (PParabolic.FunctionSpaces.Internal.basisVec i))) =
      -((F / (n : ℝ)) • PParabolic.HilbertVec.ofVec x) := by
  let c := PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.ballTorsionConstant n p * F ^ (1 / (p.val - 1))
  have hc : 0 ≤ c := mul_nonneg (PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.ballTorsionConstant_pos hn p).le (Real.rpow_nonneg hF _)
  rw [ballTorsion_gradient, PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.pFlux_smul_nonneg p hc, PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionGradient_flux,
    smul_smul]
  have hcoef := PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.ballTorsion_coefficient_flux hn p hF
  have hq : 0 ≤ PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p :=
    (lt_trans zero_lt_one (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower_gt_one p)).le
  change (c * PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p) ^ (p.val - 1) = F / (n : ℝ) at hcoef
  rw [Real.mul_rpow hc hq] at hcoef
  change (c ^ (p.val - 1) * -(PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p ^ (p.val - 1))) •
    PParabolic.HilbertVec.ofVec x = _
  rw [mul_neg, hcoef, neg_smul]


/-- A C1 function on a bounded open set supplies its literal W1p data. -/
@[expose] def _root_.PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.c1W1p {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (ho : IsOpen D) (hb : Bornology.IsBounded D) (f : PParabolic.Space n → ℝ)
    (hf : ContDiff ℝ 1 f) : PParabolic.FunctionSpaces.W1pFunction D p.q where
  toFun := f
  grad := fun x i => fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i)
  memLp := PParabolic.Elliptic.Internal.Comparison.continuous_memLp_bounded_domain p ho hb f hf.continuous
  gradMemLp := fun i => PParabolic.Elliptic.Internal.Comparison.continuous_memLp_bounded_domain p ho hb _
    ((hf.continuous_fderiv (by norm_num)).clm_apply continuous_const)
  hasWeakGradient := PParabolic.FunctionSpaces.Internal.CompactSobolev.weakGradient_mono (subset_univ D)
    (fun i => PParabolic.FunctionSpaces.Internal.HasWeakPartialDerivOn.of_contDiff_univ (i := i) hf)

/-- Coordinate integration by parts for the approximation-defined zero trace. -/
private theorem zeroTrace_coordinate_moment {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (ho : IsOpen D) (hb : Bornology.IsBounded D) (v : PParabolic.FunctionSpaces.W10pFunction D p.q) (i : Fin n) :
    (∫ x in D, x i * v.grad x i) = -(∫ x in D, v.toFun x) := by
  obtain ⟨η,hη,hηc,_,_,hηone⟩ := PParabolic.Analysis.Internal.exists_smooth_compact_cutoff
    hb.isCompact_closure isOpen_univ (subset_univ (closure D))
  have hηx (x : PParabolic.Space n) (hx : x ∈ D) : η x = 1 :=
    subset_of_mem_nhdsSet hηone (subset_closure hx)
  have hηd (x : PParabolic.Space n) (hx : x ∈ D) : fderiv ℝ η x = 0 := by
    have he : η =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) :=
      eventually_nhdsSet_iff_forall.1 hηone x (subset_closure hx)
    exact he.fderiv_eq.trans (fderiv_const_apply _)
  let test : PParabolic.Space n → ℝ := fun x => η x * x i
  have htest : ContDiff ℝ (⊤ : ℕ∞) test := hη.mul (contDiff_apply ℝ (fun _ : Fin n => ℝ) i)
  have htestc : HasCompactSupport test := hηc.mul_right
  have htestval (x : PParabolic.Space n) (hx : x ∈ D) : test x = x i := by
    simp [test,hηx x hx]
  have htestder (x : PParabolic.Space n) (hx : x ∈ D) :
      fderiv ℝ test x (PParabolic.FunctionSpaces.Internal.basisVec i) = 1 := by
    have hdη := (hη.differentiable (by norm_num)).differentiableAt (x := x)
    have hdcoord : DifferentiableAt ℝ (fun x : PParabolic.Space n => x i) x := by fun_prop
    change fderiv ℝ (η * (fun x : PParabolic.Space n => x i)) x (PParabolic.FunctionSpaces.Internal.basisVec i) = 1
    rw [fderiv_mul hdη hdcoord,hηd x hx,hηx x hx]
    have he : fderiv ℝ (fun y : PParabolic.Space n => y i) x (PParabolic.FunctionSpaces.Internal.basisVec i) = 1 := by
      change fderiv ℝ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) x (PParabolic.FunctionSpaces.Internal.basisVec i) = 1
      rw [ContinuousLinearMap.fderiv]
      simp [PParabolic.FunctionSpaces.Internal.basisVec]
    simpa using he
  have hweak := PParabolic.Elliptic.Internal.Comparison.w10p_zero_extension_weakGradient p ho v i test htest htestc (subset_univ _)
  simp only [Measure.restrict_univ] at hweak
  have hleft : (fun x => D.indicator v.toFun x * fderiv ℝ test x (PParabolic.FunctionSpaces.Internal.basisVec i)) =
      D.indicator (fun x => v.toFun x * fderiv ℝ test x (PParabolic.FunctionSpaces.Internal.basisVec i)) := by
    funext x
    by_cases hx : x ∈ D <;> simp [hx]
  have hright : (fun x => D.indicator (fun y => v.grad y i) x * test x) =
      D.indicator (fun x => v.grad x i * test x) := by
    funext x
    by_cases hx : x ∈ D <;> simp [hx]
  rw [hleft,hright,integral_indicator ho.measurableSet,
    integral_indicator ho.measurableSet] at hweak
  have hweak' : (∫ x in D, v.toFun x) = -(∫ x in D, x i * v.grad x i) := by
    convert hweak using 1
    · apply integral_congr_ae
      filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
      rw [htestder x hx,mul_one]
    · congr 1
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
      rw [htestval x hx,mul_comm]
  linarith only [hweak']

/-- The radial flux identity is valid on every bounded open domain. -/
private theorem radial_flux_zeroTrace_identity {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (ho : IsOpen D) (hb : Bornology.IsBounded D) (c : ℝ) (v : PParabolic.FunctionSpaces.W10pFunction D p.q) :
    (∫ x in D, inner ℝ (-(c • PParabolic.HilbertVec.ofVec x)) (PParabolic.HilbertVec.ofVec (v.grad x))) =
      (n : ℝ) * c * ∫ x in D, v.toFun x := by
  let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  have hint (i : Fin n) : Integrable (fun x : PParabolic.Space n => x i * v.grad x i) (volume.restrict D) :=
    (PParabolic.Elliptic.Internal.Comparison.continuous_memLp_bounded_domain p.dual ho hb (fun x : PParabolic.Space n => x i)
      (by fun_prop)).integrable_mul (v.gradMemLp i)
  have hsum : (∫ x in D, ∑ i : Fin n, x i * v.grad x i) =
      ∑ i : Fin n, ∫ x in D, x i * v.grad x i := by
    rw [integral_finsetSum]
    exact fun i _ => hint i
  have he (x : PParabolic.Space n) :
      inner ℝ (-(c • PParabolic.HilbertVec.ofVec x)) (PParabolic.HilbertVec.ofVec (v.grad x)) =
        -c * ∑ i : Fin n, x i * v.grad x i := by
    rw [inner_neg_left,real_inner_smul_left,← PParabolic.Analysis.Internal.spatialPairing_eq_inner]
    simp only [PParabolic.Analysis.Internal.spatialPairing]
    ring
  simp_rw [he]
  rw [integral_const_mul,hsum]
  simp_rw [zeroTrace_coordinate_moment p ho hb v]
  rw [Finset.sum_const,Finset.card_fin,nsmul_eq_mul]
  ring

/-- W1p membership and the exact source constant right side of the torsion. -/
theorem _root_.PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.ballTorsion_weak_equation {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (R F : ℝ) (hF : 0 ≤ F) (v : PParabolic.FunctionSpaces.W10pFunction D p.q) :
    let H := PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.c1W1p p ho hb (PParabolic.Elliptic.LocalEnergy.Degenerate.ballTorsion p R F) (PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.ballTorsion_contDiff_one p R F)
    (∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (H.grad x))) (PParabolic.HilbertVec.ofVec (v.grad x))) =
      F * ∫ x in D, v.toFun x := by
  dsimp only [PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.c1W1p]
  simp_rw [Wiener.LocalEnergy.Degenerate.ballTorsion_flux hn p R F hF]
  rw [Wiener.LocalEnergy.Degenerate.radial_flux_zeroTrace_identity p ho hb]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  field_simp


theorem _root_.PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.ballTorsion_zero_on_frontier {n : ℕ} (p : PParabolic.Exponent) (R F : ℝ)
    {x : PParabolic.Space n} (hx : x ∈ frontier (PParabolic.euclideanBall R)) : PParabolic.Elliptic.LocalEnergy.Degenerate.ballTorsion p R F x = 0 := by
  have hc : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm,PParabolic.HilbertVec.ofVecL_apply] using
      (PParabolic.HilbertVec.ofVecL n).continuous.norm
  have hcl : closure (PParabolic.euclideanBall (n := n) R) ⊆ {x | PParabolic.spatialLength x ≤ R} :=
    closure_minimal (fun x h => (show PParabolic.spatialLength x < R from h).le) (isClosed_le hc continuous_const)
  have hle := hcl (frontier_subset_closure hx)
  rw [frontier, (PParabolic.Analysis.isOpen_euclideanBall R).interior_eq] at hx
  have hge : R ≤ PParabolic.spatialLength x := le_of_not_gt hx.2
  simp [PParabolic.Elliptic.LocalEnergy.Degenerate.ballTorsion,le_antisymm hle hge]

/-- The source W1p value and gradient as their actual AE classes. -/
@[expose] def _root_.PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.w1pSobolev {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (ho : IsOpen D) (H : PParabolic.FunctionSpaces.W1pFunction D p.q) : PParabolic.Sobolev p ho := by
  let hg : MemLp (fun x => PParabolic.HilbertVec.ofVec (H.grad x)) p.q (volume.restrict D) :=
    MemLp.of_eval_piLp H.gradMemLp
  refine ⟨WithLp.toLp p.q (H.memLp.toLp H.toFun,hg.toLp _),?_⟩
  exact (PParabolic.FunctionSpaces.Internal.isSobolevPair_iff_exists_w1p p _).2 ⟨H,H.memLp.coeFn_toLp,hg.coeFn_toLp⟩

theorem _root_.PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.w1pSobolev_value {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (ho : IsOpen D) (H : PParabolic.FunctionSpaces.W1pFunction D p.q) :
    ((PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.w1pSobolev p ho H).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] H.toFun :=
  H.memLp.coeFn_toLp

theorem _root_.PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.w1pSobolev_gradient {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (ho : IsOpen D) (H : PParabolic.FunctionSpaces.W1pFunction D p.q) :
    ((PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.w1pSobolev p ho H).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => PParabolic.HilbertVec.ofVec (H.grad x) :=
  (show MemLp (fun x => PParabolic.HilbertVec.ofVec (H.grad x)) p.q (volume.restrict D) from
    MemLp.of_eval_piLp H.gradMemLp).coeFn_toLp

/-- Stationary C1 data in the original full energy spaces. -/
private theorem c1_stationary_energy_data {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) (b T : ℝ)
    (f : PParabolic.Space n → ℝ) (hf : ContDiff ℝ 1 f) :
    ∃ (V : PParabolic.FunctionSpaces.Evolution.HPath D b T) (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho),
      PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp V z (fun _ => 0) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, (V t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] f) ∧
      ∀ t : PParabolic.FunctionSpaces.Evolution.Time b T, z t = PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.w1pSobolev p ho (PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.c1W1p p ho hb f hf) := by
  let H := PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.c1W1p p ho hb f hf
  let Z := PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.w1pSobolev p ho H
  let hL2 := PParabolic.Regularity.Internal.LocalEnergy.Singular.memLp_of_continuous_bounded ho hb hf.continuous 2
  let v : PParabolic.FunctionSpaces.ValueLp D := hL2.toLp f
  have hz : (Z.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] v :=
    (PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.w1pSobolev_value p ho H).trans hL2.coeFn_toLp.symm
  have he := PParabolic.Regularity.Internal.LocalEnergy.Singular.scalarPath_fullEnergyWitness (hn := hn) (hb := hb) (b := b) (T := T) hp v Z hz
    (continuous_const : Continuous (fun _ : ℝ => (1:ℝ)))
    (fun t => hasDerivAt_const t (1:ℝ)) (continuous_const : Continuous (fun _ : ℝ => (0:ℝ)))
  refine ⟨PParabolic.Regularity.Internal.LocalEnergy.Singular.scalarPath (fun _ => 1) continuous_const v,(fun _ => Z),?_,?_,fun _ => rfl⟩
  · simpa only [one_smul,zero_smul] using he
  · intro t
    change ((1:ℝ) • v : PParabolic.FunctionSpaces.ValueLp D) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] f
    simpa only [one_smul] using hL2.coeFn_toLp

/-- The stationary source torsion has its exact full-energy forced equation. -/
private theorem ballTorsion_stationary_data {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) (b T R F : ℝ) (hF : 0 ≤ F) :
    ∃ (V : PParabolic.FunctionSpaces.Evolution.HPath D b T) (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho),
      PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp V z (fun _ => 0) ∧
      PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp (fun _ => F) z (fun _ => 0) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, (V t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] PParabolic.Elliptic.LocalEnergy.Degenerate.ballTorsion p R F) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.Time b T, (z t).val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] PParabolic.Elliptic.LocalEnergy.Degenerate.ballTorsion p R F) := by
  obtain ⟨V,z,he,hV,hz⟩ := c1_stationary_energy_data hn p ho hb hp b T
    (PParabolic.Elliptic.LocalEnergy.Degenerate.ballTorsion p R F) (PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.ballTorsion_contDiff_one p R F)
  refine ⟨V,z,he,?_,hV,?_⟩
  · apply Eventually.of_forall
    intro t w
    obtain ⟨v,hvv,hvg⟩ := w.toClass.property
    have hw := PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.ballTorsion_weak_equation hn p ho hb R F hF v
    have hgrad : (fun x => PParabolic.HilbertVec.ofVec (v.grad x)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] w.gradientLp := hvg.symm
    have hzgrad := PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.w1pSobolev_gradient p ho
      (PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.c1W1p p ho hb (PParabolic.Elliptic.LocalEnergy.Degenerate.ballTorsion p R F) (PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.ballTorsion_contDiff_one p R F))
    have hflux : (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z t).val.snd x)) (w.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
        ∫ x in D, inner ℝ (PParabolic.Equation.pFlux p
          (PParabolic.HilbertVec.ofVec ((PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.c1W1p p ho hb (PParabolic.Elliptic.LocalEnergy.Degenerate.ballTorsion p R F)
            (PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.ballTorsion_contDiff_one p R F)).grad x))) (PParabolic.HilbertVec.ofVec (v.grad x)) := by
      rw [hz t]
      apply integral_congr_ae
      filter_upwards [hzgrad,hgrad] with x hzx hwx
      rw [hzx,hwx]
    have hvalue : (∫ x in D, v.toFun x) = ∫ x, ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := w) hp)) x ∂PParabolic.FunctionSpaces.spatialMeasure D :=
      integral_congr_ae (hvv.symm.trans (w.toValueLp_ae hp).symm)
    change (0:ℝ) + _ = _
    rw [zero_add,hflux,hw,hvalue,integral_const_mul]
  · intro t
    rw [hz t]
    exact PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.w1pSobolev_value p ho _


/-- The second source barrier has constant spatial profile and derivative F. -/
private theorem linear_time_barrier_data {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) (b T F : ℝ) :
    ∃ (V : PParabolic.FunctionSpaces.Evolution.HPath D b T) (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
      (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb),
      PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp V z d ∧
      PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp (fun _ => F) z d ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, (V t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun _ => F*(t.val-b)) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.Time b T, (z t).val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun _ => F*(t.val-b)) := by
  let H := PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.c1W1p p ho hb (fun _ => (1:ℝ)) contDiff_const
  let Z := PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.w1pSobolev p ho H
  let hOne := PParabolic.Regularity.Internal.LocalEnergy.Singular.memLp_of_continuous_bounded (D := D) ho hb
    (continuous_const : Continuous (fun _ : PParabolic.Space n => (1:ℝ))) 2
  let one : PParabolic.FunctionSpaces.ValueLp D := hOne.toLp _
  let B : ℝ → ℝ := fun t => F*(t-b)
  have hB : Continuous B := by dsimp [B]; fun_prop
  have hderiv (t : ℝ) : HasDerivAt B F t := by
    simpa [B] using ((hasDerivAt_id t).sub_const b).const_mul F
  have hz : (Z.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] one :=
    (PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.w1pSobolev_value p ho H).trans hOne.coeFn_toLp.symm
  let V : PParabolic.FunctionSpaces.Evolution.HPath D b T := PParabolic.Regularity.Internal.LocalEnergy.Singular.scalarPath B hB one
  let z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho := fun t => B t.val • Z
  let d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb := fun _ => F • PParabolic.Regularity.Internal.LocalEnergy.Singular.valueDual hp one
  have he : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp V z d :=
    PParabolic.Regularity.Internal.LocalEnergy.Singular.scalarPath_fullEnergyWitness hp one Z hz hB hderiv continuous_const
  have hV (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) : (V t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun _ => F*(t.val-b) := by
    filter_upwards [Lp.coeFn_smul (B t.val) one,hOne.coeFn_toLp] with x hx hy
    change (B t.val • one : PParabolic.FunctionSpaces.ValueLp D) x = _
    rw [hx,Pi.smul_apply,hy,smul_eq_mul,mul_one]
  refine ⟨V,z,d,he,?_,hV,?_⟩
  · apply Eventually.of_forall
    intro t w
    have hzg : ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] 0 := by
      filter_upwards [Lp.coeFn_smul (B t.val) Z.val.snd,PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.w1pSobolev_gradient p ho H] with x hx hy
      change (B t.val • Z.val.snd : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) x = _
      rw [hx,Pi.smul_apply,hy]
      have hh : H.grad x = 0 := by funext i; simp [H,PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.c1W1p]
      rw [hh]
      simp
    have hflux : (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z t).val.snd x)) (w.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hzg] with x hx
      simp only [hx,Pi.zero_apply,PParabolic.Equation.Internal.pFlux_zero,inner_zero_left]
    have hdual : PParabolic.Regularity.Internal.LocalEnergy.Singular.valueDual hp one w = ∫ x, (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := w) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
      rw [PParabolic.Regularity.Internal.LocalEnergy.Singular.valueDual_apply,L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hOne.coeFn_toLp] with x hx
      rw [hx]
      simp only [RCLike.inner_apply,conj_trivial,mul_one]
    change F * PParabolic.Regularity.Internal.LocalEnergy.Singular.valueDual hp one w + _ = _
    rw [hflux,add_zero,hdual,integral_const_mul]
  · intro t
    filter_upwards [Lp.coeFn_smul (B t.val) Z.val.fst,PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.w1pSobolev_value p ho H] with x hx hy
    change (B t.val • Z.val.fst : Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D)) x = _
    rw [hx,Pi.smul_apply,hy,smul_eq_mul]
    simp only [H,PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.c1W1p,B,mul_one]

/-- An all-test dual inequality supplies exactly the source joint smooth inequality. -/
theorem _root_.PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.compactSmoothDifferenceInequality_of_dual_sign
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}
    (u v : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
    (du dv : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) (hv : MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hdu : MemLp du p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) (hdv : MemLp dv p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hsign : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ w : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ w.scalarLp x) →
      (du t-dv t) w + PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual
        (PParabolic.Equation.Internal.pFluxLp p (u t).val.snd-PParabolic.Equation.Internal.pFluxLp p (v t).val.snd) w ≤ 0) :
    PParabolic.Equation.Internal.Evolution.HasCompactSmoothDifferenceInequality u v du dv (fun _ => 0) := by
  intro φ hφ hc hs hφpos ψ hψ hψval
  have hψpos : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ (ψ t).scalarLp x := by
    filter_upwards [hψval] with t ht
    exact ht.mono fun x hx => hx.symm ▸ hφpos (x,t.val)
  have htotal := (PParabolic.Equation.Internal.Evolution.source_difference_test_pairings_integrable hn p ho hb b T u v hu hv
    du dv (fun _ => 0) hdu hdv (memLp_const (0 : PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)) ψ hψ).1
  let _ := p.holder_conjugate
  have hdt : Integrable (fun t => (du t-dv t) (ψ t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    memLp_one_iff_integrable.mp
      ((ContinuousLinearMap.apply ℝ ℝ).flip.memLp_of_bilin 1 (hdu.sub hdv) hψ)
  have hflux : Integrable (fun t => PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual
      (PParabolic.Equation.Internal.pFluxLp p (u t).val.snd-PParabolic.Equation.Internal.pFluxLp p (v t).val.snd) (ψ t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    (htotal.sub hdt).congr (Eventually.of_forall fun _ => add_sub_cancel_left _ _)
  have hle : (∫ t, (du t-dv t) (ψ t) + PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual
      (PParabolic.Equation.Internal.pFluxLp p (u t).val.snd-PParabolic.Equation.Internal.pFluxLp p (v t).val.snd) (ψ t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ 0 := by
    apply integral_nonpos_of_ae
    filter_upwards [hsign,hψpos] with t ht hp
    exact ht (ψ t) hp
  rw [integral_add hdt hflux] at hle
  have hfe : (∫ t, PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual
      (PParabolic.Equation.Internal.pFluxLp p (u t).val.snd-PParabolic.Equation.Internal.pFluxLp p (v t).val.snd) (ψ t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      ∫ t, ∫ x, inner ℝ (PParabolic.Equation.pFlux p ((u t).val.snd x)-PParabolic.Equation.pFlux p ((v t).val.snd x))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ (x,t.val)) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
    apply integral_congr_ae
    filter_upwards [hψval] with t ht
    exact PParabolic.Equation.Internal.Evolution.flux_difference_apply_joint_test (u t) (v t) hφ hc hs t.val (ψ t) ht
  rw [hfe] at hle
  simpa only [zero_apply,integral_zero] using hle


/-- Ordered scalar source densities give the weak difference sign on every
nonnegative original Dirichlet test. -/
private theorem forced_difference_dual_sign {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
    {u v : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho}
    {du dv : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    {f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ} {F : ℝ}
    (heU : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp f u du)
    (heV : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp (fun _ => F) v dv)
    (hfLp : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, MemLp (fun x => f (x,t)) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (hf : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, f (x,t) ≤ F) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ w : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ w.scalarLp x) →
      (du t-dv t) w + PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual
        (PParabolic.Equation.Internal.pFluxLp p (u t).val.snd-PParabolic.Equation.Internal.pFluxLp p (v t).val.snd) w ≤ 0 := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let _ := p.holder_conjugate.symm
  filter_upwards [heU,heV,hfLp,hf] with t hU hV hfm hle
  intro w hw
  have hwp : MemLp (fun x => (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := w) hp x)) p.q (PParabolic.FunctionSpaces.spatialMeasure D) :=
    (Lp.memLp w.scalarLp).ae_eq (w.toValueLp_ae hp).symm
  have hwpos : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := w) hp x) := by
    filter_upwards [hw,w.toValueLp_ae hp] with x hx he
    rwa [he]
  have hload : (∫ x, f (x,t) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := w) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) ≤
      ∫ x, F * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := w) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
    apply integral_mono_ae (hfm.integrable_mul hwp)
      ((memLp_const F : MemLp (fun _ : PParabolic.Space n => F) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D)).integrable_mul hwp)
    filter_upwards [hle,hwpos] with x hx hy
    exact mul_le_mul_of_nonneg_right hx hy
  have hflux : PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual
      (PParabolic.Equation.Internal.pFluxLp p (u t).val.snd-PParabolic.Equation.Internal.pFluxLp p (v t).val.snd) w =
      (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((u t).val.snd x)) (w.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) -
      ∫ x, inner ℝ (PParabolic.Equation.pFlux p ((v t).val.snd x)) (w.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
    rw [PParabolic.Equation.Internal.Evolution.flux_difference_apply_gradient]
    simp_rw [inner_sub_left]
    exact integral_sub
      (PParabolic.Equation.Internal.integrable_pFlux_inner p (Lp.memLp (u t).val.snd) (Lp.memLp w.gradientLp))
      (PParabolic.Equation.Internal.integrable_pFlux_inner p (Lp.memLp (v t).val.snd) (Lp.memLp w.gradientLp))
  have hUeq := hU w
  have hVeq := hV w
  change du t w-dv t w+_ ≤ 0
  rw [hflux]
  linarith only [hUeq,hVeq,hload]

/-- The trace condition is used to construct the positive part, and the resulting
comparison gives the positive-part estimate for the original data. -/
private theorem zeroDirichlet_le_full_forced_constant
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (ho : IsOpen D) (hb : Bornology.IsBounded D) (hl : PParabolic.Analysis.HasLipschitzBoundary D)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) {b T : ℝ} (hbt : b < T)
    {U V : PParabolic.FunctionSpaces.Evolution.HPath D b T} {a : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    {v : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho}
    {du dv : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    {f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ} {F : ℝ}
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp (fun x t _ => f (x,t)) U a du)
    (hv : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp V v dv)
    (heV : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp (fun _ => F) v dv)
    (hfLp : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, MemLp (fun x => f (x,t)) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (hf : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, f (x,t) ≤ F)
    (hvpos : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ (v t).val.fst x)
    (hinit : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, U (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x ≤ V (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x)
    (Ur Vr : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) (hUr : StronglyMeasurable Ur) (hVr : StronglyMeasurable Vr)
    (huRep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (U.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => Ur (x,t))
    (hvRep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (V.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => Vr (x,t)) :
    (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, U t x ≤ V t x) ∧
      ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, Ur y ≤ Vr y := by
  let u : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho :=
    fun t => PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (a t)
  have huFull : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp U u du := hu.toFullEnergyWitness hp
  have heU : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp f u du := by
    filter_upwards [hu.2.2.2.2] with t ht
    intro w
    simpa only [u,PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap_snd] using ht w
  let w : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb := fun t => PParabolic.Existence.Internal.Replacement.Order.lowerTest (v t) (-a t)
  have hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := PParabolic.Existence.Internal.Replacement.Order.memLp_lowerTest hv.1 hu.1.neg
  have hc : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (w t) = PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (u t-v t) := by
    filter_upwards [hvpos] with t ht
    dsimp only [w]
    rw [PParabolic.Existence.Internal.Replacement.Order.lowerTest_toSobolev,neg_neg,PParabolic.Existence.Internal.Replacement.Order.positivePartClass_eq_of_nonneg (v t) ht]
  have hwval : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (w t).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => max ((u t).val.fst x-(v t).val.fst x) 0 := by
    filter_upwards [hc] with t ht
    have he := congrArg (fun z : PParabolic.Sobolev p ho => z.val.fst) ht
    change (w t).scalarLp = (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (u t-v t)).val.fst at he
    rw [he]
    filter_upwards [PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass_value_ae (u t-v t),Lp.coeFn_sub (u t).val.fst (v t).val.fst] with x hx hs
    rw [hx]
    change max (((u t).val.fst-(v t).val.fst) x) 0 = _
    rw [hs,Pi.sub_apply]
  let J : PParabolic.FunctionSpaces.Internal.Evolution.SourceValueInclusion hn p ho hb := {
    toValue := PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap hp
    value_ae := fun z => z.toValueLp_ae hp }
  have hineq := PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.compactSmoothDifferenceInequality_of_dual_sign u v du dv
    huFull.1 hv.1 huFull.2.1 hv.2.1 (forced_difference_dual_sign hp heU heV hfLp hf)
  have hweakU : PParabolic.FunctionSpaces.Internal.Evolution.HasSourceTimeDerivative J U du := huFull.2.2.2
  have hweakV : PParabolic.FunctionSpaces.Internal.Evolution.HasSourceTimeDerivative J V dv := hv.2.2.2
  have hnonpos : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ z : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ z.scalarLp x) → (0 : PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) z ≤ 0 :=
    Eventually.of_forall fun _ _ _ => le_rfl
  have hord := PParabolic.Equation.Internal.Evolution.external_positive_part_order hl hbt J U V u v du dv (fun _ => 0) w
    huFull.1 hv.1 huFull.2.1 hv.2.1 (memLp_const (0 : PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)) hw
    huFull.2.2.1 hv.2.2.1 hweakU hweakV hwval hineq hnonpos hinit
  have hzero : Lp.posPart ((U-V) (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) = 0 := by
    change Lp.posPart (U (PParabolic.FunctionSpaces.Evolution.initialTime hbt)-V (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) = 0
    apply Lp.ext
    filter_upwards [Lp.coeFn_posPart (U (PParabolic.FunctionSpaces.Evolution.initialTime hbt)-V (PParabolic.FunctionSpaces.Evolution.initialTime hbt)),
      Lp.coeFn_sub (U (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) (V (PParabolic.FunctionSpaces.Evolution.initialTime hbt)),
      Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D),hinit] with x hx hs hz hi
    rw [hx,hs,Pi.sub_apply,hz]
    exact max_eq_right (sub_nonpos.mpr hi)
  refine ⟨fun t => (hord t).2,?_⟩
  exact PParabolic.Equation.Internal.Evolution.external_positive_part_order_product hl hbt J U V u v du dv (fun _ => 0) w
    huFull.1 hv.1 huFull.2.1 hv.2.1 (memLp_const (0 : PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)) hw
    huFull.2.2.1 hv.2.2.1 hweakU hweakV hwval hineq hnonpos (Or.inl hzero)
    Ur Vr hUr hVr
    (by filter_upwards [huFull.2.2.1,huRep] with t ht hs; exact ht.trans hs)
    (by filter_upwards [hv.2.2.1,hvRep] with t ht hs; exact ht.trans hs)


/-- Apply the same source energy comparison to u and -u. -/
private theorem abs_le_full_forced_barrier
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (ho : IsOpen D) (hb : Bornology.IsBounded D) (hl : PParabolic.Analysis.HasLipschitzBoundary D)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) {b T : ℝ} (hbt : b < T)
    {U V : PParabolic.FunctionSpaces.Evolution.HPath D b T} {a : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    {v : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho}
    {du dv : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    {f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ} {F : ℝ}
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp (fun x t _ => f (x,t)) U a du)
    (hzero : U (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = 0)
    (hv : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp V v dv)
    (heV : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp (fun _ => F) v dv)
    (hfLp : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, MemLp (fun x => f (x,t)) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (hf : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, |f (x,t)| ≤ F)
    (hvpos : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ (v t).val.fst x)
    (hvi : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ V (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x)
    (Ur Vr : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) (hUr : StronglyMeasurable Ur) (hVr : StronglyMeasurable Vr)
    (huRep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (U.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => Ur (x,t))
    (hvRep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (V.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => Vr (x,t)) :
    ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, |Ur y| ≤ Vr y := by
  have hinit : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, U (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x ≤ V (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x := by
    rw [hzero]
    filter_upwards [hvi,Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx hz
    rwa [hz]
  have hneginit : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      (-U) (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x ≤ V (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x := by
    change ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, (-U (PParabolic.FunctionSpaces.Evolution.initialTime hbt) : PParabolic.FunctionSpaces.ValueLp D) x ≤ _
    rw [hzero,neg_zero]
    filter_upwards [hvi,Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx hz
    rwa [hz]
  have hupper : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, f (x,t) ≤ F :=
    hf.mono fun _ ht => ht.mono fun _ hx => (le_abs_self _).trans hx
  have hnegative : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, -f (x,t) ≤ F :=
    hf.mono fun _ ht => ht.mono fun _ hx => (neg_le_abs _).trans hx
  have hnegRep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ((-U).interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => -Ur (x,t) := by
    filter_upwards [huRep] with t ht
    filter_upwards [Lp.coeFn_neg (U.interior t),ht] with x hx hu
    change (-U.interior t : PParabolic.FunctionSpaces.ValueLp D) x = _
    rw [hx,Pi.neg_apply,hu]
  have hplus := (zeroDirichlet_le_full_forced_constant hn p ho hb hl hp hbt hu hv heV
    hfLp hupper hvpos hinit Ur Vr hUr hVr huRep hvRep).2
  have hminus := (zeroDirichlet_le_full_forced_constant hn p ho hb hl hp hbt
    (f := fun y => -f y) (hu.neg hp)
    hv heV (hfLp.mono fun _ ht => ht.neg) hnegative hvpos hneginit
    (fun y => -Ur y) Vr hUr.neg hVr hnegRep hvRep).2
  filter_upwards [hplus,hminus] with y hp hm
  exact abs_le.mpr ⟨neg_le.mp hm,hp⟩


/-- The two source barriers bound the same original representative. -/
private theorem forced_ball_boundary_control_of_nonneg {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) (R b T F : ℝ)
    (hR : 0 < R) (hbt : b < T) (hF : 0 ≤ F)
    {U : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) R) b T}
    {a : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)}
    {du : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)}
    {f Ur : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ}
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) hp
      (fun x t _ => f (x,t)) U a du)
    (hzero : U (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = 0)
    (hfLp : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      MemLp (fun x => f (x,t)) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)))
    (hf : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R), |f (x,t)| ≤ F)
    (hUr : StronglyMeasurable Ur)
    (hRep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (U.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] fun x => Ur (x,t)) :
    ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T,
      |Ur y| ≤ min (PParabolic.Elliptic.LocalEnergy.Degenerate.ballTorsion p R F y.1) (F*(y.2.val-b)) := by
  let D := PParabolic.euclideanBall (n := n) R
  let ho := PParabolic.Analysis.isOpen_euclideanBall (n := n) R
  let hb := PParabolic.Analysis.isBounded_euclideanBall (n := n) R
  have hl : PParabolic.Analysis.HasLipschitzBoundary D := PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR
  obtain ⟨V,z,hV,hVe,hVal,hz⟩ := ballTorsion_stationary_data hn p ho hb hp b T R F hF
  let B : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun y => PParabolic.Elliptic.LocalEnergy.Degenerate.ballTorsion p R F y.1
  have hB : StronglyMeasurable B :=
    ((PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.ballTorsion_contDiff_one p R F).continuous.comp continuous_fst).stronglyMeasurable
  have hzpos : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ (z t).val.fst x := by
    apply Eventually.of_forall
    intro t
    filter_upwards [hz t,ae_restrict_mem ho.measurableSet] with x hx hxD
    rw [hx]
    exact PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.ballTorsion_nonneg hn p hF hxD
  have hVinitial : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ V (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x := by
    filter_upwards [hVal (PParabolic.FunctionSpaces.Evolution.initialTime hbt),ae_restrict_mem ho.measurableSet] with x hx hxD
    rw [hx]
    exact PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.ballTorsion_nonneg hn p hF hxD
  have hVrep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (V.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => B (x,t) :=
    Eventually.of_forall fun t => hVal (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
  have hstationary := abs_le_full_forced_barrier hn p ho hb hl hp hbt hu hzero hV hVe
    hfLp hf hzpos hVinitial Ur B hUr hB hRep hVrep
  obtain ⟨W,q,e,hW,hWe,hWVal,hq⟩ := linear_time_barrier_data hn p ho hb hp b T F
  let C : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun y => F*(y.2.val-b)
  have hC : StronglyMeasurable C := by
    apply Continuous.stronglyMeasurable
    dsimp [C]
    fun_prop
  have hqpos : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ (q t).val.fst x := by
    apply Eventually.of_forall
    intro t
    filter_upwards [hq t] with x hx
    rw [hx]
    exact mul_nonneg hF (sub_nonneg.mpr t.property.1.le)
  have hWi : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ W (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x := by
    filter_upwards [hWVal (PParabolic.FunctionSpaces.Evolution.initialTime hbt)] with x hx
    rw [hx,PParabolic.FunctionSpaces.Internal.Evolution.initialTime_val,sub_self,mul_zero]
  have hWrep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (W.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => C (x,t) :=
    Eventually.of_forall fun t => hWVal (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
  have htime := abs_le_full_forced_barrier hn p ho hb hl hp hbt hu hzero hW hWe
    hfLp hf hqpos hWi Ur C hUr hC hRep hWrep
  filter_upwards [hstationary,htime] with y hs ht
  exact le_min hs ht

/-- Fubini on the exact source spatial and open-time carriers. -/
private theorem spatial_sections_of_product {n : ℕ} {D : Set (PParabolic.Space n)} {b T : ℝ}
    {P : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → Prop} (h : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, P y) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, P (x,t) :=
  Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b T) (ν := PParabolic.FunctionSpaces.spatialMeasure D)).quasiMeasurePreserving.ae h)

/-- Exponents above two satisfy the parabolic energy embedding guard. -/
theorem _root_.PParabolic.Elliptic.LocalEnergy.Degenerate.two_lt_implies_energy_embedding {n : ℕ} {p : PParabolic.Exponent} (hp : 2 < p.val) :
    PParabolic.IsEnergyExponent n p := by
  have hden : 0 < (n:ℝ)+2 := by positivity
  have hbase : 2*(n:ℝ)/((n:ℝ)+2) < 2 := (div_lt_iff₀ hden).2 (by linarith)
  exact hbase.trans hp

/-- A torsion barrier and `F (t-b)` bound each bounded forced energy solution
with its original zero bottom and lateral traces. The estimate needs no bound
on the solution itself. -/
private theorem bounded_forced_ball_boundary_control {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp2 : 2 < p.val) (R b T F : ℝ) (hR : 0 < R) (hbt : b < T)
    {U : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) R) b T}
    {a : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)}
    {du : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)}
    {f Ur : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ}
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
      (PParabolic.Elliptic.LocalEnergy.Degenerate.two_lt_implies_energy_embedding hp2) (fun x t _ => f (x,t)) U a du)
    (hzero : U (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = 0)
    (hfmeas : AEStronglyMeasurable f (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T))
    (hf : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T, |f y| ≤ F)
    (hUr : AEStronglyMeasurable Ur (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T))
    (hRep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => Ur (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] (U.interior t : PParabolic.Space n → ℝ)) :
    ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T,
      |Ur y| ≤ min (PParabolic.Elliptic.LocalEnergy.Degenerate.ballTorsion p R F y.1) (F*(y.2.val-b)) := by
  let D := PParabolic.euclideanBall (n := n) R
  let ho := PParabolic.Analysis.isOpen_euclideanBall (n := n) R
  let hb := PParabolic.Analysis.isBounded_euclideanBall (n := n) R
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hDpos : 0 < volume D := ho.measure_pos volume ⟨0,by
    change PParabolic.spatialLength (0 : PParabolic.Space n) < R
    simpa [PParabolic.Analysis.spatialLength_eq_norm] using hR⟩
  have hDne : PParabolic.FunctionSpaces.spatialMeasure D univ ≠ 0 := by
    rw [PParabolic.FunctionSpaces.spatialMeasure,Measure.restrict_apply_univ]
    exact hDpos.ne'
  have htne : PParabolic.FunctionSpaces.Evolution.timeMeasure b T univ ≠ 0 := by
    rw [PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_univ,Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hbt)).ne'
  have hprod : PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T ≠ 0 := by
    intro hz
    have hh : PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T (univ ×ˢ univ) = 0 := by rw [hz]; rfl
    rw [PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure,Measure.prod_prod] at hh
    exact (mul_ne_zero hDne htne) hh
  let : NeZero (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := ⟨hprod⟩
  obtain ⟨y,hy⟩ := hf.exists
  have hF : 0 ≤ F := (abs_nonneg (f y)).trans hy
  have hfsec := spatial_sections_of_product hf
  have hfLp : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, MemLp (fun x => f (x,t)) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D) := by
    filter_upwards [hfmeas.prodMk_right,hfsec] with t hm ht
    apply MemLp.of_bound hm F
    exact ht.mono fun x hx => by simpa only [Real.norm_eq_abs] using hx
  let clean := hUr.mk Ur
  have hclean : StronglyMeasurable clean := hUr.stronglyMeasurable_mk
  have heq : Ur =ᵐ[PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T] clean := hUr.ae_eq_mk
  have hcleanRep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (U.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => clean (x,t) := by
    filter_upwards [hRep,spatial_sections_of_product heq] with t ht he
    exact ht.symm.trans he
  have hbound := forced_ball_boundary_control_of_nonneg hn p (PParabolic.Elliptic.LocalEnergy.Degenerate.two_lt_implies_energy_embedding hp2)
    R b T F hR hbt hF hu hzero hfLp hfsec hclean hcleanRep
  filter_upwards [hbound,heq] with z hz he
  rwa [he]


/-- The same boundary-control estimate for raw functions on the real space-time
cylinder of the ball. -/
private theorem bounded_forced_ball_boundary_control_raw_of_pos {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp2 : 2 < p.val) (R b T F : ℝ) (hR : 0 < R) (hbt : b < T)
    (u f : PParabolic.Space n × ℝ → ℝ)
    {U : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) R) b T}
    {a : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)}
    {du : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)}
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
      (PParabolic.Elliptic.LocalEnergy.Degenerate.two_lt_implies_energy_embedding hp2) (fun x t _ => f (x,t.val)) U a du)
    (hzero : U (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = 0)
    (hfmeas : AEStronglyMeasurable f (volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo b T)))
    (hf : ∀ᵐ y ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo b T), |f y| ≤ F)
    (hum : AEStronglyMeasurable u (volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo b T)))
    (hRep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] (U.interior t : PParabolic.Space n → ℝ)) :
    ∀ᵐ y ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo b T),
      |u y| ≤ min (PParabolic.Elliptic.LocalEnergy.Degenerate.ballTorsion p R F y.1) (F*(y.2-b)) := by
  let D := PParabolic.euclideanBall (n := n) R
  have hμ : volume.restrict (D ×ˢ Ioo b T) = PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T := by
    rw [Measure.volume_eq_prod,← Measure.prod_restrict]
    rfl
  rw [hμ] at hfmeas hf hum ⊢
  have hmap : MeasurePreserving (PParabolic.Equation.Internal.LocalEnergy.Weak.includeTime (n := n) (b := b) (T := T))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) :=
    ⟨(PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime b T).measurable,PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure D b T⟩
  have hfm : AEStronglyMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => f (y.1,y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := hfmeas.comp_measurePreserving hmap
  have hum' : AEStronglyMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => u (y.1,y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := hum.comp_measurePreserving hmap
  have hforce : ∀ᵐ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, |f (y.1,y.2.val)| ≤ F :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mpr hf
  have hbound := bounded_forced_ball_boundary_control hn p hp2 R b T F hR hbt hu hzero
    hfm hforce hum' hRep
  exact PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mp hbound


/-- Literal-domain statement for every radius; an empty ball has zero cylinder measure. -/
theorem _root_.PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.bounded_forced_ball_boundary_control_raw {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp2 : 2 < p.val) (R b T F : ℝ) (hbt : b < T)
    (u f : PParabolic.Space n × ℝ → ℝ)
    {U : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) R) b T}
    {a : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)}
    {du : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)}
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
      (PParabolic.Elliptic.LocalEnergy.Degenerate.two_lt_implies_energy_embedding hp2) (fun x t _ => f (x,t.val)) U a du)
    (hzero : U (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = 0)
    (hfmeas : AEStronglyMeasurable f (volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo b T)))
    (hf : ∀ᵐ y ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo b T), |f y| ≤ F)
    (hum : AEStronglyMeasurable u (volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo b T)))
    (hRep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] (U.interior t : PParabolic.Space n → ℝ)) :
    ∀ᵐ y ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo b T),
      |u y| ≤ min (PParabolic.Elliptic.LocalEnergy.Degenerate.ballTorsion p R F y.1) (F*(y.2-b)) := by
  by_cases hR : 0 < R
  · exact Wiener.LocalEnergy.Degenerate.bounded_forced_ball_boundary_control_raw_of_pos hn p hp2 R b T F hR hbt
      u f hu hzero hfmeas hf hum hRep
  · have hD : PParabolic.euclideanBall (n := n) R = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hx0 : 0 ≤ PParabolic.spatialLength x := by rw [PParabolic.Analysis.spatialLength_eq_norm]; exact norm_nonneg _
      exact hR (lt_of_le_of_lt hx0 hx)
    simp [hD]

end Wiener.LocalEnergy.Degenerate
