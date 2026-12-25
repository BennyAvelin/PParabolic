/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.RawOpen
public import PParabolic.Analysis.Geometry.EuclideanBall
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import PParabolic.Equation.Scaling.Definitions
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Analysis.Calculus.ContDiff.WithLp
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal
namespace Wiener.LocalEnergy.Singular
@[expose] def _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.singularPlateauShape {n : ℕ} (p : {p : PParabolic.Exponent // p.val < 2})
    (x : {x : PParabolic.Space n // PParabolic.spatialLength x < 1}) : ℝ :=
  (1-(PParabolic.spatialLength x.val)^(p.val.val/(p.val.val-1)))^(-(p.val.val/(2-p.val.val)))

@[expose] def _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.singularPlateauBarrier {n : ℕ} (p : {p : PParabolic.Exponent // p.val < 2})
    (C R : {r : ℝ // 0 < r}) (s : ℝ)
    (y : {y : PParabolic.Space n × ℝ // PParabolic.spatialLength y.1 < R.val ∧ s < y.2}) : ℝ :=
  C.val*(y.val.2-s)^(1/(2-p.val.val))*R.val^(-(p.val.val/(2-p.val.val)))*
    (1-(PParabolic.spatialLength y.val.1/R.val)^(p.val.val/(p.val.val-1)))^(-(p.val.val/(2-p.val.val)))

/-- The three exponent identities in the singular persistence barrier. -/
private theorem plateau_exponent_identities (p : {p : PParabolic.Exponent // p.val < 2}) :
    let β := p.val.val / (2 - p.val.val)
    let δ := 1 / (2 - p.val.val)
    let k := (β + 1) * (p.val.val - 1)
    k + 1 = β ∧ δ - 1 = (p.val.val - 1) * δ ∧
      β = (p.val.val - 1) * β + p.val.val := by
  have hp : 2 - p.val.val ≠ 0 := (sub_pos.mpr p.property).ne'
  dsimp only
  constructor
  · field_simp
    ring
  constructor
  · field_simp
    ring
  · field_simp
    ring

private theorem plateau_radial_power_contDiff {n : ℕ} (p : {p : PParabolic.Exponent // p.val < 2}) :
    ContDiff ℝ 1 (fun x : PParabolic.Space n => PParabolic.spatialLength x ^ (p.val.val / (p.val.val - 1))) := by
  have hd : 1 < p.val.val / (p.val.val - 1) := by
    rw [lt_div_iff₀ (sub_pos.mpr p.val.one_lt)]
    linarith
  have h := (contDiff_norm_rpow (E := PParabolic.HilbertVec n) hd).comp (PParabolic.HilbertVec.ofVecL n).contDiff
  simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply, Function.comp_def] using h

private theorem plateau_base_pos {n : ℕ} (p : {p : PParabolic.Exponent // p.val < 2})
    {x : PParabolic.Space n} (hx : x ∈ PParabolic.euclideanBall 1) :
    0 < 1 - PParabolic.spatialLength x ^ (p.val.val / (p.val.val - 1)) := by
  apply sub_pos.mpr
  exact Real.rpow_lt_one (by rw [PParabolic.Analysis.spatialLength_eq_norm]; exact norm_nonneg _) hx
    (div_pos (lt_trans zero_lt_one p.val.one_lt) (sub_pos.mpr p.val.one_lt))

private theorem plateau_profile_contDiff {n : ℕ} (p : {p : PParabolic.Exponent // p.val < 2}) :
    ContDiffOn ℝ 1
      (fun x : PParabolic.Space n => (1 - PParabolic.spatialLength x ^ (p.val.val / (p.val.val - 1))) ^
        (-(p.val.val / (2 - p.val.val)))) (PParabolic.euclideanBall 1) := by
  exact (contDiffOn_const.sub (plateau_radial_power_contDiff p).contDiffOn).rpow_const_of_ne
    (fun x hx => (plateau_base_pos p hx).ne')

private theorem plateau_flux_contDiff {n : ℕ} (p : {p : PParabolic.Exponent // p.val < 2}) :
    let d := p.val.val / (p.val.val - 1)
    let β := p.val.val / (2 - p.val.val)
    let k := (β + 1) * (p.val.val - 1)
    ContDiffOn ℝ 1
      (fun x : PParabolic.Space n => ((β * d) ^ (p.val.val - 1) *
        (1 - PParabolic.spatialLength x ^ d) ^ (-k)) • PParabolic.HilbertVec.ofVec x) (PParabolic.euclideanBall 1) := by
  dsimp only
  have hbase : ContDiffOn ℝ 1 (fun x : PParabolic.Space n =>
      (1 - PParabolic.spatialLength x ^ (p.val.val / (p.val.val - 1))) ^
        (-((p.val.val / (2 - p.val.val) + 1) * (p.val.val - 1)))) (PParabolic.euclideanBall 1) := by
    exact (contDiffOn_const.sub (plateau_radial_power_contDiff p).contDiffOn).rpow_const_of_ne
      (fun x hx => (plateau_base_pos p hx).ne')
  have hc := ((contDiffOn_const (c :=
    ((p.val.val / (2 - p.val.val)) * (p.val.val / (p.val.val - 1))) ^
      (p.val.val - 1))).mul hbase).smul (PParabolic.HilbertVec.ofVecL n).contDiff.contDiffOn
  convert hc using 1
  funext x
  rfl

private theorem plateau_structural_bound {n : ℕ} (p : {p : PParabolic.Exponent // p.val < 2})
    {x : PParabolic.Space n} (hx : x ∈ PParabolic.euclideanBall 1) :
    let d := p.val.val / (p.val.val - 1)
    let β := p.val.val / (2 - p.val.val)
    let k := (β + 1) * (p.val.val - 1)
    let P := (1 - PParabolic.spatialLength x ^ d) ^ (-β)
    (β * d) ^ (p.val.val - 1) * P *
      ((n : ℝ) * (1 - PParabolic.spatialLength x ^ d) + k * d * PParabolic.spatialLength x ^ d) ≤
      ((β * d) ^ (p.val.val - 1) * ((n : ℝ) + k * d + 1)) * P := by
  intro d β k P
  have hd : 0 < d := div_pos (lt_trans zero_lt_one p.val.one_lt) (sub_pos.mpr p.val.one_lt)
  have hβ : 0 < β := div_pos (lt_trans zero_lt_one p.val.one_lt) (sub_pos.mpr p.property)
  have hk : 0 < k := mul_pos (by linarith) (sub_pos.mpr p.val.one_lt)
  have hz0 : 0 ≤ PParabolic.spatialLength x ^ d :=
    Real.rpow_nonneg (by rw [PParabolic.Analysis.spatialLength_eq_norm]; exact norm_nonneg _) _
  have hz1 : PParabolic.spatialLength x ^ d ≤ 1 := (sub_pos.mp (plateau_base_pos p hx)).le
  have hP : 0 ≤ P := Real.rpow_nonneg (plateau_base_pos p hx).le _
  have hc : 0 ≤ (β * d) ^ (p.val.val - 1) := Real.rpow_nonneg (mul_pos hβ hd).le _
  have h1 : (n : ℝ) * (1 - PParabolic.spatialLength x ^ d) ≤ n := by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (sub_le_self 1 hz0) (Nat.cast_nonneg n)
  have h2 : k * d * PParabolic.spatialLength x ^ d ≤ k * d := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hz1 (mul_pos hk hd).le
  have hbr : (n : ℝ) * (1 - PParabolic.spatialLength x ^ d) + k * d * PParabolic.spatialLength x ^ d ≤
      (n : ℝ) + k * d + 1 := by linarith
  calc
    _ ≤ (β * d) ^ (p.val.val - 1) * P * ((n : ℝ) + k * d + 1) :=
      mul_le_mul_of_nonneg_left hbr (mul_nonneg hc hP)
    _ = _ := by ring

private theorem plateau_profile_hasFDerivAt {n : ℕ} (p : {p : PParabolic.Exponent // p.val < 2})
    {x : PParabolic.Space n} (hx : x ∈ PParabolic.euclideanBall 1) :
    let d := p.val.val / (p.val.val - 1)
    let β := p.val.val / (2 - p.val.val)
    HasFDerivAt (fun y : PParabolic.Space n => (1 - PParabolic.spatialLength y ^ d) ^ (-β))
      ((β * d * PParabolic.spatialLength x ^ (d - 2) * (1 - PParabolic.spatialLength x ^ d) ^ (-β - 1)) •
        (innerSL ℝ (PParabolic.HilbertVec.ofVec x)).comp (PParabolic.HilbertVec.ofVecL n)) x := by
  intro d β
  have hd : 1 < d := by
    dsimp [d]
    rw [lt_div_iff₀ (sub_pos.mpr p.val.one_lt)]
    linarith
  have hnorm : HasFDerivAt (fun y : PParabolic.Space n => PParabolic.spatialLength y ^ d)
      ((d * PParabolic.spatialLength x ^ (d - 2)) •
        (innerSL ℝ (PParabolic.HilbertVec.ofVec x)).comp (PParabolic.HilbertVec.ofVecL n)) x := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm, Function.comp_def, ContinuousLinearMap.smul_comp] using
      (hasFDerivAt_norm_rpow (PParabolic.HilbertVec.ofVec x) hd).comp x
        (PParabolic.HilbertVec.ofVecL n).hasFDerivAt
  have hp := ((hasFDerivAt_const (1 : ℝ) x).sub hnorm).rpow_const
    (p := -β) (Or.inl (by exact (plateau_base_pos p hx).ne'))
  simp only [Pi.sub_def] at hp
  apply hp.congr_fderiv
  ext y
  simp only [zero_sub, smul_apply, neg_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
  ring

private theorem plateau_gradient_formula {n : ℕ} (p : {p : PParabolic.Exponent // p.val < 2})
    {x : PParabolic.Space n} (hx : x ∈ PParabolic.euclideanBall 1) :
    let d := p.val.val / (p.val.val - 1)
    let β := p.val.val / (2 - p.val.val)
    let P := fun y : PParabolic.Space n => (1 - PParabolic.spatialLength y ^ d) ^ (-β)
    PParabolic.HilbertVec.ofVec (fun i : Fin n => fderiv ℝ P x (Pi.single i 1)) =
      (β * d * PParabolic.spatialLength x ^ (d - 2) * (1 - PParabolic.spatialLength x ^ d) ^ (-β - 1)) •
        PParabolic.HilbertVec.ofVec x := by
  intro d β P
  apply PiLp.ext
  intro i
  have hb : inner ℝ (PParabolic.HilbertVec.ofVec x) (PParabolic.HilbertVec.ofVec (Pi.single i 1)) = x i := by
    rw [← PParabolic.Analysis.Internal.spatialPairing_eq_inner]
    simp only [PParabolic.Analysis.Internal.spatialPairing, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  change fderiv ℝ P x (Pi.single i 1) = _
  rw [(plateau_profile_hasFDerivAt p hx).fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    PParabolic.HilbertVec.ofVecL_apply, hb, smul_eq_mul, PiLp.smul_apply]
  rfl

private theorem plateau_flux_coefficient (p : {p : PParabolic.Exponent // p.val < 2})
    (r z : ℝ) (hr : 0 < r) (hz : 0 < z) :
    let d := p.val.val / (p.val.val - 1)
    let β := p.val.val / (2 - p.val.val)
    let k := (β + 1) * (p.val.val - 1)
    (β * d * r ^ (d - 2) * z ^ (-β - 1)) ^ (p.val.val - 1) * r ^ (p.val.val - 2) =
      (β * d) ^ (p.val.val - 1) * z ^ (-k) := by
  intro d β k
  have hd : 0 < d := div_pos (lt_trans zero_lt_one p.val.one_lt) (sub_pos.mpr p.val.one_lt)
  have hβ : 0 < β := div_pos (lt_trans zero_lt_one p.val.one_lt) (sub_pos.mpr p.property)
  have he : (d - 2) * (p.val.val - 1) + (p.val.val - 2) = 0 := by
    dsimp [d]
    field_simp [(sub_pos.mpr p.val.one_lt).ne']
    ring
  have hk : (-β - 1) * (p.val.val - 1) = -k := by dsimp [k]; ring
  rw [Real.mul_rpow (mul_pos (mul_pos hβ hd) (Real.rpow_pos_of_pos hr _)).le
      (Real.rpow_pos_of_pos hz _).le,
    Real.mul_rpow (mul_pos hβ hd).le (Real.rpow_pos_of_pos hr _).le,
    ← Real.rpow_mul hr.le, ← Real.rpow_mul hz.le, hk]
  calc
    _ = (β * d) ^ (p.val.val - 1) * z ^ (-k) *
      (r ^ ((d - 2) * (p.val.val - 1)) * r ^ (p.val.val - 2)) := by ring
    _ = _ := by rw [← Real.rpow_add hr, he, Real.rpow_zero, mul_one]

private theorem plateau_actual_gradient_flux {n : ℕ} (p : {p : PParabolic.Exponent // p.val < 2})
    {x : PParabolic.Space n} (hx : x ∈ PParabolic.euclideanBall 1) :
    let d := p.val.val / (p.val.val - 1)
    let β := p.val.val / (2 - p.val.val)
    let k := (β + 1) * (p.val.val - 1)
    let P := fun y : PParabolic.Space n => (1 - PParabolic.spatialLength y ^ d) ^ (-β)
    PParabolic.Equation.pFlux p.val (PParabolic.HilbertVec.ofVec (fun i : Fin n => fderiv ℝ P x (Pi.single i 1))) =
      ((β * d) ^ (p.val.val - 1) * (1 - PParabolic.spatialLength x ^ d) ^ (-k)) • PParabolic.HilbertVec.ofVec x := by
  intro d β k P
  rw [plateau_gradient_formula p hx]
  by_cases hx0 : x = 0
  · subst x
    simp [PParabolic.Equation.pFlux]
  have hr : 0 < PParabolic.spatialLength x := by
    rw [PParabolic.Analysis.spatialLength_eq_norm]
    apply norm_pos_iff.mpr
    intro hz
    apply hx0
    have h := congrArg PParabolic.HilbertVec.toVec hz
    apply funext
    intro i
    have hi := congrFun h i
    simpa only [PParabolic.HilbertVec.toVec, PParabolic.HilbertVec.toVec_ofVec, PiLp.zero_apply, Pi.zero_apply] using hi
  have hz := plateau_base_pos p hx
  have hd : 0 < d := div_pos (lt_trans zero_lt_one p.val.one_lt) (sub_pos.mpr p.val.one_lt)
  have hβ : 0 < β := div_pos (lt_trans zero_lt_one p.val.one_lt) (sub_pos.mpr p.property)
  let A := β * d * PParabolic.spatialLength x ^ (d - 2) * (1 - PParabolic.spatialLength x ^ d) ^ (-β - 1)
  have hA : 0 < A := mul_pos (mul_pos (mul_pos hβ hd) (Real.rpow_pos_of_pos hr _))
    (Real.rpow_pos_of_pos hz _)
  change PParabolic.Equation.pFlux p.val (A • PParabolic.HilbertVec.ofVec x) = _
  rw [PParabolic.Equation.pFlux, norm_smul, Real.norm_eq_abs, abs_of_pos hA,
    ← PParabolic.Analysis.spatialLength_eq_norm, Real.mul_rpow hA.le hr.le, smul_smul]
  congr 1
  calc
    _ = (A ^ (p.val.val - 2) * A) * PParabolic.spatialLength x ^ (p.val.val - 2) := by ring
    _ = A ^ (p.val.val - 1) * PParabolic.spatialLength x ^ (p.val.val - 2) := by
      rw [← Real.rpow_add_one hA.ne']
      congr 2
      ring
    _ = _ := plateau_flux_coefficient p (PParabolic.spatialLength x) (1 - PParabolic.spatialLength x ^ d) hr hz

private theorem plateau_flux_component_derivative {n : ℕ} (p : {p : PParabolic.Exponent // p.val < 2})
    {x : PParabolic.Space n} (hx : x ∈ PParabolic.euclideanBall 1) (i : Fin n) :
    let d := p.val.val / (p.val.val - 1)
    let β := p.val.val / (2 - p.val.val)
    let k := (β + 1) * (p.val.val - 1)
    let c := (β * d) ^ (p.val.val - 1)
    fderiv ℝ (fun y : PParabolic.Space n => c * (1 - PParabolic.spatialLength y ^ d) ^ (-k) * y i) x (Pi.single i 1) =
      c * (1 - PParabolic.spatialLength x ^ d) ^ (-k) +
      c * k * d * PParabolic.spatialLength x ^ (d - 2) * (1 - PParabolic.spatialLength x ^ d) ^ (-k - 1) * (x i) ^ 2 := by
  intro d β k c
  have hd : 1 < d := by
    dsimp [d]
    rw [lt_div_iff₀ (sub_pos.mpr p.val.one_lt)]
    linarith
  have hnorm : HasFDerivAt (fun y : PParabolic.Space n => PParabolic.spatialLength y ^ d)
      ((d * PParabolic.spatialLength x ^ (d - 2)) •
        (innerSL ℝ (PParabolic.HilbertVec.ofVec x)).comp (PParabolic.HilbertVec.ofVecL n)) x := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm, Function.comp_def, ContinuousLinearMap.smul_comp] using
      (hasFDerivAt_norm_rpow (PParabolic.HilbertVec.ofVec x) hd).comp x
        (PParabolic.HilbertVec.ofVecL n).hasFDerivAt
  have hc := (((hasFDerivAt_const (1 : ℝ) x).sub hnorm).rpow_const
    (p := -k) (Or.inl (by exact (plateau_base_pos p hx).ne'))).const_mul c
  simp only [Pi.sub_def] at hc
  have hh := hc.mul (hasFDerivAt_apply i x)
  simp only [Pi.mul_def] at hh
  have hb : inner ℝ (PParabolic.HilbertVec.ofVec x) (PParabolic.HilbertVec.ofVec (Pi.single i 1)) = x i := by
    rw [← PParabolic.Analysis.Internal.spatialPairing_eq_inner]
    simp only [PParabolic.Analysis.Internal.spatialPairing, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hh.fderiv]
  simp only [smul_apply, add_apply, zero_sub, neg_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, PParabolic.HilbertVec.ofVecL_apply, hb, smul_eq_mul,
    ContinuousLinearMap.proj_apply, Pi.single_eq_same]
  ring

private theorem plateau_radial_power_times_square (p : {p : PParabolic.Exponent // p.val < 2})
    (r : ℝ) (hr : 0 ≤ r) :
    let d := p.val.val / (p.val.val - 1)
    r ^ (d - 2) * r ^ 2 = r ^ d := by
  intro d
  have hd : 2 < d := by
    dsimp [d]
    rw [lt_div_iff₀ (sub_pos.mpr p.val.one_lt)]
    linarith [p.property]
  rcases hr.eq_or_lt with hr | hr
  · subst r
    rw [Real.zero_rpow (sub_pos.mpr hd).ne', zero_mul,
      Real.zero_rpow (lt_trans (by norm_num : (0 : ℝ) < 2) hd).ne']
  · rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr]
    congr 1
    ring

private theorem plateau_flux_divergence {n : ℕ} (p : {p : PParabolic.Exponent // p.val < 2})
    {x : PParabolic.Space n} (hx : x ∈ PParabolic.euclideanBall 1) :
    let d := p.val.val / (p.val.val - 1)
    let β := p.val.val / (2 - p.val.val)
    let k := (β + 1) * (p.val.val - 1)
    let c := (β * d) ^ (p.val.val - 1)
    let F := fun y : PParabolic.Space n => (c * (1 - PParabolic.spatialLength y ^ d) ^ (-k)) • PParabolic.HilbertVec.ofVec y
    (∑ i : Fin n, fderiv ℝ (fun y => (F y) i) x (Pi.single i 1)) =
      c * (1 - PParabolic.spatialLength x ^ d) ^ (-β) *
        ((n : ℝ) * (1 - PParabolic.spatialLength x ^ d) + k * d * PParabolic.spatialLength x ^ d) := by
  intro d β k c F
  have hcomponents (i : Fin n) : fderiv ℝ (fun y => (F y) i) x (Pi.single i 1) =
      c * (1 - PParabolic.spatialLength x ^ d) ^ (-k) +
      c * k * d * PParabolic.spatialLength x ^ (d - 2) * (1 - PParabolic.spatialLength x ^ d) ^ (-k - 1) * (x i) ^ 2 := by
    exact plateau_flux_component_derivative p hx i
  simp_rw [hcomponents]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]
  have hs : (∑ i : Fin n, x i ^ 2) = PParabolic.spatialLength x ^ 2 := by
    rw [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.norm_sq_eq_sum_sq]
  rw [hs]
  have hp := plateau_radial_power_times_square p (PParabolic.spatialLength x)
    (by rw [PParabolic.Analysis.spatialLength_eq_norm]; exact norm_nonneg _)
  have hk : -k - 1 = -β := by
    have he := (plateau_exponent_identities p).1
    change k + 1 = β at he
    linarith
  have hbase := plateau_base_pos p hx
  have hpbase : (1 - PParabolic.spatialLength x ^ d) ^ (-k) =
      (1 - PParabolic.spatialLength x ^ d) ^ (-β) * (1 - PParabolic.spatialLength x ^ d) := by
    rw [← Real.rpow_add_one hbase.ne']
    congr 1
    linarith
  rw [hk, hpbase]
  calc
    _ = (n : ℝ) * (c * ((1 - PParabolic.spatialLength x ^ d) ^ (-β) * (1 - PParabolic.spatialLength x ^ d))) +
        c * k * d * (1 - PParabolic.spatialLength x ^ d) ^ (-β) *
          (PParabolic.spatialLength x ^ (d - 2) * PParabolic.spatialLength x ^ 2) := by ring
    _ = _ := by rw [hp]; ring

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.plateau_scaled_length {n : ℕ} (R : ℝ) (hR : 0 < R) (x : PParabolic.Space n) :
    PParabolic.spatialLength (R⁻¹ • x) = PParabolic.spatialLength x / R := by
  rw [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.Analysis.spatialLength_eq_norm]
  have he : PParabolic.HilbertVec.ofVec (R⁻¹ • x) = R⁻¹ • PParabolic.HilbertVec.ofVec x := rfl
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
  ring

private theorem plateau_scaled_mem_ball {n : ℕ} (R : ℝ) (hR : 0 < R)
    {x : PParabolic.Space n} (hx : PParabolic.spatialLength x < R) : R⁻¹ • x ∈ PParabolic.euclideanBall 1 := by
  change PParabolic.spatialLength (R⁻¹ • x) < 1
  rw [PParabolic.Regularity.Internal.LocalEnergy.Singular.plateau_scaled_length R hR, div_lt_one hR]
  exact hx

private theorem plateau_time_derivative (p : {p : PParabolic.Exponent // p.val < 2})
    (C R s t v : ℝ) (ht : s < t) :
    let δ := 1 / (2 - p.val.val)
    let β := p.val.val / (2 - p.val.val)
    HasDerivAt (fun u => C * (u - s) ^ δ * R ^ (-β) * v)
      (C * δ * (t - s) ^ (δ - 1) * R ^ (-β) * v) t := by
  intro δ β
  have hd := (((((hasDerivAt_id t).sub_const s).rpow_const (p := δ)
    (Or.inl (sub_pos.mpr ht).ne')).const_mul C).mul_const (R ^ (-β))).mul_const v
  simp only [id_eq] at hd
  apply hd.congr_deriv
  ring

private theorem plateau_initial_limit (p : {p : PParabolic.Exponent // p.val < 2})
    (C R s v : ℝ) :
    let δ := 1 / (2 - p.val.val)
    let β := p.val.val / (2 - p.val.val)
    Tendsto (fun t => C * (t - s) ^ δ * R ^ (-β) * v) (𝓝[>] s) (𝓝 0) := by
  intro δ β
  have hδ : 0 < δ := one_div_pos.mpr (sub_pos.mpr p.property)
  have hc : Continuous (fun t : ℝ => C * (t - s) ^ δ * R ^ (-β) * v) :=
    ((continuous_const.mul ((continuous_id.sub continuous_const).rpow_const
      (fun _ => Or.inr hδ.le))).mul continuous_const).mul continuous_const
  simpa only [sub_self, Real.zero_rpow hδ.ne', mul_zero, zero_mul] using
    (hc.tendsto s).mono_left nhdsWithin_le_nhds

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.plateau_lateral_blowup (p : {p : PParabolic.Exponent // p.val < 2})
    (C R s t : ℝ) (hC : 0 < C) (hR : 0 < R) (ht : s < t) :
    let d := p.val.val / (p.val.val - 1)
    let β := p.val.val / (2 - p.val.val)
    let δ := 1 / (2 - p.val.val)
    Tendsto (fun r : ℝ => C * (t - s) ^ δ * R ^ (-β) * (1 - (r / R) ^ d) ^ (-β))
      (𝓝[<] R) atTop := by
  intro d β δ
  have hd : 0 < d := div_pos (lt_trans zero_lt_one p.val.one_lt) (sub_pos.mpr p.val.one_lt)
  have hβ : 0 < β := div_pos (lt_trans zero_lt_one p.val.one_lt) (sub_pos.mpr p.property)
  have hratio : ContinuousAt (fun r : ℝ => r / R) R := continuousAt_id.div_const R
  have hrpow : ContinuousAt (fun r : ℝ => (r / R) ^ d) R :=
    hratio.rpow_const (Or.inr hd.le)
  have hbasecont : ContinuousAt (fun r : ℝ => 1 - (r / R) ^ d) R :=
    continuousAt_const.sub hrpow
  have hb : Tendsto (fun r : ℝ => 1 - (r / R) ^ d) (𝓝[<] R) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa only [div_self hR.ne', Real.one_rpow, sub_self] using
        hbasecont.tendsto.mono_left nhdsWithin_le_nhds
    · have hpos : ∀ᶠ r : ℝ in 𝓝[<] R, 0 < r :=
        (eventually_gt_nhds hR).filter_mono nhdsWithin_le_nhds
      filter_upwards [self_mem_nhdsWithin, hpos] with r hr hr0
      change 0 < 1 - (r / R) ^ d
      apply sub_pos.mpr
      exact Real.rpow_lt_one (div_pos hr0 hR).le ((div_lt_one hR).mpr hr) hd
  have hp := (tendsto_rpow_neg_nhdsGT_zero (neg_neg_of_pos hβ)).comp hb
  exact hp.const_mul_atTop (mul_pos (mul_pos hC (Real.rpow_pos_of_pos (sub_pos.mpr ht) _))
    (Real.rpow_pos_of_pos hR _))

private theorem plateau_scaled_gradient_flux {n : ℕ} (p : {p : PParabolic.Exponent // p.val < 2})
    (C R s t : ℝ) (hC : 0 < C) (hR : 0 < R) (ht : s < t)
    {x : PParabolic.Space n} (hx : PParabolic.spatialLength x < R) :
    let d := p.val.val / (p.val.val - 1)
    let β := p.val.val / (2 - p.val.val)
    let δ := 1 / (2 - p.val.val)
    let k := (β + 1) * (p.val.val - 1)
    let P := fun y : PParabolic.Space n => (1 - PParabolic.spatialLength y ^ d) ^ (-β)
    let H := fun y : PParabolic.Space n => PParabolic.HilbertVec.ofVec (fun i : Fin n => fderiv ℝ P y (Pi.single i 1))
    let F := fun y : PParabolic.Space n => ((β * d) ^ (p.val.val - 1) * (1 - PParabolic.spatialLength y ^ d) ^ (-k)) •
      PParabolic.HilbertVec.ofVec y
    let A := C * (t - s) ^ δ * R ^ (-β - 1)
    PParabolic.Equation.pFlux p.val (A • H (R⁻¹ • x)) = A ^ (p.val.val - 1) • F (R⁻¹ • x) := by
  intro d β δ k P H F A
  have hA : 0 < A := mul_pos (mul_pos hC (Real.rpow_pos_of_pos (sub_pos.mpr ht) _))
    (Real.rpow_pos_of_pos hR _)
  rw [PParabolic.Equation.Internal.LocalEnergy.Scaling.pFlux_smul_pos p.val hA]
  rw [plateau_actual_gradient_flux p (plateau_scaled_mem_ball R hR hx)]

private theorem plateau_scaled_amplitude_power (p : {p : PParabolic.Exponent // p.val < 2})
    (C R s t : ℝ) (hC : 0 < C) (hR : 0 < R) (ht : s < t) :
    let β := p.val.val / (2 - p.val.val)
    let δ := 1 / (2 - p.val.val)
    (C * (t - s) ^ δ * R ^ (-β - 1)) ^ (p.val.val - 1) * R⁻¹ =
      C ^ (p.val.val - 1) * (t - s) ^ ((p.val.val - 1) * δ) *
        R ^ (-(p.val.val - 1) * β - p.val.val) := by
  intro β δ
  rw [Real.mul_rpow (mul_pos hC (Real.rpow_pos_of_pos (sub_pos.mpr ht) _)).le
      (Real.rpow_pos_of_pos hR _).le,
    Real.mul_rpow hC.le (Real.rpow_pos_of_pos (sub_pos.mpr ht) _).le,
    ← Real.rpow_mul (sub_pos.mpr ht).le, ← Real.rpow_mul hR.le, ← Real.rpow_neg_one R]
  calc
    _ = C ^ (p.val.val - 1) * (t - s) ^ ((p.val.val - 1) * δ) *
      (R ^ ((-β - 1) * (p.val.val - 1)) * R ^ (-1 : ℝ)) := by rw [mul_comm δ]; ring
    _ = _ := by
      rw [← Real.rpow_add hR]
      congr 2
      ring

private theorem plateau_flux_component_contDiff {n : ℕ} (p : {p : PParabolic.Exponent // p.val < 2})
    (i : Fin n) :
    let d := p.val.val / (p.val.val - 1)
    let β := p.val.val / (2 - p.val.val)
    let k := (β + 1) * (p.val.val - 1)
    let c := (β * d) ^ (p.val.val - 1)
    ContDiffOn ℝ 1 (fun x : PParabolic.Space n => c * (1 - PParabolic.spatialLength x ^ d) ^ (-k) * x i)
      (PParabolic.euclideanBall 1) := by
  intro d β k c
  have hbase : ContDiffOn ℝ 1 (fun x : PParabolic.Space n => (1 - PParabolic.spatialLength x ^ d) ^ (-k))
      (PParabolic.euclideanBall 1) :=
    (contDiffOn_const.sub (plateau_radial_power_contDiff p).contDiffOn).rpow_const_of_ne
      (fun x hx => (plateau_base_pos p hx).ne')
  simpa only [Pi.mul_def] using
    ((contDiffOn_const (c := c)).mul hbase).mul (contDiff_apply ℝ (fun _ : Fin n => ℝ) i).contDiffOn

private theorem plateau_dilated_flux_divergence {n : ℕ} (p : {p : PParabolic.Exponent // p.val < 2})
    (K R : ℝ) (hR : 0 < R) {x : PParabolic.Space n} (hx : PParabolic.spatialLength x < R) :
    let d := p.val.val / (p.val.val - 1)
    let β := p.val.val / (2 - p.val.val)
    let k := (β + 1) * (p.val.val - 1)
    let F := fun y : PParabolic.Space n => ((β * d) ^ (p.val.val - 1) * (1 - PParabolic.spatialLength y ^ d) ^ (-k)) • PParabolic.HilbertVec.ofVec y
    (∑ i : Fin n, fderiv ℝ (fun y => K * (F (R⁻¹ • y)) i) x (Pi.single i 1)) =
      (K * R⁻¹) * (∑ i : Fin n, fderiv ℝ (fun y => (F y) i) (R⁻¹ • x) (Pi.single i 1)) := by
  intro d β k F
  have hu := plateau_scaled_mem_ball R hR hx
  have hterm (i : Fin n) :
      fderiv ℝ (fun y => K * (F (R⁻¹ • y)) i) x (Pi.single i 1) =
        (K * R⁻¹) * fderiv ℝ (fun y => (F y) i) (R⁻¹ • x) (Pi.single i 1) := by
    have hf : DifferentiableAt ℝ (fun y => (F y) i) (R⁻¹ • x) :=
      ((plateau_flux_component_contDiff p i).contDiffAt
        ((PParabolic.Analysis.isOpen_euclideanBall 1).mem_nhds hu)).differentiableAt one_ne_zero
    let L : PParabolic.Space n →L[ℝ] PParabolic.Space n := R⁻¹ • ContinuousLinearMap.id ℝ (PParabolic.Space n)
    have hh := (hf.hasFDerivAt.comp x L.hasFDerivAt).const_mul K
    simp only [Function.comp_def] at hh
    rw [hh.fderiv]
    change K * (fderiv ℝ (fun y => (F y) i) (R⁻¹ • x) (R⁻¹ • Pi.single i 1)) = _
    rw [map_smul]
    change K * (R⁻¹ * _) = _
    ring
  simp_rw [hterm]
  exact (Finset.mul_sum _ _ _).symm

private theorem plateau_scaled_spatial_divergence {n : ℕ} (p : {p : PParabolic.Exponent // p.val < 2})
    (C R s t : ℝ) (hC : 0 < C) (hR : 0 < R) (ht : s < t)
    {x : PParabolic.Space n} (hx : PParabolic.spatialLength x < R) :
    let d := p.val.val / (p.val.val - 1)
    let β := p.val.val / (2 - p.val.val)
    let δ := 1 / (2 - p.val.val)
    let k := (β + 1) * (p.val.val - 1)
    let P := fun y : PParabolic.Space n => (1 - PParabolic.spatialLength y ^ d) ^ (-β)
    let H := fun y : PParabolic.Space n => PParabolic.HilbertVec.ofVec (fun i : Fin n => fderiv ℝ P y (Pi.single i 1))
    let F := fun y : PParabolic.Space n => ((β * d) ^ (p.val.val - 1) * (1 - PParabolic.spatialLength y ^ d) ^ (-k)) • PParabolic.HilbertVec.ofVec y
    let A := C * (t - s) ^ δ * R ^ (-β - 1)
    (∑ i : Fin n, fderiv ℝ (fun y => (PParabolic.Equation.pFlux p.val (A • H (R⁻¹ • y))) i) x (Pi.single i 1)) =
      (C ^ (p.val.val - 1) * (t - s) ^ ((p.val.val - 1) * δ) *
        R ^ (-(p.val.val - 1) * β - p.val.val)) *
      (∑ i : Fin n, fderiv ℝ (fun y => (F y) i) (R⁻¹ • x) (Pi.single i 1)) := by
  intro d β δ k P H F A
  have hterm (i : Fin n) :
      fderiv ℝ (fun y => (PParabolic.Equation.pFlux p.val (A • H (R⁻¹ • y))) i) x (Pi.single i 1) =
        fderiv ℝ (fun y => A ^ (p.val.val - 1) * (F (R⁻¹ • y)) i) x (Pi.single i 1) := by
    have hevent : (fun y : PParabolic.Space n => (PParabolic.Equation.pFlux p.val (A • H (R⁻¹ • y))) i) =ᶠ[𝓝 x]
        (fun y => A ^ (p.val.val - 1) * (F (R⁻¹ • y)) i) := by
      filter_upwards [(PParabolic.Analysis.isOpen_euclideanBall R).mem_nhds hx] with y hy
      have he : PParabolic.Equation.pFlux p.val (A • H (R⁻¹ • y)) =
          A ^ (p.val.val - 1) • F (R⁻¹ • y) :=
        plateau_scaled_gradient_flux p C R s t hC hR ht hy
      simpa only [PiLp.smul_apply, smul_eq_mul] using congrArg (fun v : PParabolic.HilbertVec n => v i) he
    exact congrArg (fun L : PParabolic.Space n →L[ℝ] ℝ => L (Pi.single i 1)) (hevent.fderiv_eq (𝕜 := ℝ))
  simp_rw [hterm]
  rw [plateau_dilated_flux_divergence p (A ^ (p.val.val - 1)) R hR hx,
    plateau_scaled_amplitude_power p C R s t hC hR ht]

private theorem plateau_time_flux_factor_identity (p : {p : PParabolic.Exponent // p.val < 2})
    (C R s t : ℝ) (hC : 0 < C) :
    let β := p.val.val / (2 - p.val.val)
    let δ := 1 / (2 - p.val.val)
    C * δ * (t - s) ^ (δ - 1) * R ^ (-β) =
      (C ^ (p.val.val - 1) * (t - s) ^ ((p.val.val - 1) * δ) *
        R ^ (-(p.val.val - 1) * β - p.val.val)) * (C ^ (2 - p.val.val) / (2 - p.val.val)) := by
  intro β δ
  have hδ : δ - 1 = (p.val.val - 1) * δ := (plateau_exponent_identities p).2.1
  have hβ : -(p.val.val - 1) * β - p.val.val = -β := by
    have he := (plateau_exponent_identities p).2.2
    change β = (p.val.val - 1) * β + p.val.val at he
    linarith
  have hpow : C ^ (p.val.val - 1) * C ^ (2 - p.val.val) = C := by
    rw [← Real.rpow_add hC]
    have he : p.val.val - 1 + (2 - p.val.val) = 1 := by ring
    rw [he, Real.rpow_one]
  rw [hδ, hβ]
  calc
    _ = (C ^ (p.val.val - 1) * C ^ (2 - p.val.val)) * δ *
        (t - s) ^ ((p.val.val - 1) * δ) * R ^ (-β) := by rw [hpow]
    _ = _ := by dsimp [δ]; ring

private theorem plateau_scaled_residual_nonneg {n : ℕ} (p : {p : PParabolic.Exponent // p.val < 2})
    (C R s t : ℝ) (hC : 0 < C) (hR : 0 < R) (ht : s < t)
    {x : PParabolic.Space n} (hx : PParabolic.spatialLength x < R) :
    let d := p.val.val / (p.val.val - 1)
    let β := p.val.val / (2 - p.val.val)
    let δ := 1 / (2 - p.val.val)
    let k := (β + 1) * (p.val.val - 1)
    let c := (β * d) ^ (p.val.val - 1)
    let P := fun y : PParabolic.Space n => (1 - PParabolic.spatialLength y ^ d) ^ (-β)
    let F := fun y : PParabolic.Space n => (c * (1 - PParabolic.spatialLength y ^ d) ^ (-k)) • PParabolic.HilbertVec.ofVec y
    c * ((n : ℝ) + k * d + 1) ≤ C ^ (2 - p.val.val) / (2 - p.val.val) →
      0 ≤ C * δ * (t - s) ^ (δ - 1) * R ^ (-β) * P (R⁻¹ • x) -
        (C ^ (p.val.val - 1) * (t - s) ^ ((p.val.val - 1) * δ) *
          R ^ (-(p.val.val - 1) * β - p.val.val)) *
        (∑ i : Fin n, fderiv ℝ (fun y => (F y) i) (R⁻¹ • x) (Pi.single i 1)) := by
  intro d β δ k c P F hc
  have hu := plateau_scaled_mem_ball R hR hx
  have hP : 0 ≤ P (R⁻¹ • x) := Real.rpow_nonneg (plateau_base_pos p hu).le _
  have hdiv : (∑ i : Fin n, fderiv ℝ (fun y => (F y) i) (R⁻¹ • x) (Pi.single i 1)) ≤
      (C ^ (2 - p.val.val) / (2 - p.val.val)) * P (R⁻¹ • x) := by
    rw [plateau_flux_divergence p hu]
    exact (plateau_structural_bound p hu).trans (mul_le_mul_of_nonneg_right hc hP)
  have hK : 0 ≤ C ^ (p.val.val - 1) * (t - s) ^ ((p.val.val - 1) * δ) *
      R ^ (-(p.val.val - 1) * β - p.val.val) :=
    (mul_pos (mul_pos (Real.rpow_pos_of_pos hC _) (Real.rpow_pos_of_pos (sub_pos.mpr ht) _))
      (Real.rpow_pos_of_pos hR _)).le
  apply sub_nonneg.mpr
  calc
    _ ≤ (C ^ (p.val.val - 1) * (t - s) ^ ((p.val.val - 1) * δ) *
        R ^ (-(p.val.val - 1) * β - p.val.val)) *
        ((C ^ (2 - p.val.val) / (2 - p.val.val)) * P (R⁻¹ • x)) :=
      mul_le_mul_of_nonneg_left hdiv hK
    _ = _ := by rw [plateau_time_flux_factor_identity p C R s t hC]; ring

private theorem plateau_real_power_measurable (e : ℝ) : Measurable (fun r : ℝ => r ^ e) := by
  apply measurable_of_continuousOn_compl_singleton 0
  intro r hr
  exact (Real.continuousAt_rpow_const r e (Or.inl hr)).continuousWithinAt

private theorem plateau_scaled_fields_measurable {n : ℕ} (p : {p : PParabolic.Exponent // p.val < 2})
    (C R s : ℝ) :
    let d := p.val.val / (p.val.val - 1)
    let β := p.val.val / (2 - p.val.val)
    let δ := 1 / (2 - p.val.val)
    let P := fun y : PParabolic.Space n => (1 - PParabolic.spatialLength y ^ d) ^ (-β)
    let H := fun y : PParabolic.Space n => PParabolic.HilbertVec.ofVec (fun i : Fin n => fderiv ℝ P y (Pi.single i 1))
    Measurable (fun z : PParabolic.Space n × ℝ => C * (z.2 - s) ^ δ * R ^ (-β) * P (R⁻¹ • z.1)) ∧
      Measurable (fun z : PParabolic.Space n × ℝ => (C * (z.2 - s) ^ δ * R ^ (-β - 1)) • H (R⁻¹ • z.1)) := by
  intro d β δ P H
  have hP : Measurable P := (plateau_real_power_measurable (-β)).comp
    ((continuous_const.sub (plateau_radial_power_contDiff p).continuous).measurable)
  have hcoords : Measurable (fun x : PParabolic.Space n => fun i : Fin n => fderiv ℝ P x (Pi.single i 1)) :=
    Measurable.of_eval (fun i => measurable_fderiv_apply_const ℝ P (Pi.single i 1))
  have hH : Measurable H := (PParabolic.HilbertVec.ofVecL n).continuous.measurable.comp hcoords
  have hspace : Continuous (fun z : PParabolic.Space n × ℝ => R⁻¹ • z.1) := continuous_fst.const_smul R⁻¹
  have hamp : Measurable (fun z : PParabolic.Space n × ℝ => C * (z.2 - s) ^ δ) :=
    measurable_const.mul ((plateau_real_power_measurable δ).comp (measurable_snd.sub_const s))
  exact ⟨(hamp.mul_const (R ^ (-β))).mul (hP.comp hspace.measurable),
    (hamp.mul_const (R ^ (-β - 1))).smul (hH.comp hspace.measurable)⟩

private theorem plateau_supported_product_continuous {n : ℕ} {U : Set (PParabolic.Space n)}
    (hU : IsOpen U) (f g : PParabolic.Space n → ℝ) (hf : ContinuousOn f U) (hg : Continuous g)
    (hgs : tsupport g ⊆ U) : Continuous (fun x => f x * g x) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ U
  · exact (hf.continuousAt (hU.mem_nhds hx)).mul hg.continuousAt
  · have hxs : x ∉ tsupport g := fun hs => hx (hgs hs)
    have hev : (fun y => f y * g y) =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hxs] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]
    exact continuousAt_const.congr_of_eventuallyEq hev

private theorem plateau_local_c1_weak_gradient {n : ℕ} {U : Set (PParabolic.Space n)}
    (hU : IsOpen U) (f : PParabolic.Space n → ℝ) (hf : ContDiffOn ℝ 1 f U) :
    PParabolic.FunctionSpaces.HasWeakGradientOn U f (fun x i => fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i)) := by
  intro i phi hphi hcphi hsphi
  have hdf : ContinuousOn (fun x => fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i)) U :=
    (hf.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  have hdphi : Continuous (fun x => fderiv ℝ phi x (PParabolic.FunctionSpaces.Internal.basisVec i)) :=
    (hphi.continuous_fderiv (by simp)).clm_apply continuous_const
  have hsder : tsupport (fun x => fderiv ℝ phi x (PParabolic.FunctionSpaces.Internal.basisVec i)) ⊆ U :=
    (tsupport_fderiv_apply_subset (f := phi) ℝ (PParabolic.FunctionSpaces.Internal.basisVec i)).trans hsphi
  have h1 : Integrable (fun x => fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i) * phi x) volume :=
    (plateau_supported_product_continuous hU _ phi hdf hphi.continuous hsphi).integrable_of_hasCompactSupport hcphi.mul_left
  have h2 : Integrable (fun x => f x * fderiv ℝ phi x (PParabolic.FunctionSpaces.Internal.basisVec i)) volume :=
    (plateau_supported_product_continuous hU f _ hf.continuousOn hdphi hsder).integrable_of_hasCompactSupport
      (hcphi.fderiv_apply (𝕜 := ℝ) (PParabolic.FunctionSpaces.Internal.basisVec i)).mul_left
  have h3 : Integrable (fun x => f x * phi x) volume :=
    (plateau_supported_product_continuous hU f phi hf.continuousOn hphi.continuous hsphi).integrable_of_hasCompactSupport hcphi.mul_left
  have heq := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2 h3
    (fun x hx => ((hf.contDiffAt (hU.mem_nhds (hsphi hx))).differentiableAt one_ne_zero))
    (fun x _ => hphi.differentiable (by simp) x)
  have hz1 : ∀ x, x ∉ U → f x * fderiv ℝ phi x (PParabolic.FunctionSpaces.Internal.basisVec i) = 0 := by
    intro x hx
    rw [fderiv_of_notMem_tsupport ℝ (fun hs => hx (hsphi hs)), zero_apply, mul_zero]
  have hz2 : ∀ x, x ∉ U → fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i) * phi x = 0 := by
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun hs => hx (hsphi hs)), mul_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz1,
    setIntegral_eq_integral_of_forall_compl_eq_zero hz2]
  exact heq

private theorem plateau_dilated_profile_contDiff {n : ℕ} (p : {p : PParabolic.Exponent // p.val < 2})
    (K R : ℝ) (hR : 0 < R) :
    let d := p.val.val / (p.val.val - 1)
    let β := p.val.val / (2 - p.val.val)
    ContDiffOn ℝ 1 (fun x : PParabolic.Space n => K * (1 - PParabolic.spatialLength (R⁻¹ • x) ^ d) ^ (-β))
      (PParabolic.euclideanBall R) := by
  intro d β
  let L : PParabolic.Space n →L[ℝ] PParabolic.Space n := R⁻¹ • ContinuousLinearMap.id ℝ (PParabolic.Space n)
  have hcomp : ContDiffOn ℝ 1 (fun x : PParabolic.Space n =>
      (1 - PParabolic.spatialLength (L x) ^ d) ^ (-β)) (PParabolic.euclideanBall R) :=
    (plateau_profile_contDiff p).comp (L.contDiff.contDiffOn : ContDiffOn ℝ 1 L (PParabolic.euclideanBall R))
      (fun x hx => plateau_scaled_mem_ball R hR hx)
  simpa only [Function.comp_def, Pi.mul_def, L, smul_apply, ContinuousLinearMap.id_apply] using
    (contDiffOn_const (c := K)).mul hcomp

private theorem plateau_dilated_profile_derivative {n : ℕ} (p : {p : PParabolic.Exponent // p.val < 2})
    (K R : ℝ) (hR : 0 < R) {x : PParabolic.Space n} (hx : x ∈ PParabolic.euclideanBall R) (i : Fin n) :
    let d := p.val.val / (p.val.val - 1)
    let β := p.val.val / (2 - p.val.val)
    let P := fun y : PParabolic.Space n => (1 - PParabolic.spatialLength y ^ d) ^ (-β)
    fderiv ℝ (fun y => K * P (R⁻¹ • y)) x (Pi.single i 1) =
      (K * R⁻¹) * fderiv ℝ P (R⁻¹ • x) (Pi.single i 1) := by
  intro d β P
  have hu := plateau_scaled_mem_ball R hR hx
  have hf : DifferentiableAt ℝ P (R⁻¹ • x) :=
    ((plateau_profile_contDiff p).contDiffAt ((PParabolic.Analysis.isOpen_euclideanBall 1).mem_nhds hu)).differentiableAt one_ne_zero
  let L : PParabolic.Space n →L[ℝ] PParabolic.Space n := R⁻¹ • ContinuousLinearMap.id ℝ (PParabolic.Space n)
  have hh := (hf.hasFDerivAt.comp x L.hasFDerivAt).const_mul K
  simp only [Function.comp_def] at hh
  rw [hh.fderiv]
  change K * (fderiv ℝ P (R⁻¹ • x) (R⁻¹ • Pi.single i 1)) = _
  rw [map_smul]
  change K * (R⁻¹ * _) = _
  ring

private theorem plateau_gradient_scale_factor (p : {p : PParabolic.Exponent // p.val < 2})
    (C R s t : ℝ) (hR : 0 < R) :
    let β := p.val.val / (2 - p.val.val)
    let δ := 1 / (2 - p.val.val)
    (C * (t - s) ^ δ * R ^ (-β)) * R⁻¹ = C * (t - s) ^ δ * R ^ (-β - 1) := by
  intro β δ
  rw [mul_assoc, ← Real.rpow_neg_one R, ← Real.rpow_add hR]
  congr 1

private theorem plateau_scaled_slice_weak_gradient {n : ℕ} (p : {p : PParabolic.Exponent // p.val < 2})
    (C R s t : ℝ) (hR : 0 < R) :
    let d := p.val.val / (p.val.val - 1)
    let β := p.val.val / (2 - p.val.val)
    let δ := 1 / (2 - p.val.val)
    let P := fun y : PParabolic.Space n => (1 - PParabolic.spatialLength y ^ d) ^ (-β)
    let H := fun y : PParabolic.Space n => PParabolic.HilbertVec.ofVec (fun i : Fin n => fderiv ℝ P y (Pi.single i 1))
    PParabolic.FunctionSpaces.HasWeakGradientOn (PParabolic.euclideanBall R)
      (fun x => C * (t - s) ^ δ * R ^ (-β) * P (R⁻¹ • x))
      (fun x i => ((C * (t - s) ^ δ * R ^ (-β - 1)) • H (R⁻¹ • x)) i) := by
  intro d β δ P H
  let K := C * (t - s) ^ δ * R ^ (-β)
  have hw := plateau_local_c1_weak_gradient (PParabolic.Analysis.isOpen_euclideanBall R)
    (fun x : PParabolic.Space n => K * P (R⁻¹ • x)) (plateau_dilated_profile_contDiff p K R hR)
  intro i phi hphi hcphi hsphi
  have heq := hw i phi hphi hcphi hsphi
  convert heq using 1
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (PParabolic.Analysis.isOpen_euclideanBall R).measurableSet] with x hx
  congr 1
  rw [show PParabolic.FunctionSpaces.Internal.basisVec i = Pi.single i 1 by ext j; simp [PParabolic.FunctionSpaces.Internal.basisVec, Pi.single_apply]]
  rw [plateau_dilated_profile_derivative p K R hR hx i]
  change (C * (t - s) ^ δ * R ^ (-β - 1)) * _ = (K * R⁻¹) * _
  rw [plateau_gradient_scale_factor p C R s t hR]
  rfl

private theorem plateau_scaled_slice_weak_gradient_on {n : ℕ} (p : {p : PParabolic.Exponent // p.val < 2})
    (C R s t : ℝ) (hR : 0 < R) (D : Set (PParabolic.Space n)) (hD : IsOpen D)
    (hDR : D ⊆ PParabolic.euclideanBall R) :
    let d := p.val.val / (p.val.val - 1)
    let β := p.val.val / (2 - p.val.val)
    let δ := 1 / (2 - p.val.val)
    let P := fun y : PParabolic.Space n => (1 - PParabolic.spatialLength y ^ d) ^ (-β)
    let H := fun y : PParabolic.Space n => PParabolic.HilbertVec.ofVec (fun i : Fin n => fderiv ℝ P y (Pi.single i 1))
    PParabolic.FunctionSpaces.HasWeakGradientOn D
      (fun x => C * (t - s) ^ δ * R ^ (-β) * P (R⁻¹ • x))
      (fun x i => ((C * (t - s) ^ δ * R ^ (-β - 1)) • H (R⁻¹ • x)) i) := by
  intro d β δ P H
  let K := C * (t - s) ^ δ * R ^ (-β)
  have hw := plateau_local_c1_weak_gradient hD
    (fun x : PParabolic.Space n => K * P (R⁻¹ • x)) ((plateau_dilated_profile_contDiff p K R hR).mono hDR)
  intro i phi hphi hcphi hsphi
  have heq := hw i phi hphi hcphi hsphi
  convert heq using 1
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
  congr 1
  rw [show PParabolic.FunctionSpaces.Internal.basisVec i = Pi.single i 1 by ext j; simp [PParabolic.FunctionSpaces.Internal.basisVec, Pi.single_apply]]
  rw [plateau_dilated_profile_derivative p K R hR (hDR hx) i]
  change (C * (t - s) ^ δ * R ^ (-β - 1)) * _ = (K * R⁻¹) * _
  rw [plateau_gradient_scale_factor p C R s t hR]
  rfl

private theorem plateau_scaled_fields_continuousOn {n : ℕ} (p : {p : PParabolic.Exponent // p.val < 2})
    (C R s : ℝ) (hR : 0 < R) (K : Set (PParabolic.Space n × ℝ))
    (hK : ∀ z ∈ K, PParabolic.spatialLength z.1 < R) :
    let d := p.val.val / (p.val.val - 1)
    let β := p.val.val / (2 - p.val.val)
    let δ := 1 / (2 - p.val.val)
    let P := fun y : PParabolic.Space n => (1 - PParabolic.spatialLength y ^ d) ^ (-β)
    let H := fun y : PParabolic.Space n => PParabolic.HilbertVec.ofVec (fun i : Fin n => fderiv ℝ P y (Pi.single i 1))
    ContinuousOn (fun z : PParabolic.Space n × ℝ => C * (z.2 - s) ^ δ * R ^ (-β) * P (R⁻¹ • z.1)) K ∧
      ContinuousOn (fun z : PParabolic.Space n × ℝ => (C * (z.2 - s) ^ δ * R ^ (-β - 1)) • H (R⁻¹ • z.1)) K := by
  intro d β δ P H
  have hP : ContinuousOn P (PParabolic.euclideanBall 1) := (plateau_profile_contDiff p).continuousOn
  have hdf : ContinuousOn (fderiv ℝ P) (PParabolic.euclideanBall (n := n) 1) :=
    (plateau_profile_contDiff p).continuousOn_fderiv_of_isOpen (PParabolic.Analysis.isOpen_euclideanBall 1) le_rfl
  have hcoords : ContinuousOn (fun y : PParabolic.Space n => fun i : Fin n => fderiv ℝ P y (Pi.single i 1))
      (PParabolic.euclideanBall 1) := continuousOn_pi.mpr (fun i => hdf.clm_apply continuousOn_const)
  have hH : ContinuousOn H (PParabolic.euclideanBall 1) := (PParabolic.HilbertVec.ofVecL n).continuous.comp_continuousOn hcoords
  have hspace : Continuous (fun z : PParabolic.Space n × ℝ => R⁻¹ • z.1) := continuous_fst.const_smul R⁻¹
  have hmap : MapsTo (fun z : PParabolic.Space n × ℝ => R⁻¹ • z.1) K (PParabolic.euclideanBall 1) :=
    fun z hz => plateau_scaled_mem_ball R hR (hK z hz)
  have hδ : 0 < δ := one_div_pos.mpr (sub_pos.mpr p.property)
  have hamp : Continuous (fun z : PParabolic.Space n × ℝ => C * (z.2 - s) ^ δ) :=
    continuous_const.mul ((continuous_snd.sub continuous_const).rpow_const (fun _ => Or.inr hδ.le))
  exact ⟨(hamp.continuousOn.mul continuousOn_const).mul (hP.comp hspace.continuousOn hmap),
    (hamp.continuousOn.mul continuousOn_const).smul (hH.comp hspace.continuousOn hmap)⟩

private theorem plateau_compact_cylinder_memLp {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hcD : IsCompact (closure D))
    (a b : ℝ) (q : ℝ≥0∞) (f : PParabolic.Space n × ℝ → E)
    (hf : AEStronglyMeasurable f (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b))
    (hfc : ContinuousOn f (closure D ×ˢ Icc a b)) : MemLp f q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := by
  have : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr ((measure_mono subset_closure).trans_lt hcD.measure_lt_top).ne
  have : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := by
    dsimp [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure]
    infer_instance
  obtain ⟨M, hM⟩ := (hcD.prod isCompact_Icc).bddAbove_image hfc.norm
  apply MemLp.of_bound hf M
  have hmem : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b, z ∈ D ×ˢ Ioo a b := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
    exact ae_restrict_mem (hD.measurableSet.prod measurableSet_Ioo)
  filter_upwards [hmem] with z hz
  exact hM (mem_image_of_mem (fun z => ‖f z‖) ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩)

private theorem plateau_scaled_raw_energy {n : ℕ} (p : {p : PParabolic.Exponent // p.val < 2})
    (C R s S : ℝ) (hR : 0 < R) :
    let d := p.val.val / (p.val.val - 1)
    let β := p.val.val / (2 - p.val.val)
    let δ := 1 / (2 - p.val.val)
    let P := fun y : PParabolic.Space n => (1 - PParabolic.spatialLength y ^ d) ^ (-β)
    let H := fun y : PParabolic.Space n => PParabolic.HilbertVec.ofVec (fun i : Fin n => fderiv ℝ P y (Pi.single i 1))
    let B := fun z : PParabolic.Space n × ℝ => C * (z.2 - s) ^ δ * R ^ (-β) * P (R⁻¹ • z.1)
    let G := fun z : PParabolic.Space n × ℝ => (C * (z.2 - s) ^ δ * R ^ (-β - 1)) • H (R⁻¹ • z.1)
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val (PParabolic.euclideanBall R ×ˢ Ioo s S) B G := by
  intro d β δ P H B G
  have hm := plateau_scaled_fields_measurable (n := n) p C R s
  refine ⟨hm.1.aestronglyMeasurable, hm.2.aestronglyMeasurable, ?_⟩
  intro D hD hcD a b hab hQ
  have hDR : D ⊆ PParabolic.euclideanBall R := by
    intro x hx
    have hz : (x,a) ∈ closure D ×ˢ Icc a b := ⟨subset_closure hx, le_rfl, hab.le⟩
    exact (hQ hz).1
  have hfields := plateau_scaled_fields_continuousOn p C R s hR (closure D ×ˢ Icc a b)
    (fun z hz => (hQ hz).1)
  refine ⟨plateau_compact_cylinder_memLp D hD hcD a b p.val.q B hm.1.aestronglyMeasurable hfields.1,
    plateau_compact_cylinder_memLp D hD hcD a b p.val.q G hm.2.aestronglyMeasurable hfields.2, ?_⟩
  filter_upwards with t
  exact plateau_scaled_slice_weak_gradient_on p C R s t hR D hD hDR

private theorem plateau_joint_supported_product_continuous {n : ℕ} {U : Set (PParabolic.Space n × ℝ)}
    (hU : IsOpen U) (f g : PParabolic.Space n × ℝ → ℝ) (hf : ContinuousOn f U) (hg : Continuous g)
    (hgs : tsupport g ⊆ U) : Continuous (fun x => f x * g x) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ U
  · exact (hf.continuousAt (hU.mem_nhds hx)).mul hg.continuousAt
  · have hxs : x ∉ tsupport g := fun hs => hx (hgs hs)
    have hev : (fun y => f y * g y) =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hxs] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]
    exact continuousAt_const.congr_of_eventuallyEq hev

private theorem plateau_joint_local_ibp {n : ℕ} {U : Set (PParabolic.Space n × ℝ)}
    (hU : IsOpen U) (f : PParabolic.Space n × ℝ → ℝ) (hf : ContDiffOn ℝ 1 f U)
    (phi : PParabolic.Analysis.smoothTestSubmodule U) (v : PParabolic.Space n × ℝ) :
    Integrable (fun x => fderiv ℝ f x v * phi.val x) (volume.restrict U) ∧
      Integrable (fun x => f x * fderiv ℝ phi.val x v) (volume.restrict U) ∧
      (∫ x in U, f x * fderiv ℝ phi.val x v) =
        -(∫ x in U, fderiv ℝ f x v * phi.val x) := by
  have hdf : ContinuousOn (fun x => fderiv ℝ f x v) U :=
    (hf.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  have hdphi : Continuous (fun x => fderiv ℝ phi.val x v) :=
    (phi.property.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hsder : tsupport (fun x => fderiv ℝ phi.val x v) ⊆ U :=
    (tsupport_fderiv_apply_subset (f := phi.val) ℝ v).trans phi.property.2.2
  have h1 : Integrable (fun x => fderiv ℝ f x v * phi.val x) volume :=
    (plateau_joint_supported_product_continuous hU _ phi.val hdf phi.property.1.continuous
      phi.property.2.2).integrable_of_hasCompactSupport phi.property.2.1.mul_left
  have h2 : Integrable (fun x => f x * fderiv ℝ phi.val x v) volume :=
    (plateau_joint_supported_product_continuous hU f _ hf.continuousOn hdphi hsder).integrable_of_hasCompactSupport
      (phi.property.2.1.fderiv_apply (𝕜 := ℝ) v).mul_left
  have h3 : Integrable (fun x => f x * phi.val x) volume :=
    (plateau_joint_supported_product_continuous hU f phi.val hf.continuousOn phi.property.1.continuous
      phi.property.2.2).integrable_of_hasCompactSupport phi.property.2.1.mul_left
  have : (volume : Measure (PParabolic.Space n × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have heq := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2 h3
    (fun x hx => (hf.contDiffAt (hU.mem_nhds (phi.property.2.2 hx))).differentiableAt one_ne_zero)
    (fun x _ => phi.property.1.differentiable (by simp) x)
  refine ⟨h1.restrict, h2.restrict, ?_⟩
  have hz1 : ∀ x, x ∉ U → f x * fderiv ℝ phi.val x v = 0 := by
    intro x hx
    rw [fderiv_of_notMem_tsupport ℝ (fun hs => hx (phi.property.2.2 hs)), zero_apply, mul_zero]
  have hz2 : ∀ x, x ∉ U → fderiv ℝ f x v * phi.val x = 0 := by
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun hs => hx (phi.property.2.2 hs)), mul_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz1,
    setIntegral_eq_integral_of_forall_compl_eq_zero hz2]
  exact heq

private theorem plateau_test_gradient_inner {n : ℕ} (F : PParabolic.HilbertVec n)
    (phi : PParabolic.Space n × ℝ → ℝ) (z : PParabolic.Space n × ℝ) :
    inner ℝ F (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z) =
      ∑ i : Fin n, F i * fderiv ℝ phi z (PParabolic.FunctionSpaces.Internal.basisVec i, 0) := by
  rw [PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  apply Finset.sum_congr rfl
  intro i hi
  change fderiv ℝ phi z (PParabolic.FunctionSpaces.Internal.basisVec i, 0) * F i = F i * fderiv ℝ phi z (PParabolic.FunctionSpaces.Internal.basisVec i, 0)
  ring

private theorem plateau_joint_weak_integral_identity {n : ℕ} {U : Set (PParabolic.Space n × ℝ)}
    (hU : IsOpen U) (B : PParabolic.Space n × ℝ → ℝ) (F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hB : ContDiffOn ℝ 1 B U) (hF : ContDiffOn ℝ 1 F U) (phi : PParabolic.Analysis.smoothTestSubmodule U) :
    (∫ z in U, -B z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi.val z + inner ℝ (F z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi.val z)) =
      ∫ z in U, (fderiv ℝ B z (0,1) -
        ∑ i : Fin n, fderiv ℝ (fun y => (F y) i) z (PParabolic.FunctionSpaces.Internal.basisVec i,0)) * phi.val z := by
  have hT := plateau_joint_local_ibp hU B hB phi (0,1)
  have hS (i : Fin n) := plateau_joint_local_ibp hU (fun z => (F z) i)
    ((contDiffOn_piLp 2).mp hF i) phi (PParabolic.FunctionSpaces.Internal.basisVec i,0)
  have hsum1 : Integrable (fun z => ∑ i : Fin n, (F z) i * fderiv ℝ phi.val z (PParabolic.FunctionSpaces.Internal.basisVec i,0))
      (volume.restrict U) := integrable_finsetSum _ (fun i _ => (hS i).2.1)
  have hsum2 : Integrable (fun z => ∑ i : Fin n,
      fderiv ℝ (fun y => (F y) i) z (PParabolic.FunctionSpaces.Internal.basisVec i,0) * phi.val z) (volume.restrict U) :=
    integrable_finsetSum _ (fun i _ => (hS i).1)
  have hfun : (fun z => -B z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi.val z +
      inner ℝ (F z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi.val z)) =
      (fun z => -(B z * fderiv ℝ phi.val z (0,1)) +
        ∑ i : Fin n, (F z) i * fderiv ℝ phi.val z (PParabolic.FunctionSpaces.Internal.basisVec i,0)) := by
    funext z
    rw [plateau_test_gradient_inner, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative]
    ring
  have hadd := integral_add hT.2.1.neg hsum1
  simp only [Pi.neg_def] at hadd
  have hneg := integral_neg (μ := volume.restrict U) (fun z => B z * fderiv ℝ phi.val z (0,1))
  rw [hfun, hadd, hneg, integral_finsetSum _ (fun i _ => (hS i).2.1), hT.2.2, neg_neg]
  simp_rw [show ∀ i : Fin n,
    (∫ z in U, (F z) i * fderiv ℝ phi.val z (PParabolic.FunctionSpaces.Internal.basisVec i,0)) =
      -(∫ z in U, fderiv ℝ (fun y => (F y) i) z (PParabolic.FunctionSpaces.Internal.basisVec i,0) * phi.val z) from fun i => (hS i).2.2]
  have hsub := integral_sub hT.1 hsum2
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ (fun i _ => (hS i).1)]
  rw [← sub_eq_add_neg, ← hsub]
  apply integral_congr_ae
  filter_upwards with z
  rw [← Finset.sum_mul]
  ring

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.plateau_joint_barrier_contDiff {n : ℕ} (p : {p : PParabolic.Exponent // p.val < 2})
    (C R s S : ℝ) (hR : 0 < R) :
    let d := p.val.val / (p.val.val - 1)
    let β := p.val.val / (2 - p.val.val)
    let δ := 1 / (2 - p.val.val)
    let P := fun y : PParabolic.Space n => (1 - PParabolic.spatialLength y ^ d) ^ (-β)
    ContDiffOn ℝ 1 (fun z : PParabolic.Space n × ℝ => C * (z.2 - s) ^ δ * R ^ (-β) * P (R⁻¹ • z.1))
      (PParabolic.euclideanBall R ×ˢ Ioo s S) := by
  intro d β δ P
  let U := PParabolic.euclideanBall (n := n) R ×ˢ Ioo s S
  have hspace : ContDiff ℝ 1 (fun z : PParabolic.Space n × ℝ => R⁻¹ • z.1) := contDiff_fst.const_smul R⁻¹
  have hmap : MapsTo (fun z : PParabolic.Space n × ℝ => R⁻¹ • z.1) U (PParabolic.euclideanBall 1) :=
    fun z hz => Wiener.LocalEnergy.Singular.plateau_scaled_mem_ball R hR hz.1
  have hpcomp : ContDiffOn ℝ 1 (fun z : PParabolic.Space n × ℝ => P (R⁻¹ • z.1)) U :=
    (Wiener.LocalEnergy.Singular.plateau_profile_contDiff p).comp hspace.contDiffOn hmap
  have htbase : ContDiffOn ℝ 1 (fun z : PParabolic.Space n × ℝ => z.2 - s) U :=
    contDiff_snd.contDiffOn.sub contDiffOn_const
  have htpow : ContDiffOn ℝ 1 (fun z : PParabolic.Space n × ℝ => (z.2 - s) ^ δ) U :=
    htbase.rpow_const_of_ne (fun z hz => (sub_pos.mpr hz.2.1).ne')
  simpa only [Pi.mul_def] using
    (((contDiffOn_const (c := C)).mul htpow).mul (contDiffOn_const (c := R ^ (-β)))).mul hpcomp

private theorem plateau_joint_flux_contDiff {n : ℕ} (p : {p : PParabolic.Exponent // p.val < 2})
    (C R s S : ℝ) (hC : 0 < C) (hR : 0 < R) :
    let d := p.val.val / (p.val.val - 1)
    let β := p.val.val / (2 - p.val.val)
    let δ := 1 / (2 - p.val.val)
    let P := fun y : PParabolic.Space n => (1 - PParabolic.spatialLength y ^ d) ^ (-β)
    let H := fun y : PParabolic.Space n => PParabolic.HilbertVec.ofVec (fun i : Fin n => fderiv ℝ P y (Pi.single i 1))
    let G := fun z : PParabolic.Space n × ℝ => (C * (z.2 - s) ^ δ * R ^ (-β - 1)) • H (R⁻¹ • z.1)
    ContDiffOn ℝ 1 (fun z => PParabolic.Equation.pFlux p.val (G z)) (PParabolic.euclideanBall R ×ˢ Ioo s S) := by
  intro d β δ P H G
  let U := PParabolic.euclideanBall (n := n) R ×ˢ Ioo s S
  let A := fun z : PParabolic.Space n × ℝ => C * (z.2 - s) ^ δ * R ^ (-β - 1)
  let k := (β + 1) * (p.val.val - 1)
  let F := fun y : PParabolic.Space n => ((β * d) ^ (p.val.val - 1) * (1 - PParabolic.spatialLength y ^ d) ^ (-k)) • PParabolic.HilbertVec.ofVec y
  have hspace : ContDiff ℝ 1 (fun z : PParabolic.Space n × ℝ => R⁻¹ • z.1) := contDiff_fst.const_smul R⁻¹
  have hmap : MapsTo (fun z : PParabolic.Space n × ℝ => R⁻¹ • z.1) U (PParabolic.euclideanBall 1) :=
    fun z hz => plateau_scaled_mem_ball R hR hz.1
  have hF : ContDiffOn ℝ 1 (fun z : PParabolic.Space n × ℝ => F (R⁻¹ • z.1)) U :=
    (plateau_flux_contDiff p).comp hspace.contDiffOn hmap
  have htbase : ContDiffOn ℝ 1 (fun z : PParabolic.Space n × ℝ => z.2 - s) U :=
    contDiff_snd.contDiffOn.sub contDiffOn_const
  have htpow : ContDiffOn ℝ 1 (fun z : PParabolic.Space n × ℝ => (z.2 - s) ^ δ) U :=
    htbase.rpow_const_of_ne (fun z hz => (sub_pos.mpr hz.2.1).ne')
  have hA : ContDiffOn ℝ 1 A U := by
    simpa only [Pi.mul_def] using
      ((contDiffOn_const (c := C)).mul htpow).mul (contDiffOn_const (c := R ^ (-β - 1)))
  have hApos : ∀ z ∈ U, 0 < A z := fun z hz =>
    mul_pos (mul_pos hC (Real.rpow_pos_of_pos (sub_pos.mpr hz.2.1) _)) (Real.rpow_pos_of_pos hR _)
  have hApow : ContDiffOn ℝ 1 (fun z => (A z) ^ (p.val.val - 1)) U :=
    hA.rpow_const_of_ne (fun z hz => (hApos z hz).ne')
  have hprod := hApow.smul hF
  apply hprod.congr
  intro z hz
  exact plateau_scaled_gradient_flux p C R s z.2 hC hR hz.2.1 hz.1

private theorem plateau_joint_time_fderiv {n : ℕ} {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    (f : PParabolic.Space n × ℝ → ℝ) (hf : ContDiffOn ℝ 1 f U) {z : PParabolic.Space n × ℝ} (hz : z ∈ U) :
    fderiv ℝ f z (0,1) = deriv (fun t => f (z.1,t)) z.2 := by
  have hfd := (hf.contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero
  have hi : HasDerivAt (fun t : ℝ => (z.1,t)) (0,1) z.2 :=
    (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
  have hh := hfd.hasFDerivAt.comp_hasDerivAt z.2 hi
  exact hh.deriv.symm

private theorem plateau_joint_spatial_fderiv {n : ℕ} {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    (f : PParabolic.Space n × ℝ → ℝ) (hf : ContDiffOn ℝ 1 f U) {z : PParabolic.Space n × ℝ}
    (hz : z ∈ U) (v : PParabolic.Space n) :
    fderiv ℝ f z (v,0) = fderiv ℝ (fun x => f (x,z.2)) z.1 v := by
  have hfd := (hf.contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero
  have hi : HasFDerivAt (fun x : PParabolic.Space n => (x,z.2))
      ((ContinuousLinearMap.id ℝ (PParabolic.Space n)).prod 0) z.1 :=
    (hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1)
  have hh := hfd.hasFDerivAt.comp z.1 hi
  simp only [Function.comp_def] at hh
  rw [hh.fderiv]
  rfl

private theorem plateau_scaled_tested_supersolution {n : ℕ} (p : {p : PParabolic.Exponent // p.val < 2})
    (C R s S : ℝ) (hC : 0 < C) (hR : 0 < R) :
    let d := p.val.val / (p.val.val - 1)
    let β := p.val.val / (2 - p.val.val)
    let δ := 1 / (2 - p.val.val)
    let k := (β + 1) * (p.val.val - 1)
    let P := fun y : PParabolic.Space n => (1 - PParabolic.spatialLength y ^ d) ^ (-β)
    let H := fun y : PParabolic.Space n => PParabolic.HilbertVec.ofVec (fun i : Fin n => fderiv ℝ P y (Pi.single i 1))
    let B := fun z : PParabolic.Space n × ℝ => C * (z.2 - s) ^ δ * R ^ (-β) * P (R⁻¹ • z.1)
    let G := fun z : PParabolic.Space n × ℝ => (C * (z.2 - s) ^ δ * R ^ (-β - 1)) • H (R⁻¹ • z.1)
    (β * d) ^ (p.val.val - 1) * ((n : ℝ) + k * d + 1) ≤ C ^ (2 - p.val.val) / (2 - p.val.val) →
      ∀ phi : PParabolic.Analysis.smoothTestSubmodule (PParabolic.euclideanBall R ×ˢ Ioo s S), (∀ z, 0 ≤ phi.val z) →
        0 ≤ ∫ z in PParabolic.euclideanBall R ×ˢ Ioo s S, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p.val B G phi.val z := by
  intro d β δ k P H B G hc phi hphi
  let U := PParabolic.euclideanBall (n := n) R ×ˢ Ioo s S
  have hU : IsOpen U := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
  have hB : ContDiffOn ℝ 1 B U := PParabolic.Regularity.Internal.LocalEnergy.Singular.plateau_joint_barrier_contDiff p C R s S hR
  have hF : ContDiffOn ℝ 1 (fun z => PParabolic.Equation.pFlux p.val (G z)) U :=
    plateau_joint_flux_contDiff p C R s S hC hR
  have hres (z : PParabolic.Space n × ℝ) (hz : z ∈ U) :
      0 ≤ fderiv ℝ B z (0,1) -
        ∑ i : Fin n, fderiv ℝ (fun y => (PParabolic.Equation.pFlux p.val (G y)) i) z (PParabolic.FunctionSpaces.Internal.basisVec i,0) := by
    rw [plateau_joint_time_fderiv hU B hB hz]
    have hsp (i : Fin n) :
        fderiv ℝ (fun y => (PParabolic.Equation.pFlux p.val (G y)) i) z (PParabolic.FunctionSpaces.Internal.basisVec i,0) =
          fderiv ℝ (fun y => (PParabolic.Equation.pFlux p.val (G (y,z.2))) i) z.1 (Pi.single i 1) := by
      calc
        _ = fderiv ℝ (fun y => (PParabolic.Equation.pFlux p.val (G (y,z.2))) i) z.1 (PParabolic.FunctionSpaces.Internal.basisVec i) :=
          plateau_joint_spatial_fderiv hU _ ((contDiffOn_piLp 2).mp hF i) hz (PParabolic.FunctionSpaces.Internal.basisVec i)
        _ = _ := by rw [show PParabolic.FunctionSpaces.Internal.basisVec i = Pi.single i 1 by ext j; simp [PParabolic.FunctionSpaces.Internal.basisVec, Pi.single_apply]]
    simp_rw [hsp]
    have htime := plateau_time_derivative p C R s z.2 (P (R⁻¹ • z.1)) hz.2.1
    have hdiv := plateau_scaled_spatial_divergence p C R s z.2 hC hR hz.2.1 hz.1
    rw [htime.deriv, hdiv]
    exact plateau_scaled_residual_nonneg p C R s z.2 hC hR hz.2.1 hz.1 hc
  have hid := plateau_joint_weak_integral_identity hU B (fun z => PParabolic.Equation.pFlux p.val (G z)) hB hF phi
  change 0 ≤ ∫ z in U, -B z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi.val z +
    inner ℝ (PParabolic.Equation.pFlux p.val (G z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi.val z)
  rw [hid]
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem hU.measurableSet] with z hz
  exact mul_nonneg (hres z hz) (hphi z)
/-- Includes the origin in the C1 flux calculation, excluding an origin atom. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.exists_singular_plateau_barrier {n : ℕ} (hn : 1 ≤ n)
    (p : {p : PParabolic.Exponent // p.val < 2}) :
    let d := p.val.val/(p.val.val-1)
    let β := p.val.val/(2-p.val.val)
    let δ := 1/(2-p.val.val)
    let k := (β+1)*(p.val.val-1)
    k+1 = β ∧ δ-1 = (p.val.val-1)*δ ∧ β = (p.val.val-1)*β+p.val.val ∧
    ∃ Cphi : ℝ, 0 < Cphi ∧ ∃ (P : PParabolic.Space n → ℝ) (H F : PParabolic.Space n → PParabolic.HilbertVec n),
      (∀ x (hx : PParabolic.spatialLength x < 1), P x = PParabolic.Regularity.Internal.LocalEnergy.Singular.singularPlateauShape p ⟨x,hx⟩) ∧
      (∀ x ∈ PParabolic.euclideanBall (n := n) 1, ∀ i : Fin n,
        (H x) i = fderiv ℝ P x (Pi.single i 1)) ∧
      ContDiffOn ℝ 1 P (PParabolic.euclideanBall 1) ∧
      (∀ x ∈ PParabolic.euclideanBall 1, F x = PParabolic.Equation.pFlux p.val (H x)) ∧
      (∀ x ∈ PParabolic.euclideanBall 1, F x =
        ((β*d)^(p.val.val-1)*(1-(PParabolic.spatialLength x)^d)^(-k)) • PParabolic.HilbertVec.ofVec x) ∧
      ContDiffOn ℝ 1 F (PParabolic.euclideanBall 1) ∧
      (∀ x ∈ PParabolic.euclideanBall 1,
        (∑ i : Fin n, fderiv ℝ (fun y => (F y) i) x (Pi.single i 1)) =
          (β*d)^(p.val.val-1)*P x*((n : ℝ)*(1-(PParabolic.spatialLength x)^d)+k*d*(PParabolic.spatialLength x)^d) ∧
        (β*d)^(p.val.val-1)*P x*((n : ℝ)*(1-(PParabolic.spatialLength x)^d)+k*d*(PParabolic.spatialLength x)^d) ≤ Cphi*P x) ∧
      (∀ (C R : {r : ℝ // 0 < r}) (s S : ℝ), s < S →
        Cphi ≤ C.val^(2-p.val.val)/(2-p.val.val) →
        ∃ (B : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
          (∀ y (hy : PParabolic.spatialLength y.1 < R.val ∧ s < y.2),
            B y = PParabolic.Regularity.Internal.LocalEnergy.Singular.singularPlateauBarrier p C R s ⟨y,hy⟩) ∧
          (∀ x t, PParabolic.spatialLength x < R.val → t ∈ Ioo s S →
            HasDerivAt (fun u => B (x,u))
              (C.val*δ*(t-s)^(δ-1)*R.val^(-β)*P (R.val⁻¹ • x)) t ∧
            (∑ i : Fin n, fderiv ℝ (fun y => (PParabolic.Equation.pFlux p.val (G (y,t))) i) x (Pi.single i 1)) =
              C.val^(p.val.val-1)*(t-s)^((p.val.val-1)*δ)*R.val^(-(p.val.val-1)*β-p.val.val)*
                (∑ i : Fin n, fderiv ℝ (fun y => (F y) i) (R.val⁻¹ • x) (Pi.single i 1)) ∧
            0 ≤ deriv (fun u => B (x,u)) t -
              (∑ i : Fin n, fderiv ℝ (fun y => (PParabolic.Equation.pFlux p.val (G (y,t))) i) x (Pi.single i 1))) ∧
          PParabolic.IsWeakSupersolutionWith p.val (PParabolic.euclideanBall R.val ×ˢ Ioo s S) B G ∧
          (∀ x ∈ PParabolic.euclideanBall (n := n) R.val,
            Tendsto (fun t => B (x,t)) (𝓝[>] s) (𝓝 0)) ∧
          ∀ t ∈ Ioo s S,
            Tendsto (fun r : ℝ => C.val*(t-s)^δ*R.val^(-β)*(1-(r/R.val)^d)^(-β))
              (𝓝[<] R.val) atTop) := by
  have hid := Wiener.LocalEnergy.Singular.plateau_exponent_identities p
  dsimp only at hid ⊢
  refine ⟨hid.1, hid.2.1, hid.2.2, ?_⟩
  let d := p.val.val / (p.val.val - 1)
  let β := p.val.val / (2 - p.val.val)
  let k := (β + 1) * (p.val.val - 1)
  let Cphi := (β * d) ^ (p.val.val - 1) * ((n : ℝ) + k * d + 1)
  have hd : 0 < d := div_pos (lt_trans zero_lt_one p.val.one_lt) (sub_pos.mpr p.val.one_lt)
  have hβ : 0 < β := div_pos (lt_trans zero_lt_one p.val.one_lt) (sub_pos.mpr p.property)
  have hk : 0 < k := mul_pos (by linarith) (sub_pos.mpr p.val.one_lt)
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hCphi : 0 < Cphi := mul_pos (Real.rpow_pos_of_pos (mul_pos hβ hd) _)
    (by positivity)
  let P := fun x : PParabolic.Space n => (1 - PParabolic.spatialLength x ^ d) ^ (-β)
  let H := fun x : PParabolic.Space n => PParabolic.HilbertVec.ofVec (fun i : Fin n => fderiv ℝ P x (Pi.single i 1))
  let F := fun x : PParabolic.Space n => ((β * d) ^ (p.val.val - 1) *
    (1 - PParabolic.spatialLength x ^ d) ^ (-k)) • PParabolic.HilbertVec.ofVec x
  refine ⟨Cphi, hCphi, P, H, F, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rfl
  · intro x hx i
    rfl
  · exact Wiener.LocalEnergy.Singular.plateau_profile_contDiff p
  · intro x hx
    exact (Wiener.LocalEnergy.Singular.plateau_actual_gradient_flux p hx).symm
  · intro x hx
    rfl
  · exact Wiener.LocalEnergy.Singular.plateau_flux_contDiff p
  · intro x hx
    exact ⟨Wiener.LocalEnergy.Singular.plateau_flux_divergence p hx, Wiener.LocalEnergy.Singular.plateau_structural_bound p hx⟩
  · intro C R s S hs hc
    let δ := 1 / (2 - p.val.val)
    let B := fun z : PParabolic.Space n × ℝ => C.val * (z.2 - s) ^ δ * R.val ^ (-β) * P (R.val⁻¹ • z.1)
    let G := fun z : PParabolic.Space n × ℝ =>
      (C.val * (z.2 - s) ^ δ * R.val ^ (-β - 1)) • H (R.val⁻¹ • z.1)
    refine ⟨B, G, ?_, ?_, ?_, ?_, ?_⟩
    · intro y hy
      change C.val * (y.2 - s) ^ δ * R.val ^ (-β) *
        (1 - PParabolic.spatialLength (R.val⁻¹ • y.1) ^ d) ^ (-β) = _
      rw [PParabolic.Regularity.Internal.LocalEnergy.Singular.plateau_scaled_length R.val R.property]
      rfl
    · intro x t hx ht
      have htime := Wiener.LocalEnergy.Singular.plateau_time_derivative p C.val R.val s t (P (R.val⁻¹ • x)) ht.1
      have hdiv := Wiener.LocalEnergy.Singular.plateau_scaled_spatial_divergence p C.val R.val s t C.property R.property ht.1 hx
      refine ⟨htime, hdiv, ?_⟩
      rw [htime.deriv, hdiv]
      exact Wiener.LocalEnergy.Singular.plateau_scaled_residual_nonneg p C.val R.val s t C.property R.property ht.1 hx hc
    · refine ⟨?_, ?_⟩
      · exact Wiener.LocalEnergy.Singular.plateau_scaled_raw_energy p C.val R.val s S R.property
      · exact Wiener.LocalEnergy.Singular.plateau_scaled_tested_supersolution p C.val R.val s S C.property R.property hc
    · intro x hx
      exact Wiener.LocalEnergy.Singular.plateau_initial_limit p C.val R.val s (P (R.val⁻¹ • x))
    · intro t ht
      exact PParabolic.Regularity.Internal.LocalEnergy.Singular.plateau_lateral_blowup p C.val R.val s t C.property R.property ht.1
end Wiener.LocalEnergy.Singular
