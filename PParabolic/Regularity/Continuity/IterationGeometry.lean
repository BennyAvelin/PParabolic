/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.Geometry.EuclideanBall
public import PParabolic.Regularity.Continuity.ReciprocalSquareEstimate
import PParabolic.Regularity.Continuity.IntrinsicOscillationContraction
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Regularity
end Wiener.Resolutivity.Regularity

/-! Geometric iteration estimates for the full-range intrinsic oscillation bound. -/
public section
noncomputable section

namespace Wiener.Resolutivity.Regularity

open Set MeasureTheory
open scoped ENNReal NNReal Topology

private theorem spatialLength_sq {n : ℕ} (x : PParabolic.Space n) :
    PParabolic.spatialLength x ^ 2 = ∑ i, x i ^ 2 := by
  unfold PParabolic.spatialLength
  rw [Real.sq_sqrt]
  positivity

private theorem abs_coord_le_spatialLength {n : ℕ} (x : PParabolic.Space n) (i : Fin n) :
    |x i| ≤ PParabolic.spatialLength x := by
  have hsum : (x i) ^ 2 ≤ ∑ j, (x j) ^ 2 := by
    exact Finset.single_le_sum (fun j hj => sq_nonneg (x j)) (Finset.mem_univ i)
  rw [← spatialLength_sq] at hsum
  have hL : 0 ≤ PParabolic.spatialLength x := by unfold PParabolic.spatialLength; positivity
  nlinarith [sq_abs (x i)]

private theorem cube_in_euclideanBall_closure {n : ℕ} (hn : 1 ≤ n)
    (R c : ℝ) (hR : 0 < R) (hc : c = 1 / (2 * Real.sqrt (n : ℝ)))
    (y : PParabolic.Space n) :
    closure (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16 * (c * R)) y) ⊆
      closure {x : PParabolic.Space n | PParabolic.spatialLength (x - y) < 8 * R} := by
  apply closure_mono
  intro x hx
  change (∀ i, |x i - y i| < 16 * (c * R)) at hx
  change PParabolic.spatialLength (x - y) < 8 * R
  have hA : 0 < 16 * (c * R) := by
    rw [hc]
    positivity
  have hcoords : ∀ i : Fin n, (x i - y i) ^ 2 < (16 * (c * R)) ^ 2 := by
    intro i
    have habs := hx i
    have hdiff : 0 < 16 * (c * R) - |x i - y i| := sub_pos.mpr habs
    have hsum : 0 < 16 * (c * R) + |x i - y i| := by positivity
    have hprod := mul_pos hdiff hsum
    nlinarith [hprod, sq_abs (x i - y i)]
  have hsqrt : Real.sqrt (n : ℝ) ^ 2 = n := by
    rw [Real.sq_sqrt]
    positivity
  have hscale : (n : ℝ) * (16 * (c * R)) ^ 2 = (8 * R) ^ 2 := by
    rw [hc]
    field_simp
    nlinarith [hsqrt]
  have hsum : (∑ i : Fin n, (x i - y i) ^ 2) <
      ∑ i : Fin n, (16 * (c * R)) ^ 2 := by
    apply Finset.sum_lt_sum
    · intro i hi
      exact le_of_lt (hcoords i)
    · let i : Fin n := ⟨0, by omega⟩
      exact ⟨i, Finset.mem_univ i, hcoords i⟩
  have hsum' : (∑ i : Fin n, (x i - y i) ^ 2) <
      (n : ℝ) * (16 * (c * R)) ^ 2 := by
    simpa using hsum
  have hLsq : PParabolic.spatialLength (x - y) ^ 2 =
      ∑ i : Fin n, (x i - y i) ^ 2 := by
    simpa only [Pi.sub_apply] using spatialLength_sq (x - y)
  have hroot : 0 ≤ PParabolic.spatialLength (x - y) := by
    unfold PParabolic.spatialLength
    positivity
  nlinarith [hsum', hscale, hLsq]

private theorem euclideanBall_in_cube {n : ℕ} (R c sigma : ℝ)
    (hR : 0 < R) (hsigma : sigma < c / 4)
    (y : PParabolic.Space n) :
    {x : PParabolic.Space n | PParabolic.spatialLength (x - y) < 8 * sigma * R} ⊆
      PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (2 * (c * R)) y := by
  intro x hx
  change ∀ i, |x i - y i| < 2 * (c * R)
  intro i
  have hcoord := abs_coord_le_spatialLength (x - y) i
  have hscale : 8 * sigma * R < 2 * (c * R) := by
    have hs : 8 * sigma < 2 * c := by linarith
    nlinarith
  calc
    |x i - y i| ≤ PParabolic.spatialLength (x - y) := by
      simpa only [Pi.sub_apply] using hcoord
    _ < 8 * sigma * R := hx
    _ < 2 * (c * R) := hscale

private theorem nat_pow_le_one_of_unit {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ∀ j : ℕ, a ^ j ≤ 1 := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
      rw [pow_succ]
      have hpow : 0 ≤ a ^ j := pow_nonneg ha0 j
      nlinarith [mul_le_mul_of_nonneg_left ha1 hpow]

private theorem exists_small_iteration_scale {n : ℕ} (hn : 1 ≤ n)
    (p theta beta : ℝ) (hp : 1 < p) (hbeta0 : 0 < beta) (hbeta1 : beta < 1)
    (htheta0 : 0 < theta) (htheta1 : theta < 1) :
    ∃ sigma rho q : ℝ,
      0 < sigma ∧ sigma < 1 / (2 * Real.sqrt (n : ℝ)) / 4 ∧ 8 * sigma < 1 ∧
      rho = theta ^ (2 - p) * sigma ^ p ∧ rho < min beta (1 / 2) ∧
      q = p + (2 - p) * Real.log theta / Real.log sigma ∧ 1 < q := by
  let c : ℝ := 1 / (2 * Real.sqrt (n : ℝ))
  let a : ℝ := theta ^ (2 - p)
  let m : ℝ := min beta (1 / 2)
  let qb : ℝ := max 0 ((p - 2) * (-Real.log theta) / (p - 1))
  let T : ℝ := 1 + |Real.log (c / 4)| + |Real.log (1 / 8)| +
    |Real.log (m / a)| / p + qb
  have hc : 0 < c := by dsimp [c]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hm : 0 < m := by dsimp [m]; positivity
  have hden : 0 < p - 1 := by linarith
  have hthetaLog : Real.log theta < 0 := Real.log_neg htheta0 htheta1
  have hpdiv : 0 ≤ |Real.log (m / a)| / p := by positivity
  have hqb : 0 ≤ qb := by dsimp [qb]; positivity
  have hTpos : 0 < T := by dsimp [T]; positivity
  obtain ⟨N, hTN⟩ := exists_nat_gt T
  have hN : T < (N : ℝ) := hTN
  have hNpos : 0 < (N : ℝ) := lt_trans hTpos hN
  have hNc : -Real.log (c / 4) < (N : ℝ) := by
    have habs : -Real.log (c / 4) ≤ |Real.log (c / 4)| := neg_le_abs _
    dsimp [T] at hN
    nlinarith [abs_nonneg (Real.log (1 / 8)), hpdiv, hqb]
  have hN8 : -Real.log (1 / 8) < (N : ℝ) := by
    have habs : -Real.log (1 / 8) ≤ |Real.log (1 / 8)| := neg_le_abs _
    dsimp [T] at hN
    nlinarith [abs_nonneg (Real.log (c / 4)), hpdiv, hqb]
  have hNm : -Real.log (m / a) / p < (N : ℝ) := by
    have hp0 : 0 < p := by linarith
    have habs : -Real.log (m / a) ≤ |Real.log (m / a)| := neg_le_abs _
    have hdiv : -Real.log (m / a) / p ≤ |Real.log (m / a)| / p :=
      div_le_div_of_nonneg_right habs hp0.le
    dsimp [T] at hN
    nlinarith [abs_nonneg (Real.log (c / 4)), abs_nonneg (Real.log (1 / 8)), hdiv]
  have hNq : ((p - 2) * (-Real.log theta) / (p - 1)) < (N : ℝ) := by
    have hqb' : (p - 2) * (-Real.log theta) / (p - 1) ≤ qb := le_max_right _ _
    dsimp [T] at hN
    nlinarith [abs_nonneg (Real.log (c / 4)), abs_nonneg (Real.log (1 / 8)), hpdiv]
  let sigma : ℝ := Real.exp (-(N : ℝ))
  have hsigma : 0 < sigma := by dsimp [sigma]; positivity
  have hlogsigma : Real.log sigma = -(N : ℝ) := by simp [sigma]
  have hsigmac : sigma < c / 4 := by
    have hlog : -(N : ℝ) < Real.log (c / 4) := by linarith
    calc
      sigma = Real.exp (-(N : ℝ)) := rfl
      _ < Real.exp (Real.log (c / 4)) := Real.exp_lt_exp.mpr hlog
      _ = c / 4 := Real.exp_log (by positivity)
  have hsig8 : sigma < 1 / 8 := by
    have hlog : -(N : ℝ) < Real.log (1 / 8) := by linarith
    calc
      sigma = Real.exp (-(N : ℝ)) := rfl
      _ < Real.exp (Real.log (1 / 8)) := Real.exp_lt_exp.mpr hlog
      _ = 1 / 8 := Real.exp_log (by norm_num)
  have hsigmap : sigma ^ p = Real.exp (-(N : ℝ) * p) := by
    rw [Real.rpow_def_of_pos hsigma, hlogsigma]
  have hlogbound : -(N : ℝ) * p < Real.log (m / a) := by
    have hp0 : 0 < p := by linarith
    have := hNm
    rw [div_lt_iff₀ hp0] at this
    linarith
  have hexpbound : Real.exp (-(N : ℝ) * p) < m / a := by
    rw [← Real.exp_log (div_pos hm ha)]
    exact Real.exp_lt_exp.mpr hlogbound
  have hrho : theta ^ (2-p) * sigma ^ p < m := by
    rw [hsigmap]
    have hmul := mul_lt_mul_of_pos_left hexpbound ha
    calc
      theta ^ (2-p) * Real.exp (-(N : ℝ) * p) <
          theta ^ (2-p) * (m / a) := by simpa [a] using hmul
      _ = m := by dsimp [a]; field_simp
  have hq : 1 < p + (2-p) * Real.log theta / Real.log sigma := by
    by_cases hp2 : p ≤ 2
    · have hnum : (2-p) * Real.log theta ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) hthetaLog.le
      have hquot : 0 ≤ (2-p) * Real.log theta / Real.log sigma := by
        rw [hlogsigma]
        have hrewrite : (2-p) * Real.log theta / (-(N : ℝ)) =
            (-((2-p) * Real.log theta)) / (N : ℝ) := by ring
        rw [hrewrite]
        exact div_nonneg (by linarith) hNpos.le
      nlinarith
    · have hp2' : 2 < p := lt_of_not_ge hp2
      have hNbound : (p - 2) * (-Real.log theta) / (p - 1) < (N : ℝ) := hNq
      have hfrac : (p - 2) * (-Real.log theta) / (N : ℝ) < p - 1 := by
        apply (div_lt_iff₀ hNpos).2
        rw [div_lt_iff₀ hden] at hNbound
        nlinarith
      have hqrewrite : p + (2-p) * Real.log theta / Real.log sigma =
          p - (p - 2) * (-Real.log theta) / (N : ℝ) := by
        rw [hlogsigma]
        field_simp
        ring
      rw [hqrewrite]
      linarith
  refine ⟨sigma, theta ^ (2-p) * sigma ^ p,
    p + (2-p) * Real.log theta / Real.log sigma,
    hsigma, ?_, ?_, rfl, hrho, rfl, hq⟩
  · simpa [c] using hsigmac
  · nlinarith [hsig8]

/-- The geometric rescaling for the full-range contraction. Its constants are
fixed once and used for both contraction branches. -/
private theorem dr9_root_contract {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent) :
    ∃ K_D beta theta : ℝ,
        0 < K_D ∧ 0 < beta ∧ beta < 1 ∧ 0 < theta ∧ theta < 1 ∧
        (∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
          ∀ (u : PParabolic.Space n × ℝ → ℝ), PParabolic.IsWeakSolution p U u →
          ∀ (y : PParabolic.Space n) (e m r omega : ℝ), 0 < r → 0 < omega →
            let H : ℝ := K_D * omega ^ (2-p.val) * r ^ p.val
            (closure (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*r) y) ×ˢ Icc (e-H) e ⊆ U) →
            ((∀ᵐ z ∂volume.restrict
                (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*r) y ×ˢ Ioo (e-H) e),
                m ≤ u z ∧ u z ≤ m+omega) →
              ∃ a b : ℝ, b-a=theta*omega ∧
                ∀ᵐ z ∂volume.restrict
                  (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (2*r) y ×ˢ Ioo (e-beta*H) e),
                  a ≤ u z ∧ u z ≤ b) ∧
            ((∀ᵐ z ∂volume.restrict
                (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*r) y ×ˢ Ioo (e-H) e), u z = m) →
              ∀ᵐ z ∂volume.restrict
                (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (2*r) y ×ˢ Ioo (e-beta*H) e), u z = m)) := by
  rcases PParabolic.Regularity.Internal.Resolutivity.Regularity.dr9_intrinsic_oscillation_contraction (hn := hn) (p := p) with
    ⟨K_D, beta, theta, hKD, hbeta0, hbeta1, htheta0, htheta1, hcontract⟩
  rcases hcontract with ⟨hcontractBound, hcontractZero⟩
  refine ⟨K_D, beta, theta, hKD, hbeta0, hbeta1, htheta0, htheta1, ?_⟩
  intro U hU u hu y e m r omega hr homega
  dsimp only
  intro hcover
  constructor
  · exact hcontractBound U hU u hu y e m r omega hr homega hcover
  · intro hzero
    have hH : 0 < K_D * omega ^ (2-p.val) * r ^ p.val := by positivity
    have hbounds : ∀ᵐ z ∂volume.restrict
        (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*r) y ×ˢ Ioo (e-K_D*omega^(2-p.val)*r^p.val) e),
        m ≤ u z ∧ u z ≤ m := by
      filter_upwards [hzero] with z hz
      rw [hz]
      exact ⟨le_rfl, le_rfl⟩
    exact hcontractZero u y e m r (K_D * omega ^ (2-p.val) * r ^ p.val)
      hr hH hbounds

theorem _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.dr_iteration_geometry {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent) :
    ∃ K_D beta theta c sigma rho q K : ℝ,
      0 < K_D ∧ 0 < beta ∧ beta < 1 ∧ 0 < theta ∧ theta < 1 ∧
      c = 1 / (2 * Real.sqrt (n : ℝ)) ∧ 0 < c ∧
      0 < sigma ∧ sigma < c / 4 ∧ 8 * sigma < 1 ∧
      rho = theta ^ (2-p.val) * sigma ^ p.val ∧
      rho < min beta (1 / 2) ∧
      q = p.val + (2-p.val) * Real.log theta / Real.log sigma ∧ 1 < q ∧
      K = K_D * c ^ p.val ∧
      (∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
        ∀ (u : PParabolic.Space n × ℝ → ℝ), PParabolic.IsWeakSolution p U u →
        ∀ (y : PParabolic.Space n) (e m r omega : ℝ), 0 < r → 0 < omega →
          let H : ℝ := K_D * omega ^ (2-p.val) * r ^ p.val
          (closure (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*r) y) ×ˢ Icc (e-H) e ⊆ U) →
          ((∀ᵐ z ∂volume.restrict
              (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*r) y ×ˢ Ioo (e-H) e),
              m ≤ u z ∧ u z ≤ m+omega) →
            ∃ a b : ℝ, b-a=theta*omega ∧
              ∀ᵐ z ∂volume.restrict
                (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (2*r) y ×ˢ Ioo (e-beta*H) e),
                a ≤ u z ∧ u z ≤ b) ∧
          ((∀ᵐ z ∂volume.restrict
              (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*r) y ×ˢ Ioo (e-H) e), u z = m) →
            ∀ᵐ z ∂volume.restrict
              (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (2*r) y ×ˢ Ioo (e-beta*H) e), u z = m)) ∧
      (∀ (omega R : ℝ), 0 < omega → 0 < R →
        K * omega ^ (2-p.val) * R ^ p.val =
          K_D * omega ^ (2-p.val) * (c*R) ^ p.val) ∧
      (∀ (R : ℝ) (y : PParabolic.Space n), 0 < R →
        closure (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16 * (c * R)) y) ⊆
          closure {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 8*R}) ∧
      (∀ (R : ℝ) (y : PParabolic.Space n), 0 < R →
        {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 8*sigma*R} ⊆
          PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (2*(c*R)) y) ∧
      (∀ (R0 omega0 : ℝ), 0 < R0 → 0 < omega0 →
        ∀ (y : PParabolic.Space n) (e : ℝ),
          let Rj : ℕ → ℝ := fun j => sigma ^ j * R0
          let omegaj : ℕ → ℝ := fun j => theta ^ j * omega0
          let rj : ℕ → ℝ := fun j => c * Rj j
          let Hj : ℕ → ℝ := fun j =>
            K * (omegaj j) ^ (2-p.val) * (Rj j) ^ p.val
          (∀ j : ℕ,
            Hj j = K_D * (omegaj j) ^ (2-p.val) * (rj j) ^ p.val ∧
            Hj j = Hj 0 * rho ^ j ∧
            Hj j = Hj 0 * (Rj j / R0) ^ q) ∧
          (∀ j : ℕ,
            closure (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16 * (rj j)) y) ×ˢ Icc (e-Hj j) e ⊆
              closure {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 8*R0} ×ˢ
                Icc (e-Hj 0) e) ∧
          (∀ (U : Set (PParabolic.Space n × ℝ)),
            (closure {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 8*R0} ×ˢ
              Icc (e-Hj 0) e ⊆ U) →
            ∀ j : ℕ,
              closure (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16 * (rj j)) y) ×ˢ Icc (e-Hj j) e ⊆ U) ∧
          (∀ j : ℕ,
            PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16 * (rj (j+1))) y ×ˢ Ioo (e-Hj (j+1)) e ⊆
              PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (2 * (rj j)) y ×ˢ Ioo (e-beta*Hj j) e)) := by
  rcases Wiener.Resolutivity.Regularity.dr9_root_contract hn p with ⟨K_D, beta, theta, hKD, hbeta0,
    hbeta1, htheta0, htheta1, hDR9Body⟩
  rcases Wiener.Resolutivity.Regularity.exists_small_iteration_scale hn p.val theta beta p.one_lt
      hbeta0 hbeta1 htheta0 htheta1 with
    ⟨sigma, rho, q, hsigma, hsigmac, hsigma8, hrho, hrhomin, hq, hqpos⟩
  subst rho
  subst q
  let c : ℝ := 1 / (2 * Real.sqrt (n : ℝ))
  let K : ℝ := K_D * c ^ p.val
  have hc : c = 1 / (2 * Real.sqrt (n : ℝ)) := rfl
  have hcpos : 0 < c := by dsimp [c]; positivity
  have hrhoPos : 0 < theta ^ (2-p.val) * sigma ^ p.val := by positivity
  have hrhoLt : theta ^ (2-p.val) * sigma ^ p.val < 1 := by
    calc
      theta ^ (2-p.val) * sigma ^ p.val < min beta (1/2) := hrhomin
      _ ≤ 1/2 := min_le_right beta (1/2)
      _ < 1 := by norm_num
  refine ⟨K_D, beta, theta, c, sigma,
    theta ^ (2-p.val) * sigma ^ p.val,
    p.val + (2-p.val) * Real.log theta / Real.log sigma, K,
    hKD, hbeta0, hbeta1, htheta0, htheta1, hc, hcpos,
    hsigma, ?_, ?_, rfl, hrhomin, rfl, hqpos, rfl, hDR9Body,
    ?_, ?_, ?_, ?_⟩
  · simpa [c] using hsigmac
  · nlinarith [hsigma8]
  · intro omega R _homega hR
    rw [Real.mul_rpow (le_of_lt hcpos) (le_of_lt hR)]
    dsimp [K]
    ring
  · intro R y hR
    exact Wiener.Resolutivity.Regularity.cube_in_euclideanBall_closure hn R c hR hc y
  · intro R y hR
    exact Wiener.Resolutivity.Regularity.euclideanBall_in_cube R c sigma hR hsigmac y
  · intro R0 omega0 hR0 homega0 y e
    dsimp only
    let Rj : ℕ → ℝ := fun j => sigma ^ j * R0
    let omegaj : ℕ → ℝ := fun j => theta ^ j * omega0
    let rj : ℕ → ℝ := fun j => c * Rj j
    let Hj : ℕ → ℝ := fun j =>
      K * (omegaj j) ^ (2-p.val) * (Rj j) ^ p.val
    have hRjpos (j : ℕ) : 0 < Rj j := by
      dsimp [Rj]
      positivity
    have homegajpos (j : ℕ) : 0 < omegaj j := by
      dsimp [omegaj]
      positivity
    have hrjpos (j : ℕ) : 0 < rj j := by
      dsimp [rj]
      positivity
    have hHjpos (j : ℕ) : 0 < Hj j := by
      dsimp [Hj]
      positivity
    have hRsucc (j : ℕ) : Rj (j+1) = sigma * Rj j := by
      dsimp [Rj]
      rw [pow_succ]
      ring
    have homegasucc (j : ℕ) : omegaj (j+1) = theta * omegaj j := by
      dsimp [omegaj]
      rw [pow_succ]
      ring
    have hHsucc (j : ℕ) : Hj (j+1) = Hj j * (theta ^ (2-p.val) * sigma ^ p.val) := by
      dsimp [Hj]
      rw [homegasucc, hRsucc,
        Real.mul_rpow (le_of_lt htheta0) (le_of_lt (homegajpos j)),
        Real.mul_rpow (le_of_lt hsigma) (le_of_lt (hRjpos j))]
      ring
    have hHformula (j : ℕ) : Hj j = Hj 0 * (theta ^ (2-p.val) * sigma ^ p.val) ^ j := by
      induction j with
      | zero => simp
      | succ j ih =>
          rw [hHsucc j, ih, pow_succ]
          ring
    have hratioformula (j : ℕ) :
        (Rj j / R0) ^ (p.val + (2-p.val)*Real.log theta / Real.log sigma) =
          (theta ^ (2-p.val) * sigma ^ p.val) ^ j := by
      have hlogsig : Real.log sigma ≠ 0 := by
        have hloglt : Real.log sigma < 0 := Real.log_neg hsigma (by linarith [hsigma8])
        exact ne_of_lt hloglt
      have hsigmaq :
          sigma ^ (p.val + (2-p.val)*Real.log theta / Real.log sigma) =
            theta ^ (2-p.val) * sigma ^ p.val := by
        rw [Real.rpow_def_of_pos hsigma, Real.rpow_def_of_pos htheta0]
        rw [Real.rpow_def_of_pos hsigma, ← Real.exp_add]
        congr 1
        field_simp
        ring
      have hratioSucc (j : ℕ) : Rj (j+1) / R0 = sigma * (Rj j / R0) := by
        rw [hRsucc]
        field_simp
      induction j with
      | zero => simp [Rj, hR0.ne']
      | succ j ih =>
          rw [hratioSucc, Real.mul_rpow (le_of_lt hsigma)
            (div_nonneg (le_of_lt (hRjpos j)) hR0.le), hsigmaq, ih]
          ring
    have hclockScale (j : ℕ) :
        Hj j = K_D * (omegaj j) ^ (2-p.val) * (rj j) ^ p.val := by
      dsimp [Hj, rj, K]
      rw [Real.mul_rpow (le_of_lt hcpos) (le_of_lt (hRjpos j))]
      ring
    have hclockIterations (j : ℕ) :
        Hj j = Hj 0 * (theta ^ (2-p.val) * sigma ^ p.val) ^ j := hHformula j
    have hratioIterations (j : ℕ) :
        Hj j = Hj 0 * (Rj j / R0) ^
          (p.val + (2-p.val)*Real.log theta / Real.log sigma) := by
      rw [hratioformula j, hHformula j]
    have hspatialOuter (j : ℕ) :
        closure (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16 * (rj j)) y) ⊆
          closure {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 8*R0} := by
      have hRjle : Rj j ≤ R0 := by
        dsimp [Rj]
        have hpw := Wiener.Resolutivity.Regularity.nat_pow_le_one_of_unit hsigma.le (by linarith [hsigma8]) j
        nlinarith [mul_le_mul_of_nonneg_right hpw hR0.le]
      have hsmall := Wiener.Resolutivity.Regularity.cube_in_euclideanBall_closure hn (Rj j) c
        (hRjpos j) hc y
      apply hsmall.trans
      apply closure_mono
      intro x hx
      change PParabolic.spatialLength (x-y) < 8*Rj j at hx
      change PParabolic.spatialLength (x-y) < 8*R0
      nlinarith
    have htimeSmall (j : ℕ) : Icc (e-Hj j) e ⊆ Icc (e-Hj 0) e := by
      have hpow : (theta ^ (2-p.val) * sigma ^ p.val) ^ j ≤ 1 :=
        Wiener.Resolutivity.Regularity.nat_pow_le_one_of_unit hrhoPos.le hrhoLt.le j
      have hHle : Hj j ≤ Hj 0 := by
        rw [hHformula j]
        nlinarith [mul_le_mul_of_nonneg_left hpow (le_of_lt (hHjpos 0))]
      intro t ht
      exact ⟨by linarith [ht.1], ht.2⟩
    have hclosed (j : ℕ) :
        closure (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16 * (rj j)) y) ×ˢ Icc (e-Hj j) e ⊆
          closure {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 8*R0} ×ˢ Icc (e-Hj 0) e := by
      intro z hz
      exact ⟨hspatialOuter j hz.1, htimeSmall j hz.2⟩
    have hHratio (j : ℕ) : Hj (j+1) = Hj j * (theta ^ (2-p.val) * sigma ^ p.val) :=
      hHsucc j
    have hnext (j : ℕ) :
        PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16 * (rj (j+1))) y ×ˢ Ioo (e-Hj (j+1)) e ⊆
          PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (2 * (rj j)) y ×ˢ Ioo (e-beta*Hj j) e := by
      have hspatial : PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16 * (rj (j+1))) y ⊆ PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (2 * (rj j)) y := by
        intro x hx
        change ∀ i, |x i-y i| < 2 * (rj j)
        intro i
        have hxi := hx i
        change |x i-y i| < 16 * (c * Rj (j+1)) at hxi
        rw [hRsucc] at hxi
        change |x i-y i| < 2 * (c * Rj j)
        have hfactor : 16*sigma < 2 := by nlinarith [hsigma8]
        calc
          |x i-y i| < 16 * (c * (sigma * Rj j)) := hxi
          _ = (16*sigma) * (c*Rj j) := by ring
          _ < 2 * (c*Rj j) :=
            mul_lt_mul_of_pos_right hfactor (hrjpos j)
      have htime : Ioo (e-Hj (j+1)) e ⊆ Ioo (e-beta*Hj j) e := by
        have hrhoBeta : theta ^ (2-p.val) * sigma ^ p.val < beta :=
          lt_of_lt_of_le hrhomin (min_le_left beta (1/2))
        have hstep : Hj (j+1) < beta*Hj j := by
          rw [hHratio]
          simpa [mul_comm] using mul_lt_mul_of_pos_right hrhoBeta (hHjpos j)
        intro t ht
        exact ⟨by linarith [ht.1], ht.2⟩
      intro z hz
      exact ⟨hspatial hz.1, htime hz.2⟩
    constructor
    · intro j
      exact ⟨hclockScale j, hclockIterations j, hratioIterations j⟩
    constructor
    · exact hclosed
    constructor
    · intro U hU j
      exact (hclosed j).trans hU
    · exact hnext

end Wiener.Resolutivity.Regularity
