/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Operator.Flux.Regularized
public import PParabolic.Equation.Operator.Flux.HolderHelper
public import PParabolic.Equation.Operator.Flux.MonotoneHelper
import PParabolic.Analysis.EpsilonYoung
import PParabolic.Analysis.ConjugateExponent
namespace Wiener
end Wiener

@[expose] public section
namespace Wiener

private def fluxLift {n : ℕ} (x : PParabolic.HilbertVec n) (δ : ℝ) : PParabolic.HilbertVec (n+1) :=
  PParabolic.HilbertVec.ofVec (Fin.snoc (fun i => x i) δ)

private def fluxProject {n : ℕ} (x : PParabolic.HilbertVec (n+1)) : PParabolic.HilbertVec n :=
  PParabolic.HilbertVec.ofVec (fun i => x i.castSucc)

private theorem fluxLift_norm_sq {n : ℕ} (x : PParabolic.HilbertVec n) (δ : ℝ) :
    ‖fluxLift x (δ : ℝ)‖ ^ 2 = ‖x‖ ^ 2 + δ ^ 2 := by
  rw [PParabolic.HilbertVec.norm_sq_eq_sum_sq, Fin.sum_univ_castSucc, PParabolic.HilbertVec.norm_sq_eq_sum_sq]
  simp [fluxLift, PParabolic.HilbertVec.ofVec]

private theorem fluxProject_contract {n : ℕ} (x : PParabolic.HilbertVec (n+1)) :
    ‖fluxProject x‖ ≤ ‖x‖ := by
  have h := PParabolic.HilbertVec.norm_sq_eq_sum_sq x
  rw [Fin.sum_univ_castSucc] at h
  have h' : ‖fluxProject x‖ ^ 2 = ∑ i : Fin n, x i.castSucc ^ 2 := by
    rw [PParabolic.HilbertVec.norm_sq_eq_sum_sq]
    simp [fluxProject, PParabolic.HilbertVec.ofVec]
  nlinarith [sq_nonneg (x (Fin.last n)), norm_nonneg x, norm_nonneg (fluxProject x)]

private theorem fluxLift_sub {n : ℕ} (x y : PParabolic.HilbertVec n) (δ ε : ℝ) :
    fluxLift x (δ : ℝ) - fluxLift y ε = fluxLift (x-y) (δ-ε) := by
  apply PiLp.ext
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [fluxLift, PParabolic.HilbertVec.ofVec]
  · simp [fluxLift, PParabolic.HilbertVec.ofVec]

private theorem fluxProject_sub {n : ℕ} (x y : PParabolic.HilbertVec (n+1)) :
    fluxProject (x-y) = fluxProject x - fluxProject y := by
  apply PiLp.ext
  intro i
  rfl

private theorem fluxLift_dist {n : ℕ} (x y : PParabolic.HilbertVec n) (δ : ℝ) :
    ‖fluxLift x (δ : ℝ) - fluxLift y (δ : ℝ)‖ = ‖x-y‖ := by
  rw [fluxLift_sub]
  simp only [sub_self]
  have h := fluxLift_norm_sq (x-y) 0
  nlinarith [norm_nonneg (fluxLift (x-y) 0), norm_nonneg (x-y)]

private theorem fluxProject_pFlux (p : PParabolic.Exponent) {n : ℕ} (x : PParabolic.HilbertVec n)
    {δ : NNReal} :
    fluxProject (PParabolic.Equation.pFlux p (fluxLift x (δ : ℝ))) = PParabolic.Equation.Internal.regularizedFlux p δ x := by
  rcases eq_or_lt_of_le (show (0 : NNReal) ≤ δ from zero_le) with hδ | hδ
  · subst δ
    rw [PParabolic.Equation.Internal.regularizedFlux_zero_parameter]
    have hnorm : ‖fluxLift x 0‖ = ‖x‖ := by
      have h := fluxLift_norm_sq x 0
      nlinarith [norm_nonneg (fluxLift x 0), norm_nonneg x]
    simp only [NNReal.coe_zero]
    rw [PParabolic.Equation.pFlux, PParabolic.Equation.pFlux, hnorm]
    apply PiLp.ext
    intro i
    simp [fluxProject, fluxLift, PParabolic.HilbertVec.ofVec]
  · rw [PParabolic.Equation.Internal.regularizedFlux_of_pos p hδ, PParabolic.Equation.pFlux]
    have hnorm : ‖fluxLift x (δ : ℝ)‖ ^ (p.val - 2) =
        ((δ : ℝ) ^ 2 + ‖x‖ ^ 2) ^ ((p.val - 2) / 2) := by
      have hh : p.val - 2 = (2 : ℝ) * ((p.val - 2) / 2) := by ring
      rw [hh, Real.rpow_mul (norm_nonneg _), Real.rpow_two, fluxLift_norm_sq]
      congr 1 <;> ring
    rw [hnorm]
    apply PiLp.ext
    intro i
    simp [fluxProject, fluxLift, PParabolic.HilbertVec.ofVec]

private theorem fluxLift_pairing {n : ℕ} (x y : PParabolic.HilbertVec n) (δ : ℝ)
    (U : PParabolic.HilbertVec (n+1)) :
    inner ℝ U (fluxLift x (δ : ℝ) - fluxLift y (δ : ℝ)) = inner ℝ (fluxProject U) (x-y) := by
  rw [PiLp.inner_apply, Fin.sum_univ_castSucc, PiLp.inner_apply]
  simp [fluxProject, fluxLift, PParabolic.HilbertVec.ofVec, RCLike.inner_apply]

/-- Hölder continuity of the regularized singular `p`-flux. -/
theorem _root_.PParabolic.Equation.Internal.singular_flux_holder (p : PParabolic.Exponent) (hp : p.val ≤ 2)
    {n : ℕ} (_hn : 1 ≤ n) (δ : NNReal) (x y : PParabolic.HilbertVec n) :
    ‖PParabolic.Equation.Internal.regularizedFlux p δ x - PParabolic.Equation.Internal.regularizedFlux p δ y‖ ≤
      (2 : ℝ) ^ (2 - p.val) * ‖x-y‖ ^ (p.val - 1) := by
  have hh := PParabolic.Equation.Internal.pFlux_holder p hp (Wiener.fluxLift x (δ : ℝ)) (Wiener.fluxLift y (δ : ℝ))
  rw [Wiener.fluxLift_dist] at hh
  have hc := Wiener.fluxProject_contract (PParabolic.Equation.pFlux p (Wiener.fluxLift x (δ : ℝ)) - PParabolic.Equation.pFlux p (Wiener.fluxLift y (δ : ℝ)))
  rw [Wiener.fluxProject_sub, Wiener.fluxProject_pFlux p x, Wiener.fluxProject_pFlux p y] at hc
  exact hc.trans hh

/-- Weighted monotonicity of the regularized singular `p`-flux. -/
theorem _root_.PParabolic.Equation.Internal.singular_weighted_monotonicity (p : PParabolic.Exponent) (hp : p.val ≤ 2)
    {n : ℕ} (_hn : 1 ≤ n) (δ : NNReal) (x y : PParabolic.HilbertVec n) :
    0 < (p.val - 1) * (2 : ℝ) ^ ((p.val - 2) / 2) ∧
    (p.val - 1) * (2 : ℝ) ^ ((p.val - 2) / 2) *
      (‖x-y‖ ^ 2 / (δ + ‖x‖ + ‖y‖) ^ (2-p.val)) ≤
      inner ℝ (PParabolic.Equation.Internal.regularizedFlux p δ x - PParabolic.Equation.Internal.regularizedFlux p δ y) (x-y) := by
  have hδ : 0 ≤ (δ : ℝ) := δ.coe_nonneg
  refine ⟨mul_pos (sub_pos.mpr p.one_lt) (Real.rpow_pos_of_pos (by norm_num) _), ?_⟩
  by_cases hp2 : p.val = 2
  · have hflux (z : PParabolic.HilbertVec n) : PParabolic.Equation.Internal.regularizedFlux p δ z = z := by
      rcases eq_or_lt_of_le (show (0 : NNReal) ≤ δ from zero_le) with hzero | hδpos
      · subst δ
        rw [PParabolic.Equation.Internal.regularizedFlux_zero_parameter, PParabolic.Equation.pFlux, hp2]
        simp
      · rw [PParabolic.Equation.Internal.regularizedFlux_of_pos p hδpos, hp2]
        simp
    rw [hflux, hflux, real_inner_self_eq_norm_sq, hp2]
    norm_num
  · have hp' : p.val < 2 := lt_of_le_of_ne hp hp2
    by_cases hs : δ + ‖x‖ + ‖y‖ = 0
    · have hx : ‖x‖ = 0 := by nlinarith [norm_nonneg x, norm_nonneg y]
      have hy : ‖y‖ = 0 := by nlinarith [norm_nonneg x, norm_nonneg y]
      have hd : δ = 0 := by
        apply NNReal.eq
        simp only [NNReal.coe_zero]
        nlinarith [norm_nonneg x, norm_nonneg y]
      have : x = 0 := norm_eq_zero.mp hx
      have : y = 0 := norm_eq_zero.mp hy
      subst x; subst y; subst δ
      simp
    · have hspos : 0 < δ + ‖x‖ + ‖y‖ := by
        have := norm_nonneg x; have := norm_nonneg y; exact lt_of_le_of_ne (by linarith) (Ne.symm hs)
      have hsum : 0 < ‖Wiener.fluxLift x (δ : ℝ)‖ ^ 2 + ‖Wiener.fluxLift y (δ : ℝ)‖ ^ 2 := by
        rw [Wiener.fluxLift_norm_sq, Wiener.fluxLift_norm_sq]
        nlinarith [sq_pos_of_pos hspos, sq_nonneg (δ - ‖x‖),
          sq_nonneg (δ - ‖y‖), sq_nonneg (‖x‖ - ‖y‖)]
      have hb : ‖Wiener.fluxLift x (δ : ℝ)‖ ^ 2 + ‖Wiener.fluxLift y (δ : ℝ)‖ ^ 2 ≤
          2 * (δ + ‖x‖ + ‖y‖) ^ 2 := by
        rw [Wiener.fluxLift_norm_sq, Wiener.fluxLift_norm_sq]
        nlinarith [mul_nonneg hδ (norm_nonneg x), mul_nonneg hδ (norm_nonneg y),
          mul_nonneg (norm_nonneg x) (norm_nonneg y), sq_nonneg δ]
      have hpower := Real.rpow_le_rpow_of_nonpos hsum hb (show (p.val-2)/2 ≤ 0 by linarith)
      have heq : (2 * (δ + ‖x‖ + ‖y‖) ^ 2) ^ ((p.val-2)/2) =
          (2 : ℝ) ^ ((p.val-2)/2) / (δ + ‖x‖ + ‖y‖) ^ (2-p.val) := by
        rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (sq_nonneg _)]
        have hsq : ((δ + ‖x‖ + ‖y‖) ^ 2) ^ ((p.val-2)/2) =
            ((δ + ‖x‖ + ‖y‖) ^ (p.val-2)) := by
          rw [← Real.rpow_two, ← Real.rpow_mul hspos.le]
          congr 1; ring
        rw [hsq, show p.val-2 = -(2-p.val) by ring, Real.rpow_neg hspos.le]
        ring
      rw [heq] at hpower
      have hhelper := PParabolic.Equation.Internal.pFlux_singular_weighted_monotonicity (m := n+1) (by omega) p hp' (Wiener.fluxLift x (δ : ℝ)) (Wiener.fluxLift y (δ : ℝ)) hsum
      rw [Wiener.fluxLift_dist, Wiener.fluxLift_pairing, Wiener.fluxProject_sub,
        Wiener.fluxProject_pFlux p x, Wiener.fluxProject_pFlux p y] at hhelper
      have hm := mul_le_mul_of_nonneg_left hpower
        (mul_nonneg (sub_nonneg.mpr p.one_lt.le) (sq_nonneg ‖x-y‖))
      calc
        _ = ((p.val - 1) * ‖x-y‖ ^ 2) *
              ((2 : ℝ) ^ ((p.val-2)/2) / (δ + ‖x‖ + ‖y‖) ^ (2-p.val)) := by ring
        _ ≤ _ := hm
        _ ≤ _ := hhelper

/-- Uniform approximation of the singular `p`-flux by its regularizations, including the supremum over all vectors. -/
theorem _root_.PParabolic.Equation.Internal.singular_uniform_regularization (p : PParabolic.Exponent) (hp : p.val ≤ 2)
    {n : ℕ} (_hn : 1 ≤ n) (δ : NNReal) :
    (∀ x : PParabolic.HilbertVec n, ‖PParabolic.Equation.Internal.regularizedFlux p δ x - PParabolic.Equation.pFlux p x‖ ≤
      (2 : ℝ) ^ (2 - p.val) * δ ^ (p.val - 1)) ∧
    sSup (Set.range (fun x : PParabolic.HilbertVec n => ‖PParabolic.Equation.Internal.regularizedFlux p δ x - PParabolic.Equation.pFlux p x‖)) ≤
      (2 : ℝ) ^ (2 - p.val) * δ ^ (p.val - 1) := by
  have hδ : 0 ≤ (δ : ℝ) := δ.coe_nonneg
  have hpoint (x : PParabolic.HilbertVec n) : ‖PParabolic.Equation.Internal.regularizedFlux p δ x - PParabolic.Equation.pFlux p x‖ ≤
      (2 : ℝ) ^ (2 - p.val) * δ ^ (p.val - 1) := by
    have hh := PParabolic.Equation.Internal.pFlux_holder p hp (Wiener.fluxLift x (δ : ℝ)) (Wiener.fluxLift x 0)
    have hdist : ‖Wiener.fluxLift x (δ : ℝ) - Wiener.fluxLift x 0‖ = (δ : ℝ) := by
      rw [Wiener.fluxLift_sub]
      simp only [sub_self, sub_zero]
      have h := Wiener.fluxLift_norm_sq (0 : PParabolic.HilbertVec n) δ
      simp only [norm_zero] at h
      nlinarith [norm_nonneg (Wiener.fluxLift (0 : PParabolic.HilbertVec n) δ)]
    rw [hdist] at hh
    have hc := Wiener.fluxProject_contract (PParabolic.Equation.pFlux p (Wiener.fluxLift x (δ : ℝ)) - PParabolic.Equation.pFlux p (Wiener.fluxLift x 0))
    have hz := Wiener.fluxProject_pFlux p x (δ := 0)
    simp only [NNReal.coe_zero, PParabolic.Equation.Internal.regularizedFlux_zero_parameter] at hz
    rw [Wiener.fluxProject_sub, Wiener.fluxProject_pFlux p x, hz] at hc
    exact hc.trans hh
  refine ⟨hpoint, ?_⟩
  apply csSup_le
  · exact ⟨_, ⟨0, rfl⟩⟩
  · rintro _ ⟨x, rfl⟩
    exact hpoint x

/-- Hölder growth of the regularized singular `p`-flux under a shift. -/
theorem _root_.PParabolic.Equation.Internal.singular_shifted_growth (p : PParabolic.Exponent) (hp : p.val ≤ 2)
    {n : ℕ} (hn : 1 ≤ n) (δ : NNReal) (a ξ : PParabolic.HilbertVec n) :
    ‖PParabolic.Equation.Internal.regularizedFlux p δ (a+ξ) - PParabolic.Equation.Internal.regularizedFlux p δ a‖ ≤
      (2 : ℝ) ^ (2 - p.val) * ‖ξ‖ ^ (p.val - 1) := by
  have h := PParabolic.Equation.Internal.singular_flux_holder p hp hn δ (a+ξ) a
  have he : a+ξ-a = ξ := by abel
  simpa only [he] using h

private theorem singular_flux_young_products (p : PParabolic.Exponent)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      ((2 : ℝ) ^ (2 - p.val) * s ^ (p.val - 1) * t ≤
        ε * s ^ p.val + K * t ^ p.val) ∧
      ((2 : ℝ) ^ (2 - p.val) * t ^ (p.val - 1) * s ≤
        ε * s ^ p.val + K * t ^ p.val) := by
  let H : ℝ := (2 : ℝ) ^ (2 - p.val)
  let K₁ : ℝ := ((p.conjugate * ε) ^ (-p.val / p.conjugate) / p.val) * H ^ p.val
  let K₂ : ℝ := ((p.val * ε) ^ (-p.conjugate / p.val) / p.conjugate) * H ^ p.conjugate
  let K : ℝ := K₁ + K₂ + 1
  have hH : 0 < H := by dsimp [H]; positivity
  have hconj := p.real_holder_conjugate
  have hbase₁ : 0 < p.conjugate * ε := mul_pos hconj.symm.pos hε
  have hbase₂ : 0 < p.val * ε := mul_pos p.pos hε
  have hK₁ : 0 ≤ K₁ := by
    dsimp [K₁]
    exact mul_nonneg
      (div_nonneg (Real.rpow_nonneg hbase₁.le _) p.pos.le)
      (Real.rpow_nonneg hH.le _)
  have hK₂ : 0 ≤ K₂ := by
    dsimp [K₂]
    exact mul_nonneg
      (div_nonneg (Real.rpow_nonneg hbase₂.le _) hconj.symm.pos.le)
      (Real.rpow_nonneg hH.le _)
  have hK : 0 < K := by dsimp [K]; linarith
  have hcollapse₁ : (p.val - 1) * p.conjugate = p.val := hconj.sub_one_mul_conj
  refine ⟨K, hK, ?_⟩
  intro s t hs ht
  constructor
  · have hpow : (s ^ (p.val - 1)) ^ p.conjugate = s ^ p.val := by
      rw [← Real.rpow_mul hs, hcollapse₁]
    have hy := PParabolic.Analysis.Internal.young_epsilon_reciprocal_power
      p.conjugate p.val ε (s ^ (p.val - 1)) (H * t) hconj.symm hε
      (Real.rpow_nonneg hs _) (mul_nonneg hH.le ht)
    calc
      H * s ^ (p.val - 1) * t = s ^ (p.val - 1) * (H * t) := by ring
      _ ≤ ε * (s ^ (p.val - 1)) ^ p.conjugate +
          ((p.conjugate * ε) ^ (-p.val / p.conjugate) / p.val) * (H * t) ^ p.val := hy
      _ = ε * s ^ p.val + K₁ * t ^ p.val := by
        rw [hpow, Real.mul_rpow hH.le ht]
        dsimp [K₁]
        ring
      _ ≤ ε * s ^ p.val + K * t ^ p.val := by
        have htₚ : 0 ≤ t ^ p.val := Real.rpow_nonneg ht _
        dsimp [K]
        nlinarith [mul_nonneg htₚ (add_nonneg hK₂ (by norm_num : 0 ≤ (1 : ℝ)))]
  · have hpow : (t ^ (p.val - 1)) ^ p.conjugate = t ^ p.val := by
      rw [← Real.rpow_mul ht, hcollapse₁]
    have hy := PParabolic.Analysis.Internal.young_epsilon_reciprocal_power
      p.val p.conjugate ε s (H * t ^ (p.val - 1)) hconj hε hs
      (mul_nonneg hH.le (Real.rpow_nonneg ht _))
    change H * t ^ (p.val - 1) * s ≤ _
    calc
      H * t ^ (p.val - 1) * s = s * (H * t ^ (p.val - 1)) := by ring
      _ ≤ ε * s ^ p.val +
          ((p.val * ε) ^ (-p.conjugate / p.val) / p.conjugate) *
            (H * t ^ (p.val - 1)) ^ p.conjugate := hy
      _ = ε * s ^ p.val + K₂ * t ^ p.val := by
        rw [Real.mul_rpow hH.le (Real.rpow_nonneg ht _), hpow]
        dsimp [K₂]
        ring
      _ ≤ ε * s ^ p.val + K * t ^ p.val := by
        have htₚ : 0 ≤ t ^ p.val := Real.rpow_nonneg ht _
        dsimp [K]
        nlinarith [mul_nonneg htₚ (add_nonneg hK₁ (by norm_num : 0 ≤ (1 : ℝ)))]


private theorem singular_regularized_radial_lower (p : PParabolic.Exponent)
    (hp : p.val ≤ 2) :
    ∃ D : ℝ, 0 < D ∧ ∀ {n : ℕ}, 1 ≤ n → ∀ (δ : NNReal)
      (x : PParabolic.HilbertVec n),
      (1 / 2 : ℝ) * ‖x‖ ^ p.val - D * (δ : ℝ) ^ p.val ≤
        inner ℝ (PParabolic.Equation.Internal.regularizedFlux p δ x) x := by
  obtain ⟨K, hK, hYoung⟩ := singular_flux_young_products p (1 / 2) (by norm_num)
  refine ⟨K, hK, ?_⟩
  intro n hn δ x
  have hδ : 0 ≤ (δ : ℝ) := δ.coe_nonneg
  have hreg := PParabolic.Equation.Internal.singular_uniform_regularization p hp hn δ
  have herr := hreg.1 x
  have hbase : inner ℝ (PParabolic.Equation.pFlux p x) x = ‖x‖ ^ p.val := by
    by_cases hx : x = 0
    · subst x
      simp [PParabolic.Equation.Internal.pFlux_zero, Real.zero_rpow (ne_of_gt p.pos)]
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
      rw [PParabolic.Equation.pFlux, real_inner_smul_left, real_inner_self_eq_norm_sq]
      rw [← Real.rpow_natCast, ← Real.rpow_add hnx]
      congr 1
      ring
  have herrnorm :
      ‖PParabolic.Equation.Internal.regularizedFlux p δ x - PParabolic.Equation.pFlux p x‖ * ‖x‖ ≤
        (2 : ℝ) ^ (2 - p.val) * (δ : ℝ) ^ (p.val - 1) * ‖x‖ :=
    mul_le_mul_of_nonneg_right herr (norm_nonneg x)
  have hYoung' := hYoung ‖x‖ (δ : ℝ) (norm_nonneg x) hδ
  have herror :
      |inner ℝ (PParabolic.Equation.Internal.regularizedFlux p δ x - PParabolic.Equation.pFlux p x) x| ≤
        (1 / 2 : ℝ) * ‖x‖ ^ p.val + K * (δ : ℝ) ^ p.val := by
    calc
      _ ≤ ‖PParabolic.Equation.Internal.regularizedFlux p δ x - PParabolic.Equation.pFlux p x‖ * ‖x‖ :=
        abs_real_inner_le_norm _ _
      _ ≤ (2 : ℝ) ^ (2 - p.val) * (δ : ℝ) ^ (p.val - 1) * ‖x‖ := herrnorm
      _ ≤ _ := by
        simpa [mul_assoc, mul_comm, mul_left_comm] using hYoung'.2
  have hdecomp :
      inner ℝ (PParabolic.Equation.Internal.regularizedFlux p δ x) x =
        ‖x‖ ^ p.val +
          inner ℝ (PParabolic.Equation.Internal.regularizedFlux p δ x - PParabolic.Equation.pFlux p x) x := by
    calc
      inner ℝ (PParabolic.Equation.Internal.regularizedFlux p δ x) x =
          inner ℝ (PParabolic.Equation.pFlux p x +
            (PParabolic.Equation.Internal.regularizedFlux p δ x - PParabolic.Equation.pFlux p x)) x := by
          congr 1
          abel
      _ = inner ℝ (PParabolic.Equation.pFlux p x) x +
          inner ℝ (PParabolic.Equation.Internal.regularizedFlux p δ x - PParabolic.Equation.pFlux p x) x := by
          rw [inner_add_left]
      _ = _ := by rw [hbase]
  calc
    (1 / 2 : ℝ) * ‖x‖ ^ p.val - K * (δ : ℝ) ^ p.val ≤
        ‖x‖ ^ p.val +
          inner ℝ (PParabolic.Equation.Internal.regularizedFlux p δ x - PParabolic.Equation.pFlux p x) x := by
      have hlow := (abs_le.mp herror).1
      rw [← hdecomp]
      nlinarith
    _ = inner ℝ (PParabolic.Equation.Internal.regularizedFlux p δ x) x := hdecomp.symm

/-- Coercivity of shifted regularized singular fluxes with constants depending only on the exponent. -/
theorem _root_.PParabolic.Equation.Internal.singular_shifted_coercivity (p : PParabolic.Exponent) (hp : p.val ≤ 2)
    :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {n : ℕ}, 1 ≤ n → ∀ (δ : NNReal),
      ∀ a ξ : PParabolic.HilbertVec n,
      c * ‖ξ‖ ^ p.val - C * (‖a‖ ^ p.val + (δ : ℝ) ^ p.val) ≤
        inner ℝ (PParabolic.Equation.Internal.regularizedFlux p δ (a+ξ) - PParabolic.Equation.Internal.regularizedFlux p δ a) ξ := by
  obtain ⟨D, hD, hRad⟩ := singular_regularized_radial_lower p hp
  obtain ⟨K, hK, hYoung⟩ := singular_flux_young_products p (1 / 8) (by norm_num)
  let c : ℝ := (2 : ℝ) ^ (1 - p.val) / 4
  let C : ℝ := D + 2 * K + 1 / 4
  have hc : 0 < c := by dsimp [c]; positivity
  have hC : 0 < C := by dsimp [C]; linarith
  refine ⟨c, C, hc, hC, ?_⟩
  intro n hn δ a ξ
  let x : PParabolic.HilbertVec n := a + ξ
  let A : PParabolic.HilbertVec n := PParabolic.Equation.Internal.regularizedFlux p δ x
  let B : PParabolic.HilbertVec n := PParabolic.Equation.Internal.regularizedFlux p δ a
  have hδ : 0 ≤ (δ : ℝ) := δ.coe_nonneg
  have hfluxzero : PParabolic.Equation.Internal.regularizedFlux p δ (0 : PParabolic.HilbertVec n) = 0 := by
    by_cases hδ0 : δ = 0
    · subst δ
      rw [PParabolic.Equation.Internal.regularizedFlux_zero_parameter,
        PParabolic.Equation.Internal.pFlux_zero]
    · have hδpos : 0 < δ := by
        exact lt_of_le_of_ne (show (0 : NNReal) ≤ δ from bot_le) (Ne.symm hδ0)
      rw [PParabolic.Equation.Internal.regularizedFlux_of_pos p hδpos]
      simp
  have hdiag : ∀ z : PParabolic.HilbertVec n,
      0 ≤ inner ℝ (PParabolic.Equation.Internal.regularizedFlux p δ z) z := by
    intro z
    by_cases hδ0 : δ = 0
    · subst δ
      rw [PParabolic.Equation.Internal.regularizedFlux_zero_parameter,
        PParabolic.Equation.pFlux, real_inner_smul_left, real_inner_self_eq_norm_sq]
      exact mul_nonneg (Real.rpow_nonneg (norm_nonneg z) _) (sq_nonneg ‖z‖)
    · have hδpos : 0 < δ := by
        exact lt_of_le_of_ne (show (0 : NNReal) ≤ δ from bot_le) (Ne.symm hδ0)
      rw [PParabolic.Equation.Internal.regularizedFlux_of_pos p hδpos,
        real_inner_smul_left, real_inner_self_eq_norm_sq]
      exact mul_nonneg
        (Real.rpow_nonneg (add_nonneg (sq_nonneg (δ : ℝ)) (sq_nonneg ‖z‖)) _)
        (sq_nonneg ‖z‖)
  have hA_growth : ‖A‖ ≤ (2 : ℝ) ^ (2 - p.val) * ‖x‖ ^ (p.val - 1) := by
    simpa only [A, hfluxzero, sub_zero, norm_zero] using
      (PParabolic.Equation.Internal.singular_flux_holder p hp hn δ x 0)
  have hB_growth : ‖B‖ ≤ (2 : ℝ) ^ (2 - p.val) * ‖a‖ ^ (p.val - 1) := by
    simpa only [B, hfluxzero, sub_zero, norm_zero] using
      (PParabolic.Equation.Internal.singular_flux_holder p hp hn δ a 0)
  have hYoung_xa := hYoung ‖x‖ ‖a‖ (norm_nonneg x) (norm_nonneg a)
  have hcross₁ : inner ℝ A a ≤ (1 / 8 : ℝ) * ‖x‖ ^ p.val + K * ‖a‖ ^ p.val := by
    calc
      inner ℝ A a ≤ |inner ℝ A a| := le_abs_self _
      _ ≤ ‖A‖ * ‖a‖ := abs_real_inner_le_norm _ _
      _ ≤ ((2 : ℝ) ^ (2 - p.val) * ‖x‖ ^ (p.val - 1)) * ‖a‖ :=
        mul_le_mul_of_nonneg_right hA_growth (norm_nonneg a)
      _ ≤ (1 / 8 : ℝ) * ‖x‖ ^ p.val + K * ‖a‖ ^ p.val := hYoung_xa.1
  have hcross₂ : inner ℝ B x ≤ (1 / 8 : ℝ) * ‖x‖ ^ p.val + K * ‖a‖ ^ p.val := by
    calc
      inner ℝ B x ≤ |inner ℝ B x| := le_abs_self _
      _ ≤ ‖B‖ * ‖x‖ := abs_real_inner_le_norm _ _
      _ ≤ ((2 : ℝ) ^ (2 - p.val) * ‖a‖ ^ (p.val - 1)) * ‖x‖ :=
        mul_le_mul_of_nonneg_right hB_growth (norm_nonneg x)
      _ ≤ (1 / 8 : ℝ) * ‖x‖ ^ p.val + K * ‖a‖ ^ p.val := hYoung_xa.2
  have hrad := hRad hn δ x
  have hexpand : inner ℝ (A - B) ξ =
      inner ℝ A x - inner ℝ A a - inner ℝ B x + inner ℝ B a := by
    have hξ : ξ = x - a := by dsimp [x]; abel
    rw [hξ, inner_sub_right, inner_sub_left, inner_sub_left]
    ring
  have hraw : (1 / 4 : ℝ) * ‖x‖ ^ p.val - D * (δ : ℝ) ^ p.val -
      2 * K * ‖a‖ ^ p.val ≤ inner ℝ (A - B) ξ := by
    rw [hexpand]
    nlinarith [hdiag a]
  have htri : ‖ξ‖ ≤ ‖x‖ + ‖a‖ := by
    calc
      ‖ξ‖ = ‖x - a‖ := by rw [show ξ = x - a by dsimp [x]; abel]
      _ ≤ ‖x‖ + ‖a‖ := norm_sub_le _ _
  have hmid : ((‖x‖ + ‖a‖) / 2) ^ p.val ≤
      (‖x‖ ^ p.val + ‖a‖ ^ p.val) / 2 := by
    have hcv := (convexOn_rpow p.one_lt.le).2 (norm_nonneg x) (norm_nonneg a)
      (show 0 ≤ (1 / 2 : ℝ) by norm_num) (show 0 ≤ (1 / 2 : ℝ) by norm_num)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    calc
      ((‖x‖ + ‖a‖) / 2) ^ p.val =
          ((1 / 2 : ℝ) * ‖x‖ + (1 / 2 : ℝ) * ‖a‖) ^ p.val := by congr 1; ring
      _ ≤ (1 / 2 : ℝ) * ‖x‖ ^ p.val + (1 / 2 : ℝ) * ‖a‖ ^ p.val := hcv
      _ = (‖x‖ ^ p.val + ‖a‖ ^ p.val) / 2 := by ring
  have hmid_nonneg : 0 ≤ (‖x‖ + ‖a‖) / 2 := by positivity
  have hscale : ((‖x‖ + ‖a‖) / 2) ^ p.val * (2 : ℝ) ^ p.val =
      (‖x‖ + ‖a‖) ^ p.val := by
    rw [← Real.mul_rpow hmid_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
    congr 1; ring
  have hpow_two : (2 : ℝ) ^ p.val = (2 : ℝ) ^ (p.val - 1) * 2 := by
    calc
      (2 : ℝ) ^ p.val = (2 : ℝ) ^ ((p.val - 1) + 1) := by congr 1; ring
      _ = (2 : ℝ) ^ (p.val - 1) * (2 : ℝ) ^ 1 :=
        Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _
      _ = (2 : ℝ) ^ (p.val - 1) * 2 := by rw [Real.rpow_one]
  have hmid_mul := mul_le_mul_of_nonneg_right hmid
    (Real.rpow_nonneg (by norm_num : 0 ≤ (2 : ℝ)) p.val)
  have hsum : (‖x‖ + ‖a‖) ^ p.val ≤
      (2 : ℝ) ^ (p.val - 1) * (‖x‖ ^ p.val + ‖a‖ ^ p.val) := by
    rw [← hscale]
    calc
      ((‖x‖ + ‖a‖) / 2) ^ p.val * (2 : ℝ) ^ p.val ≤
          ((‖x‖ ^ p.val + ‖a‖ ^ p.val) / 2) * (2 : ℝ) ^ p.val := hmid_mul
      _ = (2 : ℝ) ^ (p.val - 1) * (‖x‖ ^ p.val + ‖a‖ ^ p.val) := by
        rw [hpow_two]
        ring
  have hξpow : ‖ξ‖ ^ p.val ≤
      (2 : ℝ) ^ (p.val - 1) * (‖x‖ ^ p.val + ‖a‖ ^ p.val) :=
    (Real.rpow_le_rpow (norm_nonneg ξ) htri p.pos.le).trans hsum
  have hcoeff : c * (2 : ℝ) ^ (p.val - 1) = (1 / 4 : ℝ) := by
    dsimp [c]
    calc
      ((2 : ℝ) ^ (1 - p.val) / 4) * (2 : ℝ) ^ (p.val - 1) =
          ((2 : ℝ) ^ (1 - p.val) * (2 : ℝ) ^ (p.val - 1)) / 4 := by ring
      _ = (1 / 4 : ℝ) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          show 1 - p.val + (p.val - 1) = 0 by ring, Real.rpow_zero]
  have hcoer : c * ‖ξ‖ ^ p.val ≤
      (1 / 4 : ℝ) * (‖x‖ ^ p.val + ‖a‖ ^ p.val) := by
    calc
      c * ‖ξ‖ ^ p.val ≤ c * ((2 : ℝ) ^ (p.val - 1) *
          (‖x‖ ^ p.val + ‖a‖ ^ p.val)) := mul_le_mul_of_nonneg_left hξpow hc.le
      _ = (1 / 4 : ℝ) * (‖x‖ ^ p.val + ‖a‖ ^ p.val) := by
        rw [← mul_assoc, hcoeff]
  have hAP : 0 ≤ ‖a‖ ^ p.val := Real.rpow_nonneg (norm_nonneg a) _
  have hDP : 0 ≤ (δ : ℝ) ^ p.val := Real.rpow_nonneg hδ _
  have hC_D : D ≤ C := by dsimp [C]; linarith
  have hC_A : 2 * K + (1 / 4 : ℝ) ≤ C := by dsimp [C]; linarith
  have hpenA := mul_le_mul_of_nonneg_right hC_A hAP
  have hpenD := mul_le_mul_of_nonneg_right hC_D hDP
  have hresult : c * ‖ξ‖ ^ p.val - C * (‖a‖ ^ p.val + (δ : ℝ) ^ p.val) ≤
      inner ℝ (A - B) ξ := by
    nlinarith [hcoer, hraw, hpenA, hpenD]
  simpa [A, B, x] using hresult

/-- The singular `p`-flux difference under a change of background. -/
theorem _root_.PParabolic.Equation.Internal.singular_background_difference (p : PParabolic.Exponent) (hp : p.val ≤ 2)
    {n : ℕ} (_hn : 1 ≤ n) (a b ξ : PParabolic.HilbertVec n) :
    ‖PParabolic.Equation.pFlux p (b + ξ) - PParabolic.Equation.pFlux p b - PParabolic.Equation.pFlux p (a + ξ) + PParabolic.Equation.pFlux p a‖ ≤
      (2 : ℝ) ^ (3 - p.val) * ‖b - a‖ ^ (p.val - 1) := by
  have h₁ := PParabolic.Equation.Internal.pFlux_holder p hp (b + ξ) (a + ξ)
  have h₂ := PParabolic.Equation.Internal.pFlux_holder p hp b a
  have hd : b + ξ - (a + ξ) = b - a := by abel
  rw [hd] at h₁
  have ht := norm_sub_le (PParabolic.Equation.pFlux p (b + ξ) - PParabolic.Equation.pFlux p (a + ξ)) (PParabolic.Equation.pFlux p b - PParabolic.Equation.pFlux p a)
  have he : PParabolic.Equation.pFlux p (b + ξ) - PParabolic.Equation.pFlux p b - PParabolic.Equation.pFlux p (a + ξ) + PParabolic.Equation.pFlux p a =
      (PParabolic.Equation.pFlux p (b + ξ) - PParabolic.Equation.pFlux p (a + ξ)) - (PParabolic.Equation.pFlux p b - PParabolic.Equation.pFlux p a) := by abel
  rw [he]
  have hc : (2 : ℝ) ^ (3 - p.val) = 2 * (2 : ℝ) ^ (2 - p.val) := by
    have : 3 - p.val = 1 + (2 - p.val) := by ring
    rw [this, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
  rw [hc]
  linarith

/-- The difference of two singular `p`-flux increments. -/
theorem _root_.PParabolic.Equation.Internal.singular_increment_difference (p : PParabolic.Exponent) (hp : p.val ≤ 2)
    {n : ℕ} (_hn : 1 ≤ n) (a b ξ : PParabolic.HilbertVec n) :
    ‖PParabolic.Equation.pFlux p (b + ξ) - PParabolic.Equation.pFlux p b - PParabolic.Equation.pFlux p (a + ξ) + PParabolic.Equation.pFlux p a‖ ≤
      (2 : ℝ) ^ (3 - p.val) * ‖ξ‖ ^ (p.val - 1) := by
  have h₁ := PParabolic.Equation.Internal.pFlux_holder p hp (b + ξ) b
  have h₂ := PParabolic.Equation.Internal.pFlux_holder p hp (a + ξ) a
  have hd₁ : b + ξ - b = ξ := by abel
  have hd₂ : a + ξ - a = ξ := by abel
  rw [hd₁] at h₁
  rw [hd₂] at h₂
  have ht := norm_sub_le (PParabolic.Equation.pFlux p (b + ξ) - PParabolic.Equation.pFlux p b) (PParabolic.Equation.pFlux p (a + ξ) - PParabolic.Equation.pFlux p a)
  have he : PParabolic.Equation.pFlux p (b + ξ) - PParabolic.Equation.pFlux p b - PParabolic.Equation.pFlux p (a + ξ) + PParabolic.Equation.pFlux p a =
      (PParabolic.Equation.pFlux p (b + ξ) - PParabolic.Equation.pFlux p b) - (PParabolic.Equation.pFlux p (a + ξ) - PParabolic.Equation.pFlux p a) := by abel
  rw [he]
  have hc : (2 : ℝ) ^ (3 - p.val) = 2 * (2 : ℝ) ^ (2 - p.val) := by
    have : 3 - p.val = 1 + (2 - p.val) := by ring
    rw [this, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
  rw [hc]
  linarith
end Wiener
