/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.MeasureToPoint.HolderStep
public import PParabolic.Regularity.Degenerate.MeasureToPoint.RecurrenceNormalization
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Degenerate
end Wiener.LocalEnergy.Degenerate

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Wiener.LocalEnergy.Degenerate

/-- The level-gap Hölder bound, with the source moment and volume factors. -/
private theorem level_iteration_holder {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (n : ℕ) (hn : 0 < n) (p : PParabolic.Exponent) (a M r H : ℝ)
    (_ha : a < 1) (_hM : 0 < M) (_hr : 0 < r) (_hH : 0 < H)
    (j : ℕ) (A B : Set α) (hB : NullMeasurableSet B μ) (hBA : B ⊆ A)
    (f : α → ℝ) (hf : AEStronglyMeasurable f μ)
    (hgap : ∀ x ∈ B, (1-a)*M/(2:ℝ)^(j+1) ≤ f x)
    (hmoment : (∫⁻ x, ‖f x‖ₑ ^ (p.val*((n:ℝ)+2)/(n:ℝ)) ∂μ) ≤
      ENNReal.ofReal H * (ENNReal.ofReal ((M^p.val+M^2)*
        (2:ℝ)^(p.val*(j:ℝ))*r^(-p.val))*μ A)^(1+p.val/(n:ℝ))) :
    ENNReal.ofReal ((1-a)*M/(2:ℝ)^(j+1))*μ B ≤
      (μ A)^(1-1/(p.val*((n:ℝ)+2)/(n:ℝ))) *
        (ENNReal.ofReal H)^(1/(p.val*((n:ℝ)+2)/(n:ℝ))) *
        (ENNReal.ofReal ((M^p.val+M^2)*(2:ℝ)^(p.val*(j:ℝ))*r^(-p.val))*μ A)^
          ((1+p.val/(n:ℝ))/(p.val*((n:ℝ)+2)/(n:ℝ))) := by
  have hn0 : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hq : 1 < p.val*((n:ℝ)+2)/(n:ℝ) := by
    apply (lt_div_iff₀ hn0).2
    have hh := mul_pos (sub_pos.mpr p.one_lt) hn0
    nlinarith only [hh,p.pos]
  let q : PParabolic.Exponent := ⟨p.val*((n:ℝ)+2)/(n:ℝ), hq⟩
  have hhold := PParabolic.Regularity.Internal.lower_set_holder μ q f hf A B hB hBA ((1-a)*M/(2:ℝ)^(j+1)) hgap
  have hqi : 0 ≤ 1/q.val := div_nonneg zero_le_one q.pos.le
  have hrpow := ENNReal.rpow_le_rpow hmoment hqi
  have hbound := hhold.trans (mul_le_mul' hrpow le_rfl)
  have he : (1+p.val/(n:ℝ))*(1/q.val) = (1+p.val/(n:ℝ))/q.val := by ring
  calc
    _ ≤ (ENNReal.ofReal H * (ENNReal.ofReal ((M^p.val+M^2)*
      (2:ℝ)^(p.val*(j:ℝ))*r^(-p.val))*μ A)^(1+p.val/(n:ℝ)))^(1/q.val) *
      μ A^(1-1/q.val) := hbound
    _ = _ := by rw [ENNReal.mul_rpow_of_nonneg _ _ hqi, ← ENNReal.rpow_mul, he]; ac_rfl
private theorem normalized_lower_set_recurrence_exact
    (d ε v η K b γ M a : ℝ)
    (hε : 0 < ε) (hv : 0 < v) (hη : 0 < η) (hK : 0 < K)
    (hb : 1 < b) (hM : 0 < M) (ha : a < 1)
    (r : ℝ) (hr : 0 < r) (A V : ℕ → ℝ) (hA : ∀ j, 0 ≤ A j)
    (hV : ∀ j, η*(v*r^d) ≤ V j ∧ V j ≤ v*r^d)
    (hhold : ∀ j, ((1-a)*M/(2:ℝ)^(j+1))*A (j+1) ≤
      K*(b^γ)^j*r^(-d*ε)*(A j)^(1+ε)) :
    ∀ j, A (j+1)/V (j+1) ≤
      (2*K*v^ε/((1-a)*M*η)) * (2*b^γ)^j * (A j/V j)^(1+ε) := by
  let T := v*r^d
  have hT : 0 < T := mul_pos hv (Real.rpow_pos_of_pos hr _)
  have hδ : 0 < (1-a)*M := mul_pos (sub_pos.mpr ha) hM
  have hVpos (j : ℕ) : 0 < V j := (mul_pos hη hT).trans_le (hV j).1
  have hYpos (j : ℕ) : 0 ≤ A j/V j := div_nonneg (hA j) (hVpos j).le
  have hAY (j : ℕ) : A j ≤ (A j/V j)*T := by
    calc
      A j = (A j/V j)*V j := (div_mul_cancel₀ _ (hVpos j).ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (hV j).2 (hYpos j)
  have hTc : r^(-d*ε)*T^ε = v^ε := by
    dsimp only [T]
    rw [Real.mul_rpow hv.le (Real.rpow_nonneg hr.le _),← Real.rpow_mul hr.le]
    calc
      _ = v^ε*(r^(-d*ε)*r^(d*ε)) := by ring
      _ = _ := by rw [← Real.rpow_add hr]; simp only [neg_mul,neg_add_cancel,Real.rpow_zero,mul_one]
  have hnorm (y : ℝ) (hy : 0 ≤ y) (j : ℕ) :
      (K*(b^γ)^j*r^(-d*ε)*(y*T)^(1+ε))/(η*T) =
        (K*v^ε/η)*(b^γ)^j*y^(1+ε) := by
    rw [Real.mul_rpow hy hT.le,Real.rpow_add hT,Real.rpow_one]
    calc
      _ = (K*(b^γ)^j*y^(1+ε)/η)*(r^(-d*ε)*T^ε) := by
        field_simp [hη.ne',hT.ne']
      _ = _ := by rw [hTc]; ring
  intro j
  have hAj : A (j+1) ≤
      (K*(b^γ)^j*r^(-d*ε)*(A j)^(1+ε))/((1-a)*M/(2:ℝ)^(j+1)) := by
    apply (le_div_iff₀ (div_pos hδ (pow_pos (by norm_num) _))).2
    simpa only [mul_comm] using hhold j
  have hAj' : A (j+1) ≤
      (K*(b^γ)^j*r^(-d*ε)*((A j/V j)*T)^(1+ε))/((1-a)*M/(2:ℝ)^(j+1)) := by
    apply hAj.trans
    apply div_le_div_of_nonneg_right _ (div_nonneg hδ.le (by positivity))
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (hA j) (hAY j) (by positivity)) (by positivity)
  have hbound : A (j+1)/V (j+1) ≤
      (2*K*v^ε/((1-a)*M*η))*(2*b^γ)^j*(A j/V j)^(1+ε) := by
    calc
      _ ≤ A (j+1)/(η*T) :=
        div_le_div_of_nonneg_left (hA (j+1)) (mul_pos hη hT) (hV (j+1)).1
      _ ≤ ((K*(b^γ)^j*r^(-d*ε)*((A j/V j)*T)^(1+ε))/
          ((1-a)*M/(2:ℝ)^(j+1)))/(η*T) :=
        div_le_div_of_nonneg_right hAj' (mul_pos hη hT).le
      _ = ((K*(b^γ)^j*r^(-d*ε)*((A j/V j)*T)^(1+ε))/(η*T))/
          ((1-a)*M/(2:ℝ)^(j+1)) := by ring
      _ = ((K*v^ε/η)*(b^γ)^j*(A j/V j)^(1+ε))/
          ((1-a)*M/(2:ℝ)^(j+1)) := by rw [hnorm _ (hYpos j) j]
      _ = _ := by
        rw [pow_succ,mul_pow]
        field_simp [hη.ne',hδ.ne',pow_ne_zero j (by norm_num : (2:ℝ) ≠ 0)]
  exact hbound

private theorem holder_energy_powers_all (n : ℕ) (hn : 0 < n) (p : PParabolic.Exponent)
    (S L V P : ℝ≥0∞)
    (hP : P ≤ S*(L*V)^(1+p.val/(n:ℝ))) :
    P^(1/(p.val*(n+2)/(n:ℝ)))*V^(1-1/(p.val*(n+2)/(n:ℝ))) ≤
      S^(1/(p.val*(n+2)/(n:ℝ))) * L^(((n:ℝ)+p.val)/(p.val*(n+2))) *
        V^(1+1/((n:ℝ)+2)) := by
  let q := p.val*(n+2)/(n:ℝ)
  let γ := ((n:ℝ)+p.val)/(p.val*(n+2))
  have hn0 : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hq : 1 < q := by
    dsimp only [q]
    apply (lt_div_iff₀ hn0).2
    have h := mul_pos (sub_pos.mpr p.one_lt) hn0
    nlinarith only [h,p.pos]
  have hqi : 0 ≤ 1/q := div_nonneg zero_le_one (zero_lt_one.trans hq).le
  have hγ : 0 ≤ γ := by
    dsimp only [γ]
    exact div_nonneg (add_nonneg (Nat.cast_nonneg n) p.pos.le)
      (mul_pos p.pos (by positivity)).le
  have hθ : 0 ≤ 1-1/q := sub_nonneg.mpr ((div_le_one (zero_lt_one.trans hq)).2 hq.le)
  have heγ : (1+p.val/(n:ℝ))*(1/q) = γ := by
    dsimp only [q,γ]
    field_simp [hn0.ne',p.pos.ne']
  have heV : γ+(1-1/q) = 1+1/((n:ℝ)+2) := by
    dsimp only [q,γ]
    field_simp [hn0.ne',p.pos.ne']
    ring
  have h := mul_le_mul' (ENNReal.rpow_le_rpow hP hqi) (le_refl (V^(1-1/q)))
  change P^(1/q)*V^(1-1/q) ≤ _
  calc
    _ ≤ (S*(L*V)^(1+p.val/(n:ℝ)))^(1/q)*V^(1-1/q) := h
    _ = (S^(1/q)*(L*V)^γ)*V^(1-1/q) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hqi,← ENNReal.rpow_mul,heγ]
    _ = S^(1/q)*L^γ*(V^γ*V^(1-1/q)) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hγ]
      ac_rfl
    _ = _ := by rw [← ENNReal.rpow_add_of_nonneg _ _ hγ hθ,heV]


/-- The level iteration with fixed source constants and the original sets. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.level_iteration_recurrence {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (n : ℕ) (hn : 0 < n) (p : PParabolic.Exponent) (a M H : ℝ)
    (ha : a < 1) (hM : 0 < M) (hH : 0 < H) :
    ∃ C B : ℝ, 0 < C ∧ 1 < B ∧
    C = 2*H^(1/(p.val*((n:ℝ)+2)/(n:ℝ)))*(M^p.val+M^2)^((1+p.val/(n:ℝ))/(p.val*((n:ℝ)+2)/(n:ℝ)))*
      (2:ℝ)^((n:ℝ)/((n:ℝ)+2))/((1-a)*M) ∧
    B = (2:ℝ)^(1+p.val*((1+p.val/(n:ℝ))/(p.val*((n:ℝ)+2)/(n:ℝ)))) ∧
    1 < p.val*((n:ℝ)+2)/(n:ℝ) ∧
    ∀ (r : ℝ), 0 < r → ∀ (A : ℕ → Set α) (f : ℕ → α → ℝ),
      (∀ j, NullMeasurableSet (A j) μ) →
      (∀ j, A (j+1) ⊆ A j) →
      (∀ j, μ (A j) ≤ ENNReal.ofReal ((2:ℝ)^n*r^((n:ℝ)+p.val))) →
      (∀ j, AEStronglyMeasurable (f j) μ) →
      (∀ j x, x ∈ A (j+1) → (1-a)*M/(2:ℝ)^(j+1) ≤ f j x) →
      (∀ j, (∫⁻ x, ‖f j x‖ₑ ^ (p.val*((n:ℝ)+2)/(n:ℝ)) ∂μ) ≤
        ENNReal.ofReal H * (ENNReal.ofReal ((M^p.val+M^2)*(2:ℝ)^(p.val*(j:ℝ))*r^(-p.val))*μ (A j))^(1+p.val/(n:ℝ))) →
      ∀ j,
      ((1-a)*M/(2:ℝ)^(j+1))*(μ (A (j+1))).toReal ≤
        (μ (A j)).toReal^(1-1/(p.val*((n:ℝ)+2)/(n:ℝ))) *
          H^(1/(p.val*((n:ℝ)+2)/(n:ℝ))) *
          ((M^p.val+M^2)*(2:ℝ)^(p.val*(j:ℝ))*r^(-p.val)*(μ (A j)).toReal)^
            ((1+p.val/(n:ℝ))/(p.val*((n:ℝ)+2)/(n:ℝ))) ∧
      (1-1/(p.val*((n:ℝ)+2)/(n:ℝ))) + ((1+p.val/(n:ℝ))/(p.val*((n:ℝ)+2)/(n:ℝ))) = 1+1/((n:ℝ)+2) ∧
      (-p.val)*((1+p.val/(n:ℝ))/(p.val*((n:ℝ)+2)/(n:ℝ))) = -((n:ℝ)+p.val)/(n+2) ∧
      r^(-p.val*((1+p.val/(n:ℝ))/(p.val*((n:ℝ)+2)/(n:ℝ)))) *
        ((2:ℝ)^n*r^((n:ℝ)+p.val))^(1/((n:ℝ)+2)) = (2:ℝ)^((n:ℝ)/((n:ℝ)+2)) ∧
      (μ (A (j+1))).toReal/((2:ℝ)^n*r^((n:ℝ)+p.val)) ≤
        C*B^j*((μ (A j)).toReal/((2:ℝ)^n*r^((n:ℝ)+p.val)))^(1+1/((n:ℝ)+2)) := by
  let d : ℝ := (n:ℝ)+p.val
  let eps : ℝ := 1/((n:ℝ)+2)
  let beta : ℝ := ((n:ℝ)+p.val)/(p.val*((n:ℝ)+2))
  let q : ℝ := p.val*((n:ℝ)+2)/(n:ℝ)
  let v : ℝ := (2:ℝ)^n
  let b : ℝ := (2:ℝ)^p.val
  let D : ℝ := M^p.val+M^2
  let K : ℝ := H^(1/q)*D^beta
  let C : ℝ := 2*K*v^eps/((1-a)*M)
  let B : ℝ := 2*b^beta
  have hn0 : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have heps : 0 < eps := by dsimp [eps]; positivity
  have hbeta : 0 < beta := by
    dsimp only [beta]
    exact div_pos (add_pos hn0 p.pos) (mul_pos p.pos (by linarith only [hn0]))
  have hv : 0 < v := pow_pos (by norm_num) n
  have hq : 0 < q := by
    dsimp only [q]
    exact div_pos (mul_pos p.pos (by linarith only [hn0])) hn0
  have hb : 1 < b := by
    dsimp [b]
    simpa only [Real.one_rpow] using Real.rpow_lt_rpow (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (1:ℝ) < 2) p.pos
  have hD : 0 < D := by dsimp [D]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  have hδ : 0 < (1-a)*M := mul_pos (sub_pos.mpr ha) hM
  have hC : 0 < C := by dsimp [C]; positivity
  have hB : 1 < B := by
    have hh : 1 < b^beta := by simpa only [Real.one_rpow] using Real.rpow_lt_rpow (by norm_num : (0:ℝ) ≤ 1) hb hbeta
    dsimp [B]; linarith
  have hbetaf : beta = (1+p.val/(n:ℝ))/q := by
    dsimp [beta,q]
    field_simp [hn0.ne',p.pos.ne']
  have hvf : v^eps = (2:ℝ)^((n:ℝ)/((n:ℝ)+2)) := by
    dsimp [v,eps]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    congr 1
    ring
  have hbf : B = (2:ℝ)^(1+p.val*((1+p.val/(n:ℝ))/q)) := by
    calc
      B = (2:ℝ)^(1:ℝ)*(2:ℝ)^(p.val*beta) := by
        dsimp only [B,b]
        rw [Real.rpow_one, Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
      _ = (2:ℝ)^(1+p.val*beta) := by rw [Real.rpow_add (by norm_num : (0:ℝ) < 2)]
      _ = _ := by rw [hbetaf]
  have hq1 : 1 < q := by
    dsimp [q]
    apply (lt_div_iff₀ hn0).2
    have hh := mul_pos (sub_pos.mpr p.one_lt) hn0
    nlinarith only [hh,p.pos]
  refine ⟨C,B,hC,hB,?_,hbf,hq1,?_⟩
  · dsimp only [C,K,D]
    rw [hvf,hbetaf]
    dsimp only [q]
    ring
  intro r hr A f hA hnest hvol hf hgap hmoment j
  let AA : ℕ → ℝ := fun i => (μ (A i)).toReal
  let VV : ℕ → ℝ := fun _ => v*r^d
  let L : ℕ → ℝ := fun i => D*(2:ℝ)^(p.val*(i:ℝ))*r^(-p.val)
  have hL (i : ℕ) : 0 < L i := by dsimp [L]; positivity
  have hAtop (i : ℕ) : μ (A i) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hvol i)
  have hholder (i : ℕ) : ((1-a)*M/(2:ℝ)^(i+1))*AA (i+1) ≤
      H^(1/q)*(L i)^beta*(AA i)^(1+eps) := by
    let P := ∫⁻ x, ‖f i x‖ₑ ^ q ∂μ
    have hraw := PParabolic.Regularity.Internal.lower_set_holder μ (⟨q, by
      dsimp [q]; apply (lt_div_iff₀ hn0).2
      have hh := mul_pos (sub_pos.mpr p.one_lt) hn0
      nlinarith only [hh,p.pos]⟩ : PParabolic.Exponent) (f i) (hf i) (A i) (A (i+1)) (hA (i+1)) (hnest i)
        ((1-a)*M/(2:ℝ)^(i+1)) (hgap i)
    have hm : P ≤ ENNReal.ofReal H*(ENNReal.ofReal (L i)*μ (A i))^(1+p.val/(n:ℝ)) := hmoment i
    have hpow := Wiener.LocalEnergy.Degenerate.holder_energy_powers_all n hn p (ENNReal.ofReal H) (ENNReal.ofReal (L i)) (μ (A i)) P hm
    have hh := hraw.trans hpow
    have hright : ENNReal.ofReal H^(1/q)*ENNReal.ofReal (L i)^beta*(μ (A i))^(1+eps) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (div_nonneg zero_le_one hq.le) ENNReal.ofReal_ne_top)
        (ENNReal.rpow_ne_top_of_nonneg hbeta.le ENNReal.ofReal_ne_top))
        (ENNReal.rpow_ne_top_of_nonneg (by linarith only [heps]) (hAtop i))
    have hδi : 0 ≤ (1-a)*M/(2:ℝ)^(i+1) := div_nonneg hδ.le (pow_nonneg (by norm_num) _)
    have htr := ENNReal.toReal_mono hright hh
    simpa only [ENNReal.toReal_mul,← ENNReal.toReal_rpow,ENNReal.toReal_ofReal hH.le,
      ENNReal.toReal_ofReal (hL i).le,ENNReal.toReal_ofReal hδi] using htr
  have hscale : (-p.val)*beta = -d*eps := by
    dsimp [beta,d,eps]
    field_simp [p.pos.ne']
  have hcoef (i : ℕ) : H^(1/q)*(L i)^beta = K*(b^beta)^i*r^(-d*eps) := by
    have hLform : L i = D*b^i*r^(-p.val) := by
      dsimp [L,b]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    have hb0 : 0 < b := zero_lt_one.trans hb
    have hbpow : (b^i)^beta = (b^beta)^i := by
      rw [← Real.rpow_natCast b i,← Real.rpow_mul hb0.le,mul_comm (i:ℝ) beta,
        Real.rpow_mul hb0.le,Real.rpow_natCast]
    rw [hLform,Real.mul_rpow (mul_nonneg hD.le (pow_nonneg hb0.le i)) (Real.rpow_nonneg hr.le _),
      Real.mul_rpow hD.le (pow_nonneg hb0.le i),hbpow,← Real.rpow_mul hr.le,hscale]
    dsimp [K]
    ring
  have hh (i : ℕ) : ((1-a)*M/(2:ℝ)^(i+1))*AA (i+1) ≤
      K*(b^beta)^i*r^(-d*eps)*(AA i)^(1+eps) := by rw [← hcoef]; exact hholder i
  have hvv : ∀ i, (1:ℝ)*(v*r^d) ≤ VV i ∧ VV i ≤ v*r^d := by intro i; simp [VV]
  have result := Wiener.LocalEnergy.Degenerate.normalized_lower_set_recurrence_exact d eps v 1 K b beta M a heps hv zero_lt_one hK hb hM ha r hr AA VV (fun _ => ENNReal.toReal_nonneg) hvv hh j
  have hrec : (μ (A (j+1))).toReal/((2:ℝ)^n*r^((n:ℝ)+p.val)) ≤
        C*B^j*((μ (A j)).toReal/((2:ℝ)^n*r^((n:ℝ)+p.val)))^(1+1/((n:ℝ)+2)) := by
    simpa only [one_mul, mul_one, C, B, VV, AA, d, eps, v] using result
  have htheta : 0 ≤ 1-1/q := sub_nonneg.mpr ((div_le_one hq).2 hq1.le)
  have hdisplayE := Wiener.LocalEnergy.Degenerate.level_iteration_holder μ n hn p a M r H ha hM hr hH j (A j) (A (j+1)) (hA (j+1)) (hnest j) (f j) (hf j) (hgap j) (hmoment j)
  have hrightE : (μ (A j))^(1-1/q)*ENNReal.ofReal H^(1/q)*
      (ENNReal.ofReal (L j)*μ (A j))^beta ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg htheta (hAtop j))
      (ENNReal.rpow_ne_top_of_nonneg (div_nonneg zero_le_one hq.le) ENNReal.ofReal_ne_top))
      (ENNReal.rpow_ne_top_of_nonneg hbeta.le (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hAtop j)))
  have hδj : 0 ≤ (1-a)*M/(2:ℝ)^(j+1) := div_nonneg hδ.le (pow_nonneg (by norm_num) _)
  have hdisplayE' : ENNReal.ofReal ((1-a)*M/(2:ℝ)^(j+1))*μ (A (j+1)) ≤
      (μ (A j))^(1-1/q)*ENNReal.ofReal H^(1/q)*
        (ENNReal.ofReal (L j)*μ (A j))^beta := by
    simpa only [q,L,D,hbetaf] using hdisplayE
  have hdisp := ENNReal.toReal_mono hrightE hdisplayE' 
  have hdispR : ((1-a)*M/(2:ℝ)^(j+1))*(μ (A (j+1))).toReal ≤
        (μ (A j)).toReal^(1-1/q)*H^(1/q)*((L j)*(μ (A j)).toReal)^beta := by
    simpa only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hδj,
      ENNReal.toReal_ofReal hH.le, ENNReal.toReal_ofReal (hL j).le] using hdisp
  have hexp : (1-1/q)+beta = 1+eps := by
    dsimp [q,beta,eps]
    field_simp [hn0.ne',p.pos.ne']
    ring
  have hcancel : r^(-p.val*beta)*(v*r^d)^eps = (2:ℝ)^((n:ℝ)/((n:ℝ)+2)) := by
    rw [hscale,Real.mul_rpow hv.le (Real.rpow_nonneg hr.le _),← Real.rpow_mul hr.le]
    calc
      _ = v^eps*(r^(-d*eps)*r^(d*eps)) := by ring
      _ = v^eps := by rw [← Real.rpow_add hr]; simp only [neg_mul,neg_add_cancel,Real.rpow_zero,mul_one]
      _ = _ := hvf
  refine ⟨?_,?_,?_,?_,hrec⟩
  · simpa only [L,D,q,hbetaf] using hdispR
  · simpa only [q,hbetaf,eps] using hexp
  · simpa only [q,hbetaf,d,eps,div_eq_mul_inv,one_mul] using hscale
  · simpa only [q,hbetaf,v,d,eps] using hcancel

end Wiener.LocalEnergy.Degenerate
