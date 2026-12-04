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
public import PParabolic.Regularity.Degenerate.Cold.LiteralDefinitions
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

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_reverse_holder_exponent_identities (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (q : ℝ)
    (hq0 : p.val-2 < q) (hq1 : q < p.val-1+p.val/n) (M : ℕ) :
    let gamma := 1+p.val/n
    let s := p.val-2+gamma^(-(M : ℝ)-1)*(q-p.val+2)
    let epsilon0 := -1+gamma^(-(M : ℝ)-1)*(q-p.val+2)
    let epsilon := fun j : ℕ => gamma^j*(epsilon0+1)-1
    p.val-1+epsilon 0 = s ∧ p.val-1+epsilon (M+1) = q ∧
      gamma^(-(M : ℝ)-1)/(s-p.val+2) = 1/(q-p.val+2) ∧
      (∀ j : ℕ, j ≤ M →
        -1 < epsilon j ∧ epsilon j < 0 ∧
        p.val-1+p.val/n+gamma*epsilon j = p.val-1+epsilon (j+1) ∧
        1/((abs (epsilon j))^p.val*(1+epsilon j)) ≤
          1/(s-p.val+2)*(gamma/(p.val-1+p.val/n-q))^p.val) ∧
      p.val*(∑ i ∈ Finset.Icc 1 (M+1), gamma^i) =
        ((n : ℝ)+p.val)*(gamma^(M+1)-1) ∧
      Summable (fun j : ℕ => (j : ℝ)/gamma^j) := by
  dsimp only
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hp0 : 0 < p.val := by linarith only [hp]
  set g : ℝ := 1+p.val/(n:ℝ) with hgdef
  set r : ℝ := q-p.val+2 with hrdef
  set d : ℝ := p.val-1+p.val/(n:ℝ)-q with hddef
  have hg : 1 < g := by
    have hpd : 0 < p.val/(n:ℝ) := div_pos hp0 hnR
    dsimp [g]
    linarith only [hpd]
  have hg0 : 0 < g := by linarith only [hg]
  have hr : 0 < r := by dsimp [r]; linarith only [hq0]
  have hrg : r < g := by dsimp [r,g]; linarith only [hq1]
  have hd : 0 < d := by dsimp [d]; linarith only [hq1]
  clear_value g r d
  have hng : (n:ℝ)+p.val = (n:ℝ)*g := by
    rw [hgdef]
    field_simp [ne_of_gt hnR]
  have hpstep : p.val = (n:ℝ)*(g-1) := by
    rw [hgdef]
    field_simp [ne_of_gt hnR]
    ring
  have hsumGeom : p.val * (∑ i ∈ Finset.Icc 1 (M+1), g^i) =
      ((n:ℝ)+p.val)*(g^(M+1)-1) := by
    induction M with
    | zero =>
        simp only [Finset.Icc_self, Finset.sum_singleton, Nat.zero_add]
        rw [hng,hpstep]
        ring
    | succ m ih =>
        rw [Finset.sum_Icc_succ_top (by omega)]
        rw [hng] at ih ⊢
        rw [pow_succ,mul_add,ih,hpstep]
        ring
  have hpow : g^(-(M:ℝ)-1) = 1/g^(M+1) := by
    have hexp : -(M:ℝ)-1 = -((M:ℝ)+1) := by ring
    calc
      g^(-(M:ℝ)-1) = g^(-((M:ℝ)+1)) := by rw [hexp]
      _ = (g^((M:ℝ)+1))⁻¹ := Real.rpow_neg hg0.le _
      _ = (g^(M+1:ℕ))⁻¹ := by
        rw [← Real.rpow_natCast]
        congr 1
        norm_num
      _ = 1/g^(M+1) := by rw [one_div]
  have hpow0 : 0 < g^(-(M:ℝ)-1) := Real.rpow_pos_of_pos hg0 _
  have hden0 : 0 < g^(-(M:ℝ)-1)*r := mul_pos hpow0 hr
  have hseries : Summable (fun j : ℕ => (j:ℝ)/g^j) := by
    have hr0 : 0 < g⁻¹ := inv_pos.mpr hg0
    have hr1 : g⁻¹ < 1 := inv_lt_one_of_one_lt₀ hg
    have hs := summable_pow_mul_geometric_of_norm_lt_one 1
      (by rw [Real.norm_eq_abs, abs_of_pos hr0]; exact hr1)
    have heq : (fun j : ℕ => (j:ℝ)/g^j) = fun j : ℕ => (j:ℝ)^1*(g⁻¹)^j := by
      funext j
      simp only [div_eq_mul_inv, inv_pow, pow_one]
    rw [heq]
    exact hs
  refine ⟨?_,?_,?_,?_,?_,hseries⟩
  · ring
  · rw [hpow]
    field_simp [pow_ne_zero _ hg0.ne']
    rw [hrdef]
    ring
  · rw [hpow]
    field_simp [pow_ne_zero _ hg0.ne',hr.ne']
    have hden : g^(M+1)*(p.val-2)+r-g^(M+1)*p.val+g^(M+1)*2 = r := by ring
    rw [hden]
    exact div_self hr.ne'
  · intro j hj
    let a0 : ℝ := g^(-(M:ℝ)-1)*r
    let aj : ℝ := g^j*a0
    have hgj : 1 ≤ g^j := one_le_pow₀ hg.le
    have hgM : g^j ≤ g^M := pow_le_pow_right₀ hg.le hj
    have hratio : g^j/g^(M+1) ≤ 1/g := by
      apply (div_le_div_iff₀ (by positivity : 0 < g^(M+1)) hg0).2
      rw [one_mul]
      calc
        g^j*g ≤ g^M*g := mul_le_mul_of_nonneg_right hgM (by positivity)
        _ = g^(M+1) := by rw [pow_succ]
    have hajle : aj ≤ r/g := by
      have hAjEq : aj = (g^j/g^(M+1))*r := by
        dsimp only [aj,a0]
        rw [hpow]
        ring
      calc
        aj = (g^j/g^(M+1))*r := hAjEq
        _ ≤ (1/g)*r := mul_le_mul_of_nonneg_right hratio hr.le
        _ = r/g := by ring
    have hajpos : 0 < aj := by
      dsimp only [aj,a0]
      exact mul_pos (pow_pos hg0 _) hden0
    have hajo : aj < 1 := by
      have : r/g < 1 := (div_lt_one hg0).2 hrg
      exact hajle.trans_lt this
    have heps : (g^j*((-1+g^(-(M:ℝ)-1)*r+1))-1)+1 = aj := by
      dsimp only [aj,a0]
      ring
    have hepspos : 0 < (g^j*((-1+g^(-(M:ℝ)-1)*r+1))-1)+1 := by
      rw [heps]
      exact hajpos
    have hepslt : (g^j*((-1+g^(-(M:ℝ)-1)*r+1))-1)+1 < 1 := by
      rw [heps]
      exact hajo
    have hbase : a0 ≤ aj := by
      dsimp only [aj,a0]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hgj hden0.le
    have hE : g^j*(-1+g^(-(M:ℝ)-1)*r+1)-1 = aj-1 := by
      dsimp only [aj,a0]
      ring
    have hdenom : 1-r/g = d/g := by rw [hgdef,hrdef,hddef]; field_simp; ring
    have hEneg : g^j*(-1+g^(-(M:ℝ)-1)*r+1)-1 < 0 := by
      rw [hE]
      linarith only [hajo]
    have habs : d/g ≤ abs (g^j*(-1+g^(-(M:ℝ)-1)*r+1)-1) := by
      rw [abs_of_neg hEneg,hE]
      calc
        d/g = 1-r/g := hdenom.symm
        _ ≤ 1-aj := by linarith only [hajle]
        _ = -(aj-1) := by ring
    have hpowbound : (d/g)^p.val ≤
        (abs (g^j*(-1+g^(-(M:ℝ)-1)*r+1)-1))^p.val :=
      Real.rpow_le_rpow (div_nonneg hd.le hg0.le) habs hp0.le
    have hlow : 0 < d/g := div_pos hd hg0
    have hdenright : 0 < a0*(d/g)^p.val := by
      dsimp only [a0]
      exact mul_pos hden0 (Real.rpow_pos_of_pos hlow _)
    have hprod : a0*(d/g)^p.val ≤
        aj*(abs (g^j*(-1+g^(-(M:ℝ)-1)*r+1)-1))^p.val := by
      apply mul_le_mul
      · exact hbase
      · exact hpowbound
      · exact Real.rpow_nonneg (div_nonneg hd.le hg0.le) _
      · exact hajpos.le
    have hrecip := one_div_le_one_div_of_le hdenright hprod
    have hrecipEq : 1/(a0*(d/g)^p.val) = 1/a0*(g/d)^p.val := by
      rw [Real.div_rpow hd.le hg0.le,Real.div_rpow hg0.le hd.le]
      field_simp [ne_of_gt hg0,ne_of_gt hd,ne_of_gt hden0]
    refine ⟨by linarith only [hepspos],by linarith only [hepslt],?_,?_⟩
    · have hstep : p.val/(n:ℝ) = g-1 := by linarith only [hgdef]
      rw [hstep,pow_succ]
      ring
    · have hsden : p.val-2+g^(-(M:ℝ)-1)*r-p.val+2 = a0 := by
        dsimp only [a0]
        ring
      have hE1 : 1+(g^j*(-1+g^(-(M:ℝ)-1)*r+1)-1) = aj := by
        rw [hE]
        ring
      rw [hsden,hE1]
      calc
        _ ≤ 1/(a0*(d/g)^p.val) := by simpa only [mul_comm] using hrecip
        _ = 1/a0*(g/d)^p.val := hrecipEq
  · exact hsumGeom

end Wiener.LocalEnergy.Degenerate
