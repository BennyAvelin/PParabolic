/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Perron.Perron
namespace Wiener
end Wiener
namespace Wiener.Examples
end Wiener.Examples

public section
noncomputable section

namespace Wiener.Examples
open Wiener
open scoped Topology

@[expose] def _root_.PParabolic.Examples.exteriorConeCylinder {n : ℕ} (D : Set (PParabolic.Space n)) : Set (PParabolic.Space n × ℝ) :=
  {z | z.1 ∈ D ∧ -1 < z.2 ∧ z.2 < 1}

@[expose] def _root_.PParabolic.Examples.initialBottomCylinder {n : ℕ} : Set (PParabolic.Space n × ℝ) :=
  {z | PParabolic.spatialLength z.1 < 1 ∧ 0 < z.2 ∧ z.2 < 1}

theorem _root_.PParabolic.Examples.Internal.Examples.flat_cone_domain_basic {n : ℕ} (D : Set (PParabolic.Space n))
    (hDo : IsOpen D) (hDb : Bornology.IsBounded D)
    (hD0 : (0 : PParabolic.Space n) ∈ frontier D) :
    IsOpen (PParabolic.Examples.exteriorConeCylinder D) ∧ Bornology.IsBounded (PParabolic.Examples.exteriorConeCylinder D) ∧
      (0 : PParabolic.Space n × ℝ) ∈ frontier (PParabolic.Examples.exteriorConeCylinder D) := by
  change IsOpen (D ×ˢ Set.Ioo (-1 : ℝ) 1) ∧
    Bornology.IsBounded (D ×ˢ Set.Ioo (-1 : ℝ) 1) ∧
    (0 : PParabolic.Space n × ℝ) ∈ frontier (D ×ˢ Set.Ioo (-1 : ℝ) 1)
  have hI : Bornology.IsBounded (Set.Ioo (-1 : ℝ) 1) :=
    (Metric.isBounded_Icc (-1 : ℝ) 1).subset Set.Ioo_subset_Icc_self
  have hopen : IsOpen (D ×ˢ Set.Ioo (-1 : ℝ) 1) := hDo.prod isOpen_Ioo
  have hDcl : (0 : PParabolic.Space n) ∈ closure D := by
    rw [frontier_eq_closure_inter_closure] at hD0
    exact hD0.1
  have htcl : (0 : ℝ) ∈ closure (Set.Ioo (-1 : ℝ) 1) := by
    exact subset_closure (by norm_num)
  have hcl : (0 : PParabolic.Space n × ℝ) ∈ closure (D ×ˢ Set.Ioo (-1 : ℝ) 1) := by
    rw [closure_prod_eq]
    exact ⟨hDcl, htcl⟩
  have hnot : (0 : PParabolic.Space n × ℝ) ∉ D ×ˢ Set.Ioo (-1 : ℝ) 1 := by
    intro h
    have hmem : (0 : PParabolic.Space n) ∈ D ∩ frontier D := ⟨h.1, hD0⟩
    have hempty : D ∩ frontier D = ∅ := hDo.inter_frontier_eq
    rw [hempty] at hmem
    exact hmem.elim
  refine ⟨hopen, hDb.prod hI, ?_⟩
  rw [hopen.frontier_eq]
  exact ⟨hcl, hnot⟩

theorem _root_.PParabolic.Examples.Internal.Examples.flat_bottom_domain_basic {n : ℕ} :
    IsOpen (PParabolic.Examples.initialBottomCylinder (n := n)) ∧
      Bornology.IsBounded (PParabolic.Examples.initialBottomCylinder (n := n)) ∧
      (0 : PParabolic.Space n × ℝ) ∈ frontier (PParabolic.Examples.initialBottomCylinder (n := n)) := by
  change IsOpen (PParabolic.euclideanBall (n := n) 1 ×ˢ Set.Ioo (0 : ℝ) 1) ∧
    Bornology.IsBounded (PParabolic.euclideanBall (n := n) 1 ×ˢ Set.Ioo (0 : ℝ) 1) ∧
    (0 : PParabolic.Space n × ℝ) ∈ frontier (PParabolic.euclideanBall (n := n) 1 ×ˢ Set.Ioo (0 : ℝ) 1)
  have hopen : IsOpen (PParabolic.euclideanBall (n := n) 1 ×ˢ Set.Ioo (0 : ℝ) 1) :=
    PParabolic.Analysis.isOpen_euclideanBall 1 |>.prod isOpen_Ioo
  have hI : Bornology.IsBounded (Set.Ioo (0 : ℝ) 1) :=
    (Metric.isBounded_Icc (0 : ℝ) 1).subset Set.Ioo_subset_Icc_self
  have hclx : (0 : PParabolic.Space n) ∈ closure (PParabolic.euclideanBall (n := n) 1) :=
    subset_closure (by simp [PParabolic.euclideanBall, PParabolic.Analysis.spatialLength_eq_norm])
  have hclt : (0 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    norm_num
  have hcl : (0 : PParabolic.Space n × ℝ) ∈
      closure (PParabolic.euclideanBall (n := n) 1 ×ˢ Set.Ioo (0 : ℝ) 1) := by
    rw [closure_prod_eq]
    exact ⟨hclx, hclt⟩
  have hnot : (0 : PParabolic.Space n × ℝ) ∉
      PParabolic.euclideanBall (n := n) 1 ×ˢ Set.Ioo (0 : ℝ) 1 := by
    simp
  refine ⟨hopen, (PParabolic.Analysis.isBounded_euclideanBall 1).prod hI, ?_⟩
  rw [hopen.frontier_eq]
  exact ⟨hcl, hnot⟩

private theorem flat_cone_angular_estimate {n : ℕ} (r α : ℝ)
    (hr : 0 < r) (hα : 0 < α) (hα2 : α ≤ Real.pi / 2)
    (e x : PParabolic.Space n) (he : PParabolic.spatialLength e = 1)
    (hball : PParabolic.spatialLength (x - (r / 2) • e) ≤ r * Real.sin α / 4) :
    Real.cos α * PParabolic.spatialLength x ≤ PParabolic.Analysis.Internal.spatialPairing x e := by
  let E : PParabolic.HilbertVec n := PParabolic.HilbertVec.ofVec e
  let X : PParabolic.HilbertVec n := PParabolic.HilbertVec.ofVec x
  let c : ℝ := r / 2
  let ρ : ℝ := r * Real.sin α / 4
  let d : PParabolic.HilbertVec n := X - c • E
  let a : ℝ := inner ℝ X E
  let w : PParabolic.HilbertVec n := X - a • E
  have heN : ‖E‖ = 1 := by
    change ‖PParabolic.HilbertVec.ofVec e‖ = 1
    rw [← PParabolic.Analysis.spatialLength_eq_norm]
    exact he
  have hcos : 0 ≤ Real.cos α :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) hα2
  have hsin : 0 < Real.sin α :=
    Real.sin_pos_of_pos_of_lt_pi hα (by nlinarith [Real.pi_pos])
  have hsinle : Real.sin α ≤ 1 := (abs_le.mp (Real.abs_sin_le_one α)).2
  have hcosle : Real.cos α ≤ 1 := (abs_le.mp (Real.abs_cos_le_one α)).2
  have hρle : ρ ≤ r / 4 := by
    dsimp [ρ]
    nlinarith [mul_le_mul_of_nonneg_left hsinle (by positivity : 0 ≤ r)]
  have hball' : ‖d‖ ≤ ρ := by
    have hmap : PParabolic.HilbertVec.ofVec (x - (r / 2) • e) = d := by
      dsimp [d, X, E, c]
    calc
      ‖d‖ = ‖PParabolic.HilbertVec.ofVec (x - (r / 2) • e)‖ := by rw [hmap]
      _ = PParabolic.spatialLength (x - (r / 2) • e) := (PParabolic.Analysis.spatialLength_eq_norm _).symm
      _ ≤ ρ := by simpa [ρ] using hball
  have hdecomp : a = inner ℝ d E + c := by
    dsimp [a, d, X, E, c]
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, heN]
    ring
  have haLower : r / 2 - ρ ≤ a := by
    have hcs := abs_real_inner_le_norm d E
    rw [heN, mul_one] at hcs
    have hlow : -‖d‖ ≤ inner ℝ d E := neg_le_of_abs_le hcs
    dsimp [c] at hdecomp
    linarith [hdecomp, hball']
  have horth : inner ℝ w E = 0 := by
    dsimp [w, a]
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, heN]
    ring
  have hproj : d = w + (inner ℝ d E) • E := by
    have ha' : a - c = inner ℝ d E := by linarith [hdecomp]
    dsimp [d, w, a, c, X, E]
    rw [← ha']
    module
  have hprojOrth : inner ℝ w ((inner ℝ d E) • E) = 0 := by
    rw [real_inner_smul_right, horth, mul_zero]
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero w
    ((inner ℝ d E) • E) hprojOrth
  rw [← hproj] at hpyth
  have hwle : ‖w‖ ≤ ‖d‖ := by
    nlinarith [norm_nonneg w, norm_nonneg d]
  have hwleρ : ‖w‖ ≤ ρ := hwle.trans hball'
  have haPos : 0 < a := by
    have : r / 2 - ρ ≥ r / 4 := by linarith [hρle]
    linarith [haLower, hr]
  have hpair : PParabolic.Analysis.Internal.spatialPairing x e = a := by
    simpa [a, X, E] using (PParabolic.Analysis.Internal.spatialPairing_eq_inner x e)
  by_cases hc : Real.cos α = 0
  · rw [hc]
    simp only [zero_mul]
    linarith [haPos, hpair]
  · have hcpos : 0 < Real.cos α := lt_of_le_of_ne hcos (Ne.symm hc)
    have hsum : Real.cos α + Real.sin α ≤ 2 := by
      linarith [hcosle, hsinle]
    have hgeom : ρ ≤ (Real.sin α / Real.cos α) * (r / 2 - ρ) := by
      have hfactor : 0 ≤ r * Real.sin α / (4 * Real.cos α) := by positivity
      have hleft : ρ = (r * Real.sin α / (4 * Real.cos α)) * Real.cos α := by
        dsimp [ρ]
        field_simp
      have hright : (Real.sin α / Real.cos α) * (r / 2 - ρ) =
          (r * Real.sin α / (4 * Real.cos α)) * (2 - Real.sin α) := by
        dsimp [ρ]
        field_simp
        ring
      calc
        ρ = (r * Real.sin α / (4 * Real.cos α)) * Real.cos α := hleft
        _ ≤ (r * Real.sin α / (4 * Real.cos α)) * (2 - Real.sin α) :=
          mul_le_mul_of_nonneg_left (by linarith) hfactor
        _ = (Real.sin α / Real.cos α) * (r / 2 - ρ) := hright.symm
    have htan : ρ ≤ (Real.sin α / Real.cos α) * a := by
      exact hgeom.trans (mul_le_mul_of_nonneg_left haLower (by positivity))
    have hcw : Real.cos α * ‖w‖ ≤ Real.sin α * a := by
      have htan' : ρ * Real.cos α ≤ Real.sin α * a := by
        have htan'' : ρ ≤ (Real.sin α * a) / Real.cos α := by
          simpa [div_mul_eq_mul_div, mul_comm] using htan
        exact (le_div_iff₀ hcpos).mp htan''
      calc
        Real.cos α * ‖w‖ ≤ Real.cos α * ρ :=
          mul_le_mul_of_nonneg_left hwleρ hcpos.le
        _ = ρ * Real.cos α := by ring
        _ ≤ Real.sin α * a := htan'
    have horthXa : inner ℝ w (a • E) = 0 := by
      rw [real_inner_smul_right, horth, mul_zero]
    have hnormSq := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero w (a • E) horthXa
    have hXdecomp : X = w + a • E := by dsimp [w]; abel
    rw [← hXdecomp] at hnormSq
    have hnormIdentity : ‖X‖ ^ 2 = ‖w‖ ^ 2 + a ^ 2 := by
      simpa [pow_two, norm_smul, Real.norm_eq_abs, abs_of_pos haPos, heN] using hnormSq
    have hcosSq : (Real.cos α * ‖X‖) ^ 2 ≤ a ^ 2 := by
      have hcwSq : (Real.cos α * ‖w‖) ^ 2 ≤ (Real.sin α * a) ^ 2 := by
        exact (sq_le_sq₀ (by positivity) (by positivity)).2 hcw
      calc
        (Real.cos α * ‖X‖) ^ 2 = Real.cos α ^ 2 * ‖X‖ ^ 2 := by ring
        _ = Real.cos α ^ 2 * (‖w‖ ^ 2 + a ^ 2) := by rw [hnormIdentity]
        _ ≤ a ^ 2 := by nlinarith [hcwSq, Real.sin_sq_add_cos_sq α]
    have hfinal : Real.cos α * ‖X‖ ≤ a := by
      have hnonneg : 0 ≤ Real.cos α * ‖X‖ := mul_nonneg hcos (norm_nonneg _)
      nlinarith [hcosSq, sq_nonneg (Real.cos α * ‖X‖ - a)]
    simpa only [X, PParabolic.Analysis.spatialLength_eq_norm, hpair] using hfinal

theorem _root_.PParabolic.Examples.Internal.Examples.flat_cone_ball {n : ℕ} (D : Set (PParabolic.Space n))
    (_hDo : IsOpen D) (_hDb : Bornology.IsBounded D)
    (_hD0 : (0 : PParabolic.Space n) ∈ frontier D)
    (e : PParabolic.Space n) (he : PParabolic.spatialLength e = 1) (α r₀ : ℝ)
    (hα : 0 < α) (hα2 : α ≤ Real.pi / 2) (hr₀ : 0 < r₀)
    (hcone : ∀ x : PParabolic.Space n, PParabolic.spatialLength x < r₀ →
      Real.cos α * PParabolic.spatialLength x ≤ ∑ i, x i * e i → x ∉ D) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ r : ℝ, 0 < r → r ≤ r₁ →
      {x | PParabolic.spatialLength (x - (r / 2) • e) ≤ r * Real.sin α / 4} ⊆
        {x | PParabolic.spatialLength x < r} ∩ Dᶜ := by
  refine ⟨r₀, hr₀, ?_⟩
  intro r hr hrr x hx
  have hρle : r * Real.sin α / 4 ≤ r / 4 := by
    have hs : Real.sin α ≤ 1 := (abs_le.mp (Real.abs_sin_le_one α)).2
    nlinarith [mul_le_mul_of_nonneg_left hs (by linarith : 0 ≤ r)]
  have hxnorm : PParabolic.spatialLength x ≤ r / 2 + r * Real.sin α / 4 := by
    have htri : PParabolic.spatialLength x ≤ PParabolic.spatialLength (x - (r / 2) • e) +
        PParabolic.spatialLength ((r / 2) • e) := by
      rw [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.Analysis.spatialLength_eq_norm, PParabolic.Analysis.spatialLength_eq_norm]
      have hsub : PParabolic.HilbertVec.ofVec (x - (r / 2) • e) =
          PParabolic.HilbertVec.ofVec x - (r / 2) • PParabolic.HilbertVec.ofVec e := by
        simp [PParabolic.HilbertVec.ofVec]
      have hsmul : PParabolic.HilbertVec.ofVec ((r / 2) • e) =
          (r / 2) • PParabolic.HilbertVec.ofVec e := by
        simp [PParabolic.HilbertVec.ofVec]
      rw [hsub, hsmul]
      calc
        ‖PParabolic.HilbertVec.ofVec x‖ =
            ‖(PParabolic.HilbertVec.ofVec x - (r / 2) • PParabolic.HilbertVec.ofVec e) +
              (r / 2) • PParabolic.HilbertVec.ofVec e‖ := by congr 1; abel
        _ ≤ ‖PParabolic.HilbertVec.ofVec x - (r / 2) • PParabolic.HilbertVec.ofVec e‖ +
            ‖(r / 2) • PParabolic.HilbertVec.ofVec e‖ := norm_add_le _ _
    have heN : ‖PParabolic.HilbertVec.ofVec e‖ = 1 := by simpa [PParabolic.Analysis.spatialLength_eq_norm] using he
    have hscl : PParabolic.spatialLength ((r / 2) • e) = r / 2 := by
      rw [PParabolic.Analysis.spatialLength_eq_norm]
      have hsmul : PParabolic.HilbertVec.ofVec ((r / 2) • e) =
          (r / 2) • PParabolic.HilbertVec.ofVec e := by simp [PParabolic.HilbertVec.ofVec]
      rw [hsmul, norm_smul, heN, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : 0 ≤ (r / 2 : ℝ))]
      ring
    change PParabolic.spatialLength (x - (r / 2) • e) ≤ r * Real.sin α / 4 at hx
    linarith [htri, hx, hscl]
  have hxsmall : PParabolic.spatialLength x < r := by linarith [hxnorm, hρle, hr]
  have hangle := Wiener.Examples.flat_cone_angular_estimate r α hr hα hα2 e x he hx
  have hpair : PParabolic.Analysis.Internal.spatialPairing x e = ∑ i, x i * e i := rfl
  have hcone' : Real.cos α * PParabolic.spatialLength x ≤ ∑ i, x i * e i := by simpa [hpair] using hangle
  have hxnot : x ∉ D := hcone x (lt_of_lt_of_le hxsmall (by exact hrr)) hcone'
  exact ⟨hxsmall, hxnot⟩

end Wiener.Examples
end
