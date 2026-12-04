/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

-- MODULE: PParabolic.Examples.PowerDomain.GeometricBounds
public import PParabolic.Examples.PowerDomain.PowerDomain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
namespace Wiener
end Wiener
namespace Wiener.Examples
end Wiener.Examples

public section
noncomputable section

namespace Wiener.Examples
open Wiener Wiener.Sufficiency
open Set
open scoped Topology

/-- The first coordinate unit vector in the spatial coordinates.
-/
@[expose] def _root_.PParabolic.Examples.Internal.Examples.powerDomainFirstUnitVector {n : ℕ} (hn : 2 ≤ n) : PParabolic.Space n :=
  Pi.single ⟨0, lt_of_lt_of_le (by decide : 0 < 2) hn⟩ 1

/-- The closed Euclidean ball of radius `r/8`, centered at `(r/2) e₁`.
-/
@[expose] def _root_.PParabolic.Examples.Internal.Examples.powerDomainOffsetBall {n : ℕ} (hn : 2 ≤ n) (r : ℝ) : Set (PParabolic.Space n) :=
  {x | PParabolic.spatialLength (x - (r / 2) • PParabolic.Examples.Internal.Examples.powerDomainFirstUnitVector hn) ≤ r / 8}

private theorem power_domain_first_unit_length {n : ℕ} (hn : 2 ≤ n) :
    PParabolic.spatialLength (PParabolic.Examples.Internal.Examples.powerDomainFirstUnitVector hn) = 1 := by
  rw [PParabolic.Analysis.spatialLength_eq_norm]
  simp [PParabolic.Examples.Internal.Examples.powerDomainFirstUnitVector, PParabolic.HilbertVec.ofVec]

private theorem power_domain_spatial_add_le {n : ℕ} (x y : PParabolic.Space n) :
    PParabolic.spatialLength (x + y) ≤ PParabolic.spatialLength x + PParabolic.spatialLength y := by
  have hxy : PParabolic.HilbertVec.ofVec (x + y) =
      PParabolic.HilbertVec.ofVec x + PParabolic.HilbertVec.ofVec y := by
    ext i
    rfl
  rw [PParabolic.Analysis.spatialLength_eq_norm, hxy]
  calc
    ‖PParabolic.HilbertVec.ofVec x + PParabolic.HilbertVec.ofVec y‖ ≤
        ‖PParabolic.HilbertVec.ofVec x‖ + ‖PParabolic.HilbertVec.ofVec y‖ := norm_add_le _ _
    _ = PParabolic.spatialLength x + PParabolic.spatialLength y := by
      rw [← PParabolic.Analysis.spatialLength_eq_norm, ← PParabolic.Analysis.spatialLength_eq_norm]

private theorem power_domain_spatial_sub_symm {n : ℕ} (x y : PParabolic.Space n) :
    PParabolic.spatialLength (x - y) = PParabolic.spatialLength (y - x) := by
  rw [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.Analysis.spatialLength_eq_norm]
  have hxy : PParabolic.HilbertVec.ofVec (x - y) = -PParabolic.HilbertVec.ofVec (y - x) := by
    ext i
    simp [PParabolic.HilbertVec.ofVec]
  rw [hxy, norm_neg]

/-- Offset-ball geometry for the power-law domain. It gives the radial bounds,
containment in the open test ball, and inclusion in the intrinsic test set.
-/
theorem _root_.PParabolic.Examples.Internal.Examples.power_domain_offset_ball_in_test_set {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (C β : ℝ) (hC : 0 < C) (hβ : 0 < β)
    (j : ℕ) (_hj : 1 ≤ j) (q : ℝ) (hq : 0 < q)
    (hr : C * (4 * PParabolic.intrinsicTime j) ^ β ≤ PParabolic.intrinsicRadius p j q hq / 4) :
    let r := PParabolic.intrinsicRadius p j q hq
    (∀ x ∈ PParabolic.Examples.Internal.Examples.powerDomainOffsetBall hn r,
      3 * r / 8 ≤ PParabolic.spatialLength x ∧ PParabolic.spatialLength x ≤ 5 * r / 8) ∧
    PParabolic.Examples.Internal.Examples.powerDomainOffsetBall hn r ⊆ PParabolic.euclideanBall r ∧
    PParabolic.Examples.Internal.Examples.powerDomainOffsetBall hn r ×ˢ Icc (-4 * PParabolic.intrinsicTime j) (-2 * PParabolic.intrinsicTime j) ⊆
      (PParabolic.Examples.powerDomain (n := n) C β)ᶜ ∩
        (closure (PParabolic.euclideanBall r) ×ˢ Icc (-4 * PParabolic.intrinsicTime j) (-2 * PParabolic.intrinsicTime j)) := by
  let r : ℝ := PParabolic.intrinsicRadius p j q hq
  let e₁ : PParabolic.Space n := PParabolic.Examples.Internal.Examples.powerDomainFirstUnitVector hn
  let center : PParabolic.Space n := (r / 2) • e₁
  have hs : 0 < PParabolic.intrinsicTime j := (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j q hq).1
  have hrpos : 0 < r := (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j q hq).2.1
  have he₁ : PParabolic.spatialLength e₁ = 1 := Wiener.Examples.power_domain_first_unit_length hn
  have hcenter : PParabolic.spatialLength center = r / 2 := by
    rw [PParabolic.Analysis.spatialLength_eq_norm]
    change ‖PParabolic.HilbertVec.ofVecL n ((r / 2) • e₁)‖ = r / 2
    rw [map_smul, norm_smul, PParabolic.HilbertVec.ofVecL_apply,
      ← PParabolic.Analysis.spatialLength_eq_norm e₁, he₁]
    rw [Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity : 0 ≤ r / 2)]
    ring
  have hball_bounds (x : PParabolic.Space n) (hx : x ∈ PParabolic.Examples.Internal.Examples.powerDomainOffsetBall hn r) :
      3 * r / 8 ≤ PParabolic.spatialLength x ∧ PParabolic.spatialLength x ≤ 5 * r / 8 := by
    change PParabolic.spatialLength (x - center) ≤ r / 8 at hx
    have hxsum : x = (x - center) + center := by abel
    have hupper := Wiener.Examples.power_domain_spatial_add_le (x - center) center
    rw [← hxsum] at hupper
    have hlow := Wiener.Examples.power_domain_spatial_add_le (center - x) x
    have hcentersum : center = (center - x) + x := by abel
    rw [← hcentersum, Wiener.Examples.power_domain_spatial_sub_symm center x] at hlow
    constructor <;> rw [hcenter] at * <;> nlinarith
  have hopenball : PParabolic.Examples.Internal.Examples.powerDomainOffsetBall hn r ⊆ PParabolic.euclideanBall r := by
    intro x hx
    change PParabolic.spatialLength x < r
    have hx' := hball_bounds x hx
    exact lt_of_le_of_lt hx'.2 (by nlinarith [hrpos])
  have htest : PParabolic.Examples.Internal.Examples.powerDomainOffsetBall hn r ×ˢ
      Icc (-4 * PParabolic.intrinsicTime j) (-2 * PParabolic.intrinsicTime j) ⊆ (PParabolic.Examples.powerDomain (n := n) C β)ᶜ := by
    intro z hz
    rcases hz with ⟨hx, ht⟩
    change z.2 ∈ Icc (-4 * PParabolic.intrinsicTime j) (-2 * PParabolic.intrinsicTime j) at ht
    have hxlower := (hball_bounds z.1 hx).1
    have hminuspos : 0 < -z.2 := by nlinarith [hs, ht.2]
    have hminusle : -z.2 ≤ 4 * PParabolic.intrinsicTime j := by linarith [ht.1]
    have hpow : (-z.2) ^ β ≤ (4 * PParabolic.intrinsicTime j) ^ β :=
      Real.rpow_le_rpow (le_of_lt hminuspos) hminusle hβ.le
    have hdom : z ∉ PParabolic.Examples.powerDomain (n := n) C β := by
      intro hmem
      rcases hmem with ⟨hspace, _, _⟩
      have hspaceUpper : PParabolic.spatialLength z.1 < r / 4 := by
        calc
          PParabolic.spatialLength z.1 < C * (-z.2) ^ β := hspace
          _ ≤ C * (4 * PParabolic.intrinsicTime j) ^ β := mul_le_mul_of_nonneg_left hpow hC.le
          _ ≤ r / 4 := hr
      have hrmargin : r / 4 < 3 * r / 8 := by nlinarith [hrpos]
      linarith
    exact hdom
  refine ⟨hball_bounds, hopenball, ?_⟩
  intro z hz
  rcases hz with ⟨hx, ht⟩
  exact ⟨htest ⟨hx, ht⟩, ⟨subset_closure (hopenball hx), ht⟩⟩

private theorem power_domain_cutoff_base_identity
    (p C β s : ℝ) (_hp2 : p < 2) (hC : 0 < C) (hs : 0 < s) :
    (((C ^ p * 2 ^ (p * β)) ^ (-1 / (2 - p))) *
      s ^ ((1 - p * β) / (2 - p))) ^ (p - 2) * s =
        (C * (2 * s) ^ β) ^ p := by
  let c2 : ℝ := (C ^ p * 2 ^ (p * β)) ^ (-1 / (2 - p))
  let α : ℝ := (1 - p * β) / (2 - p)
  have hu : 0 < C ^ p * 2 ^ (p * β) :=
    mul_pos (Real.rpow_pos_of_pos hC _) (Real.rpow_pos_of_pos (by norm_num) _)
  have hc2pos : 0 < c2 := Real.rpow_pos_of_pos hu _
  have hexp : (-1 / (2 - p)) * (p - 2) = 1 := by
    field_simp [ne_of_gt (by linarith : 0 < 2 - p)]
    ring_nf
  have hc2pow : c2 ^ (p - 2) = C ^ p * 2 ^ (p * β) := by
    dsimp [c2]
    rw [← Real.rpow_mul hu.le, hexp, Real.rpow_one]
  have halpha : α * (p - 2) = p * β - 1 := by
    dsimp [α]
    field_simp [ne_of_gt (by linarith : 0 < 2 - p)]
    ring_nf
  have hleft :
      (c2 * s ^ α) ^ (p - 2) * s = c2 ^ (p - 2) * s ^ (α * (p - 2) + 1) := by
    calc
      (c2 * s ^ α) ^ (p - 2) * s =
          c2 ^ (p - 2) * (s ^ (α * (p - 2)) * s) := by
        rw [Real.mul_rpow hc2pos.le (Real.rpow_nonneg hs.le α),
          ← Real.rpow_mul hs.le α (p - 2)]
        ring
      _ = c2 ^ (p - 2) * s ^ (α * (p - 2) + 1) := by
        rw [← Real.rpow_add_one hs.ne' (α * (p - 2))]
  have hright :
      (C * (2 * s) ^ β) ^ p = C ^ p * 2 ^ (p * β) * s ^ (p * β) := by
    calc
      (C * (2 * s) ^ β) ^ p = C ^ p * ((2 * s) ^ β) ^ p := by
        rw [Real.mul_rpow hC.le (Real.rpow_nonneg (by positivity) β)]
      _ = C ^ p * (2 * s) ^ (β * p) := by
        rw [Real.rpow_mul (by positivity : 0 ≤ 2 * s)]
      _ = C ^ p * (2 ^ (p * β) * s ^ (p * β)) := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hs.le,
          show β * p = p * β by ring]
      _ = C ^ p * 2 ^ (p * β) * s ^ (p * β) := by ring
  calc
    (c2 * s ^ α) ^ (p - 2) * s = c2 ^ (p - 2) * s ^ (α * (p - 2) + 1) := hleft
    _ = C ^ p * 2 ^ (p * β) * s ^ (p * β) := by
      rw [hc2pow, halpha]
      congr 2
      ring
    _ = (C * (2 * s) ^ β) ^ p := hright.symm

private theorem power_domain_singular_radius_cutoff
    {n : ℕ} (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2)
    (C β : ℝ) (hC : 0 < C) (_hβ : 0 < β) (j : ℕ)
    (q : ℝ) (hq : 0 < q)
    (hqcut : (C ^ p.val * 2 ^ (p.val * β)) ^ (-1 / (2 - p.val)) *
        PParabolic.intrinsicTime j ^ ((1 - p.val * β) / (2 - p.val)) < q) :
    PParabolic.intrinsicRadius p j q hq < C * (2 * PParabolic.intrinsicTime j) ^ β := by
  let s : ℝ := PParabolic.intrinsicTime j
  let α : ℝ := (1 - p.val * β) / (2 - p.val)
  let c2 : ℝ := (C ^ p.val * 2 ^ (p.val * β)) ^ (-1 / (2 - p.val))
  let b : ℝ := c2 * s ^ α
  have hs : 0 < s := (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j q hq).1
  have hc2 : 0 < c2 := by
    dsimp [c2]
    exact Real.rpow_pos_of_pos
      (mul_pos (Real.rpow_pos_of_pos hC _) (Real.rpow_pos_of_pos (by norm_num) _)) _
  have hb : 0 < b := mul_pos hc2 (Real.rpow_pos_of_pos hs _)
  have hcut : b < q := by simpa [b, c2, α, s] using hqcut
  have hqpow : q ^ (p.val - 2) < b ^ (p.val - 2) :=
    Real.rpow_lt_rpow_of_neg hb hcut (sub_neg.mpr hp.2)
  have hbase : q ^ (p.val - 2) * s < (C * (2 * s) ^ β) ^ p.val := by
    calc
      q ^ (p.val - 2) * s < b ^ (p.val - 2) * s :=
        mul_lt_mul_of_pos_right hqpow hs
      _ = (C * (2 * s) ^ β) ^ p.val := by
        dsimp [b, c2, α]
        exact power_domain_cutoff_base_identity p.val C β s hp.2 hC hs
  have htarget : 0 < C * (2 * s) ^ β :=
    mul_pos hC (Real.rpow_pos_of_pos (by positivity) β)
  have hroot : ((C * (2 * s) ^ β) ^ p.val) ^ (1 / p.val) =
      C * (2 * s) ^ β := by
    rw [← Real.rpow_mul htarget.le]
    have hpone : p.val * (1 / p.val) = 1 := by field_simp [p.pos.ne']
    rw [hpone, Real.rpow_one]
  change (q ^ (p.val - 2) * s) ^ (1 / p.val) < C * (2 * s) ^ β
  calc
    (q ^ (p.val - 2) * s) ^ (1 / p.val) <
        ((C * (2 * s) ^ β) ^ p.val) ^ (1 / p.val) :=
      Real.rpow_lt_rpow (by positivity) hbase (one_div_pos.mpr p.pos)
    _ = C * (2 * s) ^ β := hroot

theorem _root_.PParabolic.Examples.Internal.Examples.singular_power_upper_bound {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2)
    (C β : ℝ) (hC : 0 < C) (hβ : 0 < β) :
    let c2 : ℝ := (C ^ p.val * 2 ^ (p.val * β)) ^ (-1 / (2 - p.val))
    ∀ (T : PParabolic.IntrinsicData n p), T.theta = PParabolic.Examples.powerDomain (n := n) C β →
    ∀ (a : ℝ) (ha : 0 < a) (j : ℕ) (_hj : 3 ≤ j),
      (∀ q : ℝ, ∀ hq : 0 < q,
        c2 * PParabolic.intrinsicTime j ^ ((1 - p.val * β) / (2 - p.val)) < q →
          PParabolic.intrinsicRadius p j q hq < C * (2 * PParabolic.intrinsicTime j) ^ β) ∧
      (∀ q : ℝ,
        q ∈ PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p (Or.inl hp) T a ha j →
          q ≤ c2 * PParabolic.intrinsicTime j ^ ((1 - p.val * β) / (2 - p.val))) ∧
      PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl hp) T a ha j ≤
        min a (c2 * PParabolic.intrinsicTime j ^ ((1 - p.val * β) / (2 - p.val))) := by
  dsimp only
  intro T hT a ha j _hj
  let α : ℝ := (1 - p.val * β) / (2 - p.val)
  let c2 : ℝ := (C ^ p.val * 2 ^ (p.val * β)) ^ (-1 / (2 - p.val))
  let b : ℝ := c2 * PParabolic.intrinsicTime j ^ α
  have hs : 0 < PParabolic.intrinsicTime j := by
    dsimp [PParabolic.intrinsicTime]
    positivity
  have hc2 : 0 < c2 := by
    dsimp [c2]
    exact Real.rpow_pos_of_pos
      (mul_pos (Real.rpow_pos_of_pos hC _) (Real.rpow_pos_of_pos (by norm_num) _)) _
  have hb : 0 < b := mul_pos hc2 (Real.rpow_pos_of_pos hs _)
  have hrad (q : ℝ) (hq : 0 < q) (hqb : b < q) :
      PParabolic.intrinsicRadius p j q hq < C * (2 * PParabolic.intrinsicTime j) ^ β := by
    apply Wiener.Examples.power_domain_singular_radius_cutoff p hp C β hC hβ j q hq
    simpa [b, c2, α] using hqb
  have hqbound (q : ℝ) (hq : 0 < q) (hqa : q ≤ a)
      (hqmem : q ∈ PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p (Or.inl hp) T a ha j) : q ≤ b := by
    by_contra hnot
    have hqb : b < q := lt_of_not_ge hnot
    have hradq := hrad q hq hqb
    have hempty := PParabolic.Examples.Internal.Examples.power_domain_test_set_empty hn p (Or.inl hp) C β hC hβ T hT
      j _hj q hq hradq a ha hqa
    exact hempty.2.2.2 hqmem
  have hqclaim : ∀ q : ℝ,
      q ∈ PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p (Or.inl hp) T a ha j → q ≤ b := by
    intro q hqmem
    have hq' := hqmem
    simp only [PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet, Set.mem_ofPred_eq] at hq'
    rcases hq' with ⟨_, hq, hqa, _⟩
    exact hqbound q hq hqa hqmem
  have homega : PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl hp) T a ha j ≤ min a b := by
    let A := PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p (Or.inl hp) T a ha j
    change sSup (A ∪ {0}) ≤ min a b
    apply csSup_le (s := A ∪ {0}) ⟨0, Or.inr (Set.mem_singleton 0)⟩
    intro x hx
    rcases hx with hx | hx
    · have hx' := hx
      change x ∈ PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p (Or.inl hp) T a ha j at hx'
      simp only [PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet, Set.mem_ofPred_eq] at hx'
      rcases hx' with ⟨_, hxpos, hxa, _⟩
      exact le_min hxa (hqclaim x hx)
    · simp only [Set.mem_singleton_iff] at hx
      subst x
      exact le_min ha.le hb.le
  refine ⟨?_, ?_, ?_⟩
  · intro q hq hqb
    exact hrad q hq (by simpa [b, c2, α] using hqb)
  · exact hqclaim
  · simpa [b, c2, α] using homega

private theorem power_domain_critical_ball_inclusion {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 < p.val ∧ p.val < n) (C : ℝ) (hC : 0 < C)
    (hC4 : C * 4 ^ (1 / p.val) ≤ 1 / 4) :
    ∀ j : ℕ, 3 ≤ j →
      let r := PParabolic.intrinsicRadius p j 1 (by norm_num : 0 < (1 : ℝ))
      r = PParabolic.intrinsicTime j ^ (1 / p.val) ∧
      (∀ t ∈ Icc (-4 * PParabolic.intrinsicTime j) (-2 * PParabolic.intrinsicTime j),
        C * (-t) ^ (1 / p.val) ≤ C * (4 * PParabolic.intrinsicTime j) ^ (1 / p.val) ∧
        C * (4 * PParabolic.intrinsicTime j) ^ (1 / p.val) ≤ r / 4) ∧
      (∀ x ∈ PParabolic.Examples.Internal.Examples.powerDomainOffsetBall hn r,
        3 * r / 8 ≤ PParabolic.spatialLength x ∧ PParabolic.spatialLength x ≤ 5 * r / 8) ∧
      PParabolic.Examples.Internal.Examples.powerDomainOffsetBall hn r ⊆ PParabolic.euclideanBall r ∧
      PParabolic.Examples.Internal.Examples.powerDomainOffsetBall hn r ×ˢ Icc (-4 * PParabolic.intrinsicTime j) (-2 * PParabolic.intrinsicTime j) ⊆
        (PParabolic.Examples.powerDomain (n := n) C (1 / p.val))ᶜ ∩
          (closure (PParabolic.euclideanBall r) ×ˢ Icc (-4 * PParabolic.intrinsicTime j) (-2 * PParabolic.intrinsicTime j)) := by
  intro j hj
  let s : ℝ := PParabolic.intrinsicTime j
  let γ : ℝ := 1 / p.val
  let r : ℝ := PParabolic.intrinsicRadius p j 1 (by norm_num : 0 < (1 : ℝ))
  have hs : 0 < s := by
    dsimp [s, PParabolic.intrinsicTime]
    positivity
  have hγ : 0 < γ := div_pos one_pos (lt_trans (by norm_num) hp.1)
  have hr : r = s ^ γ := by
    dsimp [r, s, γ, PParabolic.intrinsicRadius]
    simp
  have hfour : (4 * s) ^ γ = 4 ^ γ * s ^ γ :=
    Real.mul_rpow (by norm_num) hs.le
  have hradius : C * (4 * s) ^ γ ≤ r / 4 := by
    calc
      C * (4 * s) ^ γ = (C * 4 ^ γ) * s ^ γ := by rw [hfour]; ring
      _ ≤ (1 / 4) * s ^ γ :=
        mul_le_mul_of_nonneg_right hC4 (Real.rpow_nonneg hs.le γ)
      _ = r / 4 := by rw [← hr]; ring
  have hradius' : C * (4 * PParabolic.intrinsicTime j) ^ γ ≤
      PParabolic.intrinsicRadius p j 1 (by norm_num : 0 < (1 : ℝ)) / 4 := by
    simpa only [s, r, PParabolic.intrinsicRadius] using hradius
  have hspatial : ∀ t ∈ Icc (-4 * s) (-2 * s),
      C * (-t) ^ γ ≤ C * (4 * s) ^ γ ∧ C * (4 * s) ^ γ ≤ r / 4 := by
    intro t ht
    have hminuspos : 0 < -t := by nlinarith [hs, ht.2]
    have hminusle : -t ≤ 4 * s := by linarith [ht.1]
    have hpow : (-t) ^ γ ≤ (4 * s) ^ γ :=
      Real.rpow_le_rpow (le_of_lt hminuspos) hminusle hγ.le
    exact ⟨mul_le_mul_of_nonneg_left hpow hC.le, hradius⟩
  have hoffset := PParabolic.Examples.Internal.Examples.power_domain_offset_ball_in_test_set hn p C γ hC
    (one_div_pos.mpr p.pos) j (le_trans (by norm_num) hj) 1
    (by norm_num : 0 < (1 : ℝ)) (by simpa only [γ] using hradius')
  rcases hoffset with ⟨hbounds, hball, htest⟩
  exact ⟨by simpa [s, γ] using hr, by simpa [s, γ] using hspatial,
    hbounds, hball, htest⟩

end Wiener.Examples
