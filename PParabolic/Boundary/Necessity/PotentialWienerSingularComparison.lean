/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.PotentialWienerDefinitions
public import PParabolic.Boundary.Necessity.PotentialDomainOrder
public import PParabolic.Boundary.Necessity.PotentialSharedConstants
import PParabolic.Boundary.Necessity.PotentialSingularPenaltyLimit
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set Wiener Wiener.Sufficiency Wiener.Necessity
open scoped BigOperators
namespace Wiener.Necessity

private theorem potential_singular_cutoff_formula (p : PParabolic.Exponent) (hp : p.val < 2) (j : ℕ) :
    (((64 : ℝ) ^ p.val * PParabolic.intrinsicTime j / (PParabolic.potentialScale p j) ^ p.val) ^ (1 / (2-p.val))) = (64 : ℝ) ^ (p.val / (2-p.val)) *
      (2 : ℝ) ^ (-(j : ℝ) / (2*(2-p.val))) := by
  have hd : 0 < 2-p.val := sub_pos.mpr hp
  have hs : 0 < PParabolic.intrinsicTime j := by unfold PParabolic.intrinsicTime; positivity
  have hR := PParabolic.Boundary.Necessity.potentialScale_pos p j
  have h64 : (0 : ℝ) < 64 := by norm_num
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hL : 0 < (((64 : ℝ) ^ p.val * PParabolic.intrinsicTime j / (PParabolic.potentialScale p j) ^ p.val) ^ (1 / (2-p.val))) := by positivity
  have hRight : 0 < (64 : ℝ) ^ (p.val / (2-p.val)) *
      (2 : ℝ) ^ (-(j : ℝ) / (2*(2-p.val))) := by positivity
  apply Real.log_injOn_pos hL hRight
  rw [Real.log_rpow (by positivity),
    Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) hs.ne',
    Real.log_rpow h64, Real.log_rpow hR, Real.log_mul (by positivity) (by positivity),
    Real.log_rpow h64, Real.log_rpow h2]
  have hlogR : Real.log (PParabolic.potentialScale p j) = (1/(2*p.val)) * Real.log (PParabolic.intrinsicTime j) := by
    unfold PParabolic.potentialScale
    rw [Real.log_rpow hs]
  rw [hlogR]
  have hlogs : Real.log (PParabolic.intrinsicTime j) = -(j : ℝ) * Real.log 2 := by
    unfold PParabolic.intrinsicTime
    rw [Real.log_pow, Real.log_inv]
    ring
  rw [hlogs]
  have hp0 : p.val ≠ 0 := p.pos.ne'
  have hd0 : 2-p.val ≠ 0 := hd.ne'
  field_simp; ring

private theorem potential_singular_cutoff_summable (p : PParabolic.Exponent) (hp : p.val < 2) :
    Summable ((fun j : ℕ => (((64 : ℝ) ^ p.val * PParabolic.intrinsicTime j / (PParabolic.potentialScale p j) ^ p.val) ^ (1 / (2-p.val))))) := by
  have hd : 0 < 2*(2-p.val) := by linarith
  have hgeo : Summable (fun j : ℕ => (2 : ℝ) ^ (-(j : ℝ) / (2*(2-p.val)))) := by
    apply (summable_nat_add_iff 1).1
    simpa only [Nat.mul_one] using (PParabolic.Analysis.Internal.Selection.dyadic_source_series _ hd 1 (by omega)).1
  have h := hgeo.mul_left ((64 : ℝ) ^ (p.val / (2-p.val)))
  simpa only [← potential_singular_cutoff_formula p hp] using h

private theorem potential_singular_cutoff_power (p : PParabolic.Exponent) (hp : p.val < 2) (j : ℕ) :
    (((64 : ℝ) ^ p.val * PParabolic.intrinsicTime j / (PParabolic.potentialScale p j) ^ p.val) ^ (1 / (2-p.val))) ^ (2-p.val) =
      (64 : ℝ) ^ p.val * PParabolic.intrinsicTime j / (PParabolic.potentialScale p j) ^ p.val := by
  have hd : 0 < 2-p.val := by linarith
  have hs : 0 < PParabolic.intrinsicTime j := by unfold PParabolic.intrinsicTime; positivity
  have hR := PParabolic.Boundary.Necessity.potentialScale_pos p j
  rw [← Real.rpow_mul (by positivity), show (1 / (2-p.val)) * (2-p.val) = 1 by field_simp,
    Real.rpow_one]

private theorem potential_singular_radius_bound (p : PParabolic.Exponent) (hp : p.val < 2)
    (j : ℕ) (q : ℝ) (hq : 0 < q) (hδ : (((64 : ℝ) ^ p.val * PParabolic.intrinsicTime j / (PParabolic.potentialScale p j) ^ p.val) ^ (1 / (2-p.val))) ≤ q) :
    PParabolic.intrinsicRadius p j q hq ^ p.val = PParabolic.intrinsicTime j / q ^ (2-p.val) ∧
    PParabolic.intrinsicRadius p j q hq ^ p.val ≤
      (PParabolic.potentialScale p j) ^ p.val / (64 : ℝ) ^ p.val := by
  have hd : 0 < 2-p.val := by linarith
  have hs : 0 < PParabolic.intrinsicTime j := by unfold PParabolic.intrinsicTime; positivity
  have hR := PParabolic.Boundary.Necessity.potentialScale_pos p j
  have hδpos : 0 < (((64 : ℝ) ^ p.val * PParabolic.intrinsicTime j / (PParabolic.potentialScale p j) ^ p.val) ^ (1 / (2-p.val))) := by
    positivity
  have hqpow : 0 < q ^ (2-p.val) := by positivity
  have hRpow : 0 < PParabolic.potentialScale p j ^ p.val := by positivity
  have h64pow : 0 < (64 : ℝ) ^ p.val := by positivity
  have hscale := (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j q hq).2.2
  have hidentity : PParabolic.intrinsicRadius p j q hq ^ p.val =
      PParabolic.intrinsicTime j / q ^ (2-p.val) := by
    apply (eq_div_iff hqpow.ne').2
    nlinarith [hscale]
  refine ⟨hidentity, ?_⟩
  rw [hidentity]
  have hpow := Real.rpow_le_rpow hδpos.le hδ hd.le
  rw [potential_singular_cutoff_power p hp j] at hpow
  apply (div_le_div_iff₀ hqpow h64pow).2
  have hx : (64 : ℝ) ^ p.val * PParabolic.intrinsicTime j ≤
      q ^ (2-p.val) * PParabolic.potentialScale p j ^ p.val := by
    exact (div_le_iff₀ hRpow).1 hpow
  nlinarith

private theorem potential_test_set_product {n : ℕ} (p : PParabolic.Exponent)
    (Θ : Set (PParabolic.Space n × ℝ)) (j : ℕ) :
    PParabolic.potentialTestSet p Θ j = Θᶜ ∩
      (closure (PParabolic.euclideanBall (PParabolic.potentialScale p j)) ×ˢ
        Icc (-4 * PParabolic.intrinsicTime j) (-2 * PParabolic.intrinsicTime j)) := by
  have hs : 0 < PParabolic.intrinsicTime j := by unfold PParabolic.intrinsicTime; positivity
  unfold PParabolic.potentialTestSet
  rw [closure_prod_eq, closure_Ioo (by linarith :
    -2 * PParabolic.intrinsicTime j - 2 * PParabolic.intrinsicTime j ≠ -2 * PParabolic.intrinsicTime j)]
  congr 2; congr 1; ring

private theorem intrinsic_compact_subset_potential {n : ℕ} {p : PParabolic.Exponent}
    (T : PParabolic.IntrinsicData n p) (j : ℕ) (q : ℝ) (hq : 0 < q)
    (hr : PParabolic.intrinsicRadius p j q hq ≤ PParabolic.potentialScale p j) :
    PParabolic.intrinsicTestSet T j q hq ⊆ PParabolic.potentialTestSet p T.theta j := by
  rw [potential_test_set_product]
  intro z hz
  refine ⟨hz.1, ?_, hz.2.2⟩
  exact closure_mono (fun x hx => lt_of_lt_of_le hx hr) hz.2.1

private theorem potential_singular_cutoff_source {n : ℕ} (p : PParabolic.Exponent) (hp : p.val < 2)
    (T : PParabolic.IntrinsicData n p) :
    (∀ j, (((64 : ℝ) ^ p.val * PParabolic.intrinsicTime j / (PParabolic.potentialScale p j) ^ p.val) ^ (1 / (2-p.val))) = (64 : ℝ) ^ (p.val / (2-p.val)) *
      (2 : ℝ) ^ (-(j : ℝ) / (2*(2-p.val))) ∧ 0 < (((64 : ℝ) ^ p.val * PParabolic.intrinsicTime j / (PParabolic.potentialScale p j) ^ p.val) ^ (1 / (2-p.val)))) ∧
    Summable ((fun j : ℕ => (((64 : ℝ) ^ p.val * PParabolic.intrinsicTime j / (PParabolic.potentialScale p j) ^ p.val) ^ (1 / (2-p.val))))) ∧
    ∀ j q (hq : 0 < q), (((64 : ℝ) ^ p.val * PParabolic.intrinsicTime j / (PParabolic.potentialScale p j) ^ p.val) ^ (1 / (2-p.val))) ≤ q →
      let r := PParabolic.intrinsicRadius p j q hq
      r ^ p.val = PParabolic.intrinsicTime j / q ^ (2-p.val) ∧
      r ^ p.val ≤ (PParabolic.potentialScale p j) ^ p.val / (64 : ℝ) ^ p.val ∧
      PParabolic.intrinsicTestSet T j q hq ⊆ PParabolic.potentialTestSet p T.theta j ∧
      PParabolic.euclideanBall (n := n) (64*r) ⊆ PParabolic.euclideanBall (PParabolic.potentialScale p j) := by
  refine ⟨?_, potential_singular_cutoff_summable p hp, ?_⟩
  · intro j
    refine ⟨potential_singular_cutoff_formula p hp j, ?_⟩
    have hs : 0 < PParabolic.intrinsicTime j := by unfold PParabolic.intrinsicTime; positivity
    have hR := PParabolic.Boundary.Necessity.potentialScale_pos p j
    positivity
  · intro j q hq hδ
    dsimp only
    have hr := (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j q hq).2.1
    have hR := PParabolic.Boundary.Necessity.potentialScale_pos p j
    have h64 : 0 < (64 : ℝ) ^ p.val := by positivity
    obtain ⟨hi, hb⟩ := potential_singular_radius_bound p hp j q hq hδ
    have hmul : (64 * PParabolic.intrinsicRadius p j q hq) ^ p.val ≤
        (PParabolic.potentialScale p j) ^ p.val := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 64) hr.le]
      simpa only [mul_comm] using (le_div_iff₀ h64).1 hb
    have hrad : 64 * PParabolic.intrinsicRadius p j q hq ≤ PParabolic.potentialScale p j :=
      (Real.rpow_le_rpow_iff (by positivity) hR.le p.pos).1 hmul
    have hrad' : PParabolic.intrinsicRadius p j q hq ≤ PParabolic.potentialScale p j := by
      linarith
    refine ⟨hi, hb, intrinsic_compact_subset_potential T j q hq hrad', ?_⟩
    intro x hx
    exact lt_of_lt_of_le hx hrad

end Wiener.Necessity
namespace Wiener.Sufficiency
open Set Wiener Wiener.Capacity Wiener.Comparison
private theorem parametric_selected_admissible_reception {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (T : PParabolic.IntrinsicData n p) (L Cstar : ℝ) (hscale : T.scale = L)
    (hthreshold : T.threshold = Cstar) (c₀ η : ℝ)
    (hrec : ∀ (q R : ℝ) (hq : 0 < q) (hR : 0 < R),
        let s := q ^ (2-p.val) * R ^ p.val
        ∀ (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K),
          K ⊆ closure (PParabolic.euclideanBall R ×ˢ Ioo (-4*s) (-2*s)) →
        ∀ (a : ℝ) (ha : 0 < a),
        ∃ hKQ : K ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (8*L*R)) (-5*s) s,
        let cd : PParabolic.CapacityDatum n :=
          { radius := 8*L*R, bottom := -5*s, top := s, height := a, compactSet := K,
            radius_pos := by
              have _hLpos : 0 < L := by linarith [T.four_lt_scale, hscale]
              positivity
            bottom_lt_top := by
              have hspos : 0 < s := by dsimp [s]; positivity
              linarith
            height_pos := ha, isCompact := hK, subset := hKQ }
        Cstar * (q*R^n) < (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp cd).toReal →
        (2 < p.val → ∀ x ∈ PParabolic.euclideanBall (L*R), ∀ t ∈ Icc (-s) (s/2),
          ∃ hz : (x,t) ∈ PParabolic.Capacity.cylinder cd,
            (q : EReal) ≤ PParabolic.capacitaryPotential p cd ⟨(x,t),hz⟩) ∧
        (p.val < 2 → ∀ x ∈ PParabolic.euclideanBall R, ∀ t ∈ Icc (-η*s) (η*s),
          ∃ hz : (x,t) ∈ PParabolic.Capacity.cylinder cd,
            (c₀*q : EReal) ≤ PParabolic.capacitaryPotential p cd ⟨(x,t),hz⟩))
    (a : ℝ) (ha : 0 < a) (j : ℕ) (q : ℝ) (hq : 0 < q)
    (hmem : q ∈ PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p hp T a ha j) :
    let R := PParabolic.intrinsicRadius p j q hq
    let d := PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j q hq
    (2 < p.val → ∀ x ∈ PParabolic.euclideanBall (T.scale*R), ∀ t ∈ Icc (-PParabolic.intrinsicTime j) (PParabolic.intrinsicTime j/2),
      ∃ hz : (x,t) ∈ PParabolic.Capacity.cylinder d, (q : EReal) ≤ PParabolic.capacitaryPotential p d ⟨(x,t),hz⟩) ∧
    (p.val < 2 → ∀ x ∈ PParabolic.euclideanBall R, ∀ t ∈ Icc (-η*PParabolic.intrinsicTime j) (η*PParabolic.intrinsicTime j),
      ∃ hz : (x,t) ∈ PParabolic.Capacity.cylinder d, (c₀*q : EReal) ≤ PParabolic.capacitaryPotential p d ⟨(x,t),hz⟩) := by
  let R := PParabolic.intrinsicRadius p j q hq
  have ht := PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j q hq
  have hK := (PParabolic.Equation.Internal.Sufficiency.intrinsic_compact_geometry T j q hq).2.2.1
  have hKsource : PParabolic.intrinsicTestSet T j q hq ⊆
      closure (PParabolic.euclideanBall R ×ˢ Ioo (-4*PParabolic.intrinsicTime j) (-2*PParabolic.intrinsicTime j)) := by
    rw [closure_prod_eq, closure_Ioo (by linarith [ht.1] : -4*PParabolic.intrinsicTime j < -2*PParabolic.intrinsicTime j).ne]
    intro z hz
    exact hz.2
  have hrec' := hrec q R hq ht.2.1
  dsimp only at hrec'
  have hs : q ^ (2-p.val) * R ^ p.val = PParabolic.intrinsicTime j := ht.2.2
  simp only [hs] at hrec'
  obtain ⟨hKQ,hrecK⟩ := hrec' (PParabolic.intrinsicTestSet T j q hq) hK hKsource a ha
  have hthreshold_1 : T.threshold * (q * R^n) <
      (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp (PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j q hq)).toReal := by
    have hm := hmem.2.2.2
    change T.threshold * q * R^n < _ at hm
    simpa only [PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity,PParabolic.Capacity.Internal.Legacy.Sufficiency.capc_a, mul_assoc] using hm
  let D : PParabolic.CapacityDatum n :=
    { radius := 8*L*R, bottom := -5*PParabolic.intrinsicTime j, top := PParabolic.intrinsicTime j,
      height := a, compactSet := PParabolic.intrinsicTestSet T j q hq,
      radius_pos := by
        have _hLpos : 0 < L := by linarith [T.four_lt_scale, hscale]
        have _hRpos : 0 < R := ht.2.1
        positivity
      bottom_lt_top := by linarith [ht.1],
      height_pos := ha, isCompact := hK, subset := hKQ }
  have hD : D = PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j q hq := by
    simp only [D,PParabolic.Capacity.Sufficiency.intrinsicCapacityData,R,hscale]
  have hbranch := hrecK (by
    change Cstar * (q * R^n) < (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp D).toReal
    rw [hD, ← hthreshold]
    exact hthreshold_1)
  constructor
  · intro hp2 x hx t htime
    obtain ⟨hz,hval⟩ := hbranch.1 hp2 x (by simpa only [hscale, R] using hx) t htime
    refine ⟨?_,?_⟩
    · simpa only [PParabolic.Capacity.cylinder, PParabolic.Capacity.Sufficiency.intrinsicCapacityData, R, hscale] using hz
    · simpa only [PParabolic.capacitaryPotential, PParabolic.Capacity.obstacle, PParabolic.Capacity.Sufficiency.intrinsicCapacityData, R, ht.2.2, hscale] using hval
  · intro hp2 x hx t htime
    obtain ⟨hz,hval⟩ := hbranch.2 hp2 x hx t htime
    refine ⟨?_,?_⟩
    · simpa only [PParabolic.Capacity.cylinder, PParabolic.Capacity.Sufficiency.intrinsicCapacityData, R, hscale] using hz
    · simpa only [PParabolic.capacitaryPotential, PParabolic.Capacity.obstacle, PParabolic.Capacity.Sufficiency.intrinsicCapacityData, R, ht.2.2, hscale] using hval

end Wiener.Sufficiency
namespace Wiener.Necessity
open Set Wiener Wiener.Sufficiency Wiener.Capacity Wiener.Comparison Wiener.PotentialTheory
private theorem singular_comparison_pointwise
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpc : 2 * (n : ℝ) / ((n : ℝ)+1) < p.val) (hp2 : p.val < 2)
    (T : PParabolic.IntrinsicData n p) (c₀ η C : ℝ) (hc : 0 < c₀) (hη : 0 < η)
    (hL8 : T.scale = 8)
    (hrec : ∀ (q R : ℝ) (hq : 0 < q) (hR : 0 < R),
        let s := q ^ (2-p.val) * R ^ p.val
        ∀ (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K),
          K ⊆ closure (PParabolic.euclideanBall R ×ˢ Ioo (-4*s) (-2*s)) →
        ∀ (a : ℝ) (ha : 0 < a),
        ∃ hKQ : K ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (8*T.scale*R)) (-5*s) s,
        let cd : PParabolic.CapacityDatum n :=
          { radius := 8*T.scale*R, bottom := -5*s, top := s, height := a, compactSet := K,
            radius_pos := by
              have _hLpos : 0 < T.scale := by linarith [T.four_lt_scale]
              positivity
            bottom_lt_top := by
              have hspos : 0 < s := by dsimp [s]; positivity
              linarith
            height_pos := ha, isCompact := hK, subset := hKQ }
        T.threshold * (q*R^n) < (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inl ⟨hpc,hp2⟩) cd).toReal →
        (2 < p.val → ∀ x ∈ PParabolic.euclideanBall (T.scale*R), ∀ t ∈ Icc (-s) (s/2),
          ∃ hz : (x,t) ∈ PParabolic.Capacity.cylinder cd,
            (q : EReal) ≤ PParabolic.capacitaryPotential p cd ⟨(x,t),hz⟩) ∧
        (p.val < 2 → ∀ x ∈ PParabolic.euclideanBall R, ∀ t ∈ Icc (-η*s) (η*s),
          ∃ hz : (x,t) ∈ PParabolic.Capacity.cylinder cd,
            (c₀*q : EReal) ≤ PParabolic.capacitaryPotential p cd ⟨(x,t),hz⟩))
    (a : ℝ) (ha : 0 < a) (j : ℕ)
    (hUpperPoint : (PParabolic.capacitaryPotential p (PParabolic.Boundary.Internal.Necessity.potentialTestData p T.theta T.isOpen a ha j)
      ⟨0,PParabolic.Boundary.Internal.Necessity.potential_origin_mem p T.theta T.isOpen a ha j⟩).toReal ≤
      C * PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc,hp2⟩) T a ha j) :
    (∀ q (hq : 0 < q), (((64 : ℝ) ^ p.val * PParabolic.intrinsicTime j / (PParabolic.potentialScale p j) ^ p.val) ^ (1 / (2-p.val))) ≤ q →
      PParabolic.intrinsicTestSet T j q hq ⊆ PParabolic.potentialTestSet p T.theta j ∧
      PParabolic.euclideanBall (n := n) (64*PParabolic.intrinsicRadius p j q hq) ⊆
        PParabolic.euclideanBall (PParabolic.potentialScale p j)) ∧
    (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc,hp2⟩) T a ha j > (((64 : ℝ) ^ p.val * PParabolic.intrinsicTime j / (PParabolic.potentialScale p j) ^ p.val) ^ (1 / (2-p.val))) →
      c₀ * PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc,hp2⟩) T a ha j ≤
        (PParabolic.capacitaryPotential p (PParabolic.Boundary.Internal.Necessity.potentialTestData p T.theta T.isOpen a ha j) ⟨0,PParabolic.Boundary.Internal.Necessity.potential_origin_mem p T.theta T.isOpen a ha j⟩).toReal) ∧
    c₀/a * max (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc,hp2⟩) T a ha j - (((64 : ℝ) ^ p.val * PParabolic.intrinsicTime j / (PParabolic.potentialScale p j) ^ p.val) ^ (1 / (2-p.val)))) 0 ≤
      PParabolic.potentialWienerTerm p T.theta T.isOpen a ha j ∧
    PParabolic.potentialWienerTerm p T.theta T.isOpen a ha j ≤ C/a * PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc,hp2⟩) T a ha j ∧
    PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc,hp2⟩) T a ha j ≤ (((64 : ℝ) ^ p.val * PParabolic.intrinsicTime j / (PParabolic.potentialScale p j) ^ p.val) ^ (1 / (2-p.val))) +
      (PParabolic.capacitaryPotential p (PParabolic.Boundary.Internal.Necessity.potentialTestData p T.theta T.isOpen a ha j) ⟨0,PParabolic.Boundary.Internal.Necessity.potential_origin_mem p T.theta T.isOpen a ha j⟩).toReal / c₀ := by
  let Θ := T.theta
  let hΘ := T.isOpen
  let P : ℝ := (PParabolic.capacitaryPotential p (PParabolic.Boundary.Internal.Necessity.potentialTestData p Θ hΘ a ha j)
    ⟨0,PParabolic.Boundary.Internal.Necessity.potential_origin_mem p Θ hΘ a ha j⟩).toReal
  let ω := PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc,hp2⟩) T a ha j
  let δ := (((64 : ℝ) ^ p.val * PParabolic.intrinsicTime j / (PParabolic.potentialScale p j) ^ p.val) ^ (1 / (2-p.val)))
  have hP := PParabolic.Boundary.Internal.Necessity.potential_value_bounds p Θ hΘ a ha j
  have hP0 : 0 ≤ P := EReal.toReal_nonneg hP.1
  have hδ0 : 0 < δ := ((potential_singular_cutoff_source p hp2 T).1 j).2
  have hgeo := (potential_singular_cutoff_source p hp2 T).2.2 j
  have hqbound (q : ℝ) (hq : q ∈ PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p (Or.inl ⟨hpc,hp2⟩) T a ha j)
      (hqδ : δ ≤ q) : q ≤ P/c₀ := by
    have hqmem := hq
    obtain ⟨_hj,hqpos,hqa,_⟩ := hq
    have hr := (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j q hqpos).2.1
    have ht := (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j q hqpos).1
    have hx : (0 : PParabolic.Space n) ∈ PParabolic.euclideanBall (PParabolic.intrinsicRadius p j q hqpos) := by
      change PParabolic.spatialLength (0 : PParabolic.Space n) < _
      rw [PParabolic.Analysis.spatialLength_eq_norm]
      change ‖(0 : PParabolic.HilbertVec n)‖ < _
      simpa using hr
    have ht0 : (0 : ℝ) ∈ Icc (-η*PParabolic.intrinsicTime j) (η*PParabolic.intrinsicTime j) := by
      constructor <;> nlinarith
    obtain ⟨hz,hval⟩ := (Wiener.Sufficiency.parametric_selected_admissible_reception hn p
      (Or.inl ⟨hpc,hp2⟩) T T.scale T.threshold rfl rfl c₀ η hrec a ha j q hqpos hqmem).2 hp2 0 hx 0 ht0
    let d := PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j q hqpos
    let e := PParabolic.Boundary.Internal.Necessity.potentialTestData p Θ hΘ a ha j
    have hsets := hgeo q hqpos hqδ
    have hrpow := hsets.2.1
    have hR := PParabolic.Boundary.Necessity.potentialScale_pos p j
    have h64 : 0 < (64 : ℝ) ^ p.val := by positivity
    have hmul : (64 * PParabolic.intrinsicRadius p j q hqpos) ^ p.val ≤
        (PParabolic.potentialScale p j) ^ p.val := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 64) hr.le]
      simpa only [mul_comm] using (le_div_iff₀ h64).1 hrpow
    have hrad : 64 * PParabolic.intrinsicRadius p j q hqpos ≤ PParabolic.potentialScale p j :=
      (Real.rpow_le_rpow_iff (by positivity) hR.le p.pos).1 hmul
    have hd : (PParabolic.capacitaryPotential p d ⟨0,hz⟩).toReal ≤ P := by
      apply PParabolic.Boundary.Internal.Necessity.compact_potential_domain_order_toReal p d e hsets.2.2.1 (by rfl) (by rfl) _ ⟨0,hz⟩
        (PParabolic.Boundary.Internal.Necessity.potential_origin_mem p Θ hΘ a ha j)
      change 8*T.scale*PParabolic.intrinsicRadius p j q hqpos ≤ 2*PParabolic.potentialScale p j
      rw [hL8]
      linarith
    have hlow : c₀*q ≤ (PParabolic.capacitaryPotential p d ⟨0,hz⟩).toReal := by
      have hb := (PParabolic.Capacity.Internal.Legacy.Capacity.compact_reduction_bounds p d).2.2.2.2 ⟨0,hz⟩
      have htop : PParabolic.capacitaryPotential p d ⟨0,hz⟩ ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top a) hb.2
      have hval' : ((c₀*q : ℝ) : EReal) ≤ PParabolic.capacitaryPotential p (PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j q hqpos) ⟨(0,0),hz⟩ := by
        simpa only [EReal.coe_mul] using hval
      have hreal := EReal.toReal_le_toReal (x := ((c₀*q : ℝ) : EReal)) hval' (EReal.coe_ne_bot _) htop
      change c₀*q ≤ (PParabolic.capacitaryPotential p (PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j q hqpos) ⟨(0,0),hz⟩).toReal
      rw [EReal.toReal_coe] at hreal
      exact hreal
    apply (le_div_iff₀ hc).2
    nlinarith [hlow.trans hd]
  have hωmax : ω ≤ max δ (P/c₀) := by
    apply csSup_le
    · exact ⟨0,Or.inr (Set.mem_singleton 0)⟩
    · rintro x (hx | hx)
      · by_cases hd : δ ≤ x
        · exact (hqbound x hx hd).trans (le_max_right _ _)
        · exact (le_of_not_ge hd).trans (le_max_left _ _)
      · rw [Set.mem_singleton_iff.mp hx]
        exact hδ0.le.trans (le_max_left _ _)
  have hstrong : ω > δ → c₀*ω ≤ P := by
    intro hbig
    have hω : ω ≤ P/c₀ := by
      rcases le_total δ (P/c₀) with h | h
      · simpa only [max_eq_right h] using hωmax
      · have hωδ : ω ≤ δ := by simpa only [max_eq_left h] using hωmax
        linarith
    simpa only [mul_comm] using (le_div_iff₀ hc).1 hω
  have htrunc : c₀*max (ω-δ) 0 ≤ P := by
    by_cases hbig : δ < ω
    · rw [max_eq_left (by linarith : 0 ≤ ω-δ)]
      nlinarith [hstrong hbig]
    · rw [max_eq_right (by linarith : ω-δ ≤ 0), mul_zero]
      exact hP0
  have hsum : ω ≤ δ + P/c₀ := by
    have hquot : 0 ≤ P/c₀ := div_nonneg hP0 hc.le
    exact hωmax.trans (max_le (by linarith) (by linarith))
  have hu : P ≤ C*ω := hUpperPoint
  refine ⟨fun q hq hqd => ⟨(hgeo q hq hqd).2.2.1,(hgeo q hq hqd).2.2.2⟩, hstrong, ?_, ?_, hsum⟩
  · change c₀/a * max (ω-δ) 0 ≤ P/a
    calc
      c₀/a * max (ω-δ) 0 = (c₀ * max (ω-δ) 0)/a := by ring
      _ ≤ P/a := div_le_div_of_nonneg_right htrunc ha.le
  · change P/a ≤ C/a * ω
    exact (div_le_div_of_nonneg_right hu ha.le).trans_eq (by ring)

private theorem potential_singular_comparison
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpc : 2 * (n : ℝ) / ((n : ℝ)+1) < p.val) (hp2 : p.val < 2) :
    let recp := PParabolic.exists_capacitaryReception n hn p (Or.inl ⟨hpc,hp2⟩)
    let L := Classical.choose recp
    let Cstar := Classical.choose (Classical.choose_spec recp)
    let c₀ := Classical.choose (Classical.choose_spec (Classical.choose_spec recp))
    let _η := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec recp)))
    let hL := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec recp))))
    let hh := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec recp))))
    ∃ C : ℝ, 0 < C ∧ ∀ (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ)
      (hbΘ : Bornology.IsBounded Θ) (hzero : (0 : PParabolic.Space n × ℝ) ∈ frontier Θ),
      let T : PParabolic.IntrinsicData n p := ⟨Θ,L,Cstar,hΘ,hbΘ,hzero,hL,hh.1,hh.2.2.2.2.2.1⟩
      ∀ (a : ℝ) (ha : 0 < a) (j : ℕ), 1 ≤ j →
        (∀ q (hq : 0 < q), (((64 : ℝ) ^ p.val * PParabolic.intrinsicTime j / (PParabolic.potentialScale p j) ^ p.val) ^ (1 / (2-p.val))) ≤ q →
          PParabolic.intrinsicTestSet T j q hq ⊆ PParabolic.potentialTestSet p Θ j ∧
          PParabolic.euclideanBall (n := n) (64*PParabolic.intrinsicRadius p j q hq) ⊆
            PParabolic.euclideanBall (PParabolic.potentialScale p j)) ∧
        (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc,hp2⟩) T a ha j > (((64 : ℝ) ^ p.val * PParabolic.intrinsicTime j / (PParabolic.potentialScale p j) ^ p.val) ^ (1 / (2-p.val))) →
          c₀ * PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc,hp2⟩) T a ha j ≤
            (PParabolic.capacitaryPotential p (PParabolic.Boundary.Internal.Necessity.potentialTestData p Θ hΘ a ha j) ⟨0,PParabolic.Boundary.Internal.Necessity.potential_origin_mem p Θ hΘ a ha j⟩).toReal) ∧
        c₀/a * max (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc,hp2⟩) T a ha j - (((64 : ℝ) ^ p.val * PParabolic.intrinsicTime j / (PParabolic.potentialScale p j) ^ p.val) ^ (1 / (2-p.val)))) 0 ≤
          PParabolic.potentialWienerTerm p Θ hΘ a ha j ∧
        PParabolic.potentialWienerTerm p Θ hΘ a ha j ≤ C/a * PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc,hp2⟩) T a ha j ∧
        PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc,hp2⟩) T a ha j ≤ (((64 : ℝ) ^ p.val * PParabolic.intrinsicTime j / (PParabolic.potentialScale p j) ^ p.val) ^ (1 / (2-p.val))) +
          (PParabolic.capacitaryPotential p (PParabolic.Boundary.Internal.Necessity.potentialTestData p Θ hΘ a ha j) ⟨0,PParabolic.Boundary.Internal.Necessity.potential_origin_mem p Θ hΘ a ha j⟩).toReal / c₀ := by
  obtain ⟨C,hC,hup⟩ := PParabolic.Boundary.Internal.Necessity.potential_upper_singular hn p hpc hp2
  refine ⟨C,hC,?_⟩
  intro Θ hΘ hbΘ hzero
  dsimp only
  intro a ha j hj
  exact singular_comparison_pointwise hn p hpc hp2 _ _ _ C
    (by exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (PParabolic.exists_capacitaryReception n hn p (Or.inl ⟨hpc,hp2⟩))))))).2.1)
    (by exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (PParabolic.exists_capacitaryReception n hn p (Or.inl ⟨hpc,hp2⟩))))))).2.2.2.1)
    (by exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (PParabolic.exists_capacitaryReception n hn p (Or.inl ⟨hpc,hp2⟩))))))).2.2.2.2.2.1 hp2)
    (by exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (PParabolic.exists_capacitaryReception n hn p (Or.inl ⟨hpc,hp2⟩))))))).2.2.2.2.2.2)
    a ha j (hup Θ hΘ hbΘ hzero a ha j hj)

private theorem divergence_iff_not_summable (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) :
    PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries f ↔ ¬ Summable f := by
  classical
  unfold PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries
  constructor
  · intro hdiv hsum
    apply hdiv
    refine ⟨∑' j, f j, ?_⟩
    rintro _ ⟨N,rfl⟩
    exact hsum.sum_le_tsum _ (fun i _ => hf i)
  · intro hsum hbounded
    obtain ⟨C,hC⟩ := hbounded
    apply hsum
    apply summable_of_sum_range_le hf (c := f 0 + C)
    intro N
    have hsub : Finset.range N ⊆ insert 0 (Finset.Icc 1 N) := by
      intro j hj
      simp only [Finset.mem_range] at hj
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hf j)
    have hn : 0 ∉ Finset.Icc 1 N := by simp
    rw [Finset.sum_insert hn] at hle
    exact hle.trans (add_le_add (le_refl (f 0)) (hC ⟨N,rfl⟩))

private theorem series_divergence_eventual_le (x y : ℕ → ℝ)
    (hx : ∀ j, 0 ≤ x j) (hy : ∀ j, 0 ≤ y j)
    (h : ∀ᶠ j in Filter.atTop, x j ≤ y j) :
    PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries x →
      PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries y := by
  intro hdiv hydiv
  obtain ⟨k, hk⟩ := Filter.eventually_atTop.1 h
  have hxtail := (PParabolic.Analysis.Internal.Selection.divergesNonnegativeSeries_tail_iff x
    (fun j _ => hx j) k).1 hdiv
  apply hxtail
  obtain ⟨B, hB⟩ := hydiv
  refine ⟨B, ?_⟩
  rintro _ ⟨N, rfl⟩
  have hle : (∑ j ∈ Finset.Icc (k+1) N, x j) ≤ ∑ j ∈ Finset.Icc 1 N, y j := by
    calc
      _ ≤ ∑ j ∈ Finset.Icc (k+1) N, y j := by
        apply Finset.sum_le_sum
        intro j hj
        exact hk j (by have := (Finset.mem_Icc.mp hj).1; omega)
      _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro j hj
          simp only [Finset.mem_Icc] at hj ⊢
          omega
        · intro j _ _
          exact hy j
  exact hle.trans (hB ⟨N, rfl⟩)

private theorem series_divergence_summable_perturbation (x y δ : ℕ → ℝ) (c : ℝ)
    (hx : ∀ j, 0 ≤ x j) (hy : ∀ j, 0 ≤ y j)
    (hs : Summable δ) (hc : 0 < c)
    (h : ∀ j, c * max (x j - δ j) 0 ≤ y j) :
    PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries x →
      PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries y := by
  intro hdiv
  apply (divergence_iff_not_summable y hy).2
  intro hsum
  apply (divergence_iff_not_summable x hx).1 hdiv
  have hbound : ∀ j, x j ≤ δ j + c⁻¹ * y j := by
    intro j
    have hp : c * (x j - δ j) ≤ y j := (mul_le_mul_of_nonneg_left (le_max_left _ _) hc.le).trans (h j)
    have hp' : x j - δ j ≤ c⁻¹ * y j := by
      rw [← div_eq_inv_mul]
      exact (le_div_iff₀ hc).2 (by nlinarith)
    linarith
  exact Summable.of_nonneg_of_le hx hbound (hs.add (hsum.mul_left c⁻¹))
private theorem series_divergence_positive_scale (x : ℕ → ℝ) (hx : ∀ j, 0 ≤ x j)
    (c : ℝ) (hc : 0 < c) :
    PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (fun j => c * x j) ↔
      PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries x := by
  rw [divergence_iff_not_summable _ (fun j => mul_nonneg hc.le (hx j)),
    divergence_iff_not_summable _ hx]
  constructor
  · intro h hs
    exact h (hs.mul_left c)
  · intro h hs
    apply h
    have h' := hs.mul_left c⁻¹
    simpa only [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] using h'

private theorem series_divergence_singular_iff (x y δ : ℕ → ℝ) (c C : ℝ)
    (hx : ∀ j, 0 ≤ x j) (hy : ∀ j, 0 ≤ y j)
    (hs : Summable δ) (hc : 0 < c) (hC : 0 < C)
    (hlower : ∀ j, c * max (x j - δ j) 0 ≤ y j)
    (hupper : ∀ᶠ j in Filter.atTop, y j ≤ C * x j) :
    PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries x ↔
      PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries y := by
  constructor
  · exact series_divergence_summable_perturbation x y δ c hx hy hs hc hlower
  · intro hd
    have h := series_divergence_eventual_le y (fun j => C * x j) hy
      (fun j => mul_nonneg hC.le (hx j)) hupper hd
    exact (series_divergence_positive_scale x hx C hC).1 h

private theorem series_divergence_all_heights (x y : ℝ → ℕ → ℝ) (A C : ℝ)
    (hA : 0 < A) (hC : 0 < C)
    (hx : ∀ a, 0 < a → ∀ j, 0 ≤ x a j)
    (hy : ∀ a, 0 < a → ∀ j, 0 ≤ y a j)
    (hlower : ∀ a, 0 < a → ∀ᶠ j in Filter.atTop, x a j ≤ y a j)
    (hupper : ∀ a, 0 < a → ∀ᶠ j in Filter.atTop, y a j ≤ C * x (A*a) j) :
    (∀ a, 0 < a → PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (x a)) ↔
      (∀ a, 0 < a → PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (y a)) := by
  constructor
  · intro hd a ha
    exact series_divergence_eventual_le (x a) (y a) (hx a ha) (hy a ha)
      (hlower a ha) (hd a ha)
  · intro hd b hb
    have ha : 0 < b/A := div_pos hb hA
    have hh := series_divergence_eventual_le (y (b/A)) (fun j => C * x (A*(b/A)) j)
      (hy _ ha) (fun j => mul_nonneg hC.le (hx _ (mul_pos hA ha) j))
      (hupper _ ha) (hd _ ha)
    have h := (series_divergence_positive_scale (x (A*(b/A)))
      (hx _ (mul_pos hA ha)) C hC).1 hh
    have he : A * (b/A) = b := by field_simp
    simpa only [he] using h

private theorem potential_series_term_nonneg {n : ℕ} (p : PParabolic.Exponent)
    (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ) (a : ℝ) (ha : 0 < a) (j : ℕ) :
    0 ≤ PParabolic.potentialWienerTerm p Θ hΘ a ha j := by
  unfold PParabolic.potentialWienerTerm
  exact div_nonneg (EReal.toReal_nonneg (PParabolic.Boundary.Internal.Necessity.potential_value_bounds p Θ hΘ a ha j).1) ha.le

private theorem potential_intrinsic_omega_nonneg {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (T : PParabolic.IntrinsicData n p) (a : ℝ) (ha : 0 < a) (j : ℕ) :
    0 ≤ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j := by
  classical
  change 0 ≤ sSup (PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p hp T a ha j ∪ {0})
  have hB : BddAbove (PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p hp T a ha j ∪ {0}) := by
    refine ⟨a, ?_⟩
    rintro x (hx | hx)
    · rcases hx with ⟨_hj, _hq, hqa, _hbad⟩
      exact hqa
    · simpa only [Set.mem_singleton_iff.mp hx] using ha.le
  exact le_csSup hB (Or.inr (Set.mem_singleton 0))


private theorem potential_singular_series
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpc : 2 * (n : ℝ) / ((n : ℝ)+1) < p.val) (hp2 : p.val < 2) :
    let recp := PParabolic.exists_capacitaryReception n hn p (Or.inl ⟨hpc,hp2⟩)
    let L := Classical.choose recp
    let Cstar := Classical.choose (Classical.choose_spec recp)
    let hL := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec recp))))
    let hh := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec recp))))
    ∀ (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ) (hbΘ : Bornology.IsBounded Θ)
      (hzero : (0 : PParabolic.Space n × ℝ) ∈ frontier Θ),
      let T : PParabolic.IntrinsicData n p := ⟨Θ,L,Cstar,hΘ,hbΘ,hzero,hL,hh.1,hh.2.2.2.2.2.1⟩
      ∀ (a : ℝ) (ha : 0 < a),
        PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc,hp2⟩) T a ha) ↔
        PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (PParabolic.potentialWienerTerm p Θ hΘ a ha) := by
  obtain ⟨C,hC,hcomp⟩ := potential_singular_comparison hn p hpc hp2
  dsimp only
  intro Θ hΘ hbΘ hzero a ha
  let recp := PParabolic.exists_capacitaryReception n hn p (Or.inl ⟨hpc,hp2⟩)
  let L := Classical.choose recp
  let Cstar := Classical.choose (Classical.choose_spec recp)
  let c₀ := Classical.choose (Classical.choose_spec (Classical.choose_spec recp))
  let hL := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec recp))))
  let hh := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec recp))))
  let T : PParabolic.IntrinsicData n p := ⟨Θ,L,Cstar,hΘ,hbΘ,hzero,hL,hh.1,hh.2.2.2.2.2.1⟩
  have hc : 0 < c₀ := hh.2.1
  let ω : ℕ → ℝ := PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc,hp2⟩) T a ha
  let y : ℕ → ℝ := PParabolic.potentialWienerTerm p Θ hΘ a ha
  let δ : ℕ → ℝ := (fun j : ℕ => (((64 : ℝ) ^ p.val * PParabolic.intrinsicTime j / (PParabolic.potentialScale p j) ^ p.val) ^ (1 / (2-p.val))))
  have hω0 : ∀ j, 0 ≤ ω j := potential_intrinsic_omega_nonneg hn p (Or.inl ⟨hpc,hp2⟩) T a ha
  have hy0 : ∀ j, 0 ≤ y j := potential_series_term_nonneg p Θ hΘ a ha
  have hδs : Summable δ := potential_singular_cutoff_summable p hp2
  have hpoint (j : ℕ) (hj : 1 ≤ j) := hcomp Θ hΘ hbΘ hzero a ha j hj
  constructor
  · intro hdiv
    apply (divergence_iff_not_summable y hy0).2
    intro hy
    apply (divergence_iff_not_summable ω hω0).1 hdiv
    apply (summable_nat_add_iff 1).1
    have hδtail : Summable (fun k => δ (k+1)) := (summable_nat_add_iff 1).2 hδs
    have hytail : Summable (fun k => y (k+1)) := (summable_nat_add_iff 1).2 hy
    have hbound (k : ℕ) : ω (k+1) ≤ δ (k+1) + (a/c₀)*y (k+1) := by
      have hh := (hpoint (k+1) (by omega)).2.2.2.2
      change ω (k+1) ≤ δ (k+1) +
        (PParabolic.capacitaryPotential p (PParabolic.Boundary.Internal.Necessity.potentialTestData p Θ hΘ a ha (k+1))
          ⟨0,PParabolic.Boundary.Internal.Necessity.potential_origin_mem p Θ hΘ a ha (k+1)⟩).toReal / c₀ at hh
      have hid : (a/c₀)*y (k+1) =
        (PParabolic.capacitaryPotential p (PParabolic.Boundary.Internal.Necessity.potentialTestData p Θ hΘ a ha (k+1))
          ⟨0,PParabolic.Boundary.Internal.Necessity.potential_origin_mem p Θ hΘ a ha (k+1)⟩).toReal / c₀ := by
        dsimp [y,PParabolic.potentialWienerTerm]
        field_simp
      rw [hid]
      exact hh
    exact Summable.of_nonneg_of_le (fun k => hω0 (k+1)) hbound
      (hδtail.add (hytail.mul_left (a/c₀)))
  · intro hdiv
    apply (divergence_iff_not_summable ω hω0).2
    intro hω
    apply (divergence_iff_not_summable y hy0).1 hdiv
    apply (summable_nat_add_iff 1).1
    have hωtail : Summable (fun k => ω (k+1)) := (summable_nat_add_iff 1).2 hω
    have hbound (k : ℕ) : y (k+1) ≤ (C/a)*ω (k+1) := by
      exact (hpoint (k+1) (by omega)).2.2.2.1
    exact Summable.of_nonneg_of_le (fun k => hy0 (k+1)) hbound
      (hωtail.mul_left (C/a))

theorem _root_.PParabolic.Boundary.Internal.Necessity.potential_singular_criterion
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpc : 2 * (n : ℝ) / ((n : ℝ)+1) < p.val) (hp2 : p.val < 2) :
    ∀ (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ) (_hbΘ : Bornology.IsBounded Θ)
      (hzero : (0 : PParabolic.Space n × ℝ) ∈ frontier Θ),
      PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p Θ ⟨0,hzero⟩ ↔
        ∀ (a : ℝ) (ha : 0 < a), PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries
          (PParabolic.potentialWienerTerm p Θ hΘ a ha) := by
  intro Θ hΘ hbΘ hzero
  have hi := (PParabolic.Boundary.Internal.Necessity.potential_intrinsic_iff_singular hn p hpc hp2 Θ hΘ hbΘ hzero).1
  have hs := Wiener.Necessity.potential_singular_series hn p hpc hp2 Θ hΘ hbΘ hzero
  exact hi.trans (forall_congr' fun a => forall_congr' fun ha => hs a ha)

end Wiener.Necessity
end
