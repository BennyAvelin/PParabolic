/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.PotentialWienerDefinitions
public import PParabolic.Boundary.Necessity.PotentialDomainOrder
public import PParabolic.Boundary.Necessity.PotentialSharedConstants
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set Wiener Wiener.Sufficiency Wiener.Necessity
open Filter
open scoped BigOperators
open scoped Topology
namespace Wiener.Necessity

private theorem potential_scale_dyadic (p : PParabolic.Exponent) (j : ℕ) :
    PParabolic.potentialScale p j = (2 : ℝ) ^ (-(j : ℝ) / (2*p.val)) := by
  have hs : 0 < PParabolic.intrinsicTime j := by unfold PParabolic.intrinsicTime; positivity
  have hl := PParabolic.Boundary.Necessity.potentialScale_pos p j
  have hr : 0 < (2 : ℝ) ^ (-(j : ℝ) / (2*p.val)) := by positivity
  apply Real.log_injOn_pos hl hr
  unfold PParabolic.potentialScale
  rw [Real.log_rpow hs, Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
  have hlogs : Real.log (PParabolic.intrinsicTime j) = -(j : ℝ) * Real.log 2 := by
    unfold PParabolic.intrinsicTime
    rw [Real.log_pow, Real.log_inv]
    ring
  rw [hlogs]
  ring

private theorem potential_scale_tendsto_zero (p : PParabolic.Exponent) :
    Tendsto (PParabolic.potentialScale p) atTop (𝓝 0) := by
  have hd : 0 < 2*p.val := by nlinarith [p.pos]
  have hsum : Summable (fun j : ℕ => (2 : ℝ) ^ (-(j : ℝ) / (2*p.val))) := by
    apply (summable_nat_add_iff 1).1
    simpa only [Nat.mul_one] using (PParabolic.Analysis.Internal.Selection.dyadic_source_series _ hd 1 (by omega)).1
  have h := hsum.tendsto_atTop_zero
  simpa only [← potential_scale_dyadic p] using h

private theorem potential_radius_ratio_identity (p : PParabolic.Exponent) (j : ℕ) (q : ℝ) (hq : 0 < q) :
    PParabolic.intrinsicRadius p j q hq / PParabolic.potentialScale p j =
      q ^ ((p.val-2)/p.val) * PParabolic.potentialScale p j := by
  have hs : 0 < PParabolic.intrinsicTime j := by unfold PParabolic.intrinsicTime; positivity
  have hR := PParabolic.Boundary.Necessity.potentialScale_pos p j
  have hr := (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j q hq).2.1
  have hL : 0 < PParabolic.intrinsicRadius p j q hq / PParabolic.potentialScale p j := by positivity
  have hRight : 0 < q ^ ((p.val-2)/p.val) * PParabolic.potentialScale p j := by positivity
  apply Real.log_injOn_pos hL hRight
  rw [Real.log_div hr.ne' hR.ne', Real.log_mul (by positivity) hR.ne', Real.log_rpow hq]
  have hlogR : Real.log (PParabolic.potentialScale p j) = (1/(2*p.val)) * Real.log (PParabolic.intrinsicTime j) := by
    unfold PParabolic.potentialScale; rw [Real.log_rpow hs]
  have hlogr : Real.log (PParabolic.intrinsicRadius p j q hq) =
      (1/p.val) * ((p.val-2)*Real.log q + Real.log (PParabolic.intrinsicTime j)) := by
    unfold PParabolic.intrinsicRadius
    rw [Real.log_rpow (by positivity), Real.log_mul (by positivity) hs.ne', Real.log_rpow hq]
  rw [hlogR, hlogr]
  have hp0 := p.pos.ne'
  field_simp; ring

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

private theorem potential_degenerate_geometry {n : ℕ} (p : PParabolic.Exponent) (hp : 2 < p.val)
    (T : PParabolic.IntrinsicData n p) (a : ℝ) (_ha : 0 < a) :
    Tendsto (fun j : ℕ => 8*T.scale*a ^ ((p.val-2)/p.val)*PParabolic.potentialScale p j) atTop (𝓝 0) ∧
    (∀ j q (hq : 0 < q), q ≤ a →
      8*T.scale*PParabolic.intrinsicRadius p j q hq / PParabolic.potentialScale p j ≤
        8*T.scale*a ^ ((p.val-2)/p.val)*PParabolic.potentialScale p j) ∧
    (∀ᶠ j in atTop, ∀ q (hq : 0 < q), q ≤ a →
      PParabolic.intrinsicTestSet T j q hq ⊆ PParabolic.potentialTestSet p T.theta j ∧
      PParabolic.euclideanBall (n := n) (8*T.scale*PParabolic.intrinsicRadius p j q hq) ⊆
        PParabolic.euclideanBall (2*PParabolic.potentialScale p j) ∧
      PParabolic.intrinsicTestCylinder T j q hq ⊆
        PParabolic.euclideanBall (n := n) (2*PParabolic.potentialScale p j) ×ˢ
          Ioo (-5*PParabolic.intrinsicTime j) (PParabolic.intrinsicTime j)) := by
  have hscale : 0 < T.scale := by linarith [T.four_lt_scale]
  have hlim : Tendsto (fun j : ℕ => 8*T.scale*a ^ ((p.val-2)/p.val)*PParabolic.potentialScale p j) atTop (𝓝 0) := by
    simpa only [mul_zero] using (potential_scale_tendsto_zero p).const_mul
      (8*T.scale*a ^ ((p.val-2)/p.val))
  have hbound (j : ℕ) (q : ℝ) (hq : 0 < q) (hqa : q ≤ a) :
      8*T.scale*PParabolic.intrinsicRadius p j q hq / PParabolic.potentialScale p j ≤
        8*T.scale*a ^ ((p.val-2)/p.val)*PParabolic.potentialScale p j := by
    have he : 0 ≤ (p.val-2)/p.val := by positivity
    have hpow := Real.rpow_le_rpow hq.le hqa he
    have hR := (PParabolic.Boundary.Necessity.potentialScale_pos p j).le
    have hid := potential_radius_ratio_identity p j q hq
    have hfactor : 0 ≤ 8*T.scale := by positivity
    calc
      _ = (8*T.scale)*(PParabolic.intrinsicRadius p j q hq / PParabolic.potentialScale p j) := by ring
      _ = (8*T.scale)*(q ^ ((p.val-2)/p.val) * PParabolic.potentialScale p j) := by rw [hid]
      _ ≤ (8*T.scale)*(a ^ ((p.val-2)/p.val) * PParabolic.potentialScale p j) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow hR) hfactor
      _ = _ := by ring
  refine ⟨hlim, hbound, ?_⟩
  have hevent : ∀ᶠ j in atTop, 8*T.scale*a ^ ((p.val-2)/p.val)*PParabolic.potentialScale p j < 1 :=
    (tendsto_order.1 hlim).2 1 (by norm_num)
  filter_upwards [hevent] with j hj q hq hqa
  have hR := PParabolic.Boundary.Necessity.potentialScale_pos p j
  have hr := (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j q hq).2.1
  have hf : 1 < 8*T.scale := by nlinarith [T.four_lt_scale]
  have hdiv := (hbound j q hq hqa).trans_lt hj
  have hrad : 8*T.scale*PParabolic.intrinsicRadius p j q hq < PParabolic.potentialScale p j :=
    (div_lt_one hR).1 hdiv
  have hrad' : PParabolic.intrinsicRadius p j q hq ≤ PParabolic.potentialScale p j := by nlinarith
  have hball : PParabolic.euclideanBall (n := n) (8*T.scale*PParabolic.intrinsicRadius p j q hq) ⊆
      PParabolic.euclideanBall (2*PParabolic.potentialScale p j) := by
    intro x hx
    have : PParabolic.spatialLength x < 8*T.scale*PParabolic.intrinsicRadius p j q hq := hx
    change PParabolic.spatialLength x < 2 * PParabolic.potentialScale p j
    linarith
  refine ⟨intrinsic_compact_subset_potential T j q hq hrad', hball, ?_⟩
  intro z hz
  exact ⟨hball hz.1, hz.2⟩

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

private theorem potential_degenerate_comparison
    {n : ℕ} (hn : 2 ≤ n) (p : {p : PParabolic.Exponent // 2 < p.val})
    (w : PParabolic.Boundary.Internal.Necessity.RemainderWaitingWitness hn p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : PParabolic.IntrinsicData n p.val),
      T.scale = w.L → T.threshold = w.Cstar →
      ∀ (a : ℝ) (ha : 0 < a), ∀ᶠ j in atTop,
        (∀ q (hq : 0 < q), q ≤ a →
          PParabolic.intrinsicTestSet T j q hq ⊆ PParabolic.potentialTestSet p.val T.theta j ∧
          PParabolic.euclideanBall (n := n) (8*T.scale*PParabolic.intrinsicRadius p.val j q hq) ⊆
            PParabolic.euclideanBall (2*PParabolic.potentialScale p.val j)) ∧
        PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j / a ≤
          PParabolic.potentialWienerTerm p.val T.theta T.isOpen a ha j ∧
        PParabolic.potentialWienerTerm p.val T.theta T.isOpen a ha j ≤
          C/a * PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T (w.A*a)
            (mul_pos (lt_trans zero_lt_one w.body.2.2.2.2.2.1) ha) j := by
  obtain ⟨C,hC,hup⟩ := PParabolic.Boundary.Internal.Necessity.potential_upper_degenerate hn p w
  refine ⟨C,hC,?_⟩
  intro T hscale hthreshold a ha
  have hgeom := potential_degenerate_geometry p.val p.property T a ha
  have hgeo := hgeom.2.2
  have hsmall : ∀ᶠ j in atTop, 8*T.scale*a ^ ((p.val.val-2)/p.val.val)*PParabolic.potentialScale p.val j < 1 :=
    (tendsto_order.1 hgeom.1).2 1 (by norm_num)
  have hjpos : ∀ᶠ j : ℕ in atTop, 1 ≤ j := Filter.eventually_ge_atTop 1
  filter_upwards [hgeo,hjpos,hsmall] with j hj hjpos hsmallj
  have hP := PParabolic.Boundary.Internal.Necessity.potential_value_bounds p.val T.theta T.isOpen a ha j
  let P : ℝ := (PParabolic.capacitaryPotential p.val (PParabolic.Boundary.Internal.Necessity.potentialTestData p.val T.theta T.isOpen a ha j)
    ⟨0,PParabolic.Boundary.Internal.Necessity.potential_origin_mem p.val T.theta T.isOpen a ha j⟩).toReal
  have hP0 : 0 ≤ P := EReal.toReal_nonneg hP.1
  have hqbound (q : ℝ) (hq : q ∈ PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p.val (Or.inr p.property) T a ha j) : q ≤ P := by
    have hqmem := hq
    obtain ⟨_hj,hqpos,hqa,_⟩ := hq
    have hsets := hj q hqpos hqa
    have hr := (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p.val j q hqpos).2.1
    have hL : 0 < T.scale := by linarith [T.four_lt_scale]
    have hx : (0 : PParabolic.Space n) ∈ PParabolic.euclideanBall (T.scale * PParabolic.intrinsicRadius p.val j q hqpos) := by
      change PParabolic.spatialLength (0 : PParabolic.Space n) < _
      rw [PParabolic.Analysis.spatialLength_eq_norm]
      change ‖(0 : PParabolic.HilbertVec n)‖ < _
      simp only [norm_zero]
      positivity
    have ht := (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p.val j q hqpos).1
    have ht0 : (0 : ℝ) ∈ Icc (-PParabolic.intrinsicTime j) (PParabolic.intrinsicTime j/2) := by
      constructor <;> linarith
    obtain ⟨hz,hval⟩ := (Wiener.Sufficiency.parametric_selected_admissible_reception hn p.val
      (Or.inr p.property) T w.L w.Cstar hscale hthreshold w.c₀ w.η w.body.1.2.2.2.2.2.2 a ha j q hqpos hqmem).1 p.property 0 hx 0 ht0
    let d := PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j q hqpos
    let e := PParabolic.Boundary.Internal.Necessity.potentialTestData p.val T.theta T.isOpen a ha j
    have hd : (PParabolic.capacitaryPotential p.val d ⟨0,hz⟩).toReal ≤ P := by
      apply PParabolic.Boundary.Internal.Necessity.compact_potential_domain_order_toReal p.val d e hsets.1 (by rfl) (by rfl) _ ⟨0,hz⟩
        (PParabolic.Boundary.Internal.Necessity.potential_origin_mem p.val T.theta T.isOpen a ha j)
      have hR := PParabolic.Boundary.Necessity.potentialScale_pos p.val j
      have hb := (hgeom.2.1 j q hqpos hqa).trans_lt hsmallj
      have hrbound := (div_lt_one hR).1 hb
      change 8*T.scale*PParabolic.intrinsicRadius p.val j q hqpos ≤ 2*PParabolic.potentialScale p.val j
      linarith
    have hlow : q ≤ (PParabolic.capacitaryPotential p.val d ⟨0,hz⟩).toReal := by
      have hb := (PParabolic.Capacity.Internal.Legacy.Capacity.compact_reduction_bounds p.val d).2.2.2.2 ⟨0,hz⟩
      have htop : PParabolic.capacitaryPotential p.val d ⟨0,hz⟩ ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top a) hb.2
      have hreal := EReal.toReal_le_toReal hval (by simp) htop
      change q ≤ (PParabolic.capacitaryPotential p.val (PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j q hqpos) ⟨(0,0),hz⟩).toReal
      simpa using hreal
    exact hlow.trans hd
  have hω : PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j ≤ P := by
    apply csSup_le
    · exact ⟨0,Or.inr (Set.mem_singleton 0)⟩
    · rintro x (hx | hx)
      · exact hqbound x hx
      · simpa only [Set.mem_singleton_iff.mp hx] using hP0
  have hupperj := hup T hscale hthreshold a ha j hjpos
  obtain ⟨F,hPF,hF⟩ := hupperj
  have hPtop : PParabolic.capacitaryPotential p.val (PParabolic.Boundary.Internal.Necessity.potentialTestData p.val T.theta T.isOpen a ha j)
      ⟨0,PParabolic.Boundary.Internal.Necessity.potential_origin_mem p.val T.theta T.isOpen a ha j⟩ ≠ ⊥ := by
    intro he; rw [he] at hP; simp at hP
  have hu : P ≤ C * PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T (w.A*a)
      (mul_pos (lt_trans zero_lt_one w.body.2.2.2.2.2.1) ha) j := by
    have hh := EReal.toReal_le_toReal hPF hPtop (by simp)
    exact hh.trans hF
  refine ⟨fun q hq hqa => ⟨(hj q hq hqa).1,(hj q hq hqa).2.1⟩, ?_, ?_⟩
  · change _ / a ≤ P / a
    exact div_le_div_of_nonneg_right hω ha.le
  · change P / a ≤ _
    exact (div_le_div_of_nonneg_right hu ha.le).trans_eq (by ring)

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

private theorem potential_degenerate_series_of_comparison {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 < p.val) (A C : ℝ) (hA : 1 < A) (hC : 0 < C)
    (T : PParabolic.IntrinsicData n p)
    (hcomp : ∀ (a : ℝ) (ha : 0 < a),
      ∀ᶠ j in Filter.atTop,
        (∀ q (hq : 0 < q), q ≤ a →
          PParabolic.intrinsicTestSet T j q hq ⊆ PParabolic.potentialTestSet p T.theta j ∧
          PParabolic.euclideanBall (n := n) (8*T.scale*PParabolic.intrinsicRadius p j q hq) ⊆
            PParabolic.euclideanBall (2*PParabolic.potentialScale p j)) ∧
        PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha j / a ≤ PParabolic.potentialWienerTerm p T.theta T.isOpen a ha j ∧
        PParabolic.potentialWienerTerm p T.theta T.isOpen a ha j ≤
          C/a * PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T (A*a) (by positivity) j) :
    (∀ a (ha : 0 < a), PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries
      (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha)) ↔
    (∀ a (ha : 0 < a), PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries
      (PParabolic.potentialWienerTerm p T.theta T.isOpen a ha)) := by
  constructor
  · intro h a ha
    have hx := potential_intrinsic_omega_nonneg hn p (Or.inr hp) T a ha
    have hy := potential_series_term_nonneg p T.theta T.isOpen a ha
    have hscaled := (series_divergence_positive_scale (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha)
      hx a⁻¹ (inv_pos.mpr ha)).2 (h a ha)
    have hle : ∀ᶠ j in Filter.atTop,
        a⁻¹ * PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha j ≤ PParabolic.potentialWienerTerm p T.theta T.isOpen a ha j := by
      filter_upwards [hcomp a ha] with j hj
      simpa only [div_eq_mul_inv, mul_comm] using hj.2.1
    exact series_divergence_eventual_le _ _ (fun j => mul_nonneg (inv_nonneg.mpr ha.le) (hx j)) hy hle hscaled
  · intro h b hb
    have hA0 : 0 < A := by linarith
    let a := b/A
    have ha : 0 < a := div_pos hb hA0
    have he : A*a = b := by dsimp [a]; field_simp
    have hscaled := series_divergence_eventual_le
      (PParabolic.potentialWienerTerm p T.theta T.isOpen a ha)
      (fun j => (C/a) * PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T (A*a) (by positivity) j)
      (potential_series_term_nonneg p T.theta T.isOpen a ha)
      (fun j => mul_nonneg (div_nonneg hC.le ha.le)
        (potential_intrinsic_omega_nonneg hn p (Or.inr hp) T (A*a) (by positivity) j))
      (by filter_upwards [hcomp a ha] with j hj; exact hj.2.2)
      (h a ha)
    have hh := (series_divergence_positive_scale
      (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T (A*a) (by positivity))
      (potential_intrinsic_omega_nonneg hn p (Or.inr hp) T (A*a) (by positivity))
      (C/a) (div_pos hC ha)).1 hscaled
    have hEq : PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T (A*a) (by positivity) =
        PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T b hb := by
      exact congrArg (fun z : {x : ℝ // 0 < x} =>
        PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T z.val z.property) (Subtype.ext (a1 := ⟨A*a, by positivity⟩) (a2 := ⟨b,hb⟩) he)
    rw [← hEq]
    exact hh


private theorem potential_degenerate_series
    {n : ℕ} (hn : 2 ≤ n) (p : {p : PParabolic.Exponent // 2 < p.val})
    (w : PParabolic.Boundary.Internal.Necessity.RemainderWaitingWitness hn p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : PParabolic.IntrinsicData n p.val),
      T.scale = w.L → T.threshold = w.Cstar →
      ((∀ a (ha : 0 < a), PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries
        (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha)) ↔
       (∀ a (ha : 0 < a), PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries
        (PParabolic.potentialWienerTerm p.val T.theta T.isOpen a ha))) := by
  obtain ⟨C,hC,hcomp⟩ := potential_degenerate_comparison hn p w
  refine ⟨C,hC,?_⟩
  intro T hL hstar
  exact potential_degenerate_series_of_comparison hn p.val p.property w.A C
    w.body.2.2.2.2.2.1 hC T (hcomp T hL hstar)

theorem _root_.PParabolic.Boundary.Internal.Necessity.potential_degenerate_criterion
    {n : ℕ} (hn : 2 ≤ n) (p : {p : PParabolic.Exponent // 2 < p.val}) (w : PParabolic.Boundary.Internal.Necessity.RemainderWaitingWitness hn p) :
    ∀ (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ) (_hbΘ : Bornology.IsBounded Θ)
      (hzero : (0 : PParabolic.Space n × ℝ) ∈ frontier Θ),
      PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p.val Θ ⟨0,hzero⟩ ↔
        ∀ (a : ℝ) (ha : 0 < a), PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries
          (PParabolic.potentialWienerTerm p.val Θ hΘ a ha) := by
  obtain ⟨C,_hC,hser⟩ := Wiener.Necessity.potential_degenerate_series hn p w
  intro Θ hΘ hbΘ hzero
  let T : PParabolic.IntrinsicData n p.val := ⟨Θ,w.L,w.Cstar,hΘ,hbΘ,hzero,w.hL,w.body.1.1,w.body.1.2.2.2.2.2.1⟩
  exact (PParabolic.Boundary.Internal.Necessity.potential_intrinsic_iff_of_witness hn p w Θ hΘ hbΘ hzero).1.trans (hser T rfl rfl)

end Wiener.Necessity
end
