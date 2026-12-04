/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Sufficiency.FiniteUnionLocalization
public import PParabolic.Boundary.Sufficiency.IntrinsicTest
public import PParabolic.Boundary.Sufficiency.SelectedCylinderContainment
public import PParabolic.Boundary.Selection.FiniteSelection
public import PParabolic.Boundary.Reception.CapacitaryReception
public import PParabolic.Boundary.Sufficiency.FiniteAccumulation
public import PParabolic.Boundary.Sufficiency.FiniteUnionSaturationPerronBound
public import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialOffSet
public import PParabolic.Boundary.Sufficiency.ParametricReceptionUnion
namespace Wiener
end Wiener
namespace Wiener.Sufficiency
end Wiener.Sufficiency

public section
noncomputable section
namespace Wiener.Sufficiency
open Set Wiener Wiener.Capacity Wiener.Comparison
open scoped BigOperators Topology
/-- The source small-defect display for the selected compact potential. -/
theorem _root_.PParabolic.Boundary.Internal.Sufficiency.divergence_regularity_small_defect_of_reception {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (L Cstar c₀ η : ℝ) (hL : 4 < L) (hC : 0 < Cstar)
    (hLs : p.val < 2 → L = 8) (hc : 0 < c₀) (hc1 : c₀ ≤ 1)
    (hη : 0 < η) (hη4 : η < 1/4)
    (hrec : ∀ (q R : ℝ) (hq : 0 < q) (hR : 0 < R),
        let s := q ^ (2-p.val) * R ^ p.val
        ∀ (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K),
          K ⊆ closure (PParabolic.euclideanBall R ×ˢ Ioo (-4*s) (-2*s)) →
        ∀ (a : ℝ) (ha : 0 < a),
        ∃ hKQ : K ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (8*L*R)) (-5*s) s,
        let cd : PParabolic.CapacityDatum n :=
          { radius := 8*L*R, bottom := -5*s, top := s, height := a, compactSet := K,
            radius_pos := by
              have _hLpos : 0 < L := by linarith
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
            (c₀*q : EReal) ≤ PParabolic.capacitaryPotential p cd ⟨(x,t),hz⟩)) :
    ∃ m : ℕ, 0 < m ∧ (2 < p.val → 3 ≤ m) ∧
      (p.val < 2 → 5 * (2 : ℝ)⁻¹ ^ m < η) ∧
      ∀ (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ) (hbΘ : Bornology.IsBounded Θ)
        (hzero : (0 : PParabolic.Space n × ℝ) ∈ frontier Θ),
      let T : PParabolic.IntrinsicData n p := ⟨Θ,L,Cstar,hΘ,hbΘ,hzero,hL,hC,hLs⟩
      ∀ (a H D τ : ℝ) (ha : 0 < a) (_hH : a < H) (_hD : 0 < D) (_hτ : 0 < τ),
      PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha) →
      ∀ J₀ : ℕ, ∃ (q : ℕ → ℝ) (N : ℕ) (indices : Fin N → ℕ)
        (hq : ∀ i, 0 < q (indices i)) (nstar : ℕ),
        let data : Fin N → PParabolic.CapacityDatum n := fun i =>
          PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha (indices i) (q (indices i)) (hq i)
        let K : Set (PParabolic.Space n × ℝ) := ⋃ i : Fin N, if i.val < nstar then (data i).compactSet else ∅
        StrictMono indices ∧ (∀ i, J₀ ≤ indices i ∧ q (indices i) ∈ PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p hp T a ha (indices i)) ∧
        1 ≤ nstar ∧ nstar ≤ N ∧ IsCompact K ∧ K ⊆ Θᶜ ∧
        K ⊆ (PParabolic.euclideanBall (n := n) D ×ˢ Ioo (-τ) τ) ∩ {z : PParabolic.Space n × ℝ | z.2 < 0} ∧
        ∃ O : Set (PParabolic.Space n × ℝ), IsOpen O ∧ (0 : PParabolic.Space n × ℝ) ∈ O ∧
          O ⊆ PParabolic.euclideanBall (n := n) D ×ˢ Ioo (-τ) τ ∧ Disjoint O K ∧
          (∀ z ∈ O, (H-a : EReal) ≤ PParabolic.balayage p D (-τ) (K.indicator (fun _ => H)) z) ∧
          ContinuousOn (fun z => PParabolic.balayage p D (-τ) (K.indicator (fun _ => H)) z) O ∧
          (∀ z ∈ O, 0 ≤ H-(PParabolic.balayage p D (-τ) (K.indicator (fun _ => H)) z).toReal ∧
            H-(PParabolic.balayage p D (-τ) (K.indicator (fun _ => H)) z).toReal ≤ a) := by
  classical
  obtain ⟨m,hm,hm3,hsmall,hselect⟩ := PParabolic.Boundary.Internal.Legacy.Sufficiency.finite_union_saturation_of_reception hn p hp L Cstar c₀ η hL hC hLs hc hc1 hη hη4 hrec
  refine ⟨m,hm,hm3,hsmall,?_⟩
  intro Θ hΘ hbΘ hzero
  dsimp only
  intro a H D τ ha hH hD hτ hdiv J₀
  obtain ⟨q,N,indices,hq,nstar,hmono,hchoice,hnpos,hnle,hKcompact,hKoutside,hKloc,
    O,hOopen,h0O,hOQ,hOK,hLower,hCont⟩ := hselect Θ hΘ hbΘ hzero a H D τ ha hH hD hτ hdiv J₀
  refine ⟨q,N,indices,hq,nstar,hmono,hchoice,hnpos,hnle,hKcompact,hKoutside,hKloc,
    O,hOopen,h0O,hOQ,hOK,hLower,hCont,?_⟩
  let T : PParabolic.IntrinsicData n p := ⟨Θ,L,Cstar,hΘ,hbΘ,hzero,hL,hC,hLs⟩
  let data : Fin N → PParabolic.CapacityDatum n := fun i => PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha (indices i) (q (indices i)) (hq i)
  let K : Set (PParabolic.Space n × ℝ) := ⋃ i : Fin N, if i.val < nstar then (data i).compactSet else ∅
  have hKQ : K ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall D) (-τ) τ := by
    intro z hz
    exact (hKloc hz).1
  let d : PParabolic.CapacityDatum n := ⟨D,-τ,τ,H,K,hD,by linarith,by linarith,hKcompact,hKQ⟩
  intro z hz
  have hzQ := hOQ hz
  have hzΩ : z ∈ PParabolic.Capacity.continuation d := ⟨hzQ.1,hzQ.2.1⟩
  have hb := (PParabolic.Capacity.Internal.Legacy.Capacity.compact_reduction_bounds p d).2.2.2.1 ⟨z,hzΩ⟩
  have htop : PParabolic.balayage p D (-τ) (K.indicator (fun _ => H)) z ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top H) hb.2
  have hbot : PParabolic.balayage p D (-τ) (K.indicator (fun _ => H)) z ≠ ⊥ :=
    ne_of_gt ((EReal.bot_lt_coe (0 : ℝ)).trans_le hb.1)
  have hcast := EReal.coe_toReal htop hbot
  have hup : (PParabolic.balayage p D (-τ) (K.indicator (fun _ => H)) z).toReal ≤ H := by
    apply EReal.coe_le_coe_iff.mp
    rw [hcast]
    exact hb.2
  have hlo : H-a ≤ (PParabolic.balayage p D (-τ) (K.indicator (fun _ => H)) z).toReal := by
    apply EReal.coe_le_coe_iff.mp
    rw [hcast]
    exact hLower z hz
  constructor <;> linarith


end Wiener.Sufficiency
