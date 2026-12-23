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
public import PParabolic.Boundary.Sufficiency.ParametricReceptionSelection
public import PParabolic.Boundary.Sufficiency.FiniteAccumulation
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Sufficiency
end Wiener.Sufficiency

public section
noncomputable section
namespace Wiener.Sufficiency
open Set Wiener Wiener.Capacity Wiener.Comparison
open scoped BigOperators

private theorem parametric_selected_admissible_reception {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (T : PParabolic.IntrinsicData n p) (c₀ η : ℝ)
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
        T.threshold * (q*R^n) < (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp cd).toReal →
        (2 < p.val → ∀ x ∈ PParabolic.euclideanBall (T.scale*R), ∀ t ∈ Icc (-s) (s/2),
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
  have hthreshold : T.threshold * (q * R^n) <
      (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp (PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j q hq)).toReal := by
    have hm := hmem.2.2.2
    change T.threshold * q * R^n < _ at hm
    simpa only [PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity,PParabolic.Capacity.Internal.Legacy.Sufficiency.capc_a, mul_assoc] using hm
  let D : PParabolic.CapacityDatum n :=
    { radius := 8*T.scale*R, bottom := -5*PParabolic.intrinsicTime j, top := PParabolic.intrinsicTime j,
      height := a, compactSet := PParabolic.intrinsicTestSet T j q hq,
      radius_pos := by
        have _hLpos : 0 < T.scale := by linarith [T.four_lt_scale]
        have _hRpos : 0 < R := ht.2.1
        positivity
      bottom_lt_top := by linarith [ht.1],
      height_pos := ha, isCompact := hK, subset := hKQ }
  have hD : D = PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j q hq := by
    dsimp [D,PParabolic.Capacity.Sufficiency.intrinsicCapacityData,R]
  have hbranch := hrecK (by
    change T.threshold * (q * R^n) < (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp D).toReal
    rw [hD]
    exact hthreshold)
  constructor
  · intro hp2 x hx t htime
    obtain ⟨hz,hval⟩ := hbranch.1 hp2 x hx t htime
    refine ⟨?_,?_⟩
    · simpa only [PParabolic.Capacity.cylinder, PParabolic.Capacity.Sufficiency.intrinsicCapacityData, R] using hz
    · simpa only [PParabolic.capacitaryPotential, PParabolic.Capacity.obstacle, PParabolic.Capacity.Sufficiency.intrinsicCapacityData, R, ht.2.2] using hval
  · intro hp2 x hx t htime
    obtain ⟨hz,hval⟩ := hbranch.2 hp2 x hx t htime
    refine ⟨?_,?_⟩
    · simpa only [PParabolic.Capacity.cylinder, PParabolic.Capacity.Sufficiency.intrinsicCapacityData, R] using hz
    · simpa only [PParabolic.capacitaryPotential, PParabolic.Capacity.obstacle, PParabolic.Capacity.Sufficiency.intrinsicCapacityData, R, ht.2.2] using hval

/-- Apply finite accumulation to the selected intrinsic compact cylinders. -/
theorem _root_.PParabolic.Boundary.Internal.Sufficiency.finite_saturation_accumulation_application_of_reception {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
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
        let α : ℝ := if 2 < p.val then 1 else c₀
        let δ : Fin N → ℝ := fun i => α * q (indices i)
        let data : Fin N → PParabolic.CapacityDatum n := fun i =>
          PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha (indices i) (q (indices i)) (hq i)
        let G : Fin N → Set (PParabolic.Space n × ℝ) := fun i =>
          if 2 < p.val then
            PParabolic.euclideanBall (n := n) (L * PParabolic.intrinsicRadius p (indices i) (q (indices i)) (hq i)) ×ˢ
              Icc (-PParabolic.intrinsicTime (indices i)) (PParabolic.intrinsicTime (indices i)/2)
          else
            PParabolic.euclideanBall (n := n) (PParabolic.intrinsicRadius p (indices i) (q (indices i)) (hq i)) ×ˢ
              Icc (-η*PParabolic.intrinsicTime (indices i)) (η*PParabolic.intrinsicTime (indices i))
        let K : Set (PParabolic.Space n × ℝ) := ⋃ i : Fin N, if i.val < nstar then (data i).compactSet else ∅
        StrictMono indices ∧ (∀ i, J₀ ≤ indices i ∧ q (indices i) ∈ PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p hp T a ha (indices i)) ∧
        (∀ i, 0 < δ i ∧ δ i ≤ a) ∧ H-a < ∑ i : Fin N, δ i ∧
        1 ≤ nstar ∧ nstar ≤ N ∧
        (∀ k, k < nstar → PParabolic.Boundary.Internal.Sufficiency.prefixSum δ k ≤ H-a) ∧
        PParabolic.Boundary.Internal.Sufficiency.prefixSum δ 0 = 0 ∧ H-a < PParabolic.Boundary.Internal.Sufficiency.prefixSum δ nstar ∧
        PParabolic.Boundary.Internal.Sufficiency.prefixSum δ (nstar-1) ≤ H-a ∧ PParabolic.Boundary.Internal.Sufficiency.prefixSum δ nstar ≤ H ∧
        IsCompact K ∧ K ⊆ (PParabolic.euclideanBall (n := n) D ×ˢ Ioo (-τ) τ) ∩ {z : PParabolic.Space n × ℝ | z.2 < 0} ∧
        K ⊆ Θᶜ ∧
        (∀ i, closure (PParabolic.Capacity.cylinder (data i)) ⊆ PParabolic.euclideanBall (n := n) D ×ˢ Ioo (-τ) τ) ∧
        (∀ i, G i ⊆ PParabolic.Capacity.cylinder (data i)) ∧
        (∀ i z, z ∈ G i → ∃ hz : z ∈ PParabolic.Capacity.cylinder (data i),
          (δ i : EReal) ≤ PParabolic.capacitaryPotential p (data i) ⟨z,hz⟩) ∧
        (∀ i j : Fin N, j.val = i.val+1 → PParabolic.Capacity.cylinder (data j) ⊆ G i) ∧
        (∀ w : PParabolic.Space n × ℝ → EReal,
          (∀ i, PParabolic.IsSuperparabolic p (PParabolic.Capacity.cylinder (data i)) w) →
          (∀ i z, z ∈ PParabolic.Capacity.cylinder (data i) → (0 : EReal) ≤ w z) →
          (∀ z ∈ K, (H : EReal) ≤ w z) →
          ∀ i, i.val < nstar → ∀ z ∈ G i,
            (PParabolic.Boundary.Internal.Sufficiency.prefixSum δ (i.val+1) : EReal) ≤ w z) := by
  classical
  obtain ⟨m,hm,hm3,hsmall,hselect⟩ := PParabolic.Boundary.Internal.Sufficiency.finite_saturation_selection_of_reception hn p hp L Cstar c₀ η hL hC hLs hc hc1 hη hη4 hrec
  refine ⟨m,hm,hm3,hsmall,?_⟩
  intro Θ hΘ hbΘ hzero
  dsimp only
  intro a H D τ ha hH hD hτ hdiv J₀
  let T : PParabolic.IntrinsicData n p := ⟨Θ,L,Cstar,hΘ,hbΘ,hzero,hL,hC,hLs⟩
  obtain ⟨q,B,I,N,indices,hq,hBdiv,hloc,hIB,hlarge,hmono,hmem,hsum,hchain⟩ :=
    hselect Θ hΘ hbΘ hzero a H D τ ha hH hD hτ hdiv J₀
  have hchosen (i : Fin N) := hq (indices i) (hIB _ (hmem i))
  have hqpos (i : Fin N) : 0 < q (indices i) := by
    have h := hchosen i
    linarith [h.2.1,h.2.2.2.1]
  let α : ℝ := if 2 < p.val then 1 else c₀
  let δ : Fin N → ℝ := fun i => α * q (indices i)
  let data : Fin N → PParabolic.CapacityDatum n := fun i => PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha (indices i) (q (indices i)) (hqpos i)
  let G : Fin N → Set (PParabolic.Space n × ℝ) := fun i =>
    if 2 < p.val then
      PParabolic.euclideanBall (n := n) (L * PParabolic.intrinsicRadius p (indices i) (q (indices i)) (hqpos i)) ×ˢ
        Icc (-PParabolic.intrinsicTime (indices i)) (PParabolic.intrinsicTime (indices i)/2)
    else
      PParabolic.euclideanBall (n := n) (PParabolic.intrinsicRadius p (indices i) (q (indices i)) (hqpos i)) ×ˢ
        Icc (-η*PParabolic.intrinsicTime (indices i)) (η*PParabolic.intrinsicTime (indices i))
  have hα : 0 < α ∧ α ≤ 1 := by dsimp [α]; split_ifs <;> constructor <;> linarith
  have hδ : ∀ i, 0 < δ i ∧ δ i ≤ a := by
    intro i
    have h := hchosen i
    refine ⟨mul_pos hα.1 (hqpos i), ?_⟩
    exact (mul_le_of_le_one_left (hqpos i).le hα.2).trans (h.2.2.2.2.1.trans h.2.2.2.2.2)
  have hN : 1 ≤ N := by
    by_contra hh
    have hN0 : N = 0 := by omega
    subst N
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum
    linarith
  have hrec' (i : Fin N) := Wiener.Sufficiency.parametric_selected_admissible_reception hn p hp T c₀ η hrec a ha
      (indices i) (q (indices i)) (hqpos i) (hchosen i).2.2.1
  have hrecv : ∀ i z, z ∈ G i → ∃ hz : z ∈ PParabolic.Capacity.cylinder (data i), (δ i : EReal) ≤ PParabolic.capacitaryPotential p (data i) ⟨z,hz⟩ := by
    intro i z hz
    by_cases hp2 : 2 < p.val
    · have hz' := hz
      simp only [G, if_pos hp2, Set.mem_prod] at hz'
      obtain ⟨hzQ,hval⟩ := (hrec' i).1 hp2 z.1 hz'.1 z.2 hz'.2
      refine ⟨hzQ, ?_⟩
      simpa [δ,α,hp2,data] using hval
    · have hp2' : p.val < 2 := by rcases hp with h | h <;> linarith
      have hz' := hz
      simp only [G, if_neg hp2, Set.mem_prod] at hz'
      obtain ⟨hzQ,hval⟩ := (hrec' i).2 hp2' z.1 hz'.1 z.2 hz'.2
      refine ⟨hzQ, ?_⟩
      simpa [δ,α,hp2,data] using hval
  have hG : ∀ i, G i ⊆ PParabolic.Capacity.cylinder (data i) := by
    intro i z hz
    exact (hrecv i z hz).choose
  have hchain' : ∀ i j : Fin N, j.val = i.val+1 → PParabolic.Capacity.cylinder (data j) ⊆ G i := by
    intro i j hij z hz
    have h := hchain i j hij
    have hh := h.2.2.2 (hqpos i) (hqpos j)
    by_cases hp2 : 2 < p.val
    · have hz' : z ∈ closure (PParabolic.intrinsicTestCylinder T (indices j) (q (indices j)) (hqpos j)) :=
        subset_closure (by simpa [data, PParabolic.Capacity.Sufficiency.intrinsicCapacityData, PParabolic.Capacity.cylinder, PParabolic.intrinsicTestCylinder] using hz)
      have ht := Set.prod_mono subset_rfl Set.Ioo_subset_Icc_self (hh.1 hp2 hz')
      simpa [G, hp2, PParabolic.intrinsicRadius, T] using ht
    · have hp2' : p.val < 2 := by rcases hp with h | h <;> linarith
      have hz' : z ∈ closure (PParabolic.intrinsicTestCylinder T (indices j) (q (indices j)) (hqpos j)) :=
        subset_closure (by simpa [data, PParabolic.Capacity.Sufficiency.intrinsicCapacityData, PParabolic.Capacity.cylinder, PParabolic.intrinsicTestCylinder] using hz)
      have ht := (hh.2 hp2').2 ((hh.2 hp2').1 hz')
      simpa [G, hp2, PParabolic.intrinsicRadius] using ht
  have hrec'' : ∀ i z (hz : z ∈ G i), (δ i : EReal) ≤ PParabolic.capacitaryPotential p (data i) ⟨z,hG i hz⟩ := by
    intro i z hz
    obtain ⟨hzQ,hv⟩ := hrecv i z hz
    exact hv
  have htotal : H-a < ∑ i : Fin N, δ i := hsum
  obtain ⟨nstar,hstarpos,hstarle,hbefore,hcross,hprev,hupper,hmin,hmajor⟩ :=
    PParabolic.Boundary.Internal.Sufficiency.finite_accumulation_source hn p hp a H ha hH N hN δ hδ data (by intro i; rfl) G hG hrec'' hchain' htotal
  let K : Set (PParabolic.Space n × ℝ) := ⋃ i : Fin N, if i.val < nstar then (data i).compactSet else ∅
  have hKcompact : IsCompact K := by
    apply isCompact_iUnion
    intro i
    split_ifs
    · exact (data i).isCompact
    · exact isCompact_empty
  have hKloc : K ⊆ (PParabolic.euclideanBall (n := n) D ×ˢ Ioo (-τ) τ) ∩ {z : PParabolic.Space n × ℝ | z.2 < 0} := by
    intro z hz
    simp only [K, mem_iUnion] at hz
    obtain ⟨i,hi⟩ := hz
    split_ifs at hi with his
    · exact (hloc (indices i) (hIB _ (hmem i)) (hqpos i)).2.2 hi
    · exact hi.elim
  have hKΘ : K ⊆ Θᶜ := by
    intro z hz
    simp only [K, mem_iUnion] at hz
    obtain ⟨i,hi⟩ := hz
    split_ifs at hi with his
    · exact hi.1
    · exact hi.elim
  refine ⟨q,N,indices,hqpos,nstar,hmono,?_,hδ,htotal,hstarpos,hstarle,hbefore,PParabolic.Boundary.Internal.Sufficiency.prefixSum_zero δ,hcross,hprev,hupper,hKcompact,hKloc,hKΘ,?_,hG,hrecv,hchain',?_⟩
  · intro i
    exact ⟨(hchosen i).1,(hchosen i).2.2.1⟩
  · intro i
    simpa [data, PParabolic.Capacity.Sufficiency.intrinsicCapacityData, PParabolic.Capacity.cylinder, PParabolic.intrinsicTestCylinder] using
      (hloc (indices i) (hIB _ (hmem i)) (hqpos i)).1
  · intro w hw hw0 hwK
    apply hmajor w hw hw0
    intro i hi z hz
    apply hwK z
    simp only [mem_iUnion]
    exact ⟨i, by simpa [hi] using hz⟩


end Wiener.Sufficiency
