/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Sufficiency.DivergenceRegularityConclusion
public import PParabolic.Boundary.Sufficiency.ParametricReceptionSmallDefect
public import PParabolic.Boundary.Sufficiency.FiniteUnionLocalization
public import PParabolic.Boundary.Sufficiency.IntrinsicTest
public import PParabolic.Boundary.Sufficiency.SelectedCylinderContainment
public import PParabolic.Boundary.Selection.FiniteSelection
public import PParabolic.Boundary.Reception.CapacitaryReception
public import PParabolic.Boundary.Sufficiency.FiniteAccumulation
public import PParabolic.Boundary.Sufficiency.FiniteUnionSaturationPerronBound
public import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialOffSet
public import PParabolic.Supersolutions.ConstantFutureExtension
public import PParabolic.Perron.Perron
import PParabolic.Boundary.Regular.PastRegularity
public import PParabolic.Boundary.Sufficiency.DivergencePerronOrderUse
import PParabolic.Boundary.Sufficiency.BoundaryPreparation
import PParabolic.Perron.PerronInterior
namespace Wiener
end Wiener
namespace Wiener.Sufficiency
end Wiener.Sufficiency

public section
noncomputable section
namespace Wiener.Sufficiency
open Set Filter Wiener Wiener.Capacity Wiener.Comparison Wiener.PotentialTheory
open scoped BigOperators Topology
private theorem divergence_small_defect_past_compatible_of_reception
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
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
    (∃ m : ℕ, 0 < m ∧ (2 < p.val → 3 ≤ m) ∧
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
            H-(PParabolic.balayage p D (-τ) (K.indicator (fun _ => H)) z).toReal ≤ a)) ∧
      ∀ (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ) (hbΘ : Bornology.IsBounded Θ)
        (h0 : (0 : PParabolic.Space n × ℝ) ∈ frontier Θ),
        ((0 : PParabolic.Space n × ℝ) ∉ frontier (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ) → PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p Θ ⟨0,h0⟩) ∧
        ∀ hPast : (0 : PParabolic.Space n × ℝ) ∈ frontier (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ),
          let T : PParabolic.IntrinsicData n p := ⟨Θ,L,Cstar,hΘ,hbΘ,h0,hL,hC,hLs⟩
          let TP : PParabolic.IntrinsicData n p := ⟨PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ,L,Cstar,
            hΘ.inter (isOpen_Iio.preimage continuous_snd),hbΘ.subset inter_subset_left,
            hPast,hL,hC,hLs⟩
          (PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ) ⟨0,hPast⟩ → PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p Θ ⟨0,h0⟩) ∧
          (∀ j q (hq : 0 < q), PParabolic.intrinsicTestSet T j q hq = PParabolic.intrinsicTestSet TP j q hq) ∧
          (∀ (a : ℝ) (ha : 0 < a) j, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j = PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp TP a ha j) ∧
          (∀ (a : ℝ) (ha : 0 < a),
            PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha) →
            PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp TP a ha)) := by
  obtain ⟨m,hm,hm3,hsmall,hselect⟩ := PParabolic.Boundary.Internal.Sufficiency.divergence_regularity_small_defect_of_reception hn p hp L Cstar c₀ η hL hC hLs hc hc1 hη hη4 hrec
  refine ⟨⟨m,hm,hm3,hsmall,hselect⟩,?_⟩
  intro Θ hΘ hbΘ h0
  have hne : Θ.Nonempty := by
    by_contra h
    have he : Θ = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    simp [he] at h0
  have hpast := PParabolic.Boundary.Internal.Comparison.past_regularity_source hn p hp Θ hne hΘ hbΘ h0
  refine ⟨hpast.2,?_⟩
  intro hPast
  dsimp only
  let T : PParabolic.IntrinsicData n p := ⟨Θ,L,Cstar,hΘ,hbΘ,h0,hL,hC,hLs⟩
  let TP : PParabolic.IntrinsicData n p := ⟨PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ,L,Cstar,
    hΘ.inter (isOpen_Iio.preimage continuous_snd),hbΘ.subset inter_subset_left,hPast,hL,hC,hLs⟩
  have hK (j : ℕ) (q : ℝ) (hq : 0 < q) : PParabolic.intrinsicTestSet T j q hq = PParabolic.intrinsicTestSet TP j q hq := by
    simpa only [PParabolic.intrinsicTestSet,T,TP] using PParabolic.Boundary.Internal.Sufficiency.intrinsic_small_defect_past_slice_source Θ j (PParabolic.intrinsicRadius p j q hq)
  have hdata (a : ℝ) (ha : 0 < a) (j : ℕ) (q : ℝ) (hq : 0 < q) :
      PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j q hq = PParabolic.Capacity.Sufficiency.intrinsicCapacityData TP a ha j q hq := by
    unfold PParabolic.Capacity.Sufficiency.intrinsicCapacityData
    simp only [T,TP,hK]
  have hcap (a : ℝ) (ha : 0 < a) (j : ℕ) (q : ℝ) (hq : 0 < q) :
      PParabolic.Capacity.Internal.Legacy.Sufficiency.capc_a hn p hp T a ha j q hq = PParabolic.Capacity.Internal.Legacy.Sufficiency.capc_a hn p hp TP a ha j q hq := by
    unfold PParabolic.Capacity.Internal.Legacy.Sufficiency.capc_a
    rw [hdata a ha j q hq]
  have hadm (a : ℝ) (ha : 0 < a) (j : ℕ) :
      PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p hp T a ha j = PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p hp TP a ha j := by
    ext q
    simp only [PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet,Set.mem_ofPred_eq]
    constructor <;> rintro ⟨hj,hq,hqa,hcapq⟩ <;> refine ⟨hj,hq,hqa,?_⟩
    · simpa only [hcap a ha j q hq,T,TP] using hcapq
    · simpa only [hcap a ha j q hq,T,TP] using hcapq
  have hom (a : ℝ) (ha : 0 < a) (j : ℕ) :
      PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j = PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp TP a ha j := by
    simp only [PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a,hadm a ha j]
  refine ⟨hpast.1 hPast,hK,hom,?_⟩
  intro a ha hdiv
  change PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp TP a ha)
  change PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha) at hdiv
  rw [← funext (hom a ha)]
  exact hdiv



private theorem divergence_regularity_local_squeeze_of_reception {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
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
    ∀ (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ) (hbΘ : Bornology.IsBounded Θ)
        (hzero : (0 : PParabolic.Space n × ℝ) ∈ frontier Θ)
        (hPast : (0 : PParabolic.Space n × ℝ) ∈ frontier (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ)),
      let T : PParabolic.IntrinsicData n p := ⟨Θ,L,Cstar,hΘ,hbΘ,hzero,hL,hC,hLs⟩
      (∀ k : ℕ, ∀ hk : 0 < k,
        PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries
          (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T (1/(k:ℝ)) (by positivity))) →
      ∀ (f : C(frontier (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ), ℝ)) (ε : ℝ), 0 < ε →
      ∃ (k : ℕ) (d : PParabolic.CapacityDatum n) (O : Set (PParabolic.Space n × ℝ)),
        0 < k ∧ 1/(k:ℝ) < ε ∧ 1/(k:ℝ) < d.height ∧ 0 < d.top ∧ d.compactSet ⊆ Θᶜ ∧
        IsOpen O ∧ (0 : PParabolic.Space n × ℝ) ∈ O ∧ O ⊆ PParabolic.Capacity.cylinder d ∧ Disjoint O d.compactSet ∧
        (∃ hk' : 0 < k, ∃ (q : ℕ → ℝ) (N : ℕ) (indices : Fin N → ℕ)
          (hq : ∀ i, 0 < q (indices i)) (nstar : ℕ),
          StrictMono indices ∧
          (∀ i, q (indices i) ∈ PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p hp T (1/(k:ℝ)) (by positivity) (indices i)) ∧
          1 ≤ nstar ∧ nstar ≤ N ∧
          d.compactSet = ⋃ i : Fin N, if i.val < nstar then
            (PParabolic.Capacity.Sufficiency.intrinsicCapacityData T (1/(k:ℝ)) (by positivity) (indices i) (q (indices i)) (hq i)).compactSet else ∅) ∧
        let D := PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ
        let G := D ∩ PParabolic.Capacity.cylinder d
        let P : PParabolic.Space n × ℝ → ℝ := fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
        let f0 := f ⟨0,hPast⟩
        let M : ℝ := (by
          letI : CompactSpace (frontier D) := isCompact_iff_compactSpace.mp
            ((hbΘ.subset (show D ⊆ Θ from inter_subset_left)).isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure)
          exact ‖f‖ + |f0| + 3)
        let U : PParabolic.Space n × ℝ → EReal := PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G (fun _ => (M : EReal))
          (fun y => ((min M (f0 + ε + d.height - P y) : ℝ) : EReal))
        let V : PParabolic.Space n × ℝ → EReal := fun z => -PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G (fun _ => (M : EReal))
          (fun y => ((min M (-f0 + ε + d.height - P y) : ℝ) : EReal)) z
        (M + 1 < f0 + ε + d.height) ∧
        (f0 - ε - d.height < -M - 1) ∧
        (∀ z ∈ O, 0 ≤ d.height - P z ∧ d.height - P z ≤ 1/(k:ℝ)) ∧
        (∀ z ∈ D, V z ≤ PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p D f z ∧
          PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p D f z ≤ PParabolic.Perron.Internal.PotentialTheory.upperPerronEnvelope hn p D f z ∧
          PParabolic.Perron.Internal.PotentialTheory.upperPerronEnvelope hn p D f z ≤ U z) ∧
        (∀ z ∈ D ∩ O, ((f0 - ε - 1/(k:ℝ) : ℝ) : EReal) ≤ V z ∧
          V z ≤ PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p D f z ∧
          PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p D f z ≤ PParabolic.Perron.Internal.PotentialTheory.upperPerronEnvelope hn p D f z ∧
          PParabolic.Perron.Internal.PotentialTheory.upperPerronEnvelope hn p D f z ≤ U z ∧
          U z ≤ ((f0 + ε + 1/(k:ℝ) : ℝ) : EReal)) := by
  classical
  obtain ⟨⟨m,hm,hm3,hsmall,hselect⟩,hpast⟩ := divergence_small_defect_past_compatible_of_reception hn p hp L Cstar c₀ η hL hC hLs hc hc1 hη hη4 hrec
  intro Θ hΘ hbΘ hzero hPast
  dsimp only
  intro hdiv f ε hε
  let D := PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ
  have hDopen : IsOpen D := hΘ.inter (isOpen_Iio.preimage continuous_snd)
  have hDbdd : Bornology.IsBounded D := hbΘ.subset inter_subset_left
  let : CompactSpace (frontier D) := isCompact_iff_compactSpace.mp
    (hDbdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure)
  obtain ⟨_hbound,k,r,τ,_M,_H,hk,hkε,hr,hτ,hOsc,_hM,_hH,_hu,_hl⟩ :=
    PParabolic.Boundary.Internal.Sufficiency.exists_boundary_preparation D hDopen hDbdd hPast f ε hε
  let a : ℝ := 1/(k:ℝ)
  have ha : 0 < a := by dsimp [a]; positivity
  let f0 : ℝ := f ⟨0,hPast⟩
  let M : ℝ := ‖f‖ + |f0| + 3
  let H : ℝ := M + |f0| + ε + a + 3
  have hM : ‖f‖ + |f0| + 2 < M := by dsimp [M]; linarith
  have hH : a < H := by dsimp [H,M]; linarith [norm_nonneg f,abs_nonneg f0]
  have hu : M + 1 < f0 + ε + H := by dsimp [H]; linarith [neg_abs_le f0,ha]
  have hl : f0 - ε - H < -M - 1 := by dsimp [H]; linarith [le_abs_self f0,ha]
  obtain ⟨q,N,indices,hq,nstar,hmono,hchoice,hnpos,hnle,hKcompact,hKoutside,hKloc,
    O,hOopen,h0O,hOQ,hOK,hLower,hCont,hDefect⟩ :=
      hselect Θ hΘ hbΘ hzero a H r τ ha hH hr hτ (hdiv k hk) 0
  let T : PParabolic.IntrinsicData n p := ⟨Θ,L,Cstar,hΘ,hbΘ,hzero,hL,hC,hLs⟩
  let data : Fin N → PParabolic.CapacityDatum n := fun i => PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha (indices i) (q (indices i)) (hq i)
  let K : Set (PParabolic.Space n × ℝ) := ⋃ i : Fin N, if i.val < nstar then (data i).compactSet else ∅
  have hKQ : K ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall r) (-τ) τ := fun z hz => (hKloc hz).1
  let d : PParabolic.CapacityDatum n := ⟨r,-τ,τ,H,K,hr,by linarith,by linarith,hKcompact,hKQ⟩
  have hOQ' : O ⊆ PParabolic.Capacity.cylinder d := hOQ
  have hOsc' : ∀ ξ : frontier D, (ξ : PParabolic.Space n × ℝ) ∈ closure (PParabolic.Capacity.cylinder d) → |f ξ - f0| < ε := by
    simpa [d,f0,PParabolic.Capacity.cylinder,PParabolic.spaceTimeCylinder] using hOsc
  have hporder := PParabolic.Boundary.Internal.Sufficiency.divergence_regularity_global_perron_use_source hn p hp Θ hΘ hbΘ d hτ hKoutside f hPast ε M hε hM hu hl hOsc'
  have hDefect' : ∀ z ∈ O, 0 ≤ d.height - (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal ∧
      d.height - (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal ≤ 1/(k:ℝ) := by
    intro z hz
    exact hDefect z hz
  have hPin : ∃ hk' : 0 < k, ∃ (q : ℕ → ℝ) (N : ℕ) (indices : Fin N → ℕ)
      (hq : ∀ i, 0 < q (indices i)) (nstar : ℕ), StrictMono indices ∧
      (∀ i, q (indices i) ∈ PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p hp T (1/(k:ℝ)) (by positivity) (indices i)) ∧
      1 ≤ nstar ∧ nstar ≤ N ∧
      d.compactSet = ⋃ i : Fin N, if i.val < nstar then
        (PParabolic.Capacity.Sufficiency.intrinsicCapacityData T (1/(k:ℝ)) (by positivity) (indices i) (q (indices i)) (hq i)).compactSet else ∅ := by
    exact ⟨hk,q,N,indices,hq,nstar,hmono,fun i => (hchoice i).2,hnpos,hnle,rfl⟩
  refine ⟨k,d,O,hk,hkε,hH,hτ,hKoutside,hOopen,h0O,hOQ',hOK,hPin,hu,hl,hDefect',hporder,?_⟩
  intro z hz
  have hbounds : ((f0 - ε - a : ℝ) : EReal) ≤
      -PParabolic.Dirichlet.Internal.Comparison.pastedMinimum (D ∩ PParabolic.Capacity.cylinder d) (fun _ => (M : EReal))
        (fun y => ((min M (-f0 + ε + H - (PParabolic.balayage p r (-τ) (K.indicator (fun _ => H)) y).toReal) : ℝ) : EReal)) z ∧
    PParabolic.Dirichlet.Internal.Comparison.pastedMinimum (D ∩ PParabolic.Capacity.cylinder d) (fun _ => (M : EReal))
        (fun y => ((min M (f0 + ε + H - (PParabolic.balayage p r (-τ) (K.indicator (fun _ => H)) y).toReal) : ℝ) : EReal)) z ≤
      ((f0 + ε + a : ℝ) : EReal) := by
    have hzG : z ∈ D ∩ PParabolic.Capacity.cylinder d := ⟨hz.1,hOQ' hz.2⟩
    have hdef := hDefect z hz.2
    dsimp only [d,PParabolic.Capacity.obstacle] at hdef
    change ((f0 - ε - a : ℝ) : EReal) ≤
        -PParabolic.Dirichlet.Internal.Comparison.pastedMinimum (D ∩ PParabolic.Capacity.cylinder d) (fun _ => (M : EReal))
          (fun y => ((min M (-f0 + ε + H - (PParabolic.balayage p r (-τ) (K.indicator (fun _ => H)) y).toReal) : ℝ) : EReal)) z ∧
      PParabolic.Dirichlet.Internal.Comparison.pastedMinimum (D ∩ PParabolic.Capacity.cylinder d) (fun _ => (M : EReal))
          (fun y => ((min M (f0 + ε + H - (PParabolic.balayage p r (-τ) (K.indicator (fun _ => H)) y).toReal) : ℝ) : EReal)) z ≤
        ((f0 + ε + a : ℝ) : EReal)
    have hdef' : H - (PParabolic.balayage p r (-τ) (K.indicator (fun _ => H)) z).toReal ≤ a := by
      exact hdef.2
    simp only [PParabolic.Dirichlet.Internal.Comparison.pastedMinimum, if_pos hzG]
    constructor
    · have hreal : f0 - ε - a ≤ -(min M (-f0 + ε + H - (PParabolic.balayage p r (-τ) (K.indicator (fun _ => H)) z).toReal)) := by
        have hh := min_le_right M (-f0 + ε + H - (PParabolic.balayage p r (-τ) (K.indicator (fun _ => H)) z).toReal)
        linarith
      have he := EReal.neg_le_neg_iff.mpr (min_le_right (M : EReal) ((min M (-f0 + ε + H - (PParabolic.balayage p r (-τ) (K.indicator (fun _ => H)) z).toReal) : ℝ) : EReal))
      exact (EReal.coe_le_coe_iff.mpr hreal).trans (by simpa only [EReal.coe_neg] using he)
    · have hreal : min M (f0 + ε + H - (PParabolic.balayage p r (-τ) (K.indicator (fun _ => H)) z).toReal) ≤ f0 + ε + a := by
        have hh := min_le_right M (f0 + ε + H - (PParabolic.balayage p r (-τ) (K.indicator (fun _ => H)) z).toReal)
        linarith
      exact (min_le_right _ _).trans (EReal.coe_le_coe_iff.mpr hreal)
  have ho := hporder z hz.1
  exact ⟨hbounds.1,ho.1,ho.2.1,ho.2.2,hbounds.2⟩



private theorem divergence_regularity_limits_of_reception {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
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
    (∀ (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ) (hbΘ : Bornology.IsBounded Θ)
        (hzero : (0 : PParabolic.Space n × ℝ) ∈ frontier Θ)
        (hPast : (0 : PParabolic.Space n × ℝ) ∈ frontier (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ)),
      let T : PParabolic.IntrinsicData n p := ⟨Θ,L,Cstar,hΘ,hbΘ,hzero,hL,hC,hLs⟩
      (∀ k : ℕ, ∀ hk : 0 < k,
        PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries
          (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T (1/(k:ℝ)) (by positivity))) →
      ∀ (f : C(frontier (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ), ℝ)) (ε : ℝ), 0 < ε →
      ∃ (k : ℕ) (d : PParabolic.CapacityDatum n) (O : Set (PParabolic.Space n × ℝ)),
        0 < k ∧ 1/(k:ℝ) < ε ∧ 1/(k:ℝ) < d.height ∧ 0 < d.top ∧ d.compactSet ⊆ Θᶜ ∧
        IsOpen O ∧ (0 : PParabolic.Space n × ℝ) ∈ O ∧ O ⊆ PParabolic.Capacity.cylinder d ∧ Disjoint O d.compactSet ∧
        (∃ hk' : 0 < k, ∃ (q : ℕ → ℝ) (N : ℕ) (indices : Fin N → ℕ)
          (hq : ∀ i, 0 < q (indices i)) (nstar : ℕ),
          StrictMono indices ∧
          (∀ i, q (indices i) ∈ PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p hp T (1/(k:ℝ)) (by positivity) (indices i)) ∧
          1 ≤ nstar ∧ nstar ≤ N ∧
          d.compactSet = ⋃ i : Fin N, if i.val < nstar then
            (PParabolic.Capacity.Sufficiency.intrinsicCapacityData T (1/(k:ℝ)) (by positivity) (indices i) (q (indices i)) (hq i)).compactSet else ∅) ∧
        let D := PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ
        let G := D ∩ PParabolic.Capacity.cylinder d
        let P : PParabolic.Space n × ℝ → ℝ := fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
        let f0 := f ⟨0,hPast⟩
        let M : ℝ := (by
          letI : CompactSpace (frontier D) := isCompact_iff_compactSpace.mp
            ((hbΘ.subset (show D ⊆ Θ from inter_subset_left)).isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure)
          exact ‖f‖ + |f0| + 3)
        let U : PParabolic.Space n × ℝ → EReal := PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G (fun _ => (M : EReal))
          (fun y => ((min M (f0 + ε + d.height - P y) : ℝ) : EReal))
        let V : PParabolic.Space n × ℝ → EReal := fun z => -PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G (fun _ => (M : EReal))
          (fun y => ((min M (-f0 + ε + d.height - P y) : ℝ) : EReal)) z
        (M + 1 < f0 + ε + d.height) ∧
        (f0 - ε - d.height < -M - 1) ∧
        (∀ z ∈ O, 0 ≤ d.height - P z ∧ d.height - P z ≤ 1/(k:ℝ)) ∧
        (∀ z ∈ D, V z ≤ PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p D f z ∧
          PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p D f z ≤ PParabolic.Perron.Internal.PotentialTheory.upperPerronEnvelope hn p D f z ∧
          PParabolic.Perron.Internal.PotentialTheory.upperPerronEnvelope hn p D f z ≤ U z) ∧
        (∀ z ∈ D ∩ O, ((f0 - ε - 1/(k:ℝ) : ℝ) : EReal) ≤ V z ∧
          V z ≤ PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p D f z ∧
          PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p D f z ≤ PParabolic.Perron.Internal.PotentialTheory.upperPerronEnvelope hn p D f z ∧
          PParabolic.Perron.Internal.PotentialTheory.upperPerronEnvelope hn p D f z ≤ U z ∧
          U z ≤ ((f0 + ε + 1/(k:ℝ) : ℝ) : EReal))) ∧
      ∀ (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ) (hbΘ : Bornology.IsBounded Θ)
        (hzero : (0 : PParabolic.Space n × ℝ) ∈ frontier Θ),
      let T : PParabolic.IntrinsicData n p := ⟨Θ,L,Cstar,hΘ,hbΘ,hzero,hL,hC,hLs⟩
      (∀ k : ℕ, ∀ hk : 0 < k,
        PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries
          (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T (1/(k:ℝ)) (by positivity))) →
      PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p Θ ⟨0,hzero⟩ ∧
      ∀ hPast : (0 : PParabolic.Space n × ℝ) ∈ frontier (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ),
        ∀ f : C(frontier (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ), ℝ),
          Tendsto (PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ) f)
            (𝓝[PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ] (0 : PParabolic.Space n × ℝ)) (𝓝 (f ⟨0,hPast⟩ : EReal)) ∧
          Tendsto (PParabolic.Perron.Internal.PotentialTheory.upperPerronEnvelope hn p (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ) f)
            (𝓝[PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ] (0 : PParabolic.Space n × ℝ)) (𝓝 (f ⟨0,hPast⟩ : EReal)) ∧
          ∀ ε : ℝ, 0 < ε →
            ((f ⟨0,hPast⟩-2*ε : ℝ) : EReal) ≤
              Filter.liminf (PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ) f)
                (𝓝[PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ] (0 : PParabolic.Space n × ℝ)) ∧
            Filter.liminf (PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ) f)
                (𝓝[PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ] (0 : PParabolic.Space n × ℝ)) ≤
              Filter.limsup (PParabolic.Perron.Internal.PotentialTheory.upperPerronEnvelope hn p (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ) f)
                (𝓝[PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ] (0 : PParabolic.Space n × ℝ)) ∧
            Filter.limsup (PParabolic.Perron.Internal.PotentialTheory.upperPerronEnvelope hn p (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ) f)
                (𝓝[PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ] (0 : PParabolic.Space n × ℝ)) ≤
              ((f ⟨0,hPast⟩+2*ε : ℝ) : EReal) := by
  classical
  obtain hsel := divergence_regularity_local_squeeze_of_reception hn p hp L Cstar c₀ η hL hC hLs hc hc1 hη hη4 hrec
  refine ⟨hsel,?_⟩
  intro Θ hΘ hbΘ hzero
  dsimp only
  intro hdiv
  have hne : Θ.Nonempty := by
    by_contra h
    have he : Θ = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    simp [he] at hzero
  have hpast := PParabolic.Boundary.Internal.Comparison.past_regularity_source hn p hp Θ hne hΘ hbΘ hzero
  have hlimits (hPast : (0 : PParabolic.Space n × ℝ) ∈ frontier (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ))
      (f : C(frontier (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ), ℝ)) :
      Tendsto (PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ) f)
        (𝓝[PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ] (0 : PParabolic.Space n × ℝ)) (𝓝 (f ⟨0,hPast⟩ : EReal)) ∧
      Tendsto (PParabolic.Perron.Internal.PotentialTheory.upperPerronEnvelope hn p (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ) f)
        (𝓝[PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ] (0 : PParabolic.Space n × ℝ)) (𝓝 (f ⟨0,hPast⟩ : EReal)) := by
    let D := PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ
    let f0 : ℝ := f ⟨0,hPast⟩
    have hsqueeze (ε : ℝ) (hε : 0 < ε) :
        ∀ᶠ z in 𝓝[D] (0 : PParabolic.Space n × ℝ),
          ((f0-2*ε : ℝ) : EReal) ≤ PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p D f z ∧
          PParabolic.Perron.Internal.PotentialTheory.upperPerronEnvelope hn p D f z ≤ ((f0+2*ε : ℝ) : EReal) := by
      obtain ⟨k,d,O,hk,hkε,hHeight,htop,hK,hO,h0O,hOQ,hOK,hPin,hUp,hDown,hDef,horder,hloc⟩ :=
        hsel Θ hΘ hbΘ hzero hPast hdiv f ε hε
      have hOn : O ∈ 𝓝[D] (0 : PParabolic.Space n × ℝ) := nhdsWithin_le_nhds (hO.mem_nhds h0O)
      filter_upwards [hOn,self_mem_nhdsWithin] with z hzO hzD
      have hl := hloc z ⟨hzD,hzO⟩
      have ho := horder z hzD
      have hlo : ((f0-2*ε : ℝ) : EReal) ≤ ((f0-ε-1/(k:ℝ) : ℝ) : EReal) :=
        EReal.coe_le_coe_iff.mpr (by linarith)
      have hhi : ((f0+ε+1/(k:ℝ) : ℝ) : EReal) ≤ ((f0+2*ε : ℝ) : EReal) :=
        EReal.coe_le_coe_iff.mpr (by linarith)
      exact ⟨hlo.trans (hl.1.trans ho.1), (ho.2.2.trans hl.2.2.2.2).trans hhi⟩
    have hlower : Tendsto (PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p D f) (𝓝[D] (0 : PParabolic.Space n × ℝ)) (𝓝 (f0 : EReal)) := by
      apply tendsto_order.2
      constructor
      · intro b hb
        obtain ⟨r,hbr,hr⟩ := EReal.exists_between_coe_real hb
        have hr' : r < f0 := EReal.coe_lt_coe_iff.mp hr
        let ε : ℝ := (f0-r)/4
        have hε : 0 < ε := by dsimp [ε]; linarith
        filter_upwards [hsqueeze ε hε] with z hz
        exact hbr.trans_le ((EReal.coe_le_coe_iff.mpr (by dsimp [ε]; linarith)).trans hz.1)
      · intro b hb
        obtain ⟨r,hr,hrb⟩ := EReal.exists_between_coe_real hb
        have hr' : f0 < r := EReal.coe_lt_coe_iff.mp hr
        let ε : ℝ := (r-f0)/4
        have hε : 0 < ε := by dsimp [ε]; linarith
        have hord : ∀ᶠ z in 𝓝[D] (0 : PParabolic.Space n × ℝ),
            PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p D f z ≤ PParabolic.Perron.Internal.PotentialTheory.upperPerronEnvelope hn p D f z := by
          filter_upwards [self_mem_nhdsWithin] with z hz
          obtain ⟨k,d,O,hk,hkε,hHeight,htop,hK,hO,h0O,hOQ,hOK,hPin,hUp,hDown,hDef,horder,hloc⟩ := hsel Θ hΘ hbΘ hzero hPast hdiv f ε hε
          exact (horder z hz).2.1
        filter_upwards [hsqueeze ε hε,hord] with z hz ho
        exact (ho.trans (hz.2.trans (EReal.coe_le_coe_iff.mpr (by dsimp [ε]; linarith)))).trans_lt hrb
    have hupper : Tendsto (PParabolic.Perron.Internal.PotentialTheory.upperPerronEnvelope hn p D f) (𝓝[D] (0 : PParabolic.Space n × ℝ)) (𝓝 (f0 : EReal)) := by
      apply tendsto_order.2
      constructor
      · intro b hb
        obtain ⟨r,hbr,hr⟩ := EReal.exists_between_coe_real hb
        have hr' : r < f0 := EReal.coe_lt_coe_iff.mp hr
        let ε : ℝ := (f0-r)/4
        have hε : 0 < ε := by dsimp [ε]; linarith
        obtain ⟨k,d,O,hk,hkε,hHeight,htop,hK,hO,h0O,hOQ,hOK,hPin,hUp,hDown,hDef,horder,hloc⟩ := hsel Θ hΘ hbΘ hzero hPast hdiv f ε hε
        filter_upwards [hsqueeze ε hε,self_mem_nhdsWithin] with z hz hzD
        exact hbr.trans_le ((EReal.coe_le_coe_iff.mpr (by dsimp [ε]; linarith)).trans (hz.1.trans (horder z hzD).2.1))
      · intro b hb
        obtain ⟨r,hr,hrb⟩ := EReal.exists_between_coe_real hb
        have hr' : f0 < r := EReal.coe_lt_coe_iff.mp hr
        let ε : ℝ := (r-f0)/4
        have hε : 0 < ε := by dsimp [ε]; linarith
        filter_upwards [hsqueeze ε hε] with z hz
        exact (hz.2.trans (EReal.coe_le_coe_iff.mpr (by dsimp [ε]; linarith))).trans_lt hrb
    exact ⟨hlower,hupper⟩
  refine ⟨?_,?_⟩
  · by_cases hPast : (0 : PParabolic.Space n × ℝ) ∈ frontier (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ)
    · apply hpast.1 hPast
      intro f
      exact (hlimits hPast f).2
    · exact hpast.2 hPast
  · intro hPast f
    obtain ⟨hlower,hupper⟩ := hlimits hPast f
    refine ⟨hlower,hupper,?_⟩
    intro ε hε
    let : (𝓝[PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ] (0 : PParabolic.Space n × ℝ)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (frontier_subset_closure hPast)
    rw [hlower.liminf_eq,hupper.limsup_eq]
    exact ⟨EReal.coe_le_coe_iff.mpr (by linarith),le_rfl,EReal.coe_le_coe_iff.mpr (by linarith)⟩



/-- The negated upper competitor for `-f` belongs to the lower Perron class of `f` on `Θ`
and equals `-min M (-f₀ + ε + H - R)` on `Θ ∩ Q*` (proof of `prop:sufficiency`). -/
private theorem divergence_regularity_lower_competitor {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (Θ : Set (PParabolic.Space n × ℝ)) (hΘne : Θ.Nonempty) (hΘ : IsOpen Θ)
    (hΘbdd : Bornology.IsBounded Θ)
    (d : PParabolic.CapacityDatum n) (hKoutside : d.compactSet ⊆ Θᶜ)
    (f : ContinuousMap (frontier Θ) ℝ) (f0 ε M : ℝ)
    (hMbound : ∀ ξ, |f ξ| < M)
    (hLowerMargin : M < -f0 + ε + d.height)
    (hOsc : ∀ ξ : frontier Θ,
      (ξ : PParabolic.Space n × ℝ) ∈ closure (PParabolic.Capacity.cylinder d) → |f ξ - f0| < ε) :
    let G := Θ ∩ PParabolic.Capacity.cylinder d
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    let V : PParabolic.Space n × ℝ → EReal := fun z =>
      -PParabolic.Supersolutions.Internal.Comparison.superConstantFutureExtension Θ d.top
        (PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G (fun _ => (M : EReal))
          (fun y => ((min M (-f0 + ε + d.height - P y) : ℝ) : EReal))) M z
    V ∈ PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p Θ f ∧
    ∀ z ∈ G, V z = -((min M (-f0 + ε + d.height - P z) : ℝ) : EReal) := by
  intro G P V
  have hMneg : ∀ ξ, |(-f) ξ| < M := fun ξ => by
    simpa only [ContinuousMap.neg_apply, abs_neg] using hMbound ξ
  have hOscNeg : ∀ ξ : frontier Θ,
      (ξ : PParabolic.Space n × ℝ) ∈ closure (PParabolic.Capacity.cylinder d) →
        |(-f) ξ - (-f0)| < ε := by
    intro ξ hξ
    rw [ContinuousMap.neg_apply, show -f ξ - -f0 = -(f ξ - f0) by ring, abs_neg]
    exact hOsc ξ hξ
  obtain ⟨hU, hUval⟩ :=
    PParabolic.Boundary.Internal.Sufficiency.divergenceRegularity_upperCompetitor_perronClass
      hn p hp Θ hΘ d hKoutside (-f) (-f0) ε M hMneg hLowerMargin hOscNeg
  have hneg := (PParabolic.Perron.Internal.PotentialTheory.perron_interior_negation_source
    hn p hp Θ hΘne hΘ hΘbdd f).1 V
  refine ⟨hneg.mpr (by simpa only [V, neg_neg] using hU), ?_⟩
  intro z hz
  have hu := hUval z hz
  beta_reduce at hu
  change -PParabolic.Supersolutions.Internal.Comparison.superConstantFutureExtension Θ d.top _ M z = _
  rw [hu]

/-- Under divergence of the Wiener series at every height, for every `ε > 0` there is `0 < a < ε` such that
`f(0) - ε - a ≤ lower Perron ≤ upper Perron ≤ f(0) + ε + a` on `Θ` near the origin, at all times; the squeeze in
the proof of `prop:sufficiency`. -/
private theorem divergence_regularity_domain_squeeze_of_reception {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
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
    ∀ (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ) (hbΘ : Bornology.IsBounded Θ)
        (hzero : (0 : PParabolic.Space n × ℝ) ∈ frontier Θ),
      let T : PParabolic.IntrinsicData n p := ⟨Θ,L,Cstar,hΘ,hbΘ,hzero,hL,hC,hLs⟩
      (∀ k : ℕ, ∀ hk : 0 < k,
        PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries
          (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T (1/(k:ℝ)) (by positivity))) →
      ∀ (f : C(frontier Θ, ℝ)) (ε : ℝ), 0 < ε →
        ∃ a : ℝ, 0 < a ∧ a < ε ∧
          ∀ᶠ z in 𝓝[Θ] (0 : PParabolic.Space n × ℝ),
            ((f ⟨0,hzero⟩ - ε - a : ℝ) : EReal) ≤
                PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p Θ f z ∧
              PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p Θ f z ≤
                PParabolic.Perron.Internal.PotentialTheory.upperPerronEnvelope hn p Θ f z ∧
              PParabolic.Perron.Internal.PotentialTheory.upperPerronEnvelope hn p Θ f z ≤
                ((f ⟨0,hzero⟩ + ε + a : ℝ) : EReal) := by
  intro Θ hΘ hbΘ hzero
  dsimp only
  intro hdiv f ε hε
  let : CompactSpace (frontier Θ) := isCompact_iff_compactSpace.mp
    (hbΘ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure)
  obtain ⟨_hbound, k, r, τ, _M, _H, hk, hkε, hr, hτ, hOsc, _hM, _hH, _hu, _hl⟩ :=
    PParabolic.Boundary.Internal.Sufficiency.exists_boundary_preparation Θ hΘ hbΘ hzero f ε hε
  let a : ℝ := 1 / (k : ℝ)
  have ha : 0 < a := by
    dsimp only [a]
    positivity
  let f0 : ℝ := f ⟨0, hzero⟩
  let M : ℝ := ‖f‖ + |f0| + 3
  let H : ℝ := M + |f0| + ε + a + 3
  have hMbound (ξ : frontier Θ) : |f ξ| < M := by
    have hnorm := ContinuousMap.norm_coe_le_norm f ξ
    rw [Real.norm_eq_abs] at hnorm
    dsimp only [M]
    linarith only [hnorm, abs_nonneg f0]
  have hH : a < H := by
    dsimp only [H, M]
    linarith only [norm_nonneg f, abs_nonneg f0, hε]
  have hUpperMargin : M < f0 + ε + H := by
    dsimp only [H]
    linarith only [neg_abs_le f0, ha, hε]
  have hLowerMargin : M < -f0 + ε + H := by
    dsimp only [H]
    linarith only [le_abs_self f0, ha, hε]
  obtain ⟨_m, _hm, _hm3, _hsmall, hselect⟩ :=
    PParabolic.Boundary.Internal.Sufficiency.divergence_regularity_small_defect_of_reception
      hn p hp L Cstar c₀ η hL hC hLs hc hc1 hη hη4 hrec
  obtain ⟨q, N, indices, hq, nstar, _hmono, _hchoice, _hnpos, _hnle, hKcompact, hKoutside,
      hKloc, O, hOopen, h0O, hOQ, _hOK, _hLower, _hCont, hDefect⟩ :=
    hselect Θ hΘ hbΘ hzero a H r τ ha hH hr hτ (hdiv k hk) 0
  let T : PParabolic.IntrinsicData n p := ⟨Θ, L, Cstar, hΘ, hbΘ, hzero, hL, hC, hLs⟩
  let data : Fin N → PParabolic.CapacityDatum n := fun i =>
    PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha (indices i) (q (indices i)) (hq i)
  let K : Set (PParabolic.Space n × ℝ) :=
    ⋃ i : Fin N, if i.val < nstar then (data i).compactSet else ∅
  have hKQ : K ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall r) (-τ) τ :=
    fun z hz => (hKloc hz).1
  let d : PParabolic.CapacityDatum n :=
    ⟨r, -τ, τ, H, K, hr, by linarith only [hτ], by linarith only [ha, hH], hKcompact, hKQ⟩
  have hOscCylinder (ξ : frontier Θ)
      (hξ : (ξ : PParabolic.Space n × ℝ) ∈ closure (PParabolic.Capacity.cylinder d)) :
      |f ξ - f0| < ε :=
    hOsc ξ hξ
  have hΘne : Θ.Nonempty := closure_nonempty_iff.mp ⟨0, frontier_subset_closure hzero⟩
  obtain ⟨hU, hUval⟩ :=
    PParabolic.Boundary.Internal.Sufficiency.divergenceRegularity_upperCompetitor_perronClass
      hn p hp Θ hΘ d hKoutside f f0 ε M hMbound hUpperMargin hOscCylinder
  obtain ⟨hV, hVval⟩ :=
    divergence_regularity_lower_competitor
      hn p hp Θ hΘne hΘ hbΘ d hKoutside f f0 ε M hMbound hLowerMargin hOscCylinder
  have hOrder :=
    (PParabolic.Perron.Internal.PotentialTheory.perron_order_source hn p hp Θ hΘne hΘ hbΘ f).2.2.2
      _ hV _ hU
  have hNear : ∀ᶠ z in 𝓝[Θ] (0 : PParabolic.Space n × ℝ), z ∈ O :=
    nhdsWithin_le_nhds (hOopen.mem_nhds h0O)
  refine ⟨a, ha, hkε, ?_⟩
  filter_upwards [eventually_mem_nhdsWithin, hNear] with z hzΘ hzO
  have hzG : z ∈ Θ ∩ PParabolic.Capacity.cylinder d := ⟨hzΘ, hOQ hzO⟩
  have hDefectLe : d.height -
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal ≤ a :=
    (hDefect z hzO).2
  obtain ⟨hLower, hMiddle, hUpper⟩ := hOrder z hzΘ
  refine ⟨le_trans ?_ hLower, hMiddle, hUpper.trans ?_⟩
  · have hv := hVval z hzG
    beta_reduce at hv
    rw [hv, ← EReal.coe_neg]
    apply EReal.coe_le_coe_iff.mpr
    have hMin := min_le_right M (-f0 + ε + d.height -
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal)
    linarith only [hMin, hDefectLe]
  · have hu := hUval z hzG
    beta_reduce at hu
    rw [hu]
    apply EReal.coe_le_coe_iff.mpr
    refine (min_le_right _ _).trans ?_
    linarith only [hDefectLe]

theorem _root_.PParabolic.Boundary.Internal.Legacy.Sufficiency.divergence_regularity_of_reception {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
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
    ∀ (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ) (hbΘ : Bornology.IsBounded Θ)
        (hzero : (0 : PParabolic.Space n × ℝ) ∈ frontier Θ),
      let T : PParabolic.IntrinsicData n p := ⟨Θ,L,Cstar,hΘ,hbΘ,hzero,hL,hC,hLs⟩
      ((∀ (a : ℝ) (ha : 0 < a),
        PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha)) → PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p Θ ⟨0,hzero⟩) ∧
      ((∀ k : ℕ, ∀ hk : 0 < k,
        PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries
          (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T (1/(k:ℝ)) (by positivity))) → PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p Θ ⟨0,hzero⟩) := by
  classical
  intro Θ hΘ hbΘ hzero
  dsimp only
  have hsq := divergence_regularity_domain_squeeze_of_reception hn p hp L Cstar c₀ η
    hL hC hLs hc hc1 hη hη4 hrec Θ hΘ hbΘ hzero
  have hreg : (∀ k : ℕ, ∀ hk : 0 < k,
      PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries
        (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp
          ⟨Θ, L, Cstar, hΘ, hbΘ, hzero, hL, hC, hLs⟩ (1 / (k : ℝ)) (by positivity))) →
      PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p Θ ⟨0, hzero⟩ := by
    intro hdiv f
    let f0 : ℝ := f ⟨0, hzero⟩
    apply tendsto_order.2
    constructor
    · intro b hb
      obtain ⟨r, hbr, hr⟩ := EReal.exists_between_coe_real hb
      have hr' : r < f0 := EReal.coe_lt_coe_iff.mp hr
      obtain ⟨a, _, haε, hev⟩ := hsq hdiv f ((f0 - r) / 4) (by linarith)
      have hgap : r < f0 - (f0 - r) / 4 - a := by linarith only [hr', haε]
      filter_upwards [hev] with z hz
      exact (hbr.trans (EReal.coe_lt_coe_iff.mpr hgap)).trans_le (hz.1.trans hz.2.1)
    · intro b hb
      obtain ⟨r, hr, hrb⟩ := EReal.exists_between_coe_real hb
      have hr' : f0 < r := EReal.coe_lt_coe_iff.mp hr
      obtain ⟨a, _, haε, hev⟩ := hsq hdiv f ((r - f0) / 4) (by linarith)
      have hgap : f0 + (r - f0) / 4 + a < r := by linarith only [hr', haε]
      filter_upwards [hev] with z hz
      exact hz.2.2.trans_lt ((EReal.coe_lt_coe_iff.mpr hgap).trans hrb)
  constructor
  · intro hall
    apply hreg
    intro k hk
    exact hall (1 / (k : ℝ)) (by positivity)
  · exact hreg



end Wiener.Sufficiency
