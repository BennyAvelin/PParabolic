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
public import PParabolic.Boundary.Sufficiency.ParametricReceptionMajorant
public import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialOffSet
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Sufficiency
end Wiener.Sufficiency

public section
noncomputable section
namespace Wiener.Sufficiency
open Set Wiener Wiener.Capacity Wiener.Comparison
open scoped BigOperators Topology

theorem _root_.PParabolic.Boundary.Internal.Legacy.Sufficiency.finite_union_saturation_of_reception {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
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
          ContinuousOn (fun z => PParabolic.balayage p D (-τ) (K.indicator (fun _ => H)) z) O := by
  classical
  obtain ⟨m,hm,hm3,hsmall,hselect⟩ := PParabolic.Boundary.Internal.Sufficiency.finite_saturation_majorant_of_reception hn p hp L Cstar c₀ η hL hC hLs hc hc1 hη hη4 hrec
  refine ⟨m,hm,hm3,hsmall,?_⟩
  intro Θ hΘ hbΘ hzero
  dsimp only
  intro a H D τ ha hH hD hτ hdiv J₀
  obtain ⟨q,N,indices,hq,nstar,hmono,hchoice,hδ,htotal,hpos,hup,hbefore,hzeroS,hcross,hprev,hupper,
    hKcompact,hKloc,hKΘ,hQloc,hG,hrecv,hchain,hmajor,hglobal⟩ :=
    hselect Θ hΘ hbΘ hzero a H D τ ha hH hD hτ hdiv J₀
  let T : PParabolic.IntrinsicData n p := ⟨Θ,L,Cstar,hΘ,hbΘ,hzero,hL,hC,hLs⟩
  let data : Fin N → PParabolic.CapacityDatum n := fun i => PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha (indices i) (q (indices i)) (hq i)
  let K : Set (PParabolic.Space n × ℝ) := ⋃ i : Fin N, if i.val < nstar then (data i).compactSet else ∅
  let α : ℝ := if 2 < p.val then 1 else c₀
  let δ : Fin N → ℝ := fun i => α * q (indices i)
  let i : Fin N := ⟨nstar-1,by omega⟩
  let R : ℝ := PParabolic.intrinsicRadius p (indices i) (q (indices i)) (hq i)
  let t : ℝ := PParabolic.intrinsicTime (indices i)
  let G : Set (PParabolic.Space n × ℝ) := if 2 < p.val then
    PParabolic.euclideanBall (n := n) (L*R) ×ˢ Icc (-t) (t/2)
    else PParabolic.euclideanBall (n := n) R ×ˢ Icc (-η*t) (η*t)
  let V : Set (PParabolic.Space n × ℝ) := if 2 < p.val then
    PParabolic.euclideanBall (n := n) (L*R) ×ˢ Ioo (-t) (t/2)
    else PParabolic.euclideanBall (n := n) R ×ˢ Ioo (-η*t) (η*t)
  have ht : 0 < t := (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p (indices i) (q (indices i)) (hq i)).1
  have hR : 0 < R := (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p (indices i) (q (indices i)) (hq i)).2.1
  have hVopen : IsOpen V := by
    dsimp [V]
    split_ifs <;> exact (PParabolic.Analysis.isOpen_euclideanBall _).prod isOpen_Ioo
  have hVG : V ⊆ G := by
    dsimp [V,G]
    split_ifs <;> exact Set.prod_mono Subset.rfl Ioo_subset_Icc_self
  have hzero : PParabolic.spatialLength (0 : PParabolic.Space n) = 0 := by
    rw [PParabolic.Analysis.spatialLength_eq_norm]
    change ‖(0 : PParabolic.HilbertVec n)‖ = 0
    exact norm_zero
  have h0V : (0 : PParabolic.Space n × ℝ) ∈ V := by
    by_cases hp2 : 2 < p.val
    · simp only [V, if_pos hp2, Set.mem_prod, Set.mem_Ioo, PParabolic.euclideanBall, Set.mem_ofPred_eq,
        Prod.fst_zero, Prod.snd_zero, hzero]
      exact ⟨mul_pos (by linarith) hR, by linarith, by linarith⟩
    · simp only [V, if_neg hp2, Set.mem_prod, Set.mem_Ioo, PParabolic.euclideanBall, Set.mem_ofPred_eq,
        Prod.fst_zero, Prod.snd_zero, hzero]
      have hh : 0 < η*t := mul_pos hη ht
      exact ⟨hR, by linarith, hh⟩
  let U : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder D (-τ)
  have hUopen : IsOpen U := (PParabolic.Analysis.isOpen_euclideanBall D).prod isOpen_Ioi
  have h0U : (0 : PParabolic.Space n × ℝ) ∈ U := by
    simp only [U, PParabolic.Analysis.Comparison.continuationCylinder, Set.mem_prod, Set.mem_Ioi, PParabolic.euclideanBall,
      Set.mem_ofPred_eq, Prod.fst_zero, Prod.snd_zero, hzero]
    exact ⟨hD,by linarith⟩
  have h0K : (0 : PParabolic.Space n × ℝ) ∉ K := by
    intro h
    have hh := (hKloc h).2
    change (0 : ℝ) < 0 at hh
    exact (lt_irrefl 0) hh
  let O : Set (PParabolic.Space n × ℝ) := V ∩ (U \ K)
  have hOopen : IsOpen O := hVopen.inter (hUopen.sdiff hKcompact.isClosed)
  have h0O : (0 : PParabolic.Space n × ℝ) ∈ O := ⟨h0V,h0U,h0K⟩
  have hOG : O ⊆ G := fun z hz => hVG hz.1
  have hOQ : O ⊆ PParabolic.euclideanBall (n := n) D ×ˢ Ioo (-τ) τ := by
    intro z hz
    have hzG : z ∈ G := hOG hz
    have hzQ := hG i hzG
    exact hQloc i (subset_closure hzQ)
  have hOK : Disjoint O K := Set.disjoint_left.mpr (fun z hz hzK => hz.2.2 hzK)
  have hglobal' (v : PParabolic.Space n × ℝ → EReal)
      (hv : v ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p U (K.indicator (fun _ => H)))
      (z : PParabolic.Space n × ℝ) (hz : z ∈ O) :
      (PParabolic.Boundary.Internal.Sufficiency.prefixSum δ nstar : EReal) ≤ v z := by
    have hh := (hglobal v hv).2.2 i (by dsimp [i]; omega) z (hOG hz)
    have heq : i.val+1 = nstar := by dsimp [i]; omega
    simpa only [heq] using hh.2
  have hpotential (z : PParabolic.Space n × ℝ) (hz : z ∈ O) :
      (H-a : EReal) ≤ PParabolic.balayage p D (-τ) (K.indicator (fun _ => H)) z := by
    obtain ⟨ρ,hρ,hρO⟩ := PParabolic.Analysis.Internal.Comparison.spaceTimeBall_small z (hOopen.mem_nhds hz)
    have hρU : PParabolic.Analysis.Internal.Comparison.spaceTimeBall z ρ ⊆ U := fun y hy => (hρO hy).2.1
    have hball : (PParabolic.Boundary.Internal.Sufficiency.prefixSum δ nstar : EReal) ≤
        PParabolic.Analysis.Internal.Comparison.ballInfimum (PParabolic.Supersolutions.Comparison.pointwiseReduction p U (K.indicator (fun _ => H))) z ρ := by
      apply le_iInf
      intro y
      apply le_iInf
      intro v
      exact hglobal' v.val v.property y.val (hρO y.property)
    have hh : (PParabolic.Boundary.Internal.Sufficiency.prefixSum δ nstar : EReal) ≤
        PParabolic.Analysis.Comparison.lowerRegularization U (PParabolic.Supersolutions.Comparison.pointwiseReduction p U (K.indicator (fun _ => H))) z :=
      le_iSup_of_le ⟨ρ,hρ,hρU⟩ hball
    exact (EReal.coe_le_coe_iff.mpr hcross.le).trans hh
  have hKQ : K ⊆ PParabolic.euclideanBall (n := n) D ×ˢ Ioo (-τ) τ := fun z hz => (hKloc hz).1
  let d : PParabolic.CapacityDatum n := ⟨D,-τ,τ,H,K,hD,by linarith,by linarith,hKcompact,
    by simpa [PParabolic.spaceTimeCylinder] using hKQ⟩
  have hcont := (PParabolic.Capacity.Internal.Necessity.compactPotential_continuous_homogeneous_off_set hn p hp d).1
  have hcont' : ContinuousOn (fun z => ((PParabolic.balayage p D (-τ) (K.indicator (fun _ => H)) z).toReal : EReal)) O := by
    apply (continuous_coe_real_ereal.comp_continuousOn hcont).mono
    intro z hz
    exact ⟨hz.2.1,hz.2.2⟩
  have hcont'' : ContinuousOn (fun z => PParabolic.balayage p D (-τ) (K.indicator (fun _ => H)) z) O := by
    apply hcont'.congr
    intro z hz
    have hb := (PParabolic.Capacity.Internal.Legacy.Capacity.compact_reduction_bounds p d).2.2.2.1 ⟨z,hz.2.1⟩
    have hb' : (0 : EReal) ≤ PParabolic.balayage p D (-τ) (K.indicator (fun _ => H)) z ∧
        PParabolic.balayage p D (-τ) (K.indicator (fun _ => H)) z ≤ (H : EReal) := by
      simpa [d, PParabolic.Capacity.reducedContinuation, PParabolic.Capacity.obstacle] using hb
    exact (EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top H) hb'.2)
      (ne_of_gt ((EReal.bot_lt_coe 0).trans_le hb'.1))).symm
  exact ⟨q,N,indices,hq,nstar,hmono,hchoice,hpos,hup,hKcompact,hKΘ,hKloc,O,hOopen,h0O,hOQ,hOK,hpotential,hcont''⟩


end Wiener.Sufficiency
