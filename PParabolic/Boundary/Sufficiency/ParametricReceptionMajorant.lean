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
public import PParabolic.Boundary.Sufficiency.ParametricReceptionAccumulation
public import PParabolic.Boundary.Sufficiency.FiniteUnionSaturationPerronBound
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

private theorem parametric_superparabolic_restrict_open {n : ℕ} {p : PParabolic.Exponent}
    {U V : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → EReal}
    (hv : PParabolic.IsSuperparabolic p U v) (hV : IsOpen V) (hVU : V ⊆ U) :
    PParabolic.IsSuperparabolic p V v := by
  refine ⟨hv.1.mono hVU, fun z hz => hv.2.1 z (hVU hz), ?_, ?_⟩
  · intro z hz
    apply mem_closure_iff.mpr
    intro N hN hzN
    obtain ⟨y, hy⟩ := mem_closure_iff.mp (hv.2.2.1 (hVU hz))
      (N ∩ V) (hN.inter hV) ⟨hzN, hz⟩
    exact ⟨y, ⟨hy.1.1, ⟨hy.1.2, hy.2.2⟩⟩⟩
  · intro a b s t hab hst hbox h hcont hpara hbd z hz
    exact hv.2.2.2 a b s t hab hst (hbox.trans hVU) h hcont hpara hbd z hz

theorem _root_.PParabolic.Boundary.Internal.Sufficiency.finite_saturation_majorant_of_reception {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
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
            (PParabolic.Boundary.Internal.Sufficiency.prefixSum δ (i.val+1) : EReal) ≤ w z) ∧
        (∀ v : PParabolic.Space n × ℝ → EReal,
          v ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p (PParabolic.Analysis.Comparison.continuationCylinder D (-τ)) (K.indicator (fun _ => H)) →
          (fun z => min (v z) (H : EReal)) ∈
            PParabolic.Supersolutions.Comparison.pointwiseMajorants p (PParabolic.Analysis.Comparison.continuationCylinder D (-τ)) (K.indicator (fun _ => H)) ∧
          (∀ z ∈ PParabolic.Analysis.Comparison.continuationCylinder D (-τ), min (v z) (H : EReal) ≤ (H : EReal)) ∧
          ∀ i, i.val < nstar → ∀ z ∈ G i,
            (PParabolic.Boundary.Internal.Sufficiency.prefixSum δ (i.val+1) : EReal) ≤ min (v z) (H : EReal) ∧
            (PParabolic.Boundary.Internal.Sufficiency.prefixSum δ (i.val+1) : EReal) ≤ v z) := by
  classical
  obtain ⟨m,hm,hm3,hsmall,hselect⟩ := PParabolic.Boundary.Internal.Sufficiency.finite_saturation_accumulation_application_of_reception hn p hp L Cstar c₀ η hL hC hLs hc hc1 hη hη4 hrec
  refine ⟨m,hm,hm3,hsmall,?_⟩
  intro Θ hΘ hbΘ hzero
  dsimp only
  intro a H D τ ha hH hD hτ hdiv J₀
  obtain ⟨q,N,indices,hq,nstar,hmono,hchoice,hδ,htotal,hpos,hup,hbefore,hzeroS,hcross,hprev,hupper,
    hKcompact,hKloc,hKΘ,hQloc,hG,hrecv,hchain,hmajor⟩ :=
    hselect Θ hΘ hbΘ hzero a H D τ ha hH hD hτ hdiv J₀
  refine ⟨q,N,indices,hq,nstar,hmono,hchoice,hδ,htotal,hpos,hup,hbefore,hzeroS,hcross,hprev,hupper,
    hKcompact,hKloc,hKΘ,hQloc,hG,hrecv,hchain,hmajor,?_⟩
  intro v hv
  let T : PParabolic.IntrinsicData n p := ⟨Θ,L,Cstar,hΘ,hbΘ,hzero,hL,hC,hLs⟩
  let data : Fin N → PParabolic.CapacityDatum n := fun i => PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha (indices i) (q (indices i)) (hq i)
  let K : Set (PParabolic.Space n × ℝ) := ⋃ i : Fin N, if i.val < nstar then (data i).compactSet else ∅
  have hUopen : IsOpen (PParabolic.Analysis.Comparison.continuationCylinder (n := n) D (-τ)) :=
    (PParabolic.Analysis.isOpen_euclideanBall D).prod isOpen_Ioi
  have hH0 : 0 ≤ H := by linarith
  have hcap := PParabolic.Boundary.Internal.Sufficiency.finiteUnionSaturation_perronCapUseSite hn p (PParabolic.Analysis.Comparison.continuationCylinder D (-τ))
    hUopen _ H hH0 v hv.1 (fun z hz => (hv.2 z hz).1) (by
      intro z hz
      simpa only [Set.indicator_apply] using (hv.2 z hz).2)
  refine ⟨?_,hcap.2,?_⟩
  · refine ⟨hcap.1.1, ?_⟩
    intro z hz
    refine ⟨(hcap.1.2 z hz).1, ?_⟩
    simpa only [Set.indicator_apply] using (hcap.1.2 z hz).2
  · have hsub (i : Fin N) : PParabolic.Capacity.cylinder (data i) ⊆ PParabolic.Analysis.Comparison.continuationCylinder D (-τ) := by
      intro z hz
      have hz' := hQloc i (subset_closure hz)
      exact ⟨hz'.1,hz'.2.1⟩
    have hsuper (i : Fin N) : PParabolic.IsSuperparabolic p (PParabolic.Capacity.cylinder (data i)) (fun z => min (v z) (H : EReal)) := by
      apply Wiener.Sufficiency.parametric_superparabolic_restrict_open hcap.1.1
      · exact (PParabolic.Analysis.isOpen_euclideanBall _).prod isOpen_Ioo
      · exact hsub i
    have hnonneg (i : Fin N) (z : PParabolic.Space n × ℝ) (hz : z ∈ PParabolic.Capacity.cylinder (data i)) :
        (0 : EReal) ≤ min (v z) (H : EReal) :=
      (hcap.1.2 z (hsub i hz)).1
    have hmajorK : ∀ z ∈ K, (H : EReal) ≤ min (v z) (H : EReal) := by
      intro z hz
      have hzU : z ∈ PParabolic.Analysis.Comparison.continuationCylinder D (-τ) := by
        have hh := hKloc hz
        exact ⟨hh.1.1,hh.1.2.1⟩
      have hh : (H : EReal) ≤ v z := by
        have hh' := (hv.2 z hzU).2
        change ((K.indicator (fun _ => H)) z : EReal) ≤ v z at hh'
        rw [Set.indicator_of_mem hz] at hh'
        exact hh'
      exact le_min hh le_rfl
    have hbound := hmajor (fun z => min (v z) (H : EReal)) hsuper hnonneg hmajorK
    intro i hi z hz
    exact ⟨hbound i hi z hz, (hbound i hi z hz).trans (min_le_left _ _)⟩


end Wiener.Sufficiency
