/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Infrastructure.Necessity.StepOneFixedTail
public import PParabolic.Boundary.Necessity.CapacityDomainMonotonicityParent
public import PParabolic.Boundary.Reception.CapacitaryReception
public section
noncomputable section
namespace Wiener.Necessity
open Set Wiener Wiener.Capacity Wiener.Sufficiency
open scoped ENNReal Topology

/-- Compact inner neighborhoods with the source capacity and support bounds. -/
private theorem inner_neighborhood_aux {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (T : PParabolic.IntrinsicData n p) (a : ℝ) (ha : 0 < a) (j : ℕ) (hj : 1 ≤ j)
    (q : ℝ) (hq : 0 < q) (hqa : q ≤ a)
    (hω : PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j < q) (R0 : ℝ) :
    let ρ := PParabolic.intrinsicRadius p j q hq
    let s := PParabolic.Capacity.Necessity.dyadicTime (j : ℤ)
    let d := PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j q hq
    let E := T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ Icc (-4*s) (-2*s))
    ∃ (O : Set (PParabolic.Space n × ℝ)) (hO : IsCompact O) (hOQ : O ⊆ PParabolic.Capacity.cylinder d),
      PParabolic.Capacity.Internal.Necessity.innerCore E ρ ⊆ interior O ∧
      (PParabolic.Capacity.Internal.Necessity.innerCore E ρ = ∅ → O = ∅) ∧
      O ⊆ PParabolic.euclideanBall (2*ρ) ×ˢ Icc (-9*s/2) (-3*s/2) ∧
      let dO : PParabolic.CapacityDatum n := { d with compactSet := O, isCompact := hO, subset := hOQ }
      (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp dO).toReal ≤ 2*T.threshold*q*ρ^n ∧
      ∀ hp2 : 2 < p.val,
        PParabolic.wholeSpaceCapacity hn ⟨p,hp2⟩ O a hO ha ≤ PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp dO := by
  classical
  dsimp only
  let ρ := PParabolic.intrinsicRadius p j q hq
  let s := PParabolic.Capacity.Necessity.dyadicTime (j : ℤ)
  let d := PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j q hq
  let E := T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ Icc (-4*s) (-2*s))
  obtain ⟨O,hO,hOQ,_hK,hCore,hEmpty,hband,_hfinite,hcap⟩ :=
    PParabolic.Capacity.Internal.Necessity.intrinsic_inner_neighborhood_capacity_source hn p hp T a ha j hj q hq hqa hω R0
  refine ⟨O,hO,hOQ,hCore,hEmpty,?_,?_,?_⟩
  · intro z hz
    exact ⟨(hband hz).1, (hband hz).2.1.le, (hband hz).2.2.le⟩
  · exact hcap
  · intro hp2
    have hclose : closure (PParabolic.euclideanBall (n := n) d.radius) ⊆ PParabolic.euclideanBall (d.radius+1) := by
      have hlenc : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
        simpa only [PParabolic.Analysis.spatialLength_eq_norm,PParabolic.HilbertVec.ofVecL_apply] using (PParabolic.HilbertVec.ofVecL n).continuous.norm
      have hcl : closure (PParabolic.euclideanBall (n := n) d.radius) ⊆ {x | PParabolic.spatialLength x ≤ d.radius} :=
        closure_minimal (fun _ hx => (show PParabolic.spatialLength _ < d.radius from hx).le)
          (isClosed_Iic.preimage hlenc)
      intro x hx
      change PParabolic.spatialLength x < d.radius+1
      have hxle : PParabolic.spatialLength x ≤ d.radius := hcl hx
      linarith
    have h := PParabolic.Boundary.Internal.Legacy.Necessity.capacity_domain_monotonicity_parent_source hn p hp d.radius (d.radius+1)
      d.bottom d.top (d.bottom-1) (d.top+1) a d.radius_pos (by linarith [d.radius_pos])
      hclose (by linarith) d.bottom_lt_top (by linarith) ha O hO hOQ
    exact (h.2.2 hp2).1

/-- The source inner neighborhoods, for one fixed structural reception tuple. -/
private theorem inner_neighborhood_source {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val) :
    ∃ (L Cstar c₀ η : ℝ) (hL : 4 < L),
      (0 < Cstar ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < η ∧ η < 1/4 ∧
      (p.val < 2 → L = 8) ∧
      ∀ (q R : ℝ) (hq : 0 < q) (hR : 0 < R),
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
            (c₀*q : EReal) ≤ PParabolic.capacitaryPotential p cd ⟨(x,t),hz⟩)) ∧
    ∀ (T : PParabolic.IntrinsicData n p), T.scale = L → T.threshold = Cstar →
    ∀ (a : ℝ) (ha : 0 < a) (j : ℕ), 1 ≤ j →
    ∀ (q : ℝ) (hq : 0 < q), q ≤ a → PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j < q →
    ∀ R0 : ℝ,
    let ρ := PParabolic.intrinsicRadius p j q hq
    let s := PParabolic.Capacity.Necessity.dyadicTime (j : ℤ)
    let d := PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j q hq
    let E := T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ Icc (-4*s) (-2*s))
    ∃ (O : Set (PParabolic.Space n × ℝ)) (hO : IsCompact O) (hOQ : O ⊆ PParabolic.Capacity.cylinder d),
      PParabolic.Capacity.Internal.Necessity.innerCore E ρ ⊆ interior O ∧
      (PParabolic.Capacity.Internal.Necessity.innerCore E ρ = ∅ → O = ∅) ∧
      O ⊆ PParabolic.euclideanBall (2*ρ) ×ˢ Icc (-9*s/2) (-3*s/2) ∧
      let dO : PParabolic.CapacityDatum n := { d with compactSet := O, isCompact := hO, subset := hOQ }
      (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp dO).toReal ≤ 2*Cstar*q*ρ^n ∧
      (∀ hp2 : 2 < p.val,
        PParabolic.wholeSpaceCapacity hn ⟨p,hp2⟩ O a hO ha ≤ PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp dO) ∧
      (p.val < 2 → ∃ Oi : Set (PParabolic.Space n × ℝ), Oi = O ∧
        (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp dO).toReal ≤ 2*Cstar*q*ρ^n) := by
  obtain ⟨L,Cstar,c₀,η,hL,hcert⟩ := PParabolic.exists_capacitaryReception n hn p hp
  refine ⟨L,Cstar,c₀,η,hL,hcert,?_⟩
  intro T _hTL hTC a ha j hj q hq hqa hω R0
  obtain ⟨O,hO,hOQ,hC,hE,hB,hcap,hwhole⟩ :=
    inner_neighborhood_aux hn p hp T a ha j hj q hq hqa hω R0
  rw [hTC] at hcap
  exact ⟨O,hO,hOQ,hC,hE,hB,hcap,hwhole,fun _ => ⟨O,rfl,hcap⟩⟩


/-- Singular source neighborhoods use the wider regularized radius. -/
theorem singular_inner_neighborhood_capacity_source {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (hp2 : p.val < 2) :
    ∃ (L Cstar c₀ η : ℝ) (hL : 4 < L),
      (0 < Cstar ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < η ∧ η < 1/4 ∧
      (p.val < 2 → L = 8) ∧
      ∀ (q R : ℝ) (hq : 0 < q) (hR : 0 < R),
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
            (c₀*q : EReal) ≤ PParabolic.capacitaryPotential p cd ⟨(x,t),hz⟩)) ∧
    ∀ (T : PParabolic.IntrinsicData n p), T.scale = L → T.threshold = Cstar →
    ∀ (a : ℝ) (ha : 0 < a) (base : ℤ) (K : ℝ),
    0 < K → 2 / (PParabolic.Capacity.Necessity.regularizationAlpha p.val * PParabolic.Capacity.Necessity.regularizationGamma p.val) ≤ K →
    ∀ (dseq : ℕ → ℝ), (∀ i, 0 ≤ dseq i) → Summable dseq → (∃ i, 0 < dseq i) →
    ∀ (i j : ℕ), 1 ≤ j → base + (i+1) = (j : ℤ) → 0 < dseq i →
    PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j < dseq i →
    PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K dseq i ≤ a → ∀ R0 : ℝ,
    ∃ hq : 0 < PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K dseq i,
      let q := PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K dseq i
      let ρ := PParabolic.intrinsicRadius p j q hq
      let rhat := PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K dseq i
      let s := PParabolic.Capacity.Necessity.dyadicTime (j : ℤ)
      let cd := PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j q hq
      let E := T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ Icc (-4*s) (-2*s))
      rhat = ρ ∧
      ∃ (O : Set (PParabolic.Space n × ℝ)) (hO : IsCompact O) (hOQ : O ⊆ PParabolic.Capacity.cylinder cd),
        PParabolic.Capacity.Internal.Necessity.innerCore E rhat ⊆ interior O ∧
        (PParabolic.Capacity.Internal.Necessity.innerCore E rhat = ∅ → O = ∅) ∧
        O ⊆ PParabolic.euclideanBall (2*rhat) ×ˢ Icc (-9*s/2) (-3*s/2) ∧
        let dO : PParabolic.CapacityDatum n := { cd with compactSet := O, isCompact := hO, subset := hOQ }
        (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp dO).toReal ≤ 2*Cstar*q*rhat^n := by
  obtain ⟨L,Cstar,c₀,η,hL,hcert,hsite⟩ := inner_neighborhood_source hn p hp
  refine ⟨L,Cstar,c₀,η,hL,hcert,?_⟩
  intro T hTL hTC a ha base K hK hKlarge dseq hd hs hne i j hj hidx hdi hω hqa R0
  obtain ⟨hq,hqω,hradius,_hcap⟩ := PParabolic.Capacity.Internal.Necessity.regularized_wider_radius_eq_intrinsic hn p hp hp2
    T a ha base K hK hKlarge dseq hd hs hne i j hj hidx hdi hω hqa
  obtain ⟨O,hO,hOQ,hcore,hempty,hband,hbound,_hwhole,_hOi⟩ :=
    hsite T hTL hTC a ha j hj _ hq hqa hqω R0
  refine ⟨hq,hradius,O,hO,hOQ,?_,?_,?_,?_⟩
  · simpa only [hradius] using hcore
  · simpa only [hradius] using hempty
  · simpa only [hradius] using hband
  · simpa only [hradius] using hbound

end Wiener.Necessity
