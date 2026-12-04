/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.CapacityDomainMonotonicityParent
public import PParabolic.Boundary.Necessity.CanonicalRepresentativeUse
public import PParabolic.Boundary.Necessity.CapacityMonotonicityUse
public import PParabolic.Boundary.Reception.CapacitaryReception
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set MeasureTheory Wiener Wiener.Capacity
open scoped ENNReal

/-- The whole-space input at the source site, for the original compact set
and finite ball reference. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.necessity_whole_space_domain_capacity_use_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (R b c a : ℝ) (hR : 0 < R) (hbc : b < c) (ha : 0 < a)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (hKQ : K ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c) :
    let d : PParabolic.CapacityDatum n := ⟨R,b,c,a,K,hR,hbc,ha,hK,hKQ⟩
    PParabolic.wholeSpaceCapacity hn ⟨p,hp2⟩ K a hK ha ≤
      PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp2) d ∧
    (PParabolic.wholeSpaceCapacity hn ⟨p,hp2⟩ K a hK ha).toReal ≤
      (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp2) d).toReal := by
  have hRclosure : closure (PParabolic.euclideanBall (n := n) R) ⊆ PParabolic.euclideanBall (R+1) := by
    have hlenc : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
      simpa only [PParabolic.Analysis.spatialLength_eq_norm,PParabolic.HilbertVec.ofVecL_apply] using (PParabolic.HilbertVec.ofVecL n).continuous.norm
    have hcl : closure (PParabolic.euclideanBall (n := n) R) ⊆ {x | PParabolic.spatialLength x ≤ R} :=
      closure_minimal (fun _ hx => (show PParabolic.spatialLength _ < R from hx).le)
        (isClosed_Iic.preimage hlenc)
    intro x hx
    change PParabolic.spatialLength x < R+1
    have h := hcl hx
    change PParabolic.spatialLength x ≤ R at h
    linarith
  have h := PParabolic.Boundary.Internal.Legacy.Necessity.capacity_domain_monotonicity_parent_source hn p (Or.inr hp2)
    R (R+1) b c (b-1) (c+1) a hR (by linarith) hRclosure (by linarith) hbc
      (by linarith) ha K hK hKQ
  exact h.2.2 hp2
end Wiener.Necessity

namespace Wiener.Necessity
open Set MeasureTheory Filter Wiener Wiener.Capacity Wiener.Comparison
open scoped Topology ENNReal

/-- The source trace, reference-domain comparison, capacity monotonicities,
and reception constants for the necessity argument. -/
private theorem necessity_traces_and_intrinsic_terms_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (u : PParabolic.Space n × ℝ → ℝ)
    (hsuper : PParabolic.IsSuperparabolic p U (fun z => (u z : EReal)))
    (hbounded : ∃ M : ℝ, ∀ z ∈ U, |u z| ≤ M)
    (R₀ R₁ b₀ c₀ b₁ c₁ a : ℝ) (hR₀ : 0 < R₀) (hR₁ : 0 < R₁)
    (hR : closure (PParabolic.euclideanBall (n := n) R₀) ⊆ PParabolic.euclideanBall R₁)
    (hb : b₁ < b₀) (hbc : b₀ < c₀) (hc : c₀ < c₁) (ha : 0 < a)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (hKQ : K ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R₀) b₀ c₀)
    (Θ : Set (PParabolic.Space n × ℝ)) (_hΘopen : IsOpen Θ) (_hΘbounded : Bornology.IsBounded Θ)
    (_hzero : (0 : PParabolic.Space n × ℝ) ∈ frontier Θ) :
    let d₀ : PParabolic.CapacityDatum n := ⟨R₀,b₀,c₀,a,K,hR₀,hbc,ha,hK,hKQ⟩
    let d₁ : PParabolic.CapacityDatum n := ⟨R₁,b₁,c₁,a,K,hR₁,hb.trans (hbc.trans hc),ha,hK,
      fun _ hz => ⟨hR (subset_closure (hKQ hz).1),hb.trans (hKQ hz).2.1,(hKQ hz).2.2.trans hc⟩⟩
    let E := Θᶜ
    0 < (n : ℝ) * (p.val - 2) + p.val ∧
    (∀ z (hz : z ∈ U), (u z : EReal) = PParabolic.pastEssLiminf U u ⟨z,hz⟩) ∧
    PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d₁ ≤ PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d₀ ∧
    (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d₁).toReal ≤ (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d₀).toReal ∧
    (∀ hp2 : 2 < p.val,
      PParabolic.wholeSpaceCapacity hn ⟨p,hp2⟩ K a hK ha ≤ PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d₀ ∧
      (PParabolic.wholeSpaceCapacity hn ⟨p,hp2⟩ K a hK ha).toReal ≤
        (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d₀).toReal) ∧
    (∀ K' : Set (PParabolic.Space n × ℝ), ∀ hK' : IsCompact K', ∀ hsub : K' ⊆ K,
      let dK : PParabolic.CapacityDatum n := { d₀ with compactSet := K', isCompact := hK', subset := hsub.trans hKQ }
      PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp dK ≤ PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d₀ ∧
      (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp dK).toReal ≤ (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d₀).toReal) ∧
    (∀ (a₁ a₂ : ℝ) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂), a₁ ≤ a₂ →
      let dA₁ : PParabolic.CapacityDatum n := { d₀ with height := a₁, height_pos := ha₁ }
      let dA₂ : PParabolic.CapacityDatum n := { d₀ with height := a₂, height_pos := ha₂ }
      PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp dA₁ ≤ PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp dA₂ ∧
      (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp dA₁).toReal ≤ (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp dA₂).toReal) ∧
    E = Θᶜ ∧
    ∃ (L Cstar c₀ η : ℝ) (hL : 4 < L),
      0 < Cstar ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < η ∧ η < 1/4 ∧
      (p.val < 2 → L = 8) ∧
      ∀ (q R : ℝ) (hq : 0 < q) (hR : 0 < R),
        let s := q ^ (2-p.val) * R ^ p.val
        ∀ (J : Set (PParabolic.Space n × ℝ)) (hJ : IsCompact J),
          J ⊆ closure (PParabolic.euclideanBall R ×ˢ Ioo (-4*s) (-2*s)) →
        ∀ (A : ℝ) (hA : 0 < A),
        ∃ hJQ : J ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (8*L*R)) (-5*s) s,
        let cd : PParabolic.CapacityDatum n :=
          { radius := 8*L*R, bottom := -5*s, top := s, height := A, compactSet := J,
            radius_pos := by
              have _hLpos : 0 < L := by linarith
              positivity
            bottom_lt_top := by
              have hspos : 0 < s := by dsimp [s]; positivity
              linarith
            height_pos := hA, isCompact := hJ, subset := hJQ }
        Cstar * (q*R^n) < (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp cd).toReal →
        (2 < p.val → ∀ x ∈ PParabolic.euclideanBall (L*R), ∀ t ∈ Icc (-s) (s/2),
          ∃ hz : (x,t) ∈ PParabolic.Capacity.cylinder cd, (q : EReal) ≤ PParabolic.capacitaryPotential p cd ⟨(x,t),hz⟩) ∧
        (p.val < 2 → ∀ x ∈ PParabolic.euclideanBall R, ∀ t ∈ Icc (-η*s) (η*s),
          ∃ hz : (x,t) ∈ PParabolic.Capacity.cylinder cd, (c₀*q : EReal) ≤ PParabolic.capacitaryPotential p cd ⟨(x,t),hz⟩) := by
  classical
  dsimp only
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val := by
    rcases hp with hp | hp
    · exact hp.1
    · have ht : 2 * (n : ℝ) / ((n : ℝ) + 1) < 2 :=
        (div_lt_iff₀ (by positivity : 0 < (n : ℝ) + 1)).2 (by nlinarith)
      exact ht.trans hp
  have hlambda : 0 < (n : ℝ) * (p.val - 2) + p.val := by
    have h := (div_lt_iff₀ (by positivity : 0 < (n : ℝ) + 1)).1 hpc
    nlinarith
  have hdomain := PParabolic.Boundary.Internal.Necessity.necessity_domain_capacity_compact_continuity_use_source hn p hp
    R₀ R₁ b₀ c₀ b₁ c₁ a hR₀ hR₁ hR hb hbc hc ha K hK hKQ
  have hwhole (hp2 : 2 < p.val) := PParabolic.Boundary.Internal.Necessity.necessity_whole_space_domain_capacity_use_source hn p hp2
    R₀ b₀ c₀ a hR₀ hbc ha K hK hKQ
  have hmono (K' : Set (PParabolic.Space n × ℝ)) (hK' : IsCompact K') (hsub : K' ⊆ K) :=
    PParabolic.Boundary.Internal.Legacy.Necessity.necessity_capacity_monotonicity_use hn p hp
      (⟨R₀,b₀,c₀,a,K,hR₀,hbc,ha,hK,hKQ⟩ : PParabolic.CapacityDatum n) K' hK' hsub
  have hheight := PParabolic.Boundary.Internal.Legacy.Necessity.necessity_capacity_monotonicity_use hn p hp
    (⟨R₀,b₀,c₀,a,K,hR₀,hbc,ha,hK,hKQ⟩ : PParabolic.CapacityDatum n) K hK Subset.rfl
  refine ⟨hlambda, ?_, hdomain.1, hdomain.2, ?_, ?_, hheight.2, rfl, ?_⟩
  · intro z hz
    exact PParabolic.Boundary.Internal.Necessity.bounded_superparabolic_past_canonical_use_site hn p hp U hU u hsuper hbounded z hz
  · intro hp2
    exact hwhole hp2
  · intro K' hK' hsub
    have hset := (hmono K' hK' hsub).1
    have hfin : PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp
        (⟨R₀,b₀,c₀,a,K,hR₀,hbc,ha,hK,hKQ⟩ : PParabolic.CapacityDatum n) < ⊤ :=
      (PParabolic.Capacity.Internal.Sufficiency.compactReductionFiniteCylinderRieszMeasure_characterization hn p hp
        (⟨R₀,b₀,c₀,a,K,hR₀,hbc,ha,hK,hKQ⟩ : PParabolic.CapacityDatum n)).2.2.2.2.1
    exact ⟨hset, ENNReal.toReal_mono hfin.ne hset⟩
  · exact PParabolic.exists_capacitaryReception n hn p hp
end Wiener.Necessity
