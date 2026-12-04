/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import PParabolic.Analysis.API.Vocabulary.Core
public import PParabolic.Analysis.Series.SeriesDivergence
public import PParabolic.Capacity.API.IntrinsicWienerMeasure
public import PParabolic.Perron.API.IsRegularBoundaryPoint

/-! Comparator challenge declarations for IntrinsicCriterion. -/

@[expose] public section

namespace PParabolic
open Set
open scoped BigOperators Topology
open PParabolic
structure IntrinsicWienerCertificate {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) where
  /-- The spatial reception scale. -/
  L : ℝ
  /-- The capacity threshold. -/
  Cstar : ℝ
  /-- The singular reception coefficient. -/
  c₀ : ℝ
  /-- The time reception factor. -/
  η : ℝ
  /-- The reception scale exceeds four. -/
  hL : 4 < L
  /-- The capacity threshold is positive. -/
  hC : 0 < Cstar
  /-- The singular range uses spatial scale eight. -/
  singular_L : p.val < 2 → L = 8
  /-- The singular coefficient is positive. -/
  c₀_pos : 0 < c₀
  /-- The singular coefficient is at most one. -/
  c₀_le_one : c₀ ≤ 1
  /-- The time factor is positive. -/
  η_pos : 0 < η
  /-- The time factor is less than one quarter. -/
  η_lt_quarter : η < 1/4
  /-- Capacitary reception holds with these constants. -/
  reception : CapacitaryReception hn p hp L Cstar c₀ η hL
  /-- The criterion at every positive height, uniformly over admissible domains. -/
  all_heights : ∀ (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ)
    (hbΘ : Bornology.IsBounded Θ) (hzero : (0 : Space n × ℝ) ∈ frontier Θ),
    let T : IntrinsicData n p := ⟨Θ,L,Cstar,hΘ,hbΘ,hzero,hL,hC,singular_L⟩
    IsRegularBoundaryPoint p Θ ⟨0,hzero⟩ ↔
      ∀ (a : ℝ) (ha : 0 < a), ¬ Summable (intrinsicWienerTerm hn p hp T a ha)
  /-- The criterion at reciprocal positive integer heights on the same data. -/
  reciprocal_heights : ∀ (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ)
    (hbΘ : Bornology.IsBounded Θ) (hzero : (0 : Space n × ℝ) ∈ frontier Θ),
    let T : IntrinsicData n p := ⟨Θ,L,Cstar,hΘ,hbΘ,hzero,hL,hC,singular_L⟩
    IsRegularBoundaryPoint p Θ ⟨0,hzero⟩ ↔
      ∀ k : ℕ, ∀ hk : 0 < k, ¬ Summable (intrinsicWienerTerm hn p hp T (1/(k:ℝ)) (by positivity))
end PParabolic

namespace PParabolic.Comparator.IntrinsicCriterion
end PParabolic.Comparator.IntrinsicCriterion

namespace PParabolic.Boundary.Internal.Legacy.Necessity

section challenge_001

open Set Wiener Wiener.Sufficiency Wiener.Comparison Wiener.PotentialTheory

open scoped BigOperators

open Wiener.Necessity

theorem _root_.PParabolic.Comparator.IntrinsicCriterion.intrinsic_wiener_criterion
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val) :
    ∃ (L Cstar c₀ η : ℝ) (hL : 4 < L) (hC : 0 < Cstar) (hLs : p.val < 2 → L = 8),
      0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < η ∧ η < 1/4 ∧
      (∀ (q R : ℝ) (hq : 0 < q) (hR : 0 < R),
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
      ∀ (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ) (hbΘ : Bornology.IsBounded Θ)
      (hzero : (0 : PParabolic.Space n × ℝ) ∈ frontier Θ),
      let T : PParabolic.IntrinsicData n p := ⟨Θ,L,Cstar,hΘ,hbΘ,hzero,hL,hC,hLs⟩
      (PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p Θ ⟨0,hzero⟩ ↔ (∀ (a : ℝ) (ha : 0 < a), PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha))) ∧ (PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p Θ ⟨0,hzero⟩ ↔ (∀ k : ℕ, ∀ hk : 0 < k, PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T (1/(k:ℝ)) (by positivity)))) := by sorry

end challenge_001

end PParabolic.Boundary.Internal.Legacy.Necessity

namespace PParabolic.Comparator.IntrinsicCriterion

end PParabolic.Comparator.IntrinsicCriterion

namespace PParabolic

section challenge_002

open Set

open scoped BigOperators Topology

open PParabolic

theorem _root_.PParabolic.Comparator.IntrinsicCriterion.intrinsicWienerCertificate_exists {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) : Nonempty (IntrinsicWienerCertificate hn p hp) := by sorry

end challenge_002

end PParabolic

namespace PParabolic.Comparator.IntrinsicCriterion

end PParabolic.Comparator.IntrinsicCriterion

namespace PParabolic

section challenge_003

open Set

open scoped BigOperators Topology

open PParabolic

theorem _root_.PParabolic.Comparator.IntrinsicCriterion.wienerCriterion_intrinsic {n : ℕ} {hn : 2 ≤ n}
    {p : Exponent} {hp : IsWienerExponent n p} (c : IntrinsicWienerCertificate hn p hp)
    (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ) (hbΘ : Bornology.IsBounded Θ)
    (hzero : (0 : Space n × ℝ) ∈ frontier Θ) :
    let T : IntrinsicData n p := ⟨Θ,c.L,c.Cstar,hΘ,hbΘ,hzero,c.hL,c.hC,c.singular_L⟩
    IsRegularBoundaryPoint p Θ ⟨0,hzero⟩ ↔
      ∀ (a : ℝ) (ha : 0 < a), ¬ Summable (intrinsicWienerTerm hn p hp T a ha) := by sorry

end challenge_003

end PParabolic

namespace PParabolic.Comparator.IntrinsicCriterion

end PParabolic.Comparator.IntrinsicCriterion

namespace PParabolic

section challenge_004

open Set

open scoped BigOperators Topology

open PParabolic

theorem _root_.PParabolic.Comparator.IntrinsicCriterion.wienerCriterion_intrinsic_reciprocal {n : ℕ} {hn : 2 ≤ n}
    {p : Exponent} {hp : IsWienerExponent n p} (c : IntrinsicWienerCertificate hn p hp)
    (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ) (hbΘ : Bornology.IsBounded Θ)
    (hzero : (0 : Space n × ℝ) ∈ frontier Θ) :
    let T : IntrinsicData n p := ⟨Θ,c.L,c.Cstar,hΘ,hbΘ,hzero,c.hL,c.hC,c.singular_L⟩
    IsRegularBoundaryPoint p Θ ⟨0,hzero⟩ ↔
      ∀ k : ℕ, ∀ hk : 0 < k, ¬ Summable (intrinsicWienerTerm hn p hp T (1/(k:ℝ)) (by positivity)) := by sorry

end challenge_004

end PParabolic

namespace PParabolic.Comparator.IntrinsicCriterion

end PParabolic.Comparator.IntrinsicCriterion
