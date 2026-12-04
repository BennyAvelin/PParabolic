/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import PParabolic.Analysis.API.Vocabulary.Core
public import PParabolic.Analysis.Series.SeriesDivergence
public import PParabolic.Boundary.API.IntrinsicCriterion
public import PParabolic.Boundary.Necessity.IntrinsicWienerCriterion
public import PParabolic.Capacity.API.IntrinsicWienerMeasure
public import PParabolic.Perron.API.IsRegularBoundaryPoint

/-! Comparator solution declarations for IntrinsicCriterion. -/

@[expose] public section

namespace PParabolic.Comparator.IntrinsicCriterion
end PParabolic.Comparator.IntrinsicCriterion

namespace PParabolic.Boundary.Internal.Legacy.Necessity

section solution_001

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
      (PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p Θ ⟨0,hzero⟩ ↔ (∀ (a : ℝ) (ha : 0 < a), PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha))) ∧ (PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p Θ ⟨0,hzero⟩ ↔ (∀ k : ℕ, ∀ hk : 0 < k, PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T (1/(k:ℝ)) (PParabolic.IntrinsicWienerCertificate._proof_1 k hk)))) := by
  first | exact PParabolic.Boundary.Internal.Legacy.Necessity.intrinsic_wiener_criterion | (apply PParabolic.Boundary.Internal.Legacy.Necessity.intrinsic_wiener_criterion; all_goals assumption)

end solution_001

end PParabolic.Boundary.Internal.Legacy.Necessity

namespace PParabolic.Comparator.IntrinsicCriterion

end PParabolic.Comparator.IntrinsicCriterion

namespace PParabolic

section solution_002

open Set

open scoped BigOperators Topology

open PParabolic

theorem _root_.PParabolic.Comparator.IntrinsicCriterion.intrinsicWienerCertificate_exists {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) : Nonempty (IntrinsicWienerCertificate hn p hp) := by
  first | exact PParabolic.intrinsicWienerCertificate_exists | (apply PParabolic.intrinsicWienerCertificate_exists; all_goals assumption)

end solution_002

end PParabolic

namespace PParabolic.Comparator.IntrinsicCriterion

end PParabolic.Comparator.IntrinsicCriterion

namespace PParabolic

section solution_003

open Set

open scoped BigOperators Topology

open PParabolic

theorem _root_.PParabolic.Comparator.IntrinsicCriterion.wienerCriterion_intrinsic {n : ℕ} {hn : 2 ≤ n}
    {p : Exponent} {hp : IsWienerExponent n p} (c : IntrinsicWienerCertificate hn p hp)
    (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ) (hbΘ : Bornology.IsBounded Θ)
    (hzero : (0 : Space n × ℝ) ∈ frontier Θ) :
    let T : IntrinsicData n p := ⟨Θ,c.L,c.Cstar,hΘ,hbΘ,hzero,c.hL,c.hC,c.singular_L⟩
    IsRegularBoundaryPoint p Θ ⟨0,hzero⟩ ↔
      ∀ (a : ℝ) (ha : 0 < a), ¬ Summable (intrinsicWienerTerm hn p hp T a ha) := by
  exact @PParabolic.wienerCriterion_intrinsic n hn p hp c Θ hΘ hbΘ hzero

end solution_003

end PParabolic

namespace PParabolic.Comparator.IntrinsicCriterion

end PParabolic.Comparator.IntrinsicCriterion

namespace PParabolic

section solution_004

open Set

open scoped BigOperators Topology

open PParabolic

theorem _root_.PParabolic.Comparator.IntrinsicCriterion.wienerCriterion_intrinsic_reciprocal {n : ℕ} {hn : 2 ≤ n}
    {p : Exponent} {hp : IsWienerExponent n p} (c : IntrinsicWienerCertificate hn p hp)
    (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ) (hbΘ : Bornology.IsBounded Θ)
    (hzero : (0 : Space n × ℝ) ∈ frontier Θ) :
    let T : IntrinsicData n p := ⟨Θ,c.L,c.Cstar,hΘ,hbΘ,hzero,c.hL,c.hC,c.singular_L⟩
    IsRegularBoundaryPoint p Θ ⟨0,hzero⟩ ↔
      ∀ k : ℕ, ∀ hk : 0 < k, ¬ Summable (intrinsicWienerTerm hn p hp T (1/(k:ℝ)) (PParabolic.IntrinsicWienerCertificate._proof_1 k hk)) := by
  exact @PParabolic.wienerCriterion_intrinsic_reciprocal n hn p hp c Θ hΘ hbΘ hzero

end solution_004

end PParabolic

namespace PParabolic.Comparator.IntrinsicCriterion

end PParabolic.Comparator.IntrinsicCriterion
