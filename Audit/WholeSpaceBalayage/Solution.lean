/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Capacity.WholeSpace.Balayage.CapacitaryPotentialLeWholeSpaceCompactBalayage
public import PParabolic.Capacity.WholeSpace.Balayage.ExistsCofinalCompactBallReferences
public import PParabolic.Capacity.WholeSpace.Balayage.ExistsUniqueWholeSpaceCompactBalayageExhaustion
public import PParabolic.Capacity.WholeSpace.Balayage.WholeSpaceCompactBalayageBounds
public import PParabolic.Capacity.WholeSpace.Balayage.WholeSpaceCompactBalayageEqZeroOfBefore
public import PParabolic.Capacity.WholeSpace.Balayage.WholeSpaceCompactBalayageLeBallAdd
public import PParabolic.Capacity.WholeSpace.Balayage.WholeSpaceCompactBalayageTendsto
public import PParabolic.GeneralReference.CapacitaryPotential
public import PParabolic.GeneralReference.CapacityDatum
public import PParabolic.GeneralReference.Continuation
public import PParabolic.GeneralReference.OfBall
public import PParabolic.GeneralReference.ReferenceCylinder
public import PParabolic.GeneralReference.WholeSpaceCompactBalayage
public import PParabolic.Wiener.Reception.ExistsReceptionSaturationFiniteCumulative.SelectedFrame
public import PParabolic.Wiener.Reception.ExistsReceptionWholeSpaceCompactBalayageLeCumulativeSingular
public import PParabolic.Wiener.Reception.WholeSpaceCompactBalayageLeCumulativeSingular

/-! Comparator solution declarations for WholeSpaceBalayage. -/

@[expose] public section

namespace PParabolic.Comparator.WholeSpaceBalayage
end PParabolic.Comparator.WholeSpaceBalayage

namespace PParabolic.GeneralReference

section solution_001

set_option autoImplicit false

set_option relaxedAutoImplicit false

open Set

open scoped BigOperators Topology

open PParabolic.GeneralReference

theorem _root_.PParabolic.Comparator.WholeSpaceBalayage.wholeSpaceCompactBalayage_bounds {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p) (hp₂ : p.val < 2)
    (K : Set (Space n × ℝ)) (hK : IsCompact K) (a : ℝ) (ha : 0 < a)
    (z : Space n × ℝ) :
    0 ≤ wholeSpaceCompactBalayage hn p hp hp₂ K hK a ha z ∧
      wholeSpaceCompactBalayage hn p hp hp₂ K hK a ha z ≤ (a : EReal) := by
  first | exact PParabolic.GeneralReference.wholeSpaceCompactBalayage_bounds | (apply PParabolic.GeneralReference.wholeSpaceCompactBalayage_bounds; all_goals assumption)

end solution_001

end PParabolic.GeneralReference

namespace PParabolic.Comparator.WholeSpaceBalayage

end PParabolic.Comparator.WholeSpaceBalayage

namespace PParabolic.GeneralReference

section solution_002

set_option autoImplicit false

set_option relaxedAutoImplicit false

open Set

open scoped BigOperators Topology

open PParabolic.GeneralReference

theorem _root_.PParabolic.Comparator.WholeSpaceBalayage.wholeSpaceCompactBalayage_eq_zero_of_before {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p) (hp₂ : p.val < 2)
    (K : Set (Space n × ℝ)) (hK : IsCompact K) (a : ℝ) (ha : 0 < a)
    (z : Space n × ℝ) (hz : ∀ y ∈ K, z.2 ≤ y.2) :
    wholeSpaceCompactBalayage hn p hp hp₂ K hK a ha z = 0 := by
  first | exact PParabolic.GeneralReference.wholeSpaceCompactBalayage_eq_zero_of_before | (apply PParabolic.GeneralReference.wholeSpaceCompactBalayage_eq_zero_of_before; all_goals assumption)

end solution_002

end PParabolic.GeneralReference

namespace PParabolic.Comparator.WholeSpaceBalayage

end PParabolic.Comparator.WholeSpaceBalayage

namespace PParabolic.GeneralReference

section solution_003

set_option autoImplicit false

set_option relaxedAutoImplicit false

open Set

open scoped BigOperators Topology

open PParabolic.GeneralReference

theorem _root_.PParabolic.Comparator.WholeSpaceBalayage.capacitaryPotential_le_wholeSpaceCompactBalayage {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p) (hp₂ : p.val < 2)
    (d : CapacityDatum n) (z : cylinder d.toReferenceCylinder) :
    (capacitaryPotential hn p hp d z : EReal) ≤
      wholeSpaceCompactBalayage hn p hp hp₂ d.compactSet d.isCompact d.height d.height_pos z.val := by
  first | exact PParabolic.GeneralReference.capacitaryPotential_le_wholeSpaceCompactBalayage | (apply PParabolic.GeneralReference.capacitaryPotential_le_wholeSpaceCompactBalayage; all_goals assumption)

end solution_003

end PParabolic.GeneralReference

namespace PParabolic.Comparator.WholeSpaceBalayage

end PParabolic.Comparator.WholeSpaceBalayage

namespace PParabolic.GeneralReference

section solution_004

set_option autoImplicit false

set_option relaxedAutoImplicit false

open Set

open scoped BigOperators Topology

open PParabolic.GeneralReference

theorem _root_.PParabolic.Comparator.WholeSpaceBalayage.wholeSpaceCompactBalayage_le_ball_add {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p) (hp₂ : p.val < 2)
    (K : Set (Space n × ℝ)) (hK : IsCompact K) (a : ℝ) (ha : 0 < a)
    (b₀ : ℝ) (hb₀ : ∀ y ∈ K, b₀ < y.2) (δ : ℝ) (hδ : 0 < δ) :
    ∃ Rδ : ℝ, 0 < Rδ ∧
      ∀ (d : PParabolic.CapacityDatum n), Rδ ≤ d.radius → d.bottom ≤ b₀ →
        d.compactSet = K → d.height = a →
        ∀ z : cylinder (ofBall d).toReferenceCylinder,
          wholeSpaceCompactBalayage hn p hp hp₂ K hK a ha z.val ≤
            ((capacitaryPotential hn p hp (ofBall d) z + δ : ℝ) : EReal) := by
  first | exact PParabolic.GeneralReference.wholeSpaceCompactBalayage_le_ball_add | (apply PParabolic.GeneralReference.wholeSpaceCompactBalayage_le_ball_add; all_goals assumption)

end solution_004

end PParabolic.GeneralReference

namespace PParabolic.Comparator.WholeSpaceBalayage

end PParabolic.Comparator.WholeSpaceBalayage

namespace PParabolic.GeneralReference

section solution_005

set_option autoImplicit false

set_option relaxedAutoImplicit false

open Set

open scoped BigOperators Topology

open PParabolic.GeneralReference

theorem _root_.PParabolic.Comparator.WholeSpaceBalayage.exists_cofinal_compact_ball_references {n : ℕ}
    (K : Set (Space n × ℝ)) (hK : IsCompact K) (a : ℝ) (ha : 0 < a)
    (z : Space n × ℝ) (b₀ : ℝ) (hb₀ : ∀ y ∈ K, b₀ < y.2) (hbz : b₀ < z.2) :
    ∃ D : ℕ → PParabolic.CapacityDatum n,
      (∀ k, (D k).compactSet = K) ∧ (∀ k, (D k).height = a) ∧
      (∀ k, (D k).bottom = b₀) ∧
      (∀ k, z ∈ cylinder (ofBall (D k)).toReferenceCylinder) ∧
      (∀ i j : ℕ, i ≤ j →
        continuation (ofBall (D i)).domain (D i).bottom ⊆
          continuation (ofBall (D j)).domain (D j).bottom) ∧
      (∀ R : ℝ, 0 < R → ∃ k,
        (euclideanBall R ×ˢ Ioi b₀ : Set (Space n × ℝ)) ⊆
          continuation (ofBall (D k)).domain (D k).bottom) := by
  first | exact PParabolic.GeneralReference.exists_cofinal_compact_ball_references | (apply PParabolic.GeneralReference.exists_cofinal_compact_ball_references; all_goals assumption)

end solution_005

end PParabolic.GeneralReference

namespace PParabolic.Comparator.WholeSpaceBalayage

end PParabolic.Comparator.WholeSpaceBalayage

namespace PParabolic.GeneralReference

section solution_006

set_option autoImplicit false

set_option relaxedAutoImplicit false

open Set

open scoped BigOperators Topology

open PParabolic.GeneralReference

theorem _root_.PParabolic.Comparator.WholeSpaceBalayage.wholeSpaceCompactBalayage_tendsto {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p) (hp₂ : p.val < 2)
    (K : Set (Space n × ℝ)) (hK : IsCompact K) (a : ℝ) (ha : 0 < a)
    (z : Space n × ℝ) (b₀ : ℝ) (hb₀ : ∀ y ∈ K, b₀ < y.2) (hbz : b₀ < z.2)
    (D : ℕ → CapacityDatum n)
    (hKD : ∀ k, (D k).compactSet = K) (haD : ∀ k, (D k).height = a)
    (hzD : ∀ k, z ∈ cylinder (D k).toReferenceCylinder)
    (hnested : ∀ i j : ℕ, i ≤ j →
      continuation (D i).domain (D i).bottom ⊆ continuation (D j).domain (D j).bottom)
    (hcofinal : ∀ R : ℝ, 0 < R → ∃ k,
      (euclideanBall R ×ˢ Ioi b₀ : Set (Space n × ℝ)) ⊆
        continuation (D k).domain (D k).bottom) :
    Filter.Tendsto (fun k => (capacitaryPotential hn p hp (D k) ⟨z, hzD k⟩ : EReal))
      Filter.atTop (nhds (wholeSpaceCompactBalayage hn p hp hp₂ K hK a ha z)) := by
  first | exact PParabolic.GeneralReference.wholeSpaceCompactBalayage_tendsto | (apply PParabolic.GeneralReference.wholeSpaceCompactBalayage_tendsto; all_goals assumption)

end solution_006

end PParabolic.GeneralReference

namespace PParabolic.Comparator.WholeSpaceBalayage

end PParabolic.Comparator.WholeSpaceBalayage

namespace PParabolic.GeneralReference

section solution_007

set_option autoImplicit false

set_option relaxedAutoImplicit false

open Set

open scoped BigOperators Topology

open PParabolic.GeneralReference

theorem _root_.PParabolic.Comparator.WholeSpaceBalayage.existsUnique_wholeSpaceCompactBalayage_exhaustion {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p) (hp₂ : p.val < 2)
    (K : Set (Space n × ℝ)) (hK : IsCompact K) (a : ℝ) (ha : 0 < a) :
    ∃! u : Space n × ℝ → EReal,
      (∀ z : Space n × ℝ, (∀ y ∈ K, z.2 ≤ y.2) → u z = 0) ∧
      ∀ (z : Space n × ℝ) (b₀ : ℝ), (∀ y ∈ K, b₀ < y.2) → b₀ < z.2 →
      ∀ (D : ℕ → CapacityDatum n),
        (∀ k, (D k).compactSet = K) → (∀ k, (D k).height = a) →
        ∀ (hzD : ∀ k, z ∈ cylinder (D k).toReferenceCylinder),
        (∀ i j : ℕ, i ≤ j →
          continuation (D i).domain (D i).bottom ⊆ continuation (D j).domain (D j).bottom) →
        (∀ R : ℝ, 0 < R → ∃ k,
          (euclideanBall R ×ˢ Ioi b₀ : Set (Space n × ℝ)) ⊆
            continuation (D k).domain (D k).bottom) →
        Filter.Tendsto (fun k => (capacitaryPotential hn p hp (D k) ⟨z, hzD k⟩ : EReal))
          Filter.atTop (nhds (u z)) := by
  first | exact PParabolic.GeneralReference.existsUnique_wholeSpaceCompactBalayage_exhaustion | (apply PParabolic.GeneralReference.existsUnique_wholeSpaceCompactBalayage_exhaustion; all_goals assumption)

end solution_007

end PParabolic.GeneralReference

namespace PParabolic.Comparator.WholeSpaceBalayage

end PParabolic.Comparator.WholeSpaceBalayage

namespace PParabolic.GeneralReference

section solution_008

set_option autoImplicit false

set_option relaxedAutoImplicit false

open Set

open scoped BigOperators Topology

open PParabolic.GeneralReference

theorem _root_.PParabolic.Comparator.WholeSpaceBalayage.wholeSpaceCompactBalayage_le_cumulative_singular
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (hp₂ : p.val < 2) :
    let F := PParabolic.Internal.TierC.tc_c79_selected_frame hn p hp
    ∃ C : ℝ, 0 < C ∧
      ∀ (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ)
        (hbΘ : Bornology.IsBounded Θ) (hzero : (0 : Space n × ℝ) ∈ frontier Θ),
      let T : IntrinsicData n p := ⟨Θ, F.L, F.Cstar, hΘ, hbΘ, hzero,
        F.hL, F.hCstar, F.hLsing⟩
      ∀ (a R₀ : ℝ) (ha : 0 < a), 0 < R₀ →
      ∀ (N m : ℕ), 1 ≤ N → N ≤ m →
      let K := ⋃ j ∈ Finset.Icc N m,
        Θᶜ ∩ (closure (euclideanBall R₀) ×ˢ Icc (-4 * intrinsicTime j) (-2 * intrinsicTime j))
      ∃ hK : IsCompact K,
        wholeSpaceCompactBalayage hn p hp hp₂ K hK a ha 0 ≤
          ((min a (C * ∑ j ∈ Finset.Icc N m, intrinsicWienerTerm hn p hp T a ha j) : ℝ) : EReal) := by
  first | exact PParabolic.GeneralReference.wholeSpaceCompactBalayage_le_cumulative_singular | (apply PParabolic.GeneralReference.wholeSpaceCompactBalayage_le_cumulative_singular; all_goals assumption)

end solution_008

end PParabolic.GeneralReference

namespace PParabolic.Comparator.WholeSpaceBalayage

end PParabolic.Comparator.WholeSpaceBalayage

namespace PParabolic.GeneralReference

section solution_009

set_option autoImplicit false

set_option relaxedAutoImplicit false

open Set

open scoped BigOperators Topology

open PParabolic.GeneralReference

theorem _root_.PParabolic.Comparator.WholeSpaceBalayage.exists_reception_wholeSpaceCompactBalayage_le_cumulative_singular
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (hp₂ : p.val < 2) :
    ∃ (L Cstar c₀ η C : ℝ) (hL : 4 < L) (hCstar : 0 < Cstar)
      (hLs : p.val < 2 → L = 8),
      0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < η ∧ η < 1 / 4 ∧
      CapacitaryReception hn p hp L Cstar c₀ η hL ∧ 0 < C ∧
      ∀ (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ)
        (hbΘ : Bornology.IsBounded Θ) (hzero : (0 : Space n × ℝ) ∈ frontier Θ),
      let T : IntrinsicData n p := ⟨Θ, L, Cstar, hΘ, hbΘ, hzero, hL, hCstar, hLs⟩
      ∀ (a R₀ : ℝ) (ha : 0 < a), 0 < R₀ →
      ∀ (N m : ℕ), 1 ≤ N → N ≤ m →
      let K := ⋃ j ∈ Finset.Icc N m,
        Θᶜ ∩ (closure (euclideanBall R₀) ×ˢ Icc (-4 * intrinsicTime j) (-2 * intrinsicTime j))
      ∃ hK : IsCompact K,
        wholeSpaceCompactBalayage hn p hp hp₂ K hK a ha 0 ≤
          ((min a (C * ∑ j ∈ Finset.Icc N m, intrinsicWienerTerm hn p hp T a ha j) : ℝ) : EReal) := by
  first | exact PParabolic.GeneralReference.exists_reception_wholeSpaceCompactBalayage_le_cumulative_singular | (apply PParabolic.GeneralReference.exists_reception_wholeSpaceCompactBalayage_le_cumulative_singular; all_goals assumption)

end solution_009

end PParabolic.GeneralReference

namespace PParabolic.Comparator.WholeSpaceBalayage

end PParabolic.Comparator.WholeSpaceBalayage
