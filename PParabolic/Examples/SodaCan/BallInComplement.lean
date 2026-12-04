/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Examples.SodaCan.Irregular
public import PParabolic.Examples.Geometry.ClosedBall
public import PParabolic.Equation.Scaling.IntrinsicGeometry
public import PParabolic.Analysis.Geometry.EuclideanBall
public import Mathlib.Topology.Basic
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Examples
end Wiener.Examples

public section
noncomputable section

namespace Wiener.Examples

open Set Wiener Wiener.Sufficiency
open scoped Topology

private theorem soda_can_center_ball_eq_origin_ball {n : ℕ} (r : ℝ) :
    PParabolic.euclideanBall (n := n) r = PParabolic.Examples.euclideanBallAt (0 : PParabolic.Space n) r := by
  ext x
  simp [PParabolic.euclideanBall, PParabolic.Examples.euclideanBallAt]

/-- If the intrinsic ball radius lies below the soda-can profile, the whole
tested space-time band is outside the domain. The concentric half-ball also
fits inside the open intrinsic test ball. -/
theorem _root_.PParabolic.Examples.Internal.Examples.soda_can_regular_ball_in_complement {n : ℕ} (_hn : 2 ≤ n)
    (p : PParabolic.Exponent) (_hp : 2 < p.val) (_hpn : p.val < n)
    (l theta : ℝ) (hl : 0 < l) (htheta : 0 < theta)
    (T : PParabolic.IntrinsicData n p) (hT : T.theta = PParabolic.Examples.cuspDomain l theta)
    (j : ℕ) (_hj : 1 ≤ j) (q : ℝ) (hq : 0 < q)
    (hgeometry : theta * PParabolic.intrinsicRadius p j q hq ^ l ≤ PParabolic.intrinsicTime j) :
    let r := PParabolic.intrinsicRadius p j q hq
    let s := PParabolic.intrinsicTime j
    let B := closure (PParabolic.Examples.euclideanBallAt (0 : PParabolic.Space n) r)
    let J := Icc (-4 * s) (-2 * s)
    let E : Set (PParabolic.Space n × ℝ) := (PParabolic.Examples.cuspDomain (n := n) l theta)ᶜ
    let K := PParabolic.intrinsicTestSet T j q hq
    B ×ˢ J ⊆ E ∧
      K = B ×ˢ J ∧
      closure (PParabolic.Examples.euclideanBallAt (0 : PParabolic.Space n) (r / 2)) ×ˢ J ⊆ K ∧
      closure (PParabolic.Examples.euclideanBallAt (0 : PParabolic.Space n) (r / 2)) ⊆ PParabolic.euclideanBall r := by
  dsimp only
  let r := PParabolic.intrinsicRadius p j q hq
  let s := PParabolic.intrinsicTime j
  let B := closure (PParabolic.Examples.euclideanBallAt (0 : PParabolic.Space n) r)
  let J := Icc (-4 * s) (-2 * s)
  let E : Set (PParabolic.Space n × ℝ) := (PParabolic.Examples.cuspDomain (n := n) l theta)ᶜ
  let K := PParabolic.intrinsicTestSet T j q hq
  have hs : 0 < s := (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j q hq).1
  have hr : 0 < r := (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j q hq).2.1
  have hlength {x : PParabolic.Space n} (hx : x ∈ B) : PParabolic.spatialLength x ≤ r := by
    have h := PParabolic.Examples.Internal.Examples.closure_euclideanBallAt_subset (0 : PParabolic.Space n) r hx
    simpa using h
  have houtside {x : PParabolic.Space n} {t : ℝ} (hx : x ∈ B) (ht : t ∈ J) :
      (x, t) ∉ PParabolic.Examples.cuspDomain l theta := by
    intro hdomain
    rcases hdomain with ⟨htime, hprofile, hbounded⟩
    have hpow : PParabolic.spatialLength x ^ l ≤ r ^ l :=
      Real.rpow_le_rpow (Real.sqrt_nonneg _) (hlength hx) hl.le
    have hprofileBound : theta * PParabolic.spatialLength x ^ l ≤ theta * r ^ l :=
      mul_le_mul_of_nonneg_left hpow htheta.le
    have htimeBound : s ≤ -t := by
      change -4 * s ≤ t ∧ t ≤ -2 * s at ht
      linarith
    have hgeometry' : theta * r ^ l ≤ s := by
      simpa [r, s] using hgeometry
    linarith
  have hball : PParabolic.euclideanBall (n := n) r = PParabolic.Examples.euclideanBallAt (0 : PParabolic.Space n) r :=
    Wiener.Examples.soda_can_center_ball_eq_origin_ball r
  have hK : K = B ×ˢ J := by
    dsimp [K, B, J, PParabolic.intrinsicTestSet]
    rw [hT, hball]
    ext z
    constructor
    · rintro ⟨_, hz⟩
      exact hz
    · intro hz
      rcases hz with ⟨hx, ht⟩
      exact ⟨by simpa [E, Set.mem_compl_iff] using houtside hx ht, ⟨hx, ht⟩⟩
  have hhalf :
      closure (PParabolic.Examples.euclideanBallAt (0 : PParabolic.Space n) (r / 2)) ⊆ B := by
    intro x hx
    have hhalfpos : 0 < r / 2 := by linarith
    rw [PParabolic.Examples.closure_euclideanBallAt_eq (0 : PParabolic.Space n) hhalfpos] at hx
    change x ∈ closure (PParabolic.Examples.euclideanBallAt (0 : PParabolic.Space n) r)
    rw [PParabolic.Examples.closure_euclideanBallAt_eq (0 : PParabolic.Space n) hr]
    change PParabolic.spatialLength (x - 0) ≤ r
    change PParabolic.spatialLength (x - 0) ≤ r / 2 at hx
    simpa using (le_trans hx (by linarith : r / 2 ≤ r))
  have hopen :
      closure (PParabolic.Examples.euclideanBallAt (0 : PParabolic.Space n) (r / 2)) ⊆ PParabolic.euclideanBall (n := n) r := by
    intro x hx
    have hx' := PParabolic.Examples.Internal.Examples.closure_euclideanBallAt_subset (0 : PParabolic.Space n) (r / 2) hx
    rw [hball]
    change PParabolic.spatialLength (x - 0) < r
    change PParabolic.spatialLength (x - 0) ≤ r / 2 at hx'
    linarith
  refine ⟨?_, hK, ?_, hopen⟩
  · intro z hz
    rcases hz with ⟨hx, ht⟩
    change z ∉ PParabolic.Examples.cuspDomain l theta
    exact houtside hx ht
  · calc
      closure (PParabolic.Examples.euclideanBallAt (0 : PParabolic.Space n) (r / 2)) ×ˢ J ⊆ B ×ˢ J :=
        Set.prod_mono hhalf (Subset.rfl)
      _ = K := hK.symm

end Wiener.Examples
