/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.RemovalRetainedObstacleComposition
public import PParabolic.Boundary.Necessity.RemovalUniformStabilization
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set MeasureTheory Filter Wiener Wiener.Evolution Wiener.Evolution.Penalty Wiener.LocalEnergy.Weak
open scoped Topology ENNReal

/-- The penalty-level mass and smoothing bounds use the actual continuous
penalty families converging to the two source obstacle potentials. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.removal_ball_penalty_bounds_identified {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (R b T a tstar : ℝ) (hR : 0 < R) (hbT : b < T) (ha : 0 < a)
      (_htT : tstar < T)
      (ψ φ : PParabolic.Space n × ℝ → ℝ) (_hψ : Continuous ψ) (_hφ : Continuous φ)
      (_hcψ : HasCompactSupport ψ) (hcφ : HasCompactSupport φ)
      (_hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)
      (hsφ : tsupport φ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)
      (_hψa : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) (_hφa : ∀ y, 0 ≤ φ y ∧ φ y ≤ a)
      (_hend : ∀ y, tstar < y.2 → φ y = 0) (j : ℕ),
    let D := PParabolic.euclideanBall (n := n) R
    let Ω := PParabolic.Analysis.Comparison.continuationCylinder R b
    let cap := PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp)
      ⟨R,b,T,a,tsupport φ,hR,hbT,ha,hcφ,hsφ⟩
    let Family := fun (ξ W : PParabolic.Space n × ℝ → ℝ) =>
      ∃ hpE : 2*(n:ℝ)/((n:ℝ)+2) < p.val,
      ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R b,
      ∃ u : ℕ → PParabolic.Space n × ℝ → ℝ, ∃ U : PParabolic.Space n × ℝ → ℝ,
        (∀ k S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall R) hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (k+1) ξ) (paths k S hS)) ∧
        (∀ k S (hS : b < S), ContinuousOn (u k) (closure D ×ˢ Icc b S) ∧
          (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => u k (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
            (PParabolic.FunctionSpaces.Evolution.HPath.interior (paths k S hS) t : PParabolic.Space n → ℝ))) ∧
        (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ Ω →
          TendstoUniformlyOn (fun k z => u k z) U atTop K) ∧
        (∀ z ∈ Ω, PParabolic.Analysis.Comparison.lowerRegularization Ω (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ξ) z =
          (U z : EReal)) ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (fun x => W (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          fun x => u j (x,t.val)) ∧ W =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T] u j
    ∃ U V : PParabolic.Space n × ℝ → ℝ,
      Family ψ U ∧ Family (fun y => max (ψ y) (φ y)) V ∧
      (∀ᵐ t ∂volume.restrict (Ioo b T),
        (∫⁻ x in D, ENNReal.ofReal (V (x,t)-U (x,t))) ≤ cap) ∧
      (∀ᵐ t ∂volume.restrict (Ioo (max b tstar) T), ∀ᵐ x ∂volume.restrict D,
        V (x,t)-U (x,t) ≤ C*cap.toReal^(p.val/((n:ℝ)*(p.val-2)+p.val))*
          (t-tstar)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val))) := by
  obtain ⟨C,hC,hpenalty⟩ := PParabolic.Boundary.Internal.Necessity.removal_penalty_ball_capacity_smoothing_all hn p hp
  refine ⟨C,hC,?_⟩
  intro R b T a tstar hR hbT ha htT ψ φ hψ hφ hcψ hcφ hsψ hsφ hψa hφa hend j
  dsimp only
  let χ : PParabolic.Space n × ℝ → ℝ := fun z => max (ψ z) (φ z)
  have hcχ : HasCompactSupport χ := by
    have hsupp : tsupport χ ⊆ tsupport ψ ∪ tsupport φ := by
      apply closure_minimal
      · exact (Function.support_max ψ φ).trans (union_subset_union subset_closure subset_closure)
      · exact (isClosed_tsupport ψ).union (isClosed_tsupport φ)
    exact (hcψ.union hcφ).of_isClosed_subset (isClosed_tsupport χ) hsupp
  have hsχ : tsupport χ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T := by
    apply (show tsupport χ ⊆ tsupport ψ ∪ tsupport φ from ?_).trans (union_subset hsψ hsφ)
    apply closure_minimal
    · exact (Function.support_max ψ φ).trans (union_subset_union subset_closure subset_closure)
    · exact (isClosed_tsupport ψ).union (isClosed_tsupport φ)
  have hχa (y : PParabolic.Space n × ℝ) : 0 ≤ χ y ∧ χ y ≤ a :=
    ⟨le_max_of_le_left (hψa y).1,max_le (hψa y).2 (hφa y).2⟩
  obtain ⟨hpE,u,z,v,U,Z,V,GU,GV,hu,hz,hv,hEU,hEV,hshare,hlate,hpositive,hunforced,hmass,hsmooth⟩ :=
    hpenalty R b T a tstar hR hbT ha htT ψ φ hψ hφ hcψ hcφ hsψ hsφ hψa hφa hend j
  obtain ⟨hpU,pathsU,fU,PU,hsolU,hrepU,hconvU,hidU,hpathU,hsecU,hfullU⟩ :=
    PParabolic.Boundary.Internal.Necessity.removal_raw_identifies_continuous_penalty hn p hp R b T a hR hbT ha.le ψ hψ hcψ hsψ hψa j
      hpE u hu U GU hEU (hshare.mono fun _ ht => ht.1)
  obtain ⟨hpV,pathsV,fV,PV,hsolV,hrepV,hconvV,hidV,hpathV,hsecV,hfullV⟩ :=
    PParabolic.Boundary.Internal.Necessity.removal_raw_identifies_continuous_penalty hn p hp R b T a hR hbT ha.le χ (hψ.max hφ) hcχ hsχ hχa j
      hpE v hv V GV hEV (hshare.mono fun _ ht => ht.2.2)
  exact ⟨U,V,⟨hpU,pathsU,fU,PU,hsolU,hrepU,hconvU,hidU,hsecU,hfullU⟩,
    ⟨hpV,pathsV,fV,PV,hsolV,hrepV,hconvV,hidV,hsecV,hfullV⟩,hmass,hsmooth⟩
end Wiener.Necessity
end
