/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ExteriorWave
public import PParabolic.Analysis.HausdorffSphere.SurfaceMeasure
public import PParabolic.Obstacle.Penalty.SourceStep
public import PParabolic.Obstacle.Penalty.RadialBoundaryCap
public import PParabolic.Obstacle.Penalty.RadialBoundaryCapAEComparison
public import PParabolic.Obstacle.Penalty.SpatialTranslationRepresentatives
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution
namespace Wiener.Evolution.Penalty
end Wiener.Evolution.Penalty

public section
noncomputable section
open Set MeasureTheory Wiener Wiener.Evolution
open scoped ENNReal Topology
namespace Wiener.Evolution.Penalty

private abbrev rcp10_joint_lipschitz_representative {n : ℕ} :=
  @PParabolic.Obstacle.Internal.Evolution.Penalty.smooth_penalty_joint_lipschitz_representative n

theorem _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.penalty_le_boundary_cap {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (a r R b T : ℝ) (ha : 0 ≤ a) (hr : 0 < r) (hrR : r < R)
    (hbt : b < T) (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.euclideanBall r ×ˢ Ioo b T)
    (hψbounds : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (N : ℕ) (hN : 1 ≤ N) (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T)
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u) :
    (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
      u t x ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCap p a r R x) ∧
    ∃ U : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn U ({x | PParabolic.spatialLength x ≤ R} ×ˢ Icc b T) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
        U (x, t.val) = u t x) ∧
      ∀ z ∈ {x | PParabolic.spatialLength x ≤ R} ×ˢ Icc b T,
        U z ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCap p a r R z.1 := by
  classical
  have hcapAE := PParabolic.Obstacle.Internal.Evolution.Penalty.penalty_le_boundary_cap_ae hn p a r R b T ha hr hrR hbt hp
    ψ hsψ hψbounds N u hu
  obtain ⟨U, hUcont, hUAE, hUzero, _hUinit, _hUrange, _hUsp, _hUtime, _hUjoint⟩ :=
    Wiener.Evolution.Penalty.rcp10_joint_lipschitz_representative hn p a r R b T ha hr hrR hbt hp
      ψ hψ hcψ hsψ hψbounds N hN u hu
  have hproperties := PParabolic.Obstacle.Internal.Evolution.Penalty.boundary_cap_explicit_properties hn p a r R ha hr hrR
  rcases hproperties with ⟨hFcont, _hFcd, _hfr, _hfR, _hderiv, _hderivBound,
    _hharm, _hannular, _hweak, _hMF, _hMG, _hplateau, hFboundary,
    _hrange, _hflux, _hfluxstrict, _hfull, _hpositive⟩
  have horder : ∀ t ∈ Icc b T, ∀ x ∈ PParabolic.euclideanBall R,
      U (x, t) ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCap p a r R x := by
    intro t ht x hx
    have hposAE : ∀ᵐ y ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
        max (U (y, t) - PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCap p a r R y) 0 = 0 := by
      filter_upwards [hUAE ⟨t, ht⟩, hcapAE ⟨t, ht⟩] with y hyU hycap
      rw [hyU]
      exact max_eq_right (sub_nonpos.mpr hycap)
    have hmap : MapsTo (fun y : PParabolic.Space n => (y, t)) (PParabolic.euclideanBall R)
        ({x | PParabolic.spatialLength x ≤ R} ×ˢ Icc b T) := by
      intro y hy
      change PParabolic.spatialLength y < R at hy
      exact ⟨hy.le, ht⟩
    have hmapCont : ContinuousOn (fun y : PParabolic.Space n => (y, t)) (PParabolic.euclideanBall R) :=
      continuousOn_id.prodMk continuousOn_const
    have hUsection : ContinuousOn (fun y : PParabolic.Space n => U (y, t)) (PParabolic.euclideanBall R) :=
      hUcont.comp hmapCont hmap
    have hFsection : ContinuousOn (fun y : PParabolic.Space n => PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCap p a r R y)
        (PParabolic.euclideanBall R) :=
      hFcont.mono (fun y hy => by
        change PParabolic.spatialLength y < R at hy
        exact hy.le)
    have hpair : ContinuousOn
        (fun y : PParabolic.Space n => (U (y, t) - PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCap p a r R y, (0 : ℝ)))
        (PParabolic.euclideanBall R) :=
      (hUsection.sub hFsection).prodMk continuousOn_const
    have hPsection : ContinuousOn
        (fun y : PParabolic.Space n => max (U (y, t) - PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCap p a r R y) 0)
        (PParabolic.euclideanBall R) := by
      change ContinuousOn (fun y => max ((fun z => U (z, t) - PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCap p a r R z) y) 0)
        (PParabolic.euclideanBall R)
      exact continuous_max.continuousOn.comp hpair (by
        intro y hy
        exact Set.mem_univ _)
    have hxzero := Measure.eqOn_open_of_ae_eq hposAE
      (PParabolic.Analysis.isOpen_euclideanBall R) hPsection continuousOn_const hx
    have hdiff : U (x, t) - PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCap p a r R x ≤ 0 := by
      calc
        _ ≤ max (U (x, t) - PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCap p a r R x) 0 := le_max_left _ _
        _ = 0 := hxzero
    exact sub_nonpos.mp hdiff
  refine ⟨hcapAE, U, hUcont, hUAE, ?_⟩
  intro z hz
  rcases z with ⟨x, t⟩
  rcases hz with ⟨hx, ht⟩
  by_cases hxr : PParabolic.spatialLength x < R
  · exact horder t ht x (by simpa [PParabolic.euclideanBall] using hxr)
  · have hxb : PParabolic.spatialLength x = R := le_antisymm hx (le_of_not_gt hxr)
    rw [hUzero t ht x (le_of_eq hxb.symm), hFboundary x hxb]

private theorem exists_radial_boundary_cap {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (a r R : ℝ) (ha : 0 ≤ a) (hr : 0 < r) (hrR : r < R) :
    ∃ F : PParabolic.Space n → ℝ, ∃ G : PParabolic.Space n → PParabolic.HilbertVec n,
      (∃ f : ℝ → ℝ, F = fun x => f (PParabolic.spatialLength x)) ∧
      ContinuousOn F {x | PParabolic.spatialLength x ≤ R} ∧
      PParabolic.FunctionSpaces.HasWeakGradientOn (PParabolic.euclideanBall R) F (fun x i => G x i) ∧
      MemLp F ∞ (volume.restrict (PParabolic.euclideanBall R)) ∧
      MemLp G ∞ (volume.restrict (PParabolic.euclideanBall R)) ∧
      (∀ x ∈ PParabolic.euclideanBall r, F x = a) ∧
      (∀ x, PParabolic.spatialLength x = R → F x = 0) ∧
      (∀ x ∈ PParabolic.euclideanBall R, 0 ≤ F x ∧ F x ≤ a) ∧
      (∀ φ : PParabolic.Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ PParabolic.euclideanBall R → (∀ x, 0 ≤ φ x) →
        Integrable (fun x => inner ℝ (PParabolic.Equation.pFlux p (G x)) (PParabolic.FunctionSpaces.smoothSpatialGradient φ x))
          (volume.restrict (PParabolic.euclideanBall R)) ∧
        0 ≤ ∫ x in PParabolic.euclideanBall R, inner ℝ (PParabolic.Equation.pFlux p (G x)) (PParabolic.FunctionSpaces.smoothSpatialGradient φ x)) ∧
      (∀ (b T : ℝ) (hbt : b < T)
        (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
        (ψ : PParabolic.Space n × ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ PParabolic.euclideanBall r ×ˢ Ioo b T →
        (∀ z, 0 ≤ ψ z ∧ ψ z ≤ a) →
        ∀ (N : ℕ), 1 ≤ N → ∀ u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T,
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall R) hp hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u →
        (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R), u t x ≤ F x) ∧
        ∃ U : PParabolic.Space n × ℝ → ℝ,
          ContinuousOn U ({x | PParabolic.spatialLength x ≤ R} ×ˢ Icc b T) ∧
          (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
            U (x, t.val) = u t x) ∧
          ∀ z ∈ {x | PParabolic.spatialLength x ≤ R} ×ˢ Icc b T, U z ≤ F z.1) := by
  classical
  let F : PParabolic.Space n → ℝ := PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCap (n := n) p a r R
  let G : PParabolic.Space n → PParabolic.HilbertVec n := PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCapGradient (n := n) p a r R
  have hproperties := PParabolic.Obstacle.Internal.Evolution.Penalty.boundary_cap_explicit_properties hn p a r R ha hr hrR
  rcases hproperties with ⟨hFcont, _hFcd, _hfr, _hfR, _hderiv, _hderivBound,
    _hharm, _hannular, hweak, hMF, hMG, hplateau, hFboundary,
    hrange, _hflux, _hfluxstrict, hfull, hpositive⟩
  refine ⟨F, G, ?_, hFcont, hweak, hMF, hMG, ?_, hFboundary, ?_, ?_, ?_⟩
  · exact ⟨PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCapProfile n p a r R, rfl⟩
  · intro x hx
    exact hplateau x hx.le
  · intro x hx
    exact hrange x hx.le
  · intro φ hφ hc hs hφ0
    have hfullφ := hfull φ hφ hc hs
    exact ⟨hfullφ.1, hpositive φ hφ hc hs hφ0⟩
  · intro b T hbt hp ψ hψ hcψ hsψ hψbounds N hN u hu
    exact PParabolic.Obstacle.Internal.Evolution.Penalty.penalty_le_boundary_cap hn p a r R b T ha hr hrR hbt hp
      ψ hψ hcψ hsψ hψbounds N hN u hu

end Wiener.Evolution.Penalty
