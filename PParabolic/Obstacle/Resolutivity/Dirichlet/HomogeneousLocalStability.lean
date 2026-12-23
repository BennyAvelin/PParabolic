/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.Analysis.ConjugateExponent
import PParabolic.Obstacle.Resolutivity.Dirichlet.LocalGradientStability.NodeParent
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section

open Set MeasureTheory Filter Topology Wiener Wiener.LocalEnergy.Weak
  Wiener.Resolutivity.Dirichlet
open scoped ENNReal NNReal

namespace Wiener.Resolutivity.Dirichlet

/-- In dimension at least one, uniformly bounded weak solutions on an open set converging uniformly
on compact sets have a common limiting weak gradient with the stated compact-cylinder gradient
and flux convergence. -/
private theorem dd5_local_stability_step {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    (M : ℝ) (hM : 0 ≤ M)
    (uSeq : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hu : ∀ j, PParabolic.IsWeakSolution p U (uSeq j))
    (hbound : ∀ j, ∀ᵐ z ∂volume.restrict U, ‖uSeq j z‖ ≤ M)
    (u : PParabolic.Space n × ℝ → ℝ)
    (huniform : ∀ K, IsCompact K → K ⊆ U → TendstoUniformlyOn uSeq u atTop K) :
    ∃ G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
    ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      (∀ j, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U (uSeq j) (G j)) ∧
      PParabolic.IsWeakSolution p U u ∧
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u H ∧
      ∀ (D : Set (PParabolic.Space n)) (_hD : IsOpen D)
        (_hDc : IsCompact (closure D)) (a c : ℝ) (_hac : a < c),
        IsCompact (closure (PParabolic.spaceTimeCylinder D a c)) →
        closure (PParabolic.spaceTimeCylinder D a c) ⊆ U →
        Tendsto (fun j => eLpNorm (fun z => G j z-H z) p.q
          (volume.restrict (closure (PParabolic.spaceTimeCylinder D a c)))) atTop (𝓝 0) ∧
        Tendsto (fun j => eLpNorm
          (fun z => PParabolic.Equation.pFlux p (G j z)-PParabolic.Equation.pFlux p (H z)) p.dual.q
          (volume.restrict (closure (PParabolic.spaceTimeCylinder D a c)))) atTop (𝓝 0) := by
  exact PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dd51_parent_node hn p hU M hM uSeq hu hbound u huniform

/-- Homogeneous weak solutions are stable under locally uniform convergence;
the output gradient is the distributional spatial gradient of the specified
limit function. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dd5_homogeneous_stability {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    (uSeq : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hu : ∀ j, PParabolic.IsWeakSolution p U (uSeq j))
    (hbounded : ∃ M : ℝ, 0 ≤ M ∧
      ∀ j, ∀ᵐ z ∂volume.restrict U, ‖uSeq j z‖ ≤ M)
    (u : PParabolic.Space n × ℝ → ℝ)
    (huniform : ∀ K, IsCompact K → K ⊆ U → TendstoUniformlyOn uSeq u atTop K) :
    ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.IsWeakSolution p U u ∧ PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u H := by
  obtain ⟨M, hM, hbound⟩ := hbounded
  obtain ⟨_G, H, _hG, huLimit, hH, _hLocal⟩ :=
    Wiener.Resolutivity.Dirichlet.dd5_local_stability_step hn p hU M hM uSeq hu hbound u huniform
  exact ⟨H, huLimit, hH⟩

end Wiener.Resolutivity.Dirichlet
end
