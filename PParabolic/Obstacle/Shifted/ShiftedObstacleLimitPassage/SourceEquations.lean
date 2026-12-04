/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.SourceLimits
import PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.SourceApprox
import PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.SingleRegularizations
import PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.ResidualLimits
import PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.PhysicalEquations
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Obstacle
open MeasureTheory Filter Set Wiener Evolution
open scoped ENNReal Topology

private def c29EAt {n : ℕ} (p : PParabolic.Exponent) (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n)
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (a : Lp (PParabolic.HilbertVec n) p.q g.μ) : Prop :=
    let w := F.limit g data a
    (∀ φ : PParabolic.Space n × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ g.Q → (∀ y, 0 ≤ φ y) →
      0 ≤ ∫ y, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceDistribution p g (F.valueMap g) data a w φ y ∂g.μ) ∧
    (∀ O : Set (PParabolic.Space n × ℝ), IsOpen O → O ⊆ g.Q →
      ∀ M : ℝ, g.T * ‖data.q‖ < M → (∀ y ∈ O, data.psi y = -M) →
      ∀ φ : PParabolic.Space n × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ O →
      (∫ y, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceDistribution p g (F.valueMap g) data a w φ y ∂g.μ.restrict O) = 0)


private theorem c29E_pass {n : ℕ} {p : PParabolic.Exponent}
    (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (hident : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C26LimitIdentification p n F R)
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g)
    (a : Lp (PParabolic.HilbertVec n) p.q g.μ) (aseq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g a)
    (δs : ℕ → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p)
    (hδ : Tendsto (fun k => (δs k).val) atTop (𝓝 0))
    (hU : Tendsto (fun k => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data (aseq.fields k) (δs k)
      (R.solution g data (aseq.fields k) (δs k))) atTop (𝓝 (F.limit g data a).U))
    (hG : Tendsto (fun k => (R.solution g data (aseq.fields k) (δs k)).maps.G
      (R.solution g data (aseq.fields k) (δs k)).lim.u) atTop
      (𝓝 ((F.limit g data a).G (F.limit g data a).u))) : c29EAt p F g data a := by
  constructor
  · intro φ hφ hc hsupp hn
    let φQ : PParabolic.Analysis.smoothTestSubmodule g.Q := ⟨φ,hφ,hc,hsupp⟩
    have hl := (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_source_residual_tendsto F R hident g data a aseq δs hδ hU hG φQ).2
    have hpos (k : ℕ) := (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_physical_test_inequality g data (aseq.fields k) (δs k)
      (R.solution g data (aseq.fields k) (δs k)) φQ hn).2
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hl (Eventually.of_forall hpos)
  · intro O hOopen hO M hM hconst φ hφ hc hsupp
    let φO : PParabolic.Analysis.smoothTestSubmodule O := ⟨φ,hφ,hc,hsupp⟩
    have hl := (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_source_restricted_residual_tendsto F R hident g data a aseq δs
      hδ hU hG O hO φO).2
    have hz (k : ℕ) := (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_physical_test_equality_on g data (aseq.fields k) (δs k)
      (R.solution g data (aseq.fields k) (δs k)) O hOopen hO M hM hconst φO).2
    have hzero : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
    have he : (fun k => ∫ y,
        -(R.solution g data (aseq.fields k) (δs k)).maps.P
          (R.solution g data (aseq.fields k) (δs k)).lim.u y *
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y +
        inner ℝ (PParabolic.Existence.Internal.shiftedFlux p (δs k).val (aseq.fields k).field y
          ((R.solution g data (aseq.fields k) (δs k)).maps.G
            (R.solution g data (aseq.fields k) (δs k)).lim.u y))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y) - data.q y * φ y ∂g.μ.restrict O) =
        (fun _ : ℕ => (0 : ℝ)) := funext hz
    have hl0 := Eq.mpr (congrArg (fun f : ℕ → ℝ => Tendsto f atTop (𝓝 (0 : ℝ))) he) hzero
    exact tendsto_nhds_unique hl hl0


/-- Assuming `hident` identifies the source limits of `F` and `R`, both
distributional equations hold for the source limit family `F`. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_source_equations (p : PParabolic.Exponent) (n : ℕ)
    (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (hident : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C26LimitIdentification p n F R) : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C29PhysicalEquations p n F := by
  intro g data a
  change Wiener.Resolutivity.Obstacle.c29EAt p F g data a
  let ap : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g a × PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g a :=
    Classical.choice (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_source_smooth_approximation_pair p g a a)
  have hs := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_source_single_regularizations F R hident g data a ap.1
  exact hs.elim (fun δs hb => Wiener.Resolutivity.Obstacle.c29E_pass F R hident g data a ap.1 δs hb.1 hb.2.1 hb.2.2)
end Wiener.Resolutivity.Obstacle
end
