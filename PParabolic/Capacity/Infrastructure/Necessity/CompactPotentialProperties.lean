/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialClosure
public import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialOffSet
public import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialZeroTrace
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal

/-- The canonical compact-data balayage is bounded and weakly supersolving on
its continuation cylinder, with a Riesz measure supported on the compact
source. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.compactPotential_properties {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) :
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    PParabolic.IsWeakSupersolution p (PParabolic.Capacity.continuation d) P ∧
    (∀ z ∈ PParabolic.Capacity.continuation d, 0 ≤ P z ∧ P z ≤ d.height) ∧
    (∃ μ : Measure (PParabolic.Capacity.continuation d),
      IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Capacity.continuation d) P G ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation d),
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val)
            (volume.restrict (PParabolic.Capacity.continuation d)) ∧
          (∫ z in PParabolic.Capacity.continuation d, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val z) =
            ∫ z : PParabolic.Capacity.continuation d, φ.val z.val ∂μ) ∧
      μ.support ⊆ {z : PParabolic.Capacity.continuation d | z.val ∈ d.compactSet}) ∧
    (∀ T : ℝ, d.bottom < T →
      ∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall (n := n) d.radius),
        MemLp w p.q (volume.restrict (Ioo d.bottom T)) ∧
        ∀ᵐ t ∂volume.restrict (Ioo d.bottom T),
          ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall d.radius)]
            fun x => P (x,t)) ∧
    (∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ PParabolic.euclideanBall d.radius,
      ∀ t ∈ Ioo d.bottom (d.bottom+ε), P (x,t) = 0) ∧
    PParabolic.IsPParabolic p (PParabolic.Capacity.continuation d \ d.compactSet) P ∧
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ PParabolic.euclideanBall d.radius, d.radius-δ < PParabolic.spatialLength x →
        ∀ t : ℝ, d.bottom < t → |P (x,t)| < ε) := by
  dsimp only
  obtain ⟨μ,hμloc,hμreg,_H,_hRaw,hbounds,_heq,hrepr,hsupport,_hseq⟩ :=
    PParabolic.Capacity.Internal.Necessity.compactPotential_limit_riesz_measure_supported hn p hp d
  obtain ⟨hstrip,hboundary⟩ := PParabolic.Capacity.Internal.Necessity.compactPotential_initial_and_lateral_boundary hn p hp d
  refine ⟨(PParabolic.Capacity.Internal.Necessity.compactPotentialSource_weakRiesz hn p hp d).2.1,hbounds,
    ⟨μ,hμloc,hμreg,hrepr,hsupport⟩,PParabolic.Capacity.Internal.Necessity.compactPotential_zero_lateral_sobolev_trace hn p hp d,
    ?_,PParabolic.Capacity.Internal.Necessity.compactPotential_continuous_homogeneous_off_set hn p hp d,hboundary⟩
  obtain ⟨ε,hε,hzero⟩ := hstrip
  refine ⟨ε,hε,?_⟩
  intro x hx t ht
  rw [hzero x hx t ht]
  rfl

end Wiener.Necessity
