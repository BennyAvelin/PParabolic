/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialCubeContinuity
public import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialTimeSection
import PParabolic.Capacity.Infrastructure.Necessity.ForwardExponentialContinuity
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal
namespace Wiener.Necessity

/-- For the actual two height potentials of a finite cube union, the literal
forward average of their difference is jointly continuous, as are both signed
continuous-time truncations. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.compactPotential_height_forward_average_continuous
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (lambda τ : ℝ)
    (hlambda : 0 < lambda ∧ lambda ≤ 1) (hτ : 0 < τ)
    (N : ℕ) (x0 : Fin N → PParabolic.Space n) (r s T : Fin N → ℝ)
    (hr : ∀ j, 0 < r j) (hst : ∀ j, s j < T j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j)))
    (θ : ℝ → ℝ) (hθ : Continuous θ) :
    let dOne : PParabolic.CapacityDatum n :=
      { radius := d.radius, bottom := d.bottom, top := d.top, height := 1,
        compactSet := d.compactSet, radius_pos := d.radius_pos,
        bottom_lt_top := d.bottom_lt_top, height_pos := by norm_num,
        isCompact := d.isCompact, subset := d.subset }
    let dLambda : PParabolic.CapacityDatum n :=
      { radius := d.radius, bottom := d.bottom, top := d.top, height := lambda,
        compactSet := d.compactSet, radius_pos := d.radius_pos,
        bottom_lt_top := d.bottom_lt_top, height_pos := hlambda.1,
        isCompact := d.isCompact, subset := d.subset }
    let POne : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal
    let PLambda : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
    let q : PParabolic.Space n × ℝ → ℝ := fun z => lambda * POne z - PLambda z
    let avg : PParabolic.Space n × ℝ → ℝ := fun z =>
      τ⁻¹ * ∫ u in Ioi z.2, q (z.1,u) * Real.exp ((z.2-u)/τ)
    ContinuousOn avg (PParabolic.Capacity.continuation d) ∧
    ContinuousOn (fun z => θ z.2 * avg z) (PParabolic.Capacity.continuation d) ∧
    ContinuousOn (fun z => (-lambda) * (θ z.2 * avg z)) (PParabolic.Capacity.continuation d) := by
  dsimp only
  let dOne : PParabolic.CapacityDatum n :=
    { radius := d.radius, bottom := d.bottom, top := d.top, height := 1,
      compactSet := d.compactSet, radius_pos := d.radius_pos,
      bottom_lt_top := d.bottom_lt_top, height_pos := by norm_num,
      isCompact := d.isCompact, subset := d.subset }
  let dLambda : PParabolic.CapacityDatum n :=
    { radius := d.radius, bottom := d.bottom, top := d.top, height := lambda,
      compactSet := d.compactSet, radius_pos := d.radius_pos,
      bottom_lt_top := d.bottom_lt_top, height_pos := hlambda.1,
      isCompact := d.isCompact, subset := d.subset }
  let POne : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal
  let PLambda : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
  let q : PParabolic.Space n × ℝ → ℝ := fun z => lambda * POne z - PLambda z
  have hsec := PParabolic.Capacity.Internal.Necessity.compactPotential_height_difference_time_sections hn p hp d lambda hlambda
  dsimp only at hsec
  have h1 := PParabolic.Capacity.Internal.Necessity.compactPotential_finite_cubes_ae_spatial_continuity hn p hp dOne N x0 r s T hr hst
    (by simpa only [dOne] using hK)
  have hL := PParabolic.Capacity.Internal.Necessity.compactPotential_finite_cubes_ae_spatial_continuity hn p hp dLambda N x0 r s T hr hst
    (by simpa only [dLambda] using hK)
  have hslice : ∀ᵐ t ∂volume.restrict (Ioi d.bottom),
      ContinuousOn (fun x => q (x,t)) (PParabolic.euclideanBall d.radius) := by
    filter_upwards [h1,hL] with t ht1 htL
    exact (ht1.const_mul lambda).sub htL
  have hcont := PParabolic.Capacity.Internal.Necessity.continuousOn_forward_exponential_of_ae_spatial_slices
    (PParabolic.euclideanBall d.radius) d.bottom τ lambda hτ hlambda.1.le (fun x t => q (x,t))
    (fun x hx => (hsec x hx).1)
    (fun x hx => (ae_restrict_mem measurableSet_Ioi).mono fun t ht => (hsec x hx).2 t ht) hslice
  have hcut := (hθ.comp continuous_snd).continuousOn.mul hcont
  exact ⟨hcont,hcut,hcut.const_mul (-lambda)⟩
end Wiener.Necessity
end
