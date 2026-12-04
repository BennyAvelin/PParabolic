/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialClosure
import PParabolic.Regularity.Continuity.HomogeneousRegularity.Regularity
import PParabolic.Supersolutions.LocalRestriction
import PParabolic.Obstacle.Penalty.ContinuousObstacleSource
import PParabolic.Elliptic.EllipticBoundaryDecay.SingularClock
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal

/-- The canonical compact potential itself is continuous and solves the
homogeneous equation on the complement of the source compact set. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.compactPotential_continuous_homogeneous_off_set {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) :
    PParabolic.IsPParabolic p (PParabolic.Capacity.continuation d \ d.compactSet)
      (fun z => (PParabolic.balayage p d.radius d.bottom
        (PParabolic.Capacity.obstacle d) z).toReal) := by
  classical
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Capacity.continuation d
  let V : Set (PParabolic.Space n × ℝ) := Ω \ d.compactSet
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  have hΩ : IsOpen Ω := by
    change IsOpen (PParabolic.euclideanBall d.radius ×ˢ Ioi d.bottom)
    exact (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi
  have hV : IsOpen V := hΩ.inter d.isCompact.isClosed.isOpen_compl
  have hVΩ : V ⊆ Ω := Set.sdiff_subset
  obtain ⟨μ, hμloc, hμreg, G, hRaw, hbounds, hequation, hμrepr, hsupport, hseq⟩ :=
    PParabolic.Capacity.Internal.Necessity.compactPotential_limit_riesz_measure_supported hn p hp d
  have hlocalΩ : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p Ω P :=
    hRaw.1.hasLocalBochnerSobolev
  have hgradientΩ : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω P G :=
    hRaw.1.hasCoherentSpatialGradient
  have hlocalV : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p V P := by
    refine ⟨hlocalΩ.1.mono_measure (Measure.restrict_mono hVΩ le_rfl), ?_⟩
    intro D hD b T hbT hc hs
    exact hlocalΩ.2 D hD b T hbT hc (hs.trans hVΩ)
  have hgradientV : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p V P G := by
    refine ⟨hgradientΩ.1.mono_measure (Measure.restrict_mono hVΩ le_rfl), ?_⟩
    intro D hD b T hbT hc hs
    exact hgradientΩ.2 D hD b T hbT hc (hs.trans hVΩ)
  have hweakV : PParabolic.IsWeakSolution p V P := by
    refine ⟨hlocalV, G, hgradientV, ?_⟩
    intro φ
    let φΩ : PParabolic.Analysis.smoothTestSubmodule Ω :=
      ⟨φ.val, φ.property.1, φ.property.2.1, φ.property.2.2.trans hVΩ⟩
    have hφ : tsupport φΩ.val ⊆ Ω \ tsupport (PParabolic.Capacity.obstacle d) := by
      simpa only [PParabolic.Capacity.Internal.Capacity.tsupport_obstacle_eq_compactSet] using φ.property.2.2
    have hzero := hequation φΩ hφ
    have hzeroV (z : PParabolic.Space n × ℝ) (hz : z ∉ V) :
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val z = 0 :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p P G φ.val
        (fun hm => hz (φ.property.2.2 hm))
    have hzeroΩ (z : PParabolic.Space n × ℝ) (hz : z ∉ Ω) :
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val z = 0 :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p P G φ.val
        (fun hm => hz (hVΩ (φ.property.2.2 hm)))
    calc
      (∫ z in V, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val z) =
          ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val z :=
        setIntegral_eq_integral_of_forall_compl_eq_zero hzeroV
      _ = ∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val z :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero hzeroΩ).symm
      _ = 0 := hzero
  have hbound : ∀ᵐ z ∂volume.restrict V, |P z| ≤ d.height := by
    filter_upwards [ae_restrict_mem hV.measurableSet] with z hz
    have hz' := hbounds z (hVΩ hz)
    exact abs_le.mpr ⟨by linarith [hz'.1], hz'.2⟩
  obtain ⟨v, hvAE, hvpar⟩ :=
    (PParabolic.Regularity.Internal.Legacy.LocalEnergy.Weak.bounded_homogeneous_regularity hn p hp).1 V hV P hweakV
      d.height d.height_pos.le hbound
  obtain ⟨_hsuper, u, huRep, _huWeak, huCanonical⟩ :=
    PParabolic.Capacity.Internal.Legacy.Capacity.compact_reduction_weak hn p hp d
  have huP (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) : u z = P z := by
    have he := congrArg EReal.toReal (huRep ⟨z,hz⟩)
    simpa only [EReal.toReal_coe, PParabolic.Capacity.reducedContinuation, P, Ω] using he
  have huvae : u =ᵐ[volume.restrict V] v := by
    filter_upwards [ae_restrict_mem hV.measurableSet, hvAE] with z hz hvz
    exact (huP z (hVΩ hz)).trans hvz.symm
  have hpoint (z : PParabolic.Space n × ℝ) (hz : z ∈ V) : P z = v z := by
    have hcanonical : PParabolic.essLiminf Ω u ⟨z,hVΩ hz⟩ =
        (P z : EReal) := by
      have h := huCanonical ⟨z,hVΩ hz⟩
      rw [← huRep ⟨z,hVΩ hz⟩, huP z (hVΩ hz)] at h
      exact h
    have hlocal : PParabolic.essLiminf V u ⟨z,hz⟩ =
        PParabolic.essLiminf Ω u ⟨z,hVΩ hz⟩ :=
      (PParabolic.Supersolutions.Comparison.essLiminf_restrict_open Ω V hV hVΩ u z hz (hVΩ hz)).1
    have hcont : ContinuousAt v z := (hvpar.1.continuousAt (hV.mem_nhds hz))
    have hcast : (P z : EReal) = (v z : EReal) := by
      calc
        (P z : EReal) = PParabolic.essLiminf Ω u ⟨z,hVΩ hz⟩ := hcanonical.symm
        _ = PParabolic.essLiminf V u ⟨z,hz⟩ := hlocal.symm
        _ = PParabolic.essLiminf V v ⟨z,hz⟩ :=
          PParabolic.Analysis.LocalEnergy.Singular.Lower.essLiminf_congr_ae V huvae ⟨z,hz⟩
        _ = (v z : EReal) :=
          PParabolic.Analysis.LocalEnergy.Singular.Lower.essLiminf_eq_of_continuousAt V hV v ⟨z,hz⟩ hcont
    exact EReal.coe_injective hcast
  have hcontinuous : ContinuousOn P V := hvpar.1.congr (fun z hz => hpoint z hz)
  exact ⟨hcontinuous, hweakV⟩

end Wiener.Necessity
