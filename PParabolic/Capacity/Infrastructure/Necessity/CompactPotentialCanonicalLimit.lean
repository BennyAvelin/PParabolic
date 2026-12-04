/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.CompactReduction
public import PParabolic.Capacity.CompactReductionWeak
public import PParabolic.Supersolutions.Capacity.CompactRieszMeasure
public import PParabolic.Equation.Weak.CarrierAdapters
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section

open Set MeasureTheory Wiener
open scoped Topology ENNReal

namespace Wiener.Necessity

/-- The compact-data source potential is bounded and weakly supersolving on
its continuation cylinder, with a unique Riesz measure supported on the
compact source. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.compactPotentialSource_weakRiesz {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) :
    PParabolic.IsSuperparabolic p (PParabolic.Capacity.continuation d)
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d)) ∧
    PParabolic.IsWeakSupersolution p (PParabolic.Capacity.continuation d)
      (fun z =>
        (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal) ∧
    (∀ z : PParabolic.Capacity.continuation d,
      0 ≤ (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z.val).toReal ∧
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z.val).toReal ≤ d.height) ∧
    (∀ z : PParabolic.Capacity.continuation d,
      0 ≤ PParabolic.Capacity.reducedContinuation p d z ∧
      PParabolic.Capacity.reducedContinuation p d z ≤ (d.height : EReal)) ∧
    ∃! μ : Measure (PParabolic.Capacity.continuation d),
      IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Capacity.continuation d)
          (fun z =>
            (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal) G ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation d),
          Integrable
            (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
              (fun z =>
                (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal)
              G φ.val)
            (volume.restrict (PParabolic.Capacity.continuation d)) ∧
          (∫ z in PParabolic.Capacity.continuation d,
            PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
              (fun z =>
                (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal)
              G φ.val z) =
            ∫ z : PParabolic.Capacity.continuation d, φ.val z.val ∂μ) := by
  classical
  let U : Set (PParabolic.Space n × ℝ) := PParabolic.Capacity.continuation d
  let realPotential : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  have hU : IsOpen U := by
    change IsOpen (PParabolic.euclideanBall d.radius ×ˢ Ioi d.bottom)
    exact (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi
  have hsource := PParabolic.Capacity.Internal.Legacy.Capacity.compact_reduction_weak hn p hp d
  have hsuper := hsource.1
  obtain ⟨u, huRep, huWeak, _hcanonical⟩ := hsource.2
  have hredBounds (z : U) :
      0 ≤ PParabolic.Capacity.reducedContinuation p d z ∧
      PParabolic.Capacity.reducedContinuation p d z ≤ (d.height : EReal) :=
    (PParabolic.Capacity.Internal.Legacy.Capacity.compact_reduction_bounds p d).2.2.2.1 z
  have hredCoe (z : U) :
      ((PParabolic.Capacity.reducedContinuation p d z).toReal : EReal) =
        PParabolic.Capacity.reducedContinuation p d z := by
    apply EReal.coe_toReal
    · exact ne_top_of_le_ne_top (EReal.coe_ne_top d.height) (hredBounds z).2
    · exact ne_of_gt ((EReal.bot_lt_coe 0).trans_le (hredBounds z).1)
  have hrealCast (z : U) :
      ((realPotential z.val : ℝ) : EReal) = PParabolic.Capacity.reducedContinuation p d z := by
    simpa only [realPotential, PParabolic.Capacity.reducedContinuation] using hredCoe z
  have huPotential (z : U) : (u z.val : EReal) = (realPotential z.val : EReal) := by
    calc
      (u z.val : EReal) = PParabolic.Capacity.reducedContinuation p d z := huRep z
      _ = (realPotential z.val : EReal) := (hrealCast z).symm
  have huReal (z : U) : u z.val = realPotential z.val := by
    apply le_antisymm
    · apply EReal.coe_le_coe_iff.mp
      rw [huPotential z]
    · apply EReal.coe_le_coe_iff.mp
      rw [← huPotential z]
  have huAE : u =ᵐ[volume.restrict U] realPotential := by
    filter_upwards [ae_restrict_mem hU.measurableSet] with z hz
    exact huReal ⟨z, hz⟩
  have hrealWeak : PParabolic.IsWeakSupersolution p U realPotential :=
    PParabolic.IsWeakSupersolution.congr_ae_open
      p U hU u realPotential huWeak huAE
  have hrealBounds (z : U) :
      0 ≤ realPotential z.val ∧ realPotential z.val ≤ d.height := by
    have hb := hredBounds z
    constructor
    · apply EReal.coe_le_coe_iff.mp
      rw [hrealCast z]
      exact hb.1
    · apply EReal.coe_le_coe_iff.mp
      rw [hrealCast z]
      exact hb.2
  have hmeasure := PParabolic.existsUnique_rieszMeasure
    p U hU realPotential hrealWeak
  exact ⟨hsuper, hrealWeak, hrealBounds, hredBounds, hmeasure⟩

end Wiener.Necessity
