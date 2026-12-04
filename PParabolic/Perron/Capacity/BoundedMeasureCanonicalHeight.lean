/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Supersolutions.Capacity.CompactRieszMeasure
import PParabolic.Perron.Capacity.BoundedCanonicalBridge
import PParabolic.Equation.Weak.CarrierAdapters
import PParabolic.Supersolutions.LocalEnergy.Weak.CanonicalSource
import PParabolic.Regularity.Singular.Lower.CanonicalBounds
public import PParabolic.Obstacle.Reduction.BoundedReduction
public import PParabolic.Supersolutions.RieszMeasure.CarrierApplication
public import PParabolic.Analysis.Series.AdmissibleIncrementChoice
public import PParabolic.Equation.Weak.TraceFilter
public import Mathlib.MeasureTheory.Measure.Support
namespace Wiener
end Wiener
namespace Wiener.Capacity
end Wiener.Capacity

public section
noncomputable section

open Set MeasureTheory Wiener

namespace Wiener.Necessity

/-- Assuming local Sobolev data `hlocal`, gradient `hG`, measure equation
`hsource`, and bounds `hbound`, the solution is a weak supersolution bounded by
`A`, its regular measure source is unique, and its canonical lower
regularization is superparabolic. -/
private theorem bounded_measure_source_canonical_representative_height {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b A : ℝ) (_hR : 0 < R) (hA : 0 ≤ A) (u : PParabolic.Space n × ℝ → ℝ)
    (ν : Measure (PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b))
    (hνloc : IsLocallyFiniteMeasure ν) (hνreg : Measure.Regular ν)
    (hlocal : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p
      (PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b) u)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
      (PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b) u G)
    (hsource : ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b),
      (∫ z in PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b,
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ z) =
          ∫ z : PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b, φ.val z.val ∂ν)
    (hbound : ∀ᵐ z ∂volume.restrict (PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b),
      0 ≤ u z ∧ u z ≤ A) :
    PParabolic.IsWeakSupersolution p
      (PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b) u ∧
    (∀ᵐ z ∂volume.restrict (PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b),
      |u z| ≤ A) ∧
    (∀ ρ : Measure (PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b),
      IsLocallyFiniteMeasure ρ → Measure.Regular ρ →
      (∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
          (PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b) u H ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b),
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ)
            (volume.restrict (PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b)) ∧
          (∫ z in PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b,
            PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ z) =
              ∫ z : PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b, φ.val z.val ∂ρ) →
      ρ = ν) ∧
    ∃ v : PParabolic.Space n × ℝ → EReal,
      (∀ z : PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b,
        v z.val = PParabolic.essLiminf
          (PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b) u z) ∧
      PParabolic.IsSuperparabolic p (PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b) v := by
  let Ω := PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b
  have hΩ : IsOpen Ω := by
    change IsOpen (PParabolic.euclideanBall (n := n) R ×ˢ Ioi b)
    exact (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi
  have hweak : PParabolic.IsWeakSupersolution p Ω u := by
    refine ⟨hlocal, G, hG, ?_⟩
    intro φ hφ
    rw [hsource φ]
    exact integral_nonneg (fun z => hφ z.val)
  have hbounded : ∀ᵐ z ∂volume.restrict Ω, |u z| ≤ A := by
    filter_upwards [hbound] with z hz
    exact abs_le.mpr ⟨by linarith [hA, hz.1], hz.2⟩
  obtain ⟨_H, _hHm, _hHE, _hHi, hgrad⟩ :=
    PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p hΩ u hlocal
  have hsource' (φ : PParabolic.Analysis.smoothTestSubmodule Ω) :
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ) (volume.restrict Ω) ∧
      (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ z) =
        ∫ z : Ω, φ.val z.val ∂ν := by
    refine ⟨?_, hsource φ⟩
    exact ((hgrad G hG.1 hG.2).2 φ.val φ.property.1 φ.property.2.1 φ.property.2.2).1
  obtain ⟨μ, _hμ, huniq⟩ := PParabolic.existsUnique_rieszMeasure p Ω hΩ u hweak
  have hνeq : ν = μ := huniq ν ⟨hνloc, hνreg, G, hG, hsource'⟩
  have huniqueness : ∀ ρ : Measure Ω, IsLocallyFiniteMeasure ρ → Measure.Regular ρ →
      (∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω u H ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ) (volume.restrict Ω) ∧
          (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ z) =
            ∫ z : Ω, φ.val z.val ∂ρ) → ρ = ν := by
    intro ρ hρloc hρreg hρ
    exact (huniq ρ ⟨hρloc, hρreg, hρ⟩).trans hνeq.symm
  obtain ⟨v, hrep, hsuper⟩ :=
    (PParabolic.Perron.Internal.Comparison.bounded_canonical_bridge_source hn p hp Ω hΩ).2.1 u hweak ⟨A, hbounded⟩
  exact ⟨hweak, hbounded, huniqueness, v, hrep, hsuper⟩

end Wiener.Necessity

namespace Wiener.Capacity

open Set MeasureTheory Filter Wiener LocalEnergy.Weak Wiener.Comparison
open scoped Topology ENNReal ContDiff

theorem _root_.PParabolic.Perron.Internal.Capacity.bounded_measure_source_real_canonical_height {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b A : ℝ) (hR : 0 < R) (hA : 0 ≤ A) (u : PParabolic.Space n × ℝ → ℝ)
    (ν : Measure (PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b))
    (hνloc : IsLocallyFiniteMeasure ν) (hνreg : Measure.Regular ν)
    (hlocal : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p
      (PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b) u)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b) u G)
    (hsource : ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b),
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val)
        (volume.restrict (PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b)) ∧
      Integrable (fun z : PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b => φ.val z.val) ν ∧
      (∫ z in PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z) =
        ∫ z : PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b, φ.val z.val ∂ν)
    (hbound : ∀ᵐ z ∂volume.restrict (PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b),
      0 ≤ u z ∧ u z ≤ A) :
    let Ω := PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b
    ∃ v : PParabolic.Space n × ℝ → ℝ,
      u =ᵐ[volume.restrict Ω] v ∧
      (∀ z ∈ Ω, 0 ≤ v z ∧ v z ≤ A) ∧
      PParabolic.IsWeakSupersolution p Ω v ∧
      (∀ z : Ω, PParabolic.essLiminf Ω v z = (v z.val : EReal)) ∧
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω v G ∧
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ.val) (volume.restrict Ω) ∧
        Integrable (fun z : Ω => φ.val z.val) ν ∧
        (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ.val z) = ∫ z : Ω, φ.val z.val ∂ν := by
  classical
  dsimp only
  let Ω := PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b
  have hΩ : IsOpen Ω := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi
  obtain ⟨hweak, _habs, _huniq, w, hrep, _hsuper⟩ :=
    Wiener.Necessity.bounded_measure_source_canonical_representative_height hn p hp R b A hR hA u ν
      hνloc hνreg hlocal G hG (fun φ => (hsource φ).2.2) hbound
  have hlower : ∀ z ∈ Ω, ∃ V : Set (PParabolic.Space n × ℝ), V ∈ 𝓝 z ∧
      ∃ m : ℝ, ∀ᵐ y ∂(volume.restrict Ω).restrict V, m ≤ u y := by
    intro z hz
    refine ⟨Ω, hΩ.mem_nhds hz, 0, ?_⟩
    exact ae_restrict_of_ae (hbound.mono fun _ hy => hy.1)
  have hRepAE := (PParabolic.Supersolutions.Internal.LocalEnergy.Weak.canonical_representative_source hn p Ω hΩ u hweak hlower).2.2
  have hwBounds (z : Ω) : (0 : EReal) ≤ w z.val ∧ w z.val ≤ (A : EReal) := by
    rw [hrep z]
    exact ⟨PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.le_canonicalLower_of_ae Ω u z 0
      (hbound.mono fun _ hy => hy.1),
      PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.canonicalLower_le_of_ae Ω hΩ u z A
        (hbound.mono fun _ hy => hy.2)⟩
  let v : PParabolic.Space n × ℝ → ℝ := fun z => (w z).toReal
  have hcast (z : Ω) : (v z.val : EReal) = w z.val := by
    exact EReal.coe_toReal
      (ne_top_of_le_ne_top (EReal.coe_ne_top A) (hwBounds z).2)
      (ne_of_gt ((EReal.bot_lt_coe 0).trans_le (hwBounds z).1))
  have huv : u =ᵐ[volume.restrict Ω] v := by
    filter_upwards [hRepAE, ae_restrict_mem hΩ.measurableSet] with z hz hzΩ
    apply EReal.coe_injective
    calc
      (u z : EReal) = PParabolic.essLiminf Ω u ⟨z,hzΩ⟩ := (hz hzΩ).symm
      _ = w z := (hrep ⟨z,hzΩ⟩).symm
      _ = (v z : EReal) := (hcast ⟨z,hzΩ⟩).symm
  have hvbound : ∀ z ∈ Ω, 0 ≤ v z ∧ v z ≤ A := by
    intro z hz
    have h := hwBounds ⟨z,hz⟩
    rw [← hcast ⟨z,hz⟩] at h
    exact ⟨EReal.coe_le_coe_iff.mp h.1, EReal.coe_le_coe_iff.mp h.2⟩
  have hvweak : PParabolic.IsWeakSupersolution p Ω v :=
    PParabolic.IsWeakSupersolution.congr_ae_open p Ω hΩ u v hweak huv
  have hvcanon (z : Ω) : PParabolic.essLiminf Ω v z = (v z.val : EReal) := by
    calc
      PParabolic.essLiminf Ω v z =
          PParabolic.essLiminf Ω u z :=
        (PParabolic.Analysis.LocalEnergy.Singular.Lower.essLiminf_congr_ae Ω huv z).symm
      _ = w z.val := (hrep z).symm
      _ = (v z.val : EReal) := (hcast z).symm
  have hGv : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω v G := by
    refine ⟨hG.1, ?_⟩
    intro D hD a c hac hcompact hsub
    have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c ≤ volume.restrict Ω := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
      exact Measure.restrict_mono (subset_closure.trans hsub) le_rfl
    exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := (hG.2 D hD a c hac hcompact hsub))
      (huv.filter_mono (ae_mono hmeasure)) EventuallyEq.rfl)
  refine ⟨v, huv, hvbound, hvweak, hvcanon, hGv, ?_⟩
  intro φ
  have heq : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val =ᵐ[volume.restrict Ω] PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ.val := by
    filter_upwards [huv] with z hz
    simp [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, hz]
  refine ⟨(hsource φ).1.congr heq, (hsource φ).2.1, ?_⟩
  calc
    (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ.val z) =
        ∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z := (integral_congr_ae heq).symm
    _ = ∫ z : Ω, φ.val z.val ∂ν := (hsource φ).2.2

end Wiener.Capacity
