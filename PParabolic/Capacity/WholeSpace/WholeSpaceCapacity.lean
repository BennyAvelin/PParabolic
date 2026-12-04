/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.WholeSpace.WholeSpaceHorizonCompatibility
public import PParabolic.Capacity.WholeSpace.WholeSpaceCapacityHeightUse
public import PParabolic.Capacity.IntrinsicCapacity
public import PParabolic.Capacity.Capacity.CompactReductionRieszRestriction
public import PParabolic.Capacity.CapacityCrossStart
public import PParabolic.Capacity.FiniteCapacityStabilization
public import PParabolic.Capacity.CompactCapacity
public import PParabolic.Capacity.WholeSpace.WholeSpaceMass
import PParabolic.Capacity.Infrastructure.Necessity.HorizonFamilyCapacity
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Wiener
open Wiener.LocalEnergy.Degenerate
open scoped ENNReal
namespace Wiener.Necessity

/-- The whole-space compact capacity is the Riesz mass of the uniquely defined
stabilized compact potential. -/
@[expose] noncomputable def _root_.PParabolic.wholeSpaceCapacity {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (K : Set (PParabolic.Space n × ℝ)) (a : ℝ)
    (hK : IsCompact K) (ha : 0 < a) : ℝ≥0∞ :=
  Classical.choose (PParabolic.Capacity.Internal.Necessity.existsUnique_wholeSpaceCompactMass hn p K a hK ha)

/-- Every source family realizes the same whole-space capacity by its own
Riesz measure; in particular that capacity is finite. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.wholeSpaceCompactCapacity_source {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (K : Set (PParabolic.Space n × ℝ)) (a : ℝ)
    (hK : IsCompact K) (ha : 0 < a) :
    (∃ F : PParabolic.Capacity.Necessity.WholeSpaceCompactHorizonFamily hn p K a hK ha,
      PParabolic.wholeSpaceCapacity hn p K a hK ha = F.rieszMeasure K) ∧
    (∀ F : PParabolic.Capacity.Necessity.WholeSpaceCompactHorizonFamily hn p K a hK ha,
      PParabolic.wholeSpaceCapacity hn p K a hK ha = F.rieszMeasure K) ∧
    PParabolic.wholeSpaceCapacity hn p K a hK ha < ⊤ := by
  have hmass : ∀ F : PParabolic.Capacity.Necessity.WholeSpaceCompactHorizonFamily hn p K a hK ha,
      PParabolic.wholeSpaceCapacity hn p K a hK ha = F.rieszMeasure K :=
    (Classical.choose_spec (PParabolic.Capacity.Internal.Necessity.existsUnique_wholeSpaceCompactMass hn p K a hK ha)).1
  obtain ⟨F⟩ := PParabolic.Capacity.Internal.Necessity.compact_wholeSpace_horizon_family_exists hn p K a hK ha
  exact ⟨⟨F,hmass F⟩,hmass,(hmass F).symm ▸ F.measure_finite_on_K⟩

/-- A radius determined by the source data works for every large ball and
every artificial top after the compact source; both ENNReal and real masses
agree with the general finite-cylinder compact capacity. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.wholeSpaceCompactCapacity_large_compactData {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (R a b t₁ t₂ : ℝ) (hR : 0 < R) (ha : 0 < a)
    (hbt₁ : b < t₁) (ht₁t₂ : t₁ ≤ t₂)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (hKbox : K ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂) :
    ∃ L₀ : ℝ, L₀ = PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (R+1) a b (t₂+1) + 3 ∧
      ∀ d : PParabolic.CapacityDatum n,
        d.compactSet = K → d.height = a → d.bottom = b →
        L₀ ≤ d.radius → t₂ < d.top →
        PParabolic.wholeSpaceCapacity hn p K a hK ha =
          PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p.val (Or.inr p.property) d ∧
        (PParabolic.wholeSpaceCapacity hn p K a hK ha).toReal =
          (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p.val (Or.inr p.property) d).toReal := by
  obtain ⟨F⟩ := PParabolic.Capacity.Internal.Necessity.compact_wholeSpace_horizon_family_exists hn p K a hK ha
  refine ⟨PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (R+1) a b (t₂+1) + 3,rfl,?_⟩
  intro d hdK hda hdb hdL hdt
  have h := PParabolic.Capacity.Internal.Necessity.wholeSpaceCompactHorizonFamily_eventual_mass hn p R a b t₁ t₂
    hR ha hbt₁ ht₁t₂ K hK hKbox F d hdK hda hdb hdL hdt
  rw [(PParabolic.Capacity.Internal.Necessity.wholeSpaceCompactCapacity_source hn p K a hK ha).2.1 F]
  simpa only [PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity] using h

/-- For every source radius and top, finite-cylinder data can be chosen with
the original compact set `K` and height `a`. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.nproof_whole_space_capacity_source {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (R a b t₁ t₂ : ℝ) (hR : 0 < R) (ha : 0 < a)
    (hbt₁ : b < t₁) (ht₁t₂ : t₁ ≤ t₂)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (hKbox : K ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂) :
    ∃ L₀ : ℝ, L₀ = PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (R+1) a b (t₂+1) + 3 ∧
      (∃ F : PParabolic.Capacity.Necessity.WholeSpaceCompactHorizonFamily hn p K a hK ha,
        PParabolic.wholeSpaceCapacity hn p K a hK ha = F.rieszMeasure K ∧
        F.rieszMeasure Kᶜ = 0) ∧
      ∀ (L c : ℝ), L₀ ≤ L → t₂ < c →
        ∃ d : PParabolic.CapacityDatum n,
          d.radius = L ∧ d.bottom = b ∧ d.top = c ∧ d.height = a ∧ d.compactSet = K ∧
          PParabolic.wholeSpaceCapacity hn p K a hK ha =
            PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p.val (Or.inr p.property) d ∧
          (PParabolic.wholeSpaceCapacity hn p K a hK ha).toReal =
            (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p.val (Or.inr p.property) d).toReal := by
  obtain ⟨L₀,hL₀,hlarge⟩ := PParabolic.Capacity.Internal.Necessity.wholeSpaceCompactCapacity_large_compactData hn p
    R a b t₁ t₂ hR ha hbt₁ ht₁t₂ K hK hKbox
  have hbT : b < t₂ + 1 := by linarith
  have hprop := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_lower p.val p.property (R+1) a b (t₂+1)
    ha.le hbT.le
  have hRL₀ : R < L₀ := by rw [hL₀]; linarith
  obtain ⟨F,hF⟩ := (PParabolic.Capacity.Internal.Necessity.wholeSpaceCompactCapacity_source hn p K a hK ha).1
  refine ⟨L₀,hL₀,⟨F,hF,F.measure_supported_on_K⟩,?_⟩
  intro L c hL hc
  have hRL : R < L := hRL₀.trans_le hL
  have hbc : b < c := (hbt₁.trans_le ht₁t₂).trans hc
  let d : PParabolic.CapacityDatum n :=
    ⟨L,b,c,a,K,hR.trans hRL,hbc,ha,hK,
      by
        intro z hz
        have hz' := hKbox hz
        exact ⟨hz'.1.trans hRL,hbt₁.trans_le hz'.2.1,hz'.2.2.trans_lt hc⟩⟩
  have h := hlarge d rfl rfl rfl hL hc
  exact ⟨d,rfl,rfl,rfl,rfl,rfl,h.1,h.2⟩

end Wiener.Necessity
end
