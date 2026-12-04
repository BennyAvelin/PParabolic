/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Infrastructure.Necessity.HorizonFamilyMass
public import PParabolic.Capacity.FiniteCapacityStabilization
import PParabolic.Capacity.CapacityCrossStart
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set MeasureTheory Wiener
open Wiener.LocalEnergy.Degenerate
open scoped ENNReal

private theorem compactData_eq_of_fields {n : ℕ} (d e : PParabolic.CapacityDatum n)
    (hr : d.radius = e.radius) (hb : d.bottom = e.bottom)
    (ht : d.top = e.top) (ha : d.height = e.height)
    (hk : d.compactSet = e.compactSet) : d = e := by
  cases d
  cases e
  simp_all

/-- Every compatible family has the source mass of each sufficiently large
finite ball, uniformly over the artificial top. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.wholeSpaceCompactHorizonFamily_eventual_mass {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (R a b t₁ t₂ : ℝ) (hR : 0 < R) (ha : 0 < a)
    (hbt₁ : b < t₁) (ht₁t₂ : t₁ ≤ t₂)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (hKbox : K ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂)
    (F : PParabolic.Capacity.Necessity.WholeSpaceCompactHorizonFamily hn p K a hK ha) :
    let L₀ := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (R+1) a b (t₂+1) + 3
    ∀ d : PParabolic.CapacityDatum n,
      d.compactSet = K → d.height = a → d.bottom = b → L₀ ≤ d.radius → t₂ < d.top →
      F.rieszMeasure K =
        (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p.val
          (Or.inr p.property) d) (Subtype.val ⁻¹' d.compactSet) ∧
      (F.rieszMeasure K).toReal =
        ((PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p.val
          (Or.inr p.property) d) (Subtype.val ⁻¹' d.compactSet)).toReal := by
  classical
  dsimp only
  let T := t₂ + 1
  have hKT : ∀ z ∈ K, z.2 < T := by
    intro z hz
    have h := hKbox hz
    dsimp [T]
    linarith [h.2.2]
  obtain ⟨RF,hRF⟩ := F.finite_horizon_stabilization T hKT
  let L₀ := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (R+1) a b T + 3
  have hbT : b < T := by dsimp [T]; linarith
  have hprop := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_lower p.val p.property (R+1) a b T ha.le hbT.le
  have hR0 : R < L₀ := by dsimp [L₀] at *; linarith
  intro d hdK hda hdb hdL hdt
  let L := max (max L₀ RF) d.radius + 1
  let c := max (max (T+1) (F.sourceStart+1)) (b+1) + 1
  have hL₀ : L₀ ≤ L := by dsimp [L]; linarith [le_max_left L₀ RF,le_max_left (max L₀ RF) d.radius]
  have hLRF : RF ≤ L := by dsimp [L]; linarith [le_max_right L₀ RF,le_max_left (max L₀ RF) d.radius]
  have hdL' : d.radius ≤ L := by dsimp [L]; linarith [le_max_right (max L₀ RF) d.radius]
  have hLpos : 0 < L := hR.trans_le (hR0.le.trans hL₀)
  have hTc : T < c := by dsimp [c]; linarith [le_max_left (T+1) (F.sourceStart+1),le_max_left (max (T+1) (F.sourceStart+1)) (b+1)]
  have hFc : F.sourceStart < c := by dsimp [c]; linarith [le_max_right (T+1) (F.sourceStart+1),le_max_left (max (T+1) (F.sourceStart+1)) (b+1)]
  have hbc : b < c := hbT.trans hTc
  have hKL (z : PParabolic.Space n × ℝ) (hz : z ∈ K) : z.1 ∈ PParabolic.euclideanBall L := by
    have hx := (hKbox hz).1
    change PParabolic.spatialLength z.1 < R at hx
    change PParabolic.spatialLength z.1 < L
    exact hx.trans_le (hR0.le.trans hL₀)
  let dL : PParabolic.CapacityDatum n :=
    ⟨L,b,c,a,K,hLpos,hbc,ha,hK,
      by intro z hz; exact ⟨hKL z hz,hbt₁.trans_le (hKbox hz).2.1,(hKT z hz).trans hTc⟩⟩
  let dF : PParabolic.CapacityDatum n :=
    ⟨L,F.sourceStart,c,a,K,hLpos,hFc,ha,hK,
      by intro z hz; exact ⟨hKL z hz,F.sourceStart_before_K z hz,(hKT z hz).trans hTc⟩⟩
  have hmap := (hRF dF rfl rfl rfl hLRF hTc).2
  have hFmass : F.rieszMeasure K =
      (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p.val
        (Or.inr p.property) dF) (Subtype.val ⁻¹' K) := by
    rw [← hmap, Measure.map_apply measurable_subtype_coe hK.isClosed.measurableSet]
  have hstart : (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p.val
        (Or.inr p.property) dF) (Subtype.val ⁻¹' K) =
      (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p.val
        (Or.inr p.property) dL) (Subtype.val ⁻¹' K) := by
    by_cases hFb : F.sourceStart ≤ b
    · let d₀ : PParabolic.CapacityDatum n := { dL with
        bottom := F.sourceStart
        bottom_lt_top := hFb.trans_lt dL.bottom_lt_top
        subset := by intro z hz; have h := dL.subset hz; exact ⟨h.1,hFb.trans_lt h.2.1,h.2.2⟩ }
      have he : d₀ = dF := by apply Wiener.Necessity.compactData_eq_of_fields <;> rfl
      have h := PParabolic.Capacity.Internal.Capacity.compact_capacity_cross_start hn p.val (Or.inr p.property) dL F.sourceStart hFb
      change (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p.val
          (Or.inr p.property) d₀) (Subtype.val ⁻¹' K) = _ at h
      rwa [he] at h
    · have hbF : b ≤ F.sourceStart := le_of_not_ge hFb
      let d₀ : PParabolic.CapacityDatum n := { dF with
        bottom := b
        bottom_lt_top := hbF.trans_lt dF.bottom_lt_top
        subset := by intro z hz; have h := dF.subset hz; exact ⟨h.1,hbF.trans_lt h.2.1,h.2.2⟩ }
      have he : d₀ = dL := by apply Wiener.Necessity.compactData_eq_of_fields <;> rfl
      have h := PParabolic.Capacity.Internal.Capacity.compact_capacity_cross_start hn p.val (Or.inr p.property) dF b hbF
      change (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p.val
          (Or.inr p.property) d₀) (Subtype.val ⁻¹' K) = _ at h
      rw [he] at h
      exact h.symm
  have hstable := PParabolic.Capacity.Internal.Capacity.compact_capacity_eventually_stable_in_balls hn p R a b t₁ t₂
    hR ha hbt₁ ht₁t₂ K hK hKbox d dL hdK rfl hda rfl hdb rfl hdL hdL' hdt (by dsimp [T] at hTc; linarith)
  have h : F.rieszMeasure K =
      (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p.val
        (Or.inr p.property) d) (Subtype.val ⁻¹' d.compactSet) := by
    calc
      _ = (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p.val
          (Or.inr p.property) dF) (Subtype.val ⁻¹' K) := hFmass
      _ = (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p.val
          (Or.inr p.property) dL) (Subtype.val ⁻¹' K) := hstart
      _ = _ := hstable.symm
  exact ⟨h,congrArg ENNReal.toReal h⟩

end Wiener.Necessity
