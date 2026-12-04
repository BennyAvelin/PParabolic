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
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set MeasureTheory Wiener
open scoped ENNReal

/-- A family for a compact source records compatible whole-space potentials
and a global Riesz measure. Each horizon agrees on the full spatial slice with
a sufficiently large finite-ball problem, extended by zero outside that ball.
The measure is supported on the compact source. -/
structure _root_.PParabolic.Capacity.Necessity.WholeSpaceCompactHorizonFamily {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (K : Set (PParabolic.Space n × ℝ)) (a : ℝ)
    (hK : IsCompact K) (ha : 0 < a) where
  sourceStart : ℝ
  sourceStart_before_K : ∀ z ∈ K, sourceStart < z.2
  potential : ℝ → PParabolic.Space n × ℝ → ℝ
  rieszMeasure : Measure (PParabolic.Space n × ℝ)
  potential_bounds : ∀ T z, 0 ≤ potential T z ∧ potential T z ≤ a
  zero_prehistory : ∀ T z, z.2 ≤ sourceStart → potential T z = 0
  horizon_compatibility : ∀ T₁ T₂, T₁ ≤ T₂ → ∀ z, z.2 ≤ T₁ →
    potential T₁ z = potential T₂ z
  measure_locally_finite : IsLocallyFiniteMeasure rieszMeasure
  measure_regular : Measure.Regular rieszMeasure
  measure_supported_on_K : rieszMeasure Kᶜ = 0
  measure_finite_on_K : rieszMeasure K < ⊤
  global_weak_riesz_identity : ∀ T,
    ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p.val Set.univ
        (potential T) G ∧
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule Set.univ,
        tsupport φ.val ⊆ Set.univ ×ˢ Set.Iio T →
        Integrable
          (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p.val (potential T) G φ.val)
          (volume.restrict Set.univ) ∧
        (∫ z in Set.univ,
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p.val (potential T) G φ.val z) =
          ∫ z, φ.val z ∂rieszMeasure
  finite_horizon_stabilization : ∀ T,
    (∀ z ∈ K, z.2 < T) →
    ∃ R₀ : ℝ,
      ∀ d : PParabolic.CapacityDatum n,
        d.compactSet = K → d.height = a → d.bottom = sourceStart →
        R₀ ≤ d.radius → T < d.top →
        (∀ z, z.2 ≤ T →
          (z.2 ≤ sourceStart ∨ z.1 ∉ PParabolic.euclideanBall d.radius →
            potential T z = 0) ∧
          (sourceStart < z.2 → z.1 ∈ PParabolic.euclideanBall d.radius →
            potential T z =
              (PParabolic.balayage p.val d.radius d.bottom
                (PParabolic.Capacity.obstacle d) z).toReal)) ∧
        Measure.map (Subtype.val : PParabolic.Capacity.cylinder d → PParabolic.Space n × ℝ)
          (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p.val
            (Or.inr p.property) d) = rieszMeasure


private theorem compactData_eq_of_fields {n : ℕ} (d e : PParabolic.CapacityDatum n)
    (hr : d.radius = e.radius) (hb : d.bottom = e.bottom)
    (ht : d.top = e.top) (ha : d.height = e.height)
    (hk : d.compactSet = e.compactSet) : d = e := by
  cases d
  cases e
  simp_all

/-- Any two horizon families for the same compact source have the same
Riesz mass, even when their source start times differ. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.wholeSpaceCompactHorizonFamily_mass_unique {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (K : Set (PParabolic.Space n × ℝ)) (a : ℝ)
    (hK : IsCompact K) (ha : 0 < a)
    (F G : PParabolic.Capacity.Necessity.WholeSpaceCompactHorizonFamily hn p K a hK ha) :
    F.rieszMeasure K = G.rieszMeasure K ∧
      (F.rieszMeasure K).toReal = (G.rieszMeasure K).toReal := by
  classical
  have hspaceCompact := (hK.image continuous_fst).image (PParabolic.HilbertVec.ofVecL n).continuous
  obtain ⟨B,hB⟩ := hspaceCompact.isBounded.subset_closedBall (0 : PParabolic.HilbertVec n)
  obtain ⟨C,hC⟩ := (hK.image continuous_snd).isBounded.subset_closedBall (0 : ℝ)
  let T := |C| + |F.sourceStart| + |G.sourceStart| + 1
  have hKT : ∀ z ∈ K, z.2 < T := by
    intro z hz
    have ht : |z.2| ≤ C := by
      simpa only [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs] using hC ⟨z,hz,rfl⟩
    dsimp [T]
    linarith [le_abs_self z.2, le_abs_self C, abs_nonneg F.sourceStart, abs_nonneg G.sourceStart]
  have hFT : F.sourceStart < T := by dsimp [T]; linarith [le_abs_self F.sourceStart,abs_nonneg C,abs_nonneg G.sourceStart]
  have hGT : G.sourceStart < T := by dsimp [T]; linarith [le_abs_self G.sourceStart,abs_nonneg C,abs_nonneg F.sourceStart]
  obtain ⟨RF,hRF⟩ := F.finite_horizon_stabilization T hKT
  obtain ⟨RG,hRG⟩ := G.finite_horizon_stabilization T hKT
  let L := max (max RF RG) (max B 0) + 1
  have hL : 0 < L := by dsimp [L]; linarith [le_max_right (max RF RG) (max B 0),le_max_right B 0]
  have hLF : RF ≤ L := by dsimp [L]; linarith [le_max_left RF RG,le_max_left (max RF RG) (max B 0)]
  have hLG : RG ≤ L := by dsimp [L]; linarith [le_max_right RF RG,le_max_left (max RF RG) (max B 0)]
  have hKL (z : PParabolic.Space n × ℝ) (hz : z ∈ K) : z.1 ∈ PParabolic.euclideanBall L := by
    have hv := hB ⟨z.1,⟨z,hz,rfl⟩,rfl⟩
    have hl : PParabolic.spatialLength z.1 ≤ B := by
      simpa only [Metric.mem_closedBall,dist_zero_right,PParabolic.Analysis.spatialLength_eq_norm,PParabolic.HilbertVec.ofVecL_apply] using hv
    change PParabolic.spatialLength z.1 < L
    dsimp [L]
    linarith [le_max_left B 0,le_max_right (max RF RG) (max B 0)]
  let dF : PParabolic.CapacityDatum n :=
    ⟨L,F.sourceStart,T+1,a,K,hL,by linarith,ha,hK,
      by intro z hz; exact ⟨hKL z hz,F.sourceStart_before_K z hz,by linarith [hKT z hz]⟩⟩
  let dG : PParabolic.CapacityDatum n :=
    ⟨L,G.sourceStart,T+1,a,K,hL,by linarith,ha,hK,
      by intro z hz; exact ⟨hKL z hz,G.sourceStart_before_K z hz,by linarith [hKT z hz]⟩⟩
  have hmapF := (hRF dF rfl rfl rfl hLF (by linarith)).2
  have hmapG := (hRG dG rfl rfl rfl hLG (by linarith)).2
  have hmass : (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p.val
        (Or.inr p.property) dF) (Subtype.val ⁻¹' K) =
      (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p.val
        (Or.inr p.property) dG) (Subtype.val ⁻¹' K) := by
    by_cases hFG : F.sourceStart ≤ G.sourceStart
    · let d : PParabolic.CapacityDatum n := { dG with
        bottom := F.sourceStart
        bottom_lt_top := hFG.trans_lt dG.bottom_lt_top
        subset := by intro z hz; have h := dG.subset hz; exact ⟨h.1,hFG.trans_lt h.2.1,h.2.2⟩ }
      have he : d = dF := by
        apply Wiener.Necessity.compactData_eq_of_fields <;> rfl
      have h := PParabolic.Capacity.Internal.Capacity.compact_capacity_cross_start hn p.val (Or.inr p.property) dG F.sourceStart hFG
      change (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p.val
          (Or.inr p.property) d) (Subtype.val ⁻¹' K) = _ at h
      rwa [he] at h
    · have hGF : G.sourceStart ≤ F.sourceStart := le_of_not_ge hFG
      let d : PParabolic.CapacityDatum n := { dF with
        bottom := G.sourceStart
        bottom_lt_top := hGF.trans_lt dF.bottom_lt_top
        subset := by intro z hz; have h := dF.subset hz; exact ⟨h.1,hGF.trans_lt h.2.1,h.2.2⟩ }
      have he : d = dG := by
        apply Wiener.Necessity.compactData_eq_of_fields <;> rfl
      have h := PParabolic.Capacity.Internal.Capacity.compact_capacity_cross_start hn p.val (Or.inr p.property) dF G.sourceStart hGF
      change (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p.val
          (Or.inr p.property) d) (Subtype.val ⁻¹' K) = _ at h
      rw [he] at h
      exact h.symm
  have hFmass : F.rieszMeasure K =
      (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p.val
        (Or.inr p.property) dF) (Subtype.val ⁻¹' K) := by
    rw [← hmapF, Measure.map_apply measurable_subtype_coe hK.isClosed.measurableSet]
  have hGmass : G.rieszMeasure K =
      (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p.val
        (Or.inr p.property) dG) (Subtype.val ⁻¹' K) := by
    rw [← hmapG, Measure.map_apply measurable_subtype_coe hK.isClosed.measurableSet]
  have h := hFmass.trans (hmass.trans hGmass.symm)
  exact ⟨h,congrArg ENNReal.toReal h⟩

end Wiener.Necessity
