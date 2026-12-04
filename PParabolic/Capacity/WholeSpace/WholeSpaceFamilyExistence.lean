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
import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialHorizonRieszGlue
import PParabolic.Capacity.Infrastructure.Necessity.HorizonPinnedPotentialMeasure
public import PParabolic.Capacity.Infrastructure.Necessity.HorizonFamilyMass
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Wiener
open Wiener.Comparison
open scoped ENNReal Topology
namespace Wiener.Necessity

/-- The stabilized compact potentials and their global Riesz measure form the
source horizon family, with its prescribed pre-source time. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.compact_wholeSpace_horizon_family_source {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (R a b t₁ t₂ : ℝ) (hR : 0 < R) (ha : 0 < a)
    (hbt₁ : b < t₁) (ht₁t₂ : t₁ ≤ t₂)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (hKbox : K ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂) :
    ∃ F : PParabolic.Capacity.Necessity.WholeSpaceCompactHorizonFamily hn p K a hK ha, F.sourceStart = b := by
  classical
  obtain ⟨P, μ, _hfin, hlocal, hreg, hsupp, hμK, hbounds, hzero, hcompat, hpin, hstable⟩ :=
    PParabolic.Capacity.Internal.Necessity.compact_pinned_potential_measure_horizon_family hn p R a b t₁ t₂
      hR ha hbt₁ ht₁t₂ K hK hKbox
  have hstart : ∀ z ∈ K, b < z.2 := by
    intro z hz
    exact hbt₁.trans_le (hKbox hz).2.1
  have hriesz (T : ℝ) :
      ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p.val Set.univ (P T) G ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule Set.univ,
          tsupport φ.val ⊆ Set.univ ×ˢ Iio T →
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p.val (P T) G φ.val)
            (volume.restrict Set.univ) ∧
          (∫ z in Set.univ, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p.val (P T) G φ.val z) =
            ∫ z, φ.val z ∂μ := by
    obtain ⟨d,hdK,hda,hdb,hdT,_hmap,hdP⟩ := hpin T
    have hPeq : P T = fun z => if z.2 ≤ d.bottom then 0 else
        (PParabolic.euclideanBall d.radius).indicator
          (fun x => (PParabolic.balayage p.val d.radius d.bottom (PParabolic.Capacity.obstacle d)
            (x,z.2)).toReal) z.1 := by
      funext z
      simpa only [hdb] using hdP z
    obtain ⟨R₀,hR₀⟩ := hstable T
    have hlarge : ∃ R₀ : ℝ, ∀ e : PParabolic.CapacityDatum n,
        e.compactSet = d.compactSet → e.height = d.height → e.bottom = d.bottom →
        R₀ ≤ e.radius → T < e.top →
        (∀ z, z.2 ≤ T →
          (z.2 ≤ d.bottom ∨ z.1 ∉ PParabolic.euclideanBall e.radius →
            (if z.2 ≤ d.bottom then 0 else (PParabolic.euclideanBall d.radius).indicator
              (fun x => (PParabolic.balayage p.val d.radius d.bottom (PParabolic.Capacity.obstacle d)
                (x,z.2)).toReal) z.1) = 0) ∧
          (d.bottom < z.2 → z.1 ∈ PParabolic.euclideanBall e.radius →
            (if z.2 ≤ d.bottom then 0 else (PParabolic.euclideanBall d.radius).indicator
              (fun x => (PParabolic.balayage p.val d.radius d.bottom (PParabolic.Capacity.obstacle d)
                (x,z.2)).toReal) z.1) =
              (PParabolic.balayage p.val e.radius e.bottom (PParabolic.Capacity.obstacle e) z).toReal)) ∧
        Measure.map (Subtype.val : PParabolic.Capacity.cylinder e → PParabolic.Space n × ℝ)
          (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p.val (Or.inr p.property) e) = μ := by
      refine ⟨R₀, ?_⟩
      intro e heK hea heb heR heT
      have h := hR₀ e (heK.trans hdK) (hea.trans hda) (heb.trans hdb) heR heT
      refine ⟨?_,h.2⟩
      intro z hz
      have hz' := h.1 z hz
      rw [hPeq] at hz'
      simpa only [hdb] using hz'
    rw [hPeq]
    exact PParabolic.Capacity.Internal.Necessity.compactPotential_horizon_riesz_glue hn p.val p.property d T hdT μ hlarge
  refine ⟨{ sourceStart := b
            sourceStart_before_K := hstart
            potential := P
            rieszMeasure := μ
            potential_bounds := hbounds
            zero_prehistory := hzero
            horizon_compatibility := hcompat
            measure_locally_finite := hlocal
            measure_regular := hreg
            measure_supported_on_K := hsupp
            measure_finite_on_K := hμK
            global_weak_riesz_identity := hriesz
            finite_horizon_stabilization := ?_ }, rfl⟩
  intro T _hKT
  exact hstable T

/-- Every compact set and positive height have the compatible source family. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.compact_wholeSpace_horizon_family_exists {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (K : Set (PParabolic.Space n × ℝ)) (a : ℝ)
    (hK : IsCompact K) (ha : 0 < a) :
    Nonempty (PParabolic.Capacity.Necessity.WholeSpaceCompactHorizonFamily hn p K a hK ha) := by
  classical
  have hspaceCompact := (hK.image continuous_fst).image (PParabolic.HilbertVec.ofVecL n).continuous
  obtain ⟨B,hB⟩ := hspaceCompact.isBounded.subset_closedBall (0 : PParabolic.HilbertVec n)
  obtain ⟨C,hC⟩ := (hK.image continuous_snd).isBounded.subset_closedBall (0 : ℝ)
  let R := |B| + 1
  let t₁ := -(|C|+1)
  let t₂ := |C|+1
  let b := t₁-1
  have hR : 0 < R := by dsimp [R]; linarith [abs_nonneg B]
  have hbt₁ : b < t₁ := by dsimp [b]; linarith
  have ht₁t₂ : t₁ ≤ t₂ := by dsimp [t₁,t₂]; linarith [abs_nonneg C]
  have hKbox : K ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂ := by
    intro z hz
    have hv := hB ⟨z.1,⟨z,hz,rfl⟩,rfl⟩
    have hx : PParabolic.spatialLength z.1 ≤ B := by
      simpa only [Metric.mem_closedBall,dist_zero_right,PParabolic.Analysis.spatialLength_eq_norm,PParabolic.HilbertVec.ofVecL_apply] using hv
    have ht : |z.2| ≤ C := by
      simpa only [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs] using hC ⟨z,hz,rfl⟩
    refine ⟨?_,?_,?_⟩
    · change PParabolic.spatialLength z.1 < R
      dsimp [R]
      linarith [le_abs_self B]
    · dsimp [t₁]
      linarith [neg_abs_le z.2, le_abs_self C]
    · dsimp [t₂]
      linarith [le_abs_self z.2, le_abs_self C]
  obtain ⟨F,_hF⟩ := PParabolic.Capacity.Internal.Necessity.compact_wholeSpace_horizon_family_source hn p R a b t₁ t₂
    hR ha hbt₁ ht₁t₂ K hK hKbox
  exact ⟨F⟩

end Wiener.Necessity
end
