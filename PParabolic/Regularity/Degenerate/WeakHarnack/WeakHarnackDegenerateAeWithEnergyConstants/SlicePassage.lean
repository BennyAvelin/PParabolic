/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Equation.Weak.CarrierAdapters
public import PParabolic.Regularity.Degenerate.WeakHarnack.WeakHarnackDegenerateAeWithEnergyConstants.InnerGeometry
public import PParabolic.Regularity.WeakHarnack.CylinderAverages
import PParabolic.Regularity.Entropy.Estimate.LocalGeometry
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import PParabolic.Analysis.Measure.TimeSections
import PParabolic.Supersolutions.LocalEnergy.Weak.CanonicalSource

/-! Selected penalty comparison and slice passage for the degenerate a.e. weak Harnack proof. -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace PParabolic.Internal.TierD.WeakHarnackDegenerateAeWithEnergyConstants

section
open MeasureTheory Set
set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option linter.style.haveILetI false in
/-- (manuscript, `full:normalized-harnack-assembly`). Choose one co-null set of times, before any
obstacle or penalty index, on which all shared enlarged-ball slices are integrable, nonnegative,
and equal to the fixed canonical lower representative almost everywhere in space. The same set
also gives integrability and nonnegativity on the full ball by restriction. -/
theorem ae_good_slices_for_penalty_comparison {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 < p.val) {R b c : ℝ} (_hR : 0 < R) (hbc : b < c)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsWeakSupersolution p
      (PParabolic.spaceTimeCylinder
        (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 (8 * R)) b c) u)
    (hu_nonneg : ∀ᵐ z ∂volume.restrict
      (PParabolic.spaceTimeCylinder
        (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 (8 * R)) b c),
      0 ≤ u z)
    (geometry : InnerCylinderExhaustion n R b c) :
    ∃ goodTimes : Set ℝ,
      (∀ᵐ t ∂volume.restrict (Ioo b c), t ∈ goodTimes) ∧
      ∀ t ∈ goodTimes,
        t ∈ Ioo b c ∧
          (∀ k,
            Integrable (fun x => u (x, t))
              (volume.restrict
                (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0
                  (8 * geometry.radius k))) ∧
            (∀ᵐ x ∂volume.restrict
              (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0
                (8 * geometry.radius k)), 0 ≤ u (x, t)) ∧
            (∀ᵐ x ∂volume.restrict
              (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0
                (8 * geometry.radius k)),
              ∀ hz : (x, t) ∈ PParabolic.spaceTimeCylinder
                  (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 (8 * R)) b c,
                PParabolic.essLiminf
                    (PParabolic.spaceTimeCylinder
                      (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 (8 * R)) b c)
                    u ⟨(x, t), hz⟩ = (u (x, t) : EReal))) ∧
          Integrable (fun x => u (x, t))
            (volume.restrict
              (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 R)) ∧
          (∀ᵐ x ∂volume.restrict
            (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 R),
            0 ≤ u (x, t)) := by
  let D : Set (PParabolic.Space n) :=
    PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 (8 * R)
  let U : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder D b c
  let B : Set (PParabolic.Space n) :=
    PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 R
  let Dk : ℕ → Set (PParabolic.Space n) := fun k =>
    PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 (8 * geometry.radius k)
  have hDopen : IsOpen D :=
    PParabolic.Regularity.Internal.LocalEnergy.Hot.isOpen_spatialBall 0 (8 * R)
  have hUopen : IsOpen U := by
    change IsOpen (D ×ˢ Ioo b c)
    exact hDopen.prod isOpen_Ioo
  have hraw : ∃ G, PParabolic.IsWeakSupersolutionWith p U u G :=
    (PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw
      p U hUopen u).mp (by simpa only [U, D] using hu)
  obtain ⟨G, hG⟩ := hraw
  have hcanonical :=
    PParabolic.Supersolutions.Internal.LocalEnergy.Weak.essLiminf_nonneg_and_lowerSemicontinuous_and_ae_eq hn p hp U hUopen u (by simpa only [U, D] using hu)
      (by simpa only [U, D] using hu_nonneg)
  rcases hcanonical with ⟨_, _, hcanonical_eq, _⟩
  let sections := PParabolic.Analysis.restricted_time_sections D hDopen b c hbc
  have hnonneg_sections :
      ∀ᵐ t ∂volume.restrict (Ioo b c),
        ∀ᵐ x ∂volume.restrict D, 0 ≤ u (x, t) := by
    exact sections.raw_ae_sections (by simpa only [U] using hu_nonneg)
  have hcanonical_sections :
      ∀ᵐ t ∂volume.restrict (Ioo b c),
        ∀ᵐ x ∂volume.restrict D,
          ∀ hz : (x, t) ∈ U,
            PParabolic.essLiminf U u ⟨(x, t), hz⟩ = (u (x, t) : EReal) := by
    exact sections.raw_ae_sections (by simpa only [U] using hcanonical_eq)
  have hDkD : ∀ k, Dk k ⊆ D := by
    intro k x hx
    exact PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_mono 0
      (by nlinarith [(geometry.radius_bounds k).2]) hx
  have henergy : ∀ k m,
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (Dk k)
        (geometry.slabLower m) (geometry.slabUpper m) u G := by
    intro k m
    have hbounds := geometry.slab_bounds m
    have hcompact : IsCompact (closure (Dk k)) := by
      change IsCompact (closure
        (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0
          (8 * geometry.radius k)))
      rw [PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq]
      exact PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.isCompact_closure_euclideanBall
        n (8 * geometry.radius k)
    have hroom :
        closure (Dk k) ×ˢ Icc (geometry.slabLower m) (geometry.slabUpper m) ⊆ U := by
      have hroom' := (geometry.slab_compact k m).2
      rw [closure_prod_eq, closure_Ioo hbounds.2.1.ne] at hroom'
      change closure (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0
          (8 * geometry.radius k)) ×ˢ Icc (geometry.slabLower m)
          (geometry.slabUpper m) ⊆
        PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 (8 * R) ×ˢ Ioo b c
      exact hroom'
    exact hG.1.2.2 (Dk k)
      (PParabolic.Regularity.Internal.LocalEnergy.Hot.isOpen_spatialBall 0
        (8 * geometry.radius k))
      hcompact (geometry.slabLower m) (geometry.slabUpper m)
      hbounds.2.1 hroom
  have hslab_integrable : ∀ k m,
      ∀ᵐ t ∂volume.restrict (Ioo (geometry.slabLower m) (geometry.slabUpper m)),
        Integrable (fun x => u (x, t)) (volume.restrict (Dk k)) := by
    intro k m
    have hprod :
        Integrable u
          (volume.restrict
            (PParabolic.spaceTimeCylinder (Dk k) (geometry.slabLower m)
              (geometry.slabUpper m))) := by
      have hfiniteD : IsFiniteMeasure (volume.restrict (Dk k)) := by
        apply isFiniteMeasure_restrict.mpr
        change volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0
          (8 * geometry.radius k)) ≠ ⊤
        rw [PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq]
        exact ne_of_lt (PParabolic.Analysis.isBounded_euclideanBall
          (n := n) (8 * geometry.radius k)).measure_lt_top
      haveI cD1GoodSlicesFiniteBall : IsFiniteMeasure (volume.restrict (Dk k)) := hfiniteD
      haveI cD1GoodSlicesFiniteTime :
          IsFiniteMeasure (volume.restrict
            (Ioo (geometry.slabLower m) (geometry.slabUpper m))) := by
        infer_instance
      haveI cD1GoodSlicesFiniteCylinder :
          IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
            (Dk k) (geometry.slabLower m) (geometry.slabUpper m)) := by
        dsimp [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure]
        infer_instance
      rw [(PParabolic.Analysis.restricted_time_sections (Dk k)
        (PParabolic.Regularity.Internal.LocalEnergy.Hot.isOpen_spatialBall 0
          (8 * geometry.radius k)) (geometry.slabLower m) (geometry.slabUpper m)
        (geometry.slab_bounds m).2.1).measure_eq_product]
      exact (henergy k m).value_memLp.integrable p.q_one_lt.le
    exact (PParabolic.Analysis.restricted_time_sections (Dk k)
      (PParabolic.Regularity.Internal.LocalEnergy.Hot.isOpen_spatialBall 0
        (8 * geometry.radius k)) (geometry.slabLower m) (geometry.slabUpper m)
      (geometry.slab_bounds m).2.1).integrable_sections u hprod
  have htime_integrable : ∀ k,
      ∀ᵐ t ∂volume.restrict (Ioo b c),
        Integrable (fun x => u (x, t)) (volume.restrict (Dk k)) := by
    intro k
    rw [← geometry.slab_cover]
    exact (ae_restrict_iUnion_iff
      (fun m => Ioo (geometry.slabLower m) (geometry.slabUpper m))
      (fun t => Integrable (fun x => u (x, t)) (volume.restrict (Dk k)))).2
      (hslab_integrable k)
  have htime_integrable_all :
      ∀ᵐ t ∂volume.restrict (Ioo b c),
        ∀ k, Integrable (fun x => u (x, t)) (volume.restrict (Dk k)) :=
    (ae_all_iff).2 htime_integrable
  have hball_subset : B ⊆ Dk 0 := by
    exact geometry.outer_ball_subset_enlarged 0
  have hball_D : B ⊆ D := hball_subset.trans (hDkD 0)
  let goodTimes : Set ℝ := {t | t ∈ Ioo b c ∧
    (∀ k,
      Integrable (fun x => u (x, t)) (volume.restrict (Dk k)) ∧
      (∀ᵐ x ∂volume.restrict (Dk k), 0 ≤ u (x, t)) ∧
      (∀ᵐ x ∂volume.restrict (Dk k),
        ∀ hz : (x, t) ∈ U,
          PParabolic.essLiminf U u ⟨(x, t), hz⟩ = (u (x, t) : EReal))) ∧
    Integrable (fun x => u (x, t)) (volume.restrict B) ∧
    (∀ᵐ x ∂volume.restrict B, 0 ≤ u (x, t))}
  refine ⟨goodTimes, ?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo, htime_integrable_all,
      hnonneg_sections, hcanonical_sections] with t ht htInt htNonneg htEq
    have hIntB : Integrable (fun x => u (x, t)) (volume.restrict B) :=
      (htInt 0).mono_measure (Measure.restrict_mono hball_subset le_rfl)
    have hNonnegB : ∀ᵐ x ∂volume.restrict B, 0 ≤ u (x, t) :=
      ae_restrict_of_ae_restrict_of_subset hball_D htNonneg
    refine ⟨ht, ?_, hIntB, hNonnegB⟩
    intro k
    have hNonnegK : ∀ᵐ x ∂volume.restrict (Dk k), 0 ≤ u (x, t) :=
      ae_restrict_of_ae_restrict_of_subset (hDkD k) htNonneg
    have hEqK : ∀ᵐ x ∂volume.restrict (Dk k),
        ∀ hz : (x, t) ∈ U,
          PParabolic.essLiminf U u ⟨(x, t), hz⟩ = (u (x, t) : EReal) := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (hDkD k) htEq] with x hx
      intro hz
      exact hx hz
    exact ⟨htInt k, hNonnegK, hEqK⟩
  · intro t ht
    simpa only [goodTimes, Set.mem_ofPred_eq] using ht
end

section
open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false in
set_option relaxedAutoImplicit false in
/-- (manuscript, `full:normalized-harnack-assembly`). For the fixed exhaustion and the same original
slice, the normalized averages converge to the full-ball average. The full-ball nonnegativity
gives the zero or positive mass split, and positive limiting mass makes all sufficiently late
inner masses positive. -/
theorem tendsto_spatialAverage_of_radius_exhaustion {n : ℕ} {R b c : ℝ}
    (geometry : InnerCylinderExhaustion n R b c)
    (u : PParabolic.Space n × ℝ → ℝ) (goodTimes : Set ℝ)
    (hgoodTimes : ∀ᵐ t ∂volume.restrict (Ioo b c), t ∈ goodTimes)
    (hgood : ∀ t ∈ goodTimes,
      Integrable (fun x => u (x, t))
        (volume.restrict
          (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 R)) ∧
      (∀ᵐ x ∂volume.restrict
        (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 R),
        0 ≤ u (x, t))) :
    (∀ᵐ t ∂volume.restrict (Ioo b c), t ∈ goodTimes) ∧
    ∀ t ∈ goodTimes,
      0 ≤ PParabolic.Regularity.spatialAverage u R t ∧
      Tendsto (fun k => PParabolic.Regularity.spatialAverage u (geometry.radius k) t)
        atTop (𝓝 (PParabolic.Regularity.spatialAverage u R t)) ∧
      (PParabolic.Regularity.spatialAverage u R t = 0 ∨
        (0 < PParabolic.Regularity.spatialAverage u R t ∧
          ∀ᶠ k in atTop, 0 < PParabolic.Regularity.spatialAverage u (geometry.radius k) t)) := by
  classical
  let B : ℝ → Set (PParabolic.Space n) := fun r =>
    PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 r
  let Bk : ℕ → Set (PParabolic.Space n) := fun k => B (geometry.radius k)
  have hUnion : (⋃ k, Bk k) = B R := by
    dsimp [Bk, B]
    exact geometry.radius_exhaustion.symm
  have hMono : Monotone Bk := by
    intro i j hij
    exact PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_mono 0
      (geometry.radius_strictMono.monotone hij)
  have hBallOpen : ∀ r : ℝ, IsOpen (B r) := by
    intro r
    simpa only [B, PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq] using
      PParabolic.Analysis.isOpen_euclideanBall (n := n) r
  have hBallBounded : ∀ r : ℝ, Bornology.IsBounded (B r) := by
    intro r
    simpa only [B, PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq] using
      PParabolic.Analysis.isBounded_euclideanBall (n := n) r
  have hVolumeFinite : volume (B R) < ∞ := by
    exact (hBallBounded R).measure_lt_top
  have hR : 0 < R := by
    have hBounds := geometry.radius_bounds 0
    linarith
  have hVolumePositive : 0 < volume (B R) := by
    apply (hBallOpen R).measure_pos volume
    refine ⟨0, ?_⟩
    change PParabolic.spatialLength (0 - 0) < R
    rw [sub_self, PParabolic.Analysis.spatialLength_eq_norm]
    simpa using hR
  have hVolumeRealPositive : 0 < (volume (B R)).toReal :=
    ENNReal.toReal_pos hVolumePositive.ne' hVolumeFinite.ne
  have hVolumeSeq : Tendsto (fun k => volume (Bk k)) atTop
      (𝓝 (volume (⋃ k, Bk k))) :=
    tendsto_measure_iUnion_atTop (μ := volume) hMono
  have hVolumeSeqOuter : Tendsto (fun k => volume (Bk k)) atTop
      (𝓝 (volume (B R))) := by
    simpa only [hUnion] using hVolumeSeq
  have hVolumeRealSeq : Tendsto (fun k => (volume (Bk k)).toReal) atTop
      (𝓝 ((volume (B R)).toReal)) := by
    exact (ENNReal.continuousAt_toReal hVolumeFinite.ne).tendsto.comp hVolumeSeqOuter
  have hVolumeInvSeq : Tendsto (fun k => (volume (Bk k)).toReal⁻¹) atTop
      (𝓝 ((volume (B R)).toReal⁻¹)) :=
    hVolumeRealSeq.inv₀ hVolumeRealPositive.ne'
  refine ⟨hgoodTimes, ?_⟩
  intro t ht
  rcases hgood t ht with ⟨hIntegrable, hNonneg⟩
  have hIntegrableUnion : IntegrableOn (fun x => u (x, t)) (⋃ k, Bk k) volume := by
    change Integrable (fun x => u (x, t)) (volume.restrict (⋃ k, Bk k))
    rw [hUnion]
    simpa only [B] using hIntegrable
  have hIntegralSeq : Tendsto
      (fun k => ∫ x in Bk k, u (x, t) ∂volume) atTop
      (𝓝 (∫ x in B R, u (x, t) ∂volume)) := by
    have hRaw := tendsto_setIntegral_of_monotone
      (fun k => (hBallOpen (geometry.radius k)).measurableSet)
      hMono hIntegrableUnion
    change Tendsto (fun k => ∫ x in Bk k, u (x, t) ∂volume) atTop
      (𝓝 (∫ x in ⋃ k, Bk k, u (x, t) ∂volume)) at hRaw
    rw [hUnion] at hRaw
    exact hRaw
  have hAverageSeq : Tendsto
      (fun k => (volume (Bk k)).toReal⁻¹ * ∫ x in Bk k, u (x, t) ∂volume)
      atTop
      (𝓝 ((volume (B R)).toReal⁻¹ * ∫ x in B R, u (x, t) ∂volume)) :=
    hVolumeInvSeq.mul hIntegralSeq
  have hAverageSeq' : Tendsto
      (fun k => PParabolic.Regularity.spatialAverage u (geometry.radius k) t)
      atTop (𝓝 (PParabolic.Regularity.spatialAverage u R t)) := by
    simpa only [PParabolic.Regularity.spatialAverage, Bk, B] using hAverageSeq
  have hIntegralNonneg : 0 ≤ ∫ x in B R, u (x, t) ∂volume :=
    integral_nonneg_of_ae hNonneg
  have hAverageNonneg : 0 ≤ PParabolic.Regularity.spatialAverage u R t := by
    rw [PParabolic.Regularity.spatialAverage]
    exact mul_nonneg (inv_nonneg.mpr (le_of_lt hVolumeRealPositive)) hIntegralNonneg
  refine ⟨hAverageNonneg, hAverageSeq', ?_⟩
  rcases hAverageNonneg.eq_or_lt with hzero | hpositive
  · exact Or.inl hzero.symm
  · right
    refine ⟨hpositive, ?_⟩
    exact hAverageSeq'.eventually (Ioi_mem_nhds hpositive)
end

end PParabolic.Internal.TierD.WeakHarnackDegenerateAeWithEnergyConstants
end
