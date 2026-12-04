/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Necessity.ContinuousPenaltySupremumSource
public import PParabolic.Capacity.Necessity.ContinuousPenaltySourceSequence
public import PParabolic.Capacity.ReductionAndPenaltyConvergence
public import PParabolic.Capacity.Necessity.ContinuousPenaltySupremumIndex
public import PParabolic.Obstacle.Penalty.ContinuationObstacle
public import PParabolic.Capacity.Limits.ContinuousPotentialConvergence
import PParabolic.Regularity.WeakConvergence.BoundedSupersolutionLimit
import PParabolic.Supersolutions.ConstantFutureExtension
import PParabolic.Supersolutions.Comparison.ContinuousLocalComparison
import PParabolic.Dirichlet.Comparison.OpenSetComparison
import PParabolic.Supersolutions.Properties
import PParabolic.FunctionSpaces.TimeDependent.StandardAnalysis
import PParabolic.Regularity.Continuity.LocalSourceBounds
import PParabolic.Capacity.Necessity.ContinuousPenaltyStepThree
import PParabolic.Capacity.Evolution.Penalty.ContinuationPenalizationLimit
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open Wiener.Evolution Wiener.Evolution.Penalty
open scoped Topology ENNReal

namespace Wiener.Necessity

private theorem pen1f_ae_cylinder_eq_of_sections {n : ℕ}
    (D : Set (PParabolic.Space n)) (b T : ℝ) (v w : PParabolic.Space n × ℝ → ℝ)
    (hv : AEStronglyMeasurable v (volume.restrict (PParabolic.spaceTimeCylinder D b T)))
    (hw : AEStronglyMeasurable w (volume.restrict (PParabolic.spaceTimeCylinder D b T)))
    (hs : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => v (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => w (x,t.val)) :
    v =ᵐ[volume.restrict (PParabolic.spaceTimeCylinder D b T)] w := by
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T =
      volume.restrict (PParabolic.spaceTimeCylinder D b T) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
    rfl
  have hvm : AEStronglyMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => v (y.1,y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime (n := n) b T).aestronglyMeasurable_map_iff.mp
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure,hμ]
    exact hv
  have hwm : AEStronglyMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => w (y.1,y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime (n := n) b T).aestronglyMeasurable_map_iff.mp
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure,hμ]
    exact hw
  have hprod := PParabolic.Regularity.Internal.Necessity.ae_prod_le_of_ae_sections (PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
    (fun y => v (y.1,y.2.val)) (fun y => w (y.1,y.2.val)) hvm hwm
    (hs.mono fun _ hs => hs.mono fun _ hx => hx.le)
  have hprod' := PParabolic.Regularity.Internal.Necessity.ae_prod_le_of_ae_sections (PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
    (fun y => w (y.1,y.2.val)) (fun y => v (y.1,y.2.val)) hwm hvm
    (hs.mono fun _ hs => hs.mono fun _ hx => hx.ge)
  rw [← hμ]
  exact PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mp (by
    filter_upwards [hprod,hprod'] with y hy hy'
    exact le_antisymm hy hy')


private theorem pen1g_raw_energy_restrict_open {n : ℕ} {p : PParabolic.Exponent}
    {U V : Set (PParabolic.Space n × ℝ)} (hVU : V ⊆ U)
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p V u G := by
  refine ⟨h.1.mono_measure (Measure.restrict_mono hVU le_rfl),
    h.2.1.mono_measure (Measure.restrict_mono hVU le_rfl), ?_⟩
  intro D hD hDc a b hab hDV
  exact h.2.2 D hD hDc a b hab (hDV.trans hVU)

private theorem pen1g_raw_energy_congr_ae {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {v u : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U v G)
    (hvu : v =ᵐ[volume.restrict U] u) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G := by
  refine ⟨h.1.congr hvu, h.2.1, ?_⟩
  intro D hD hDc a b hab hDU
  have hC : PParabolic.spaceTimeCylinder D a b ⊆ U := by
    intro z hz
    exact hDU ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩
  have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b ≤ volume.restrict U := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
    exact Measure.restrict_mono hC le_rfl
  have hAE : v =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b] u :=
    hvu.filter_mono (ae_mono hmeasure)
  exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := (h.2.2 D hD hDc a b hab hDU)) hAE EventuallyEq.rfl)

/-- The continuous representatives of the original `N = j+1` penalty paths
agree almost everywhere with the paths on every finite horizon. Their raw weak equations have
the penalty reactions as sources, and each reaction vanishes almost everywhere
on the noncontact set. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.continuous_penalty_energy_actual_reaction_all_horizons_source
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpRange :
      (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R : ℝ) (hR : 0 < R) (b c a : ℝ) (hbc : b < c) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hψbounds : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (hKψ : p.val < 2 → ∃ Kψ : NNReal,
      ∀ t : ℝ, LipschitzWith Kψ (fun x => ψ (x,t))) :
    ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val,
    ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R b,
    ∃ u : ℕ → PParabolic.Space n × ℝ → ℝ,
      (∀ j T (hT : b < T),
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
          hpE hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j T hT)) ∧
      (∀ j, ContinuousOn (u j) (PParabolic.Analysis.Comparison.continuationCylinder R b)) ∧
      (∀ j z, z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b → 0 ≤ u j z ∧ u j z ≤ a) ∧
      (∀ j T (hT : b < T),
        ContinuousOn (u j) (closure (PParabolic.euclideanBall R) ×ˢ Icc b T) ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
          (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
            (PParabolic.FunctionSpaces.Evolution.HPath.interior (paths j T hT) t : PParabolic.Space n → ℝ))) ∧
      (∀ j T (hT : b < T),
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
          hpE hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j T hT) ∧
        ∃ raw : PParabolic.Space n × ℝ → ℝ, ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          raw =ᵐ[volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)] u j ∧
          PParabolic.IsWeakSupersolutionWith p
            (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) raw G ∧
          (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T),
            ((∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p raw G φ z
              ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)) =
             (∫ z, (Nat.cast (j+1) : ℝ) * max (ψ z - max (raw z) 0) 0 * φ.val z
              ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)))) ∧
          (∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T),
            ψ z < u j z →
              ((j+1 : ℕ) : ℝ) * max (ψ z - max (raw z) 0) 0 = 0)) ∧
      (∀ j T (hT : b < T),
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
          hpE hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j T hT) ∧
        ∀ O : Set (PParabolic.Space n × ℝ), IsOpen O →
          O ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T →
          (∀ z ∈ O, ψ z < u j z) →
          PParabolic.IsPParabolic p O (u j)) := by
  classical
  obtain ⟨hpE, paths, hsol, u, hglobalCont, _hweak, hbounds, _hmono,
      hrep, _U⟩ :=
    PParabolic.Capacity.Internal.Necessity.continuous_penalty_supremum_from_original_sequence_source hn p hpRange
      R hR b c a hbc ha ψ hψ hcψ hsψ hψbounds hKψ
  refine ⟨hpE, paths, u, hsol, hglobalCont, hbounds, hrep, ?_, ?_⟩
  ·
    intro j T hT
    refine ⟨hsol j T hT, ?_⟩
    let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T
    have hQopen : IsOpen Q := (PParabolic.Analysis.isOpen_euclideanBall (n := n) R).prod isOpen_Ioo
    have hQclosed : Q ⊆ closure (PParabolic.euclideanBall R) ×ˢ Icc b T := by
      intro z hz
      exact ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩
    have hglobalRep := hrep j T hT
    have huContQ : ContinuousOn (u j) Q := hglobalRep.1.mono hQclosed
    have huMeas : AEStronglyMeasurable (u j) (volume.restrict Q) :=
      huContQ.aestronglyMeasurable hQopen.measurableSet
    obtain ⟨raw, G, _henergy, hraw, hrawShare, hsourceEquation⟩ :=
      PParabolic.Capacity.Internal.Evolution.Penalty.penalty_path_raw_supersolution_source hn p
        (PParabolic.Analysis.isOpen_euclideanBall (n := n) R) (PParabolic.Analysis.isBounded_euclideanBall R) hpE hT
        (j+1) a ha ψ hψ hψbounds (paths j T hT) (hsol j T hT)
    have hrawMeas : AEStronglyMeasurable raw (volume.restrict Q) := hraw.1.1
    have hsections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => raw (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
          (fun x => u j (x,t.val)) := by
      filter_upwards [hrawShare, hglobalRep.2] with t hrawPath hsourcePath
      exact hrawPath.trans hsourcePath.symm
    have hrawEqU : raw =ᵐ[volume.restrict Q] u j :=
      Wiener.Necessity.pen1f_ae_cylinder_eq_of_sections (PParabolic.euclideanBall R) b T raw (u j)
        hrawMeas huMeas hsections
    have hQΩ : Q ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b := by
      intro z hz
      exact ⟨hz.1, hz.2.1⟩
    refine ⟨raw, G, hrawEqU, hraw, hsourceEquation, ?_⟩
    filter_upwards [hrawEqU, ae_restrict_mem hQopen.measurableSet] with z hzEq hzQ
    intro hnoncontact
    have hsourceBounds := hbounds j z (hQΩ hzQ)
    have hrawValue : raw z = u j z := hzEq
    have hdiff : ψ z - u j z ≤ 0 := sub_nonpos.mpr (le_of_lt hnoncontact)
    rw [hrawValue, max_eq_left hsourceBounds.1]
    rw [max_eq_right hdiff]
    simp

  · intro j T hT
    refine ⟨hsol j T hT, ?_⟩
    intro O hOopen hOQ hnoncontact
    let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T
    have hQΩ : Q ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b := by
      intro z hz
      exact ⟨hz.1, hz.2.1⟩
    have hOΩ : O ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b := hOQ.trans hQΩ
    obtain ⟨raw, G, _henergy, hraw, hrawShare, hsourceEquation⟩ :=
      PParabolic.Capacity.Internal.Evolution.Penalty.penalty_path_raw_supersolution_source hn p
        (PParabolic.Analysis.isOpen_euclideanBall (n := n) R) (PParabolic.Analysis.isBounded_euclideanBall R) hpE hT
        (j+1) a ha ψ hψ hψbounds (paths j T hT) (hsol j T hT)
    have hQopen : IsOpen Q := (PParabolic.Analysis.isOpen_euclideanBall (n := n) R).prod isOpen_Ioo
    have hQclosed : Q ⊆ closure (PParabolic.euclideanBall R) ×ˢ Icc b T := by
      intro z hz
      exact ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩
    have huMeas : AEStronglyMeasurable (u j) (volume.restrict Q) :=
      ((hrep j T hT).1.mono hQclosed).aestronglyMeasurable hQopen.measurableSet
    have hrawMeas : AEStronglyMeasurable raw (volume.restrict Q) := hraw.1.1
    have hsections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => raw (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
          (fun x => u j (x,t.val)) := by
      filter_upwards [hrawShare, (hrep j T hT).2] with t hrawPath hsourcePath
      exact hrawPath.trans hsourcePath.symm
    have hrawEqQ : raw =ᵐ[volume.restrict Q] u j :=
      Wiener.Necessity.pen1f_ae_cylinder_eq_of_sections (PParabolic.euclideanBall R) b T raw (u j)
        hrawMeas huMeas hsections
    have hrawEqO : raw =ᵐ[volume.restrict O] u j :=
      hrawEqQ.filter_mono (ae_mono (Measure.restrict_mono hOQ le_rfl))
    have hreactionZero : ∀ᵐ z ∂volume.restrict Q,
        ψ z < u j z → ((j+1 : ℕ) : ℝ) * max (ψ z - max (raw z) 0) 0 = 0 := by
      filter_upwards [hrawEqQ, ae_restrict_mem hQopen.measurableSet] with z hzEq hzQ
      intro hnoncontact
      have hsourceBounds := hbounds j z (hQΩ hzQ)
      have hrawValue : raw z = u j z := hzEq
      have hdiff : ψ z - u j z ≤ 0 := sub_nonpos.mpr (le_of_lt hnoncontact)
      rw [hrawValue, max_eq_left hsourceBounds.1]
      rw [max_eq_right hdiff]
      simp
    have hrawEnergyO : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p O raw G :=
      Wiener.Necessity.pen1g_raw_energy_restrict_open hOQ hraw.1
    have henergyO : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p O (u j) G :=
      Wiener.Necessity.pen1g_raw_energy_congr_ae hrawEnergyO hrawEqO
    have hweak : PParabolic.IsWeakSolution p O (u j) := by
      refine ⟨henergyO.hasLocalBochnerSobolev, G,
        henergyO.hasCoherentSpatialGradient, ?_⟩
      intro φ
      let φQ : PParabolic.Analysis.smoothTestSubmodule Q :=
        ⟨φ.val, φ.property.1, φ.property.2.1, φ.property.2.2.trans hOQ⟩
      have hReactionZero :
          (∫ z in Q, ((j+1 : ℕ) : ℝ) *
            max (ψ z - max (raw z) 0) 0 * φ.val z) = 0 := by
        apply integral_eq_zero_of_ae
        filter_upwards [hreactionZero] with z hz
        by_cases hφ : z ∈ tsupport φ.val
        · have hzO : z ∈ O := φ.property.2.2 hφ
          have hzero := hz (hnoncontact z hzO)
          rw [hzero]
          simp
        · rw [image_eq_zero_of_notMem_tsupport hφ]
          simp
      have hIntOraw :
          (∫ z in O, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p raw G φ.val z) =
            ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p raw G φ.val z := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro z hz
        exact PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p raw G φ.val
          (fun hφ => hz (φ.property.2.2 hφ))
      have hIntQraw :
          (∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p raw G φ.val z) =
            ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p raw G φ.val z := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro z hz
        exact PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p raw G φ.val
          (fun hφ => hz (hOQ (φ.property.2.2 hφ)))
      have hAEintegrand :
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p raw G φ.val =ᵐ[volume.restrict O]
            PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (u j) G φ.val := by
        filter_upwards [hrawEqO] with z hz
        simp [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, hz]
      calc
        (∫ z in O, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (u j) G φ.val z) =
            ∫ z in O, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p raw G φ.val z :=
          integral_congr_ae hAEintegrand.symm
        _ = ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p raw G φ.val z := hIntOraw
        _ = ∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p raw G φ.val z := hIntQraw.symm
        _ = ∫ z in Q, ((j+1 : ℕ) : ℝ) *
            max (ψ z - max (raw z) 0) 0 * φ.val z := by
              simpa [φQ] using hsourceEquation φQ
        _ = 0 := hReactionZero
    exact ⟨(hglobalCont j).mono hOΩ, hweak⟩


private theorem pen1f_raw_energy_restrict_open {n : ℕ} {p : PParabolic.Exponent}
    {U V : Set (PParabolic.Space n × ℝ)} (hVU : V ⊆ U)
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p V u G := by
  refine ⟨h.1.mono_measure (Measure.restrict_mono hVU le_rfl),
    h.2.1.mono_measure (Measure.restrict_mono hVU le_rfl), ?_⟩
  intro D hD hDc a b hab hDV
  exact h.2.2 D hD hDc a b hab (hDV.trans hVU)

private theorem pen1f_raw_energy_congr_ae {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {v u : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U v G)
    (hvu : v =ᵐ[volume.restrict U] u) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G := by
  refine ⟨h.1.congr hvu, h.2.1, ?_⟩
  intro D hD hDc a b hab hDU
  have hC : PParabolic.spaceTimeCylinder D a b ⊆ U := by
    intro z hz
    exact hDU ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩
  have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b ≤ volume.restrict U := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
    exact Measure.restrict_mono hC le_rfl
  have hAE : v =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b] u :=
    hvu.filter_mono (ae_mono hmeasure)
  exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := (h.2.2 D hD hDc a b hab hDU)) hAE EventuallyEq.rfl)

/-- On every finite horizon, the original continuous penalty path is
p-parabolic on each open subset of its noncontact region. The raw weak equation
and its zero reaction are derived from that same path. -/
private theorem continuous_penalty_energy_noncontact_parabolic_on_open_subset_source
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpRange :
      (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R : ℝ) (hR : 0 < R) (b c a : ℝ) (hbc : b < c) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hψbounds : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (hKψ : p.val < 2 → ∃ Kψ : NNReal,
      ∀ t : ℝ, LipschitzWith Kψ (fun x => ψ (x,t))) :
    ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val,
    ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R b,
    ∃ u : ℕ → PParabolic.Space n × ℝ → ℝ,
      (∀ j T (hT : b < T),
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
          hpE hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j T hT)) ∧
      (∀ j, ContinuousOn (u j) (PParabolic.Analysis.Comparison.continuationCylinder R b)) ∧
      (∀ j z, z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b → 0 ≤ u j z ∧ u j z ≤ a) ∧
      (∀ j T (hT : b < T),
        ContinuousOn (u j) (closure (PParabolic.euclideanBall R) ×ˢ Icc b T) ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
          (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
            (PParabolic.FunctionSpaces.Evolution.HPath.interior (paths j T hT) t : PParabolic.Space n → ℝ))) ∧
      (∀ j T (hT : b < T),
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
          hpE hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j T hT) ∧
        ∀ O : Set (PParabolic.Space n × ℝ), IsOpen O →
          O ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T →
          (∀ z ∈ O, ψ z < u j z) →
          PParabolic.IsPParabolic p O (u j)) := by
  obtain ⟨hpE, paths, u, hsol, hglobalCont, hbounds, hrep, _hreaction, hparabolic⟩ :=
    PParabolic.Capacity.Internal.Necessity.continuous_penalty_energy_actual_reaction_all_horizons_source
      hn p hpRange R hR b c a hbc ha ψ hψ hcψ hsψ hψbounds hKψ
  exact ⟨hpE, paths, u, hsol, hglobalCont, hbounds, hrep, hparabolic⟩



end Wiener.Necessity
end

public section
open Set MeasureTheory Filter Wiener Wiener.Evolution Wiener.Comparison
open scoped Topology ENNReal
namespace Wiener.Necessity

private theorem pen1g_continuous_ae_eq_on_open {α : Type*}
    [PseudoMetricSpace α] [MeasurableSpace α] [BorelSpace α]
    {μ : Measure α} [μ.IsOpenPosMeasure]
    (D : Set α) (hD : IsOpen D) (f g : α → ℝ)
    (hf : ContinuousOn f D) (hg : ContinuousOn g D)
    (hfg : f =ᵐ[μ.restrict D] g) : EqOn f g D := by
  classical
  intro x hx
  by_contra hne
  let A : Set α := D ∩ {y | f y ≠ g y}
  have hAopen : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    have hfy : ContinuousAt f y := hf.continuousAt (hD.mem_nhds hy.1)
    have hgy : ContinuousAt g y := hg.continuousAt (hD.mem_nhds hy.1)
    have hdiff : ContinuousAt (fun z => f z - g z) y := hfy.sub hgy
    have hdiffne : f y - g y ≠ 0 := sub_ne_zero.mpr hy.2
    have hdiffN : {z : α | f z - g z ≠ 0} ∈ 𝓝 y :=
      hdiff.preimage_mem_nhds (isOpen_ne.mem_nhds hdiffne)
    have hdiffN' : {z : α | f z ≠ g z} ∈ 𝓝 y := by
      simpa only [sub_ne_zero] using hdiffN
    have hDN : D ∈ 𝓝 y := hD.mem_nhds hy.1
    have hN : A ∈ 𝓝 y := by
      change D ∩ {z | f z ≠ g z} ∈ 𝓝 y
      exact Filter.inter_mem hDN hdiffN'
    exact hN
  have haeBad : ∀ᵐ y ∂μ.restrict D, y ∉ {z | f z ≠ g z} := by
    filter_upwards [hfg] with y hy
    exact fun h => h hy
  have hzero : (μ.restrict D) {z | f z ≠ g z} = 0 :=
    (measure_eq_zero_iff_ae_notMem).2 haeBad
  have hAsub : A ⊆ {z | f z ≠ g z} := by
    intro z hz
    exact hz.2
  have hrestrictA : (μ.restrict D) A = μ A := by
    rw [Measure.restrict_apply hAopen.measurableSet]
    have hset : A ∩ D = A := by
      ext z
      constructor
      · rintro ⟨⟨hzD, hneq⟩, _⟩
        exact ⟨hzD, hneq⟩
      · intro hz
        exact ⟨hz, hz.1⟩
    rw [hset]
  have hAzero : μ A = 0 := by
    apply le_antisymm
    · calc
        μ A = (μ.restrict D) A := hrestrictA.symm
        _ ≤ (μ.restrict D) {z | f z ≠ g z} := measure_mono hAsub
        _ = 0 := hzero
    · exact bot_le
  have hN : A ∈ 𝓝 x := by
    have hdiff : ContinuousAt (fun z => f z - g z) x :=
      (hf.continuousAt (hD.mem_nhds hx)).sub (hg.continuousAt (hD.mem_nhds hx))
    have hdiffne : f x - g x ≠ 0 := sub_ne_zero.mpr hne
    have hdiffN : {z : α | f z - g z ≠ 0} ∈ 𝓝 x :=
      hdiff.preimage_mem_nhds (isOpen_ne.mem_nhds hdiffne)
    have hdiffN' : {z : α | f z ≠ g z} ∈ 𝓝 x := by
      simpa only [sub_ne_zero] using hdiffN
    have hDN : D ∈ 𝓝 x := hD.mem_nhds hx
    change D ∩ {z | f z ≠ g z} ∈ 𝓝 x
    exact Filter.inter_mem hDN hdiffN'
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hN
  have hpos : μ (Metric.ball x r) ≠ 0 :=
    Metric.isOpen_ball.measure_ne_zero μ ⟨x, Metric.mem_ball_self hr⟩
  have hballzero : μ (Metric.ball x r) = 0 := by
    apply le_antisymm
    · exact (measure_mono hball).trans hAzero.le
    · exact bot_le
  exact hpos hballzero

private theorem pen1g_continuous_eq_on_closure {α : Type*} [TopologicalSpace α]
    (Q : Set α) (f g : α → ℝ)
    (hf : ContinuousOn f (closure Q)) (hg : ContinuousOn g (closure Q))
    (hEq : EqOn f g Q) : EqOn f g (closure Q) := by
  let f' : closure Q → ℝ := fun z => f z.val
  let g' : closure Q → ℝ := fun z => g z.val
  have hf' : Continuous f' := by
    change Continuous (fun z : closure Q => f z.val)
    exact continuousOn_iff_continuous_domRestrict.mp hf
  have hg' : Continuous g' := by
    change Continuous (fun z : closure Q => g z.val)
    exact continuousOn_iff_continuous_domRestrict.mp hg
  let Q' : Set (closure Q) := (Subtype.val : closure Q → α) ⁻¹' Q
  have hDense : Dense Q' := by
    rw [Subtype.dense_iff]
    intro z hz
    have himage : (Subtype.val : closure Q → α) '' Q' = Q := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hx
      · intro hy
        exact ⟨⟨y, subset_closure hy⟩, hy, rfl⟩
    rw [himage]
    exact hz
  have hEq' : EqOn f' g' Q' := by
    intro z hz
    change z.val ∈ Q at hz
    exact hEq (x := z.val) hz
  have hFun : f' = g' := Continuous.ext_on hDense hf' hg' hEq'
  intro z hz
  exact congrFun hFun ⟨z, hz⟩

private theorem pen1g_valueLp_eq_ae {n : ℕ} {D : Set (PParabolic.Space n)}
    {u v : PParabolic.FunctionSpaces.ValueLp D} (h : u = v) :
    (u : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (v : PParabolic.Space n → ℝ) := by
  have hsub : u - v = 0 := sub_eq_zero.mpr h
  filter_upwards [Lp.coeFn_sub u v, Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx hz
  have hfun := congrArg (fun q : PParabolic.FunctionSpaces.ValueLp D => q x) hsub
  change (u - v) x = (u : PParabolic.Space n → ℝ) x - (v : PParabolic.Space n → ℝ) x at hx
  rw [hx, hz] at hfun
  exact sub_eq_zero.mp hfun

end Wiener.Necessity
end

public section
open Set MeasureTheory Filter Wiener Wiener.Evolution Wiener.Comparison
open scoped Topology ENNReal
namespace Wiener.Necessity

private theorem pen1g_ae_sections_of_cylinder_eq {n : ℕ}
    (D : Set (PParabolic.Space n)) (b T : ℝ) (v w : PParabolic.Space n × ℝ → ℝ)
    (hv : AEStronglyMeasurable v (volume.restrict (PParabolic.spaceTimeCylinder D b T)))
    (hw : AEStronglyMeasurable w (volume.restrict (PParabolic.spaceTimeCylinder D b T)))
    (heq : v =ᵐ[volume.restrict (PParabolic.spaceTimeCylinder D b T)] w) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (fun x => v (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => w (x,t.val) := by
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T =
      volume.restrict (PParabolic.spaceTimeCylinder D b T) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
    rfl
  have hvm : AEStronglyMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => v (y.1,y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime (n := n) b T).aestronglyMeasurable_map_iff.mp
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure,hμ]
    exact hv
  have hwm : AEStronglyMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => w (y.1,y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime (n := n) b T).aestronglyMeasurable_map_iff.mp
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure,hμ]
    exact hw
  have heqST : (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => v (y.1,y.2.val)) =ᵐ[PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T]
      fun y => w (y.1,y.2.val) := by
    have heqC : v =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T] w := by
      rw [hμ]
      exact heq
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff
      (D := D) (b := b) (T := T) (P := fun y => v y = w y)).2 heqC
  have heqMk : hvm.mk _ =ᵐ[PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T] hwm.mk _ :=
    hvm.ae_eq_mk.symm.trans (heqST.trans hwm.ae_eq_mk)
  have hEqMkSections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      hvm.mk (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => v (y.1,y.2.val)) (x,t) =
        hwm.mk (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => w (y.1,y.2.val)) (x,t) := by
    exact Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b T) (ν := PParabolic.FunctionSpaces.spatialMeasure D)).quasiMeasurePreserving.ae heqMk)
  have hvmEq : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      hvm.mk (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => v (y.1,y.2.val)) (x,t) = v (x,t.val) := by
    filter_upwards [Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b T) (ν := PParabolic.FunctionSpaces.spatialMeasure D)).quasiMeasurePreserving.ae
        hvm.ae_eq_mk)] with t ht
    filter_upwards [ht] with x hx
    simpa only [Prod.swap_prod_mk] using hx.symm
  have hwmEq : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      hwm.mk (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => w (y.1,y.2.val)) (x,t) = w (x,t.val) := by
    filter_upwards [Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b T) (ν := PParabolic.FunctionSpaces.spatialMeasure D)).quasiMeasurePreserving.ae
        hwm.ae_eq_mk)] with t ht
    filter_upwards [ht] with x hx
    simpa only [Prod.swap_prod_mk] using hx.symm
  filter_upwards [hEqMkSections,hvmEq,hwmEq] with t ht hvt hwt
  filter_upwards [ht,hvt,hwt] with x hx hvx hwx
  exact hvx.symm.trans (hx.trans hwx)

end Wiener.Necessity
end

public section
open Set MeasureTheory Filter Wiener Wiener.Evolution Wiener.Comparison
open scoped Topology ENNReal
namespace Wiener.Necessity

private theorem pen1g_section_eq_implies_pointwise_on_closure {n : ℕ}
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (b T : ℝ) (_hT : b < T)
    (f g : PParabolic.Space n × ℝ → ℝ)
    (hf : ContinuousOn f (closure D ×ˢ Icc b T))
    (hg : ContinuousOn g (closure D ×ˢ Icc b T))
    (hs : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => f (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => g (x,t.val)) :
    EqOn f g (closure (PParabolic.spaceTimeCylinder D b T)) := by
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder D b T
  have hQopen : IsOpen Q := by
    change IsOpen (D ×ˢ Ioo b T)
    exact hD.prod isOpen_Ioo
  have hQC : Q ⊆ closure D ×ˢ Icc b T := by
    intro z hz
    exact ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩
  have hfQ : ContinuousOn f Q := hf.mono hQC
  have hgQ : ContinuousOn g Q := hg.mono hQC
  have hfmeas : AEStronglyMeasurable f (volume.restrict Q) :=
    hfQ.aestronglyMeasurable hQopen.measurableSet
  have hgmeas : AEStronglyMeasurable g (volume.restrict Q) :=
    hgQ.aestronglyMeasurable hQopen.measurableSet
  have hAE : f =ᵐ[volume.restrict Q] g :=
    pen1f_ae_cylinder_eq_of_sections D b T f g hfmeas hgmeas hs
  have hEqQ : EqOn f g Q := pen1g_continuous_ae_eq_on_open Q hQopen f g hfQ hgQ hAE
  have hQclosed : IsClosed (closure D ×ˢ Icc b T) := isClosed_closure.prod isClosed_Icc
  have hclosureQ : closure Q ⊆ closure D ×ˢ Icc b T := closure_minimal hQC hQclosed
  have hfcl : ContinuousOn f (closure Q) := hf.mono hclosureQ
  have hgcl : ContinuousOn g (closure Q) := hg.mono hclosureQ
  exact pen1g_continuous_eq_on_closure Q f g hfcl hgcl hEqQ

end Wiener.Necessity
end

public section
open Set MeasureTheory Filter Wiener Wiener.Evolution Wiener.Comparison
open Wiener.Evolution.Penalty
open scoped Topology ENNReal NNReal
namespace Wiener.Necessity


private theorem pen1g_weak_sub {n : ℕ} {p : PParabolic.Exponent}
    {V : Set (PParabolic.Space n × ℝ)} {f : PParabolic.Space n × ℝ → ℝ}
    (hf : PParabolic.IsWeakSolution p V f) :
    PParabolic.IsWeakSubsolution p V f := by
  rcases hf.2 with ⟨G,hG,heq⟩
  exact ⟨hf.1,G,hG,fun φ _ => (heq φ).le⟩

private theorem pen1g_weak_super {n : ℕ} {p : PParabolic.Exponent}
    {V : Set (PParabolic.Space n × ℝ)} {f : PParabolic.Space n × ℝ → ℝ}
    (hf : PParabolic.IsWeakSolution p V f) :
    PParabolic.IsWeakSupersolution p V f := by
  rcases hf.2 with ⟨G,hG,heq⟩
  exact ⟨hf.1,G,hG,fun φ _ => (heq φ).ge⟩

private theorem pen1g_weak_neg {n : ℕ} {p : PParabolic.Exponent}
    {V : Set (PParabolic.Space n × ℝ)} {f : PParabolic.Space n × ℝ → ℝ}
    (hf : PParabolic.IsWeakSolution p V f) :
    PParabolic.IsWeakSolution p V (fun z => -f z) := by
  rcases hf.2 with ⟨G,hG,heq⟩
  refine ⟨PParabolic.Equation.Internal.Comparison.localBochnerSobolev_neg hf.1,-G,PParabolic.Equation.Internal.Comparison.coherentSpatialGradient_neg hG,?_⟩
  intro φ
  have he : (fun y => PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => -f z)
      (fun z => -G z) φ.val y) =
      (fun y => -PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p f G φ.val y) := by
    funext y
    exact PParabolic.Equation.Internal.Comparison.weakIntegrand_neg_value_gradient p f G φ.val y
  change (∫ y in V, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => -f z)
      (fun z => -G z) φ.val y) = 0
  rw [he, integral_neg, heq φ, neg_zero]

private theorem pen1g_weak_parabolic_super {n : ℕ} (p : PParabolic.Exponent)
    (V : Set (PParabolic.Space n × ℝ)) (f : PParabolic.Space n × ℝ → ℝ)
    (hf : PParabolic.IsPParabolic p V f) :
    PParabolic.IsSuperparabolic p V (fun z => (f z : EReal)) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro z hz r hr
    exact (EReal.tendsto_coe.mpr (hf.1 z hz)).eventually (eventually_gt_nhds hr)
  · intro z hz
    exact EReal.coe_ne_bot (f z)
  · intro z hz
    exact subset_closure ⟨hz,EReal.coe_ne_top (f z)⟩
  · intro a b s t hab hst hcl v hvC hvP hbd z hz
    have hVbox : PParabolic.Analysis.Comparison.comparisonBox a b s t ⊆ V := subset_closure.trans hcl
    have hfP' := PParabolic.Supersolutions.Internal.Comparison.pParabolic_restrict_open p V (PParabolic.Analysis.Comparison.comparisonBox a b s t) hVbox f hf
    have hC : closure (PParabolic.Analysis.Comparison.comparisonBox a b s t) =
        closure (PParabolic.Analysis.Comparison.spatialBox a b) ×ˢ Icc s t := PParabolic.Equation.Internal.Comparison.comparisonBox_closure a b hst
    have hvC' : ContinuousOn v (closure (PParabolic.Analysis.Comparison.spatialBox a b) ×ˢ Icc s t) := by
      rw [← hC]
      exact hvC
    have hfC' : ContinuousOn f (closure (PParabolic.Analysis.Comparison.spatialBox a b) ×ˢ Icc s t) := by
      rw [← hC]
      exact hf.1.mono hcl
    have hbd' : ∀ y ∈ PParabolic.Analysis.Comparison.comparisonBoundary a b s t, v y ≤ f y := by
      intro y hy
      exact EReal.coe_le_coe_iff.mp (hbd y hy)
    have hcmp := PParabolic.Supersolutions.Internal.Comparison.continuous_local_subsuper_order p (PParabolic.Analysis.Comparison.spatialBox a b)
      (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen a b)
      ((PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact a b).isBounded.subset subset_closure)
      s t hst v f hvC' hfC' (pen1g_weak_sub hvP.2)
      (pen1g_weak_super hfP'.2) hbd'
    have hzC : z ∈ closure (PParabolic.Analysis.Comparison.spatialBox a b) ×ˢ Icc s t :=
      hC ▸ subset_closure hz
    exact EReal.coe_le_coe_iff.mpr (hcmp z hzC)

private theorem pen1g_weak_parabolic_sub {n : ℕ} (p : PParabolic.Exponent)
    (V : Set (PParabolic.Space n × ℝ)) (f : PParabolic.Space n × ℝ → ℝ)
    (hf : PParabolic.IsPParabolic p V f) :
    PParabolic.IsSubparabolic p V (fun z => (f z : EReal)) := by
  change PParabolic.IsSuperparabolic p V (fun z => -(f z : EReal))
  have hfneg : PParabolic.IsPParabolic p V (fun z => -f z) :=
    ⟨hf.1.neg, pen1g_weak_neg hf.2⟩
  simpa only [EReal.coe_neg] using pen1g_weak_parabolic_super p V (fun z => -f z) hfneg

private theorem pen1g_superparabolic_restrict_open {n : ℕ} {p : PParabolic.Exponent}
    {U V : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → EReal}
    (hv : PParabolic.IsSuperparabolic p U v) (hV : IsOpen V) (hVU : V ⊆ U) :
    PParabolic.IsSuperparabolic p V v := by
  refine ⟨hv.1.mono hVU, fun z hz => hv.2.1 z (hVU hz), ?_, ?_⟩
  · intro z hz
    apply mem_closure_iff.mpr
    intro N hN hzN
    obtain ⟨y, hy⟩ := mem_closure_iff.mp (hv.2.2.1 (hVU hz))
      (N ∩ V) (hN.inter hV) ⟨hzN, hz⟩
    exact ⟨y, ⟨hy.1.1, ⟨hy.1.2, hy.2.2⟩⟩⟩
  · intro a b s t hab hst hbox h hcont hpara hbd z hz
    exact hv.2.2.2 a b s t hab hst (hbox.trans hVU) h hcont hpara hbd z hz

/-- The continuous representatives of the original `N=j+1` paths agree almost
everywhere with those paths on each finite horizon and vanish on the bottom
and lateral boundary of every finite continuation cylinder. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.continuous_penalty_energy_actual_representatives_zero_boundary_source
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpRange :
      (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R : ℝ) (hR : 0 < R) (b c a : ℝ) (hbc : b < c) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hψbounds : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (hKψ : p.val < 2 → ∃ Kψ : NNReal,
      ∀ t : ℝ, LipschitzWith Kψ (fun x => ψ (x,t))) :
    ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val,
    ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R b,
    ∃ u : ℕ → PParabolic.Space n × ℝ → ℝ,
      (∀ j T (hT : b < T),
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
          hpE hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j T hT)) ∧
      (∀ j, ContinuousOn (u j) (PParabolic.Analysis.Comparison.continuationCylinder R b)) ∧
      (∀ j z, z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b →
        0 ≤ u j z ∧ u j z ≤ a) ∧
      (∀ j T (hT : b < T),
        ContinuousOn (u j) (closure (PParabolic.euclideanBall R) ×ˢ Icc b T) ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
          (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
            (PParabolic.FunctionSpaces.Evolution.HPath.interior (paths j T hT) t : PParabolic.Space n → ℝ))) ∧
      (∀ j T (_hT : b < T) z,
        z ∈ closure (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) →
        (z.2 = b ∨ z.1 ∉ PParabolic.euclideanBall R) → u j z = 0) ∧
      (∀ j T (hT : b < T),
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
          hpE hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j T hT) ∧
        ∀ O : Set (PParabolic.Space n × ℝ), IsOpen O →
          O ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T →
          (∀ z ∈ O, ψ z < u j z) →
          PParabolic.IsPParabolic p O (u j)) := by
  obtain ⟨hpE, paths, u, hsol, hglobalCont, hbounds, hrep, _hreaction, hnoncontact⟩ :=
    PParabolic.Capacity.Internal.Necessity.continuous_penalty_energy_actual_reaction_all_horizons_source
      hn p hpRange R hR b c a hbc ha ψ hψ hcψ hsψ hψbounds hKψ
  refine ⟨hpE, paths, u, hsol, hglobalCont, hbounds, ?_, ?_, ?_⟩
  · intro j T hT
    exact hrep j T hT
  · intro j T hT z hzQ hboundary
    let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T
    let C : Set (PParabolic.Space n × ℝ) := closure (PParabolic.euclideanBall R) ×ˢ Icc b T
    have hQC : Q ⊆ C := by
      intro y hy
      exact ⟨subset_closure hy.1, hy.2.1.le, hy.2.2.le⟩
    have hCclosed : IsClosed C := isClosed_closure.prod isClosed_Icc
    have hclosureQC : closure Q ⊆ C := closure_minimal hQC hCclosed
    have huC : ContinuousOn (u j) C := (hrep j T hT).1
    have hzC : z ∈ C := hclosureQC hzQ
    rcases hpRange with ⟨hpc, hp2⟩ | hp2
    · obtain ⟨Kψ, hKψ'⟩ := hKψ hp2
      have haA : 0 < a + 1 := by linarith
      have hψboundsA : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a + 1 := by
        intro y
        exact ⟨(hψbounds y).1, le_trans (hψbounds y).2 (by linarith)⟩
      obtain ⟨hpFam, family, hsolFam, hcompatFam, huniqFam, _hboundsFam,
          _hpenFam, hspatial⟩ :=
        PParabolic.Obstacle.Internal.Sufficiency.Penalization.continuous_penalization_original_representatives_extend
          n hn p hpc hp2 R hR b c hbc (a+1) haA ψ hψ hcψ hsψ hψboundsA
          Kψ hKψ' (j+1) (by omega)
      have hpFamEq : hpFam = hpE := Subsingleton.elim _ _
      subst hpFam
      rcases hspatial T with ⟨K_N, U, _hKNlip, _hslices, hUcont, hUrep, hUzero⟩
      let H : ℝ := max T c + 1
      have hTH : T ≤ H := by dsimp [H]; linarith [le_max_left T c]
      have hbH : b < H := by dsimp [H]; linarith [hbc, le_max_left c T]
      have hpathEq : paths j T hT = family T hT :=
        huniqFam T hT (paths j T hT) (hsol j T hT)
      let V : PParabolic.Space n × ℝ → ℝ := fun y => U (y.1, projIcc b H hbH.le y.2)
      have hVcont : Continuous V := by
        exact hUcont.comp (continuous_fst.prodMk
          ((continuous_projIcc (h := hbH.le)).comp continuous_snd))
      have hUinitial : family H hbH (PParabolic.FunctionSpaces.Evolution.initialTime hbH) = 0 := (hsolFam H hbH).1
      have hUinitialAE : (fun x => U (x,PParabolic.FunctionSpaces.Evolution.initialTime hbH)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
          fun _ => 0 := by
        filter_upwards [hUrep (PParabolic.FunctionSpaces.Evolution.initialTime hbH),
          Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R))] with x hx hz
        have hv :
            ((family H hbH (PParabolic.FunctionSpaces.Evolution.initialTime hbH) : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall R)) : PParabolic.Space n → ℝ) x =
              ((0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall R)) : PParabolic.Space n → ℝ) x :=
          congrArg (fun q : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall R) => (q : PParabolic.Space n → ℝ) x) hUinitial
        exact hx.trans (hv.trans hz)
      have hUinitialCont : Continuous (fun x => U (x,PParabolic.FunctionSpaces.Evolution.initialTime hbH)) := by
        exact hUcont.comp (continuous_id.prodMk continuous_const)
      have hUinitialZero : ∀ x ∈ PParabolic.euclideanBall R, U (x,PParabolic.FunctionSpaces.Evolution.initialTime hbH) = 0 := by
        have hEq := Wiener.Necessity.pen1g_continuous_ae_eq_on_open (μ := volume)
          (PParabolic.euclideanBall R) (PParabolic.Analysis.isOpen_euclideanBall R) (fun x => U (x,PParabolic.FunctionSpaces.Evolution.initialTime hbH))
          (fun _ => 0) hUinitialCont.continuousOn continuousOn_const hUinitialAE
        intro x hx
        have hval := hEq (x := x) hx
        simpa using hval
      have hprojBottom : projIcc b H hbH.le b = PParabolic.FunctionSpaces.Evolution.initialTime hbH := by
        rw [projIcc_of_mem hbH.le (show b ∈ Icc b H from ⟨le_rfl, hbH.le⟩)]
        exact Subtype.ext rfl
      have hVbottom (x : PParabolic.Space n) (hxC : x ∈ closure (PParabolic.euclideanBall R)) :
          V (x,b) = 0 := by
        by_cases hx : x ∈ PParabolic.euclideanBall R
        · change U (x,projIcc b H hbH.le b) = 0
          rw [hprojBottom]
          exact hUinitialZero x hx
        · have hlen : R ≤ PParabolic.spatialLength x := le_of_not_gt hx
          exact hUzero (projIcc b H hbH.le b) x hlen
      have hVlateral (x : PParabolic.Space n) (t : ℝ) (hx : x ∉ PParabolic.euclideanBall R) :
          V (x,t) = 0 := by
        have hlen : R ≤ PParabolic.spatialLength x := le_of_not_gt hx
        exact hUzero (projIcc b H hbH.le t) x hlen
      have hsourceSections := (hrep j T hT).2
      have hVSections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
          (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
            (PParabolic.FunctionSpaces.Evolution.HPath.interior (family T hT) t : PParabolic.Space n → ℝ) := by
        filter_upwards [] with t
        let tT : PParabolic.FunctionSpaces.Evolution.ClosedTime b T := PParabolic.FunctionSpaces.Evolution.Time.toClosed t
        have htH : t.val ≤ H := (t.property.2.trans_le hTH).le
        let tH : PParabolic.FunctionSpaces.Evolution.ClosedTime b H := ⟨t.val, t.property.1.le, htH⟩
        have hcompat := hcompatFam T H hT hbH hTH tT
        have hcompatAE := Wiener.Necessity.pen1g_valueLp_eq_ae hcompat
        have hproj : projIcc b H hbH.le t.val = tH := by
          rw [projIcc_of_mem hbH.le ⟨t.property.1.le, htH⟩]
        filter_upwards [hUrep tH, hcompatAE] with x hU hcomp
        change U (x,projIcc b H hbH.le t.val) =
          (PParabolic.FunctionSpaces.Evolution.HPath.interior (family T hT) t : PParabolic.Space n → ℝ) x
        rw [hproj]
        exact hU.trans hcomp.symm
      have hsections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
          (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
            fun x => V (x,t.val) := by
        filter_upwards [hsourceSections, hVSections] with t hu hv
        have hpathAE := Wiener.Necessity.pen1g_valueLp_eq_ae
          (congrArg (fun P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T => PParabolic.FunctionSpaces.Evolution.HPath.interior P t) hpathEq)
        exact hu.trans (hpathAE.trans hv.symm)
      have hEqClosure := Wiener.Necessity.pen1g_section_eq_implies_pointwise_on_closure
        (PParabolic.euclideanBall R) (PParabolic.Analysis.isOpen_euclideanBall R) b T hT (u j) V huC
        hVcont.continuousOn hsections
      have hVzero : V z = 0 := by
        rcases hboundary with hbottom | hlateral
        · change V (z.1,z.2) = 0
          rw [hbottom]
          exact hVbottom z.1 hzC.1
        · exact hVlateral z.1 z.2 hlateral
      exact (hEqClosure (x := z) hzQ).trans hVzero
    · obtain ⟨hpH, P, hP, _hPsource, hPuniq, U, G, V, hEnergy, hShareU,
        hVcont, hVae, hVzero, _hforce, _hinitial, _hboundaryP⟩ :=
        PParabolic.Obstacle.Internal.Evolution.Penalty.nproof_continuous_penalization_step2_source_complete
          n hn p hp2 R b c T a hR hbc hT ha ψ hψ hcψ hsψ hψbounds (j+1) (by omega)
      have hpHEq : hpH = hpE := Subsingleton.elim _ _
      subst hpH
      have hpathEq : paths j T hT = P := hPuniq (paths j T hT) (hsol j T hT)
      have hQopen' : IsOpen Q := (PParabolic.Analysis.isOpen_euclideanBall (n := n) R).prod isOpen_Ioo
      let Vext : PParabolic.Space n × ℝ → ℝ :=
        Function.extend (Subtype.val : C → PParabolic.Space n × ℝ) V (fun _ => 0)
      have hVextC : ContinuousOn Vext C := by
        rw [continuousOn_iff_continuous_domRestrict]
        have hEq : (fun y : C => Vext y.val) = V := by
          funext y
          exact Subtype.val_injective.extend_apply V (fun _ => 0) y
        change Continuous (fun y : C => Vext y.val)
        rw [hEq]
        exact hVcont
      have hVextQ : ContinuousOn Vext Q := hVextC.mono hQC
      have hVextClosure : ContinuousOn Vext (closure Q) := hVextC.mono hclosureQC
      have hVextMeas : AEStronglyMeasurable Vext (volume.restrict Q) :=
        hVextQ.aestronglyMeasurable hQopen'.measurableSet
      have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R) b T =
          volume.restrict Q := by
        rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict,
          ← Measure.volume_eq_prod]
        rfl
      have hUmeas : AEStronglyMeasurable U (volume.restrict Q) := by
        rw [← hμ]
        exact hEnergy.value_memLp.aestronglyMeasurable
      have hVaeU : Vext =ᵐ[volume.restrict Q] U := by
        filter_upwards [hVae, ae_restrict_mem hQopen'.measurableSet] with y hV hyQ
        have hVeq : Vext y = V ⟨y,hQC hyQ⟩ :=
          Subtype.val_injective.extend_apply V (fun _ => 0) ⟨y,hQC hyQ⟩
        exact hVeq.trans (hV hyQ)
      have hVsections := Wiener.Necessity.pen1g_ae_sections_of_cylinder_eq
        (PParabolic.euclideanBall R) b T Vext U hVextMeas hUmeas hVaeU
      have hpathSections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
          (PParabolic.FunctionSpaces.Evolution.HPath.interior (paths j T hT) t : PParabolic.Space n → ℝ) =ᵐ[
            PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
            (PParabolic.FunctionSpaces.Evolution.HPath.interior P t : PParabolic.Space n → ℝ) := by
        filter_upwards [] with t
        exact Wiener.Necessity.pen1g_valueLp_eq_ae
          (congrArg (fun q : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T => PParabolic.FunctionSpaces.Evolution.HPath.interior q t) hpathEq)
      have hVtoPath : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
          (fun x => Vext (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
            (PParabolic.FunctionSpaces.Evolution.HPath.interior P t : PParabolic.Space n → ℝ) := by
        filter_upwards [hVsections, hShareU] with t hVU hUP
        exact hVU.trans hUP
      have hsourceSections := (hrep j T hT).2
      have hsections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
          (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
            fun x => Vext (x,t.val) := by
        filter_upwards [hsourceSections,hpathSections,hVtoPath] with t hu hp hv
        exact hu.trans (hp.trans hv.symm)
      have hEqClosure := Wiener.Necessity.pen1g_section_eq_implies_pointwise_on_closure
        (PParabolic.euclideanBall R) (PParabolic.Analysis.isOpen_euclideanBall R) b T hT (u j) Vext huC
        hVextC hsections
      have hVzero : Vext z = 0 := by
        have hzV : z ∈ C := hzC
        have hzero := hVzero ⟨z,hzV⟩ (by
          rcases hboundary with hbottom | hlateral
          · exact Or.inr hbottom
          · exact Or.inl hlateral)
        have hVeq : Vext z = V ⟨z,hzV⟩ :=
          Subtype.val_injective.extend_apply V (fun _ => 0) ⟨z,hzV⟩
        exact hVeq.trans hzero
      exact (hEqClosure (x := z) hzQ).trans hVzero
  · intro j T hT
    exact hnoncontact j T hT

/-- The original `N = j+1` penalty representatives lie below every pointwise
majorant of the source obstacle. -/
private theorem continuous_penalty_energy_actual_below_pointwise_majorants_source
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpRange :
      (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R : ℝ) (hR : 0 < R) (b c a : ℝ) (hbc : b < c) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hψbounds : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (hKψ : p.val < 2 → ∃ Kψ : NNReal,
      ∀ t : ℝ, LipschitzWith Kψ (fun x => ψ (x,t))) :
    ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val,
    ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R b,
    ∃ u : ℕ → PParabolic.Space n × ℝ → ℝ,
      (∀ j T (hT : b < T),
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
          hpE hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j T hT)) ∧
      (∀ j, ContinuousOn (u j) (PParabolic.Analysis.Comparison.continuationCylinder R b)) ∧
      (∀ j z, z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b →
        0 ≤ u j z ∧ u j z ≤ a) ∧
      (∀ j T (hT : b < T),
        ContinuousOn (u j) (closure (PParabolic.euclideanBall R) ×ˢ Icc b T) ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
          (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
            (PParabolic.FunctionSpaces.Evolution.HPath.interior (paths j T hT) t : PParabolic.Space n → ℝ))) ∧
      (∀ v ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p (PParabolic.Analysis.Comparison.continuationCylinder R b) ψ,
        ∀ j z, z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b → (u j z : EReal) ≤ v z) := by
  obtain ⟨hpE, paths, u, hsol, hglobalCont, hbounds, hrep, hboundary, hparabolic⟩ :=
    PParabolic.Capacity.Internal.Necessity.continuous_penalty_energy_actual_representatives_zero_boundary_source
      hn p hpRange R hR b c a hbc ha ψ hψ hcψ hsψ hψbounds hKψ
  refine ⟨hpE, paths, u, hsol, hglobalCont, hbounds, hrep, ?_⟩
  intro v hv j z hzΩ
  rcases hv with ⟨hvsuper, hvdata⟩
  by_cases hcontact : u j z ≤ ψ z
  · exact (EReal.coe_le_coe_iff.mpr hcontact).trans (hvdata z hzΩ).2
  · have hnoncontact : ψ z < u j z := lt_of_not_ge hcontact
    let T : ℝ := max c z.2 + 1
    have hT : b < T := by dsimp [T]; linarith [hbc, le_max_left c z.2]
    have hzT : z.2 < T := by dsimp [T]; linarith [le_max_right c z.2]
    let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T
    let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder R b
    let G : Set (PParabolic.Space n × ℝ) := Q ∩ {y | ψ y < u j y}
    have hQΩ : Q ⊆ Ω := by
      intro y hy
      exact ⟨hy.1, hy.2.1⟩
    have hQopen : IsOpen Q := (PParabolic.Analysis.isOpen_euclideanBall (n := n) R).prod isOpen_Ioo
    have hΩopen : IsOpen Ω := (PParabolic.Analysis.isOpen_euclideanBall (n := n) R).prod isOpen_Ioi
    have hQbounded : Bornology.IsBounded Q := by
      change Bornology.IsBounded (PParabolic.euclideanBall R ×ˢ Ioo b T)
      exact (PParabolic.Analysis.isBounded_euclideanBall R).prod (Metric.isBounded_Ioo b T)
    have hGQ : G ⊆ Q := inter_subset_left
    have hGΩ : G ⊆ Ω := hGQ.trans hQΩ
    have huQ : ContinuousOn (u j) Q := by
      have hC : Q ⊆ closure (PParabolic.euclideanBall R) ×ˢ Icc b T := by
        intro y hy
        exact ⟨subset_closure hy.1, hy.2.1.le, hy.2.2.le⟩
      exact (hrep j T hT).1.mono hC
    have hdiff : ContinuousOn (fun y => u j y - ψ y) Ω :=
      (hglobalCont j).sub hψ.continuousOn
    have hOpenPos : IsOpen (Ω ∩ (fun y => u j y - ψ y) ⁻¹' Ioi (0 : ℝ)) :=
      hdiff.isOpen_inter_preimage hΩopen isOpen_Ioi
    have hGopen : IsOpen G := by
      have hEq : G = Q ∩ (Ω ∩ (fun y => u j y - ψ y) ⁻¹' Ioi (0 : ℝ)) := by
        ext y
        simp only [G, mem_inter_iff, Set.mem_ofPred_eq, mem_preimage]
        constructor
        · rintro ⟨hyQ, hstrict⟩
          exact ⟨hyQ, hQΩ hyQ, sub_pos.mpr hstrict⟩
        · rintro ⟨hyQ, _hyΩ, hpos⟩
          exact ⟨hyQ, sub_pos.mp hpos⟩
      rw [hEq]
      exact hQopen.inter hOpenPos
    have hGbounded : Bornology.IsBounded G := hQbounded.subset hGQ
    have hzQ : z ∈ Q := ⟨hzΩ.1, hzΩ.2, hzT⟩
    have hzG : z ∈ G := ⟨hzQ, hnoncontact⟩
    have hnoncontactG : ∀ y ∈ G, ψ y < u j y := fun _ hy => hy.2
    have hparG : PParabolic.IsPParabolic p G (u j) :=
      (hparabolic j T hT).2 G hGopen hGQ hnoncontactG
    have hsubG : PParabolic.IsSubparabolic p G (fun y => (u j y : EReal)) :=
      pen1g_weak_parabolic_sub p G (u j) hparG
    have hsuperG : PParabolic.IsSuperparabolic p G v :=
      pen1g_superparabolic_restrict_open hvsuper hGopen hGΩ
    let C : Set (PParabolic.Space n × ℝ) := closure (PParabolic.euclideanBall R) ×ˢ Icc b T
    have hGclosed : IsClosed C := isClosed_closure.prod isClosed_Icc
    have hGC : G ⊆ C := by
      intro y hy
      exact ⟨subset_closure hy.1.1, hy.1.2.1.le, hy.1.2.2.le⟩
    have hζC (ζ : PParabolic.Space n × ℝ) (hζ : ζ ∈ frontier G) : ζ ∈ C :=
      closure_minimal hGC hGclosed hζ.1
    have hUusc : UpperSemicontinuousOn (fun y => (u j y : EReal)) C :=
      (continuous_coe_real_ereal.comp_continuousOn
        ((hrep j T hT).1.mono (by
          intro y hy
          exact ⟨hy.1, hy.2.1, hy.2.2⟩))).upperSemicontinuousOn
    have hUlim (ζ : PParabolic.Space n × ℝ) (hζ : ζ ∈ frontier G) :
        Filter.limsup (fun y => (u j y : EReal)) (𝓝[G] ζ) ≤ (u j ζ : EReal) := by
      have hsc := hUusc ζ (hζC ζ hζ)
      exact upperSemicontinuousWithinAt_iff_limsup_le.mp (hsc.mono hGC)
    have hBoundary : ∀ ζ ∈ frontier G, ζ.2 < T →
        ⊥ < Filter.liminf v (𝓝[G] ζ) ∧
        Filter.limsup (fun y => (u j y : EReal)) (𝓝[G] ζ) < ⊤ ∧
        Filter.limsup (fun y => (u j y : EReal)) (𝓝[G] ζ) ≤
          Filter.liminf v (𝓝[G] ζ) := by
      intro ζ hζ hζT
      have hζC' := hζC ζ hζ
      have hVnonneg : (0 : EReal) ≤ Filter.liminf v (𝓝[G] ζ) := by
        apply Filter.le_liminf_of_le (by isBoundedDefault)
        filter_upwards [eventually_mem_nhdsWithin] with y hy
        exact (hvdata y (hGΩ hy)).1
      have hVfinite : ⊥ < Filter.liminf v (𝓝[G] ζ) :=
        (EReal.bot_lt_coe 0).trans_le hVnonneg
      have hUlimζ := hUlim ζ hζ
      have hUfinite : Filter.limsup (fun y => (u j y : EReal)) (𝓝[G] ζ) < ⊤ :=
        hUlimζ.trans_lt (EReal.coe_lt_top (u j ζ))
      have hOrder : Filter.limsup (fun y => (u j y : EReal)) (𝓝[G] ζ) ≤
          Filter.liminf v (𝓝[G] ζ) := by
        by_cases hball : ζ.1 ∈ PParabolic.euclideanBall R
        · by_cases hbottom : ζ.2 = b
          · have hζQcl : ζ ∈ closure Q := closure_mono hGQ hζ.1
            have hzero := hboundary j T hT ζ hζQcl (Or.inl hbottom)
            have hUlim0 : Filter.limsup (fun y => (u j y : EReal)) (𝓝[G] ζ) ≤ 0 := by
              simpa [hzero] using hUlimζ
            exact hUlim0.trans hVnonneg
          · have hbt : b < ζ.2 := lt_of_le_of_ne hζC'.2.1 (Ne.symm hbottom)
            have hζQ : ζ ∈ Q := ⟨hball, ⟨hbt, hζT⟩⟩
            have hζnotG : ζ ∉ G := by
              have hfront := hζ
              rw [hGopen.frontier_eq] at hfront
              exact hfront.2
            have hnotStrict : ¬ ψ ζ < u j ζ := by
              intro hstrict
              exact hζnotG ⟨hζQ,hstrict⟩
            have huψ : u j ζ ≤ ψ ζ := le_of_not_gt hnotStrict
            have hψv : (ψ ζ : EReal) ≤ v ζ := (hvdata ζ (hQΩ hζQ)).2
            have huV : (u j ζ : EReal) ≤ v ζ :=
              EReal.coe_le_coe_iff.mpr huψ |>.trans hψv
            have hNegVusc : UpperSemicontinuousOn (fun y => -v y) Ω :=
              (continuous_neg : Continuous (fun a : EReal => -a)).comp_lowerSemicontinuousOn_antitone
                hvsuper.1 EReal.neg_strictAnti.antitone
            have hVlim : v ζ ≤ Filter.liminf v (𝓝[G] ζ) := by
              have hlim := upperSemicontinuousWithinAt_iff_limsup_le.mp
                ((hNegVusc ζ (hQΩ hζQ)).mono hGΩ)
              rw [show (fun y => -v y) = -fun y => v y from rfl, EReal.limsup_neg] at hlim
              exact EReal.neg_le_neg_iff.mp hlim
            exact hUlimζ.trans (huV.trans hVlim)
        · have hζQcl : ζ ∈ closure Q := closure_mono hGQ hζ.1
          have hzero := hboundary j T hT ζ hζQcl (Or.inr hball)
          have hUlim0 : Filter.limsup (fun y => (u j y : EReal)) (𝓝[G] ζ) ≤ 0 := by
            simpa [hzero] using hUlimζ
          exact hUlim0.trans hVnonneg
      exact ⟨hVfinite,hUfinite,hOrder⟩
    have hcmp := PParabolic.Dirichlet.Internal.Comparison.open_set_superparabolic_comparison_source
      hn p hpRange G hGopen hGbounded v (fun y => (u j y : EReal))
      hsuperG hsubG T hBoundary
    exact hcmp z hzG hzT

/-- The continuous-obstacle penalty paths lie below every pointwise majorant
and below the lower regularization of the pointwise reduction. -/
private theorem pen1g_step3_obstacle_potential_helper
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpRange :
      (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R : ℝ) (hR : 0 < R) (b c a : ℝ) (hbc : b < c) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hψbounds : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (hKψ : p.val < 2 → ∃ Kψ : NNReal,
      ∀ t : ℝ, LipschitzWith Kψ (fun x => ψ (x,t))) :
    ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val,
    ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R b,
    ∃ u : ℕ → PParabolic.Space n × ℝ → ℝ,
      (∀ j T (hT : b < T),
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
          hpE hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j T hT)) ∧
      (∀ j, ContinuousOn (u j) (PParabolic.Analysis.Comparison.continuationCylinder R b)) ∧
      (∀ j z, z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b →
        0 ≤ u j z ∧ u j z ≤ a) ∧
      (∀ j T (hT : b < T),
        ContinuousOn (u j) (closure (PParabolic.euclideanBall R) ×ˢ Icc b T) ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
          (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
            (PParabolic.FunctionSpaces.Evolution.HPath.interior (paths j T hT) t : PParabolic.Space n → ℝ))) ∧
      (∀ v ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p
          (PParabolic.Analysis.Comparison.continuationCylinder R b) ψ,
        ∀ j (z : PParabolic.Space n × ℝ), z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b →
          (u j z : EReal) ≤ v z) ∧
      (∀ j z, z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b →
        (u j z : EReal) ≤
          PParabolic.Analysis.Comparison.lowerRegularization (PParabolic.Analysis.Comparison.continuationCylinder R b)
            (PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Analysis.Comparison.continuationCylinder R b) ψ) z) ∧
      (∀ z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b,
        PParabolic.Analysis.Comparison.lowerRegularization (PParabolic.Analysis.Comparison.continuationCylinder R b)
          (PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Analysis.Comparison.continuationCylinder R b) ψ) z ≤
            (a : EReal)) := by
  have hsψΩ : tsupport ψ ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b := by
    intro z hz
    have hzQ := hsψ hz
    exact ⟨hzQ.1,hzQ.2.1⟩
  obtain ⟨U,hUcont,hUweak,hUrange,hUbottom,hUlateral,hUtrace,hUcontact,hUoff,
      hUsuper,hUmajor,hUreduce,_hUearly,_hUdecay⟩ :=
    PParabolic.Obstacle.Internal.Comparison.continuous_continuation_obstacle_source hn p hpRange
      R b a hR ha ψ hψ hcψ hsψΩ hψbounds
  obtain ⟨hpE,paths,u,hsol,hglobalCont,hbounds,hrep,hbelow⟩ :=
    continuous_penalty_energy_actual_below_pointwise_majorants_source
      hn p hpRange R hR b c a hbc ha ψ hψ hcψ hsψ hψbounds hKψ
  have hUmember : (fun y => (U y : EReal)) ∈
      PParabolic.Supersolutions.Comparison.pointwiseMajorants p (PParabolic.Analysis.Comparison.continuationCylinder R b) ψ := by
    refine ⟨hUsuper, ?_⟩
    intro y hy
    rcases hUrange y hy with ⟨h0,hUa,hψU⟩
    exact ⟨EReal.coe_le_coe_iff.mpr h0, EReal.coe_le_coe_iff.mpr hψU⟩
  refine ⟨hpE,paths,u,hsol,hglobalCont,hbounds,hrep,hbelow,?_,?_⟩
  · intro j z hz
    calc
      (u j z : EReal) ≤ (U z : EReal) := hbelow (fun y => (U y : EReal)) hUmember j z hz
      _ = PParabolic.Analysis.Comparison.lowerRegularization (PParabolic.Analysis.Comparison.continuationCylinder R b)
          (PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Analysis.Comparison.continuationCylinder R b) ψ) z :=
        (hUreduce z hz).2.symm
  · intro z hz
    calc
      PParabolic.Analysis.Comparison.lowerRegularization (PParabolic.Analysis.Comparison.continuationCylinder R b)
          (PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Analysis.Comparison.continuationCylinder R b) ψ) z =
          (U z : EReal) := (hUreduce z hz).2
      _ ≤ (a : EReal) := EReal.coe_le_coe_iff.mpr (hUrange z hz).2.1


end Wiener.Necessity
end

public section
open Set MeasureTheory Filter Wiener Wiener.Evolution Wiener.Evolution.Penalty Wiener.Comparison
open scoped Topology ENNReal NNReal
namespace Wiener.Necessity

private theorem pen1g_real_coe_sup_range {ι : Type*} [Nonempty ι] (f : ι → ℝ)
    (hb : BddAbove (range f)) :
    ((sSup (range f) : ℝ) : EReal) = ⨆ i, (f i : EReal) := by
  apply le_antisymm
  · apply le_of_not_gt
    intro h
    obtain ⟨c, hc, hc'⟩ := EReal.exists_between_coe_real h
    have hcle : sSup (range f) ≤ c := by
      apply csSup_le (range_nonempty f)
      rintro y ⟨i,rfl⟩
      exact EReal.coe_le_coe_iff.mp ((le_iSup (fun i => (f i : EReal)) i).trans hc.le)
    exact (not_lt_of_ge hcle) (EReal.coe_lt_coe_iff.mp hc')
  · exact iSup_le fun i => EReal.coe_le_coe_iff.mpr (le_csSup hb ⟨i,rfl⟩)

private theorem pen1g_superparabolic_congr_on {n : ℕ} {p : PParabolic.Exponent}
    {Ω : Set (PParabolic.Space n × ℝ)} {v w : PParabolic.Space n × ℝ → EReal}
    (hv : PParabolic.IsSuperparabolic p Ω v) (he : EqOn v w Ω) :
    PParabolic.IsSuperparabolic p Ω w := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    apply LowerSemicontinuousWithinAt.congr_of_eventuallyEq (hv.1 z hz) hz
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact he hy
  · intro z hz
    rw [← he hz]
    exact hv.2.1 z hz
  · apply hv.2.2.1.trans
    apply closure_mono
    rintro z ⟨hz,hfin⟩
    exact ⟨hz,he hz ▸ hfin⟩
  · intro a b s t hab hst hbox h hcont hpar hbd z hz
    rw [← he (hbox (subset_closure hz))]
    apply hv.2.2.2 a b s t hab hst hbox h hcont hpar ?_ z hz
    intro y hy
    rw [he (hbox (PParabolic.Supersolutions.Internal.Comparison.comparisonBoundary_subset_closure_box
      a b s t hst hy))]
    exact hbd y hy

/-- The energy and source-potential identities for the original continuous
penalty sequence, support bounds for the reaction measures, and the residual
estimate at its canonical supremum and source continuation obstacle. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.continuous_penalty_energy_obstacle_identification_source
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpRange :
      (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R : ℝ) (hR : 0 < R) (b c a : ℝ) (hbc : b < c) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hψbounds : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (hKψ : p.val < 2 → ∃ Kψ : NNReal,
      ∀ t : ℝ, LipschitzWith Kψ (fun x => ψ (x,t))) :
    let Ω := PParabolic.Analysis.Comparison.continuationCylinder R b
    ∃ u : ℕ → PParabolic.Space n × ℝ → ℝ, ∃ f : PParabolic.Space n × ℝ → ℝ,
      (∀ j, ContinuousOn (u j) Ω) ∧
      f = (fun z => sSup (range (fun j => u j z))) ∧
      (∀ j z, z ∈ Ω → 0 ≤ u j z ∧ u j z ≤ a) ∧
      (∀ z ∈ Ω, Monotone (fun j => u j z)) ∧
      (∀ z (hz : z ∈ Ω),
        PParabolic.essLiminf Ω f ⟨z, hz⟩ = (f z : EReal)) ∧
      (fun z => (f z : EReal)) ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω ψ ∧
      ∃ U : PParabolic.Space n × ℝ → ℝ,
        ContinuousOn U (closure (PParabolic.euclideanBall R) ×ˢ Ici b) ∧
        (∀ z ∈ Ω, f z = U z ∧ 0 ≤ U z ∧ U z ≤ a ∧ ψ z ≤ U z) ∧
      (∀ z ∈ Ω,
        PParabolic.Analysis.Comparison.lowerRegularization Ω (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ψ) z =
          (U z : EReal)) ∧
      (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ Ω →
        TendstoUniformlyOn (fun j z => u j z) f atTop K) ∧
        (∀ T : ℝ, b < T →
          ∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall R),
            MemLp w p.q (volume.restrict (Ioo b T)) ∧
            ∀ᵐ t ∂volume.restrict (Ioo b T),
              ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict (PParabolic.euclideanBall R)]
                fun x => f (x,t)) ∧
        ∃ B : ℝ, 0 ≤ B ∧
          (∀ j, ((j+1:ℕ):ℝ) *
            (∫ z, max (ψ z - u j z) 0
              ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1))) ≤ B) ∧
          (∀ j, (∫ z, ((j+1:ℕ):ℝ) * max (ψ z-u j z) 0
              ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1))) =
            ((j+1:ℕ):ℝ) * (∫ z, max (ψ z-u j z) 0
              ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1)))) ∧
          (∀ j, (∫ z, max (ψ z-u j z) 0
              ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1))) =
            ((∫ z, ((j+1:ℕ):ℝ) * max (ψ z-u j z) 0
              ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1))) /
              ((j+1:ℕ):ℝ))) ∧
          Tendsto (fun j => ∫ z, max (ψ z - u j z) 0
            ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1)))
            atTop (𝓝 0) ∧
          ∃ v : ℕ → PParabolic.Space n × ℝ → ℝ, ∃ G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          ∃ μ : Measure (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1)),
          ∃ ν : ℕ → Measure (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1)),
            (∀ j, v j =ᵐ[volume.restrict
              (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1))] u j) ∧
            (∀ᵐ z ∂volume.restrict
              (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1)),
              sSup (range (fun j => v j z)) = f z) ∧
            PParabolic.IsWeakSupersolution p
              (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1)) f ∧
            PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
              (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1)) f H ∧
            (∀ φ : PParabolic.Analysis.smoothTestSubmodule
                (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1)),
              Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p f H φ)
                (volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1))) ∧
              (∫ z in PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1),
                PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p f H φ z) =
                ∫ z : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1),
                  φ.val z.val ∂μ) ∧
            (∀ μ' : Measure (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1)),
              IsLocallyFiniteMeasure μ' → Measure.Regular μ' →
              (∃ H' : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
                PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
                  (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1)) f H' ∧
                ∀ φ : PParabolic.Analysis.smoothTestSubmodule
                    (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1)),
                  Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p f H' φ)
                    (volume.restrict
                      (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1))) ∧
                  (∫ z in PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1),
                    PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p f H' φ z) =
                    ∫ z : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1),
                      φ.val z.val ∂μ') → μ' = μ) ∧
            (∀ j, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
              (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1)) (u j) (G j)) ∧
            (∀ j, ∀ φ : PParabolic.Analysis.smoothTestSubmodule
                (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1)),
              (∫ z in PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1),
                PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (u j) (G j) φ z) =
                ∫ z : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1),
                  φ.val z.val ∂ν j) ∧
            (∀ j, ∀ φ : PParabolic.Analysis.smoothTestSubmodule
                (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1)),
              (∫ z, ((j+1:ℕ):ℝ) * max (ψ z-u j z) 0 * φ.val z
                ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1))) =
              ∫ z : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1),
                φ.val z.val ∂ν j) ∧
            (∀ j, (ν j).support ⊆ {z : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1) |
              z.val ∈ tsupport ψ}) ∧
            μ.support ⊆ {z : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1) |
              z.val ∈ tsupport ψ} ∧
            (∀ φ : PParabolic.Analysis.smoothTestSubmodule
                (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1)),
              Tendsto (fun j => ∫ z : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1),
                φ.val z.val ∂ν j) atTop
                (𝓝 (∫ z : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1),
                  φ.val z.val ∂μ))) ∧
            μ {z : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1) |
              z.val ∉ tsupport ψ} = 0 ∧
            Tendsto (fun j => (ν j) Set.univ) atTop (𝓝 (μ Set.univ)) ∧
            μ {z : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1) |
              z.val ∈ tsupport ψ} = μ Set.univ ∧
            (∀ j, ENNReal.ofReal (∫ z,
              ((j+1:ℕ):ℝ) * max (ψ z-u j z) 0
                ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1))) =
              (ν j) Set.univ) ∧
            Tendsto (fun j => ENNReal.ofReal (∫ z,
              ((j+1:ℕ):ℝ) * max (ψ z-u j z) 0
                ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1))))
              atTop (𝓝 (μ {z : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1) |
                z.val ∈ tsupport ψ})) ∧
            (∃ χ : PParabolic.Analysis.smoothTestSubmodule
                (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1)),
              (∀ z, χ.val z ∈ Icc 0 1) ∧
              (∀ᶠ z in 𝓝ˢ (Subtype.val ''
                {z : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1) |
                  z.val ∈ tsupport ψ}), χ.val z = 1) ∧
              (∀ j, ENNReal.ofReal (∫ z : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1),
                χ.val z.val ∂ν j) = (ν j) Set.univ) ∧
              ENNReal.ofReal (∫ z : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1),
                χ.val z.val ∂μ) = μ Set.univ) ∧
            (∀ φ : PParabolic.Analysis.smoothTestSubmodule
                (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1)),
              (∀ z ∈ {z : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1) |
                z.val ∈ tsupport ψ}, φ.val z.val = 0) →
              ∫ z : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1),
                φ.val z.val ∂μ = 0) ∧
            Tendsto (fun j => ∫ z,
              ((j+1:ℕ):ℝ) * max (ψ z-u j z) 0
                ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1)))
              atTop (𝓝 ((μ {z : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1) |
                z.val ∈ tsupport ψ}).toReal)) ∧
            (∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val,
             ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R b,
              (∀ j S (hS : b < S),
                PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
                  hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j S hS)) ∧
              (∀ j S (hS : b < S),
                ContinuousOn (u j) (closure (PParabolic.euclideanBall R) ×ˢ Icc b S) ∧
                (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S,
                  (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
                    (PParabolic.FunctionSpaces.Evolution.HPath.interior (paths j S hS) t : PParabolic.Space n → ℝ)))) := by
  classical
  dsimp only
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder R b
  let T : ℝ := c + 1
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T
  have hT : b < T := by dsimp [T]; linarith
  have hcT : c < T := by dsimp [T]; linarith
  have hQopen : IsOpen Q := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
  have hQΩ : Q ⊆ Ω := by intro z hz; exact ⟨hz.1,hz.2.1⟩
  have hsψT : tsupport ψ ⊆ Q := by
    intro z hz
    have hz' := hsψ hz
    exact ⟨hz'.1,hz'.2.1,hz'.2.2.trans hcT⟩
  have hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val := by
    rcases hpRange with h | h
    · exact h.1
    · have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hd : 0 < (n : ℝ) + 1 := by positivity
      have hcritical : 2 * (n : ℝ) / ((n : ℝ) + 1) < 2 := by
        apply (div_lt_iff₀ hd).2
        nlinarith
      exact hcritical.trans h
  obtain ⟨hpS,pathsS,hsolS,u,hcontS,hweakS,hboundsS,hmonoS,hrepS,
      Usup,hUsupEq,hUsupLsc,hUsupRange,hUsupSuper,_hindex⟩ :=
    PParabolic.Capacity.Internal.Necessity.continuous_penalty_original_sequence_common_index_source
      hn p hpRange R hR b c a hbc ha ψ hψ hcψ hsψ hψbounds hKψ
  let f : PParabolic.Space n × ℝ → ℝ := fun z => sSup (range (fun j => u j z))
  have hfBound (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) : BddAbove (range (fun j => u j z)) := by
    refine ⟨a, ?_⟩
    rintro y ⟨j,rfl⟩
    exact (hboundsS j z hz).2
  have hfRange (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) : 0 ≤ f z ∧ f z ≤ a := by
    constructor
    · exact (hboundsS 0 z hz).1.trans (le_csSup (hfBound z hz) ⟨0,rfl⟩)
    · exact csSup_le (range_nonempty _) (by
        rintro y ⟨j,rfl⟩
        exact (hboundsS j z hz).2)
  have hSupEq (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) : (f z : EReal) = Usup z := by
    rw [hUsupEq]
    exact Wiener.Necessity.pen1g_real_coe_sup_range (fun j => u j z) (hfBound z hz)
  have hSuperF : PParabolic.IsSuperparabolic p Ω (fun z => (f z : EReal)) :=
    Wiener.Necessity.pen1g_superparabolic_congr_on hUsupSuper (fun z hz => by
      rw [hSupEq z hz])
  have hΩopen : IsOpen Ω := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi
  have hfBounded : ∃ M : ℝ, ∀ z ∈ Ω, |f z| ≤ M := by
    refine ⟨a, ?_⟩
    intro z hz
    rw [abs_of_nonneg (hfRange z hz).1]
    exact (hfRange z hz).2
  have hCanonical : ∀ z (hz : z ∈ Ω),
      PParabolic.essLiminf Ω f ⟨z, hz⟩ = (f z : EReal) := by
    obtain ⟨_hweakCanonical,hcanonical⟩ :=
      (PParabolic.Perron.Internal.Comparison.bounded_canonical_bridge_source hn p hpRange Ω hΩopen).1
        f hSuperF hfBounded
    intro z hz
    exact hcanonical ⟨z,hz⟩
  obtain ⟨U,hUcont,hUweak,hUrange,_hUbottom,_hUlateral,hUtrace,
      _hUcontact,_hUoff,_hUsuper,hUmin,hUred,_hUearly,_hUdecay⟩ :=
    PParabolic.Obstacle.Internal.Comparison.continuous_continuation_obstacle_source hn p hpRange
      R b a hR ha ψ hψ hcψ (hsψT.trans hQΩ) hψbounds
  obtain ⟨hpE,pathsStep,uStep,hsolStep,hcontStep,hboundsStep,hrepStep,
      hbelowStep,hPupper⟩ :=
    Wiener.Necessity.pen1g_step3_obstacle_potential_helper
      hn p hpRange R hR b c a hbc ha ψ hψ hcψ hsψ hψbounds hKψ
  have hpathsEq (j : ℕ) (S : ℝ) (hS : b < S) :
      pathsStep j S hS = pathsS j S hS := by
    have hpEq : hpE = hpS := Subsingleton.elim _ _
    have hstep := hsolStep j S hS
    rw [hpEq] at hstep
    exact PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution.eq hpS hS
      (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_bounded_reaction (D := PParabolic.euclideanBall R) (b := b) (T := S)
        (j+1) a ha ψ hψ hψbounds) hstep (hsolS j S hS)
  have huStepEq (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) : uStep j z = u j z := by
    let S : ℝ := max (c+1) (z.2+1)
    have hS : b < S := by
      dsimp [S]
      exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hzQ : z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b S := by
      refine ⟨hz.1,hz.2,?_⟩
      dsimp [S]
      exact lt_of_lt_of_le (lt_add_one z.2) (le_max_right _ _)
    have hsec : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S,
        (fun x => uStep j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
          fun x => u j (x,t.val) := by
      filter_upwards [(hrepStep j S hS).2,(hrepS j S hS).2] with t hs ht
      have hp := congrArg (fun P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b S => P.interior t)
        (hpathsEq j S hS)
      have hpaths :
          ((pathsStep j S hS).interior t : PParabolic.Space n → ℝ) =
            ((pathsS j S hS).interior t : PParabolic.Space n → ℝ) :=
        congrArg (fun P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b S =>
          (P.interior t : PParabolic.Space n → ℝ)) (hpathsEq j S hS)
      filter_upwards [hs,ht] with x hx hy
      exact hx.trans ((congrFun hpaths x).trans hy.symm)
    have hEqClosure := Wiener.Necessity.pen1g_section_eq_implies_pointwise_on_closure
      (PParabolic.euclideanBall R) (PParabolic.Analysis.isOpen_euclideanBall R) b S hS (uStep j) (u j)
      (hrepStep j S hS).1 (hrepS j S hS).1 hsec
    have hval := hEqClosure (subset_closure hzQ)
    exact hval
  have hbelowSeq (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      (u j z : EReal) ≤ PParabolic.Analysis.Comparison.lowerRegularization Ω
        (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ψ) z := by
    rw [← huStepEq j z hz]
    exact hPupper.1 j z hz
  have hfLEP (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      (f z : EReal) ≤ PParabolic.Analysis.Comparison.lowerRegularization Ω
        (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ψ) z := by
    have hsup : (f z : EReal) = ⨆ j, (u j z : EReal) :=
      Wiener.Necessity.pen1g_real_coe_sup_range (fun j => u j z) (hfBound z hz)
    rw [hsup]
    exact iSup_le fun j => hbelowSeq j z hz
  have hQvolumeFinite : Bornology.IsBounded Q := by
    change Bornology.IsBounded (PParabolic.euclideanBall R ×ˢ Ioo b T)
    exact (PParabolic.Analysis.isBounded_euclideanBall R).prod (Metric.isBounded_Ioo b T)
  let : IsFiniteMeasure (volume.restrict Q) :=
    isFiniteMeasure_restrict.mpr hQvolumeFinite.measure_lt_top.ne
  obtain ⟨hpE8,pathsE,v,G,H,μQ,ν,hsolE,hrawE,hshareE,hboundsE,hmonoE,hlimE,
      hRawLimit,hμloc,hμreg,hνreg,hμrep,hνrep,hνlim,hνsupp,hμsupp,hsourceE⟩ :=
    PParabolic.Capacity.Internal.Evolution.Penalty.continuous_penalty_e8_supported_horizon
      n hn p hpc R hR b c hbc a ha ψ hψ hcψ hsψ hψbounds T hT hcT
  obtain ⟨B,hB,hBudget⟩ := PParabolic.Capacity.Internal.Evolution.Penalty.e8_penalty_uniform_residual_budget_source
    Q hQopen a ψ hcψ hsψT v G hrawE hboundsE ν hνreg hνrep hsourceE
  have hpathEq (j : ℕ) : pathsE j = pathsS j T hT := by
    have hpe : hpE8 = hpS := Subsingleton.elim _ _
    have hsolS' := hsolS j T hT
    rw [← hpe] at hsolS'
    exact (PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution.eq hpE8 hT
      (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_bounded_reaction (D := PParabolic.euclideanBall R) (b := b) (T := T)
        (j+1) a ha ψ hψ hψbounds) (hsolE j) hsolS')
  have hQclosed : Q ⊆ closure (PParabolic.euclideanBall R) ×ˢ Icc b T := by
    intro z hz
    exact ⟨subset_closure hz.1,hz.2.1.le,hz.2.2.le⟩
  have hrawEqActual (j : ℕ) : v j =ᵐ[volume.restrict Q] u j := by
    have hrawMeas : AEStronglyMeasurable (v j) (volume.restrict Q) := (hrawE j).1.1
    have huMeas : AEStronglyMeasurable (u j) (volume.restrict Q) :=
      ((hrepS j T hT).1.mono hQclosed).aestronglyMeasurable hQopen.measurableSet
    have hsections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
          fun x => u j (x,t.val) := by
      filter_upwards [hshareE j,(hrepS j T hT).2] with t hv hu
      have hpath := congrArg (fun P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T => P.interior t)
        (hpathEq j)
      filter_upwards [hv,hu] with x hx hy
      have hpaths :
          ((pathsE j).interior t : PParabolic.Space n → ℝ) =
            ((pathsS j T hT).interior t : PParabolic.Space n → ℝ) :=
        congrArg (fun P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T =>
          (P.interior t : PParabolic.Space n → ℝ)) (hpathEq j)
      exact hx.trans ((congrFun hpaths x).trans hy.symm)
    exact Wiener.Necessity.pen1f_ae_cylinder_eq_of_sections (PParabolic.euclideanBall R) b T (v j) (u j)
      hrawMeas huMeas hsections
  have hrawEqActualAll : ∀ᵐ z ∂volume.restrict Q, ∀ j, v j z = u j z := by
    rw [ae_all_iff]
    exact hrawEqActual
  let L : PParabolic.Space n × ℝ → ℝ := fun z => sSup (range (fun j => v j z))
  have hLActual : L =ᵐ[volume.restrict Q] f := by
    filter_upwards [hrawEqActualAll] with z hz
    have hrange : range (fun j => v j z) = range (fun j => u j z) := by
      ext y
      constructor
      · rintro ⟨j,rfl⟩
        exact ⟨j,(hz j).symm⟩
      · rintro ⟨j,rfl⟩
        exact ⟨j,hz j⟩
    exact congrArg sSup hrange
  obtain ⟨HBound,hRawBound,_hBoundCompact,μBound,νBound,
      hμBoundLoc,hμBoundReg,hνBoundReg,hμBoundRep,hνBoundRep,hνBoundLim,hBoundMass⟩ :=
    PParabolic.Regularity.Internal.Legacy.LocalEnergy.Weak.bounded_supersolution_limit_source hn p Q hQopen a v G L
      hrawE hboundsE hlimE
  let rj : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z => max (ψ z-v j z) 0
  let rlim : PParabolic.Space n × ℝ → ℝ := fun z => max (ψ z-L z) 0
  have hrjMeas (j : ℕ) : AEStronglyMeasurable (rj j) (volume.restrict Q) := by
    exact ((hψ.aemeasurable.sub (hrawE j).1.1.aemeasurable).max aemeasurable_const).aestronglyMeasurable
  have hrjInt (j : ℕ) : Integrable (rj j) (volume.restrict Q) := by
    apply memLp_one_iff_integrable.mp
    apply MemLp.of_bound (hrjMeas j) a
    filter_upwards [hboundsE j] with z hz
    rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
    change max (ψ z-v j z) 0 ≤ a
    exact max_le (by linarith [(hψbounds z).2,hz.1]) ha
  have hLMeas : AEStronglyMeasurable L (volume.restrict Q) :=
    (hRawLimit.1.1)
  have hrlimMeas : AEStronglyMeasurable rlim (volume.restrict Q) := by
    exact ((hψ.aemeasurable.sub hLMeas.aemeasurable).max aemeasurable_const).aestronglyMeasurable
  have hrlimFatouPoint : ∀ᵐ z ∂volume.restrict Q,
      liminf (fun j => ENNReal.ofReal (rj j z)) atTop = ENNReal.ofReal (rlim z) := by
    filter_upwards [hlimE] with z hz
    have hcont : ContinuousAt (fun x : ℝ => max (ψ z-x) 0) (L z) := by fun_prop
    have hreal := hcont.tendsto.comp hz
    have henn := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
    exact henn.liminf_eq
  have hlinBound (j : ℕ) :
      (∫⁻ z, ENNReal.ofReal (rj j z) ∂volume.restrict Q) ≤
        ENNReal.ofReal (B/((j+1:ℕ):ℝ)) := by
    have hden : 0 < ((j+1:ℕ):ℝ) := by positivity
    have hreal : (∫ z, rj j z ∂volume.restrict Q) ≤ B/((j+1:ℕ):ℝ) := by
      apply (le_div_iff₀ hden).2
      nlinarith [hBudget j]
    calc
      _ = ENNReal.ofReal (∫ z, rj j z ∂volume.restrict Q) :=
        (ofReal_integral_eq_lintegral_ofReal (hrjInt j)
          (Eventually.of_forall fun _ => le_max_right _ _)).symm
      _ ≤ ENNReal.ofReal (B/((j+1:ℕ):ℝ)) := ENNReal.ofReal_le_ofReal hreal
  have hrealZero : Tendsto (fun j : ℕ => B/((j+1:ℕ):ℝ)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun j : ℕ => (((j:ℝ)+1))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop : Tendsto (fun j : ℕ => (j:ℝ)) atTop atTop).atTop_add
          tendsto_const_nhds)
    simpa only [Nat.cast_add,Nat.cast_one,div_eq_mul_inv,mul_zero] using
      tendsto_const_nhds.mul hinv
  have hlinZero : Tendsto
      (fun j => ∫⁻ z, ENNReal.ofReal (rj j z) ∂volume.restrict Q) atTop (𝓝 0) := by
    have hupper : Tendsto (fun j => ENNReal.ofReal (B/((j+1:ℕ):ℝ))) atTop (𝓝 0) := by
      have hupper' : Tendsto
          (ENNReal.ofReal ∘ fun j : ℕ => B/((j+1:ℕ):ℝ)) atTop (𝓝 (ENNReal.ofReal 0)) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp hrealZero
      have hfun : (fun j : ℕ => ENNReal.ofReal (B/((j+1:ℕ):ℝ))) =
          ENNReal.ofReal ∘ fun j : ℕ => B/((j+1:ℕ):ℝ) := by funext j; rfl
      rw [hfun]
      simpa only [ENNReal.ofReal_zero] using hupper'
    have hlow : (fun _ : ℕ => (0:ℝ≥0∞)) ≤
        (fun j => ∫⁻ z, ENNReal.ofReal (rj j z) ∂volume.restrict Q) := fun _ => bot_le
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper hlow hlinBound
  have hFatou : (∫⁻ z, ENNReal.ofReal (rlim z) ∂volume.restrict Q) ≤
      liminf (fun j => ∫⁻ z, ENNReal.ofReal (rj j z) ∂volume.restrict Q) atTop := by
    calc
      _ = ∫⁻ z, liminf (fun j => ENNReal.ofReal (rj j z)) atTop ∂volume.restrict Q := by
        apply lintegral_congr_ae
        filter_upwards [hrlimFatouPoint] with z hz
        exact hz.symm
      _ ≤ _ := lintegral_liminf_le'
        (fun j => (hrjMeas j).aemeasurable.ennreal_ofReal)
  have hrlimLIntegral : (∫⁻ z, ENNReal.ofReal (rlim z) ∂volume.restrict Q) = 0 := by
    exact le_antisymm (hFatou.trans_eq hlinZero.liminf_eq)
      (show (0:ENNReal) ≤ ∫⁻ z, ENNReal.ofReal (rlim z) ∂volume.restrict Q from bot_le)
  have hrlimZero : rlim =ᵐ[volume.restrict Q] 0 := by
    have hnorm : (∫⁻ z, ‖rlim z‖ₑ ∂volume.restrict Q) = 0 := by
      calc
        _ = ∫⁻ z, ENNReal.ofReal |rlim z| ∂volume.restrict Q := by
          apply lintegral_congr_ae
          exact ae_of_all _ (fun z => Real.enorm_eq_ofReal_abs (rlim z))
        _ = ∫⁻ z, ENNReal.ofReal (rlim z) ∂volume.restrict Q := by
          apply lintegral_congr_ae
          filter_upwards [] with z
          rw [abs_of_nonneg (le_max_right _ _)]
        _ = 0 := hrlimLIntegral
    have hnormAE := (lintegral_eq_zero_iff' hrlimMeas.enorm).mp hnorm
    filter_upwards [hnormAE] with z hz
    simpa [Real.enorm_eq_ofReal_abs] using hz
  have hcontactAE : ∀ᵐ z ∂volume.restrict Q, ψ z ≤ L z := by
    filter_upwards [hrlimZero] with z hz
    have hzero : max (ψ z-L z) 0 = 0 := by
      have hz' : rlim z = 0 := by simpa using hz
      simpa only [rlim] using hz'
    have hle : ψ z-L z ≤ 0 := by
      have hh := le_max_left (ψ z-L z) 0
      rw [hzero] at hh
      exact hh
    linarith
  have hcontactActual : ∀ᵐ z ∂volume.restrict Q, ψ z ≤ f z := by
    filter_upwards [hcontactAE,hLActual] with z hz hfz
    rw [← hfz]
    exact hz
  have hQcontact : ∀ z ∈ Q, ψ z ≤ f z := by
    intro z hz
    have hrestrict : ∀ᵐ y ∂(volume.restrict Ω).restrict Q, ψ y ≤ f y := by
      rw [Measure.restrict_restrict_of_subset hQΩ]
      exact hcontactActual
    have hcanon := PParabolic.Analysis.LocalEnergy.Singular.Lower.continuous_lower_le_essLiminf
      Ω f ψ ⟨z,hQΩ hz⟩ Q (hQopen.mem_nhds hz) hψ.continuousAt hrestrict
    have hcan := hCanonical z (hQΩ hz)
    have hle : (ψ z : EReal) ≤ (f z : EReal) := by simpa only [hcan] using hcanon
    exact EReal.coe_le_coe_iff.mp hle
  have hcontact (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) : ψ z ≤ f z := by
    by_cases hzQ : z ∈ Q
    · exact hQcontact z hzQ
    · have hnot : z ∉ tsupport ψ := fun hs => hzQ (hsψT hs)
      rw [image_eq_zero_of_notMem_tsupport hnot]
      exact (hfRange z hz).1
  have hfMajor : (fun z => (f z : EReal)) ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω ψ := by
    refine ⟨hSuperF,?_⟩
    intro z hz
    exact ⟨EReal.coe_le_coe_iff.mpr (hfRange z hz).1,
      EReal.coe_le_coe_iff.mpr (hcontact z hz)⟩
  have hUminF (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) : (U z : EReal) ≤ (f z : EReal) :=
    hUmin (fun z => (f z : EReal)) hfMajor z hz
  have hfLEP (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      (f z : EReal) ≤ PParabolic.Analysis.Comparison.lowerRegularization Ω
        (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ψ) z := by
    have hsup : (f z : EReal) = ⨆ j, (u j z : EReal) :=
      Wiener.Necessity.pen1g_real_coe_sup_range (fun j => u j z) (hfBound z hz)
    rw [hsup]
    exact iSup_le fun j => hbelowSeq j z hz
  have hfLEU (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) : (f z : EReal) ≤ (U z : EReal) := by
    have hP := hfLEP z hz
    rw [(hUred z hz).2] at hP
    exact hP
  have hUeqF (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) : f z = U z := by
    apply EReal.coe_injective
    exact le_antisymm (hfLEU z hz) (hUminF z hz)
  have hUcontΩ : ContinuousOn U Ω := hUcont.mono (by
    intro z hz
    change z.1 ∈ PParabolic.euclideanBall R ∧ b < z.2 at hz
    exact ⟨subset_closure hz.1,le_of_lt hz.2⟩)
  have hfcontΩ : ContinuousOn f Ω := by
    apply ContinuousOn.congr (f := U) hUcontΩ
    intro z hz
    exact hUeqF z hz
  have hDini (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
      TendstoUniformlyOn (fun j z => u j z) f atTop K := by
    let F : ℕ → K → ℝ := fun j => K.domRestrict (u j)
    let g : K → ℝ := K.domRestrict f
    have hFcont (j : ℕ) : Continuous (F j) := by
      change Continuous (K.domRestrict (u j))
      exact continuousOn_iff_continuous_domRestrict.mp ((hcontS j).mono hKΩ)
    have hgcont : Continuous g := by
      change Continuous (K.domRestrict f)
      exact continuousOn_iff_continuous_domRestrict.mp (hfcontΩ.mono hKΩ)
    have hFmono : Monotone F := by
      intro i j hij z
      change u i z.val ≤ u j z.val
      exact (hmonoS z.val (hKΩ z.property)) hij
    have hFpoint (z : K) : Tendsto (fun j => F j z) atTop (𝓝 (g z)) := by
      change Tendsto (fun j => u j z.val) atTop (𝓝 (sSup (range (fun j => u j z.val))))
      exact tendsto_atTop_ciSup (hmonoS z.val (hKΩ z.property))
        (hfBound z.val (hKΩ z.property))
    have huniform := @PParabolic.FunctionSpaces.Internal.tendstoUniformly_of_monotone_or_antitone K
      (inferInstance : TopologicalSpace K) (isCompact_iff_compactSpace.mp hK)
      F g hFcont (Or.inl hFmono) hgcont hFpoint
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.mp huniform ε hε] with j hj
    intro z hz
    exact hj ⟨z,hz⟩
  have hTraceF (S : ℝ) (hS : b < S) :
      ∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall R),
        MemLp w p.q (volume.restrict (Ioo b S)) ∧
        ∀ᵐ t ∂volume.restrict (Ioo b S),
          ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict (PParabolic.euclideanBall R)]
            fun x => f (x,t) := by
    obtain ⟨w,hw,hshare⟩ := hUtrace S hS
    refine ⟨w,hw,?_⟩
    filter_upwards [hshare,ae_restrict_mem isOpen_Ioo.measurableSet] with t ht htI
    filter_upwards [ht,ae_restrict_mem (PParabolic.Analysis.isOpen_euclideanBall R).measurableSet] with x hx hxB
    have hz : (x,t) ∈ Ω := ⟨hxB,htI.1⟩
    exact hx.trans (congrArg (fun q : ℝ => q) (hUeqF (x,t) hz)).symm
  have hDefectTendsto : Tendsto
      (fun j => ∫ z, max (ψ z-u j z) 0 ∂volume.restrict Q) atTop (𝓝 0) := by
    have hBoundActual (j : ℕ) :
        (∫ z, max (ψ z-u j z) 0 ∂volume.restrict Q) ≤ B/((j+1:ℕ):ℝ) := by
      have hAE := hrawEqActual j
      have hInt :
          (∫ z, max (ψ z-u j z) 0 ∂volume.restrict Q) =
            ∫ z, max (ψ z-v j z) 0 ∂volume.restrict Q := by
        apply integral_congr_ae
        filter_upwards [hAE] with z hz
        rw [hz]
      have hden : 0 < ((j+1:ℕ):ℝ) := by positivity
      have hle := hBudget j
      rw [← hInt] at hle
      exact (le_div_iff₀ hden).2 (by nlinarith)
    have hupper : Tendsto (fun j : ℕ => B/((j+1:ℕ):ℝ)) atTop (𝓝 0) := hrealZero
    have hlow : (fun _ : ℕ => (0:ℝ)) ≤
        (fun j => ∫ z, max (ψ z-u j z) 0 ∂volume.restrict Q) :=
      fun j => integral_nonneg (fun z => le_max_right _ _)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper hlow hBoundActual
  have hOutDefectBound (j : ℕ) :
      ((j+1:ℕ):ℝ) *
        (∫ z, max (ψ z-u j z) 0 ∂volume.restrict Q) ≤ B := by
    have hAE := hrawEqActual j
    have hInt :
        (∫ z, max (ψ z-u j z) 0 ∂volume.restrict Q) =
          ∫ z, max (ψ z-v j z) 0 ∂volume.restrict Q := by
      apply integral_congr_ae
      filter_upwards [hAE] with z hz
      rw [hz]
    rw [hInt]
    exact hBudget j
  have hReactionMassIdentity (j : ℕ) :
      (∫ z, ((j+1:ℕ):ℝ) * max (ψ z-u j z) 0
        ∂volume.restrict Q) =
        ((j+1:ℕ):ℝ) * (∫ z, max (ψ z-u j z) 0
          ∂volume.restrict Q) := by
    rw [integral_const_mul]
  have hDefectMassFormula (j : ℕ) :
      (∫ z, max (ψ z-u j z) 0 ∂volume.restrict Q) =
        ((∫ z, ((j+1:ℕ):ℝ) * max (ψ z-u j z) 0
          ∂volume.restrict Q) / ((j+1:ℕ):ℝ)) := by
    apply (eq_div_iff (by positivity : ((j+1:ℕ):ℝ) ≠ 0)).2
    calc
      (∫ z, max (ψ z-u j z) 0 ∂volume.restrict Q) * ((j+1:ℕ):ℝ) =
          ((j+1:ℕ):ℝ) * (∫ z, max (ψ z-u j z) 0 ∂volume.restrict Q) := by ring
      _ = ∫ z, ((j+1:ℕ):ℝ) * max (ψ z-u j z) 0 ∂volume.restrict Q :=
        (hReactionMassIdentity j).symm
  have hRawWeak : PParabolic.IsWeakSupersolution p Q L :=
    (PParabolic.IsWeakSupersolutionWith.Internal.toOpenSupersolution (hu := hRawLimit))
  have hWeakF : PParabolic.IsWeakSupersolution p Q f :=
    PParabolic.IsWeakSupersolution.congr_ae_open p Q hQopen L f hRawWeak hLActual
  have hEnergyF : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Q f H :=
    Wiener.Necessity.pen1g_raw_energy_congr_ae hRawLimit.1 hLActual
  have hμrepF (φ : PParabolic.Analysis.smoothTestSubmodule Q) :
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p f H φ) (volume.restrict Q) ∧
      (∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p f H φ z) =
        ∫ z : Q, φ.val z.val ∂μQ := by
    refine ⟨PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen.integrable_weakIntegrand
      hQopen hEnergyF φ, ?_⟩
    have hAE : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p f H φ =ᵐ[volume.restrict Q]
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p L H φ := by
      filter_upwards [hLActual] with z hz
      simp [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, hz.symm]
    calc
      (∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p f H φ z) =
          ∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p L H φ z := integral_congr_ae hAE
      _ = ∫ z : Q, φ.val z.val ∂μQ := (hμrep φ).2.2
  obtain ⟨ρ,_hρ,hρunique⟩ :=
    PParabolic.existsUnique_rieszMeasure p Q hQopen f hWeakF
  have hμQSpec : IsLocallyFiniteMeasure μQ ∧ Measure.Regular μQ ∧
      ∃ J : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q f J ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p f J φ) (volume.restrict Q) ∧
          (∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p f J φ z) =
            ∫ z : Q, φ.val z.val ∂μQ := by
    refine ⟨hμloc,hμreg,H,hEnergyF.coherent,?_⟩
    exact hμrepF
  have hμUnique : ∀ μ' : Measure Q, IsLocallyFiniteMeasure μ' →
      Measure.Regular μ' →
      (∃ J : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q f J ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p f J φ) (volume.restrict Q) ∧
          (∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p f J φ z) =
            ∫ z : Q, φ.val z.val ∂μ') → μ' = μQ := by
    intro μ' hloc hreg hrep'
    have hμρ : μQ = ρ := hρunique μQ hμQSpec
    exact (hρunique μ' ⟨hloc,hreg,hrep'⟩).trans hμρ.symm
  have hνrepActual (j : ℕ) (φ : PParabolic.Analysis.smoothTestSubmodule Q) :
      (∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (u j) (G j) φ z) =
        ∫ z : Q, φ.val z.val ∂ν j := by
    have hAE : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (u j) (G j) φ =ᵐ[volume.restrict Q]
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (v j) (G j) φ := by
      filter_upwards [hrawEqActual j] with z hz
      simp [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, hz.symm]
    calc
      (∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (u j) (G j) φ z) =
          ∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (v j) (G j) φ z :=
            integral_congr_ae hAE
      _ = ∫ z : Q, φ.val z.val ∂ν j := (hνrep j φ).2.2
  have hCoherentActual (j : ℕ) :
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q (u j) (G j) :=
    (Wiener.Necessity.pen1g_raw_energy_congr_ae (hrawE j).1 (hrawEqActual j)).hasCoherentSpatialGradient
  have hsourceEquationActual (j : ℕ) (φ : PParabolic.Analysis.smoothTestSubmodule Q) :
      (∫ z, ((j+1:ℕ):ℝ) * max (ψ z-u j z) 0 * φ.val z
        ∂volume.restrict Q) = ∫ z : Q, φ.val z.val ∂ν j := by
    have hsourceAE :
        (fun z => ((j+1:ℕ):ℝ) * max (ψ z-u j z) 0 * φ.val z) =ᵐ[volume.restrict Q]
          (fun z => ((j+1:ℕ):ℝ) * max (ψ z-max (v j z) 0) 0 * φ.val z) := by
      filter_upwards [hrawEqActual j,ae_restrict_mem hQopen.measurableSet]
        with z hzEq hzQ
      have huNonneg := (hboundsS j z (hQΩ hzQ)).1
      rw [hzEq, max_eq_left huNonneg]
    calc
      _ = ∫ z, ((j+1:ℕ):ℝ) * max (ψ z-max (v j z) 0) 0 * φ.val z
          ∂volume.restrict Q := integral_congr_ae hsourceAE
      _ = ∫ z : Q, φ.val z.val ∂ν j := hsourceE j φ
  have hμBoundSpec : IsLocallyFiniteMeasure μBound ∧ Measure.Regular μBound ∧
      ∃ J : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q L J ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p L J φ) (volume.restrict Q) ∧
          (∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p L J φ z) =
            ∫ z : Q, φ.val z.val ∂μBound := by
    refine ⟨hμBoundLoc,hμBoundReg,HBound,hRawBound.1.coherent,?_⟩
    intro φ
    exact ⟨(hμBoundRep φ).1,(hμBoundRep φ).2.2⟩
  have hμESpec : IsLocallyFiniteMeasure μQ ∧ Measure.Regular μQ ∧
      ∃ J : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q L J ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p L J φ) (volume.restrict Q) ∧
          (∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p L J φ z) =
            ∫ z : Q, φ.val z.val ∂μQ := by
    refine ⟨hμloc,hμreg,H,hRawLimit.1.coherent,?_⟩
    intro φ
    exact ⟨(hμrep φ).1,(hμrep φ).2.2⟩
  have hμBoundEq : μBound = μQ := by
    obtain ⟨ρ,_hρ,hρunique⟩ :=
      PParabolic.existsUnique_rieszMeasure p Q hQopen L (PParabolic.IsWeakSupersolutionWith.Internal.toOpenSupersolution (hu := hRawBound))
    exact (hρunique μBound hμBoundSpec).trans (hρunique μQ hμESpec).symm
  have hνBoundEq (j : ℕ) : νBound j = ν j := by
    obtain ⟨ρ,_hρ,hρunique⟩ :=
      PParabolic.existsUnique_rieszMeasure p Q hQopen (v j)
        ((PParabolic.IsWeakSupersolutionWith.Internal.toOpenSupersolution (hu := (hrawE j))))
    have hνBoundSpec : IsLocallyFiniteMeasure (νBound j) ∧
        Measure.Regular (νBound j) ∧
        ∃ J : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q (v j) J ∧
          ∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (v j) J φ)
              (volume.restrict Q) ∧
            (∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (v j) J φ z) =
              ∫ z : Q, φ.val z.val ∂νBound j := by
      refine ⟨(hνBoundReg j).1,(hνBoundReg j).2,G j,(hrawE j).1.coherent,?_⟩
      intro φ
      exact ⟨(hνBoundRep j φ).1,(hνBoundRep j φ).2.2⟩
    have hνESpec : IsLocallyFiniteMeasure (ν j) ∧ Measure.Regular (ν j) ∧
        ∃ J : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q (v j) J ∧
          ∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (v j) J φ)
              (volume.restrict Q) ∧
            (∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (v j) J φ z) =
              ∫ z : Q, φ.val z.val ∂ν j := by
      refine ⟨(hνreg j).1,(hνreg j).2,G j,(hrawE j).1.coherent,?_⟩
      intro φ
      exact ⟨(hνrep j φ).1,(hνrep j φ).2.2⟩
    exact (hρunique (νBound j) hνBoundSpec).trans
      (hρunique (ν j) hνESpec).symm
  have hνlimBound (φ : PParabolic.Analysis.smoothTestSubmodule Q) :
      Tendsto (fun j => ∫ z : Q, φ.val z.val ∂ν j) atTop
        (𝓝 (∫ z : Q, φ.val z.val ∂μQ)) := by
    have hSeq : (fun j => ∫ z : Q, φ.val z.val ∂ν j) =
        fun j => ∫ z : Q, φ.val z.val ∂νBound j := by
      funext j
      rw [hνBoundEq j]
    have hLim : (∫ z : Q, φ.val z.val ∂μQ) =
        (∫ z : Q, φ.val z.val ∂μBound) := by rw [hμBoundEq]
    rw [hSeq,hLim]
    exact hνBoundLim φ
  let S : Set Q := {z | z.val ∈ tsupport ψ}
  let embedS : tsupport ψ → Q := fun z => ⟨z.val,hsψT z.property⟩
  have hembedS : Continuous embedS := continuous_subtype_val.subtype_mk _
  let : CompactSpace (tsupport ψ) := isCompact_iff_compactSpace.mp hcψ
  have hembedSimage : embedS '' Set.univ = S := by
    ext z
    constructor
    · rintro ⟨y,_hy,rfl⟩
      exact y.property
    · intro hz
      exact ⟨⟨z.val,hz⟩,Set.mem_univ _,Subtype.ext rfl⟩
  have hS : IsCompact S := by
    rw [← hembedSimage]
    exact isCompact_univ.image hembedS
  let : IsLocallyFiniteMeasure μQ := hμloc
  let : Measure.Regular μQ := hμreg
  let : ∀ j, IsLocallyFiniteMeasure (ν j) := fun j => (hνreg j).1
  let : ∀ j, Measure.Regular (ν j) := fun j => (hνreg j).2
  obtain ⟨_hμsupport,_hμzeroE8,hνfinite,hμfinite,_hMassE8,
      _χmass,_hχmassone,_hχνmass,_hχμmass⟩ :=
    PParabolic.Analysis.Internal.PotentialTheory.common_compact_support_mass_limit Q hQopen ν μQ S hS hνsupp hνlimBound
  have hνBoundZero (j : ℕ) : νBound j Sᶜ = 0 := by
    rw [hνBoundEq j]
    apply measure_eq_zero_iff_ae_notMem.mpr
    have hνae : ∀ᵐ z ∂ν j, z ∈ S := by
      have hh : ∀ᵐ z ∂ν j, z ∈ (ν j).support :=
        (ν j).support_mem_ae_of_regular
      exact hh.mono (hνsupp j)
    filter_upwards [hνae] with z hz
    simpa using hz
  obtain ⟨hμBoundZero,hMassBounded⟩ := hBoundMass S hS hνBoundZero
  have hμzero : μQ {z : Q | z.val ∉ tsupport ψ} = 0 := by
    rw [← hμBoundEq]
    have hScomp : Sᶜ = {z : Q | z.val ∉ tsupport ψ} := by
      ext z
      simp [S]
    rw [← hScomp]
    exact hμBoundZero
  have hMass : Tendsto (fun j => (ν j) Set.univ) atTop (𝓝 (μQ Set.univ)) := by
    have hνSeq : (fun j => (ν j) Set.univ) = fun j => (νBound j) Set.univ := by
      funext j
      rw [hνBoundEq j]
    have hμEq : μQ Set.univ = μBound Set.univ := by rw [hμBoundEq]
    rw [hνSeq,hμEq]
    exact hMassBounded
  obtain ⟨χ,hχ01,hχnear⟩ := PParabolic.Analysis.Internal.PotentialTheory.exists_smoothTest_cutoff hQopen
    (hS.image continuous_subtype_val)
    (by rintro _ ⟨z,hz,rfl⟩; exact z.property)
  have hχone (z : Q) (hz : z ∈ S) : χ.val z.val = 1 :=
    (subset_of_mem_nhdsSet hχnear) ⟨z,hz,rfl⟩
  have hνmassIdentity (j : ℕ) :
      ENNReal.ofReal (∫ z : Q, χ.val z.val ∂ν j) = (ν j) Set.univ := by
    let : IsLocallyFiniteMeasure (ν j) := (hνreg j).1
    let : Measure.Regular (ν j) := (hνreg j).2
    have hνae : ∀ᵐ z ∂ν j, z ∈ S := by
      have hh : ∀ᵐ z ∂ν j, z ∈ (ν j).support :=
        (ν j).support_mem_ae_of_regular
      exact hh.mono (hνsupp j)
    have hχae : (fun z : Q => χ.val z.val) =ᵐ[ν j] fun _ => (1:ℝ) := by
      filter_upwards [hνae] with z hz
      exact hχone z hz
    have hInt : (∫ z : Q, χ.val z.val ∂ν j) = ((ν j) Set.univ).toReal := by
      calc
        _ = ∫ _ : Q, (1:ℝ) ∂ν j := integral_congr_ae hχae
        _ = _ := by rw [integral_const]; simp only [smul_eq_mul, mul_one, measureReal_def]
    rw [hInt, ENNReal.ofReal_toReal (ne_of_lt (hνfinite j))]
  have hμmassIdentity :
      ENNReal.ofReal (∫ z : Q, χ.val z.val ∂μQ) = μQ Set.univ := by
    let : IsLocallyFiniteMeasure μQ := hμloc
    let : Measure.Regular μQ := hμreg
    have hμae : ∀ᵐ z ∂μQ, z ∈ S := by
      have hh : ∀ᵐ z ∂μQ, z ∈ μQ.support := μQ.support_mem_ae_of_regular
      exact hh.mono hμsupp
    have hχae : (fun z : Q => χ.val z.val) =ᵐ[μQ] fun _ => (1:ℝ) := by
      filter_upwards [hμae] with z hz
      exact hχone z hz
    have hInt : (∫ z : Q, χ.val z.val ∂μQ) = (μQ Set.univ).toReal := by
      calc
        _ = ∫ _ : Q, (1:ℝ) ∂μQ := integral_congr_ae hχae
        _ = _ := by rw [integral_const]; simp only [smul_eq_mul, mul_one, measureReal_def]
    rw [hInt, ENNReal.ofReal_toReal (ne_of_lt hμfinite)]
  have hμS : μQ S = μQ Set.univ := by
    apply measure_congr
    filter_upwards [(measure_eq_zero_iff_ae_notMem).mp hμzero] with z hz
    have hzS : z ∈ S := by
      change z.val ∈ tsupport ψ
      change ¬ (z.val ∉ tsupport ψ) at hz
      exact not_not.mp hz
    exact propext (iff_of_true hzS (Set.mem_univ z))
  have hμsupportAE : ∀ᵐ z ∂μQ, z ∈ S := by
    have hh : ∀ᵐ z ∂μQ, z ∈ μQ.support := μQ.support_mem_ae_of_regular
    exact hh.mono hμsupp
  have hTestOffSupport (φ : PParabolic.Analysis.smoothTestSubmodule Q)
      (hφ : ∀ z ∈ S, φ.val z.val = 0) :
      (∫ z : Q, φ.val z.val ∂μQ) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hμsupportAE] with z hz
    exact hφ z hz
  have hSourceMass (j : ℕ) :
      ENNReal.ofReal (∫ z, ((j+1:ℕ):ℝ) * max (ψ z-u j z) 0
        ∂volume.restrict Q) = (ν j) Set.univ := by
    have hsourceAE :
        (fun z => ((j+1:ℕ):ℝ) * max (ψ z-u j z) 0) =ᵐ[volume.restrict Q]
          (fun z => ((j+1:ℕ):ℝ) * max (ψ z-max (v j z) 0) 0 * χ.val z) := by
      filter_upwards [hrawEqActual j,ae_restrict_mem hQopen.measurableSet]
        with z hzEq hzQ
      by_cases hzS : z ∈ tsupport ψ
      · have huNonneg := (hboundsS j z (hQΩ hzQ)).1
        have hχz : χ.val z = 1 := hχone ⟨z,hzQ⟩ hzS
        rw [hzEq, max_eq_left huNonneg, hχz]
        simp
      · have hψzero : ψ z = 0 := image_eq_zero_of_notMem_tsupport hzS
        have huNonneg := (hboundsS j z (hQΩ hzQ)).1
        simp [hψzero,huNonneg]
    calc
      _ = ENNReal.ofReal (∫ z,
          ((j+1:ℕ):ℝ) * max (ψ z-max (v j z) 0) 0 * χ.val z
            ∂volume.restrict Q) := by
            congr 1
            exact integral_congr_ae hsourceAE
      _ = ENNReal.ofReal (∫ z : Q, χ.val z.val ∂ν j) := by
            congr 1
            exact hsourceE j χ
      _ = (ν j) Set.univ := hνmassIdentity j
  have hSourceMassLimit :
      Tendsto (fun j => ENNReal.ofReal (∫ z,
        ((j+1:ℕ):ℝ) * max (ψ z-u j z) 0 ∂volume.restrict Q)) atTop
        (𝓝 (μQ S)) := by
    have hEq :
        (fun j => ENNReal.ofReal (∫ z,
          ((j+1:ℕ):ℝ) * max (ψ z-u j z) 0 ∂volume.restrict Q)) =
          fun j => (ν j) Set.univ := funext hSourceMass
    rw [hEq,hμS]
    exact hMass
  have hSourceMassLimitReal :
      Tendsto (fun j => ∫ z,
        ((j+1:ℕ):ℝ) * max (ψ z-u j z) 0 ∂volume.restrict Q) atTop
        (𝓝 (μQ S).toReal) := by
    have hfiniteS : μQ S < ⊤ := by rw [hμS]; exact hμfinite
    have htoReal :=
      (ENNReal.tendsto_toReal (ne_of_lt hfiniteS)).comp hSourceMassLimit
    have hseq : (fun j => ∫ z,
        ((j+1:ℕ):ℝ) * max (ψ z-u j z) 0 ∂volume.restrict Q) =
        fun j => (ENNReal.ofReal (∫ z,
          ((j+1:ℕ):ℝ) * max (ψ z-u j z) 0 ∂volume.restrict Q)).toReal := by
      funext j
      symm
      exact ENNReal.toReal_ofReal
        (integral_nonneg (fun z => mul_nonneg (by positivity) (le_max_right _ _)))
    rw [hseq]
    exact htoReal
  refine ⟨u,f,hcontS,rfl,(fun j z hz => hboundsS j z hz),
    (fun z hz => hmonoS z hz),?_,hfMajor,U,hUcont,?_,?_,?_,?_,?_⟩
  · intro z hz
    exact hCanonical z hz
  · intro z hz
    exact ⟨hUeqF z hz,(hUrange z hz).1,(hUrange z hz).2.1,(hUrange z hz).2.2⟩
  · intro z hz
    exact (hUred z hz).2
  · exact hDini
  · exact hTraceF
  · refine ⟨B,hB,hOutDefectBound,hReactionMassIdentity,hDefectMassFormula,
      hDefectTendsto,?_⟩
    refine ⟨v,G,H,μQ,ν,hrawEqActual,?_,hWeakF,hEnergyF.coherent,hμrepF,
      hμUnique,hCoherentActual,hνrepActual,hsourceEquationActual,
      hνsupp,hμsupp,hνlimBound,hμzero,hMass,hμS,hSourceMass,
      hSourceMassLimit,⟨χ,hχ01,hχnear,hνmassIdentity,hμmassIdentity⟩,
      hTestOffSupport,hSourceMassLimitReal,?_⟩
    · filter_upwards [hLActual] with z hz
      exact hz
    · exact ⟨hpS,pathsS,hsolS,hrepS⟩

/-- The original continuous penalty sequence converges with the Dini property.
Its penalty reaction measures and limiting weak Riesz measure are supported
on the obstacle support, and the total penalty masses converge to the mass of
the source potential's Riesz measure. -/
private theorem continuous_penalty_shared_potential_dini_source
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpRange :
      (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R : ℝ) (hR : 0 < R) (b c a : ℝ) (hbc : b < c) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hψbounds : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (hKψ : p.val < 2 → ∃ Kψ : NNReal,
      ∀ t : ℝ, LipschitzWith Kψ (fun x => ψ (x,t))) :
    let Ω := PParabolic.Analysis.Comparison.continuationCylinder R b
    ∃ u : ℕ → PParabolic.Space n × ℝ → ℝ, ∃ f : PParabolic.Space n × ℝ → ℝ,
    ∃ U : PParabolic.Space n × ℝ → ℝ,
      (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ Ω →
        TendstoUniformlyOn (fun j z => u j z) f atTop K) ∧
      (∀ j, ContinuousOn (u j) Ω) ∧
      (∀ z ∈ Ω, Monotone (fun j => u j z)) ∧
      f = (fun z => sSup (range (fun j => u j z))) ∧
      (∀ z ∈ Ω, f z = U z ∧
        PParabolic.Analysis.Comparison.lowerRegularization Ω (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ψ) z =
          (U z : EReal)) ∧
      (∃ v : ℕ → PParabolic.Space n × ℝ → ℝ, ∃ G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      ∃ μ : Measure (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1)),
      ∃ ν : ℕ → Measure (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1)),
        (∀ j, v j =ᵐ[volume.restrict
          (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1))] u j) ∧
        (∀ᵐ z ∂volume.restrict
          (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1)),
          sSup (range (fun j => v j z)) = f z) ∧
        PParabolic.IsWeakSupersolution p
          (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1)) f ∧
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
          (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1)) f H ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule
            (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1)),
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p f H φ)
            (volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1))) ∧
          (∫ z in PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1),
            PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p f H φ z) =
            ∫ z : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1),
              φ.val z.val ∂μ) ∧
        (∀ μ' : Measure (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1)),
          IsLocallyFiniteMeasure μ' → Measure.Regular μ' →
          (∃ H' : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
            PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
              (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1)) f H' ∧
            ∀ φ : PParabolic.Analysis.smoothTestSubmodule
                (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1)),
              Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p f H' φ)
                (volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1))) ∧
              (∫ z in PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1),
                PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p f H' φ z) =
                ∫ z : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1),
                  φ.val z.val ∂μ') → μ' = μ) ∧
        (∀ j, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
          (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1)) (u j) (G j)) ∧
        (∀ j, ∀ φ : PParabolic.Analysis.smoothTestSubmodule
            (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1)),
          (∫ z in PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1),
            PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (u j) (G j) φ z) =
            ∫ z : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1),
              φ.val z.val ∂ν j) ∧
        (∀ j, ∀ φ : PParabolic.Analysis.smoothTestSubmodule
            (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1)),
          (∫ z, ((j+1:ℕ):ℝ) * max (ψ z-u j z) 0 * φ.val z
            ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1))) =
          ∫ z : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1),
            φ.val z.val ∂ν j) ∧
        (∀ j, (ν j).support ⊆ {z : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1) |
          z.val ∈ tsupport ψ}) ∧
        μ.support ⊆ {z : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1) |
          z.val ∈ tsupport ψ} ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule
            (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1)),
          Tendsto (fun j => ∫ z : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1),
            φ.val z.val ∂ν j) atTop
            (𝓝 (∫ z : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1),
              φ.val z.val ∂μ))) ∧
        μ {z : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1) |
          z.val ∉ tsupport ψ} = 0 ∧
        Tendsto (fun j => (ν j) Set.univ) atTop (𝓝 (μ Set.univ)) ∧
        μ {z : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1) |
          z.val ∈ tsupport ψ} = μ Set.univ ∧
        (∀ j, ENNReal.ofReal (∫ z,
          ((j+1:ℕ):ℝ) * max (ψ z-u j z) 0
            ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1))) =
          (ν j) Set.univ) ∧
        Tendsto (fun j => ENNReal.ofReal (∫ z,
          ((j+1:ℕ):ℝ) * max (ψ z-u j z) 0
            ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1))))
          atTop (𝓝 (μ {z : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1) |
            z.val ∈ tsupport ψ})) ∧
        (∃ χ : PParabolic.Analysis.smoothTestSubmodule
            (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1)),
          (∀ z, χ.val z ∈ Icc 0 1) ∧
          (∀ᶠ z in 𝓝ˢ (Subtype.val ''
            {z : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1) |
              z.val ∈ tsupport ψ}), χ.val z = 1) ∧
          (∀ j, ENNReal.ofReal (∫ z : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1),
            χ.val z.val ∂ν j) = (ν j) Set.univ) ∧
          ENNReal.ofReal (∫ z : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1),
            χ.val z.val ∂μ) = μ Set.univ) ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule
            (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1)),
          (∀ z ∈ {z : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1) |
            z.val ∈ tsupport ψ}, φ.val z.val = 0) →
          ∫ z : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1),
            φ.val z.val ∂μ = 0) ∧
        Tendsto (fun j => ∫ z,
          ((j+1:ℕ):ℝ) * max (ψ z-u j z) 0
            ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1)))
          atTop (𝓝 ((μ {z : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1) |
            z.val ∈ tsupport ψ}).toReal)) ∧
        (∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val,
         ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R b,
          (∀ j S (hS : b < S),
            PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
              hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j S hS)) ∧
          (∀ j S (hS : b < S),
            ContinuousOn (u j) (closure (PParabolic.euclideanBall R) ×ˢ Icc b S) ∧
            (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S,
              (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
                (PParabolic.FunctionSpaces.Evolution.HPath.interior (paths j S hS) t : PParabolic.Space n → ℝ))))) ∧
      (    ∃ hpSmall : 2*(n:ℝ)/((n:ℝ)+2) < p.val,
    ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R b,
      (∀ N T (hT : b < T), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) hpSmall hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) (paths N T hT)) ∧
      ∀ T : ℝ, (hcT : c < T) →
        let Q := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T
        ∃ (U : PParabolic.Space n × ℝ → ℝ)
          (v : ℕ → PParabolic.Space n × ℝ → ℝ) (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
          (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (ν : ℕ → Measure Q) (μ : Measure Q),
          (∀ z ∈ Q, PParabolic.Supersolutions.Comparison.pointwiseReduction p Q ψ z = (U z : EReal) ∧
            PParabolic.Analysis.Comparison.lowerRegularization Q (PParabolic.Supersolutions.Comparison.pointwiseReduction p Q ψ) z = (U z : EReal)) ∧
          (∀ z ∈ Q, PParabolic.balayage p R b ψ z = (U z : EReal)) ∧
          (∀ j, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
            (PParabolic.Analysis.isBounded_euclideanBall R) hpSmall (lt_trans hbc hcT) 0
            (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths (j+1) T (lt_trans hbc hcT)) ) ∧
          (∀ j, PParabolic.IsWeakSupersolutionWith p Q (v j) (G j)) ∧
          (∀ j, ∀ᵐ z ∂volume.restrict Q, 0 ≤ v j z ∧ v j z ≤ a) ∧
          (∀ᵐ z ∂volume.restrict Q, Monotone (fun j => v j z)) ∧
          (∀ᵐ z ∂volume.restrict Q, Tendsto (fun j => v j z) atTop (𝓝 (U z))) ∧
          (∀ j, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
            (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
              ((paths (j+1) T (lt_trans hbc hcT)).interior t : PParabolic.Space n → ℝ)) ∧
          PParabolic.IsWeakSupersolutionWith p Q
            (fun z => sSup (Set.range (fun j => v j z))) H ∧
          (∀ᵐ z ∂volume.restrict Q,
            sSup (Set.range (fun j => v j z)) = U z) ∧
          PParabolic.IsWeakSupersolutionWith p Q U H ∧
          IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
          (∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U H φ) (volume.restrict Q) ∧
            Integrable (fun z : Q => φ.val z.val) μ ∧
            (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U H φ z ∂volume.restrict Q) =
              ∫ z : Q, φ.val z.val ∂μ) ∧
          (∀ j, IsLocallyFiniteMeasure (ν j) ∧ Measure.Regular (ν j)) ∧
          (∀ j, ∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (v j) (G j) φ)
              (volume.restrict Q) ∧
            Integrable (fun z : Q => φ.val z.val) (ν j) ∧
            (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (v j) (G j) φ z
              ∂volume.restrict Q) = ∫ z : Q, φ.val z.val ∂ν j) ∧
          (∀ j, ∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
            (∫ y, ((j+1:ℕ):ℝ) * max (ψ y-max (v j y) 0) 0 * φ.val y
              ∂volume.restrict Q) = ∫ z : Q, φ.val z.val ∂ν j) ∧
          (∀ j, (ν j).support ⊆ {z : Q | z.val ∈ tsupport ψ}) ∧
          μ.support ⊆ {z : Q | z.val ∈ tsupport ψ} ∧
          (∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
            Tendsto (fun j => ∫ z : Q, φ.val z.val ∂ν j) atTop
              (𝓝 (∫ z : Q, φ.val z.val ∂μ)))) := by
  classical
  obtain ⟨u,f,hcont,hfeq,_hbounds,hmono,_hcanonical,_hMajorant,U,_hUcont,hUF,hLower,hDini,
      _hTrace,hRest⟩ := PParabolic.Capacity.Internal.Necessity.continuous_penalty_energy_obstacle_identification_source
    hn p hpRange R hR b c a hbc ha ψ hψ hcψ hsψ hψbounds hKψ
  rcases hRest with ⟨_B,_hB,_hDefectBound,_hReactionMassIdentity,
    _hDefectMassFormula,_hDefectLimit,
    hMeasures⟩
  rcases hMeasures with ⟨hMeasures,hSourceSequence⟩
  exact ⟨u,f,U,hDini,hcont,hmono,hfeq,fun z hz => ⟨(hUF z hz).1,hLower z hz⟩,
    ⟨⟨hMeasures,hSourceSequence⟩,
      PParabolic.Capacity.Internal.Evolution.Penalty.suff_penalization_continuation_e8_use_application
        hn p hpRange R b c a hR hbc ha ψ hψ hcψ hsψ hψbounds⟩⟩

end Wiener.Necessity
end
