/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Necessity.ContinuousPenaltyEnergyDini
import PParabolic.Obstacle.Penalty.ContinuationObstacle
public section
noncomputable section

namespace Wiener.Sufficiency.Penalization
open Set MeasureTheory Filter Wiener
open Wiener.Evolution Wiener.Evolution.Penalty
open scoped Topology ENNReal

/-- The energy-limit paragraph for the original penalty sequence, with the
limit identified with the continuous source obstacle potential. -/
private theorem suff_penalization_energy_bound_obstacle_identification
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
    let Q := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1)
    ∃ u : ℕ → PParabolic.Space n × ℝ → ℝ, ∃ f U : PParabolic.Space n × ℝ → ℝ,
      (∀ j, ContinuousOn (u j) Ω) ∧
      f = (fun z => sSup (range (fun j => u j z))) ∧
      (∀ z ∈ Ω, f z = U z ∧ ψ z ≤ U z) ∧
      ContinuousOn U (closure (PParabolic.euclideanBall R) ×ˢ Ici b) ∧
      (∀ z ∈ Ω, 0 ≤ U z ∧ U z ≤ a) ∧
      (∀ T : ℝ, b < T →
        ∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall R),
          MemLp w p.q (volume.restrict (Ioo b T)) ∧
          ∀ᵐ t ∂volume.restrict (Ioo b T),
            ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict (PParabolic.euclideanBall R)]
              fun x => U (x,t)) ∧
      ∃ M : ℕ → ℝ,
        (∀ j, M j = ∫ z,
          ((j+1:ℕ):ℝ) * max (ψ z-u j z) 0 ∂volume.restrict Q) ∧
        (∃ B : ℝ, 0 ≤ B ∧ ∀ j, M j ≤ B) ∧
        (∀ j, (∫ z, max (ψ z-u j z) 0 ∂volume.restrict Q) =
          M j / ((j+1:ℕ):ℝ)) ∧
        Tendsto (fun j => ∫ z, max (ψ z-u j z) 0 ∂volume.restrict Q)
          atTop (𝓝 0) ∧
      (∀ᵐ z ∂volume.restrict Q, ψ z ≤ U z) ∧
      (fun z => (U z : EReal)) ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω ψ ∧
      (∀ z ∈ Ω, PParabolic.balayage p R b ψ z = (U z : EReal)) ∧
      ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val,
      ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R b,
        (∀ j T (hT : b < T),
          PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
            (PParabolic.Analysis.isBounded_euclideanBall R) hpE hT 0
            (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j T hT)) ∧
        (∀ j T (hT : b < T),
          ContinuousOn (u j) (closure (PParabolic.euclideanBall R) ×ˢ Icc b T) ∧
          (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
            (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
              (PParabolic.FunctionSpaces.Evolution.HPath.interior (paths j T hT) t : PParabolic.Space n → ℝ))) := by
  classical
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder R b
  let Q : Set (PParabolic.Space n × ℝ) :=
    PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1)
  obtain ⟨u,f,hcont,hfeq,_hbounds,_hmono,_hcanonical,_hmajorant,
      Ulim,_hUcont,hUF,hLower,_hDini,_hTrace,
      hRest⟩ :=
    PParabolic.Capacity.Internal.Necessity.continuous_penalty_energy_obstacle_identification_source
      hn p hpRange R hR b c a hbc ha ψ hψ hcψ hsψ hψbounds hKψ
  rcases hRest with
    ⟨B,hB,hSourceBound,hScaleInt,hIntScale,hDefectLimit,hMeasures⟩
  rcases hMeasures with ⟨_v,_G,_H,_μ,_ν,_hvEq,_hvSup,_hweak,_hHGrad,_hMuRep,_hMuUnique,
      _hSeqGrad,_hNuRep,_hReaction,_hNuSupport,_hMuSupport,_hWeakConv,_hMuOutside,
      _hNuMass,_hMuSupportMass,_hSourceEq,_hSourceENNConv,_hCutoff,_hOutsideTests,
      _hSourceRealConv,hSourceSequence⟩
  have hsψΩ : tsupport ψ ⊆ Ω := by
    intro z hz
    have hzQ := hsψ hz
    exact ⟨hzQ.1,hzQ.2.1⟩
  obtain ⟨U,hUcont,_hUweak,hUrange,_hbottom,_hlateral,hUtrace,
      _hcontact,_hoff,hUsuper,_hUmin,hUred,_hsmall,_hdecay⟩ :=
    PParabolic.Obstacle.Internal.Comparison.continuous_continuation_obstacle_source
      hn p hpRange R b a hR ha ψ hψ hcψ hsψΩ hψbounds
  have hUeq (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) : Ulim z = U z := by
    apply EReal.coe_injective
    exact (hLower z hz).symm.trans (hUred z hz).2
  have hfU (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) : f z = U z :=
    (hUF z hz).1.trans (hUeq z hz)
  have hMajorant : (fun z => (U z : EReal)) ∈
      PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω ψ := by
    refine ⟨hUsuper, ?_⟩
    intro z hz
    exact ⟨EReal.coe_le_coe_iff.mpr (hUrange z hz).1,
      EReal.coe_le_coe_iff.mpr (hUrange z hz).2.2⟩
  have hPotential (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      PParabolic.balayage p R b ψ z = (U z : EReal) := by
    simpa [PParabolic.balayage, Ω] using (hUred z hz).2
  let M : ℕ → ℝ := fun j =>
    ∫ z, ((j+1:ℕ):ℝ) * max (ψ z-u j z) 0 ∂volume.restrict Q
  have hQopen : IsOpen Q := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
  have hQΩ : Q ⊆ Ω := by
    intro z hz
    exact ⟨hz.1,hz.2.1⟩
  refine ⟨u,f,U,hcont,hfeq,?_,hUcont,?_,?_,?_⟩
  · intro z hz
    exact ⟨hfU z hz,(hUrange z hz).2.2⟩
  · intro z hz
    exact ⟨(hUrange z hz).1,(hUrange z hz).2.1⟩
  · intro T hT
    obtain ⟨w,hw,hshare⟩ := hUtrace T hT
    refine ⟨w,hw,?_⟩
    filter_upwards [hshare] with t ht
    exact ht
  · refine ⟨M,?_,⟨B,hB,?_⟩,?_,hDefectLimit,?_,hMajorant,?_,hSourceSequence⟩
    · intro j
      rfl
    · intro j
      dsimp [M]
      rw [hScaleInt j]
      exact hSourceBound j
    · intro j
      simpa [M] using hIntScale j
    · filter_upwards [ae_restrict_mem hQopen.measurableSet] with z hzQ
      exact (hUrange z (hQΩ hzQ)).2.2
    · intro z hz
      exact hPotential z hz

end Wiener.Sufficiency.Penalization
end
