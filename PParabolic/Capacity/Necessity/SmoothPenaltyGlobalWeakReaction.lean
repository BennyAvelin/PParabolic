/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Necessity.ContinuousPenaltySupremumSource
public import PParabolic.Equation.Weak.CarrierAdapters
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Filter Wiener Wiener.Evolution Wiener.Evolution.Penalty Wiener.LocalEnergy.Weak
open scoped Topology ENNReal
namespace Wiener.Necessity

/-- The original positive-part penalty paths have one continuous, weakly
superparabolic representative and integrable reaction on the full future. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.smooth_penalty_global_weak_reaction_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (R b c a : ℝ)
    (hR : 0 < R) (hbc : b < c) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hψbounds : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a) :
    let Ω := PParabolic.Analysis.Comparison.continuationCylinder R b
    ∃ (hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
      (paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R b)
      (u : ℕ → PParabolic.Space n × ℝ → ℝ) (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      (∀ j T (hT : b < T), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) hpE hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j T hT)) ∧
      (∀ j, ContinuousOn (u j) Ω ∧ PParabolic.IsWeakSupersolutionWith p Ω (u j) (G j)) ∧
      (∀ j z, z ∈ Ω → 0 ≤ u j z ∧ u j z ≤ a) ∧
      (∀ j T (hT : b < T), ContinuousOn (u j) (closure (PParabolic.euclideanBall R) ×ˢ Icc b T) ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
          (PParabolic.FunctionSpaces.Evolution.HPath.interior (paths j T hT) t : PParabolic.Space n → ℝ))) ∧
      (∀ j, Integrable (fun z => ((j+1:ℕ):ℝ) * max (ψ z - u j z) 0) (volume.restrict Ω)) ∧
      (∀ j z, z ∈ Ω → z ∉ tsupport ψ → ((j+1:ℕ):ℝ) * max (ψ z-u j z) 0 = 0) := by
  classical
  dsimp only
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder R b
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c
  have hQ : IsOpen Q := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
  have hΩ : IsOpen Ω := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi
  have hsub : Q ⊆ Ω := fun _ hz => ⟨hz.1,hz.2.1⟩
  obtain ⟨hpE,paths,hsol,u,hcont,hweak,hbounds,_hmono,hrep,_U,_hU⟩ :=
    PParabolic.Capacity.Internal.Necessity.continuous_penalty_supremum_from_original_sequence_source hn p (Or.inr hp) R hR b c a hbc ha
      ψ hψ hcψ hsψ hψbounds (fun h => (not_lt_of_ge (le_of_lt hp) h).elim)
  have hraw (j : ℕ) : ∃ G, PParabolic.IsWeakSupersolutionWith p Ω (u j) G :=
    (PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw p Ω hΩ (u j)).mp (hweak j)
  choose G hG using hraw
  have hzero (j : ℕ) (z : PParabolic.Space n × ℝ) (hzΩ : z ∈ Ω) (hzS : z ∉ tsupport ψ) :
      ((j+1:ℕ):ℝ) * max (ψ z-u j z) 0 = 0 := by
    have hzψ : ψ z = 0 := image_eq_zero_of_notMem_tsupport hzS
    rw [hzψ, max_eq_right (sub_nonpos.mpr (hbounds j z hzΩ).1),mul_zero]
  have hbounded : Bornology.IsBounded Q :=
    (PParabolic.Analysis.isBounded_euclideanBall R).prod (Metric.isBounded_Ioo _ _)
  let : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.mpr hbounded.measure_lt_top.ne
  have hIntQ (j : ℕ) : Integrable (fun z => ((j+1:ℕ):ℝ) * max (ψ z-u j z) 0)
      (volume.restrict Q) := by
    have hm : AEStronglyMeasurable (fun z => max (ψ z-u j z) 0) (volume.restrict Q) :=
      (continuousOn_iff_continuous_domRestrict.mpr
        (((hψ.continuousOn.sub ((hcont j).mono hsub)).domRestrict).max continuous_const)).aestronglyMeasurable
        hQ.measurableSet
    have hi : Integrable (fun z => max (ψ z-u j z) 0) (volume.restrict Q) := by
      apply memLp_one_iff_integrable.mp
      apply MemLp.of_bound hm a
      filter_upwards [ae_restrict_mem hQ.measurableSet] with z hz
      rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [(hψbounds z).2,((hbounds j z (hsub hz)).1)]) ha
    exact hi.const_mul _
  have hInt (j : ℕ) : Integrable (fun z => ((j+1:ℕ):ℝ) * max (ψ z-u j z) 0)
      (volume.restrict Ω) := by
    have hi := ((integrable_indicator_iff hQ.measurableSet).mpr (hIntQ j)).mono_measure
      (Measure.restrict_le_self : volume.restrict Ω ≤ volume)
    apply hi.congr
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with z hzΩ
    by_cases hzQ : z ∈ Q
    · simp [hzQ]
    · have hzS : z ∉ tsupport ψ := fun hz => hzQ (hsψ hz)
      rw [indicator_of_notMem hzQ]
      exact (hzero j z hzΩ hzS).symm
  exact ⟨hpE,paths,u,G,hsol,fun j => ⟨hcont j,hG j⟩,hbounds,hrep,hInt,hzero⟩
end Wiener.Necessity
