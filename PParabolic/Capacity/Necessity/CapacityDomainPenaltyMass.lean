/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Penalty.Necessity.PenaltyActualForcingEnergy
public import PParabolic.Capacity.Necessity.ContinuousPenalization
public import PParabolic.Capacity.Sufficiency.Penalization.PenaltyGlobalMass
import Mathlib.Tactic
public import PParabolic.Capacity.Infrastructure.Necessity.RestrictedDensityHeightCapacity
public import PParabolic.Capacity.Limits.FiniteMaxPotentialConvergence
public section
noncomputable section
open Set MeasureTheory Filter Wiener Wiener.Evolution Wiener.Evolution.Penalty
open Wiener.LocalEnergy.Weak Wiener.Capacity
open scoped Topology ENNReal
namespace Wiener.Necessity

/-- Bounded reaction masses for the actual larger-reference penalty family. -/
private theorem smooth_penalty_restricted_capacity_bound_and_mass {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R₀ R₁ b₀ c₀ b₁ c₁ a : ℝ) (hR₀ : 0 < R₀) (hR₁ : 0 < R₁)
    (hR : closure (PParabolic.euclideanBall (n := n) R₀) ⊆ PParabolic.euclideanBall R₁)
    (hb : b₁ < b₀) (hbc : b₀ < c₀) (hc : c₀ < c₁) (ha : 0 < a)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (hKQ : K ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R₀) b₀ c₀)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hsψ : tsupport ψ ⊆ K) (hψbounds : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a) :
    let Ω₁ := PParabolic.Analysis.Comparison.continuationCylinder R₁ b₁
    let d : PParabolic.CapacityDatum n := ⟨R₀,b₀,c₀,a,K,hR₀,hbc,ha,hK,hKQ⟩
    ∃ (u : ℕ → PParabolic.Space n × ℝ → ℝ),
      (∀ j, ContinuousOn (u j) Ω₁) ∧
      (∀ j z, z ∈ Ω₁ → 0 ≤ u j z ∧ u j z ≤ a) ∧
      (∀ j z, z ∈ Ω₁ → z ∉ K → ((j+1:ℕ):ℝ) * max (ψ z-u j z) 0 = 0) ∧
      (∀ j, (∫ z in Ω₁, ((j+1:ℕ):ℝ) * max (ψ z-u j z) 0) ≤
        (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d).toReal) ∧
      (let Q := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R₁) b₁ (c₀+1)
       ∃ (f U : PParabolic.Space n × ℝ → ℝ) (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (μ : Measure Q),
        (∀ z ∈ Ω₁, f z = U z ∧
          PParabolic.Analysis.Comparison.lowerRegularization Ω₁ (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω₁ ψ) z =
            (U z : EReal)) ∧
        PParabolic.IsWeakSupersolution p Q f ∧
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q f H ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p f H φ) (volume.restrict Q) ∧
          (∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p f H φ z) =
            ∫ z : Q, φ.val z.val ∂μ) ∧
        Tendsto (fun j => ∫ z in Ω₁, ((j+1:ℕ):ℝ) * max (ψ z-u j z) 0) atTop
          (𝓝 ((μ {z : Q | z.val ∈ tsupport ψ}).toReal)) ∧
        (μ {z : Q | z.val ∈ tsupport ψ}).toReal ≤ (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d).toReal) ∧
      ∃ hpE : 2*(n:ℝ)/((n:ℝ)+2) < p.val,
      ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R₁ b₁,
        ∀ j T (hT : b₁ < T),
          PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R₁)
            (PParabolic.Analysis.isBounded_euclideanBall R₁) hpE hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ)
            (paths j T hT) ∧
          ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b₁ T,
            (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R₁)]
              (paths j T hT).interior t := by
  classical
  let Ω₁ : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder R₁ b₁
  let Q₁ : Set (PParabolic.Space n × ℝ) := PParabolic.euclideanBall R₁ ×ˢ Ioo b₁ c₁
  have hb₁c₀ : b₁ < c₀ := hb.trans hbc
  have hb₁c₁ : b₁ < c₁ := hb₁c₀.trans hc
  have hcψ : HasCompactSupport ψ := hK.of_isClosed_subset (isClosed_tsupport ψ) hsψ
  have hKQ₁ : K ⊆ Q₁ := by
    intro y hy
    have h := hKQ hy
    exact ⟨hR (subset_closure h.1), hb.trans h.2.1, h.2.2.trans hc⟩
  have hsOuter : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R₁) b₁ c₀ := by
    intro y hy
    have h := hKQ (hsψ hy)
    exact ⟨hR (subset_closure h.1),hb.trans h.2.1,h.2.2⟩
  have hLip : ∃ C : NNReal, LipschitzWith C ψ := by
    exact ContDiff.lipschitzWith_of_hasCompactSupport (n := 1) hcψ
      (hψ.of_le (by simp)) one_ne_zero
  have hKψ : p.val < 2 → ∃ C : NNReal, ∀ t : ℝ, LipschitzWith C (fun x => ψ (x,t)) := by
    intro _
    obtain ⟨C,hC⟩ := hLip
    refine ⟨C, ?_⟩
    intro t
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using hC.dist_le_mul (x,t) (y,t)
  obtain ⟨hpE,paths,u,f,U,_G,H,μ,_ν,_B,_C,hsol,_huniq,hcont,hrep,hbound,
    _hmono,_hfeq,_huniform,_hUcont,hU,_hP,_htrace,_hoff,_hB,_hsourcebound,
    hweak,_hpen,_hnusupp,_hμsupp,_hweakconv,_hnumass,_hsourceeq,
    _hsourceENN,hsourceReal,_hrest⟩ := PParabolic.Capacity.Internal.Necessity.nproof_continuous_penalization_source_complete hn p hp
      R₁ hR₁ b₁ c₀ a hb₁c₀ ha.le ψ hψ.continuous hcψ hsOuter hψbounds hKψ
  have hsourceBound : ∀ j, (∫ z in Ω₁, ((j+1:ℕ):ℝ) * max (ψ z-u j z) 0) ≤
      (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp ⟨R₀,b₀,c₀,a,K,hR₀,hbc,ha,hK,hKQ⟩).toReal := by
    intro j
    obtain ⟨f,z,e,hfm,hfb,henergy,hforced,hpathbound,hfeq⟩ :=
      PParabolic.Obstacle.Internal.Necessity.penalty_actual_forcing_energy_witness hn p hpE R₁ b₁ c₁ a hb₁c₁ ψ
        hψ.continuous hψbounds j (u j) (paths j c₁ hb₁c₁)
        (hsol j c₁ hb₁c₁) (hcont j) (hbound j) (hrep j c₁ hb₁c₁).2
    have hcap := PParabolic.Capacity.Internal.Necessity.restricted_density_height_capacity_use_source hn p hp R₁ R₀ b₁ b₀ c₀ c₁
      (((j+1:ℕ):ℝ)*a) a hR₀ hR hb hbc hc (by positivity) ha K hK hKQ
      f hfm hfb (paths j c₁ hb₁c₁) z e henergy hforced hpathbound
    have hreal := hcap.2.2.2.2.2.2
    have hΩm : MeasurableSet Ω₁ := (PParabolic.Analysis.isOpen_euclideanBall R₁).measurableSet.prod measurableSet_Ioi
    have hKΩ : K ⊆ Ω₁ := fun y hy => ⟨(hKQ₁ hy).1,(hKQ₁ hy).2.1⟩
    have hint : (∫ y in Ω₁, ((j+1:ℕ):ℝ) * max (ψ y-u j y) 0) =
        ∫ y in K, ((j+1:ℕ):ℝ) * max (ψ y-u j y) 0 := by
      apply PParabolic.Capacity.Internal.Sufficiency.Penalization.integral_restrict_of_support_subset volume K Ω₁
        hK.isClosed.measurableSet hΩm hKΩ
      intro y hy hyK
      have hyψ : ψ y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hyK (hsψ h))
      rw [hyψ, max_eq_right (sub_nonpos.mpr (hbound j y hy).1),mul_zero]
    rw [hint]
    have heq : (∫ y in K, ((j+1:ℕ):ℝ) * max (ψ y-u j y) 0) = ∫ y in K, f y := by
      apply setIntegral_congr_fun hK.isClosed.measurableSet
      intro y hy
      exact (hfeq y (hKQ₁ hy)).symm
    rw [heq]
    exact hreal
  refine ⟨u,hcont,hbound,?_,hsourceBound,?_,hpE,paths,?_⟩
  · intro j z hz hnot
    have hzψ : ψ z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hnot (hsψ h))
    rw [hzψ, max_eq_right (sub_nonpos.mpr (hbound j z hz).1),mul_zero]
  · refine ⟨f,U,H,μ,?_,hweak.1,hweak.2.1,hweak.2.2,?_⟩
    · intro y hy
      exact ⟨(hU y hy).1, (hU y hy).2.2.2.2⟩
    · have heq (j : ℕ) :
        (∫ y in Ω₁, ((j+1:ℕ):ℝ) * max (ψ y-u j y) 0) =
          ∫ y in PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R₁) b₁ (c₀+1),
            ((j+1:ℕ):ℝ) * max (ψ y-u j y) 0 := by
        apply PParabolic.Capacity.Internal.Sufficiency.Penalization.integral_restrict_of_support_subset volume
          (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R₁) b₁ (c₀+1)) Ω₁
          ((PParabolic.Analysis.isOpen_euclideanBall R₁).prod isOpen_Ioo).measurableSet
          ((PParabolic.Analysis.isOpen_euclideanBall R₁).prod isOpen_Ioi).measurableSet
          (fun _ hy => ⟨hy.1,hy.2.1⟩)
        intro y hy hnot
        have hyψ : ψ y = 0 := image_eq_zero_of_notMem_tsupport (by
          intro hs
          have h := hsOuter hs
          exact hnot ⟨h.1,h.2.1,by linarith [h.2.2]⟩)
        rw [hyψ, max_eq_right (sub_nonpos.mpr (hbound j y hy).1),mul_zero]
      have hfun := funext heq
      have hlimit : Tendsto (fun j => ∫ y in Ω₁, ((j+1:ℕ):ℝ) * max (ψ y-u j y) 0) atTop
          (𝓝 ((μ {z : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R₁) b₁ (c₀+1) | z.val ∈ tsupport ψ}).toReal)) := by
        rw [hfun]
        exact hsourceReal
      exact ⟨hlimit, le_of_tendsto hlimit (Filter.Eventually.of_forall hsourceBound)⟩
  · intro j T hT
    exact ⟨hsol j T hT, (hrep j T hT).2⟩
end Wiener.Necessity
