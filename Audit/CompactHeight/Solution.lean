/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Capacity.API.ParabolicCapacity
public import PParabolic.Capacity.API.PenaltyReductionConvergence
public import PParabolic.Capacity.Compact.Penalty.ExistsPenaltyFamilyBall
public import PParabolic.Capacity.CompactCapacityHeightConsistency
public import PParabolic.Capacity.Infrastructure.Necessity.HeightComparisonBallParent
public import PParabolic.Capacity.Intrinsic.HeightComparison.ExistsParabolicCapacityHeightComparison
public import PParabolic.Capacity.Intrinsic.HeightComparison.ExistsWholeSpaceCapacityHeightComparison
public import PParabolic.Capacity.Necessity.ContinuousPenalization
public import PParabolic.Capacity.WholeSpace.WholeSpaceHeightComparisonParent
public import PParabolic.Equation.API.CauchyDirichletSolution
public import PParabolic.Obstacle.Penalty.NecessityUniformSourceEnergy

/-! Comparator solution declarations for CompactHeight. -/

@[expose] public section

namespace PParabolic.Comparator.CompactHeight
end PParabolic.Comparator.CompactHeight

namespace PParabolic

section solution_001

open Set MeasureTheory Filter

open scoped ENNReal NNReal Topology

theorem _root_.PParabolic.Comparator.CompactHeight.exists_penalty_family_ball
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p)
    (R : ℝ) (hR : 0 < R) (b c a : ℝ) (hbc : b < c) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hψbounds : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (hLip : p.val < 2 → ∃ L : NNReal, ∀ t : ℝ, LipschitzWith L (fun x => ψ (x,t))) :
    let D := PParabolic.euclideanBall (n := n) R
    let Ω := D ×ˢ Ioi b
    ∃ hpE : PParabolic.IsEnergyExponent n p,
    ∃ paths : ℕ → (T : ℝ) → (hT : b < T) → PParabolic.FunctionSpaces.Evolution.HPath D b T,
    ∃ u : ℕ → PParabolic.Space n × ℝ → ℝ,
    ∃ G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
    ∃ U : PParabolic.Space n × ℝ → ℝ,
    ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
    ∃ ν : ℕ → Measure Ω, ∃ μ : Measure Ω, ∃ B : ℝ,
      let f := fun (j : ℕ) (z : PParabolic.Space n × ℝ) =>
        ((j+1:ℕ):ℝ) * max (ψ z-u j z) 0
      let M := fun j => ∫ z, f j z ∂volume.restrict Ω
      (∀ j T (hT : b < T),
        PParabolic.IsCauchyDirichletSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall R) hpE hT 0
          (fun x t s => ((j+1:ℕ):ℝ) * max (ψ (x,t.val)-s) 0) (paths j T hT)) ∧
      (∀ j T (hT : b < T) (w : PParabolic.FunctionSpaces.Evolution.HPath D b T),
        PParabolic.IsCauchyDirichletSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall R) hpE hT 0
          (fun x t s => ((j+1:ℕ):ℝ) * max (ψ (x,t.val)-s) 0) w → w = paths j T hT) ∧
      (∀ j T (hT : b < T),
        ContinuousOn (u j) (closure D ×ˢ Icc b T) ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
          (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
            (PParabolic.FunctionSpaces.Evolution.HPath.interior (paths j T hT) t : PParabolic.Space n → ℝ))) ∧
      (∀ j, ∀ z ∈ closure D ×ˢ Ici b,
        (z.2 = b ∨ z.1 ∈ frontier D) → u j z = 0) ∧
      (∀ j, ∀ z ∈ Ω, 0 ≤ u j z ∧ u j z ≤ a) ∧
      (∀ z ∈ Ω, Monotone (fun j => u j z)) ∧
      ContinuousOn U (closure D ×ˢ Ici b) ∧
      (∀ z ∈ Ω, (U z : EReal) = PParabolic.balayage p R b ψ z) ∧
      (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ Ω →
        TendstoUniformlyOn u U atTop K) ∧
      (∀ j, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω (u j) (G j) ∧
        MemLp (u j) p.q (volume.restrict Ω) ∧ MemLp (G j) p.q (volume.restrict Ω)) ∧
      (∀ j T (hT : b < T),
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T (u j) (G j)) ∧
      PParabolic.IsWeakSupersolutionWith p Ω U H ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U H φ.val) (volume.restrict Ω) ∧
        (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U H φ.val z) =
          ∫ z : Ω, φ.val z.val ∂μ) ∧
      (∀ j, IsFiniteMeasure (ν j) ∧ Measure.Regular (ν j) ∧
        ν j = Measure.comap (Subtype.val : Ω → PParabolic.Space n × ℝ)
          (volume.withDensity (fun z => ENNReal.ofReal (f j z))) ∧
        (ν j).support ⊆ {z : Ω | z.val ∈ tsupport ψ}) ∧
      IsFiniteMeasure μ ∧ Measure.Regular μ ∧
      μ.support ⊆ {z : Ω | z.val ∈ tsupport ψ} ∧
      (∀ j, ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (u j) (G j) φ.val) (volume.restrict Ω) ∧
        (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (u j) (G j) φ.val z) =
          ∫ z : Ω, φ.val z.val ∂ν j) ∧
      (∀ φ : Ω → ℝ, Continuous φ → HasCompactSupport φ →
        Tendsto (fun j => ∫ z : Ω, φ z ∂ν j) atTop (𝓝 (∫ z : Ω, φ z ∂μ))) ∧
      Tendsto (fun j => (ν j) Set.univ) atTop (𝓝 (μ Set.univ)) ∧
      (∀ j, Integrable (f j) (volume.restrict Ω) ∧
        ENNReal.ofReal (M j) = (ν j) Set.univ ∧
        (∫⁻ z, ‖G j z‖ₑ^p.val ∂volume.restrict Ω) ≤ ENNReal.ofReal (a*M j)) ∧
      0 ≤ B ∧ (∀ j, M j ≤ B ∧
        (∫⁻ z, ‖G j z‖ₑ^p.val ∂volume.restrict Ω) ≤ ENNReal.ofReal (a*B)) ∧
      (∀ ha' : 0 < a,
        let d : PParabolic.CapacityDatum n :=
          ⟨R,b,c,a,tsupport ψ,hR,hbc,ha',hcψ.isCompact,hsψ⟩
        ∀ j, M j ≤ (PParabolic.parabolicCapacity hn p hp d).toReal ∧
          (∫⁻ z, ‖G j z‖ₑ^p.val ∂volume.restrict Ω) ≤
            ENNReal.ofReal (a*(PParabolic.parabolicCapacity hn p hp d).toReal)) := by
  first | exact PParabolic.exists_penalty_family_ball | (apply PParabolic.exists_penalty_family_ball; all_goals assumption)

end solution_001

end PParabolic

namespace PParabolic.Comparator.CompactHeight

end PParabolic.Comparator.CompactHeight

namespace PParabolic

section solution_002

open Set MeasureTheory

theorem _root_.PParabolic.Comparator.CompactHeight.exists_parabolicCapacity_height_comparison
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : PParabolic.CapacityDatum n)
      (h : ℝ) (hh : 0 < h), h ≤ d.height →
      let dh : PParabolic.CapacityDatum n := { d with height := h, height_pos := hh }
      (PParabolic.parabolicCapacity hn p (Or.inr hp) dh).toReal ≤
        C*((h/d.height)^(p.val-1)+(h/d.height)^(1/(p.val-1))) *
          (PParabolic.parabolicCapacity hn p (Or.inr hp) d).toReal ∧
      (PParabolic.parabolicCapacity hn p (Or.inr hp) dh).toReal ≤
        C*(h/d.height)^(1/(p.val-1)) *
          (PParabolic.parabolicCapacity hn p (Or.inr hp) d).toReal := by
  first | exact PParabolic.exists_parabolicCapacity_height_comparison | (apply PParabolic.exists_parabolicCapacity_height_comparison; all_goals assumption)

end solution_002

end PParabolic

namespace PParabolic.Comparator.CompactHeight

end PParabolic.Comparator.CompactHeight

namespace PParabolic

section solution_003

open Set MeasureTheory

theorem _root_.PParabolic.Comparator.CompactHeight.exists_wholeSpaceCapacity_height_comparison
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
      (a h : ℝ) (ha : 0 < a) (hh : 0 < h), h ≤ a →
      (PParabolic.wholeSpaceCapacity hn ⟨p,hp⟩ K h hK hh).toReal ≤
        C*((h/a)^(p.val-1)+(h/a)^(1/(p.val-1))) *
          (PParabolic.wholeSpaceCapacity hn ⟨p,hp⟩ K a hK ha).toReal ∧
      (PParabolic.wholeSpaceCapacity hn ⟨p,hp⟩ K h hK hh).toReal ≤
        C*(h/a)^(1/(p.val-1)) *
          (PParabolic.wholeSpaceCapacity hn ⟨p,hp⟩ K a hK ha).toReal := by
  first | exact PParabolic.exists_wholeSpaceCapacity_height_comparison | (apply PParabolic.exists_wholeSpaceCapacity_height_comparison; all_goals assumption)

end solution_003

end PParabolic

namespace PParabolic.Comparator.CompactHeight

end PParabolic.Comparator.CompactHeight
