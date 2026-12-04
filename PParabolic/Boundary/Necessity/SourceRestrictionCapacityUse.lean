/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Infrastructure.Necessity.RestrictedDensityHeightCapacity
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Filter Wiener Wiener.Evolution Wiener.LocalEnergy.Weak Wiener.Capacity
open Wiener.Replacement Wiener.LocalEnergy.Weak.Trace
open scoped Topology ENNReal
namespace Wiener.Necessity

theorem _root_.PParabolic.Boundary.Internal.Necessity.source_restriction_capacity_use_unstaged
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpStanding :
      (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R₀ R b₀ b c T₀ M a : ℝ) (hR : 0 < R)
    (hRclosure : closure (PParabolic.euclideanBall (n := n) R) ⊆ PParabolic.euclideanBall R₀)
    (hb₀b : b₀ < b) (hbc : b < c) (hcT₀ : c < T₀) (hM : 0 ≤ M)
    (ha : 0 < a)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (hKQ : K ⊆ {y | y.1 ∈ PParabolic.euclideanBall R ∧ b < y.2 ∧ y.2 < c})
    (f : PParabolic.Space n × ℝ → ℝ)
    (hfm : AEStronglyMeasurable f ((volume.prod volume).restrict (PParabolic.euclideanBall R₀ ×ˢ Ioo b₀ T₀)))
    (hf : ∀ᵐ y ∂(volume.prod volume),
      y ∈ PParabolic.euclideanBall R₀ ×ˢ Ioo b₀ T₀ → 0 ≤ f y ∧ f y ≤ M)
    (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R₀) b₀ T₀)
    (z : PParabolic.FunctionSpaces.Evolution.Time b₀ T₀ → PParabolic.Sobolev p (PParabolic.Analysis.isOpen_euclideanBall R₀))
    (d : PParabolic.FunctionSpaces.Evolution.Time b₀ T₀ → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p (PParabolic.Analysis.isOpen_euclideanBall R₀)
      (PParabolic.Analysis.isBounded_euclideanBall R₀))
    (hP : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p (PParabolic.Analysis.isOpen_euclideanBall R₀)
      (PParabolic.Analysis.isBounded_euclideanBall R₀) (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hpStanding) P z d)
    (he : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p (PParabolic.Analysis.isOpen_euclideanBall R₀)
      (PParabolic.Analysis.isBounded_euclideanBall R₀) (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hpStanding)
      (fun y => f (y.1,y.2.val)) z d)
    (hbound : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b₀ T₀,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R₀),
        0 ≤ P.interior t x ∧ P.interior t x ≤ a) :
    let dcap : PParabolic.CapacityDatum n := ⟨R,b,c,a,K,hR,hbc,ha,hK,hKQ⟩
    let Ω := PParabolic.Capacity.continuation dcap
    let ν : Measure Ω := Measure.comap (Subtype.val : Ω → PParabolic.Space n × ℝ)
      (volume.withDensity (fun z => ENNReal.ofReal (PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f z)))
    IsLocallyFiniteMeasure ν ∧ Measure.Regular ν ∧
    ν.support ⊆ {z : Ω | z.val ∈ K} ∧
    (∃ w : PParabolic.Space n × ℝ → ℝ, ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      ∃ vS : ∀ S : ℝ, c < S → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b S,
      (∀ S hS, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hpStanding)
        (hbc.trans hS) 0 (fun x t _ => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f (x,t.val)) (vS S hS)) ∧
      (∀ S hS, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S,
        (fun x => w (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] (vS S hS).interior t) ∧
      (∀ z : Ω, 0 ≤ w z.val ∧ w z.val ≤ a) ∧
      PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p Ω w ∧
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω w H ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p w H φ.val) (volume.restrict Ω) ∧
        Integrable (fun z : Ω => φ.val z.val) ν ∧
        (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p w H φ.val z) = ∫ z : Ω, φ.val z.val ∂ν) ∧
      Tendsto (fun t : ℝ => eLpNorm (fun x => w (x,t)) 2 (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)))
        (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter b c) (𝓝 0) ∧
      (∀ T : ℝ, b < T → ∃ z : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall R),
        MemLp z p.q (volume.restrict (Ioo b T)) ∧
        ∀ᵐ t ∂volume.restrict (Ioo b T),
          ((z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] fun x => w (x,t))) ∧
    ν (Subtype.val ⁻¹' K) = ENNReal.ofReal (∫ z in K, f z ∂volume) ∧
    ν (Subtype.val ⁻¹' K) ≤ PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hpStanding dcap ∧
    (∫ z in K, f z ∂volume) ≤ (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hpStanding dcap).toReal := by
  exact PParabolic.Capacity.Internal.Necessity.restricted_density_ae_height_capacity_use_source hn p hpStanding R₀ R b₀ b c T₀ M a
    hR hRclosure hb₀b hbc hcT₀ hM ha K hK hKQ f hfm hf P z d hP he hbound

end Wiener.Necessity
end
