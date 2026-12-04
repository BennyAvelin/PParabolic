/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ReplacementFlux.FullTimeEnergy
public import PParabolic.Regularity.Degenerate.ReplacementFlux.RawHomogeneous
public import PParabolic.Regularity.Degenerate.ReplacementFlux.BoundedReplacement
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.Necessity
open Evolution

/-- For the original lifting and source data, there is one fixed homogeneous
raw replacement with a full-time regularized weighted energy estimate. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.exists_replacement_with_full_time_weighted_energy
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℝ) (_hR : 0 < R) (b T : ℝ) (hbt : b < T),
    let D := PParabolic.euclideanBall (n := n) (4*R)
    let ho := PParabolic.Analysis.isOpen_euclideanBall (n := n) (4*R)
    let hb := PParabolic.Analysis.isBounded_euclideanBall (n := n) (4*R)
    let hp := PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp2
    ∀ (u : PParabolic.FunctionSpaces.Evolution.HPath D b T) (U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
      (f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ),
      ContinuousOn U (D ×ˢ Set.univ) →
      (∃ M : ℝ, ∀ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T, y.1 ∈ D → |U y| ≤ M) →
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => U (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (PParabolic.FunctionSpaces.Evolution.HPath.interior u t : PParabolic.Space n → ℝ)) →
      (∀ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T, y.1 ∈ D → 0 ≤ U y) →
      MemLp f ⊤ (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) →
      (∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, 0 ≤ f y) →
      (∃ z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho,
        ∃ d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb,
          PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp u z d ∧
          PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp f z d) →
      ∃ v : PParabolic.FunctionSpaces.Evolution.HPath D b T,
      ∃ z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho,
      ∃ d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb,
      ∃ M : ℝ, 0 ≤ M ∧
        v (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = u (PParabolic.FunctionSpaces.Evolution.initialTime hbt) ∧
        PParabolic.FunctionSpaces.Internal.Legacy.Evolution.HasLateralAgreement hn p ho hb hp v u ∧
        PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp v z d ∧
        PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp (fun _ => 0) z d ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
          0 ≤ (z t).val.fst x ∧ (z t).val.fst x ≤ M) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        0 ≤ PParabolic.FunctionSpaces.Evolution.HPath.interior v t x ∧ PParabolic.FunctionSpaces.Evolution.HPath.interior v t x ≤ U (x,t)) ∧
      ∃ (V0 : PParabolic.Space n × ℝ → ℝ) (G0 : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V0 G0 ∧
        PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p D b T V0 G0 ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
          (fun x => V0 (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((z t).val.fst : PParabolic.Space n → ℝ) ∧
          (fun x => G0 (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n)) ∧
      ∀ (beta eps : ℝ) (_hbeta : 0 < beta) (_hbeta1 : beta ≤ 1) (_heps : 0 < eps)
    (chi : PParabolic.Space n → ℝ) (_hchi : ContDiff ℝ (⊤ : ℕ∞) chi)
    (_hcchi : HasCompactSupport chi) (_hschi : tsupport chi ⊆ D)
    (_hchi01 : ∀ x, 0 ≤ chi x ∧ chi x ≤ 1)
    (gamma : ℝ) (_hgamma : 0 < gamma),
      (beta/2)*(∫ τ : PParabolic.FunctionSpaces.Evolution.Time b T, (∫ x, (τ.val-b)^gamma*
        ((V0 (x,τ.val)+eps)^(beta-1)*‖G0 (x,τ.val)‖^p.val*(chi x)^p.val)
        ∂PParabolic.FunctionSpaces.spatialMeasure D) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
      (∫ τ : PParabolic.FunctionSpaces.Evolution.Time b T, (∫ x, (gamma*(τ.val-b)^(gamma-1)*(chi x)^p.val)*
        ((PParabolic.FunctionSpaces.Evolution.HPath.interior v τ x+eps)^(1+beta)/(1+beta)) ∂PParabolic.FunctionSpaces.spatialMeasure D) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) +
      C*(∫ τ : PParabolic.FunctionSpaces.Evolution.Time b T, (∫ x, (τ.val-b)^gamma*beta^(1-p.val)*
        (V0 (x,τ.val)+eps)^(p.val-1+beta)*‖PParabolic.FunctionSpaces.smoothSpatialGradient chi x‖^p.val
        ∂PParabolic.FunctionSpaces.spatialMeasure D) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  obtain ⟨C,hC,H⟩ := PParabolic.Regularity.Internal.Necessity.exists_full_time_power_energy_constant p
  refine ⟨C,hC,?_⟩
  intro R hR b T hbt
  dsimp only
  intro u U f hcont hbound hshare hnonneg hf hf0 henergy
  obtain ⟨v,z,d,M,hM,hinit,hlat,hE,heq,hr⟩ :=
    PParabolic.Regularity.Internal.Necessity.exists_homogeneous_replacement_bounded_profile n hn p hp2 R hR b T hbt
      u U f hcont hbound hshare hnonneg hf hf0 henergy
  obtain ⟨w,hw,hunique,horder⟩ :=
    PParabolic.Existence.Internal.Replacement.HomogeneousReplacementProvider.homogeneous_replacement hn p hp2 R hR b T hbt
      u U f hcont hbound hshare hnonneg hf hf0 henergy
  have hvw := hunique v ⟨hinit,hlat,z,d,hE,heq⟩
  rw [← hvw] at horder
  obtain ⟨V0,G0,hraw0,hs0⟩ := PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.exists_raw_energy_of_profile
    (PParabolic.Analysis.isOpen_euclideanBall (n := n) (4*R)) (PParabolic.Analysis.isBounded_euclideanBall (n := n) (4*R)) z hE.1
  have hweak := PParabolic.Regularity.Internal.Necessity.raw_homogeneous_of_full_profile hn p (PParabolic.Analysis.isOpen_euclideanBall (n := n) (4*R))
    (PParabolic.Analysis.isBounded_euclideanBall (n := n) (4*R)) (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp2) hbt
    v z d hE heq V0 G0 hraw0 hs0
  refine ⟨v,z,d,M,hM,hinit,hlat,hE,heq,hr,horder,V0,G0,hraw0,hweak,hs0,?_⟩
  intro beta eps hbeta hbeta1 heps chi hchi hcchi hschi hchi01 gamma hgamma
  exact H hn (PParabolic.Analysis.isOpen_euclideanBall (n := n) (4*R))
    (PParabolic.Analysis.isBounded_euclideanBall (n := n) (4*R)) (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp2)
    hbt v z d hE heq M hM hr beta eps hbeta hbeta1 heps chi hchi hcchi hschi hchi01
    V0 G0 hraw0 hs0 gamma hgamma
end Wiener.Necessity
