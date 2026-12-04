/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Comparison.Energy.BoxUnion.GraphEnergyComparison.LateralTensorDerivative
import PParabolic.Comparison.Energy.BoxUnion.GraphEnergyComparison.LiftTimeFubini
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

@[expose] public section
noncomputable section
open Wiener MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.Resolutivity.Dirichlet
section
variable {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
local instance _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.lateralTimeIntegralGraphAdd : NormedAddCommGroup (PParabolic.MixedGraph p hD) := inferInstance
local instance _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.lateralTimeIntegralGraphSpace : NormedSpace ℝ (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
local instance _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.lateralTimeIntegralDualAdd : NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : NormedAddCommGroup (PParabolic.MixedGraph p hD))
    inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ) inferInstance
local instance _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.lateralTimeIntegralDualSpace : NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedSpace ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : SeminormedAddCommGroup (PParabolic.MixedGraph p hD))
    inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ) inferInstance
    ℝ inferInstance inferInstance inferInstance

theorem _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.lateral_barrier_tensor_time_integral (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (B : PParabolic.Space n → ℝ) (hB : ContDiff ℝ (⊤ : ℕ∞) B)
    (c ε A L t₀ : ℝ) :
    ∃ U : PParabolic.FunctionSpaces.Evolution.HPath D a b,
    ∃ e : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD),
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, (U t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => PParabolic.Equation.Internal.Comparison.lateralTimeBarrier B c ε A L t₀ (x,t.val)) ∧
      MemLp e p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.Time a b, ∀ v : PParabolic.MixedGraph p hD,
        e t v = (if t.val < t₀ then -L else L) *
          ∫ x, PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v x ∂PParabolic.FunctionSpaces.spatialMeasure D) ∧
      (∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, e t v*φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v)*deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) ∧
      (∀ (t : PParabolic.FunctionSpaces.Evolution.Time a b) (z : PParabolic.MixedGraph p hD) (φ : PParabolic.Space n → ℝ),
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] φ →
        ∀ θ : ℝ → ℝ, e t (θ t.val • z) =
          (if t.val < t₀ then -L else L) * ∫ x, φ x * θ t.val ∂PParabolic.FunctionSpaces.spatialMeasure D) ∧
      (∀ (z : PParabolic.MixedGraph p hD) (φ : PParabolic.Space n → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] φ →
        ∀ (θ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) θ → HasCompactSupport θ →
          tsupport θ ⊆ Ioo a b →
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, e t (θ t.val • z) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
          -(∫ y : PParabolic.Space n × ℝ, PParabolic.Equation.Internal.Comparison.lateralTimeBarrier B c ε A L t₀ y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
            (fun z : PParabolic.Space n × ℝ => φ z.1 * θ z.2) y ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod volume)) := by
  have hbase := @PParabolic.Comparison.Internal.Resolutivity.Dirichlet.lateral_barrier_tensor_derivative n p D hD hDb a b hab B hB c ε A L t₀
  obtain ⟨U,e,hU,he,hev,hi,htensor⟩ := hbase
  refine ⟨U,e,hU,he,hev,hi,htensor,?_⟩
  intro z φ hφ hcφ hz θ hθ hcθ hsθ
  have hF : Continuous (PParabolic.Equation.Internal.Comparison.lateralTimeBarrier B c ε A L t₀) := by
    unfold PParabolic.Equation.Internal.Comparison.lateralTimeBarrier
    fun_prop
  exact PParabolic.Comparison.Internal.Resolutivity.Dirichlet.source_lift_graph_time_fubini p hD U _ hF hU e hi z φ hφ hcφ hz θ hθ hcθ hsθ
end
end Wiener.Resolutivity.Dirichlet
end
