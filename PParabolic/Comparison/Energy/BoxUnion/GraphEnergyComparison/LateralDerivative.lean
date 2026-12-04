/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Comparison.Energy.BoxUnion.GraphEnergyComparison.LiftIdentity
import PParabolic.Comparison.Energy.BoxUnion.GraphEnergyComparison.ScalarTime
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
section BarrierDerivatives
variable {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
local instance _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.lateralGraphAdd : NormedAddCommGroup (PParabolic.MixedGraph p hD) := inferInstance
local instance _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.lateralGraphSpace : NormedSpace ℝ (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
local instance _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.lateralDualAdd : NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : NormedAddCommGroup (PParabolic.MixedGraph p hD))
    inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ) inferInstance
local instance _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.lateralDualSpace : NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedSpace ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : SeminormedAddCommGroup (PParabolic.MixedGraph p hD))
    inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ) inferInstance
    ℝ inferInstance inferInstance inferInstance

/-- The actual lateral barrier has one continuous L² path and its matching
Lp' source-dual distributional derivative. -/
theorem _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.lateral_barrier_lift_distributional (hDb : Bornology.IsBounded D)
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
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v)*deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) := by
  let f : PParabolic.Space n → ℝ := fun x => c+ε+A*B x
  have hfcont : Continuous f := by
    dsimp [f]
    exact (continuous_const.add continuous_const).add (continuous_const.mul hB.continuous)
  have hf := PParabolic.Comparison.Internal.Resolutivity.Dirichlet.continuous_spatial_memLp_two hD hDb f hfcont
  have hg : Continuous (fun t : ℝ => L*|t-t₀|) :=
    continuous_const.mul (continuous_abs.comp (continuous_id.sub continuous_const))
  have hpath := PParabolic.Comparison.Internal.Resolutivity.Dirichlet.separable_lift_hpath hDb a b f hf (fun t => L*|t-t₀|) hg
  let U := Classical.choose hpath
  have hU := Classical.choose_spec hpath
  have hdual := (PParabolic.Comparison.Internal.Resolutivity.Dirichlet.lateral_time_derivative_dual_path p hD hDb a b t₀ L).2
  let e := Classical.choose hdual
  have he := (Classical.choose_spec hdual).1
  have hev := (Classical.choose_spec hdual).2
  have hi := PParabolic.Comparison.Internal.Resolutivity.Dirichlet.source_separable_lift_distributional_identity p hD hDb hab f hf
    (fun t => L*|t-t₀|) (fun t => if t < t₀ then -L else L) hg U hU e hev
    (fun φ hφ hc hs => PParabolic.Comparison.Internal.Resolutivity.Dirichlet.lateral_time_distributional_identity a b t₀ L φ hφ hc hs)
  refine ⟨U,e,?_,he,hev,hi⟩
  intro t
  simpa only [f,PParabolic.Equation.Internal.Comparison.lateralTimeBarrier] using hU t
end BarrierDerivatives
end Wiener.Resolutivity.Dirichlet
end
