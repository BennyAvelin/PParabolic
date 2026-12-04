/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.RegSol
import PParabolic.Analysis.TestFunctions.SmoothTest
public import PParabolic.Equation.Weak.Basic.Definitions
import PParabolic.Obstacle.Resolutivity.Dirichlet.BarrierSandwich.NeighborhoodGraphEnergy
import PParabolic.Equation.Weak.Renormalized.SpatialDistribution
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.DualPairingDifference
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Obstacle
open MeasureTheory Filter Wiener Evolution
open scoped ENNReal Topology

attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC9Module

private theorem c29_joint_ae {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    (f g : α × β → γ) (hm : MeasurableSet {y | f y = g y})
    (hs : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, f (x,t) = g (x,t)) : f =ᵐ[μ.prod ν] g :=
  (Measure.ae_prod_iff_ae_ae hm).mpr ((Measure.ae_ae_comm hm).mpr hs)

/-- Every compactly supported smooth spacetime test on the source cylinder has
a source-space lift whose value and gradient representatives agree with the
test and its spatial gradient. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_canonical_test_in_source_X {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (z : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d) (φ : PParabolic.Analysis.smoothTestSubmodule d.Q) :
    ∃ (v : d.X) (ψ : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → d.V),
      MemLp ψ p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ∧
      ((fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => v.1 t.val) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T] ψ) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
        (ψ t) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure d.D] fun x => φ.val (x,t.val)) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, ((ψ t).val.fst.val.snd : PParabolic.Space n → PParabolic.HilbertVec n)
        =ᵐ[PParabolic.FunctionSpaces.spatialMeasure d.D] fun x => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val (x,t.val)) ∧
      ((z.maps.P v : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] φ.val) ∧
      ((z.maps.G v : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val) := by
  let hD := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  have hDb : Bornology.IsBounded d.D := PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let φ0 : PParabolic.Analysis.smoothTestSubmodule (d.D ×ˢ Set.Ioo 0 d.T) :=
    ⟨φ.val, φ.property.1, φ.property.2.1, by
      simpa only [PParabolic.ShiftedObstacleData.Q, PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder, PParabolic.ShiftedObstacleData.D] using φ.property.2.2⟩
  have hex : ∃ ψ : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → d.V,
      MemLp ψ p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (ψ t) : PParabolic.Space n → ℝ)
        =ᵐ[PParabolic.FunctionSpaces.spatialMeasure d.D] fun x => φ.val (x,t.val)) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, ((ψ t).val.fst.val.snd : PParabolic.Space n → PParabolic.HilbertVec n)
        =ᵐ[PParabolic.FunctionSpaces.spatialMeasure d.D] fun x => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val (x,t.val)) := by
    have hfn := @PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dd2_smooth_joint_test_in_X n p d.D hD hDb 0 d.T
    rw [_root_.zero_add] at hfn
    have h := hfn φ0
    exact h
  obtain ⟨ψ, hψ, hψv, hψg⟩ := hex
  let ext : ℝ → d.V := fun t => if ht : t ∈ Set.Ioo (0 : ℝ) d.T then ψ ⟨t,ht⟩ else 0
  have htime : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => ext t.val) = ψ := by
    funext t
    exact dif_pos t.property
  have hmem : MemLp ext p.q (PParabolic.FunctionSpaces.timeMeasure d.T) := by
    have heq := congrArg (fun f : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → d.V =>
      MemLp f p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) htime
    have hsmall : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => ext t.val) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) :=
      Eq.mpr heq hψ
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mp hsmall
  let v : d.X := hmem.toLp ext
  have hvreal : (v : ℝ → d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T] ext := hmem.coeFn_toLp
  have hvtime : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => v.1 t.val) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T] ψ := by
    have h := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr hvreal
    filter_upwards [h] with t ht
    exact ht.trans (congrArg (fun f : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → d.V => f t) htime)
  have hPv : (z.maps.P v : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] φ.val := by
    have hsections : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
        z.maps.P v (x,t) = φ.val (x,t) := by
      filter_upwards [z.sections.value_sections.holds v, hvreal,
        ae_restrict_mem measurableSet_Ioo] with t hsec ht htin
      let τ : PParabolic.FunctionSpaces.Evolution.Time 0 d.T := ⟨t,htin⟩
      have hstate : v.1 t = ψ τ := ht.trans (dif_pos htin)
      have hval := congrArg (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD) hstate
      filter_upwards [hsec, PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6_graph_value_eq_pValue p hD (ψ τ), hψv τ]
        with x hx hc hφ
      exact hx.trans ((congrArg (fun f : Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure d.D) => f x) hval).trans
        (hc.symm.trans hφ))
    exact Wiener.Resolutivity.Obstacle.c29_joint_ae _ _
      (measurableSet_eq_fun (Lp.stronglyMeasurable (z.maps.P v)).measurable φ.property.1.continuous.measurable)
      hsections
  have hGv : (z.maps.G v : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val := by
    have hsections : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
        z.maps.G v (x,t) = PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val (x,t) := by
      filter_upwards [z.sections.gradient_sections.holds v, hvreal,
        ae_restrict_mem measurableSet_Ioo] with t hsec ht htin
      let τ : PParabolic.FunctionSpaces.Evolution.Time 0 d.T := ⟨t,htin⟩
      have hstate : v.1 t = ψ τ := ht.trans (dif_pos htin)
      have hgrad := congrArg (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d) hstate
      filter_upwards [hsec, hψg τ] with x hx hφ
      exact hx.trans ((congrArg (fun f : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure d.D) => f x)
        hgrad).trans hφ)
    exact Wiener.Resolutivity.Obstacle.c29_joint_ae _ _
      (measurableSet_eq_fun (Lp.stronglyMeasurable (z.maps.G v)).measurable
        (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.continuous_testSpatialGradient_C1
          (φ.property.1.of_le (by simp))).measurable) hsections
  exact ⟨v, ψ, hψ, hvtime, hψv, hψg, hPv, hGv⟩

end Wiener.Resolutivity.Obstacle
end
