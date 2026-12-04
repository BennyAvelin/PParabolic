/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Comparison.Energy.BoxUnion.GraphEnergyComparison.LateralTimeIntegral
public import PParabolic.Elliptic.Resolutivity.Dirichlet.GraphEnergyComparison.LateralFluxFubini
public import PParabolic.Comparison.Energy.BoxUnion.GraphEnergyComparison.SuperExtension
import PParabolic.Comparison.Energy.BoxUnion.GraphEnergyComparison.GraphTensorTransfer
import PParabolic.Elliptic.Resolutivity.Dirichlet.GraphEnergyComparison.LateralTensorSign
import PParabolic.Comparison.Energy.BoxUnion.GraphEnergyComparison.LateralGradient
public import PParabolic.Supersolutions.Explicit.BottomPowerBarriers
public import PParabolic.Elliptic.EllipticBoundaryCaps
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
local instance _root_.PParabolic.Elliptic.Internal.Resolutivity.Dirichlet.lateralSuperGraphAdd : NormedAddCommGroup (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
local instance _root_.PParabolic.Elliptic.Internal.Resolutivity.Dirichlet.lateralSuperGraphSpace : NormedSpace ℝ (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
local instance _root_.PParabolic.Elliptic.Internal.Resolutivity.Dirichlet.lateralSuperDualAdd : NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : NormedAddCommGroup (PParabolic.MixedGraph p hD)) inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ) inferInstance
local instance _root_.PParabolic.Elliptic.Internal.Resolutivity.Dirichlet.lateralSuperDualSpace : NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedSpace ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : SeminormedAddCommGroup (PParabolic.MixedGraph p hD)) inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ) inferInstance ℝ inferInstance inferInstance inferInstance

/-- The original bottom barrier is a graph-energy supersolution for all
nonnegative graph tests, with its actual lift and spatial flux. -/
theorem _root_.PParabolic.Elliptic.Internal.Resolutivity.Dirichlet.lateral_barrier_graph_supersolution (hn : 1 ≤ n) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (B : PParabolic.Space n → ℝ) (hB : ContDiff ℝ (⊤ : ℕ∞) B)
    (c ε A L t₀ : ℝ)
    (hu : PParabolic.IsWeakSupersolution p (D ×ˢ Ioo a b)
      (fun y => c+ε+A*B y.1+L*|y.2-t₀|)) :
    ∃ U : PParabolic.FunctionSpaces.Evolution.HPath D a b,
    ∃ e : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD),
    ∃ q : StrongDual ℝ (PParabolic.MixedGraph p hD),
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, (U t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => PParabolic.Equation.Internal.Comparison.lateralTimeBarrier B c ε A L t₀ (x,t.val)) ∧
      MemLp e p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.Time a b, ∀ v : PParabolic.MixedGraph p hD,
        e t v = (if t.val < t₀ then -L else L) * ∫ x, PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v x ∂PParabolic.FunctionSpaces.spatialMeasure D) ∧
      (∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, e t v*φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v)*deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) ∧
      (∀ v : PParabolic.MixedGraph p hD, q v =
        ∫ x, inner ℝ (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ
          (fun y : PParabolic.Space n => c+ε+A*B y) x (PParabolic.FunctionSpaces.Internal.basisVec i))))
          (v.val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure D) ∧
      (∀ v : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD,
        MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) →
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
          0 ≤ PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (v t) x) →
        0 ≤ ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, e t (v t)+q (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
  have hbase := @PParabolic.Comparison.Internal.Resolutivity.Dirichlet.lateral_barrier_tensor_time_integral n p D hD hDb a b hab B hB c ε A L t₀
  obtain ⟨U,e,hU,he,hev,hi,_htensor,htime⟩ := hbase
  have hfluxbase := @PParabolic.Elliptic.Internal.Resolutivity.Dirichlet.lateral_barrier_flux_graph_time_fubini n p D hD hDb a b B hB c ε A
  obtain ⟨q,hq,hflux⟩ := hfluxbase
  let F : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.Comparison.lateralTimeBarrier B c ε A L t₀
  let f : PParabolic.Space n → ℝ := fun y => c+ε+A*B y
  have hF : Continuous F := by
    unfold F PParabolic.Equation.Internal.Comparison.lateralTimeBarrier
    fun_prop
  have hf : ContDiff ℝ 1 f := by
    dsimp [f]
    exact (contDiff_const.add contDiff_const).add (contDiff_const.mul (hB.of_le (by norm_num)))
  have hweak : ∀ (φ : PParabolic.Space n → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ D → (∀ x, 0 ≤ φ x) →
      ∀ (θ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) θ → HasCompactSupport θ →
        tsupport θ ⊆ Ioo a b → (∀ t, 0 ≤ θ t) →
      0 ≤ ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p F
        (fun y => PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ f y.1 (PParabolic.FunctionSpaces.Internal.basisVec i)))
        (fun z : PParabolic.Space n × ℝ => φ z.1 * θ z.2) y ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod volume := by
    intro φ hφ hcφ hsφ hφ0 θ hθ hcθ hsθ hθ0
    have hw := PParabolic.Elliptic.Internal.Resolutivity.Dirichlet.lateral_barrier_tensor_weak_sign p D hD a b B hB c ε A L t₀ hu
      φ hφ hcφ hsφ hφ0 θ hθ hcθ hsθ hθ0
    have heq : (fun y : PParabolic.Space n × ℝ => PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p F
        (fun y => PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ f y.1 (PParabolic.FunctionSpaces.Internal.basisVec i)))
        (fun z : PParabolic.Space n × ℝ => φ z.1 * θ z.2) y) =
      (fun y => PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p F
        (fun y => A • PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ B y.1 (PParabolic.FunctionSpaces.Internal.basisVec i)))
        (fun z : PParabolic.Space n × ℝ => φ z.1 * θ z.2) y) := by
      funext y
      simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand]
      rw [show (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ f y.1 (PParabolic.FunctionSpaces.Internal.basisVec i))) =
        A • PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ B y.1 (PParabolic.FunctionSpaces.Internal.basisVec i)) from
        PParabolic.Comparison.Internal.Resolutivity.Dirichlet.lateral_barrier_spatial_gradient_eq B hB c ε A y.1]
    rw [heq]
    exact hw
  have htest := PParabolic.Comparison.Internal.Resolutivity.Dirichlet.source_graph_tensor_from_weak_sign p hD a b F hF f hf e he q htime hflux hweak
  have hgraph := PParabolic.Comparison.Internal.Resolutivity.Dirichlet.source_graph_energy_super_extension p hD hn hDb a b hab e (fun _ => q) he
    (memLp_const q) htest
  exact ⟨U,e,q,hU,he,hev,hi,hq,hgraph⟩
end
end Wiener.Resolutivity.Dirichlet
end
