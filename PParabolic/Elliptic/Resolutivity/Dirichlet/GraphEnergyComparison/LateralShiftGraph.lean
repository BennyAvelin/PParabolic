/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Elliptic.Resolutivity.Dirichlet.GraphEnergyComparison.LateralGraphSuper
public import PParabolic.Elliptic.Resolutivity.Dirichlet.GraphEnergyComparison.LateralFluxFubini
public import PParabolic.Comparison.Energy.BoxUnion.GraphEnergyComparison.SuperExtension
import PParabolic.Comparison.Energy.BoxUnion.GraphEnergyComparison.GraphTensorTransfer
import PParabolic.Elliptic.Resolutivity.Dirichlet.GraphEnergyComparison.LateralTensorSign
import PParabolic.Comparison.Energy.BoxUnion.GraphEnergyComparison.LateralGradient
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
local instance _root_.PParabolic.Elliptic.Internal.Resolutivity.Dirichlet.lateralShiftGraphAdd : NormedAddCommGroup (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
local instance _root_.PParabolic.Elliptic.Internal.Resolutivity.Dirichlet.lateralShiftGraphSpace : NormedSpace ℝ (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
local instance _root_.PParabolic.Elliptic.Internal.Resolutivity.Dirichlet.lateralShiftDualAdd : NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : NormedAddCommGroup (PParabolic.MixedGraph p hD)) inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ) inferInstance
local instance _root_.PParabolic.Elliptic.Internal.Resolutivity.Dirichlet.lateralShiftDualSpace : NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedSpace ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : SeminormedAddCommGroup (PParabolic.MixedGraph p hD)) inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ) inferInstance ℝ inferInstance inferInstance inferInstance

/-- The original bottom barrier is a graph-energy supersolution for all
nonnegative graph tests, with its actual lift and spatial flux. -/
theorem _root_.PParabolic.Elliptic.Internal.Resolutivity.Dirichlet.lateral_barrier_shifted_graph_supersolution (hn : 1 ≤ n) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (B : PParabolic.Space n → ℝ) (hB : ContDiff ℝ (⊤ : ℕ∞) B)
    (c ε A L t₀ : ℝ)
    (hu : PParabolic.IsWeakSupersolution p (D ×ˢ Ioo a b)
      (fun y => A*B y.1+L*|y.2-t₀|)) :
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
  have hzero := @PParabolic.Elliptic.Internal.Resolutivity.Dirichlet.lateral_barrier_graph_supersolution n p D hD hn hDb a b hab B hB 0 0 A L t₀
    (by simpa only [zero_add] using hu)
  obtain ⟨_U₀,e₀,q₀,_hU₀,_he₀,hev₀,_hi₀,hq₀,hgraph₀⟩ := hzero
  have hbase := @PParabolic.Comparison.Internal.Resolutivity.Dirichlet.lateral_barrier_tensor_time_integral n p D hD hDb a b hab B hB c ε A L t₀
  obtain ⟨U,e,hU,he,hev,hi,_htensor,_htime⟩ := hbase
  have hfluxbase := @PParabolic.Elliptic.Internal.Resolutivity.Dirichlet.lateral_barrier_flux_graph_time_fubini n p D hD hDb a b B hB c ε A
  obtain ⟨q,hq,_hflux⟩ := hfluxbase
  have heq (t : PParabolic.FunctionSpaces.Evolution.Time a b) : e t = e₀ t := by
    ext v
    rw [hev t v,hev₀ t v]
  have hqeq : q = q₀ := by
    ext v
    rw [hq v,hq₀ v]
    apply integral_congr_ae
    filter_upwards with x
    rw [PParabolic.Comparison.Internal.Resolutivity.Dirichlet.lateral_barrier_spatial_gradient_eq B hB c ε A x,
      PParabolic.Comparison.Internal.Resolutivity.Dirichlet.lateral_barrier_spatial_gradient_eq B hB 0 0 A x]
  refine ⟨U,e,q,hU,he,hev,hi,hq,?_⟩
  intro v hv hpos
  have hh := hgraph₀ v hv hpos
  simpa only [heq,hqeq] using hh
end
end Wiener.Resolutivity.Dirichlet
end
