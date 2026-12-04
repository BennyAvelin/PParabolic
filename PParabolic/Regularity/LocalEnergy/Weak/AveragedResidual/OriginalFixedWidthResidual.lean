/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.AveragedResidual.FixedWidthResidual
public import PParabolic.Regularity.LocalEnergy.Weak.AveragedResidual.OriginalSourceResidual
import Mathlib.Tactic
public import PParabolic.Regularity.LocalEnergy.Weak.AveragedResidual.ShiftedTestApproximation
public import PParabolic.Regularity.Analysis.SmoothApproximation.TimeDerivativeConvolution
public import PParabolic.Regularity.Analysis.SmoothApproximation.FiniteSelectionProducer
public import PParabolic.Comparison.DifferenceEnergy.PositiveSimple
public import PParabolic.Regularity.Analysis.SmoothApproximation.MixedCompact
public import PParabolic.Regularity.LocalEnergy.Weak.AveragedResidual.MixedResidual
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.AveragedResidual
end Wiener.LocalEnergy.Weak.AveragedResidual


/-! Original source witnesses supply the fixed-width residual coefficients and
their true reaction term for the bounded capped-test composition. -/
public section
noncomputable section
open Set MeasureTheory Filter Wiener Wiener.Evolution
open scoped ENNReal Topology

namespace Wiener.LocalEnergy.Weak.AveragedResidual
open Wiener.LocalEnergy.Weak.Testing

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.AveragedResidual.original_data_fixed_width_bounded_capped_residual
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T M : ℝ}
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) (hbt : b < T)
    {g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ}
    (hg : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T M g)
    {u : PParabolic.FunctionSpaces.Evolution.HPath D b T} {zu : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    {du : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp g u zu du)
    {U V : PParabolic.Space n × ℝ → ℝ} {GU GV : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hU : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T U GU)
    (hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (u.interior t : PParabolic.Space n → ℝ) ∧
      (fun x => GU (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        ((zu t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n))
    (hV : PParabolic.IsWeakSupersolution p (PParabolic.spaceTimeCylinder D b T) V)
    (hVE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V GV)
    {h : ℝ} (hh : 0 < h)
    (f : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hf : MemLp f p.q ((volume.restrict D).prod volume))
    (hfdual : MemLp f p.dual.q ((volume.restrict D).prod volume))
    (hG : MemLp G p.q ((volume.restrict D).prod volume))
    (v : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hv : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (v j) ∧ HasCompactSupport (v j) ∧
      tsupport (v j) ⊆ PParabolic.spaceTimeCylinder D (b+h) T ∧ ∀ y, 0 ≤ v j y)
    (hvmem : ∀ j, MemLp (v j) p.q ((volume.restrict D).prod volume))
    (hvdual : ∀ j, MemLp (v j) p.dual.q ((volume.restrict D).prod volume))
    (hvt : Tendsto (fun j => eLpNorm (fun y => v j y-f y) p.q
      ((volume.restrict D).prod volume)) atTop (𝓝 0))
    (hvdual_t : Tendsto (fun j => eLpNorm (fun y => v j y-f y) p.dual.q
      ((volume.restrict D).prod volume)) atTop (𝓝 0))
    (hgradmem : ∀ j, MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (v j)) p.q
      ((volume.restrict D).prod volume))
    (hgrad_t : ∀ i : Fin n, Tendsto (fun j => eLpNorm
      (fun y => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (v j) y i-G y i) p.q
      ((volume.restrict D).prod volume)) atTop (𝓝 0)) :
    ∃ R : PParabolic.Space n × ℝ → ℝ,
      (∀ x (t : PParabolic.FunctionSpaces.Evolution.Time b T), R (x,t.val) = g x t (U (x,t.val))) ∧
      (∀ q : ℝ≥0∞, MemLp R q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)) ∧
      let μ := (volume.restrict D).prod (volume : Measure ℝ)
      let Q := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun y => U y-V y)
      let F := fun i => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T
        (fun y => PParabolic.Equation.pFlux p (GU y) i-PParabolic.Equation.pFlux p (GV y) i)
      let R0 := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T R
      Integrable (fun y => h⁻¹*(Q y-Q (y.1,y.2-h))*f y) μ ∧
      (∀ i, Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h
        (fun t => F i (y.1,t)) y.2*G y i) μ) ∧
      Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => R0 (y.1,t)) y.2*f y) μ ∧
      (∫ y, h⁻¹*(Q y-Q (y.1,y.2-h))*f y+
        (∑ i, PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => F i (y.1,t)) y.2*G y i)-
        PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => R0 (y.1,t)) y.2*f y ∂μ) ≤ 0 := by
  obtain ⟨R,hRval,hRmem,hback⟩ :=
    hu.backward_difference_residual_of_joint_energy hp hbt hg U GU hU hshare V GV hV hVE
  let μ := (volume.restrict D).prod (volume : Measure ℝ)
  let Q0 : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun y => U y-V y)
  let F0 : Fin n → PParabolic.Space n × ℝ → ℝ := fun i => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T
    (fun y => PParabolic.Equation.pFlux p (GU y) i-PParabolic.Equation.pFlux p (GV y) i)
  let R0 : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T R
  have hQ0 : MemLp Q0 p.q μ :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp _ (hU.value_memLp.sub hVE.value_memLp)
  have hF0 : ∀ i, MemLp (F0 i) p.dual.q μ := by
    intro i
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp _
      (((PParabolic.Equation.Internal.memLp_pFlux p hU.gradient_memLp).eval_piLp i).sub
        ((PParabolic.Equation.Internal.memLp_pFlux p hVE.gradient_memLp).eval_piLp i))
  have hR0 : MemLp R0 p.dual.q μ :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp R (hRmem p.dual.q)
  have hfixed := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.backward_residual_passes_to_bounded_capped_test
    p Q0 F0 R0 hQ0 hF0 hR0 hh (hback h hh) f G hf hfdual hG v hv
    hvmem hvdual hvt hvdual_t hgradmem hgrad_t
  refine ⟨R,hRval,hRmem,?_⟩
  simpa only [μ,Q0,F0,R0] using hfixed

end Wiener.LocalEnergy.Weak.AveragedResidual
