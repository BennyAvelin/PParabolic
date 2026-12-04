/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Weak.Basic.MeasureAdapters
public import PParabolic.FunctionSpaces.TimeDependent.FullEnergy
import PParabolic.FunctionSpaces.TimeDependent.JointRepresentatives
public import PParabolic.Equation.Evolution.Equation
import PParabolic.Equation.Weak.ForcedEnergyEquation
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Upper
end Wiener.LocalEnergy.Upper
namespace Wiener.LocalEnergy.Upper.Energy
end Wiener.LocalEnergy.Upper.Energy


/-! Joint raw energy representatives produced from the original Sobolev profile. -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.LocalEnergy.Upper.Energy
open Evolution

/-- Raw full energy is output of a genuine Bochner Sobolev profile. The only
extension performed in the proof is off the open source time interval; every
source section retains its actual scalar and gradient class. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.exists_raw_energy_of_profile {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {b T : ℝ} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho) (hz : MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    ∃ (u : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T u g ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((z t).val.fst : PParabolic.Space n → ℝ) ∧
        (fun x => g (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) := by
  classical
  have hv : MemLp (fun t => (z t).val.fst) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    (PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.fullValueContinuousLinearMap p ho).comp_memLp' hz
  have hg : MemLp (fun t => (z t).val.snd) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    (PParabolic.Sobolev.gradientContinuousLinearMap (p := p) (ho := ho)).comp_memLp' hz
  obtain ⟨ev,_,hev⟩ := PParabolic.FunctionSpaces.Internal.Evolution.exists_spaceTimeLp_equiv_iteratedLp hb b T (E := ℝ) p
  obtain ⟨eg,_,heg⟩ := PParabolic.FunctionSpaces.Internal.Evolution.exists_spaceTimeLp_equiv_iteratedLp hb b T (E := PParabolic.HilbertVec n) p
  let U := ev.symm (hv.toLp _)
  let G := eg.symm (hg.toLp _)
  let u : PParabolic.Space n × ℝ → ℝ := Function.extend PParabolic.Equation.Internal.LocalEnergy.Weak.includeTime U (fun _ => 0)
  let g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := Function.extend PParabolic.Equation.Internal.LocalEnergy.Weak.includeTime G (fun _ => 0)
  have hu (y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T) : u (y.1,y.2.val) = U y :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime b T).injective.extend_apply _ _ y
  have hgg (y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T) : g (y.1,y.2.val) = G y :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime b T).injective.extend_apply _ _ y
  have hsu : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((z t).val.fst : PParabolic.Space n → ℝ) := by
    filter_upwards [hev (hv.toLp _),hv.coeFn_toLp] with t ht hzt
    rw [hzt] at ht
    filter_upwards [ht] with x hx
    rw [hu (x,t)]
    exact hx.symm
  have hsg : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => g (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) := by
    filter_upwards [heg (hg.toLp _),hg.coeFn_toLp] with t ht hzt
    rw [hzt] at ht
    filter_upwards [ht] with x hx
    rw [hgg (x,t)]
    exact hx.symm
  have hweak : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => u (x,t.val)) (fun x i => g (x,t.val) i) := by
    filter_upwards [hsu,hsg] with t ht hgt
    apply (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := (z t).property) ht.symm)
    intro i
    filter_upwards [hgt] with x hx
    exact congrArg (fun a : PParabolic.HilbertVec n => a i) hx.symm
  refine ⟨u,g,⟨?_,?_,?_⟩,hsu.and hsg⟩
  · apply PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff.mp
    have he : (U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) =ᵐ[PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T]
        fun y => u (y.1,y.2.val) := Filter.Eventually.of_forall (fun y => (hu y).symm)
    exact (Lp.memLp U).ae_eq he
  · apply PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff.mp
    have he : (G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T]
        fun y => g (y.1,y.2.val) := Filter.Eventually.of_forall (fun y => (hgg y).symm)
    exact (Lp.memLp G).ae_eq he
  · exact (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff (b := b) (T := T) (P := fun t =>
      PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => u (x,t)) (fun x i => g (x,t) i))).mp hweak

end Wiener.LocalEnergy.Upper.Energy
