/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Weak.Renormalized.SourceDiscrete
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.Renormalized
end Wiener.LocalEnergy.Weak.Renormalized


/-! Actual bounded source states supply normalized primitive integrability.
The subtraction of J(0) is internal and will be restored in the final theorem. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace Wiener.LocalEnergy.Weak.Renormalized

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.normalizedPrimitive_memLp {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {a c m M : ℝ} {V : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hD : IsOpen D) (hb : Bornology.IsBounded D) (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a c V G)
    (hr : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c, V y ∈ Icc m M)
    {J : ℝ → ℝ} (hJ : Continuous J) (r : ℝ≥0∞) :
    MemLp (fun y => J (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.globalExtension D a c V y)-J 0) r volume := by
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a c)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c) := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo a c))))
  obtain ⟨C,hC⟩ := (isCompact_Icc.image ((hJ.sub continuous_const).norm)).bddAbove
  have hm : MemLp (fun y => J (V y)-J 0) r (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c) := by
    apply MemLp.of_bound ((hJ.comp_aestronglyMeasurable hE.value_memLp.aestronglyMeasurable).sub
      aestronglyMeasurable_const) C
    exact hr.mono (fun y hy => hC (mem_image_of_mem (fun x => ‖J x-J 0‖) hy))
  convert PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.globalExtension_memLp hD hm using 1
  funext y
  by_cases hy : y ∈ PParabolic.spaceTimeCylinder D a c
  · simp only [PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.globalExtension, indicator_of_mem hy]
  · simp only [PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.globalExtension, indicator_of_notMem hy, sub_self]

end Wiener.LocalEnergy.Weak.Renormalized
