/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ForcedFlux.SlicedPrimitive
public import PParabolic.Regularity.Degenerate.ForcedFlux.PrimitiveLower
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
/-- Actual sign-limit mass contraction follows from the constructed clipped
primitive with a vanishing uniform quadratic error. No mass/limit estimate
is supplied, and every closed original time is included. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.forced_difference_mass_bound {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) {b T : ℝ} (hbt : b < T)
    {u v : PParabolic.FunctionSpaces.Evolution.HPath D b T} {zu zv : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho}
    {du dv : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (hu : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp u zu du)
    (hv : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp v zv dv)
    (hl : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.HasLateralAgreement hn p ho hb hp v u)
    (hinit : v (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = u (PParabolic.FunctionSpaces.Evolution.initialTime hbt))
    (hp2 : 2 < p.val) (f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (hf : MemLp f ⊤ (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hf0 : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, 0 ≤ f y)
    (hequ : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp f zu du)
    (heqv : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp (fun _ => 0) zv dv) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, (∫ x, (u-v) t x ∂PParabolic.FunctionSpaces.spatialMeasure D) ≤
      (∫ y, f y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  intro t
  have H (k : ℝ) (hk : 0 < k) :
      (∫ x, (u-v) t x ∂PParabolic.FunctionSpaces.spatialMeasure D) ≤
        (∫ y, f y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)+(PParabolic.FunctionSpaces.spatialMeasure D).real univ*k/2 := by
    obtain ⟨c,hc,hbound⟩ := PParabolic.Regularity.Internal.Necessity.exists_forced_difference_clipped_primitive_bound hn p ho hb hp hbt hu hv hl hinit hp2 f hf hf0 hequ heqv k hk.le
    have hlower := PParabolic.Regularity.Internal.Necessity.clipped_H_primitive_lower (PParabolic.FunctionSpaces.spatialMeasure D) ((u-v) t) c k hc
    have hupper := hbound t
    apply (mul_le_mul_iff_right₀ hk).mp
    nlinarith only [hlower,hupper]
  have Hseq (j : ℕ) := H (1/((j:ℝ)+1)) (by positivity)
  have ht : Tendsto (fun j : ℕ => 1/((j:ℝ)+1)) atTop (𝓝 (0:ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim : Tendsto (fun j : ℕ => (∫ y, f y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)+(PParabolic.FunctionSpaces.spatialMeasure D).real univ*(1/((j:ℝ)+1))/2)
      atTop (𝓝 (∫ y, f y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)) := by
    simpa only [mul_zero,zero_div,add_zero] using tendsto_const_nhds.add ((ht.const_mul ((PParabolic.FunctionSpaces.spatialMeasure D).real univ)).div_const 2)
  exact ge_of_tendsto hlim (Eventually.of_forall Hseq)
end Wiener.Necessity
