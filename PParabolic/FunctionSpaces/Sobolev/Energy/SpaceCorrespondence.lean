/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.Sobolev.SobolevL2
public import PParabolic.FunctionSpaces.Sobolev.Energy.Space
namespace Wiener
end Wiener
namespace Wiener.EnergySpace
end Wiener.EnergySpace


/-! Zero-trace Sobolev functions define energy classes under the stated domain
and exponent hypotheses. -/

@[expose] public section

open MeasureTheory

namespace Wiener.EnergySpace

/-- An energy value also has the Lp membership of its actual Sobolev witness. -/
theorem _root_.PParabolic.FunctionSpaces.EnergySpace.value_memLp {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} (w : PParabolic.FunctionSpaces.EnergySpace p D) :
    MemLp (w.value : PParabolic.Space n → ℝ) p.q (PParabolic.FunctionSpaces.spatialMeasure D) := by
  obtain ⟨u, hv, _⟩ := w.represents
  exact u.toW1pFunction.memLp.ae_eq hv.symm

/-- Assuming `hn`, `hDopen`, `hDbounded`, and `hp`, a zero-trace Sobolev
function determines an energy class; its L² membership follows from these
domain and exponent assumptions. -/
noncomputable def _root_.PParabolic.FunctionSpaces.Internal.Legacy.EnergySpace.ofZeroTrace {n : ℕ} (hn : 2 ≤ n) {D : Set (PParabolic.Space n)}
    (hDopen : IsOpen D) (hDbounded : Bornology.IsBounded D) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (w : PParabolic.FunctionSpaces.W10pFunction D p.q) :
    PParabolic.FunctionSpaces.EnergySpace p D :=
  PParabolic.FunctionSpaces.EnergySpace.ofWitness p w ((PParabolic.FunctionSpaces.W10pFunction.Internal.memLp_two (u := w) hn hDopen hDbounded p hp))

/-- The constructed class has exactly the source value representative. -/
theorem _root_.PParabolic.FunctionSpaces.EnergySpace.value_ofZeroTrace {n : ℕ} (hn : 2 ≤ n) {D : Set (PParabolic.Space n)}
    (hDopen : IsOpen D) (hDbounded : Bornology.IsBounded D) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (w : PParabolic.FunctionSpaces.W10pFunction D p.q) :
    ((PParabolic.FunctionSpaces.Internal.Legacy.EnergySpace.ofZeroTrace hn hDopen hDbounded p hp w).value : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      w.toW1pFunction.toFun := PParabolic.FunctionSpaces.EnergySpace.value_ofWitness p w _

/-- The constructed class has exactly the source Euclidean gradient. -/
theorem _root_.PParabolic.FunctionSpaces.EnergySpace.gradient_ofZeroTrace {n : ℕ} (hn : 2 ≤ n) {D : Set (PParabolic.Space n)}
    (hDopen : IsOpen D) (hDbounded : Bornology.IsBounded D) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (w : PParabolic.FunctionSpaces.W10pFunction D p.q) :
    ((PParabolic.FunctionSpaces.Internal.Legacy.EnergySpace.ofZeroTrace hn hDopen hDbounded p hp w).gradient : PParabolic.Space n → PParabolic.HilbertVec n)
      =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => PParabolic.HilbertVec.ofVec (w.toW1pFunction.grad x) :=
  PParabolic.FunctionSpaces.EnergySpace.gradient_ofWitness p w _

/-- Changing raw representatives or approximation witnesses does not change
the constructed energy class when their value functions agree a.e. -/
theorem _root_.PParabolic.FunctionSpaces.EnergySpace.ofZeroTrace_eq_iff {n : ℕ} (hn : 2 ≤ n) {D : Set (PParabolic.Space n)}
    (hDopen : IsOpen D) (hDbounded : Bornology.IsBounded D) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (u v : PParabolic.FunctionSpaces.W10pFunction D p.q) :
    PParabolic.FunctionSpaces.Internal.Legacy.EnergySpace.ofZeroTrace hn hDopen hDbounded p hp u = PParabolic.FunctionSpaces.Internal.Legacy.EnergySpace.ofZeroTrace hn hDopen hDbounded p hp v ↔
      u.toW1pFunction.toFun =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] v.toW1pFunction.toFun := by
  have hu := PParabolic.FunctionSpaces.EnergySpace.value_ofZeroTrace hn hDopen hDbounded p hp u
  have hv := PParabolic.FunctionSpaces.EnergySpace.value_ofZeroTrace hn hDopen hDbounded p hp v
  constructor
  · intro h
    exact hu.symm.trans (h ▸ hv)
  · intro h
    apply PParabolic.FunctionSpaces.EnergySpace.value_injective hDopen
    exact Lp.ext (hu.trans (h.trans hv.symm))

end Wiener.EnergySpace
