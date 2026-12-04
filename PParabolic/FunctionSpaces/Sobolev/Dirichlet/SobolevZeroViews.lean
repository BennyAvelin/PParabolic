/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.Sobolev.SobolevZero
public import PParabolic.FunctionSpaces.Sobolev.Energy.SourceSpaces
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletBanach
namespace Wiener
end Wiener
namespace Wiener.SobolevZero
end Wiener.SobolevZero


/-!
# Views of `W₀^{1,p}(D)`

The library uses two further carriers for zero-trace Sobolev classes. Both are identified
here with `SobolevZero`:

* `EnergySpace p D` stores the value as an `L²` class next to the `Lᵖ` gradient. Under the
  dimension condition `2 ≤ n`, boundedness of `D` and the energy range `2n/(n+2) < p`, every
  zero-trace value is in `L²` and `SobolevZero.energySpaceEquiv` is a bijection;
* `DirichletSpace hn p hD hDb` is `SobolevZero` with the gradient norm, a norm on bounded
  domains; `SobolevZero.dirichletSpaceEquiv` is the identity on classes, as a continuous
  linear equivalence.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace Wiener

variable {n : ℕ}

/-- `EnergySpace` (value in `L²`, gradient in `Lᵖ`) is `W₀^{1,p}(D)` in the energy range. -/
def _root_.PParabolic.SobolevZero.Internal.energySpaceEquiv (hn : 2 ≤ n) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (p : PParabolic.Exponent) (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) :
    PParabolic.SobolevZero p hD ≃ PParabolic.FunctionSpaces.EnergySpace p D :=
  (PParabolic.FunctionSpaces.Internal.energySpaceZeroTraceEquiv hn hD hDb p hp).symm

theorem _root_.PParabolic.SobolevZero.Internal.energySpaceEquiv_gradient (hn : 2 ≤ n) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (z : PParabolic.SobolevZero p hD) :
    (PParabolic.SobolevZero.Internal.energySpaceEquiv hn hD hDb p hp z).gradient = z.val.snd := rfl

theorem _root_.PParabolic.SobolevZero.Internal.energySpaceEquiv_value_ae (hn : 2 ≤ n) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (z : PParabolic.SobolevZero p hD) :
    ((PParabolic.SobolevZero.Internal.energySpaceEquiv hn hD hDb p hp z).value : PParabolic.Space n → ℝ)
      =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (z.val.fst : PParabolic.Space n → ℝ) :=
  PParabolic.FunctionSpaces.ZeroTraceClass.toEnergySpace_value_ae hn hD hDb p hp z

/-- `DirichletSpace` is `W₀^{1,p}(D)` with the gradient norm. -/
def _root_.PParabolic.SobolevZero.Internal.dirichletSpaceEquiv (hn : 2 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) :
    PParabolic.SobolevZero p hD ≃L[ℝ] PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb :=
  (PParabolic.FunctionSpaces.DirichletSpace.classContinuousLinearEquiv (hn := hn) (hb := hDb)).symm

@[simp] theorem _root_.PParabolic.SobolevZero.Internal.dirichletSpaceEquiv_toClass (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) (z : PParabolic.SobolevZero p hD) :
    (PParabolic.SobolevZero.Internal.dirichletSpaceEquiv hn p hD hDb z).toClass = z := rfl

end Wiener
