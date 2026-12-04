/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.TimeDependent.StepProductProfiles
public import PParabolic.Existence.Rothe.Variational.EulerStepProfiles
public import PParabolic.Equation.Evolution.FluxProductBounds
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution


/-! Literal space-time scalar, H, gradient and flux fields of the same finite arrays.
The gradient carrier is HilbertVec n with its Euclidean norm. The source V norm is
exactly the gradient Lp norm. No weak extraction or evolution conclusion is asserted. -/

@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace Wiener.Evolution

variable {n : ℕ} {hn : 2 ≤ n} {D : Set (PParabolic.Space n)} {p : PParabolic.Exponent}
  {ho : IsOpen D} {hb : Bornology.IsBounded D}
  {b T : ℝ} (hbt : b < T) {K : ℕ} (hK : 0 < K)

/-- The literal gradient field of Vbar on the whole original cylinder. -/
def _root_.PParabolic.Existence.Internal.Evolution.dirichletGradientStepProductProfile (w : Fin K → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n :=
  PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProductProfile hbt hK (fun k => (w k).gradientLp)

/-- The literal scalar field of Vbar, using its original scalar Lp classes. -/
def _root_.PParabolic.Existence.Internal.Evolution.dirichletScalarStepProductProfile (w : Fin K → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ :=
  PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProductProfile hbt hK (fun k => (w k).scalarLp)

/-- The literal scalar field of Hbar, using the same next Euler knots. -/
def _root_.PParabolic.Existence.Internal.Evolution.eulerHStepProductProfile (u : Fin (K + 1) → PParabolic.FunctionSpaces.ValueLp D) : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ :=
  PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProductProfile hbt hK (fun k => u k.succ)

/-- The original Euclidean p-flux of the actual gradient field. -/
def _root_.PParabolic.Existence.Internal.Evolution.dirichletFluxStepProductProfile (w : Fin K → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T) : PParabolic.HilbertVec n :=
  PParabolic.Equation.pFlux p (PParabolic.Existence.Internal.Evolution.dirichletGradientStepProductProfile hbt hK w z)

/-- Exact sections at every time, not only almost every time. -/
@[simp] theorem _root_.PParabolic.Existence.Internal.Evolution.dirichletGradientStepProductProfile_section
    (w : Fin K → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (x : PParabolic.Space n) (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
    PParabolic.Existence.Internal.Evolution.dirichletGradientStepProductProfile hbt hK w (x, t) =
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK w t).gradientLp x := rfl

@[simp] theorem _root_.PParabolic.Existence.Internal.Evolution.dirichletScalarStepProductProfile_section
    (w : Fin K → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (x : PParabolic.Space n) (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
    PParabolic.Existence.Internal.Evolution.dirichletScalarStepProductProfile hbt hK w (x, t) =
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK w t).scalarLp x := rfl

@[simp] theorem _root_.PParabolic.Existence.Internal.Evolution.eulerHStepProductProfile_section (u : Fin (K + 1) → PParabolic.FunctionSpaces.ValueLp D)
    (x : PParabolic.Space n) (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
    PParabolic.Existence.Internal.Evolution.eulerHStepProductProfile hbt hK u (x, t) = PParabolic.Existence.Internal.Evolution.eulerHStepProfile hbt hK u t x := rfl

/-- The scalar and H representatives agree spatially a.e. at every time for the same arrays. -/
private theorem dirichletScalarStepProductProfile_ae_eq_H
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (w : Fin K → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (u : Fin (K + 1) → PParabolic.FunctionSpaces.ValueLp D)
    (huw : ∀ k, u k.succ = (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w k)) hp)) (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
    (fun x => PParabolic.Existence.Internal.Evolution.dirichletScalarStepProductProfile hbt hK w (x, t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => PParabolic.Existence.Internal.Evolution.eulerHStepProductProfile hbt hK u (x, t)) := by
  change ((w (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hK t)).scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
    (u (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hK t).succ : PParabolic.Space n → ℝ)
  rw [huw]
  exact (PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae hp _).symm

/-- Boundedness supplies a genuine finite spatial measure, including empty domains. -/
theorem _root_.PParabolic.Existence.Internal.Evolution.memLp_dirichletGradientStepProductProfile (w : Fin K → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    MemLp (PParabolic.Existence.Internal.Evolution.dirichletGradientStepProductProfile hbt hK w) p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  exact PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProductProfile hbt hK (fun k => (w k).gradientLp)

theorem _root_.PParabolic.Existence.Internal.Evolution.memLp_dirichletScalarStepProductProfile (w : Fin K → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    MemLp (PParabolic.Existence.Internal.Evolution.dirichletScalarStepProductProfile hbt hK w) p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  exact PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProductProfile hbt hK (fun k => (w k).scalarLp)

include hb in
theorem _root_.PParabolic.Existence.Internal.Evolution.memLp_eulerHStepProductProfile (u : Fin (K + 1) → PParabolic.FunctionSpaces.ValueLp D) :
    MemLp (PParabolic.Existence.Internal.Evolution.eulerHStepProductProfile hbt hK u) 2 (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  exact PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProductProfile hbt hK (fun k => u k.succ)

/-- Actual global conjugate integrability of the original flux. -/
theorem _root_.PParabolic.Existence.Internal.Evolution.memLp_dirichletFluxStepProductProfile (w : Fin K → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    MemLp (PParabolic.Existence.Internal.Evolution.dirichletFluxStepProductProfile hbt hK w) (ENNReal.ofReal p.conjugate)
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
  PParabolic.Equation.Internal.memLp_pFlux p (PParabolic.Existence.Internal.Evolution.memLp_dirichletGradientStepProductProfile hbt hK w)

/-- The whole field uses the Euclidean coordinate length at every point. -/
private theorem norm_sq_gradientStepProductProfile (w : Fin K → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T) :
    ‖PParabolic.Existence.Internal.Evolution.dirichletGradientStepProductProfile hbt hK w z‖ ^ 2 =
      ∑ i : Fin n, (PParabolic.Existence.Internal.Evolution.dirichletGradientStepProductProfile hbt hK w z i) ^ 2 :=
  PParabolic.HilbertVec.norm_sq_eq_sum_sq _

/-- The Euclidean spatial section energy is exactly the source V norm power. -/
theorem _root_.PParabolic.Existence.Internal.Evolution.integral_gradientStepProductProfile_section (w : Fin K → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
    (∫ x, ‖PParabolic.Existence.Internal.Evolution.dirichletGradientStepProductProfile hbt hK w (x, t)‖ ^ p.val ∂PParabolic.FunctionSpaces.spatialMeasure D) =
      ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK w t‖ ^ p.val := by
  simp only [PParabolic.Existence.Internal.Evolution.dirichletGradientStepProductProfile_section, PParabolic.Existence.Internal.gradient_energy_eq_norm_rpow,
    PParabolic.FunctionSpaces.DirichletSpace.norm_eq_gradient]

/-- Actual Fubini identifies the finite product gradient energy with the same Vbar time energy. -/
theorem _root_.PParabolic.Existence.Internal.Evolution.integral_gradientStepProductProfile (w : Fin K → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    (∫ z, ‖PParabolic.Existence.Internal.Evolution.dirichletGradientStepProductProfile hbt hK w z‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) =
      ∫ t, ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK w t‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  simpa only [PParabolic.Exponent.q_toReal, PParabolic.FunctionSpaces.DirichletSpace.norm_eq_gradient, PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile,
    PParabolic.Existence.Internal.Evolution.dirichletGradientStepProductProfile, PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure] using
    PParabolic.FunctionSpaces.Internal.Evolution.integral_norm_rpow_uniformStepProductProfile hbt hK (q := p.q) ENNReal.ofReal_ne_top
      (fun k => (w k).gradientLp)

/-- Exact p-energy on the actual original cylinder with physical cell length. -/
theorem _root_.PParabolic.Existence.Internal.Evolution.integral_gradientStepProductProfile_eq_sum (w : Fin K → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    (∫ z, ‖PParabolic.Existence.Internal.Evolution.dirichletGradientStepProductProfile hbt hK w z‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) =
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K * ∑ k, ‖w k‖ ^ p.val := by
  rw [PParabolic.Existence.Internal.Evolution.integral_gradientStepProductProfile, PParabolic.FunctionSpaces.Internal.Evolution.integral_norm_rpow_uniformStepProfile]

/-- Pointwise flux energy on the whole cylinder. -/
private theorem norm_fluxStepProductProfile_rpow (w : Fin K → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T) :
    ‖PParabolic.Existence.Internal.Evolution.dirichletFluxStepProductProfile hbt hK w z‖ ^ p.conjugate =
      ‖PParabolic.Existence.Internal.Evolution.dirichletGradientStepProductProfile hbt hK w z‖ ^ p.val :=
  PParabolic.Equation.Internal.norm_pFlux_rpow_conjugate p _

/-- Exact conjugate flux energy equals the same Vbar energy, with coefficient one. -/
private theorem integral_fluxStepProductProfile (w : Fin K → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    (∫ z, ‖PParabolic.Existence.Internal.Evolution.dirichletFluxStepProductProfile hbt hK w z‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) =
      ∫ t, ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK w t‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
  simp_rw [norm_fluxStepProductProfile_rpow]
  exact PParabolic.Existence.Internal.Evolution.integral_gradientStepProductProfile hbt hK w

/-- Any actual same-array Vbar estimate bounds both actual product fields. -/
private theorem gradient_flux_step_product_bounds (w : Fin K → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) {B : ℝ}
    (hV : (∫ t, ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK w t‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ B) :
    (∫ z, ‖PParabolic.Existence.Internal.Evolution.dirichletGradientStepProductProfile hbt hK w z‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ≤ B ∧
    (∫ z, ‖PParabolic.Existence.Internal.Evolution.dirichletFluxStepProductProfile hbt hK w z‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ≤ B := by
  rw [PParabolic.Existence.Internal.Evolution.integral_gradientStepProductProfile, integral_fluxStepProductProfile]
  exact ⟨hV, hV⟩

/-- The same energy estimate bounds the actual product Lp seminorms uniformly. -/
theorem _root_.PParabolic.Existence.Internal.Evolution.gradient_flux_step_product_eLpNorm_bounds
    (w : Fin K → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) {B : ℝ}
    (hV : (∫ t, ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK w t‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ B) :
    eLpNorm (PParabolic.Existence.Internal.Evolution.dirichletGradientStepProductProfile hbt hK w) p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ≤
        ENNReal.ofReal (B ^ p.val⁻¹) ∧
    eLpNorm (PParabolic.Existence.Internal.Evolution.dirichletFluxStepProductProfile hbt hK w) (ENNReal.ofReal p.conjugate)
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ≤ ENNReal.ofReal (B ^ p.conjugate⁻¹) := by
  have hbounds := Wiener.Evolution.gradient_flux_step_product_bounds hbt hK w hV
  let pc : PParabolic.Exponent := ⟨p.conjugate, (Real.HolderConjugate.conjExponent p.one_lt).symm.lt⟩
  exact ⟨PParabolic.Equation.Internal.eLpNorm_le_of_integral_norm_rpow_le p
      (PParabolic.Existence.Internal.Evolution.memLp_dirichletGradientStepProductProfile hbt hK w) hbounds.1,
    PParabolic.Equation.Internal.eLpNorm_le_of_integral_norm_rpow_le pc
      (PParabolic.Existence.Internal.Evolution.memLp_dirichletFluxStepProductProfile hbt hK w) hbounds.2⟩

/-- Exact source scalar p-energy, without any stronger spatial exponent. -/
private theorem integral_scalarStepProductProfile_eq_sum (w : Fin K → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    (∫ z, ‖PParabolic.Existence.Internal.Evolution.dirichletScalarStepProductProfile hbt hK w z‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) =
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K * ∑ k, ‖(w k).scalarLp‖ ^ p.val := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  simpa only [PParabolic.Exponent.q_toReal, PParabolic.Existence.Internal.Evolution.dirichletScalarStepProductProfile, PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure] using
    PParabolic.FunctionSpaces.Internal.Evolution.integral_norm_rpow_uniformStepProductProfile_eq_sum hbt hK (q := p.q)
      ENNReal.ofReal_ne_top (fun k => (w k).scalarLp)

include hb in
/-- Exact H-energy of the same next knots on the original product cylinder. -/
private theorem integral_HStepProductProfile_eq_sum (u : Fin (K + 1) → PParabolic.FunctionSpaces.ValueLp D) :
    (∫ z, ‖PParabolic.Existence.Internal.Evolution.eulerHStepProductProfile hbt hK u z‖ ^ (2 : ℝ) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) =
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K * ∑ k : Fin K, ‖u k.succ‖ ^ (2 : ℝ) := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  simpa only [ENNReal.toReal_ofNat, PParabolic.Existence.Internal.Evolution.eulerHStepProductProfile, PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure] using
    PParabolic.FunctionSpaces.Internal.Evolution.integral_norm_rpow_uniformStepProductProfile_eq_sum hbt hK (q := 2) (by norm_num)
      (fun k => u k.succ)

end Wiener.Evolution
end
