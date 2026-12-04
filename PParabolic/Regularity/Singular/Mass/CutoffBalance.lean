/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Singular.Mass.Source
public import PParabolic.Regularity.Singular.Mass.Initial
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletDensity
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular


/-! Exact physical cutoff mass balance derived from original homogeneous PDE data. -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff
namespace Wiener.LocalEnergy.Singular
open Evolution

/-- The smooth cutoff is an actual original V test. The identity uses the
original continuous L2 slices, including both endpoints, and its physical
Euclidean gradient. No flux identity is supplied by the consumer. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.mass_cutoff_witness_balance
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) (hbt : b < T)
    {u : PParabolic.FunctionSpaces.Evolution.HPath D b T} {z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (h : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp (fun _ _ _ => 0) u z d)
    (χ : PParabolic.Space n → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hcχ : HasCompactSupport χ) (hsχ : tsupport χ ⊆ D) :
    Integrable (fun τ => ∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z τ).gradientLp x))
        (PParabolic.FunctionSpaces.smoothSpatialGradient χ x) ∂PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
        (∫ x, u s x*χ x ∂PParabolic.FunctionSpaces.spatialMeasure D) -
          (∫ x, u t x*χ x ∂PParabolic.FunctionSpaces.spatialMeasure D) =
        ∫ τ, ∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z τ).gradientLp x))
          (PParabolic.FunctionSpaces.smoothSpatialGradient χ x) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  let v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb := PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth χ hχ hcχ hsχ
  have hvscalar : (v.scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] χ :=
    ((hχ.continuous.memLp_of_hasCompactSupport hcχ).restrict D).coeFn_toLp
  have hvvalue : ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] χ :=
    (v.toValueLp_ae hp).trans hvscalar
  have hvgrad : (v.gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      PParabolic.FunctionSpaces.smoothSpatialGradient χ :=
    (PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p hχ hcχ).coeFn_toLp
  obtain ⟨hi,hbalance⟩ := PParabolic.Regularity.Internal.LocalEnergy.Singular.mass_fixed_test_balance hp hbt h v
  have hflux (τ : PParabolic.FunctionSpaces.Evolution.Time b T) :
      (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z τ).gradientLp x)) (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
      ∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z τ).gradientLp x)) (PParabolic.FunctionSpaces.smoothSpatialGradient χ x)
        ∂PParabolic.FunctionSpaces.spatialMeasure D := by
    apply integral_congr_ae
    filter_upwards [hvgrad] with x hx
    rw [hx]
  have hvalue (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) :
      inner ℝ (u t) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp)) = ∫ x, u t x*χ x ∂PParabolic.FunctionSpaces.spatialMeasure D := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hvvalue] with x hx
    rw [hx,real_inner_comm]
    rfl
  refine ⟨hi.congr (Eventually.of_forall hflux),?_⟩
  intro s t hst
  have he := hbalance s t hst
  rw [hvalue s,hvalue t] at he
  exact he.trans (integral_congr_ae (Eventually.of_forall hflux))

/-- The physical cutoff balance consumed directly from original solution data. -/
private theorem mass_cutoff_balance
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) (hbt : b < T)
    {u0 : PParabolic.FunctionSpaces.ValueLp D} {u : PParabolic.FunctionSpaces.Evolution.HPath D b T}
    (h : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hbt u0 (fun _ _ _ => 0) u)
    (χ : PParabolic.Space n → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hcχ : HasCompactSupport χ) (hsχ : tsupport χ ⊆ D) :
    ∃ z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      (∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (z τ)) hp) = u.interior τ) ∧
      Integrable (fun τ => ∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z τ).gradientLp x))
        (PParabolic.FunctionSpaces.smoothSpatialGradient χ x) ∂PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
        (∫ x, u s x*χ x ∂PParabolic.FunctionSpaces.spatialMeasure D) -
          (∫ x, u t x*χ x ∂PParabolic.FunctionSpaces.spatialMeasure D) =
        ∫ τ, ∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z τ).gradientLp x))
          (PParabolic.FunctionSpaces.smoothSpatialGradient χ x) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  obtain ⟨z,d,hw⟩ := h.2
  obtain ⟨hi,hbalance⟩ := PParabolic.Regularity.Internal.LocalEnergy.Singular.mass_cutoff_witness_balance hp hbt hw χ hχ hcχ hsχ
  exact ⟨z,hw.1,hw.2.2.1,hi,hbalance⟩

end Wiener.LocalEnergy.Singular
