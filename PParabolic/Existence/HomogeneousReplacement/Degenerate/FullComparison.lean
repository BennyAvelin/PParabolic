/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Weak.ForcedEnergyEquation
public import PParabolic.FunctionSpaces.Sobolev.Replacement.FullDifference
public import PParabolic.Equation.Operator.Euler.FluxCalculus
public import PParabolic.Existence.Rothe.Variational.GelfandEulerEstimate
public import PParabolic.Equation.Evolution.MonotonicityPairings
namespace Wiener
end Wiener
namespace Wiener.Replacement
end Wiener.Replacement


/-! Uniqueness for full energy solutions sharing lateral Sobolev data.
The source candidates need no energy identity, sign bound or chosen joint
representatives as additional premises. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.Replacement
open Wiener.Evolution

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}

/-- Literal spatial flux dissipation of two full Sobolev classes. -/
private def fullDifferenceDissipation (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (ho : IsOpen D)
    (z₁ z₂ : PParabolic.Sobolev p ho) : ℝ :=
  ∫ x, inner ℝ (PParabolic.Equation.pFlux p (z₁.val.snd x) - PParabolic.Equation.pFlux p (z₂.val.snd x))
    (z₁.val.snd x - z₂.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure D

private theorem fullDifferenceDissipation_nonneg (z₁ z₂ : PParabolic.Sobolev p ho) :
    0 ≤ fullDifferenceDissipation p ho z₁ z₂ :=
  integral_nonneg fun x => PParabolic.Equation.Internal.pFlux_monotone p (z₁.val.snd x) (z₂.val.snd x)

/-- The genuine lateral witness has the physical difference gradient. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.ae_full_gradient_difference
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {u₁ u₂ : PParabolic.FunctionSpaces.Evolution.HPath D b T} {z₁ z₂ : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho}
    {d₁ d₂ : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (h₁ : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp u₁ z₁ d₁)
    (h₂ : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp u₂ z₂ d₂)
    {w : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    (hJ : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp) = u₁.interior t - u₂.interior t) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (w t).gradientLp = (z₁ t).val.snd - (z₂ t).val.snd := by
  filter_upwards [h₁.ae_sobolev_difference hp h₂ hJ] with t ht
  have hg := congrArg (fun a : PParabolic.Sobolev p ho => a.val.snd) ht
  exact hg

/-- Subtracting the actual all-test PDEs identifies the dual pairing with the
negative physical flux dissipation; all subtracted spatial integrals are finite. -/
private theorem ae_difference_pairing_eq_neg_dissipation
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ}
    {u₁ u₂ : PParabolic.FunctionSpaces.Evolution.HPath D b T} {z₁ z₂ : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho}
    {d₁ d₂ : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (h₁ : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp u₁ z₁ d₁)
    (h₂ : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp u₂ z₂ d₂)
    (he₁ : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp f z₁ d₁)
    (he₂ : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp f z₂ d₂)
    {w : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    (hJ : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp) = u₁.interior t - u₂.interior t) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (d₁ t - d₂ t) (w t) = -fullDifferenceDissipation p ho (z₁ t) (z₂ t) := by
  filter_upwards [he₁, he₂, PParabolic.Existence.Internal.Replacement.ae_full_gradient_difference hp h₁ h₂ hJ]
    with t hP₁ hP₂ hgrad
  have hg : ((w t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => (z₁ t).val.snd x - (z₂ t).val.snd x := by
    rw [hgrad]
    exact Lp.coeFn_sub _ _
  have hi₁ := PParabolic.Equation.Internal.integrable_pFlux_inner p (Lp.memLp (z₁ t).val.snd) (Lp.memLp (w t).gradientLp)
  have hi₂ := PParabolic.Equation.Internal.integrable_pFlux_inner p (Lp.memLp (z₂ t).val.snd) (Lp.memLp (w t).gradientLp)
  have hflux : fullDifferenceDissipation p ho (z₁ t) (z₂ t) =
      (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z₁ t).val.snd x)) ((w t).gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) -
      (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z₂ t).val.snd x)) ((w t).gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
    rw [← integral_sub hi₁ hi₂]
    apply integral_congr_ae
    filter_upwards [hg] with x hx
    rw [hx, inner_sub_left]
  have hP := congrArg₂ (fun a b : ℝ => a - b) (hP₁ (w t)) (hP₂ (w t))
  rw [hflux]
  change d₁ t (w t) - d₂ t (w t) = _
  linarith only [hP]

/-- Full-class solutions have the physical difference energy identity on all
ordered closed time pairs. Time integrability follows from the actual dual pairing. -/
private theorem full_difference_energy_identity
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    {f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ}
    {u₁ u₂ : PParabolic.FunctionSpaces.Evolution.HPath D b T} {z₁ z₂ : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho}
    {d₁ d₂ : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (h₁ : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp u₁ z₁ d₁)
    (h₂ : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp u₂ z₂ d₂)
    (he₁ : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp f z₁ d₁)
    (he₂ : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp f z₂ d₂)
    (hl : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.HasLateralAgreement hn p ho hb hp u₁ u₂) :
    Integrable (fun τ => fullDifferenceDissipation p ho (z₁ τ) (z₂ τ)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
        (1/2 : ℝ) * ‖(u₁ - u₂) t‖^2 - (1/2 : ℝ) * ‖(u₁ - u₂) s‖^2 +
          (∫ τ, fullDifferenceDissipation p ho (z₁ τ) (z₂ τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) = 0 := by
  obtain ⟨w, hw, hJ⟩ := hl
  obtain ⟨hi, henergy⟩ := h₁.difference_energy_identity hp hbt h₂ hw hJ
  have hpair := ae_difference_pairing_eq_neg_dissipation hp h₁ h₂ he₁ he₂ hJ
  have hflux : Integrable (fun τ => fullDifferenceDissipation p ho (z₁ τ) (z₂ τ))
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    apply hi.neg.congr
    filter_upwards [hpair] with t ht
    change -((d₁ t - d₂ t) (w t)) = _
    rw [ht, neg_neg]
  refine ⟨hflux, ?_⟩
  intro s t hst
  have hE := henergy s t hst
  have hI : (∫ τ, (d₁ τ - d₂ τ) (w τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) =
      -(∫ τ, fullDifferenceDissipation p ho (z₁ τ) (z₂ τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) := by
    rw [← integral_neg]
    exact integral_congr_ae (hpair.filter_mono (ae_mono Measure.restrict_le_self))
  rw [hI] at hE
  linarith only [hE]

/-- Uniqueness in the entire full-energy class with common initial and lateral
data. No pointwise bounds or pre-assumed energy identity restrict the competitors. -/
private theorem full_energy_solution_eq
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    {f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ}
    {u₁ u₂ : PParabolic.FunctionSpaces.Evolution.HPath D b T} {z₁ z₂ : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho}
    {d₁ d₂ : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (h₁ : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp u₁ z₁ d₁)
    (h₂ : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp u₂ z₂ d₂)
    (he₁ : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp f z₁ d₁)
    (he₂ : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp f z₂ d₂)
    (hl : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.HasLateralAgreement hn p ho hb hp u₁ u₂)
    (hi : u₁ (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = u₂ (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) : u₁ = u₂ := by
  obtain ⟨_, henergy⟩ := full_difference_energy_identity hp hbt h₁ h₂ he₁ he₂ hl
  apply sub_eq_zero.mp
  apply ContinuousMap.ext
  intro t
  have hE := henergy (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t t.property.1
  have hzero : (u₁ - u₂) (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = 0 := sub_eq_zero.mpr hi
  rw [hzero, norm_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, sub_zero] at hE
  have hnonneg : 0 ≤ (∫ τ, fullDifferenceDissipation p ho (z₁ τ) (z₂ τ)
      ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t) :=
    integral_nonneg fun τ => fullDifferenceDissipation_nonneg (z₁ τ) (z₂ τ)
  have hnorm : ‖(u₁ - u₂) t‖^2 ≤ 0 := by linarith
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnorm (sq_nonneg _)))

/-- Assuming `hv` and `hw` give full-energy witnesses satisfying the homogeneous equation and
lateral agreement with `u`, the candidates `v` and `w` agree. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.homogeneous_candidate_eq
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    (u v w : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (hv : v (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = u (PParabolic.FunctionSpaces.Evolution.initialTime hbt) ∧
      PParabolic.FunctionSpaces.Internal.Legacy.Evolution.HasLateralAgreement hn p ho hb hp v u ∧
      ∃ z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho,
        ∃ d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb,
          PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp v z d ∧
          PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp (fun _ => 0) z d)
    (hw : w (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = u (PParabolic.FunctionSpaces.Evolution.initialTime hbt) ∧
      PParabolic.FunctionSpaces.Internal.Legacy.Evolution.HasLateralAgreement hn p ho hb hp w u ∧
      ∃ z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho,
        ∃ d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb,
          PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp w z d ∧
          PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp (fun _ => 0) z d) : w = v := by
  obtain ⟨hv₀, hvl, zv, dv, hvClass, hvPDE⟩ := hv
  obtain ⟨hw₀, hwl, zw, dw, hwClass, hwPDE⟩ := hw
  exact Wiener.Replacement.full_energy_solution_eq hp hbt hwClass hvClass hwPDE hvPDE
    (hwl.trans hp (hvl.symm hp)) (hw₀.trans hv₀.symm)

end Wiener.Replacement
