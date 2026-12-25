/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Existence.HomogeneousReplacement.Degenerate.Existence.FiniteEnergy
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.Limit.ShiftedMinty
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
namespace Wiener
end Wiener
namespace Wiener.Replacement
end Wiener.Replacement
namespace Wiener.Replacement.Construction
end Wiener.Replacement.Construction


/-! Original-data shifted evolution existence. The discrete family, finite
equations, finite energy, common limits, diagonal and Minty identity are all
constructed in the proof. -/

public section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
namespace Wiener.Replacement.Construction
open Evolution Evolution.StrongTimeAveraging Compactness

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}

/-- The actual shifted solution for an arbitrary original rough Lp shift and
bounded measurable forcing. The derivative lives in the original V-star. -/
private theorem exists_shifted_solution_bounded
    (hp2 : 2 < p.val) (hbt : b < T)
    (a : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n)
    (ha : MemLp a p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (hf : AEStronglyMeasurable f (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    {M : ℝ} (hbound : ∀ᵐ xt ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, |f xt| ≤ M) :
    ∃ (Z : PParabolic.FunctionSpaces.Evolution.HPath D b T) (w : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
      (e : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb),
      MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧ MemLp e p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp2)) = Z.interior t) ∧
      PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp2) Z e ∧
      Z (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = 0 ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
        e t v + (∫ x, inner ℝ
          (PParabolic.Equation.pFlux p (a (x, t) + (w t).gradientLp x) - PParabolic.Equation.pFlux p (a (x, t)))
          (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
          -(∫ x, f (x, t) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp2) x)
            ∂PParabolic.FunctionSpaces.spatialMeasure D)) := by
  classical
  let hp := PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp2
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by dsimp [PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure]; infer_instance
  obtain ⟨C, E, _, _, hproduce⟩ := PParabolic.Existence.Internal.Replacement.exists_givenEuler_profile_family p
  obtain ⟨F, u, w, _, _, _, _, _, hfamily⟩ :=
    hproduce hn hp2 ho hb hbt a ha (fun x t => f (x, t)) hf hbound
  let Q := ∫ t, ‖F t‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T
  let A := (2 * C / PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant p) * Q
  let B := E * ((∫ xt, ‖a xt‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) + A + Q)
  let H := 2 * C * Q
  have hu (j : ℕ) : u j = PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp (w j) :=
    PParabolic.Existence.Internal.Replacement.Compactness.eq_valueKnots hp (w j) (u j) (hfamily j).1 (hfamily j).2.1
  have hV (j : ℕ) : PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (j + 1) * ∑ k, ‖w j k‖ ^ p.val ≤ A := by
    have h := (hfamily j).2.2.2.2.2.1
    rw [PParabolic.FunctionSpaces.Internal.Evolution.integral_norm_rpow_uniformStepProfile] at h
    exact h
  have hD (j : ℕ) : (∫ t, ‖PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative hn p ho hb hp hbt (Nat.succ_pos j)
      (PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp (w j)) t‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ B := by
    rw [← hu j]
    exact (hfamily j).2.2.2.2.2.2.1
  have hH (j : ℕ) (k) : ‖PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp (w j) k‖ ^ 2 ≤ H := by
    rw [← hu j]
    exact (hfamily j).2.2.2.1 k
  have hJ (j : ℕ) : (∑ k : Fin (j + 1),
      ‖PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp (w j) k.succ - PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp (w j) k.castSucc‖ ^ 2) ≤ H := by
    rw [← hu j]
    exact (hfamily j).2.2.2.2.1
  have hfLp : MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    PParabolic.Existence.Internal.Replacement.givenForcing_memLp p hb (f := fun x t => f (x, t)) hf hbound
  have hr : MemLp (fun xt => -f xt) p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := hfLp.neg
  let r := hr.toLp (fun xt => -f xt)
  have heach (j : ℕ) : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative hn p ho hb hp hbt (Nat.succ_pos j) (PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp (w j)) t v +
        (∫ x, inner ℝ (PParabolic.Existence.Internal.Replacement.Compactness.averageDensity p.dual hb hbt (Nat.succ_pos j)
          (PParabolic.Existence.Internal.Replacement.Compactness.shiftedFluxClass (ha.toLp a) (PParabolic.Existence.Internal.Replacement.Compactness.jointGradient hbt (Nat.succ_pos j) (w j))) (x, t))
          (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
        ∫ x, PParabolic.Existence.Internal.Replacement.Compactness.averageDensity p.dual hb hbt (Nat.succ_pos j) r (x, t) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D := by
    have he : ∀ t (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb),
        PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative hn p ho hb hp hbt (Nat.succ_pos j) (PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp (w j)) t v +
          PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt (Nat.succ_pos j)
            (fun s => ∫ x, inner ℝ (PParabolic.Existence.Internal.Replacement.shiftedStepProductFlux hbt (Nat.succ_pos j) a (w j) (x, s))
              (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) t =
          PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt (Nat.succ_pos j)
            (fun s => ∫ x, -f (x, s) * v.scalarLp x ∂PParabolic.FunctionSpaces.spatialMeasure D) t := by
      rcases hfamily j with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, heq, _⟩
      intro t v
      rw [← hu j]
      have heq' := heq t v
      convert heq' using 1
      change (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (j + 1))⁻¹ * (∫ τ, (∫ x, -f (x, τ) * v.scalarLp x
        ∂PParabolic.FunctionSpaces.spatialMeasure D) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure _ _) =
        -((PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (j + 1))⁻¹ * (∫ τ, (∫ x, f (x, τ) * v.scalarLp x
          ∂PParabolic.FunctionSpaces.spatialMeasure D) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure _ _))
      simp only [neg_mul, integral_neg, mul_neg]
    have hh := PParabolic.Existence.Internal.Replacement.Construction.finite_density_equation hp hbt (Nat.succ_pos j)
      (PParabolic.Existence.Internal.Replacement.memLp_shiftedStepProductFlux hbt (Nat.succ_pos j) ha (w j)) hr
      (PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative hn p ho hb hp hbt (Nat.succ_pos j) (PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp (w j))) he
    rw [PParabolic.Existence.Internal.Replacement.Compactness.shiftedFluxClass_step_eq a ha hbt (Nat.succ_pos j) (w j)]
    exact hh
  have heq := ae_all_iff.mpr heach
  obtain ⟨S, hS⟩ := PParabolic.Existence.Internal.Replacement.Compactness.exists_jointScalarMap (hn := hn) (ho := ho) (hb := hb) (b := b) (T := T) hp
  have hfinite (j : ℕ) := PParabolic.Existence.Internal.Replacement.Construction.finite_product_energy_le hp hbt (Nat.succ_pos j) (w j)
    (PParabolic.Existence.Internal.Replacement.Compactness.shiftedFluxClass (ha.toLp a) (PParabolic.Existence.Internal.Replacement.Compactness.jointGradient hbt (Nat.succ_pos j) (w j))) r S hS (heach j)
  obtain ⟨L, Z, hshare, hzero, _, _, hderiv, _⟩ :=
    PParabolic.Existence.Internal.Replacement.Compactness.exists_common_limits_with_energy_path hp2 hp hbt w a ha A B H H hV hD hH hJ
  have hdiag := L.diagonal_of_discrete_equations r A hV hH S hS heq hfinite
  have hdiag' : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      (∫ xt, inner ℝ (PParabolic.Equation.Internal.Replacement.shiftedFlux p ((ha.toLp a) xt)
        (PParabolic.Existence.Internal.Replacement.Compactness.jointGradient hbt (Nat.succ_pos (L.index j)) (w (L.index j)) xt))
        (PParabolic.Existence.Internal.Replacement.Compactness.jointGradient hbt (Nat.succ_pos (L.index j)) (w (L.index j)) xt)
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ≤
      (∫ xt, inner ℝ (L.flux xt) (L.gradient L.profile xt) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) + ε := by
    intro ε hε
    filter_upwards [hdiag ε hε] with j hj
    have he : (∫ xt, inner ℝ (PParabolic.Existence.Internal.Replacement.Compactness.shiftedFluxClass (ha.toLp a)
        (PParabolic.Existence.Internal.Replacement.Compactness.jointGradient hbt (Nat.succ_pos (L.index j)) (w (L.index j))) xt)
        (PParabolic.Existence.Internal.Replacement.Compactness.jointGradient hbt (Nat.succ_pos (L.index j)) (w (L.index j)) xt)
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) = _ :=
      integral_congr_ae ((PParabolic.Existence.Internal.Replacement.Compactness.shiftedFluxClass_ae (ha.toLp a)
        (PParabolic.Existence.Internal.Replacement.Compactness.jointGradient hbt (Nat.succ_pos (L.index j)) (w (L.index j)))).mono
          fun xt hx => congrArg (fun y => inner ℝ y
            (PParabolic.Existence.Internal.Replacement.Compactness.jointGradient hbt (Nat.succ_pos (L.index j)) (w (L.index j)) xt)) hx)
    exact he.symm.trans_le hj
  have hident := (PParabolic.Existence.Internal.Replacement.shifted_minty_identification_unaveraged p (ha.toLp a)
    (fun j => PParabolic.Existence.Internal.Replacement.Compactness.jointGradient hbt (Nat.succ_pos (L.index j)) (w (L.index j)))
    (L.gradient L.profile) L.flux L.weak_gradient L.weak_flux hdiag').2
  have hlinear := L.linearized_equation_of_discrete_equations r A hV heq
  refine ⟨Z, (fun t => L.profile t), (fun t => L.derivative t), Lp.memLp _, Lp.memLp _,
    hshare, hderiv, hzero, ?_⟩
  filter_upwards [hlinear, PParabolic.Existence.Internal.Evolution.ae_spatial_sections_of_ae_spaceTime hident,
    PParabolic.Existence.Internal.Evolution.ae_spatial_sections_of_ae_spaceTime ha.coeFn_toLp,
    PParabolic.Existence.Internal.Evolution.ae_spatial_sections_of_ae_spaceTime hr.coeFn_toLp,
    L.gradient_sections L.profile] with t ht hi ha' hr' hg
  intro v
  have hflux : (∫ x, inner ℝ (L.flux (x, t)) (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
      ∫ x, inner ℝ (PParabolic.Equation.pFlux p (a (x, t) + (L.profile t).gradientLp x) - PParabolic.Equation.pFlux p (a (x, t)))
        (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
    apply integral_congr_ae
    filter_upwards [hi, ha', hg] with x hx hax hgx
    rw [hx, hax, hgx]
    rfl
  have hsource : (∫ x, r (x, t) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
      -(∫ x, f (x, t) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [hr'] with x hx
    change r (x, t) = -f (x, t) at hx
    rw [hx, neg_mul]
  have he := (ht v).2.2.trans hsource
  rw [hflux] at he
  exact he

/-- L-infinity original forcing supplies the bounded-data construction above;
no selected bound or finite exponent membership is an extra premise. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.Construction.exists_shifted_solution
    (hp2 : 2 < p.val) (hbt : b < T)
    (a : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n)
    (ha : MemLp a p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (hf : MemLp f ⊤ (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)) :
    ∃ (Z : PParabolic.FunctionSpaces.Evolution.HPath D b T) (w : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
      (e : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb),
      MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧ MemLp e p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp2)) = Z.interior t) ∧
      PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp2) Z e ∧
      Z (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = 0 ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
        e t v + (∫ x, inner ℝ
          (PParabolic.Equation.pFlux p (a (x, t) + (w t).gradientLp x) - PParabolic.Equation.pFlux p (a (x, t)))
          (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
          -(∫ x, f (x, t) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp2) x)
            ∂PParabolic.FunctionSpaces.spatialMeasure D)) := by
  exact Wiener.Replacement.Construction.exists_shifted_solution_bounded hp2 hbt a ha f hf.aestronglyMeasurable
    ((ae_le_lpNorm_exponent_top hf).mono fun xt hx => by simpa only [Real.norm_eq_abs] using hx)

end Wiener.Replacement.Construction
