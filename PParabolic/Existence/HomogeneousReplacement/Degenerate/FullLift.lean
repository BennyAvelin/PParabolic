/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Existence.HomogeneousReplacement.Degenerate.FullComparison
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution
namespace Wiener.Evolution.HasDistributionalTimeDerivative
end Wiener.Evolution.HasDistributionalTimeDerivative
namespace Wiener.Evolution.IsFullEnergyWitness
end Wiener.Evolution.IsFullEnergyWitness
namespace Wiener.Replacement
end Wiener.Replacement


/-! Adding a zero-trace energy solution to a full energy lifting preserves the full energy class. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal

namespace Wiener.Evolution
variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}

private theorem distributionalTimeDerivative_neg
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {u : PParabolic.FunctionSpaces.Evolution.HPath D b T} {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (h : PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp u d) :
    PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp (-u) (fun t => -d t) := by
  intro v φ hφ hc hs
  have he := congrArg Neg.neg (h v φ hφ hc hs)
  change (∫ t, inner ℝ (-u.interior t) (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) *
    deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) = -(∫ t, -(d t v) * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
  simpa only [inner_neg_left, neg_mul, integral_neg, neg_neg] using he

/-- Addition retains the original all-test distributional derivative. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative.add
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {u₁ u₂ : PParabolic.FunctionSpaces.Evolution.HPath D b T}
    {d₁ d₂ : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (h₁ : PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp u₁ d₁)
    (h₂ : PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp u₂ d₂)
    (hd₁ : MemLp d₁ p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hd₂ : MemLp d₂ p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp (u₁ + u₂)
      (fun t => d₁ t + d₂ t) := by
  simpa only [sub_neg_eq_add] using
    h₁.sub hp (Wiener.Evolution.distributionalTimeDerivative_neg hp h₂) hd₁ hd₂.neg

/-- Full Sobolev Bochner membership and the original weak derivative are
preserved when adding a Dirichlet profile sharing a continuous H path. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness.add_dirichlet
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {u Z : PParabolic.FunctionSpaces.Evolution.HPath D b T} {z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho}
    {d e : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (hu : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp u z d)
    {w : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    (hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (he : MemLp e p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hJ : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp) = Z.interior t)
    (hZ : PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp Z e) :
    PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp (u + Z)
      (fun t => z t + PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (w t))
      (fun t => d t + e t) := by
  obtain ⟨hzu, hdu, hshare, hweak⟩ := hu
  have hwfull : MemLp (fun t => PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (w t))
      p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    (PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (hn := hn) (p := p)
      (ho := ho) (hb := hb)).comp_memLp' hw
  have hadd := hweak.add hp hZ hdu he
  have hnewd : MemLp (fun t => d t + e t) (ENNReal.ofReal p.conjugate)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    have he' : MemLp e (ENNReal.ofReal p.conjugate) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := he
    -- Retain the original dual topology for measurability; compare only norms
    -- with the normed-group subtraction lemma.
    refine ⟨hdu.1.add he'.1, ?_⟩
    have hs := (hdu.sub he'.neg).2
    refine lt_of_le_of_lt (eLpNorm_mono_enorm fun t => ?_) hs
    simp only [Pi.sub_apply, Pi.neg_apply, sub_neg_eq_add]
    exact le_rfl
  refine ⟨hzu.add hwfull, hnewd, ?_, hadd⟩
  filter_upwards [hshare, hJ] with t hzu hJt
  change ((z t).val.fst + (w t).scalarLp : Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D)) =ᵐ[_]
    (u.interior t + Z.interior t : PParabolic.FunctionSpaces.ValueLp D)
  filter_upwards [Lp.coeFn_add (z t).val.fst (w t).scalarLp,
    Lp.coeFn_add (u.interior t) (Z.interior t), hzu, (w t).toValueLp_ae hp]
    with x ha hb hz hwx
  rw [ha, hb]
  change (z t).val.fst x + (w t).scalarLp x = u.interior t x + Z.interior t x
  rw [hz, ← hwx, hJt]

/-- The same Dirichlet profile witnesses the lateral agreement after lifting. -/
theorem _root_.PParabolic.Existence.Internal.Evolution.hasLateralAgreement_add_dirichlet
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (u Z : PParabolic.FunctionSpaces.Evolution.HPath D b T) {w : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    (hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hJ : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp) = Z.interior t) :
    PParabolic.FunctionSpaces.Internal.Legacy.Evolution.HasLateralAgreement hn p ho hb hp (u + Z) u := by
  refine ⟨w, hw, ?_⟩
  filter_upwards [hJ] with t ht
  change (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp) = u.interior t + Z.interior t - u.interior t
  rw [ht]
  abel

end Wiener.Evolution

namespace Wiener.Replacement
open Wiener.Evolution
variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}

/-- Every spatial flux term in the original shifted equation is integrable. -/
private theorem integrable_full_shifted_flux_inner
    (z : PParabolic.Sobolev p ho) (w v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    Integrable (fun x => inner ℝ
      (PParabolic.Equation.pFlux p (z.val.snd x + w.gradientLp x) - PParabolic.Equation.pFlux p (z.val.snd x))
      (v.gradientLp x)) (PParabolic.FunctionSpaces.spatialMeasure D) := by
  have hnew := PParabolic.Equation.Internal.integrable_pFlux_inner p
    ((Lp.memLp z.val.snd).add (Lp.memLp w.gradientLp)) (Lp.memLp v.gradientLp)
  have hold := PParabolic.Equation.Internal.integrable_pFlux_inner p (Lp.memLp z.val.snd) (Lp.memLp v.gradientLp)
  exact (hnew.sub hold).congr (Eventually.of_forall fun x => (inner_sub_left _ _ _).symm)

/-- Adding the original forced and shifted equations gives the homogeneous PDE
on the literal sum of the full profile and the Dirichlet inclusion. -/
private theorem SatisfiesForcedEquation.add_dirichlet_shifted
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ} {z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho}
    {d e : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (hu : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp f z d)
    {w : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    (hshift : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      e t v + (∫ x, inner ℝ
        (PParabolic.Equation.pFlux p ((z t).val.snd x + (w t).gradientLp x) -
          PParabolic.Equation.pFlux p ((z t).val.snd x)) (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
        -(∫ x, f (x, t) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) x ∂PParabolic.FunctionSpaces.spatialMeasure D)) :
    PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp (fun _ => 0)
      (fun t => z t + PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (w t))
      (fun t => d t + e t) := by
  filter_upwards [hu, hshift] with t hut hst
  intro v
  have hnew := PParabolic.Equation.Internal.integrable_pFlux_inner p
    ((Lp.memLp (z t).val.snd).add (Lp.memLp (w t).gradientLp)) (Lp.memLp v.gradientLp)
  have hold := PParabolic.Equation.Internal.integrable_pFlux_inner p (Lp.memLp (z t).val.snd) (Lp.memLp v.gradientLp)
  have hsplit : (∫ x, inner ℝ
      (PParabolic.Equation.pFlux p ((z t).val.snd x + (w t).gradientLp x) - PParabolic.Equation.pFlux p ((z t).val.snd x))
      (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
      (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z t).val.snd x + (w t).gradientLp x))
        (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) -
      (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z t).val.snd x))
        (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
    simp only [Pi.add_apply] at hnew
    rw [← integral_sub hnew hold]
    exact integral_congr_ae (Eventually.of_forall fun x => inner_sub_left _ _ _)
  have hgrad : ((z t + PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (w t)).val.snd :
      PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => (z t).val.snd x + (w t).gradientLp x :=
    Lp.coeFn_add _ _
  have hsum : (∫ x, inner ℝ
      (PParabolic.Equation.pFlux p ((z t + PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (w t)).val.snd x))
      (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
      (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z t).val.snd x + (w t).gradientLp x))
      (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
    apply integral_congr_ae
    filter_upwards [hgrad] with x hx
    rw [hx]
  have hforced := hut v
  have hshifted := hst v
  rw [hsplit] at hshifted
  change d t v + e t v + _ = _
  rw [hsum]
  simp only [zero_mul, integral_zero]
  linarith only [hforced, hshifted]

/-- The actual zero-initial Dirichlet solution yields the entire candidate
conjunction after addition. This is the return operation, conditional on the
already constructed shifted solution, and asserts no existence theorem. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.homogeneous_candidate_of_shifted_solution
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    {u Z : PParabolic.FunctionSpaces.Evolution.HPath D b T} {z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho}
    {d e : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    {f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ}
    (hu : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp u z d)
    (huPDE : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp f z d)
    {w : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    (hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (he : MemLp e p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hJ : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp) = Z.interior t)
    (hZ : PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp Z e)
    (hZzero : Z (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = 0)
    (hshift : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      e t v + (∫ x, inner ℝ
        (PParabolic.Equation.pFlux p ((z t).val.snd x + (w t).gradientLp x) -
          PParabolic.Equation.pFlux p ((z t).val.snd x)) (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
        -(∫ x, f (x, t) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) x ∂PParabolic.FunctionSpaces.spatialMeasure D)) :
    (u + Z) (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = u (PParabolic.FunctionSpaces.Evolution.initialTime hbt) ∧
      PParabolic.FunctionSpaces.Internal.Legacy.Evolution.HasLateralAgreement hn p ho hb hp (u + Z) u ∧
      ∃ z' : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho,
        ∃ d' : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb,
          PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp (u + Z) z' d' ∧
          PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp (fun _ => 0) z' d' := by
  refine ⟨?_, PParabolic.Existence.Internal.Evolution.hasLateralAgreement_add_dirichlet hp u Z hw hJ,
    (fun t => z t + PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (w t)),
    (fun t => d t + e t), hu.add_dirichlet hp hw he hJ hZ,
    (Wiener.Replacement.SatisfiesForcedEquation.add_dirichlet_shifted (hu := huPDE) hp hshift)⟩
  change u (PParabolic.FunctionSpaces.Evolution.initialTime hbt) + Z (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = u (PParabolic.FunctionSpaces.Evolution.initialTime hbt)
  rw [hZzero, add_zero]

end Wiener.Replacement
