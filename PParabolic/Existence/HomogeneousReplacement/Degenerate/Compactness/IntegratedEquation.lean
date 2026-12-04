/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Existence.HomogeneousReplacement.Degenerate.Compactness.LinearizedEquation
namespace Wiener
end Wiener
namespace Wiener.Replacement
end Wiener.Replacement
namespace Wiener.Replacement.Compactness
end Wiener.Replacement.Compactness


/-! Full Lp(I;V) tests of the linearized equation, and its full-interval
physical energy. Actual joint scalar representatives are produced by Fubini. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace Wiener.Replacement.Compactness
open Evolution

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T E : ℝ}

/-- A single continuous map supplies the literal joint scalar representative
of every original time-V class. It uses the original spatial scalar carrier. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.Compactness.exists_jointScalarMap
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) :
    ∃ S : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) →L[ℝ]
        Lp ℝ p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T),
      ∀ v, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        S v (x, t) = (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v t)) hp x) := by
  obtain ⟨e, _, hinv⟩ := PParabolic.FunctionSpaces.Internal.Evolution.exists_spaceTimeLp_equiv_iteratedLp hb b T (E := ℝ) p
  let J := PParabolic.FunctionSpaces.DirichletSpace.scalarLpContinuousLinearMap (hn := hn) (p := p) (ho := ho) (hb := hb)
  let S := e.symm.toLinearIsometry.toContinuousLinearMap.comp (J.compLpL p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
  refine ⟨S, ?_⟩
  intro v
  filter_upwards [hinv (J.compLpL p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) v), J.coeFn_compLpL v] with t ht hv
  rw [hv] at ht
  filter_upwards [ht, (v t).toValueLp_ae hp] with x hx hvalue
  exact hx.symm.trans hvalue.symm

/-- The AE all-V linearized equation extends to every original Bochner V test.
All three integrability statements are produced from their original Lp norms. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.Compactness.integrated_linear_equation
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (d : Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (F : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (r : Lp ℝ p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (G : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) →ₗᵢ[ℝ]
      Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hG : ∀ v, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, G v (x, t) = (v t).gradientLp x)
    (S : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) →L[ℝ]
      Lp ℝ p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hS : ∀ v, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, S v (x, t) = (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v t)) hp x))
    (heq : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      d t v + (∫ x, inner ℝ (F (x, t)) (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
        ∫ x, r (x, t) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D)
    (v : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    Integrable (fun t => d t (v t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
    Integrable (fun xt => inner ℝ (F xt) (G v xt)) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
    Integrable (fun xt => r xt * S v xt) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
    (∫ t, d t (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) +
      (∫ xt, inner ℝ (F xt) (G v xt) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) =
        ∫ xt, r xt * S v xt ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  have hd := PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p (Lp.memLp d) (Lp.memLp v)
  have hf := PParabolic.Analysis.Internal.integrable_dual_inner p (Lp.memLp F) (Lp.memLp (G v))
  have hr := (Lp.memLp r).integrable_mul (Lp.memLp (S v))
  have hpoint : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      d t (v t) + (∫ x, inner ℝ (F (x, t)) (G v (x, t)) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
        ∫ x, r (x, t) * S v (x, t) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
    filter_upwards [heq, hG v, hS v] with t ht hg hs
    have hflux' : (∫ x, inner ℝ (F (x, t)) (G v (x, t)) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
        ∫ x, inner ℝ (F (x, t)) ((v t).gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
      apply integral_congr_ae
      filter_upwards [hg] with x hx
      rw [hx]
    have hsource : (∫ x, r (x, t) * S v (x, t) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
        ∫ x, r (x, t) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v t)) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
      apply integral_congr_ae
      filter_upwards [hs] with x hx
      rw [hx]
    rw [hflux', hsource]
    exact ht (v t)
  refine ⟨hd, hf, hr, ?_⟩
  have hfub : (∫ xt, inner ℝ (F xt) (G v xt) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) =
      ∫ t, ∫ x, inner ℝ (F (x, t)) (G v (x, t)) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
    simpa only [PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure] using! integral_prod_symm _ hf
  have hrub : (∫ xt, r xt * S v xt ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) =
      ∫ t, ∫ x, r (x, t) * S v (x, t) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
    simpa only [PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure] using! integral_prod_symm (fun xt => r xt * S v xt) hr
  rw [hfub, hrub, ← integral_add hd hf.integral_prod_right]
  exact integral_congr_ae hpoint

end Wiener.Replacement.Compactness
