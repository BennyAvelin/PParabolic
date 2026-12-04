/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.GelfandTriple.SpatialDualOperators
public import PParabolic.FunctionSpaces.Lp.FiniteLpCoordinates
public import PParabolic.Analysis.LpDuality.Representation
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletGradientRange
import Mathlib.Analysis.Normed.Module.HahnBanach
public import PParabolic.Equation.Operator.FluxLpContinuity
public import PParabolic.Equation.Evolution.Equation
namespace Wiener
end Wiener
namespace Wiener.Replacement
end Wiener.Replacement
namespace Wiener.Replacement.Compactness
end Wiener.Replacement.Compactness


/-! Actual flux-density representatives of original V-star elements. Finite
coordinates and scalar Lp duality represent an ambient gradient functional;
Hahn–Banach extends each original V-star functional to that ambient space.
Only existence with a fixed finite norm constant is needed for compactness. -/

public section
noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal
namespace Wiener.Replacement.Compactness

private theorem exists_finiteTarget_dual_density_constant
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (μ : Measure α) [IsFiniteMeasure μ] (p : PParabolic.Exponent) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : StrongDual ℝ (Lp E p.q μ),
      ∃ g : Lp E p.dual.q μ, ‖g‖ ≤ C * ‖L‖ ∧
        ∀ v : Lp E p.q μ, L v = ∫ x, inner ℝ (g x) (v x) ∂μ := by
  classical
  let b := stdOrthonormalBasis ℝ E
  let I := PParabolic.FunctionSpaces.Internal.FiniteLpCoordinates.injectionLp b.toBasis p μ
  let Id := PParabolic.FunctionSpaces.Internal.FiniteLpCoordinates.injectionLp b.toBasis p.dual μ
  let Q := PParabolic.FunctionSpaces.Internal.FiniteLpCoordinates.coordinateLp b.toBasis p μ
  let C := ∑ i, ‖Id i‖ * ‖I i‖
  refine ⟨C, Finset.sum_nonneg (fun i _ => mul_nonneg (norm_nonneg (Id i)) (norm_nonneg (I i))), ?_⟩
  intro L
  have hex (i) : ∃ g : Lp ℝ p.dual.q μ,
      (∀ h : Lp ℝ p.q μ, (L.comp (I i)) h = ∫ x, g x * h x ∂μ) ∧
        ‖g‖ ≤ ‖L.comp (I i)‖ :=
    PParabolic.Analysis.Internal.LpDuality.exists_integral_representation p (L.comp (I i))
  choose g hg using hex
  let G : Lp E p.dual.q μ := ∑ i, Id i (g i)
  have hG : ‖G‖ ≤ C * ‖L‖ := by
    calc
      _ ≤ ∑ i, ‖Id i (g i)‖ := norm_sum_le _ _
      _ ≤ ∑ i, (‖Id i‖ * ‖I i‖) * ‖L‖ := by
        apply Finset.sum_le_sum
        intro i _
        calc
          _ ≤ ‖Id i‖ * ‖g i‖ := (Id i).le_opNorm _
          _ ≤ ‖Id i‖ * (‖L‖ * ‖I i‖) :=
            mul_le_mul_of_nonneg_left ((hg i).2.trans (L.opNorm_comp_le (I i))) (norm_nonneg (Id i))
          _ = _ := by ring
      _ = _ := (Finset.sum_mul _ _ _).symm
  let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  let P := (innerSL ℝ (E := E)).lpPairing μ p.dual.q p.q
  have hterm (i) (v : Lp E p.q μ) : P (Id i (g i)) v = L (I i (Q i v)) := by
    rw [show P (Id i (g i)) v = ∫ x, inner ℝ (Id i (g i) x) (v x) ∂μ from
      ContinuousLinearMap.lpPairing_eq_integral _ _ _]
    change (∫ x, inner ℝ (Id i (g i) x) (v x) ∂μ) = (L.comp (I i)) (Q i v)
    rw [(hg i).1]
    apply integral_congr_ae
    filter_upwards [PParabolic.FunctionSpaces.Internal.FiniteLpCoordinates.coeFn_injectionLp b.toBasis p.dual μ i (g i),
      PParabolic.FunctionSpaces.Internal.FiniteLpCoordinates.coeFn_coordinateLp b.toBasis p μ i v] with x hi hq
    rw [hi, real_inner_smul_left, hq]
    congr 1
    exact (b.repr_apply_apply (v x) i).symm
  refine ⟨G, hG, ?_⟩
  intro v
  rw [← show P G v = ∫ x, inner ℝ (G x) (v x) ∂μ from
    ContinuousLinearMap.lpPairing_eq_integral _ _ _]
  dsimp only [G]
  rw [map_sum, _root_.sum_apply]
  simp_rw [hterm]
  rw [← map_sum]
  exact congrArg L (PParabolic.FunctionSpaces.Internal.FiniteLpCoordinates.coordinate_reconstruction b.toBasis p μ v)

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D}

/-- Every original V-star element has an actual original spatial flux density.
The constant precedes all dual elements and does not depend on a mesh. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.Compactness.exists_dual_density_constant :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d : PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb,
      ∃ g : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D),
        ‖g‖ ≤ C * ‖d‖ ∧ PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual g = d := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨C, hC, hrep⟩ := Wiener.Replacement.Compactness.exists_finiteTarget_dual_density_constant
    (E := PParabolic.HilbertVec n) (PParabolic.FunctionSpaces.spatialMeasure D) p
  refine ⟨C, hC, ?_⟩
  intro d
  let e := PParabolic.FunctionSpaces.DirichletSpace.gradientRangeLinearIsometryEquiv
    (hn := hn) (p := p) (ho := ho) (hb := hb)
  let L := d.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hL : ‖L‖ ≤ ‖d‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro v
    exact (d.le_opNorm (e.symm v)).trans_eq (by rw [e.symm.norm_map])
  obtain ⟨F, hF, hFnorm⟩ := exists_extension_norm_eq
    (PParabolic.FunctionSpaces.DirichletSpace.gradientRangeSubmodule (hn := hn) (p := p) (ho := ho) (hb := hb)) L
  obtain ⟨g, hg, hpair⟩ := hrep F
  refine ⟨g, hg.trans (mul_le_mul_of_nonneg_left (hFnorm.trans_le hL) hC), ?_⟩
  apply ContinuousLinearMap.ext
  intro v
  rw [PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual_apply]
  exact (hpair v.gradientLp).symm.trans ((hF (e v)).trans (by
    change d (e.symm (e v)) = d v
    rw [e.symm_apply_apply]))

end Wiener.Replacement.Compactness
