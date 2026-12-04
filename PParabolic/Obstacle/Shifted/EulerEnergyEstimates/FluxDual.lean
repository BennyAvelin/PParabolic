/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Analysis.Exponent
import PParabolic.Existence.Rothe.Legacy.CData
import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
public import PParabolic.Existence.Rothe.Legacy.EulerOperator
import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.ProductAndPairing
import PParabolic.Equation.Operator.FluxLpContinuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Module.Basic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace Wiener.Resolutivity.Obstacle

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10FluxDualHolder {p : PParabolic.Exponent} :
    ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10FluxDualFact {p : PParabolic.Exponent} : Fact (1 ≤ p.dual.q) :=
  ⟨p.dual.q_one_lt.le⟩

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10FluxDualGraphAdd {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : NormedAddCommGroup (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10FluxDualGraphSpace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10FluxDualGraphDualAdd {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : NormedAddCommGroup (PParabolic.MixedGraph p hD))
    inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ) inferInstance

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10FluxDualGraphDualSpace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedSpace ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : SeminormedAddCommGroup (PParabolic.MixedGraph p hD))
    inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ) inferInstance
    ℝ inferInstance inferInstance inferInstance

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10FluxDualCLMNormedSpace (E F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] : NormedSpace ℝ (E →L[ℝ] F) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ)
    (E := E) (F := F) (𝕜' := ℝ)

/-- The time flux dual is the source divergence functional of the product flux. -/
noncomputable def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxToDual {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p)
    (flux : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) : d.XStar :=
  PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxTimeDualCore (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxSectionEquiv d flux)

private theorem cDataTimeFluxToDual_eq_core {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p)
    (flux : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxToDual d flux =
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxTimeDualCore (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxSectionEquiv d flux) := rfl

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxToDual_fixed_bound {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ flux : Lp (PParabolic.HilbertVec n) p.dual.q
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
      ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxToDual d flux‖ ≤ C * ‖flux‖ := by
  let hD := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let S := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxMapCore hD
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d)
  let E := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxSectionEquiv d
  let T := S.compLpL p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T)
  refine ⟨‖S‖, norm_nonneg S, ?_⟩
  intro flux
  have hnorm : ‖E flux‖ = ‖flux‖ := E.norm_map flux
  dsimp [PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxToDual, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxTimeDualCore]
  calc
    ‖T (E flux)‖ ≤ ‖T‖ * ‖E flux‖ := T.le_opNorm _
    _ ≤ ‖S‖ * ‖flux‖ := by
      calc
        ‖T‖ * ‖E flux‖ ≤ ‖T‖ * ‖flux‖ :=
          mul_le_mul_of_nonneg_left hnorm.le (norm_nonneg T)
        _ ≤ ‖S‖ * ‖flux‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.norm_compLpL_le S)
            (norm_nonneg _)

end Wiener.Resolutivity.Obstacle
end
