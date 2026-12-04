/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Analysis.Exponent
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeInjection
import PParabolic.Existence.Rothe.Legacy.CData
public import PParabolic.Existence.Rothe.Legacy.SmoothObstacleAdmissibility
import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
import PParabolic.Existence.Rothe.Legacy.BoundedResidualDual
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.ScalarPenaltyProperties
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.DualDifferenceLinearity
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.DualPairingDifference
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.PenaltyDualProperties
import PParabolic.Existence.Rothe.Legacy.EulerOperator
public import PParabolic.Existence.Rothe.Legacy.EulerScheme
public import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.FluxBase
public import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.FluxDual
import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.Reaction
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.ReactionCore
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.DualDecomposition
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.PairInjective
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.FluxPairing
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.QPairing
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.FluxUniform
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.EnergyCaseEstimates
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.EnergyControl
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.DivergencePairing
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
import PParabolic.Existence.Rothe.Legacy.EulerCellOperator
import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.ProductAndPairing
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

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Step2Holder {p : PParabolic.Exponent} :
    ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Step2DualFact {p : PParabolic.Exponent} : Fact (1 ≤ p.dual.q) :=
  ⟨p.dual.q_one_lt.le⟩

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Step2DualAdd {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ) inferInstance

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Step2DualSpace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedSpace ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD).toSeminormedAddCommGroup
    inferInstance inferInstance inferInstance (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD)
    inferInstance (RingHom.id ℝ) inferInstance ℝ inferInstance inferInstance inferInstance

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Step2CLMNormedSpace (E F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] : NormedSpace ℝ (E →L[ℝ] F) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (E := E) (F := F) (𝕜' := ℝ)

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Step2XModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Step2XTopology {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    TopologicalSpace d.X := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology d

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Step2TimeFinite (T : ℝ) : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure T) :=
  isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Step2SpatialFinite {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
  isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Step2ProductFinite {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    IsFiniteMeasure (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := inferInstance

private theorem cDataC10_step2_q_pairing
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (F : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hF : ∀ u, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      F u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.val t) x)
    (qLp : Lp ℝ p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hqRep : (qLp : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d : PParabolic.Space n × ℝ → ℝ))
    (v : PParabolic.FunctionSpaces.Internal.sourceTimeV p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T) :
    (∫ t, PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d) t (v.val t)
      ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
      ∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d y * F v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
  calc
    _ = ∫ y, qLp y * F v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d :=
      @PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceA6TimeDual_pairing_to_product n p d.D
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d) d.T
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d)
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d))
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection_source d) qLp hqRep v (F v) (hF v)
    _ = ∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d y * F v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
      apply integral_congr_ae
      filter_upwards [hqRep] with y hy
      exact congrArg (fun z : ℝ => z * F v y) hy

private theorem cDataC10_step2_dual_pairing_integrable {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (v : d.X) (g : d.XStar) :
    Integrable (fun t => g.val t (v.val t)) (PParabolic.FunctionSpaces.timeMeasure d.T) := by
  let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let _ : NormedAddCommGroup (PParabolic.MixedGraph p hD) :=
    PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
  let _ : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
    PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p hD
  let _ : CompleteSpace (PParabolic.MixedGraph p hD) :=
    PParabolic.FunctionSpaces.Internal.sourceMixedGraph_complete p hD
  exact (PParabolic.FunctionSpaces.Internal.BochnerFoundations.bochner_holder_dual_pairing
    (PParabolic.FunctionSpaces.timeMeasure d.T) p.q p.dual.q v g).1

private noncomputable def cDataTimeFluxOperatorNorm {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : ℝ :=
  ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxMapCore (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d)‖

private theorem cDataTimeFluxOperatorNorm_nonneg {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : 0 ≤ cDataTimeFluxOperatorNorm d := by
  unfold cDataTimeFluxOperatorNorm
  exact norm_nonneg (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxMapCore
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d))

private theorem cDataTimeFluxToDual_operator_bound {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p)
    (flux : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) :
    ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxToDual d flux‖ ≤
      ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxMapCore (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d)‖ * ‖flux‖ := by
  let hD := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let S := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxMapCore hD (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d)
  let E := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxSectionEquiv d
  let T := S.compLpL p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T)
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

private theorem cDataTimeFluxToDual_operator_bound_by_norm {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p)
    (flux : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) :
    ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxToDual d flux‖ ≤ cDataTimeFluxOperatorNorm d * ‖flux‖ := by
  change ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxToDual d flux‖ ≤
    ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxMapCore (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d)‖ * ‖flux‖
  exact cDataTimeFluxToDual_operator_bound d flux

private theorem cDataTimeFluxToDual_cData_bound {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (u : d.X) :
    ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxToDual d (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u)‖ ≤
      cDataTimeFluxOperatorNorm d * ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u‖ := by
  exact cDataTimeFluxToDual_operator_bound_by_norm d (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u)



private theorem cDataC10_step2_common_bound
    {α β γ : Type*} [NormedAddCommGroup α] [NormedAddCommGroup β]
    [NormedAddCommGroup γ]
    (flux : α) (mu : β) (reaction q f du : γ)
    (Kflux Kmu Kreact Kq Kdiv : ℝ)
    (hKflux : 0 ≤ Kflux) (hKmu : 0 ≤ Kmu) (hKreact : 0 ≤ Kreact)
    (hKq : 0 ≤ Kq) (hKdiv : 0 ≤ Kdiv)
    (hflux : ‖flux‖ ≤ Kflux) (hmu : ‖mu‖ ≤ Kmu)
    (hreaction : ‖reaction‖ ≤ Kreact) (hq : ‖q‖ ≤ Kq)
    (hf : ‖f‖ ≤ Kdiv * Kflux) (hdecomp : du = q + reaction - f) :
    let Ktotal := Kflux + Kmu + Kreact + Kq + Kdiv * Kflux
    0 ≤ Ktotal ∧ ‖flux‖ ≤ Ktotal ∧ ‖mu‖ ≤ Ktotal ∧
      ‖reaction‖ ≤ Ktotal ∧ ‖q‖ ≤ Ktotal ∧ ‖f‖ ≤ Ktotal ∧ ‖du‖ ≤ Ktotal := by
  dsimp only
  have hKdivTerm : 0 ≤ Kdiv * Kflux := mul_nonneg hKdiv hKflux
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact add_nonneg (add_nonneg (add_nonneg (add_nonneg hKflux hKmu) hKreact) hKq) hKdivTerm
  · calc
      ‖flux‖ ≤ Kflux := hflux
      _ ≤ Kflux + Kmu := le_add_of_nonneg_right hKmu
      _ ≤ (Kflux + Kmu) + Kreact := le_add_of_nonneg_right hKreact
      _ ≤ ((Kflux + Kmu) + Kreact) + Kq := le_add_of_nonneg_right hKq
      _ ≤ (((Kflux + Kmu) + Kreact) + Kq) + Kdiv * Kflux := le_add_of_nonneg_right hKdivTerm
  · calc
      ‖mu‖ ≤ Kmu := hmu
      _ ≤ Kflux + Kmu := le_add_of_nonneg_left hKflux
      _ ≤ (Kflux + Kmu) + Kreact := le_add_of_nonneg_right hKreact
      _ ≤ ((Kflux + Kmu) + Kreact) + Kq := le_add_of_nonneg_right hKq
      _ ≤ (((Kflux + Kmu) + Kreact) + Kq) + Kdiv * Kflux := le_add_of_nonneg_right hKdivTerm
  · calc
      ‖reaction‖ ≤ Kreact := hreaction
      _ ≤ (Kflux + Kmu) + Kreact := le_add_of_nonneg_left (add_nonneg hKflux hKmu)
      _ ≤ ((Kflux + Kmu) + Kreact) + Kq := le_add_of_nonneg_right hKq
      _ ≤ (((Kflux + Kmu) + Kreact) + Kq) + Kdiv * Kflux := le_add_of_nonneg_right hKdivTerm
  · calc
      ‖q‖ ≤ Kq := hq
      _ ≤ ((Kflux + Kmu) + Kreact) + Kq :=
        le_add_of_nonneg_left (add_nonneg (add_nonneg hKflux hKmu) hKreact)
      _ ≤ (((Kflux + Kmu) + Kreact) + Kq) + Kdiv * Kflux := le_add_of_nonneg_right hKdivTerm
  · calc
      ‖f‖ ≤ Kdiv * Kflux := hf
      _ ≤ (((Kflux + Kmu) + Kreact) + Kq) + Kdiv * Kflux :=
        le_add_of_nonneg_left (add_nonneg (add_nonneg (add_nonneg hKflux hKmu) hKreact) hKq)
  · rw [hdecomp]
    calc
      ‖q + reaction - f‖ ≤ ‖q + reaction‖ + ‖f‖ := norm_sub_le _ _
      _ ≤ (‖q‖ + ‖reaction‖) + ‖f‖ := by
        calc
          ‖q + reaction‖ + ‖f‖ = ‖f‖ + ‖q + reaction‖ := by ac_rfl
          _ ≤ ‖f‖ + (‖q‖ + ‖reaction‖) :=
            add_le_add_right (norm_add_le q reaction) _
          _ = (‖q‖ + ‖reaction‖) + ‖f‖ := by ac_rfl
      _ ≤ (Kq + Kreact) + (Kdiv * Kflux) :=
        add_le_add (add_le_add hq hreaction) hf
      _ ≤ Kflux + Kmu + Kreact + Kq + Kdiv * Kflux := by
        calc
          Kq + Kreact + Kdiv * Kflux = (Kreact + Kq) + Kdiv * Kflux := by ring
          _ ≤ ((Kflux + Kmu) + Kreact) + Kq + Kdiv * Kflux := by
            calc
              Kreact + Kq + Kdiv * Kflux ≤
                  Kreact + Kq + Kdiv * Kflux + (Kflux + Kmu) :=
                le_add_of_nonneg_right (add_nonneg hKflux hKmu)
              _ = ((Kflux + Kmu) + Kreact) + Kq + Kdiv * Kflux := by ring
          _ = Kflux + Kmu + Kreact + Kq + Kdiv * Kflux := by ring

private theorem cDataC10_step2_coefficient_memLp {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) :
    MemLp (Classical.choose (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerC5Parent d)) ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
      (Classical.choose (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerC5Parent d) : PParabolic.Space n × ℝ → ℝ) =ᵐ[
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d := by
  let h : PParabolic.Space n × ℝ → ℝ := Classical.choose (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerC5Parent d)
  have hC5Spec := Classical.choose_spec (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerC5Parent d)
  have hresProd : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      h y = max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0 := by
    change ∀ᵐ y ∂((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)),
      h y = max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0
    rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
    exact hC5Spec.2.2.1
  have hcoeff : h =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d := by
    filter_upwards [hresProd] with y hy
    change h y = max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0 at hy ⊢
    exact hy
  let μh : MemLp h ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    (memLp_congr_ae hcoeff).mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient_memLp d)
  exact ⟨μh, hcoeff⟩

private theorem cDataC10_step2_q_bound {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) :
    ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)‖ ≤
      d.T ^ (1 / p.dual.q.toReal) * (volume d.D).toReal ^ (1 / (2 : ℝ)) *
        ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d‖ := by
  exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10A6Dual_bound_of_pairing d.dimension_pos p
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_measure_pos d) d.T d.T_pos
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d))
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection_source d)

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC10_step2_base
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    : let h : PParabolic.Space n × ℝ → ℝ := Classical.choose (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerC5Parent d);
      let F : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
        Classical.choose (Classical.choose_spec (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerC5Parent d)).2.2.2;
      let sourceDivPairing :
          Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) → d.X → Prop :=
        fun flux v =>
          (∫ t, -(PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxToDual d flux t (v.val t))
            ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
            -∫ y, inner ℝ (flux y) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d v y)
              ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d;
      ∃ C : ℝ, 0 ≤ C ∧
      (∃ Cdiv : ℝ, 0 ≤ Cdiv ∧
        ∀ flux : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
          ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxToDual d flux‖ ≤ Cdiv * ‖flux‖) ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ 1 →
        ∀ u : d.X, ∀ du : d.XStar,
          ∀ U : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T,
          U (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) = 0 →
          (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u :
            ℝ → d.H) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
            (fun t => if ht : t ∈ Set.Ioo (0 : ℝ) d.T then
              U (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t, ht⟩) else 0) →
          PParabolic.Existence.Internal.Resolutivity.Obstacle.c3EvolutionDerivativeIdentity d u du →
          (∀ v : d.X,
            (∫ t, du.val t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
              ∫ y, inner ℝ (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u y)
                (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d +
              ∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y (F u y - d.psiExtension y) * F v y
                ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
              ∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d y * F v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) →
          ∃ mu : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
          ∃ reaction : d.XStar,
            ((mu : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
              fun y => -PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y
                (F u y - d.psiExtension y)) ∧
            (∀ v : d.X,
              (∫ t, reaction.val t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
                ∫ y, mu y * F v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
            ‖mu‖ ≤ ‖(PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient_memLp d).toLp
              (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d)‖ ∧
            ((PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[
              PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] fun y =>
                PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
                  (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d u y)) ∧
            du = (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
              (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d) : d.XStar) +
              reaction - PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxToDual d (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u) ∧
            ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u‖ ≤ C ∧
            ‖mu‖ ≤ C ∧
            ‖reaction‖ ≤ C ∧
            ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
              (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)‖ ≤ C ∧
            ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxToDual d (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u)‖ ≤ C ∧
            ‖du‖ ≤ C ∧
            ∀ v : d.X, sourceDivPairing (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u) v := by
  have hStep1 := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC10_step2_energy_control d
  obtain ⟨M, hM, hControl⟩ := hStep1
  let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let μν := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  let ν := PParabolic.FunctionSpaces.timeMeasure d.T
  let h : PParabolic.Space n × ℝ → ℝ := Classical.choose (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerC5Parent d)
  let F : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    Classical.choose (Classical.choose_spec (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerC5Parent d)).2.2.2
  let hCoefficientEvidence := Wiener.Resolutivity.Obstacle.cDataC10_step2_coefficient_memLp d
  let μh : MemLp h ∞ μν := hCoefficientEvidence.1
  have hcoeff : h =ᵐ[μν] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d := hCoefficientEvidence.2
  have hFSpec := Classical.choose_spec (Classical.choose_spec (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerC5Parent d)).2.2.2
  have hF := hFSpec.1
  let qMem : MemLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d : PParabolic.Space n × ℝ → ℝ)
      p.dual.q μν := (Lp.memLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d)).mono_exponent le_top
  let qLp : Lp ℝ p.dual.q μν := qMem.toLp
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d : PParabolic.Space n × ℝ → ℝ)
  have hqRep : (qLp : PParabolic.Space n × ℝ → ℝ) =ᵐ[μν]
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d : PParabolic.Space n × ℝ → ℝ) := qMem.coeFn_toLp
  have hQBound := Wiener.Resolutivity.Obstacle.cDataC10_step2_q_bound d
  let Kdiv : ℝ := Wiener.Resolutivity.Obstacle.cDataTimeFluxOperatorNorm d
  have hKdiv : 0 ≤ Kdiv := Wiener.Resolutivity.Obstacle.cDataTimeFluxOperatorNorm_nonneg d
  let Qdual : d.XStar :=
    PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D) hD d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)
  let hA6factor : ℝ := d.T ^ (1 / p.dual.q.toReal) *
      (volume d.D).toReal ^ (1 / (2 : ℝ))
  let hFluxData := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFlux_bound_of_gradient_uniform d M hM
  let Kflux : ℝ := Classical.choose hFluxData
  have hFluxDataSpec := Classical.choose_spec hFluxData
  have hKflux : 0 ≤ Kflux := hFluxDataSpec.1
  have hUniformFlux := hFluxDataSpec.2
  let Kmu : ℝ := ‖μh.toLp h‖
  let Kreact : ℝ :=
    d.T ^ (1 / p.dual.q.toReal) * (volume d.D).toReal ^ (1 / (2 : ℝ)) *
      ‖μh.toLp h‖
  let Kq : ℝ :=
    d.T ^ (1 / p.dual.q.toReal) * (volume d.D).toReal ^ (1 / (2 : ℝ)) *
      ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d‖
  let Ktotal : ℝ := Kflux + Kmu + Kreact + Kq + Kdiv * Kflux
  have hA6factor_nonneg : 0 ≤ hA6factor := by
    dsimp [hA6factor]
    exact mul_nonneg
      (Real.rpow_nonneg (le_of_lt d.T_pos) _)
      (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  have hKmu : 0 ≤ Kmu := norm_nonneg _
  have hKreact : 0 ≤ Kreact := by
    change 0 ≤ hA6factor * ‖μh.toLp h‖
    exact mul_nonneg hA6factor_nonneg (norm_nonneg _)
  have hKq : 0 ≤ Kq := by
    change 0 ≤ hA6factor * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d‖
    exact mul_nonneg hA6factor_nonneg (norm_nonneg _)
  have hKdivTerm : 0 ≤ Kdiv * Kflux := mul_nonneg hKdiv hKflux
  have hKtotal : 0 ≤ Ktotal := by
    dsimp only [Ktotal]
    exact add_nonneg
      (add_nonneg (add_nonneg (add_nonneg hKflux hKmu) hKreact) hKq) hKdivTerm
  refine ⟨Ktotal, hKtotal, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxToDual_fixed_bound d, ?_⟩
  intro epsilon he he1 u du U hU0 hUrep hDerivative hEquation
  have hPenaltySpec := (hFSpec.2.2 epsilon he).2
  let B := Classical.choose hPenaltySpec
  have hBSpec := Classical.choose_spec hPenaltySpec
  have hQNorm : ‖Qdual‖ ≤ Kq := by
    simpa only [Kq, hA6factor] using hQBound
  have hKreactEq : Kreact = hA6factor * Kmu := by
    dsimp [Kreact, Kmu, hA6factor]
  have hMuNormBound : ‖μh.toLp h‖ ≤ Kmu := by
    dsimp [Kmu]
    exact le_rfl
  have hDivBound : ∀ flux : Lp (PParabolic.HilbertVec n) p.dual.q μν,
      ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxToDual d flux‖ ≤ Kdiv * ‖flux‖ := by
    intro flux
    change ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxToDual d flux‖ ≤
      Wiener.Resolutivity.Obstacle.cDataTimeFluxOperatorNorm d * ‖flux‖
    exact Wiener.Resolutivity.Obstacle.cDataTimeFluxToDual_operator_bound_by_norm d flux
  exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC10_step2_caseWithControl d hD h F hF μh hcoeff qLp hqRep epsilon he
    B hBSpec.1 hBSpec.2.2.1 M hControl Kflux Kmu Kreact Kq Kdiv hUniformFlux
    hKflux hKmu hKreact hKq hKdiv hMuNormBound hKreactEq hQNorm hDivBound
    Ktotal (by rfl) u du U hU0 hUrep hDerivative hEquation

end Wiener.Resolutivity.Obstacle
end
