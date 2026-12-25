/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Existence.Rothe.Legacy.CData
import PParabolic.Existence.Rothe.Legacy.ShiftedFluxContinuity
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.DualPairingDifference
public import PParabolic.Existence.Rothe.Legacy.EulerOperator
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeInjection
import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.PenaltyDualProperties
import PParabolic.FunctionSpaces.GelfandTriple.GelfandEnergyLimit
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
import PParabolic.Existence.Rothe.Variational.GelfandEulerEstimate
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section

open MeasureTheory Filter Wiener
open scoped ENNReal

noncomputable section

namespace Wiener.Resolutivity.Obstacle

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.proveRN173C15_VNormedAddCommGroup {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup d.V := by
  have hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  change NormedAddCommGroup (PParabolic.MixedGraph p (D := d.D) hD)
  exact PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.proveRN173C15_VNormedSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ d.V := by
  have hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  change NormedSpace ℝ (PParabolic.MixedGraph p (D := d.D) hD)
  exact PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.proveRN173C15_VStarNormedAddCommGroup {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup (StrongDual ℝ d.V) := by
  have hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  change NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p (D := d.D) hD))
  exact @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ
    (PParabolic.MixedGraph p (D := d.D) hD) ℝ
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD)
    inferInstance inferInstance inferInstance (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD)
    inferInstance (RingHom.id ℝ) inferInstance

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.proveRN173C15_VStarNormedSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ (StrongDual ℝ d.V) := by
  have hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  change NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p (D := d.D) hD))
  exact @ContinuousLinearMap.toNormedSpace ℝ ℝ
    (PParabolic.MixedGraph p (D := d.D) hD) ℝ
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD).toSeminormedAddCommGroup
    inferInstance inferInstance inferInstance (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD)
    inferInstance (RingHom.id ℝ) inferInstance ℝ inferInstance inferInstance inferInstance

attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.proveRN173C15_XModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)

private theorem proveRN173C15_sourceTimeSubtypeMeasurePreserving (T : ℝ) :
    MeasurePreserving (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) (PParabolic.FunctionSpaces.timeMeasure T) := by
  refine ⟨continuous_subtype_val.measurable, ?_⟩
  change Measure.map (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ)
    (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) = volume.restrict (Set.Ioo 0 T)
  rw [PParabolic.FunctionSpaces.Evolution.timeMeasure]
  exact map_comap_subtype_coe measurableSet_Ioo volume

private abbrev proveRN173C15PairingResult {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (u : d.X) (f : ℝ → StrongDual ℝ
      (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)))
    (z : ℝ → PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    (mu : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (v : d.X) : Prop :=
    Integrable (fun t => f t (z t)) (PParabolic.FunctionSpaces.timeMeasure d.T) ∧
    Integrable (fun y => inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u y))
      (G (v - u) y)) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
    Integrable (fun y => d.q y * P (v - u) y) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
    Integrable (fun y => mu y * P (v - u) y) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
    Integrable (fun y => mu y * (P v y - d.psiExtension y)) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
    Integrable (fun y => mu y * (P u y - d.psiExtension y)) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)

private theorem proveRN173C15_pairings {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (u : d.X) (f : ℝ → StrongDual ℝ
      (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)))
    (hf : MemLp f p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T))
    (z : ℝ → PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    (hz : MemLp z p.q (PParabolic.FunctionSpaces.timeMeasure d.T))
    (mu : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hmuLp : MemLp (fun y : PParabolic.Space n × ℝ => mu y) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hQdual : MemLp (fun y : PParabolic.Space n × ℝ => d.q y) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hpsiMem : MemLp d.psiExtension p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hAMem : MemLp d.aExtension p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hδ : 2 < p.val → d.delta = 0) (v : d.X) :
    proveRN173C15PairingResult d P G u f z mu v := by
  let μ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  let ν := PParabolic.FunctionSpaces.timeMeasure d.T
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure μ := inferInstance
  let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  let hm := proveRN173C15_sourceTimeSubtypeMeasurePreserving d.T
  have hf_time : MemLp
      (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => f t.val) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := hf.comp_measurePreserving hm
  have hz_time : MemLp
      (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => z t.val) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := hz.comp_measurePreserving hm
  have htime_time : Integrable
      (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => f t.val (z t.val))
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) :=
    PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time
      (b := (0 : ℝ)) (T := d.T)
      (X := PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) p
      (d := fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => f t.val)
      (z := fun t => z t.val) hf_time hz_time
  have htime_v : Integrable (fun t => f t (z t)) ν := by
    change IntegrableOn (fun t : ℝ => f t (z t)) (Set.Ioo 0 d.T) volume
    rw [integrableOn_iff_comap_subtypeVal measurableSet_Ioo]
    change Integrable
      (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => f t.val (z t.val))
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)
    exact htime_time
  have hflux : MemLp
      (fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u y)) p.dual.q μ :=
    (PParabolic.Existence.Internal.shiftedFlux_integrability d.dimension_pos p d.delta hδ d.aExtension (G u)
      hAMem (Lp.memLp (G u)) 0 1).1
  have hflux_v : Integrable
      (fun y => inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u y))
        (G (v - u) y)) μ :=
    PParabolic.Analysis.Internal.integrable_dual_inner p hflux (Lp.memLp (G (v - u)))
  have hq_v : Integrable (fun y => d.q y * P (v - u) y) μ :=
    hQdual.integrable_mul (Lp.memLp (P (v - u)))
  have hmu_v : Integrable (fun y => mu y * P (v - u) y) μ :=
    hmuLp.integrable_mul (Lp.memLp (P (v - u)))
  have hmu_Pv : Integrable (fun y => mu y * P v y) μ :=
    hmuLp.integrable_mul (Lp.memLp (P v))
  have hmu_Pu : Integrable (fun y => mu y * P u y) μ :=
    hmuLp.integrable_mul (Lp.memLp (P u))
  have hmu_psi : Integrable (fun y => mu y * d.psiExtension y) μ :=
    hmuLp.integrable_mul hpsiMem
  have hmu_vpsi : Integrable (fun y => mu y * (P v y - d.psiExtension y)) μ := by
    have h := hmu_Pv.sub hmu_psi
    apply h.congr
    filter_upwards with y
    change mu y * P v y - mu y * d.psiExtension y =
      mu y * (P v y - d.psiExtension y)
    ring
  have hmu_upsi : Integrable (fun y => mu y * (P u y - d.psiExtension y)) μ := by
    have h := hmu_Pu.sub hmu_psi
    apply h.congr
    filter_upwards with y
    change mu y * P u y - mu y * d.psiExtension y =
      mu y * (P u y - d.psiExtension y)
    ring
  exact ⟨htime_v, hflux_v, hq_v, hmu_v, hmu_vpsi, hmu_upsi⟩

private theorem proveRN173C15_integral_sub
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (mu : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hmuLp : MemLp (fun y : PParabolic.Space n × ℝ => mu y) p.dual.q
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (u v : d.X) :
    (∫ y, mu y * P (v - u) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
      (∫ y, mu y * P v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) -
        (∫ y, mu y * P u y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  let μ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  let J : Lp ℝ p.q μ →L[ℝ] ℝ :=
    (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p.dual.q p.q (hmuLp.toLp mu)
  have hJint (w : d.X) : J (P w) = ∫ y, mu y * P w y ∂μ := by
    change (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p.dual.q p.q
      (hmuLp.toLp mu) (P w) = _
    calc
      _ = ∫ y, (hmuLp.toLp mu) y * P w y ∂μ :=
        ContinuousLinearMap.lpPairing_eq_integral
          (ContinuousLinearMap.mul ℝ ℝ) (hmuLp.toLp mu) (P w)
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [hmuLp.coeFn_toLp] with y hy
        exact congrArg (fun a : ℝ => a * P w y) hy
  calc
    _ = J (P (v - u)) := (hJint (v - u)).symm
    _ = J (P v) - J (P u) := by
      calc
        J (P (v - u)) = J (P v - P u) := congrArg (fun w : Lp ℝ p.q _ => J w) (P.map_sub v u)
        _ = J (P v) - J (P u) := map_sub J (P v) (P u)
    _ = _ := congrArg₂ (fun a b : ℝ => a - b) (hJint v) (hJint u)

private abbrev proveRN173C15ReactionResult
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (u : d.X) (du : d.XStar) (mu : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (v : d.X) : Prop :=
    (∫ y, mu y * P (v - u) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
      (∫ y, mu y * (P v y - d.psiExtension y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) -
        (∫ y, mu y * (P u y - d.psiExtension y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
    0 ≤ ∫ y, mu y * P (v - u) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d ∧
    ((∫ t, du t ((v - u).1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
      ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u y))
        (G (v - u) y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d -
      ∫ y, d.q y * P (v - u) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
      ∫ y, mu y * P (v - u) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d ∧
    (∫ t, du t ((v - u).1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
      ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u y))
        (G (v - u) y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d ≥
      ∫ y, d.q y * P (v - u) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d

private theorem proveRN173C15_reaction
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (u : d.X) (du : d.XStar) (mu : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hmuLp : MemLp (fun y : PParabolic.Space n × ℝ => mu y) p.dual.q
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hpsiMem : MemLp d.psiExtension p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hC14obstacle : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ P u y)
    (hC14reaction : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      0 ≤ mu y ∧ mu y ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y)
    (hC14equation : ∀ w : d.X,
      (∫ t, du t (w.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u y)) (G w y)
          ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
        ∫ y, (d.q y + mu y) * P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
    (hC14contact : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      mu y * (P u y - d.psiExtension y) = 0)
    (v : d.X) (hv : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ P v y)
    (hq_v : Integrable (fun y => d.q y * P (v - u) y) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hmu_v : Integrable (fun y => mu y * P (v - u) y) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) :
    proveRN173C15ReactionResult d P G u du mu v := by
  let μ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  let ν := PParabolic.FunctionSpaces.timeMeasure d.T
  let _ : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  have hmu_Pv : Integrable (fun y => mu y * P v y) μ :=
    hmuLp.integrable_mul (Lp.memLp (P v))
  have hmu_Pu : Integrable (fun y => mu y * P u y) μ :=
    hmuLp.integrable_mul (Lp.memLp (P u))
  have hmu_psi : Integrable (fun y => mu y * d.psiExtension y) μ :=
    hmuLp.integrable_mul hpsiMem
  have hVpsiInt : (∫ y, mu y * (P v y - d.psiExtension y) ∂μ) =
      (∫ y, mu y * P v y ∂μ) - (∫ y, mu y * d.psiExtension y ∂μ) := by
    calc
      _ = ∫ y, (mu y * P v y - mu y * d.psiExtension y) ∂μ := by
        apply integral_congr_ae
        filter_upwards with y
        ring
      _ = _ := integral_sub hmu_Pv hmu_psi
  have hUpsiInt : (∫ y, mu y * (P u y - d.psiExtension y) ∂μ) =
      (∫ y, mu y * P u y ∂μ) - (∫ y, mu y * d.psiExtension y ∂μ) := by
    calc
      _ = ∫ y, (mu y * P u y - mu y * d.psiExtension y) ∂μ := by
        apply integral_congr_ae
        filter_upwards with y
        ring
      _ = _ := integral_sub hmu_Pu hmu_psi
  have hmuSplit : (∫ y, mu y * P (v - u) y ∂μ) =
      (∫ y, mu y * (P v y - d.psiExtension y) ∂μ) -
        (∫ y, mu y * (P u y - d.psiExtension y) ∂μ) := by
    calc
      _ = (∫ y, mu y * P v y ∂μ) - (∫ y, mu y * P u y ∂μ) :=
        proveRN173C15_integral_sub d P mu hmuLp u v
      _ = ((∫ y, mu y * P v y ∂μ) - (∫ y, mu y * d.psiExtension y ∂μ)) -
          ((∫ y, mu y * P u y ∂μ) - (∫ y, mu y * d.psiExtension y ∂μ)) := by ring
      _ = _ := congrArg₂ (fun a b : ℝ => a - b) hVpsiInt.symm hUpsiInt.symm
  have hmuVpos : 0 ≤ᵐ[μ] fun y => mu y * (P v y - d.psiExtension y) := by
    filter_upwards [hC14reaction, hv] with y hy hvy
    exact mul_nonneg hy.1 (sub_nonneg.mpr hvy)
  have hmuUpos : 0 ≤ᵐ[μ] fun y => mu y * (P u y - d.psiExtension y) := by
    filter_upwards [hC14reaction, hC14obstacle] with y hy huy
    exact mul_nonneg hy.1 (sub_nonneg.mpr huy)
  have hmuVint : 0 ≤ ∫ y, mu y * (P v y - d.psiExtension y) ∂μ :=
    integral_nonneg_of_ae hmuVpos
  have hmuUint : (∫ y, mu y * (P u y - d.psiExtension y) ∂μ) = 0 :=
    integral_eq_zero_of_ae hC14contact
  have hmuSplitNonneg : 0 ≤ ∫ y, mu y * P (v - u) y ∂μ := by
    calc
      0 ≤ (∫ y, mu y * (P v y - d.psiExtension y) ∂μ) -
          (∫ y, mu y * (P u y - d.psiExtension y) ∂μ) := by
        linarith [hmuUint, hmuVint]
      _ = ∫ y, mu y * P (v - u) y ∂μ := hmuSplit.symm
  have hsum : (∫ y, (d.q y + mu y) * P (v - u) y ∂μ) =
      (∫ y, d.q y * P (v - u) y ∂μ) +
        (∫ y, mu y * P (v - u) y ∂μ) := by
    calc
      _ = ∫ y, (d.q y * P (v - u) y + mu y * P (v - u) y) ∂μ := by
        apply integral_congr_ae
        filter_upwards with y
        ring
      _ = _ := integral_add hq_v hmu_v
  have hVI := hC14equation (v - u)
  have hVI' : (∫ t, du t ((v - u).1 t) ∂ν) +
      ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u y))
        (G (v - u) y) ∂μ ≥ ∫ y, d.q y * P (v - u) y ∂μ := by
    linarith [hVI, hsum, hmuSplitNonneg]
  have hDifference :
      ((∫ t, du t ((v - u).1 t) ∂ν) +
        ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u y))
          (G (v - u) y) ∂μ -
        ∫ y, d.q y * P (v - u) y ∂μ) =
        ∫ y, mu y * P (v - u) y ∂μ := by
    let timePairing := ∫ t, du t ((v - u).1 t) ∂ν
    let fluxPairing := ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u y))
      (G (v - u) y) ∂μ
    let qPairing := ∫ y, d.q y * P (v - u) y ∂μ
    let totalPairing := ∫ y, (d.q y + mu y) * P (v - u) y ∂μ
    let muPairing := ∫ y, mu y * P (v - u) y ∂μ
    have hEquation : timePairing + fluxPairing = totalPairing := by
      simpa only [timePairing, fluxPairing, totalPairing] using hVI
    have hSum : totalPairing = qPairing + muPairing := by
      simpa only [totalPairing, qPairing, muPairing] using hsum
    have hDifference' : timePairing + fluxPairing - qPairing = muPairing := by
      linarith [hEquation, hSum]
    change timePairing + fluxPairing - qPairing = muPairing
    exact hDifference'
  exact ⟨hmuSplit, hmuSplitNonneg, hDifference, hVI'⟩

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C15_step1
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (_hP : ∀ w : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      P w (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (w.1 t) x)
    (_hG : ∀ w : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      G w (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (w.1 t) x)
    (u : d.X)
    (du : d.XStar)
    (mu : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hC14 :
      (∃ U : ℝ → d.H,
      ContinuousOn U (Set.Icc 0 d.T) ∧ U 0 = 0 ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
        U t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u t) ∧
      (∀ (w : d.V) (φ : ℝ → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Set.Ioo 0 d.T →
        (∫ t, du t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
          -(∫ t, inner ℝ
            (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u t)
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) *
            deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T))) ∧
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ P u y) ∧
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        0 ≤ mu y ∧ mu y ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y) ∧
      (∀ w : d.X,
      (∫ t, du t (w.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u y)) (G w y)
          ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
        ∫ y, (d.q y + mu y) * P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        mu y * (P u y - d.psiExtension y) = 0)) :
    ((∀ v : d.X, (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ P v y) →
      (∫ t, du t ((v - u).1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u y))
          (G (v - u) y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d ≥
        ∫ y, d.q y * P (v - u) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
    (∀ w : d.X,
      (∫ t, du t (w.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u y)) (G w y)
          ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
        ∫ y, (d.q y + mu y) * P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
    (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, 0 ≤ mu y ∧ mu y ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y) ∧
    (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      mu y * (P u y - d.psiExtension y) = 0)) ∧
    (∀ v : d.X, (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ P v y) →
      (∫ t, du t ((v - u).1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u y))
          (G (v - u) y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d ≥
        ∫ y, d.q y * P (v - u) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d ∧
      ((∫ t, du t ((v - u).1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u y))
          (G (v - u) y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d -
        ∫ y, d.q y * P (v - u) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
        ∫ y, mu y * P (v - u) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d ∧
      Integrable (fun t => du t ((v - u).1 t)) (PParabolic.FunctionSpaces.timeMeasure d.T) ∧
      Integrable (fun y => inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u y))
        (G (v - u) y)) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
      Integrable (fun y => d.q y * P (v - u) y) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
      Integrable (fun y => mu y * P (v - u) y) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
      Integrable (fun y => mu y * (P v y - d.psiExtension y))
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
      Integrable (fun y => mu y * (P u y - d.psiExtension y))
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
      (∫ y, mu y * P (v - u) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
        (∫ y, mu y * (P v y - d.psiExtension y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) -
        (∫ y, mu y * (P u y - d.psiExtension y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
      0 ≤ ∫ y, mu y * P (v - u) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  rcases hC14 with ⟨_hC14traceDerivative, hC14obstacle, hC14reaction,
    hC14equation, hC14contact⟩
  let μ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  let ν := PParabolic.FunctionSpaces.timeMeasure d.T
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure ν :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure μ := inferInstance
  let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  have hpsiMem : MemLp d.psiExtension p.q μ := by
    let hQ : IsOpen d.Q := PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_open d
    have hself : ∀ᵐ y ∂μ, y ∈ d.Q := by
      change ∀ᵐ y ∂((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)), y ∈ d.Q
      rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
      exact self_mem_ae_restrict hQ.measurableSet
    have hcont : ContinuousOn d.psiExtension (closure d.Q) :=
      d.psiExtension_smooth.continuous.continuousOn
    obtain ⟨Cpsi, hCpsi, hpsiBound⟩ :=
      PParabolic.Existence.Internal.Resolutivity.Obstacle.continuous_norm_bound_of_cData_closure d d.psiExtension hcont
    apply MemLp.of_bound d.psiExtension_smooth.continuous.measurable.aestronglyMeasurable Cpsi
    filter_upwards [hself] with y hy
    exact hpsiBound y (subset_closure hy)
  have hmuLp : MemLp (fun y : PParabolic.Space n × ℝ => mu y) p.dual.q μ :=
    (Lp.memLp mu).mono_exponent le_top
  have hQdual : MemLp (fun y : PParabolic.Space n × ℝ => d.q y) p.dual.q μ := by
    have htop : MemLp (fun y : PParabolic.Space n × ℝ => d.q y) ∞ μ := by
      change MemLp (d.q : PParabolic.Space n × ℝ → ℝ) ∞
        ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))
      rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
      exact Lp.memLp d.q
    exact htop.mono_exponent le_top
  have hAMem : MemLp d.aExtension p.q μ := by
    let hQ : IsOpen d.Q := PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_open d
    have hcont : ContinuousOn d.aExtension (closure d.Q) :=
      d.aExtension_smooth.continuousOn.mono d.aNeighborhood_contains_closedCylinder
    have hsmQ : AEStronglyMeasurable d.aExtension (volume.restrict d.Q) :=
      (hcont.mono subset_closure).aestronglyMeasurable hQ.measurableSet
    have hsm : AEStronglyMeasurable d.aExtension μ := by
      simpa [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure, PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d] using hsmQ
    obtain ⟨Ca, hCa, hAbound⟩ := PParabolic.Existence.Internal.Resolutivity.Obstacle.continuous_norm_bound_of_cData_closure d
      (fun y => ‖d.aExtension y‖) hcont.norm
    have hself : ∀ᵐ y ∂μ, y ∈ d.Q := by
      change ∀ᵐ y ∂((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)), y ∈ d.Q
      rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
      exact self_mem_ae_restrict hQ.measurableSet
    apply MemLp.of_bound hsm Ca
    filter_upwards [hself] with y hy
    have hb := hAbound y (subset_closure hy)
    simpa only [Real.norm_eq_abs, abs_norm] using hb
  have hδ : 2 < p.val → d.delta = 0 := by
    intro hp
    have h := d.delta_range
    rw [if_neg (not_le_of_gt hp)] at h
    exact h
  have hDetails : ∀ v : d.X,
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ P v y) →
      (∫ t, du t ((v - u).1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u y))
          (G (v - u) y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d ≥
        ∫ y, d.q y * P (v - u) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d ∧
      ((∫ t, du t ((v - u).1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u y))
          (G (v - u) y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d -
        ∫ y, d.q y * P (v - u) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
        ∫ y, mu y * P (v - u) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d ∧
      Integrable (fun t => du t ((v - u).1 t)) (PParabolic.FunctionSpaces.timeMeasure d.T) ∧
      Integrable (fun y => inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u y))
        (G (v - u) y)) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
      Integrable (fun y => d.q y * P (v - u) y) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
      Integrable (fun y => mu y * P (v - u) y) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
      Integrable (fun y => mu y * (P v y - d.psiExtension y))
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
      Integrable (fun y => mu y * (P u y - d.psiExtension y))
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
      (∫ y, mu y * P (v - u) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
        (∫ y, mu y * (P v y - d.psiExtension y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) -
        (∫ y, mu y * (P u y - d.psiExtension y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
      0 ≤ ∫ y, mu y * P (v - u) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
    intro v hv
    have hPairs : Wiener.Resolutivity.Obstacle.proveRN173C15PairingResult d P G u
        (du : ℝ → StrongDual ℝ (PParabolic.MixedGraph p
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))) ((v - u).1) mu v := by
      exact Wiener.Resolutivity.Obstacle.proveRN173C15_pairings d P G u
        (du : ℝ → StrongDual ℝ (PParabolic.MixedGraph p
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)))
        (Lp.memLp du) ((v - u).1) (Lp.memLp (v - u)) mu hmuLp hQdual hpsiMem hAMem hδ v
    obtain ⟨htime_v, hflux_v, hq_v, hmu_v, hmu_vpsi, hmu_upsi⟩ := hPairs
    have hReaction : Wiener.Resolutivity.Obstacle.proveRN173C15ReactionResult d P G u du mu v := by
      exact Wiener.Resolutivity.Obstacle.proveRN173C15_reaction d P G u du mu hmuLp hpsiMem hC14obstacle
        hC14reaction hC14equation hC14contact v hv hq_v hmu_v
    obtain ⟨hmuSplit, hmuSplitNonneg, hDifference, hVI'⟩ := hReaction
    exact ⟨hVI', hDifference, htime_v, hflux_v, hq_v, hmu_v, hmu_vpsi, hmu_upsi,
      hmuSplit, hmuSplitNonneg⟩
  have hVI : ∀ v : d.X, (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ P v y) →
      (∫ t, du t ((v - u).1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u y))
          (G (v - u) y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d ≥
        ∫ y, d.q y * P (v - u) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
    intro v hv
    exact (hDetails v hv).1
  exact ⟨⟨hVI, hC14equation, hC14reaction, hC14contact⟩, hDetails⟩

private theorem cData_C15
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hP : ∀ w : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      P w (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (w.1 t) x)
    (hG : ∀ w : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      G w (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (w.1 t) x)
    (u : d.X)
    (du : d.XStar)
    (mu : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hC14 :
      (∃ U : ℝ → d.H,
      ContinuousOn U (Set.Icc 0 d.T) ∧ U 0 = 0 ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
        U t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u t) ∧
      (∀ (w : d.V) (φ : ℝ → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Set.Ioo 0 d.T →
        (∫ t, du t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
          -(∫ t, inner ℝ
            (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u t)
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) *
            deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T))) ∧
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ P u y) ∧
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        0 ≤ mu y ∧ mu y ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y) ∧
      (∀ w : d.X,
      (∫ t, du t (w.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u y)) (G w y)
          ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
        ∫ y, (d.q y + mu y) * P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        mu y * (P u y - d.psiExtension y) = 0)) :
    (∀ v : d.X, (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ P v y) →
      (∫ t, du t ((v - u).1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u y))
          (G (v - u) y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d ≥
        ∫ y, d.q y * P (v - u) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
    (∀ w : d.X,
      (∫ t, du t (w.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u y)) (G w y)
          ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
        ∫ y, (d.q y + mu y) * P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
    (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, 0 ≤ mu y ∧ mu y ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y) ∧
    (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      mu y * (P u y - d.psiExtension y) = 0) := by
  exact (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C15_step1 d P G hP hG u du mu hC14).1

end Wiener.Resolutivity.Obstacle

end
