/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

import PParabolic.Analysis.ConjugateExponent
public import PParabolic.FunctionSpaces.ParabolicSobolev.Gelfand
import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
public import PParabolic.Existence.Rothe.Variational.EulerApproximationBounds
import PParabolic.Existence.CauchyDirichlet.GraphSpacePoincareAndShiftedFlux
import PParabolic.FunctionSpaces.ParabolicSobolev.BoundedOpenEnergyPath
import PParabolic.FunctionSpaces.TimeDependent.AffineBoundaryIdentity
import PParabolic.FunctionSpaces.TimeDependent.AffinePrimitive
import PParabolic.FunctionSpaces.TimeDependent.InitialTraceLimit
import PParabolic.FunctionSpaces.GelfandTriple.AbstractEnergy.InitialTrace
import PParabolic.FunctionSpaces.TimeDependent.AffineProfiles
import PParabolic.Existence.Rothe.Variational.EulerTerminalWeakLimit
import PParabolic.FunctionSpaces.TimeDependent.StepProfiles
import Mathlib.Analysis.InnerProductSpace.Dual
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet


/-! The endpoint trace and terminal lower bound for the affine
Euler sequence, on the full bounded-open graph carrier. -/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology ContDiff

noncomputable section

namespace Wiener.Resolutivity.Dirichlet

local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12EndpointHelper_exponent_q_fact (p : PParabolic.Exponent) : Fact (1 ≤ p.q) :=
  ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12EndpointHelper_exponent_dual_q_fact (p : PParabolic.Exponent) : Fact (1 ≤ p.dual.q) :=
  ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12EndpointHelper_exponent_holder (p : PParabolic.Exponent) : ENNReal.HolderConjugate p.q p.dual.q :=
  p.holder_conjugate
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12EndpointHelper_exponent_holder_reverse (p : PParabolic.Exponent) : ENNReal.HolderConjugate p.dual.q p.q :=
  p.holder_conjugate.symm
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12EndpointHelper_sourceGraphAddGroup {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) : NormedAddCommGroup (PParabolic.MixedGraph p hD) := inferInstance
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12EndpointHelper_sourceGraphSpace {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD

private theorem source_mixed_map_affineProfile
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : ℝ} (hab : a < b) {K : ℕ} (hK : 0 < K)
    (L : E →L[ℝ] F) (z : Fin (K + 1) → E) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b) :
    L (PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab hK z t) =
      PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab hK (fun k => L (z k)) t := by
  simp only [PParabolic.FunctionSpaces.Internal.Evolution.affineProfile, map_add, map_sum, map_smul, map_sub]

/-- Right-step Bochner class of the same graph-valued Euler knots. -/
def _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12StepGraphTimeLp {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (z : Fin (N + 1) → PParabolic.MixedGraph p hD) :
    Lp (PParabolic.MixedGraph p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
  (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab hN (fun k => z k.succ) p.q).toLp
    (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab hN (fun k => z k.succ))

/-- Affine interpolation of the graph knots. -/
def _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12AffineGraphTimeLp
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    {a b : ℝ} (hab : a < b) {K : ℕ} (hK : 0 < K)
    (z : Fin (K + 1) → PParabolic.MixedGraph p hD) :
    Lp (PParabolic.MixedGraph p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
  (PParabolic.Existence.Internal.Evolution.memLp_affineProfile hab hK z p.q).toLp
    (fun t => PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab hK z (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))

/-- The canonical dual-valued source derivative of the affine graph path. -/
def _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12AffineGraphDerivative
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    {a b : ℝ} (hab : a < b) {K : ℕ} (hK : 0 < K)
    (z : Fin (K + 1) → PParabolic.MixedGraph p hD) :
    PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD) :=
  fun t =>
    let k := PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hab hK t
    PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD
      ((PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b K)⁻¹ • (z k.succ - z k.castSucc)))

/-- The Bochner class of the source affine derivative. -/
def _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12AffineGraphDerivativeTimeLp
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    {a b : ℝ} (hab : a < b) {K : ℕ} (hK : 0 < K)
    (z : Fin (K + 1) → PParabolic.MixedGraph p hD) :
    Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
  (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab hK
    (fun k => PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD
      ((PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b K)⁻¹ • (z k.succ - z k.castSucc)))) p.dual.q).toLp
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12AffineGraphDerivative p hD hab hK z)

private theorem dd12_memLp_affineGraphDerivative
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    {a b : ℝ} (hab : a < b) {K : ℕ} (hK : 0 < K)
    (z : Fin (K + 1) → PParabolic.MixedGraph p hD) :
    MemLp (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12AffineGraphDerivative p hD hab hK z) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
  PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab hK
    (fun k => PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD
      ((PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b K)⁻¹ • (z k.succ - z k.castSucc)))) p.dual.q

/-- The scalar observation of the actual affine derivative against a graph
vector and a smooth time test. -/
def _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12AffineDerivativeObservation
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    {a b : ℝ} (hab : a < b) (M : ℕ → ℕ) (hM : ∀ j, 0 < M j)
    (z : (j : ℕ) → Fin (M j + 1) → PParabolic.MixedGraph p hD)
    (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ) (j : ℕ) : ℝ :=
  ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
    PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (hM j)
      (fun k => (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (M j))⁻¹ *
        (inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (z j k.succ))
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) -
          inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (z j k.castSucc))
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v))) t * φ t.val
    ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b

private abbrev DD12WeakDistributional {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {a b : ℝ}
    (u : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (d : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD)) :=
  ∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, d t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
      -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
        inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)

private abbrev DD12AffineWeakLimit {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {a b : ℝ} (hab : a < b)
    (M : ℕ → ℕ) (hM : ∀ j, 0 < M j)
    (z : (j : ℕ) → Fin (M j + 1) → PParabolic.MixedGraph p hD)
    (u : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :=
  ∀ L : Lp (PParabolic.MixedGraph p hD) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) →L[ℝ] ℝ,
    Tendsto (fun j => L (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12AffineGraphTimeLp p hD hab (hM j) (z j))) atTop
      (𝓝 (L (hu.toLp u)))

private abbrev DD12DerivativeWeakLimit {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {a b : ℝ} (hab : a < b)
    (M : ℕ → ℕ) (hM : ∀ j, 0 < M j)
    (z : (j : ℕ) → Fin (M j + 1) → PParabolic.MixedGraph p hD)
    (d : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD)) :=
  ∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) φ →
    Tendsto (fun j => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12AffineDerivativeObservation p hD hab M hM z v φ j)
      atTop (𝓝 (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, d t v * φ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b))

/-- Pairing the actual graph affine path against a graph test has the full
source endpoint integration-by-parts identity. -/
private theorem dd12_affine_boundary_identity
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    {a b : ℝ} (hab : a < b) {K : ℕ} (hK : 0 < K)
    (z : Fin (K + 1) → PParabolic.MixedGraph p hD)
    (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
      PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab hK
        (fun k => inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (z k))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v)) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) * deriv φ t.val
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
      inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (z (Fin.last K)))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * φ b -
        inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (z 0))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * φ a -
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
          PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab hK
            (fun k => (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b K)⁻¹ *
              (inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (z k.succ))
                (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) -
               inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (z k.castSucc))
                (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v))) t * φ t.val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
  let hknots : Fin (K + 1) → PParabolic.FunctionSpaces.ValueLp D :=
    fun k => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (z k)
  let L : PParabolic.FunctionSpaces.ValueLp D →L[ℝ] ℝ :=
    (innerSL ℝ).flip (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v)
  have hscalar := PParabolic.FunctionSpaces.Internal.Evolution.integral_affineProfile_mul_deriv_boundary
    hab hK (fun k => L (hknots k)) φ hφ
  have hcoeff : ∀ k : Fin (K + 1),
      L (hknots k) = inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (z k))
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) := by
    intro k
    change ((innerSL ℝ) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (z k)))
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) = _
    exact innerSL_apply_apply ℝ _ _
  simp only [hcoeff] at hscalar
  simpa [PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile_apply] using hscalar

private theorem dd12_initial_affine_test_sum
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    {a b : ℝ} (hab : a < b) {K : ℕ} (hK : 0 < K)
    (z : Fin (K + 1) → PParabolic.MixedGraph p hD)
    (v : PParabolic.MixedGraph p hD) (hzero : z 0 = 0) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
      PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab hK
        (fun k => inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (z k))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v)) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) *
          deriv (PParabolic.FunctionSpaces.Internal.Evolution.initialTraceTest a b) t.val
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) +
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab hK
        (fun k => (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b K)⁻¹ *
          (inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (z k.succ))
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) -
           inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (z k.castSucc))
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v))) t *
          PParabolic.FunctionSpaces.Internal.Evolution.initialTraceTest a b t.val
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) = 0 := by
  have he := dd12_affine_boundary_identity p hD hab hK z v
    (PParabolic.FunctionSpaces.Internal.Evolution.initialTraceTest a b)
    (PParabolic.FunctionSpaces.Internal.Evolution.contDiff_initialTraceTest a b)
  simp only [PParabolic.FunctionSpaces.Internal.Evolution.initialTraceTest_initial hab,
    PParabolic.FunctionSpaces.Internal.Evolution.initialTraceTest_terminal, hzero, map_zero, inner_zero_left,
    zero_mul, mul_zero, sub_zero] at he
  linarith only [he]

private theorem dd12_terminal_affine_test_sum
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    {a b : ℝ} (hab : a < b) {K : ℕ} (hK : 0 < K)
    (z : Fin (K + 1) → PParabolic.MixedGraph p hD)
    (v : PParabolic.MixedGraph p hD) (hzero : z 0 = 0) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
      PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab hK
        (fun k => inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (z k))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v)) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) *
          deriv (PParabolic.Existence.Internal.Evolution.terminalTraceTest a b) t.val
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) +
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab hK
        (fun k => (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b K)⁻¹ *
          (inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (z k.succ))
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) -
           inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (z k.castSucc))
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v))) t *
          PParabolic.Existence.Internal.Evolution.terminalTraceTest a b t.val
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
      inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (z (Fin.last K)))
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) := by
  have he := dd12_affine_boundary_identity p hD hab hK z v
    (PParabolic.Existence.Internal.Evolution.terminalTraceTest a b)
    (PParabolic.Existence.Internal.Evolution.contDiff_terminalTraceTest a b)
  simp only [PParabolic.Existence.Internal.Evolution.terminalTraceTest_initial,
    PParabolic.Existence.Internal.Evolution.terminalTraceTest_terminal hab, hzero, map_zero, inner_zero_left,
    mul_zero, sub_zero] at he
  linarith only [he]

private theorem dd12_tendsto_inner_of_dense_range
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (J : F → E) (hJ : DenseRange J) (x : ℕ → E) (y : E) (C : ℝ)
    (hC : ∀ j, ‖x j‖ ≤ C)
    (h : ∀ v, Tendsto (fun j => inner ℝ (x j) (J v)) atTop
      (𝓝 (inner ℝ y (J v)))) (w : E) :
    Tendsto (fun j => inner ℝ (x j) w) atTop (𝓝 (inner ℝ y w)) := by
  have hC0 : 0 ≤ C := (norm_nonneg (x 0)).trans (hC 0)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let B := C + ‖y‖ + 1
  have hB : 0 < B := by dsimp [B]; positivity
  obtain ⟨v, hv⟩ := hJ.exists_dist_lt w
    (div_pos hε (mul_pos (by norm_num : (0 : ℝ) < 2) hB))
  rw [dist_eq_norm] at hv
  have he := (Metric.tendsto_nhds.mp (h v)) (ε / 2) (half_pos hε)
  filter_upwards [he] with j hj
  rw [Real.dist_eq] at hj ⊢
  have hx := norm_inner_le_norm (𝕜 := ℝ) (x j) (w - J v)
  have hy := norm_inner_le_norm (𝕜 := ℝ) y (w - J v)
  rw [Real.norm_eq_abs] at hx hy
  have hc : |inner ℝ (x j) (w - J v)| ≤ C * ‖w - J v‖ :=
    hx.trans (mul_le_mul_of_nonneg_right (hC j) (norm_nonneg _))
  have heq : inner ℝ (x j) w - inner ℝ y w =
      inner ℝ (x j) (w - J v) +
        (inner ℝ (x j) (J v) - inner ℝ y (J v)) - inner ℝ y (w - J v) := by
    rw [inner_sub_right, inner_sub_right]
    ring
  have hsmall : (C + ‖y‖) * ‖w - J v‖ < ε / 2 := by
    have hb := (mul_lt_mul_of_pos_left hv hB)
    have hid : B * (ε / (2 * B)) = ε / 2 := by field_simp
    rw [hid] at hb
    have hle : (C + ‖y‖) * ‖w - J v‖ ≤ B * ‖w - J v‖ :=
      mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (norm_nonneg _)
    exact hle.trans_lt hb
  rw [heq]
  have hab : |inner ℝ (x j) (w - J v) +
      (inner ℝ (x j) (J v) - inner ℝ y (J v)) - inner ℝ y (w - J v)| ≤
      |inner ℝ (x j) (w - J v)| +
        |inner ℝ (x j) (J v) - inner ℝ y (J v)| +
        |inner ℝ y (w - J v)| :=
    (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  rw [add_mul] at hsmall
  linarith only [hab, hc, hy, hj, hsmall]

private theorem dd12_eventually_norm_sq_le_of_inner_tendsto
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : ℕ → E) (y : E)
    (h : ∀ w, Tendsto (fun j => inner ℝ (x j) w) atTop
      (𝓝 (inner ℝ y w))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ‖y‖ ^ 2 ≤ ‖x j‖ ^ 2 + ε := by
  have he := (h y).eventually
    (lt_mem_nhds (show inner ℝ y y - ε / 2 < inner ℝ y y by linarith))
  filter_upwards [he] with j hj
  rw [real_inner_self_eq_norm_sq] at hj
  have hn := sq_nonneg ‖x j - y‖
  rw [norm_sub_sq_real] at hn
  nlinarith [hj, hn]

private theorem dd12_norm_sq_liminf_of_inner_tendsto
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : ℕ → E) (y : E) (C : ℝ) (hC : ∀ j, ‖x j‖ ≤ C)
    (h : ∀ w, Tendsto (fun j => inner ℝ (x j) w) atTop
      (𝓝 (inner ℝ y w))) :
    ‖y‖ ^ 2 ≤ liminf (fun j => ‖x j‖ ^ 2) atTop := by
  have heps : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      ‖y‖ ^ 2 ≤ ‖x j‖ ^ 2 + ε := by
    intro ε hε
    exact dd12_eventually_norm_sq_le_of_inner_tendsto x y h hε
  let e : ℕ → ℝ := fun j => ‖x j‖ ^ 2
  have hC0 : 0 ≤ C := (norm_nonneg (x 0)).trans (hC 0)
  have hUpper : ∀ j, e j ≤ C ^ 2 := by
    intro j
    exact (sq_le_sq₀ (norm_nonneg _) hC0).mpr (hC j)
  have hCobounded : IsCoboundedUnder (· ≥ ·) atTop e := by
    refine ⟨C ^ 2, ?_⟩
    intro a ha
    have ha' : ∀ᶠ j in atTop, e j ≥ a :=
      (Filter.eventually_map).mp ha
    obtain ⟨j, hja⟩ := ha'.exists
    exact le_trans hja (hUpper j)
  have hBounded : IsBoundedUnder (· ≥ ·) atTop e := by
    refine ⟨0, ?_⟩
    rw [Filter.eventually_map]
    filter_upwards with j
    exact sq_nonneg ‖x j‖
  rw [Filter.le_liminf_iff hCobounded hBounded]
  intro a ha
  let ε := (‖y‖ ^ 2 - a) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  filter_upwards [heps ε hε] with j hj
  dsimp [ε] at hj
  linarith

private theorem dd12_hpath_weak_derivative
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    {a b : ℝ} {u : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD}
    {d : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD)}
    (U : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (hrep : (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t)) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure a b] (fun t => PParabolic.FunctionSpaces.Evolution.HPath.interior U t))
    (hweak : DD12WeakDistributional p hD u d) :
    ∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
        inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior U t)
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, d t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
  intro v φ hφ hc hs
  have he := hweak v φ hφ hc hs
  have hInt : (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
      inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior U t)
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
        inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
    apply integral_congr_ae
    filter_upwards [hrep] with t ht
    exact congrArg (fun x => inner ℝ x (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val)
      ht.symm
  linarith only [he, hInt]

private theorem dd12_initial_boundary_scalar
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) {a b : ℝ} (hab : a < b)
    (U : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    {u : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD}
    (hrep : (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t)) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure a b] (fun t => PParabolic.FunctionSpaces.Evolution.HPath.interior U t))
    {d : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD)}
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hweak : DD12WeakDistributional p hD u d)
    (v : PParabolic.MixedGraph p hD) :
    inner ℝ (U (PParabolic.FunctionSpaces.Evolution.initialTime hab)) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) =
      -((∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
          inner ℝ (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) *
            deriv (PParabolic.FunctionSpaces.Internal.Evolution.initialTraceTest a b) t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) +
        ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, d t v * PParabolic.FunctionSpaces.Internal.Evolution.initialTraceTest a b t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
  let φ := PParabolic.FunctionSpaces.Internal.Evolution.initialTraceTest a b
  have hφ : ContDiffOn ℝ 1 φ (Icc a b) :=
    (PParabolic.FunctionSpaces.Internal.Evolution.contDiff_initialTraceTest a b).of_le (by norm_num) |>.contDiffOn
  let hweakU := dd12_hpath_weak_derivative p hD U hrep hweak
  have hboundary := PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.integral_inner_mul_deriv_boundary_C1
    (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion_injective p hD)
    (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion_dense p hD hDb) hab p U hd hweakU v hφ
  simp only [φ, PParabolic.FunctionSpaces.Internal.Evolution.initialTraceTest_initial hab,
    PParabolic.FunctionSpaces.Internal.Evolution.initialTraceTest_terminal, mul_zero, mul_one, zero_sub] at hboundary
  linarith only [hboundary]

private theorem dd12_terminal_boundary_scalar
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) {a b : ℝ} (hab : a < b)
    (U : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    {u : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD}
    (hrep : (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t)) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure a b] (fun t => PParabolic.FunctionSpaces.Evolution.HPath.interior U t))
    {d : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD)}
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hweak : DD12WeakDistributional p hD u d)
    (v : PParabolic.MixedGraph p hD) :
    inner ℝ (U (PParabolic.FunctionSpaces.Evolution.terminalTime hab)) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) =
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
        inner ℝ (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) *
          deriv (PParabolic.Existence.Internal.Evolution.terminalTraceTest a b) t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) +
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, d t v * PParabolic.Existence.Internal.Evolution.terminalTraceTest a b t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
  let φ := PParabolic.Existence.Internal.Evolution.terminalTraceTest a b
  have hφ : ContDiffOn ℝ 1 φ (Icc a b) :=
    (PParabolic.Existence.Internal.Evolution.contDiff_terminalTraceTest a b).of_le (by norm_num) |>.contDiffOn
  let hweakU := dd12_hpath_weak_derivative p hD U hrep hweak
  have hboundary := PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.integral_inner_mul_deriv_boundary_C1
    (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion_injective p hD)
    (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion_dense p hD hDb) hab p U hd hweakU v hφ
  simp only [φ, PParabolic.Existence.Internal.Evolution.terminalTraceTest_initial,
    PParabolic.Existence.Internal.Evolution.terminalTraceTest_terminal hab, mul_zero, mul_one, sub_zero] at hboundary
  linarith only [hboundary]

private theorem dd12_extract_A3_path
    {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b)
    {u : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD}
    {d : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD)}
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hweak : DD12WeakDistributional p hD u d) :
    ∃ U : PParabolic.FunctionSpaces.Evolution.HPath D a b,
      (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t)) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure a b] (fun t => PParabolic.FunctionSpaces.Evolution.HPath.interior U t) := by
  obtain ⟨U, hU, _⟩ :=
    PParabolic.FunctionSpaces.Internal.Resolutivity.Dirichlet.sourceA3_bounded_open_parent hn p D hD hDb hab hu hd hweak
  exact ⟨U, hU.1⟩

private theorem dd12_initial_scalar_zero_of_integral
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) {a b : ℝ} (hab : a < b)
    (U : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    {u : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD}
    (hrep : (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t)) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure a b] (fun t => PParabolic.FunctionSpaces.Evolution.HPath.interior U t))
    {d : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD)}
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hweak : DD12WeakDistributional p hD u d)
    (v : PParabolic.MixedGraph p hD)
    (hzeroInt :
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
        inner ℝ (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) *
          deriv (PParabolic.FunctionSpaces.Internal.Evolution.initialTraceTest a b) t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) +
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, d t v * PParabolic.FunctionSpaces.Internal.Evolution.initialTraceTest a b t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b = 0) :
    inner ℝ (U (PParabolic.FunctionSpaces.Evolution.initialTime hab)) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) = 0 := by
  have hformula := dd12_initial_boundary_scalar p hD hDb hab U hrep hd hweak v
  rw [hzeroInt] at hformula
  simpa using hformula

private theorem dd12_time_test_inner_affinePath
    {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ} (p : PParabolic.Exponent)
    (hbt : a < b) {K : ℕ} (hK : 0 < K)
    (z : Fin (K + 1) → PParabolic.FunctionSpaces.ValueLp D) (v : PParabolic.FunctionSpaces.ValueLp D) (φ : ℝ → ℝ)
    (hφ : Continuous φ)
    (hf : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a b =>
      PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt hK z (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) p.q
        (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :
    PParabolic.FunctionSpaces.Internal.Evolution.timeLpTestFunctional (b := a) (T := b) p
      ((innerSL ℝ).flip v) φ hφ (hf.toLp
        (fun t : PParabolic.FunctionSpaces.Evolution.Time a b =>
          PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt hK z (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
        PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt hK (fun k => inner ℝ (z k) v)
          (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
  rw [PParabolic.FunctionSpaces.Internal.Evolution.timeLpTestFunctional_toLp]
  apply integral_congr_ae
  filter_upwards with t
  simp only [ContinuousLinearMap.flip_apply, innerSL_apply_apply]
  rw [PParabolic.FunctionSpaces.Internal.Evolution.inner_affinePath]

private theorem dd12_time_test_closedPath
    {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ} (p : PParabolic.Exponent)
    (U : PParabolic.FunctionSpaces.Evolution.HPath D a b) (L : PParabolic.FunctionSpaces.ValueLp D →L[ℝ] ℝ)
    (φ : ℝ → ℝ) (hφ : Continuous φ) :
    PParabolic.FunctionSpaces.Internal.Evolution.timeLpTestFunctional (b := a) (T := b) p L φ hφ
      (PParabolic.FunctionSpaces.Internal.Evolution.closedPathTimeLp p U) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
        L (PParabolic.FunctionSpaces.Evolution.HPath.interior U t) * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
  rw [PParabolic.FunctionSpaces.Internal.Evolution.timeLpTestFunctional_apply]
  apply integral_congr_ae
  filter_upwards [PParabolic.FunctionSpaces.Internal.Evolution.closedPathTimeLp_coeFn p U] with t ht
  rw [ht]
  rfl

private theorem dd12_initial_trace_pairing_zero
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) {a b : ℝ} (hab : a < b)
    (M : ℕ → ℕ) (hM : ∀ j, 0 < M j)
    (z : (j : ℕ) → Fin (M j + 1) → PParabolic.MixedGraph p hD)
    (U : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    {u : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD}
    (hrep : (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t)) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure a b] (fun t => PParabolic.FunctionSpaces.Evolution.HPath.interior U t))
    {d : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD)}
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hweak : DD12WeakDistributional p hD u d)
    (hAlimit : ∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ →
      Tendsto (fun j => ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
        PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (hM j)
          (fun k => inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (z j k))
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v)) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) *
          deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)
        atTop (𝓝 (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
          inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior U t)
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)))
    (hBlimit : ∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ →
      Tendsto (fun j => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12AffineDerivativeObservation p hD hab M hM z v φ j)
        atTop (𝓝 (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, d t v * φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)))
    (hzero : ∀ j, z j 0 = 0) :
    ∀ v : PParabolic.MixedGraph p hD,
      inner ℝ (U (PParabolic.FunctionSpaces.Evolution.initialTime hab)) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) = 0 := by
  intro v
  let μ := PParabolic.FunctionSpaces.Evolution.timeMeasure a b
  let J : PParabolic.MixedGraph p hD →L[ℝ] PParabolic.FunctionSpaces.ValueLp D := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD
  let φ₀ : ℝ → ℝ := PParabolic.FunctionSpaces.Internal.Evolution.initialTraceTest a b
  have hφ₀ : ContDiff ℝ (⊤ : ℕ∞) φ₀ := PParabolic.FunctionSpaces.Internal.Evolution.contDiff_initialTraceTest a b
  let hknots (j : ℕ) : Fin (M j + 1) → PParabolic.FunctionSpaces.ValueLp D := fun k => J (z j k)
  let A (j : ℕ) := ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
    PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (hM j)
      (fun k => inner ℝ (hknots j k) (J v)) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) *
      deriv φ₀ t.val ∂μ
  let B (j : ℕ) := ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
    PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (hM j)
      (fun k => (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (M j))⁻¹ *
        (inner ℝ (J (z j k.succ)) (J v) -
          inner ℝ (J (z j k.castSucc)) (J v))) t * φ₀ t.val ∂μ
  let AU := ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
    inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior U t) (J v) * deriv φ₀ t.val ∂μ
  let BU := ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, d t v * φ₀ t.val ∂μ
  have hA : Tendsto A atTop (𝓝 AU) :=
    (hAlimit v φ₀ hφ₀).congr (fun j => rfl)
  have hB : Tendsto B atTop (𝓝 BU) := by
    simpa [B, BU, μ, J, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12AffineDerivativeObservation] using hBlimit v φ₀ hφ₀
  have hsumj (j : ℕ) : A j + B j = 0 := by
    simpa only [A, B, φ₀, μ, J] using
      (dd12_initial_affine_test_sum p hD hab (hM j) (z j) v (hzero j))
  have hsumlim : AU + BU = 0 :=
    tendsto_nhds_unique (hA.add hB)
      (tendsto_const_nhds.congr (fun j => (hsumj j).symm))
  have hzeroInt :
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
        inner ℝ (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (J v) *
          deriv (PParabolic.FunctionSpaces.Internal.Evolution.initialTraceTest a b) t.val ∂μ) +
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, d t v * PParabolic.FunctionSpaces.Internal.Evolution.initialTraceTest a b t.val ∂μ = 0 := by
    simpa only [AU, BU, φ₀, μ, J, PParabolic.FunctionSpaces.Evolution.HPath.interior] using hsumlim
  simpa only [J] using
    (dd12_initial_scalar_zero_of_integral p hD hDb hab U hrep hd hweak v hzeroInt)

private theorem dd12_initial_value_eq_zero
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) {a b : ℝ} (hab : a < b)
    (U : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (hpair : ∀ v : PParabolic.MixedGraph p hD,
      inner ℝ (U (PParabolic.FunctionSpaces.Evolution.initialTime hab)) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) = 0) :
    U (PParabolic.FunctionSpaces.Evolution.initialTime hab) = 0 := by
  have hdual : PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (U (PParabolic.FunctionSpaces.Evolution.initialTime hab)) =
      PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD 0 := by
    apply ContinuousLinearMap.ext
    intro v
    change PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD)
      (U (PParabolic.FunctionSpaces.Evolution.initialTime hab)) v =
        PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD) 0 v
    change inner ℝ (U (PParabolic.FunctionSpaces.Evolution.initialTime hab)) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) =
      inner ℝ (0 : PParabolic.FunctionSpaces.ValueLp D) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v)
    calc
      inner ℝ (U (PParabolic.FunctionSpaces.Evolution.initialTime hab)) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) = 0 := hpair v
      _ = inner ℝ (0 : PParabolic.FunctionSpaces.ValueLp D) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) := by
        rw [inner_zero_left]
  exact (PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint_injective p hD hDb) hdual

private theorem dd12_terminal_observation
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) {a b : ℝ} (hab : a < b)
    (M : ℕ → ℕ) (hM : ∀ j, 0 < M j)
    (z : (j : ℕ) → Fin (M j + 1) → PParabolic.MixedGraph p hD)
    (U : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    {u : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD}
    (hrep : (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t)) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure a b] (fun t => PParabolic.FunctionSpaces.Evolution.HPath.interior U t))
    {d : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD)}
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hweak : DD12WeakDistributional p hD u d)
    (hAlimit : ∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ →
      Tendsto (fun j => ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
        PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (hM j)
          (fun k => inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (z j k))
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v)) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) *
          deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)
        atTop (𝓝 (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
          inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior U t)
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)))
    (hBlimit : DD12DerivativeWeakLimit p hD hab M hM z d)
    (hzero : ∀ j, z j 0 = 0) :
    ∀ v : PParabolic.MixedGraph p hD,
      Tendsto (fun j => inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD
        (z j (Fin.last (M j)))) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v)) atTop
        (𝓝 (inner ℝ (U (PParabolic.FunctionSpaces.Evolution.terminalTime hab))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v))) := by
  intro v
  let μ := PParabolic.FunctionSpaces.Evolution.timeMeasure a b
  let J : PParabolic.MixedGraph p hD →L[ℝ] PParabolic.FunctionSpaces.ValueLp D := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD
  let hknots (j : ℕ) : Fin (M j + 1) → PParabolic.FunctionSpaces.ValueLp D := fun k => J (z j k)
  let φ₁ : ℝ → ℝ := PParabolic.Existence.Internal.Evolution.terminalTraceTest a b
  have hφ₁ : ContDiff ℝ (⊤ : ℕ∞) φ₁ := PParabolic.Existence.Internal.Evolution.contDiff_terminalTraceTest a b
  let A (j : ℕ) := ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
    PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (hM j)
      (fun k => inner ℝ (hknots j k) (J v)) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) *
      deriv φ₁ t.val ∂μ
  let B (j : ℕ) := ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
    PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (hM j)
      (fun k => (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (M j))⁻¹ *
        (inner ℝ (J (z j k.succ)) (J v) -
          inner ℝ (J (z j k.castSucc)) (J v))) t * φ₁ t.val ∂μ
  let AU := ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
    inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior U t) (J v) * deriv φ₁ t.val ∂μ
  let BU := ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, d t v * φ₁ t.val ∂μ
  have hA : Tendsto A atTop (𝓝 AU) :=
    (hAlimit v φ₁ hφ₁).congr (fun j => rfl)
  have hB : Tendsto B atTop (𝓝 BU) := by
    simpa [B, BU, μ, J, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12AffineDerivativeObservation] using
      hBlimit v φ₁ hφ₁
  have hsumj (j : ℕ) : A j + B j =
      inner ℝ (J (z j (Fin.last (M j)))) (J v) := by
    simpa only [A, B, φ₁, μ, J] using
      (dd12_terminal_affine_test_sum p hD hab (hM j) (z j) v (hzero j))
  have hsumlim : Tendsto (fun j => inner ℝ (J (z j (Fin.last (M j)))) (J v))
      atTop (𝓝 (AU + BU)) :=
    (hA.add hB).congr (fun j => hsumj j)
  have hformula : inner ℝ (U (PParabolic.FunctionSpaces.Evolution.terminalTime hab)) (J v) =
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
          inner ℝ (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (J v) *
            deriv (PParabolic.Existence.Internal.Evolution.terminalTraceTest a b) t.val ∂μ) +
        ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, d t v * PParabolic.Existence.Internal.Evolution.terminalTraceTest a b t.val ∂μ :=
    dd12_terminal_boundary_scalar p hD hDb hab U hrep hd hweak v
  have htarget : AU + BU = inner ℝ (U (PParabolic.FunctionSpaces.Evolution.terminalTime hab)) (J v) := by
    simpa only [AU, BU, φ₁, μ, J, PParabolic.FunctionSpaces.Evolution.HPath.interior] using hformula.symm
  simpa only [htarget] using hsumlim

private theorem dd12_weak_continuous_map_of_affine_limit
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    {a b : ℝ} (hab : a < b) (M : ℕ → ℕ) (hM : ∀ j, 0 < M j)
    (z : (j : ℕ) → Fin (M j + 1) → PParabolic.MixedGraph p hD)
    {u : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD}
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hweakAffine : DD12AffineWeakLimit p hD hab M hM z u hu)
    (path : ℕ → Lp (PParabolic.FunctionSpaces.ValueLp D) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (inclLp : Lp (PParabolic.MixedGraph p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) →L[ℝ]
      Lp (PParabolic.FunctionSpaces.ValueLp D) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (q : Lp (PParabolic.MixedGraph p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hq : q = hu.toLp u)
    (U : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (hpathIdent : ∀ j, path j = inclLp
      (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12AffineGraphTimeLp p hD hab (hM j) (z j)))
    (hpathLimit : inclLp q = PParabolic.FunctionSpaces.Internal.Evolution.closedPathTimeLp p U) :
    ∀ Lh : Lp (PParabolic.FunctionSpaces.ValueLp D) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) →L[ℝ] ℝ,
      Tendsto (fun j => Lh (path j)) atTop
        (𝓝 (Lh (PParabolic.FunctionSpaces.Internal.Evolution.closedPathTimeLp p U))) := by
  intro Lh
  have h := hweakAffine (Lh.comp inclLp)
  have h' : Tendsto (fun j => Lh (inclLp
      (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12AffineGraphTimeLp p hD hab (hM j) (z j))))
      atTop (𝓝 (Lh (inclLp q))) := by
    simpa only [ContinuousLinearMap.comp_apply, hq] using h
  simpa only [hpathIdent, hpathLimit] using h'

private theorem dd12_graph_slope_pairing
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D)
    {a b : ℝ} (_hab : a < b) (K : ℕ) (_hK : 0 < K)
    (z : Fin (K + 1) → PParabolic.MixedGraph p hD)
    (k : Fin K) (v : PParabolic.MixedGraph p hD) :
    PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD
      ((PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b K)⁻¹ • (z k.succ - z k.castSucc))) v =
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b K)⁻¹ •
        (inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (z k.succ))
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) -
          inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (z k.castSucc))
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v)) := by
  rw [(PParabolic.FunctionSpaces.Internal.source_function_space_A2 p hD hDb).2.2.2.2]
  simp only [map_smul, map_sub, real_inner_smul_left, inner_sub_left, smul_eq_mul]

private theorem dd12_weak_dual_slice
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a b : ℝ} (hab : a < b) (p : PParabolic.Exponent)
    (e : ℕ → PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ V)
    (he : ∀ j, MemLp (e j) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (d : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ V)
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hw : ∀ L : Lp (StrongDual ℝ V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) →L[ℝ] ℝ,
      Tendsto (fun j => L ((he j).toLp (e j))) atTop (𝓝 (L (hd.toLp d))))
    (v : V) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b) :
    Tendsto (fun j => ∫ τ, e j τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hab) t)
      atTop (𝓝 (∫ τ, d τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hab) t)) := by
  let A := PParabolic.FunctionSpaces.Internal.Evolution.timeSlice (PParabolic.FunctionSpaces.Evolution.initialTime hab) t
  let ψ : PParabolic.FunctionSpaces.Evolution.Time a b → V := A.indicator (fun _ => v)
  have hψ : MemLp ψ p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    (memLp_const v).indicator (PParabolic.FunctionSpaces.Internal.Evolution.measurableSet_timeSlice _ _).nullMeasurableSet
  let L : Lp (StrongDual ℝ V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) →L[ℝ] ℝ :=
    ((ContinuousLinearMap.apply ℝ ℝ).flip.lpPairing (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)
      p.dual.q p.q).flip (hψ.toLp ψ)
  have hEval (f : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ V)
      (hf : MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :
      L (hf.toLp f) = ∫ τ, f τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hab) t := by
    change ((ContinuousLinearMap.apply ℝ ℝ).flip.lpPairing
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) p.dual.q p.q) (hf.toLp f) (hψ.toLp ψ) = _
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    change (∫ τ, (hf.toLp f τ) (hψ.toLp ψ τ) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) = _
    have hEq : (fun τ => (hf.toLp f τ) (hψ.toLp ψ τ)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a b]
        A.indicator (fun τ => f τ v) := by
      filter_upwards [hf.coeFn_toLp, hψ.coeFn_toLp] with τ hft hψt
      rw [hft, hψt]
      by_cases hτ : τ ∈ A <;> simp [ψ, hτ]
    rw [integral_congr_ae hEq, integral_indicator (PParabolic.FunctionSpaces.Internal.Evolution.measurableSet_timeSlice _ _)]
    rfl
  simpa only [hEval] using hw L

private theorem dd12_weak_dual_smooth
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a b : ℝ} (p : PParabolic.Exponent)
    (e : ℕ → PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ V)
    (he : ∀ j, MemLp (e j) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (d : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ V)
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hw : ∀ L : Lp (StrongDual ℝ V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) →L[ℝ] ℝ,
      Tendsto (fun j => L ((he j).toLp (e j))) atTop (𝓝 (L (hd.toLp d))))
    (v : V) (φ : ℝ → ℝ) (hφ : Continuous φ) :
    Tendsto (fun j => ∫ τ, e j τ v * φ τ.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)
      atTop (𝓝 (∫ τ, d τ v * φ τ.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) := by
  let L := PParabolic.FunctionSpaces.Internal.Evolution.timeLpTestFunctional (b := a) (T := b) p.dual
    (ContinuousLinearMap.apply ℝ ℝ v) φ hφ
  have hEval (f : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ V)
      (hf : MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :
      L (hf.toLp f) = ∫ τ, f τ v * φ τ.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
    simpa only [L, ContinuousLinearMap.apply_apply] using PParabolic.FunctionSpaces.Internal.Evolution.timeLpTestFunctional_toLp p.dual
      (ContinuousLinearMap.apply ℝ ℝ v) φ hφ hf
  simpa only [hEval] using hw L

private theorem dd12_derivative_observation_identity
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) {a b : ℝ} (hab : a < b)
    (M : ℕ → ℕ) (hM : ∀ j, 0 < M j)
    (z : (j : ℕ) → Fin (M j + 1) → PParabolic.MixedGraph p hD)
    (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ) (j : ℕ) :
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12AffineDerivativeObservation p hD hab M hM z v φ j =
      ∫ τ, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12AffineGraphDerivative p hD hab (hM j) (z j) τ v * φ τ.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
  unfold PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12AffineDerivativeObservation
  apply integral_congr_ae
  filter_upwards with τ
  let k := PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hab (hM j) τ
  change ((PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (M j))⁻¹ *
    (inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (z j k.succ)) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) -
     inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (z j k.castSucc)) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v))) * φ τ.val =
    PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD
      ((PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (M j))⁻¹ • (z j k.succ - z j k.castSucc))) v * φ τ.val
  congr 1
  simpa only [smul_eq_mul] using
    (dd12_graph_slope_pairing p hD hDb hab (M j) (hM j) (z j) k v).symm

private theorem dd12_affine_path_pairing_eq_integral
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (M : ℕ → ℕ) (hM : ∀ j, 0 < M j)
    (z : (j : ℕ) → Fin (M j + 1) → PParabolic.MixedGraph p hD)
    (hzero : ∀ j, z j 0 = 0) (j : ℕ)
    (v : PParabolic.MixedGraph p hD) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b) :
    inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD
      (PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (hM j) (z j) t))
      (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) =
      ∫ τ, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12AffineGraphDerivative p hD hab (hM j) (z j) τ v
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hab) t := by
  let J : PParabolic.MixedGraph p hD →L[ℝ] PParabolic.FunctionSpaces.ValueLp D := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD
  let L : PParabolic.FunctionSpaces.ValueLp D →L[ℝ] ℝ := (innerSL ℝ).flip (J v)
  let c : Fin (M j + 1) → ℝ := fun k => inner ℝ (J (z j k)) (J v)
  have hmap : J (PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (hM j) (z j) t) =
      PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (hM j) (fun k => J (z j k)) t :=
    source_mixed_map_affineProfile hab (hM j) J (z j) t
  have hscalar : ∀ k, L (J (z j k)) = c k := by
    intro k
    change ((innerSL ℝ) (J (z j k))) (J v) = _
    exact innerSL_apply_apply ℝ _ _
  have hcoeff : (fun k => L (J (z j k))) = c := funext hscalar
  have hprofile : inner ℝ (J (PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (hM j) (z j) t))
      (J v) = PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (hM j) c t := by
    calc
      _ = L (J (PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (hM j) (z j) t)) := by
        simp only [L, ContinuousLinearMap.flip_apply, innerSL_apply_apply]
      _ = L (PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (hM j)
          (fun k => J (z j k)) t) := congrArg L hmap
      _ = PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (hM j)
          (fun k => L (J (z j k))) t :=
        source_mixed_map_affineProfile hab (hM j) L (fun k => J (z j k)) t
      _ = PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (hM j) c t := by rw [hcoeff]
  have hc0 : c 0 = 0 := by simp [c, hzero j]
  have hder (τ : PParabolic.FunctionSpaces.Evolution.Time a b) :
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12AffineGraphDerivative p hD hab (hM j) (z j) τ v =
        PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (hM j)
          (fun k => (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (M j))⁻¹ •
            (c k.succ - c k.castSucc)) τ := by
    let k := PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hab (hM j) τ
    change PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD
        ((PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (M j))⁻¹ • (z j k.succ - z j k.castSucc))) v = _
    exact dd12_graph_slope_pairing p hD hDb hab (M j) (hM j) (z j) k v
  have hint :
      (∫ τ, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12AffineGraphDerivative p hD hab (hM j) (z j) τ v
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hab) t) =
      ∫ τ, PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (hM j)
        (fun k => (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (M j))⁻¹ •
          (c k.succ - c k.castSucc)) τ
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hab) t := by
    exact integral_congr_ae (Filter.Eventually.of_forall hder)
  have hprim := PParabolic.FunctionSpaces.Internal.Evolution.affineProfile_sub_initial_eq_bochnerPrimitive
    hab (hM j) c t
  have hprim' : PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (hM j) c t =
      PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hab
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (hM j)
          (fun k => (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (M j))⁻¹ •
            (c k.succ - c k.castSucc))) t := by
    simpa only [hc0, sub_zero] using hprim
  have hstepInt := PParabolic.FunctionSpaces.Internal.Evolution.integrable_uniformStepProfile hab (hM j)
    (fun k => (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (M j))⁻¹ •
      (c k.succ - c k.castSucc))
  have hprimInt := PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive_sub hab hstepInt
    (PParabolic.FunctionSpaces.Evolution.initialTime hab) t t.property.1
  rw [PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive_initial] at hprimInt
  have hprimInt' := by simpa only [sub_zero] using hprimInt
  rw [hprofile]
  calc
    PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (hM j) c t =
        PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hab
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (hM j)
            (fun k => (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (M j))⁻¹ •
              (c k.succ - c k.castSucc))) t := hprim'
    _ = ∫ τ, PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (hM j)
        (fun k => (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (M j))⁻¹ •
          (c k.succ - c k.castSucc)) τ
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hab) t := hprimInt'
    _ = ∫ τ, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12AffineGraphDerivative p hD hab (hM j) (z j) τ v
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hab) t := hint.symm

/-- The affine weak limit has zero initial `H` trace, the terminal Euler knots
converge weakly to its terminal `H` value, and the squared-norm liminf inequality
holds. The statement is parameterized by the source graph
sequence and its weak limits. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_endpoint_conditional
    {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b)
    (M : ℕ → ℕ) (hM : ∀ j, 0 < M j)
    (z : (j : ℕ) → Fin (M j + 1) → PParabolic.MixedGraph p hD)
    {u : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD}
    {d : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD)}
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hweak : ∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, d t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
          inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t))
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hweakAffine : ∀ L : Lp (PParabolic.MixedGraph p hD) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) →L[ℝ] ℝ,
      Tendsto (fun j => L (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12AffineGraphTimeLp p hD hab (hM j) (z j))) atTop
        (𝓝 (L (hu.toLp u))))
    (hdualWeak : ∀ L : Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q
        (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) →L[ℝ] ℝ,
      Tendsto (fun j => L (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12AffineGraphDerivativeTimeLp p hD hab (hM j) (z j)))
        atTop (𝓝 (L (hd.toLp d))))
    (hzero : ∀ j, z j 0 = 0) (C : ℝ)
    (hC : ∀ j k, ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (z j k)‖ ≤ C) :
    ∃ U : PParabolic.FunctionSpaces.Evolution.HPath D a b,
      (∀ j (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b),
        ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (hM j) (z j) t)‖ ≤ C) ∧
      (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t)) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure a b] (fun t => PParabolic.FunctionSpaces.Evolution.HPath.interior U t) ∧
      (∀ j (v : PParabolic.MixedGraph p hD) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b),
        inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD
          (PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (hM j) (z j) t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) =
        ∫ τ, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12AffineGraphDerivative p hD hab (hM j) (z j) τ v
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hab) t) ∧
      (∀ (v : PParabolic.MixedGraph p hD) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b),
        Tendsto (fun j => ∫ τ, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12AffineGraphDerivative p hD hab (hM j) (z j) τ v
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hab) t) atTop
          (𝓝 (∫ τ, d τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hab) t))) ∧
      (∀ L : Lp (PParabolic.MixedGraph p hD) p.q
          (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) →L[ℝ] ℝ,
        Tendsto (fun j => L (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12AffineGraphTimeLp p hD hab (hM j) (z j)))
          atTop (𝓝 (L (hu.toLp u)))) ∧
      (∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) φ →
        Tendsto (fun j => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12AffineDerivativeObservation p hD hab M hM z v φ j)
          atTop (𝓝 (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, d t v * φ t.val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b))) ∧
      (∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) φ →
        Tendsto (fun j => ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
          PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (hM j)
            (fun k => inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (z j k))
              (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v)) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) *
            φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)
          atTop (𝓝 (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
            inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior U t)
              (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * φ t.val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b))) ∧
      (∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) φ →
        Tendsto (fun j => ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
          PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (hM j)
            (fun k => inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (z j k))
              (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v)) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) *
            deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)
          atTop (𝓝 (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
            inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior U t)
              (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b))) ∧
      U (PParabolic.FunctionSpaces.Evolution.initialTime hab) = 0 ∧
      (∀ L : PParabolic.FunctionSpaces.ValueLp D →L[ℝ] ℝ,
        Tendsto (fun j => L (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD
          (z j (Fin.last (M j))))) atTop
          (𝓝 (L (U (PParabolic.FunctionSpaces.Evolution.terminalTime hab))))) ∧
      ‖U (PParabolic.FunctionSpaces.Evolution.terminalTime hab)‖ ^ 2 ≤
        liminf (fun j => ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD
          (z j (Fin.last (M j)))‖ ^ 2) atTop := by
  let μ := PParabolic.FunctionSpaces.Evolution.timeMeasure a b
  let V := PParabolic.MixedGraph p hD
  let H := PParabolic.FunctionSpaces.ValueLp D
  let J : V →L[ℝ] H := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD
  let q : Lp V p.q μ := hu.toLp u
  let hpathA3 := Wiener.Resolutivity.Dirichlet.dd12_extract_A3_path hn p hD hDb hab hu hd hweak
  let U : PParabolic.FunctionSpaces.Evolution.HPath D a b := Classical.choose hpathA3
  have hrep : (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t)) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure a b] (fun t => PParabolic.FunctionSpaces.Evolution.HPath.interior U t) :=
    Classical.choose_spec hpathA3
  let hknots (j : ℕ) : Fin (M j + 1) → H := fun k => J (z j k)
  let hpathMem (j : ℕ) : MemLp
      (fun t => PParabolic.FunctionSpaces.Internal.Evolution.affinePath hab (hM j)
        (hknots j) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) p.q μ := by
    simpa only [PParabolic.FunctionSpaces.Internal.Evolution.affinePath_apply] using
      (PParabolic.Existence.Internal.Evolution.memLp_affineProfile hab (hM j)
        (hknots j) p.q)
  let hpathLp (j : ℕ) : Lp H p.q μ :=
    (hpathMem j).toLp
      (fun t => PParabolic.FunctionSpaces.Internal.Evolution.affinePath hab (hM j)
        (hknots j) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
  let inclLp : Lp V p.q μ →L[ℝ] Lp H p.q μ := J.compLpL p.q μ
  have hpath_ident (j : ℕ) :
      hpathLp j = inclLp (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12AffineGraphTimeLp p hD hab
        (hM j) (z j)) := by
    dsimp only [hpathLp, inclLp]
    apply Lp.ext
    filter_upwards [J.coeFn_compLpL
      (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12AffineGraphTimeLp p hD hab (hM j) (z j)),
      (hpathMem j).coeFn_toLp,
      (PParabolic.Existence.Internal.Evolution.memLp_affineProfile hab (hM j)
        (z j) p.q).coeFn_toLp] with t hJ hH hV
    calc
      _ = PParabolic.FunctionSpaces.Internal.Evolution.affinePath hab (hM j) (hknots j)
          (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) := hH
      _ = J (PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (hM j) (z j)
          (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) := by
        simp only [PParabolic.FunctionSpaces.Internal.Evolution.affinePath_apply, hknots]
        exact (Wiener.Resolutivity.Dirichlet.source_mixed_map_affineProfile hab (hM j) J (z j)
          (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)).symm
      _ = J (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12AffineGraphTimeLp p hD hab (hM j) (z j) t) := by
        simpa only [PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12AffineGraphTimeLp] using congrArg J hV.symm
      _ = ((J.compLpL p.q μ)
          (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12AffineGraphTimeLp p hD hab (hM j) (z j))) t := hJ.symm
  have hpath_limit : inclLp q = PParabolic.FunctionSpaces.Internal.Evolution.closedPathTimeLp p U := by
    dsimp only [inclLp]
    apply Lp.ext
    filter_upwards [J.coeFn_compLpL q, hu.coeFn_toLp, hrep,
      PParabolic.FunctionSpaces.Internal.Evolution.closedPathTimeLp_coeFn p U] with t hJ hq hUae hU
    calc
      ((J.compLpL p.q μ) q) t = J (q t) := hJ
      _ = J (u t) := congrArg J hq
      _ = PParabolic.FunctionSpaces.Evolution.HPath.interior U t := hUae
      _ = (PParabolic.FunctionSpaces.Internal.Evolution.closedPathTimeLp p U) t := hU.symm
  have hpathWeak := Wiener.Resolutivity.Dirichlet.dd12_weak_continuous_map_of_affine_limit p hD hab M hM z hu
    hweakAffine hpathLp inclLp q rfl U hpath_ident hpath_limit
  let φ₀ : ℝ → ℝ := PParabolic.FunctionSpaces.Internal.Evolution.initialTraceTest a b
  let φ₁ : ℝ → ℝ := PParabolic.Existence.Internal.Evolution.terminalTraceTest a b
  have hφ₀ : ContDiff ℝ (⊤ : ℕ∞) φ₀ := PParabolic.FunctionSpaces.Internal.Evolution.contDiff_initialTraceTest a b
  have hφ₁ : ContDiff ℝ (⊤ : ℕ∞) φ₁ := PParabolic.Existence.Internal.Evolution.contDiff_terminalTraceTest a b
  have hφ₀C1 : ContDiffOn ℝ 1 φ₀ (Icc a b) :=
    (hφ₀.of_le (by norm_num)).contDiffOn
  have hφ₁C1 : ContDiffOn ℝ 1 φ₁ (Icc a b) :=
    (hφ₁.of_le (by norm_num)).contDiffOn
  let e (j : ℕ) := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12AffineGraphDerivative p hD hab (hM j) (z j)
  let he (j : ℕ) := Wiener.Resolutivity.Dirichlet.dd12_memLp_affineGraphDerivative p hD hab (hM j) (z j)
  have hw : ∀ L : Lp (StrongDual ℝ V) p.dual.q μ →L[ℝ] ℝ,
      Tendsto (fun j => L ((he j).toLp (e j))) atTop (𝓝 (L (hd.toLp d))) := by
    intro L
    exact hdualWeak L
  have hPointwise (v : V) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b) :
      Tendsto (fun j => ∫ τ, e j τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hab) t)
        atTop (𝓝 (∫ τ, d τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hab) t)) :=
    Wiener.Resolutivity.Dirichlet.dd12_weak_dual_slice hab p e he d hd hw v t
  have hBlimit (v : V) (φ : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
      Tendsto (fun j => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12AffineDerivativeObservation p hD hab M hM z v φ j)
        atTop (𝓝 (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, d t v * φ t.val ∂μ)) := by
    have hs := Wiener.Resolutivity.Dirichlet.dd12_weak_dual_smooth p e he d hd hw v φ hφ.continuous
    exact hs.congr (fun j => (Wiener.Resolutivity.Dirichlet.dd12_derivative_observation_identity p hD hDb hab M hM z v φ j).symm)
  have hSmoothLimit (v : V) (φ : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
      Tendsto (fun j => ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
        PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (hM j)
          (fun k => inner ℝ (hknots j k) (J v)) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) *
          φ t.val ∂μ)
        atTop (𝓝 (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
          inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior U t) (J v) *
            φ t.val ∂μ)) := by
    let Lh : H →L[ℝ] ℝ := (innerSL ℝ).flip (J v)
    let S := PParabolic.FunctionSpaces.Internal.Evolution.timeLpTestFunctional (b := a) (T := b) p Lh φ
      hφ.continuous
    have hS := hpathWeak S
    have hclass (j : ℕ) :
        PParabolic.FunctionSpaces.Internal.Evolution.timeLpTestFunctional (b := a) (T := b) p Lh φ
          hφ.continuous (hpathLp j) =
        ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
          PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (hM j)
            (fun k => inner ℝ (hknots j k) (J v)) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) *
              φ t.val ∂μ := by
      simpa only [S, hpathLp] using
        (Wiener.Resolutivity.Dirichlet.dd12_time_test_inner_affinePath p hab (hM j) (hknots j) (J v)
          φ hφ.continuous (hpathMem j))
    have hlimit :
        PParabolic.FunctionSpaces.Internal.Evolution.timeLpTestFunctional (b := a) (T := b) p Lh φ
          hφ.continuous (PParabolic.FunctionSpaces.Internal.Evolution.closedPathTimeLp p U) =
        ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
          inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior U t) (J v) * φ t.val ∂μ := by
      simpa only [Lh, ContinuousLinearMap.flip_apply, innerSL_apply_apply] using
        (Wiener.Resolutivity.Dirichlet.dd12_time_test_closedPath p U Lh φ
          hφ.continuous)
    have hlimitS : S (PParabolic.FunctionSpaces.Internal.Evolution.closedPathTimeLp p U) =
        ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
          inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior U t) (J v) * φ t.val ∂μ := hlimit
    have hSseq : Tendsto (fun j =>
        ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
          PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (hM j)
            (fun k => inner ℝ (hknots j k) (J v)) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) *
              φ t.val ∂μ) atTop (𝓝 (S (PParabolic.FunctionSpaces.Internal.Evolution.closedPathTimeLp p U))) := by
      exact hS.congr (fun j => by simpa only [S] using hclass j)
    simpa only [hlimitS] using hSseq
  have hAlimit (v : V) (φ : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
      Tendsto (fun j => ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
        PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (hM j)
          (fun k => inner ℝ (hknots j k) (J v)) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) *
          deriv φ t.val ∂μ)
        atTop (𝓝 (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
          inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior U t) (J v) *
            deriv φ t.val ∂μ)) := by
    let Lh : H →L[ℝ] ℝ := (innerSL ℝ).flip (J v)
    let S := PParabolic.FunctionSpaces.Internal.Evolution.timeLpTestFunctional (b := a) (T := b) p Lh (deriv φ)
      (hφ.continuous_deriv (by simp))
    have hS := hpathWeak S
    have hclass (j : ℕ) :
        PParabolic.FunctionSpaces.Internal.Evolution.timeLpTestFunctional (b := a) (T := b) p Lh (deriv φ)
          (hφ.continuous_deriv (by simp)) (hpathLp j) =
        ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
          PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (hM j)
            (fun k => inner ℝ (hknots j k) (J v)) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) *
              deriv φ t.val ∂μ := by
      simpa only [S, hpathLp] using
        (Wiener.Resolutivity.Dirichlet.dd12_time_test_inner_affinePath p hab (hM j) (hknots j) (J v)
          (deriv φ) (hφ.continuous_deriv (by simp)) (hpathMem j))
    have hlimit :
        PParabolic.FunctionSpaces.Internal.Evolution.timeLpTestFunctional (b := a) (T := b) p Lh (deriv φ)
          (hφ.continuous_deriv (by simp)) (PParabolic.FunctionSpaces.Internal.Evolution.closedPathTimeLp p U) =
        ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
          inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior U t) (J v) * deriv φ t.val ∂μ := by
      simpa only [Lh, ContinuousLinearMap.flip_apply, innerSL_apply_apply] using
        (Wiener.Resolutivity.Dirichlet.dd12_time_test_closedPath p U Lh (deriv φ)
          (hφ.continuous_deriv (by simp)))
    have hlimitS : S (PParabolic.FunctionSpaces.Internal.Evolution.closedPathTimeLp p U) =
        ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
          inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior U t) (J v) * deriv φ t.val ∂μ := hlimit
    have hSseq : Tendsto (fun j =>
        ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
          PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (hM j)
            (fun k => inner ℝ (hknots j k) (J v)) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) *
              deriv φ t.val ∂μ) atTop (𝓝 (S (PParabolic.FunctionSpaces.Internal.Evolution.closedPathTimeLp p U))) := by
      exact hS.congr (fun j => by simpa only [S] using hclass j)
    simpa only [hlimitS] using hSseq
  have hinitScalar : ∀ v : V,
      inner ℝ (U (PParabolic.FunctionSpaces.Evolution.initialTime hab)) (J v) = 0 :=
    @Wiener.Resolutivity.Dirichlet.dd12_initial_trace_pairing_zero n p D hD hDb a b hab M hM z U u hrep d hd
      hweak hAlimit hBlimit hzero
  have hzeroU : U (PParabolic.FunctionSpaces.Evolution.initialTime hab) = 0 :=
    Wiener.Resolutivity.Dirichlet.dd12_initial_value_eq_zero p hD hDb hab U hinitScalar
  have hterminalV := Wiener.Resolutivity.Dirichlet.dd12_terminal_observation p hD hDb hab M hM z U hrep
    hd hweak hAlimit hBlimit hzero
  have hCterminal : ∀ j, ‖J (z j (Fin.last (M j)))‖ ≤ C :=
    fun j => hC j _
  have hUniform : ∀ j (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b),
      ‖J (PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (hM j) (z j) t)‖ ≤ C := by
    intro j t
    rw [Wiener.Resolutivity.Dirichlet.source_mixed_map_affineProfile hab (hM j) J (z j) t]
    exact PParabolic.FunctionSpaces.Internal.Evolution.norm_affineProfile_le hab (hM j) (fun k => J (z j k)) (hC j) t
  have hterminalAll (w : H) :
      Tendsto (fun j => inner ℝ (J (z j (Fin.last (M j)))) w) atTop
        (𝓝 (inner ℝ (U (PParabolic.FunctionSpaces.Evolution.terminalTime hab)) w)) :=
    Wiener.Resolutivity.Dirichlet.dd12_tendsto_inner_of_dense_range J
      (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion_dense p hD hDb)
      (fun j => J (z j (Fin.last (M j))))
      (U (PParabolic.FunctionSpaces.Evolution.terminalTime hab)) C hCterminal hterminalV w
  have hterminalFun : ∀ L : PParabolic.FunctionSpaces.ValueLp D →L[ℝ] ℝ,
      Tendsto (fun j => L (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD
        (z j (Fin.last (M j)))) ) atTop
        (𝓝 (L (U (PParabolic.FunctionSpaces.Evolution.terminalTime hab)))) := by
    intro L
    have hr (x : H) : inner ℝ x ((InnerProductSpace.toDual ℝ H).symm L) = L x := by
      rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
    simpa only [hr] using hterminalAll ((InnerProductSpace.toDual ℝ H).symm L)
  have hliminf : ‖U (PParabolic.FunctionSpaces.Evolution.terminalTime hab)‖ ^ 2 ≤
      liminf (fun j => ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD
        (z j (Fin.last (M j)))‖ ^ 2) atTop :=
    Wiener.Resolutivity.Dirichlet.dd12_norm_sq_liminf_of_inner_tendsto
      (fun j => J (z j (Fin.last (M j)))) (U (PParabolic.FunctionSpaces.Evolution.terminalTime hab)) C hCterminal
      hterminalAll
  have hAffineId : ∀ j (v : PParabolic.MixedGraph p hD)
      (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b),
      inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD
        (PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (hM j) (z j) t))
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) =
      ∫ τ, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12AffineGraphDerivative p hD hab (hM j) (z j) τ v
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hab) t := by
    intro j v t
    exact Wiener.Resolutivity.Dirichlet.dd12_affine_path_pairing_eq_integral p hD hDb hab M hM z
      hzero j v t
  exact ⟨U, hUniform, hrep, hAffineId, hPointwise, hweakAffine, hBlimit,
    hSmoothLimit, hAlimit, hzeroU, hterminalFun, hliminf⟩

end Wiener.Resolutivity.Dirichlet

end
