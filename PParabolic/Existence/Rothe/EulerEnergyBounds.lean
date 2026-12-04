/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.EulerEnergyCore
public import PParabolic.Existence.Rothe.Variational.AffineStepIdentity
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Energy helpers and coercivity estimates for the abstract Euler evolution. -/

@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section

namespace Wiener.Existence.Rothe

open Wiener.Resolutivity.Obstacle
open scoped Wiener.Existence.Rothe

local instance _root_.PParabolic.Existence.Internal.instEulerEnergyBounds6ff20b0e (p : PParabolic.Exponent) : ENNReal.HolderConjugate p.dual.q p.q :=
  p.holder_conjugate.symm

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.energyGraphAdd {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) : NormedAddCommGroup (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.energyGraphSpace {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.energyDataGraphAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.V :=
  PParabolic.Existence.Internal.Existence.Rothe.energyGraphAdd p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.energyDataGraphSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.V :=
  PParabolic.Existence.Internal.Existence.Rothe.energyGraphSpace p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.energyGraphDualAdd {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) : NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (PParabolic.Existence.Internal.Existence.Rothe.energyGraphAdd p hD)
    inferInstance inferInstance inferInstance
    (PParabolic.Existence.Internal.Existence.Rothe.energyGraphSpace p hD)
    inferInstance (RingHom.id ℝ) inferInstance

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.energyGraphDualSpace {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) : NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) :=
  @ContinuousLinearMap.toNormedSpace ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (PParabolic.Existence.Internal.Existence.Rothe.energyGraphAdd p hD).toSeminormedAddCommGroup
    inferInstance inferInstance inferInstance
    (PParabolic.Existence.Internal.Existence.Rothe.energyGraphSpace p hD)
    inferInstance (RingHom.id ℝ) inferInstance ℝ inferInstance inferInstance inferInstance

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.energyFactQ (p : PParabolic.Exponent) : Fact (1 ≤ p.q) := ⟨p.q_one_lt.le⟩

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.energyFactDualQ (p : PParabolic.Exponent) : Fact (1 ≤ p.dual.q) :=
  ⟨p.dual.q_one_lt.le⟩

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.energyXAdd {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    NormedAddCommGroup d.X :=
  @Lp.instNormedAddCommGroup ℝ d.V inferInstance p.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Existence.Internal.Existence.Rothe.energyDataGraphAdd d)
    ⟨p.q_one_lt.le⟩

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.energyXMonoid {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    AddCommMonoid d.X := (PParabolic.Existence.Internal.Existence.Rothe.energyXAdd d).toAddCommGroup.toAddCommMonoid

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.energyXSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    NormedSpace ℝ d.X :=
  @Lp.instNormedSpace ℝ d.V inferInstance p.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Existence.Internal.Existence.Rothe.energyDataGraphAdd d)
    ℝ inferInstance (PParabolic.Existence.Internal.Existence.Rothe.energyDataGraphSpace d) ⟨p.q_one_lt.le⟩

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.energyXModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    Module ℝ d.X := (PParabolic.Existence.Internal.Existence.Rothe.energyXSpace d).toModule

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.energyXStarAdd {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    NormedAddCommGroup d.XStar :=
  @Lp.instNormedAddCommGroup ℝ (StrongDual ℝ d.V) inferInstance p.dual.q
    (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Existence.Internal.Existence.Rothe.energyGraphDualAdd p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    ⟨p.dual.q_one_lt.le⟩

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.energyXStarMonoid {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    AddCommMonoid d.XStar := (PParabolic.Existence.Internal.Existence.Rothe.energyXStarAdd d).toAddCommGroup.toAddCommMonoid

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.energyXStarSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    NormedSpace ℝ d.XStar :=
  @Lp.instNormedSpace ℝ (StrongDual ℝ d.V) inferInstance p.dual.q
    (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Existence.Internal.Existence.Rothe.energyGraphDualAdd p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) ℝ inferInstance
    (PParabolic.Existence.Internal.Existence.Rothe.energyGraphDualSpace p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    ⟨p.dual.q_one_lt.le⟩

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.energyXStarModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    Module ℝ d.XStar := (PParabolic.Existence.Internal.Existence.Rothe.energyXStarSpace d).toModule

/-- The capped penalty lies between minus its nonnegative coefficient and zero. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerBeta_bounds {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (y : PParabolic.Space n × ℝ) (s : ℝ) :
    -d.coefficient y ≤ PParabolic.Existence.Internal.Existence.Rothe.eulerBeta d epsilon y s ∧
      PParabolic.Existence.Internal.Existence.Rothe.eulerBeta d epsilon y s ≤ 0 := by
  exact PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyAt_bounds he (d.coefficient_nonneg y)

/-- Pairing the capped penalty with a real value costs at most the coefficient
times the absolute value of that real. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerBetaValue_lower {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (y : PParabolic.Space n × ℝ) (s w : ℝ) :
    -d.coefficient y * |w| ≤ PParabolic.Existence.Internal.Existence.Rothe.eulerBeta d epsilon y s * w := by
  obtain ⟨hlo, hhi⟩ := PParabolic.Existence.Internal.Existence.Rothe.eulerBeta_bounds d epsilon he y s
  have hc : 0 ≤ d.coefficient y := d.coefficient_nonneg y
  by_cases hw : 0 ≤ w
  · have hmul := mul_le_mul_of_nonneg_right hlo hw
    simpa [abs_of_nonneg hw] using hmul
  · have hw' : w ≤ 0 := le_of_not_ge hw
    have hright : 0 ≤ PParabolic.Existence.Internal.Existence.Rothe.eulerBeta d epsilon y s * w :=
      mul_nonneg_of_nonpos_of_nonpos hhi hw'
    have hleft : -d.coefficient y * |w| ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) (abs_nonneg w)
    exact hleft.trans hright

/-- The abstract field coercivity and capped penalty give a pointwise lower
bound for the Euler pairing, almost everywhere on the evolution cylinder. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerPairingIntegrandLower {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon) (v : d.V) :
    ∀ᵐ y ∂PParabolic.Existence.Rothe.productMeasure d,
      d.c * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v y.1‖ ^ p.val - d.C * d.B -
          d.coefficient y *
            |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v y.1| ≤
        PParabolic.Existence.Internal.Existence.Rothe.eulerBPairingIntegrand d epsilon v v y.2 y.1 := by
  filter_upwards [PParabolic.Existence.Internal.Existence.Rothe.fullF_coercive_ae d] with y hy
  let z := PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v y.1
  let w := PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v y.1
  have hfield := hy z
  have hpen := PParabolic.Existence.Internal.Existence.Rothe.eulerBetaValue_lower d epsilon he y
    (w - d.psiExtension y) w
  change d.c * ‖z‖ ^ p.val - d.C * d.B - d.coefficient y * |w| ≤
      inner ℝ (PParabolic.RotheData.fullF d y z) z +
        PParabolic.Existence.Internal.Existence.Rothe.eulerBeta d epsilon y (w - d.psiExtension y) * w
  calc
    d.c * ‖z‖ ^ p.val - d.C * d.B - d.coefficient y * |w| =
        (d.c * ‖z‖ ^ p.val - d.C * d.B) + (-d.coefficient y * |w|) := by ring
    _ ≤ inner ℝ (PParabolic.RotheData.fullF d y z) z +
        PParabolic.Existence.Internal.Existence.Rothe.eulerBeta d epsilon y (w - d.psiExtension y) * w := add_le_add hfield hpen

/-- Telescoping the increments of a real sequence. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.realEnergyTelescopes (N : ℕ) (e : ℕ → ℝ) :
    ∑ k ∈ Finset.range N, (e (k + 1) - e k) = e N - e 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      ring

/-- Summing a finite family of energy inequalities. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.realEnergySummed (N : ℕ) (e jump grad load : ℕ → ℝ)
    (h : ∀ k < N, (e (k + 1) - e k) / 2 + jump k + grad k ≤ load k) :
    (e N - e 0) / 2 + (∑ k ∈ Finset.range N, jump k) +
      (∑ k ∈ Finset.range N, grad k) ≤ ∑ k ∈ Finset.range N, load k := by
  induction N with
  | zero => simp
  | succ N ih =>
      have hp := ih (fun k hk => h k (Nat.lt_succ_of_lt hk))
      have hn := h N (Nat.lt_succ_self N)
      simp only [Finset.sum_range_succ]
      linarith only [hp, hn]

/-- The squared error of an affine segment relative to its right endpoint. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerAffineCellError {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (a tau : ℝ) (htau : 0 < tau) (x y : H) :
    (∫ t in Set.Ioc a (a + tau),
      ‖(x + ((t-a)/tau) • (y-x)) - y‖ ^ 2) =
      tau / 3 * ‖y-x‖ ^ 2 := by
  have heq (t : ℝ) : (x + ((t-a)/tau) • (y-x)) - y =
      - (1 - (t-a)/tau) • (y-x) := by
    rw [neg_smul, sub_smul, one_smul]
    abel
  have hpoint (t : ℝ) : ‖(x + ((t-a)/tau) • (y-x)) - y‖ ^ 2 =
      (1 - (t-a)/tau)^2 * ‖y-x‖^2 := by
    rw [heq, norm_smul, Real.norm_eq_abs, mul_pow, abs_neg, sq_abs]
  simp_rw [hpoint]
  rw [← intervalIntegral.integral_of_le (le_add_of_nonneg_right htau.le),
    intervalIntegral.integral_mul_const,
    PParabolic.Existence.Internal.Evolution.integral_remaining_cell_sq a tau htau]

set_option maxHeartbeats 500000 in
/-- The source-valued Euler affine segment has the standard cell interpolation
error. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerSourceAffineCellError {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) (k : Fin N) :
    (∫ t in Set.Ioc ((k.val : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)
        ((k.val : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN + PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN),
      ‖PParabolic.Existence.Internal.Existence.Rothe.eulerHatSegment d N hN u k t -
        PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k.succ)‖ ^ 2) =
      PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN / 3 *
        ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k.succ) -
          PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k.castSucc)‖ ^ 2 := by
  have htau : 0 < PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN := by
    exact div_pos d.T_pos (by exact_mod_cast hN)
  exact PParabolic.Existence.Internal.Existence.Rothe.eulerAffineCellError _ _ htau _ _

/-- The coercive part of the abstract Euler pairing is integrable on the
space-time cylinder. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCoercivityProductIntegrable {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (v : d.V) :
    Integrable (fun y : PParabolic.Space n × ℝ =>
      (d.c * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v y.1‖ ^ p.val - d.C * d.B) -
        d.coefficient y * |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v y.1|) (PParabolic.Existence.Rothe.productMeasure d) := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let ν := PParabolic.FunctionSpaces.timeMeasure d.T
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Existence.Rothe.domain_bounded d).measure_lt_top.ne
  letI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  letI : IsFiniteMeasure (PParabolic.Existence.Rothe.productMeasure d) := by
    change IsFiniteMeasure (PParabolic.Existence.Rothe.productMeasure d)
    rw [← PParabolic.Existence.Rothe.cylinder_measure_eq d]
    exact PParabolic.Existence.Internal.Existence.Rothe.cylinder_finite d
  have hgrad : MemLp (fun y : PParabolic.Space n × ℝ => PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v y.1)
      p.q (PParabolic.Existence.Rothe.productMeasure d) := by
    change MemLp (fun y : PParabolic.Space n × ℝ => PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v y.1) p.q (μ.prod ν)
    exact (Lp.memLp (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v)).comp_fst ν
  have hgradInt : Integrable
      (fun y : PParabolic.Space n × ℝ => ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v y.1‖ ^ p.val) (PParabolic.Existence.Rothe.productMeasure d) := by
    simpa only [PParabolic.Exponent.q_toReal] using hgrad.integrable_norm_rpow
      (PParabolic.Exponent.q_ne_zero p) p.q_lt_top.ne
  have hcoef : MemLp d.coefficient p.dual.q (PParabolic.Existence.Rothe.productMeasure d) :=
    (PParabolic.Existence.Internal.Existence.Rothe.coefficient_memLp_product d).mono_exponent le_top
  have hvalue : MemLp
      (fun y : PParabolic.Space n × ℝ => PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v y.1)
      p.q (PParabolic.Existence.Rothe.productMeasure d) := by
    change MemLp (fun y : PParabolic.Space n × ℝ => PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v y.1) p.q (μ.prod ν)
    exact (Lp.memLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v)).comp_fst ν
  have hpen : Integrable (fun y : PParabolic.Space n × ℝ => d.coefficient y *
      |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v y.1|)
      (PParabolic.Existence.Rothe.productMeasure d) := by
    have h := hcoef.norm.integrable_mul hvalue.norm
    have h' : Integrable (fun y : PParabolic.Space n × ℝ => |d.coefficient y| *
        |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v y.1|)
        (PParabolic.Existence.Rothe.productMeasure d) := by
      apply h.congr
      filter_upwards [] with y
      rfl
    apply h'.congr
    filter_upwards [] with y
    rw [abs_of_nonneg (d.coefficient_nonneg y)]
  have hconst : Integrable (fun _ : PParabolic.Space n × ℝ => d.C * d.B) (PParabolic.Existence.Rothe.productMeasure d) :=
    integrable_const _
  exact ((hgradInt.const_mul d.c).sub hconst).sub hpen

/-- Evaluation of an integrable dual-valued map at a fixed vector preserves
integrability. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerIntegrableEval {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (v : V) (f : ℝ → StrongDual ℝ V) (μ : Measure ℝ)
    (hf : Integrable f μ) : Integrable (fun t => f t v) μ :=
  (ContinuousLinearMap.apply ℝ ℝ v).integrable_comp hf

/-- Integrating the spatial coercivity estimate over one Euler cell gives the
corresponding source-time coercivity bound. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCellCoercivityIntegral {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (v : d.V) (N : ℕ) (hN : 1 ≤ N) (k : Fin N) :
    (∫ t in PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k,
      ∫ x, (d.c * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v x‖ ^ p.val - d.C * d.B) -
        d.coefficient (x,t) *
          |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x|
        ∂PParabolic.FunctionSpaces.spatialMeasure d.D ∂PParabolic.FunctionSpaces.timeMeasure d.T) ≤
      ∫ t in PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k, PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he v t v
        ∂PParabolic.FunctionSpaces.timeMeasure d.T := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let ν := PParabolic.FunctionSpaces.timeMeasure d.T
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Existence.Rothe.domain_bounded d).measure_lt_top.ne
  letI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hprod := PParabolic.Existence.Internal.Existence.Rothe.eulerCoercivityProductIntegrable d v
  change Integrable _ (μ.prod ν) at hprod
  have hleft := hprod.integral_prod_right
  have hright := PParabolic.Existence.Internal.Existence.Rothe.eulerIntegrableEval v (PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he v) ν
    (PParabolic.Existence.Internal.Existence.Rothe.eulerB_integrable d epsilon he v)
  apply integral_mono_ae (hleft.mono_measure Measure.restrict_le_self)
    (hright.mono_measure Measure.restrict_le_self)
  filter_upwards [ae_restrict_of_ae (PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime_ae d),
    ae_restrict_of_ae (PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime_eq_operator_ae d epsilon he v)] with t ht hB
  have hsp := PParabolic.Existence.Internal.Existence.Rothe.eulerSpatialCoercivity d epsilon he v t ht
  rw [hB ht] at hsp
  exact hsp

end Wiener.Existence.Rothe
end
