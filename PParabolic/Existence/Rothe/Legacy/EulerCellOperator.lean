/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Legacy.EulerCellSteps
public import PParabolic.Existence.Rothe.EulerCellOperator
import PParabolic.Existence.Rothe.Legacy.EulerCellContinuity
import PParabolic.Existence.Rothe.Legacy.EulerCellPairing
import PParabolic.Equation.Operator.VectorMinty
import PParabolic.FunctionSpaces.Sobolev.ZeroTraceGraphGradientBound
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


/-! Assembly of the source Euler-cell operator and its stationary solutions. -/
@[expose] public section
open MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace Wiener.Resolutivity.Obstacle

local instance _root_.PParabolic.Existence.Internal.instEulerCellOperator39673cbf {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup d.V :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
local instance _root_.PParabolic.Existence.Internal.instEulerCellOperator9d831dec {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ d.V :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

private theorem rpow_sum_estimate (r a b : ℝ) (hr : 0 < r)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ r ≤ (2 : ℝ) ^ r * (a ^ r + b ^ r) := by
  have h : a + b ≤ 2 * max a b := by
    have h1 := le_max_left a b
    have h2 := le_max_right a b
    linarith
  have hm : (max a b) ^ r ≤ a ^ r + b ^ r := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (Real.rpow_nonneg ha r)
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (Real.rpow_nonneg hb r)
  calc
    (a + b) ^ r ≤ (2 * max a b) ^ r := Real.rpow_le_rpow (by positivity) h hr.le
    _ = (2 : ℝ) ^ r * (max a b) ^ r := by rw [Real.mul_rpow (by norm_num) (by positivity)]
    _ ≤ (2 : ℝ) ^ r * (a ^ r + b ^ r) :=
      mul_le_mul_of_nonneg_left hm (Real.rpow_nonneg (by norm_num) _)

/-- At a source time the flux depends continuously on the gradient class. -/
private theorem cDataEuler_flux_gradient_factorization {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (t : ℝ) (ht : t ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime d) :
    ∃ F : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure d.D) →
        Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D),
      Continuous F ∧ ∀ v : d.V,
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonFluxAtTime d t ht v = F (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v) := by

  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let _ : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let a : PParabolic.Space n → PParabolic.HilbertVec n := fun x => d.aExtension (x,t)
  let G : PParabolic.Space n → PParabolic.HilbertVec n → PParabolic.HilbertVec n := fun x z =>
    PParabolic.Existence.Internal.shiftedFlux p d.delta (fun _ : Unit => a x) () z
  have hm : ∀ z, AEStronglyMeasurable (fun x => G x z) μ := by
    intro z
    change AEStronglyMeasurable (fun x => PParabolic.Equation.Internal.regularizedFlux p d.delta (a x + z) -
      PParabolic.Equation.Internal.regularizedFlux p d.delta (a x)) μ
    exact ((PParabolic.Existence.Internal.continuous_regularizedFlux p d.delta).comp_aestronglyMeasurable
      (ht.2.1.aestronglyMeasurable.add aestronglyMeasurable_const)).sub
      ((PParabolic.Existence.Internal.continuous_regularizedFlux p d.delta).comp_aestronglyMeasurable ht.2.1.aestronglyMeasurable)
  have hc : ∀ᵐ x ∂μ, Continuous (G x) := by
    exact Filter.Eventually.of_forall fun x =>
      (PParabolic.Existence.Internal.shiftedFlux_continuity p d.delta (fun _ : Unit => a x) continuous_const).2.1 ()
  let r : ℝ := p.val - 1
  have hr : 0 < r := sub_pos.mpr p.one_lt
  let g : PParabolic.Space n → ℝ := fun x => (‖a x‖ + (d.delta : ℝ)) ^ r
  have hg : MemLp g p.dual.q μ := by
    have hbase : MemLp (fun x => ‖a x‖ + (d.delta : ℝ)) p.q μ :=
      ht.2.1.norm.add (memLp_const (d.delta : ℝ))
    have hp := hbase.norm_rpow_div (q := ENNReal.ofReal r) (Or.inl p.q_ne_zero) ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hr.le] at hp
    have he : p.q / ENNReal.ofReal r = p.dual.q :=
      (ENNReal.ofReal_div_of_pos hr).symm
    rw [he] at hp
    convert hp using 1
    funext x
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ‖a x‖ + (d.delta : ℝ))]
  obtain ⟨C, hC, hbound⟩ := PParabolic.Existence.Internal.shiftedFlux_growth p
  have hsing : p.val ≤ 2 → 0 < d.delta := by
    intro hp
    have hd := d.delta_range
    rw [if_pos hp] at hd
    exact hd.1
  have hdeg : 2 < p.val → d.delta = 0 := by
    intro hp
    have hd := d.delta_range
    rw [if_neg (not_le_of_gt hp)] at hd
    exact hd
  let C' : ℝ := C * (2 : ℝ) ^ r
  have hG : ∀ᵐ x ∂μ, ∀ z, ‖G x z‖ ≤ C' * (g x + ‖z‖ ^ r) := by
    refine Filter.Eventually.of_forall ?_
    intro x z
    have h0 := hbound d.dimension_pos d.delta hsing hdeg (a x) z
    have heq : ‖a x‖ + ‖z‖ + (d.delta : ℝ) = (‖a x‖ + (d.delta : ℝ)) + ‖z‖ := by ring
    rw [heq] at h0
    have h1 := rpow_sum_estimate r (‖a x‖ + (d.delta : ℝ)) ‖z‖ hr (by positivity) (norm_nonneg z)
    change ‖PParabolic.Existence.Internal.shiftedFlux p d.delta (fun _ : Unit => a x) () z‖ ≤ _
    calc
      _ ≤ C * ((‖a x‖ + (d.delta : ℝ)) + ‖z‖) ^ r := h0
      _ ≤ C * ((2 : ℝ) ^ r * (g x + ‖z‖ ^ r)) := mul_le_mul_of_nonneg_left h1 hC.le
      _ = C' * (g x + ‖z‖ ^ r) := by dsimp [C']; ring
  let N := PParabolic.Analysis.Internal.vectorNemytskii p G hm hc g hg C' hG
  have hN : Continuous N := PParabolic.Equation.Internal.vectorNemytskii_continuous p G hm hc g hg C' hG
  have heq : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonFluxAtTime d t ht = N ∘ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d := by
    funext v
    apply Lp.ext
    filter_upwards [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonFluxAtTime_ae d t ht v,
      PParabolic.Analysis.Internal.coeFn_vectorNemytskii p G hm hc g hg C' hG (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v)]
      with x h1 h2
    exact h1.trans h2.symm
  refine ⟨N, hN, ?_⟩
  intro v
  exact congrFun heq v


/-- The complete source cell-operator paragraph, including its Euler construction. -/
private theorem cDataEuler_sobolev_gradient_bound {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    ∃ A : ℝ, 0 < A ∧ ∀ v : d.V,
      ‖v.val.fst‖ ≤ A * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖ := by
  let : NeZero n := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt d.dimension_pos)⟩
  have hselected : ∃ C : ℝ, 0 ≤ C ∧ ∀ w : PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius),
      ‖w‖ ≤ C * ‖w.val.snd‖ := PParabolic.FunctionSpaces.ZeroTraceClass.exists_graph_gradient_bound p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d)
  obtain ⟨C, hC, hbound⟩ := hselected
  refine ⟨C + 1, by linarith, ?_⟩
  intro v
  have hv := hbound v.val.fst
  have heq : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v = v.val.fst.val.snd := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap_apply d v
  rw [heq]
  calc
    _ ≤ C * ‖v.val.fst.val.snd‖ := hv
    _ ≤ (C + 1) * ‖v.val.fst.val.snd‖ := by
      have hh : 0 ≤ ‖v.val.fst.val.snd‖ := norm_nonneg _
      nlinarith only [hh]

private theorem cDataEuler_common_clause {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon) :
    (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∃ ht : t ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime d,
        (∀ v w : d.V,
          Integrable (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBPairingIntegrand d epsilon v w t) (PParabolic.FunctionSpaces.spatialMeasure d.D) ∧
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime d epsilon he t ht v w =
            ∫ x, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBPairingIntegrand d epsilon v w t x ∂PParabolic.FunctionSpaces.spatialMeasure d.D) ∧
        Continuous (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime d epsilon he t ht) ∧
        (∀ R : ℝ, 0 ≤ R → ∃ M : ℝ, 0 ≤ M ∧ ∀ v : d.V, ‖v‖ ≤ R →
          ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime d epsilon he t ht v‖ ≤ M) ∧
        (∀ v w : d.V, 0 ≤ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime d epsilon he t ht v -
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime d epsilon he t ht w) (v-w)) ∧
        (∀ (vs : ℕ → d.V) (v : d.V),
          Tendsto (fun j => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (vs j)) atTop
            (𝓝 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v)) →
          Tendsto (fun j => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonFluxAtTime d t ht (vs j)) atTop
            (𝓝 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonFluxAtTime d t ht v)))) := by
  filter_upwards [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime_ae d] with t ht
  refine ⟨ht, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime_apply d epsilon he t ht, ?_, ?_, ?_, ?_⟩
  · exact PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime_continuous d epsilon he t ht
  · exact PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime_bounded d epsilon he t ht
  · exact PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime_monotone d epsilon he t ht
  · intro vs v hgrad
    obtain ⟨F, hF, hFspec⟩ := cDataEuler_flux_gradient_factorization d t ht
    have hf := (hF.tendsto (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v)).comp hgrad
    simpa only [Function.comp_def, ← hFspec] using hf

private theorem cDataEuler_cell_clause {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (c C : ℝ)
    (hbound : ∀ (N : ℕ) (hN : 1 ≤ N) (k : Fin N) (v : d.V),
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)⁻¹ *
          ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖ ^ 2 +
        c * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖ ^ p.val -
          C * (1 + ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖) ≤
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)⁻¹ *
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPivot d (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) v +
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he v) k v) :
    (∀ (N : ℕ) (hN : 1 ≤ N) (k : Fin N),
        Continuous (fun v : d.V => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he v) k) ∧
        (∀ R : ℝ, 0 ≤ R → ∃ M : ℝ, 0 ≤ M ∧ ∀ v : d.V, ‖v‖ ≤ R →
          ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he v) k‖ ≤ M) ∧
        (∀ v w : d.V, 0 ≤ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he v) k -
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he w) k) (v-w)) ∧
        (∀ v w : d.V, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he v) k w =
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)⁻¹ *
            ∫ t, (∫ x, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBPairingIntegrand d epsilon v w t x ∂PParabolic.FunctionSpaces.spatialMeasure d.D)
              ∂((PParabolic.FunctionSpaces.timeMeasure d.T).restrict (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k))) ∧
        (∀ v : d.V,
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)⁻¹ *
              ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖ ^ 2 +
            c * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖ ^ p.val -
              C * (1 + ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖) ≤
          ((PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)⁻¹ • PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPivot d
              (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) +
            PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he v) k) v) ∧
        (∀ M : ℝ, ∃ R : ℝ, 0 < R ∧ ∀ v : d.V, R ≤ ‖v‖ →
          M ≤ (((PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)⁻¹ • PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPivot d
              (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) +
            PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he v) k) v) / ‖v‖) ∧
        (∀ g : PParabolic.FunctionSpaces.ValueLp (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain d.center d.radius), ∃ u : d.V,
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)⁻¹ • PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPivot d
              (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) u - g) +
            PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he u) k =
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
              (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)) k)) := by
  intro N hN k
  refine ⟨PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage_continuous d epsilon he N hN k,
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage_bounded d epsilon he N hN k,
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage_monotone d epsilon he N hN k,
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage_pairing d epsilon he N hN k, ?_, ?_,
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEuler_exists_cell d epsilon he N hN k⟩
  · intro v
    rw [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEuler_cell_operator_pairing]
    exact hbound N hN k v
  · intro M
    have hselected : ∃ R : ℝ, 0 < R ∧ ∀ v : d.V, R ≤ ‖v‖ →
        M ≤ ((PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)⁻¹ *
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPivot d (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) v +
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he v) k v) / ‖v‖ :=
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEuler_cell_coercive d epsilon he N hN k M
    obtain ⟨R, hR, hr⟩ := hselected
    refine ⟨R, hR, ?_⟩
    intro v hv
    rw [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEuler_cell_operator_pairing]
    exact hr v hv

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEuler_cell_operator (p : PParabolic.Exponent) :
    ∃ c : ℝ, 0 < c ∧ ∀ {n : ℕ} (d : PParabolic.ShiftedObstacleData n p), ∃ C : ℝ, 0 ≤ C ∧
      ∀ (epsilon : ℝ) (he : 0 < epsilon),
      (∀ v : d.V, Integrable (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he v) (PParabolic.FunctionSpaces.timeMeasure d.T)) ∧
      (∀ v : d.V, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
        ∀ ht : t ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime d,
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime d epsilon he t ht v = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he v t) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∃ ht : t ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime d,
        (∀ v w : d.V,
          Integrable (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBPairingIntegrand d epsilon v w t) (PParabolic.FunctionSpaces.spatialMeasure d.D) ∧
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime d epsilon he t ht v w =
            ∫ x, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBPairingIntegrand d epsilon v w t x ∂PParabolic.FunctionSpaces.spatialMeasure d.D) ∧
        Continuous (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime d epsilon he t ht) ∧
        (∀ R : ℝ, 0 ≤ R → ∃ M : ℝ, 0 ≤ M ∧ ∀ v : d.V, ‖v‖ ≤ R →
          ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime d epsilon he t ht v‖ ≤ M) ∧
        (∀ v w : d.V, 0 ≤ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime d epsilon he t ht v -
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime d epsilon he t ht w) (v-w)) ∧
        (∀ (vs : ℕ → d.V) (v : d.V),
          Tendsto (fun j => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (vs j)) atTop
            (𝓝 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v)) →
          Tendsto (fun j => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonFluxAtTime d t ht (vs j)) atTop
            (𝓝 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonFluxAtTime d t ht v)))) ∧
      (Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ d.V) ∧
        Nonempty (TopologicalSpace.SeparableSpace d.V)) ∧
      (∃ A : ℝ, 0 < A ∧ ∀ v : d.V,
        ‖v.val.fst‖ ≤ A * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖) ∧
      (∃ A : ℝ, 0 < A ∧ ∀ v : d.V,
        ‖v‖ ≤ A * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖ +
          ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖) ∧
      (∀ (N : ℕ) (hN : 1 ≤ N) (k : Fin N),
        Continuous (fun v : d.V => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he v) k) ∧
        (∀ R : ℝ, 0 ≤ R → ∃ M : ℝ, 0 ≤ M ∧ ∀ v : d.V, ‖v‖ ≤ R →
          ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he v) k‖ ≤ M) ∧
        (∀ v w : d.V, 0 ≤ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he v) k -
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he w) k) (v-w)) ∧
        (∀ v w : d.V, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he v) k w =
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)⁻¹ *
            ∫ t, (∫ x, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBPairingIntegrand d epsilon v w t x ∂PParabolic.FunctionSpaces.spatialMeasure d.D)
              ∂((PParabolic.FunctionSpaces.timeMeasure d.T).restrict (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k))) ∧
        (∀ v : d.V,
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)⁻¹ *
              ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖ ^ 2 +
            c * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖ ^ p.val -
              C * (1 + ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖) ≤
          ((PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)⁻¹ • PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPivot d
              (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) +
            PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he v) k) v) ∧
        (∀ M : ℝ, ∃ R : ℝ, 0 < R ∧ ∀ v : d.V, R ≤ ‖v‖ →
          M ≤ (((PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)⁻¹ • PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPivot d
              (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) +
            PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he v) k) v) / ‖v‖) ∧
        (∀ g : PParabolic.FunctionSpaces.ValueLp (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain d.center d.radius), ∃ u : d.V,
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)⁻¹ • PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPivot d
              (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) u - g) +
            PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he u) k =
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
              (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)) k)) ∧
      (∀ (N : ℕ) (hN : 1 ≤ N), ∃ u : Fin (N+1) → d.V, u 0 = 0 ∧ ∀ k : Fin N,
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDCell d N hN u k + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBCellAverage d epsilon he N hN u k =
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
              (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)) k) := by
  have hlower : ∃ c : ℝ, 0 < c ∧ ∀ {n : ℕ} (d : PParabolic.ShiftedObstacleData n p), ∃ C : ℝ, 0 ≤ C ∧
      ∀ (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N) (k : Fin N) (v : d.V),
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)⁻¹ *
          ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖ ^ 2 +
        c * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖ ^ p.val -
          C * (1 + ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖) ≤
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)⁻¹ *
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPivot d (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) v +
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he v) k v :=
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEuler_cell_coercive_lower_uniform p
  obtain ⟨c, hc, hC⟩ := hlower
  refine ⟨c, hc, ?_⟩
  intro n d
  have hd : ∃ C : ℝ, 0 ≤ C ∧
      ∀ (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N) (k : Fin N) (v : d.V),
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)⁻¹ * ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖ ^ 2 +
        c * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖ ^ p.val -
          C * (1 + ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖) ≤
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)⁻¹ * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPivot d
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) v +
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he v) k v := @hC n d
  obtain ⟨C, hC0, hbound⟩ := hd
  refine ⟨C, hC0, ?_⟩
  intro epsilon he
  exact ⟨PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB_integrable d epsilon he, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime_eq_operator_ae d epsilon he,
    Wiener.Resolutivity.Obstacle.cDataEuler_common_clause d epsilon he, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEuler_graph_reflexive_separable d,
    Wiener.Resolutivity.Obstacle.cDataEuler_sobolev_gradient_bound d, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEuler_graph_gradient_bound d, Wiener.Resolutivity.Obstacle.cDataEuler_cell_clause d epsilon he c C (hbound epsilon he),
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEuler_exists_scheme d epsilon he⟩

end Wiener.Resolutivity.Obstacle
end
end
