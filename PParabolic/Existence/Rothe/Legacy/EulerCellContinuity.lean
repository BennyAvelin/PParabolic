/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Legacy.EulerScheme
public import PParabolic.Existence.Rothe.EulerCellContinuity
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.Output
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.OutputMonotone
import PParabolic.Equation.Operator.VectorMinty
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
open MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace Wiener.Resolutivity.Obstacle

local instance _root_.PParabolic.Existence.Internal.instEulerCellContinuitydb301e27 {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup d.V :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
local instance _root_.PParabolic.Existence.Internal.instEulerCellContinuityc652d8b0 {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ d.V :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

/-- At every common source time, the capped penalty density depends continuously
on the original graph-space input. -/
private theorem cDataEulerCommonPenaltyAtTime_continuous {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon) (t : ℝ)
    (ht : t ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime d) :
    Continuous (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonPenaltyAtTime d epsilon he t ht) := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  have hpsi : AEStronglyMeasurable (fun x : PParabolic.Space n => d.psiExtension (x,t))
      (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    (d.psiExtension_smooth.continuous.comp
      (continuous_id.prodMk continuous_const)).measurable.aestronglyMeasurable
  let h := fun x : PParabolic.Space n => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d (x,t)
  let psi := fun x : PParabolic.Space n => d.psiExtension (x,t)
  let P := PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyOutputDual p epsilon he h psi ht.2.2 hpsi
  have hP : Continuous P := PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyOutputDual_continuous p epsilon he h psi ht.2.2 hpsi
  have heq : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonPenaltyAtTime d epsilon he t ht =
      P ∘ PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) := by
    funext v
    apply Lp.ext
    filter_upwards [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonPenaltyAtTime_ae d epsilon he t ht v,
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyOutputDual_ae p epsilon he h psi ht.2.2 hpsi
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v)] with x h1 h2
    exact h1.trans h2.symm
  rw [heq]
  exact hP.comp (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)).continuous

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

/-- Strong spatial gradient convergence gives convergence of the flux
in its dual Lebesgue space at every common source time. -/
private theorem cDataEulerCommonFluxAtTime_continuous {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (t : ℝ) (ht : t ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime d) :
    Continuous (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonFluxAtTime d t ht) := by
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
  rw [heq]
  exact hN.comp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d).continuous

/-- The coherent source operator is norm-continuous at each
common good time. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime_continuous {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon) (t : ℝ)
    (ht : t ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime d) :
    Continuous (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime d epsilon he t ht) := by
  let : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
  let : NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d
  let _ : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  let P : Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D) →L[ℝ] StrongDual ℝ d.V :=
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDualPrecomposition (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))).comp
      ((ContinuousLinearMap.mul ℝ ℝ).lpPairing (PParabolic.FunctionSpaces.spatialMeasure d.D) p.dual.q p.q)
  have hp : Continuous (fun v => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonPenaltyActionAtTime d epsilon he t ht v) := by
    have hp' := P.continuous.comp (Wiener.Resolutivity.Obstacle.cDataEulerCommonPenaltyAtTime_continuous d epsilon he t ht)
    convert hp' using 1
    rfl
  have hf : Continuous (fun v => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSpatialFluxAction d (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonFluxAtTime d t ht v)) := by
    have hf' := (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSpatialFluxMap d).continuous.comp (Wiener.Resolutivity.Obstacle.cDataEulerCommonFluxAtTime_continuous d t ht)
    convert hf' using 1
    rfl
  exact hf.add hp

private theorem flux_inner_nonnegative {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (delta : NNReal) (hs : p.val ≤ 2 → 0 < delta) (hd : 2 < p.val → delta = 0)
    (a z y : PParabolic.HilbertVec n) :
    0 ≤ inner ℝ (PParabolic.Existence.Internal.shiftedFlux p delta (fun _ : Unit => a) () z -
      PParabolic.Existence.Internal.shiftedFlux p delta (fun _ : Unit => a) () y) (z-y) := by
  by_cases h : z = y
  · subst y
    simp
  · exact (PParabolic.Existence.Internal.shiftedFlux_strict_mono hn p delta hs hd a z y h).le

private theorem source_pairing_difference_nonneg {n : ℕ}
    (a b z y : PParabolic.HilbertVec n) (c e u v : ℝ)
    (hf : 0 ≤ inner ℝ (a-b) (z-y))
    (hp : 0 ≤ (c-e) * (u-v)) :
    0 ≤ (inner ℝ a (z-y) + c * (u-v)) -
      (inner ℝ b (z-y) + e * (u-v)) := by
  rw [inner_sub_left] at hf
  nlinarith

private theorem source_pairing_difference_nonneg' {n : ℕ}
    (a b z y q : PParabolic.HilbertVec n) (c e u v k : ℝ)
    (hq : q = z-y) (hk : k = u-v)
    (hf : 0 ≤ inner ℝ (a-b) (z-y))
    (hp : 0 ≤ (c-e) * (u-v)) :
    0 ≤ (inner ℝ a q + c * k) - (inner ℝ b q + e * k) := by
  subst q
  subst k
  exact source_pairing_difference_nonneg a b z y c e u v hf hp

/-- Monotonicity of the coherent source operator at a common good time. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime_monotone {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon) (t : ℝ)
    (ht : t ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime d) (v w : d.V) :
    0 ≤ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime d epsilon he t ht v -
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime d epsilon he t ht w) (v - w) := by
  let G := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d
  let P := PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  have hv := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime_apply d epsilon he t ht v (v-w)
  have hw := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime_apply d epsilon he t ht w (v-w)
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
  have hgrad : (G (v-w) : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure d.D]
      fun x => G v x - G w x := by
    rw [map_sub]
    exact Lp.coeFn_sub (G v) (G w)
  have hvalue : (P (v-w) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure d.D]
      fun x => P v x - P w x := by
    have hp := Lp.coeFn_sub (P v) (P w)
    have hsub : P (v-w) = P v - P w := P.map_sub v w
    exact (congrArg (fun u : Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure d.D) => (u : PParabolic.Space n → ℝ)) hsub).symm ▸ hp
  have hnonneg : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      0 ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBPairingIntegrand d epsilon v (v-w) t x -
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBPairingIntegrand d epsilon w (v-w) t x := by
    filter_upwards [hgrad, hvalue] with x hgradx hvaluex
    change G (v-w) x = G v x - G w x at hgradx
    change P (v-w) x = P v x - P w x at hvaluex
    have hflux := Wiener.Resolutivity.Obstacle.flux_inner_nonnegative d.dimension_pos p d.delta hsing hdeg
      (d.aExtension (x,t)) (G v x) (G w x)
    have hpen := PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta_sub_mul_nonnegative epsilon he
      (fun y : PParabolic.Space n × ℝ => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y) (x,t)
      (le_max_right _ _) (d.psiExtension (x,t)) (P v x) (P w x)
    simp only [PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta_eq_source] at hpen
    change 0 ≤ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon (x,t) (P v x - d.psiExtension (x,t)) -
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon (x,t) (P w x - d.psiExtension (x,t))) * (P v x - P w x) at hpen
    change 0 ≤ _
    simp only [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBPairingIntegrand]
    change 0 ≤ (inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension (x,t) (G v x)) (G (v-w) x) +
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon (x,t) (P v x - d.psiExtension (x,t)) * P (v-w) x) -
      (inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension (x,t) (G w x)) (G (v-w) x) +
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon (x,t) (P w x - d.psiExtension (x,t)) * P (v-w) x)
    exact Wiener.Resolutivity.Obstacle.source_pairing_difference_nonneg'
      (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension (x,t) (G v x))
      (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension (x,t) (G w x)) (G v x) (G w x) (G (v-w) x)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon (x,t) (P v x - d.psiExtension (x,t)))
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon (x,t) (P w x - d.psiExtension (x,t)))
      (P v x) (P w x) (P (v-w) x) hgradx hvaluex hflux hpen
  calc
    0 ≤ ∫ x, (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBPairingIntegrand d epsilon v (v-w) t x -
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBPairingIntegrand d epsilon w (v-w) t x) ∂PParabolic.FunctionSpaces.spatialMeasure d.D :=
        integral_nonneg_of_ae hnonneg
    _ = (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime d epsilon he t ht v -
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime d epsilon he t ht w) (v-w) := by
        have hsub := integral_sub hv.1 hw.1
        have hpair := congrArg₂ (fun a b : ℝ => a - b) hv.2.symm hw.2.symm
        exact hsub.trans hpair

private theorem integral_dual_difference_nonneg {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (μ : Measure ℝ) (f g : ℝ → StrongDual ℝ V) (z : V)
    (hf : Integrable f μ) (hg : Integrable g μ)
    (h : ∀ᵐ t ∂μ, 0 ≤ f t z - g t z) (c : ℝ) (hc : 0 ≤ c) :
    0 ≤ (c • (∫ t, f t ∂μ) - c • (∫ t, g t ∂μ)) z := by
  have hfi : Integrable (fun t => f t z) μ :=
    (ContinuousLinearMap.apply ℝ ℝ z).integrable_comp hf
  have hgi : Integrable (fun t => g t z) μ :=
    (ContinuousLinearMap.apply ℝ ℝ z).integrable_comp hg
  have hI : 0 ≤ (∫ t, f t z ∂μ) - ∫ t, g t z ∂μ := by
    have h0 := integral_nonneg_of_ae h
    exact (integral_sub hfi hgi) ▸ h0
  have hmul := mul_nonneg hc hI
  have hpv := ContinuousLinearMap.integral_apply hf z
  have hpw := ContinuousLinearMap.integral_apply hg z
  simpa only [sub_apply, smul_apply, smul_eq_mul,
    hpv, hpw, mul_sub] using hmul

private theorem dual_sub_transfer {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a b c d : StrongDual ℝ V) (z : V) (ha : a = c) (hb : b = d)
    (h : 0 ≤ (a-b) z) : 0 ≤ c z - d z := by
  subst c
  subst d
  exact h

private theorem cDataEulerB_pairing_difference_nonnegative_ae
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (v w : d.V) : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      0 ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he v t (v-w) - PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he w t (v-w) := by
  filter_upwards [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime_ae d,
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime_eq_operator_ae d epsilon he v,
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime_eq_operator_ae d epsilon he w] with t ht hv hw
  have hm := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime_monotone d epsilon he t ht v w
  exact @dual_sub_transfer d.V
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime d epsilon he t ht v)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime d epsilon he t ht w)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he v t) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he w t)
    (v-w) (hv ht) (hw ht) hm

/-- Monotonicity passes to the actual Euler cell average. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage_monotone {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (k : Fin N) (v w : d.V) :
    0 ≤ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he v) k -
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he w) k) (v-w) := by
  let μ := (PParabolic.FunctionSpaces.timeMeasure d.T).restrict (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k)
  let Bv := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he v
  let Bw := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he w
  have hv : Integrable Bv μ := (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB_integrable d epsilon he v).mono_measure Measure.restrict_le_self
  have hw : Integrable Bw μ := (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB_integrable d epsilon he w).mono_measure Measure.restrict_le_self
  have hpoint : ∀ᵐ t ∂μ, 0 ≤ Bv t (v-w) - Bw t (v-w) :=
    ae_restrict_of_ae (s := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k)
      (Wiener.Resolutivity.Obstacle.cDataEulerB_pairing_difference_nonnegative_ae d epsilon he v w)
  have htau : 0 ≤ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)⁻¹ := by
    apply inv_nonneg.mpr
    apply div_nonneg d.T_pos.le
    exact_mod_cast (Nat.zero_le N)
  exact @Wiener.Resolutivity.Obstacle.integral_dual_difference_nonneg d.V
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    μ Bv Bw (v-w) hv hw hpoint (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)⁻¹ htau

/-- Fixed-time and cell-average monotonicity for the same source data. -/
private theorem cDataEuler_monotonicity {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (t : ℝ) (ht : t ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime d)
    (N : ℕ) (hN : 1 ≤ N) (k : Fin N) (v w : d.V) :
    (0 ≤ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime d epsilon he t ht v -
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime d epsilon he t ht w) (v-w)) ∧
    (0 ≤ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he v) k -
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he w) k) (v-w)) :=
  ⟨PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime_monotone d epsilon he t ht v w,
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage_monotone d epsilon he N hN k v w⟩

private theorem norm_power_class {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} (p : PParabolic.Exponent)
    (u : Lp E p.q μ) :
    ∃ (m : MemLp (fun x => ‖u x‖ ^ (p.val - 1)) p.dual.q μ),
      ‖m.toLp (fun x => ‖u x‖ ^ (p.val - 1))‖ = ‖u‖ ^ (p.val - 1) := by
  let r : ℝ := p.val - 1
  have hr : 0 < r := sub_pos.mpr p.one_lt
  have hm := (Lp.memLp u).norm_rpow_div (q := ENNReal.ofReal r) (Or.inl p.q_ne_zero) ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hr.le] at hm
  have hexp : p.q / ENNReal.ofReal r = p.dual.q :=
    (ENNReal.ofReal_div_of_pos hr).symm
  rw [hexp] at hm
  refine ⟨hm, ?_⟩
  rw [Lp.norm_toLp, eLpNorm_norm_rpow _ (Lp.aestronglyMeasurable u) hr]
  have heq : p.dual.q * ENNReal.ofReal r = p.q := by
    rw [← hexp]
    exact ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top
  rw [heq, ← ENNReal.toReal_rpow, ← Lp.norm_def]

private theorem vectorNemytskii_norm_bound {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {n : ℕ} (p : PParabolic.Exponent)
    (G : α → PParabolic.HilbertVec n → PParabolic.HilbertVec n)
    (hm : ∀ z, AEStronglyMeasurable (fun x => G x z) μ)
    (hc : ∀ᵐ x ∂μ, Continuous (G x))
    (g : α → ℝ) (hg : MemLp g p.dual.q μ) (C : ℝ)
    (hG : ∀ᵐ x ∂μ, ∀ z, ‖G x z‖ ≤ C * (g x + ‖z‖ ^ (p.val - 1)))
    (u : Lp (PParabolic.HilbertVec n) p.q μ) :
    ‖PParabolic.Analysis.Internal.vectorNemytskii p G hm hc g hg C hG u‖ ≤
      |C| * (‖hg.toLp g‖ + ‖u‖ ^ (p.val - 1)) := by
  obtain ⟨hp, hpNorm⟩ := norm_power_class p u
  let a := hg.norm.toLp (fun x => ‖g x‖)
  let b := hp.toLp (fun x => ‖u x‖ ^ (p.val - 1))
  have haNorm : ‖a‖ = ‖hg.toLp g‖ := by
    calc
      ‖a‖ = (eLpNorm (fun x => ‖g x‖) p.dual.q μ).toReal := Lp.norm_toLp _ _
      _ = (eLpNorm g p.dual.q μ).toReal := by rw [eLpNorm_norm g hg.aestronglyMeasurable]
      _ = ‖hg.toLp g‖ := (Lp.norm_toLp g hg).symm
  have hcmp : ‖PParabolic.Analysis.Internal.vectorNemytskii p G hm hc g hg C hG u‖ ≤ |C| * ‖a + b‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [PParabolic.Analysis.Internal.coeFn_vectorNemytskii p G hm hc g hg C hG u,
      hg.norm.coeFn_toLp, hp.coeFn_toLp, Lp.coeFn_add a b, hG] with x hn ha hb hab hx
    change (a+b) x = a x + b x at hab
    rw [hn, hab, ha, hb]
    have hn : 0 ≤ ‖g x‖ + ‖u x‖ ^ (p.val - 1) := by positivity
    have h0 := (hx (u x)).trans (le_abs_self _)
    rw [abs_mul] at h0
    have h1 : |g x + ‖u x‖ ^ (p.val - 1)| ≤ ‖g x‖ + ‖u x‖ ^ (p.val - 1) := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] using
        abs_add_le (g x) (‖u x‖ ^ (p.val - 1))
    rw [Real.norm_eq_abs, abs_of_nonneg hn]
    exact h0.trans (mul_le_mul_of_nonneg_left h1 (abs_nonneg C))
  calc
    _ ≤ |C| * ‖a+b‖ := hcmp
    _ ≤ |C| * (‖a‖ + ‖b‖) := mul_le_mul_of_nonneg_left (norm_add_le a b) (abs_nonneg C)
    _ = _ := by rw [haNorm, hpNorm]

private theorem clm_power_bound {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (T : V →L[ℝ] W) (v : V) (r : ℝ) (hr : 0 ≤ r) :
    ‖T v‖ ^ r ≤ ‖T‖ ^ r * ‖v‖ ^ r := by
  calc
    _ ≤ (‖T‖ * ‖v‖) ^ r := Real.rpow_le_rpow (norm_nonneg _) (T.le_opNorm v) hr
    _ = _ := Real.mul_rpow (norm_nonneg T) (norm_nonneg v)

private theorem clm_power_nonneg {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (T : V →L[ℝ] W) (r : ℝ) :
    0 ≤ ‖T‖ ^ r := Real.rpow_nonneg (norm_nonneg T) r

/-- Quantitative flux growth on the original graph space at each good time. -/
private theorem cDataEulerCommonFluxAtTime_growth {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (t : ℝ) (ht : t ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ v : d.V,
      ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonFluxAtTime d t ht v‖ ≤ K * (1 + ‖v‖ ^ (p.val-1)) := by
  let : NormedAddCommGroup d.V := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  let : NormedSpace ℝ d.V := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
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
  have heq : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonFluxAtTime d t ht = N ∘ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d := by
    funext v
    apply Lp.ext
    filter_upwards [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonFluxAtTime_ae d t ht v,
      PParabolic.Analysis.Internal.coeFn_vectorNemytskii p G hm hc g hg C' hG (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v)]
      with x h1 h2
    exact h1.trans h2.symm
  let K : ℝ := |C'| * (‖hg.toLp g‖ + ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d‖ ^ r + 1)
  refine ⟨K, by positivity, ?_⟩
  intro v
  have hgrad := @clm_power_bound d.V
    (Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure d.D))
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    inferInstance inferInstance (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d) v r hr.le
  have hnorm := vectorNemytskii_norm_bound p G hm hc g hg C' hG (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v)
  have hs : 0 ≤ ‖hg.toLp g‖ := norm_nonneg _
  have hgp := @clm_power_nonneg d.V
    (Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure d.D))
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    inferInstance inferInstance (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d) r
  have hvp : 0 ≤ ‖v‖ ^ r := Real.rpow_nonneg (norm_nonneg _) _
  have habs : 0 ≤ |C'| := abs_nonneg _
  have heval := congrFun heq v
  change PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonFluxAtTime d t ht v = N (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v) at heval
  rw [heval]
  change ‖PParabolic.Analysis.Internal.vectorNemytskii p G hm hc g hg C' hG (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v)‖ ≤ _
  have haux : ‖hg.toLp g‖ + ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖ ^ r ≤
      (‖hg.toLp g‖ + ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d‖ ^ r + 1) * (1 + ‖v‖ ^ r) := by
    calc
      _ ≤ ‖hg.toLp g‖ + ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d‖ ^ r * ‖v‖ ^ r := add_le_add le_rfl hgrad
      _ ≤ (‖hg.toLp g‖ + ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d‖ ^ r * ‖v‖ ^ r) +
          (‖hg.toLp g‖ * ‖v‖ ^ r + ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d‖ ^ r + 1 + ‖v‖ ^ r) :=
        le_add_of_nonneg_right (by positivity)
      _ = _ := by ring
  calc
    _ ≤ |C'| * (‖hg.toLp g‖ + ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖ ^ r) := hnorm
    _ ≤ |C'| * ((‖hg.toLp g‖ + ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d‖ ^ r + 1) * (1 + ‖v‖ ^ r)) :=
      mul_le_mul_of_nonneg_left haux habs
    _ = _ := by dsimp [K, r]; ring

/-- The capped source penalty density is uniformly bounded by the residual coefficient. -/
private theorem cDataEulerCommonPenaltyAtTime_norm_le {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon) (t : ℝ)
    (ht : t ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime d) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ v : d.V, ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonPenaltyAtTime d epsilon he t ht v‖ ≤ H := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let h := fun x : PParabolic.Space n => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d (x,t)
  let hc : MemLp h p.dual.q μ := ht.2.2.mono_exponent le_top
  refine ⟨‖hc.toLp h‖, norm_nonneg _, ?_⟩
  intro v
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonPenaltyAtTime_ae d epsilon he t ht v, hc.coeFn_toLp] with x hp hh
  rw [hp, hh]
  let u := (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) x - d.psiExtension (x,t)
  have hbound := PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyScalar_bounds (epsilon := epsilon) (s := u) he
  have habs : |PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyScalar epsilon u| ≤ 1 := abs_le.mpr ⟨hbound.1, by linarith [hbound.2]⟩
  change ‖h x * PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyScalar epsilon u‖ ≤ ‖h x‖
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  calc
    _ ≤ |h x| * 1 := mul_le_mul_of_nonneg_left habs (abs_nonneg _)
    _ = _ := mul_one _

private theorem clm_combine_growth {V X Y Z : Type*}
    [NormedAddCommGroup V] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (F : X →L[ℝ] Z) (P : Y →L[ℝ] Z) (f : V → X) (q : V → Y) (r : ℝ)
    (K H : ℝ) (hK : 0 ≤ K) (hH : 0 ≤ H)
    (hf : ∀ v, ‖f v‖ ≤ K * (1 + ‖v‖ ^ r)) (hp : ∀ v, ‖q v‖ ≤ H) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ v, ‖F (f v) + P (q v)‖ ≤ M * (1 + ‖v‖ ^ r) := by
  refine ⟨‖F‖ * K + ‖P‖ * H, by positivity, ?_⟩
  intro v
  have hv : 0 ≤ ‖v‖ ^ r := Real.rpow_nonneg (norm_nonneg _) _
  have hh : H ≤ H * (1 + ‖v‖ ^ r) := by nlinarith [mul_nonneg hH hv]
  calc
    _ ≤ ‖F (f v)‖ + ‖P (q v)‖ := norm_add_le _ _
    _ ≤ ‖F‖ * (K * (1 + ‖v‖ ^ r)) + ‖P‖ * (H * (1 + ‖v‖ ^ r)) := by
      exact add_le_add ((F.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hf v) (norm_nonneg F)))
        ((P.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((hp v).trans hh) (norm_nonneg P)))
    _ = _ := by ring

/-- Growth of the coherent Euler operator on the original graph space. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime_growth {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon) (t : ℝ)
    (ht : t ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ v : d.V,
      ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime d epsilon he t ht v‖ ≤ K * (1 + ‖v‖ ^ (p.val-1)) := by
  let : NormedAddCommGroup d.V := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  let : NormedSpace ℝ d.V := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  let : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
  let : NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d
  let _ : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  let P : Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D) →L[ℝ] StrongDual ℝ d.V :=
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDualPrecomposition (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))).comp
      ((ContinuousLinearMap.mul ℝ ℝ).lpPairing (PParabolic.FunctionSpaces.spatialMeasure d.D) p.dual.q p.q)
  let F := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSpatialFluxMap d
  obtain ⟨K, hK, hflux⟩ := Wiener.Resolutivity.Obstacle.cDataEulerCommonFluxAtTime_growth d t ht
  obtain ⟨H, hH, hpen⟩ := Wiener.Resolutivity.Obstacle.cDataEulerCommonPenaltyAtTime_norm_le d epsilon he t ht
  have hbound := @Wiener.Resolutivity.Obstacle.clm_combine_growth d.V
    (Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D))
    (Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D)) (StrongDual ℝ d.V)
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    inferInstance inferInstance inferInstance inferInstance
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d)
    F P (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonFluxAtTime d t ht)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonPenaltyAtTime d epsilon he t ht) (p.val-1) K H hK hH hflux hpen
  exact hbound

/-- The source fixed-time operator maps every graph norm ball to a bounded set. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime_bounded {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon) (t : ℝ)
    (ht : t ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime d) (R : ℝ) (hR : 0 ≤ R) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ v : d.V, ‖v‖ ≤ R →
      ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime d epsilon he t ht v‖ ≤ M := by
  obtain ⟨K, hK, hbound⟩ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime_growth d epsilon he t ht
  refine ⟨K * (1 + R ^ (p.val-1)), by positivity, ?_⟩
  intro v hv
  have hp := Real.rpow_le_rpow (norm_nonneg v) hv (sub_nonneg.mpr p.one_lt.le)
  exact (hbound v).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hp) hK)

/-- Source coefficient bounds hold on one full-measure set of time slices. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficients_uniform_ae {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    ∃ A H : ℝ, 0 ≤ A ∧ 0 ≤ H ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
        ‖d.aExtension (x,t)‖ ≤ A ∧ ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d (x,t)‖ ≤ H := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let ν := PParabolic.FunctionSpaces.timeMeasure d.T
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hcont : ContinuousOn d.aExtension (closure d.Q) :=
    d.aExtension_smooth.continuousOn.mono d.aNeighborhood_contains_closedCylinder
  obtain ⟨A, hA, hbound⟩ := PParabolic.Existence.Internal.Resolutivity.Obstacle.continuous_norm_bound_of_cData_closure d
    (fun y => ‖d.aExtension y‖) hcont.norm
  obtain ⟨H, hH, hres⟩ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction_ae_bound d
  have ha : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, ‖d.aExtension y‖ ≤ A := by
    have hself : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, y ∈ d.Q := by
      change ∀ᵐ y ∂((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)), y ∈ d.Q
      rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
      exact self_mem_ae_restrict (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_open d).measurableSet
    filter_upwards [hself] with y hy
    have hy' := hbound y (subset_closure hy)
    simpa only [Real.norm_eq_abs, abs_norm] using hy'
  have hh : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y‖ ≤ H := by
    have hr : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y‖ ≤ H := by
      change ∀ᵐ y ∂((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)), ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y‖ ≤ H
      rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
      exact hres
    filter_upwards [hr] with y hy
    have hy' : |PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y| ≤ H := by simpa [Real.norm_eq_abs] using hy
    change ‖max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0‖ ≤ H
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (abs_le.mp hy').2 hH
  have hpair : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      ‖d.aExtension y‖ ≤ A ∧ ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y‖ ≤ H := ha.and hh
  have hsections : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ,
      ‖d.aExtension (x,t)‖ ≤ A ∧ ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d (x,t)‖ ≤ H :=
    Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae hpair)
  exact ⟨A, H, hA, hH, hsections⟩

private theorem continuous_integral_of_uniform_ball_bound {V W : Type*}
    [NormedAddCommGroup V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (μ : Measure ℝ) [IsFiniteMeasure μ] (f : V → ℝ → W) (A : ℝ → V → W)
    (hsm : ∀ v, AEStronglyMeasurable (f v) μ)
    (hrep : ∀ v, f v =ᵐ[μ] fun t => A t v)
    (hcont : ∀ᵐ t ∂μ, Continuous (A t))
    (hbound : ∀ R : ℝ, 0 ≤ R → ∃ M : ℝ,
      ∀ᵐ t ∂μ, ∀ v, ‖v‖ ≤ R → ‖A t v‖ ≤ M) :
    Continuous (fun v => ∫ t, f v t ∂μ) := by
  apply continuous_iff_seqContinuous.mpr
  intro vs v hvs
  obtain ⟨R, hR⟩ := (Metric.isBounded_range_of_tendsto vs hvs).subset_closedBall 0
  let R' := max R 0
  have hR' : 0 ≤ R' := le_max_right R 0
  have hv : ∀ j, ‖vs j‖ ≤ R' := by
    intro j
    have hj := hR (Set.mem_range_self j)
    rw [Metric.mem_closedBall, dist_zero_right] at hj
    exact hj.trans (le_max_left _ _)
  obtain ⟨M, hM⟩ := hbound R' hR'
  have hrepAll : ∀ᵐ t ∂μ, ∀ j, f (vs j) t = A t (vs j) :=
    ae_all_iff.mpr (fun j => hrep (vs j))
  have hdom : ∀ j, ∀ᵐ t ∂μ, ‖f (vs j) t‖ ≤ (fun _ => M) t := by
    intro j
    filter_upwards [hM, hrep (vs j)] with t ht hr
    rw [hr]
    exact ht (vs j) (hv j)
  have hlim : ∀ᵐ t ∂μ, Tendsto (fun j => f (vs j) t) atTop (𝓝 (f v t)) := by
    filter_upwards [hrepAll, hrep v, hcont] with t hr hr0 ht
    have hh : (fun j => f (vs j) t) = fun j => A t (vs j) := funext hr
    rw [hh, hr0]
    exact (ht.tendsto v).comp hvs
  exact tendsto_integral_of_dominated_convergence (fun _ => M)
    (fun j => hsm (vs j)) (integrable_const M) hdom hlim

private theorem lp_norm_bound_by_constant {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} [IsFiniteMeasure μ] (p : PParabolic.Exponent)
    (u : Lp E p.q μ) (M : ℝ) (hM : 0 ≤ M)
    (hu : ∀ᵐ x ∂μ, ‖u x‖ ≤ M) :
    ‖u‖ ≤ M * μ.real Set.univ ^ (1 / p.val) := by
  let c := (Lp.const p.q μ) M
  have hc := Lp.coeFn_const p.q μ M
  have hn : ‖u‖ ≤ ‖c‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hu, hc] with x hx hy
    change c x = M at hy
    rw [hy, Real.norm_eq_abs, abs_of_nonneg hM]
    exact hx
  have hcNorm := Lp.norm_const' p.q μ M p.q_ne_zero p.q_lt_top.ne
  simp only [PParabolic.Exponent.q_toReal, Real.norm_eq_abs, abs_of_nonneg hM] at hcNorm
  exact hn.trans hcNorm.le

/-- A pointwise coefficient bound controls all source penalty outputs. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonPenaltyAtTime_uniform_bound {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon) (t : ℝ)
    (ht : t ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime d) (H : ℝ) (hH : 0 ≤ H)
    (hcoeff : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D, ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d (x,t)‖ ≤ H)
    (v : d.V) :
    ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonPenaltyAtTime d epsilon he t ht v‖ ≤
      H * (PParabolic.FunctionSpaces.spatialMeasure d.D).real Set.univ ^ (1 / p.dual.val) := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  apply Wiener.Resolutivity.Obstacle.lp_norm_bound_by_constant p.dual _ H hH
  filter_upwards [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonPenaltyAtTime_ae d epsilon he t ht v, hcoeff] with x hp hc
  rw [hp]
  let u := (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) x - d.psiExtension (x,t)
  have hb := PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyScalar_bounds (epsilon := epsilon) (s := u) he
  have habs : |PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyScalar epsilon u| ≤ 1 := abs_le.mpr ⟨hb.1, by linarith [hb.2]⟩
  change ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d (x,t) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyScalar epsilon u‖ ≤ H
  rw [Real.norm_eq_abs, abs_mul]
  have hcn : |PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d (x,t)| ≤ H := by simpa [Real.norm_eq_abs] using hc
  calc
    _ ≤ |PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d (x,t)| * 1 := mul_le_mul_of_nonneg_left habs (abs_nonneg _)
    _ ≤ H := by simpa using hcn

/-- A uniform spatial bound on the background yields one flux growth constant for all times. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonFluxAtTime_uniform_growth {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (A : ℝ) (hA : 0 ≤ A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, ∀ ht : t ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime d,
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D, ‖d.aExtension (x,t)‖ ≤ A) →
      ∀ v : d.V, ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonFluxAtTime d t ht v‖ ≤ K * (1 + ‖v‖ ^ (p.val-1)) := by
  let : NormedAddCommGroup d.V := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  let : NormedSpace ℝ d.V := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let r : ℝ := p.val - 1
  have hr : 0 < r := sub_pos.mpr p.one_lt
  obtain ⟨C, hC, hbound⟩ := PParabolic.Existence.Internal.shiftedFlux_growth p
  let C' : ℝ := C * (2 : ℝ) ^ r
  let D : ℝ := (A + (d.delta : ℝ)) ^ r * μ.real Set.univ ^ (1 / p.dual.val)
  have hD : 0 ≤ D := by positivity
  let K : ℝ := |C'| * (D + ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d‖ ^ r + 1)
  refine ⟨K, by positivity, ?_⟩
  intro t ht ha v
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
  have hG : ∀ᵐ x ∂μ, ∀ z, ‖G x z‖ ≤ C' * (g x + ‖z‖ ^ r) := by
    refine Filter.Eventually.of_forall ?_
    intro x z
    have h0 := hbound d.dimension_pos d.delta hsing hdeg (a x) z
    have heq : ‖a x‖ + ‖z‖ + (d.delta : ℝ) = (‖a x‖ + (d.delta : ℝ)) + ‖z‖ := by ring
    rw [heq] at h0
    have h1 := Wiener.Resolutivity.Obstacle.rpow_sum_estimate r (‖a x‖ + (d.delta : ℝ)) ‖z‖ hr (by positivity) (norm_nonneg z)
    change ‖PParabolic.Existence.Internal.shiftedFlux p d.delta (fun _ : Unit => a x) () z‖ ≤ _
    calc
      _ ≤ C * ((‖a x‖ + (d.delta : ℝ)) + ‖z‖) ^ r := h0
      _ ≤ C * ((2 : ℝ) ^ r * (g x + ‖z‖ ^ r)) := mul_le_mul_of_nonneg_left h1 hC.le
      _ = C' * (g x + ‖z‖ ^ r) := by dsimp [C']; ring
  let N := PParabolic.Analysis.Internal.vectorNemytskii p G hm hc g hg C' hG
  have heq : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonFluxAtTime d t ht = N ∘ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d := by
    funext v
    apply Lp.ext
    filter_upwards [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonFluxAtTime_ae d t ht v,
      PParabolic.Analysis.Internal.coeFn_vectorNemytskii p G hm hc g hg C' hG (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v)]
      with x h1 h2
    exact h1.trans h2.symm
  have hgBound : ‖hg.toLp g‖ ≤ D := by
    apply Wiener.Resolutivity.Obstacle.lp_norm_bound_by_constant p.dual _ ((A + (d.delta : ℝ)) ^ r) (by positivity)
    filter_upwards [ha, hg.coeFn_toLp] with x hx hxg
    rw [hxg]
    change ‖(‖a x‖ + (d.delta : ℝ)) ^ r‖ ≤ (A + (d.delta : ℝ)) ^ r
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    exact Real.rpow_le_rpow (by positivity) (add_le_add hx le_rfl) hr.le
  have hgrad := @Wiener.Resolutivity.Obstacle.clm_power_bound d.V
    (Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure d.D))
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    inferInstance inferInstance (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d) v r hr.le
  have hnorm := Wiener.Resolutivity.Obstacle.vectorNemytskii_norm_bound p G hm hc g hg C' hG (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v)
  have hs : 0 ≤ ‖hg.toLp g‖ := norm_nonneg _
  have hgp := @Wiener.Resolutivity.Obstacle.clm_power_nonneg d.V
    (Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure d.D))
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    inferInstance inferInstance (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d) r
  have hvp : 0 ≤ ‖v‖ ^ r := Real.rpow_nonneg (norm_nonneg _) _
  have habs : 0 ≤ |C'| := abs_nonneg _
  have heval := congrFun heq v
  change PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonFluxAtTime d t ht v = N (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v) at heval
  rw [heval]
  change ‖PParabolic.Analysis.Internal.vectorNemytskii p G hm hc g hg C' hG (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v)‖ ≤ _
  have haux : ‖hg.toLp g‖ + ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖ ^ r ≤
      (D + ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d‖ ^ r + 1) * (1 + ‖v‖ ^ r) := by
    calc
      _ ≤ D + ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d‖ ^ r * ‖v‖ ^ r := add_le_add hgBound hgrad
      _ ≤ (D + ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d‖ ^ r * ‖v‖ ^ r) +
          (D * ‖v‖ ^ r + ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d‖ ^ r + 1 + ‖v‖ ^ r) :=
        le_add_of_nonneg_right (by positivity)
      _ = _ := by ring
  calc
    _ ≤ |C'| * (‖hg.toLp g‖ + ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖ ^ r) := hnorm
    _ ≤ |C'| * ((D + ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d‖ ^ r + 1) * (1 + ‖v‖ ^ r)) :=
      mul_le_mul_of_nonneg_left haux habs
    _ = _ := by dsimp [K, r]; ring


private theorem clm_uniform_growth {V X Y Z : Type*}
    [NormedAddCommGroup V] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (F : X →L[ℝ] Z) (P : Y →L[ℝ] Z) (r K H : ℝ) (hK : 0 ≤ K) (hH : 0 ≤ H) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (f : V → X) (q : V → Y),
      (∀ v, ‖f v‖ ≤ K * (1 + ‖v‖ ^ r)) → (∀ v, ‖q v‖ ≤ H) →
      ∀ v, ‖F (f v) + P (q v)‖ ≤ M * (1 + ‖v‖ ^ r) := by
  refine ⟨‖F‖ * K + ‖P‖ * H, by positivity, ?_⟩
  intro f q hf hp v
  have hv : 0 ≤ ‖v‖ ^ r := Real.rpow_nonneg (norm_nonneg _) _
  have hh : H ≤ H * (1 + ‖v‖ ^ r) := by nlinarith [mul_nonneg hH hv]
  calc
    _ ≤ ‖F (f v)‖ + ‖P (q v)‖ := norm_add_le _ _
    _ ≤ ‖F‖ * (K * (1 + ‖v‖ ^ r)) + ‖P‖ * (H * (1 + ‖v‖ ^ r)) := by
      exact add_le_add ((F.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hf v) (norm_nonneg F)))
        ((P.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((hp v).trans hh) (norm_nonneg P)))
    _ = _ := by ring

private theorem cDataEulerUniformCombine {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (K H : ℝ) (hK : 0 ≤ K) (hH : 0 ≤ H) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (epsilon : ℝ) (he : 0 < epsilon) (t : ℝ)
      (ht : t ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime d),
      (∀ v, ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonFluxAtTime d t ht v‖ ≤ K * (1 + ‖v‖ ^ (p.val-1))) →
      (∀ v, ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonPenaltyAtTime d epsilon he t ht v‖ ≤ H) →
      ∀ v, ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime d epsilon he t ht v‖ ≤ M * (1 + ‖v‖ ^ (p.val-1)) := by
  let : NormedAddCommGroup d.V := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  let : NormedSpace ℝ d.V := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  let : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
  let : NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d
  let _ : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  let P : Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D) →L[ℝ] StrongDual ℝ d.V :=
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDualPrecomposition (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))).comp
      ((ContinuousLinearMap.mul ℝ ℝ).lpPairing (PParabolic.FunctionSpaces.spatialMeasure d.D) p.dual.q p.q)
  let F := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSpatialFluxMap d
  obtain ⟨M, hM, hcombine⟩ := @clm_uniform_growth d.V
    (Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D))
    (Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D)) (StrongDual ℝ d.V)
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    inferInstance inferInstance inferInstance inferInstance
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d)
    F P (p.val-1) K H hK hH
  refine ⟨M, hM, ?_⟩
  intro epsilon he t ht hf hp v
  change ‖F (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonFluxAtTime d t ht v) + P (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonPenaltyAtTime d epsilon he t ht v)‖ ≤ _
  exact hcombine _ _ hf hp v

/-- One source growth constant works for almost every time and all inputs. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime_uniform_growth {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      ∀ ht : t ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime d, ∀ v : d.V,
        ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime d epsilon he t ht v‖ ≤ M * (1 + ‖v‖ ^ (p.val-1)) := by
  obtain ⟨A, H, hA, hH, hs⟩ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficients_uniform_ae d
  obtain ⟨K, hK, hk⟩ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonFluxAtTime_uniform_growth d A hA
  let H' := H * (PParabolic.FunctionSpaces.spatialMeasure d.D).real Set.univ ^ (1 / p.dual.val)
  have hH' : 0 ≤ H' := by positivity
  obtain ⟨M, hM, hcombine⟩ := Wiener.Resolutivity.Obstacle.cDataEulerUniformCombine d K H' hK hH'
  refine ⟨M, hM, ?_⟩
  filter_upwards [hs] with t hslice
  intro ht
  have ha : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D, ‖d.aExtension (x,t)‖ ≤ A := hslice.mono fun _ h => h.1
  have hh : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D, ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d (x,t)‖ ≤ H := hslice.mono fun _ h => h.2
  have hp : ∀ v, ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonPenaltyAtTime d epsilon he t ht v‖ ≤ H' :=
    fun v => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonPenaltyAtTime_uniform_bound d epsilon he t ht H hH hh v
  exact hcombine epsilon he t ht (hk t ht ha) hp

private theorem continuous_integral_good_time {V W : Type*}
    [NormedAddCommGroup V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (μ : Measure ℝ) [IsFiniteMeasure μ] (f : V → ℝ → W)
    (Good : ℝ → Prop) (A : ∀ t, Good t → V → W)
    (hgood : ∀ᵐ t ∂μ, Good t)
    (hsm : ∀ v, AEStronglyMeasurable (f v) μ)
    (hrep : ∀ v, ∀ᵐ t ∂μ, ∀ ht : Good t, A t ht v = f v t)
    (hcont : ∀ t ht, Continuous (A t ht))
    (hbound : ∀ R : ℝ, 0 ≤ R → ∃ M : ℝ,
      ∀ᵐ t ∂μ, ∀ ht : Good t, ∀ v, ‖v‖ ≤ R → ‖A t ht v‖ ≤ M) :
    Continuous (fun v => ∫ t, f v t ∂μ) :=
  PParabolic.Existence.Internal.Existence.Rothe.eulerContinuousIntegralGoodTime μ f Good A
    hgood hsm hrep hcont hbound

private theorem continuous_average_good_time {V W : Type*}
    [NormedAddCommGroup V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (μ : Measure ℝ) [IsFiniteMeasure μ] (f : V → ℝ → W)
    (Good : ℝ → Prop) (A : ∀ t, Good t → V → W)
    (hgood : ∀ᵐ t ∂μ, Good t)
    (hsm : ∀ v, AEStronglyMeasurable (f v) μ)
    (hrep : ∀ v, ∀ᵐ t ∂μ, ∀ ht : Good t, A t ht v = f v t)
    (hcont : ∀ t ht, Continuous (A t ht))
    (hbound : ∀ R : ℝ, 0 ≤ R → ∃ M : ℝ,
      ∀ᵐ t ∂μ, ∀ ht : Good t, ∀ v, ‖v‖ ≤ R → ‖A t ht v‖ ≤ M)
    (c : ℝ) : Continuous (fun v => c • ∫ t, f v t ∂μ) :=
  continuous_const.smul (continuous_integral_good_time μ f Good A hgood hsm hrep hcont hbound)

private theorem cDataEulerCommonB_uniform_ball {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon) (R : ℝ) (hR : 0 ≤ R) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      ∀ ht : t ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime d, ∀ v : d.V,
        ‖v‖ ≤ R → ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime d epsilon he t ht v‖ ≤ M := by
  obtain ⟨K, hK, hk⟩ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime_uniform_growth d epsilon he
  refine ⟨K * (1 + R ^ (p.val-1)), by positivity, ?_⟩
  filter_upwards [hk] with t ht ht' v hv
  have hp := Real.rpow_le_rpow (norm_nonneg v) hv (sub_nonneg.mpr p.one_lt.le)
  exact (ht ht' v).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hp) hK)

/-- The actual Euler cell average is norm-continuous on the original graph space. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage_continuous {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (k : Fin N) :
    Continuous (fun v : d.V => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he v) k) := by
  let : NormedAddCommGroup d.V := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  let : NormedSpace ℝ d.V := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  let : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
  let : NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d
  let μ := (PParabolic.FunctionSpaces.timeMeasure d.T).restrict (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k)
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure μ := inferInstance
  apply @Wiener.Resolutivity.Obstacle.continuous_average_good_time d.V (StrongDual ℝ d.V)
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d)
    μ inferInstance (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he)
    (fun t => t ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime d)
    (fun t ht => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime d epsilon he t ht)
  · exact ae_restrict_of_ae (s := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime_ae d)
  · intro v
    exact (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB_aestronglyMeasurable d epsilon he v).mono_measure Measure.restrict_le_self
  · intro v
    exact ae_restrict_of_ae (s := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime_eq_operator_ae d epsilon he v)
  · intro t ht
    exact PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime_continuous d epsilon he t ht
  · intro R hR
    obtain ⟨M, _, hM⟩ := Wiener.Resolutivity.Obstacle.cDataEulerCommonB_uniform_ball d epsilon he R hR
    exact ⟨M, ae_restrict_of_ae (s := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k) hM⟩

private theorem integral_average_good_bound {V W : Type*}
    [NormedAddCommGroup V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (μ : Measure ℝ) [IsFiniteMeasure μ] (f : V → ℝ → W)
    (Good : ℝ → Prop) (A : ∀ t, Good t → V → W)
    (hgood : ∀ᵐ t ∂μ, Good t)
    (hrep : ∀ v, ∀ᵐ t ∂μ, ∀ ht : Good t, A t ht v = f v t)
    (R M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ᵐ t ∂μ, ∀ ht : Good t, ∀ v, ‖v‖ ≤ R → ‖A t ht v‖ ≤ M)
    (c : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ v, ‖v‖ ≤ R → ‖c • ∫ t, f v t ∂μ‖ ≤ C := by
  refine ⟨|c| * (M * μ.real Set.univ), by positivity, ?_⟩
  intro v hv
  have hvbound : ∀ᵐ t ∂μ, ‖f v t‖ ≤ M := by
    filter_upwards [hgood, hrep v, hbound] with t ht hr hb
    rw [← hr ht]
    exact hb ht v hv
  have hint := norm_integral_le_of_norm_le_const hvbound
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hint (abs_nonneg c)

/-- Every graph norm ball has bounded image under the source Euler cell average. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage_bounded {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (k : Fin N) (R : ℝ) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : d.V, ‖v‖ ≤ R →
      ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he v) k‖ ≤ C := by
  let : NormedAddCommGroup d.V := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  let : NormedSpace ℝ d.V := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  let : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
  let : NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d
  let μ := (PParabolic.FunctionSpaces.timeMeasure d.T).restrict (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k)
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure μ := inferInstance
  obtain ⟨M, hM, hbound⟩ := Wiener.Resolutivity.Obstacle.cDataEulerCommonB_uniform_ball d epsilon he R hR
  apply @Wiener.Resolutivity.Obstacle.integral_average_good_bound d.V (StrongDual ℝ d.V)
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d)
    μ inferInstance (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he)
    (fun t => t ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime d)
    (fun t ht => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime d epsilon he t ht)
  · exact ae_restrict_of_ae (s := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime_ae d)
  · intro v
    exact ae_restrict_of_ae (s := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime_eq_operator_ae d epsilon he v)
  · exact hM
  · exact ae_restrict_of_ae (s := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k) hbound

/-- Source fixed-time and cell-average continuity and boundedness on norm balls. -/
private theorem cDataEuler_continuity_and_bounded {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon) :
    (∀ t : ℝ, ∀ ht : t ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime d,
      Continuous (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime d epsilon he t ht) ∧
      ∀ R : ℝ, 0 ≤ R → ∃ M : ℝ, 0 ≤ M ∧ ∀ v : d.V, ‖v‖ ≤ R →
        ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime d epsilon he t ht v‖ ≤ M) ∧
    (∀ (N : ℕ) (hN : 1 ≤ N) (k : Fin N),
      Continuous (fun v : d.V => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he v) k) ∧
      ∀ R : ℝ, 0 ≤ R → ∃ M : ℝ, 0 ≤ M ∧ ∀ v : d.V, ‖v‖ ≤ R →
        ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he v) k‖ ≤ M) := by
  constructor
  · intro t ht
    exact ⟨PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime_continuous d epsilon he t ht,
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime_bounded d epsilon he t ht⟩
  · intro N hN k
    exact ⟨PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage_continuous d epsilon he N hN k,
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage_bounded d epsilon he N hN k⟩

end Wiener.Resolutivity.Obstacle
end
