/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Legacy.EulerScheme
public import PParabolic.Existence.Rothe.EulerUniformFlux
import PParabolic.Existence.Rothe.Legacy.EulerCellContinuity
import PParabolic.Obstacle.Shifted.EulerUniformGradient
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
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerUniformFluxGraphNormedAddCommGroup {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup d.V := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerUniformFluxGraphNormedSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ d.V := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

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

/-- Source flux growth with the constant fixed by geometry and coefficient bounds. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerUniformSourceFluxGrowth {n : ℕ} (p : PParabolic.Exponent)
    (center : PParabolic.Space n) (radius A Delta : ℝ) (hA : 0 ≤ A) (hDelta : 0 ≤ Delta) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (d : PParabolic.ShiftedObstacleData n p), d.center = center → d.radius = radius →
      (d.delta : ℝ) ≤ Delta → ∀ t : ℝ, ∀ ht : t ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime d,
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D, ‖d.aExtension (x,t)‖ ≤ A) →
      ∀ v : d.V, ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonFluxAtTime d t ht v‖ ≤ K * (1 + ‖v‖ ^ (p.val-1)) := by
  let r : ℝ := p.val - 1
  have hr : 0 < r := sub_pos.mpr p.one_lt
  obtain ⟨C, hC, hbound⟩ := PParabolic.Existence.Internal.shiftedFlux_growth p
  let C' : ℝ := C * (2 : ℝ) ^ r
  let D0 : ℝ := (A + Delta) ^ r * (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain center radius)).real Set.univ ^ (1 / p.dual.val)
  have hD0 : 0 ≤ D0 := by positivity
  refine ⟨|C'| * (D0 + 2), by positivity, ?_⟩
  intro d hc0 hr0 hdel t ht ha v
  let : NormedAddCommGroup d.V := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  let : NormedSpace ℝ d.V := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let D : ℝ := (A + (d.delta : ℝ)) ^ r * μ.real Set.univ ^ (1 / p.dual.val)
  have hD : 0 ≤ D := by positivity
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
  have hgrad : ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖ ^ r ≤ ‖v‖ ^ r :=
    Real.rpow_le_rpow (norm_nonneg _) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerUniformGradientMap_pointwise d v) hr.le
  have hnorm := Wiener.Resolutivity.Obstacle.vectorNemytskii_norm_bound p G hm hc g hg C' hG (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v)
  have hs : 0 ≤ ‖hg.toLp g‖ := norm_nonneg _
  have hvp : 0 ≤ ‖v‖ ^ r := Real.rpow_nonneg (norm_nonneg _) _
  have habs : 0 ≤ |C'| := abs_nonneg _
  have heval := congrFun heq v
  change PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonFluxAtTime d t ht v = N (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v) at heval
  rw [heval]
  change ‖PParabolic.Analysis.Internal.vectorNemytskii p G hm hc g hg C' hG (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v)‖ ≤ _
  have haux : ‖hg.toLp g‖ + ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖ ^ r ≤
      (D + 2) * (1 + ‖v‖ ^ r) := by
    have hbase := add_le_add hgBound hgrad
    have hprod := mul_nonneg hD hvp
    nlinarith only [hbase, hD, hvp, hprod]
  have hmu : μ = PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain center radius) := by
    change PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain d.center d.radius) = _
    rw [hc0, hr0]
  have hDcmp : D ≤ D0 := by
    dsimp only [D, D0]
    rw [hmu]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (by positivity) (by linarith only [hdel]) hr.le) (by positivity)
  calc
    _ ≤ |C'| * (‖hg.toLp g‖ + ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖ ^ r) := hnorm
    _ ≤ |C'| * ((D + 2) * (1 + ‖v‖ ^ r)) :=
      mul_le_mul_of_nonneg_left haux habs
    _ ≤ |C'| * ((D0 + 2) * (1 + ‖v‖ ^ r)) := by
      apply mul_le_mul_of_nonneg_left _ habs
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith only [hDcmp]
    _ = _ := by ring


end Wiener.Resolutivity.Obstacle
end
