/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.ReactionDualConstruction
import PParabolic.Existence.Rothe.Legacy.ShiftedFluxContinuity
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.DualPairingDifference
public import PParabolic.Existence.Rothe.Legacy.EulerOperator
import PParabolic.Existence.Rothe.Legacy.EulerCellSteps
import PParabolic.FunctionSpaces.TimeDependent.ProductLpFubini
import PParabolic.Analysis.EpsilonYoung
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.Output
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace Wiener.Resolutivity.Obstacle
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10dGraphNAG {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) : NormedAddCommGroup (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10dGraphNS {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p hD

private theorem c10TG_norm_smul_real_pos {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (R : ℝ) (hR : 0 < R) (x : E) :
    ‖R • x‖ = R * ‖x‖ := by
  calc
    ‖R • x‖ = ‖R‖ * ‖x‖ := norm_smul R x
    _ = R * ‖x‖ := by rw [Real.norm_eq_abs, abs_of_pos hR]
/-- Lp extension preserves a pointwise norm domination of linear maps. -/
private theorem c10_continuousLinearMap_compLpL_norm_le {V E F : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : PParabolic.Exponent) {μ : Measure ℝ}
    (j : V →L[ℝ] E) (g : V →L[ℝ] F)
    (u : Lp V p.q μ) (R : ℝ) (hR : 0 < R)
    (hpoint : ∀ v : V, ‖j v‖ ≤ R * ‖g v‖) :
    ‖j.compLpL p.q μ u‖ ≤ R * ‖g.compLpL p.q μ u‖ := by
  have hdom : ∀ᵐ t ∂μ,
      ‖(j.compLpL p.q μ u) t‖ ≤ ‖(R • (g.compLpL p.q μ u)) t‖ := by
    filter_upwards [j.coeFn_compLpL u, g.coeFn_compLpL u,
      Lp.coeFn_smul R (g.compLpL p.q μ u)] with t hj hg hgs
    calc
      ‖(j.compLpL p.q μ u) t‖ = ‖j (u.1 t)‖ :=
        congrArg (fun v : E => ‖v‖) hj
      _ ≤ R * ‖g (u.1 t)‖ := hpoint (u.1 t)
      _ = R * ‖(g.compLpL p.q μ u) t‖ :=
        congrArg (fun x : ℝ => R * x) (congrArg norm hg).symm
      _ = ‖R • (g.compLpL p.q μ u t)‖ :=
        (c10TG_norm_smul_real_pos R hR _).symm
      _ = ‖(R • (g.compLpL p.q μ u)) t‖ := congrArg norm hgs.symm
  have hnorm : ‖j.compLpL p.q μ u‖ ≤ ‖R • (g.compLpL p.q μ u)‖ :=
    Lp.norm_le_norm_of_ae_le hdom
  have hs : ‖R • (g.compLpL p.q μ u)‖ = R * ‖g.compLpL p.q μ u‖ :=
    c10TG_norm_smul_real_pos R hR _
  exact hnorm.trans_eq hs

private theorem c10d_fixed_poincare {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    ∃ R : ℝ, 0 < R ∧ ∀ v : d.V,
      ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖ ≤
        R * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖ := by
  obtain ⟨R, hR, hpoin⟩ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEuler_graph_poincare d
  refine ⟨R, hR, ?_⟩
  intro v
  let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let j : d.V →L[ℝ] Lp ℝ p.q μ := PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD
  let g : d.V →L[ℝ] Lp (PParabolic.HilbertVec n) p.q μ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d
  have hPv : ‖j v‖ =
      (eLpNorm (fun x => PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD v x) p.q μ).toReal := by
    rw [Lp.norm_def]
  have hGv : ‖g v‖ =
      (eLpNorm (fun x => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v x) p.q μ).toReal := by
    rw [Lp.norm_def]
  have h := hpoin v
  change (eLpNorm (fun x => PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD v x) p.q μ).toReal ≤
      R * (eLpNorm (fun x => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v x) p.q μ).toReal at h
  calc
    ‖j v‖ = _ := hPv
    _ ≤ _ := h
    _ = R * ‖g v‖ := congrArg (fun x : ℝ => R * x) hGv.symm


private noncomputable def c10dValueTimeMap {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ]
      Lp (Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure d.D)) p.q (PParabolic.FunctionSpaces.timeMeasure d.T) := by
  let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let j : PParabolic.MixedGraph p hD →L[ℝ] Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD
  exact j.compLpL p.q (PParabolic.FunctionSpaces.timeMeasure d.T)

private noncomputable def c10dGradientTimeMap {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ]
      Lp (Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure d.D)) p.q
      (PParabolic.FunctionSpaces.timeMeasure d.T) := by
  let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let g : PParabolic.MixedGraph p hD →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d
  exact g.compLpL p.q (PParabolic.FunctionSpaces.timeMeasure d.T)

private theorem c10d_time_poincare {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (R : ℝ) (hR : 0 < R)
    (hpoin : ∀ v : d.V,
      ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖ ≤
        R * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖)
    (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T) :
    ‖c10dValueTimeMap d u‖ ≤ R * ‖c10dGradientTimeMap d u‖ := by
  let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let ν := PParabolic.FunctionSpaces.timeMeasure d.T
  let j : PParabolic.MixedGraph p hD →L[ℝ] Lp ℝ p.q μ := PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD
  let g : PParabolic.MixedGraph p hD →L[ℝ] Lp (PParabolic.HilbertVec n) p.q μ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d
  have hp : ∀ v : PParabolic.MixedGraph p hD, ‖j v‖ ≤ R * ‖g v‖ := hpoin
  change ‖j.compLpL p.q ν u‖ ≤ R * ‖g.compLpL p.q ν u‖
  exact c10_continuousLinearMap_compLpL_norm_le p j g u R hR hp


private theorem c10d_value_time_norm {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)
    (V : Lp ℝ p.q ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)))
    (hV : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      V (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
        (u.1 t) x) :
    ‖c10dValueTimeMap d u‖ = ‖V‖ := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let ν := PParabolic.FunctionSpaces.timeMeasure d.T
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let j : PParabolic.MixedGraph p hD →L[ℝ] Lp ℝ p.q μ := PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD
  have hmap : ∀ᵐ t ∂ν, (c10dValueTimeMap d u) t = j (u.1 t) := by
    change ∀ᵐ t ∂ν, (j.compLpL p.q ν u) t = j (u.1 t)
    exact j.coeFn_compLpL u
  have hsec : ∀ᵐ t ∂ν, ((c10dValueTimeMap d u) t : PParabolic.Space n → ℝ) =ᵐ[μ]
      fun x => V (x,t) := by
    filter_upwards [hmap, hV] with t ht hVt
    rw [ht]
    filter_upwards [hVt] with x hx
    exact hx.symm
  exact PParabolic.FunctionSpaces.Internal.norm_eq_of_lp_sections p V (c10dValueTimeMap d u) hsec

private theorem c10d_gradient_time_norm {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)
    (G : Lp (PParabolic.HilbertVec n) p.q ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)))
    (hG : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      G (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.1 t) x) :
    ‖c10dGradientTimeMap d u‖ = ‖G‖ := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let ν := PParabolic.FunctionSpaces.timeMeasure d.T
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let g : PParabolic.MixedGraph p hD →L[ℝ] Lp (PParabolic.HilbertVec n) p.q μ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d
  have hmap : ∀ᵐ t ∂ν, (c10dGradientTimeMap d u) t = g (u.1 t) := by
    change ∀ᵐ t ∂ν, (g.compLpL p.q ν u) t = g (u.1 t)
    exact g.coeFn_compLpL u
  have hsec : ∀ᵐ t ∂ν,
      ((c10dGradientTimeMap d u) t : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[μ]
        fun x => G (x,t) := by
    filter_upwards [hmap, hG] with t ht hGt
    rw [ht]
    filter_upwards [hGt] with x hx
    exact hx.symm
  exact PParabolic.FunctionSpaces.Internal.norm_eq_of_lp_sections p G (c10dGradientTimeMap d u) hsec

private theorem c10d_product_poincare_of_R {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (R : ℝ) (hR : 0 < R)
    (hpoin : ∀ v : d.V,
      ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖ ≤
        R * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖)
    (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)
    (V : Lp ℝ p.q ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)))
    (G : Lp (PParabolic.HilbertVec n) p.q ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)))
    (hV : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      V (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
        (u.1 t) x)
    (hG : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      G (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.1 t) x) :
    ‖V‖ ≤ R * ‖G‖ := by
  have hv : ‖c10dValueTimeMap d u‖ = ‖V‖ := @c10d_value_time_norm n p d u V hV
  have hg : ‖c10dGradientTimeMap d u‖ = ‖G‖ := @c10d_gradient_time_norm n p d u G hG
  have ht : ‖c10dValueTimeMap d u‖ ≤ R * ‖c10dGradientTimeMap d u‖ :=
    @c10d_time_poincare n p d R hR hpoin u
  calc
    ‖V‖ = ‖c10dValueTimeMap d u‖ := hv.symm
    _ ≤ R * ‖c10dGradientTimeMap d u‖ := ht
    _ = R * ‖G‖ := congrArg (fun x : ℝ => R * x) hg


/-- The source-cylinder value class is controlled by its source gradient class. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C10_product_poincare {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    ∃ R : ℝ, 0 < R ∧
      ∀ (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)
        (V : Lp ℝ p.q ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)))
        (G : Lp (PParabolic.HilbertVec n) p.q ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))),
        (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
          V (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
            (u.1 t) x) →
        (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
          G (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.1 t) x) →
        ‖V‖ ≤ R * ‖G‖ := by
  have hsel : ∃ R : ℝ, 0 < R ∧ ∀ v : d.V,
      ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖ ≤
        R * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖ := @Wiener.Resolutivity.Obstacle.c10d_fixed_poincare n p d
  rcases hsel with ⟨R, hR, hfixed⟩
  refine ⟨R, hR, ?_⟩
  intro u V G hV hG
  exact @Wiener.Resolutivity.Obstacle.c10d_product_poincare_of_R n p d R hR hfixed u V G hV hG

private theorem c10d_integral_norm_le {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} [IsFiniteMeasure μ]
    (p : PParabolic.Exponent) (V : Lp E p.q μ) :
    (∫ x, ‖V x‖ ∂μ) ≤ ‖V‖ * μ.real Set.univ ^ (1 / p.conjugate) := by
  have hf : MemLp (fun x => ‖V x‖) (ENNReal.ofReal p.val) μ := (Lp.memLp V).norm
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg
    (μ := μ) p.real_holder_conjugate
    (f := fun x => ‖V x‖) (g := fun _ => (1 : ℝ))
    (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ fun _ => zero_le_one)
    hf (memLp_const 1)
  have hroot : (‖V‖ ^ p.val) ^ (1 / p.val) = ‖V‖ := by
    have he : p.val * (1 / p.val) = 1 := by
      simpa only [one_div] using mul_inv_cancel₀ p.pos.ne'
    rw [← Real.rpow_mul (norm_nonneg V), he, Real.rpow_one]
  rw [← PParabolic.Analysis.Internal.lp_norm_rpow_integral p V, hroot] at hholder
  simpa only [mul_one, Real.one_rpow, integral_const, smul_eq_mul] using hholder

private theorem c10d_young_absorb (p : PParabolic.Exponent) (c B : ℝ) (hc : 0 < c) (hB : 0 ≤ B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a : ℝ, 0 ≤ a → B * a ≤ (c / 2) * a ^ p.val + K := by
  let K : ℝ := ((p.val * (c / 2)) ^ (-p.conjugate / p.val) / p.conjugate) * B ^ p.conjugate
  have hK : 0 ≤ K := by
    dsimp [K]
    have hq : 0 < p.conjugate := p.real_holder_conjugate.symm.pos
    exact mul_nonneg (div_nonneg (Real.rpow_nonneg
      (mul_nonneg p.pos.le (by linarith)) _) hq.le) (Real.rpow_nonneg hB _)
  refine ⟨K, hK, ?_⟩
  intro a ha
  have hy := PParabolic.Analysis.Internal.young_epsilon_reciprocal_power p.val p.conjugate (c / 2) a B
    p.real_holder_conjugate (by linarith) ha hB
  simpa only [mul_comm B a] using hy


private theorem c10d_absorb_classes {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} [IsFiniteMeasure μ]
    (p : PParabolic.Exponent) (c B R K : ℝ) (hB : 0 ≤ B)
    (V : Lp ℝ p.q μ) (G : Lp E p.q μ) (hp : ‖V‖ ≤ R * ‖G‖)
    (hy : ∀ a : ℝ, 0 ≤ a →
      (B * R * μ.real Set.univ ^ (1 / p.conjugate)) * a ≤
        (c / 2) * a ^ p.val + K) :
    B * (∫ y, |V y| ∂μ) ≤ (c / 2) * (∫ y, ‖G y‖ ^ p.val ∂μ) + K := by
  let M : ℝ := μ.real Set.univ ^ (1 / p.conjugate)
  have hM : 0 ≤ M := Real.rpow_nonneg measureReal_nonneg _
  have hv : (∫ y, |V y| ∂μ) ≤ ‖V‖ * M := by
    simpa only [Real.norm_eq_abs] using (@c10d_integral_norm_le α ℝ _ _ μ
      (inferInstance : IsFiniteMeasure μ) p V)
  have h1 : B * (∫ y, |V y| ∂μ) ≤ B * (‖V‖ * M) :=
    mul_le_mul_of_nonneg_left hv hB
  have h2 : ‖V‖ * M ≤ (R * ‖G‖) * M := mul_le_mul_of_nonneg_right hp hM
  have h3 : B * (‖V‖ * M) ≤ B * ((R * ‖G‖) * M) :=
    mul_le_mul_of_nonneg_left h2 hB
  have hforce : B * (∫ y, |V y| ∂μ) ≤ (B * R * M) * ‖G‖ := by
    nlinarith only [h1, h3]
  have habs : (B * R * M) * ‖G‖ ≤ (c / 2) * ‖G‖ ^ p.val + K :=
    hy ‖G‖ (norm_nonneg G)
  rw [PParabolic.Analysis.Internal.lp_norm_rpow_integral p G] at habs
  exact hforce.trans habs



private def c10dAbsorbProperty {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (c B K : ℝ) : Prop :=
  ∀ (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)
    (V : Lp ℝ p.q ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)))
    (G : Lp (PParabolic.HilbertVec n) p.q ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))),
    (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      V (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
        (u.1 t) x) →
    (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      G (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.1 t) x) →
    B * (∫ y, |V y| ∂((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))) ≤
      (c / 2) * (∫ y, ‖G y‖ ^ p.val
        ∂((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))) + K

private theorem c10d_absorb_witness {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (c B : ℝ) (hc : 0 < c) (hB : 0 ≤ B) :
    ∃ K : ℝ, 0 ≤ K ∧ c10dAbsorbProperty d c B K := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let ν := PParabolic.FunctionSpaces.timeMeasure d.T
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure (μ.prod ν) := inferInstance
  have hsel : ∃ R : ℝ, 0 < R ∧ ∀ v : d.V,
      ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖ ≤
        R * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖ := @c10d_fixed_poincare n p d
  rcases hsel with ⟨R, hR, hfixed⟩
  let M : ℝ := (μ.prod ν).real Set.univ ^ (1 / p.conjugate)
  have hM : 0 ≤ M := Real.rpow_nonneg measureReal_nonneg _
  have hB' : 0 ≤ B * R * M := mul_nonneg (mul_nonneg hB hR.le) hM
  obtain ⟨K, hK, hy⟩ := c10d_young_absorb p c (B * R * M) hc hB'
  refine ⟨K, hK, ?_⟩
  intro u V G hV hG
  have hp : ‖V‖ ≤ R * ‖G‖ :=
    @c10d_product_poincare_of_R n p d R hR hfixed u V G hV hG
  have hy' : ∀ a : ℝ, 0 ≤ a →
      (B * R * (μ.prod ν).real Set.univ ^ (1 / p.conjugate)) * a ≤
        (c / 2) * a ^ p.val + K := hy
  exact @c10d_absorb_classes (PParabolic.Space n × ℝ) (PParabolic.HilbertVec n) inferInstance inferInstance
    (μ.prod ν) inferInstance p c B R K hB V G hp hy'

/-- The value forcing is absorbed by the source gradient energy. -/
private theorem cData_C10_value_forcing_absorbed {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (c B : ℝ) (hc : 0 < c) (hB : 0 ≤ B) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)
        (V : Lp ℝ p.q ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)))
        (G : Lp (PParabolic.HilbertVec n) p.q ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))),
        (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
          V (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
            (u.1 t) x) →
        (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
          G (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.1 t) x) →
        B * (∫ y, |V y| ∂((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))) ≤
          (c / 2) * (∫ y, ‖G y‖ ^ p.val
            ∂((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))) + K := by
  change ∃ K : ℝ, 0 ≤ K ∧ c10dAbsorbProperty d c B K
  exact @c10d_absorb_witness n p d c B hc hB


private theorem c10d_background_memLp {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    MemLp d.aExtension p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := inferInstance
  have hQ : IsOpen d.Q := PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_open d
  have hcont : ContinuousOn d.aExtension (closure d.Q) :=
    d.aExtension_smooth.continuousOn.mono d.aNeighborhood_contains_closedCylinder
  have hsmQ : AEStronglyMeasurable d.aExtension (volume.restrict d.Q) :=
    (hcont.mono subset_closure).aestronglyMeasurable hQ.measurableSet
  have hsm : AEStronglyMeasurable d.aExtension (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
    simpa [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure, PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d] using hsmQ
  obtain ⟨C, hC, hbound⟩ := PParabolic.Existence.Internal.Resolutivity.Obstacle.continuous_norm_bound_of_cData_closure d
    (fun y => ‖d.aExtension y‖) hcont.norm
  refine MemLp.of_bound hsm C ?_
  have hself : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, y ∈ d.Q := by
    change ∀ᵐ y ∂((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)), y ∈ d.Q
    rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
    exact self_mem_ae_restrict hQ.measurableSet
  filter_upwards [hself] with y hy
  have hle := hbound y (subset_closure hy)
  simpa only [Real.norm_eq_abs, abs_norm] using hle

private theorem c10d_penalty_memLp {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (V : Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) :
    MemLp (fun y => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y (V y - d.psiExtension y))
      ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  have h := PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyRaw_memLp_top p epsilon he (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d)
    d.psiExtension (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient_memLp d)
    d.psiExtension_smooth.continuous.aestronglyMeasurable V
  have heq : PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyRaw p epsilon (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d) d.psiExtension V =
      fun y => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y (V y - d.psiExtension y) := by
    funext y
    rw [PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyRaw, PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta_eq_source]
    rfl
  rw [heq] at h
  exact h

/-- Source flux, capped reaction, and their energy pairings are integrable on Q. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C10_product_integrability {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon)
    (V : Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (G : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) :
    MemLp (fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G y)) p.dual.q
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
    MemLp (fun y => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y (V y - d.psiExtension y)) ∞
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
    Integrable (fun y =>
      inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G y)) (G y) +
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y (V y - d.psiExtension y) * V y)
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
    Integrable (fun y => d.q y * V y) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
    Integrable (fun y => ‖G y‖ ^ p.val) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
    Integrable (fun y => |V y|) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  let μ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure μ := inferInstance
  let _ : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  have hd : 2 < p.val → d.delta = 0 := by
    intro hp
    have hrange := d.delta_range
    rw [if_neg (not_le_of_gt hp)] at hrange
    exact hrange
  have hflux : MemLp (fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G y))
      p.dual.q μ :=
    (PParabolic.Existence.Internal.shiftedFlux_integrability d.dimension_pos p d.delta hd d.aExtension G
      (Wiener.Resolutivity.Obstacle.c10d_background_memLp d) (Lp.memLp G) 0 1).1
  have hpen : MemLp (fun y => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y (V y - d.psiExtension y))
      ∞ μ := Wiener.Resolutivity.Obstacle.c10d_penalty_memLp d epsilon he V
  have hpair : Integrable (fun y =>
      inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G y)) (G y)) μ :=
    PParabolic.Analysis.Internal.integrable_dual_inner p hflux (Lp.memLp G)
  have hpendual : MemLp (fun y => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y (V y - d.psiExtension y))
      p.dual.q μ := hpen.mono_exponent le_top
  have hpenpair : Integrable (fun y =>
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y (V y - d.psiExtension y) * V y) μ :=
    hpendual.integrable_mul (Lp.memLp V)
  have hqtop : MemLp (d.q : PParabolic.Space n × ℝ → ℝ) ∞ μ := by
    change MemLp (d.q : PParabolic.Space n × ℝ → ℝ) ∞
      ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))
    rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
    exact Lp.memLp d.q
  have hqdual : MemLp (d.q : PParabolic.Space n × ℝ → ℝ) p.dual.q μ :=
    hqtop.mono_exponent le_top
  have hqpair : Integrable (fun y => d.q y * V y) μ :=
    hqdual.integrable_mul (Lp.memLp V)
  have hgrad : Integrable (fun y => ‖G y‖ ^ p.val) μ := by
    simpa only [PParabolic.Exponent.q_toReal] using (Lp.memLp G).integrable_norm_rpow
      (PParabolic.Exponent.q_ne_zero p) p.q_lt_top.ne
  have hvalue : Integrable (fun y => |V y|) μ := by
    have hi : Integrable (V : PParabolic.Space n × ℝ → ℝ) μ := (Lp.memLp V).integrable p.q_one_lt.le
    simpa only [Real.norm_eq_abs] using hi.norm
  exact ⟨hflux, hpen, hpair.add hpenpair, hqpair, hgrad, hvalue⟩

private theorem c10d_integrate_coercivity {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (c K H : ℝ)
    (hbound : ∀ᵐ y ∂(PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d), ∀ (z : PParabolic.HilbertVec n) (s a : ℝ),
      c * ‖z‖ ^ p.val - K - H * |a| ≤
        inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y z) z +
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y s * a)
    (V : Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (G : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) :
    c * (∫ y, ‖G y‖ ^ p.val ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) -
      K * (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).real Set.univ -
      H * (∫ y, |V y| ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≤
    ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G y)) (G y) +
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y (V y - d.psiExtension y) * V y
      ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
  let μ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure μ := inferInstance
  have hi := @PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C10_product_integrability n p d epsilon he V G
  have henergy : Integrable (fun y =>
      inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G y)) (G y) +
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y (V y - d.psiExtension y) * V y) μ := hi.2.2.1
  have hgrad : Integrable (fun y => ‖G y‖ ^ p.val) μ := hi.2.2.2.2.1
  have hvalue : Integrable (fun y => |V y|) μ := hi.2.2.2.2.2
  have hleft : Integrable (fun y => c * ‖G y‖ ^ p.val - K - H * |V y|) μ :=
    ((hgrad.const_mul c).sub (integrable_const K)).sub (hvalue.const_mul H)
  have hle : ∀ᵐ y ∂μ, c * ‖G y‖ ^ p.val - K - H * |V y| ≤
      inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G y)) (G y) +
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y (V y - d.psiExtension y) * V y := by
    filter_upwards [hbound] with y hy
    exact hy (G y) (V y - d.psiExtension y) (V y)
  have hmono := integral_mono_ae hleft henergy hle
  have heq : (∫ y, c * ‖G y‖ ^ p.val - K - H * |V y| ∂μ) =
      c * (∫ y, ‖G y‖ ^ p.val ∂μ) - K * μ.real Set.univ -
        H * (∫ y, |V y| ∂μ) := by
    have hsub1 : (∫ y, c * ‖G y‖ ^ p.val - K - H * |V y| ∂μ) =
        (∫ y, c * ‖G y‖ ^ p.val - K ∂μ) - ∫ y, H * |V y| ∂μ := by
      simpa only [Pi.sub_apply] using
        integral_sub ((hgrad.const_mul c).sub (integrable_const K)) (hvalue.const_mul H)
    have hsub2 : (∫ y, c * ‖G y‖ ^ p.val - K ∂μ) =
        (∫ y, c * ‖G y‖ ^ p.val ∂μ) - ∫ _y, K ∂μ := by
      simpa only [Pi.sub_apply] using integral_sub (hgrad.const_mul c) (integrable_const K)
    rw [hsub1, hsub2, integral_const_mul, integral_const_mul, integral_const, smul_eq_mul]
    ring
  rw [heq] at hmono
  exact hmono

/-- The pointwise coercivity of the shifted flux integrates on `Q` with
constants fixed before epsilon. -/
private theorem cData_C10_integrated_coercivity {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    ∃ c K H : ℝ, 0 < c ∧ 0 ≤ K ∧ 0 ≤ H ∧
      ∀ (epsilon : ℝ), 0 < epsilon →
        ∀ (V : Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
          (G : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)),
          c * (∫ y, ‖G y‖ ^ p.val ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) -
            K * (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).real Set.univ -
            H * (∫ y, |V y| ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≤
          ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G y)) (G y) +
            PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y (V y - d.psiExtension y) * V y
            ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
  obtain ⟨c, hc, hpoint⟩ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEuler_uniform_pointwise_lower p
  obtain ⟨K, H, hK, hH, hpoint⟩ := hpoint d
  refine ⟨c, K, H, hc, hK, hH, ?_⟩
  intro epsilon he V G
  have hb : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, ∀ (z : PParabolic.HilbertVec n) (s a : ℝ),
      c * ‖z‖ ^ p.val - K - H * |a| ≤
        inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y z) z +
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y s * a := by
    change ∀ᵐ y ∂((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)), _
    rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
    exact hpoint epsilon he
  exact @c10d_integrate_coercivity n p d epsilon he c K H hb V G


/-- A bounded source pairs with the source-cylinder value in L1. -/
private theorem cData_C10_source_forcing_bound {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (V : Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) :
    (∫ y, d.q y * V y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≤
      ‖d.q‖ * (∫ y, |V y| ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  let μ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure μ := inferInstance
  let _ : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  have hqtop : MemLp (d.q : PParabolic.Space n × ℝ → ℝ) ∞ μ := by
    change MemLp (d.q : PParabolic.Space n × ℝ → ℝ) ∞
      ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))
    rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
    exact Lp.memLp d.q
  have hqdual : MemLp (d.q : PParabolic.Space n × ℝ → ℝ) p.dual.q μ :=
    hqtop.mono_exponent le_top
  have hqi : Integrable (fun y => d.q y * V y) μ :=
    hqdual.integrable_mul (Lp.memLp V)
  have hvi : Integrable (fun y => |V y|) μ := by
    have hi : Integrable (V : PParabolic.Space n × ℝ → ℝ) μ := (Lp.memLp V).integrable p.q_one_lt.le
    simpa only [Real.norm_eq_abs] using hi.norm
  have hbound : ∀ᵐ y ∂μ, ‖d.q y‖ ≤ ‖d.q‖ := by
    change ∀ᵐ y ∂((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)), _
    rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
    exact PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_q_ae_bound d
  have hle : ∀ᵐ y ∂μ, d.q y * V y ≤ ‖d.q‖ * |V y| := by
    filter_upwards [hbound] with y hy
    calc
      d.q y * V y ≤ |d.q y * V y| := le_abs_self _
      _ = |d.q y| * |V y| := abs_mul _ _
      _ ≤ ‖d.q‖ * |V y| :=
        mul_le_mul_of_nonneg_right (by simpa only [Real.norm_eq_abs] using hy) (abs_nonneg _)
  have h := integral_mono_ae hqi (hvi.const_mul ‖d.q‖) hle
  rw [integral_const_mul] at h
  exact h


private def c10fcProperty {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (c C : ℝ) : Prop :=
  ∀ (epsilon : ℝ), 0 < epsilon →
    ∀ (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)
      (V : Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
      (G : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)),
      (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
        V (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          (u.1 t) x) →
      (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
        G (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.1 t) x) →
      (c / 2) * (∫ y, ‖G y‖ ^ p.val ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≤
        (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G y)) (G y) +
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y (V y - d.psiExtension y) * V y
          ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) -
        (∫ y, d.q y * V y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) + C

private theorem c10fc_witness {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ c10fcProperty d c C := by
  let μ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure μ := inferInstance
  obtain ⟨c, K, H, hc, hK, hH, hcoerc⟩ := cData_C10_integrated_coercivity d
  let B : ℝ := ‖d.q‖ + H
  have hB : 0 ≤ B := add_nonneg (norm_nonneg _) hH
  have habsExists := cData_C10_value_forcing_absorbed d c B hc hB
  rcases habsExists with ⟨A, hA, habs⟩
  let C : ℝ := K * μ.real Set.univ + A
  have hC : 0 ≤ C := add_nonneg (mul_nonneg hK measureReal_nonneg) hA
  refine ⟨c, C, hc, hC, ?_⟩
  intro epsilon he u V G hV hG
  have hco : c * (∫ y, ‖G y‖ ^ p.val ∂μ) - K * μ.real Set.univ -
      H * (∫ y, |V y| ∂μ) ≤
      ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G y)) (G y) +
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y (V y - d.psiExtension y) * V y ∂μ :=
    hcoerc epsilon he V G
  have hq : (∫ y, d.q y * V y ∂μ) ≤ ‖d.q‖ * (∫ y, |V y| ∂μ) :=
    cData_C10_source_forcing_bound d V
  have ha : B * (∫ y, |V y| ∂μ) ≤
      (c / 2) * (∫ y, ‖G y‖ ^ p.val ∂μ) + A := habs u V G hV hG
  dsimp only [B] at ha
  dsimp only [C]
  nlinarith only [hco, hq, ha]

/-- The energy minus the source pairing controls the gradient. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C10_forced_coercivity {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ (epsilon : ℝ), 0 < epsilon →
        ∀ (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)
          (V : Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
          (G : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)),
          (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
            V (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
              (u.1 t) x) →
          (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
            G (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.1 t) x) →
          (c / 2) * (∫ y, ‖G y‖ ^ p.val ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≤
            (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G y)) (G y) +
              PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y (V y - d.psiExtension y) * V y
              ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) -
            (∫ y, d.q y * V y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) + C := by
  change ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ Wiener.Resolutivity.Obstacle.c10fcProperty d c C
  exact @Wiener.Resolutivity.Obstacle.c10fc_witness n p d

end Wiener.Resolutivity.Obstacle
end
