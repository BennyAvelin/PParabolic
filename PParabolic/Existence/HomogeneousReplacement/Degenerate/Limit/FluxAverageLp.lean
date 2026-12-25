/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.TimeDependent.StrongTimeAveraging
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.CellAverages
public import PParabolic.Analysis.LpSections
public import PParabolic.Analysis.UniformBoundInterpolation
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
namespace Wiener
end Wiener
namespace Wiener.Replacement
end Wiener.Replacement
namespace Wiener.Replacement.FluxAverage
end Wiener.Replacement.FluxAverage


/-! Contraction and strong Lp approximation for the literal uniform time means.
The spatial variable is first throughout. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.Replacement.FluxAverage
open Evolution Evolution.StrongTimeAveraging

variable {α E : Type*} [MeasurableSpace α]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {μ : Measure α} [IsFiniteMeasure μ] {b T : ℝ}

omit [NormedSpace ℝ E] [CompleteSpace E] [IsFiniteMeasure μ] in
private theorem integrable_power (p : PParabolic.Exponent) {f : α → E} (hf : MemLp f p.q μ) :
    Integrable (fun x => ‖f x‖ ^ p.val) μ := by
  simpa only [p.q_toReal] using hf.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr p.pos) ENNReal.ofReal_ne_top

/-- Pointwise Jensen, on almost every original spatial section. -/
private theorem power_average_le (p : PParabolic.Exponent) (hbt : b < T) {N : ℕ} (hN : 0 < N)
    {f : α × PParabolic.FunctionSpaces.Evolution.Time b T → E} (hf : MemLp f p.q (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))) :
    ∀ᵐ z ∂μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
      ‖PParabolic.FunctionSpaces.Internal.Evolution.StrongTimeAveraging.uniformTimeAverageProduct hbt hN f z‖ ^ p.val ≤
        PParabolic.FunctionSpaces.Internal.Evolution.StrongTimeAveraging.uniformTimeAverageProduct hbt hN (fun w => ‖f w‖ ^ p.val) z := by
  have hs : ∀ᵐ x ∂μ, MemLp (fun t => f (x, t)) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    by
      have he := integrable_power p hf
      filter_upwards [hf.aestronglyMeasurable.prodMk_left, he.prod_right_ae] with x hx he
      exact (integrable_norm_rpow_iff hx (ENNReal.ofReal_ne_zero_iff.mpr p.pos)
        ENNReal.ofReal_ne_top).mp (by simpa only [ENNReal.toReal_ofReal p.pos.le] using he)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hs] with z hz
  exact PParabolic.Existence.Internal.Replacement.norm_uniformTimeAverage_rpow_le hbt hN p hz (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hN z.2)

/-- Actual product membership and norm-power contraction, with coefficient one. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.FluxAverage.memLp_average (p : PParabolic.Exponent) (hbt : b < T) {N : ℕ} (hN : 0 < N)
    {f : α × PParabolic.FunctionSpaces.Evolution.Time b T → E} (hf : MemLp f p.q (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))) :
    MemLp (PParabolic.FunctionSpaces.Internal.Evolution.StrongTimeAveraging.uniformTimeAverageProduct hbt hN f) p.q (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) := by
  have hi := hf.integrable (show 1 ≤ p.q from Fact.out)
  have hm := PParabolic.FunctionSpaces.Internal.Evolution.StrongTimeAveraging.aestronglyMeasurable_averageProduct μ hbt hN hi
  have he := Wiener.Replacement.FluxAverage.integrable_power p hf
  have ha := PParabolic.FunctionSpaces.Internal.Evolution.StrongTimeAveraging.integrable_averageProduct μ hbt hN he
  apply (integrable_norm_rpow_iff hm (ENNReal.ofReal_ne_zero_iff.mpr p.pos) ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal p.pos.le]
  apply ha.mono' ((Real.continuous_rpow_const p.pos.le).comp_aestronglyMeasurable hm.norm)
  filter_upwards [Wiener.Replacement.FluxAverage.power_average_le p hbt hN hf] with z hz
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] using hz

private theorem integral_power_average_le (p : PParabolic.Exponent) (hbt : b < T) {N : ℕ} (hN : 0 < N)
    {f : α × PParabolic.FunctionSpaces.Evolution.Time b T → E} (hf : MemLp f p.q (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))) :
    (∫ z, ‖PParabolic.FunctionSpaces.Internal.Evolution.StrongTimeAveraging.uniformTimeAverageProduct hbt hN f z‖ ^ p.val ∂μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) ≤
      ∫ z, ‖f z‖ ^ p.val ∂μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  have he := integrable_power p hf
  calc
    _ ≤ ∫ z, PParabolic.FunctionSpaces.Internal.Evolution.StrongTimeAveraging.uniformTimeAverageProduct hbt hN (fun w => ‖f w‖ ^ p.val) z
        ∂μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
      integral_mono_ae (integrable_power p (PParabolic.Existence.Internal.Replacement.FluxAverage.memLp_average p hbt hN hf))
        (PParabolic.FunctionSpaces.Internal.Evolution.StrongTimeAveraging.integrable_averageProduct μ hbt hN he) (power_average_le p hbt hN hf)
    _ ≤ ∫ z, ‖‖f z‖ ^ p.val‖ ∂μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
      have hn := norm_integral_le_integral_norm
        (μ := μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
        (PParabolic.FunctionSpaces.Internal.Evolution.StrongTimeAveraging.uniformTimeAverageProduct hbt hN (fun w => ‖f w‖ ^ p.val))
      rw [Real.norm_eq_abs] at hn
      exact (le_abs_self _).trans (hn.trans (PParabolic.FunctionSpaces.Internal.Evolution.StrongTimeAveraging.integral_norm_averageProduct_le μ hbt hN he))
    _ = _ := integral_congr_ae (ae_of_all _ fun z =>
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _))

/-- The Lp class of the literal pointwise time means. -/
def _root_.PParabolic.Existence.Internal.Replacement.FluxAverage.averageLp (p : PParabolic.Exponent) (hbt : b < T) {N : ℕ} (hN : 0 < N)
    (f : Lp E p.q (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))) : Lp E p.q (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :=
  (PParabolic.Existence.Internal.Replacement.FluxAverage.memLp_average p hbt hN (Lp.memLp f)).toLp (PParabolic.FunctionSpaces.Internal.Evolution.StrongTimeAveraging.uniformTimeAverageProduct hbt hN f)

theorem _root_.PParabolic.Existence.Internal.Replacement.FluxAverage.coeFn_averageLp (p : PParabolic.Exponent) (hbt : b < T) {N : ℕ} (hN : 0 < N)
    (f : Lp E p.q (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))) :
    PParabolic.Existence.Internal.Replacement.FluxAverage.averageLp p hbt hN f =ᵐ[μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)] PParabolic.FunctionSpaces.Internal.Evolution.StrongTimeAveraging.uniformTimeAverageProduct hbt hN f :=
  MemLp.coeFn_toLp _

private theorem norm_averageLp_le (p : PParabolic.Exponent) (hbt : b < T) {N : ℕ} (hN : 0 < N)
    (f : Lp E p.q (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))) : ‖PParabolic.Existence.Internal.Replacement.FluxAverage.averageLp p hbt hN f‖ ≤ ‖f‖ := by
  apply (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) p.pos).mp
  rw [PParabolic.Analysis.Internal.lp_norm_rpow_integral p, PParabolic.Analysis.Internal.lp_norm_rpow_integral p]
  calc
    _ = ∫ z, ‖PParabolic.FunctionSpaces.Internal.Evolution.StrongTimeAveraging.uniformTimeAverageProduct hbt hN f z‖ ^ p.val ∂μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
      integral_congr_ae ((PParabolic.Existence.Internal.Replacement.FluxAverage.coeFn_averageLp p hbt hN f).fun_comp fun v => ‖v‖ ^ p.val)
    _ ≤ _ := integral_power_average_le p hbt hN (Lp.memLp f)

omit [CompleteSpace E] [IsFiniteMeasure μ] in
/-- Averaging respects equality on the actual product measure. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.FluxAverage.average_congr (hbt : b < T) {N : ℕ} (hN : 0 < N)
    {f g : α × PParabolic.FunctionSpaces.Evolution.Time b T → E} (hfg : f =ᵐ[μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)] g) :
    PParabolic.FunctionSpaces.Internal.Evolution.StrongTimeAveraging.uniformTimeAverageProduct hbt hN f =ᵐ[μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)]
      PParabolic.FunctionSpaces.Internal.Evolution.StrongTimeAveraging.uniformTimeAverageProduct hbt hN g := by
  have hs := Measure.ae_ae_of_ae_prod hfg
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hs] with z hz
  change _ • (∫ t, f (z.1, t) ∂_) = _ • (∫ t, g (z.1, t) ∂_)
  congr 1
  exact integral_congr_ae (ae_restrict_of_ae hz)

omit [CompleteSpace E] in
private theorem average_sub_ae (hbt : b < T) {N : ℕ} (hN : 0 < N)
    {f g : α × PParabolic.FunctionSpaces.Evolution.Time b T → E} (hf : Integrable f (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
    (hg : Integrable g (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))) :
    PParabolic.FunctionSpaces.Internal.Evolution.StrongTimeAveraging.uniformTimeAverageProduct hbt hN (f - g) =ᵐ[μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)]
      PParabolic.FunctionSpaces.Internal.Evolution.StrongTimeAveraging.uniformTimeAverageProduct hbt hN f - PParabolic.FunctionSpaces.Internal.Evolution.StrongTimeAveraging.uniformTimeAverageProduct hbt hN g := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hf.prod_right_ae,
    Measure.quasiMeasurePreserving_fst.ae hg.prod_right_ae] with z hfz hgz
  exact congrFun (PParabolic.FunctionSpaces.Internal.Evolution.StrongTimeAveraging.average_sub hbt hN hfz hgz) z.2

private theorem averageLp_sub (p : PParabolic.Exponent) (hbt : b < T) {N : ℕ} (hN : 0 < N)
    (f g : Lp E p.q (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))) :
    PParabolic.Existence.Internal.Replacement.FluxAverage.averageLp p hbt hN (f - g) = PParabolic.Existence.Internal.Replacement.FluxAverage.averageLp p hbt hN f - PParabolic.Existence.Internal.Replacement.FluxAverage.averageLp p hbt hN g := by
  apply Lp.ext
  exact (PParabolic.Existence.Internal.Replacement.FluxAverage.coeFn_averageLp p hbt hN (f - g)).trans <|
    (PParabolic.Existence.Internal.Replacement.FluxAverage.average_congr hbt hN (Lp.coeFn_sub f g)).trans <|
    (average_sub_ae hbt hN ((Lp.memLp f).integrable Fact.out)
      ((Lp.memLp g).integrable Fact.out)).trans <|
    ((PParabolic.Existence.Internal.Replacement.FluxAverage.coeFn_averageLp p hbt hN f).sub (PParabolic.Existence.Internal.Replacement.FluxAverage.coeFn_averageLp p hbt hN g)).symm.trans
      (Lp.coeFn_sub _ _).symm

theorem _root_.PParabolic.Existence.Internal.Replacement.FluxAverage.averageLp_toLp (p : PParabolic.Exponent) (hbt : b < T) {N : ℕ} (hN : 0 < N)
    {f : α × PParabolic.FunctionSpaces.Evolution.Time b T → E} (hf : MemLp f p.q (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))) :
    PParabolic.Existence.Internal.Replacement.FluxAverage.averageLp p hbt hN (hf.toLp f) =
      (PParabolic.Existence.Internal.Replacement.FluxAverage.memLp_average p hbt hN hf).toLp (PParabolic.FunctionSpaces.Internal.Evolution.StrongTimeAveraging.uniformTimeAverageProduct hbt hN f) := by
  apply Lp.ext
  exact (PParabolic.Existence.Internal.Replacement.FluxAverage.coeFn_averageLp p hbt hN _).trans
    ((PParabolic.Existence.Internal.Replacement.FluxAverage.average_congr hbt hN hf.coeFn_toLp).trans (MemLp.coeFn_toLp _).symm)

/-- Bounded original tests converge strongly by the already proved L1 theorem
and the elementary uniform-bound interpolation estimate. -/
private theorem tendsto_averageLp_bounded (p : PParabolic.Exponent) (hbt : b < T)
    {f : α × PParabolic.FunctionSpaces.Evolution.Time b T → E} (hf : MemLp f p.q (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
    {K : ℝ} (hK : ∀ z, ‖f z‖ ≤ K) :
    Tendsto (fun j => PParabolic.Existence.Internal.Replacement.FluxAverage.averageLp p hbt (Nat.succ_pos j) (hf.toLp f)) atTop
      (𝓝 (hf.toLp f)) := by
  have hi := hf.integrable (show 1 ≤ p.q from Fact.out)
  have herr (j : ℕ) := (PParabolic.FunctionSpaces.Internal.Evolution.StrongTimeAveraging.integrable_averageProduct μ hbt (Nat.succ_pos j) hi).sub hi
  have hb (j : ℕ) : ∀ᵐ z ∂μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
      ‖PParabolic.FunctionSpaces.Internal.Evolution.StrongTimeAveraging.uniformTimeAverageProduct hbt (Nat.succ_pos j) f z - f z‖ ≤ 2 * K := by
    exact ae_of_all _ fun z => (norm_sub_le _ _).trans <|
      (add_le_add (PParabolic.FunctionSpaces.Internal.Evolution.norm_uniformTimeAverageProfile_le hbt (Nat.succ_pos j)
        (fun t => hK (z.1, t)) z.2) (hK z)) |>.trans_eq (two_mul K).symm
  have he := PParabolic.Analysis.Internal.tendsto_eLpNorm_zero_of_uniform_bound p.one_lt.le herr hb
    (PParabolic.FunctionSpaces.Internal.Evolution.StrongTimeAveraging.tendsto_integral_norm_averageProduct_sub μ hbt hi)
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm]
  convert he using 1
  funext j
  apply eLpNorm_congr_ae
  exact ((PParabolic.Existence.Internal.Replacement.FluxAverage.coeFn_averageLp p hbt (Nat.succ_pos j) _).trans
    (PParabolic.Existence.Internal.Replacement.FluxAverage.average_congr hbt (Nat.succ_pos j) hf.coeFn_toLp)).sub EventuallyEq.rfl

/-- Strong Lp convergence for every original test, with no averaging-convergence
premise. Density of simple functions and the exact contraction are used here. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.FluxAverage.tendsto_averageLp (p : PParabolic.Exponent) (hbt : b < T)
    (f : Lp E p.q (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))) :
    Tendsto (fun j => PParabolic.Existence.Internal.Replacement.FluxAverage.averageLp p hbt (Nat.succ_pos j) f) atTop (𝓝 f) := by
  have heq : Equicontinuous (fun j : ℕ => PParabolic.Existence.Internal.Replacement.FluxAverage.averageLp (E := E) (μ := μ) p hbt (Nat.succ_pos j)) := by
    apply Metric.equicontinuous_of_continuity_modulus id tendsto_id
    intro x y j
    rw [dist_eq_norm, dist_eq_norm, ← Wiener.Replacement.FluxAverage.averageLp_sub p hbt (Nat.succ_pos j)]
    exact Wiener.Replacement.FluxAverage.norm_averageLp_le p hbt (Nat.succ_pos j) (x - y)
  refine (Lp.simpleFunc.denseRange (p := p.q) (E := E) (μ := μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    ENNReal.ofReal_ne_top).induction_on f
      (heq.isClosed_setOfPred_tendsto (continuous_id : Continuous (id :
        Lp E p.q (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) → Lp E p.q (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))))) ?_
  intro s
  let g := Lp.simpleFunc.toSimpleFunc s
  have hg : MemLp g p.q (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :=
    (Lp.memLp (s : Lp E p.q (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))).ae_eq
      (Lp.simpleFunc.toSimpleFunc_eq_toFun s).symm
  obtain ⟨K, hK⟩ := g.exists_forall_norm_le
  have hs : hg.toLp g = (s : Lp E p.q (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))) :=
    Lp.ext (hg.coeFn_toLp.trans (Lp.simpleFunc.toSimpleFunc_eq_toFun s))
  simpa only [hs] using Wiener.Replacement.FluxAverage.tendsto_averageLp_bounded p hbt hg hK

/-- Any sequence of genuine uniform partitions whose numbers of cells diverge. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.FluxAverage.tendsto_averageLp_cells (p : PParabolic.Exponent) (hbt : b < T)
    (N : ℕ → ℕ) (hN : ∀ j, 0 < N j) (hNt : Tendsto N atTop atTop)
    (f : Lp E p.q (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))) :
    Tendsto (fun j => PParabolic.Existence.Internal.Replacement.FluxAverage.averageLp p hbt (hN j) f) atTop (𝓝 f) := by
  have ht := (PParabolic.Existence.Internal.Replacement.FluxAverage.tendsto_averageLp p hbt f).comp ((tendsto_sub_atTop_nat 1).comp hNt)
  convert ht using 1
  funext j
  congr 1
  dsimp only [Function.comp_apply]
  have hj := hN j
  omega

/-- On a nonempty time interval, vanishing actual mesh forces the number of
uniform cells to diverge. No partition-cofinality premise is needed downstream. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.FluxAverage.tendsto_cells_of_mesh (hbt : b < T) (N : ℕ → ℕ) (hN : ∀ j, 0 < N j)
    (hmesh : Tendsto (fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (N j)) atTop (𝓝 0)) :
    Tendsto N atTop atTop := by
  apply tendsto_atTop.2
  intro m
  have hm : 0 < (T - b) / ((m : ℝ) + 1) := div_pos (sub_pos.mpr hbt) (by positivity)
  filter_upwards [hmesh.eventually (gt_mem_nhds hm)] with j hj
  have hjN : 0 < (N j : ℝ) := Nat.cast_pos.mpr (hN j)
  have hlt : (m : ℝ) + 1 < (N j : ℝ) :=
    (div_lt_div_iff_of_pos_left (sub_pos.mpr hbt) hjN (by positivity)).mp hj
  exact_mod_cast (le_of_lt (lt_trans (lt_add_one (m : ℝ)) hlt))

/-- Strong Lp convergence stated directly for the original representative and
its literal cell means, on arbitrary vanishing uniform meshes. -/
private theorem tendsto_eLpNorm_averageProduct_sub (p : PParabolic.Exponent) (hbt : b < T)
    (N : ℕ → ℕ) (hN : ∀ j, 0 < N j)
    (hmesh : Tendsto (fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (N j)) atTop (𝓝 0))
    {f : α × PParabolic.FunctionSpaces.Evolution.Time b T → E} (hf : MemLp f p.q (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))) :
    Tendsto (fun j => eLpNorm (PParabolic.FunctionSpaces.Internal.Evolution.StrongTimeAveraging.uniformTimeAverageProduct hbt (hN j) f - f)
      p.q (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))) atTop (𝓝 0) := by
  have ht := PParabolic.Existence.Internal.Replacement.FluxAverage.tendsto_averageLp_cells p hbt N hN
    (PParabolic.Existence.Internal.Replacement.FluxAverage.tendsto_cells_of_mesh hbt N hN hmesh) (hf.toLp f)
  simp_rw [PParabolic.Existence.Internal.Replacement.FluxAverage.averageLp_toLp p hbt _ hf] at ht
  exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ _ f hf).mp ht

end Wiener.Replacement.FluxAverage
