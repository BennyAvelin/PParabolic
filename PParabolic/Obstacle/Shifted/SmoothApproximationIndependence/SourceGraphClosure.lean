/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.SmoothApproximationIndependence.PhysicalRegularizedClaims
import PParabolic.Obstacle.Shifted.RemovingRegularization.TimeGraphDistance
import PParabolic.Obstacle.Shifted.SmoothApproximationIndependence.TraceGradientSupport
import PParabolic.FunctionSpaces.Sobolev.ZeroTraceGraphGradientBound
import PParabolic.Existence.Rothe.Legacy.EulerCellSteps
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeRepresentations
import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletFiniteProjections
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
open MeasureTheory Filter Wiener
open scoped ENNReal Topology
noncomputable section
namespace Wiener.Resolutivity.Obstacle
attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataRN219bBaseModule

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c26ClosureGraphNormedAddCommGroup {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : NormedAddCommGroup (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c26ClosureGraphNormedSpace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p hD

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c26ClosureGraphComplete {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : CompleteSpace (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_complete p hD

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c26ClosureSourceTimeComplete {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (T : ℝ) :
    CompleteSpace (PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T) := by
  change CompleteSpace
    (Lp (PParabolic.MixedGraph p hD) p.q (PParabolic.FunctionSpaces.timeMeasure T))
  infer_instance

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c26ClosureXAddCommMonoid {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : AddCommMonoid d.X :=
  (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toAddCommMonoid

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c26ClosureXComplete {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : CompleteSpace d.X := by
  change CompleteSpace
    (PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)
  exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c26ClosureSourceTimeComplete p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c26ClosureXModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)

private theorem c26ClosureProductEq {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (G H : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (h : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      G (x,t) = H (x,t)) : G = H := by
  let _ : SFinite (PParabolic.FunctionSpaces.spatialMeasure d.D) := by
    change SFinite (volume.restrict d.D)
    infer_instance
  let _ : SFinite (PParabolic.FunctionSpaces.timeMeasure d.T) := by
    change SFinite (volume.restrict (Set.Ioo (0 : ℝ) d.T))
    infer_instance
  have hm : MeasurableSet {y : PParabolic.Space n × ℝ | G y = H y} :=
    (Lp.stronglyMeasurable G).measurableSet_eq_fun (Lp.stronglyMeasurable H)
  apply Lp.ext
  exact (Measure.ae_prod_iff_ae_ae hm).mpr ((Measure.ae_ae_comm hm).mpr h)


local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c26ClosureTimeFinite {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
  isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne


private def c26ClosurePathRaw {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (W : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T) : ℝ → d.H := fun t =>
    if ht : t ∈ Set.Ioo 0 d.T then W ⟨t, ht.1.le, ht.2.le⟩ else 0

private theorem c26ClosurePathRaw_memLp {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (W : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T) :
    MemLp (c26ClosurePathRaw d W) p.q (PParabolic.FunctionSpaces.timeMeasure d.T) := by
  let _ : MeasurableSpace d.H := borel d.H
  let _ : BorelSpace d.H := ⟨rfl⟩
  let _ : TopologicalSpace.SeparableSpace d.H := PParabolic.FunctionSpaces.Internal.separableSpace_valueLp d.D
  let clamp : ℝ → PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T := fun t =>
    ⟨min d.T (max 0 t), le_min d.T_pos.le (le_max_left 0 t), min_le_left _ _⟩
  have hclamp : Continuous clamp :=
    (continuous_const.min (continuous_const.max continuous_id)).subtype_mk
      (fun t => ⟨le_min d.T_pos.le (le_max_left 0 t), min_le_left _ _⟩)
  let raw := c26ClosurePathRaw d W
  have hrawMeas : Measurable raw := by
    have hm : Measurable (fun t : ℝ => W (clamp t)) :=
      W.continuous.comp hclamp |>.measurable
    have hraw : raw = fun t =>
        if ht : t ∈ Set.Ioo 0 d.T then W (clamp t) else 0 := by
      funext t
      by_cases ht : t ∈ Set.Ioo 0 d.T
      · simp only [raw, c26ClosurePathRaw, dif_pos ht]
        congr 1
        apply Subtype.ext
        simp [clamp, max_eq_right ht.1.le, min_eq_right ht.2.le]
      · simp [raw, c26ClosurePathRaw, ht]
    rw [hraw]
    exact Measurable.ite measurableSet_Ioo hm measurable_const
  have hrawBound : ∀ t, ‖raw t‖ ≤ ‖W‖ := by
    intro t
    by_cases ht : t ∈ Set.Ioo 0 d.T
    · simpa [raw, c26ClosurePathRaw, ht] using W.norm_coe_le_norm ⟨t, ht.1.le, ht.2.le⟩
    · simp [raw, c26ClosurePathRaw, ht]
  let mem : MemLp raw p.q (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    MemLp.of_bound hrawMeas.aestronglyMeasurable ‖W‖
      (Eventually.of_forall hrawBound)
  exact mem

private noncomputable def c26ClosurePathToLp {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (W : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T) :
    Lp d.H p.q (PParabolic.FunctionSpaces.timeMeasure d.T) :=
  (c26ClosurePathRaw_memLp d W).toLp (c26ClosurePathRaw d W)

private theorem c26ClosurePathToLp_bound {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (W V : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T) :
    ‖c26ClosurePathToLp d W - c26ClosurePathToLp d V‖ ≤
      ‖W - V‖ * ‖(memLp_const (1 : ℝ) :
        MemLp (fun _ : ℝ => (1 : ℝ)) p.q (PParabolic.FunctionSpaces.timeMeasure d.T)).toLp (fun _ => 1)‖ := by
  let μ := PParabolic.FunctionSpaces.timeMeasure d.T
  let one : Lp ℝ p.q μ := (memLp_const (1 : ℝ)).toLp (fun _ => 1)
  have hone : ∀ᵐ t ∂μ, one t = 1 := (memLp_const (1 : ℝ)).coeFn_toLp
  have htime : ∀ᵐ t ∂μ, t ∈ Set.Ioo 0 d.T := ae_restrict_mem measurableSet_Ioo
  have hrawW : ∀ᵐ t ∂μ, c26ClosurePathToLp d W t =
      (if ht : t ∈ Set.Ioo 0 d.T then W ⟨t, ht.1.le, ht.2.le⟩ else 0) := by
    exact (c26ClosurePathRaw_memLp d W).coeFn_toLp
  have hrawV : ∀ᵐ t ∂μ, c26ClosurePathToLp d V t =
      (if ht : t ∈ Set.Ioo 0 d.T then V ⟨t, ht.1.le, ht.2.le⟩ else 0) := by
    exact (c26ClosurePathRaw_memLp d V).coeFn_toLp
  let f : Lp d.H p.q μ := c26ClosurePathToLp d W - c26ClosurePathToLp d V
  have hpoint : ∀ᵐ t ∂μ, ‖f t‖ ≤ ‖W - V‖ := by
    filter_upwards [hrawW, hrawV, htime,
      Lp.coeFn_sub (c26ClosurePathToLp d W) (c26ClosurePathToLp d V)] with t hW hV ht hsub
    have hW' : c26ClosurePathToLp d W t = W ⟨t, ht.1.le, ht.2.le⟩ := by
      simpa [ht] using hW
    have hV' : c26ClosurePathToLp d V t = V ⟨t, ht.1.le, ht.2.le⟩ := by
      simpa [ht] using hV
    have hf : f t = (W - V) ⟨t, ht.1.le, ht.2.le⟩ := by
      change (c26ClosurePathToLp d W - c26ClosurePathToLp d V) t = _
      rw [hsub, Pi.sub_apply, hW', hV']
      rfl
    rw [hf]
    exact (W - V).norm_coe_le_norm ⟨t, ht.1.le, ht.2.le⟩
  have hmul : ∀ᵐ t ∂μ, (‖W - V‖ • one) t = ‖W - V‖ := by
    filter_upwards [Lp.coeFn_smul (‖W - V‖) one, hone] with t hs ho
    rw [hs, Pi.smul_apply, ho]
    simp
  have hle : ∀ᵐ t ∂μ, ‖f t‖ ≤ ‖(‖W - V‖ • one) t‖ := by
    filter_upwards [hpoint, hmul] with t hp hmul
    rw [hmul, Real.norm_of_nonneg (norm_nonneg _)]
    exact hp
  have hnorm : ‖f‖ = ‖c26ClosurePathToLp d W - c26ClosurePathToLp d V‖ := rfl
  calc
    ‖c26ClosurePathToLp d W - c26ClosurePathToLp d V‖ = ‖f‖ := hnorm.symm
    _ ≤ ‖‖W - V‖ • one‖ := Lp.norm_le_norm_of_ae_le hle
    _ = ‖W - V‖ * ‖one‖ := by rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _)]


private theorem c26ClosureCompleteFromComponents
    {ι E F H : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedAddCommGroup H]
    (l : Filter ι) [NeBot l] (u : ι → E) (f : ι → F) (g : ι → H)
    (A B : ℝ) (flim : F) (glim : H)
    (hf : Tendsto f l (𝓝 flim)) (hg : Tendsto g l (𝓝 glim))
    (hbound : ∀ i j, ‖u i-u j‖ ≤ A * ‖f i-f j‖ + B * ‖g i-g j‖) :
    ∃ w : E, Tendsto u l (𝓝 w) := by
  have hf₁ : Tendsto (fun ij : ι × ι => f ij.1) (l ×ˢ l) (𝓝 flim) := hf.comp tendsto_fst
  have hf₂ : Tendsto (fun ij : ι × ι => f ij.2) (l ×ˢ l) (𝓝 flim) := hf.comp tendsto_snd
  have hg₁ : Tendsto (fun ij : ι × ι => g ij.1) (l ×ˢ l) (𝓝 glim) := hg.comp tendsto_fst
  have hg₂ : Tendsto (fun ij : ι × ι => g ij.2) (l ×ˢ l) (𝓝 glim) := hg.comp tendsto_snd
  have hf₀ : Tendsto (fun ij : ι × ι => A * ‖f ij.1-f ij.2‖) (l ×ˢ l) (𝓝 0) := by
    simpa only [sub_self, norm_zero, mul_zero] using (hf₁.sub hf₂).norm.const_mul A
  have hg₀ : Tendsto (fun ij : ι × ι => B * ‖g ij.1-g ij.2‖) (l ×ˢ l) (𝓝 0) := by
    simpa only [sub_self, norm_zero, mul_zero] using (hg₁.sub hg₂).norm.const_mul B
  have hzero : Tendsto (fun ij : ι × ι => A * ‖f ij.1-f ij.2‖ + B * ‖g ij.1-g ij.2‖)
      (l ×ˢ l) (𝓝 0) := by simpa only [add_zero] using hf₀.add hg₀
  have hdist : Tendsto (fun ij : ι × ι => dist (u ij.1) (u ij.2)) (l ×ˢ l) (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg) (fun ij => by
      simpa only [dist_eq_norm] using hbound ij.1 ij.2) hzero
  have hc : Cauchy (Filter.map u l) := by
    apply cauchy_map_iff'.mpr
    rw [Metric.uniformity_eq_comap_nhds_zero, tendsto_comap_iff]
    exact hdist
  exact cauchy_map_iff_exists_tendsto.mp hc


private theorem c26ClosurePathToLp_tendsto {ι : Type*} {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (l : Filter ι) (U : ι → PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T)
    (W : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T) (hU : Tendsto U l (𝓝 W)) :
    Tendsto (fun i => c26ClosurePathToLp d (U i)) l (𝓝 (c26ClosurePathToLp d W)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hnorm := tendsto_iff_norm_sub_tendsto_zero.mp hU
  have hzero : Tendsto (fun i => ‖U i-W‖ *
      ‖(memLp_const (1 : ℝ) : MemLp (fun _ : ℝ => (1 : ℝ)) p.q
        (PParabolic.FunctionSpaces.timeMeasure d.T)).toLp (fun _ => 1)‖) l (𝓝 0) := by
    simpa only [zero_mul] using hnorm.mul_const
      ‖(memLp_const (1 : ℝ) : MemLp (fun _ : ℝ => (1 : ℝ)) p.q
        (PParabolic.FunctionSpaces.timeMeasure d.T)).toLp (fun _ => 1)‖
  exact squeeze_zero (fun _ => norm_nonneg _) (fun i => c26ClosurePathToLp_bound d (U i) W) hzero


private theorem c26ClosureMapEq {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (G H : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientMapType d)
    (hG : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientSections d G) (hH : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientSections d H)
    (u : d.X) : G u = H u := by
  apply c26ClosureProductEq d
  filter_upwards [hG.holds u, hH.holds u] with t htG htH
  filter_upwards [htG, htH] with x hxG hxH
  exact hxG.trans hxH.symm

private theorem c26ClosurePathInclusion {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (u : d.X) (U : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T)
    (h : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolPathAgreement d u U) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolTimeInclusion d u = c26ClosurePathToLp d U := by
  apply Lp.ext
  exact h.holds.trans (c26ClosurePathRaw_memLp d U).coeFn_toLp.symm

private theorem c26ClosurePairBound {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (G : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientMapType d) (sec : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientSections d G)
    (A : ℝ) (hA : 0 ≤ A)
    (point : ∀ v : d.V, ‖v‖ ≤ A * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖ +
      ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖)
    (u v : d.X) (U V : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T)
    (hu : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolPathAgreement d u U) (hv : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolPathAgreement d v V) :
    ‖u-v‖ ≤ A * ‖G u-G v‖ +
      ‖(memLp_const (1 : ℝ) : MemLp (fun _ : ℝ => (1 : ℝ)) p.q
        (PParabolic.FunctionSpaces.timeMeasure d.T)).toLp (fun _ => 1)‖ * ‖U-V‖ := by
  have h := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24_joint_graph_distance_bound d G sec A hA point u v
  have hI : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolTimeInclusion d (u-v) =
      c26ClosurePathToLp d U - c26ClosurePathToLp d V :=
    ((PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T).map_sub u v).trans
      (congrArg₂ (fun x y : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolTimeValueType d => x-y)
        (c26ClosurePathInclusion d u U hu) (c26ClosurePathInclusion d v V hv))
  have hnorm : ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolTimeInclusion d (u-v)‖ ≤
      ‖(memLp_const (1 : ℝ) : MemLp (fun _ : ℝ => (1 : ℝ)) p.q
        (PParabolic.FunctionSpaces.timeMeasure d.T)).toLp (fun _ => 1)‖ * ‖U-V‖ :=
    (le_of_eq (congrArg norm hI)).trans
      ((c26ClosurePathToLp_bound d U V).trans_eq (mul_comm _ _))
  exact h.trans (add_le_add le_rfl hnorm)

/-- Closedness of the literal source Bochner graph identifies the zero trace,
coherent joint gradient and continuous H path of any actual smooth-family limit. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c26_smooth_sequence_source_graph_closure {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (s : ℕ → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimit d)
    (sections : ∀ k, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientSections d (s k).G)
    (paths : ∀ k, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolPathAgreement d (s k).u (s k).U)
    (U : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T)
    (Glim : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hU : Tendsto (fun k => (s k).U) atTop (𝓝 U))
    (hG : Tendsto (fun k => (s k).G (s k).u) atTop (𝓝 Glim)) :
    ∃ (u : d.X) (G : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientMapType d),
      Tendsto (fun k => (s k).u) atTop (𝓝 u) ∧
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientSections d G ∧ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolPathAgreement d u U ∧
      G u = Glim ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
        G u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.1 t) x) := by
  let G : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientMapType d := (s 0).G
  have sec : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientSections d G := sections 0
  have hident : ∀ k, G (s k).u = (s k).G (s k).u :=
    fun k => Wiener.Resolutivity.Obstacle.c26ClosureMapEq d G (s k).G sec (sections k) (s k).u
  let chosen := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEuler_graph_gradient_bound d
  let A : ℝ := Classical.choose chosen
  have hA : 0 < A := (Classical.choose_spec chosen).1
  have hpoint : ∀ v : d.V, ‖v‖ ≤ A * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖ +
      ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖ :=
    (Classical.choose_spec chosen).2
  have hbound : ∀ k l, ‖(s k).u - (s l).u‖ ≤
      A * ‖(s k).G (s k).u - (s l).G (s l).u‖ +
      ‖(memLp_const (1 : ℝ) : MemLp (fun _ : ℝ => (1 : ℝ)) p.q
        (PParabolic.FunctionSpaces.timeMeasure d.T)).toLp (fun _ => 1)‖ * ‖(s k).U - (s l).U‖ := by
    intro k l
    have hb := Wiener.Resolutivity.Obstacle.c26ClosurePairBound d G sec A hA.le hpoint
      (s k).u (s l).u (s k).U (s l).U (paths k) (paths l)
    have hid : G (s k).u - G (s l).u =
        (s k).G (s k).u - (s l).G (s l).u :=
      congrArg₂ (fun x y : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) => x-y)
        (hident k) (hident l)
    exact hb.trans_eq (congrArg
      (fun g : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) => A * ‖g‖ +
        ‖(memLp_const (1 : ℝ) : MemLp (fun _ : ℝ => (1 : ℝ)) p.q
          (PParabolic.FunctionSpaces.timeMeasure d.T)).toLp (fun _ => 1)‖ * ‖(s k).U - (s l).U‖) hid)
  let result := Wiener.Resolutivity.Obstacle.c26ClosureCompleteFromComponents atTop (fun k => (s k).u)
    (fun k => (s k).G (s k).u) (fun k => (s k).U) A
    ‖(memLp_const (1 : ℝ) : MemLp (fun _ : ℝ => (1 : ℝ)) p.q
      (PParabolic.FunctionSpaces.timeMeasure d.T)).toLp (fun _ => 1)‖ Glim U hG hU hbound
  let u : d.X := Classical.choose result
  have hu : Tendsto (fun k => (s k).u) atTop (𝓝 u) := Classical.choose_spec result
  have hGI : Tendsto (fun k => G (s k).u) atTop (𝓝 Glim) :=
    hG.congr (fun k => (hident k).symm)
  have hGeq : G u = Glim := tendsto_nhds_unique (G.continuous.tendsto u |>.comp hu) hGI
  have hi : Tendsto (fun k => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolTimeInclusion d (s k).u) atTop
      (𝓝 (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolTimeInclusion d u)) :=
    ((PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T).continuous.tendsto u).comp hu
  have hp := Wiener.Resolutivity.Obstacle.c26ClosurePathToLp_tendsto d atTop (fun k => (s k).U) U hU
  have hp' : Tendsto (fun k => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolTimeInclusion d (s k).u) atTop
      (𝓝 (Wiener.Resolutivity.Obstacle.c26ClosurePathToLp d U)) :=
    hp.congr (fun k => (Wiener.Resolutivity.Obstacle.c26ClosurePathInclusion d _ _ (paths k)).symm)
  have heq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolTimeInclusion d u = Wiener.Resolutivity.Obstacle.c26ClosurePathToLp d U := tendsto_nhds_unique hi hp'
  have hpath : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolPathAgreement d u U :=
    ⟨(Lp.ext_iff.mp heq).trans (Wiener.Resolutivity.Obstacle.c26ClosurePathRaw_memLp d U).coeFn_toLp⟩
  exact ⟨u, G, hu, sec, hpath, hGeq, sec.holds u⟩

end Wiener.Resolutivity.Obstacle
end
