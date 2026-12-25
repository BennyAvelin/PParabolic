/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.RemovingRegularization.CarrierError
import PParabolic.Obstacle.Shifted.RemovingRegularization.RegularizedPathFamily
import PParabolic.Obstacle.Shifted.RemovingRegularization.TimeGraphDistance
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.FluxBase
import PParabolic.FunctionSpaces.Sobolev.ZeroTraceGraphGradientBound
import PParabolic.Existence.Rothe.Legacy.EulerCellSteps
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeRepresentations
import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletFiniteProjections
import PParabolic.Obstacle.Shifted.SmoothApproximationIndependence.TraceGradientSupport
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Tactic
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
attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataRN219bBaseModule

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierStep2XAddCommMonoid {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    AddCommMonoid d.X := (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toAddCommMonoid

local notation "C24Parameter" => {δ : NNReal // 0 < δ ∧ δ ≤ 1}

private theorem c24GraphProductEq {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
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

private theorem c24GraphScalarProductEq {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (G H : Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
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

/-- The given source solution family in one fixed source Bochner space. -/
def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyX {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (hp : p.val ≤ 2) (z : ∀ δ : C24Parameter, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24DataAt d hp δ)) :
    C24Parameter → d.X := fun δ => (z δ).lim.u

/-- The joint values of the given canonical solution family. -/
def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyValue {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (hp : p.val ≤ 2) (z : ∀ δ : C24Parameter, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24DataAt d hp δ))
    (δ : C24Parameter) : Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
  (z δ).maps.P (z δ).lim.u

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24GraphTimeFinite {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
  isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne

private theorem c24GraphBaseW {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (s : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d) : s.base.objects.w = s.lim.u := by
  have hlim : s.base.c11Limits = s.lim := by
    simpa only [s.base_is_selected] using s.selected.base_c11Limits
  rw [s.base.objects_are_c11_limits, hlim]

private theorem c24GraphBasePath {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (s : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d)
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
    s.base.objects.U t = PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22RegSolPath d s t := by
  rw [s.base_is_selected]
  change s.selected.base.objects.U t = s.ULimit t.val
  exact s.selected.base_path t

private def c24GraphPathRaw {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (W : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T) : ℝ → d.H := fun t =>
    if ht : t ∈ Set.Ioo 0 d.T then W ⟨t, ht.1.le, ht.2.le⟩ else 0

private theorem c24GraphPathRaw_memLp {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (W : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T) :
    MemLp (c24GraphPathRaw d W) p.q (PParabolic.FunctionSpaces.timeMeasure d.T) := by
  let _ : MeasurableSpace d.H := borel d.H
  let _ : BorelSpace d.H := ⟨rfl⟩
  let _ : TopologicalSpace.SeparableSpace d.H := PParabolic.FunctionSpaces.Internal.separableSpace_valueLp d.D
  let clamp : ℝ → PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T := fun t =>
    ⟨min d.T (max 0 t), le_min d.T_pos.le (le_max_left 0 t), min_le_left _ _⟩
  have hclamp : Continuous clamp :=
    (continuous_const.min (continuous_const.max continuous_id)).subtype_mk
      (fun t => ⟨le_min d.T_pos.le (le_max_left 0 t), min_le_left _ _⟩)
  let raw := c24GraphPathRaw d W
  have hrawMeas : Measurable raw := by
    have hm : Measurable (fun t : ℝ => W (clamp t)) :=
      W.continuous.comp hclamp |>.measurable
    have hraw : raw = fun t =>
        if ht : t ∈ Set.Ioo 0 d.T then W (clamp t) else 0 := by
      funext t
      by_cases ht : t ∈ Set.Ioo 0 d.T
      · simp only [raw, c24GraphPathRaw, dif_pos ht]
        congr 1
        apply Subtype.ext
        simp [clamp, max_eq_right ht.1.le, min_eq_right ht.2.le]
      · simp [raw, c24GraphPathRaw, ht]
    rw [hraw]
    exact Measurable.ite measurableSet_Ioo hm measurable_const
  have hrawBound : ∀ t, ‖raw t‖ ≤ ‖W‖ := by
    intro t
    by_cases ht : t ∈ Set.Ioo 0 d.T
    · simpa [raw, c24GraphPathRaw, ht] using W.norm_coe_le_norm ⟨t, ht.1.le, ht.2.le⟩
    · simp [raw, c24GraphPathRaw, ht]
  let mem : MemLp raw p.q (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    MemLp.of_bound hrawMeas.aestronglyMeasurable ‖W‖
      (Eventually.of_forall hrawBound)
  exact mem

private noncomputable def c24GraphPathToLp {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (W : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T) :
    Lp d.H p.q (PParabolic.FunctionSpaces.timeMeasure d.T) :=
  (c24GraphPathRaw_memLp d W).toLp (c24GraphPathRaw d W)

private theorem c24GraphPathToLp_bound {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (W V : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T) :
    ‖c24GraphPathToLp d W - c24GraphPathToLp d V‖ ≤
      ‖W - V‖ * ‖(memLp_const (1 : ℝ) :
        MemLp (fun _ : ℝ => (1 : ℝ)) p.q (PParabolic.FunctionSpaces.timeMeasure d.T)).toLp (fun _ => 1)‖ := by
  let μ := PParabolic.FunctionSpaces.timeMeasure d.T
  let one : Lp ℝ p.q μ := (memLp_const (1 : ℝ)).toLp (fun _ => 1)
  have hone : ∀ᵐ t ∂μ, one t = 1 := (memLp_const (1 : ℝ)).coeFn_toLp
  have htime : ∀ᵐ t ∂μ, t ∈ Set.Ioo 0 d.T := ae_restrict_mem measurableSet_Ioo
  have hrawW : ∀ᵐ t ∂μ, c24GraphPathToLp d W t =
      (if ht : t ∈ Set.Ioo 0 d.T then W ⟨t, ht.1.le, ht.2.le⟩ else 0) := by
    exact (c24GraphPathRaw_memLp d W).coeFn_toLp
  have hrawV : ∀ᵐ t ∂μ, c24GraphPathToLp d V t =
      (if ht : t ∈ Set.Ioo 0 d.T then V ⟨t, ht.1.le, ht.2.le⟩ else 0) := by
    exact (c24GraphPathRaw_memLp d V).coeFn_toLp
  let f : Lp d.H p.q μ := c24GraphPathToLp d W - c24GraphPathToLp d V
  have hpoint : ∀ᵐ t ∂μ, ‖f t‖ ≤ ‖W - V‖ := by
    filter_upwards [hrawW, hrawV, htime,
      Lp.coeFn_sub (c24GraphPathToLp d W) (c24GraphPathToLp d V)] with t hW hV ht hsub
    have hW' : c24GraphPathToLp d W t = W ⟨t, ht.1.le, ht.2.le⟩ := by
      simpa [ht] using hW
    have hV' : c24GraphPathToLp d V t = V ⟨t, ht.1.le, ht.2.le⟩ := by
      simpa [ht] using hV
    have hf : f t = (W - V) ⟨t, ht.1.le, ht.2.le⟩ := by
      change (c24GraphPathToLp d W - c24GraphPathToLp d V) t = _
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
  have hnorm : ‖f‖ = ‖c24GraphPathToLp d W - c24GraphPathToLp d V‖ := rfl
  calc
    ‖c24GraphPathToLp d W - c24GraphPathToLp d V‖ = ‖f‖ := hnorm.symm
    _ ≤ ‖‖W - V‖ • one‖ := Lp.norm_le_norm_of_ae_le hle
    _ = ‖W - V‖ * ‖one‖ := by rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _)]

private theorem c24GraphInclusionAt {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (hp : p.val ≤ 2)
    (z : ∀ δ : C24Parameter, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24DataAt d hp δ))
    (δ : C24Parameter) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolTimeInclusion (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24DataAt d hp δ) (z δ).lim.u =
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolTimeInclusion d (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyX d hp z δ) := rfl

private theorem c24GraphFamilyPathBound {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (hp : p.val ≤ 2)
    (z : ∀ δ : C24Parameter, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24DataAt d hp δ))
    (δ σ : C24Parameter) :
    ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolTimeInclusion d
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyX d hp z δ - PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyX d hp z σ)‖ ≤
      ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyPath d hp z δ - PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyPath d hp z σ‖ *
        ‖(memLp_const (1 : ℝ) : MemLp (fun _ : ℝ => (1 : ℝ)) p.q
          (PParabolic.FunctionSpaces.timeMeasure d.T)).toLp (fun _ => 1)‖ := by
  let μ := PParabolic.FunctionSpaces.timeMeasure d.T
  let f : Lp d.H p.q μ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolTimeInclusion d
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyX d hp z δ - PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyX d hp z σ)
  let hpath : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyPath d hp z δ - PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyPath d hp z σ
  let c : ℝ := ‖hpath‖
  let one : Lp ℝ p.q μ := (memLp_const (1 : ℝ)).toLp (fun _ => 1)
  let fN : Lp ℝ p.q μ := (Lp.memLp f).norm.toLp (fun t => ‖f t‖)
  have hc : 0 ≤ c := norm_nonneg _
  have hone : ∀ᵐ t ∂μ, one t = 1 := (memLp_const (1 : ℝ)).coeFn_toLp
  have htime : ∀ᵐ t ∂μ, t ∈ Set.Ioo 0 d.T := ae_restrict_mem measurableSet_Ioo
  have hlin : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolTimeInclusion d
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyX d hp z δ - PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyX d hp z σ) =
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolTimeInclusion d (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyX d hp z δ) -
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolTimeInclusion d (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyX d hp z σ) :=
    (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T).map_sub _ _
  have hpa₁ := (z δ).base.path_agrees.holds
  have hpa₂ := (z σ).base.path_agrees.holds
  rw [c24GraphBaseW (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24DataAt d hp δ) (z δ)] at hpa₁
  rw [c24GraphBaseW (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24DataAt d hp σ) (z σ)] at hpa₂
  have hU₁ : (z δ).base.objects.U =
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22RegSolPath (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24DataAt d hp δ) (z δ) := by
    ext t
    exact Lp.ext_iff.mp (c24GraphBasePath (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24DataAt d hp δ) (z δ) t)
  have hU₂ : (z σ).base.objects.U =
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22RegSolPath (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24DataAt d hp σ) (z σ) := by
    ext t
    exact Lp.ext_iff.mp (c24GraphBasePath (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24DataAt d hp σ) (z σ) t)
  rw [hU₁] at hpa₁
  rw [hU₂] at hpa₂
  rw [c24GraphInclusionAt d hp z δ] at hpa₁
  rw [c24GraphInclusionAt d hp z σ] at hpa₂
  simp only [PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24DataAt] at hpa₁ hpa₂
  have hpoint : ∀ᵐ t ∂μ, ‖f t‖ ≤ c := by
    filter_upwards [hpa₁, hpa₂, htime,
      Lp.coeFn_sub (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolTimeInclusion d (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyX d hp z δ))
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolTimeInclusion d (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyX d hp z σ))] with t hp₁ hp₂ ht hsub
    have hp₁' : (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolTimeInclusion d (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyX d hp z δ)) t =
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyPath d hp z δ (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t, ht⟩) := by
      by_cases h : t ∈ Set.Ioo 0 d.T
      · simp [h] at hp₁
        congr 1
      · exact (h ht).elim
    have hp₂' : (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolTimeInclusion d (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyX d hp z σ)) t =
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyPath d hp z σ (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t, ht⟩) := by
      by_cases h : t ∈ Set.Ioo 0 d.T
      · simp [h] at hp₂
        congr 1
      · exact (h ht).elim
    have hnorm : ‖hpath (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t, ht⟩)‖ ≤ ‖hpath‖ :=
      (ContinuousMap.norm_le hpath (norm_nonneg hpath)).1 le_rfl _
    have hf : f t = PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolTimeInclusion d (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyX d hp z δ) t -
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolTimeInclusion d (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyX d hp z σ) t := by
      change (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolTimeInclusion d
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyX d hp z δ - PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyX d hp z σ)) t = _
      rw [hlin, hsub]
      rfl
    rw [hf, hp₁', hp₂']
    simpa [hpath] using hnorm
  have hfn : ∀ᵐ t ∂μ, fN t = ‖f t‖ := (Lp.memLp f).norm.coeFn_toLp
  have hmul : ∀ᵐ t ∂μ, (c • one) t = c := by
    filter_upwards [Lp.coeFn_smul c one, hone] with t hs ho
    rw [hs, Pi.smul_apply, ho]
    simp
  have hle : ∀ᵐ t ∂μ, ‖fN t‖ ≤ ‖(c • one) t‖ := by
    filter_upwards [hpoint, hfn, hmul] with t hp hfn hmul
    rw [hfn, hmul, Real.norm_of_nonneg (norm_nonneg (f t)), Real.norm_of_nonneg hc]
    exact hp
  have hnorm : ‖f‖ = ‖fN‖ := by
    change ‖f‖ = ‖(Lp.memLp f).norm.toLp (fun t => ‖f t‖)‖
    rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable f), ← Lp.norm_def]
  calc
    ‖f‖ = ‖fN‖ := hnorm
    _ ≤ ‖c • one‖ := Lp.norm_le_norm_of_ae_le hle
    _ = c * ‖one‖ := by rw [norm_smul, Real.norm_of_nonneg hc]
    _ = ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyPath d hp z δ - PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyPath d hp z σ‖ * ‖one‖ := rfl

private theorem c24GraphPathInclusion {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (hp : p.val ≤ 2)
    (z : ∀ δ : C24Parameter, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24DataAt d hp δ))
    (δ : C24Parameter) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolTimeInclusion d (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyX d hp z δ) =
      c24GraphPathToLp d (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyPath d hp z δ) := by
  let s := z δ
  let dδ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24DataAt d hp δ
  have hpa := s.base.path_agrees.holds
  rw [c24GraphBaseW dδ s] at hpa
  have hU : s.base.objects.U = PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22RegSolPath dδ s := by
    ext t
    exact Lp.ext_iff.mp (c24GraphBasePath dδ s t)
  rw [hU] at hpa
  rw [c24GraphInclusionAt d hp z δ] at hpa
  change (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolTimeInclusion d
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyX d hp z δ) : ℝ → d.H) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      (fun t => if ht : t ∈ Set.Ioo 0 d.T then
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyPath d hp z δ (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t, ht⟩) else 0) at hpa
  apply Lp.ext
  filter_upwards [hpa, (c24GraphPathRaw_memLp d
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyPath d hp z δ)).coeFn_toLp,
    ae_restrict_mem measurableSet_Ioo] with t hpath hraw ht
  have hp' : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolTimeInclusion d
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyX d hp z δ) t =
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyPath d hp z δ ⟨t, ht.1.le, ht.2.le⟩ := by
    simpa only [dif_pos ht, PParabolic.FunctionSpaces.Evolution.Time.toClosed] using hpath
  have hr' : c24GraphPathToLp d
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyPath d hp z δ) t =
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyPath d hp z δ ⟨t, ht.1.le, ht.2.le⟩ := by
    simpa [c24GraphPathToLp, c24GraphPathRaw, ht] using hraw
  exact hp'.trans hr'.symm

private theorem c24GraphFamilyValueEq {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (hp : p.val ≤ 2)
    (z : ∀ δ : C24Parameter, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24DataAt d hp δ))
    (M : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolValueMapType d) (sections : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolValueSections d M)
    (δ : C24Parameter) :
    M (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyX d hp z δ) = PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyValue d hp z δ := by
  apply c24GraphScalarProductEq d
  filter_upwards [sections.holds (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyX d hp z δ),
    (z δ).sections.value_sections.holds (z δ).lim.u] with t ht₀ ht₁
  filter_upwards [ht₀, ht₁] with x hx₀ hx₁
  exact hx₀.trans hx₁.symm

private theorem c24GraphFamilyGradientEq {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (hp : p.val ≤ 2)
    (z : ∀ δ : C24Parameter, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24DataAt d hp δ))
    (M : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientMapType d) (sections : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientSections d M)
    (δ : C24Parameter) :
    M (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyX d hp z δ) = PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyGradient d hp z δ := by
  apply c24GraphProductEq d
  filter_upwards [sections.holds (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyX d hp z δ),
    (z δ).sections.gradient_sections.holds (z δ).lim.u] with t ht₀ ht₁
  filter_upwards [ht₀, ht₁] with x hx₀ hx₁
  exact hx₀.trans hx₁.symm

/-- Poincare controls the source-X family by its canonical H paths and joint gradients. -/
private theorem c24_carrier_family_graph_distance {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (hp : p.val ≤ 2)
    (z : ∀ δ : C24Parameter, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24DataAt d hp δ)) :
    ∃ A : ℝ, 0 ≤ A ∧
      (∀ v : d.V, ‖v‖ ≤ A * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖ +
        ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖) ∧
      ∀ δ σ : C24Parameter,
        ‖(PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyX d hp z δ) - (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyX d hp z σ)‖ ≤
          A * ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyGradient d hp z δ - PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyGradient d hp z σ‖ +
          ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyPath d hp z δ - PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyPath d hp z σ‖ *
            ‖(memLp_const (1 : ℝ) : MemLp (fun _ : ℝ => (1 : ℝ)) p.q
              (PParabolic.FunctionSpaces.timeMeasure d.T)).toLp (fun _ => 1)‖ := by
  have hselected : ∃ A : ℝ, 0 < A ∧ ∀ v : d.V,
      ‖v‖ ≤ A * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖ +
        ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖ :=
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEuler_graph_gradient_bound d
  obtain ⟨A, hApos, hpoint⟩ := hselected
  have hA : 0 ≤ A := hApos.le
  refine ⟨A, hA, hpoint, ?_⟩
  intro δ σ
  let δ₀ : C24Parameter := ⟨1, by norm_num⟩
  let G : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientMapType d := (z δ₀).maps.G
  have sections : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientSections d G :=
    ⟨fun u => (z δ₀).sections.gradient_sections.holds u⟩
  have hδ : G (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyX d hp z δ) = PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyGradient d hp z δ :=
    c24GraphFamilyGradientEq d hp z G sections δ
  have hσ : G (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyX d hp z σ) = PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyGradient d hp z σ :=
    c24GraphFamilyGradientEq d hp z G sections σ
  have h := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24_joint_graph_distance_bound d G sections A hA hpoint
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyX d hp z δ) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyX d hp z σ)
  have hgrad : G (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyX d hp z δ)-G (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyX d hp z σ) =
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyGradient d hp z δ-PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyGradient d hp z σ :=
    congrArg₂ (fun g h => g-h) hδ hσ
  have h' := h.trans_eq (congrArg
    (fun g : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) => A * ‖g‖ +
      ‖(PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyX d hp z δ-PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyX d hp z σ)‖) hgrad)
  have hH : ‖(PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyX d hp z δ - PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyX d hp z σ)‖ ≤
      ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyPath d hp z δ - PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyPath d hp z σ‖ *
        ‖(memLp_const (1 : ℝ) : MemLp (fun _ : ℝ => (1 : ℝ)) p.q
          (PParabolic.FunctionSpaces.timeMeasure d.T)).toLp (fun _ => 1)‖ := by
    exact c24GraphFamilyPathBound d hp z δ σ
  exact h'.trans (add_le_add le_rfl hH)

private theorem c24GraphCompleteFromComponents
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

local notation "C24Limit" => Filter.comap (Subtype.val : C24Parameter → NNReal)
  (nhdsWithin 0 (Set.Ioi (0 : NNReal)))
private def c24GraphReferenceSequence (k : ℕ) : C24Parameter :=
  ⟨⟨1/((k : ℝ)+1), by positivity⟩, by
    constructor
    · change (0 : ℝ) < 1/((k : ℝ)+1)
      positivity
    · change 1/((k : ℝ)+1) ≤ 1
      exact (div_le_one (by positivity : (0 : ℝ) < (k : ℝ)+1)).mpr
        (le_add_of_nonneg_left (Nat.cast_nonneg k))⟩
private theorem c24GraphReferenceSequence_tendsto :
    Tendsto c24GraphReferenceSequence atTop C24Limit := by
  apply tendsto_comap_iff.mpr
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · apply NNReal.tendsto_coe.mp
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  · exact Eventually.of_forall (fun k => (c24GraphReferenceSequence k).property.1)
private theorem c24GraphParameterNeBot : NeBot C24Limit :=
  c24GraphReferenceSequence_tendsto.neBot


private theorem c24GraphPathToLp_tendsto {ι : Type*} {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (l : Filter ι) (U : ι → PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T)
    (W : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T) (hU : Tendsto U l (𝓝 W)) :
    Tendsto (fun i => c24GraphPathToLp d (U i)) l (𝓝 (c24GraphPathToLp d W)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hnorm := tendsto_iff_norm_sub_tendsto_zero.mp hU
  have hzero : Tendsto (fun i => ‖U i-W‖ *
      ‖(memLp_const (1 : ℝ) : MemLp (fun _ : ℝ => (1 : ℝ)) p.q
        (PParabolic.FunctionSpaces.timeMeasure d.T)).toLp (fun _ => 1)‖) l (𝓝 0) := by
    simpa only [zero_mul] using hnorm.mul_const
      ‖(memLp_const (1 : ℝ) : MemLp (fun _ : ℝ => (1 : ℝ)) p.q
        (PParabolic.FunctionSpaces.timeMeasure d.T)).toLp (fun _ => 1)‖
  exact squeeze_zero (fun _ => norm_nonneg _) (fun i => c24GraphPathToLp_bound d (U i) W) hzero

private theorem c24GraphLimitTime {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (hp : p.val ≤ 2)
    (z : ∀ δ : C24Parameter, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24DataAt d hp δ))
    (w : d.X) (W : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T)
    (hw : Tendsto (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyX d hp z) C24Limit (𝓝 w))
    (hW : Tendsto (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyPath d hp z) C24Limit (𝓝 W)) :
    ((PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolTimeInclusion d w : Lp d.H p.q (PParabolic.FunctionSpaces.timeMeasure d.T)) : ℝ → d.H) =ᵐ[
      PParabolic.FunctionSpaces.timeMeasure d.T] (fun t => if ht : t ∈ Set.Ioo 0 d.T then
        W (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t, ht⟩) else 0) := by
  let _ : NeBot C24Limit := c24GraphParameterNeBot
  have hwI : Tendsto (fun δ => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolTimeInclusion d (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyX d hp z δ))
      C24Limit (𝓝 (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolTimeInclusion d w)) :=
    ((PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T).continuous.tendsto w).comp hw
  have hpathLp := c24GraphPathToLp_tendsto d C24Limit (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyPath d hp z) W hW
  have hpathI : Tendsto (fun δ => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolTimeInclusion d (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyX d hp z δ))
      C24Limit (𝓝 (c24GraphPathToLp d W)) :=
    hpathLp.congr (fun δ => (c24GraphPathInclusion d hp z δ).symm)
  have htimeClass : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolTimeInclusion d w = c24GraphPathToLp d W :=
    tendsto_nhds_unique hwI hpathI
  have htime : ((PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolTimeInclusion d w : Lp d.H p.q (PParabolic.FunctionSpaces.timeMeasure d.T)) : ℝ → d.H) =ᵐ[
      PParabolic.FunctionSpaces.timeMeasure d.T] (fun t => if ht : t ∈ Set.Ioo 0 d.T then
        W (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t, ht⟩) else 0) :=
    (Lp.ext_iff.mp htimeClass).trans (c24GraphPathRaw_memLp d W).coeFn_toLp
  exact htime

private theorem c24GraphLimitGradient {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (hp : p.val ≤ 2)
    (z : ∀ δ : C24Parameter, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24DataAt d hp δ))
    (w : d.X) (G : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hw : Tendsto (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyX d hp z) C24Limit (𝓝 w))
    (hG : Tendsto (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyGradient d hp z) C24Limit (𝓝 G)) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      G (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (w.1 t) x := by
  let _ : NeBot C24Limit := c24GraphParameterNeBot
  let δ₀ : C24Parameter := ⟨1, by norm_num⟩
  let M : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientMapType d := (z δ₀).maps.G
  have sections : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientSections d M :=
    ⟨fun u => (z δ₀).sections.gradient_sections.holds u⟩
  have hMw : Tendsto (fun δ => M (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyX d hp z δ)) C24Limit (𝓝 (M w)) :=
    (M.continuous.tendsto w).comp hw
  have hMG : M w = G := tendsto_nhds_unique
    (hMw.congr (fun δ => c24GraphFamilyGradientEq d hp z M sections δ)) hG
  have hgrad : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      G (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (w.1 t) x := by
    rw [← hMG]
    exact sections.holds w
  exact hgrad

private theorem c24GraphLimitZeroTrace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (w : d.X) (W : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T)
    (htime : ((PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolTimeInclusion d w : Lp d.H p.q (PParabolic.FunctionSpaces.timeMeasure d.T)) : ℝ → d.H) =ᵐ[
      PParabolic.FunctionSpaces.timeMeasure d.T] (fun t => if ht : t ∈ Set.Ioo 0 d.T then
        W (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t, ht⟩) else 0))
    :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ ht : t ∈ Set.Ioo 0 d.T,
      ∃ v : PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius),
        (v.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure d.D]
          (W (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t, ht⟩) : PParabolic.Space n → ℝ) := by
  have hinclusion : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolTimeInclusion d w t = (w.1 t).val.snd :=
    (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)).coeFn_compLpL w
  filter_upwards [htime, hinclusion] with t ht hi
  intro hti
  have hval : (w.1 t).val.snd = W (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t, hti⟩) := by
    rw [dif_pos hti] at ht
    exact hi.symm.trans ht
  refine ⟨(w.1 t).val.fst, ?_⟩
  have hv : ((w.1 t).val.fst.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure d.D]
        ((w.1 t).val.snd : PParabolic.Space n → ℝ) := (w.1 t).property
  have hfun : ((w.1 t).val.snd : PParabolic.Space n → ℝ) =
        (W (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t, hti⟩) : PParabolic.Space n → ℝ) :=
      congrArg (fun v : d.H => (v : PParabolic.Space n → ℝ)) hval
  exact hv.trans (EventuallyEq.of_eq hfun)



private theorem c24GraphSequence_tendsto (δseq : ℕ → C24Parameter)
    (h : Tendsto (fun k => (δseq k).val) atTop (𝓝 (0 : NNReal))) :
    Tendsto δseq atTop C24Limit := by
  apply tendsto_comap_iff.mpr
  exact tendsto_nhdsWithin_iff.mpr
    ⟨h, Eventually.of_forall (fun k => (δseq k).property.1)⟩

private theorem c24GraphReferenceSequence_val_tendsto :
    Tendsto (fun k => (c24GraphReferenceSequence k).val) atTop (𝓝 (0 : NNReal)) := by
  apply NNReal.tendsto_coe.mp
  exact tendsto_one_div_add_atTop_nhds_zero_nat

private theorem c24GraphFamilyXLimit {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (hp : p.val ≤ 2)
    (z : ∀ δ : C24Parameter, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24DataAt d hp δ))
    (W : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T)
    (G : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hW : Tendsto (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyPath d hp z) C24Limit (𝓝 W))
    (hG : Tendsto (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyGradient d hp z) C24Limit (𝓝 G)) :
    ∃ w : d.X, Tendsto (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyX d hp z) C24Limit (𝓝 w) := by
  let _ : NeBot C24Limit := c24GraphParameterNeBot
  let _ : CompleteSpace d.X := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rc26p3XComplete d
  let hP := c24_carrier_family_graph_distance d hp z
  let A : ℝ := Classical.choose hP
  have hDistance := (Classical.choose_spec hP).2.2
  let K : ℝ := ‖(memLp_const (1 : ℝ) : MemLp (fun _ : ℝ => (1 : ℝ)) p.q
    (PParabolic.FunctionSpaces.timeMeasure d.T)).toLp (fun _ => 1)‖
  have hbound : ∀ δ σ : C24Parameter,
      ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyX d hp z δ-PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyX d hp z σ‖ ≤
        A * ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyGradient d hp z δ-PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyGradient d hp z σ‖ +
        K * ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyPath d hp z δ-PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyPath d hp z σ‖ := by
    intro δ σ
    exact (hDistance δ σ).trans_eq (congrArg
      (fun r : ℝ => A * ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyGradient d hp z δ-
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyGradient d hp z σ‖ + r)
      (mul_comm ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyPath d hp z δ-PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyPath d hp z σ‖ K))
  exact @c24GraphCompleteFromComponents C24Parameter d.X
    (Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rc26p3XComplete d) inferInstance inferInstance
    C24Limit c24GraphParameterNeBot
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyX d hp z) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyGradient d hp z)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyPath d hp z) A K G W hG hW hbound

private theorem c24GraphValuesCauchy {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (hp : p.val ≤ 2)
    (z : ∀ δ : C24Parameter, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24DataAt d hp δ))
    (w : d.X) (hw : Tendsto (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyX d hp z) C24Limit (𝓝 w)) :
    Cauchy (Filter.map (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyValue d hp z) C24Limit) := by
  let _ : NeBot C24Limit := c24GraphParameterNeBot
  let δ₀ : C24Parameter := ⟨1, by norm_num⟩
  let P : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolValueMapType d := (z δ₀).maps.P
  have sections : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolValueSections d P :=
    ⟨fun u => (z δ₀).sections.value_sections.holds u⟩
  have hPw : Tendsto (fun δ => P (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyX d hp z δ)) C24Limit (𝓝 (P w)) :=
    (P.continuous.tendsto w).comp hw
  have hvalues : Tendsto (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyValue d hp z) C24Limit (𝓝 (P w)) :=
    hPw.congr (fun δ => c24GraphFamilyValueEq d hp z P sections δ)
  exact cauchy_map_iff_exists_tendsto.mpr ⟨P w, hvalues⟩

private theorem c24GraphFamilyXIdentified {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (hp : p.val ≤ 2)
    (z : ∀ δ : C24Parameter, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24DataAt d hp δ))
    (W : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T)
    (G : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hW : Tendsto (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyPath d hp z) C24Limit (𝓝 W))
    (hG : Tendsto (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyGradient d hp z) C24Limit (𝓝 G)) :
    ∃! w : d.X,
        Tendsto (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyX d hp z) C24Limit (𝓝 w) ∧
        (((PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolTimeInclusion d w : Lp d.H p.q (PParabolic.FunctionSpaces.timeMeasure d.T)) : ℝ → d.H) =ᵐ[
          PParabolic.FunctionSpaces.timeMeasure d.T] (fun t => if ht : t ∈ Set.Ioo 0 d.T then
            W (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t, ht⟩) else 0)) ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
          G (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (w.1 t) x) ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ ht : t ∈ Set.Ioo 0 d.T,
          ∃ v : PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius),
            (v.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure d.D]
              (W (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t, ht⟩) : PParabolic.Space n → ℝ)) ∧
        Cauchy (Filter.map (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyValue d hp z) C24Limit) ∧
        ∀ δseq : ℕ → C24Parameter,
          Tendsto (fun k => (δseq k).val) atTop (𝓝 (0 : NNReal)) →
          Tendsto (fun k => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyX d hp z (δseq k)) atTop (𝓝 w) := by
  let _ : NeBot C24Limit := c24GraphParameterNeBot
  have hX : ∃ w : d.X, Tendsto (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyX d hp z) C24Limit (𝓝 w) :=
    c24GraphFamilyXLimit d hp z W G hW hG
  let w : d.X := Classical.choose hX
  have hw := Classical.choose_spec hX
  have htime := c24GraphLimitTime d hp z w W hw hW
  have hgrad := c24GraphLimitGradient d hp z w G hw hG
  have hzero := c24GraphLimitZeroTrace d w W htime
  have hvalues := c24GraphValuesCauchy d hp z w hw
  refine ⟨w, ⟨hw, htime, hgrad, hzero, hvalues, ?_⟩, ?_⟩
  · intro δseq hseq
    exact hw.comp (c24GraphSequence_tendsto δseq hseq)
  · intro w' hw'
    exact tendsto_nhds_unique hw'.1 hw

private theorem c24GraphFamilyLimit {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (hp : p.val ≤ 2)
    (z : ∀ δ : C24Parameter, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24DataAt d hp δ)) :
    ∃ lim : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T ×
        Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
      Tendsto (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyPath d hp z) C24Limit (𝓝 lim.1) ∧
      Tendsto (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyGradient d hp z) C24Limit (𝓝 lim.2) ∧
      (∀ δseq : ℕ → C24Parameter,
        Tendsto (fun k => (δseq k).val) atTop (𝓝 (0 : NNReal)) →
        Tendsto (fun k => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyPath d hp z (δseq k)) atTop (𝓝 lim.1) ∧
        Tendsto (fun k => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyGradient d hp z (δseq k)) atTop (𝓝 lim.2)) ∧
      (∃! w : d.X,
        Tendsto (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyX d hp z) C24Limit (𝓝 w) ∧
        (((PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolTimeInclusion d w : Lp d.H p.q (PParabolic.FunctionSpaces.timeMeasure d.T)) : ℝ → d.H) =ᵐ[
          PParabolic.FunctionSpaces.timeMeasure d.T] (fun t => if ht : t ∈ Set.Ioo 0 d.T then
            lim.1 (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t, ht⟩) else 0)) ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
          lim.2 (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (w.1 t) x) ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ ht : t ∈ Set.Ioo 0 d.T,
          ∃ v : PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius),
            (v.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure d.D]
              (lim.1 (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t, ht⟩) : PParabolic.Space n → ℝ)) ∧
        Cauchy (Filter.map (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyValue d hp z) C24Limit) ∧
        ∀ δseq : ℕ → C24Parameter,
          Tendsto (fun k => (δseq k).val) atTop (𝓝 (0 : NNReal)) →
          Tendsto (fun k => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyX d hp z (δseq k)) atTop (𝓝 w)) ∧
      ∀ other : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T ×
          Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
        (∀ δseq : ℕ → C24Parameter,
          Tendsto (fun k => (δseq k).val) atTop (𝓝 (0 : NNReal)) →
          Tendsto (fun k => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyPath d hp z (δseq k)) atTop (𝓝 other.1) ∧
          Tendsto (fun k => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyGradient d hp z (δseq k)) atTop (𝓝 other.2)) →
        other = lim := by
  let _ : NeBot C24Limit := c24GraphParameterNeBot
  have hLimits := (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24_carrier_family_step1_source d hp z).2.2
  obtain ⟨lim, hlim, _hUnique⟩ := hLimits
  have hGraph := c24GraphFamilyXIdentified d hp z lim.1 lim.2 hlim.1 hlim.2.1
  refine ⟨lim, hlim.1, hlim.2.1, ?_, hGraph, ?_⟩
  · intro δseq hseq
    exact hlim.2.2 δseq (c24GraphSequence_tendsto δseq hseq)
  · intro other hother
    have h₀ := hlim.2.2 c24GraphReferenceSequence c24GraphReferenceSequence_tendsto
    have h₁ := hother c24GraphReferenceSequence c24GraphReferenceSequence_val_tendsto
    exact Prod.ext (tendsto_nhds_unique h₁.1 h₀.1) (tendsto_nhds_unique h₁.2 h₀.2)

/-- The regularized source family has one zero-trace graph limit,
with the same limit for every admissible sequence of regularizations. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24_carrier_family_step2
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) (hp : p.val ≤ 2)
    (z : ∀ δ : C24Parameter, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24DataAt d hp δ)) :
    (∃ C : ℝ, 0 < C ∧ ∀ (δ σ : C24Parameter),
        ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyPath d hp z δ - PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyPath d hp z σ‖ ^ 2 +
        ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyGradient d hp z δ - PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyGradient d hp z σ‖ ^ 2 ≤
            C * ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierError d hp z δ σ‖ ^ 2) ∧
    (∀ (δ σ : C24Parameter),
      ((∀ y, ‖PParabolic.Existence.Internal.shiftedFlux p δ.val d.aExtension y
          (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyGradient d hp z σ y) -
        PParabolic.Existence.Internal.shiftedFlux p σ.val d.aExtension y
          (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyGradient d hp z σ y)‖ ≤
          2 * (2 : ℝ) ^ (2 - p.val) *
            ((δ.val : ℝ) ^ (p.val - 1) + (σ.val : ℝ) ^ (p.val - 1))) ∧
      ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierError d hp z δ σ‖ ≤
          2 * (2 : ℝ) ^ (2 - p.val) *
            ((δ.val : ℝ) ^ (p.val - 1) + (σ.val : ℝ) ^ (p.val - 1)) *
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).real Set.univ ^ (1 / p.conjugate))) ∧
    (∃ A : ℝ, 0 ≤ A ∧
      (∀ v : d.V, ‖v‖ ≤ A * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖ +
        ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖) ∧
      ∀ δ σ : C24Parameter,
        ‖(PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyX d hp z δ) - (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyX d hp z σ)‖ ≤
          A * ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyGradient d hp z δ - PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyGradient d hp z σ‖ +
          ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyPath d hp z δ - PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyPath d hp z σ‖ *
            ‖(memLp_const (1 : ℝ) : MemLp (fun _ : ℝ => (1 : ℝ)) p.q
              (PParabolic.FunctionSpaces.timeMeasure d.T)).toLp (fun _ => 1)‖) ∧
    ∃ lim : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T ×
        Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
      Tendsto (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyPath d hp z) C24Limit (𝓝 lim.1) ∧
      Tendsto (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyGradient d hp z) C24Limit (𝓝 lim.2) ∧
      (∀ δseq : ℕ → C24Parameter,
        Tendsto (fun k => (δseq k).val) atTop (𝓝 (0 : NNReal)) →
        Tendsto (fun k => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyPath d hp z (δseq k)) atTop (𝓝 lim.1) ∧
        Tendsto (fun k => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyGradient d hp z (δseq k)) atTop (𝓝 lim.2)) ∧
      (∃! w : d.X,
        Tendsto (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyX d hp z) C24Limit (𝓝 w) ∧
        (((PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolTimeInclusion d w : Lp d.H p.q (PParabolic.FunctionSpaces.timeMeasure d.T)) : ℝ → d.H) =ᵐ[
          PParabolic.FunctionSpaces.timeMeasure d.T] (fun t => if ht : t ∈ Set.Ioo 0 d.T then
            lim.1 (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t, ht⟩) else 0)) ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
          lim.2 (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (w.1 t) x) ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ ht : t ∈ Set.Ioo 0 d.T,
          ∃ v : PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius),
            (v.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure d.D]
              (lim.1 (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t, ht⟩) : PParabolic.Space n → ℝ)) ∧
        Cauchy (Filter.map (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyValue d hp z) C24Limit) ∧
        ∀ δseq : ℕ → C24Parameter,
          Tendsto (fun k => (δseq k).val) atTop (𝓝 (0 : NNReal)) →
          Tendsto (fun k => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyX d hp z (δseq k)) atTop (𝓝 w)) ∧
      ∀ other : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T ×
          Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
        (∀ δseq : ℕ → C24Parameter,
          Tendsto (fun k => (δseq k).val) atTop (𝓝 (0 : NNReal)) →
          Tendsto (fun k => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyPath d hp z (δseq k)) atTop (𝓝 other.1) ∧
          Tendsto (fun k => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyGradient d hp z (δseq k)) atTop (𝓝 other.2)) →
        other = lim := by
  have hStep1 := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24_carrier_family_step1_source d hp z
  exact ⟨hStep1.1, hStep1.2.1, Wiener.Resolutivity.Obstacle.c24_carrier_family_graph_distance d hp z,
    Wiener.Resolutivity.Obstacle.c24GraphFamilyLimit d hp z⟩


end Wiener.Resolutivity.Obstacle
end
