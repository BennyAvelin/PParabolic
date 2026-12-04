/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.RegSol
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.Coercivity
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Obstacle
open MeasureTheory Filter
open scoped ENNReal Topology
attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28ValueLimitsXModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)

private def c28PoincareBody {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) (A : ℝ) : Prop :=
  ∀ (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)
    (V : Lp ℝ p.q ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)))
    (G : Lp (PParabolic.HilbertVec n) p.q ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))),
    (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      V (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.1 t) x) →
    (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      G (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.1 t) x) → ‖V‖ ≤ A * ‖G‖

private def c28ValueBound {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolValueMapType d) (G : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientMapType d) (A : ℝ) : Prop :=
  ∀ u : d.X, ‖P u‖ ≤ A * ‖G u‖

private theorem c28_product_poincare {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolValueMapType d) (G : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientMapType d)
    (hP : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolValueSections d P) (hG : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientSections d G) :
    ∃ A : ℝ, 0 < A ∧ ∀ u : d.X, ‖P u‖ ≤ A * ‖G u‖ := by
  have hsel : ∃ A : ℝ, 0 < A ∧ c28PoincareBody d A :=
    @PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C10_product_poincare n p d
  obtain ⟨A, hA, hb⟩ := hsel
  refine ⟨A, hA, ?_⟩
  intro u
  exact hb u (P u) (G u) (hP.holds u) (hG.holds u)

/-- Norm domination by a linear map transfers convergence through that map. -/
private theorem c28_tendsto_of_dominated_maps
    {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {ι : Type*} (l : Filter ι) (P : E →L[ℝ] F) (G : E →L[ℝ] H)
    (A : ℝ) (hb : ∀ x : E, ‖P x‖ ≤ A * ‖G x‖)
    (u : ι → E) (v : E) (hg : Tendsto (fun k => G (u k)) l (𝓝 (G v))) :
    Tendsto (fun k => P (u k)) l (𝓝 (P v)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hgn := tendsto_iff_norm_sub_tendsto_zero.mp hg
  have hupper : Tendsto (fun k => A * ‖G (u k) - G v‖) l (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hgn
  apply squeeze_zero (fun k => norm_nonneg _) _ hupper
  intro k
  simpa only [ContinuousLinearMap.map_sub] using hb (u k - v)

/-- Strong convergence of the given source gradients gives strong convergence
of the given joint value classes on the zero-trace source graph. -/
private theorem c28_value_tendsto_of_gradient {n : ℕ} {p : PParabolic.Exponent}
    {ι : Type*} (l : Filter ι) (d : PParabolic.ShiftedObstacleData n p)
    (P : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolValueMapType d) (G : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientMapType d)
    (hP : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolValueSections d P) (hG : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientSections d G)
    (u : ι → d.X) (v : d.X)
    (hg : Tendsto (fun k => G (u k)) l (𝓝 (G v))) :
    Tendsto (fun k => P (u k)) l (𝓝 (P v)) := by
  have hsel : ∃ A : ℝ, 0 < A ∧ c28ValueBound d P G A :=
    @c28_product_poincare n p d P G hP hG
  obtain ⟨A, _hA, hb⟩ := hsel
  exact c28_tendsto_of_dominated_maps l P G A hb u v hg

/-- Every sequence limit in the source Lp space admits an a.e. subsequence,
and all three fixed source barriers pass to that same limit. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_barriers_pass_of_Lp_tendsto {α : Type*} [MeasurableSpace α]
    (p : PParabolic.Exponent) (μ : Measure α) (f : ℕ → Lp ℝ p.q μ) (v : Lp ℝ p.q μ)
    (lower timeLower : α → ℝ) (hv : Tendsto f atTop (𝓝 v))
    (hb : ∀ k, ∀ᵐ y ∂μ, lower y ≤ f k y ∧ f k y ≤ 0 ∧ timeLower y ≤ f k y) :
    (∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ᵐ y ∂μ, Tendsto (fun k => f (σ k) y) atTop (𝓝 (v y))) ∧
    (∀ᵐ y ∂μ, lower y ≤ v y ∧ v y ≤ 0 ∧ timeLower y ≤ v y) := by
  obtain ⟨σ, hσ, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hv).exists_seq_tendsto_ae
  refine ⟨⟨σ, hσ, hae⟩, ?_⟩
  have hall : ∀ᵐ y ∂μ, ∀ k, lower y ≤ f k y ∧ f k y ≤ 0 ∧ timeLower y ≤ f k y :=
    ae_all_iff.mpr hb
  filter_upwards [hae, hall] with y hy hb'
  exact ⟨ge_of_tendsto' hy (fun k => (hb' (σ k)).1),
    le_of_tendsto' hy (fun k => (hb' (σ k)).2.1),
    ge_of_tendsto' hy (fun k => (hb' (σ k)).2.2)⟩

/-- A common a.e. subsequence of both given Lp families preserves their order. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_order_pass_of_Lp_tendsto {α : Type*} [MeasurableSpace α]
    (p : PParabolic.Exponent) (μ : Measure α) (f g : ℕ → Lp ℝ p.q μ)
    (v w : Lp ℝ p.q μ) (hv : Tendsto f atTop (𝓝 v))
    (hw : Tendsto g atTop (𝓝 w)) (horder : ∀ k, ∀ᵐ y ∂μ, f k y ≤ g k y) :
    (∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ᵐ y ∂μ, Tendsto (fun k => f (σ k) y) atTop (𝓝 (v y)) ∧
        Tendsto (fun k => g (σ k) y) atTop (𝓝 (w y))) ∧
    (∀ᵐ y ∂μ, v y ≤ w y) := by
  obtain ⟨σ, hσ, hf⟩ := (tendstoInMeasure_of_tendsto_Lp hv).exists_seq_tendsto_ae
  obtain ⟨τ, hτ, hg⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hw.comp hσ.tendsto_atTop)).exists_seq_tendsto_ae
  have hboth : ∀ᵐ y ∂μ,
      Tendsto (fun k => f (σ (τ k)) y) atTop (𝓝 (v y)) ∧
      Tendsto (fun k => g (σ (τ k)) y) atTop (𝓝 (w y)) := by
    filter_upwards [hf, hg] with y hfy hgy
    exact ⟨hfy.comp hτ.tendsto_atTop, hgy⟩
  refine ⟨⟨fun k => σ (τ k), hσ.comp hτ, hboth⟩, ?_⟩
  have hall : ∀ᵐ y ∂μ, ∀ k, f k y ≤ g k y := ae_all_iff.mpr horder
  filter_upwards [hboth, hall] with y hy hord
  exact le_of_tendsto_of_tendsto hy.1 hy.2 (Eventually.of_forall fun k => hord (σ (τ k)))


theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_value_maps_unique {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P1 P2 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolValueMapType d)
    (h1 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolValueSections d P1) (h2 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolValueSections d P2)
    (u : d.X) : P1 u = P2 u := by
  let _ : SFinite (PParabolic.FunctionSpaces.spatialMeasure d.D) := by
    change SFinite (volume.restrict d.D)
    infer_instance
  let _ : SFinite (PParabolic.FunctionSpaces.timeMeasure d.T) := by
    change SFinite (volume.restrict (Set.Ioo (0 : ℝ) d.T))
    infer_instance
  have hsec : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      P1 u (x,t) = P2 u (x,t) := by
    filter_upwards [h1.holds u, h2.holds u] with t ht1 ht2
    filter_upwards [ht1, ht2] with x hx1 hx2
    exact hx1.trans hx2.symm
  have hm : MeasurableSet {y : PParabolic.Space n × ℝ | P1 u y = P2 u y} :=
    (Lp.stronglyMeasurable (P1 u)).measurableSet_eq_fun (Lp.stronglyMeasurable (P2 u))
  apply Lp.ext
  exact (Measure.ae_prod_iff_ae_ae hm).mpr ((Measure.ae_ae_comm hm).mpr hsec)

private theorem c28_gradient_maps_unique {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (G1 G2 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientMapType d)
    (h1 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientSections d G1) (h2 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientSections d G2)
    (u : d.X) : G1 u = G2 u := by
  let _ : SFinite (PParabolic.FunctionSpaces.spatialMeasure d.D) := by
    change SFinite (volume.restrict d.D)
    infer_instance
  let _ : SFinite (PParabolic.FunctionSpaces.timeMeasure d.T) := by
    change SFinite (volume.restrict (Set.Ioo (0 : ℝ) d.T))
    infer_instance
  have hsec : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      G1 u (x,t) = G2 u (x,t) := by
    filter_upwards [h1.holds u, h2.holds u] with t ht1 ht2
    filter_upwards [ht1, ht2] with x hx1 hx2
    exact hx1.trans hx2.symm
  have hm : MeasurableSet {y : PParabolic.Space n × ℝ | G1 u y = G2 u y} :=
    (Lp.stronglyMeasurable (G1 u)).measurableSet_eq_fun (Lp.stronglyMeasurable (G2 u))
  apply Lp.ext
  exact (Measure.ae_prod_iff_ae_ae hm).mpr ((Measure.ae_ae_comm hm).mpr hsec)

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_value_tendsto_of_varying_gradient {n : ℕ} {p : PParabolic.Exponent}
    {ι : Type*} (l : Filter ι) (d : PParabolic.ShiftedObstacleData n p)
    (P : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolValueMapType d) (hP : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolValueSections d P)
    (G : ι → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientMapType d) (G0 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientMapType d)
    (hG : ∀ k, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientSections d (G k))
    (hG0 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientSections d G0) (u : ι → d.X) (v : d.X)
    (hg : Tendsto (fun k => G k (u k)) l (𝓝 (G0 v))) :
    Tendsto (fun k => P (u k)) l (𝓝 (P v)) := by
  have hfixed : Tendsto (fun k => G0 (u k)) l (𝓝 (G0 v)) := by
    have hfun : (fun k => G0 (u k)) = (fun k => G k (u k)) := by
      funext k
      exact (Wiener.Resolutivity.Obstacle.c28_gradient_maps_unique d (G k) G0 (hG k) hG0 (u k)).symm
    exact Eq.mp (congrArg (fun f : ι → Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =>
      Tendsto f l (𝓝 (G0 v))) hfun.symm) hg
  exact Wiener.Resolutivity.Obstacle.c28_value_tendsto_of_gradient l d P G0 hP hG0 u v hfixed

end Wiener.Resolutivity.Obstacle
end
