/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Existence.Resolutivity.Dirichlet.OrderedLiftComparison.EnergyObjects
public import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Resolutivity.Dirichlet.OrderedLiftComparison.EnergySolution
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet


/-! Integrability, distributional derivative algebra, and the literal smooth lift difference. -/

@[expose] public section

open MeasureTheory Set Filter Wiener Wiener.Evolution Wiener.Replacement
open scoped ENNReal Topology

noncomputable section

namespace Wiener.Resolutivity.Dirichlet
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2SourceMixedGraphStrongDualNormedSpace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) :=
  @ContinuousLinearMap.toNormedSpace ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : SeminormedAddCommGroup (PParabolic.MixedGraph p hD))
    (inferInstance : SeminormedAddCommGroup ℝ)
    (inferInstance : NontriviallyNormedField ℝ)
    (inferInstance : NontriviallyNormedField ℝ)
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD)
    (inferInstance : NormedSpace ℝ ℝ)
    (RingHom.id ℝ)
    (inferInstance : RingHomIsometric (RingHom.id ℝ))
    ℝ
    (inferInstance : NormedField ℝ)
    (inferInstance : NormedSpace ℝ ℝ)
    (inferInstance : SMulCommClass ℝ ℝ ℝ)

private theorem dd2_dual_eval_integrable
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    {a b : ℝ} (d : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) (v : PParabolic.MixedGraph p hD) :
    Integrable (fun t => d t v) (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
  let _ : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
    PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
  let ev : StrongDual ℝ (PParabolic.MixedGraph p hD) →L[ℝ] ℝ :=
    @ContinuousLinearMap.apply ℝ (PParabolic.MixedGraph p hD) ℝ
      (inferInstance : SeminormedAddCommGroup (PParabolic.MixedGraph p hD))
      (inferInstance : SeminormedAddCommGroup ℝ)
      (inferInstance : NontriviallyNormedField ℝ)
      (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD)
      (inferInstance : NormedSpace ℝ ℝ) v
  have heval : (fun t => d t v) = fun t => ev (d t) := rfl
  rw [heval]
  have hmem : MemLp (fun t => ev (d t)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
    have hmem' := @ContinuousLinearMap.comp_memLp'
      (PParabolic.FunctionSpaces.Evolution.Time a b) (StrongDual ℝ (PParabolic.MixedGraph p hD)) ℝ
      (inferInstance : MeasurableSpace (PParabolic.FunctionSpaces.Evolution.Time a b)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)
      (inferInstance : NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)))
      (inferInstance : NormedAddCommGroup ℝ) ℝ ℝ
      (inferInstance : NontriviallyNormedField ℝ)
      (inferInstance : NontriviallyNormedField ℝ)
      (inferInstance : NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)))
      (inferInstance : NormedSpace ℝ ℝ) (RingHom.id ℝ)
      (inferInstance : RingHomIsometric (RingHom.id ℝ)) ev d hd
    simpa only [Function.comp_def] using hmem'
  exact hmem.integrable p.dual.q_one_lt.le

private theorem dd2_dual_test_integrable
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    {a b : ℝ} (d : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) (v : PParabolic.MixedGraph p hD)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcφ : HasCompactSupport φ) :
    Integrable (fun t => d t v * φ t.val) (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
  have hdv := dd2_dual_eval_integrable p hD d hd v
  have hφc : Continuous (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => φ t.val) :=
    hφ.continuous.comp continuous_subtype_val
  have hφb : ∃ C : ℝ, ∀ t : PParabolic.FunctionSpaces.Evolution.Time a b, ‖φ t.val‖ ≤ max C 0 := by
    obtain ⟨C, hC⟩ := hφ.continuous.abs.bounded_above_of_compact_support hcφ.abs
    refine ⟨C, ?_⟩
    intro t
    exact (by simpa only [Real.norm_eq_abs, abs_abs] using
      (hC t.val).trans (le_max_left C 0))
  obtain ⟨C, hC⟩ := hφb
  exact hdv.mul_bdd hφc.aestronglyMeasurable (Eventually.of_forall hC)

private theorem dd2_path_test_integrable
    {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ}
    (W : PParabolic.FunctionSpaces.Evolution.HPath D a b) (v : PParabolic.FunctionSpaces.ValueLp D) (φ : ℝ → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time a b =>
      inner ℝ (W.interior t) v * deriv φ t.val) (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
  let f : PParabolic.FunctionSpaces.Evolution.ClosedTime a b → ℝ := fun t => inner ℝ (W t) v * deriv φ t.val
  have hf : Continuous f := by
    exact (W.continuous.inner continuous_const).mul
      ((hφ.continuous_deriv (by norm_num)).comp continuous_subtype_val)
  let fc : ContinuousMap (PParabolic.FunctionSpaces.Evolution.ClosedTime a b) ℝ := ⟨f, hf⟩
  have hmem : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => fc (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ⊤
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
    apply MemLp.of_bound (hf.comp (PParabolic.FunctionSpaces.Internal.Evolution.continuous_timeToClosed a b)).aestronglyMeasurable ‖fc‖
    filter_upwards [] with t
    exact ContinuousMap.norm_coe_le_norm fc (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
  have hmem1 : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => fc (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) 1
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := hmem.mono_exponent (by norm_num)
  have hEq : (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => fc (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) = fun t =>
      inner ℝ (W.interior t) v * deriv φ t.val := by
    funext t
    rfl
  rw [hEq] at hmem1
  exact hmem1.integrable le_rfl

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2_graphDerivative_sub
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    {a b : ℝ} (W₁ W₂ : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (d₁ d₂ : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hd₁ : MemLp d₁ p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hd₂ : MemLp d₂ p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (h₁ : PParabolic.Existence.Internal.Resolutivity.Dirichlet.HasDD2GraphDerivative p hD W₁ d₁)
    (h₂ : PParabolic.Existence.Internal.Resolutivity.Dirichlet.HasDD2GraphDerivative p hD W₂ d₂) :
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.HasDD2GraphDerivative p hD (W₁ - W₂) (d₁ - d₂) := by
  refine ⟨?_⟩
  intro v φ hφ hcφ hsupport
  have hL₁ := Wiener.Resolutivity.Dirichlet.dd2_path_test_integrable W₁ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) φ hφ
  have hL₂ := Wiener.Resolutivity.Dirichlet.dd2_path_test_integrable W₂ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) φ hφ
  have hR₁ := Wiener.Resolutivity.Dirichlet.dd2_dual_test_integrable p hD d₁ hd₁ v φ hφ hcφ
  have hR₂ := Wiener.Resolutivity.Dirichlet.dd2_dual_test_integrable p hD d₂ hd₂ v φ hφ hcφ
  have hL : (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
      inner ℝ ((W₁ - W₂).interior t) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
        inner ℝ (W₁.interior t) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) -
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
        inner ℝ (W₂.interior t) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
    calc
      _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
          (inner ℝ (W₁.interior t) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val) -
            (inner ℝ (W₂.interior t) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val)
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
        apply integral_congr_ae
        exact Eventually.of_forall fun t => by simp [PParabolic.FunctionSpaces.Evolution.HPath.interior, sub_mul, inner_sub_left]
      _ = _ := integral_sub hL₁ hL₂
  have hR : (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, (d₁ t - d₂ t) v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, d₁ t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) -
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, d₂ t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
    calc
      _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, (d₁ t v * φ t.val) - (d₂ t v * φ t.val)
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
        apply integral_congr_ae
        exact Eventually.of_forall fun t => by
          simp only [sub_apply, sub_mul]
      _ = _ := integral_sub hR₁ hR₂
  calc
    _ = (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
          inner ℝ (W₁.interior t) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) -
        ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
          inner ℝ (W₂.interior t) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := hL
    _ = -((∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, d₁ t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) -
          ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, d₂ t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
      have he₁ := h₁.test v φ hφ hcφ hsupport
      have he₂ := h₂.test v φ hφ hcφ hsupport
      linarith [he₁, he₂]
    _ = -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, (d₁ t - d₂ t) v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by rw [hR]

/-- The exact smooth lift difference and fixed shift. -/
def _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2DifferenceLift {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ}
    (F G : PParabolic.Existence.Replacement.SmoothLifting D a b) (k : ℝ) : PParabolic.Existence.Replacement.SmoothLifting D a b where
  toFun := fun z => F.toFun z - G.toFun z - k
  neighborhood := F.neighborhood ∩ G.neighborhood
  isOpen := F.isOpen.inter G.isOpen
  contains := by
    intro z hz
    exact ⟨F.contains hz, G.contains hz⟩
  smooth := by
    exact ((F.smooth.mono Set.inter_subset_left).sub
      (G.smooth.mono Set.inter_subset_right)).sub contDiffOn_const

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2DifferenceLift_timeDerivative
    {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ}
    (F G : PParabolic.Existence.Replacement.SmoothLifting D a b) (k : ℝ) (x : PParabolic.Space n)
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b) (hx : x ∈ D) :
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftTimeDerivative (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2DifferenceLift F G k) x t =
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftTimeDerivative F x t - PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftTimeDerivative G x t := by
  have hzF : (x, t.val) ∈ F.neighborhood :=
    F.contains ⟨subset_closure hx, t.property⟩
  have hzG : (x, t.val) ∈ G.neighborhood :=
    G.contains ⟨subset_closure hx, t.property⟩
  have hFt : DifferentiableAt ℝ F.toFun (x, t.val) :=
    (F.smooth.differentiableOn (by norm_num)).differentiableAt
      (F.isOpen.mem_nhds hzF)
  have hGt : DifferentiableAt ℝ G.toFun (x, t.val) :=
    (G.smooth.differentiableOn (by norm_num)).differentiableAt
      (G.isOpen.mem_nhds hzG)
  have hFG : DifferentiableAt ℝ (F.toFun - G.toFun) (x, t.val) := hFt.sub hGt
  simp only [PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftTimeDerivative, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2DifferenceLift]
  change (fderiv ℝ ((F.toFun - G.toFun) - fun _ : PParabolic.Space n × ℝ => k)
      (x, t.val)) (0, 1) = _
  rw [fderiv_sub hFG (differentiableAt_const k), fderiv_sub hFt hGt]
  simp

end Wiener.Resolutivity.Dirichlet

end
