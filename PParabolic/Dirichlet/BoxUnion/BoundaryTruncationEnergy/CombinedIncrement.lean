/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- The sum argument combines the two graph increments. -/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.GraphIncrement
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open MeasureTheory Set Wiener.Evolution
open scoped ENNReal Topology ContDiff
namespace Wiener.Resolutivity.Dirichlet
open Filter
@[instance_reducible] private noncomputable def sourceMixedGraph_dual_normedSpace_d_d36_combined_increment {n : ℕ} (p : PParabolic.Exponent)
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

local instance _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySumDualNormedSpace {n : ℕ} (p : PParabolic.Exponent)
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

private theorem source_orderedLift_parent_integral_apply
    {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ} (p : PParabolic.Exponent)
    (hD : IsOpen D)
    (f : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (μ : Measure (PParabolic.FunctionSpaces.Evolution.Time a b)) (hf : Integrable f μ)
    (v : PParabolic.MixedGraph p hD) :
    ((@MeasureTheory.integral (PParabolic.FunctionSpaces.Evolution.Time a b)
       (StrongDual ℝ (PParabolic.MixedGraph p hD))
       (inferInstance : NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)))
       (sourceMixedGraph_dual_normedSpace_d_d36_combined_increment p hD)
       (inferInstance : MeasurableSpace (PParabolic.FunctionSpaces.Evolution.Time a b)) μ f) v) =
      ∫ t, f t v ∂μ := by
  exact @ContinuousLinearMap.integral_apply (PParabolic.FunctionSpaces.Evolution.Time a b) ℝ
    (inferInstance : MeasurableSpace (PParabolic.FunctionSpaces.Evolution.Time a b)) μ ℝ
    (inferInstance : RCLike ℝ)
    (inferInstance : NormedAddCommGroup ℝ)
    (inferInstance : NormedSpace ℝ ℝ)
    (inferInstance : NormedSpace ℝ ℝ)
    (PParabolic.MixedGraph p hD)
    (inferInstance : NormedAddCommGroup (PParabolic.MixedGraph p hD))
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD)
    f hf v

private theorem source_orderedLift_parent_Ld_memLp
    {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ} (p : PParabolic.Exponent)
    (Ld : PParabolic.FunctionSpaces.Evolution.HPath D a b) :
    MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => Ld.interior t) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
  have hLdsm : AEStronglyMeasurable (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => Ld.interior t)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := Ld.continuous_interior.aestronglyMeasurable
  let Cld : ℝ := ‖Ld‖
  have hLdBound : ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time a b
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ‖Ld.interior t‖ ≤ Cld := by
    filter_upwards with t
    change ‖Ld (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖ ≤ ‖Ld‖
    exact ContinuousMap.norm_coe_le_norm Ld (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
  exact MemLp.of_bound hLdsm Cld hLdBound

private theorem source_orderedLift_parent_adjoint_contraction
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (h : PParabolic.FunctionSpaces.ValueLp D) : ‖PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD h‖ ≤ ‖h‖ := by
  have hpoint : ∀ v : PParabolic.MixedGraph p hD,
      ‖inner ℝ h (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v)‖ ≤ ‖h‖ * ‖v‖ := by
    intro v
    calc
      ‖inner ℝ h (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v)‖ ≤
          ‖h‖ * ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v‖ := norm_inner_le_norm _ _
      _ ≤ ‖h‖ * ‖v‖ := by
        rw [PParabolic.FunctionSpaces.Internal.sourceMixedGraph_norm]
        exact mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_left (norm_nonneg _)) (norm_nonneg _)
  exact @ContinuousLinearMap.opNorm_le_bound ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : SeminormedAddCommGroup (PParabolic.MixedGraph p hD))
    (inferInstance : SeminormedAddCommGroup ℝ)
    (inferInstance : NontriviallyNormedField ℝ)
    (inferInstance : NontriviallyNormedField ℝ)
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD)
    (inferInstance : NormedSpace ℝ ℝ)
    (RingHom.id ℝ) (PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD h) ‖h‖ (norm_nonneg h) hpoint

private theorem source_orderedLift_parent_lift_dual_memLp
    {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ} (p : PParabolic.Exponent)
    (hD : IsOpen D) (Ld : PParabolic.FunctionSpaces.Evolution.HPath D a b) :
    MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (Ld.interior t))
      p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
  let A : PParabolic.FunctionSpaces.ValueLp D →L[ℝ] StrongDual ℝ (PParabolic.MixedGraph p hD) :=
    PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD
  have hLdsm : AEStronglyMeasurable (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => Ld.interior t)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := Ld.continuous_interior.aestronglyMeasurable
  have hsm : AEStronglyMeasurable
      (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => A (Ld.interior t))
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    A.continuous.comp_aestronglyMeasurable hLdsm
  have hbound : ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time a b ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      ‖A (Ld.interior t)‖ ≤ ‖Ld‖ := by
    filter_upwards with t
    calc
      ‖A (Ld.interior t)‖ ≤ ‖Ld.interior t‖ := by
        simpa only [A] using source_orderedLift_parent_adjoint_contraction p hD
          (Ld.interior t)
      _ ≤ ‖Ld‖ := ContinuousMap.norm_coe_le_norm Ld (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
  exact MemLp.of_bound hsm ‖Ld‖ hbound

private theorem source_orderedLift_parent_lift_inner_increment
    {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (p : PParabolic.Exponent) (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (L Ld : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (G : PParabolic.Space n × ℝ → ℝ) (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (hGc : HasCompactSupport G)
    (hGnear : ∀ z ∈ closure D ×ˢ Icc a b, G =ᶠ[𝓝 z] F.toFun)
    (hL : ∀ r : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
      (L r : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D]
        (fun x => F.toFun (x,r.val)))
    (hLd : ∀ r : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
      (Ld r : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D]
        (fun x => (fderiv ℝ F.toFun (x,r.val)) ((0 : PParabolic.Space n),(1 : ℝ)))) :
    ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, s.val ≤ t.val →
      ∀ v : PParabolic.MixedGraph p hD,
        inner ℝ (L t - L s) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) =
          ∫ τ, inner ℝ (Ld.interior τ) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v)
            ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  intro s t hst
  exact PParabolic.Existence.Internal.Resolutivity.Dirichlet.orderedLift_timeDerivative_dual_increment
    hD hDb p F L Ld G hG hGc hGnear hL hLd s t hst

private theorem source_orderedLift_parent_inner_dual_increment
    {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ} (p : PParabolic.Exponent)
    (hD : IsOpen D)
    (hAdj : ∀ (q : PParabolic.FunctionSpaces.ValueLp D) (v : PParabolic.MixedGraph p hD),
      PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD q v = inner ℝ q (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v))
    (L Ld : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (hinc : ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, s.val ≤ t.val →
      ∀ v : PParabolic.MixedGraph p hD,
        inner ℝ (L t - L s) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) =
          ∫ τ, inner ℝ (Ld.interior τ) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v)
            ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) :
    ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, s.val ≤ t.val →
      ∀ v : PParabolic.MixedGraph p hD,
        (PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (L t) - PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (L s)) v =
          ∫ τ, PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (Ld.interior τ) v
            ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  intro s t hst v
  calc
    (PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (L t) - PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (L s)) v =
        PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (L t - L s) v := by
          exact congrArg (fun d : StrongDual ℝ (PParabolic.MixedGraph p hD) => d v)
            ((PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD).map_sub (L t) (L s)).symm
    _ =
        inner ℝ (L t - L s) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) := by
          exact (hAdj (L t - L s) v)
    _ = ∫ τ, inner ℝ (Ld.interior τ) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v)
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := hinc s t hst v
    _ = ∫ τ, PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (Ld.interior τ) v
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
        apply integral_congr_ae
        filter_upwards with τ
        exact (hAdj (Ld.interior τ) v).symm

private theorem source_orderedLift_parent_lift_scalar_increment
    {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (p : PParabolic.Exponent) (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (L Ld : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (G : PParabolic.Space n × ℝ → ℝ) (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (hGc : HasCompactSupport G)
    (hGnear : ∀ z ∈ closure D ×ˢ Icc a b, G =ᶠ[𝓝 z] F.toFun)
    (hL : ∀ r : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
      (L r : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D]
        (fun x => F.toFun (x,r.val)))
    (hLd : ∀ r : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
      (Ld r : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D]
        (fun x => (fderiv ℝ F.toFun (x,r.val)) ((0 : PParabolic.Space n),(1 : ℝ)))) :
    ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, s.val ≤ t.val →
      ∀ v : PParabolic.MixedGraph p hD,
        (PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (L t) - PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (L s)) v =
          ∫ τ, PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (Ld.interior τ) v
            ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  have hAdj : ∀ (q : PParabolic.FunctionSpaces.ValueLp D) (v : PParabolic.MixedGraph p hD),
      PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD q v = inner ℝ q (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) := by
    intro q v
    rfl
  have hinc := source_orderedLift_parent_lift_inner_increment
    hD hDb p F L Ld G hG hGc hGnear hL hLd
  exact source_orderedLift_parent_inner_dual_increment p hD hAdj L Ld hinc

private theorem source_orderedLift_parent_dual_eval_continuous
    {n : ℕ} {D : Set (PParabolic.Space n)} (p : PParabolic.Exponent) (hD : IsOpen D)
    (v : PParabolic.MixedGraph p hD) :
    Continuous (fun d : StrongDual ℝ (PParabolic.MixedGraph p hD) => d v) := by
  let _ : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
    PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
  let ev : StrongDual ℝ (PParabolic.MixedGraph p hD) →L[ℝ] ℝ :=
    @ContinuousLinearMap.apply ℝ (PParabolic.MixedGraph p hD) ℝ
      (inferInstance : SeminormedAddCommGroup (PParabolic.MixedGraph p hD))
      (inferInstance : SeminormedAddCommGroup ℝ)
      (inferInstance : NontriviallyNormedField ℝ)
      (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD)
      (inferInstance : NormedSpace ℝ ℝ) v
  change Continuous (fun d => ev d)
  exact ev.continuous

private theorem source_orderedLift_parent_dual_eval_integrable
    {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ} (p : PParabolic.Exponent)
    (hD : IsOpen D)
    (f : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hf : MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (v : PParabolic.MixedGraph p hD) :
    Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => f t v)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
  have hsm : AEStronglyMeasurable (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => f t v)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    (source_orderedLift_parent_dual_eval_continuous p hD v).comp_aestronglyMeasurable hf.1
  have hmem : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => f t v) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
    apply (hf.norm.const_mul (‖v‖₊ : ℝ)).of_le hsm
    filter_upwards with t
    calc
      ‖f t v‖ ≤ ‖f t‖ * ‖v‖ := by
        exact @ContinuousLinearMap.le_opNorm ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
          (inferInstance : SeminormedAddCommGroup (PParabolic.MixedGraph p hD))
          (inferInstance : SeminormedAddCommGroup ℝ)
          (inferInstance : NontriviallyNormedField ℝ)
          (inferInstance : NontriviallyNormedField ℝ)
          (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD)
          (inferInstance : NormedSpace ℝ ℝ) (RingHom.id ℝ)
          (inferInstance : RingHomIsometric (RingHom.id ℝ)) (f t) v
      _ = (‖v‖₊ : ℝ) * ‖f t‖ := by rw [coe_nnnorm]; ring
      _ = ‖(‖v‖₊ : ℝ) * ‖f t‖‖ := by
        symm
        exact Real.norm_of_nonneg (mul_nonneg (NNReal.coe_nonneg _) (norm_nonneg _))
  exact hmem.integrable p.dual.q_one_lt.le

private theorem source_orderedLift_parent_dual_eval_slice_integrable
    {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ} (p : PParabolic.Exponent)
    (hD : IsOpen D)
    (f : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hf : MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b) (v : PParabolic.MixedGraph p hD) :
    Integrable (fun τ : PParabolic.FunctionSpaces.Evolution.Time a b => f τ v)
      (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) := by
  rw [PParabolic.FunctionSpaces.Evolution.timeSliceMeasure]
  exact (source_orderedLift_parent_dual_eval_integrable p hD f hf v).mono_measure
    Measure.restrict_le_self

private theorem source_orderedLift_parent_sum_adjoint_at
    {n : ℕ} {D : Set (PParabolic.Space n)} (p : PParabolic.Exponent) (hD : IsOpen D)
    (x₀ x₁ y₀ y₁ : PParabolic.FunctionSpaces.ValueLp D) (v : PParabolic.MixedGraph p hD) :
    let A : PParabolic.FunctionSpaces.ValueLp D →L[ℝ] StrongDual ℝ (PParabolic.MixedGraph p hD) :=
      PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD
    (A (x₁+y₁) - A (x₀+y₀)) v =
        (A x₁ - A x₀) v + (A y₁ - A y₀) v := by
  let A : PParabolic.FunctionSpaces.ValueLp D →L[ℝ] StrongDual ℝ (PParabolic.MixedGraph p hD) :=
    PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD
  have h₁ := A.map_add x₁ y₁
  have h₀ := A.map_add x₀ y₀
  have h₁v := congrArg (fun d : StrongDual ℝ (PParabolic.MixedGraph p hD) => d v) h₁
  have h₀v := congrArg (fun d : StrongDual ℝ (PParabolic.MixedGraph p hD) => d v) h₀
  change A (x₁+y₁) v - A (x₀+y₀) v = _
  calc
    A (x₁+y₁) v - A (x₀+y₀) v =
        (A x₁ v + A y₁ v) - (A x₀ v + A y₀ v) :=
          congrArg₂ (fun q r : ℝ => q - r) h₁v h₀v
    _ = (A x₁ v - A x₀ v) + (A y₁ v - A y₀ v) := by ring

private theorem source_orderedLift_parent_sum_increment_at
    {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ} (p : PParabolic.Exponent)
    (hD : IsOpen D)
    (f fLift : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hf : MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hfLift : MemLp fLift p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (U L : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (hUinc : ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, s.val ≤ t.val →
      ∀ v : PParabolic.MixedGraph p hD,
        (PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (U t) - PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (U s)) v =
          ∫ τ, f τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t)
    (hLinc : ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, s.val ≤ t.val →
      ∀ v : PParabolic.MixedGraph p hD,
        (PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (L t) - PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (L s)) v =
          ∫ τ, fLift τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t)
    (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b) (hst : s.val ≤ t.val)
    (v : PParabolic.MixedGraph p hD) :
    (PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD ((U+L) t) - PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD ((U+L) s)) v =
      ∫ τ, (f τ + fLift τ) v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  have hfdual := hUinc s t hst v
  have hLdual := hLinc s t hst v
  have hGint := source_orderedLift_parent_dual_eval_slice_integrable p hD fLift hfLift s t v
  have hfint := source_orderedLift_parent_dual_eval_slice_integrable p hD f hf s t v
  calc
    (PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD ((U+L) t) -
        PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD ((U+L) s)) v =
        (PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (U t) - PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (U s)) v +
          (PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (L t) - PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (L s)) v := by
            change (PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (U t + L t) -
              PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (U s + L s)) v = _
            exact source_orderedLift_parent_sum_adjoint_at p hD
              (U s) (U t) (L s) (L t) v
    _ = (∫ τ, f τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) +
          ∫ τ, fLift τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t :=
        congrArg₂ (fun x y : ℝ => x + y) hfdual hLdual
    _ = ∫ τ, (f τ + fLift τ) v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
          rw [← integral_add hfint hGint]
          rfl

private theorem source_orderedLift_parent_sum_aestronglyMeasurable
    {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ} (p : PParabolic.Exponent) {hD : IsOpen D}
    (f fLift : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hf : AEStronglyMeasurable f (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hfLift : AEStronglyMeasurable fLift (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :
    AEStronglyMeasurable (f + fLift) (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
  AEStronglyMeasurable.add hf hfLift

private theorem source_orderedLift_parent_sum_memLp
    {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ} (p : PParabolic.Exponent)
    (q : ℝ≥0∞) (hD : IsOpen D)
    (f fLift : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hf : MemLp f q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hfLift : MemLp fLift q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :
    MemLp (f + fLift) q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
  @MeasureTheory.MemLp.add (PParabolic.FunctionSpaces.Evolution.Time a b)
    (StrongDual ℝ (PParabolic.MixedGraph p hD))
    (inferInstance : MeasurableSpace (PParabolic.FunctionSpaces.Evolution.Time a b))
    (inferInstance : TopologicalSpace (StrongDual ℝ (PParabolic.MixedGraph p hD)))
    (inferInstance : ESeminormedAddMonoid (StrongDual ℝ (PParabolic.MixedGraph p hD)))
    q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) f fLift
    (inferInstance : ContinuousAdd (StrongDual ℝ (PParabolic.MixedGraph p hD))) hf hfLift

private theorem source_orderedLift_parent_sum_increment
    {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ} (p : PParabolic.Exponent)
    (hD : IsOpen D)
    (f : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hf : MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (fLift : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hfLift : MemLp fLift p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (U L : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (hUinc : ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, s.val ≤ t.val →
      ∀ v : PParabolic.MixedGraph p hD,
        (PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (U t) - PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (U s)) v =
          ∫ τ, f τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t)
    (hLinc : ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, s.val ≤ t.val →
      ∀ v : PParabolic.MixedGraph p hD,
        (PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (L t) - PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (L s)) v =
          ∫ τ, fLift τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) :
    MemLp (f + fLift) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, s.val ≤ t.val →
        ∀ v : PParabolic.MixedGraph p hD,
          (PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD ((U+L) t) -
            PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD ((U+L) s)) v =
            ∫ τ, (f τ + fLift τ) v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  refine ⟨source_orderedLift_parent_sum_memLp p p.dual.q hD f fLift hf hfLift, ?_⟩
  intro s t hst v
  exact source_orderedLift_parent_sum_increment_at
    p hD f fLift hf hfLift U L hUinc hLinc s t hst v


/-- The graph derivative and the ordinary derivative of the fixed lift
combine into the increment for their sum. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_entropy_combined_increment
    {n : ℕ} {D : Set (PParabolic.Space n)} (hn : 1 ≤ n)
    (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a T : ℝ} (hT : 0 < T) (p : PParabolic.Exponent)
    (u : PParabolic.FunctionSpaces.Evolution.Time a (a+T) → PParabolic.MixedGraph p hD)
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)))
    (U : PParabolic.FunctionSpaces.Evolution.HPath D a (a+T))
    (hUrep : (fun t : PParabolic.FunctionSpaces.Evolution.Time a (a+T) => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t)) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)] U.interior)
    (f0 : PParabolic.FunctionSpaces.Evolution.Time 0 T → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hf0 : MemLp f0 p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (hweak : ∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a (a+T) →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+T),
        f0 (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a t) v * φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+T),
          inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t)) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)))
    (F : PParabolic.Existence.Replacement.SmoothLifting D a (a+T))
    (L Ld : PParabolic.FunctionSpaces.Evolution.HPath D a (a+T))
    (G : PParabolic.Space n × ℝ → ℝ) (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (hcG : HasCompactSupport G)
    (hnear : ∀ z ∈ closure D ×ˢ Icc a (a+T), G =ᶠ[𝓝 z] F.toFun)
    (hL : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+T),
      (L t : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] fun x => F.toFun (x,t.val))
    (hLd : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+T),
      (Ld t : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D]
        fun x => (fderiv ℝ F.toFun (x,t.val)) ((0 : PParabolic.Space n),(1 : ℝ))) :
    let f : PParabolic.FunctionSpaces.Evolution.Time a (a+T) → StrongDual ℝ (PParabolic.MixedGraph p hD) := fun t =>
      f0 (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a t) + PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (Ld.interior t)
    MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)) ∧
    ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+T), s.val ≤ t.val → ∀ v : PParabolic.MixedGraph p hD,
      (PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD ((U+L) t) - PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD ((U+L) s)) v =
        ∫ τ, f τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  let f : PParabolic.FunctionSpaces.Evolution.Time a (a+T) → StrongDual ℝ (PParabolic.MixedGraph p hD) :=
    fun t => f0 (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a t)
  let g : PParabolic.FunctionSpaces.Evolution.Time a (a+T) → StrongDual ℝ (PParabolic.MixedGraph p hD) :=
    fun t => PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (Ld.interior t)
  have hf : MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)) :=
    PParabolic.Equation.Internal.Reception.TimeTranslation.memLp_unshiftTime a hf0
  have hg : MemLp g p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)) :=
    Wiener.Resolutivity.Dirichlet.source_orderedLift_parent_lift_dual_memLp p hD Ld
  have hU := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_entropy_graph_increment_shifted hn hD hDb hT p u hu U hUrep f0 hf0 hweak
  have hLg := Wiener.Resolutivity.Dirichlet.source_orderedLift_parent_lift_scalar_increment hD hDb p F L Ld G hG hcG hnear hL hLd
  exact Wiener.Resolutivity.Dirichlet.source_orderedLift_parent_sum_increment p hD f hf g hg U L hU hLg

end Wiener.Resolutivity.Dirichlet
end
