/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.ParabolicSobolev.Gelfand
public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
public import PParabolic.Analysis.ConjugateExponent
public import PParabolic.Equation.ExplicitSolutions.TimeKink
import Mathlib.Analysis.Calculus.Deriv.Abs
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet


@[expose] public section
noncomputable section
open Wiener MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.Resolutivity.Dirichlet

private theorem source_integral_inner_one {n : ℕ} {D : Set (PParabolic.Space n)}
    (hDb : Bornology.IsBounded D) (v : PParabolic.FunctionSpaces.ValueLp D) :
    let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
    let hone : MemLp (fun _ : PParabolic.Space n => (1:ℝ)) 2 (PParabolic.FunctionSpaces.spatialMeasure D) := memLp_const 1
    inner ℝ (hone.toLp (fun _ => 1)) v = ∫ x, v x ∂PParabolic.FunctionSpaces.spatialMeasure D := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  have hone : MemLp (fun _ : PParabolic.Space n => (1:ℝ)) 2 (PParabolic.FunctionSpaces.spatialMeasure D) := memLp_const 1
  change inner ℝ (hone.toLp (fun _ => 1)) v = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hone.coeFn_toLp] with x hx
  simp only [hx, RCLike.inner_apply, conj_trivial, mul_one]

/-- A bounded measurable scalar time derivative defines the literal source
V* functional obtained by integrating the graph value over the domain. -/
private theorem source_scalar_time_derivative_dual {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (a b : ℝ) (g : PParabolic.FunctionSpaces.Evolution.Time a b → ℝ)
    (hg : AEStronglyMeasurable g (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (C : ℝ) (hC : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ‖g t‖ ≤ C) :
    ∃ e : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD),
      MemLp e p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      ∀ t : PParabolic.FunctionSpaces.Evolution.Time a b, ∀ v : PParabolic.MixedGraph p hD,
        e t v = g t * ∫ x, PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v x ∂PParabolic.FunctionSpaces.spatialMeasure D := by
  let _ : NormedAddCommGroup (PParabolic.MixedGraph p hD) := inferInstance
  let _ : NormedSpace ℝ (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
  let _ : NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
    exact @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
      (inferInstance : NormedAddCommGroup (PParabolic.MixedGraph p hD))
      inferInstance inferInstance inferInstance
      (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ) inferInstance
  let _ : NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
    exact @ContinuousLinearMap.toNormedSpace ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
      (inferInstance : SeminormedAddCommGroup (PParabolic.MixedGraph p hD))
      inferInstance inferInstance inferInstance
      (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ) inferInstance
      ℝ inferInstance inferInstance inferInstance
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  have hone : MemLp (fun _ : PParabolic.Space n => (1:ℝ)) 2 (PParabolic.FunctionSpaces.spatialMeasure D) := memLp_const 1
  let oneH : PParabolic.FunctionSpaces.ValueLp D := hone.toLp (fun _ => 1)
  let J : StrongDual ℝ (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD oneH
  have hgm : MemLp g p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := MemLp.of_bound hg C hC
  let T : ℝ →L[ℝ] StrongDual ℝ (PParabolic.MixedGraph p hD) := ContinuousLinearMap.toSpanSingleton ℝ J
  refine ⟨fun t => g t • J, ?_, ?_⟩
  · have hsm := T.continuous.comp_aestronglyMeasurable hg
    have hsm' : AEStronglyMeasurable (fun t => g t • J) (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := hsm
    apply MemLp.of_bound hsm' (C*‖J‖)
    filter_upwards [hC] with t ht
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)
  · intro t v
    change g t * inner ℝ oneH (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) = _
    rw [source_integral_inner_one hDb (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v)]

/-- The exact a.e. derivative of the lateral absolute-time profile. -/
private theorem lateral_absolute_time_derivative_ae (t₀ L : ℝ) :
    ∀ᵐ t ∂(volume : Measure ℝ),
      deriv (fun r : ℝ => L * |r-t₀|) t = if t < t₀ then -L else L := by
  have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ t₀ := by simp [ae_iff, measure_singleton]
  filter_upwards [hne] with t ht
  by_cases hlt : t < t₀
  · have harg : t-t₀ < 0 := by linarith
    have hshift : HasDerivAt (fun r : ℝ => r-t₀) 1 t := by
      simpa using (hasDerivAt_id t).sub_const t₀
    have habs : HasDerivAt (fun r : ℝ => |r-t₀|) (-1) t := by
      have hcomp := (hasDerivAt_abs_neg harg).comp t hshift
      have heq : (fun r : ℝ => |r-t₀|) =ᶠ[𝓝 t]
          ((fun x : ℝ => |x|) ∘ fun r => r-t₀) := Eventually.of_forall (fun _ => rfl)
      simpa only [mul_one] using hcomp.congr_of_eventuallyEq heq
    simpa only [if_pos hlt] using (show deriv (fun r : ℝ => L*|r-t₀|) t = -L by
      simpa using (habs.const_mul L).deriv)
  · have hgt : t₀ < t := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm ht)
    have harg : 0 < t-t₀ := by linarith
    have hshift : HasDerivAt (fun r : ℝ => r-t₀) 1 t := by
      simpa using (hasDerivAt_id t).sub_const t₀
    have habs : HasDerivAt (fun r : ℝ => |r-t₀|) 1 t := by
      have hcomp := (hasDerivAt_abs_pos harg).comp t hshift
      have heq : (fun r : ℝ => |r-t₀|) =ᶠ[𝓝 t]
          ((fun x : ℝ => |x|) ∘ fun r => r-t₀) := Eventually.of_forall (fun _ => rfl)
      simpa only [mul_one] using hcomp.congr_of_eventuallyEq heq
    simpa only [if_neg hlt] using (show deriv (fun r : ℝ => L*|r-t₀|) t = L by
      simpa using (habs.const_mul L).deriv)

/-- The affine bottom-time profile has its literal constant derivative. -/
private theorem bottom_affine_time_derivative (a L t : ℝ) :
    deriv (fun r : ℝ => L*(r-a)) t = L := by
  have h : HasDerivAt (fun r : ℝ => L*(r-a)) L t := by
    simpa using ((hasDerivAt_id t).sub_const a).const_mul L
  exact h.deriv

/-- A continuous scalar time profile and an L² spatial profile determine the
literal continuous L² lift, with its value fixed at every closed time. -/
theorem _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.separable_lift_hpath {n : ℕ} {D : Set (PParabolic.Space n)} (hDb : Bornology.IsBounded D)
    (a b : ℝ) (f : PParabolic.Space n → ℝ) (hf : MemLp f 2 (PParabolic.FunctionSpaces.spatialMeasure D))
    (g : ℝ → ℝ) (hg : Continuous g) :
    ∃ U : PParabolic.FunctionSpaces.Evolution.HPath D a b,
      ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
        (U t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => f x + g t.val := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  have hone : MemLp (fun _ : PParabolic.Space n => (1:ℝ)) 2 (PParabolic.FunctionSpaces.spatialMeasure D) := memLp_const 1
  let H : PParabolic.FunctionSpaces.ValueLp D := hf.toLp f
  let oneH : PParabolic.FunctionSpaces.ValueLp D := hone.toLp (fun _ => 1)
  let U : PParabolic.FunctionSpaces.Evolution.HPath D a b := ⟨fun t => H + g t.val • oneH,
    continuous_const.add ((hg.comp continuous_subtype_val).smul continuous_const)⟩
  refine ⟨U,?_⟩
  intro t
  change ((H + g t.val • oneH : PParabolic.FunctionSpaces.ValueLp D) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] _
  filter_upwards [Lp.coeFn_add H (g t.val • oneH), Lp.coeFn_smul (g t.val) oneH,
    hf.coeFn_toLp,hone.coeFn_toLp] with x hsum hmul hx h1
  rw [hsum]
  simp only [Pi.add_apply]
  rw [hmul]
  change H x + g t.val * oneH x = _
  change H x = f x at hx
  change oneH x = 1 at h1
  rw [hx,h1,mul_one]

/-- Continuous functions on the full space are L² on bounded source domains. -/
theorem _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.continuous_spatial_memLp_two {n : ℕ} {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) (f : PParabolic.Space n → ℝ) (hf : Continuous f) :
    MemLp f 2 (PParabolic.FunctionSpaces.spatialMeasure D) := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  obtain ⟨C,hC⟩ := hDb.isCompact_closure.bddAbove_image hf.norm.continuousOn
  apply MemLp.of_bound hf.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
  exact hC (mem_image_of_mem _ (subset_closure hx))

/-- Both actual barrier formulas have continuous L² representatives on the
closed time interval, with their values identified at every time. -/
private theorem barrier_lifts_hpaths {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) (a b : ℝ)
    (x₀ : PParabolic.Space n) (K L c ε A t₀ : ℝ) (B : PParabolic.Space n → ℝ)
    (hB : ContDiff ℝ (⊤ : ℕ∞) B) :
    ∃ Ub Ul : PParabolic.FunctionSpaces.Evolution.HPath D a b,
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
        (Ub t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          fun x => PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x₀ a K L (x,t.val)) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
        (Ul t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          fun x => PParabolic.Equation.Internal.Comparison.lateralTimeBarrier B c ε A L t₀ (x,t.val)) := by
  let fb : PParabolic.Space n → ℝ := fun x => K*PParabolic.spatialLength (x-x₀)^(p.val/(p.val-1))
  let fl : PParabolic.Space n → ℝ := fun x => c+ε+A*B x
  have hfb : Continuous fb := by
    have hb := PParabolic.Equation.Internal.Comparison.bottomPowerBarrier_contDiff p x₀ a K L
    have hi : Continuous (fun x : PParabolic.Space n => (x,a)) := continuous_id.prodMk continuous_const
    have hh := hb.continuous.comp hi
    simpa only [fb, Function.comp_def, PParabolic.Equation.Internal.Comparison.bottomPowerBarrier, sub_self, mul_zero, add_zero] using hh
  have hfl : Continuous fl := by
    dsimp [fl]
    exact (continuous_const.add continuous_const).add (continuous_const.mul hB.continuous)
  have hgb : Continuous (fun t : ℝ => L*(t-a)) :=
    continuous_const.mul (continuous_id.sub continuous_const)
  have hgl : Continuous (fun t : ℝ => L*|t-t₀|) :=
    continuous_const.mul (continuous_abs.comp (continuous_id.sub continuous_const))
  obtain ⟨Ub,hUb⟩ := PParabolic.Comparison.Internal.Resolutivity.Dirichlet.separable_lift_hpath hDb a b fb
    (PParabolic.Comparison.Internal.Resolutivity.Dirichlet.continuous_spatial_memLp_two hD hDb fb hfb) (fun t => L*(t-a)) hgb
  obtain ⟨Ul,hUl⟩ := PParabolic.Comparison.Internal.Resolutivity.Dirichlet.separable_lift_hpath hDb a b fl
    (PParabolic.Comparison.Internal.Resolutivity.Dirichlet.continuous_spatial_memLp_two hD hDb fl hfl) (fun t => L*|t-t₀|) hgl
  refine ⟨Ub,Ul,?_,?_⟩
  · intro t
    simpa only [fb, PParabolic.Equation.Internal.Comparison.bottomPowerBarrier] using hUb t
  · intro t
    simpa only [fl, PParabolic.Equation.Internal.Comparison.lateralTimeBarrier] using hUl t

section BarrierDual
variable {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
local instance _root_.PParabolic.Comparison.Internal.instDD23LiftDerivative7fb1f54f : NormedAddCommGroup (PParabolic.MixedGraph p hD) := inferInstance
local instance _root_.PParabolic.Comparison.Internal.instDD23LiftDerivativee9deeb0f : NormedSpace ℝ (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
local instance _root_.PParabolic.Comparison.Internal.instDD23LiftDerivative453c7194 : NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : NormedAddCommGroup (PParabolic.MixedGraph p hD))
    inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ) inferInstance
local instance _root_.PParabolic.Comparison.Internal.instDD23LiftDerivative1bbdf166 : NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedSpace ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : SeminormedAddCommGroup (PParabolic.MixedGraph p hD))
    inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ) inferInstance
    ℝ inferInstance inferInstance inferInstance

/-- The bottom affine derivative is the integration functional in V*. -/
theorem _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.bottom_time_derivative_dual_path (hDb : Bornology.IsBounded D)
    (a b K : ℝ) :
    (∀ t : ℝ, deriv (fun r : ℝ => K*(r-a)) t = K) ∧
    ∃ e : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD),
      MemLp e p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      ∀ t : PParabolic.FunctionSpaces.Evolution.Time a b, ∀ v : PParabolic.MixedGraph p hD,
        e t v = K * ∫ x, PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v x ∂PParabolic.FunctionSpaces.spatialMeasure D := by
  refine ⟨Wiener.Resolutivity.Dirichlet.bottom_affine_time_derivative a K, ?_⟩
  exact Wiener.Resolutivity.Dirichlet.source_scalar_time_derivative_dual p hD hDb a b (fun _ => K)
    aestronglyMeasurable_const ‖K‖ (Eventually.of_forall (fun _ => le_rfl))

/-- The lateral absolute-time derivative is the integration functional in V*. -/
theorem _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.lateral_time_derivative_dual_path (hDb : Bornology.IsBounded D)
    (a b t₀ L : ℝ) :
    (∀ᵐ t ∂(volume : Measure ℝ),
      deriv (fun r : ℝ => L*|r-t₀|) t = if t < t₀ then -L else L) ∧
    ∃ e : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD),
      MemLp e p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      ∀ t : PParabolic.FunctionSpaces.Evolution.Time a b, ∀ v : PParabolic.MixedGraph p hD,
        e t v = (if t.val < t₀ then -L else L) *
          ∫ x, PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v x ∂PParabolic.FunctionSpaces.spatialMeasure D := by
  have hlat : Measurable (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => if t.val < t₀ then -L else L) :=
    measurable_const.ite (measurableSet_lt measurable_subtype_coe measurable_const) measurable_const
  have hbound : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      ‖(if t.val < t₀ then -L else L)‖ ≤ |L| := by
    filter_upwards with t
    split_ifs <;> simp
  refine ⟨Wiener.Resolutivity.Dirichlet.lateral_absolute_time_derivative_ae t₀ L, ?_⟩
  exact Wiener.Resolutivity.Dirichlet.source_scalar_time_derivative_dual p hD hDb a b
    (fun t => if t.val < t₀ then -L else L) hlat.aestronglyMeasurable |L| hbound
end BarrierDual
end Wiener.Resolutivity.Dirichlet
end
