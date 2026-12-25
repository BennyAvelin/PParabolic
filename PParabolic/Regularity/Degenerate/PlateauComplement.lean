/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.WeakTruncation
public import PParabolic.Equation.Weak.TraceFilter
public import PParabolic.Analysis.Geometry.EuclideanBall
import PParabolic.Equation.Evolution.TruncationDissipativity
import PParabolic.Equation.Weak.Basic.DownwardJump
import PParabolic.Equation.Weak.TruncatedEnergyOpen
import PParabolic.Existence.Rothe.Variational.GelfandEulerEstimate
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Degenerate
end Wiener.LocalEnergy.Degenerate

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Wiener.LocalEnergy.Degenerate

/-- Complementing the actual truncation, on the original OPEN cylinder.
The trace is expressed in extended L2 norm, so no undefined real integral
can masquerade as a zero right trace. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateau_complement_and_trace {n : ℕ} (p : PParabolic.Exponent)
    (R b s S : ℝ) (hR : 0 < R) (hb : 0 < b) (hsS : s < S)
    (v : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hv : PParabolic.IsWeakSupersolutionWith p
      ((PParabolic.euclideanBall (n := n) R) ×ˢ Ioo s S) v G)
    (hnonneg : ∀ᵐ y ∂volume.restrict
      ((PParabolic.euclideanBall (n := n) R) ×ˢ Ioo s S), 0 ≤ v y)
    (v0 : PParabolic.Space n → ℝ)
    (htrace : ∀ r : ℝ, 0 < r → r < R →
      Tendsto (fun t => eLpNorm (fun x => v (x,t)-v0 x) 2
        (volume.restrict ((PParabolic.euclideanBall (n := n) r))))
        (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s S) (𝓝 0))
    (htrace_order : ∀ r : ℝ, 0 < r → r < R →
      ∀ᵐ x ∂volume.restrict ((PParabolic.euclideanBall (n := n) r)), b ≤ v0 x) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p ((PParabolic.euclideanBall (n := n) R) ×ˢ Ioo s S)
      (fun y => b-min (v y) b) (fun y => -(if v y < b then G y else 0)) ∧
    (∀ phi : PParabolic.Analysis.smoothTestSubmodule ((PParabolic.euclideanBall (n := n) R) ×ˢ Ioo s S),
      (∀ y, 0 ≤ phi.val y) →
      (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun y => b-min (v y) b)
        (fun y => -(if v y < b then G y else 0)) phi.val y
        ∂volume.restrict ((PParabolic.euclideanBall (n := n) R) ×ˢ Ioo s S)) ≤ 0) ∧
    (∀ᵐ y ∂volume.restrict ((PParabolic.euclideanBall (n := n) R) ×ˢ Ioo s S),
      0 ≤ b-min (v y) b ∧ b-min (v y) b ≤ b) ∧
    ∀ r : ℝ, 0 < r → r < R →
      Tendsto (fun t => eLpNorm (fun x => b-min (v (x,t)) b) 2
        (volume.restrict ((PParabolic.euclideanBall (n := n) r))))
        (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s S) (𝓝 0) := by
  have _ := hR
  have _ := hsS
  have hU : IsOpen (PParabolic.euclideanBall (n := n) R ×ˢ Ioo s S) :=
    (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
  have hm := hv.min_const hU b
  have he : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (PParabolic.euclideanBall (n := n) R ×ˢ Ioo s S)
      (fun y => b-min (v y) b) (fun y => -(if v y < b then G y else 0)) := by
    refine ⟨aestronglyMeasurable_const.sub hm.1.1, hm.1.2.1.neg, ?_⟩
    intro D hD hc a c hac hDU
    have hE := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.neg_value_gradient (h := (hm.1.2.2 D hD hc a c hac hDU)))
    let : IsFiniteMeasure (volume.restrict D) :=
      isFiniteMeasure_restrict.mpr (hc.isBounded.subset subset_closure).measure_lt_top.ne
    let : IsFiniteMeasure (volume.restrict (Ioo a c)) :=
      isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
    let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c) := inferInstanceAs
      (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo a c))))
    refine ⟨?_, hE.gradient_memLp, ?_⟩
    · exact MemLp.ae_eq
        (Eventually.of_forall (fun y => (sub_eq_add_neg b (min (v y) b)).symm))
        ((memLp_const b).add hE.value_memLp)
    · filter_upwards [PParabolic.Analysis.Internal.ae_memLp_sections p hE.value_memLp,
        PParabolic.Analysis.Internal.ae_memLp_sections p hE.gradient_memLp, hE.weakGradient] with t ht hg hw
      have hh := PParabolic.FunctionSpaces.Internal.weakGradient_add_of_memLp hD p (memLp_const b) ht
        (fun _ => MemLp.zero) (fun i => hg.eval_piLp i)
        (PParabolic.Equation.Internal.LocalEnergy.Weak.weakGradient_const D b) hw
      simpa only [Pi.zero_apply, zero_add, sub_eq_add_neg] using hh
  refine ⟨he, ?_, ?_, ?_⟩
  · intro phi hphi
    have hpos := hm.2 phi hphi
    let : IsFiniteMeasure (volume.restrict (PParabolic.euclideanBall (n := n) R ×ˢ Ioo s S)) :=
      isFiniteMeasure_restrict.mpr
        ((PParabolic.Analysis.isBounded_euclideanBall R).prod (Metric.isBounded_Ioo s S)).measure_lt_top.ne
    have hd : Integrable (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi.val) (volume.restrict
        (PParabolic.euclideanBall (n := n) R ×ˢ Ioo s S)) :=
      ((PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative phi.property.1 phi.property.2.1 ∞ volume).restrict
        (PParabolic.euclideanBall (n := n) R ×ˢ Ioo s S)).integrable (by simp)
    have hz : (∫ y, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi.val y ∂volume.restrict
        (PParabolic.euclideanBall (n := n) R ×ˢ Ioo s S)) = 0 := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
      · exact PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.integral_testTimeDerivative_eq_zero
          (phi.property.1.of_le (by simp)) phi.property.2.1
      · intro y hy
        rw [PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative, fderiv_of_notMem_tsupport ℝ
          (fun ht => hy (phi.property.2.2 ht)), zero_apply]
    have heq : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun y => b-min (v y) b)
        (fun y => -(if v y < b then G y else 0)) phi.val =
        fun y => -PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun y => min (v y) b)
          (fun y => if v y < b then G y else 0) phi.val y -
          b*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi.val y := by
      funext y
      simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, PParabolic.Equation.Internal.Evolution.pFlux_neg, inner_neg_left]
      ring
    rw [heq]
    let f := fun y => -PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun y => min (v y) b)
      (fun y => if v y < b then G y else 0) phi.val y
    by_cases hi : Integrable f (volume.restrict (PParabolic.euclideanBall (n := n) R ×ˢ Ioo s S))
    · rw [integral_sub hi (hd.const_mul b), integral_neg,
        integral_const_mul, hz, mul_zero, sub_zero]
      exact neg_nonpos.mpr hpos
    · have hn : ¬ Integrable (fun y => f y - b*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi.val y)
          (volume.restrict (PParabolic.euclideanBall (n := n) R ×ˢ Ioo s S)) := by
        intro h
        apply hi
        apply (h.add (hd.const_mul b)).congr
        filter_upwards with y
        exact sub_add_cancel (f y) (b*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi.val y)
      rw [integral_undef hn]
  · filter_upwards [hnonneg] with y hy
    exact ⟨sub_nonneg.mpr (min_le_right _ _), sub_le_self _ (le_min hy hb.le)⟩
  · intro r hr hrR
    let D := PParabolic.euclideanBall (n := n) r
    have hQD : D ×ˢ Ioo s S ⊆ PParabolic.euclideanBall R ×ˢ Ioo s S :=
      fun z hz => ⟨(show PParabolic.spatialLength z.1 < r from hz.1).trans hrR, hz.2⟩
    have hjoint := (PParabolic.IsWeakSupersolutionWith.Internal.source_cylinder_measurable
      (hu := hv) hQD).1
    have hsections : ∀ᵐ t ∂volume.restrict (Ioo s S),
        AEStronglyMeasurable (fun x => v (x,t)) (volume.restrict D) := hjoint.prodMk_right
    have hnear : ∀ᶠ t in PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s S,
        AEStronglyMeasurable (fun x => v (x,t)) (volume.restrict D) := by
      apply Filter.eventually_inf.mpr
      refine ⟨Ioo s S, self_mem_nhdsWithin, _, (ae_restrict_iff' measurableSet_Ioo).mp hsections, ?_⟩
      intro t ht
      exact ht.2 ht.1
    have hbound : ∀ᶠ t in PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s S,
        eLpNorm (fun x => b-min (v (x,t)) b) 2
          (volume.restrict (PParabolic.euclideanBall (n := n) r)) ≤
        eLpNorm (fun x => v (x,t)-v0 x) 2
          (volume.restrict (PParabolic.euclideanBall (n := n) r)) := by
      filter_upwards [hnear] with t ht
      apply eLpNorm_mono_ae (aestronglyMeasurable_const.sub ((continuous_id.min continuous_const).comp_aestronglyMeasurable ht))
      filter_upwards [htrace_order r hr hrR] with x hx
      change |b - min (v (x,t)) b| ≤ |v (x,t) - v0 x|
      rw [abs_of_nonneg (sub_nonneg.mpr (min_le_right _ _))]
      rcases le_total (v (x,t)) b with hvb | hvb
      · rw [min_eq_left hvb]
        exact (show b-v (x,t) ≤ v0 x-v (x,t) by linarith).trans (by rw [← neg_sub]; exact neg_le_abs _)
      · simp only [min_eq_right hvb, sub_self, abs_nonneg]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (htrace r hr hrR) (Eventually.of_forall fun _ => bot_le) hbound
end Wiener.LocalEnergy.Degenerate
