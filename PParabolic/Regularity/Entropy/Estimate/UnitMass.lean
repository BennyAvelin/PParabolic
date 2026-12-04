/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Entropy.Estimate.SourceODE
public import PParabolic.Regularity.Entropy.Estimate.InitialTrace
public import PParabolic.Regularity.Entropy.Estimate.LocalGeometry
public import PParabolic.Regularity.Entropy.Calculus.ODE
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Entropy
end Wiener.LocalEnergy.Entropy
namespace Wiener.LocalEnergy.Entropy.Estimate
end Wiener.LocalEnergy.Entropy.Estimate


/-! The unit-scale singular mass estimate from literal local weak solution data. -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

namespace Wiener.LocalEnergy.Entropy.Estimate
open Evolution

/-- The full source unit-scale singular mass estimate. The constant is chosen
before every solution, finite height and initial datum. The conclusion uses the
constructed continuous local energy trace, with actual raw sharing on every
interior window. No energy witness, nonlinear test, balance or estimate is an
input. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.singular_mass_unit (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hp2 : p.val < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (V : PParabolic.Space n × ℝ → ℝ)
      (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (M : ℝ) (u0 : PParabolic.Space n → ℝ),
      PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p (PParabolic.euclideanBall 1) 0 1 V G → 0 ≤ M →
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 1) 0 1, |V y| ≤ M) →
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 1) 0 1, 0 ≤ V y) →
      Integrable u0 (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 1)) →
      Tendsto (fun t => eLpNorm (fun x => V (x,t)-u0 x) 1
        (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 1))) (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter 0 1) (𝓝 0) →
      ∃ P : C(PParabolic.FunctionSpaces.Evolution.Time 0 1, PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (31/32))),
        (∀ w : {ac : ℝ × ℝ // 0 < ac.1 ∧ ac.1 < ac.2 ∧ ac.2 < 1},
          ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure w.val.1 w.val.2,
            (P ⟨t.val, w.property.1.trans t.property.1,
              t.property.2.trans w.property.2.2⟩ : PParabolic.Space n → ℝ)
                =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (3/4))] fun x => V (x,t.val)) ∧
        ∀ t : PParabolic.FunctionSpaces.Evolution.Time 0 1, (∫ x in PParabolic.euclideanBall (3/4), P t x) ≤
          C*(1+∫ x in PParabolic.euclideanBall 1, u0 x) := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hpE : 2*(n:ℝ)/((n:ℝ)+2) < p.val := by
    apply lt_of_le_of_lt _ hp
    apply div_le_div_of_nonneg_left (by positivity) (by linarith only [hn0])
    linarith
  obtain ⟨η, K, hK, hη, hcη, hsη78, _, hη01, hη1, hgrad⟩ := PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.exists_unit_mass_cutoff n
  obtain ⟨ξ, hξ, hcξ, _, hsξ, hξ01, hplateau⟩ := PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.exists_entropy_auxiliary_cutoff hcη hsη78
  let U : Set (PParabolic.Space n) := PParabolic.euclideanBall (31/32)
  have hU : IsOpen U := PParabolic.Analysis.isOpen_euclideanBall _
  have hcU : IsCompact (closure U) := PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.isCompact_closure_euclideanBall n _
  have hUD : closure U ⊆ PParabolic.euclideanBall 1 := PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.closure_euclideanBall_subset (by norm_num)
  have hsubUD : U ⊆ PParabolic.euclideanBall 1 := subset_closure.trans hUD
  have hsη : tsupport η ⊆ U := by
    intro x hx
    exact lt_trans (show PParabolic.spatialLength x < (7/8 : ℝ) from hsη78 hx) (by norm_num)
  have hsubAU : PParabolic.euclideanBall (n := n) (3/4) ⊆ U := by
    intro x hx
    exact lt_trans (show PParabolic.spatialLength x < (3/4 : ℝ) from hx) (by norm_num)
  have hA : MeasurableSet (PParabolic.euclideanBall (n := n) (3/4)) :=
    (PParabolic.Analysis.isOpen_euclideanBall _).measurableSet
  have : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure U) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Analysis.isBounded_euclideanBall _).measure_lt_top.ne
  have he := PParabolic.Regularity.Internal.LocalEnergy.Entropy.epsilon_pos p.one_lt hp2
  have ha := PParabolic.Regularity.Internal.LocalEnergy.Entropy.alpha_mem_Ioo p.one_lt hp2
  obtain ⟨C₀, D₀, hC₀, hD₀, hproduce⟩ := PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.exists_source_entropy_ode_constants hn p hpE hp2
    U hU hcU hUD η hη hcη hsη hη01 hK hgrad ξ hξ hcξ hsξ hξ01 hplateau
  obtain ⟨L, hL, hmass⟩ := PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.exists_actual_entropy_mass_constant (μ := PParabolic.FunctionSpaces.spatialMeasure U) he
  let B : ℝ := (1-PParabolic.Regularity.Internal.LocalEnergy.Entropy.alpha p.val)*D₀
  let F : ℝ := (1+B)^(1/(1-PParabolic.Regularity.Internal.LocalEnergy.Entropy.alpha p.val))*C₀
  let A : ℝ := L*(volume (PParabolic.euclideanBall (n := n) (3/4))).toReal
  have hB : 0 ≤ B := mul_nonneg (sub_pos.mpr ha.2).le hD₀
  have hF : 0 < F := mul_pos (Real.rpow_pos_of_pos (by linarith only [hB]) _)
    (lt_of_lt_of_le zero_lt_one hC₀)
  have hA0 : 0 ≤ A := mul_nonneg hL ENNReal.toReal_nonneg
  refine ⟨2*F+A, by positivity, ?_⟩
  intro V G M u0 h hM hbound hnonneg hu0 htrace
  obtain ⟨P, Y, hYE, hRange, hPraw, hAC, hODE, hYraw⟩ := hproduce V G M h hM hbound hnonneg
  have hk0 : 0 < PParabolic.Regularity.Internal.LocalEnergy.Entropy.cutoffPower p.val := lt_of_lt_of_le (by norm_num)
    (PParabolic.Regularity.Internal.LocalEnergy.Entropy.cutoffPower_two_le p.one_lt hp2)
  have hsφ := (PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.tsupport_cutoff_pow_subset η hk0).trans hsη
  have hφ01 := (PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.cutoff_pow_bounds hη hη01 hgrad (PParabolic.Regularity.Internal.LocalEnergy.Entropy.cutoffPower p.val)).1
  have hφmeas (ν : Measure (PParabolic.Space n)) :
      AEStronglyMeasurable (fun x => η x^(PParabolic.Regularity.Internal.LocalEnergy.Entropy.cutoffPower p.val)) ν :=
    (hη.pow (PParabolic.Regularity.Internal.LocalEnergy.Entropy.cutoffPower p.val)).continuous.aestronglyMeasurable
  have hφplateau : ∀ x ∈ PParabolic.euclideanBall (n := n) (3/4), η x^(PParabolic.Regularity.Internal.LocalEnergy.Entropy.cutoffPower p.val) = 1 := by
    intro x hx
    rw [hη1 x hx, one_pow]
  obtain ⟨hu00, _, htraceJ, hJmass⟩ := PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.actual_entropy_initial_trace
    (PParabolic.Analysis.isBounded_euclideanBall (n := n) 1) h.toHasLocalEnergy hbound hnonneg hu0 htrace he.le
    (hφmeas _) (ae_of_all _ hφ01)
  let Y0 : ℝ := ∫ x, η x^(PParabolic.Regularity.Internal.LocalEnergy.Entropy.cutoffPower p.val)*PParabolic.Regularity.Internal.LocalEnergy.Entropy.entropy (PParabolic.Regularity.Internal.LocalEnergy.Entropy.epsilon p.val) (u0 x)
    ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 1)
  have hY0 : 0 ≤ Y0 := integral_nonneg_of_ae (by
    filter_upwards [hu00] with x hx
    exact mul_nonneg (hφ01 x).1 (PParabolic.Regularity.Internal.LocalEnergy.Entropy.entropy_nonneg he.le hx))
  have hYnonneg (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : 0 ≤ Y r := by
    rw [hYE ⟨r,hr⟩]
    apply integral_nonneg_of_ae
    filter_upwards [hRange ⟨r,hr⟩] with x hx
    exact mul_nonneg (hφ01 x).1 (PParabolic.Regularity.Internal.LocalEnergy.Entropy.entropy_nonneg he.le hx.1)
  have hrawEssential : Y =ᶠ[PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter 0 1]
      fun r => ∫ x, η x^(PParabolic.Regularity.Internal.LocalEnergy.Entropy.cutoffPower p.val)*PParabolic.Regularity.Internal.LocalEnergy.Entropy.entropy (PParabolic.Regularity.Internal.LocalEnergy.Entropy.epsilon p.val) (V (x,r))
        ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 1) := by
    filter_upwards [hYraw.filter_mono PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.initialTraceFilter_le_ae_unit] with r hr
    exact hr.trans (PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.integral_supported_entropy_restrict_eq hsφ hsubUD _ _)
  have htraceY : Tendsto Y (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter 0 1) (𝓝 Y0) :=
    htraceJ.congr' hrawEssential.symm
  have hτ : Tendsto (fun r : ℝ => r) (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter 0 1) (𝓝[>] 0) := by
    change PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter 0 1 ≤ 𝓝[>] 0
    simpa only [nhdsWithin_Ioo_eq_nhdsGT (by norm_num : (0 : ℝ) < 1)] using
      PParabolic.Equation.Internal.LocalEnergy.Weak.initialTraceFilter_le_nhdsWithin 0 1
  have : NeBot (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter 0 1) := PParabolic.Equation.Internal.LocalEnergy.Weak.initialTraceFilter_neBot (by norm_num)
  have hYbound (t : PParabolic.FunctionSpaces.Evolution.Time 0 1) : Y t.val ≤ F*(1+∫ x in PParabolic.euclideanBall 1, u0 x) := by
    have hpow := PParabolic.Regularity.Internal.LocalEnergy.Entropy.sublinear_ode_power_bound_initial_filter (Y := Y) (Y0 := Y0)
      (a := PParabolic.Regularity.Internal.LocalEnergy.Entropy.alpha p.val) (C := C₀) (D := D₀) t.property.1
      (fun s hs hst => hAC s t.val hs hst t.property.2)
      (fun r hr => hYnonneg r ⟨hr.1, hr.2.trans_lt t.property.2⟩)
      ha.1.le ha.2 (lt_of_lt_of_le zero_lt_one hC₀) hY0 hτ htraceY (by
        filter_upwards [hODE] with r hr hrt
        exact hr ⟨hrt.1, hrt.2.trans_lt t.property.2⟩)
    have hpow1 : (Y t.val+C₀)^(1-PParabolic.Regularity.Internal.LocalEnergy.Entropy.alpha p.val) ≤ (Y0+C₀)^(1-PParabolic.Regularity.Internal.LocalEnergy.Entropy.alpha p.val)+B := by
      apply hpow.trans
      apply add_le_add_right
      exact mul_le_of_le_one_right hB t.property.2.le
    have hlin := PParabolic.Regularity.Internal.LocalEnergy.Entropy.sublinear_power_to_linear (hYnonneg t.val t.property) hY0
      ha.1.le ha.2 hC₀ hB hpow1
    apply hlin.trans
    apply mul_le_mul_of_nonneg_left _ hF.le
    exact add_le_add_right hJmass 1
  refine ⟨P, ?_, ?_⟩
  · intro w
    filter_upwards [hPraw w] with t ht
    have hin := ae_restrict_of_ae_restrict_of_subset hsubAU ht
    filter_upwards [hin, ae_restrict_mem hA] with x hx hxA
    have hxη : x ∈ tsupport η := subset_closure
      (Function.mem_support.mpr (by rw [hη1 x hxA]; norm_num))
    rw [hx, hplateau.self_of_nhdsSet x hxη, one_mul]
  · intro t
    have hPi : Integrable (fun x => P t x) (PParabolic.FunctionSpaces.spatialMeasure U) :=
      (Lp.memLp (P t)).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have hPn : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U, 0 ≤ P t x := (hRange t).mono (fun _ hx => hx.1)
    have hm := hmass (fun x => η x^(PParabolic.Regularity.Internal.LocalEnergy.Entropy.cutoffPower p.val)) (fun x => P t x)
      (hφmeas _) (ae_of_all _ hφ01) hPi hPn (PParabolic.euclideanBall (3/4)) hA hφplateau
    rw [← hYE t] at hm
    have hvol : (PParabolic.FunctionSpaces.spatialMeasure U).real (PParabolic.euclideanBall (n := n) (3/4)) =
        (volume (PParabolic.euclideanBall (n := n) (3/4))).toReal := by
      rw [Measure.real, PParabolic.FunctionSpaces.spatialMeasure, Measure.restrict_apply hA, inter_eq_left.mpr hsubAU]
    rw [hvol] at hm
    change (∫ x, P t x ∂((volume.restrict U).restrict (PParabolic.euclideanBall (3/4)))) ≤ _ at hm
    rw [Measure.restrict_restrict_of_subset hsubAU] at hm
    have hmass0 : 0 ≤ ∫ x in PParabolic.euclideanBall (n := n) 1, u0 x := integral_nonneg_of_ae hu00
    have hprod := mul_nonneg hA0 hmass0
    have hy := hYbound t
    change (∫ x in PParabolic.euclideanBall (3/4), P t x) ≤ 2*Y t.val+A at hm
    nlinarith only [hm, hy, hprod]

end Wiener.LocalEnergy.Entropy.Estimate
