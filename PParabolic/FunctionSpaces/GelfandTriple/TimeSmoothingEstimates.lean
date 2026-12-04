/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
public import PParabolic.FunctionSpaces.GelfandTriple.GelfandTimeSmoothing
import PParabolic.Analysis.BanachLpMollification
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! Uniform and strong time smoothing estimates for Banach valued paths. -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff Convolution Pointwise

namespace PParabolic.FunctionSpaces.Internal.Evolution
/--
The literal positive time convolution of any full-line `Lp` profile converges
in the same full-line `Lp` space as its width tends to zero. -/
theorem tendsto_eLpNorm_timeSmoothing_sub
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (p : PParabolic.Exponent)
    (g : ℝ → E) (hg : MemLp g p.q volume)
    (ε : ℕ → {r : ℝ // 0 < r})
    (hε : Tendsto (fun j => (ε j).val) atTop (𝓝 0)) :
    Tendsto (fun j => eLpNorm
      (fun t => PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing (ε j) g t - g t)
      p.q volume) atTop (𝓝 0) := by
  apply PParabolic.Analysis.Internal.tendsto_eLpNorm_convolution_sub p hg
    (fun j => (PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeKernel (ε j)).continuous)
    (fun j => PParabolic.FunctionSpaces.Internal.Evolution.hasCompactSupport_timeKernel (ε j))
    (fun j => PParabolic.FunctionSpaces.Internal.Evolution.timeKernel_nonneg (ε j))
    (fun j => PParabolic.FunctionSpaces.Internal.Evolution.integral_timeKernel (ε j)) hε
  intro j s hs
  have hs' : s ∈ Function.support
      (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel (ε j)) :=
    Function.mem_support.mpr hs
  rw [PParabolic.FunctionSpaces.Internal.Evolution.support_timeKernel] at hs'
  exact abs_le.mpr ⟨hs'.1.le, hs'.2.le⟩

/-- Bound the smoothing error by a uniform perturbation and the smoothing error of the reference path. -/
theorem norm_timeSmoothing_sub_le_of_uniform_error {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f g : ℝ → E} (hf : Continuous f) (hg : Continuous g)
    {e : ℝ} (hclose : ∀ t, ‖f t - g t‖ ≤ e)
    (ε : {r : ℝ // 0 < r}) (t : ℝ) :
    ‖PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε f t - g t‖ ≤
      e + ‖PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε g t - g t‖ := by
  let κ := PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε
  have hκc := (PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeKernel ε).continuous
  have hκs := PParabolic.FunctionSpaces.Internal.Evolution.hasCompactSupport_timeKernel ε
  have hfloc : LocallyIntegrable f := hf.locallyIntegrable
  have hgloc : LocallyIntegrable g := hg.locallyIntegrable
  have hdloc : LocallyIntegrable (f - g) := (hf.sub hg).locallyIntegrable
  have hconvG := hκs.convolutionExists_left
    (ContinuousLinearMap.lsmul ℝ (E := E) ℝ) hκc hgloc t
  have hconvD := hκs.convolutionExists_left
    (ContinuousLinearMap.lsmul ℝ (E := E) ℝ) hκc hdloc t
  have hfeq : f = g + (f - g) := by
    funext s
    simp
  have hdecomp :
      (κ ⋆[ContinuousLinearMap.lsmul ℝ (E := E) ℝ, volume] f) t =
        (κ ⋆[ContinuousLinearMap.lsmul ℝ (E := E) ℝ, volume] g) t +
          (κ ⋆[ContinuousLinearMap.lsmul ℝ (E := E) ℝ, volume] (f - g)) t := by
    have hconvEq :
        (κ ⋆[ContinuousLinearMap.lsmul ℝ (E := E) ℝ, volume] f) =
          (κ ⋆[ContinuousLinearMap.lsmul ℝ (E := E) ℝ, volume] (g + (f - g))) :=
      congrArg (fun v : ℝ → E =>
        κ ⋆[ContinuousLinearMap.lsmul ℝ (E := E) ℝ, volume] v) hfeq
    rw [hconvEq]
    exact hconvG.distrib_add hconvD
  have hdecomp' :
      PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε f t =
        PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε g t +
          PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε (f - g) t := by
    simpa [PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing, κ] using hdecomp
  have hperturb :
      ‖PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε (f - g) t‖ ≤ e :=
    PParabolic.FunctionSpaces.Internal.Evolution.norm_timeSmoothing_le ε
      (Filter.Eventually.of_forall (fun s => by simpa using hclose s)) t
  have hsplit : PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε f t - g t =
      PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε (f - g) t +
        (PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε g t - g t) := by
    rw [hdecomp']
    abel
  rw [hsplit]
  calc
    ‖PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε (f - g) t +
        (PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε g t - g t)‖ ≤
      ‖PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε (f - g) t‖ +
        ‖PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε g t - g t‖ := norm_add_le _ _
    _ ≤ e + ‖PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε g t - g t‖ :=
      by
        simpa [add_comm] using add_le_add_left hperturb
          ‖PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε g t - g t‖

/-- Normalized positive time convolution converges uniformly on uniformly
continuous Banach-valued paths. -/
theorem exists_pos_norm_timeSmoothing_sub_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} (hf : UniformContinuous f) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ > 0, ∀ ε : {r : ℝ // 0 < r}, ε.val < ρ → ∀ t,
      ‖PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε f t - f t‖ ≤ δ := by
  have hfm : AEStronglyMeasurable f volume := hf.continuous.aestronglyMeasurable
  rw [Metric.uniformContinuous_iff] at hf
  obtain ⟨ρ, hρ, hmod⟩ := hf δ hδ
  refine ⟨ρ, hρ, ?_⟩
  intro ε hε t
  have hkernelSupport :
      Function.support (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε) ⊆
        Metric.ball (0 : ℝ) ρ := by
    rw [PParabolic.FunctionSpaces.Internal.Evolution.support_timeKernel,
      Real.ball_eq_Ioo]
    exact Ioo_subset_Ioo (by linarith) (by linarith)
  have hdist := dist_convolution_le (show 0 ≤ δ by linarith) hkernelSupport
    (fun s => PParabolic.FunctionSpaces.Internal.Evolution.timeKernel_nonneg ε s)
    (PParabolic.FunctionSpaces.Internal.Evolution.integral_timeKernel ε)
    hfm
    (fun x hx => (hmod (a := x) (b := t) (Metric.mem_ball.mp hx)).le)
  have hconstant :
      ∫ s, PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε s • f t = f t := by
    rw [integral_smul_const,
      PParabolic.FunctionSpaces.Internal.Evolution.integral_timeKernel, one_smul]
  have hdist' : dist (PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε f t)
      (f t) ≤ δ := by
    simpa [PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing, hconstant] using hdist
  simpa [dist_eq_norm] using hdist'

private theorem derivative_kernel_convolution_error {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} (hf : Continuous f) (hg : Continuous g)
    {e : ℝ} (he : 0 ≤ e) (hfg : ∀ t, ‖f t - g t‖ ≤ e)
    (ε : {r : ℝ // 0 < r}) (t : ℝ) :
    ‖(deriv (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε)
        ⋆[ContinuousLinearMap.lsmul ℝ (E := E) ℝ, volume] (f - g)) t‖ ≤
      (‖ContinuousLinearMap.lsmul ℝ (E := E) ℝ‖ *
        ∫ s, ‖deriv (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε) s‖) * e := by
  let κ := PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε
  let κ' := deriv κ
  have hκ'c : Continuous κ' :=
    (PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeKernel ε).continuous_deriv
      (by norm_num)
  have hκ'cs : HasCompactSupport κ' :=
    (PParabolic.FunctionSpaces.Internal.Evolution.hasCompactSupport_timeKernel ε).deriv
  have hκ'i : Integrable κ' volume := hκ'c.integrable_of_hasCompactSupport hκ'cs
  have hκ't : tsupport κ ⊆ Icc (-ε.val) ε.val := by
    apply closure_minimal
    · rw [PParabolic.FunctionSpaces.Internal.Evolution.support_timeKernel]
      exact Ioo_subset_Icc_self
    · exact isClosed_Icc
  have hκ'supp : Function.support κ' ⊆ Metric.ball (0 : ℝ) (ε.val + 1) := by
    rw [Real.ball_eq_Ioo]
    exact (support_deriv_subset (f := κ)).trans (fun s hs => by
      have hs' := hκ't hs
      constructor <;> linarith [hs'.1, hs'.2, ε.property])
  have hfgm : AEStronglyMeasurable (f - g) volume :=
    (hf.sub hg).aestronglyMeasurable
  have hdist := dist_convolution_le' (L := ContinuousLinearMap.lsmul ℝ (E := E) ℝ)
    (x₀ := t) (R := ε.val + 1) (ε := e) (z₀ := (0 : E))
    (μ := volume) he hκ'i hκ'supp hfgm (fun x hx => by
      simpa [dist_eq_norm] using hfg x)
  simpa [κ', dist_eq_norm] using hdist

/-- The derivative of a smoothed continuous perturbation differs from the
smoothed target derivative by at most the scalar-action operator norm times
the differentiated kernel's L¹ norm times the uniform path error. -/
theorem norm_deriv_timeSmoothing_sub_timeSmoothing_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g g' Q : ℝ → E} (hg : ContDiff ℝ 1 g)
    (hg' : ∀ t, deriv g t = g' t) (hgc : HasCompactSupport g)
    (hQ : Continuous Q) {e : ℝ} (he : 0 ≤ e)
    (hQclose : ∀ t, ‖Q t - g t‖ ≤ e)
    (ε : {r : ℝ // 0 < r}) (t : ℝ) :
    ‖deriv (PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε Q) t -
        PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε g' t‖ ≤
      (‖ContinuousLinearMap.lsmul ℝ (E := E) ℝ‖ *
        ∫ s, ‖deriv (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε) s‖) * e := by
  let κ := PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε
  let κ' := deriv κ
  have hκ'c : Continuous κ' :=
    (PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeKernel ε).continuous_deriv
      (by norm_num)
  have hκ'cs : HasCompactSupport κ' :=
    (PParabolic.FunctionSpaces.Internal.Evolution.hasCompactSupport_timeKernel ε).deriv
  have hQloc : LocallyIntegrable Q := hQ.locallyIntegrable
  have hgloc : LocallyIntegrable g := hg.continuous.locallyIntegrable
  have hQderiv := PParabolic.FunctionSpaces.Internal.Evolution.hasDerivAt_timeSmoothing
    ε hQloc t
  have hGderiv := PParabolic.FunctionSpaces.Internal.Evolution.hasDerivAt_timeSmoothing
    ε hgloc t
  have hGderivRight := hgc.hasDerivAt_convolution_right
    (ContinuousLinearMap.lsmul ℝ (E := E) ℝ)
    (PParabolic.FunctionSpaces.Internal.Evolution.integrable_timeKernel ε).locallyIntegrable hg t
  have hGderivRight' :
      HasDerivAt (PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε g)
        (PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε g' t) t := by
    simpa [PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing,
      funext hg'] using hGderivRight
  have hderiv_eq : (κ' ⋆[ContinuousLinearMap.lsmul ℝ (E := E) ℝ, volume] g) t =
      PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε g' t :=
    hGderiv.unique hGderivRight'
  have hconvG := hκ'cs.convolutionExists_left
    (ContinuousLinearMap.lsmul ℝ (E := E) ℝ) hκ'c hgloc t
  have hdiffLoc : LocallyIntegrable (Q - g) := (hQ.sub hg.continuous).locallyIntegrable
  have hconvDiff := hκ'cs.convolutionExists_left
    (ContinuousLinearMap.lsmul ℝ (E := E) ℝ) hκ'c hdiffLoc t
  have hdecomp :
      (κ' ⋆[ContinuousLinearMap.lsmul ℝ (E := E) ℝ, volume] Q) t =
        (κ' ⋆[ContinuousLinearMap.lsmul ℝ (E := E) ℝ, volume] g) t +
          (κ' ⋆[ContinuousLinearMap.lsmul ℝ (E := E) ℝ, volume] (Q - g)) t := by
    have hQeq : Q = g + (Q - g) := by
      funext s
      simp
    have hconvQeq :
        (κ' ⋆[ContinuousLinearMap.lsmul ℝ (E := E) ℝ, volume] Q) =
          (κ' ⋆[ContinuousLinearMap.lsmul ℝ (E := E) ℝ, volume] (g + (Q - g))) :=
      congrArg (fun v : ℝ → E =>
        κ' ⋆[ContinuousLinearMap.lsmul ℝ (E := E) ℝ, volume] v) hQeq
    rw [hconvQeq]
    exact hconvG.distrib_add hconvDiff
  have heq :
      deriv (PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε Q) t -
        PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε g' t =
      (κ' ⋆[ContinuousLinearMap.lsmul ℝ (E := E) ℝ, volume] (Q - g)) t := by
    rw [HasDerivAt.deriv hQderiv, hdecomp, hderiv_eq]
    simp
  rw [heq]
  exact derivative_kernel_convolution_error hQ hg.continuous he hQclose ε t

/-- The derivative error is measured against the continuous target derivative,
with the remaining term the ordinary smoothing error of that derivative. -/
theorem norm_deriv_timeSmoothing_sub_target_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g g' Q : ℝ → E} (hg : ContDiff ℝ 1 g)
    (hg' : ∀ t, deriv g t = g' t) (hgc : HasCompactSupport g)
    (hQ : Continuous Q) {e : ℝ} (he : 0 ≤ e)
    (hQclose : ∀ t, ‖Q t - g t‖ ≤ e)
    (ε : {r : ℝ // 0 < r}) (t : ℝ) :
    ‖deriv (PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε Q) t - g' t‖ ≤
      (‖ContinuousLinearMap.lsmul ℝ (E := E) ℝ‖ *
        ∫ s, ‖deriv (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε) s‖) * e +
        ‖PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε g' t - g' t‖ := by
  calc
    ‖deriv (PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε Q) t - g' t‖ =
        ‖(deriv (PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε Q) t -
            PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε g' t) +
          (PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε g' t - g' t)‖ := by
            congr 1
            abel
    _ ≤ ‖deriv (PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε Q) t -
          PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε g' t‖ +
        ‖PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε g' t - g' t‖ :=
      norm_add_le _ _
    _ ≤ (‖ContinuousLinearMap.lsmul ℝ (E := E) ℝ‖ *
          ∫ s, ‖deriv (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε) s‖) * e +
        ‖PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε g' t - g' t‖ :=
      by
        simpa [add_comm] using add_le_add_left
          (norm_deriv_timeSmoothing_sub_timeSmoothing_le hg hg' hgc hQ he hQclose ε t)
          ‖PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε g' t - g' t‖

end PParabolic.FunctionSpaces.Internal.Evolution
