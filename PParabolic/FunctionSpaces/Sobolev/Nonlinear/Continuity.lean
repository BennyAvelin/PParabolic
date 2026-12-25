/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.Sobolev.Nonlinear.Composition
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Nonlinear
end Wiener.LocalEnergy.Nonlinear
namespace Wiener.LocalEnergy.Nonlinear.Spatial
end Wiener.LocalEnergy.Nonlinear.Spatial


/-! Sobolev Nemytskii continuity from the actual scalar and physical-gradient
Lp convergence. Only scalar value differences have a global Lipschitz bound. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
namespace Wiener.LocalEnergy.Nonlinear.Spatial

/-- The gradient splitting and dominated-convergence argument works for any
Banach-valued gradient and any measure, without a bounded-state premise. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.tendsto_deriv_smul {α X : Type*} [MeasurableSpace α]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {μ : Measure α} (p : PParabolic.Exponent)
    {us : ℕ → α → ℝ} {u : α → ℝ} {gs : ℕ → α → X} {g : α → X}
    (hus : ∀ k, AEStronglyMeasurable (us k) μ) (hu : AEStronglyMeasurable u μ)
    (hgs : ∀ k, MemLp (gs k) p.q μ) (hg : MemLp g p.q μ)
    (htu : Tendsto (fun k => eLpNorm (fun x => us k x - u x) p.q μ) atTop (𝓝 0))
    (htg : Tendsto (fun k => eLpNorm (fun x => gs k x - g x) p.q μ) atTop (𝓝 0))
    {G : ℝ → ℝ} (hG : ContDiff ℝ 1 G) {A : ℝ}
    (hA : ∀ s, |deriv G s| ≤ A) :
    Tendsto (fun k => eLpNorm
      (fun x => deriv G (us k x) • gs k x - deriv G (u x) • g x) p.q μ)
      atTop (𝓝 0) := by
  have hA0 := PParabolic.FunctionSpaces.Internal.deriv_bound_nonneg hA
  have hc := hG.continuous_deriv (by norm_num)
  have hp0 : p.q ≠ 0 := (ENNReal.ofReal_pos.mpr p.pos).ne'
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ms, hms, hae⟩ :=
    ((tendstoInMeasure_of_tendsto_eLpNorm hp0 htu).comp hns).exists_seq_tendsto_ae
  refine ⟨ms, ?_⟩
  let B : ℕ → α → X := fun k x =>
    (deriv G (us (ns (ms k)) x) - deriv G (u x)) • g x
  have hBm (k : ℕ) : AEStronglyMeasurable (B k) μ :=
    ((hc.comp_aestronglyMeasurable (hus _)).sub
      (hc.comp_aestronglyMeasurable hu)).smul hg.aestronglyMeasurable
  have hBb (k : ℕ) : ∀ᵐ x ∂μ, ‖B k x‖ ≤ ‖(2 * A) • g x‖ := by
    filter_upwards with x
    have hb : |deriv G (us (ns (ms k)) x) - deriv G (u x)| ≤ 2 * A := by
      calc
        _ ≤ |deriv G (us (ns (ms k)) x)| + |deriv G (u x)| := abs_sub _ _
        _ ≤ A + A := add_le_add (hA _) (hA _)
        _ = 2 * A := (two_mul A).symm
    simpa only [B, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hA0)] using
      mul_le_mul_of_nonneg_right hb (norm_nonneg (g x))
  have hBae : ∀ᵐ x ∂μ, Tendsto (fun k => B k x) atTop (𝓝 0) := by
    filter_upwards [hae] with x hx
    have ht := ((hc.tendsto _).comp hx).sub_const (deriv G (u x))
    simpa only [B, sub_self, zero_smul, Function.comp_apply] using! ht.smul_const (g x)
  have hBt := PParabolic.FunctionSpaces.Internal.SobolevTruncation.tendsto_eLpNorm_sub_zero_of_tendsto_ae_of_dominated
    hp0 ENNReal.ofReal_ne_top hBm (MemLp.zero : MemLp (fun _ : α => (0 : X)) p.q μ)
    (hg.const_smul (𝕜 := ℝ) (2 * A)) hBb hBae
  have hBt' : Tendsto (fun k => eLpNorm (B k) p.q μ) atTop (𝓝 0) := by
    simpa only [Pi.zero_apply, sub_zero] using! hBt
  have hAb (k : ℕ) : eLpNorm
      (fun x => deriv G (us (ns (ms k)) x) • (gs (ns (ms k)) x - g x)) p.q μ ≤
      ENNReal.ofReal A * eLpNorm (fun x => gs (ns (ms k)) x - g x) p.q μ :=
    PParabolic.FunctionSpaces.Internal.eLpNorm_deriv_smul_le _ _ hA
      ((hc.comp_aestronglyMeasurable (hus _)).smul
        ((hgs _).aestronglyMeasurable.sub hg.aestronglyMeasurable))
  have hAt : Tendsto (fun k => eLpNorm
      (fun x => deriv G (us (ns (ms k)) x) • (gs (ns (ms k)) x - g x)) p.q μ)
      atTop (𝓝 0) := by
    have ht := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal A)
      (htg.comp (hns.comp hms.tendsto_atTop)) (Or.inr ENNReal.ofReal_ne_top)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero, Function.comp_apply] using! ht) (fun _ => zero_le) hAb
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [zero_add] using hAt.add hBt') (fun _ => zero_le)
  intro k
  have heq : (fun x => deriv G (us (ns (ms k)) x) • gs (ns (ms k)) x -
      deriv G (u x) • g x) = fun x =>
      deriv G (us (ns (ms k)) x) • (gs (ns (ms k)) x - g x) + B k x := by
    funext x
    simp only [B, smul_sub, sub_smul]
    abel
  dsimp only
  rw [heq]
  exact eLpNorm_add_le Fact.out

variable {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} {ho : IsOpen D}

/-- The actual full Sobolev composition is continuous; no global Lipschitz
assertion on its gradient component is used. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.continuous_composition (hb : Bornology.IsBounded D) (G : ℝ → ℝ)
    (hG : ContDiff ℝ 1 G) {A : ℝ} (hA : ∀ s, |deriv G s| ≤ A) :
    Continuous (PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.composition (p := p) (ho := ho) hb G hG hA) := by
  apply continuous_iff_seqContinuous.2
  intro zs z hseq
  have hv : Tendsto (fun k => (zs k).val.fst) atTop (𝓝 z.val.fst) :=
    (((WithLp.continuous_fst p.q _ _).comp continuous_subtype_val).tendsto z).comp hseq
  have hg : Tendsto (fun k => (zs k).val.snd) atTop (𝓝 z.val.snd) :=
    (((WithLp.continuous_snd p.q _ _).comp continuous_subtype_val).tendsto z).comp hseq
  have htvraw : Tendsto (fun k => eLpNorm
      (fun x => G ((zs k).val.fst x) - G (z.val.fst x)) p.q (PParabolic.FunctionSpaces.spatialMeasure D))
      atTop (𝓝 0) := by
    have hbnd (k : ℕ) : eLpNorm
        (fun x => G ((zs k).val.fst x) - G (z.val.fst x)) p.q (PParabolic.FunctionSpaces.spatialMeasure D) ≤
        ENNReal.ofReal A * eLpNorm
          (fun x => (zs k).val.fst x - z.val.fst x) p.q (PParabolic.FunctionSpaces.spatialMeasure D) := by
      apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      · exact (hG.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (zs k).val.fst)).sub
          (hG.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable z.val.fst))
      filter_upwards with x
      simpa only [Real.dist_eq, Real.norm_eq_abs,
        Real.coe_toNNReal _ (PParabolic.FunctionSpaces.Internal.deriv_bound_nonneg hA)] using
        (PParabolic.FunctionSpaces.Internal.lipschitzWith_of_global_deriv_bound hG hA).dist_le_mul
          ((zs k).val.fst x) (z.val.fst x)
    have ht := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal A)
      ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hv) (Or.inr ENNReal.ofReal_ne_top)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using! ht) (fun _ => zero_le) hbnd
  have htgraw := PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.tendsto_deriv_smul p
    (fun k => (Lp.memLp (zs k).val.fst).aestronglyMeasurable) (Lp.memLp z.val.fst).aestronglyMeasurable
    (fun k => Lp.memLp (zs k).val.snd) (Lp.memLp z.val.snd)
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hv)
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hg) hG hA
  have htv : Tendsto (fun k => (PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.composition hb G hG hA (zs k)).val.fst)
      atTop (𝓝 (PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.composition hb G hG hA z).val.fst) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).2
    apply htvraw.congr
    intro k
    exact eLpNorm_congr_ae
      ((PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.composition_value_ae hb G hG hA (zs k)).sub
        (PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.composition_value_ae hb G hG hA z)).symm
  have htg : Tendsto (fun k => (PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.composition hb G hG hA (zs k)).val.snd)
      atTop (𝓝 (PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.composition hb G hG hA z).val.snd) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).2
    apply htgraw.congr
    intro k
    exact eLpNorm_congr_ae
      ((PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.composition_gradient_ae hb G hG hA (zs k)).sub
        (PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.composition_gradient_ae hb G hG hA z)).symm
  apply tendsto_subtype_rng.mpr
  exact ((WithLp.homeomorphProd p.q _ _).symm.continuous.tendsto _).comp
    (htv.prodMk_nhds htg)

end Wiener.LocalEnergy.Nonlinear.Spatial
