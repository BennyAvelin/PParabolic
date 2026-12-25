/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.Sobolev.Multiplier.CutoffMap
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Nonlinear
end Wiener.LocalEnergy.Nonlinear
namespace Wiener.LocalEnergy.Nonlinear.Spatial
end Wiener.LocalEnergy.Nonlinear.Spatial


/-! Bounded-derivative composition on the full local Sobolev graph.
The constant value at zero is retained on the finite spatial domain. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
namespace Wiener.LocalEnergy.Nonlinear.Spatial

private theorem local_normalized_chain {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (u : PParabolic.FunctionSpaces.W1pFunction D p.q)
    {G : ℝ → ℝ} (hG : ContDiff ℝ 1 G) (hG0 : G 0 = 0)
    {A : ℝ} (hA : ∀ s, |deriv G s| ≤ A) :
    PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => G (u.toFun x))
      (fun x i => deriv G (u.toFun x) * u.grad x i) := by
  intro i φ hφ hcφ hsφ
  obtain ⟨χ, hχ, hcχ, hsχ, _, hχ1⟩ :=
    PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hcφ.isCompact ho hsφ
  let v := PParabolic.FunctionSpaces.Internal.Replacement.Order.cutoffW1p p ho u hχ hcχ hsχ
  have hv : MemLp v.toFun p.q volume := by
    simpa only [PParabolic.FunctionSpaces.Internal.MemLpOn, Measure.restrict_univ] using v.memLp
  have hgi : MemLp (fun x => v.grad x i) p.q volume := by
    simpa only [PParabolic.FunctionSpaces.Internal.MemLpOn, Measure.restrict_univ] using v.gradMemLp i
  have hglob := PParabolic.FunctionSpaces.Internal.HasWeakPartialDerivOn.comp_of_global_deriv_bound p hv hgi
    (v.hasWeakGradient i) hG hG0 hA φ hφ hcφ (subset_univ _)
  have hvK (x : PParabolic.Space n) (hx : x ∈ tsupport φ) : v.toFun x = u.toFun x := by
    change χ x * D.indicator u.toFun x = _
    rw [indicator_of_mem (hsφ hx), subset_of_mem_nhdsSet hχ1 hx, one_mul]
  have hgK (x : PParabolic.Space n) (hx : x ∈ tsupport φ) : v.grad x i = u.grad x i := by
    have he : χ =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) :=
      eventually_nhdsSet_iff_forall.1 hχ1 x hx
    have hdχ : fderiv ℝ χ x = 0 := he.fderiv_eq.trans (fderiv_const_apply _)
    change fderiv ℝ χ x (PParabolic.FunctionSpaces.Internal.basisVec i) * D.indicator u.toFun x +
      χ x * D.indicator (fun y => u.grad y i) x = _
    rw [hdχ, zero_apply, zero_mul, zero_add, subset_of_mem_nhdsSet hχ1 hx,
      one_mul, indicator_of_mem (hsφ hx)]
  have hdφs := tsupport_fderiv_apply_subset ℝ (PParabolic.FunctionSpaces.Internal.basisVec i) (f := φ)
  have hleft : (∫ x in D, G (u.toFun x) * fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i)) =
      ∫ x, G (v.toFun x) * fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun hy => hx (hsφ (hdφs hy))), mul_zero])]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ tsupport φ
    · rw [hvK x hx]
    · rw [image_eq_zero_of_notMem_tsupport (fun hy => hx (hdφs hy)), mul_zero, mul_zero]
  have hright : (∫ x in D, (deriv G (u.toFun x) * u.grad x i) * φ x) =
      ∫ x, (deriv G (v.toFun x) * v.grad x i) * φ x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun hy => hx (hsφ hy)), mul_zero])]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ tsupport φ
    · rw [hvK x hx, hgK x hx]
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero, mul_zero]
  rw [hleft, hright]
  simpa only [Measure.restrict_univ] using hglob

/-- Finite-measure composition preserves the actual nonzero constant G(0). -/
theorem _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.memLp_comp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {p : ℝ≥0∞} {u : α → ℝ} (hu : MemLp u p μ)
    {G : ℝ → ℝ} (hG : ContDiff ℝ 1 G) {A : ℝ}
    (hA : ∀ s, |deriv G s| ≤ A) : MemLp (fun x => G (u x)) p μ := by
  have hc : ContDiff ℝ 1 (fun s => G s - G 0) := hG.sub contDiff_const
  have hd (s : ℝ) : deriv (fun s => G s - G 0) s = deriv G s :=
    ((hG.differentiable (by norm_num) s).hasDerivAt.sub_const _).deriv
  have hm := PParabolic.FunctionSpaces.Internal.memLp_comp_of_global_deriv_bound hu hc (sub_self _) (by simpa only [hd] using hA)
  convert hm.add (memLp_const (G 0)) using 1
  funext x
  exact (sub_add_cancel (G (u x)) (G 0)).symm

/-- Genuine local chain rule without any normalization or trace premise. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.local_weakGradient_comp {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (u : PParabolic.FunctionSpaces.W1pFunction D p.q) {G : ℝ → ℝ} (hG : ContDiff ℝ 1 G)
    {A : ℝ} (hA : ∀ s, |deriv G s| ≤ A) :
    PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => G (u.toFun x))
      (fun x i => deriv G (u.toFun x) * u.grad x i) := by
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hc : ContDiff ℝ 1 (fun s => G s - G 0) := hG.sub contDiff_const
  have hd (s : ℝ) : deriv (fun s => G s - G 0) s = deriv G s :=
    ((hG.differentiable (by norm_num) s).hasDerivAt.sub_const _).deriv
  have hw := Wiener.LocalEnergy.Nonlinear.Spatial.local_normalized_chain p ho u hc (sub_self _) (by simpa only [hd] using hA)
  have hconst : PParabolic.FunctionSpaces.HasWeakGradientOn D (fun _ => G 0) (fun _ _ => 0) := by
    have ht := PParabolic.FunctionSpaces.Internal.CompactSobolev.weakGradient_mono (subset_univ D)
      (fun i => PParabolic.FunctionSpaces.Internal.HasWeakPartialDerivOn.of_contDiff_univ (i := i)
        (contDiff_const : ContDiff ℝ 1 (fun _ : PParabolic.Space n => G 0)))
    simpa only [fderiv_const_apply, zero_apply] using ht
  have hm := PParabolic.FunctionSpaces.Internal.memLp_comp_of_global_deriv_bound u.memLp hc (sub_self _)
    (by simpa only [hd] using hA)
  have hg (i : Fin n) : MemLp (fun x => deriv (fun s => G s - G 0) (u.toFun x) *
      u.grad x i) p.q (volume.restrict D) :=
    PParabolic.FunctionSpaces.Internal.memLp_deriv_smul_of_global_deriv_bound u.memLp.aestronglyMeasurable (u.gradMemLp i) hc
      (by simpa only [hd] using hA)
  have hsum := PParabolic.FunctionSpaces.Internal.weakGradient_add_of_memLp ho p hm (memLp_const (G 0)) hg
    (fun _ => (MemLp.zero : MemLp (fun _ : PParabolic.Space n => (0 : ℝ)) p.q (volume.restrict D))) hw hconst
  simpa only [sub_add_cancel, Pi.zero_apply, add_zero, hd] using hsum

variable {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} {ho : IsOpen D}

/-- The nonlinear value and physical-gradient classes on the full W1p graph. -/
def _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.composition (hb : Bornology.IsBounded D) (G : ℝ → ℝ) (hG : ContDiff ℝ 1 G)
    {A : ℝ} (hA : ∀ s, |deriv G s| ≤ A) (z : PParabolic.Sobolev p ho) : PParabolic.Sobolev p ho := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let hv := PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.memLp_comp (Lp.memLp z.val.fst) hG hA
  let hg := PParabolic.FunctionSpaces.Internal.memLp_deriv_smul_of_global_deriv_bound (Lp.memLp z.val.fst).aestronglyMeasurable
    (Lp.memLp z.val.snd) hG hA
  refine ⟨WithLp.toLp p.q (hv.toLp _, hg.toLp _), ?_⟩
  let u : PParabolic.FunctionSpaces.W1pFunction D p.q :=
    { toFun := z.val.fst
      grad := fun x i => z.val.snd x i
      memLp := Lp.memLp z.val.fst
      gradMemLp := fun i => (Lp.memLp z.val.snd).eval_piLp i
      hasWeakGradient := z.property }
  apply (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := (PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.local_weakGradient_comp p ho hb u hG hA)) hv.coeFn_toLp.symm)
  intro i
  filter_upwards [hg.coeFn_toLp] with x hx
  exact (congrArg (fun v : PParabolic.HilbertVec n => v i) hx).symm

theorem _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.composition_value_ae (hb : Bornology.IsBounded D) (G : ℝ → ℝ)
    (hG : ContDiff ℝ 1 G) {A : ℝ} (hA : ∀ s, |deriv G s| ≤ A) (z : PParabolic.Sobolev p ho) :
    (PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.composition hb G hG hA z).val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => G (z.val.fst x) := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  exact (PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.memLp_comp (Lp.memLp z.val.fst) hG hA).coeFn_toLp

theorem _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.composition_gradient_ae (hb : Bornology.IsBounded D) (G : ℝ → ℝ)
    (hG : ContDiff ℝ 1 G) {A : ℝ} (hA : ∀ s, |deriv G s| ≤ A) (z : PParabolic.Sobolev p ho) :
    (PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.composition hb G hG hA z).val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => deriv G (z.val.fst x) • z.val.snd x := by
  exact (PParabolic.FunctionSpaces.Internal.memLp_deriv_smul_of_global_deriv_bound (Lp.memLp z.val.fst).aestronglyMeasurable
    (Lp.memLp z.val.snd) hG hA).coeFn_toLp

end Wiener.LocalEnergy.Nonlinear.Spatial
