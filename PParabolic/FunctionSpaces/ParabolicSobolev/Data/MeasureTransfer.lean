/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.Sobolev.SobolevFoundations.Banach
public import PParabolic.Analysis.ConjugateExponent
public import Mathlib.MeasureTheory.Measure.WithDensityFinite
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
namespace Wiener
end Wiener

/-! Equivalent finite measure and weighted Lp transport. -/
public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener

private theorem weighted_eLpNorm {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ν : Measure α) (p : PParabolic.Exponent) (w : α → ℝ≥0∞) (hw : Measurable w)
    (hwt : ∀ᵐ x ∂ν, w x < ∞) (f : α → E) :
    eLpNorm (fun x => (w x).toReal ^ (1 / p.val) • f x) p.q ν =
      eLpNorm f p.q (ν.withDensity w) := by
  simp only [eLpNorm_eq_lintegral_rpow_enorm_toReal p.q_ne_zero p.q_lt_top.ne, p.q_toReal]
  congr 1
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable ν hw hwt]
  apply lintegral_congr_ae
  filter_upwards [hwt] with x hx
  rw [enorm_smul, ENNReal.mul_rpow_of_nonneg _ _ p.pos.le]
  have hr : 0 ≤ (w x).toReal ^ (1 / p.val) := Real.rpow_nonneg (ENNReal.toReal_nonneg) _
  rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg hr,
    ENNReal.ofReal_rpow_of_nonneg hr p.pos.le,
    ← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel p.pos.ne',
    Real.rpow_one, ENNReal.ofReal_toReal hx.ne]
  rfl

/-- A sigma-finite measure admits a finite equivalent measure and explicit weighted
linear isometric equivalence. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.finite_measure_weighted_lp_transport
    {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure α) [SigmaFinite μ] (p : PParabolic.Exponent) :
    ∃ ν : Measure α, IsFiniteMeasure ν ∧
      ∃ w : α → ℝ, Measurable w ∧ (∀ x, 0 < w x) ∧
        ν.withDensity (fun x => ENNReal.ofReal (w x)) = μ ∧ ae ν = ae μ ∧
        ∃ e : Lp E p.q μ ≃ₗᵢ[ℝ] Lp E p.q ν,
          (∀ f, (e f : α → E) =ᵐ[ν] fun x => w x ^ (1 / p.val) • f x) ∧
          (∀ g, (e.symm g : α → E) =ᵐ[μ] fun x => w x ^ (-(1 / p.val)) • g x) := by
  classical
  let ν := μ.toFinite
  let d := μ.rnDeriv ν
  have hd : Measurable d := Measure.measurable_rnDeriv μ ν
  have hdt : ∀ᵐ x ∂ν, d x < ∞ := Measure.rnDeriv_lt_top μ ν
  have hν : ae ν = ae μ := ae_toFinite
  have hdpos : ∀ᵐ x ∂ν, 0 < d x := by
    rw [hν]
    exact Measure.rnDeriv_pos (absolutelyContinuous_toFinite μ)
  let w : α → ℝ := fun x => if 0 < (d x).toReal then (d x).toReal else 1
  have hw : Measurable w := Measurable.ite (measurableSet_lt measurable_const hd.ennreal_toReal) hd.ennreal_toReal measurable_const
  have hwpos (x : α) : 0 < w x := by
    dsimp only [w]
    split <;> positivity
  have hwd : (fun x => ENNReal.ofReal (w x)) =ᵐ[ν] d := by
    filter_upwards [hdpos, hdt] with x hp ht
    have hx : 0 < (d x).toReal := ENNReal.toReal_pos hp.ne' ht.ne
    simp only [w, if_pos hx, ENNReal.ofReal_toReal ht.ne]
  have hμ : ν.withDensity (fun x => ENNReal.ofReal (w x)) = μ := by
    rw [withDensity_congr_ae hwd]
    exact Measure.withDensity_rnDeriv_eq μ ν (absolutelyContinuous_toFinite μ)
  let r : α → ℝ := fun x => w x ^ (1 / p.val)
  have hr : Measurable r := hw.pow_const _
  have hrpos (x : α) : 0 < r x := Real.rpow_pos_of_pos (hwpos x) _
  have hnorm (f : α → E) :
      eLpNorm (fun x => r x • f x) p.q ν = eLpNorm f p.q μ := by
    rw [← hμ]
    have hfinite : ∀ᵐ x ∂ν, ENNReal.ofReal (w x) < ∞ :=
      Eventually.of_forall (fun x => ENNReal.ofReal_lt_top)
    simpa only [r, ENNReal.toReal_ofReal (le_of_lt (hwpos _))] using
      Wiener.weighted_eLpNorm ν p (fun x => ENNReal.ofReal (w x)) hw.ennreal_ofReal hfinite f
  have hmem (f : Lp E p.q μ) : MemLp (fun x => r x • f x) p.q ν := by
    refine ⟨hr.aestronglyMeasurable.smul ?_, ?_⟩
    · exact (Lp.memLp f).1.mono_ac (toFinite_absolutelyContinuous μ)
    · rw [hnorm]
      exact (Lp.memLp f).2
  let F : Lp E p.q μ →ₗᵢ[ℝ] Lp E p.q ν :=
    { toFun := fun f => (hmem f).toLp (fun x => r x • f x)
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [(hmem (f + g)).coeFn_toLp,
          Lp.coeFn_add ((hmem f).toLp _) ((hmem g).toLp _),
          (hmem f).coeFn_toLp, (hmem g).coeFn_toLp,
          (toFinite_absolutelyContinuous μ).ae_le (Lp.coeFn_add f g)] with x hfg ha hf hg hc
        simp only [hfg, ha, hc, Pi.add_apply, hf, hg, smul_add]
      map_smul' := by
        intro c f
        apply Lp.ext
        filter_upwards [(hmem (c • f)).coeFn_toLp,
          Lp.coeFn_smul c ((hmem f).toLp _), (hmem f).coeFn_toLp,
          (toFinite_absolutelyContinuous μ).ae_le (Lp.coeFn_smul c f)] with x hcf ha hf hc
        change _ = (c • (hmem f).toLp _) x
        rw [hcf, ha]
        change r x • (c • f) x = c • ((hmem f).toLp _) x
        rw [hc, hf]
        exact smul_comm (r x) c (f x)
      norm_map' := by
        intro f
        change ‖(hmem f).toLp _‖ = ‖f‖
        rw [Lp.norm_toLp, hnorm, Lp.norm_def] }
  have hsurj : Function.Surjective F := by
    intro g
    let f : α → E := fun x => (r x)⁻¹ • g x
    have hcancel : (fun x => r x • f x) =ᵐ[ν] g := by
      filter_upwards with x
      simp only [f, smul_smul, mul_inv_cancel₀ (hrpos x).ne', one_smul]
    have hf : MemLp f p.q μ := by
      refine ⟨?_, ?_⟩
      · exact (hr.inv.aestronglyMeasurable.smul (Lp.memLp g).1).mono_ac
          (absolutelyContinuous_toFinite μ)
      · rw [← hnorm, eLpNorm_congr_ae hcancel]
        exact (Lp.memLp g).2
    refine ⟨hf.toLp f, ?_⟩
    apply Lp.ext
    exact ((hmem (hf.toLp f)).coeFn_toLp.trans (by
      filter_upwards [(toFinite_absolutelyContinuous μ).ae_le hf.coeFn_toLp] with x hx
      exact congrArg (fun y : E => r x • y) hx)).trans hcancel
  let e := LinearIsometryEquiv.ofSurjective F hsurj
  refine ⟨ν, inferInstance, w, hw, hwpos, hμ, hν, e, ?_, ?_⟩
  · intro f
    exact (hmem f).coeFn_toLp
  · intro g
    have he := (hmem (e.symm g)).coeFn_toLp
    change (F (e.symm g) : α → E) =ᵐ[ν] (fun x => r x • (e.symm g) x) at he
    have heq : F (e.symm g) = g := e.apply_symm_apply g
    rw [heq] at he
    have he' : (fun x => r x • (e.symm g) x) =ᵐ[ν] g := he.symm
    rw [hν] at he'
    filter_upwards [he'] with x hx
    have h : (e.symm g) x = (r x)⁻¹ • g x := by
      rw [← hx, smul_smul, inv_mul_cancel₀ (hrpos x).ne', one_smul]
    simpa only [r, Real.rpow_neg (hwpos x).le] using h

end Wiener
