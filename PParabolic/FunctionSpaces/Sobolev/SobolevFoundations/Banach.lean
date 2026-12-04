/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.Sobolev.ZeroTraceDensity
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
import PParabolic.FunctionSpaces.Lp.FiniteTargetLpReflexivity
import PParabolic.Analysis.BidualTransfer
import Mathlib.MeasureTheory.Measure.WithDensityFinite
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
namespace Wiener
end Wiener
namespace Wiener.SobolevFoundations
end Wiener.SobolevFoundations

/-! Banach and reflexivity properties of Sobolev classes on open domains.

The only additional analytic step is finite-target Lp bidual surjectivity for
sigma-finite measures. Inside its proof, an equivalent finite measure and its
Radon–Nikodym derivative give an actual weighted Lp isometry. No chosen measure,
weight, basis, or alternate norm is part of the statement. -/

public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.SobolevFoundations

/-- Assuming `hw` is measurable and `hwt` makes the density finite almost
everywhere, multiplication by its reciprocal-exponent power preserves the
extended `Lp` seminorm under change of measure. -/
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

/-- For sigma-finite `μ`, the bidual map on finite-target `Lp` is surjective;
a weighted isometry reduces the claim to the finite-measure case. -/
private theorem sigmaFinite_lp_bidual {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (μ : Measure α) [SigmaFinite μ] (p : PParabolic.Exponent) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (Lp E p.q μ)) := by
  let ν := μ.toFinite
  let w := μ.rnDeriv ν
  let r : α → ℝ := fun x => (w x).toReal ^ (1 / p.val)
  have hw : Measurable w := Measure.measurable_rnDeriv μ ν
  have hwt : ∀ᵐ x ∂ν, w x < ∞ := Measure.rnDeriv_lt_top μ ν
  have hν : ae ν = ae μ := ae_toFinite
  have hμ : ν.withDensity w = μ :=
    Measure.withDensity_rnDeriv_eq μ ν (absolutelyContinuous_toFinite μ)
  have hr : Measurable r := hw.ennreal_toReal.pow_const _
  have hrpos : ∀ᵐ x ∂ν, 0 < r x := by
    have hwpos : ∀ᵐ x ∂ν, 0 < w x := by
      rw [hν]
      exact Measure.rnDeriv_pos (absolutelyContinuous_toFinite μ)
    filter_upwards [hwpos, hwt] with x hx ht
    exact Real.rpow_pos_of_pos (ENNReal.toReal_pos hx.ne' ht.ne) _
  have hnorm (f : α → E) :
      eLpNorm (fun x => r x • f x) p.q ν = eLpNorm f p.q μ := by
    rw [← hμ]
    exact weighted_eLpNorm ν p w hw hwt f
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
      filter_upwards [hrpos] with x hx
      simp only [f, smul_smul, mul_inv_cancel₀ hx.ne', one_smul]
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
  exact PParabolic.Analysis.Internal.inclusionInDoubleDual_surjective_of_continuousLinearEquiv
    e.symm.toContinuousLinearEquiv (PParabolic.FunctionSpaces.Internal.FiniteTargetLp.surjective_inclusionInDoubleDual ν p)

/-- Assuming `hX` and `hY` are surjective bidual maps, the bidual map on the
product is surjective. -/
private theorem product_bidual {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    (hY : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y)) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (X × Y)) := by
  let ix := ContinuousLinearMap.inl ℝ X Y
  let iy := ContinuousLinearMap.inr ℝ X Y
  let px := ContinuousLinearMap.fst ℝ X Y
  let py := ContinuousLinearMap.snd ℝ X Y
  let rx := (ContinuousLinearMap.compL ℝ (X × Y) X ℝ).flip px
  let ry := (ContinuousLinearMap.compL ℝ (X × Y) Y ℝ).flip py
  intro B
  obtain ⟨x, hx⟩ := hX (B.comp rx)
  obtain ⟨y, hy⟩ := hY (B.comp ry)
  refine ⟨(x,y), ?_⟩
  ext L
  have hdec : L = (L.comp ix).comp px + (L.comp iy).comp py := by
    apply ContinuousLinearMap.ext
    intro z
    change L z = L (z.1, 0) + L (0, z.2)
    rw [← map_add]
    simp only [Prod.mk_add_mk, add_zero, zero_add]
  have hex : B ((L.comp ix).comp px) = L (x, 0) := by
    have h := congrArg (fun T : StrongDual ℝ (StrongDual ℝ X) => T (L.comp ix)) hx
    exact h.symm
  have hey : B ((L.comp iy).comp py) = L (0, y) := by
    have h := congrArg (fun T : StrongDual ℝ (StrongDual ℝ Y) => T (L.comp iy)) hy
    exact h.symm
  change L (x,y) = B L
  calc
    L (x,y) = L (x,0) + L (0,y) := by
      rw [← map_add]
      simp only [Prod.mk_add_mk, add_zero, zero_add]
    _ = B ((L.comp ix).comp px) + B ((L.comp iy).comp py) := by rw [hex, hey]
    _ = B L := by rw [← map_add, ← hdec]

/-- For open `D`, the Sobolev class is complete, separable, and reflexive, with
the stated norm; its weak gradient is unique, and its zero-trace subspace is
closed and equals the closure of the supported smooth classes. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.SobolevFoundations.full_sobolev_banach {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    (∀ (u : PParabolic.Space n → ℝ) (g h : PParabolic.Space n → PParabolic.HilbertVec n),
      MemLp u p.q (volume.restrict D) → MemLp g p.q (volume.restrict D) → MemLp h p.q (volume.restrict D) →
      PParabolic.FunctionSpaces.HasWeakGradientOn D u (fun x i => g x i) →
      PParabolic.FunctionSpaces.HasWeakGradientOn D u (fun x i => h x i) → g =ᵐ[volume.restrict D] h) ∧
    IsClosed (PParabolic.FunctionSpaces.Internal.sobolevGraph p hD : Set (PParabolic.FunctionSpaces.SobolevLpPair p D)) ∧
    CompleteSpace (PParabolic.Sobolev p hD) ∧
    TopologicalSpace.SeparableSpace (PParabolic.Sobolev p hD) ∧
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (PParabolic.Sobolev p hD)) ∧
    (∀ z : PParabolic.Sobolev p hD,
      ‖z‖ = (‖z.val.fst‖ ^ p.val + ‖z.val.snd‖ ^ p.val) ^ (1 / p.val)) ∧
    Function.Injective (fun z : PParabolic.Sobolev p hD => z.val.fst) ∧
    IsClosed (PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD : Set (PParabolic.Sobolev p hD)) ∧
    (PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD : Set (PParabolic.Sobolev p hD)) =
      closure {z : PParabolic.Sobolev p hD | z.val ∈ PParabolic.FunctionSpaces.Internal.supportedSmoothPairs p D} := by
  let _ : Fact (p.q ≠ ⊤) := ⟨p.q_lt_top.ne⟩
  refine ⟨?_, PParabolic.FunctionSpaces.Internal.isClosed_sobolevGraph p hD, inferInstance, inferInstance, ?_,
    PParabolic.Sobolev.norm_eq p hD, PParabolic.Sobolev.value_injective p hD,
    PParabolic.FunctionSpaces.Internal.isClosed_zeroTraceSubspace p hD, PParabolic.FunctionSpaces.Internal.zeroTraceSubspace_eq_closure_supportedSmoothClasses p hD⟩
  · intro u g h _hu hg hh hwg hwh
    have hc := PParabolic.FunctionSpaces.Internal.weakGradient_eq_ae_of_memLp p hD
      (fun i => hg.eval_piLp i) (fun i => hh.eval_piLp i) hwg hwh
    filter_upwards [Filter.eventually_all.mpr hc] with x hx
    exact PiLp.ext hx
  · apply PParabolic.Analysis.Internal.inclusionInDoubleDual_surjective_closedSubmodule (PParabolic.FunctionSpaces.Internal.sobolevGraph p hD)
      (PParabolic.FunctionSpaces.Internal.isClosed_sobolevGraph p hD)
    let e := WithLp.prodContinuousLinearEquiv p.q ℝ
      (Lp ℝ p.q (volume.restrict D)) (Lp (PParabolic.HilbertVec n) p.q (volume.restrict D))
    exact PParabolic.Analysis.Internal.inclusionInDoubleDual_surjective_of_continuousLinearEquiv e.symm
      (Wiener.SobolevFoundations.product_bidual (Wiener.SobolevFoundations.sigmaFinite_lp_bidual (volume.restrict D) p)
        (Wiener.SobolevFoundations.sigmaFinite_lp_bidual (volume.restrict D) p))

end Wiener.SobolevFoundations
