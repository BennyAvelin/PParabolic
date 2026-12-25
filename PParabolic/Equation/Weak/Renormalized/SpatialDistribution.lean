/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Weak.Renormalized.MixedResidual
public import PParabolic.FunctionSpaces.Sobolev.Nonlinear.Composition
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Integral.Prod
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.Renormalized
end Wiener.LocalEnergy.Weak.Renormalized


/-! Spatial chains on compact joint nonlinear tests. Only spatial weak
derivatives occur. Time regularity is not a premise. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff
namespace Wiener.LocalEnergy.Weak.Renormalized

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.continuous_testSpatialGradient_C1 {n : ℕ} {q : PParabolic.Space n × ℝ → ℝ}
    (hq : ContDiff ℝ 1 q) : Continuous (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient q) :=
  (PParabolic.HilbertVec.ofVecL n).continuous.comp (continuous_pi fun i =>
    (hq.continuous_fderiv (by norm_num)).clm_apply continuous_const)

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.hasCompactSupport_testSpatialGradient {n : ℕ} {q : PParabolic.Space n × ℝ → ℝ}
    (hcq : HasCompactSupport q) : HasCompactSupport (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient q) := by
  apply HasCompactSupport.intro hcq.isCompact
  intro y hy
  apply PiLp.ext
  intro i
  change fderiv ℝ q y (PParabolic.FunctionSpaces.Internal.basisVec i,0) = 0
  exact image_eq_zero_of_notMem_tsupport (f := fun z => fderiv ℝ q z (PParabolic.FunctionSpaces.Internal.basisVec i,0))
    (fun hm => hy (tsupport_fderiv_apply_subset ℝ (PParabolic.FunctionSpaces.Internal.basisVec i,0) hm))

/-- C1 compact joint cutoffs have globally bounded actual physical gradients.
No higher smoothness is needed for the original nonlinear test. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.memLp_testSpatialGradient_C1 {n : ℕ} {q : PParabolic.Space n × ℝ → ℝ}
    (hq : ContDiff ℝ 1 q) (hcq : HasCompactSupport q) (r : ℝ≥0∞)
    (μ : Measure (PParabolic.Space n × ℝ)) [IsFiniteMeasureOnCompacts μ] :
    MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient q) r μ := by
  apply MemLp.of_eval_piLp
  intro i
  exact ((hq.continuous_fderiv (by norm_num)).clm_apply continuous_const).memLp_of_hasCompactSupport
    (hcq.fderiv_apply ℝ (PParabolic.FunctionSpaces.Internal.basisVec i, 0))

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tsupport_spatial_section_subset {n : ℕ}
    (q : PParabolic.Space n × ℝ → ℝ) (t : ℝ) :
    tsupport (fun x => q (x,t)) ⊆ (fun x => (x,t)) ⁻¹' tsupport q := by
  apply closure_minimal _
    (isClosed_closure.preimage (continuous_id.prodMk continuous_const))
  intro x hx
  exact subset_tsupport q hx

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.hasCompactSupport_spatial_section {n : ℕ}
    {q : PParabolic.Space n × ℝ → ℝ} (hc : HasCompactSupport q) (t : ℝ) :
    HasCompactSupport (fun x => q (x,t)) := by
  apply HasCompactSupport.intro (hc.image continuous_fst)
  intro x hx
  exact image_eq_zero_of_notMem_tsupport (fun hm => hx ⟨(x,t), hm, rfl⟩)

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.fderiv_spatial_section {n : ℕ} {q : PParabolic.Space n × ℝ → ℝ}
    (hq : Differentiable ℝ q) (x : PParabolic.Space n) (t : ℝ) (v : PParabolic.Space n) :
    fderiv ℝ (fun z => q (z,t)) x v = fderiv ℝ q (x,t) (v,0) := by
  have hd := (hq (x,t)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const t x))
  change HasFDerivAt (fun z => q (z,t)) _ x at hd
  rw [hd.fderiv]
  rfl

/-- Fubini upgrades actual AE spatial distribution identities to the exact
global joint spatial identity used by mixed norm density. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.spatialDistribution_of_ae_sections {n : ℕ} (p : PParabolic.Exponent)
    {f : PParabolic.Space n × ℝ → ℝ} {g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hf : MemLp f 2 volume) (hg : MemLp g p.q volume)
    (hw : ∀ᵐ t ∂volume, PParabolic.FunctionSpaces.HasWeakGradientOn univ (fun x => f (x,t))
      (fun x i => g (x,t) i)) : PParabolic.Equation.Internal.LocalEnergy.Weak.Density.HasSpatialDistributionGradient f g := by
  intro i φ hφ hcφ
  have hd : Continuous (fun z => fderiv ℝ φ z (PParabolic.FunctionSpaces.Internal.basisVec i, 0)) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdc : HasCompactSupport (fun z => fderiv ℝ φ z (PParabolic.FunctionSpaces.Internal.basisVec i, 0)) :=
    hcφ.fderiv_apply (𝕜 := ℝ) (PParabolic.FunctionSpaces.Internal.basisVec i, 0)
  have hleft : Integrable (fun z => f z * fderiv ℝ φ z (PParabolic.FunctionSpaces.Internal.basisVec i, 0)) volume :=
    hf.integrable_mul (hd.memLp_of_hasCompactSupport hdc : MemLp _ 2 volume)
  let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  have hright : Integrable (fun z => g z i * φ z) volume :=
    (hg.eval_piLp i).integrable_mul
      (hφ.continuous.memLp_of_hasCompactSupport hcφ : MemLp _ p.dual.q volume)
  rw [Measure.volume_eq_prod] at hleft hright ⊢
  rw [integral_prod_symm _ hleft, integral_prod_symm _ hright, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [hw] with t ht
  have hφt : ContDiff ℝ ∞ (fun x => φ (x,t)) :=
    hφ.comp (contDiff_id.prodMk contDiff_const)
  have he := ht i (fun x => φ (x,t)) hφt
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.hasCompactSupport_spatial_section hcφ t) (subset_univ _)
  simp only [Measure.restrict_univ,
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.fderiv_spatial_section (hφ.differentiable (by simp))] at he
  exact he

/-- Compact support inside a measurable region converts actual restricted Lp
membership into global membership without changing the representative. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.memLp_global_of_support {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {s : Set α} (hs : MeasurableSet s)
    {μ : Measure α} {q : ℝ≥0∞} {f : α → E}
    (hf : MemLp f q (μ.restrict s)) (hsf : Function.support f ⊆ s) :
    MemLp f q μ := by
  have heq : s.indicator f = f := indicator_eq_self.2 hsf
  exact heq ▸ ((memLp_indicator_iff_restrict hs.nullMeasurableSet).2 hf)

end Wiener.LocalEnergy.Weak.Renormalized
