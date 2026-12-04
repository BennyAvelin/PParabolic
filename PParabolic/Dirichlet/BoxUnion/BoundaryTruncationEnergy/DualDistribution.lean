/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import PParabolic.Analysis.ZeroDistributionalDerivative
import PParabolic.FunctionSpaces.GelfandTriple.GelfandPrimitive
import PParabolic.Existence.Rothe.Variational.GelfandEulerEstimate
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- Scalar smooth-time tests determine an integrable dual-valued profile on
an open interval, with one common exceptional set for all graph vectors. -/
private theorem dual_profile_ae_eq_zero_of_time_tests {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {a b : ℝ}
    (f : ℝ → StrongDual ℝ V) (hf : IntegrableOn f (Ioo a b) volume)
    (htest : ∀ (v : V) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ t in Ioo a b, φ t * f t v) = 0) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), f t = 0 := by
  have hzero : ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ t, φ t • f t) = 0 := by
    intro φ hφ hc hs
    have hi : Integrable (fun t => φ t • f t) (volume.restrict (Ioo a b)) := by
      have hm : MemLp φ ∞ (volume.restrict (Ioo a b)) :=
        (hφ.continuous.memLp_of_hasCompactSupport hc).restrict _
      exact hf.smul_of_top_right hm
    have hsub : (∫ t, φ t • f t) = ∫ t in Ioo a b, φ t • f t := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro t ht
      rw [image_eq_zero_of_notMem_tsupport (fun hx => ht (hs hx)), zero_smul]
    rw [hsub]
    ext v
    rw [ContinuousLinearMap.integral_apply hi]
    simpa using htest v φ hφ hc hs
  have h := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hf.locallyIntegrableOn hzero
  filter_upwards [ae_restrict_of_ae h, ae_restrict_mem measurableSet_Ioo] with t ht hmem
  exact ht hmem

/-- Two integrable dual profiles agreeing against all smooth time tests agree
as functionals almost everywhere, simultaneously on all vectors. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dual_profiles_ae_eq_of_time_tests {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {a b : ℝ}
    (f g : ℝ → StrongDual ℝ V) (hf : IntegrableOn f (Ioo a b) volume)
    (hg : IntegrableOn g (Ioo a b) volume)
    (htest : ∀ (v : V) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ t in Ioo a b, φ t * f t v) = ∫ t in Ioo a b, φ t * g t v) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), f t = g t := by
  have hd := Wiener.Resolutivity.Dirichlet.dual_profile_ae_eq_zero_of_time_tests (fun t => f t-g t) (hf.sub hg) (by
    intro v φ hφ hc hs
    have hm : MemLp φ ∞ (volume.restrict (Ioo a b)) :=
      (hφ.continuous.memLp_of_hasCompactSupport hc).restrict _
    have hfv : Integrable (fun t => f t v) (volume.restrict (Ioo a b)) :=
      ((ContinuousLinearMap.apply ℝ ℝ) v).integrable_comp hf
    have hgv : Integrable (fun t => g t v) (volume.restrict (Ioo a b)) :=
      ((ContinuousLinearMap.apply ℝ ℝ) v).integrable_comp hg
    have hif : Integrable (fun t => φ t * f t v) (volume.restrict (Ioo a b)) :=
      hfv.mul_of_top_right hm
    have hig : Integrable (fun t => φ t * g t v) (volume.restrict (Ioo a b)) :=
      hgv.mul_of_top_right hm
    calc
      _ = ∫ t in Ioo a b, (φ t * f t v - φ t * g t v) := by
        congr 1
        funext t
        change φ t * (f t v - g t v) = _
        ring
      _ = 0 := by rw [integral_sub hif hig, htest v φ hφ hc hs, sub_self])
  filter_upwards [hd] with t ht
  exact sub_eq_zero.mp ht

end Wiener.Resolutivity.Dirichlet
