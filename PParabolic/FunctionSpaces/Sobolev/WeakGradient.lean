/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
Portions adapted from CoarseGraining (https://github.com/scottnarmstrong/CoarseGraining)
by Scott Armstrong, Tuomo Kuusi et al., Apache-2.0; see licenses/CoarseGraining-APACHE-2.0.txt.
-/

module

public import PParabolic.Analysis.Euclidean
public import PParabolic.Analysis.Exponent
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
namespace Wiener
end Wiener
namespace Wiener.HasWeakGradientOn
end Wiener.HasWeakGradientOn
namespace Wiener.HasWeakPartialDerivOn
end Wiener.HasWeakPartialDerivOn


/-!
# Distributional spatial derivatives

This module gives the literal test-function definition of a weak spatial
gradient on an open subset of `Wiener.Space n`. It also records uniqueness of
each locally integrable weak partial derivative up to almost-everywhere
equality and elementary transport across almost-everywhere equal
representatives.
-/

@[expose] public section

open scoped ENNReal

namespace Wiener

/-- The `i`th coordinate basis vector in the algebraic spatial carrier. -/
def _root_.PParabolic.FunctionSpaces.Internal.basisVec {n : ℕ} (i : Fin n) : PParabolic.Space n :=
  Pi.single i (1 : ℝ)

@[simp] theorem _root_.PParabolic.FunctionSpaces.Internal.basisVec_apply {n : ℕ} (i j : Fin n) :
    PParabolic.FunctionSpaces.Internal.basisVec i j = if j = i then 1 else 0 := by
  by_cases h : j = i
  · subst h
    simp [PParabolic.FunctionSpaces.Internal.basisVec]
  · simp [PParabolic.FunctionSpaces.Internal.basisVec, h]

/-- `gi` is the `i`th distributional derivative of `u` on `U`. -/
def _root_.PParabolic.FunctionSpaces.Internal.HasWeakPartialDerivOn {n : ℕ} (U : Set (PParabolic.Space n)) (i : Fin n)
    (u gi : PParabolic.Space n → ℝ) : Prop :=
  ∀ φ : PParabolic.Space n → ℝ,
    ContDiff ℝ (⊤ : ℕ∞) φ →
    HasCompactSupport φ →
    tsupport φ ⊆ U →
    ∫ x in U, u x * (fderiv ℝ φ x) (PParabolic.FunctionSpaces.Internal.basisVec i) ∂MeasureTheory.volume =
      -∫ x in U, gi x * φ x ∂MeasureTheory.volume

/-- `Du` is the coordinatewise distributional gradient of `u` on `U`. -/
def _root_.PParabolic.FunctionSpaces.HasWeakGradientOn {n : ℕ} (U : Set (PParabolic.Space n))
    (u : PParabolic.Space n → ℝ) (Du : PParabolic.Space n → PParabolic.Space n) : Prop :=
  ∀ i : Fin n, PParabolic.FunctionSpaces.Internal.HasWeakPartialDerivOn U i u (fun x => Du x i)

namespace HasWeakPartialDerivOn

/-- Transport a weak partial derivative across almost-everywhere equal value
and derivative representatives. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.HasWeakPartialDerivOn.congr_ae {n : ℕ} {U : Set (PParabolic.Space n)} {i : Fin n}
    {u v gi hi : PParabolic.Space n → ℝ}
    (huv : u =ᵐ[MeasureTheory.volume.restrict U] v)
    (hgh : gi =ᵐ[MeasureTheory.volume.restrict U] hi)
    (hgi : PParabolic.FunctionSpaces.Internal.HasWeakPartialDerivOn U i u gi) :
    PParabolic.FunctionSpaces.Internal.HasWeakPartialDerivOn U i v hi := by
  intro φ hφ_smooth hφ_compact hφ_sub
  calc
    ∫ x in U, v x * (fderiv ℝ φ x) (PParabolic.FunctionSpaces.Internal.basisVec i) ∂MeasureTheory.volume =
        ∫ x in U, u x * (fderiv ℝ φ x) (PParabolic.FunctionSpaces.Internal.basisVec i) ∂MeasureTheory.volume := by
          apply MeasureTheory.integral_congr_ae
          filter_upwards [huv] with x hx
          rw [hx]
    _ = -∫ x in U, gi x * φ x ∂MeasureTheory.volume :=
      hgi φ hφ_smooth hφ_compact hφ_sub
    _ = -∫ x in U, hi x * φ x ∂MeasureTheory.volume := by
      congr 1
      apply MeasureTheory.integral_congr_ae
      filter_upwards [hgh] with x hx
      rw [hx]

/-- Weak partial derivatives are unique almost everywhere on open sets. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.HasWeakPartialDerivOn.ae_eq {n : ℕ} {U : Set (PParabolic.Space n)} (hU : IsOpen U)
    {i : Fin n} {u gi hi : PParabolic.Space n → ℝ}
    (hgiLoc : MeasureTheory.LocallyIntegrableOn gi U MeasureTheory.volume)
    (hhiLoc : MeasureTheory.LocallyIntegrableOn hi U MeasureTheory.volume)
    (hgi : PParabolic.FunctionSpaces.Internal.HasWeakPartialDerivOn U i u gi)
    (hhi : PParabolic.FunctionSpaces.Internal.HasWeakPartialDerivOn U i u hi) :
    gi =ᵐ[MeasureTheory.volume.restrict U] hi := by
  have hdiff_zero :
      ∀ᵐ x ∂MeasureTheory.volume, x ∈ U → gi x - hi x = 0 := by
    refine hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (f := fun x => gi x - hi x) (hgiLoc.sub hhiLoc) ?_
    intro φ hφ_smooth hφ_compact hφ_sub
    have hφ_cont : Continuous φ := hφ_smooth.continuous
    have hgi_K :
        MeasureTheory.IntegrableOn gi (tsupport φ) MeasureTheory.volume :=
      hgiLoc.integrableOn_compact_subset hφ_sub hφ_compact.isCompact
    have hhi_K :
        MeasureTheory.IntegrableOn hi (tsupport φ) MeasureTheory.volume :=
      hhiLoc.integrableOn_compact_subset hφ_sub hφ_compact.isCompact
    have hgiφ_K :
        MeasureTheory.IntegrableOn (fun x => gi x * φ x) (tsupport φ)
          MeasureTheory.volume := by
      simpa [smul_eq_mul] using
        hgi_K.smul_continuousOn hφ_cont.continuousOn hφ_compact.isCompact
    have hhiφ_K :
        MeasureTheory.IntegrableOn (fun x => hi x * φ x) (tsupport φ)
          MeasureTheory.volume := by
      simpa [smul_eq_mul] using
        hhi_K.smul_continuousOn hφ_cont.continuousOn hφ_compact.isCompact
    have hgiφ_zero :
        ∀ x ∈ U \ tsupport φ, gi x * φ x = 0 := by
      intro x hx
      simp [image_eq_zero_of_notMem_tsupport hx.2]
    have hhiφ_zero :
        ∀ x ∈ U \ tsupport φ, hi x * φ x = 0 := by
      intro x hx
      simp [image_eq_zero_of_notMem_tsupport hx.2]
    have hgi_int :
        MeasureTheory.Integrable (fun x => gi x * φ x)
          (MeasureTheory.volume.restrict U) := by
      simpa [MeasureTheory.IntegrableOn] using
        hgiφ_K.of_forall_sdiff_eq_zero hU.measurableSet hgiφ_zero
    have hhi_int :
        MeasureTheory.Integrable (fun x => hi x * φ x)
          (MeasureTheory.volume.restrict U) := by
      simpa [MeasureTheory.IntegrableOn] using
        hhiφ_K.of_forall_sdiff_eq_zero hU.measurableSet hhiφ_zero
    have hset_eq :
        ∫ x in U, gi x * φ x ∂MeasureTheory.volume =
          ∫ x in U, hi x * φ x ∂MeasureTheory.volume := by
      have hgi' := hgi φ hφ_smooth hφ_compact hφ_sub
      have hhi' := hhi φ hφ_smooth hφ_compact hφ_sub
      apply neg_injective
      rw [← hgi', ← hhi']
    have hset_zero :
        ∫ x in U, φ x * (gi x - hi x) ∂MeasureTheory.volume = 0 := by
      calc
        ∫ x in U, φ x * (gi x - hi x) ∂MeasureTheory.volume =
            ∫ x in U, (gi x * φ x - hi x * φ x) ∂MeasureTheory.volume := by
              apply MeasureTheory.setIntegral_congr_fun hU.measurableSet
              intro x hx
              ring
        _ = ∫ x in U, gi x * φ x ∂MeasureTheory.volume -
              ∫ x in U, hi x * φ x ∂MeasureTheory.volume := by
                rw [MeasureTheory.integral_sub hgi_int hhi_int]
        _ = 0 := by rw [hset_eq, sub_self]
    have hzero_out :
        ∀ x, x ∉ U → φ x * (gi x - hi x) = 0 := by
      intro x hx
      have hx_notin : x ∉ tsupport φ := fun hx' => hx (hφ_sub hx')
      simp [image_eq_zero_of_notMem_tsupport hx_notin]
    calc
      ∫ x, φ x • (gi x - hi x) ∂MeasureTheory.volume =
          ∫ x, φ x * (gi x - hi x) ∂MeasureTheory.volume := by
            simp [smul_eq_mul]
      _ = ∫ x in U, φ x * (gi x - hi x) ∂MeasureTheory.volume := by
            rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hzero_out]
      _ = 0 := hset_zero
  rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' hU.measurableSet]
  filter_upwards [hdiff_zero] with x hx hxu
  exact sub_eq_zero.mp (hx hxu)

end HasWeakPartialDerivOn

/-- Transport a weak gradient across almost-everywhere equal value and
coordinate-gradient representatives. -/
theorem _root_.PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae {n : ℕ} {U : Set (PParabolic.Space n)}
    {u v : PParabolic.Space n → ℝ} {Du Dv : PParabolic.Space n → PParabolic.Space n}
    (huv : u =ᵐ[MeasureTheory.volume.restrict U] v)
    (hgrad : ∀ i : Fin n,
      (fun x => Du x i) =ᵐ[MeasureTheory.volume.restrict U] fun x => Dv x i)
    (hu : PParabolic.FunctionSpaces.HasWeakGradientOn U u Du) :
    PParabolic.FunctionSpaces.HasWeakGradientOn U v Dv := by
  intro i
  exact (hu i).congr_ae huv (hgrad i)

/-- Transport a weak gradient across almost-everywhere equal representatives.

This top-level spelling is the interface used by the concrete Sobolev graph.
-/
theorem _root_.PParabolic.FunctionSpaces.Internal.weakGradient_congr_ae {n : ℕ} {U : Set (PParabolic.Space n)}
    {u v : PParabolic.Space n → ℝ} {g h : PParabolic.Space n → PParabolic.Space n}
    (huv : u =ᵐ[MeasureTheory.volume.restrict U] v)
    (hgh : ∀ i,
      (fun x => g x i) =ᵐ[MeasureTheory.volume.restrict U] fun x => h x i)
    (hu : PParabolic.FunctionSpaces.HasWeakGradientOn U u g) :
    PParabolic.FunctionSpaces.HasWeakGradientOn U v h :=
  (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := hu) huv hgh)

/-- A finite-exponent `Lp` representative is locally integrable on its open
spatial domain. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.memLp_locallyIntegrableOn {n : ℕ} {U : Set (PParabolic.Space n)} (hU : IsOpen U)
    (p : PParabolic.Exponent) {f : PParabolic.Space n → ℝ}
    (hf : MeasureTheory.MemLp f p.q
      (MeasureTheory.volume.restrict U)) :
    MeasureTheory.LocallyIntegrableOn f U MeasureTheory.volume := by
  have hp : (1 : ℝ≥0∞) ≤ p.q := (inferInstance : Fact (1 ≤ p.q)).out
  have hlocal := (hf.locallyIntegrable hp).locallyIntegrableOn U
  have hmeasure :
      MeasureTheory.volume.restrict U ≤
        (MeasureTheory.volume.restrict U).restrict U := by
    rw [MeasureTheory.Measure.restrict_restrict hU.measurableSet]
    simp
  exact hlocal.mono_measure' hmeasure

/-- Finite-exponent `Lp` weak gradients of one representative are unique
almost everywhere, coordinate by coordinate. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.weakGradient_eq_ae_of_memLp {n : ℕ} {U : Set (PParabolic.Space n)} (p : PParabolic.Exponent)
    (hU : IsOpen U) {u : PParabolic.Space n → ℝ} {g h : PParabolic.Space n → PParabolic.Space n}
    (hg : ∀ i, MeasureTheory.MemLp (fun x => g x i) p.q
      (MeasureTheory.volume.restrict U))
    (hh : ∀ i, MeasureTheory.MemLp (fun x => h x i) p.q
      (MeasureTheory.volume.restrict U))
    (hgu : PParabolic.FunctionSpaces.HasWeakGradientOn U u g)
    (hhu : PParabolic.FunctionSpaces.HasWeakGradientOn U u h) :
    ∀ i, (fun x => g x i) =ᵐ[MeasureTheory.volume.restrict U]
      fun x => h x i := by
  intro i
  exact PParabolic.FunctionSpaces.Internal.HasWeakPartialDerivOn.ae_eq hU
    (PParabolic.FunctionSpaces.Internal.memLp_locallyIntegrableOn hU p (hg i))
    (PParabolic.FunctionSpaces.Internal.memLp_locallyIntegrableOn hU p (hh i)) (hgu i) (hhu i)

end Wiener
