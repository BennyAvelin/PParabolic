/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.Sobolev.SobolevClasses
public import PParabolic.Analysis.SmoothCompactCutoff
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
namespace Wiener
end Wiener
namespace Wiener.CompactSobolev
end Wiener.CompactSobolev


/-! Restriction, locality and genuine zero extension for full Sobolev functions
whose values vanish almost everywhere outside a compact subset of the domain. -/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Wiener.CompactSobolev

/-- Restriction preserves the literal distributional gradient. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.CompactSobolev.weakGradient_mono {n : ℕ} {D U : Set (PParabolic.Space n)}
    {u : PParabolic.Space n → ℝ} {g : PParabolic.Space n → PParabolic.Space n} (hUD : U ⊆ D)
    (hw : PParabolic.FunctionSpaces.HasWeakGradientOn D u g) : PParabolic.FunctionSpaces.HasWeakGradientOn U u g := by
  intro i φ hφ hc hs
  have hds := (tsupport_fderiv_apply_subset ℝ (PParabolic.FunctionSpaces.Internal.basisVec i) (f := φ)).trans hs
  have hl (S : Set (PParabolic.Space n)) (hUS : U ⊆ S) :
      (∫ x in S, u x * fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i)) =
        ∫ x, u x * fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun hy => hx (hUS (hds hy))), mul_zero]
  have hr (S : Set (PParabolic.Space n)) (hUS : U ⊆ S) :
      (∫ x in S, g x i * φ x) = ∫ x, g x i * φ x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun hy => hx (hUS (hs hy))), mul_zero]
  rw [hl U Subset.rfl, hr U Subset.rfl, ← hl D hUD, ← hr D hUD]
  exact hw i φ hφ hc (hs.trans hUD)

/-- On an open region where the value is zero, uniqueness forces every
coordinate of the physical weak gradient to be zero. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.CompactSobolev.weakGradient_zero_off_closed {n : ℕ} (p : PParabolic.Exponent)
    {D K : Set (PParabolic.Space n)} (ho : IsOpen D) (hK : IsClosed K)
    {u : PParabolic.Space n → ℝ} {g : PParabolic.Space n → PParabolic.Space n}
    (hg : ∀ i, MemLp (fun x => g x i) p.q (volume.restrict D))
    (hw : PParabolic.FunctionSpaces.HasWeakGradientOn D u g)
    (hu : ∀ᵐ x ∂volume.restrict D, x ∉ K → u x = 0) :
    ∀ i, ∀ᵐ x ∂volume.restrict D, x ∉ K → g x i = 0 := by
  let U := D \ K
  have hU : IsOpen U := ho.sdiff hK
  have hUD : U ⊆ D := sdiff_subset
  have hv : u =ᵐ[volume.restrict U] (fun _ => (0 : ℝ)) := by
    filter_upwards [hu.filter_mono (ae_mono (Measure.restrict_mono hUD le_rfl)),
      ae_restrict_mem hU.measurableSet] with x hx hxU
    exact hx hxU.2
  have hwU : PParabolic.FunctionSpaces.HasWeakGradientOn U (fun _ => (0 : ℝ)) g :=
    (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := (PParabolic.FunctionSpaces.Internal.CompactSobolev.weakGradient_mono hUD hw)) hv (fun _ => EventuallyEq.rfl))
  have hz : PParabolic.FunctionSpaces.HasWeakGradientOn U (fun _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) := by
    intro i φ hφ hc hs
    simp only [zero_mul, integral_zero, neg_zero]
  intro i
  have hi := PParabolic.FunctionSpaces.Internal.weakGradient_eq_ae_of_memLp p hU
    (fun j => (hg j).mono_measure (Measure.restrict_mono hUD le_rfl))
    (fun _ => MemLp.zero) hwU hz i
  have hi' := (ae_restrict_iff' hU.measurableSet).1 hi
  apply (ae_restrict_iff' ho.measurableSet).2
  filter_upwards [hi'] with x hx hxD hxK
  exact hx ⟨hxD, hxK⟩

/-- The literal zero extension has the zero-extended physical gradient.
The proof constructs a smooth compact cutoff internally and uses locality;
no trace, extension, or approximation assertion is assumed. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.CompactSobolev.weakGradient_zeroExtension {n : ℕ} (p : PParabolic.Exponent)
    {D K : Set (PParabolic.Space n)} (ho : IsOpen D) (hK : IsCompact K) (hKD : K ⊆ D)
    (u : PParabolic.FunctionSpaces.W1pFunction D p.q)
    (hu : ∀ᵐ x ∂volume.restrict D, x ∉ K → u.toFun x = 0) :
    PParabolic.FunctionSpaces.HasWeakGradientOn univ (D.indicator u.toFun)
      (fun x i => D.indicator (fun y => u.grad y i) x) := by
  obtain ⟨χ, hχ, hcχ, hsχ, _, hχ1⟩ := PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hK ho hKD
  have hχone (x : PParabolic.Space n) (hx : x ∈ K) : χ x = 1 :=
    subset_of_mem_nhdsSet hχ1 hx
  have hχderiv (x : PParabolic.Space n) (hx : x ∈ K) : fderiv ℝ χ x = 0 := by
    have he : χ =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) :=
      eventually_nhdsSet_iff_forall.1 hχ1 x hx
    exact he.fderiv_eq.trans (fderiv_const_apply _)
  have hg := PParabolic.FunctionSpaces.Internal.CompactSobolev.weakGradient_zero_off_closed p ho hK.isClosed u.gradMemLp
    u.hasWeakGradient hu
  intro i φ hφ hcφ _
  have hd (x : PParabolic.Space n) : fderiv ℝ (χ * φ) x (PParabolic.FunctionSpaces.Internal.basisVec i) =
      fderiv ℝ χ x (PParabolic.FunctionSpaces.Internal.basisVec i) * φ x + χ x * fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i) := by
    rw [fderiv_mul ((hχ.differentiable (by norm_num)).differentiableAt)
      ((hφ.differentiable (by norm_num)).differentiableAt)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hl : (∫ x in D, u.toFun x * fderiv ℝ (χ * φ) x (PParabolic.FunctionSpaces.Internal.basisVec i)) =
      ∫ x in D, u.toFun x * fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i) := by
    apply integral_congr_ae
    filter_upwards [hu] with x hx
    by_cases hxK : x ∈ K
    · rw [hd, hχderiv x hxK, zero_apply, zero_mul, zero_add, hχone x hxK, one_mul]
    · rw [hx hxK, zero_mul, zero_mul]
  have hr : (∫ x in D, u.grad x i * (χ * φ) x) = ∫ x in D, u.grad x i * φ x := by
    apply integral_congr_ae
    filter_upwards [hg i] with x hx
    by_cases hxK : x ∈ K
    · rw [Pi.mul_apply, hχone x hxK, one_mul]
    · rw [hx hxK, zero_mul, zero_mul]
  have ht := u.hasWeakGradient i (χ * φ) (hχ.mul hφ) hcχ.mul_right
    (tsupport_mul_subset_left.trans hsχ)
  rw [hl, hr] at ht
  simp only [Measure.restrict_univ]
  have hleft : (fun x => D.indicator u.toFun x * fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i)) =
      D.indicator (fun x => u.toFun x * fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i)) := by
    funext x
    by_cases hx : x ∈ D
    · simp only [indicator_of_mem hx]
    · simp only [indicator_of_notMem hx, zero_mul]
  have hright : (fun x => D.indicator (fun y => u.grad y i) x * φ x) =
      D.indicator (fun x => u.grad x i * φ x) := by
    funext x
    by_cases hx : x ∈ D
    · simp only [indicator_of_mem hx]
    · simp only [indicator_of_notMem hx, zero_mul]
  rw [hleft, hright, integral_indicator ho.measurableSet,
    integral_indicator ho.measurableSet]
  exact ht

/-- A full Sobolev witness with compact interior AE support extends globally
with exactly the zero-extended value and coordinate gradient. -/
@[expose] noncomputable def _root_.PParabolic.FunctionSpaces.Internal.CompactSobolev.zeroExtension {n : ℕ} (p : PParabolic.Exponent)
    {D K : Set (PParabolic.Space n)} (ho : IsOpen D) (hK : IsCompact K) (hKD : K ⊆ D)
    (u : PParabolic.FunctionSpaces.W1pFunction D p.q)
    (hu : ∀ᵐ x ∂volume.restrict D, x ∉ K → u.toFun x = 0) :
    PParabolic.FunctionSpaces.W1pFunction (univ : Set (PParabolic.Space n)) p.q where
  toFun := D.indicator u.toFun
  grad := fun x i => D.indicator (fun y => u.grad y i) x
  memLp := ((memLp_indicator_iff_restrict ho.measurableSet.nullMeasurableSet).2 u.memLp).restrict univ
  gradMemLp := fun i =>
    ((memLp_indicator_iff_restrict ho.measurableSet.nullMeasurableSet).2 (u.gradMemLp i)).restrict univ
  hasWeakGradient := PParabolic.FunctionSpaces.Internal.CompactSobolev.weakGradient_zeroExtension p ho hK hKD u hu

@[simp] theorem _root_.PParabolic.FunctionSpaces.Internal.CompactSobolev.zeroExtension_toFun {n : ℕ} (p : PParabolic.Exponent)
    {D K : Set (PParabolic.Space n)} (ho : IsOpen D) (hK : IsCompact K) (hKD : K ⊆ D)
    (u : PParabolic.FunctionSpaces.W1pFunction D p.q)
    (hu : ∀ᵐ x ∂volume.restrict D, x ∉ K → u.toFun x = 0) :
    (PParabolic.FunctionSpaces.Internal.CompactSobolev.zeroExtension p ho hK hKD u hu).toFun = D.indicator u.toFun := rfl

@[simp] theorem _root_.PParabolic.FunctionSpaces.Internal.CompactSobolev.zeroExtension_grad {n : ℕ} (p : PParabolic.Exponent)
    {D K : Set (PParabolic.Space n)} (ho : IsOpen D) (hK : IsCompact K) (hKD : K ⊆ D)
    (u : PParabolic.FunctionSpaces.W1pFunction D p.q)
    (hu : ∀ᵐ x ∂volume.restrict D, x ∉ K → u.toFun x = 0) :
    (PParabolic.FunctionSpaces.Internal.CompactSobolev.zeroExtension p ho hK hKD u hu).grad =
      (fun x i => D.indicator (fun y => u.grad y i) x) := rfl

end Wiener.CompactSobolev
