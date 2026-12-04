/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
namespace Wiener
end Wiener
namespace Wiener.Analysis
end Wiener.Analysis


/-! Constancy on an interval from the actual zero distributional derivative. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace Wiener.Analysis

private theorem exists_test_antiderivative {b T : ℝ} (hbt : b < T)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ Ioo b T) (hi : ∫ x, f x = 0) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ Ioo b T ∧ deriv ψ = f := by
  let K := tsupport f ∪ {(b + T) / 2}
  have hK : IsCompact K := hc.union (isCompact_singleton)
  have hne : K.Nonempty := ⟨(b + T) / 2, Or.inr (mem_singleton _)⟩
  have hKI : K ⊆ Ioo b T := by
    rintro x (hx | hx)
    · exact hs hx
    · have hx' : x = (b + T) / 2 := mem_singleton_iff.mp hx
      subst x
      constructor <;> linarith only [hbt]
  obtain ⟨l, hl⟩ := hK.exists_isLeast hne
  obtain ⟨r, hr⟩ := hK.exists_isGreatest hne
  let a := (b + l) / 2
  let z := (r + T) / 2
  have hbl : b < l := (hKI hl.1).1
  have hrT : r < T := (hKI hr.1).2
  have hlr : l ≤ r := hr.2 hl.1
  have hba : b < a := by dsimp [a]; linarith only [hbl]
  have haz : a < z := by dsimp [a, z]; linarith only [hbl, hrT, hlr]
  have hzT : z < T := by dsimp [z]; linarith only [hrT]
  have hsf : Function.support f ⊆ Ioo a z := by
    intro x hx
    have hxK : x ∈ K := Or.inl (subset_tsupport f hx)
    have hxl := hl.2 hxK
    have hxr := hr.2 hxK
    constructor <;> dsimp [a, z] <;> linarith only [hxl, hxr, hbl, hrT]
  let ψ : ℝ → ℝ := fun x => ∫ t in a..x, f t
  have hd (x : ℝ) : HasDerivAt ψ (f x) x :=
    intervalIntegral.integral_hasDerivAt_right (hf.continuous.intervalIntegrable a x)
      hf.continuous.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuous.continuousAt
  have hder : deriv ψ = f := funext fun x => (hd x).deriv
  have hψ : ContDiff ℝ ∞ ψ := by
    apply contDiff_infty_iff_deriv.mpr
    exact ⟨fun x => (hd x).differentiableAt, hder.symm ▸ hf⟩
  have hz (x : ℝ) (hx : x ∉ Icc a z) : ψ x = 0 := by
    by_cases hxa : x ≤ a
    · apply intervalIntegral.integral_zero_ae
      filter_upwards [] with t ht
      rw [uIoc_of_ge hxa] at ht
      exact Function.notMem_support.mp (fun hft => (not_lt_of_ge ht.2) (hsf hft).1)
    · have hzx : z < x := by
        have : ¬ (a ≤ x ∧ x ≤ z) := hx
        exact lt_of_not_ge (fun hxz => this ⟨(lt_of_not_ge hxa).le, hxz⟩)
      exact (intervalIntegral.integral_eq_integral_of_support_subset
        (fun t ht => ⟨(hsf ht).1, (hsf ht).2.le.trans hzx.le⟩)).trans hi
  have hsψ : tsupport ψ ⊆ Icc a z := by
    apply closure_minimal
    · intro x hx
      by_contra hx'
      exact hx (hz x hx')
    · exact isClosed_Icc
  exact ⟨ψ, hψ, isCompact_Icc.of_isClosed_subset (isClosed_tsupport ψ) hsψ,
    fun x hx => ⟨hba.trans_le (hsψ hx).1, lt_of_le_of_lt (hsψ hx).2 hzT⟩, hder⟩


/-- A locally integrable Banach-valued function with zero distributional derivative
is almost everywhere constant on a nonempty open interval. No separability of the
ambient space or its dual is assumed. -/
theorem _root_.PParabolic.Analysis.Internal.Analysis.ae_eq_const_of_integral_deriv_smul_eq_zero
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {b T : ℝ} (hbt : b < T) {h : ℝ → X} (hh : LocallyIntegrable h volume)
    (hzero : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo b T → ∫ x, deriv φ x • h x = 0) :
    ∃ c : X, ∀ᵐ x, x ∈ Ioo b T → h x = c := by
  let m := (b + T) / 2
  let R := (T - b) / 4
  have hR : 0 < R := by dsimp [R]; linarith only [hbt]
  let bump : ContDiffBump m :=
    { rIn := R / 2, rOut := R, rIn_pos := half_pos hR,
      rIn_lt_rOut := half_lt_self hR }
  let η := bump.normed volume
  have hη : ContDiff ℝ ∞ η := bump.contDiff_normed
  have hηc : HasCompactSupport η := bump.hasCompactSupport_normed
  have hηi : ∫ x, η x = 1 := bump.integral_normed
  have hηs : tsupport η ⊆ Ioo b T := by
    rw [bump.tsupport_normed_eq]
    intro x hx
    rw [Real.closedBall_eq_Icc] at hx
    change m - R ≤ x ∧ x ≤ m + R at hx
    dsimp [m, R] at hx
    constructor <;> linarith only [hx.1, hx.2, hbt]
  let c : X := ∫ x, η x • h x
  have hηh := hh.integrable_smul_left_of_hasCompactSupport hη.continuous hηc
  have heq (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
      (hφs : tsupport φ ⊆ Ioo b T) :
      (∫ x, φ x • h x) = (∫ x, φ x) • c := by
    let A := ∫ x, φ x
    let g : ℝ → ℝ := fun x => φ x - A • η x
    have hg : ContDiff ℝ ∞ g := hφ.sub (hη.const_smul A)
    have hgc : HasCompactSupport g := hφc.sub (hηc.smul_left (f := fun _ => A))
    have hgs : tsupport g ⊆ Ioo b T := by
      intro x hx
      rcases tsupport_sub φ (fun x => A • η x) hx with hx | hx
      · exact hφs hx
      · exact hηs (tsupport_smul_subset_right (fun _ => A) η hx)
    have hgi : ∫ x, g x = 0 := by
      change (∫ x, φ x - A • η x) = 0
      rw [integral_sub (g := fun x => A • η x)
        (hφ.continuous.integrable_of_hasCompactSupport hφc)
        ((hη.continuous.integrable_of_hasCompactSupport hηc).smul A),
        integral_smul, hηi, smul_eq_mul, mul_one, sub_self]
    obtain ⟨ψ, hψ, hψc, hψs, hψd⟩ := Wiener.Analysis.exists_test_antiderivative hbt hg hgc hgs hgi
    have hz := hzero ψ hψ hψc hψs
    rw [hψd] at hz
    have hφh := hh.integrable_smul_left_of_hasCompactSupport hφ.continuous hφc
    have hexp : (fun x => g x • h x) =
        fun x => φ x • h x - A • (η x • h x) := by
      funext x
      exact (sub_smul _ _ _).trans (congrArg (fun z => φ x • h x - z) (smul_assoc _ _ _))
    rw [hexp] at hz
    rw [integral_sub (g := fun x => A • (η x • h x)) hφh (hηh.smul A),
      integral_smul] at hz
    exact sub_eq_zero.mp hz
  refine ⟨c, ?_⟩
  have htest : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo b T → ∫ x, φ x • (h x - c) = 0 := by
    intro φ hφ hφc hφs
    simp_rw [smul_sub]
    rw [integral_sub (hh.integrable_smul_left_of_hasCompactSupport hφ.continuous hφc)
      ((hφ.continuous.integrable_of_hasCompactSupport hφc).smul_const c),
      integral_smul_const, heq φ hφ hφc hφs, sub_self]
  have hz := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    ((hh.sub (locallyIntegrable_const c)).locallyIntegrableOn (Ioo b T)) htest
  filter_upwards [hz] with x hx hxI
  exact sub_eq_zero.mp (hx hxI)

end Wiener.Analysis
end
