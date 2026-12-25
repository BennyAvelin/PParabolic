/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Continuity.BackgroundSobolevLine
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Regularity
end Wiener.Resolutivity.Regularity


@[expose] public section

noncomputable section

namespace Wiener.Resolutivity.Regularity

open MeasureTheory Set Filter
open ContinuousLinearMap
open scoped ENNReal Topology

abbrev _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain (a b : ℝ) : Set (PParabolic.Space 1) :=
  {x | x 0 ∈ Ioo a b}

/-- The complete one-dimensional source slice estimate, on the interval and
zero-trace class on the interval. -/
theorem _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21_one_dimensional_slice_estimate (a b : ℝ) (p : PParabolic.Exponent)
    (u : PParabolic.FunctionSpaces.W10pFunction (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b) p.q)
    (hL2 : MemLp u.toW1pFunction.toFun 2
      (volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b))) :
    (∫⁻ x in PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b,
        ‖u.toW1pFunction.toFun x‖ₑ ^ (3 * p.val)) ≤
      ENNReal.ofReal (1 + 2 / p.conjugate) ^ p.val *
        (∫⁻ x in PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b,
          ‖u.toW1pFunction.grad x 0‖ₑ ^ p.val) *
        (∫⁻ x in PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b,
          ‖u.toW1pFunction.toFun x‖ₑ ^ (2 : ℝ)) ^ p.val ∧
    (∫⁻ x in PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b,
        ‖u.toW1pFunction.toFun x‖ₑ ^ (3 * p.val)) < ⊤ := by
  exact ⟨
    (PParabolic.Regularity.Internal.one_dimensional_zero_trace_slice_sobolev.{0}
      a b p (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b) rfl u hL2).2.2.2.1.1,
    (PParabolic.Regularity.Internal.one_dimensional_zero_trace_slice_sobolev.{0}
      a b p (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b) rfl u hL2).2.2.2.1.2.2.2⟩

/-- Zero extension of the source zero-trace approximants and identification of
its weak derivative. -/
def _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21ZeroExtensionConclusion (a b : ℝ) (p : PParabolic.Exponent)
    (u : PParabolic.FunctionSpaces.W10pFunction (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b) p.q) : Prop :=
    (∀ k : ℕ, ContDiff ℝ (⊤ : ℕ∞) (u.approx k) ∧
      HasCompactSupport (u.approx k) ∧
      tsupport (u.approx k) ⊆ PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b ∧
      (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b).indicator (u.approx k) = u.approx k ∧
      (∀ i : Fin 1, (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b).indicator
        (fun x => (fderiv ℝ (u.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec i)) =
          fun x => (fderiv ℝ (u.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec i))) ∧
    Tendsto (fun k => eLpNorm
      (fun x => u.approx k x -
        (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b).indicator u.toW1pFunction.toFun x)
      p.q volume) atTop (𝓝 0) ∧
    (∀ i : Fin 1, Tendsto (fun k => eLpNorm
      (fun x => (fderiv ℝ (u.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec i) -
        (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b).indicator
          (fun y => u.toW1pFunction.grad y i) x)
      p.q volume) atTop (𝓝 0)) ∧
    MemLp ((PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b).indicator u.toW1pFunction.toFun) p.q volume ∧
    PParabolic.FunctionSpaces.Internal.GradMemLpOn Set.univ p.q
      (fun x i => (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b).indicator
        (fun y => u.toW1pFunction.grad y i) x) ∧
    PParabolic.FunctionSpaces.HasWeakGradientOn Set.univ
      ((PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b).indicator u.toW1pFunction.toFun)
      (fun x i => (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b).indicator
        (fun y => u.toW1pFunction.grad y i) x) ∧
    MemLp ((PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b).indicator u.toW1pFunction.toFun) 2 volume

private theorem dr21_zero_extension_step (a b : ℝ) (p : PParabolic.Exponent)
    (u : PParabolic.FunctionSpaces.W10pFunction (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b) p.q)
    (hL2 : MemLp u.toW1pFunction.toFun 2
      (volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b))) :
    PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21ZeroExtensionConclusion a b p u := by
  have hDopen : IsOpen (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b) := by
    exact isOpen_Ioo.preimage (continuous_apply 0)
  have hDmeas : MeasurableSet (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b) := hDopen.measurableSet
  have happ := PParabolic.Regularity.Internal.w10p_one_dimensional_zero_extension_approximants hDmeas p u
  have hweak := PParabolic.Regularity.Internal.w10p_one_dimensional_zero_extension_weak_gradient hDmeas p u
  have hFp : MemLp
      ((PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b).indicator u.toW1pFunction.toFun) p.q volume :=
    (memLp_indicator_iff_restrict hDmeas.nullMeasurableSet).2 u.toW1pFunction.memLp
  have hGp : PParabolic.FunctionSpaces.Internal.GradMemLpOn Set.univ p.q
      (fun x i => (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b).indicator
        (fun y => u.toW1pFunction.grad y i) x) := by
    intro i
    change MemLp ((PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b).indicator
      (fun y => u.toW1pFunction.grad y i)) p.q
      (volume.restrict Set.univ)
    rw [Measure.restrict_univ]
    exact (memLp_indicator_iff_restrict hDmeas.nullMeasurableSet).2
      (u.toW1pFunction.gradMemLp i)
  have hF2 : MemLp
      ((PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b).indicator u.toW1pFunction.toFun) 2 volume :=
    (memLp_indicator_iff_restrict hDmeas.nullMeasurableSet).2 hL2
  rcases happ with ⟨happrox, ⟨hvalue, hgrad⟩⟩
  exact ⟨happrox, hvalue, hgrad, hFp, hGp, hweak, hF2⟩

/-- The child claim for the zero-extension and weak-derivative identification. -/
theorem _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21_zero_extension_claim (a b : ℝ) (p : PParabolic.Exponent)
    (u : PParabolic.FunctionSpaces.W10pFunction (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b) p.q)
    (hL2 : MemLp u.toW1pFunction.toFun 2
      (volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b))) :
    PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21ZeroExtensionConclusion a b p u :=
  Wiener.Resolutivity.Regularity.dr21_zero_extension_step a b p u hL2

/-- Simultaneous convolution approximation of the literal zero extension in
 the source Sobolev exponent and in L2, for every positive mollification radius
 and with the full δ → 0+ filter limits. The limit filter on positive radii is
 the comap of the source right-neighborhood filter along the subtype coercion. -/
def _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21MollificationConclusion (a b : ℝ) (p : PParabolic.Exponent)
    (u : PParabolic.FunctionSpaces.W10pFunction (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b) p.q) : Prop :=
    (∀ δ : ℝ, ∀ hδ : 0 < δ,
      ContDiff ℝ (⊤ : ℕ∞) (PParabolic.Analysis.Internal.SpatialLpMollification.smooth
        ⟨δ, hδ⟩
        ((PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b).indicator u.toW1pFunction.toFun)) ∧
      HasCompactSupport (PParabolic.Analysis.Internal.SpatialLpMollification.smooth
        ⟨δ, hδ⟩
        ((PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b).indicator u.toW1pFunction.toFun)) ∧
      (∀ x : PParabolic.Space 1,
        (fderiv ℝ (PParabolic.Analysis.Internal.SpatialLpMollification.smooth ⟨δ, hδ⟩
          ((PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b).indicator u.toW1pFunction.toFun)) x)
            (PParabolic.FunctionSpaces.Internal.basisVec 0) =
        PParabolic.Analysis.Internal.SpatialLpMollification.smooth ⟨δ, hδ⟩
          ((PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b).indicator
            (fun y => u.toW1pFunction.grad y 0)) x)) ∧
    Tendsto (fun δ : PParabolic.Analysis.Internal.SpatialLpMollification.Radius => eLpNorm
      (fun x => PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ
        ((PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b).indicator u.toW1pFunction.toFun) x -
        (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b).indicator u.toW1pFunction.toFun x)
      p.q volume)
      (Filter.comap (Subtype.val : PParabolic.Analysis.Internal.SpatialLpMollification.Radius → ℝ)
        (nhdsWithin 0 (Ioi 0))) (𝓝 0) ∧
    Tendsto (fun δ : PParabolic.Analysis.Internal.SpatialLpMollification.Radius => eLpNorm
      (fun x => PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ
        ((PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b).indicator u.toW1pFunction.toFun) x -
        (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b).indicator u.toW1pFunction.toFun x)
      2 volume)
      (Filter.comap (Subtype.val : PParabolic.Analysis.Internal.SpatialLpMollification.Radius → ℝ)
        (nhdsWithin 0 (Ioi 0))) (𝓝 0) ∧
    Tendsto (fun δ : PParabolic.Analysis.Internal.SpatialLpMollification.Radius => eLpNorm
      (fun x => PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ
        ((PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b).indicator
          (fun y => u.toW1pFunction.grad y 0)) x -
        (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b).indicator
          (fun y => u.toW1pFunction.grad y 0) x)
      p.q volume)
      (Filter.comap (Subtype.val : PParabolic.Analysis.Internal.SpatialLpMollification.Radius → ℝ)
        (nhdsWithin 0 (Ioi 0))) (𝓝 0)

private theorem dr21_mollification_step (a b : ℝ) (p : PParabolic.Exponent)
    (u : PParabolic.FunctionSpaces.W10pFunction (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b) p.q)
    (hL2 : MemLp u.toW1pFunction.toFun 2
      (volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b))) :
    PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21MollificationConclusion a b p u := by
  have hDopen : IsOpen (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b) := by
    exact isOpen_Ioo.preimage (continuous_apply 0)
  have hDmeas : MeasurableSet (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b) := hDopen.measurableSet
  let F : PParabolic.Space 1 → ℝ := (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b).indicator u.toW1pFunction.toFun
  let G : PParabolic.Space 1 → ℝ := (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b).indicator
    (fun y => u.toW1pFunction.grad y 0)
  have hFp : MemLp F p.q volume :=
    (memLp_indicator_iff_restrict hDmeas.nullMeasurableSet).2 u.toW1pFunction.memLp
  have hGp : MemLp G p.q volume := by
    exact (memLp_indicator_iff_restrict hDmeas.nullMeasurableSet).2
      (u.toW1pFunction.gradMemLp 0)
  let pTwo : PParabolic.Exponent := ⟨2, by norm_num⟩
  have hpTwo : pTwo.q = 2 := by simp [pTwo, PParabolic.Exponent.q]
  have hFtwo : MemLp F pTwo.q volume := by
    have h := (memLp_indicator_iff_restrict hDmeas.nullMeasurableSet).2 hL2
    simpa only [hpTwo] using h
  have hweak := PParabolic.Regularity.Internal.w10p_one_dimensional_zero_extension_weak_gradient
    hDmeas p u
  have hFcompact : HasCompactSupport F := by
    let K : Set (PParabolic.Space 1) := Set.pi Set.univ (fun _ : Fin 1 => Icc a b)
    have hK : IsCompact K := isCompact_univ_pi (fun _ => isCompact_Icc)
    have hDK : PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b ⊆ K := by
      intro x hx i hi
      have hi0 : i = 0 := Subsingleton.elim _ _
      subst i
      exact Ioo_subset_Icc_self hx
    have hsupport : Function.support F ⊆ K := by
      intro x hx
      have hne : F x ≠ 0 := Function.mem_support.mp hx
      have hxD : x ∈ PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b := by
        by_contra hnot
        exact hne (by simp [F, hnot])
      exact hDK hxD
    refine HasCompactSupport.intro hK ?_
    intro x hx
    apply Function.notMem_support.mp
    intro hs
    exact hx (hsupport hs)
  have hRad : Tendsto
      (fun δ : PParabolic.Analysis.Internal.SpatialLpMollification.Radius => (δ : ℝ))
      (Filter.comap (Subtype.val : PParabolic.Analysis.Internal.SpatialLpMollification.Radius → ℝ)
        (nhdsWithin 0 (Ioi 0))) (𝓝 0) := by
    have hval : Tendsto
        (Subtype.val : PParabolic.Analysis.Internal.SpatialLpMollification.Radius → ℝ)
        (Filter.comap (Subtype.val : PParabolic.Analysis.Internal.SpatialLpMollification.Radius → ℝ)
          (nhdsWithin 0 (Ioi 0)))
        (nhdsWithin 0 (Ioi 0)) := Filter.map_comap_le
    exact hval.mono_right nhdsWithin_le_nhds
  have hApprox (q : PParabolic.Exponent) {H : PParabolic.Space 1 → ℝ}
      (hH : MemLp H q.q volume) :
      Tendsto (fun δ : PParabolic.Analysis.Internal.SpatialLpMollification.Radius => eLpNorm
        (fun x => PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ H x - H x)
        q.q volume)
        (Filter.comap (Subtype.val : PParabolic.Analysis.Internal.SpatialLpMollification.Radius → ℝ)
          (nhdsWithin 0 (Ioi 0))) (𝓝 0) := by
    simpa only [PParabolic.Analysis.Internal.SpatialLpMollification.smooth] using
      (PParabolic.Analysis.Internal.SpatialLpMollification.tendsto_eLpNorm_convolution_sub
        (p := q) (f := H) (hf := hH)
        (κ := fun δ => PParabolic.Analysis.Internal.SpatialLpMollification.kernel 1 δ)
        (r := fun δ => δ.val)
        (fun δ => (PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_kernel 1 δ).continuous)
        (fun δ => PParabolic.Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel 1 δ)
        (fun δ x => PParabolic.Analysis.Internal.SpatialLpMollification.kernel_nonneg 1 δ x)
        (fun δ => PParabolic.Analysis.Internal.SpatialLpMollification.integral_kernel 1 δ) hRad
        (fun δ x hx => PParabolic.Analysis.Internal.SpatialLpMollification.norm_le_radius_of_kernel_ne_zero
          δ hx))
  have hApproxP : Tendsto (fun δ : PParabolic.Analysis.Internal.SpatialLpMollification.Radius => eLpNorm
      (fun x => PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ F x - F x)
      p.q volume)
      (Filter.comap (Subtype.val : PParabolic.Analysis.Internal.SpatialLpMollification.Radius → ℝ)
        (nhdsWithin 0 (Ioi 0))) (𝓝 0) := hApprox p hFp
  have hApproxTwo' : Tendsto
      (fun δ : PParabolic.Analysis.Internal.SpatialLpMollification.Radius => eLpNorm
        (fun x => PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ F x - F x)
        pTwo.q volume)
      (Filter.comap (Subtype.val : PParabolic.Analysis.Internal.SpatialLpMollification.Radius → ℝ)
        (nhdsWithin 0 (Ioi 0))) (𝓝 0) := hApprox pTwo hFtwo
  have hApproxTwo : Tendsto (fun δ : PParabolic.Analysis.Internal.SpatialLpMollification.Radius => eLpNorm
      (fun x => PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ F x - F x)
      2 volume)
      (Filter.comap (Subtype.val : PParabolic.Analysis.Internal.SpatialLpMollification.Radius → ℝ)
        (nhdsWithin 0 (Ioi 0))) (𝓝 0) := by
    simpa only [hpTwo] using hApproxTwo'
  have hApproxG : Tendsto (fun δ : PParabolic.Analysis.Internal.SpatialLpMollification.Radius => eLpNorm
      (fun x => PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ G x - G x)
      p.q volume)
      (Filter.comap (Subtype.val : PParabolic.Analysis.Internal.SpatialLpMollification.Radius → ℝ)
        (nhdsWithin 0 (Ioi 0))) (𝓝 0) := hApprox p hGp
  have hSmooth (δ : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) : ContDiff ℝ (⊤ : ℕ∞)
      (PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ F) :=
    PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_smooth p hFp δ
  have hCompact (δ : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) : HasCompactSupport
      (PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ F) :=
    (PParabolic.Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel 1 δ).convolution
      (lsmul ℝ ℝ) hFcompact
  have hDeriv (δ : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) (x : PParabolic.Space 1) :
      (fderiv ℝ (PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ F) x)
        (PParabolic.FunctionSpaces.Internal.basisVec 0) = PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ G x :=
    PParabolic.FunctionSpaces.Internal.SpatialLpMollification.fderiv_smooth_apply p hFp (hweak 0) δ x
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro δ hδ
    refine ⟨?_, ?_, ?_⟩
    · simpa only [F] using hSmooth ⟨δ, hδ⟩
    · simpa only [F] using hCompact ⟨δ, hδ⟩
    · intro x
      simpa only [F, G] using hDeriv ⟨δ, hδ⟩ x
  · simpa only [F] using hApproxP
  · simpa only [F] using hApproxTwo
  · simpa only [G] using hApproxG

/-- The child claim for mollification and its two norm limits. -/
theorem _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21_mollification_claim (a b : ℝ) (p : PParabolic.Exponent)
    (u : PParabolic.FunctionSpaces.W10pFunction (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b) p.q)
    (hL2 : MemLp u.toW1pFunction.toFun 2
      (volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b))) :
    PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21MollificationConclusion a b p u :=
  Wiener.Resolutivity.Regularity.dr21_mollification_step a b p u hL2

/-- Both displayed one-dimensional smooth pointwise Holder bounds. -/
private theorem dr21_smooth_estimate_step (p : PParabolic.Exponent) (f : ℝ → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f) (x : ℝ) :
    ‖f x‖ₑ ^ (1 + 2 / p.conjugate) ≤
      ENNReal.ofReal (1 + 2 / p.conjugate) *
        (∫⁻ y, ‖f y‖ₑ ^ (2 / p.conjugate) * ‖deriv f y‖ₑ) ∧
    ENNReal.ofReal (1 + 2 / p.conjugate) *
        (∫⁻ y, ‖f y‖ₑ ^ (2 / p.conjugate) * ‖deriv f y‖ₑ) ≤
      ENNReal.ofReal (1 + 2 / p.conjugate) *
        (∫⁻ y, ‖deriv f y‖ₑ ^ p.val) ^ (1 / p.val) *
        (∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ)) ^ (1 / p.conjugate) := by
  exact ⟨PParabolic.Regularity.Internal.one_dimensional_smooth_compact_fundamental_theorem_bound
      p f hf hfc x,
    PParabolic.Regularity.Internal.one_dimensional_smooth_compact_middle_holder_bound p f hf⟩

/-- The child claim for the fundamental-theorem/Hölder bound for smooth compact
support. -/
private theorem dr21_smooth_bound_claim (p : PParabolic.Exponent) (f : ℝ → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f) (x : ℝ) :
    ‖f x‖ₑ ^ (1 + 2 / p.conjugate) ≤
      ENNReal.ofReal (1 + 2 / p.conjugate) *
        (∫⁻ y, ‖f y‖ₑ ^ (2 / p.conjugate) * ‖deriv f y‖ₑ) ∧
    ENNReal.ofReal (1 + 2 / p.conjugate) *
        (∫⁻ y, ‖f y‖ₑ ^ (2 / p.conjugate) * ‖deriv f y‖ₑ) ≤
      ENNReal.ofReal (1 + 2 / p.conjugate) *
        (∫⁻ y, ‖deriv f y‖ₑ ^ p.val) ^ (1 / p.val) *
        (∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ)) ^ (1 / p.conjugate) :=
  dr21_smooth_estimate_step p f hf hfc x

/-- The full limit passage from smooth mollifications to the literal source
slice, with the source moment inequality and all three relevant finiteness
claims. -/
def _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21LimitPassageConclusion (a b : ℝ) (p : PParabolic.Exponent)
    (u : PParabolic.FunctionSpaces.W10pFunction (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b) p.q) : Prop :=
    (∀ f : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
      ∀ x : ℝ,
        ‖f x‖ₑ ^ (1 + 2 / p.conjugate) ≤
          ENNReal.ofReal (1 + 2 / p.conjugate) *
            (∫⁻ y, ‖f y‖ₑ ^ (2 / p.conjugate) * ‖deriv f y‖ₑ) ∧
        ENNReal.ofReal (1 + 2 / p.conjugate) *
            (∫⁻ y, ‖f y‖ₑ ^ (2 / p.conjugate) * ‖deriv f y‖ₑ) ≤
          ENNReal.ofReal (1 + 2 / p.conjugate) *
            (∫⁻ y, ‖deriv f y‖ₑ ^ p.val) ^ (1 / p.val) *
            (∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ)) ^ (1 / p.conjugate)) ∧
    (∃ σ : ℕ → ℕ, StrictMono σ ∧
      StrictAnti (fun k =>
        (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius (σ k)).val) ∧
      Tendsto (fun k =>
        (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius (σ k)).val) atTop (𝓝 0) ∧
      Tendsto (fun k => eLpNorm
        (PParabolic.Analysis.Internal.SpatialLpMollification.smooth
          (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius (σ k))
          ((PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b).indicator
            (fun y => u.toW1pFunction.grad y 0))) p.q volume)
        atTop (𝓝 (eLpNorm ((PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b).indicator
          (fun y => u.toW1pFunction.grad y 0)) p.q volume)) ∧
      Tendsto (fun k => eLpNorm
        (PParabolic.Analysis.Internal.SpatialLpMollification.smooth
          (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius (σ k))
          ((PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b).indicator u.toW1pFunction.toFun)) 2 volume)
        atTop (𝓝 (eLpNorm ((PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b).indicator
          u.toW1pFunction.toFun) 2 volume)) ∧
      (∀ᵐ x ∂volume, Tendsto
        (fun k => PParabolic.Analysis.Internal.SpatialLpMollification.smooth
          (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius (σ k))
          ((PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b).indicator u.toW1pFunction.toFun) x)
        atTop (𝓝 ((PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b).indicator
          u.toW1pFunction.toFun x)))) ∧
    (∀ᵐ x ∂volume,
      ‖(PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b).indicator u.toW1pFunction.toFun x‖ₑ ^
          (1 + 2 / p.conjugate) ≤
        ENNReal.ofReal (1 + 2 / p.conjugate) *
          (∫⁻ y, ‖(PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b).indicator
            (fun z => u.toW1pFunction.grad z 0) y‖ₑ ^ p.val) ^ (1 / p.val) *
          (∫⁻ y, ‖(PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b).indicator
            u.toW1pFunction.toFun y‖ₑ ^ (2 : ℝ)) ^ (1 / p.conjugate)) ∧
    p.val * (1 + 2 / p.conjugate) = 3 * p.val - 2 ∧
    (∫⁻ x in PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b,
        ‖u.toW1pFunction.toFun x‖ₑ ^ (3 * p.val)) ≤
      ENNReal.ofReal (1 + 2 / p.conjugate) ^ p.val *
        (∫⁻ x in PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b,
          ‖u.toW1pFunction.grad x 0‖ₑ ^ p.val) *
        (∫⁻ x in PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b,
          ‖u.toW1pFunction.toFun x‖ₑ ^ (2 : ℝ)) ^ p.val ∧
    (∫⁻ x in PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b,
        ‖u.toW1pFunction.grad x 0‖ₑ ^ p.val) < ⊤ ∧
    (∫⁻ x in PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b,
        ‖u.toW1pFunction.toFun x‖ₑ ^ (2 : ℝ)) < ⊤ ∧
    (∫⁻ x in PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b,
        ‖u.toW1pFunction.toFun x‖ₑ ^ (3 * p.val)) < ⊤

private theorem dr21_limit_passage_step (a b : ℝ) (p : PParabolic.Exponent)
    (u : PParabolic.FunctionSpaces.W10pFunction (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b) p.q)
    (hL2 : MemLp u.toW1pFunction.toFun 2
      (volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b))) :
    PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21LimitPassageConclusion a b p u := by
  have hpd : p.val * (1 + 2 / p.conjugate) = 3 * p.val - 2 := by
    have hpconj : p.conjugate = p.val / (p.val - 1) := by
      rfl
    have hp0 : p.val ≠ 0 := ne_of_gt p.pos
    rw [hpconj]
    field_simp [hp0]
    ring
  have hsmooth : ∀ f : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) f →
      HasCompactSupport f → ∀ x : ℝ,
        ‖f x‖ₑ ^ (1 + 2 / p.conjugate) ≤
          ENNReal.ofReal (1 + 2 / p.conjugate) *
            (∫⁻ y, ‖f y‖ₑ ^ (2 / p.conjugate) * ‖deriv f y‖ₑ) ∧
        ENNReal.ofReal (1 + 2 / p.conjugate) *
            (∫⁻ y, ‖f y‖ₑ ^ (2 / p.conjugate) * ‖deriv f y‖ₑ) ≤
          ENNReal.ofReal (1 + 2 / p.conjugate) *
            (∫⁻ y, ‖deriv f y‖ₑ ^ p.val) ^ (1 / p.val) *
            (∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ)) ^ (1 / p.conjugate) := by
    intro f hf hfc x
    exact dr21_smooth_estimate_step p f hf hfc x
  have hsub := PParabolic.Regularity.Internal.w10p_one_dimensional_zero_extension_mollifier_subsequence
    (show MeasurableSet (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b) from
      (isOpen_Ioo.preimage (continuous_apply 0)).measurableSet) p u hL2
  obtain ⟨σ, hσ, hanti, hradius, hgradNorm, hvalueNorm, hae, _, _, _⟩ := hsub
  have hpoint := PParabolic.Regularity.Internal.w10p_one_dimensional_zero_extension_pointwise_holder
    a b p (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b) rfl u hL2
  have hsource :
      (∫⁻ x in PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b,
        ‖u.toW1pFunction.toFun x‖ₑ ^ (3 * p.val)) ≤
      ENNReal.ofReal (1 + 2 / p.conjugate) ^ p.val *
        (∫⁻ x in PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b,
          ‖u.toW1pFunction.grad x 0‖ₑ ^ p.val) *
        (∫⁻ x in PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b,
          ‖u.toW1pFunction.toFun x‖ₑ ^ (2 : ℝ)) ^ p.val :=
    (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21_one_dimensional_slice_estimate a b p u hL2).1
  have hgradFin :
      (∫⁻ x in PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b,
        ‖u.toW1pFunction.grad x 0‖ₑ ^ p.val) < ⊤ := by
    have hpq0 : p.q ≠ 0 := by
      simp [PParabolic.Exponent.q, ENNReal.ofReal_eq_zero, not_le.mpr p.pos]
    have hpqtop : p.q ≠ ⊤ := by
      rw [PParabolic.Exponent.q]
      exact ENNReal.ofReal_ne_top
    have hm := u.toW1pFunction.gradMemLp 0
    have ht := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hpq0 hpqtop hm.eLpNorm_lt_top
    simpa only [p.q_toReal] using ht
  have hvalueFin :
      (∫⁻ x in PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b,
        ‖u.toW1pFunction.toFun x‖ₑ ^ (2 : ℝ)) < ⊤ := by
    have h2zero : (2 : ℝ≥0∞) ≠ 0 := by norm_num
    have h2top : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
    have ht := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top h2zero h2top hL2.eLpNorm_lt_top
    have h2real : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
    simpa only [h2real] using ht
  exact ⟨hsmooth, ⟨σ, hσ, hanti, hradius, hgradNorm, hvalueNorm, hae⟩,
    hpoint, hpd, hsource, hgradFin, hvalueFin,
    (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21_one_dimensional_slice_estimate a b p u hL2).2⟩

/-- The child claim for the almost-everywhere limit and finite source moments. -/
theorem _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21_limit_passage_claim (a b : ℝ) (p : PParabolic.Exponent)
    (u : PParabolic.FunctionSpaces.W10pFunction (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b) p.q)
    (hL2 : MemLp u.toW1pFunction.toFun 2
      (volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b))) :
    PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21LimitPassageConclusion a b p u :=
  Wiener.Resolutivity.Regularity.dr21_limit_passage_step a b p u hL2

end Wiener.Resolutivity.Regularity

end
