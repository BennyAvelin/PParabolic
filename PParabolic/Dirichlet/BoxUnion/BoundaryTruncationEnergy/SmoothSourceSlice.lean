/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.SmoothSlice
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Set Filter MeasureTheory Wiener.Evolution
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- A localized positive-part graph supplies the smooth test on an original
source slice, including the source value and original correction gradient. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.smooth_entropy_localized_source_slice {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (u q : PParabolic.MixedGraph p hD) (f g : PParabolic.Space n → ℝ) (k : ℝ)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hgc : HasCompactSupport g)
    (hq : (q.val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => max (u.val.snd x + g x) 0)
    (φ : PParabolic.Space n → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcφ : HasCompactSupport φ)
    (hnear : ∀ x ∈ D, x ∈ tsupport φ → g =ᶠ[𝓝 x] fun y => f y - k)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ w : PParabolic.FunctionSpaces.W10pFunction D p.q,
      (w.toFun =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => φ x * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ (u.val.snd x + f x-k)) ∧
      (∀ i : Fin n, (fun x => w.grad x i) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
        φ x * (deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ) (u.val.snd x + f x-k) *
          (if k < u.val.snd x + f x then u.val.fst.val.snd x i + fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i) else 0)) +
        PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ (u.val.snd x + f x-k) * fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i)) ∧
      (∀ m, tsupport (w.approx m) ⊆ D) ∧
      Tendsto (fun m => eLpNorm (fun x => w.approx m x - w.toFun x)
        p.q (PParabolic.FunctionSpaces.spatialMeasure D)) atTop (𝓝 0) ∧
      ∀ i : Fin n, Tendsto (fun m => eLpNorm (fun x =>
        fderiv ℝ (w.approx m) x (PParabolic.FunctionSpaces.Internal.basisVec i) - w.grad x i)
          p.q (PParabolic.FunctionSpaces.spatialMeasure D)) atTop (𝓝 0) := by
  obtain ⟨v, hv, hvg⟩ := q.val.fst.property
  have hcoh : ((q.val.fst.val.fst : PParabolic.Space n → ℝ)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] q.val.snd := q.property
  have hvpos : v.toFun =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => max (u.val.snd x + g x) 0 :=
    hv.symm.trans (hcoh.trans hq)
  have hfield := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.ordered_positive_graph_gradient p hD u q g hg hgc hq
  have hvgrad (i : Fin n) : (fun x => v.grad x i) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => if 0 < u.val.snd x + g x then
        u.val.fst.val.snd x i + fderiv ℝ g x (PParabolic.FunctionSpaces.Internal.basisVec i) else 0 := by
    filter_upwards [hvg, hfield] with x hvx hfx
    have he := congrArg (fun z : PParabolic.HilbertVec n => z i) hvx
    change (q.val.fst.val.snd x i) = v.grad x i at he
    rw [← he, hfx]
    by_cases h : 0 < u.val.snd x + g x <;> simp [h, PParabolic.FunctionSpaces.smoothSpatialGradient]
  have ht := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.smooth_entropy_source_positive_slice p v (fun x => u.val.snd x + g x)
    (fun x i => u.val.fst.val.snd x i + fderiv ℝ g x (PParabolic.FunctionSpaces.Internal.basisVec i)) hvpos hvgrad φ hφ hcφ hε hδ
  obtain ⟨w, hw, hwg, hws, hwvlim, hwglim⟩ := ht
  refine ⟨w, ?_, ?_, hws, hwvlim, hwglim⟩
  · filter_upwards [hw, ae_restrict_mem hD.measurableSet] with x hx hxD
    by_cases hs : x ∈ tsupport φ
    · have he := (hnear x hxD hs).self_of_nhds
      have hz : u.val.snd x + g x = u.val.snd x + f x-k := by rw [he]; ring
      simpa only [hz] using hx
    · have hz : φ x = 0 := image_eq_zero_of_notMem_tsupport hs
      simpa only [hz, zero_mul] using hx
  · intro i
    filter_upwards [hwg i, ae_restrict_mem hD.measurableSet] with x hx hxD
    by_cases hs : x ∈ tsupport φ
    · have hloc := hnear x hxD hs
      have he := hloc.self_of_nhds
      have hd : fderiv ℝ g x = fderiv ℝ f x := by rw [hloc.fderiv_eq, fderiv_sub_const]
      have hz : u.val.snd x + g x = u.val.snd x + f x-k := by rw [he]; ring
      rw [hz, hd] at hx
      have hsorder : (0 < u.val.snd x + f x-k) ↔ k < u.val.snd x + f x := by constructor <;> intro h <;> linarith
      simpa only [hsorder] using hx
    · have hz : φ x = 0 := image_eq_zero_of_notMem_tsupport hs
      have hdz : fderiv ℝ φ x = 0 := by
        have he : φ =ᶠ[𝓝 x] (fun _ : PParabolic.Space n => (0 : ℝ)) :=
          notMem_tsupport_iff_eventuallyEq.mp hs
        rw [he.fderiv_eq]
        simp
      simpa only [hz, hdz, zero_apply, zero_mul, mul_zero, add_zero] using hx

end Wiener.Resolutivity.Dirichlet
end
