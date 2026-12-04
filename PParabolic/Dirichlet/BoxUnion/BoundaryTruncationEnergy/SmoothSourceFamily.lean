/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.SmoothSourceSlice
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

/-- One source-local ordered lift and positive graph path supply every smooth
entropy test slice, with its original value, gradient, and spatial density. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_smooth_entropy_slice_family {n : ℕ} (hn : 1 ≤ n)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (p : PParabolic.Exponent)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (u : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (N : Set (PParabolic.Space n × ℝ)) (hN : IsOpen N) (k : ℝ)
    (horder : ∀ z ∈ N, z.1 ∈ frontier D → z.2 ∈ Icc a b → F.toFun z ≤ k)
    (φ : PParabolic.Space n × ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hcφ : HasCompactSupport φ) (hsφ : tsupport φ ⊆ N) :
    ∃ F₀ : PParabolic.Existence.Replacement.SmoothLifting D a b,
      (∀ t ∈ Icc a b, ∀ x ∈ frontier D, F₀.toFun (x,t) ≤ 0) ∧
      (∀ z ∈ tsupport φ, z ∈ closure D ×ˢ Icc a b →
        F₀.toFun =ᶠ[𝓝 z] fun y => F.toFun y-k) ∧
      ∃ L : PParabolic.FunctionSpaces.Evolution.HPath D a b,
        (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
          (L t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => F₀.toFun (x,t.val)) ∧
      ∃ q : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD,
        MemLp q p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
        (∀ t, (q t).val.snd = Lp.posPart (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t) + L.interior t)) ∧
        ∀ ε δ : ℝ, 0 < ε → 0 < δ → ∀ t : PParabolic.FunctionSpaces.Evolution.Time a b,
          ∃ w : PParabolic.FunctionSpaces.W10pFunction D p.q,
            (w.toFun =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
              φ (x,t.val) * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ ((u t).val.snd x + F.toFun (x,t.val)-k)) ∧
            (∀ i : Fin n, (fun x => w.grad x i) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
              φ (x,t.val) * (deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ) ((u t).val.snd x + F.toFun (x,t.val)-k) *
                (if k < (u t).val.snd x + F.toFun (x,t.val) then
                  (u t).val.fst.val.snd x i + fderiv ℝ (fun y => F.toFun (y,t.val)) x (PParabolic.FunctionSpaces.Internal.basisVec i) else 0)) +
              PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ ((u t).val.snd x + F.toFun (x,t.val)-k) *
                fderiv ℝ (fun y => φ (y,t.val)) x (PParabolic.FunctionSpaces.Internal.basisVec i)) ∧
            (∀ m, tsupport (w.approx m) ⊆ D) ∧
            Tendsto (fun m => eLpNorm (fun x => w.approx m x - w.toFun x)
              p.q (PParabolic.FunctionSpaces.spatialMeasure D)) atTop (𝓝 0) ∧
            ∀ i : Fin n, Tendsto (fun m => eLpNorm (fun x =>
              fderiv ℝ (w.approx m) x (PParabolic.FunctionSpaces.Internal.basisVec i) - w.grad x i)
                p.q (PParabolic.FunctionSpaces.spatialMeasure D)) atTop (𝓝 0) := by
  have he := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_local_ordered_positive_graph hn hD hDb hab p F u hu N hN k horder φ hcφ hsφ
  rcases he with ⟨F₀, hb, hnear, L, hL, q, hqmem, hq⟩
  refine ⟨F₀, hb, hnear, L, hL, q, hqmem, hq, ?_⟩
  intro ε δ hε hδ t
  obtain ⟨g, hg, hgc, hqg, hgnear⟩ := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.ordered_lift_slice_source_data p hD hDb F F₀ k
    (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) (u t) (q t) (L.interior t)
    (hL (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (hq t) φ hnear
  let φt : PParabolic.Space n → ℝ := fun x => φ (x,t.val)
  have hφt : ContDiff ℝ (⊤ : ℕ∞) φt := hφ.comp (contDiff_id.prodMk contDiff_const)
  have hK : IsCompact ((tsupport φ).image Prod.fst) := hcφ.image continuous_fst
  have hsub : tsupport φt ⊆ (tsupport φ).image Prod.fst := by
    apply closure_minimal ?_ hK.isClosed
    intro x hx
    have hx' : φ (x,t.val) ≠ 0 := by simpa only [Function.mem_support, φt] using hx
    exact ⟨(x,t.val), subset_tsupport φ hx', rfl⟩
  have hct : HasCompactSupport φt := hK.of_isClosed_subset (isClosed_tsupport φt) hsub
  have hlocal : ∀ x ∈ D, x ∈ tsupport φt →
      g =ᶠ[𝓝 x] fun y => F.toFun (y,t.val)-k := by
    intro x hxD hxφ
    have hmap : Tendsto (fun y : PParabolic.Space n => (y,t.val)) (𝓝 x) (𝓝 (x,t.val)) :=
      (continuous_id.prodMk (continuous_const : Continuous (fun _ : PParabolic.Space n => t.val))).tendsto x
    have hs : (x,t.val) ∈ tsupport φ := by
      by_contra hnot
      have he : φt =ᶠ[𝓝 x] (fun _ => 0) :=
        (notMem_tsupport_iff_eventuallyEq.mp hnot).comp_tendsto hmap
      exact (notMem_tsupport_iff_eventuallyEq.mpr he) hxφ
    exact hgnear x hxD hs
  exact PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.smooth_entropy_localized_source_slice p hD (u t) (q t)
    (fun y => F.toFun (y,t.val)) g k hg hgc hqg φt hφt hct hlocal hε hδ

end Wiener.Resolutivity.Dirichlet
end
