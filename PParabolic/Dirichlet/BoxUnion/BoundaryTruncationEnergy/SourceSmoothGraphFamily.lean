/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.FixedSourceGraphFamily
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.SourceLimitingTest
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Set Filter MeasureTheory Wiener Wiener.Evolution
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- The original source data provide one positive graph and, for each
entropy level, one limiting test and a graph-convergent smooth family. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_source_smooth_entropy_graph_family {n : ℕ} (hn : 1 ≤ n)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (p : PParabolic.Exponent)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (u : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD) (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (N : Set (PParabolic.Space n × ℝ)) (hN : IsOpen N) (k : ℝ)
    (horder : ∀ z ∈ N, z.1 ∈ frontier D → z.2 ∈ Icc a b → F.toFun z ≤ k)
    (φ : PParabolic.Space n × ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hcφ : HasCompactSupport φ) (hsφ : tsupport φ ⊆ N) :
    ∃ F₀ : PParabolic.Existence.Replacement.SmoothLifting D a b,
      (∀ t ∈ Icc a b, ∀ x ∈ frontier D, F₀.toFun (x,t) ≤ 0) ∧
      (∀ y ∈ tsupport φ, y ∈ closure D ×ˢ Icc a b → F₀.toFun =ᶠ[𝓝 y] fun y => F.toFun y-k) ∧
      ∃ L : PParabolic.FunctionSpaces.Evolution.HPath D a b,
        (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, (L t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => F₀.toFun (x,t.val)) ∧
      ∃ q : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD,
        MemLp q p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
        (∀ t, (q t).val.snd = Lp.posPart (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t) + L.interior t)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ z : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD,
        MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ((z t).val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
          φ (x,t.val) * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε ((u t).val.snd x + F.toFun (x,t.val)-k)) ∧
        ∃ w : ℝ → PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD,
          (∀ δ : ℝ, 0 < δ → MemLp (w δ) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) ∧
          (∀ δ : ℝ, 0 < δ → ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ((w δ t).val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
            φ (x,t.val) * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ ((u t).val.snd x + F.toFun (x,t.val)-k)) ∧
          Tendsto (fun δ : ℝ => eLpNorm (fun t => w δ t-z t) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
            (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
  have hraw := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_local_ordered_positive_graph hn hD hDb hab p F u hu N hN k horder φ hcφ hsφ
  obtain ⟨F₀,hbd,hnear,L,hL,q,hqmem,hq⟩ := hraw
  refine ⟨F₀,hbd,hnear,L,hL,q,hqmem,hq,?_⟩
  intro ε hε
  have htest := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_source_limiting_entropy_test hn hD hDb hab p F u hu N hN k horder φ hφ hcφ hsφ hε
  obtain ⟨z,hzmem,hzv,_hzg⟩ := htest
  have hfamily := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_fixed_source_entropy_graph_family p hD hDb hε F F₀ u q z L hqmem hzmem hL hq φ hφ hcφ hnear hzv
  obtain ⟨w,hwmem,hwsrc,_hwq,_hwg,hlim⟩ := hfamily
  exact ⟨z,hzmem,hzv,w,hwmem,hwsrc,hlim⟩
end Wiener.Resolutivity.Dirichlet
end
