/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.SmoothSourceFamily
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

/-- Every source graph test with the literal smooth entropy value has the
original masked gradient and spatially supported smooth approximants. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_source_smooth_test_gradient_density {n : ℕ} (hn : 1 ≤ n)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (p : PParabolic.Exponent)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (u : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (N : Set (PParabolic.Space n × ℝ)) (hN : IsOpen N) (k : ℝ)
    (horder : ∀ z ∈ N, z.1 ∈ frontier D → z.2 ∈ Icc a b → F.toFun z ≤ k)
    (φ : PParabolic.Space n × ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hcφ : HasCompactSupport φ) (hsφ : tsupport φ ⊆ N)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (w : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hw : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      ((w t).val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
        φ (x,t.val) * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ ((u t).val.snd x + F.toFun (x,t.val)-k)) :
    (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ i : Fin n,
      (fun x => (w t).val.fst.val.snd x i) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
        φ (x,t.val) * (deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ) ((u t).val.snd x + F.toFun (x,t.val)-k) *
          (if k < (u t).val.snd x + F.toFun (x,t.val) then
            (u t).val.fst.val.snd x i + fderiv ℝ (fun y => F.toFun (y,t.val)) x (PParabolic.FunctionSpaces.Internal.basisVec i) else 0)) +
        PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ ((u t).val.snd x + F.toFun (x,t.val)-k) *
          fderiv ℝ (fun y => φ (y,t.val)) x (PParabolic.FunctionSpaces.Internal.basisVec i)) ∧
    (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∃ v : PParabolic.FunctionSpaces.W10pFunction D p.q,
      (v.toFun =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (w t).val.snd) ∧
      (∀ i : Fin n, (fun x => v.grad x i) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => (w t).val.fst.val.snd x i) ∧
      (∀ m, tsupport (v.approx m) ⊆ D) ∧
      Tendsto (fun m => eLpNorm (fun x => v.approx m x - v.toFun x)
        p.q (PParabolic.FunctionSpaces.spatialMeasure D)) atTop (𝓝 0) ∧
      ∀ i : Fin n, Tendsto (fun m => eLpNorm (fun x =>
        fderiv ℝ (v.approx m) x (PParabolic.FunctionSpaces.Internal.basisVec i) - v.grad x i)
        p.q (PParabolic.FunctionSpaces.spatialMeasure D)) atTop (𝓝 0)) := by
  obtain ⟨_F0,_hb,_hn,_L,_hL,_q,_hq,_hqval,hs⟩ :=
    PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_smooth_entropy_slice_family hn hD hDb hab p F u hu N hN k horder φ hφ hcφ hsφ
  constructor
  · filter_upwards [hw] with t hwt
    obtain ⟨v,hvv,hvg,_hvs,_hvl,_hvgl⟩ := hs ε δ hε hδ t
    obtain ⟨v',hv',hg'⟩ := (w t).val.fst.property
    have hc : ((w t).val.fst.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      ((w t).val.snd : PParabolic.Space n → ℝ) := (w t).property
    have hvEq : v'.toFun =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] v.toFun := hv'.symm.trans (hc.trans (hwt.trans hvv.symm))
    have hwg : PParabolic.FunctionSpaces.HasWeakGradientOn D v.toFun v'.grad :=
      PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae hvEq (fun _ => EventuallyEq.rfl) v'.toW1pFunction.hasWeakGradient
    have hunique := PParabolic.FunctionSpaces.Internal.weakGradient_eq_ae_of_memLp p hD v'.toW1pFunction.gradMemLp
      v.toW1pFunction.gradMemLp hwg v.toW1pFunction.hasWeakGradient
    intro i
    filter_upwards [hg',hunique i,hvg i] with x hx hy hz
    exact (congrArg (fun z : PParabolic.HilbertVec n => z i) hx).trans (hy.trans hz)
  · filter_upwards with t
    obtain ⟨v,hv,hg⟩ := (w t).val.fst.property
    have hc : ((w t).val.fst.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      ((w t).val.snd : PParabolic.Space n → ℝ) := (w t).property
    use v
    constructor
    · exact hv.symm.trans hc
    constructor
    · intro i
      filter_upwards [hg] with x hx
      exact (congrArg (fun z : PParabolic.HilbertVec n => z i) hx).symm
    exact ⟨v.approx_support_subset,v.tendsto_approx,v.tendsto_approx_grad⟩
end Wiener.Resolutivity.Dirichlet
end
