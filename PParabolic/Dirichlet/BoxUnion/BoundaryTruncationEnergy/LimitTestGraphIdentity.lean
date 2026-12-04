/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.GraphEntropyConvergence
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

/-- A graph test identified by the limiting entropy value has the chain
and product gradient for the very same source graph. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_limiting_entropy_graph_identity {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b ε : ℝ} (hε : 0 < ε) (φ : PParabolic.Space n × ℝ → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcφ : HasCompactSupport φ)
    (q z : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hzv : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ((z t).val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
      φ (x,t.val) * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε ((q t).val.snd x)) :
    (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ((z t).val.fst.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
      φ (x,t.val) * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε ((q t).val.snd x)) ∧
    (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ((z t).val.fst.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
      φ (x,t.val) • (deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε) ((q t).val.snd x) • (q t).val.fst.val.snd x) +
        PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε ((q t).val.snd x) • PParabolic.FunctionSpaces.smoothSpatialGradient (fun y => φ (y,t.val)) x) := by
  constructor
  · filter_upwards [hzv] with t ht
    have hc : ((z t).val.fst.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (z t).val.snd := (z t).property
    exact hc.trans ht
  · filter_upwards [hzv] with t ht
    obtain ⟨u,hu,hug⟩ := (q t).val.fst.property
    have hqc : ((q t).val.fst.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (q t).val.snd := (q t).property
    let ψ : PParabolic.Space n → ℝ := fun x => φ (x,t.val)
    have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := hφ.comp (contDiff_id.prodMk contDiff_const)
    have hproj : IsCompact ((tsupport φ).image Prod.fst) := hcφ.image continuous_fst
    have hsub : tsupport ψ ⊆ (tsupport φ).image Prod.fst := by
      apply closure_minimal ?_ hproj.isClosed
      intro x hx
      exact ⟨(x,t.val),subset_tsupport φ hx,rfl⟩
    have hcψ : HasCompactSupport ψ := hproj.of_isClosed_subset (isClosed_tsupport ψ) hsub
    obtain ⟨v,hvv,hvg,_hvs,_hvlimit,_hvglimit⟩ := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_entropy_test_zeroTrace p hD hDb u ψ hψ hcψ hε
    obtain ⟨w,hw,hwg⟩ := (z t).val.fst.property
    have hzc : ((z t).val.fst.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (z t).val.snd := (z t).property
    have huval : u.toFun =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (q t).val.snd := hu.symm.trans hqc
    have hval : w.toFun =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] v.toFun := by
      filter_upwards [hw,hzc,ht,huval] with x hwx hzx htx hux
      calc
        w.toFun x = (z t).val.fst.val.fst x := hwx.symm
        _ = (z t).val.snd x := hzx
        _ = φ (x,t.val) * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε ((q t).val.snd x) := htx
        _ = v.toFun x := by rw [hvv]; simp only [ψ,hux]
    have hweak : PParabolic.FunctionSpaces.HasWeakGradientOn D v.toFun w.grad :=
      PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae hval (fun _ => EventuallyEq.rfl) w.toW1pFunction.hasWeakGradient
    have huniq := PParabolic.FunctionSpaces.Internal.weakGradient_eq_ae_of_memLp p hD w.toW1pFunction.gradMemLp
      v.toW1pFunction.gradMemLp hweak v.toW1pFunction.hasWeakGradient
    have hall : ∀ i : Fin n, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        (z t).val.fst.val.snd x i =
        (φ (x,t.val) • (deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε) ((q t).val.snd x) • (q t).val.fst.val.snd x) +
          PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε ((q t).val.snd x) • PParabolic.FunctionSpaces.smoothSpatialGradient (fun y => φ (y,t.val)) x) i := by
      intro i
      filter_upwards [hwg,huniq i,huval,hug] with x hwx hux hvx hgx
      have he : (z t).val.fst.val.snd x i = w.grad x i := congrArg (fun y : PParabolic.HilbertVec n => y i) hwx
      rw [he,hux,hvg]
      change ψ x * (deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε) (u.toFun x) * u.grad x i) +
        PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε (u.toFun x) * fderiv ℝ ψ x (PParabolic.FunctionSpaces.Internal.basisVec i) = _
      rw [hvx,hgx]
      rfl
    have hfinite : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, ∀ i : Fin n,
        (z t).val.fst.val.snd x i =
        (φ (x,t.val) • (deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε) ((q t).val.snd x) • (q t).val.fst.val.snd x) +
          PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε ((q t).val.snd x) • PParabolic.FunctionSpaces.smoothSpatialGradient (fun y => φ (y,t.val)) x) i :=
      ae_all_iff.mpr hall
    filter_upwards [hfinite] with x hx
    exact PiLp.ext (fun i => hx i)
end Wiener.Resolutivity.Dirichlet
end
