/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.EnergyBound
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.SourceSmoothGraphFamily
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.SourceFamilyGradients
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.GraphValueTransfer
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
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_source_smooth_entropy_graph_family_complete {n : ℕ} (hn : 1 ≤ n)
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
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ i : Fin n,
        (fun x => (z t).val.fst.val.snd x i) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
          φ (x,t.val) * (deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε) ((u t).val.snd x + F.toFun (x,t.val)-k) *
            (if k < (u t).val.snd x + F.toFun (x,t.val) then
              (u t).val.fst.val.snd x i + fderiv ℝ (fun y => F.toFun (y,t.val)) x (PParabolic.FunctionSpaces.Internal.basisVec i) else 0)) +
          PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε ((u t).val.snd x + F.toFun (x,t.val)-k) * fderiv ℝ (fun y => φ (y,t.val)) x (PParabolic.FunctionSpaces.Internal.basisVec i)) ∧
        ∃ w : ℝ → PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD,
          (∀ δ : ℝ, 0 < δ → MemLp (w δ) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) ∧
          (∀ δ : ℝ, 0 < δ → ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ((w δ t).val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
            φ (x,t.val) * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ ((u t).val.snd x + F.toFun (x,t.val)-k)) ∧
    (∀ δ : ℝ, 0 < δ → ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ i : Fin n,
      (fun x => (w δ t).val.fst.val.snd x i) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
        φ (x,t.val) * (deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ) ((u t).val.snd x + F.toFun (x,t.val)-k) *
          (if k < (u t).val.snd x + F.toFun (x,t.val) then
            (u t).val.fst.val.snd x i + fderiv ℝ (fun y => F.toFun (y,t.val)) x (PParabolic.FunctionSpaces.Internal.basisVec i) else 0)) +
        PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ ((u t).val.snd x + F.toFun (x,t.val)-k) *
          fderiv ℝ (fun y => φ (y,t.val)) x (PParabolic.FunctionSpaces.Internal.basisVec i)) ∧
    (∀ δ : ℝ, 0 < δ → ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∃ v : PParabolic.FunctionSpaces.W10pFunction D p.q,
      (v.toFun =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (w δ t).val.snd) ∧
      (∀ i : Fin n, (fun x => v.grad x i) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => (w δ t).val.fst.val.snd x i) ∧
      (∀ m, tsupport (v.approx m) ⊆ D) ∧
      Tendsto (fun m => eLpNorm (fun x => v.approx m x - v.toFun x)
        p.q (PParabolic.FunctionSpaces.spatialMeasure D)) atTop (𝓝 0) ∧
      ∀ i : Fin n, Tendsto (fun m => eLpNorm (fun x =>
        fderiv ℝ (v.approx m) x (PParabolic.FunctionSpaces.Internal.basisVec i) - v.grad x i)
        p.q (PParabolic.FunctionSpaces.spatialMeasure D)) atTop (𝓝 0)) ∧
          Tendsto (fun δ : ℝ => eLpNorm (fun t => w δ t-z t) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
            (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
  have hsrc := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_source_smooth_entropy_graph_family hn hD hDb hab p F u hu N hN k horder φ hφ hcφ hsφ
  obtain ⟨F₀,hbd,hnear,L,hL,q,hqmem,hq,hfam⟩ := hsrc
  refine ⟨F₀,hbd,hnear,L,hL,q,hqmem,hq,?_⟩
  intro ε hε
  have hdata := hfam ε hε
  obtain ⟨z,hzmem,hzv,w,hwmem,hwsrc,hlim⟩ := hdata
  have href := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_source_limiting_entropy_test hn hD hDb hab p F u hu N hN k horder φ hφ hcφ hsφ hε
  obtain ⟨z',_hz'mem,hz'v,hz'g⟩ := href
  have heqv : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      ((z t).val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (z' t).val.snd := by
    filter_upwards [hzv,hz'v] with t ht ht'
    exact ht.trans ht'.symm
  have heq := (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_graph_value_gradient_density_transfer p hD (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) z z' heqv).1
  have hzg : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ i : Fin n,
        (fun x => (z t).val.fst.val.snd x i) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
          φ (x,t.val) * (deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε) ((u t).val.snd x + F.toFun (x,t.val)-k) *
            (if k < (u t).val.snd x + F.toFun (x,t.val) then
              (u t).val.fst.val.snd x i + fderiv ℝ (fun y => F.toFun (y,t.val)) x (PParabolic.FunctionSpaces.Internal.basisVec i) else 0)) +
          PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε ((u t).val.snd x + F.toFun (x,t.val)-k) * fderiv ℝ (fun y => φ (y,t.val)) x (PParabolic.FunctionSpaces.Internal.basisVec i) := by
    filter_upwards [heq,hz'g] with t ht hg
    rw [ht]
    exact hg
  have hwgd := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_source_smooth_family_gradient_density hn hD hDb hab p F u hu N hN k horder φ hφ hcφ hsφ hε w hwsrc
  exact ⟨z,hzmem,hzv,hzg,w,hwmem,hwsrc,hwgd.1,hwgd.2,hlim⟩
end Wiener.Resolutivity.Dirichlet
end
