/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.SmoothWeighted
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.CutoffTimeSection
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

/-- A smooth entropy test of the source graph has its stated value and full Euclidean product gradient. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_smooth_entropy_vector_test {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (q : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD) (hq : MemLp q p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (φ : PParabolic.Space n × ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcφ : HasCompactSupport φ) :
    ∃ w : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD,
      MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ((w t).val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
        φ (x,t.val) * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ ((q t).val.snd x)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ((w t).val.fst.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
        φ (x,t.val) • (deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ) ((q t).val.snd x) • (q t).val.fst.val.snd x) +
          PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ ((q t).val.snd x) • PParabolic.FunctionSpaces.smoothSpatialGradient (fun y => φ (y,t.val)) x) := by
  obtain ⟨_P,_hP,_hPv,_hPg,w,hw,hwv,hwgc⟩ :=
    PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_graph_smooth_entropy_weighted_path p hD hDb q hq φ hφ hcφ hε hδ
  refine ⟨w,hw,hwv,?_⟩
  filter_upwards [hwgc] with t ht
  have hfinite : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, ∀ i : Fin n,
      (w t).val.fst.val.snd x i = φ (x,t.val) * (deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ) ((q t).val.snd x) *
        (q t).val.fst.val.snd x i) + PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ ((q t).val.snd x) *
          fderiv ℝ φ (x,t.val) (PParabolic.FunctionSpaces.Internal.basisVec i,0) := ae_all_iff.mpr ht
  filter_upwards [hfinite] with x hx
  apply PiLp.ext
  intro i
  rw [hx i,PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_spatial_gradient_time_section φ hφ t.val x]
  rfl
end Wiener.Resolutivity.Dirichlet
end
