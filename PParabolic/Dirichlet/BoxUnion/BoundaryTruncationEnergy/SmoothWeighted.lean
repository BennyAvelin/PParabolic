/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.SmoothBound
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

/-- The exact smooth entropy approximation, multiplied by one fixed smooth
space-time cutoff, is an Lp mixed graph path with its chain-product gradient. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_graph_smooth_entropy_weighted_path {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (q : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hq : MemLp q p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (φ : PParabolic.Space n × ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hcφ : HasCompactSupport φ) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ P : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD,
      MemLp P p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      (∀ t, ((P t).val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ ((q t).val.snd x)) ∧
      (∀ t, ((P t).val.fst.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ) ((q t).val.snd x) • (q t).val.fst.val.snd x) ∧
      ∃ w : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD,
        MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
          ((w t).val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
            φ (x,t.val) * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ ((q t).val.snd x)) ∧
        ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ i : Fin n,
          (fun x => (w t).val.fst.val.snd x i) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
            φ (x,t.val) * (deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ) ((q t).val.snd x) *
              (q t).val.fst.val.snd x i) + PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ ((q t).val.snd x) *
                fderiv ℝ φ (x,t.val) (PParabolic.FunctionSpaces.Internal.basisVec i,0) := by
  have hs := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox_spec hε hδ
  have hzero : PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ 0 = 0 := hs.2.2.1 0 le_rfl
  have hp := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_graph_smooth_every_time p hD hDb a b q hq (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ)
    hs.1 hzero (1 / ε) hs.2.2.2.1
  rcases hp with ⟨P,hP,hPv,hPg⟩
  have hbounded (r : ℝ) : |PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ r| ≤ 1 + 4 * δ / ε := by
    have ha := hs.2.2.2.2 r
    have hc := (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope_bounds hε r).2.2
    have ht := abs_add_le (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ r - PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε r) (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε r)
    rw [sub_add_cancel] at ht
    exact (le_trans ht (add_le_add ha hc)).trans_eq (add_comm _ _)
  have hbdata := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_graph_bounded_value_uniform_L2 p hD hDb P
    (fun t x => (q t).val.snd x) (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ) (1 + 4 * δ / ε) hbounded hPv
  rcases hbdata with ⟨B,_hB,hB⟩
  have hwdata := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.bounded_graph_cutoff_mixed_path p hD hDb P hP B hB φ hφ hcφ
  rcases hwdata with ⟨w,hw,hwv,hwg⟩
  refine ⟨P,hP,hPv,hPg,w,hw,?_,?_⟩
  · filter_upwards [hwv] with t ht
    filter_upwards [ht,hPv t] with x hx hy
    rw [hx,hy]
  · filter_upwards [hwg] with t ht
    intro i
    filter_upwards [ht,hPv t,hPg t] with x hx hv hg
    rw [hx i,hv,hg]
    rfl

end Wiener.Resolutivity.Dirichlet
end
