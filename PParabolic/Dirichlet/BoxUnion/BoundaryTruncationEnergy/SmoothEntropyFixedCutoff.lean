/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.FixedCutoffFamily
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.SmoothBound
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
local instance _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropyNAG {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedAddCommGroup (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
local instance _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropyNS {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p hD
local instance _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropyCS {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    CompleteSpace (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_complete p hD

/-- One smooth entropy graph and one fixed cutoff give a lower test and
all upper tests, with strong convergence for every positive step. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_smooth_entropy_fixed_cutoff_limit {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {b T ρ ε δ : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) (hδ : 0 < δ)
    (q : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.MixedGraph p hD)
    (hq : MemLp q p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (φ : PParabolic.Space n × ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hcφ : HasCompactSupport φ) :
    let Hρ := {h : ℝ // 0 < h ∧ h < ρ}
    ∃ w : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.MixedGraph p hD,
      MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        ((w t).val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
          φ (x,t.val) * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ ((q t).val.snd x)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        ((w t).val.fst.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
          φ (x,t.val) • (deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ) ((q t).val.snd x) • (q t).val.fst.val.snd x) +
            PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ ((q t).val.snd x) • PParabolic.FunctionSpaces.smoothSpatialGradient (fun y => φ (y,t.val)) x) ∧
      ∃ R : Hρ → PParabolic.FunctionSpaces.Evolution.Time (b+ρ) (T-ρ) → PParabolic.MixedGraph p hD,
        (∀ h, MemLp (R h) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure (b+ρ) (T-ρ))) ∧
        (∀ h, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+ρ) (T-ρ),
          ((R h t).val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
            φ (x,t.val) * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ
              ((PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hρ h.property.1 h.property.2 q t).val.snd x)) ∧
        Tendsto (fun h : Hρ => eLpNorm (R h - PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ w) p.q
          (PParabolic.FunctionSpaces.Evolution.timeMeasure (b+ρ) (T-ρ)))
          (Filter.comap (fun h : Hρ => h.val) (nhdsWithin 0 (Ioi 0))) (𝓝 0) := by
  have hs := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox_spec hε hδ
  have hzero : PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ 0 = 0 := hs.2.2.1 0 le_rfl
  have hp := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_graph_smooth_every_time p hD hDb b T q hq (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ)
    hs.1 hzero (1 / ε) hs.2.2.2.1
  obtain ⟨P,hP,hPv,hPg⟩ := hp
  have hbounded (r : ℝ) : |PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ r| ≤ 1 + 4 * δ / ε := by
    have ha := hs.2.2.2.2 r
    have hc := (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope_bounds hε r).2.2
    have ht := abs_add_le (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ r - PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε r) (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε r)
    rw [sub_add_cancel] at ht
    exact (le_trans ht (add_le_add ha hc)).trans_eq (add_comm _ _)
  have hbdata := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_graph_bounded_value_uniform_L2 p hD hDb P
    (fun t x => (q t).val.snd x) (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ) (1 + 4 * δ / ε) hbounded hPv
  obtain ⟨B,_hB0,hB⟩ := hbdata
  have hfam := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_bounded_graph_fixed_cutoff_family p hD hDb hρ P hP B hB φ hφ hcφ
  obtain ⟨w,hw,hwv,hwg,R,hR,hRv,hlim⟩ := hfam
  refine ⟨w,hw,?_,?_,R,hR,?_,hlim⟩
  · filter_upwards [hwv] with t ht
    filter_upwards [ht,hPv t] with x hx hy
    rw [hx,hy]
  · filter_upwards [hwg] with t ht
    filter_upwards [ht,hPv t,hPg t,(P t).property] with x hx hv hg hcoh
    rw [hx,hcoh,hv,hg]
  · intro h
    filter_upwards [hRv h] with t ht
    filter_upwards [ht,hPv (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTime hρ h.property.1 h.property.2 t)] with x hx hy
    rw [hx]
    simp only [PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile]
    rw [hy]

end Wiener.Resolutivity.Dirichlet
end
