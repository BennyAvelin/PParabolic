/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.SmoothProfiles
import PParabolic.FunctionSpaces.Sobolev.ZeroTraceTruncation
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

/-- Smooth bounded-derivative composition of an Lp mixed graph path is a
Bochner Lp zero-trace path with its source value and chain gradient. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_graph_smooth_zeroTrace_path {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (a b : ℝ) (q : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hq : MemLp q p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (h : ℝ → ℝ) (hc : ContDiff ℝ (⊤ : ℕ∞) h) (hzero : h 0 = 0)
    (C : ℝ) (hbound : ∀ r, |deriv h r| ≤ C) :
    ∃ z : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.ZeroTraceClass p hD,
      MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
        ((z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => h ((q t).val.snd x)) ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
        ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
          deriv h ((q t).val.snd x) • (q t).val.fst.val.snd x := by
  have hc1 : ContDiff ℝ 1 h := hc.of_le (by simp)
  obtain ⟨V,H,hV,hH,hVs,hHs⟩ := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_graph_smooth_Lp_profiles p hD hDb a b q hq h hc1 hzero C hbound
  let P : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.SobolevLpPair p D := fun t => WithLp.toLp p.q (V t,H t)
  have hP : MemLp P p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := memLp_prodLp_iff.mpr ⟨hV,hH⟩
  have htrace : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∃ z : PParabolic.FunctionSpaces.ZeroTraceClass p hD, z.val = P t := by
    filter_upwards [hVs,hHs] with t htV htH
    obtain ⟨v,hv,hvg⟩ := (q t).val.fst.property
    obtain ⟨w,hw,hwg⟩ := PParabolic.FunctionSpaces.Internal.exists_w10p_comp_smooth p v hc hzero hbound
    have hcoh : ((q t).val.fst.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (q t).val.snd := (q t).property
    have hvq : v.toFun =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (q t).val.snd := hv.symm.trans hcoh
    have hval : (V t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] w.toFun := by
      filter_upwards [htV,hvq] with x hx hy
      rw [hw]
      dsimp only
      rw [hx,hy]
    have hgrad : ∀ i : Fin n, (fun x => H t x i) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => w.grad x i := by
      intro i
      filter_upwards [htH,hvq,hvg] with x hx hy hg
      rw [hwg]
      dsimp only
      rw [hx,hg,← hy]
      rfl
    have hz : PParabolic.FunctionSpaces.Internal.IsZeroTracePair p D (P t) := by
      refine ⟨w,hval,?_⟩
      filter_upwards [Filter.eventually_all.mpr hgrad] with x hx
      apply PiLp.ext
      intro i
      exact hx i
    exact ⟨⟨P t,hz⟩,rfl⟩
  obtain ⟨z,hz⟩ := Filter.skolem.mp htrace
  have hzval : (fun t => (z t).val) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a b] P := hz
  have hzm : AEStronglyMeasurable z (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    Topology.IsEmbedding.aestronglyMeasurable_comp_iff
      Topology.IsEmbedding.subtypeVal |>.mp (hP.aestronglyMeasurable.congr hzval.symm)
  have hmem : MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    hP.congr_norm hzm (hzval.symm.fun_comp norm)
  refine ⟨z,hmem,?_,?_⟩
  · filter_upwards [hVs,hz] with t ht hz'
    rw [hz']
    exact ht
  · filter_upwards [hHs,hz] with t ht hz'
    rw [hz']
    exact ht

end Wiener.Resolutivity.Dirichlet
end
