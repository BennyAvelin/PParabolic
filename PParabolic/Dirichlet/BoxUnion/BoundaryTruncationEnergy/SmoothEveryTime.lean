/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.SmoothPoint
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

/-- The smooth graph composition has an Lp-in-time representative whose
value and gradient identities hold at every time, with no fallback branch. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_graph_smooth_every_time {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (a b : ℝ) (q : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hq : MemLp q p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (h : ℝ → ℝ) (hc : ContDiff ℝ (⊤ : ℕ∞) h) (hzero : h 0 = 0)
    (C : ℝ) (hbound : ∀ r, |deriv h r| ≤ C) :
    ∃ w : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD,
      MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.Time a b,
        ((w t).val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => h ((q t).val.snd x)) ∧
      ∀ t : PParabolic.FunctionSpaces.Evolution.Time a b,
        ((w t).val.fst.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
          deriv h ((q t).val.snd x) • (q t).val.fst.val.snd x := by
  classical
  choose P hPv hPg using fun t : PParabolic.FunctionSpaces.Evolution.Time a b =>
    PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_graph_smooth_point p hD (q t) h hc hzero C hbound
  have hdata := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_graph_smooth_mixed_path p hD hDb a b q hq h hc hzero C hbound
  rcases hdata with ⟨w, hw, hwv, _hwg⟩
  have heq : P =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a b] w := by
    filter_upwards [hwv] with t ht
    apply PParabolic.FunctionSpaces.Internal.sourceMixedInclusion_injective p hD
    apply Lp.ext
    exact (hPv t).trans ht.symm
  refine ⟨P, hw.ae_eq heq.symm, hPv, hPg⟩

end Wiener.Resolutivity.Dirichlet
end
