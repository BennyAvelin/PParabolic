/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Elliptic.EllipticBoundaryCaps
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Set MeasureTheory Filter Wiener Wiener.Comparison
open scoped Topology ENNReal
namespace Wiener.Resolutivity.Dirichlet

theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.zero_extension_at_radius {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hl : PParabolic.Analysis.HasLipschitzBoundary D)
    (x0 : PParabolic.Space n) (hx : x0 ∈ frontier D) (r0 F ν : ℝ)
    (hr0 : 0 < r0) (hF : 0 ≤ F) (hν : 0 < ν)
    (hdens : ∀ s, 0 < s → s ≤ r0 →
      ENNReal.ofReal ν * volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 s) ≤ volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 s \ D))
    (w : PParabolic.Space n → ℝ) (G : PParabolic.Space n → PParabolic.HilbertVec n)
    (hw : PParabolic.Elliptic.Internal.Comparison.LocalEllipticSubsolution p D x0 r0 w G F)
    (ht : PParabolic.Elliptic.Internal.Comparison.HasLocalZeroTrace p D x0 r0 w)
    (hpos : ∀ᵐ x ∂volume.restrict (D ∩ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r0), 0 ≤ w x)
    (hbd : ∃ B : ℝ, ∀ᵐ x ∂volume.restrict (D ∩ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r0), w x ≤ B)
    (r : ℝ) (hr : 0 < r) (hrr : r < r0) :
    ∃ M : ℝ, ((M : EReal) = essSup (fun x => ((D.indicator w x : ℝ) : EReal))
      (volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r)) ∧ 0 ≤ M ∧
    (M = 0 ∨
      (0 < M ∧ let V := fun z : PParabolic.Space n × ℝ => M-D.indicator w z.1+F*z.2
       PParabolic.IsWeakSupersolution p (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r ×ˢ Ioi 0) V ∧
       (∀ᵐ z ∂volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r ×ˢ Ioi 0), 0 ≤ V z) ∧
       (∀ T, 0 < T → PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r) 0 T V
         (fun z => -D.indicator G z.1)) ∧
       (∀ T, 0 < T → ∃ B : ℝ, ∀ᵐ z ∂volume.restrict
         (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r ×ˢ Ioo 0 T), V z ≤ B) ∧
       (∃ v : ℝ → Lp ℝ 2 (volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r)), Continuous v ∧
         ∀ t, (v t : PParabolic.Space n → ℝ) =ᵐ[volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r)]
           (fun x => V (x,t))) ∧
       (∀ x ∈ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 (r/12) \ D, V (x,0) = M) ∧
       ENNReal.ofReal ν * volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 (r/12)) ≤
         volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 (r/12) \ D)))) ∧
      (∀ x, x ∉ D → D.indicator w x = 0) := by
  obtain ⟨M, hM⟩ := PParabolic.Elliptic.Internal.Comparison.elliptic_zero_extension_supersolution hn p D ho hl x0 hx r0 F ν hr0 hF hν hdens w G hw ht hpos hbd r hr hrr
  exact ⟨M, hM, fun _ hx => (indicator_of_notMem hx w)⟩

end Wiener.Resolutivity.Dirichlet
