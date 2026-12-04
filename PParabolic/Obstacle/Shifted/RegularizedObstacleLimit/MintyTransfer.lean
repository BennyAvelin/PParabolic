/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Legacy.EulerOperator
import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.GradientEnergy
import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.EnergyTransfer
import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.SourceFlux
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Obstacle
open MeasureTheory Filter
open scoped ENNReal Topology

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14_flux_of_real_limsup {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (gradSeq : ℕ → Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (grad : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (xiSeq : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (xi : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hSourceFlux : ∀ k, xiSeq k =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (gradSeq k y))
    (hWeakGrad : ∀ L : StrongDual ℝ
        (Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)),
      Tendsto (fun k => L (gradSeq k)) atTop (𝓝 (L grad)))
    (hXiWeak : ∀ L : StrongDual ℝ
        (Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)),
      Tendsto (fun k => L (xiSeq k)) atTop (𝓝 (L xi)))
    (hLimsup : Filter.limsup (fun k => ∫ y, inner ℝ (xiSeq k y)
      (gradSeq k y-grad y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) atTop ≤ 0) :
    xi =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (grad y) := by
  obtain ⟨B, hB, hBound⟩ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14_gradient_energy_bound d gradSeq grad xiSeq xi hWeakGrad hXiWeak
  have hEnergy := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14_source_ereal_limsup_of_bounded_real hB hBound hLimsup
  exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14_selected_flux d (fun k => k) gradSeq xiSeq gradSeq grad xiSeq xi
    hSourceFlux (fun _ => rfl) (fun _ => Filter.Eventually.of_forall (fun _ => rfl))
    hWeakGrad hXiWeak hEnergy
end Wiener.Resolutivity.Obstacle
end
