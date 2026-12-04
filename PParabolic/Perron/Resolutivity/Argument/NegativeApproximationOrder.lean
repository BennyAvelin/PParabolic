/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Perron.Resolutivity.Argument.FCorrectionInterface
import PParabolic.Perron.Resolutivity.Argument.FPositiveSource
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Argument
end Wiener.Resolutivity.Argument

@[expose] public section
noncomputable section
open Wiener Wiener.Resolutivity.Obstacle MeasureTheory Filter Set
open scoped ENNReal Topology
namespace Wiener.Resolutivity.Argument

/-- Assuming `h30` gives the physical comparison estimates, `hW` identifies the obstacle
family, `_h6a` gives the positive-limit bounds, `h6d` gives the positive-background bounds,
and `hc` gives the initial correction choices, both negative source-value families are
antitone in the cutoff index for every first-family index, and for the second family at index
zero. -/
theorem _root_.PParabolic.Perron.Internal.Resolutivity.Argument.negative_c12d_order
    {n : ℕ} (p : PParabolic.Exponent) (d : PParabolic.ShiftedObstacleData n p) (Θ : Set (PParabolic.Space n × ℝ))
    (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d) (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d)
    (Cen Cst : ℝ) (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (h30 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalClaims p n Cen Cst F ∧
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalSmoothPin p n F R ∧ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalRegularizedClaims p n R)
    (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d) (hW : W = PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F)
    (H : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ns : ℕ → ℕ) 
    (_h6a : PParabolic.Perron.Internal.Resolutivity.Argument.positiveLimitBody d W c.minusH c.ψ D.gradient c.h c.M c.ρ H)
    (h6d : StrictMono ns ∧
      PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundBody d W c.minusH (fun j => c.ψ (ns j)) D.gradient H)
    (hc : PParabolic.Perron.Internal.Resolutivity.Argument.initialCorrectionChoicesBody d Θ D c) :
    (∀ j, Antitone (fun m =>
      PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1)) ∧
    Antitone (fun m =>
      PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2) := by
  rcases hc with ⟨_, hh, _, hM, hcut, hψ⟩
  rcases hcut with ⟨_, _, _, _, _, hρmono, _, _⟩
  have hMpos : 0 < c.M := by
    have htmax : 0 ≤ d.T * max c.h (PParabolic.Perron.Internal.Resolutivity.Argument.sourceForceNorm c.q) :=
      mul_nonneg d.T_pos.le (le_trans hh.le (le_max_left _ _))
    linarith
  have hobs : ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ → ∀ z,
      (c.ψ m₂).val z ≤ (c.ψ m₁).val z := by
    intro m₁ m₂ hle z
    have hrho := hρmono hle z
    have hmul := mul_le_mul_of_nonneg_left hrho hMpos.le
    rw [hψ m₂ z, hψ m₁ z]
    linarith
  have horder : ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ → ∀ a,
      ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (W c.q (c.ψ m₂) a) z ≤
          PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (W c.q (c.ψ m₁) a) z := by
    intro m₁ m₂ hle a
    let g := PParabolic.Perron.Internal.Resolutivity.Argument.sourceGeometryOfData d
    let data₂ := PParabolic.Perron.Internal.Resolutivity.Argument.sourceDatumOfData (PParabolic.Perron.Internal.Resolutivity.Argument.withObstacleAndForce d c.q (c.ψ m₂))
    let data₁ := PParabolic.Perron.Internal.Resolutivity.Argument.sourceDatumOfData (PParabolic.Perron.Internal.Resolutivity.Argument.withObstacleAndForce d c.q (c.ψ m₁))
    have hcmp := h30.1.2.1 g data₂ data₁ (by rfl)
      (by intro z hz; exact hobs hle z) a
    have hμ : g.μ = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := rfl
    have hcmp' : ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        F.valueMap g (F.limit g data₂ a).u z ≤
          F.valueMap g (F.limit g data₁ a).u z := by
      simpa [hμ] using hcmp
    rw [hW]
    filter_upwards [hcmp'] with z hz
    change F.valueMap g (F.limit g data₂ a).u z ≤
      F.valueMap g (F.limit g data₁ a).u z
    exact hz
  have hns : StrictMono ns := h6d.1
  constructor
  · intro j m₁ m₂ hle
    change PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (W c.q (c.ψ (ns m₂))
      (PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns j)) ≤
      PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (W c.q (c.ψ (ns m₁))
        (PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns j))
    apply (MeasureTheory.Lp.coeFn_le _ _).mp
    exact horder (hns.monotone hle) (PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns j)
  · intro m₁ m₂ hle
    change PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (W c.q (c.ψ (ns m₂))
      (PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H)) ≤
      PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (W c.q (c.ψ (ns m₁))
        (PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H))
    apply (MeasureTheory.Lp.coeFn_le _ _).mp
    exact horder (hns.monotone hle) (PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H)

end Wiener.Resolutivity.Argument
end
