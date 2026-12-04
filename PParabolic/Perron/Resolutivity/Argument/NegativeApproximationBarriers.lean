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

private theorem negative_c30_barriers_at
    {n : ℕ} (p : PParabolic.Exponent) (d : PParabolic.ShiftedObstacleData n p)
    (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d) (Cen Cst : ℝ)
    (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (h30 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalClaims p n Cen Cst F ∧
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalSmoothPin p n F R ∧ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalRegularizedClaims p n R)
    (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d) (hW : W = PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F)
    (m : ℕ) (a : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (Θ : Set (PParabolic.Space n × ℝ)) (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d)
    (hc : PParabolic.Perron.Internal.Resolutivity.Argument.initialCorrectionChoicesBody d Θ D c) :
    ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      -c.M * c.ρ m z ≤ PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (W c.q (c.ψ m) a) z ∧
      PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (W c.q (c.ψ m) a) z ≤ 0 ∧
      -(d.T * PParabolic.Perron.Internal.Resolutivity.Argument.sourceForceNorm c.q) ≤ PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (W c.q (c.ψ m) a) z := by
  rcases hc with ⟨_, _, _, _, _, hψ⟩
  let g := PParabolic.Perron.Internal.Resolutivity.Argument.sourceGeometryOfData d
  let data := PParabolic.Perron.Internal.Resolutivity.Argument.sourceDatumOfData (PParabolic.Perron.Internal.Resolutivity.Argument.withObstacleAndForce d c.q (c.ψ m))
  have hclaims := h30.1.1 g data a
  have hbar := hclaims.2.2.2.2.1
  have hbarC : ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      data.psi z ≤ F.valueMap g (F.limit g data a).u z ∧
      F.valueMap g (F.limit g data a).u z ≤ 0 ∧
      -(z.2 * ‖data.q‖) ≤ F.valueMap g (F.limit g data a).u z := by
    exact hbar
  have hbar' :
      (∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        data.psi z ≤ F.valueMap g (F.limit g data a).u z) ∧
      (∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        F.valueMap g (F.limit g data a).u z ≤ 0) ∧
      (∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        -(z.2 * ‖data.q‖) ≤ F.valueMap g (F.limit g data a).u z) := by
    exact ⟨hbarC.mono (fun _ hz => hz.1), hbarC.mono (fun _ hz => hz.2.1),
      hbarC.mono (fun _ hz => hz.2.2)⟩
  have hmeasure : volume.restrict d.Q = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
    simpa [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure] using PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d
  have hQ : ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, z ∈ d.Q := by
    rw [← hmeasure]
    exact self_mem_ae_restrict (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_open d).measurableSet
  have hval : PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (W c.q (c.ψ m) a) =
      F.valueMap g (F.limit g data a).u := by
    rw [hW]
    rfl
  filter_upwards [hbar'.1, hbar'.2.1, hbar'.2.2, hQ] with z hψ' hzero htime' hzQ
  have hψz : data.psi z = -c.M * c.ρ m z := by
    simpa [data, PParabolic.Perron.Internal.Resolutivity.Argument.sourceDatumOfData, PParabolic.Perron.Internal.Resolutivity.Argument.withObstacleAndForce] using hψ m z
  have hzt : 0 ≤ z.2 ∧ z.2 ≤ d.T := by
    change z ∈ d.D ×ˢ Set.Ioo 0 d.T at hzQ
    exact ⟨hzQ.2.1.le, hzQ.2.2.le⟩
  have hnorm : ‖data.q‖ = PParabolic.Perron.Internal.Resolutivity.Argument.sourceForceNorm c.q := rfl
  have hmul : z.2 * ‖data.q‖ ≤ d.T * ‖data.q‖ :=
    mul_le_mul_of_nonneg_right hzt.2 (norm_nonneg data.q)
  have htime : -(d.T * PParabolic.Perron.Internal.Resolutivity.Argument.sourceForceNorm c.q) ≤ -(z.2 * ‖data.q‖) := by
    have hneg := neg_le_neg hmul
    simpa [hnorm] using hneg
  have hz : data.psi z ≤ F.valueMap g (F.limit g data a).u z ∧
      F.valueMap g (F.limit g data a).u z ≤ 0 ∧
      -(z.2 * ‖data.q‖) ≤ F.valueMap g (F.limit g data a).u z :=
    ⟨hψ', hzero, htime'⟩
  have hvalz := congrArg (fun u : Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) => u z) hval
  refine ⟨?_, ?_, ?_⟩
  · calc
      -c.M * c.ρ m z = data.psi z := hψz.symm
      _ ≤ F.valueMap g (F.limit g data a).u z := hz.1
      _ = PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (W c.q (c.ψ m) a) z := hvalz.symm
  · calc
      PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (W c.q (c.ψ m) a) z =
          F.valueMap g (F.limit g data a).u z := hvalz
      _ ≤ 0 := hz.2.1
  · calc
      -(d.T * PParabolic.Perron.Internal.Resolutivity.Argument.sourceForceNorm c.q) ≤ -(z.2 * ‖data.q‖) := htime
      _ ≤ F.valueMap g (F.limit g data a).u z := hz.2.2
      _ = PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (W c.q (c.ψ m) a) z := hvalz.symm

/-- Assuming the physical and regularized claims (`h30`), the obstacle identity
(`hW`), the positive-limit and background bounds (`_h6a`, `_h6d`), and the
initial correction conditions (`hc`), both fixed negative corrections satisfy
the source obstacle and time barriers. -/
theorem _root_.PParabolic.Perron.Internal.Resolutivity.Argument.negative_c12b_barriers
    {n : ℕ} (p : PParabolic.Exponent) (d : PParabolic.ShiftedObstacleData n p) (Θ : Set (PParabolic.Space n × ℝ))
    (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d) (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d)
    (Cen Cst : ℝ) (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (h30 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalClaims p n Cen Cst F ∧
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalSmoothPin p n F R ∧ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalRegularizedClaims p n R)
    (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d) (hW : W = PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F)
    (H : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ns : ℕ → ℕ) 
    (_h6a : PParabolic.Perron.Internal.Resolutivity.Argument.positiveLimitBody d W c.minusH c.ψ D.gradient c.h c.M c.ρ H)
    (_h6d : StrictMono ns ∧
      PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundBody d W c.minusH (fun j => c.ψ (ns j)) D.gradient H)
    (hc : PParabolic.Perron.Internal.Resolutivity.Argument.initialCorrectionChoicesBody d Θ D c) :
    ∀ j m, ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      -c.M * c.ρ (ns m) z ≤ PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1 z ∧
      PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1 z ≤ 0 ∧
      -(d.T * PParabolic.Perron.Internal.Resolutivity.Argument.sourceForceNorm c.q) ≤ PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1 z ∧
      -c.M * c.ρ (ns m) z ≤ PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).2 z ∧
      PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).2 z ≤ 0 ∧
      -(d.T * PParabolic.Perron.Internal.Resolutivity.Argument.sourceForceNorm c.q) ≤ PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).2 z := by
  intro j m
  have hfinite := Wiener.Resolutivity.Argument.negative_c30_barriers_at p d c Cen Cst F R h30 W hW
    (ns m) (PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns j) Θ D hc
  have hlimit := Wiener.Resolutivity.Argument.negative_c30_barriers_at p d c Cen Cst F R h30 W hW
    (ns m) (PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H) Θ D hc
  filter_upwards [hfinite, hlimit] with z hf hl
  exact ⟨hf.1, hf.2.1, hf.2.2, hl.1, hl.2.1, hl.2.2⟩

end Wiener.Resolutivity.Argument
end
