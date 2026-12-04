/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.RegSol
public import PParabolic.Obstacle.Shifted.StrongShiftedFluxConvergence
import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.CommonWeakLimitData
public import PParabolic.Equation.Weak.Basic.Definitions
public import PParabolic.Obstacle.Shifted.SmoothApproximationIndependence.PhysicalRegularizedClaims
import PParabolic.Obstacle.Shifted.ObstacleExistenceAndStability.SourceFamily
import PParabolic.Obstacle.Shifted.ObstacleExistenceAndStability.SourceUniqueness
import PParabolic.Obstacle.Shifted.SmoothApproximationIndependence
import PParabolic.Obstacle.Shifted.UniformBarrierBounds.ComposeUniformBarriers
import PParabolic.Obstacle.Shifted.UniformBarrierBounds.ShiftedObstacleLimitInputs
import PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.GlobalPinIdentification
import PParabolic.Obstacle.Shifted.UniformBarrierBounds.CarrierSupport
import PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.SourceLimits
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section

noncomputable section
namespace Wiener.Resolutivity.Obstacle

open MeasureTheory Filter Wiener
open scoped ENNReal Topology

/-- The source constant precedes the fixed family data in the physical estimates. -/
private def C30C28ParentType (p : PParabolic.Exponent) (n : ℕ) : Prop :=
  ∃ Cen : ℝ, 0 < Cen ∧
    ∀ (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n),
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C26LimitIdentification p n F R →
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C28PhysicalClaims p n Cen F

/-- The physical equation and stability estimates, including both exponent ranges. -/
private def C30C29ParentType (p : PParabolic.Exponent) (n : ℕ) : Prop :=
  (∀ (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n),
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C26LimitIdentification p n F R →
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C29PhysicalEquations p n F) ∧
    (p.val ≤ 2 → ∀ (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (K B : ℝ),
      0 ≤ K → 0 ≤ B →
      ∃ C : ℝ, 0 < C ∧
        ∀ (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n),
          PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C26LimitIdentification p n F R →
            PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C29PhysicalSingularEstimate p g K B C F) ∧
    (2 < p.val → ∃ Cst : ℝ, 0 < Cst ∧
      ∀ (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n),
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C26LimitIdentification p n F R →
          PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C29PhysicalDegenerateEstimate p n Cst F)

private def C30StageC29SingularConclusion (p : PParabolic.Exponent) (n : ℕ)
    (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) : Prop :=
  p.val ≤ 2 → ∀ (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (K B : ℝ),
    0 ≤ K → 0 ≤ B →
    ∃ C : ℝ, 0 < C ∧ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C29PhysicalSingularEstimate p g K B C F

private def C30StageC29DegenerateConclusion (p : PParabolic.Exponent) (n : ℕ)
    (Cst : ℝ) (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) : Prop :=
  2 < p.val → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C29PhysicalDegenerateEstimate p n Cst F

private theorem c30_singular_conclusion_of_parent
    (p : PParabolic.Exponent) (n : ℕ) (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n)
    (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (hC26 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C26LimitIdentification p n F R)
    (hC29 : C30C29ParentType p n) :
    C30StageC29SingularConclusion p n F := by
  intro hp g K B hK hB
  rcases hC29.2.1 hp g K B hK hB with ⟨C, hC, hAll⟩
  exact ⟨C, hC, hAll F R hC26⟩

private theorem c30_physical_claims_of_parent_results
    (p : PParabolic.Exponent) (n : ℕ) (Cen Cst : ℝ) (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n)
    (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (hC26 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C26LimitIdentification p n F R)
    (h28 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C28PhysicalClaims p n Cen F)
    (h29eq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C29PhysicalEquations p n F)
    (h29sing : C30StageC29SingularConclusion p n F)
    (h29deg : C30StageC29DegenerateConclusion p n Cst F) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalClaims p n Cen Cst F := by
  unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalClaims
  rcases h28 with ⟨hbase, horder⟩
  refine ⟨?_, horder, ?_, ?_⟩
  · intro g data a
    let w := F.limit g data a
    have hb := hbase g data a
    have he := h29eq g data a
    have hc26 := hC26.2 g data a
    rcases hc26 with ⟨hgrad, hpath, happrox⟩
    rcases hb with ⟨_hgrad28, _hpath28, hzero, hbounds, henergy,
      henergyDeg⟩
    dsimp [w] at he ⊢
    exact ⟨hgrad, hpath, hzero, happrox, hbounds, henergy,
      henergyDeg, he.1, he.2⟩
  · intro hp
    exact h29sing hp
  · intro hp
    exact h29deg hp

private theorem c30_step2_fixed_family_claims
    (p : PParabolic.Exponent) (n : ℕ) (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n)
    (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (hC26 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C26LimitIdentification p n F R)
    (hC28 : C30C28ParentType p n)
    (hC29 : C30C29ParentType p n) :
    ∃ Cen Cst : ℝ, 0 < Cen ∧ 0 < Cst ∧
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalClaims p n Cen Cst F := by
  rcases hC28 with ⟨Cen, hCen, hC28⟩
  rcases hC29 with ⟨h29eq, _h29sing, h29deg⟩
  have hsing := c30_singular_conclusion_of_parent p n F R hC26
    ⟨h29eq, _h29sing, h29deg⟩
  by_cases hp : p.val ≤ 2
  · refine ⟨Cen, 1, hCen, by norm_num, ?_⟩
    have hclaims := hC28 F R hC26
    have heq := h29eq F R hC26
    exact c30_physical_claims_of_parent_results p n Cen 1 F R hC26 hclaims heq
      hsing
      (by intro hp'; exact False.elim (by linarith))
  · have hp' : 2 < p.val := lt_of_not_ge hp
    rcases h29deg hp' with ⟨Cst, hCst, hdeg⟩
    refine ⟨Cen, Cst, hCen, hCst, ?_⟩
    have hclaims := hC28 F R hC26
    have heq := h29eq F R hC26
    exact c30_physical_claims_of_parent_results p n Cen Cst F R hC26 hclaims heq
      (by intro hp2; exact False.elim (hp hp2))
      (by intro _hp2; exact hdeg F R hC26)


/-- Extract the regularized source claims from the path, derivative, and variational witnesses. -/
private theorem c30_regularized_claims_of_carrier
    (p : PParabolic.Exponent) (n : ℕ) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalRegularizedClaims p n R := by
  intro g data b δ
  let d := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data b δ
  let z := R.solution g data b δ
  change Nonempty (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMapSections d z.base.maps) ∧
      Nonempty (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolPathAgreement d z.base.objects.w z.base.objects.U) ∧
      Nonempty (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolDerivativeSpec d z.base.objects.w
        z.base.objects.derivative) ∧ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedClaims d z
  refine ⟨⟨z.base.map_sections⟩, ⟨z.base.path_agrees⟩,
    ⟨z.base.derivative_spec⟩, ?_⟩
  change z.base.objects.U (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) = 0 ∧
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        d.psiExtension y ≤ z.base.maps.P z.base.objects.w y) ∧
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        0 ≤ z.c14.reaction y ∧
          z.c14.reaction y ≤ max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0) ∧
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolEquationLhs d z.base.maps.G z.base.objects.w
        z.base.objects.derivative =
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolEquationRhs d z.base.maps.P z.c14.reaction ∧
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        z.c14.reaction y * (z.base.maps.P z.base.objects.w y -
          d.psiExtension y) = 0) ∧
      (∀ v : d.X, (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        d.psiExtension y ≤ z.base.maps.P v y) →
        0 ≤ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolVIResidual d z.base.maps.P z.base.maps.G
          z.base.objects.w z.base.objects.derivative v)
  exact ⟨z.c14.initial.holds, z.c14.obstacle.holds,
    z.c14.reaction_bounds.holds, z.c14.equation.holds,
    z.c14.contact.holds, z.c15.variational.holds⟩

private theorem c30_regularized_carrier_claims
    (p : PParabolic.Exponent) (n : ℕ) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalRegularizedClaims p n R := by
  intro g data b δ
  let d := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data b δ
  let z := R.solution g data b δ
  change Nonempty (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMapSections d z.base.maps) ∧
      Nonempty (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolPathAgreement d z.base.objects.w z.base.objects.U) ∧
      Nonempty (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolDerivativeSpec d z.base.objects.w
        z.base.objects.derivative) ∧
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedClaims d z
  refine ⟨⟨z.base.map_sections⟩, ⟨z.base.path_agrees⟩,
    ⟨z.base.derivative_spec⟩, ?_⟩
  change z.base.objects.U (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) = 0 ∧
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        d.psiExtension y ≤ z.base.maps.P z.base.objects.w y) ∧
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        0 ≤ z.c14.reaction y ∧
          z.c14.reaction y ≤ max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0) ∧
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolEquationLhs d z.base.maps.G z.base.objects.w
        z.base.objects.derivative =
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolEquationRhs d z.base.maps.P z.c14.reaction ∧
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        z.c14.reaction y * (z.base.maps.P z.base.objects.w y -
          d.psiExtension y) = 0) ∧
      (∀ v : d.X, (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        d.psiExtension y ≤ z.base.maps.P v y) →
        0 ≤ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolVIResidual d z.base.maps.P z.base.maps.G
          z.base.objects.w z.base.objects.derivative v)
  exact ⟨z.c14.initial.holds, z.c14.obstacle.holds,
    z.c14.reaction_bounds.holds, z.c14.equation.holds,
    z.c14.contact.holds, z.c15.variational.holds⟩

/-- Combine the physical estimates, limit identification, and regularized claims. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30_claims_of_regularized_family
    (p : PParabolic.Exponent) (n : ℕ) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n) :
    ∃ Cen Cst : ℝ, 0 < Cen ∧ 0 < Cst ∧ ∃ F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n,
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalClaims p n Cen Cst F ∧ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalSmoothPin p n F R ∧
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalRegularizedClaims p n R := by
  have hC26 : ∀ (d : PParabolic.ShiftedObstacleData n p) (r : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.RegFamily d)
      (smooth : (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d) → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimit d)
      (pin : ∀ b, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimitPinned d r b (smooth b)),
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C26ParentStatement d r smooth pin := fun d r smooth pin => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c26_parent d r smooth pin
  have hStep1 := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30_identification_of_regularized_source_data p n R
  let F0 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n := Classical.choose hStep1
  have hPin0 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalSmoothPin p n F0 R := (Classical.choose_spec hStep1).1
  obtain ⟨F, Rprime, hSame, hIdentification, _hSmooth, _hZero⟩ :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_c26_global_bridge F0 R hPin0 hC26
  subst Rprime
  have hPin : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalSmoothPin p n F R := hIdentification.1
  have hC28 : Wiener.Resolutivity.Obstacle.C30C28ParentType p n := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_parent p n
  have hC29 : Wiener.Resolutivity.Obstacle.C30C29ParentType p n := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_parent p n
  rcases Wiener.Resolutivity.Obstacle.c30_step2_fixed_family_claims p n F R hIdentification hC28 hC29 with
    ⟨Cen, Cst, hCen, hCst, hClaims⟩
  exact ⟨Cen, Cst, hCen, hCst, F, hClaims, hPin,
    Wiener.Resolutivity.Obstacle.c30_regularized_carrier_claims p n R⟩

end Wiener.Resolutivity.Obstacle
end
