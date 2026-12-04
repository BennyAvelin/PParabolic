/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Continuity.General.RegularityBackEnd
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal
namespace Wiener.LocalEnergy.Weak

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.raw_homogeneous_to_weak_solution_with_gradient {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ))
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (h : PParabolic.Regularity.LocalEnergy.Weak.Raw.IsHomogeneousOn p U u G) :
    PParabolic.IsWeakSolution p U u ∧ PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u G ∧
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule U, (∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ y) = 0 := by
  rcases h with ⟨hEnergyOpen, hEquation⟩
  rcases hEnergyOpen with ⟨huMeas, hGMeas, hLocalEnergy⟩
  have hSob : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p U u := by
    refine ⟨huMeas, ?_⟩
    intro D hD b T hbT hC hDU
    have hClosureCylinder : closure (PParabolic.spaceTimeCylinder D b T) = closure D ×ˢ Icc b T := by
      rw [PParabolic.spaceTimeCylinder, closure_prod_eq, closure_Ioo hbT.ne]
    let tm : ℝ := (b + T) / 2
    have htm : tm ∈ Icc b T := by dsimp [tm]; constructor <;> linarith
    have himage : Prod.fst '' (closure D ×ˢ Icc b T) = closure D := by
      ext x
      constructor
      · rintro ⟨⟨y, t⟩, ⟨hy, _⟩, rfl⟩
        exact hy
      · intro hx
        exact ⟨(x, tm), ⟨hx, htm⟩, rfl⟩
    have hDc : IsCompact (closure D) := by
      have hproj := hC.image continuous_fst
      rw [hClosureCylinder, himage] at hproj
      exact hproj
    have hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T u G := hLocalEnergy D hD hDc b T hbT (by
      intro z hz
      apply hDU
      rw [hClosureCylinder]
      exact hz)
    obtain ⟨z, hz, hzu⟩ := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.exists_profile (h := hE) hD (hDc.isBounded.subset subset_closure))
    refine ⟨z, hz, ?_⟩
    filter_upwards [hzu] with t ht
    exact ht.1
  have hCoherent : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u G := by
    refine ⟨hGMeas, ?_⟩
    intro D hD b T hbT hC hDU
    have hClosureCylinder : closure (PParabolic.spaceTimeCylinder D b T) = closure D ×ˢ Icc b T := by
      rw [PParabolic.spaceTimeCylinder, closure_prod_eq, closure_Ioo hbT.ne]
    have htm : (b + T) / 2 ∈ Icc b T := by constructor <;> linarith
    have himage : Prod.fst '' (closure D ×ˢ Icc b T) = closure D := by
      ext x
      constructor
      · rintro ⟨⟨y, t⟩, ⟨hy, _⟩, rfl⟩
        exact hy
      · intro hx
        exact ⟨(x, (b + T) / 2), ⟨hx, htm⟩, rfl⟩
    have hDc : IsCompact (closure D) := by
      have hproj := hC.image continuous_fst
      rw [hClosureCylinder, himage] at hproj
      exact hproj
    exact hLocalEnergy D hD hDc b T hbT (by
      intro z hz
      apply hDU
      rw [hClosureCylinder]
      exact hz)
  have hEq : ∀ φ : PParabolic.Analysis.smoothTestSubmodule U, (∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ y) = 0 :=
    fun φ => (hEquation φ).2
  exact ⟨⟨hSob, ⟨G, hCoherent, hEq⟩⟩, hCoherent, hEq⟩

end Wiener.LocalEnergy.Weak
