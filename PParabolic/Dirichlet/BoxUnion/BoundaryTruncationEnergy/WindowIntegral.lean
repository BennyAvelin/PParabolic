/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.InnerPrimitiveIdentification
import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Necessity.DifferenceEnergy.RawProfiles
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Set Filter Function MeasureTheory Wiener Wiener.Evolution
open scoped Topology ENNReal
namespace Wiener.Resolutivity.Dirichlet

/-- Extending an integrable inner-window profile by zero preserves its integral. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_inner_window_full_integral {T ρ : ℝ} (hρ : 0 < ρ)
    (g : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ)
    (hi : Integrable (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ g)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ)))
    (hz : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T,
      t.val ∉ Ioo (0+ρ) (T-ρ) → g t = 0) :
    Integrable g (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) ∧
    (∫ t, g t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) =
      ∫ t, PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ g t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ) := by
  obtain ⟨G, hG, he, ho⟩ := PParabolic.Existence.Internal.exists_zero_extended_time_profile (0+ρ) (T-ρ) 1
    (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ g) (memLp_one_iff_integrable.mpr hi)
  have hsub : Ioo (0+ρ) (T-ρ) ⊆ Ioo (0 : ℝ) T := by
    intro x hx
    constructor <;> linarith [hx.1, hx.2]
  have hae : g =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T] fun t => G t.val := by
    filter_upwards [hz] with t ht
    by_cases hs : t.val ∈ Ioo (0+ρ) (T-ρ)
    · let s : PParabolic.FunctionSpaces.Evolution.Time (0+ρ) (T-ρ) := ⟨t.val, hs⟩
      have hs' : PParabolic.FunctionSpaces.Internal.Evolution.innerTime hρ s = t := Subtype.ext rfl
      simpa [PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile, hs'] using (he s).symm
    · rw [ht hs, ho t.val hs]
  have hgmem : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => G t.val) 1 (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mpr (hG.mono_measure Measure.restrict_le_self)
  have hg : Integrable g (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) :=
    (memLp_one_iff_integrable.mp hgmem).congr hae.symm
  have ho' : ∀ x ∉ Ioo (0 : ℝ) T, G x = 0 := by
    intro x hx
    apply ho x
    exact fun h => hx (hsub h)
  refine ⟨hg, ?_⟩
  calc
    (∫ t, g t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) =
        ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, G t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T := integral_congr_ae hae
    _ = ∫ x in Ioo (0 : ℝ) T, G x := integral_subtype_comap measurableSet_Ioo G
    _ = ∫ x, G x := setIntegral_eq_integral_of_forall_compl_eq_zero ho'
    _ = ∫ x in Ioo (0+ρ) (T-ρ), G x :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero ho).symm
    _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+ρ) (T-ρ), G t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ) :=
      (integral_subtype_comap measurableSet_Ioo G).symm
    _ = ∫ t, PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ g t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ) :=
      integral_congr_ae (Filter.Eventually.of_forall he)

end Wiener.Resolutivity.Dirichlet
end
