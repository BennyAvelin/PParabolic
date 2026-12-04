/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.Equation.Weak.RawOpen
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak


public section
noncomputable section
open Set MeasureTheory
namespace Wiener.LocalEnergy.Weak

theorem _root_.PParabolic.Dirichlet.Internal.LocalEnergy.Weak.raw_supersolution_is_project {n : ℕ} (p : PParabolic.Exponent)
    (Ω : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (h : PParabolic.IsWeakSupersolutionWith p Ω u G) :
    PParabolic.IsWeakSupersolution p Ω u := by
  have hgeometry (D : Set (PParabolic.Space n)) (b T : ℝ) (hbT : b < T)
      (hc : IsCompact (closure (PParabolic.spaceTimeCylinder D b T))) :
      IsCompact (closure D) ∧ closure (PParabolic.spaceTimeCylinder D b T) = closure D ×ˢ Icc b T := by
    have heq : closure (PParabolic.spaceTimeCylinder D b T) = closure D ×ˢ Icc b T := by
      rw [PParabolic.spaceTimeCylinder, closure_prod_eq, closure_Ioo hbT.ne]
    have hsubset : closure D ⊆ Prod.fst '' closure (PParabolic.spaceTimeCylinder D b T) := by
      intro x hx
      refine ⟨(x,(b+T)/2), ?_, rfl⟩
      rw [heq]
      exact ⟨hx, by constructor <;> linarith⟩
    exact ⟨(hc.image continuous_fst).of_isClosed_subset isClosed_closure hsubset, heq⟩
  have hprofile : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p Ω u := by
    refine ⟨h.1.1, ?_⟩
    intro D hD b T hbT hc hsub
    obtain ⟨hcD,heq⟩ := hgeometry D b T hbT hc
    have hDU : closure D ×ˢ Icc b T ⊆ Ω := by simpa only [← heq] using hsub
    have hm : AEStronglyMeasurable u (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
      have he : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T = (volume : Measure (PParabolic.Space n × ℝ)).restrict (PParabolic.spaceTimeCylinder D b T) := by
        rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
        rfl
      rw [he]
      exact h.1.1.mono_measure (Measure.restrict_mono (subset_closure.trans hsub) le_rfl)
    apply (PParabolic.Equation.Internal.SobolevFoundations.local_profile_iff_energy p hD
      (hcD.isBounded.subset subset_closure) b T u hm).2
    exact ⟨G, h.1.2.2 D hD hcD b T hbT hDU⟩
  refine ⟨hprofile, G, ?_, h.2⟩
  refine ⟨h.1.2.1, ?_⟩
  intro D hD b T hbT hc hsub
  obtain ⟨hcD,heq⟩ := hgeometry D b T hbT hc
  exact h.1.2.2 D hD hcD b T hbT (by simpa only [← heq] using hsub)

end Wiener.LocalEnergy.Weak
end
