/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.ContinuousSubsolutionMaximum
public import PParabolic.Supersolutions.Majorants
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak

public section
noncomputable section
open Set Wiener
namespace Wiener.LocalEnergy.Weak

/-- A finite maximum is continuous on the original closed cylinder. -/
private theorem finite_max_closed_cylinder_continuous {n : ℕ} {ι : Type*}
    [Fintype ι] [Nonempty ι] (D : Set (PParabolic.Space n)) (a b : ℝ)
    (v : ι → PParabolic.Space n × ℝ → ℝ)
    (hv : ∀ i, ContinuousOn (v i) (closure D ×ˢ Icc a b)) :
    ContinuousOn (fun z => Finset.univ.sup' Finset.univ_nonempty (fun i => v i z))
      (closure D ×ˢ Icc a b) :=
  PParabolic.Equation.Internal.LocalEnergy.Weak.continuousOn_finite_max _ v hv

/-- The finite maximum retains the open-cylinder subsolution and both continuity assertions. -/
theorem _root_.PParabolic.Dirichlet.Internal.LocalEnergy.Weak.finite_max_subsolution_closed_continuity {n : ℕ} (p : PParabolic.Exponent)
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (D : Set (PParabolic.Space n)) (a b : ℝ) (hD : IsOpen D) (hab : a < b)
    (v : ι → PParabolic.Space n × ℝ → ℝ)
    (hc : ∀ i, ContinuousOn (v i) (D ×ˢ Ioo a b))
    (hv : ∀ i, PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a b) (v i)) :
    ContinuousOn (fun z => Finset.univ.sup' Finset.univ_nonempty (fun i => v i z))
      (D ×ˢ Ioo a b) ∧
    PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a b)
      (fun z => Finset.univ.sup' Finset.univ_nonempty (fun i => v i z)) ∧
    ((∀ i, ContinuousOn (v i) (closure D ×ˢ Icc a b)) →
      ContinuousOn (fun z => Finset.univ.sup' Finset.univ_nonempty (fun i => v i z))
        (closure D ×ˢ Icc a b)) := by
  obtain ⟨hcmax, hvmax⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.finite_max_continuous_weak_subsolutions p D a b hD hab v hc hv
  exact ⟨hcmax, hvmax, Wiener.LocalEnergy.Weak.finite_max_closed_cylinder_continuous D a b v⟩
end Wiener.LocalEnergy.Weak
