/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Weak.Basic.Definitions
import PParabolic.Regularity.Entropy.Estimate.ContinuousRepresentative
import Mathlib.Topology.Order.DenselyOrdered
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak


/-! Passing a proved essential cylinder bound to the terminal slice of the
source continuous representative. -/

public section
noncomputable section
open Set MeasureTheory Filter
namespace Wiener.LocalEnergy.Weak

/-- An actual almost-everywhere bound extends to the closed upper time face
by the source continuity on the open spatial cylinder. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.continuousOn_le_of_ae_cylinder {n : ℕ} {D : Set (PParabolic.Space n)}
    {b T M : ℝ} {V : PParabolic.Space n × ℝ → ℝ}
    (hD : IsOpen D) (hbT : b < T)
    (hc : ContinuousOn V (D ×ˢ Ioc b T))
    (hae : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, V y ≤ M) :
    ∀ y ∈ D ×ˢ Ioc b T, V y ≤ M := by
  have hsub : D ×ˢ Ioo b T ⊆ D ×ˢ Ioc b T :=
    fun _ hy => ⟨hy.1, hy.2.1, hy.2.2.le⟩
  have hopen : ∀ y ∈ D ×ˢ Ioo b T, V y ≤ M := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict] at hae
    exact PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.le_on_open_of_ae (hD.prod isOpen_Ioo) (hc.mono hsub) hae
  intro y hy
  have hclosure : y ∈ closure (D ×ˢ Ioo b T) := by
    rw [closure_prod_eq, closure_Ioo hbT.ne]
    exact ⟨subset_closure hy.1, hy.2.1.le, hy.2.2⟩
  exact ContinuousWithinAt.closure_le hclosure ((hc y hy).mono hsub)
    continuousWithinAt_const hopen

end Wiener.LocalEnergy.Weak
