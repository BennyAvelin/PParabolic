/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.EulerDualProviders
public import PParabolic.Existence.Rothe.EulerUniformOperatorAE
import Mathlib.MeasureTheory.Function.LpSpace.Basic
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Basic source-dual integrability and operator budgets. -/

@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace Wiener.Existence.Rothe

/-- The product source belongs to the dual exponent used by the Euler budget. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerQProduct_memLp_dual {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    MemLp (fun y : PParabolic.Space n × ℝ => d.q y) p.dual.q (PParabolic.Existence.Rothe.productMeasure d) := by
  letI : IsFiniteMeasure (PParabolic.Existence.Rothe.productMeasure d) := by
    rw [← PParabolic.Existence.Rothe.cylinder_measure_eq d]
    exact PParabolic.Existence.Internal.Existence.Rothe.cylinder_finite d
  exact (PParabolic.Existence.Internal.Existence.Rothe.eulerQProduct_memLp d).mono_exponent le_top

/-- The product source is Bochner integrable on the finite evolution cylinder. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerQProduct_integrable {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : Integrable (fun y : PParabolic.Space n × ℝ => d.q y)
      (PParabolic.Existence.Rothe.productMeasure d) := by
  have hmem := PParabolic.Existence.Internal.Existence.Rothe.eulerQProduct_memLp_dual d
  letI : IsFiniteMeasure (PParabolic.Existence.Rothe.productMeasure d) := by
    rw [← PParabolic.Existence.Rothe.cylinder_measure_eq d]
    exact PParabolic.Existence.Internal.Existence.Rothe.cylinder_finite d
  exact hmem.integrable p.dual.q_one_lt.le

end Wiener.Existence.Rothe
end
