/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.EulerUniformEnergyBounds
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Norm representatives of the abstract Euler flux. -/

@[expose] public section
open MeasureTheory
open scoped ENNReal Wiener.Existence.Rothe
noncomputable section

namespace Wiener.Existence.Rothe

/-- The product-integral flux estimate yields its `Lᵖ` norm estimate. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerFluxRepresentative {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) (B : ℝ)
    (hf : MemLp (fun y => PParabolic.RotheData.fullF d y
      (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u y.2) y.1))
      p.dual.q (PParabolic.Existence.Rothe.productMeasure d))
    (hB : (∫ y, ‖PParabolic.RotheData.fullF d y
      (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u y.2) y.1)‖ ^ p.conjugate
        ∂PParabolic.Existence.Rothe.productMeasure d) ≤ B) :
    ‖hf.toLp (fun y => PParabolic.RotheData.fullF d y
      (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u y.2) y.1))‖ ≤
      B ^ (1 / p.conjugate) := by
  have h := PParabolic.Existence.Internal.Existence.Rothe.eulerTimeLpNormBound (PParabolic.Existence.Rothe.productMeasure d) p.dual _ hf B (by
    simpa only [PParabolic.Exponent.dual_val] using hB)
  simpa only [PParabolic.Exponent.dual_val] using h

end Wiener.Existence.Rothe
end
