/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.TimeFluxEstimates
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Product-Lp providers for the abstract evolution flux. -/

@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section

namespace Wiener.Existence.Rothe

open Wiener.Resolutivity.Obstacle

/-- The full Carathéodory field sends every product-space gradient into the dual `Lp` class. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeShiftedFlux_memLp {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (grad : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Rothe.productMeasure d)) :
    MemLp (fun y : PParabolic.Space n × ℝ => PParabolic.RotheData.fullF d y
      (grad y)) p.dual.q (PParabolic.Existence.Rothe.productMeasure d) := by
  letI : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Existence.Rothe.domain_bounded d).measure_lt_top.ne
  letI : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  letI : IsFiniteMeasure (PParabolic.Existence.Rothe.productMeasure d) := inferInstance
  let r : ℝ := p.val - 1
  let g : PParabolic.Space n × ℝ → ℝ := fun _ => d.G ^ r
  let C' : ℝ := d.C * (2 : ℝ) ^ r
  have hg : MemLp g p.dual.q (PParabolic.Existence.Rothe.productMeasure d) := memLp_const _
  exact PParabolic.Analysis.Internal.vector_superposition_memLp p (PParabolic.RotheData.fullF d)
    (PParabolic.Existence.Internal.Existence.Rothe.fullF_aestronglyMeasurable d) (PParabolic.Existence.Internal.Existence.Rothe.fullF_continuous_ae d) g hg C'
    (by simpa only [g, C', r] using PParabolic.Existence.Internal.Existence.Rothe.fullF_growth_standard d)
    (Lp.memLp grad)

/-- The product-Lp representative of the abstract field along the time-dependent gradient. -/
noncomputable def _root_.PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeFluxProduct {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (u : d.X) :
    Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Rothe.productMeasure d) :=
  (PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeShiftedFlux_memLp d (PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeGradientProduct d u)).toLp
    (fun y => PParabolic.RotheData.fullF d y (PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeGradientProduct d u y))

/-- The product-Lp flux agrees almost everywhere with its pointwise field formula. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeFluxProduct_ae {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (u : d.X) :
    (PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeFluxProduct d u : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Rothe.productMeasure d]
      fun y => PParabolic.RotheData.fullF d y (PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeGradientProduct d u y) :=
  (PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeShiftedFlux_memLp d (PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeGradientProduct d u)).coeFn_toLp

/-- The time flux dual is the source divergence functional of the product flux. -/
noncomputable def _root_.PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeFluxToDual {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p)
    (flux : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Rothe.productMeasure d)) : d.XStar :=
  PParabolic.Existence.Internal.Existence.Rothe.eulerFluxTimeDualCore (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d) d.T (PParabolic.Existence.Internal.Existence.Rothe.eulerFluxSectionEquiv d flux)

end Wiener.Existence.Rothe
end
