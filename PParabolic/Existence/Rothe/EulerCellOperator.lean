/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.EulerCellContinuity
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! The generic source Euler operator factors through the spatial gradient. -/

@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace Wiener.Existence.Rothe

open Wiener.Resolutivity.Obstacle

/-- At a common good time the field flux is a continuous function of the
spatial gradient class. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.euler_flux_gradient_factorization {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (t : ℝ) (ht : t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime d) :
    ∃ F : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure d.D) →
        Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D),
      Continuous F ∧ ∀ v : d.V,
        PParabolic.Existence.Internal.Existence.Rothe.eulerCommonFluxAtTime d t ht v = F (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v) := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let _ : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Existence.Rothe.domain_bounded d).measure_lt_top.ne
  let G : PParabolic.Space n → PParabolic.HilbertVec n → PParabolic.HilbertVec n :=
    fun x z => PParabolic.RotheData.fullF d (x,t) z
  have hm : ∀ z, AEStronglyMeasurable (fun x => G x z) μ :=
    fun z => PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime_field_section_measurable d t ht z
  have hc := ht.2.2.2.2.1
  let r : ℝ := p.val - 1
  have hr : 0 < r := sub_pos.mpr p.one_lt
  let g : PParabolic.Space n → ℝ := fun _ => d.G ^ r
  let C' : ℝ := d.C * (2 : ℝ) ^ r
  have hg : MemLp g p.dual.q μ := memLp_const _
  have hG : ∀ᵐ x ∂μ, ∀ z, ‖G x z‖ ≤ C' * (g x + ‖z‖ ^ r) := by
    filter_upwards [PParabolic.Existence.Internal.Existence.Rothe.eulerCommonFlux_growth_bound d t ht] with x hx
    intro z
    simpa [G, C', g, r] using hx z
  let N := PParabolic.Analysis.Internal.vectorNemytskii p G hm hc g hg C' hG
  have hN : Continuous N := PParabolic.Equation.Internal.vectorNemytskii_continuous p G hm hc g hg C' hG
  have heq : PParabolic.Existence.Internal.Existence.Rothe.eulerCommonFluxAtTime d t ht = N ∘ PParabolic.Existence.Internal.Existence.Rothe.gradientMap d := by
    funext v
    apply Lp.ext
    filter_upwards [PParabolic.Existence.Internal.Existence.Rothe.eulerCommonFluxAtTime_ae d t ht v,
      PParabolic.Analysis.Internal.coeFn_vectorNemytskii p G hm hc g hg C' hG (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v)]
      with x hflux hNemy
    exact hflux.trans hNemy.symm
  refine ⟨N, hN, ?_⟩
  intro v
  exact congrFun heq v

end Wiener.Existence.Rothe
end
