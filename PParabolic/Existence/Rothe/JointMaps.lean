/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.TimeSpaces
public import PParabolic.Existence.Rothe.EulerOperator
import PParabolic.FunctionSpaces.TimeDependent.ProductLpFubini
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Module.Basic
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Joint value and gradient representatives on the evolution cylinder. -/

@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section

namespace Wiener.Existence.Rothe

open Wiener.Resolutivity.Obstacle

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.c9EvolutionGraphNormedAdd {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : NormedAddCommGroup (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.c9EvolutionGraphNormedSpace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.c9EvolutionGraphComplete {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : CompleteSpace (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_complete p hD

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.c9EvolutionXAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.X :=
  @Lp.instNormedAddCommGroup ℝ d.V inferInstance p.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Existence.Internal.Existence.Rothe.c9EvolutionGraphNormedAdd p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    ⟨p.q_one_lt.le⟩

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.c9EvolutionXSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.X :=
  @Lp.instNormedSpace ℝ d.V inferInstance p.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Existence.Internal.Existence.Rothe.c9EvolutionGraphNormedAdd p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) ℝ
    inferInstance (PParabolic.Existence.Internal.Existence.Rothe.c9EvolutionGraphNormedSpace p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) ⟨p.q_one_lt.le⟩

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.c9EvolutionTimeModule {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Existence.Rothe.c9EvolutionXAdd d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Existence.Rothe.c9EvolutionXSpace d)

/-- The joint value representative of a source-time graph element. -/
noncomputable def _root_.PParabolic.Existence.Internal.Existence.Rothe.c9FixedValueProduct {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : d.X →L[ℝ]
      Lp ℝ p.q (PParabolic.Existence.Rothe.productMeasure d) := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let ν := PParabolic.FunctionSpaces.timeMeasure d.T
  let _ : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Existence.Rothe.domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let hEquiv := PParabolic.FunctionSpaces.Internal.exists_productLp_equiv_iteratedLp_with_inverse
      (α := PParabolic.Space n) (β := ℝ) (E := ℝ) (μ := μ) (ν := ν) p
  let e := Classical.choose hEquiv
  let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let j : PParabolic.MixedGraph p hD →L[ℝ] Lp ℝ p.q μ := PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD
  exact e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (j.compLpL p.q ν)

/-- The joint gradient representative of a source-time graph element. -/
noncomputable def _root_.PParabolic.Existence.Internal.Existence.Rothe.c9FixedGradientProduct {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : d.X →L[ℝ]
      Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Rothe.productMeasure d) := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let ν := PParabolic.FunctionSpaces.timeMeasure d.T
  let _ : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Existence.Rothe.domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let hEquiv := PParabolic.FunctionSpaces.Internal.exists_productLp_equiv_iteratedLp_with_inverse
      (α := PParabolic.Space n) (β := ℝ) (E := PParabolic.HilbertVec n) (μ := μ) (ν := ν) p
  let e := Classical.choose hEquiv
  let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let j : PParabolic.MixedGraph p hD →L[ℝ]
      Lp (PParabolic.HilbertVec n) p.q μ := PParabolic.Existence.Internal.Existence.Rothe.gradientMap d
  exact e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (j.compLpL p.q ν)

/-- The joint value representative agrees with the graph value on almost every section. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.c9FixedValueProduct_sections {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (u : d.X) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      PParabolic.Existence.Internal.Existence.Rothe.c9FixedValueProduct d u (x,t) =
        PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          (u.1 t) x := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let ν := PParabolic.FunctionSpaces.timeMeasure d.T
  let _ : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Existence.Rothe.domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let hEquiv := PParabolic.FunctionSpaces.Internal.exists_productLp_equiv_iteratedLp_with_inverse
      (α := PParabolic.Space n) (β := ℝ) (E := ℝ) (μ := μ) (ν := ν) p
  let e := Classical.choose hEquiv
  have hie := (Classical.choose_spec hEquiv).2
  let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let j : PParabolic.MixedGraph p hD →L[ℝ] Lp ℝ p.q μ := PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD
  have hj := j.coeFn_compLpL u
  have hsec := hie (j.compLpL p.q ν u)
  change ∀ᵐ t ∂ν, ∀ᵐ x ∂μ,
    PParabolic.Existence.Internal.Existence.Rothe.c9FixedValueProduct d u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD (u.1 t) x
  filter_upwards [hsec, hj] with t hsec hj
  filter_upwards [hsec, Lp.ext_iff.mp hj] with x hx hjx
  exact hx.symm.trans hjx

/-- The joint gradient representative agrees with the graph gradient on almost every section. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.c9FixedGradientProduct_sections {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (u : d.X) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      PParabolic.Existence.Internal.Existence.Rothe.c9FixedGradientProduct d u (x,t) = PParabolic.Existence.Internal.Existence.Rothe.gradientMap d (u.1 t) x := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let ν := PParabolic.FunctionSpaces.timeMeasure d.T
  let _ : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Existence.Rothe.domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let hEquiv := PParabolic.FunctionSpaces.Internal.exists_productLp_equiv_iteratedLp_with_inverse
      (α := PParabolic.Space n) (β := ℝ) (E := PParabolic.HilbertVec n) (μ := μ) (ν := ν) p
  let e := Classical.choose hEquiv
  have hie := (Classical.choose_spec hEquiv).2
  let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let j : PParabolic.MixedGraph p hD →L[ℝ]
      Lp (PParabolic.HilbertVec n) p.q μ := PParabolic.Existence.Internal.Existence.Rothe.gradientMap d
  have hj := j.coeFn_compLpL u
  have hsec := hie (j.compLpL p.q ν u)
  change ∀ᵐ t ∂ν, ∀ᵐ x ∂μ,
    PParabolic.Existence.Internal.Existence.Rothe.c9FixedGradientProduct d u (x,t) = PParabolic.Existence.Internal.Existence.Rothe.gradientMap d (u.1 t) x
  filter_upwards [hsec, hj] with t hsec hj
  filter_upwards [hsec, Lp.ext_iff.mp hj] with x hx hjx
  exact hx.symm.trans hjx

/-- Joint value and gradient maps for the source graph on space-time. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.c9_source_joint_maps {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    ∃ (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Rothe.productMeasure d))
      (J : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Rothe.productMeasure d)),
      (∀ (u : d.X), ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
        P u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          (u.val t) x) ∧
      (∀ (u : d.X), ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
        J u (x,t) = PParabolic.Existence.Internal.Existence.Rothe.gradientMap d (u.val t) x) := by
  exact ⟨PParabolic.Existence.Internal.Existence.Rothe.c9FixedValueProduct d, PParabolic.Existence.Internal.Existence.Rothe.c9FixedGradientProduct d,
    PParabolic.Existence.Internal.Existence.Rothe.c9FixedValueProduct_sections d, PParabolic.Existence.Internal.Existence.Rothe.c9FixedGradientProduct_sections d⟩

end Wiener.Existence.Rothe
end
