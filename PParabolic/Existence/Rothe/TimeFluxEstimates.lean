/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.TimeFlux
public import PParabolic.Existence.Rothe.Geometry
public import PParabolic.Existence.Rothe.EulerOperator
public import PParabolic.Existence.Rothe.TimeSpaces
import PParabolic.FunctionSpaces.TimeDependent.ProductLpFubini
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Time-section gradient maps and the scalar power-sum estimate. -/

@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section

namespace Wiener.Existence.Rothe

open Wiener.Resolutivity.Obstacle

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeGradientGraphAdd {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : NormedAddCommGroup (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeGradientGraphSpace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeGradientGraphComplete {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : CompleteSpace (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_complete p hD

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeGradientXNormed {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.X :=
  @Lp.instNormedAddCommGroup ℝ d.V inferInstance p.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeGradientGraphAdd p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    ⟨p.q_one_lt.le⟩

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeGradientXSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.X :=
  @Lp.instNormedSpace ℝ d.V inferInstance p.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeGradientGraphAdd p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) ℝ
    inferInstance (PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeGradientGraphSpace p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) ⟨p.q_one_lt.le⟩

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeGradientXModule {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : Module ℝ d.X :=
  (PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeGradientXSpace d).toModule

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeGradientCLMSpace (E F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] : NormedSpace ℝ (E →L[ℝ] F) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (E := E) (F := F) (𝕜' := ℝ)

/-- Product-to-time gradient sections have a unique representative. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeGradientSectionEquiv_existsUnique {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    ∃! e : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Rothe.productMeasure d) ≃ₗᵢ[ℝ]
        Lp (Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure d.D)) p.q
          (PParabolic.FunctionSpaces.timeMeasure d.T),
      ∀ f, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
        (e f t : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure d.D]
          fun x => f (x,t) := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let ν := PParabolic.FunctionSpaces.timeMeasure d.T
  let _ : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Existence.Rothe.domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.Existence.Rothe.productMeasure d) := inferInstance
  let _ : IsSeparable (PParabolic.FunctionSpaces.spatialMeasure d.D) := inferInstance
  obtain ⟨e, he, _⟩ :=
    PParabolic.FunctionSpaces.Internal.exists_productLp_equiv_iteratedLp_with_inverse
      (α := PParabolic.Space n) (β := ℝ) (E := PParabolic.HilbertVec n)
      (μ := μ) (ν := ν) p
  refine ⟨e, he, ?_⟩
  intro e' he'
  apply LinearIsometryEquiv.ext
  intro f
  apply Lp.ext
  filter_upwards [he f, he' f] with t h₁ h₂
  exact Lp.ext (h₂.trans h₁.symm)

/-- The product-to-time gradient section equivalence. -/
noncomputable def _root_.PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeGradientSectionEquiv {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Rothe.productMeasure d) ≃ₗᵢ[ℝ]
      Lp (Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure d.D)) p.q
        (PParabolic.FunctionSpaces.timeMeasure d.T) :=
  Classical.choose (PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeGradientSectionEquiv_existsUnique d).exists

/-- The space-time gradient of a source-time graph element. -/
noncomputable def _root_.PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeGradientProduct {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (u : d.X) :
    Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Rothe.productMeasure d) := by
  let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let j : PParabolic.MixedGraph p hD →L[ℝ]
      Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure d.D) := PParabolic.Existence.Internal.Existence.Rothe.gradientMap d
  let J : d.X →L[ℝ]
      Lp (Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure d.D)) p.q (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    j.compLpL p.q (PParabolic.FunctionSpaces.timeMeasure d.T)
  exact (PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeGradientSectionEquiv d).symm (J u)

/-- The section identity and contractive bound for the space-time gradient. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeGradientProduct_spec {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (u : d.X) :
    (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      (PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeGradientSectionEquiv d (PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeGradientProduct d u) t :
        PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure d.D]
          fun x => (u.val t).val.fst.val.snd x) ∧
    ‖PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeGradientProduct d u‖ ≤ ‖u‖ := by
  let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let ν := PParabolic.FunctionSpaces.timeMeasure d.T
  let _ : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Existence.Rothe.domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let j : PParabolic.MixedGraph p hD →L[ℝ] Lp (PParabolic.HilbertVec n) p.q μ := PParabolic.Existence.Internal.Existence.Rothe.gradientMap d
  let J : d.X →L[ℝ] Lp (Lp (PParabolic.HilbertVec n) p.q μ) p.q ν := j.compLpL p.q ν
  let r := J u
  let e := PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeGradientSectionEquiv d
  let g := e.symm r
  have hsec : ∀ᵐ t ∂ν,
      (e g t : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[μ]
        fun x => (u.val t).val.fst.val.snd x := by
    have hr : ∀ᵐ t ∂ν, r t = j (u.val t) := by
      filter_upwards [j.coeFn_compLpL u] with t ht
      exact ht
    filter_upwards [hr] with t hrt
    have hEq : e g = r := e.apply_symm_apply r
    have hEt : e g t = r t := congrArg (fun f => f t) hEq
    have hrt' : r t = j (u.val t) := hrt
    have hval : (e g t : PParabolic.Space n → PParabolic.HilbertVec n) =
        (j (u.val t) : PParabolic.Space n → PParabolic.HilbertVec n) := by
      exact congrArg (fun z : Lp (PParabolic.HilbertVec n) p.q μ =>
        (z : PParabolic.Space n → PParabolic.HilbertVec n)) (hEt.trans hrt')
    have hsrc : (j (u.val t) : PParabolic.Space n → PParabolic.HilbertVec n) =
        fun x => (u.val t).val.fst.val.snd x :=
      congrArg (fun z : Lp (PParabolic.HilbertVec n) p.q μ =>
        (z : PParabolic.Space n → PParabolic.HilbertVec n)) (PParabolic.Existence.Internal.Existence.Rothe.gradientMap_apply d (u.val t))
    exact (Filter.EventuallyEq.of_eq hval).trans (Filter.EventuallyEq.of_eq hsrc)
  have hj (v : PParabolic.MixedGraph p hD) : ‖j v‖ ≤ ‖v‖ := by
    rw [PParabolic.Existence.Internal.Existence.Rothe.gradientMap_apply]
    calc
      ‖v.val.fst.val.snd‖ ≤ ‖v.val.fst.val‖ := WithLp.norm_snd_le _ _
      _ = ‖v.val.fst‖ := rfl
      _ ≤ ‖v.val.fst‖ + ‖v.val.snd‖ := le_add_of_nonneg_right (norm_nonneg _)
      _ ≤ ‖v‖ := by rw [PParabolic.FunctionSpaces.Internal.sourceMixedGraph_norm]
  have htime_ae : ∀ᵐ t ∂ν, ‖r t‖ ≤ ‖u.val t‖ := by
    filter_upwards [j.coeFn_compLpL u] with t ht
    calc
      ‖r t‖ = ‖j (u.val t)‖ := congrArg (fun z => ‖z‖) ht
      _ ≤ ‖u.val t‖ := hj (u.val t)
  have htime : ‖r‖ ≤ ‖u‖ := Lp.norm_le_norm_of_ae_le htime_ae
  have hnorm : ‖PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeGradientProduct d u‖ ≤ ‖u‖ := by
    dsimp [PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeGradientProduct]
    calc
      _ = ‖r‖ := e.symm.norm_map _
      _ ≤ ‖u‖ := htime
  exact ⟨hsec, hnorm⟩

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rpow_sum_estimate (r a b : ℝ) (hr : 0 < r)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ r ≤ (2 : ℝ) ^ r * (a ^ r + b ^ r) := by
  have h : a + b ≤ 2 * max a b := by
    have h1 := le_max_left a b
    have h2 := le_max_right a b
    linarith
  have hm : (max a b) ^ r ≤ a ^ r + b ^ r := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (Real.rpow_nonneg ha r)
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (Real.rpow_nonneg hb r)
  calc
    (a + b) ^ r ≤ (2 * max a b) ^ r := Real.rpow_le_rpow (by positivity) h hr.le
    _ = (2 : ℝ) ^ r * (max a b) ^ r := by
      rw [Real.mul_rpow (by norm_num) (by positivity)]
    _ ≤ (2 : ℝ) ^ r * (a ^ r + b ^ r) :=
      mul_le_mul_of_nonneg_left hm (Real.rpow_nonneg (by norm_num) _)

end Wiener.Existence.Rothe
end
