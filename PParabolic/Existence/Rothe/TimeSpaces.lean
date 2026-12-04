/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.EulerScheme
public import PParabolic.Existence.Rothe.EulerOperator
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Canonical product-to-time representations for the evolution cylinder. -/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
noncomputable section

namespace Wiener.Existence.Rothe

open Wiener.Resolutivity.Obstacle

local instance _root_.PParabolic.Existence.Internal.instEulerCellContinuity65868414 (p : PParabolic.Exponent) : ENNReal.HolderConjugate p.dual.q p.q :=
  p.holder_conjugate.symm

/-- The weak time-derivative identity in the source `V,H,V*` carriers. -/
def _root_.PParabolic.Existence.Internal.Existence.Rothe.evolutionDerivativeIdentity {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (u : d.X) (G : d.XStar) : Prop :=
  ∀ v : d.V, ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
    HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 d.T →
      (∫ t, G.1 t v * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
        -(∫ t, inner ℝ
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.1 t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) *
          deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T)

/-- Continuous extended norm on the time-dependent dual of the evolution graph. -/
@[instance_reducible] def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerDataDualContinuousENorm {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : ContinuousENorm (StrongDual ℝ d.V) :=
  PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualContinuousENorm d

/-- The product-to-time `Lp` equivalence has a unique section representative. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerProductSectionEquiv_existsUnique {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    ∃! e : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Rothe.productMeasure d) ≃ₗᵢ[ℝ]
        Lp (Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D)) p.dual.q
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
  let _ : IsSeparable μ := inferInstance
  obtain ⟨e, he, _⟩ :=
    PParabolic.FunctionSpaces.Internal.exists_productLp_equiv_iteratedLp_with_inverse
      (α := PParabolic.Space n) (β := ℝ) (E := PParabolic.HilbertVec n)
      (μ := μ) (ν := ν) p.dual
  refine ⟨e, he, ?_⟩
  intro e' he'
  apply LinearIsometryEquiv.ext
  intro f
  apply Lp.ext
  filter_upwards [he f, he' f] with t h₁ h₂
  exact Lp.ext (h₂.trans h₁.symm)

/-- The canonical product-to-time section equivalence for the Euler flux. -/
noncomputable def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerFluxSectionEquiv {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Rothe.productMeasure d) ≃ₗᵢ[ℝ]
      Lp (Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D)) p.dual.q
        (PParabolic.FunctionSpaces.timeMeasure d.T) :=
  Classical.choose (PParabolic.Existence.Internal.Existence.Rothe.eulerProductSectionEquiv_existsUnique d).exists

/-- The time sections of the abstract product flux. -/
noncomputable def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerFluxSections {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (v : d.V) :
    Lp (Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D)) p.dual.q
      (PParabolic.FunctionSpaces.timeMeasure d.T) :=
  PParabolic.Existence.Internal.Existence.Rothe.eulerFluxSectionEquiv d (PParabolic.Existence.Internal.Existence.Rothe.fluxProduct d v)

/-- A product-a.e. statement holds on almost every spatial time section. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.euler_ae_product_sections {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) {P : PParabolic.Space n × ℝ → Prop}
    (hP : ∀ᵐ y ∂PParabolic.Existence.Rothe.productMeasure d, P y) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D, P (x,t) :=
  PParabolic.Existence.Internal.Existence.Rothe.eulerSpatialSections_ae d hP

/-- The section representative of the abstract flux agrees with its field formula. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerFluxSections_ae {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (v : d.V) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      (PParabolic.Existence.Internal.Existence.Rothe.eulerFluxSections d v t : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure d.D] fun x =>
          PParabolic.RotheData.fullF d (x,t) (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v x) := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let ν := PParabolic.FunctionSpaces.timeMeasure d.T
  let _ : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Existence.Rothe.domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.Existence.Rothe.productMeasure d) := inferInstance
  have heq := Classical.choose_spec
    (PParabolic.Existence.Internal.Existence.Rothe.eulerProductSectionEquiv_existsUnique d).exists
  have hsection : ∀ᵐ t ∂ν,
      (PParabolic.Existence.Internal.Existence.Rothe.eulerFluxSectionEquiv d (PParabolic.Existence.Internal.Existence.Rothe.fluxProduct d v) t :
        PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[μ] fun x => PParabolic.Existence.Internal.Existence.Rothe.fluxProduct d v (x,t) :=
    heq (PParabolic.Existence.Internal.Existence.Rothe.fluxProduct d v)
  have hprodSection : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ,
      PParabolic.Existence.Internal.Existence.Rothe.fluxProduct d v (x,t) =
        PParabolic.RotheData.fullF d (x,t) (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v x) :=
    PParabolic.Existence.Internal.Existence.Rothe.euler_ae_product_sections d (PParabolic.Existence.Internal.Existence.Rothe.fluxProduct_ae d v)
  filter_upwards [hsection, hprodSection] with t hs hp
  filter_upwards [hs, hp] with x hs hp
  exact hs.trans hp

/-- Pairing a flux section with a graph gradient preserves its a.e. formula. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerFluxSections_pairing_ae {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (v w : d.V) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      (fun x : PParabolic.Space n =>
        inner ℝ (PParabolic.Existence.Internal.Existence.Rothe.eulerFluxSections d v t x) (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d w x)) =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure d.D] fun x =>
            inner ℝ (PParabolic.RotheData.fullF d (x,t) (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v x))
              (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d w x) := by
  filter_upwards [PParabolic.Existence.Internal.Existence.Rothe.eulerFluxSections_ae d v] with t ht
  filter_upwards [ht] with x hx
  exact congrArg (fun z : PParabolic.HilbertVec n => inner ℝ z (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d w x)) hx

end Wiener.Existence.Rothe
end
