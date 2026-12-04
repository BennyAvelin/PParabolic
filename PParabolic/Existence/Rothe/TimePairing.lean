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


/-! Pairing identities for product-time representatives of evolution gradients. -/

@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section

namespace Wiener.Existence.Rothe

open Wiener.Resolutivity.Obstacle

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.timePairingGraphNormedAdd {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : NormedAddCommGroup (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.timePairingGraphNormedSpace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.timePairingGraphComplete {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : CompleteSpace (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_complete p hD

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.timePairingXNormed {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.X :=
  @Lp.instNormedAddCommGroup ℝ d.V inferInstance p.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Existence.Internal.Existence.Rothe.timePairingGraphNormedAdd p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    ⟨p.q_one_lt.le⟩

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.timePairingXSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.X :=
  @Lp.instNormedSpace ℝ d.V inferInstance p.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Existence.Internal.Existence.Rothe.timePairingGraphNormedAdd p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) ℝ
    inferInstance (PParabolic.Existence.Internal.Existence.Rothe.timePairingGraphNormedSpace p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) ⟨p.q_one_lt.le⟩

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.timePairingXModule {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : Module ℝ d.X :=
  (PParabolic.Existence.Internal.Existence.Rothe.timePairingXSpace d).toModule

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.timePairingCLMNormedSpace (E F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] : NormedSpace ℝ (E →L[ℝ] F) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ)
    (E := E) (F := F) (𝕜' := ℝ)

/-- A product-Lp gradient map is uniquely determined by its almost-everywhere time-space
sections. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.c10Parent_gradient_map_identity {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p)
    (Gmap : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Rothe.productMeasure d))
    (hG : ∀ w, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      Gmap w (x,t) = PParabolic.Existence.Internal.Existence.Rothe.gradientMap d (w.1 t) x)
    (w : d.X) : Gmap w = PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeGradientProduct d w := by
  let e := PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeGradientSectionEquiv d
  have he : ∀ f, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      (e f t : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure d.D]
        fun x => f (x,t) :=
    Classical.choose_spec (PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeGradientSectionEquiv_existsUnique d).exists
  have heG := he (Gmap w)
  have hGsections := hG w
  have hGradSpec := (PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeGradientProduct_spec d w).1
  have hIter : e (Gmap w) = e (PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeGradientProduct d w) := by
    apply Lp.ext
    filter_upwards [heG, hGsections, hGradSpec] with t h₁ h₃ h₄
    apply Lp.ext
    have hmap : (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d (w.1 t) : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure d.D] fun x => (w.val t).val.fst.val.snd x := by
      exact Lp.ext_iff.mp (PParabolic.Existence.Internal.Existence.Rothe.gradientMap_apply d (w.1 t))
    filter_upwards [h₁, h₃, h₄, hmap] with x h₁ h₃ h₄ hmap
    exact h₁.trans (h₃.trans (hmap.trans h₄.symm))
  exact e.injective hIter

end Wiener.Existence.Rothe
end
