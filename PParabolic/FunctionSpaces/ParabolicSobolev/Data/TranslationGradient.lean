/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.ParabolicSobolev.Data.GraphClosed
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Group.Integral
public import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.SmoothDensity.Translation
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity


/-! Translation acts on the actual whole-space value and gradient classes. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace Wiener.Resolutivity

local instance _root_.PParabolic.FunctionSpaces.Internal.Resolutivity.factTwoLp : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- Translation of an actual Lp equivalence class by a spatial vector. -/
noncomputable def _root_.PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateLp {n : ℕ} (q : ℝ≥0∞)
    [Fact (1 ≤ q)] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [IsBoundedSMul ℝ E] (y : PParabolic.Space n) :
    Lp E q (volume : Measure (PParabolic.Space n)) →ₗᵢ[ℝ]
      Lp E q (volume : Measure (PParabolic.Space n)) :=
  Lp.compMeasurePreservingₗᵢ ℝ (fun x : PParabolic.Space n => x + y)
    (measurePreserving_add_right (volume : Measure (PParabolic.Space n)) y)

theorem _root_.PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateLp_ae {n : ℕ} (q : ℝ≥0∞) [Fact (1 ≤ q)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [IsBoundedSMul ℝ E]
    (y : PParabolic.Space n) (f : Lp E q (volume : Measure (PParabolic.Space n))) :
    (PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateLp q y f : PParabolic.Space n → E) =ᵐ[volume]
      fun x => f (x + y) := by
  change (Lp.compMeasurePreserving (fun x : PParabolic.Space n => x + y)
      (measurePreserving_add_right (volume : Measure (PParabolic.Space n)) y) f :
        PParabolic.Space n → E) =ᵐ[volume] _
  exact Lp.coeFn_compMeasurePreserving f
    (measurePreserving_add_right (volume : Measure (PParabolic.Space n)) y)

private theorem wholeSpaceTranslateLp_norm {n : ℕ} (q : ℝ≥0∞) [Fact (1 ≤ q)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [IsBoundedSMul ℝ E]
    (y : PParabolic.Space n) (f : Lp E q (volume : Measure (PParabolic.Space n))) :
    ‖PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateLp q y f‖ = ‖f‖ := by
  change ‖Lp.compMeasurePreserving (fun x : PParabolic.Space n => x + y)
    (measurePreserving_add_right (volume : Measure (PParabolic.Space n)) y) f‖ = ‖f‖
  exact Lp.norm_compMeasurePreserving f
    (measurePreserving_add_right (volume : Measure (PParabolic.Space n)) y)

private theorem wholeSpaceTranslateLp_left_inverse {n : ℕ} (q : ℝ≥0∞) [Fact (1 ≤ q)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [IsBoundedSMul ℝ E]
    (y : PParabolic.Space n) (f : Lp E q (volume : Measure (PParabolic.Space n))) :
    PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateLp q (-y) (PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateLp q y f) = f := by
  change Lp.compMeasurePreserving (fun x : PParabolic.Space n => x - y)
      (measurePreserving_add_right (volume : Measure (PParabolic.Space n)) (-y))
      (Lp.compMeasurePreserving (fun x : PParabolic.Space n => x + y)
        (measurePreserving_add_right (volume : Measure (PParabolic.Space n)) y) f) = f
  have hcomp := Lp.compMeasurePreserving_comp_apply f
    (measurePreserving_add_right (volume : Measure (PParabolic.Space n)) y)
    (measurePreserving_add_right (volume : Measure (PParabolic.Space n)) (-y))
  calc
    _ = Lp.compMeasurePreserving
        ((fun x : PParabolic.Space n => x + y) ∘ fun x => x - y)
        ((measurePreserving_add_right (volume : Measure (PParabolic.Space n)) y).comp
          (measurePreserving_add_right (volume : Measure (PParabolic.Space n)) (-y))) f := hcomp.symm
    _ = f := by
      apply Lp.ext
      have hcoe := Lp.coeFn_compMeasurePreserving f
        ((measurePreserving_add_right (volume : Measure (PParabolic.Space n)) y).comp
          (measurePreserving_add_right (volume : Measure (PParabolic.Space n)) (-y)))
      filter_upwards [hcoe] with x hx
      simpa [Function.comp_def, sub_eq_add_neg, add_assoc] using hx

private theorem wholeSpaceTranslateLp_right_inverse {n : ℕ} (q : ℝ≥0∞) [Fact (1 ≤ q)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [IsBoundedSMul ℝ E]
    (y : PParabolic.Space n) (f : Lp E q (volume : Measure (PParabolic.Space n))) :
    PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateLp q y (PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateLp q (-y) f) = f := by
  simpa only [neg_neg] using wholeSpaceTranslateLp_left_inverse q (-y) f

/-- The source resolutivity graph action, with the translated L2 value and Lp gradient. -/
noncomputable def _root_.PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateHomogeneous {n : ℕ} (p : PParabolic.Exponent)
    (y : PParabolic.Space n) :
    PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule (n := n) p → PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule (n := n) p := by
  haveI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  intro z
  let u := PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateLp (2 : ℝ≥0∞) y z.val.fst
  let G := PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateLp p.q y z.val.snd
  let w : WithLp 1 (Lp ℝ 2 (volume : Measure (PParabolic.Space n)) ×
      Lp (PParabolic.HilbertVec n) p.q (volume : Measure (PParabolic.Space n))) :=
    WithLp.toLp 1 (u, G)
  have hw : PParabolic.FunctionSpaces.HasWeakGradientOn Set.univ (z.val.fst : PParabolic.Space n → ℝ)
      (fun x i => z.val.snd x i) :=
    (PParabolic.FunctionSpaces.Resolutivity.mem_wholeSpaceHomogeneousGraphSubmodule_iff p z.val).mp z.property
  have hraw : PParabolic.FunctionSpaces.HasWeakGradientOn Set.univ
      (fun x => z.val.fst (x + y)) (fun x => z.val.snd (x + y)) := by
    simpa only [Set.preimage_univ] using
      PParabolic.FunctionSpaces.Internal.BoundaryTrace.weakGradient_translate hw y
  have hu : (u : PParabolic.Space n → ℝ) =ᵐ[volume.restrict Set.univ]
      fun x => z.val.fst (x + y) := by
    simpa only [Measure.restrict_univ] using
      PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateLp_ae (2 : ℝ≥0∞) y z.val.fst
  have hGvec : (G : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume]
      fun x => z.val.snd (x + y) :=
    PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateLp_ae p.q y z.val.snd
  have hG : ∀ i : Fin n,
      (fun x => G x i) =ᵐ[volume.restrict Set.univ]
        fun x => z.val.snd (x + y) i := by
    intro i
    have hi : (fun x => G x i) =ᵐ[volume]
        fun x => z.val.snd (x + y) i := by
      filter_upwards [hGvec] with x hx
      exact congrArg (fun g : PParabolic.HilbertVec n => g i) hx
    simpa only [Measure.restrict_univ] using hi
  have htranslated := (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := hraw) hu.symm (fun i => (hG i).symm))
  have hmem : w ∈ PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule (n := n) p :=
    (PParabolic.FunctionSpaces.Resolutivity.mem_wholeSpaceHomogeneousGraphSubmodule_iff p w).mpr htranslated
  exact ⟨w, hmem⟩

theorem _root_.PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateHomogeneous_components {n : ℕ} (p : PParabolic.Exponent)
    (y : PParabolic.Space n) (z : PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule (n := n) p) :
    (PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateHomogeneous p y z).val.fst =
      PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateLp (2 : ℝ≥0∞) y z.val.fst ∧
    (PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateHomogeneous p y z).val.snd =
      PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateLp p.q y z.val.snd := by
  constructor <;> rfl

private theorem wholeSpaceTranslateHomogeneous_add {n : ℕ} (p : PParabolic.Exponent)
    (y : PParabolic.Space n) (z w : PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule (n := n) p) :
    PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateHomogeneous p y (z + w) =
      PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateHomogeneous p y z + PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateHomogeneous p y w := by
  apply Subtype.ext
  apply WithLp.ofLp_injective 1
  apply Prod.ext
  · exact (PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateLp (2 : ℝ≥0∞) y).map_add z.val.fst w.val.fst
  · exact (PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateLp p.q y).map_add z.val.snd w.val.snd

private theorem wholeSpaceTranslateHomogeneous_smul {n : ℕ} (p : PParabolic.Exponent)
    (y : PParabolic.Space n) (c : ℝ) (z : PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule (n := n) p) :
    PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateHomogeneous p y (c • z) =
      c • PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateHomogeneous p y z := by
  apply Subtype.ext
  apply WithLp.ofLp_injective 1
  apply Prod.ext
  · exact (PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateLp (2 : ℝ≥0∞) y).map_smul c z.val.fst
  · exact (PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateLp p.q y).map_smul c z.val.snd

private theorem wholeSpaceTranslateHomogeneous_left_inverse {n : ℕ} (p : PParabolic.Exponent)
    (y : PParabolic.Space n) (z : PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule (n := n) p) :
    PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateHomogeneous p (-y) (PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateHomogeneous p y z) = z := by
  apply Subtype.ext
  apply WithLp.ofLp_injective 1
  apply Prod.ext
  · exact wholeSpaceTranslateLp_left_inverse (2 : ℝ≥0∞) y z.val.fst
  · exact wholeSpaceTranslateLp_left_inverse p.q y z.val.snd

private theorem wholeSpaceTranslateHomogeneous_right_inverse {n : ℕ} (p : PParabolic.Exponent)
    (y : PParabolic.Space n) (z : PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule (n := n) p) :
    PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateHomogeneous p y (PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateHomogeneous p (-y) z) = z := by
  simpa only [neg_neg] using wholeSpaceTranslateHomogeneous_left_inverse p (-y) z

private theorem wholeSpaceTranslateHomogeneous_norm {n : ℕ} (p : PParabolic.Exponent)
    (y : PParabolic.Space n) (z : PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule (n := n) p) :
    ‖PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateHomogeneous p y z‖ = ‖z‖ := by
  change ‖WithLp.toLp 1
      (PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateLp (2 : ℝ≥0∞) y z.val.fst,
        PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateLp p.q y z.val.snd)‖ = ‖z.val‖
  calc
    ‖WithLp.toLp 1
        (PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateLp (2 : ℝ≥0∞) y z.val.fst,
          PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateLp p.q y z.val.snd)‖ =
        ‖PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateLp (2 : ℝ≥0∞) y z.val.fst‖ +
          ‖PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateLp p.q y z.val.snd‖ := by
            simpa only [ENNReal.toReal_one, one_div, inv_one, Real.rpow_one,
              WithLp.toLp_fst, WithLp.toLp_snd] using
              (WithLp.prod_norm_eq_add (p := 1) (by norm_num)
                (WithLp.toLp 1 (PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateLp (2 : ℝ≥0∞) y z.val.fst,
                  PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateLp p.q y z.val.snd)))
    _ = ‖z.val.fst‖ + ‖z.val.snd‖ := by
      rw [wholeSpaceTranslateLp_norm, wholeSpaceTranslateLp_norm]
    _ = ‖z.val‖ := by
      symm
      simpa only [ENNReal.toReal_one, one_div, inv_one, Real.rpow_one] using
        (WithLp.prod_norm_eq_add (p := 1) (by norm_num) z.val)

private theorem wholeSpaceTranslateHomogeneous_bijective {n : ℕ} (p : PParabolic.Exponent)
    (y : PParabolic.Space n) : Function.Bijective (PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateHomogeneous p y) := by
  constructor
  · intro z w h
    have h' := congrArg (PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateHomogeneous p (-y)) h
    simpa only [wholeSpaceTranslateHomogeneous_left_inverse] using h'
  · intro z
    exact ⟨PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateHomogeneous p (-y) z,
      wholeSpaceTranslateHomogeneous_right_inverse p y z⟩

/-- The source functional, using the original L2 value and Lp gradient classes. -/
noncomputable def _root_.PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceResolventFunctional {n : ℕ} (p : PParabolic.Exponent)
    (lam : ℝ) (g : Lp ℝ 2 (volume : Measure (PParabolic.Space n)))
    (z : PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule (n := n) p) : ℝ :=
  (1 / 2 : ℝ) * ‖z.val.fst - g‖ ^ (2 : ℕ) +
    lam / p.val * ‖z.val.snd‖ ^ p.val

private theorem wholeSpaceResolventFunctional_translation {n : ℕ} (p : PParabolic.Exponent)
    (lam : ℝ) (g : Lp ℝ 2 (volume : Measure (PParabolic.Space n)))
    (y : PParabolic.Space n) (z : PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule (n := n) p) :
    PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceResolventFunctional p lam (PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateLp (2 : ℝ≥0∞) y g)
        (PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateHomogeneous p y z) =
      PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceResolventFunctional p lam g z := by
  change (1 / 2 : ℝ) *
      ‖PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateLp (2 : ℝ≥0∞) y z.val.fst -
        PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateLp (2 : ℝ≥0∞) y g‖ ^ (2 : ℕ) +
      lam / p.val * ‖PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateLp p.q y z.val.snd‖ ^ p.val =
    (1 / 2 : ℝ) * ‖z.val.fst - g‖ ^ (2 : ℕ) + lam / p.val * ‖z.val.snd‖ ^ p.val
  rw [← (PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateLp (2 : ℝ≥0∞) y).map_sub,
    wholeSpaceTranslateLp_norm, wholeSpaceTranslateLp_norm]

private theorem wholeSpaceTranslation_test_integral_change {n : ℕ}
    (y : PParabolic.Space n) (u : PParabolic.Space n → ℝ)
    (G : PParabolic.Space n → PParabolic.Space n)
    (hweak : PParabolic.FunctionSpaces.HasWeakGradientOn Set.univ u G)
    (φ : PParabolic.Space n → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφc : HasCompactSupport φ) (i : Fin n) :
    let ψ : PParabolic.Space n → ℝ := fun z => φ (z - y)
    ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧
      ((∫ x, u (x + y) * (fderiv ℝ φ x) (PParabolic.FunctionSpaces.Internal.basisVec i) ∂volume +
          ∫ x, G (x + y) i * φ x ∂volume =
        ∫ z, u z * (fderiv ℝ ψ z) (PParabolic.FunctionSpaces.Internal.basisVec i) ∂volume +
          ∫ z, G z i * ψ z ∂volume) ∧
        (∫ z, u z * (fderiv ℝ ψ z) (PParabolic.FunctionSpaces.Internal.basisVec i) ∂volume +
          ∫ z, G z i * ψ z ∂volume = 0)) := by
  let ψ : PParabolic.Space n → ℝ := fun z => φ (z - y)
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := hφ.comp (contDiff_id.sub contDiff_const)
  have hψc : HasCompactSupport ψ := hφc.comp_homeomorph (Homeomorph.subRight y)
  have hderiv (z : PParabolic.Space n) : fderiv ℝ ψ z = fderiv ℝ φ (z-y) := by
    have h := ((hφ.differentiable (by norm_num)).differentiableAt (x := z-y)).hasFDerivAt.comp z
      ((hasFDerivAt_id z).sub_const y)
    simpa only [Function.comp_def, id_eq, ψ, ContinuousLinearMap.comp_id] using h.fderiv
  have hleft := (measurePreserving_add_right
      (volume : Measure (PParabolic.Space n)) y).setIntegral_preimage_emb
        (Homeomorph.addRight y).measurableEmbedding
        (fun z => u z * (fderiv ℝ ψ z) (PParabolic.FunctionSpaces.Internal.basisVec i)) Set.univ
  have hright := (measurePreserving_add_right
      (volume : Measure (PParabolic.Space n)) y).setIntegral_preimage_emb
        (Homeomorph.addRight y).measurableEmbedding
        (fun z => G z i * ψ z) Set.univ
  have hleft' :
      ∫ x, u (x+y) * (fderiv ℝ φ x) (PParabolic.FunctionSpaces.Internal.basisVec i) ∂volume =
        ∫ z, u z * (fderiv ℝ ψ z) (PParabolic.FunctionSpaces.Internal.basisVec i) ∂volume := by
    simpa only [Set.preimage_univ, setIntegral_univ, hderiv, add_sub_cancel_right] using hleft
  have hright' :
      ∫ x, G (x+y) i * φ x ∂volume = ∫ z, G z i * ψ z ∂volume := by
    simpa only [Set.preimage_univ, setIntegral_univ, ψ, add_sub_cancel_right] using hright
  have hweak' :
      ∫ z, u z * (fderiv ℝ ψ z) (PParabolic.FunctionSpaces.Internal.basisVec i) ∂volume =
        -∫ z, G z i * ψ z ∂volume := by
    have h := hweak i ψ hψ hψc (Set.subset_univ _)
    simpa only [PParabolic.FunctionSpaces.HasWeakGradientOn, PParabolic.FunctionSpaces.Internal.HasWeakPartialDerivOn, setIntegral_univ] using h
  refine ⟨hψ,hψc,?_,?_⟩
  · rw [hleft',hright']
  · linarith [hweak']

/-- The source translation interface on the homogeneous graph and its resolvent functional. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceHomogeneousTranslation_transport {n : ℕ} (_hn : 1 ≤ n)
    (p : PParabolic.Exponent) :
    ∀ y : PParabolic.Space n,
      (∀ z : PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule (n := n) p,
        ((PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateHomogeneous p y z).val.fst =ᵐ[volume]
            fun x => z.val.fst (x + y)) ∧
        ((PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateHomogeneous p y z).val.snd =ᵐ[volume]
            fun x => z.val.snd (x + y))) ∧
      (∀ z : PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule (n := n) p,
        PParabolic.FunctionSpaces.HasWeakGradientOn Set.univ
          ((PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateHomogeneous p y z).val.fst : PParabolic.Space n → ℝ)
          (fun x i => (PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateHomogeneous p y z).val.snd x i)) ∧
      (∀ z : PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule (n := n) p,
        ∀ φ : PParabolic.Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
          ∀ i : Fin n,
            let ψ : PParabolic.Space n → ℝ := fun z => φ (z-y)
            ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧
              ((∫ x, z.val.fst (x+y) * (fderiv ℝ φ x) (PParabolic.FunctionSpaces.Internal.basisVec i) ∂volume +
                  ∫ x, z.val.snd (x+y) i * φ x ∂volume =
                ∫ z', z.val.fst z' * (fderiv ℝ ψ z') (PParabolic.FunctionSpaces.Internal.basisVec i) ∂volume +
                  ∫ z', z.val.snd z' i * ψ z' ∂volume) ∧
                (∫ z', z.val.fst z' * (fderiv ℝ ψ z') (PParabolic.FunctionSpaces.Internal.basisVec i) ∂volume +
                  ∫ z', z.val.snd z' i * ψ z' ∂volume = 0))) ∧
      (∀ z : PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule (n := n) p,
        ‖(PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateHomogeneous p y z).val.fst‖ = ‖z.val.fst‖ ∧
        ‖(PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateHomogeneous p y z).val.snd‖ = ‖z.val.snd‖) ∧
      (∀ z w : PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule (n := n) p,
        PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateHomogeneous p y (z + w) =
          PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateHomogeneous p y z + PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateHomogeneous p y w) ∧
      (∀ (c : ℝ) (z : PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule (n := n) p),
        PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateHomogeneous p y (c • z) =
          c • PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateHomogeneous p y z) ∧
      (∀ z : PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule (n := n) p,
        ‖PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateHomogeneous p y z‖ = ‖z‖) ∧
      Function.Bijective (PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateHomogeneous p y) ∧
      (∀ z : PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule (n := n) p,
        PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateHomogeneous p (-y) (PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateHomogeneous p y z) = z ∧
        PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateHomogeneous p y (PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateHomogeneous p (-y) z) = z) ∧
      (∀ (g : Lp ℝ 2 (volume : Measure (PParabolic.Space n))) (lam : ℝ),
        0 < lam →
        ∀ z : PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule (n := n) p,
          PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceResolventFunctional p lam (PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateLp 2 y g)
              (PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateHomogeneous p y z) =
            PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceResolventFunctional p lam g z) := by
  intro y
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    rcases PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateHomogeneous_components p y z with ⟨hu, hG⟩
    constructor
    · rw [hu]
      exact PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateLp_ae (2 : ℝ≥0∞) y z.val.fst
    · rw [hG]
      exact PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateLp_ae p.q y z.val.snd
  · intro z
    exact (PParabolic.FunctionSpaces.Resolutivity.mem_wholeSpaceHomogeneousGraphSubmodule_iff (n := n) p
      (PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateHomogeneous p y z).val).mp
        (PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateHomogeneous p y z).property
  · intro z φ hφ hφc i
    let ψ : PParabolic.Space n → ℝ := fun z' => φ (z' - y)
    have hw : PParabolic.FunctionSpaces.HasWeakGradientOn Set.univ (z.val.fst : PParabolic.Space n → ℝ)
        (fun x i => z.val.snd x i) :=
      (PParabolic.FunctionSpaces.Resolutivity.mem_wholeSpaceHomogeneousGraphSubmodule_iff p z.val).mp z.property
    simpa only [ψ] using Wiener.Resolutivity.wholeSpaceTranslation_test_integral_change y z.val.fst
      (fun x i => z.val.snd x i) hw φ hφ hφc i
  · intro z
    rcases PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateHomogeneous_components p y z with ⟨hu,hG⟩
    rw [hu,hG]
    exact ⟨Wiener.Resolutivity.wholeSpaceTranslateLp_norm (2 : ℝ≥0∞) y z.val.fst,
      Wiener.Resolutivity.wholeSpaceTranslateLp_norm p.q y z.val.snd⟩
  · exact Wiener.Resolutivity.wholeSpaceTranslateHomogeneous_add p y
  · exact Wiener.Resolutivity.wholeSpaceTranslateHomogeneous_smul p y
  · exact Wiener.Resolutivity.wholeSpaceTranslateHomogeneous_norm p y
  · exact Wiener.Resolutivity.wholeSpaceTranslateHomogeneous_bijective p y
  · intro z
    exact ⟨Wiener.Resolutivity.wholeSpaceTranslateHomogeneous_left_inverse p y z,
      Wiener.Resolutivity.wholeSpaceTranslateHomogeneous_right_inverse p y z⟩
  · intro g lam _hlam z
    exact Wiener.Resolutivity.wholeSpaceResolventFunctional_translation p lam g y z
