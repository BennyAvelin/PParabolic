/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletZeroExtension
public import PParabolic.FunctionSpaces.Sobolev.ZeroExtensionTranslationL1
namespace Wiener
end Wiener
namespace Wiener.DirichletSpace
end Wiener.DirichletSpace


/-! Uniform spatial translation of the canonical ambient L1 zero extension.
The source norm is the Euclidean gradient Lp norm. No L2 threshold or pointwise
value bound is needed. These estimates alone assert no compact embedding. -/

public section

open MeasureTheory
open scoped ENNReal

namespace Wiener.DirichletSpace

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D}

/-- A single domain/exponent constant controls translation of every canonical
ambient zero extension by the physical gradient norm, for every p > 1. -/
private theorem exists_zeroExtensionL1_translation_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb, ∀ h : PParabolic.Space n,
      PParabolic.spatialLength h ≤ 1 →
        eLpNorm (fun x => v.toZeroExtensionL1 (x + h) - v.toZeroExtensionL1 x)
          1 volume ≤ ENNReal.ofReal (C * PParabolic.spatialLength h * ‖v‖) := by
  obtain ⟨C, hC, hraw⟩ := PParabolic.FunctionSpaces.Internal.w10p_zero_extension_l1_translation_bound_uniform p ho hb
  refine ⟨C * (n : ℝ), mul_nonneg hC (Nat.cast_nonneg n), ?_⟩
  intro v h hh
  obtain ⟨w, hv, hg⟩ := v.exists_witness_zeroExtension
  have hvshift :=
    (measurePreserving_add_right (volume : Measure (PParabolic.Space n)) h).quasiMeasurePreserving.ae_eq hv
  have hincrement :
      (fun x => v.toZeroExtensionL1 (x + h) - v.toZeroExtensionL1 x) =ᵐ[volume]
        (fun x => D.indicator w.toW1pFunction.toFun (x + h) -
          D.indicator w.toW1pFunction.toFun x) := by
    filter_upwards [hvshift, hv] with x hshift hx
    exact congrArg₂ (fun a b : ℝ => a - b) hshift hx
  have hcoord (i : Fin n) :
      eLpNorm (fun x => w.toW1pFunction.grad x i) p.q (PParabolic.FunctionSpaces.spatialMeasure D) ≤
        eLpNorm (v.gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D) := by
    apply eLpNorm_mono_ae (w.toW1pFunction.gradMemLp i).aestronglyMeasurable
    filter_upwards [hg] with x hx
    rw [hx]
    exact PiLp.norm_apply_le (PParabolic.HilbertVec.ofVec (w.toW1pFunction.grad x)) i
  have hsum :
      (∑ i : Fin n, eLpNorm (fun x => w.toW1pFunction.grad x i) p.q
        (PParabolic.FunctionSpaces.spatialMeasure D)) ≤ ENNReal.ofReal ((n : ℝ) * ‖v‖) := by
    calc
      _ ≤ ∑ _i : Fin n, eLpNorm (v.gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) p.q
          (PParabolic.FunctionSpaces.spatialMeasure D) := Finset.sum_le_sum (fun i _hi => hcoord i)
      _ = (n : ℝ≥0∞) * eLpNorm (v.gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) p.q
          (PParabolic.FunctionSpaces.spatialMeasure D) := by simp only [Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
      _ = ENNReal.ofReal ((n : ℝ) * ‖v‖) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast,
          PParabolic.FunctionSpaces.DirichletSpace.norm_eq_gradient, ofReal_norm, Lp.enorm_def]
  have hlength : 0 ≤ PParabolic.spatialLength h := by
    rw [PParabolic.Analysis.spatialLength_eq_norm]
    exact norm_nonneg _
  calc
    _ = eLpNorm (fun x => D.indicator w.toW1pFunction.toFun (x + h) -
        D.indicator w.toW1pFunction.toFun x) 1 volume := eLpNorm_congr_ae hincrement
    _ ≤ ENNReal.ofReal C * (ENNReal.ofReal (PParabolic.spatialLength h) *
        ∑ i : Fin n, eLpNorm (fun x => w.toW1pFunction.grad x i) p.q
          (PParabolic.FunctionSpaces.spatialMeasure D)) := hraw w h hh
    _ ≤ ENNReal.ofReal C * (ENNReal.ofReal (PParabolic.spatialLength h) *
        ENNReal.ofReal ((n : ℝ) * ‖v‖)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hsum bot_le) bot_le
    _ = ENNReal.ofReal ((C * (n : ℝ)) * PParabolic.spatialLength h * ‖v‖) := by
      rw [← ENNReal.ofReal_mul hlength, ← ENNReal.ofReal_mul hC]
      congr 1
      ring

universe u

/-- Constants are produced before the index type, the entire norm bounded
family and its radius. The same canonical L1 classes have a common ambient
norm bound, a common spatial translation modulus, and vanish AE off D. -/
theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.exists_uniform_zeroExtensionL1_bounds :
    ∃ C₀ Cₜ : ℝ, 0 ≤ C₀ ∧ 0 ≤ Cₜ ∧
      ∀ {ι : Type u} (v : ι → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (R : ℝ),
        (∀ j, ‖v j‖ ≤ R) →
          (∀ j, ‖(v j).toZeroExtensionL1‖ ≤ C₀ * R) ∧
          (∀ j (h : PParabolic.Space n), PParabolic.spatialLength h ≤ 1 →
            eLpNorm (fun x => (v j).toZeroExtensionL1 (x + h) -
              (v j).toZeroExtensionL1 x) 1 volume ≤
                ENNReal.ofReal (Cₜ * PParabolic.spatialLength h * R)) ∧
          (∀ j, ∀ᵐ x ∂volume, x ∉ D → (v j).toZeroExtensionL1 x = 0) := by
  obtain ⟨C₀, hC₀, hnorm⟩ := PParabolic.FunctionSpaces.DirichletSpace.exists_norm_zeroExtensionL1_le
    (hn := hn) (p := p) (ho := ho) (hb := hb)
  obtain ⟨Cₜ, hCₜ, htranslation⟩ := Wiener.DirichletSpace.exists_zeroExtensionL1_translation_bound
    (hn := hn) (p := p) (ho := ho) (hb := hb)
  refine ⟨C₀, Cₜ, hC₀, hCₜ, ?_⟩
  intro ι v R hR
  refine ⟨fun j => (hnorm (v j)).trans (mul_le_mul_of_nonneg_left (hR j) hC₀),
    ?_, fun j => (v j).toZeroExtensionL1_zero_off_domain⟩
  intro j h hh
  have hlength : 0 ≤ PParabolic.spatialLength h := by
    rw [PParabolic.Analysis.spatialLength_eq_norm]
    exact norm_nonneg _
  exact (htranslation (v j) h hh).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hR j)
      (mul_nonneg hCₜ hlength)))

end Wiener.DirichletSpace
