/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Continuity.ParabolicSobolevZeroExtension
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Regularity
end Wiener.Resolutivity.Regularity


@[expose] public section

noncomputable section

namespace Wiener.Resolutivity.Regularity

open MeasureTheory Set
open scoped ENNReal

private theorem dr22_time_integration_proof_step
    (a b c d : ℝ) (_hab : a < b) (_hcd : c < d) (p : PParabolic.Exponent)
    (v g : PParabolic.Space 1 × ℝ → ℝ)
    (hv : AEStronglyMeasurable v
      ((volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b)).prod (volume.restrict (Ioo c d))))
    (hg : MemLp g p.q
      ((volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b)).prod (volume.restrict (Ioo c d))))
    (hslices : ∀ᵐ t ∂volume.restrict (Ioo c d),
      ∃ u : PParabolic.FunctionSpaces.W10pFunction (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b) p.q,
        (fun x => v (x,t)) =ᵐ[volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b)] u.toFun ∧
        (fun x => g (x,t)) =ᵐ[volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b)]
          (fun x => u.grad x 0) ∧
        MemLp (fun x => v (x,t)) 2 (volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b)))
    (hS : essSup (fun t => ∫⁻ x, ‖v (x,t)‖ₑ ^ (2:ℝ)
      ∂volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b)) (volume.restrict (Ioo c d)) ≠ ⊤) :
    let D : Set (PParabolic.Space 1) := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b
    let μx := volume.restrict D
    let μt := volume.restrict (Ioo c d)
    let μ := μx.prod μt
    let B : ℝ → ℝ≥0∞ := fun t => ∫⁻ x, ‖v (x,t)‖ₑ ^ (2:ℝ) ∂μx
    let E : ℝ → ℝ≥0∞ := fun t => ∫⁻ x, ‖g (x,t)‖ₑ ^ p.val ∂μx
    let F : ℝ → ℝ≥0∞ := fun t => ∫⁻ x, ‖v (x,t)‖ₑ ^ (3*p.val) ∂μx
    let S : ℝ≥0∞ := essSup B μt
    (((((AEMeasurable (fun z : PParabolic.Space 1 × ℝ => ‖v z‖ₑ ^ (2:ℝ)) μ ∧
         AEMeasurable (fun z : PParabolic.Space 1 × ℝ => ‖g z‖ₑ ^ p.val) μ ∧
         AEMeasurable (fun z : PParabolic.Space 1 × ℝ => ‖v z‖ₑ ^ (3*p.val)) μ) ∧
       (AEMeasurable B μt ∧ AEMeasurable E μt ∧ AEMeasurable F μt)) ∧
      ((∫⁻ t, B t ∂μt = ∫⁻ z, ‖v z‖ₑ ^ (2:ℝ) ∂μ) ∧
       (∫⁻ t, E t ∂μt = ∫⁻ z, ‖g z‖ₑ ^ p.val ∂μ) ∧
       (∫⁻ t, F t ∂μt = ∫⁻ z, ‖v z‖ₑ ^ (3*p.val) ∂μ))) ∧
      (∀ᵐ t ∂μt, B t ≤ S) ∧
      (∀ᵐ t ∂μt, E t < ⊤) ∧
      (∀ᵐ t ∂μt,
        (∃ u : PParabolic.FunctionSpaces.W10pFunction D p.q,
          (fun x => v (x,t)) =ᵐ[μx] u.toFun ∧
          (fun x => g (x,t)) =ᵐ[μx] (fun x => u.grad x 0) ∧
          MemLp (fun x => v (x,t)) 2 μx) ∧ B t ≤ S ∧ E t < ⊤)) ∧
    (∀ᵐ t ∂μt,
      F t ≤ ENNReal.ofReal (1 + 2*(p.val-1)/p.val)^p.val * E t * B t^p.val ∧
      ENNReal.ofReal (1 + 2*(p.val-1)/p.val)^p.val * E t * B t^p.val ≤
        ENNReal.ofReal (1 + 2*(p.val-1)/p.val)^p.val * S^p.val * E t) ∧
    ((∫⁻ z, ‖g z‖ₑ ^ p.val ∂μ) < ⊤ ∧
     ((∫⁻ t, E t ∂μt) < ⊤ ∧
      (ENNReal.ofReal (1 + 2*(p.val-1)/p.val)^p.val * S^p.val *
          (∫⁻ t, E t ∂μt) < ⊤ ∧
       (ENNReal.ofReal (1 + 2*(p.val-1)/p.val)^p.val * S^p.val *
          (∫⁻ z, ‖g z‖ₑ ^ p.val ∂μ) < ⊤ ∧
        ((∫⁻ z, ‖v z‖ₑ ^ (3*p.val) ∂μ) ≤
          ENNReal.ofReal (1 + 2*(p.val-1)/p.val)^p.val * S^p.val *
            (∫⁻ z, ‖g z‖ₑ ^ p.val ∂μ) ∧
         (∫⁻ z, ‖v z‖ₑ ^ (3*p.val) ∂μ) < ⊤)))))) := by
  classical
  dsimp only
  let D : Set (PParabolic.Space 1) := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b
  let μx := volume.restrict D
  let μt := volume.restrict (Ioo c d)
  let μ := μx.prod μt
  let B : ℝ → ℝ≥0∞ := fun t => ∫⁻ x, ‖v (x,t)‖ₑ ^ (2:ℝ) ∂μx
  let E : ℝ → ℝ≥0∞ := fun t => ∫⁻ x, ‖g (x,t)‖ₑ ^ p.val ∂μx
  let F : ℝ → ℝ≥0∞ := fun t => ∫⁻ x, ‖v (x,t)‖ₑ ^ (3*p.val) ∂μx
  let S : ℝ≥0∞ := essSup B μt
  have hV2 : AEMeasurable (fun z : PParabolic.Space 1 × ℝ => ‖v z‖ₑ ^ (2:ℝ)) μ :=
    hv.enorm.pow_const _
  have hV3 : AEMeasurable (fun z : PParabolic.Space 1 × ℝ => ‖v z‖ₑ ^ (3*p.val)) μ :=
    hv.enorm.pow_const _
  have hGmeas : AEMeasurable (fun z : PParabolic.Space 1 × ℝ => ‖g z‖ₑ ^ p.val) μ :=
    hg.aestronglyMeasurable.enorm.pow_const _
  have hpq0 : p.q ≠ 0 := by
    apply ne_of_gt
    simp only [PParabolic.Exponent.q, ENNReal.ofReal_pos]
    exact p.pos
  have hpqTop : p.q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hGpow : (∫⁻ z, ‖g z‖ₑ ^ p.val ∂μ) < ⊤ := by
    by_contra hnot
    have hEq : (∫⁻ z, ‖g z‖ₑ ^ p.val ∂μ) = ⊤ := top_unique (le_of_not_gt hnot)
    have hnorm := hg.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hpq0 hpqTop] at hnorm
    simp only [PParabolic.Exponent.q_toReal] at hnorm
    rw [hEq] at hnorm
    have htop : (⊤ : ℝ≥0∞) ^ (1 / p.val) = ⊤ :=
      ENNReal.top_rpow_of_pos (one_div_pos.mpr p.pos)
    rw [htop] at hnorm
    exact (lt_irrefl (⊤ : ℝ≥0∞)) hnorm
  have hBmeas : AEMeasurable B μt := by
    dsimp [B, μx, μt]
    exact hV2.lintegral_prod_left'
  have hEmeas : AEMeasurable E μt := by
    dsimp [E, μx, μt]
    exact hGmeas.lintegral_prod_left'
  have hFmeas : AEMeasurable F μt := by
    dsimp [F, μx, μt]
    exact hV3.lintegral_prod_left'
  have hBprod : (∫⁻ t, B t ∂μt) = ∫⁻ z, ‖v z‖ₑ ^ (2:ℝ) ∂μ := by
    simpa only [B] using (lintegral_prod_symm _ hV2).symm
  have hEprod : (∫⁻ t, E t ∂μt) = ∫⁻ z, ‖g z‖ₑ ^ p.val ∂μ := by
    simpa only [E] using (lintegral_prod_symm _ hGmeas).symm
  have hFprod : (∫⁻ t, F t ∂μt) = ∫⁻ z, ‖v z‖ₑ ^ (3*p.val) ∂μ := by
    simpa only [F] using (lintegral_prod_symm _ hV3).symm
  have hGtime : (∫⁻ t, E t ∂μt) < ⊤ := by
    rw [hEprod]
    exact hGpow
  have hGtimemk : (∫⁻ t, AEMeasurable.mk E hEmeas t ∂μt) < ⊤ := by
    calc
      _ = ∫⁻ t, E t ∂μt := (lintegral_congr_ae hEmeas.ae_eq_mk).symm
      _ < ⊤ := hGtime
  have hEfinite : ∀ᵐ t ∂μt, E t < ⊤ := by
    have hEmk : Measurable (AEMeasurable.mk E hEmeas) := hEmeas.measurable_mk
    filter_upwards [ae_lt_top hEmk (ne_of_lt hGtimemk),
      hEmeas.ae_eq_mk] with t ht heq
    rw [heq]
    exact ht
  have hSbound : ∀ᵐ t ∂μt, B t ≤ S := ENNReal.ae_le_essSup B
  have hGood : ∀ᵐ t ∂μt,
      (∃ u : PParabolic.FunctionSpaces.W10pFunction D p.q,
        (fun x => v (x,t)) =ᵐ[μx] u.toFun ∧
        (fun x => g (x,t)) =ᵐ[μx] (fun x => u.grad x 0) ∧
        MemLp (fun x => v (x,t)) 2 μx) ∧ B t ≤ S ∧ E t < ⊤ := by
    filter_upwards [hslices, hSbound, hEfinite] with t hslice hB hE
    exact ⟨hslice, hB, hE⟩
  have hdEq : 1 + 2 / p.conjugate = 1 + 2*(p.val-1)/p.val := by
    dsimp [PParabolic.Exponent.conjugate]
    field_simp [ne_of_gt p.pos, ne_of_gt (sub_pos.mpr p.one_lt)]
  have hcoef : ENNReal.ofReal (1 + 2 / p.conjugate)^p.val =
      ENNReal.ofReal (1 + 2*(p.val-1)/p.val)^p.val := by rw [hdEq]
  have hsliceChain : ∀ᵐ t ∂μt,
      F t ≤ ENNReal.ofReal (1 + 2*(p.val-1)/p.val)^p.val * E t * B t^p.val ∧
      ENNReal.ofReal (1 + 2*(p.val-1)/p.val)^p.val * E t * B t^p.val ≤
        ENNReal.ofReal (1 + 2*(p.val-1)/p.val)^p.val * S^p.val * E t := by
    filter_upwards [hslices, hSbound] with t hslice hB
    obtain ⟨u, huv, hug, hL2⟩ := hslice
    have huL2 : MemLp u.toFun 2 μx := by
      refine ⟨hL2.1.congr huv, ?_⟩
      have hL2norm := hL2.2
      rw [eLpNorm_congr_ae huv] at hL2norm
      exact hL2norm
    have hBv : B t = ∫⁻ x, ‖u.toFun x‖ₑ ^ (2:ℝ) ∂μx := by
      apply lintegral_congr_ae
      filter_upwards [huv] with x hx
      rw [hx]
    have hEg : E t = ∫⁻ x, ‖u.grad x 0‖ₑ ^ p.val ∂μx := by
      apply lintegral_congr_ae
      filter_upwards [hug] with x hx
      rw [hx]
    have hFv : F t = ∫⁻ x, ‖u.toFun x‖ₑ ^ (3*p.val) ∂μx := by
      apply lintegral_congr_ae
      filter_upwards [huv] with x hx
      rw [hx]
    have hDR21 := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21_one_dimensional_slice_estimate a b p u huL2
    have hfirst : F t ≤ ENNReal.ofReal (1 + 2*(p.val-1)/p.val)^p.val * E t * B t^p.val := by
      rw [hFv, hEg, hBv]
      simpa only [hcoef] using hDR21.1
    have hpow : B t^p.val ≤ S^p.val := ENNReal.rpow_le_rpow hB p.pos.le
    have hsecond : ENNReal.ofReal (1 + 2*(p.val-1)/p.val)^p.val * E t * B t^p.val ≤
        ENNReal.ofReal (1 + 2*(p.val-1)/p.val)^p.val * S^p.val * E t := by
      calc
        _ ≤ ENNReal.ofReal (1 + 2*(p.val-1)/p.val)^p.val * E t * S^p.val := by
          gcongr
        _ = _ := by ac_rfl
    exact ⟨hfirst, hsecond⟩
  have hcoeffFin : ENNReal.ofReal (1 + 2*(p.val-1)/p.val)^p.val ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg p.pos.le ENNReal.ofReal_ne_top
  have hSpowFin : S^p.val ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg p.pos.le hS
  have hfinal :
      (∫⁻ z, ‖v z‖ₑ ^ (3*p.val) ∂μ) ≤
        ENNReal.ofReal (1 + 2*(p.val-1)/p.val)^p.val * S^p.val *
          (∫⁻ z, ‖g z‖ₑ ^ p.val ∂μ) := by
    have hmonoFirst := lintegral_mono_ae (hsliceChain.mono fun t ht => ht.1)
    have hmonoSecond := lintegral_mono_ae (hsliceChain.mono fun t ht => ht.2)
    calc
      _ = ∫⁻ t, F t ∂μt := hFprod.symm
      _ ≤ ∫⁻ t, ENNReal.ofReal (1 + 2*(p.val-1)/p.val)^p.val * E t * B t^p.val ∂μt := hmonoFirst
      _ ≤ ∫⁻ t, ENNReal.ofReal (1 + 2*(p.val-1)/p.val)^p.val * S^p.val * E t ∂μt := hmonoSecond
      _ = ENNReal.ofReal (1 + 2*(p.val-1)/p.val)^p.val * S^p.val *
            (∫⁻ t, E t ∂μt) := by
          rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top hcoeffFin hSpowFin)]
      _ = _ := by rw [hEprod]
  have hfinalFin :
      (∫⁻ z, ‖v z‖ₑ ^ (3*p.val) ∂μ) < ⊤ := by
    apply lt_of_le_of_lt hfinal
    apply lt_top_iff_ne_top.mpr
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top hcoeffFin hSpowFin) (ne_of_lt hGpow)
  have hRhsTimeFinite :
      ENNReal.ofReal (1 + 2*(p.val-1)/p.val)^p.val * S^p.val *
        (∫⁻ t, E t ∂μt) < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top hcoeffFin hSpowFin) (ne_of_lt hGtime)
  have hRhsProductFinite :
      ENNReal.ofReal (1 + 2*(p.val-1)/p.val)^p.val * S^p.val *
        (∫⁻ z, ‖g z‖ₑ ^ p.val ∂μ) < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top hcoeffFin hSpowFin) (ne_of_lt hGpow)
  exact ⟨
    ⟨
      ⟨
        ⟨⟨hV2, hGmeas, hV3⟩, ⟨hBmeas, hEmeas, hFmeas⟩⟩,
        ⟨hBprod, hEprod, hFprod⟩⟩,
      hSbound, hEfinite, hGood⟩,
    hsliceChain,
    ⟨hGpow, ⟨hGtime, ⟨hRhsTimeFinite, ⟨hRhsProductFinite, ⟨hfinal, hfinalFin⟩⟩⟩⟩⟩⟩


private theorem dr22_time_slice_tonelli_claim
    (a b c d : ℝ) (_hab : a < b) (_hcd : c < d) (p : PParabolic.Exponent)
    (v g : PParabolic.Space 1 × ℝ → ℝ)
    (hv : AEStronglyMeasurable v
      ((volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b)).prod (volume.restrict (Ioo c d))))
    (hg : MemLp g p.q
      ((volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b)).prod (volume.restrict (Ioo c d))))
    (hslices : ∀ᵐ t ∂volume.restrict (Ioo c d),
      ∃ u : PParabolic.FunctionSpaces.W10pFunction (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b) p.q,
        (fun x => v (x,t)) =ᵐ[volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b)] u.toFun ∧
        (fun x => g (x,t)) =ᵐ[volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b)]
          (fun x => u.grad x 0) ∧
        MemLp (fun x => v (x,t)) 2 (volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b)))
    (hS : essSup (fun t => ∫⁻ x, ‖v (x,t)‖ₑ ^ (2:ℝ)
      ∂volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b)) (volume.restrict (Ioo c d)) ≠ ⊤) :
    let D : Set (PParabolic.Space 1) := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b
    let μx := volume.restrict D
    let μt := volume.restrict (Ioo c d)
    let μ := μx.prod μt
    let B : ℝ → ℝ≥0∞ := fun t => ∫⁻ x, ‖v (x,t)‖ₑ ^ (2:ℝ) ∂μx
    let E : ℝ → ℝ≥0∞ := fun t => ∫⁻ x, ‖g (x,t)‖ₑ ^ p.val ∂μx
    let F : ℝ → ℝ≥0∞ := fun t => ∫⁻ x, ‖v (x,t)‖ₑ ^ (3*p.val) ∂μx
    let S : ℝ≥0∞ := essSup B μt
    (((((AEMeasurable (fun z : PParabolic.Space 1 × ℝ => ‖v z‖ₑ ^ (2:ℝ)) μ ∧
         AEMeasurable (fun z : PParabolic.Space 1 × ℝ => ‖g z‖ₑ ^ p.val) μ ∧
         AEMeasurable (fun z : PParabolic.Space 1 × ℝ => ‖v z‖ₑ ^ (3*p.val)) μ) ∧
       (AEMeasurable B μt ∧ AEMeasurable E μt ∧ AEMeasurable F μt)) ∧
      ((∫⁻ t, B t ∂μt = ∫⁻ z, ‖v z‖ₑ ^ (2:ℝ) ∂μ) ∧
       (∫⁻ t, E t ∂μt = ∫⁻ z, ‖g z‖ₑ ^ p.val ∂μ) ∧
       (∫⁻ t, F t ∂μt = ∫⁻ z, ‖v z‖ₑ ^ (3*p.val) ∂μ))) ∧
      (∀ᵐ t ∂μt, B t ≤ S) ∧
      (∀ᵐ t ∂μt, E t < ⊤) ∧
      (∀ᵐ t ∂μt,
        (∃ u : PParabolic.FunctionSpaces.W10pFunction D p.q,
          (fun x => v (x,t)) =ᵐ[μx] u.toFun ∧
          (fun x => g (x,t)) =ᵐ[μx] (fun x => u.grad x 0) ∧
          MemLp (fun x => v (x,t)) 2 μx) ∧ B t ≤ S ∧ E t < ⊤))) := by
  exact (dr22_time_integration_proof_step a b c d _hab _hcd p v g hv hg hslices hS).1

theorem _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.dr22_time_slice_integrated_claim
    (a b c d : ℝ) (_hab : a < b) (_hcd : c < d) (p : PParabolic.Exponent)
    (v g : PParabolic.Space 1 × ℝ → ℝ)
    (hv : AEStronglyMeasurable v
      ((volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b)).prod (volume.restrict (Ioo c d))))
    (hg : MemLp g p.q
      ((volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b)).prod (volume.restrict (Ioo c d))))
    (hslices : ∀ᵐ t ∂volume.restrict (Ioo c d),
      ∃ u : PParabolic.FunctionSpaces.W10pFunction (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b) p.q,
        (fun x => v (x,t)) =ᵐ[volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b)] u.toFun ∧
        (fun x => g (x,t)) =ᵐ[volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b)]
          (fun x => u.grad x 0) ∧
        MemLp (fun x => v (x,t)) 2 (volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b)))
    (hS : essSup (fun t => ∫⁻ x, ‖v (x,t)‖ₑ ^ (2:ℝ)
      ∂volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b)) (volume.restrict (Ioo c d)) ≠ ⊤) :
    let D : Set (PParabolic.Space 1) := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b
    let μx := volume.restrict D
    let μt := volume.restrict (Ioo c d)
    let μ := μx.prod μt
    let B : ℝ → ℝ≥0∞ := fun t => ∫⁻ x, ‖v (x,t)‖ₑ ^ (2:ℝ) ∂μx
    let E : ℝ → ℝ≥0∞ := fun t => ∫⁻ x, ‖g (x,t)‖ₑ ^ p.val ∂μx
    let F : ℝ → ℝ≥0∞ := fun t => ∫⁻ x, ‖v (x,t)‖ₑ ^ (3*p.val) ∂μx
    let S : ℝ≥0∞ := essSup B μt
    (∀ᵐ t ∂μt,
      F t ≤ ENNReal.ofReal (1 + 2*(p.val-1)/p.val)^p.val * E t * B t^p.val ∧
      ENNReal.ofReal (1 + 2*(p.val-1)/p.val)^p.val * E t * B t^p.val ≤
        ENNReal.ofReal (1 + 2*(p.val-1)/p.val)^p.val * S^p.val * E t) ∧
    ((∫⁻ z, ‖v z‖ₑ ^ (3*p.val) ∂μ) ≤
      ENNReal.ofReal (1 + 2*(p.val-1)/p.val)^p.val * S^p.val *
        (∫⁻ z, ‖g z‖ₑ ^ p.val ∂μ) ∧
     (∫⁻ z, ‖v z‖ₑ ^ (3*p.val) ∂μ) < ⊤) := by
  let h := Wiener.Resolutivity.Regularity.dr22_time_integration_proof_step a b c d _hab _hcd p v g hv hg hslices hS
  exact ⟨h.2.1, h.2.2.2.2.2.2⟩

private theorem dr22_time_integration_parent
    (a b c d : ℝ) (_hab : a < b) (_hcd : c < d) (p : PParabolic.Exponent)
    (v g : PParabolic.Space 1 × ℝ → ℝ)
    (hv : AEStronglyMeasurable v
      ((volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b)).prod (volume.restrict (Ioo c d))))
    (hg : MemLp g p.q
      ((volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b)).prod (volume.restrict (Ioo c d))))
    (hslices : ∀ᵐ t ∂volume.restrict (Ioo c d),
      ∃ u : PParabolic.FunctionSpaces.W10pFunction (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b) p.q,
        (fun x => v (x,t)) =ᵐ[volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b)] u.toFun ∧
        (fun x => g (x,t)) =ᵐ[volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b)]
          (fun x => u.grad x 0) ∧
        MemLp (fun x => v (x,t)) 2 (volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b)))
    (hS : essSup (fun t => ∫⁻ x, ‖v (x,t)‖ₑ ^ (2:ℝ)
      ∂volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b)) (volume.restrict (Ioo c d)) ≠ ⊤) :
    let D : Set (PParabolic.Space 1) := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr21IntervalDomain a b
    let μ := (volume.restrict D).prod (volume.restrict (Ioo c d))
    let S : ℝ≥0∞ := essSup
      (fun t => ∫⁻ x, ‖v (x,t)‖ₑ ^ (2:ℝ) ∂volume.restrict D)
      (volume.restrict (Ioo c d))
    (∫⁻ z, ‖v z‖ₑ ^ (3*p.val) ∂μ) ≤
      ENNReal.ofReal (1 + 2*(p.val-1)/p.val)^p.val * S^p.val *
        (∫⁻ z, ‖g z‖ₑ ^ p.val ∂μ) ∧
    (∫⁻ z, ‖v z‖ₑ ^ (3*p.val) ∂μ) < ⊤ := by
  let h := dr22_time_integration_proof_step a b c d _hab _hcd p v g hv hg hslices hS
  exact h.2.2.2.2.2.2

end Wiener.Resolutivity.Regularity
