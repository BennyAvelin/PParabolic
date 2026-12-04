/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.MeasureTheory.Function.L2Space
public import PParabolic.FunctionSpaces.Sobolev.Replacement.FullGradient
public import PParabolic.FunctionSpaces.Sobolev.SobolevZero
import PParabolic.FunctionSpaces.Sobolev.ZeroTraceDensity

public import PParabolic.Analysis.ConjugateExponent
public import PParabolic.FunctionSpaces.Sobolev.Energy.Space

/-! Value and dual maps for zero-trace Sobolev spaces. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal Topology

namespace PParabolic.SobolevZero

private def spatialMeasure {n : ℕ} (D : Set (PParabolic.Space n)) :=
  PParabolic.FunctionSpaces.spatialMeasure D

/-- (manuscript, `bridge:localized-chain-rule`).
The finite-measure exponent inclusion used to view an Lᵖ value class in L². Its
geometry-dependent operator bound establishes membership only. -/
noncomputable def lpToValueLp {n : ℕ} (p : PParabolic.Exponent)
    (hp2 : 2 < p.val) {D : Set (PParabolic.Space n)} (hDb : Bornology.IsBounded D) :
    Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D) →L[ℝ]
      PParabolic.FunctionSpaces.ValueLp D := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure D
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let hpq : (2 : ℝ≥0∞) ≤ p.q := PParabolic.Exponent.two_le_q_of_two_lt p hp2
  let inclusion : Lp ℝ p.q μ →ₗ[ℝ] PParabolic.FunctionSpaces.ValueLp D :=
    { toFun := fun f => (Lp.memLp f).mono_exponent hpq |>.toLp f
      map_add' := by
        intro f g
        apply Lp.ext
        have hf := ((Lp.memLp f).mono_exponent hpq).coeFn_toLp
        have hg := ((Lp.memLp g).mono_exponent hpq).coeFn_toLp
        have hfg := ((Lp.memLp (f + g)).mono_exponent hpq).coeFn_toLp
        have hsource := Lp.coeFn_add f g
        have htarget := Lp.coeFn_add
          (((Lp.memLp f).mono_exponent hpq).toLp f)
          (((Lp.memLp g).mono_exponent hpq).toLp g)
        filter_upwards [hf, hg, hfg, hsource, htarget] with x hf hg hfg hsource htarget
        calc
          _ = (f + g) x := hfg
          _ = (f x + g x) := by rw [hsource]; rfl
          _ = (((Lp.memLp f).mono_exponent hpq).toLp f x +
                ((Lp.memLp g).mono_exponent hpq).toLp g x) := by rw [← hf, ← hg]
          _ = (((Lp.memLp f).mono_exponent hpq).toLp f +
                ((Lp.memLp g).mono_exponent hpq).toLp g) x := htarget.symm
      map_smul' := by
        intro c f
        apply Lp.ext
        filter_upwards [
          ((Lp.memLp (c • f)).mono_exponent hpq).coeFn_toLp,
          ((Lp.memLp f).mono_exponent hpq).coeFn_toLp,
          Lp.coeFn_smul c (((Lp.memLp f).mono_exponent hpq).toLp f),
          Lp.coeFn_smul c f] with x hsmul hf hmul hsource
        calc
          _ = (c • f) x := hsmul
          _ = c * f x := by simpa using hsource
          _ = c * (((Lp.memLp f).mono_exponent hpq).toLp f x) := by rw [← hf]
          _ = (c • ((Lp.memLp f).mono_exponent hpq).toLp f) x := by simpa using hmul.symm }
  let factor : ℝ := (μ Set.univ ^ (1 / (2 : ℝ) - 1 / p.val)).toReal
  refine inclusion.mkContinuous factor ?_
  intro f
  have hpow : 0 ≤ 1 / (2 : ℝ) - 1 / p.val := PParabolic.Exponent.sub_inv_nonneg_of_two_lt p hp2
  have hpow_top : μ Set.univ ^ (1 / (2 : ℝ) - 1 / p.val) < ∞ :=
    ENNReal.rpow_lt_top_of_nonneg hpow (IsFiniteMeasure.measure_univ_lt_top.ne)
  have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq (Lp.aestronglyMeasurable f)
  have hle' : eLpNorm (f : PParabolic.Space n → ℝ) 2 μ ≤
      eLpNorm (f : PParabolic.Space n → ℝ) p.q μ *
        μ Set.univ ^ (1 / (2 : ℝ) - 1 / p.val) := by
    simpa [PParabolic.Exponent.q_toReal] using hle
  have hmap : (inclusion f : PParabolic.Space n → ℝ) =ᵐ[μ] f :=
    ((Lp.memLp f).mono_exponent hpq).coeFn_toLp
  have hupper : eLpNorm f p.q μ * μ Set.univ ^ (1 / (2 : ℝ) - 1 / p.val) < ∞ := by
    exact ENNReal.mul_lt_top (Lp.eLpNorm_lt_top f) hpow_top
  change ‖inclusion f‖ ≤ factor * ‖f‖
  rw [Lp.norm_def, Lp.norm_def]
  change (eLpNorm (inclusion f : PParabolic.Space n → ℝ) 2 μ).toReal ≤
    factor * (eLpNorm (f : PParabolic.Space n → ℝ) p.q μ).toReal
  rw [eLpNorm_congr_ae hmap]
  calc
    (eLpNorm (f : PParabolic.Space n → ℝ) 2 μ).toReal ≤
        (eLpNorm (f : PParabolic.Space n → ℝ) p.q μ *
          μ Set.univ ^ (1 / (2 : ℝ) - 1 / p.val)).toReal :=
      ENNReal.toReal_mono hupper.ne hle'
    _ = (eLpNorm (f : PParabolic.Space n → ℝ) p.q μ).toReal * factor := by
      rw [ENNReal.toReal_mul]
    _ = factor * (eLpNorm (f : PParabolic.Space n → ℝ) p.q μ).toReal := by ring

/-- (manuscript, `bridge:localized-chain-rule`).
The continuous inclusion of a zero-trace Sobolev value into the L² value carrier. -/
noncomputable def toValueLp {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hDb : Bornology.IsBounded D)
    (hp2 : 2 < p.val) :
    PParabolic.SobolevZero p ho →L[ℝ] PParabolic.FunctionSpaces.ValueLp D :=
  (PParabolic.SobolevZero.lpToValueLp p hp2 hDb).comp
    ((WithLp.fstL p.q ℝ (Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D))
      (PParabolic.FunctionSpaces.GradientLp p D)).comp
      (Submodule.subtypeL (PParabolic.FunctionSpaces.zeroTraceGraph p ho)))

/-- (manuscript, `bridge:localized-chain-rule`).
The value inclusion represents each zero-trace Sobolev element by its literal value class. -/
theorem coe_toValueLp_ae_eq {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hDb : Bornology.IsBounded D)
    (hp2 : 2 < p.val) (φ : PParabolic.SobolevZero p ho) :
    (PParabolic.SobolevZero.toValueLp p ho hDb hp2 φ : PParabolic.Space n → ℝ) =ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure D] (φ.val.fst : PParabolic.Space n → ℝ) := by
  have hμ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  have hmem : MemLp (φ.val.fst) 2 (PParabolic.FunctionSpaces.spatialMeasure D) :=
    @MemLp.mono_exponent (PParabolic.Space n) ℝ _ _ (φ.val.fst)
      inferInstance inferInstance 2 p.q hμ (Lp.memLp (φ.val.fst))
      (PParabolic.Exponent.two_le_q_of_two_lt p hp2)
  simp only [PParabolic.SobolevZero.toValueLp, ContinuousLinearMap.comp_apply,
    WithLp.fstL_apply, Submodule.subtypeL_apply]
  have hvalue : (PParabolic.SobolevZero.lpToValueLp p hp2 hDb (φ.val.fst) : PParabolic.Space n → ℝ) =ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure D] (φ.val.fst : PParabolic.Space n → ℝ) := by
    change (hmem.toLp (φ.val.fst) : PParabolic.Space n → ℝ) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D] (φ.val.fst : PParabolic.Space n → ℝ)
    exact hmem.coeFn_toLp
  exact hvalue

/-- (manuscript, `bridge:localized-chain-rule`).
The literal gradient projection from the zero-trace class, inherited from the full Sobolev gradient. -/
noncomputable def gradientContinuousLinearMap {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) :
    PParabolic.SobolevZero p ho →L[ℝ] PParabolic.FunctionSpaces.GradientLp p D :=
  (PParabolic.Sobolev.gradientContinuousLinearMap (p := p) (ho := ho)).comp
    (PParabolic.FunctionSpaces.ZeroTraceClass.toSobolev p ho).toContinuousLinearMap

/-- (manuscript, `bridge:localized-chain-rule`).
The gradient projection is literal on the second Sobolev coordinate. -/
theorem gradientContinuousLinearMap_apply {n : ℕ}
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (ho : IsOpen D)
    (φ : PParabolic.SobolevZero p ho) :
    PParabolic.SobolevZero.gradientContinuousLinearMap p ho φ = φ.val.snd := rfl

/-- (manuscript, `bridge:localized-chain-rule`).
The literal gradient projection has operator norm at most one in the inherited Sobolev norm. -/
theorem norm_gradientContinuousLinearMap_le {n : ℕ}
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (ho : IsOpen D) :
    ‖PParabolic.SobolevZero.gradientContinuousLinearMap (D := D) p ho‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound
    (f := PParabolic.SobolevZero.gradientContinuousLinearMap (D := D) p ho) (M := 1) (by norm_num) ?_
  intro φ
  change ‖φ.val.snd‖ ≤ 1 * ‖φ.val‖
  rw [one_mul]
  exact WithLp.norm_snd_le (α := Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D)) φ.val

/-- (manuscript, `bridge:localized-chain-rule`).
The L² pairing with the value inclusion, bundled as a continuous map into the strong dual. -/
noncomputable def valueLpToDual {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hDb : Bornology.IsBounded D)
    (hp2 : 2 < p.val) :
    PParabolic.FunctionSpaces.ValueLp D →L[ℝ]
      StrongDual ℝ (PParabolic.SobolevZero p ho) :=
    (by
      let i := PParabolic.SobolevZero.toValueLp p ho hDb hp2
      let bilinear : PParabolic.FunctionSpaces.ValueLp D →ₗ[ℝ]
          PParabolic.SobolevZero p ho →ₗ[ℝ] ℝ :=
        LinearMap.mk₂ ℝ (fun h φ => inner ℝ h (i φ))
          (by intro h₁ h₂ φ; simp [inner_add_left])
          (by intro c h φ; simp [inner_smul_left])
          (by intro h φ₁ φ₂; simp [map_add, inner_add_right])
          (by intro c h φ; simp [map_smul, inner_smul_right])
      exact bilinear.mkContinuous₂ ‖i‖ (fun h φ => by
        calc
          ‖inner ℝ h (i φ)‖ ≤ ‖h‖ * ‖i φ‖ := norm_inner_le_norm _ _
          _ ≤ ‖h‖ * (‖i‖ * ‖φ‖) := mul_le_mul_of_nonneg_left (i.le_opNorm φ) (norm_nonneg h)
          _ = ‖i‖ * ‖h‖ * ‖φ‖ := by ring))

/-- (manuscript, `bridge:localized-chain-rule`).
The dual map evaluates by the L² inner product with the value class. -/
theorem valueLpToDual_apply_inner {n : ℕ}
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (ho : IsOpen D)
    (hDb : Bornology.IsBounded D) (hp2 : 2 < p.val)
    (h : PParabolic.FunctionSpaces.ValueLp D) (φ : PParabolic.SobolevZero p ho) :
    PParabolic.SobolevZero.valueLpToDual p ho hDb hp2 h φ =
      inner ℝ h (PParabolic.SobolevZero.toValueLp p ho hDb hp2 φ) := by
  simp [PParabolic.SobolevZero.valueLpToDual]

/-- (manuscript, `bridge:localized-chain-rule`).
The dual map is the literal integral pairing against the Sobolev value. -/
theorem valueLpToDual_apply_integral {n : ℕ}
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (ho : IsOpen D)
    (hDb : Bornology.IsBounded D) (hp2 : 2 < p.val)
    (h : PParabolic.FunctionSpaces.ValueLp D) (φ : PParabolic.SobolevZero p ho) :
    PParabolic.SobolevZero.valueLpToDual p ho hDb hp2 h φ =
      ∫ x, h x * φ.val.fst x ∂PParabolic.FunctionSpaces.spatialMeasure D := by
  rw [PParabolic.SobolevZero.valueLpToDual_apply_inner, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [PParabolic.SobolevZero.coe_toValueLp_ae_eq p ho hDb hp2 φ] with x hx
  simp [hx, mul_comm]

end PParabolic.SobolevZero
