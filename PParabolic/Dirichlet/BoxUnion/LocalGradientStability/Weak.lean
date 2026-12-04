/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.GelfandTriple.Source.LionsMagenesEnergyPath
public import PParabolic.FunctionSpaces.ParabolicSobolev.Graph
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
public import PParabolic.Equation.Operator.FluxLpContinuity
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import PParabolic.FunctionSpaces.Sobolev.SupportedSmoothClasses
import PParabolic.FunctionSpaces.Sobolev.ZeroTraceDensity
import PParabolic.FunctionSpaces.TimeDependent.ProductLpFubini
import PParabolic.FunctionSpaces.Sobolev.Multiplier.CutoffMap
import PParabolic.Equation.Weak.Basic.Adapters
import PParabolic.Dirichlet.BoxUnion.LocalGradientStability.Path
public import PParabolic.Existence.Rothe.Variational.GelfandEulerEstimate
public import PParabolic.Equation.Evolution.CellReaction
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

open MeasureTheory
open Set
open Wiener
open scoped ENNReal
@[expose] public section
noncomputable section

private def lpMulCLM {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure α} {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (q : α → ℝ) (hq : MemLp q ∞ μ) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ x, ‖q x‖ ≤ C) : Lp E r μ →L[ℝ] Lp E r μ := by
  letI : ENNReal.HolderTriple ∞ r r :=
    (ENNReal.holderTriple_iff ∞ r r).2 (by simp)
  let L : Lp E r μ →ₗ[ℝ] Lp E r μ := {
    toFun := fun u => ((Lp.memLp u).smul (p := ∞) (q := r) (r := r) hq).toLp
      (q • (u : α → E))
    map_add' := by
      intro u v
      apply Lp.ext
      filter_upwards [Lp.coeFn_add u v,
        ((Lp.memLp u).smul (p := ∞) (q := r) (r := r) hq).coeFn_toLp,
        ((Lp.memLp v).smul (p := ∞) (q := r) (r := r) hq).coeFn_toLp,
        ((Lp.memLp (u + v)).smul (p := ∞) (q := r) (r := r) hq).coeFn_toLp,
        Lp.coeFn_add
          (((Lp.memLp u).smul (p := ∞) (q := r) (r := r) hq).toLp
            (q • (u : α → E)))
          (((Lp.memLp v).smul (p := ∞) (q := r) (r := r) hq).toLp
            (q • (v : α → E)))] with x huv hu hv huv' hout
      calc
        ((Lp.memLp (u + v)).smul (p := ∞) (q := r) (r := r) hq).toLp
            (q • ((u + v : Lp E r μ) : α → E)) x =
              (q • ((u + v : Lp E r μ) : α → E)) x := huv'
        _ = (q • (u : α → E)) x + (q • (v : α → E)) x := by
          change q x • (((u + v : Lp E r μ) : α → E) x) = _
          rw [huv, Pi.add_apply]
          change q x • (u x + v x) = q x • u x + q x • v x
          exact smul_add _ _ _
        _ = (((Lp.memLp u).smul (p := ∞) (q := r) (r := r) hq).toLp
            (q • (u : α → E)) + ((Lp.memLp v).smul (p := ∞) (q := r)
              (r := r) hq).toLp (q • (v : α → E))) x := by
          rw [hout, Pi.add_apply, hu, hv]
    map_smul' := by
      intro c u
      apply Lp.ext
      filter_upwards [Lp.coeFn_smul c u,
        ((Lp.memLp u).smul (p := ∞) (q := r) (r := r) hq).coeFn_toLp,
        ((Lp.memLp (c • u)).smul (p := ∞) (q := r) (r := r) hq).coeFn_toLp,
        Lp.coeFn_smul c (((Lp.memLp u).smul (p := ∞) (q := r) (r := r) hq).toLp
          (q • (u : α → E)))] with x hcu hu hcu' hout
      calc
        ((Lp.memLp (c • u)).smul (p := ∞) (q := r) (r := r) hq).toLp
            (q • ((c • u : Lp E r μ) : α → E)) x =
              (q • ((c • u : Lp E r μ) : α → E)) x := hcu'
        _ = c • ((q • (u : α → E)) x) := by
          change q x • (((c • u : Lp E r μ) : α → E) x) = _
          rw [hcu]
          change q x • (c • u x) = c • (q x • u x)
          exact smul_comm (q x) c (u x)
        _ = (c • ((Lp.memLp u).smul (p := ∞) (q := r) (r := r) hq).toLp
            (q • (u : α → E))) x := by rw [hout, Pi.smul_apply, hu]
  }
  have hnorm (u : Lp E r μ) : ‖L u‖ ≤ C * ‖u‖ := by
    change ‖((Lp.memLp u).smul (p := ∞) (q := r) (r := r) hq).toLp
      (q • (u : α → E))‖ ≤ C * ‖u‖
    rw [Lp.norm_toLp, Lp.norm_def]
    have hpoint : ∀ᵐ x ∂μ, ‖q x • u x‖ ≤ C * ‖u x‖ := by
      filter_upwards [] with x
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hbound x) (norm_nonneg _)
    have hmono := eLpNorm_mono_ae_real (p := r) hpoint
    have htop : eLpNorm (fun x => C * ‖u x‖) r μ ≠ ∞ := by
      have hmem : MemLp (fun x => C * ‖u x‖) r μ := by
        have hn := (Lp.memLp u).norm
        have hconst := hn.const_smul C
        convert hconst using 1
        ext x
        simp [smul_eq_mul]
      exact hmem.eLpNorm_ne_top
    calc
      (eLpNorm (fun x => q x • u x) r μ).toReal ≤
          (eLpNorm (fun x => C * ‖u x‖) r μ).toReal := ENNReal.toReal_mono htop hmono
      _ = C * ‖u‖ := by
        rw [show (fun x => C * ‖u x‖) = C • (fun x => ‖u x‖) by funext x; simp [smul_eq_mul],
          eLpNorm_const_smul, Lp.norm_def, eLpNorm_norm]
        simp [Real.norm_eq_abs, abs_of_nonneg hC]
  exact L.mkContinuous C hnorm

private def lpScalarVectorCLM {α : Type*} [MeasurableSpace α] {n : ℕ}
    {μ : Measure α} {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (G : α → PParabolic.HilbertVec n) (hG : MemLp G ∞ μ) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ x, ‖G x‖ ≤ C) : Lp ℝ r μ →L[ℝ] Lp (PParabolic.HilbertVec n) r μ := by
  letI : ENNReal.HolderTriple r ∞ r :=
    (ENNReal.holderTriple_iff r ∞ r).2 (by simp)
  let L : Lp ℝ r μ →ₗ[ℝ] Lp (PParabolic.HilbertVec n) r μ := {
    toFun := fun u => (hG.smul (p := r) (q := ∞) (r := r) (Lp.memLp u)).toLp
      ((u : α → ℝ) • G)
    map_add' := by
      intro u v
      apply Lp.ext
      filter_upwards [Lp.coeFn_add u v,
        (hG.smul (p := r) (q := ∞) (r := r) (Lp.memLp u)).coeFn_toLp,
        (hG.smul (p := r) (q := ∞) (r := r) (Lp.memLp v)).coeFn_toLp,
        (hG.smul (p := r) (q := ∞) (r := r) (Lp.memLp (u + v))).coeFn_toLp,
        Lp.coeFn_add
          ((hG.smul (p := r) (q := ∞) (r := r) (Lp.memLp u)).toLp
            ((u : α → ℝ) • G))
          ((hG.smul (p := r) (q := ∞) (r := r) (Lp.memLp v)).toLp
            ((v : α → ℝ) • G))] with x huv hu hv huv' hout
      calc
        (hG.smul (p := r) (q := ∞) (r := r) (Lp.memLp (u + v))).toLp
            (((u + v : Lp ℝ r μ) : α → ℝ) • G) x =
              (((u + v : Lp ℝ r μ) : α → ℝ) • G) x := huv'
        _ = (u : α → ℝ) x • G x + (v : α → ℝ) x • G x := by
          change (((u + v : Lp ℝ r μ) : α → ℝ) x) • G x = _
          rw [huv, Pi.add_apply, add_smul]
        _ = (((hG.smul (p := r) (q := ∞) (r := r) (Lp.memLp u)).toLp
            ((u : α → ℝ) • G)) + (hG.smul (p := r) (q := ∞) (r := r)
            (Lp.memLp v)).toLp ((v : α → ℝ) • G)) x := by
          rw [hout, Pi.add_apply, hu, hv]
          rfl
    map_smul' := by
      intro c u
      apply Lp.ext
      filter_upwards [Lp.coeFn_smul c u,
        (hG.smul (p := r) (q := ∞) (r := r) (Lp.memLp u)).coeFn_toLp,
        (hG.smul (p := r) (q := ∞) (r := r) (Lp.memLp (c • u))).coeFn_toLp,
        Lp.coeFn_smul c ((hG.smul (p := r) (q := ∞) (r := r)
          (Lp.memLp u)).toLp ((u : α → ℝ) • G))] with x hcu hu hcu' hout
      calc
        (hG.smul (p := r) (q := ∞) (r := r) (Lp.memLp (c • u))).toLp
            (((c • u : Lp ℝ r μ) : α → ℝ) • G) x =
              (((c • u : Lp ℝ r μ) : α → ℝ) • G) x := hcu'
        _ = c • (((u : α → ℝ) • G) x) := by
          change ((c • u : Lp ℝ r μ) : α → ℝ) x • G x = _
          rw [hcu]
          change (c * u x) • G x = c • (u x • G x)
          rw [mul_smul]
        _ = (c • (hG.smul (p := r) (q := ∞) (r := r)
            (Lp.memLp u)).toLp ((u : α → ℝ) • G)) x := by
          rw [hout, Pi.smul_apply, hu]
  }
  have hnorm (u : Lp ℝ r μ) : ‖L u‖ ≤ C * ‖u‖ := by
    change ‖(hG.smul (p := r) (q := ∞) (r := r) (Lp.memLp u)).toLp
      ((u : α → ℝ) • G)‖ ≤ C * ‖u‖
    rw [Lp.norm_toLp, Lp.norm_def]
    have hpoint : ∀ᵐ x ∂μ, ‖u x • G x‖ ≤ C * ‖u x‖ := by
      filter_upwards [] with x
      rw [norm_smul]
      calc
        ‖u x‖ * ‖G x‖ = ‖G x‖ * ‖u x‖ := mul_comm _ _
        _ ≤ C * ‖u x‖ := mul_le_mul_of_nonneg_right (hbound x) (norm_nonneg _)
    have hmono := eLpNorm_mono_ae_real (p := r) hpoint
    have htop : eLpNorm (fun x => C * ‖u x‖) r μ ≠ ∞ := by
      have hmem : MemLp (fun x => C * ‖u x‖) r μ := by
        have hn := (Lp.memLp u).norm
        have hconst := hn.const_smul C
        convert hconst using 1
        ext x
        simp [smul_eq_mul]
      exact hmem.eLpNorm_ne_top
    calc
      (eLpNorm (fun x => u x • G x) r μ).toReal ≤
          (eLpNorm (fun x => C * ‖u x‖) r μ).toReal := ENNReal.toReal_mono htop hmono
      _ = C * ‖u‖ := by
        rw [show (fun x => C * ‖u x‖) = C • (fun x => ‖u x‖) by funext x; simp [smul_eq_mul],
          eLpNorm_const_smul, Lp.norm_def, eLpNorm_norm]
        simp [Real.norm_eq_abs, abs_of_nonneg hC]
  exact L.mkContinuous C hnorm

local instance _root_.PParabolic.Dirichlet.Internal.clmSpace (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] : NormedSpace ℝ (E →L[ℝ] F) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (E := E) (F := F) (𝕜' := ℝ)

local instance _root_.PParabolic.Dirichlet.Internal.clmModule (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] : Module ℝ (E →L[ℝ] F) :=
  (PParabolic.Dirichlet.Internal.clmSpace E F).toModule


private theorem lpMulCLM_apply_ae {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} {r : ℝ≥0∞}
    [Fact (1 ≤ r)] (q : α → ℝ) (hq : MemLp q ∞ μ) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ x, ‖q x‖ ≤ C) (u : Lp E r μ) :
    (lpMulCLM (μ := μ) (r := r) q hq C hC hb u : α → E) =ᵐ[μ]
      fun x => q x • u x := by
  let : ENNReal.HolderTriple ∞ r r :=
    (ENNReal.holderTriple_iff ∞ r r).2 (by simp)
  change (((Lp.memLp u).smul (p := ∞) (q := r) (r := r) hq).toLp
    (q • (u : α → E)) : α → E) =ᵐ[μ] q • (u : α → E)
  exact (Lp.memLp u).smul (p := ∞) (q := r) (r := r) hq |>.coeFn_toLp

private theorem lpScalarVectorCLM_apply_ae {α : Type*} [MeasurableSpace α] {n : ℕ}
    {μ : Measure α} {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (G : α → PParabolic.HilbertVec n) (hG : MemLp G ∞ μ) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ x, ‖G x‖ ≤ C) (u : Lp ℝ r μ) :
    (lpScalarVectorCLM (μ := μ) (r := r) G hG C hC hb u : α → PParabolic.HilbertVec n) =ᵐ[μ]
      fun x => u x • G x := by
  let : ENNReal.HolderTriple r ∞ r :=
    (ENNReal.holderTriple_iff r ∞ r).2 (by simp)
  change ((hG.smul (p := r) (q := ∞) (r := r) (Lp.memLp u)).toLp
    ((u : α → ℝ) • G) : α → PParabolic.HilbertVec n) =ᵐ[μ] (u : α → ℝ) • G
  exact hG.smul (p := r) (q := ∞) (r := r) (Lp.memLp u) |>.coeFn_toLp

namespace Wiener.Resolutivity.Dirichlet

private structure DD51SpatialOperators {n : ℕ} (p : PParabolic.Exponent)
    {B : Set (PParabolic.Space n)} (hB : IsOpen B) (chi : PParabolic.Space n → ℝ)
    (hchi : ContDiff ℝ (⊤ : ℕ∞) chi) (hchiCompact : HasCompactSupport chi) where
  chiGrad : PParabolic.MixedGraph p hB →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure B)
  chiValue : PParabolic.MixedGraph p hB →L[ℝ] Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure B)
  gradChiValue : PParabolic.MixedGraph p hB →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure B)

private noncomputable def dd51SpatialOperators {n : ℕ} (p : PParabolic.Exponent)
    {B : Set (PParabolic.Space n)} (hB : IsOpen B) (chi : PParabolic.Space n → ℝ)
    (hchi : ContDiff ℝ (⊤ : ℕ∞) chi) (hchiCompact : HasCompactSupport chi) :
    DD51SpatialOperators p hB chi hchi hchiCompact := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure B
  let X := Lp (PParabolic.HilbertVec n) p.q μ
  let Y := Lp ℝ p.q μ
  have hchiTop : MemLp chi ∞ μ :=
    (hchi.continuous.memLp_of_hasCompactSupport (p := ∞) hchiCompact).restrict B
  let Cchi := (hchi.continuous.norm.bddAbove_range_of_hasCompactSupport
    hchiCompact.norm).choose
  have hCchi : Cchi ∈ upperBounds (range fun x => ‖chi x‖) :=
    (hchi.continuous.norm.bddAbove_range_of_hasCompactSupport hchiCompact.norm).choose_spec
  have hCchi0 : 0 ≤ Cchi := le_trans (norm_nonneg (chi 0))
    (hCchi (Set.mem_range_self 0))
  have hchiBound : ∀ x, ‖chi x‖ ≤ Cchi := fun x => hCchi (Set.mem_range_self x)
  have Mx : X →L[ℝ] X :=
    lpMulCLM (μ := μ) (r := p.q) chi hchiTop Cchi hCchi0 hchiBound
  have My : Y →L[ℝ] Y :=
    lpMulCLM (μ := μ) (r := p.q) chi hchiTop Cchi hCchi0 hchiBound
  have hchi1 : ContDiff ℝ 1 chi := hchi.of_le (by norm_num)
  have hgradCont := PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient hchi1
  have hgradComp := PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.hasCompactSupport_spatialGradient hchiCompact
  have hgradTop : MemLp (PParabolic.FunctionSpaces.smoothSpatialGradient chi) ∞ μ :=
    (hgradCont.memLp_of_hasCompactSupport hgradComp).restrict B
  let Cgrad := (hgradCont.norm.bddAbove_range_of_hasCompactSupport hgradComp.norm).choose
  have hCgrad : Cgrad ∈ upperBounds (range fun x => ‖PParabolic.FunctionSpaces.smoothSpatialGradient chi x‖) :=
    (hgradCont.norm.bddAbove_range_of_hasCompactSupport hgradComp.norm).choose_spec
  have hCgrad0 : 0 ≤ Cgrad := le_trans (norm_nonneg (PParabolic.FunctionSpaces.smoothSpatialGradient chi 0))
    (hCgrad (Set.mem_range_self 0))
  have hgradBound : ∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient chi x‖ ≤ Cgrad :=
    fun x => hCgrad (Set.mem_range_self x)
  have Mg : Y →L[ℝ] X := lpScalarVectorCLM (μ := μ) (r := p.q)
    (PParabolic.FunctionSpaces.smoothSpatialGradient chi) hgradTop Cgrad hCgrad0 hgradBound
  let V := PParabolic.MixedGraph p hB
  let pairToSob : V →L[ℝ] PParabolic.FunctionSpaces.SobolevLpPair p B :=
    (PParabolic.FunctionSpaces.zeroTraceGraph p hB).subtypeL.comp
      ((WithLp.fstL 1 ℝ (PParabolic.FunctionSpaces.ZeroTraceClass p hB) (PParabolic.FunctionSpaces.ValueLp B)).comp V.subtypeL)
  let gradProj : V →L[ℝ] X :=
    (WithLp.sndL p.q ℝ (Lp ℝ p.q μ) X).comp pairToSob
  let valProj : V →L[ℝ] Y :=
    (WithLp.fstL p.q ℝ Y (Lp (PParabolic.HilbertVec n) p.q μ)).comp pairToSob
  exact ⟨Mx.comp gradProj, My.comp valProj, Mg.comp valProj⟩

private theorem dd51SpatialOperators_action {n : ℕ} (p : PParabolic.Exponent)
    {B : Set (PParabolic.Space n)} (hB : IsOpen B) (chi : PParabolic.Space n → ℝ)
    (hchi : ContDiff ℝ (⊤ : ℕ∞) chi) (hchiCompact : HasCompactSupport chi)
    (psi : PParabolic.MixedGraph p hB) :
    ((dd51SpatialOperators p hB chi hchi hchiCompact).chiGrad psi :
        PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B]
        (fun x => chi x • psi.val.fst.val.snd x) ∧
    ((dd51SpatialOperators p hB chi hchi hchiCompact).chiValue psi :
        PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B]
        (fun x => chi x • psi.val.fst.val.fst x) ∧
    ((dd51SpatialOperators p hB chi hchi hchiCompact).gradChiValue psi :
        PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B]
        (fun x => psi.val.fst.val.fst x • PParabolic.FunctionSpaces.smoothSpatialGradient chi x) := by
  let O := dd51SpatialOperators p hB chi hchi hchiCompact
  let μ := PParabolic.FunctionSpaces.spatialMeasure B
  have hchiTop : MemLp chi ∞ μ :=
    (hchi.continuous.memLp_of_hasCompactSupport (p := ∞) hchiCompact).restrict B
  let Cchi := (hchi.continuous.norm.bddAbove_range_of_hasCompactSupport
    hchiCompact.norm).choose
  have hCchi : Cchi ∈ upperBounds (range fun x => ‖chi x‖) :=
    (hchi.continuous.norm.bddAbove_range_of_hasCompactSupport hchiCompact.norm).choose_spec
  have hCchi0 : 0 ≤ Cchi := le_trans (norm_nonneg (chi 0))
    (hCchi (Set.mem_range_self 0))
  have hchiBound : ∀ x, ‖chi x‖ ≤ Cchi := fun x => hCchi (Set.mem_range_self x)
  have hchi1 : ContDiff ℝ 1 chi := hchi.of_le (by norm_num)
  have hgradCont := PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient hchi1
  have hgradComp := PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.hasCompactSupport_spatialGradient hchiCompact
  have hgradTop : MemLp (PParabolic.FunctionSpaces.smoothSpatialGradient chi) ∞ μ :=
    (hgradCont.memLp_of_hasCompactSupport hgradComp).restrict B
  let Cgrad := (hgradCont.norm.bddAbove_range_of_hasCompactSupport hgradComp.norm).choose
  have hCgrad : Cgrad ∈ upperBounds (range fun x => ‖PParabolic.FunctionSpaces.smoothSpatialGradient chi x‖) :=
    (hgradCont.norm.bddAbove_range_of_hasCompactSupport hgradComp.norm).choose_spec
  have hCgrad0 : 0 ≤ Cgrad := le_trans (norm_nonneg (PParabolic.FunctionSpaces.smoothSpatialGradient chi 0))
    (hCgrad (Set.mem_range_self 0))
  have hgradBound : ∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient chi x‖ ≤ Cgrad :=
    fun x => hCgrad (Set.mem_range_self x)
  let V := PParabolic.MixedGraph p hB
  let X := Lp (PParabolic.HilbertVec n) p.q μ
  let Y := Lp ℝ p.q μ
  let pairToSob : V →L[ℝ] PParabolic.FunctionSpaces.SobolevLpPair p B :=
    (PParabolic.FunctionSpaces.zeroTraceGraph p hB).subtypeL.comp
      ((WithLp.fstL 1 ℝ (PParabolic.FunctionSpaces.ZeroTraceClass p hB) (PParabolic.FunctionSpaces.ValueLp B)).comp V.subtypeL)
  let gradProj : V →L[ℝ] X :=
    (WithLp.sndL p.q ℝ (Lp ℝ p.q μ) X).comp pairToSob
  let valProj : V →L[ℝ] Y :=
    (WithLp.fstL p.q ℝ Y (Lp (PParabolic.HilbertVec n) p.q μ)).comp pairToSob
  have hgrad : (gradProj psi : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[μ]
      fun x => psi.val.fst.val.snd x := by
    change (psi.val.fst.val.snd : Lp (PParabolic.HilbertVec n) p.q μ) =ᵐ[μ] _
    exact Filter.Eventually.of_forall fun _ => rfl
  have hvalue : (valProj psi : PParabolic.Space n → ℝ) =ᵐ[μ]
      fun x => psi.val.fst.val.fst x := by
    change (psi.val.fst.val.fst : Lp ℝ p.q μ) =ᵐ[μ] _
    exact Filter.Eventually.of_forall fun _ => rfl
  constructor
  · change (lpMulCLM (μ := μ) (r := p.q) chi hchiTop Cchi hCchi0 hchiBound
      (gradProj psi) : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[μ] _
    filter_upwards [lpMulCLM_apply_ae (μ := μ) (r := p.q) chi hchiTop Cchi
      hCchi0 hchiBound (gradProj psi), hgrad] with x hx hg
    rw [hx, hg]
  constructor
  · change (lpMulCLM (μ := μ) (r := p.q) chi hchiTop Cchi hCchi0 hchiBound
      (valProj psi) : PParabolic.Space n → ℝ) =ᵐ[μ] _
    filter_upwards [lpMulCLM_apply_ae (μ := μ) (r := p.q) chi hchiTop Cchi
      hCchi0 hchiBound (valProj psi), hvalue] with x hx hv
    rw [hx, hv]
  · change (lpScalarVectorCLM (μ := μ) (r := p.q) (PParabolic.FunctionSpaces.smoothSpatialGradient chi)
      hgradTop Cgrad hCgrad0 hgradBound (valProj psi) : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[μ] _
    filter_upwards [lpScalarVectorCLM_apply_ae (μ := μ) (r := p.q)
      (PParabolic.FunctionSpaces.smoothSpatialGradient chi) hgradTop Cgrad hCgrad0 hgradBound (valProj psi),
      hvalue] with x hx hv
    rw [hx, hv]

private def dd51FluxToDual {n : ℕ} (p : PParabolic.Exponent) {B : Set (PParabolic.Space n)}
    (hB : IsOpen B) (M : PParabolic.MixedGraph p hB →L[ℝ]
      Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure B)) :
    Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B) →L[ℝ]
      StrongDual ℝ (PParabolic.MixedGraph p hB) :=
  ((ContinuousLinearMap.compL ℝ (PParabolic.MixedGraph p hB)
    (Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure B)) ℝ).flip M).comp (PParabolic.Analysis.Internal.fluxLpPairing p)

private noncomputable def dd51ScalarPairing {n : ℕ} (p : PParabolic.Exponent)
    {B : Set (PParabolic.Space n)} (F : Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B))
    (g : Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure B)) : ℝ := by
  letI : p.dual.q.HolderConjugate p.q := p.holder_conjugate.symm
  exact (innerSL ℝ).lpPairing (PParabolic.FunctionSpaces.spatialMeasure B) p.dual.q p.q F g

private noncomputable def dd51ScalarToDual {n : ℕ} (p : PParabolic.Exponent)
    {B : Set (PParabolic.Space n)} (hB : IsOpen B)
    (M : PParabolic.MixedGraph p hB →L[ℝ] Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure B)) :
    Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B) →L[ℝ] StrongDual ℝ (PParabolic.MixedGraph p hB) := by
  let : p.dual.q.HolderConjugate p.q := p.holder_conjugate.symm
  let P : Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B) →L[ℝ]
      Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure B) →L[ℝ] ℝ :=
    (innerSL ℝ).lpPairing (PParabolic.FunctionSpaces.spatialMeasure B) p.dual.q p.q
  exact ((ContinuousLinearMap.compL ℝ (PParabolic.MixedGraph p hB)
    (Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure B)) ℝ).flip M).comp P

private noncomputable def dd51WeakDerivative {n : ℕ} (p : PParabolic.Exponent)
    {B : Set (PParabolic.Space n)} (hB : IsOpen B) (chi : PParabolic.Space n → ℝ)
    (hchi : ContDiff ℝ (⊤ : ℕ∞) chi) (hchiCompact : HasCompactSupport chi)
    (b T : ℝ) (eta : ℝ → ℝ)
    (H : PParabolic.FunctionSpaces.Evolution.Time b T → Lp (PParabolic.HilbertVec n) p.dual.q
      (PParabolic.FunctionSpaces.spatialMeasure B)) (z : PParabolic.FunctionSpaces.Evolution.Time b T → Lp ℝ p.dual.q
      (PParabolic.FunctionSpaces.spatialMeasure B)) : PParabolic.FunctionSpaces.Evolution.Time b T →
        StrongDual ℝ (PParabolic.MixedGraph p hB) := by
  let O := dd51SpatialOperators p hB chi hchi hchiCompact
  let FH := dd51FluxToDual p hB O.chiGrad
  let FG := dd51FluxToDual p hB O.gradChiValue
  let FZ := dd51ScalarToDual p hB O.chiValue
  exact fun t => -(eta t.val • FH (H t)) + deriv eta t.val • FZ (z t)
    - eta t.val • FG (H t)

private theorem dd51WeakDerivative_memLp {n : ℕ} (p : PParabolic.Exponent)
    {B : Set (PParabolic.Space n)} (hB : IsOpen B) (chi : PParabolic.Space n → ℝ)
    (hchi : ContDiff ℝ (⊤ : ℕ∞) chi) (hchiCompact : HasCompactSupport chi)
    (b T : ℝ) (eta : ℝ → ℝ) (heta : ContDiff ℝ (⊤ : ℕ∞) eta)
    (hetaCompact : HasCompactSupport eta)
    (H : PParabolic.FunctionSpaces.Evolution.Time b T → Lp (PParabolic.HilbertVec n) p.dual.q
      (PParabolic.FunctionSpaces.spatialMeasure B))
    (hH : MemLp H p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (z : PParabolic.FunctionSpaces.Evolution.Time b T → Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B))
    (hz : MemLp z p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    MemLp (dd51WeakDerivative p hB chi hchi hchiCompact b T eta H z)
      p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  let O := dd51SpatialOperators p hB chi hchi hchiCompact
  let FH := dd51FluxToDual p hB O.chiGrad
  let FG := dd51FluxToDual p hB O.gradChiValue
  let FZ := dd51ScalarToDual p hB O.chiValue
  have hEtaReal : MemLp eta ∞ (volume.restrict (Ioo b T)) :=
    (heta.continuous.memLp_of_hasCompactSupport (p := ∞) hetaCompact).restrict (Ioo b T)
  have hEtaTime : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => eta t.val) ∞
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff).2 hEtaReal
  have hEtaDerivReal : MemLp (deriv eta) ∞ (volume.restrict (Ioo b T)) :=
    ((heta.continuous_deriv (by norm_num)).memLp_of_hasCompactSupport
      hetaCompact.deriv).restrict (Ioo b T)
  have hEtaDerivTime : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => deriv eta t.val) ∞
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff).2 hEtaDerivReal
  let : ENNReal.HolderTriple ∞ p.dual.q p.dual.q :=
    (ENNReal.holderTriple_iff ∞ p.dual.q p.dual.q).2 (by simp)
  have hFluxProf : MemLp (fun t => FH (H t)) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := FH.comp_memLp' hH
  have hScalarProf : MemLp (fun t => FZ (z t)) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := FZ.comp_memLp' hz
  have hGradChiProf : MemLp (fun t => FG (H t)) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := FG.comp_memLp' hH
  have hFluxWeighted : MemLp (fun t => eta t.val • FH (H t)) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    hFluxProf.smul (p := ∞) (q := p.dual.q) (r := p.dual.q) hEtaTime
  have hScalarWeighted : MemLp (fun t => deriv eta t.val • FZ (z t)) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    hScalarProf.smul (p := ∞) (q := p.dual.q) (r := p.dual.q) hEtaDerivTime
  have hGradChiWeighted : MemLp (fun t => eta t.val • FG (H t)) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    hGradChiProf.smul (p := ∞) (q := p.dual.q) (r := p.dual.q) hEtaTime
  change MemLp (fun t => -(eta t.val • FH (H t)) + deriv eta t.val • FZ (z t)
    - eta t.val • FG (H t)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
  exact (hFluxWeighted.neg.add hScalarWeighted).sub hGradChiWeighted

private theorem dd51FluxToDual_apply {n : ℕ} (p : PParabolic.Exponent)
    {B : Set (PParabolic.Space n)} (hB : IsOpen B)
    (M : PParabolic.MixedGraph p hB →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure B))
    (F : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B))
    (psi : PParabolic.MixedGraph p hB) :
    dd51FluxToDual p hB M F psi = PParabolic.Analysis.Internal.fluxLpPairing p F (M psi) := by
  rfl

private theorem dd51ScalarToDual_apply {n : ℕ} (p : PParabolic.Exponent)
    {B : Set (PParabolic.Space n)} (hB : IsOpen B)
    (M : PParabolic.MixedGraph p hB →L[ℝ] Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure B))
    (F : Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B)) (psi : PParabolic.MixedGraph p hB) :
    dd51ScalarToDual p hB M F psi =
    dd51ScalarPairing p F (M psi) := by
  let : p.dual.q.HolderConjugate p.q := p.holder_conjugate.symm
  change (((ContinuousLinearMap.compL ℝ (PParabolic.MixedGraph p hB)
    (Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure B)) ℝ).flip M)
      ((innerSL ℝ).lpPairing (PParabolic.FunctionSpaces.spatialMeasure B) p.dual.q p.q F)) psi = _
  rfl

private theorem dd51WeakDerivative_apply {n : ℕ} (p : PParabolic.Exponent)
    {B : Set (PParabolic.Space n)} (hB : IsOpen B) (chi : PParabolic.Space n → ℝ)
    (hchi : ContDiff ℝ (⊤ : ℕ∞) chi) (hchiCompact : HasCompactSupport chi)
    (b T : ℝ) (eta : ℝ → ℝ)
    (H : PParabolic.FunctionSpaces.Evolution.Time b T → Lp (PParabolic.HilbertVec n) p.dual.q
      (PParabolic.FunctionSpaces.spatialMeasure B))
    (z : PParabolic.FunctionSpaces.Evolution.Time b T → Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B))
    (t : PParabolic.FunctionSpaces.Evolution.Time b T) (psi : PParabolic.MixedGraph p hB) :
    dd51WeakDerivative p hB chi hchi hchiCompact b T eta H z t psi =
      -(eta t.val * PParabolic.Analysis.Internal.fluxLpPairing p (H t)
        ((dd51SpatialOperators p hB chi hchi hchiCompact).chiGrad psi))
      + deriv eta t.val * dd51ScalarPairing p (z t)
          ((dd51SpatialOperators p hB chi hchi hchiCompact).chiValue psi)
      - eta t.val * PParabolic.Analysis.Internal.fluxLpPairing p (H t)
        ((dd51SpatialOperators p hB chi hchi hchiCompact).gradChiValue psi) := by
  rfl

private theorem dd51_flux_chiGrad_integral {n : ℕ} (p : PParabolic.Exponent)
    {B : Set (PParabolic.Space n)} (hB : IsOpen B) (chi : PParabolic.Space n → ℝ)
    (hchi : ContDiff ℝ (⊤ : ℕ∞) chi) (hchiCompact : HasCompactSupport chi)
    (H : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B))
    (psi : PParabolic.MixedGraph p hB) :
    PParabolic.Analysis.Internal.fluxLpPairing p H ((dd51SpatialOperators p hB chi hchi hchiCompact).chiGrad psi) =
      ∫ x, chi x * inner ℝ (H x) (psi.val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure B := by
  rw [PParabolic.Analysis.Internal.fluxLpPairing_apply]
  apply integral_congr_ae
  filter_upwards [dd51SpatialOperators_action p hB chi hchi hchiCompact psi |>.1]
    with x hx
  rw [hx, inner_smul_right]

private theorem dd51_scalar_chiValue_integral {n : ℕ} (p : PParabolic.Exponent)
    {B : Set (PParabolic.Space n)} (hB : IsOpen B) (chi : PParabolic.Space n → ℝ)
    (hchi : ContDiff ℝ (⊤ : ℕ∞) chi) (hchiCompact : HasCompactSupport chi)
    (z : Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B))
    (psi : PParabolic.MixedGraph p hB) :
    dd51ScalarPairing p z
        ((dd51SpatialOperators p hB chi hchi hchiCompact).chiValue psi) =
      ∫ x, z x * (chi x * psi.val.fst.val.fst x) ∂PParabolic.FunctionSpaces.spatialMeasure B := by
  rw [dd51ScalarPairing, ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [dd51SpatialOperators_action p hB chi hchi hchiCompact psi |>.2.1]
    with x hx
  rw [hx]
  rw [innerSL_apply_apply]
  simp; ring

private theorem dd51_flux_gradChi_integral {n : ℕ} (p : PParabolic.Exponent)
    {B : Set (PParabolic.Space n)} (hB : IsOpen B) (chi : PParabolic.Space n → ℝ)
    (hchi : ContDiff ℝ (⊤ : ℕ∞) chi) (hchiCompact : HasCompactSupport chi)
    (H : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B))
    (psi : PParabolic.MixedGraph p hB) :
    PParabolic.Analysis.Internal.fluxLpPairing p H ((dd51SpatialOperators p hB chi hchi hchiCompact).gradChiValue psi) =
      ∫ x, inner ℝ (H x)
        (psi.val.fst.val.fst x • PParabolic.FunctionSpaces.smoothSpatialGradient chi x) ∂PParabolic.FunctionSpaces.spatialMeasure B := by
  rw [PParabolic.Analysis.Internal.fluxLpPairing_apply]
  apply integral_congr_ae
  filter_upwards [dd51SpatialOperators_action p hB chi hchi hchiCompact psi |>.2.2]
    with x hx
  rw [hx]

private theorem dd51WeakDerivative_integral_formula {n : ℕ} (p : PParabolic.Exponent)
    {B : Set (PParabolic.Space n)} (hB : IsOpen B) (chi : PParabolic.Space n → ℝ)
    (hchi : ContDiff ℝ (⊤ : ℕ∞) chi) (hchiCompact : HasCompactSupport chi)
    (b T : ℝ) (eta : ℝ → ℝ) (H : PParabolic.FunctionSpaces.Evolution.Time b T →
      Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B))
    (z : PParabolic.FunctionSpaces.Evolution.Time b T → Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B))
    (t : PParabolic.FunctionSpaces.Evolution.Time b T) (psi : PParabolic.MixedGraph p hB) :
    dd51WeakDerivative p hB chi hchi hchiCompact b T eta H z t psi =
      -(eta t.val * ∫ x, chi x * inner ℝ (H t x) (psi.val.fst.val.snd x)
          ∂PParabolic.FunctionSpaces.spatialMeasure B)
      + deriv eta t.val *
          ∫ x, z t x * (chi x * psi.val.fst.val.fst x) ∂PParabolic.FunctionSpaces.spatialMeasure B
      - eta t.val *
          ∫ x, inner ℝ (H t x)
            (psi.val.fst.val.fst x • PParabolic.FunctionSpaces.smoothSpatialGradient chi x)
            ∂PParabolic.FunctionSpaces.spatialMeasure B := by
  calc
    _ = -(eta t.val * PParabolic.Analysis.Internal.fluxLpPairing p (H t)
          ((dd51SpatialOperators p hB chi hchi hchiCompact).chiGrad psi))
        + deriv eta t.val * dd51ScalarPairing p (z t)
          ((dd51SpatialOperators p hB chi hchi hchiCompact).chiValue psi)
        - eta t.val * PParabolic.Analysis.Internal.fluxLpPairing p (H t)
          ((dd51SpatialOperators p hB chi hchi hchiCompact).gradChiValue psi) :=
      dd51WeakDerivative_apply p hB chi hchi hchiCompact b T eta H z t psi
    _ = _ := by
      rw [dd51_flux_chiGrad_integral, dd51_scalar_chiValue_integral,
        dd51_flux_gradChi_integral]

private noncomputable def dd51_smoothGraphElement {n : ℕ} (p : PParabolic.Exponent)
    {B : Set (PParabolic.Space n)} (hB : IsOpen B) (g : PParabolic.Space n → ℝ)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hgc : HasCompactSupport g)
    (hgs : tsupport g ⊆ B) : PParabolic.MixedGraph p hB := by
  let pair := PParabolic.FunctionSpaces.Internal.supportedSmoothPair p B g hg hgc
  let zero : PParabolic.FunctionSpaces.ZeroTraceClass p hB :=
    ⟨pair, PParabolic.FunctionSpaces.Internal.supportedSmoothPair_mem_zeroTraceGraph p hB g hg hgc hgs⟩
  have hvalueMem : MemLp g 2 (PParabolic.FunctionSpaces.spatialMeasure B) :=
    (hg.continuous.memLp_of_hasCompactSupport hgc).restrict B
  let valueTwo : PParabolic.FunctionSpaces.ValueLp B := hvalueMem.toLp g
  refine ⟨WithLp.toLp 1 (zero, valueTwo), ?_⟩
  have hpair : (pair.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B] g := by
    exact (hg.continuous.memLp_of_hasCompactSupport hgc).restrict B |>.coeFn_toLp
  have htwo : (valueTwo : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B] g :=
    hvalueMem.coeFn_toLp
  exact hpair.trans htwo.symm

/-- The literal dual derivative of the separably cut off difference, including
its spatial weak-derivative formula and its `L^{p'}` time profile. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd51_m2_dual_derivative {n : ℕ} (p : PParabolic.Exponent)
    {B : Set (PParabolic.Space n)} (hB : IsOpen B)
    (chi : PParabolic.Space n → ℝ) (hchi : ContDiff ℝ (⊤ : ℕ∞) chi)
    (hchiCompact : HasCompactSupport chi)
    {b T : ℝ} (eta : ℝ → ℝ) (heta : ContDiff ℝ (⊤ : ℕ∞) eta)
    (hetaCompact : HasCompactSupport eta)
    (H : PParabolic.FunctionSpaces.Evolution.Time b T → Lp (PParabolic.HilbertVec n) p.dual.q
      (PParabolic.FunctionSpaces.spatialMeasure B))
    (hH : MemLp H p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (z : PParabolic.FunctionSpaces.Evolution.Time b T → Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B))
    (hz : MemLp z p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    ∃ f : PParabolic.FunctionSpaces.Evolution.Time b T → StrongDual ℝ (PParabolic.MixedGraph p hB),
      MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      ∀ (t : PParabolic.FunctionSpaces.Evolution.Time b T) (psi : PParabolic.MixedGraph p hB),
        f t psi =
          -(∫ x, eta t.val * inner ℝ (H t x)
              (chi x • psi.val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure B)
          + ∫ x, (deriv eta t.val * (z t x *
              (chi x * psi.val.fst.val.fst x)) -
              eta t.val * inner ℝ (H t x)
                (psi.val.fst.val.fst x • PParabolic.FunctionSpaces.smoothSpatialGradient chi x))
              ∂PParabolic.FunctionSpaces.spatialMeasure B := by
  let f := Wiener.Resolutivity.Dirichlet.dd51WeakDerivative p hB chi hchi hchiCompact b T eta H z
  refine ⟨f, Wiener.Resolutivity.Dirichlet.dd51WeakDerivative_memLp p hB chi hchi hchiCompact b T eta heta
    hetaCompact H hH z hz, ?_⟩
  intro t psi
  let O := Wiener.Resolutivity.Dirichlet.dd51SpatialOperators p hB chi hchi hchiCompact
  have hAction := Wiener.Resolutivity.Dirichlet.dd51SpatialOperators_action p hB chi hchi hchiCompact psi
  have hI1Base : Integrable (fun x => inner ℝ (H t x) ((Wiener.Resolutivity.Dirichlet.DD51SpatialOperators.chiGrad (self := O) psi x)))
      (PParabolic.FunctionSpaces.spatialMeasure B) :=
    PParabolic.Analysis.Internal.integrable_dual_inner p (Lp.memLp (H t)) (Lp.memLp ((Wiener.Resolutivity.Dirichlet.DD51SpatialOperators.chiGrad (self := O) psi)))
  have hI1Eq : (fun x => inner ℝ (H t x) ((Wiener.Resolutivity.Dirichlet.DD51SpatialOperators.chiGrad (self := O) psi x))) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B]
      fun x => chi x * inner ℝ (H t x) (psi.val.fst.val.snd x) := by
    filter_upwards [hAction.1] with x hx
    rw [hx, inner_smul_right]
  have hI1 : Integrable (fun x => chi x * inner ℝ (H t x)
      (psi.val.fst.val.snd x)) (PParabolic.FunctionSpaces.spatialMeasure B) := hI1Base.congr hI1Eq
  let : ENNReal.HolderTriple p.dual.q p.q 1 := p.holder_conjugate.symm
  have hI2Base : Integrable (fun x => (z t x) * ((Wiener.Resolutivity.Dirichlet.DD51SpatialOperators.chiValue (self := O) psi x)))
      (PParabolic.FunctionSpaces.spatialMeasure B) :=
    (Lp.memLp (z t)).integrable_mul (Lp.memLp ((Wiener.Resolutivity.Dirichlet.DD51SpatialOperators.chiValue (self := O) psi)))
  have hI2Eq : (fun x => (z t x) * ((Wiener.Resolutivity.Dirichlet.DD51SpatialOperators.chiValue (self := O) psi x))) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B]
      fun x => z t x * (chi x * psi.val.fst.val.fst x) := by
    filter_upwards [hAction.2.1] with x hx
    rw [hx]
    simp only [smul_eq_mul]
  have hI2 : Integrable (fun x => z t x *
      (chi x * psi.val.fst.val.fst x)) (PParabolic.FunctionSpaces.spatialMeasure B) := hI2Base.congr hI2Eq
  have hI3Base : Integrable (fun x => inner ℝ (H t x) ((Wiener.Resolutivity.Dirichlet.DD51SpatialOperators.gradChiValue (self := O) psi x)))
      (PParabolic.FunctionSpaces.spatialMeasure B) :=
    PParabolic.Analysis.Internal.integrable_dual_inner p (Lp.memLp (H t)) (Lp.memLp ((Wiener.Resolutivity.Dirichlet.DD51SpatialOperators.gradChiValue (self := O) psi)))
  have hI3Eq : (fun x => inner ℝ (H t x) ((Wiener.Resolutivity.Dirichlet.DD51SpatialOperators.gradChiValue (self := O) psi x))) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B]
      fun x => inner ℝ (H t x)
        (psi.val.fst.val.fst x • PParabolic.FunctionSpaces.smoothSpatialGradient chi x) := by
    filter_upwards [hAction.2.2] with x hx
    rw [hx]
  have hI3 : Integrable (fun x => inner ℝ (H t x)
      (psi.val.fst.val.fst x • PParabolic.FunctionSpaces.smoothSpatialGradient chi x))
      (PParabolic.FunctionSpaces.spatialMeasure B) := hI3Base.congr hI3Eq
  have hJ1Eq : (fun x => eta t.val * inner ℝ (H t x)
      (chi x • psi.val.fst.val.snd x)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B]
      fun x => eta t.val * (chi x * inner ℝ (H t x)
        (psi.val.fst.val.snd x)) := by
    filter_upwards [] with x
    rw [inner_smul_right]
  have hJ1 : (∫ x, eta t.val * inner ℝ (H t x)
      (chi x • psi.val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure B) =
      eta t.val * ∫ x, chi x * inner ℝ (H t x)
        (psi.val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure B := by
    rw [integral_congr_ae hJ1Eq, integral_const_mul]
  have hJ2Left : Integrable (fun x => deriv eta t.val *
      (z t x * (chi x * psi.val.fst.val.fst x))) (PParabolic.FunctionSpaces.spatialMeasure B) :=
    hI2.const_mul (deriv eta t.val)
  have hJ2Right : Integrable (fun x => eta t.val * inner ℝ (H t x)
      (psi.val.fst.val.fst x • PParabolic.FunctionSpaces.smoothSpatialGradient chi x)) (PParabolic.FunctionSpaces.spatialMeasure B) :=
    hI3.const_mul (eta t.val)
  have hJ2 : (∫ x, deriv eta t.val * (z t x *
      (chi x * psi.val.fst.val.fst x)) - eta t.val * inner ℝ (H t x)
      (psi.val.fst.val.fst x • PParabolic.FunctionSpaces.smoothSpatialGradient chi x) ∂PParabolic.FunctionSpaces.spatialMeasure B) =
      deriv eta t.val * ∫ x, z t x *
        (chi x * psi.val.fst.val.fst x) ∂PParabolic.FunctionSpaces.spatialMeasure B -
      eta t.val * ∫ x, inner ℝ (H t x)
        (psi.val.fst.val.fst x • PParabolic.FunctionSpaces.smoothSpatialGradient chi x) ∂PParabolic.FunctionSpaces.spatialMeasure B := by
    rw [integral_sub hJ2Left hJ2Right, integral_const_mul, integral_const_mul]
  have hOld := Wiener.Resolutivity.Dirichlet.dd51WeakDerivative_integral_formula p hB chi hchi hchiCompact
    b T eta H z t psi
  rw [hOld, hJ1, hJ2]
  ring

/-- Raw spacetime `L^{p'}` data for the flux and bounded difference yield the
actual time-indexed spatial profiles used by the dual derivative. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd51_spaceTime_profiles {n : ℕ} (p : PParabolic.Exponent)
    {B : Set (PParabolic.Space n)} (hBbounded : Bornology.IsBounded B) (b T : ℝ)
    (Hraw : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n)
    (hHraw : MemLp Hraw p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T))
    (zraw : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (hzraw : AEStronglyMeasurable zraw (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T))
    (M : ℝ)
    (hbound : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T, ‖zraw y‖ ≤ M) :
    ∃ H : PParabolic.FunctionSpaces.Evolution.Time b T → Lp (PParabolic.HilbertVec n) p.dual.q
        (PParabolic.FunctionSpaces.spatialMeasure B),
      ∃ z : PParabolic.FunctionSpaces.Evolution.Time b T → Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B),
        MemLp H p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
        MemLp z p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
          (H t : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B]
            fun x => Hraw (x,t)) ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
          (z t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B]
            fun x => zraw (x,t)) := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure B) :=
    isFiniteMeasure_restrict.mpr hBbounded.measure_lt_top.ne
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T) :=
    inferInstanceAs (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure B).prod
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
  have hzrawLp : MemLp zraw p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T) :=
    MemLp.of_bound hzraw M hbound
  obtain ⟨eH, heH, _⟩ := PParabolic.FunctionSpaces.Internal.Evolution.exists_spaceTimeLp_equiv_iteratedLp
    hBbounded b T (p := p.dual) (E := PParabolic.HilbertVec n)
  obtain ⟨ez, hez, _⟩ := PParabolic.FunctionSpaces.Internal.Evolution.exists_spaceTimeLp_equiv_iteratedLp
    hBbounded b T (p := p.dual) (E := ℝ)
  let Hlp : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T) :=
    hHraw.toLp Hraw
  let zlp : Lp ℝ p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T) :=
    hzrawLp.toLp zraw
  let hprof := eH Hlp
  let zprof := ez zlp
  have hHsections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure B, Hlp (x,t) = Hraw (x,t) := by
    exact Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
        (ν := PParabolic.FunctionSpaces.spatialMeasure B)).quasiMeasurePreserving.ae hHraw.coeFn_toLp)
  have hzsections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure B, zlp (x,t) = zraw (x,t) := by
    exact Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
        (ν := PParabolic.FunctionSpaces.spatialMeasure B)).quasiMeasurePreserving.ae hzrawLp.coeFn_toLp)
  refine ⟨(fun t => hprof t), (fun t => zprof t), ?_, ?_, ?_, ?_⟩
  · exact Lp.memLp hprof
  · exact Lp.memLp zprof
  · filter_upwards [heH Hlp, hHsections] with t h1 h2
    exact h1.trans h2
  · filter_upwards [hez zlp, hzsections] with t h1 h2
    exact h1.trans h2

private noncomputable def dd51PairFluxToDual {n : ℕ} (p : PParabolic.Exponent)
    {B : Set (PParabolic.Space n)}
    (M : PParabolic.FunctionSpaces.SobolevLpPair p B →L[ℝ]
      Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure B)) :
    Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B) →L[ℝ]
      StrongDual ℝ (PParabolic.FunctionSpaces.SobolevLpPair p B) :=
  ((ContinuousLinearMap.compL ℝ (PParabolic.FunctionSpaces.SobolevLpPair p B)
      (Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure B)) ℝ).flip M).comp
    (PParabolic.Analysis.Internal.fluxLpPairing p)

private noncomputable def dd51PairScalarToDual {n : ℕ} (p : PParabolic.Exponent)
    {B : Set (PParabolic.Space n)}
    (M : PParabolic.FunctionSpaces.SobolevLpPair p B →L[ℝ] Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure B)) :
    Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B) →L[ℝ]
      StrongDual ℝ (PParabolic.FunctionSpaces.SobolevLpPair p B) := by
  let : p.dual.q.HolderConjugate p.q := p.holder_conjugate.symm
  let P : Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B) →L[ℝ]
      Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure B) →L[ℝ] ℝ :=
    (innerSL ℝ).lpPairing (PParabolic.FunctionSpaces.spatialMeasure B) p.dual.q p.q
  exact ((ContinuousLinearMap.compL ℝ (PParabolic.FunctionSpaces.SobolevLpPair p B)
      (Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure B)) ℝ).flip M).comp P

private theorem dd51PairFluxToDual_apply {n : ℕ} (p : PParabolic.Exponent)
    {B : Set (PParabolic.Space n)}
    (M : PParabolic.FunctionSpaces.SobolevLpPair p B →L[ℝ]
      Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure B))
    (F : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B))
    (w : PParabolic.FunctionSpaces.SobolevLpPair p B) :
    dd51PairFluxToDual p M F w = PParabolic.Analysis.Internal.fluxLpPairing p F (M w) := rfl

private theorem dd51PairScalarToDual_apply {n : ℕ} (p : PParabolic.Exponent)
    {B : Set (PParabolic.Space n)}
    (M : PParabolic.FunctionSpaces.SobolevLpPair p B →L[ℝ] Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure B))
    (F : Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B)) (w : PParabolic.FunctionSpaces.SobolevLpPair p B) :
    dd51PairScalarToDual p M F w =
      dd51ScalarPairing p F (M w) := by
  let : p.dual.q.HolderConjugate p.q := p.holder_conjugate.symm
  rfl

/-- The weak difference equation tested on smooth spatial functions extends to
the actual zero-trace W¹,p class. Continuity is in the source Sobolev p-product
norm of the value and gradient classes; no L²-density of the mixed graph is
used. -/
private theorem dd51_tensor_equation_ext {n : ℕ} (p : PParabolic.Exponent)
    {B : Set (PParabolic.Space n)} (hB : IsOpen B)
    {b T : ℝ} (theta : ℝ → ℝ)
    (htheta : ContDiff ℝ (⊤ : ℕ∞) theta)
    (hthetaCompact : HasCompactSupport theta)
    (H : PParabolic.FunctionSpaces.Evolution.Time b T →
      Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B))
    (hH : MemLp H p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (z : PParabolic.FunctionSpaces.Evolution.Time b T → Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B))
    (hz : MemLp z p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hsource : ∀ (g : PParabolic.Space n → ℝ)
      (_hg : ContDiff ℝ (⊤ : ℕ∞) g) (_hgc : HasCompactSupport g)
      (_hgs : tsupport g ⊆ B),
      (∫ t, theta t.val *
        (∫ x, inner ℝ (H t x) (PParabolic.FunctionSpaces.smoothSpatialGradient g x)
          ∂PParabolic.FunctionSpaces.spatialMeasure B) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) -
      (∫ t, deriv theta t.val *
        (∫ x, z t x * g x ∂PParabolic.FunctionSpaces.spatialMeasure B)
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) = 0) :
    ∀ w : PParabolic.FunctionSpaces.ZeroTraceClass p hB,
      (∫ t, theta t.val * PParabolic.Analysis.Internal.fluxLpPairing p (H t) w.val.snd
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      (∫ t, deriv theta t.val * dd51ScalarPairing p (z t) w.val.fst
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure B
  let V := PParabolic.FunctionSpaces.SobolevLpPair p B
  let grad : V →L[ℝ] Lp (PParabolic.HilbertVec n) p.q μ :=
    WithLp.sndL p.q ℝ (Lp ℝ p.q μ) (Lp (PParabolic.HilbertVec n) p.q μ)
  let val : V →L[ℝ] Lp ℝ p.q μ :=
    WithLp.fstL p.q ℝ (Lp ℝ p.q μ) (Lp (PParabolic.HilbertVec n) p.q μ)
  let FH := dd51PairFluxToDual p grad
  let Fz := dd51PairScalarToDual p val
  have hthetaReal : MemLp theta ∞ (volume.restrict (Ioo b T)) :=
    (htheta.continuous.memLp_of_hasCompactSupport (p := ∞)
      hthetaCompact).restrict (Ioo b T)
  have hthetaTime : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => theta t.val)
      ∞ (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff).2 hthetaReal
  have hthetaDerivReal : MemLp (deriv theta) ∞ (volume.restrict (Ioo b T)) :=
    ((htheta.continuous_deriv (by norm_num)).memLp_of_hasCompactSupport
      hthetaCompact.deriv).restrict (Ioo b T)
  have hthetaDerivTime : MemLp
      (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => deriv theta t.val)
      ∞ (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff).2 hthetaDerivReal
  let : ENNReal.HolderTriple ∞ p.dual.q p.dual.q :=
    (ENNReal.holderTriple_iff ∞ p.dual.q p.dual.q).2 (by simp)
  have hFH : MemLp (fun t => FH (H t)) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := FH.comp_memLp' hH
  have hFz : MemLp (fun t => Fz (z t)) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := Fz.comp_memLp' hz
  have hFHθ : MemLp (fun t => theta t.val • FH (H t)) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    hFH.smul (p := ∞) (q := p.dual.q) (r := p.dual.q) hthetaTime
  have hFzθ : MemLp (fun t => deriv theta t.val • Fz (z t)) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    hFz.smul (p := ∞) (q := p.dual.q) (r := p.dual.q) hthetaDerivTime
  let R : PParabolic.FunctionSpaces.Evolution.Time b T → StrongDual ℝ V :=
    fun t => theta t.val • FH (H t) - deriv theta t.val • Fz (z t)
  have hR : MemLp R p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    change MemLp (fun t => theta t.val • FH (H t) -
      deriv theta t.val • Fz (z t)) p.dual.q _
    exact hFHθ.sub hFzθ
  have hRi : Integrable R (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    hR.integrable p.dual.q_one_lt.le
  let Λ : StrongDual ℝ V := ∫ t, R t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T
  have hzero (s : PParabolic.FunctionSpaces.SobolevLpPair p B)
      (hs : s ∈ PParabolic.FunctionSpaces.Internal.supportedSmoothPairs p B) : Λ s = 0 := by
    obtain ⟨g, hg, hgc, hgs, hsEq⟩ := hs
    let s' : PParabolic.FunctionSpaces.SobolevLpPair p B := PParabolic.FunctionSpaces.Internal.supportedSmoothPair p B g hg hgc
    have hzero' : Λ s' = 0 := by
      have hgm : MemLp (PParabolic.FunctionSpaces.smoothSpatialGradient g) p.q (PParabolic.FunctionSpaces.spatialMeasure B) :=
        PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p (D := B) hg hgc
      have hvm : MemLp g p.q (PParabolic.FunctionSpaces.spatialMeasure B) :=
        (hg.continuous.memLp_of_hasCompactSupport hgc).restrict B
      have hsgrad : (s'.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[μ]
          PParabolic.FunctionSpaces.smoothSpatialGradient g := hgm.coeFn_toLp
      have hsval : (s'.fst : PParabolic.Space n → ℝ) =ᵐ[μ] g := hvm.coeFn_toLp
      have hF (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
          (FH (H t)) s' = PParabolic.Analysis.Internal.fluxLpPairing p (H t) s'.snd := by
        change dd51PairFluxToDual p grad (H t) s' = _
        simpa [grad] using dd51PairFluxToDual_apply p grad (H t) s'
      have hZ (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
          (Fz (z t)) s' = dd51ScalarPairing p (z t) s'.fst := by
        change dd51PairScalarToDual p val (z t) s' = _
        simpa [val] using dd51PairScalarToDual_apply p val (z t) s'
      have h1base : Integrable (fun t => theta t.val • FH (H t) s')
        (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
        (ContinuousLinearMap.apply ℝ ℝ s').integrable_comp
        (hFHθ.integrable p.dual.q_one_lt.le)
      have h1 : Integrable
        (fun t => theta t.val * PParabolic.Analysis.Internal.fluxLpPairing p (H t) s'.snd)
        (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
        h1base.congr (Filter.Eventually.of_forall fun t => by
        change theta t.val * (FH (H t)) s' = _
        rw [hF])
      have h2base : Integrable (fun t => deriv theta t.val • Fz (z t) s')
        (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
        (ContinuousLinearMap.apply ℝ ℝ s').integrable_comp
        (hFzθ.integrable p.dual.q_one_lt.le)
      have h2 : Integrable
        (fun t => deriv theta t.val * dd51ScalarPairing p (z t) s'.fst)
        (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
        h2base.congr (Filter.Eventually.of_forall fun t => by
        change deriv theta t.val * (Fz (z t)) s' = _
        rw [hZ])
      have hFsp (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
        PParabolic.Analysis.Internal.fluxLpPairing p (H t) s'.snd =
          ∫ x, inner ℝ (H t x) (PParabolic.FunctionSpaces.smoothSpatialGradient g x) ∂μ := by
        rw [PParabolic.Analysis.Internal.fluxLpPairing_apply]
        apply integral_congr_ae
        filter_upwards [hsgrad] with x hx
        rw [hx]
      have hZsp (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
        dd51ScalarPairing p (z t) s'.fst = ∫ x, z t x * g x ∂μ := by
        let : p.dual.q.HolderConjugate p.q := p.holder_conjugate.symm
        rw [dd51ScalarPairing, ContinuousLinearMap.lpPairing_eq_integral]
        apply integral_congr_ae
        filter_upwards [hsval] with x hx
        rw [hx, innerSL_apply_apply]
        simp
        ring
      have htimeF :
        (∫ t, theta t.val * PParabolic.Analysis.Internal.fluxLpPairing p (H t) s'.snd
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        ∫ t, theta t.val * (∫ x, inner ℝ (H t x)
          (PParabolic.FunctionSpaces.smoothSpatialGradient g x) ∂μ) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
        apply integral_congr_ae
        filter_upwards [] with t
        rw [hFsp]
      have htimeZ :
        (∫ t, deriv theta t.val * dd51ScalarPairing p (z t) s'.fst
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        ∫ t, deriv theta t.val * (∫ x, z t x * g x ∂μ)
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
        apply integral_congr_ae
        filter_upwards [] with t
        rw [hZsp]
      have hΛs : Λ s' = ∫ t, R t s' ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T :=
        ContinuousLinearMap.integral_apply hRi s'
      rw [hΛs, integral_congr_ae (Filter.Eventually.of_forall fun t => by
        change theta t.val * (FH (H t)) s' -
          deriv theta t.val * (Fz (z t)) s' = _
        rw [hF, hZ]), integral_sub h1 h2, htimeF, htimeZ]
      simpa using hsource g hg hgc hgs
    exact hsEq ▸ hzero'
  have hclosed : IsClosed {s : PParabolic.FunctionSpaces.SobolevLpPair p B | Λ s = 0} :=
    isClosed_singleton.preimage Λ.continuous
  have hsub : PParabolic.FunctionSpaces.Internal.supportedSmoothPairs p B ⊆ {s : PParabolic.FunctionSpaces.SobolevLpPair p B | Λ s = 0} :=
    fun s hs => hzero s hs
  have hclosure := closure_minimal hsub hclosed
  intro w
  have hwclosure : (w.val : PParabolic.FunctionSpaces.SobolevLpPair p B) ∈ closure (PParabolic.FunctionSpaces.Internal.supportedSmoothPairs p B) :=
    PParabolic.FunctionSpaces.Internal.isZeroTracePair_mem_closure_supportedSmoothPairs p w.property
  have hΛ := hclosure hwclosure
  have hΛint : Λ w.val = ∫ t, R t w.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T :=
    ContinuousLinearMap.integral_apply hRi w.val
  have h1 : Integrable (fun t => theta t.val * PParabolic.Analysis.Internal.fluxLpPairing p (H t) w.val.snd)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    have heval : Integrable (fun t => theta t.val • FH (H t) w.val)
        (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
      (ContinuousLinearMap.apply ℝ ℝ w.val).integrable_comp
        (hFHθ.integrable p.dual.q_one_lt.le)
    exact heval.congr (Filter.Eventually.of_forall fun t => by
      change theta t.val * (FH (H t)) w.val =
        theta t.val * PParabolic.Analysis.Internal.fluxLpPairing p (H t) w.val.snd
      rw [show (FH (H t)) w.val = PParabolic.Analysis.Internal.fluxLpPairing p (H t) w.val.snd by
        change dd51PairFluxToDual p grad (H t) w.val = _
        simpa [grad] using dd51PairFluxToDual_apply p grad (H t) w.val])
  have h2 : Integrable (fun t => deriv theta t.val *
      dd51ScalarPairing p (z t) w.val.fst)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    have heval : Integrable (fun t => deriv theta t.val • Fz (z t) w.val)
        (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
      (ContinuousLinearMap.apply ℝ ℝ w.val).integrable_comp
        (hFzθ.integrable p.dual.q_one_lt.le)
    exact heval.congr (Filter.Eventually.of_forall fun t => by
      change deriv theta t.val * (Fz (z t)) w.val =
        deriv theta t.val * dd51ScalarPairing p (z t) w.val.fst
      rw [show (Fz (z t)) w.val = dd51ScalarPairing p (z t) w.val.fst by
        change dd51PairScalarToDual p val (z t) w.val = _
        simpa [val] using dd51PairScalarToDual_apply p val (z t) w.val])
  have hRpoint (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
      R t w.val = theta t.val * PParabolic.Analysis.Internal.fluxLpPairing p (H t) w.val.snd -
        deriv theta t.val * dd51ScalarPairing p (z t) w.val.fst := by
    change theta t.val * (FH (H t)) w.val -
        deriv theta t.val * (Fz (z t)) w.val = _
    rw [show (FH (H t)) w.val = PParabolic.Analysis.Internal.fluxLpPairing p (H t) w.val.snd by
        change dd51PairFluxToDual p grad (H t) w.val = _
        simpa [grad] using dd51PairFluxToDual_apply p grad (H t) w.val,
      show (Fz (z t)) w.val = dd51ScalarPairing p (z t) w.val.fst by
        change dd51PairScalarToDual p val (z t) w.val = _
        simpa [val] using dd51PairScalarToDual_apply p val (z t) w.val]
  change Λ w.val = 0 at hΛ
  have hΛzero := hΛ
  rw [hΛint, integral_congr_ae (Filter.Eventually.of_forall hRpoint),
    integral_sub h1 h2] at hΛzero
  exact sub_eq_zero.mp hΛzero

private noncomputable def dd51GraphCutoffPair {n : ℕ} (p : PParabolic.Exponent)
    {B : Set (PParabolic.Space n)} (hB : IsOpen B) (chi : PParabolic.Space n → ℝ)
    (hchi : ContDiff ℝ (⊤ : ℕ∞) chi) (hchiCompact : HasCompactSupport chi)
    (psi : PParabolic.MixedGraph p hB) : PParabolic.FunctionSpaces.SobolevLpPair p B :=
  PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair
    ⟨psi.val.fst.val, PParabolic.FunctionSpaces.Internal.zeroTraceGraph_le_sobolevGraph p hB psi.val.fst.property⟩
    chi (hchi.of_le (by norm_num)) hchiCompact

private theorem dd51GraphCutoffPair_action {n : ℕ} (p : PParabolic.Exponent)
    {B : Set (PParabolic.Space n)} (hB : IsOpen B) (chi : PParabolic.Space n → ℝ)
    (hchi : ContDiff ℝ (⊤ : ℕ∞) chi) (hchiCompact : HasCompactSupport chi)
    (psi : PParabolic.MixedGraph p hB) :
    (dd51GraphCutoffPair p hB chi hchi hchiCompact psi).fst =
        (dd51SpatialOperators p hB chi hchi hchiCompact).chiValue psi ∧
    (dd51GraphCutoffPair p hB chi hchi hchiCompact psi).snd =
        (dd51SpatialOperators p hB chi hchi hchiCompact).chiGrad psi +
          (dd51SpatialOperators p hB chi hchi hchiCompact).gradChiValue psi := by
  let psiSob : PParabolic.Sobolev p hB :=
    ⟨psi.val.fst.val, PParabolic.FunctionSpaces.Internal.zeroTraceGraph_le_sobolevGraph p hB psi.val.fst.property⟩
  let cut := PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair psiSob chi
    (hchi.of_le (by norm_num)) hchiCompact
  let O := dd51SpatialOperators p hB chi hchi hchiCompact
  have hGraphValue : psiSob.val.fst = psi.val.fst.val.fst := rfl
  have hGraphGradient : psiSob.val.snd = psi.val.fst.val.snd := rfl
  constructor
  · apply Lp.ext
    filter_upwards [PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair_value_ae psiSob chi
        (hchi.of_le (by norm_num)) hchiCompact,
      dd51SpatialOperators_action p hB chi hchi hchiCompact psi |>.2.1] with x hcut hO
    change cut.fst x = O.chiValue psi x
    calc
      cut.fst x = chi x * psiSob.val.fst x := hcut
      _ = chi x • psi.val.fst.val.fst x := by rw [hGraphValue]; simp [smul_eq_mul]
      _ = O.chiValue psi x := hO.symm
  · apply Lp.ext
    filter_upwards [PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair_gradient_ae psiSob chi
        (hchi.of_le (by norm_num)) hchiCompact,
      dd51SpatialOperators_action p hB chi hchi hchiCompact psi |>.1,
      dd51SpatialOperators_action p hB chi hchi hchiCompact psi |>.2.2,
      Lp.coeFn_add (O.chiGrad psi) (O.gradChiValue psi)] with x hcut hO₁ hO₂ hadd
    change cut.snd x = (O.chiGrad psi + O.gradChiValue psi) x
    calc
      cut.snd x = chi x • psiSob.val.snd x +
          psiSob.val.fst x • PParabolic.FunctionSpaces.smoothSpatialGradient chi x := hcut
      _ = chi x • psi.val.fst.val.snd x +
          psi.val.fst.val.fst x • PParabolic.FunctionSpaces.smoothSpatialGradient chi x := by
            rw [hGraphGradient, hGraphValue]
      _ = O.chiGrad psi x + O.gradChiValue psi x := by
            exact congrArg₂ (fun a b : PParabolic.HilbertVec n => a + b)
              hO₁.symm hO₂.symm
      _ = (O.chiGrad psi + O.gradChiValue psi) x := hadd.symm

/-- Assuming `hTensor`, the smooth-tensor difference equation extends to the weak
identity for all source graph tests, as stated in `sourceA3_parent` for the
fixed cutoff path. -/
private theorem dd51_m3_hweak_from_cut_action {n : ℕ} (p : PParabolic.Exponent)
    {B : Set (PParabolic.Space n)} (hB : IsOpen B)
    {b T : ℝ}
    (chi : PParabolic.Space n → ℝ) (hchi : ContDiff ℝ (⊤ : ℕ∞)
      chi) (hchiCompact : HasCompactSupport chi) (hchiSupport : tsupport chi ⊆ B)
    (eta : ℝ → ℝ) (heta : ContDiff ℝ (⊤ : ℕ∞) eta)
    (hetaSupport : tsupport eta ⊆ Ioo b T)
    (H : PParabolic.FunctionSpaces.Evolution.Time b T → Lp (PParabolic.HilbertVec n) p.dual.q
      (PParabolic.FunctionSpaces.spatialMeasure B))
    (hH : MemLp H p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (z : PParabolic.FunctionSpaces.Evolution.Time b T → Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B))
    (hz : MemLp z p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hTensor : ∀ (g : PParabolic.Space n → ℝ)
      (_hg : ContDiff ℝ (⊤ : ℕ∞) g) (_hgc : HasCompactSupport g)
      (_hgs : tsupport g ⊆ B)
      (theta : ℝ → ℝ) (_htheta : ContDiff ℝ (⊤ : ℕ∞) theta)
      (_hthetaCompact : HasCompactSupport theta)
      (_hthetaSupport : tsupport theta ⊆ Ioo b T),
      (∫ t, theta t.val * (∫ x, inner ℝ (H t x)
          (PParabolic.FunctionSpaces.smoothSpatialGradient g x) ∂PParabolic.FunctionSpaces.spatialMeasure B)
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) -
        (∫ t, deriv theta t.val * (∫ x, z t x * g x ∂PParabolic.FunctionSpaces.spatialMeasure B)
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) = 0)
    (v : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.MixedGraph p hB)
    (hpath : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (v t).val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B]
        fun x => eta t.val * chi x * z t x)
    (f : PParabolic.FunctionSpaces.Evolution.Time b T → StrongDual ℝ (PParabolic.MixedGraph p hB))
    (hf : MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hcutAction : ∀ (t : PParabolic.FunctionSpaces.Evolution.Time b T)
      (psi : PParabolic.MixedGraph p hB),
      f t psi = -(eta t.val * PParabolic.Analysis.Internal.fluxLpPairing p (H t)
          (dd51GraphCutoffPair p hB chi hchi hchiCompact psi).snd) +
        deriv eta t.val * dd51ScalarPairing p (z t)
          (dd51GraphCutoffPair p hB chi hchi hchiCompact psi).fst) :
    ∀ (psi : PParabolic.MixedGraph p hB) (phi : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) phi → HasCompactSupport phi →
      tsupport phi ⊆ Ioo b T →
      (∫ t, f t psi * phi t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        -(∫ t, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hB (v t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hB psi) * deriv phi t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  intro psi phi hphi hphiCompact hphiSupport
  let theta : ℝ → ℝ := fun t => eta t * phi t
  have htheta : ContDiff ℝ (⊤ : ℕ∞) theta := heta.mul hphi
  have hthetaCompact : HasCompactSupport theta := hphiCompact.mul_left
  have hthetaSupport : tsupport theta ⊆ Ioo b T := by
    exact (tsupport_mul_subset_left).trans hetaSupport
  have hsource := fun g hg hgc hgs =>
    hTensor g hg hgc hgs theta htheta hthetaCompact hthetaSupport
  let psiSob : PParabolic.Sobolev p hB :=
    ⟨psi.val.fst.val, PParabolic.FunctionSpaces.Internal.zeroTraceGraph_le_sobolevGraph p hB psi.val.fst.property⟩
  let cut := PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair psiSob chi
    (hchi.of_le (by norm_num)) hchiCompact
  let cutZ : PParabolic.FunctionSpaces.ZeroTraceClass p hB :=
    ⟨cut, PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair_mem_zeroTrace psiSob chi
      (hchi.of_le (by norm_num)) hchiCompact hchiSupport⟩
  let F : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun t =>
    PParabolic.Analysis.Internal.fluxLpPairing p (H t) cut.snd
  let Z : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun t =>
    dd51ScalarPairing p (z t) cut.fst
  have hext := dd51_tensor_equation_ext p hB theta htheta hthetaCompact
    H hH z hz hsource cutZ
  -- The time coefficients are bounded on the source interval.
  have hthetaReal : MemLp theta ∞ (volume.restrict (Ioo b T)) :=
    (htheta.continuous.memLp_of_hasCompactSupport (p := ∞)
      hthetaCompact).restrict (Ioo b T)
  have hthetaTime : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => theta t.val)
      ∞ (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff).2 hthetaReal
  have hthetaDerivReal : MemLp (deriv theta) ∞ (volume.restrict (Ioo b T)) :=
    ((htheta.continuous_deriv (by norm_num)).memLp_of_hasCompactSupport
      hthetaCompact.deriv).restrict (Ioo b T)
  have hthetaDerivTime : MemLp
      (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => deriv theta t.val)
      ∞ (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff).2 hthetaDerivReal
  let V := PParabolic.FunctionSpaces.SobolevLpPair p B
  let val : V →L[ℝ] Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure B) :=
    WithLp.fstL p.q ℝ (Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure B))
      (Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure B))
  let fluxEval : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ cut.snd).comp (PParabolic.Analysis.Internal.fluxLpPairing p)
  let scalarDual := dd51PairScalarToDual p val
  let scalarEval : Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ cut).comp scalarDual
  have hFmem : MemLp F p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    change MemLp (fun t => fluxEval (H t)) p.dual.q _
    exact fluxEval.comp_memLp' hH
  have hZmem : MemLp Z p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    change MemLp (fun t => scalarEval (z t)) p.dual.q _
    exact scalarEval.comp_memLp' hz
  let : ENNReal.HolderTriple ∞ p.dual.q p.dual.q :=
    (ENNReal.holderTriple_iff ∞ p.dual.q p.dual.q).2 (by simp)
  have hAF : MemLp (fun t => theta t.val • F t) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    hFmem.smul (p := ∞) (q := p.dual.q) (r := p.dual.q) hthetaTime
  have hBZ : MemLp (fun t => deriv theta t.val • Z t) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    hZmem.smul (p := ∞) (q := p.dual.q) (r := p.dual.q) hthetaDerivTime
  have hAFint : Integrable (fun t => theta t.val * F t)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    exact (hAF.integrable p.dual.q_one_lt.le).congr
      (Filter.Eventually.of_forall fun t => by rfl)
  have hBZint : Integrable (fun t => deriv theta t.val * Z t)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    exact (hBZ.integrable p.dual.q_one_lt.le).congr
      (Filter.Eventually.of_forall fun t => by rfl)
  have hfEval : MemLp (fun t => f t psi) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    (ContinuousLinearMap.apply ℝ ℝ psi).comp_memLp' hf
  have hphiReal : MemLp phi ∞ (volume.restrict (Ioo b T)) :=
    (hphi.continuous.memLp_of_hasCompactSupport (p := ∞)
      hphiCompact).restrict (Ioo b T)
  have hphiTime : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => phi t.val)
      ∞ (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff).2 hphiReal
  have hfphi : MemLp (fun t => phi t.val • f t psi) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    hfEval.smul (p := ∞) (q := p.dual.q) (r := p.dual.q) hphiTime
  have hleftInt : Integrable (fun t => f t psi * phi t.val)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    exact (hfphi.integrable p.dual.q_one_lt.le).congr
      (Filter.Eventually.of_forall fun t => by
        change phi t.val * f t psi = f t psi * phi t.val
        ring)
  -- Differentiate the fixed product coefficient.
  have hderiv (t : ℝ) : deriv theta t =
      deriv eta t * phi t + eta t * deriv phi t := by
    exact deriv_mul (heta.differentiable (by norm_num) t)
      (hphi.differentiable (by norm_num) t)
  let c : ℝ → ℝ := fun t => deriv eta t * phi t
  let d : ℝ → ℝ := fun t => eta t * deriv phi t
  have hcCont : Continuous c :=
    (heta.continuous_deriv (by norm_num)).mul hphi.continuous
  have hdCont : Continuous d :=
    heta.continuous.mul (hphi.continuous_deriv (by norm_num))
  have hcCompact : HasCompactSupport c := hphiCompact.mul_left
  have hdCompact : HasCompactSupport d := hphiCompact.deriv.mul_left
  have hcReal : MemLp c ∞ (volume.restrict (Ioo b T)) :=
    (hcCont.memLp_of_hasCompactSupport (p := ∞) hcCompact).restrict (Ioo b T)
  have hdReal : MemLp d ∞ (volume.restrict (Ioo b T)) :=
    (hdCont.memLp_of_hasCompactSupport (p := ∞) hdCompact).restrict (Ioo b T)
  have hcTime : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => c t.val)
      ∞ (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff).2 hcReal
  have hdTime : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => d t.val)
      ∞ (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff).2 hdReal
  have hCZ : MemLp (fun t => c t.val • Z t) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    hZmem.smul (p := ∞) (q := p.dual.q) (r := p.dual.q) hcTime
  have hDZ : MemLp (fun t => d t.val • Z t) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    hZmem.smul (p := ∞) (q := p.dual.q) (r := p.dual.q) hdTime
  have hCZint : Integrable (fun t => c t.val * Z t)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    exact (hCZ.integrable p.dual.q_one_lt.le).congr
      (Filter.Eventually.of_forall fun t => by rfl)
  have hDZint : Integrable (fun t => d t.val * Z t)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    exact (hDZ.integrable p.dual.q_one_lt.le).congr
      (Filter.Eventually.of_forall fun t => by rfl)
  have hext' :
      (∫ t, theta t.val * F t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        ∫ t, deriv theta t.val * Z t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
    simpa [F, Z, cutZ] using hext
  have hderivTime (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
      deriv theta t.val = c t.val + d t.val := by
    rw [hderiv]
  have hextSplit :
      (∫ t, theta t.val * F t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        (∫ t, c t.val * Z t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) +
          (∫ t, d t.val * Z t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    calc
      _ = ∫ t, (c t.val + d t.val) * Z t
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
            rw [hext']
            apply integral_congr_ae
            filter_upwards [] with t
            rw [hderivTime]
      _ = (∫ t, c t.val * Z t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) +
          (∫ t, d t.val * Z t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
            calc
              _ = ∫ t, (c t.val * Z t + d t.val * Z t)
                  ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
                    apply integral_congr_ae
                    filter_upwards [] with t
                    ring
              _ = _ := integral_add hCZint hDZint
  have hActionPoint (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
      f t psi * phi t.val =
        -(theta t.val * F t) + c t.val * Z t := by
    rw [hcutAction t psi]
    change (-(eta t.val * PParabolic.Analysis.Internal.fluxLpPairing p (H t) cut.snd) +
        deriv eta t.val * dd51ScalarPairing p (z t) cut.fst) * phi t.val =
      -(eta t.val * phi t.val * PParabolic.Analysis.Internal.fluxLpPairing p (H t) cut.snd) +
        deriv eta t.val * phi t.val * dd51ScalarPairing p (z t) cut.fst
    ring
  have hleftCalc :
      (∫ t, f t psi * phi t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        -(∫ t, theta t.val * F t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) +
          ∫ t, c t.val * Z t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
    calc
      _ = ∫ t, (-(theta t.val * F t) + c t.val * Z t)
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
            apply integral_congr_ae
            exact Filter.Eventually.of_forall hActionPoint
      _ = (∫ t, -(theta t.val * F t)
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) +
          (∫ t, c t.val * Z t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
            integral_add hAFint.neg hCZint
      _ = _ := by rw [integral_neg]
  have hleftFinal :
      (∫ t, f t psi * phi t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        -(∫ t, d t.val * Z t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    rw [hleftCalc, hextSplit]
    ring
  have hcutValue : (cut.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B]
      fun x => chi x * psi.val.fst.val.fst x := by
    simpa [psiSob, cut] using
      (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair_value_ae psiSob chi
        (hchi.of_le (by norm_num)) hchiCompact)
  have hZsp (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
      Z t = ∫ x, z t x * (chi x * psi.val.fst.val.fst x)
        ∂PParabolic.FunctionSpaces.spatialMeasure B := by
    let : p.dual.q.HolderConjugate p.q := p.holder_conjugate.symm
    change dd51ScalarPairing p (z t) cut.fst = _
    rw [dd51ScalarPairing, ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [hcutValue] with x hx
    rw [hx, innerSL_apply_apply]
    simp
    ring
  have hinner : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hB (v t))
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hB psi) = eta t.val * Z t := by
    filter_upwards [hpath] with t ht
    rw [L2.inner_def]
    calc
      (∫ x, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hB (v t) x)
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hB psi x) ∂PParabolic.FunctionSpaces.spatialMeasure B) =
        ∫ x, eta t.val * (z t x * (chi x * psi.val.fst.val.fst x))
          ∂PParabolic.FunctionSpaces.spatialMeasure B := by
            apply integral_congr_ae
            have hpsi : (psi.val.fst.val.fst : PParabolic.Space n → ℝ) =ᵐ[
                PParabolic.FunctionSpaces.spatialMeasure B] psi.val.snd := psi.property
            filter_upwards [ht, hpsi.symm] with x hv hp
            change inner ℝ ((v t).val.snd x) (psi.val.snd x) = _
            rw [hv, hp, Real.inner_apply]
            ring
      _ = eta t.val * Z t := by
            rw [integral_const_mul, hZsp]
  have hrightAE :
      (fun t => inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hB (v t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hB psi) * deriv phi t.val) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure b T]
        fun t => d t.val * Z t := by
    filter_upwards [hinner] with t ht
    dsimp [d]
    rw [ht]
    ring
  have hrightEq :
      (∫ t, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hB (v t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hB psi) * deriv phi t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        ∫ t, d t.val * Z t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T :=
    integral_congr_ae hrightAE
  calc
    (∫ t, f t psi * phi t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      -(∫ t, d t.val * Z t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := hleftFinal
    _ = -(∫ t, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hB (v t))
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hB psi) * deriv phi t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
          congrArg (fun q : ℝ => -q) hrightEq.symm

private theorem dd51_m3_cut_action_of_m2_formula {n : ℕ} (p : PParabolic.Exponent)
    {B : Set (PParabolic.Space n)} (hB : IsOpen B)
    {b T : ℝ}
    (chi : PParabolic.Space n → ℝ) (hchi : ContDiff ℝ (⊤ : ℕ∞) chi)
    (hchiCompact : HasCompactSupport chi) (eta : ℝ → ℝ)
    (H : PParabolic.FunctionSpaces.Evolution.Time b T → Lp (PParabolic.HilbertVec n) p.dual.q
      (PParabolic.FunctionSpaces.spatialMeasure B))
    (z : PParabolic.FunctionSpaces.Evolution.Time b T → Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B))
    (f : PParabolic.FunctionSpaces.Evolution.Time b T → StrongDual ℝ (PParabolic.MixedGraph p hB))
    (hformula : ∀ (t : PParabolic.FunctionSpaces.Evolution.Time b T) (psi : PParabolic.MixedGraph p hB),
      f t psi =
        -(∫ x, eta t.val * inner ℝ (H t x)
            (chi x • psi.val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure B)
        + ∫ x, (deriv eta t.val * (z t x *
            (chi x * psi.val.fst.val.fst x)) -
            eta t.val * inner ℝ (H t x)
              (psi.val.fst.val.fst x • PParabolic.FunctionSpaces.smoothSpatialGradient chi x))
            ∂PParabolic.FunctionSpaces.spatialMeasure B)
    (t : PParabolic.FunctionSpaces.Evolution.Time b T) (psi : PParabolic.MixedGraph p hB) :
      f t psi = -(eta t.val * PParabolic.Analysis.Internal.fluxLpPairing p (H t)
          (dd51GraphCutoffPair p hB chi hchi hchiCompact psi).snd) +
        deriv eta t.val * dd51ScalarPairing p (z t)
          (dd51GraphCutoffPair p hB chi hchi hchiCompact psi).fst := by
  let O := dd51SpatialOperators p hB chi hchi hchiCompact
  let cut := dd51GraphCutoffPair p hB chi hchi hchiCompact psi
  have hcut := dd51GraphCutoffPair_action p hB chi hchi hchiCompact psi
  have hO := dd51SpatialOperators_action p hB chi hchi hchiCompact psi
  have hflux : PParabolic.Analysis.Internal.fluxLpPairing p (H t) cut.snd =
      PParabolic.Analysis.Internal.fluxLpPairing p (H t) (O.chiGrad psi) +
        PParabolic.Analysis.Internal.fluxLpPairing p (H t) (O.gradChiValue psi) := by
    rw [hcut.2]
    exact (PParabolic.Analysis.Internal.fluxLpPairing p (H t)).map_add _ _
  have hI1Base : Integrable (fun x => inner ℝ (H t x)
      (O.chiGrad psi x)) (PParabolic.FunctionSpaces.spatialMeasure B) :=
    PParabolic.Analysis.Internal.integrable_dual_inner p (Lp.memLp (H t)) (Lp.memLp (O.chiGrad psi))
  have hI1Mul : Integrable (fun x => eta t.val *
      inner ℝ (H t x) (O.chiGrad psi x)) (PParabolic.FunctionSpaces.spatialMeasure B) :=
    hI1Base.const_mul (eta t.val)
  have hI1 : Integrable (fun x => eta t.val * inner ℝ (H t x)
      (chi x • psi.val.fst.val.snd x)) (PParabolic.FunctionSpaces.spatialMeasure B) :=
    hI1Mul.congr (by
      filter_upwards [hO.1] with x hx
      exact congrArg (fun w : PParabolic.HilbertVec n =>
        eta t.val * inner ℝ (H t x) w) hx)
  have hI2Base : Integrable (fun x => z t x *
      O.chiValue psi x) (PParabolic.FunctionSpaces.spatialMeasure B) := by
    let : ENNReal.HolderTriple p.dual.q p.q 1 := p.holder_conjugate.symm
    exact (Lp.memLp (z t)).integrable_mul (Lp.memLp (O.chiValue psi))
  have hI2Mul : Integrable (fun x => deriv eta t.val *
      (z t x * O.chiValue psi x)) (PParabolic.FunctionSpaces.spatialMeasure B) :=
    hI2Base.const_mul (deriv eta t.val)
  have hI2 : Integrable (fun x => deriv eta t.val *
      (z t x * (chi x * psi.val.fst.val.fst x))) (PParabolic.FunctionSpaces.spatialMeasure B) :=
    hI2Mul.congr (by
      filter_upwards [hO.2.1] with x hx
      calc
        deriv eta t.val * (z t x * O.chiValue psi x) =
            deriv eta t.val * (z t x * (chi x • psi.val.fst.val.fst x)) :=
          congrArg (fun w : ℝ => deriv eta t.val * (z t x * w)) hx
        _ = deriv eta t.val * (z t x * (chi x * psi.val.fst.val.fst x)) := by
          rfl)
  have hI3Base : Integrable (fun x => inner ℝ (H t x)
      (O.gradChiValue psi x)) (PParabolic.FunctionSpaces.spatialMeasure B) :=
    PParabolic.Analysis.Internal.integrable_dual_inner p (Lp.memLp (H t)) (Lp.memLp (O.gradChiValue psi))
  have hI3Mul : Integrable (fun x => eta t.val *
      inner ℝ (H t x) (O.gradChiValue psi x)) (PParabolic.FunctionSpaces.spatialMeasure B) :=
    hI3Base.const_mul (eta t.val)
  have hI3 : Integrable (fun x => eta t.val * inner ℝ (H t x)
      (psi.val.fst.val.fst x • PParabolic.FunctionSpaces.smoothSpatialGradient chi x))
      (PParabolic.FunctionSpaces.spatialMeasure B) :=
    hI3Mul.congr (by
      filter_upwards [hO.2.2] with x hx
      exact congrArg (fun w : PParabolic.HilbertVec n =>
        eta t.val * inner ℝ (H t x) w) hx)
  have hA : (∫ x, eta t.val * inner ℝ (H t x)
      (chi x • psi.val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure B) =
      eta t.val * PParabolic.Analysis.Internal.fluxLpPairing p (H t) (O.chiGrad psi) := by
    calc
      _ = ∫ x, eta t.val * (chi x * inner ℝ (H t x)
          (psi.val.fst.val.snd x)) ∂PParabolic.FunctionSpaces.spatialMeasure B := by
            apply integral_congr_ae
            filter_upwards [] with x
            rw [inner_smul_right]
      _ = eta t.val * ∫ x, chi x * inner ℝ (H t x)
          (psi.val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure B := integral_const_mul _ _
      _ = _ := congrArg (fun a : ℝ => eta t.val * a)
        (dd51_flux_chiGrad_integral p hB chi hchi hchiCompact (H t) psi).symm
  have hBterm : (∫ x, deriv eta t.val *
      (z t x * (chi x * psi.val.fst.val.fst x)) ∂PParabolic.FunctionSpaces.spatialMeasure B) =
      deriv eta t.val * dd51ScalarPairing p (z t) (O.chiValue psi) := by
    calc
      _ = deriv eta t.val * ∫ x, z t x * (chi x *
          psi.val.fst.val.fst x) ∂PParabolic.FunctionSpaces.spatialMeasure B := integral_const_mul _ _
      _ = _ := congrArg (fun a : ℝ => deriv eta t.val * a)
        (dd51_scalar_chiValue_integral p hB chi hchi hchiCompact (z t) psi).symm
  have hC : (∫ x, eta t.val * inner ℝ (H t x)
      (psi.val.fst.val.fst x • PParabolic.FunctionSpaces.smoothSpatialGradient chi x)
      ∂PParabolic.FunctionSpaces.spatialMeasure B) =
      eta t.val * PParabolic.Analysis.Internal.fluxLpPairing p (H t) (O.gradChiValue psi) := by
    calc
      _ = eta t.val * ∫ x, inner ℝ (H t x)
          (psi.val.fst.val.fst x • PParabolic.FunctionSpaces.smoothSpatialGradient chi x)
          ∂PParabolic.FunctionSpaces.spatialMeasure B := integral_const_mul _ _
      _ = _ := congrArg (fun a : ℝ => eta t.val * a)
        (dd51_flux_gradChi_integral p hB chi hchi hchiCompact (H t) psi).symm
  have hsecond : (∫ x, (deriv eta t.val * (z t x *
      (chi x * psi.val.fst.val.fst x)) - eta t.val * inner ℝ (H t x)
      (psi.val.fst.val.fst x • PParabolic.FunctionSpaces.smoothSpatialGradient chi x))
      ∂PParabolic.FunctionSpaces.spatialMeasure B) =
      deriv eta t.val * dd51ScalarPairing p (z t) (O.chiValue psi) -
        eta t.val * PParabolic.Analysis.Internal.fluxLpPairing p (H t) (O.gradChiValue psi) := by
    calc
      _ = (∫ x, deriv eta t.val * (z t x *
          (chi x * psi.val.fst.val.fst x)) ∂PParabolic.FunctionSpaces.spatialMeasure B) -
          ∫ x, eta t.val * inner ℝ (H t x)
            (psi.val.fst.val.fst x • PParabolic.FunctionSpaces.smoothSpatialGradient chi x)
            ∂PParabolic.FunctionSpaces.spatialMeasure B := integral_sub hI2 hI3
      _ = _ := congrArg₂ (fun a b : ℝ => a - b) hBterm hC
  have hoperator : f t psi =
      -(eta t.val * PParabolic.Analysis.Internal.fluxLpPairing p (H t) (O.chiGrad psi)) +
        deriv eta t.val * dd51ScalarPairing p (z t) (O.chiValue psi) -
        eta t.val * PParabolic.Analysis.Internal.fluxLpPairing p (H t) (O.gradChiValue psi) := by
    calc
      _ = -(∫ x, eta t.val * inner ℝ (H t x)
          (chi x • psi.val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure B) +
          ∫ x, (deriv eta t.val * (z t x *
            (chi x * psi.val.fst.val.fst x)) -
            eta t.val * inner ℝ (H t x)
              (psi.val.fst.val.fst x • PParabolic.FunctionSpaces.smoothSpatialGradient chi x))
            ∂PParabolic.FunctionSpaces.spatialMeasure B := hformula t psi
      _ = -(eta t.val * PParabolic.Analysis.Internal.fluxLpPairing p (H t) (O.chiGrad psi)) +
          (deriv eta t.val * dd51ScalarPairing p (z t) (O.chiValue psi) -
            eta t.val * PParabolic.Analysis.Internal.fluxLpPairing p (H t) (O.gradChiValue psi)) :=
          congrArg₂ (fun a b : ℝ => -a + b) hA hsecond
      _ = _ := by ring
  calc
    f t psi =
        -(eta t.val * PParabolic.Analysis.Internal.fluxLpPairing p (H t) (O.chiGrad psi)) +
          deriv eta t.val * dd51ScalarPairing p (z t) (O.chiValue psi) -
          eta t.val * PParabolic.Analysis.Internal.fluxLpPairing p (H t) (O.gradChiValue psi) := hoperator
    _ = -(eta t.val * (PParabolic.Analysis.Internal.fluxLpPairing p (H t) (O.chiGrad psi) +
          PParabolic.Analysis.Internal.fluxLpPairing p (H t) (O.gradChiValue psi))) +
          deriv eta t.val * dd51ScalarPairing p (z t) (O.chiValue psi) := by ring
    _ = -(eta t.val * PParabolic.Analysis.Internal.fluxLpPairing p (H t) cut.snd) +
          deriv eta t.val * dd51ScalarPairing p (z t) cut.fst := by
        rw [← hflux, ← hcut.1]

/-- Assuming `hTensor` gives the weak difference equation for smooth space-time
tensor tests, the cutoff derivative satisfies the graph-dual weak identity in
`sourceA3_parent`; density extends it to all mixed-graph tests. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd51_m3_sourceA3_weak {n : ℕ} (p : PParabolic.Exponent)
    {B : Set (PParabolic.Space n)} (hB : IsOpen B)
    {b T : ℝ}
    (chi : PParabolic.Space n → ℝ) (hchi : ContDiff ℝ (⊤ : ℕ∞) chi)
    (hchiCompact : HasCompactSupport chi) (hchiSupport : tsupport chi ⊆ B)
    (eta : ℝ → ℝ) (heta : ContDiff ℝ (⊤ : ℕ∞) eta)
    (hetaSupport : tsupport eta ⊆ Ioo b T)
    (H : PParabolic.FunctionSpaces.Evolution.Time b T → Lp (PParabolic.HilbertVec n) p.dual.q
      (PParabolic.FunctionSpaces.spatialMeasure B))
    (hH : MemLp H p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (z : PParabolic.FunctionSpaces.Evolution.Time b T → Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B))
    (hz : MemLp z p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hTensor : ∀ (g : PParabolic.Space n → ℝ)
      (_hg : ContDiff ℝ (⊤ : ℕ∞) g) (_hgc : HasCompactSupport g)
      (_hgs : tsupport g ⊆ B)
      (theta : ℝ → ℝ) (_htheta : ContDiff ℝ (⊤ : ℕ∞) theta)
      (_hthetaCompact : HasCompactSupport theta)
      (_hthetaSupport : tsupport theta ⊆ Ioo b T),
      (∫ t, theta t.val * (∫ x, inner ℝ (H t x)
          (PParabolic.FunctionSpaces.smoothSpatialGradient g x) ∂PParabolic.FunctionSpaces.spatialMeasure B)
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) -
        (∫ t, deriv theta t.val * (∫ x, z t x * g x ∂PParabolic.FunctionSpaces.spatialMeasure B)
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) = 0)
    (v : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.MixedGraph p hB)
    (hpath : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (v t).val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B]
        fun x => eta t.val * chi x * z t x)
    (f : PParabolic.FunctionSpaces.Evolution.Time b T → StrongDual ℝ (PParabolic.MixedGraph p hB))
    (hf : MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hfFormula : ∀ (t : PParabolic.FunctionSpaces.Evolution.Time b T) (psi : PParabolic.MixedGraph p hB),
        f t psi =
          -(∫ x, eta t.val * inner ℝ (H t x)
              (chi x • psi.val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure B)
          + ∫ x, (deriv eta t.val * (z t x *
              (chi x * psi.val.fst.val.fst x)) -
              eta t.val * inner ℝ (H t x)
                (psi.val.fst.val.fst x • PParabolic.FunctionSpaces.smoothSpatialGradient chi x))
              ∂PParabolic.FunctionSpaces.spatialMeasure B) :
    ∀ (psi : PParabolic.MixedGraph p hB) (phi : ℝ → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) phi → HasCompactSupport phi →
        tsupport phi ⊆ Ioo b T →
        (∫ t, f t psi * phi t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
          -(∫ t, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hB (v t))
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hB psi) * deriv phi t.val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  intro psi phi hphi hphiCompact hphiSupport
  have hcutAction (t : PParabolic.FunctionSpaces.Evolution.Time b T) (psi : PParabolic.MixedGraph p hB) :=
    Wiener.Resolutivity.Dirichlet.dd51_m3_cut_action_of_m2_formula p hB chi hchi hchiCompact eta H z f
      hfFormula t psi
  exact Wiener.Resolutivity.Dirichlet.dd51_m3_hweak_from_cut_action p hB chi hchi hchiCompact hchiSupport
    eta heta hetaSupport H hH z hz hTensor v hpath f hf hcutAction
    psi phi hphi hphiCompact hphiSupport

end Wiener.Resolutivity.Dirichlet
end
