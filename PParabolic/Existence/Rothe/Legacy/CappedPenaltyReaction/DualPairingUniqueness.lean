/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Existence.Rothe.Legacy.BoundedResidualDual
public import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.DualPairingDifference
import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.ProductAndPairing
import PParabolic.Analysis.LpSections
import PParabolic.FunctionSpaces.TimeDependent.ProductLpFubini
import Mathlib.MeasureTheory.Integral.Bochner.Basic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section

open MeasureTheory Filter
open scoped ENNReal

noncomputable section

namespace Wiener.Resolutivity.Obstacle

local instance _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6_dual_holder (p : PParabolic.Exponent) :
    ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm

private theorem sourceA6_scalarLpPairing_bound {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {q r : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ r)]
    [ENNReal.HolderConjugate q r] (f : Lp ℝ q μ) (g : Lp ℝ r μ) :
    ‖(ContinuousLinearMap.mul ℝ ℝ).lpPairing μ q r f g‖ ≤ ‖f‖ * ‖g‖ := by
  let H := (ContinuousLinearMap.mul ℝ ℝ).holderL μ q r 1
  have hH : ‖H‖ ≤ 1 := by
    dsimp [H]
    calc
      _ ≤ ‖ContinuousLinearMap.mul ℝ ℝ‖ := ContinuousLinearMap.norm_holderL_le _
      _ ≤ 1 := ContinuousLinearMap.opNorm_mul_le ℝ ℝ
  have hEval : ‖H f g‖ ≤ ‖f‖ * ‖g‖ := by
    calc
      ‖H f g‖ ≤ ‖H f‖ * ‖g‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖H‖ * ‖f‖) * ‖g‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm H f) (norm_nonneg _)
      _ ≤ (1 * ‖f‖) * ‖g‖ := by
        apply mul_le_mul_of_nonneg_right
        · exact mul_le_mul_of_nonneg_right hH (norm_nonneg _)
        · exact norm_nonneg _
      _ = ‖f‖ * ‖g‖ := by ring
  change ‖(MeasureTheory.L1.integralCLM' ℝ) (H f g)‖ ≤ ‖f‖ * ‖g‖
  calc
    _ ≤ ‖MeasureTheory.L1.integralCLM' ℝ‖ * ‖H f g‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ‖H f g‖ :=
      mul_le_mul_of_nonneg_right
        (by simpa only [MeasureTheory.L1.integralCLM] using
          MeasureTheory.L1.norm_Integral_le_one)
        (norm_nonneg _)
    _ ≤ 1 * (‖f‖ * ‖g‖) := mul_le_mul_of_nonneg_left hEval (by norm_num)
    _ = _ := by ring

private theorem sourceProductLp_sections {α β E : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [NormedAddCommGroup E] {μ : Measure α} {ν : Measure β}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [SecondCountableTopology E]
    [IsSeparable μ] (p : PParabolic.Exponent) (f : Lp E p.q (μ.prod ν)) :
    ∃ r : Lp (Lp E p.q μ) p.q ν,
      ∀ᵐ t ∂ν, (r t : α → E) =ᵐ[μ] fun x => f (x, t) :=
  PParabolic.FunctionSpaces.Internal.exists_iteratedLp_sections p f

private theorem sourceMixedGraph_value_norm_le {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (v : PParabolic.MixedGraph p hD) :
    ‖v.val.fst.val.fst‖ ≤ ‖v‖ := by
  calc
    ‖v.val.fst.val.fst‖ ≤ ‖v.val.fst‖ := WithLp.norm_fst_le _ _
    _ ≤ ‖v.val.fst‖ + ‖v.val.snd‖ := le_add_of_nonneg_right (norm_nonneg _)
    _ = ‖v‖ := by rw [PParabolic.FunctionSpaces.Internal.sourceMixedGraph_norm]

private theorem sourceA6_timeDual_norm_le_of_iterated {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (T : ℝ)
    (g : Lp ℝ ∞ ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T)))
    (G : PParabolic.FunctionSpaces.Internal.sourceTimeDual p hD T) (r : Lp (Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D))
      p.dual.q (PParabolic.FunctionSpaces.timeMeasure T))
    (hpair : PParabolic.Existence.Internal.sourceA6ResidualPairing p hD T g G)
    (hsection : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure T,
      (r t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => g (x, t)) :
    ‖G‖ ≤ ‖r‖ := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure D
  let ν := PParabolic.FunctionSpaces.timeMeasure T
  have htime : ∀ᵐ t ∂ν, ‖G t‖ ≤ ‖r t‖ := by
    filter_upwards [hpair, hsection] with t hpairt hrt
    have hbound := @ContinuousLinearMap.opNorm_le_bound ℝ ℝ
      (PParabolic.MixedGraph p hD) ℝ
      (inferInstance : SeminormedAddCommGroup (PParabolic.MixedGraph p hD))
      (inferInstance : SeminormedAddCommGroup ℝ)
      (inferInstance : NontriviallyNormedField ℝ)
      (inferInstance : NontriviallyNormedField ℝ)
      (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD)
      (inferInstance : NormedSpace ℝ ℝ) (RingHom.id ℝ) (G t) ‖r t‖
      (norm_nonneg (r t))
    apply hbound
    intro v
    let value : Lp ℝ p.q μ := v.val.fst.val.fst
    have hvalue : (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v : PParabolic.Space n → ℝ) =ᵐ[μ]
        (value : PParabolic.Space n → ℝ) := by
      change (v.val.snd : PParabolic.Space n → ℝ) =ᵐ[μ]
        (v.val.fst.val.fst : PParabolic.Space n → ℝ)
      have hv : (v.val.fst.val.fst : PParabolic.Space n → ℝ) =ᵐ[μ]
          (v.val.snd : PParabolic.Space n → ℝ) := v.property
      exact hv.symm
    have hIntegrand : (fun x => g (x, t) *
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v : PParabolic.Space n → ℝ) x) =ᵐ[μ]
        (fun x => (r t : PParabolic.Space n → ℝ) x * (value : PParabolic.Space n → ℝ) x) := by
      filter_upwards [hrt, hvalue] with x hxg hxv
      rw [hxg, hxv]
    calc
      ‖G t v‖ = ‖∫ x, g (x, t) *
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v : PParabolic.Space n → ℝ) x ∂μ‖ := by rw [hpairt v]
      _ = ‖(ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p.dual.q p.q (r t) value‖ := by
        congr 1
        rw [ContinuousLinearMap.lpPairing_eq_integral]
        exact integral_congr_ae hIntegrand
      _ ≤ ‖r t‖ * ‖value‖ := sourceA6_scalarLpPairing_bound (r t) value
      _ ≤ ‖r t‖ * ‖v‖ :=
        mul_le_mul_of_nonneg_left (sourceMixedGraph_value_norm_le p hD v)
          (norm_nonneg _)
  exact (Lp.norm_le_norm_of_ae_le htime).trans_eq (by rfl)

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6_dual_norm_le_lp {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) (T : ℝ)
    (_hT : 0 < T)
    (g : Lp ℝ ∞ ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T)))
    (G : PParabolic.FunctionSpaces.Internal.sourceTimeDual p hD T)
    (hpair : PParabolic.Existence.Internal.sourceA6ResidualPairing p hD T g G)
    (gLp : Lp ℝ p.dual.q ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T)))
    (hrep : (gLp : PParabolic.Space n × ℝ → ℝ) =ᵐ[(PParabolic.FunctionSpaces.spatialMeasure D).prod
      (PParabolic.FunctionSpaces.timeMeasure T)] (g : PParabolic.Space n × ℝ → ℝ)) :
    ‖G‖ ≤ ‖gLp‖ := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure D
  let ν := PParabolic.FunctionSpaces.timeMeasure T
  have hμfin : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (hDb.measure_lt_top (μ := volume)).ne
  have hνfin : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hSep : IsSeparable μ := inferInstance
  have hsectionExists : ∃ r : Lp (Lp ℝ p.dual.q μ) p.dual.q ν,
      ∀ᵐ t ∂ν, (r t : PParabolic.Space n → ℝ) =ᵐ[μ] fun x => gLp (x, t) :=
    @Wiener.Resolutivity.Obstacle.sourceProductLp_sections (PParabolic.Space n) ℝ ℝ
      (inferInstance : MeasurableSpace (PParabolic.Space n))
      (inferInstance : MeasurableSpace ℝ)
      (inferInstance : NormedAddCommGroup ℝ) μ ν hμfin hνfin
      (inferInstance : SecondCountableTopology ℝ) hSep p.dual gLp
  obtain ⟨r, hsections⟩ := hsectionExists
  have hrepSections : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ,
      gLp (x, t) = g (x, t) :=
    Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae hrep)
  have hsection : ∀ᵐ t ∂ν,
      (r t : PParabolic.Space n → ℝ) =ᵐ[μ] fun x => g (x, t) := by
    filter_upwards [hsections, hrepSections] with t he hr
    filter_upwards [he, hr] with x hxg hxrep
    exact hxg.trans hxrep
  calc
    ‖G‖ ≤ ‖r‖ := Wiener.Resolutivity.Obstacle.sourceA6_timeDual_norm_le_of_iterated p hD T
      g G r hpair hsection
    _ = ‖gLp‖ := PParabolic.FunctionSpaces.Internal.norm_eq_of_lp_sections p.dual gLp r hsections



/-- The first Sobolev-value component of the source mixed graph, viewed in `Lp`. -/
private theorem sourceProductLp_equiv_with_inverse {α β E : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup E]
    {μ : Measure α} {ν : Measure β} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [IsSeparable μ] (p : PParabolic.Exponent) :
    ∃ e : Lp E p.q (μ.prod ν) ≃ₗᵢ[ℝ] Lp (Lp E p.q μ) p.q ν,
      (∀ f, ∀ᵐ t ∂ν, (e f t : α → E) =ᵐ[μ] fun x => f (x, t)) ∧
      (∀ g, ∀ᵐ t ∂ν, (g t : α → E) =ᵐ[μ] fun x => e.symm g (x, t)) :=
  PParabolic.FunctionSpaces.Internal.exists_productLp_equiv_iteratedLp_with_inverse p

/-- A product-space representative of the source time-space value. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimePValue_exists {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (T : ℝ) (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T) :
    ∃ f : Lp ℝ p.q ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T)),
      ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        f (x, t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD (u t) x := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure D
  let ν := PParabolic.FunctionSpaces.timeMeasure T
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (hDb.measure_lt_top (μ := volume)).ne
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hμfin : IsFiniteMeasure μ := inferInstance
  have hνfin : IsFiniteMeasure ν := inferInstance
  have hSep : IsSeparable μ := inferInstance
  let j := PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD
  let r : Lp (Lp ℝ p.q μ) p.q ν := j.compLpL p.q ν u
  have hEquiv : ∃ e : Lp ℝ p.q (μ.prod ν) ≃ₗᵢ[ℝ]
      Lp (Lp ℝ p.q μ) p.q ν,
      (∀ f, ∀ᵐ t ∂ν, (e f t : PParabolic.Space n → ℝ) =ᵐ[μ] fun x => f (x, t)) ∧
      (∀ g, ∀ᵐ t ∂ν, (g t : PParabolic.Space n → ℝ) =ᵐ[μ] fun x => e.symm g (x, t)) :=
    @Wiener.Resolutivity.Obstacle.sourceProductLp_equiv_with_inverse
      (PParabolic.Space n) ℝ ℝ (inferInstance : MeasurableSpace (PParabolic.Space n))
      (inferInstance : MeasurableSpace ℝ) (inferInstance : NormedAddCommGroup ℝ)
      μ ν hμfin hνfin (inferInstance : NormedSpace ℝ ℝ)
      (inferInstance : FiniteDimensional ℝ ℝ) hSep p
  obtain ⟨e, _, hinverse⟩ := hEquiv
  let f : Lp ℝ p.q (μ.prod ν) := e.symm r
  have hsection : ∀ᵐ t ∂ν, (fun x => f (x, t)) =ᵐ[μ]
      fun x => j (u t) x := by
    filter_upwards [hinverse r, j.coeFn_compLpL u] with t hsec hr
    have hr' : (r t : PParabolic.Space n → ℝ) =ᵐ[μ] (j (u t) : PParabolic.Space n → ℝ) :=
      Filter.EventuallyEq.of_eq
        (congrArg (fun q : Lp ℝ p.q μ => (q : PParabolic.Space n → ℝ)) hr)
    exact hsec.symm.trans hr'
  refine ⟨f, ?_⟩
  filter_upwards [hsection] with t ht
  filter_upwards [ht] with x hx
  exact hx


/-- If `G` and `H` both satisfy the residual-pairing identity for the same
bounded output (`hG` and `hH`), then `G = H`. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6_pairing_unique {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (T : ℝ) (hT : 0 < T)
    (g : Lp ℝ ∞ ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T)))
    (G H : PParabolic.FunctionSpaces.Internal.sourceTimeDual p hD T)
    (hG : PParabolic.Existence.Internal.sourceA6ResidualPairing p hD T g G)
    (hH : PParabolic.Existence.Internal.sourceA6ResidualPairing p hD T g H) : G = H :=
  PParabolic.Existence.Internal.source_A6_representatives_unique p hD hDb T hT g g G H
    EventuallyEq.rfl hG hH


end Wiener.Resolutivity.Obstacle

end
