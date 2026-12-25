/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
public import PParabolic.FunctionSpaces.Sobolev.ZeroTraceTruncation
import PParabolic.Analysis.PositivePartEnergy
import PParabolic.FunctionSpaces.Sobolev.SobolevTruncation
import PParabolic.FunctionSpaces.Sobolev.Replacement.Order.FullTruncation
import PParabolic.FunctionSpaces.ParabolicSobolev.Graph
namespace Wiener
end Wiener


/-! Positive parts and lattice operations in the mixed source space. -/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

noncomputable section
namespace Wiener

/-- The zero-trace positive part belongs to the mixed graph, with its literal
value and gradient classes and the source graph-norm contraction. -/
private theorem source_A5_positivePart_classes {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (z : PParabolic.MixedGraph p hD) :
    ∃ w : PParabolic.MixedGraph p hD,
      (w.val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => max (z.val.snd x) 0) ∧
      (w.val.fst.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => max (z.val.snd x) 0) ∧
      (w.val.fst.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        PParabolic.FunctionSpaces.SobolevTruncation.levelGradient 0 (z.val.fst.val.fst : PParabolic.Space n → ℝ)
          (z.val.fst.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) := by
  let e := PParabolic.FunctionSpaces.Internal.sourceMixedGraphToEnergy p hD z
  obtain ⟨u, huv, hug⟩ := e.represents
  obtain ⟨uPlus, huPlus, hgPlus⟩ := PParabolic.FunctionSpaces.Internal.exists_w10p_positivePart p u (c := 0) le_rfl
  have hcommon : (z.val.fst.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] z.val.snd := by
    exact z.property
  have huval : (z.val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      u.toW1pFunction.toFun := by
    change (e.value : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] _ at huv
    simpa [e, PParabolic.FunctionSpaces.Internal.sourceMixedGraphToEnergy] using huv
  have hscalar : (z.val.fst.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      u.toW1pFunction.toFun := hcommon.trans huval
  have hvalue : (z.val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      u.toW1pFunction.toFun := huval
  have huPlus' : uPlus.toW1pFunction.toFun =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => max (u.toW1pFunction.toFun x) 0 := by
    filter_upwards [] with x
    simpa only [sub_zero] using congrFun huPlus x
  have hposRaw : (uPlus.toW1pFunction.toFun : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => max (z.val.snd x) 0 := by
    filter_upwards [huPlus', hvalue] with x hu hv
    exact hu.trans (congrArg (fun r : ℝ => max r 0) hv.symm)
  have hposL2 : MemLp (fun x => max (z.val.snd x) 0) 2 (PParabolic.FunctionSpaces.spatialMeasure D) := by
    have hm : (fun x => (Lp.posPart z.val.snd : PParabolic.Space n → ℝ) x) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => max (z.val.snd x) 0 := by
      filter_upwards [Lp.coeFn_posPart z.val.snd] with x hx
      simpa using hx
    exact (memLp_congr_ae hm).mp (Lp.memLp (Lp.posPart z.val.snd))
  have huPlusL2 : MemLp uPlus.toW1pFunction.toFun 2 (PParabolic.FunctionSpaces.spatialMeasure D) :=
    (memLp_congr_ae hposRaw).mpr hposL2
  let ePlus := PParabolic.FunctionSpaces.EnergySpace.ofWitness p uPlus huPlusL2
  let wPlus := PParabolic.FunctionSpaces.Internal.energyToSourceMixedGraph p hD ePlus
  have hwPlusValue : (wPlus.val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => max (z.val.snd x) 0 := by
    change (ePlus.value : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] _
    exact (PParabolic.FunctionSpaces.EnergySpace.value_ofWitness p uPlus huPlusL2).trans hposRaw
  have hwPlusScalar : (wPlus.val.fst.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => max (z.val.snd x) 0 := by
    change ((ePlus.toZeroTraceClass p hD).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] _
    exact (PParabolic.FunctionSpaces.EnergySpace.toZeroTraceClass_value_ae p hD ePlus).trans
      ((PParabolic.FunctionSpaces.EnergySpace.value_ofWitness p uPlus huPlusL2).trans hposRaw)
  have hwPlusGradient : (wPlus.val.fst.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      PParabolic.FunctionSpaces.SobolevTruncation.levelGradient 0 (z.val.fst.val.fst : PParabolic.Space n → ℝ)
        (z.val.fst.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) := by
    have hraw : (fun x => PParabolic.HilbertVec.ofVec (uPlus.toW1pFunction.grad x)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        PParabolic.FunctionSpaces.SobolevTruncation.levelGradient 0 (z.val.fst.val.fst : PParabolic.Space n → ℝ)
          (z.val.fst.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) := by
      filter_upwards [hscalar, hug] with x hs hg
      have hvec : uPlus.toW1pFunction.grad x =
          fun i => if 0 < z.val.fst.val.fst x then (z.val.fst.val.snd x) i else 0 := by
        funext i
        have hgcoord : (z.val.fst.val.snd x) i = u.toW1pFunction.grad x i := by
          change (PParabolic.HilbertVec.toVec (e.gradient x)) i = u.toW1pFunction.grad x i
          rw [hg]
        rw [congrFun (congrFun hgPlus x) i, hs, hgcoord]
      change PParabolic.HilbertVec.ofVec (uPlus.toW1pFunction.grad x) = _
      rw [hvec]
      ext i
      by_cases hx : 0 < z.val.fst.val.fst x
      · simp [PParabolic.FunctionSpaces.SobolevTruncation.levelGradient, hx]
      · simp [PParabolic.FunctionSpaces.SobolevTruncation.levelGradient, hx]
    change (ePlus.gradient : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] _
    exact (PParabolic.FunctionSpaces.EnergySpace.gradient_ofWitness p uPlus huPlusL2).trans hraw
  exact ⟨wPlus, hwPlusValue, hwPlusScalar, hwPlusGradient⟩

private theorem source_A5_positivePart_norm {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (z w : PParabolic.MixedGraph p hD)
    (hwValue : (w.val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => max (z.val.snd x) 0)
    (hwScalar : (w.val.fst.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => max (z.val.snd x) 0)
    (hwGradient : (w.val.fst.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      PParabolic.FunctionSpaces.SobolevTruncation.levelGradient 0 (z.val.fst.val.fst : PParabolic.Space n → ℝ)
        (z.val.fst.val.snd : PParabolic.Space n → PParabolic.HilbertVec n)) :
    ‖w‖ ≤ ‖z‖ := by
  have hcommon : (z.val.fst.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] z.val.snd := z.property
  have hscalarPos : w.val.fst.val.fst = Lp.posPart z.val.fst.val.fst := by
    apply Lp.ext
    filter_upwards [hwScalar, hcommon, Lp.coeFn_posPart z.val.fst.val.fst]
      with x hw hc hp
    calc
      w.val.fst.val.fst x = max (z.val.snd x) 0 := hw
      _ = max (z.val.fst.val.fst x) 0 := by rw [← hc]
      _ = Lp.posPart z.val.fst.val.fst x := hp.symm
  have hvalNorm : ‖w.val.fst.val.fst‖ ≤ ‖z.val.fst.val.fst‖ := by
    calc
      ‖w.val.fst.val.fst‖ = ‖Lp.posPart z.val.fst.val.fst‖ := congrArg norm hscalarPos
      _ ≤ ‖z.val.fst.val.fst‖ := by
        change ‖LipschitzWith.compLp MeasureTheory.Lp.lipschitzWith_pos_part
          (max_eq_right le_rfl) z.val.fst.val.fst‖ ≤ ‖z.val.fst.val.fst‖
        simpa using LipschitzWith.norm_compLp_le MeasureTheory.Lp.lipschitzWith_pos_part
          (max_eq_right le_rfl) z.val.fst.val.fst
  have hgradNorm : ‖w.val.fst.val.snd‖ ≤ ‖z.val.fst.val.snd‖ := by
    change (eLpNorm (w.val.fst.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) p.q
        (PParabolic.FunctionSpaces.spatialMeasure D)).toReal ≤
      (eLpNorm (z.val.fst.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) p.q
        (PParabolic.FunctionSpaces.spatialMeasure D)).toReal
    apply ENNReal.toReal_mono (Lp.eLpNorm_ne_top z.val.fst.val.snd)
    calc
      eLpNorm (w.val.fst.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D) =
        eLpNorm (PParabolic.FunctionSpaces.SobolevTruncation.levelGradient 0
          (z.val.fst.val.fst : PParabolic.Space n → ℝ) (z.val.fst.val.snd : PParabolic.Space n → PParabolic.HilbertVec n))
          p.q (PParabolic.FunctionSpaces.spatialMeasure D) := eLpNorm_congr_ae (p := p.q) hwGradient
      _ ≤ eLpNorm (z.val.fst.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) p.q
          (PParabolic.FunctionSpaces.spatialMeasure D) :=
        PParabolic.FunctionSpaces.Internal.SobolevTruncation.eLpNorm_levelGradient_le 0
          (z.val.fst.val.fst : PParabolic.Space n → ℝ) (z.val.fst.val.snd : PParabolic.Space n → PParabolic.HilbertVec n)
          (Lp.aestronglyMeasurable z.val.fst.val.fst) (Lp.aestronglyMeasurable z.val.fst.val.snd)
  have hzeroNorm : ‖w.val.fst‖ ≤ ‖z.val.fst‖ := by
    rw [PParabolic.FunctionSpaces.ZeroTraceClass.norm_eq p hD, PParabolic.FunctionSpaces.ZeroTraceClass.norm_eq p hD]
    exact Real.rpow_le_rpow
      (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
        (Real.rpow_nonneg (norm_nonneg _) _))
      (add_le_add (Real.rpow_le_rpow (norm_nonneg _) hvalNorm p.pos.le)
        (Real.rpow_le_rpow (norm_nonneg _) hgradNorm p.pos.le))
      (one_div_nonneg.mpr p.pos.le)
  have hHPos : w.val.snd = Lp.posPart z.val.snd := by
    apply Lp.ext
    filter_upwards [hwValue, Lp.coeFn_posPart z.val.snd] with x hw hp
    exact hw.trans hp.symm
  have hHNorm : ‖w.val.snd‖ ≤ ‖z.val.snd‖ := by
    calc
      ‖w.val.snd‖ = ‖Lp.posPart z.val.snd‖ := congrArg norm hHPos
      _ ≤ ‖z.val.snd‖ := by
        change ‖LipschitzWith.compLp MeasureTheory.Lp.lipschitzWith_pos_part
          (max_eq_right le_rfl) z.val.snd‖ ≤ ‖z.val.snd‖
        simpa using LipschitzWith.norm_compLp_le MeasureTheory.Lp.lipschitzWith_pos_part
          (max_eq_right le_rfl) z.val.snd
  rw [PParabolic.FunctionSpaces.Internal.sourceMixedGraph_norm p hD, PParabolic.FunctionSpaces.Internal.sourceMixedGraph_norm p hD]
  exact add_le_add hzeroNorm hHNorm

/-- The zero-trace positive part belongs to the mixed graph, with its literal
value and gradient classes and the source graph-norm contraction. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.source_A5_positivePart_existsUnique {n : ℕ} (_hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (z : PParabolic.MixedGraph p hD) :
    ∃! w : PParabolic.MixedGraph p hD,
      (w.val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => max (z.val.snd x) 0) ∧
      (w.val.fst.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => max (z.val.snd x) 0) ∧
      (w.val.fst.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        PParabolic.FunctionSpaces.SobolevTruncation.levelGradient 0 (z.val.fst.val.fst : PParabolic.Space n → ℝ)
          (z.val.fst.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) ∧
      ‖w‖ ≤ ‖z‖ := by
  obtain ⟨w, hwValue, hwScalar, hwGradient⟩ := Wiener.source_A5_positivePart_classes p hD z
  have hwNorm := Wiener.source_A5_positivePart_norm p hD z w hwValue hwScalar hwGradient
  refine ⟨w, ⟨hwValue, hwScalar, hwGradient, hwNorm⟩, ?_⟩
  intro w' hw'
  apply PParabolic.FunctionSpaces.Internal.sourceMixedInclusion_injective p hD
  apply Lp.ext
  filter_upwards [hw'.1, hwValue] with x hw' hw
  exact hw'.trans hw.symm

def _root_.PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) : PParabolic.MixedGraph p hD →L[ℝ] PParabolic.Sobolev p hD :=
  (PParabolic.FunctionSpaces.ZeroTraceClass.toSobolev p hD).toContinuousLinearMap.comp
    ((WithLp.fstL 1 ℝ (PParabolic.FunctionSpaces.ZeroTraceClass p hD) (PParabolic.FunctionSpaces.ValueLp D)).comp
      (PParabolic.MixedGraph p hD).subtypeL)

/-- The positive part is chosen from its existence-and-uniqueness theorem. -/
noncomputable def _root_.PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (z : PParabolic.MixedGraph p hD) :
    PParabolic.MixedGraph p hD :=
  Classical.choose (ExistsUnique.exists (PParabolic.FunctionSpaces.Internal.source_A5_positivePart_existsUnique hn p hD z))

theorem _root_.PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart_spec {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (z : PParabolic.MixedGraph p hD) :
    (PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart hn p hD z).val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => max (z.val.snd x) 0) ∧
      (PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart hn p hD z).val.fst.val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => max (z.val.snd x) 0) ∧
      (PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart hn p hD z).val.fst.val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        PParabolic.FunctionSpaces.SobolevTruncation.levelGradient 0 (z.val.fst.val.fst : PParabolic.Space n → ℝ)
          (z.val.fst.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) ∧
      ‖PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart hn p hD z‖ ≤ ‖z‖ := by
  exact Classical.choose_spec
    (ExistsUnique.exists (PParabolic.FunctionSpaces.Internal.source_A5_positivePart_existsUnique hn p hD z))

private theorem sourceMixedPositivePart_characterization {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (z : PParabolic.MixedGraph p hD) :
    ((PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart hn p hD z).val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => max (z.val.snd x) 0) ∧
      (PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart hn p hD z).val.fst.val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => max (z.val.snd x) 0) ∧
      (PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart hn p hD z).val.fst.val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        PParabolic.FunctionSpaces.SobolevTruncation.levelGradient 0 (z.val.fst.val.fst : PParabolic.Space n → ℝ)
          (z.val.fst.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) ∧
      ‖PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart hn p hD z‖ ≤ ‖z‖) ∧
      (∀ w : PParabolic.MixedGraph p hD,
        ((w.val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
            (fun x => max (z.val.snd x) 0) ∧
          (w.val.fst.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
            (fun x => max (z.val.snd x) 0) ∧
          (w.val.fst.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
            PParabolic.FunctionSpaces.SobolevTruncation.levelGradient 0 (z.val.fst.val.fst : PParabolic.Space n → ℝ)
              (z.val.fst.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) ∧
          ‖w‖ ≤ ‖z‖) → w = PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart hn p hD z) := by
  have hExistsUnique := PParabolic.FunctionSpaces.Internal.source_A5_positivePart_existsUnique hn p hD z
  constructor
  · exact PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart_spec hn p hD z
  · intro w hw
    have hChoiceSpec := PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart_spec hn p hD z
    obtain ⟨w₀, hw₀, hUnique⟩ := hExistsUnique
    have hChoice : PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart hn p hD z = w₀ := by
      unfold PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart
      exact hUnique _ hChoiceSpec
    exact (hUnique w hw).trans hChoice.symm

private theorem source_A5_positivePart_spatial {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (z : PParabolic.MixedGraph p hD) :
    (∃! w : PParabolic.MixedGraph p hD,
      (w.val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => max (z.val.snd x) 0) ∧
      (w.val.fst.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => max (z.val.snd x) 0) ∧
      (w.val.fst.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        PParabolic.FunctionSpaces.SobolevTruncation.levelGradient 0 (z.val.fst.val.fst : PParabolic.Space n → ℝ)
          (z.val.fst.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) ∧
      ‖w‖ ≤ ‖z‖) ∧
      (PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart hn p hD z).val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => max (z.val.snd x) 0) ∧
      (PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart hn p hD z).val.fst.val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => max (z.val.snd x) 0) ∧
      (PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart hn p hD z).val.fst.val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => Set.indicator {y | z.val.snd y > 0}
          (fun y => z.val.fst.val.snd y) x) ∧
      ‖PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart hn p hD z‖ ≤ ‖z‖ := by
  have hspec := PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart_spec hn p hD z
  have hindicator :
      (PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart hn p hD z).val.fst.val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => Set.indicator {y | z.val.snd y > 0}
          (fun y => z.val.fst.val.snd y) x) := by
    filter_upwards [hspec.2.2.1, z.property] with x hgrad hvalue
    calc
      (PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart hn p hD z).val.fst.val.snd x =
          PParabolic.FunctionSpaces.SobolevTruncation.levelGradient 0
            (z.val.fst.val.fst : PParabolic.Space n → ℝ)
            (z.val.fst.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) x := hgrad
      _ = Set.indicator {y | z.val.snd y > 0}
          (fun y => z.val.fst.val.snd y) x := by
        change (if 0 < z.val.fst.val.fst x then z.val.fst.val.snd x else 0) = _
        by_cases hx : 0 < z.val.snd x
        · have hx' : 0 < z.val.fst.val.fst x := by
            simpa only [hvalue] using hx
          simp [hx, hx', Set.indicator]
        · have hx' : ¬ 0 < z.val.fst.val.fst x := by
            simpa only [hvalue] using hx
          simp [hx, hx', Set.indicator]
  exact ⟨PParabolic.FunctionSpaces.Internal.source_A5_positivePart_existsUnique hn p hD z, hspec.1,
    hspec.2.1, hindicator, hspec.2.2.2⟩

private theorem sourceMixedPositivePart_H_eq {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (z : PParabolic.MixedGraph p hD) :
    (PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart hn p hD z).val.snd = Lp.posPart z.val.snd := by
  apply Lp.ext
  filter_upwards [(PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart_spec hn p hD z).1,
    Lp.coeFn_posPart z.val.snd] with x hw hp
  exact hw.trans hp.symm

private theorem sourceMixedPositivePart_toSobolev {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) (z : PParabolic.MixedGraph p hD) :
    PParabolic.FunctionSpaces.ZeroTraceClass.toSobolev p hD ((PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart hn p hD z).val.fst) =
      PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD z) := by
  apply PParabolic.Sobolev.value_injective p hD
  apply Lp.ext
  filter_upwards [(PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart_spec hn p hD z).2.1,
    z.property,
    PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass_value_ae (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD z)]
      with x hw hc hp
  calc
    ((PParabolic.FunctionSpaces.ZeroTraceClass.toSobolev p hD ((PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart hn p hD z).val.fst)).val.fst) x =
        (PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart hn p hD z).val.fst.val.fst x := rfl
    _ = max (z.val.snd x) 0 := hw
    _ = max (z.val.fst.val.fst x) 0 := by rw [← hc]
    _ = (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD z)).val.fst x :=
      hp.symm

private theorem sourceMixedPositivePart_continuous {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    Continuous (PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart hn p hD) := by
  apply continuous_iff_seqContinuous.2
  intro zs z hseq
  have hsob : Tendsto (fun k => PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (zs k)) atTop
      (𝓝 (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD z)) :=
    ((PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD).continuous.tendsto _).comp hseq
  have hpositiveSob : Tendsto
      (fun k => PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (zs k)))
      atTop (𝓝 (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD z))) :=
    (PParabolic.FunctionSpaces.Internal.Replacement.Order.continuous_positivePartClass (p := p) (ho := hD)).tendsto _ |>.comp hsob
  have hzeroNorm : Tendsto
      (fun k => ‖(PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart hn p hD (zs k)).val.fst -
        (PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart hn p hD z).val.fst‖) atTop (𝓝 0) := by
    have hpositiveNorm := (tendsto_iff_norm_sub_tendsto_zero).1 hpositiveSob
    apply hpositiveNorm.congr
    intro k
    calc
      ‖PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
          (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (zs k)) -
        PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD z)‖ =
        ‖PParabolic.FunctionSpaces.ZeroTraceClass.toSobolev p hD
            ((PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart hn p hD (zs k)).val.fst) -
          PParabolic.FunctionSpaces.ZeroTraceClass.toSobolev p hD ((PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart hn p hD z).val.fst)‖ := by
            rw [← sourceMixedPositivePart_toSobolev hn p hD (zs k),
              ← sourceMixedPositivePart_toSobolev hn p hD z]
      _ = ‖(PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart hn p hD (zs k)).val.fst -
          (PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart hn p hD z).val.fst‖ := by
            rw [← map_sub, (PParabolic.FunctionSpaces.ZeroTraceClass.toSobolev p hD).norm_map]
  have hzero : Tendsto
      (fun k => (PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart hn p hD (zs k)).val.fst) atTop
      (𝓝 (PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart hn p hD z).val.fst) :=
    (tendsto_iff_norm_sub_tendsto_zero).2 hzeroNorm
  have hhin : Tendsto (fun k => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (zs k)) atTop
      (𝓝 (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z)) :=
    ((PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD).continuous.tendsto _).comp hseq
  have hpositiveH : Tendsto
      (fun k => Lp.posPart (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (zs k))) atTop
      (𝓝 (Lp.posPart (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z))) :=
    (MeasureTheory.Lp.continuous_posPart (p := (2 : ℝ≥0∞))
      (μ := PParabolic.FunctionSpaces.spatialMeasure D)).tendsto _ |>.comp hhin
  have hH : Tendsto (fun k => (PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart hn p hD (zs k)).val.snd) atTop
      (𝓝 (PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart hn p hD z).val.snd) := by
    rw [sourceMixedPositivePart_H_eq hn p hD z]
    apply hpositiveH.congr
    intro k
    exact (sourceMixedPositivePart_H_eq hn p hD (zs k)).symm
  apply tendsto_subtype_rng.mpr
  exact ((WithLp.homeomorphProd 1 _ _).symm.continuous.tendsto _).comp
    (hzero.prodMk_nhds hH)

/-- Continuity of the spatial positive part gives strong measurability and
Bochner membership after composition with any source time representative. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.source_A5_positivePart_continuity {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (T : ℝ) (_hT : 0 < T) :
    Continuous (PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart hn p hD) ∧
      (∀ u : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T,
          AEStronglyMeasurable (fun t => PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart hn p hD (u t))
            (PParabolic.FunctionSpaces.timeMeasure T) ∧
          MemLp (fun t => PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart hn p hD (u t)) p.q
            (PParabolic.FunctionSpaces.timeMeasure T)) := by
  refine ⟨Wiener.sourceMixedPositivePart_continuous hn p hD, ?_⟩
  intro u
  have hsm : AEStronglyMeasurable
      (fun t => PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart hn p hD (u t)) (PParabolic.FunctionSpaces.timeMeasure T) :=
    (Wiener.sourceMixedPositivePart_continuous hn p hD).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable u)
  have hbound : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure T,
      ‖PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart hn p hD (u t)‖ ≤ ‖u t‖ :=
    Filter.Eventually.of_forall fun t =>
      (PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart_spec hn p hD (u t)).2.2.2
  have hmem : MemLp (fun t => PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart hn p hD (u t)) p.q
      (PParabolic.FunctionSpaces.timeMeasure T) := (Lp.memLp u).of_le hsm hbound
  exact ⟨hsm, hmem⟩

end Wiener
end
