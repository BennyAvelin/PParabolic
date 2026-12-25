/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.SourceGraphLattice
import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.ZeroExtensionRestriction
import PParabolic.FunctionSpaces.Sobolev.SobolevTruncation
import PParabolic.FunctionSpaces.Sobolev.Truncation.LocalTruncation
import PParabolic.FunctionSpaces.Sobolev.Replacement.Order.FullTruncation
import PParabolic.FunctionSpaces.Sobolev.SobolevLinear
import PParabolic.FunctionSpaces.Sobolev.LipschitzSobolevComposition
import PParabolic.FunctionSpaces.Sobolev.BochnerFoundations.SobolevApplications
import Mathlib.Data.Real.Basic
import PParabolic.Existence.Rothe.Variational.AffineDerivativeCompactness
namespace Wiener
end Wiener


/-! Spatial negative truncations at a moving nonnegative level. -/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

noncomputable section
namespace Wiener

private theorem source_negativeLevelPart_scalar {d : ℝ} (hd : 0 ≤ d) (x : ℝ) :
    max (-d - x) 0 = PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart d (-x) := by
  have heq : -d - x = -x - d := by ring
  simp [PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart, max_eq_right (neg_nonpos.mpr hd), heq]

private theorem source_negativeLevelPart_abs_le {d : ℝ} (hd : 0 ≤ d) (x : ℝ) :
    |max (-d - x) 0| ≤ |x| := by
  rw [source_negativeLevelPart_scalar hd]
  simpa only [abs_neg] using PParabolic.FunctionSpaces.Internal.SobolevTruncation.abs_centeredPositivePart_le d (-x)

private theorem source_negativeLevelPart_diff_le {d e x y : ℝ} :
    |max (-d - x) 0 - max (-e - y) 0| ≤ |x - y| + |d - e| := by
  calc
    |max (-d - x) 0 - max (-e - y) 0|
        ≤ |(-d - x) - (-e - y)| := abs_max_sub_max_le_abs _ _ _
    _ = |(x - y) + (d - e)| := by
      have harg : (-d - x) - (-e - y) = -((x - y) + (d - e)) := by ring
      rw [harg, abs_neg]
    _ ≤ |x - y| + |d - e| := abs_add_le _ _

private def sourceNegativeLevelPartScalarMap (d : ℝ) : ℝ → ℝ :=
  fun x => max (-d - x) 0

private theorem source_negativeLevelPart_scalarMap_lipschitz (d : ℝ) :
    LipschitzWith 1 (sourceNegativeLevelPartScalarMap d) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change |max (-d - x) 0 - max (-d - y) 0| ≤ (1 : ℝ) * |x - y|
  rw [one_mul]
  calc
    |max (-d - x) 0 - max (-d - y) 0| ≤ |(-d - x) - (-d - y)| :=
      abs_max_sub_max_le_abs _ _ _
    _ = |-(x - y)| := by congr 1; ring
    _ = |x - y| := abs_neg _

/-- The source scalar truncation is nonexpansive, fixes zero, and is dominated
pointwise by the identity in absolute value. -/
private theorem sourceNegativeLevelPart_scalarFacts (d : ℝ) (hd : 0 ≤ d) :
    LipschitzWith 1 (sourceNegativeLevelPartScalarMap d) ∧
      sourceNegativeLevelPartScalarMap d 0 = 0 ∧
      ∀ r, |sourceNegativeLevelPartScalarMap d r| ≤ |r| := by
  refine ⟨source_negativeLevelPart_scalarMap_lipschitz d, ?_, ?_⟩
  · simp [sourceNegativeLevelPartScalarMap, hd]
  · intro r
    exact source_negativeLevelPart_abs_le hd r

private theorem source_constant_hasWeakGradient {n : ℕ} {D : Set (PParabolic.Space n)}
    (_hD : IsOpen D) (a : ℝ) :
    PParabolic.FunctionSpaces.HasWeakGradientOn D (fun _ => a) (fun _ _ => 0) := by
  intro i φ hφ hc hs
  have hdφ : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hφi : Continuous (fun x => (fderiv ℝ φ x) (PParabolic.FunctionSpaces.Internal.basisVec i)) :=
    (hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have h1 : Integrable (fun x => (fderiv ℝ (fun _ : PParabolic.Space n => a) x)
      (PParabolic.FunctionSpaces.Internal.basisVec i) * φ x) volume := by
    have heq : (fun x => (fderiv ℝ (fun _ : PParabolic.Space n => a) x) (PParabolic.FunctionSpaces.Internal.basisVec i) * φ x) =
        fun _ => (0 : ℝ) := by
      funext x
      simp
    rw [heq]
    exact MeasureTheory.integrable_zero (α := PParabolic.Space n) (ε' := ℝ) volume
  have h2 : Integrable (fun x => a * (fderiv ℝ φ x) (PParabolic.FunctionSpaces.Internal.basisVec i)) volume := by
    simpa [mul_comm] using
      (hφi.integrable_of_hasCompactSupport (hc.fderiv_apply (𝕜 := ℝ) (PParabolic.FunctionSpaces.Internal.basisVec i))).const_mul a
  have h3 : Integrable (fun x => a * φ x) volume :=
    by simpa [mul_comm] using (hφ.continuous.integrable_of_hasCompactSupport hc).const_mul a
  have hglobal := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2 h3
    (fun x _ => (differentiable_const a) x) (fun x _ => hdφ x)
  have hds : tsupport (fun x => (fderiv ℝ φ x) (PParabolic.FunctionSpaces.Internal.basisVec i)) ⊆ D :=
    (tsupport_fderiv_apply_subset ℝ (PParabolic.FunctionSpaces.Internal.basisVec i)).trans hs
  have hout : ∀ x, x ∉ D → a * (fderiv ℝ φ x) (PParabolic.FunctionSpaces.Internal.basisVec i) = 0 := by
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun hy => hx (hds hy)), mul_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hout]
  rw [hglobal]
  simp

def _root_.PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPartSpec {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (d : ℝ) (v w : PParabolic.MixedGraph p hD) : Prop :=
  (w.val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => max (-d - v.val.snd x) 0) ∧
  (w.val.fst.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => max (-d - v.val.snd x) 0) ∧
  (w.val.fst.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => if v.val.snd x < -d then -v.val.fst.val.snd x else 0) ∧
  ‖w‖ ≤ ‖v‖

private theorem source_negativeLevelPart_exists {n : ℕ} (_hn : 1 ≤ n)
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (d : ℝ) (hd : 0 ≤ d) (v : PParabolic.MixedGraph p hD) :
    ∃ w : PParabolic.MixedGraph p hD, PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPartSpec p hD d v w := by
  let e := PParabolic.FunctionSpaces.Internal.sourceMixedGraphToEnergy p hD v
  obtain ⟨u, huv, hug⟩ := e.represents
  obtain ⟨uneg, huneg, hnegg⟩ := PParabolic.FunctionSpaces.Internal.exists_w10p_smul p (-1) u
  obtain ⟨w, hwval, hwgrad⟩ := PParabolic.FunctionSpaces.Internal.exists_w10p_centeredPositivePart p uneg d
  have huneg' : uneg.toW1pFunction.toFun = fun x => -u.toW1pFunction.toFun x := by
    funext x
    simpa using congrFun huneg x
  have hnegg' : uneg.toW1pFunction.grad = fun x i => -u.toW1pFunction.grad x i := by
    funext x i
    simpa using congrFun (congrFun hnegg x) i
  have hwval' : w.toW1pFunction.toFun = fun x => max (-d - u.toW1pFunction.toFun x) 0 := by
    funext x
    rw [hwval, huneg']
    exact (source_negativeLevelPart_scalar hd _).symm
  have hwgrad' : w.toW1pFunction.grad = fun x i =>
      if u.toW1pFunction.toFun x < -d then -u.toW1pFunction.grad x i else 0 := by
    funext x i
    rw [hwgrad, huneg', hnegg']
    by_cases hx : d < -u.toW1pFunction.toFun x
    · have hx' : u.toW1pFunction.toFun x < -d := by linarith
      simp [hx, hx']
    · have hx' : ¬u.toW1pFunction.toFun x < -d := by linarith
      simp [hx, hx']
  have huv' : u.toW1pFunction.toFun =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] v.val.snd := by
    filter_upwards [huv.symm] with x hx
    simpa [e, PParabolic.FunctionSpaces.Internal.sourceMixedGraphToEnergy] using hx
  have hrawValue : (fun x => w.toW1pFunction.toFun x) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => max (-d - v.val.snd x) 0) := by
    filter_upwards [Eventually.of_forall fun x => congrFun hwval' x, huv'] with x hx hvx
    rw [hx, hvx]
  have hrawGradient : (fun x => PParabolic.HilbertVec.ofVec (w.toW1pFunction.grad x)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => if v.val.snd x < -d then -v.val.fst.val.snd x else 0) := by
    have hvgrad : (v.val.fst.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => PParabolic.HilbertVec.ofVec (u.toW1pFunction.grad x) := by
      change (e.gradient : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] _
      simpa [e, PParabolic.FunctionSpaces.Internal.sourceMixedGraphToEnergy] using hug
    filter_upwards [Eventually.of_forall fun x => congrFun (congrFun hwgrad' x), huv', hvgrad]
      with x hx hvx hgrad
    have hx' : (u.toW1pFunction.toFun x < -d) ↔ (v.val.snd x < -d) := by rw [hvx]
    have hvec : PParabolic.HilbertVec.ofVec (w.toW1pFunction.grad x) =
        if v.val.snd x < -d then -v.val.fst.val.snd x else 0 := by
      apply PiLp.ext
      intro i
      change w.toW1pFunction.grad x i = _
      rw [hx i]
      have hgrad' : (v.val.fst.val.snd x).toVec = u.toW1pFunction.grad x := by
        simpa only [PParabolic.HilbertVec.toVec_ofVec] using congrArg PParabolic.HilbertVec.toVec hgrad
      have hgrad_i : v.val.fst.val.snd x i = u.toW1pFunction.grad x i := by
        have hi := congrFun hgrad' i
        simpa only [PParabolic.HilbertVec.toVec] using hi
      by_cases h : u.toW1pFunction.toFun x < -d
      · have h' : v.val.snd x < -d := hx'.mp h
        simp [h, h', hgrad_i]
      · have h' : ¬v.val.snd x < -d := fun hh => h (hx'.mpr hh)
        simp [h, h']
    exact hvec
  have hPsm : AEStronglyMeasurable (fun x => max (-d - v.val.snd x) 0) (PParabolic.FunctionSpaces.spatialMeasure D) := by
    fun_prop
  have hP2 : MemLp (fun x => max (-d - v.val.snd x) 0) 2 (PParabolic.FunctionSpaces.spatialMeasure D) := by
    apply (Lp.memLp v.val.snd).of_le hPsm
    filter_upwards with x
    rw [Real.norm_eq_abs]
    exact source_negativeLevelPart_abs_le hd (v.val.snd x)
  have hw2 : MemLp w.toW1pFunction.toFun 2 (PParabolic.FunctionSpaces.spatialMeasure D) :=
    (memLp_congr_ae hrawValue).mpr hP2
  let eplus := PParabolic.FunctionSpaces.EnergySpace.ofWitness p w hw2
  let wplus := PParabolic.FunctionSpaces.Internal.energyToSourceMixedGraph p hD eplus
  have hwplusValue : (wplus.val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => max (-d - v.val.snd x) 0 := by
    change (eplus.value : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] _
    exact (PParabolic.FunctionSpaces.EnergySpace.value_ofWitness p w hw2).trans hrawValue
  have hwplusScalar : (wplus.val.fst.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => max (-d - v.val.snd x) 0 := by
    change ((eplus.toZeroTraceClass p hD).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] _
    exact (PParabolic.FunctionSpaces.EnergySpace.toZeroTraceClass_value_ae p hD eplus).trans hwplusValue
  have hwplusGradient : (wplus.val.fst.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => if v.val.snd x < -d then -v.val.fst.val.snd x else 0 := by
    change (eplus.gradient : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] _
    exact (PParabolic.FunctionSpaces.EnergySpace.gradient_ofWitness p w hw2).trans hrawGradient
  have hzeroValueNorm : ‖wplus.val.fst.val.fst‖ ≤ ‖v.val.fst.val.fst‖ := by
    have hcommon : (v.val.fst.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] v.val.snd :=
      v.property
    let F := sourceNegativeLevelPartScalarMap d
    have hF0 : F 0 = 0 := by
      simp [F, sourceNegativeLevelPartScalarMap, hd]
    let hF := source_negativeLevelPart_scalarMap_lipschitz d
    let fc : Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D) := hF.compLp hF0 v.val.fst.val.fst
    have hfc : (fc : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => max (-d - v.val.fst.val.fst x) 0 := by
      filter_upwards [hF.coeFn_compLp hF0 v.val.fst.val.fst] with x hx
      simpa [fc, F, sourceNegativeLevelPartScalarMap] using hx
    have hscalarEq : wplus.val.fst.val.fst = fc := by
      apply Lp.ext
      filter_upwards [hwplusScalar, hcommon, hfc] with x hw hc hf
      calc
        wplus.val.fst.val.fst x = max (-d - v.val.snd x) 0 := hw
        _ = max (-d - v.val.fst.val.fst x) 0 := by rw [← hc]
        _ = fc x := hf.symm
    have hfcNorm : ‖fc‖ ≤ ‖v.val.fst.val.fst‖ := by
      change ‖hF.compLp hF0 v.val.fst.val.fst‖ ≤ ‖v.val.fst.val.fst‖
      simpa [hF, hF0] using LipschitzWith.norm_compLp_le hF hF0 v.val.fst.val.fst
    calc
      ‖wplus.val.fst.val.fst‖ = ‖fc‖ := congrArg norm hscalarEq
      _ ≤ ‖v.val.fst.val.fst‖ := hfcNorm
  have hzeroGradientNorm : ‖wplus.val.fst.val.snd‖ ≤ ‖v.val.fst.val.snd‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    apply ENNReal.toReal_mono (Lp.eLpNorm_ne_top v.val.fst.val.snd)
    rw [eLpNorm_congr_ae hwplusGradient]
    apply eLpNorm_mono ((Lp.aestronglyMeasurable wplus.val.fst.val.snd).congr hwplusGradient)
    intro x
    by_cases hx : v.val.snd x < -d <;> simp [hx]
  have hzeroNorm : ‖wplus.val.fst‖ ≤ ‖v.val.fst‖ := by
    rw [PParabolic.FunctionSpaces.ZeroTraceClass.norm_eq p hD, PParabolic.FunctionSpaces.ZeroTraceClass.norm_eq p hD]
    exact Real.rpow_le_rpow
      (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
        (Real.rpow_nonneg (norm_nonneg _) _))
      (add_le_add (Real.rpow_le_rpow (norm_nonneg _) hzeroValueNorm p.pos.le)
        (Real.rpow_le_rpow (norm_nonneg _) hzeroGradientNorm p.pos.le))
      (one_div_nonneg.mpr p.pos.le)
  have hHNorm : ‖wplus.val.snd‖ ≤ ‖v.val.snd‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    apply ENNReal.toReal_mono (Lp.eLpNorm_ne_top v.val.snd)
    rw [eLpNorm_congr_ae hwplusValue]
    apply eLpNorm_mono ((Lp.aestronglyMeasurable wplus.val.snd).congr hwplusValue)
    intro x
    change |max (-d - v.val.snd x) 0| ≤ |v.val.snd x|
    exact source_negativeLevelPart_abs_le hd (v.val.snd x)
  have hnorm : ‖wplus‖ ≤ ‖v‖ := by
    rw [PParabolic.FunctionSpaces.Internal.sourceMixedGraph_norm p hD, PParabolic.FunctionSpaces.Internal.sourceMixedGraph_norm p hD]
    exact add_le_add hzeroNorm hHNorm
  exact ⟨wplus, hwplusValue, hwplusScalar, hwplusGradient, hnorm⟩

private theorem source_negativeLevelPart_unique {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (d : ℝ) (v w w' : PParabolic.MixedGraph p hD)
    (hw : PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPartSpec p hD d v w)
    (hw' : PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPartSpec p hD d v w') : w = w' := by
  apply PParabolic.FunctionSpaces.Internal.sourceMixedInclusion_injective p hD
  apply Lp.ext
  filter_upwards [hw.1, hw'.1] with x hx hx'
  exact hx.trans hx'.symm

theorem _root_.PParabolic.Obstacle.Internal.source_negativeLevelPart_existsUnique {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (d : ℝ) (hd : 0 ≤ d) (v : PParabolic.MixedGraph p hD) :
    ∃! w : PParabolic.MixedGraph p hD, PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPartSpec p hD d v w := by
  obtain ⟨w, hw⟩ := Wiener.source_negativeLevelPart_exists hn p hD d hd v
  refine ⟨w, hw, ?_⟩
  intro w' hw'
  exact (Wiener.source_negativeLevelPart_unique p hD d v w w' hw hw').symm

@[irreducible] noncomputable def _root_.PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (d : Set.Ici (0 : ℝ)) (v : PParabolic.MixedGraph p hD) : PParabolic.MixedGraph p hD :=
    Classical.choose (ExistsUnique.exists
    (PParabolic.Obstacle.Internal.source_negativeLevelPart_existsUnique hn p hD d.val d.property v))

theorem _root_.PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart_spec {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (d : Set.Ici (0 : ℝ)) (v : PParabolic.MixedGraph p hD) :
    (PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart hn p hD d v).val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => max (-d.val - v.val.snd x) 0) ∧
    (PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart hn p hD d v).val.fst.val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => max (-d.val - v.val.snd x) 0) ∧
    (PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart hn p hD d v).val.fst.val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => if v.val.snd x < -d.val then -v.val.fst.val.snd x else 0) ∧
    ‖PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart hn p hD d v‖ ≤ ‖v‖ := by
  change PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPartSpec p hD d.val v
    (PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart hn p hD d v)
  unfold PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart
  exact Classical.choose_spec (ExistsUnique.exists
    (PParabolic.Obstacle.Internal.source_negativeLevelPart_existsUnique hn p hD d.val d.property v))

/-- The truncation has an actual compactly supported smooth approximation
witness, not just a formal zero-boundary label. -/
private theorem sourceMixedNegativeLevelPart_w10p {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (d : Set.Ici (0 : ℝ)) (v : PParabolic.MixedGraph p hD) :
    ∃ w : PParabolic.FunctionSpaces.W10pFunction D p.q,
      (PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart hn p hD d v).val.fst.val.fst =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D] w.toW1pFunction.toFun ∧
      (PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart hn p hD d v).val.fst.val.snd =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D] fun x => PParabolic.HilbertVec.ofVec (w.toW1pFunction.grad x) := by
  exact (PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart hn p hD d v).val.fst.property

private def source_supportedSmoothW10p {n : ℕ} {D : Set (PParabolic.Space n)}
    (p : PParabolic.Exponent) (φ : PParabolic.Space n → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ D) : PParabolic.FunctionSpaces.W10pFunction D p.q := by
  let u : PParabolic.FunctionSpaces.W1pFunction D p.q := {
    toFun := φ
    grad := fun x i => (fderiv ℝ φ x) (PParabolic.FunctionSpaces.Internal.basisVec i)
    memLp := (hφ.continuous.memLp_of_hasCompactSupport hc).restrict D
    gradMemLp := fun i =>
      ((((hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const).memLp_of_hasCompactSupport
        (hc.fderiv_apply (𝕜 := ℝ) (PParabolic.FunctionSpaces.Internal.basisVec i))).restrict D)
    hasWeakGradient := PParabolic.FunctionSpaces.Internal.hasWeakGradientOn_supportedSmooth hφ hc hs
  }
  exact {
    toW1pFunction := u
    approx := fun _ => φ
    approx_smooth := fun _ => hφ
    approx_hasCompactSupport := fun _ => hc
    approx_support_subset := fun _ => hs
    tendsto_approx := by
      convert (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0)) using 1
      simp [u]
    tendsto_approx_grad := by
      intro i
      convert (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0)) using 1
      simp [u]
  }

/-- Applying the source scalar map to every member of the fixed compactly
supported smooth approximation of the input gives an actual compactly
supported Sobolev function, with its own compactly supported smooth
approximation sequence. -/
private theorem sourceMixedNegativeLevelPart_each_approximant {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (d : Set.Ici (0 : ℝ)) (v : PParabolic.MixedGraph p hD) :
    ∃ u : PParabolic.FunctionSpaces.W10pFunction D p.q,
      v.val.fst.val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] u.toW1pFunction.toFun ∧
      ∀ k, ∃ w : PParabolic.FunctionSpaces.W10pFunction D p.q,
        w.toW1pFunction.toFun = (fun x =>
          sourceNegativeLevelPartScalarMap d.val (u.approx k x)) ∧
        HasCompactSupport w.toW1pFunction.toFun ∧
        ∀ m, ContDiff ℝ (⊤ : ℕ∞) (w.approx m) ∧
          HasCompactSupport (w.approx m) ∧ tsupport (w.approx m) ⊆ D := by
  let e := PParabolic.FunctionSpaces.Internal.sourceMixedGraphToEnergy p hD v
  obtain ⟨u, huv, hug⟩ := e.represents
  have huval : v.val.fst.val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] u.toW1pFunction.toFun := by
    have hcommon : (v.val.fst.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] v.val.snd :=
      v.property
    have h := hcommon.trans huv
    simpa [e, PParabolic.FunctionSpaces.Internal.sourceMixedGraphToEnergy] using h
  have hug' : v.val.fst.val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => PParabolic.HilbertVec.ofVec (u.toW1pFunction.grad x) := by
    have h := hug
    simpa [e, PParabolic.FunctionSpaces.Internal.sourceMixedGraphToEnergy] using h
  refine ⟨u, huval, ?_⟩
  · intro k
    let a := source_supportedSmoothW10p p (u.approx k) (u.approx_smooth k)
      (u.approx_hasCompactSupport k) (u.approx_support_subset k)
    have hF0 : sourceNegativeLevelPartScalarMap d.val 0 = 0 :=
      (sourceNegativeLevelPart_scalarFacts d.val d.property).2.1
    obtain ⟨w, hw, _⟩ := PParabolic.FunctionSpaces.Internal.exists_w10p_comp_lipschitz
      D hD hDb p a (sourceNegativeLevelPartScalarMap d.val) 1
      (source_negativeLevelPart_scalarMap_lipschitz d.val) hF0
    refine ⟨w, hw, ?_, ?_⟩
    · have hsupport : tsupport (fun x =>
          sourceNegativeLevelPartScalarMap d.val (u.approx k x)) ⊆ tsupport (u.approx k) :=
        tsupport_comp_subset hF0 _
      have hsupportW : tsupport w.toW1pFunction.toFun ⊆ tsupport (u.approx k) := by
        rw [hw]
        exact hsupport
      exact (u.approx_hasCompactSupport k).mono'
        (fun x hx => hsupportW (subset_tsupport _ hx))
    · intro m
      exact ⟨w.approx_smooth m, w.approx_hasCompactSupport m,
        w.approx_support_subset m⟩

/-- The original zero-trace gradient vanishes on the truncation level. -/
theorem _root_.PParabolic.Obstacle.Internal.sourceMixedGraph_gradient_zero_on_level {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (v : PParabolic.MixedGraph p hD) (a : ℝ) :
    ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, v.val.snd x = a → v.val.fst.val.snd x = 0 := by
  let ext := PParabolic.FunctionSpaces.Internal.BoundaryTrace.zeroExtension p hD v.val.fst
  have hext := (PParabolic.FunctionSpaces.Internal.BoundaryTrace.zeroExtension_eq_iff p hD v.val.fst ext).1 rfl
  have hmemValue : MemLp (ext.val.fst : PParabolic.Space n → ℝ) p.q volume := by
    simpa only [Measure.restrict_univ] using Lp.memLp ext.val.fst
  have hmemGradient : MemLp (ext.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) p.q volume := by
    simpa only [Measure.restrict_univ] using Lp.memLp ext.val.snd
  have hzero := PParabolic.FunctionSpaces.Internal.SobolevTruncation.global_gradient_zero_on_level p
    hmemValue hmemGradient ext.property a
  filter_upwards [ae_restrict_of_ae hzero,
    ae_restrict_of_ae hext.1, ae_restrict_of_ae hext.2,
    v.property, ae_restrict_mem hD.measurableSet] with x hx hvalue hgrad hcommon hxD
  intro hlevel
  have hvalue' : ext.val.fst x = a := by
    rw [hvalue, indicator_of_mem hxD, hcommon]
    exact hlevel
  have hgrad' : ext.val.snd x = v.val.fst.val.snd x := by
    rw [hgrad, indicator_of_mem hxD]
  rw [hvalue'] at hx
  rw [← hgrad']
  exact hx rfl

/-- The H representative obeys the pointwise domination used for the graph
norm estimate. -/
private theorem sourceMixedNegativeLevelPart_abs_bound {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (d : Set.Ici (0 : ℝ)) (v : PParabolic.MixedGraph p hD) :
    ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      |(PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart hn p hD d v).val.snd x| ≤ |v.val.snd x| := by
  filter_upwards [(PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart_spec hn p hD d v).1] with x hx
  rw [hx]
  exact source_negativeLevelPart_abs_le d.property (v.val.snd x)

/-- The pointwise value inequality used for continuity in the level and the
source function. -/
private theorem sourceMixedNegativeLevelPart_value_difference_bound {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (d e : Set.Ici (0 : ℝ)) (v w : PParabolic.MixedGraph p hD) :
    ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      |(PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart hn p hD d v).val.snd x -
        (PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart hn p hD e w).val.snd x| ≤
        |v.val.snd x - w.val.snd x| + |d.val - e.val| := by
  filter_upwards [(PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart_spec hn p hD d v).1,
    (PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart_spec hn p hD e w).1] with x hv hw
  rw [hv, hw]
  exact source_negativeLevelPart_diff_le

/-- The exact gradient splitting identity used in the subsequence argument. -/
private theorem sourceMixedNegativeLevelPart_gradient_split {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (dseq : ℕ → Set.Ici (0 : ℝ)) (d : Set.Ici (0 : ℝ))
    (vseq : ℕ → PParabolic.MixedGraph p hD) (v : PParabolic.MixedGraph p hD) (j : ℕ) :
    ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      (PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart hn p hD (dseq j) (vseq j)).val.fst.val.snd x -
        (PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart hn p hD d v).val.fst.val.snd x =
      -(if (vseq j).val.snd x < -(dseq j).val then (1 : ℝ) else 0) •
          ((vseq j).val.fst.val.snd x - v.val.fst.val.snd x) -
        (((if (vseq j).val.snd x < -(dseq j).val then (1 : ℝ) else 0) -
          (if v.val.snd x < -d.val then (1 : ℝ) else 0)) • v.val.fst.val.snd x) := by
  filter_upwards [(PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart_spec hn p hD (dseq j) (vseq j)).2.2.1,
    (PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart_spec hn p hD d v).2.2.1] with x hj hv
  by_cases hjmask : (vseq j).val.snd x < -(dseq j).val <;>
    by_cases hvmask : v.val.snd x < -d.val <;>
    simp [hjmask, hvmask, hj, hv, smul_sub]

/-- At a.e. points, convergence of the values stabilizes the strict masks off
the threshold. On the threshold, the source level-set theorem makes the
multiplied gradient zero. The mask difference is always dominated by that
fixed gradient. -/
private theorem sourceNegativeLevelPart_mask_gradient_pointwise {n : ℕ}
    (dseq : ℕ → Set.Ici (0 : ℝ)) (d : Set.Ici (0 : ℝ))
    (vseq : ℕ → PParabolic.Space n → ℝ) (v : PParabolic.Space n → ℝ) (g : PParabolic.Space n → PParabolic.HilbertVec n)
    (x : PParabolic.Space n)
    (hd : Tendsto (fun j => (dseq j).val) atTop (𝓝 d.val))
    (hv : Tendsto (fun j => vseq j x) atTop (𝓝 (v x)))
    (hzero : v x = -d.val → g x = 0) :
    Tendsto (fun j =>
      ((if vseq j x < -(dseq j).val then (1 : ℝ) else 0) -
        (if v x < -d.val then (1 : ℝ) else 0)) • g x) atTop (𝓝 0) ∧
    ∀ j, ‖((if vseq j x < -(dseq j).val then (1 : ℝ) else 0) -
        (if v x < -d.val then (1 : ℝ) else 0)) • g x‖ ≤ ‖g x‖ := by
  have hsum : Tendsto (fun j => vseq j x + (dseq j).val) atTop (𝓝 (v x + d.val)) :=
    hv.add hd
  have hlimit : Tendsto (fun j =>
      ((if vseq j x < -(dseq j).val then (1 : ℝ) else 0) -
        (if v x < -d.val then (1 : ℝ) else 0)) • g x) atTop (𝓝 0) := by
    by_cases hlt : v x + d.val < 0
    · have hev : ∀ᶠ j in atTop, vseq j x + (dseq j).val < 0 :=
        hsum.eventually (Iio_mem_nhds hlt)
      have hvlt : v x < -d.val := by linarith
      have heq : ∀ᶠ j in atTop,
          ((if vseq j x < -(dseq j).val then (1 : ℝ) else 0) -
            (if v x < -d.val then (1 : ℝ) else 0)) • g x = 0 := by
        filter_upwards [hev] with j hj
        have hjlt : vseq j x < -(dseq j).val := by linarith
        simp [hjlt, hvlt]
      exact Tendsto.congr' (heq.mono fun j hj => hj.symm) tendsto_const_nhds
    · by_cases hgt : 0 < v x + d.val
      · have hev : ∀ᶠ j in atTop, 0 < vseq j x + (dseq j).val :=
          hsum.eventually (Ioi_mem_nhds hgt)
        have hvgt : ¬v x < -d.val := by linarith
        have heq : ∀ᶠ j in atTop,
            ((if vseq j x < -(dseq j).val then (1 : ℝ) else 0) -
              (if v x < -d.val then (1 : ℝ) else 0)) • g x = 0 := by
          filter_upwards [hev] with j hj
          have hjgt : ¬vseq j x < -(dseq j).val := by linarith
          simp [hjgt, hvgt]
        exact Tendsto.congr' (heq.mono fun j hj => hj.symm) tendsto_const_nhds
      · have heq : v x = -d.val := by linarith
        have hg : g x = 0 := hzero heq
        have hseq : (fun j =>
            ((if vseq j x < -(dseq j).val then (1 : ℝ) else 0) -
              (if v x < -d.val then (1 : ℝ) else 0)) • g x) = fun _ => (0 : PParabolic.HilbertVec n) := by
          funext j
          simp [hg]
        rw [hseq]
        exact tendsto_const_nhds
  have hbound (j : ℕ) : ‖((if vseq j x < -(dseq j).val then (1 : ℝ) else 0) -
      (if v x < -d.val then (1 : ℝ) else 0)) • g x‖ ≤ ‖g x‖ := by
    have hcoef : ‖(if vseq j x < -(dseq j).val then (1 : ℝ) else 0) -
        (if v x < -d.val then (1 : ℝ) else 0)‖ ≤ 1 := by
      by_cases hj : vseq j x < -(dseq j).val <;>
        by_cases hv : v x < -d.val <;> simp [hj, hv]
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)).trans_eq (one_mul _)
  exact ⟨hlimit, hbound⟩

/-- The first term in the displayed gradient split converges to zero in the
spatial Lp norm whenever the source graph data converge. -/
private theorem sourceNegativeLevelPart_first_gradient_term_tendsto {n : ℕ}
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (dseq : ℕ → Set.Ici (0 : ℝ))
    (vseq : ℕ → PParabolic.MixedGraph p hD) (v : PParabolic.MixedGraph p hD)
    (hv : Tendsto vseq atTop (𝓝 v)) :
    Tendsto (fun j => eLpNorm
      (fun x => -(if (vseq j).val.snd x < -(dseq j).val then (1 : ℝ) else 0) •
        ((vseq j).val.fst.val.snd x - v.val.fst.val.snd x)) p.q (PParabolic.FunctionSpaces.spatialMeasure D))
      atTop (𝓝 0) := by
  have hsob : Tendsto (fun j => PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (vseq j)) atTop
      (𝓝 (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD v)) :=
    ((PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD).continuous.tendsto _).comp hv
  have hgrad : Tendsto (fun j => (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (vseq j)).val.snd)
      atTop (𝓝 (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD v).val.snd) :=
    (((WithLp.continuous_snd p.q _ _).comp continuous_subtype_val).tendsto _).comp hsob
  have hgrad' : Tendsto (fun j => (vseq j).val.fst.val.snd) atTop
      (𝓝 (v.val.fst.val.snd)) := by
    apply hgrad.congr
    intro j
    rfl
  have hgradNorm : Tendsto (fun j => eLpNorm
      (fun x => (vseq j).val.fst.val.snd x - v.val.fst.val.snd x) p.q
        (PParabolic.FunctionSpaces.spatialMeasure D)) atTop (𝓝 0) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'
      (fun j => (vseq j).val.fst.val.snd) v.val.fst.val.snd).1 hgrad'
  have hbound (j : ℕ) : eLpNorm
      (fun x => -(if (vseq j).val.snd x < -(dseq j).val then (1 : ℝ) else 0) •
        ((vseq j).val.fst.val.snd x - v.val.fst.val.snd x)) p.q
        (PParabolic.FunctionSpaces.spatialMeasure D) ≤
      eLpNorm (fun x => (vseq j).val.fst.val.snd x - v.val.fst.val.snd x) p.q
        (PParabolic.FunctionSpaces.spatialMeasure D) := by
    have hm : AEStronglyMeasurable
        (fun x => if (vseq j).val.snd x < -(dseq j).val then (1 : ℝ) else 0)
        (PParabolic.FunctionSpaces.spatialMeasure D) := by
      have hs := (Lp.aestronglyMeasurable (vseq j).val.snd).aemeasurable.nullMeasurableSet_preimage
        (measurableSet_Iio (a := -(dseq j).val))
      exact aestronglyMeasurable_const.indicator₀ hs
    apply eLpNorm_mono (hm.neg.smul ((Lp.aestronglyMeasurable (vseq j).val.fst.val.snd).sub
      (Lp.aestronglyMeasurable v.val.fst.val.snd)))
    intro x
    change ‖(-(if (vseq j).val.snd x < -(dseq j).val then (1 : ℝ) else 0)) •
      ((vseq j).val.fst.val.snd x - v.val.fst.val.snd x)‖ ≤ _
    by_cases hx : (vseq j).val.snd x < -(dseq j).val
    · rw [if_pos hx]
      simp only [neg_one_smul, norm_neg]
      exact le_rfl
    · simp [hx]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgradNorm
    (fun _ => zero_le) hbound

private noncomputable def sourceConstantOneSobolevClass {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) :
    PParabolic.Sobolev p hD := by
  letI : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := by
    constructor
    simpa [PParabolic.FunctionSpaces.spatialMeasure] using hDb.measure_lt_top (μ := volume)
  let hm : MemLp (fun _ : PParabolic.Space n => (1 : ℝ)) p.q (PParabolic.FunctionSpaces.spatialMeasure D) := memLp_const 1
  let f : Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D) := hm.toLp (fun _ => 1)
  let g : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D) := 0
  let pair : PParabolic.FunctionSpaces.SobolevLpPair p D := WithLp.toLp p.q (f, g)
  have hweak : PParabolic.FunctionSpaces.Internal.IsSobolevPair p D pair := by
    change PParabolic.FunctionSpaces.HasWeakGradientOn D (f : PParabolic.Space n → ℝ)
      (fun x i => (g x : PParabolic.HilbertVec n) i)
    apply (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := (source_constant_hasWeakGradient hD 1)))
    · exact hm.coeFn_toLp.symm
    · intro i
      filter_upwards [Lp.coeFn_zero (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx
      exact (congrArg (fun z : PParabolic.HilbertVec n => z i) hx).symm
  exact ⟨pair, hweak⟩

private noncomputable def sourceConstantSobolevClass {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) (a : ℝ) :
    PParabolic.Sobolev p hD := a • sourceConstantOneSobolevClass p hD hDb

private noncomputable def sourceMixedNegativeLevelPartShiftedSobolev {n : ℕ}
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (d : Set.Ici (0 : ℝ)) (v : PParabolic.MixedGraph p hD) : PParabolic.Sobolev p hD :=
  sourceConstantSobolevClass p hD hDb (-d.val) - PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD v

private theorem sourceConstantSobolevClass_value {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) (a : ℝ) :
    ((sourceConstantSobolevClass p hD hDb a).val.fst : PParabolic.Space n → ℝ) =ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure D] fun _ => a := by
  have hfinite : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := by
    constructor
    simpa [PParabolic.FunctionSpaces.spatialMeasure] using hDb.measure_lt_top (μ := volume)
  have hm : MemLp (fun _ : PParabolic.Space n => (1 : ℝ)) p.q (PParabolic.FunctionSpaces.spatialMeasure D) :=
    @memLp_const (PParabolic.Space n) ℝ _ p.q (PParabolic.FunctionSpaces.spatialMeasure D) inferInstance 1 hfinite
  have hone : ((sourceConstantOneSobolevClass p hD hDb).val.fst : PParabolic.Space n → ℝ) =ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure D] fun _ => (1 : ℝ) := by
    change ((memLp_const (1 : ℝ)).toLp (fun _ => 1) : PParabolic.Space n → ℝ) =ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure D] fun _ => 1
    exact hm.coeFn_toLp
  change (a • (sourceConstantOneSobolevClass p hD hDb).val.fst : Lp ℝ p.q
    (PParabolic.FunctionSpaces.spatialMeasure D)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun _ => a
  have hmul := Lp.coeFn_smul a (sourceConstantOneSobolevClass p hD hDb).val.fst
  filter_upwards [hmul, hone] with x hmul hone
  rw [hmul]
  simp [Pi.smul_apply, hone]

private theorem sourceMixedNegativeLevelPartShifted_value {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (d : Set.Ici (0 : ℝ)) (v : PParabolic.MixedGraph p hD) :
    ((sourceMixedNegativeLevelPartShiftedSobolev p hD hDb d v).val.fst :
      PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => -d.val - v.val.snd x := by
  have hc := sourceConstantSobolevClass_value p hD hDb (-d.val)
  have hv : ((PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD v).val.fst : PParabolic.Space n → ℝ) =ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure D] v.val.snd := by
    exact (EventuallyEq.rfl :
      ((PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD v).val.fst : PParabolic.Space n → ℝ) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D] v.val.fst.val.fst).trans v.property
  have hsub := Lp.coeFn_sub (sourceConstantSobolevClass p hD hDb (-d.val)).val.fst
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD v).val.fst
  unfold sourceMixedNegativeLevelPartShiftedSobolev
  change ((sourceConstantSobolevClass p hD hDb (-d.val)).val.fst -
      (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD v).val.fst : Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D)) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D] fun x => -d.val - v.val.snd x
  filter_upwards [hsub, hc, hv] with x hsub hc hv
  calc
    ((sourceConstantSobolevClass p hD hDb (-d.val)).val.fst -
      (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD v).val.fst) x =
      (sourceConstantSobolevClass p hD hDb (-d.val)).val.fst x -
        (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD v).val.fst x := hsub
    _ = -d.val - v.val.snd x := by rw [hc, hv]

private noncomputable def sourceValueOneLp {n : ℕ} {D : Set (PParabolic.Space n)}
    (hDb : Bornology.IsBounded D) : PParabolic.FunctionSpaces.ValueLp D := by
  have hfinite : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := by
    constructor
    simpa [PParabolic.FunctionSpaces.spatialMeasure] using hDb.measure_lt_top (μ := volume)
  have hm : MemLp (fun _ : PParabolic.Space n => (1 : ℝ)) 2 (PParabolic.FunctionSpaces.spatialMeasure D) :=
    @memLp_const (PParabolic.Space n) ℝ _ 2 (PParabolic.FunctionSpaces.spatialMeasure D) inferInstance 1 hfinite
  exact hm.toLp (fun _ => 1)

private noncomputable def sourceMixedNegativeLevelPartH {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (d : Set.Ici (0 : ℝ)) (v : PParabolic.MixedGraph p hD) : PParabolic.FunctionSpaces.ValueLp D :=
  Lp.posPart ((-d.val) • sourceValueOneLp hDb - PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v)

private theorem sourceMixedNegativeLevelPartH_continuous {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) :
    Continuous (fun z : Set.Ici (0 : ℝ) × PParabolic.MixedGraph p hD =>
      sourceMixedNegativeLevelPartH p hD hDb z.1 z.2) := by
  have hscalar : Continuous (fun z : Set.Ici (0 : ℝ) × PParabolic.MixedGraph p hD =>
      (-z.1.val) • sourceValueOneLp hDb) :=
    (continuous_neg.comp (continuous_subtype_val.comp continuous_fst)).smul continuous_const
  have hvalue : Continuous (fun z : Set.Ici (0 : ℝ) × PParabolic.MixedGraph p hD =>
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z.2) :=
    (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD).continuous.comp continuous_snd
  have hraw : Continuous (fun z : Set.Ici (0 : ℝ) × PParabolic.MixedGraph p hD =>
      (-z.1.val) • sourceValueOneLp hDb - PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z.2) :=
    hscalar.sub hvalue
  change Continuous (fun z : Set.Ici (0 : ℝ) × PParabolic.MixedGraph p hD =>
    Lp.posPart ((-z.1.val) • sourceValueOneLp hDb - PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z.2))
  exact (MeasureTheory.Lp.continuous_posPart (p := (2 : ℝ≥0∞))
    (μ := PParabolic.FunctionSpaces.spatialMeasure D)).comp hraw

private theorem sourceMixedNegativeLevelPartH_raw_value {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (d : Set.Ici (0 : ℝ)) (v : PParabolic.MixedGraph p hD) :
    ((-d.val) • sourceValueOneLp hDb - PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v : PParabolic.FunctionSpaces.ValueLp D) =ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure D] fun x => -d.val - v.val.snd x := by
  have hfinite : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := by
    constructor
    simpa [PParabolic.FunctionSpaces.spatialMeasure] using hDb.measure_lt_top (μ := volume)
  have hm : MemLp (fun _ : PParabolic.Space n => (1 : ℝ)) 2 (PParabolic.FunctionSpaces.spatialMeasure D) :=
    @memLp_const (PParabolic.Space n) ℝ _ 2 (PParabolic.FunctionSpaces.spatialMeasure D) inferInstance 1 hfinite
  have hone : (sourceValueOneLp hDb : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun _ => (1 : ℝ) := by
    change (hm.toLp (fun _ => 1) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun _ => 1
    exact hm.coeFn_toLp
  have hscaled : ((-d.val) • sourceValueOneLp hDb : PParabolic.FunctionSpaces.ValueLp D) =ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure D] fun _ => -d.val := by
    have hmul := Lp.coeFn_smul (-d.val) (sourceValueOneLp hDb)
    filter_upwards [hmul, hone] with x hmul hone
    calc
      ((-d.val) • sourceValueOneLp hDb) x = (-d.val) • sourceValueOneLp hDb x := hmul
      _ = -d.val := by simp [hone]
  have hvalue : (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      v.val.snd := EventuallyEq.rfl
  have hsub := Lp.coeFn_sub ((-d.val) • sourceValueOneLp hDb) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v)
  filter_upwards [hsub, hscaled, hvalue] with x hsub hscaled hvalue
  calc
    ((-d.val) • sourceValueOneLp hDb - PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) x =
      ((-d.val) • sourceValueOneLp hDb) x - (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) x := hsub
    _ = -d.val - v.val.snd x := by rw [hscaled, hvalue]

private theorem sourceMixedNegativeLevelPartH_eq {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (d : Set.Ici (0 : ℝ)) (v : PParabolic.MixedGraph p hD) :
    (PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart hn p hD d v).val.snd =
      sourceMixedNegativeLevelPartH p hD hDb d v := by
  apply Lp.ext
  have hraw := sourceMixedNegativeLevelPartH_raw_value p hD hDb d v
  filter_upwards [((PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart_spec hn p hD d v).1), hraw,
    Lp.coeFn_posPart ((-d.val) • sourceValueOneLp hDb - PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v)]
    with x hP hraw hplus
  calc
    (PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart hn p hD d v).val.snd x =
        max (-d.val - v.val.snd x) 0 := hP
    _ = max (((-d.val) • sourceValueOneLp hDb - PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) x) 0 := by
      rw [hraw]
    _ = sourceMixedNegativeLevelPartH p hD hDb d v x := by
      exact hplus.symm

private theorem sourceMixedNegativeLevelPartShifted_continuous {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) :
    Continuous (fun z : Set.Ici (0 : ℝ) × PParabolic.MixedGraph p hD =>
      sourceMixedNegativeLevelPartShiftedSobolev p hD hDb z.1 z.2) := by
  have hscalar : Continuous (fun z : Set.Ici (0 : ℝ) × PParabolic.MixedGraph p hD =>
      -(z.1.val • sourceConstantOneSobolevClass p hD hDb)) :=
    continuous_neg.comp
      ((continuous_subtype_val.comp continuous_fst).smul continuous_const)
  have hvalue : Continuous (fun z : Set.Ici (0 : ℝ) × PParabolic.MixedGraph p hD =>
      PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD z.2) :=
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD).continuous.comp continuous_snd
  unfold sourceMixedNegativeLevelPartShiftedSobolev sourceConstantSobolevClass
  simp only [neg_smul]
  change Continuous ((fun z : Set.Ici (0 : ℝ) × PParabolic.MixedGraph p hD =>
    -(z.1.val • sourceConstantOneSobolevClass p hD hDb)) -
      fun z => PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD z.2)
  exact hscalar.sub hvalue

private theorem sourceMixedNegativeLevelPart_toSobolev {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (d : Set.Ici (0 : ℝ)) (v : PParabolic.MixedGraph p hD) :
    PParabolic.FunctionSpaces.ZeroTraceClass.toSobolev p hD ((PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart hn p hD d v).val.fst) =
      PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
        (sourceMixedNegativeLevelPartShiftedSobolev p hD hDb d v) := by
  apply PParabolic.Sobolev.value_injective p hD
  apply Lp.ext
  have hP := (PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart_spec hn p hD d v).2.1
  have hshift := sourceMixedNegativeLevelPartShifted_value p hD hDb d v
  have hplus := PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass_value_ae
    (sourceMixedNegativeLevelPartShiftedSobolev p hD hDb d v)
  filter_upwards [hP, hshift, hplus] with x hP hshift hplus
  calc
    ((PParabolic.FunctionSpaces.ZeroTraceClass.toSobolev p hD
      ((PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart hn p hD d v).val.fst)).val.fst : PParabolic.Space n → ℝ) x =
        (PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart hn p hD d v).val.fst.val.fst x := rfl
    _ = max (-d.val - v.val.snd x) 0 := hP
    _ = max ((sourceMixedNegativeLevelPartShiftedSobolev p hD hDb d v).val.fst x) 0 := by
      rw [hshift]
    _ = (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
        (sourceMixedNegativeLevelPartShiftedSobolev p hD hDb d v)).val.fst x := hplus.symm

/-- Joint continuity of the moving zero-trace truncation in its level and source data. -/
theorem _root_.PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart_continuous {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) :
    Continuous (fun z : Set.Ici (0 : ℝ) × PParabolic.MixedGraph p hD =>
      PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart hn p hD z.1 z.2) := by
  apply continuous_iff_seqContinuous.2
  intro zs z hseq
  have hlevel : Tendsto (fun k => (zs k).1) atTop (𝓝 z.1) :=
    (continuous_fst.tendsto _).comp hseq
  have hdata : Tendsto (fun k => (zs k).2) atTop (𝓝 z.2) :=
    (continuous_snd.tendsto _).comp hseq
  have hpair : Tendsto (fun k => ((zs k).1, (zs k).2)) atTop (𝓝 (z.1, z.2)) :=
    hlevel.prodMk_nhds hdata
  have hshift : Tendsto
      (fun k => Wiener.sourceMixedNegativeLevelPartShiftedSobolev p hD hDb (zs k).1 (zs k).2)
      atTop (𝓝 (Wiener.sourceMixedNegativeLevelPartShiftedSobolev p hD hDb z.1 z.2)) :=
    (Wiener.sourceMixedNegativeLevelPartShifted_continuous p hD hDb).tendsto _ |>.comp hpair
  have hpositive : Tendsto
      (fun k => PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
        (Wiener.sourceMixedNegativeLevelPartShiftedSobolev p hD hDb (zs k).1 (zs k).2)) atTop
      (𝓝 (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
        (Wiener.sourceMixedNegativeLevelPartShiftedSobolev p hD hDb z.1 z.2))) :=
    (PParabolic.FunctionSpaces.Internal.Replacement.Order.continuous_positivePartClass (p := p) (ho := hD)).tendsto _ |>.comp hshift
  have hzeroNorm : Tendsto
      (fun k => ‖(PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart hn p hD (zs k).1 (zs k).2).val.fst -
        (PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart hn p hD z.1 z.2).val.fst‖) atTop (𝓝 0) := by
    have hpositiveNorm := (tendsto_iff_norm_sub_tendsto_zero).1 hpositive
    apply hpositiveNorm.congr
    intro k
    calc
      ‖PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
          (Wiener.sourceMixedNegativeLevelPartShiftedSobolev p hD hDb (zs k).1 (zs k).2) -
        PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
          (Wiener.sourceMixedNegativeLevelPartShiftedSobolev p hD hDb z.1 z.2)‖ =
        ‖PParabolic.FunctionSpaces.ZeroTraceClass.toSobolev p hD
            ((PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart hn p hD (zs k).1 (zs k).2).val.fst) -
          PParabolic.FunctionSpaces.ZeroTraceClass.toSobolev p hD ((PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart hn p hD z.1 z.2).val.fst)‖ := by
            rw [← Wiener.sourceMixedNegativeLevelPart_toSobolev hn p hD hDb (zs k).1 (zs k).2,
              ← Wiener.sourceMixedNegativeLevelPart_toSobolev hn p hD hDb z.1 z.2]
      _ = ‖(PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart hn p hD (zs k).1 (zs k).2).val.fst -
          (PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart hn p hD z.1 z.2).val.fst‖ := by
            rw [← map_sub, (PParabolic.FunctionSpaces.ZeroTraceClass.toSobolev p hD).norm_map]
  have hzero : Tendsto
      (fun k => (PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart hn p hD (zs k).1 (zs k).2).val.fst) atTop
      (𝓝 ((PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart hn p hD z.1 z.2).val.fst)) :=
    (tendsto_iff_norm_sub_tendsto_zero).2 hzeroNorm
  have hHmap : Tendsto
      (fun k => Wiener.sourceMixedNegativeLevelPartH p hD hDb (zs k).1 (zs k).2) atTop
      (𝓝 (Wiener.sourceMixedNegativeLevelPartH p hD hDb z.1 z.2)) :=
    (Wiener.sourceMixedNegativeLevelPartH_continuous p hD hDb).tendsto _ |>.comp hpair
  have hH : Tendsto
      (fun k => (PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart hn p hD (zs k).1 (zs k).2).val.snd) atTop
      (𝓝 ((PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart hn p hD z.1 z.2).val.snd)) := by
    have hseq := hHmap.congr fun k =>
      (Wiener.sourceMixedNegativeLevelPartH_eq hn p hD hDb (zs k).1 (zs k).2).symm
    have hlimit := Wiener.sourceMixedNegativeLevelPartH_eq hn p hD hDb z.1 z.2
    convert hseq using 1
    exact congrArg (fun y => 𝓝 y) hlimit
  apply tendsto_subtype_rng.mpr
  exact ((WithLp.homeomorphProd 1 _ _).symm.continuous.tendsto _).comp
    (hzero.prodMk_nhds hH)

def _root_.PParabolic.Obstacle.Internal.sourceClosedTimeClamp {T : ℝ} (hT : 0 < T) (t : ℝ) : Set.Icc (0 : ℝ) T :=
  ⟨max 0 (min t T), le_max_left 0 (min t T),
    max_le (le_of_lt hT) (min_le_right t T)⟩

private theorem sourceClosedTimeClamp_continuous {T : ℝ} (hT : 0 < T) :
    Continuous (PParabolic.Obstacle.Internal.sourceClosedTimeClamp hT) := by
  apply Continuous.subtype_mk
  · exact continuous_max.comp (continuous_const.prodMk
      (continuous_min.comp (continuous_id.prodMk continuous_const)))

private theorem sourceClosedTimeClamp_eq {T : ℝ} (hT : 0 < T) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    PParabolic.Obstacle.Internal.sourceClosedTimeClamp hT t = ⟨t, ht.1.le, ht.2.le⟩ := by
  apply Subtype.ext
  simp [PParabolic.Obstacle.Internal.sourceClosedTimeClamp, max_eq_right ht.1.le, min_eq_left ht.2.le]

def _root_.PParabolic.Obstacle.Internal.sourceTimeMovingLevel {T : ℝ} (hT : 0 < T)
    (c : Set.Icc (0 : ℝ) T → ℝ) (hc0 : ∀ t, 0 ≤ c t) (t : ℝ) : Set.Ici (0 : ℝ) :=
  ⟨c (PParabolic.Obstacle.Internal.sourceClosedTimeClamp hT t), hc0 _⟩

private theorem sourceTimeMovingLevel_continuous {T : ℝ} (hT : 0 < T)
    (c : Set.Icc (0 : ℝ) T → ℝ) (hc : Continuous c) (hc0 : ∀ t, 0 ≤ c t) :
    Continuous (PParabolic.Obstacle.Internal.sourceTimeMovingLevel hT c hc0) := by
  apply Continuous.subtype_mk
  · exact hc.comp (sourceClosedTimeClamp_continuous hT)

theorem _root_.PParabolic.Obstacle.Internal.sourceTimeMovingLevel_agreesOn {T : ℝ} (hT : 0 < T)
    (c : Set.Icc (0 : ℝ) T → ℝ) (hc0 : ∀ t, 0 ≤ c t)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    (PParabolic.Obstacle.Internal.sourceTimeMovingLevel hT c hc0 t).val = c ⟨t, ht.1.le, ht.2.le⟩ := by
  simpa only [PParabolic.Obstacle.Internal.sourceTimeMovingLevel] using congrArg c (Wiener.sourceClosedTimeClamp_eq hT ht)

def _root_.PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (T : ℝ) (hT : 0 < T)
    (c : Set.Icc (0 : ℝ) T → ℝ) (hc0 : ∀ t, 0 ≤ c t)
    (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T) : ℝ → PParabolic.MixedGraph p hD :=
  fun t => PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart hn p hD (PParabolic.Obstacle.Internal.sourceTimeMovingLevel hT c hc0 t) (u t)

/-- Composition with a continuous nonnegative time level is strongly measurable
and belongs to the source Bochner space. -/
theorem _root_.PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart_memLp {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (T : ℝ) (hT : 0 < T) (c : Set.Icc (0 : ℝ) T → ℝ)
    (hc : Continuous c) (hc0 : ∀ t, 0 ≤ c t)
    (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T) :
    AEStronglyMeasurable (PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart hn p hD T hT c hc0 u)
        (PParabolic.FunctionSpaces.timeMeasure T) ∧
      MemLp (PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart hn p hD T hT c hc0 u) p.q
        (PParabolic.FunctionSpaces.timeMeasure T) := by
  let dtime := PParabolic.Obstacle.Internal.sourceTimeMovingLevel hT c hc0
  let f : ℝ → PParabolic.MixedGraph p hD := PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart hn p hD T hT c hc0 u
  have hpair : AEStronglyMeasurable (fun t : ℝ => (dtime t, u t))
      (PParabolic.FunctionSpaces.timeMeasure T) :=
    (Wiener.sourceTimeMovingLevel_continuous hT c hc hc0).aestronglyMeasurable.prodMk
      (Lp.aestronglyMeasurable u)
  have hf : AEStronglyMeasurable f (PParabolic.FunctionSpaces.timeMeasure T) := by
    change AEStronglyMeasurable
      (fun t => PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart hn p hD ((dtime t, u t).1) (dtime t, u t).2)
      (PParabolic.FunctionSpaces.timeMeasure T)
    exact (PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart_continuous hn p hD hDb).comp_aestronglyMeasurable hpair
  have hbound : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure T, ‖f t‖ ≤ ‖u t‖ :=
    Eventually.of_forall fun t =>
      (PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart_spec hn p hD (dtime t) (u t)).2.2.2
  have hmem : MemLp f p.q (PParabolic.FunctionSpaces.timeMeasure T) := (Lp.memLp u).of_le hf hbound
  exact ⟨hf, hmem⟩

/-- The moving time profile has its source Bochner representative. -/
private theorem sourceTimeMovingNegativeLevelPart_toLp {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (T : ℝ) (hT : 0 < T) (c : Set.Icc (0 : ℝ) T → ℝ)
    (hc : Continuous c) (hc0 : ∀ t, 0 ≤ c t)
    (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T) :
    ∃ z : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T,
      ((z : ℝ → PParabolic.MixedGraph p hD) =ᵐ[PParabolic.FunctionSpaces.timeMeasure T]
        PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart hn p hD T hT c hc0 u) := by
  have htimeMem := PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart_memLp hn p hD hDb T hT c hc hc0 u
  exact ⟨htimeMem.2.toLp (PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart hn p hD T hT c hc0 u),
    htimeMem.2.coeFn_toLp⟩

theorem _root_.PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart_gradient_ae {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (T : ℝ) (hT : 0 < T)
    (c : Set.Icc (0 : ℝ) T → ℝ) (hc0 : ∀ t, 0 ≤ c t)
    (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T) (z : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T)
    (hz : (z : ℝ → PParabolic.MixedGraph p hD) =ᵐ[PParabolic.FunctionSpaces.timeMeasure T]
      PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart hn p hD T hT c hc0 u) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure T,
      (z t).val.fst.val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => if (u t).val.snd x < -(PParabolic.Obstacle.Internal.sourceTimeMovingLevel hT c hc0 t).val then
          -(u t).val.fst.val.snd x else 0) := by
  filter_upwards [hz] with t hzt
  have hgradFun : (fun x => (z t).val.fst.val.snd x) =
      (fun x => (PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart hn p hD
        (PParabolic.Obstacle.Internal.sourceTimeMovingLevel hT c hc0 t) (u t)).val.fst.val.snd x) :=
    congrArg (fun q : PParabolic.MixedGraph p hD =>
      (q.val.fst.val.snd : PParabolic.Space n → PParabolic.HilbertVec n)) hzt
  have hspec :=
    (PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart_spec hn p hD (PParabolic.Obstacle.Internal.sourceTimeMovingLevel hT c hc0 t) (u t)).2.2.1
  filter_upwards [hspec] with x hx
  exact (congrFun hgradFun x).trans hx

/-- The timewise source class has the exact moving-level spatial gradient for a.e. time. -/
private theorem sourceTimeMovingNegativeLevelPart_exists {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (T : ℝ) (hT : 0 < T) (c : Set.Icc (0 : ℝ) T → ℝ)
    (hc : Continuous c) (hc0 : ∀ t, 0 ≤ c t)
    (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T) :
    ∃ z : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T,
      ((z : ℝ → PParabolic.MixedGraph p hD) =ᵐ[PParabolic.FunctionSpaces.timeMeasure T]
        PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart hn p hD T hT c hc0 u) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure T,
        (z t).val.fst.val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => if (u t).val.snd x < -(PParabolic.Obstacle.Internal.sourceTimeMovingLevel hT c hc0 t).val then
            -(u t).val.fst.val.snd x else 0)) := by
  have htimeMem := PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart_memLp hn p hD hDb T hT c hc hc0 u
  let z := htimeMem.2.toLp (PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart hn p hD T hT c hc0 u)
  have hz : (z : ℝ → PParabolic.MixedGraph p hD) =ᵐ[PParabolic.FunctionSpaces.timeMeasure T]
      PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart hn p hD T hT c hc0 u := htimeMem.2.coeFn_toLp
  exact ⟨z, hz, PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart_gradient_ae hn p hD T hT c hc0 u z hz⟩

private theorem sourceTime_measureMap_eq (T : ℝ) :
    Measure.map (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ) (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) =
      PParabolic.FunctionSpaces.timeMeasure T := by
  change Measure.map (Subtype.val : Set.Ioo (0 : ℝ) T → ℝ)
    (volume.comap (Subtype.val : Set.Ioo (0 : ℝ) T → ℝ)) =
      volume.restrict (Set.Ioo 0 T)
  exact map_comap_subtype_coe measurableSet_Ioo volume

private theorem sourceTimeProfile_aesm {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (T : ℝ) (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T) :
    AEStronglyMeasurable (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => u t.val)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := by
  let hmp : MeasurePreserving (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) (PParabolic.FunctionSpaces.timeMeasure T) :=
    ⟨measurable_subtype_coe, sourceTime_measureMap_eq T⟩
  exact (Lp.aestronglyMeasurable u).comp_quasiMeasurePreserving hmp.quasiMeasurePreserving

private def sourceTimeSobolevPath {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (T : ℝ) (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T) :
    PParabolic.FunctionSpaces.Evolution.Time 0 T → PParabolic.Sobolev p hD :=
  fun t => PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (u t.val)

private theorem sourceTimeSobolevPath_aesm {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (T : ℝ) (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T) :
    AEStronglyMeasurable (sourceTimeSobolevPath p hD T u)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := by
  exact (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD).continuous.comp_aestronglyMeasurable
    (sourceTimeProfile_aesm p hD T u)

private theorem sourceTimeSobolevPath_joint {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (T : ℝ) (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T) :
    ∃ U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ,
      ∃ G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time 0 T → PParabolic.HilbertVec n,
        StronglyMeasurable U ∧ StronglyMeasurable G ∧
        ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T,
          (sourceTimeSobolevPath p hD T u t).val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
              (fun x => U (x,t)) ∧
            (sourceTimeSobolevPath p hD T u t).val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
              (fun x => G (x,t)) ∧
            PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => U (x,t)) (fun x i => G (x,t) i) := by
  obtain ⟨U,G,hU,hG,hsections,_⟩ :=
    PParabolic.FunctionSpaces.Internal.BochnerFoundations.exists_fullSobolev_joint_representatives p hD 0 T
      (sourceTimeSobolevPath p hD T u) (sourceTimeSobolevPath_aesm p hD T u)
  exact ⟨U,G,hU,hG,hsections⟩

private theorem sourceTimeSobolevPath_value {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (T : ℝ)
    (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T) (t : PParabolic.FunctionSpaces.Evolution.Time 0 T) :
    (sourceTimeSobolevPath p hD T u t).val.fst = (u t.val).val.fst.val.fst := rfl

private theorem sourceTimeSobolevPath_gradient {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (T : ℝ)
    (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T) (t : PParabolic.FunctionSpaces.Evolution.Time 0 T) :
    (sourceTimeSobolevPath p hD T u t).val.snd = (u t.val).val.fst.val.snd := rfl

private theorem sourceTimeSobolevPath_joint_pinned {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (T : ℝ)
    (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T) :
    ∃ usob : PParabolic.FunctionSpaces.Evolution.Time 0 T → PParabolic.Sobolev p hD,
      usob = (fun t => PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (u t.val)) ∧
      ∃ U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ,
        ∃ G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time 0 T → PParabolic.HilbertVec n,
          StronglyMeasurable U ∧ StronglyMeasurable G ∧
          ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T,
            (usob t).val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => U (x,t)) ∧
              (usob t).val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => G (x,t)) ∧
              PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => U (x,t)) (fun x i => G (x,t) i) := by
  refine ⟨sourceTimeSobolevPath p hD T u, rfl, ?_⟩
  exact sourceTimeSobolevPath_joint p hD T u

private theorem sourceTimePath_gradient_jointRep {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (T : ℝ)
    (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T) :
    ∃ G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time 0 T → PParabolic.HilbertVec n,
      StronglyMeasurable G ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T,
        (u t.val).val.fst.val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => G (x,t)) := by
  let h := sourceTimeSobolevPath_joint p hD T u
  let G := h.choose_spec.choose
  have hG : StronglyMeasurable G := h.choose_spec.choose_spec.2.1
  have hsections := h.choose_spec.choose_spec.2.2
  refine ⟨G,hG,?_⟩
  filter_upwards [hsections] with t ht
  rw [sourceTimeSobolevPath_gradient p hD T u t] at ht
  exact ht.2.1

private theorem sourceMixedTime_joint_graph_representatives {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (T : ℝ)
    (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T) :
    ∃ U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ,
      ∃ G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time 0 T → PParabolic.HilbertVec n,
        StronglyMeasurable U ∧ StronglyMeasurable G ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T,
          (u t.val).val.fst.val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => U (x,t))) ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T,
          (u t.val).val.fst.val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => G (x,t))) ∧
        ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T,
          PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => U (x,t)) (fun x i => G (x,t) i) := by
  let h := sourceTimeSobolevPath_joint p hD T u
  let U := h.choose
  let hGpair := h.choose_spec
  let G := hGpair.choose
  have hU : StronglyMeasurable U := hGpair.choose_spec.1
  have hG : StronglyMeasurable G := hGpair.choose_spec.2.1
  have hsections := hGpair.choose_spec.2.2
  refine ⟨U,G,hU,hG,?_,?_,?_⟩
  · filter_upwards [hsections] with t ht
    rw [sourceTimeSobolevPath_value p hD T u t] at ht
    exact ht.1
  · filter_upwards [hsections] with t ht
    rw [sourceTimeSobolevPath_gradient p hD T u t] at ht
    exact ht.2.1
  · exact hsections.mono fun t ht => ht.2.2

private theorem sourceMovingTruncation_output_gradient_sections {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (T : ℝ)
    (c : Set.Icc (0 : ℝ) T → ℝ)
    (u z : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T)
    (U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ)
    (G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time 0 T → PParabolic.HilbertVec n)
    (hU : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T,
      (u t.val).val.fst.val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => U (x,t)))
    (hG : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T,
      (u t.val).val.fst.val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => G (x,t)))
    (hgrad : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T,
      (z t.val).val.fst.val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => if (u t.val).val.snd x < -(c (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) then
          -(u t.val).val.fst.val.snd x else 0)) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T,
      (z t.val).val.fst.val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => if U (x,t) < -(c (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) then -G (x,t) else 0) := by
  filter_upwards [hgrad, hU, hG] with t hgt hu hg
  have hgraph : (u t.val).val.fst.val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (u t.val).val.snd := (u t.val).property
  have huval : (u t.val).val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => U (x,t)) := hgraph.symm.trans hu
  filter_upwards [hgt, huval, hg] with x hgt huval hg
  calc
    (z t.val).val.fst.val.snd x =
        if (u t.val).val.snd x < -(c (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) then
          -(u t.val).val.fst.val.snd x else 0 := hgt
    _ = if U (x,t) < -(c (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) then -G (x,t) else 0 := by
      simp only [huval, hg]

private theorem sourceMovingTruncation_joint_representatives_product {n : ℕ}
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) (T : ℝ)
    (c : Set.Icc (0 : ℝ) T → ℝ) (hc : Continuous c)
    (u z : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T)
    (hgrad : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T,
      (z t.val).val.fst.val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => if (u t.val).val.snd x < -(c (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) then
          -(u t.val).val.fst.val.snd x else 0)) :
    ∃ U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ,
      ∃ G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time 0 T → PParabolic.HilbertVec n,
        ∃ H : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time 0 T → PParabolic.HilbertVec n,
          StronglyMeasurable U ∧ StronglyMeasurable G ∧ StronglyMeasurable H ∧
          (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T,
            (u t.val).val.fst.val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => U (x,t))) ∧
          (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T,
            (u t.val).val.fst.val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => G (x,t))) ∧
          (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T,
            (z t.val).val.fst.val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => H (x,t))) ∧
          ∀ᵐ y ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T),
            H y = if U y < -(c (PParabolic.FunctionSpaces.Evolution.Time.toClosed y.2)) then -G y else 0 := by
  let hinput := sourceMixedTime_joint_graph_representatives p hD T u
  let U := hinput.choose
  let hinputG := hinput.choose_spec
  let G := hinputG.choose
  have hU : StronglyMeasurable U := hinputG.choose_spec.1
  have hG : StronglyMeasurable G := hinputG.choose_spec.2.1
  have hinputSections := hinputG.choose_spec.2.2
  have hUsection := hinputSections.1
  have hGsection := hinputSections.2.1
  let houtput := sourceTimePath_gradient_jointRep p hD T z
  let H := houtput.choose
  have hH : StronglyMeasurable H := houtput.choose_spec.1
  have hHsection := houtput.choose_spec.2
  have houtputSection := sourceMovingTruncation_output_gradient_sections
    p hD T c u z U G hUsection hGsection hgrad
  have htimeContinuous : Continuous (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T =>
      c (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) :=
    hc.comp (continuous_subtype_val.subtype_mk _)
  have hlevelMeasurable : Measurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time 0 T =>
      c (PParabolic.FunctionSpaces.Evolution.Time.toClosed y.2)) := htimeContinuous.comp continuous_snd |>.measurable
  have hcond : MeasurableSet {y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time 0 T |
      U y < -(c (PParabolic.FunctionSpaces.Evolution.Time.toClosed y.2))} :=
    measurableSet_lt hU.measurable
      (measurable_neg.comp hlevelMeasurable)
  have hmaskMeas : Measurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time 0 T =>
      if U y < -(c (PParabolic.FunctionSpaces.Evolution.Time.toClosed y.2)) then -G y else 0) :=
    Measurable.ite hcond (measurable_neg.comp hG.measurable)
      measurable_const
  have hmask : StronglyMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time 0 T =>
      if U y < -(c (PParabolic.FunctionSpaces.Evolution.Time.toClosed y.2)) then -G y else 0) :=
    hmaskMeas.stronglyMeasurable
  have hsections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        H (x,t) = if U (x,t) < -(c (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) then -G (x,t) else 0 := by
    filter_upwards [hHsection, houtputSection] with t ht hzt
    filter_upwards [ht, hzt] with x hx hz
    exact hx.symm.trans hz
  have hm : MeasurableSet {y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time 0 T |
      H y = if U y < -(c (PParabolic.FunctionSpaces.Evolution.Time.toClosed y.2)) then -G y else 0} := by
    exact measurableSet_eq_fun hH.measurable hmask.measurable
  have hprod : ∀ᵐ y ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T),
      H y = if U y < -(c (PParabolic.FunctionSpaces.Evolution.Time.toClosed y.2)) then -G y else 0 := by
    exact (Measure.ae_prod_iff_ae_ae hm).mpr ((Measure.ae_ae_comm hm).mpr hsections)
  exact ⟨U,G,H,hU,hG,hH,hUsection,hGsection,hHsection,hprod⟩

private theorem sourceMixedNegativeLevelPart_values_tendsto {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (dseq : ℕ → Set.Ici (0 : ℝ)) (d : Set.Ici (0 : ℝ))
    (vseq : ℕ → PParabolic.MixedGraph p hD) (v : PParabolic.MixedGraph p hD)
    (hd : Tendsto dseq atTop (𝓝 d)) (hv : Tendsto vseq atTop (𝓝 v)) :
    Tendsto (fun j => eLpNorm
      (fun x => (PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart hn p hD (dseq j) (vseq j)).val.fst.val.fst x -
        (PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart hn p hD d v).val.fst.val.fst x)
      p.q (PParabolic.FunctionSpaces.spatialMeasure D)) atTop (𝓝 0) ∧
    Tendsto (fun j => eLpNorm
      (fun x => (PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart hn p hD (dseq j) (vseq j)).val.snd x -
        (PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart hn p hD d v).val.snd x)
      2 (PParabolic.FunctionSpaces.spatialMeasure D)) atTop (𝓝 0) := by
  let out : Set.Ici (0 : ℝ) × PParabolic.MixedGraph p hD → PParabolic.MixedGraph p hD :=
    fun z => PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart hn p hD z.1 z.2
  have hpair : Tendsto (fun j => (dseq j, vseq j)) atTop (𝓝 (d, v)) := hd.prodMk_nhds hv
  have hout : Tendsto (fun j => out (dseq j, vseq j)) atTop (𝓝 (out (d, v))) :=
    (PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart_continuous hn p hD hDb).tendsto (d, v) |>.comp hpair
  have hsob : Tendsto (fun j => PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD
      (PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart hn p hD (dseq j) (vseq j))) atTop
      (𝓝 (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart hn p hD d v))) :=
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD).continuous.tendsto _ |>.comp hout
  have hval : Tendsto (fun j =>
      (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD
        (PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart hn p hD (dseq j) (vseq j))).val.fst) atTop
      (𝓝 (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD
        (PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart hn p hD d v)).val.fst) :=
    (((WithLp.continuous_fst p.q _ _).comp continuous_subtype_val).tendsto _).comp hsob
  have hp : Tendsto (fun j => eLpNorm
      (fun x => (PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart hn p hD (dseq j) (vseq j)).val.fst.val.fst x -
        (PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart hn p hD d v).val.fst.val.fst x)
      p.q (PParabolic.FunctionSpaces.spatialMeasure D)) atTop (𝓝 0) := by
    have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'
      (fun j => (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD
        (PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart hn p hD (dseq j) (vseq j))).val.fst)
      (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart hn p hD d v)).val.fst).1 hval
    exact h.congr (fun j => rfl)
  have hinc : Tendsto (fun j => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD
      (PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart hn p hD (dseq j) (vseq j))) atTop
      (𝓝 (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart hn p hD d v))) :=
    (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD).continuous.tendsto _ |>.comp hout
  have hH : Tendsto (fun j => eLpNorm
      (fun x => (PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart hn p hD (dseq j) (vseq j)).val.snd x -
        (PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart hn p hD d v).val.snd x)
      2 (PParabolic.FunctionSpaces.spatialMeasure D)) atTop (𝓝 0) := by
    have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'
      (fun j => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD
        (PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart hn p hD (dseq j) (vseq j)))
      (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart hn p hD d v))).1 hinc
    exact h.congr (fun j => rfl)
  exact ⟨hp, hH⟩

private theorem sourceMixedGraph_values_subsequence_ae {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (vseq : ℕ → PParabolic.MixedGraph p hD) (v : PParabolic.MixedGraph p hD)
    (hv : Tendsto vseq atTop (𝓝 v)) :
    ∀ σ : ℕ → ℕ, Tendsto σ atTop atTop →
      ∃ τ : ℕ → ℕ, StrictMono τ ∧
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
          Tendsto (fun k => (vseq (σ (τ k))).val.snd x) atTop (𝓝 (v.val.snd x)) := by
  have hinc : Tendsto (fun j => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (vseq j)) atTop
      (𝓝 (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v)) :=
    (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD).continuous.tendsto _ |>.comp hv
  have hvalue := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'
    (fun j => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (vseq j)) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v)).1 hinc
  intro σ hσ
  have hsub := hvalue.comp hσ
  have hmeasure := tendstoInMeasure_of_tendsto_eLpNorm
    (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    hsub
  obtain ⟨τ, hτ, hae⟩ := hmeasure.exists_seq_tendsto_ae
  exact ⟨τ, hτ, hae⟩

private theorem sourceNegativeLevelPart_mask_term_zero_on_level {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (dseq : ℕ → Set.Ici (0 : ℝ)) (d : Set.Ici (0 : ℝ))
    (vseq : ℕ → PParabolic.MixedGraph p hD) (v : PParabolic.MixedGraph p hD) :
    ∀ j, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      v.val.snd x = -d.val →
        ((if (vseq j).val.snd x < -(dseq j).val then (1 : ℝ) else 0) -
          (if v.val.snd x < -d.val then (1 : ℝ) else 0)) • v.val.fst.val.snd x = 0 := by
  intro j
  filter_upwards [PParabolic.Obstacle.Internal.sourceMixedGraph_gradient_zero_on_level p hD v (-d.val)] with x hx
  intro hlevel
  simp [hlevel, hx hlevel]

private theorem sourceNegativeLevelPart_second_gradient_term_tendsto {n : ℕ}
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (dseq : ℕ → Set.Ici (0 : ℝ)) (d : Set.Ici (0 : ℝ))
    (vseq : ℕ → PParabolic.MixedGraph p hD) (v : PParabolic.MixedGraph p hD)
    (hd : Tendsto (fun j => (dseq j).val) atTop (𝓝 d.val))
    (hv : Tendsto vseq atTop (𝓝 v)) :
    Tendsto (fun j => eLpNorm
      (fun x => ((if (vseq j).val.snd x < -(dseq j).val then (1 : ℝ) else 0) -
        (if v.val.snd x < -d.val then (1 : ℝ) else 0)) • v.val.fst.val.snd x)
      p.q (PParabolic.FunctionSpaces.spatialMeasure D)) atTop (𝓝 0) := by
  let us : ℕ → PParabolic.Space n → ℝ := fun j x => -(dseq j).val - (vseq j).val.snd x
  let u : PParabolic.Space n → ℝ := fun x => -d.val - v.val.snd x
  let g : PParabolic.Space n → PParabolic.HilbertVec n := v.val.fst.val.snd
  let B : ℕ → PParabolic.Space n → PParabolic.HilbertVec n := fun j x =>
    ((if (vseq j).val.snd x < -(dseq j).val then (1 : ℝ) else 0) -
      (if v.val.snd x < -d.val then (1 : ℝ) else 0)) • g x
  have huSeq (j : ℕ) : AEStronglyMeasurable (us j) (PParabolic.FunctionSpaces.spatialMeasure D) := by
    exact (continuous_const.sub continuous_id).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (vseq j)))
  have hu : AEStronglyMeasurable u (PParabolic.FunctionSpaces.spatialMeasure D) := by
    exact (continuous_const.sub continuous_id).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v))
  have hg : MemLp g p.q (PParabolic.FunctionSpaces.spatialMeasure D) := Lp.memLp v.val.fst.val.snd
  have hBmem (j : ℕ) : MemLp (B j) p.q (PParabolic.FunctionSpaces.spatialMeasure D) := by
    have hlev1 := PParabolic.FunctionSpaces.Internal.SobolevTruncation.memLp_levelGradient (huSeq j) hg 0
    have hlev0 := PParabolic.FunctionSpaces.Internal.SobolevTruncation.memLp_levelGradient hu hg 0
    have heq : B j = fun x => PParabolic.FunctionSpaces.SobolevTruncation.levelGradient 0 (us j) g x -
        PParabolic.FunctionSpaces.SobolevTruncation.levelGradient 0 u g x := by
      funext x
      have hcond1 : (0 < -(dseq j).val - (vseq j).val.snd x) ↔
          (vseq j).val.snd x < -(dseq j).val := by constructor <;> intro h <;> linarith
      have hcond0 : (0 < -d.val - v.val.snd x) ↔ v.val.snd x < -d.val := by
        constructor <;> intro h <;> linarith
      simp only [B, us, u, PParabolic.FunctionSpaces.SobolevTruncation.levelGradient,
        Set.indicator_apply, Set.mem_ofPred_eq]
      rw [if_congr hcond1 rfl rfl, if_congr hcond0 rfl rfl]
      by_cases h₁ : (vseq j).val.snd x < -(dseq j).val <;>
        by_cases h₀ : v.val.snd x < -d.val <;> simp [h₁, h₀]
    have heqAE : B j =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => PParabolic.FunctionSpaces.SobolevTruncation.levelGradient 0 (us j) g x -
          PParabolic.FunctionSpaces.SobolevTruncation.levelGradient 0 u g x) :=
      Eventually.of_forall (congrFun heq)
    exact (memLp_congr_ae heqAE).mpr (hlev1.sub hlev0)
  have hbound (j : ℕ) : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, ‖B j x‖ ≤ ‖g x‖ := by
    filter_upwards with x
    have hcoef : ‖(if (vseq j).val.snd x < -(dseq j).val then (1 : ℝ) else 0) -
        (if v.val.snd x < -d.val then (1 : ℝ) else 0)‖ ≤ 1 := by
      by_cases h₁ : (vseq j).val.snd x < -(dseq j).val <;>
        by_cases h₀ : v.val.snd x < -d.val <;> simp [h₁, h₀]
    dsimp [B, g]
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)).trans_eq (one_mul _)
  have hzero := PParabolic.Obstacle.Internal.sourceMixedGraph_gradient_zero_on_level p hD v (-d.val)
  apply tendsto_of_subseq_tendsto
  intro σ hσ
  obtain ⟨τ, hτ, hae⟩ := sourceMixedGraph_values_subsequence_ae p hD vseq v hv σ hσ
  have hmono : Tendsto (σ ∘ τ) atTop atTop := hσ.comp hτ.tendsto_atTop
  have hdsub : Tendsto (fun k => (dseq (σ (τ k))).val) atTop (𝓝 d.val) :=
    hd.comp hmono
  have hpoint : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, Tendsto (fun k => B (σ (τ k)) x)
      atTop (𝓝 0) := by
    filter_upwards [hae, hzero] with x hx hz
    have hmask := sourceNegativeLevelPart_mask_gradient_pointwise
      (fun k => dseq (σ (τ k))) d (fun k => (vseq (σ (τ k))).val.snd) v.val.snd g x
      hdsub hx (fun h => hz h)
    simpa only [B, g] using hmask.1
  have hdom : ∀ k, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, ‖B (σ (τ k)) x‖ ≤ ‖g x‖ :=
    fun k => hbound (σ (τ k))
  have hzeroFun : MemLp (fun _ : PParabolic.Space n => (0 : PParabolic.HilbertVec n)) p.q
      (PParabolic.FunctionSpaces.spatialMeasure D) := MemLp.zero
  have hlim := PParabolic.FunctionSpaces.Internal.SobolevTruncation.tendsto_eLpNorm_sub_zero_of_tendsto_ae_of_dominated
    (ENNReal.ofReal_pos.mpr p.pos).ne' ENNReal.ofReal_ne_top
    (fun k => (hBmem (σ (τ k))).aestronglyMeasurable)
    hzeroFun hg hdom hpoint
  have hlimRaw : Tendsto (fun k => eLpNorm (B (σ (τ k))) p.q (PParabolic.FunctionSpaces.spatialMeasure D))
      atTop (𝓝 0) := by
    simpa only [PParabolic.Exponent.q, sub_zero] using hlim
  exact ⟨τ, by simpa [B] using hlimRaw⟩

/-- The moving spatial truncation satisfies the scalar facts,
the actual approximation-defined zero-trace output, its strict gradient and
graph estimate, joint continuity, the displayed value and gradient
decompositions, and the Bochner-time composition with its source level. -/
private theorem sourceMovingTruncationSpatial_complete {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) :
    (∀ d : Set.Ici (0 : ℝ),
      LipschitzWith 1 (sourceNegativeLevelPartScalarMap d.val) ∧
        sourceNegativeLevelPartScalarMap d.val 0 = 0 ∧
        ∀ r, |sourceNegativeLevelPartScalarMap d.val r| ≤ |r|) ∧
    (∀ (d : Set.Ici (0 : ℝ)) (v : PParabolic.MixedGraph p hD),
      (∃ w : PParabolic.FunctionSpaces.W10pFunction D p.q,
        (PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart hn p hD d v).val.fst.val.fst =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure D] w.toW1pFunction.toFun ∧
        (PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart hn p hD d v).val.fst.val.snd =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure D] fun x => PParabolic.HilbertVec.ofVec (w.toW1pFunction.grad x)) ∧
      (PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart hn p hD d v).val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => max (-d.val - v.val.snd x) 0) ∧
      (PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart hn p hD d v).val.fst.val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => max (-d.val - v.val.snd x) 0) ∧
      (PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart hn p hD d v).val.fst.val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => if v.val.snd x < -d.val then -v.val.fst.val.snd x else 0) ∧
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, v.val.snd x = -d.val → v.val.fst.val.snd x = 0) ∧
      ‖PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart hn p hD d v‖ ≤ ‖v‖ ∧
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        |(PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart hn p hD d v).val.snd x| ≤ |v.val.snd x|) ∧
    Continuous (fun z : Set.Ici (0 : ℝ) × PParabolic.MixedGraph p hD =>
      PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart hn p hD z.1 z.2) ∧
    (∀ (d e : Set.Ici (0 : ℝ)) (v w : PParabolic.MixedGraph p hD),
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        |(PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart hn p hD d v).val.snd x -
          (PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart hn p hD e w).val.snd x| ≤
          |v.val.snd x - w.val.snd x| + |d.val - e.val|) ∧
    (∀ (dseq : ℕ → Set.Ici (0 : ℝ)) (d : Set.Ici (0 : ℝ))
        (vseq : ℕ → PParabolic.MixedGraph p hD) (v : PParabolic.MixedGraph p hD) (j : ℕ),
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        (PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart hn p hD (dseq j) (vseq j)).val.fst.val.snd x -
          (PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart hn p hD d v).val.fst.val.snd x =
        -(if (vseq j).val.snd x < -(dseq j).val then (1 : ℝ) else 0) •
            ((vseq j).val.fst.val.snd x - v.val.fst.val.snd x) -
          (((if (vseq j).val.snd x < -(dseq j).val then (1 : ℝ) else 0) -
            (if v.val.snd x < -d.val then (1 : ℝ) else 0)) • v.val.fst.val.snd x)) ∧
    (∀ (dseq : ℕ → Set.Ici (0 : ℝ))
        (vseq : ℕ → PParabolic.MixedGraph p hD) (v : PParabolic.MixedGraph p hD),
      Tendsto vseq atTop (𝓝 v) →
      Tendsto (fun j => eLpNorm
        (fun x => -(if (vseq j).val.snd x < -(dseq j).val then (1 : ℝ) else 0) •
          ((vseq j).val.fst.val.snd x - v.val.fst.val.snd x)) p.q (PParabolic.FunctionSpaces.spatialMeasure D))
        atTop (𝓝 0)) ∧
    (∀ (dseq : ℕ → Set.Ici (0 : ℝ)) (d : Set.Ici (0 : ℝ))
        (vseq : ℕ → PParabolic.Space n → ℝ) (v : PParabolic.Space n → ℝ) (g : PParabolic.Space n → PParabolic.HilbertVec n)
        (x : PParabolic.Space n)
        (_hd : Tendsto (fun j => (dseq j).val) atTop (𝓝 d.val))
        (_hv : Tendsto (fun j => vseq j x) atTop (𝓝 (v x)))
        (_hzero : v x = -d.val → g x = 0),
      Tendsto (fun j =>
        ((if vseq j x < -(dseq j).val then (1 : ℝ) else 0) -
          (if v x < -d.val then (1 : ℝ) else 0)) • g x) atTop (𝓝 0) ∧
      ∀ j, ‖((if vseq j x < -(dseq j).val then (1 : ℝ) else 0) -
          (if v x < -d.val then (1 : ℝ) else 0)) • g x‖ ≤ ‖g x‖) ∧
    (∀ (T : ℝ) (hT : 0 < T) (c : Set.Icc (0 : ℝ) T → ℝ)
        (_hc : Continuous c) (hc0 : ∀ t, 0 ≤ c t) (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T),
      (AEStronglyMeasurable
          (PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart hn p hD T hT c hc0 u) (PParabolic.FunctionSpaces.timeMeasure T) ∧
        MemLp (PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart hn p hD T hT c hc0 u) p.q
          (PParabolic.FunctionSpaces.timeMeasure T)) ∧
      ∃ z : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T,
        ((z : ℝ → PParabolic.MixedGraph p hD) =ᵐ[PParabolic.FunctionSpaces.timeMeasure T]
          PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart hn p hD T hT c hc0 u) ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure T,
          ∀ ht : t ∈ Set.Ioo (0 : ℝ) T,
            (z t).val.fst.val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
              (fun x => if (u t).val.snd x < -(c ⟨t, ht.1.le, ht.2.le⟩) then
                -(u t).val.fst.val.snd x else 0)) ∧
        ∃ U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ,
          ∃ G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time 0 T → PParabolic.HilbertVec n,
            ∃ H : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time 0 T → PParabolic.HilbertVec n,
              StronglyMeasurable U ∧ StronglyMeasurable G ∧ StronglyMeasurable H ∧
              (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T,
                (u t.val).val.fst.val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => U (x,t))) ∧
              (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T,
                (u t.val).val.fst.val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => G (x,t))) ∧
              (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T,
                (z t.val).val.fst.val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => H (x,t))) ∧
              ∀ᵐ y ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T),
                H y = if U y < -(c (PParabolic.FunctionSpaces.Evolution.Time.toClosed y.2)) then -G y else 0) ∧
    (∀ d : Set.Ici (0 : ℝ), ∀ v : PParabolic.MixedGraph p hD,
      ∃ u : PParabolic.FunctionSpaces.W10pFunction D p.q,
        v.val.fst.val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] u.toW1pFunction.toFun ∧
        ∀ k, ∃ w : PParabolic.FunctionSpaces.W10pFunction D p.q,
          w.toW1pFunction.toFun = (fun x =>
            sourceNegativeLevelPartScalarMap d.val (u.approx k x)) ∧
          HasCompactSupport w.toW1pFunction.toFun ∧
          ∀ m, ContDiff ℝ (⊤ : ℕ∞) (w.approx m) ∧
            HasCompactSupport (w.approx m) ∧ tsupport (w.approx m) ⊆ D) ∧
    (∀ (dseq : ℕ → Set.Ici (0 : ℝ)) (d : Set.Ici (0 : ℝ))
        (vseq : ℕ → PParabolic.MixedGraph p hD) (v : PParabolic.MixedGraph p hD),
      Tendsto dseq atTop (𝓝 d) → Tendsto vseq atTop (𝓝 v) →
      Tendsto (fun j => eLpNorm
        (fun x => (PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart hn p hD (dseq j) (vseq j)).val.fst.val.fst x -
          (PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart hn p hD d v).val.fst.val.fst x)
        p.q (PParabolic.FunctionSpaces.spatialMeasure D)) atTop (𝓝 0) ∧
      Tendsto (fun j => eLpNorm
        (fun x => (PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart hn p hD (dseq j) (vseq j)).val.snd x -
          (PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart hn p hD d v).val.snd x)
        2 (PParabolic.FunctionSpaces.spatialMeasure D)) atTop (𝓝 0)) ∧
    (∀ (vseq : ℕ → PParabolic.MixedGraph p hD) (v : PParabolic.MixedGraph p hD),
      Tendsto vseq atTop (𝓝 v) →
      ∀ σ : ℕ → ℕ, Tendsto σ atTop atTop →
        ∃ τ : ℕ → ℕ, StrictMono τ ∧
          ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
            Tendsto (fun k => (vseq (σ (τ k))).val.snd x) atTop (𝓝 (v.val.snd x))) ∧
    (∀ (dseq : ℕ → Set.Ici (0 : ℝ)) (d : Set.Ici (0 : ℝ))
        (vseq : ℕ → PParabolic.MixedGraph p hD) (v : PParabolic.MixedGraph p hD) (j : ℕ),
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        v.val.snd x = -d.val →
          ((if (vseq j).val.snd x < -(dseq j).val then (1 : ℝ) else 0) -
            (if v.val.snd x < -d.val then (1 : ℝ) else 0)) • v.val.fst.val.snd x = 0) ∧
    (∀ (dseq : ℕ → Set.Ici (0 : ℝ)) (d : Set.Ici (0 : ℝ))
        (vseq : ℕ → PParabolic.MixedGraph p hD) (v : PParabolic.MixedGraph p hD),
      Tendsto (fun j => (dseq j).val) atTop (𝓝 d.val) → Tendsto vseq atTop (𝓝 v) →
      Tendsto (fun j => eLpNorm
        (fun x => ((if (vseq j).val.snd x < -(dseq j).val then (1 : ℝ) else 0) -
          (if v.val.snd x < -d.val then (1 : ℝ) else 0)) • v.val.fst.val.snd x)
        p.q (PParabolic.FunctionSpaces.spatialMeasure D)) atTop (𝓝 0)) := by
  refine ⟨?_, ?_, PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart_continuous hn p hD hDb,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d
    exact sourceNegativeLevelPart_scalarFacts d.val d.property
  · intro d v
    have hs := PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart_spec hn p hD d v
    refine ⟨sourceMixedNegativeLevelPart_w10p hn p hD d v,
      hs.1, hs.2.1, hs.2.2.1,
      PParabolic.Obstacle.Internal.sourceMixedGraph_gradient_zero_on_level p hD v (-d.val), hs.2.2.2,
      sourceMixedNegativeLevelPart_abs_bound hn p hD d v⟩
  · exact sourceMixedNegativeLevelPart_value_difference_bound hn p hD
  · exact sourceMixedNegativeLevelPart_gradient_split hn p hD
  · exact sourceNegativeLevelPart_first_gradient_term_tendsto p hD
  · intro dseq d vseq v g x _hd _hv _hzero
    exact sourceNegativeLevelPart_mask_gradient_pointwise
      dseq d vseq v g x _hd _hv _hzero
  · intro T hT c _hc hc0 u
    have hmem := PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart_memLp hn p hD hDb T hT c _hc hc0 u
    let z := hmem.2.toLp (PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart hn p hD T hT c hc0 u)
    have hz : (z : ℝ → PParabolic.MixedGraph p hD) =ᵐ[PParabolic.FunctionSpaces.timeMeasure T]
        PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart hn p hD T hT c hc0 u := hmem.2.coeFn_toLp
    have hgrad := PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart_gradient_ae
      hn p hD T hT c hc0 u z hz
    have hinside : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure T, t ∈ Set.Ioo (0 : ℝ) T :=
      ae_restrict_mem measurableSet_Ioo
    have hgrad' : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure T,
        ∀ ht : t ∈ Set.Ioo (0 : ℝ) T,
          (z t).val.fst.val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
            (fun x => if (u t).val.snd x < -(c ⟨t, ht.1.le, ht.2.le⟩) then
              -(u t).val.fst.val.snd x else 0) := by
      filter_upwards [hgrad, hinside] with t hgrad ht
      intro ht'
      have hlevel := PParabolic.Obstacle.Internal.sourceTimeMovingLevel_agreesOn hT c hc0 ht'
      have hclosed : (⟨t, ht'.1.le, ht'.2.le⟩ : Set.Icc (0 : ℝ) T) =
          PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t, ht'⟩ := by
        apply Subtype.ext
        rfl
      have harg := congrArg c hclosed
      filter_upwards [hgrad] with x hx
      simpa only [hlevel, harg] using hx
    have htimeMP : MeasurePreserving (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ)
        (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) (PParabolic.FunctionSpaces.timeMeasure T) :=
      ⟨measurable_subtype_coe, sourceTime_measureMap_eq T⟩
    have hgradSubtypeRaw := htimeMP.quasiMeasurePreserving.ae hgrad
    have hgradSubtype : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T,
        (z t.val).val.fst.val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => if (u t.val).val.snd x < -(c (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) then
            -(u t.val).val.fst.val.snd x else 0) := by
      filter_upwards [hgradSubtypeRaw] with t ht
      have hlevel := PParabolic.Obstacle.Internal.sourceTimeMovingLevel_agreesOn hT c hc0 t.property
      have hclosed : (⟨t.val, t.property.1.le, t.property.2.le⟩ : Set.Icc (0 : ℝ) T) =
          PParabolic.FunctionSpaces.Evolution.Time.toClosed t := by
        apply Subtype.ext
        rfl
      have harg := congrArg c hclosed
      filter_upwards [ht] with x hx
      simpa only [hlevel, harg] using hx
    have hjoint := sourceMovingTruncation_joint_representatives_product
      p hD T c _hc u z hgradSubtype
    exact ⟨hmem, ⟨z, hz, hgrad', hjoint⟩⟩
  · intro d v
    exact sourceMixedNegativeLevelPart_each_approximant p hD hDb d v
  · intro dseq d vseq v hd hv
    exact sourceMixedNegativeLevelPart_values_tendsto hn p hD hDb dseq d vseq v hd hv
  · intro vseq v hv σ hσ
    exact sourceMixedGraph_values_subsequence_ae p hD vseq v hv σ hσ
  · intro dseq d vseq v j
    exact sourceNegativeLevelPart_mask_term_zero_on_level p hD dseq d vseq v j
  · intro dseq d vseq v hd hv
    exact sourceNegativeLevelPart_second_gradient_term_tendsto p hD dseq d vseq v hd hv

end Wiener
end
