/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/-
The mixed-graph closure argument adapts the actual-representative and
fa204022015498dd797ce41beeac14eed7c63082.  The local all-p Euclidean Poincare
estimate gives one route for every exponent, without an exponent case split.
-/
module

public import PParabolic.FunctionSpaces.Sobolev.Energy.SpacePoincare
public import PParabolic.FunctionSpaces.Sobolev.ZeroTraceClosure
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
namespace Wiener
end Wiener
namespace Wiener.EnergySpace
end Wiener.EnergySpace


/-! Strong limits in the literal Euclidean-gradient/L2-value graph. -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

noncomputable section

namespace Wiener.EnergySpace

private def coordinateCLM {n : ℕ} (i : Fin n) : PParabolic.HilbertVec n →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).comp
    (PParabolic.HilbertVec.continuousLinearEquivVec n).toContinuousLinearMap

/-- A strong limit of the actual value and gradient classes is represented by
one genuine zero-trace Sobolev witness. Poincare and Lp completeness produce
the strong-p value limit internally; uniqueness in measure identifies it
with the supplied L2 limit. -/
private theorem exists_of_tendsto
    {n : ℕ} [NeZero n] {D : Set (PParabolic.Space n)}
    (hDopen : IsOpen D) (hDbounded : Bornology.IsBounded D) (p : PParabolic.Exponent)
    (wSeq : ℕ → PParabolic.FunctionSpaces.EnergySpace p D) (v : PParabolic.FunctionSpaces.ValueLp D) (g : PParabolic.FunctionSpaces.GradientLp p D)
    (hv : Tendsto (fun k => (wSeq k).value) atTop (𝓝 v))
    (hg : Tendsto (fun k => (wSeq k).gradient) atTop (𝓝 g)) :
    ∃ w : PParabolic.FunctionSpaces.EnergySpace p D, w.value = v ∧ w.gradient = g := by
  classical
  let μ := PParabolic.FunctionSpaces.spatialMeasure D
  choose uSeq huvalue hugrad using fun k => (wSeq k).represents
  have hpcauchy := PParabolic.FunctionSpaces.EnergySpace.cauchySeq_valueLp_of_gradient hDopen hDbounded p wSeq
    hg.cauchySeq
  obtain ⟨f, hf⟩ := cauchySeq_tendsto_of_complete hpcauchy
  have hfm : MemLp (f : PParabolic.Space n → ℝ) p.q μ := Lp.memLp f
  have hfp : Tendsto (fun k => eLpNorm
      (fun x => (uSeq k).toW1pFunction.toFun x - f x) p.q μ) atTop (𝓝 0) := by
    have ht := (Lp.tendsto_Lp_iff_tendsto_eLpNorm
      (fun k => (wSeq k).value_memLp.toLp ((wSeq k).value : PParabolic.Space n → ℝ))
      (f : PParabolic.Space n → ℝ) hfm).1 (by simpa only [Lp.toLp_coeFn] using hf)
    apply ht.congr
    intro k
    apply eLpNorm_congr_ae
    filter_upwards [(wSeq k).value_memLp.coeFn_toLp, huvalue k] with x hx hu
    simp only [Pi.sub_apply, hx, hu]
  have hv2 : Tendsto (fun k => eLpNorm
      (fun x => (uSeq k).toW1pFunction.toFun x - v x) 2 μ) atTop (𝓝 0) := by
    have ht := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'
      (fun k => (wSeq k).value) v).1 hv
    apply ht.congr
    intro k
    exact eLpNorm_congr_ae ((huvalue k).sub EventuallyEq.rfl)
  have hseqm (k : ℕ) : AEStronglyMeasurable
      (uSeq k).toW1pFunction.toFun μ :=
    (uSeq k).toW1pFunction.memLp.aestronglyMeasurable
  have hpf : TendstoInMeasure μ (fun k => (uSeq k).toW1pFunction.toFun) atTop f :=
    tendstoInMeasure_of_tendsto_eLpNorm
      (ne_of_gt (zero_lt_one.trans_le (inferInstance : Fact (1 ≤ p.q)).out))
      hseqm hfm.aestronglyMeasurable hfp
  have h2v : TendstoInMeasure μ (fun k => (uSeq k).toW1pFunction.toFun) atTop v :=
    tendstoInMeasure_of_tendsto_eLpNorm (by simp : (2 : ℝ≥0∞) ≠ 0)
      hseqm (Lp.memLp v).aestronglyMeasurable hv2
  have hfv : (f : PParabolic.Space n → ℝ) =ᵐ[μ] v := tendstoInMeasure_ae_unique hpf h2v
  have hfm2 : MemLp (f : PParabolic.Space n → ℝ) 2 μ := (memLp_congr_ae hfv).2 (Lp.memLp v)
  let Du : PParabolic.Space n → PParabolic.Space n := fun x i => g x i
  have hDu (i : Fin n) : MemLp (fun x => Du x i) p.q μ :=
    (coordinateCLM i).comp_memLp' (Lp.memLp g)
  have hgrad (i : Fin n) : Tendsto (fun k => eLpNorm
      (fun x => (uSeq k).toW1pFunction.grad x i - Du x i) p.q μ)
      atTop (𝓝 0) := by
    let T := (coordinateCLM i).compLpL p.q μ
    have ht : Tendsto (fun k => T (wSeq k).gradient) atTop (𝓝 (T g)) :=
      T.continuous.continuousAt.tendsto.comp hg
    have hlim : T g = (hDu i).toLp (fun x => Du x i) := by
      apply Lp.ext
      exact ((coordinateCLM i).coeFn_compLpL g).trans (hDu i).coeFn_toLp.symm
    rw [hlim] at ht
    have hs := (Lp.tendsto_Lp_iff_tendsto_eLpNorm
      (fun k => T (wSeq k).gradient) (fun x => Du x i) (hDu i)).1 ht
    apply hs.congr
    intro k
    apply eLpNorm_congr_ae
    filter_upwards [(coordinateCLM i).coeFn_compLpL (wSeq k).gradient,
      hugrad k] with x hx hu
    change T (wSeq k).gradient x - Du x i =
      (uSeq k).toW1pFunction.grad x i - Du x i
    rw [hx, hu]
    rfl
  obtain ⟨u, huv, hug⟩ := PParabolic.FunctionSpaces.Internal.exists_w10p_of_eLpNorm_tendsto p hfm hDu uSeq hfp hgrad
  have hum2 : MemLp u.toW1pFunction.toFun 2 μ := huv.symm ▸ hfm2
  refine ⟨PParabolic.FunctionSpaces.EnergySpace.ofWitness p u hum2, ?_, ?_⟩
  · apply Lp.ext
    exact (PParabolic.FunctionSpaces.EnergySpace.value_ofWitness p u hum2).trans (huv ▸ hfv)
  · apply Lp.ext
    have heq : (fun x => PParabolic.HilbertVec.ofVec (u.toW1pFunction.grad x)) =
        (g : PParabolic.Space n → PParabolic.HilbertVec n) := by
      rw [hug]
    exact (PParabolic.FunctionSpaces.EnergySpace.gradient_ofWitness p u hum2).trans (Filter.EventuallyEq.of_eq heq)

/-- Joint Cauchy control of the L2 values and Euclidean Lp gradients gives
one admissible limit. No completeness instance on the graph is assumed. -/
theorem _root_.PParabolic.FunctionSpaces.EnergySpace.exists_limit_of_cauchy
    {n : ℕ} [NeZero n] {D : Set (PParabolic.Space n)}
    (hDopen : IsOpen D) (hDbounded : Bornology.IsBounded D) (p : PParabolic.Exponent)
    (wSeq : ℕ → PParabolic.FunctionSpaces.EnergySpace p D)
    (hv : CauchySeq (fun k => (wSeq k).value))
    (hg : CauchySeq (fun k => (wSeq k).gradient)) :
    ∃ w : PParabolic.FunctionSpaces.EnergySpace p D,
      Tendsto (fun k => (wSeq k).value) atTop (𝓝 w.value) ∧
      Tendsto (fun k => (wSeq k).gradient) atTop (𝓝 w.gradient) := by
  obtain ⟨v, hvlim⟩ := cauchySeq_tendsto_of_complete hv
  obtain ⟨g, hglim⟩ := cauchySeq_tendsto_of_complete hg
  obtain ⟨w, hwv, hwg⟩ := Wiener.EnergySpace.exists_of_tendsto hDopen hDbounded p wSeq v g hvlim hglim
  exact ⟨w, hwv.symm ▸ hvlim, hwg.symm ▸ hglim⟩

end Wiener.EnergySpace
end
