/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.ParabolicSobolev.Data.Graphs
public import PParabolic.Analysis.ConjugateExponent
public import PParabolic.Analysis.LpDuality.Representation
public import Mathlib.MeasureTheory.Function.Holder
import PParabolic.FunctionSpaces.Sobolev.Energy.Space
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import Mathlib.MeasureTheory.Measure.NullMeasurable
import PParabolic.Analysis.LpDuality.InnerPairing
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity


/-! The homogeneous whole-space distributional graph as a closed linear subspace. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace Wiener.Resolutivity

noncomputable def _root_.PParabolic.FunctionSpaces.Internal.Resolutivity.graphCoordinateCLM {n : ℕ} (i : Fin n) :
    PParabolic.HilbertVec n →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).comp
    (PParabolic.HilbertVec.continuousLinearEquivVec n).toContinuousLinearMap

noncomputable def _root_.PParabolic.FunctionSpaces.Internal.Resolutivity.graphTestOperator {n : ℕ} (p : PParabolic.Exponent)
    (i : Fin n) (φ : PParabolic.Space n → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    WithLp 1 (Lp ℝ 2 (volume : Measure (PParabolic.Space n)) ×
      Lp (PParabolic.HilbertVec n) p.q (volume : Measure (PParabolic.Space n))) →L[ℝ] ℝ := by
  let hDcont : Continuous (fun x => (fderiv ℝ φ x) (PParabolic.FunctionSpaces.Internal.basisVec i)) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  let hDc : HasCompactSupport (fun x => (fderiv ℝ φ x) (PParabolic.FunctionSpaces.Internal.basisVec i)) :=
    hc.fderiv_apply (𝕜 := ℝ) (PParabolic.FunctionSpaces.Internal.basisVec i)
  let hD : MemLp (fun x => (fderiv ℝ φ x) (PParabolic.FunctionSpaces.Internal.basisVec i)) 2 volume :=
    hDcont.memLp_of_hasCompactSupport hDc
  let hφp : MemLp φ (ENNReal.ofReal p.conjugate) volume :=
    hφ.continuous.memLp_of_hasCompactSupport hc
  let hDlp : Lp ℝ 2 volume := hD.toLp _
  let hφlp : Lp ℝ (ENNReal.ofReal p.conjugate) volume := hφp.toLp _
  letI : ENNReal.HolderConjugate 2 2 := by
    simpa only [ENNReal.ofReal_ofNat] using Real.HolderConjugate.two_two.ennrealOfReal
  let first : Lp ℝ 2 volume →L[ℝ] ℝ :=
    (ContinuousLinearMap.mul ℝ ℝ).lpPairing volume 2 2 hDlp
  letI : Fact (1 ≤ ENNReal.ofReal p.conjugate) := by
    refine ⟨?_⟩
    rw [← p.dual_q]
    exact (inferInstance : Fact (1 ≤ p.dual.q)).out
  letI : ENNReal.HolderConjugate (ENNReal.ofReal p.conjugate) p.q := by
    simpa only [p.dual_q] using p.holder_conjugate.symm
  let second : Lp (PParabolic.HilbertVec n) p.q volume →L[ℝ] ℝ :=
    ((ContinuousLinearMap.mul ℝ ℝ).lpPairing volume
      (ENNReal.ofReal p.conjugate) p.q hφlp).comp
      ((PParabolic.FunctionSpaces.Internal.Resolutivity.graphCoordinateCLM i).compLpL p.q volume)
  exact (first.comp (WithLp.fstL 1 ℝ (Lp ℝ 2 volume)
      (Lp (PParabolic.HilbertVec n) p.q volume))) +
    (second.comp (WithLp.sndL 1 ℝ (Lp ℝ 2 volume)
      (Lp (PParabolic.HilbertVec n) p.q volume)))

private theorem graphTestOperator_apply {n : ℕ} (p : PParabolic.Exponent)
    (i : Fin n) (φ : PParabolic.Space n → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
    (z : WithLp 1 (Lp ℝ 2 (volume : Measure (PParabolic.Space n)) ×
      Lp (PParabolic.HilbertVec n) p.q (volume : Measure (PParabolic.Space n)))) :
    PParabolic.FunctionSpaces.Internal.Resolutivity.graphTestOperator p i φ hφ hc z =
      (∫ x, (z.fst x) * (fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i)) ∂volume) +
      (∫ x, (z.snd x i) * φ x ∂volume) := by
  have hDcont : Continuous (fun x => (fderiv ℝ φ x) (PParabolic.FunctionSpaces.Internal.basisVec i)) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDc : HasCompactSupport (fun x => (fderiv ℝ φ x) (PParabolic.FunctionSpaces.Internal.basisVec i)) :=
    hc.fderiv_apply (𝕜 := ℝ) (PParabolic.FunctionSpaces.Internal.basisVec i)
  have hD : MemLp (fun x => (fderiv ℝ φ x) (PParabolic.FunctionSpaces.Internal.basisVec i)) 2 volume :=
    hDcont.memLp_of_hasCompactSupport hDc
  have hφp : MemLp φ (ENNReal.ofReal p.conjugate) volume :=
    hφ.continuous.memLp_of_hasCompactSupport hc
  dsimp [PParabolic.FunctionSpaces.Internal.Resolutivity.graphTestOperator]
  simp only [add_apply, ContinuousLinearMap.comp_apply, WithLp.fstL_apply,
    WithLp.sndL_apply]
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  congr 1
  · apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp hD] with x hx
    rw [hx]
    exact mul_comm ((fderiv ℝ φ x) (PParabolic.FunctionSpaces.Internal.basisVec i)) (z.fst x)
  · apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp hφp,
      ContinuousLinearMap.coeFn_compLpL (PParabolic.FunctionSpaces.Internal.Resolutivity.graphCoordinateCLM i) z.snd] with x hφx hx
    rw [hφx, hx]
    change φ x * (z.snd x i) = (z.snd x i) * φ x
    exact mul_comm _ _

private theorem graphTestOperator_zero_iff {n : ℕ} (p : PParabolic.Exponent)
    (i : Fin n) (φ : PParabolic.Space n → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
    (z : WithLp 1 (Lp ℝ 2 (volume : Measure (PParabolic.Space n)) ×
      Lp (PParabolic.HilbertVec n) p.q (volume : Measure (PParabolic.Space n)))) :
    PParabolic.FunctionSpaces.Internal.Resolutivity.graphTestOperator p i φ hφ hc z = 0 ↔
      ∫ x in Set.univ, (z.fst : PParabolic.Space n → ℝ) x *
          (fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i)) ∂volume =
        -∫ x in Set.univ, (fun x => z.snd x i) x * φ x ∂volume := by
  rw [graphTestOperator_apply]
  simp only [setIntegral_univ]
  constructor <;> intro h <;> linarith

/-- The exact distributional-gradient graph inside the mixed `L² × Lᵖ` ambient carrier. -/
noncomputable def _root_.PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule {n : ℕ} (p : PParabolic.Exponent) :
    Submodule ℝ (WithLp 1 (Lp ℝ 2 (volume : Measure (PParabolic.Space n)) ×
      Lp (PParabolic.HilbertVec n) p.q (volume : Measure (PParabolic.Space n)))) :=
  ⨅ i : Fin n, ⨅ φ : PParabolic.Space n → ℝ,
    ⨅ hφ : ContDiff ℝ (⊤ : ℕ∞) φ, ⨅ hc : HasCompactSupport φ,
      (PParabolic.FunctionSpaces.Internal.Resolutivity.graphTestOperator p i φ hφ hc).ker

theorem _root_.PParabolic.FunctionSpaces.Resolutivity.mem_wholeSpaceHomogeneousGraphSubmodule_iff {n : ℕ}
    (p : PParabolic.Exponent)
    (z : WithLp 1 (Lp ℝ 2 (volume : Measure (PParabolic.Space n)) ×
      Lp (PParabolic.HilbertVec n) p.q (volume : Measure (PParabolic.Space n)))) :
    z ∈ PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule p ↔
      PParabolic.FunctionSpaces.HasWeakGradientOn Set.univ (z.fst : PParabolic.Space n → ℝ)
        (fun x i => z.snd x i) := by
  simp only [PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule, Submodule.mem_iInf, LinearMap.mem_ker]
  constructor
  · intro hz i φ hφ hc hs
    exact (Wiener.Resolutivity.graphTestOperator_zero_iff p i φ hφ hc z).mp (hz i φ hφ hc)
  · intro hz i φ hφ hc
    exact (Wiener.Resolutivity.graphTestOperator_zero_iff p i φ hφ hc z).mpr (hz i φ hφ hc (by simp))

theorem _root_.PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceHomogeneousGraph_closed_linear_and_value_injective
    {n : ℕ} (_hn : 1 ≤ n) (p : PParabolic.Exponent) :
    IsClosed (PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule (n := n) p : Set
      (WithLp 1 (Lp ℝ 2 (volume : Measure (PParabolic.Space n)) ×
        Lp (PParabolic.HilbertVec n) p.q (volume : Measure (PParabolic.Space n))))) ∧
    (∀ z, z ∈ PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule (n := n) p ↔
      PParabolic.FunctionSpaces.HasWeakGradientOn Set.univ (z.fst : PParabolic.Space n → ℝ)
        (fun x i => z.snd x i)) ∧
    Function.Injective (fun z : PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule (n := n) p => z.val.fst) := by
  constructor
  · change IsClosed ((⨅ i : Fin n, ⨅ φ : PParabolic.Space n → ℝ,
      ⨅ hφ : ContDiff ℝ (⊤ : ℕ∞) φ, ⨅ hc : HasCompactSupport φ,
        (PParabolic.FunctionSpaces.Internal.Resolutivity.graphTestOperator p i φ hφ hc).ker : Submodule ℝ
          (WithLp 1 (Lp ℝ 2 (volume : Measure (PParabolic.Space n)) ×
            Lp (PParabolic.HilbertVec n) p.q (volume : Measure (PParabolic.Space n))))) : Set
          (WithLp 1 (Lp ℝ 2 (volume : Measure (PParabolic.Space n)) ×
            Lp (PParabolic.HilbertVec n) p.q (volume : Measure (PParabolic.Space n)))))
    simp only [Submodule.coe_iInf]
    apply isClosed_iInter
    intro i
    apply isClosed_iInter
    intro φ
    apply isClosed_iInter
    intro hφ
    apply isClosed_iInter
    intro hc
    exact (PParabolic.FunctionSpaces.Internal.Resolutivity.graphTestOperator p i φ hφ hc).isClosed_ker
  constructor
  · intro z
    exact PParabolic.FunctionSpaces.Resolutivity.mem_wholeSpaceHomogeneousGraphSubmodule_iff (n := n) p z
  · intro u v huv
    have huWeak : PParabolic.FunctionSpaces.HasWeakGradientOn Set.univ (u.val.fst : PParabolic.Space n → ℝ)
        (fun x i => u.val.snd x i) :=
      (PParabolic.FunctionSpaces.Resolutivity.mem_wholeSpaceHomogeneousGraphSubmodule_iff (n := n) p u.val).mp u.property
    have hvWeak : PParabolic.FunctionSpaces.HasWeakGradientOn Set.univ (v.val.fst : PParabolic.Space n → ℝ)
        (fun x i => v.val.snd x i) :=
      (PParabolic.FunctionSpaces.Resolutivity.mem_wholeSpaceHomogeneousGraphSubmodule_iff (n := n) p v.val).mp v.property
    let hu : PParabolic.FunctionSpaces.Internal.WholeSpaceHomogeneousGraph (n := n) p := ⟨u.val, huWeak⟩
    let hv : PParabolic.FunctionSpaces.Internal.WholeSpaceHomogeneousGraph (n := n) p := ⟨v.val, hvWeak⟩
    have huv' : hu = hv := by
      apply PParabolic.FunctionSpaces.Internal.wholeSpaceHomogeneousGraph_value_injective p
      exact huv
    have hbase : u.val = v.val := by
      simpa only [hu, hv] using congrArg Subtype.val huv'
    exact Subtype.ext hbase

end Wiener.Resolutivity
