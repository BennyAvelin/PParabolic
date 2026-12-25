/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.Sobolev.Nonlinear.LocalizedChainRule
import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletBanach
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Nonlinear
end Wiener.LocalEnergy.Nonlinear
namespace Wiener.LocalEnergy.Nonlinear.Spatial
end Wiener.LocalEnergy.Nonlinear.Spatial


@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Wiener.LocalEnergy.Nonlinear.Spatial

/-- The zero-trace subspace of full Sobolev classes is the same literal
zero-trace class, with its inherited full Sobolev norm. -/
def _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedZeroTraceSubspaceClassEquiv {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) :
    PParabolic.FunctionSpaces.ZeroTraceClass p ho ≃ₗᵢ[ℝ] PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p ho :=
  { toFun := fun z => ⟨PParabolic.FunctionSpaces.ZeroTraceClass.toSobolev p ho z, by
      change (PParabolic.FunctionSpaces.ZeroTraceClass.toSobolev p ho z).val ∈
        PParabolic.FunctionSpaces.zeroTraceGraph p ho
      exact z.property⟩
    invFun := fun z => ⟨z.val.val, by
      change z.val.val ∈ PParabolic.FunctionSpaces.zeroTraceGraph p ho
      exact z.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    norm_map' := fun _ => rfl }

theorem _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedZeroTraceSubspaceClassEquiv_symm_toSobolev {n : ℕ}
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (ho : IsOpen D)
    (v : PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p ho) :
    PParabolic.FunctionSpaces.ZeroTraceClass.toSobolev p ho
        ((PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedZeroTraceSubspaceClassEquiv p ho).symm v) = v.val := rfl

/-- The localized test as a member of the source gradient-norm space. Its
underlying zero-trace Sobolev class is the literal product q j'(w). -/
noncomputable def _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleSourceVMap {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (ho : IsOpen D)
    (hb : Bornology.IsBounded D) (q : PParabolic.FunctionSpaces.W1pFunction D ∞)
    (hq : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ q.toFun x)
    {K : Set (PParabolic.Space n)} (hK : IsCompact K) (hKD : K ⊆ D)
    (hqK : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, x ∉ K → q.toFun x = 0)
    (j : ℝ → ℝ) (hj : ContDiff ℝ 2 j) (hconv : ConvexOn ℝ univ j)
    {M : ℝ} (hM : ∀ s, |deriv (deriv j) s| ≤ M) :
    PParabolic.Sobolev p ho → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb :=
  (PParabolic.FunctionSpaces.DirichletSpace.classContinuousLinearEquiv
    (hn := hn) (p := p) (ho := ho) (hb := hb)).symm ∘
      (PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedZeroTraceSubspaceClassEquiv p ho).symm ∘
        PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleVMap p ho hb q hq hK hKD hqK j hj hconv hM

theorem _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleSourceVMap_class {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (ho : IsOpen D)
    (hb : Bornology.IsBounded D) (q : PParabolic.FunctionSpaces.W1pFunction D ∞)
    (hq : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ q.toFun x)
    {K : Set (PParabolic.Space n)} (hK : IsCompact K) (hKD : K ⊆ D)
    (hqK : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, x ∉ K → q.toFun x = 0)
    (j : ℝ → ℝ) (hj : ContDiff ℝ 2 j) (hconv : ConvexOn ℝ univ j)
    {M : ℝ} (hM : ∀ s, |deriv (deriv j) s| ≤ M)
    (z : PParabolic.Sobolev p ho) :
    PParabolic.FunctionSpaces.DirichletSpace.classContinuousLinearEquiv
        (hn := hn) (p := p) (ho := ho) (hb := hb)
        (PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleSourceVMap hn p ho hb q hq hK hKD hqK j hj hconv hM z) =
      (PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedZeroTraceSubspaceClassEquiv p ho).symm
        (PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleVMap p ho hb q hq hK hKD hqK j hj hconv hM z) := by
  simp [PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleSourceVMap]

theorem _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleSourceVMap_value_ae {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (ho : IsOpen D)
    (hb : Bornology.IsBounded D) (q : PParabolic.FunctionSpaces.W1pFunction D ∞)
    (hq : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ q.toFun x)
    {K : Set (PParabolic.Space n)} (hK : IsCompact K) (hKD : K ⊆ D)
    (hqK : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, x ∉ K → q.toFun x = 0)
    (j : ℝ → ℝ) (hj : ContDiff ℝ 2 j) (hconv : ConvexOn ℝ univ j)
    {M : ℝ} (hM : ∀ s, |deriv (deriv j) s| ≤ M)
    (z : PParabolic.Sobolev p ho) :
    (PParabolic.FunctionSpaces.ZeroTraceClass.toSobolev p ho
      (PParabolic.FunctionSpaces.DirichletSpace.classContinuousLinearEquiv
        (hn := hn) (p := p) (ho := ho) (hb := hb)
        (PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleSourceVMap hn p ho hb q hq hK hKD hqK j hj hconv hM z))).val.fst =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure D] fun x => q.toFun x * deriv j (z.val.fst x) := by
  rw [PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleSourceVMap_class, PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedZeroTraceSubspaceClassEquiv_symm_toSobolev]
  exact PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleMap_value_ae p ho hb q j hj hM z

theorem _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleSourceVMap_gradient_ae {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (ho : IsOpen D)
    (hb : Bornology.IsBounded D) (q : PParabolic.FunctionSpaces.W1pFunction D ∞)
    (hq : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ q.toFun x)
    {K : Set (PParabolic.Space n)} (hK : IsCompact K) (hKD : K ⊆ D)
    (hqK : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, x ∉ K → q.toFun x = 0)
    (j : ℝ → ℝ) (hj : ContDiff ℝ 2 j) (hconv : ConvexOn ℝ univ j)
    {M : ℝ} (hM : ∀ s, |deriv (deriv j) s| ≤ M)
    (z : PParabolic.Sobolev p ho) :
    (PParabolic.FunctionSpaces.ZeroTraceClass.toSobolev p ho
      (PParabolic.FunctionSpaces.DirichletSpace.classContinuousLinearEquiv
        (hn := hn) (p := p) (ho := ho) (hb := hb)
        (PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleSourceVMap hn p ho hb q hq hK hKD hqK j hj hconv hM z))).val.snd =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
      (q.toFun x * deriv (deriv j) (z.val.fst x)) • z.val.snd x +
        deriv j (z.val.fst x) • PParabolic.HilbertVec.ofVec (q.grad x) := by
  rw [PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleSourceVMap_class, PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedZeroTraceSubspaceClassEquiv_symm_toSobolev]
  exact PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleMap_gradient_ae p ho hb q j hj hM z

private theorem continuous_localizedChainRuleSourceVMap {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (ho : IsOpen D)
    (hb : Bornology.IsBounded D) (q : PParabolic.FunctionSpaces.W1pFunction D ∞)
    (hq : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ q.toFun x)
    {K : Set (PParabolic.Space n)} (hK : IsCompact K) (hKD : K ⊆ D)
    (hqK : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, x ∉ K → q.toFun x = 0)
    (j : ℝ → ℝ) (hj : ContDiff ℝ 2 j) (hconv : ConvexOn ℝ univ j)
    {M : ℝ} (hM : ∀ s, |deriv (deriv j) s| ≤ M) :
    Continuous (PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleSourceVMap hn p ho hb q hq hK hKD hqK j hj hconv hM) := by
  exact (PParabolic.FunctionSpaces.DirichletSpace.classContinuousLinearEquiv
      (hn := hn) (p := p) (ho := ho) (hb := hb)).symm.continuous.comp
    ((PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedZeroTraceSubspaceClassEquiv p ho).symm.continuous.comp
      (PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.continuous_localizedChainRuleVMap p ho hb q hq hK hKD hqK j hj hconv hM))

private theorem localizedChainRuleSourceVMap_norm_le {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (ho : IsOpen D)
    (hb : Bornology.IsBounded D) (q : PParabolic.FunctionSpaces.W1pFunction D ∞)
    (hq : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ q.toFun x)
    {K : Set (PParabolic.Space n)} (hK : IsCompact K) (hKD : K ⊆ D)
    (hqK : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, x ∉ K → q.toFun x = 0)
    (j : ℝ → ℝ) (hj : ContDiff ℝ 2 j) (hconv : ConvexOn ℝ univ j)
    {M : ℝ} (hM : ∀ s, |deriv (deriv j) s| ≤ M)
    (z : PParabolic.Sobolev p ho) :
    ‖PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleSourceVMap hn p ho hb q hq hK hKD hqK j hj hconv hM z‖ ≤
      ‖PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleVMap p ho hb q hq hK hKD hqK j hj hconv hM z‖ := by
  calc
    _ ≤ ‖(PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleSourceVMap hn p ho hb q hq hK hKD hqK j hj hconv hM z).toClass‖ :=
      PParabolic.FunctionSpaces.DirichletSpace.norm_le_norm_toClass _
    _ = ‖PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleVMap p ho hb q hq hK hKD hqK j hj hconv hM z‖ := by
      change ‖PParabolic.FunctionSpaces.DirichletSpace.classContinuousLinearEquiv
        (hn := hn) (p := p) (ho := ho) (hb := hb)
        (PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleSourceVMap hn p ho hb q hq hK hKD hqK j hj hconv hM z)‖ = _
      rw [PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleSourceVMap_class]
      exact (PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedZeroTraceSubspaceClassEquiv p ho).symm.norm_map _

private theorem memLp_localizedChainRuleSourceVMap {n : ℕ} {α : Type*}
    [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] (hn : 2 ≤ n)
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (ho : IsOpen D)
    (hb : Bornology.IsBounded D) (q : PParabolic.FunctionSpaces.W1pFunction D ∞)
    (hq : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ q.toFun x)
    {K : Set (PParabolic.Space n)} (hK : IsCompact K) (hKD : K ⊆ D)
    (hqK : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, x ∉ K → q.toFun x = 0)
    (j : ℝ → ℝ) (hj : ContDiff ℝ 2 j) (hconv : ConvexOn ℝ univ j)
    {M : ℝ} (hM : ∀ s, |deriv (deriv j) s| ≤ M)
    {z : α → PParabolic.Sobolev p ho} (hz : MemLp z p.q μ) :
    MemLp (fun t => PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleSourceVMap hn p ho hb q hq hK hKD hqK
      j hj hconv hM (z t)) p.q μ := by
  have hzV := PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.memLp_localizedChainRuleVMap p ho hb q hq hK hKD hqK
    j hj hconv hM hz
  have hzstrong := (continuous_localizedChainRuleSourceVMap hn p ho hb q hq
    hK hKD hqK j hj hconv hM).comp_aestronglyMeasurable hz.aestronglyMeasurable
  apply hzV.of_le hzstrong
  filter_upwards with t
  exact localizedChainRuleSourceVMap_norm_le hn p ho hb q hq hK hKD hqK
    j hj hconv hM (z t)

/-- The full original-data Bochner and Holder composition for the localized
chain-rule test, on the literal gradient-norm Dirichlet space and its dual. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRule_originalData_outputs {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (ho : IsOpen D)
    (_hDlip : PParabolic.Analysis.HasLipschitzBoundary D) (hb : Bornology.IsBounded D)
    {b T : ℝ} (u : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (q : PParabolic.FunctionSpaces.W1pFunction D ∞)
    (hq : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ q.toFun x)
    {K : Set (PParabolic.Space n)} (hK : IsCompact K) (hKD : K ⊆ D)
    (hqK : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, x ∉ K → q.toFun x = 0)
    (j : ℝ → ℝ) (hj : ContDiff ℝ 2 j) (hconv : ConvexOn ℝ univ j)
    {M : ℝ} (hM : ∀ s, |deriv (deriv j) s| ≤ M)
    (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    AEStronglyMeasurable
        (fun t => PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleSourceVMap hn p ho hb q hq hK hKD hqK
          j hj hconv hM (u t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      MemLp
        (fun t => PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleSourceVMap hn p ho hb q hq hK hKD hqK
          j hj hconv hM (u t)) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      Integrable
        (fun t => |d t (PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleSourceVMap hn p ho hb q hq hK hKD hqK
          j hj hconv hM (u t))|) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, |d t (PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleSourceVMap hn p ho hb q hq
          hK hKD hqK
          j hj hconv hM (u t))| ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
        (eLpNorm d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).toReal *
          (eLpNorm
            (fun t => PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleSourceVMap hn p ho hb q hq
              hK hKD hqK
              j hj hconv hM (u t)) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).toReal := by
  let v := fun t : PParabolic.FunctionSpaces.Evolution.Time b T =>
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleSourceVMap hn p ho hb q hq hK hKD hqK j hj hconv hM (u t)
  have hv := Wiener.LocalEnergy.Nonlinear.Spatial.memLp_localizedChainRuleSourceVMap hn p ho hb q hq hK hKD hqK
    j hj hconv hM hu
  have hstrong := (Wiener.LocalEnergy.Nonlinear.Spatial.continuous_localizedChainRuleSourceVMap hn p ho hb q hq
    hK hKD hqK j hj hconv hM).comp_aestronglyMeasurable hu.aestronglyMeasurable
  have hint : Integrable (fun t => d t (v t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p hd hv
  have habs : Integrable (fun t => |d t (v t)|) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    simpa only [Real.norm_eq_abs] using hint.norm
  have hholder := PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.source_dual_pairing_integral_abs_le
    (V := PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p hd hv
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [v] using hstrong
  · simpa only [v] using hv
  · simpa only [v] using habs
  · simpa only [v] using hholder

end Wiener.LocalEnergy.Nonlinear.Spatial
end
