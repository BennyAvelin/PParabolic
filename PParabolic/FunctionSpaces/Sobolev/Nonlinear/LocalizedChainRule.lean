/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.Sobolev.Nonlinear.WeakCutoff
public import PParabolic.FunctionSpaces.Sobolev.Nonlinear.Continuity
public import PParabolic.FunctionSpaces.Sobolev.ZeroTraceClasses
public import PParabolic.FunctionSpaces.GelfandTriple.GelfandEnergyLimit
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

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace Wiener.LocalEnergy.Nonlinear.Spatial

private theorem sobolevLpPair_norm_le_sum {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (z : PParabolic.FunctionSpaces.SobolevLpPair p D) :
    ‖z‖ ≤ ‖z.fst‖ + ‖z.snd‖ := by
  have heq : z = WithLp.toLp p.q
      (z.fst, (0 : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D))) +
      WithLp.toLp p.q ((0 : Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D)), z.snd) := by
    apply WithLp.ofLp_injective p.q
    exact Prod.ext (by simp) (by simp)
  calc
    ‖z‖ = ‖WithLp.toLp p.q
        (z.fst, (0 : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D))) +
        WithLp.toLp p.q ((0 : Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D)), z.snd)‖ :=
          congrArg norm heq
    _ ≤ ‖WithLp.toLp p.q
        (z.fst, (0 : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)))‖ +
        ‖WithLp.toLp p.q ((0 : Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D)), z.snd)‖ := norm_add_le _ _
    _ = ‖z.fst‖ + ‖z.snd‖ := by
      rw [WithLp.norm_toLp_fst, WithLp.norm_toLp_snd]

theorem _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.w1infty_product_bound_data {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (q : PParabolic.FunctionSpaces.W1pFunction D ∞) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : PParabolic.Sobolev p ho,
      ∃ v : PParabolic.Sobolev p ho,
        (v.val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => q x * z.val.fst x) ∧
        (v.val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
          q x • z.val.snd x + z.val.fst x • PParabolic.HilbertVec.ofVec (q.grad x)) ∧
        ‖v.val.fst‖ + ‖v.val.snd‖ ≤ B * (‖z.val.fst‖ + ‖z.val.snd‖) :=
  PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.exists_bounded_w1infty_product p ho q

/-- The unique full Sobolev class represented by multiplication by the literal
W¹,∞ witness. Its value class determines the Sobolev class, so the existence
result does not select a representative of the source function. -/
noncomputable def _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.w1inftyMultiplierMap {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (q : PParabolic.FunctionSpaces.W1pFunction D ∞) :
    PParabolic.Sobolev p ho → PParabolic.Sobolev p ho := fun z =>
  Classical.choose ((Classical.choose_spec (PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.w1infty_product_bound_data p ho q)).2 z)

private theorem w1inftyMultiplierMap_spec {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (q : PParabolic.FunctionSpaces.W1pFunction D ∞)
    (z : PParabolic.Sobolev p ho) :
    ((PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.w1inftyMultiplierMap p ho q z).val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => q.toFun x * z.val.fst x) ∧
    ((PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.w1inftyMultiplierMap p ho q z).val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => q.toFun x • z.val.snd x +
          z.val.fst x • PParabolic.HilbertVec.ofVec (q.grad x)) ∧
    ‖(PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.w1inftyMultiplierMap p ho q z).val.fst‖ +
      ‖(PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.w1inftyMultiplierMap p ho q z).val.snd‖ ≤
        Classical.choose (PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.w1infty_product_bound_data p ho q) *
          (‖z.val.fst‖ + ‖z.val.snd‖) :=
  Classical.choose_spec ((Classical.choose_spec
    (PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.w1infty_product_bound_data p ho q)).2 z)

private theorem w1inftyMultiplierMap_unique {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (q : PParabolic.FunctionSpaces.W1pFunction D ∞)
    (z v : PParabolic.Sobolev p ho)
    (hv : v.val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => q.toFun x * z.val.fst x) :
    v = PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.w1inftyMultiplierMap p ho q z := by
  apply PParabolic.Sobolev.value_injective p ho
  exact Lp.ext (hv.trans (w1inftyMultiplierMap_spec p ho q z).1.symm)

private theorem w1inftyMultiplierMap_continuous {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (q : PParabolic.FunctionSpaces.W1pFunction D ∞) :
    Continuous (PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.w1inftyMultiplierMap p ho q) := by
  let B := Classical.choose (PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.w1infty_product_bound_data p ho q)
  have hB : 0 ≤ B := (Classical.choose_spec (PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.w1infty_product_bound_data p ho q)).1
  have hLip : LipschitzWith (Real.toNNReal (2 * B))
      (PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.w1inftyMultiplierMap p ho q) := by
    apply LipschitzWith.of_dist_le_mul
    intro z₁ z₂
    have hprod := (Classical.choose_spec
      (PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.w1infty_product_bound_data p ho q)).2 (z₁ - z₂)
    obtain ⟨v, hv, hg, hnorm⟩ := hprod
    have hspec₁ := w1inftyMultiplierMap_spec p ho q z₁
    have hspec₂ := w1inftyMultiplierMap_spec p ho q z₂
    have heq : PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.w1inftyMultiplierMap p ho q z₁ -
        PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.w1inftyMultiplierMap p ho q z₂ = v := by
      apply PParabolic.Sobolev.value_injective p ho
      change WithLp.fst ((PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.w1inftyMultiplierMap p ho q z₁).val -
        (PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.w1inftyMultiplierMap p ho q z₂).val) = WithLp.fst v.val
      rw [WithLp.sub_fst]
      apply Lp.ext
      filter_upwards [Lp.coeFn_sub (PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.w1inftyMultiplierMap p ho q z₁).val.fst
          (PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.w1inftyMultiplierMap p ho q z₂).val.fst,
        hspec₁.1, hspec₂.1, hv,
        Lp.coeFn_sub z₁.val.fst z₂.val.fst] with x hsub h₁ h₂ hδ hsubz
      change (WithLp.fst v.val) x =
        q.toFun x * (WithLp.fst (z₁.val - z₂.val)) x at hδ
      rw [WithLp.sub_fst] at hδ
      rw [hsub, Pi.sub_apply, h₁, h₂, hδ, hsubz, Pi.sub_apply]
      ring
    have hnormv : ‖v‖ ≤ 2 * B * ‖z₁ - z₂‖ := by
      have hfst : ‖(z₁ - z₂).val.fst‖ ≤ ‖z₁ - z₂‖ :=
        WithLp.norm_fst_le _ (z₁ - z₂).val
      have hsnd : ‖(z₁ - z₂).val.snd‖ ≤ ‖z₁ - z₂‖ :=
        WithLp.norm_snd_le _ (z₁ - z₂).val
      calc
        ‖v‖ ≤ ‖v.val.fst‖ + ‖v.val.snd‖ := sobolevLpPair_norm_le_sum p v.val
        _ ≤ B * (‖(z₁ - z₂).val.fst‖ + ‖(z₁ - z₂).val.snd‖) := hnorm
        _ ≤ B * (2 * ‖z₁ - z₂‖) :=
          mul_le_mul_of_nonneg_left (by nlinarith [hfst, hsnd]) hB
        _ = 2 * B * ‖z₁ - z₂‖ := by ring
    change dist (PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.w1inftyMultiplierMap p ho q z₁)
      (PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.w1inftyMultiplierMap p ho q z₂) ≤ Real.toNNReal (2 * B) * dist z₁ z₂
    rw [dist_eq_norm, dist_eq_norm, heq]
    change ‖v‖ ≤ (Real.toNNReal (2 * B) : ℝ) * ‖z₁ - z₂‖
    have hKco : (Real.toNNReal (2 * B) : ℝ) = 2 * B :=
      Real.coe_toNNReal _ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hB)
    rw [hKco]
    exact hnormv
  exact hLip.continuous

/-- The full localized test map, before restricting its values to the closed
zero-trace subspace. -/
noncomputable def _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleMap {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (q : PParabolic.FunctionSpaces.W1pFunction D ∞) (j : ℝ → ℝ) (hj : ContDiff ℝ 2 j)
    {M : ℝ} (hM : ∀ s, |deriv (deriv j) s| ≤ M) :
    PParabolic.Sobolev p ho → PParabolic.Sobolev p ho :=
  PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.w1inftyMultiplierMap p ho q ∘
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.composition hb (deriv j) hj.deriv' hM

private theorem continuous_localizedChainRuleMap {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (q : PParabolic.FunctionSpaces.W1pFunction D ∞) (j : ℝ → ℝ) (hj : ContDiff ℝ 2 j)
    {M : ℝ} (hM : ∀ s, |deriv (deriv j) s| ≤ M) :
    Continuous (PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleMap p ho hb q j hj hM) :=
  (w1inftyMultiplierMap_continuous p ho q).comp
    (PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.continuous_composition hb (deriv j) hj.deriv' hM)

theorem _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleMap_value_ae {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (q : PParabolic.FunctionSpaces.W1pFunction D ∞) (j : ℝ → ℝ) (hj : ContDiff ℝ 2 j)
    {M : ℝ} (hM : ∀ s, |deriv (deriv j) s| ≤ M)
    (z : PParabolic.Sobolev p ho) :
    ((PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleMap p ho hb q j hj hM z).val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => q.toFun x * deriv j (z.val.fst x)) := by
  filter_upwards [(Wiener.LocalEnergy.Nonlinear.Spatial.w1inftyMultiplierMap_spec p ho q
      (PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.composition hb (deriv j) hj.deriv' hM z)).1,
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.composition_value_ae hb (deriv j) hj.deriv' hM z] with x hm hc
  exact hm.trans (congrArg (fun r : ℝ => q.toFun x * r) hc)

theorem _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleMap_gradient_ae {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (q : PParabolic.FunctionSpaces.W1pFunction D ∞) (j : ℝ → ℝ) (hj : ContDiff ℝ 2 j)
    {M : ℝ} (hM : ∀ s, |deriv (deriv j) s| ≤ M)
    (z : PParabolic.Sobolev p ho) :
    ((PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleMap p ho hb q j hj hM z).val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => (q.toFun x * deriv (deriv j) (z.val.fst x)) • z.val.snd x +
        deriv j (z.val.fst x) • PParabolic.HilbertVec.ofVec (q.grad x)) := by
  filter_upwards [(Wiener.LocalEnergy.Nonlinear.Spatial.w1inftyMultiplierMap_spec p ho q
      (PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.composition hb (deriv j) hj.deriv' hM z)).2.1,
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.composition_value_ae hb (deriv j) hj.deriv' hM z,
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.composition_gradient_ae hb (deriv j) hj.deriv' hM z] with x hm hc hg
  change (PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.w1inftyMultiplierMap p ho q
    (PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.composition hb (deriv j) hj.deriv' hM z)).val.snd x = _
  simpa only [hc, hg, smul_smul] using hm

theorem _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleMap_hasZeroTrace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (q : PParabolic.FunctionSpaces.W1pFunction D ∞) (hq : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ q.toFun x)
    {K : Set (PParabolic.Space n)} (hK : IsCompact K) (hKD : K ⊆ D)
    (hqK : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, x ∉ K → q.toFun x = 0)
    (j : ℝ → ℝ) (hj : ContDiff ℝ 2 j) (hconv : ConvexOn ℝ univ j)
    {M : ℝ} (hM : ∀ s, |deriv (deriv j) s| ≤ M)
    (z : PParabolic.Sobolev p ho) :
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleMap p ho hb q j hj hM z ∈ PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p ho := by
  obtain ⟨C, hC, hsource⟩ := PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.exists_localized_sobolev_test p D ho hb q hq M (deriv j 0)
  obtain ⟨hderiv, htest⟩ := hsource j hj hconv rfl hM K hK hKD hqK
  obtain ⟨w, hwv, hwg, hws, hnorm⟩ := htest z
  have heq : PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleMap p ho hb q j hj hM z =
      PParabolic.FunctionSpaces.ZeroTraceClass.toSobolev p ho w := by
    apply PParabolic.Sobolev.value_injective p ho
    apply Lp.ext
    filter_upwards [PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleMap_value_ae p ho hb q j hj hM z,
      hwv] with x hm hw
    change (PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleMap p ho hb q j hj hM z).val.fst x = w.val.fst x
    rw [hm, hw]
  rw [heq]
  change PParabolic.FunctionSpaces.ZeroTraceClass.toSobolev p ho w ∈ PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p ho
  change w.val ∈ PParabolic.FunctionSpaces.zeroTraceGraph p ho
  exact w.property

noncomputable def _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleVMap {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (q : PParabolic.FunctionSpaces.W1pFunction D ∞) (hq : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ q.toFun x)
    {K : Set (PParabolic.Space n)} (hK : IsCompact K) (hKD : K ⊆ D)
    (hqK : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, x ∉ K → q.toFun x = 0)
    (j : ℝ → ℝ) (hj : ContDiff ℝ 2 j) (hconv : ConvexOn ℝ univ j)
    {M : ℝ} (hM : ∀ s, |deriv (deriv j) s| ≤ M) :
    PParabolic.Sobolev p ho → ↥(PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p ho) := fun z =>
  ⟨PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleMap p ho hb q j hj hM z,
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleMap_hasZeroTrace p ho hb q hq hK hKD hqK j hj hconv hM z⟩

theorem _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.continuous_localizedChainRuleVMap {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (q : PParabolic.FunctionSpaces.W1pFunction D ∞) (hq : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ q.toFun x)
    {K : Set (PParabolic.Space n)} (hK : IsCompact K) (hKD : K ⊆ D)
    (hqK : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, x ∉ K → q.toFun x = 0)
    (j : ℝ → ℝ) (hj : ContDiff ℝ 2 j) (hconv : ConvexOn ℝ univ j)
    {M : ℝ} (hM : ∀ s, |deriv (deriv j) s| ≤ M) :
    Continuous (PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleVMap p ho hb q hq hK hKD hqK j hj hconv hM) :=
  (Wiener.LocalEnergy.Nonlinear.Spatial.continuous_localizedChainRuleMap p ho hb q j hj hM).subtype_mk _

private theorem localizedChainRuleVMap_growth {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (q : PParabolic.FunctionSpaces.W1pFunction D ∞) (hq : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ q.toFun x)
    {K : Set (PParabolic.Space n)} (hK : IsCompact K) (hKD : K ⊆ D)
    (hqK : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, x ∉ K → q.toFun x = 0)
    (j : ℝ → ℝ) (hj : ContDiff ℝ 2 j) (hconv : ConvexOn ℝ univ j)
    {M : ℝ} (hM : ∀ s, |deriv (deriv j) s| ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : PParabolic.Sobolev p ho,
      ‖PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleVMap p ho hb q hq hK hKD hqK j hj hconv hM z‖ ≤
        C * (1 + ‖z‖) := by
  obtain ⟨C, hC, hsource⟩ :=
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.exists_localized_sobolev_test p D ho hb q hq M (deriv j 0)
  obtain ⟨_, htest⟩ := hsource j hj hconv rfl hM K hK hKD hqK
  refine ⟨C, hC, fun z => ?_⟩
  obtain ⟨w, hwv, _, _, hnorm⟩ := htest z
  have heq : PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleMap p ho hb q j hj hM z =
      PParabolic.FunctionSpaces.ZeroTraceClass.toSobolev p ho w := by
    apply PParabolic.Sobolev.value_injective p ho
    apply Lp.ext
    filter_upwards [PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleMap_value_ae p ho hb q j hj hM z,
      hwv] with x hm hw
    change (PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleMap p ho hb q j hj hM z).val.fst x = w.val.fst x
    rw [hm, hw]
  change ‖PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleMap p ho hb q j hj hM z‖ ≤ C * (1 + ‖z‖)
  rw [heq]
  calc
    ‖PParabolic.FunctionSpaces.ZeroTraceClass.toSobolev p ho w‖ = ‖w‖ :=
      (PParabolic.FunctionSpaces.ZeroTraceClass.toSobolev p ho).norm_map w
    _ ≤ ‖w.val.fst‖ + ‖w.val.snd‖ := sobolevLpPair_norm_le_sum p w.val
    _ ≤ C * (1 + ‖z‖) := hnorm

private theorem aestronglyMeasurable_localizedChainRuleVMap {n : ℕ} {α : Type*}
    [MeasurableSpace α] {μ : Measure α} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (q : PParabolic.FunctionSpaces.W1pFunction D ∞) (hq : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ q.toFun x)
    {K : Set (PParabolic.Space n)} (hK : IsCompact K) (hKD : K ⊆ D)
    (hqK : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, x ∉ K → q.toFun x = 0)
    (j : ℝ → ℝ) (hj : ContDiff ℝ 2 j) (hconv : ConvexOn ℝ univ j)
    {M : ℝ} (hM : ∀ s, |deriv (deriv j) s| ≤ M)
    {z : α → PParabolic.Sobolev p ho} (hz : AEStronglyMeasurable z μ) :
    AEStronglyMeasurable
      (fun t => PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleVMap p ho hb q hq hK hKD hqK j hj hconv hM (z t)) μ :=
  (PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.continuous_localizedChainRuleVMap p ho hb q hq hK hKD hqK j hj hconv hM).comp_aestronglyMeasurable hz

theorem _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.memLp_localizedChainRuleVMap {n : ℕ} {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (q : PParabolic.FunctionSpaces.W1pFunction D ∞) (hq : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ q.toFun x)
    {K : Set (PParabolic.Space n)} (hK : IsCompact K) (hKD : K ⊆ D)
    (hqK : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, x ∉ K → q.toFun x = 0)
    (j : ℝ → ℝ) (hj : ContDiff ℝ 2 j) (hconv : ConvexOn ℝ univ j)
    {M : ℝ} (hM : ∀ s, |deriv (deriv j) s| ≤ M)
    {z : α → PParabolic.Sobolev p ho} (hz : MemLp z p.q μ) :
    MemLp
      (fun t => PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleVMap p ho hb q hq hK hKD hqK j hj hconv hM (z t))
      p.q μ := by
  obtain ⟨C, hC, hgrowth⟩ :=
    Wiener.LocalEnergy.Nonlinear.Spatial.localizedChainRuleVMap_growth p ho hb q hq hK hKD hqK j hj hconv hM
  apply ((hz.norm.const_mul C).add (memLp_const C)).of_le
    ((PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.continuous_localizedChainRuleVMap p ho hb q hq hK hKD hqK j hj hconv hM).comp_aestronglyMeasurable hz.aestronglyMeasurable)
  filter_upwards with t
  have hrhs : ‖((fun s => C * ‖z s‖) + (fun _ : α => C)) t‖ =
      C * ‖z t‖ + C := by
    change |C * ‖z t‖ + C| = C * ‖z t‖ + C
    rw [abs_of_nonneg (add_nonneg (mul_nonneg hC (norm_nonneg _)) hC)]
  calc
    ‖PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleVMap p ho hb q hq hK hKD hqK j hj hconv hM (z t)‖ ≤
        C * (1 + ‖z t‖) := hgrowth (z t)
    _ = C * ‖z t‖ + C := by ring
    _ = ‖((fun s => C * ‖z s‖) + (fun _ : α => C)) t‖ := hrhs.symm

theorem _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.source_dual_pairing_integral_abs_le {b T : ℝ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (p : PParabolic.Exponent)
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → StrongDual ℝ V}
    {v : PParabolic.FunctionSpaces.Evolution.Time b T → V}
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hv : MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, |d t (v t)| ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
      (eLpNorm d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).toReal *
        (eLpNorm v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).toReal := by
  let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  have hi : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => |d t (v t)|)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    simpa only [Real.norm_eq_abs] using
      (PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p hd hv).norm
  have hp : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => ‖d t‖ * ‖v t‖)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := hd.norm.integrable_mul hv.norm
  calc
    _ ≤ ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, ‖d t‖ * ‖v t‖ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T :=
      integral_mono_ae hi hp (Eventually.of_forall fun t => by
        calc
          |d t (v t)| = ‖d t (v t)‖ := by simp [Real.norm_eq_abs]
          _ ≤ ‖d t‖ * ‖v t‖ := (d t).le_opNorm (v t))
    _ ≤ (eLpNorm d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).toReal *
        (eLpNorm v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).toReal :=
      PParabolic.FunctionSpaces.Internal.Evolution.integral_norm_mul_norm_le_time_Lp p hd hv

end Wiener.LocalEnergy.Nonlinear.Spatial
end
