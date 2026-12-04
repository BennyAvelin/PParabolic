/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.Sobolev.SobolevWitness
public import PParabolic.FunctionSpaces.Sobolev.SobolevZero
public import PParabolic.Analysis.ConjugateExponent
public import PParabolic.Equation.Operator.Euler.Equation
public import PParabolic.FunctionSpaces.Sobolev.Multiplier.PowerCutoff
public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval

import PParabolic.Regularity.Degenerate.ReplacementFlux.ShiftedPower
import PParabolic.Regularity.Degenerate.ReplacementFlux.ProductCutoff
import PParabolic.Regularity.Degenerate.ReplacementFlux.TimeDerivative
import PParabolic.FunctionSpaces.Sobolev.GlobalSobolevChain
import PParabolic.Regularity.Degenerate.ReplacementFlux.RawPowerDensities
import PParabolic.Regularity.Degenerate.ReplacementFlux.ClosedRange
import PParabolic.FunctionSpaces.TimeDependent.StandardAnalysis
import PParabolic.FunctionSpaces.TimeDependent.JointRepresentatives
import PParabolic.Existence.Rothe.Variational.EulerEnergy
import PParabolic.Equation.Evolution.HomogeneousDistribution
import PParabolic.Regularity.Nonlinear.Time.LocalizedConvexBalance
import PParabolic.Regularity.LocalEnergy.Nonlinear.Spatial.LocalizedConvexTest

/-! Reusable cutoff constructions, integrability estimates, and the exact localized balance for shifted powers. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology BoundedContinuousFunction ContDiff

namespace PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Spatial

open FunctionSpaces FunctionSpaces.Evolution

private theorem exists_shiftedPower_cutoff {n : ℕ} (p : Exponent)
    {D : Set (Space n)} (η : Space n → ℝ)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hcη : HasCompactSupport η)
    (hη0 : ∀ x, 0 ≤ η x) :
    ∃ Q : FunctionSpaces.W1pFunction D ⊤,
      Q.toFun = FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoff p η ∧
      (∀ x, 0 ≤ Q.toFun x) ∧ HasCompactSupport Q.toFun ∧
      (∀ x, HilbertVec.ofVec (Q.grad x) =
        (p.val * η x ^ (p.val - 1)) • FunctionSpaces.smoothSpatialGradient η x) := by
  let q := FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoff p η
  have hq : ContDiff ℝ 1 q :=
    FunctionSpaces.Internal.LocalEnergy.Spatial.contDiff_powerCutoff p hη
  have hcq : HasCompactSupport q :=
    FunctionSpaces.Internal.LocalEnergy.Spatial.hasCompactSupport_powerCutoff p hcη
  have hqMem : MemLp q ⊤ volume := hq.continuous.memLp_top_of_hasCompactSupport hcq volume
  have hgradMem (i : Fin n) :
      MemLp (fun x => (fderiv ℝ q x) (FunctionSpaces.Internal.basisVec i)) ⊤ volume := by
    have hcont : Continuous (fun x => (fderiv ℝ q x) (FunctionSpaces.Internal.basisVec i)) :=
      (hq.continuous_fderiv (by norm_num)).clm_apply continuous_const
    have hcompact : HasCompactSupport
        (fun x => (fderiv ℝ q x) (FunctionSpaces.Internal.basisVec i)) :=
      hcq.fderiv_apply (𝕜 := ℝ) (FunctionSpaces.Internal.basisVec i)
    exact hcont.memLp_top_of_hasCompactSupport hcompact volume
  have hweak : FunctionSpaces.HasWeakGradientOn D q
      (fun x i => (fderiv ℝ q x) (FunctionSpaces.Internal.basisVec i)) := by
    apply FunctionSpaces.Internal.CompactSobolev.weakGradient_mono (Set.subset_univ D)
    intro i
    exact FunctionSpaces.Internal.HasWeakPartialDerivOn.of_contDiff_univ (i := i) hq
  let Q : FunctionSpaces.W1pFunction D ⊤ :=
    { toFun := q
      grad := fun x i => (fderiv ℝ q x) (FunctionSpaces.Internal.basisVec i)
      memLp := hqMem.restrict D
      gradMemLp := fun i => (hgradMem i).restrict D
      hasWeakGradient := hweak }
  refine ⟨Q, rfl, ?_, hcq, ?_⟩
  · intro x
    exact FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoff_nonneg p η hη0 x
  · intro x
    change HilbertVec.ofVec
        (fun i => (fderiv ℝ q x) (FunctionSpaces.Internal.basisVec i)) = _
    change FunctionSpaces.smoothSpatialGradient q x = _
    exact FunctionSpaces.Internal.LocalEnergy.Spatial.gradient_powerCutoff p hη x

/-- ((manuscript, `bridge:localized-chain-rule`)): construct the shifted-power primitive, the
physical `W^{1,\infty}` spatial cutoff, the zero-origin collar with horizon `τ+1` and width
`δ/4`, and its separated time/spatial cutoff. The returned cutoff and primitive data contain no
nonlinear test or balance premise. -/
theorem exists_shiftedPower_cutoff_test
    (p : Exponent) (_hp2 : 2 < p.val)
    (β ε M γ δ τ : ℝ)
    (hβ : 0 < β) (_hβ1 : β < 1) (hε : 0 < ε) (hM : 0 ≤ M)
    (hγ : 0 < γ) (hδ : 0 < δ) (_hδτ : δ < τ)
    {n : ℕ} (_hn : 1 ≤ n)
    {D : Set (Space n)} (_hD : IsOpen D) (_hDb : Bornology.IsBounded D)
    (η : Space n → ℝ) (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hcη : HasCompactSupport η) (hsη : tsupport η ⊆ D)
    (hη01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1) :
    ∃ J G : ℝ → ℝ, ∃ A : ℝ,
      (∀ s, HasDerivAt J (G s) s) ∧
      ContDiff ℝ 2 J ∧ ContDiff ℝ 1 G ∧ ConvexOn ℝ univ J ∧
      0 ≤ A ∧ (∀ s, |deriv G s| ≤ A) ∧
      (∀ s ∈ Icc 0 M,
        J s = (s + ε) ^ (1 + β) / (1 + β) ∧
        G s = (s + ε) ^ β ∧ deriv G s = β * (s + ε) ^ (β - 1)) ∧
      (IsCompact (tsupport η) ∧ tsupport η ⊆ D) ∧
      (∃ Q : FunctionSpaces.W1pFunction D ⊤,
        Q.toFun = FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoff p η ∧
        (∀ x, 0 ≤ Q.toFun x) ∧ HasCompactSupport Q.toFun ∧
        (∀ x, HilbertVec.ofVec (Q.grad x) =
          (p.val * η x ^ (p.val - 1)) • FunctionSpaces.smoothSpatialGradient η x) ∧
        (∀ x, x ∉ tsupport η → Q.toFun x = 0)) ∧
      (∃ a : ℝ → ℝ,
        ContDiff ℝ 1 a ∧
        (∀ t, t ≤ δ / 4 → a t = 0) ∧
        (∀ t ∈ Icc 0 (τ + 1), 0 ≤ a t ∧ a t ≤ t ^ γ) ∧
        (∀ t ∈ Icc (δ / 2) (τ + 1), a t = t ^ γ) ∧
        (∀ t ∈ Ioo (δ / 2) (τ + 1), deriv a t = γ * t ^ (γ - 1)) ∧
        (∀ t ∈ Icc δ τ,
          a t = t ^ γ ∧ deriv a t = γ * t ^ (γ - 1)) ∧
        (∃ q : ℝ → Space n →ᵇ ℝ,
          ∃ dq : ℝ → Space n →ᵇ HilbertVec n,
            ContDiff ℝ 1 q ∧ Continuous dq ∧
            (∀ t x, q t x = a t * η x ^ p.val) ∧
            (∀ t x, dq t x =
              (a t * p.val * η x ^ (p.val - 1)) • FunctionSpaces.smoothSpatialGradient η x) ∧
            (∀ t, ContDiff ℝ 1 (q t : Space n → ℝ)) ∧
            (∀ t, HasCompactSupport (q t : Space n → ℝ)) ∧
            (∀ t, tsupport (q t : Space n → ℝ) ⊆ D) ∧
            (∀ t x, dq t x = FunctionSpaces.smoothSpatialGradient (q t) x) ∧
            (∀ t, 0 ≤ a t → ∀ x, 0 ≤ q t x))) := by
  obtain ⟨J, G, A, hJ, hG, hmono, hA, hAbound, hagree⟩ :=
    Regularity.Internal.Necessity.exists_shifted_power_extension β ε M hβ hε hM
  have hderivJ : deriv J = G := funext fun s => (hJ s).deriv
  have hJ2 : ContDiff ℝ 2 J := by
    rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun s => (hJ s).differentiableAt, ?_, ?_⟩
    · simp
    · rw [hderivJ]
      exact hG
  have hJconvex : ConvexOn ℝ univ J :=
    (hderivJ.symm ▸ hmono).convexOn_univ_of_deriv (fun s => (hJ s).differentiableAt)
  obtain ⟨a, ha, hzero, hbound, heq, haderiv⟩ :=
    Regularity.Internal.Necessity.exists_collared_time_power_with_derivative
      0 (τ + 1) γ (δ / 4) hγ (by positivity)
  have hzero' : ∀ t, t ≤ δ / 4 → a t = 0 := by
    intro t ht
    have ht' : t ≤ 0 + δ / 4 := by linarith
    simpa using hzero t ht'
  have hbound' : ∀ t ∈ Icc 0 (τ + 1), 0 ≤ a t ∧ a t ≤ t ^ γ := by
    simpa using hbound
  have heq' : ∀ t ∈ Icc (δ / 2) (τ + 1), a t = t ^ γ := by
    intro t ht
    have ht' : t ∈ Icc (0 + 2 * (δ / 4)) (τ + 1) := by
      constructor <;> nlinarith [ht.1, ht.2]
    simpa only [show 0 + 2 * (δ / 4) = δ / 2 by ring, sub_zero] using heq t ht'
  have haderiv' : ∀ t ∈ Ioo (δ / 2) (τ + 1), deriv a t = γ * t ^ (γ - 1) := by
    intro t ht
    have ht' : t ∈ Ioo (0 + 2 * (δ / 4)) (τ + 1) := by
      constructor <;> nlinarith [ht.1, ht.2]
    simpa only [show 0 + 2 * (δ / 4) = δ / 2 by ring, sub_zero] using haderiv t ht'
  have hclosed : ∀ t ∈ Icc δ τ, a t = t ^ γ ∧ deriv a t = γ * t ^ (γ - 1) := by
    intro t ht
    have hhalf : δ / 2 < δ := by nlinarith [hδ]
    have hlow : δ / 2 < t := hhalf.trans_le ht.1
    have hupp : t < τ + 1 := lt_of_le_of_lt ht.2 (by linarith)
    have hval := heq' t ⟨hlow.le, hupp.le⟩
    have hder := haderiv' t ⟨hlow, hupp⟩
    exact ⟨hval, hder⟩
  obtain ⟨q, dq, hqt, hdqc, hqv, hdqv, hqc, hcq, hsq, hdq, hq0⟩ :=
    Regularity.Internal.Necessity.exists_time_power_spatial_cutoff
      p η hη hcη hsη (fun x => (hη01 x).1) a ha
  have hK : IsCompact (tsupport η) := hcη.isCompact
  obtain ⟨Q, hQval, hQnonneg, hQcompact, hQgrad⟩ :=
    exists_shiftedPower_cutoff (D := D) p η hη hcη (fun x => (hη01 x).1)
  have hQzero : ∀ x, x ∉ tsupport η → Q.toFun x = 0 := by
    intro x hx
    have hηx : η x = 0 := by
      have hnot : x ∉ Function.support η := fun hxs => hx (subset_closure hxs)
      exact Function.notMem_support.mp hnot
    rw [hQval, FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoff, hηx,
      Real.zero_rpow p.pos.ne']
  refine ⟨J, G, A, hJ, hJ2, hG, hJconvex, hA, hAbound, hagree, ?_, ?_, ?_⟩
  · exact ⟨hK, hsη⟩
  · exact ⟨Q, hQval, hQnonneg, hQcompact, hQgrad, hQzero⟩
  · refine ⟨a, ha, hzero', hbound', heq', haderiv', hclosed, ?_⟩
    exact ⟨q, dq, hqt, hdqc, hqv, hdqv, hqc, hcq, hsq, hdq, hq0⟩

/-- ((manuscript, `bridge:weighted-power-test`; `bridge:localized-chain-rule`)): the four literal
shifted-power densities are integrable for the supplied joint representatives, and each actual
closed-time H endpoint primitive is finite, nonnegative, and bounded. -/
theorem integrable_weighted_shiftedPower_densities
    (p : Exponent) (hp2 : 2 < p.val)
    (β γ : ℝ) (hβ : 0 < β) (hβ1 : β < 1) (hγ : 0 < γ)
    {n : ℕ} (_hn : 1 ≤ n)
    {D : Set (Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (δ τ : ℝ) (hδ : 0 < δ) (hδτ : δ < τ)
    (U : HPath D δ τ) (u : Time δ τ → Sobolev p ho)
    (_d : Time δ τ → StrongDual ℝ (SobolevZero p ho))
    (hu : MemLp u p.q (timeMeasure δ τ))
    (_hd : MemLp _d p.dual.q (timeMeasure δ τ))
    (huU : ∀ᵐ t ∂timeMeasure δ τ,
      (u t).val.fst =ᵐ[spatialMeasure D] (U.interior t : Space n → ℝ))
    (_hderiv : ∀ φ : SobolevZero p ho, ∀ ψ : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioo δ τ →
      (∫ t, (∫ x, U.interior t x * φ.val.fst x ∂spatialMeasure D) * deriv ψ t.val
        ∂timeMeasure δ τ) = -(∫ t, _d t φ * ψ t.val ∂timeMeasure δ τ))
    (v : Space n × Time δ τ → ℝ) (G : Space n × Time δ τ → HilbertVec n)
    (hv : AEStronglyMeasurable v (spaceTimeMeasure D δ τ))
    (hG : AEStronglyMeasurable G (spaceTimeMeasure D δ τ))
    (hvu : ∀ᵐ t ∂timeMeasure δ τ,
      (fun x => v (x,t)) =ᵐ[spatialMeasure D] ((u t).val.fst : Space n → ℝ))
    (hGu : ∀ᵐ t ∂timeMeasure δ τ,
      (fun x => G (x,t)) =ᵐ[spatialMeasure D] ((u t).val.snd : Space n → HilbertVec n))
    (_heq : ∀ φ : Space n × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ D ×ˢ Ioo δ τ →
      (∫ xt, -v xt * deriv (fun s => φ (xt.1,s)) xt.2.val +
        inner ℝ (Equation.pFlux p (G xt))
          (smoothSpatialGradient (fun x => φ (x,xt.2.val)) xt.1)
          ∂spaceTimeMeasure D δ τ) = 0)
    (M : ℝ) (hM : 0 ≤ M)
    (hr : ∀ᵐ t ∂timeMeasure δ τ, ∀ᵐ x ∂spatialMeasure D,
      0 ≤ (u t).val.fst x ∧ (u t).val.fst x ≤ M)
    (η : Space n → ℝ) (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hcη : HasCompactSupport η) (_hsη : tsupport η ⊆ D)
    (hη01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1)
    (ε : ℝ) (hε : 0 < ε) :
    let L := fun xt : Space n × Time δ τ =>
      xt.2.val ^ γ * (v xt + ε) ^ (β - 1) *
        ‖G xt‖ ^ p.val * (η xt.1) ^ p.val
    let X := fun xt : Space n × Time δ τ =>
      xt.2.val ^ γ * (v xt + ε) ^ β * (η xt.1) ^ (p.val - 1) *
        inner ℝ (Equation.pFlux p (G xt)) (smoothSpatialGradient η xt.1)
    let Y := fun xt : Space n × Time δ τ =>
      xt.2.val ^ (γ - 1) * (v xt + ε) ^ (1 + β) * (η xt.1) ^ p.val
    let R := fun xt : Space n × Time δ τ =>
      xt.2.val ^ γ * (v xt + ε) ^ (p.val - 1 + β) *
        ‖smoothSpatialGradient η xt.1‖ ^ p.val
    Integrable L (spaceTimeMeasure D δ τ) ∧
    Integrable X (spaceTimeMeasure D δ τ) ∧
    Integrable Y (spaceTimeMeasure D δ τ) ∧
    Integrable R (spaceTimeMeasure D δ τ) ∧
    ∀ s : ClosedTime δ τ,
      Integrable (fun x => (U s x + ε) ^ (1 + β) * (η x) ^ p.val)
        (spatialMeasure D) ∧
      (∀ᵐ x ∂spatialMeasure D,
        0 ≤ (U s x + ε) ^ (1 + β) * (η x) ^ p.val ∧
        (U s x + ε) ^ (1 + β) * (η x) ^ p.val ≤ (M + ε) ^ (1 + β)) := by
  let μ := spaceTimeMeasure D δ τ
  let μD := spatialMeasure D
  let : IsFiniteMeasure μD := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure μ := by
    dsimp [μ, spaceTimeMeasure]
    infer_instance
  let a : ℝ → ℝ := fun _ => 1
  have ha : ContDiff ℝ 1 a := contDiff_const
  obtain ⟨V,Gv,hE,hsections,hvr,hrawL,hrawR,hrawPair⟩ :=
    Regularity.Internal.Necessity.exists_raw_integrable_shifted_power_densities
      p ho hb u hu M hM hr η hη hcη hη01 a ha β ε hβ hβ1.le hε
  have hV := Equation.Internal.LocalEnergy.Weak.Trace.memLp_on_spaceTime hE.value_memLp
  have hGv := Equation.Internal.LocalEnergy.Weak.Trace.memLp_on_spaceTime hE.gradient_memLp
  have hVsec : ∀ᵐ t ∂timeMeasure δ τ, ∀ᵐ x ∂μD,
      V (x,t.val) = v (x,t) := by
    filter_upwards [hsections, hvu] with t hs hvt
    filter_upwards [hs.1, hvt] with x hx hxt
    exact hx.trans hxt.symm
  have hGsec : ∀ᵐ t ∂timeMeasure δ τ, ∀ᵐ x ∂μD,
      Gv (x,t.val) = G (x,t) := by
    filter_upwards [hsections, hGu] with t hs hgt
    filter_upwards [hs.2, hgt] with x hx hxt
    exact hx.trans hxt.symm
  have hVprod : (fun y : Space n × Time δ τ => V (y.1,y.2.val)) =ᵐ[μ]
      (fun y => v (y.1,y.2)) :=
    FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_eq_of_spatial_sections
      hV.aestronglyMeasurable hv hVsec
  have hGprod : (fun y : Space n × Time δ τ => Gv (y.1,y.2.val)) =ᵐ[μ]
      (fun y => G (y.1,y.2)) :=
    FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_eq_of_spatial_sections
      hGv.aestronglyMeasurable hG hGsec
  have hvRange : ∀ᵐ y ∂μ, 0 ≤ v (y.1,y.2) ∧ v (y.1,y.2) ≤ M := by
    filter_upwards [hVprod, hvr] with y he hrange
    rw [he] at hrange
    exact hrange
  let w : Space n × Time δ τ → ℝ := fun y => y.2.val ^ γ
  have hwm : AEStronglyMeasurable w μ := by
    exact (Real.continuous_rpow_const hγ.le).comp_aestronglyMeasurable
      (continuous_subtype_val.comp continuous_snd).aestronglyMeasurable
  have hwb : ∀ᵐ y ∂μ, ‖w y‖ ≤ τ ^ γ := by
    filter_upwards [] with y
    rw [Real.norm_of_nonneg (Real.rpow_nonneg
      (le_of_lt (lt_trans hδ y.2.property.1)) _)]
    exact Real.rpow_le_rpow (le_of_lt (lt_trans hδ y.2.property.1))
      (le_of_lt y.2.property.2) hγ.le
  have hrawL' : Integrable
      (fun y : Space n × Time δ τ =>
        (V (y.1,y.2.val)+ε)^(β-1) * ‖Gv (y.1,y.2.val)‖^p.val * (η y.1)^p.val) μ := by
    simpa only [a, one_mul] using hrawL
  have hL0 : Integrable
      (fun y : Space n × Time δ τ =>
        (v (y.1,y.2)+ε)^(β-1) * ‖G (y.1,y.2)‖^p.val * (η y.1)^p.val) μ := by
    apply hrawL'.congr
    filter_upwards [hVprod,hGprod] with y hvy hgy
    rw [hvy,hgy]
  have hL : Integrable
      (fun y : Space n × Time δ τ =>
        y.2.val^γ * (v (y.1,y.2)+ε)^(β-1) *
          ‖G (y.1,y.2)‖^p.val * (η y.1)^p.val) μ := by
    have hi := hL0.bdd_mul hwm hwb
    apply hi.congr
    filter_upwards [] with y
    dsimp [w]
    ring
  have hrawR' : Integrable
      (fun y : Space n × Time δ τ =>
        β^(1-p.val) * (V (y.1,y.2.val)+ε)^(p.val-1+β) *
          ‖smoothSpatialGradient η y.1‖^p.val) μ := by
    simpa only [a, one_mul] using hrawR
  have hrawR0 : Integrable
      (fun y : Space n × Time δ τ =>
        (V (y.1,y.2.val)+ε)^(p.val-1+β) *
          ‖smoothSpatialGradient η y.1‖^p.val) μ := by
    have hdiv := hrawR'.div_const (β^(1-p.val))
    have hc : β^(1-p.val) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hβ _)
    apply hdiv.congr
    filter_upwards [] with y
    simp only [div_eq_mul_inv]
    field_simp [hc]
  have hR0 : Integrable
      (fun y : Space n × Time δ τ =>
        (v (y.1,y.2)+ε)^(p.val-1+β) *
          ‖smoothSpatialGradient η y.1‖^p.val) μ := by
    apply hrawR0.congr
    filter_upwards [hVprod] with y hvy
    rw [hvy]
  have hR : Integrable
      (fun y : Space n × Time δ τ =>
        y.2.val^γ * (v (y.1,y.2)+ε)^(p.val-1+β) *
          ‖smoothSpatialGradient η y.1‖^p.val) μ :=
    by
      have hi := hR0.bdd_mul hwm hwb
      apply hi.congr
      filter_upwards [] with y
      dsimp [w]
      ring
  let F : Space n × Time δ τ → ℝ := fun y =>
    inner ℝ (Equation.pFlux p (Gv (y.1,y.2.val)))
      ((1 * (η y.1)^p.val * β * (V (y.1,y.2.val)+ε)^(β-1)) • Gv (y.1,y.2.val) +
        (V (y.1,y.2.val)+ε)^β •
          ((1 * p.val * (η y.1)^(p.val-1)) • smoothSpatialGradient η y.1))
  have hmain : Integrable
      (fun y : Space n × Time δ τ =>
        inner ℝ (Equation.pFlux p (Gv (y.1,y.2.val)))
          ((1 * (η y.1)^p.val * β * (V (y.1,y.2.val)+ε)^(β-1)) •
            Gv (y.1,y.2.val))) μ := by
    have hscale := hrawL'.const_mul β
    apply hscale.congr
    filter_upwards [] with y
    rw [inner_smul_right]
    have hself : inner ℝ (Equation.pFlux p (Gv (y.1,y.2.val))) (Gv (y.1,y.2.val)) =
        ‖Gv (y.1,y.2.val)‖^p.val :=
      (real_inner_comm _ _).trans (Equation.Internal.inner_self_pFlux p _)
    rw [hself]
    ring
  let X0 : Space n × Time δ τ → ℝ := fun y =>
    (V (y.1,y.2.val)+ε)^β * (η y.1)^(p.val-1) *
      inner ℝ (Equation.pFlux p (Gv (y.1,y.2.val))) (smoothSpatialGradient η y.1)
  have hX0 : Integrable X0 μ := by
    have hdiv := (hrawPair.sub hmain).div_const p.val
    have hpv : p.val ≠ 0 := ne_of_gt (lt_trans zero_lt_two hp2)
    apply hdiv.congr
    filter_upwards [] with y
    dsimp [F, X0]
    simp only [one_mul, inner_add_right, inner_smul_right]
    have hself : inner ℝ (Equation.pFlux p (Gv (y.1,y.2.val))) (Gv (y.1,y.2.val)) =
        ‖Gv (y.1,y.2.val)‖^p.val :=
      (real_inner_comm _ _).trans (Equation.Internal.inner_self_pFlux p _)
    rw [hself]
    field_simp [hpv]
    ring
  have hX0rep : Integrable
      (fun y : Space n × Time δ τ =>
        (v (y.1,y.2)+ε)^β * (η y.1)^(p.val-1) *
          inner ℝ (Equation.pFlux p (G (y.1,y.2))) (smoothSpatialGradient η y.1)) μ := by
    apply hX0.congr
    filter_upwards [hVprod,hGprod] with y hvy hgy
    change (V (y.1,y.2.val)+ε)^β * (η y.1)^(p.val-1) *
      inner ℝ (Equation.pFlux p (Gv (y.1,y.2.val))) (smoothSpatialGradient η y.1) = _
    rw [hvy,hgy]
  have hX : Integrable
      (fun y : Space n × Time δ τ =>
        y.2.val^γ * (v (y.1,y.2)+ε)^β * (η y.1)^(p.val-1) *
          inner ℝ (Equation.pFlux p (G (y.1,y.2))) (smoothSpatialGradient η y.1)) μ := by
    have hi := hX0rep.bdd_mul hwm hwb
    apply hi.congr
    filter_upwards [] with y
    dsimp [w]
    ring
  have hTimeSingContinuous : Continuous (fun t : Time δ τ => t.val^(γ-1)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (Real.continuousAt_rpow_const t.val (γ-1)
      (Or.inl (ne_of_gt (lt_trans hδ t.property.1)))).comp
        continuous_subtype_val.continuousAt
  have hTimeSingMeas : AEStronglyMeasurable
      (fun y : Space n × Time δ τ => y.2.val^(γ-1)) μ :=
    (hTimeSingContinuous.comp continuous_snd).aestronglyMeasurable
  let Kγ : ℝ := max (δ^(γ-1)) (τ^(γ-1))
  have hKγ : 0 ≤ Kγ := le_max_of_le_left (Real.rpow_nonneg (le_of_lt hδ) _)
  have hTimeSingBound : ∀ᵐ y ∂μ, ‖y.2.val^(γ-1)‖ ≤ Kγ := by
    filter_upwards [] with y
    rw [Real.norm_of_nonneg (Real.rpow_nonneg
      (le_of_lt (lt_trans hδ y.2.property.1)) _)]
    by_cases he : 0 ≤ γ-1
    · exact le_trans
        (Real.rpow_le_rpow (le_of_lt (lt_trans hδ y.2.property.1))
          (le_of_lt y.2.property.2) he)
        (le_max_right _ _)
    · exact le_trans
        (Real.rpow_le_rpow_of_nonpos hδ y.2.property.1.le (le_of_not_ge he))
        (le_max_left _ _)
  have hvpowMeas : AEStronglyMeasurable
      (fun y : Space n × Time δ τ => (v (y.1,y.2)+ε)^(1+β)) μ :=
    Regularity.Internal.Necessity.aestronglyMeasurable_shifted_power μ hv
      (hvRange.mono fun _ h => h.1) hε (1+β)
  have hvpowBound : ∀ᵐ y ∂μ,
      ‖(v (y.1,y.2)+ε)^(1+β)‖ ≤ (M+ε)^(1+β) := by
    filter_upwards [hvRange] with y hy
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [hy.1,hε]) _)]
    exact Real.rpow_le_rpow (by linarith [hy.1,hε]) (by linarith [hy.2])
      (by linarith [hβ])
  have hetaPowMeas : AEStronglyMeasurable
      (fun y : Space n × Time δ τ => (η y.1)^p.val) μ :=
    (Real.continuous_rpow_const p.pos.le).comp_aestronglyMeasurable
      ((hη.continuous.comp continuous_fst).aestronglyMeasurable)
  have hetaPowBound : ∀ᵐ y ∂μ, ‖(η y.1)^p.val‖ ≤ 1 := by
    filter_upwards [ae_of_all μ (fun y => hη01 y.1)] with y hy
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hy.1 _)]
    exact Real.rpow_le_one hy.1 hy.2 p.pos.le
  have hYmeas : AEStronglyMeasurable
      (fun y : Space n × Time δ τ =>
        y.2.val^(γ-1) * (v (y.1,y.2)+ε)^(1+β) * (η y.1)^p.val) μ :=
    (hTimeSingMeas.mul hvpowMeas).mul hetaPowMeas
  have hYbound : ∀ᵐ y ∂μ,
      ‖y.2.val^(γ-1) * (v (y.1,y.2)+ε)^(1+β) * (η y.1)^p.val‖ ≤
        Kγ * (M+ε)^(1+β) := by
    filter_upwards [hTimeSingBound,hvpowBound,hetaPowBound,hvRange] with y ht hu heta hy
    have htn : 0 ≤ y.2.val^(γ-1) := Real.rpow_nonneg
      (le_of_lt (lt_trans hδ y.2.property.1)) _
    have hun : 0 ≤ (v (y.1,y.2)+ε)^(1+β) :=
      Real.rpow_nonneg (by linarith [hy.1,hε]) _
    have hetan : 0 ≤ (η y.1)^p.val := Real.rpow_nonneg (hη01 y.1).1 _
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg htn hun) hetan)]
    have hta : y.2.val^(γ-1) ≤ Kγ := by
      simpa only [Real.norm_of_nonneg htn] using ht
    have hua : (v (y.1,y.2)+ε)^(1+β) ≤ (M+ε)^(1+β) := by
      simpa only [Real.norm_of_nonneg hun] using hu
    have hetaUpper : (η y.1)^p.val ≤ 1 := by
      simpa only [Real.norm_of_nonneg hetan] using heta
    have hheightNonneg : 0 ≤ (M+ε)^(1+β) :=
      Real.rpow_nonneg (by linarith [hM,hε]) _
    calc
      y.2.val^(γ-1) * (v (y.1,y.2)+ε)^(1+β) * (η y.1)^p.val
          ≤ Kγ * (M+ε)^(1+β) * 1 := by
            calc
              _ ≤ (Kγ * (v (y.1,y.2)+ε)^(1+β)) * (η y.1)^p.val := by
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hta hun) hetan
              _ ≤ (Kγ * (M+ε)^(1+β)) * (η y.1)^p.val := by
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hua hKγ) hetan
              _ ≤ (Kγ * (M+ε)^(1+β)) * 1 :=
                mul_le_mul_of_nonneg_left hetaUpper (mul_nonneg hKγ hheightNonneg)
      _ = Kγ * (M+ε)^(1+β) := mul_one _
  have hY : Integrable
      (fun y : Space n × Time δ τ =>
        y.2.val^(γ-1) * (v (y.1,y.2)+ε)^(1+β) * (η y.1)^p.val) μ :=
    Integrable.of_bound hYmeas (Kγ * (M+ε)^(1+β)) hYbound
  have hHr : ∀ᵐ t ∂timeMeasure δ τ, ∀ᵐ x ∂μD,
      0 ≤ U.interior t x ∧ U.interior t x ≤ M := by
    filter_upwards [hr,huU] with t hrt htu
    filter_upwards [hrt,htu] with x hx hxu
    rw [← hxu]
    exact hx
  have hclosed := Regularity.Internal.hPath_closed_range hδτ U hHr
  have hEndpoint : ∀ s : ClosedTime δ τ,
      Integrable (fun x => (U s x + ε)^(1+β) * (η x)^p.val) μD ∧
      (∀ᵐ x ∂μD,
        0 ≤ (U s x + ε)^(1+β) * (η x)^p.val ∧
        (U s x + ε)^(1+β) * (η x)^p.val ≤ (M+ε)^(1+β)) := by
    intro s
    have hsrange := hclosed s
    have hpowMeas : AEStronglyMeasurable (fun x : Space n => (U s x + ε)^(1+β)) μD :=
      Regularity.Internal.Necessity.aestronglyMeasurable_shifted_power μD
        (Lp.aestronglyMeasurable (U s)) (hsrange.mono fun _ h => h.1) hε (1+β)
    have hetaMeas : AEStronglyMeasurable (fun x : Space n => (η x)^p.val) μD :=
      (Real.continuous_rpow_const p.pos.le).comp_aestronglyMeasurable
        hη.continuous.aestronglyMeasurable
    have hmeas : AEStronglyMeasurable
        (fun x : Space n => (U s x + ε)^(1+β) * (η x)^p.val) μD := hpowMeas.mul hetaMeas
    have hbound : ∀ᵐ x ∂μD,
        ‖(U s x + ε)^(1+β) * (η x)^p.val‖ ≤ (M+ε)^(1+β) := by
      filter_upwards [hsrange] with x hx
      have hpow : 0 ≤ (U s x + ε)^(1+β) :=
        Real.rpow_nonneg (by linarith [hx.1,hε]) _
      have heta : 0 ≤ (η x)^p.val := Real.rpow_nonneg (hη01 x).1 _
      rw [Real.norm_of_nonneg (mul_nonneg hpow heta)]
      calc
        (U s x + ε)^(1+β) * (η x)^p.val
            ≤ (M+ε)^(1+β) * 1 := by
              have hpowUpper : (U s x + ε)^(1+β) ≤ (M+ε)^(1+β) :=
                Real.rpow_le_rpow (by linarith [hx.1,hε])
                  (by linarith [hx.2]) (by linarith [hβ])
              have hetaUpper := Real.rpow_le_one (hη01 x).1 (hη01 x).2 p.pos.le
              exact le_trans
                (mul_le_mul_of_nonneg_right hpowUpper heta)
                (mul_le_mul_of_nonneg_left hetaUpper
                  (Real.rpow_nonneg (by linarith [hM,hε]) _))
        _ = (M+ε)^(1+β) := mul_one _
    have hnonneg : ∀ᵐ x ∂μD,
        0 ≤ (U s x + ε)^(1+β) * (η x)^p.val := by
      filter_upwards [hsrange] with x hx
      exact mul_nonneg (Real.rpow_nonneg (by linarith [hx.1,hε]) _)
        (Real.rpow_nonneg (hη01 x).1 _)
    have hupper : ∀ᵐ x ∂μD,
        (U s x + ε)^(1+β) * (η x)^p.val ≤ (M+ε)^(1+β) := by
      filter_upwards [hnonneg,hbound] with x hx hxb
      rwa [Real.norm_of_nonneg hx] at hxb
    exact ⟨Integrable.of_bound hmeas ((M+ε)^(1+β)) hbound,
      hnonneg.and hupper⟩
  exact ⟨hL,hX,hY,hR,hEndpoint⟩

/-- ((manuscript, `bridge:localized-chain-rule`)): the canonical common-time equation and the
weighted scalar chain identity give the exact shifted-power balance in every positive dimension.
The four raw densities are integrable, and both actual closed-H endpoint powers are retained. -/
theorem weighted_shiftedPower_balance
    (p : Exponent) (hp2 : 2 < p.val)
    (β γ : ℝ) (hβ : 0 < β) (hβ1 : β < 1) (hγ : 0 < γ)
    {n : ℕ} (hn : 1 ≤ n)
    {D : Set (Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (δ τ : ℝ) (hδ : 0 < δ) (hδτ : δ < τ)
    (U : HPath D δ τ) (u : Time δ τ → Sobolev p ho)
    (d : Time δ τ → StrongDual ℝ (SobolevZero p ho))
    (hu : MemLp u p.q (timeMeasure δ τ))
    (hd : MemLp d p.dual.q (timeMeasure δ τ))
    (huU : ∀ᵐ t ∂timeMeasure δ τ,
      (u t).val.fst =ᵐ[spatialMeasure D] (U.interior t : Space n → ℝ))
    (hderiv : ∀ φ : SobolevZero p ho, ∀ ψ : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioo δ τ →
      (∫ t, (∫ x, U.interior t x * φ.val.fst x ∂spatialMeasure D) * deriv ψ t.val
        ∂timeMeasure δ τ) = -(∫ t, d t φ * ψ t.val ∂timeMeasure δ τ))
    (v : Space n × Time δ τ → ℝ) (G : Space n × Time δ τ → HilbertVec n)
    (hv : AEStronglyMeasurable v (spaceTimeMeasure D δ τ))
    (hG : AEStronglyMeasurable G (spaceTimeMeasure D δ τ))
    (hvu : ∀ᵐ t ∂timeMeasure δ τ,
      (fun x => v (x,t)) =ᵐ[spatialMeasure D] ((u t).val.fst : Space n → ℝ))
    (hGu : ∀ᵐ t ∂timeMeasure δ τ,
      (fun x => G (x,t)) =ᵐ[spatialMeasure D] ((u t).val.snd : Space n → HilbertVec n))
    (heq : ∀ φ : Space n × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ D ×ˢ Ioo δ τ →
      (∫ xt, -v xt * deriv (fun s => φ (xt.1,s)) xt.2.val +
        inner ℝ (Equation.pFlux p (G xt))
          (smoothSpatialGradient (fun x => φ (x,xt.2.val)) xt.1)
        ∂spaceTimeMeasure D δ τ) = 0)
    (M : ℝ) (hM : 0 ≤ M)
    (hr : ∀ᵐ t ∂timeMeasure δ τ, ∀ᵐ x ∂spatialMeasure D,
      0 ≤ (u t).val.fst x ∧ (u t).val.fst x ≤ M)
    (η : Space n → ℝ) (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hcη : HasCompactSupport η) (hsη : tsupport η ⊆ D)
    (hη01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1)
    (ε : ℝ) (hε : 0 < ε) :
    let P := fun s : ClosedTime δ τ => ∫ x,
      (U s x + ε) ^ (1 + β) * (η x) ^ p.val ∂spatialMeasure D
    let L := fun xt : Space n × Time δ τ =>
      xt.2.val ^ γ * (v xt + ε) ^ (β - 1) *
        ‖G xt‖ ^ p.val * (η xt.1) ^ p.val
    let X := fun xt : Space n × Time δ τ =>
      xt.2.val ^ γ * (v xt + ε) ^ β * (η xt.1) ^ (p.val - 1) *
        inner ℝ (Equation.pFlux p (G xt)) (smoothSpatialGradient η xt.1)
    let Y := fun xt : Space n × Time δ τ =>
      xt.2.val ^ (γ - 1) * (v xt + ε) ^ (1 + β) * (η xt.1) ^ p.val
    let R := fun xt : Space n × Time δ τ =>
      xt.2.val ^ γ * (v xt + ε) ^ (p.val - 1 + β) *
        ‖smoothSpatialGradient η xt.1‖ ^ p.val
    Integrable L (spaceTimeMeasure D δ τ) ∧
    Integrable X (spaceTimeMeasure D δ τ) ∧
    Integrable Y (spaceTimeMeasure D δ τ) ∧
    Integrable R (spaceTimeMeasure D δ τ) ∧
    (∀ s : ClosedTime δ τ,
      Integrable (fun x => (U s x + ε) ^ (1 + β) * (η x) ^ p.val)
        (spatialMeasure D) ∧
      (∀ᵐ x ∂spatialMeasure D,
        0 ≤ (U s x + ε) ^ (1 + β) * (η x) ^ p.val ∧
        (U s x + ε) ^ (1 + β) * (η x) ^ p.val ≤ (M + ε) ^ (1 + β))) ∧
    τ ^ γ / (1 + β) * P (terminalTime hδτ) +
      β * (∫ xt, L xt ∂spaceTimeMeasure D δ τ) =
      δ ^ γ / (1 + β) * P (initialTime hδτ) +
      γ / (1 + β) * (∫ xt, Y xt ∂spaceTimeMeasure D δ τ) -
      p.val * (∫ xt, X xt ∂spaceTimeMeasure D δ τ) := by
  let P := fun s : ClosedTime δ τ => ∫ x,
    (U s x + ε) ^ (1 + β) * (η x) ^ p.val ∂spatialMeasure D
  let L := fun xt : Space n × Time δ τ =>
    xt.2.val ^ γ * (v xt + ε) ^ (β - 1) *
      ‖G xt‖ ^ p.val * (η xt.1) ^ p.val
  let X := fun xt : Space n × Time δ τ =>
    xt.2.val ^ γ * (v xt + ε) ^ β * (η xt.1) ^ (p.val - 1) *
      inner ℝ (Equation.pFlux p (G xt)) (smoothSpatialGradient η xt.1)
  let Y := fun xt : Space n × Time δ τ =>
    xt.2.val ^ (γ - 1) * (v xt + ε) ^ (1 + β) * (η xt.1) ^ p.val
  let R := fun xt : Space n × Time δ τ =>
    xt.2.val ^ γ * (v xt + ε) ^ (p.val - 1 + β) *
      ‖smoothSpatialGradient η xt.1‖ ^ p.val
  have hrepr := integrable_weighted_shiftedPower_densities p hp2 β γ hβ hβ1 hγ hn
    ho hb δ τ hδ hδτ U u d hu hd huU hderiv v G hv hG hvu hGu heq M hM hr
    η hη hcη hsη hη01 ε hε
  change Integrable L (spaceTimeMeasure D δ τ) ∧
    Integrable X (spaceTimeMeasure D δ τ) ∧
    Integrable Y (spaceTimeMeasure D δ τ) ∧
    Integrable R (spaceTimeMeasure D δ τ) ∧ _ at hrepr
  rcases hrepr with ⟨hL, hX, hY, hR, hEndpoint⟩

  obtain ⟨J, G₀, A, hJG, hJ2, hGprim, hconv, hA, hGbound, hagree,
      ⟨hK, hKD⟩, ⟨Q, hQval, hQnonneg, hQcompact, hQgrad, hQzero⟩,
      ⟨a, ha, _, _, _, _, ha_gamma, _⟩⟩ :=
    exists_shiftedPower_cutoff_test p hp2 β ε M γ δ τ hβ hβ1 hε hM hγ hδ hδτ hn
      ho hb η hη hcη hsη hη01

  let W := PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.localizedConvexTest p ho hb Q hQnonneg hK hKD hQzero
    J G₀ A hJG hJ2 hconv hGbound u
  obtain ⟨_, hWgrad, _, _, _⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.memLp_localizedConvexTest_and_integrable_pairing p ho hb Q hQnonneg hK hKD hQzero J G₀ A hJG hJ2 hconv
      hGbound u hu d hd
  have hWgrad' : ∀ t : Time δ τ,
      ((W t).val.snd : Space n → HilbertVec n) =ᵐ[spatialMeasure D]
        fun x => (Q.toFun x * deriv (deriv J) ((u t).val.fst x)) •
            (u t).val.snd x +
          deriv J ((u t).val.fst x) • HilbertVec.ofVec (Q.grad x) := by
    simpa only [W] using hWgrad

  let F : ClosedTime δ τ → ℝ := fun s =>
    Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy
      (μ := spatialMeasure D) Q.toFun J (U s)
  have hchain := PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy_eq_add_integral_and_weighted_balance p hp2 hn ho hb hδτ U η hη hη01 J G₀ A
    hJG hGprim hJ2 hconv hA hGbound Q hQval hQnonneg hK hKD hQzero
    u hu d hd huU hderiv a ha γ ha_gamma
  change
    (∀ s : ClosedTime δ τ,
      F s = F (initialTime hδτ) +
        FunctionSpaces.Internal.Evolution.bochnerPrimitive hδτ
          (fun t => d t (W t)) s) ∧
    (∫ t : Time δ τ, t.val ^ γ * d t (W t) ∂timeMeasure δ τ) =
      τ ^ γ * F (terminalTime hδτ) - δ ^ γ * F (initialTime hδτ) -
        ∫ t : Time δ τ, γ * t.val ^ (γ - 1) * F (Time.toClosed t)
          ∂timeMeasure δ τ at hchain

  obtain ⟨fluxProfile, residual, _, _, _, _, _, _, hcommon⟩ :=
    PParabolic.Equation.Internal.Evolution.ae_homogeneous_sobolevZero_dual_equation p hp2 hn ho hb δ τ hδτ U u d hu hd huU hderiv v G hv hG
      hvu hGu heq

  have hfinite : IsFiniteMeasure (spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (spatialMeasure D) := hfinite
  have hrU : ∀ᵐ t ∂timeMeasure δ τ,
      ∀ᵐ x ∂spatialMeasure D,
        0 ≤ U.interior t x ∧ U.interior t x ≤ M := by
    filter_upwards [hr, huU] with t ht hu_t
    filter_upwards [ht, hu_t] with x hx hxu
    rw [← hxu]
    exact hx
  have hUrange := Regularity.Internal.hPath_closed_range hδτ U hrU

  have hprimitive (s : ClosedTime δ τ) : F s = (1 / (1 + β)) * P s := by
    change (∫ x, Q.toFun x * J (U s x) ∂spatialMeasure D) =
      (1 / (1 + β)) * (∫ x,
        (U s x + ε) ^ (1 + β) * (η x) ^ p.val ∂spatialMeasure D)
    calc
      _ = ∫ x, (1 / (1 + β)) *
          ((U s x + ε) ^ (1 + β) * (η x) ^ p.val) ∂spatialMeasure D := by
        apply integral_congr_ae
        filter_upwards [hUrange s] with x hx
        have hag := hagree (U s x) ⟨hx.1, hx.2⟩
        rw [hQval, FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoff, hag.1]
        ring
      _ = _ := by rw [integral_const_mul]

  let pair : Time δ τ → ℝ := fun t =>
    ∫ x, inner ℝ (Equation.pFlux p ((u t).val.snd x)) ((W t).val.snd x)
      ∂spatialMeasure D
  have hFubL := FunctionSpaces.Internal.source_bochner_fubini D δ τ L hL
  have hFubX := FunctionSpaces.Internal.source_bochner_fubini D δ τ X hX
  have hFubY := FunctionSpaces.Internal.source_bochner_fubini D δ τ Y hY

  have hsplitSlice : ∀ᵐ t ∂timeMeasure δ τ,
      t.val ^ γ * pair t =
        β * (∫ x, L (x,t) ∂spatialMeasure D) +
          p.val * (∫ x, X (x,t) ∂spatialMeasure D) := by
    filter_upwards [hvu, hGu, hr, hFubL.1, hFubX.1] with t hv_t hG_t hr_t hL_t hX_t
    have hpoint : ∀ᵐ x ∂spatialMeasure D,
        t.val ^ γ * inner ℝ (Equation.pFlux p (G (x,t))) ((W t).val.snd x) =
          β * L (x,t) + p.val * X (x,t) := by
      filter_upwards [hWgrad' t, hv_t, hG_t, hr_t] with x hgrad hvx hGx hrx
      have hag := hagree ((u t).val.fst x) ⟨hrx.1, hrx.2⟩
      have hderivJ : deriv J = G₀ := funext fun s => (hJG s).deriv
      have hderiv2 : deriv (deriv J) = deriv G₀ := congrArg deriv hderivJ
      have hqval : Q.toFun x = η x ^ p.val := by
        rw [hQval, FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoff]
      dsimp [L, X]
      rw [hvx, hGx, hgrad, hqval, hderiv2, hderivJ, hag.2.1, hag.2.2,
        hQgrad x]
      rw [inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
        Existence.Internal.inner_pFlux_self]
      ring
    have hleft : t.val ^ γ * pair t =
        ∫ x, t.val ^ γ * inner ℝ (Equation.pFlux p (G (x,t))) ((W t).val.snd x)
          ∂spatialMeasure D := by
      change t.val ^ γ *
          (∫ x, inner ℝ (Equation.pFlux p ((u t).val.snd x)) ((W t).val.snd x)
            ∂spatialMeasure D) = _
      calc
        _ = t.val ^ γ *
            (∫ x, inner ℝ (Equation.pFlux p (G (x,t))) ((W t).val.snd x)
              ∂spatialMeasure D) := by
          congr 1
          apply integral_congr_ae
          filter_upwards [hG_t] with x hx
          rw [hx]
        _ = _ := by rw [integral_const_mul]
    calc
      t.val ^ γ * pair t =
          ∫ x, t.val ^ γ * inner ℝ (Equation.pFlux p (G (x,t))) ((W t).val.snd x)
            ∂spatialMeasure D := hleft
      _ = ∫ x, β * L (x,t) + p.val * X (x,t) ∂spatialMeasure D :=
        integral_congr_ae hpoint
      _ = β * (∫ x, L (x,t) ∂spatialMeasure D) +
          p.val * (∫ x, X (x,t) ∂spatialMeasure D) := by
        rw [integral_add (hL_t.const_mul β) (hX_t.const_mul p.val),
          integral_const_mul, integral_const_mul]

  have hsplitTotal :
      (∫ t, t.val ^ γ * pair t ∂timeMeasure δ τ) =
        β * (∫ xt, L xt ∂spaceTimeMeasure D δ τ) +
          p.val * (∫ xt, X xt ∂spaceTimeMeasure D δ τ) := by
    calc
      _ = ∫ t, β * (∫ x, L (x,t) ∂spatialMeasure D) +
            p.val * (∫ x, X (x,t) ∂spatialMeasure D) ∂timeMeasure δ τ :=
          integral_congr_ae hsplitSlice
      _ = β * (∫ t, ∫ x, L (x,t) ∂spatialMeasure D ∂timeMeasure δ τ) +
            p.val * (∫ t, ∫ x, X (x,t) ∂spatialMeasure D ∂timeMeasure δ τ) := by
          rw [integral_add (hFubL.2.1.const_mul β) (hFubX.2.1.const_mul p.val),
            integral_const_mul, integral_const_mul]
      _ = _ := by rw [← hFubL.2.2.1, ← hFubX.2.2.1]

  have hsource :
      (∫ t, t.val ^ γ * d t (W t) ∂timeMeasure δ τ) = -
        (∫ t, t.val ^ γ * pair t ∂timeMeasure δ τ) := by
    calc
      _ = ∫ t, -(t.val ^ γ * pair t) ∂timeMeasure δ τ := by
        apply integral_congr_ae
        filter_upwards [hcommon] with t ht
        have he := (ht.2 (W t)).2
        have hdEq : d t (W t) = -pair t := by
          dsimp [pair]
          linarith only [he]
        rw [hdEq]
        ring
      _ = _ := by rw [integral_neg]

  have htimePower :
      (∫ t, γ * t.val ^ (γ - 1) * F (Time.toClosed t) ∂timeMeasure δ τ) =
        γ / (1 + β) * (∫ xt, Y xt ∂spaceTimeMeasure D δ τ) := by
    have hslice : ∀ᵐ t ∂timeMeasure δ τ,
        γ * t.val ^ (γ - 1) * F (Time.toClosed t) =
          γ / (1 + β) * (∫ x, Y (x,t) ∂spatialMeasure D) := by
      filter_upwards [hvu, huU] with t hv_t hu_t
      have hvalues : (fun x => v (x,t)) =ᵐ[spatialMeasure D]
          fun x => U.interior t x := hv_t.trans hu_t
      have hP : P (Time.toClosed t) =
          ∫ x, (v (x,t) + ε) ^ (1 + β) * (η x) ^ p.val
            ∂spatialMeasure D := by
        dsimp [P]
        apply integral_congr_ae
        filter_upwards [hvalues] with x hx
        simpa only [FunctionSpaces.Evolution.HPath.interior] using
          congrArg (fun z : ℝ => (z + ε) ^ (1 + β) * (η x) ^ p.val) hx.symm
      rw [hprimitive (Time.toClosed t), hP]
      dsimp [Y]
      have hYscalar :
          (∫ x, t.val ^ (γ - 1) * (v (x,t) + ε) ^ (1 + β) * (η x) ^ p.val
            ∂spatialMeasure D) =
            t.val ^ (γ - 1) *
              (∫ x, (v (x,t) + ε) ^ (1 + β) * (η x) ^ p.val
                ∂spatialMeasure D) := by
        calc
          _ = ∫ x, t.val ^ (γ - 1) *
              ((v (x,t) + ε) ^ (1 + β) * (η x) ^ p.val)
              ∂spatialMeasure D := by
            apply integral_congr_ae
            filter_upwards [] with x
            ring
          _ = _ := by rw [integral_const_mul]
      calc
        γ * t.val ^ (γ - 1) *
            (1 / (1 + β) *
              (∫ x, (v (x,t) + ε) ^ (1 + β) * (η x) ^ p.val
                ∂spatialMeasure D)) =
          γ / (1 + β) *
            (t.val ^ (γ - 1) *
              ∫ x, (v (x,t) + ε) ^ (1 + β) * (η x) ^ p.val
                ∂spatialMeasure D) := by ring
        _ = _ := by rw [← hYscalar]
    calc
      _ = ∫ t, γ / (1 + β) * (∫ x, Y (x,t) ∂spatialMeasure D)
            ∂timeMeasure δ τ := integral_congr_ae hslice
      _ = γ / (1 + β) *
            (∫ t, ∫ x, Y (x,t) ∂spatialMeasure D ∂timeMeasure δ τ) := by
          rw [integral_const_mul]
      _ = _ := by rw [← hFubY.2.2.1]

  have hfluxWeighted :
      (∫ t, t.val ^ γ * d t (W t) ∂timeMeasure δ τ) = -
        (β * (∫ xt, L xt ∂spaceTimeMeasure D δ τ) +
          p.val * (∫ xt, X xt ∂spaceTimeMeasure D δ τ)) := by
    rw [hsource, hsplitTotal]

  have hbalanceF :
      τ ^ γ * F (terminalTime hδτ) +
          β * (∫ xt, L xt ∂spaceTimeMeasure D δ τ) =
        δ ^ γ * F (initialTime hδτ) +
          γ / (1 + β) * (∫ xt, Y xt ∂spaceTimeMeasure D δ τ) -
            p.val * (∫ xt, X xt ∂spaceTimeMeasure D δ τ) := by
    have hc := hchain.2
    rw [hfluxWeighted, htimePower] at hc
    linarith only [hc]

  refine ⟨hL, hX, hY, hR, hEndpoint, ?_⟩
  rw [hprimitive (terminalTime hδτ), hprimitive (initialTime hδτ)] at hbalanceF
  simpa only [div_eq_mul_inv] using (by
    convert hbalanceF using 1 <;> ring)

end PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Spatial
