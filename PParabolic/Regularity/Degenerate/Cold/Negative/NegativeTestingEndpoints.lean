/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Hot.OneStep
public import PParabolic.Regularity.Hot.Delayed
public import PParabolic.Regularity.Degenerate.ColdTailMoment
public import PParabolic.Regularity.Continuity.LocalSourceBounds
public import PParabolic.Regularity.Degenerate.PlateauBoundaryLayer
public import PParabolic.Regularity.Degenerate.PlateauComplement
public import PParabolic.Regularity.Degenerate.PersistenceComposition
import PParabolic.Equation.Weak.Renormalized.StateBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Lipschitz
import PParabolic.Regularity.Degenerate.Cold.LiteralDefinitions
import PParabolic.Regularity.Degenerate.Cold.ReflectedPower
import PParabolic.FunctionSpaces.Sobolev.Nonlinear.Continuity
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import PParabolic.Analysis.PositivePartEnergy
import PParabolic.Existence.Reaction.IntervalInvariance
import PParabolic.FunctionSpaces.Sobolev.Nonlinear.WeakCutoff
import PParabolic.Equation.Weak.Testing.ScalarPrimitive
import PParabolic.Equation.Weak.TruncatedEnergySteps
import PParabolic.FunctionSpaces.Sobolev.Replacement.FullDifference
import PParabolic.FunctionSpaces.TimeDependent.JointRepresentatives
import PParabolic.Equation.Weak.AveragedResidual.VectorResidual
import PParabolic.FunctionSpaces.Sobolev.GlobalSobolevChain
import PParabolic.Equation.Weak.Testing.Steklov
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import PParabolic.Analysis.FiniteMeasureNormConvergence
import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Necessity.DifferenceEnergy.RawProfiles
import PParabolic.Equation.Operator.FluxLpContinuity
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import PParabolic.Regularity.Power.Young
import PParabolic.Regularity.Entropy.Calculus.ODE
import PParabolic.Regularity.Power.Integrability
import all PParabolic.Regularity.Degenerate.Cold.Negative.SliceRange
import all PParabolic.Regularity.Degenerate.Cold.Negative.PrimitiveHelpers
import all PParabolic.Regularity.Degenerate.Cold.Negative.TruncationHelpers
import PParabolic.Equation.Weak.ForcedEnergyEquation
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Degenerate
end Wiener.LocalEnergy.Degenerate

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace Wiener.LocalEnergy.Degenerate

local notation3 "coldPowerCutoff" => (fun (epsilon delta r : ℝ) => (max r 0+delta)^epsilon)
local notation3 "coldPowerPrimitive" => (fun (epsilon delta r : ℝ) => ∫ s in (0 : ℝ)..r, (max s 0+delta)^epsilon)
local notation3 "coldLocalL2Path" => (fun {n : ℕ} (D : Set (PParabolic.Space n)) (a b : ℝ)
    (v : PParabolic.Space n × ℝ → ℝ) =>
  ∀ E : Set (PParabolic.Space n), IsOpen E → IsCompact (closure E) → closure E ⊆ D →
    ∀ t ∈ Ico a b,
      MemLp (fun x => v (x,t)) 2 (volume.restrict E) ∧
      Tendsto (fun tau => eLpNorm (fun x => v (x,tau)-v (x,t)) 2
        (volume.restrict E)) (𝓝[Ico a b] t) (𝓝 0))

private theorem cold_power_endpoint_lipschitz (epsilon : ℝ) (he0 : -1 < epsilon)
    (he1 : epsilon < 0) {r s : ℝ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    |r^(1+epsilon)-s^(1+epsilon)| ≤ (1+epsilon)*|r-s| := by
  have hLip := PParabolic.Regularity.Internal.LocalEnergy.Entropy.lipschitzOn_shift_rpow (a := -epsilon) (C := 1)
    (by linarith only [he1]) (by linarith only [he0]) zero_lt_one
  have h := hLip.dist_le_mul (r-1) (by exact sub_nonneg.mpr hr)
    (s-1) (by exact sub_nonneg.mpr hs)
  change dist ((r-1+1)^(1- -epsilon)) ((s-1+1)^(1- -epsilon)) ≤
    ((1- -epsilon)*1^(- -epsilon))*dist (r-1) (s-1) at h
  simpa only [sub_add_cancel, sub_neg_eq_add, Real.one_rpow, mul_one,
    Real.dist_eq, sub_sub_sub_cancel_right] using h

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_weighted_terminal_integral_zero {n : ℕ} (p : PParabolic.Exponent)
    {D E : Set (PParabolic.Space n)} {a b : ℝ} (hab : a < b)
    (hE : IsOpen E) (hEb : Bornology.IsBounded E)
    (hEc : IsCompact (closure E)) (hED : closure E ⊆ D)
    (v : PParabolic.Space n × ℝ → ℝ) (hpath : coldLocalL2Path D a b v)
    {L : ℝ} (hbound : ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo a b),
      1 ≤ v z ∧ v z ≤ L)
    (epsilon : ℝ) (he0 : -1 < epsilon)
    (phi : PParabolic.Space n × ℝ → ℝ) {Kphi : ℝ≥0} (hphi : LipschitzWith Kphi phi)
    (hphi01 : ∀ z ∈ D ×ˢ Icc a b, 0 ≤ phi z ∧ phi z ≤ 1)
    (htop : ∀ x ∈ D, phi (x,b) = 0) :
    (∀ t ∈ Ico a b, IntegrableOn
      (fun x => v (x,t)^(1+epsilon)/(1+epsilon)*phi (x,t)^p.val) E) ∧
    Tendsto (fun t => ∫ x in E,
      v (x,t)^(1+epsilon)/(1+epsilon)*phi (x,t)^p.val) (𝓝[<] b) (𝓝 0) := by
  let μ : Measure (PParabolic.Space n) := volume.restrict E
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hEb.measure_lt_top.ne
  let q : ℝ := 1+epsilon
  have hq : 0 < q := by dsimp [q]; linarith only [he0]
  let B : ℝ := (max L 1)^q/q
  have hB : 0 ≤ B := div_nonneg (Real.rpow_nonneg
    (zero_le_one.trans (le_max_right _ _)) _) hq.le
  obtain ⟨w,Cw,hwLip,hw01,hwEq⟩ := Wiener.LocalEnergy.Degenerate.cold_HC08_clamp_power p hphi hphi01
  have hrange := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_l2_path_range_every_slice hE hEb hEc hED hpath hbound
  let J : ℝ → PParabolic.Space n → ℝ := fun t x => v (x,t)^q/q*phi (x,t)^p.val
  have hJbound (t : ℝ) (ht : t ∈ Ico a b) :
      ∀ᵐ x ∂μ, ‖J t x‖ ≤ B*(Cw:ℝ)*|t-b| := by
    filter_upwards [hrange t ht, ae_restrict_mem hE.measurableSet] with x hx hxE
    have hxD : x ∈ D := hED (subset_closure hxE)
    have hphiT := hphi01 (x,t) ⟨hxD,ht.1,ht.2.le⟩
    have hwB : w (x,b) = 0 := by
      rw [hwEq x hxD b ⟨hab.le,le_rfl⟩, htop x hxD,
        Real.zero_rpow p.pos.ne']
    have hdist := hwLip.dist_le_mul (x,t) (x,b)
    have hwT : phi (x,t)^p.val ≤ (Cw:ℝ)*|t-b| := by
      have hd : |w (x,t)| ≤ (Cw:ℝ)*|t-b| := by
        simpa only [hwB, Real.dist_eq, sub_zero, Prod.dist_eq, dist_self,
          zero_sub, abs_neg, max_eq_right (abs_nonneg (t-b))] using hdist
      rw [abs_of_nonneg (hw01 (x,t)).1, hwEq x hxD t ⟨ht.1,ht.2.le⟩] at hd
      exact hd
    have hvq0 : 0 ≤ v (x,t)^q/q :=
      div_nonneg (Real.rpow_nonneg (zero_le_one.trans hx.1) _) hq.le
    have hvqB : v (x,t)^q/q ≤ B := by
      exact div_le_div_of_nonneg_right (Real.rpow_le_rpow
        (zero_le_one.trans hx.1) (hx.2.trans (le_max_left _ _)) hq.le) hq.le
    dsimp only [J]
    rw [Real.norm_of_nonneg (mul_nonneg hvq0 (Real.rpow_nonneg hphiT.1 _))]
    calc
      _ ≤ B*((Cw:ℝ)*|t-b|) := mul_le_mul hvqB hwT
        (Real.rpow_nonneg hphiT.1 _) hB
      _ = _ := by ring
  have hJint (t : ℝ) (ht : t ∈ Ico a b) : Integrable (J t) μ := by
    have hvsm := (hpath E hE hEc hED t ht).1.aestronglyMeasurable
    have hphism : AEStronglyMeasurable (fun x : PParabolic.Space n => phi (x,t)) μ :=
      (hphi.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
    have hsm : AEStronglyMeasurable (J t) μ :=
      ((hvsm.aemeasurable.pow_const q).div_const q).aestronglyMeasurable.mul
        (hphism.aemeasurable.pow_const p.val).aestronglyMeasurable
    exact (integrable_const (B*(Cw:ℝ)*|t-b|)).mono' hsm (hJbound t ht)
  refine ⟨hJint, ?_⟩
  have hevent : ∀ᶠ t in 𝓝[<] b, t ∈ Ico a b := by
    filter_upwards [(eventually_gt_nhds hab).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t hat htb
    exact ⟨hat.le,htb⟩
  have hupper : Tendsto (fun t : ℝ => μ.real univ*(B*(Cw:ℝ)*|t-b|))
      (𝓝[<] b) (𝓝 0) := by
    have ht : Tendsto (fun t : ℝ => |t-b|) (𝓝[<] b) (𝓝 0) := by
      have hid : Tendsto (fun t : ℝ => t) (𝓝[<] b) (𝓝 b) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [sub_self,abs_zero] using (hid.sub_const b).abs
    simpa only [mul_zero] using (ht.const_mul (B*(Cw:ℝ))).const_mul (μ.real univ)
  have hnorm : Tendsto (fun t => ‖∫ x, J t x ∂μ‖) (𝓝[<] b) (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hupper
    filter_upwards [hevent] with t ht
    simpa only [mul_comm] using norm_integral_le_of_norm_le_const (hJbound t ht)
  apply (tendsto_iff_norm_sub_tendsto_zero).mpr
  simpa only [sub_zero,μ,J,q] using hnorm

private theorem cold_power_cutoff_difference (epsilon : ℝ) (he0 : -1 < epsilon)
    (he1 : epsilon < 0) {r s w z : ℝ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hw : 0 ≤ w ∧ w ≤ 1) :
    |r^(1+epsilon)/(1+epsilon)*w-s^(1+epsilon)/(1+epsilon)*z| ≤
      |r-s| + (s^(1+epsilon)/(1+epsilon))*|w-z| := by
  have hq : 0 < 1+epsilon := by linarith only [he0]
  have hpow := cold_power_endpoint_lipschitz epsilon he0 he1 hr hs
  have hdiv : |r^(1+epsilon)-s^(1+epsilon)|/(1+epsilon) ≤ |r-s| :=
    (div_le_iff₀ hq).mpr (by simpa only [mul_comm] using hpow)
  have hfirst : |((r^(1+epsilon)-s^(1+epsilon))/(1+epsilon))*w| ≤ |r-s| := by
    rw [abs_mul,abs_div,abs_of_pos hq,abs_of_nonneg hw.1]
    exact (mul_le_mul_of_nonneg_right hdiv hw.1).trans
      (mul_le_of_le_one_right (abs_nonneg _) hw.2)
  have hs0 : 0 ≤ s^(1+epsilon)/(1+epsilon) :=
    div_nonneg (Real.rpow_nonneg (zero_le_one.trans hs) _) hq.le
  calc
    _ = |((r^(1+epsilon)-s^(1+epsilon))/(1+epsilon))*w +
      (s^(1+epsilon)/(1+epsilon))*(w-z)| := by congr 1; ring
    _ ≤ |((r^(1+epsilon)-s^(1+epsilon))/(1+epsilon))*w| +
      |(s^(1+epsilon)/(1+epsilon))*(w-z)| := abs_add_le _ _
    _ ≤ |r-s| + |(s^(1+epsilon)/(1+epsilon))*(w-z)| :=
      add_le_add hfirst le_rfl
    _ = _ := by rw [abs_mul,abs_of_nonneg hs0]

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_weighted_initial_integral_limit {n : ℕ} (p : PParabolic.Exponent)
    {D E : Set (PParabolic.Space n)} {a b : ℝ} (hab : a < b)
    (hE : IsOpen E) (hEb : Bornology.IsBounded E)
    (hEc : IsCompact (closure E)) (hED : closure E ⊆ D)
    (v : PParabolic.Space n × ℝ → ℝ) (hpath : coldLocalL2Path D a b v)
    {L : ℝ} (hbound : ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo a b),
      1 ≤ v z ∧ v z ≤ L)
    (epsilon : ℝ) (he0 : -1 < epsilon) (he1 : epsilon < 0)
    (phi : PParabolic.Space n × ℝ → ℝ) {Kphi : ℝ≥0} (hphi : LipschitzWith Kphi phi)
    (hphi01 : ∀ z ∈ D ×ˢ Icc a b, 0 ≤ phi z ∧ phi z ≤ 1)
    (htop : ∀ x ∈ D, phi (x,b) = 0) :
    Tendsto (fun t => ∫ x in E,
      v (x,t)^(1+epsilon)/(1+epsilon)*phi (x,t)^p.val) (𝓝[>] a)
      (𝓝 (∫ x in E, v (x,a)^(1+epsilon)/(1+epsilon)*phi (x,a)^p.val)) := by
  let μ : Measure (PParabolic.Space n) := volume.restrict E
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hEb.measure_lt_top.ne
  let q : ℝ := 1+epsilon
  have hq : 0 < q := by dsimp [q]; linarith only [he0]
  let B : ℝ := (max L 1)^q/q
  have hB : 0 ≤ B := div_nonneg (Real.rpow_nonneg
    (zero_le_one.trans (le_max_right _ _)) _) hq.le
  obtain ⟨w,Cw,hwLip,hw01,hwEq⟩ := Wiener.LocalEnergy.Degenerate.cold_HC08_clamp_power p hphi hphi01
  let J : ℝ → PParabolic.Space n → ℝ := fun t x => v (x,t)^q/q*phi (x,t)^p.val
  have hJint (t : ℝ) (ht : t ∈ Ico a b) : Integrable (J t) μ :=
    (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_weighted_terminal_integral_zero p hab hE hEb hEc hED
      v hpath hbound epsilon he0 phi hphi hphi01 htop).1 t ht
  have ha : a ∈ Ico a b := ⟨le_rfl,hab⟩
  have hrange := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_l2_path_range_every_slice hE hEb hEc hED hpath hbound
  have hevent : ∀ᶠ t in 𝓝[>] a, t ∈ Ico a b := by
    filter_upwards [(eventually_lt_nhds hab).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t htb hat
    exact ⟨hat.le,htb⟩
  have hinc : Tendsto (fun t : ℝ => t) (𝓝[>] a) (𝓝[Ico a b] a) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_id.mono_left nhdsWithin_le_nhds,hevent⟩
  have hL2 : Tendsto (fun t => eLpNorm (fun x => v (x,t)-v (x,a)) 2 μ)
      (𝓝[>] a) (𝓝 0) := (hpath E hE hEc hED a ha).2.comp hinc
  have hL1 : Tendsto (fun t => ∫ x, |v (x,t)-v (x,a)| ∂μ)
      (𝓝[>] a) (𝓝 0) := by
    have hreal := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hL2
    have hupper : Tendsto (fun t => μ.real univ^(1/2:ℝ)*
        (eLpNorm (fun x => v (x,t)-v (x,a)) 2 μ).toReal)
        (𝓝[>] a) (𝓝 0) := by
      simpa only [Function.comp_def,ENNReal.toReal_zero,mul_zero] using hreal.const_mul (μ.real univ^(1/2:ℝ))
    apply squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _) _ hupper
    filter_upwards [hevent] with t ht
    exact Wiener.LocalEnergy.Degenerate.cold_integral_abs_le_l2
      ((hpath E hE hEc hED t ht).1.sub (hpath E hE hEc hED a ha).1)
  have hJdiff (t : ℝ) (ht : t ∈ Ico a b) :
      ∀ᵐ x ∂μ, ‖J t x-J a x‖ ≤ |v (x,t)-v (x,a)|+B*(Cw:ℝ)*|t-a| := by
    filter_upwards [hrange t ht,hrange a ha,ae_restrict_mem hE.measurableSet] with x hvt hva hx
    have hxD : x ∈ D := hED (subset_closure hx)
    have hdist := hwLip.dist_le_mul (x,t) (x,a)
    have hwDiff : |w (x,t)-w (x,a)| ≤ (Cw:ℝ)*|t-a| := by
      simpa only [Real.dist_eq,Prod.dist_eq,dist_self,
        max_eq_right (abs_nonneg (t-a))] using hdist
    have hvaq : v (x,a)^q/q ≤ B :=
      div_le_div_of_nonneg_right (Real.rpow_le_rpow
        (zero_le_one.trans hva.1) (hva.2.trans (le_max_left _ _)) hq.le) hq.le
    have hcutTerm : v (x,a)^q/q*|w (x,t)-w (x,a)| ≤ B*(Cw:ℝ)*|t-a| := by
      calc
        _ ≤ B*((Cw:ℝ)*|t-a|) := mul_le_mul hvaq hwDiff (abs_nonneg _) hB
        _ = _ := by ring
    dsimp only [J]
    rw [Real.norm_eq_abs,←hwEq x hxD t ⟨ht.1,ht.2.le⟩,
      ←hwEq x hxD a ⟨le_rfl,hab.le⟩]
    exact (Wiener.LocalEnergy.Degenerate.cold_power_cutoff_difference epsilon he0 he1 hvt.1 hva.1
      (hw01 (x,t))).trans (add_le_add le_rfl hcutTerm)
  have hGap : Tendsto (fun t : ℝ => |t-a|) (𝓝[>] a) (𝓝 0) := by
    have hid : Tendsto (fun t : ℝ => t) (𝓝[>] a) (𝓝 a) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [sub_self,abs_zero] using (hid.sub_const a).abs
  have hupper : Tendsto (fun t => (∫ x, |v (x,t)-v (x,a)| ∂μ)+
      μ.real univ*(B*(Cw:ℝ)*|t-a|)) (𝓝[>] a) (𝓝 0) := by
    have hzero := (hGap.const_mul (B*(Cw:ℝ))).const_mul (μ.real univ)
    simpa only [mul_zero,add_zero] using hL1.add hzero
  have hnorm : Tendsto (fun t => ‖(∫ x, J t x ∂μ)-(∫ x, J a x ∂μ)‖)
      (𝓝[>] a) (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hupper
    filter_upwards [hevent] with t ht
    have hvdiff : Integrable (fun x => v (x,t)-v (x,a)) μ :=
      ((hpath E hE hEc hED t ht).1.sub (hpath E hE hEc hED a ha).1).integrable (by norm_num)
    have habs : Integrable (fun x => |v (x,t)-v (x,a)|) μ := by
      simpa only [Real.norm_eq_abs] using hvdiff.norm
    have hdom := habs.add (integrable_const (B*(Cw:ℝ)*|t-a|))
    have h := norm_integral_le_of_norm_le hdom (hJdiff t ht)
    simp only [Pi.add_apply] at h
    rw [integral_sub (hJint t ht) (hJint a ha),
      integral_add habs (integrable_const _),integral_const,smul_eq_mul] at h
    exact h
  apply (tendsto_iff_norm_sub_tendsto_zero).mpr
  exact hnorm

end Wiener.LocalEnergy.Degenerate
