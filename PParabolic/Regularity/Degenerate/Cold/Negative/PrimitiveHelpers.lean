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
import all PParabolic.Regularity.Degenerate.Cold.NegativeRegularization
import PParabolic.Equation.Weak.ForcedEnergyEquation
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

private theorem cold_primitive_profile_lipschitz (epsilon delta : ℝ)
    (he0 : -1 < epsilon) (he1 : epsilon < 0) (hdelta : 0 < delta) :
    ∃ A : ℝ, 0 ≤ A ∧ (∀ r, |deriv (fun x => ∫ s in (0 : ℝ)..x,
      (max s 0+delta)^epsilon) r| ≤ A) ∧
      LipschitzWith A.toNNReal (fun x => ∫ s in (0 : ℝ)..x,
        (max s 0+delta)^epsilon) := by
  let N : ℝ → ℝ := fun r => (max r 0+delta)^epsilon
  let F : ℝ → ℝ := fun r => ∫ s in (0 : ℝ)..r, (max s 0+delta)^epsilon
  obtain ⟨⟨_,hNLip⟩,_,_,hNval,hFderiv,_,_,_⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_negative_regularized_test_profile epsilon delta he0 he1 hdelta
  have hNc : Continuous N := hNLip.continuous
  have hFd (r : ℝ) : HasDerivAt F (N r) r := by
    simpa only [N,F] using hFderiv r
  have hNbound (r : ℝ) : |deriv F r| ≤ delta^epsilon := by
    rw [(hFd r).deriv, abs_of_pos (hNval r).1]
    exact (hNval r).2
  have hF1 : ContDiff ℝ 1 F := by
    apply contDiff_one_iff_deriv.mpr
    refine ⟨fun r => (hFd r).differentiableAt,?_⟩
    have hd : deriv F = N := funext (fun r => (hFd r).deriv)
    rw [hd]
    exact hNc
  exact ⟨delta^epsilon, (Real.rpow_pos_of_pos hdelta _).le, hNbound,
    PParabolic.FunctionSpaces.Internal.lipschitzWith_of_global_deriv_bound hF1 hNbound⟩

private theorem cold_integral_abs_le_l2 {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ} (hf : MemLp f 2 μ) :
    (∫ x, |f x| ∂μ) ≤ (μ.real Set.univ)^(1/2:ℝ) *
      (eLpNorm f 2 μ).toReal := by
  have htwo : ENNReal.ofReal (2:ℝ) = (2:ℝ≥0∞) := by norm_num
  have hnorm : (∫ x, |f x| ^ (2:ℕ) ∂μ)^(1/2:ℝ) =
      (eLpNorm f 2 μ).toReal := by
    calc
      (∫ x, |f x| ^ (2:ℕ) ∂μ)^(1/2:ℝ) = lpNorm f (2:ℝ≥0) μ := by
        rw [MeasureTheory.lpNorm_nnreal_eq_integral_norm_rpow (by norm_num)
          hf.aestronglyMeasurable]
        norm_num [Real.norm_eq_abs]
      _ = (eLpNorm f (↑(2:ℝ≥0)) μ).toReal :=
        (MeasureTheory.toReal_eLpNorm hf.aestronglyMeasurable).symm
      _ = (eLpNorm f 2 μ).toReal := by
        congr 2
  have hh := PParabolic.Analysis.Internal.integral_norm_le_measure_rpow_mul_integral_sq_rpow hf
  simpa only [Real.norm_eq_abs, hnorm] using hh

private theorem cold_continuous_lp_interval_average_limit {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (f : ℝ → X) {t : ℝ} (hf : Continuous f) :
    Tendsto (fun h : ℝ => h⁻¹ • ∫ s in t..t+h, f s)
      (𝓝[>] 0) (𝓝 (f t)) := by
  let P : ℝ → X := fun u => ∫ s in t..u, f s
  have hP : HasDerivAt P (f t) t :=
    (hf.integral_hasStrictDerivAt t t).hasDerivAt
  have heq : (fun h : ℝ => h⁻¹ • ∫ s in t..t+h, f s) =
      fun h => h⁻¹ • (P (t+h) - P t) := by
    funext h
    dsimp [P]
    simp only [intervalIntegral.integral_same, sub_zero]
  rw [heq]
  exact hP.tendsto_slope_zero_right

private theorem cold_primitive_weighted_slice_limit {α : Type*}
    [MeasurableSpace α] {μ : Measure α} {f : α → ℝ} {fh : ℝ → α → ℝ}
    {F : ℝ → ℝ} {K : ℝ≥0} {ψ : α → ℝ} {C : ℝ}
    (hF : LipschitzWith K F) (hF0 : F 0 = 0)
    (hf : MemLp f 1 μ)
    (hmem : ∀ᶠ h : ℝ in 𝓝[>] 0, MemLp (fun x => fh h x-f x) 1 μ)
    (havg : Tendsto (fun h : ℝ => ∫ x, |fh h x-f x| ∂μ)
      (𝓝[>] 0) (𝓝 0))
    (hψ : MemLp ψ ∞ μ) (hψbound : ∀ᵐ x ∂μ, |ψ x| ≤ C) :
    Integrable (fun x => F (f x)*ψ x) μ ∧
      Tendsto (fun h => ∫ x, F (fh h x)*ψ x ∂μ) (𝓝[>] 0)
        (𝓝 (∫ x, F (f x)*ψ x ∂μ)) := by
  have hFf : MemLp (fun x => F (f x)) 1 μ := hF.comp_memLp hF0 hf
  have hFfInt : Integrable (fun x => F (f x)) μ :=
    memLp_one_iff_integrable.mp hFf
  have hbase : Integrable (fun x => F (f x)*ψ x) μ := by
    apply (hFfInt.smul_of_top_right hψ).congr
    filter_upwards with x
    change ψ x * F (f x) = F (f x) * ψ x
    exact mul_comm _ _
  have hbaseD : ∀ᶠ h : ℝ in 𝓝[>] 0,
      Integrable (fun x => F (fh h x)*ψ x) μ := by
    filter_upwards [hmem] with h hh
    have hfh : MemLp (fh h) 1 μ := by
      have hs := hh.add hf
      exact hs.ae_eq (Eventually.of_forall fun x => by
        change (fh h x-f x)+f x=fh h x
        ring)
    have hFfh : MemLp (fun x => F (fh h x)) 1 μ := hF.comp_memLp hF0 hfh
    have hFfhInt : Integrable (fun x => F (fh h x)) μ :=
      memLp_one_iff_integrable.mp hFfh
    apply (hFfhInt.smul_of_top_right hψ).congr
    filter_upwards with x
    change ψ x * F (fh h x) = F (fh h x) * ψ x
    exact mul_comm _ _
  have hupper : Tendsto (fun h : ℝ => (K : ℝ)*C *
      ∫ x, |fh h x-f x| ∂μ) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul havg
  have hdiffBound : ∀ᶠ h : ℝ in 𝓝[>] 0,
      ‖(∫ x, F (fh h x)*ψ x ∂μ) - (∫ x, F (f x)*ψ x ∂μ)‖ ≤
        (K : ℝ)*C * ∫ x, |fh h x-f x| ∂μ := by
    filter_upwards [hmem,hbaseD] with h hh hfhInt
    have hsub : Integrable
        (fun x => F (fh h x)*ψ x-F (f x)*ψ x) μ := hfhInt.sub hbase
    have hmul : (fun x => F (fh h x)*ψ x-F (f x)*ψ x) =
        fun x => (F (fh h x)-F (f x))*ψ x := by
      funext x
      ring
    have hleft : Integrable (fun x => |(F (fh h x)-F (f x))*ψ x|) μ := by
      apply hsub.norm.congr
      filter_upwards with x
      change ‖F (fh h x)*ψ x-F (f x)*ψ x‖ =
        |(F (fh h x)-F (f x))*ψ x|
      rw [Real.norm_eq_abs, ← sub_mul]
    have hright : Integrable (fun x => ((K : ℝ)*C)*|fh h x-f x|) μ := by
      have hi : Integrable (fun x => |fh h x-f x|) μ :=
        memLp_one_iff_integrable.mp hh |>.norm
      exact hi.const_mul _
    have hpoint : ∀ᵐ x ∂μ,
        |(F (fh h x)-F (f x))*ψ x| ≤ ((K : ℝ)*C)*|fh h x-f x| := by
      filter_upwards [hψbound] with x hψx
      rw [abs_mul]
      have hlip := hF.dist_le_mul (fh h x) (f x)
      have hdist : dist (F (fh h x)) (F (f x)) =
          |F (fh h x)-F (f x)| := Real.dist_eq _ _
      have harg : dist (fh h x) (f x) = |fh h x-f x| := Real.dist_eq _ _
      rw [hdist,harg] at hlip
      calc
        |F (fh h x)-F (f x)| * |ψ x| ≤ ((K:ℝ)*|fh h x-f x|)*C :=
          mul_le_mul hlip hψx (abs_nonneg _) (mul_nonneg K.2 (abs_nonneg _))
        _ = ((K:ℝ)*C)*|fh h x-f x| := by ring
    have hI := integral_mono_ae hleft hright hpoint
    have hI' : (∫ x, |(F (fh h x)-F (f x))*ψ x| ∂μ) ≤
        ((K:ℝ)*C) * ∫ x, |fh h x-f x| ∂μ := by
      calc
        _ ≤ ∫ x, ((K:ℝ)*C)*|fh h x-f x| ∂μ := hI
        _ = _ := by
          rw [integral_const_mul]
    have hD : (∫ x, F (fh h x)*ψ x ∂μ) -
        (∫ x, F (f x)*ψ x ∂μ) =
        ∫ x, (F (fh h x)-F (f x))*ψ x ∂μ := by
      rw [← integral_sub hfhInt hbase]
      exact integral_congr_ae (ae_of_all μ (fun x => by ring))
    rw [hD]
    calc
      ‖∫ x, (F (fh h x)-F (f x))*ψ x ∂μ‖ ≤
          ∫ x, |(F (fh h x)-F (f x))*ψ x| ∂μ := abs_integral_le_integral_abs
      _ ≤ ((K:ℝ)*C) * ∫ x, |fh h x-f x| ∂μ := hI'
  have hnorm : Tendsto (fun h : ℝ =>
      ‖(∫ x, F (fh h x)*ψ x ∂μ)-(∫ x, F (f x)*ψ x ∂μ)‖)
      (𝓝[>] 0) (𝓝 0) := squeeze_zero'
        (Eventually.of_forall fun _ => norm_nonneg _ ) hdiffBound hupper
  have hdiff : Tendsto (fun h : ℝ =>
      (∫ x, F (fh h x)*ψ x ∂μ)-(∫ x, F (f x)*ψ x ∂μ))
      (𝓝[>] 0) (𝓝 0) := by
    apply (tendsto_iff_norm_sub_tendsto_zero).2
    simpa only [sub_zero] using hnorm
  refine ⟨hbase,?_⟩
  let I := ∫ x, F (f x)*ψ x ∂μ
  have hconst : Tendsto (fun _ : ℝ => I) (𝓝[>] 0) (𝓝 I) := tendsto_const_nhds
  have heq : (fun h => ∫ x, F (fh h x)*ψ x ∂μ) =
      fun h => I+((∫ x, F (fh h x)*ψ x ∂μ)-I) := by
    funext h
    dsimp [I]
    ring
  rw [heq]
  simpa only [add_zero] using hconst.add hdiff

private theorem cold_strong_lp_to_l1 {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {q : ℝ≥0∞}
    (hq : 1 ≤ q) (hqreal : 1 < q.toReal) (fh : ℝ → α → ℝ)
    (hmem : ∀ᶠ h : ℝ in 𝓝[>] 0, MemLp (fh h) q μ)
    (hlim : Tendsto (fun h : ℝ => eLpNorm (fh h) q μ) (𝓝[>] 0) (𝓝 0)) :
    (∀ᶠ h : ℝ in 𝓝[>] 0, MemLp (fh h) 1 μ) ∧
      Tendsto (fun h : ℝ => ∫ x, |fh h x| ∂μ) (𝓝[>] 0) (𝓝 0) := by
  let r : ℝ := 1 - 1 / q.toReal
  have hr : 0 ≤ r := by
    dsimp [r]
    have hqpos : 0 < q.toReal := lt_trans zero_lt_one hqreal
    have hle : 1 / q.toReal ≤ 1 := by
      calc
        1 / q.toReal ≤ 1 / 1 := one_div_le_one_div_of_le zero_lt_one hqreal.le
        _ = 1 := by norm_num
    linarith
  let K : ℝ≥0∞ := μ Set.univ ^ r
  have hK : K ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hr (measure_ne_top μ Set.univ)
  have hupper : Tendsto (fun h : ℝ => eLpNorm (fh h) q μ * K)
      (𝓝[>] 0) (𝓝 0) := by
    have hm := ENNReal.Tendsto.mul hlim (Or.inr hK)
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => K) (𝓝[>] 0) (𝓝 K))
      (Or.inr (by simp))
    simpa only [zero_mul] using hm
  have hbound : ∀ᶠ h : ℝ in 𝓝[>] 0,
      eLpNorm (fh h) 1 μ ≤ eLpNorm (fh h) q μ * K := by
    filter_upwards [hmem] with h hh
    have hc := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq hh.aestronglyMeasurable
    have hexp : 1 / (1 : ℝ≥0∞).toReal - 1 / q.toReal = r := by
      simp [r]
    simpa only [K, hexp] using hc
  have hl1 : Tendsto (fun h : ℝ => eLpNorm (fh h) 1 μ)
      (𝓝[>] 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun _ => bot_le) hbound
  have hmem1 : ∀ᶠ h : ℝ in 𝓝[>] 0, MemLp (fh h) 1 μ := by
    filter_upwards [hmem] with h hh
    exact hh.mono_exponent hq
  have hreal := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hl1
  have heq : (fun h : ℝ => ∫ x, |fh h x| ∂μ) =ᶠ[𝓝[>] 0]
      fun h => (eLpNorm (fh h) 1 μ).toReal := by
    filter_upwards [hmem1] with h hh
    rw [eLpNorm_one_eq_lintegral_enorm,
      ← integral_norm_eq_lintegral_enorm hh.aestronglyMeasurable]
    simp only [Real.norm_eq_abs]
  exact ⟨hmem1, hreal.congr' heq.symm⟩

private theorem cold_l2_path_to_hpath_private {n : ℕ} {D E : Set (PParabolic.Space n)}
    {a c b : ℝ} {v : PParabolic.Space n × ℝ → ℝ}
    (hE : IsOpen E) (hEc : IsCompact (closure E)) (hED : closure E ⊆ D)
    (hpath : coldLocalL2Path D a b v) (hcb : c < b) :
    ∃ P : PParabolic.FunctionSpaces.Evolution.HPath E a c,
      ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c,
        (P t : PParabolic.Space n → ℝ) =ᵐ[volume.restrict E] fun x => v (x,t.val) := by
  let F := fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c =>
    (hpath E hE hEc hED t.val ⟨t.property.1, t.property.2.trans_lt hcb⟩).1.toLp
      (fun x => v (x,t.val))
  have hF : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro t
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
      (fun τ : PParabolic.FunctionSpaces.Evolution.ClosedTime a c => fun x => v (x,τ.val))
      (fun τ => (hpath E hE hEc hED τ.val
        ⟨τ.property.1, τ.property.2.trans_lt hcb⟩).1)
      (fun x => v (x,t.val))
      (hpath E hE hEc hED t.val ⟨t.property.1,t.property.2.trans_lt hcb⟩).1).mpr
    have hinc : Tendsto (fun τ : PParabolic.FunctionSpaces.Evolution.ClosedTime a c => τ.val) (𝓝 t)
        (𝓝[Ico a b] t.val) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨continuous_subtype_val.continuousAt,
          Eventually.of_forall fun τ => ⟨τ.property.1,τ.property.2.trans_lt hcb⟩⟩
    exact (hpath E hE hEc hED t.val
      ⟨t.property.1,t.property.2.trans_lt hcb⟩).2.comp hinc
  refine ⟨⟨F,hF⟩,?_⟩
  intro t
  exact (hpath E hE hEc hED t.val ⟨t.property.1,t.property.2.trans_lt hcb⟩).1.coeFn_toLp

private theorem cold_slice_product_l2 {n : ℕ} {D E : Set (PParabolic.Space n)}
    {a b t s : ℝ} {p : PParabolic.Exponent} {v : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hp : 2 < p.val) (hD : IsOpen D)
    (hv : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (D ×ˢ Ioo a b) v G)
    (_hE : IsOpen E) (hEc : IsCompact (closure E)) (hED : closure E ⊆ D)
    (hat : a < t) (_htb : t < b) (hsb : s < b) (_hts : t < s) :
    MemLp (fun z : PParabolic.Space n × ℝ => v z) 2
      ((volume.restrict E).prod (volume.restrict (Ioc t s))) := by
  let t₀ := (a+t)/2
  let t₁ := (s+b)/2
  let K := closure E ×ˢ Icc t₀ t₁
  have ht₀a : a < t₀ := by dsimp [t₀]; linarith
  have ht₀t : t₀ < t := by dsimp [t₀]; linarith
  have ht₁s : s < t₁ := by dsimp [t₁]; linarith
  have ht₁b : t₁ < b := by dsimp [t₁]; linarith
  have hK : IsCompact K := hEc.prod isCompact_Icc
  have hKU : K ⊆ D ×ˢ Ioo a b := by
    intro z hz
    exact ⟨hED hz.1, ht₀a.trans_le hz.2.1, hz.2.2.trans_lt ht₁b⟩
  have hmem := hv.memLp_compact (hD.prod isOpen_Ioo) hK hKU
  have hpq : (2 : ℝ≥0∞) ≤ p.q := by
    change (2 : ℝ≥0∞) ≤ ENNReal.ofReal p.val
    calc
      (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) := by norm_num
      _ ≤ ENNReal.ofReal p.val := ENNReal.ofReal_le_ofReal hp.le
  have hfinite : (volume.restrict K) Set.univ ≠ ∞ := by
    apply ne_of_lt
    simpa only [Measure.restrict_apply_univ] using hK.measure_lt_top
  have hmem2 : MemLp v 2 (volume.restrict K) :=
    hmem.1.mono_exponent_of_measure_support_ne_top
      (fun z hz => (hz (Set.mem_univ z)).elim) hfinite hpq
  have hsub : E ×ˢ Ioc t s ⊆ K := by
    intro z hz
    exact ⟨subset_closure hz.1, le_of_lt (lt_trans ht₀t hz.2.1),
      le_trans hz.2.2 (le_of_lt ht₁s)⟩
  have hrestr := hmem2.mono_measure (Measure.restrict_mono hsub le_rfl)
  simpa only [Measure.prod_restrict, ← Measure.volume_eq_prod] using hrestr

private theorem cold_hpath_clamped_profile {n : ℕ} {D E : Set (PParabolic.Space n)}
    {a b t s : ℝ} {v : PParabolic.Space n × ℝ → ℝ}
    (_hE : IsOpen E) (hEc : IsCompact (closure E)) (hED : closure E ⊆ D)
    (hpath : coldLocalL2Path D a b v)
    (hat : a < t) (hsb : s < b) (hts : t < s) :
    ∃ P : ℝ → Lp ℝ 2 (volume.restrict E), Continuous P ∧
      ∀ r ∈ Icc t s, (P r : PParabolic.Space n → ℝ) =ᵐ[volume.restrict E]
        fun x => v (x,r) := by
  obtain ⟨H,hH⟩ := cold_l2_path_to_hpath_private _hE hEc hED hpath hsb
  let κ : ℝ → PParabolic.FunctionSpaces.Evolution.ClosedTime a s := fun r =>
    ⟨max a (min r s), le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hclamp : Continuous (fun r : ℝ => max a (min r s)) :=
    continuous_const.max (continuous_id.min continuous_const)
  have hκ : Continuous κ := by
    exact hclamp.subtype_mk (fun r => ⟨le_max_left _ _,
      max_le (by linarith) (min_le_right _ _)⟩)
  let P : ℝ → Lp ℝ 2 (volume.restrict E) := fun r => H (κ r)
  refine ⟨P,(H.continuous.comp hκ),?_⟩
  intro r hr
  have hκr : κ r = ⟨r, le_trans hat.le hr.1, hr.2⟩ := by
    apply Subtype.ext
    simp only [κ]
    rw [min_eq_left hr.2, max_eq_right (le_trans hat.le hr.1)]
  change (H (κ r) : PParabolic.Space n → ℝ) =ᵐ[volume.restrict E] fun x => v (x,r)
  rw [hκr]
  exact hH ⟨r, le_trans hat.le hr.1, hr.2⟩

private theorem cold_strip_derivatives_eq_on_open {n : ℕ} {D : Set (PParabolic.Space n)}
    {a b : ℝ} {q f : PParabolic.Space n × ℝ → ℝ} (hD : IsOpen D)
    (he : ∀ x ∈ D, ∀ t ∈ Icc a b, q (x,t) = f (x,t))
    (z : PParabolic.Space n × ℝ) (hzx : z.1 ∈ D) (hzt : z.2 ∈ Ioo a b) :
    q z = f z ∧ PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient q z = PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z ∧
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q z = PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f z := by
  have hnear : q =ᶠ[𝓝 z] f := by
    filter_upwards [(hD.prod isOpen_Ioo).mem_nhds
      (show z ∈ D ×ˢ Ioo a b from ⟨hzx,hzt⟩)] with y hy
    exact he y.1 hy.1 y.2 ⟨hy.2.1.le,hy.2.2.le⟩
  refine ⟨he z.1 hzx z.2 ⟨hzt.1.le,hzt.2.le⟩,?_,?_⟩
  · apply PiLp.ext
    intro i
    change fderiv ℝ q z (PParabolic.FunctionSpaces.Internal.basisVec i,0) = fderiv ℝ f z (PParabolic.FunctionSpaces.Internal.basisVec i,0)
    rw [hnear.fderiv_eq]
  · exact congrArg (fun A : (PParabolic.Space n × ℝ) →L[ℝ] ℝ => A (0,1)) hnear.fderiv_eq

private theorem cold_slice_forward_average_l1_tendsto {n : ℕ}
    {D E : Set (PParabolic.Space n)} {a b t : ℝ} {p : PParabolic.Exponent}
    {v : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hp : 2 < p.val) (hD : IsOpen D)
    (hv : PParabolic.IsWeakSupersolutionWith p (D ×ˢ Ioo a b) v G)
    (hE : IsOpen E) (_hEb : Bornology.IsBounded E)
    (hEc : IsCompact (closure E)) (hED : closure E ⊆ D)
    (hat : a < t) (htb : t < b)
    (hpath : coldLocalL2Path D a b v) :
    (∀ᶠ h : ℝ in 𝓝[>] 0, MemLp
      (fun x => h⁻¹ * (∫ r in t..t+h, v (x,r))-v (x,t)) 1 (volume.restrict E)) ∧
    Tendsto (fun h : ℝ => ∫ x in E,
      |h⁻¹ * (∫ r in t..t+h, v (x,r)) - v (x,t)|)
      (𝓝[>] 0) (𝓝 0) := by
  let s := (t+b)/2
  have hts : t < s := by dsimp [s]; linarith
  have hsb : s < b := by dsimp [s]; linarith
  let μ := volume.restrict E
  have hμfinite : μ Set.univ < ∞ := by
    change (volume.restrict E) Set.univ < ∞
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono subset_closure) hEc.measure_lt_top
  have hμinst : IsFiniteMeasure μ := ⟨hμfinite⟩
  let p₂ : PParabolic.Exponent := ⟨2, by norm_num⟩
  have hp₂q : p₂.q = (2:ℝ≥0∞) := by norm_num [p₂, PParabolic.Exponent.q]
  have hsource₂ := cold_slice_product_l2 hp hD hv.1 hE hEc hED hat htb hsb hts
  have hsourceq : MemLp (fun z : PParabolic.Space n × ℝ => v z) p₂.q
      (μ.prod (volume.restrict (Ioc t s))) := by
    simpa only [μ, hp₂q] using hsource₂
  obtain ⟨P₂,hP₂C,hP₂sec⟩ := cold_hpath_clamped_profile hE hEc hED hpath hat hsb hts
  have hPmemq (r : ℝ) : MemLp (P₂ r) p₂.q μ := by
    simpa only [hp₂q] using (Lp.memLp (P₂ r))
  let Pq : ℝ → Lp ℝ p₂.q μ := fun r => (hPmemq r).toLp (P₂ r)
  have hPqC : Continuous Pq := by
    apply continuous_iff_continuousAt.mpr
    intro r
    have hP₂eq (u : ℝ) : (Lp.memLp (P₂ u)).toLp (P₂ u) = P₂ u := by
      apply Lp.ext
      exact (Lp.memLp (P₂ u)).coeFn_toLp
    have hP₂lim : Tendsto (fun u => (Lp.memLp (P₂ u)).toLp (P₂ u))
        (𝓝 r) (𝓝 ((Lp.memLp (P₂ r)).toLp (P₂ r))) := by
      rw [show (fun u => (Lp.memLp (P₂ u)).toLp (P₂ u)) = P₂ from funext hP₂eq,
        hP₂eq r]
      exact hP₂C.continuousAt
    have hbase := (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
      (fun u x => P₂ u x) (fun u => Lp.memLp (P₂ u))
      (fun x => P₂ r x) (Lp.memLp (P₂ r))).1 hP₂lim
    have hbaseq : Tendsto (fun u => eLpNorm
        ((P₂ u : PParabolic.Space n → ℝ)-(P₂ r : PParabolic.Space n → ℝ)) p₂.q μ)
        (𝓝 r) (𝓝 0) := by simpa only [μ, hp₂q] using hbase
    exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
      (fun u x => P₂ u x) (fun u => hPmemq u)
      (fun x => P₂ r x) (hPmemq r)).2 hbaseq
  let Hbar : ℝ → Lp ℝ p₂.q μ := fun h =>
    h⁻¹ • ∫ r in t..t+h, Pq r
  have hHlim := cold_continuous_lp_interval_average_limit (t:=t) Pq hPqC
  let ν₀ : Measure ℝ := volume.restrict (Ioc t s)
  have hsourceq' : MemLp (fun z : PParabolic.Space n × ℝ => v z) p₂.q (μ.prod ν₀) := by
    simpa only [ν₀] using hsourceq
  have hsmall : ∀ᶠ h : ℝ in 𝓝[>] 0, h < s-t :=
    (eventually_lt_nhds (sub_pos.mpr hts)).filter_mono nhdsWithin_le_nhds
  have hvalid : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h ∧ h < s-t := by
    filter_upwards [self_mem_nhdsWithin,hsmall] with h hh hhs
    exact ⟨hh,hhs⟩
  have hineq : ∀ h : ℝ, 0 < h → h < s-t →
      MemLp (fun x => h⁻¹ * (∫ r in t..t+h, v (x,r))-v (x,t)) 1 μ ∧
      ∫ x in E, |h⁻¹ * (∫ r in t..t+h, v (x,r)) - v (x,t)| ≤
        μ.real Set.univ ^ (1/2:ℝ) * ‖Hbar h-Pq t‖ := by
    intro h hh hhs
    let νh : Measure ℝ := volume.restrict (Ioc t (t+h))
    have hupper : t+h ≤ s := by linarith
    have hsub : Ioc t (t+h) ⊆ Ioc t s := by
      intro r hr
      exact ⟨hr.1, le_trans hr.2 hupper⟩
    have hsourceh : MemLp (fun z : PParabolic.Space n × ℝ => v z) p₂.q (μ.prod νh) := by
      apply hsourceq'.mono_measure
      exact Measure.prod_mono le_rfl (Measure.restrict_mono hsub le_rfl)
    have hPmatch (r : ℝ) (hr : r ∈ Ioc t (t+h)) :
        (Pq r : PParabolic.Space n → ℝ) =ᵐ[μ] fun x => v (x,r) := by
      have hr' : r ∈ Icc t s :=
        ⟨hr.1.le, le_trans hr.2 hupper⟩
      exact (hPmemq r).coeFn_toLp.trans (hP₂sec r hr')
    have hsections : ∀ᵐ r ∂νh,
        (Pq r : PParabolic.Space n → ℝ) =ᵐ[μ] fun x => v (x,r) := by
      apply (ae_restrict_iff' measurableSet_Ioc).2
      exact Eventually.of_forall hPmatch
    have hPint : Integrable Pq νh := by
      have hKcompact : IsCompact (Icc t (t+h)) := isCompact_Icc
      have hc : IntegrableOn Pq (Icc t (t+h)) volume :=
        (hPqC.continuousOn : ContinuousOn Pq (Icc t (t+h))).integrableOn_compact
          (μ := volume) hKcompact
      have hc' := hc.mono_set (Ioc_subset_Icc_self : Ioc t (t+h) ⊆ Icc t (t+h))
      change Integrable Pq (volume.restrict (Ioc t (t+h)))
      exact hc'
    have hsectionMean := PParabolic.Existence.Internal.integral_Lp_sections_sigmaFinite p₂
      hsourceh hPint hsections
    have hmeanEq : Hbar h = h⁻¹ • ∫ r, Pq r ∂νh := by
      dsimp [Hbar,νh]
      congr 1
      exact (intervalIntegral.integral_of_le (by linarith))
    have hbarAE : (fun x => Hbar h x) =ᵐ[μ]
        fun x => h⁻¹ * (∫ r in t..t+h, v (x,r)) := by
      have he := (Lp.coeFn_smul h⁻¹ (∫ r, Pq r ∂νh)).trans
        (hsectionMean.const_smul h⁻¹)
      rw [← hmeanEq] at he
      filter_upwards [he] with x hx
      have hraw : (∫ r in t..t+h, v (x,r)) = ∫ r, v (x,r) ∂νh := by
        rw [intervalIntegral.integral_of_le (by linarith)]
      have hx' : Hbar h x = h⁻¹ * ∫ r, v (x,r) ∂νh := by
        simpa only [Pi.smul_apply, smul_eq_mul] using hx
      simpa only [hraw] using hx'
    have hbaseMem : MemLp (fun x => Hbar h x-Pq t x) 2 μ := by
      have hm : MemLp (fun x => Hbar h x-Pq t x) p₂.q μ :=
        (Lp.memLp (Hbar h-Pq t)).ae_eq (Lp.coeFn_sub _ _)
      simpa only [hp₂q] using hm
    have hPqt : (Pq t : PParabolic.Space n → ℝ) =ᵐ[μ] fun x => v (x,t) :=
      (hPmemq t).coeFn_toLp.trans (hP₂sec t ⟨le_rfl,le_of_lt hts⟩)
    have hdiff : (fun x => h⁻¹ * (∫ r in t..t+h, v (x,r))-v (x,t)) =ᵐ[μ]
        fun x => Hbar h x-Pq t x := by
      filter_upwards [hbarAE,hPqt] with x hx ht
      rw [hx,ht]
    have hactualMem : MemLp
        (fun x => h⁻¹ * (∫ r in t..t+h, v (x,r))-v (x,t)) 2 μ :=
      hbaseMem.ae_eq hdiff.symm
    have hactualMem1 : MemLp
        (fun x => h⁻¹ * (∫ r in t..t+h, v (x,r))-v (x,t)) 1 μ :=
      hactualMem.mono_exponent (by norm_num)
    have hCS := cold_integral_abs_le_l2 hactualMem
    have hnormEq : (eLpNorm
        (fun x => h⁻¹ * (∫ r in t..t+h, v (x,r))-v (x,t)) 2 μ).toReal =
        ‖Hbar h-Pq t‖ := by
      rw [eLpNorm_congr_ae hdiff]
      have hcoe : (fun x => Hbar h x-Pq t x) =ᵐ[μ]
          (Hbar h-Pq t : Lp ℝ p₂.q μ) := (Lp.coeFn_sub _ _).symm
      rw [eLpNorm_congr_ae hcoe]
      simpa only [hp₂q] using (Lp.norm_def (Hbar h-Pq t)).symm
    have hCS' := hCS
    rw [hnormEq] at hCS'
    exact ⟨hactualMem1, by simpa only [μ] using hCS'⟩
  have hnormlim : Tendsto (fun h : ℝ => ‖Hbar h-Pq t‖)
      (𝓝[>] 0) (𝓝 0) := by
    have hconst : Tendsto (fun _ : ℝ => Pq t) (𝓝[>] 0) (𝓝 (Pq t)) :=
      tendsto_const_nhds
    have hs := hHlim.sub hconst
    simpa only [sub_self, norm_zero] using hs.norm
  let B : ℝ → ℝ := fun h => μ.real Set.univ ^ (1/2:ℝ) * ‖Hbar h-Pq t‖ +
    if 0 < h ∧ h < s-t then 0 else
      ∫ x in E, |h⁻¹ * (∫ r in t..t+h, v (x,r)) - v (x,t)|
  have hBlim : Tendsto B (𝓝[>] 0) (𝓝 0) := by
    have hconst : Tendsto (fun _ : ℝ => μ.real Set.univ ^ (1/2:ℝ))
        (𝓝[>] 0) (𝓝 (μ.real Set.univ ^ (1/2:ℝ))) := tendsto_const_nhds
    have hb : Tendsto (fun h : ℝ => μ.real Set.univ ^ (1/2:ℝ) *
        ‖Hbar h-Pq t‖) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using hconst.mul hnormlim
    have hbeq : B =ᶠ[𝓝[>] 0] fun h => μ.real Set.univ ^ (1/2:ℝ) * ‖Hbar h-Pq t‖ := by
      filter_upwards [hvalid] with h hh
      simp [B,hh]
    exact hb.congr' hbeq.symm
  have hbound : ∀ h : ℝ,
      ∫ x in E, |h⁻¹ * (∫ r in t..t+h, v (x,r)) - v (x,t)| ≤ B h := by
    intro h
    by_cases hh : 0 < h ∧ h < s-t
    · simp [B,hh]
      simpa only [one_div] using (hineq h hh.1 hh.2).2
    · simp [B,hh]
      exact mul_nonneg
        (Real.rpow_nonneg (measureReal_nonneg (μ := μ) (s := Set.univ)) _)
        (norm_nonneg _)
  have hnonneg (h : ℝ) : 0 ≤
      ∫ x in E, |h⁻¹ * (∫ r in t..t+h, v (x,r)) - v (x,t)| :=
    integral_nonneg fun _ => abs_nonneg _
  have hmem : ∀ᶠ h : ℝ in 𝓝[>] 0,
      MemLp (fun x => h⁻¹ * (∫ r in t..t+h, v (x,r))-v (x,t)) 1 μ := by
    filter_upwards [hvalid] with h hh
    exact (hineq h hh.1 hh.2).1
  exact ⟨hmem, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hBlim
    hnonneg hbound⟩

end Wiener.LocalEnergy.Degenerate
