/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
public import PParabolic.FunctionSpaces.GelfandTriple.DirichletTimeReflection
import PParabolic.FunctionSpaces.GelfandTriple.TimeSmoothingEstimates
import PParabolic.FunctionSpaces.TimeDependent.TimeConvolution.RayApproximation

/-! Positive time smoothing for reflected Dirichlet paths at the lower time boundary. -/

public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology Convolution RealInnerProductSpace

namespace PParabolic.FunctionSpaces.DirichletSpace

private instance instOrderedModuleValueLpBottomSmoothing
    {n : ℕ} {D : Set (PParabolic.Space n)} :
    IsOrderedModule ℝ (PParabolic.FunctionSpaces.ValueLp D) where
  smul_le_smul_of_nonneg_left := by
    intro a ha f g hfg
    rw [← MeasureTheory.Lp.coeFn_le] at hfg ⊢
    filter_upwards [hfg, MeasureTheory.Lp.coeFn_smul a f,
      MeasureTheory.Lp.coeFn_smul a g] with x hfgx hfx hgx
    rw [hfx, hgx]
    exact mul_le_mul_of_nonneg_left hfgx ha
  smul_le_smul_of_nonneg_right := by
    intro b hb a₁ a₂ ha
    rw [← MeasureTheory.Lp.coeFn_le]
    filter_upwards [MeasureTheory.Lp.coeFn_smul a₁ b,
      MeasureTheory.Lp.coeFn_smul a₂ b,
      (MeasureTheory.Lp.coeFn_nonneg b).2 hb] with x h₁ h₂ hbx
    rw [h₁, h₂]
    exact mul_le_mul_of_nonneg_right ha hbx

private def positiveTimeL2Cast {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q = 2) :
    Lp ℝ 2 μ ≃ₗᵢ[ℝ] Lp ℝ q μ := by
  cases hq
  exact LinearIsometryEquiv.refl ℝ _

private theorem positive_time_l2Cast_coe {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q = 2) (u : Lp ℝ 2 μ) :
    (positiveTimeL2Cast μ hq u : α → ℝ) =ᵐ[μ] (u : α → ℝ) := by
  cases hq
  exact Eventually.of_forall fun _ => rfl

private theorem positive_time_scalar_fubini
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsFiniteMeasure μ] [SFinite μ] [SFinite ν]
    {r : β → α → ℝ} {v : β → Lp ℝ 2 μ} {k : β → ℝ} {g : Lp ℝ 2 μ}
    (hv : Integrable v ν) (hk : AEStronglyMeasurable k ν)
    (hkb : ∃ C, ∀ᵐ s ∂ν, ‖k s‖ ≤ C)
    (hr : ∀ᵐ s ∂ν, r s =ᵐ[μ] (v s))
    (hclass : g = ∫ s, k s • v s ∂ν)
    (hprod : Integrable (fun z : α × β => k z.2 * r z.2 z.1) (μ.prod ν)) :
    Integrable (fun x => ∫ s, k s * r s x ∂ν) μ ∧
      (g : α → ℝ) =ᵐ[μ] fun x => ∫ s, k s * r s x ∂ν := by
  obtain ⟨C, hC⟩ := hkb
  have hkv : Integrable (fun s => k s • v s) ν := hv.bdd_smul C hk hC
  have hscalar : Integrable (fun x => ∫ s, k s * r s x ∂ν) μ := by
    simpa only [Pi.mul_apply, Function.comp_apply] using hprod.integral_prod_left
  have hg : Integrable (fun x : α => g x) μ := by
    exact memLp_one_iff_integrable.mp
      ((Lp.memLp g).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2))
  have hset :
      ∀ A : Set α, MeasurableSet A → μ A < (∞ : ℝ≥0∞) →
        (∫ x in A, g x ∂μ) = ∫ x in A, (∫ s, k s * r s x ∂ν) ∂μ := by
    intro A hA hAμ
    let χ : Lp ℝ 2 μ := indicatorConstLp 2 hA hAμ.ne (1 : ℝ)
    calc
      (∫ x in A, g x ∂μ) = ⟪χ, g⟫ := (L2.inner_indicatorConstLp_one hA hAμ.ne g).symm
      _ = ⟪χ, ∫ s, k s • v s ∂ν⟫ := congrArg (fun w : Lp ℝ 2 μ => ⟪χ, w⟫) hclass
      _ = ∫ s, ⟪χ, k s • v s⟫ ∂ν :=
        (ContinuousLinearMap.integral_comp_comm (innerSL ℝ χ) hkv).symm
      _ = ∫ s, k s * ∫ x in A, r s x ∂μ ∂ν := by
        apply integral_congr_ae
        filter_upwards [hr] with s hs
        calc
          ⟪χ, k s • v s⟫ = k s * ⟪χ, v s⟫ := by simp [inner_smul_right]
          _ = k s * ∫ x in A, (v s) x ∂μ := by
            rw [L2.inner_indicatorConstLp_one hA hAμ.ne]
          _ = k s * ∫ x in A, r s x ∂μ := by
            congr 1
            exact integral_congr_ae
              (hs.symm.filter_mono (ae_mono Measure.restrict_le_self))
      _ = ∫ x in A, (∫ s, k s * r s x ∂ν) ∂μ := by
        have hprodA : Integrable (fun z : α × β => k z.2 * r z.2 z.1)
            ((μ.restrict A).prod ν) := by
          rw [Measure.restrict_prod_eq_prod_univ]
          exact hprod.mono_measure Measure.restrict_le_self
        have hswap := integral_integral_swap
          (f := fun x s => k s * r s x) hprodA
        calc
          _ = ∫ s, ∫ x in A, k s * r s x ∂μ ∂ν := by
            apply integral_congr_ae
            exact Eventually.of_forall fun s => by
              change k s * ∫ x in A, r s x ∂μ =
                ∫ x in A, k s * r s x ∂μ
              rw [integral_const_mul]
          _ = _ := hswap.symm
  exact ⟨hscalar, Integrable.ae_eq_of_forall_setIntegral_eq
    (fun x : α => g x) (fun x => ∫ s, k s * r s x ∂ν) hg hscalar hset⟩

set_option linter.style.haveILetI false in
/--
Smooth the actual one-bottom reflected value and dual profiles on the full
line. The convolution derivative is identified from the same whole-line weak
identity, and both graph errors converge on the complete continuation ray.
-/
theorem exists_nonneg_timeSmoothing_with_dual_derivative
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (a c : ℝ) (v : ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (d : ℝ → StrongDual ℝ (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb))
    (hv : MemLp v p.q volume) (hd : MemLp d p.dual.q volume)
    (hnonneg : ∀ᵐ t ∂volume, 0 ≤
      PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
        (PParabolic.old_energy_exponent_bridge hn hp2) (v t))
    (hzero : ∀ᵐ t ∂volume, t ∉ Icc a c → v t = 0 ∧ d t = 0)
    (hweak : ∀ (x : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
      (φ : ℝ → ℝ) (_hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (_hc : HasCompactSupport φ),
      (∫ t, (PParabolic.FunctionSpaces.DirichletSpace.valueToDual
        ((PParabolic.isEnergyExponent_iff n p).2
          (PParabolic.old_energy_exponent_bridge hn hp2)) (v t)) x * deriv φ t
        ∂volume) = -(∫ t, (d t) x * φ t ∂volume)) :
    ∃ ε : ℕ → {r : ℝ // 0 < r},
      Tendsto (fun j => (ε j).val) atTop (𝓝 0) ∧
      ∃ f : ℕ → ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
        (∀ j t, f j t = ∫ s,
          PParabolic.FunctionSpaces.Internal.Evolution.timeKernel (ε j) (t-s) • v s
            ∂volume) ∧
        (∀ j, ContDiff ℝ (⊤ : ℕ∞) (f j) ∧ HasCompactSupport (f j)) ∧
        (∀ j t, PParabolic.FunctionSpaces.DirichletSpace.valueToDual
          ((PParabolic.isEnergyExponent_iff n p).2
            (PParabolic.old_energy_exponent_bridge hn hp2)) (deriv (f j) t) =
          ∫ s, PParabolic.FunctionSpaces.Internal.Evolution.timeKernel (ε j) (t-s) • d s
            ∂volume) ∧
        (∀ j t, 0 ≤ PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
          (PParabolic.old_energy_exponent_bridge hn hp2) (f j t)) ∧
        Tendsto (fun j => eLpNorm (fun t => f j t - v t) p.q
          (volume.restrict (Ioi a))) atTop (𝓝 0) ∧
        Tendsto (fun j => eLpNorm (fun t =>
          PParabolic.FunctionSpaces.DirichletSpace.valueToDual
            ((PParabolic.isEnergyExponent_iff n p).2
              (PParabolic.old_energy_exponent_bridge hn hp2)) (deriv (f j) t) - d t)
          p.dual.q (volume.restrict (Ioi a))) atTop (𝓝 0) := by
  let ε : ℕ → {r : ℝ // 0 < r} := fun j =>
    ⟨((j : ℝ) + 2)⁻¹, by positivity⟩
  have hε : Tendsto (fun j => (ε j).val) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ε, one_div, Nat.cast_add, Nat.cast_ofNat] using
      (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) (1 : ℝ)).comp
        (tendsto_add_atTop_nat 2)
  let hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val :=
    PParabolic.old_energy_exponent_bridge hn hp2
  let hpE : PParabolic.IsEnergyExponent n p :=
    (PParabolic.isEnergyExponent_iff n p).2 hp
  let jmap : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb →L[ℝ]
      StrongDual ℝ (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :=
    PParabolic.FunctionSpaces.DirichletSpace.valueToDual (hn := hn) (ho := ho) (hb := hb) hpE
  let J : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb →L[ℝ]
      PParabolic.FunctionSpaces.ValueLp D :=
    PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap hp
  let f : ℕ → ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb := fun k =>
    PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing (ε k) v
  have hfiniteMeasure : IsFiniteMeasure (volume.restrict (Icc a c)) :=
    isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  letI := hfiniteMeasure
  have hVIcc : IntegrableOn v (Icc a c) volume := by
    change Integrable v (volume.restrict (Icc a c))
    exact (hv.mono_measure (Measure.restrict_le_self (s := Icc a c))).integrable
      p.q_one_lt.le
  have hDIcc : IntegrableOn d (Icc a c) volume := by
    change Integrable d (volume.restrict (Icc a c))
    exact (hd.mono_measure (Measure.restrict_le_self (s := Icc a c))).integrable
      p.dual.q_one_lt.le
  have hVindicator : Integrable ((Icc a c).indicator v) volume :=
    (integrable_indicator_iff (s := Icc a c) (μ := volume) (f := v)
      measurableSet_Icc).2 hVIcc
  have hDindicator : Integrable ((Icc a c).indicator d) volume :=
    (integrable_indicator_iff (s := Icc a c) (μ := volume) (f := d)
      measurableSet_Icc).2 hDIcc
  have hVae : (Icc a c).indicator v =ᵐ[volume] v := by
    filter_upwards [hzero] with t ht
    by_cases htc : t ∈ Icc a c
    · simp [htc]
    · simp [htc, (ht htc).1]
  have hDae : (Icc a c).indicator d =ᵐ[volume] d := by
    filter_upwards [hzero] with t ht
    by_cases htc : t ∈ Icc a c
    · simp [htc]
    · simp [htc, (ht htc).2]
  have hVint : Integrable v volume := hVindicator.congr hVae
  have hDint : Integrable d volume := hDindicator.congr hDae
  have hconv (k : ℕ) (t : ℝ) : f k t =
      ∫ s, PParabolic.FunctionSpaces.Internal.Evolution.timeKernel (ε k) (t-s) • v s
        ∂volume := by
    dsimp [f]
    rw [PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing,
      convolution_lsmul_swap]
  have hsmooth (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (f k) := by
    dsimp [f]
    exact PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeSmoothing (ε k)
      hVint.locallyIntegrable
  have hwidth (k : ℕ) : (ε k).val ≤ 1 := by
    dsimp [ε]
    have hk : 1 ≤ (k : ℝ) + 2 := by exact_mod_cast (show 1 ≤ k + 2 by omega)
    exact (inv_le_one₀ (by positivity)).2 hk
  have hzeroV : ∀ᵐ s ∂volume, s ∉ Icc a c → v s = 0 := by
    filter_upwards [hzero] with s hs hsac
    exact (hs hsac).1
  have hcompact (k : ℕ) : HasCompactSupport (f k) := by
    apply HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    intro t hmem
    have hft : f k t ≠ 0 := Function.mem_support.mp hmem
    by_contra htout
    rw [hconv k t] at hft
    have hzeroInt : ∫ s,
        PParabolic.FunctionSpaces.Internal.Evolution.timeKernel (ε k) (t-s) • v s
          ∂volume = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hzeroV] with s hs
      by_cases hk : PParabolic.FunctionSpaces.Internal.Evolution.timeKernel
          (ε k) (t-s) = 0
      · simp [hk]
      · have hks : t-s ∈ Set.Ioo (-((ε k).val)) (ε k).val := by
          have hm : t-s ∈ Function.support
              (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel (ε k)) :=
            Function.mem_support.mpr hk
          rw [PParabolic.FunctionSpaces.Internal.Evolution.support_timeKernel] at hm
          exact hm
        have hsac : s ∉ Icc a c := by
          intro hsac
          by_cases hleft : t < a - 1
          · have hsge : a ≤ s := hsac.1
            have hlow : -1 < t-s := by
              have := hks.1
              have heps : -1 ≤ -((ε k).val) := by linarith [hwidth k]
              linarith
            linarith
          · have hright : c + 1 < t := by
              by_contra h
              have hmem : t ∈ Icc (a - 1) (c + 1) :=
                ⟨le_of_not_gt hleft, le_of_not_gt h⟩
              exact htout hmem
            have hsle : s ≤ c := hsac.2
            have hupp : t-s < 1 := by
              have := hks.2
              linarith [hwidth k]
            linarith
        simp [(hs hsac)]
    rw [hzeroInt] at hft
    exact hft rfl
  have hderiv (k : ℕ) (t : ℝ) :
      deriv (f k) t =
        ∫ s, deriv (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel (ε k))
          (t-s) • v s ∂volume := by
    dsimp [f]
    have h := (PParabolic.FunctionSpaces.Internal.Evolution.hasDerivAt_timeSmoothing
      (ε k) hVint.locallyIntegrable t).deriv
    simpa only [convolution_lsmul_swap] using h
  have hderivConv (k : ℕ) (t : ℝ) :
      jmap (deriv (f k) t) =
        ∫ s, PParabolic.FunctionSpaces.Internal.Evolution.timeKernel (ε k) (t-s) • d s
          ∂volume := by
    rw [hderiv]
    apply ContinuousLinearMap.ext
    intro x
    let φ : ℝ → ℝ := fun s =>
      PParabolic.FunctionSpaces.Internal.Evolution.timeKernel (ε k) (t-s)
    have hφ : ContDiff ℝ (⊤ : ℕ∞) φ := by
      dsimp [φ]
      exact (PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeKernel (ε k)).comp
        (contDiff_const.sub contDiff_id)
    have hcφ : HasCompactSupport φ := by
      dsimp [φ]
      exact (PParabolic.FunctionSpaces.Internal.Evolution.hasCompactSupport_timeKernel
        (ε k)).comp_homeomorph (Homeomorph.subLeft t)
    have hφd (s : ℝ) : deriv (fun r : ℝ =>
        PParabolic.FunctionSpaces.Internal.Evolution.timeKernel (ε k) (t-r)) s = -deriv
        (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel (ε k)) (t-s) := by
      have hcomp : HasDerivAt
          (fun r : ℝ => PParabolic.FunctionSpaces.Internal.Evolution.timeKernel (ε k) (t-r))
          (deriv (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel (ε k)) (t-s) * (-1)) s :=
        ((PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeKernel (ε k)).differentiable
          (by simp) (t-s)).hasDerivAt.comp s ((hasDerivAt_id s).const_sub t)
      rw [hcomp.deriv, mul_neg_one]
    have hweakx := hweak x (fun s =>
      PParabolic.FunctionSpaces.Internal.Evolution.timeKernel (ε k) (t-s)) hφ hcφ
    have hweakx' : -(∫ s, (jmap (v s)) x *
        deriv (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel (ε k)) (t-s)
        ∂volume) = -(∫ s, (d s) x *
          PParabolic.FunctionSpaces.Internal.Evolution.timeKernel (ε k) (t-s)
          ∂volume) := by
      simpa only [hφd, integral_neg, mul_neg] using hweakx
    have hweakx : ∫ s, (jmap (v s)) x *
        deriv (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel (ε k)) (t-s)
        ∂volume = ∫ s, (d s) x *
          PParabolic.FunctionSpaces.Internal.Evolution.timeKernel (ε k) (t-s)
          ∂volume := neg_injective hweakx'
    have hk' : Continuous (deriv
        (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel (ε k))) :=
      (PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeKernel (ε k)).continuous_deriv
        (by simp)
    have hc' := PParabolic.FunctionSpaces.Internal.Evolution.hasCompactSupport_timeKernel
      (ε k)
    have hleft : Integrable
        (fun s => deriv (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel (ε k))
          (t-s) • v s) volume := by
      obtain ⟨C, hC⟩ := hc'.deriv.exists_bound_of_continuous hk'
      exact hVint.bdd_smul C
        (hk'.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
        (Eventually.of_forall fun s => hC (t-s))
    have hright : Integrable
        (fun s => PParabolic.FunctionSpaces.Internal.Evolution.timeKernel (ε k)
          (t-s) • d s) volume := by
      obtain ⟨C, hC⟩ := hc'.exists_bound_of_continuous
        (PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeKernel (ε k)).continuous
      exact hDint.bdd_smul C
        ((PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeKernel (ε k)).continuous.comp
          (continuous_const.sub continuous_id)).aestronglyMeasurable
        (Eventually.of_forall fun s => hC (t-s))
    calc
      (jmap (∫ s, deriv
          (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel (ε k)) (t-s) • v s
          ∂volume)) x = (∫ s, jmap (deriv
          (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel (ε k)) (t-s) • v s)
          ∂volume) x := by rw [← jmap.integral_comp_comm hleft]
      _ = ∫ s, (jmap (deriv
          (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel (ε k)) (t-s) • v s)) x
          ∂volume := by rw [ContinuousLinearMap.integral_apply (jmap.integrable_comp hleft)]
      _ = ∫ s, (jmap (v s)) x * deriv
          (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel (ε k)) (t-s) ∂volume := by
            apply integral_congr_ae
            exact Eventually.of_forall fun s => by
              simp [map_smul, smul_apply, smul_eq_mul, mul_comm]
      _ = ∫ s, (d s) x * PParabolic.FunctionSpaces.Internal.Evolution.timeKernel
          (ε k) (t-s) ∂volume := hweakx
      _ = (∫ s, PParabolic.FunctionSpaces.Internal.Evolution.timeKernel (ε k)
          (t-s) • d s ∂volume) x := by
            rw [ContinuousLinearMap.integral_apply hright]
            apply integral_congr_ae
            exact Eventually.of_forall fun s => by
              simp [smul_apply, smul_eq_mul, mul_comm]
  have hpos (k : ℕ) (t : ℝ) :
      0 ≤ PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
        (PParabolic.old_energy_exponent_bridge hn hp2) (f k t) := by
    have hpos0 : ∀ᵐ s ∂volume, 0 ≤ J (v s) := by
      change ∀ᵐ s ∂volume, 0 ≤
        PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap
          hp (v s)
      filter_upwards [hnonneg] with s hs
      change 0 ≤ PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
        (PParabolic.old_energy_exponent_bridge hn hp2) (v s) at hs
      rw [PParabolic.FunctionSpaces.DirichletSpace.toValueContinuousLinearMap_apply]
      exact hs
    have hmap := PParabolic.FunctionSpaces.Internal.Evolution.map_timeSmoothing
      (ε k) J hVint.locallyIntegrable t
    change 0 ≤ J (PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing (ε k) v t)
    rw [hmap, PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing_eq_integral]
    apply integral_nonneg_of_ae
    have htrans := (volume.measurePreserving_sub_left t).quasiMeasurePreserving.ae hpos0
    filter_upwards [htrans] with s hs
    exact smul_nonneg
      (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel_nonneg (ε k) s) hs
  have hvalLim := PParabolic.FunctionSpaces.Internal.Evolution.tendsto_eLpNorm_timeSmoothing_sub p v hv ε hε
  have hdualLim := PParabolic.FunctionSpaces.Internal.Evolution.tendsto_eLpNorm_timeSmoothing_sub
    p.dual d hd ε hε
  refine ⟨ε, hε, f, hconv, ?_, hderivConv, hpos, ?_, ?_⟩
  · intro k
    exact ⟨hsmooth k, hcompact k⟩
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hvalLim
      (fun _ => bot_le)
    intro k
    exact eLpNorm_mono_measure (fun t =>
      PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing (ε k) v t - v t)
      (Measure.restrict_le_self)
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdualLim
      (fun _ => bot_le)
    intro k
    have hEq : (fun t => jmap (deriv (f k) t) - d t) =
        fun t => PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing (ε k) d t - d t := by
      funext t
      rw [hderivConv k t, PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing,
        convolution_lsmul_swap]
    calc
      _ = eLpNorm (fun t =>
          PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing (ε k) d t - d t)
          p.dual.q (volume.restrict (Ioi a)) := by
            exact eLpNorm_congr_ae (Eventually.of_forall fun t => congrFun hEq t)
      _ ≤ eLpNorm (fun t =>
          PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing (ε k) d t - d t)
          p.dual.q volume := eLpNorm_mono_measure _ Measure.restrict_le_self

/--
A compactly supported one-bottom path has a jointly measurable scalar representative
on a finite time window. For each convolution time its scalar sections satisfy the
actual convolution identity by Fubini. -/
theorem exists_timeSmoothing_scalar_representative
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (a c : ℝ) (v : ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hv : MemLp v p.q volume)
    (hzero : ∀ᵐ s ∂volume, s ∉ Icc a c → v s = 0)
    (ε : ℕ → {r : ℝ // 0 < r})
    (f : ℕ → ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hconv : ∀ j t, f j t = ∫ s,
      PParabolic.FunctionSpaces.Internal.Evolution.timeKernel (ε j) (t-s) • v s
        ∂volume) :
    ∃ r : PParabolic.FunctionSpaces.Evolution.Time (min a c - 1) (max a c + 1) →
        PParabolic.Space n → ℝ,
      StronglyMeasurable (fun z : PParabolic.Space n ×
        PParabolic.FunctionSpaces.Evolution.Time (min a c - 1) (max a c + 1) => r z.2 z.1) ∧
      (∀ᵐ s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (min a c - 1) (max a c + 1),
        (fun x => r s x) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap
            (PParabolic.old_energy_exponent_bridge hn hp2) (v s.val) :
              PParabolic.FunctionSpaces.ValueLp D) : PParabolic.Space n → ℝ)) ∧
      (∀ j t, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        Integrable (fun s : PParabolic.FunctionSpaces.Evolution.Time
          (min a c - 1) (max a c + 1) =>
          PParabolic.FunctionSpaces.Internal.Evolution.timeKernel (ε j) (t-s.val) * r s x)
          (PParabolic.FunctionSpaces.Evolution.timeMeasure (min a c - 1) (max a c + 1))) ∧
      (∀ j t, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap
          (PParabolic.old_energy_exponent_bridge hn hp2) (f j t) :
            PParabolic.FunctionSpaces.ValueLp D) : PParabolic.Space n → ℝ) x =
          ∫ s : PParabolic.FunctionSpaces.Evolution.Time (min a c - 1) (max a c + 1),
            PParabolic.FunctionSpaces.Internal.Evolution.timeKernel
              (ε j) (t-s.val) * r s x
              ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (min a c - 1) (max a c + 1)) := by
  let A := min a c - 1
  let B := max a c + 1
  let μD := PParabolic.FunctionSpaces.spatialMeasure D
  let μR := PParabolic.FunctionSpaces.Evolution.timeMeasure A B
  let μST := μD.prod μR
  let hp := PParabolic.old_energy_exponent_bridge hn hp2
  let p₂ : PParabolic.Exponent := ⟨2, by norm_num⟩
  have hp₂q : p₂.q = (2 : ℝ≥0∞) := by norm_num [p₂, PParabolic.Exponent.q]
  have hAB : A < B := by
    dsimp [A, B]
    have hminmax : min a c ≤ max a c := min_le_max
    linarith
  have hIcc : Icc a c ⊆ Ioo A B := by
    intro s hs
    rcases hs with ⟨hslo, hshi⟩
    constructor
    · dsimp [A]
      have hmin : min a c ≤ a := min_le_left a c
      linarith [hslo]
    · dsimp [B]
      have hmax : c ≤ max a c := le_max_right a c
      linarith [hshi]
  let J : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb →L[ℝ]
      PParabolic.FunctionSpaces.ValueLp D :=
    PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap hp
  let J₂ : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb →L[ℝ]
      Lp ℝ p₂.q μD :=
    (positiveTimeL2Cast μD hp₂q).toContinuousLinearEquiv.toContinuousLinearMap.comp J
  have hJ₂same (u : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
      (J₂ u : PParabolic.Space n → ℝ) =ᵐ[μD]
        (J u : PParabolic.Space n → ℝ) :=
    by
      change (positiveTimeL2Cast μD hp₂q (J u) : _ → ℝ) =ᵐ[μD] _
      exact positive_time_l2Cast_coe μD hp₂q (J u)
  have hJp : MemLp (fun s => J₂ (v s)) p.q volume := J₂.comp_memLp' hv
  have hJzero : ∀ᵐ s ∂volume, s ∉ Icc a c → J (v s) = 0 := by
    filter_upwards [hzero] with s hs hsac
    rw [hs hsac]
    simp [J]
  have hJpRestr : MemLp (fun s : ℝ => J₂ (v s)) p.q (volume.restrict (Ioo A B)) :=
    hJp.mono_measure (Measure.restrict_le_self (s := Ioo A B))
  have hJpR : MemLp (fun s : PParabolic.FunctionSpaces.Evolution.Time A B => J₂ (v s.val))
      p.q μR := by
    have hJpRestr' := hJpRestr
    rw [← map_comap_subtype_coe measurableSet_Ioo] at hJpRestr'
    have hmap : MemLp (fun s : ℝ => J₂ (v s)) p.q
        ((PParabolic.FunctionSpaces.Evolution.timeMeasure A B).map
          (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time A B → ℝ)) := by
      simpa only [PParabolic.FunctionSpaces.Evolution.timeMeasure] using hJpRestr'
    have h := (MeasurableEmbedding.subtype_coe measurableSet_Ioo).memLp_map_measure_iff.mp hmap
    simpa only [Function.comp_def, μR] using h
  have hJpOrig : MemLp (fun s => J (v s)) p.q volume := J.comp_memLp' hv
  have hJpOrigRestr : MemLp (fun s : ℝ => J (v s)) p.q (volume.restrict (Ioo A B)) :=
    hJpOrig.mono_measure (Measure.restrict_le_self (s := Ioo A B))
  have hJpOrigR : MemLp
      (fun s : PParabolic.FunctionSpaces.Evolution.Time A B => J (v s.val)) p.q μR := by
    have hJpOrigRestr' := hJpOrigRestr
    rw [← map_comap_subtype_coe measurableSet_Ioo] at hJpOrigRestr'
    have hmap : MemLp (fun s : ℝ => J (v s)) p.q
        ((PParabolic.FunctionSpaces.Evolution.timeMeasure A B).map
          (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time A B → ℝ)) := by
      simpa only [PParabolic.FunctionSpaces.Evolution.timeMeasure] using hJpOrigRestr'
    have h := (MeasurableEmbedding.subtype_coe measurableSet_Ioo).memLp_map_measure_iff.mp hmap
    simpa only [Function.comp_def, μR] using h
  have hJintR : Integrable
      (fun s : PParabolic.FunctionSpaces.Evolution.Time A B => J (v s.val)) μR :=
    hJpOrigR.integrable p.q_one_lt.le
  let μI := PParabolic.FunctionSpaces.Evolution.timeMeasure A B
  let : IsFiniteMeasure μI := PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_finite A B
  have hJ2R : MemLp (fun s : PParabolic.FunctionSpaces.Evolution.Time A B => J₂ (v s.val))
      p₂.q μR := by
    have hle : p₂.q ≤ p.q := by
      rw [hp₂q]
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
      change ENNReal.ofReal 2 ≤ ENNReal.ofReal p.val
      exact ENNReal.ofReal_le_ofReal hp2.le
    exact hJpR.mono_exponent hle
  have hVint : Integrable v volume := by
    have hVI : IntegrableOn v (Icc a c) volume := by
      change Integrable v (volume.restrict (Icc a c))
      exact (hv.mono_measure (Measure.restrict_le_self (s := Icc a c))).integrable
        p.q_one_lt.le
    have hVIindicator : Integrable ((Icc a c).indicator v) volume :=
      (integrable_indicator_iff (s := Icc a c) (μ := volume) measurableSet_Icc).2 hVI
    have hVae : (Icc a c).indicator v =ᵐ[volume] v := by
      filter_upwards [hzero] with s hs
      by_cases hsc : s ∈ Icc a c
      · simp [hsc]
      · simp [hsc, (hs hsc)]
    exact hVIindicator.congr hVae
  let : IsFiniteMeasure μD := by
    dsimp [μD]
    exact isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsSeparable μD := inferInstance
  obtain ⟨e, heSections⟩ :=
    PParabolic.FunctionSpaces.Internal.exists_productLp_equiv_iteratedLp
      (μ := μD) (ν := μR) (E := ℝ) p₂
  let zLp : Lp (Lp ℝ p₂.q μD) p₂.q μR := hJ2R.toLp (fun s => J₂ (v s.val))
  let rLp : Lp ℝ p₂.q μST := by simpa only [μST] using e.symm zLp
  let rProduct : PParabolic.Space n ×
      PParabolic.FunctionSpaces.Evolution.Time A B → ℝ := rLp
  let r : PParabolic.FunctionSpaces.Evolution.Time A B → PParabolic.Space n → ℝ :=
    fun s x => rProduct (x, s)
  have hrJoint : StronglyMeasurable (fun z : PParabolic.Space n ×
      PParabolic.FunctionSpaces.Evolution.Time A B => r z.2 z.1) := by
    change StronglyMeasurable (fun z => rProduct z)
    exact Lp.stronglyMeasurable rLp
  have hrRepresent : ∀ᵐ s ∂μR,
      (fun x => r s x) =ᵐ[μD]
        ((J (v s.val) : PParabolic.FunctionSpaces.ValueLp D) : PParabolic.Space n → ℝ) := by
    filter_upwards [heSections rLp, hJ2R.coeFn_toLp] with s hs hzs
    have hs' : (fun x => rProduct (x, s)) =ᵐ[μD]
        ((zLp s : Lp ℝ p₂.q μD) : PParabolic.Space n → ℝ) := by
      have h := hs.symm
      have heq : e rLp = zLp := by
        dsimp [rLp]
        exact e.apply_symm_apply zLp
      rw [heq] at h
      simpa [rProduct, r] using h
    have hzs' : ((zLp s : Lp ℝ p₂.q μD) : PParabolic.Space n → ℝ) =ᵐ[μD]
        (J₂ (v s.val) : PParabolic.Space n → ℝ) := by
      have hzero : zLp s - J₂ (v s.val) = 0 := sub_eq_zero.mpr hzs
      have hzeroAE : (fun x => (zLp s - J₂ (v s.val)) x) =ᵐ[μD]
          (fun _ => (0 : ℝ)) := by
        rw [hzero]
        change (0 : Lp ℝ p₂.q μD) =ᵐ[μD] (0 : PParabolic.Space n → ℝ)
        exact Lp.coeFn_zero ℝ p₂.q μD
      filter_upwards [hzeroAE, Lp.coeFn_sub (zLp s) (J₂ (v s.val))] with x hx hsub
      rw [hsub] at hx
      exact sub_eq_zero.mp hx
    exact (hs'.trans hzs').trans (hJ₂same (v s.val))
  refine ⟨r, hrJoint, hrRepresent, ?_, ?_⟩
  · intro j t
    let k : PParabolic.FunctionSpaces.Evolution.Time A B → ℝ := fun s =>
      PParabolic.FunctionSpaces.Internal.Evolution.timeKernel (ε j) (t-s.val)
    have hk : AEStronglyMeasurable k μR := by
      exact ((PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeKernel (ε j)).continuous.comp
        (continuous_const.sub continuous_subtype_val)).aestronglyMeasurable
    have hkcont := (PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeKernel
      (ε j)).continuous
    obtain ⟨C, hC⟩ := hkcont.bounded_above_of_compact_support
      (PParabolic.FunctionSpaces.Internal.Evolution.hasCompactSupport_timeKernel (ε j))
    have hkb : ∀ᵐ s ∂μR, ‖k s‖ ≤ C := by
      filter_upwards with s
      exact hC (t-s.val)
    have : IsFiniteMeasure μST := by dsimp [μST]; infer_instance
    have hr2 : MemLp rProduct p₂.q μST := by simpa only [rProduct] using Lp.memLp rLp
    have hrInt : Integrable rProduct μST := by
      exact memLp_one_iff_integrable.mp
        (hr2.mono_exponent (by norm_num [p₂, PParabolic.Exponent.q]))
    have hprod : Integrable (fun z : PParabolic.Space n ×
        PParabolic.FunctionSpaces.Evolution.Time A B => k z.2 * rProduct z) μST := by
      exact hrInt.bdd_mul hk.comp_snd (Eventually.of_forall fun z => hC (t-z.2.val))
    have hsections := hprod.prod_right_ae
    simpa [k, r, μST, μD, μR] using hsections
  · intro j t
    let k : PParabolic.FunctionSpaces.Evolution.Time A B → ℝ := fun s =>
      PParabolic.FunctionSpaces.Internal.Evolution.timeKernel (ε j) (t-s.val)
    have hk : AEStronglyMeasurable k μR := by
      exact ((PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeKernel (ε j)).continuous.comp
        (continuous_const.sub continuous_subtype_val)).aestronglyMeasurable
    have hkcont := (PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeKernel
      (ε j)).continuous
    obtain ⟨C, hC⟩ := hkcont.bounded_above_of_compact_support
      (PParabolic.FunctionSpaces.Internal.Evolution.hasCompactSupport_timeKernel (ε j))
    have hkb : ∀ᵐ s ∂μR, ‖k s‖ ≤ C := by
      filter_upwards with s
      exact hC (t-s.val)
    have hclassFull : J (f j t) = ∫ s, PParabolic.FunctionSpaces.Internal.Evolution.timeKernel
        (ε j) (t-s) • J (v s) ∂volume := by
      rw [hconv]
      have hkv : Integrable (fun s => PParabolic.FunctionSpaces.Internal.Evolution.timeKernel
          (ε j) (t-s) • v s) volume := by
        obtain ⟨C', hC'⟩ := hkcont.bounded_above_of_compact_support
          (PParabolic.FunctionSpaces.Internal.Evolution.hasCompactSupport_timeKernel (ε j))
        have hk' : AEStronglyMeasurable
            (fun s : ℝ => PParabolic.FunctionSpaces.Internal.Evolution.timeKernel
              (ε j) (t-s)) volume := by
          exact (hkcont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
        have hkb' : ∀ᵐ s ∂volume, ‖PParabolic.FunctionSpaces.Internal.Evolution.timeKernel
            (ε j) (t-s)‖ ≤ C' := Eventually.of_forall fun s => hC' (t-s)
        exact hVint.bdd_smul C' hk' hkb'
      calc
        J (∫ s, PParabolic.FunctionSpaces.Internal.Evolution.timeKernel
            (ε j) (t-s) • v s ∂volume) =
            ∫ s, J (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel
              (ε j) (t-s) • v s) ∂volume := (J.integral_comp_comm hkv).symm
        _ = ∫ s, PParabolic.FunctionSpaces.Internal.Evolution.timeKernel
            (ε j) (t-s) • J (v s) ∂volume := by
          apply integral_congr_ae
          exact Eventually.of_forall fun s => by simp [map_smul]
    let z0 : ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb := fun s =>
      if hs : s ∈ Ioo A B then v s else 0
    have hz0 : z0 =ᵐ[volume] v := by
      filter_upwards [hzero] with s hs
      by_cases hsAB : s ∈ Ioo A B
      · change (if h : s ∈ Ioo A B then v s else 0) = v s
        rw [dif_pos hsAB]
      · have hsac : s ∉ Icc a c := fun h => hsAB (hIcc h)
        change (if h : s ∈ Ioo A B then v s else 0) = v s
        rw [dif_neg hsAB, hs hsac]
    have hclassLift : J (f j t) = ∫ s, PParabolic.FunctionSpaces.Internal.Evolution.timeKernel
        (ε j) (t-s) • J (z0 s) ∂volume := by
      rw [hclassFull]
      apply integral_congr_ae
      filter_upwards [hz0] with s hs
      rw [hs]
    have hclass : J (f j t) = ∫ s : PParabolic.FunctionSpaces.Evolution.Time A B,
        k s • J (v s.val) ∂μR := by
      calc
        J (f j t) = ∫ s, PParabolic.FunctionSpaces.Internal.Evolution.timeKernel
            (ε j) (t-s) • J (z0 s) ∂volume := hclassLift
        _ = ∫ s in Ioo A B, PParabolic.FunctionSpaces.Internal.Evolution.timeKernel
            (ε j) (t-s) • J (z0 s) ∂volume := by
          rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo A B)]
          · intro s hs
            by_cases hk : PParabolic.FunctionSpaces.Internal.Evolution.timeKernel (ε j) (t-s) = 0
            · simp [hk]
            · simp only [z0, dif_neg hs, map_zero, smul_zero]
        _ = ∫ s : PParabolic.FunctionSpaces.Evolution.Time A B,
            k s • J (v s.val) ∂μR := by
          rw [← integral_subtype_comap measurableSet_Ioo]
          apply integral_congr_ae
          exact Eventually.of_forall fun s => by
            change PParabolic.FunctionSpaces.Internal.Evolution.timeKernel (ε j) (t-s.val) •
              J (if h : s.val ∈ Ioo A B then v s.val else 0) = _
            rw [dif_pos s.property]
    have : IsFiniteMeasure μST := by dsimp [μST]; infer_instance
    have hr2 : MemLp rProduct p₂.q μST := by simpa only [rProduct] using Lp.memLp rLp
    have hrInt : Integrable rProduct μST := by
      exact memLp_one_iff_integrable.mp
        (hr2.mono_exponent (by norm_num [p₂, PParabolic.Exponent.q]))
    have hprod : Integrable (fun z : PParabolic.Space n ×
        PParabolic.FunctionSpaces.Evolution.Time A B => k z.2 * rProduct z) μST := by
      exact hrInt.bdd_mul hk.comp_snd (Eventually.of_forall fun z => hC (t-z.2.val))
    have hfubini := positive_time_scalar_fubini
      (μ := μD) (ν := μR) (r := r) (v := fun s => J (v s.val))
      (k := k) (g := J (f j t)) hJintR hk ⟨C, hkb⟩ hrRepresent hclass hprod
    filter_upwards [hfubini.2] with x hx
    simpa [J, k, A, B, μR] using hx

/--
Package the one-bottom positive convolution, its derivative and both whole-ray
graph limits with the scalar representative and fixed-time Fubini identity for
that same width sequence and those same convolution paths. -/
theorem exists_nonneg_timeSmoothing_with_scalar_representative
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (a c : ℝ) (v : ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (d : ℝ → StrongDual ℝ (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb))
    (hv : MemLp v p.q volume) (hd : MemLp d p.dual.q volume)
    (hnonneg : ∀ᵐ t ∂volume, 0 ≤
      PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
        (PParabolic.old_energy_exponent_bridge hn hp2) (v t))
    (hzero : ∀ᵐ t ∂volume, t ∉ Icc a c → v t = 0 ∧ d t = 0)
    (hweak : ∀ (x : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
      (φ : ℝ → ℝ) (_hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (_hc : HasCompactSupport φ),
      (∫ t, (PParabolic.FunctionSpaces.DirichletSpace.valueToDual
        ((PParabolic.isEnergyExponent_iff n p).2
          (PParabolic.old_energy_exponent_bridge hn hp2)) (v t)) x * deriv φ t
        ∂volume) = -(∫ t, (d t) x * φ t ∂volume)) :
    ∃ ε : ℕ → {r : ℝ // 0 < r},
      Tendsto (fun j => (ε j).val) atTop (𝓝 0) ∧
      ∃ f : ℕ → ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
        (∀ j t, f j t = ∫ s,
          PParabolic.FunctionSpaces.Internal.Evolution.timeKernel (ε j) (t-s) • v s
            ∂volume) ∧
        (∀ j, ContDiff ℝ (⊤ : ℕ∞) (f j) ∧ HasCompactSupport (f j)) ∧
        (∀ j t, PParabolic.FunctionSpaces.DirichletSpace.valueToDual
          ((PParabolic.isEnergyExponent_iff n p).2
            (PParabolic.old_energy_exponent_bridge hn hp2)) (deriv (f j) t) =
          ∫ s, PParabolic.FunctionSpaces.Internal.Evolution.timeKernel (ε j) (t-s) • d s
            ∂volume) ∧
        (∀ j t, 0 ≤ PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
          (PParabolic.old_energy_exponent_bridge hn hp2) (f j t)) ∧
        Tendsto (fun j => eLpNorm (fun t => f j t - v t) p.q
          (volume.restrict (Ioi a))) atTop (𝓝 0) ∧
        Tendsto (fun j => eLpNorm (fun t =>
          PParabolic.FunctionSpaces.DirichletSpace.valueToDual
            ((PParabolic.isEnergyExponent_iff n p).2
              (PParabolic.old_energy_exponent_bridge hn hp2)) (deriv (f j) t) - d t)
          p.dual.q (volume.restrict (Ioi a))) atTop (𝓝 0) ∧
        ∃ r : PParabolic.FunctionSpaces.Evolution.Time (min a c - 1) (max a c + 1) →
            PParabolic.Space n → ℝ,
          StronglyMeasurable (fun z : PParabolic.Space n ×
            PParabolic.FunctionSpaces.Evolution.Time (min a c - 1) (max a c + 1) =>
              r z.2 z.1) ∧
          (∀ᵐ s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (min a c - 1) (max a c + 1),
            (fun x => r s x) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
              ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap
                (PParabolic.old_energy_exponent_bridge hn hp2) (v s.val) :
                  PParabolic.FunctionSpaces.ValueLp D) : PParabolic.Space n → ℝ)) ∧
          (∀ j t, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
            Integrable (fun s : PParabolic.FunctionSpaces.Evolution.Time
              (min a c - 1) (max a c + 1) =>
              PParabolic.FunctionSpaces.Internal.Evolution.timeKernel (ε j) (t-s.val) * r s x)
              (PParabolic.FunctionSpaces.Evolution.timeMeasure (min a c - 1) (max a c + 1))) ∧
          (∀ j t, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
            ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap
              (PParabolic.old_energy_exponent_bridge hn hp2) (f j t) :
                PParabolic.FunctionSpaces.ValueLp D) : PParabolic.Space n → ℝ) x =
              ∫ s : PParabolic.FunctionSpaces.Evolution.Time
                  (min a c - 1) (max a c + 1),
                PParabolic.FunctionSpaces.Internal.Evolution.timeKernel
                  (ε j) (t-s.val) * r s x
                ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (min a c - 1) (max a c + 1)) := by
  obtain ⟨ε, hε, f, hconv, hsmooth, hderiv, hpos, hvalue, hdual⟩ :=
    exists_nonneg_timeSmoothing_with_dual_derivative hn p hp2 ho hb a c v d hv hd
      hnonneg hzero hweak
  have hzeroV : ∀ᵐ s ∂volume, s ∉ Icc a c → v s = 0 := by
    filter_upwards [hzero] with s hs hsac
    exact (hs hsac).1
  obtain ⟨r, hrJoint, hrRepresent, hsections, hscalar⟩ :=
    exists_timeSmoothing_scalar_representative hn p hp2 ho hb a c v hv
      hzeroV ε f hconv
  exact ⟨ε, hε, f, hconv, hsmooth, hderiv, hpos, hvalue, hdual,
    r, hrJoint, hrRepresent, hsections, hscalar⟩

end PParabolic.FunctionSpaces.DirichletSpace

end
