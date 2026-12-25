/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
public import PParabolic.FunctionSpaces.GelfandTriple.DirichletTimeReflection
import PParabolic.Analysis.BanachLpMollification
public import PParabolic.FunctionSpaces.GelfandTriple.GelfandTimeSmoothing
import PParabolic.FunctionSpaces.GelfandTriple.GelfandDerivativeSmoothing
import PParabolic.FunctionSpaces.Sobolev.Replacement.FullDifference
import PParabolic.FunctionSpaces.TimeDependent.JointRepresentatives
import PParabolic.FunctionSpaces.TimeDependent.TimeIntegral

/-! Nonnegative time smoothing on finite intervals for Dirichlet paths. -/

public section
noncomputable section

open MeasureTheory Set Filter Function
open scoped ENNReal Topology ContDiff Convolution RealInnerProductSpace

namespace PParabolic.FunctionSpaces.DirichletSpace

private def positiveTimeSmoothingZeroLift {a c : ℝ} {X : Type*}
    [NormedAddCommGroup X]
    (f : PParabolic.FunctionSpaces.Evolution.Time a c → X) (t : ℝ) : X :=
  if ht : t ∈ Ioo a c then f ⟨t, ht⟩ else 0

private theorem positive_time_smoothing_zeroLift_coe
    {a c : ℝ} {X : Type*} [NormedAddCommGroup X]
    (f : PParabolic.FunctionSpaces.Evolution.Time a c → X)
    (t : PParabolic.FunctionSpaces.Evolution.Time a c) :
    positiveTimeSmoothingZeroLift f t.val = f t := by
  simp only [positiveTimeSmoothingZeroLift, dif_pos t.property]

private theorem positive_time_smoothing_zeroLift_zero
    {a c : ℝ} {X : Type*} [NormedAddCommGroup X]
    (f : PParabolic.FunctionSpaces.Evolution.Time a c → X) {t : ℝ}
    (ht : t ∉ Ioo a c) :
    positiveTimeSmoothingZeroLift f t = 0 := by
  simp [positiveTimeSmoothingZeroLift, ht]

private theorem positive_time_smoothing_memLp_zeroLift
    {a c : ℝ} {X : Type*} [NormedAddCommGroup X] {q : ℝ≥0∞}
    (f : PParabolic.FunctionSpaces.Evolution.Time a c → X)
    (hf : MemLp f q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c)) :
    MemLp (positiveTimeSmoothingZeroLift f) q volume := by
  have hi : MemLp (positiveTimeSmoothingZeroLift f) q
      (volume.restrict (Ioo a c)) := by
    rw [← map_comap_subtype_coe measurableSet_Ioo,
      (MeasurableEmbedding.subtype_coe measurableSet_Ioo).memLp_map_measure_iff]
    simpa only [Function.comp_def,
      positive_time_smoothing_zeroLift_coe,
      PParabolic.FunctionSpaces.Evolution.timeMeasure] using hf
  have he : (Ioo a c).indicator
      (positiveTimeSmoothingZeroLift f) =
      positiveTimeSmoothingZeroLift f := by
    funext t
    by_cases ht : t ∈ Ioo a c
    · simp [ht]
    · simp [ht, positive_time_smoothing_zeroLift_zero f ht]
  rw [← he]
  exact (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr hi

private theorem positive_time_smoothing_eLpNorm_restrict
    {a c : ℝ} {X : Type*} [NormedAddCommGroup X]
    (f : ℝ → X) (q : ℝ≥0∞) :
    eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time a c => f t.val) q
        (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) ≤ eLpNorm f q volume := by
  have he : eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time a c => f t.val) q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) =
      eLpNorm f q (volume.restrict (Ioo a c)) := by
    rw [← map_comap_subtype_coe measurableSet_Ioo,
      (MeasurableEmbedding.subtype_coe measurableSet_Ioo).eLpNorm_map_measure]
    rfl
  rw [he]
  exact eLpNorm_mono_measure f Measure.restrict_le_self

private theorem positive_time_smoothing_smoothing_zeroLift_eq
    {a c : ℝ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (ε : {r : ℝ // 0 < r})
    (f : PParabolic.FunctionSpaces.Evolution.Time a c → X) (t : ℝ) :
    PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε
        (positiveTimeSmoothingZeroLift f) t =
      ∫ s : PParabolic.FunctionSpaces.Evolution.Time a c,
        PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε (t - s.val) • f s
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c := by
  rw [PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing, convolution_eq_swap]
  change (∫ s, PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε (t - s) •
      positiveTimeSmoothingZeroLift f s) = _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Ioo a c)
    (fun s hs => by
      rw [positive_time_smoothing_zeroLift_zero f hs, smul_zero]),
    ← integral_subtype_comap measurableSet_Ioo]
  apply integral_congr_ae
  exact Eventually.of_forall fun s => by
    simp only [positive_time_smoothing_zeroLift_coe]

private theorem positive_time_smoothing_deriv_zeroLift_eq
    {a c : ℝ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (ε : {r : ℝ // 0 < r})
    {f : PParabolic.FunctionSpaces.Evolution.Time a c → X}
    (hf : Integrable f (PParabolic.FunctionSpaces.Evolution.timeMeasure a c))
    (t : ℝ) :
    deriv (PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε
      (positiveTimeSmoothingZeroLift f)) t =
      ∫ s : PParabolic.FunctionSpaces.Evolution.Time a c,
        deriv (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε) (t - s.val) • f s
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c := by
  have he : PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε
      (positiveTimeSmoothingZeroLift f) =
      fun r => ∫ s : PParabolic.FunctionSpaces.Evolution.Time a c,
        PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε (r - s.val) • f s
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c := by
    funext r
    exact positive_time_smoothing_smoothing_zeroLift_eq ε f r
  rw [he]
  exact (PParabolic.FunctionSpaces.Internal.Evolution.hasDerivAt_kernel_average hf
    (PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeKernel ε)
    (PParabolic.FunctionSpaces.Internal.Evolution.hasCompactSupport_timeKernel ε) t).deriv

private instance instOrderedModuleValueLpTimeSmoothing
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

private theorem positive_time_smoothing_profile_nonneg
    {b T : ℝ} {X : Type*} [NormedAddCommGroup X] [PartialOrder X]
    [IsOrderedAddMonoid X]
    (f : PParabolic.FunctionSpaces.Evolution.Time b T → X)
    (hf : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, 0 ≤ f t) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b),
      0 ≤ PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile f t := by
  have hrestrict : ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time b T
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, 0 ≤ f t := hf
  have hrestrict' : ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time b T
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      0 ≤ positiveTimeSmoothingZeroLift f t.val := by
    filter_upwards [hrestrict] with t ht
    simpa only [positive_time_smoothing_zeroLift_coe] using ht
  have hinside : ∀ᵐ x ∂volume.restrict (Ioo b T),
      0 ≤ positiveTimeSmoothingZeroLift f x := by
    rw [ae_restrict_iff_subtype measurableSet_Ioo]
    exact hrestrict'
  have hzeroLiftPos' := (ae_restrict_iff' measurableSet_Ioo).mp hinside
  have hzeroLiftPos : ∀ᵐ x ∂volume,
      0 ≤ positiveTimeSmoothingZeroLift f x := by
    filter_upwards [hzeroLiftPos'] with x hx
    by_cases hxI : x ∈ Ioo b T
    · exact hx hxI
    · simp [positiveTimeSmoothingZeroLift, hxI]
  have hl := (volume.measurePreserving_sub_left (2*b)).quasiMeasurePreserving.ae hzeroLiftPos
  have hr := (volume.measurePreserving_sub_left (2*T)).quasiMeasurePreserving.ae hzeroLiftPos
  have hl' := PParabolic.FunctionSpaces.Evolution.ae_timeMeasure_of_ae_volume
    (a := 2*b-T) (c := 2*T-b) hl
  have hm' := PParabolic.FunctionSpaces.Evolution.ae_timeMeasure_of_ae_volume
    (a := 2*b-T) (c := 2*T-b) hzeroLiftPos
  have hr' := PParabolic.FunctionSpaces.Evolution.ae_timeMeasure_of_ae_volume
    (a := 2*b-T) (c := 2*T-b) hr
  filter_upwards [hl', hm', hr'] with t hleft hmid hright
  change 0 ≤
    (positiveTimeSmoothingZeroLift f (2*b-t.val) +
      positiveTimeSmoothingZeroLift f t.val +
      positiveTimeSmoothingZeroLift f (2*T-t.val))
  exact add_nonneg (add_nonneg hleft hmid) hright

private theorem positive_time_smoothing_tendsto
    {b T : ℝ} (p : PParabolic.Exponent) {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {f : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b) → X}
    (hf : MemLp f p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b)))
    (hbt : b < T) :
    Tendsto (fun j => eLpNorm
      (fun t => PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing
        (PParabolic.FunctionSpaces.Internal.Evolution.gelfandSmoothingWidth hbt j)
        (positiveTimeSmoothingZeroLift f) t -
        positiveTimeSmoothingZeroLift f t)
      p.q volume) atTop (𝓝 0) := by
  let z₀ := positiveTimeSmoothingZeroLift f
  apply PParabolic.Analysis.Internal.tendsto_eLpNorm_convolution_sub p
    (positive_time_smoothing_memLp_zeroLift f hf)
    (fun j => (PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeKernel _).continuous)
    (fun j => PParabolic.FunctionSpaces.Internal.Evolution.hasCompactSupport_timeKernel _)
    (fun j => PParabolic.FunctionSpaces.Internal.Evolution.timeKernel_nonneg _)
    (fun j => PParabolic.FunctionSpaces.Internal.Evolution.integral_timeKernel _)
    (PParabolic.FunctionSpaces.Internal.Evolution.tendsto_gelfandSmoothingWidth hbt)
  intro j s hs
  have hs' : s ∈ support (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel
      (PParabolic.FunctionSpaces.Internal.Evolution.gelfandSmoothingWidth hbt j)) := hs
  rw [PParabolic.FunctionSpaces.Internal.Evolution.support_timeKernel] at hs'
  exact abs_le.mpr ⟨hs'.1.le, hs'.2.le⟩

private theorem positive_time_smoothing_scalar_fubini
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

/-- Construct the positive time convolutions of the reflected weak path,
identify their exact dual derivatives, expose compact time support, and prove
both graph-norm limits. Also produce a jointly measurable scalar representative
whose time sections satisfy the scalar convolution identity by Fubini. -/
theorem exists_nonneg_timeSmoothing_on_interval
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {b T : ℝ} (hbt : b < T)
    (u : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (L : StrongDual ℝ (Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
    (hW : ∀ (x : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
        (φ : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ), HasCompactSupport φ →
        tsupport φ ⊆ Ioo b T →
        L (PParabolic.FunctionSpaces.DirichletSpace.continuousTimeTensorToLp φ hφ.continuous x).val =
          -(∫ t, PParabolic.FunctionSpaces.DirichletSpace.valueToDual
            (PParabolic.old_energy_exponent_bridge hn hp2) (u t) x * deriv φ t.val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hnonneg : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      0 ≤ PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
        (PParabolic.old_energy_exponent_bridge hn hp2) (u t)) :
    ∃ d : Lp (StrongDual ℝ
        (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)) p.dual.q
        (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
      (let _ : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
       ((NormedSpace.inclusionInDoubleDual ℝ
          (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)).flip.lpPairing
            (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) p.dual.q p.q d = L) ∧
        ‖d‖ = ‖L‖) ∧
      ∃ f : ℕ → ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
        (∀ j t, f j t = ∫ s : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b),
          PParabolic.FunctionSpaces.Internal.Evolution.timeKernel
            (PParabolic.FunctionSpaces.Internal.Evolution.gelfandSmoothingWidth hbt j)
              (t-s.val) • PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile u s
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b)) ∧
        (∀ j, HasCompactSupport (f j)) ∧
        (∀ j (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T),
          PParabolic.FunctionSpaces.DirichletSpace.valueToDual
            ((PParabolic.isEnergyExponent_iff n p).2
              (PParabolic.old_energy_exponent_bridge hn hp2)) (deriv (f j) t.val) =
            ∫ s : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b),
              PParabolic.FunctionSpaces.Internal.Evolution.timeKernel
                (PParabolic.FunctionSpaces.Internal.Evolution.gelfandSmoothingWidth hbt j)
                  (t.val-s.val) • PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.derivative d s
              ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b)) ∧
        (∀ j, ContDiff ℝ (⊤ : ℕ∞) (f j)) ∧
        (∀ j t, 0 ≤ PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
          (PParabolic.old_energy_exponent_bridge hn hp2) (f j t)) ∧
        (∀ j t,
          PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
            (PParabolic.old_energy_exponent_bridge hn hp2) (f j t) =
          ∫ s : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b),
            PParabolic.FunctionSpaces.Internal.Evolution.timeKernel
              (PParabolic.FunctionSpaces.Internal.Evolution.gelfandSmoothingWidth hbt j)
                (t-s.val) • PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
                  (PParabolic.old_energy_exponent_bridge hn hp2)
                  (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile u s)
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b)) ∧
        ∃ r : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b) →
            PParabolic.Space n → ℝ,
          StronglyMeasurable
            (fun z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b) =>
              r z.2 z.1) ∧
          (∀ᵐ s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b),
            (fun x => r s x) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
              ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
                (PParabolic.old_energy_exponent_bridge hn hp2)
                (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile u s) :
                  PParabolic.FunctionSpaces.ValueLp D) : PParabolic.Space n → ℝ)) ∧
          (∀ j t, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
            Integrable (fun s : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b) =>
              PParabolic.FunctionSpaces.Internal.Evolution.timeKernel
                (PParabolic.FunctionSpaces.Internal.Evolution.gelfandSmoothingWidth hbt j)
                  (t-s.val) * r s x)
              (PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b))) ∧
          (∀ j t,
            ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
              (PParabolic.old_energy_exponent_bridge hn hp2) (f j t) :
                PParabolic.FunctionSpaces.ValueLp D) : PParabolic.Space n → ℝ) =ᵐ[
              PParabolic.FunctionSpaces.spatialMeasure D]
            (fun x => ∫ s : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b),
              PParabolic.FunctionSpaces.Internal.Evolution.timeKernel
                (PParabolic.FunctionSpaces.Internal.Evolution.gelfandSmoothingWidth hbt j)
                  (t-s.val) * r s x
              ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b))) ∧
        Tendsto (fun j => eLpNorm
          (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => f j t.val - u t)
          p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) atTop (𝓝 0) ∧
        Tendsto (fun j => eLpNorm
          (fun t : PParabolic.FunctionSpaces.Evolution.Time b T =>
            PParabolic.FunctionSpaces.DirichletSpace.valueToDual
              ((PParabolic.isEnergyExponent_iff n p).2
                (PParabolic.old_energy_exponent_bridge hn hp2)) (deriv (f j) t.val) - d t)
          p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) atTop (𝓝 0) := by
  let hp := PParabolic.old_energy_exponent_bridge hn hp2
  let X := PParabolic.FunctionSpaces.DirichletSpace hn p ho hb
  let J : X →L[ℝ] PParabolic.FunctionSpaces.ValueLp D :=
    PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap hp
  let μR := PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b)
  let μD := PParabolic.FunctionSpaces.spatialMeasure D
  let μST := μD.prod μR
  let : IsFiniteMeasure μD := by
    dsimp [μD]
    exact isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure μST := by
    dsimp [μST]
    infer_instance
  obtain ⟨d, ⟨hrep, hdNorm⟩, U, hU, hinc, hprofilePath, hzR, hdR, -, -, hweak⟩ :=
    PParabolic.FunctionSpaces.DirichletSpace.exists_time_reflection_with_dual_derivative hn p hp2 ho hb hbt u L hW
  have hziR : Integrable (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile u) μR :=
    hzR.integrable p.q_one_lt.le
  have hdiR : Integrable (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.derivative d) μR :=
    hdR.integrable p.dual.q_one_lt.le
  let S : X →L[ℝ] PParabolic.Sobolev p ho :=
    PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap
  have hzS : MemLp
      (fun s : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b) =>
        S (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile u s))
      p.q μR := S.comp_memLp' hzR
  obtain ⟨rProduct, _, hrSections⟩ :=
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.exists_full_joint_value_gradient
      (hb := hb)
      (z := fun s : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b) =>
        S (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile u s))
      hzS
  let r : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b) →
      PParabolic.Space n → ℝ := fun s x => rProduct (x, s)
  have hrJoint : StronglyMeasurable
      (fun z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b) =>
        r z.2 z.1) := by
    change StronglyMeasurable (fun z => rProduct z)
    exact Lp.stronglyMeasurable rProduct
  have hrRepresent : ∀ᵐ s ∂μR,
      (fun x => r s x) =ᵐ[μD]
        ((J (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile u s) :
          PParabolic.FunctionSpaces.ValueLp D) : PParabolic.Space n → ℝ) := by
    filter_upwards [hrSections] with s hs
    have hs' :
        (fun x => rProduct (x, s)) =ᵐ[μD]
          ((PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile u s).scalarLp :
            PParabolic.Space n → ℝ) := by
      have hsections' := hs.1
      change (fun x => rProduct (x, s)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => (S (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile u s)).val.fst x)
        at hsections'
      rw [PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap_fst] at hsections'
      exact hsections'
    have hval :
        ((J (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile u s) :
          PParabolic.FunctionSpaces.ValueLp D) : PParabolic.Space n → ℝ) =ᵐ[μD]
          ((PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile u s).scalarLp :
            PParabolic.Space n → ℝ) := by
      change ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap
          hp (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile u s) :
          PParabolic.FunctionSpaces.ValueLp D) : PParabolic.Space n → ℝ) =ᵐ[μD] _
      simpa only [PParabolic.FunctionSpaces.DirichletSpace.toValueContinuousLinearMap_apply] using
        PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae hp
          (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile u s)
    exact hs'.trans hval.symm
  have hweakR : ∀ (v : X) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo (2*b-T) (2*T-b) →
      (∫ s : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b),
        inner ℝ (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp
          (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile u s))
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) *
          deriv φ s.val ∂μR) =
      -(∫ s : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b),
        PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.derivative d s v * φ s.val ∂μR) := by
    intro v φ hφ hφc hφs
    let F : StrongDual ℝ (StrongDual ℝ X) :=
      NormedSpace.inclusionInDoubleDual ℝ X v
    have hraw := hweak F φ hφ hφc hφs
    calc
      _ = ∫ s : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b),
          F (PParabolic.FunctionSpaces.DirichletSpace.valueToDual hp
            (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile u s)) *
            deriv φ s.val ∂μR := by
        apply integral_congr_ae
        exact Eventually.of_forall fun s => by
          exact congrArg (fun q : ℝ => q * deriv φ s.val) (by rfl)
      _ = ∫ s : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b),
          F (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.path hbt U d
            (PParabolic.FunctionSpaces.Evolution.Time.toClosed s)) *
            deriv φ s.val ∂μR := by
        apply integral_congr_ae
        filter_upwards [hprofilePath] with s hs
        rw [hs]
      _ = -(∫ s : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b),
          F (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.derivative d s) *
            φ s.val ∂μR) := hraw
      _ = -(∫ s : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b),
          PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.derivative d s v *
            φ s.val ∂μR) := by
        congr 1
  let z₀ := positiveTimeSmoothingZeroLift
    (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile u)
  let d₀ := positiveTimeSmoothingZeroLift
    (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.derivative d)
  let ε := PParabolic.FunctionSpaces.Internal.Evolution.gelfandSmoothingWidth hbt
  let f : ℕ → ℝ → X := fun j =>
    PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing (ε j) z₀
  have hz₀Support : support z₀ ⊆ Icc (2*b-T) (2*T-b) := by
    intro x hx
    change z₀ x ≠ 0 at hx
    by_contra hxIcc
    have hxnot : x ∉ Ioo (2*b-T) (2*T-b) := fun hxIoo =>
      hxIcc (Ioo_subset_Icc_self hxIoo)
    have hzero : z₀ x = 0 := by
      change positiveTimeSmoothingZeroLift
        (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile u) x = 0
      exact positive_time_smoothing_zeroLift_zero _ hxnot
    exact hx hzero
  have hz₀Compact : HasCompactSupport z₀ :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hz₀Support
  have hkernelCompact (j : ℕ) :
      HasCompactSupport (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel (ε j)) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc (by
      rw [PParabolic.FunctionSpaces.Internal.Evolution.support_timeKernel]
      exact Ioo_subset_Icc_self)
  have hcompact (j : ℕ) : HasCompactSupport (f j) := by
    change HasCompactSupport
      (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel (ε j) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] z₀)
    exact (hkernelCompact j).convolution (L := ContinuousLinearMap.lsmul ℝ ℝ) hz₀Compact
  have hz₀ : MemLp z₀ p.q volume :=
    positive_time_smoothing_memLp_zeroLift _ hzR
  have hd₀ : MemLp d₀ p.dual.q volume :=
    positive_time_smoothing_memLp_zeroLift _ hdR
  have hzi₀ : Integrable z₀ volume :=
    memLp_one_iff_integrable.mp <| by
      exact (positive_time_smoothing_memLp_zeroLift _
        (memLp_one_iff_integrable.mpr hziR))
  have hdi₀ : Integrable d₀ volume :=
    memLp_one_iff_integrable.mp <| by
      exact (positive_time_smoothing_memLp_zeroLift _
        (memLp_one_iff_integrable.mpr hdiR))
  have hsmooth (j : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (f j) := by
    exact PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeSmoothing (ε j)
      (hz₀.locallyIntegrable p.q_one_lt.le)
  have hprofilePos := positive_time_smoothing_profile_nonneg
    (f := fun t : PParabolic.FunctionSpaces.Evolution.Time b T => J (u t)) hnonneg
  let q₀ : ℝ → PParabolic.FunctionSpaces.ValueLp D := fun x =>
    if hx : x ∈ Ioo (2*b-T) (2*T-b) then
      J (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile u ⟨x, hx⟩)
    else 0
  have hzeroPos : ∀ᵐ x ∂volume, 0 ≤ J (z₀ x) := by
    have hrestr : ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b)
        ∂μR, 0 ≤ J (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile u t) := by
      filter_upwards [hprofilePos] with t ht
      rw [PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.map_profile J u t]
      exact ht
    have hi : ∀ᵐ x ∂volume.restrict (Ioo (2*b-T) (2*T-b)), 0 ≤ q₀ x := by
      rw [ae_restrict_iff_subtype measurableSet_Ioo]
      filter_upwards [hrestr] with t ht
      simpa only [q₀, dif_pos t.property] using ht
    have hi' := (ae_restrict_iff' measurableSet_Ioo).mp hi
    filter_upwards [hi'] with x hx
    by_cases hxR : x ∈ Ioo (2*b-T) (2*T-b)
    · have hxq : 0 ≤ q₀ x := hx hxR
      simp only [q₀, dif_pos hxR] at hxq
      have hzx : z₀ x = PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile u
          ⟨x, hxR⟩ := by
        change positiveTimeSmoothingZeroLift
          (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile u) x = _
        exact positive_time_smoothing_zeroLift_coe _ ⟨x, hxR⟩
      rw [hzx]
      exact hxq
    · simp [z₀, positiveTimeSmoothingZeroLift, hxR, J]
  have hposConv (j : ℕ) (t : ℝ) :
      0 ≤ PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (f j t) := by
    have hmap := PParabolic.FunctionSpaces.Internal.Evolution.map_timeSmoothing
      (ε j) J hzi₀.locallyIntegrable t
    change 0 ≤ J (PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing (ε j) z₀ t)
    rw [hmap, PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing_eq_integral]
    apply integral_nonneg_of_ae
    have htrans := (volume.measurePreserving_sub_left t).quasiMeasurePreserving.ae hzeroPos
    filter_upwards [htrans] with s hs
    exact smul_nonneg (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel_nonneg (ε j) s) hs
  have hvalueClass (j : ℕ) (t : ℝ) :
      J (f j t) = ∫ s : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b),
        PParabolic.FunctionSpaces.Internal.Evolution.timeKernel (ε j) (t-s.val) •
          J (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile u s) ∂μR := by
    have hmap := PParabolic.FunctionSpaces.Internal.Evolution.map_timeSmoothing
      (ε j) J hzi₀.locallyIntegrable t
    change J (PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing (ε j) z₀ t) = _
    rw [hmap]
    change PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing (ε j)
      (fun x : ℝ => J (z₀ x)) t = _
    have hzeroMap : (fun x : ℝ => J (z₀ x)) =
        positiveTimeSmoothingZeroLift
          (fun s : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b) =>
            J (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile u s)) := by
      funext x
      by_cases hx : x ∈ Ioo (2*b-T) (2*T-b)
      · simp [z₀, positiveTimeSmoothingZeroLift, hx]
      · simp [z₀, positiveTimeSmoothingZeroLift, hx, J]
    rw [hzeroMap]
    calc
      _ = ∫ s : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b),
          PParabolic.FunctionSpaces.Internal.Evolution.timeKernel (ε j) (t-s.val) •
            J (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile u s) ∂μR :=
        positive_time_smoothing_smoothing_zeroLift_eq (ε j)
          (fun s => J (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile u s)) t
      _ = ∫ s : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b),
          PParabolic.FunctionSpaces.Internal.Evolution.timeKernel (ε j) (t-s.val) •
            PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp
              (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile u s) ∂μR := by
        apply integral_congr_ae
        exact Eventually.of_forall fun s => by congr 1
  have hJpathInt : Integrable
      (fun s : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b) =>
        J (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile u s)) μR :=
    J.integrable_comp hziR
  have hscalarFubini (j : ℕ) (t : ℝ) :
      (∀ᵐ x ∂μD, Integrable
        (fun s : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b) =>
          PParabolic.FunctionSpaces.Internal.Evolution.timeKernel (ε j) (t-s.val) * r s x) μR) ∧
      ((J (f j t) : PParabolic.FunctionSpaces.ValueLp D) : PParabolic.Space n → ℝ) =ᵐ[μD]
        (fun x => ∫ s : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b),
          PParabolic.FunctionSpaces.Internal.Evolution.timeKernel (ε j) (t-s.val) * r s x ∂μR) := by
    let k : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b) → ℝ :=
      fun s => PParabolic.FunctionSpaces.Internal.Evolution.timeKernel (ε j) (t-s.val)
    have hk : AEStronglyMeasurable k μR := by
      exact ((PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeKernel (ε j)).continuous.comp
        (continuous_const.sub continuous_subtype_val)).aestronglyMeasurable
    have hkernelCont :=
      (PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeKernel (ε j)).continuous
    obtain ⟨C, hC⟩ := hkernelCont.bounded_above_of_compact_support
      (PParabolic.FunctionSpaces.Internal.Evolution.hasCompactSupport_timeKernel (ε j))
    have hkb : ∀ᵐ s ∂μR, ‖k s‖ ≤ C := by
      filter_upwards with s
      exact hC (t-s.val)
    have hrMem : MemLp (fun z : PParabolic.Space n ×
        PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b) => rProduct z)
        p.q μST := by
      exact Lp.memLp rProduct
    have hrInt : Integrable (fun z : PParabolic.Space n ×
        PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b) => rProduct z) μST :=
      memLp_one_iff_integrable.mp (hrMem.mono_exponent p.q_one_lt.le)
    have hprod : Integrable
        (fun z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b) =>
          k z.2 * r z.2 z.1) μST := by
      change Integrable (fun z : PParabolic.Space n ×
        PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b) =>
          k z.2 * rProduct (z.1, z.2)) μST
      exact hrInt.bdd_mul hk.comp_snd (Eventually.of_forall fun z => hC (t-z.2.val))
    have htime : ∀ᵐ x ∂μD, Integrable
        (fun s : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b) => k s * r s x) μR := by
      have hsections := hprod.prod_right_ae
      simpa [r] using hsections
    have hfubini := positive_time_smoothing_scalar_fubini
      (μ := μD) (ν := μR) (r := r)
      (v := fun s => J (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile u s))
      (k := k) (g := J (f j t)) hJpathInt hk ⟨C, hkb⟩ hrRepresent (hvalueClass j t) hprod
    refine ⟨?_, hfubini.2⟩
    simpa [k] using htime
  have hcomm (j : ℕ) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) :
      PParabolic.FunctionSpaces.DirichletSpace.valueToDual
        ((PParabolic.isEnergyExponent_iff n p).2
          (PParabolic.old_energy_exponent_bridge hn hp2)) (deriv (f j) t.val) =
        ∫ s : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b),
          PParabolic.FunctionSpaces.Internal.Evolution.timeKernel (ε j) (t.val-s.val) •
            PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.derivative d s ∂μR := by
    have hsupport : tsupport (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel (ε j)) ⊆
        Icc (-(ε j).val) (ε j).val := by
      apply closure_minimal
      · rw [PParabolic.FunctionSpaces.Internal.Evolution.support_timeKernel]
        exact Ioo_subset_Icc_self
      · exact isClosed_Icc
    have hwidth := PParabolic.FunctionSpaces.Internal.Evolution.gelfandSmoothingWidth_lt hbt j
    have hleft : (ε j).val < b - (2*b-T) := by
      dsimp only [ε]
      linarith
    have hright : (ε j).val < (2*T-b) - T := by
      dsimp only [ε]
      linarith
    change PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual hp
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp
          (deriv (f j) t.val)) = _
    change PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual hp
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp
          (deriv (PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing (ε j) z₀) t.val)) = _
    have hderiv : deriv (PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing
        (ε j) z₀) t.val =
        ∫ s : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b),
          deriv (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel (ε j))
            (t.val-s.val) • PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile u s
            ∂μR := by
      simpa only [z₀] using
        positive_time_smoothing_deriv_zeroLift_eq (ε j) hziR t.val
    rw [hderiv]
    exact PParabolic.FunctionSpaces.Internal.Evolution.gelfand_kernel_average_derivative
      hp hziR hdiR hweakR (PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeKernel _)
      (PParabolic.FunctionSpaces.Internal.Evolution.hasCompactSupport_timeKernel _)
      hsupport hleft hright t
  have hcommOpen (j : ℕ) (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
      PParabolic.FunctionSpaces.DirichletSpace.valueToDual
        ((PParabolic.isEnergyExponent_iff n p).2
          (PParabolic.old_energy_exponent_bridge hn hp2)) (deriv (f j) t.val) =
        PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing (ε j) d₀ t.val := by
    calc
      _ = ∫ s : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b),
          PParabolic.FunctionSpaces.Internal.Evolution.timeKernel (ε j) (t.val-s.val) •
            PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.derivative d s
            ∂μR := hcomm j (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
      _ = _ := (positive_time_smoothing_smoothing_zeroLift_eq
        (ε j) (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.derivative d)
        t.val).symm
  have hvalueGlobal := positive_time_smoothing_tendsto p hzR hbt
  have hdualGlobal := positive_time_smoothing_tendsto p.dual hdR hbt
  have hmidu (t : PParabolic.FunctionSpaces.Evolution.Time b T) : z₀ t.val = u t := by
    have ht : t.val ∈ Ioo (2*b-T) (2*T-b) := by
      constructor <;> linarith only [hbt, t.property.1, t.property.2]
    change positiveTimeSmoothingZeroLift
      (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile u) t.val = u t
    rw [positive_time_smoothing_zeroLift_coe _ ⟨t.val, ht⟩]
    exact PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile_middle hbt u t
  have hmidd (t : PParabolic.FunctionSpaces.Evolution.Time b T) : d₀ t.val = d t := by
    have ht : t.val ∈ Ioo (2*b-T) (2*T-b) := by
      constructor <;> linarith only [hbt, t.property.1, t.property.2]
    change positiveTimeSmoothingZeroLift
      (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.derivative d) t.val = d t
    rw [positive_time_smoothing_zeroLift_coe _ ⟨t.val, ht⟩]
    exact PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.derivative_middle hbt d t
  have hvalueLim : Tendsto (fun j => eLpNorm
      (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => f j t.val - u t)
      p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hvalueGlobal
      (fun _ => bot_le)
    intro j
    calc
      _ = eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T =>
          PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing (ε j) z₀ t.val - z₀ t.val)
          p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
        apply eLpNorm_congr_ae
        exact Eventually.of_forall fun t => by simp [f, hmidu]
      _ ≤ eLpNorm (fun t : ℝ =>
          PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing (ε j) z₀ t - z₀ t)
          p.q volume :=
        positive_time_smoothing_eLpNorm_restrict
          (a := b) (c := T)
          (f := fun t : ℝ =>
            PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing (ε j) z₀ t - z₀ t)
          p.q
  have hdualLim : Tendsto (fun j => eLpNorm
      (fun t : PParabolic.FunctionSpaces.Evolution.Time b T =>
        PParabolic.FunctionSpaces.DirichletSpace.valueToDual
          ((PParabolic.isEnergyExponent_iff n p).2
            (PParabolic.old_energy_exponent_bridge hn hp2)) (deriv (f j) t.val) - d t)
      p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdualGlobal
      (fun _ => bot_le)
    intro j
    calc
      _ = eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T =>
          PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing (ε j) d₀ t.val - d₀ t.val)
          p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
        apply eLpNorm_congr_ae
        filter_upwards with t
        rw [hcommOpen j t, hmidd]
      _ ≤ eLpNorm (fun t : ℝ =>
          PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing (ε j) d₀ t - d₀ t)
          p.dual.q volume :=
        positive_time_smoothing_eLpNorm_restrict
          (a := b) (c := T)
          (f := fun t : ℝ =>
            PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing (ε j) d₀ t - d₀ t)
          p.dual.q
  refine ⟨d, ⟨hrep, hdNorm⟩, f, ?_⟩
  refine ⟨?_, ?_, hcomm, hsmooth, hposConv, hvalueClass, ?_⟩
  · intro j t
    exact positive_time_smoothing_smoothing_zeroLift_eq (ε j)
      (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile u) t
  · exact hcompact
  · refine ⟨r, hrJoint, hrRepresent, ?_, ?_, hvalueLim, hdualLim⟩
    · intro j t
      exact (hscalarFubini j t).1
    · intro j t
      exact (hscalarFubini j t).2

end PParabolic.FunctionSpaces.DirichletSpace

end
