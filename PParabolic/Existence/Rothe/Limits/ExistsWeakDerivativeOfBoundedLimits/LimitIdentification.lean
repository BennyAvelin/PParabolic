/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.ConjugateExponent
public import PParabolic.FunctionSpaces.GelfandTriple.GelfandCore
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletBanach
public import PParabolic.FunctionSpaces.TimeDependent.EvolutionSpaces
import PParabolic.FunctionSpaces.TimeDependent.DistributionalWeakLimit
import PParabolic.Analysis.UniformBoundInterpolation
import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.FundamentalTheorem

/-! Proofs identifying synchronized weak limits in the bounded-limit existence theorem. -/

public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

open PParabolic PParabolic.FunctionSpaces PParabolic.FunctionSpaces.Evolution
open PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace

namespace PParabolic.Internal.TierA.ExistsWeakDerivativeOfBoundedLimits

private theorem ae_norm_le_of_eLpNorm_top_le
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {f : α → E} {C : ℝ}
    (hC : 0 ≤ C) (hf : eLpNorm f ∞ μ ≤ ENNReal.ofReal C) :
    ∀ᵐ x ∂μ, ‖f x‖ ≤ C := by
  have hEss : eLpNormEssSup f μ ≤ ENNReal.ofReal C :=
    eLpNormEssSup_le_eLpNorm_top.trans hf
  filter_upwards [enorm_ae_le_eLpNormEssSup f μ] with x hx
  have hx' : ENNReal.ofReal ‖f x‖ ≤ ENNReal.ofReal C := by
    simpa only [ofReal_norm] using hx.trans hEss
  exact (ENNReal.ofReal_le_ofReal_iff hC).mp hx'

/-- Inherit the H bound, upgrade strong step convergence to the
conjugate exponent, and combine it with the supplied affine-step gap along the full incoming
sequence. -/
theorem exists_value_limit_bound_and_affine_dual_convergence
    {n : ℕ} {D : Set (Space n)} (hn : 2 ≤ n)
    (p : Exponent) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {b T : ℝ} (_hbt : b < T)
    (Vbar : ℕ → Lp (DirichletSpace hn p ho hb) p.q (timeMeasure b T))
    (Uhat : ℕ → HPath D b T)
    (z : Lp (DirichletSpace hn p ho hb) p.q (timeMeasure b T))
    (hbound : ∃ B : ℝ, ∀ j,
      eLpNorm (fun t => toValueContinuousLinearMap (hn := hn) (ho := ho) (hb := hb) hp
        (Vbar j t)) ∞ (timeMeasure b T) ≤ ENNReal.ofReal B ∧
      eLpNorm (Uhat j).interior ∞ (timeMeasure b T) ≤ ENNReal.ofReal B)
    (hgap : Tendsto (fun j => eLpNorm (fun t =>
      hToDual (hn := hn) (ho := ho) (hb := hb) hp
        ((Uhat j).interior t - toValueContinuousLinearMap (hn := hn) (ho := ho) (hb := hb) hp
          (Vbar j t))) p.dual.q (timeMeasure b T)) atTop (𝓝 0))
    (hstrong : Tendsto (fun j => eLpNorm (fun t =>
      toValueContinuousLinearMap (hn := hn) (ho := ho) (hb := hb) hp (Vbar j t) -
        toValueContinuousLinearMap (hn := hn) (ho := ho) (hb := hb) hp (z t))
      p.q (timeMeasure b T)) atTop (𝓝 0)) :
    let μ := timeMeasure b T
    let i := toValueContinuousLinearMap (hn := hn) (ho := ho) (hb := hb) hp
    let A := hToDual (hn := hn) (ho := ho) (hb := hb) hp
    let zH := fun t => i (z t)
    let affineH := fun j => (Uhat j).interior
    let dual := fun f t => A (f t)
    ∃ B : ℝ,
      eLpNorm zH ∞ μ ≤ ENNReal.ofReal B ∧
      MemLp zH ∞ μ ∧
      (∀ j, MemLp (affineH j) ∞ μ) ∧
      ∃ hzDual : MemLp (dual zH) p.dual.q μ,
        ∃ hAffineDual : ∀ j, MemLp (dual (affineH j)) p.dual.q μ,
          Tendsto (fun j => (hAffineDual j).toLp (dual (affineH j))) atTop
            (𝓝 (hzDual.toLp (dual zH))) := by
  classical
  let μ := timeMeasure b T
  let i := toValueContinuousLinearMap (hn := hn) (ho := ho) (hb := hb) hp
  let A := hToDual (hn := hn) (ho := ho) (hb := hb) hp
  let stepH := fun j t => i (Vbar j t)
  let zH := fun t => i (z t)
  let affineH := fun j => (Uhat j).interior
  let dual := fun (f : Time b T → ValueLp D) t => A (f t)
  obtain ⟨B, hB⟩ := hbound
  let K := max B 0
  have hK : 0 ≤ K := le_max_right _ _
  have hBcast : ENNReal.ofReal B ≤ ENNReal.ofReal K :=
    (ENNReal.ofReal_le_ofReal_iff hK).2 (le_max_left _ _)
  have hStepMem (j : ℕ) : MemLp (stepH j) p.q μ :=
    i.comp_memLp' (Lp.memLp (Vbar j))
  have hZMem : MemLp zH p.q μ := i.comp_memLp' (Lp.memLp z)
  have hMeasure : TendstoInMeasure μ stepH atTop zH :=
    tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top p.q_ne_zero p.q_lt_top.ne
      hstrong
  have hLimitBound : eLpNorm zH ∞ μ ≤ ENNReal.ofReal B := by
    exact eLpNorm_le_of_tendstoInMeasure (u := atTop)
      (Eventually.of_forall fun j => (hB j).1) hMeasure
      (fun j => (hStepMem j).aestronglyMeasurable)
  have hZTop : MemLp zH ∞ μ :=
    (memLp_iff_eLpNorm_of_ne_zero ENNReal.top_ne_zero).2 (hLimitBound.trans_lt ENNReal.ofReal_lt_top)
  have hStepTop (j : ℕ) : MemLp (stepH j) ∞ μ :=
    (memLp_iff_eLpNorm_of_ne_zero ENNReal.top_ne_zero).2 (((hB j).1).trans_lt ENNReal.ofReal_lt_top)
  have hAffineAE (j : ℕ) : AEStronglyMeasurable (affineH j) μ :=
    (Uhat j).continuous_interior.aestronglyMeasurable
  have hAffineTop (j : ℕ) : MemLp (affineH j) ∞ μ :=
    (memLp_iff_eLpNorm_of_ne_zero ENNReal.top_ne_zero).2 (((hB j).2).trans_lt ENNReal.ofReal_lt_top)
  have hStepBound (j : ℕ) : ∀ᵐ t ∂μ, ‖stepH j t‖ ≤ K :=
    ae_norm_le_of_eLpNorm_top_le hK ((hB j).1.trans hBcast)
  have hZBound : ∀ᵐ t ∂μ, ‖zH t‖ ≤ K :=
    ae_norm_le_of_eLpNorm_top_le hK (hLimitBound.trans hBcast)
  let d := fun j t => stepH j t - zH t
  have hdMem (j : ℕ) : MemLp (d j) p.q μ := (hStepMem j).sub hZMem
  have hdBound (j : ℕ) : ∀ᵐ t ∂μ, ‖d j t‖ ≤ 2 * K := by
    filter_upwards [hStepBound j, hZBound] with t hstep hz
    exact (norm_sub_le _ _).trans (by linarith)
  have hDIntegral : Tendsto (fun j => ∫ t, ‖d j t‖ ∂μ) atTop (𝓝 0) := by
    have hR : μ Set.univ ^ (1 - 1 / p.q.toReal) ≠ ∞ :=
      ENNReal.rpow_ne_top_of_nonneg
        (by
          rw [p.q_toReal]
          exact sub_nonneg.mpr
            ((one_div_le_one_div_of_le zero_lt_one p.one_lt.le).trans_eq (by norm_num)))
        (measure_ne_top μ Set.univ)
    have hL1 : Tendsto (fun j => eLpNorm (d j) 1 μ) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by
          have hh := ENNReal.Tendsto.mul_const hstrong (Or.inr hR)
          simpa only [d, stepH, zH, μ, zero_mul] using hh)
        (Eventually.of_forall fun _ => (show (0 : ℝ≥0∞) ≤ _ from zero_le))
      exact Eventually.of_forall fun j => by
        simpa only [ENNReal.toReal_one, div_one] using
          eLpNorm_le_eLpNorm_mul_rpow_measure_univ p.q_one_lt.le (hdMem j).aestronglyMeasurable
    have hh := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hL1
    change Tendsto (fun j => (eLpNorm (d j) 1 μ).toReal) atTop (𝓝 0) at hh
    have hi (j : ℕ) : (eLpNorm (d j) 1 μ).toReal = ∫ t, ‖d j t‖ ∂μ := by
      rw [eLpNorm_one_eq_lintegral_eNorm (hdMem j).aestronglyMeasurable,
        integral_norm_eq_lintegral_enorm (hdMem j).aestronglyMeasurable]
    simpa only [hi] using hh
  have hDConverges : Tendsto (fun j => eLpNorm (d j) p.dual.q μ) atTop (𝓝 0) := by
    exact PParabolic.Analysis.Internal.tendsto_eLpNorm_zero_of_uniform_bound p.dual.one_lt.le
      (fun j => (hdMem j).integrable p.q_one_lt.le) hdBound hDIntegral
  have hdDualMem (j : ℕ) : MemLp (d j) p.dual.q μ :=
    ((hStepTop j).mono_exponent le_top).sub (hZTop.mono_exponent le_top)
  have hStepDualTop (j : ℕ) : MemLp (stepH j) p.dual.q μ :=
    (hStepTop j).mono_exponent le_top
  have hZDualTop : MemLp zH p.dual.q μ := hZTop.mono_exponent le_top
  have hAffineDualTop (j : ℕ) : MemLp (affineH j) p.dual.q μ :=
    (hAffineTop j).mono_exponent le_top
  have hZDual : MemLp (dual zH) p.dual.q μ := A.comp_memLp' hZDualTop
  have hAffineDual (j : ℕ) : MemLp (dual (affineH j)) p.dual.q μ :=
    A.comp_memLp' (hAffineDualTop j)
  let stepLp := fun j => (hdDualMem j).toLp (d j)
  have hStepReal : Tendsto (fun j => (eLpNorm (d j) p.dual.q μ).toReal) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal_zero_iff (fun j => (hdDualMem j).eLpNorm_ne_top)).mpr hDConverges
  have hStepNorm : Tendsto (fun j => ‖stepLp j‖) atTop (𝓝 0) := by
    simpa only [stepLp, Lp.norm_toLp] using hStepReal
  have hStepLp : Tendsto stepLp atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [sub_zero] using hStepNorm)
  let mapLp := A.compLpL p.dual.q μ
  have hMapped : Tendsto (fun j => mapLp (stepLp j)) atTop (𝓝 0) := by
    have hcont := mapLp.continuous.tendsto (0 : Lp (ValueLp D) p.dual.q μ)
    have hcomp : Tendsto (fun j => mapLp (stepLp j)) atTop (𝓝 (mapLp 0)) :=
      hcont.comp hStepLp
    simpa only [map_zero] using hcomp
  let gap := fun j t => A (affineH j t - stepH j t)
  have hGapMem (j : ℕ) : MemLp (gap j) p.dual.q μ := by
    exact A.comp_memLp' ((hAffineDualTop j).sub (hStepDualTop j))
  let gapLp := fun j => (hGapMem j).toLp (gap j)
  have hGapReal : Tendsto (fun j => (eLpNorm (gap j) p.dual.q μ).toReal) atTop (𝓝 0) := by
    apply (ENNReal.tendsto_toReal_zero_iff (fun j => (hGapMem j).eLpNorm_ne_top)).mpr
    simpa only [gap, stepH, μ, A, affineH] using hgap
  have hGapNorm : Tendsto (fun j => ‖gapLp j‖) atTop (𝓝 0) := by
    simpa only [gapLp, Lp.norm_toLp] using hGapReal
  have hGapLp : Tendsto gapLp atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [sub_zero] using hGapNorm)
  let affineLp := fun j => (hAffineDual j).toLp (dual (affineH j))
  let limitLp := hZDual.toLp (dual zH)
  have hDecomp (j : ℕ) : affineLp j - limitLp = mapLp (stepLp j) + gapLp j := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (affineLp j) limitLp,
      Lp.coeFn_add (mapLp (stepLp j)) (gapLp j),
      (hAffineDual j).coeFn_toLp, hZDual.coeFn_toLp,
      A.coeFn_compLpL (stepLp j), (hdDualMem j).coeFn_toLp,
      (hGapMem j).coeFn_toLp] with t hsub hadd ha hz hm hd hg
    rw [hsub, hadd, Pi.sub_apply, Pi.add_apply]
    dsimp only [affineLp, limitLp]
    rw [ha, hz, hm, hd, hg]
    change A (affineH j t) - A (zH t) =
      A (stepH j t - zH t) + A (affineH j t - stepH j t)
    rw [map_sub, map_sub]
    abel_nf
  have hDiff : Tendsto (fun j => affineLp j - limitLp) atTop (𝓝 0) := by
    have hadd := hMapped.add hGapLp
    have hEq : (fun j => affineLp j - limitLp) =
        fun j => mapLp (stepLp j) + gapLp j := funext hDecomp
    rw [hEq]
    simpa only [zero_add] using hadd
  have hConverges : Tendsto affineLp atTop (𝓝 limitLp) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hn := hDiff.norm
    simpa only [sub_zero, norm_zero] using hn
  refine ⟨B, hLimitBound, hZTop, hAffineTop, hZDual, ?_⟩
  refine ⟨hAffineDual, ?_⟩
  simpa only [affineLp, limitLp, dual, affineH, zH, A, i, μ] using hConverges


open scoped ContDiff

private theorem compactTimeObservation_toLp
    {b T : ℝ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (r : Exponent) (L : X →L[ℝ] ℝ) (φ : ℝ → ℝ) (hφ : Continuous φ)
    {f : Time b T → X} (hf : MemLp f r.q (timeMeasure b T)) :
    PParabolic.FunctionSpaces.Internal.Evolution.compactTimeObservation
        (b := b) (T := T) r L φ hφ (hf.toLp f) =
      ∫ t : Time b T, L (f t) * φ t.val ∂timeMeasure b T := by
  rw [PParabolic.FunctionSpaces.Internal.Evolution.compactTimeObservation_apply]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with t ht
  rw [ht]


/-- In dimension at least two, with bounded open base and p > 2*n/(n+2), pass the finite affine
integration-by-parts identities through the stated weak and strong limits. The embedded limit
lies in the conjugate Bochner space and satisfies the vector-valued compact-test identity. -/
theorem is_distributional_derivative_of_joint_limits
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    {D : Set (Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {b T : ℝ} (_hbt : b < T)
    (z : Lp (DirichletSpace hn p ho hb) p.q (timeMeasure b T))
    (Uhat : ℕ → HPath D b T)
    (ds : ℕ → Lp (StrongDual ℝ (DirichletSpace hn p ho hb))
      p.dual.q (timeMeasure b T))
    (hfinite : ∀ j,
      PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative
        hn p ho hb hp (Uhat j) (fun t => ds j t))
    (hz : MemLp
      (fun t => hToDual (hn := hn) (ho := ho) (hb := hb) hp
        (toValueContinuousLinearMap (hn := hn) (ho := ho) (hb := hb) hp (z t)))
      p.dual.q (timeMeasure b T))
    (hAffine : ∀ j, MemLp
      (fun t => hToDual (hn := hn) (ho := ho) (hb := hb) hp
        ((Uhat j).interior t)) p.dual.q (timeMeasure b T))
    (hAffineLimit : Tendsto
      (fun j => (hAffine j).toLp
        (fun t => hToDual (hn := hn) (ho := ho) (hb := hb) hp
          ((Uhat j).interior t))) atTop
      (𝓝 (hz.toLp
        (fun t => hToDual (hn := hn) (ho := ho) (hb := hb) hp
          (toValueContinuousLinearMap (hn := hn) (ho := ho) (hb := hb) hp (z t))))))
    (d : Lp (StrongDual ℝ (DirichletSpace hn p ho hb))
      p.dual.q (timeMeasure b T))
    (σ : ℕ → ℕ)
    (hσ : StrictMono σ)
    (hweak : ∀ (L : StrongDual ℝ
        (Lp (StrongDual ℝ (DirichletSpace hn p ho hb)) p.dual.q
          (timeMeasure b T))),
      Tendsto (fun j => L (ds (σ j))) atTop (𝓝 (L d))) :
    MemLp
      (fun t => hToDual (hn := hn) (ho := ho) (hb := hb) hp
        (toValueContinuousLinearMap (hn := hn) (ho := ho) (hb := hb) hp (z t)))
      p.dual.q (timeMeasure b T) ∧
    ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo b T →
      (∫ t : Time b T, deriv φ t.val •
        hToDual (hn := hn) (ho := ho) (hb := hb) hp
          (toValueContinuousLinearMap (hn := hn) (ho := ho) (hb := hb) hp (z t))
          ∂timeMeasure b T) =
      -(∫ t : Time b T, φ t.val • d t ∂timeMeasure b T) := by
  refine ⟨hz, ?_⟩
  intro φ hφ hc hs
  let J : DirichletSpace hn p ho hb →L[ℝ] ValueLp D :=
    toValueContinuousLinearMap (hn := hn) (ho := ho) (hb := hb) hp
  let A : ValueLp D →L[ℝ] StrongDual ℝ (DirichletSpace hn p ho hb) :=
    hToDual (hn := hn) (ho := ho) (hb := hb) hp
  let q : Lp (StrongDual ℝ (DirichletSpace hn p ho hb))
      p.dual.q (timeMeasure b T) := hz.toLp (fun t => A (J (z t)))
  have hdInt : Integrable (d : Time b T → StrongDual ℝ
      (DirichletSpace hn p ho hb)) (timeMeasure b T) :=
    (Lp.memLp d).integrable p.dual.q_one_lt.le
  have hleftInt : Integrable
      (fun t : Time b T => deriv φ t.val • A (J (z t)))
      (timeMeasure b T) :=
    _root_.PParabolic.FunctionSpaces.Internal.Evolution.integrable_time_smul (hz.integrable p.dual.q_one_lt.le)
      (hφ.continuous_deriv (by simp))
  have hrightInt : Integrable
      (fun t : Time b T => φ t.val • d t) (timeMeasure b T) :=
    _root_.PParabolic.FunctionSpaces.Internal.Evolution.integrable_time_smul hdInt hφ.continuous
  apply ContinuousLinearMap.ext
  intro v
  let ev : StrongDual ℝ (DirichletSpace hn p ho hb) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ v
  let obsA := PParabolic.FunctionSpaces.Internal.Evolution.compactTimeObservation
    (b := b) (T := T) p.dual ev (deriv φ)
      (hφ.continuous_deriv (by simp))
  let obsB := PParabolic.FunctionSpaces.Internal.Evolution.compactTimeObservation
    (b := b) (T := T) p.dual ev φ hφ.continuous
  have hleftLimit : Tendsto
      (fun j => obsA ((hAffine (σ j)).toLp
        (fun t => A ((Uhat (σ j)).interior t)))) atTop
      (𝓝 (obsA q)) :=
    (obsA.continuous.tendsto q).comp (hAffineLimit.comp hσ.tendsto_atTop)
  have hrightLimit := hweak obsB
  have hfiniteObs (j : ℕ) :
      obsA ((hAffine j).toLp (fun t => A ((Uhat j).interior t))) =
        -obsB (ds j) := by
    rw [compactTimeObservation_toLp]
    rw [PParabolic.FunctionSpaces.Internal.Evolution.compactTimeObservation_apply]
    change (∫ t : Time b T,
        ((A ((Uhat j).interior t)) v) * deriv φ t.val ∂timeMeasure b T) =
      -(∫ t : Time b T, ((ds j t) v) * φ t.val ∂timeMeasure b T)
    simpa only [A, PParabolic.FunctionSpaces.DirichletSpace.hToDual_apply] using
      hfinite j v φ hφ hc hs
  have hobsLimit : obsA q = -obsB d :=
    tendsto_nhds_unique hleftLimit
      (hrightLimit.neg.congr fun j => (hfiniteObs (σ j)).symm)
  rw [compactTimeObservation_toLp] at hobsLimit
  rw [PParabolic.FunctionSpaces.Internal.Evolution.compactTimeObservation_apply] at hobsLimit
  change ev (∫ t : Time b T, deriv φ t.val • A (J (z t))
      ∂timeMeasure b T) =
    ev (-(∫ t : Time b T, φ t.val • d t ∂timeMeasure b T))
  rw [← ev.integral_comp_comm hleftInt, map_neg,
    ← ev.integral_comp_comm hrightInt]
  simp only [map_smul, smul_eq_mul]
  simpa only [mul_comm] using hobsLimit


end PParabolic.Internal.TierA.ExistsWeakDerivativeOfBoundedLimits
end
