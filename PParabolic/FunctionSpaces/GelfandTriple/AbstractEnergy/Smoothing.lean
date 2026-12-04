/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.GelfandTriple.AbstractEnergy.Reflection
public import PParabolic.FunctionSpaces.GelfandTriple.GelfandSmoothApproximation
public import PParabolic.Analysis.BanachLpMollification
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution
namespace Wiener.Evolution.AbstractEnergy
end Wiener.Evolution.AbstractEnergy


@[expose] public section
noncomputable section
open MeasureTheory Set Filter Function
open scoped ENNReal Topology
namespace Wiener.Evolution.AbstractEnergy
variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {p : PParabolic.Exponent} {b T : ℝ}

section BanachSmoothing
variable [CompleteSpace V] [CompleteSpace H]
variable {a₀ b₀ : ℝ}
omit [CompleteSpace H] in
private theorem kernel_average_derivative
    (Jmap : V →L[ℝ] H)
    {z : PParabolic.FunctionSpaces.Evolution.Time a₀ b₀ → V}
    {d : PParabolic.FunctionSpaces.Evolution.Time a₀ b₀ → StrongDual ℝ (V)}
    (hz : Integrable z (PParabolic.FunctionSpaces.Evolution.timeMeasure a₀ b₀)) (hd : Integrable d (PParabolic.FunctionSpaces.Evolution.timeMeasure a₀ b₀))
    (hweak : ∀ (v : V) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a₀ b₀ →
      (∫ s : PParabolic.FunctionSpaces.Evolution.Time a₀ b₀, inner ℝ (Jmap (z s))
        (Jmap v) * deriv φ s.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a₀ b₀) =
        -(∫ s : PParabolic.FunctionSpaces.Evolution.Time a₀ b₀, d s v * φ s.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a₀ b₀))
    {k : ℝ → ℝ} (hk : ContDiff ℝ (⊤ : ℕ∞) k) (hc : HasCompactSupport k)
    {a b R : ℝ} (hR : tsupport k ⊆ Icc (-R) R)
    (ha : R < a - a₀) (hbmargin : R < b₀ - b) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b) :
    (PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual Jmap)
      (Jmap
        (∫ s : PParabolic.FunctionSpaces.Evolution.Time a₀ b₀, deriv k (t.val - s.val) • z s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a₀ b₀)) =
      ∫ s : PParabolic.FunctionSpaces.Evolution.Time a₀ b₀, k (t.val - s.val) • d s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a₀ b₀ := by
  let L : V →L[ℝ] StrongDual ℝ (V) :=
    ((PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual Jmap)).comp
    (Jmap)
  have hiz := PParabolic.FunctionSpaces.Internal.Evolution.integrable_kernel_smul hz (hk.continuous_deriv (by simp)) hc.deriv t.val
  have hid := PParabolic.FunctionSpaces.Internal.Evolution.integrable_kernel_smul hd hk.continuous hc t.val
  have hφ : ContDiff ℝ (⊤ : ℕ∞) (fun s => k (t.val - s)) :=
    hk.comp (contDiff_const.sub contDiff_id)
  have hφc : HasCompactSupport (fun s => k (t.val - s)) :=
    hc.comp_homeomorph (Homeomorph.subLeft t.val)
  have hφd (s : ℝ) : deriv (fun s => k (t.val - s)) s = -deriv k (t.val - s) := by
    have hcomp : HasDerivAt (fun r : ℝ => k (t.val - r))
        (deriv k (t.val - s) * (-1)) s :=
      ((hk.differentiable (by simp) (t.val - s)).hasDerivAt).comp s
        ((hasDerivAt_id s).const_sub t.val)
    rw [hcomp.deriv, mul_neg_one]
  ext v
  have hw := hweak v _ hφ hφc (PParabolic.FunctionSpaces.Internal.Evolution.tsupport_kernel_test_subset hR ha hbmargin t.property)
  simp_rw [hφd, mul_neg] at hw
  rw [integral_neg, neg_inj] at hw
  change L (∫ s : PParabolic.FunctionSpaces.Evolution.Time a₀ b₀, deriv k (t.val - s.val) • z s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a₀ b₀) v = _
  rw [← L.integral_comp_comm hiz, ContinuousLinearMap.integral_apply (L.integrable_comp hiz),
    ContinuousLinearMap.integral_apply hid]
  calc
    _ = ∫ s : PParabolic.FunctionSpaces.Evolution.Time a₀ b₀, inner ℝ (Jmap (z s))
        (Jmap v) * deriv k (t.val - s.val) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a₀ b₀ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun s => by
        simp only [map_smul, smul_apply, smul_eq_mul,
          L, ContinuousLinearMap.comp_apply, 
          PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual_apply, mul_comm]
    _ = _ := hw
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun s => by
        simp only [smul_apply, smul_eq_mul, mul_comm]


section Transport
variable {X : Type*} [NormedAddCommGroup X]
private def zeroLift (f : PParabolic.FunctionSpaces.Evolution.Time b T → X) (x : ℝ) : X :=
  if hx : x ∈ Ioo b T then f ⟨x, hx⟩ else 0

private theorem zeroLift_coe (f : PParabolic.FunctionSpaces.Evolution.Time b T → X) (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
    zeroLift f t.val = f t := by
  simp only [zeroLift, dif_pos t.property]

private theorem zeroLift_zero (f : PParabolic.FunctionSpaces.Evolution.Time b T → X) {x : ℝ} (hx : x ∉ Ioo b T) :
    zeroLift f x = 0 := dif_neg hx

private theorem memLp_zeroLift {f : PParabolic.FunctionSpaces.Evolution.Time b T → X} {q : ℝ≥0∞}
    (hf : MemLp f q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) : MemLp (zeroLift f) q volume := by
  have hi : MemLp (zeroLift f) q (volume.restrict (Ioo b T)) := by
    rw [← map_comap_subtype_coe measurableSet_Ioo,
      (MeasurableEmbedding.subtype_coe measurableSet_Ioo).memLp_map_measure_iff]
    simpa only [Function.comp_def, zeroLift_coe, PParabolic.FunctionSpaces.Evolution.timeMeasure] using hf
  have he : (Ioo b T).indicator (zeroLift f) = zeroLift f := by
    funext x
    by_cases hx : x ∈ Ioo b T
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx, zeroLift_zero _ hx]
  rw [← he]
  exact (memLp_indicator_iff_restrict measurableSet_Ioo).mpr hi

private theorem memLp_real_restriction {f : ℝ → X} {q : ℝ≥0∞}
    (hf : MemLp f q volume) :
    MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => f t.val) q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  have hi := hf.mono_measure (Measure.restrict_le_self (s := Ioo b T))
  rw [← map_comap_subtype_coe measurableSet_Ioo,
    (MeasurableEmbedding.subtype_coe measurableSet_Ioo).memLp_map_measure_iff] at hi
  exact hi

private theorem eLpNorm_real_restriction_le (f : ℝ → X) (q : ℝ≥0∞) :
    eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => f t.val) q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ eLpNorm f q volume := by
  have he : eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => f t.val) q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      eLpNorm f q (volume.restrict (Ioo b T)) := by
    rw [← map_comap_subtype_coe measurableSet_Ioo,
      (MeasurableEmbedding.subtype_coe measurableSet_Ioo).eLpNorm_map_measure]
    rfl
  rw [he]
  exact eLpNorm_mono_measure f Measure.restrict_le_self

variable [NormedSpace ℝ X] [CompleteSpace X]
omit [CompleteSpace X] in
private theorem smoothing_zeroLift_eq (ε : {r : ℝ // 0 < r})
    (f : PParabolic.FunctionSpaces.Evolution.Time b T → X) (t : ℝ) :
    PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε (zeroLift f) t =
      ∫ s : PParabolic.FunctionSpaces.Evolution.Time b T, PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε (t-s.val) • f s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
  rw [PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing, convolution_eq_swap]
  change (∫ s, PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε (t-s) • zeroLift f s) = _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo b T)
    (fun s hs => by rw [zeroLift_zero f hs, smul_zero]),
    ← integral_subtype_comap measurableSet_Ioo]
  apply integral_congr_ae
  exact Eventually.of_forall fun s => by simp only [zeroLift_coe]

private theorem deriv_smoothing_zeroLift_eq (ε : {r : ℝ // 0 < r})
    {f : PParabolic.FunctionSpaces.Evolution.Time b T → X} (hf : Integrable f (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) (t : ℝ) :
    deriv (PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε (zeroLift f)) t =
      ∫ s : PParabolic.FunctionSpaces.Evolution.Time b T, deriv (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε) (t-s.val) • f s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
  have he : PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε (zeroLift f) =
      fun r => ∫ s : PParabolic.FunctionSpaces.Evolution.Time b T, PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε (r-s.val) • f s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T :=
    funext (smoothing_zeroLift_eq ε f)
  rw [he]
  exact (PParabolic.FunctionSpaces.Internal.Evolution.hasDerivAt_kernel_average hf (PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeKernel ε)
    (PParabolic.FunctionSpaces.Internal.Evolution.hasCompactSupport_timeKernel ε) t).deriv

private theorem tendsto_smoothing_zeroLift (p : PParabolic.Exponent)
    {f : PParabolic.FunctionSpaces.Evolution.Time b T → X} (hf : MemLp f p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    {a c : ℝ} (hac : a < c) :
    Tendsto (fun j => eLpNorm
      (fun t => PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing (PParabolic.FunctionSpaces.Internal.Evolution.gelfandSmoothingWidth hac j) (zeroLift f) t - zeroLift f t)
      p.q volume) atTop (𝓝 0) := by
  apply PParabolic.Analysis.Internal.tendsto_eLpNorm_convolution_sub p (memLp_zeroLift hf)
    (fun j => (PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeKernel _).continuous) (fun j => PParabolic.FunctionSpaces.Internal.Evolution.hasCompactSupport_timeKernel _)
    (fun j => PParabolic.FunctionSpaces.Internal.Evolution.timeKernel_nonneg _) (fun j => PParabolic.FunctionSpaces.Internal.Evolution.integral_timeKernel _)
    (PParabolic.FunctionSpaces.Internal.Evolution.tendsto_gelfandSmoothingWidth hac)
  intro j s hs
  have hm : s ∈ support (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel (PParabolic.FunctionSpaces.Internal.Evolution.gelfandSmoothingWidth hac j)) := hs
  rw [PParabolic.FunctionSpaces.Internal.Evolution.support_timeKernel] at hm
  exact abs_le.mpr ⟨hm.1.le, hm.2.le⟩
end Transport


/-- Original raw premises construct actual smooth functions before quantifying
all indices. All three strong limits and the common H bound are conclusions.
The displayed formula is the literal reflected-kernel average. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.exists_smooth_approximation_complete
    (Jmap : V →L[ℝ] H) (hbt : b < T)
    {z : PParabolic.FunctionSpaces.Evolution.Time b T → V}
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → StrongDual ℝ (V)}
    (hz : MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hH : MemLp (fun t => Jmap (z t)) ∞ (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hweak : ∀ (v : V) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo b T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, inner ℝ (Jmap (z t))
        (Jmap v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, d t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    ∃ f : ℕ → ℝ → V,
      (∀ j t, f j t = ∫ s : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b),
        PParabolic.FunctionSpaces.Internal.Evolution.timeKernel (PParabolic.FunctionSpaces.Internal.Evolution.gelfandSmoothingWidth hbt j) (t-s.val) • PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile z s
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b)) ∧
      (∀ j (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T),
        (PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual Jmap)
          (Jmap (deriv (f j) t.val)) =
          ∫ s : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b),
            PParabolic.FunctionSpaces.Internal.Evolution.timeKernel (PParabolic.FunctionSpaces.Internal.Evolution.gelfandSmoothingWidth hbt j) (t.val-s.val) • PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.derivative d s
              ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b)) ∧
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (f j)) ∧
      (∀ j, MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => f j t.val) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) ∧
      (∀ j, MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T =>
        (PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual Jmap)
          (Jmap (deriv (f j) t.val))) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) ∧
      (∀ j, MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => Jmap (f j t.val)) 2
        (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) ∧
      MemLp (fun t => Jmap (z t)) 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      Tendsto (fun j => eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => f j t.val - z t)
        p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) atTop (𝓝 0) ∧
      Tendsto (fun j => eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T =>
        (PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual Jmap)
          (Jmap (deriv (f j) t.val)) - d t)
        p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) atTop (𝓝 0) ∧
      Tendsto (fun j => eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T =>
        Jmap (f j t.val) - Jmap (z t))
        2 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) atTop (𝓝 0) ∧
      ∃ K : ℝ, 0 ≤ K ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ‖Jmap (z t)‖ ≤ K) ∧
        (∀ j (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T), ‖Jmap (f j t.val)‖ ≤ K) := by
  obtain ⟨_, _, _, _, hzR, hdR, _, hziR, hdiR, _, _, hboundR, _, _, _, _, _, _, hwR⟩ :=
    PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.exists_reflection Jmap hbt hz hd hH hweak
  let z0 := Wiener.Evolution.AbstractEnergy.zeroLift (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile z)
  let d0 := Wiener.Evolution.AbstractEnergy.zeroLift (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.derivative d)
  let ε := PParabolic.FunctionSpaces.Internal.Evolution.gelfandSmoothingWidth hbt
  let f : ℕ → ℝ → V := fun j => PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing (ε j) z0
  let J := Jmap
  let I := (PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual Jmap)
  have hz0 : MemLp z0 p.q volume := Wiener.Evolution.AbstractEnergy.memLp_zeroLift hzR
  have hd0 : MemLp d0 p.dual.q volume := Wiener.Evolution.AbstractEnergy.memLp_zeroLift hdR
  have hzi0 : Integrable z0 volume := memLp_one_iff_integrable.mp
    (Wiener.Evolution.AbstractEnergy.memLp_zeroLift (memLp_one_iff_integrable.mpr hziR))
  have hdi0 : Integrable d0 volume := memLp_one_iff_integrable.mp
    (Wiener.Evolution.AbstractEnergy.memLp_zeroLift (memLp_one_iff_integrable.mpr hdiR))
  have hfl (j : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (f j) :=
    PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeSmoothing (ε j) (hz0.locallyIntegrable p.q_one_lt.le)
  have hfLp (j : ℕ) : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => f j t.val) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    Wiener.Evolution.AbstractEnergy.memLp_real_restriction (PParabolic.Analysis.Internal.memLp_convolution p hz0 (PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeKernel _).continuous
      (PParabolic.FunctionSpaces.Internal.Evolution.hasCompactSupport_timeKernel _) (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel_nonneg _) (PParabolic.FunctionSpaces.Internal.Evolution.integral_timeKernel _))
  have hmidz (t : PParabolic.FunctionSpaces.Evolution.Time b T) : z0 t.val = z t := by
    have ht : t.val ∈ Ioo (2*b-T) (2*T-b) := by
      constructor <;> linarith only [hbt, t.property.1, t.property.2]
    rw [show z0 t.val = PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile z ⟨t.val, ht⟩ from Wiener.Evolution.AbstractEnergy.zeroLift_coe _ ⟨t.val, ht⟩]
    exact PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile_middle hbt z t
  have hmidd (t : PParabolic.FunctionSpaces.Evolution.Time b T) : d0 t.val = d t := by
    have ht : t.val ∈ Ioo (2*b-T) (2*T-b) := by
      constructor <;> linarith only [hbt, t.property.1, t.property.2]
    rw [show d0 t.val = PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.derivative d ⟨t.val, ht⟩ from Wiener.Evolution.AbstractEnergy.zeroLift_coe _ ⟨t.val, ht⟩]
    exact PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.derivative_middle hbt d t
  have hcomm (j : ℕ) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) :
      I (J (deriv (f j) t.val)) = PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing (ε j) d0 t.val := by
    have hsupport : tsupport (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel (ε j)) ⊆ Icc (-(ε j).val) (ε j).val :=
      closure_minimal (by rw [PParabolic.FunctionSpaces.Internal.Evolution.support_timeKernel]; exact Ioo_subset_Icc_self) isClosed_Icc
    have hl : (ε j).val < b-(2*b-T) := by
      have hh := PParabolic.FunctionSpaces.Internal.Evolution.gelfandSmoothingWidth_lt hbt j
      dsimp only [ε] at *
      linarith only [hh]
    have hr : (ε j).val < (2*T-b)-T := by
      have hh := PParabolic.FunctionSpaces.Internal.Evolution.gelfandSmoothingWidth_lt hbt j
      dsimp only [ε] at *
      linarith only [hh]
    rw [show deriv (f j) t.val = ∫ s : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b),
      deriv (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel (ε j)) (t.val-s.val) • PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile z s
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b) from Wiener.Evolution.AbstractEnergy.deriv_smoothing_zeroLift_eq (ε j) hziR t.val,
      show PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing (ε j) d0 t.val = _ from
        Wiener.Evolution.AbstractEnergy.smoothing_zeroLift_eq (ε j) (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.derivative d) t.val]
    exact Wiener.Evolution.AbstractEnergy.kernel_average_derivative Jmap hziR hdiR hwR (PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeKernel _)
      (PParabolic.FunctionSpaces.Internal.Evolution.hasCompactSupport_timeKernel _) hsupport hl hr t
  have hdfLp (j : ℕ) : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => I (J (deriv (f j) t.val)))
      p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    have hmem := PParabolic.Analysis.Internal.memLp_convolution p.dual hd0 (PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeKernel (ε j)).continuous
      (PParabolic.FunctionSpaces.Internal.Evolution.hasCompactSupport_timeKernel _) (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel_nonneg _) (PParabolic.FunctionSpaces.Internal.Evolution.integral_timeKernel _)
    have hc : Continuous (PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing (ε j) d0) :=
      (PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeSmoothing (ε j) hdi0.locallyIntegrable).continuous
    have hh := Wiener.Evolution.AbstractEnergy.memLp_real_restriction (b := b) (T := T)
      (show MemLp (PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing (ε j) d0) p.dual.q volume from
        ⟨hc.aestronglyMeasurable, hmem.eLpNorm_lt_top⟩)
    exact hh.ae_eq (Eventually.of_forall fun t => (hcomm j (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)).symm)
  have hzlim : Tendsto (fun j => eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => f j t.val-z t)
      p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) atTop (𝓝 0) := by
    have hh := Wiener.Evolution.AbstractEnergy.tendsto_smoothing_zeroLift p hzR hbt
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
      (fun _ => zero_le)
    intro j
    simpa only [hmidz] using Wiener.Evolution.AbstractEnergy.eLpNorm_real_restriction_le (b := b) (T := T)
      (fun t => PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing (ε j) z0 t-z0 t) p.q
  have hdlim : Tendsto (fun j => eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T =>
      I (J (deriv (f j) t.val))-d t) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) atTop (𝓝 0) := by
    have hh := Wiener.Evolution.AbstractEnergy.tendsto_smoothing_zeroLift p.dual hdR hbt
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
      (fun _ => zero_le)
    intro j
    have he (t : PParabolic.FunctionSpaces.Evolution.Time b T) : I (J (deriv (f j) t.val)) = PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing (ε j) d0 t.val :=
      hcomm j (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
    simpa only [he, hmidd] using Wiener.Evolution.AbstractEnergy.eLpNorm_real_restriction_le (b := b) (T := T)
      (fun t => PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing (ε j) d0 t-d0 t) p.dual.q
  obtain ⟨C, hC⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.mp hH.eLpNorm_lt_top
  have hK : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ‖J (z t)‖ ≤ (C : ℝ) := by
    filter_upwards [hC] with t ht
    exact_mod_cast ht
  have hK0 : ∀ᵐ x ∂volume, ‖J (z0 x)‖ ≤ (C : ℝ) := by
    have hr := hboundR (C : ℝ) hK
    have hi : ∀ᵐ x ∂volume.restrict (Ioo (2*b-T) (2*T-b)), ‖J (z0 x)‖ ≤ (C : ℝ) := by
      rw [ae_restrict_iff_subtype measurableSet_Ioo]
      filter_upwards [hr] with t ht
      simpa only [z0, Wiener.Evolution.AbstractEnergy.zeroLift_coe, J, PParabolic.FunctionSpaces.DirichletSpace.toValueContinuousLinearMap_apply] using ht
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hi] with x hx
    by_cases ht : x ∈ Ioo (2*b-T) (2*T-b)
    · exact hx ht
    · rw [show z0 x = 0 from Wiener.Evolution.AbstractEnergy.zeroLift_zero _ ht, map_zero, norm_zero]
      exact C.coe_nonneg
  have hfK (j : ℕ) (t : ℝ) : ‖J (f j t)‖ ≤ (C : ℝ) := by
    rw [show J (f j t) = PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing (ε j) (J ∘ z0) t from
      PParabolic.FunctionSpaces.Internal.Evolution.map_timeSmoothing (ε j) J hzi0.locallyIntegrable t]
    exact PParabolic.FunctionSpaces.Internal.Evolution.norm_timeSmoothing_le (ε j) hK0 t
  have hHLp (j : ℕ) : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => J (f j t.val)) 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    MemLp.of_bound (J.continuous.comp ((hfl j).continuous.comp continuous_subtype_val)).aestronglyMeasurable
      (C : ℝ) (Eventually.of_forall fun t => hfK j t.val)
  have hH2 : MemLp (fun t => J (z t)) 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    MemLp.of_bound hH.aestronglyMeasurable (C : ℝ) hK
  have hHdiffLp (j : ℕ) : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => J (f j t.val)-J (z t))
      p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := (J.comp_memLp' (hfLp j)).sub (J.comp_memLp' hz)
  have hHdiffK (j : ℕ) : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ‖J (f j t.val)-J (z t)‖ ≤ 2*(C : ℝ) := by
    filter_upwards [hK] with t ht
    exact (norm_sub_le _ _).trans (by linarith only [hfK j t.val, ht])
  have hHlimp : Tendsto (fun j => eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => J (f j t.val)-J (z t))
      p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) atTop (𝓝 0) := by
    have hh := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal ‖J‖) hzlim
      (Or.inr ENNReal.ofReal_ne_top)
    simp only [mul_zero] at hh
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh (fun _ => zero_le)
    intro j
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul _ p.q
    exact Eventually.of_forall fun t => by
      rw [← map_sub]
      exact J.le_opNorm _
  refine ⟨f, ?_, ?_, hfl, hfLp, hdfLp, hHLp, hH2, hzlim, hdlim,
    PParabolic.FunctionSpaces.Internal.Evolution.tendsto_time_L2_of_Lp_uniform_bound p hHdiffLp hHdiffK hHlimp,
    (C : ℝ), C.coe_nonneg, hK, fun j t => hfK j t.val⟩
  · intro j t
    exact Wiener.Evolution.AbstractEnergy.smoothing_zeroLift_eq (ε j) (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile z) t
  · intro j t
    exact (hcomm j t).trans (Wiener.Evolution.AbstractEnergy.smoothing_zeroLift_eq (ε j) (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.derivative d) t.val)


end BanachSmoothing
end Wiener.Evolution.AbstractEnergy
end
