/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Coefficient.Equation.SlabEnergy
import PParabolic.Analysis.BochnerFoundations.ClosedSubspace
import PParabolic.FunctionSpaces.GelfandTriple.AbstractEnergy.WidthFamily

/-! Reflection and time convolution for the continuous energy path. -/

public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Convolution Topology
open PParabolic.FunctionSpaces.Evolution (Time ClosedTime timeMeasure)
open PParabolic.FunctionSpaces.Internal.Evolution (timeSmoothing timeKernel
  contDiff_timeKernel hasCompactSupport_timeKernel support_timeKernel
  integrable_kernel_smul hasDerivAt_kernel_average timeKernel_nonneg integral_timeKernel
  contDiff_timeSmoothing map_timeSmoothing norm_timeSmoothing_le timeMeasure_univ
  memLp_time_restriction tendsto_time_L2_of_Lp_uniform_bound)
open PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy (hToDual exists_reflection)
open PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition (zeroExtend)
open PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection (profile_middle derivative_middle)

namespace PParabolic.Coefficient.Internal

/-- Write the zero-extended convolution as a Bochner integral over the original interval. -/
private theorem smoothing_eq_interval_integral {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {b c : ℝ} (f : Time b c → X)
    (ε : {ε : ℝ // 0 < ε}) (t : ℝ) :
    timeSmoothing ε
        (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend f) t =
      ∫ s, timeKernel ε (t - s.val) • f s ∂timeMeasure b c := by
  rw [timeSmoothing, convolution_eq_swap]
  exact PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.R2WorkConvolution.width_weighted_zero_extension
    f (fun s => timeKernel ε (t - s))

/-- The closed real span of the strongly measurable representative supplies an isometric
Bochner factorization that commutes with every time convolution. -/
private theorem exists_separable_smoothing_carrier {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {b c : ℝ}
    {q : ℝ≥0∞} (hq : 1 ≤ q) {f : Time b c → X} (hf : MemLp f q (timeMeasure b c)) :
    ∃ (S : Submodule ℝ X), IsClosed (S : Set X) ∧ TopologicalSpace.SeparableSpace S ∧
      ∃ (fs : Time b c → S), MemLp fs q (timeMeasure b c) ∧
        eLpNorm fs q (timeMeasure b c) = eLpNorm f q (timeMeasure b c) ∧
        (fun s => (fs s : X)) =ᵐ[timeMeasure b c] f ∧
        ∀ (ε : {ε : ℝ // 0 < ε}) (t : ℝ),
          ((timeSmoothing ε
            (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend fs)) t : X) =
            timeSmoothing ε
              (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend f) t := by
  let g := hf.aestronglyMeasurable.mk f
  have hg : StronglyMeasurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk
  let S := (Submodule.span ℝ (range g)).topologicalClosure
  have hS : IsClosed (S : Set X) := Submodule.isClosed_topologicalClosure _
  have hSep : TopologicalSpace.IsSeparable (S : Set X) := (hg.isSeparable_range.span (R := ℝ)).closure
  have hmem (s : Time b c) : g s ∈ S :=
    (Submodule.span ℝ (range g)).le_topologicalClosure (Submodule.subset_span (mem_range_self s))
  obtain ⟨fs, hfs, hfg, _⟩ :=
    PParabolic.Analysis.Internal.BochnerFoundations.exists_closedSubspace_profile
      (timeMeasure b c) S hS (ContinuousLinearEquiv.refl ℝ S) g hg
      (Filter.Eventually.of_forall hmem)
  have hfe : (fun s => (fs s : X)) =ᵐ[timeMeasure b c] f :=
    hfg.trans hf.aestronglyMeasurable.ae_eq_mk.symm
  have hnorm : eLpNorm fs q (timeMeasure b c) = eLpNorm f q (timeMeasure b c) := by
    apply eLpNorm_congr_norm_ae hfs.aestronglyMeasurable hf.aestronglyMeasurable
    filter_upwards [hfe] with s hs
    exact congrArg norm hs
  have hfsLp : MemLp fs q (timeMeasure b c) :=
    (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hq).ne').2
      (hnorm.symm ▸ hf.eLpNorm_lt_top)
  let : CompleteSpace S := hS.completeSpace_coe
  refine ⟨S, hS, hSep.separableSpace, fs, hfsLp, hnorm, hfe, ?_⟩
  intro ε t
  rw [smoothing_eq_interval_integral, smoothing_eq_interval_integral]
  have hi := integrable_kernel_smul (hfsLp.integrable hq)
    (contDiff_timeKernel ε).continuous (hasCompactSupport_timeKernel ε) t
  change S.subtypeL (∫ s, timeKernel ε (t - s.val) • fs s ∂timeMeasure b c) = _
  rw [← S.subtypeL.integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards [hfe] with s hs
  rw [map_smul]
  exact congrArg (timeKernel ε (t - s.val) • ·) hs

set_option linter.unusedVariables false in
/-- The separable Bochner carriers and the ambient derivative identity for the time
convolutions in the continuous energy path. -/
theorem exists_separableConvolutionCarriers {V H : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (j : V →L[ℝ] H) (hj : Function.Injective j) (hDense : DenseRange j)
    (p : Exponent) (b c : ℝ) (hbc : b < c) (z : Time b c → V) (d : Time b c → StrongDual ℝ V)
    (hz : MemLp z p.q (timeMeasure b c)) (hd : MemLp d p.dual.q (timeMeasure b c))
    (hder : HasEnergyDerivative j (fun t => j (z t)) d) :
    ∃ (S : Submodule ℝ V) (T : Submodule ℝ (StrongDual ℝ V)),
      IsClosed (S : Set V) ∧ IsClosed (T : Set (StrongDual ℝ V)) ∧
      TopologicalSpace.SeparableSpace S ∧ TopologicalSpace.SeparableSpace T ∧
      ∃ (zs : Time b c → S) (ds : Time b c → T), MemLp zs p.q (timeMeasure b c) ∧
        MemLp ds p.dual.q (timeMeasure b c) ∧
        eLpNorm zs p.q (timeMeasure b c) = eLpNorm z p.q (timeMeasure b c) ∧
        eLpNorm ds p.dual.q (timeMeasure b c) = eLpNorm d p.dual.q (timeMeasure b c) ∧
        (fun t => (zs t : V)) =ᵐ[timeMeasure b c] z ∧
        (fun t => (ds t : StrongDual ℝ V)) =ᵐ[timeMeasure b c] d ∧
        (∀ ε : {ε : ℝ // 0 < ε}, ∀ t : ℝ, ((timeSmoothing ε
          (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend zs)) t : V) =
          (timeSmoothing ε (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend z)) t ∧
          ((timeSmoothing ε
            (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend ds)) t : StrongDual ℝ V) =
          (timeSmoothing ε (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend d)) t) ∧
        (∀ (ε : {ε : ℝ // 0 < ε}) (t : ℝ), b + ε.val < t → t < c - ε.val →
          hToDual j (j (deriv (timeSmoothing ε
            (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend z)) t)) =
          (timeSmoothing ε (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend d)) t) := by
  obtain ⟨S, hS, hSsep, zs, hzs, hzn, hzae, hzconv⟩ :=
    exists_separable_smoothing_carrier p.q_one_lt.le hz
  obtain ⟨T, hT, hTsep, ds, hds, hdn, hdae, hdconv⟩ :=
    exists_separable_smoothing_carrier p.dual.q_one_lt.le hd
  refine ⟨S, T, hS, hT, hSsep, hTsep, zs, ds, hzs, hds, hzn, hdn, hzae, hdae,
    fun ε t => ⟨hzconv ε t, hdconv ε t⟩, ?_⟩
  intro ε t hl hr
  have hsupp : tsupport (timeKernel ε) ⊆ Icc (-ε.val) ε.val :=
    closure_minimal ((support_timeKernel ε) ▸ Ioo_subset_Icc_self) isClosed_Icc
  have hvalue : timeSmoothing ε
      (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend z) =
      fun r => ∫ s, timeKernel ε (r - s.val) • z s ∂timeMeasure b c :=
    funext (smoothing_eq_interval_integral z ε)
  have hderiv := (hasDerivAt_kernel_average (hz.integrable p.q_one_lt.le)
    (contDiff_timeKernel ε) (hasCompactSupport_timeKernel ε) t).deriv
  rw [hvalue, hderiv, smoothing_eq_interval_integral]
  exact PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.R2WorkConvolution.width_kernel_commutation
    j hz hd hder (contDiff_timeKernel ε) (hasCompactSupport_timeKernel ε) hsupp (by linarith only [hl]) (by linarith only [hr])
    (⟨t, le_rfl, le_rfl⟩ : ClosedTime t t)


/-- Transfer the time approximation in a separable carrier to the ambient
profile on an inner interval, using the inherited norm. -/
private theorem tendsto_smoothing_on_inner_interval {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {a e b c : ℝ} (q : Exponent)
    (hsub : Ioo b c ⊆ Ioo a e) {S : Submodule ℝ X} (hS : IsClosed (S : Set X))
    {g : Time a e → X} {gs : Time a e → S} (hgs : MemLp gs q.q (timeMeasure a e))
    (hae : (fun t => (gs t : X)) =ᵐ[timeMeasure a e] g)
    (hconv : ∀ (ε : {ε : ℝ // 0 < ε}) (t : ℝ),
      (↑(timeSmoothing ε (zeroExtend gs) t) : X) = timeSmoothing ε (zeroExtend g) t) :
    Tendsto (fun ε : {ε : ℝ // 0 < ε} =>
      eLpNorm (fun t : Time b c => timeSmoothing ε (zeroExtend g) t.val -
        zeroExtend g t.val) q.q (timeMeasure b c))
      (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) := by
  let : CompleteSpace S := hS.completeSpace_coe
  let : Fact (1 ≤ q.q) := ⟨q.q_one_lt.le⟩
  have hgs0 : MemLp (zeroExtend gs) q.q volume :=
    (PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.R2WorkConvolution.width_zero_extension
      q.q_lt_top.ne hgs).1
  have hwidth : Tendsto (Subtype.val : {ε : ℝ // 0 < ε} → ℝ)
      (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) :=
    tendsto_comap.mono_right nhdsWithin_le_nhds
  have hlim := PParabolic.Analysis.Internal.tendsto_eLpNorm_convolution_sub q hgs0
    (fun ε => (contDiff_timeKernel ε).continuous) hasCompactSupport_timeKernel
    timeKernel_nonneg integral_timeKernel hwidth (fun ε s hs => by
      have hmem : s ∈ Ioo (-ε.val) ε.val := (support_timeKernel ε) ▸ hs
      exact abs_le.mpr ⟨hmem.1.le, hmem.2.le⟩)
  have hext : ∀ᵐ r ∂volume.restrict (Ioo a e), (↑(zeroExtend gs r) : X) = zeroExtend g r := by
    apply (ae_restrict_iff_subtype measurableSet_Ioo).2
    simpa only [timeMeasure, Filter.EventuallyEq,
      PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.R2WorkConvolution.width_extension_value]
      using hae
  have hinner : ∀ᵐ t ∂timeMeasure b c, (↑(zeroExtend gs t.val) : X) = zeroExtend g t.val :=
    by
      rw [timeMeasure]
      exact (ae_restrict_iff_subtype measurableSet_Ioo).1
        (ae_restrict_of_ae_restrict_of_subset hsub hext)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => zero_le) fun ε => ?_
  have hconvS : MemLp (timeSmoothing ε (zeroExtend gs)) q.q volume :=
    PParabolic.Analysis.Internal.memLp_convolution q hgs0 (contDiff_timeKernel ε).continuous
      (hasCompactSupport_timeKernel ε) (timeKernel_nonneg ε) (integral_timeKernel ε)
  have hsmeas : AEStronglyMeasurable
      (fun t : Time b c => timeSmoothing ε (zeroExtend gs) t.val - zeroExtend gs t.val)
      (timeMeasure b c) :=
    (PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.R2WorkConvolution.width_restriction
      (b := b) (T := c) q.q_lt_top.ne (hconvS.sub hgs0)).1.aestronglyMeasurable
  have heq : (fun t : Time b c => timeSmoothing ε (zeroExtend g) t.val - zeroExtend g t.val)
      =ᵐ[timeMeasure b c] fun t =>
        S.subtypeL (timeSmoothing ε (zeroExtend gs) t.val - zeroExtend gs t.val) := by
    filter_upwards [hinner] with t ht
    rw [← hconv ε t.val, ← ht]
    rfl
  have hnorm :
      eLpNorm (fun t : Time b c => timeSmoothing ε (zeroExtend g) t.val - zeroExtend g t.val)
          q.q (timeMeasure b c) =
        eLpNorm (fun t : Time b c => timeSmoothing ε (zeroExtend gs) t.val - zeroExtend gs t.val)
          q.q (timeMeasure b c) := by
    exact eLpNorm_congr_norm_ae
      ((S.subtypeL.continuous.comp_aestronglyMeasurable hsmeas).congr heq.symm) hsmeas
      (heq.mono fun _ ht => congrArg norm ht)
  rw [hnorm]
  exact (PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.R2WorkConvolution.width_restriction
    q.q_lt_top.ne (hconvS.sub hgs0)).2

/-- Reflection and strong time approximation in the value, dual, and Hilbert
norms for the continuous energy path. -/
theorem reflectedEnergyMollification {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (j : V →L[ℝ] H) (hj : Function.Injective j) (hDense : DenseRange j)
    (p : Exponent) (b c : ℝ) (hbc : b < c) (z : Time b c → V) (d : Time b c → StrongDual ℝ V)
    (hz : MemLp z p.q (timeMeasure b c)) (hd : MemLp d p.dual.q (timeMeasure b c))
    (hH : MemLp (fun t => j (z t)) ∞ (timeMeasure b c))
    (hder : HasEnergyDerivative j (fun t => j (z t)) d) :
    MemLp (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile z) p.q
        (PParabolic.FunctionSpaces.Evolution.timeMeasure (2 * b - c) (2 * c - b)) ∧
    MemLp (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.derivative d) p.dual.q
        (PParabolic.FunctionSpaces.Evolution.timeMeasure (2 * b - c) (2 * c - b)) ∧
    MemLp (fun t => j ((PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile z) t)) ∞
        (PParabolic.FunctionSpaces.Evolution.timeMeasure (2 * b - c) (2 * c - b)) ∧
    HasEnergyDerivative j
        (fun t => j ((PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile z) t))
        (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.derivative d) ∧
    (∀ ε : {ε : ℝ // 0 < ε}, ε.val < c - b → ContDiff ℝ (⊤ : ℕ∞) (timeSmoothing ε
        (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend
          (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile z)))) ∧
    (∀ (ε : {ε : ℝ // 0 < ε}), ε.val < c - b → ∀ t : ClosedTime b c,
      hToDual j (j (deriv (timeSmoothing ε
        (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend
          (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile z))) t.val)) =
        (timeSmoothing ε (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend
          (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.derivative d))) t.val) ∧
    Tendsto (fun ε : {ε : ℝ // 0 < ε} => eLpNorm (fun t : Time b c => (timeSmoothing ε
        (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend
          (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile z))) t.val - z t)
      p.q (timeMeasure b c)) (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) ∧
    Tendsto (fun ε : {ε : ℝ // 0 < ε} => eLpNorm (fun t : Time b c =>
        hToDual j (j (deriv (timeSmoothing ε
          (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend
            (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile z))) t.val)) - d t)
      p.dual.q (timeMeasure b c)) (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) ∧
    Tendsto (fun ε : {ε : ℝ // 0 < ε} => eLpNorm (fun t : Time b c => j ((timeSmoothing ε
        (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend
          (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile z))) t.val) - j (z t))
      2 (timeMeasure b c)) (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) ∧
    ∀ K : ℝ, (∀ᵐ t ∂(PParabolic.FunctionSpaces.Evolution.timeMeasure (2 * b - c) (2 * c - b)),
        ‖j ((PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile z) t)‖ ≤ K) →
      ∀ (ε : {ε : ℝ // 0 < ε}) (t : ClosedTime b c), ε.val < c - b →
        ‖j ((timeSmoothing ε (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend
          (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile z))) t.val)‖ ≤ K := by
  obtain ⟨_, _, _, _, hzR, hdR, hHR, hziR, _, _, _, hreflectBound, _, _, _, _, _, _, hweakR⟩ :=
    exists_reflection j hbc hz hd hH hder
  let zR := PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile z
  let dR := PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.derivative d
  let Z := zeroExtend zR
  let D := zeroExtend dR
  let f (ε : {ε : ℝ // 0 < ε}) := timeSmoothing ε Z
  let l : Filter {ε : ℝ // 0 < ε} := Filter.comap Subtype.val (𝓝[>] (0 : ℝ))
  have hwide : 2 * b - c < 2 * c - b := by linarith only [hbc]
  have hsub : Ioo b c ⊆ Ioo (2 * b - c) (2 * c - b) :=
    Ioo_subset_Ioo (by linarith only [hbc]) (by linarith only [hbc])
  obtain ⟨_, _, hS, hT, _, _, zs, ds, hzs, hds, _, _, hzae, hdae, hconv, hcomm⟩ :=
    exists_separableConvolutionCarriers j hj hDense p _ _ hwide zR dR hzR hdR hweakR
  have hZi : Integrable Z volume :=
    PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.R2WorkConvolution.width_extension_integrable
      hziR
  have hf (ε) : ContDiff ℝ (⊤ : ℕ∞) (f ε) := contDiff_timeSmoothing ε hZi.locallyIntegrable
  have hdual (ε : {ε : ℝ // 0 < ε}) (hε : ε.val < c - b) (t : ClosedTime b c) :
      hToDual j (j (deriv (f ε) t.val)) = timeSmoothing ε D t.val :=
    hcomm ε t.val (by linarith only [hε, t.property.1]) (by linarith only [hε, t.property.2])
  have hZmid (t : Time b c) : Z t.val = z t :=
    (PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.R2WorkConvolution.width_extension_value
      zR ⟨t.val, hsub t.property⟩).trans (profile_middle hbc z t)
  have hDmid (t : Time b c) : D t.val = d t :=
    (PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.R2WorkConvolution.width_extension_value
      dR ⟨t.val, hsub t.property⟩).trans (derivative_middle hbc d t)
  have hVlim : Tendsto (fun ε => eLpNorm (fun t : Time b c => f ε t.val - z t)
      p.q (timeMeasure b c)) l (𝓝 0) := by
    simpa only [← hZmid] using tendsto_smoothing_on_inner_interval p hsub hS hzs hzae
      (fun ε t => (hconv ε t).1)
  have hDlim : Tendsto (fun ε => eLpNorm (fun t : Time b c =>
      hToDual j (j (deriv (f ε) t.val)) - d t) p.dual.q (timeMeasure b c)) l (𝓝 0) := by
    have hlim := tendsto_smoothing_on_inner_interval p.dual hsub hT hds hdae
      (fun ε t => (hconv ε t).2)
    apply hlim.congr'
    have hwidth : Tendsto (Subtype.val : {ε : ℝ // 0 < ε} → ℝ) l (𝓝 0) :=
      tendsto_comap.mono_right nhdsWithin_le_nhds
    filter_upwards [hwidth.eventually (gt_mem_nhds (sub_pos.mpr hbc))] with ε hε
    have he (t : Time b c) :
        hToDual j (j (deriv (f ε) t.val)) = timeSmoothing ε D t.val :=
      hdual ε hε (Time.toClosed t)
    simp only [he, ← hDmid, D]
  have hsmoothingBound (K : ℝ)
      (hK : ∀ᵐ t ∂timeMeasure (2 * b - c) (2 * c - b), ‖j (zR t)‖ ≤ K)
      (ε : {ε : ℝ // 0 < ε}) (t : ℝ) : ‖j (f ε t)‖ ≤ K := by
    have hmass : timeMeasure (2 * b - c) (2 * c - b) univ ≠ 0 := by
      rw [timeMeasure_univ, Real.volume_Ioo]
      exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hwide)).ne'
    let : (ae (timeMeasure (2 * b - c) (2 * c - b))).NeBot :=
      ae_neBot.2 (Measure.measure_univ_ne_zero.mp hmass)
    obtain ⟨s, hs⟩ := hK.exists
    have hK0 := (norm_nonneg (j (zR s))).trans hs
    have hinner : ∀ᵐ r ∂volume.restrict (Ioo (2 * b - c) (2 * c - b)), ‖j (Z r)‖ ≤ K := by
      apply (ae_restrict_iff_subtype measurableSet_Ioo).2
      simpa only [Z, timeMeasure,
        PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.R2WorkConvolution.width_extension_value]
        using hK
    have hbound : ∀ᵐ r ∂volume, ‖(j ∘ Z) r‖ ≤ K := by
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hinner] with r hr
      by_cases h : r ∈ Ioo (2 * b - c) (2 * c - b)
      · exact hr h
      · simpa only [Function.comp_apply, Z, zeroExtend, dif_neg h, map_zero, norm_zero] using hK0
    rw [show j (f ε t) = timeSmoothing ε (j ∘ Z) t from
      map_timeSmoothing ε j hZi.locallyIntegrable t]
    exact norm_timeSmoothing_le ε hbound t
  obtain ⟨B, hB⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.mp
    ((memLp_exponent_top hH.aestronglyMeasurable).mp hH)
  have hBorig : ∀ᵐ t ∂timeMeasure b c, ‖j (z t)‖ ≤ (B : ℝ) := by
    filter_upwards [hB] with t ht
    exact_mod_cast ht
  have hHLp : Tendsto (fun ε => eLpNorm (fun t : Time b c => j (f ε t.val) - j (z t))
      p.q (timeMeasure b c)) l (𝓝 0) := by
    have hupper := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal ‖j‖) hVlim
      (Or.inr ENNReal.ofReal_ne_top)
    simp only [mul_zero] at hupper
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun _ => zero_le) fun ε => ?_
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      ((j.comp_memLp' (memLp_time_restriction (hf ε).continuous p.q)).sub
        (j.comp_memLp' hz)).aestronglyMeasurable _ p.q
    exact Eventually.of_forall fun t => by
      change ‖j (f ε t.val) - j (z t)‖ ≤ ‖j‖ * ‖f ε t.val - z t‖
      rw [← map_sub]
      exact j.le_opNorm _
  have hBdiff (ε : {ε : ℝ // 0 < ε}) :
      ∀ᵐ t ∂timeMeasure b c, ‖j (f ε t.val) - j (z t)‖ ≤ 2 * (B : ℝ) := by
    filter_upwards [hBorig] with t ht
    calc
      _ ≤ ‖j (f ε t.val)‖ + ‖j (z t)‖ := norm_sub_le _ _
      _ ≤ (B : ℝ) + B := add_le_add (hsmoothingBound B (hreflectBound B hBorig) ε t.val) ht
      _ = 2 * (B : ℝ) := (two_mul _).symm
  have hHlim := tendsto_time_L2_of_Lp_uniform_bound p
    (fun ε => (j.comp_memLp' (memLp_time_restriction (hf ε).continuous p.q)).sub (j.comp_memLp' hz))
    hBdiff hHLp
  exact ⟨hzR, hdR, hHR, hweakR, fun ε _ => hf ε, hdual, hVlim, hDlim, hHlim,
    fun K hK ε t _ => hsmoothingBound K hK ε t.val⟩

/-- The unique continuous representative satisfies the energy identity at every ordered
pair of closed-interval times. -/
theorem existsUnique_fullEnergyPath {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (j : V →L[ℝ] H) (hj : Function.Injective j) (hDense : DenseRange j)
    (p : Exponent) (b c : ℝ) (hbc : b < c) (z : Time b c → V) (d : Time b c → StrongDual ℝ V)
    (hz : MemLp z p.q (timeMeasure b c)) (hd : MemLp d p.dual.q (timeMeasure b c))
    (hH : MemLp (fun t => j (z t)) ∞ (timeMeasure b c))
    (hder : HasEnergyDerivative j (fun t => j (z t)) d) :
    ∃! U : C(ClosedTime b c, H),
      (fun t => j (z t)) =ᵐ[timeMeasure b c] (fun t => U (Time.toClosed t)) ∧
      ∀ s t : ClosedTime b c, s.val ≤ t.val →
        (1 / 2 : ℝ) * ‖U t‖ ^ 2 - (1 / 2 : ℝ) * ‖U s‖ ^ 2 =
          ∫ τ, d τ (z τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  obtain ⟨U, ⟨hAE, _, _, henergy, _⟩, _⟩ :=
    PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.existsUnique_energy_path
      j hj hDense hbc p hz hd hH hder
  refine ⟨U, ⟨hAE, henergy⟩, ?_⟩
  intro W hW
  exact PParabolic.FunctionSpaces.Internal.Evolution.closedTime_path_eq_of_ae_eq
    hbc W U (hW.1.symm.trans hAE)

end PParabolic.Coefficient.Internal
