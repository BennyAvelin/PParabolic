/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.Comparison.MonotoneTimeShiftComparison
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

public section
noncomputable section
namespace Wiener.Comparison
open Set MeasureTheory Filter Wiener
open LocalEnergy.Weak
open scoped Topology ENNReal


private theorem integral_add_zero_eus1 {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (f g : α → ℝ) (hg : Integrable g μ)
    (hzero : (∫ x, g x ∂μ) = 0) :
    (∫ x, f x + g x ∂μ) = ∫ x, f x ∂μ := by
  by_cases hf : Integrable f μ
  · rw [integral_add hf hg, hzero, add_zero]
  · rw [integral_undef ((integrable_add_iff_integrable_left' hg).not.mpr hf),
      integral_undef hf]

private theorem weakGradient_add_const_eus1 {n : ℕ} {D : Set (PParabolic.Space n)}
    {u : PParabolic.Space n → ℝ} {g : PParabolic.Space n → PParabolic.Space n}
    (h : PParabolic.FunctionSpaces.HasWeakGradientOn D u g) (k : ℝ) :
    PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => u x + k) g := by
  intro i φ hφ hc hs
  have hdcont : Continuous (fun x => fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i)) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdi : Integrable (fun x => k * fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i))
      (volume.restrict D) :=
    ((hdcont.integrable_of_hasCompactSupport (μ := volume)
      (hc.fderiv_apply ℝ (PParabolic.FunctionSpaces.Internal.basisVec i))).mono_measure Measure.restrict_le_self).const_mul k
  have hzero : (∫ x in D, k * fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i)) = 0 := by
    simpa only [zero_mul, integral_zero, neg_zero] using
      PParabolic.Equation.Internal.LocalEnergy.Weak.weakGradient_const D k i φ hφ hc hs
  simp_rw [add_mul]
  rw [integral_add_zero_eus1 _ _ hdi hzero]
  exact h i φ hφ hc hs

private theorem hasEnergyOn_add_time_eus1 {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {b c : ℝ} {u : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b c u G)
    (hcyl : IsCompact (closure (PParabolic.spaceTimeCylinder D b c)))
    (a : ℝ → ℝ) (ha : ContDiff ℝ 1 a) :
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b c (fun z => u z + a z.2) G := by
  let K := closure (PParabolic.spaceTimeCylinder D b c)
  let : IsFiniteMeasure ((volume : Measure (PParabolic.Space n × ℝ)).restrict K) :=
    isFiniteMeasure_restrict.mpr hcyl.measure_lt_top.ne
  obtain ⟨C, hC⟩ := hcyl.exists_bound_of_continuousOn
    ((ha.continuous.comp continuous_snd).continuousOn)
  have hA : MemLp (fun z : PParabolic.Space n × ℝ => a z.2) p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c) := by
    have hAK : MemLp (fun z : PParabolic.Space n × ℝ => a z.2) p.q
        ((volume : Measure (PParabolic.Space n × ℝ)).restrict K) := by
      apply MemLp.of_bound ((ha.continuous.comp continuous_snd).aestronglyMeasurable) C
      filter_upwards [ae_restrict_mem hcyl.isClosed.measurableSet] with z hz
      exact hC z hz
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hAK.mono_measure (Measure.restrict_mono subset_closure le_rfl)
  refine ⟨h.value_memLp.add hA, h.gradient_memLp, ?_⟩
  filter_upwards [h.weakGradient] with t ht
  exact weakGradient_add_const_eus1 ht (a t)

private theorem rawEnergyOnOpen_add_time_eus1 {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G)
    (a : ℝ → ℝ) (ha : ContDiff ℝ 1 a) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U (fun z => u z + a z.2) G := by
  refine ⟨h.1.add ((ha.continuous.comp continuous_snd).aestronglyMeasurable),
    h.2.1, ?_⟩
  intro D hD hcD b c hbc hsub
  have hclosure : closure (PParabolic.spaceTimeCylinder D b c) = closure D ×ˢ Icc b c := by
    rw [PParabolic.spaceTimeCylinder, closure_prod_eq, closure_Ioo hbc.ne]
  have hcyl : IsCompact (closure (PParabolic.spaceTimeCylinder D b c)) := by
    rw [hclosure]
    exact hcD.prod isCompact_Icc
  exact hasEnergyOn_add_time_eus1 (h.2.2 D hD hcD b c hbc hsub) hcyl a ha

private theorem deriv_nonneg_of_monotone_eus1 {a : ℝ → ℝ}
    (_ha : ContDiff ℝ (⊤ : ℕ∞) a) (hmono : Monotone a) (t : ℝ) :
    0 ≤ deriv a t := by
  exact hmono.deriv_nonneg (x := t)

private theorem integral_time_correction_nonneg_eus1 {n : ℕ}
    {D : Set (PParabolic.Space n)} {b c : ℝ} (a : ℝ → ℝ)
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hmono : Monotone a)
    (φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b c)) (hφ : ∀ z, 0 ≤ φ.val z) :
    0 ≤ ∫ z, deriv a z.2 * φ.val z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c := by
  exact integral_nonneg (fun z => mul_nonneg
    (deriv_nonneg_of_monotone_eus1 ha hmono z.2) (hφ z))

private theorem testTimeDerivative_timeMul_eus1 {n : ℕ} {a : ℝ → ℝ}
    {f : PParabolic.Space n × ℝ → ℝ} (ha : ContDiff ℝ 1 a)
    (hf : ContDiff ℝ 1 f) (z : PParabolic.Space n × ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => a y.2 * f y) z =
      deriv a z.2 * f z + a z.2 * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f z := by
  have hda : HasDerivAt a (deriv a z.2) z.2 :=
    (ha.differentiable (by simp)).differentiableAt.hasDerivAt
  have hdf := PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.hasDerivAt_timeSection
    hf z.1 z.2
  have hprod := (hda.mul hdf).deriv
  have hq := PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.hasDerivAt_timeSection
    ((ha.comp contDiff_snd).mul hf) z.1 z.2
  have hqDeriv : deriv (fun r => a r * f (z.1, r)) z.2 =
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => a y.2 * f y) z := by
    simpa only [Function.comp_apply] using hq.deriv
  rw [← hqDeriv]
  exact hprod

private theorem integral_time_correction_identity_eus1 {n : ℕ}
    {D : Set (PParabolic.Space n)} {b c : ℝ} (a : ℝ → ℝ)
    (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b c)) :
    (∫ z, -(a z.2 * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z)
      ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c) =
      ∫ z, deriv a z.2 * φ.val z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c := by
  have hidx : (1 : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤)
  let a1 : ContDiff ℝ 1 a := ha.of_le hidx
  let φ1 : ContDiff ℝ 1 φ.val := φ.property.1.of_le hidx
  let q : PParabolic.Space n × ℝ → ℝ := fun z => a z.2 * φ.val z
  have hq : ContDiff ℝ 1 q := (a1.comp contDiff_snd).mul φ1
  have hcq : HasCompactSupport q := by
    change HasCompactSupport (fun z => a z.2 * φ.val z)
    exact φ.property.2.1.mul_left
  have hDeriv (z : PParabolic.Space n × ℝ) :
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q z =
        deriv a z.2 * φ.val z + a z.2 *
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z := by
    exact testTimeDerivative_timeMul_eus1 a1 φ1 z
  have hzeroOut (z : PParabolic.Space n × ℝ) (hz : z ∉ PParabolic.spaceTimeCylinder D b c) :
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q z = 0 := by
    have hnot : z ∉ tsupport φ.val := fun hzφ =>
      hz (φ.property.2.2 hzφ)
    have hzeroφ : φ.val z = 0 := by
      by_contra hne
      have hmem : z ∈ Function.support φ.val := by
        simpa [Function.support] using hne
      exact hnot (subset_closure hmem)
    have hfd : fderiv ℝ φ.val z = 0 :=
      fderiv_of_notMem_tsupport ℝ hnot
    have hdt : PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z = 0 := by
      change fderiv ℝ φ.val z (0, 1) = 0
      rw [hfd]
      simp
    rw [hDeriv z, hzeroφ, hdt]
    ring
  have heqQ : (∫ z in PParabolic.spaceTimeCylinder D b c,
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q z ∂volume.prod volume) =
      ∫ z : PParabolic.Space n × ℝ, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q z
        ∂volume.prod volume := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    exact hzeroOut
  have hzeroRestricted : (∫ z, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q z
      ∂(volume.restrict D).prod volume) = 0 :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.integral_timeDerivative_eq_zero hq hcq D
  have hDmeasure : (volume.restrict D).prod volume =
      (volume.prod volume).restrict (D ×ˢ (Set.univ : Set ℝ)) := by
    rw [← Measure.prod_restrict]
    simp
  have hDset : (∫ z, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q z
      ∂(volume.restrict D).prod volume) =
      ∫ z in D ×ˢ (Set.univ : Set ℝ),
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q z ∂volume.prod volume := by
    rw [hDmeasure]
  have heqD : (∫ z in D ×ˢ (Set.univ : Set ℝ),
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q z ∂volume.prod volume) =
      ∫ z, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q z ∂volume.prod volume := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    apply hzeroOut z
    intro hzQ
    exact hz ⟨hzQ.1, Set.mem_univ _⟩
  have hzeroGlobal : (∫ z, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q z
      ∂volume.prod volume) = 0 := by
    calc
      _ = ∫ z in D ×ˢ (Set.univ : Set ℝ),
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q z ∂volume.prod volume := heqD.symm
      _ = ∫ z, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q z
          ∂(volume.restrict D).prod volume := hDset.symm
      _ = 0 := hzeroRestricted
  have hzero : (∫ z, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q z
      ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c) = 0 := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
    change (∫ z in PParabolic.spaceTimeCylinder D b c,
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q z ∂volume.prod volume) = 0
    rw [heqQ]
    exact hzeroGlobal
  let f₁ : PParabolic.Space n × ℝ → ℝ := fun z => deriv a z.2 * φ.val z
  let f₂ : PParabolic.Space n × ℝ → ℝ := fun z => a z.2 *
    PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z
  have hf₁cont : Continuous f₁ := by
    dsimp [f₁]
    exact ((a1.continuous_deriv le_rfl).comp continuous_snd).mul φ1.continuous
  have hf₂cont : Continuous f₂ := by
    dsimp [f₂]
    exact (a1.continuous.comp continuous_snd).mul
      (PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.continuous_timeDerivative φ1)
  have hc₁ : HasCompactSupport f₁ := by
    dsimp [f₁]
    exact φ.property.2.1.mul_left
  have hc₂ : HasCompactSupport f₂ := by
    dsimp [f₂]
    exact (φ.property.2.1.fderiv_apply ℝ (0, 1)).mul_left
  have hμle : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c ≤ volume := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
    exact Measure.restrict_le_self
  have hI₁ : Integrable f₁ (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c) :=
    (hf₁cont.integrable_of_hasCompactSupport hc₁).mono_measure hμle
  have hI₂ : Integrable f₂ (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c) :=
    (hf₂cont.integrable_of_hasCompactSupport hc₂).mono_measure hμle
  have hsplit : (∫ z, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q z
      ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c) =
      ∫ z, (f₁ z + f₂ z) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z => by
      simpa [f₁, f₂] using hDeriv z
  have hsum : (∫ z, f₁ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c) +
      ∫ z, f₂ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c = 0 := by
    rw [← integral_add hI₁ hI₂, ← hsplit]
    exact hzero
  calc
    (∫ z, -(f₂ z) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c) =
        -(∫ z, f₂ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c) := integral_neg f₂
    _ = ∫ z, f₁ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c := by linarith
    _ = ∫ z, deriv a z.2 * φ.val z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c := by
      rfl

private theorem superparabolic_congr_on_eus1 {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {v w : PParabolic.Space n × ℝ → EReal}
    (hv : PParabolic.IsSuperparabolic p U v) (he : EqOn v w U) : PParabolic.IsSuperparabolic p U w := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    apply LowerSemicontinuousWithinAt.congr_of_eventuallyEq (hv.1 z hz) hz
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact he hy
  · intro z hz
    rw [← he hz]
    exact hv.2.1 z hz
  · apply hv.2.2.1.trans
    apply closure_mono
    rintro z ⟨hz, hfin⟩
    exact ⟨hz, he hz ▸ hfin⟩
  · intro a b s t hab hst hcl h hcont hpara hbd z hz
    rw [← he (hcl (subset_closure hz))]
    apply hv.2.2.2 a b s t hab hst hcl h hcont hpara _ z hz
    intro y hy
    rw [he (hcl (PParabolic.Supersolutions.Internal.Comparison.comparisonBoundary_subset_closure_box a b s t hst hy))]
    exact hbd y hy

private theorem superparabolic_restrict_open_eus1 {n : ℕ} {p : PParabolic.Exponent}
    {U V : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → EReal}
    (hv : PParabolic.IsSuperparabolic p U v) (hV : IsOpen V) (hVU : V ⊆ U) :
    PParabolic.IsSuperparabolic p V v := by
  refine ⟨hv.1.mono hVU, fun z hz => hv.2.1 z (hVU hz), ?_, ?_⟩
  · intro z hz
    apply mem_closure_iff.mpr
    intro N hN hzN
    obtain ⟨y, hy⟩ := mem_closure_iff.mp (hv.2.2.1 (hVU hz))
      (N ∩ V) (hN.inter hV) ⟨hzN, hz⟩
    exact ⟨y, ⟨hy.1.1, ⟨hy.1.2, hy.2.2⟩⟩⟩
  · intro a b s t hab hst hbox h hcont hpara hbd z hz
    exact hv.2.2.2 a b s t hab hst (hbox.trans hVU) h hcont hpara hbd z hz

private theorem subparabolic_restrict_open_eus1 {n : ℕ} {p : PParabolic.Exponent}
    {U V : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → EReal}
    (hv : PParabolic.IsSubparabolic p U v) (hV : IsOpen V) (hVU : V ⊆ U) :
    PParabolic.IsSubparabolic p V v := by
  change PParabolic.IsSuperparabolic p U (fun z => -v z) at hv
  change PParabolic.IsSuperparabolic p V (fun z => -v z)
  exact superparabolic_restrict_open_eus1 hv hV hVU

private theorem raw_weak_solution_add_monotone_time_eus1 {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {b c : ℝ} (hD : IsOpen D)
    (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hmono : Monotone a)
    (h : PParabolic.Space n × ℝ → ℝ)
    (hh : PParabolic.IsPParabolic p (PParabolic.spaceTimeCylinder D b c) h) :
    PParabolic.IsWeakSupersolution p (PParabolic.spaceTimeCylinder D b c)
      (fun z => h z + a z.2) := by
  let U := PParabolic.spaceTimeCylinder D b c
  have hU : IsOpen U := hD.prod isOpen_Ioo
  rcases hh.2 with ⟨hLocal, G, hG, heq⟩
  have hRaw : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U h G :=
    PParabolic.Equation.Internal.Comparison.coherentGradient_hasRawEnergy hLocal.1 hG
  have hRawShift : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U
      (fun z => h z + a z.2) G := rawEnergyOnOpen_add_time_eus1 hRaw a
        (ha.of_le (by simp))
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c =
      (volume : Measure (PParabolic.Space n × ℝ)).restrict U := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
    rfl
  have hrawSuper : PParabolic.IsWeakSupersolutionWith p U
      (fun z => h z + a z.2) G := by
    refine ⟨hRawShift, ?_⟩
    intro φ hφ
    have hInt : Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p h G φ.val)
        (volume.restrict U) := hRaw.integrable_weakIntegrand hU φ
    have hCorrInt : Integrable
        (fun z => -(a z.2 * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z))
        (volume.restrict U) := by
      have hcont : Continuous (fun z =>
          -(a z.2 * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z)) :=
        ((ha.continuous.comp continuous_snd).mul
          (PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.continuous_timeDerivative
            (φ.property.1.of_le (by simp)))).neg
      have hcs : HasCompactSupport
          (fun z => -(a z.2 * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z)) :=
        (φ.property.2.1.fderiv_apply ℝ (0, 1)).mul_left.neg
      exact (hcont.integrable_of_hasCompactSupport hcs).mono_measure
        Measure.restrict_le_self
    have hIntegrand : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => h z + a z.2)
        G φ.val = fun z => PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p h G φ.val z +
          (-(a z.2 * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z)) := by
      funext z
      simp [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand]
      ring
    change 0 ≤ ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => h z + a z.2)
      G φ.val z ∂volume.restrict U
    rw [hIntegrand, integral_add hInt hCorrInt]
    have htime : 0 ≤ ∫ z, deriv a z.2 * φ.val z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c :=
      integral_time_correction_nonneg_eus1 a ha hmono φ hφ
    -- The weighted time integration by parts is discharged below.
    have hCorrection :
        (∫ z, -(a z.2 * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c) =
          ∫ z, deriv a z.2 * φ.val z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c := by
      exact integral_time_correction_identity_eus1 a ha φ
    have hHzero : (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p h G φ.val z
        ∂volume.restrict U) = 0 := heq φ
    have hCorrectionU := hCorrection
    rw [hμ] at hCorrectionU
    have htimeU : 0 ≤ ∫ z, deriv a z.2 * φ.val z ∂volume.restrict U := by
      rw [← hμ]
      exact htime
    rw [hHzero, hCorrectionU]
    simpa using htimeU
  exact (PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw p U hU
    (fun z => h z + a z.2)).mpr ⟨G, hrawSuper⟩

private theorem time_shift_actual_h_plus_a_eus3 {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (lo hi : PParabolic.Space n) (s t : ℝ)
    (_hlohi : ∀ i, lo i < hi i) (_hst : s < t)
    (h : PParabolic.Space n × ℝ → ℝ)
    (hcont : ContinuousOn h (closure (PParabolic.Analysis.Comparison.comparisonBox lo hi s t)))
    (hpara : PParabolic.IsPParabolic p (PParabolic.Analysis.Comparison.comparisonBox lo hi s t) h)
    (a : ℝ → ℝ)
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hmono : Monotone a) :
    ContinuousOn (fun z => h z + a z.2) (closure (PParabolic.Analysis.Comparison.comparisonBox lo hi s t)) ∧
    PParabolic.IsWeakSupersolution p (PParabolic.Analysis.Comparison.comparisonBox lo hi s t)
      (fun z => h z + a z.2) ∧
    PParabolic.IsSuperparabolic p (PParabolic.Analysis.Comparison.comparisonBox lo hi s t)
      (fun z => ((h z + a z.2 : ℝ) : EReal)) := by
  let D : Set (PParabolic.Space n) := PParabolic.Analysis.Comparison.spatialBox lo hi
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.comparisonBox lo hi s t
  let S : PParabolic.Space n × ℝ → ℝ := fun z => h z + a z.2
  let SE : PParabolic.Space n × ℝ → EReal := fun z => (S z : EReal)
  have hDopen : IsOpen D := PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi
  have hQopen : IsOpen Q := hDopen.prod isOpen_Ioo
  have hQeqC : Q = PParabolic.spaceTimeCylinder D s t := by
    ext z
    rfl
  have hhC : PParabolic.IsPParabolic p (PParabolic.spaceTimeCylinder D s t) h := by
    rw [← hQeqC]
    exact hpara
  have hWeakShiftC : PParabolic.IsWeakSupersolution p
      (PParabolic.spaceTimeCylinder D s t) S :=
    raw_weak_solution_add_monotone_time_eus1 hDopen a ha hmono h hhC
  have hWeakShift : PParabolic.IsWeakSupersolution p Q S := by
    rw [hQeqC]
    exact hWeakShiftC
  have hScont : ContinuousOn S (closure Q) := by
    dsimp [S]
    exact hcont.add ((ha.continuous.comp continuous_snd).continuousOn)
  have hSlower : ∀ z ∈ Q, ∃ V : Set (PParabolic.Space n × ℝ), V ∈ 𝓝 z ∧
      ∃ m : ℝ, ∀ᵐ y ∂(volume.restrict Q).restrict V, m ≤ S y := by
    intro z hz
    have hAt : ContinuousAt S z :=
      (hScont z (subset_closure hz)).continuousAt
        (mem_of_superset (hQopen.mem_nhds hz) subset_closure)
    let m : ℝ := S z - 1
    have hev : {y : PParabolic.Space n × ℝ | dist (S y) (S z) < 1} ∈ 𝓝 z := by
      have hnear := hAt.eventually (Metric.ball_mem_nhds (S z)
        (by norm_num : (0 : ℝ) < 1))
      exact hnear
    obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp hev
    refine ⟨Metric.ball z r, Metric.ball_mem_nhds z hr, m, ?_⟩
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with y hy
    have hynear : dist (S y) (S z) < 1 := hrsub hy
    have hyabs : |S y - S z| < 1 := by simpa only [Real.dist_eq] using hynear
    have hylower := (abs_lt.mp hyabs).1
    dsimp [m]
    linarith
  obtain ⟨r, hrrep, hrSuper⟩ :=
    PParabolic.Supersolutions.Internal.Comparison.weak_to_superparabolic_lsc_source hn p Q hQopen S hWeakShift hSlower
  have hrEq : EqOn r SE Q := by
    intro z hz
    have hAt : ContinuousAt S z :=
      (hScont z (subset_closure hz)).continuousAt
        (mem_of_superset (hQopen.mem_nhds hz) subset_closure)
    rw [hrrep ⟨z, hz⟩]
    exact PParabolic.Analysis.LocalEnergy.Singular.Lower.essLiminf_eq_of_continuousAt
      Q hQopen S ⟨z, hz⟩ hAt
  have hSSuper : PParabolic.IsSuperparabolic p Q SE :=
    superparabolic_congr_on_eus1 hrSuper hrEq
  exact ⟨hScont, hWeakShift, hSSuper⟩

private theorem weak_solution_negate_eus2 {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {f : PParabolic.Space n × ℝ → ℝ}
    (hf : PParabolic.IsWeakSolution p U f) :
    PParabolic.IsWeakSolution p U (fun z => -f z) := by
  rcases hf.2 with ⟨G, hG, heq⟩
  refine ⟨PParabolic.Equation.Internal.Comparison.localBochnerSobolev_neg hf.1, -G, PParabolic.Equation.Internal.Comparison.coherentSpatialGradient_neg hG, ?_⟩
  intro φ
  have he : (fun y => PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => -f z)
      (fun z => -G z) φ.val y) =
      (fun y => -PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p f G φ.val y) := by
    funext y
    exact PParabolic.Equation.Internal.Comparison.weakIntegrand_neg_value_gradient p f G φ.val y
  change (∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => -f z)
      (fun z => -G z) φ.val y) = 0
  rw [he, integral_neg, heq φ, neg_zero]

private theorem pparabolic_negate_eus2 {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {f : PParabolic.Space n × ℝ → ℝ}
    (hf : PParabolic.IsPParabolic p U f) :
    PParabolic.IsPParabolic p U (fun z => -f z) :=
  ⟨hf.1.neg, weak_solution_negate_eus2 hf.2⟩

private theorem shift_neg_identity_eus2 (x : EReal) (c : ℝ) :
    -(x - (c : EReal)) = -x + (c : EReal) := by
  cases x <;> simp [sub_eq_add_neg, EReal.neg_add]

/-- Assuming `hv` is subparabolic and `ha`, `hmono` give a smooth monotone time
shift, the shifted function is subparabolic and satisfies the stated weak
supersolution, superparabolic, and box comparison conclusions. -/
theorem _root_.PParabolic.Dirichlet.Internal.Comparison.time_shift_subparabolic_parent_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (v : PParabolic.Space n × ℝ → EReal) (hv : PParabolic.IsSubparabolic p U v)
    (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hmono : Monotone a) :
    PParabolic.IsSubparabolic p U (fun z => v z - (a z.2 : EReal)) ∧
    (∀ t, 0 ≤ deriv a t) ∧
    (∀ lo hi : PParabolic.Space n, ∀ s t : ℝ, (∀ i, lo i < hi i) → s < t →
      closure (PParabolic.Analysis.Comparison.comparisonBox lo hi s t) ⊆ U →
      ∀ h : PParabolic.Space n × ℝ → ℝ,
        ContinuousOn h (closure (PParabolic.Analysis.Comparison.comparisonBox lo hi s t)) →
        PParabolic.IsPParabolic p (PParabolic.Analysis.Comparison.comparisonBox lo hi s t) h →
        (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi s t,
          v z - (a z.2 : EReal) ≤ (h z : EReal)) →
        ContinuousOn (fun z => h z + a z.2)
          (closure (PParabolic.Analysis.Comparison.comparisonBox lo hi s t)) ∧
        PParabolic.IsWeakSupersolution p (PParabolic.Analysis.Comparison.comparisonBox lo hi s t)
          (fun z => h z + a z.2) ∧
        PParabolic.IsSuperparabolic p (PParabolic.Analysis.Comparison.comparisonBox lo hi s t)
          (fun z => ((h z + a z.2 : ℝ) : EReal)) ∧
        (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Analysis.Comparison.comparisonBox lo hi s t) h G ∧
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Analysis.Comparison.comparisonBox lo hi s t)
            (fun z => h z + a z.2) G) ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder (PParabolic.Analysis.Comparison.spatialBox lo hi) s t),
          (∫ z, -(a z.2 * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z)
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.Analysis.Comparison.spatialBox lo hi) s t) =
          ∫ z, deriv a z.2 * φ.val z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.Analysis.Comparison.spatialBox lo hi) s t) ∧
        (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBox lo hi s t, z.2 < t →
          v z ≤ ((h z + a z.2 : ℝ) : EReal))) := by
  let aE : PParabolic.Space n × ℝ → EReal := fun z => (a z.2 : EReal)
  have hbase : PParabolic.IsSuperparabolic p U (fun z => -v z) := hv
  have hneg (z : PParabolic.Space n × ℝ) :
      -(v z - aE z) = -v z + aE z := by
    exact Wiener.Comparison.shift_neg_identity_eus2 (v z) (a z.2)
  have hreform : (fun z => -(v z - aE z)) = (fun z => -v z + aE z) :=
    funext hneg
  have hShift : PParabolic.IsSubparabolic p U (fun z => v z - aE z) := by
    change PParabolic.IsSuperparabolic p U (fun z => -(v z - aE z))
    rw [hreform]
    have haCont : ContinuousOn aE U := by
      exact (continuous_coe_real_ereal.comp (ha.continuous.comp continuous_snd)).continuousOn
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact hbase.1.add' haCont.lowerSemicontinuousOn fun z hz =>
        EReal.continuousAt_add
          (Or.inr (EReal.coe_ne_bot _))
          (Or.inr (EReal.coe_ne_top _))
    · intro z hz
      have hnotbot : -v z ≠ ⊥ := hbase.2.1 z hz
      have hcase : -v z + aE z ≠ ⊥ := by
        cases hx : -v z with
        | bot => exact (hnotbot hx).elim
        | coe r =>
            change (↑r + ↑(a z.2) : EReal) ≠ ⊥
            rw [← EReal.coe_add]
            exact EReal.coe_ne_bot _
        | top => simp [aE]
      exact hcase
    · apply hbase.2.2.1.trans
      apply closure_mono
      rintro z ⟨hz, hnotTop⟩
      refine ⟨hz, ?_⟩
      intro htop
      change -v z + aE z = ⊤ at htop
      cases hx : -v z with
      | bot =>
          rw [hx] at htop
          simp [aE] at htop
      | coe r =>
          rw [hx] at htop
          change (↑r + ↑(a z.2) : EReal) = ⊤ at htop
          rw [← EReal.coe_add] at htop
          exact (EReal.coe_ne_top (r + a z.2)) htop
      | top => exact (hnotTop hx).elim
    · intro lo hi s t hlohi hst hbox h hcont hpara hbd
      let H : PParabolic.Space n × ℝ → ℝ := fun z => -h z
      have hHcont : ContinuousOn H (closure (PParabolic.Analysis.Comparison.comparisonBox lo hi s t)) := by
        exact hcont.neg
      have hHpara : PParabolic.IsPParabolic p
          (PParabolic.Analysis.Comparison.comparisonBox lo hi s t) H := by
        exact Wiener.Comparison.pparabolic_negate_eus2 hpara
      have hbd' : ∀ y ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi s t,
          v y ≤ ((H y + a y.2 : ℝ) : EReal) := by
        intro y hy
        have hnegBd := EReal.neg_le_neg_iff.mpr (hbd y hy)
        have hshift : v y - (a y.2 : EReal) ≤ (H y : EReal) := by
          simpa only [← hneg y, neg_neg, EReal.coe_neg, H] using hnegBd
        have hadd : v y ≤ (H y : EReal) + (a y.2 : EReal) :=
          (EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot _))
            (Or.inl (EReal.coe_ne_top _))).mp hshift
        simpa only [EReal.coe_add] using hadd
      have hcmp := PParabolic.Dirichlet.Internal.Comparison.time_shift_e1_use_site_source hn p hp U hU v hv
        lo hi s t hlohi hst hbox H hHcont hHpara a ha hmono hbd'
      intro z hz
      have hinside : v z ≤ ((H z + a z.2 : ℝ) : EReal) := hcmp z hz hz.2.2
      have hadd : v z ≤ (H z : EReal) + (a z.2 : EReal) := by
        simpa only [EReal.coe_add] using hinside
      have hshift : v z - (a z.2 : EReal) ≤ (H z : EReal) :=
        (EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot _))
          (Or.inl (EReal.coe_ne_top _))).mpr hadd
      have hnegOrder : -(H z : EReal) ≤ -(v z - aE z) :=
        EReal.neg_le_neg_iff.mpr hshift
      simpa only [neg_neg, EReal.coe_neg, hneg z, H] using hnegOrder
  refine ⟨hShift, ?_, ?_⟩
  · intro t
    exact hmono.deriv_nonneg (x := t)
  · intro lo hi s t hlohi hst hbox h hcont hpara hbd
    have hData := Wiener.Comparison.time_shift_actual_h_plus_a_eus3 hn p lo hi s t hlohi hst
      h hcont hpara a ha hmono
    refine ⟨hData.1, hData.2.1, hData.2.2, ?_, ?_, ?_⟩
    · rcases hpara.2 with ⟨hLocal, G, hG, _heq⟩
      have hRaw : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p
          (PParabolic.Analysis.Comparison.comparisonBox lo hi s t) h G :=
        PParabolic.Equation.Internal.Comparison.coherentGradient_hasRawEnergy hLocal.1 hG
      have hidx : (1 : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞) :=
        WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤)
      have ha1 : ContDiff ℝ 1 a := ha.of_le hidx
      have hRawShift := Wiener.Comparison.rawEnergyOnOpen_add_time_eus1 hRaw a ha1
      have hGShift : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Analysis.Comparison.comparisonBox lo hi s t)
          (fun z => h z + a z.2) G := by
        refine ⟨hRawShift.2.1, ?_⟩
        intro D hD b c hbc hcyl hsub
        have hclosure : closure (PParabolic.spaceTimeCylinder D b c) = closure D ×ˢ Icc b c := by
          rw [PParabolic.spaceTimeCylinder, closure_prod_eq, closure_Ioo hbc.ne]
        rw [hclosure] at hcyl hsub
        have hDc : IsCompact (closure D) := by
          have hi := hcyl.image continuous_fst
          simpa only [fst_image_prod _ (nonempty_Icc.mpr hbc.le)] using hi
        exact hRawShift.2.2 D hD hDc b c hbc hsub
      exact ⟨G, hG, hGShift⟩
    · intro φ
      exact Wiener.Comparison.integral_time_correction_identity_eus1 a ha φ
    · intro z hz hzt
      have hbd' : ∀ y ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi s t,
          v y ≤ ((h y + a y.2 : ℝ) : EReal) := by
        intro y hy
        have hshift : v y - (a y.2 : EReal) ≤ (h y : EReal) := hbd y hy
        have hadd : v y ≤ (h y : EReal) + (a y.2 : EReal) :=
          (EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot _))
            (Or.inl (EReal.coe_ne_top _))).mp hshift
        simpa only [EReal.coe_add] using hadd
      exact PParabolic.Dirichlet.Internal.Comparison.time_shift_e1_use_site_source hn p hp U hU v hv
        lo hi s t hlohi hst hbox h hcont hpara a ha hmono hbd' z hz hzt
end Wiener.Comparison
