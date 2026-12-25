/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import PParabolic.Boundary.Necessity.ForcedDifference
public import PParabolic.Equation.Weak.CarrierAdapters
public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.Equation.Weak.TraceFilter
public import PParabolic.Equation.Weak.TruncatedEnergyOpen
public import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.Balls
public import PParabolic.FunctionSpaces.Sobolev.SobolevZero
public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
public import PParabolic.GeneralReference.CapacityDatum
public import PParabolic.GeneralReference.Continuation
public import PParabolic.Regularity.Continuity.LocalSourceBounds

/-! Initial trace criteria and normalized bottom averages.-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology
open PParabolic.Equation.Internal.LocalEnergy.Weak

namespace PParabolic.Equation.Internal.LocalEnergy.Weak
/-- A strong zero initial trace gives a small normalized square integral of `u - v` on
short slabs.
-/
theorem eventually_normalized_lintegral_sq_sub_le_of_initialTrace {n : ℕ}
    {p : _root_.PParabolic.Exponent} {D : Set (_root_.PParabolic.Space n)} {b c : ℝ}
    (hbc : b < c) (u v : _root_.PParabolic.Space n × ℝ → ℝ)
    (Gu Gv : _root_.PParabolic.Space n × ℝ → _root_.PParabolic.HilbertVec n)
    (hu : _root_.PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b c u Gu)
    (hv : _root_.PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b c v Gv)
    (htrace : Tendsto (fun t : ℝ => eLpNorm (fun x => u (x,t)-v (x,t)) 2
      (volume.restrict D))
      (_root_.PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter b c) (𝓝 (0:ℝ≥0∞)))
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ δ in (𝓝[>] (0:ℝ)),
      ENNReal.ofReal (1/δ) *
        (∫⁻ y in D ×ˢ Ioo b (b+δ),
          ENNReal.ofReal ((u y-v y)^2)
            ∂_root_.PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c) ≤
          ENNReal.ofReal (η^2) := by
  let μx := volume.restrict D
  let μt := volume.restrict (Ioo b c)
  let μ := _root_.PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c
  let w : _root_.PParabolic.Space n × ℝ → ℝ := fun y => u y-v y
  let F : _root_.PParabolic.Space n × ℝ → ℝ≥0∞ := fun y => ‖w y‖ₑ ^ (2:ℕ)
  have hμ : μ = μx.prod μt := rfl
  have hwsm : AEStronglyMeasurable w μ := by
    dsimp [w, μ]
    exact hu.value_memLp.aestronglyMeasurable.sub hv.value_memLp.aestronglyMeasurable
  have hF : AEMeasurable F (μx.prod μt) := by
    rw [← hμ]
    exact hwsm.enorm.pow_const 2
  have hpoint (y : _root_.PParabolic.Space n × ℝ) :
      ENNReal.ofReal (w y ^ 2) = F y := by
    dsimp [F]
    calc
      ENNReal.ofReal (w y ^ 2) = ENNReal.ofReal (|w y| ^ 2) := by
        rw [← sq_abs]
      _ = ENNReal.ofReal |w y| ^ 2 := ENNReal.ofReal_pow (abs_nonneg _) 2
      _ = ‖w y‖ₑ ^ 2 := by rw [Real.enorm_eq_ofReal_abs]
  have hsmall : ∀ᶠ t in _root_.PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter b c,
      eLpNorm (fun x => w (x,t)) 2 μx ≤ ENNReal.ofReal η := by
    have hsmall' := ENNReal.tendsto_nhds_zero.mp htrace
      (ENNReal.ofReal η) (ENNReal.ofReal_pos.mpr hη)
    simpa [w, μx] using hsmall'
  obtain ⟨s, hs, hsbound⟩ := Filter.eventually_iff_exists_mem.mp hsmall
  change s ∈ 𝓝[Ioo b c] b ⊓ ae volume at hs
  obtain ⟨U, hU, A, hA, hsEq⟩ := Filter.mem_inf_iff.mp hs
  obtain ⟨V, hVnhds, hVU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hU
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hVnhds
  let δ₀ := min (r/2) ((c-b)/2)
  have hδ₀pos : 0 < δ₀ := lt_min (by linarith) (by linarith)
  have hδ₀r : δ₀ < r := by
    dsimp [δ₀]
    rw [min_lt_iff]
    left
    linarith
  have hδ₀c : δ₀ < c-b := by
    dsimp [δ₀]
    rw [min_lt_iff]
    right
    linarith
  have hlocal (δ : ℝ) (hδ : 0 < δ) (hδlt : δ < δ₀)
      (t : ℝ) (ht : t ∈ Ioo b (b+δ)) (htA : t ∈ A) :
      eLpNorm (fun x => w (x,t)) 2 μx ≤ ENNReal.ofReal η := by
    apply hsbound t
    rw [hsEq]
    constructor
    · apply hVU
      constructor
      · apply hball
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
        have htb : t-b < δ := by linarith [ht.2]
        exact htb.trans (hδlt.trans hδ₀r)
      · refine ⟨ht.1, ?_⟩
        have hδc : δ < c-b := hδlt.trans hδ₀c
        linarith [ht.2, hδc]
    · exact htA
  have haverageBound (δ : ℝ) (hδ : 0 < δ) (hδlt : δ < δ₀) :
      ENNReal.ofReal (1/δ) *
        (∫⁻ y in D ×ˢ Ioo b (b+δ), ENNReal.ofReal (w y ^ 2) ∂μ) ≤
        ENNReal.ofReal (η^2) := by
    let S := Ioo b (b+δ)
    have hSsubset : S ⊆ Ioo b c := by
      intro t ht
      exact ⟨ht.1, by linarith [ht.2, hδlt, hδ₀c]⟩
    have hμS : μt S = ENNReal.ofReal δ := by
      dsimp [S, μt]
      rw [Measure.restrict_apply measurableSet_Ioo]
      rw [Set.inter_eq_left.mpr hSsubset, Real.volume_Ioo]
      congr 1
      ring
    have hAae : ∀ᵐ t ∂μt, t ∈ A := by
      change ∀ᵐ t ∂volume.restrict (Ioo b c), t ∈ A
      exact ae_mono Measure.restrict_le_self hA
    have hpointwise (t : ℝ) (ht : t ∈ S) (htA : t ∈ A) :
        eLpNorm (fun x => w (x,t)) 2 μx ^ (2:ℕ) ≤ ENNReal.ofReal (η^2) := by
      have hnorm := hlocal δ hδ hδlt t ht htA
      have hpow := pow_le_pow_left' hnorm 2
      calc
        eLpNorm (fun x => w (x,t)) 2 μx ^ (2:ℕ) ≤ (ENNReal.ofReal η)^2 := hpow
        _ = ENNReal.ofReal (η^2) := (ENNReal.ofReal_pow hη.le 2).symm
    have hinner (t : ℝ) (ht : t ∈ S) (htA : t ∈ A) :
        (∫⁻ x, F (x,t) ∂μx) ≤ ENNReal.ofReal (η^2) := by
      have hwmeas := aestronglyMeasurable_of_eLpNorm_lt_top
        ((hlocal δ hδ hδlt t ht htA).trans_lt ENNReal.ofReal_lt_top)
      have hnormeq : eLpNorm (fun x => w (x,t)) 2 μx ^ (2:ℕ) =
          ∫⁻ x, ‖w (x,t)‖ₑ ^ (2:ℕ) ∂μx := by
        simpa using (MeasureTheory.eLpNorm_nnreal_pow_eq_lintegral
          (f := fun x => w (x,t)) (p := (2:ℝ≥0)) (by norm_num) hwmeas)
      calc
        (∫⁻ x, F (x,t) ∂μx) = ∫⁻ x, ‖w (x,t)‖ₑ ^ (2:ℕ) ∂μx := by
          apply lintegral_congr
          intro x
          rfl
        _ = eLpNorm (fun x => w (x,t)) 2 μx ^ (2:ℕ) := hnormeq.symm
        _ ≤ ENNReal.ofReal (η^2) := hpointwise t ht htA
    have hinnerSet (t : ℝ) (ht : t ∈ S) (htA : t ∈ A) :
        (∫⁻ x in D, F (x,t) ∂μx) ≤ ENNReal.ofReal (η^2) :=
      (setLIntegral_le_lintegral D _).trans (hinner t ht htA)
    have hFrestrict : AEMeasurable F ((μx.prod μt).restrict (D ×ˢ S)) := hF.restrict
    have hTonelli := MeasureTheory.setLIntegral_prod_symm F hFrestrict
    have hset :
        (∫⁻ y in D ×ˢ S, ENNReal.ofReal (w y ^ 2) ∂(μx.prod μt)) =
          ∫⁻ t in S, ∫⁻ x in D, F (x,t) ∂μx ∂μt := by
      calc
        (∫⁻ y in D ×ˢ S, ENNReal.ofReal (w y ^ 2) ∂(μx.prod μt)) =
            ∫⁻ y in D ×ˢ S, F y ∂(μx.prod μt) := by
              apply lintegral_congr_ae
              filter_upwards with y
              exact hpoint y
        _ = ∫⁻ t in S, ∫⁻ x in D, F (x,t) ∂μx ∂μt := hTonelli
    have hsetBound :
        (∫⁻ y in D ×ˢ S, F y ∂(μx.prod μt)) ≤ ENNReal.ofReal (η^2) * ENNReal.ofReal δ := by
      calc
        (∫⁻ y in D ×ˢ S, F y ∂(μx.prod μt)) =
            ∫⁻ t in S, ∫⁻ x in D, F (x,t) ∂μx ∂μt := by rw [hTonelli]
        _ ≤ ∫⁻ t in S, ENNReal.ofReal (η^2) ∂μt := by
          apply setLIntegral_mono_ae (measurable_const.aemeasurable)
          filter_upwards [hAae] with t htA
          intro ht
          exact hinnerSet t ht htA
        _ = ENNReal.ofReal (η^2) * ENNReal.ofReal δ := by rw [setLIntegral_const, hμS]
    have hsourceBound :
        (∫⁻ y in D ×ˢ S, ENNReal.ofReal (w y ^ 2) ∂μ) ≤
          ENNReal.ofReal (η^2) * ENNReal.ofReal δ := by
      rw [hμ]
      calc
        (∫⁻ y in D ×ˢ S, ENNReal.ofReal (w y ^ 2) ∂(μx.prod μt)) =
            ∫⁻ y in D ×ˢ S, F y ∂(μx.prod μt) := by
              apply lintegral_congr_ae
              filter_upwards with y
              exact hpoint y
        _ ≤ ENNReal.ofReal (η^2) * ENNReal.ofReal δ := hsetBound
    calc
      ENNReal.ofReal (1/δ) *
          (∫⁻ y in D ×ˢ Ioo b (b+δ), ENNReal.ofReal (w y ^ 2) ∂μ) ≤
        ENNReal.ofReal (1/δ) *
          (ENNReal.ofReal (η^2) * ENNReal.ofReal δ) := by
            rw [show Ioo b (b+δ) = S by rfl]
            exact mul_le_mul_of_nonneg_left hsourceBound
              (show 0 ≤ ENNReal.ofReal (1/δ) from bot_le)
      _ = ENNReal.ofReal (η^2) := by
        rw [← ENNReal.ofReal_mul (sq_nonneg η),
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1/δ)]
        congr 1
        field_simp
  filter_upwards [Ioo_mem_nhdsGT hδ₀pos] with δ hδ
  exact haverageBound δ hδ.1 hδ.2
end PParabolic.Equation.Internal.LocalEnergy.Weak

namespace PParabolic.Equation.Weak
/-- On a finite measure space, convergence to zero in `L²` implies convergence of the
`L¹` integral.
-/
theorem tendsto_integral_abs_of_l2_initial_trace {X : Type*}
    [MeasurableSpace X] {μ : Measure X} (hμ : IsFiniteMeasure μ) {l : Filter ℝ}
    {f : ℝ → X → ℝ}
    (hmeas : ∀ᶠ t in l, AEStronglyMeasurable (f t) μ)
    (hL2 : Tendsto (fun t => eLpNorm (f t) 2 μ) l (𝓝 0)) :
    Tendsto (fun t => ∫ x, |f t x| ∂μ) l (𝓝 0) := by
  classical
  have hbound : ∀ᶠ t in l,
      eLpNorm (f t) 1 μ ≤ eLpNorm (f t) 2 μ * (μ Set.univ)^(1/2:ℝ) := by
    filter_upwards [hmeas] with t ht
    have hh := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (μ := μ) (by norm_num : (1:ℝ≥0∞) ≤ 2) ht
    have hpowers : (1:ℝ)/ENNReal.toReal 1 - 1/ENNReal.toReal 2 = (1:ℝ)/2 := by
      norm_num
    rw [hpowers] at hh
    exact hh
  have hfactor : (μ Set.univ)^(1/2:ℝ) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) hμ.measure_univ_lt_top.ne
  have hupper : Tendsto (fun t => eLpNorm (f t) 2 μ *
      (μ Set.univ)^(1/2:ℝ)) l (𝓝 (0:ℝ≥0∞)) := by
    simpa only [zero_mul] using ENNReal.Tendsto.mul_const hL2 (Or.inr hfactor)
  let g : ℝ → ℝ≥0∞ := fun t =>
    if ht : AEStronglyMeasurable (f t) μ then eLpNorm (f t) 1 μ else 0
  have hg (t : ℝ) : 0 ≤ g t ∧
      g t ≤ eLpNorm (f t) 2 μ * (μ Set.univ)^(1/2:ℝ) := by
    by_cases ht : AEStronglyMeasurable (f t) μ
    · have hh := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
        (μ := μ) (by norm_num : (1:ℝ≥0∞) ≤ 2) ht
      have hpowers : (1:ℝ)/ENNReal.toReal 1 - 1/ENNReal.toReal 2 = (1:ℝ)/2 := by
        norm_num
      rw [hpowers] at hh
      simp only [g, dif_pos ht]
      exact ⟨by positivity, hh⟩
    · simp only [g, dif_neg ht]
      exact ⟨by positivity, by positivity⟩
  have hGlim : Tendsto g l (𝓝 (0:ℝ≥0∞)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun t => (hg t).1) (fun t => (hg t).2)
  have heq : g =ᶠ[l] (fun t => eLpNorm (f t) 1 μ) := by
    filter_upwards [hmeas] with t ht
    simp only [g, dif_pos ht]
  have hL1 : Tendsto (fun t => eLpNorm (f t) 1 μ) l (𝓝 (0:ℝ≥0∞)) :=
    hGlim.congr' heq
  have hzero : AEStronglyMeasurable (fun _ : X => (0:ℝ)) μ := aestronglyMeasurable_const
  have hint := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hL1
  simp only [ENNReal.toReal_zero] at hint
  apply hint.congr'
  filter_upwards [hmeas] with t ht
  change (eLpNorm (f t) 1 μ).toReal = _
  rw [eLpNorm_one_eq_lintegral_eNorm ht]
  simpa only [Pi.sub_apply, sub_zero, Real.norm_eq_abs] using
    (integral_norm_eq_lintegral_enorm (ht.sub hzero)).symm
end PParabolic.Equation.Weak

namespace PParabolic.Equation.Internal.LocalEnergy.Weak
/-- For a raw weak supersolution, the essential initial `L²` deficit trace implies the
corresponding `L¹` integral trace on every bounded open subdomain.
-/
theorem tendsto_integral_deficit_of_initialTrace {n : ℕ} (p : Exponent)
    (A D : Set (Space n)) (hA : IsOpen A) (_hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (hDA : D ⊆ A)
    (b s S : ℝ) (_hsS : s < S) (v : Space n × ℝ → ℝ)
    (hv : IsWeakSupersolution p (spaceTimeCylinder A s S) v)
    (htrace : Tendsto (fun t => eLpNorm (fun x => max (b-v (x,t)) 0) 2
      (volume.restrict D)) (Equation.LocalEnergy.Weak.initialTraceFilter s S) (𝓝 0)) :
    Tendsto (fun t => ∫ x, max (b-v (x,t)) 0 ∂volume.restrict D)
      (Equation.LocalEnergy.Weak.initialTraceFilter s S) (𝓝 0) := by
  let Q := spaceTimeCylinder A s S
  let f : ℝ → Space n → ℝ := fun t x => max (b-v (x,t)) 0
  let μ : Measure (Space n) := volume.restrict D
  have hμfinite : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  have hQopen : IsOpen Q := hA.prod isOpen_Ioo
  obtain ⟨G, hraw⟩ :=
    (Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw
      p Q hQopen v).mp hv
  have hQD : D ×ˢ Ioo s S ⊆ Q := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    exact ⟨hDA hx, ht⟩
  have hjoint : AEStronglyMeasurable v
      (Equation.LocalEnergy.Weak.cylinderMeasure D s S) :=
    (IsWeakSupersolutionWith.Internal.source_cylinder_measurable
      (hu := hraw) hQD).1
  have hsections : ∀ᵐ t ∂volume.restrict (Ioo s S),
      AEStronglyMeasurable (fun x => v (x,t)) μ := hjoint.prodMk_right
  have hslice : ∀ᵐ t ∂volume.restrict (Ioo s S), AEStronglyMeasurable (f t) μ := by
    filter_upwards [hsections] with t ht
    exact ((aemeasurable_const.sub ht.aemeasurable).max aemeasurable_const).aestronglyMeasurable
  have hgoodAE : ∀ᵐ t ∂volume,
      t ∈ Ioo s S → AEStronglyMeasurable (f t) μ :=
    (ae_restrict_iff' measurableSet_Ioo).mp hslice
  have hnear : Ioo s S ∈ 𝓝[Ioo s S] s := self_mem_nhdsWithin
  have hmeas : ∀ᶠ t in Equation.LocalEnergy.Weak.initialTraceFilter s S,
      AEStronglyMeasurable (f t) μ := by
    change {t | AEStronglyMeasurable (f t) μ} ∈ 𝓝[Ioo s S] s ⊓ ae volume
    apply Filter.eventually_inf.mpr
    refine ⟨Ioo s S, hnear, {t | t ∈ Ioo s S → AEStronglyMeasurable (f t) μ},
      hgoodAE, ?_⟩
    intro t ht
    exact ht.2 ht.1
  have habs := _root_.PParabolic.Equation.Weak.tendsto_integral_abs_of_l2_initial_trace hμfinite hmeas htrace
  have habsEq :
      (fun t => ∫ x, |f t x| ∂μ) =
        (fun t => ∫ x, max (b-v (x,t)) 0 ∂volume.restrict D) := by
    funext t
    apply integral_congr_ae
    filter_upwards with x
    dsimp [f, μ]
    exact abs_of_nonneg (le_max_right _ _)
  simpa only [f, μ] using habs.congr'
    (Eventually.of_forall (fun t => congrFun habsEq t))
end PParabolic.Equation.Internal.LocalEnergy.Weak

namespace PParabolic.Equation.Internal.LocalEnergy.Weak
/-- An integrable nonnegative scalar function with zero initial trace has a
vanishing normalized average on the lower time collar.
-/
theorem tendsto_normalized_bottom_collar_of_initialTrace
    {s c S : ℝ} (hsc : s < c) (hcS : c < S) {F : ℝ → ℝ}
    (hF : Integrable F (volume.restrict (Ioo s c)))
    (hF0 : ∀ᵐ t ∂volume.restrict (Ioo s c), 0 ≤ F t)
    (hlim : Tendsto F (_root_.PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s S) (𝓝 0)) :
    Tendsto (fun δ : ℝ => δ⁻¹ *
      (∫ t in Ioo s (s+δ), F t ∂volume.restrict (Ioo s c)))
      (𝓝[>] 0) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he := Metric.tendsto_nhds.mp hlim (ε/2) (by linarith)
  have he' : ∀ᶠ t in _root_.PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s S, |F t| < ε/2 := by
    filter_upwards [he] with t ht
    simpa only [Real.dist_eq, sub_zero] using ht
  change ∀ᶠ t in 𝓝[Ioo s S] s ⊓ ae volume, |F t| < ε/2 at he'
  obtain ⟨A,hA,B,hB,hsmall⟩ := Filter.eventually_inf.mp he'
  obtain ⟨V,hV,hVA⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hA
  obtain ⟨d,hd,hdV⟩ := Metric.mem_nhds_iff.mp hV
  let e := min d (c-s)
  have hepos : 0 < e := lt_min hd (sub_pos.mpr hsc)
  filter_upwards [Ioo_mem_nhdsGT hepos] with δ hδ
  let J := Ioo s (s+δ)
  have hδc : s+δ < c := by
    have h := hδ.2.trans_le (min_le_right d (c-s))
    linarith
  have hJsub : J ⊆ Ioo s c := by
    intro t ht
    exact ⟨ht.1,ht.2.trans hδc⟩
  have hJmeas : MeasurableSet J := measurableSet_Ioo
  have hsmallJ : ∀ᵐ t ∂volume.restrict J, |F t| < ε/2 := by
    filter_upwards [ae_restrict_of_ae hB,ae_restrict_mem measurableSet_Ioo] with t htB ht
    apply hsmall t
    refine ⟨hVA ?_,htB⟩
    refine ⟨hdV ?_, ?_, ?_⟩
    · rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr ht.1)]
      have htd : t-s < δ := by linarith [ht.2]
      exact htd.trans (hδ.2.trans_le (min_le_left d (c-s)))
    · exact ht.1
    · exact ht.2.trans (hδc.trans hcS)
  have hnonnegJ : ∀ᵐ t ∂volume.restrict J, 0 ≤ F t := by
    have hF0' := (ae_restrict_iff' measurableSet_Ioo).mp hF0
    filter_upwards [ae_restrict_of_ae hF0',ae_restrict_mem measurableSet_Ioo] with t ht htJ
    exact ht (hJsub htJ)
  have hbounds : ∀ᵐ t ∂volume.restrict J, 0 ≤ F t ∧ F t ≤ ε/2 := by
    filter_upwards [hnonnegJ,hsmallJ] with t ht hn
    exact ⟨ht,by have := abs_lt.mp hn; linarith⟩
  let : IsFiniteMeasure (volume.restrict J) :=
    isFiniteMeasure_restrict.mpr (measure_Ioo_lt_top.ne)
  have hFJ : Integrable F (volume.restrict J) :=
    hF.mono_measure (Measure.restrict_mono hJsub le_rfl)
  have hconst : Integrable (fun _ : ℝ => ε/2) (volume.restrict J) := integrable_const (ε/2)
  have hupperAE : ∀ᵐ t ∂volume.restrict J, F t ≤ ε/2 := by
    filter_upwards [hbounds] with t ht
    exact ht.2
  have hmono : (∫ t, F t ∂volume.restrict J) ≤
      ∫ t, (fun _ : ℝ => ε/2) t ∂volume.restrict J :=
    integral_mono_ae hFJ hconst hupperAE
  have hmeasure : (volume.restrict J).real Set.univ = δ := by
    simp [J,hδ.1.le]
  have hconstInt : (∫ t, (fun _ : ℝ => ε/2) t ∂volume.restrict J) = (ε/2)*δ := by
    rw [integral_const,smul_eq_mul,hmeasure]
    ring
  have hset : (∫ t in J, F t ∂volume.restrict (Ioo s c)) =
      ∫ t, F t ∂volume.restrict J := by
    have hμ : (volume.restrict (Ioo s c)).restrict J = volume.restrict J := by
      rw [Measure.restrict_restrict hJmeas,Set.inter_eq_left.mpr hJsub]
    change (∫ t, F t ∂(volume.restrict (Ioo s c)).restrict J) = _
    rw [hμ]
  have hfinal : δ⁻¹ * (∫ t in J, F t ∂volume.restrict (Ioo s c)) ≤ ε/2 := by
    calc
      _ = δ⁻¹ * (∫ t, F t ∂volume.restrict J) := by rw [hset]
      _ ≤ δ⁻¹ * ((ε/2)*δ) := mul_le_mul_of_nonneg_left
        (hmono.trans_eq hconstInt) (inv_nonneg.mpr hδ.1.le)
      _ = ε/2 := by field_simp [ne_of_gt hδ.1]
  have hcollarNonneg : 0 ≤ (∫ t in J, F t ∂volume.restrict (Ioo s c)) := by
    rw [hset]
    exact integral_nonneg_of_ae hnonnegJ
  have havg0 : 0 ≤ δ⁻¹ *
      (∫ t in Ioo s (s+δ), F t ∂volume.restrict (Ioo s c)) :=
    mul_nonneg (inv_nonneg.mpr hδ.1.le) hcollarNonneg
  have hdist : dist (δ⁻¹ *
      (∫ t in Ioo s (s+δ), F t ∂volume.restrict (Ioo s c))) 0 < ε := by
    rw [Real.dist_eq,sub_zero,abs_of_nonneg havg0]
    linarith
  exact hdist
end PParabolic.Equation.Internal.LocalEnergy.Weak

namespace PParabolic.Equation.Internal.LocalEnergy.Weak
/-- Shortening the upper endpoint above `s` leaves the initial trace filter at `s`
unchanged.
-/
theorem initialTraceFilter_eq_of_shortened {s S1 S : ℝ}
    (hs1 : s < S1) (hS1 : S1 ≤ S) :
    _root_.PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s S1 =
      _root_.PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s S := by
  change (𝓝[Ioo s S1] s ⊓ ae volume) = (𝓝[Ioo s S] s ⊓ ae volume)
  congr 1
  rw [nhdsWithin_eq_iff_eventuallyEqSet]
  filter_upwards [Iio_mem_nhds hs1] with t ht
  change (s < t ∧ t < S1) ↔ (s < t ∧ t < S)
  constructor
  · rintro ⟨hst, htS1'⟩
    exact ⟨hst, lt_of_lt_of_le htS1' hS1⟩
  · rintro ⟨hst, htS⟩
    exact ⟨hst, ht⟩
end PParabolic.Equation.Internal.LocalEnergy.Weak

namespace PParabolic.Equation.Weak
/-- A strong zero initial trace forces the normalized square average on short slabs to
vanish.
-/
theorem tendsto_initial_square_average_zero_of_strong_zero_trace {n : ℕ}
    (d : GeneralReference.CapacityDatum n) (u : Space n × ℝ → ℝ)
    (_hmeas : AEStronglyMeasurable u
      (volume.restrict (GeneralReference.continuation d.domain d.bottom)))
    (_hbound : ∀ z : GeneralReference.continuation d.domain d.bottom,
      0 ≤ u z.val ∧ u z.val ≤ d.height)
    (htrace : Tendsto
      (fun t : ℝ => eLpNorm (fun x : Space n => u (x, t)) 2
        (FunctionSpaces.spatialMeasure d.domain.carrier))
      (Equation.LocalEnergy.Weak.initialTraceFilter d.bottom d.top) (𝓝 0)) :
    Tendsto
      (fun δ : ℝ => (ENNReal.ofReal δ)⁻¹ *
        ∫⁻ t in Ioo d.bottom (d.bottom + δ),
          ∫⁻ x in d.domain.carrier, ENNReal.ofReal ((u (x, t)) ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ≥0∞)) := by
  let F : ℝ → ℝ≥0∞ := fun t =>
    eLpNorm (fun x : Space n => u (x, t)) 2
      (FunctionSpaces.spatialMeasure d.domain.carrier)
  have hnormsq (t : ℝ) (ht : F t < ∞) :
      (∫⁻ x in d.domain.carrier, ENNReal.ofReal ((u (x, t)) ^ 2)) =
        eLpNorm (fun x : Space n => u (x, t)) 2
          (FunctionSpaces.spatialMeasure d.domain.carrier) ^ (2 : ℕ) := by
    calc
      (∫⁻ x in d.domain.carrier, ENNReal.ofReal ((u (x, t)) ^ 2)) =
          ∫⁻ x, ‖u (x, t)‖ₑ ^ (2 : ℝ)
            ∂FunctionSpaces.spatialMeasure d.domain.carrier := by
              apply lintegral_congr
              intro x
              rw [Real.enorm_eq_ofReal_abs]
              have habs : |u (x, t)| ^ (2 : ℕ) = (u (x, t)) ^ 2 := by simp
              rw [← habs, ENNReal.ofReal_pow (abs_nonneg _) 2]
              norm_num [ENNReal.rpow_natCast]
      _ = eLpNorm (fun x : Space n => u (x, t)) 2
            (FunctionSpaces.spatialMeasure d.domain.carrier) ^ (2 : ℕ) := by
              symm
              rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal
                (by norm_num : (2 : ℝ≥0∞) ≠ 0)
                (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
                (aestronglyMeasurable_of_eLpNorm_lt_top ht)]
              rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
              norm_num
  have hbt : d.bottom < d.top := d.bottom_lt_top
  apply ENNReal.tendsto_nhds_zero.2
  intro ε hε
  let η : ℝ≥0∞ := min ε 1
  have hηpos : 0 < η := lt_min hε zero_lt_one
  have hηle : η ≤ 1 := min_le_right ε 1
  have hηε : η ^ (2 : ℕ) ≤ ε := by
    calc
      η ^ (2 : ℕ) = η * η := by rw [pow_two]
      _ ≤ 1 * η := mul_le_mul_left hηle η
      _ = η := one_mul η
      _ ≤ ε := min_le_left ε 1
  have hsmall : ∀ᶠ t in
      Equation.LocalEnergy.Weak.initialTraceFilter d.bottom d.top, F t ≤ η := by
    exact ENNReal.tendsto_nhds_zero.1 htrace η hηpos
  change ∀ᶠ t in nhdsWithin d.bottom (Ioo d.bottom d.top) ⊓ ae volume,
    F t ≤ η at hsmall
  obtain ⟨s, hs, N, hN, hsmall⟩ := eventually_inf.mp hsmall
  obtain ⟨V, hV, hVs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hs
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hV
  let ρ : ℝ := min (r / 2) (d.top - d.bottom)
  have hρ : 0 < ρ := lt_min (by linarith) (by linarith)
  have htimeBound (δ : ℝ) (hδ : 0 < δ) (hδρ : δ < ρ) :
      ∀ᵐ t ∂volume.restrict (Ioo d.bottom (d.bottom + δ)), F t ≤ η := by
    have hδr : δ < r := by
      have hρr : ρ ≤ r / 2 := min_le_left _ _
      linarith
    have hδtop : δ < d.top - d.bottom := by
      have hρtop : ρ ≤ d.top - d.bottom := min_le_right _ _
      linarith
    have hN' : ∀ᵐ t ∂volume.restrict (Ioo d.bottom (d.bottom + δ)), t ∈ N :=
      ae_restrict_of_ae hN
    filter_upwards [hN', ae_restrict_mem measurableSet_Ioo] with t htN htI
    apply hsmall t
    constructor
    · apply hVs
      constructor
      · apply hball
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith [htI.1])]
        linarith [htI.2]
      · exact ⟨htI.1, by linarith [htI.2, hδtop]⟩
    · exact htN
  have haverageBound (δ : ℝ) (hδ : 0 < δ) (hδρ : δ < ρ) :
      (ENNReal.ofReal δ)⁻¹ *
        ∫⁻ t in Ioo d.bottom (d.bottom + δ),
          ∫⁻ x in d.domain.carrier, ENNReal.ofReal ((u (x, t)) ^ 2) ≤
        η ^ (2 : ℕ) := by
    have houter :
        ∫⁻ t in Ioo d.bottom (d.bottom + δ),
          ∫⁻ x in d.domain.carrier, ENNReal.ofReal ((u (x, t)) ^ 2) ≤
          η ^ (2 : ℕ) * ENNReal.ofReal δ := by
      calc
        ∫⁻ t in Ioo d.bottom (d.bottom + δ),
            ∫⁻ x in d.domain.carrier, ENNReal.ofReal ((u (x, t)) ^ 2)
            ≤ ∫⁻ t in Ioo d.bottom (d.bottom + δ), η ^ (2 : ℕ) := by
              apply lintegral_mono_ae
              filter_upwards [htimeBound δ hδ hδρ] with t ht
              rw [hnormsq t (ht.trans_lt (hηle.trans_lt ENNReal.one_lt_top))]
              gcongr
        _ = η ^ (2 : ℕ) * ENNReal.ofReal δ := by
          simp [lintegral_const, Real.volume_Ioo]
    have hδne : ENNReal.ofReal δ ≠ 0 :=
      (ne_of_gt (ENNReal.ofReal_pos.mpr hδ))
    have hcancel : (ENNReal.ofReal δ)⁻¹ * ENNReal.ofReal δ = 1 :=
      ENNReal.inv_mul_cancel hδne ENNReal.ofReal_ne_top
    calc
      (ENNReal.ofReal δ)⁻¹ * _ ≤
          (ENNReal.ofReal δ)⁻¹ *
            (η ^ (2 : ℕ) * ENNReal.ofReal δ) := by
              calc
                (ENNReal.ofReal δ)⁻¹ * _ = _ * (ENNReal.ofReal δ)⁻¹ := mul_comm _ _
                _ ≤ (η ^ (2 : ℕ) * ENNReal.ofReal δ) * (ENNReal.ofReal δ)⁻¹ :=
                  mul_le_mul_left houter _
                _ = (ENNReal.ofReal δ)⁻¹ *
                    (η ^ (2 : ℕ) * ENNReal.ofReal δ) := mul_comm _ _
      _ = η ^ (2 : ℕ) := by
        calc
          (ENNReal.ofReal δ)⁻¹ *
              (η ^ (2 : ℕ) * ENNReal.ofReal δ) =
              η ^ (2 : ℕ) * ((ENNReal.ofReal δ)⁻¹ * ENNReal.ofReal δ) := by ac_rfl
          _ = η ^ (2 : ℕ) := by rw [hcancel, mul_one]
  have hδlt : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), δ < ρ := by
    exact (show ∀ᶠ δ : ℝ in 𝓝 (0 : ℝ), δ < ρ from Iio_mem_nhds hρ).filter_mono
      nhdsWithin_le_nhds
  have hδpos : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), 0 < δ := by
    simpa using (eventually_mem_nhdsWithin : ∀ᶠ δ : ℝ in 𝓝[Ioi (0 : ℝ)] 0,
      δ ∈ Ioi (0 : ℝ))
  filter_upwards [hδlt, hδpos] with δ hδρ hδ
  exact (haverageBound δ hδ hδρ).trans hηε
end PParabolic.Equation.Weak
