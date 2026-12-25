/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
public import PParabolic.Supersolutions.Continuation.GoodSlices
public import PParabolic.Supersolutions.Continuation.SeamPairings
import PParabolic.FunctionSpaces.Sobolev.ZeroTraceGraphGradientBound
public import PParabolic.Equation.Weak.Basic.Integrability
import PParabolic.Equation.Weak.ContinuousSubsolutionMaximum
import PParabolic.Analysis.SmoothApproximation.SpatialSectionsNorm

/-! Pasting source and homogeneous-ray data while preserving energy bounds.-/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace PParabolic.Supersolutions.Internal.Continuation


/-- The old zero-trace profile has spatial gradient equal to the source gradient
wherever its value represents the source function. This is the source-side
coordinate identification used in the literal profile paste.
-/
theorem continue_pasted_source_gradient_sections {n : ℕ}
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {b T : ℝ} (u : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T
      u G)
    (w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p hD)
    (hwval : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D]
        fun x => u (x,t)) :
    ∀ᵐ t ∂volume.restrict (Ioo b T),
      (fun x => (w t).val.snd x) =ᵐ[volume.restrict D] fun x => G (x,t) := by
  obtain ⟨z, hz, hzsec⟩ :=
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.exists_profile
      (h := hE) hD hDb
  filter_upwards [hwval, hzsec] with t hwt ⟨hzu, hzg⟩
  have hsobValue :
      (PParabolic.FunctionSpaces.ZeroTraceClass.toSobolev p hD (w t)).val.fst =
        (z t).val.fst := by
    apply Lp.ext
    exact hwt.trans hzu.symm
  have hsob : PParabolic.FunctionSpaces.ZeroTraceClass.toSobolev p hD (w t) = z t :=
    PParabolic.Sobolev.value_injective p hD hsobValue
  have hgradLp : (w t).val.snd = (z t).val.snd := by
    have h := congrArg (fun q : PParabolic.Sobolev p hD => q.val.snd) hsob
    change (w t).val.snd = (z t).val.snd at h
    exact h
  exact (Lp.ext_iff.mp hgradLp).trans hzg

private theorem pasted_slice_energy_eq_value {n : ℕ}
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    (u : PParabolic.Space n × ℝ → ℝ) (t : ℝ)
    (f : PParabolic.FunctionSpaces.ValueLp D.carrier)
    (hfu : (f : PParabolic.Space n → ℝ) =ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x => u (x,t)) :
    ENNReal.ofReal (‖f‖ ^ 2 / 2) =
      PParabolic.Supersolutions.Internal.Continuation.sliceEnergy D u t := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure D.carrier
  have hEq : (fun x => (u (x,t)) ^ 2) =ᵐ[μ] fun x => (f x) ^ 2 := by
    filter_upwards [hfu] with x hx
    rw [← hx]
  have hInt : Integrable (fun x => (u (x,t)) ^ 2) μ :=
    (integrable_congr hEq).2 (by
      have hEq' : (fun x => (f x) ^ 2) =ᵐ[μ] fun x => inner ℝ (f x) (f x) := by
        filter_upwards with x
        rw [real_inner_self_eq_norm_sq]
        simp [Real.norm_eq_abs]
      exact (integrable_congr hEq').2 (L2.integrable_inner f f))
  have hIntegral : (∫ x, (u (x,t)) ^ 2 ∂μ) = ‖f‖ ^ 2 := by
    calc
      _ = ∫ x, (f x) ^ 2 ∂μ := integral_congr_ae hEq
      _ = ∫ x, inner ℝ (f x) (f x) ∂μ := by
        apply integral_congr_ae
        filter_upwards with x
        rw [real_inner_self_eq_norm_sq]
        simp [Real.norm_eq_abs]
      _ = inner ℝ f f := (L2.inner_def f f).symm
      _ = ‖f‖ ^ 2 := real_inner_self_eq_norm_sq f
  have hLin : ENNReal.ofReal (∫ x, (u (x,t)) ^ 2 ∂μ) =
      ∫⁻ x, ENNReal.ofReal ((u (x,t)) ^ 2) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun _ => sq_nonneg _)
  rw [PParabolic.Supersolutions.Internal.Continuation.sliceEnergy]
  calc
    ENNReal.ofReal (‖f‖ ^ 2 / 2) =
        (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (∫ x, (u (x,t)) ^ 2 ∂μ) := by
      rw [hIntegral, ENNReal.ofReal_div_of_pos (by norm_num : 0 < (2 : ℝ))]
      norm_num [ENNReal.div_eq_inv_mul]
    _ = (1 / 2 : ℝ≥0∞) *
        ∫⁻ x, ENNReal.ofReal ((u (x,t)) ^ 2) ∂μ := by rw [hLin]

/-- The two seam pairings cancel for the literal pasted fields on each finite horizon.
The value and gradient switch at the same actual time `τ`.
-/
theorem continue_pasted_weak_test {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p)
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    {b T τ M : ℝ} (hbτ : b < τ) (hτT : τ < T) (hM : 0 ≤ M)
    (u : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hweak : PParabolic.IsWeakSupersolutionWith p
      (D.carrier ×ˢ Ioo b T) u G)
    (henergy : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn
      p D.carrier b T u G)
    (hbound : ∀ᵐ z ∂volume.restrict (D.carrier ×ˢ Ioo b T),
      0 ≤ u z ∧ u z ≤ M)
    (g : PParabolic.FunctionSpaces.ValueLp D.carrier)
    (hgslice : (g : PParabolic.Space n → ℝ) =ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x => u (x, τ))
    (hgBound : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
      0 ≤ g x ∧ g x ≤ M)
    (hmean : Tendsto
      (fun δ : ℝ => δ⁻¹ *
        ∫ t in Ioo τ (τ + δ),
          (∫ x, (u (x, t) - u (x, τ)) ^ 2
            ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier)
          ∂volume.restrict (Ioo b T))
      (𝓝[>] (0 : ℝ)) (𝓝 0))
    (ray : PParabolic.Supersolutions.Internal.Continuation.HomogeneousSeamRay
      hn p hp D τ M hM g hgBound) :
    ∀ S (_hτS : τ < S)
        (φ : PParabolic.Analysis.smoothTestSubmodule
          (PParabolic.spaceTimeCylinder D.carrier b S)),
        (∀ z, 0 ≤ φ.val z) →
        0 ≤ ∫ z,
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
            (fun z => if z.2 < τ then u z else ray.v z)
            (fun z => if z.2 < τ then G z else ray.K z) φ.val z
          ∂volume.restrict (D.carrier ×ˢ Ioo b S) := by
  classical
  intro S _hτS φ hφnonneg
  let P : Set (PParabolic.Space n × ℝ) := D.carrier ×ˢ Ioo b τ
  let F : Set (PParabolic.Space n × ℝ) := D.carrier ×ˢ Ioo τ S
  let Q : Set (PParabolic.Space n × ℝ) := D.carrier ×ˢ Ioo b S
  let U : PParabolic.Space n × ℝ → ℝ := fun z => if z.2 < τ then u z else ray.v z
  let H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n :=
    fun z => if z.2 < τ then G z else ray.K z
  let f : PParabolic.Space n × ℝ → ℝ :=
    PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U H φ.val
  let fPast : PParabolic.Space n × ℝ → ℝ :=
    PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val
  let fFuture : PParabolic.Space n × ℝ → ℝ :=
    PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p ray.v ray.K φ.val
  have hSeam := PParabolic.Supersolutions.Internal.Continuation.continue_seam_pairings hn p hp D hbτ hτT hM
    u G hweak henergy hbound g hgslice hgBound hmean ray S _hτS φ hφnonneg
  have hPmeasure :
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b τ =
        volume.restrict P := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
      Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hFmeasure :
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier τ S =
        volume.restrict F := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
      Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hPmeas : MeasurableSet P := D.geometry.1.measurableSet.prod measurableSet_Ioo
  have hFmeas : MeasurableSet F := D.geometry.1.measurableSet.prod measurableSet_Ioo
  have hQmeas : MeasurableSet Q := D.geometry.1.measurableSet.prod measurableSet_Ioo
  have hOldCylinder : P ⊆ D.carrier ×ˢ Ioo b T := by
    intro z hz
    rcases hz with ⟨hzD, hzb, hzt⟩
    exact ⟨hzD, hzb, hzt.trans hτT⟩
  have hOldCylinderMeasure :
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b T =
        volume.restrict (D.carrier ×ˢ Ioo b T) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
      Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hPastBoundary := hSeam.2.2.2.1
  have hFutureBoundary := hSeam.2.2.2.2
  have hPastAmbient :
      -(∫ x, (g : PParabolic.Space n → ℝ) x * φ.val (x, τ)
        ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier) ≤
        ∫ z in P, fPast z ∂volume := by
    have hPastBoundary' :
        -(∫ x, (g : PParabolic.Space n → ℝ) x * φ.val (x, τ)
          ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier) ≤
          ∫ z in P, fPast z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b T := by
      simpa only [P, fPast] using hPastBoundary
    rw [hOldCylinderMeasure, Measure.restrict_restrict hPmeas,
      Set.inter_eq_left.mpr hOldCylinder] at hPastBoundary'
    simpa only [fPast] using hPastBoundary'
  have hFutureAmbient :
      (∫ z in F, fFuture z ∂volume) =
        ∫ x, (g : PParabolic.Space n → ℝ) x * φ.val (x, τ)
          ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier := by
    simpa only [F, fFuture] using hFutureBoundary
  have hseamNull : volume (D.carrier ×ˢ ({τ} : Set ℝ)) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    simp
  have hnotSeam : ∀ᵐ z ∂volume, z ∉ D.carrier ×ˢ ({τ} : Set ℝ) := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using hseamNull
  have hunionAE : Set.union P F =ᵐ[volume] Q := by
    filter_upwards [hnotSeam] with z hzseam
    rcases z with ⟨x, t⟩
    change ((x, t) ∈ Set.union P F) ↔ ((x, t) ∈ Q)
    simp only [P, F, Q, Set.mem_prod, Set.mem_Ioo]
    constructor
    · rintro (⟨hx, hb, htτ⟩ | ⟨hx, hτt, htS⟩)
      · exact ⟨hx, hb, htτ.trans _hτS⟩
      · exact ⟨hx, hbτ.trans hτt, htS⟩
    · rintro ⟨hx, hbt, htS⟩
      have htne : t ≠ τ := by
        intro hteq
        apply hzseam
        exact ⟨hx, by simp [hteq]⟩
      rcases lt_or_gt_of_ne htne with hlt | hgt
      · exact Or.inl ⟨hx, hbt, hlt⟩
      · exact Or.inr ⟨hx, hgt, htS⟩
  have hIntP : Integrable f (volume.restrict P) := by
    have hOld := hPmeasure ▸ hSeam.1
    apply hOld.congr
    filter_upwards [ae_restrict_mem hPmeas] with z hz
    rcases hz with ⟨hzD, hzb, hzt⟩
    simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, f, U, H, if_pos hzt]
  have hIntF : Integrable f (volume.restrict F) := by
    have hFuture := hFmeasure ▸ hSeam.2.1
    apply hFuture.congr
    filter_upwards [ae_restrict_mem hFmeas] with z hz
    rcases hz with ⟨hzD, hzt, htS⟩
    simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, f, U, H,
      if_neg (not_lt.mpr hzt.le)]
  have hPpaste : ∫ z in P, f z ∂volume = ∫ z in P, fPast z ∂volume := by
    apply setIntegral_congr_fun hPmeas
    intro z hz
    rcases hz with ⟨hzD, hzb, hzt⟩
    simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, f, fPast, U, H,
      if_pos hzt]
  have hFpaste : ∫ z in F, f z ∂volume = ∫ z in F, fFuture z ∂volume := by
    apply setIntegral_congr_fun hFmeas
    intro z hz
    rcases hz with ⟨hzD, hzt, htS⟩
    simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, f, fFuture, U, H,
      if_neg (not_lt.mpr hzt.le)]
  have hsplit :
      (∫ z in Q, f z ∂volume) =
        (∫ z in P, f z ∂volume) + (∫ z in F, f z ∂volume) := by
    calc
      _ = ∫ z in Set.union P F, f z ∂volume := setIntegral_congr_set hunionAE.symm
      _ = (∫ z in P, f z ∂volume) + (∫ z in F, f z ∂volume) :=
        setIntegral_union (by
          rw [Set.disjoint_left]
          intro z hzP hzF
          rcases hzP with ⟨_, _, hzt⟩
          rcases hzF with ⟨_, hτt, _⟩
          exact (not_lt_of_ge hτt.le) hzt)
          hFmeas hIntP hIntF
  have hsum : 0 ≤ (∫ z in P, f z ∂volume) + (∫ z in F, f z ∂volume) := by
    rw [hPpaste, hFpaste, hFutureAmbient]
    linarith only [hPastAmbient]
  rw [show (∫ z, f z ∂volume.restrict Q) = ∫ z in Q, f z ∂volume from rfl,
    hsplit]
  exact hsum

/-- paste the source and homogeneous-ray zero-trace profiles at the same time as their
raw fields. The resulting one profile represents both literal coordinates.
-/
theorem continue_pasted_profile_sections {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p)
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    (hD : IsOpen D.carrier) (hDb : Bornology.IsBounded D.carrier)
    {b T τ M : ℝ} (hbτ : b < τ) (hτT : τ < T) (hM : 0 ≤ M)
    (u : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (henergy : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn
      p D.carrier b T u G)
    (w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p hD)
    (hw : MemLp w p.q (volume.restrict (Ioo b T)))
    (hwvalue : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x => u (x,t))
    (g : PParabolic.FunctionSpaces.ValueLp D.carrier)
    (hg : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
      0 ≤ g x ∧ g x ≤ M)
    (ray : PParabolic.Supersolutions.Internal.Continuation.HomogeneousSeamRay
      hn p hp D τ M hM g hg)
    (hwv : MemLp ray.wv p.q (volume.restrict (Ioi τ)))
    (hwvValue : ∀ᵐ t ∂volume.restrict (Ioi τ),
      ((ray.wv t).val.fst : PParabolic.Space n → ℝ) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x => ray.v (x,t)) :
    ∃ wτ : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p hD,
      (wτ = fun t => if t < τ then w t else ray.wv t) ∧
      MemLp wτ p.q (volume.restrict (Ioi b)) ∧
      (∀ᵐ t ∂volume.restrict (Ioi b),
        ((wτ t).val.fst : PParabolic.Space n → ℝ) =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x =>
            (if t < τ then u (x,t) else ray.v (x,t))) ∧
      (∀ᵐ t ∂volume.restrict (Ioi b),
        ((wτ t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x =>
            (if t < τ then G (x,t) else ray.K (x,t))) := by
  classical
  let μ : Measure ℝ := volume.restrict (Ioi b)
  let wτ : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p hD :=
    fun t => if t < τ then w t else ray.wv t
  let wPast : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p hD :=
    Set.indicator (Iio τ) w
  let wFuture : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p hD :=
    Set.indicator (Ioi τ) ray.wv
  let Uτ : PParabolic.Space n × ℝ → ℝ := fun z =>
    if z.2 < τ then u z else ray.v z
  let Hτ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
    if z.2 < τ then G z else ray.K z
  have hPastMeasure : μ.restrict (Iio τ) = volume.restrict (Ioo b τ) := by
    rw [show μ = volume.restrict (Ioi b) from rfl,
      Measure.restrict_restrict measurableSet_Iio]
    congr 1
    ext t
    change (t < τ ∧ b < t) ↔ (b < t ∧ t < τ)
    constructor
    · rintro ⟨htτ, hbt⟩
      exact ⟨hbt, htτ⟩
    · rintro ⟨hbt, htτ⟩
      exact ⟨htτ, hbt⟩
  have hFutureMeasure : μ.restrict (Ioi τ) = volume.restrict (Ioi τ) := by
    rw [show μ = volume.restrict (Ioi b) from rfl,
      Measure.restrict_restrict measurableSet_Ioi]
    congr 1
    ext t
    simp only [Set.mem_inter_iff, Set.mem_Ioi]
    constructor
    · rintro ⟨ht, _⟩
      exact ht
    · intro ht
      exact ⟨ht, hbτ.trans ht⟩
  have hPastSubset : Ioo b τ ⊆ Ioo b T := by
    intro t ht
    exact ⟨ht.1, ht.2.trans hτT⟩
  have hwPastRestricted : MemLp w p.q (μ.restrict (Iio τ)) := by
    rw [hPastMeasure]
    exact hw.mono_measure (Measure.restrict_mono_set volume hPastSubset)
  have hwpast : MemLp wPast p.q μ := by
    change MemLp (Set.indicator (Iio τ) w) p.q μ
    exact (memLp_indicator_iff_restrict (μ := μ) (p := p.q)
      (s := Iio τ) measurableSet_Iio.nullMeasurableSet).2 hwPastRestricted
  have hwFutureRestricted : MemLp ray.wv p.q (μ.restrict (Ioi τ)) := by
    rw [hFutureMeasure]
    exact hwv
  have hwfuture : MemLp wFuture p.q μ := by
    change MemLp (Set.indicator (Ioi τ) ray.wv) p.q μ
    exact (memLp_indicator_iff_restrict (μ := μ) (p := p.q)
      (s := Ioi τ) measurableSet_Ioi.nullMeasurableSet).2 hwFutureRestricted
  have hwSum : MemLp (wPast + wFuture) p.q μ := hwpast.add hwfuture
  have hseamNull : μ {τ} = 0 := by
    exact measure_singleton τ
  have hnotSeam : ∀ᵐ t ∂μ, t ≠ τ := by
    rw [ae_iff]
    simpa only [not_ne_iff, ofPred_eq_eq_singleton] using hseamNull
  have hprofileEq : wτ =ᵐ[μ] wPast + wFuture := by
    filter_upwards [hnotSeam] with t ht
    by_cases hlt : t < τ
    · have hnotFuture : ¬ t ∈ Ioi τ := not_lt.mpr hlt.le
      simp [wτ, wPast, wFuture, hlt, hnotFuture]
    · have hgt : τ < t := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm ht)
      have hnotPast : ¬ t ∈ Iio τ := hlt
      simp [wτ, wPast, wFuture, hlt, hgt, hnotPast]
  have hwτ : MemLp wτ p.q μ := (memLp_congr_ae hprofileEq.symm).mp hwSum
  have hsourceGradient := continue_pasted_source_gradient_sections
    p hD hDb u G henergy w hwvalue
  have hsourceValueRaw : ∀ᵐ t ∂volume,
      t ∈ Ioo b T →
        ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x => u (x,t) :=
    (ae_restrict_iff' measurableSet_Ioo).1 hwvalue
  have hsourceGradientRaw : ∀ᵐ t ∂volume,
      t ∈ Ioo b T →
        ((w t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x => G (x,t) :=
    (ae_restrict_iff' measurableSet_Ioo).1 hsourceGradient
  have htailValueRaw : ∀ᵐ t ∂volume,
      t ∈ Ioi τ →
        ((ray.wv t).val.fst : PParabolic.Space n → ℝ) =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x => ray.v (x,t) :=
    (ae_restrict_iff' measurableSet_Ioi).1 hwvValue
  have htailGradientRaw : ∀ᵐ t ∂volume,
      t ∈ Ioi τ →
        ((ray.wv t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x => ray.K (x,t) :=
    (ae_restrict_iff' measurableSet_Ioi).1 ray.gradient_profile
  have hsourceValue : ∀ᵐ t ∂μ, t < τ →
      ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x => u (x,t) := by
    apply (ae_restrict_iff' measurableSet_Ioi).2
    filter_upwards [hsourceValueRaw] with t ht htI hlt
    exact ht ⟨htI, hlt.trans hτT⟩
  have hsourceGrad : ∀ᵐ t ∂μ, t < τ →
      ((w t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x => G (x,t) := by
    apply (ae_restrict_iff' measurableSet_Ioi).2
    filter_upwards [hsourceGradientRaw] with t ht htI hlt
    exact ht ⟨htI, hlt.trans hτT⟩
  have htailValue : ∀ᵐ t ∂μ, τ < t →
      ((ray.wv t).val.fst : PParabolic.Space n → ℝ) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x => ray.v (x,t) := by
    apply (ae_restrict_iff' measurableSet_Ioi).2
    filter_upwards [htailValueRaw] with t ht htI hτt
    exact ht hτt
  have htailGrad : ∀ᵐ t ∂μ, τ < t →
      ((ray.wv t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x => ray.K (x,t) := by
    apply (ae_restrict_iff' measurableSet_Ioi).2
    filter_upwards [htailGradientRaw] with t ht htI hτt
    exact ht hτt
  have hnotSeamQ : ∀ᵐ t ∂μ, t ≠ τ := hnotSeam
  refine ⟨wτ, rfl, ?_, ?_, ?_⟩
  · exact hwτ
  · filter_upwards [hsourceValue, htailValue, hnotSeamQ] with t hsrc htail htne
    by_cases hlt : t < τ
    · simpa [wτ, Uτ, hlt] using hsrc hlt
    · have hτle : τ ≤ t := le_of_not_gt hlt
      have hτt : τ < t := lt_of_le_of_ne hτle (Ne.symm htne)
      simpa [wτ, Uτ, hlt] using htail hτt
  · filter_upwards [hsourceGrad, htailGrad, hnotSeamQ] with t hsrc htail htne
    by_cases hlt : t < τ
    · simpa [wτ, Hτ, hlt] using hsrc hlt
    · have hτle : τ ≤ t := le_of_not_gt hlt
      have hτt : τ < t := lt_of_le_of_ne hτle (Ne.symm htne)
      simpa [wτ, Hτ, hlt] using htail hτt

/-- the two coordinates of the pasted zero-trace profile give the a.e. spatial weak
gradient clause for the literal pasted fields.
-/
theorem continue_pasted_profile_weak_gradient {n : ℕ}
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) {b : ℝ}
    (wτ : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p hD)
    (U : PParabolic.Space n × ℝ → ℝ)
    (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hwτValue : ∀ᵐ t ∂volume.restrict (Ioi b),
      ((wτ t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D]
        fun x => U (x,t))
    (hwτGradient : ∀ᵐ t ∂volume.restrict (Ioi b),
      ((wτ t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[
        volume.restrict D] fun x => H (x,t)) :
    ∀ᵐ t ∂volume.restrict (Ioi b),
      PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => U (x,t))
        (fun x i => H (x,t) i) := by
  filter_upwards [hwτValue, hwτGradient] with t hvalue hgradient
  have hprofile : PParabolic.FunctionSpaces.HasWeakGradientOn D
      ((wτ t).val.fst : PParabolic.Space n → ℝ)
      (fun x i => (wτ t).val.snd x i) := by
    exact (PParabolic.FunctionSpaces.ZeroTraceClass.toSobolev p hD (wτ t)).property
  have hgradient' : ∀ i,
      (fun x => (wτ t).val.snd x i) =ᵐ[volume.restrict D]
        fun x => H (x,t) i := by
    intro i
    filter_upwards [hgradient] with x hx
    exact congrArg (fun z : PParabolic.HilbertVec n => z i) hx
  exact PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae
    (hu := hprofile) hvalue hgradient'

/-- the literal gradient paste has global product `Lᵖ` membership whenever the source
and ray gradients do.
-/
theorem continue_pasted_gradient_memLp {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p)
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    {b T τ M : ℝ} (hbτ : b < τ) (hτT : τ < T) (hM : 0 ≤ M)
    (u : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (henergy : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn
      p D.carrier b T u G)
    (g : PParabolic.FunctionSpaces.ValueLp D.carrier)
    (hg : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
      0 ≤ g x ∧ g x ≤ M)
    (ray : PParabolic.Supersolutions.Internal.Continuation.HomogeneousSeamRay
      hn p hp D τ M hM g hg)
    (hKmem : MemLp ray.K p.q
      (volume.restrict (D.carrier ×ˢ Ioi τ))) :
    MemLp (fun z => if z.2 < τ then G z else ray.K z) p.q
      (volume.restrict (D.carrier ×ˢ Ioi b)) := by
  classical
  let Q : Set (PParabolic.Space n × ℝ) := D.carrier ×ˢ Ioi b
  let P : Set (PParabolic.Space n × ℝ) := D.carrier ×ˢ Ioo b τ
  let F : Set (PParabolic.Space n × ℝ) := D.carrier ×ˢ Ioi τ
  let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict Q
  let Gpast := Set.indicator P G
  let Kfuture := Set.indicator F ray.K
  let H := fun z => if z.2 < τ then G z else ray.K z
  have hQmeas : MeasurableSet Q := D.geometry.1.measurableSet.prod measurableSet_Ioi
  have hPmeas : MeasurableSet P := D.geometry.1.measurableSet.prod measurableSet_Ioo
  have hFmeas : MeasurableSet F := D.geometry.1.measurableSet.prod measurableSet_Ioi
  have hQμ : μ = volume.restrict Q := rfl
  have hPsubsetOld : P ⊆ D.carrier ×ˢ Ioo b T := by
    rintro z ⟨hzD, hzb, hzt⟩
    exact ⟨hzD, hzb, hzt.trans hτT⟩
  have hFsubsetQ : F ⊆ Q := by
    rintro z ⟨hzD, hτz⟩
    exact ⟨hzD, hbτ.trans hτz⟩
  have hPsubsetQ : P ⊆ Q := by
    rintro z ⟨hzD, hzb, _⟩
    exact ⟨hzD, hzb⟩
  have hPmeasure' : μ.restrict P = volume.restrict P := by
    rw [hQμ, Measure.restrict_restrict hPmeas]
    rw [Set.inter_eq_left.mpr hPsubsetQ]
  have hFmeasure : μ.restrict F = volume.restrict F := by
    rw [hQμ, Measure.restrict_restrict hFmeas]
    rw [Set.inter_eq_left.mpr hFsubsetQ]
  have hOldMeasure :
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b T =
        volume.restrict (D.carrier ×ˢ Ioo b T) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
      Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hGsource : MemLp G p.q (volume.restrict (D.carrier ×ˢ Ioo b T)) :=
    hOldMeasure ▸ henergy.gradient_memLp
  have hGpast : MemLp G p.q (μ.restrict P) := by
    rw [hPmeasure']
    exact hGsource.mono_measure (Measure.restrict_mono_set volume hPsubsetOld)
  have hKfuture : MemLp ray.K p.q (μ.restrict F) := by
    rw [hFmeasure]
    exact hKmem
  have hGpastInd : MemLp Gpast p.q μ := by
    change MemLp (Set.indicator P G) p.q μ
    exact (memLp_indicator_iff_restrict (μ := μ) (p := p.q) (s := P)
      hPmeas.nullMeasurableSet).2 hGpast
  have hKfutureInd : MemLp Kfuture p.q μ := by
    change MemLp (Set.indicator F ray.K) p.q μ
    exact (memLp_indicator_iff_restrict (μ := μ) (p := p.q) (s := F)
      hFmeas.nullMeasurableSet).2 hKfuture
  have hsum : MemLp (Gpast + Kfuture) p.q μ := hGpastInd.add hKfutureInd
  have hseamNull : volume (D.carrier ×ˢ ({τ} : Set ℝ)) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    simp
  have hseamNullMu : μ (D.carrier ×ˢ ({τ} : Set ℝ)) = 0 := by
    apply le_antisymm
    · calc
        μ (D.carrier ×ˢ ({τ} : Set ℝ)) =
            volume.restrict Q (D.carrier ×ˢ ({τ} : Set ℝ)) := rfl
        _ ≤ volume (D.carrier ×ˢ ({τ} : Set ℝ)) :=
          Measure.restrict_apply_le Q (D.carrier ×ˢ ({τ} : Set ℝ))
        _ = 0 := hseamNull
    · exact bot_le
  have hnotSeam : ∀ᵐ z ∂μ, z ∉ D.carrier ×ˢ ({τ} : Set ℝ) := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using hseamNullMu
  have hpaste : H =ᵐ[μ] Gpast + Kfuture := by
    filter_upwards [ae_restrict_mem hQmeas, hnotSeam] with z hzQ hzseam
    rcases z with ⟨x, t⟩
    rcases hzQ with ⟨hxD, hbt⟩
    by_cases hlt : t < τ
    · have hnotF : ¬ (x,t) ∈ F := by
        simp only [F, Set.mem_prod, Set.mem_Ioi]
        exact fun ⟨_, hτt⟩ => (not_lt_of_ge hlt.le) hτt
      have hzP : (x,t) ∈ P := ⟨hxD, hbt, hlt⟩
      simp [H, Gpast, Kfuture, P, F, hlt, hnotF, hzP]
    · have hτle : τ ≤ t := le_of_not_gt hlt
      have htne : t ≠ τ := by
        intro ht
        apply hzseam
        exact ⟨hxD, by simp [ht]⟩
      have hτt : τ < t := lt_of_le_of_ne hτle (Ne.symm htne)
      have hnotP : (x,t) ∉ P := by
        simp only [P, Set.mem_prod, Set.mem_Ioo]
        exact fun ⟨_, _, htτ⟩ => (not_lt_of_ge hτle) htτ
      have hzF : (x,t) ∈ F := ⟨hxD, hτt⟩
      simp [H, Gpast, Kfuture, P, F, hlt, hnotP, hzF]
  exact (memLp_congr_ae hpaste.symm).mp hsum

/-- the literal value paste has `Lᵖ` membership on every finite horizon, obtained by
restricting the source and the fixed ray to the two sides of `τ`.
-/
theorem continue_pasted_value_memLp {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p)
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    {b T τ M S : ℝ} (hbτ : b < τ) (hτT : τ < T)
    (hM : 0 ≤ M) (u : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (henergy : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn
      p D.carrier b T u G)
    (g : PParabolic.FunctionSpaces.ValueLp D.carrier)
    (hg : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
      0 ≤ g x ∧ g x ≤ M)
    (ray : PParabolic.Supersolutions.Internal.Continuation.HomogeneousSeamRay
      hn p hp D τ M hM g hg) :
    MemLp (fun z => if z.2 < τ then u z else ray.v z) p.q
      (volume.restrict (D.carrier ×ˢ Ioo b S)) := by
  classical
  let U := fun z : PParabolic.Space n × ℝ => if z.2 < τ then u z else ray.v z
  let Q := D.carrier ×ˢ Ioo b S
  have hQmeas : MeasurableSet Q := D.geometry.1.measurableSet.prod measurableSet_Ioo
  by_cases hSτ : S ≤ τ
  · have hQsubset : Q ⊆ D.carrier ×ˢ Ioo b T := by
      rintro z ⟨hzD, hzb, hzS⟩
      exact ⟨hzD, hzb, hzS.trans (lt_of_le_of_lt hSτ hτT)⟩
    have hOldMeasure :
        PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b T =
          volume.restrict (D.carrier ×ˢ Ioo b T) := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
        Measure.prod_restrict, ← Measure.volume_eq_prod]
    have hsource : MemLp u p.q (volume.restrict (D.carrier ×ˢ Ioo b T)) :=
      hOldMeasure ▸ henergy.value_memLp
    have huQ : MemLp u p.q (volume.restrict Q) :=
      hsource.mono_measure (Measure.restrict_mono_set volume hQsubset)
    have hsame : U =ᵐ[volume.restrict Q] u := by
      filter_upwards [ae_restrict_mem hQmeas] with z hz
      have hzt : z.2 < τ := (hz.2.2.trans_le hSτ)
      simp [U, hzt]
    exact (memLp_congr_ae hsame.symm).mp huQ
  · have hτS : τ < S := lt_of_not_ge hSτ
    let P := D.carrier ×ˢ Ioo b τ
    let F := D.carrier ×ˢ Ioo τ S
    let μ := volume.restrict Q
    let Upast := Set.indicator P u
    let Vfuture := Set.indicator F ray.v
    have hPmeas : MeasurableSet P := D.geometry.1.measurableSet.prod measurableSet_Ioo
    have hFmeas : MeasurableSet F := D.geometry.1.measurableSet.prod measurableSet_Ioo
    have hPsubsetQ : P ⊆ Q := by
      rintro z ⟨hzD, hzb, hzt⟩
      exact ⟨hzD, hzb, hzt.trans hτS⟩
    have hFsubsetQ : F ⊆ Q := by
      rintro z ⟨hzD, hτz, hzS⟩
      exact ⟨hzD, hbτ.trans hτz, hzS⟩
    have hPsubsetOld : P ⊆ D.carrier ×ˢ Ioo b T := by
      rintro z ⟨hzD, hzb, hzt⟩
      exact ⟨hzD, hzb, hzt.trans hτT⟩
    have hPmeasure : μ.restrict P = volume.restrict P := by
      rw [Measure.restrict_restrict hPmeas,
        Set.inter_eq_left.mpr hPsubsetQ]
    have hFmeasure : μ.restrict F = volume.restrict F := by
      rw [Measure.restrict_restrict hFmeas,
        Set.inter_eq_left.mpr hFsubsetQ]
    have hOldMeasure :
        PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b T =
          volume.restrict (D.carrier ×ˢ Ioo b T) := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
        Measure.prod_restrict, ← Measure.volume_eq_prod]
    have hRayMeasure :
        PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier τ S =
          volume.restrict F := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
        Measure.prod_restrict, ← Measure.volume_eq_prod]
    have hsource : MemLp u p.q (volume.restrict (D.carrier ×ˢ Ioo b T)) :=
      hOldMeasure ▸ henergy.value_memLp
    have huPast : MemLp u p.q (volume.restrict P) :=
      hsource.mono_measure (Measure.restrict_mono_set volume hPsubsetOld)
    have hvFuture : MemLp ray.v p.q (volume.restrict F) := by
      rw [← hRayMeasure]
      exact (ray.finite_horizons S hτS).1.value_memLp
    have huPastInd : MemLp Upast p.q μ := by
      change MemLp (Set.indicator P u) p.q μ
      exact (memLp_indicator_iff_restrict (μ := μ) (p := p.q)
        (s := P) hPmeas.nullMeasurableSet).2 (by simpa only [hPmeasure] using huPast)
    have hvFutureInd : MemLp Vfuture p.q μ := by
      change MemLp (Set.indicator F ray.v) p.q μ
      exact (memLp_indicator_iff_restrict (μ := μ) (p := p.q)
        (s := F) hFmeas.nullMeasurableSet).2 (by simpa only [hFmeasure] using hvFuture)
    have hsum : MemLp (Upast + Vfuture) p.q μ := huPastInd.add hvFutureInd
    have hseamNull : volume (D.carrier ×ˢ ({τ} : Set ℝ)) = 0 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      simp
    have hseamNullMu : μ (D.carrier ×ˢ ({τ} : Set ℝ)) = 0 := by
      apply le_antisymm
      · calc
          μ (D.carrier ×ˢ ({τ} : Set ℝ)) =
              volume.restrict Q (D.carrier ×ˢ ({τ} : Set ℝ)) := rfl
          _ ≤ volume (D.carrier ×ˢ ({τ} : Set ℝ)) :=
            Measure.restrict_apply_le Q (D.carrier ×ˢ ({τ} : Set ℝ))
          _ = 0 := hseamNull
      · exact bot_le
    have hnotSeam : ∀ᵐ z ∂μ, z ∉ D.carrier ×ˢ ({τ} : Set ℝ) := by
      rw [ae_iff]
      simpa only [not_not, Set.ofPred_mem_eq] using hseamNullMu
    have hpaste : U =ᵐ[μ] Upast + Vfuture := by
      filter_upwards [ae_restrict_mem hQmeas, hnotSeam] with z hzQ hzseam
      rcases z with ⟨x,t⟩
      rcases hzQ with ⟨hxD,hbt,htS⟩
      by_cases htτ : t < τ
      · have hzP : (x,t) ∈ P := ⟨hxD,hbt,htτ⟩
        have hzF : (x,t) ∉ F := by
          simp only [F, Set.mem_prod, Set.mem_Ioo]
          rintro ⟨_, hτt, _⟩
          exact (not_lt_of_ge htτ.le) hτt
        simp [U, Upast, Vfuture, hzP, hzF, htτ]
      · have hτle : τ ≤ t := le_of_not_gt htτ
        have htne : t ≠ τ := by
          intro ht
          apply hzseam
          exact ⟨hxD, by simp [ht]⟩
        have hτt : τ < t := lt_of_le_of_ne hτle (Ne.symm htne)
        have hzF : (x,t) ∈ F := ⟨hxD,hτt,htS⟩
        have hzP : (x,t) ∉ P := by
          simp only [P, Set.mem_prod, Set.mem_Ioo]
          rintro ⟨_, _, htτ'⟩
          exact (not_lt_of_ge hτle) htτ'
        simp [U, Upast, Vfuture, hzP, hzF, htτ]
    exact (memLp_congr_ae hpaste.symm).mp hsum

/-- the pasted profile, value membership, and global gradient membership produce full
raw energy on each finite horizon.
-/
theorem continue_pasted_hasEnergyOn {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p)
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    (hD : IsOpen D.carrier)
    {b T τ M S : ℝ} (hbτ : b < τ) (hτT : τ < T)
    (hM : 0 ≤ M) (u : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (henergy : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn
      p D.carrier b T u G)
    (g : PParabolic.FunctionSpaces.ValueLp D.carrier)
    (hg : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
      0 ≤ g x ∧ g x ≤ M)
    (ray : PParabolic.Supersolutions.Internal.Continuation.HomogeneousSeamRay
      hn p hp D τ M hM g hg)
    (wτ : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p hD)
    (hwτValue : ∀ᵐ t ∂volume.restrict (Ioi b),
      ((wτ t).val.fst : PParabolic.Space n → ℝ) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x =>
          (if t < τ then u (x,t) else ray.v (x,t)))
    (hwτGradient : ∀ᵐ t ∂volume.restrict (Ioi b),
      ((wτ t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x =>
          (if t < τ then G (x,t) else ray.K (x,t)))
    (hHmem : MemLp (fun z => if z.2 < τ then G z else ray.K z) p.q
      (volume.restrict (D.carrier ×ˢ Ioi b))) :
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D.carrier b S
      (fun z => if z.2 < τ then u z else ray.v z)
      (fun z => if z.2 < τ then G z else ray.K z) := by
  let U := fun z : PParabolic.Space n × ℝ => if z.2 < τ then u z else ray.v z
  let H := fun z : PParabolic.Space n × ℝ => if z.2 < τ then G z else ray.K z
  have hvalueMem : MemLp U p.q
      (volume.restrict (D.carrier ×ˢ Ioo b S)) :=
    continue_pasted_value_memLp hn p hp D hbτ hτT hM u G henergy g hg ray
  have hgradientMem : MemLp H p.q
      (volume.restrict (D.carrier ×ˢ Ioo b S)) :=
    hHmem.mono_measure (Measure.restrict_mono_set volume (by
      intro z hz
      exact ⟨hz.1, hz.2.1⟩))
  have hCylinder :
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b S =
        volume.restrict (D.carrier ×ˢ Ioo b S) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
      Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hWeakProfile := continue_pasted_profile_weak_gradient
    p hD wτ U H hwτValue hwτGradient
  have hweak : ∀ᵐ t ∂volume.restrict (Ioo b S),
      PParabolic.FunctionSpaces.HasWeakGradientOn D.carrier
        (fun x => U (x,t)) (fun x i => H (x,t) i) := by
    have hsubset : Ioo b S ⊆ Ioi b := Ioo_subset_Ioi_self
    exact ae_mono (Measure.restrict_mono_set volume hsubset) hWeakProfile
  exact ⟨hCylinder ▸ hvalueMem, hCylinder ▸ hgradientMem, hweak⟩

/-- the literal value paste retains the source and homogeneous-ray bounds almost
everywhere.
-/
theorem continue_pasted_bounds {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p)
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    {b T τ M : ℝ} (hτT : τ < T) (hM : 0 ≤ M)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hbound : ∀ᵐ z ∂volume.restrict (D.carrier ×ˢ Ioo b T),
      0 ≤ u z ∧ u z ≤ M)
    (g : PParabolic.FunctionSpaces.ValueLp D.carrier)
    (hg : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
      0 ≤ g x ∧ g x ≤ M)
    (ray : PParabolic.Supersolutions.Internal.Continuation.HomogeneousSeamRay
      hn p hp D τ M hM g hg) :
    ∀ᵐ z ∂volume.restrict (D.carrier ×ˢ Ioi b),
      0 ≤ (if z.2 < τ then u z else ray.v z) ∧
        (if z.2 < τ then u z else ray.v z) ≤ M := by
  classical
  let Q : Set (PParabolic.Space n × ℝ) := D.carrier ×ˢ Ioi b
  let Qold : Set (PParabolic.Space n × ℝ) := D.carrier ×ˢ Ioo b T
  let Qtail : Set (PParabolic.Space n × ℝ) := D.carrier ×ˢ Ioi τ
  have hQmeas : MeasurableSet Q := D.geometry.1.measurableSet.prod measurableSet_Ioi
  have hQoldMeas : MeasurableSet Qold :=
    D.geometry.1.measurableSet.prod measurableSet_Ioo
  have hQtailMeas : MeasurableSet Qtail :=
    D.geometry.1.measurableSet.prod measurableSet_Ioi
  have hOldBounds : ∀ᵐ z ∂volume, z ∈ Qold → 0 ≤ u z ∧ u z ≤ M :=
    (ae_restrict_iff' hQoldMeas).1 hbound
  have hTailBounds : ∀ᵐ z ∂volume, z ∈ Qtail →
      0 ≤ ray.v z ∧ ray.v z ≤ M :=
    (ae_restrict_iff' hQtailMeas).1 ray.bound
  have hseamNull : volume (D.carrier ×ˢ ({τ} : Set ℝ)) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    simp
  have hseamNull' : volume {z : PParabolic.Space n × ℝ |
      z.1 ∈ D.carrier ∧ z.2 = τ} = 0 := by
    have hset : {z : PParabolic.Space n × ℝ |
        z.1 ∈ D.carrier ∧ z.2 = τ} = D.carrier ×ˢ ({τ} : Set ℝ) := by
      ext ⟨x, t⟩
      simp
    rw [hset]
    exact hseamNull
  have hnotSeam : ∀ᵐ z ∂volume, z ∉ D.carrier ×ˢ ({τ} : Set ℝ) := by
    rw [ae_iff]
    simp only [not_not]
    have hsetMem : {z : PParabolic.Space n × ℝ |
        z ∈ D.carrier ×ˢ ({τ} : Set ℝ)} =
        {z | z.1 ∈ D.carrier ∧ z.2 = τ} := by
      ext ⟨x, t⟩
      simp
    rw [hsetMem]
    exact hseamNull'
  apply (ae_restrict_iff' hQmeas).2
  filter_upwards [hOldBounds, hTailBounds, hnotSeam] with z hold htail hseam hzQ
  rcases hzQ with ⟨hzD, hzb⟩
  by_cases hzt : z.2 < τ
  · simpa [hzt] using hold ⟨hzD, hzb, hzt.trans hτT⟩
  · have hτle : τ ≤ z.2 := le_of_not_gt hzt
    have hτne : z.2 ≠ τ := by
      intro heq
      apply hseam
      exact ⟨hzD, by simp [heq]⟩
    simpa [hzt] using htail ⟨hzD, lt_of_le_of_ne hτle (Ne.symm hτne)⟩

/-- a.e. bounds for the source and ray time slices combine into the literal pasted
essential supremum bound.
-/
theorem continue_pasted_slice_energy_bound {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p)
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    {b T τ M : ℝ} (hτT : τ < T) (hM : 0 ≤ M)
    (u : PParabolic.Space n × ℝ → ℝ)
    (g : PParabolic.FunctionSpaces.ValueLp D.carrier)
    (hg : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
      0 ≤ g x ∧ g x ≤ M)
    (ray : PParabolic.Supersolutions.Internal.Continuation.HomogeneousSeamRay
      hn p hp D τ M hM g hg)
    (A : ℝ≥0∞)
    (hsourceBudget : ∀ᵐ t ∂volume.restrict (Ioo b T),
      PParabolic.Supersolutions.Internal.Continuation.sliceEnergy D u t ≤ A)
    (htailBudget : ∀ᵐ t ∂volume.restrict (Ioi τ),
      PParabolic.Supersolutions.Internal.Continuation.sliceEnergy D ray.v t ≤ A) :
    essSup (PParabolic.Supersolutions.Internal.Continuation.sliceEnergy D
      (fun z => if z.2 < τ then u z else ray.v z))
      (volume.restrict (Ioi b)) ≤ A := by
  have hsourceRaw : ∀ᵐ t ∂volume,
      t ∈ Ioo b T →
        PParabolic.Supersolutions.Internal.Continuation.sliceEnergy D u t ≤ A :=
    (ae_restrict_iff' measurableSet_Ioo).1 hsourceBudget
  have htailRaw : ∀ᵐ t ∂volume,
      t ∈ Ioi τ →
        PParabolic.Supersolutions.Internal.Continuation.sliceEnergy D ray.v t ≤ A :=
    (ae_restrict_iff' measurableSet_Ioi).1 htailBudget
  have hnotSeam : ∀ᵐ t ∂volume, t ≠ τ := by
    rw [ae_iff]
    simpa only [not_ne_iff, ofPred_eq_eq_singleton] using (measure_singleton τ)
  have hpasteBound : ∀ᵐ t ∂volume, t ∈ Ioi b →
      PParabolic.Supersolutions.Internal.Continuation.sliceEnergy D
        (fun z => if z.2 < τ then u z else ray.v z) t ≤ A := by
    filter_upwards [hsourceRaw, htailRaw, hnotSeam] with t hsource htail hne hbt
    by_cases htτ : t < τ
    · simpa [PParabolic.Supersolutions.Internal.Continuation.sliceEnergy, htτ]
        using hsource ⟨hbt, htτ.trans hτT⟩
    · have hτt : τ < t := lt_of_le_of_ne (le_of_not_gt htτ) (Ne.symm hne)
      simpa [PParabolic.Supersolutions.Internal.Continuation.sliceEnergy, htτ]
        using htail hτt
  have hbound : ∀ᵐ t ∂volume.restrict (Ioi b),
      PParabolic.Supersolutions.Internal.Continuation.sliceEnergy D
        (fun z => if z.2 < τ then u z else ray.v z) t ≤ A :=
    (ae_restrict_iff' measurableSet_Ioi).2 hpasteBound
  exact essSup_le_of_ae_le A hbound

/-- semigroup contraction transfers the actual slice budget at `τ` to almost every raw
ray slice.
-/
theorem continue_ray_slice_energy_bound {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p)
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    {b T τ M : ℝ} (hM : 0 ≤ M)
    (u : PParabolic.Space n × ℝ → ℝ)
    (g : PParabolic.FunctionSpaces.ValueLp D.carrier)
    (hg : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
      0 ≤ g x ∧ g x ≤ M)
    (ray : PParabolic.Supersolutions.Internal.Continuation.HomogeneousSeamRay
      hn p hp D τ M hM g hg)
    (hVrep : ∀ᵐ t ∂volume.restrict (Ioi τ),
      ∀ ht : τ < t,
        (ray.V ⟨t, le_of_lt ht⟩ :
          PParabolic.FunctionSpaces.ValueLp D.carrier) =ᵐ[
            PParabolic.FunctionSpaces.spatialMeasure D.carrier]
          fun x => ray.v (x,t))
    (hVenergy : ∀ t : Set.Ici τ, ‖ray.V t‖ ^ 2 / 2 ≤ ‖g‖ ^ 2 / 2)
    (hgslice : (g : PParabolic.Space n → ℝ) =ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure D.carrier]
        fun x => u (x,τ))
    (hτbudget : PParabolic.Supersolutions.Internal.Continuation.sliceEnergy
      D u τ ≤ PParabolic.Supersolutions.Internal.Continuation.essSupSliceEnergy
        D u b T) :
    ∀ᵐ t ∂volume.restrict (Ioi τ),
      PParabolic.Supersolutions.Internal.Continuation.sliceEnergy D ray.v t ≤
        PParabolic.Supersolutions.Internal.Continuation.essSupSliceEnergy D u b T := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi, hVrep] with t ht hrep
  have ht' : τ < t := by simpa only [Set.mem_Ioi] using ht
  let tI : Set.Ici τ := ⟨t, Set.mem_Ici.mpr (le_of_lt ht')⟩
  have hrep := hrep ht
  have hraw := pasted_slice_energy_eq_value D ray.v t (ray.V tI) hrep
  have hslice := pasted_slice_energy_eq_value D u τ g hgslice
  calc
    PParabolic.Supersolutions.Internal.Continuation.sliceEnergy D ray.v t =
        ENNReal.ofReal (‖ray.V tI‖ ^ 2 / 2) := hraw.symm
    _ ≤ ENNReal.ofReal (‖g‖ ^ 2 / 2) :=
      ENNReal.ofReal_le_ofReal (hVenergy tI)
    _ = PParabolic.Supersolutions.Internal.Continuation.sliceEnergy D u τ := hslice
    _ ≤ PParabolic.Supersolutions.Internal.Continuation.essSupSliceEnergy D u b T :=
      hτbudget

/- The literal gradient paste has the sharp source-plus-slice lintegral budget. -/
theorem continue_pasted_gradient_energy_bound {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p)
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    {b T τ M : ℝ} (hbτ : b < τ) (hτT : τ < T) (hM : 0 ≤ M)
    (u : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (henergy : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn
      p D.carrier b T u G)
    (g : PParabolic.FunctionSpaces.ValueLp D.carrier)
    (hg : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
      0 ≤ g x ∧ g x ≤ M)
    (ray : PParabolic.Supersolutions.Internal.Continuation.HomogeneousSeamRay
      hn p hp D τ M hM g hg)
    (hKmem : MemLp ray.K p.q
      (volume.restrict (D.carrier ×ˢ Ioi τ)))
    (hKtail : (∫⁻ z, ‖ray.K z‖ₑ ^ p.val
      ∂volume.restrict (D.carrier ×ˢ Ioi τ)) ≤ ENNReal.ofReal (‖g‖ ^ 2 / 2))
    (hgslice : ENNReal.ofReal (‖g‖ ^ 2 / 2) ≤
      PParabolic.Supersolutions.Internal.Continuation.essSupSliceEnergy D u b T) :
    (∫⁻ z, ENNReal.ofReal (‖(if z.2 < τ then G z else ray.K z)‖ ^ p.val)
      ∂volume.restrict (D.carrier ×ˢ Ioi b)) ≤
      (∫⁻ z, ENNReal.ofReal (‖G z‖ ^ p.val)
        ∂volume.restrict (D.carrier ×ˢ Ioo b T)) +
        PParabolic.Supersolutions.Internal.Continuation.essSupSliceEnergy D u b T := by
  classical
  let Q : Set (PParabolic.Space n × ℝ) := D.carrier ×ˢ Ioi b
  let P : Set (PParabolic.Space n × ℝ) := D.carrier ×ˢ Ioo b τ
  let F : Set (PParabolic.Space n × ℝ) := D.carrier ×ˢ Ioi τ
  let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict Q
  let eG : PParabolic.Space n × ℝ → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (‖G z‖ ^ p.val)
  let eK : PParabolic.Space n × ℝ → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (‖ray.K z‖ ^ p.val)
  let eH : PParabolic.Space n × ℝ → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (‖(if z.2 < τ then G z else ray.K z)‖ ^ p.val)
  let epast := Set.indicator P eG
  let efuture := Set.indicator F eK
  have hQmeas : MeasurableSet Q := D.geometry.1.measurableSet.prod measurableSet_Ioi
  have hPmeas : MeasurableSet P := D.geometry.1.measurableSet.prod measurableSet_Ioo
  have hFmeas : MeasurableSet F := D.geometry.1.measurableSet.prod measurableSet_Ioi
  have hPsubsetQ : P ⊆ Q := by
    rintro z ⟨hzD, hzb, _⟩
    exact ⟨hzD, hzb⟩
  have hFsubsetQ : F ⊆ Q := by
    rintro z ⟨hzD, hτz⟩
    exact ⟨hzD, hbτ.trans hτz⟩
  have hPsubsetOld : P ⊆ D.carrier ×ˢ Ioo b T := by
    rintro z ⟨hzD, hzb, hzt⟩
    exact ⟨hzD, hzb, hzt.trans hτT⟩
  have hPmeasure : μ.restrict P = volume.restrict P := by
    rw [Measure.restrict_restrict hPmeas,
      Set.inter_eq_left.mpr hPsubsetQ]
  have hFmeasure : μ.restrict F = volume.restrict F := by
    rw [Measure.restrict_restrict hFmeas,
      Set.inter_eq_left.mpr hFsubsetQ]
  have hOldMeasure :
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b T =
        volume.restrict (D.carrier ×ˢ Ioo b T) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
      Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hGsource : MemLp G p.q (volume.restrict (D.carrier ×ˢ Ioo b T)) :=
    hOldMeasure ▸ henergy.gradient_memLp
  have hGpast : MemLp G p.q (volume.restrict P) :=
    hGsource.mono_measure (Measure.restrict_mono_set volume hPsubsetOld)
  have hGpastStrong : AEStronglyMeasurable G (volume.restrict P) :=
    hGpast.aestronglyMeasurable
  have hKfutureStrong : AEStronglyMeasurable ray.K (volume.restrict F) := by
    simpa only [F] using hKmem.aestronglyMeasurable
  have hφcont : Continuous
      (fun X : PParabolic.HilbertVec n => ENNReal.ofReal (‖X‖ ^ p.val)) := by
    exact ENNReal.continuous_ofReal.comp
      ((Real.continuous_rpow_const p.pos.le).comp continuous_norm)
  have heGstrong : AEStronglyMeasurable eG (volume.restrict P) :=
    hφcont.comp_aestronglyMeasurable hGpastStrong
  have heKstrong : AEStronglyMeasurable eK (volume.restrict F) :=
    hφcont.comp_aestronglyMeasurable hKfutureStrong
  have hepastStrong : AEStronglyMeasurable epast μ := by
    change AEStronglyMeasurable (Set.indicator P eG) μ
    exact (aestronglyMeasurable_indicator_iff hPmeas).2
      (by simpa only [hPmeasure] using heGstrong)
  have hefutureStrong : AEStronglyMeasurable efuture μ := by
    change AEStronglyMeasurable (Set.indicator F eK) μ
    exact (aestronglyMeasurable_indicator_iff hFmeas).2
      (by simpa only [hFmeasure] using heKstrong)
  have hseamNull : volume (D.carrier ×ˢ ({τ} : Set ℝ)) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    simp
  have hseamNullMu : μ (D.carrier ×ˢ ({τ} : Set ℝ)) = 0 := by
    apply le_antisymm
    · calc
        μ (D.carrier ×ˢ ({τ} : Set ℝ)) =
            volume.restrict Q (D.carrier ×ˢ ({τ} : Set ℝ)) := rfl
        _ ≤ volume (D.carrier ×ˢ ({τ} : Set ℝ)) :=
          Measure.restrict_apply_le Q (D.carrier ×ˢ ({τ} : Set ℝ))
        _ = 0 := hseamNull
    · exact bot_le
  have hnotSeam : ∀ᵐ z ∂μ, z ∉ D.carrier ×ˢ ({τ} : Set ℝ) := by
    rw [ae_iff]
    simp only [not_not]
    have hsetMem : {z : PParabolic.Space n × ℝ |
        z ∈ D.carrier ×ˢ ({τ} : Set ℝ)} =
        {z | z.1 ∈ D.carrier ∧ z.2 = τ} := by
      ext ⟨x, t⟩
      simp
    rw [hsetMem]
    exact hseamNullMu
  have hpaste : eH =ᵐ[μ] epast + efuture := by
    filter_upwards [ae_restrict_mem hQmeas, hnotSeam] with z hzQ hzseam
    rcases z with ⟨x, t⟩
    rcases hzQ with ⟨hxD, hbt⟩
    by_cases hlt : t < τ
    · have hzP : (x,t) ∈ P := ⟨hxD, hbt, hlt⟩
      have hnotF : (x,t) ∉ F := by
        simp only [F, Set.mem_prod, Set.mem_Ioi]
        exact fun ⟨_, hτt⟩ => (not_lt_of_ge hlt.le) hτt
      simp [eH, epast, efuture, eG, eK, P, F, hlt, hzP, hnotF]
    · have hτle : τ ≤ t := le_of_not_gt hlt
      have htne : t ≠ τ := by
        intro ht
        apply hzseam
        exact ⟨hxD, by simp [ht]⟩
      have hτt : τ < t := lt_of_le_of_ne hτle (Ne.symm htne)
      have hzF : (x,t) ∈ F := ⟨hxD, hτt⟩
      have hnotP : (x,t) ∉ P := by
        simp only [P, Set.mem_prod, Set.mem_Ioo]
        exact fun ⟨_, _, htτ⟩ => (not_lt_of_ge hτle) htτ
      simp [eH, epast, efuture, eG, eK, P, F, hlt, hzF, hnotP]
  have hsplit :
      (∫⁻ z, eH z ∂μ) =
        (∫⁻ z, epast z ∂μ) + (∫⁻ z, efuture z ∂μ) := by
    rw [lintegral_congr_ae hpaste]
    change (∫⁻ z, epast z + efuture z ∂μ) = _
    exact lintegral_add_left' hepastStrong.aemeasurable efuture
  have hpastValue :
      (∫⁻ z, epast z ∂μ) = ∫⁻ z, eG z ∂volume.restrict P := by
    rw [lintegral_indicator hPmeas]
    rw [hPmeasure]
  have hfutureValue :
      (∫⁻ z, efuture z ∂μ) = ∫⁻ z, eK z ∂volume.restrict F := by
    rw [lintegral_indicator hFmeas]
    rw [hFmeasure]
  let A := PParabolic.Supersolutions.Internal.Continuation.essSupSliceEnergy D u b T
  let B := ∫⁻ z, eG z ∂volume.restrict (D.carrier ×ˢ Ioo b T)
  have hpastBudget : ∫⁻ z, eG z ∂volume.restrict P ≤ B := by
    dsimp [B]
    exact lintegral_mono' (Measure.restrict_mono_set volume hPsubsetOld) le_rfl
  have hfutureBudget : ∫⁻ z, eK z ∂volume.restrict F ≤ A := by
    have hconvert : eK =ᵐ[volume.restrict F] fun z => ‖ray.K z‖ₑ ^ p.val := by
      filter_upwards with z
      have hnorm : ‖ray.K z‖ₑ = ENNReal.ofReal ‖ray.K z‖ := by
        rw [enorm_eq_nnnorm, ENNReal.coe_nnreal_eq]
        exact congrArg ENNReal.ofReal (coe_nnnorm (ray.K z))
      change ENNReal.ofReal (‖ray.K z‖ ^ p.val) =
        ‖ray.K z‖ₑ ^ p.val
      rw [hnorm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) p.pos.le]
    calc
      _ = ∫⁻ z, ‖ray.K z‖ₑ ^ p.val ∂volume.restrict F :=
        lintegral_congr_ae hconvert
      _ ≤ ENNReal.ofReal (‖g‖ ^ 2 / 2) := by simpa only [F] using hKtail
      _ ≤ A := by simpa [A] using hgslice
  have hsumBudget :
      (∫⁻ z, epast z ∂μ) + (∫⁻ z, efuture z ∂μ) ≤ B + A := by
    rw [hpastValue, hfutureValue]
    exact add_le_add hpastBudget hfutureBudget
  simpa [Q, μ, eH, A, B] using hsplit.le.trans hsumBudget

/-- the fixed continuous semigroup path agrees with the raw ray on almost every actual
future slice.
-/
theorem continue_ray_value_sections {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p)
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    (τ M : ℝ) (hM : 0 ≤ M)
    (g : PParabolic.FunctionSpaces.ValueLp D.carrier)
    (hg : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
      0 ≤ g x ∧ g x ≤ M)
    (ray : PParabolic.Supersolutions.Internal.Continuation.HomogeneousSeamRay
      hn p hp D τ M hM g hg) :
    ∀ᵐ t ∂volume.restrict (Ioi τ),
      ∀ ht : τ < t,
        (ray.V ⟨t, le_of_lt ht⟩ :
          PParabolic.FunctionSpaces.ValueLp D.carrier) =ᵐ[
            PParabolic.FunctionSpaces.spatialMeasure D.carrier]
          fun x => ray.v (x,t) := by
  have hcover : (⋃ k : ℕ, Ioo τ (τ + (k : ℝ) + 1)) = Ioi τ := by
    ext t
    simp only [mem_iUnion, mem_Ioo, mem_Ioi]
    constructor
    · rintro ⟨k, hτt, _⟩
      exact hτt
    · intro hτt
      obtain ⟨k, hk⟩ := exists_nat_gt (t - τ)
      exact ⟨k, hτt, by linarith⟩
  rw [← hcover, ae_restrict_iUnion_iff]
  intro k
  let S := τ + (k : ℝ) + 1
  have hτS : τ < S := by
    dsimp [S]
    have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hvalueS := (ray.finite_horizons S hτS).2.1
  have hvalueTime : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure τ S,
      ∀ ht : τ < t.val,
        (ray.V ⟨t.val, le_of_lt ht⟩ :
          PParabolic.FunctionSpaces.ValueLp D.carrier) =ᵐ[
            PParabolic.FunctionSpaces.spatialMeasure D.carrier]
          fun x => ray.v (x,t.val) := by
    filter_upwards [hvalueS] with t htval
    intro htt
    have hpath := Lp.ext_iff.mp (ray.same_path S hτS t)
    filter_upwards [htval, hpath] with x hx hxp
    exact hxp.trans hx.symm
  have hvalueStrip : ∀ᵐ t ∂volume.restrict (Ioo τ S),
      ∀ ht : τ < t,
        (ray.V ⟨t, le_of_lt ht⟩ :
          PParabolic.FunctionSpaces.ValueLp D.carrier) =ᵐ[
            PParabolic.FunctionSpaces.spatialMeasure D.carrier]
          fun x => ray.v (x,t) := by
    rw [← PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff]
    filter_upwards [hvalueTime] with t ht htt
    exact ht htt
  simpa [S] using hvalueStrip

/-- the source essential-supremum bound and the fixed ray contraction give the sharp
global time-slice budget for the literal pasted value.
-/
theorem continue_pasted_slice_essSup_bound {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p)
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    {b T τ M : ℝ} (hτT : τ < T) (hM : 0 ≤ M)
    (u : PParabolic.Space n × ℝ → ℝ)
    (g : PParabolic.FunctionSpaces.ValueLp D.carrier)
    (hg : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
      0 ≤ g x ∧ g x ≤ M)
    (ray : PParabolic.Supersolutions.Internal.Continuation.HomogeneousSeamRay
      hn p hp D τ M hM g hg)
    (hgslice : (g : PParabolic.Space n → ℝ) =ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure D.carrier]
        fun x => u (x,τ))
    (hVenergy : ∀ t : Set.Ici τ, ‖ray.V t‖ ^ 2 / 2 ≤ ‖g‖ ^ 2 / 2)
    (hτbudget : PParabolic.Supersolutions.Internal.Continuation.sliceEnergy
      D u τ ≤ PParabolic.Supersolutions.Internal.Continuation.essSupSliceEnergy
        D u b T) :
    essSup (PParabolic.Supersolutions.Internal.Continuation.sliceEnergy D
      (fun z => if z.2 < τ then u z else ray.v z))
      (volume.restrict (Ioi b)) ≤
        PParabolic.Supersolutions.Internal.Continuation.essSupSliceEnergy D u b T := by
  let A := PParabolic.Supersolutions.Internal.Continuation.essSupSliceEnergy D u b T
  have hsourceBudget : ∀ᵐ t ∂volume.restrict (Ioo b T),
      PParabolic.Supersolutions.Internal.Continuation.sliceEnergy D u t ≤ A := by
    exact ENNReal.ae_le_essSup
      (PParabolic.Supersolutions.Internal.Continuation.sliceEnergy D u)
  have hVrep := continue_ray_value_sections hn p hp D τ M hM g hg ray
  have htailBudget := continue_ray_slice_energy_bound hn p hp D hM
    u g hg ray hVrep hVenergy hgslice hτbudget
  exact continue_pasted_slice_energy_bound hn p hp D hτT hM u g hg ray A
    hsourceBudget htailBudget

private theorem continue_pasted_raw_global_energy {n : ℕ}
    (p : PParabolic.Exponent)
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    {b : ℝ} (U : PParabolic.Space n × ℝ → ℝ)
    (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hfinite : ∀ S, b < S →
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D.carrier b S U H)
    (hH : MemLp H p.q (volume.restrict (D.carrier ×ˢ Ioi b))) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p
      (D.carrier ×ˢ Ioi b) U H := by
  classical
  let Ω : Set (PParabolic.Space n × ℝ) := D.carrier ×ˢ Ioi b
  let Q : ℕ → Set (PParabolic.Space n × ℝ) :=
    fun k => D.carrier ×ˢ Ioo b (b + (k : ℝ) + 1)
  have hcover : (⋃ k, Q k) = Ω := by
    ext ⟨x, t⟩
    simp only [mem_iUnion, Q, Ω, mem_prod, mem_Ioo, mem_Ioi]
    constructor
    · rintro ⟨k, hx, hbt, _⟩
      exact ⟨hx, hbt⟩
    · rintro ⟨hx, hbt⟩
      obtain ⟨k, hk⟩ := exists_nat_gt (t - b)
      refine ⟨k, hx, hbt, ?_⟩
      have hk' : (t - b) < (k : ℝ) := by exact_mod_cast hk
      linarith
  have henergyMeasure (S : ℝ) :
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b S =
        volume.restrict (D.carrier ×ˢ Ioo b S) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
      Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hU : AEStronglyMeasurable U (volume.restrict Ω) := by
    rw [← hcover]
    apply AEStronglyMeasurable.iUnion
    intro k
    let S := b + (k : ℝ) + 1
    have hS : b < S := by
      dsimp [S]
      have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    have hE := hfinite S hS
    simpa only [Q, S, henergyMeasure S] using hE.value_memLp.aestronglyMeasurable
  refine ⟨hU, hH.aestronglyMeasurable, ?_⟩
  intro V hV hVc a c hac hcontain
  by_cases hne : V.Nonempty
  · obtain ⟨x, hx⟩ := hne
    have hxa : (x, a) ∈ closure V ×ˢ Icc a c :=
      ⟨subset_closure hx, ⟨le_rfl, hac.le⟩⟩
    have hxaΩ := hcontain hxa
    have hba : b < a := hxaΩ.2
    have hVD : V ⊆ D.carrier := by
      intro y hy
      have hya : (y, a) ∈ closure V ×ˢ Icc a c :=
        ⟨subset_closure hy, ⟨le_rfl, hac.le⟩⟩
      exact (hcontain hya).1
    let S := c + 1
    have hS : b < S := by dsimp [S]; linarith
    have htime : Ioo a c ⊆ Ioo b S := by
      intro t ht
      refine ⟨hba.trans ht.1, ?_⟩
      dsimp [S]
      linarith [ht.2]
    exact PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict
      (h := hfinite S hS) hVD htime
  · have hVempty : V = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    rw [hVempty]
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.hasEnergyOn_empty p a c U H

private theorem continue_pasted_global_weak_test {n : ℕ}
    (p : PParabolic.Exponent)
    (D : PParabolic.GeneralReference.ReferenceDomain n) {b τ : ℝ}
    (U : PParabolic.Space n × ℝ → ℝ)
    (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hfinite : ∀ S, τ < S →
      ∀ (φ : PParabolic.Analysis.smoothTestSubmodule
        (PParabolic.spaceTimeCylinder D.carrier b S)),
        (∀ z, 0 ≤ φ.val z) →
        0 ≤ ∫ z,
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U H φ.val z
          ∂volume.restrict (D.carrier ×ˢ Ioo b S)) :
    ∀ (φ : PParabolic.Analysis.smoothTestSubmodule (D.carrier ×ˢ Ioi b)),
      (∀ z, 0 ≤ φ.val z) →
      0 ≤ ∫ z,
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U H φ.val z
        ∂volume.restrict (D.carrier ×ˢ Ioi b) := by
  classical
  intro φ hφnonneg
  let Ω : Set (PParabolic.Space n × ℝ) := D.carrier ×ˢ Ioi b
  let K := tsupport φ.val
  let times := Prod.snd '' K
  let S := max τ (sSup times) + 1
  let Q : Set (PParabolic.Space n × ℝ) := D.carrier ×ˢ Ioo b S
  have hKcompact : IsCompact K := φ.property.2.1.isCompact
  have htimesCompact : IsCompact times := hKcompact.image continuous_snd
  have hτS : τ < S := by
    dsimp [S]
    linarith [le_max_left τ (sSup times)]
  have hKsubset : K ⊆ D.carrier ×ˢ Ioo b S := by
    intro z hz
    have hzΩ : z ∈ Ω := φ.property.2.2 hz
    rcases z with ⟨x, t⟩
    rcases hzΩ with ⟨hxD, hbt⟩
    have htime : t ∈ times := mem_image_of_mem Prod.snd hz
    have htupper : t ≤ sSup times := le_csSup htimesCompact.bddAbove htime
    refine ⟨hxD, hbt, ?_⟩
    dsimp [S]
    linarith [le_max_right τ (sSup times)]
  let φS : PParabolic.Analysis.smoothTestSubmodule
      (PParabolic.spaceTimeCylinder D.carrier b S) :=
    ⟨φ.val, φ.property.1, φ.property.2.1, hKsubset⟩
  have hfiniteSign := hfinite S hτS φS hφnonneg
  have hQmeas : MeasurableSet Q := D.geometry.1.measurableSet.prod measurableSet_Ioo
  have hΩmeas : MeasurableSet Ω := D.geometry.1.measurableSet.prod measurableSet_Ioi
  have hQsub : Q ⊆ Ω := by
    rintro z ⟨hzD, hzb, _⟩
    exact ⟨hzD, hzb⟩
  let f := PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U H φ.val
  have hzero : ∀ z ∉ Q, Ω.indicator f z = 0 := by
    intro z hzQ
    by_cases hzΩ : z ∈ Ω
    · rw [Set.indicator_of_mem hzΩ]
      exact PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
        p U H φ.val (fun hK => hzQ (hKsubset hK))
    · simp [Set.indicator_of_notMem, hzΩ]
  have hGlobalEq : (∫ z, f z ∂volume.restrict Ω) =
      ∫ z, f z ∂volume.restrict Q := by
    calc
      _ = ∫ z, Ω.indicator f z ∂volume := (integral_indicator hΩmeas).symm
      _ = ∫ z in Q, Ω.indicator f z ∂volume :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm
      _ = ∫ z in Q, f z ∂volume := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem hQmeas] with z hzQ
        rw [Set.indicator_of_mem (hQsub hzQ)]
      _ = ∫ z, f z ∂volume.restrict Q := rfl
  have hQtoCylinder :
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b S =
        volume.restrict (D.carrier ×ˢ Ioo b S) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
      Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hQsign : 0 ≤ ∫ z, f z ∂volume.restrict Q := by
    have h := hfiniteSign
    simpa only [Q, f, hQtoCylinder] using h
  exact hGlobalEq ▸ hQsign

private theorem continue_pasted_graph_profile_bound {n : ℕ}
    (p : PParabolic.Exponent)
    (D : PParabolic.GeneralReference.ReferenceDomain n) {b : ℝ}
    (C_D : ℝ)
    (hGraph : ∀ w : PParabolic.FunctionSpaces.ZeroTraceClass p D.geometry.1,
      ‖w‖ ≤ C_D * ‖w.val.snd‖)
    (wτ : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p D.geometry.1)
    (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hwτMeas : AEStronglyMeasurable wτ (volume.restrict (Ioi b)))
    (hwτGradient : ∀ᵐ t ∂volume.restrict (Ioi b),
      ((wτ t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x => H (x,t))
    (hHmem : MemLp H p.q (volume.restrict (D.carrier ×ˢ Ioi b)))
    (B A : ℝ≥0∞)
    (hbudget : (∫⁻ z, ENNReal.ofReal (‖H z‖ ^ p.val)
      ∂volume.restrict (D.carrier ×ˢ Ioi b)) ≤ B + A) :
    ∀ S, b < S →
      eLpNorm wτ p.q (volume.restrict (Ioo b S)) ≤
        ENNReal.ofReal C_D * (B + A) ^ (1 / p.val) := by
  intro S hbS
  let μ := PParabolic.FunctionSpaces.spatialMeasure D.carrier
  let ν := volume.restrict (Ioo b S)
  let Wgrad : ℝ → Lp (PParabolic.HilbertVec n) p.q μ := fun t => (wτ t).val.snd
  let Q : Set (PParabolic.Space n × ℝ) := D.carrier ×ˢ Ioo b S
  let Ω : Set (PParabolic.Space n × ℝ) := D.carrier ×ˢ Ioi b
  have hQΩ : Q ⊆ Ω := by
    rintro z ⟨hzD, hzb, _⟩
    exact ⟨hzD, hzb⟩
  have hprod : μ.prod ν = volume.restrict Q := by
    simp only [μ, ν, PParabolic.FunctionSpaces.spatialMeasure]
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hHfinite : MemLp H p.q (volume.restrict Q) :=
    hHmem.mono_measure (Measure.restrict_mono_set volume hQΩ)
  have hHprod : MemLp H p.q (μ.prod ν) := by
    rw [hprod]
    exact hHfinite
  have hHmeas : AEStronglyMeasurable H (μ.prod ν) := hHprod.aestronglyMeasurable
  have hsection : ∀ᵐ t ∂ν, (Wgrad t : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[μ]
      fun x => H (x,t) := by
    exact hwτGradient.filter_mono
      (ae_mono (Measure.restrict_mono_set volume Ioo_subset_Ioi_self))
  have hsectionNorm : eLpNorm H p.q (μ.prod ν) = eLpNorm Wgrad p.q ν :=
    PParabolic.Analysis.Internal.eLpNorm_prod_eq_of_Lp_sections p.q_lt_top.ne
      hHmeas Wgrad hsection
  have hGraphAE : ∀ᵐ t ∂ν, ‖wτ t‖ ≤ C_D * ‖Wgrad t‖ :=
    Eventually.of_forall fun t => hGraph (wτ t)
  have hwNorm : eLpNorm wτ p.q ν ≤ ENNReal.ofReal C_D * eLpNorm Wgrad p.q ν := by
    exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (hwτMeas.mono_measure (Measure.restrict_mono_set volume Ioo_subset_Ioi_self)) hGraphAE p.q
  have hHbudget : (∫⁻ z, ‖H z‖ₑ ^ p.val ∂volume.restrict Q) ≤ B + A := by
    have hnormEq (z : PParabolic.Space n × ℝ) :
        ‖H z‖ₑ ^ p.val = ENNReal.ofReal (‖H z‖ ^ p.val) := by
      have hnorm : ‖H z‖ₑ = ENNReal.ofReal ‖H z‖ := by
        rw [enorm_eq_nnnorm, ENNReal.coe_nnreal_eq]
        exact congrArg ENNReal.ofReal (coe_nnnorm (H z))
      rw [hnorm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) p.pos.le]
    calc
      _ ≤ ∫⁻ z, ‖H z‖ₑ ^ p.val ∂volume.restrict Ω :=
        lintegral_mono' (Measure.restrict_mono_set volume hQΩ) le_rfl
      _ = ∫⁻ z, ENNReal.ofReal (‖H z‖ ^ p.val) ∂volume.restrict Ω := by
        apply lintegral_congr_ae
        exact Eventually.of_forall fun z => hnormEq z
      _ ≤ B + A := hbudget
  have hHbudgetProd : (∫⁻ z, ‖H z‖ₑ ^ p.val ∂(μ.prod ν)) ≤ B + A := by
    rw [hprod]
    exact hHbudget
  have hHnorm : eLpNorm H p.q (μ.prod ν) ≤ (B + A) ^ (1 / p.val) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal p.q_ne_zero p.q_lt_top.ne hHmeas,
      p.q_toReal, one_div]
    exact ENNReal.rpow_le_rpow hHbudgetProd (inv_nonneg.mpr p.pos.le)
  calc
    eLpNorm wτ p.q ν ≤ ENNReal.ofReal C_D * eLpNorm Wgrad p.q ν := hwNorm
    _ = ENNReal.ofReal C_D * eLpNorm H p.q (μ.prod ν) := by rw [hsectionNorm]
    _ ≤ ENNReal.ofReal C_D * (B + A) ^ (1 / p.val) :=
      mul_le_mul_of_nonneg_left hHnorm (by positivity)

/-- Paste the literal source and fixed homogeneous ray, preserving one
zero-trace profile and the sharp slice and gradient budgets. The graph constant
depends on `D,p`, is fixed before choosing the source slice, and enters only the
finite profile norm estimate.
-/
theorem continue_pasted_energy {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p)
    (D : PParabolic.GeneralReference.ReferenceDomain n) :
    ∃ C_D : ℝ, 0 ≤ C_D ∧
    ∀ {b T τ M : ℝ} (_hbt : b < T) (_hbτ : b < τ) (_hτT : τ < T)
      (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
      (_hweak : PParabolic.IsWeakSupersolutionWith p (D.carrier ×ˢ Ioo b T) u G)
      (hM : 0 ≤ M) (_hbound : ∀ᵐ z ∂volume.restrict (D.carrier ×ˢ Ioo b T), 0 ≤ u z ∧ u z ≤ M)
      (_henergy : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D.carrier b T u G)
      (w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p D.geometry.1)
      (_hw : MemLp w p.q (volume.restrict (Ioo b T)))
      (_hwvalue : ∀ᵐ t ∂volume.restrict (Ioo b T), ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x => u (x,t))
      (g : PParabolic.FunctionSpaces.ValueLp D.carrier)
      (_hgslice : (g : PParabolic.Space n → ℝ) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x => u (x,τ))
      (hgBound : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier, 0 ≤ g x ∧ g x ≤ M)
      (_hmean : Tendsto (fun δ : ℝ => δ⁻¹ *
        ∫ t in Ioo τ (τ + δ),
          (∫ x, (u (x,t) - u (x,τ)) ^ 2 ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier)
          ∂volume.restrict (Ioo b T)) (𝓝[>] (0 : ℝ)) (𝓝 0))
      (_hτbudget : PParabolic.Supersolutions.Internal.Continuation.sliceEnergy D u τ ≤
        PParabolic.Supersolutions.Internal.Continuation.essSupSliceEnergy D u b T)
      (ray : PParabolic.Supersolutions.Internal.Continuation.HomogeneousSeamRay hn p hp D τ M hM g hgBound)
      (_hwv : MemLp ray.wv p.q (volume.restrict (Ioi τ)))
      (_hwvValue : ∀ᵐ t ∂volume.restrict (Ioi τ), ((ray.wv t).val.fst : PParabolic.Space n → ℝ) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x => ray.v (x,t))
      (_hVenergy : ∀ t : Set.Ici τ, ‖ray.V t‖ ^ 2 / 2 ≤ ‖g‖ ^ 2 / 2)
      (_hKmem : MemLp ray.K p.q (volume.restrict (D.carrier ×ˢ Ioi τ)))
      (_hKtail : (∫⁻ z, ‖ray.K z‖ₑ ^ p.val ∂volume.restrict (D.carrier ×ˢ Ioi τ)) ≤ ENNReal.ofReal (‖g‖ ^ 2 / 2)),
      let U : PParabolic.Space n × ℝ → ℝ := fun z => if z.2 < τ then u z else ray.v z
      let H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => if z.2 < τ then G z else ray.K z
      ∃ wτ : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p D.geometry.1,
        (wτ = fun t => if t < τ then w t else ray.wv t) ∧
        MemLp wτ p.q (volume.restrict (Ioi b)) ∧
        (∀ᵐ t ∂volume.restrict (Ioi b), ((wτ t).val.fst : PParabolic.Space n → ℝ) =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x => U (x,t)) ∧
        (∀ᵐ t ∂volume.restrict (Ioi b), ((wτ t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x => H (x,t)) ∧
        PParabolic.IsWeakSupersolutionWith p (D.carrier ×ˢ Ioi b) U H ∧
        (∀ᵐ z ∂volume.restrict (D.carrier ×ˢ Ioi b), 0 ≤ U z ∧ U z ≤ M) ∧
        MemLp H p.q (volume.restrict (D.carrier ×ˢ Ioi b)) ∧
        essSup (PParabolic.Supersolutions.Internal.Continuation.sliceEnergy D U)
          (volume.restrict (Ioi b)) ≤ PParabolic.Supersolutions.Internal.Continuation.essSupSliceEnergy D u b T ∧
        (∫⁻ z, ENNReal.ofReal (‖H z‖ ^ p.val) ∂volume.restrict (D.carrier ×ˢ Ioi b)) ≤
          (∫⁻ z, ENNReal.ofReal (‖G z‖ ^ p.val) ∂volume.restrict (D.carrier ×ˢ Ioo b T)) +
            PParabolic.Supersolutions.Internal.Continuation.essSupSliceEnergy D u b T ∧
        ∀ S, b < S → PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D.carrier b S U H ∧
          eLpNorm wτ p.q (volume.restrict (Ioo b S)) ≤ ENNReal.ofReal C_D *
            ((∫⁻ z, ENNReal.ofReal (‖G z‖ ^ p.val) ∂volume.restrict (D.carrier ×ˢ Ioo b T)) +
              PParabolic.Supersolutions.Internal.Continuation.essSupSliceEnergy D u b T) ^ (1 / p.val) := by
  classical
  have hnNeZero : NeZero n := ⟨by omega⟩
  obtain ⟨C_D, hC_D, hGraph⟩ :=
    @PParabolic.FunctionSpaces.ZeroTraceClass.exists_graph_gradient_bound n hnNeZero
      p D.carrier D.geometry.1 D.geometry.2.2.1
  refine ⟨C_D, hC_D, ?_⟩
  intro b T τ M _hbt hbτ hτT u G hweak hM hbound henergy w hw hwvalue
    g hgslice hgBound hmean hτbudget ray hwv hwvValue hVenergy hKmem hKtail
  let U : PParabolic.Space n × ℝ → ℝ := fun z => if z.2 < τ then u z else ray.v z
  let H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n :=
    fun z => if z.2 < τ then G z else ray.K z
  let A := PParabolic.Supersolutions.Internal.Continuation.essSupSliceEnergy D u b T
  let B := ∫⁻ z, ENNReal.ofReal (‖G z‖ ^ p.val)
    ∂volume.restrict (D.carrier ×ˢ Ioo b T)
  obtain ⟨wτ, hwτEq, hwτ, hwτValue, hwτGradient⟩ :=
    continue_pasted_profile_sections hn p hp D D.geometry.1
      D.geometry.2.2.1 hbτ hτT hM u G henergy w hw hwvalue g hgBound ray hwv hwvValue
  subst wτ
  have hHmem := continue_pasted_gradient_memLp hn p hp D hbτ hτT hM
    u G henergy g hgBound ray hKmem
  have hboundU := continue_pasted_bounds hn p hp D hτT hM u hbound
    g hgBound ray
  have hSlice := continue_pasted_slice_essSup_bound hn p hp D hτT hM
    u g hgBound ray hgslice hVenergy hτbudget
  have hsourceSliceValue := pasted_slice_energy_eq_value D u τ g hgslice
  have hgtailBudget : ENNReal.ofReal (‖g‖ ^ 2 / 2) ≤ A := by
    dsimp [A]
    exact hsourceSliceValue.trans_le hτbudget
  have hGradientBudget := continue_pasted_gradient_energy_bound hn p hp D
    hbτ hτT hM u G henergy g hgBound ray hKmem hKtail hgtailBudget
  have hfiniteEnergy : ∀ S, b < S →
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D.carrier b S U H := by
    intro S hS
    exact continue_pasted_hasEnergyOn hn p hp D D.geometry.1 hbτ hτT
      hM u G henergy g hgBound ray
      (fun t => if t < τ then w t else ray.wv t) hwτValue hwτGradient hHmem
  have hfiniteWeak : ∀ S, τ < S →
      ∀ (φ : PParabolic.Analysis.smoothTestSubmodule
        (PParabolic.spaceTimeCylinder D.carrier b S)),
        (∀ z, 0 ≤ φ.val z) →
        0 ≤ ∫ z,
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U H φ.val z
          ∂volume.restrict (D.carrier ×ˢ Ioo b S) := by
    intro S hS φ hφ
    exact continue_pasted_weak_test hn p hp D hbτ hτT hM u G hweak
      henergy hbound g hgslice hgBound hmean ray S hS φ hφ
  have hraw := continue_pasted_raw_global_energy p D U H hfiniteEnergy hHmem
  have hglobalWeakTest := continue_pasted_global_weak_test p D U H hfiniteWeak
  have hglobalWeak : PParabolic.IsWeakSupersolutionWith p (D.carrier ×ˢ Ioi b) U H := by
    exact ⟨hraw, hglobalWeakTest⟩
  have hprofileBound := continue_pasted_graph_profile_bound p D C_D hGraph
    (fun t => if t < τ then w t else ray.wv t) H hwτ.aestronglyMeasurable hwτGradient hHmem B A
    (by simpa [A, B] using hGradientBudget)
  refine ⟨(fun t => if t < τ then w t else ray.wv t), rfl, hwτ, ?_, ?_,
    hglobalWeak, hboundU, hHmem, ?_, ?_, ?_⟩
  · simpa [U] using hwτValue
  · simpa [H] using hwτGradient
  · simpa [A] using hSlice
  · simpa [A, B] using hGradientBudget
  · intro S hS
    exact ⟨hfiniteEnergy S hS, hprofileBound S hS⟩

end PParabolic.Supersolutions.Internal.Continuation
