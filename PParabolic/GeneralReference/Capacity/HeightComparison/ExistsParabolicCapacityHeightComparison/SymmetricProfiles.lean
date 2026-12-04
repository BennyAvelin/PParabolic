/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Equation.Weak.Basic.Definitions
public import PParabolic.GeneralReference.CapacityDatum
public import PParabolic.GeneralReference.Continuation
public import PParabolic.GeneralReference.Balayage
public import PParabolic.GeneralReference.CompactObstacle
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.SobolevZeroViews
import PParabolic.GeneralReference.Obstacle.Balayage.BalayageProperties.Proof
import PParabolic.GeneralReference.Continuation.ZeroReferenceValues
import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialSymmetricAdmissibility
import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialTwoSlabKernelContinuity
import PParabolic.GeneralReference.Capacity.HeightComparison.ExistsParabolicCapacityHeightComparison.SpatialContinuity

/-! Actual symmetric potential profiles for the capacity-height comparison. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter MeasureTheory
open ContinuousLinearMap
open scoped ENNReal Topology
open scoped Convolution

namespace PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison

/-- Each fixed general-reference
compact potential has its actual weak gradient and one global Dirichlet
profile, with finite p-energy on the continuation. -/
theorem height_potential_global_profile {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val)
    (d : GeneralReference.CapacityDatum n) :
    ∃ u : Space n × ℝ → ℝ, ∃ H : Space n × ℝ → HilbertVec n,
      (∀ z : GeneralReference.continuation d.domain d.bottom,
        (u z.val : EReal) = GeneralReference.balayage p d.domain d.bottom
          (GeneralReference.compactObstacle d) z) ∧
      IsWeakSupersolutionWith p
        (GeneralReference.continuation d.domain d.bottom) u H ∧
      Integrable (fun z => ‖H z‖ ^ p.val)
        (volume.restrict (GeneralReference.continuation d.domain d.bottom)) ∧
      ∃ f : ℝ → FunctionSpaces.DirichletSpace hn p d.domain.geometry.1
          d.domain.geometry.2.2.1,
        MemLp f p.q volume ∧
        (∀ᵐ t ∂volume.restrict (Ioi d.bottom),
          (((f t).scalarLp : Space n → ℝ) =ᵐ[
            FunctionSpaces.spatialMeasure d.domain.carrier] fun x => u (x,t)) ∧
          ((f t).gradientLp =ᵐ[
            FunctionSpaces.spatialMeasure d.domain.carrier] fun x => H (x,t))) := by
  obtain ⟨u, hu, _hsuper, hweak, _hnonneg, _hbound, hzero, _hstrip, _hoff⟩ :=
    PParabolic.Internal.TierC.balayage_properties hn p (Or.inr hp)
      d.domain d.bottom (GeneralReference.compactObstacle d)
  obtain ⟨H, hH, hEnergy, f, hf, hprofile⟩ :=
    PParabolic.GeneralReference.HasZeroReferenceValues.exists_global_dirichlet_profile hn p d.domain d.bottom
      u hweak hzero
  exact ⟨u, H, hu, hH, hEnergy, f, hf, hprofile⟩
/-- Every actual
future-time section of the general-reference compact potential is measurable,
including spatial points outside the almost-everywhere Sobolev slice set. -/
theorem actual_zero_extended_section_measurable {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val)
    (d : GeneralReference.CapacityDatum n)
    (x : Space n) (hx : x ∈ d.domain.carrier) :
    let U := GeneralReference.continuation d.domain d.bottom
    let P : Space n × ℝ → ℝ := fun z => by
      classical
      exact if hz : z ∈ U then
        (GeneralReference.balayage p d.domain d.bottom
          (GeneralReference.compactObstacle d) ⟨z, hz⟩).toReal
      else 0
    AEStronglyMeasurable ((Ioi d.bottom).indicator (fun t => P (x,t))) volume := by
  classical
  dsimp only
  let U := GeneralReference.continuation d.domain d.bottom
  let ψ := GeneralReference.compactObstacle d
  let E : Space n × ℝ → EReal := fun z =>
    if hz : z ∈ U then GeneralReference.balayage p d.domain d.bottom ψ ⟨z, hz⟩
    else ⊥
  obtain ⟨u, hu, hsuper, _hweak, _hnonneg, _hbound, _hzero, _hstrip, _hoff⟩ :=
    PParabolic.Internal.TierC.balayage_properties hn p (Or.inr hp)
      d.domain d.bottom ψ
  have hE : LowerSemicontinuousOn E U := by
    intro z hz
    have hsuperz := hsuper.1 z hz
    have hzvalue : (u z : EReal) = E z := by
      simpa [E, U, hz] using hu ⟨z, hz⟩
    change LowerSemicontinuousWithinAt (fun y => (u y : EReal)) U z at hsuperz
    change LowerSemicontinuousWithinAt E U z
    rw [lowerSemicontinuousWithinAt_iff] at hsuperz ⊢
    intro a ha
    have hgt : a < (u z : EReal) := by rw [hzvalue]; exact ha
    have hlocal := hsuperz a hgt
    have hmem : ∀ᶠ y in 𝓝[U] z, y ∈ U := self_mem_nhdsWithin
    filter_upwards [hlocal, hmem] with y hy hyU
    have hyvalue : (u y : EReal) = E y := by
      simpa [E, U, hyU] using hu ⟨y, hyU⟩
    rw [← hyvalue]
    exact hy
  let T : Set ℝ := Ioi d.bottom
  let φ : T → Space n × ℝ := fun t => (x, t.val)
  have hφ : Continuous φ := continuous_const.prodMk continuous_subtype_val
  have hφmap : MapsTo φ univ U := by
    intro t _
    exact ⟨hx, t.property⟩
  have hls : LowerSemicontinuous (fun t : T => E (φ t)) := by
    apply lowerSemicontinuousOn_univ_iff.mp
    exact hE.comp hφ.continuousOn hφmap
  let g : T → ℝ := fun t => (E (φ t)).toReal
  have hg : Measurable g := hls.measurable.ereal_toReal
  let ext : ℝ → ℝ := Function.extend (Subtype.val : T → ℝ) g (fun _ => 0)
  have hext : Measurable ext :=
    (MeasurableEmbedding.subtype_coe measurableSet_Ioi).measurable_extend
      hg measurable_const
  let P : Space n × ℝ → ℝ := fun z =>
    if hz : z ∈ U then
      (GeneralReference.balayage p d.domain d.bottom ψ ⟨z, hz⟩).toReal
    else 0
  let f : ℝ → ℝ := (Ioi d.bottom).indicator (fun s => P (x,s))
  have hext_eq (s : ℝ) : ext s = f s := by
    by_cases hs : d.bottom < s
    · have h := Subtype.coe_injective.extend_apply g (fun _ => 0)
        (⟨s, hs⟩ : T)
      have hxs : (x,s) ∈ U := by exact ⟨hx, hs⟩
      calc
        ext s = g ⟨s, hs⟩ := by simpa [ext] using h
        _ = P (x,s) := by simp [g, φ, E, P, U, T, hxs]
        _ = f s := by simp [f, hs]
    · have hnot : ¬∃ y : T, (y : ℝ) = s := by
        rintro ⟨y, hy⟩
        exact hs (hy ▸ y.property)
      rw [show ext s = Function.extend (Subtype.val : T → ℝ) g (fun _ => 0) s by rfl]
      rw [Function.extend_apply' g (fun _ => 0) s hnot]
      simp [f, hs]
  apply hext.aestronglyMeasurable.congr
  filter_upwards with s
  exact hext_eq s
/-- The literal
double temporal convolution of the actual general-reference compact potential
has the expected outer-kernel derivative at every point of the reference
carrier. -/
theorem actual_symmetric_double_time_derivative {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val)
    (d : GeneralReference.CapacityDatum n) (κ : ℝ → ℝ)
    (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hcκ : HasCompactSupport κ)
    (x : Space n) (hx : x ∈ d.domain.carrier) (t : ℝ) :
    let U := GeneralReference.continuation d.domain d.bottom
    let P : Space n × ℝ → ℝ := fun z => by
      classical
      exact if hz : z ∈ U then
        (GeneralReference.balayage p d.domain d.bottom
          (GeneralReference.compactObstacle d) ⟨z, hz⟩).toReal
      else 0
    let E : Space n × ℝ → ℝ := fun z => if d.bottom < z.2 then P z else 0
    HasDerivAt (fun t => ∫ v : ℝ,
      (∫ u : ℝ, E (x,u) * κ (v-u)) * κ (t-v))
      (∫ v : ℝ, (∫ u : ℝ, E (x,u) * κ (v-u)) * deriv κ (t-v)) t := by
  classical
  dsimp only
  let U := GeneralReference.continuation d.domain d.bottom
  let ψ := GeneralReference.compactObstacle d
  obtain ⟨u, hu, _hsuper, _hweak, hnonneg, hbound, _hzero, _hstrip, _hoff⟩ :=
    PParabolic.Internal.TierC.balayage_properties hn p (Or.inr hp)
      d.domain d.bottom ψ
  let P : Space n × ℝ → ℝ := fun z =>
    if hz : z ∈ U then
      (GeneralReference.balayage p d.domain d.bottom ψ ⟨z, hz⟩).toReal
    else 0
  let f : ℝ → ℝ := (Ioi d.bottom).indicator (fun s => P (x,s))
  have hf : AEStronglyMeasurable f volume := by
    simpa [f, P, U, ψ] using
      actual_zero_extended_section_measurable hn p hp d x hx
  have hboundψ : ∀ z, ψ.function z ≤ d.height := by
    intro z
    by_cases hz : z ∈ d.compactSet
    · simp [ψ, GeneralReference.compactObstacle, hz]
    · simp [ψ, GeneralReference.compactObstacle, hz, d.height_pos.le]
  have hupper : ∀ z ∈ U, u z ≤ d.height := hbound d.height hboundψ
  have hboundf : ∀ᵐ s ∂volume, ‖f s‖ ≤ d.height := by
    filter_upwards with s
    by_cases hs : d.bottom < s
    · have hvalue := hu ⟨(x,s), hx, hs⟩
      have hnonneg' := hnonneg (x,s) ⟨hx,hs⟩
      have hupper' := hupper (x,s) ⟨hx,hs⟩
      have hxs : (x,s) ∈ U := by exact ⟨hx, hs⟩
      have hreal : P (x,s) = u (x,s) := by
        calc
          P (x,s) = (GeneralReference.balayage p d.domain d.bottom ψ
              ⟨(x,s), hxs⟩).toReal := by simp [P, U, hxs]
          _ = u (x,s) := by
            simpa only [EReal.toReal_coe] using congrArg EReal.toReal hvalue.symm
      change ‖f s‖ ≤ d.height
      rw [show f s = P (x,s) by simp [f, hs], hreal, Real.norm_eq_abs,
        abs_of_nonneg hnonneg']
      exact hupper'
    ·
      rw [show f s = 0 by simp [f, hs], norm_zero]
      exact d.height_pos.le
  have hfp : MemLp f ∞ volume := memLp_top_of_bound hf d.height hboundf
  have hloc : LocallyIntegrable f volume := hfp.locallyIntegrable Fact.out
  simpa only [f, Set.indicator_apply, mem_Ioi] using
    PParabolic.Capacity.Internal.double_time_kernel_convolution_hasDerivAt
      f κ hloc hκ hcκ t
private theorem double_kernel_eq_nested_slabs
    (f κ η : ℝ → ℝ) (ε a c a' c' t : ℝ)
    (hκsupp : tsupport κ ⊆ Ioo (-ε) ε)
    (hηsupp : tsupport η ⊆ Ioo (-ε) ε)
    (hla : a + ε ≤ a') (huc : c' + ε ≤ c)
    (ht : t ∈ Ioo (a' + ε) (c' - ε)) :
    (∫ v : ℝ, (∫ u : ℝ, f u * κ (v-u)) * η (t-v)) =
      ∫ v in Ioo a' c', (∫ u in Ioo a c, f u * κ (v-u)) * η (t-v) := by
  have houter (v : ℝ) (hv : v ∉ Ioo a' c') :
      (∫ u : ℝ, f u * κ (v-u)) * η (t-v) = 0 := by
    have hvη : η (t-v) = 0 := by
      by_contra hne
      have hs := hηsupp (subset_tsupport η hne)
      rcases not_and_or.mp hv with hlo | hhi
      · have hv' : v ≤ a' := le_of_not_gt hlo
        linarith [hs.2, ht.1]
      · have hv' : c' ≤ v := le_of_not_gt hhi
        linarith [hs.1, ht.2]
    rw [hvη, mul_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero houter]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro v hv
  have hinner (u : ℝ) (hu : u ∉ Ioo a c) : f u * κ (v-u) = 0 := by
    have huκ : κ (v-u) = 0 := by
      by_contra hne
      have hs := hκsupp (subset_tsupport κ hne)
      rcases not_and_or.mp hu with hlo | hhi
      · have hu' : u ≤ a := le_of_not_gt hlo
        linarith [hs.2, hv.1, hla]
      · have hu' : c ≤ u := le_of_not_gt hhi
        linarith [hs.1, hv.2, huc]
    rw [huκ, mul_zero]
  change (∫ u : ℝ, f u * κ (v-u)) * η (t-v) =
    (∫ u in Ioo a c, f u * κ (v-u)) * η (t-v)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hinner]
/-- Both actual
double-kernel integrals of the fixed compact potential are jointly continuous
on the full general-reference carrier. -/
theorem actual_symmetric_double_convolution_continuous {n N : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val)
    (d : GeneralReference.CapacityDatum n)
    (lo hi : Fin N → Space n) (s T : Fin N → ℝ)
    (hInterior : ∀ j,
      (interior (Set.pi Set.univ (fun i : Fin n => Icc (lo j i) (hi j i)))).Nonempty)
    (hst : ∀ j, s j < T j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (lo j i) (hi j i)) ×ˢ Icc (s j) (T j)))
    (ε : ℝ) (hε : 0 < ε) (κ : ℝ → ℝ)
    (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hcκ : HasCompactSupport κ)
    (hκsupp : tsupport κ ⊆ Ioo (-ε) ε) :
    let U := GeneralReference.continuation d.domain d.bottom
    let D := d.domain.carrier
    let P : Space n × ℝ → ℝ := fun z => by
      classical
      exact if hz : z ∈ U then
        (GeneralReference.balayage p d.domain d.bottom
          (GeneralReference.compactObstacle d) ⟨z, hz⟩).toReal
      else 0
    let E : Space n × ℝ → ℝ := fun z => if d.bottom < z.2 then P z else 0
    let V : Space n × ℝ → ℝ := fun z => ∫ v : ℝ,
      (∫ u : ℝ, E (z.1,u) * κ (v-u)) * κ (z.2-v)
    let Dt : Space n × ℝ → ℝ := fun z => ∫ v : ℝ,
      (∫ u : ℝ, E (z.1,u) * κ (v-u)) * deriv κ (z.2-v)
    ContinuousOn V (D ×ˢ univ) ∧ ContinuousOn Dt (D ×ˢ univ) := by
  classical
  dsimp only
  let U := GeneralReference.continuation d.domain d.bottom
  let D := d.domain.carrier
  let P : Space n × ℝ → ℝ := fun z =>
    if hz : z ∈ U then
      (GeneralReference.balayage p d.domain d.bottom
        (GeneralReference.compactObstacle d) ⟨z, hz⟩).toReal
    else 0
  let E : Space n × ℝ → ℝ := fun z => if d.bottom < z.2 then P z else 0
  obtain ⟨u, hu, hspatial⟩ := spatial_continuity_off_bottoms
    hn p hp d lo hi s T hInterior hst hK
  obtain ⟨u₀, hu₀, _hsuper, _hweak, hnonneg₀, hbound₀, _hzero, _hstrip, _hoff⟩ :=
    PParabolic.Internal.TierC.balayage_properties hn p (Or.inr hp)
      d.domain d.bottom (GeneralReference.compactObstacle d)
  have hEq : ∀ z ∈ U, u z = u₀ z := by
    intro z hz
    apply EReal.coe_injective
    exact (hu ⟨z, hz⟩).trans (hu₀ ⟨z, hz⟩).symm
  have hψbound : ∀ z, (GeneralReference.compactObstacle d).function z ≤ d.height := by
    intro z
    by_cases hz : z ∈ d.compactSet
    · simp [GeneralReference.compactObstacle, hz]
    · simp [GeneralReference.compactObstacle, hz, d.height_pos.le]
  have hupper₀ := hbound₀ d.height hψbound
  have hpot (z : Space n × ℝ) (hz : z ∈ U) : P z = u z := by
    have hreal := congrArg EReal.toReal (hu ⟨z, hz⟩).symm
    simpa [P, U, hz] using hreal
  have hPbound (z : Space n × ℝ) (hz : z ∈ U) : ‖P z‖ ≤ d.height := by
    rw [hpot z hz, Real.norm_eq_abs, abs_of_nonneg (by
      rw [hEq z hz]
      exact hnonneg₀ z hz)]
    rw [hEq z hz]
    exact hupper₀ z hz
  have hDopen : IsOpen D := d.domain.geometry.1
  let k : ℝ → ℝ → ℝ := fun t v => κ (t-v)
  let kd : ℝ → ℝ → ℝ := fun t v => deriv κ (t-v)
  have hκ' : Continuous (deriv κ) := hκ.continuous_deriv (by norm_num)
  obtain ⟨C, hC⟩ := hκ.continuous.norm.bddAbove_range_of_hasCompactSupport hcκ.norm
  obtain ⟨C', hC'⟩ := hκ'.norm.bddAbove_range_of_hasCompactSupport hcκ.deriv.norm
  let L := max C 0
  let L' := max C' 0
  have hkbound (t v : ℝ) : ‖k t v‖ ≤ L :=
    le_trans (hC (Set.mem_range_self (t-v))) (le_max_left C 0)
  have hdbound (t v : ℝ) : ‖kd t v‖ ≤ L' :=
    le_trans (hC' (Set.mem_range_self (t-v))) (le_max_left C' 0)
  have hEsection (x : Space n) (hx : x ∈ D) :
      AEStronglyMeasurable
        ((Ioi d.bottom).indicator (fun v => P (x,v))) volume := by
    simpa [P, U, GeneralReference.continuation] using
      actual_zero_extended_section_measurable hn p hp d x hx
  have hEbound (x : Space n) (hx : x ∈ D) (v : ℝ) : ‖E (x,v)‖ ≤ d.height := by
    by_cases hv : d.bottom < v
    · have hvU : (x,v) ∈ U := ⟨hx,hv⟩
      simpa [E, hv] using hPbound (x,v) hvU
    · simp [E, hv, d.height_pos.le]
  have hkcont (v : ℝ) : Continuous (fun t => k t v) :=
    hκ.continuous.comp (continuous_id.sub continuous_const)
  have hkdcont (v : ℝ) : Continuous (fun t => kd t v) :=
    hκ'.comp (continuous_id.sub continuous_const)
  have hcore (a c a' c' : ℝ) :
      ContinuousOn (fun z : Space n × ℝ => ∫ v in Ioo a' c',
        (∫ w in Ioo a c, E (z.1,w) * κ (v-w)) * κ (z.2-v)) (D ×ˢ univ) ∧
      ContinuousOn (fun z : Space n × ℝ => ∫ v in Ioo a' c',
        (∫ w in Ioo a c, E (z.1,w) * κ (v-w)) * deriv κ (z.2-v)) (D ×ˢ univ) := by
    let μ := volume.restrict (Ioo a c)
    let ν := volume.restrict (Ioo a' c')
    have hbdd : Bornology.IsBounded (Ioo a c) := Metric.isBounded_Ioo _ _
    have hbdd' : Bornology.IsBounded (Ioo a' c') := Metric.isBounded_Ioo _ _
    let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hbdd.measure_lt_top.ne
    let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hbdd'.measure_lt_top.ne
    have hEm (x : Space n) (hx : x ∈ D) :
        AEStronglyMeasurable (fun v => E (x,v)) μ := by
      have hm : AEStronglyMeasurable
          ((Ioi d.bottom).indicator (fun v => P (x,v))) μ :=
        (hEsection x hx).mono_measure (show μ ≤ volume from Measure.restrict_le_self)
      have heq (v : ℝ) : E (x,v) = (Ioi d.bottom).indicator (fun t => P (x,t)) v := by
        by_cases hv : d.bottom < v
        · simp [E, P, U, D, GeneralReference.continuation, hx, hv]
        · simp [E, hv]
      exact hm.congr (Filter.Eventually.of_forall heq)
    have hEb (x : Space n) (hx : x ∈ D) :
        ∀ᵐ v ∂μ, ‖E (x,v)‖ ≤ d.height :=
      Filter.Eventually.of_forall (hEbound x hx)
    have hkm (t : ℝ) : AEStronglyMeasurable (k t) μ :=
      (hκ.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    have hkn (t : ℝ) : AEStronglyMeasurable (k t) ν :=
      (hκ.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    have hdn (t : ℝ) : AEStronglyMeasurable (kd t) ν :=
      (hκ'.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    have hkbm (t : ℝ) : ∀ᵐ v ∂μ, ‖k t v‖ ≤ L :=
      Filter.Eventually.of_forall (hkbound t)
    have hkbn (t : ℝ) : ∀ᵐ v ∂ν, ‖k t v‖ ≤ L :=
      Filter.Eventually.of_forall (hkbound t)
    have hdbn (t : ℝ) : ∀ᵐ v ∂ν, ‖kd t v‖ ≤ L' :=
      Filter.Eventually.of_forall (hdbound t)
    have hex : ∀ᵐ v ∂μ, ∀ j, v ≠ s j := by
      apply ae_all_iff.mpr
      intro j
      rw [ae_iff]
      have hz : μ {s j} = 0 := by simp [μ]
      simpa only [not_ne_iff, ofPred_eq_eq_singleton] using hz
    have hslice : ∀ᵐ v ∂μ, ContinuousOn (fun x => E (x,v)) D := by
      filter_upwards [hex] with v hv
      by_cases hvb : d.bottom < v
      · have hc := hspatial v hvb hv
        have heq : ∀ x ∈ D, E (x,v) = u (x,v) := by
          intro x hx
          simp only [E, hvb]
          exact hpot (x,v) ⟨hx,hvb⟩
        exact hc.congr (fun x hx => heq x hx)
      · simpa [E, hvb] using
          (continuousOn_const : ContinuousOn (fun _ : Space n => (0 : ℝ)) D)
    have htime : ∀ᵐ v ∂μ, Continuous (fun t => k t v) :=
      Filter.Eventually.of_forall hkcont
    have houter : ∀ᵐ v ∂ν, Continuous (fun t => k t v) :=
      Filter.Eventually.of_forall hkcont
    have htime' : ∀ᵐ v ∂ν, Continuous (fun t => kd t v) :=
      Filter.Eventually.of_forall hkdcont
    have hnonneg : 0 ≤ L := le_max_right C 0
    have hnonneg' : 0 ≤ L' := le_max_right C' 0
    have hv := PParabolic.Capacity.Internal.continuousOn_double_integral_two_bounded_kernels_two_measures
      D μ ν (fun x v => E (x,v)) k k d.height L L d.height_pos.le hnonneg
      hEm hkm hEb hkbm hkn hkbn houter hslice htime
    have hdt := PParabolic.Capacity.Internal.continuousOn_double_integral_two_bounded_kernels_two_measures
      D μ ν (fun x v => E (x,v)) k kd d.height L L' d.height_pos.le hnonneg
      hEm hkm hEb hkbm hdn hdbn htime' hslice htime
    exact ⟨by simpa [μ, ν, k] using hv, by simpa [μ, ν, k, kd] using hdt⟩
  have hVcont : ContinuousOn (fun z : Space n × ℝ =>
      ∫ v : ℝ, (∫ w : ℝ, E (z.1,w) * κ (v-w)) * κ (z.2-v))
      (D ×ˢ univ) := by
    apply continuousOn_of_forall_continuousAt
    intro z hz
    let a := z.2 - 4 * ε
    let c := z.2 + 4 * ε
    let a' := z.2 - 2 * ε
    let c' := z.2 + 2 * ε
    have hla : a + ε ≤ a' := by dsimp [a,a']; linarith
    have huc : c' + ε ≤ c := by dsimp [c,c']; linarith
    have hzt : z.2 ∈ Ioo (a' + ε) (c' - ε) := by
      dsimp [a',c']; constructor <;> linarith
    have hop : IsOpen (D ×ˢ Ioo (a' + ε) (c' - ε)) := hDopen.prod isOpen_Ioo
    have hlocal := (hcore a c a' c').1.mono
      (Set.prod_mono (Set.Subset.refl D)
        (Set.subset_univ (Ioo (a' + ε) (c' - ε))))
    have heq : ContinuousOn (fun w : Space n × ℝ =>
        ∫ v : ℝ, (∫ q : ℝ, E (w.1,q) * κ (v-q)) * κ (w.2-v))
        (D ×ˢ Ioo (a' + ε) (c' - ε)) := by
      apply hlocal.congr
      intro w hw
      exact double_kernel_eq_nested_slabs (fun q => E (w.1,q)) κ κ
        ε a c a' c' w.2 hκsupp hκsupp hla huc hw.2
    exact (heq z ⟨hz.1,hzt⟩).continuousAt (hop.mem_nhds ⟨hz.1,hzt⟩)
  have hDtcont : ContinuousOn (fun z : Space n × ℝ =>
      ∫ v : ℝ, (∫ w : ℝ, E (z.1,w) * κ (v-w)) * deriv κ (z.2-v))
      (D ×ˢ univ) := by
    apply continuousOn_of_forall_continuousAt
    intro z hz
    let a := z.2 - 4 * ε
    let c := z.2 + 4 * ε
    let a' := z.2 - 2 * ε
    let c' := z.2 + 2 * ε
    have hla : a + ε ≤ a' := by dsimp [a,a']; linarith
    have huc : c' + ε ≤ c := by dsimp [c,c']; linarith
    have hzt : z.2 ∈ Ioo (a' + ε) (c' - ε) := by
      dsimp [a',c']; constructor <;> linarith
    have hop : IsOpen (D ×ˢ Ioo (a' + ε) (c' - ε)) := hDopen.prod isOpen_Ioo
    have hlocal := (hcore a c a' c').2.mono
      (Set.prod_mono (Set.Subset.refl D)
        (Set.subset_univ (Ioo (a' + ε) (c' - ε))))
    have heq : ContinuousOn (fun w : Space n × ℝ =>
        ∫ v : ℝ, (∫ q : ℝ, E (w.1,q) * κ (v-q)) * deriv κ (w.2-v))
        (D ×ˢ Ioo (a' + ε) (c' - ε)) := by
      apply hlocal.congr
      intro w hw
      exact double_kernel_eq_nested_slabs (fun q => E (w.1,q)) κ (deriv κ)
        ε a c a' c' w.2 hκsupp (tsupport_deriv_subset.trans hκsupp) hla huc hw.2
    exact (heq z ⟨hz.1,hzt⟩).continuousAt (hop.mem_nhds ⟨hz.1,hzt⟩)
  exact ⟨hVcont, hDtcont⟩
end PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison

end
