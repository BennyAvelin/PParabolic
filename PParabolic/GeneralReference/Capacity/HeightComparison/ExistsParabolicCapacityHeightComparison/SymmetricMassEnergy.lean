/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
import PParabolic.FunctionSpaces.TimeDependent.SymmetricConvolution
public import PParabolic.GeneralReference.ContinuationPotential
public import PParabolic.GeneralReference.Continuation.BalayageOrder
import PParabolic.Capacity.Infrastructure.Necessity.BoxUnionSymmetricTimeConvolutionPinned
import PParabolic.GeneralReference.Capacity.HeightComparison.ExistsParabolicCapacityHeightComparison.SymmetricProfiles

public import PParabolic.GeneralReference.Capacity.HeightComparison.ExistsParabolicCapacityHeightComparison.SymmetricPairingAssembly
import PParabolic.GeneralReference.Capacity.HeightComparison.ExistsParabolicCapacityHeightComparison.BoxContact
import PParabolic.Capacity.Compact.PotentialEnergy
import PParabolic.Capacity.Infrastructure.Necessity.FiniteCubeUnionHeightMass

/-! Fixed finite-box, two-height symmetric mass-energy data for the parabolic capacity-height comparison. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter MeasureTheory
open ContinuousLinearMap
open scoped ENNReal Topology

namespace PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison

private theorem symmetric_compact_time_slab {n : ℕ}
    (d : GeneralReference.CapacityDatum n) :
    ∃ a c : ℝ, d.bottom < a ∧ a < c ∧
      d.compactSet ⊆ d.domain.carrier ×ˢ Ioo a c := by
  classical
  let S : Set ℝ := Prod.snd '' d.compactSet
  have hcompact : IsCompact S := d.isCompact.image continuous_snd
  have hstrict : ∀ t ∈ S, d.bottom < t := by
    rintro t ⟨z, hz, rfl⟩
    exact (d.subset hz).2.1
  obtain ⟨a₀, ha₀, hmin⟩ := hcompact.exists_forall_le' continuousOn_id hstrict
  let a := (d.bottom + a₀) / 2
  let c := max d.top (a + 1)
  refine ⟨a, c, ?_, ?_, ?_⟩
  · dsimp [a]
    linarith
  · dsimp [c]
    exact lt_of_lt_of_le (by dsimp [a]; linarith) (le_max_right _ _)
  · intro z hz
    have hz' := d.subset hz
    refine ⟨hz'.1, ?_⟩
    constructor
    · have ht := hmin z.2 ⟨z, hz, rfl⟩
      simp only [id_eq] at ht
      dsimp [a]
      linarith
    · exact lt_of_lt_of_le hz'.2.2 (le_max_left _ _)

private theorem symmetric_slab_data {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val)
    (d : GeneralReference.CapacityDatum n) (κ : ℝ → ℝ)
    (H : Space n × ℝ → HilbertVec n) (a c : ℝ) (θ : ℝ → ℝ)
    (_hKQ : d.compactSet ⊆ d.domain.carrier ×ˢ Ioo a c)
    (_hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (_hcθ : HasCompactSupport θ)
    (_hsθ : tsupport θ ⊆ Ioo a c)
    (_hθone : ∀ z ∈ d.compactSet, θ z.2 = 1)
    (h : PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison.symmetricTestAdmissibilitySlabOutput
      hn p hp d κ H a c θ) :
    let U := GeneralReference.continuation d.domain d.bottom
    let μ : Measure U := GeneralReference.continuationMeasure hn p (Or.inr hp) d
    μ.support ⊆ {z : U | z.val ∈ d.compactSet} ∧ μ Set.univ < ⊤ ∧
      Integrable (fun z : U =>
        (∫ v : ℝ, κ (z.val.2-v) *
          (∫ u : ℝ, κ (v-u) *
            if d.bottom < u then PParabolic.GeneralReference.compactBalayageToReal p d (z.val.1,u) else 0))) μ := by
  dsimp only [PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison.symmetricTestAdmissibilitySlabOutput]
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hSupport, hFinite, hIntegrable, _, _, _, _, _⟩
  exact ⟨hSupport, hFinite, hIntegrable⟩

private theorem symmetric_time_convolution_lower
    (κ f : ℝ → ℝ) (hκ : ContDiff ℝ (⊤ : ℕ∞) κ)
    (hcκ : HasCompactSupport κ) (hκint : Integrable κ volume)
    (hκnonneg : ∀ u, 0 ≤ κ u) (hsym : ∀ u, κ (-u) = κ u)
    (hmass : ∫ u, κ u = 1) (h : ℝ) (_hh : 0 < h)
    (hks : Function.support κ ⊆ Ioo (-h) h)
    (s T : ℝ) (hf : AEStronglyMeasurable f volume) (A B : ℝ)
    (_hA : 0 ≤ A) (_hB : 0 ≤ B)
    (hfb : ∀ t, 0 ≤ f t ∧ f t ≤ B)
    (hcontact : ∀ t, s < t → t ≤ T → A ≤ f t) :
    let V : ℝ → ℝ := fun t => ∫ u, κ u * f (t-u)
    Continuous V ∧ (∀ t, 0 ≤ V t ∧ V t ≤ B) ∧
      ∀ t, s ≤ t → t ≤ T-h → A/2 ≤ V t := by
  classical
  let V : ℝ → ℝ := fun t => ∫ u, κ u * f (t-u)
  have hfTop : MemLp f ∞ volume :=
    memLp_top_of_bound hf B (Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hfb t).1]
      exact (hfb t).2)
  have hfloc : LocallyIntegrable f volume := hfTop.locallyIntegrable Fact.out
  let Cκ : ℝ → ℝ := fun t => ∫ u, f u * κ (t-u)
  have hCκcont : Continuous Cκ :=
      (hcκ.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hfloc hκ).continuous
  have hVeq (t : ℝ) : V t = Cκ t := by
    have hshift := MeasureTheory.integral_sub_left_eq_self
      (fun u : ℝ => κ u * f (t-u)) volume t
    calc
      V t = ∫ u : ℝ, κ (t-u) * f u := by
        dsimp [V]
        simpa only [sub_sub_cancel] using hshift.symm
      _ = Cκ t := by
        apply integral_congr_ae
        filter_upwards [] with u
        exact mul_comm _ _
  have hVcont : Continuous V := hCκcont.congr fun t => (hVeq t).symm
  have hint (t : ℝ) : Integrable (fun u => κ u * f (t-u)) volume := by
    have hfshift : AEStronglyMeasurable (fun u => f (t-u)) volume :=
      hf.comp_measurePreserving (volume.measurePreserving_sub_left t)
    have hfbshift : ∀ᵐ u : ℝ ∂volume, ‖f (t-u)‖ ≤ B :=
      Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hfb _).1]
        exact (hfb _).2
    simpa only [smul_eq_mul, mul_comm] using hκint.bdd_mul hfshift hfbshift
  have hVbounds (t : ℝ) : 0 ≤ V t ∧ V t ≤ B := by
    constructor
    · exact integral_nonneg fun u => mul_nonneg (hκnonneg u) (hfb _).1
    · calc
        V t ≤ ∫ u, κ u * B := integral_mono (hint t) (hκint.mul_const B)
          (fun u => mul_le_mul_of_nonneg_left (hfb _).2 (hκnonneg u))
        _ = B := by rw [integral_mul_const, hmass, one_mul]
  have hhalf :=
    (PParabolic.Capacity.Internal.Necessity.symmetric_time_kernel_half_mass κ hκint hsym hmass).1
  have hlower (t : ℝ) (ht : s ≤ t) (htT : t ≤ T-h) : A/2 ≤ V t := by
    let lower : ℝ → ℝ := (Iio (0 : ℝ)).indicator (fun u => A * κ u)
    have hilower : Integrable lower volume :=
      (hκint.const_mul A).indicator measurableSet_Iio
    have hle : ∀ u, lower u ≤ κ u * f (t-u) := by
      intro u
      by_cases hu : u < 0
      · have hu' : u ∈ Iio (0 : ℝ) := hu
        rw [show lower u = A * κ u from indicator_of_mem hu' _]
        by_cases hκzero : κ u = 0
        · simp [hκzero]
        · have huSupp := hks hκzero
          have hlow : s < t-u := by linarith
          have hhigh : t-u ≤ T := by linarith [huSupp.1]
          nlinarith [mul_nonneg (hκnonneg u) (sub_nonneg.mpr (hcontact (t-u) hlow hhigh))]
      · have hu' : u ∉ Iio (0 : ℝ) := hu
        rw [show lower u = 0 from indicator_of_notMem hu' _]
        exact mul_nonneg (hκnonneg u) (hfb _).1
    have hI : (∫ u, lower u) = A/2 := by
      rw [show lower = (Iio (0 : ℝ)).indicator (fun u => A * κ u) from rfl,
        integral_indicator measurableSet_Iio, integral_const_mul, hhalf]
      ring
    calc
      A/2 = ∫ u, lower u := hI.symm
      _ ≤ V t := integral_mono hilower (hint t) hle
  exact ⟨hVcont, hVbounds, hlower⟩

private theorem symmetric_double_convolution_lower
    (κ f : ℝ → ℝ) (hκ : ContDiff ℝ (⊤ : ℕ∞) κ)
    (hcκ : HasCompactSupport κ) (hκint : Integrable κ volume)
    (hκnonneg : ∀ u, 0 ≤ κ u) (hsym : ∀ u, κ (-u) = κ u)
    (hmass : ∫ u, κ u = 1) (h : ℝ) (hh : 0 < h)
    (hks : Function.support κ ⊆ Ioo (-h) h)
    (s T : ℝ) (hf : AEStronglyMeasurable f volume) (A B : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hfb : ∀ t, 0 ≤ f t ∧ f t ≤ B)
    (hcontact : ∀ t, s < t → t ≤ T → A ≤ f t) :
    ∀ t, s ≤ t → t ≤ T-2*h → A/4 ≤
      ∫ u, κ u * (∫ v, κ v * f (t-u-v)) := by
  let V : ℝ → ℝ := fun t => ∫ u, κ u * f (t-u)
  obtain ⟨hVcont, hVbounds, hVlower⟩ :=
    symmetric_time_convolution_lower κ f hκ hcκ hκint hκnonneg hsym
      hmass h hh hks s T hf A B hA hB hfb hcontact
  have hcontactV : ∀ t, s < t → t ≤ T-h → A/2 ≤ V t := by
    intro t ht htT
    exact hVlower t ht.le htT
  obtain ⟨_hWcont, _hWbounds, hWlower⟩ :=
    symmetric_time_convolution_lower κ V hκ hcκ hκint hκnonneg hsym
      hmass h hh hks s (T-h) hVcont.aestronglyMeasurable (A/2) B (by linarith) hB
      hVbounds hcontactV
  intro t ht htT
  have htop : t ≤ (T-h)-h := by linarith
  have h := hWlower t ht htop
  calc
    A/4 = (A/2)/2 := by ring
    _ ≤ ∫ u, κ u * V (t-u) := h

private theorem symmetric_double_lower_at_box {n N : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val)
    (d : GeneralReference.CapacityDatum n) (κ : ℝ → ℝ)
    (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hcκ : HasCompactSupport κ)
    (hκint : Integrable κ volume)
    (hκnonneg : ∀ t, 0 ≤ κ t) (hκmass : ∫ t, κ t = 1)
    (hκeven : ∀ t, κ (-t) = κ t) (ε : ℝ) (hε : 0 < ε)
    (hκsupport : Function.support κ ⊆ Ioo (-ε) ε)
    (j : Fin N) (lo hi : Fin N → Space n) (s T : Fin N → ℝ)
    (hst : ∀ j, s j < T j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (lo j i) (hi j i)) ×ˢ Icc (s j) (T j)))
    (hContact : ∀ j (z : GeneralReference.continuation d.domain d.bottom),
      z.val ∈ Set.pi Set.univ (fun i : Fin n => Icc (lo j i) (hi j i)) ×ˢ Ioc (s j) (T j) →
      GeneralReference.balayage p d.domain d.bottom (GeneralReference.compactObstacle d) z =
        (d.height : EReal))
    (x : Space n) (hx : x ∈ Set.pi Set.univ (fun i : Fin n => Icc (lo j i) (hi j i)))
    (t : ℝ) (hts : s j ≤ t) (htt : t ≤ T j - 2 * ε) :
    d.height / 4 ≤
      ∫ v : ℝ, κ (t-v) *
        (∫ u : ℝ, κ (v-u) *
          if d.bottom < u then PParabolic.GeneralReference.compactBalayageToReal p d (x,u) else 0) := by
  classical
  let P := PParabolic.GeneralReference.compactBalayageToReal p d
  let f : ℝ → ℝ := fun r => if d.bottom < r then P (x,r) else 0
  have hxD : x ∈ d.domain.carrier := by
    have hKbox : (x, s j) ∈ d.compactSet := by
      rw [hK]
      exact Set.mem_iUnion.mpr ⟨j, ⟨hx, ⟨le_rfl, (hst j).le⟩⟩⟩
    exact (d.subset hKbox).1
  have hfAES : AEStronglyMeasurable f volume := by
    have hmeas := PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison.actual_zero_extended_section_measurable hn p hp d x hxD
    have heq : f = (Ioi d.bottom).indicator (fun r => P (x,r)) := by
      funext r
      by_cases hr : d.bottom < r
      · simp [f, P, PParabolic.GeneralReference.compactBalayageToReal, GeneralReference.continuation, hxD, hr]
      · simp [f, hr]
    exact hmeas.congr (Eventually.of_forall (fun r => (congrFun heq r).symm))
  have hsource := PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison.symmetric_actual_source_facts hn p hp d
  have hfb : ∀ r, 0 ≤ f r ∧ f r ≤ d.height := by
    intro r
    by_cases hr : d.bottom < r
    · have hp := hsource.1 (x,r) ⟨hxD, hr⟩
      simpa [f, hr, P] using hp
    · simp [f, hr, P, PParabolic.GeneralReference.compactBalayageToReal, d.height_pos.le]
  have hcontact : ∀ r, s j < r → r ≤ T j → d.height ≤ f r := by
    intro r hsr hrT
    have hKbox : (x,r) ∈ d.compactSet := by
      rw [hK]
      exact Set.mem_iUnion.mpr ⟨j, ⟨hx, ⟨hsr.le, hrT⟩⟩⟩
    have hz := d.subset hKbox
    have hbr : d.bottom < r := hz.2.1
    have hU : (x,r) ∈ GeneralReference.continuation d.domain d.bottom := ⟨hz.1, hbr⟩
    have hbal : GeneralReference.balayage p d.domain d.bottom
        (GeneralReference.compactObstacle d) ⟨(x,r), hU⟩ = (d.height : EReal) :=
      hContact j ⟨(x,r), hU⟩ ⟨hx, ⟨hsr, hrT⟩⟩
    have hP : P (x,r) = d.height := by
      dsimp [P, PParabolic.GeneralReference.compactBalayageToReal]
      rw [dif_pos hU, hbal]
      simp
    simpa [f, hbr, P] using le_of_eq hP.symm
  let V : ℝ → ℝ := fun τ => ∫ u : ℝ, κ u * f (τ-u)
  let W : ℝ → ℝ := fun τ => ∫ v : ℝ, κ v * V (τ-v)
  have hinner (v : ℝ) :
      (∫ u : ℝ, κ (v-u) *
        (if d.bottom < u then P (x,u) else 0)) = V v := by
    have hshift := MeasureTheory.integral_sub_left_eq_self
      (fun u : ℝ => κ u * f (v-u)) volume v
    simpa only [f, V, sub_sub_cancel, smul_eq_mul] using hshift
  have hdouble :
      (∫ v : ℝ, κ (t-v) *
        (∫ u : ℝ, κ (v-u) *
          (if d.bottom < u then P (x,u) else 0))) = W t := by
    calc
      _ = ∫ v : ℝ, κ (t-v) * V v := by
        apply integral_congr_ae
        filter_upwards [] with v
        rw [hinner v]
      _ = W t := by
        have hshift := MeasureTheory.integral_sub_left_eq_self
          (fun v : ℝ => κ v * V (t-v)) volume t
        simpa only [W, sub_sub_cancel, smul_eq_mul] using hshift
  have hlower := symmetric_double_convolution_lower κ f hκ hcκ hκint
    hκnonneg hκeven hκmass ε hε hκsupport (s j) (T j) hfAES d.height d.height
    d.height_pos.le d.height_pos.le hfb
    hcontact
    t (by linarith [hts]) htt
  rw [hdouble]
  exact hlower

/-- (manuscript, `nproof:height-comparison-ball`):
for one finite-box family, the same general-domain profiles and canonical
continuation measures satisfy the symmetric height-`λ` lower energy bound and
the  coefficient-two unit-height upper energy bound. -/
theorem symmetric_mass_energy {n N : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val)
    (d : GeneralReference.CapacityDatum n) (lambda : ℝ)
    (hlambda : 0 < lambda ∧ lambda ≤ 1)
    (lo hi : Fin N → Space n) (s T : Fin N → ℝ)
    (hInterior : ∀ j,
      (interior (Set.pi Set.univ (fun i : Fin n => Icc (lo j i) (hi j i)))).Nonempty)
    (hst : ∀ j, s j < T j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (lo j i) (hi j i)) ×ˢ Icc (s j) (T j))) :
    let dLam : GeneralReference.CapacityDatum n :=
      { d with height := lambda, height_pos := hlambda.1 }
    let d₁ : GeneralReference.CapacityDatum n :=
      { d with height := 1, height_pos := by norm_num }
    let U := GeneralReference.continuation d.domain d.bottom
    ∃ HLam : Space n × ℝ → HilbertVec n,
      ∃ fLam : ℝ → FunctionSpaces.DirichletSpace hn p d.domain.geometry.1
        d.domain.geometry.2.2.1,
        ∃ u₁ : Space n × ℝ → ℝ,
          ∃ H₁ : Space n × ℝ → HilbertVec n,
            IsWeakSupersolutionWith p U (PParabolic.GeneralReference.compactBalayageToReal p dLam) HLam ∧
            Integrable (fun z => ‖HLam z‖ ^ p.val) (volume.restrict U) ∧
            MemLp fLam p.q volume ∧
            (∀ᵐ t ∂volume.restrict (Ioi d.bottom),
              (((fLam t).scalarLp : Space n → ℝ) =ᵐ[
                FunctionSpaces.spatialMeasure d.domain.carrier]
                  fun x => PParabolic.GeneralReference.compactBalayageToReal p dLam (x,t)) ∧
              ((fLam t).gradientLp : Space n → HilbertVec n) =ᵐ[
                FunctionSpaces.spatialMeasure d.domain.carrier] fun x => HLam (x,t)) ∧
            (∀ z : U,
              u₁ z.val = GeneralReference.continuationPotential hn p (Or.inr hp) d₁ z) ∧
            IsWeakSupersolution p U u₁ ∧
            Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u₁ H₁ ∧
            (ENNReal.ofReal (lambda / 4) *
              GeneralReference.continuationMeasure hn p (Or.inr hp) dLam Set.univ ≤
                ∫⁻ z, ENNReal.ofReal (‖HLam z‖ ^ p.val) ∂volume.restrict U) ∧
            (∫⁻ z, ENNReal.ofReal (‖H₁ z‖ ^ p.val) ∂volume.restrict U ≤
              2 * GeneralReference.continuationMeasure hn p (Or.inr hp) d₁ Set.univ) := by
  classical
  dsimp only
  let dLam : GeneralReference.CapacityDatum n :=
    { d with height := lambda, height_pos := hlambda.1 }
  let d₁ : GeneralReference.CapacityDatum n :=
    { d with height := 1, height_pos := by norm_num }
  let U : Set (Space n × ℝ) := GeneralReference.continuation d.domain d.bottom
  let μLam : Measure U := GeneralReference.continuationMeasure hn p (Or.inr hp) dLam
  let μ₁ : Measure U := GeneralReference.continuationMeasure hn p (Or.inr hp) d₁

  obtain ⟨HLam, fLam, hLamData, hLamRest⟩ :=
    PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison.symmetric_test_admissibility hn p hp dLam lo hi s T hInterior hst hK
  dsimp only at hLamRest
  rcases hLamRest with ⟨_hSlab, hExistsCutoff, _hFixedPairing, hLimit⟩
  obtain ⟨hContact, _hTubes, hTopNull⟩ :=
    PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison.box_contact hn p hp dLam lo hi s T hInterior hst hK
  obtain ⟨a, c, hba, hac, hKQ⟩ := symmetric_compact_time_slab dLam

  let κ := PParabolic.FunctionSpaces.Evolution.smoothSymmetricProbabilityKernel
  have hκspec (ε : ℝ) (hε : 0 < ε) := PParabolic.FunctionSpaces.Evolution.smoothSymmetricProbabilityKernel_spec ε hε
  have hLimitKernel := hLimit κ
    (fun ε hε => (hκspec ε hε).1)
    (fun ε hε => (hκspec ε hε).2.1)
    (fun ε hε t => (hκspec ε hε).2.2.2.2.1 t)
    (fun ε hε t => (hκspec ε hε).2.2.1 t)
    (fun ε hε => (hκspec ε hε).2.2.2.1)
    (fun ε hε => (hκspec ε hε).2.2.2.2.2)
  have hLimitEnergy := hLimitKernel.2

  let ε : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1)
  have hεZero : Tendsto ε atTop (𝓝 (0 : ℝ)) := by
    simpa [ε] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hεPositive : ∀ᶠ m : ℕ in atTop, 0 < ε m :=
    Eventually.of_forall fun m => by positivity
  have hεWithin : Tendsto ε atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hεZero, hεPositive⟩
  have hEnergyLimit : Tendsto
      (fun m => ∫ z : U,
        (∫ v : ℝ, κ (ε m) (z.val.2-v) *
          (∫ u : ℝ, κ (ε m) (v-u) *
            if d.bottom < u then PParabolic.GeneralReference.compactBalayageToReal p dLam (z.val.1,u) else 0))
        ∂μLam) atTop
      (𝓝 (∫ z in U, ‖HLam z‖ ^ p.val)) := by
    have h := hLimitEnergy.comp hεWithin
    exact h.congr' (Eventually.of_forall fun m => by
      simp [ε, μLam, U, dLam, Function.comp_apply])

  have hSlabData : ∀ m : ℕ,
      (let κm := κ (ε m)
       let V : U → ℝ := fun z =>
        ∫ v : ℝ, κm (z.val.2-v) *
          (∫ u : ℝ, κm (v-u) *
            if d.bottom < u then PParabolic.GeneralReference.compactBalayageToReal p dLam (z.val.1,u) else 0)
       Integrable V μLam) := by
    intro m
    have he : 0 < ε m := by positivity
    obtain ⟨θ, hθ, hcθ, hsθ, hθone, hslab⟩ := hExistsCutoff (ε m) he (κ (ε m))
      (hκspec (ε m) he).1
      (hκspec (ε m) he).2.1
      (fun t => (hκspec (ε m) he).2.2.2.2.1 t)
      (fun t => (hκspec (ε m) he).2.2.1 t)
      (hκspec (ε m) he).2.2.2.1
      (hκspec (ε m) he).2.2.2.2.2
      a c hba hac hKQ
    have hdata := symmetric_slab_data hn p hp dLam (κ (ε m)) HLam a c θ
      hKQ hθ hcθ hsθ hθone hslab
    simpa [μLam, U] using hdata.2.2

  have hFirstData :
      (let κ₁ := κ (ε 0)
       let V : U → ℝ := fun z =>
        ∫ v : ℝ, κ₁ (z.val.2-v) *
          (∫ u : ℝ, κ₁ (v-u) *
            if d.bottom < u then PParabolic.GeneralReference.compactBalayageToReal p dLam (z.val.1,u) else 0)
       (GeneralReference.continuationMeasure hn p (Or.inr hp) dLam).support ⊆
          {z : U | z.val ∈ dLam.compactSet} ∧
       (GeneralReference.continuationMeasure hn p (Or.inr hp) dLam) Set.univ < ⊤ ∧
       Integrable V (GeneralReference.continuationMeasure hn p (Or.inr hp) dLam)) := by
    have he : 0 < ε 0 := by positivity
    obtain ⟨θ, hθ, hcθ, hsθ, hθone, hslab⟩ := hExistsCutoff (ε 0) he (κ (ε 0))
      (hκspec (ε 0) he).1
      (hκspec (ε 0) he).2.1
      (fun t => (hκspec (ε 0) he).2.2.2.2.1 t)
      (fun t => (hκspec (ε 0) he).2.2.1 t)
      (hκspec (ε 0) he).2.2.2.1
      (hκspec (ε 0) he).2.2.2.2.2
      a c hba hac hKQ
    exact symmetric_slab_data hn p hp dLam (κ (ε 0)) HLam a c θ
      hKQ hθ hcθ hsθ hθone hslab
  rcases hFirstData with ⟨hSupport, hMassFinite, _hFirstIntegrable⟩
  have _hFinite : IsFiniteMeasure μLam := ⟨by simpa [μLam] using hMassFinite⟩

  let Top : Fin N → Set U := fun j =>
    Subtype.val ⁻¹' ((Set.pi Set.univ (fun i : Fin n => Icc (lo j i) (hi j i))) ×ˢ
      ({T j} : Set ℝ))
  have hnotTop : ∀ j, ∀ᵐ z : U ∂μLam, z ∉ Top j := by
    intro j
    have hTopZero : μLam (Top j) = 0 := by
      dsimp [Top, μLam]
      exact hTopNull j
    rw [ae_iff]
    simpa [Classical.not_not] using hTopZero
  have hnotTopAll : ∀ᵐ z : U ∂μLam, ∀ j, z ∉ Top j :=
    ae_all_iff.mpr hnotTop
  have hsupportAE : ∀ᵐ z : U ∂μLam, z.val ∈ dLam.compactSet := by
    filter_upwards [μLam.support_mem_ae] with z hz
    exact hSupport hz

  let Vseq : ℕ → U → ℝ := fun m z =>
    ∫ v : ℝ, κ (ε m) (z.val.2-v) *
      (∫ u : ℝ, κ (ε m) (v-u) *
        if d.bottom < u then PParabolic.GeneralReference.compactBalayageToReal p dLam (z.val.1,u) else 0)
  let Fseq : ℕ → U → ℝ≥0∞ := fun m z => ENNReal.ofReal (Vseq m z)
  have hVIntegrable (m : ℕ) : Integrable (Vseq m) μLam := by
    simpa [Vseq, μLam, U] using hSlabData m
  have hVnonneg (m : ℕ) : 0 ≤ᵐ[μLam] Vseq m := by
    filter_upwards [] with z
    apply integral_nonneg
    intro v
    apply mul_nonneg ((hκspec (ε m) (by positivity)).2.2.1 _)
    apply integral_nonneg
    intro u
    by_cases hu : d.bottom < u
    · have hzD : z.val.1 ∈ d.domain.carrier := z.property.1
      have hP := (PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison.symmetric_actual_source_facts hn p hp dLam).1
        (z.val.1,u) ⟨hzD, hu⟩
      simp only [hu, if_pos]
      exact mul_nonneg ((hκspec (ε m) (by positivity)).2.2.1 _) hP.1
    · simp [hu]
  have hFmeas : ∀ m, AEMeasurable (Fseq m) μLam := by
    intro m
    exact ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      (hVIntegrable m).aestronglyMeasurable.aemeasurable

  have hpointwise : ∀ᵐ z : U ∂μLam,
      ENNReal.ofReal (lambda/4) ≤ liminf (fun m => Fseq m z) atTop := by
    filter_upwards [hsupportAE, hnotTopAll] with z hzK hzTop
    have hzK' : z.val ∈ dLam.compactSet := hzK
    rw [hK] at hzK'
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hzK'
    have htlt : z.val.2 < T j := by
      by_contra hnot
      have heq : z.val.2 = T j := le_antisymm hj.2.2 (le_of_not_gt hnot)
      have hmem : z ∈ Top j := by
        change z.val ∈ _ ×ˢ ({T j} : Set ℝ)
        exact ⟨hj.1, heq⟩
      exact hzTop j hmem
    have hgap : 0 < T j - z.val.2 := sub_pos.mpr htlt
    have hsmall := hεZero.eventually (Iio_mem_nhds (half_pos hgap))
    have hevent : ∀ᶠ m : ℕ in atTop, ε m < (T j-z.val.2)/2 := by
      simpa [ε] using hsmall
    have hseqLower : ∀ᶠ m : ℕ in atTop,
        ENNReal.ofReal (lambda/4) ≤ Fseq m z := by
      filter_upwards [hevent] with m hm
      have hεm : 0 < ε m := by positivity
      have htop : z.val.2 ≤ T j - 2 * ε m := by linarith
      have hbox := symmetric_double_lower_at_box hn p hp dLam (κ (ε m))
        (hκspec (ε m) hεm).1 (hκspec (ε m) hεm).2.1
        ((hκspec (ε m) hεm).1.continuous.integrable_of_hasCompactSupport
          (hκspec (ε m) hεm).2.1)
        (fun t => (hκspec (ε m) hεm).2.2.1 t)
        (hκspec (ε m) hεm).2.2.2.1
        (fun t => (hκspec (ε m) hεm).2.2.2.2.1 t)
        (ε m) hεm (Set.Subset.trans (subset_tsupport _) ((hκspec (ε m) hεm).2.2.2.2.2))
        j lo hi s T hst hK hContact z.val.1 hj.1 z.val.2 hj.2.1 htop
      have hreal : lambda/4 ≤ Vseq m z := by
        simpa [Vseq, dLam, μLam, U, PParabolic.GeneralReference.compactBalayageToReal] using hbox
      exact ENNReal.ofReal_le_ofReal hreal
    exact le_liminf_of_le (by isBoundedDefault) hseqLower

  have hFatou :
      (∫⁻ z : U, liminf (fun m => Fseq m z) atTop ∂μLam) ≤
        liminf (fun m => ∫⁻ z : U, Fseq m z ∂μLam) atTop :=
    MeasureTheory.lintegral_liminf_le' hFmeas
  have hRealEnergySeq : Tendsto
      (fun m => ∫ z : U, Vseq m z ∂μLam) atTop
      (𝓝 (∫ z in U, ‖HLam z‖ ^ p.val)) := by
    simpa [Vseq, ε, μLam, U, dLam] using hEnergyLimit
  have hOfRealSeq : ∀ m,
      (∫⁻ z : U, Fseq m z ∂μLam) =
        ENNReal.ofReal (∫ z : U, Vseq m z ∂μLam) := by
    intro m
    rw [ofReal_integral_eq_lintegral_ofReal (hVIntegrable m) (hVnonneg m)]
  have hEnnEnergySeq : Tendsto
      (fun m => ∫⁻ z : U, Fseq m z ∂μLam) atTop
      (𝓝 (ENNReal.ofReal (∫ z in U, ‖HLam z‖ ^ p.val))) := by
    have hcont : Tendsto ENNReal.ofReal
        (𝓝 (∫ z in U, ‖HLam z‖ ^ p.val))
        (𝓝 (ENNReal.ofReal (∫ z in U, ‖HLam z‖ ^ p.val))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto
    exact (hcont.comp hRealEnergySeq).congr' (Eventually.of_forall fun m => (hOfRealSeq m).symm)
  have hLambdaEnergy :
      ENNReal.ofReal (lambda/4) * μLam Set.univ ≤
        ∫⁻ z in U, ENNReal.ofReal (‖HLam z‖ ^ p.val) ∂volume := by
    have hconst : (∫⁻ z : U, ENNReal.ofReal (lambda/4) ∂μLam) =
        ENNReal.ofReal (lambda/4) * μLam Set.univ := by
      simp [lintegral_const]
    have hmain := calc
        (∫⁻ z : U, ENNReal.ofReal (lambda/4) ∂μLam)
            ≤ ∫⁻ z : U, liminf (fun m => Fseq m z) atTop ∂μLam :=
          lintegral_mono_ae hpointwise
        _ ≤ liminf (fun m => ∫⁻ z : U, Fseq m z ∂μLam) atTop := hFatou
        _ = ENNReal.ofReal (∫ z in U, ‖HLam z‖ ^ p.val) := hEnnEnergySeq.liminf_eq
    rw [hconst] at hmain
    have henergyReal : Integrable (fun z => ‖HLam z‖ ^ p.val) (volume.restrict U) := hLamData.2.1
    have henergyNonneg : 0 ≤ᵐ[volume.restrict U] fun z => ‖HLam z‖ ^ p.val :=
      ae_of_all _ fun z => Real.rpow_nonneg (norm_nonneg _) _
    rw [ofReal_integral_eq_lintegral_ofReal henergyReal henergyNonneg] at hmain
    exact hmain

  obtain ⟨u₁, H₁, _hCylinder, hContinuation, hWeak, hCoherent, _hIdentity,
    _hSupport, _hTruncation, _hEnergyIntegrable, _hEnergyRealBound, hEnergyUpper,
    _hFiniteHorizon, _hMass⟩ :=
      PParabolic.GeneralReference.continuationPotential_energy_le_mul_mass_unitHeight hn p (Or.inr hp) d
  have hOneEnergyUpper :
      (∫⁻ z, ENNReal.ofReal (‖H₁ z‖ ^ p.val) ∂volume.restrict U) ≤ 2 * μ₁ Set.univ := by
    dsimp only at hEnergyUpper
    calc
      (∫⁻ z, ENNReal.ofReal (‖H₁ z‖ ^ p.val) ∂volume.restrict U) ≤
          essSup (fun t => ∫⁻ x in d.domain.carrier,
            ENNReal.ofReal ((1/2 : ℝ) * u₁ (x,t)^2))
              (volume.restrict (Ioi d.bottom)) +
            ∫⁻ z, ENNReal.ofReal (‖H₁ z‖ ^ p.val) ∂volume.restrict U := by
        exact le_add_left le_rfl
      _ ≤ 2 * μ₁ Set.univ := by simpa [μ₁, U, d₁] using hEnergyUpper

  refine ⟨HLam, fLam, u₁, H₁, hLamData.1, hLamData.2.1, hLamData.2.2.1,
    hLamData.2.2.2, hContinuation, hWeak, hCoherent, ?_, ?_⟩
  · simpa [μLam] using hLambdaEnergy
  · simpa [μ₁] using hOneEnergyUpper

end PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison

end
