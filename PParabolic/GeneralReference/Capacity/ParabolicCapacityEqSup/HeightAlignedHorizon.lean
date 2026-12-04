/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.Capacity.ParabolicCapacityEqSup.HeightSourceProfiles
public import PParabolic.GeneralReference.HasZeroReferenceValues
public import PParabolic.Equation.Weak.LocalSobolevCoherence
import PParabolic.Equation.Weak.Basic.Integrability
import PParabolic.Equation.Weak.Basic.Restriction
public import PParabolic.FunctionSpaces.Sobolev.SobolevZero
import PParabolic.Analysis.TestFunctions.SmoothFunctionalMeasure
import PParabolic.Equation.Operator.Euler.FluxPairing
import PParabolic.Regularity.Moser.Cutoff.Measures

/-! # Height aligned horizon

Proof-specific zero-trace and signed Riesz pairing data for the fixed-height
parabolic-capacity comparison.
-/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace PParabolic.Internal.TierC.ParabolicCapacityEqSup


/-- Slice-gradient alignment along the common horizon. -/
private theorem height_mass_aligned_profile_gradient_sections
    {n : ℕ} (p : Exponent) {D : Set (Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) {b T : ℝ}
    (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (hE : Equation.LocalEnergy.Weak.HasEnergyOn p D b T u G)
    (w : ℝ → FunctionSpaces.ZeroTraceClass p hD)
    (hwval : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ((w t).val.fst : Space n → ℝ) =ᵐ[volume.restrict D]
        fun x => u (x,t)) :
    ∀ᵐ t ∂volume.restrict (Ioo b T),
      (w t).val.snd =ᵐ[volume.restrict D] fun x => G (x,t) := by
  obtain ⟨z, hz, hzsec⟩ :=
    Equation.LocalEnergy.Weak.HasEnergyOn.Internal.exists_profile hD hDb hE
  filter_upwards [hwval, hzsec] with t hwt ⟨hzu, hzg⟩
  have hsobValue :
      (FunctionSpaces.ZeroTraceClass.toSobolev p hD (w t)).val.fst =
        (z t).val.fst := by
    apply Lp.ext
    exact hwt.trans hzu.symm
  have hsob : FunctionSpaces.ZeroTraceClass.toSobolev p hD (w t) = z t :=
    Sobolev.value_injective p hD hsobValue
  have hgradLp : (w t).val.snd = (z t).val.snd := by
    have h := congrArg (fun q : Sobolev p hD => q.val.snd) hsob
    change (w t).val.snd = (z t).val.snd at h
    exact h
  exact (Lp.ext_iff.mp hgradLp).trans hzg

/-- The source and obstacle zero-trace profiles, the finite-horizon flux
membership, and the signed Riesz identity on compact tests. -/
theorem height_mass_aligned_horizon
    {n : ℕ} (p : Exponent) (d : GeneralReference.CapacityDatum n)
    (ν : Measure (GeneralReference.continuation d.domain d.bottom))
    (u v : Space n × ℝ → ℝ)
    (hA : (ν, u) ∈ sourceFiniteProfileClass p d)
    (μ : Measure (GeneralReference.continuation d.domain d.bottom))
    (hVRiesz : IsRieszMeasure p
      (GeneralReference.continuation d.domain d.bottom) v μ)
    (hvzero : GeneralReference.HasZeroReferenceValues p d.domain d.bottom v)
    {T : ℝ} (hT : d.bottom < T)
    (Gsrc Gobs : Space n × ℝ → HilbertVec n)
    (hsrcEnergy : Equation.LocalEnergy.Weak.HasEnergyOn p d.domain.carrier
      d.bottom T u Gsrc)
    (hobsEnergy : Equation.LocalEnergy.Weak.HasEnergyOn p d.domain.carrier
      d.bottom T v Gobs) :
    let D := d.domain.carrier
    let Q := PParabolic.spaceTimeCylinder D d.bottom T
    let Ω := GeneralReference.continuation d.domain d.bottom
    let w : Space n × ℝ → ℝ := fun z => u z - v z
    let g : Space n × ℝ → HilbertVec n := fun z => Gsrc z - Gobs z
    let A : Space n × ℝ → HilbertVec n := fun z =>
      Equation.pFlux p (Gsrc z) - Equation.pFlux p (Gobs z)
    (∀ᵐ t ∂volume.restrict (Ioo d.bottom T),
      ∃ s : FunctionSpaces.W10pFunction D p.q,
        (fun x => w (x,t)) =ᵐ[FunctionSpaces.spatialMeasure D]
          s.toW1pFunction.toFun ∧
        (fun x => g (x,t)) =ᵐ[FunctionSpaces.spatialMeasure D]
          fun x => HilbertVec.ofVec (s.toW1pFunction.grad x)) ∧
    MemLp A p.dual.q (volume.restrict Q) ∧
    ∀ f : Analysis.smoothTestSubmodule Q,
      Integrable
        (fun z : Space n × ℝ =>
          -w z * Equation.LocalEnergy.Weak.testTimeDerivative f.val z +
            inner ℝ (A z) (Equation.LocalEnergy.Weak.testSpatialGradient f.val z))
        (volume.restrict Q) ∧
      Integrable (fun z : Ω => f.val z.val) ν ∧
      Integrable (fun z : Ω => f.val z.val) μ ∧
      (∫ z in Q,
        -w z * Equation.LocalEnergy.Weak.testTimeDerivative f.val z +
          inner ℝ (A z) (Equation.LocalEnergy.Weak.testSpatialGradient f.val z)) =
        (∫ z : Ω, f.val z.val ∂ν) - (∫ z : Ω, f.val z.val ∂μ) := by
  classical
  let D := d.domain.carrier
  let Q := PParabolic.spaceTimeCylinder D d.bottom T
  let Ω := GeneralReference.continuation d.domain d.bottom
  let w : Space n × ℝ → ℝ := fun z => u z - v z
  let g : Space n × ℝ → HilbertVec n := fun z => Gsrc z - Gobs z
  let A : Space n × ℝ → HilbertVec n := fun z =>
    Equation.pFlux p (Gsrc z) - Equation.pFlux p (Gobs z)
  rcases hA with
    ⟨_hνlocal, _hνregular, _hνsupport, _hubound, _huLocal, Gν,
      hGν, hνtests, _hutrace, hprofiles⟩
  rcases hVRiesz with ⟨_hμlocal, _hμregular, Gμ, hGμ, hμtests⟩
  rcases hvzero with ⟨_hvmeas, ⟨wV, hwV, hVval⟩, _haverage⟩
  obtain ⟨wU, hwU, hUval⟩ := hprofiles T hT
  have htimeSub : Ioo d.bottom T ⊆ Ioi d.bottom := fun _ ht => ht.1
  have htimeMeasure : volume.restrict (Ioo d.bottom T) ≤
      volume.restrict (Ioi d.bottom) := Measure.restrict_mono htimeSub le_rfl
  have hwVT : MemLp wV p.q (volume.restrict (Ioo d.bottom T)) :=
    hwV.mono_measure htimeMeasure
  have hVvalT : ∀ᵐ t ∂volume.restrict (Ioo d.bottom T),
      ((wV t).val.fst : Space n → ℝ) =ᵐ[
        FunctionSpaces.spatialMeasure D] fun x => v (x,t) :=
    hVval.filter_mono (ae_mono htimeMeasure)
  have hgradU := height_mass_aligned_profile_gradient_sections p
    d.domain.geometry.1 d.domain.geometry.2.2.1 u Gsrc hsrcEnergy wU hUval
  have hgradV := height_mass_aligned_profile_gradient_sections p
    d.domain.geometry.1 d.domain.geometry.2.2.1 v Gobs hobsEnergy wV hVvalT
  have hQMeasure : Equation.LocalEnergy.Weak.cylinderMeasure D d.bottom T =
      volume.restrict Q := by
    rw [Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
    rfl
  have hQΩ : Q ⊆ Ω := by
    intro z hz
    exact ⟨hz.1, hz.2.1⟩
  have hfluxSrc := Equation.Internal.memLp_pFlux p hsrcEnergy.gradient_memLp
  have hfluxObs := Equation.Internal.memLp_pFlux p hobsEnergy.gradient_memLp
  have hAmem : MemLp A p.dual.q (volume.restrict Q) := by
    rw [← hQMeasure]
    exact hfluxSrc.sub hfluxObs
  have hZT : ∀ᵐ t ∂volume.restrict (Ioo d.bottom T),
      ∃ s : FunctionSpaces.W10pFunction D p.q,
        (fun x => w (x,t)) =ᵐ[FunctionSpaces.spatialMeasure D]
          s.toW1pFunction.toFun ∧
        (fun x => g (x,t)) =ᵐ[FunctionSpaces.spatialMeasure D]
          fun x => HilbertVec.ofVec (s.toW1pFunction.grad x) := by
    filter_upwards [hUval, hVvalT, hgradU, hgradV] with t hUt hVt hGut hGvt
    let z := wU t - wV t
    obtain ⟨s, hsval, hsgrad⟩ := z.property
    refine ⟨s, ?_, ?_⟩
    · have hclass : (z.val.fst : Space n → ℝ) =ᵐ[
          volume.restrict D] fun x => w (x,t) := by
        change (fun x =>
          ((WithLp.fst ((wU t).val - (wV t).val) :
            Lp ℝ p.q (volume.restrict D)) : Space n → ℝ) x) =ᵐ[
              volume.restrict D] fun x => w (x,t)
        rw [WithLp.sub_fst]
        have hsub :
            (fun x => ((wU t).val.fst - (wV t).val.fst) x) =ᵐ[
              volume.restrict D]
            fun x => (wU t).val.fst x - (wV t).val.fst x :=
          Lp.coeFn_sub (wU t).val.fst (wV t).val.fst
        have hraw := hsub.trans (hUt.sub hVt)
        have hfun : ((fun x => u (x,t)) - fun x => v (x,t)) =
            (fun x => u (x,t) - v (x,t)) := by
          funext x
          rfl
        rw [hfun] at hraw
        simpa only [w] using hraw
      exact hclass.symm.trans hsval
    · have hclass : (z.val.snd : Space n → HilbertVec n) =ᵐ[
          volume.restrict D] fun x => g (x,t) := by
        change (fun x =>
          ((WithLp.snd ((wU t).val - (wV t).val) :
            Lp (HilbertVec n) p.q (volume.restrict D)) : Space n → HilbertVec n) x) =ᵐ[
              volume.restrict D] fun x => g (x,t)
        rw [WithLp.sub_snd]
        have hsub :
            (fun x => ((wU t).val.snd - (wV t).val.snd) x) =ᵐ[
              volume.restrict D]
            fun x => (wU t).val.snd x - (wV t).val.snd x :=
          Lp.coeFn_sub (wU t).val.snd (wV t).val.snd
        have hraw := hsub.trans (hGut.sub hGvt)
        have hfun : ((fun x => Gsrc (x,t)) - fun x => Gobs (x,t)) =
            (fun x => Gsrc (x,t) - Gobs (x,t)) := by
          funext x
          rfl
        rw [hfun] at hraw
        simpa only [g] using hraw
      exact hclass.symm.trans hsgrad
  refine ⟨?_, hAmem, ?_⟩
  · exact hZT
  · intro f
    let φΩ : Analysis.smoothTestSubmodule Ω :=
      ⟨f.val, f.property.1, f.property.2.1,
        f.property.2.2.trans (by
          intro z hz
          exact ⟨hz.1, hz.2.1⟩)⟩
    let _hνinstance : IsLocallyFiniteMeasure ν := _hνlocal
    let _hμinstance : IsLocallyFiniteMeasure μ := _hμlocal
    have hνtest := hνtests φΩ
    have hμtest := hμtests φΩ
    have hνintegrable : Integrable (fun z : Ω => f.val z.val) ν := hνtest.2.1
    have hμintegrable : Integrable (fun z : Ω => f.val z.val) μ :=
      Analysis.Internal.PotentialTheory.SmoothFunctionalMeasure.integrable_restrictSmoothTest
        μ φΩ
    obtain ⟨E, hEopen, hEcompact, hEDclosure, a, c, hba, hac, hcT,
      hfsupport⟩ :=
      Equation.Internal.LocalEnergy.Weak.exists_enclosing_subcylinder
        d.domain.geometry.1 hT f.property.2.1.isCompact f.property.2.2
    have hED : E ⊆ D := subset_closure.trans hEDclosure
    have hEcl : closure (PParabolic.spaceTimeCylinder E a c) =
        closure E ×ˢ Icc a c := by
      rw [PParabolic.spaceTimeCylinder, closure_prod_eq, closure_Ioo hac.ne]
    have hEcompactCyl : IsCompact (closure
        (PParabolic.spaceTimeCylinder E a c)) := by
      rw [hEcl]
      exact hEcompact.prod isCompact_Icc
    have hEsubsetΩ : closure (PParabolic.spaceTimeCylinder E a c) ⊆ Ω := by
      rw [hEcl]
      intro z hz
      change z.1 ∈ D ∧ d.bottom < z.2
      exact ⟨hEDclosure hz.1, lt_of_lt_of_le hba hz.2.1⟩
    have hEsubsetQ : closure (PParabolic.spaceTimeCylinder E a c) ⊆ Q := by
      rw [hEcl]
      intro z hz
      exact ⟨hEDclosure hz.1,
        ⟨lt_of_lt_of_le hba hz.2.1, lt_of_le_of_lt hz.2.2 hcT⟩⟩
    have hEtime : Ioo a c ⊆ Ioo d.bottom T := by
      intro t ht
      exact ⟨hba.trans ht.1, ht.2.trans hcT⟩
    have hνE : Equation.LocalEnergy.Weak.HasEnergyOn p E a c u Gν :=
      hGν.2 E hEopen a c hac hEcompactCyl hEsubsetΩ
    have hμE : Equation.LocalEnergy.Weak.HasEnergyOn p E a c v Gμ :=
      hGμ.2 E hEopen a c hac hEcompactCyl hEsubsetΩ
    have hsrcE := Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict
      hsrcEnergy hED hEtime
    have hobsE := Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict
      hobsEnergy hED hEtime
    have hsrcOverlap :=
      (Equation.Internal.SobolevFoundations.energy_overlap_unique p
        hEopen hEopen u Gν Gsrc hνE hsrcE).2 f.val
    have hobsOverlap :=
      (Equation.Internal.SobolevFoundations.energy_overlap_unique p
        hEopen hEopen v Gμ Gobs hμE hobsE).2 f.val
    have hsrcPairE :
        Equation.LocalEnergy.Weak.weakIntegrand p u Gsrc f.val =ᵐ[
          volume.restrict (PParabolic.spaceTimeCylinder E a c)]
        Equation.LocalEnergy.Weak.weakIntegrand p u Gν f.val := by
      have h' : Equation.LocalEnergy.Weak.weakIntegrand p u Gsrc f.val =ᵐ[
          Equation.LocalEnergy.Weak.cylinderMeasure E a c]
          Equation.LocalEnergy.Weak.weakIntegrand p u Gν f.val := by
        simpa only [inter_self, max_self, min_self] using hsrcOverlap.symm
      rw [PParabolic.Regularity.LocalEnergy.Moser.cylinderMeasure_eq_volume_restrict E a c] at h'
      exact h'
    have hobsPairE :
        Equation.LocalEnergy.Weak.weakIntegrand p v Gobs f.val =ᵐ[
          volume.restrict (PParabolic.spaceTimeCylinder E a c)]
        Equation.LocalEnergy.Weak.weakIntegrand p v Gμ f.val := by
      have h' : Equation.LocalEnergy.Weak.weakIntegrand p v Gobs f.val =ᵐ[
          Equation.LocalEnergy.Weak.cylinderMeasure E a c]
          Equation.LocalEnergy.Weak.weakIntegrand p v Gμ f.val := by
        simpa only [inter_self, max_self, min_self] using hobsOverlap.symm
      rw [PParabolic.Regularity.LocalEnergy.Moser.cylinderMeasure_eq_volume_restrict E a c] at h'
      exact h'
    have hsrcPairGlobal :
        Equation.LocalEnergy.Weak.weakIntegrand p u Gsrc f.val =ᵐ[volume]
        Equation.LocalEnergy.Weak.weakIntegrand p u Gν f.val := by
      have hEmeas : MeasurableSet (PParabolic.spaceTimeCylinder E a c) :=
        (hEopen.prod isOpen_Ioo).measurableSet
      have hEae := (ae_restrict_iff' hEmeas).mp hsrcPairE
      filter_upwards [hEae] with z hz
      by_cases hzE : z ∈ PParabolic.spaceTimeCylinder E a c
      · exact hz hzE
      · have hnot : z ∉ tsupport f.val := fun hmem => hzE (hfsupport hmem)
        rw [Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
              p u Gsrc f.val hnot,
            Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
              p u Gν f.val hnot]
    have hobsPairGlobal :
        Equation.LocalEnergy.Weak.weakIntegrand p v Gobs f.val =ᵐ[volume]
        Equation.LocalEnergy.Weak.weakIntegrand p v Gμ f.val := by
      have hEmeas : MeasurableSet (PParabolic.spaceTimeCylinder E a c) :=
        (hEopen.prod isOpen_Ioo).measurableSet
      have hEae := (ae_restrict_iff' hEmeas).mp hobsPairE
      filter_upwards [hEae] with z hz
      by_cases hzE : z ∈ PParabolic.spaceTimeCylinder E a c
      · exact hz hzE
      · have hnot : z ∉ tsupport f.val := fun hmem => hzE (hfsupport hmem)
        rw [Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
              p v Gobs f.val hnot,
            Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
              p v Gμ f.val hnot]
    have hsrczeroQ (z : Space n × ℝ) (hz : z ∉ Q) :
        Equation.LocalEnergy.Weak.weakIntegrand p u Gsrc f.val z = 0 :=
      Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
        p u Gsrc f.val (fun hm => hz (f.property.2.2 hm))
    have hobszeroQ (z : Space n × ℝ) (hz : z ∉ Q) :
        Equation.LocalEnergy.Weak.weakIntegrand p v Gobs f.val z = 0 :=
      Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
        p v Gobs f.val (fun hm => hz (f.property.2.2 hm))
    have hsrczeroΩ (z : Space n × ℝ) (hz : z ∉ Ω) :
        Equation.LocalEnergy.Weak.weakIntegrand p u Gν f.val z = 0 :=
      Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
        p u Gν f.val (fun hm => hz (hQΩ (f.property.2.2 hm)))
    have hobszeroΩ (z : Space n × ℝ) (hz : z ∉ Ω) :
        Equation.LocalEnergy.Weak.weakIntegrand p v Gμ f.val z = 0 :=
      Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
        p v Gμ f.val (fun hm => hz (hQΩ (f.property.2.2 hm)))
    have hsrcTransport :
        (∫ z in Q, Equation.LocalEnergy.Weak.weakIntegrand p u Gsrc f.val z) =
          ∫ z in Ω, Equation.LocalEnergy.Weak.weakIntegrand p u Gν f.val z := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero hsrczeroQ,
        setIntegral_eq_integral_of_forall_compl_eq_zero hsrczeroΩ]
      exact integral_congr_ae hsrcPairGlobal
    have hobsTransport :
        (∫ z in Q, Equation.LocalEnergy.Weak.weakIntegrand p v Gobs f.val z) =
          ∫ z in Ω, Equation.LocalEnergy.Weak.weakIntegrand p v Gμ f.val z := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero hobszeroQ,
        setIntegral_eq_integral_of_forall_compl_eq_zero hobszeroΩ]
      exact integral_congr_ae hobsPairGlobal
    have hsrcInt : Integrable
        (Equation.LocalEnergy.Weak.weakIntegrand p u Gsrc f.val)
        (volume.restrict Q) := by
      rw [← hQMeasure]
      exact Equation.LocalEnergy.Weak.HasEnergyOn.Internal.integrable_weakIntegrand
        hsrcEnergy d.domain.geometry.2.2.1 f.property.1 f.property.2.1
    have hobsInt : Integrable
        (Equation.LocalEnergy.Weak.weakIntegrand p v Gobs f.val)
        (volume.restrict Q) := by
      rw [← hQMeasure]
      exact Equation.LocalEnergy.Weak.HasEnergyOn.Internal.integrable_weakIntegrand
        hobsEnergy d.domain.geometry.2.2.1 f.property.1 f.property.2.1
    have hlinear (z : Space n × ℝ) :
        Equation.LocalEnergy.Weak.weakIntegrand p u Gsrc f.val z -
          Equation.LocalEnergy.Weak.weakIntegrand p v Gobs f.val z =
        -w z * Equation.LocalEnergy.Weak.testTimeDerivative f.val z +
          inner ℝ (A z) (Equation.LocalEnergy.Weak.testSpatialGradient f.val z) := by
      simp only [Equation.LocalEnergy.Weak.weakIntegrand]
      dsimp [w, A]
      rw [inner_sub_left]
      ring
    have hsignedInt : Integrable
        (fun z : Space n × ℝ =>
          -w z * Equation.LocalEnergy.Weak.testTimeDerivative f.val z +
            inner ℝ (A z) (Equation.LocalEnergy.Weak.testSpatialGradient f.val z))
        (volume.restrict Q) := by
      exact (hsrcInt.sub hobsInt).congr
        (ae_of_all _ (fun z => hlinear z))
    refine ⟨hsignedInt, hνintegrable, hμintegrable, ?_⟩
    calc
      (∫ z in Q,
        -w z * Equation.LocalEnergy.Weak.testTimeDerivative f.val z +
          inner ℝ (A z) (Equation.LocalEnergy.Weak.testSpatialGradient f.val z)) =
        (∫ z in Q, Equation.LocalEnergy.Weak.weakIntegrand p u Gsrc f.val z) -
          (∫ z in Q, Equation.LocalEnergy.Weak.weakIntegrand p v Gobs f.val z) := by
            rw [← integral_sub hsrcInt hobsInt]
            exact integral_congr_ae (ae_of_all _ (fun z => (hlinear z).symm))
      _ = (∫ z in Ω, Equation.LocalEnergy.Weak.weakIntegrand p u Gν f.val z) -
          (∫ z in Ω, Equation.LocalEnergy.Weak.weakIntegrand p v Gμ f.val z) := by
            rw [hsrcTransport, hobsTransport]
      _ = (∫ z : Ω, f.val z.val ∂ν) - (∫ z : Ω, f.val z.val ∂μ) := by
            rw [hνtest.2.2, hμtest.2]


end PParabolic.Internal.TierC.ParabolicCapacityEqSup
