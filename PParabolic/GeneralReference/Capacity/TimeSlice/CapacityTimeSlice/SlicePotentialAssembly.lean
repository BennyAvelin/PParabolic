/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

import PParabolic.GeneralReference.Capacity.CapacitaryPotentialCharacterization
import PParabolic.GeneralReference.Capacity.CapacitaryMeasureCharacterization
public import PParabolic.GeneralReference.ParabolicCapacity
import PParabolic.Analysis.API.ExponentGuards
import PParabolic.Capacity.TimeSlice.SliceMeasure
import PParabolic.Existence.Evolution.HomogeneousSemigroup
import PParabolic.GeneralReference.Capacity.TimeSlice.CapacityTimeSlice.EarlierSliceMajorant
import PParabolic.GeneralReference.Capacity.TimeSlice.CapacityTimeSlice.FutureRawProfile
import PParabolic.GeneralReference.Capacity.TimeSlice.CapacityTimeSlice.LowerComparison
import PParabolic.GeneralReference.Capacity.TimeSlice.CapacityTimeSlice.PureSliceIdentification
import PParabolic.GeneralReference.Capacity.TimeSlice.CapacityTimeSlice.SliceData
import PParabolic.GeneralReference.Capacity.TimeSlice.CapacityTimeSlice.SmoothFuture
import PParabolic.GeneralReference.Capacity.TimeSlice.CapacityTimeSlice.ZeroPastPasting
import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.BallIndicatorApproximation
import PParabolic.GeneralReference.Continuation.ZeroReferenceValues
import PParabolic.Supersolutions.Continuation.ZeroPastPasting

/-! Final assembly for the canonical pure zero-old-potential time slice. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.haveILetI false
noncomputable section

open Set Filter MeasureTheory
open PParabolic.GeneralReference
open PParabolic.FunctionSpaces
open PParabolic.FunctionSpaces.Evolution
open PParabolic.Internal.TierC
open Classical
open scoped Topology ENNReal ContDiff

namespace PParabolic.Internal.TierC.CapacityTimeSlice

private theorem old_potential_slice_identity {n : ℕ}
    (D F : Set (PParabolic.Space n)) (hF : F ⊆ D)
    (hFmeas : MeasurableSet F) (a : ℝ)
    (g : ValueLp D)
    (hg : (g : PParabolic.Space n → ℝ) =ᵐ[FunctionSpaces.spatialMeasure D]
      F.indicator (fun _ => a))
    (T : ℝ) (φ : PParabolic.Space n × ℝ → ℝ) :
    (∫ x, g x * φ (x, T) ∂FunctionSpaces.spatialMeasure D) =
      a * ∫ x in F, φ (x, T) ∂volume := by
  change (∫ x, g x * φ (x, T) ∂(volume.restrict D)) = _
  have hrestrict : (volume.restrict D).restrict F = volume.restrict F := by
    rw [Measure.restrict_restrict hFmeas, inter_eq_left.mpr hF]
  calc
    (∫ x, g x * φ (x, T) ∂(volume.restrict D)) =
        ∫ x, F.indicator (fun _ => a) x * φ (x, T) ∂(volume.restrict D) := by
      apply integral_congr_ae
      filter_upwards [hg] with x hx
      rw [hx]
    _ = ∫ x in F, a * φ (x, T) ∂(volume.restrict D) := by
      have hpoint (x : PParabolic.Space n) :
          F.indicator (fun _ => a) x * φ (x, T) =
            F.indicator (fun y => a * φ (y, T)) x := by
        by_cases hx : x ∈ F <;> simp [hx]
      simp_rw [hpoint, integral_indicator hFmeas]
    _ = a * ∫ x in F, φ (x, T) ∂(volume.restrict D) := by
      rw [integral_const_mul]
    _ = a * ∫ x in F, φ (x, T) ∂volume := by
      rw [hrestrict]

/-! The first step fixes the actual scaled slice measure and the real representative used for both its potential formula and weak identity. -/

/-- (arXiv:2610.26466v1, `lem:capacity-time-slice`): the canonical balayage is represented on its finite cylinder
by one real function whose Riesz measure is the literal scaled subtype image of
the spatial slice measure. -/
theorem pure_zero_old_potential_is_potential_riesz_measure {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p)
    (Q : GeneralReference.ReferenceCylinder n)
    (a : ℝ) (ha : 0 < a) (T : ℝ) (hT : T ∈ Ioo Q.bottom Q.top)
    (x0 : PParabolic.Space n) (ρ : ℝ)
    (hF : HilbertVec.toVec '' Metric.closedBall (HilbertVec.ofVec x0) ρ ⊆ Q.domain.carrier) :
    let F := HilbertVec.toVec '' Metric.closedBall (HilbertVec.ofVec x0) ρ
    let d : GeneralReference.CapacityDatum n :=
      { Q with
        height := a
        height_pos := ha
        compactSet := F ×ˢ ({T} : Set ℝ)
        isCompact := by
          change IsCompact
            ((HilbertVec.toVec '' Metric.closedBall (HilbertVec.ofVec x0) ρ) ×ˢ ({T} : Set ℝ))
          let f : HilbertVec n → PParabolic.Space n := HilbertVec.continuousLinearEquivVec n
          have hf : f = HilbertVec.toVec := by funext y; rfl
          rw [← hf]
          exact ((isCompact_closedBall (HilbertVec.ofVec x0) ρ).image
            (HilbertVec.continuousLinearEquivVec n).continuous).prod isCompact_singleton
        subset := by
          rintro ⟨x,t⟩ ⟨hx,ht⟩
          have ht' : t = T := ht
          subst t
          exact ⟨hF hx, hT⟩ }
    let i : F → GeneralReference.cylinder d.toReferenceCylinder :=
      fun x => ⟨(x.val, T), by
        change x.val ∈ Q.domain.carrier ∧ T ∈ Ioo Q.bottom Q.top
        exact ⟨hF x.property, hT⟩⟩
    let μ : Measure (GeneralReference.cylinder d.toReferenceCylinder) :=
      (ENNReal.ofReal a) •
        Measure.map i (Measure.comap (Subtype.val : F → PParabolic.Space n) volume)
    GeneralReference.IsPotentialRieszMeasure p
      (GeneralReference.cylinder d.toReferenceCylinder)
      (fun z => GeneralReference.balayage p Q.domain Q.bottom
        (GeneralReference.compactObstacle d)
        ⟨z.val, z.property.1, z.property.2.1⟩)
      μ := by
  classical
  let F : Set (PParabolic.Space n) :=
    HilbertVec.toVec '' Metric.closedBall (HilbertVec.ofVec x0) ρ
  let d : GeneralReference.CapacityDatum n :=
    { Q with
      height := a
      height_pos := ha
      compactSet := F ×ˢ ({T} : Set ℝ)
      isCompact := by
        change IsCompact
          ((HilbertVec.toVec '' Metric.closedBall (HilbertVec.ofVec x0) ρ) ×ˢ ({T} : Set ℝ))
        let f : HilbertVec n → PParabolic.Space n := HilbertVec.continuousLinearEquivVec n
        have hf : f = HilbertVec.toVec := by funext y; rfl
        rw [← hf]
        exact ((isCompact_closedBall (HilbertVec.ofVec x0) ρ).image
          (HilbertVec.continuousLinearEquivVec n).continuous).prod isCompact_singleton
      subset := by
        rintro ⟨x,t⟩ ⟨hx,ht⟩
        have ht' : t = T := ht
        subst t
        exact ⟨hF hx, hT⟩ }
  let C : Set (PParabolic.Space n × ℝ) := GeneralReference.cylinder d.toReferenceCylinder
  let i : F → C := fun x => ⟨(x.val, T), by
    change x.val ∈ Q.domain.carrier ∧ T ∈ Ioo Q.bottom Q.top
    exact ⟨hF x.property, hT⟩⟩
  let μ : Measure C :=
    (ENNReal.ofReal a) •
      Measure.map i (Measure.comap (Subtype.val : F → PParabolic.Space n) volume)
  have hFcompact : IsCompact F := by
    dsimp [F]
    exact (isCompact_closedBall (HilbertVec.ofVec x0) ρ).image
      (HilbertVec.continuousLinearEquivVec n).continuous
  have hFmeas : MeasurableSet F := hFcompact.measurableSet
  have hK : d.compactSet = F ×ˢ ({T} : Set ℝ) := by rfl
  have hμdata : IsFiniteMeasure μ ∧ Measure.Regular μ ∧
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule C,
        (∫ z : C, φ.val z.val ∂μ) =
          a * ∫ x in F, φ.val (x,T) ∂volume := by
    simpa [C, i, μ] using
      PParabolic.Capacity.slice_measure_finite_regular_and_integral Q F hFcompact hF T hT a ha
  letI : IsFiniteMeasure μ := hμdata.1
  obtain ⟨g, hg⟩ :=
    PParabolic.Internal.TierC.CapacityTimeSlice.pure_zero_old_potential_initial_datum Q.domain a x0 ρ hF
  have hbound : ∀ᵐ x ∂FunctionSpaces.spatialMeasure Q.domain.carrier,
      0 ≤ g x ∧ g x ≤ a := by
    filter_upwards [hg] with x hxg
    rw [hxg]
    by_cases hx : x ∈ F
    · rw [Set.indicator_of_mem hx]
      exact ⟨ha.le, le_rfl⟩
    · rw [Set.indicator_of_notMem hx]
      exact ⟨le_rfl, ha.le⟩
  let hpE : PParabolic.IsEnergyExponent n p := PParabolic.IsWienerExponent.isEnergyExponent hn p hp
  let P : HPath Q.domain.carrier T Q.top :=
    PParabolic.Equation.Evolution.homogeneousPath hn p hp Q.domain T g Q.top hT.2
  have hpath := PParabolic.Equation.Evolution.homogeneousPath_spec hn p hp Q.domain T g Q.top hT.2
  have hsol := hpath.1
  rcases hpath.2 with ⟨Z, dual, U0, G0, hwit, _hrepresentatives, _henergyIdentity⟩
  have hrawExists := PParabolic.Internal.TierC.CapacityTimeSlice.pure_zero_future_raw hn p Q.domain T Q.top hT.2 hpE
    g P a hbound hsol Z dual hwit
  rcases hrawExists with ⟨V, G, hraw⟩
  let A : Set (PParabolic.Space n × ℝ) := {y | T < y.2}
  let J : PParabolic.Space n × ℝ → ℝ := A.indicator V
  let H : PParabolic.Space n × ℝ → HilbertVec n := A.indicator G
  have hjump := PParabolic.Supersolutions.isWeakSupersolution_zero_before_trace hn p Q.domain hT.1 hT.2 g P hsol.1
    (hbound.mono fun _ hx => hx.1) Z a V G hraw
  have hJ :
      Equation.LocalEnergy.Weak.HasEnergyOn p Q.domain.carrier Q.bottom Q.top J H ∧
      PParabolic.IsWeakSupersolution p (Q.domain.carrier ×ˢ Ioo Q.bottom Q.top) J ∧
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule
        (Q.domain.carrier ×ˢ Ioo Q.bottom Q.top),
        Integrable (Equation.LocalEnergy.Weak.weakIntegrand p J H φ.val)
          (volume.restrict (Q.domain.carrier ×ˢ Ioo Q.bottom Q.top)) ∧
        (∫ y in Q.domain.carrier ×ˢ Ioo Q.bottom Q.top,
          Equation.LocalEnergy.Weak.weakIntegrand p J H φ.val y) =
          ∫ x, g x * φ.val (x,T) ∂FunctionSpaces.spatialMeasure Q.domain.carrier := by
    simpa [A, J, H] using hjump
  have hsource (φ : PParabolic.Analysis.smoothTestSubmodule
      (Q.domain.carrier ×ˢ Ioo Q.bottom Q.top)) :
      (∫ x, g x * φ.val (x,T) ∂FunctionSpaces.spatialMeasure Q.domain.carrier) =
        a * ∫ x in F, φ.val (x,T) ∂volume := by
    exact old_potential_slice_identity Q.domain.carrier F hF hFmeas a g hg T φ.val
  obtain ⟨fminus, fplus, hminusSmooth, hplusSmooth, hminusBounds,
      hplusBounds, hplusPlateau, hlimits⟩ :=
    PParabolic.FunctionSpaces.exists_smooth_two_sided_closedBall_indicator_L2 hn Q.domain a ha x0 ρ hF g hg
  rcases hlimits with ⟨hminusLp, hplusLp, hminusLimit, hplusLimit⟩
  let fminusLp : ℕ → ValueLp Q.domain.carrier :=
    fun j => (hminusLp j).toLp (fminus j)
  let fplusLp : ℕ → ValueLp Q.domain.carrier :=
    fun j => (hplusLp j).toLp (fplus j)
  have hKcompare : d.compactSet = F ×ˢ ({T} : Set ℝ) := hK
  have hminusComparisonBounds (j : ℕ) (x : PParabolic.Space n) :
      0 ≤ fminus j x ∧ fminus j x ≤ d.height * F.indicator (fun _ => (1 : ℝ)) x := by
    refine ⟨(hminusBounds j x).1, ?_⟩
    simpa [d] using (hminusBounds j x).2
  have hlowerExists (j : ℕ) :
      ∃ v : PParabolic.Space n × ℝ → ℝ,
        (ContinuousOn v (closure Q.domain.carrier ×ˢ Icc T Q.top) ∧
          PParabolic.IsWeakSolution p (Q.domain.carrier ×ˢ Ioo T Q.top) v ∧
          PParabolic.IsSubparabolic p (Q.domain.carrier ×ˢ Ioo T Q.top)
            (fun z => (v z : EReal)) ∧
          (∀ x ∈ closure Q.domain.carrier, v (x,T) = fminus j x) ∧
          (∀ x ∈ frontier Q.domain.carrier, ∀ t ∈ Icc T Q.top, v (x,t) = 0) ∧
          (∀ z ∈ closure Q.domain.carrier ×ˢ Icc T Q.top,
            0 ≤ v z ∧ v z ≤ d.height) ∧
          (∀ t : ClosedTime T Q.top,
            (fun x => v (x,t.val)) =ᵐ[FunctionSpaces.spatialMeasure Q.domain.carrier]
              (PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp Q.domain T
                ⟨t.val - T, sub_nonneg.mpr t.property.1⟩ (fminusLp j) :
                  PParabolic.Space n → ℝ))) ∧
        (∀ w ∈ Supersolutions.Comparison.pointwiseMajorants p
            (GeneralReference.continuation d.domain d.bottom)
            (GeneralReference.compactObstacle d).function,
          ∀ z ∈ Q.domain.carrier ×ˢ Ioo T Q.top, (v z : EReal) ≤ w z) ∧
        (∀ z ∈ Q.domain.carrier ×ˢ Ioo T Q.top,
          (v z : EReal) ≤ Analysis.Comparison.lowerRegularization
            (GeneralReference.continuation d.domain d.bottom)
            (Supersolutions.Comparison.pointwiseReduction p
              (GeneralReference.continuation d.domain d.bottom)
              (GeneralReference.compactObstacle d).function) z) := by
    simpa [d, fminusLp] using
      PParabolic.Internal.TierC.CapacityTimeSlice.pure_zero_lower_comparison hn p hp d T hT F hKcompare
        (fminus j) (hminusSmooth j).1 (hminusSmooth j).2.1
        (hminusSmooth j).2.2 (hminusComparisonBounds j)
  let lower : ℕ → PParabolic.Space n × ℝ → ℝ :=
    fun j => Classical.choose (hlowerExists j)
  have hlowerData (j : ℕ) := Classical.choose_spec (hlowerExists j)
  have hlowerSections : ∀ j, ∀ t : ClosedTime T Q.top,
      (fun x => lower j (x,t.val)) =ᵐ[FunctionSpaces.spatialMeasure Q.domain.carrier]
        (PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp Q.domain T
          ⟨t.val - T, sub_nonneg.mpr t.property.1⟩ (fminusLp j) :
            PParabolic.Space n → ℝ) := by
    intro j t
    rcases hlowerData j with ⟨hprops, _hmajorant, _hlower⟩
    rcases hprops with ⟨_, _, _, _, _, _, hsections⟩
    exact hsections t
  have hlowerComparison : ∀ j z,
      z ∈ Q.domain.carrier ×ˢ Ioo T Q.top →
        (lower j z : EReal) ≤ Analysis.Comparison.lowerRegularization
          (GeneralReference.continuation d.domain d.bottom)
          (Supersolutions.Comparison.pointwiseReduction p
            (GeneralReference.continuation d.domain d.bottom)
            (GeneralReference.compactObstacle d).function) z := by
    intro j z hz
    exact (hlowerData j).2.2 z hz
  let M : ℕ → ℝ := fun j => a + 1 / ((j : ℝ) + 1)
  have hplusBound (j : ℕ) (x : PParabolic.Space n) :
      0 ≤ fplus j x ∧ fplus j x ≤ M j := by
    simpa [M] using hplusBounds j x
  have hupperSmoothExists (j : ℕ) :
      ∃ v : PParabolic.Space n × ℝ → ℝ,
        ContinuousOn v (closure Q.domain.carrier ×ˢ Icc T Q.top) ∧
        PParabolic.IsWeakSolution p (Q.domain.carrier ×ˢ Ioo T Q.top) v ∧
        PParabolic.IsSubparabolic p (Q.domain.carrier ×ˢ Ioo T Q.top)
          (fun z => (v z : EReal)) ∧
        (∀ x ∈ closure Q.domain.carrier, v (x,T) = fplus j x) ∧
        (∀ x ∈ frontier Q.domain.carrier, ∀ t ∈ Icc T Q.top, v (x,t) = 0) ∧
        (∀ z ∈ closure Q.domain.carrier ×ˢ Icc T Q.top,
          0 ≤ v z ∧ v z ≤ M j) ∧
        (∀ t : ClosedTime T Q.top,
          (fun x => v (x,t.val)) =ᵐ[FunctionSpaces.spatialMeasure Q.domain.carrier]
            (PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp Q.domain T
              ⟨t.val - T, sub_nonneg.mpr t.property.1⟩ (fplusLp j) :
                PParabolic.Space n → ℝ)) := by
    have hM : 0 ≤ M j := by dsimp [M]; positivity
    simpa [M, fplusLp,
      PParabolic.Equation.Evolution.homogeneousSemigroup,
      PParabolic.Equation.Evolution.homogeneousPath,
      PParabolic.Equation.Evolution.homogeneousSemigroup,
      PParabolic.Equation.Evolution.homogeneousPath] using
      PParabolic.Internal.TierC.CapacityTimeSlice.pure_zero_smooth_future hn p hp Q.domain T Q.top hT.2
        (fplus j) (hplusSmooth j).1 (hplusSmooth j).2.1
        (hplusSmooth j).2.2 (M j) hM
        (fun x => (hplusBound j x).1) (fun x => (hplusBound j x).2)
  let upper : ℕ → PParabolic.Space n × ℝ → ℝ :=
    fun j => Classical.choose (hupperSmoothExists j)
  have hupperSmooth (j : ℕ) := Classical.choose_spec (hupperSmoothExists j)
  have hupperSections : ∀ j, ∀ t : ClosedTime T Q.top,
      (fun x => upper j (x,t.val)) =ᵐ[FunctionSpaces.spatialMeasure Q.domain.carrier]
        (PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp Q.domain T
          ⟨t.val - T, sub_nonneg.mpr t.property.1⟩ (fplusLp j) :
            PParabolic.Space n → ℝ) := by
    intro j t
    rcases hupperSmooth j with ⟨_, _, _, _, _, _, hsections⟩
    exact hsections t
  let Pplus : ℕ → HPath Q.domain.carrier T Q.top :=
    fun j => PParabolic.Equation.Evolution.homogeneousPath hn p hp Q.domain T (fplusLp j) Q.top hT.2
  have hpathPlusSpec (j : ℕ) :=
    PParabolic.Equation.Evolution.homogeneousPath_spec hn p hp Q.domain T (fplusLp j) Q.top hT.2
  have hafterZ (j : ℕ) := Classical.choose_spec (hpathPlusSpec j).2
  let Zplus : ℕ → Time T Q.top →
      PParabolic.FunctionSpaces.DirichletSpace hn p Q.domain.geometry.1
        Q.domain.geometry.2.2.1 :=
    fun j => Classical.choose (hpathPlusSpec j).2
  have hafterDual (j : ℕ) := Classical.choose_spec (hafterZ j)
  let dualPlus : ℕ → Time T Q.top →
      PParabolic.FunctionSpaces.Evolution.DirichletDual hn p Q.domain.geometry.1
        Q.domain.geometry.2.2.1 :=
    fun j => Classical.choose (hafterZ j)
  have hafterU (j : ℕ) := Classical.choose_spec (hafterDual j)
  let Uplus : ℕ → PParabolic.Space n × Time T Q.top → ℝ :=
    fun j => Classical.choose (hafterDual j)
  let GpathPlus : ℕ → PParabolic.Space n × Time T Q.top → HilbertVec n :=
    fun j => Classical.choose (hafterU j)
  have hwitPlus (j : ℕ) :
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p
        Q.domain.geometry.1 Q.domain.geometry.2.2.1 hpE (fun _ _ _ => (0 : ℝ))
        (Pplus j) (Zplus j) (dualPlus j) := by
    exact (Classical.choose_spec (hafterU j)).1
  have hboundPlus (j : ℕ) :
      ∀ᵐ x ∂FunctionSpaces.spatialMeasure Q.domain.carrier,
        0 ≤ fplusLp j x ∧ fplusLp j x ≤ M j := by
    filter_upwards [(hplusLp j).coeFn_toLp] with x hx
    rw [hx]
    exact hplusBound j x
  have hupperRawExists (j : ℕ) :
      ∃ V : PParabolic.Space n × ℝ → ℝ,
      ∃ G : PParabolic.Space n × ℝ → HilbertVec n,
        Equation.LocalEnergy.Weak.HasEnergyOn p Q.domain.carrier T Q.top V G ∧
        Equation.LocalEnergy.Weak.IsLocalWeakSolution p Q.domain.carrier T Q.top V G ∧
        (∀ᵐ t ∂FunctionSpaces.Evolution.timeMeasure T Q.top,
          (fun x => V (x,t.val)) =ᵐ[FunctionSpaces.spatialMeasure Q.domain.carrier]
            (Pplus j).interior t ∧
          (fun x => G (x,t.val)) =ᵐ[FunctionSpaces.spatialMeasure Q.domain.carrier]
            (Zplus j t).gradientLp) ∧
        ∀ᵐ y ∂Equation.LocalEnergy.Weak.cylinderMeasure Q.domain.carrier T Q.top,
          0 ≤ V y ∧ V y ≤ M j := by
    rcases hpathPlusSpec j with
      ⟨hsolPlus, ⟨_Zplus, _dualPlus, _Uplus, _Gplus, _hwitPlus, _hrepPlus, _henergyPlus⟩⟩
    simpa [Pplus] using
      PParabolic.Internal.TierC.CapacityTimeSlice.pure_zero_future_raw hn p Q.domain T Q.top hT.2 hpE
        (fplusLp j) (Pplus j) (M j) (hboundPlus j) hsolPlus (Zplus j) (dualPlus j)
        (hwitPlus j)
  let Vplus : ℕ → PParabolic.Space n × ℝ → ℝ :=
    fun j => Classical.choose (hupperRawExists j)
  let Gplus : ℕ → PParabolic.Space n × ℝ → HilbertVec n :=
    fun j => Classical.choose (Classical.choose_spec (hupperRawExists j))
  have hupperRaw (j : ℕ) := Classical.choose_spec (Classical.choose_spec (hupperRawExists j))
  have hgf (j : ℕ) : fplusLp j =
      (((hplusSmooth j).1.continuous.memLp_of_hasCompactSupport
        (hplusSmooth j).2.1).restrict Q.domain.carrier).toLp (fplus j) := by
    rfl
  have hupperGlue (j : ℕ) :
      PParabolic.IsSuperparabolic p (Q.domain.carrier ×ˢ Ioo Q.bottom Q.top)
        (fun z => ((if T < z.2 then upper j z else 0 : ℝ) : EReal)) := by
    rcases hpathPlusSpec j with
      ⟨hsolPlus, ⟨_Zplus, _dualPlus, _Uplus, _Gplus, _hwitPlus, _hrepPlus, _henergyPlus⟩⟩
    exact (PParabolic.Internal.TierC.CapacityTimeSlice.pure_zero_past_glue hn p hp Q.domain hT.1 hT.2
      (fplus j) (hplusSmooth j).1 (hplusSmooth j).2.1 (hplusSmooth j).2.2
      (M j) (by dsimp [M]; positivity)
      (fun x => (hplusBound j x).1) (fun x => (hplusBound j x).2)
      (fplusLp j) (hgf j) (Pplus j) hsolPlus (Zplus j) (hboundPlus j)
      (Vplus j) (Gplus j) (hupperRaw j) (upper j) (hupperSmooth j)).1
  have hEarlierExists (j : ℕ) :
      ∃ δ : ℝ, 0 < δ ∧ δ < min (T - Q.bottom) (min ((Q.top - T) / 2)
        (1 / ((j : ℝ) + 1))) ∧
        ∃ W ∈ Supersolutions.Comparison.pointwiseMajorants p
          (GeneralReference.continuation d.domain d.bottom)
          (GeneralReference.compactObstacle d).function,
          ∀ z ∈ GeneralReference.continuation d.domain d.bottom,
            W z = if z.2 + δ ≤ T then 0 else
              if z.2 + δ ≤ Q.top then (upper j (z.1,z.2 + δ) : EReal) else
                (a + 1 / ((j : ℝ) + 1) : EReal) := by
    simpa [F, d] using
      PParabolic.Internal.TierC.CapacityTimeSlice.pure_zero_earlier_majorant hn p hp Q a ha T hT x0 ρ hF j
        (fplus j) (hplusSmooth j).1 (hplusSmooth j).2.1 (hplusSmooth j).2.2
        (hplusBounds j) (hplusPlateau j) (upper j) (hupperSmooth j) (hupperGlue j)
        (1 / ((j : ℝ) + 1)) (by positivity)
  let δ : ℕ → ℝ := fun j => Classical.choose (hEarlierExists j)
  have hEarlierData (j : ℕ) := Classical.choose_spec (hEarlierExists j)
  have hdelta : ∀ j, 0 < δ j ∧ δ j < 1 / ((j : ℝ) + 1) := by
    intro j
    rcases hEarlierData j with ⟨hpos, hsmall, _hW⟩
    refine ⟨hpos, ?_⟩
    exact lt_of_lt_of_le hsmall
      ((min_le_right _ _).trans (min_le_right _ _))
  let W : ℕ → PParabolic.Space n × ℝ → EReal := fun j =>
    Classical.choose (hEarlierData j).2.2
  have hW : ∀ j,
      W j ∈ Supersolutions.Comparison.pointwiseMajorants p
        (GeneralReference.continuation d.domain d.bottom)
        (GeneralReference.compactObstacle d).function ∧
      ∀ z ∈ GeneralReference.continuation d.domain d.bottom,
        W j z = if z.2 + δ j ≤ T then 0 else
          if z.2 + δ j ≤ Q.top then (upper j (z.1,z.2 + δ j) : EReal) else
            (d.height + 1 / ((j : ℝ) + 1) : EReal) := by
    intro j
    have hWspec := Classical.choose_spec (hEarlierData j).2.2
    refine ⟨hWspec.1, ?_⟩
    intro z hz
    change W j z = if z.2 + δ j ≤ T then 0 else
      if z.2 + δ j ≤ Q.top then (upper j (z.1,z.2 + δ j) : EReal) else
        (a + 1 / ((j : ℝ) + 1) : EReal)
    exact hWspec.2 z hz
  obtain ⟨B, hBformula, hBzero, hBsections, hBrawAE⟩ :=
    PParabolic.Internal.TierC.CapacityTimeSlice.pure_zero_identification hn p hp d T hT F hK g hg
      fminusLp fplusLp hminusLimit hplusLimit lower hlowerSections hlowerComparison
      upper hupperSections δ W hdelta hW Z V G hraw
  have hBaeJ : B =ᵐ[Equation.LocalEnergy.Weak.cylinderMeasure
      Q.domain.carrier Q.bottom Q.top] J := by
    filter_upwards [hBrawAE] with y hy
    calc
      B y = (if T < y.2 then V y else 0) := hy
      _ = J y := by
        by_cases hty : T < y.2 <;> simp [A, J, hty]
  have hBenergy : Equation.LocalEnergy.Weak.HasEnergyOn p
      Q.domain.carrier Q.bottom Q.top B H :=
    Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae
      (h := hJ.1) hBaeJ.symm EventuallyEq.rfl
  have hBlocalEnergy :=
    Equation.LocalEnergy.Weak.HasEnergyOn.Internal.toLocalEnergy hBenergy
  obtain ⟨_hBlocal, hBcoherent⟩ := hBlocalEnergy.open_carriers
  have hCmeasure : Equation.LocalEnergy.Weak.cylinderMeasure
      Q.domain.carrier Q.bottom Q.top =
      volume.restrict (Q.domain.carrier ×ˢ Ioo Q.bottom Q.top) :=
    PParabolic.GeneralReference.cylinderMeasure_eq_volume_restrict Q.domain.carrier Q.bottom Q.top
  have hBaeVolume : B =ᵐ[volume.restrict (Q.domain.carrier ×ˢ Ioo Q.bottom Q.top)] J := by
    rw [← hCmeasure]
    exact hBaeJ
  have hBweakAE (φ : PParabolic.Analysis.smoothTestSubmodule
      (Q.domain.carrier ×ˢ Ioo Q.bottom Q.top)) :
      Equation.LocalEnergy.Weak.weakIntegrand p B H φ.val =ᵐ[
        volume.restrict (Q.domain.carrier ×ˢ Ioo Q.bottom Q.top)]
        Equation.LocalEnergy.Weak.weakIntegrand p J H φ.val := by
    filter_upwards [hBaeVolume] with y hy
    simp [Equation.LocalEnergy.Weak.weakIntegrand, hy]
  have hRieszB : PParabolic.IsRieszMeasure p C B μ := by
    refine ⟨?_, hμdata.2.1, H, hBcoherent, ?_⟩
    · infer_instance
    · intro φ
      have hj := hJ.2.2 φ
      have hweakAE := hBweakAE φ
      refine ⟨hj.1.congr hweakAE.symm, ?_⟩
      calc
        (∫ y in Q.domain.carrier ×ˢ Ioo Q.bottom Q.top,
            Equation.LocalEnergy.Weak.weakIntegrand p B H φ.val y) =
            ∫ y in Q.domain.carrier ×ˢ Ioo Q.bottom Q.top,
              Equation.LocalEnergy.Weak.weakIntegrand p J H φ.val y :=
          integral_congr_ae hweakAE
        _ = ∫ x, g x * φ.val (x,T) ∂FunctionSpaces.spatialMeasure Q.domain.carrier := hj.2
        _ = a * ∫ x in F, φ.val (x,T) ∂volume := hsource φ
        _ = ∫ z : C, φ.val z.val ∂μ := (hμdata.2.2 φ).symm
  have hCopen : IsOpen C := by
    change IsOpen (Q.domain.carrier ×ˢ Ioo Q.bottom Q.top)
    exact Q.domain.geometry.1.prod isOpen_Ioo
  have hBformulaC : ∀ z : C,
      (B z.val : EReal) = GeneralReference.balayage p Q.domain Q.bottom
        (GeneralReference.compactObstacle d)
        ⟨z.val, z.property.1, z.property.2.1⟩ := by
    intro z
    let zΩ : GeneralReference.continuation d.domain d.bottom :=
      ⟨z.val, z.property.1, z.property.2.1⟩
    have hformula := hBformula zΩ
    simpa [zΩ] using hformula
  have hBfixedPotential : (fun z : C => B z.val) =
      GeneralReference.capacitaryPotential hn p hp d :=
    (GeneralReference.capacitaryPotential_characterization hn p hp d
      (fun z : C => B z.val)).mp hBformulaC
  have hBformulaViaR07 :=
    (GeneralReference.capacitaryPotential_characterization hn p hp d
      (fun z : C => B z.val)).mpr hBfixedPotential
  refine ⟨hCopen, B, ?_, hRieszB⟩
  exact hBformulaViaR07

/-! The next step evaluates the identified finite measure on the compact time slice, using the representation formula and exact subtype-map mass. -/

/-- (arXiv:2610.26466v1, `lem:capacity-time-slice`): the pure zero-old-potential slice has capacity equal to its
coefficient times spatial volume, with the source radius and data unchanged. -/
theorem pure_zero_old_potential {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p)
    (Q : GeneralReference.ReferenceCylinder n)
    (a : ℝ) (ha : 0 < a) (T : ℝ) (hT : T ∈ Ioo Q.bottom Q.top)
    (x0 : PParabolic.Space n) (ρ : ℝ)
    (hF : HilbertVec.toVec '' Metric.closedBall (HilbertVec.ofVec x0) ρ ⊆ Q.domain.carrier) :
    let F := HilbertVec.toVec '' Metric.closedBall (HilbertVec.ofVec x0) ρ
    let d : GeneralReference.CapacityDatum n :=
      { Q with
        height := a
        height_pos := ha
        compactSet := F ×ˢ ({T} : Set ℝ)
        isCompact := ((isCompact_closedBall (HilbertVec.ofVec x0) ρ).image
            (HilbertVec.continuousLinearEquivVec n).continuous).prod isCompact_singleton
        subset := by
          rintro ⟨x,t⟩ ⟨hx,ht⟩
          have ht' : t = T := ht
          subst t
          exact ⟨hF hx, hT⟩ }
    (GeneralReference.parabolicCapacity hn p hp d).toReal = a * (volume F).toReal := by
  classical
  let F : Set (PParabolic.Space n) :=
    HilbertVec.toVec '' Metric.closedBall (HilbertVec.ofVec x0) ρ
  let d : GeneralReference.CapacityDatum n :=
    { Q with
      height := a
      height_pos := ha
      compactSet := F ×ˢ ({T} : Set ℝ)
      isCompact := by
        change IsCompact
          ((HilbertVec.toVec '' Metric.closedBall (HilbertVec.ofVec x0) ρ) ×ˢ ({T} : Set ℝ))
        let f : HilbertVec n → PParabolic.Space n := HilbertVec.continuousLinearEquivVec n
        have hf : f = HilbertVec.toVec := by funext y; rfl
        rw [← hf]
        exact ((isCompact_closedBall (HilbertVec.ofVec x0) ρ).image
          (HilbertVec.continuousLinearEquivVec n).continuous).prod isCompact_singleton
      subset := by
        rintro ⟨x,t⟩ ⟨hx,ht⟩
        have ht' : t = T := ht
        subst t
        exact ⟨hF hx, hT⟩ }
  by_cases hρ : ρ < 0
  · simpa [F, d] using
      PParabolic.Internal.TierC.CapacityTimeSlice.pure_zero_old_potential_negative_radius hn p hp Q a ha T hT x0 ρ hρ hF
  · let C : Set (PParabolic.Space n × ℝ) := GeneralReference.cylinder d.toReferenceCylinder
    let i : F → C := fun x => ⟨(x.val, T), by
      change x.val ∈ Q.domain.carrier ∧ T ∈ Ioo Q.bottom Q.top
      exact ⟨hF x.property, hT⟩⟩
    let μ : Measure C :=
      (ENNReal.ofReal a) •
        Measure.map i (Measure.comap (Subtype.val : F → PParabolic.Space n) volume)
    have hPot := PParabolic.Internal.TierC.CapacityTimeSlice.pure_zero_old_potential_is_potential_riesz_measure
      hn p hp Q a ha T hT x0 ρ hF
    have hMeasureEq : μ = GeneralReference.capacitaryMeasure hn p hp d := by
      have hPot' : GeneralReference.IsPotentialRieszMeasure p C
          (fun z => GeneralReference.balayage p Q.domain Q.bottom
            (GeneralReference.compactObstacle d)
            ⟨z.val, z.property.1, z.property.2.1⟩) μ := by
        simpa [F, d, C, i, μ] using hPot
      exact (GeneralReference.capacitaryMeasure_characterization hn p hp d μ).mp hPot'
    let S : Set C := Subtype.val ⁻¹' d.compactSet
    have hFcompact : IsCompact F := by
      dsimp [F]
      exact (isCompact_closedBall (HilbertVec.ofVec x0) ρ).image
        (HilbertVec.continuousLinearEquivVec n).continuous
    have hFmeas : MeasurableSet F := hFcompact.measurableSet
    have hS : MeasurableSet S := by
      exact measurableSet_preimage continuous_subtype_val.measurable d.isCompact.measurableSet
    have hi : Measurable i := by
      apply Continuous.measurable
      exact (continuous_subtype_val.prodMk continuous_const).subtype_mk _
    have himage : ∀ x : F, i x ∈ S := by
      intro x
      change (i x).val ∈ d.compactSet
      rw [show d.compactSet = F ×ˢ ({T} : Set ℝ) by rfl]
      exact ⟨x.property, rfl⟩
    have hmass : (μ S).toReal = a * (volume F).toReal := by
      simpa [μ, S] using
        PParabolic.Capacity.map_slice_measure_mass
          F hFmeas i hi S hS himage a ha
    change (GeneralReference.capacitaryMeasure hn p hp d
      (Subtype.val ⁻¹' d.compactSet)).toReal = a * (volume F).toReal
    rw [← hMeasureEq]
    exact hmass

end PParabolic.Internal.TierC.CapacityTimeSlice
