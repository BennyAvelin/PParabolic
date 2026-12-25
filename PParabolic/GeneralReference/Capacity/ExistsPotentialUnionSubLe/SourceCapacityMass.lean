/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

import PParabolic.GeneralReference.Capacity.ExistsPotentialUnionSubLe.PositiveSignMass
import PParabolic.GeneralReference.Continuation.CapacitaryMeasureContinuation.Proof
import PParabolic.GeneralReference.Capacity.ParabolicCapacityEqSup.Proof
public import PParabolic.GeneralReference.Obstacle.ExistsPenaltyFamilyDegenerate.Proof
public import PParabolic.GeneralReference.AdmissibleSources
public import PParabolic.GeneralReference.MaxObstacle
public import PParabolic.GeneralReference.ParabolicCapacity
import PParabolic.Capacity.Limits.ContinuousPotentialConvergence
import PParabolic.Capacity.SourceRestriction.BoundedDensity
import PParabolic.GeneralReference.Capacity.SourceRestriction.HomogeneousTail
import PParabolic.Capacity.RieszMeasure.RepresentativeIndependence

/-! Source-capacity mass estimate for the potential union estimate. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set MeasureTheory Filter PParabolic.GeneralReference
open scoped ENNReal Topology

namespace PParabolic.Internal.TierC.ExistsPotentialUnionSubLe

/-- Identify energy functions from almost-everywhere equality of their spatial
sections, using the product structure of the cylinder measure. -/
private theorem mass_ae_eq_of_sections
    {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} {b T : ℝ}
    {U V : PParabolic.Space n × ℝ → ℝ}
    {GU GV : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hU : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T U GU)
    (hV : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V GV)
    (hsections : ∀ᵐ t ∂volume.restrict (Ioo b T),
      (fun x => U (x,t)) =ᵐ[volume.restrict D] (fun x => V (x,t))) :
    U =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T] V := by
  let μ : Measure (PParabolic.Space n) := volume.restrict D
  let ν : Measure ℝ := volume.restrict (Ioo b T)
  have hmeasure :
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T = μ.prod ν := by
    dsimp [μ, ν, PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure]
  have hUm : AEStronglyMeasurable U (μ.prod ν) := by
    rw [← hmeasure]
    exact hU.value_memLp.aestronglyMeasurable
  have hVm : AEStronglyMeasurable V (μ.prod ν) := by
    rw [← hmeasure]
    exact hV.value_memLp.aestronglyMeasurable
  have hsections' : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, hUm.mk U (x,t) = hVm.mk V (x,t) := by
    filter_upwards [hsections,
      PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hUm.ae_eq_mk,
      PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hVm.ae_eq_mk]
      with t ht hUk hVk
    filter_upwards [ht, hUk, hVk] with x htx huk hvk
    exact huk.symm.trans (htx.trans hvk)
  have hset : MeasurableSet {y : PParabolic.Space n × ℝ |
      hUm.mk U y = hVm.mk V y} :=
    measurableSet_eq_fun hUm.stronglyMeasurable_mk.measurable
      hVm.stronglyMeasurable_mk.measurable
  have hmk : hUm.mk U =ᵐ[μ.prod ν] hVm.mk V := by
    exact (Measure.ae_prod_iff_ae_ae hset).2
      ((Measure.ae_ae_comm hset).mpr hsections')
  rw [hmeasure]
  exact hUm.ae_eq_mk.trans (hmk.trans hVm.ae_eq_mk.symm)

/-- For the added penalty reactions, construct supported Radon density measures and bounded zero-data continuation witnesses. Their total mass is bounded by the height-`h` capacity of the prescribed compact set; insert this bound into the coefficient-one positive-sign slice estimate. (manuscript, `thm:removal`) -/
theorem source_capacity_mass
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (Q : ReferenceCylinder n) (h : ℝ) (hh : 0 < h)
    (ψ φ : ObstacleDatum Q.domain Q.bottom)
    (hψ : Continuous ψ.function) (hφ : Continuous φ.function)
    (hψh : ∀ y, ψ.function y ≤ h) (hφh : ∀ y, φ.function y ≤ h)
    (F : Set (PParabolic.Space n × ℝ)) (hF : IsCompact F)
    (hFQ : F ⊆ cylinder Q) (hφF : tsupport φ.function ⊆ F)
    (Q₀ : ReferenceCylinder n)
    (hQdom : Q₀.domain = Q.domain) (hQbottom : Q₀.bottom = Q.bottom)
    (hQtop : Q.top < Q₀.top)
    (hsψ : tsupport ψ.function ⊆ cylinder Q₀)
    (hsχ : tsupport (maxObstacle ψ φ).function ⊆ cylinder Q₀)
    (hpE : PParabolic.IsEnergyExponent n p)
    (pathsE pathsF pathsU : ℕ → (T : ℝ) → (hT : Q₀.bottom < T) →
      PParabolic.FunctionSpaces.Evolution.HPath Q₀.domain.carrier Q₀.bottom T)
    (u z v : ℕ → PParabolic.Space n × ℝ → ℝ)
    (GE GF GU : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hsolution : ∀ j T (hT : Q₀.bottom < T),
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
        Q₀.domain.geometry.1 Q₀.domain.geometry.2.2.1 hpE hT 0
        (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j + 1) ψ.function)
        (pathsE j T hT) ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
        Q₀.domain.geometry.1 Q₀.domain.geometry.2.2.1 hpE hT 0
        (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j + 1) φ.function)
        (pathsF j T hT) ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
        Q₀.domain.geometry.1 Q₀.domain.geometry.2.2.1 hpE hT 0
        (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j + 1)
          (maxObstacle ψ φ).function) (pathsU j T hT))
    (hcompat : ∀ j T (hT : Q₀.bottom < T),
      (ContinuousOn (u j) (closure Q₀.domain.carrier ×ˢ Icc Q₀.bottom T) ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure Q₀.bottom T,
          (fun x => u j (x, t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure Q₀.domain.carrier]
            (PParabolic.FunctionSpaces.Evolution.HPath.interior (pathsE j T hT) t :
              PParabolic.Space n → ℝ))) ∧
      (ContinuousOn (z j) (closure Q₀.domain.carrier ×ˢ Icc Q₀.bottom T) ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure Q₀.bottom T,
          (fun x => z j (x, t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure Q₀.domain.carrier]
            (PParabolic.FunctionSpaces.Evolution.HPath.interior (pathsF j T hT) t :
              PParabolic.Space n → ℝ))) ∧
      (ContinuousOn (v j) (closure Q₀.domain.carrier ×ˢ Icc Q₀.bottom T) ∧
        ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure Q₀.bottom T,
          (fun x => v j (x, t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure Q₀.domain.carrier]
            (PParabolic.FunctionSpaces.Evolution.HPath.interior (pathsU j T hT) t :
              PParabolic.Space n → ℝ)))
    (hbounds : ∀ j y, y ∈ continuation Q₀.domain Q₀.bottom →
      0 ≤ u j y ∧ u j y ≤ h ∧ 0 ≤ z j y ∧ z j y ≤ h ∧ 0 ≤ v j y ∧ v j y ≤ h)
    (henergy : ∀ j T (_hT : Q₀.bottom < T),
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p Q₀.domain.carrier Q₀.bottom T
        (u j) (GE j) ∧
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p Q₀.domain.carrier Q₀.bottom T
        (z j) (GF j) ∧
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p Q₀.domain.carrier Q₀.bottom T
        (v j) (GU j))
    (hintegrable : ∀ j,
      Integrable (fun y => ((j + 1 : ℕ) : ℝ) * max (ψ.function y - u j y) 0)
        (volume.restrict (continuation Q₀.domain Q₀.bottom)) ∧
      Integrable (fun y => ((j + 1 : ℕ) : ℝ) * max (φ.function y - z j y) 0)
        (volume.restrict (continuation Q₀.domain Q₀.bottom)) ∧
      Integrable (fun y => ((j + 1 : ℕ) : ℝ) *
        max ((maxObstacle ψ φ).function y - v j y) 0)
        (volume.restrict (continuation Q₀.domain Q₀.bottom)))
    (horder : ∀ j y, y ∈ continuation Q₀.domain Q₀.bottom → u j y ≤ v j y)
    (hsourceorder : ∀ j y, y ∈ continuation Q₀.domain Q₀.bottom →
      ((j + 1 : ℕ) : ℝ) * max ((maxObstacle ψ φ).function y - v j y) 0 ≤
        ((j + 1 : ℕ) : ℝ) * max (ψ.function y - u j y) 0 +
          ((j + 1 : ℕ) : ℝ) * max (φ.function y - z j y) 0) :
    let d : GeneralReference.CapacityDatum n :=
      { toReferenceCylinder := Q
        height := h
        compactSet := F
        height_pos := hh
        isCompact := hF
        subset := hFQ };
    ∀ j,
      let rF : PParabolic.Space n × ℝ → ℝ := fun y =>
        ((j + 1 : ℕ) : ℝ) * max (φ.function y - z j y) 0
      ∃ ν : Measure (continuation d.domain d.bottom),
        IsLocallyFiniteMeasure ν ∧ Measure.Regular ν ∧
        ν.support ⊆ Subtype.val ⁻¹' d.compactSet ∧
        (∀ y ∈ continuation d.domain d.bottom, 0 ≤ rF y) ∧
        (∀ y ∈ continuation d.domain d.bottom, y ∉ d.compactSet → rF y = 0) ∧
        IntegrableOn rF d.compactSet volume ∧
        ν = Measure.comap (Subtype.val :
          continuation d.domain d.bottom → PParabolic.Space n × ℝ)
          (volume.withDensity (fun y => ENNReal.ofReal (rF y))) ∧
        ν Set.univ = ∫⁻ y in continuation d.domain d.bottom, ENNReal.ofReal (rF y) ∧
        ν ∈ admissibleSources p d ∧
        ν Set.univ ≤ GeneralReference.parabolicCapacity hn p (Or.inr hp) d ∧
        ν Set.univ < ⊤ ∧
        ∀ T (_hT : Q₀.bottom < T), ∀ t ∈ Icc Q₀.bottom T,
          Integrable (fun x => v j (x,t) - u j (x,t))
            (PParabolic.FunctionSpaces.spatialMeasure Q₀.domain.carrier) ∧
          (∫ x, v j (x,t) - u j (x,t)
            ∂PParabolic.FunctionSpaces.spatialMeasure Q₀.domain.carrier) ≤
            ∫ y, ((j + 1 : ℕ) : ℝ) * max (φ.function y - z j y) 0
              ∂volume.restrict (continuation Q₀.domain Q₀.bottom) ∧
          (∫⁻ x, ENNReal.ofReal (v j (x,t) - u j (x,t))
            ∂PParabolic.FunctionSpaces.spatialMeasure Q₀.domain.carrier) ≤
            GeneralReference.parabolicCapacity hn p (Or.inr hp) d := by
  classical
  intro d
  let Ω : Set (PParabolic.Space n × ℝ) := continuation d.domain d.bottom
  let hpW : PParabolic.IsWienerExponent n p := Or.inr hp
  have hpositive := PParabolic.Internal.TierC.ExistsPotentialUnionSubLe.positive_sign_mass hn p Q h hh ψ φ hψ hφ hψh hφh
    Q₀ hsψ hsχ
    hpE pathsE pathsF pathsU u z v GE GF GU hsolution hcompat hbounds henergy
    hintegrable horder hsourceorder
  have hcapFinite : GeneralReference.parabolicCapacity hn p hpW d < ⊤ :=
    (PParabolic.Internal.TierC.capacitaryMeasure_continuation hn p hpW d).2.2.2.2
  have hFmeas : MeasurableSet F := hF.isClosed.measurableSet
  have hΩopen : IsOpen Ω := Q.domain.geometry.1.prod isOpen_Ioi
  have hQ₀cyl : cylinder Q₀ = PParabolic.spaceTimeCylinder
      Q₀.domain.carrier Q₀.bottom Q₀.top := rfl
  have hQ₀meas : MeasurableSet (cylinder Q₀) :=
    (Q₀.domain.geometry.1.prod isOpen_Ioo).measurableSet
  have hQsubset : cylinder d.toReferenceCylinder ⊆ cylinder Q₀ := by
    intro y hy
    change y.1 ∈ Q.domain.carrier ∧ Q.bottom < y.2 ∧ y.2 < Q.top at hy
    change y.1 ∈ Q₀.domain.carrier ∧ Q₀.bottom < y.2 ∧ y.2 < Q₀.top
    rw [hQdom, hQbottom]
    exact ⟨hy.1, hy.2.1, lt_trans hy.2.2 hQtop⟩
  have hFQ₀ : F ⊆ cylinder Q₀ := hFQ.trans hQsubset
  intro j
  let N : ℕ := j + 1
  let rF : PParabolic.Space n × ℝ → ℝ := fun y =>
    (N : ℝ) * max (φ.function y - z j y) 0
  let S : ℝ := Q₀.top
  have hS : Q₀.bottom < S := by dsimp [S]; exact Q₀.bottom_lt_top
  have hpThreshold : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val :=
    PParabolic.old_energy_exponent_bridge hn hp
  obtain ⟨rawAdded, GrawAdded, hrawAddedEnergy, _hrawAddedSuper,
      hrawAddedSection, hrawAddedEquation⟩ :=
    PParabolic.Capacity.Internal.Evolution.Penalty.penalty_path_raw_supersolution_source
      hn p Q₀.domain.geometry.1 Q₀.domain.geometry.2.2.1 hpThreshold hS N h hh.le
      φ.function hφ (fun y => ⟨φ.nonneg y, hφh y⟩)
      (pathsF j S hS) (hsolution j S hS).2.1
  let fSource : PParabolic.Space n × ℝ → ℝ := fun y =>
    (N : ℝ) * max (φ.function y - max (rawAdded y) 0) 0
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
      Q₀.domain.carrier Q₀.bottom S = volume.restrict (cylinder Q₀) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
      Measure.prod_restrict, ← Measure.volume_eq_prod]
    rfl
  have hrawMeas : AEStronglyMeasurable rawAdded
      (volume.restrict (cylinder Q₀)) := by
    rw [← hμ]
    exact hrawAddedEnergy.value_memLp.aestronglyMeasurable
  let : IsFiniteMeasure (volume.restrict Q₀.domain.carrier) :=
    isFiniteMeasure_restrict.mpr Q₀.domain.geometry.2.2.1.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo Q₀.bottom S)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (cylinder Q₀)) := by
    rw [← hμ]
    change IsFiniteMeasure
      ((volume.restrict Q₀.domain.carrier).prod (volume.restrict (Ioo Q₀.bottom S)))
    infer_instance
  have hsectionTime : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure
      Q₀.bottom S,
      (fun x => rawAdded (x,t.val)) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure Q₀.domain.carrier]
        (fun x => z j (x,t.val)) := by
    filter_upwards [hrawAddedSection, (hcompat j S hS).2.1.2] with t hr hz
    filter_upwards [hr, hz] with x hr hz
    exact hr.trans hz.symm
  have hsectionVolume : ∀ᵐ t ∂volume.restrict (Ioo Q₀.bottom S),
      (fun x => rawAdded (x,t)) =ᵐ[volume.restrict Q₀.domain.carrier]
        (fun x => z j (x,t)) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp hsectionTime
  have hrawEq : rawAdded =ᵐ[
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
        Q₀.domain.carrier Q₀.bottom S] z j :=
    mass_ae_eq_of_sections hrawAddedEnergy (henergy j S hS).2.1 hsectionVolume
  have hrawEqVol : rawAdded =ᵐ[volume.restrict (cylinder Q₀)] z j := by
    rw [← hμ]
    exact hrawEq
  have hFsourceEq : fSource =ᵐ[volume.restrict F] rF := by
    filter_upwards [hrawEqVol.filter_mono
      (ae_mono (Measure.restrict_mono hFQ₀ le_rfl)),
      ae_restrict_mem hFmeas] with y hy hyF
    have hyQ : y ∈ cylinder Q := hFQ hyF
    have hyΩ : y ∈ continuation Q.domain Q.bottom := ⟨hyQ.1, hyQ.2.1⟩
    have hyΩ₀ : y ∈ continuation Q₀.domain Q₀.bottom := by
      simpa [hQdom, hQbottom] using hyΩ
    have hz := hbounds j y hyΩ₀
    dsimp [fSource, rF, N]
    rw [hy, max_eq_left hz.2.2.1]
  have hφBound (y : PParabolic.Space n × ℝ) : 0 ≤ φ.function y ∧ φ.function y ≤ h :=
    ⟨φ.nonneg y, hφh y⟩
  have hfMeas : AEStronglyMeasurable fSource
      (volume.restrict (cylinder Q₀)) := by
    dsimp [fSource]
    exact (aemeasurable_const.mul ((hφ.aemeasurable.sub
      (hrawMeas.aemeasurable.max aemeasurable_const)).max
        aemeasurable_const)).aestronglyMeasurable
  have hfBound (y : PParabolic.Space n × ℝ) :
      ‖fSource y‖ ≤ (N : ℝ) * h := by
    dsimp [fSource]
    rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg N) (le_max_right _ _))]
    exact mul_le_mul_of_nonneg_left
      (max_le ((sub_le_self _ (le_max_right _ _)).trans (hφBound y).2) hh.le)
      (Nat.cast_nonneg N)
  have hf : MemLp fSource ⊤ (volume.restrict (cylinder Q₀)) :=
    MemLp.of_bound hfMeas ((N : ℝ) * h) (ae_of_all _ hfBound)
  have hf0 : ∀ᵐ y ∂volume.restrict (cylinder Q₀), 0 ≤ fSource y :=
    ae_of_all _ (fun y => mul_nonneg (Nat.cast_nonneg N) (le_max_right _ _))
  have hub : ∀ᵐ y ∂volume.restrict (cylinder Q₀),
      0 ≤ rawAdded y ∧ rawAdded y ≤ h := by
    filter_upwards [hrawEqVol, ae_restrict_mem hQ₀meas] with y hy hyQ
    have hyΩ : y ∈ continuation Q₀.domain Q₀.bottom :=
      ⟨hyQ.1, hyQ.2.1⟩
    have hz := hbounds j y hyΩ
    rw [hy]
    exact ⟨hz.2.2.1, hz.2.2.2.1⟩
  have heq : ∀ η : PParabolic.Analysis.smoothTestSubmodule (cylinder Q₀),
      (∫ y in cylinder Q₀,
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p rawAdded GrawAdded η.val y) =
      ∫ y in cylinder Q₀, fSource y * η.val y := by
    intro η
    simpa only [fSource, S, cylinder] using hrawAddedEquation η
  let g := PParabolic.Capacity.sourceDensityVersion Q₀ d.compactSet fSource hf
  let ν : Measure Ω := Measure.comap (Subtype.val : Ω → PParabolic.Space n × ℝ)
    (volume.withDensity (fun y => ENNReal.ofReal
      (PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity d.compactSet g y)))
  have hsourceDensity := PParabolic.Capacity.sourceDensityVersion_spec hn p hpW Q₀ d hQsubset
    rawAdded fSource GrawAdded hrawAddedEnergy hf hf0 hub heq
  rcases hsourceDensity with ⟨_hgMeas, _hgbound, _hgsupport, hgAE,
    hfIntOn, _hgIntOn, _hνfinite, hνloc, hνreg, hνsupport,
    hνunivK, _, _⟩
  have hprofile := PParabolic.Internal.TierC.SourceRestriction.homogeneous_tail_profile hn p hpW Q₀ d hQsubset
    rawAdded fSource GrawAdded hrawAddedEnergy hf hf0 hub heq
  rcases hprofile with ⟨_hνloc', _hνreg', _hνsupport', _hνfinite',
    ⟨witness, H, _hmeas, hbound, hlocal, _hcoherent, hzero, hpotential⟩⟩
  rcases hpotential with ⟨hΩ, representative, hrep, hRieszRep⟩
  have hEqOn : EqOn representative witness Ω := by
    intro y hy
    apply EReal.coe_injective
    exact hrep ⟨y, hy⟩
  have hRiesz : PParabolic.IsRieszMeasure p Ω witness ν :=
    PParabolic.IsRieszMeasure.congr_on
      p Ω hΩ representative witness hEqOn ν hRieszRep
  have hweak : PParabolic.IsWeakSupersolution p Ω witness := by
    rcases hRiesz with ⟨_, _, H', hH', htests⟩
    refine ⟨hlocal, H', hH', ?_⟩
    intro η hη
    rw [(htests η).2]
    exact integral_nonneg fun y => hη y.val
  have hνsupportF : ν.support ⊆ Subtype.val ⁻¹' F := by
    change ν.support ⊆ {z | (z : PParabolic.Space n × ℝ) ∈ F}
    exact hνsupport
  have hAdmissible : ν ∈ admissibleSources p d := by
    refine ⟨?_, ⟨witness, ?_, hweak, hRiesz, hzero⟩⟩
    · simpa [d] using hνsupportF
    · intro y hy
      exact hbound y hy
  have hsourceNonneg : ∀ y ∈ Ω, 0 ≤ rF y := by
    intro y hy
    exact mul_nonneg (Nat.cast_nonneg N) (le_max_right _ _)
  have hsourceZero : ∀ y ∈ Ω, y ∉ F → rF y = 0 := by
    intro y hy hyF
    have hφzero : φ.function y = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hts => hyF (hφF hts))
    have hz := hbounds j y (by simpa [hQdom, hQbottom] using hy)
    dsimp [rF]
    rw [hφzero]
    simp [max_eq_right (neg_nonpos.mpr hz.2.2.1)]
  have hDensityAE :
      (fun y => ENNReal.ofReal
        (PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity d.compactSet g y))
        =ᵐ[volume.restrict Ω] fun y => ENNReal.ofReal (rF y) := by
    filter_upwards [ae_restrict_of_ae hgAE,
      ae_restrict_of_ae ((ae_restrict_iff' hFmeas).1 hFsourceEq),
      ae_restrict_mem hΩopen.measurableSet] with y hg hy hyΩ
    by_cases hyF : y ∈ F
    · have hgy : g y = fSource y := by
        simpa [PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity, d, hyF] using hg
      simpa [PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity, d, hyF]
        using congrArg ENNReal.ofReal (hgy.trans (hy hyF))
    · simp [PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity, d, hyF,
        hsourceZero y hyΩ hyF]
  let embedding := MeasurableEmbedding.subtype_coe hΩopen.measurableSet
  have hνDensity : ν = Measure.comap (Subtype.val : Ω → PParabolic.Space n × ℝ)
      (volume.withDensity (fun y => ENNReal.ofReal (rF y))) := by
    ext A hA
    have himage := embedding.measurableSet_image' hA
    have hsub : (Subtype.val : Ω → PParabolic.Space n × ℝ) '' A ⊆ Ω := by
      rintro _ ⟨y, _, rfl⟩
      exact y.property
    dsimp only [ν]
    rw [embedding.comap_apply, embedding.comap_apply,
      withDensity_apply _ himage, withDensity_apply _ himage]
    exact lintegral_congr_ae
      (hDensityAE.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl)))
  have hνmassActual : ν Set.univ =
      ∫⁻ y in Ω, ENNReal.ofReal (rF y) := by
    rw [hνDensity, embedding.comap_apply, Set.image_univ, Subtype.range_coe_subtype,
      Set.ofPred_mem_eq, withDensity_apply _ hΩopen.measurableSet]
  have hmassCap : ν Set.univ ≤ GeneralReference.parabolicCapacity hn p hpW d := by
    have hmax := (PParabolic.Internal.TierC.parabolicCapacity_eq_sup hn p hpW d).2.1
    have hKmass := hmax _ hAdmissible
    exact hνunivK.trans_le hKmass
  have hmassFinite : ν Set.univ < ⊤ :=
    lt_of_le_of_lt hmassCap hcapFinite
  have hsourceInt : IntegrableOn rF F volume := by
    change Integrable rF (volume.restrict F)
    exact hfIntOn.congr hFsourceEq
  have hsourceCap : ∫⁻ y in Ω, ENNReal.ofReal (rF y) ≤
      GeneralReference.parabolicCapacity hn p hpW d := by
    rw [← hνmassActual]
    exact hmassCap
  have hsourceCap₀ : ∫⁻ y in continuation Q₀.domain Q₀.bottom,
      ENNReal.ofReal (rF y) ≤ GeneralReference.parabolicCapacity hn p hpW d := by
    simpa [Ω, d, hQdom, hQbottom] using hsourceCap
  refine ⟨ν, ?_, ?_, ?_, hsourceNonneg, hsourceZero, hsourceInt,
    hνDensity, hνmassActual, hAdmissible, hmassCap, hmassFinite, ?_⟩
  · exact hνloc
  · exact hνreg
  · simpa [d] using hνsupportF
  · intro T hT t ht
    rcases hpositive j T hT t ht with ⟨hint, hreal, hlin⟩
    exact ⟨hint, hreal, hlin.trans hsourceCap₀⟩


end PParabolic.Internal.TierC.ExistsPotentialUnionSubLe

end
