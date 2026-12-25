/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.Obstacle.ExistsPenaltyFamilyDegenerate.Proof
public import PParabolic.GeneralReference.MaxObstacle
import PParabolic.Boundary.Necessity.RemovalRetainedObstacleComposition
import Mathlib.Tactic

/-! Positive-sign mass estimate for the potential union estimate. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set MeasureTheory Filter PParabolic.GeneralReference
open scoped ENNReal Topology

namespace PParabolic.Internal.TierC.ExistsPotentialUnionSubLe

private theorem closed_slice_mass
    {n : ℕ} {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) {b S : ℝ} (hbS : b < S)
    (w : PParabolic.Space n × ℝ → ℝ)
    (hw : ContinuousOn w (closure D ×ˢ Icc b S))
    (hpos : ∀ x ∈ D, ∀ t ∈ Ioo b S, 0 ≤ w (x,t)) {M : ℝ}
    (hmass : ∀ᵐ t ∂volume.restrict (Ioo b S), (∫ x in D, w (x,t)) ≤ M) :
    ∀ t ∈ Icc b S, Integrable (fun x => w (x,t)) (volume.restrict D) ∧
      (∫ x in D, w (x,t)) ≤ M ∧
      (∫⁻ x in D, ENNReal.ofReal (w (x,t))) ≤ ENNReal.ofReal M := by
  let μ : Measure (PParabolic.Space n) := volume.restrict D
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  obtain ⟨B, hB⟩ := (hDb.isCompact_closure.prod isCompact_Icc).exists_bound_of_continuousOn hw
  have hmeas (t : ℝ) (ht : t ∈ Icc b S) :
      AEStronglyMeasurable (fun x => w (x,t)) μ := by
    have hs : ContinuousOn (fun x => w (x,t)) D :=
      hw.comp (continuousOn_id.prodMk continuousOn_const)
        (fun _ hx => ⟨subset_closure hx, ht⟩)
    exact hs.aestronglyMeasurable hD.measurableSet
  have hbound (t : ℝ) (ht : t ∈ Icc b S) :
      ∀ᵐ x ∂μ, ‖w (x,t)‖ ≤ B := by
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    exact hB (x,t) ⟨subset_closure hx, ht⟩
  have htime (x : PParabolic.Space n) (hx : x ∈ D) :
      ContinuousOn (fun t => w (x,t)) (Icc b S) :=
    hw.comp (continuousOn_const.prodMk continuousOn_id)
      (fun _ ht => ⟨subset_closure hx, ht⟩)
  let m : ℝ → ℝ := fun t => ∫ x, w (x,t) ∂μ
  have hm : ContinuousOn m (Icc b S) := by
    apply continuousOn_of_dominated hmeas hbound (integrable_const B)
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    exact htime x hx
  have hsub : Ioo b S ⊆ Icc b S := Ioo_subset_Icc_self
  have hmax : (fun t => max (m t) M) =ᵐ[volume.restrict (Ioo b S)] (fun _ => M) :=
    hmass.mono (fun _ ht => max_eq_right ht)
  have hmassOpen (t : ℝ) (ht : t ∈ Ioo b S) : m t ≤ M := by
    have hmaxCont : ContinuousOn (fun t => max (m t) M) (Ioo b S) :=
      continuous_max.continuousOn.comp ((hm.mono hsub).prodMk continuousOn_const)
        (fun _ _ => Set.mem_univ _)
    have hEq := Measure.eqOn_open_of_ae_eq hmax isOpen_Ioo hmaxCont continuousOn_const
    exact (max_eq_right_iff).mp (hEq ht)
  have hclosure : closure (Ioo b S) = Icc b S := closure_Ioo hbS.ne
  intro t ht
  have htClosure : t ∈ closure (Ioo b S) := hclosure ▸ ht
  have hreal : m t ≤ M :=
    le_on_closure hmassOpen (hclosure.symm ▸ hm) continuousOn_const htClosure
  have hInt : Integrable (fun x => w (x,t)) μ :=
    (MemLp.of_bound (hmeas t ht) B (hbound t ht)).integrable le_top
  have hposClosed : ∀ᵐ x ∂μ, 0 ≤ w (x,t) := by
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    exact le_on_closure (hpos x hx) continuousOn_const
      (hclosure.symm ▸ htime x hx) htClosure
  refine ⟨hInt, hreal, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hInt hposClosed]
  exact ENNReal.ofReal_le_ofReal hreal

private theorem ae_eq_of_sections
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
  have hmksections : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, hUm.mk U (x,t) = hVm.mk V (x,t) := by
    filter_upwards [hsections,
      PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hUm.ae_eq_mk,
      PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hVm.ae_eq_mk]
      with t ht hUk hVk
    filter_upwards [ht, hUk, hVk] with x htx huk hvk
    exact huk.symm.trans (htx.trans hvk)
  have hset : MeasurableSet {y : PParabolic.Space n × ℝ |
      hUm.mk U y = hVm.mk V y} :=
    measurableSet_eq_fun hUm.stronglyMeasurable_mk.measurable hVm.stronglyMeasurable_mk.measurable
  have hmk : hUm.mk U =ᵐ[μ.prod ν] hVm.mk V := by
    exact (Measure.ae_prod_iff_ae_ae hset).2
      ((Measure.ae_ae_comm hset).mpr hmksections)
  rw [hmeasure]
  exact hUm.ae_eq_mk.trans (hmk.trans hVm.ae_eq_mk.symm)

/-- For the fixed paths and representatives, the signed-source argument gives an integrable, nonnegative difference slice at every closed trace time, with real and nonnegative masses bounded by the added source mass. (manuscript, `thm:removal`) -/
theorem positive_sign_mass
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (Q : ReferenceCylinder n) (h : ℝ) (hh : 0 < h)
    (ψ φ : ObstacleDatum Q.domain Q.bottom)
    (hψ : Continuous ψ.function) (hφ : Continuous φ.function)
    (hψh : ∀ y, ψ.function y ≤ h) (hφh : ∀ y, φ.function y ≤ h)
    (Q₀ : ReferenceCylinder n)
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
    ∀ j T (_hT : Q₀.bottom < T),
      ∀ t ∈ Icc Q₀.bottom T,
        (Integrable (fun x => v j (x,t) - u j (x,t))
          (PParabolic.FunctionSpaces.spatialMeasure Q₀.domain.carrier) ∧
        ((∫ x, v j (x,t) - u j (x,t)
            ∂(PParabolic.FunctionSpaces.spatialMeasure Q₀.domain.carrier)) ≤
          ∫ y, ((j + 1 : ℕ) : ℝ) * max (φ.function y - z j y) 0
            ∂(volume.restrict (continuation Q₀.domain Q₀.bottom))) ∧
        ((∫⁻ x, ENNReal.ofReal (v j (x,t) - u j (x,t))
            ∂(PParabolic.FunctionSpaces.spatialMeasure Q₀.domain.carrier)) ≤
          ∫⁻ y, ENNReal.ofReal (((j + 1 : ℕ) : ℝ) * max (φ.function y - z j y) 0)
            ∂(volume.restrict (continuation Q₀.domain Q₀.bottom)))) := by
  intro j T _hT
  classical
  let D := Q₀.domain.carrier
  let b := Q₀.bottom
  let χ : PParabolic.Space n × ℝ → ℝ := fun y => max (ψ.function y) (φ.function y)
  let N : ℕ := j + 1
  let S : ℝ := max T Q₀.top + 1
  have hTS : T < S := by dsimp [S]; have := le_max_left T Q₀.top; linarith
  have hQtopS : Q₀.top < S := by dsimp [S]; have := le_max_right T Q₀.top; linarith
  have hbS : b < S := lt_trans _hT hTS
  have hχ : Continuous χ := by
    simpa only [χ, maxObstacle] using hψ.max hφ
  have hχbound (y : PParabolic.Space n × ℝ) : 0 ≤ χ y ∧ χ y ≤ h := by
    exact ⟨(ψ.nonneg y).trans (le_max_left _ _),
      max_le (hψh y) (hφh y)⟩
  have hψbound (y : PParabolic.Space n × ℝ) : 0 ≤ ψ.function y ∧ ψ.function y ≤ h :=
    ⟨ψ.nonneg y, hψh y⟩
  have hφbound (y : PParabolic.Space n × ℝ) : 0 ≤ φ.function y ∧ φ.function y ≤ h :=
    ⟨φ.nonneg y, hφh y⟩
  have hχsupport : tsupport χ ⊆ D ×ˢ Ioo b S := by
    intro y hy
    have hq := hsχ hy
    exact ⟨hq.1, hq.2.1, lt_trans hq.2.2 hQtopS⟩
  have hψsupport : tsupport ψ.function ⊆ D ×ˢ Ioo b S := by
    intro y hy
    have hq := hsψ hy
    exact ⟨hq.1, hq.2.1, lt_trans hq.2.2 hQtopS⟩
  obtain ⟨δ, hδ, _hδS, hstrip⟩ :=
    PParabolic.Boundary.Internal.Necessity.removal_penalty_pair_initial_zero_strip
      hn p Q₀.domain.geometry.1 Q₀.domain.geometry.2.2.1 hpE hbS N h hh.le
      χ ψ.function hχ hψ (maxObstacle ψ φ).compactSupport ψ.compactSupport
      hχsupport hψsupport hχbound hψbound (pathsU j S hbS) (pathsE j S hbS)
      (hsolution j S hbS).2.2 (hsolution j S hbS).1
  obtain ⟨rawUnion, GrawUnion, hrawUnionEnergy, _hrawUnionSuper, hrawUnionSection,
      hrawUnionEquation⟩ :=
    PParabolic.Capacity.Internal.Evolution.Penalty.penalty_path_raw_supersolution_source
      hn p Q₀.domain.geometry.1 Q₀.domain.geometry.2.2.1 hpE hbS N h hh.le
      χ hχ hχbound (pathsU j S hbS) (hsolution j S hbS).2.2
  obtain ⟨rawRetained, GrawRetained, hrawRetainedEnergy, _hrawRetainedSuper,
      hrawRetainedSection, hrawRetainedEquation⟩ :=
    PParabolic.Capacity.Internal.Evolution.Penalty.penalty_path_raw_supersolution_source
      hn p Q₀.domain.geometry.1 Q₀.domain.geometry.2.2.1 hpE hbS N h hh.le
      ψ.function hψ hψbound (pathsE j S hbS) (hsolution j S hbS).1
  obtain ⟨rawAdded, GrawAdded, hrawAddedEnergy, _hrawAddedSuper, hrawAddedSection,
      hrawAddedEquation⟩ :=
    PParabolic.Capacity.Internal.Evolution.Penalty.penalty_path_raw_supersolution_source
      hn p Q₀.domain.geometry.1 Q₀.domain.geometry.2.2.1 hpE hbS N h hh.le
      φ.function hφ hφbound (pathsF j S hbS) (hsolution j S hbS).2.1

  have hsecUnionTime : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S,
      (fun x => rawUnion (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => v j (x,t.val)) := by
    filter_upwards [hrawUnionSection, (hcompat j S hbS).2.2.2] with t hr hc
    filter_upwards [hr, hc] with x hr hc
    exact hr.trans hc.symm
  have hsecRetainedTime : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S,
      (fun x => rawRetained (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => u j (x,t.val)) := by
    filter_upwards [hrawRetainedSection, (hcompat j S hbS).1.2] with t hr hc
    filter_upwards [hr, hc] with x hr hc
    exact hr.trans hc.symm
  have hsecAddedTime : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S,
      (fun x => rawAdded (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => z j (x,t.val)) := by
    filter_upwards [hrawAddedSection, (hcompat j S hbS).2.1.2] with t hr hc
    filter_upwards [hr, hc] with x hr hc
    exact hr.trans hc.symm
  have hsecUnion : ∀ᵐ t ∂volume.restrict (Ioo b S),
      (fun x => rawUnion (x,t)) =ᵐ[volume.restrict D] (fun x => v j (x,t)) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp hsecUnionTime
  have hsecRetained : ∀ᵐ t ∂volume.restrict (Ioo b S),
      (fun x => rawRetained (x,t)) =ᵐ[volume.restrict D] (fun x => u j (x,t)) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp hsecRetainedTime
  have hsecAdded : ∀ᵐ t ∂volume.restrict (Ioo b S),
      (fun x => rawAdded (x,t)) =ᵐ[volume.restrict D] (fun x => z j (x,t)) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp hsecAddedTime
  have hrawUnionCommon := ae_eq_of_sections hrawUnionEnergy (henergy j S hbS).2.2 hsecUnion
  have hrawRetainedCommon := ae_eq_of_sections hrawRetainedEnergy (henergy j S hbS).1 hsecRetained
  have hrawAddedCommon := ae_eq_of_sections hrawAddedEnergy (henergy j S hbS).2.1 hsecAdded
  let Q := PParabolic.spaceTimeCylinder D b S
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b S
  have hμ : μ = volume.restrict Q := by
    simp only [μ, Q, PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
      PParabolic.spaceTimeCylinder, Measure.volume_eq_prod, ← Measure.prod_restrict]
  let : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr Q₀.domain.geometry.2.2.1.measure_lt_top.ne
  let : IsFiniteMeasure μ := by
    change IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo b S)))
    infer_instance
  have hQsubset : Q ⊆ continuation Q₀.domain b := by
    intro y hy
    exact ⟨hy.1, hy.2.1⟩
  have hQ : ∀ᵐ y ∂μ, y ∈ Q := by
    rw [hμ]
    exact ae_restrict_mem (show MeasurableSet Q from
      Q₀.domain.geometry.1.measurableSet.prod measurableSet_Ioo)
  have hpositive : ∀ᵐ y ∂μ, 0 ≤ rawUnion y - rawRetained y := by
    filter_upwards [hrawUnionCommon, hrawRetainedCommon, hQ] with y hyU hyE hyQ
    have hycont : y ∈ continuation Q₀.domain b := hQsubset hyQ
    have horder' := horder j y hycont
    rw [hyU, hyE]
    exact sub_nonneg.mpr horder'

  let rUnionRaw : PParabolic.Space n × ℝ → ℝ := fun y =>
    (N : ℝ) * max (χ y - max (rawUnion y) 0) 0
  let rRetainedRaw : PParabolic.Space n × ℝ → ℝ := fun y =>
    (N : ℝ) * max (ψ.function y - max (rawRetained y) 0) 0
  let rAddedRaw : PParabolic.Space n × ℝ → ℝ := fun y =>
    (N : ℝ) * max (φ.function y - max (rawAdded y) 0) 0
  have hrUnionMeas : AEStronglyMeasurable rUnionRaw μ := by
    dsimp only [rUnionRaw]
    exact (aemeasurable_const.mul ((hχ.aemeasurable.sub
      (hrawUnionEnergy.value_memLp.aestronglyMeasurable.aemeasurable.max aemeasurable_const)).max
        aemeasurable_const)).aestronglyMeasurable
  have hrRetainedMeas : AEStronglyMeasurable rRetainedRaw μ := by
    dsimp only [rRetainedRaw]
    exact (aemeasurable_const.mul ((hψ.aemeasurable.sub
      (hrawRetainedEnergy.value_memLp.aestronglyMeasurable.aemeasurable.max aemeasurable_const)).max
        aemeasurable_const)).aestronglyMeasurable
  have hrAddedMeas : AEStronglyMeasurable rAddedRaw μ := by
    dsimp only [rAddedRaw]
    exact (aemeasurable_const.mul ((hφ.aemeasurable.sub
      (hrawAddedEnergy.value_memLp.aestronglyMeasurable.aemeasurable.max aemeasurable_const)).max
        aemeasurable_const)).aestronglyMeasurable
  have hrUnionBound (y : PParabolic.Space n × ℝ) : ‖rUnionRaw y‖ ≤ (N : ℝ) * h := by
    dsimp only [rUnionRaw]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg N) (le_max_right _ _))]
    exact mul_le_mul_of_nonneg_left
      (max_le ((sub_le_self _ (le_max_right _ _)).trans (hχbound y).2) hh.le)
      (Nat.cast_nonneg N)
  have hrRetainedBound (y : PParabolic.Space n × ℝ) : ‖rRetainedRaw y‖ ≤ (N : ℝ) * h := by
    dsimp only [rRetainedRaw]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg N) (le_max_right _ _))]
    exact mul_le_mul_of_nonneg_left
      (max_le ((sub_le_self _ (le_max_right _ _)).trans (hψbound y).2) hh.le)
      (Nat.cast_nonneg N)
  have hrAddedBound (y : PParabolic.Space n × ℝ) : ‖rAddedRaw y‖ ≤ (N : ℝ) * h := by
    dsimp only [rAddedRaw]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg N) (le_max_right _ _))]
    exact mul_le_mul_of_nonneg_left
      (max_le ((sub_le_self _ (le_max_right _ _)).trans (hφbound y).2) hh.le)
      (Nat.cast_nonneg N)
  have hrUnion : MemLp rUnionRaw (⊤ : ℝ≥0∞) μ :=
    MemLp.of_bound hrUnionMeas _ (ae_of_all _ hrUnionBound)
  have hrRetained : MemLp rRetainedRaw (⊤ : ℝ≥0∞) μ :=
    MemLp.of_bound hrRetainedMeas _ (ae_of_all _ hrRetainedBound)
  have hrAdded : MemLp rAddedRaw (⊤ : ℝ≥0∞) μ :=
    MemLp.of_bound hrAddedMeas _ (ae_of_all _ hrAddedBound)
  have hf0 : ∀ᵐ y ∂μ, 0 ≤ rAddedRaw y :=
    ae_of_all _ (fun y => mul_nonneg (Nat.cast_nonneg N) (le_max_right _ _))
  let gSource : PParabolic.Space n × ℝ → ℝ := fun y => rUnionRaw y - rRetainedRaw y
  have hgSource : MemLp gSource p.dual.q μ := (hrUnion.sub hrRetained).mono_exponent le_top

  have hrUnionEq : rUnionRaw =ᵐ[μ] fun y =>
      (N : ℝ) * max (χ y - v j y) 0 := by
    filter_upwards [hrawUnionCommon, hQ] with y hy hqy
    have hycont : y ∈ continuation Q₀.domain b := hQsubset hqy
    have hv0 := (hbounds j y hycont).2.2.2.2.1
    simp only [rUnionRaw]
    rw [hy, max_eq_left hv0]
  have hrRetainedEq : rRetainedRaw =ᵐ[μ] fun y =>
      (N : ℝ) * max (ψ.function y - u j y) 0 := by
    filter_upwards [hrawRetainedCommon, hQ] with y hy hqy
    have hycont : y ∈ continuation Q₀.domain b := hQsubset hqy
    have hu0 := (hbounds j y hycont).1
    simp only [rRetainedRaw]
    rw [hy, max_eq_left hu0]
  have hrAddedEq : rAddedRaw =ᵐ[μ] fun y =>
      (N : ℝ) * max (φ.function y - z j y) 0 := by
    filter_upwards [hrawAddedCommon, hQ] with y hy hqy
    have hycont : y ∈ continuation Q₀.domain b := hQsubset hqy
    have hz0 := (hbounds j y hycont).2.2.1
    simp only [rAddedRaw]
    rw [hy, max_eq_left hz0]
  have hgf : ∀ᵐ y ∂μ, gSource y ≤ rAddedRaw y := by
    filter_upwards [hrUnionEq, hrRetainedEq, hrAddedEq, hQ] with y hU hE hF hyQ
    have hycont : y ∈ continuation Q₀.domain b := hQsubset hyQ
    have hs := hsourceorder j y hycont
    dsimp [gSource] at *
    rw [hU, hE, hF]
    dsimp [χ, maxObstacle, N] at hs
    linarith

  have htrace := PParabolic.Boundary.Internal.Necessity.removal_actual_raw_pair_zero_trace
    hn p Q₀.domain.geometry.1 Q₀.domain.geometry.2.2.1 hpE hbS N h hh.le
    χ ψ.function hχ hψ hχbound hψbound
    (pathsU j S hbS) (pathsE j S hbS) (hsolution j S hbS).2.2 (hsolution j S hbS).1
    rawUnion rawRetained GrawUnion GrawRetained
    hrawUnionEnergy hrawRetainedEnergy hrawUnionSection hrawRetainedSection
  obtain ⟨C, _hC, hL2⟩ := PParabolic.Boundary.Internal.Necessity.removal_hpath_uniform_L2_slices
    hbS (pathsU j S hbS) (pathsE j S hbS) rawUnion rawRetained
    hrawUnionSection hrawRetainedSection
  have hinitial := PParabolic.Boundary.Internal.Necessity.removal_initial_l2_limit_from_path_zero_strip
    D Q₀.domain.geometry.1 Q₀.domain.geometry.2.2.1 rawUnion rawRetained
    GrawUnion GrawRetained hrawUnionEnergy hrawRetainedEnergy (pathsU j S hbS) (pathsE j S hbS)
    hrawUnionSection hrawRetainedSection δ hδ hstrip

  have hrawUnionEq (η : PParabolic.Analysis.smoothTestSubmodule Q) :
      (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p rawUnion GrawUnion η y ∂μ) =
        ∫ y, rUnionRaw y * η.val y ∂μ := by
    rw [hμ]
    simpa only [rUnionRaw] using hrawUnionEquation η
  have hrawRetainedEq (η : PParabolic.Analysis.smoothTestSubmodule Q) :
      (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p rawRetained GrawRetained η y ∂μ) =
        ∫ y, rRetainedRaw y * η.val y ∂μ := by
    rw [hμ]
    simpa only [rRetainedRaw] using hrawRetainedEquation η
  have hEquation : ∀ η : PParabolic.Analysis.smoothTestSubmodule Q,
      (∫ y, -(rawUnion y - rawRetained y) *
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
        inner ℝ (PParabolic.Equation.pFlux p (GrawUnion y) -
            PParabolic.Equation.pFlux p (GrawRetained y))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y) ∂μ) =
        ∫ y, gSource y * η.val y ∂μ := by
    intro η
    have hηlp : MemLp η.val 1 μ :=
      η.property.1.continuous.memLp_of_hasCompactSupport η.property.2.1
    have hriU : Integrable (fun y => rUnionRaw y * η.val y) μ :=
      hrUnion.integrable_mul hηlp
    have hriE : Integrable (fun y => rRetainedRaw y * η.val y) μ :=
      hrRetained.integrable_mul hηlp
    have hwiU : Integrable
        (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p rawUnion GrawUnion η.val) μ :=
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.integrable_weakIntegrand
        (h := hrawUnionEnergy) Q₀.domain.geometry.2.2.1 η.property.1 η.property.2.1
    have hwiE : Integrable
        (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p rawRetained GrawRetained η.val) μ :=
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.integrable_weakIntegrand
        (h := hrawRetainedEnergy) Q₀.domain.geometry.2.2.1 η.property.1 η.property.2.1
    calc
      _ = (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p rawUnion GrawUnion η.val y ∂μ) -
          ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p rawRetained GrawRetained η.val y ∂μ := by
        rw [← integral_sub hwiU hwiE]
        apply integral_congr_ae
        filter_upwards [] with y
        simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, inner_sub_left]
        ring
      _ = (∫ y, rUnionRaw y * η.val y ∂μ) -
          ∫ y, rRetainedRaw y * η.val y ∂μ := by rw [hrawUnionEq η, hrawRetainedEq η]
      _ = ∫ y, gSource y * η.val y ∂μ := by
        rw [← integral_sub hriU hriE]
        apply integral_congr_ae
        filter_upwards [] with y
        dsimp [gSource]
        ring

  have hmass := PParabolic.Boundary.Internal.Necessity.original_bounded_signed_forcing_slice_mass
    hn p D Q₀.domain.geometry.1 Q₀.domain.geometry.2.2.1 hbS
    rawUnion rawRetained GrawUnion GrawRetained hrawUnionEnergy hrawRetainedEnergy
    ⟨C, hL2⟩ htrace hpositive rAddedRaw hrAdded hf0 gSource hgSource hgf hEquation hinitial

  let rAdded : PParabolic.Space n × ℝ → ℝ := fun y =>
    ((j + 1 : ℕ) : ℝ) * max (φ.function y - z j y) 0
  have hrAddedCommon : rAddedRaw =ᵐ[μ] rAdded := by
    simpa only [rAdded] using hrAddedEq
  have hrAddedIntegrable : Integrable rAdded
      (volume.restrict (continuation Q₀.domain b)) := (hintegrable j).2.1
  have hrAddedNonneg : ∀ y, 0 ≤ rAdded y := by
    intro y
    exact mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)
  let M : ℝ := ∫ y, rAdded y ∂volume.restrict (continuation Q₀.domain b)
  have hMnonneg : 0 ≤ M := integral_nonneg fun y => hrAddedNonneg y
  have hMlin : ENNReal.ofReal M =
      ∫⁻ y, ENNReal.ofReal (rAdded y)
        ∂volume.restrict (continuation Q₀.domain b) :=
    ofReal_integral_eq_lintegral_ofReal hrAddedIntegrable
      (Filter.Eventually.of_forall hrAddedNonneg)
  have hmassSource : (∫⁻ y, ENNReal.ofReal (rAddedRaw y) ∂μ) ≤
      ∫⁻ y, ENNReal.ofReal (rAdded y)
        ∂volume.restrict (continuation Q₀.domain b) := by
    have heq : rAddedRaw =ᵐ[volume.restrict Q] rAdded := by
      rw [← hμ]
      exact hrAddedCommon
    calc
      _ = ∫⁻ y, ENNReal.ofReal (rAdded y) ∂volume.restrict Q := by
        rw [hμ]
        apply lintegral_congr_ae
        filter_upwards [heq] with y hy
        rw [hy]
      _ = ∫⁻ y in Q, ENNReal.ofReal (rAdded y) := rfl
      _ ≤ ∫⁻ y in continuation Q₀.domain b, ENNReal.ofReal (rAdded y) :=
        lintegral_mono_set hQsubset

  have hresultS : ∀ᵐ t ∂volume.restrict (Ioo b S),
      (Integrable (fun x => v j (x,t) - u j (x,t))
          (PParabolic.FunctionSpaces.spatialMeasure D) ∧
        (∫ x, v j (x,t) - u j (x,t)
            ∂PParabolic.FunctionSpaces.spatialMeasure D) ≤ M) ∧
        (∫⁻ x, ENNReal.ofReal (v j (x,t) - u j (x,t))
            ∂PParabolic.FunctionSpaces.spatialMeasure D) ≤
          ∫⁻ y, ENNReal.ofReal (rAdded y)
            ∂volume.restrict (continuation Q₀.domain b) := by
    filter_upwards [hmass, hL2, hsecUnion, hsecRetained,
      ae_restrict_mem (show MeasurableSet (Ioo b S) from measurableSet_Ioo)]
      with t hmass_t hL2_t hsecU hsecE htset
    have hV2 : MemLp (fun x => v j (x,t)) 2
        (PParabolic.FunctionSpaces.spatialMeasure D) :=
      (memLp_congr_ae hsecU).1 hL2_t.1
    have hU2 : MemLp (fun x => u j (x,t)) 2
        (PParabolic.FunctionSpaces.spatialMeasure D) :=
      (memLp_congr_ae hsecE).1 hL2_t.2.1
    have hdiffInt : Integrable (fun x => v j (x,t) - u j (x,t))
        (PParabolic.FunctionSpaces.spatialMeasure D) :=
      (hV2.sub hU2).integrable (by norm_num)
    have hdiff : (fun x => rawUnion (x,t) - rawRetained (x,t)) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => v j (x,t) - u j (x,t)) := by
      filter_upwards [hsecU, hsecE] with x hxU hxE
      exact congrArg₂ (fun a b : ℝ => a-b) hxU hxE
    have hlinEq :
        (∫⁻ x, ENNReal.ofReal (v j (x,t)-u j (x,t))
          ∂PParabolic.FunctionSpaces.spatialMeasure D) =
        (∫⁻ x, ENNReal.ofReal (rawUnion (x,t)-rawRetained (x,t))
          ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
      apply lintegral_congr_ae
      filter_upwards [hdiff] with x hx
      rw [← hx]
    have hlinBound := hlinEq.trans_le (hmass_t.trans hmassSource)
    have hdiffNonneg : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        0 ≤ v j (x,t) - u j (x,t) := by
      filter_upwards [ae_restrict_mem Q₀.domain.geometry.1.measurableSet] with x hx
      exact sub_nonneg.mpr (horder j (x,t) ⟨hx,htset.1⟩)
    have hrealEq := ofReal_integral_eq_lintegral_ofReal hdiffInt hdiffNonneg
    have hrealBound :
        (∫ x, v j (x,t) - u j (x,t)
          ∂PParabolic.FunctionSpaces.spatialMeasure D) ≤ M := by
      apply (ENNReal.ofReal_le_ofReal_iff hMnonneg).mp
      rw [hrealEq, hMlin]
      exact hlinBound
    exact ⟨⟨hdiffInt,hrealBound⟩,hlinBound⟩
  have hclosed := closed_slice_mass Q₀.domain.geometry.1
    Q₀.domain.geometry.2.2.1 hbS (fun y => v j y - u j y)
    ((hcompat j S hbS).2.2.1.sub (hcompat j S hbS).1.1)
    (fun x hx t ht => sub_nonneg.mpr (horder j (x,t) ⟨hx, ht.1⟩))
    (hresultS.mono (fun _ ht => ht.1.2))
  intro t ht
  have htS : t ∈ Icc b S := ⟨ht.1, ht.2.trans hTS.le⟩
  simpa only [hMlin, M, rAdded, N, b] using hclosed t htS

end PParabolic.Internal.TierC.ExistsPotentialUnionSubLe
