/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.Obstacle.Balayage.BalayageContinuousOn.Proof
public import PParabolic.GeneralReference.Obstacle.Balayage.BalayageProperties.Proof
public import PParabolic.GeneralReference.Obstacle.ObstaclePotentialCharacterization

/-! Jump-time datum for the capacity time-slice argument. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open Set MeasureTheory Filter
open Classical
open scoped ENNReal Topology ContDiff NNReal CompactlySupported

namespace PParabolic.Internal.TierC.CapacityTimeSlice

/-- (arXiv:2610.26466v1, `lem:capacity-time-slice`):
the continuous representative of an old obstacle balayage supplies one fixed
L² datum at the jump time, with the old zero time collar. -/
theorem jump_datum {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b T a : ℝ)
    (hbT : b < T) (ha : 0 ≤ a)
    (ψ : PParabolic.GeneralReference.ObstacleDatum D b)
    (hψcont : Continuous ψ.function)
    (hψa : ∀ z, ψ.function z ≤ a)
    (_hψT : ∀ z ∈ tsupport ψ.function, z.2 < T)
    (x₀ : PParabolic.Space n) (ρ : ℝ)
    (_hF : PParabolic.HilbertVec.toVec ''
      Metric.closedBall (PParabolic.HilbertVec.ofVec x₀) ρ ⊆ D.carrier) :
    let F : Set (PParabolic.Space n) := PParabolic.HilbertVec.toVec ''
      Metric.closedBall (PParabolic.HilbertVec.ofVec x₀) ρ
    ∃ v : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn v (PParabolic.GeneralReference.continuation D b) ∧
      (∀ z hz, v z = PParabolic.GeneralReference.obstaclePotential hn p hp D b ψ
        ⟨z, hz⟩) ∧
      (∀ x ∈ D.carrier, 0 ≤ v (x, T) ∧ v (x, T) ≤ a) ∧
      (let μ := PParabolic.FunctionSpaces.spatialMeasure D.carrier
       let vT : PParabolic.Space n → ℝ := fun x =>
         if _hx : x ∈ D.carrier then v (x, T) else 0
       MemLp vT 2 μ ∧
       (∀ᵐ x ∂μ, 0 ≤ vT x ∧ vT x ≤ a) ∧
       let f : PParabolic.Space n → ℝ := fun x =>
         if _hx : x ∈ D.carrier then
           let vT := v (x, T)
           vT + (a - vT) * F.indicator (fun _ => (1 : ℝ)) x
         else 0
       ∃ hmem : MemLp f 2 μ,
         ∃ g : PParabolic.FunctionSpaces.ValueLp D.carrier,
           g = hmem.toLp f ∧
           (g : PParabolic.Space n → ℝ) =ᵐ[μ] f ∧
           (∀ᵐ x ∂μ, 0 ≤ g x ∧ g x ≤ a) ∧
           (∀ᵐ x ∂μ, x ∉ F → g x = v (x, T)) ∧
           ∃ ε : ℝ, 0 < ε ∧
             ∀ x ∈ D.carrier, ∀ t ∈ Ioo b (b + ε), v (x, t) = 0) := by
  classical
  let F : Set (PParabolic.Space n) := PParabolic.HilbertVec.toVec ''
    Metric.closedBall (PParabolic.HilbertVec.ofVec x₀) ρ
  let μ := PParabolic.FunctionSpaces.spatialMeasure D.carrier
  obtain ⟨u₀, hu₀, _hsuper, _hweak, hu₀nonneg, hu₀bound, _hzeroRef,
      ⟨ε, hε, hstrip⟩, _hoff⟩ :=
    PParabolic.Internal.TierC.balayage_properties hn p hp D b ψ
  obtain ⟨u, hu, hcont⟩ :=
    PParabolic.Internal.TierC.balayage_continuousOn hn p hp D b ψ hψcont
  have hselected : (fun z : PParabolic.GeneralReference.continuation D b => u z.val) =
      PParabolic.GeneralReference.obstaclePotential hn p hp D b ψ :=
    (PParabolic.GeneralReference.obstaclePotential_characterization hn p hp D b ψ
      (fun z => u z.val)).mp hu
  have huEq (z : PParabolic.GeneralReference.continuation D b) :
      u z.val = u₀ z.val := by
    apply EReal.coe_injective
    exact (hu z).trans (hu₀ z).symm
  have hslice : ContinuousOn (fun x : PParabolic.Space n => u (x, T)) D.carrier := by
    apply hcont.comp (continuousOn_id.prodMk continuousOn_const)
    intro x hx
    exact ⟨hx, hbT⟩
  have hFcompact : IsCompact F := by
    dsimp [F]
    exact (isCompact_closedBall (PParabolic.HilbertVec.ofVec x₀) ρ).image
      (PParabolic.HilbertVec.continuousLinearEquivVec n).continuous
  have hFmeas : MeasurableSet F := hFcompact.measurableSet
  let f : PParabolic.Space n → ℝ := fun x =>
    if hx : x ∈ D.carrier then
      let vT := u (x, T)
      vT + (a - vT) * F.indicator (fun _ => (1 : ℝ)) x
    else 0
  let χ : PParabolic.Space n → ℝ := F.indicator (fun _ => (1 : ℝ))
  have hχ : AEStronglyMeasurable χ μ := by
    exact (aestronglyMeasurable_const.indicator hFmeas)
  have huv : AEStronglyMeasurable (fun x : PParabolic.Space n => u (x, T)) μ :=
    hslice.aestronglyMeasurable D.geometry.1.measurableSet
  have hcoeff : AEStronglyMeasurable
      (fun x : PParabolic.Space n => a - u (x, T)) μ :=
    (continuous_const.sub continuous_id).comp_aestronglyMeasurable huv
  have hfmeas : AEStronglyMeasurable f μ := by
    have hbase : AEStronglyMeasurable
        (fun x : PParabolic.Space n => u (x, T) + (a - u (x, T)) * χ x) μ :=
      huv.add (hcoeff.mul hχ)
    apply hbase.congr
    filter_upwards [ae_restrict_mem D.geometry.1.measurableSet] with x hx
    simp [f, χ, hx]
  let _ : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr D.geometry.2.2.1.measure_lt_top.ne
  have hTbound (x : PParabolic.Space n) (hx : x ∈ D.carrier) :
      0 ≤ u (x, T) ∧ u (x, T) ≤ a := by
    have hz : (x, T) ∈ PParabolic.GeneralReference.continuation D b := ⟨hx, hbT⟩
    have heq := huEq ⟨(x, T), hz⟩
    constructor
    · rw [heq]
      exact hu₀nonneg (x, T) hz
    · rw [heq]
      exact hu₀bound a hψa (x, T) hz
  have hfae : ∀ᵐ x ∂μ, ‖f x‖ ≤ a := by
    filter_upwards [ae_restrict_mem D.geometry.1.measurableSet] with x hx
    have hv := hTbound x hx
    by_cases hxF : x ∈ F
    · simp [f, hx, hxF, abs_of_nonneg ha]
    · simp [f, hx, hxF, abs_of_nonneg hv.1, hv.2]
  have hmem : MemLp f 2 μ := MemLp.of_bound hfmeas a hfae
  have hformula : (hmem.toLp f : PParabolic.Space n → ℝ) =ᵐ[μ] f := hmem.coeFn_toLp
  have hbounds : ∀ᵐ x ∂μ, 0 ≤ hmem.toLp f x ∧ hmem.toLp f x ≤ a := by
    filter_upwards [hformula, ae_restrict_mem D.geometry.1.measurableSet] with x hxg hxD
    rw [hxg]
    have hv := hTbound x hxD
    by_cases hxF : x ∈ F
    · simp [f, hxD, hxF]
      exact ha
    · simpa [f, hxD, hxF] using hv
  have hoff : ∀ᵐ x ∂μ, x ∉ F → hmem.toLp f x = u (x, T) := by
    filter_upwards [hformula, ae_restrict_mem D.geometry.1.measurableSet] with x hxg hxD hxF
    rw [hxg]
    simp [f, hxD, hxF]
  let vT : PParabolic.Space n → ℝ := fun x => if hx : x ∈ D.carrier then u (x, T) else 0
  have hvTmeas : AEStronglyMeasurable vT μ := by
    apply huv.congr
    filter_upwards [ae_restrict_mem D.geometry.1.measurableSet] with x hx
    simp [vT, hx]
  have hvTbound : ∀ᵐ x ∂μ, ‖vT x‖ ≤ a := by
    filter_upwards [ae_restrict_mem D.geometry.1.measurableSet] with x hx
    have hv := hTbound x hx
    simp [vT, hx, abs_of_nonneg hv.1, hv.2]
  have hVmem : MemLp vT 2 μ := MemLp.of_bound hvTmeas a hvTbound
  have hVbounds : ∀ᵐ x ∂μ, 0 ≤ vT x ∧ vT x ≤ a := by
    filter_upwards [ae_restrict_mem D.geometry.1.measurableSet] with x hx
    simpa [vT, hx] using hTbound x hx
  refine ⟨u, hcont, ?_, ?_⟩
  · intro z hz
    exact congrFun hselected ⟨z, hz⟩
  · refine ⟨?_, ?_⟩
    · intro x hx
      exact hTbound x hx
    · refine ⟨hVmem, hVbounds, ?_⟩
      refine ⟨hmem, hmem.toLp f, rfl, hformula, hbounds, hoff, ε, hε, ?_⟩
      intro x hx t ht
      have hz : (x, t) ∈ PParabolic.GeneralReference.continuation D b :=
        ⟨hx, ht.1⟩
      have heq := huEq ⟨(x, t), hz⟩
      have hzstrip : (x, t) ∈ PParabolic.spaceTimeCylinder D.carrier b (b + ε) := by
        simp [PParabolic.spaceTimeCylinder, hx, ht]
      rw [heq]
      exact hstrip (x, t) hzstrip

end PParabolic.Internal.TierC.CapacityTimeSlice
