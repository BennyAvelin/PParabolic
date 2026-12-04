/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.Equation.Evolution.Equation
public import PParabolic.Equation.Weak.Basic.Definitions
public import PParabolic.GeneralReference.ReferenceDomain

import PParabolic.Obstacle.Penalty.ClippedPaths
import PParabolic.Obstacle.Penalty.RawEquation
import PParabolic.Obstacle.Penalty.ParameterOrder
import PParabolic.Regularity.Continuity.RepresentativeOverlap
import PParabolic.Regularity.Hot.Delayed
import PParabolic.Equation.Weak.Basic.Integrability
import PParabolic.Dirichlet.Comparison.ContinuousDirichlet.PoissonConstruction
import PParabolic.Regularity.Degenerate.InteriorContinuity
import PParabolic.Regularity.Degenerate.ForcedSpatialTransport
import PParabolic.Regularity.LocalEnergy.Weak.AveragedResidual.SourceResidual
import PParabolic.Regularity.Degenerate.ForcedFlux.SignedJoint
import Mathlib.Topology.Compactness.Lindelof

/-! Continuous representatives for finite-horizon forced penalty families. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace PParabolic.Regularity
/-- A local continuous representative of a function on an open subset. -/
private structure LocalContinuousRepresentative {n : ℕ} (Ω : Set (PParabolic.Space n × ℝ))
    (u : PParabolic.Space n × ℝ → ℝ) where
  carrier : Set (PParabolic.Space n × ℝ)
  isOpen : IsOpen carrier
  subset : carrier ⊆ Ω
  value : PParabolic.Space n × ℝ → ℝ
  continuous : ContinuousOn value carrier
  ae_eq : value =ᵐ[volume.restrict carrier] u

/-- Glue compatible local continuous representatives into one representative. -/
private theorem glue_local_representatives {n : ℕ}
    (Ω : Set (PParabolic.Space n × ℝ))
    (u : PParabolic.Space n × ℝ → ℝ)
    (hlocal : ∀ x ∈ Ω, ∃ R : LocalContinuousRepresentative Ω u, x ∈ R.carrier) :
    ∃ V : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn V Ω ∧ V =ᵐ[volume.restrict Ω] u := by
  classical
  by_cases hΩne : Ω.Nonempty
  · let _ : Nonempty Ω := hΩne.to_subtype
    let chart (x : Ω) : LocalContinuousRepresentative Ω u := Classical.choose (hlocal x.1 x.2)
    have hchart (x : Ω) : x.1 ∈ (chart x).carrier :=
      Classical.choose_spec (hlocal x.1 x.2)
    let V : PParabolic.Space n × ℝ → ℝ := fun y =>
      if hy : y ∈ Ω then (chart ⟨y, hy⟩).value y else 0
    have hVlocal (x : Ω) : EqOn V (chart x).value (chart x).carrier := by
      intro y hy
      have hyΩ : y ∈ Ω := (chart x).subset hy
      let y' : Ω := ⟨y, hyΩ⟩
      have hEq := PParabolic.Regularity.Internal.eqOn_overlap_and_bounds_of_continuous_representatives.1
        (chart x).carrier (chart y').carrier u (chart x).value (chart y').value
        (chart x).isOpen (chart y').isOpen (chart x).continuous (chart y').continuous
        (chart x).ae_eq (chart y').ae_eq
      have hy' : y ∈ (chart x).carrier ∩ (chart y').carrier := ⟨hy, hchart y'⟩
      have hpoint := hEq hy'
      simpa [V, y', hyΩ] using hpoint.symm
    have hVcont : ContinuousOn V Ω := by
      apply continuousOn_of_locally_continuousOn
      intro y hy
      let x : Ω := ⟨y, hy⟩
      refine ⟨(chart x).carrier, (chart x).isOpen, hchart x, ?_⟩
      have heq : EqOn V (chart x).value (Ω ∩ (chart x).carrier) := by
        intro z hz
        exact hVlocal x hz.2
      exact (chart x).continuous.congr_mono heq inter_subset_right
    let U : Ω → Set Ω := fun x => Subtype.val ⁻¹' (chart x).carrier
    have hUnhds (x : Ω) : U x ∈ 𝓝 x :=
      ((chart x).isOpen.preimage continuous_subtype_val).mem_nhds (hchart x)
    obtain ⟨S, hScount, hScov⟩ := countable_cover_nhds hUnhds
    have hSnon : S.Nonempty := by
      obtain ⟨x, hx⟩ := hΩne
      have hxU : (⟨x, hx⟩ : Ω) ∈ ⋃ y ∈ S, U y := by
        rw [hScov]
        exact mem_univ _
      rcases mem_iUnion.1 hxU with ⟨y, hy⟩
      exact ⟨y, mem_iUnion.1 hy |>.1⟩
    obtain ⟨f, hf⟩ := (Set.countable_iff_exists_surjective hSnon).1 hScount
    let O : ℕ → Set (PParabolic.Space n × ℝ) := fun i => (chart (f i)).carrier
    have hUnion : (⋃ i, O i) = Ω := by
      apply Set.Subset.antisymm
      · exact iUnion_subset fun i => (chart (f i)).subset
      · intro y hy
        let x : Ω := ⟨y, hy⟩
        have hxCover : x ∈ ⋃ z ∈ S, U z := by simp [hScov]
        rcases mem_iUnion.1 hxCover with ⟨z, hz⟩
        rcases mem_iUnion.1 hz with ⟨hzS, hyz⟩
        obtain ⟨i, hi⟩ := hf ⟨z, hzS⟩
        refine mem_iUnion.2 ⟨i, ?_⟩
        change y ∈ (chart (f i)).carrier
        have hyz' : y ∈ (chart z).carrier := hyz
        simpa [hi] using hyz'
    have hVae (i : ℕ) : V =ᵐ[volume.restrict (O i)] u := by
      have hpoint : V =ᵐ[volume.restrict (O i)] (chart (f i)).value := by
        filter_upwards [ae_restrict_mem ((chart (f i)).isOpen.measurableSet)] with y hy
        exact hVlocal (f i) hy
      exact hpoint.trans (chart (f i)).ae_eq
    have hVaeΩ : V =ᵐ[volume.restrict (⋃ i, O i)] u :=
      (MeasureTheory.ae_eq_restrict_iUnion_iff O V u).2 hVae
    exact ⟨V, hVcont, by simpa only [hUnion] using hVaeΩ⟩
  · refine ⟨fun _ => 0, ?_, ?_⟩
    · intro x hx
      exact False.elim (hΩne ⟨x, hx⟩)
    · have hEmpty : Ω = ∅ := Set.not_nonempty_iff_eq_empty.mp hΩne
      simp [hEmpty, Filter.EventuallyEq, ae_zero]

/-- Obtain a continuous representative on a centered ball cylinder. -/
private theorem centered_ball_representative {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    {R b T F M : ℝ} (hR : 0 < R) (hT : b < T)
    (hF : 0 ≤ F) (hM : 0 ≤ M)
    (U f : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (henergy : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p
      (PParabolic.euclideanBall R) b T U G)
    (hraw : PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p
      (PParabolic.euclideanBall R) b T U f G)
    (hf : MemLp f ⊤ (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
      (PParabolic.euclideanBall R) b T))
    (hfbound : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
      (PParabolic.euclideanBall R) b T, |f z| ≤ F)
    (hUbound : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
      (PParabolic.euclideanBall R) b T, |U z| ≤ M) :
    ∃ V : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn V (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) ∧
      V =ᵐ[volume.restrict
        (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)] U := by
  classical
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall R
  let C : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder D b T
  have hDopen : IsOpen D := PParabolic.Analysis.isOpen_euclideanBall (n := n) R
  have hDbounded : Bornology.IsBounded D :=
    PParabolic.Analysis.isBounded_euclideanBall (n := n) R
  let : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hDbounded.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Set.Ioo b T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T =
      volume.restrict C := by
    change (volume.restrict D).prod (volume.restrict (Set.Ioo b T)) =
      volume.restrict (D ×ˢ Set.Ioo b T)
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hfmeas : AEStronglyMeasurable f (volume.restrict C) := by
    rw [← hmeasure]
    exact hf.aestronglyMeasurable
  have hfbound' : ∀ᵐ z ∂volume.restrict C, |f z| ≤ F := by
    simpa only [D, C, hmeasure] using hfbound
  have hUbound' : ∀ᵐ z ∂volume.restrict C, |U z| ≤ M := by
    simpa only [D, C, hmeasure] using hUbound
  have htests := PParabolic.Equation.Internal.LocalEnergy.Weak.integrable_weakIntegrand_and_source_mul_test hR hT
    (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.toLocalEnergy henergy) hf
  have heq : ∀ φ : PParabolic.Analysis.smoothTestSubmodule C,
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U G φ.val)
        (volume.restrict C) ∧
      Integrable (fun z => f z * φ.val z) (volume.restrict C) ∧
      (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U G φ.val z
          ∂volume.restrict C) = ∫ z, f z * φ.val z ∂volume.restrict C := by
    intro φ
    obtain ⟨hweak, hsource⟩ := htests φ
    refine ⟨?_, ?_, ?_⟩
    · simpa only [D, C, hmeasure] using hweak
    · simpa only [D, C, hmeasure] using hsource
    · simpa only [D, C, hmeasure] using hraw φ
  obtain ⟨v, hvcont, hvU⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.exists_degenerate_interior_continuous_representative
      hn p hp2 R b T F M hR hT hF hM U f G
      (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.toLocalEnergy henergy)
      hfmeas hfbound' heq hUbound'
  let V : PParabolic.Space n × ℝ → ℝ := fun z =>
    if hz : z ∈ C then v ⟨z, hz⟩ else 0
  have hCopen : IsOpen C := by
    simpa only [C, PParabolic.spaceTimeCylinder] using hDopen.prod isOpen_Ioo
  have hVcont : ContinuousOn V C := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hdom : C.domRestrict V = v := by
      funext z
      rcases z with ⟨z, hz⟩
      change (if hz' : z ∈ C then v ⟨z, hz'⟩ else 0) = v ⟨z, hz⟩
      rw [dif_pos hz]
    rw [hdom]
    exact hvcont
  have hVU : V =ᵐ[volume.restrict C] U := by
    filter_upwards [hvU, ae_restrict_mem hCopen.measurableSet] with z hval hz
    simp only [V, dif_pos hz]
    exact hval hz
  exact ⟨V, hVcont, hVU⟩

/-- Transfer interior continuity from a centered cylinder to a translated ball. -/
private theorem translated_ball_representative {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    {D : Set (PParabolic.Space n)} (b a : ℝ) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψcont : Continuous ψ)
    (hψbounds : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a)
    (j : ℕ) (x0 : PParabolic.Space n) (r T : ℝ)
    (hr : 0 < r) (hT : b < T)
    (hball : PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r ⊆ D)
    (u : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (henergy : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T u G)
    (hraw : PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p
      D b T u (fun y => ((j + 1 : ℕ) : ℝ) * max (ψ y - u y) 0) G)
    (huBounds : ∀ y, 0 ≤ u y ∧ u y ≤ a) :
    ∃ V : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn V
        (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r ×ˢ Set.Ioo b T) ∧
      V =ᵐ[volume.restrict
        (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r ×ˢ Set.Ioo b T)] u := by
  classical
  let B : Set (PParabolic.Space n) :=
    PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r
  let O : Set (PParabolic.Space n × ℝ) := B ×ˢ Set.Ioo b T
  let C : Set (PParabolic.Space n × ℝ) :=
    PParabolic.spaceTimeCylinder (PParabolic.euclideanBall r) b T
  let τ : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ :=
    fun y => (y.1 - x0, y.2)
  let τinv : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ :=
    fun y => (x0 + y.1, y.2)
  let U0 : PParabolic.Space n × ℝ → ℝ := fun y => u (τinv y)
  let G0 : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y => G (τinv y)
  let ψ0 : PParabolic.Space n × ℝ → ℝ := fun y => ψ (τinv y)
  let f0 : PParabolic.Space n × ℝ → ℝ :=
    fun y => ((j + 1 : ℕ) : ℝ) * max (ψ0 y - U0 y) 0
  let F : ℝ := ((j + 1 : ℕ) : ℝ) * a
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hτpre : (fun x : PParabolic.Space n => x0 + x) ⁻¹' B =
      PParabolic.euclideanBall r := by
    ext x
    change PParabolic.spatialLength (x0 + x - x0) < r ↔
      PParabolic.spatialLength x < r
    rw [show x0 + x - x0 = x by abel]
  have hpreC : τinv ⁻¹' O = C := by
    change (fun y : PParabolic.Space n × ℝ => (x0 + y.1, y.2)) ⁻¹'
        (B ×ˢ Set.Ioo b T) = C
    rw [PParabolic.Regularity.Internal.LocalEnergy.Weak.spatial_translate_preimage_cylinder]
    simp only [C, PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq,
      PParabolic.spaceTimeCylinder]
  have hBbounded : Bornology.IsBounded B := by
    simpa only [B, PParabolic.Regularity.LocalEnergy.Hot.spatialBall,
      PParabolic.FunctionSpaces.Internal.poincareBall, PParabolic.Analysis.spatialLength_eq_norm] using
      PParabolic.FunctionSpaces.Internal.isBounded_poincareBall x0 r
  let : IsFiniteMeasure (volume.restrict B) :=
    isFiniteMeasure_restrict.mpr hBbounded.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Set.Ioo b T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hmeasureB : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B b T =
      volume.restrict O := by
    change (volume.restrict B).prod (volume.restrict (Set.Ioo b T)) =
      volume.restrict (B ×ˢ Set.Ioo b T)
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have henergyBall := PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict
    henergy hball (Set.Subset.rfl : Set.Ioo b T ⊆ Set.Ioo b T)
  have henergy0 : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p
      (PParabolic.euclideanBall r) b T U0 G0 := by
    have htrans := PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.spatial_translate
      henergyBall x0
    simpa only [B, hτpre, PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq,
      U0, G0, τinv] using htrans
  have hrawBall := hraw.restrict hball le_rfl le_rfl
  have hrawSet : ∀ Φ : PParabolic.Analysis.smoothTestSubmodule O,
      (∫ z in O, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G Φ.val z) =
        ∫ z in O, ((j + 1 : ℕ) : ℝ) * max (ψ z - u z) 0 * Φ.val z := by
    intro Φ
    let ΦB : PParabolic.Analysis.smoothTestSubmodule
        (PParabolic.spaceTimeCylinder B b T) := by
      refine ⟨Φ.val, Φ.property.1, Φ.property.2.1, ?_⟩
      simpa only [O, PParabolic.spaceTimeCylinder] using Φ.property.2.2
    have heq := hrawBall ΦB
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
      Measure.prod_restrict, ← Measure.volume_eq_prod] at heq
    simpa only [O] using heq
  have hD0bounded : Bornology.IsBounded (PParabolic.euclideanBall r) :=
    PParabolic.Analysis.isBounded_euclideanBall (n := n) r
  let : IsFiniteMeasure (volume.restrict (PParabolic.euclideanBall r)) :=
    isFiniteMeasure_restrict.mpr hD0bounded.measure_lt_top.ne
  have hmeasure0 : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
      (PParabolic.euclideanBall r) b T = volume.restrict C := by
    change (volume.restrict (PParabolic.euclideanBall r)).prod
        (volume.restrict (Set.Ioo b T)) = volume.restrict C
    change (volume.restrict (PParabolic.euclideanBall r)).prod
        (volume.restrict (Set.Ioo b T)) =
      volume.restrict (PParabolic.euclideanBall r ×ˢ Set.Ioo b T)
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hraw0 : PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p
      (PParabolic.euclideanBall r) b T U0 f0 G0 := by
    have htrans := PParabolic.Regularity.Internal.LocalEnergy.Weak.forced_equation_spatial_translate
      hrawSet x0
    have hpreC' : (fun z : PParabolic.Space n × ℝ => (x0 + z.1, z.2)) ⁻¹' O = C := by
      simpa only [τinv] using hpreC
    rw [hpreC'] at htrans
    have htransC : ∀ Φ : PParabolic.Analysis.smoothTestSubmodule C,
        (∫ z in C, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U0 G0 Φ.val z) =
          ∫ z in C, f0 z * Φ.val z := by
      simpa only [U0, G0, f0, ψ0, τinv, PParabolic.spaceTimeCylinder] using htrans
    intro Φ
    rw [hmeasure0]
    simpa only [C, PParabolic.spaceTimeCylinder] using htransC Φ
  have hU0meas : AEStronglyMeasurable U0
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
        (PParabolic.euclideanBall r) b T) := henergy0.value_memLp.aestronglyMeasurable
  have hτinvcont : Continuous τinv := (continuous_const.add continuous_fst).prodMk continuous_snd
  have hψ0cont : Continuous ψ0 := by
    change Continuous (ψ ∘ τinv)
    exact hψcont.comp hτinvcont
  have hψ0meas : AEStronglyMeasurable ψ0
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
        (PParabolic.euclideanBall r) b T) := hψ0cont.aestronglyMeasurable
  have hf0meas : AEStronglyMeasurable f0
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
        (PParabolic.euclideanBall r) b T) := by
    have hdiffmeas := hψ0meas.aemeasurable.sub hU0meas.aemeasurable
    have hzero : AEMeasurable (fun _ : PParabolic.Space n × ℝ => (0 : ℝ))
        (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
          (PParabolic.euclideanBall r) b T) := aemeasurable_const
    have hmaxmeas := hdiffmeas.max hzero
    have hm : AEStronglyMeasurable
        (fun y => ((j + 1 : ℕ) : ℝ) * max (ψ0 y - U0 y) 0)
        (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
          (PParabolic.euclideanBall r) b T) :=
      hmaxmeas.aestronglyMeasurable.const_smul ((j + 1 : ℕ) : ℝ)
    simpa only [f0] using hm
  have hf0bound : ∀ y, |f0 y| ≤ F := by
    intro y
    have hψ := hψbounds (τinv y)
    have hu := huBounds (τinv y)
    have hmax0 : 0 ≤ max (ψ0 y - U0 y) 0 := le_max_right _ _
    have hmaxa : max (ψ0 y - U0 y) 0 ≤ a := by
      apply max_le
      · dsimp [ψ0, U0]
        linarith [hψ.2, hu.1]
      · exact ha
    dsimp [f0, F]
    rw [abs_of_nonneg (mul_nonneg (by positivity) hmax0)]
    exact mul_le_mul_of_nonneg_left hmaxa (by positivity)
  have hf0 : MemLp f0 ⊤
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
        (PParabolic.euclideanBall r) b T) :=
    memLp_top_of_bound hf0meas F (Filter.Eventually.of_forall hf0bound)
  have hu0bound : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
      (PParabolic.euclideanBall r) b T, |U0 y| ≤ a := by
    filter_upwards with y
    have hu := huBounds (τinv y)
    rw [abs_of_nonneg hu.1]
    simpa only [U0] using hu.2
  obtain ⟨V0, hV0cont, hV0ae⟩ := centered_ball_representative
    hn p hp2 hr hT hF ha U0 f0 G0 henergy0 hraw0 hf0
      (Filter.Eventually.mono (Filter.Eventually.of_forall hf0bound)
        (fun y hy => hy)) hu0bound
  have hOopen : IsOpen O := by
    have hBopen : IsOpen B := PParabolic.Regularity.Internal.LocalEnergy.Hot.isOpen_spatialBall x0 r
    simpa only [O] using hBopen.prod isOpen_Ioo
  have hτcont : Continuous τ :=
    (continuous_fst.sub continuous_const).prodMk continuous_snd
  let V : PParabolic.Space n × ℝ → ℝ := fun y => V0 (τ y)
  have hτO : ∀ y ∈ O, τ y ∈ C := by
    intro y hy
    have hy' : τ y ∈ τinv ⁻¹' O := by
      change τinv (τ y) ∈ O
      have hcomp : τinv (τ y) = y := by
        ext <;> simp [τ, τinv, sub_eq_add_neg]
      rw [hcomp]
      exact hy
    simpa only [hpreC] using hy'
  have hVcont : ContinuousOn V O := by
    change ContinuousOn (V0 ∘ τ) O
    exact hV0cont.comp hτcont.continuousOn hτO
  let P : PParabolic.Space n × ℝ → Prop := fun y => V0 (τ y) = u y
  have hcenterAE : ∀ᵐ y ∂volume.restrict C, P (τinv y) := by
    filter_upwards [hV0ae] with y hy
    have hcomp : τ (τinv y) = y := by
      ext <;> simp [τ, τinv, sub_eq_add_neg, add_assoc]
    simpa only [P, hcomp, U0] using hy
  have hphysicalAE : ∀ᵐ y ∂volume.restrict O, P y := by
    apply (PParabolic.Regularity.Internal.LocalEnergy.Weak.ae_spatial_translate_iff
      x0 O P).1
    simpa only [hpreC, τinv] using hcenterAE
  have hVae : V =ᵐ[volume.restrict O] u := by
    filter_upwards [hphysicalAE] with y hy
    exact hy
  exact ⟨V, hVcont, hVae⟩

/-- The zero-initial clipped penalty paths increase with their index. -/
private theorem fixed_paths_order {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpW : PParabolic.IsWienerExponent n p)
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    (b a : ℝ) (ha : 0 ≤ a) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψm : Measurable ψ) (hψbounds : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a)
    (hψcompact : HasCompactSupport ψ)
    (hψsupport : tsupport ψ ⊆ D.carrier ×ˢ Set.Ioi b)
    (hpE : PParabolic.IsEnergyExponent n p)
    (paths : ∀ _j T, b < T → PParabolic.FunctionSpaces.Evolution.HPath D.carrier b T)
    (hpathUnique : ∀ j T (hT : b < T) v,
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
        D.geometry.1 D.geometry.2.2.1 hpE hT 0
        (fun x t s => ((j + 1 : ℕ) : ℝ) * max (ψ (x, (t : ℝ)) - s) 0) v →
      v = paths j T hT) :
    ∀ T (hT : b < T) j (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T),
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
        paths j T hT t x ≤ paths (j + 1) T hT t x := by
  classical
  obtain ⟨hpEclip, hclip⟩ := PParabolic.Obstacle.Penalty.clipped_penalty_paths_bounds
    hn p hpW D b a ha ψ hψm hψbounds hψcompact hψsupport
  have hclipEq : hpEclip = hpE := Subsingleton.elim _ _
  rw [hclipEq] at hclip
  obtain ⟨hpEpaths, hpaths⟩ := PParabolic.Obstacle.Penalty.exists_clipped_penalty_paths
    hn p hpW D b a ha ψ hψm hψbounds hψcompact hψsupport
  have hpathsEq : hpEpaths = hpE := Subsingleton.elim _ _
  rw [hpathsEq] at hpaths
  obtain ⟨hpEorder, horder⟩ := PParabolic.Obstacle.Penalty.penalty_paths_mono_parameter
    hn p hpW D b a ha ψ hψm hψbounds hψcompact hψsupport
  have horderEq : hpEorder = hpE := Subsingleton.elim _ _
  rw [horderEq] at horder
  intro T hT j t
  obtain ⟨q, hqdata, _hqunique, hqorder⟩ := horder T hT
  have hfixed (k : ℕ) : q k = paths k T hT := by
    obtain ⟨Q, hQdata, hQunique⟩ := hpaths k T hT
    have hqpred := hqdata k
    have hqQ : q k = Q := hQunique (q k) hqpred
    obtain ⟨QB, hQBdata, _hQBunique⟩ := hclip k T hT
    rcases hQBdata with
      ⟨hQBsolution, ⟨z, d, U, J, hw, hrep, hidentity, hQBbounds, _hjoint⟩⟩
    have hQBpred : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution
          hn p D.geometry.1 D.geometry.2.2.1 hpE hT 0
          (fun x t s => ((k + 1 : ℕ) : ℝ) *
            max (ψ (x, (t : ℝ)) - max s 0) 0) QB ∧
        ∃ (z : PParabolic.FunctionSpaces.Evolution.Time b T →
              PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1)
          (d : PParabolic.FunctionSpaces.Evolution.Time b T →
              PParabolic.FunctionSpaces.Evolution.DirichletDual hn p
                D.geometry.1 D.geometry.2.2.1)
          (U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
          (G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T →
            PParabolic.HilbertVec n),
          PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p
            D.geometry.1 D.geometry.2.2.1 hpE
            (fun x t s => ((k + 1 : ℕ) : ℝ) *
              max (ψ (x, (t : ℝ)) - max s 0) 0) QB z d ∧
          PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p
            D.geometry.1 D.geometry.2.2.1 QB z U G ∧
          PParabolic.FunctionSpaces.Evolution.HasEnergyIdentity p
            (fun x t s => ((k + 1 : ℕ) : ℝ) *
              max (ψ (x, (t : ℝ)) - max s 0) 0) QB U G := by
      exact ⟨hQBsolution, ⟨z, d, U, J, hw, hrep, hidentity⟩⟩
    have hQBQ : QB = Q := hQunique QB hQBpred
    let N : ℝ := ((k + 1 : ℕ) : ℝ)
    let g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ :=
      PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (k + 1) ψ
    have hQorder : ∀ᵐ s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
          0 ≤ (QB.interior s : PParabolic.Space n → ℝ) x := by
      filter_upwards with s
      have hs := hQBbounds (PParabolic.FunctionSpaces.Evolution.Time.toClosed s)
      filter_upwards [hs] with x hx
      simpa only [PParabolic.FunctionSpaces.Evolution.HPath.interior,
        PParabolic.FunctionSpaces.Evolution.Time.toClosed] using hx.1
    have hwActual : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p
        D.geometry.1 D.geometry.2.2.1 hpE
        (fun x s v => N * max (ψ (x, (s : ℝ)) - v) 0) QB z d := by
      rcases hw with ⟨hz, hd, hvalue, hderiv, heq⟩
      refine ⟨hz, hd, hvalue, hderiv, ?_⟩
      filter_upwards [heq, hQorder] with s hs hspos
      intro v
      change d s v +
        (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z s).gradientLp x))
          (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier) = _
      calc
        _ = ∫ x, g x s (QB.interior s x) *
            (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hpE v) x
            ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier := hs v
        _ = ∫ x, N * max (ψ (x, (s : ℝ)) - (QB.interior s x : ℝ)) 0 *
            (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hpE v) x
            ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier := by
          apply integral_congr_ae
          filter_upwards [hspos] with x hx
          simp [g, N, PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty,
            max_eq_left hx]
    have hQBactual : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
        D.geometry.1 D.geometry.2.2.1 hpE hT 0
        (fun x s v => N * max (ψ (x, (s : ℝ)) - v) 0) QB :=
      ⟨hQBsolution.1, z, d, hwActual⟩
    have hQBpath := hpathUnique k T hT QB hQBactual
    exact hqQ.trans (hQBQ.symm.trans hQBpath)
  have hqord := hqorder j t
  rw [hfixed j, hfixed (j + 1)] at hqord
  exact hqord

/-- Lift almost-everywhere time-slice order to the space-time cylinder. -/
private theorem order_ae_of_path_sections {n : ℕ}
    (p : PParabolic.Exponent) (D : PParabolic.GeneralReference.ReferenceDomain n)
    (b T : ℝ)
    (u v : PParabolic.Space n × ℝ → ℝ)
    (P Q : PParabolic.FunctionSpaces.Evolution.HPath D.carrier b T)
    (hP : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => u (x, t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D.carrier]
        P.interior t)
    (hQ : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => v (x, t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D.carrier]
        Q.interior t)
    (horder : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier, P t x ≤ Q t x)
    (GU GV : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hEu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D.carrier b T u GU)
    (hEv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D.carrier b T v GV) :
    u ≤ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b T] v := by
  classical
  let μ := PParabolic.FunctionSpaces.spatialMeasure D.carrier
  let ν := PParabolic.FunctionSpaces.Evolution.timeMeasure b T
  let μst := PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b T
  let huMeas := hEu.value_memLp.1
  let hvMeas := hEv.value_memLp.1
  have hUraw : ∀ᵐ z ∂μst, u (z.1, z.2.val) = huMeas.mk u (z.1, z.2.val) := by
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff
      (D := D.carrier) (b := b) (T := T)).2 huMeas.ae_eq_mk
  have hVraw : ∀ᵐ z ∂μst, v (z.1, z.2.val) = hvMeas.mk v (z.1, z.2.val) := by
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff
      (D := D.carrier) (b := b) (T := T)).2 hvMeas.ae_eq_mk
  have hUsections : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ,
      u (x, t.val) = huMeas.mk u (x, t.val) := by
    exact Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hUraw)
  have hVsections : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ,
      v (x, t.val) = hvMeas.mk v (x, t.val) := by
    exact Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hVraw)
  have hrawOrder : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, u (x, t.val) ≤ v (x, t.val) := by
    filter_upwards [hP, hQ] with t hPt hQt
    filter_upwards [hPt, hQt, horder (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)]
      with x hxP hxQ hxorder
    exact le_trans (by rw [hxP]) (by rw [hxQ]; exact hxorder)
  have hmkOrder : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ,
      huMeas.mk u (x, t.val) ≤ hvMeas.mk v (x, t.val) := by
    filter_upwards [hrawOrder, hUsections, hVsections] with t hraw hU hV
    filter_upwards [hraw, hU, hV] with x hrawx hUx hVx
    rw [← hUx, ← hVx]
    exact hrawx
  have hmf : Measurable (fun z : PParabolic.Space n ×
      PParabolic.FunctionSpaces.Evolution.Time b T => huMeas.mk u (z.1, z.2.val)) :=
    huMeas.stronglyMeasurable_mk.measurable.comp
      (measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd))
  have hmg : Measurable (fun z : PParabolic.Space n ×
      PParabolic.FunctionSpaces.Evolution.Time b T => hvMeas.mk v (z.1, z.2.val)) :=
    hvMeas.stronglyMeasurable_mk.measurable.comp
      (measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd))
  have hset : MeasurableSet {z : PParabolic.Space n ×
      PParabolic.FunctionSpaces.Evolution.Time b T |
        huMeas.mk u (z.1, z.2.val) ≤ hvMeas.mk v (z.1, z.2.val)} :=
    measurableSet_le hmf hmg
  have hmkOrderProd : ∀ᵐ z ∂μst,
      huMeas.mk u (z.1, z.2.val) ≤ hvMeas.mk v (z.1, z.2.val) :=
    (Measure.ae_prod_iff_ae_ae hset).2 ((Measure.ae_ae_comm hset).2 hmkOrder)
  have hrawOrderProd : ∀ᵐ z ∂μst, u (z.1, z.2.val) ≤ v (z.1, z.2.val) := by
    filter_upwards [hmkOrderProd, hUraw, hVraw] with z hz hu hv
    calc
      u (z.1, z.2.val) = huMeas.mk u (z.1, z.2.val) := hu
      _ ≤ hvMeas.mk v (z.1, z.2.val) := hz
      _ = v (z.1, z.2.val) := hv.symm
  exact (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff
    (D := D.carrier) (b := b) (T := T)).1 hrawOrderProd

/-- (manuscript, `subsec:penalization`) (manuscript, `full:degenerate-continuity`): a fixed penalty
family has continuous, bounded, monotone representatives on the open future cylinder. -/

theorem exists_continuous_representative_of_penalty_forced_raw {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpW : PParabolic.IsWienerExponent n p)
    (hp2 : 2 < p.val) (D : PParabolic.GeneralReference.ReferenceDomain n)
    (b a : ℝ) (ha : 0 ≤ a) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψm : Measurable ψ) (hψcont : Continuous ψ)
    (hψbounds : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) (hψcompact : HasCompactSupport ψ)
    (hψsupport : tsupport ψ ⊆ D.carrier ×ˢ Set.Ioi b)
    (hpE : PParabolic.IsEnergyExponent n p)
    (paths : ∀ _j T, b < T → PParabolic.FunctionSpaces.Evolution.HPath D.carrier b T)
    (u : ℕ → PParabolic.Space n × ℝ → ℝ)
    (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hpathUnique : ∀ j T (hT : b < T) v,
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
        D.geometry.1 D.geometry.2.2.1 hpE hT 0
        (fun x t s => ((j + 1 : ℕ) : ℝ) * max (ψ (x, (t : ℝ)) - s) 0) v →
      v = paths j T hT)
    (huBounds : ∀ j y, 0 ≤ u j y ∧ u j y ≤ a)
    (hsections : ∀ j T (hT : b < T),
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => u j (x, t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D.carrier]
          (paths j T hT).interior t)
    (henergy : ∀ j T (_hT : b < T),
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D.carrier b T (u j) (G j)) :
    ∃ V : ℕ → PParabolic.Space n × ℝ → ℝ,
      (∀ j, ContinuousOn (V j) (D.carrier ×ˢ Set.Ioi b)) ∧
      (∀ j, V j =ᵐ[volume.restrict (D.carrier ×ˢ Set.Ioi b)] (u j)) ∧
      (∀ j z, z ∈ D.carrier ×ˢ Set.Ioi b → 0 ≤ V j z ∧ V j z ≤ a) ∧
      (∀ j z, z ∈ D.carrier ×ˢ Set.Ioi b → V j z ≤ V (j + 1) z) := by
  classical
  let Ω : Set (PParabolic.Space n × ℝ) := D.carrier ×ˢ Set.Ioi b
  have hΩopen : IsOpen Ω := by
    simpa only [Ω] using D.geometry.1.prod isOpen_Ioi
  let top : ℕ → ℝ := fun m => b + ((m : ℝ) + 1)
  let Ωm : ℕ → Set (PParabolic.Space n × ℝ) :=
    fun m => D.carrier ×ˢ Set.Ioo b (top m)
  have htop : ∀ m, b < top m := by
    intro m
    dsimp [top]
    have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
    linarith
  have hΩmUnion : (⋃ m, Ωm m) = Ω := by
    apply Set.Subset.antisymm
    · exact iUnion_subset fun m z hz => ⟨hz.1, hz.2.1⟩
    · intro z hz
      obtain ⟨m, hm⟩ := exists_nat_gt (z.2 - b)
      refine mem_iUnion.2 ⟨m, ⟨hz.1, hz.2, ?_⟩⟩
      have hm' : z.2 < b + (m : ℝ) := (sub_lt_iff_lt_add'.mp hm)
      dsimp [top]
      linarith
  have hpathOrder := fixed_paths_order hn p hpW D b a ha ψ hψm
    hψbounds hψcompact hψsupport hpE paths hpathUnique
  have horderOnHorizon (j m : ℕ) :
      u j ≤ᵐ[volume.restrict (Ωm m)] u (j + 1) := by
    let T : ℝ := top m
    have hT : b < T := by simpa only [T] using htop m
    have hfinite := order_ae_of_path_sections p D b T (u j) (u (j + 1))
      (paths j T hT) (paths (j + 1) T hT) (hsections j T hT)
      (hsections (j + 1) T hT) (hpathOrder T hT j)
      (G j) (G (j + 1)) (henergy j T hT) (henergy (j + 1) T hT)
    have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b T =
        volume.restrict (PParabolic.spaceTimeCylinder D.carrier b T) := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
        Measure.prod_restrict, ← Measure.volume_eq_prod]
      rfl
    simpa only [hmeasure, Ωm, top, T, PParabolic.spaceTimeCylinder] using hfinite
  have horderΩ (j : ℕ) :
      u j ≤ᵐ[volume.restrict Ω] u (j + 1) := by
    have horderUnion : ∀ᵐ z ∂volume.restrict (⋃ m, Ωm m),
        u j z ≤ u (j + 1) z :=
      (MeasureTheory.ae_restrict_iUnion_iff Ωm _).2 (fun m => horderOnHorizon j m)
    have horderAll : ∀ᵐ z ∂volume.restrict Ω, u j z ≤ u (j + 1) z := by
      simpa only [hΩmUnion] using horderUnion
    filter_upwards [horderAll] with z hz
    exact hz
  have hnorm (x : PParabolic.Space n) : ‖x‖ ≤ PParabolic.spatialLength x := by
    rw [PParabolic.Analysis.spatialLength_eq_norm]
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
    intro i
    exact PiLp.norm_apply_le (PParabolic.HilbertVec.ofVec x) i
  have hlocal (j : ℕ) : ∀ x ∈ Ω,
      ∃ R : LocalContinuousRepresentative Ω (u j), x ∈ R.carrier := by
    intro y hy
    change y.1 ∈ D.carrier ∧ b < y.2 at hy
    obtain ⟨ε, hε, hεball⟩ := Metric.isOpen_iff.mp D.geometry.1 y.1 hy.1
    let r : ℝ := ε / 2
    have hr : 0 < r := by dsimp [r]; linarith
    have hball : PParabolic.Regularity.LocalEnergy.Hot.spatialBall y.1 r ⊆ D.carrier := by
      intro z hz
      apply hεball
      apply Metric.mem_ball.mpr
      change PParabolic.spatialLength (z - y.1) < r at hz
      have hdist : dist z y.1 = ‖z - y.1‖ := by rw [dist_eq_norm]
      rw [hdist]
      have hrε : r < ε := by dsimp [r]; linarith
      exact lt_of_le_of_lt (hnorm (z - y.1)) (lt_trans hz hrε)
    let T : ℝ := y.2 + 1
    have hT : b < T := by
      dsimp [T]
      exact lt_trans hy.2 (by linarith)
    have hyT : y.2 ∈ Set.Ioo b T := by
      constructor
      · exact hy.2
      · dsimp [T]
        linarith
    obtain ⟨W, hWcont, hWae⟩ := translated_ball_representative
      hn p hp2 (D := D.carrier) b a ha ψ hψcont hψbounds j y.1 r T hr hT hball
      (u j) (G j) (henergy j T hT)
      (PParabolic.Obstacle.Penalty.isRawForcedWeakSolution_of_penalty hn p hp2 D b a ha ψ hψm hψcont hψbounds
        hψcompact hψsupport hpE paths u G hpathUnique huBounds hsections henergy j T hT)
      (huBounds j)
    let B := PParabolic.Regularity.LocalEnergy.Hot.spatialBall y.1 r
    let O := B ×ˢ Set.Ioo b T
    have hOopen : IsOpen O := by
      have hBopen := PParabolic.Regularity.Internal.LocalEnergy.Hot.isOpen_spatialBall y.1 r
      simpa only [O] using hBopen.prod isOpen_Ioo
    have hOsubset : O ⊆ Ω := by
      intro z hz
      exact ⟨hball hz.1, hz.2.1⟩
    refine ⟨⟨O, hOopen, hOsubset, W, hWcont, hWae⟩, ?_⟩
    refine ⟨?_, hyT⟩
    change PParabolic.spatialLength (y.1 - y.1) < r
    rw [sub_self, PParabolic.Analysis.spatialLength_eq_norm]
    simp [hr]
  let V : ℕ → PParabolic.Space n × ℝ → ℝ := fun j =>
    Classical.choose (glue_local_representatives Ω (u j) (hlocal j))
  have hVprops (j : ℕ) : ContinuousOn (V j) Ω ∧
      V j =ᵐ[volume.restrict Ω] (u j) :=
    Classical.choose_spec (glue_local_representatives Ω (u j) (hlocal j))
  have hVbounds (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      0 ≤ V j z ∧ V j z ≤ a := by
    exact (PParabolic.Regularity.Internal.eqOn_overlap_and_bounds_of_continuous_representatives.2.1 Ω (u j) (V j) 0 a
      hΩopen (hVprops j).1 (hVprops j).2
      (Filter.Eventually.of_forall fun z => huBounds j z)) z hz
  have hVorder (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      V j z ≤ V (j + 1) z := by
    have hAE : V j ≤ᵐ[volume.restrict Ω] V (j + 1) := by
      filter_upwards [(hVprops j).2, (hVprops (j + 1)).2, horderΩ j]
        with y hy₁ hy₂ horder
      calc
        V j y = u j y := hy₁
        _ ≤ u (j + 1) y := horder
        _ = V (j + 1) y := hy₂.symm
    exact PParabolic.Dirichlet.Internal.Comparison.continuous_ae_order_on_open_spacetime Ω hΩopen (V j) (V (j + 1))
      (hVprops j).1 (hVprops (j + 1)).1 hAE z hz
  refine ⟨V, ?_, ?_, ?_, ?_⟩
  · exact fun j => (hVprops j).1
  · exact fun j => (hVprops j).2
  · intro j z hz
    exact hVbounds j z hz
  · intro j z hz
    exact hVorder j z hz

end PParabolic.Regularity
end
