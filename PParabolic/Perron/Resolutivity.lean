/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- Perron resolutivity and the regularity criterion in the stated ranges. -/
module
public import PParabolic.Perron.Perron
public import PParabolic.Perron.Perron.EnvelopeOrderAndFiniteness
import PParabolic.Obstacle.Shifted.SmoothApproximationIndependence.PhysicalRegularizedClaims
import PParabolic.Perron.Resolutivity.Argument.FDensityComposition
import PParabolic.Perron.Resolutivity.Argument.FTimeTranslation
namespace Wiener
end Wiener
namespace Wiener.PotentialTheory
end Wiener.PotentialTheory

public section
noncomputable section

namespace Wiener.PotentialTheory

open Set Wiener
open scoped Topology

/-- Full-boundary Perron resolutivity in every positive spatial dimension. -/
theorem _root_.PParabolic.Perron.Internal.Legacy.PotentialTheory.perron_resolutivity {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (Θ : Set (PParabolic.Space n × ℝ)) (hne : Θ.Nonempty) (hΘ : IsOpen Θ)
    (hb : Bornology.IsBounded Θ) (f : C(frontier Θ, ℝ)) :
    ∀ z ∈ Θ, PParabolic.lowerPerronEnvelope p Θ f z = PParabolic.upperPerronEnvelope p Θ f z := by
  intro z hz
  exact PParabolic.Perron.Internal.Resolutivity.Argument.source_f13_parent
    hn p Θ hne hΘ hb f z hz

/-- Full-boundary Perron resolutivity when `2 ≤ n` and either
`2n/(n+1) < p < 2` or `2 < p`. -/
private theorem perron_resolutivity_milestone {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (Θ : Set (PParabolic.Space n × ℝ)) (hne : Θ.Nonempty) (hΘ : IsOpen Θ)
    (hb : Bornology.IsBounded Θ) (f : C(frontier Θ, ℝ)) :
    ∀ z ∈ Θ, PParabolic.lowerPerronEnvelope p Θ f z = PParabolic.upperPerronEnvelope p Θ f z := by
  open scoped ENNReal in
  open MeasureTheory Filter Wiener.Resolutivity.Obstacle Wiener.Resolutivity.Argument in
  classical
  let _ := hp
  have hn1 : 1 ≤ n := Nat.le_trans (by decide) hn
  have hΘne := hne
  have hΘb := hb
  obtain ⟨τ, Θ', d, hTranslate, hΘ'open, hΘ'bdd, hΘQ⟩ :
      ∃ τ : ℝ, ∃ Θ' : Set (PParabolic.Space n × ℝ), ∃ d : PParabolic.ShiftedObstacleData n p,
        Θ' = PParabolic.Perron.Internal.Resolutivity.Argument.translatedSourceDomain τ Θ ∧ IsOpen Θ' ∧
        Bornology.IsBounded Θ' ∧ closure Θ' ⊆ d.Q := by
    classical
    let hcompact : IsCompact (closure Θ) := hΘb.isCompact_closure
    obtain ⟨B, hB⟩ :=
      (hcompact.image continuous_fst).image (PParabolic.HilbertVec.ofVecL n).continuous
        |>.isBounded.subset_closedBall (0 : PParabolic.HilbertVec n)
    obtain ⟨C, hC⟩ := (hcompact.image continuous_snd).isBounded.exists_norm_le
    obtain ⟨z₀, hz₀⟩ := hΘne
    have hCnonneg : 0 ≤ C := by
      have h := hC z₀.2 ⟨z₀, subset_closure hz₀, rfl⟩
      rw [Real.norm_eq_abs] at h
      exact (abs_nonneg _).trans h
    have htime : ∀ z ∈ Θ, |z.2| ≤ C := by
      intro z hz
      have h := hC z.2 ⟨z, subset_closure hz, rfl⟩
      simpa only [Real.norm_eq_abs] using h
    have hspace : ∀ z ∈ Θ, PParabolic.spatialLength z.1 ≤ B := by
      intro z hz
      have h := hB ⟨z.1, ⟨z, subset_closure hz, rfl⟩, rfl⟩
      simpa only [Metric.mem_closedBall, dist_zero_right, PParabolic.Analysis.spatialLength_eq_norm,
        PParabolic.HilbertVec.ofVecL_apply] using h
    let τ : ℝ := C + 1
    let T : ℝ := 2 * C + 3
    let R : ℝ := max B 0 + 1
    have hTpos : 0 < T := by dsimp [T]; linarith
    have hRpos : 0 < R := by dsimp [R]; positivity
    have hspatialContinuous : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
      simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply] using
        (PParabolic.HilbertVec.ofVecL n).continuous.norm
    let Θ' : Set (PParabolic.Space n × ℝ) := PParabolic.Perron.Internal.Resolutivity.Argument.translatedSourceDomain τ Θ
    have hΘ'open : IsOpen Θ' := by
      let e := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph
        (0 : PParabolic.Space n) τ (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)
      have himage : e '' Θ = Θ' := by
        ext y
        constructor
        · rintro ⟨z, hz, rfl⟩
          exact ⟨z, hz, by simp [e,
            PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime,
            PParabolic.Equation.LocalEnergy.Scaling.affineSpace,
            PParabolic.Equation.LocalEnergy.Scaling.affineTime, add_comm]⟩
        · rintro ⟨z, hz, hzy⟩
          refine ⟨z, hz, ?_⟩
          simpa [e,
            PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime,
            PParabolic.Equation.LocalEnergy.Scaling.affineSpace,
            PParabolic.Equation.LocalEnergy.Scaling.affineTime, add_comm] using hzy
      rw [← himage]
      exact e.isOpenMap Θ hΘ
    have hΘ'ne : Θ'.Nonempty := by
      exact ⟨(z₀.1, z₀.2 + τ), ⟨z₀, hz₀, rfl⟩⟩
    have hΘ'bdd : Bornology.IsBounded Θ' := by
      obtain ⟨C', hC'⟩ := hΘb.exists_norm_le
      have hpoint : ∀ y ∈ Θ', ‖y‖ ≤ C' + |τ| := by
        intro y hy
        rcases hy with ⟨z, hz, rfl⟩
        have hpair : (z.1, z.2 + τ) = (z.1, z.2) + ((0 : PParabolic.Space n), τ) := by
          ext <;> simp
        have hnormτ : ‖((0 : PParabolic.Space n), τ)‖ = |τ| := by simp
        calc
          ‖(z.1, z.2 + τ)‖ = ‖(z.1, z.2) + ((0 : PParabolic.Space n), τ)‖ := by rw [hpair]
          _ ≤ ‖(z.1, z.2)‖ + ‖((0 : PParabolic.Space n), τ)‖ := norm_add_le _ _
          _ ≤ C' + |τ| := by rw [hnormτ]; exact add_le_add (hC' z hz) le_rfl
      apply (Metric.isBounded_iff_subset_closedBall (0 : PParabolic.Space n × ℝ)).2
      refine ⟨C' + |τ|, ?_⟩
      intro y hy
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hpoint y hy
    have hΘ'boundedCoords :
        Θ' ⊆ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ max B 0} ×ˢ
          Icc (1 : ℝ) (2 * C + 1)) := by
      intro y hy
      rcases hy with ⟨z, hz, rfl⟩
      have ht := (abs_le.mp (htime z hz))
      refine ⟨?_, ⟨?_, ?_⟩⟩
      · exact le_trans (hspace z hz) (le_max_left B 0)
      · dsimp [τ]
        linarith
      · dsimp [τ]
        linarith
    have hclosed : IsClosed
        ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ max B 0} ×ˢ Icc (1 : ℝ) (2 * C + 1)) := by
      exact (isClosed_le hspatialContinuous continuous_const).prod isClosed_Icc
    have hclosureCoords : closure Θ' ⊆
        ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ max B 0} ×ˢ Icc (1 : ℝ) (2 * C + 1)) :=
      closure_minimal hΘ'boundedCoords hclosed
    have hqmem : MemLp (fun _ : PParabolic.Space n × ℝ => (0 : ℝ)) (⊤ : ℝ≥0∞)
        (volume.restrict (PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder (0 : PParabolic.Space n) R T)) := by
      exact memLp_top_of_bound measurable_const.aestronglyMeasurable 0
        (ae_of_all _ fun _ => by simp)
    let q : Lp ℝ ⊤ (volume.restrict (PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder (0 : PParabolic.Space n) R T)) :=
      hqmem.toLp (fun _ => (0 : ℝ))
    let d : PParabolic.ShiftedObstacleData n p := {
      dimension_pos := hn1
      center := 0
      radius := R
      radius_pos := hRpos
      T := T
      T_pos := hTpos
      aNeighborhood := Set.univ
      aNeighborhood_open := isOpen_univ
      aExtension := fun _ : PParabolic.Space n × ℝ => (0 : PParabolic.HilbertVec n)
      aExtension_smooth := by fun_prop
      aNeighborhood_contains_closedCylinder := Set.subset_univ _
      psiExtension := fun _ : PParabolic.Space n × ℝ => (0 : ℝ)
      psiExtension_smooth := by fun_prop
      psiExtension_compact := HasCompactSupport.zero
      psiExtension_support := by simp
      psi_nonpos := by intro y hy; simp
      q := q
      q_nonpos := by
        filter_upwards [hqmem.coeFn_toLp] with y hy
        rw [hy]
      delta := if p.val ≤ 2 then 1 else 0
      delta_range := by
        by_cases hp : p.val ≤ 2
        · simp [hp]
        · simp [hp]
    }
    have hclosureQ : closure Θ' ⊆ d.Q := by
      intro y hy
      have hy' := hclosureCoords hy
      change PParabolic.spatialLength (y.1 - (0 : PParabolic.Space n)) < R ∧ y.2 ∈ Ioo (0 : ℝ) T
      constructor
      · simpa using lt_of_le_of_lt hy'.1 (by
          dsimp [R]
          have := le_max_left B 0
          linarith)
      · constructor
        · linarith [hy'.2.1]
        · dsimp [T]
          linarith [hy'.2.2, hCnonneg]
    exact ⟨τ, Θ', d, rfl, hΘ'open, hΘ'bdd, hclosureQ⟩
  cases hTranslate
  have hΘ'ne : (PParabolic.Perron.Internal.Resolutivity.Argument.translatedSourceDomain τ Θ).Nonempty := by
    obtain ⟨z, hz⟩ := hne
    exact ⟨(z.1, z.2 + τ), ⟨z, hz, rfl⟩⟩
  have hDensity := PParabolic.Perron.Internal.Resolutivity.Argument.source_density_on_cylinder hn1 p
    (PParabolic.Perron.Internal.Resolutivity.Argument.translatedSourceDomain τ Θ) hΘ'ne hΘ'open hΘ'bdd d hΘQ
  obtain ⟨g, _, _, hcov⟩ := PParabolic.Perron.Internal.Resolutivity.Argument.source_time_translation
    hn1 p Θ hne hΘ hb τ f
  intro z hz
  have hz' : (z.1, z.2 + τ) ∈ PParabolic.Perron.Internal.Resolutivity.Argument.translatedSourceDomain τ Θ :=
    ⟨z, hz, rfl⟩
  have hshift := hcov z hz
  calc
    PParabolic.lowerPerronEnvelope p Θ f z =
        PParabolic.lowerPerronEnvelope p (PParabolic.Perron.Internal.Resolutivity.Argument.translatedSourceDomain τ Θ) g
          (z.1, z.2 + τ) := hshift.1.symm
    _ = PParabolic.upperPerronEnvelope p (PParabolic.Perron.Internal.Resolutivity.Argument.translatedSourceDomain τ Θ) g
          (z.1, z.2 + τ) := hDensity g (z.1, z.2 + τ) hz'
    _ = PParabolic.upperPerronEnvelope p Θ f z := hshift.2

end Wiener.PotentialTheory
