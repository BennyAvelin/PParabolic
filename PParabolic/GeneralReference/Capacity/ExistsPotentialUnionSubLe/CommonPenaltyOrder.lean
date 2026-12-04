/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.Obstacle.ExistsPenaltyFamilyDegenerate.Proof
public import PParabolic.GeneralReference.MaxObstacle
import PParabolic.GeneralReference.Capacity.ExistsPotentialUnionSubLe.CommonHorizon
import PParabolic.Obstacle.Penalty.SmoothTranslations
import Mathlib.Tactic

/-! Penalty comparison for the potential union estimate. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set MeasureTheory Filter PParabolic.GeneralReference
open scoped Topology

namespace PParabolic.Internal.TierC.ExistsPotentialUnionSubLe

private theorem continuous_le_of_ae_space
    {n : ℕ} {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    {f g : PParabolic.Space n → ℝ}
    (hf : ContinuousOn f D) (hg : ContinuousOn g D)
    (h : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, f x ≤ g x) :
    ∀ x ∈ D, f x ≤ g x := by
  have hmax : (fun x => max (f x) (g x)) =ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure D] g := by
    filter_upwards [h] with x hx
    exact max_eq_right hx
  have hpair : ContinuousOn (fun x => (f x, g x)) D := hf.prodMk hg
  have hmaxcont : ContinuousOn (fun x => max (f x) (g x)) D := by
    have hmaxPair : ContinuousOn (fun p : ℝ × ℝ => max p.1 p.2) Set.univ :=
      continuous_max.continuousOn
    refine hmaxPair.comp hpair ?_
    intro x hx
    exact Set.mem_univ _
  have hEq := Measure.eqOn_open_of_ae_eq hmax hD hmaxcont hg
  intro x hx
  exact (max_eq_right_iff).mp (hEq hx)

private theorem continuousOn_le_of_ae_time
    {b T : ℝ} {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Ioo b T)) (hg : ContinuousOn g (Ioo b T))
    (h : ∀ᵐ t ∂volume.restrict (Ioo b T), f t ≤ g t) :
    ∀ t ∈ Ioo b T, f t ≤ g t := by
  have hmax : (fun t => max (f t) (g t)) =ᵐ[volume.restrict (Ioo b T)] g := by
    filter_upwards [h] with t ht
    exact max_eq_right ht
  have hmaxPair : ContinuousOn (fun p : ℝ × ℝ => max p.1 p.2) Set.univ :=
    continuous_max.continuousOn
  have hmaxcont : ContinuousOn (fun t => max (f t) (g t)) (Ioo b T) := by
    refine hmaxPair.comp (hf.prodMk hg) ?_
    intro t ht
    exact Set.mem_univ _
  have hEq := Measure.eqOn_open_of_ae_eq hmax isOpen_Ioo hmaxcont hg
  intro t ht
  exact (max_eq_right_iff).mp (hEq ht)

private theorem continuous_spatial_slice
    {n : ℕ} {D : Set (PParabolic.Space n)} {b T : ℝ}
    {f : PParabolic.Space n × ℝ → ℝ}
    (hf : ContinuousOn f (closure D ×ˢ Icc b T))
    (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
    ContinuousOn (fun x => f (x, t.val)) D := by
  have hmap : ContinuousOn (fun x : PParabolic.Space n => (x, t.val)) D :=
    continuousOn_id.prodMk continuousOn_const
  exact hf.comp hmap (by
    intro x hx
    exact ⟨subset_closure hx, ⟨le_of_lt t.property.1, le_of_lt t.property.2⟩⟩)

private theorem continuous_time_slice
    {n : ℕ} {D : Set (PParabolic.Space n)} {b T : ℝ}
    {f : PParabolic.Space n × ℝ → ℝ}
    (hf : ContinuousOn f (closure D ×ˢ Icc b T))
    (x : PParabolic.Space n) (hx : x ∈ D) :
    ContinuousOn (fun t : ℝ => f (x, t)) (Ioo b T) := by
  have hmap : ContinuousOn (fun t : ℝ => (x, t)) (Ioo b T) :=
    continuousOn_const.prodMk continuousOn_id
  exact hf.comp hmap (by
    intro t ht
    exact ⟨subset_closure hx, ⟨le_of_lt ht.1, le_of_lt ht.2⟩⟩)

private theorem raw_penalty_to_clipped
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {b T : ℝ} (hbt : b < T) (N : ℕ)
    (ψ : PParabolic.Space n × ℝ → ℝ)
    (u : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (U : PParabolic.Space n × ℝ → ℝ)
    (hraw : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hbt 0
      (fun x t s => (N : ℝ) * max (ψ (x, t.val) - s) 0) u)
    (hUbound : ∀ y ∈ D ×ˢ Ioi b, 0 ≤ U y)
    (hsection : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => U (x, t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (PParabolic.FunctionSpaces.Evolution.HPath.interior u t : PParabolic.Space n → ℝ)) :
    PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hbt 0
      (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u := by
  rcases hraw with ⟨hinit, z, d, hw⟩
  rcases hw with ⟨hz, hd, hshared, hderiv, hequation⟩
  refine ⟨hinit, z, d, ⟨hz, hd, hshared, hderiv, ?_⟩⟩
  filter_upwards [hequation, hsection] with t hequation_t hsection_t
  intro w
  have hnonneg : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      0 ≤ (PParabolic.FunctionSpaces.Evolution.HPath.interior u t : PParabolic.Space n → ℝ) x := by
    filter_upwards [hsection_t,
      ae_restrict_mem (show MeasurableSet D from ho.measurableSet)] with x hsection_x hx
    have hU := hUbound (x, t.val) ⟨hx, t.property.1⟩
    rw [hsection_x] at hU
    exact hU
  have hintegrand :
      (fun x => (N : ℝ) *
        max (ψ (x, t.val) - (PParabolic.FunctionSpaces.Evolution.HPath.interior u t) x) 0 *
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp w) x) =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ x t
        ((PParabolic.FunctionSpaces.Evolution.HPath.interior u t) x) *
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp w) x) := by
    filter_upwards [hnonneg] with x hx
    simp only [PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty,
      max_eq_left hx]
  calc
    _ = ∫ x,
        (N : ℝ) * max (ψ (x, t.val) -
          (PParabolic.FunctionSpaces.Evolution.HPath.interior u t) x) 0 *
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp w) x
        ∂PParabolic.FunctionSpaces.spatialMeasure D := hequation_t w
    _ = ∫ x,
        PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ x t
          ((PParabolic.FunctionSpaces.Evolution.HPath.interior u t) x) *
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp w) x
        ∂PParabolic.FunctionSpaces.spatialMeasure D := integral_congr_ae hintegrand

/-- From (manuscript, `thm:removal`).
Choose the three  penalty families on one later reference cylinder. Their
fixed representatives have the same-index order and their literal maximum-
obstacle sources satisfy the union and off-added-support inequalities. -/
theorem exists_common_penalty_families_with_order_and_source_bounds
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (Q : ReferenceCylinder n) (h : ℝ) (hh : 0 < h)
    (ψ φ : ObstacleDatum Q.domain Q.bottom)
    (hψ : Continuous ψ.function) (hφ : Continuous φ.function)
    (hψh : ∀ z, ψ.function z ≤ h) (hφh : ∀ z, φ.function z ≤ h)
    (F : Set (PParabolic.Space n × ℝ)) (hF : IsCompact F)
    (hFQ : F ⊆ cylinder Q) (hφF : tsupport φ.function ⊆ F)
    (_tstar : ℝ) (_hφtime : ∀ z ∈ tsupport φ.function, z.2 ≤ _tstar) :
    ∃ Q₀ : ReferenceCylinder n,
      Q₀.domain = Q.domain ∧ Q₀.bottom = Q.bottom ∧ Q.top < Q₀.top ∧
      tsupport ψ.function ⊆ cylinder Q₀ ∧
      tsupport φ.function ⊆ cylinder Q ∧
      tsupport φ.function ⊆ cylinder Q₀ ∧
      tsupport (maxObstacle ψ φ).function ⊆ cylinder Q₀ ∧
      tsupport ψ.function ∪ tsupport φ.function ∪
        tsupport (maxObstacle ψ φ).function ⊆ cylinder Q₀ ∧
      ∃ hpE : PParabolic.IsEnergyExponent n p,
      ∃ pathsE pathsF pathsU : ℕ → (T : ℝ) → (hT : Q₀.bottom < T) →
        PParabolic.FunctionSpaces.Evolution.HPath Q₀.domain.carrier Q₀.bottom T,
      ∃ u z v : ℕ → PParabolic.Space n × ℝ → ℝ,
      ∃ GE GF GU : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      (∀ j T (hT : Q₀.bottom < T),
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
            (maxObstacle ψ φ).function) (pathsU j T hT)) ∧
      (∀ j T (hT : Q₀.bottom < T),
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
                PParabolic.Space n → ℝ))) ∧
      (∀ j, PParabolic.GeneralReference.HasZeroReferenceValues p Q₀.domain Q₀.bottom (u j) ∧
        PParabolic.GeneralReference.HasZeroReferenceValues p Q₀.domain Q₀.bottom (z j) ∧
        PParabolic.GeneralReference.HasZeroReferenceValues p Q₀.domain Q₀.bottom (v j)) ∧
      (∀ j y, y ∈ continuation Q₀.domain Q₀.bottom →
        0 ≤ u j y ∧ u j y ≤ h ∧ 0 ≤ z j y ∧ z j y ≤ h ∧ 0 ≤ v j y ∧ v j y ≤ h) ∧
      (∀ j, (PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
            (continuation Q₀.domain Q₀.bottom) (u j) (GE j) ∧
          MemLp (u j) p.q (volume.restrict (continuation Q₀.domain Q₀.bottom)) ∧
          MemLp (GE j) p.q (volume.restrict (continuation Q₀.domain Q₀.bottom))) ∧
        (PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
            (continuation Q₀.domain Q₀.bottom) (z j) (GF j) ∧
          MemLp (z j) p.q (volume.restrict (continuation Q₀.domain Q₀.bottom)) ∧
          MemLp (GF j) p.q (volume.restrict (continuation Q₀.domain Q₀.bottom))) ∧
        (PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
            (continuation Q₀.domain Q₀.bottom) (v j) (GU j) ∧
          MemLp (v j) p.q (volume.restrict (continuation Q₀.domain Q₀.bottom)) ∧
          MemLp (GU j) p.q (volume.restrict (continuation Q₀.domain Q₀.bottom)))) ∧
      (∀ j T (_hT : Q₀.bottom < T),
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p Q₀.domain.carrier Q₀.bottom T
          (u j) (GE j) ∧
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p Q₀.domain.carrier Q₀.bottom T
          (z j) (GF j) ∧
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p Q₀.domain.carrier Q₀.bottom T
          (v j) (GU j)) ∧
      (∀ j,
        Integrable (fun y => ((j + 1 : ℕ) : ℝ) * max (ψ.function y - u j y) 0)
          (volume.restrict (continuation Q₀.domain Q₀.bottom)) ∧
        Integrable (fun y => ((j + 1 : ℕ) : ℝ) * max (φ.function y - z j y) 0)
          (volume.restrict (continuation Q₀.domain Q₀.bottom)) ∧
        Integrable (fun y => ((j + 1 : ℕ) : ℝ) *
          max ((maxObstacle ψ φ).function y - v j y) 0)
          (volume.restrict (continuation Q₀.domain Q₀.bottom))) ∧
      (∀ j y, y ∈ continuation Q₀.domain Q₀.bottom →
        let rE := ((j + 1 : ℕ) : ℝ) * max (ψ.function y - u j y) 0
        let rF := ((j + 1 : ℕ) : ℝ) * max (φ.function y - z j y) 0
        let rUnion := ((j + 1 : ℕ) : ℝ) *
          max ((maxObstacle ψ φ).function y - v j y) 0
        u j y ≤ v j y ∧ z j y ≤ v j y ∧ rUnion ≤ rE + rF ∧
          (y ∉ tsupport φ.function → rUnion - rE ≤ 0)) := by
  classical
  obtain ⟨Q₀, hQdom, hQbottom, hQtop, hψQ₀, hφQ, hφQ₀, hmaxQ₀, hUnionQ₀⟩ :=
    PParabolic.Internal.TierC.ExistsPotentialUnionSubLe.common_support_horizon Q ψ φ F hF hFQ hφF
  let ψ₀ : ObstacleDatum Q₀.domain Q₀.bottom :=
    { function := ψ.function
      nonneg := ψ.nonneg
      bounded := ψ.bounded
      compactSupport := ψ.compactSupport
      support_subset := by simpa only [hQdom, hQbottom] using ψ.support_subset }
  let φ₀ : ObstacleDatum Q₀.domain Q₀.bottom :=
    { function := φ.function
      nonneg := φ.nonneg
      bounded := φ.bounded
      compactSupport := φ.compactSupport
      support_subset := by simpa only [hQdom, hQbottom] using φ.support_subset }
  let χ₀ : ObstacleDatum Q₀.domain Q₀.bottom := maxObstacle ψ₀ φ₀
  have hψ₀cont : Continuous ψ₀.function := hψ
  have hφ₀cont : Continuous φ₀.function := hφ
  have hχ₀cont : Continuous χ₀.function := by
    change Continuous (fun y => max (ψ.function y) (φ.function y))
    exact hψ.max hφ
  have hχ₀h : ∀ y, χ₀.function y ≤ h := by
    intro y
    change max (ψ.function y) (φ.function y) ≤ h
    exact max_le (hψh y) (hφh y)
  have hψ₀Q₀ : tsupport ψ₀.function ⊆ cylinder Q₀ := hψQ₀
  have hφ₀Q₀ : tsupport φ₀.function ⊆ cylinder Q₀ := hφQ₀
  have hχ₀Q₀ : tsupport χ₀.function ⊆ cylinder Q₀ := by
    exact hmaxQ₀
  obtain ⟨hpE, pathsE, u, GE, _, _, _, _, _, hE⟩ :=
    exists_penalty_family_degenerate hn p hp Q₀ h hh.le ψ₀ hψ₀cont hψ₀Q₀ hψh
  obtain ⟨hsolveE, _, hcompatE, _, hzeroE, hboundsE, _, _, _, _, _, hgradE,
      henergyE, _, _, _, _, _, _, _, _, _, hmassE, _, _⟩ := hE
  obtain ⟨hpF, pathsF, z, GF, _, _, _, _, _, hFdata⟩ :=
    exists_penalty_family_degenerate hn p hp Q₀ h hh.le φ₀ hφ₀cont hφ₀Q₀ hφh
  obtain ⟨hsolveF, _, hcompatF, _, hzeroF, hboundsF, _, _, _, _, _, hgradF,
      henergyF, _, _, _, _, _, _, _, _, _, hmassF, _, _⟩ := hFdata
  obtain ⟨hpU, pathsU, v, GU, _, _, _, _, _, hUdata⟩ :=
    exists_penalty_family_degenerate hn p hp Q₀ h hh.le χ₀ hχ₀cont hχ₀Q₀ hχ₀h
  obtain ⟨hsolveU, _, hcompatU, _, hzeroU, hboundsU, _, _, _, _, _, hgradU,
      henergyU, _, _, _, _, _, _, _, _, _, hmassU, _, _⟩ := hUdata
  have hpF_eq : hpF = hpE := Subsingleton.elim _ _
  have hpU_eq : hpU = hpE := Subsingleton.elim _ _
  subst hpF
  subst hpU
  have hpThreshold : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val :=
    PParabolic.old_energy_exponent_bridge hn hp
  let rE : ℕ → PParabolic.Space n × ℝ → ℝ := fun j y =>
    ((j + 1 : ℕ) : ℝ) * max (ψ.function y - u j y) 0
  let rF : ℕ → PParabolic.Space n × ℝ → ℝ := fun j y =>
    ((j + 1 : ℕ) : ℝ) * max (φ.function y - z j y) 0
  let rUnion : ℕ → PParabolic.Space n × ℝ → ℝ := fun j y =>
    ((j + 1 : ℕ) : ℝ) * max ((maxObstacle ψ φ).function y - v j y) 0
  have hsolution (j : ℕ) (T : ℝ) (hT : Q₀.bottom < T) :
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
          (maxObstacle ψ φ).function) (pathsU j T hT) := by
    refine ⟨?_, ?_, ?_⟩
    · exact raw_penalty_to_clipped hn p Q₀.domain.geometry.1
        Q₀.domain.geometry.2.2.1 hpThreshold hT (j + 1) ψ.function (pathsE j T hT)
        (u j) (hsolveE j T hT)
        (fun y hy => (hboundsE j y (by
          simpa only [PParabolic.GeneralReference.continuation] using hy)).1)
        (hcompatE j T hT).2
    · exact raw_penalty_to_clipped hn p Q₀.domain.geometry.1
        Q₀.domain.geometry.2.2.1 hpThreshold hT (j + 1) φ.function (pathsF j T hT)
        (z j) (hsolveF j T hT)
        (fun y hy => (hboundsF j y (by
          simpa only [PParabolic.GeneralReference.continuation] using hy)).1)
        (hcompatF j T hT).2
    · exact raw_penalty_to_clipped hn p Q₀.domain.geometry.1
        Q₀.domain.geometry.2.2.1 hpThreshold hT (j + 1) (maxObstacle ψ φ).function
        (pathsU j T hT) (v j) (hsolveU j T hT)
        (fun y hy => (hboundsU j y (by
          simpa only [PParabolic.GeneralReference.continuation] using hy)).1)
        (hcompatU j T hT).2
  have hzero (j : ℕ) :
      PParabolic.GeneralReference.HasZeroReferenceValues p Q₀.domain Q₀.bottom (u j) ∧
      PParabolic.GeneralReference.HasZeroReferenceValues p Q₀.domain Q₀.bottom (z j) ∧
      PParabolic.GeneralReference.HasZeroReferenceValues p Q₀.domain Q₀.bottom (v j) :=
    ⟨hzeroE j, hzeroF j, hzeroU j⟩
  have hbounds (j : ℕ) (y : PParabolic.Space n × ℝ)
      (hy : y ∈ continuation Q₀.domain Q₀.bottom) :
      0 ≤ u j y ∧ u j y ≤ h ∧ 0 ≤ z j y ∧ z j y ≤ h ∧ 0 ≤ v j y ∧ v j y ≤ h := by
    rcases hboundsE j y hy with ⟨hu₀, huh⟩
    rcases hboundsF j y hy with ⟨hz₀, hzh⟩
    rcases hboundsU j y hy with ⟨hv₀, hvh⟩
    exact ⟨hu₀, huh, hz₀, hzh, hv₀, hvh⟩
  have hgrad (j : ℕ) :
      (PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
          (continuation Q₀.domain Q₀.bottom) (u j) (GE j) ∧
        MemLp (u j) p.q (volume.restrict (continuation Q₀.domain Q₀.bottom)) ∧
        MemLp (GE j) p.q (volume.restrict (continuation Q₀.domain Q₀.bottom))) ∧
      (PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
          (continuation Q₀.domain Q₀.bottom) (z j) (GF j) ∧
        MemLp (z j) p.q (volume.restrict (continuation Q₀.domain Q₀.bottom)) ∧
        MemLp (GF j) p.q (volume.restrict (continuation Q₀.domain Q₀.bottom))) ∧
      (PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
          (continuation Q₀.domain Q₀.bottom) (v j) (GU j) ∧
        MemLp (v j) p.q (volume.restrict (continuation Q₀.domain Q₀.bottom)) ∧
        MemLp (GU j) p.q (volume.restrict (continuation Q₀.domain Q₀.bottom))) :=
    ⟨hgradE j, hgradF j, hgradU j⟩
  have henergy (j : ℕ) (T : ℝ) (hT : Q₀.bottom < T) :
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p Q₀.domain.carrier Q₀.bottom T
        (u j) (GE j) ∧
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p Q₀.domain.carrier Q₀.bottom T
        (z j) (GF j) ∧
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p Q₀.domain.carrier Q₀.bottom T
        (v j) (GU j) :=
    ⟨henergyE j T hT, henergyF j T hT, henergyU j T hT⟩
  have hintegrable (j : ℕ) :
      Integrable (rE j) (volume.restrict (continuation Q₀.domain Q₀.bottom)) ∧
      Integrable (rF j) (volume.restrict (continuation Q₀.domain Q₀.bottom)) ∧
      Integrable (rUnion j) (volume.restrict (continuation Q₀.domain Q₀.bottom)) := by
    rcases hmassE j with ⟨he, _, _⟩
    rcases hmassF j with ⟨hf, _, _⟩
    rcases hmassU j with ⟨hu, _, _⟩
    exact ⟨he, hf, hu⟩
  have hcomparisonAE (j : ℕ) (T : ℝ) (hT : Q₀.bottom < T) :
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure Q₀.bottom T,
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure Q₀.domain.carrier,
          u j (x, t.val) ≤ v j (x, t.val) ∧ z j (x, t.val) ≤ v j (x, t.val) := by
    have hobsψ : ∀ y, ψ.function y ≤ (maxObstacle ψ₀ φ₀).function y :=
      fun y => le_max_left _ _
    have hobsφ : ∀ y, φ.function y ≤ (maxObstacle ψ₀ φ₀).function y :=
      fun y => le_max_right _ _
    have hcompE :=
      PParabolic.Obstacle.Internal.Evolution.Penalty.penalty_evolution_le_add_of_obstacle_le_add
        hn p Q₀.domain.carrier Q₀.domain.geometry.1 Q₀.domain.geometry.2.2.1 hpThreshold
        Q₀.bottom T hT (j + 1) h h hh.le hh.le ψ.function (maxObstacle ψ₀ φ₀).function
        hψ hχ₀cont (fun y => ⟨ψ.nonneg y, hψh y⟩)
        (fun y => ⟨(maxObstacle ψ₀ φ₀).nonneg y, hχ₀h y⟩)
        0 le_rfl (fun y => by simpa using hobsψ y) (pathsE j T hT) (pathsU j T hT)
        (hsolution j T hT).1 (hsolution j T hT).2.2
    have hcompF :=
      PParabolic.Obstacle.Internal.Evolution.Penalty.penalty_evolution_le_add_of_obstacle_le_add
        hn p Q₀.domain.carrier Q₀.domain.geometry.1 Q₀.domain.geometry.2.2.1 hpThreshold
        Q₀.bottom T hT (j + 1) h h hh.le hh.le φ.function (maxObstacle ψ₀ φ₀).function
        hφ hχ₀cont (fun y => ⟨φ.nonneg y, hφh y⟩)
        (fun y => ⟨(maxObstacle ψ₀ φ₀).nonneg y, hχ₀h y⟩)
        0 le_rfl (fun y => by simpa using hobsφ y) (pathsF j T hT) (pathsU j T hT)
        (hsolution j T hT).2.1 (hsolution j T hT).2.2
    have hsecE := (hcompatE j T hT).2
    have hsecF := (hcompatF j T hT).2
    have hsecU := (hcompatU j T hT).2
    filter_upwards [hsecE, hsecF, hsecU] with t htE htF htU
    let ct : PParabolic.FunctionSpaces.Evolution.ClosedTime Q₀.bottom T :=
      ⟨t.val, ⟨t.property.1.le, t.property.2.le⟩⟩
    have hcmpE := hcompE ct
    have hcmpF := hcompF ct
    filter_upwards [htE.symm, htF.symm, htU.symm, hcmpE, hcmpF] with x hxE hxF hxU hxcmpE hxcmpF
    have hcmpE' :
        (PParabolic.FunctionSpaces.Evolution.HPath.interior (pathsE j T hT) t) x ≤
          (PParabolic.FunctionSpaces.Evolution.HPath.interior (pathsU j T hT) t) x := by
      simpa [ct, PParabolic.FunctionSpaces.Evolution.HPath.interior,
        PParabolic.FunctionSpaces.Evolution.Time.toClosed] using hxcmpE
    have hcmpF' :
        (PParabolic.FunctionSpaces.Evolution.HPath.interior (pathsF j T hT) t) x ≤
          (PParabolic.FunctionSpaces.Evolution.HPath.interior (pathsU j T hT) t) x := by
      simpa [ct, PParabolic.FunctionSpaces.Evolution.HPath.interior,
        PParabolic.FunctionSpaces.Evolution.Time.toClosed] using hxcmpF
    have horderE : u j (x, t.val) ≤ v j (x, t.val) := by
      linarith [hxE, hxU, hcmpE']
    have horderF : z j (x, t.val) ≤ v j (x, t.val) := by
      linarith [hxF, hxU, hcmpF']
    exact ⟨horderE, horderF⟩
  have hcomparison (j : ℕ) (y : PParabolic.Space n × ℝ)
      (hy : y ∈ continuation Q₀.domain Q₀.bottom) :
      u j y ≤ v j y ∧ z j y ≤ v j y ∧ rUnion j y ≤ rE j y + rF j y ∧
        (y ∉ tsupport φ.function → rUnion j y - rE j y ≤ 0) := by
    rcases y with ⟨x, t⟩
    change x ∈ Q₀.domain.carrier ∧ Q₀.bottom < t at hy
    rcases hy with ⟨hxD, hbt⟩
    let T : ℝ := t + 1
    have hT : Q₀.bottom < T := by
      dsimp [T]
      linarith
    have htime : t ∈ Ioo Q₀.bottom T := by
      dsimp [T]
      exact ⟨hbt, by linarith⟩
    have hspaceOrderAE :
        ∀ᵐ s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure Q₀.bottom T,
          ∀ x ∈ Q₀.domain.carrier,
            u j (x, s.val) ≤ v j (x, s.val) ∧ z j (x, s.val) ≤ v j (x, s.val) := by
      filter_upwards [hcomparisonAE j T hT] with s hs
      have huAE :
          ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure Q₀.domain.carrier,
            u j (x, s.val) ≤ v j (x, s.val) :=
        hs.mono (fun x hx => hx.1)
      have hzAE :
          ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure Q₀.domain.carrier,
            z j (x, s.val) ≤ v j (x, s.val) :=
        hs.mono (fun x hx => hx.2)
      have hu := continuous_le_of_ae_space Q₀.domain.geometry.1
        (continuous_spatial_slice (hcompatE j T hT).1 s)
        (continuous_spatial_slice (hcompatU j T hT).1 s) huAE
      have hz := continuous_le_of_ae_space Q₀.domain.geometry.1
        (continuous_spatial_slice (hcompatF j T hT).1 s)
        (continuous_spatial_slice (hcompatU j T hT).1 s) hzAE
      intro x hx
      exact ⟨hu x hx, hz x hx⟩
    have hspaceOrderReal :
        ∀ᵐ s ∂volume.restrict (Ioo Q₀.bottom T),
          ∀ x ∈ Q₀.domain.carrier,
            u j (x, s) ≤ v j (x, s) ∧ z j (x, s) ≤ v j (x, s) :=
      (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff
        (P := fun s : ℝ => ∀ x ∈ Q₀.domain.carrier,
          u j (x, s) ≤ v j (x, s) ∧ z j (x, s) ≤ v j (x, s))).mp hspaceOrderAE
    have htimeOrderE :
        ∀ᵐ s ∂volume.restrict (Ioo Q₀.bottom T), u j (x, s) ≤ v j (x, s) := by
      filter_upwards [hspaceOrderReal] with s hs
      exact (hs x hxD).1
    have htimeOrderF :
        ∀ᵐ s ∂volume.restrict (Ioo Q₀.bottom T), z j (x, s) ≤ v j (x, s) := by
      filter_upwards [hspaceOrderReal] with s hs
      exact (hs x hxD).2
    have horderE := continuousOn_le_of_ae_time
      (continuous_time_slice (hcompatE j T hT).1 x hxD)
      (continuous_time_slice (hcompatU j T hT).1 x hxD) htimeOrderE t htime
    have horderF := continuousOn_le_of_ae_time
      (continuous_time_slice (hcompatF j T hT).1 x hxD)
      (continuous_time_slice (hcompatU j T hT).1 x hxD) htimeOrderF t htime
    have hresE : 0 ≤ rE j (x, t) := by
      simp only [rE]
      positivity
    have hresF : 0 ≤ rF j (x, t) := by
      simp only [rF]
      positivity
    have hresUnionE : rUnion j (x, t) ≤ rE j (x, t) + rF j (x, t) := by
      by_cases hφψ : ψ.function (x, t) ≤ φ.function (x, t)
      · have hmax : (maxObstacle ψ φ).function (x, t) = φ.function (x, t) := by
          change max _ _ = _
          exact max_eq_right hφψ
        simp only [rUnion, hmax]
        have hpos : max (φ.function (x, t) - v j (x, t)) 0 ≤
            max (φ.function (x, t) - z j (x, t)) 0 :=
          max_le_max (sub_le_sub_left horderF _) le_rfl
        have hscale := mul_le_mul_of_nonneg_left hpos (Nat.cast_nonneg (j + 1))
        linarith
      · have hψφ : φ.function (x, t) ≤ ψ.function (x, t) := le_of_not_ge hφψ
        have hmax : (maxObstacle ψ φ).function (x, t) = ψ.function (x, t) := by
          change max _ _ = _
          exact max_eq_left hψφ
        simp only [rUnion, hmax]
        have hpos : max (ψ.function (x, t) - v j (x, t)) 0 ≤
            max (ψ.function (x, t) - u j (x, t)) 0 :=
          max_le_max (sub_le_sub_left horderE _) le_rfl
        have hscale := mul_le_mul_of_nonneg_left hpos (Nat.cast_nonneg (j + 1))
        linarith
    have hresOutside : (x, t) ∉ tsupport φ.function →
        rUnion j (x, t) - rE j (x, t) ≤ 0 := by
      intro hxnot
      have hφ0 : φ.function (x, t) = 0 := image_eq_zero_of_notMem_tsupport hxnot
      have hmax : (maxObstacle ψ φ).function (x, t) = ψ.function (x, t) := by
        change max _ _ = _
        rw [hφ0]
        exact max_eq_left (ψ.nonneg _)
      have hpos : max (ψ.function (x, t) - v j (x, t)) 0 ≤
          max (ψ.function (x, t) - u j (x, t)) 0 :=
        max_le_max (sub_le_sub_left horderE _) le_rfl
      have hscale := mul_le_mul_of_nonneg_left hpos (Nat.cast_nonneg (j + 1))
      simpa [rUnion, rE, hmax] using sub_nonpos.mpr hscale
    exact ⟨horderE, horderF, hresUnionE, hresOutside⟩
  refine ⟨Q₀, hQdom, hQbottom, hQtop, hψQ₀, hφQ, hφQ₀, hmaxQ₀, hUnionQ₀,
    hpE, pathsE, pathsF, pathsU, u, z, v, GE, GF, GU, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j T hT
    simpa only [ψ₀, φ₀, χ₀, PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty] using
      hsolution j T hT
  · intro j T hT
    exact ⟨hcompatE j T hT, hcompatF j T hT, hcompatU j T hT⟩
  · exact hzero
  · exact hbounds
  · exact hgrad
  · exact henergy
  · exact hintegrable
  · intro j y hy
    simpa only [rE, rF, rUnion] using hcomparison j y hy

end PParabolic.Internal.TierC.ExistsPotentialUnionSubLe
