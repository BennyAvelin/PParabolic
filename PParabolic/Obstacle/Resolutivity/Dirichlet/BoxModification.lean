/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Analysis.Exponent
import PParabolic.Analysis.Euclidean
import PParabolic.Supersolutions.Classes
import PParabolic.Equation.Weak.OpenDomain
import Mathlib.Data.Set.Defs
import Mathlib.Topology.Defs.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Topology.Defs.Filter
import PParabolic.Existence.HomogeneousReplacement.Degenerate.SmoothLiftingStep
public import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Resolutivity.Dirichlet.OrderedLiftComparison.EnergySolution
import PParabolic.Existence.Resolutivity.Dirichlet.OrderedLiftComparison.EnergyObjects
import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
public import PParabolic.Supersolutions.Majorants
import PParabolic.Obstacle.Resolutivity.Dirichlet.BarrierSandwich.NeighborhoodGraphEnergy
import Mathlib.Tactic
import PParabolic.Analysis.SmoothCompactApproximation
import PParabolic.Supersolutions.Resolutivity.Perron.ContinuousLocalComparison
import PParabolic.Equation.Weak.ContinuousSubsolutionMaximum
import PParabolic.Supersolutions.Comparison.ContinuousLocalComparison
import PParabolic.Equation.Weak.Affine.AddConstant
import PParabolic.Dirichlet.BoxUnion.OneDimensionalBoundedSubsolutionLimit
import PParabolic.Obstacle.Resolutivity.Dirichlet.ClosedRepresentativeBoundaryForcing
import PParabolic.Obstacle.Resolutivity.Dirichlet.LiftedCauchyDirichletEvolution
import PParabolic.Obstacle.Resolutivity.Dirichlet.ContinuousDirichletBoxUnion
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

@[expose] public section
noncomputable section
open Set Wiener MeasureTheory Filter Wiener.Evolution
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- The real maximum is 1-Lipschitz in its first argument. -/
private theorem dc3_max_first_argument_lipschitz (x y z : ℝ) :
    |max x z - max y z| ≤ |x - y| := by
  have hxy : x - y ≤ |x - y| := le_abs_self (x - y)
  have hyx : y - x ≤ |x - y| := by
    have h := neg_le_abs (x - y)
    linarith
  have h₁ : max x z ≤ max y z + |x - y| := by
    apply max_le
    · calc
        x ≤ y + |x - y| := by linarith
        _ ≤ max y z + |x - y| := add_le_add (le_max_left y z) le_rfl
    · calc
        z ≤ z + |x - y| := le_add_of_nonneg_right (abs_nonneg _)
        _ ≤ max y z + |x - y| := add_le_add (le_max_right y z) le_rfl
  have h₂ : max y z ≤ max x z + |x - y| := by
    apply max_le
    · calc
        y ≤ x + |x - y| := by linarith
        _ ≤ max x z + |x - y| := add_le_add (le_max_left x z) le_rfl
    · calc
        z ≤ z + |x - y| := le_add_of_nonneg_right (abs_nonneg _)
        _ ≤ max x z + |x - y| := add_le_add (le_max_right x z) le_rfl
  apply abs_le.mpr
  constructor <;> linarith

private theorem dc3_ae_cylinder_of_sections {n : ℕ} {D : Set (PParabolic.Space n)}
    {a T : ℝ} {α : Type*} [MeasurableSpace α] [TopologicalSpace α]
    [MeasurableEq α] [TopologicalSpace.PseudoMetrizableSpace α] [BorelSpace α]
    (f g : PParabolic.Space n × ℝ → α)
    (hf : AEStronglyMeasurable
      (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a T => f (y.1,y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a T))
    (hg : AEStronglyMeasurable
      (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a T => g (y.1,y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a T))
    (hsec : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a T,
      (fun x => f (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => g (x,t.val))) :
    f =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a T] g := by
  let fRep := hf.mk (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a T => f (y.1,y.2.val))
  let gRep := hg.mk (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a T => g (y.1,y.2.val))
  have hfRep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      f (x,t.val) = fRep (x,t) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hf.ae_eq_mk
  have hgRep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      g (x,t.val) = gRep (x,t) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hg.ae_eq_mk
  have hRepSections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      fRep (x,t) = gRep (x,t) := by
    filter_upwards [hsec,hfRep,hgRep] with t hfg hfr hgr
    filter_upwards [hfg,hfr,hgr] with x hfgx hfrx hgrx
    exact hfrx.symm.trans (hfgx.trans hgrx)
  have hEqRepMeas : MeasurableSet {y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a T | fRep y = gRep y} :=
    measurableSet_eq_fun hf.stronglyMeasurable_mk.measurable
      hg.stronglyMeasurable_mk.measurable
  have hEqRep : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a T, fRep y = gRep y := by
    change ∀ᵐ y ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure a T), fRep y = gRep y
    exact (Measure.ae_prod_iff_ae_ae hEqRepMeas).2
      ((Measure.ae_ae_comm hEqRepMeas).2 hRepSections)
  have hEqRaw : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a T,
      f (y.1,y.2.val) = g (y.1,y.2.val) := by
    filter_upwards [hEqRep,hf.ae_eq_mk,hg.ae_eq_mk] with y hfg hfy hgy
    exact hfy.trans (hfg.trans hgy.symm)
  exact (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff (D := D) (b := a) (T := T)).mp hEqRaw

private theorem dc3_landed_dd6_single_box {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) (lo hi : PParabolic.Space n) (hbox : ∀ i, lo i < hi i)
    (a b : ℝ) (hab : a < b) (v : PParabolic.Space n × ℝ → ℝ)
    (hvC : ContinuousOn v
      (closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a b)) :
    ∃ q : PParabolic.Space n × ℝ → ℝ,
      (ContinuousOn q
          (closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a b) ∧
       PParabolic.IsWeakSolution p
          (PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ Ioo a b) q ∧
       (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi a b, q z = v z)) ∧
      (∀ q' : PParabolic.Space n × ℝ → ℝ,
        ContinuousOn q'
            (closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a b) →
        PParabolic.IsWeakSolution p
            (PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ Ioo a b) q' →
        (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi a b, q' z = v z) →
        ∀ z ∈ closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a b,
          q' z = q z) := by
  let lo1 : Fin 1 → PParabolic.Space n := fun _ => lo
  let hi1 : Fin 1 → PParabolic.Space n := fun _ => hi
  have hbox1 : ∀ j i, lo1 j i < hi1 j i := by
    intro j i
    exact hbox i
  have hfaces1 : ∀ i, Function.Injective (fun q : Fin 1 × Bool =>
      if q.2 then hi1 q.1 i else lo1 q.1 i) := by
    intro i x y hxy
    rcases x with ⟨xindex, xb⟩
    rcases y with ⟨yindex, yb⟩
    have hindex : xindex = yindex := Subsingleton.elim _ _
    subst yindex
    cases xb <;> cases yb
    · rfl
    · simp [lo1, hi1] at hxy
      have hlt := hbox i
      rw [hxy] at hlt
      exact False.elim (lt_irrefl _ hlt)
    · simp [lo1, hi1] at hxy
      have hlt := hbox i
      rw [hxy.symm] at hlt
      exact False.elim (lt_irrefl _ hlt)
    · rfl
  let E := PParabolic.Analysis.Comparison.spatialBox lo hi
  have hEunion : E = ⋃ j : Fin 1, PParabolic.Analysis.Comparison.spatialBox (lo1 j) (hi1 j) := by
    ext x
    change x ∈ PParabolic.Analysis.Comparison.spatialBox lo hi ↔
      x ∈ ⋃ j : Fin 1, PParabolic.Analysis.Comparison.spatialBox (lo1 j) (hi1 j)
    constructor
    · intro hx
      refine Set.mem_iUnion.mpr ⟨0, ?_⟩
      simpa [lo1, hi1] using hx
    · intro hx
      rcases Set.mem_iUnion.mp hx with ⟨j, hj⟩
      have hj0 : j = 0 := Subsingleton.elim _ _
      subst j
      simpa [lo1, hi1] using hj
  let B := PParabolic.Analysis.Comparison.comparisonBoundary lo hi a b
  have hBsubset : B ⊆ closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a b := by
    change (closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ {a}) ∪
        (frontier (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a b) ⊆ _
    apply Set.union_subset
    · exact Set.prod_mono subset_rfl
        (singleton_subset_iff.mpr ⟨le_rfl, hab.le⟩)
    · exact Set.prod_mono frontier_subset_closure subset_rfl
  have hvB : ContinuousOn v B := hvC.mono hBsubset
  let datum : {z : PParabolic.Space n × ℝ // z ∈ B} → ℝ := fun y => v y.1
  have hdatum : Continuous datum :=
    hvB.comp_continuous continuous_subtype_val (fun y => y.property)
  have hDD6 :=
    (PParabolic.Obstacle.Internal.Legacy.Resolutivity.Dirichlet.existsUnique_continuous_dirichlet_box_union
      hn p lo1 hi1 hbox1 hfaces1 E hEunion a b hab).1 datum hdatum
  rcases hDD6 with ⟨q, hqCont, hqWeak, hqTrace, hqUnique⟩
  refine ⟨q, ⟨hqCont, hqWeak, ?_⟩, hqUnique⟩
  intro z hz
  exact hqTrace z hz

/-- Assuming `hvC` gives continuity on the closed cylinder and `hv` makes `v` a weak subsolution,
each box contained in `D` has a unique continuous weak Dirichlet solution with boundary values
from `v`; it dominates `v` and yields the stated supersolution modification. -/
private theorem dc3_box_order_and_paste_geometry {n : ℕ} (_hn : 1 ≤ n) (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (a b : ℝ) (hab : a < b)
    (lo hi : PParabolic.Space n) (_hbox : ∀ i, lo i < hi i)
    (hQ : Set.Subset (PParabolic.Analysis.Comparison.spatialBox lo hi) D)
    (v : PParabolic.Space n × ℝ → ℝ)
    (hvC : ContinuousOn v (closure D ×ˢ Icc a b))
    (hv : PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a b) v)
     :
    ∃ q : PParabolic.Space n × ℝ → ℝ,
      ((ContinuousOn q
          (closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a b) ∧
        PParabolic.IsWeakSolution p
          (PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ Ioo a b) q ∧
        (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi a b, q z = v z)) ∧
      (let P := fun z : PParabolic.Space n × ℝ =>
        @ite ℝ (z.1 ∈ PParabolic.Analysis.Comparison.spatialBox lo hi ∧ z.2 ∈ Ioc a b)
          (Classical.propDecidable _) (max (v z) (q z)) (v z);
       PParabolic.IsWeakSupersolution p
         (PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ Ioo a b) q ∧
       (∀ z ∈ closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a b,
          v z ≤ q z) ∧
       ContinuousOn P (closure D ×ˢ Icc a b) ∧
       (∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b), P z = v z))) ∧
      (∀ q' : PParabolic.Space n × ℝ → ℝ,
        (ContinuousOn q' (closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a b) ∧
         PParabolic.IsWeakSolution p
           (PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ Ioo a b) q' ∧
         (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi a b, q' z = v z)) →
        ∀ z ∈ closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a b,
          q' z = q z) := by
  classical
  let E := PParabolic.Analysis.Comparison.spatialBox lo hi
  let B := PParabolic.Analysis.Comparison.comparisonBoundary lo hi a b
  have hclosure : closure E ⊆ closure D := closure_mono hQ
  have hvC' : ContinuousOn v (closure E ×ˢ Icc a b) :=
    hvC.mono (Set.prod_mono hclosure subset_rfl)
  obtain ⟨q, hqData, hqUnique⟩ :=
    dc3_landed_dd6_single_box _hn p lo hi _hbox a b hab v hvC'
  rcases hqData with ⟨hqCont, hqWeak, hqTrace⟩
  have hqData' :
      ContinuousOn q (closure E ×ˢ Icc a b) ∧
      PParabolic.IsWeakSolution p (E ×ˢ Ioo a b) q ∧
      (∀ z ∈ B, q z = v z) := by
    refine ⟨hqCont,hqWeak,?_⟩
    intro z hz
    exact hqTrace z hz
  have hqUnique := hqUnique
  have hEopen : IsOpen E := PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi
  have hEbounded : Bornology.IsBounded E :=
    (PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact lo hi).isBounded.subset subset_closure
  have hEsub : E ×ˢ Ioo a b ⊆ D ×ˢ Ioo a b := Set.prod_mono hQ subset_rfl
  have hvLocal : PParabolic.IsWeakSubsolution p (E ×ˢ Ioo a b) v :=
    (PParabolic.IsWeakSubsolution.Internal.mono_source (hu := hv) hEsub)
  have hboundary : ∀ z ∈ (closure E ×ˢ {a}) ∪ (frontier E ×ˢ Icc a b),
      v z ≤ q z := by
    intro z hz
    have hz' : z ∈ B := by simpa [B, E, PParabolic.Analysis.Comparison.comparisonBoundary] using hz
    exact le_of_eq (hqData'.2.2 z hz').symm
  obtain ⟨G, hG, hEq⟩ := hqData'.2.1.2
  have hqSuper : PParabolic.IsWeakSupersolution p (E ×ˢ Ioo a b) q := by
    refine ⟨hqData'.2.1.1, G, hG, ?_⟩
    intro φ _hφ
    exact ge_of_eq (hEq φ)
  have horder := PParabolic.Supersolutions.Internal.Comparison.perron_continuous_local_comparison
    p E hEopen hEbounded a b hab v q hvC' hqData'.1 hvLocal hqSuper hboundary
  have hgeometry := PParabolic.Equation.Internal.LocalEnergy.Weak.continuous_box_max_paste_geometry
    D hD a b lo hi hQ v q hvC hqData'.1 (fun z hz => (hqData'.2.2 z hz).le)
  refine ⟨q, ⟨⟨hqData', ⟨hqSuper, horder, hgeometry.1, hgeometry.2⟩⟩, ?_⟩⟩
  intro q' hq' z hz
  exact hqUnique q' hq'.1 hq'.2.1 hq'.2.2 z hz


private def dc3ClampSpace {n : ℕ} (lo hi x : PParabolic.Space n) : PParabolic.Space n :=
  fun i => max (lo i) (min (x i) (hi i))

private def dc3ClampTime (a b t : ℝ) : ℝ := max a (min t b)

private theorem dc3_clamp_mem_closure {n : ℕ} (lo hi x : PParabolic.Space n)
    (hbox : ∀ i, lo i < hi i) :
    dc3ClampSpace lo hi x ∈ closure (PParabolic.Analysis.Comparison.spatialBox lo hi) := by
  have hcoord (i : Fin n) : dc3ClampSpace lo hi x i ∈ Icc (lo i) (hi i) := by
    dsimp [dc3ClampSpace]
    exact ⟨le_max_left _ _, max_le (le_of_lt (hbox i)) (min_le_right _ _)⟩
  have hcoordCl (i : Fin n) :
      dc3ClampSpace lo hi x i ∈ closure (Ioo (lo i) (hi i)) := by
    rw [closure_Ioo (ne_of_lt (hbox i))]
    exact hcoord i
  apply (Metric.mem_closure_iff).2
  intro ε hε
  have hsmall : ∀ i : Fin n, ∃ y : ℝ,
      y ∈ Ioo (lo i) (hi i) ∧ dist (dc3ClampSpace lo hi x i) y < ε / 2 := by
    intro i
    exact (Metric.mem_closure_iff.mp (hcoordCl i)) (ε / 2) (half_pos hε)
  choose y hyBox hyDist using hsmall
  let z : PParabolic.Space n := y
  have hzBox : z ∈ PParabolic.Analysis.Comparison.spatialBox lo hi := by
    intro i
    exact hyBox i
  have hzDist : dist (dc3ClampSpace lo hi x) z < ε := by
    have hdistle : dist (dc3ClampSpace lo hi x) z ≤ ε / 2 :=
      (dist_pi_le_iff (by positivity)).2 (fun i => (hyDist i).le)
    linarith
  exact ⟨z, hzBox, hzDist⟩

private theorem dc3_closure_coordinates {n : ℕ} (lo hi : PParabolic.Space n)
    (x : PParabolic.Space n) (hx : x ∈ closure (PParabolic.Analysis.Comparison.spatialBox lo hi)) :
    ∀ i, x i ∈ Icc (lo i) (hi i) := by
  have hc : IsCompact (Set.pi univ (fun i : Fin n => Icc (lo i) (hi i))) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  have hsubset : closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ⊆
      Set.pi univ (fun i : Fin n => Icc (lo i) (hi i)) := by
    apply closure_minimal _ hc.isClosed
    intro y hy i _
    exact ⟨(hy i).1.le, (hy i).2.le⟩
  intro i
  exact (hsubset hx) i (mem_univ i)

private theorem dc3_clamp_eq_of_mem_closure {n : ℕ} (lo hi x : PParabolic.Space n)
    (hx : x ∈ closure (PParabolic.Analysis.Comparison.spatialBox lo hi)) :
    dc3ClampSpace lo hi x = x := by
  funext i
  have hiC := (dc3_closure_coordinates lo hi x hx i).2
  have hloC := (dc3_closure_coordinates lo hi x hx i).1
  simp [dc3ClampSpace, min_eq_left hiC, max_eq_right hloC]

private theorem dc3_clamp_time_mem (a b t : ℝ) (hab : a < b) :
    dc3ClampTime a b t ∈ Icc a b := by
  dsimp [dc3ClampTime]
  exact ⟨le_max_left _ _, max_le hab.le (min_le_right _ _)⟩

private theorem dc3_clamp_time_eq {a b t : ℝ} (ht : t ∈ Icc a b) :
    dc3ClampTime a b t = t := by
  simp [dc3ClampTime, min_eq_left ht.2, max_eq_right ht.1]

private theorem dc3_clamp_continuous {n : ℕ} (lo hi : PParabolic.Space n) (a b : ℝ) :
    Continuous (fun z : PParabolic.Space n × ℝ =>
      (dc3ClampSpace lo hi z.1, dc3ClampTime a b z.2)) := by
  have hs : Continuous (fun x : PParabolic.Space n => dc3ClampSpace lo hi x) := by
    apply continuous_pi
    intro i
    exact continuous_const.max ((continuous_apply i).min continuous_const)
  have ht : Continuous (fun t : ℝ => dc3ClampTime a b t) := by
    exact continuous_const.max (continuous_id.min continuous_const)
  exact Continuous.prodMk (hs.comp continuous_fst) (ht.comp continuous_snd)

private theorem dc3_weakSolutionOn_cylinder_add_const {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {a b : ℝ} {u : PParabolic.Space n × ℝ → ℝ}
    (hu : PParabolic.IsWeakSolution p (PParabolic.spaceTimeCylinder D a b) u)
    (c : ℝ) :
    PParabolic.IsWeakSolution p (PParabolic.spaceTimeCylinder D a b)
      (fun z => u z + c) := by
  open LocalEnergy.Weak in
  rcases hu with ⟨huB, G, hG, heq⟩
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b =
      (volume : Measure (PParabolic.Space n × ℝ)).restrict (PParabolic.spaceTimeCylinder D a b) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
    rfl
  have hlocal : PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p D a b u G := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hμ]
      exact huB.1
    · rw [hμ]
      exact hG.1
    · intro V hV hcV hVD α β haα hαβ hβb
      have hclosure : closure (PParabolic.spaceTimeCylinder V α β) = closure V ×ˢ Icc α β := by
        rw [PParabolic.spaceTimeCylinder, closure_prod_eq, closure_Ioo hαβ.ne]
      have hcompact : IsCompact (closure (PParabolic.spaceTimeCylinder V α β)) := by
        rw [hclosure]
        exact hcV.prod isCompact_Icc
      have hsubset : closure (PParabolic.spaceTimeCylinder V α β) ⊆ PParabolic.spaceTimeCylinder D a b := by
        rw [hclosure]
        rintro ⟨x, t⟩ ⟨hx, ht⟩
        exact ⟨hVD hx, ⟨haα.trans_le ht.1, ht.2.trans_lt hβb⟩⟩
      exact hG.2 V hV α β hαβ hcompact hsubset
  let hlocalSolution : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p D a b u G := {
    toHasLocalEnergy := hlocal
    equation := fun φ => by
      rw [hμ]
      exact heq φ
  }
  let hshift := (PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution.Internal.add_const (h := hlocalSolution) c)
  obtain ⟨hshiftB, hshiftG⟩ := hshift.toHasLocalEnergy.open_carriers
  refine ⟨hshiftB, G, hshiftG, ?_⟩
  intro φ
  rw [← hμ]
  exact hshift.equation φ

private theorem dc3_weakSolution_sub {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    (h : PParabolic.IsWeakSolution p U u) :
    PParabolic.IsWeakSubsolution p U u := by
  rcases h with ⟨hB, G, hG, heq⟩
  exact ⟨hB, G, hG, fun φ _ => le_of_eq (heq φ)⟩

private theorem dc3_weakSolution_super {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    (h : PParabolic.IsWeakSolution p U u) :
    PParabolic.IsWeakSupersolution p U u := by
  rcases h with ⟨hB, G, hG, heq⟩
  exact ⟨hB, G, hG, fun φ _ => ge_of_eq (heq φ)⟩

private theorem dc3_frozen_smooth_lower_family {n : ℕ}
    (D : Set (PParabolic.Space n)) (a b d : ℝ) (hab : a < b) (hbd : b < d)
    (lo hi : PParabolic.Space n) (hbox : ∀ i, lo i < hi i)
    (hQ : PParabolic.Analysis.Comparison.spatialBox lo hi ⊆ D)
    (v : PParabolic.Space n × ℝ → ℝ)
    (hvC : ContinuousOn v (closure D ×ˢ Icc a b)) :
    ∃ (e : ℕ → ℝ) (S F : ℕ → PParabolic.Space n × ℝ → ℝ),
      Antitone e ∧ Tendsto e atTop (nhds 0) ∧
      (∀ j, 0 < e j) ∧
      (∀ j, ContDiff ℝ ∞ (S j) ∧ ContDiff ℝ ∞ (F j) ∧
        ∀ z ∈ closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a d,
          |S j z - v (dc3ClampSpace lo hi z.1, dc3ClampTime a b z.2)| ≤ e j) ∧
      (∀ j z, F j z = S j z - e j) ∧
      (∀ j z, z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi a b → F j z ≤ v z) ∧
      (∀ j z, z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi a b → |F j z - v z| ≤ 2 * e j) ∧
      (∀ ε, 0 < ε → ∃ J, ∀ j, J ≤ j → ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi a b,
        |F j z - v z| < ε) := by
  classical
  let E := PParabolic.Analysis.Comparison.spatialBox lo hi
  let C0 := closure E ×ˢ Icc a b
  let C1 := closure E ×ˢ Icc a d
  let K := closure E ×ˢ Icc a d
  let clamp : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ := fun z =>
    (dc3ClampSpace lo hi z.1, dc3ClampTime a b z.2)
  let vtilde : PParabolic.Space n × ℝ → ℝ := fun z => v (clamp z)
  have hclampC : ∀ z, clamp z ∈ C0 := by
    intro z
    exact ⟨dc3_clamp_mem_closure lo hi z.1 hbox,
      dc3_clamp_time_mem a b z.2 hab⟩
  have hclosureD : closure E ⊆ closure D := closure_mono hQ
  have hvC0 : ContinuousOn v C0 := hvC.mono (Set.prod_mono hclosureD subset_rfl)
  have hclampCont := dc3_clamp_continuous lo hi a b
  have hvtildeOn : ContinuousOn vtilde univ := by
    change ContinuousOn (v ∘ clamp) univ
    exact hvC0.comp hclampCont.continuousOn (fun z _ => hclampC z)
  have hvtilde : Continuous vtilde := continuousOn_univ.mp hvtildeOn
  have hK : IsCompact K :=
    (PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact lo hi).prod (isCompact_Icc (a := a) (b := d))
  obtain ⟨χ, hχsmooth, hχcompact, _hχsupport, _hχ01, hχone⟩ :=
    PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hK isOpen_univ (fun _ _ => trivial)
  have hχeq (z : PParabolic.Space n × ℝ) (hz : z ∈ K) : χ z = 1 :=
    hχone.self_of_nhdsSet z hz
  let f : PParabolic.Space n × ℝ → ℝ := fun z => χ z * vtilde z
  have hf : Continuous f := hχsmooth.continuous.mul hvtilde
  have hfc : HasCompactSupport f := hχcompact.mul_right
  let e : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  have hepos (j : ℕ) : 0 < e j := by
    dsimp [e]
    positivity
  have heanti : Antitone e := by
    intro i j hij
    dsimp [e]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    have hijR : (i : ℝ) ≤ j := by exact_mod_cast hij
    nlinarith only [hijR]
  have hetend : Tendsto e atTop (nhds 0) := by
    simpa [e] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have happrox (j : ℕ) : ∃ g : PParabolic.Space n × ℝ → ℝ,
      ContDiff ℝ ∞ g ∧ ∀ z ∈ K, |g z - vtilde z| ≤ e j := by
    obtain ⟨g, hgCont, hg⟩ :=
      (hfc.uniformContinuous_of_continuous hf).exists_contDiff_dist_le (hepos j)
    refine ⟨g, hgCont, ?_⟩
    intro z hz
    have hgf : dist (g z) (f z) ≤ e j := by simpa [e] using (hg z).le
    have hχ : χ z = 1 := hχeq z hz
    have hfeq : f z = vtilde z := by simp [f, hχ]
    rw [hfeq] at hgf
    simpa [Real.dist_eq] using hgf
  let S : ℕ → PParabolic.Space n × ℝ → ℝ := fun j => Classical.choose (happrox j)
  have hS (j : ℕ) : ContDiff ℝ ∞ (S j) ∧
      ∀ z ∈ K, |S j z - vtilde z| ≤ e j := Classical.choose_spec (happrox j)
  let F : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z => S j z - e j
  have hFcont (j : ℕ) : ContDiff ℝ ∞ (F j) := by
    change ContDiff ℝ ∞ (S j - fun _ : PParabolic.Space n × ℝ => e j)
    exact (hS j).1.sub contDiff_const
  have hKboundary (z : PParabolic.Space n × ℝ)
      (hz : z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi a b) : z ∈ K := by
    have hB := hz
    change z ∈ (closure E ×ˢ {a}) ∪ (frontier E ×ˢ Icc a b) at hB
    rcases hB with hbot | hside
    · have hta : z.2 = a := by simpa using hbot.2
      change z.1 ∈ closure E ∧ z.2 ∈ Icc a d
      rw [hta]
      exact ⟨hbot.1, ⟨le_rfl, le_trans hab.le hbd.le⟩⟩
    · exact ⟨frontier_subset_closure hside.1, ⟨hside.2.1, le_trans hside.2.2 hbd.le⟩⟩
  have hK0boundary (z : PParabolic.Space n × ℝ)
      (hz : z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi a b) : z ∈ C0 := by
    have hB := hz
    change z ∈ (closure E ×ˢ {a}) ∪ (frontier E ×ˢ Icc a b) at hB
    rcases hB with hbot | hside
    · have hta : z.2 = a := by simpa using hbot.2
      change z.1 ∈ closure E ∧ z.2 ∈ Icc a b
      rw [hta]
      exact ⟨hbot.1, ⟨le_rfl, hab.le⟩⟩
    · exact ⟨frontier_subset_closure hside.1, hside.2⟩
  have hvtilde_boundary (z : PParabolic.Space n × ℝ)
      (hz : z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi a b) : vtilde z = v z := by
    have hzK := hK0boundary z hz
    have hspace := dc3_clamp_eq_of_mem_closure lo hi z.1 hzK.1
    have htime := dc3_clamp_time_eq hzK.2
    simp [vtilde, clamp, hspace, htime]
  have hFdiff (j : ℕ) (z : PParabolic.Space n × ℝ)
      (hz : z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi a b) :
      |F j z - v z| ≤ 2 * e j := by
    have hzK := hKboundary z hz
    have hErr := (hS j).2 z hzK
    rw [hvtilde_boundary z hz] at hErr
    dsimp [F]
    calc
      |(S j z - e j) - v z| = |(S j z - v z) - e j| := by congr 1; ring
      _ ≤ |S j z - v z| + |e j| := abs_sub _ _
      _ ≤ e j + e j := add_le_add hErr (le_of_eq (abs_of_pos (hepos j)))
      _ = 2 * e j := by ring
  refine ⟨e, S, F, heanti, hetend, hepos, ?_, ?_, ?_, hFdiff, ?_⟩
  · intro j
    refine ⟨(hS j).1, hFcont j, ?_⟩
    intro z hz
    have hErr := (hS j).2 z hz
    simpa [vtilde, clamp] using hErr
  · intro j z
    rfl
  · intro j z hz
    have hzK := hKboundary z hz
    have hErr := (hS j).2 z hzK
    rw [hvtilde_boundary z hz] at hErr
    have hupper := (abs_le.mp hErr).2
    dsimp [F]
    linarith
  · intro ε hε
    have hevent : ∀ᶠ j : ℕ in atTop, e j < ε / 2 :=
      hetend.eventually (Iio_mem_nhds (half_pos hε))
    obtain ⟨J, hJ⟩ := Filter.eventually_atTop.1 hevent
    refine ⟨J, ?_⟩
    intro j hj z hz
    have hzK := hKboundary z hz
    have hErr := (hS j).2 z hzK
    rw [hvtilde_boundary z hz] at hErr
    have hAbs : |F j z - v z| ≤ 2 * e j := by
      dsimp [F]
      calc
        |(S j z - e j) - v z| = |(S j z - v z) - e j| := by congr 1; ring
        _ ≤ |S j z - v z| + |e j| := abs_sub _ _
        _ ≤ e j + e j := add_le_add hErr (le_of_eq (abs_of_pos (hepos j)))
        _ = 2 * e j := by ring
    have hsmall : e j < ε / 2 := hJ j hj
    linarith
/-- Assuming `hvC` gives continuity on the closed cylinder and `hv` makes `v` a weak subsolution,
the box solution has smooth lower-energy approximations with corresponding energy solutions and
gradients; their boundary solutions and pasted modifications converge to the stated limits. -/
private theorem dc3_approximate_solution {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (a b : ℝ) (hab : a < b)
    (lo hi : PParabolic.Space n) (hbox : ∀ i, lo i < hi i)
    (hQ : PParabolic.Analysis.Comparison.spatialBox lo hi ⊆ D)
    (v : PParabolic.Space n × ℝ → ℝ)
    (hvC : ContinuousOn v (closure D ×ˢ Icc a b))
    (hv : PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a b) v)
    
    
    
     :
    ∃ (d : ℝ), ∃ hbd : b < d,
    ∃ (Vext : PParabolic.Space n × ℝ → ℝ),
      (d = a + ((b-a)+1) ∧
       Continuous Vext ∧
       (∀ z ∈ closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a b,
          Vext z = v z) ∧
       (∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox lo hi), ∀ t ∈ Icc b d,
          Vext (x,t) = v (x,b)) ∧
       (∀ z ∈ closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a (a + ((b-a)+1)),
          Vext z = v (fun i => max (lo i) (min (z.1 i) (hi i)), max a (min z.2 b)))) ∧
    ∃ (q : PParabolic.Space n × ℝ → ℝ) (e : ℕ → ℝ) (S : ℕ → PParabolic.Space n × ℝ → ℝ)
      (F : ℕ → PParabolic.Existence.Replacement.SmoothLifting
        (PParabolic.Analysis.Comparison.spatialBox lo hi) a (a + ((b-a)+1)))
      (T : (j : ℕ) → PParabolic.BoxUnionEnergySolution p (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi)
        ((PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact lo hi).isBounded.subset subset_closure) (by linarith) (F j))
      (u : ℕ → PParabolic.Space n × ℝ → ℝ)
      (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (qj : ℕ → PParabolic.Space n × ℝ → ℝ),
      (ContinuousOn q (closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a b) ∧
        PParabolic.IsWeakSolution p
          (PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ Ioo a b) q ∧
        (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi a b, q z = v z)) ∧
      Antitone e ∧ Tendsto e atTop (nhds 0) ∧
      (∀ j, 0 < e j ∧ ContDiff ℝ ∞ (S j) ∧
        (∀ z ∈ closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a (a + ((b-a)+1)),
          |S j z - Vext z| ≤ e j) ∧
        (∀ z, (F j).toFun z = S j z - e j) ∧
        (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi a b, (F j).toFun z ≤ v z) ∧
        (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi a b,
          |(F j).toFun z - v z| ≤ 2 * e j)) ∧
      (∀ j, PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.Analysis.Comparison.spatialBox lo hi)
          a (a + ((b-a)+1)) (u j) (G j) ∧
        PParabolic.IsWeakSolution p
          (PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ Ioo a (a + ((b-a)+1))) (u j) ∧
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
        (PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ Ioo a (a + ((b-a)+1))) (u j) (G j) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + ((b-a)+1)),
          (fun x => (u j) (x, t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Analysis.Comparison.spatialBox lo hi)]
            (fun x => (T j).path.interior t x + (F j).toFun (x, t.val)) ∧
          (fun x => (G j) (x, t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Analysis.Comparison.spatialBox lo hi)]
            PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p (F j) (T j).correction t)) ∧
      (∀ j, ContinuousOn (qj j)
          (closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a b) ∧
        (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi a b, qj j z = (F j).toFun z) ∧
        (∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
            (PParabolic.Analysis.Comparison.spatialBox lo hi) a b, qj j z = u j z) ∧
        PParabolic.IsWeakSolution p
          (PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ Ioo a b) (qj j) ∧
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.Analysis.Comparison.spatialBox lo hi) a b (qj j) (G j) ∧
        (∀ z ∈ closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a b,
          |qj j z - q z| ≤ 2 * e j)) ∧
      (∀ ε, 0 < ε → ∃ J, ∀ j, J ≤ j → ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi a b,
        |(F j).toFun z - v z| < ε) := by
  classical
  let H : ℝ := (b-a)+1
  let d : ℝ := a + H
  have hH : 0 < H := by dsimp [H]; linarith
  have hbd : b < d := by dsimp [d,H]; linarith
  have hbH : b < a + H := by dsimp [H]; linarith
  let E := PParabolic.Analysis.Comparison.spatialBox lo hi
  let Vext : PParabolic.Space n × ℝ → ℝ := fun z =>
    v (dc3ClampSpace lo hi z.1, dc3ClampTime a b z.2)
  have hclamp : Continuous (fun z : PParabolic.Space n × ℝ =>
      (dc3ClampSpace lo hi z.1, dc3ClampTime a b z.2)) :=
    dc3_clamp_continuous lo hi a b
  have hclampImage (z : PParabolic.Space n × ℝ) :
      (dc3ClampSpace lo hi z.1, dc3ClampTime a b z.2) ∈ closure D ×ˢ Icc a b := by
    exact ⟨closure_mono hQ (dc3_clamp_mem_closure lo hi z.1 hbox),
      dc3_clamp_time_mem a b z.2 hab⟩
  have hVextCont : Continuous Vext := hvC.comp_continuous hclamp hclampImage
  have hVextOrig : ∀ z ∈ closure E ×ˢ Icc a b, Vext z = v z := by
    intro z hz
    rcases z with ⟨x,t⟩
    rcases hz with ⟨hx,ht⟩
    dsimp [Vext]
    rw [dc3_clamp_eq_of_mem_closure lo hi x hx,
      dc3_clamp_time_eq ht]
  have hVextFreeze : ∀ x ∈ closure E, ∀ t ∈ Icc b d, Vext (x,t) = v (x,b) := by
    intro x hx t ht
    dsimp [Vext]
    rw [dc3_clamp_eq_of_mem_closure lo hi x hx]
    simp [dc3ClampTime, min_eq_right ht.1, max_eq_right hab.le]
  have hVextFormula : ∀ z ∈ closure E ×ˢ Icc a (a + ((b-a)+1)),
      Vext z = v (dc3ClampSpace lo hi z.1, dc3ClampTime a b z.2) := by
    intro z hz
    rfl
  have hEopen : IsOpen E := PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi
  have hEbound : Bornology.IsBounded E :=
    (PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact lo hi).isBounded.subset subset_closure
  obtain ⟨q, hqdata, _hqunique⟩ :=
    dc3_box_order_and_paste_geometry hn p D hD a b hab lo hi hbox hQ v hvC hv
  let H' := a + H
  have hFamily := dc3_frozen_smooth_lower_family D a b H' hab hbH lo hi hbox hQ v hvC
  obtain ⟨e, S, Flow, heanti, hetend, hepos, hApprox, hFormula, hFle, hFdiff, hUniform⟩ := hFamily
  let F : ℕ → PParabolic.Existence.Replacement.SmoothLifting E a (a + H) := fun j =>
    { toFun := Flow j
      neighborhood := univ
      isOpen := isOpen_univ
      contains := fun _ _ => trivial
      smooth := (hApprox j).2.1.contDiffOn }
  have hDD1exists (j : ℕ) :
      ∃ T : PParabolic.BoxUnionEnergySolution p hEopen hEbound hH (F j),
        ∃ u : PParabolic.Space n × ℝ → ℝ, ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p E a (a + H) u G ∧
          PParabolic.IsWeakSolution p (E ×ˢ Ioo a (a + H)) u ∧
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (E ×ˢ Ioo a (a + H)) u G ∧
          (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H),
            (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure E]
              (fun x => T.path.interior t x +
                (F j).toFun (x,t.val)) ∧
            (fun x => G (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure E]
              PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p (F j) T.correction t) := by
    obtain ⟨W,hW,_hUniqueW⟩ :=
      PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dd1_lifted_evolution
        hn p hEopen hEbound hH (F j)
    obtain ⟨T,hTW,hData⟩ := hW
    obtain ⟨u,G,hEnergy,hWeak,hCoherent,hShare⟩ := hData
    exact ⟨T,u,G,hEnergy,hWeak,hCoherent,hShare⟩
  let T : (j : ℕ) → PParabolic.BoxUnionEnergySolution p hEopen hEbound hH (F j) :=
    fun j => Classical.choose (hDD1exists j)
  have hEnergyData (j : ℕ) : ∃ u : PParabolic.Space n × ℝ → ℝ, ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p E a (a + H) u G ∧
      PParabolic.IsWeakSolution p (E ×ˢ Ioo a (a + H)) u ∧
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (E ×ˢ Ioo a (a + H)) u G ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H),
        (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure E]
          (fun x => (T j).path.interior t x + (F j).toFun (x,t.val)) ∧
        (fun x => G (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure E]
          PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p (F j) (T j).correction t) :=
    Classical.choose_spec (hDD1exists j)
  let u : ℕ → PParabolic.Space n × ℝ → ℝ := fun j => Classical.choose (hEnergyData j)
  let G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun j =>
    Classical.choose (Classical.choose_spec (hEnergyData j))
  have hEnergyDataSpec (j : ℕ) :
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p E a (a + H) (u j) (G j) ∧
      PParabolic.IsWeakSolution p (E ×ˢ Ioo a (a + H)) (u j) ∧
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (E ×ˢ Ioo a (a + H)) (u j) (G j) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H),
        (fun x => (u j) (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure E]
          (fun x => (T j).path.interior t x + (F j).toFun (x,t.val)) ∧
        (fun x => (G j) (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure E]
          PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p (F j) (T j).correction t) :=
    Classical.choose_spec (Classical.choose_spec (hEnergyData j))
  have hDC32exists (j : ℕ) :
      ∃ u₀ : PParabolic.Space n × ℝ → ℝ, ∃ G₀ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      ∃ qj : PParabolic.Space n × ℝ → ℝ,
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p E a (a + H) u₀ G₀ ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H),
          (fun x => u₀ (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure E]
            (fun x => (T j).path.interior t x + (F j).toFun (x,t.val)) ∧
          (fun x => G₀ (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure E]
            PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p (F j) (T j).correction t) ∧
        PParabolic.IsWeakSolution p (E ×ˢ Ioo a b) qj ∧
        (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi a b, qj z = (F j).toFun z) ∧
        qj =ᵐ[volume.restrict (E ×ˢ Ioo a b)] u₀ ∧
        ContinuousOn qj (closure E ×ˢ Icc a b) ∧
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p E a b qj G₀ :=
    PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dc32_parent hn p lo hi hbox hab
      (δ := 1) (by norm_num) (F j) (T j)
  let u₀ : ℕ → PParabolic.Space n × ℝ → ℝ := fun j => Classical.choose (hDC32exists j)
  let G₀ : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun j =>
    Classical.choose (Classical.choose_spec (hDC32exists j))
  let qj : ℕ → PParabolic.Space n × ℝ → ℝ := fun j =>
    Classical.choose (Classical.choose_spec (Classical.choose_spec (hDC32exists j)))
  have hDC32Data (j : ℕ) :
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p E a (a + H) (u₀ j) (G₀ j) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H),
        (fun x => (u₀ j) (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure E]
          (fun x => (T j).path.interior t x + (F j).toFun (x,t.val)) ∧
        (fun x => (G₀ j) (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure E]
          PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p (F j) (T j).correction t) ∧
      PParabolic.IsWeakSolution p (E ×ˢ Ioo a b) (qj j) ∧
      (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi a b, (qj j) z = (F j).toFun z) ∧
      (qj j) =ᵐ[volume.restrict (E ×ˢ Ioo a b)] (u₀ j) ∧
      ContinuousOn (qj j) (closure E ×ˢ Icc a b) ∧
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p E a b (qj j) (G₀ j) :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hDC32exists j)))
  have hUSections (j : ℕ) :
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H),
        (fun x => (u₀ j) (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure E]
          (fun x => (u j) (x,t.val)) := by
    filter_upwards [(hDC32Data j).2.1, (hEnergyDataSpec j).2.2.2] with t hC hD
    exact hC.1.trans hD.1.symm
  have hGSections (j : ℕ) :
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H),
        (fun x => (G₀ j) (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure E]
          (fun x => (G j) (x,t.val)) := by
    filter_upwards [(hDC32Data j).2.1, (hEnergyDataSpec j).2.2.2] with t hC hD
    exact hC.2.trans hD.2.symm
  have hUAEFull (j : ℕ) :
      u₀ j =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure E a (a + H)] (u j) :=
    dc3_ae_cylinder_of_sections (u₀ j) (u j)
      ((PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff.mpr
        (hDC32Data j).1.value_memLp).aestronglyMeasurable)
      ((PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff.mpr
        (hEnergyDataSpec j).1.value_memLp).aestronglyMeasurable) (hUSections j)
  have hGAEFull (j : ℕ) :
      G₀ j =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure E a (a + H)] (G j) :=
    dc3_ae_cylinder_of_sections (G₀ j) (G j)
      ((PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff.mpr
        (hDC32Data j).1.gradient_memLp).aestronglyMeasurable)
      ((PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff.mpr
        (hEnergyDataSpec j).1.gradient_memLp).aestronglyMeasurable) (hGSections j)
  have hCylTimeSubset : Ioo a b ⊆ Ioo a (a + H) := by
    intro t ht
    exact ⟨ht.1,lt_trans ht.2 hbH⟩
  have hUAEshort (j : ℕ) :
      u₀ j =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure E a b] (u j) :=
    ae_mono (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono (Set.Subset.rfl) hCylTimeSubset) (hUAEFull j)
  have hGAEshort (j : ℕ) :
      G₀ j =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure E a b] (G j) :=
    ae_mono (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono (Set.Subset.rfl) hCylTimeSubset) (hGAEFull j)
  have hqjData (j : ℕ) :
      ContinuousOn (qj j) (closure E ×ˢ Icc a b) ∧
      (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi a b, qj j z = (F j).toFun z) ∧
      (∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure E a b, qj j z = (u j) z) ∧
      PParabolic.IsWeakSolution p (E ×ˢ Ioo a b) (qj j) ∧
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p E a b (qj j) (G j) := by
    rcases hDC32Data j with ⟨hEn₀,hSlices₀,hWeak₀,hBoundary₀,hAE₀,hCont₀,hEnQ₀⟩
    have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure E a b =
        (volume : Measure (PParabolic.Space n × ℝ)).restrict (E ×ˢ Ioo a b) := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict,
        ← Measure.volume_eq_prod]
    have hAE₀Cyl : (qj j) =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure E a b] (u₀ j) := by
      rw [hμ]
      exact hAE₀
    have hQAE : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure E a b,
        (qj j) z = (u j) z := by
      filter_upwards [hAE₀Cyl,hUAEshort j] with z hq h0
      exact hq.trans h0
    refine ⟨hCont₀,hBoundary₀,hQAE,hWeak₀,?_⟩
    exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := hEnQ₀) Filter.EventuallyEq.rfl (hGAEshort j))
  have hclose (j : ℕ) (z : PParabolic.Space n × ℝ)
      (hz : z ∈ closure E ×ˢ Icc a b) : |qj j z - q z| ≤ 2 * e j := by
    have hqjSub := dc3_weakSolution_sub (hqjData j).2.2.2.1
    have hqjSuper := dc3_weakSolution_super (hqjData j).2.2.2.1
    have hqShiftSuper := dc3_weakSolution_super
      (dc3_weakSolutionOn_cylinder_add_const hqdata.1.2.1 (2 * e j))
    have hqShiftSub := dc3_weakSolution_sub
      (dc3_weakSolutionOn_cylinder_add_const hqdata.1.2.1 (-2 * e j))
    have hqplusC : ContinuousOn (fun z => q z + 2 * e j) (closure E ×ˢ Icc a b) :=
      hqdata.1.1.add continuousOn_const
    have hqminusC : ContinuousOn (fun z => q z + (-2 * e j)) (closure E ×ˢ Icc a b) :=
      hqdata.1.1.add continuousOn_const
    have hup : ∀ y ∈ closure E ×ˢ Icc a b, qj j y ≤ q y + 2 * e j := by
      have horder := PParabolic.Supersolutions.Internal.Comparison.continuous_local_subsuper_order p E hEopen hEbound
        a b hab (qj j) (fun z => q z + 2 * e j) (hqjData j).1 hqplusC hqjSub hqShiftSuper
        (by
          intro y hy
          rw [(hqjData j).2.1 y hy, hqdata.1.2.2 y hy]
          have hd := hFdiff j y hy
          have hu := (abs_le.mp hd).2
          linarith)
      exact horder
    have hlow : ∀ y ∈ closure E ×ˢ Icc a b, q y + (-2 * e j) ≤ qj j y := by
      have horder := PParabolic.Supersolutions.Internal.Comparison.continuous_local_subsuper_order p E hEopen hEbound
        a b hab (fun z => q z + (-2 * e j)) (qj j) hqminusC (hqjData j).1 hqShiftSub hqjSuper
        (by
          intro y hy
          rw [hqdata.1.2.2 y hy, (hqjData j).2.1 y hy]
          have hd := hFdiff j y hy
          have hl := (abs_le.mp hd).1
          linarith)
      exact horder
    apply abs_le.mpr
    constructor
    · have := hlow z hz
      linarith
    · have := hup z hz
      linarith
  refine ⟨d, hbd, Vext, ⟨rfl, hVextCont, hVextOrig, hVextFreeze, hVextFormula⟩,
    q, e, S, F, T, u, G, qj, hqdata.1, heanti, hetend, ?_, ?_, ?_, ?_⟩
  · intro j
    refine ⟨hepos j, (hApprox j).1, ?_, ?_, ?_, ?_⟩
    · intro z hz
      have hh := (hApprox j).2.2 z hz
      dsimp [Vext, dc3ClampSpace, dc3ClampTime] at hh ⊢
      exact hh
    · intro z
      exact hFormula j z
    · exact hFle j
    · exact hFdiff j
  · intro j
    exact hEnergyDataSpec j
  · intro j
    exact ⟨(hqjData j).1, (hqjData j).2.1, (hqjData j).2.2.1,
      (hqjData j).2.2.2.1, (hqjData j).2.2.2.2, hclose j⟩
  · exact hUniform


/-- Assuming `hvC` gives continuity on the closed cylinder and `hv` makes `v` a weak subsolution,
the finite-union box solutions give bounded subsolution modifications that converge uniformly
on the closed cylinder to the corresponding modification. -/
private theorem dc3_paste_limit {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (N : ℕ)
    (loD hiD : Fin N → PParabolic.Space n)
    (hboxes : ∀ j i, loD j i < hiD j i)
    (hDsource : D = ⋃ j : Fin N, PParabolic.Analysis.Comparison.spatialBox (loD j) (hiD j))
    (a b : ℝ) (hab : a < b)
    (lo hi : PParabolic.Space n)
    (hQmember : ∃ j : Fin N, lo = loD j ∧ hi = hiD j)
    (v : PParabolic.Space n × ℝ → ℝ)
    (hvC : ContinuousOn v (closure D ×ˢ Icc a b))
    (hv : PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a b) v)
    
    
    
      :
    ∃ (d : ℝ), ∃ _hbd : b < d,
    ∃ (Vext : PParabolic.Space n × ℝ → ℝ),
      (Continuous Vext ∧
       (∀ z ∈ closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a b,
          Vext z = v z) ∧
       (∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox lo hi), ∀ t ∈ Icc b d,
          Vext (x,t) = v (x,b)) ∧
       (∀ z ∈ closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a (a + ((b-a)+1)),
          Vext z = v (fun i => max (lo i) (min (z.1 i) (hi i)), max a (min z.2 b)))) ∧
    ∃ (q : PParabolic.Space n × ℝ → ℝ) (e : ℕ → ℝ) (S : ℕ → PParabolic.Space n × ℝ → ℝ)
      (F : ℕ → PParabolic.Existence.Replacement.SmoothLifting
        (PParabolic.Analysis.Comparison.spatialBox lo hi) a (a + ((b-a)+1)))
      (T : (j : ℕ) → PParabolic.BoxUnionEnergySolution p (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi)
        ((PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact lo hi).isBounded.subset subset_closure) (by linarith) (F j))
      (u : ℕ → PParabolic.Space n × ℝ → ℝ)
      (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (qj : ℕ → PParabolic.Space n × ℝ → ℝ),
      (ContinuousOn q (closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a b) ∧
        PParabolic.IsWeakSolution p
          (PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ Ioo a b) q ∧
        (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi a b, q z = v z)) ∧
      Antitone e ∧ Tendsto e atTop (nhds 0) ∧
      (∀ j, 0 < e j ∧ ContDiff ℝ ∞ (S j) ∧
        (∀ z ∈ closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a (a + ((b-a)+1)),
          |S j z - Vext z| ≤ e j) ∧
        (∀ z, (F j).toFun z = S j z - e j) ∧
        (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi a b, (F j).toFun z ≤ v z) ∧
        (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi a b,
          |(F j).toFun z - v z| ≤ 2 * e j)) ∧
      (∀ j, PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.Analysis.Comparison.spatialBox lo hi)
          a (a + ((b-a)+1)) (u j) (G j) ∧
        PParabolic.IsWeakSolution p
          (PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ Ioo a (a + ((b-a)+1))) (u j) ∧
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
        (PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ Ioo a (a + ((b-a)+1))) (u j) (G j) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + ((b-a)+1)),
          (fun x => (u j) (x, t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Analysis.Comparison.spatialBox lo hi)]
            (fun x => (T j).path.interior t x + (F j).toFun (x, t.val)) ∧
          (fun x => (G j) (x, t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Analysis.Comparison.spatialBox lo hi)]
            PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p (F j) (T j).correction t)) ∧
      (∀ j, ContinuousOn (qj j)
          (closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a b) ∧
        (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi a b, qj j z = (F j).toFun z) ∧
        (∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
            (PParabolic.Analysis.Comparison.spatialBox lo hi) a b, qj j z = u j z) ∧
        PParabolic.IsWeakSolution p
          (PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ Ioo a b) (qj j) ∧
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.Analysis.Comparison.spatialBox lo hi) a b (qj j) (G j) ∧
        (∀ z ∈ closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a b,
          |qj j z - q z| ≤ 2 * e j)) ∧
      (∀ j z, z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi a b → qj j z ≤ v z) ∧
      (∀ ε, 0 < ε → ∃ J, ∀ j, J ≤ j → ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi a b,
        |(F j).toFun z - v z| < ε)
    ∧ (let Pj : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z =>
          @ite ℝ (z.1 ∈ PParabolic.Analysis.Comparison.spatialBox lo hi ∧ z.2 ∈ Ioc a b)
            (Classical.propDecidable _) (max (v z) (qj j z)) (v z)
       let P : PParabolic.Space n × ℝ → ℝ := fun z =>
          @ite ℝ (z.1 ∈ PParabolic.Analysis.Comparison.spatialBox lo hi ∧ z.2 ∈ Ioc a b)
            (Classical.propDecidable _) (max (v z) (q z)) (v z)
       (∀ j, ContinuousOn (Pj j) (closure D ×ˢ Icc a b) ∧
         PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a b) (Pj j) ∧
         (∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b), Pj j z = v z)) ∧
       (∃ M : ℝ, 0 ≤ M ∧
         ∀ j z, z ∈ closure D ×ˢ Icc a b → |Pj j z| ≤ M) ∧
       (∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ j, J ≤ j →
         ∀ z ∈ closure D ×ˢ Icc a b, |Pj j z - P z| < ε) ∧
       (∀ j z, |max (v z) (qj j z) - max (v z) (q z)| ≤
         |qj j z - q z|) ∧
       ContinuousOn P (closure D ×ˢ Icc a b) ∧
       PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a b) P ∧
       (∀ z ∈ PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ Ioc a b, P z = q z) ∧
       (∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b), P z = v z) ∧
       (∀ z ∈ D ×ˢ Ioo a b, v z ≤ P z) ∧
       (∀ z ∈ D ×ˢ {b}, v z ≤ P z) ∧
       (∀ x y z : ℝ, |max x z - max y z| ≤ |x - y|)) := by
  classical
  have hDopen : IsOpen D := by
    rw [hDsource]
    exact isOpen_iUnion (fun j => PParabolic.Equation.Internal.Comparison.spatialBox_isOpen (loD j) (hiD j))
  have hKunion : IsCompact (⋃ j : Fin N,
      closure (PParabolic.Analysis.Comparison.spatialBox (loD j) (hiD j))) := by
    apply isCompact_iUnion
    intro j
    exact PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact (loD j) (hiD j)
  have hDsub : D ⊆ ⋃ j : Fin N,
      closure (PParabolic.Analysis.Comparison.spatialBox (loD j) (hiD j)) := by
    rw [hDsource]
    intro x hx
    rcases Set.mem_iUnion.mp hx with ⟨j,hj⟩
    exact Set.mem_iUnion.mpr ⟨j,subset_closure hj⟩
  have hDclosure : IsCompact (closure D) :=
    hKunion.of_isClosed_subset isClosed_closure (closure_minimal hDsub hKunion.isClosed)
  have hUopen : IsOpen (D ×ˢ Ioo a b) := hDopen.prod isOpen_Ioo
  have hK : IsCompact (closure D ×ˢ Icc a b) := hDclosure.prod isCompact_Icc
  let E := PParabolic.Analysis.Comparison.spatialBox lo hi
  obtain ⟨jQ,hloQ,hhiQ⟩ := hQmember
  have hbox : ∀ i, lo i < hi i := by
    intro i
    rw [hloQ,hhiQ]
    exact hboxes jQ i
  have hQ : E ⊆ D := by
    rw [hDsource]
    intro x hx
    refine Set.mem_iUnion.mpr ⟨jQ,?_⟩
    change x ∈ PParabolic.Analysis.Comparison.spatialBox lo hi at hx
    rw [hloQ,hhiQ] at hx
    exact hx
  obtain ⟨qGeo,hGeom,hUnique⟩ :=
    dc3_box_order_and_paste_geometry hn p D hDopen a b hab lo hi hbox hQ v hvC hv
  obtain ⟨d,hbd,Vext,hVext,q,e,S,F,T,u,G,qj,hqData,heanti,hetend,hSmooth,hEnergy,hqjData,hUniform⟩ :=
    dc3_approximate_solution hn p D hDopen a b hab lo hi hbox hQ v hvC hv
  have hEcl : closure E ⊆ closure D := closure_mono hQ
  have hEfront : frontier E ⊆ closure D := fun x hx => hEcl (frontier_subset_closure hx)
  have hvCq : ContinuousOn v (closure E ×ˢ Icc a b) :=
    hvC.mono (Set.prod_mono hEcl subset_rfl)
  obtain ⟨q₀, _hq₀Data, hq₀Unique⟩ :=
    dc3_landed_dd6_single_box hn p lo hi hbox a b hab v hvCq
  have hUniqueDD6 := hq₀Unique
  have hqEqOn : ∀ z ∈ closure E ×ˢ Icc a b, q z = qGeo z := by
    intro z hz
    exact (hUniqueDD6 q hqData.1 hqData.2.1 hqData.2.2 z hz).trans
      (hUniqueDD6 qGeo hGeom.1.1 hGeom.1.2.1 hGeom.1.2.2 z hz).symm
  have hOrder : ∀ z ∈ closure E ×ˢ Icc a b, v z ≤ q z := by
    intro z hz
    rw [hqEqOn z hz]
    exact hGeom.2.2.1 z hz
  have hQcompact : IsCompact (closure E ×ˢ Icc a b) :=
    (PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact lo hi).prod isCompact_Icc
  obtain ⟨Mv,hMv⟩ := hK.exists_bound_of_continuousOn hvC
  obtain ⟨Mq,hMq⟩ := hQcompact.exists_bound_of_continuousOn hqData.1
  have hvAbs : ∀ z ∈ closure D ×ˢ Icc a b, |v z| ≤ Mv := by
    intro z hz
    simpa only [Real.norm_eq_abs] using hMv z hz
  have hqAbs : ∀ z ∈ closure E ×ˢ Icc a b, |q z| ≤ Mq := by
    intro z hz
    simpa only [Real.norm_eq_abs] using hMq z hz
  let Pj : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z =>
    @ite ℝ (z.1 ∈ E ∧ z.2 ∈ Ioc a b) (Classical.propDecidable _)
      (max (v z) (qj j z)) (v z)
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    @ite ℝ (z.1 ∈ E ∧ z.2 ∈ Ioc a b) (Classical.propDecidable _)
      (max (v z) (q z)) (v z)
  have hMaxLip (j : ℕ) (z : PParabolic.Space n × ℝ) :
      |max (v z) (qj j z) - max (v z) (q z)| ≤ |qj j z - q z| := by
    have habs₁ : qj j z - q z ≤ |qj j z - q z| := le_abs_self _
    have habs₂ : q z - qj j z ≤ |qj j z - q z| := by
      have := neg_le_abs (qj j z - q z)
      linarith
    have h₁ : max (v z) (qj j z) ≤ max (v z) (q z) + |qj j z-q z| := by
      apply max_le
      · exact le_trans (le_max_left _ _) (le_add_of_nonneg_right (abs_nonneg _))
      · calc
          qj j z ≤ q z + |qj j z-q z| := by linarith
          _ ≤ max (v z) (q z) + |qj j z-q z| :=
            by linarith [le_max_right (v z) (q z), habs₁]
    have h₂ : max (v z) (q z) ≤ max (v z) (qj j z) + |qj j z-q z| := by
      apply max_le
      · exact le_trans (le_max_left _ _) (le_add_of_nonneg_right (abs_nonneg _))
      · calc
          q z ≤ qj j z + |qj j z-q z| := by linarith
          _ ≤ max (v z) (qj j z) + |qj j z-q z| :=
            by linarith [le_max_right (v z) (qj j z), habs₂]
    apply abs_le.mpr
    constructor <;> linarith
  have hPointClose (j : ℕ) (z : PParabolic.Space n × ℝ)
      (hz : z ∈ closure D ×ˢ Icc a b) : |Pj j z - P z| ≤ 2 * e j := by
    by_cases ha : z.1 ∈ E ∧ z.2 ∈ Ioc a b
    · have hzQ : z ∈ closure E ×ˢ Icc a b :=
        ⟨subset_closure ha.1,hz.2⟩
      have hc := (hqjData j).2.2.2.2.2 z hzQ
      simpa only [Pj,P,if_pos ha] using le_trans (hMaxLip j z) hc
    · simp only [Pj,P,if_neg ha, sub_self, abs_zero]
      have he_nonneg : 0 ≤ e j := (hSmooth j).1.le
      nlinarith
  have hPjWeak (j : ℕ) :
      ContinuousOn (Pj j) (closure D ×ˢ Icc a b) ∧
      PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a b) (Pj j) ∧
      (∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b), Pj j z = v z) := by
    have hbd : ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi a b, qj j z ≤ v z := by
      intro z hz
      calc
        qj j z = (F j).toFun z := (hqjData j).2.1 z hz
        _ ≤ v z := (hSmooth j).2.2.2.2.1 z hz
    have hPaste := PParabolic.Equation.Internal.LocalEnergy.Weak.continuous_weak_subsolution_box_paste
      p D hDopen a b hab lo hi hbox hQ v (qj j) (G j) hvC (hqjData j).1 hv
      (by
        change PParabolic.IsWeakSolution p (E ×ˢ Ioo a b) (qj j)
        exact (hqjData j).2.2.2.1)
      (hqjData j).2.2.2.2.1 hbd
    simpa only [Pj,E] using hPaste
  have hPointBound (j : ℕ) (z : PParabolic.Space n × ℝ)
      (hz : z ∈ closure D ×ˢ Icc a b) : |Pj j z| ≤ max 0 (max Mv (Mq + 2 * e 0)) := by
    let M := max 0 (max Mv (Mq + 2 * e 0))
    have hvb := hvAbs z hz
    by_cases ha : z.1 ∈ E ∧ z.2 ∈ Ioc a b
    · have hzQ : z ∈ closure E ×ˢ Icc a b := ⟨subset_closure ha.1,hz.2⟩
      have hqjb : |qj j z| ≤ Mq + 2 * e 0 := by
        calc
          |qj j z| = |(qj j z - q z) + q z| := by congr 1; ring
          _ ≤ |qj j z-q z| + |q z| := by
            have hupper : (qj j z-q z)+q z ≤ |qj j z-q z|+|q z| :=
              add_le_add (le_abs_self _) (le_abs_self _)
            have hlower : -(|qj j z-q z|+|q z|) ≤ (qj j z-q z)+q z := by
              have h₁ : -|qj j z-q z| ≤ qj j z-q z := neg_abs_le _
              have h₂ : -|q z| ≤ q z := neg_abs_le _
              linarith
            exact abs_le.mpr ⟨hlower,hupper⟩
          _ ≤ 2 * e j + Mq := add_le_add ((hqjData j).2.2.2.2.2 z hzQ) (hqAbs z hzQ)
          _ ≤ 2 * e 0 + Mq := by
            have htwo : 2 * e j ≤ 2 * e 0 :=
              mul_le_mul_of_nonneg_left (heanti (Nat.zero_le j)) (by norm_num)
            linarith
          _ = Mq + 2 * e 0 := by ring
      have hMtop : max (v z) (qj j z) ≤ M := by
        apply max_le
        · exact le_trans (abs_le.mp hvb).2
            (le_trans (le_max_left Mv (Mq + 2 * e 0)) (le_max_right 0 (max Mv (Mq + 2 * e 0))))
        · exact le_trans (abs_le.mp hqjb).2
            (le_trans (le_max_right Mv (Mq + 2 * e 0)) (le_max_right 0 (max Mv (Mq + 2 * e 0))))
      have hMvM : Mv ≤ M := le_trans (le_max_left Mv (Mq + 2 * e 0))
        (le_max_right 0 (max Mv (Mq + 2 * e 0)))
      have hMbot : -M ≤ max (v z) (qj j z) := by
        have hlow : -M ≤ v z := by linarith [abs_le.mp hvb]
        exact le_trans hlow (le_max_left _ _)
      simp only [Pj,if_pos ha]
      exact abs_le.mpr ⟨hMbot,hMtop⟩
    · have hMvM : Mv ≤ M := le_trans (le_max_left Mv (Mq + 2 * e 0)) (le_max_right 0 _)
      simp only [Pj,if_neg ha]
      exact le_trans hvb hMvM
  let M := max 0 (max Mv (Mq + 2 * e 0))
  have hM : 0 ≤ M := le_max_left _ _
  have hBoundAE : ∀ j, ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo a b), |Pj j z| ≤ M := by
    intro j
    filter_upwards [ae_restrict_mem hUopen.measurableSet] with z hz
    exact hPointBound j z ⟨subset_closure hz.1,hz.2.1.le,hz.2.2.le⟩
  have hqjBoundaryOrder : ∀ j z,
      z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi a b → qj j z ≤ v z := by
    intro j z hz
    calc
      qj j z = (F j).toFun z := (hqjData j).2.1 z hz
      _ ≤ v z := (hSmooth j).2.2.2.2.1 z hz
  have hUniformP : ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ j, J ≤ j →
      ∀ z ∈ closure D ×ˢ Icc a b, |Pj j z - P z| < ε := by
    intro ε hε
    have hEv := hetend.eventually (Iio_mem_nhds (half_pos hε))
    obtain ⟨J,hJ⟩ := Filter.eventually_atTop.1 hEv
    refine ⟨J,?_⟩
    intro j hj z hz
    have hs : e j < ε / 2 := hJ j hj
    exact lt_of_le_of_lt (hPointClose j z hz) (by linarith)
  have hpeq : P = fun z =>
      @ite ℝ (z.1 ∈ E ∧ z.2 ∈ Ioc a b) (Classical.propDecidable _)
        (max (v z) (qGeo z)) (v z) := by
    funext z
    by_cases ha : z.1 ∈ E ∧ z.2 ∈ Ioc a b
    · simp only [P,if_pos ha]
      have hzK : z ∈ closure E ×ˢ Icc a b :=
        ⟨subset_closure ha.1, le_of_lt ha.2.1, ha.2.2⟩
      rw [hqEqOn z hzK]
    · simp only [P,if_neg ha]
  have hPcont : ContinuousOn P (closure D ×ˢ Icc a b) := by
    exact hpeq ▸ hGeom.2.2.2.1
  have hPboundary : ∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b), P z = v z := by
    intro z hz
    rw [hpeq]
    exact hGeom.2.2.2.2 z hz
  have hPorder : ∀ z, v z ≤ P z := by
    intro z
    by_cases ha : z.1 ∈ E ∧ z.2 ∈ Ioc a b
    · simp only [P,if_pos ha]
      exact le_max_left _ _
    · simp only [P,if_neg ha]
      exact le_rfl
  have hPweak : PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a b) P := by
    have hlimAE : ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo a b),
        Tendsto (fun j => Pj j z) atTop (𝓝 (P z)) := by
      filter_upwards [ae_restrict_mem hUopen.measurableSet] with z hz
      have hzK : z ∈ closure D ×ˢ Icc a b :=
        ⟨subset_closure hz.1,⟨hz.2.1.le,hz.2.2.le⟩⟩
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      obtain ⟨J,hJ⟩ := hUniformP ε hε
      filter_upwards [Filter.eventually_atTop.2 ⟨J,fun j hj => hj⟩] with j hj
      simpa only [Real.dist_eq] using hJ j hj z hzK
    exact PParabolic.Dirichlet.Internal.LocalEnergy.Weak.bounded_subsolution_limit_general
      hn p (D ×ˢ Ioo a b) hUopen M hM Pj P (fun j => (hPjWeak j).2.1) hBoundAE hlimAE
  have hBranch : ∀ z ∈ E ×ˢ Ioc a b, P z = q z := by
    intro z hz
    have hqO := hOrder z ⟨subset_closure hz.1,⟨hz.2.1.le,hz.2.2⟩⟩
    have ha : z.1 ∈ E ∧ z.2 ∈ Ioc a b := hz
    simp only [P,if_pos ha]
    exact max_eq_right hqO
  refine ⟨d,hbd,Vext,hVext.2,q,e,S,F,T,u,G,qj,hqData,heanti,hetend,hSmooth,hEnergy,
    hqjData,hqjBoundaryOrder,hUniform,?_⟩
  refine ⟨?_,⟨M,hM,hPointBound⟩,hUniformP,hMaxLip,hPcont,hPweak,hBranch,hPboundary,?_,?_,
    dc3_max_first_argument_lipschitz⟩
  · intro j
    exact hPjWeak j
  · intro z hz
    exact hPorder z
  · intro z hz
    exact hPorder z


/-- Assuming `hvC` gives continuity on the closed cylinder and `hv` makes `v` a weak subsolution,
a selected box in the finite union has a unique continuous weak Dirichlet solution with boundary
values from `v`; taking its maximum with `v` gives the stated continuous subsolution modification.
-/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dc3_box_modification {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (N : ℕ)
    (loD hiD : Fin N → PParabolic.Space n)
    (hboxes : ∀ j i, loD j i < hiD j i)
    (hDsource : D = ⋃ j : Fin N, PParabolic.Analysis.Comparison.spatialBox (loD j) (hiD j))
    (a b : ℝ) (hab : a < b)
    (lo hi : PParabolic.Space n)
    (hQmember : ∃ j : Fin N, lo = loD j ∧ hi = hiD j)
    (v : PParabolic.Space n × ℝ → ℝ)
    (hvC : ContinuousOn v (closure D ×ˢ Icc a b))
    (hv : PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a b) v)
    
    
    
     
 :
    ∃ q : PParabolic.Space n × ℝ → ℝ,
      (ContinuousOn q (closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a b) ∧
       PParabolic.IsWeakSolution p (PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ Ioo a b) q ∧
       (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi a b, q z = v z)) ∧
      (∀ q',
        (ContinuousOn q' (closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a b) ∧
         PParabolic.IsWeakSolution p (PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ Ioo a b) q' ∧
         (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi a b, q' z = v z)) →
      ∀ z ∈ closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a b, q' z = q z) ∧
      (let Pv : PParabolic.Space n × ℝ → ℝ := fun z =>
        @ite ℝ (z.1 ∈ PParabolic.Analysis.Comparison.spatialBox lo hi ∧ z.2 ∈ Ioc a b)
          (Classical.propDecidable _) (q z) (v z)
       ContinuousOn Pv (closure D ×ˢ Icc a b) ∧
       PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a b) Pv ∧
       (∀ z ∈ D ×ˢ Ioo a b, v z ≤ Pv z) ∧
       (∀ z ∈ D ×ˢ {b}, v z ≤ Pv z) ∧
       (∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b), Pv z = v z)) := by
  classical
  have hDopen : IsOpen D := by
    rw [hDsource]
    exact isOpen_iUnion (fun j => PParabolic.Equation.Internal.Comparison.spatialBox_isOpen (loD j) (hiD j))
  have hQmemberSaved := hQmember
  obtain ⟨jQ,hloQ,hhiQ⟩ := hQmember
  have hbox : ∀ i, lo i < hi i := by
    intro i
    rw [hloQ,hhiQ]
    exact hboxes jQ i
  have hQ : PParabolic.Analysis.Comparison.spatialBox lo hi ⊆ D := by
    rw [hDsource]
    intro x hx
    refine Set.mem_iUnion.mpr ⟨jQ,?_⟩
    rw [hloQ,hhiQ] at hx
    exact hx
  obtain ⟨d,_hbd,_Vext,_hVext,q,e,S,F,T,u,G,qj,hqData,heanti,hetend,hSmooth,hEnergy,
    hqjData,_hqjBoundaryOrder,hUniform,hPaste⟩ :=
    Wiener.Resolutivity.Dirichlet.dc3_paste_limit hn p D N loD hiD hboxes hDsource a b hab lo hi hQmemberSaved v hvC hv
  have hEcl : closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ⊆ closure D := closure_mono hQ
  have hEfront : frontier (PParabolic.Analysis.Comparison.spatialBox lo hi) ⊆ closure D :=
    fun x hx => hEcl (frontier_subset_closure hx)
  have hvCq : ContinuousOn v
      (closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a b) :=
    hvC.mono (Set.prod_mono hEcl subset_rfl)
  obtain ⟨q₀, _hq₀Data, hq₀Unique⟩ :=
    Wiener.Resolutivity.Dirichlet.dc3_landed_dd6_single_box hn p lo hi hbox a b hab v hvCq
  have hUnique := hq₀Unique
  have hUniqueQ : ∀ q',
      (ContinuousOn q' (closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a b) ∧
       PParabolic.IsWeakSolution p (PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ Ioo a b) q' ∧
       (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi a b, q' z = v z)) →
      ∀ z ∈ closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a b, q' z = q z := by
    intro q' hq' z hz
    exact (hUnique q' hq'.1 hq'.2.1 hq'.2.2 z hz).trans
      (hUnique q hqData.1 hqData.2.1 hqData.2.2 z hz).symm
  let Pmax : PParabolic.Space n × ℝ → ℝ := fun z =>
    @ite ℝ (z.1 ∈ PParabolic.Analysis.Comparison.spatialBox lo hi ∧ z.2 ∈ Ioc a b)
      (Classical.propDecidable _) (max (v z) (q z)) (v z)
  let Pv : PParabolic.Space n × ℝ → ℝ := fun z =>
    @ite ℝ (z.1 ∈ PParabolic.Analysis.Comparison.spatialBox lo hi ∧ z.2 ∈ Ioc a b)
      (Classical.propDecidable _) (q z) (v z)
  rcases hPaste with ⟨hPj, hMexists, hUniformP, hMaxLip, hPcont, hPweak,
    hBranch, hPboundary, hPorder, hPtopPair⟩
  have hpeq : Pmax = Pv := by
    funext z
    by_cases ha : z.1 ∈ PParabolic.Analysis.Comparison.spatialBox lo hi ∧ z.2 ∈ Ioc a b
    · simp only [Pmax,Pv,if_pos ha]
      simpa only [if_pos ha] using hBranch z ha
    · simp only [Pmax,Pv,if_neg ha]
  have hPvC : ContinuousOn Pv (closure D ×ˢ Icc a b) := hpeq ▸ hPcont
  have hPvWeak : PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a b) Pv := hpeq ▸ hPweak
  have hPvBd : ∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b), Pv z = v z := by
    intro z hz
    rw [← hpeq]
    exact hPboundary z hz
  have hPvOrder : ∀ z ∈ D ×ˢ Ioo a b, v z ≤ Pv z := by
    intro z hz
    exact hpeq ▸ hPorder z hz
  have hPvTop : ∀ z ∈ D ×ˢ {b}, v z ≤ Pv z := by
    intro z hz
    exact hpeq ▸ hPtopPair.1 z hz
  refine ⟨q,hqData,hUniqueQ,?_⟩
  exact ⟨hPvC,hPvWeak,hPvOrder,hPvTop,hPvBd⟩

end Wiener.Resolutivity.Dirichlet
