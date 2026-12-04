/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.LipschitzCylinder.ContinuousDirichlet.SubsolutionPoissonApproximants
public import PParabolic.Dirichlet.LipschitzCylinder.ContinuousDirichlet.SubsolutionPoissonModification
public import PParabolic.Dirichlet.LipschitzCylinder.ContinuousDirichlet.SmoothSingle
public import PParabolic.Dirichlet.LipschitzCylinder.ContinuousDirichlet.Approximation
public import PParabolic.Dirichlet.LipschitzCylinder.ContinuousDirichlet.SmoothFamily
public import PParabolic.Dirichlet.LipschitzCylinder.ContinuousDirichlet.BoundaryLimit
public import PParabolic.Supersolutions.Comparison.ContinuousLocalComparison
public import PParabolic.Dirichlet.LipschitzCylinder.ContinuousDirichlet.PointwiseContraction
public import PParabolic.Equation.Weak.ContinuousSubsolutionMaximum
public import PParabolic.Dirichlet.BoxUnion.Geometry.FiniteBoxUnionLipschitz
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open Wiener.Replacement Wiener.Evolution
open scoped Topology ENNReal ContDiff
namespace Wiener.Comparison

private theorem weakSolutionOn_mono_source_cmp2 {n : ℕ} (p : PParabolic.Exponent)
    {U V : Set (PParabolic.Space n × ℝ)} (hVU : V ⊆ U)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsWeakSolution p U u) :
    PParabolic.IsWeakSolution p V u := by
  rcases hu with ⟨hLocal, G, hG, hEquation⟩
  refine ⟨?_, G, ?_, ?_⟩
  · change AEStronglyMeasurable u (volume.restrict V) ∧ _
    refine ⟨hLocal.1.mono_measure (Measure.restrict_mono hVU le_rfl), ?_⟩
    intro D hD a b hab hcompact hsub
    exact hLocal.2 D hD a b hab hcompact (hsub.trans hVU)
  · change AEStronglyMeasurable G (volume.restrict V) ∧ _
    refine ⟨hG.1.mono_measure (Measure.restrict_mono hVU le_rfl), ?_⟩
    intro D hD a b hab hcompact hsub
    exact hG.2 D hD a b hab hcompact (hsub.trans hVU)
  · intro φ
    let ψ : PParabolic.Analysis.smoothTestSubmodule U :=
      ⟨φ, φ.property.1, φ.property.2.1, φ.property.2.2.trans hVU⟩
    calc
      (∫ y in V, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ y) =
          ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ y := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro y hy
        exact PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
          p u G φ (fun hφ => hy (φ.property.2.2 hφ))
      _ = ∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ y := by
        symm
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro y hy
        exact PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
          p u G φ (fun hφ => hy (hVU (φ.property.2.2 hφ)))
      _ = 0 := hEquation ψ

private theorem pval_gt_two_n_over_n_plus_two_cmp2 {n : ℕ} (hn : 2 ≤ n)
    {p : PParabolic.Exponent} (hp : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val) :
    2 * (n : ℝ) / ((n : ℝ) + 2) < p.val := by
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hfrac : 2 * (n : ℝ) / ((n : ℝ) + 2) <
      2 * (n : ℝ) / ((n : ℝ) + 1) := by
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
    nlinarith
  exact hfrac.trans hp

private theorem old_enlarged_time_cmp2 {a b δ : ℝ}
    (hab : a < b) (hδ : 0 < δ) : a < b + δ := by
  linarith

private theorem spatialBox_isConnected_cmp2 {n : ℕ} (lo hi : PParabolic.Space n)
    (hbox : ∀ i, lo i < hi i) : IsConnected (PParabolic.Analysis.Comparison.spatialBox lo hi) := by
  let E : Set (PParabolic.Space n) := PParabolic.Analysis.Comparison.spatialBox lo hi
  have hconv : Convex ℝ E := by
    intro x hx y hy r s hr hs hrs
    change ∀ i, lo i < (r • x + s • y) i ∧ (r • x + s • y) i < hi i
    intro i
    change lo i < r * x i + s * y i ∧ r * x i + s * y i < hi i
    have hxl := (hx i).1
    have hyl := (hy i).1
    have hxu := (hx i).2
    have hyu := (hy i).2
    have hlow : 0 < r * (x i-lo i) + s * (y i-lo i) := by
      by_cases hr0 : r = 0
      · subst r
        have hs1 : s = 1 := by linarith
        simp [hs1]
        exact hyl
      · have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
        exact add_pos_of_pos_of_nonneg
          (mul_pos hrpos (sub_pos.mpr hxl))
          (mul_nonneg hs (le_of_lt (sub_pos.mpr hyl)))
    have hupp : 0 < r * (hi i-x i) + s * (hi i-y i) := by
      by_cases hr0 : r = 0
      · subst r
        have hs1 : s = 1 := by linarith
        simp [hs1]
        exact hyu
      · have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
        exact add_pos_of_pos_of_nonneg
          (mul_pos hrpos (sub_pos.mpr hxu))
          (mul_nonneg hs (le_of_lt (sub_pos.mpr hyu)))
    constructor
    · have heq : r*x i+s*y i =
          lo i+(r*(x i-lo i)+s*(y i-lo i)) := by
        calc
          r*x i+s*y i = (r+s)*lo i+(r*(x i-lo i)+s*(y i-lo i)) := by ring
          _ = lo i+(r*(x i-lo i)+s*(y i-lo i)) := by rw [hrs]; ring
      rw [heq]
      linarith
    · have heq : hi i =
          r*x i+s*y i+(r*(hi i-x i)+s*(hi i-y i)) := by
        calc
          hi i = (r+s)*hi i := by rw [hrs]; ring
          _ = r*x i+s*y i+(r*(hi i-x i)+s*(hi i-y i)) := by ring
      rw [heq]
      linarith
  have hne : E.Nonempty := by
    refine ⟨fun i => (lo i + hi i) / 2, ?_⟩
    intro i
    constructor <;> linarith [hbox i]
  exact hconv.isConnected hne

private theorem spatialBox_lipschitz_cmp2 {n : ℕ} (hn : 2 ≤ n)
    (lo hi : PParabolic.Space n) (hbox : ∀ i, lo i < hi i) :
    PParabolic.Analysis.HasLipschitzBoundary (PParabolic.Analysis.Comparison.spatialBox lo hi) := by
  classical
  have hfaces : ∀ i, Function.Injective (fun q : Fin 1 × Bool =>
      if q.2 then hi i else lo i) := by
    intro i ⟨j, e⟩ ⟨k, f⟩ heq
    have hj : j = 0 := Fin.eq_zero j
    have hk : k = 0 := Fin.eq_zero k
    subst j
    subst k
    cases e <;> cases f <;> simp_all [ne_of_lt (hbox i), ne_of_gt (hbox i)]
  have hcharts := PParabolic.Dirichlet.Internal.Comparison.distinct_box_union_lipschitz_boundary hn
    (fun _ : Fin 1 => lo) (fun _ : Fin 1 => hi) (fun _ i => hbox i) hfaces
  simpa only [iUnion_const] using hcharts

/-- The one-sided Poisson approximants retain the lifted solution that
    represents the very same continuous functions `qj` on the closed cylinder.
    In particular, this output contains the global `HPath` and
    `IsSmoothLiftedSolution` witness, not just spatial `HasEnergyOn`. -/
private theorem exists_subsolution_poisson_lifted_dirichlet_approximants {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val) (hp2 : p.val ≠ 2)
    (D : Set (PParabolic.Space n)) (a b : ℝ) (hab : a < b)
    (lo hi : PParabolic.Space n) (hbox : ∀ i, lo i < hi i)
    (hsubbox : PParabolic.Analysis.Comparison.spatialBox lo hi ⊆ D) (δ : ℝ) (hδ : 0 < δ)
    (v q : PParabolic.Space n × ℝ → ℝ)
    (hvC : ContinuousOn v (closure D ×ˢ Icc a b))
    (hqC : ContinuousOn q (closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a b))
    (hq : PParabolic.IsWeakSolution p (PParabolic.Analysis.Comparison.comparisonBox lo hi a b) q)
    (hqbd : ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi a b, q z = v z) :
    ∃ (hE : IsOpen (PParabolic.Analysis.Comparison.spatialBox lo hi))
      (hEb : Bornology.IsBounded (PParabolic.Analysis.Comparison.spatialBox lo hi))
      (he : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
      (hext : a < b + δ)
      (F : ℕ → PParabolic.Existence.Replacement.SmoothLifting (PParabolic.Analysis.Comparison.spatialBox lo hi) a (b + δ))
      (qj : ℕ → PParabolic.Space n × ℝ → ℝ)
      (Gqj : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
      (Wqj : ℕ → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.Analysis.Comparison.spatialBox lo hi) a (b + δ)),
      (∀ j z, z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi a b → (F j).toFun z ≤ v z) ∧
      TendstoUniformlyOn (fun j z => (F j).toFun z) v atTop
        (closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a b) ∧
      (∀ j, ContinuousOn (qj j) (closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a b) ∧
        PParabolic.IsWeakSolution p (PParabolic.Analysis.Comparison.comparisonBox lo hi a b) (qj j) ∧
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.Analysis.Comparison.spatialBox lo hi) a b (qj j) (Gqj j) ∧
        ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi a b, qj j z = (F j).toFun z) ∧
      (∀ j, PParabolic.Existence.Internal.Replacement.IsSmoothLiftedSolution hn p
        hE hEb he hext (F j) 0 (Wqj j)) ∧
      (∀ j (t : PParabolic.FunctionSpaces.Evolution.Time a b),
        (fun x => qj j (x, t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Analysis.Comparison.spatialBox lo hi)]
          (fun x => Wqj j
            (⟨t.val, le_of_lt t.property.1,
              le_of_lt (lt_trans t.property.2 (lt_add_of_pos_right b hδ))⟩ :
                PParabolic.FunctionSpaces.Evolution.ClosedTime a (b + δ)) x + (F j).toFun (x, t.val))) ∧
      TendstoUniformlyOn qj q atTop
        (closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a b) := by
  classical
  let E := PParabolic.Analysis.Comparison.spatialBox lo hi
  have hE : IsOpen E := PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi
  have hEc : IsConnected E := spatialBox_isConnected_cmp2 lo hi hbox
  have hEb : Bornology.IsBounded E :=
    (PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact lo hi).isBounded.subset subset_closure
  have hEl : PParabolic.Analysis.HasLipschitzBoundary E := spatialBox_lipschitz_cmp2 hn lo hi hbox
  let he : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val :=
    pval_gt_two_n_over_n_plus_two_cmp2 hn hp
  let hext : a < b + δ := old_enlarged_time_cmp2 hab hδ
  obtain ⟨F, qj, Gqj, hFle, hFuniform, hpieces, hqjlim⟩ :=
    PParabolic.Dirichlet.Internal.Comparison.exists_subsolution_poisson_dirichlet_approximants hn p hp hp2 D
      a b hab lo hi hbox hsubbox δ hδ v q hvC hqC hq hqbd
  have hLift (j : ℕ) : ∃ W : PParabolic.FunctionSpaces.Evolution.HPath E a (b + δ),
      PParabolic.Existence.Internal.Replacement.IsSmoothLiftedSolution hn p hE hEb he hext (F j) 0 W ∧
      ∀ t : PParabolic.FunctionSpaces.Evolution.Time a b,
        (fun x => qj j (x, t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure E]
          (fun x => W
            (⟨t.val, le_of_lt t.property.1,
              le_of_lt (lt_trans t.property.2 (lt_add_of_pos_right b hδ))⟩ :
                PParabolic.FunctionSpaces.Evolution.ClosedTime a (b + δ)) x + (F j).toFun (x, t.val)) := by
    obtain ⟨hext', he', W, uLift, hW, huLiftC, huLiftWeakExt,
      huLiftSlices, huLiftBoundary⟩ :=
      PParabolic.Dirichlet.Internal.Comparison.exists_closed_cylinder_smooth_lifted_representative hn p hp hp2 E
        hE hEc hEb hEl a b δ hab hδ (F j)
    have hEbox : PParabolic.Analysis.Comparison.comparisonBox lo hi a b = E ×ˢ Ioo a b := by
      ext z
      rfl
    have hBoxSubExtended : PParabolic.Analysis.Comparison.comparisonBox lo hi a b ⊆ E ×ˢ Ioo a (b + δ) := by
      rw [hEbox]
      exact Set.prod_mono subset_rfl
        (Ioo_subset_Ioo le_rfl (le_of_lt (lt_add_of_pos_right b hδ)))
    have huLiftWeak : PParabolic.IsWeakSolution p
        (PParabolic.Analysis.Comparison.comparisonBox lo hi a b) uLift := by
      exact weakSolutionOn_mono_source_cmp2 p hBoxSubExtended uLift huLiftWeakExt
    have hqjC : ContinuousOn (qj j) (closure E ×ˢ Icc a b) :=
      (hpieces j).1
    have hqjWeak : PParabolic.IsWeakSolution p
        (PParabolic.Analysis.Comparison.comparisonBox lo hi a b) (qj j) := (hpieces j).2.1
    have hqjBoundary : ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi a b,
        qj j z = uLift z := by
      intro z hz
      rw [(hpieces j).2.2.2 z hz, huLiftBoundary z hz]
    have hcontract := PParabolic.Dirichlet.Comparison.continuous_closed_cylinder_uniform_contraction hn p hp hp2
      E hE hEc hEb hEl a b hab (qj j) uLift hqjC huLiftC hqjWeak huLiftWeak
      0 (fun z hz => by rw [hqjBoundary z hz]; simp)
    have hEq : ∀ z ∈ closure E ×ˢ Icc a b, qj j z = uLift z := by
      intro z hz
      have hzero := hcontract z hz
      have habs : |qj j z - uLift z| = 0 := le_antisymm hzero (abs_nonneg _)
      exact sub_eq_zero.mp (abs_eq_zero.mp habs)
    refine ⟨W, ?_, ?_⟩
    · exact hW
    · intro t
      let tExt : PParabolic.FunctionSpaces.Evolution.ClosedTime a (b + δ) :=
        ⟨t.val, le_of_lt t.property.1,
          le_of_lt (lt_trans t.property.2 (lt_add_of_pos_right b hδ))⟩
      have hslice := huLiftSlices tExt
      filter_upwards [hslice, ae_restrict_mem hE.measurableSet] with x hxSlice hxE
      have hxK : (x, t.val) ∈ closure E ×ˢ Icc a b :=
        ⟨subset_closure hxE, le_of_lt t.property.1, le_of_lt t.property.2⟩
      calc
        qj j (x, t.val) = uLift (x, t.val) := hEq (x, t.val) hxK
        _ = W tExt x + (F j).toFun (x, t.val) := hxSlice
  choose Wqj hWqj using hLift
  refine ⟨hE, hEb, he, hext, F, qj, Gqj, Wqj,
    hFle, hFuniform, ?_, ?_, ?_, hqjlim⟩
  · intro j
    exact ⟨(hpieces j).1, (hpieces j).2.1,
      (hpieces j).2.2.1, (hpieces j).2.2.2⟩
  · intro j
    exact (hWqj j).1
  · intro j t
    exact (hWqj j).2 t

/-- The actual one-sided approximating family, its global lifted witnesses, and
    the full bounded-uniform pasted-family conclusions on the original data. -/
theorem _root_.PParabolic.Dirichlet.Internal.Comparison.poisson_modification_lifted_original_data {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val) (hp2 : p.val ≠ 2)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hDc : IsConnected D)
    (hDb : Bornology.IsBounded D) (hDl : PParabolic.Analysis.HasLipschitzBoundary D)
    (a b : ℝ) (hab : a < b) (lo hi : PParabolic.Space n) (hbox : ∀ i, lo i < hi i)
    (hsubbox : PParabolic.Analysis.Comparison.spatialBox lo hi ⊆ D) (δ : ℝ) (hδ : 0 < δ)
    (v q : PParabolic.Space n × ℝ → ℝ)
    (hvC : ContinuousOn v (closure D ×ˢ Icc a b))
    (hv : PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a b) v)
    (hqC : ContinuousOn q (closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a b))
    (hq : PParabolic.IsWeakSolution p (PParabolic.Analysis.Comparison.comparisonBox lo hi a b) q)
    (hqbd : ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi a b, q z = v z) :
    ∃ (hE : IsOpen (PParabolic.Analysis.Comparison.spatialBox lo hi))
      (hEb : Bornology.IsBounded (PParabolic.Analysis.Comparison.spatialBox lo hi))
      (he : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
      (hext : a < b + δ)
      (F : ℕ → PParabolic.Existence.Replacement.SmoothLifting (PParabolic.Analysis.Comparison.spatialBox lo hi) a (b + δ))
      (qj : ℕ → PParabolic.Space n × ℝ → ℝ)
      (Gqj : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
      (Wqj : ℕ → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.Analysis.Comparison.spatialBox lo hi) a (b + δ)),
      (∀ j z, z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi a b → (F j).toFun z ≤ v z) ∧
      (∀ j, PParabolic.Existence.Internal.Replacement.IsSmoothLiftedSolution hn p hE hEb he hext (F j) 0 (Wqj j)) ∧
      (∀ j (t : PParabolic.FunctionSpaces.Evolution.Time a b),
        (fun x => qj j (x, t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Analysis.Comparison.spatialBox lo hi)]
          (fun x => Wqj j
            (⟨t.val, le_of_lt t.property.1,
              le_of_lt (lt_trans t.property.2 (lt_add_of_pos_right b hδ))⟩ :
                PParabolic.FunctionSpaces.Evolution.ClosedTime a (b + δ)) x + (F j).toFun (x, t.val))) ∧
      (∀ j, ContinuousOn (qj j) (closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a b) ∧
        PParabolic.IsWeakSolution p (PParabolic.Analysis.Comparison.comparisonBox lo hi a b) (qj j) ∧
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.Analysis.Comparison.spatialBox lo hi) a b (qj j) (Gqj j) ∧
        ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi a b, qj j z = (F j).toFun z) ∧
      (∃ Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (D ×ˢ Ioo a b) v Gv ∧
        (∀ j z (ε η θ : ℝ) (B : PParabolic.HilbertVec n),
          0 < ε → 0 ≤ η →
          inner ℝ (PParabolic.Equation.pFlux p (Gqj j z))
              ((η*ε⁻¹) • (Gqj j z-Gv z)+θ • B) +
            inner ℝ (PParabolic.Equation.pFlux p (Gv z))
              (-(η*ε⁻¹) • (Gqj j z-Gv z)+(1-θ) • B) =
            inner ℝ (θ • PParabolic.Equation.pFlux p (Gqj j z)+(1-θ) • PParabolic.Equation.pFlux p (Gv z)) B +
              (η*ε⁻¹)*inner ℝ (PParabolic.Equation.pFlux p (Gqj j z)-PParabolic.Equation.pFlux p (Gv z))
                (Gqj j z-Gv z)) ∧
        (∀ j z (ε η θ : ℝ) (B : PParabolic.HilbertVec n),
          0 < ε → 0 ≤ η →
          inner ℝ (θ • PParabolic.Equation.pFlux p (Gqj j z)+(1-θ) • PParabolic.Equation.pFlux p (Gv z)) B ≤
            inner ℝ (PParabolic.Equation.pFlux p (Gqj j z))
                ((η*ε⁻¹) • (Gqj j z-Gv z)+θ • B) +
              inner ℝ (PParabolic.Equation.pFlux p (Gv z))
                (-(η*ε⁻¹) • (Gqj j z-Gv z)+(1-θ) • B))) ∧
      TendstoUniformlyOn (fun j z => (F j).toFun z) v atTop
        (closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a b) ∧
      TendstoUniformlyOn qj q atTop
        (closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a b) ∧
      (∀ z ∈ closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a b, v z ≤ q z) ∧
      (∃ M : ℝ, 0 ≤ M ∧ ∀ j z, z ∈ closure D ×ˢ Icc a b →
        |PParabolic.Dirichlet.Internal.Comparison.poissonModificationPaste lo hi a b v (qj j) z| ≤ M) ∧
      TendstoUniformlyOn
        (fun j z => PParabolic.Dirichlet.Internal.Comparison.poissonModificationPaste lo hi a b v (qj j) z)
        (PParabolic.Dirichlet.Internal.Comparison.poissonModificationPaste lo hi a b v q) atTop (closure D ×ˢ Icc a b) ∧
      (∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ closure D ×ˢ Icc a b,
        |PParabolic.Dirichlet.Internal.Comparison.poissonModificationPaste lo hi a b v q z| ≤ M) ∧
      (∀ j, ContinuousOn (PParabolic.Dirichlet.Internal.Comparison.poissonModificationPaste lo hi a b v (qj j))
          (closure D ×ˢ Icc a b) ∧
        PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a b)
          (PParabolic.Dirichlet.Internal.Comparison.poissonModificationPaste lo hi a b v (qj j))) ∧
      ContinuousOn (PParabolic.Dirichlet.Internal.Comparison.poissonModificationPaste lo hi a b v q)
        (closure D ×ˢ Icc a b) ∧
      PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a b)
        (PParabolic.Dirichlet.Internal.Comparison.poissonModificationPaste lo hi a b v q) ∧
      (∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b),
        PParabolic.Dirichlet.Internal.Comparison.poissonModificationPaste lo hi a b v q z = v z) ∧
      (∀ z ∈ PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ Ioc a b,
        PParabolic.Dirichlet.Internal.Comparison.poissonModificationPaste lo hi a b v q z = q z) ∧
      (∀ x ∈ frontier (PParabolic.Analysis.Comparison.spatialBox lo hi), q (x,b) = v (x,b)) ∧
      (∀ j z, z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi a b → qj j z ≤ v z) := by
  classical
  obtain ⟨hE, hEb, he, hext, F, qj, Gqj, Wqj,
      hFle, hFuni, hpieces, hW, hSlices, hqjlim⟩ :=
    Wiener.Comparison.exists_subsolution_poisson_lifted_dirichlet_approximants hn p hp hp2 D
      a b hab lo hi hbox hsubbox δ hδ v q hvC hqC hq hqbd
  have hfull := PParabolic.Dirichlet.Internal.Comparison.poisson_modification_full_original_data hn p hp hp2 D hD hDc hDb hDl
    a b hab lo hi hbox hsubbox v hvC hv q hqC hq hqbd
    (fun j z => (F j).toFun z) qj Gqj
    (fun j => (hpieces j).1)
    (fun j => (hpieces j).2.1)
    (fun j => (hpieces j).2.2.1)
    hFle
    (fun j z hz => by simpa using (hpieces j).2.2.2 z hz)
    hqjlim
  rcases hfull with ⟨hqge, hbound, hpasteLimit, hpasted, hPvC, hPvWeak,
    hboundary, hactive, hcorner⟩
  have hPvBound := PParabolic.Dirichlet.Internal.Comparison.continuousOn_abs_bound
    (hDb.isCompact_closure.prod isCompact_Icc)
    (PParabolic.Dirichlet.Internal.Comparison.poissonModificationPaste lo hi a b v q) hPvC
  refine ⟨hE, hEb, he, hext, F, qj, Gqj, Wqj,
    hFle, hW, hSlices, hpieces, ?_, hFuni, hqjlim,
    hqge, hbound, hpasteLimit, hPvBound, ?_, hPvC, hPvWeak, hboundary,
    hactive, hcorner, ?_⟩
  · rcases hv with ⟨_, Gv, hGv, _⟩
    refine ⟨Gv, hGv, ?_, ?_⟩
    · intro j z ε η θ B hε hη
      exact PParabolic.Equation.Internal.LocalEnergy.Weak.paired_max_flux_split p η θ ε⁻¹
        (Gqj j z) (Gv z) B
    · intro j z ε η θ B hε hη
      exact PParabolic.Equation.Internal.LocalEnergy.Weak.paired_max_flux_favourable p η θ ε⁻¹ hη
        (inv_pos.mpr hε).le (Gqj j z) (Gv z) B
  · exact hpasted
  · intro j z hz
    rw [(hpieces j).2.2.2 z hz]
    exact hFle j z hz

/-- The original continuous boundary datum, its common smooth lifts, the same
equicontinuous enlarged-domain energy family, and its boundary-preserving
uniform limit are kept together. -/
theorem _root_.PParabolic.Dirichlet.Internal.Comparison.exists_dirichlet_family_with_boundary_limit_source {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hp2 : p.val ≠ 2)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hDc : IsConnected D)
    (hDb : Bornology.IsBounded D) (hDl : PParabolic.Analysis.HasLipschitzBoundary D)
    (a b : ℝ) (hab : a < b) :
    let P := (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b)
    let K := closure D ×ˢ Icc a b
    ∀ f : P → ℝ, Continuous f →
      ∃ (δ : ℝ), 0 < δ ∧ ∃
        (hext : a < b+δ) (hTop : b < b+δ)
        (he : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
        (e : PParabolic.Space n × ℝ → ℝ) (F : ℕ → PParabolic.Existence.Replacement.SmoothLifting D a (b+δ))
        (u : ℕ → PParabolic.Space n × ℝ → ℝ) (W : ℕ → PParabolic.FunctionSpaces.Evolution.HPath D a (b+δ))
        (v : PParabolic.Space n × ℝ → ℝ),
        Continuous e ∧
        (∀ z : P, e z = f z) ∧
        (∀ x ∈ closure D, ∀ t ∈ Icc b (b+δ), e (x,t) = e (x,b)) ∧
        (∀ j, ∀ z ∈ closure D ×ˢ Icc a (b+δ),
          |(F j).toFun z-e z| ≤ 1/((j:ℝ)+1)) ∧
        TendstoUniformlyOn (fun j => (F j).toFun) e atTop
          (closure D ×ˢ Icc a (b+δ)) ∧
        (∀ j, ContinuousOn (u j) K ∧
          PParabolic.IsWeakSolution p (D ×ˢ Ioo a (b+δ)) (u j) ∧
          ∀ z ∈ P, u j z = (F j).toFun z) ∧
        (∀ j, PParabolic.Existence.Internal.Replacement.IsSmoothLiftedSolution hn p hD hDb he hext (F j) 0 (W j)) ∧
        (∀ j (t : PParabolic.FunctionSpaces.Evolution.Time a b),
          (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
            (fun x => W j
              (⟨t.val, le_of_lt t.property.1,
                le_of_lt (lt_trans t.property.2 hTop)⟩ :
                  PParabolic.FunctionSpaces.Evolution.ClosedTime a (b+δ)) x + (F j).toFun (x,t.val))) ∧
        Equicontinuous (fun j (z : K) => u j z) ∧
        (∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ i ≥ J, ∀ j ≥ J,
          ∀ z ∈ K, |u i z-u j z| < ε) ∧
        ContinuousOn v K ∧
        TendstoUniformlyOn u v atTop K ∧
        (∀ z : P, v z = f z) ∧
        PParabolic.IsWeakSolution p (D ×ˢ Ioo a b) v := by
  dsimp only
  let P : Set (PParabolic.Space n × ℝ) :=
    (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b)
  let K : Set (PParabolic.Space n × ℝ) := closure D ×ˢ Icc a b
  intro f hf
  let δ : ℝ := 1
  have hδ : 0 < δ := by norm_num [δ]
  let hext : a < b+δ := Wiener.Comparison.old_enlarged_time_cmp2 hab hδ
  have hTop : b < b+δ := by linarith
  let he : 2*(n:ℝ)/((n:ℝ)+2) < p.val := Wiener.Comparison.pval_gt_two_n_over_n_plus_two_cmp2 hn hp
  obtain ⟨e, F, heC, heP, heFrozen, hFpoint, hFuniform⟩ :=
    PParabolic.Dirichlet.Internal.Comparison.exists_common_enlarged_smooth_boundary_approximation D hD hDc hDb
      a b δ hab hδ f hf
  obtain ⟨u, huData, huEqui, huCauchy⟩ :=
    PParabolic.Dirichlet.Internal.Comparison.exists_closed_cylinder_smooth_solution_family hn p hp hp2 D hD hDc hDb hDl
      a b δ hab hδ F e heC.continuousOn hFuniform
  have hLiftEach (j : ℕ) : ∃ Wj : PParabolic.FunctionSpaces.Evolution.HPath D a (b+δ),
      PParabolic.Existence.Internal.Replacement.IsSmoothLiftedSolution hn p hD hDb he hext (F j) 0 Wj ∧
      ∀ t : PParabolic.FunctionSpaces.Evolution.Time a b,
        (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => Wj
            (⟨t.val, le_of_lt t.property.1,
              le_of_lt (lt_trans t.property.2 hTop)⟩ :
                PParabolic.FunctionSpaces.Evolution.ClosedTime a (b+δ)) x + (F j).toFun (x,t.val)) := by
    obtain ⟨hext', he', Wj, uLift, hWj, huLiftC, huLiftWeakExt,
      huLiftSlices, huLiftBoundary⟩ :=
      PParabolic.Dirichlet.Internal.Comparison.exists_closed_cylinder_smooth_lifted_representative hn p hp hp2 D
        hD hDc hDb hDl a b δ hab hδ (F j)
    let Uold : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo a b
    let Uext : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo a (b+δ)
    have hOldExt : Uold ⊆ Uext := by
      intro z hz
      exact ⟨hz.1, hz.2.1, lt_trans hz.2.2 (by linarith)⟩
    have huWeakOld : PParabolic.IsWeakSolution p Uold (u j) :=
      Wiener.Comparison.weakSolutionOn_mono_source_cmp2 p hOldExt (u j) (huData j).2.1
    have hLiftWeakOld : PParabolic.IsWeakSolution p Uold uLift :=
      Wiener.Comparison.weakSolutionOn_mono_source_cmp2 p hOldExt uLift huLiftWeakExt
    have hBoundaryEq : ∀ z ∈ P, u j z = uLift z := by
      intro z hz
      rw [(huData j).2.2 z hz, huLiftBoundary z hz]
    have hContract := PParabolic.Dirichlet.Comparison.continuous_closed_cylinder_uniform_contraction hn p hp hp2
      D hD hDc hDb hDl a b hab (u j) uLift (huData j).1 huLiftC
      huWeakOld hLiftWeakOld 0 (by
        intro z hz
        rw [hBoundaryEq z hz]
        simp)
    have hEq : ∀ z ∈ K, u j z = uLift z := by
      intro z hz
      have hzero := hContract z hz
      have habs : |u j z-uLift z| = 0 := le_antisymm hzero (abs_nonneg _)
      exact sub_eq_zero.mp (abs_eq_zero.mp habs)
    refine ⟨Wj, hWj, ?_⟩
    intro t
    let tExt : PParabolic.FunctionSpaces.Evolution.ClosedTime a (b+δ) :=
      ⟨t.val, le_of_lt t.property.1,
        le_of_lt (lt_trans t.property.2 hTop)⟩
    have hslice := huLiftSlices tExt
    filter_upwards [hslice, ae_restrict_mem hD.measurableSet] with x hxSlice hxD
    have hxK : (x,t.val) ∈ K :=
      ⟨subset_closure hxD, le_of_lt t.property.1, le_of_lt t.property.2⟩
    calc
      u j (x,t.val) = uLift (x,t.val) := hEq (x,t.val) hxK
      _ = Wj tExt x + (F j).toFun (x,t.val) := hxSlice
  choose W hW using hLiftEach
  have hPsubK : ∀ z : P,
      (z : PParabolic.Space n × ℝ) ∈ closure D ×ˢ Icc a b := by
    intro z
    rcases z.property with hbottom | hlateral
    · rcases hbottom with ⟨hx, ht⟩
      have ht' : (z : PParabolic.Space n × ℝ).2 = a := by simpa using ht
      refine ⟨hx, ?_⟩
      rw [ht']
      exact ⟨le_rfl, hab.le⟩
    · exact ⟨frontier_subset_closure hlateral.1, hlateral.2⟩
  have hPsubKe : ∀ z : P,
      (z : PParabolic.Space n × ℝ) ∈ closure D ×ˢ Icc a (b+δ) := by
    intro z
    obtain ⟨hx, ht⟩ := hPsubK z
    exact ⟨hx, ⟨ht.1, le_trans ht.2 (by linarith)⟩⟩
  have hBoundaryUniform :
      TendstoUniformly (fun j (z : P) => u j z) f atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hFuniform ε hε] with j hj
    intro z
    have hzP : (z : PParabolic.Space n × ℝ) ∈ P := z.property
    have hDataBoundary := (huData j).2.2 z hzP
    have h := hj z (hPsubKe z)
    have h' : dist ((F j).toFun z) (f z) < ε := by
      rw [← heP z]
      simpa only [dist_comm] using h
    simpa only [hDataBoundary, dist_comm] using h'
  obtain ⟨v, hvC, hvUniform, hvBoundary⟩ :=
    PParabolic.Dirichlet.Internal.Comparison.exists_continuous_uniform_limit_with_boundary_values D hD hDc hDb
      a b hab f hf u (fun j => (huData j).1) huCauchy hBoundaryUniform
  have hKcompact : IsCompact K := hDb.isCompact_closure.prod isCompact_Icc
  obtain ⟨C, hCnonneg, hCbound⟩ := PParabolic.Dirichlet.Internal.Comparison.continuous_uniform_limit_sequence_abs_bound
    hKcompact u v (fun j => (huData j).1) hvC hvUniform
  let U : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo a b
  let Ue : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo a (b+δ)
  have hUopen : IsOpen U := hD.prod isOpen_Ioo
  have hUeSub : U ⊆ Ue := by
    intro z hz
    exact ⟨hz.1, hz.2.1, lt_trans hz.2.2 (by linarith)⟩
  have hUK : U ⊆ K := by
    intro z hz
    exact ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩
  have huWeak : ∀ j, PParabolic.IsWeakSolution p U (u j) := by
    intro j
    exact Wiener.Comparison.weakSolutionOn_mono_source_cmp2 p hUeSub (u j) (huData j).2.1
  have huParabolic : ∀ j, PParabolic.IsPParabolic p U (u j) := by
    intro j
    change ContinuousOn (u j) U ∧ PParabolic.IsWeakSolution p U (u j)
    exact ⟨(huData j).1.mono hUK, huWeak j⟩
  have huBound : ∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ U →
      ∃ M : ℝ, ∀ j, ∀ z ∈ E, |u j z| ≤ M := by
    intro E hE hEU
    exact ⟨C, fun j z hz => hCbound j z (hUK (hEU hz))⟩
  have huLimitLocal : ∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ U →
      TendstoUniformlyOn u v atTop E := by
    intro E hE hEU
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hvUniform ε hε] with j hj
    intro z hz
    exact hj z (hUK (hEU hz))
  have hLimitWeak := PParabolic.Regularity.Internal.LocalEnergy.Weak.homogeneous_locally_uniform_limit
    hn p U hUopen u v huParabolic huBound huLimitLocal
  refine ⟨δ, hδ, ?_⟩
  refine ⟨hext, hTop, he, e, F, u, W, v, heC, heP, heFrozen, hFpoint, hFuniform,
    huData, (fun j => (hW j).1), (fun j t => (hW j).2 t), huEqui,
    huCauchy, hvC, hvUniform, hvBoundary, ?_⟩
  exact hLimitWeak.1.2

/-- The same original-data Dirichlet limits are ordered by their boundary
data; equality of the boundary data gives uniqueness on the full closed
cylinder. -/
theorem _root_.PParabolic.Dirichlet.Internal.Comparison.exists_ordered_dirichlet_solutions_source {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hp2 : p.val ≠ 2)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hDc : IsConnected D)
    (hDb : Bornology.IsBounded D) (hDl : PParabolic.Analysis.HasLipschitzBoundary D)
    (a b : ℝ) (hab : a < b) :
    let P := (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b)
    let K := closure D ×ˢ Icc a b
    ∀ (f g : P → ℝ), Continuous f → Continuous g →
      (∀ z : P, f z ≤ g z) →
      ∃ vf vg : PParabolic.Space n × ℝ → ℝ,
        ContinuousOn vf K ∧
        PParabolic.IsWeakSolution p (D ×ˢ Ioo a b) vf ∧
        (∀ z : P, vf z = f z) ∧
        ContinuousOn vg K ∧
        PParabolic.IsWeakSolution p (D ×ˢ Ioo a b) vg ∧
        (∀ z : P, vg z = g z) ∧
        (∀ z ∈ K, vf z ≤ vg z) ∧
        (∀ u : PParabolic.Space n × ℝ → ℝ, ContinuousOn u K →
          PParabolic.IsWeakSolution p (D ×ˢ Ioo a b) u →
          (∀ z : P, u z = f z) →
          ∀ z ∈ K, u z = vf z) := by
  dsimp only
  let P : Set (PParabolic.Space n × ℝ) :=
    (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b)
  let K : Set (PParabolic.Space n × ℝ) := closure D ×ˢ Icc a b
  intro f g hf hg hfg
  obtain ⟨_δf, _hδf, hPackF⟩ :=
    PParabolic.Dirichlet.Internal.Comparison.exists_dirichlet_family_with_boundary_limit_source hn p hp hp2 D hD hDc hDb hDl
      a b hab f hf
  rcases hPackF with ⟨_hextF, _hTopF, _heF, _ef, _Ff, _uf, _WF, vf,
    _heCf, _hePf, _heFf, _hFpoint, _hFuniformF, _hDataF, _hLiftF,
    _hSlicesF, _hequiF, _hcauchyF, hvfC, _hvfUniform, hvfOnBoundary, hvfWeak⟩
  obtain ⟨_δg, _hδg, hPackG⟩ :=
    PParabolic.Dirichlet.Internal.Comparison.exists_dirichlet_family_with_boundary_limit_source hn p hp hp2 D hD hDc hDb hDl
      a b hab g hg
  rcases hPackG with ⟨_hextG, _hTopG, _heG, _eg, _Fg, _ug, _WG, vg,
    _heCg, _hePg, _heFg, _hFpointG, _hFuniformG, _hDataG, _hLiftG,
    _hSlicesG, _hequiG, _hcauchyG, hvgC, _hvgUniform, hvgOnBoundary, hvgWeak⟩
  have hvfSub : PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a b) vf := by
    rcases hvfWeak with ⟨hLocal, G, hG, hEquation⟩
    exact ⟨hLocal, G, hG, fun φ _hφ => (hEquation φ).le⟩
  have hvgSuper : PParabolic.IsWeakSupersolution p (D ×ˢ Ioo a b) vg := by
    rcases hvgWeak with ⟨hLocal, G, hG, hEquation⟩
    exact ⟨hLocal, G, hG, fun φ _hφ => ge_of_eq (hEquation φ)⟩
  have hOrder := PParabolic.Supersolutions.Internal.Comparison.continuous_local_subsuper_order p D hD hDb a b hab vf vg
    hvfC hvgC hvfSub hvgSuper (by
      intro z hz
      rw [hvfOnBoundary ⟨z, hz⟩, hvgOnBoundary ⟨z, hz⟩]
      exact hfg ⟨z, hz⟩)
  have hUnique : ∀ u : PParabolic.Space n × ℝ → ℝ, ContinuousOn u K →
      PParabolic.IsWeakSolution p (D ×ˢ Ioo a b) u →
      (∀ z : P, u z = f z) → ∀ z ∈ K, u z = vf z := by
    intro u huC huWeak huBoundary z hz
    have huSuper : PParabolic.IsWeakSupersolution p (D ×ˢ Ioo a b) u := by
      rcases huWeak with ⟨hLocal, G, hG, hEquation⟩
      exact ⟨hLocal, G, hG, fun φ _hφ => ge_of_eq (hEquation φ)⟩
    have hComparison := PParabolic.Supersolutions.Internal.Legacy.Comparison.continuous_local_cylinder_comparison hn p hp hp2 D hD hDb hDl
      a b hab vf u hvfC huC hvfSub huSuper (by
        intro y hy
        rw [hvfOnBoundary ⟨y, hy⟩, huBoundary ⟨y, hy⟩]
      )
    have hEqual := hComparison.2 hvfWeak huWeak (by
      intro y hy
      rw [hvfOnBoundary ⟨y, hy⟩, huBoundary ⟨y, hy⟩])
    exact (hEqual z hz).symm
  refine ⟨vf, vg, hvfC, hvfWeak, hvfOnBoundary, hvgC, hvgWeak,
    hvgOnBoundary, hOrder, hUnique⟩

end Wiener.Comparison
