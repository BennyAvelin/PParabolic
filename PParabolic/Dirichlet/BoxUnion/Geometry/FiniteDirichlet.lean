/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Supersolutions.Classes
public import PParabolic.Analysis.LipschitzBoundary
import PParabolic.FunctionSpaces.Sobolev.SobolevLinear
import PParabolic.Analysis.SmoothCompactCutoff
import Mathlib.Topology.TietzeExtension
import PParabolic.Equation.Weak.LocalSobolevCoherence
import PParabolic.Equation.Weak.Basic.Profiles
import PParabolic.Supersolutions.Comparison.ContinuousLocalComparison
import PParabolic.Dirichlet.LipschitzCylinder.ContinuousDirichlet.Existence
import PParabolic.Dirichlet.LipschitzCylinder.ContinuousDirichlet.ExistsUnique
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

public section
noncomputable section
open Set Wiener
namespace Wiener.Comparison

end Wiener.Comparison

-- Inlined byte-preserved proof bodies from WeakGradientGlue.
section
noncomputable section
open Set MeasureTheory
open scoped Topology
namespace Wiener

/-- A W1p representative on one relatively clopen open piece extends by zero
as a weak-gradient pair on the finite union. Test localization uses a smooth
cutoff equal to one on the compact support inside that component. -/
private theorem HasWeakGradientOn.indicator_component {n : ℕ}
    {D C : Set (PParabolic.Space n)} (hC : IsOpen C) (hCD : C ⊆ D)
    (hDclosure : D ∩ closure C ⊆ C)
    {u : PParabolic.Space n → ℝ} {g : PParabolic.Space n → PParabolic.Space n}
    (hw : PParabolic.FunctionSpaces.HasWeakGradientOn C u g) :
    PParabolic.FunctionSpaces.HasWeakGradientOn D (C.indicator u) (fun x i => C.indicator (fun y => g y i) x) := by
  intro i φ hφ hc hs
  let K := tsupport φ
  have hK : IsCompact K := hc.isCompact
  have hKCeq : K ∩ C = K ∩ closure C := by
    ext x
    constructor
    · exact fun hx => ⟨hx.1, subset_closure hx.2⟩
    · rintro ⟨hxK, hxC⟩
      exact ⟨hxK, hDclosure ⟨hs hxK, hxC⟩⟩
  have hKC : IsCompact (K ∩ C) := by
    rw [hKCeq]
    exact hK.inter_right isClosed_closure
  obtain ⟨χ, hχ, hχc, hχs, _, hχ1⟩ := PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hKC hC (by
    intro x hx
    exact hx.2)
  have hχone (x : PParabolic.Space n) (hx : x ∈ K ∩ C) : χ x = 1 :=
    subset_of_mem_nhdsSet hχ1 hx
  have hχderiv (x : PParabolic.Space n) (hx : x ∈ K ∩ C) : fderiv ℝ χ x = 0 := by
    have he : χ =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) :=
      eventually_nhdsSet_iff_forall.1 hχ1 x hx
    exact he.fderiv_eq.trans (fderiv_const_apply _)
  let ψ : PParabolic.Space n → ℝ := χ * φ
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := by
    exact hχ.mul hφ
  have hψc : HasCompactSupport ψ := hχc.mul_right
  have hψs : tsupport ψ ⊆ C := tsupport_mul_subset_left.trans hχs
  have hmul (x : PParabolic.Space n) :
      fderiv ℝ ψ x (PParabolic.FunctionSpaces.Internal.basisVec i) =
        fderiv ℝ χ x (PParabolic.FunctionSpaces.Internal.basisVec i) * φ x + χ x * fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i) := by
    rw [fderiv_mul ((hχ.differentiable (by norm_num)).differentiableAt)
      ((hφ.differentiable (by norm_num)).differentiableAt)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hderiv (x : PParabolic.Space n) (hx : x ∈ C) :
      fderiv ℝ ψ x (PParabolic.FunctionSpaces.Internal.basisVec i) = fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i) := by
    by_cases hxK : x ∈ K
    · have hone := hχone x ⟨hxK, hx⟩
      have hzero := hχderiv x ⟨hxK, hx⟩
      rw [hmul, hzero, zero_apply, hone]
      ring
    · have hφzero : φ x = 0 := image_eq_zero_of_notMem_tsupport hxK
      have hφderiv : fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i) = 0 := by
        exact image_eq_zero_of_notMem_tsupport
          (f := fun y => fderiv ℝ φ y (PParabolic.FunctionSpaces.Internal.basisVec i))
          (fun hmem => hxK ((tsupport_fderiv_apply_subset ℝ (PParabolic.FunctionSpaces.Internal.basisVec i)) hmem))
      rw [hmul, hφzero, hφderiv]
      ring
  have hvalue (x : PParabolic.Space n) (hx : x ∈ C) : ψ x = φ x := by
    change χ x * φ x = φ x
    by_cases hxK : x ∈ K
    · rw [show χ x = 1 from hχone x ⟨hxK, hx⟩, one_mul]
    · rw [show φ x = 0 from image_eq_zero_of_notMem_tsupport hxK]
      simp
  have hleft :
      (∫ x in D, C.indicator u x * fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i)) =
        ∫ x in C, u x * fderiv ℝ ψ x (PParabolic.FunctionSpaces.Internal.basisVec i) := by
    calc
      (∫ x in D, C.indicator u x * fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i)) =
          ∫ x in D, C.indicator (fun y => u y * fderiv ℝ φ y (PParabolic.FunctionSpaces.Internal.basisVec i)) x := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x => by
          by_cases hx : x ∈ C <;> simp [hx]
      _ = ∫ x, C.indicator (fun y => u y * fderiv ℝ φ y (PParabolic.FunctionSpaces.Internal.basisVec i)) x := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro x hx
        have hxC : x ∉ C := fun h => hx (hCD h)
        simp [hxC]
      _ = ∫ x in C, u x * fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i) := by
        rw [integral_indicator hC.measurableSet]
      _ = ∫ x in C, u x * fderiv ℝ ψ x (PParabolic.FunctionSpaces.Internal.basisVec i) := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem hC.measurableSet] with x hx
        rw [hderiv x hx]
  have hright :
      (∫ x in D, C.indicator (fun y => g y i) x * φ x) =
        ∫ x in C, g x i * ψ x := by
    calc
      (∫ x in D, C.indicator (fun y => g y i) x * φ x) =
          ∫ x in D, C.indicator (fun y => g y i * φ y) x := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x => by
          by_cases hx : x ∈ C <;> simp [hx]
      _ = ∫ x, C.indicator (fun y => g y i * φ y) x := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro x hx
        have hxC : x ∉ C := fun h => hx (hCD h)
        simp [hxC]
      _ = ∫ x in C, g x i * φ x := by
        rw [integral_indicator hC.measurableSet]
      _ = ∫ x in C, g x i * ψ x := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem hC.measurableSet] with x hx
        rw [hvalue x hx]
  rw [hleft, hright]
  exact hw i ψ hψ hψc hψs

end Wiener

end

-- Inlined byte-preserved proof bodies from FiniteSumHelpers.
section
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace Wiener

private theorem memLp_sum_finset_local {α ι : Type*} [MeasurableSpace α]
    {q : ℝ≥0∞} {μ : Measure α} [DecidableEq ι]
    (t : Finset ι) (f : ι → α → ℝ)
    (hf : ∀ i ∈ t, MemLp (f i) q μ) :
    MemLp (fun x => t.sum (fun i => f i x)) q μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

private theorem weakGradient_finset_sum {n : ℕ} {U : Set (PParabolic.Space n)} (hU : IsOpen U)
    (p : PParabolic.Exponent) {ι : Type*} [DecidableEq ι] (t : Finset ι)
    (u : ι → PParabolic.Space n → ℝ) (g : ι → PParabolic.Space n → PParabolic.Space n)
    (hu : ∀ j ∈ t, PParabolic.FunctionSpaces.Internal.MemLpOn U p.q (u j))
    (hg : ∀ j ∈ t, PParabolic.FunctionSpaces.Internal.GradMemLpOn U p.q (g j))
    (hw : ∀ j ∈ t, PParabolic.FunctionSpaces.HasWeakGradientOn U (u j) (g j)) :
    PParabolic.FunctionSpaces.HasWeakGradientOn U (fun x => t.sum (fun j => u j x))
      (fun x i => t.sum (fun j => g j x i)) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    intro i φ hφ hc hs
    simp
  | @insert j t hj ih =>
    have huSum : PParabolic.FunctionSpaces.Internal.MemLpOn U p.q (fun x => t.sum (fun k => u k x)) :=
      memLp_sum_finset_local t u (fun k hk => hu k (Finset.mem_insert_of_mem hk))
    have hgSum : PParabolic.FunctionSpaces.Internal.GradMemLpOn U p.q (fun x i => t.sum (fun k => g k x i)) := by
      intro i
      exact memLp_sum_finset_local t (fun k x => g k x i)
        (fun k hk => hg k (Finset.mem_insert_of_mem hk) i)
    have ih' := ih
      (fun k hk => hu k (Finset.mem_insert_of_mem hk))
      (fun k hk => hg k (Finset.mem_insert_of_mem hk))
      (fun k hk => hw k (Finset.mem_insert_of_mem hk))
    have hsum := PParabolic.FunctionSpaces.Internal.weakGradient_add_of_memLp hU p
      (hu j (Finset.mem_insert_self _ _)) huSum
      (hg j (Finset.mem_insert_self _ _)) hgSum
      (hw j (Finset.mem_insert_self _ _)) ih'
    simpa [Finset.sum_insert, hj] using hsum

end Wiener

end

-- Inlined byte-preserved proof bodies from FiniteGeometry.
section
open Set Wiener
open scoped Topology
namespace Wiener.Comparison

private theorem finite_disjoint_open_closure_intersection {n N : ℕ}
    (C : Fin N → Set (PParabolic.Space n)) (hopen : ∀ j, IsOpen (C j))
    (hdisjoint : Pairwise (fun i j => Disjoint (C i) (C j))) (j : Fin N) :
    (⋃ i, C i) ∩ closure (C j) ⊆ C j := by
  rintro x ⟨hxD, hxj⟩
  obtain ⟨i, hxi⟩ := mem_iUnion.mp hxD
  by_cases hij : i = j
  · simpa [hij] using hxi
  · exact False.elim
      ((Set.disjoint_left.mp ((hdisjoint (Ne.symm hij)).closure_left (hopen i))) hxj hxi)

private theorem finite_disjoint_open_frontier_subset {n N : ℕ}
    (C : Fin N → Set (PParabolic.Space n)) (hopen : ∀ j, IsOpen (C j))
    (hdisjoint : Pairwise (fun i j => Disjoint (C i) (C j))) (j : Fin N) :
    frontier (C j) ⊆ frontier (⋃ i, C i) := by
  intro x hx
  rw [(hopen j).frontier_eq] at hx
  rw [(isOpen_iUnion hopen).frontier_eq]
  refine ⟨closure_mono (subset_iUnion C j) hx.1, ?_⟩
  intro hxD
  exact hx.2 (finite_disjoint_open_closure_intersection C hopen hdisjoint j ⟨hxD,hx.1⟩)

private theorem finite_disjoint_closures_meet_only_on_frontier {n N : ℕ}
    (C : Fin N → Set (PParabolic.Space n)) (hopen : ∀ j, IsOpen (C j))
    (hdisjoint : Pairwise (fun i j => Disjoint (C i) (C j)))
    (i j : Fin N) (hij : i ≠ j) :
    closure (C i) ∩ closure (C j) ⊆ frontier (⋃ k, C k) := by
  intro x hx
  have hxnot : x ∉ ⋃ k, C k := by
    intro hxD
    have hxi : x ∈ C i :=
      finite_disjoint_open_closure_intersection C hopen hdisjoint i ⟨hxD,hx.1⟩
    exact (Set.disjoint_left.mp ((hdisjoint (Ne.symm hij)).closure_left (hopen i))) hx.2 hxi
  rw [(isOpen_iUnion hopen).frontier_eq]
  exact ⟨closure_mono (subset_iUnion C i) hx.1, hxnot⟩

end Wiener.Comparison

end

-- Inlined byte-preserved proof bodies from LocalEnergyGlue.
section
noncomputable section
open Set MeasureTheory Wiener.LocalEnergy.Weak Wiener.SobolevFoundations
open scoped ENNReal
namespace Wiener.Comparison

private theorem cylinderMeasure_eq_restrict {n : ℕ} (D : Set (PParabolic.Space n)) (a b : ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b = (volume : Measure (PParabolic.Space n × ℝ)).restrict (PParabolic.spaceTimeCylinder D a b) := by
  rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
  rfl

private theorem aesm_finset_sum {α ι E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [DecidableEq ι] {μ : Measure α} (s : Finset ι)
    (f : ι → α → E) (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) μ) :
    AEStronglyMeasurable (fun x => s.sum (fun i => f i x)) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using
      (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : α => (0:E)) μ)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

private theorem memLp_finset_sum_generic {α ι E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq ι]
    {q : ℝ≥0∞} {μ : Measure α} (s : Finset ι) (f : ι → α → E)
    (hf : ∀ i ∈ s, MemLp (f i) q μ) :
    MemLp (fun x => s.sum (fun i => f i x)) q μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    change MemLp (fun _ : α => (0:E)) q μ
    rw [show (fun _ : α => (0:E)) = (0 : α → E) by ext x; simp]
    exact MemLp.zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

/-- A finite disjoint open union inherits componentwise local energy. The
spatial indicators only split inside a compact cylinder contained in the union. -/
private theorem finite_disjoint_local_energy_glue {n N : ℕ} (p : PParabolic.Exponent)
    (C : Fin N → Set (PParabolic.Space n)) (hopen : ∀ j, IsOpen (C j))
    (_hbounded : ∀ j, Bornology.IsBounded (C j))
    (hdisjoint : Pairwise (fun i j => Disjoint (C i) (C j)))
    (a b : ℝ) (_hab : a < b)
    (u : Fin N → PParabolic.Space n × ℝ → ℝ)
    (v : PParabolic.Space n × ℝ → ℝ) (hvcont : Continuous v)
    (hval : ∀ j z, z ∈ C j ×ˢ Icc a b → v z = u j z)
    (g : Fin N → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hg : ∀ j, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (C j ×ˢ Ioo a b) (u j) (g j)) :
    let D := ⋃ j, C j
    let Q := D ×ˢ Ioo a b
    let G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
      ∑ j, (C j ×ˢ Ioo a b).indicator (g j) z
    PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p Q v ∧ PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q v G := by
  classical
  let D : Set (PParabolic.Space n) := ⋃ j, C j
  let Q : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo a b
  let Qj (j : Fin N) : Set (PParabolic.Space n × ℝ) := C j ×ˢ Ioo a b
  let G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => Finset.univ.sum (fun j => (Qj j).indicator (g j) z)
  have hDopen : IsOpen D := isOpen_iUnion hopen
  have hQj : ∀ j, Qj j ⊆ Q := by
    intro j z hz
    exact ⟨mem_iUnion.mpr ⟨j,hz.1⟩,hz.2⟩
  have hQopen : IsOpen Q := hDopen.prod isOpen_Ioo
  have hGmeas : AEStronglyMeasurable G (volume.restrict Q) := by
    apply aesm_finset_sum Finset.univ
    intro j _
    have hrestrict : (volume.restrict Q).restrict (Qj j) = volume.restrict (Qj j) := by
      rw [Measure.restrict_restrict ((hopen j).prod isOpen_Ioo).measurableSet]
      congr 1
      exact Set.inter_eq_left.mpr (hQj j)
    rw [aestronglyMeasurable_indicator_iff ((hopen j).prod isOpen_Ioo).measurableSet,
      hrestrict]
    exact (hg j).1
  have hlocal (E : Set (PParabolic.Space n)) (hE : IsOpen E) (b' c : ℝ) (hbc : b' < c)
      (hcompact : IsCompact (closure (PParabolic.spaceTimeCylinder E b' c)))
      (hsub : closure (PParabolic.spaceTimeCylinder E b' c) ⊆ Q) : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p E b' c v G := by
    let Ej (j : Fin N) : Set (PParabolic.Space n) := E ∩ C j
    let Sj (j : Fin N) : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder (Ej j) b' c
    have hclE : closure (PParabolic.spaceTimeCylinder E b' c) = closure E ×ˢ Icc b' c := by
      rw [PParabolic.spaceTimeCylinder,closure_prod_eq,closure_Ioo hbc.ne]
    have hEtoD : closure E ⊆ D := by
      intro x hx
      have ht : (b'+c)/2 ∈ Icc b' c := by constructor <;> linarith
      have hz : (x,(b'+c)/2) ∈ closure (PParabolic.spaceTimeCylinder E b' c) := by rw [hclE]; exact ⟨hx,ht⟩
      exact (hsub hz).1
    have hEjopen (j : Fin N) : IsOpen (Ej j) := hE.inter (hopen j)
    have hEjsub (j : Fin N) : Ej j ⊆ E := inter_subset_left
    have hEjDclosure (j : Fin N) : E ∩ closure (Ej j) ⊆ Ej j := by
      intro x hx
      have hxE : x ∈ D := hEtoD (closure_mono inter_subset_left hx.2)
      have hxCcl : x ∈ closure (C j) := closure_mono inter_subset_right hx.2
      exact ⟨hx.1,finite_disjoint_open_closure_intersection C hopen hdisjoint j ⟨hxE,hxCcl⟩⟩
    have hclEj (j : Fin N) : closure (PParabolic.spaceTimeCylinder (Ej j) b' c) = closure (Ej j) ×ˢ Icc b' c := by
      rw [PParabolic.spaceTimeCylinder,closure_prod_eq,closure_Ioo hbc.ne]
    have hcompcompact (j : Fin N) : IsCompact (closure (PParabolic.spaceTimeCylinder (Ej j) b' c)) := by
      apply hcompact.of_isClosed_subset isClosed_closure
      rw [hclEj,hclE]
      exact prod_mono (closure_mono (hEjsub j)) (subset_refl _)
    have hcompQ (j : Fin N) : closure (PParabolic.spaceTimeCylinder (Ej j) b' c) ⊆ Qj j := by
      intro z hz
      have hzE : z ∈ closure (PParabolic.spaceTimeCylinder E b' c) := closure_mono (prod_mono (hEjsub j) (subset_refl _)) hz
      have hzQ := hsub hzE
      have hzE' : z ∈ closure E ×ˢ Icc b' c := hclE ▸ hzE
      have hxEj : z.1 ∈ closure (Ej j) := (hclEj j ▸ hz).1
      have hxCcl : z.1 ∈ closure (C j) := closure_mono inter_subset_right hxEj
      have hxC : z.1 ∈ C j :=
        finite_disjoint_open_closure_intersection C hopen hdisjoint j
          ⟨hEtoD hzE'.1,hxCcl⟩
      exact ⟨hxC,hzQ.2⟩
    have hEenergy (j : Fin N) : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (Ej j) b' c (u j) (g j) :=
      (hg j).2 (Ej j) (hEjopen j) b' c hbc (hcompcompact j) (hcompQ j)
    let valuePiece (j : Fin N) : PParabolic.Space n × ℝ → ℝ := (Sj j).indicator (u j)
    let gradPiece (j : Fin N) : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := (Sj j).indicator (g j)
    have hSjsub (j : Fin N) : Sj j ⊆ PParabolic.spaceTimeCylinder E b' c := by
      exact prod_mono (hEjsub j) (subset_rfl)
    have hSjmeas (j : Fin N) : MeasurableSet (Sj j) := (hEjopen j).prod isOpen_Ioo |>.measurableSet
    have hrestrict (j : Fin N) : (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure E b' c).restrict (Sj j) = PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (Ej j) b' c := by
      rw [cylinderMeasure_eq_restrict]
      rw [Measure.restrict_restrict (hSjmeas j)]
      have hset : Sj j ∩ PParabolic.spaceTimeCylinder E b' c = PParabolic.spaceTimeCylinder (Ej j) b' c := by
        change Sj j ∩ PParabolic.spaceTimeCylinder E b' c = Sj j
        exact Set.inter_eq_left.mpr (hSjsub j)
      rw [hset]
      exact (cylinderMeasure_eq_restrict (Ej j) b' c).symm
    have hvalueMem (j : Fin N) : MemLp (valuePiece j) p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure E b' c) := by
      rw [memLp_indicator_iff_restrict (hSjmeas j).nullMeasurableSet,hrestrict j]
      exact (hEenergy j).value_memLp
    have hgradMem (j : Fin N) : MemLp (gradPiece j) p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure E b' c) := by
      rw [memLp_indicator_iff_restrict (hSjmeas j).nullMeasurableSet,hrestrict j]
      exact (hEenergy j).gradient_memLp
    have hvalueSum (z : PParabolic.Space n × ℝ) (hz : z ∈ PParabolic.spaceTimeCylinder E b' c) :
        v z = Finset.univ.sum (fun j => valuePiece j z) := by
      obtain ⟨j,hj⟩ := mem_iUnion.mp (hEtoD (subset_closure hz.1))
      have hzQ : z ∈ Q := hsub (subset_closure hz)
      have hactive : z ∈ Sj j := ⟨⟨hz.1,hj⟩,hz.2⟩
      have hcomponent : v z = u j z := hval j z ⟨hj,⟨hzQ.2.1.le,hzQ.2.2.le⟩⟩
      rw [Finset.sum_eq_single j]
      · simpa [valuePiece,Sj,hactive] using hcomponent
      · intro i hi hij
        have hnot : z ∉ Sj i := by
          intro hzI
          exact (Set.disjoint_left.mp (hdisjoint hij)) hzI.1.2 hj
        simp [valuePiece,Sj,hnot]
      · simp
    have hgradSum (z : PParabolic.Space n × ℝ) (hz : z ∈ PParabolic.spaceTimeCylinder E b' c) :
        G z = Finset.univ.sum (fun j => gradPiece j z) := by
      have hzQ : z ∈ Q := hsub (subset_closure hz)
      obtain ⟨j,hj⟩ := mem_iUnion.mp (hEtoD (subset_closure hz.1))
      have hactive : z ∈ Sj j := ⟨⟨hz.1,hj⟩,hz.2⟩
      have hqj : z ∈ Qj j := ⟨hj,hzQ.2⟩
      change Finset.univ.sum (fun i => (Qj i).indicator (g i) z) =
        Finset.univ.sum (fun i => gradPiece i z)
      apply Finset.sum_congr rfl
      intro i hi
      by_cases hij : i = j
      · subst i
        simp [gradPiece,hactive,hqj]
      · have hnot : z ∉ PParabolic.spaceTimeCylinder (Ej i) b' c := by
          intro hzI
          exact (Set.disjoint_left.mp (hdisjoint hij)) hzI.1.2 hj
        have hnotQ : z ∉ C i ×ˢ Ioo a b := by
          intro hzI
          exact (Set.disjoint_left.mp (hdisjoint hij)) hzI.1 hj
        simp [gradPiece,Sj,Qj,hnot,hnotQ]
    have hsumValue : MemLp (fun z => Finset.univ.sum (fun j => valuePiece j z)) p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure E b' c) :=
      memLp_finset_sum_generic Finset.univ valuePiece (fun j _ => hvalueMem j)
    have hsumGrad : MemLp (fun z => Finset.univ.sum (fun j => gradPiece j z)) p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure E b' c) :=
      memLp_finset_sum_generic Finset.univ gradPiece (fun j _ => hgradMem j)
    have hvalueAE : v =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure E b' c] (fun z => Finset.univ.sum (fun j => valuePiece j z)) := by
      rw [cylinderMeasure_eq_restrict]
      filter_upwards [ae_restrict_mem (hE.prod isOpen_Ioo).measurableSet] with z hz
      exact hvalueSum z hz
    have hgradAE : G =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure E b' c] (fun z => Finset.univ.sum (fun j => gradPiece j z)) := by
      rw [cylinderMeasure_eq_restrict]
      filter_upwards [ae_restrict_mem (hE.prod isOpen_Ioo).measurableSet] with z hz
      exact hgradSum z hz
    refine ⟨hsumValue.ae_eq hvalueAE.symm,hsumGrad.ae_eq hgradAE.symm,?_⟩
    have hweakSections (j : Fin N) :
        (∀ᵐ t ∂volume.restrict (Ioo b' c), PParabolic.FunctionSpaces.HasWeakGradientOn (Ej j)
          (fun x => u j (x,t)) (fun x i => g j (x,t) i)) := (hEenergy j).weakGradient
    have hboundedEj (j : Fin N) : Bornology.IsBounded (Ej j) := by
      have hc := hcompcompact j
      rw [hclEj j] at hc
      have himage : IsCompact ((closure (Ej j) ×ˢ Icc b' c).image Prod.fst) :=
        hc.image continuous_fst
      have heq : (closure (Ej j) ×ˢ Icc b' c).image Prod.fst = closure (Ej j) := by
        ext x
        constructor
        · rintro ⟨z,⟨hz,_⟩,rfl⟩
          exact hz
        · intro hx
          exact ⟨(x,b'),⟨hx,left_mem_Icc.mpr hbc.le⟩,rfl⟩
      have hproj : IsCompact (closure (Ej j)) := by
        rw [← heq]
        exact himage
      exact hproj.isBounded.subset subset_closure
    have hvalueSections (j : Fin N) :
        (∀ᵐ t ∂volume.restrict (Ioo b' c),
          MemLp (fun x => u j (x,t)) p.q (volume.restrict (Ej j))) := by
      exact @PParabolic.Analysis.Internal.ae_memLp_sections (PParabolic.Space n) ℝ ℝ _ _ _
        (volume.restrict (Ej j)) (volume.restrict (Ioo b' c))
        (isFiniteMeasure_restrict.mpr (hboundedEj j).measure_lt_top.ne)
        (isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne)
        p (fun z => u j z) (hEenergy j).value_memLp
    have hgradientSections (j : Fin N) :
        (∀ᵐ t ∂volume.restrict (Ioo b' c),
          MemLp (fun x => g j (x,t)) p.q (volume.restrict (Ej j))) := by
      exact @PParabolic.Analysis.Internal.ae_memLp_sections (PParabolic.Space n) ℝ (PParabolic.HilbertVec n) _ _ _
        (volume.restrict (Ej j)) (volume.restrict (Ioo b' c))
        (isFiniteMeasure_restrict.mpr (hboundedEj j).measure_lt_top.ne)
        (isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne)
        p (g j) (hEenergy j).gradient_memLp
    have hall : ∀ᵐ t ∂volume.restrict (Ioo b' c), ∀ j,
        PParabolic.FunctionSpaces.HasWeakGradientOn (Ej j) (fun x => u j (x,t)) (fun x i => g j (x,t) i) ∧
        MemLp (fun x => u j (x,t)) p.q (volume.restrict (Ej j)) ∧
        (∀ i, MemLp (fun x => g j (x,t) i) p.q (volume.restrict (Ej j))) := by
      apply ae_all_iff.mpr
      intro j
      filter_upwards [hweakSections j,hvalueSections j,hgradientSections j] with t hweak hu hgrad
      exact ⟨hweak,hu,fun i => hgrad.eval_piLp i⟩
    filter_upwards [hall,ae_restrict_mem isOpen_Ioo.measurableSet] with t ht htc
    let uPiece (j : Fin N) : PParabolic.Space n → ℝ := (Ej j).indicator (fun x => u j (x,t))
    let gPiece (j : Fin N) : PParabolic.Space n → PParabolic.Space n := fun x i => (Ej j).indicator (fun y => g j (y,t) i) x
    have huPiece (j : Fin N) : PParabolic.FunctionSpaces.Internal.MemLpOn E p.q (uPiece j) := by
      change MemLp (uPiece j) p.q (volume.restrict E)
      rw [memLp_indicator_iff_restrict (hEjopen j).measurableSet.nullMeasurableSet]
      have hres : (volume.restrict E).restrict (Ej j) = volume.restrict (Ej j) := by
        rw [Measure.restrict_restrict (hEjopen j).measurableSet]
        congr 1
        exact Set.inter_eq_left.mpr (hEjsub j)
      rw [hres]
      exact (ht j).2.1
    have hgPiece (j : Fin N) : PParabolic.FunctionSpaces.Internal.GradMemLpOn E p.q (gPiece j) := by
      intro i
      change MemLp (fun x => gPiece j x i) p.q (volume.restrict E)
      rw [memLp_indicator_iff_restrict (hEjopen j).measurableSet.nullMeasurableSet]
      have hres : (volume.restrict E).restrict (Ej j) = volume.restrict (Ej j) := by
        rw [Measure.restrict_restrict (hEjopen j).measurableSet]
        congr 1
        exact Set.inter_eq_left.mpr (hEjsub j)
      rw [hres]
      exact (ht j).2.2 i
    have hwPiece (j : Fin N) : PParabolic.FunctionSpaces.HasWeakGradientOn E (uPiece j) (gPiece j) := by
      apply HasWeakGradientOn.indicator_component (hEjopen j) (hEjsub j) (hEjDclosure j)
      exact (ht j).1
    have hsumWeak := weakGradient_finset_sum hE p Finset.univ uPiece gPiece
      (fun j _ => huPiece j) (fun j _ => hgPiece j) (fun j _ => hwPiece j)
    have hvalueOn (x : PParabolic.Space n) (hx : x ∈ E) :
        v (x,t) = Finset.univ.sum (fun j => uPiece j x) := by
      obtain ⟨j,hj⟩ := mem_iUnion.mp (hEtoD (subset_closure hx))
      have hzt : (x,t) ∈ PParabolic.spaceTimeCylinder E b' c := ⟨hx,htc⟩
      have htQ : t ∈ Ioo a b := (hsub (subset_closure hzt)).2
      have hcomp := hval j (x,t) ⟨hj,⟨htQ.1.le,htQ.2.le⟩⟩
      have hactive : x ∈ Ej j := ⟨hx,hj⟩
      rw [Finset.sum_eq_single j]
      · simpa [uPiece,hactive] using hcomp
      · intro i hi hij
        have hnot : x ∉ Ej i := by
          intro hxi
          exact (Set.disjoint_left.mp (hdisjoint hij)) hxi.2 hj
        simp [uPiece,hnot]
      · simp
    have hgradOn (x : PParabolic.Space n) (hx : x ∈ E) (k : Fin n) :
        G (x,t) k = Finset.univ.sum (fun j => gPiece j x k) := by
      have hzt : (x,t) ∈ PParabolic.spaceTimeCylinder E b' c := ⟨hx,htc⟩
      have htQ : t ∈ Ioo a b := (hsub (subset_closure hzt)).2
      obtain ⟨j,hj⟩ := mem_iUnion.mp (hEtoD (subset_closure hx))
      have hactive : x ∈ Ej j := ⟨hx,hj⟩
      have hqj : (x,t) ∈ Qj j := ⟨hj,htQ⟩
      change (Finset.univ.sum (fun i => (Qj i).indicator (g i) (x,t))) k = _
      simp only [WithLp.ofLp_sum, Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro i hi
      by_cases hij : i = j
      · subst i
        simp [gPiece,Qj,hactive,hqj]
      · have hnotE : x ∉ Ej i := by
          intro hxi
          exact (Set.disjoint_left.mp (hdisjoint hij)) hxi.2 hj
        have hnotQ : (x,t) ∉ Qj i := by
          intro hzQ
          exact (Set.disjoint_left.mp (hdisjoint hij)) hzQ.1 hj
        simp [gPiece,Qj,hnotE,hnotQ]
    have hvalueEq : (fun x => Finset.univ.sum (fun j => uPiece j x)) =ᵐ[volume.restrict E]
        (fun x => v (x,t)) := by
      filter_upwards [ae_restrict_mem hE.measurableSet] with x hx
      exact (hvalueOn x hx).symm
    have hgradEq (i : Fin n) :
        (fun x => Finset.univ.sum (fun j => gPiece j x i)) =ᵐ[volume.restrict E]
          (fun x => G (x,t) i) := by
      filter_upwards [ae_restrict_mem hE.measurableSet] with x hx
      exact (hgradOn x hx i).symm
    exact PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae hvalueEq hgradEq hsumWeak
  constructor
  · refine ⟨hvcont.aestronglyMeasurable.mono_measure (Measure.restrict_le_self),?_⟩
    intro E hE b' c hbc hcompact hsub
    obtain ⟨z,hz,hzu⟩ := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.exists_profile (h := (hlocal E hE b' c hbc hcompact hsub)) hE
      ((hcompact.isBounded.subset subset_closure).fst_of_prod (nonempty_Ioo.mpr hbc)))
    exact ⟨z,hz,by filter_upwards [hzu] with t ht; exact ht.1⟩
  · exact ⟨hGmeas,hlocal⟩

end Wiener.Comparison

end

-- Inlined byte-preserved proof bodies from ContinuousPatch.
section
noncomputable section
open Set Wiener
open scoped Topology
namespace Wiener.Comparison

/-- Continuous finite patching uses one extension of the original boundary
datum. The component traces agree on every touching closure point. -/
private theorem exists_continuous_finite_component_patch {n N : ℕ} (a b : ℝ) (hab : a < b)
    (C : Fin N → Set (PParabolic.Space n)) (hopen : ∀ j, IsOpen (C j))
    (hbounded : ∀ j, Bornology.IsBounded (C j))
    (hdisjoint : Pairwise (fun i j => Disjoint (C i) (C j)))
    (f : ContinuousMap {z : PParabolic.Space n × ℝ // z ∈
      (closure (⋃ j, C j) ×ˢ {a}) ∪ (frontier (⋃ j, C j) ×ˢ Icc a b)} ℝ)
    (u : Fin N → PParabolic.Space n × ℝ → ℝ)
    (huC : ∀ j, ContinuousOn (u j) (closure (C j) ×ˢ Icc a b))
    (huB : ∀ j (z : ↥((closure (C j) ×ˢ {a}) ∪ (frontier (C j) ×ˢ Icc a b))),
      u j z.val = f ⟨z.val, by
        rcases z.property with hb | hl
        · exact Or.inl ⟨closure_mono (subset_iUnion C j) hb.1, hb.2⟩
        · exact Or.inr ⟨finite_disjoint_open_frontier_subset C hopen hdisjoint j hl.1, hl.2⟩⟩) :
    ∃ v : ContinuousMap (PParabolic.Space n × ℝ) ℝ,
      ContinuousOn v (closure (⋃ j, C j) ×ˢ Icc a b) ∧
      (∀ z (hz : z ∈ (closure (⋃ j, C j) ×ˢ {a}) ∪
        (frontier (⋃ j, C j) ×ˢ Icc a b)), v z = f ⟨z, hz⟩) ∧
      ∀ j (z : PParabolic.Space n × ℝ) (_hz : z ∈ C j ×ˢ Icc a b), v z = u j z := by
  classical
  let D := ⋃ j, C j
  let K := closure D ×ˢ Icc a b
  let P := (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b)
  have hDb : Bornology.IsBounded D := Bornology.isBounded_iUnion.mpr hbounded
  have hK : IsCompact K := hDb.isCompact_closure.prod isCompact_Icc
  have hP : IsClosed P := by
    dsimp [P]
    exact (isClosed_closure.prod isClosed_singleton).union
      (isClosed_frontier.prod isClosed_Icc)
  obtain ⟨F, hFext⟩ := ContinuousMap.exists_extension
    hP.isClosedEmbedding_subtypeVal f
  have hF (z : P) : F z.val = f z := by
    have h := congrArg (fun q : C(P, ℝ) => q z) hFext
    simpa using h
  have hfront (j : Fin N) : frontier (C j) ⊆ frontier D :=
    finite_disjoint_open_frontier_subset C hopen hdisjoint j
  have hCclosure (j : Fin N) : closure (C j) ⊆ closure D :=
    closure_mono (subset_iUnion C j)
  let Kj (j : Fin N) := closure (C j) ×ˢ Icc a b
  let Pj (j : Fin N) := (closure (C j) ×ˢ {a}) ∪ (frontier (C j) ×ˢ Icc a b)
  have hPj (j : Fin N) : Pj j ⊆ P := by
    rintro z (hbz | hlz)
    · exact Or.inl ⟨hCclosure j hbz.1, hbz.2⟩
    · exact Or.inr ⟨hfront j hlz.1, hlz.2⟩
  have hKjclosed (j : Fin N) : IsClosed (Kj j) :=
    isClosed_closure.prod isClosed_Icc
  have hKj (j : Fin N) : IsCompact (Kj j) :=
    (hbounded j).isCompact_closure.prod isCompact_Icc
  let S (j : Fin N) : Set K := {z | z.val ∈ Kj j}
  let g (j : Fin N) (z : K) : ℝ := u j z.val - F z.val
  let w (j : Fin N) : K → ℝ := (S j).piecewise (g j) (fun _ => 0)
  have hSclosed (j : Fin N) : IsClosed (S j) :=
    (hKjclosed j).preimage continuous_subtype_val
  have hgcont (j : Fin N) : ContinuousOn (g j) (S j) := by
    have huval : ContinuousOn (fun z : K => u j z.val) (S j) := by
      apply (huC j).comp continuous_subtype_val.continuousOn
      intro z hz
      exact hz
    have hFval : ContinuousOn (fun z : K => F z.val) univ :=
      F.continuous.comp continuous_subtype_val |>.continuousOn
    exact huval.sub (hFval.mono (subset_univ _))
  have hwcont (j : Fin N) : Continuous (w j) := by
    have hinside : IsOpen {z : K | z.val.1 ∈ C j} :=
      (hopen j).preimage (continuous_fst.comp continuous_subtype_val)
    have hinsideS : {z : K | z.val.1 ∈ C j} ⊆ S j := by
      intro z hz
      exact ⟨subset_closure hz, z.property.2⟩
    have hmatch : ∀ z ∈ (univ : Set K) ∩ frontier (S j), g j z = 0 := by
      intro z hz
      have hfrontz := hz.2
      have hzS : z ∈ S j := (hSclosed j).frontier_subset hfrontz
      have hznot : z ∉ interior (S j) := by
        have h := hfrontz
        simp only [frontier, mem_sdiff] at h
        exact h.2
      have hxnot : z.val.1 ∉ C j := by
        intro hx
        exact hznot ((interior_maximal hinsideS hinside) hx)
      have hxfront : z.val.1 ∈ frontier (C j) := by
        rw [(hopen j).frontier_eq]
        exact ⟨hzS.1, hxnot⟩
      dsimp [g]
      have hzPglobal : z.val ∈ P :=
        Or.inr ⟨hfront j hxfront, hzS.2⟩
      have heq := hF ⟨z.val, hzPglobal⟩
      have huTrace : u j z.val = f ⟨z.val, hzPglobal⟩ := by
        have h := huB j (⟨z.val, Or.inr ⟨hxfront, hzS.2⟩⟩)
        simpa using h
      calc
        u j z.val - F z.val = f ⟨z.val, hzPglobal⟩ - F z.val := by rw [huTrace]
        _ = 0 := by rw [heq]; ring
    have hSclosure (j : Fin N) : closure (S j) = S j := (hSclosed j).closure_eq
    have hgclosure : ContinuousOn (g j) (univ ∩ closure (S j)) := by
      simpa [hSclosure j] using hgcont j
    have hpiece : ContinuousOn ((S j).piecewise (g j) (fun _ => 0)) univ :=
      ContinuousOn.piecewise (s := univ) (t := S j) hmatch
        hgclosure
        continuousOn_const
    exact continuousOn_univ.mp hpiece
  let W : Fin N → C(K, ℝ) := fun j => ⟨w j, hwcont j⟩
  let Fk : C(K, ℝ) := ⟨fun z => F z.val, F.continuous.comp continuous_subtype_val⟩
  let Vk : C(K, ℝ) := ⟨fun z => Fk z + ∑ j, W j z,
    Fk.continuous.add (continuous_finsetSum _ (fun j _ => (W j).continuous))⟩
  obtain ⟨V, hVext⟩ := ContinuousMap.exists_extension
    hK.isClosed.isClosedEmbedding_subtypeVal Vk
  have hVres (z : K) : V z = Vk z := by
    have h := congrArg (fun q : C(K, ℝ) => q z) hVext
    simpa using h
  have hDcl (j : Fin N) : D ∩ closure (C j) ⊆ C j :=
    finite_disjoint_open_closure_intersection C hopen hdisjoint j
  have hVcomponent (j : Fin N) (z : PParabolic.Space n × ℝ)
      (hz : z ∈ C j ×ˢ Icc a b) : V z = u j z := by
    have hzK : z ∈ K := ⟨hCclosure j (subset_closure hz.1), hz.2⟩
    have hz' : (⟨z, hzK⟩ : K) ∈ S j := by
      change z ∈ Kj j
      exact ⟨subset_closure hz.1, hz.2⟩
    have hzero (i : Fin N) (hij : i ≠ j) : W i ⟨z, hzK⟩ = 0 := by
      have hxnot : z.1 ∉ closure (C i) := by
        intro hx
        have hxCi : z.1 ∈ C i := hDcl i ⟨subset_iUnion C j hz.1, hx⟩
        exact (Set.disjoint_left.mp (hdisjoint (Ne.symm hij))) hz.1 hxCi
      have hnotK : z ∉ Kj i := fun h => hxnot h.1
      change (if (⟨z, hzK⟩ : K) ∈ S i then g i ⟨z, hzK⟩ else 0) = 0
      have hnotS : (⟨z, hzK⟩ : K) ∉ S i := by
        change z ∉ Kj i
        exact hnotK
      rw [if_neg hnotS]
    have hWj : W j ⟨z, hzK⟩ = u j z - F z := by
      change (if (⟨z, hzK⟩ : K) ∈ S j then g j ⟨z, hzK⟩ else 0) = _
      rw [if_pos hz']
    have hsum : (∑ i, W i ⟨z, hzK⟩) = u j z - F z := by
      rw [Finset.sum_eq_single j]
      · exact hWj
      · intro i hi hij
        exact hzero i hij
      · simp
    have hext := hVres ⟨z, hzK⟩
    change V z = F z + (∑ i, W i ⟨z, hzK⟩) at hext
    rw [hsum] at hext
    linarith
  have hVboundary (z : PParabolic.Space n × ℝ) (hz : z ∈ P) : V z = f ⟨z, hz⟩ := by
    have hzK : z ∈ K := by
      rcases hz with hbz | hlz
      · refine ⟨hbz.1, ?_⟩
        rw [hbz.2]
        exact ⟨le_rfl, hab.le⟩
      · exact ⟨frontier_subset_closure hlz.1, hlz.2⟩
    have hzero (j : Fin N) : W j ⟨z, hzK⟩ = 0 := by
      by_cases hj : z ∈ Kj j
      · have hxcl : z.1 ∈ closure (C j) := hj.1
        have htrace : u j z = F z := by
          rcases hz with hbz | hlz
          · have hzPglobal : z ∈ P := Or.inl ⟨hCclosure j hxcl, hbz.2⟩
            have huTrace : u j z = f ⟨z, hzPglobal⟩ := by
              have h := huB j (⟨z, Or.inl ⟨hxcl, hbz.2⟩⟩)
              simpa using h
            calc
              u j z = f ⟨z, hzPglobal⟩ := huTrace
              _ = F z := (hF ⟨z, hzPglobal⟩).symm
          · have hxnotD : z.1 ∉ D := by
              have hfrontD := hlz.1
              rw [(isOpen_iUnion hopen).frontier_eq] at hfrontD
              exact hfrontD.2
            have hxnot : z.1 ∉ C j := fun h => hxnotD (subset_iUnion C j h)
            have hxfront : z.1 ∈ frontier (C j) := by
              rw [(hopen j).frontier_eq]
              exact ⟨hxcl, hxnot⟩
            have hzPglobal : z ∈ P := Or.inr ⟨hfront j hxfront, hlz.2⟩
            have huTrace : u j z = f ⟨z, hzPglobal⟩ := by
              have h := huB j (⟨z, Or.inr ⟨hxfront, hlz.2⟩⟩)
              simpa using h
            calc
              u j z = f ⟨z, hzPglobal⟩ := huTrace
              _ = F z := (hF ⟨z, hzPglobal⟩).symm
        simp [W, w, S, g, hj, htrace]
      · simp [W, w, S, hj]
    have hext := hVres ⟨z, hzK⟩
    change V z = F z + (∑ j, W j ⟨z, hzK⟩) at hext
    have hsum : (∑ j, W j ⟨z, hzK⟩) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      exact hzero j
    rw [hsum, add_zero, hF ⟨z, hz⟩] at hext
    exact hext
  refine ⟨V, V.continuous.continuousOn, hVboundary, hVcomponent⟩

end Wiener.Comparison

end

-- Inlined byte-preserved proof bodies from WeakEquationGlue.
section
noncomputable section
open Set MeasureTheory Wiener.LocalEnergy.Weak Wiener.SobolevFoundations
open scoped Topology ContDiff
namespace Wiener.Comparison

private theorem finite_union_component_complement_open {n N : ℕ}
    (C : Fin N → Set (PParabolic.Space n)) (hopen : ∀ j, IsOpen (C j))
    (hdisjoint : Pairwise (fun i j => Disjoint (C i) (C j)))
    (j : Fin N) : IsOpen ((⋃ i, C i) \ C j) := by
  have hdiff : (⋃ i, C i) \ C j = ⋃ i : {i : Fin N // i ≠ j}, C i.1 := by
    ext x
    constructor
    · rintro ⟨hx,hxnot⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      have hij : i ≠ j := by
        intro h
        subst i
        exact hxnot hi
      exact mem_iUnion.mpr ⟨⟨i,hij⟩,hi⟩
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      refine ⟨mem_iUnion.mpr ⟨i.1,hi⟩,?_⟩
      intro hj
      exact (Set.disjoint_left.mp (hdisjoint i.2)) hi hj
  rw [hdiff]
  exact isOpen_iUnion fun i => hopen i.1

/-- Glue the weak equation over a finite disjoint union. Each global test is
localized to the compact part of its support in one open component. -/
private theorem finite_disjoint_weak_solution_glue {n N : ℕ} (p : PParabolic.Exponent)
    (C : Fin N → Set (PParabolic.Space n)) (hopen : ∀ j, IsOpen (C j))
    (hbounded : ∀ j, Bornology.IsBounded (C j))
    (hdisjoint : Pairwise (fun i j => Disjoint (C i) (C j)))
    (a b : ℝ) (hab : a < b) (u : Fin N → PParabolic.Space n × ℝ → ℝ)
    (hsol : ∀ j, PParabolic.IsWeakSolution p (C j ×ˢ Ioo a b) (u j))
    (v : PParabolic.Space n × ℝ → ℝ) (hvcont : Continuous v)
    (hval : ∀ j z, z ∈ C j ×ˢ Icc a b → v z = u j z) :
    let D := ⋃ j, C j
    let Q := D ×ˢ Ioo a b
    PParabolic.IsWeakSolution p Q v := by
  classical
  let D : Set (PParabolic.Space n) := ⋃ j, C j
  let Q : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo a b
  let Qj (j : Fin N) : Set (PParabolic.Space n × ℝ) := C j ×ˢ Ioo a b
  let g : Fin N → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun j => Classical.choose (hsol j).2
  have hg (j : Fin N) : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (Qj j) (u j) (g j) :=
    (Classical.choose_spec (hsol j).2).1
  have hequation (j : Fin N) (φ : PParabolic.Analysis.smoothTestSubmodule (Qj j)) :
      (∫ z in Qj j, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (u j) (g j) φ z) = 0 :=
    (Classical.choose_spec (hsol j).2).2 φ
  have hDopen : IsOpen D := isOpen_iUnion hopen
  have hQopen : IsOpen Q := hDopen.prod isOpen_Ioo
  have hQjopen (j : Fin N) : IsOpen (Qj j) := (hopen j).prod isOpen_Ioo
  have hQjsub (j : Fin N) : Qj j ⊆ Q := by
    intro z hz
    exact ⟨mem_iUnion.mpr ⟨j,hz.1⟩,hz.2⟩
  have hjoined := finite_disjoint_local_energy_glue p C hopen hbounded hdisjoint a b hab
    u v hvcont hval g hg
  have hBS : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p Q v := by
    simpa [D,Q] using hjoined.1
  have hGcoh : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q v
      (fun z => Finset.univ.sum (fun j => (Qj j).indicator (g j) z)) := by
    simpa [D,Q,Qj] using hjoined.2
  let G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
    Finset.univ.sum (fun j => (Qj j).indicator (g j) z)
  have hGmeas : AEStronglyMeasurable G (volume.restrict Q) := by
    exact hGcoh.1
  have hGlocal : ∀ (E : Set (PParabolic.Space n)), IsOpen E → ∀ b' c : ℝ, b' < c →
      IsCompact (closure (PParabolic.spaceTimeCylinder E b' c)) → closure (PParabolic.spaceTimeCylinder E b' c) ⊆ Q →
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p E b' c v G := by
    intro E hE b' c hbc hcompact hsub
    exact hGcoh.2 E hE b' c hbc hcompact hsub
  obtain ⟨G₀,hG₀,hG₀local,hG₀int,hGuniq⟩ :=
    PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p hQopen v hBS
  have hIntegrable (φ : PParabolic.Analysis.smoothTestSubmodule Q) :
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ) (volume.restrict Q) := by
    exact ((hGuniq G hGmeas hGlocal).2 φ φ.property.1 φ.property.2.1 φ.property.2.2).1
  have hGcomponent (j : Fin N) (z : PParabolic.Space n × ℝ) (hz : z ∈ Qj j) :
      G z = g j z := by
    change Finset.univ.sum (fun i => (Qj i).indicator (g i) z) = g j z
    rw [Finset.sum_eq_single j]
    · simp [Qj,hz]
    · intro i hi hij
      have hnot : z ∉ Qj i := by
        intro hzi
        exact (Set.disjoint_left.mp (hdisjoint hij)) hzi.1 hz.1
      simp [Qj,hnot]
    · simp
  have hEquation (φ : PParabolic.Analysis.smoothTestSubmodule Q) :
      (∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ z) = 0 := by
    let K : Set (PParabolic.Space n × ℝ) := tsupport (φ : PParabolic.Space n × ℝ → ℝ)
    have hKcompact : IsCompact K := φ.property.2.1.isCompact
    have hKclosed : IsClosed K := φ.property.2.1.isClosed
    have hKsub : K ⊆ Q := φ.property.2.2
    have hQmeas : MeasurableSet Q := hQopen.measurableSet
    have hQjmeas (j : Fin N) : MeasurableSet (Qj j) := (hQjopen j).measurableSet
    have hQminus (j : Fin N) : IsOpen (Q \ Qj j) := by
      have heq : Q \ Qj j = (D \ C j) ×ˢ Ioo a b := by
        ext z
        constructor
        · rintro ⟨⟨hzD,hzt⟩,hnot⟩
          refine ⟨⟨hzD,?_⟩,hzt⟩
          intro hzj
          exact hnot ⟨hzj,hzt⟩
        · rintro ⟨⟨hzD,hnot⟩,hzt⟩
          refine ⟨⟨hzD,hzt⟩,?_⟩
          rintro ⟨hzj,_⟩
          exact hnot hzj
      rw [heq]
      exact (finite_union_component_complement_open C hopen hdisjoint j).prod isOpen_Ioo
    have hcomponentInt (j : Fin N) :
        (∫ z in Qj j, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ z) = 0 := by
      let S : Set (PParabolic.Space n × ℝ) := K ∩ Qj j
      have hSeq : S = K ∩ (Q \ Qj j)ᶜ := by
        ext z
        constructor
        · rintro ⟨hzK,hzj⟩
          refine ⟨hzK,?_⟩
          rintro ⟨hzQ,hznot⟩
          exact hznot hzj
        · rintro ⟨hzK,hznotDiff⟩
          have hzQ : z ∈ Q := hKsub hzK
          have hzj : z ∈ Qj j := by
            by_contra hznot
            exact hznotDiff ⟨hzQ,hznot⟩
          exact ⟨hzK,hzj⟩
      have hSclosed : IsClosed S := hSeq ▸ hKclosed.inter (hQminus j).isClosed_compl
      have hScompact : IsCompact S := hKcompact.of_isClosed_subset hSclosed inter_subset_left
      have hSsub : S ⊆ Qj j := inter_subset_right
      obtain ⟨χ,hχ,hχc,hχs,_,hχone⟩ := PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hScompact
        (hQjopen j) hSsub
      let ψ : PParabolic.Space n × ℝ → ℝ := χ * φ
      have hψ : ContDiff ℝ ∞ ψ := hχ.mul φ.property.1
      have hψc : HasCompactSupport ψ := hχc.mul_right
      have hψs : tsupport ψ ⊆ Qj j := tsupport_mul_subset_left.trans hχs
      let ψj : PParabolic.Analysis.smoothTestSubmodule (Qj j) := ⟨ψ,hψ,hψc,hψs⟩
      have hderiv (z : PParabolic.Space n × ℝ) (hz : z ∈ Qj j) :
          fderiv ℝ ψ z = fderiv ℝ φ.val z := by
        by_cases hzK : z ∈ K
        · have hzS : z ∈ S := ⟨hzK,hz⟩
          have hχevent : χ =ᶠ[𝓝 z] (fun _ => (1:ℝ)) :=
            (eventually_nhdsSet_iff_forall.1 hχone) z hzS
          have hloc : ψ =ᶠ[𝓝 z] φ.val := by
            filter_upwards [hχevent] with w hw
            simp [ψ,hw]
          exact hloc.fderiv_eq
        · have hloc : ψ =ᶠ[𝓝 z] φ.val := by
            filter_upwards [hKclosed.isOpen_compl.mem_nhds (by simpa using hzK)] with w hw
            have hφzero : φ.val w = 0 := image_eq_zero_of_notMem_tsupport hw
            simp [ψ,hφzero]
          exact hloc.fderiv_eq
      have htestTime (z : PParabolic.Space n × ℝ) (hz : z ∈ Qj j) :
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ z = PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z := by
        change fderiv ℝ ψ z (0,1) = fderiv ℝ φ.val z (0,1)
        exact congrArg (fun L => L (0,1)) (hderiv z hz)
      have htestSpace (z : PParabolic.Space n × ℝ) (hz : z ∈ Qj j) :
          PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ z = PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z := by
        apply PiLp.ext
        intro i
        change fderiv ℝ ψ z (PParabolic.FunctionSpaces.Internal.basisVec i,0) = fderiv ℝ φ.val z (PParabolic.FunctionSpaces.Internal.basisVec i,0)
        exact congrArg (fun L => L (PParabolic.FunctionSpaces.Internal.basisVec i,0)) (hderiv z hz)
      have hpoint (z : PParabolic.Space n × ℝ) (hz : z ∈ Qj j) :
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ.val z = PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (u j) (g j) ψ z := by
        have hvz : v z = u j z := hval j z ⟨hz.1,⟨hz.2.1.le,hz.2.2.le⟩⟩
        have hgz : G z = g j z := hGcomponent j z hz
        simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,hvz,hgz]
        rw [← htestTime z hz,← htestSpace z hz]
      have hsetint :
          (∫ z in Qj j, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ.val z) =
          (∫ z in Qj j, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (u j) (g j) ψ z) := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (hQjmeas j)] with z hz
        exact hpoint z hz
      rw [hsetint]
      exact hequation j ψj
    have hindicatorInt (j : Fin N) :
        Integrable ((Qj j).indicator (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ.val)) volume := by
      have hlocalInt : Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ.val) (volume.restrict (Qj j)) :=
        (hIntegrable φ).mono_measure (Measure.restrict_mono (hQjsub j) le_rfl)
      exact (integrable_indicator_iff (hQjmeas j)).2 hlocalInt
    have hsumIndicator (z : PParabolic.Space n × ℝ) :
        Q.indicator (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ.val) z =
          Finset.univ.sum (fun j => (Qj j).indicator (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ.val) z) := by
      by_cases hz : z ∈ Q
      · obtain ⟨j,hj⟩ := mem_iUnion.mp hz.1
        rw [Set.indicator_of_mem hz]
        rw [Finset.sum_eq_single j]
        · simp [Qj,hj,hz.2]
        · intro i hi hij
          have hnot : z ∉ Qj i := by
            intro hzi
            exact (Set.disjoint_left.mp (hdisjoint hij)) hzi.1 hj
          simp [hnot]
        · simp
      · have hnot (j : Fin N) : z ∉ Qj j := by
          intro hzj
          exact hz ⟨mem_iUnion.mpr ⟨j,hzj.1⟩,hzj.2⟩
        simp [hz,hnot]
    calc
      (∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ.val z) =
          ∫ z, Q.indicator (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ.val) z :=
        (integral_indicator hQmeas).symm
      _ = ∫ z, Finset.univ.sum (fun j => (Qj j).indicator (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ.val) z) := by
        congr 1
        funext z
        exact hsumIndicator z
      _ = ∑ j, ∫ z, (Qj j).indicator (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ.val) z :=
        integral_finsetSum Finset.univ (fun j _ => hindicatorInt j)
      _ = ∑ j, ∫ z in Qj j, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ.val z := by
        simp_rw [integral_indicator (hQjmeas _)]
      _ = 0 := by simp [hcomponentInt]
  refine ⟨hBS,G,hGcoh,?_⟩
  intro φ
  exact hEquation φ

end Wiener.Comparison

end

namespace Wiener.Comparison
section
open scoped Topology

/-- Dirichlet data on a finite union are one continuous function on the full parabolic boundary.
The components may touch at their boundaries. -/
theorem _root_.PParabolic.Dirichlet.Internal.Comparison.finite_disjoint_lipschitz_dirichlet_source {n N : ℕ}
    (_hn : 2 ≤ n) (p : PParabolic.Exponent)
    (_hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (C : Fin N → Set (PParabolic.Space n))
    (_hopen : ∀ j, IsOpen (C j)) (_hbounded : ∀ j, Bornology.IsBounded (C j))
    (_hconnected : ∀ j, IsConnected (C j))
    (_hlipschitz : ∀ j, PParabolic.Analysis.HasLipschitzBoundary (C j))
    (_hdisjoint : Pairwise (fun i j => Disjoint (C i) (C j)))
    (a b : ℝ) (_hab : a < b) :
    let D := ⋃ j, C j
    let Q := D ×ˢ Ioo a b
    let K := closure D ×ˢ Icc a b
    let P := (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b)
    (∀ f : C(P, ℝ), ∃ u : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn u K ∧ PParabolic.IsWeakSolution p Q u ∧
      (∀ (z : PParabolic.Space n × ℝ) (hz : z ∈ P), u z = f ⟨z, hz⟩) ∧
      ∀ v : PParabolic.Space n × ℝ → ℝ, ContinuousOn v K →
        PParabolic.IsWeakSolution p Q v →
        (∀ (z : PParabolic.Space n × ℝ) (hz : z ∈ P), v z = f ⟨z, hz⟩) →
        ∀ z ∈ K, v z = u z) ∧
    (∀ u v : PParabolic.Space n × ℝ → ℝ, ContinuousOn u K → ContinuousOn v K →
      PParabolic.IsWeakSolution p Q u →
      PParabolic.IsWeakSolution p Q v →
      (∀ z ∈ P, u z ≤ v z) → ∀ z ∈ K, u z ≤ v z) := by
  dsimp only
  have hnreal : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast _hn
  have hthreshold : 2 * (n : ℝ) / ((n : ℝ) + 1) < 2 := by
    apply (div_lt_iff₀ (by positivity : 0 < (n : ℝ) + 1)).2
    nlinarith
  have hpLow : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val := by
    rcases _hp with ⟨h, _⟩ | h
    · exact h
    · exact hthreshold.trans h
  have hp2 : p.val ≠ 2 := by
    rcases _hp with ⟨_, h⟩ | h
    · exact ne_of_lt h
    · exact ne_of_gt h
  let D : Set (PParabolic.Space n) := ⋃ j, C j
  let Q : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo a b
  let K : Set (PParabolic.Space n × ℝ) := closure D ×ˢ Icc a b
  let P : Set (PParabolic.Space n × ℝ) := (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b)
  have hDopen : IsOpen D := isOpen_iUnion _hopen
  have hDbounded : Bornology.IsBounded D := Bornology.isBounded_iUnion.mpr _hbounded
  have weakToSub (w : PParabolic.Space n × ℝ → ℝ)
      (hw : PParabolic.IsWeakSolution p Q w) :
      PParabolic.IsWeakSubsolution p (PParabolic.spaceTimeCylinder D a b) w := by
    have hw' : PParabolic.IsWeakSolution p (PParabolic.spaceTimeCylinder D a b) w := by
      simpa [PParabolic.spaceTimeCylinder, Q, D] using hw
    rcases hw' with ⟨hlocal, G, hG, heq⟩
    exact ⟨hlocal, G, hG, fun φ _ => (heq φ).le⟩
  have weakToSuper (w : PParabolic.Space n × ℝ → ℝ)
      (hw : PParabolic.IsWeakSolution p Q w) :
      PParabolic.IsWeakSupersolution p (PParabolic.spaceTimeCylinder D a b) w := by
    have hw' : PParabolic.IsWeakSolution p (PParabolic.spaceTimeCylinder D a b) w := by
      simpa [PParabolic.spaceTimeCylinder, Q, D] using hw
    rcases hw' with ⟨hlocal, G, hG, heq⟩
    exact ⟨hlocal, G, hG, fun φ _ => (heq φ).symm.le⟩
  constructor
  · intro f
    classical
    let Kj (j : Fin N) : Set (PParabolic.Space n × ℝ) :=
      closure (C j) ×ˢ Icc a b
    let Pj (j : Fin N) : Set (PParabolic.Space n × ℝ) :=
      (closure (C j) ×ˢ {a}) ∪ (frontier (C j) ×ˢ Icc a b)
    have hPj (j : Fin N) : Pj j ⊆ P := by
      rintro z (hbz | hlz)
      · exact Or.inl ⟨closure_mono (subset_iUnion C j) hbz.1, hbz.2⟩
      · exact Or.inr ⟨Wiener.Comparison.finite_disjoint_open_frontier_subset C _hopen _hdisjoint j hlz.1, hlz.2⟩
    let fj (j : Fin N) : C(Pj j, ℝ) :=
      ⟨fun z => f ⟨z.val, hPj j z.property⟩,
        f.continuous.comp (Continuous.subtype_mk continuous_subtype_val
          (fun z => hPj j z.property))⟩
    have hcomponentUnique (j : Fin N) :
        ∃! uj : C(Kj j, ℝ),
          (∀ (z : Kj j) (hz : z.val ∈ Pj j), uj z = fj j ⟨z.val, hz⟩) ∧
          ∃ v : PParabolic.Space n × ℝ → ℝ,
            PParabolic.IsWeakSolution p (C j ×ˢ Ioo a b) v ∧
            ∀ z : Kj j, v z.val = uj z := by
      exact PParabolic.existsUnique_continuous_dirichlet_lipschitzCylinder _hn p hpLow hp2 (C j)
        (_hopen j) (_hconnected j) (_hbounded j) (_hlipschitz j) a b _hab
        (fj j) (fj j).continuous
    have hcomponentExists (j : Fin N) :
        ∃ uj : C(Kj j, ℝ),
          (∀ (z : Kj j) (hz : z.val ∈ Pj j), uj z = fj j ⟨z.val, hz⟩) ∧
          ∃ v : PParabolic.Space n × ℝ → ℝ,
            PParabolic.IsWeakSolution p (C j ×ˢ Ioo a b) v ∧
            ∀ z : Kj j, v z.val = uj z := by
      obtain ⟨uj, huj, _⟩ := hcomponentUnique j
      exact ⟨uj, huj⟩
    let uc (j : Fin N) : C(Kj j, ℝ) := Classical.choose (hcomponentExists j)
    have huc (j : Fin N) := Classical.choose_spec (hcomponentExists j)
    let u : Fin N → PParabolic.Space n × ℝ → ℝ := fun j => Classical.choose (huc j).2
    have huMapAgree (j : Fin N) : ∀ z : Kj j, u j z.val = uc j z :=
      (Classical.choose_spec (huc j).2).2
    have huC (j : Fin N) : ContinuousOn (u j) (closure (C j) ×ˢ Icc a b) := by
      have heq : (fun z : Kj j => u j z.val) = uc j := by
        funext z
        exact huMapAgree j z
      have huK : Continuous ((Kj j).domRestrict (u j)) := by
        change Continuous (fun z : Kj j => u j z.val)
        rw [heq]
        exact (uc j).continuous
      exact (continuousOn_iff_continuous_domRestrict).2 huK
    have huSol (j : Fin N) :
        PParabolic.IsWeakSolution p (C j ×ˢ Ioo a b) (u j) :=
      (Classical.choose_spec (huc j).2).1
    have huB (j : Fin N) (z : Pj j) : u j z.val = fj j z := by
      have hzK : z.val ∈ Kj j := by
        rcases z.property with hbz | hlz
        · refine ⟨hbz.1, ?_⟩
          rw [hbz.2]
          exact ⟨le_rfl, _hab.le⟩
        · exact ⟨frontier_subset_closure hlz.1, hlz.2⟩
      let zK : Kj j := ⟨z.val, hzK⟩
      calc
        u j z.val = uc j zK := huMapAgree j zK
        _ = fj j z := (huc j).1 zK z.property
    have huBoundary : ∀ j (z : Pj j),
        u j z.val = f ⟨z.val, hPj j z.property⟩ := by
      intro j z
      exact huB j z
    obtain ⟨V, hVcont, hVboundary, hVcomponent⟩ :=
      Wiener.Comparison.exists_continuous_finite_component_patch a b _hab C _hopen _hbounded _hdisjoint
        f u huC huBoundary
    have hVsol : PParabolic.IsWeakSolution p Q V := by
      change PParabolic.IsWeakSolution p (D ×ˢ Ioo a b) V
      exact Wiener.Comparison.finite_disjoint_weak_solution_glue p C _hopen _hbounded _hdisjoint
        a b _hab u huSol V V.continuous hVcomponent
    refine ⟨V, hVcont, hVsol, hVboundary, ?_⟩
    intro v hvcont hvsol hvboundary z hz
    have hVSub := weakToSub v hvsol
    have hVSuper := weakToSuper V hVsol
    have hVle : ∀ z ∈ K, v z ≤ V z :=
      PParabolic.Supersolutions.Internal.Comparison.continuous_local_subsuper_order p D hDopen hDbounded a b _hab
        v V hvcont hVcont hVSub hVSuper (by
          intro y hy
          rw [hvboundary y hy, hVboundary y hy])
    have hleV : ∀ z ∈ K, V z ≤ v z :=
      PParabolic.Supersolutions.Internal.Comparison.continuous_local_subsuper_order p D hDopen hDbounded a b _hab
        V v hVcont hvcont (weakToSub V hVsol) (weakToSuper v hvsol) (by
          intro y hy
          rw [hVboundary y hy, hvboundary y hy])
    exact le_antisymm (hVle z hz) (hleV z hz)
  · intro u v huC hvC huSol hvSol hboundary z hz
    exact PParabolic.Supersolutions.Internal.Comparison.continuous_local_subsuper_order p D hDopen hDbounded a b _hab
      u v huC hvC (weakToSub u huSol) (weakToSuper v hvSol) hboundary z hz

end
end Wiener.Comparison
