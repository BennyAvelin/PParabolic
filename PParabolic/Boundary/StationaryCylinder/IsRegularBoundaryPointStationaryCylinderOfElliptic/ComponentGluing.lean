/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Elliptic.Explicit.SquaredRadialDatum
public import PParabolic.Elliptic.Dirichlet.AffineLoad

import PParabolic.Boundary.StationaryCylinder.IsRegularBoundaryPointStationaryCylinderOfElliptic.ComponentSolutions
import PParabolic.FunctionSpaces.Sobolev.SeparatedComponents
import PParabolic.FunctionSpaces.Sobolev.Restriction.ZeroExtension
import PParabolic.FunctionSpaces.Sobolev.ZeroTraceLinear
import PParabolic.Equation.Operator.Euler.FluxPairing
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.LocallyFinite

/-! Componentwise Sobolev and continuous gluing for the squared elliptic datum. -/

public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology

namespace PParabolic.Internal.TierE.IsRegularBoundaryPointStationaryCylinderOfElliptic

private theorem exists_w10p_sum {n m : ℕ} {U : Set (PParabolic.Space n)}
    (hU : IsOpen U) (p : PParabolic.Exponent)
    (z : Fin m → PParabolic.FunctionSpaces.W10pFunction U p.q) :
    ∃ w : PParabolic.FunctionSpaces.W10pFunction U p.q,
      w.toW1pFunction.toFun = (fun x => ∑ j, (z j).toW1pFunction.toFun x) ∧
      w.toW1pFunction.grad = (fun x i => ∑ j, (z j).toW1pFunction.grad x i) := by
  classical
  have hsum (s : Finset (Fin m)) :
      ∃ w : PParabolic.FunctionSpaces.W10pFunction U p.q,
        w.toW1pFunction.toFun = (fun x => s.sum fun j => (z j).toW1pFunction.toFun x) ∧
        w.toW1pFunction.grad = (fun x i => s.sum fun j => (z j).toW1pFunction.grad x i) := by
    induction s using Finset.induction_on with
    | empty =>
        obtain ⟨w, hwv, hwg⟩ :=
          PParabolic.FunctionSpaces.Internal.exists_w10p_zero U p
        refine ⟨w, ?_, ?_⟩
        · ext x
          simp [hwv]
        · ext x i
          simp [hwg]
    | @insert a s has ih =>
        obtain ⟨w, hwv, hwg⟩ := ih
        obtain ⟨w', hw'v, hw'g⟩ :=
          PParabolic.FunctionSpaces.Internal.exists_w10p_add hU p (z a) w
        refine ⟨w', ?_, ?_⟩
        · funext x
          rw [hw'v]
          change (z a).toW1pFunction.toFun x + w.toW1pFunction.toFun x = _
          rw [hwv, Finset.sum_insert has]
        · funext x i
          rw [hw'g]
          change (z a).toW1pFunction.grad x i + w.toW1pFunction.grad x i = _
          rw [hwg, Finset.sum_insert has]
  obtain ⟨w, hwv, hwg⟩ := hsum Finset.univ
  refine ⟨w, ?_, ?_⟩
  · simpa using hwv
  · simpa using hwg

/-- A fixed finite
collection of separated component solutions has one affine Sobolev witness on
their union. Its value and physical gradient agree almost everywhere with each
of the chosen component witnesses. -/
theorem exists_glued_squared_datum_sobolev {n m : ℕ}
    (p : PParabolic.Exponent)
    (C : Fin m → Set (PParabolic.Space n))
    (hopen : ∀ j, IsOpen (C j))
    (hbounded : ∀ j, Bornology.IsBounded (C j))
    (hdisjoint : ∀ i j, i ≠ j → Disjoint (closure (C i)) (closure (C j)))
    (b : ∀ j, PParabolic.FunctionSpaces.W1pFunction (C j) p.q)
    (v : Fin m → PParabolic.Space n → ℝ)
    (hcomponent : ∀ j,
      PParabolic.Elliptic.Internal.Comparison.HasAffineConstantLoad p (C j) (PParabolic.Elliptic.squaredRadialDatum (n := n)) 0 (b j) ∧
      v j =ᵐ[volume.restrict (C j)] (b j).toFun ∧
      ContinuousOn (v j) (closure (C j)) ∧
      ∀ x ∈ frontier (C j), v j x = PParabolic.Elliptic.squaredRadialDatum x) :
    ∃ B : PParabolic.FunctionSpaces.W1pFunction (⋃ j, C j) p.q,
      PParabolic.Elliptic.Internal.Comparison.HasAffineTrace p (⋃ j, C j)
        (PParabolic.Elliptic.squaredRadialDatum (n := n)) B ∧
      ∀ j,
        B.toFun =ᵐ[volume.restrict (C j)] (b j).toFun ∧
        (fun x => PParabolic.HilbertVec.ofVec (B.grad x)) =ᵐ[volume.restrict (C j)]
          (fun x => PParabolic.HilbertVec.ofVec ((b j).grad x)) := by
  classical
  let U : Set (PParabolic.Space n) := ⋃ j, C j
  let g : PParabolic.Space n → ℝ := PParabolic.Elliptic.squaredRadialDatum (n := n)
  have hUopen : IsOpen U := by
    dsimp [U]
    exact isOpen_iUnion hopen
  have hUbounded : Bornology.IsBounded U := by
    dsimp [U]
    exact Bornology.isBounded_iUnion.mpr hbounded
  obtain ⟨G, hGvalue, _hGphysical⟩ :=
    (PParabolic.Elliptic.squared_radial_datum_spec (n := n)).2.2.2.2.2 p U hUopen hUbounded
  have hGvalue' : G.toFun = g := by
    simpa [g] using hGvalue
  have htrace (j : Fin m) :
      ∃ z : PParabolic.FunctionSpaces.W10pFunction (C j) p.q,
        (b j).toFun =ᵐ[volume.restrict (C j)]
          (fun x => g x + z.toW1pFunction.toFun x) := by
    exact (hcomponent j).1.1
  choose z hz using htrace
  let zext (j : Fin m) : PParabolic.FunctionSpaces.W10pFunction U p.q :=
    PParabolic.FunctionSpaces.DirichletSpace.zeroExtensionWitness
      (hoU := hopen j)
      (Set.subset_iUnion C j) (z j)
  obtain ⟨W, hWvalue, hWgrad⟩ := exists_w10p_sum hUopen p zext
  let B : PParabolic.FunctionSpaces.W1pFunction U p.q := {
    toFun := fun x => G.toFun x + W.toW1pFunction.toFun x
    grad := fun x i => G.grad x i + W.toW1pFunction.grad x i
    memLp := G.memLp.add W.toW1pFunction.memLp
    gradMemLp := fun i => (G.gradMemLp i).add (W.toW1pFunction.gradMemLp i)
    hasWeakGradient := PParabolic.FunctionSpaces.Internal.weakGradient_add_of_memLp
      hUopen p G.memLp W.toW1pFunction.memLp G.gradMemLp W.toW1pFunction.gradMemLp
      G.hasWeakGradient W.toW1pFunction.hasWeakGradient
  }
  have hBtrace :
      PParabolic.Elliptic.Internal.Comparison.HasAffineTrace p U g B := by
    refine ⟨W, ?_⟩
    filter_upwards with x
    simp [B, hGvalue']
  have hvalueMatch (j : Fin m) (x : PParabolic.Space n) (hx : x ∈ C j) :
      B.toFun x = g x + (z j).toW1pFunction.toFun x := by
    have hsum := hWvalue
    change G.toFun x + W.toW1pFunction.toFun x = _
    rw [hGvalue']
    rw [hsum]
    simp only [zext, PParabolic.FunctionSpaces.DirichletSpace.zeroExtensionWitness]
    rw [Finset.sum_eq_single j]
    · simp [indicator_of_mem hx]
    · intro i hi hij
      have hxnot : x ∉ C i := by
        intro hxi
        exact (Set.disjoint_left.mp (hdisjoint i j hij))
          (subset_closure hxi) (subset_closure hx)
      simp [hxnot]
    · simp
  have hgradMatch (j : Fin m) (x : PParabolic.Space n) (hx : x ∈ C j) :
      ∀ i : Fin n, B.grad x i = G.grad x i + (z j).toW1pFunction.grad x i := by
    intro k
    have hsum := congrFun (congrFun hWgrad x) k
    change G.grad x k + W.toW1pFunction.grad x k = _
    rw [hsum]
    simp only [zext, PParabolic.FunctionSpaces.DirichletSpace.zeroExtensionWitness]
    rw [Finset.sum_eq_single j]
    · simp [indicator_of_mem hx]
    · intro i hi hij
      have hxnot : x ∉ C i := by
        intro hxi
        exact (Set.disjoint_left.mp (hdisjoint i j hij))
          (subset_closure hxi) (subset_closure hx)
      simp [hxnot]
    · simp
  have hweakCompare (j : Fin m) :
      PParabolic.FunctionSpaces.HasWeakGradientOn (C j)
        (fun x => G.toFun x + (z j).toW1pFunction.toFun x)
        (fun x i => G.grad x i + (z j).toW1pFunction.grad x i) := by
    exact PParabolic.FunctionSpaces.Internal.weakGradient_add_of_memLp
      (hopen j) p
      (G.memLp.mono_measure (Measure.restrict_mono (Set.subset_iUnion C j) le_rfl))
      (z j).toW1pFunction.memLp
      (fun i => (G.gradMemLp i).mono_measure
        (Measure.restrict_mono (Set.subset_iUnion C j) le_rfl))
      (z j).toW1pFunction.gradMemLp
      (PParabolic.FunctionSpaces.Internal.CompactSobolev.weakGradient_mono
        (Set.subset_iUnion C j) G.hasWeakGradient)
      (z j).toW1pFunction.hasWeakGradient
  have hcomponentGradient (j : Fin m) :
      (fun x => PParabolic.HilbertVec.ofVec ((b j).grad x)) =ᵐ[volume.restrict (C j)]
        (fun x => PParabolic.HilbertVec.ofVec
          (fun i => G.grad x i + (z j).toW1pFunction.grad x i)) := by
    have hBae : (b j).toFun =ᵐ[volume.restrict (C j)]
        (fun x => G.toFun x + (z j).toW1pFunction.toFun x) := by
      filter_upwards [hz j] with x hx
      simpa only [hGvalue'] using hx
    have htransport :
        PParabolic.FunctionSpaces.HasWeakGradientOn (C j)
          (fun x => G.toFun x + (z j).toW1pFunction.toFun x) ((b j).grad) :=
      PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae
        hBae (fun i => Filter.Eventually.of_forall (fun _ => rfl)) (b j).hasWeakGradient
    have hunique := PParabolic.FunctionSpaces.Internal.weakGradient_eq_ae_of_memLp
      p (hopen j) (b j).gradMemLp (fun i =>
        ((G.gradMemLp i).mono_measure
          (Measure.restrict_mono (Set.subset_iUnion C j) le_rfl)).add
          ((z j).toW1pFunction.gradMemLp i))
      htransport (hweakCompare j)
    filter_upwards [ae_all_iff.mpr hunique] with x hx
    congr 1
    funext i
    exact hx i
  refine ⟨B, ?_, ?_⟩
  · simpa [U] using hBtrace
  · intro j
    constructor
    · have hval : B.toFun =ᵐ[volume.restrict (C j)]
          (fun x => g x + (z j).toW1pFunction.toFun x) := by
        filter_upwards [ae_restrict_mem (hopen j).measurableSet] with x hx
        exact hvalueMatch j x hx
      exact hval.trans (hz j).symm
    · have hgrad : (fun x => PParabolic.HilbertVec.ofVec (B.grad x)) =ᵐ[volume.restrict (C j)]
          (fun x => PParabolic.HilbertVec.ofVec
            (fun i => G.grad x i + (z j).toW1pFunction.grad x i)) := by
        filter_upwards [ae_restrict_mem (hopen j).measurableSet] with x hx
        apply congrArg PParabolic.HilbertVec.ofVec
        funext i
        exact hgradMatch j x hx i
      exact hgrad.trans (hcomponentGradient j).symm

private def componentPatchIndex {n m : ℕ}
    (C : Fin m → Set (PParabolic.Space n))
    (hclosure : closure (⋃ k, C k) = ⋃ k, closure (C k))
    (x : PParabolic.Space n) (hx : x ∈ closure (⋃ k, C k)) : Fin m :=
  Classical.choose (Set.mem_iUnion.mp (hclosure ▸ hx))

private theorem component_patch_index_mem {n m : ℕ}
    (C : Fin m → Set (PParabolic.Space n))
    (hclosure : closure (⋃ k, C k) = ⋃ k, closure (C k))
    (x : PParabolic.Space n) (hx : x ∈ closure (⋃ k, C k)) :
    x ∈ closure (C (componentPatchIndex C hclosure x hx)) :=
  Classical.choose_spec (Set.mem_iUnion.mp (hclosure ▸ hx))

private theorem component_patch_index_eq {n m : ℕ}
    (C : Fin m → Set (PParabolic.Space n))
    (hdisjoint : Pairwise (fun i j => Disjoint (closure (C i)) (closure (C j))))
    (x : PParabolic.Space n) (i j : Fin m)
    (hi : x ∈ closure (C i)) (hj : x ∈ closure (C j)) : i = j := by
  by_contra hij
  exact (Set.disjoint_left.mp (hdisjoint hij)) hi hj

/-- Patch one fixed
collection of separated component solutions by their given continuous
representatives, preserving each representative on its component closure and
the squared datum on the frontier of the union. -/
theorem exists_continuous_squared_datum_patch {n m : ℕ} (p : PParabolic.Exponent)
    (C : Fin m → Set (PParabolic.Space n))
    (hCopen : ∀ k, IsOpen (C k))
    (hdisjoint : Pairwise (fun i j => Disjoint (closure (C i)) (closure (C j))))
    (b : ∀ k, PParabolic.FunctionSpaces.W1pFunction (C k) p.q)
    (v : Fin m → PParabolic.Space n → ℝ)
    (hsolution : ∀ k,
      PParabolic.Elliptic.Internal.Comparison.HasAffineConstantLoad p (C k) (PParabolic.Elliptic.squaredRadialDatum (n := n)) 0 (b k) ∧
      v k =ᵐ[volume.restrict (C k)] (b k).toFun ∧
      ContinuousOn (v k) (closure (C k)) ∧
      ∀ x ∈ frontier (C k), v k x = PParabolic.Elliptic.squaredRadialDatum x) :
    ∃ patched : PParabolic.Space n → ℝ,
      ContinuousOn patched (closure (⋃ k, C k)) ∧
      (∀ k, EqOn patched (v k) (closure (C k))) ∧
      ∀ x ∈ frontier (⋃ k, C k),
        patched x = PParabolic.Elliptic.squaredRadialDatum x := by
  classical
  let U : Set (PParabolic.Space n) := ⋃ k, C k
  have hclosure : closure U = ⋃ k, closure (C k) := by
    dsimp [U]
    rw [closure_iUnion_of_finite]
  have hUopen : IsOpen U := by
    dsimp [U]
    exact isOpen_iUnion hCopen
  let patched : PParabolic.Space n → ℝ := fun x =>
    if hx : x ∈ closure U then
      v (componentPatchIndex C hclosure x hx) x
    else 0
  have hpatch_component (k : Fin m) : EqOn patched (v k) (closure (C k)) := by
    intro x hx
    have hxU : x ∈ closure U := by
      rw [hclosure]
      exact Set.mem_iUnion.mpr ⟨k, hx⟩
    have hindex := component_patch_index_mem C hclosure x hxU
    have hindex_eq : componentPatchIndex C hclosure x hxU = k :=
      component_patch_index_eq C hdisjoint x _ k hindex hx
    simp [patched, hxU, hindex_eq]
  have hpatch_cont_component (k : Fin m) :
      ContinuousOn patched (closure (C k)) :=
    (hsolution k).2.2.1.congr (hpatch_component k)
  have hpatch_cont_union : ContinuousOn patched (⋃ k, closure (C k)) :=
    (locallyFinite_of_finite (fun k : Fin m => closure (C k))).continuousOn_iUnion
      (fun _ => isClosed_closure) hpatch_cont_component
  have hpatch_cont : ContinuousOn patched (closure U) := by
    rw [hclosure]
    exact hpatch_cont_union
  refine ⟨patched, hpatch_cont, hpatch_component, ?_⟩
  intro x hx
  rw [hUopen.frontier_eq] at hx
  obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp (hclosure ▸ hx.1)
  have hxnotU : x ∉ U := hx.2
  have hxnotC : x ∉ C k := by
    intro hxC
    exact hxnotU (Set.mem_iUnion.mpr ⟨k, hxC⟩)
  have hxfront : x ∈ frontier (C k) := by
    rw [(hCopen k).frontier_eq]
    exact ⟨hxk, hxnotC⟩
  calc
    patched x = v k x := hpatch_component k hxk
    _ = PParabolic.Elliptic.squaredRadialDatum x := (hsolution k).2.2.2 x hxfront

private theorem finite_glue_load_zero {n m : ℕ}
    (p : PParabolic.Exponent)
    (C : Fin m → Set (PParabolic.Space n))
    (hopen : ∀ j, IsOpen (C j))
    (hbounded : ∀ j, Bornology.IsBounded (C j))
    (hdisjoint : Pairwise (fun i j => Disjoint (closure (C i)) (closure (C j))))
    (b : ∀ j, PParabolic.FunctionSpaces.W1pFunction (C j) p.q)
    (B : PParabolic.FunctionSpaces.W1pFunction (⋃ j, C j) p.q)
    (hBgrad : ∀ j,
      (fun x => PParabolic.HilbertVec.ofVec (B.grad x)) =ᵐ[volume.restrict (C j)]
        (fun x => PParabolic.HilbertVec.ofVec ((b j).grad x)))
    (hload : ∀ j, ∀ φ : PParabolic.FunctionSpaces.W10pFunction (C j) p.q,
      (∫ x in C j,
        inner ℝ
          (PParabolic.Equation.pFlux p
            (PParabolic.HilbertVec.ofVec ((b j).grad x)))
          (PParabolic.HilbertVec.ofVec (φ.toW1pFunction.grad x))) = 0) :
    ∀ w : PParabolic.FunctionSpaces.W10pFunction (⋃ j, C j) p.q,
      (∫ x in ⋃ j, C j,
        inner ℝ
          (PParabolic.Equation.pFlux p
            (PParabolic.HilbertVec.ofVec (B.grad x)))
          (PParabolic.HilbertVec.ofVec (w.toW1pFunction.grad x))) = 0 := by
  intro w
  obtain ⟨ws, hws⟩ := PParabolic.FunctionSpaces.Internal.exists_w10p_restrict_separated_components p C hopen hbounded
    (fun i j hij => hdisjoint hij) w
  have hCdisjoint : Pairwise (fun i j => Disjoint (C i) (C j)) := by
    intro i j hij
    exact (hdisjoint hij).mono subset_closure subset_closure
  let F : PParabolic.Space n → ℝ := fun x =>
    inner ℝ
      (PParabolic.Equation.pFlux p
        (PParabolic.HilbertVec.ofVec (B.grad x)))
      (PParabolic.HilbertVec.ofVec (w.toW1pFunction.grad x))
  have hF : Integrable F (volume.restrict (⋃ j, C j)) := by
    exact PParabolic.Equation.Internal.integrable_pFlux_inner p
      (MemLp.of_eval_piLp B.gradMemLp)
      (MemLp.of_eval_piLp w.toW1pFunction.gradMemLp)
  have hFcomponents : ∀ j, IntegrableOn F (C j) volume := by
    intro j
    exact hF.mono_measure (Measure.restrict_mono (Set.subset_iUnion C j) le_rfl)
  have hsplit := integral_iUnion_fintype
    (μ := volume) (f := F) (fun j => (hopen j).measurableSet)
    hCdisjoint hFcomponents
  calc
    (∫ x in ⋃ j, C j, F x) = ∑ j, ∫ x in C j, F x := hsplit
    _ = ∑ j : Fin m, 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      have hae : F =ᵐ[volume.restrict (C j)] (fun x =>
          inner ℝ
            (PParabolic.Equation.pFlux p
              (PParabolic.HilbertVec.ofVec ((b j).grad x)))
            (PParabolic.HilbertVec.ofVec ((ws j).toW1pFunction.grad x))) := by
        filter_upwards [hBgrad j] with x hx
        dsimp [F]
        rw [hx, ← (hws j).2]
      rw [integral_congr_ae hae]
      simpa using hload j (ws j)
    _ = 0 := by simp

/-- One fixed
collection of component harmonic witnesses gives a zero-load affine Sobolev
witness and a matching representative continuous on the closure of their
finite union, with the squared datum on its frontier. The load equation is
assembled by restricting each zero-trace test and splitting the integral over
the pairwise disjoint components. -/
theorem exists_glued_squared_datum_harmonic {n m : ℕ}
    (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (hpn : p.val < (n : ℝ))
    (C : Fin m → Set (PParabolic.Space n))
    (hopen : ∀ j, IsOpen (C j))
    (hbounded : ∀ j, Bornology.IsBounded (C j))
    (hconnected : ∀ j, IsConnected (C j))
    (hLipschitz : ∀ j, PParabolic.Analysis.HasLipschitzBoundary (C j))
    (hdisjoint : Pairwise (fun i j => Disjoint (closure (C i)) (closure (C j)))) :
    ∃ B : PParabolic.FunctionSpaces.W1pFunction (⋃ j, C j) p.q,
      ∃ h : PParabolic.Space n → ℝ,
        PParabolic.Elliptic.Internal.Comparison.HasAffineConstantLoad p (⋃ j, C j) (PParabolic.Elliptic.squaredRadialDatum (n := n)) 0 B ∧
        h =ᵐ[volume.restrict (⋃ j, C j)] B.toFun ∧
        ContinuousOn h (closure (⋃ j, C j)) ∧
        ∀ x ∈ frontier (⋃ j, C j), h x = PParabolic.Elliptic.squaredRadialDatum x := by
  classical
  have hcomponent : ∀ j : Fin m,
      ∃ b : PParabolic.FunctionSpaces.W1pFunction (C j) p.q,
        ∃ v : PParabolic.Space n → ℝ,
          PParabolic.Elliptic.Internal.Comparison.HasAffineConstantLoad p (C j) (PParabolic.Elliptic.squaredRadialDatum (n := n)) 0 b ∧
          v =ᵐ[volume.restrict (C j)] b.toFun ∧
          ContinuousOn v (closure (C j)) ∧
          ∀ x ∈ frontier (C j), v x = PParabolic.Elliptic.squaredRadialDatum x := by
    intro j
    exact PParabolic.Internal.TierE.IsRegularBoundaryPointStationaryCylinderOfElliptic.exists_squared_datum_harmonic_on_component hn p hp hpn (C j) (hopen j)
      (hconnected j) (hbounded j) (hLipschitz j)
  choose b v hb hv hcont hboundary using hcomponent
  obtain ⟨B, hBtrace, hBcomponent⟩ := exists_glued_squared_datum_sobolev p C hopen
    hbounded (fun i j hij => hdisjoint hij) b v (fun j =>
      ⟨hb j, hv j, hcont j, hboundary j⟩)
  obtain ⟨h, hhcont, hhcomponent, hhboundary⟩ :=
    exists_continuous_squared_datum_patch p C hopen hdisjoint b v (fun j =>
      ⟨hb j, hv j, hcont j, hboundary j⟩)
  have hBload : ∀ φ : PParabolic.FunctionSpaces.W10pFunction
      (⋃ j, C j) p.q,
      (∫ x in ⋃ j, C j,
        inner ℝ
          (PParabolic.Equation.pFlux p
            (PParabolic.HilbertVec.ofVec (B.grad x)))
          (PParabolic.HilbertVec.ofVec (φ.toW1pFunction.grad x))) = 0 := by
    exact finite_glue_load_zero p C hopen hbounded hdisjoint b B
      (fun j => (hBcomponent j).2) (fun j φ => by simpa using (hb j).2 φ)
  refine ⟨B, h, ?_, ?_, hhcont, hhboundary⟩
  · exact ⟨hBtrace, fun φ => by simpa using hBload φ⟩
  · have hEqComponent : ∀ j : Fin m,
        h =ᵐ[volume.restrict (C j)] B.toFun := by
      intro j
      filter_upwards [ae_restrict_mem (hopen j).measurableSet, hv j,
        (hBcomponent j).1] with x hx hxv hxB
      calc
        h x = v j x := hhcomponent j (subset_closure hx)
        _ = (b j).toFun x := hxv
        _ = B.toFun x := hxB.symm
    have hEqGlobal : ∀ j : Fin m,
        ∀ᵐ x ∂volume, x ∈ C j → h x = B.toFun x := by
      intro j
      exact (ae_restrict_iff' (hopen j).measurableSet).1 (hEqComponent j)
    have hEqAll : ∀ᵐ x ∂volume, ∀ j : Fin m, x ∈ C j → h x = B.toFun x :=
      ae_all_iff.mpr hEqGlobal
    have hUopen : IsOpen (⋃ j, C j) := isOpen_iUnion hopen
    have hEqAllU : ∀ᵐ x ∂volume.restrict (⋃ j, C j),
        ∀ j : Fin m, x ∈ C j → h x = B.toFun x := by
      rw [ae_restrict_iff' hUopen.measurableSet]
      filter_upwards [hEqAll] with x hx
      intro hxU
      exact fun j hxj => hx j hxj
    filter_upwards [ae_restrict_mem hUopen.measurableSet, hEqAllU] with x hxU hx
    obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hxU
    exact hx j hxj

end PParabolic.Internal.TierE.IsRegularBoundaryPointStationaryCylinderOfElliptic

end
