/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Topology.Bases
namespace Wiener
end Wiener


/-! Finite initial spans in a dense linear range and their orthogonal projections.
The sequence of preimages is existential; all constructions depending on a supplied
sequence are literal. No compactness assumption is used. -/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace Wiener

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The span in H of the first m images of a supplied sequence in V. -/
def _root_.PParabolic.Analysis.finiteRangeSpan (J : V →L[ℝ] H) (v : ℕ → V) (m : ℕ) : Submodule ℝ H :=
  Submodule.span ℝ ((fun k => J (v k)) '' Set.Iio m)

instance _root_.PParabolic.Analysis.Internal.finiteDimensional_finiteRangeSpan (J : V →L[ℝ] H) (v : ℕ → V) (m : ℕ) :
    FiniteDimensional ℝ (PParabolic.Analysis.finiteRangeSpan J v m) :=
  FiniteDimensional.span_of_finite ℝ ((Set.finite_Iio m).image _)

/-- The initial spans increase with the number of generators. -/
private theorem monotone_finiteRangeSpan (J : V →L[ℝ] H) (v : ℕ → V) :
    Monotone (PParabolic.Analysis.finiteRangeSpan J v) := by
  intro m k hmk
  exact Submodule.span_mono (Set.image_mono (fun _ hk => lt_of_lt_of_le hk hmk))

/-- Every finite initial span remains inside the actual linear range. -/
private theorem finiteRangeSpan_le_range (J : V →L[ℝ] H) (v : ℕ → V) (m : ℕ) :
    PParabolic.Analysis.finiteRangeSpan J v m ≤ J.toLinearMap.range := by
  apply Submodule.span_le.mpr
  rintro _ ⟨k, _, rfl⟩
  exact ⟨v k, rfl⟩

/-- Assuming `hJ` gives dense range and `H` is separable, there is a sequence
of actual preimages whose images are dense in `H`. -/
private theorem exists_dense_range_sequence [TopologicalSpace.SeparableSpace H]
    (J : V →L[ℝ] H) (hJ : DenseRange J) :
    ∃ v : ℕ → V, DenseRange (fun k => J (v k)) := by
  classical
  have : Nonempty (Set.range J) := ⟨⟨J 0, ⟨0, rfl⟩⟩⟩
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq (Set.range J)
  choose v hv using fun k => (u k).property
  refine ⟨v, ?_⟩
  have h := hJ.denseRange_val.comp hu continuous_subtype_val
  simpa only [Function.comp_def, hv] using h

/-- The H-orthogonal projection onto the literal finite initial span. -/
def _root_.PParabolic.Analysis.finiteRangeProjection (J : V →L[ℝ] H) (v : ℕ → V) (m : ℕ) : H →L[ℝ] H :=
  (PParabolic.Analysis.finiteRangeSpan J v m).starProjection

/-- The projection takes its values in the specified finite span. -/
private theorem finiteRangeProjection_mem (J : V →L[ℝ] H) (v : ℕ → V) (m : ℕ) (x : H) :
    PParabolic.Analysis.finiteRangeProjection J v m x ∈ PParabolic.Analysis.finiteRangeSpan J v m :=
  (PParabolic.Analysis.finiteRangeSpan J v m).starProjection_apply_mem x

/-- The operator norm of every finite-span projection is at most one. -/
theorem _root_.PParabolic.Analysis.Internal.norm_finiteRangeProjection_le (J : V →L[ℝ] H) (v : ℕ → V) (m : ℕ) :
    ‖PParabolic.Analysis.finiteRangeProjection J v m‖ ≤ 1 :=
  (PParabolic.Analysis.finiteRangeSpan J v m).starProjection_norm_le

/-- Orthogonal projections onto these finite spans are contractions. -/
theorem _root_.PParabolic.Analysis.Internal.norm_finiteRangeProjection_apply_le
    (J : V →L[ℝ] H) (v : ℕ → V) (m : ℕ) (x : H) :
    ‖PParabolic.Analysis.finiteRangeProjection J v m x‖ ≤ ‖x‖ :=
  (PParabolic.Analysis.finiteRangeSpan J v m).norm_starProjection_apply_le x

/-- The complementary orthogonal projection is also a contraction. -/
private theorem norm_sub_finiteRangeProjection_apply_le [CompleteSpace H]
    (J : V →L[ℝ] H) (v : ℕ → V) (m : ℕ) (x : H) :
    ‖x - PParabolic.Analysis.finiteRangeProjection J v m x‖ ≤ ‖x‖ := by
  rw [PParabolic.Analysis.finiteRangeProjection, ← Submodule.starProjection_orthogonal_val]
  exact (PParabolic.Analysis.finiteRangeSpan J v m)ᗮ.norm_starProjection_apply_le x

/-- The residual operator has operator norm at most one. -/
theorem _root_.PParabolic.Analysis.Internal.norm_id_sub_finiteRangeProjection_le [CompleteSpace H]
    (J : V →L[ℝ] H) (v : ℕ → V) (m : ℕ) :
    ‖ContinuousLinearMap.id ℝ H - PParabolic.Analysis.finiteRangeProjection J v m‖ ≤ 1 := by
  rw [PParabolic.Analysis.finiteRangeProjection, ← Submodule.starProjection_orthogonal]
  exact (PParabolic.Analysis.finiteRangeSpan J v m)ᗮ.starProjection_norm_le

/-- Assuming `hE` places the finite-dimensional subspace in the range of `J`,
its orthogonal projection has a continuous linear lift to `V`. Basis preimages
are chosen within the existence proof. -/
private theorem exists_lift_starProjection (J : V →L[ℝ] H)
    (E : Submodule ℝ H) [FiniteDimensional ℝ E] (hE : E ≤ J.toLinearMap.range) :
    ∃ Q : H →L[ℝ] V, J.comp Q = E.starProjection := by
  classical
  let b := Module.Free.chooseBasis ℝ E
  choose w hw using fun i => hE (b i).property
  let L : E →ₗ[ℝ] V := b.constr ℝ w
  have hL : J.toLinearMap.comp L = E.subtype := by
    apply b.ext
    intro i
    change J (L (b i)) = (b i : H)
    rw [show L (b i) = w i from b.constr_basis ℝ w i]
    exact hw i
  let Q : H →L[ℝ] V :=
    (⟨L, L.continuous_of_finiteDimensional⟩ : E →L[ℝ] V).comp E.orthogonalProjectionOnto
  refine ⟨Q, ?_⟩
  ext x
  exact LinearMap.congr_fun hL (E.orthogonalProjectionOnto x)

/-- In particular, each finite initial-span projection lifts continuously. -/
private theorem exists_lift_finiteRangeProjection (J : V →L[ℝ] H) (v : ℕ → V) (m : ℕ) :
    ∃ Q : H →L[ℝ] V, J.comp Q = PParabolic.Analysis.finiteRangeProjection J v m :=
  exists_lift_starProjection J (PParabolic.Analysis.finiteRangeSpan J v m) (finiteRangeSpan_le_range J v m)

/-- Assuming `hv` makes the generator images dense in `H`, the finite-range
projections converge strongly to the identity. -/
private theorem tendsto_finiteRangeProjection [CompleteSpace H]
    (J : V →L[ℝ] H) (v : ℕ → V) (hv : DenseRange (fun k => J (v k))) (x : H) :
    Tendsto (fun m => PParabolic.Analysis.finiteRangeProjection J v m x) atTop (𝓝 x) := by
  apply Submodule.starProjection_tendsto_self (PParabolic.Analysis.finiteRangeSpan J v)
    (monotone_finiteRangeSpan J v) x
  have hle : Submodule.span ℝ (Set.range (fun k => J (v k))) ≤
      ⨆ m, PParabolic.Analysis.finiteRangeSpan J v m := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    exact (le_iSup (PParabolic.Analysis.finiteRangeSpan J v) (k + 1))
      (Submodule.subset_span ⟨k, Nat.lt_succ_self k, rfl⟩)
  have hd : (Submodule.span ℝ (Set.range (fun k => J (v k)))).topologicalClosure = ⊤ :=
    Submodule.dense_iff_topologicalClosure_eq_top.mp
      (hv.mono Submodule.subset_span)
  rw [← hd]
  exact Submodule.topologicalClosure_mono hle

/-- Assuming `hv` makes the generator images dense in `H`, the residual
projections converge strongly to zero. -/
theorem _root_.PParabolic.Analysis.Internal.tendsto_sub_finiteRangeProjection [CompleteSpace H]
    (J : V →L[ℝ] H) (v : ℕ → V) (hv : DenseRange (fun k => J (v k))) (x : H) :
    Tendsto (fun m => x - PParabolic.Analysis.finiteRangeProjection J v m x) atTop (𝓝 0) := by
  simpa only [sub_self] using
    ((tendsto_const_nhds : Tendsto (fun _ : ℕ => x) atTop (𝓝 x)).sub
      (Wiener.tendsto_finiteRangeProjection J v hv x))

/-- Assuming `hJ` gives dense range and `H` is separable, finite orthogonal
approximations exist with both contraction bounds and strong convergence. -/
theorem _root_.PParabolic.Analysis.Internal.exists_finite_range_projections [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (J : V →L[ℝ] H) (hJ : DenseRange J) :
    ∃ v : ℕ → V,
      DenseRange (fun k => J (v k)) ∧
      Monotone (PParabolic.Analysis.finiteRangeSpan J v) ∧
      (∀ m, FiniteDimensional ℝ (PParabolic.Analysis.finiteRangeSpan J v m)) ∧
      (∀ m, PParabolic.Analysis.finiteRangeSpan J v m ≤ J.toLinearMap.range) ∧
      (∀ m, ∃ Q : H →L[ℝ] V, J.comp Q = PParabolic.Analysis.finiteRangeProjection J v m) ∧
      (∀ m x, ‖PParabolic.Analysis.finiteRangeProjection J v m x‖ ≤ ‖x‖) ∧
      (∀ m x, ‖x - PParabolic.Analysis.finiteRangeProjection J v m x‖ ≤ ‖x‖) ∧
      ∀ x, Tendsto (fun m => PParabolic.Analysis.finiteRangeProjection J v m x) atTop (𝓝 x) := by
  obtain ⟨v, hv⟩ := Wiener.exists_dense_range_sequence J hJ
  exact ⟨v, hv, Wiener.monotone_finiteRangeSpan J v, fun m => inferInstance,
    Wiener.finiteRangeSpan_le_range J v, Wiener.exists_lift_finiteRangeProjection J v,
    PParabolic.Analysis.Internal.norm_finiteRangeProjection_apply_le J v, Wiener.norm_sub_finiteRangeProjection_apply_le J v,
    Wiener.tendsto_finiteRangeProjection J v hv⟩

end Wiener
end
