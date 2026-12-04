/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.TraceEstimate.Assembly
public import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.SmoothDensity.Partition
namespace Wiener
end Wiener
namespace Wiener.BoundaryTrace
end Wiener.BoundaryTrace

public section
open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators
namespace Wiener.BoundaryTrace

/-- Assuming the local boundary patch estimates `hpatch`, finite-chart
localization gives a global boundary trace estimate. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.BoundaryTrace.exists_boundary_trace_estimate_of_local_patch_estimates {n : ℕ}
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hDbdd : Bornology.IsBounded D)
    (hpatch : ∀ x ∈ frontier D,
      ∃ U : Set (PParabolic.Space n), IsOpen U ∧ Bornology.IsBounded U ∧ x ∈ U ∧
        ∃ C : ℝ, 0 < C ∧ ∀ (phi : PParabolic.Space n → ℝ)
          (hphi : ContDiff ℝ (⊤ : ℕ∞) phi) (hcphi : HasCompactSupport phi),
          tsupport phi ⊆ U →
          MemLp (fun ξ : PParabolic.HilbertVec n => phi (PParabolic.HilbertVec.toVec ξ)) p.q
            (PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D) ∧
          (eLpNorm (fun ξ : PParabolic.HilbertVec n => phi (PParabolic.HilbertVec.toVec ξ)) p.q
            (PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D)).toReal ≤ C * ‖PParabolic.FunctionSpaces.Internal.supportedSmoothPair p D phi hphi hcphi‖) :
    ∃ C : ℝ, 0 < C ∧ ∀ (phi : PParabolic.Space n → ℝ)
      (hphi : ContDiff ℝ (⊤ : ℕ∞) phi) (hcphi : HasCompactSupport phi),
      MemLp (fun ξ : PParabolic.HilbertVec n => phi (PParabolic.HilbertVec.toVec ξ)) p.q
        (PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D) ∧
      (eLpNorm (fun ξ : PParabolic.HilbertVec n => phi (PParabolic.HilbertVec.toVec ξ)) p.q
        (PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D)).toReal ≤ C * ‖PParabolic.FunctionSpaces.Internal.supportedSmoothPair p D phi hphi hcphi‖ := by
  classical
  have hp : ∀ x : frontier D,
      ∃ U : Set (PParabolic.Space n), IsOpen U ∧ Bornology.IsBounded U ∧ (x : PParabolic.Space n) ∈ U ∧
        ∃ C : ℝ, 0 < C ∧ ∀ (phi : PParabolic.Space n → ℝ)
          (hphi : ContDiff ℝ (⊤ : ℕ∞) phi) (hcphi : HasCompactSupport phi),
          tsupport phi ⊆ U →
          MemLp (fun ξ : PParabolic.HilbertVec n => phi (PParabolic.HilbertVec.toVec ξ)) p.q
            (PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D) ∧
          (eLpNorm (fun ξ : PParabolic.HilbertVec n => phi (PParabolic.HilbertVec.toVec ξ)) p.q
            (PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D)).toReal ≤ C * ‖PParabolic.FunctionSpaces.Internal.supportedSmoothPair p D phi hphi hcphi‖ :=
    fun x => hpatch x x.property
  choose U ho hb hx C hCpos hlocal using hp
  have hcompact : IsCompact (frontier D) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (hDbdd.closure.subset frontier_subset_closure)
  have hcover : frontier D ⊆ ⋃ x : frontier D, U x := by
    intro x hxD
    exact mem_iUnion.mpr ⟨⟨x, hxD⟩, hx ⟨x, hxD⟩⟩
  obtain ⟨s, hs⟩ := hcompact.elim_finite_subcover U ho hcover
  let V : s → Set (PParabolic.Space n) := fun i => U i.val
  have hcoverV : frontier D ⊆ ⋃ i : s, V i := by
    intro x hxD
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hs hxD)
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hxi⟩
  obtain ⟨chi, hchi, hcchi, hsub, _hchi_bounds, hpart⟩ :=
    PParabolic.FunctionSpaces.Internal.BoundaryTrace.exists_finite_smooth_partition hcompact V (fun i => ho i.val) (fun i => hb i.val) hcoverV
  have hm : ∀ i : s, ∃ B : ℝ, 0 < B ∧ ∀ (phi : PParabolic.Space n → ℝ)
      (hphi : ContDiff ℝ (⊤ : ℕ∞) phi) (hcphi : HasCompactSupport phi),
      ‖PParabolic.FunctionSpaces.Internal.supportedSmoothPair p D (chi i * phi) ((hchi i).mul hphi) (hcchi i).mul_right‖ ≤
        B * ‖PParabolic.FunctionSpaces.Internal.supportedSmoothPair p D phi hphi hcphi‖ :=
    fun i => PParabolic.FunctionSpaces.Internal.BoundaryTrace.exists_supportedSmoothPair_mul_norm_bound p D (chi i) (hchi i) (hcchi i)
  choose B hBpos hB using hm
  apply PParabolic.FunctionSpaces.Internal.BoundaryTrace.exists_boundary_trace_estimate_of_localized_estimates p D chi hpart
  intro i
  refine ⟨C i.val * B i, mul_pos (hCpos i.val) (hBpos i), ?_⟩
  intro phi hphi hcphi
  have hsupport : tsupport (chi i * phi) ⊆ U i.val :=
    tsupport_mul_subset_left.trans (hsub i)
  obtain ⟨ht, he⟩ := hlocal i.val (chi i * phi) ((hchi i).mul hphi) (hcchi i).mul_right hsupport
  refine ⟨ht, ?_⟩
  calc
    _ ≤ C i.val * ‖PParabolic.FunctionSpaces.Internal.supportedSmoothPair p D (chi i * phi)
        ((hchi i).mul hphi) (hcchi i).mul_right‖ := he
    _ ≤ C i.val * (B i * ‖PParabolic.FunctionSpaces.Internal.supportedSmoothPair p D phi hphi hcphi‖) :=
      mul_le_mul_of_nonneg_left (hB i phi hphi hcphi) (hCpos i.val).le
    _ = (C i.val * B i) * ‖PParabolic.FunctionSpaces.Internal.supportedSmoothPair p D phi hphi hcphi‖ := (mul_assoc ..).symm

end Wiener.BoundaryTrace
