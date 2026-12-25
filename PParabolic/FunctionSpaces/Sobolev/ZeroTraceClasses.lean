/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- The closed zero-trace subspace of actual Sobolev almost-everywhere classes. -/
module

public import PParabolic.FunctionSpaces.Sobolev.SobolevClasses
public import PParabolic.FunctionSpaces.Sobolev.ZeroTraceLinear
public import PParabolic.FunctionSpaces.Sobolev.ZeroTraceClosure
namespace Wiener
end Wiener
namespace Wiener.ZeroTraceClass
end Wiener.ZeroTraceClass


/-! The actual approximation-defined zero-trace graph and its Banach structure. -/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

noncomputable section

namespace Wiener

/-- A pair of AE classes is zero trace precisely when one genuine W10 witness represents both. -/
def _root_.PParabolic.FunctionSpaces.Internal.IsZeroTracePair {n : ℕ} (p : PParabolic.Exponent) (D : Set (PParabolic.Space n))
    (z : PParabolic.FunctionSpaces.SobolevLpPair p D) : Prop :=
  ∃ w : PParabolic.FunctionSpaces.W10pFunction D p.q,
    (z.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] w.toW1pFunction.toFun ∧
    (z.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict D]
      fun x => PParabolic.HilbertVec.ofVec (w.toW1pFunction.grad x)

/-- The zero-trace graph is a literal submodule of the source p-product. -/
def _root_.PParabolic.FunctionSpaces.zeroTraceGraph {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    Submodule ℝ (PParabolic.FunctionSpaces.SobolevLpPair p D) where
  carrier := {z | PParabolic.FunctionSpaces.Internal.IsZeroTracePair p D z}
  zero_mem' := by
    obtain ⟨w, hwv, hwg⟩ := PParabolic.FunctionSpaces.Internal.exists_w10p_zero D p
    refine ⟨w, ?_, ?_⟩
    · rw [hwv]
      exact Lp.coeFn_zero ℝ p.q (volume.restrict D)
    · rw [hwg]
      filter_upwards [Lp.coeFn_zero (PParabolic.HilbertVec n) p.q (volume.restrict D)] with x hx
      change (0 : Lp (PParabolic.HilbertVec n) p.q (volume.restrict D)) x = _
      rw [hx]
      rfl
  add_mem' := by
    rintro u v ⟨uw, huv, hug⟩ ⟨vw, hvv, hvg⟩
    obtain ⟨w, hwv, hwg⟩ := PParabolic.FunctionSpaces.Internal.exists_w10p_add hD p uw vw
    refine ⟨w, ?_, ?_⟩
    · rw [hwv]
      exact (Lp.coeFn_add u.fst v.fst).trans (huv.add hvv)
    · rw [hwg]
      filter_upwards [Lp.coeFn_add u.snd v.snd, hug, hvg] with x hx hu hv
      simp only [WithLp.add_snd]
      rw [hx, Pi.add_apply, hu, hv]
      rfl
  smul_mem' := by
    rintro c u ⟨uw, huv, hug⟩
    obtain ⟨w, hwv, hwg⟩ := PParabolic.FunctionSpaces.Internal.exists_w10p_smul p c uw
    refine ⟨w, ?_, ?_⟩
    · rw [hwv]
      filter_upwards [Lp.coeFn_smul c u.fst, huv] with x hx hu
      simp only [WithLp.smul_fst]
      rw [hx, Pi.smul_apply, hu]
      rfl
    · rw [hwg]
      filter_upwards [Lp.coeFn_smul c u.snd, hug] with x hx hu
      simp only [WithLp.smul_snd]
      rw [hx, Pi.smul_apply, hu]
      rfl

/-- The zero-trace AE-class carrier retains exactly the source p-Sobolev norm. -/
abbrev _root_.PParabolic.FunctionSpaces.ZeroTraceClass {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :=
  PParabolic.FunctionSpaces.zeroTraceGraph p hD

theorem _root_.PParabolic.FunctionSpaces.Internal.zeroTraceGraph_le_sobolevGraph {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : PParabolic.FunctionSpaces.zeroTraceGraph p hD ≤ PParabolic.FunctionSpaces.Internal.sobolevGraph p hD := by
  rintro z ⟨w, hv, hg⟩
  exact (PParabolic.FunctionSpaces.Internal.isSobolevPair_iff_exists_w1p p z).2 ⟨w.toW1pFunction, hv, hg⟩

/-- The same zero-trace classes as a literal subspace of the full Sobolev class space. -/
def _root_.PParabolic.FunctionSpaces.Internal.zeroTraceSubspace {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    Submodule ℝ (PParabolic.Sobolev p hD) :=
  (PParabolic.FunctionSpaces.zeroTraceGraph p hD).comap (PParabolic.FunctionSpaces.Internal.sobolevGraph p hD).subtype

/-- Inclusion of zero-trace classes in full Sobolev classes preserves the exact source norm. -/
def _root_.PParabolic.FunctionSpaces.ZeroTraceClass.toSobolev {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    PParabolic.FunctionSpaces.ZeroTraceClass p hD →ₗᵢ[ℝ] PParabolic.Sobolev p hD :=
  { (PParabolic.FunctionSpaces.zeroTraceGraph p hD).inclusion (PParabolic.FunctionSpaces.Internal.zeroTraceGraph_le_sobolevGraph p hD) with
    norm_map' := fun _ => rfl }

/-- No bounded geometry is needed for closedness of the genuine zero-trace graph. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.isClosed_zeroTraceGraph {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    IsClosed (PParabolic.FunctionSpaces.zeroTraceGraph p hD : Set (PParabolic.FunctionSpaces.SobolevLpPair p D)) := by
  apply IsSeqClosed.isClosed
  intro zs z hzs hz
  choose ws hwv hwg using hzs
  have hcf : Continuous (fun a : PParabolic.FunctionSpaces.SobolevLpPair p D => a.fst) := WithLp.continuous_fst p.q _ _
  have hcg : Continuous (fun a : PParabolic.FunctionSpaces.SobolevLpPair p D => a.snd) := WithLp.continuous_snd p.q _ _
  have hv := hcf.tendsto z |>.comp hz
  have hg := hcg.tendsto z |>.comp hz
  have htval : Tendsto (fun k => eLpNorm
      (fun x => (ws k).toW1pFunction.toFun x - z.fst x) p.q (volume.restrict D))
      atTop (𝓝 0) := by
    have ht := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' (fun k => (zs k).fst) z.fst).1 hv
    apply ht.congr
    intro k
    exact eLpNorm_congr_ae ((hwv k).sub EventuallyEq.rfl)
  have htgrad (i : Fin n) : Tendsto (fun k => eLpNorm
      (fun x => (ws k).toW1pFunction.grad x i - z.snd x i) p.q (volume.restrict D))
      atTop (𝓝 0) := by
    have ht := PParabolic.FunctionSpaces.Internal.tendsto_coordinate_eLpNorm p hg i
    apply ht.congr
    intro k
    apply eLpNorm_congr_ae
    filter_upwards [hwg k] with x hx
    change (zs k).snd x i - z.snd x i = (ws k).grad x i - z.snd x i
    rw [hx]
  obtain ⟨w, hwvalue, hwgrad⟩ := PParabolic.FunctionSpaces.Internal.exists_w10p_of_eLpNorm_tendsto p
    (Lp.memLp z.fst) (fun i => (Lp.memLp z.snd).eval_piLp i) ws htval htgrad
  refine ⟨w, ?_, ?_⟩
  · rw [hwvalue]
  · rw [hwgrad]

/-- The approximation-defined subspace is closed inside full W1p as well as in the ambient product. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.isClosed_zeroTraceSubspace {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    IsClosed (PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD : Set (PParabolic.Sobolev p hD)) :=
  (PParabolic.FunctionSpaces.Internal.isClosed_zeroTraceGraph p hD).preimage continuous_subtype_val

instance _root_.PParabolic.FunctionSpaces.Internal.zeroTraceSubspace_completeSpace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : CompleteSpace (PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD) :=
  (PParabolic.FunctionSpaces.Internal.isClosed_zeroTraceSubspace p hD).completeSpace_coe

instance _root_.PParabolic.FunctionSpaces.ZeroTraceClass.completeSpace {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    CompleteSpace (PParabolic.FunctionSpaces.ZeroTraceClass p hD) := (PParabolic.FunctionSpaces.Internal.isClosed_zeroTraceGraph p hD).completeSpace_coe

theorem _root_.PParabolic.FunctionSpaces.ZeroTraceClass.norm_eq {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (z : PParabolic.FunctionSpaces.ZeroTraceClass p hD) :
    ‖z‖ = (‖z.val.fst‖ ^ p.val + ‖z.val.snd‖ ^ p.val) ^ (1 / p.val) :=
  PParabolic.FunctionSpaces.SobolevLpPair.Internal.norm_eq p z.val

/-- Distributional uniqueness identifies zero-trace classes by their value class. -/
theorem _root_.PParabolic.FunctionSpaces.ZeroTraceClass.value_injective {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) : Function.Injective (fun z : PParabolic.FunctionSpaces.ZeroTraceClass p hD => z.val.fst) := by
  intro u v huv
  have hgraph : (⟨u.val, PParabolic.FunctionSpaces.Internal.zeroTraceGraph_le_sobolevGraph p hD u.property⟩ : PParabolic.Sobolev p hD) =
      ⟨v.val, PParabolic.FunctionSpaces.Internal.zeroTraceGraph_le_sobolevGraph p hD v.property⟩ :=
    PParabolic.Sobolev.value_injective p hD huv
  apply Subtype.ext
  exact congrArg (fun w : PParabolic.Sobolev p hD => w.val) hgraph

end Wiener
end
