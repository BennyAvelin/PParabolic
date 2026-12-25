/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- Actual Sobolev almost-everywhere classes with the source Euclidean product norm. -/
module

public import PParabolic.FunctionSpaces.Sobolev.SobolevLinear
public import PParabolic.FunctionSpaces.Sobolev.WeakGradientClosure
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Sequences
namespace Wiener
end Wiener
namespace Wiener.SobolevClass
end Wiener.SobolevClass
namespace Wiener.SobolevLpPair
end Wiener.SobolevLpPair


/-! The distributional-gradient graph in the p-norm product of actual Lp classes. -/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

noncomputable section

namespace Wiener

/-- The value and Euclidean gradient class pair, with the manuscript's p-product norm. -/
abbrev _root_.PParabolic.FunctionSpaces.SobolevLpPair {n : ℕ} (p : PParabolic.Exponent) (D : Set (PParabolic.Space n)) :=
  WithLp p.q (Lp ℝ p.q (volume.restrict D) × Lp (PParabolic.HilbertVec n) p.q (volume.restrict D))

/-- Exact source norm, with the Euclidean gradient class in the second component. -/
theorem _root_.PParabolic.FunctionSpaces.SobolevLpPair.Internal.norm_eq {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (z : PParabolic.FunctionSpaces.SobolevLpPair p D) :
    ‖z‖ = (‖z.fst‖ ^ p.val + ‖z.snd‖ ^ p.val) ^ (1 / p.val) := by
  simpa only [p.q_toReal] using WithLp.prod_norm_eq_add
    (by simpa only [p.q_toReal] using p.pos) z

/-- Canonical representatives obey the literal distributional weak-gradient identity. -/
def _root_.PParabolic.FunctionSpaces.Internal.IsSobolevPair {n : ℕ} (p : PParabolic.Exponent) (D : Set (PParabolic.Space n))
    (z : PParabolic.FunctionSpaces.SobolevLpPair p D) : Prop :=
  PParabolic.FunctionSpaces.HasWeakGradientOn D (z.fst : PParabolic.Space n → ℝ) (fun x i => z.snd x i)

/-- The full Sobolev graph is a genuine linear subspace of the p-product classes. -/
def _root_.PParabolic.FunctionSpaces.Internal.sobolevGraph {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    Submodule ℝ (PParabolic.FunctionSpaces.SobolevLpPair p D) where
  carrier := {z | PParabolic.FunctionSpaces.Internal.IsSobolevPair p D z}
  zero_mem' := by
    have hz : PParabolic.FunctionSpaces.HasWeakGradientOn D (fun _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) := by
      intro i φ hφ hc hs
      simp only [zero_mul, integral_zero, neg_zero]
    apply (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := hz) (Lp.coeFn_zero ℝ p.q (volume.restrict D)).symm)
    intro i
    filter_upwards [Lp.coeFn_zero (PParabolic.HilbertVec n) p.q (volume.restrict D)] with x hx
    exact congrArg (fun v : PParabolic.HilbertVec n => v i) hx.symm
  add_mem' := by
    intro u v hu hv
    have hw := PParabolic.FunctionSpaces.Internal.weakGradient_add_of_memLp hD p (Lp.memLp u.fst) (Lp.memLp v.fst)
      (fun i => (Lp.memLp u.snd).eval_piLp i)
      (fun i => (Lp.memLp v.snd).eval_piLp i) hu hv
    apply (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := hw) (Lp.coeFn_add u.fst v.fst).symm)
    intro i
    filter_upwards [Lp.coeFn_add u.snd v.snd] with x hx
    exact congrArg (fun w : PParabolic.HilbertVec n => w i) hx.symm
  smul_mem' := by
    intro c u hu
    have hw := PParabolic.FunctionSpaces.Internal.weakGradient_smul c hu
    apply (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := hw) (Lp.coeFn_smul c u.fst).symm)
    intro i
    filter_upwards [Lp.coeFn_smul c u.snd] with x hx
    exact congrArg (fun w : PParabolic.HilbertVec n => w i) hx.symm

/-- A Sobolev element consists of actual AE classes, without chosen raw witnesses. -/
abbrev _root_.PParabolic.Sobolev {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :=
  PParabolic.FunctionSpaces.Internal.sobolevGraph p hD

/-- The literal graph agrees with the original genuine Sobolev-witness definition. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.isSobolevPair_iff_exists_w1p {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (z : PParabolic.FunctionSpaces.SobolevLpPair p D) :
    PParabolic.FunctionSpaces.Internal.IsSobolevPair p D z ↔ ∃ w : PParabolic.FunctionSpaces.W1pFunction D p.q,
      (z.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] w.toFun ∧
      (z.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict D]
        fun x => PParabolic.HilbertVec.ofVec (w.grad x) := by
  constructor
  · intro hz
    let w : PParabolic.FunctionSpaces.W1pFunction D p.q :=
      { toFun := z.fst
        grad := fun x i => z.snd x i
        memLp := Lp.memLp z.fst
        gradMemLp := fun i => (Lp.memLp z.snd).eval_piLp i
        hasWeakGradient := hz }
    refine ⟨w, EventuallyEq.rfl, ?_⟩
    filter_upwards with x
    exact (PParabolic.HilbertVec.ofVec_toVec (z.snd x)).symm
  · rintro ⟨w, hv, hg⟩
    apply (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := w.hasWeakGradient) hv.symm)
    intro i
    filter_upwards [hg] with x hx
    exact congrArg (fun v : PParabolic.HilbertVec n => v i) hx.symm

/-- The actual Sobolev norm is exactly the source value/gradient p-sum. -/
theorem _root_.PParabolic.Sobolev.norm_eq {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (z : PParabolic.Sobolev p hD) :
    ‖z‖ = (‖z.val.fst‖ ^ p.val + ‖z.val.snd‖ ^ p.val) ^ (1 / p.val) :=
  PParabolic.FunctionSpaces.SobolevLpPair.Internal.norm_eq p z.val

/-- Finite-exponent distributional uniqueness makes the value class injective. -/
theorem _root_.PParabolic.Sobolev.value_injective {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) : Function.Injective (fun z : PParabolic.Sobolev p hD => z.val.fst) := by
  intro u v huv
  change u.val.fst = v.val.fst at huv
  have hv : PParabolic.FunctionSpaces.HasWeakGradientOn D (u.val.fst : PParabolic.Space n → ℝ)
      (fun x i => v.val.snd x i) := by
    rw [huv]
    exact v.property
  have hc := PParabolic.FunctionSpaces.Internal.weakGradient_eq_ae_of_memLp p hD
    (fun i => (Lp.memLp u.val.snd).eval_piLp i)
    (fun i => (Lp.memLp v.val.snd).eval_piLp i) u.property hv
  have hg : u.val.snd = v.val.snd := by
    apply Lp.ext
    filter_upwards [Filter.eventually_all.mpr hc] with x hx
    exact PiLp.ext (hx)
  apply Subtype.ext
  apply WithLp.ofLp_injective p.q
  exact Prod.ext huv hg

/-- Taking a Euclidean gradient coordinate as a continuous linear map. -/
def _root_.PParabolic.FunctionSpaces.Internal.sobolevCoordinate {n : ℕ} (i : Fin n) : PParabolic.HilbertVec n →L[ℝ] ℝ :=
  PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i

/-- Strong Euclidean Lp convergence gives coordinatewise raw eLpNorm convergence. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.tendsto_coordinate_eLpNorm {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    {g : ℕ → Lp (PParabolic.HilbertVec n) p.q (volume.restrict D)}
    {G : Lp (PParabolic.HilbertVec n) p.q (volume.restrict D)}
    (hg : Tendsto g atTop (𝓝 G)) (i : Fin n) :
    Tendsto (fun k => eLpNorm (fun x => g k x i - G x i) p.q (volume.restrict D))
      atTop (𝓝 0) := by
  let T := (PParabolic.FunctionSpaces.Internal.sobolevCoordinate i).compLpL p.q (volume.restrict D)
  have ht := T.continuous.tendsto G |>.comp hg
  have he := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' (fun k => T (g k)) (T G)).1 ht
  apply he.congr
  intro k
  apply eLpNorm_congr_ae
  filter_upwards [(PParabolic.FunctionSpaces.Internal.sobolevCoordinate i).coeFn_compLpL (g k),
    (PParabolic.FunctionSpaces.Internal.sobolevCoordinate i).coeFn_compLpL G] with x hk hG
  change T (g k) x - T G x = g k x i - G x i
  rw [hk, hG]
  rfl

/-- The distributional gradient graph is closed in the exact p-product topology. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.isClosed_sobolevGraph {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    IsClosed (PParabolic.FunctionSpaces.Internal.sobolevGraph p hD : Set (PParabolic.FunctionSpaces.SobolevLpPair p D)) := by
  apply IsSeqClosed.isClosed
  intro zs z hzs hz
  have hcf : Continuous (fun a : PParabolic.FunctionSpaces.SobolevLpPair p D => a.fst) := WithLp.continuous_fst p.q _ _
  have hcg : Continuous (fun a : PParabolic.FunctionSpaces.SobolevLpPair p D => a.snd) := WithLp.continuous_snd p.q _ _
  have hv := hcf.tendsto z |>.comp hz
  have hg := hcg.tendsto z |>.comp hz
  exact PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.of_tendsto_eLpNorm p (Lp.memLp z.fst)
    (fun i => (Lp.memLp z.snd).eval_piLp i)
    (fun k => Lp.memLp (zs k).fst)
    (fun k i => (Lp.memLp (zs k).snd).eval_piLp i) hzs
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' (fun k => (zs k).fst) z.fst).1 hv)
    (fun i => PParabolic.FunctionSpaces.Internal.tendsto_coordinate_eLpNorm p hg i)

instance _root_.PParabolic.Sobolev.completeSpace {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    CompleteSpace (PParabolic.Sobolev p hD) := (PParabolic.FunctionSpaces.Internal.isClosed_sobolevGraph p hD).completeSpace_coe

end Wiener
end
