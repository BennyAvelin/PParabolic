/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.ObstacleLevelTesting
import PParabolic.FunctionSpaces.Sobolev.SupportedSmoothClasses
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.DualPairingDifference
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
namespace Wiener.Resolutivity.Obstacle

private theorem slice_smooth {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) (t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : PParabolic.Space n => d.psiExtension (x,t)) := by
  apply d.psiExtension_smooth.comp
  exact contDiff_id.prodMk contDiff_const
private theorem slice_support {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) (t : ℝ) :
    tsupport (fun x : PParabolic.Space n => d.psiExtension (x,t)) ⊆ d.D := by
  intro x hx
  have hf : Continuous (fun x : PParabolic.Space n => (x, t)) := by fun_prop
  have h := tsupport_comp_subset_preimage d.psiExtension hf hx
  change (x,t) ∈ tsupport d.psiExtension at h
  exact (d.psiExtension_support h).1
private theorem slice_compact {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) (t : ℝ) :
    HasCompactSupport (fun x : PParabolic.Space n => d.psiExtension (x,t)) := by
  apply HasCompactSupport.of_support_subset_isCompact (K := Prod.fst '' tsupport d.psiExtension)
  · exact d.psiExtension_compact.image continuous_fst
  · intro x hx
    have hx' : x ∈ tsupport (fun x : PParabolic.Space n => d.psiExtension (x,t)) := subset_closure hx
    have hf : Continuous (fun x : PParabolic.Space n => (x, t)) := by fun_prop
    have h := tsupport_comp_subset_preimage d.psiExtension hf hx'
    change (x,t) ∈ tsupport d.psiExtension at h
    exact ⟨(x,t), h, rfl⟩
private theorem slice_gradient {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) (t : ℝ) (x : PParabolic.Space n) :
    PParabolic.FunctionSpaces.smoothSpatialGradient (fun x : PParabolic.Space n => d.psiExtension (x,t)) x =
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d (x,t) := by
  ext i
  change (fderiv ℝ (fun x : PParabolic.Space n => d.psiExtension (x,t)) x) (PParabolic.FunctionSpaces.Internal.basisVec i) =
    (fderiv ℝ d.psiExtension (x,t)) (PParabolic.FunctionSpaces.Internal.basisVec i, 0)
  have hi : DifferentiableAt ℝ (fun y : PParabolic.Space n => (y,t)) x := by fun_prop
  have ho : DifferentiableAt ℝ d.psiExtension (x,t) :=
    d.psiExtension_smooth.differentiable (by norm_num) _
  have hc := fderiv_comp (f := fun y : PParabolic.Space n => (y,t)) (x := x) ho hi
  have hid : DifferentiableAt ℝ (fun y : PParabolic.Space n => y) x := by fun_prop
  have hconst : DifferentiableAt ℝ (fun _ : PParabolic.Space n => t) x := by fun_prop
  have hp : fderiv ℝ (fun y : PParabolic.Space n => (y,t)) x =
      (ContinuousLinearMap.id ℝ (PParabolic.Space n)).prod (0 : PParabolic.Space n →L[ℝ] ℝ) := by
    simpa using (DifferentiableAt.fderiv_prodMk hid hconst)
  change (fderiv ℝ (d.psiExtension ∘ (fun y : PParabolic.Space n => (y,t))) x) (PParabolic.FunctionSpaces.Internal.basisVec i) = _
  rw [hc, ContinuousLinearMap.comp_apply, hp]
  rfl

/-- Any source graph whose value is the obstacle has its classical spatial gradient. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_obstacle_slice_gradient {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (t : ℝ) (v : d.V)
    (hv : (v.val.fst.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure d.D]
      (fun x => d.psiExtension (x,t))) :
    (v.val.fst.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure d.D]
      (fun x => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d (x,t)) := by
  let φ : PParabolic.Space n → ℝ := fun x => d.psiExtension (x,t)
  have hφ : ContDiff ℝ (⊤ : ℕ∞) φ := Wiener.Resolutivity.Obstacle.slice_smooth d t
  have hc : HasCompactSupport φ := Wiener.Resolutivity.Obstacle.slice_compact d t
  have hs : tsupport φ ⊆ d.D := Wiener.Resolutivity.Obstacle.slice_support d t
  let w : PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) :=
    ⟨PParabolic.FunctionSpaces.Internal.supportedSmoothPair p d.D φ hφ hc,
      PParabolic.FunctionSpaces.Internal.supportedSmoothPair_mem_zeroTraceGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) φ hφ hc hs⟩
  have hm : MemLp φ p.q (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    (hφ.continuous.memLp_of_hasCompactSupport hc).restrict d.D
  have hgm : MemLp (PParabolic.FunctionSpaces.smoothSpatialGradient φ) p.q (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p hφ hc
  have hvw : v.val.fst.val.fst = w.val.fst := by
    apply Lp.ext
    exact hv.trans hm.coeFn_toLp.symm
  have hw : v.val.fst = w := PParabolic.FunctionSpaces.ZeroTraceClass.value_injective p
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) hvw
  have hgrad : v.val.fst.val.snd = w.val.snd :=
    congrArg (fun a : PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) => a.val.snd) hw
  have ha := Lp.ext_iff.mp hgrad
  have hb := hgm.coeFn_toLp
  filter_upwards [ha, hb] with x hx hy
  calc
    _ = w.val.snd x := hx
    _ = PParabolic.FunctionSpaces.smoothSpatialGradient φ x := hy
    _ = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d (x,t) := Wiener.Resolutivity.Obstacle.slice_gradient d t x
end Wiener.Resolutivity.Obstacle
end
