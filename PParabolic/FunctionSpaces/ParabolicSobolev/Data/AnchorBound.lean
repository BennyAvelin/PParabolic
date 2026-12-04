/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.Sobolev.SmoothPoincare
public import PParabolic.FunctionSpaces.TimeDependent.StandardAnalysis
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import PParabolic.FunctionSpaces.Sobolev.SobolevTruncation
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Group.Integral
public import PParabolic.Analysis.Geometry.EuclideanBall
namespace Wiener
end Wiener


public section
noncomputable section

namespace Wiener

open MeasureTheory Filter
open scoped ENNReal Topology

private theorem euclidean_lipschitz_to_max {n : ℕ} (L : NNReal)
    (f : PParabolic.Space n → ℝ)
    (hLip : ∀ x y, |f x - f y| ≤ (L:ℝ) * PParabolic.spatialLength (x-y)) :
    LipschitzWith (L * ‖PParabolic.HilbertVec.ofVecL n‖₊) f := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq]
  have hmap := (PParabolic.HilbertVec.ofVecL n).lipschitz.norm_sub_le x y
  have hlength : PParabolic.spatialLength (x-y) ≤
      (‖PParabolic.HilbertVec.ofVecL n‖₊ : ℝ) * dist x y := by
    calc
      PParabolic.spatialLength (x-y) = ‖PParabolic.HilbertVec.ofVecL n (x-y)‖ := by
        rw [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply]
      _ = ‖PParabolic.HilbertVec.ofVecL n x - PParabolic.HilbertVec.ofVecL n y‖ := by
        rw [map_sub]
      _ ≤ (‖PParabolic.HilbertVec.ofVecL n‖₊ : ℝ) * dist x y := hmap
  calc
    |f x - f y| ≤ (L:ℝ) * PParabolic.spatialLength (x-y) := hLip x y
    _ ≤ (L:ℝ) * (‖PParabolic.HilbertVec.ofVecL n‖₊ : ℝ) * dist x y := by
      calc
        (L:ℝ) * PParabolic.spatialLength (x-y) ≤
            (L:ℝ) * ((‖PParabolic.HilbertVec.ofVecL n‖₊ : ℝ) * dist x y) :=
          mul_le_mul_of_nonneg_left hlength L.2
        _ = (L:ℝ) * (‖PParabolic.HilbertVec.ofVecL n‖₊ : ℝ) * dist x y := by ring
    _ = ((L * ‖PParabolic.HilbertVec.ofVecL n‖₊ : NNReal) : ℝ) * dist x y := by
      simp only [NNReal.coe_mul]

private theorem euclidean_lipschitz_continuous {n : ℕ} (L : NNReal)
    (f : PParabolic.Space n → ℝ)
    (hLip : ∀ x y, |f x - f y| ≤ (L:ℝ) * PParabolic.spatialLength (x-y)) :
    Continuous f :=
  (euclidean_lipschitz_to_max L f hLip).continuous

private theorem volume_euclideanBall_translate {n : ℕ} (x₀ : PParabolic.Space n) (r : ℝ) :
    volume {x : PParabolic.Space n | PParabolic.spatialLength (x₀-x) < r} =
      volume (PParabolic.euclideanBall (n := n) r) := by
  let τ : PParabolic.Space n → PParabolic.Space n := fun y => x₀ + y
  let B : Set (PParabolic.Space n) := {x | PParabolic.spatialLength (x₀-x) < r}
  have hτ : MeasurePreserving τ volume volume := measurePreserving_add_left volume x₀
  have hmap := congrArg (fun μ : Measure (PParabolic.Space n) => μ B) hτ.map_eq
  have hBopen : IsOpen B := by
    dsimp [B]
    have hcont : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength (x₀-x)) := by
      have hsub : Continuous (fun x : PParabolic.Space n => x₀-x) :=
        continuous_const.sub continuous_id
      have h := ((PParabolic.HilbertVec.ofVecL n).continuous.comp hsub).norm
      simpa only [Function.comp_apply, PParabolic.Analysis.spatialLength_eq_norm,
        PParabolic.HilbertVec.ofVecL_apply] using h
    exact isOpen_Iio.preimage hcont
  rw [Measure.map_apply (by fun_prop) hBopen.measurableSet] at hmap
  have hpre : τ ⁻¹' B = PParabolic.euclideanBall (n := n) r := by
    ext y
    change PParabolic.spatialLength (x₀ - (x₀+y)) < r ↔ PParabolic.spatialLength y < r
    rw [show x₀ - (x₀+y) = -y by abel]
    simp only [PParabolic.Analysis.spatialLength_eq_norm]
    simp
  rw [hpre] at hmap
  exact hmap.symm

/-- A pointwise bound from the `L²` estimate and a spatial Lipschitz bound. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.lipschitz_L2_anchor_bound {n : ℕ} (f : PParabolic.Space n → ℝ) (L : NNReal) (M r : ℝ)
    (hr : 0 < r)
    (hLip : ∀ x y, |f x - f y| ≤ (L:ℝ) * PParabolic.spatialLength (x-y))
    (hLp : MemLp f (ENNReal.ofReal 2) volume)
    (hL2 : Real.sqrt (∫ x, |f x| ^ (2:ℝ) ∂volume) ≤ M)
    (x₀ : PParabolic.Space n) :
    (∀ x ∈ {y : PParabolic.Space n | PParabolic.spatialLength (x₀-y) < r},
      |f x₀| ≤ |f x| + L*r) ∧
    0 < volume {y : PParabolic.Space n | PParabolic.spatialLength (x₀-y) < r} ∧
    volume {y : PParabolic.Space n | PParabolic.spatialLength (x₀-y) < r} < ⊤ ∧
    volume {y : PParabolic.Space n | PParabolic.spatialLength (x₀-y) < r} =
      volume (PParabolic.euclideanBall (n := n) r) ∧
    |f x₀| ≤ M / Real.sqrt (volume (PParabolic.euclideanBall (n := n) r)).toReal + L*r := by
  let B : Set (PParabolic.Space n) := {x | PParabolic.spatialLength (x₀-x) < r}
  let μ : Measure (PParabolic.Space n) := volume.restrict B
  let m : ℝ := (volume B).toReal
  have hopen : IsOpen B := by
    dsimp [B]
    have hcont : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength (x₀-x)) := by
      have hsub : Continuous (fun x : PParabolic.Space n => x₀-x) :=
        continuous_const.sub continuous_id
      have h := ((PParabolic.HilbertVec.ofVecL n).continuous.comp hsub).norm
      simpa only [Function.comp_apply, PParabolic.Analysis.spatialLength_eq_norm,
        PParabolic.HilbertVec.ofVecL_apply] using h
    exact isOpen_Iio.preimage hcont
  have hmENN : 0 < volume B := by
    exact hopen.measure_pos volume ⟨x₀, by
      change PParabolic.spatialLength (x₀-x₀) < r
      simpa [PParabolic.spatialLength] using hr⟩
  have hvolume : volume B = volume (PParabolic.euclideanBall (n := n) r) := by
    simpa [B] using Wiener.volume_euclideanBall_translate x₀ r
  have hmTop : volume B < ⊤ := by
    rw [hvolume]
    have hBallCompact : IsCompact (closure (PParabolic.euclideanBall (n := n) r)) :=
      (PParabolic.Analysis.isBounded_euclideanBall (n := n) r).isCompact_closure
    exact lt_of_le_of_lt (measure_mono subset_closure) hBallCompact.measure_lt_top
  have hm : 0 < m := by
    dsimp [m]
    exact ENNReal.toReal_pos hmENN.ne' hmTop.ne
  have hμTop : μ Set.univ < ⊤ := by
    change (volume.restrict B) Set.univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact hmTop
  have hfinite : IsFiniteMeasure μ := ⟨hμTop⟩
  have hμle : μ ≤ volume := by
    dsimp [μ]
    exact Measure.restrict_le_self
  have hsqInt : Integrable (fun x => |f x| ^ (2:ℝ)) volume := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal (by norm_num : 0 ≤ (2:ℝ))] using
      hLp.integrable_norm_rpow (by norm_num) (by norm_num)
  have hsqNonneg : 0 ≤ᵐ[volume] fun x => |f x| ^ (2:ℝ) :=
    Filter.Eventually.of_forall fun x => Real.rpow_nonneg (abs_nonneg _) _
  have hsqLocal := integral_mono_measure hμle hsqNonneg hsqInt
  have hLpLocal : MemLp f (ENNReal.ofReal 2) μ := hLp.restrict B
  have hconst : MemLp (fun _ : PParabolic.Space n => (1 : ℝ)) (ENNReal.ofReal 2) μ := by
    exact @memLp_const (PParabolic.Space n) ℝ _ (ENNReal.ofReal 2) μ inferInstance 1 ⟨hμTop⟩
  have hLpInt : Integrable f μ :=
    @MemLp.integrable (PParabolic.Space n) ℝ _ μ inferInstance inferInstance
      (ENNReal.ofReal 2) (by norm_num) f
      hfinite hLpLocal
  have habsInt : Integrable (fun x => |f x|) μ := by
    simpa only [Real.norm_eq_abs] using hLpInt.norm
  have hholder := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hLpLocal hconst
  have hconstInt : ∫ x, ‖(1 : ℝ)‖ ^ (2:ℝ) ∂μ = m := by
    simp [μ, m, Measure.real]
  have hholder' : (∫ x, |f x| ∂μ) ≤ M * Real.sqrt m := by
    have hrootLocal : Real.sqrt (∫ x, |f x| ^ (2:ℝ) ∂μ) ≤ M := by
      have hroot := Real.sqrt_le_sqrt hsqLocal
      simpa only [Real.sqrt_eq_rpow] using hroot.trans hL2
    have hconv : (∫ x, |f x| ∂μ) ≤
        (∫ x, |f x| ^ (2:ℝ) ∂μ) ^ (1/2:ℝ) *
          (∫ x, ‖(1:ℝ)‖ ^ (2:ℝ) ∂μ) ^ (1/2:ℝ) := by
      simpa only [Real.norm_eq_abs, norm_one, mul_one] using hholder
    have hrootId : (∫ x, |f x| ^ (2:ℝ) ∂μ) ^ (1/2:ℝ) =
        Real.sqrt (∫ x, |f x| ^ (2:ℝ) ∂μ) := by
      rw [Real.sqrt_eq_rpow]
    rw [hrootId, hconstInt, Real.sqrt_eq_rpow] at hconv
    calc
      (∫ x, |f x| ∂μ) ≤ Real.sqrt (∫ x, |f x| ^ (2:ℝ) ∂μ) * Real.sqrt m := by
        simpa only [Real.sqrt_eq_rpow] using hconv
      _ ≤ M * Real.sqrt m := mul_le_mul_of_nonneg_right hrootLocal (Real.sqrt_nonneg _)
  have hpoint (x : PParabolic.Space n) (hx : x ∈ B) :
      |f x₀| ≤ |f x| + L*r := by
    have hdist : PParabolic.spatialLength (x₀-x) < r := by simpa [B] using hx
    have hdiff : |f x₀ - f x| ≤ L*r := by
      exact (hLip x₀ x).trans
        (mul_le_mul_of_nonneg_left hdist.le L.2)
    have hdecomp : f x₀ = f x + (f x₀ - f x) := by ring
    calc
      |f x₀| = |f x + (f x₀-f x)| := congrArg abs hdecomp
      _ ≤ |f x| + |f x₀-f x| := abs_add_le _ _
      _ ≤ |f x| + L*r := by linarith [hdiff]
  have hconstIntPoint : Integrable (fun _ : PParabolic.Space n => |f x₀|) μ :=
    @integrable_const (PParabolic.Space n) ℝ _ μ inferInstance hfinite |f x₀|
  have hconstLR : Integrable (fun _ : PParabolic.Space n => L*r) μ :=
    @integrable_const (PParabolic.Space n) ℝ _ μ inferInstance hfinite (L*r)
  have hsumInt : Integrable (fun x : PParabolic.Space n => |f x| + L*r) μ :=
    habsInt.add hconstLR
  have hmono := integral_mono_ae hconstIntPoint hsumInt (by
    filter_upwards [ae_restrict_mem hopen.measurableSet] with x hx
    exact hpoint x (by simpa [B] using hx))
  have hconstIntPoint' : ∫ x, |f x₀| ∂μ = m * |f x₀| := by
    simp [m, μ, Measure.real, smul_eq_mul]
  have hsumIntegral : ∫ x, (|f x| + L*r) ∂μ = (∫ x, |f x| ∂μ) + m*(L*r) := by
    rw [integral_add habsInt hconstLR, integral_const]
    simp [m, μ, Measure.real, smul_eq_mul]
  rw [hconstIntPoint', hsumIntegral] at hmono
  have hmul : m * |f x₀| ≤ M * Real.sqrt m + m*(L*r) := by
    linarith only [hmono, hholder']
  have hsqrt : 0 < Real.sqrt m := Real.sqrt_pos.2 hm
  have hsquare : Real.sqrt m * Real.sqrt m = m := by
    simpa only [pow_two] using Real.sq_sqrt hm.le
  have hdiv : |f x₀| ≤ M / Real.sqrt m + L*r := by
    apply le_of_mul_le_mul_left ?_ hm
    calc
      m * |f x₀| ≤ M * Real.sqrt m + m*(L*r) := hmul
      _ = m * (M / Real.sqrt m + L*r) := by
        have hcancel : M / Real.sqrt m * m = M * Real.sqrt m := by
          have hmroot : m / Real.sqrt m = Real.sqrt m := by
            calc
              m / Real.sqrt m = (Real.sqrt m * Real.sqrt m) / Real.sqrt m := by rw [hsquare]
              _ = Real.sqrt m := by field_simp [ne_of_gt hsqrt]
          calc
            M / Real.sqrt m * m = M * (m / Real.sqrt m) := by ring
            _ = M * Real.sqrt m := by rw [hmroot]
        calc
          M * Real.sqrt m + m*(L*r) =
              (M / Real.sqrt m) * m + m*(L*r) := by rw [hcancel]
          _ = m * (M / Real.sqrt m + L*r) := by ring
  have hmEq : m = (volume (PParabolic.euclideanBall (n := n) r)).toReal := by
    dsimp [m]
    rw [hvolume]
  rw [hmEq] at hdiv
  have hfinal : |f x₀| ≤ M / Real.sqrt (volume (PParabolic.euclideanBall (n := n) r)).toReal + L*r := by
    simpa [m, hsqrt] using hdiv
  have hpoint' : ∀ x ∈ {y : PParabolic.Space n | PParabolic.spatialLength (x₀-y) < r},
      |f x₀| ≤ |f x| + L*r := by
    intro x hx
    exact hpoint x (by simpa [B] using hx)
  exact ⟨hpoint', hmENN, hmTop, hvolume, hfinal⟩

private structure AnchorCompactStage {n : ℕ}
    (K : ℕ → Set (PParabolic.Space n)) (u : ℕ → PParabolic.Space n → ℝ) (m : ℕ) where
  indices : ℕ → ℕ
  limit : K m → ℝ
  strict : StrictMono indices
  continuous : Continuous limit
  converges : TendstoUniformly (fun j x => u (indices j) x.1) limit atTop

private theorem anchor_compact_stage_select {n : ℕ}
    (K : ℕ → Set (PParabolic.Space n)) (u : ℕ → PParabolic.Space n → ℝ)
    (hcompact : ∀ m, IsCompact (K m))
    (hcont : ∀ j, Continuous (u j))
    (hbound : ∀ m, ∃ C : ℝ, ∀ j x, x ∈ K m → |u j x| ≤ C)
    (hequi : ∀ m, Equicontinuous (fun j (x : K m) => u j x.1))
    (m : ℕ) (s : ℕ → ℕ) :
    ∃ (t : ℕ → ℕ) (g : K m → ℝ), StrictMono t ∧ Continuous g ∧
      TendstoUniformly (fun j x => u (s (t j)) x.1) g atTop := by
  have hKspace : CompactSpace (K m) := isCompact_iff_compactSpace.mp (hcompact m)
  let F : ℕ → K m → ℝ := fun j x => u (s j) x.1
  have hFcont : ∀ j, Continuous (F j) := by
    intro j
    exact (hcont (s j)).comp continuous_subtype_val
  have hFequi : Equicontinuous F := by
    intro x
    unfold EquicontinuousAt
    intro W hW
    have h := hequi m x W hW
    filter_upwards [h] with y hy
    intro j
    exact hy (s j)
  obtain ⟨C,hC⟩ := hbound m
  have hFbound : ∃ C : ℝ, ∀ j x, |F j x| ≤ C := by
    refine ⟨C,?_⟩
    intro j x
    exact hC (s j) x.1 x.2
  obtain ⟨g, t, ht, hg, hlim⟩ :=
    @PParabolic.FunctionSpaces.Internal.exists_uniformly_convergent_subsequence (K m)
      (inferInstance : MetricSpace (K m)) hKspace F hFcont hFequi hFbound
  exact ⟨t,g,hg,ht,by simpa [F] using hlim⟩

private structure AnchorCompactStageExtension {n : ℕ}
    (K : ℕ → Set (PParabolic.Space n)) (u : ℕ → PParabolic.Space n → ℝ)
    (m : ℕ) (prev : AnchorCompactStage K u m) where
  selector : ℕ → ℕ
  next : AnchorCompactStage K u (m+1)
  selectorStrict : StrictMono selector
  indicesEq : next.indices = prev.indices ∘ selector

private theorem anchor_compact_stage_extend {n : ℕ}
    (K : ℕ → Set (PParabolic.Space n)) (u : ℕ → PParabolic.Space n → ℝ)
    (hcompact : ∀ m, IsCompact (K m))
    (hcont : ∀ j, Continuous (u j))
    (hbound : ∀ m, ∃ C : ℝ, ∀ j x, x ∈ K m → |u j x| ≤ C)
    (hequi : ∀ m, Equicontinuous (fun j (x : K m) => u j x.1))
    (m : ℕ) (prev : AnchorCompactStage K u m) :
    Nonempty (AnchorCompactStageExtension K u m prev) := by
  obtain ⟨t,g,ht,hg,hlim⟩ :=
    anchor_compact_stage_select K u hcompact hcont hbound hequi (m+1) prev.indices
  refine ⟨⟨t,⟨prev.indices ∘ t,g,prev.strict.comp ht,hg,?_⟩,ht,rfl⟩⟩
  simpa only [Function.comp_apply] using hlim

private noncomputable def anchor_compact_stage_extension {n : ℕ}
    (K : ℕ → Set (PParabolic.Space n)) (u : ℕ → PParabolic.Space n → ℝ)
    (hcompact : ∀ m, IsCompact (K m))
    (hcont : ∀ j, Continuous (u j))
    (hbound : ∀ m, ∃ C : ℝ, ∀ j x, x ∈ K m → |u j x| ≤ C)
    (hequi : ∀ m, Equicontinuous (fun j (x : K m) => u j x.1))
    (m : ℕ) (prev : AnchorCompactStage K u m) :
    AnchorCompactStageExtension K u m prev :=
  Classical.choice (anchor_compact_stage_extend K u hcompact hcont hbound hequi m prev)

private structure AnchorCompactChainState {n : ℕ}
    (K : ℕ → Set (PParabolic.Space n)) (u : ℕ → PParabolic.Space n → ℝ) (m : ℕ) where
  stage : AnchorCompactStage K u m
  selector : ℕ → ℕ
  selectorStrict : StrictMono selector

private noncomputable def anchor_compact_chain {n : ℕ}
    (K : ℕ → Set (PParabolic.Space n)) (u : ℕ → PParabolic.Space n → ℝ)
    (hcompact : ∀ m, IsCompact (K m))
    (hcont : ∀ j, Continuous (u j))
    (hbound : ∀ m, ∃ C : ℝ, ∀ j x, x ∈ K m → |u j x| ≤ C)
    (hequi : ∀ m, Equicontinuous (fun j (x : K m) => u j x.1))
    (base : AnchorCompactStage K u 0) :
    (m : ℕ) → AnchorCompactChainState K u m :=
  Nat.rec ⟨base,id,strictMono_id⟩ (fun m prev =>
    let e := anchor_compact_stage_extension K u hcompact hcont hbound hequi
      m prev.stage
    ⟨e.next,e.selector,e.selectorStrict⟩)

private theorem anchor_compact_chain_step {n : ℕ}
    (K : ℕ → Set (PParabolic.Space n)) (u : ℕ → PParabolic.Space n → ℝ)
    (hcompact : ∀ m, IsCompact (K m))
    (hcont : ∀ j, Continuous (u j))
    (hbound : ∀ m, ∃ C : ℝ, ∀ j x, x ∈ K m → |u j x| ≤ C)
    (hequi : ∀ m, Equicontinuous (fun j (x : K m) => u j x.1))
    (base : AnchorCompactStage K u 0) (m : ℕ) :
    (@anchor_compact_chain n K u hcompact hcont hbound hequi base (m+1)).stage.indices =
      (@anchor_compact_chain n K u hcompact hcont hbound hequi base m).stage.indices ∘
        (@anchor_compact_chain n K u hcompact hcont hbound hequi base (m+1)).selector := by
  change (anchor_compact_stage_extension K u hcompact hcont hbound hequi m
      (anchor_compact_chain K u hcompact hcont hbound hequi base m).stage).next.indices =
    (anchor_compact_chain K u hcompact hcont hbound hequi base m).stage.indices ∘
      (anchor_compact_stage_extension K u hcompact hcont hbound hequi m
        (anchor_compact_chain K u hcompact hcont hbound hequi base m).stage).selector
  exact (anchor_compact_stage_extension K u hcompact hcont hbound hequi m
    (anchor_compact_chain K u hcompact hcont hbound hequi base m).stage).indicesEq

private theorem anchor_diagonal_uniform {n : ℕ}
    (K : ℕ → Set (PParabolic.Space n)) (u : ℕ → PParabolic.Space n → ℝ)
    (hcompact : ∀ m, IsCompact (K m))
    (hcont : ∀ j, Continuous (u j))
    (hbound : ∀ m, ∃ C : ℝ, ∀ j x, x ∈ K m → |u j x| ≤ C)
    (hequi : ∀ m, Equicontinuous (fun j (x : K m) => u j x.1))
    (base : AnchorCompactStage K u 0) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ g : ∀ m, K m → ℝ,
        (∀ m, TendstoUniformly (fun j (x : K m) => u (σ j) x.1) (g m) atTop) ∧
        (∀ m k, m ≤ k → ∀ x, ∀ hxm : x ∈ K m, ∀ hxk : x ∈ K k,
          g k ⟨x,hxk⟩ = g m ⟨x,hxm⟩) := by
  classical
  let chain := anchor_compact_chain K u hcompact hcont hbound hequi base
  have hchainStep (m : ℕ) :
      (chain (m+1)).stage.indices = (chain m).stage.indices ∘ (chain (m+1)).selector :=
    anchor_compact_chain_step K u hcompact hcont hbound hequi base m
  let σ : ℕ → ℕ := fun j => (chain j).stage.indices j
  have hNestedDist : ∀ m d : ℕ, ∃ t : ℕ → ℕ, StrictMono t ∧
      (chain (m+d)).stage.indices = (chain m).stage.indices ∘ t := by
    intro m d
    induction d with
    | zero =>
        refine ⟨id,strictMono_id,?_⟩
        simp
    | succ d ih =>
        obtain ⟨t,ht,heq⟩ := ih
        refine ⟨t ∘ (chain (m+d+1)).selector,
          ht.comp (chain (m+d+1)).selectorStrict,?_⟩
        calc
          (chain (m+(d+1))).stage.indices = (chain (m+d+1)).stage.indices := by congr 1
          _ = (chain (m+d)).stage.indices ∘ (chain (m+d+1)).selector := hchainStep (m+d)
          _ = ((chain m).stage.indices ∘ t) ∘ (chain (m+d+1)).selector :=
            congrArg (fun s : ℕ → ℕ => s ∘ (chain (m+d+1)).selector) heq
          _ = (chain m).stage.indices ∘ (t ∘ (chain (m+d+1)).selector) :=
            Function.comp_assoc _ _ _
  have hNested (m k : ℕ) (hmk : m ≤ k) :
      ∃ t : ℕ → ℕ, StrictMono t ∧
        (chain k).stage.indices = (chain m).stage.indices ∘ t := by
    obtain ⟨t,ht,heq⟩ := hNestedDist m (k-m)
    refine ⟨t,ht,?_⟩
    have hadd : m+(k-m)=k := by omega
    rw [hadd] at heq
    exact heq
  have hσ : StrictMono σ := by
    intro a b hab
    obtain ⟨t,ht,heq⟩ := hNested a b (Nat.le_of_lt hab)
    have habt : a < t b := lt_of_lt_of_le hab ((StrictMono.id_le ht) b)
    dsimp [σ]
    rw [heq]
    exact (chain a).stage.strict habt
  have hdiag (m : ℕ) :
      TendstoUniformly (fun j (x : K m) => u (σ j) x.1)
        (chain m).stage.limit atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := Filter.eventually_atTop.1
      ((Metric.tendstoUniformly_iff.mp (chain m).stage.converges) ε hε)
    apply Filter.eventually_atTop.2
    refine ⟨max m N,?_⟩
    intro j hj x
    have hmj : m≤j := le_trans (le_max_left _ _) hj
    have hNj : N≤j := le_trans (le_max_right _ _) hj
    obtain ⟨t,ht,heq⟩ := hNested m j hmj
    have hNt : N≤t j := le_trans hNj ((StrictMono.id_le ht) j)
    have hindex : σ j=(chain m).stage.indices (t j) := by
      dsimp [σ]
      rw [heq]
      rfl
    rw [hindex]
    exact hN (t j) hNt x
  let g : ∀ m, K m → ℝ := fun m => (chain m).stage.limit
  have hdiag' : ∀ m, TendstoUniformly (fun j (x : K m) => u (σ j) x.1) (g m) atTop := by
    intro m
    exact hdiag m
  have hagree : ∀ m k, m ≤ k → ∀ x, ∀ hxm : x ∈ K m, ∀ hxk : x ∈ K k,
      g k ⟨x,hxk⟩ = g m ⟨x,hxm⟩ := by
    intro m k hmk x hxm hxk
    have hmk' : Tendsto (fun j => u (σ j) x) atTop
        (𝓝 (g m ⟨x,hxm⟩)) := by
      simpa only [g, Function.comp_apply] using (hdiag m).tendsto_at ⟨x,hxm⟩
    have hkk' : Tendsto (fun j => u (σ j) x) atTop
        (𝓝 (g k ⟨x,hxk⟩)) := by
      simpa only [g, Function.comp_apply] using (hdiag k).tendsto_at ⟨x,hxk⟩
    exact tendsto_nhds_unique hkk' hmk'
  exact ⟨σ,hσ,g,hdiag',hagree⟩

/-- A common Lipschitz modulus and one reference value give a locally uniform subsequence. -/
private theorem exists_equilipschitz_locally_uniform_subsequence {n : ℕ}
    (u : ℕ → PParabolic.Space n → ℝ) (L : NNReal)
    (hLip : ∀ j x y, |u j x - u j y| ≤ (L:ℝ) * PParabolic.spatialLength (x-y))
    (hbase : ∃ C : ℝ, ∀ j, |u j 0| ≤ C) :
    ∃ (v : PParabolic.Space n → ℝ) (σ : ℕ → ℕ), StrictMono σ ∧
      (∀ x y, |v x - v y| ≤ (L:ℝ) * PParabolic.spatialLength (x-y)) ∧ Continuous v ∧
      (∀ E : Set (PParabolic.Space n), IsCompact E →
        TendstoUniformlyOn (fun j => u (σ j)) v atTop E) ∧
      (∀ R : ℝ, 0 ≤ R → ∃ C : ℝ, ∀ j x,
        PParabolic.spatialLength x ≤ R → |u j x| ≤ C) ∧
      (∀ R : ℝ, 0 ≤ R →
        Equicontinuous (fun j (x : {y : PParabolic.Space n // PParabolic.spatialLength y ≤ R}) => u j x.1)) ∧
      ∃ g : ∀ (m : ℕ), {x : PParabolic.Space n // PParabolic.spatialLength x ≤ (m:ℝ)+1} → ℝ,
        (∀ (m : ℕ), TendstoUniformly (fun (j : ℕ) (x : {y : PParabolic.Space n // PParabolic.spatialLength y ≤ (m:ℝ)+1}) =>
          u (σ j) x.1) (g m) atTop) ∧
        (∀ (m k : ℕ), m ≤ k → ∀ (x : PParabolic.Space n), ∀ hxm : PParabolic.spatialLength x ≤ (m:ℝ)+1,
          ∀ hxk : PParabolic.spatialLength x ≤ (k:ℝ)+1,
            g k ⟨x,hxk⟩ = g m ⟨x,hxm⟩) := by
  classical
  let Lmax : NNReal := L * ‖PParabolic.HilbertVec.ofVecL n‖₊
  have hLipMax (j : ℕ) : LipschitzWith Lmax (u j) := by
    simpa [Lmax] using euclidean_lipschitz_to_max L (u j) (hLip j)
  let K : ℕ → Set (PParabolic.Space n) := fun m =>
    {x | PParabolic.spatialLength x ≤ (m:ℝ)+1}
  have hKimage (m : ℕ) : K m =
      PParabolic.HilbertVec.toVec '' Metric.closedBall (0 : PParabolic.HilbertVec n) ((m:ℝ)+1) := by
    ext x
    constructor
    · intro hx
      refine ⟨PParabolic.HilbertVec.ofVec x, ?_, PParabolic.HilbertVec.toVec_ofVec x⟩
      change dist (PParabolic.HilbertVec.ofVec x) 0 ≤ (m:ℝ)+1
      rw [dist_zero_right, ← PParabolic.Analysis.spatialLength_eq_norm]
      exact hx
    · rintro ⟨y,hy,rfl⟩
      change PParabolic.spatialLength (PParabolic.HilbertVec.toVec y) ≤ (m:ℝ)+1
      simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVec_toVec,
        dist_zero_right] using Metric.mem_closedBall.mp hy
  have hKcompact (m : ℕ) : IsCompact (K m) := by
    rw [hKimage]
    exact (isCompact_closedBall (0 : PParabolic.HilbertVec n) ((m:ℝ)+1)).image
      (PParabolic.HilbertVec.continuousLinearEquivVec n).continuous
  have hcont (j : ℕ) : Continuous (u j) := (hLipMax j).continuous
  obtain ⟨C,hC⟩ := hbase
  have hbound (m : ℕ) : ∃ C' : ℝ, ∀ j x, x ∈ K m → |u j x| ≤ C' := by
    refine ⟨C+(L:ℝ)*((m:ℝ)+1),?_⟩
    intro j x hx
    have hdist : PParabolic.spatialLength x ≤ (m:ℝ)+1 := by simpa [K] using hx
    have hdiff : |u j x-u j 0| ≤ (L:ℝ)*((m:ℝ)+1) := by
      calc
        |u j x-u j 0| ≤ (L:ℝ)*PParabolic.spatialLength (x-0) := hLip j x 0
        _ ≤ (L:ℝ)*((m:ℝ)+1) := by
          rw [sub_zero]
          exact mul_le_mul_of_nonneg_left hdist L.2
    have htri : |u j x| ≤ |u j 0| + |u j x-u j 0| := by
      have heq : u j x = u j 0 + (u j x-u j 0) := by ring
      calc
        |u j x| = |u j 0 + (u j x-u j 0)| := congrArg abs heq
        _ ≤ |u j 0| + |u j x-u j 0| := abs_add_le _ _
    calc
      |u j x| ≤ |u j 0| + |u j x-u j 0| := htri
      _ ≤ C+(L:ℝ)*((m:ℝ)+1) := add_le_add (hC j) hdiff
  have hequi (m : ℕ) : Equicontinuous (fun j (x : K m) => u j x.1) := by
    intro x
    unfold EquicontinuousAt
    intro W hW
    obtain ⟨ε,hε,hWs⟩ := Metric.uniformity_basis_dist.mem_iff.mp hW
    let δ := ε / ((Lmax:ℝ)+1)
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hcost : (Lmax:ℝ)*δ < ε := by
      dsimp [δ]
      rw [← mul_div_assoc]
      exact (div_lt_iff₀ (by positivity : 0 < (Lmax:ℝ)+1)).2
        (by nlinarith [hε, Lmax.2])
    apply (Metric.eventually_nhds_iff_ball).2
    refine ⟨δ,hδ,?_⟩
    intro y hy j
    apply hWs
    have hy' : dist y x < δ := Metric.mem_ball.mp hy
    have hdist : dist x.1 y.1 < δ := by
      change dist (y.1 : PParabolic.Space n) (x.1 : PParabolic.Space n) < δ at hy'
      simpa only [dist_comm] using hy'
    have hLipxy := (hLipMax j).norm_sub_le x.1 y.1
    have hval : |u j x.1-u j y.1| ≤ (Lmax:ℝ)*dist x.1 y.1 := by
      rw [Real.norm_eq_abs] at hLipxy
      simpa [dist_eq_norm] using hLipxy
    change dist (u j x.1) (u j y.1) < ε
    rw [Real.dist_eq]
    exact lt_of_le_of_lt hval (lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left hdist.le Lmax.2) hcost)
  obtain ⟨t₀,g₀,ht₀,hg₀,hlim₀⟩ :=
    anchor_compact_stage_select K u hKcompact hcont hbound hequi 0 id
  let base : AnchorCompactStage K u 0 := ⟨t₀,g₀,ht₀,hg₀,hlim₀⟩
  obtain ⟨σ,hσ,g,hdiag,hagree⟩ :=
    anchor_diagonal_uniform K u hKcompact hcont hbound hequi base
  have hKexhaust (x : PParabolic.Space n) : ∃ m, x ∈ K m := by
    obtain ⟨m,hm⟩ := exists_nat_gt (PParabolic.spatialLength x)
    refine ⟨m,?_⟩
    change PParabolic.spatialLength x ≤ (m:ℝ)+1
    exact le_trans hm.le (by linarith)
  have hlimit (x : PParabolic.Space n) : ∃ a : ℝ, Tendsto (fun j => u (σ j) x) atTop (𝓝 a) := by
    obtain ⟨m,hm⟩ := hKexhaust x
    let y : K m := ⟨x,hm⟩
    exact ⟨g m y, by
      simpa only [Function.comp_apply] using (hdiag m).tendsto_at y⟩
  let v : PParabolic.Space n → ℝ := fun x => Classical.choose (hlimit x)
  have hvTend (x : PParabolic.Space n) : Tendsto (fun j => u (σ j) x) atTop (𝓝 (v x)) := by
    dsimp [v]
    exact Classical.choose_spec (hlimit x)
  have hVeq (m : ℕ) (x : PParabolic.Space n) (hx : x ∈ K m) :
      v x = g m ⟨x,hx⟩ := by
    exact tendsto_nhds_unique (hvTend x) (by
      simpa only [Function.comp_apply] using (hdiag m).tendsto_at ⟨x,hx⟩)
  have hVlip : ∀ x y, |v x-v y| ≤ (L:ℝ)*PParabolic.spatialLength (x-y) := by
    intro x y
    have hdistTend := (hvTend x).dist (hvTend y)
    have hclosed : dist (v x) (v y) ≤ (L:ℝ)*PParabolic.spatialLength (x-y) :=
      isClosed_Iic.mem_of_tendsto hdistTend
        (Filter.Eventually.of_forall fun j => by
          rw [Real.dist_eq]
          exact hLip (σ j) x y)
    simpa only [Real.dist_eq] using hclosed
  have huniformK (m : ℕ) :
      TendstoUniformlyOn (fun j => u (σ j)) v atTop (K m) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := Filter.eventually_atTop.1
      ((Metric.tendstoUniformly_iff.mp (hdiag m)) (ε/2) (by linarith))
    refine Filter.eventually_atTop.2 ⟨N,?_⟩
    intro j hj x hx
    rw [hVeq m x hx]
    have hclose := hN j hj ⟨x,hx⟩
    exact lt_of_lt_of_le hclose (by linarith)
  have huniform (E : Set (PParabolic.Space n)) (hE : IsCompact E) :
      TendstoUniformlyOn (fun j => u (σ j)) v atTop E := by
    have hEvec : IsCompact (PParabolic.HilbertVec.ofVecL n '' E) :=
      hE.image (PParabolic.HilbertVec.ofVecL n).continuous
    obtain ⟨R,hER⟩ :=
      (Metric.isBounded_iff_subset_closedBall (0 : PParabolic.HilbertVec n)).mp hEvec.isBounded
    obtain ⟨m,hm⟩ := exists_nat_gt (max R 0)
    have hEsub : E ⊆ K m := by
      intro x hx
      have hximage : PParabolic.HilbertVec.ofVecL n x ∈ PParabolic.HilbertVec.ofVecL n '' E := ⟨x,hx,rfl⟩
      have hxR : dist (PParabolic.HilbertVec.ofVecL n x) 0 ≤ R :=
        Metric.mem_closedBall.mp (hER hximage)
      have hlength : PParabolic.spatialLength x ≤ R := by
        simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply,
          dist_zero_right] using hxR
      have hRm : R ≤ (m:ℝ)+1 := by
        have hRmax : R ≤ max R 0 := le_max_left _ _
        linarith
      change PParabolic.spatialLength x ≤ (m:ℝ)+1
      exact hlength.trans hRm
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := Filter.eventually_atTop.1
      ((Metric.tendstoUniformlyOn_iff.mp (huniformK m)) ε hε)
    refine Filter.eventually_atTop.2 ⟨N,?_⟩
    intro j hj x hx
    exact hN j hj x (hEsub hx)
  have hclosedBound : ∀ R : ℝ, 0 ≤ R → ∃ C : ℝ, ∀ j x,
      PParabolic.spatialLength x ≤ R → |u j x| ≤ C := by
    intro R hR
    obtain ⟨m,hm⟩ := exists_nat_gt R
    obtain ⟨C,hC⟩ := hbound m
    refine ⟨C,?_⟩
    intro j x hx
    apply hC j x
    change PParabolic.spatialLength x ≤ (m:ℝ)+1
    exact hx.trans (by linarith [hm])
  have hclosedEqui : ∀ R : ℝ, 0 ≤ R →
      Equicontinuous (fun j (x : {y : PParabolic.Space n // PParabolic.spatialLength y ≤ R}) => u j x.1) := by
    intro R _hR x
    unfold EquicontinuousAt
    intro W hW
    obtain ⟨ε,hε,hWs⟩ := Metric.uniformity_basis_dist.mem_iff.mp hW
    let δ := ε / ((Lmax:ℝ)+1)
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hcost : (Lmax:ℝ)*δ < ε := by
      dsimp [δ]
      rw [← mul_div_assoc]
      exact (div_lt_iff₀ (by positivity : 0 < (Lmax:ℝ)+1)).2
        (by nlinarith [hε, Lmax.2])
    apply (Metric.eventually_nhds_iff_ball).2
    refine ⟨δ,hδ,?_⟩
    intro y hy j
    apply hWs
    have hy' : dist y x < δ := Metric.mem_ball.mp hy
    have hdist : dist x.1 y.1 < δ := by
      change dist (y.1 : PParabolic.Space n) (x.1 : PParabolic.Space n) < δ at hy'
      simpa only [dist_comm] using hy'
    have hLipxy := (hLipMax j).norm_sub_le x.1 y.1
    have hval : |u j x.1-u j y.1| ≤ (Lmax:ℝ)*dist x.1 y.1 := by
      rw [Real.norm_eq_abs] at hLipxy
      simpa [dist_eq_norm] using hLipxy
    change dist (u j x.1) (u j y.1) < ε
    rw [Real.dist_eq]
    exact lt_of_le_of_lt hval (lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left hdist.le Lmax.2) hcost)
  exact ⟨v,σ,hσ,hVlip,(euclidean_lipschitz_to_max L v hVlip).continuous,
    huniform,hclosedBound,hclosedEqui,⟨g,hdiag,hagree⟩⟩

/-- An `L²` average estimate gives a reference value for compactness of a
uniformly Lipschitz family. The full statement also identifies the local `L²`
limit. -/
private theorem lipschitz_L2_sequence_bound_and_subsequence {n : ℕ}
    (u : ℕ → PParabolic.Space n → ℝ) (L : NNReal) (M : ℝ)
    (hLip : ∀ k x y, |u k x - u k y| ≤ (L:ℝ) * PParabolic.spatialLength (x-y))
    (hLp : ∀ k, MemLp (u k) (ENNReal.ofReal 2) volume)
    (hL2 : ∀ k, Real.sqrt (∫ x, |u k x| ^ (2:ℝ) ∂volume) ≤ M) :
    (∀ k x₀ r, 0 < r →
      |u k x₀| ≤ M / Real.sqrt (volume (PParabolic.euclideanBall (n := n) r)).toReal + (L:ℝ)*r) ∧
    ∃ (v : PParabolic.Space n → ℝ) (σ : ℕ → ℕ), StrictMono σ ∧
      (∀ x y, |v x - v y| ≤ (L:ℝ) * PParabolic.spatialLength (x-y)) ∧ Continuous v ∧
      ∀ E : Set (PParabolic.Space n), IsCompact E →
        TendstoUniformlyOn (fun j => u (σ j)) v atTop E := by
  have hpoint : ∀ k x₀ r, 0 < r →
      |u k x₀| ≤ M / Real.sqrt (volume (PParabolic.euclideanBall (n := n) r)).toReal + (L:ℝ)*r := by
    intro k x₀ r hr
    rcases PParabolic.FunctionSpaces.Internal.lipschitz_L2_anchor_bound (u k) L M r hr (hLip k) (hLp k) (hL2 k) x₀ with
      ⟨_,_,_,_,hfinal⟩
    exact hfinal
  let C : ℝ := M / Real.sqrt (volume (PParabolic.euclideanBall (n := n) 1)).toReal + (L:ℝ)
  have hbase : ∃ C' : ℝ, ∀ k, |u k 0| ≤ C' := by
    refine ⟨C,?_⟩
    intro k
    have h := hpoint k 0 1 zero_lt_one
    simpa only [C, mul_one] using h
  obtain ⟨v,σ,hσ,hVlip,hVcont,huniform,_,_,_⟩ :=
    exists_equilipschitz_locally_uniform_subsequence u L hLip hbase
  exact ⟨hpoint,v,σ,hσ,hVlip,hVcont,huniform⟩

private theorem continuous_eq_of_ae_eq_on_open {n : ℕ} {f g : PParabolic.Space n → ℝ}
    (hf : Continuous f) (hg : Continuous g) {U : Set (PParabolic.Space n)}
    (hU : IsOpen U) (x : PParabolic.Space n) (hx : x ∈ U)
    (hae : f =ᵐ[volume.restrict U] g) : f x = g x := by
  by_contra hne
  let V : Set (PParabolic.Space n) := {y | 0 < dist (f y) (g y)}
  have hVopen : IsOpen V := by
    dsimp [V]
    exact isOpen_Ioi.preimage (hf.dist hg)
  have hxV : x ∈ V := by
    dsimp [V]
    exact dist_pos.mpr hne
  let W : Set (PParabolic.Space n) := V ∩ U
  have hWopen : IsOpen W := hVopen.inter hU
  have hxW : x ∈ W := ⟨hxV,hx⟩
  have hWpos : 0 < volume W := hWopen.measure_pos volume ⟨x,hxW⟩
  have hbad : (volume.restrict U) {y | f y ≠ g y} = 0 := ae_iff.mp hae
  rw [Measure.restrict_apply' hU.measurableSet] at hbad
  have hWsub : W ⊆ {y | f y ≠ g y} ∩ U := by
    intro y hy
    rcases hy with ⟨hyV,hyU⟩
    change 0 < dist (f y) (g y) at hyV
    exact ⟨dist_pos.mp hyV,hyU⟩
  have hWzero : volume W = 0 := by
    apply le_antisymm
    · calc
        volume W ≤ volume ({y | f y ≠ g y} ∩ U) := measure_mono hWsub
        _ = 0 := hbad
    · exact bot_le
  exact (ne_of_gt hWpos) hWzero

/-- An equi-Lipschitz, globally L2-bounded sequence has a locally uniform
subsequence whose limit is the unique continuous Lipschitz representative of
its prescribed local L2 limit. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.lipschitz_L2loc_limit_representative {n : ℕ}
    (u : ℕ → PParabolic.Space n → ℝ) (L : NNReal) (M : ℝ)
    (hLip : ∀ k x y, |u k x - u k y| ≤ (L:ℝ) * PParabolic.spatialLength (x-y))
    (hLp : ∀ k, MemLp (u k) (ENNReal.ofReal 2) volume)
    (hL2 : ∀ k, Real.sqrt (∫ x, |u k x| ^ (2:ℝ) ∂volume) ≤ M) :
    (∀ k x₀ r, 0 < r →
      |u k x₀| ≤ M / Real.sqrt (volume (PParabolic.euclideanBall (n := n) r)).toReal + (L:ℝ)*r) ∧
    (∀ k x₀ r, 0 < r →
      (∀ x ∈ {y : PParabolic.Space n | PParabolic.spatialLength (x₀-y) < r},
        |u k x₀| ≤ |u k x| + (L:ℝ)*r) ∧
      0 < volume {y : PParabolic.Space n | PParabolic.spatialLength (x₀-y) < r} ∧
      volume {y : PParabolic.Space n | PParabolic.spatialLength (x₀-y) < r} < ⊤ ∧
      volume {y : PParabolic.Space n | PParabolic.spatialLength (x₀-y) < r} =
        volume (PParabolic.euclideanBall (n := n) r)) ∧
    (∀ x₀ : PParabolic.Space n, ∀ R : ℝ, 0 ≤ R → ∃ C : ℝ, ∀ k x,
      PParabolic.spatialLength (x₀-x) ≤ R → |u k x| ≤ C) ∧
    (∀ x₀ : PParabolic.Space n, ∀ R : ℝ, 0 ≤ R → ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ ∀ k x y,
        PParabolic.spatialLength (x₀-x) ≤ R → PParabolic.spatialLength (x₀-y) ≤ R →
        PParabolic.spatialLength (x-y) < δ → |u k x-u k y| < ε) ∧
    (∀ g : PParabolic.Space n → ℝ, Continuous g → g =ᵐ[volume] 0 → ∀ x, g x = 0) ∧
    (∀ f : PParabolic.Space n → ℝ,
      (∀ R : ℝ, 0 < R →
        MemLp f (ENNReal.ofReal 2) (volume.restrict (PParabolic.euclideanBall (n := n) R))) →
      (∀ R : ℝ, 0 < R →
        Tendsto (fun k => eLpNorm (fun x => u k x - f x) (ENNReal.ofReal 2)
          (volume.restrict (PParabolic.euclideanBall (n := n) R))) atTop (𝓝 0)) →
      ∃ (v : PParabolic.Space n → ℝ) (σ : ℕ → ℕ), StrictMono σ ∧
        (∀ x y, |v x-v y| ≤ (L:ℝ)*PParabolic.spatialLength (x-y)) ∧ Continuous v ∧
        (∀ K : Set (PParabolic.Space n), IsCompact K →
          TendstoUniformlyOn (fun j => u (σ j)) v atTop K) ∧
        (∀ R : ℝ, 0 < R → v =ᵐ[volume.restrict (PParabolic.euclideanBall (n := n) R)] f) ∧
        v =ᵐ[volume] f ∧
        (∃ g : ∀ (m : ℕ), {x : PParabolic.Space n // PParabolic.spatialLength x ≤ (m:ℝ)+1} → ℝ,
          (∀ (m : ℕ), TendstoUniformly (fun j (x : {y : PParabolic.Space n // PParabolic.spatialLength y ≤ (m:ℝ)+1}) =>
            u (σ j) x.1) (g m) atTop) ∧
          (∀ (m k : ℕ), m ≤ k → ∀ (x : PParabolic.Space n), ∀ hxm : PParabolic.spatialLength x ≤ (m:ℝ)+1,
            ∀ hxk : PParabolic.spatialLength x ≤ (k:ℝ)+1,
              g k ⟨x,hxk⟩ = g m ⟨x,hxm⟩)) ∧
        (∀ w : PParabolic.Space n → ℝ,
          (∀ x y, |w x-w y| ≤ (L:ℝ)*PParabolic.spatialLength (x-y)) → Continuous w →
          (∀ R : ℝ, 0 < R → w =ᵐ[volume.restrict (PParabolic.euclideanBall (n := n) R)] f) → w = v) ∧
        (∀ (τ : ℕ → ℕ) (w : PParabolic.Space n → ℝ), StrictMono τ →
          (∀ K : Set (PParabolic.Space n), IsCompact K →
            TendstoUniformlyOn (fun j => u (τ j)) w atTop K) →
          (∀ x y, |w x-w y| ≤ (L:ℝ)*PParabolic.spatialLength (x-y)) → Continuous w →
          (∀ R : ℝ, 0 < R → w =ᵐ[volume.restrict (PParabolic.euclideanBall (n := n) R)] f) ∧ w = v)) := by
  have hpoint (k : ℕ) (x₀ : PParabolic.Space n) (r : ℝ) (hr : 0 < r) :
      |u k x₀| ≤ M / Real.sqrt (volume (PParabolic.euclideanBall (n := n) r)).toReal + (L:ℝ)*r := by
    rcases PParabolic.FunctionSpaces.Internal.lipschitz_L2_anchor_bound (u k) L M r hr (hLip k) (hLp k) (hL2 k) x₀ with
      ⟨_,_,_,_,hfinal⟩
    exact hfinal
  have hdetail : ∀ k x₀ r, 0 < r →
      (∀ x ∈ {y : PParabolic.Space n | PParabolic.spatialLength (x₀-y) < r},
        |u k x₀| ≤ |u k x| + (L:ℝ)*r) ∧
      0 < volume {y : PParabolic.Space n | PParabolic.spatialLength (x₀-y) < r} ∧
      volume {y : PParabolic.Space n | PParabolic.spatialLength (x₀-y) < r} < ⊤ ∧
      volume {y : PParabolic.Space n | PParabolic.spatialLength (x₀-y) < r} =
        volume (PParabolic.euclideanBall (n := n) r) := by
    intro k x₀ r hr
    rcases PParabolic.FunctionSpaces.Internal.lipschitz_L2_anchor_bound (u k) L M r hr (hLip k) (hLp k) (hL2 k) x₀ with
      ⟨hpointwise,hpos,hfinite,htranslate,_⟩
    exact ⟨hpointwise,hpos,hfinite,htranslate⟩
  let C0 : ℝ := M / Real.sqrt (volume (PParabolic.euclideanBall (n := n) 1)).toReal + (L:ℝ)
  have hbase : ∃ C : ℝ, ∀ k, |u k 0| ≤ C := by
    refine ⟨C0,?_⟩
    intro k
    have h := hpoint k 0 1 zero_lt_one
    simpa only [C0, mul_one] using h
  obtain ⟨v,σ,hσ,hVlip,hVcont,huniform,_hclosedBound,_hclosedEqui,
      ⟨gStage,hstage,hstageAgree⟩⟩ :=
    Wiener.exists_equilipschitz_locally_uniform_subsequence u L hLip hbase
  have hballBound : ∀ x₀ : PParabolic.Space n, ∀ R : ℝ, 0 ≤ R →
      ∃ C : ℝ, ∀ k x, PParabolic.spatialLength (x₀-x) ≤ R → |u k x| ≤ C := by
    intro x₀ R _hR
    let C : ℝ := M / Real.sqrt (volume (PParabolic.euclideanBall (n := n) 1)).toReal +
      (L:ℝ) + (L:ℝ)*R
    refine ⟨C,?_⟩
    intro k x hx
    have hanchor : |u k x₀| ≤ M / Real.sqrt (volume (PParabolic.euclideanBall (n := n) 1)).toReal + (L:ℝ) := by
      have h := hpoint k x₀ 1 zero_lt_one
      simpa only [mul_one] using h
    have hsymm : PParabolic.spatialLength (x-x₀) = PParabolic.spatialLength (x₀-x) := by
      calc
        PParabolic.spatialLength (x-x₀) = PParabolic.spatialLength (-(x₀-x)) :=
          congrArg PParabolic.spatialLength (by abel)
        _ = PParabolic.spatialLength (x₀-x) := by
          simp only [PParabolic.spatialLength, Pi.neg_apply, neg_sq]
    have hdiff : |u k x-u k x₀| ≤ (L:ℝ)*R := by
      calc
        |u k x-u k x₀| ≤ (L:ℝ)*PParabolic.spatialLength (x-x₀) := hLip k x x₀
        _ ≤ (L:ℝ)*R := by rw [hsymm]; exact mul_le_mul_of_nonneg_left hx L.2
    have htri : |u k x| ≤ |u k x₀| + |u k x-u k x₀| := by
      have heq : u k x = u k x₀ + (u k x-u k x₀) := by ring
      calc
        |u k x| = |u k x₀ + (u k x-u k x₀)| := congrArg abs heq
        _ ≤ |u k x₀| + |u k x-u k x₀| := abs_add_le _ _
    calc
      |u k x| ≤ |u k x₀| + |u k x-u k x₀| := htri
      _ ≤ M / Real.sqrt (volume (PParabolic.euclideanBall (n := n) 1)).toReal +
          (L:ℝ) + (L:ℝ)*R := add_le_add hanchor hdiff
      _ = C := by
        change M / Real.sqrt (volume (PParabolic.euclideanBall (n := n) 1)).toReal +
          (L:ℝ) + (L:ℝ)*R = M / Real.sqrt (volume (PParabolic.euclideanBall (n := n) 1)).toReal +
            (L:ℝ) + (L:ℝ)*R
        rfl
  have hballEqui : ∀ x₀ : PParabolic.Space n, ∀ R : ℝ, 0 ≤ R → ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ ∀ k x y,
        PParabolic.spatialLength (x₀-x) ≤ R → PParabolic.spatialLength (x₀-y) ≤ R →
        PParabolic.spatialLength (x-y) < δ → |u k x-u k y| < ε := by
    intro x₀ R _hR ε hε
    let δ : ℝ := ε / ((L:ℝ)+1)
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hcost : (L:ℝ)*δ < ε := by
      dsimp [δ]
      rw [← mul_div_assoc]
      apply (div_lt_iff₀ (by positivity : 0 < (L:ℝ)+1)).2
      nlinarith [L.2]
    refine ⟨δ,hδ,?_⟩
    intro k x y _ _ hxy
    calc
      |u k x-u k y| ≤ (L:ℝ)*PParabolic.spatialLength (x-y) := hLip k x y
      _ ≤ (L:ℝ)*δ := mul_le_mul_of_nonneg_left hxy.le L.2
      _ < ε := hcost
  have hzeroFunction : ∀ g : PParabolic.Space n → ℝ, Continuous g → g =ᵐ[volume] 0 → ∀ x, g x = 0 := by
    intro g hg hae x
    let R : ℝ := PParabolic.spatialLength x + 1
    have hR : 0 < R := by
      dsimp [R]
      rw [PParabolic.Analysis.spatialLength_eq_norm]
      positivity
    have hx : x ∈ PParabolic.euclideanBall R := by
      change PParabolic.spatialLength x < R
      dsimp [R]
      exact lt_add_of_pos_right _ zero_lt_one
    have hlocal : g =ᵐ[volume.restrict (PParabolic.euclideanBall (n := n) R)] 0 := by
      apply (ae_restrict_iff' (PParabolic.Analysis.isOpen_euclideanBall R).measurableSet).mpr
      filter_upwards [hae] with y hy
      intro _
      exact hy
    exact Wiener.continuous_eq_of_ae_eq_on_open hg continuous_const
      (PParabolic.Analysis.isOpen_euclideanBall R) x hx hlocal
  refine ⟨hpoint,hdetail,hballBound,hballEqui,hzeroFunction,?_⟩
  intro f hf hconv
  have hRepOf (τ : ℕ → ℕ) (hτ : StrictMono τ) (w : PParabolic.Space n → ℝ)
      (hwLip : ∀ x y, |w x-w y| ≤ (L:ℝ)*PParabolic.spatialLength (x-y))
      (hwcont : Continuous w)
      (huniformτ : ∀ K : Set (PParabolic.Space n), IsCompact K →
        TendstoUniformlyOn (fun j => u (τ j)) w atTop K)
      (R : ℝ) (hR : 0 < R) :
      w =ᵐ[volume.restrict (PParabolic.euclideanBall (n := n) R)] f := by
    let B : Set (PParabolic.Space n) := PParabolic.euclideanBall R
    let μ : Measure (PParabolic.Space n) := volume.restrict B
    have hBtop : volume B < ⊤ := by
      have hBcompact : IsCompact (closure B) :=
        (PParabolic.Analysis.isBounded_euclideanBall (n := n) R).isCompact_closure
      exact lt_of_le_of_lt (measure_mono subset_closure) hBcompact.measure_lt_top
    have hfinite : IsFiniteMeasure μ := ⟨by
      dsimp [μ]
      rw [Measure.restrict_apply_univ]
      exact hBtop⟩
    have hclose : IsCompact (closure B) :=
      (PParabolic.Analysis.isBounded_euclideanBall (n := n) R).isCompact_closure
    have huni := huniformτ (closure B) hclose
    have hseqPoint (x : PParabolic.Space n) (hx : x ∈ closure B) :
        Tendsto (fun j => u (τ j) x) atTop (𝓝 (w x)) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      filter_upwards [(Metric.tendstoUniformlyOn_iff.mp huni) ε hε] with j hj
      simpa [dist_comm] using hj x hx
    have hbase0 (j : ℕ) : |u (τ j) 0| ≤ C0 := by
      have h := hpoint (τ j) 0 1 zero_lt_one
      simpa only [C0, mul_one] using h
    have hv0 : |w 0| ≤ C0 := by
      have hlim : Tendsto (fun j => |u (τ j) 0|) atTop (𝓝 |w 0|) :=
        (continuous_abs.continuousAt).tendsto.comp
          (hseqPoint 0 (subset_closure (by
            change PParabolic.spatialLength (0 : PParabolic.Space n) < R
            simpa [PParabolic.spatialLength] using hR)))
      exact isClosed_Iic.mem_of_tendsto hlim (Filter.Eventually.of_forall hbase0)
    have hboundU (j : ℕ) (x : PParabolic.Space n) (hx : x ∈ B) :
        |u (τ j) x| ≤ C0 + (L:ℝ)*R := by
      have hxR : PParabolic.spatialLength (x-0) < R := by simpa [B, PParabolic.euclideanBall, sub_zero] using hx
      have hdiff : |u (τ j) x-u (τ j) 0| ≤ (L:ℝ)*R := by
        exact (hLip (τ j) x 0).trans
          (mul_le_mul_of_nonneg_left hxR.le L.2)
      have htri : |u (τ j) x| ≤ |u (τ j) 0| + |u (τ j) x-u (τ j) 0| := by
        have heq : u (τ j) x = u (τ j) 0 + (u (τ j) x-u (τ j) 0) := by ring
        calc
          |u (τ j) x| = |u (τ j) 0 + (u (τ j) x-u (τ j) 0)| := congrArg abs heq
          _ ≤ |u (τ j) 0| + |u (τ j) x-u (τ j) 0| := abs_add_le _ _
      calc
        |u (τ j) x| ≤ |u (τ j) 0| + |u (τ j) x-u (τ j) 0| := htri
        _ ≤ C0 + (L:ℝ)*R := by
          apply add_le_add (hbase0 j)
          exact hdiff
    have hboundV (x : PParabolic.Space n) (hx : x ∈ B) : |w x| ≤ C0 + (L:ℝ)*R := by
      have hxR : PParabolic.spatialLength (x-0) < R := by simpa [B, PParabolic.euclideanBall, sub_zero] using hx
      have hdiff : |w x-w 0| ≤ (L:ℝ)*R := by
        exact (hwLip x 0).trans
          (mul_le_mul_of_nonneg_left hxR.le L.2)
      have htri : |w x| ≤ |w 0| + |w x-w 0| := by
        have heq : w x = w 0 + (w x-w 0) := by ring
        calc
          |w x| = |w 0 + (w x-w 0)| := congrArg abs heq
          _ ≤ |w 0| + |w x-w 0| := abs_add_le _ _
      calc
        |w x| ≤ |w 0| + |w x-w 0| := htri
        _ ≤ C0 + (L:ℝ)*R := by
          apply add_le_add hv0
          exact hdiff
    have hC0 : 0 ≤ C0 := by
      have := hbase0 0
      exact le_trans (abs_nonneg _) this
    have hRnonneg : 0 ≤ R := hR.le
    let H : ℝ := 2*(|C0|+(L:ℝ)*R)
    have hHnonneg : 0 ≤ H := by dsimp [H]; positivity
    have hHbound (j : ℕ) (x : PParabolic.Space n) (hx : x ∈ B) :
        ‖u (τ j) x-w x‖ ≤ ‖H‖ := by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hHnonneg]
      calc
        |u (τ j) x-w x| ≤ |u (τ j) x|+|w x| := abs_sub _ _
        _ ≤ 2*(C0+(L:ℝ)*R) := by linarith [hboundU j x hx, hboundV x hx]
        _ ≤ H := by
          dsimp [H]
          rw [abs_of_nonneg hC0]
    have hHlarge : C0+(L:ℝ)*R ≤ H := by
      dsimp [H]
      rw [abs_of_nonneg hC0]
      have hLR : 0 ≤ (L:ℝ)*R := mul_nonneg L.2 hRnonneg
      linarith
    have hHboundU (j : ℕ) (x : PParabolic.Space n) (hx : x ∈ B) :
        ‖u (τ j) x‖ ≤ ‖H‖ := by
      change |u (τ j) x| ≤ |H|
      rw [abs_of_nonneg hHnonneg]
      exact (hboundU j x hx).trans hHlarge
    have hconstant : MemLp (fun _ : PParabolic.Space n => H) (ENNReal.ofReal 2) μ :=
      @memLp_const (PParabolic.Space n) ℝ _ (ENNReal.ofReal 2) μ inferInstance H hfinite
    have hvMem : MemLp w (ENNReal.ofReal 2) μ := by
      apply hconstant.mono' hwcont.aestronglyMeasurable
      filter_upwards [ae_restrict_mem (PParabolic.Analysis.isOpen_euclideanBall R).measurableSet] with x hx
      rw [Real.norm_eq_abs]
      exact (hboundV x (by simpa [B] using hx)).trans hHlarge
    have hpointwise : ∀ᵐ x ∂μ,
        Tendsto (fun j => u (τ j) x-w x) atTop (𝓝 0) := by
      filter_upwards [ae_restrict_mem (PParabolic.Analysis.isOpen_euclideanBall R).measurableSet] with x hx
      have hxB : x ∈ B := by simpa [B] using hx
      have hlim := hseqPoint x (subset_closure hxB)
      simpa using hlim.sub (tendsto_const_nhds (x := w x))
    have hUniformLp : Tendsto (fun j => eLpNorm (fun x => u (τ j) x-w x)
        (ENNReal.ofReal 2) μ) atTop (𝓝 0) :=
      PParabolic.FunctionSpaces.Internal.SobolevTruncation.tendsto_eLpNorm_sub_zero_of_tendsto_ae_of_dominated
        (by norm_num) ENNReal.ofReal_ne_top (fun j => ((hLp (τ j)).restrict B).1)
        hvMem hconstant (fun j => by
          filter_upwards [ae_restrict_mem (PParabolic.Analysis.isOpen_euclideanBall R).measurableSet] with x hx
          exact hHboundU j x (by simpa [B] using hx)) (by
          filter_upwards [ae_restrict_mem (PParabolic.Analysis.isOpen_euclideanBall R).measurableSet] with x hx
          have hxB : x ∈ B := by simpa [B] using hx
          exact hseqPoint x (subset_closure hxB))
    have hconvSub : Tendsto (fun j => eLpNorm (fun x => u (τ j) x-f x)
        (ENNReal.ofReal 2) μ) atTop (𝓝 0) := by
      simpa [μ,B,Function.comp_def] using (hconv R hR).comp hτ.tendsto_atTop
    have htri (j : ℕ) : eLpNorm (fun x => w x-f x) (ENNReal.ofReal 2) μ ≤
        eLpNorm (fun x => w x-u (τ j) x) (ENNReal.ofReal 2) μ +
          eLpNorm (fun x => u (τ j) x-f x) (ENNReal.ofReal 2) μ := by
      calc
        eLpNorm (fun x => w x-f x) (ENNReal.ofReal 2) μ =
            eLpNorm (fun x => (w x-u (τ j) x)+(u (τ j) x-f x))
              (ENNReal.ofReal 2) μ := by congr 1; funext x; ring
        _ ≤ _ := eLpNorm_add_le (hvMem.sub ((hLp (τ j)).restrict B)).1
          (((hLp (τ j)).restrict B).sub (hf R hR)).1 (by norm_num)
    have hconvVU : Tendsto (fun j => eLpNorm (fun x => w x-u (τ j) x)
        (ENNReal.ofReal 2) μ) atTop (𝓝 0) := by
      have hneg : ∀ j, eLpNorm (fun x => w x-u (τ j) x) (ENNReal.ofReal 2) μ =
          eLpNorm (fun x => u (τ j) x-w x) (ENNReal.ofReal 2) μ := by
        intro j
        rw [show (fun x => w x-u (τ j) x) = -(fun x => u (τ j) x-w x) by
          funext x; simp only [Pi.neg_apply]; ring, eLpNorm_neg]
      exact hUniformLp.congr (fun j => (hneg j).symm)
    have hsum : Tendsto (fun j =>
        eLpNorm (fun x => w x-u (τ j) x) (ENNReal.ofReal 2) μ +
        eLpNorm (fun x => u (τ j) x-f x) (ENNReal.ofReal 2) μ)
        atTop (𝓝 0) := by
      simpa using hconvVU.add hconvSub
    have hleft : Tendsto (fun _ : ℕ => eLpNorm (fun x => w x-f x)
        (ENNReal.ofReal 2) μ) atTop (𝓝 0) := by
      apply ENNReal.tendsto_nhds_zero.mpr
      intro ε hε
      filter_upwards [(ENNReal.tendsto_nhds_zero.mp hsum ε hε)] with j hj
      exact (htri j).trans hj
    have hzero : eLpNorm (fun x => w x-f x) (ENNReal.ofReal 2) μ = 0 := by
      exact tendsto_nhds_unique tendsto_const_nhds hleft
    have hzeroAE : (fun x => w x-f x) =ᵐ[μ] 0 :=
      (eLpNorm_eq_zero_iff (hvMem.sub (hf R hR)).1 (by norm_num)).mp hzero
    filter_upwards [hzeroAE] with x hx
    exact sub_eq_zero.mp hx
  have hRep (R : ℝ) (hR : 0 < R) :
      v =ᵐ[volume.restrict (PParabolic.euclideanBall (n := n) R)] f :=
    hRepOf σ hσ v hVlip hVcont huniform R hR
  have hRepGlobal : v =ᵐ[volume] f := by
    have hballs : ∀ᵐ x ∂volume, ∀ m : ℕ,
        x ∈ PParabolic.euclideanBall (n := n) ((m:ℝ)+2) → v x = f x := by
      apply ae_all_iff.mpr
      intro m
      have hR : 0 < (m:ℝ)+2 := by positivity
      exact (ae_restrict_iff' (PParabolic.Analysis.isOpen_euclideanBall ((m:ℝ)+2)).measurableSet).mp
        (hRep ((m:ℝ)+2) hR)
    filter_upwards [hballs] with x hx
    obtain ⟨m,hm⟩ := exists_nat_gt (PParabolic.spatialLength x)
    have hxball : x ∈ PParabolic.euclideanBall (n := n) ((m:ℝ)+2) := by
      change PParabolic.spatialLength x < (m:ℝ)+2
      linarith
    exact hx m hxball
  have hunique : ∀ w : PParabolic.Space n → ℝ,
      (∀ x y, |w x-w y| ≤ (L:ℝ)*PParabolic.spatialLength (x-y)) → Continuous w →
      (∀ R : ℝ, 0 < R → w =ᵐ[volume.restrict (PParabolic.euclideanBall (n := n) R)] f) → w = v := by
    intro w hwLip hwcont hwr
    funext x
    let R : ℝ := PParabolic.spatialLength x+1
    have hR : 0 < R := by
      dsimp [R]
      rw [PParabolic.Analysis.spatialLength_eq_norm]
      positivity
    have hx : x ∈ PParabolic.euclideanBall R := by
      change PParabolic.spatialLength x < R
      dsimp [R]
      exact lt_add_of_pos_right _ zero_lt_one
    have hlocal : w =ᵐ[volume.restrict (PParabolic.euclideanBall (n := n) R)] v := by
      exact (hwr R hR).trans (hRep R hR).symm
    exact Wiener.continuous_eq_of_ae_eq_on_open hwcont hVcont
      (PParabolic.Analysis.isOpen_euclideanBall R) x hx hlocal
  have hOtherDiagonal : ∀ (τ : ℕ → ℕ) (w : PParabolic.Space n → ℝ), StrictMono τ →
      (∀ K : Set (PParabolic.Space n), IsCompact K →
        TendstoUniformlyOn (fun j => u (τ j)) w atTop K) →
      (∀ x y, |w x-w y| ≤ (L:ℝ)*PParabolic.spatialLength (x-y)) → Continuous w →
      (∀ R : ℝ, 0 < R → w =ᵐ[volume.restrict (PParabolic.euclideanBall (n := n) R)] f) ∧ w = v := by
    intro τ w hτ huniformτ hwLip hwcont
    have hRepOther (R : ℝ) (hR : 0 < R) :=
      hRepOf τ hτ w hwLip hwcont huniformτ R hR
    exact ⟨hRepOther, hunique w hwLip hwcont hRepOther⟩
  exact ⟨v,σ,hσ,hVlip,hVcont,huniform,hRep,hRepGlobal,
    ⟨gStage,hstage,hstageAgree⟩,hunique,hOtherDiagonal⟩

end Wiener
