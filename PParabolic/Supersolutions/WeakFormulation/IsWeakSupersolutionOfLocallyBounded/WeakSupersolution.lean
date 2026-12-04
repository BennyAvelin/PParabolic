/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Supersolutions.WeakFormulation.IsWeakSupersolutionOfLocallyBounded.BoxFrame
public import PParabolic.Supersolutions.WeakFormulation.IsWeakSupersolutionOfLocallyBounded.RecurrentBoxes
public import PParabolic.Supersolutions.WeakFormulation.IsWeakSupersolutionOfLocallyBounded.ReplacementIteration
public import PParabolic.Supersolutions.WeakFormulation.IsWeakSupersolutionOfLocallyBounded.MinorantAndCollar
public import PParabolic.Equation.Weak.RawOpen
public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.Supersolutions.Classes
import PParabolic.Supersolutions.WeakFormulation.IsWeakSupersolutionOfLocallyBounded.ComparisonLimit
import PParabolic.Supersolutions.WeakFormulation.IsWeakSupersolutionOfLocallyBounded.DyadicLimit
import PParabolic.Equation.Weak.CarrierAdapters
import PParabolic.Equation.Weak.Locality.OpenCover
import PParabolic.Regularity.WeakConvergence.BoundedSupersolutionLimit
import PParabolic.Capacity.Variational.OuterEnergyApproximation
import Mathlib.Tactic.Linarith

/-! Assembly of weak supersolutions from bounded local limits.-/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded

private def squeezedReframe {n : ℕ} {U : Set (PParabolic.Space n × ℝ)}
    {u v : PParabolic.Space n × ℝ → ℝ} {z : PParabolic.Space n × ℝ}
    (C : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U u z)
    (hU : IsOpen U) (hz : z ∈ U) (H : ℝ) (hH : 0 ≤ H)
    (hlocal : ∀ y ∈ U, 0 ≤ v y ∧ v y ≤ H)
    (hclosed : ∀ y ∈ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed C,
      0 ≤ v y ∧ v y ≤ H) :
    PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U v z := {
  innerLo := C.innerLo
  innerHi := C.innerHi
  outerLo := C.outerLo
  outerHi := C.outerHi
  innerBottomTime := C.innerBottomTime
  innerTopTime := C.innerTopTime
  bottomTime := C.bottomTime
  topTime := C.topTime
  boundNeighborhood := U
  lowerBound := 0
  upperBound := H
  innerPositiveWidth := C.innerPositiveWidth
  outerPositiveWidth := C.outerPositiveWidth
  innerTimePositive := C.innerTimePositive
  timePositive := C.timePositive
  inner_isCube := C.inner_isCube
  outer_isCube := C.outer_isCube
  point_mem_inner := C.point_mem_inner
  innerClosure_subset_outer := C.innerClosure_subset_outer
  innerClosed_subset_outerOpen := C.innerClosed_subset_outerOpen
  boundNeighborhood_mem := hU.mem_nhds hz
  outerClosed_subset_neighborhood := C.outerClosed_subset_U
  outerClosed_subset_U := C.outerClosed_subset_U
  bounds_on_neighborhood := by
    intro y hy
    exact hlocal y hy.2
  bounds_on_outerClosed := hclosed
  lower_le_upper := hH
}


/-- On one selected outer
frame, use its fixed shift, minorants, and recurrent rational boxes to obtain
their exact obstacle-iteration limits. On the common inner box these limits are
weak supersolutions, lie between the minorants and the shifted input with one
height bound, and converge pointwise to that input.-/
theorem isWeakSupersolution_on_inner_box_of_squeezed_family {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsSuperparabolic p U (fun y => (u y : EReal)))
    (hloc : ∀ y ∈ U, ∃ V : Set (PParabolic.Space n × ℝ), V ∈ 𝓝 y ∧
      ∃ K : ℝ, ∀ x ∈ V ∩ U, |u x| ≤ K)
    (z : PParabolic.Space n × ℝ) (hz : z ∈ U) :
    let B := PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.localBoxFrame hn U hU u hloc z hz
    let m := B.lowerBound
    let M := B.upperBound
    let w : PParabolic.Space n × ℝ → ℝ := fun y => u y + (-m)
    let minorantResult := PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.exists_continuous_minorants_on_outer_box
      hn p U hU u hu hloc z hz
    let ψ : ℕ → PParabolic.Space n × ℝ → ℝ := Classical.choose minorantResult.2
    let hψ := (Classical.choose_spec minorantResult.2).1
    let S := PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.recurrentRationalBoxes B
    let W := PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.innerOpen B
    let ψMap : ℕ → ContinuousMap
      (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B) ℝ := fun j =>
        ⟨fun y => ψ j y.1, (hψ j).1.comp continuous_subtype_val⟩
    let I : ∀ j : ℕ,
      PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.ObstacleReplacementIteration hn p B S
        (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerExtension B (ψMap j))
        (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.continuous_outerExtension
          B (ψMap j)) := fun j =>
        PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.obstacleReplacementIteration hn p B S
          (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerExtension B (ψMap j))
          (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.continuous_outerExtension
            B (ψMap j))
    let V : ℕ → PParabolic.Space n × ℝ → ℝ := fun j => (I j).limit
    (∀ j, Continuous (ψ j) ∧
      ∀ y ∈ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B,
        0 ≤ ψ j y ∧ ψ j y ≤ w y ∧ w y ≤ M - m) ∧
      (∀ y ∈ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B,
        Monotone (fun j => ψ j y) ∧ Tendsto (fun j => ψ j y) atTop (𝓝 (w y))) ∧
      (∀ j x, ψ j x = sInf (Set.range fun y :
        PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B =>
          w y.1 + (j : ℝ) * dist x y.1)) ∧
      IsOpen W ∧ z ∈ W ∧ W ⊆ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerOpen B ∧
      (∀ j, PParabolic.IsWeakSupersolution p W (V j)) ∧
      (∀ j y, y ∈ W → ψ j y ≤ V j y ∧ V j y ≤ w y ∧
        0 ≤ V j y ∧ V j y ≤ M - m) ∧
      (∀ y, y ∈ W → Tendsto (fun j => V j y) atTop (𝓝 (w y))) := by
  classical
  dsimp only
  let B := PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.localBoxFrame hn U hU u hloc z hz
  let m := B.lowerBound
  let M := B.upperBound
  let w : PParabolic.Space n × ℝ → ℝ := fun y => u y + (-m)
  let minorantResult := PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.exists_continuous_minorants_on_outer_box
    hn p U hU u hu hloc z hz
  let ψ : ℕ → PParabolic.Space n × ℝ → ℝ := Classical.choose minorantResult.2
  let hψ := (Classical.choose_spec minorantResult.2).1
  let hψlim := (Classical.choose_spec minorantResult.2).2.1
  let S := PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.recurrentRationalBoxes B
  let W := PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.innerOpen B
  let ψMap : ℕ → ContinuousMap
      (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B) ℝ := fun j =>
        ⟨fun y => ψ j y.1, (hψ j).1.comp continuous_subtype_val⟩
  let I : ∀ j : ℕ,
      PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.ObstacleReplacementIteration hn p B S
        (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerExtension B (ψMap j))
        (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.continuous_outerExtension
          B (ψMap j)) := fun j =>
        PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.obstacleReplacementIteration hn p B S
          (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerExtension B (ψMap j))
          (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.continuous_outerExtension
            B (ψMap j))
  let V : ℕ → PParabolic.Space n × ℝ → ℝ := fun j => (I j).limit
  have hminorant := Classical.choose_spec minorantResult.2
  have hBbounds : ∀ y ∈ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B,
      0 ≤ w y ∧ w y ≤ M - m := by
    intro y hy
    have h := B.bounds_on_outerClosed y hy
    dsimp [w, M, m]
    constructor <;> linarith
  have hOuterOpen : IsOpen (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerOpen B) :=
    PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerOpen_isOpen B
  have hOuterSubsetU : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerOpen B ⊆ U := by
    intro y hy
    exact B.outerClosed_subset_U (subset_closure hy)
  have hwOuter : PParabolic.IsSuperparabolic p
      (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerOpen B)
      (fun y => (w y : EReal)) :=
    PParabolic.GeneralReference.superparabolic_real_restrict hOuterSubsetU minorantResult.1
  have hzOuter : z ∈ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerOpen B := by
    exact PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.innerClosed_subset_outerOpen B
      (subset_closure B.point_mem_inner)
  have hWopen : IsOpen W :=
    PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.innerOpen_isOpen B
  have hzW : z ∈ W := B.point_mem_inner
  have hWouter : W ⊆ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerOpen B := by
    intro y hy
    exact PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.innerClosed_subset_outerOpen B
      (subset_closure hy)
  have hψext (j : ℕ) : ContinuousOn
      (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerExtension B (ψMap j))
      (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B) :=
    PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.continuous_outerExtension B (ψMap j)
  have hcontinuity (j : ℕ) : ContinuousOn (V j)
      (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerOpen B) := by
    have h := PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.continuousOn_iterate_limit_and_isWeakSolution_locally_off_obstacle hn p B S (ψMap j)
    simpa [I, V, ψMap] using h.1
  have hsuper (j : ℕ) : PParabolic.IsSuperparabolic p
      (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerOpen B)
      (fun y => (V j y : EReal)) := by
    exact PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.isSuperparabolic_of_iterate_limit hn p B S
      (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerExtension B (ψMap j))
      (hψext j) (I j)
  have hbelow (j : ℕ) (y : PParabolic.Space n × ℝ)
      (hy : y ∈ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerOpen B) :
      ψ j y ≤ V j y ∧ V j y ≤ w y := by
    have hψw : ∀ x ∈ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B,
        PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerExtension B (ψMap j) x ≤ w x := by
      intro x hx
      have hext : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerExtension B
          (ψMap j) x = ψ j x := by
        simp [PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerExtension, ψMap, hx]
      rw [hext]
      exact ((hψ j).2 x hx).2.1
    have hbt := PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.iterate_limit_bounds_below_top hn p B S
      (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerExtension B (ψMap j))
      (hψext j) (I j) w hwOuter hψw
    have hvals := hbt.2 y hy
    have hyclosed : y ∈ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B :=
      subset_closure hy
    have hext : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerExtension B
        (ψMap j) y = ψ j y := by
      simp [PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerExtension, ψMap, hyclosed]
    exact ⟨hext ▸ hvals.1, hvals.2⟩
  have hVboundsOnW (j : ℕ) : ∀ y ∈ W, 0 ≤ V j y ∧ V j y ≤ M - m := by
    intro y hy
    have h := hbelow j y (hWouter hy)
    have hyclosed := subset_closure (hWouter hy)
    have hψj := (hψ j).2 y hyclosed
    exact ⟨by linarith [hψj.1, h.1], by linarith [h.2, hψj.2.2]⟩
  have hsuperW (j : ℕ) : PParabolic.IsSuperparabolic p W
      (fun y => (V j y : EReal)) :=
    PParabolic.GeneralReference.superparabolic_real_restrict hWouter (hsuper j)
  have hlocW : ∀ y ∈ W, ∃ V₀ : Set (PParabolic.Space n × ℝ), V₀ ∈ 𝓝 y ∧
      ∃ K : ℝ, ∀ x ∈ V₀ ∩ W, |w x| ≤ K := by
    intro y hy
    refine ⟨univ, Filter.univ_mem, M - m, ?_⟩
    intro x hx
    have hxclosed : x ∈ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B :=
      subset_closure (hWouter hx.2)
    have hb := hBbounds x hxclosed
    rw [abs_le]
    constructor <;> linarith
  let Frame (y : PParabolic.Space n × ℝ) (hy : y ∈ W) :=
    PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.localBoxFrame hn W hWopen w hlocW y hy
  let C : {y : PParabolic.Space n × ℝ // y ∈ W} → Set (PParabolic.Space n × ℝ) :=
    fun y => PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.innerOpen (Frame y.1 y.2)
  have hCopen (y : {y : PParabolic.Space n × ℝ // y ∈ W}) : IsOpen (C y) :=
    PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.innerOpen_isOpen (Frame y.1 y.2)
  have hCW (y : {y : PParabolic.Space n × ℝ // y ∈ W}) : C y ⊆ W := by
    intro x hx
    have hxouter := PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.innerClosed_subset_outerOpen
      (Frame y.1 y.2) (subset_closure hx)
    exact (Frame y.1 y.2).outerClosed_subset_U (subset_closure hxouter)
  have hcover : W ⊆ ⋃ y, C y := by
    intro y hy
    refine Set.mem_iUnion.mpr ?_
    exact ⟨⟨y, hy⟩, (Frame y hy).point_mem_inner⟩
  have hlocLimit (j : ℕ) : ∀ y ∈ W, ∃ V₀ : Set (PParabolic.Space n × ℝ),
      V₀ ∈ 𝓝 y ∧ ∃ K : ℝ, ∀ x ∈ V₀ ∩ W, |V j x| ≤ K := by
    intro y hy
    refine ⟨univ, Filter.univ_mem, M - m, ?_⟩
    intro x hx
    have h := hVboundsOnW j x hx.2
    rw [abs_le]
    constructor <;> linarith
  have hraw (j : ℕ) (y : {y : PParabolic.Space n × ℝ // y ∈ W}) :
      ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.IsWeakSupersolutionWith p (C y) (V j) G := by
    let Cj := PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.squeezedReframe (Frame y.1 y.2) hWopen y.2 (M - m)
      (sub_nonneg.mpr B.lower_le_upper) (hVboundsOnW j)
      (fun x hx => hVboundsOnW j x
        ((Frame y.1 y.2).outerClosed_subset_U hx))
    have hCeq : C y =
        PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.innerOpen Cj := by
      rfl
    have hcontW : ContinuousOn (V j) W := (hcontinuity j).mono hWouter
    obtain ⟨G, hG, _hfill⟩ := PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.isWeakSupersolutionWith_of_dyadic_fill_limit
      hn p hWopen hcontW (hsuperW j) Cj
    have hG' : PParabolic.IsWeakSupersolutionWith p
        (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.innerOpen Cj) (V j) G := by
      simpa [PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.innerOpen,
        PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.innerOpen] using hG
    exact ⟨G, by simpa only [hCeq] using hG'⟩
  have hweak (j : ℕ) : PParabolic.IsWeakSupersolution p W (V j) := by
    let G : {y : PParabolic.Space n × ℝ // y ∈ W} →
        PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y =>
      Classical.choose (hraw j y)
    have hG (y : {y : PParabolic.Space n × ℝ // y ∈ W}) :
        PParabolic.IsWeakSupersolutionWith p (C y) (V j) (G y) :=
      Classical.choose_spec (hraw j y)
    rcases PParabolic.Equation.weak_equation_locality.{0, 0, 0} with
      ⟨_, _, _, _, _, _, _, _, _, hcoverSup, _, _⟩
    exact hcoverSup p (V j) hWopen (hlocLimit j) C hCopen hCW hcover G hG
  have hbounds (j : ℕ) (y : PParabolic.Space n × ℝ)
      (hy : y ∈ W) : ψ j y ≤ V j y ∧ V j y ≤ w y ∧
      0 ≤ V j y ∧ V j y ≤ M - m := by
    have h := hbelow j y (hWouter hy)
    have hyclosed := subset_closure (hWouter hy)
    have hψj := (hψ j).2 y hyclosed
    have hwj := hBbounds y hyclosed
    exact ⟨h.1, h.2, by linarith [hψj.1, h.1], h.2.trans hwj.2⟩
  have htendsto (y : PParabolic.Space n × ℝ) (hy : y ∈ W) :
      Tendsto (fun j => V j y) atTop (𝓝 (w y)) := by
    have hyclosed := subset_closure (hWouter hy)
    have hlow := (hψlim y hyclosed).2
    refine tendsto_order.2 ⟨?_, ?_⟩
    · intro a ha
      filter_upwards [(tendsto_order.1 hlow).1 a ha] with j hj
      exact lt_of_lt_of_le hj (hbounds j y hy).1
    · intro b hb
      filter_upwards [Filter.Eventually.of_forall (fun j => (hbounds j y hy).2.1)]
        with j hj
      exact lt_of_le_of_lt hj hb
  exact ⟨hminorant.1, hminorant.2.1, hminorant.2.2, hWopen, hzW, hWouter,
    hweak, hbounds, htendsto⟩


private theorem assembly_local {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsSuperparabolic p U (fun y => (u y : EReal)))
    (hloc : ∀ y ∈ U, ∃ V : Set (PParabolic.Space n × ℝ), V ∈ 𝓝 y ∧
      ∃ K : ℝ, ∀ x ∈ V ∩ U, |u x| ≤ K)
    (z : PParabolic.Space n × ℝ) (hz : z ∈ U) :
    ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.IsWeakSupersolutionWith p
        (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.innerOpen
          (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.localBoxFrame hn U hU u hloc z hz)) u G := by
  let B := PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.localBoxFrame hn U hU u hloc z hz
  let m := B.lowerBound
  let M := B.upperBound
  let w : PParabolic.Space n × ℝ → ℝ := fun y => u y + (-m)
  let minorantResult := PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.exists_continuous_minorants_on_outer_box
    hn p U hU u hu hloc z hz
  let ψ : ℕ → PParabolic.Space n × ℝ → ℝ := Classical.choose minorantResult.2
  let hψ := (Classical.choose_spec minorantResult.2).1
  let S := PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.recurrentRationalBoxes B
  let W := PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.innerOpen B
  let ψMap : ℕ → ContinuousMap
      (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B) ℝ := fun j =>
        ⟨fun y => ψ j y.1, (hψ j).1.comp continuous_subtype_val⟩
  let I : ∀ j : ℕ,
      PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.ObstacleReplacementIteration hn p B S
        (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerExtension B (ψMap j))
        (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.continuous_outerExtension
          B (ψMap j)) := fun j =>
        PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.obstacleReplacementIteration hn p B S
          (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerExtension B (ψMap j))
          (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.continuous_outerExtension
            B (ψMap j))
  let V : ℕ → PParabolic.Space n × ℝ → ℝ := fun j => (I j).limit
  have hsqueezed := PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.isWeakSupersolution_on_inner_box_of_squeezed_family
    hn p U hU u hu hloc z hz
  rcases hsqueezed with
    ⟨_, _, _, hWopen, _hzW, _hWouter, hweak, hbounds, htendsto⟩
  let G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun j =>
    Classical.choose
      ((PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw
        p W hWopen (V j)).mp (hweak j))
  have hG (j : ℕ) : PParabolic.IsWeakSupersolutionWith p W (V j) (G j) :=
    Classical.choose_spec
      ((PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw
        p W hWopen (V j)).mp (hweak j))
  have hboundsAE : ∀ j, ∀ᵐ y ∂volume.restrict W, 0 ≤ V j y ∧ V j y ≤ M - m := by
    intro j
    apply (ae_restrict_iff' hWopen.measurableSet).2
    filter_upwards with y hy
    exact ⟨(hbounds j y hy).2.2.1, (hbounds j y hy).2.2.2⟩
  have htendstoAE : ∀ᵐ y ∂volume.restrict W,
      Tendsto (fun j => V j y) atTop (𝓝 (w y)) := by
    apply (ae_restrict_iff' hWopen.measurableSet).2
    filter_upwards with y hy
    exact htendsto y hy
  obtain ⟨H, hH, _⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.bounded_supersolution_limit_source_general
      hn p W hWopen (M - m) V G w hG hboundsAE htendstoAE
  rcases PParabolic.Equation.weak_equation_locality.{0, 0, 0} with
    ⟨_, _, _, _, _, _, hAdd, _, _, _, _, _⟩
  let D := PParabolic.Analysis.Comparison.spatialBox B.innerLo B.innerHi
  have hWcyl : W = PParabolic.spaceTimeCylinder D B.innerBottomTime B.innerTopTime := by
    ext y
    rfl
  have hshift : PParabolic.IsWeakSupersolutionWith p
      (PParabolic.spaceTimeCylinder D B.innerBottomTime B.innerTopTime)
      (fun y => w y + m) H := by
    have hHcyl : PParabolic.IsWeakSupersolutionWith p
        (PParabolic.spaceTimeCylinder D B.innerBottomTime B.innerTopTime) w H := by
      rw [← hWcyl]
      exact hH
    exact hAdd m hHcyl
  have hlocal : PParabolic.IsWeakSupersolutionWith p W u H := by
    rw [hWcyl]
    simpa [w, add_assoc] using hshift
  exact ⟨H, by simpa [W] using hlocal⟩


/-- Assemble the bounded
weak limits of the squeezed local families, remove each frame's fixed shift,
and use open-cover locality to obtain one coherent weak supersolution on the
source open set.-/
theorem isWeakSupersolution_of_locally_bounded {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsSuperparabolic p U (fun y => (u y : EReal)))
    (hloc : ∀ z ∈ U, ∃ V : Set (PParabolic.Space n × ℝ), V ∈ 𝓝 z ∧
      ∃ M : ℝ, ∀ y ∈ V ∩ U, |u y| ≤ M) :
    PParabolic.IsWeakSupersolution p U u := by
  classical
  let ι := {z : PParabolic.Space n × ℝ // z ∈ U}
  let C : ι → Set (PParabolic.Space n × ℝ) := fun z =>
    PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.innerOpen
      (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.localBoxFrame hn U hU u hloc z.1 z.2)
  have hCopen (i : ι) : IsOpen (C i) :=
    PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.innerOpen_isOpen
      (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.localBoxFrame hn U hU u hloc i.1 i.2)
  have hCU (i : ι) : C i ⊆ U := by
    intro y hy
    have hinner :=
      (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.localBoxFrame hn U hU u hloc i.1 i.2).innerClosed_subset_outerOpen
        (subset_closure hy)
    exact (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.localBoxFrame hn U hU u hloc i.1 i.2).outerClosed_subset_U
      (subset_closure hinner)
  have hcover : U ⊆ ⋃ i, C i := by
    intro y hy
    exact mem_iUnion.mpr ⟨⟨y, hy⟩,
      (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.localBoxFrame hn U hU u hloc y hy).point_mem_inner⟩
  have hlocal (i : ι) : ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.IsWeakSupersolutionWith p (C i) u G :=
    PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.assembly_local hn p U hU u hu hloc i.1 i.2
  let G : ι → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun i =>
    Classical.choose (hlocal i)
  have hG (i : ι) : PParabolic.IsWeakSupersolutionWith p (C i) u (G i) :=
    Classical.choose_spec (hlocal i)
  rcases PParabolic.Equation.weak_equation_locality.{0, 0, 0} with
    ⟨_, _, _, _, _, _, _, _, _, hcoverWeak, _, _⟩
  exact hcoverWeak p u hU hloc C hCopen hCU hcover G hG


end PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded
