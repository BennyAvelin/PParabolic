/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE
Authors: Benny Avelin
-/

module

public import PParabolic.Boundary.Necessity.UpperMainRestoreCores
public import PParabolic.Boundary.Reception.CapacitaryReception
import PParabolic.Wiener.Reception.ExistsReceptionSaturationFiniteCumulative.Frame

/-! A fixed reception frame shared by both arguments. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open PParabolic

namespace PParabolic.Internal.TierC

/-- Package the old 
numerical and reception data together with the canonical producer identities
needed by the singular and waiting branches. -/
structure C79SelectedFrame {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) where
  /-- The single selected scale. -/
  L : ℝ
  /-- The single selected threshold. -/
  Cstar : ℝ
  /-- The selected lower reception constant. -/
  c₀ : ℝ
  /-- The selected reception exponent. -/
  η : ℝ
  /-- The scale exceeds four. -/
  hL : 4 < L
  /-- The threshold is positive. -/
  hCstar : 0 < Cstar
  /-- The lower reception constant is positive. -/
  hc₀ : 0 < c₀
  /-- The lower reception constant is at most one. -/
  hc₀le : c₀ ≤ 1
  /-- The reception exponent is positive. -/
  hη : 0 < η
  /-- The reception exponent is less than one quarter. -/
  hη4 : η < 1 / 4
  /-- The scale is eight in the singular range. -/
  hLsing : p.val < 2 → L = 8
  /-- The selected tuple satisfies reception. -/
  reception : CapacitaryReception hn p hp L Cstar c₀ η hL
  /-- In the waiting range the scale is
 exactly the scale selected by the staged waiting producer. -/
  waitingMatch : ∀ hp₂ : 2 < p.val,
    let p' : {p : Exponent // 2 < p.val} := ⟨p, hp₂⟩
    let hW := Boundary.Necessity.remainder_waiting_to_staged_statement hn p'
    L = Boundary.Necessity.upperMainGrowthScale hn p' hW ∧
      Cstar = Boundary.Necessity.upperMainGrowthThreshold hn p' hW
  /-- In the singular range all four
 frame coordinates are the projections of the same reception choice. -/
  singularMatch : ∀ (hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val)
      (hp₂ : p.val < 2),
    L = Classical.choose (exists_capacitaryReception n hn p (Or.inl ⟨hpc, hp₂⟩)) ∧
      Cstar = Classical.choose (Classical.choose_spec
        (exists_capacitaryReception n hn p (Or.inl ⟨hpc, hp₂⟩))) ∧
      c₀ = Classical.choose (Classical.choose_spec (Classical.choose_spec
        (exists_capacitaryReception n hn p (Or.inl ⟨hpc, hp₂⟩)))) ∧
      η = Classical.choose (Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec
          (exists_capacitaryReception n hn p (Or.inl ⟨hpc, hp₂⟩)))))

/-- Produce one frame for each
Wiener exponent, using the same reception producer for all singular-range
coordinates and the waiting frame selected in the degenerate range. -/
theorem tc_c79_selected_frame_exists {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) : Nonempty (C79SelectedFrame hn p hp) := by
  classical
  by_cases hp₂ : p.val < 2
  · have hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val := by
      rcases hp with ⟨hpc, _⟩ | hpLarge
      · exact hpc
      · exact False.elim (not_lt_of_ge hpLarge.le hp₂)
    let hrec := exists_capacitaryReception n hn p (Or.inl ⟨hpc, hp₂⟩)
    let L := Classical.choose hrec
    let h₁ := Classical.choose_spec hrec
    let Cstar := Classical.choose h₁
    let h₂ := Classical.choose_spec h₁
    let c₀ := Classical.choose h₂
    let h₃ := Classical.choose_spec h₂
    let η := Classical.choose h₃
    let h₄ := Classical.choose_spec h₃
    let hL : 4 < L := Classical.choose h₄
    let hall := Classical.choose_spec h₄
    refine ⟨{
      L := L, Cstar := Cstar, c₀ := c₀, η := η, hL := hL
      hCstar := hall.1, hc₀ := hall.2.1, hc₀le := hall.2.2.1
      hη := hall.2.2.2.1, hη4 := hall.2.2.2.2.1
      hLsing := hall.2.2.2.2.2.1, reception := hall.2.2.2.2.2.2
      waitingMatch := ?_, singularMatch := ?_ }⟩
    · intro hpLarge
      exact False.elim (not_lt_of_ge hpLarge.le hp₂)
    · intro hpc' hp₂'
      exact ⟨rfl, rfl, rfl, rfl⟩
  · obtain ⟨L, Cstar, c₀, η, hL, hCstar, hc₀, hc₀le, hη, hη4,
        hLsing, hrec, hwait⟩ :=
      PParabolic.Internal.TierC.ExistsReceptionSaturationFiniteCumulative.exists_reception_frame
        hn p hp
    exact ⟨{
      L := L, Cstar := Cstar, c₀ := c₀, η := η, hL := hL
      hCstar := hCstar, hc₀ := hc₀, hc₀le := hc₀le, hη := hη, hη4 := hη4
      hLsing := hLsing, reception := hrec, waitingMatch := hwait
      singularMatch := fun _ hs => (hp₂ hs).elim }⟩

/-- Fix the selected frame once,
before any later domain, obstacle, or target data are chosen. -/
def tc_c79_selected_frame {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) : C79SelectedFrame hn p hp :=
  Classical.choice (tc_c79_selected_frame_exists hn p hp)

end PParabolic.Internal.TierC
