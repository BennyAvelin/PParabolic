/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE
Authors: Benny Avelin
-/

module
public import PParabolic.Boundary.Necessity.UpperMainRestoreCores
public import PParabolic.Boundary.Reception.CapacitaryReception

/-! A fixed reception frame for the finite cumulative saturation provider. -/

public section
noncomputable section

namespace PParabolic.Internal.TierC.ExistsReceptionSaturationFiniteCumulative

/-- (manuscript, `subsec:capacitary-series`, `lem:reception`, `subsec:intrinsic-necessity`):
choose one reception frame before all later geometric and obstacle data. -/
theorem exists_reception_frame {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p) :
    ∃ (L Cstar c₀ η : ℝ) (hL : 4 < L),
      0 < Cstar ∧
      0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < η ∧ η < 1 / 4 ∧
      (p.val < 2 → L = 8) ∧
      PParabolic.CapacitaryReception hn p hp L Cstar c₀ η hL ∧
      (∀ hp₂ : 2 < p.val,
        let p' : {p : PParabolic.Exponent // 2 < p.val} := ⟨p, hp₂⟩
        let hW := PParabolic.Boundary.Necessity.remainder_waiting_to_staged_statement hn p'
        L = PParabolic.Boundary.Necessity.upperMainGrowthScale hn p' hW ∧
          Cstar = PParabolic.Boundary.Necessity.upperMainGrowthThreshold hn p' hW) := by
  classical
  rcases hp with ⟨hcrit, hp₂⟩ | hp₂
  · obtain ⟨L, Cstar, c₀, η, hL, hCstar, hc₀, hc₀le, hη, hη4, hL8, hrec⟩ :=
      PParabolic.exists_capacitaryReception n hn p (Or.inl ⟨hcrit, hp₂⟩)
    refine ⟨L, Cstar, c₀, η, hL, hCstar, hc₀, hc₀le, hη, hη4, hL8, hrec, ?_⟩
    intro hp₂'
    exact False.elim (not_lt_of_ge (le_of_lt hp₂') hp₂)
  · let p' : {p : PParabolic.Exponent // 2 < p.val} := ⟨p, hp₂⟩
    let hW := PParabolic.Boundary.Necessity.remainder_waiting_to_staged_statement hn p'
    let L := PParabolic.Boundary.Necessity.upperMainGrowthScale hn p' hW
    let Cstar := PParabolic.Boundary.Necessity.upperMainGrowthThreshold hn p' hW
    let hW₁ := Classical.choose_spec hW
    let hW₂ := Classical.choose_spec hW₁
    let c₀ := Classical.choose hW₂
    let hW₃ := Classical.choose_spec hW₂
    let η := Classical.choose hW₃
    let hW₄ := Classical.choose_spec hW₃
    let hL : 4 < L := Classical.choose hW₄
    let hW₅ := Classical.choose_spec hW₄
    rcases hW₅.1 with ⟨hCstar, hc₀, hc₀le, hη, hη4, _hL8, hrec⟩
    refine ⟨L, Cstar, c₀, η, hL, hCstar, hc₀, hc₀le, hη, hη4, ?_, hrec, ?_⟩
    · intro hpSmall
      exact False.elim (not_lt_of_ge (le_of_lt hp₂) hpSmall)
    · intro hp₂'
      exact ⟨rfl, rfl⟩

end PParabolic.Internal.TierC.ExistsReceptionSaturationFiniteCumulative
