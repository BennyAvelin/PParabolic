/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ForcedOscillationAlgebra
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace Wiener.LocalEnergy.Weak

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.exists_degenerate_scalar_choices_with_clock_formulas {p : PParabolic.Exponent} (hp : 2 < p.val)
    (C1 C2 κ : ℝ) (hC1 : 0 < C1) (hC2 : 0 < C2) (hκ : 0 < κ) :
    ∃ K cf θ ε c0 c1 c2 : ℝ,
      1 < K ∧ 0 < cf ∧ θ ∈ Ioo 0 1 ∧ ε ∈ Ioo 0 1 ∧
      0 < c0 ∧ 0 < c1 ∧ 0 < c2 ∧ c0=(4*C2)⁻¹ ∧ ε<c0 ∧ θ=1-ε/2 ∧
      (C1/K)^(1/(p.val-2)) ≤ 1/4 ∧ K ≥ c2+2 ∧
      cf*K ≤ 1 ∧ cf*K ≤ ε/2 ∧
      κ*ε^(2-p.val)*(4:ℝ)^p.val ≥ K+c2 ∧
      c1 = min K (C1*2^(2-p.val)) ∧
      c2 = C1*(1/2:ℝ)^(2-p.val) := by
  let c0 : ℝ := (4*C2)⁻¹
  have hc0 : 0 < c0 := by dsimp [c0]; positivity
  let c2 : ℝ := C1*(1/2:ℝ)^(2-p.val)
  have hc2 : 0 < c2 := by
    dsimp [c2]
    exact mul_pos hC1 (Real.rpow_pos_of_pos (by norm_num) _)
  have hexp : 0 < p.val-2 := by linarith
  let a : ℝ := (1/4:ℝ)^(p.val-2)
  have ha : 0 < a := by dsimp [a]; exact Real.rpow_pos_of_pos (by norm_num) _
  let K1 : ℝ := C1/a+1
  have hK1 : 0 < K1 := by dsimp [K1]; positivity
  have hK1need : C1/a ≤ K1 := by dsimp [K1]; linarith
  let K : ℝ := max K1 (c2+2)
  have hK : 0 < K := lt_of_lt_of_le hK1 (le_max_left _ _)
  have hKc2 : c2+2 ≤ K := le_max_right _ _
  have hKneed : C1/a ≤ K := le_trans hK1need (le_max_left _ _)
  have hratio : C1/K ≤ a := by
    apply (div_le_iff₀ hK).2
    calc
      C1 = a*(C1/a) := by field_simp [ne_of_gt ha]
      _ ≤ a*K := mul_le_mul_of_nonneg_left hKneed ha.le
  have hroot : a^(1/(p.val-2)) = 1/4 := by
    dsimp [a]
    rw [← Real.rpow_mul (by norm_num : 0 ≤ (1/4:ℝ))]
    have hpow : (p.val-2)*(1/(p.val-2))=1 := by
      field_simp [ne_of_gt hexp]
    rw [hpow, Real.rpow_one]
  have hKcorrection : (C1/K)^(1/(p.val-2)) ≤ 1/4 := by
    calc
      (C1/K)^(1/(p.val-2)) ≤ a^(1/(p.val-2)) :=
        Real.rpow_le_rpow (by positivity) hratio (by positivity)
      _ = 1/4 := hroot
  let Cthreshold : ℝ := (K+c2)/(κ*(4:ℝ)^p.val)
  have hden : 0 < κ*(4:ℝ)^p.val := by
    exact mul_pos hκ (Real.rpow_pos_of_pos (by norm_num) p.val)
  have hthreshold : 0 < Cthreshold := by
    dsimp [Cthreshold]
    positivity
  have hpowEventually : ∀ᶠ T : ℝ in atTop,
      Cthreshold ≤ T^(p.val-2) :=
    Filter.tendsto_atTop.1 (tendsto_rpow_atTop hexp) Cthreshold
  have hsizeEventually : ∀ᶠ T : ℝ in atTop,
      max (c0⁻¹) 1 + 1 ≤ T := Filter.eventually_ge_atTop _
  obtain ⟨T, hT⟩ := (hpowEventually.and hsizeEventually).exists
  have hTbound : max (c0⁻¹) 1 + 1 ≤ T := hT.2
  have hTpos : 0 < T := by
    have hmax : 1 ≤ max (c0⁻¹) 1 := le_max_right _ _
    linarith
  have hTc0 : c0⁻¹ < T := by
    have hle : c0⁻¹ ≤ max (c0⁻¹) 1 := le_max_left _ _
    linarith
  have hTone : 1 < T := by
    have hle : 1 ≤ max (c0⁻¹) 1 := le_max_right _ _
    linarith
  let ε : ℝ := T⁻¹
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεc0 : ε < c0 := by
    dsimp [ε]
    have hcinv : 0 < c0⁻¹ := inv_pos.mpr hc0
    have h := (inv_lt_inv₀ hTpos hcinv).2 hTc0
    simpa only [inv_inv] using h
  have hεone : ε < 1 := by
    dsimp [ε]
    have h := (inv_lt_inv₀ hTpos zero_lt_one).2 hTone
    simpa using h
  have hεPower : ε^(2-p.val)=T^(p.val-2) := by
    have hinv : T⁻¹=T^((-1:ℝ)) := by
      rw [Real.rpow_neg hTpos.le (1:ℝ), Real.rpow_one]
    calc
      ε^(2-p.val) = (T⁻¹)^(2-p.val) := by dsimp [ε]
      _ = (T^((-1:ℝ)))^(2-p.val) := by rw [hinv]
      _ = T^((-1)*(2-p.val)) := by
        rw [← Real.rpow_mul hTpos.le (-1:ℝ) (2-p.val)]
      _ = T^(p.val-2) := by
        congr 1
        ring
  have hforce : K+c2 ≤ κ*ε^(2-p.val)*(4:ℝ)^p.val := by
    have hthresholdmul : Cthreshold*(κ*(4:ℝ)^p.val) ≤
        T^(p.val-2)*(κ*(4:ℝ)^p.val) :=
      mul_le_mul_of_nonneg_right hT.1 hden.le
    have hcancel : Cthreshold*(κ*(4:ℝ)^p.val)=K+c2 := by
      dsimp [Cthreshold]
      field_simp [ne_of_gt hden]
    rw [hεPower]
    calc
      K+c2 = Cthreshold*(κ*(4:ℝ)^p.val) := hcancel.symm
      _ ≤ T^(p.val-2)*(κ*(4:ℝ)^p.val) := hthresholdmul
      _ = κ*T^(p.val-2)*(4:ℝ)^p.val := by ring
  let θ : ℝ := 1-ε/2
  have hθ : θ ∈ Ioo 0 1 := by
    constructor
    · dsimp [θ]
      linarith
    · dsimp [θ]
      linarith
  let c1 : ℝ := min K (C1*2^(2-p.val))
  have hc1 : 0 < c1 := by
    dsimp [c1]
    exact lt_min hK (mul_pos hC1 (Real.rpow_pos_of_pos (by norm_num) _))
  let cf : ℝ := min (1/K) (ε/(2*K))
  have hcf : 0 < cf := by
    dsimp [cf]
    exact lt_min (by positivity) (by positivity)
  have hcfK1 : cf*K ≤ 1 := by
    dsimp [cf]
    calc
      min (1/K) (ε/(2*K))*K ≤ (1/K)*K :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) hK.le
      _ = 1 := by field_simp
  have hcfKε : cf*K ≤ ε/2 := by
    dsimp [cf]
    calc
      min (1/K) (ε/(2*K))*K ≤ (ε/(2*K))*K :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hK.le
      _ = ε/2 := by field_simp
  refine ⟨K, cf, θ, ε, c0, c1, c2, ?_⟩
  refine ⟨?_, hcf, hθ, ⟨hε, hεone⟩, hc0, hc1, hc2, ?_, hεc0, ?_, hKcorrection,
    hKc2, hcfK1, hcfKε, ?_⟩
  · exact lt_trans (by norm_num : (1:ℝ) < 2) (lt_of_lt_of_le (by linarith [hc2]) hKc2)
  · rfl
  · rfl
  · exact ⟨hforce.ge, rfl, rfl⟩

end Wiener.LocalEnergy.Weak
