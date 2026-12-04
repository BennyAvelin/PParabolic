/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.MeasureToPoint.IterationEstimate
public import PParabolic.Regularity.Degenerate.MeasureToPoint.RecurrenceNormalization
public import PParabolic.Regularity.Degenerate.MeasureToPoint.NonlinearIteration
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Degenerate
end Wiener.LocalEnergy.Degenerate

/-! The normalized nonlinear recurrence on the original lower sublevels. -/
public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Wiener.LocalEnergy.Degenerate

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_measureToPoint_nonlinear_recurrence (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) :
    ∃ B : ℝ, 1 < B ∧ ∀ (a M : ℝ), 0 < a → a < 1 → 0 < M →
      ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      ∀ (x₀ : PParabolic.Space n) (t₀ r μ : ℝ), 0 < r →
      closure (PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder x₀ t₀ r p) ⊆ U →
      ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p U u G →
      (∀ᵐ y ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder x₀ t₀ r p), μ ≤ u y) →
      ∀ j : ℕ,
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardFraction x₀ t₀ r p u μ M a (j+1) ≤
        C₀*B^j*(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardFraction x₀ t₀ r p u μ M a j)^(1+1/((n:ℝ)+2)) := by
  obtain ⟨b,hb,hdata⟩ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPoint_holder_iteration p
  obtain ⟨Cs,Ce,hCs,hCe,hholder⟩ := hdata n hn
  let d := (n:ℝ)+p.val
  let ε := 1/((n:ℝ)+2)
  let γ := ((n:ℝ)+p.val)/(p.val*(n+2))
  let q := p.val*(n+2)/(n:ℝ)
  let v := (2:ℝ)^n
  let η := (3/4:ℝ)^d
  let B := 2*b^γ
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hγ : 0 < γ := by
    dsimp only [γ]
    exact div_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) p.pos) (mul_pos p.pos (by positivity))
  have hv : 0 < v := pow_pos (by norm_num) n
  have hη : 0 < η := Real.rpow_pos_of_pos (by norm_num) _
  have hq : 0 < q := div_pos (mul_pos p.pos (by positivity)) hn0
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hbg : 1 < b^γ := by
    simpa only [Real.one_rpow] using Real.rpow_lt_rpow (by norm_num : (0:ℝ) ≤ 1) hb hγ
  refine ⟨B,by dsimp only [B]; nlinarith only [hbg],?_⟩
  intro a M ha ha1 hM
  let K := Cs^(1/q)*(Ce*(M^p.val+M^2))^γ
  let C₀ := 2*K*v^ε/((1-a)*M*η)+1
  have hMat : 0 < Ce*(M^p.val+M^2) :=
    mul_pos hCe (add_pos (Real.rpow_pos_of_pos hM _) (sq_pos_of_pos hM))
  have hK : 0 < K := mul_pos (Real.rpow_pos_of_pos hCs _) (Real.rpow_pos_of_pos hMat _)
  have hδ : 0 < (1-a)*M := mul_pos (sub_pos.mpr ha1) hM
  have hC₀ : 0 < C₀ := by
    dsimp only [C₀]
    have h : 0 < 2*K*v^ε/((1-a)*M*η) :=
      div_pos (mul_pos (mul_pos (by norm_num) hK) (Real.rpow_pos_of_pos hv _))
      (mul_pos hδ hη)
    linarith only [h]
  refine ⟨C₀,hC₀,?_⟩
  intro U hU x₀ t₀ r μ hr hQ u G hu hfloor
  let A := fun j => (volume (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLowSet x₀ t₀ r p u μ M a j)).toReal
  let V := fun j => (volume (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardNestedCylinder x₀ t₀ r p j)).toReal
  let L := fun j : ℕ => Ce*b^j*(Real.rpow M p.val+M^2)*Real.rpow r (-p.val)
  have hL (j : ℕ) : 0 < L j := by
    dsimp only [L]
    exact mul_pos (mul_pos (mul_pos hCe (pow_pos hb0 j))
      (add_pos (Real.rpow_pos_of_pos hM _) (sq_pos_of_pos hM))) (Real.rpow_pos_of_pos hr _)
  have hAtop (j : ℕ) : volume (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLowSet x₀ t₀ r p u μ M a j) ≠ ⊤ := by
    have hR : 0 < r*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius j :=
      mul_pos hr (lt_of_lt_of_le (by norm_num) (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius_bounds j).1)
    apply ne_top_of_le_ne_top _ (measure_mono (show
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLowSet x₀ t₀ r p u μ M a j ⊆
        PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardNestedCylinder x₀ t₀ r p j from fun _ hy => hy.1))
    change volume (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x₀ t₀ (r*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius j) p) ≠ ⊤
    rw [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder_volume p x₀ t₀ hR.le]
    exact ENNReal.ofReal_ne_top
  have hreal (j : ℕ) : ((1-a)*M/(2:ℝ)^(j+1))*A (j+1) ≤
      Cs^(1/q)*(L j)^γ*(A j)^(1+ε) := by
    have hh := hholder U hU x₀ t₀ r μ M a hr hM ha ha1 hQ u G hu hfloor j
    have hright : ENNReal.ofReal Cs^(1/q)*ENNReal.ofReal (L j)^γ*
        volume (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLowSet x₀ t₀ r p u μ M a j)^(1+ε) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (div_nonneg zero_le_one hq.le) ENNReal.ofReal_ne_top)
        (ENNReal.rpow_ne_top_of_nonneg hγ.le ENNReal.ofReal_ne_top))
        (ENNReal.rpow_ne_top_of_nonneg (by linarith only [hε]) (hAtop j))
    have hδj : 0 ≤ (1-a)*M/(2:ℝ)^(j+1) :=
      div_nonneg hδ.le (pow_nonneg (by norm_num) (j+1))
    have ht := ENNReal.toReal_mono hright hh
    simpa only [ENNReal.toReal_mul,← ENNReal.toReal_rpow,ENNReal.toReal_ofReal hCs.le,
      ENNReal.toReal_ofReal (hL j).le,
      ENNReal.toReal_ofReal hδj] using ht
  have hscale : (-p.val)*γ = -d*ε := by
    dsimp only [γ,d,ε]
    field_simp [p.pos.ne']
  have hcoef (j : ℕ) : Cs^(1/q)*(L j)^γ = K*(b^γ)^j*r^(-d*ε) := by
    have hLform : L j = (Ce*(M^p.val+M^2))*b^j*r^(-p.val) := by
      dsimp only [L]
      simp only [Real.rpow_eq_pow]
      ring
    have hbpow : (b^j)^γ = (b^γ)^j := by
      rw [← Real.rpow_natCast b j,← Real.rpow_mul hb0.le,mul_comm (j:ℝ) γ,
        Real.rpow_mul hb0.le,Real.rpow_natCast]
    rw [hLform,Real.mul_rpow (mul_nonneg hMat.le (pow_nonneg hb0.le j)) (Real.rpow_nonneg hr.le _),
      Real.mul_rpow hMat.le (pow_nonneg hb0.le j),hbpow,← Real.rpow_mul hr.le,hscale]
    dsimp only [K]
    ring
  have hhold (j : ℕ) : ((1-a)*M/(2:ℝ)^(j+1))*A (j+1) ≤
      K*(b^γ)^j*r^(-d*ε)*(A j)^(1+ε) := by
    have h := hreal j
    rw [hcoef] at h
    exact h
  intro j
  change A (j+1)/V (j+1) ≤ C₀*B^j*(A j/V j)^(1+ε)
  exact PParabolic.Regularity.Internal.normalized_lower_set_recurrence d ε v η K b γ M a hε hv hη hK hb hM ha1
    r hr A V (fun _ => ENNReal.toReal_nonneg)
    (fun j => (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPoint_nested_volume_bounds p x₀ t₀ hr j).2) hhold j

end Wiener.LocalEnergy.Degenerate
