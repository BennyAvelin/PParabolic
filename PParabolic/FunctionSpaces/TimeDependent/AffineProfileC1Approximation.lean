/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.TimeDependent.AffineProfiles
public import PParabolic.FunctionSpaces.TimeDependent.TimeCells
public import PParabolic.FunctionSpaces.TimeDependent.StepProfiles
import PParabolic.FunctionSpaces.TimeDependent.AffineTimeDerivative
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Abel

/-! Quantitative C¹ approximation of Banach-valued paths by affine interpolants. -/

@[expose] public section
noncomputable section
section
open MeasureTheory Set
open scoped BigOperators
namespace PParabolic.FunctionSpaces.Internal.Evolution
/-- The exact compact-interval derivative bound used by the polygon estimates. -/
noncomputable def affineApproxDerivBound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (b T : ℝ) (g' : ℝ → E) : ℝ :=
  sSup ((fun t => ‖g' t‖) '' Icc b T)

end PParabolic.FunctionSpaces.Internal.Evolution
end

section
open MeasureTheory Set
open scoped BigOperators
namespace PParabolic.FunctionSpaces.Internal.Evolution
/-- The exact modulus of continuity of a derivative on the compact interval. -/
noncomputable def affineApproxDerivModulus {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (b T a : ℝ) (g' : ℝ → E) : ℝ :=
  sSup {r : ℝ | ∃ s ∈ Icc b T, ∃ t ∈ Icc b T,
    |s - t| ≤ a ∧ r = ‖g' s - g' t‖}

end PParabolic.FunctionSpaces.Internal.Evolution
end

section
open MeasureTheory Set
open scoped BigOperators
namespace PParabolic.FunctionSpaces.Internal.Evolution
private theorem polygon_derivative_bound_control {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {b T : ℝ} (hbt : b < T) (g' : ℝ → E)
    (hg' : Continuous g') :
    (∀ t ∈ Icc b T, ‖g' t‖ ≤ PParabolic.FunctionSpaces.Internal.Evolution.affineApproxDerivBound b T g') ∧
      0 ≤ PParabolic.FunctionSpaces.Internal.Evolution.affineApproxDerivBound b T g' := by
  let F : ℝ → ℝ := fun t => ‖g' t‖
  have hF : Continuous F := hg'.norm
  have hcompact : IsCompact (F '' Icc b T) := isCompact_Icc.image hF
  have hbounded : BddAbove (F '' Icc b T) := hcompact.bddAbove
  have hbound (t : ℝ) (ht : t ∈ Icc b T) : F t ≤ sSup (F '' Icc b T) :=
    le_csSup hbounded ⟨t, ht, rfl⟩
  refine ⟨?_, ?_⟩
  · intro t ht
    exact hbound t ht
  · have hbmem : F b ∈ F '' Icc b T := ⟨b, ⟨le_rfl, hbt.le⟩, rfl⟩
    exact le_trans (norm_nonneg _) (le_csSup hbounded hbmem)

end PParabolic.FunctionSpaces.Internal.Evolution
end

section
open MeasureTheory Set
open scoped BigOperators
namespace PParabolic.FunctionSpaces.Internal.Evolution
private theorem polygon_modulus_control {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {b T a : ℝ} (hbt : b < T) (ha : 0 ≤ a)
    (g' : ℝ → E) (hg' : Continuous g') :
    (∀ s ∈ Icc b T, ∀ t ∈ Icc b T, |s - t| ≤ a →
      ‖g' s - g' t‖ ≤ PParabolic.FunctionSpaces.Internal.Evolution.affineApproxDerivModulus b T a g') ∧
      0 ≤ PParabolic.FunctionSpaces.Internal.Evolution.affineApproxDerivModulus b T a g' := by
  obtain ⟨hderiv, hderiv_nonneg⟩ := PParabolic.FunctionSpaces.Internal.Evolution.polygon_derivative_bound_control hbt g' hg'
  let M := PParabolic.FunctionSpaces.Internal.Evolution.affineApproxDerivBound b T g'
  let S : Set ℝ := {r : ℝ | ∃ s ∈ Icc b T, ∃ t ∈ Icc b T,
    |s - t| ≤ a ∧ r = ‖g' s - g' t‖}
  have hSbdd : BddAbove S := by
    refine ⟨2 * M, ?_⟩
    intro r hr
    rcases hr with ⟨s, hs, t, ht, _hst, rfl⟩
    calc
      ‖g' s - g' t‖ ≤ ‖g' s‖ + ‖g' t‖ := norm_sub_le _ _
      _ ≤ M + M := add_le_add (hderiv s hs) (hderiv t ht)
      _ = 2 * M := by ring
  have hzero : 0 ∈ S := by
    refine ⟨b, ⟨le_rfl, hbt.le⟩, b, ⟨le_rfl, hbt.le⟩, ?_, ?_⟩
    · simpa using ha
    · simp
  refine ⟨?_, ?_⟩
  · intro s hs t ht hst
    exact le_csSup hSbdd ⟨s, hs, t, ht, hst, rfl⟩
  · exact le_csSup hSbdd hzero

end PParabolic.FunctionSpaces.Internal.Evolution
end

section
open MeasureTheory Set
open scoped BigOperators
namespace PParabolic.FunctionSpaces.Internal.Evolution
private theorem interval_fundamental_theorem {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (g g' : ℝ → E)
    (hg : ∀ x, HasDerivAt g (g' x) x) (hg' : Continuous g')
    {a c : ℝ} (hac : a ≤ c) :
    (∫ x in a..c, g' x) = g c - g a := by
  have hgcont : Continuous g :=
    continuous_iff_continuousAt.mpr (fun x => (hg x).continuousAt)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hac hgcont.continuousOn
    (fun x _ => hg x) (hg'.intervalIntegrable a c)

end PParabolic.FunctionSpaces.Internal.Evolution
end

section
open MeasureTheory Set
open scoped BigOperators
namespace PParabolic.FunctionSpaces.Internal.Evolution
private theorem interval_derivative_norm_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {b T M a c : ℝ} (hac : a ≤ c)
    (ha : a ∈ Icc b T) (hc : c ∈ Icc b T) (g' : ℝ → E)
    (hM : ∀ x ∈ Icc b T, ‖g' x‖ ≤ M) :
    ‖∫ x in a..c, g' x‖ ≤ M * (c - a) := by
  have hraw := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := a) (b := c) (C := M) (f := g') (fun x hx => by
      rw [uIoc_of_le hac] at hx
      exact hM x ⟨le_trans ha.1 hx.1.le, le_trans hx.2 hc.2⟩)
  simpa only [abs_of_nonneg (sub_nonneg.mpr hac)] using hraw

end PParabolic.FunctionSpaces.Internal.Evolution
end

section
open MeasureTheory Set
open scoped BigOperators
namespace PParabolic.FunctionSpaces.Internal.Evolution
private theorem exact_polygon_value_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {b T M : ℝ}
    (hbt : b < T) {K : ℕ} (hK : 0 < K) (g g' : ℝ → E)
    (hg : ∀ x, HasDerivAt g (g' x) x) (hg' : Continuous g')
    (hM : ∀ x ∈ Icc b T, ‖g' x‖ ≤ M) (hM0 : 0 ≤ M)
    (k : Fin K) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T)
    (hl : (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc).val ≤ t.val)
    (hr : t.val ≤ (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ).val) :
    ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt hK
        (fun j => g (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK j).val) t -
      g t.val‖ ≤ PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K * M := by
  let a := (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc).val
  let c := (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ).val
  let h := PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K
  let θ := (t.val - a) / h
  have hh : 0 < h := PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hbt hK
  have hac : c - a = h := by
    exact PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_succ_sub hbt hK k
  have hθ₀ : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hl) hh.le
  have hθ₁ : θ ≤ 1 := by
    apply (div_le_iff₀ hh).2
    rw [← hac, one_mul]
    exact sub_le_sub_right hr a
  have hθ : 0 ≤ θ ∧ θ ≤ 1 := ⟨hθ₀, hθ₁⟩
  have ha : a ∈ Icc b T := (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc).property
  have hc : c ∈ Icc b T := (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ).property
  have ht : t.val ∈ Icc b T := ⟨le_trans ha.1 hl, le_trans hr hc.2⟩
  have hta : t.val - a ≤ h := by
    rw [← hac]
    exact sub_le_sub_right hr a
  have hct : c - t.val ≤ h := by
    rw [← hac]
    exact sub_le_sub_left hl c
  have hga : ‖g t.val - g a‖ ≤ M * h := by
    calc
      ‖g t.val - g a‖ = ‖∫ x in a..t.val, g' x‖ := by
        rw [PParabolic.FunctionSpaces.Internal.Evolution.interval_fundamental_theorem g g' hg hg' hl]
      _ ≤ M * (t.val - a) := by
        simpa only [abs_of_nonneg (sub_nonneg.mpr hl)] using
          PParabolic.FunctionSpaces.Internal.Evolution.interval_derivative_norm_bound hl ha ht g' hM
      _ ≤ M * h := mul_le_mul_of_nonneg_left hta hM0
  have hgc : ‖g c - g t.val‖ ≤ M * h := by
    calc
      ‖g c - g t.val‖ = ‖∫ x in t.val..c, g' x‖ := by
        rw [PParabolic.FunctionSpaces.Internal.Evolution.interval_fundamental_theorem g g' hg hg' hr]
      _ ≤ M * (c - t.val) := by
        simpa only [abs_of_nonneg (sub_nonneg.mpr hr)] using
          PParabolic.FunctionSpaces.Internal.Evolution.interval_derivative_norm_bound hr ht hc g' hM
      _ ≤ M * h := mul_le_mul_of_nonneg_left hct hM0
  rw [PParabolic.FunctionSpaces.Internal.Evolution.affineProfile_eq_on_cell hbt hK
    (fun j => g (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK j).val) k t hl hr]
  change ‖(1 - θ) • g a + θ • g c - g t.val‖ ≤ h * M
  have hrepG : (1 - θ) • g t.val + θ • g t.val = g t.val := by
    rw [← add_smul, show (1 - θ) + θ = 1 by ring, one_smul]
  have hrepr : (1 - θ) • g a + θ • g c - g t.val =
      (1 - θ) • (g a - g t.val) + θ • (g c - g t.val) := by
    calc
      _ = (1 - θ) • g a + θ • g c -
          ((1 - θ) • g t.val + θ • g t.val) := by
            conv_lhs => rw [← hrepG]
      _ = _ := by rw [smul_sub, smul_sub]; abel
  rw [hrepr]
  calc
    ‖(1 - θ) • (g a - g t.val) + θ • (g c - g t.val)‖ ≤
        ‖(1 - θ) • (g a - g t.val)‖ + ‖θ • (g c - g t.val)‖ := norm_add_le _ _
    _ = |1 - θ| * ‖g a - g t.val‖ + |θ| * ‖g c - g t.val‖ := by
      simp only [norm_smul, Real.norm_eq_abs]
    _ ≤ (1 - θ) * (h * M) + θ * (h * M) := by
      rw [abs_of_nonneg (by linarith [hθ.2]), abs_of_nonneg hθ.1]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (by simpa [norm_sub_rev, mul_comm] using hga)
          (by linarith [hθ.2]))
        (mul_le_mul_of_nonneg_left (by simpa [mul_comm] using hgc) hθ.1)
    _ = h * M := by ring

end PParabolic.FunctionSpaces.Internal.Evolution
end

section
open MeasureTheory Set
open scoped BigOperators
namespace PParabolic.FunctionSpaces.Internal.Evolution
private theorem exact_polygon_slope_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {b T Ω : ℝ}
    (hbt : b < T) {K : ℕ} (hK : 0 < K) (g g' : ℝ → E)
    (hg : ∀ x, HasDerivAt g (g' x) x) (hg' : Continuous g')
    (hΩ : ∀ s ∈ Icc b T, ∀ x ∈ Icc b T, |x - s| ≤
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K →
      ‖g' x - g' s‖ ≤ Ω)
    (k : Fin K) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T)
    (hl : (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc).val ≤ t.val)
    (hr : t.val ≤ (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ).val) :
    ‖(PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K)⁻¹ •
        (g (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ).val -
          g (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc).val) -
      g' t.val‖ ≤ Ω := by
  let a := (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc).val
  let c := (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ).val
  let h := PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K
  have hh : 0 < h := PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hbt hK
  have hac : c - a = h :=
    PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_succ_sub hbt hK k
  have ha : a ∈ Icc b T := (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc).property
  have hc : c ∈ Icc b T := (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ).property
  have ht : t.val ∈ Icc b T := ⟨le_trans ha.1 hl, le_trans hr hc.2⟩
  have hacle : a ≤ c := le_trans hl hr
  have hsub : (∫ x in a..c, (g' x - g' t.val)) = (g c - g a) - h • g' t.val := by
    rw [intervalIntegral.integral_sub (hg'.intervalIntegrable a c)
      (continuous_const.intervalIntegrable a c),
      PParabolic.FunctionSpaces.Internal.Evolution.interval_fundamental_theorem g g' hg hg' hacle,
      intervalIntegral.integral_const, hac]
  have hnorm : ‖∫ x in a..c, (g' x - g' t.val)‖ ≤ Ω * h := by
    have hraw := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := a) (b := c) (C := Ω) (f := fun x => g' x - g' t.val) (fun x hx => by
        rw [uIoc_of_le hacle] at hx
        have hxI : x ∈ Icc b T := ⟨le_trans ha.1 hx.1.le, le_trans hx.2 hc.2⟩
        have hdist : |x - t.val| ≤ h := by
          rw [abs_le]
          constructor <;> linarith [hx.1, hx.2, hl, hr, hac]
        exact hΩ t.val ht x hxI hdist)
    have habs : |c - a| = h := by
      calc
        |c - a| = |h| := congrArg abs hac
        _ = h := abs_of_pos hh
    simpa only [habs] using hraw
  have herr : h⁻¹ • (g c - g a) - g' t.val =
      h⁻¹ • (∫ x in a..c, (g' x - g' t.val)) := by
    rw [hsub]
    conv_rhs => rw [smul_sub]
    conv_rhs => rw [smul_smul]
    conv_rhs => rw [inv_mul_cancel₀ hh.ne', one_smul]
  rw [herr, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh)]
  calc
    h⁻¹ * ‖∫ x in a..c, (g' x - g' t.val)‖ ≤ h⁻¹ * (Ω * h) :=
      mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hh.le)
    _ = Ω := by field_simp [ne_of_gt hh]

end PParabolic.FunctionSpaces.Internal.Evolution
end

section
open MeasureTheory Set
open scoped BigOperators
namespace PParabolic.FunctionSpaces.Internal.Evolution
/-- For a Banach-valued `C¹` path on the compact source interval, its uniform affine
interpolant has value error `h‖g′‖∞`; replacing its exact knots by nodes with
error `η` adds `η` to values and `2η/h` to adjacent slopes. The derivative
estimate is pointwise for the source cell representative, hence also holds
essentially everywhere. -/
theorem norm_affineProfile_sub_le_and_slope_error_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {b T η : ℝ} (hbt : b < T) {K : ℕ} (hK : 0 < K)
    (g g' : ℝ → E) (hg : ∀ x, HasDerivAt g (g' x) x) (hg' : Continuous g')
    (q : Fin (K + 1) → E)
    (hq : ∀ j, ‖q j - g (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK j).val‖ ≤ η) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.Time b T,
      ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt hK q
          (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) - g t.val‖ ≤
        PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K *
          PParabolic.FunctionSpaces.Internal.Evolution.affineApproxDerivBound b T g' + η ∧
      ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK
          (fun k => (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K)⁻¹ •
            (q k.succ - q k.castSucc)) t - g' t.val‖ ≤
        PParabolic.FunctionSpaces.Internal.Evolution.affineApproxDerivModulus b T
            (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K) g' +
          2 * η / PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K := by
  let h := PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K
  let M := PParabolic.FunctionSpaces.Internal.Evolution.affineApproxDerivBound b T g'
  let Ω := PParabolic.FunctionSpaces.Internal.Evolution.affineApproxDerivModulus b T h g'
  let u : Fin (K + 1) → E := fun j =>
    g (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK j).val
  have hh : 0 < h := PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hbt hK
  obtain ⟨hM, hM0⟩ := PParabolic.FunctionSpaces.Internal.Evolution.polygon_derivative_bound_control hbt g' hg'
  obtain ⟨hmod, hΩ0⟩ := PParabolic.FunctionSpaces.Internal.Evolution.polygon_modulus_control hbt hh.le g' hg'
  intro t
  let k := PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hK t
  have hmem := PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_mem hbt hK t
  let tc := PParabolic.FunctionSpaces.Evolution.Time.toClosed t
  have hl : (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc).val ≤ tc.val := by
    simpa only [k, tc, PParabolic.FunctionSpaces.Evolution.Time.Internal.toClosed_val] using hmem.1.le
  have hr : tc.val ≤ (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ).val := hmem.2
  have hnode : ∀ j, ‖q j - u j‖ ≤ η := by
    intro j
    exact hq j
  let a := (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc).val
  let θ := (tc.val - a) / h
  have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hl)
    (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hbt hK).le
  have hθ1 : θ ≤ 1 := by
    have hlen := PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_succ_sub hbt hK k
    apply (div_le_iff₀ hh).2
    change tc.val - (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc).val ≤
      1 * PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K
    rw [one_mul, ← hlen]
    exact sub_le_sub_right hr _
  have hvalue_perturb :
      ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt hK q tc -
        PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt hK u tc‖ ≤ η := by
    rw [PParabolic.FunctionSpaces.Internal.Evolution.affineProfile_eq_on_cell hbt hK q k tc hl hr,
      PParabolic.FunctionSpaces.Internal.Evolution.affineProfile_eq_on_cell hbt hK u k tc hl hr]
    have hrepr :
        (1 - θ) • q k.castSucc + θ • q k.succ -
          ((1 - θ) • u k.castSucc + θ • u k.succ) =
        (1 - θ) • (q k.castSucc - u k.castSucc) + θ • (q k.succ - u k.succ) := by
      rw [smul_sub, smul_sub]
      abel
    change ‖(1 - θ) • q k.castSucc + θ • q k.succ -
      ((1 - θ) • u k.castSucc + θ • u k.succ)‖ ≤ η
    rw [hrepr]
    calc
      ‖(1 - θ) • (q k.castSucc - u k.castSucc) + θ • (q k.succ - u k.succ)‖ ≤
          ‖(1 - θ) • (q k.castSucc - u k.castSucc)‖ +
            ‖θ • (q k.succ - u k.succ)‖ := norm_add_le _ _
      _ = |1 - θ| * ‖q k.castSucc - u k.castSucc‖ +
            |θ| * ‖q k.succ - u k.succ‖ := by simp only [norm_smul, Real.norm_eq_abs]
      _ ≤ (1 - θ) * η + θ * η := by
        rw [abs_of_nonneg (by linarith), abs_of_nonneg hθ0]
        exact add_le_add
          (mul_le_mul_of_nonneg_left (hnode k.castSucc) (by linarith))
          (mul_le_mul_of_nonneg_left (hnode k.succ) hθ0)
      _ = η := by ring
  have hvalue_exact := PParabolic.FunctionSpaces.Internal.Evolution.exact_polygon_value_bound hbt hK g g' hg hg' hM hM0 k tc hl hr
  have hvalue_tri :
      ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt hK q tc - g t.val‖ ≤
        ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt hK q tc -
            PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt hK u tc‖ +
          ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt hK u tc - g t.val‖ := by
    calc
      _ = ‖(PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt hK q tc -
            PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt hK u tc) +
          (PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt hK u tc - g t.val)‖ := by
            congr 1
            abel
      _ ≤ _ := norm_add_le _ _
  have hvalue :
      ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt hK q tc - g t.val‖ ≤ h * M + η := by
    calc
      _ ≤
          ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt hK q tc -
              PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt hK u tc‖ +
            ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt hK u tc - g t.val‖ := hvalue_tri
      _ ≤ η + h * M := add_le_add hvalue_perturb hvalue_exact
      _ = h * M + η := by ring
  have hqSlope :
      ‖h⁻¹ • (q k.succ - q k.castSucc) - h⁻¹ • (u k.succ - u k.castSucc)‖ ≤ 2 * η / h := by
    have hrewrite : h⁻¹ • (q k.succ - q k.castSucc) - h⁻¹ • (u k.succ - u k.castSucc) =
        h⁻¹ • ((q k.succ - u k.succ) - (q k.castSucc - u k.castSucc)) := by
      simp only [smul_sub]
      abel
    rw [hrewrite, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh)]
    calc
      h⁻¹ * ‖(q k.succ - u k.succ) - (q k.castSucc - u k.castSucc)‖ ≤
          h⁻¹ * (‖q k.succ - u k.succ‖ + ‖q k.castSucc - u k.castSucc‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (inv_nonneg.mpr hh.le)
      _ ≤ h⁻¹ * (η + η) :=
        mul_le_mul_of_nonneg_left (add_le_add (hnode k.succ) (hnode k.castSucc))
          (inv_nonneg.mpr hh.le)
      _ = 2 * η / h := by field_simp [ne_of_gt hh]; ring
  have hqStep :
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK
        (fun j => h⁻¹ • (q j.succ - q j.castSucc)) t =
      h⁻¹ • (q k.succ - q k.castSucc) := by
    exact PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile_eq_on_cell
      hbt hK _ k t hmem
  have huStep :
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK
        (fun j => h⁻¹ • (u j.succ - u j.castSucc)) t =
      h⁻¹ • (u k.succ - u k.castSucc) := by
    exact PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile_eq_on_cell
      hbt hK _ k t hmem
  have hΩ : ∀ s ∈ Icc b T, ∀ x ∈ Icc b T, |x - s| ≤ h → ‖g' x - g' s‖ ≤ Ω := by
    intro s hs x hx hdist
    have hdist' : |s - x| ≤ h := by simpa only [abs_sub_comm] using hdist
    simpa only [norm_sub_rev] using hmod s hs x hx hdist'
  have hbaseSlope := PParabolic.FunctionSpaces.Internal.Evolution.exact_polygon_slope_bound hbt hK g g' hg hg' hΩ k tc hl hr
  have hderiv_tri :
      ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK
          (fun j => h⁻¹ • (q j.succ - q j.castSucc)) t - g' t.val‖ ≤
        ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK
            (fun j => h⁻¹ • (q j.succ - q j.castSucc)) t -
          PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK
            (fun j => h⁻¹ • (u j.succ - u j.castSucc)) t‖ +
          ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK
            (fun j => h⁻¹ • (u j.succ - u j.castSucc)) t - g' t.val‖ := by
    calc
      _ = ‖(PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK
            (fun j => h⁻¹ • (q j.succ - q j.castSucc)) t -
          PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK
            (fun j => h⁻¹ • (u j.succ - u j.castSucc)) t) +
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK
            (fun j => h⁻¹ • (u j.succ - u j.castSucc)) t - g' t.val)‖ := by
            congr 1
            abel
      _ ≤ _ := norm_add_le _ _
  have hderiv_diff :
      ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK
          (fun j => h⁻¹ • (q j.succ - q j.castSucc)) t -
        PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK
          (fun j => h⁻¹ • (u j.succ - u j.castSucc)) t‖ ≤ 2 * η / h := by
    rw [hqStep, huStep]
    exact hqSlope
  refine ⟨hvalue, ?_⟩
  calc
    _ ≤
        ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK
            (fun j => h⁻¹ • (q j.succ - q j.castSucc)) t -
          PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK
            (fun j => h⁻¹ • (u j.succ - u j.castSucc)) t‖ +
          ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK
            (fun j => h⁻¹ • (u j.succ - u j.castSucc)) t - g' t.val‖ := hderiv_tri
    _ ≤ 2 * η / h + Ω := add_le_add hderiv_diff hbaseSlope
    _ = Ω + 2 * η / h := by ring

end PParabolic.FunctionSpaces.Internal.Evolution
end

section
open MeasureTheory Set
open scoped BigOperators
namespace PParabolic.FunctionSpaces.Evolution
theorem hasDerivAt_affineProfile_of_mem_cell
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b T : ℝ} (hbt : b < T) {K : ℕ} (hK : 0 < K)
    (q : Fin (K + 1) → E) (k : Fin K) {t : ℝ}
    (hl : (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc).val < t)
    (hr : t < (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ).val) :
    HasDerivAt (IccExtend hbt.le (PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt hK q))
      ((PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K)⁻¹ •
        (q k.succ - q k.castSucc)) t := by
  let a := (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc).val
  let h := PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K
  let d := h⁻¹ • (q k.succ - q k.castSucc)
  let f : ℝ → E := fun x => q k.castSucc + ((x - a) / h) • (q k.succ - q k.castSucc)
  have hθ : HasDerivAt (fun x : ℝ => (x - a) / h) (h⁻¹) t := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id t).sub_const a).div_const h
  have hlin : HasDerivAt f d t := by
    have hs := hθ.smul_const (q k.succ - q k.castSucc)
    have hadd := hs.add_const (q k.castSucc)
    simpa [f, d, div_eq_mul_inv, mul_smul] using hadd
  have hev : (IccExtend hbt.le (PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt hK q))
      =ᶠ[nhds t] f := by
    have hnb : (Set.Ioo a
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ).val) ∈ nhds t :=
      isOpen_Ioo.mem_nhds ⟨hl, hr⟩
    filter_upwards [hnb] with x hx
    have hax : a < x := hx.1
    have hxc : x < (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ).val := hx.2
    have hxb : b ≤ x := le_trans
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc).property.1 hax.le
    have hxT : x ≤ T := le_trans hxc.le
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ).property.2
    have hxIcc : x ∈ Icc b T := ⟨hxb, hxT⟩
    rw [IccExtend_of_mem hbt.le _ hxIcc,
      PParabolic.FunctionSpaces.Internal.Evolution.affineProfile_eq_left_add hbt hK q k
        ⟨x, hxb, hxT⟩ hax.le hxc.le]
  exact hlin.congr_of_eventuallyEq hev

end PParabolic.FunctionSpaces.Evolution
end

section
open MeasureTheory Set
open scoped BigOperators
namespace PParabolic.FunctionSpaces.Evolution
/-- Away from the finite mesh knots, the extended affine interpolant has its
adjacent nodal slope as derivative; hence this formula holds almost everywhere. -/
theorem ae_hasDerivAt_affineProfile
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b T : ℝ} (hbt : b < T) {K : ℕ} (hK : 0 < K)
    (q : Fin (K + 1) → E) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      HasDerivAt (IccExtend hbt.le (PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt hK q))
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK
          (fun k => (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K)⁻¹ •
            (q k.succ - q k.castSucc)) t) t.val := by
  have havoid (j : Fin (K + 1)) :
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        t.val ≠ (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK j).val := by
    rw [MeasureTheory.ae_iff]
    have hmeas : MeasurableSet {t : PParabolic.FunctionSpaces.Evolution.Time b T |
        t.val = (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK j).val} :=
      measurableSet_preimage measurable_subtype_coe
        (measurableSet_singleton _)
    rw [show {t : PParabolic.FunctionSpaces.Evolution.Time b T |
        ¬ t.val ≠ (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK j).val} =
          {t | t.val = (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK j).val} by
        ext t
        simp]
    rw [PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_apply b T _ hmeas]
    apply le_antisymm
    · calc
        volume (Subtype.val ''
            {t : PParabolic.FunctionSpaces.Evolution.Time b T |
              t.val = (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK j).val}) ≤
            volume {(PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK j).val} :=
          measure_mono (by
            rintro x ⟨t, ht, rfl⟩
            exact ht)
        _ = 0 := Real.volume_singleton
    · exact bot_le
  have hknots : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ∀ j : Fin (K + 1),
        t.val ≠ (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK j).val :=
    (MeasureTheory.ae_all_iff).2 havoid
  filter_upwards [hknots] with t ht
  let k := PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hK t
  have hcell := PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_mem hbt hK t
  have hl : (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc).val < t.val :=
    hcell.1
  have hr : t.val < (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ).val :=
    lt_of_le_of_ne hcell.2 (ht k.succ)
  have hderiv := PParabolic.FunctionSpaces.Evolution.hasDerivAt_affineProfile_of_mem_cell hbt hK q k hl hr
  simpa [PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile_apply, k] using hderiv

end PParabolic.FunctionSpaces.Evolution
end
end
