/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- The bounded observation argument uses the terminal test for arbitrary
positive mesh counts. -/
module

public import PParabolic.FunctionSpaces.TimeDependent.InitialTraceLimit
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
import Mathlib.Analysis.InnerProductSpace.Dual
public import PParabolic.Existence.Rothe.Variational.GelfandEulerEstimate
public import PParabolic.Equation.Evolution.CellReaction
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution


/-! Terminal weak H convergence and the squared-norm lower bound for finite
affine paths with the stated strong and weak limits. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff ENNReal
namespace Wiener.Evolution
variable {b T : ℝ}

/-- The literal smooth terminal test, zero at b and one at T. -/
def _root_.PParabolic.Existence.Internal.Evolution.terminalTraceTest (b T x : ℝ) : ℝ := (x - b) / (T - b)

theorem _root_.PParabolic.Existence.Internal.Evolution.contDiff_terminalTraceTest (b T : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (PParabolic.Existence.Internal.Evolution.terminalTraceTest b T) :=
  (contDiff_id.sub contDiff_const).div_const _

@[simp] theorem _root_.PParabolic.Existence.Internal.Evolution.terminalTraceTest_initial (b T : ℝ) : PParabolic.Existence.Internal.Evolution.terminalTraceTest b T b = 0 := by
  simp only [PParabolic.Existence.Internal.Evolution.terminalTraceTest, sub_self, zero_div]

@[simp] theorem _root_.PParabolic.Existence.Internal.Evolution.terminalTraceTest_terminal (hbt : b < T) : PParabolic.Existence.Internal.Evolution.terminalTraceTest b T T = 1 :=
  div_self (sub_pos.mpr hbt).ne'

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D}

/-- Every actual V observation of the terminal H knot converges, without an
initial-trace convergence hypothesis and without any restriction on meshcounts. -/
private theorem tendsto_inner_terminal_toValueLp_of_affine_limits
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    (N : ℕ → ℕ) (hN : ∀ j, 0 < N j)
    (q : (j : ℕ) → Fin (N j + 1) → PParabolic.FunctionSpaces.ValueLp D)
    (U : PParabolic.FunctionSpaces.Evolution.HPath D b T) {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hweak : PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp U d)
    (hstrong : Tendsto (fun j => PParabolic.FunctionSpaces.Internal.Evolution.closedPathTimeLp p (PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt (hN j) (q j)))
      atTop (𝓝 (PParabolic.FunctionSpaces.Internal.Evolution.closedPathTimeLp p U)))
    (hdual : ∀ L : Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) →L[ℝ] ℝ,
      Tendsto (fun j => L (PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivativeTimeLp hp hbt (hN j) (q j)))
        atTop (𝓝 (L (hd.toLp d))))
    (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    Tendsto (fun j => inner ℝ (q j (Fin.last (N j))) (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v))
      atTop (𝓝 (inner ℝ (U (PParabolic.FunctionSpaces.Evolution.terminalTime hbt)) (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v))) := by
  let φ := PParabolic.Existence.Internal.Evolution.terminalTraceTest b T
  have hφ : ContDiff ℝ (⊤ : ℕ∞) φ := PParabolic.Existence.Internal.Evolution.contDiff_terminalTraceTest b T
  let L : PParabolic.FunctionSpaces.ValueLp D →L[ℝ] ℝ := (innerSL ℝ).flip (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v)
  let A : PParabolic.FunctionSpaces.Evolution.HPath D b T → ℝ := fun W =>
    ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior W t) (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) *
      deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T
  let B : (PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) → ℝ := fun e =>
    ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, e t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T
  have hA (W : PParabolic.FunctionSpaces.Evolution.HPath D b T) :
      PParabolic.FunctionSpaces.Internal.Evolution.timeLpTestFunctional p L (deriv φ) (hφ.continuous_deriv (by simp))
        (PParabolic.FunctionSpaces.Internal.Evolution.closedPathTimeLp p W) = A W := by
    rw [PParabolic.FunctionSpaces.Internal.Evolution.timeLpTestFunctional_apply]
    apply integral_congr_ae
    filter_upwards [PParabolic.FunctionSpaces.Internal.Evolution.closedPathTimeLp_coeFn p W] with t ht
    rw [ht]
    rfl
  have hB (j : ℕ) :
      PParabolic.FunctionSpaces.Internal.Evolution.timeLpTestFunctional p.dual (ContinuousLinearMap.apply ℝ ℝ v) φ hφ.continuous
        (PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivativeTimeLp hp hbt (hN j) (q j)) =
      B (PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative hn p ho hb hp hbt (hN j) (q j)) := by
    rw [PParabolic.FunctionSpaces.Internal.Evolution.timeLpTestFunctional_apply]
    apply integral_congr_ae
    filter_upwards [PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivativeTimeLp_coeFn hp hbt (hN j) (q j)]
      with t ht
    rw [ht]
    rfl
  have hAU : Tendsto (fun j => A (PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt (hN j) (q j)))
      atTop (𝓝 (A U)) := by
    rw [← hA U]
    exact (((PParabolic.FunctionSpaces.Internal.Evolution.timeLpTestFunctional (b := b) (T := T) p L (deriv φ)
      (hφ.continuous_deriv (by simp))).continuous.tendsto (PParabolic.FunctionSpaces.Internal.Evolution.closedPathTimeLp p U)).comp
        hstrong).congr (fun j => hA _)
  have hBU := hdual (PParabolic.FunctionSpaces.Internal.Evolution.timeLpTestFunctional (b := b) (T := T) p.dual
    (ContinuousLinearMap.apply ℝ ℝ v) φ hφ.continuous)
  rw [PParabolic.FunctionSpaces.Internal.Evolution.timeLpTestFunctional_toLp] at hBU
  simp only [hB] at hBU
  have hfinite (j : ℕ) :
      A (PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt (hN j) (q j)) +
        B (PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative hn p ho hb hp hbt (hN j) (q j)) =
      L (q j (Fin.last (N j))) := by
    have he := PParabolic.FunctionSpaces.Internal.Evolution.integral_inner_affinePath_mul_deriv_boundary hn p ho hb hp hbt
      (hN j) (q j) v φ hφ
    simp only [φ, PParabolic.Existence.Internal.Evolution.terminalTraceTest_terminal hbt, PParabolic.Existence.Internal.Evolution.terminalTraceTest_initial, mul_zero,
      mul_one, sub_zero] at he
    change A (PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt (hN j) (q j)) =
      L (q j (Fin.last (N j))) - B (PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative hn p ho hb hp hbt
        (hN j) (q j)) at he
    linarith only [he]
  have he := PParabolic.FunctionSpaces.Internal.Evolution.integral_inner_HPath_mul_deriv_boundary hp hbt U
    (hd.integrable p.dual.q_one_lt.le) hweak v hφ
  simp only [φ, PParabolic.Existence.Internal.Evolution.terminalTraceTest_terminal hbt, PParabolic.Existence.Internal.Evolution.terminalTraceTest_initial, mul_zero,
    mul_one, sub_zero] at he
  change A U = L (U (PParabolic.FunctionSpaces.Evolution.terminalTime hbt)) - B d at he
  have hsum : A U + B d = L (U (PParabolic.FunctionSpaces.Evolution.terminalTime hbt)) := by linarith only [he]
  change Tendsto (fun j => L (q j (Fin.last (N j)))) atTop (𝓝 (L (U (PParabolic.FunctionSpaces.Evolution.terminalTime hbt))))
  rw [← hsum]
  exact (hAU.add hBU).congr (fun j => hfinite j)

/-- A uniformly bounded Hilbert sequence converging on a dense family of inner
observations converges on every H observation. Density is used quantitatively. -/
private theorem tendsto_inner_of_dense_range
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (J : F → E) (hJ : DenseRange J) (x : ℕ → E) (y : E) (C : ℝ)
    (hC : ∀ j, ‖x j‖ ≤ C)
    (h : ∀ v, Tendsto (fun j => inner ℝ (x j) (J v)) atTop (𝓝 (inner ℝ y (J v))))
    (w : E) : Tendsto (fun j => inner ℝ (x j) w) atTop (𝓝 (inner ℝ y w)) := by
  have hC0 : 0 ≤ C := (norm_nonneg (x 0)).trans (hC 0)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let B := C + ‖y‖ + 1
  have hB : 0 < B := by dsimp [B]; positivity
  obtain ⟨v, hv⟩ := hJ.exists_dist_lt w (div_pos hε (mul_pos (by norm_num : (0 : ℝ) < 2) hB))
  rw [dist_eq_norm] at hv
  have he := (Metric.tendsto_nhds.mp (h v)) (ε / 2) (half_pos hε)
  filter_upwards [he] with j hj
  rw [Real.dist_eq] at hj ⊢
  have hx := norm_inner_le_norm (𝕜 := ℝ) (x j) (w - J v)
  have hy := norm_inner_le_norm (𝕜 := ℝ) y (w - J v)
  rw [Real.norm_eq_abs] at hx hy
  have hc : |inner ℝ (x j) (w - J v)| ≤ C * ‖w - J v‖ :=
    hx.trans (mul_le_mul_of_nonneg_right (hC j) (norm_nonneg _))
  have heq : inner ℝ (x j) w - inner ℝ y w =
      inner ℝ (x j) (w - J v) + (inner ℝ (x j) (J v) - inner ℝ y (J v)) -
        inner ℝ y (w - J v) := by
    rw [inner_sub_right, inner_sub_right]
    ring
  have hsmall : (C + ‖y‖) * ‖w - J v‖ < ε / 2 := by
    have hb := (mul_lt_mul_of_pos_left hv hB)
    have hid : B * (ε / (2 * B)) = ε / 2 := by field_simp
    rw [hid] at hb
    have hle : (C + ‖y‖) * ‖w - J v‖ ≤ B * ‖w - J v‖ :=
      mul_le_mul_of_nonneg_right (by dsimp [B]; linarith only []) (norm_nonneg _)
    exact hle.trans_lt hb
  rw [heq]
  have hab : |inner ℝ (x j) (w - J v) +
      (inner ℝ (x j) (J v) - inner ℝ y (J v)) - inner ℝ y (w - J v)| ≤
      |inner ℝ (x j) (w - J v)| + |inner ℝ (x j) (J v) - inner ℝ y (J v)| +
        |inner ℝ y (w - J v)| :=
    (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  rw [add_mul] at hsmall
  linarith only [hab, hc, hy, hj, hsmall]

/-- The Hilbert squared norm is lower semicontinuous along actual inner-test
convergence, in the exact eventual epsilon form needed by discrete energy. -/
private theorem eventually_norm_sq_le_of_inner_tendsto
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : ℕ → E) (y : E)
    (h : ∀ w, Tendsto (fun j => inner ℝ (x j) w) atTop (𝓝 (inner ℝ y w)))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ j in atTop, ‖y‖ ^ 2 ≤ ‖x j‖ ^ 2 + ε := by
  have he := (h y).eventually (lt_mem_nhds (show inner ℝ y y - ε / 2 < inner ℝ y y by
    linarith only [hε]))
  filter_upwards [he] with j hj
  rw [real_inner_self_eq_norm_sq] at hj
  have hn := sq_nonneg ‖x j - y‖
  rw [norm_sub_sq_real] at hn
  linarith only [hj, hn]

/-- Assuming strong affine-path convergence (`hstrong`), weak convergence of the
canonical derivatives (`hdual`), the distributional derivative data (`hd`,
`hweak`), and a uniform terminal H bound (`hC`), the terminal values converge
weakly and satisfy the squared-norm lower bound. -/
theorem _root_.PParabolic.Existence.Internal.Evolution.terminal_weak_and_norm_sq_le_of_affine_limits
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    (N : ℕ → ℕ) (hN : ∀ j, 0 < N j)
    (q : (j : ℕ) → Fin (N j + 1) → PParabolic.FunctionSpaces.ValueLp D)
    (U : PParabolic.FunctionSpaces.Evolution.HPath D b T) {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hweak : PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp U d)
    (hstrong : Tendsto (fun j => PParabolic.FunctionSpaces.Internal.Evolution.closedPathTimeLp p (PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt (hN j) (q j)))
      atTop (𝓝 (PParabolic.FunctionSpaces.Internal.Evolution.closedPathTimeLp p U)))
    (hdual : ∀ L : Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) →L[ℝ] ℝ,
      Tendsto (fun j => L (PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivativeTimeLp hp hbt (hN j) (q j)))
        atTop (𝓝 (L (hd.toLp d))))
    (C : ℝ) (hC : ∀ j, ‖q j (Fin.last (N j))‖ ≤ C) :
    (∀ L : PParabolic.FunctionSpaces.ValueLp D →L[ℝ] ℝ,
      Tendsto (fun j => L (q j (Fin.last (N j)))) atTop (𝓝 (L (U (PParabolic.FunctionSpaces.Evolution.terminalTime hbt))))) ∧
    Tendsto (fun j => toWeakSpace ℝ (PParabolic.FunctionSpaces.ValueLp D) (q j (Fin.last (N j)))) atTop
      (𝓝 (toWeakSpace ℝ (PParabolic.FunctionSpaces.ValueLp D) (U (PParabolic.FunctionSpaces.Evolution.terminalTime hbt)))) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      ‖U (PParabolic.FunctionSpaces.Evolution.terminalTime hbt)‖ ^ 2 ≤ ‖q j (Fin.last (N j))‖ ^ 2 + ε := by
  have hv := Wiener.Evolution.tendsto_inner_terminal_toValueLp_of_affine_limits hp hbt N hN q U hd
    hweak hstrong hdual
  have hw := Wiener.Evolution.tendsto_inner_of_dense_range
    (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap (hn := hn) (ho := ho) (hb := hb) hp)
    (PParabolic.FunctionSpaces.DirichletSpace.denseRange_toValueContinuousLinearMap hp)
    (fun j => q j (Fin.last (N j))) (U (PParabolic.FunctionSpaces.Evolution.terminalTime hbt)) C hC hv
  have hL (L : PParabolic.FunctionSpaces.ValueLp D →L[ℝ] ℝ) :
      Tendsto (fun j => L (q j (Fin.last (N j)))) atTop (𝓝 (L (U (PParabolic.FunctionSpaces.Evolution.terminalTime hbt)))) := by
    have hr (z : PParabolic.FunctionSpaces.ValueLp D) :
        inner ℝ z ((InnerProductSpace.toDual ℝ (PParabolic.FunctionSpaces.ValueLp D)).symm L) = L z :=
      (real_inner_comm _ _).trans InnerProductSpace.toDual_symm_apply
    simpa only [hr] using hw ((InnerProductSpace.toDual ℝ (PParabolic.FunctionSpaces.ValueLp D)).symm L)
  refine ⟨hL, ?_, fun ε hε => Wiener.Evolution.eventually_norm_sq_le_of_inner_tendsto _ _ hw hε⟩
  change Tendsto (fun j => q j (Fin.last (N j))) atTop (@nhds (PParabolic.FunctionSpaces.ValueLp D)
    (TopologicalSpace.induced (fun z : PParabolic.FunctionSpaces.ValueLp D => fun L : PParabolic.FunctionSpaces.ValueLp D →L[ℝ] ℝ => L z)
      inferInstance) (U (PParabolic.FunctionSpaces.Evolution.terminalTime hbt)))
  rw [nhds_induced, tendsto_comap_iff]
  exact tendsto_pi_nhds.mpr hL

end Wiener.Evolution
end
