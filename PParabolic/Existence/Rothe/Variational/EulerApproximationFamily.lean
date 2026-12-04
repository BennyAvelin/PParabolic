/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Variational.AffineStepGap
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution


/-! A single actual Euler approximation family for arbitrary original H data.
All witnesses, bounds, derivatives and gaps below concern the same arrays.
The reaction uses Hbar and the gradient uses Vbar. J(Vhat) = Uhat and
J(Vbar) = Hbar; these are different finite profiles. This result does not
assert a limiting evolution or compactness. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal
namespace Wiener.Evolution

variable {n : ℕ} (hn : 2 ≤ n) {D : Set (PParabolic.Space n)}
  (ho : IsOpen D) (hb : Bornology.IsBounded D) (p : PParabolic.Exponent)
  (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)

/-- For the original source data, this theorem constructs an Euler family with
constants chosen before all mesh indices. The initial V energy is bounded after
multiplication by the actual mesh; the all-test equations, derivative, and
mismatches are conclusions. -/
theorem _root_.PParabolic.Existence.Internal.Evolution.exists_euler_approximation_family
    (hDboundary : PParabolic.Analysis.HasLipschitzBoundary D) (b T : ℝ) (hbt : b < T)
    (q₀ : PParabolic.FunctionSpaces.ValueLp D) (M : ℝ) (g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ)
    (hg : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T M g) :
    ∃ C₁ C Cδ Binit : ℝ, 0 ≤ C₁ ∧ 0 ≤ C ∧ 0 ≤ Cδ ∧ 0 ≤ Binit ∧
    ∃ (v₀ : ℕ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
      (u : (j : ℕ) → Fin ((j + 1) + 1) → PParabolic.FunctionSpaces.ValueLp D)
      (w : (j : ℕ) → Fin (j + 1) → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
      (d : (j : ℕ) → Fin (j + 1) → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb),
    let h := fun j : ℕ => PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (j + 1)
    let E := (‖q₀‖ + 1) ^ 2 + C * (T - b) * |M| ^ p.conjugate
    let Bδ := Cδ * ((‖q₀‖ + 1) ^ 2 + (T - b) * |M| ^ p.conjugate)
    let Hbar := fun j => PParabolic.Existence.Internal.Evolution.eulerHStepProfile hbt (Nat.succ_pos j) (u j)
    let Vbar := fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos j) (w j)
    let dstep := fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos j) (d j)
    let Vknots := fun j => Fin.cases (v₀ j) (w j)
    let Vhat := fun j (t : PParabolic.FunctionSpaces.Evolution.Time b T) => PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt (Nat.succ_pos j) (Vknots j) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
    let Uhat := fun j => PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt (Nat.succ_pos j) (u j)
    let Hgap := fun j (t : PParabolic.FunctionSpaces.Evolution.Time b T) => Uhat j (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) - Hbar j t
    let Dgap := fun j (t : PParabolic.FunctionSpaces.Evolution.Time b T) =>
      PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (ho := ho) (hb := hb) hp (Hgap j t)
    (∀ j, 0 < h j) ∧ Tendsto h atTop (𝓝 0) ∧
    Tendsto (fun j => (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v₀ j)) hp)) atTop (𝓝 q₀) ∧
    Tendsto (fun j => h j * ‖v₀ j‖ ^ p.val) atTop (𝓝 0) ∧
    (∀ j, ‖(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v₀ j)) hp)‖ ≤ ‖q₀‖ + 1) ∧
    (∀ j, h j * ‖v₀ j‖ ^ p.val ≤ Binit) ∧
    (∀ j, PParabolic.Existence.Internal.IsFiniteDirichletEulerChain hn ho hb p hp (h j) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v₀ j)) hp))
      (PParabolic.Existence.Internal.Evolution.uniformCellReaction hbt (Nat.succ_pos j) g) (u j)) ∧
    (∀ j k, u j k.succ = (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w j k)) hp) ∧
      PParabolic.Existence.Internal.SatisfiesDirichletEulerEquation hn ho hb p hp (h j) (u j k.castSucc)
        (PParabolic.Existence.Internal.Evolution.uniformCellReaction hbt (Nat.succ_pos j) g k) (w j k)) ∧
    (∀ j k v, d j k v = (h j)⁻¹ * inner ℝ (u j k.succ - u j k.castSucc) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp))) ∧
    (∀ j k v, d j k v +
      (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((w j k).gradientLp x)) (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
      ∫ x, (∫ τ, g x τ (u j k.succ x) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt (Nat.succ_pos j) k.castSucc)
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt (Nat.succ_pos j) k.succ)) / h j * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) ∧
    (∀ j t, (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (Vbar j t)) hp) = Hbar j t) ∧
    (∀ j (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T),
      (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt (Nat.succ_pos j) (Vknots j) t)) hp) = Uhat j t) ∧
    (∀ j, Uhat j (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v₀ j)) hp)) ∧
    Tendsto (fun j => Uhat j (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) atTop (𝓝 q₀) ∧
    (∀ j, PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp (Uhat j) (dstep j)) ∧
    (∀ j (r : ℝ≥0∞), MemLp (Hbar j) r (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      MemLp (Vbar j) r (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧ MemLp (dstep j) r (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      MemLp (Vhat j) r (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => Uhat j (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) r (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      MemLp (Hgap j) r (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧ MemLp (Dgap j) r (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) ∧
    (∀ j t, ‖dstep j t‖ ≤ ‖Vbar j t‖ ^ (p.val - 1) + C₁ * |M|) ∧
    (∀ j k, ‖u j k‖ ^ 2 ≤ E) ∧
    (∀ j t, ‖Hbar j t‖ ^ 2 ≤ E) ∧
    (∀ j (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T), ‖Uhat j t‖ ^ 2 ≤ E) ∧
    (∀ j, (∑ k : Fin (j + 1), ‖u j k.succ - u j k.castSucc‖ ^ 2) ≤ E) ∧
    (∀ j, (∫ t, ‖Vbar j t‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ E) ∧
    (∀ j, (∫ t, ‖dstep j t‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ Bδ) ∧
    (∀ j, (∫ t, ‖Vhat j t‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
      (2 : ℝ) ^ (p.val - 1) * (Binit + 2 * E)) ∧
    (∀ j t, ‖Hgap j t‖ ≤
      ‖u j (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt (Nat.succ_pos j) t).succ -
        u j (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt (Nat.succ_pos j) t).castSucc‖) ∧
    (∀ j t, Dgap j t =
      (-(1 - (t.val - (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt (Nat.succ_pos j)
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt (Nat.succ_pos j) t).castSucc).val) / h j) * h j) • dstep j t) ∧
    (∀ j, (∫ t, ‖Hgap j t‖ ^ 2 ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
      h j * ∑ k : Fin (j + 1), ‖u j k.succ - u j k.castSucc‖ ^ 2) ∧
    (∀ j, (∫ t, ‖Hgap j t‖ ^ 2 ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ h j * E) ∧
    Tendsto (fun j => ∫ t, ‖Hgap j t‖ ^ 2 ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) atTop (𝓝 0) ∧
    (∀ j, (∫ t, ‖Dgap j t‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
      (h j) ^ p.conjugate * ∫ t, ‖dstep j t‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
    (∀ j, (∫ t, ‖Dgap j t‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ (h j) ^ p.conjugate * Bδ) ∧
    Tendsto (fun j => ∫ t, ‖Dgap j t‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) atTop (𝓝 0) := by
  classical
  obtain ⟨C₁, C, Cδ, hC₁, hC, hCδ, hprod⟩ :=
    PParabolic.Existence.Internal.Evolution.exists_uniform_euler_power_estimate_constants hn ho hb p
  have hh := PParabolic.Existence.Internal.Evolution.tendsto_uniformStep_succ b T
  obtain ⟨v₀, hlim, hrate, hbound⟩ :=
    PParabolic.FunctionSpaces.Internal.DirichletSpace.exists_initial_euler_approximation hn ho hb p hp q₀ hh
  obtain ⟨Binit, hBinit, hinit⟩ := PParabolic.Existence.Internal.Evolution.exists_nonneg_bound_of_tendsto_zero hrate
  have hchains (j : ℕ) := hprod hp hDboundary b T hbt ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v₀ j)) hp)) M g hg
    (j + 1) (Nat.succ_pos j)
  choose u w d hu hw hd hnorm hH hJ hV hD using hchains
  let E := (‖q₀‖ + 1) ^ 2 + C * (T - b) * |M| ^ p.conjugate
  let Bδ := Cδ * ((‖q₀‖ + 1) ^ 2 + (T - b) * |M| ^ p.conjugate)
  have hE : 0 ≤ E := add_nonneg (sq_nonneg _)
    (mul_nonneg (mul_nonneg hC (sub_pos.mpr hbt).le) (Real.rpow_nonneg (abs_nonneg M) _))
  have hbudget (j : ℕ) : ‖(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v₀ j)) hp)‖ ^ 2 ≤ (‖q₀‖ + 1) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (hbound j)
  have henergy (j : ℕ) : ‖(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v₀ j)) hp)‖ ^ 2 +
      C * (T - b) * |M| ^ p.conjugate ≤ E := add_le_add (hbudget j) le_rfl
  have hknots (j : ℕ) (k : Fin ((j + 1) + 1)) : ‖u j k‖ ^ 2 ≤ E :=
    (hH j k).trans (henergy j)
  have hjump (j : ℕ) : (∑ k : Fin (j + 1), ‖u j k.succ - u j k.castSucc‖ ^ 2) ≤ E :=
    (hJ j).trans (henergy j)
  have hvsum (j : ℕ) : PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (j + 1) * ∑ k, ‖w j k‖ ^ p.val ≤ E :=
    (hV j).trans (henergy j)
  have hdsum (j : ℕ) : PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (j + 1) * ∑ k, ‖d j k‖ ^ p.conjugate ≤ Bδ :=
    (hD j).trans (mul_le_mul_of_nonneg_left (add_le_add (hbudget j) le_rfl) hCδ)
  have hdi (j : ℕ) : (∫ t, ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos j) (d j) t‖ ^ p.conjugate
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ Bδ := by
    rw [PParabolic.FunctionSpaces.Internal.Evolution.integral_norm_rpow_uniformStepProfile]
    exact hdsum j
  have hslopes (j : ℕ) := PParabolic.Existence.Internal.Evolution.affineDualSlopes_eq_of_action hn p ho hb hp (u j) (d j) (hd j)
  have hzero (j : ℕ) : PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt (Nat.succ_pos j) (u j) (PParabolic.FunctionSpaces.Evolution.initialTime hbt) =
      (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v₀ j)) hp) := (PParabolic.FunctionSpaces.Internal.Evolution.affinePath_initial _ _ _).trans (hu j).1
  have hgap (j : ℕ) :
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, ‖PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt (Nat.succ_pos j) (u j) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) -
        PParabolic.Existence.Internal.Evolution.eulerHStepProfile hbt (Nat.succ_pos j) (u j) t‖ ^ 2 ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (j + 1) * E :=
    (PParabolic.Existence.Internal.Evolution.integral_sq_affineProfile_sub_step_le hbt (Nat.succ_pos j) (u j)).trans
      (mul_le_mul_of_nonneg_left (hjump j) (PParabolic.Existence.Internal.Evolution.uniformStep_succ_pos hbt j).le)
  have hdgap (j : ℕ) :
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, ‖PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (ho := ho) (hb := hb) hp
        (PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt (Nat.succ_pos j) (u j) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) -
          PParabolic.Existence.Internal.Evolution.eulerHStepProfile hbt (Nat.succ_pos j) (u j) t)‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (j + 1)) ^ p.conjugate * Bδ :=
    (PParabolic.Existence.Internal.Evolution.integral_rpow_hToDual_gap_le_of_action hbt (Nat.succ_pos j) hn p ho hb hp (u j) (d j) (hd j)).trans
      (mul_le_mul_of_nonneg_left (hdi j) (Real.rpow_nonneg (PParabolic.Existence.Internal.Evolution.uniformStep_succ_pos hbt j).le _))
  refine ⟨C₁, C, Cδ, Binit, hC₁, hC, hCδ, hBinit, v₀, u, w, d, ?_⟩
  dsimp only
  refine ⟨PParabolic.Existence.Internal.Evolution.uniformStep_succ_pos hbt, hh, hlim, hrate, hbound, hinit, hu, hw, hd, ?_, ?_, ?_,
    hzero, ?_, ?_, ?_, ?_, hknots, ?_, ?_, hjump, ?_, hdi, ?_, ?_, ?_, ?_, hgap, ?_, ?_, hdgap, ?_⟩
  · intro j k v
    rw [hd]
    have he := (hw j k).2 v
    rw [← (hw j k).1] at he
    simpa only [PParabolic.Existence.Internal.Evolution.uniformCellReaction_eq] using he
  · intro j t
    exact ((hw j (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt (Nat.succ_pos j) t)).1).symm
  · intro j t
    exact PParabolic.Existence.Internal.Evolution.map_affineProfile_euler_knots hn p ho hb hp hbt (Nat.succ_pos j)
      (v₀ j) (w j) (u j) (hu j).1 (fun k => (hw j k).1) t
  · simpa only [hzero] using hlim
  · intro j
    exact PParabolic.Existence.Internal.Evolution.hasDistributionalTimeDerivative_of_euler_action hn p ho hb hp hbt
      (Nat.succ_pos j) (u j) (d j) (hd j)
  · intro j r
    exact PParabolic.Existence.Internal.Evolution.memLp_euler_profiles hbt (Nat.succ_pos j) hn p ho hb hp (v₀ j) (u j) (w j) (d j) r
  · intro j t
    exact hnorm j (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt (Nat.succ_pos j) t)
  · intro j t
    exact hknots j (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt (Nat.succ_pos j) t).succ
  · intro j t
    exact PParabolic.Existence.Internal.Evolution.sq_norm_affineProfile_le hbt (Nat.succ_pos j) (u j) hE (hknots j) t
  · intro j
    rw [PParabolic.FunctionSpaces.Internal.Evolution.integral_norm_rpow_uniformStepProfile]
    exact hvsum j
  · intro j
    exact PParabolic.Existence.Internal.Evolution.integral_rpow_affine_euler_knots_le hn p ho hb hbt (Nat.succ_pos j)
      (v₀ j) (w j) (hinit j) (hvsum j)
  · intro j t
    exact PParabolic.Existence.Internal.Evolution.norm_affineProfile_sub_step_le hbt (Nat.succ_pos j) (u j) t
  · intro j t
    have he := PParabolic.Existence.Internal.Evolution.hToDual_affinePath_sub_step_eq hbt (Nat.succ_pos j) hn p ho hb hp (u j) t
    rw [PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative, hslopes] at he
    exact he
  · intro j
    exact PParabolic.Existence.Internal.Evolution.integral_sq_affineProfile_sub_step_le hbt (Nat.succ_pos j) (u j)
  · apply squeeze_zero (fun j => integral_nonneg fun t => sq_nonneg _) hgap
    simpa only [zero_mul] using hh.mul_const E
  · intro j
    exact PParabolic.Existence.Internal.Evolution.integral_rpow_hToDual_gap_le_of_action hbt (Nat.succ_pos j) hn p ho hb hp (u j) (d j) (hd j)
  · apply squeeze_zero (fun j => integral_nonneg fun t => Real.rpow_nonneg (norm_nonneg _) _) hdgap
    have hc : 0 < p.conjugate := (Real.HolderConjugate.conjExponent p.one_lt).symm.pos
    simpa only [Real.zero_rpow hc.ne', zero_mul] using
      (hh.rpow_const (Or.inr hc.le)).mul_const Bδ

end Wiener.Evolution
end
