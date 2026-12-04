/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/-
The conclusions use the original Euler arrays and physical fields.
-/
module

public import PParabolic.Existence.Rothe.Variational.EulerCompactLimits
public import PParabolic.FunctionSpaces.TimeDependent.DistributionalWeakLimit
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution


/-! Weak derivative limits and the energy limit for the original Euler data.
The derivative integral budget bounds the corresponding Bochner Lp classes.
This file does not extract the derivative subsequence. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Wiener Wiener.Evolution
open scoped ENNReal Topology BigOperators
namespace Wiener.Evolution
variable {b T : ℝ}

/-- A raw original-space integral budget bounds its genuine Bochner class,
for any real Banach target, without a finite-dimensional hypothesis. -/
theorem _root_.PParabolic.Existence.Internal.Evolution.norm_toLp_le_of_integral_norm_rpow_bound
    {X : Type*} [NormedAddCommGroup X] (r : PParabolic.Exponent)
    {f : PParabolic.FunctionSpaces.Evolution.Time b T → X} (hf : MemLp f r.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) (B : ℝ)
    (hbudget : (∫ t, ‖f t‖ ^ r.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ B) :
    ‖hf.toLp f‖ ≤ B ^ r.val⁻¹ := by
  have hpower : ‖hf.toLp f‖ ^ r.val = ∫ t, ‖f t‖ ^ r.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
    rw [PParabolic.Analysis.Internal.lp_norm_rpow_integral r]
    exact integral_congr_ae (hf.coeFn_toLp.fun_comp (fun x => ‖x‖ ^ r.val))
  have hB : 0 ≤ B := (Real.rpow_nonneg (norm_nonneg _) _).trans
    (hpower.trans_le hbudget)
  apply (Real.rpow_le_rpow_iff (norm_nonneg _) (Real.rpow_nonneg hB _) r.pos).mp
  rw [Real.rpow_inv_rpow hB r.pos.ne', hpower]
  exact hbudget

variable {n : ℕ} (hn : 2 ≤ n) {D : Set (PParabolic.Space n)}
  (ho : IsOpen D) (hb : Bornology.IsBounded D) (p : PParabolic.Exponent)
  (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)

/-- Given original H data, this theorem constructs common Euler limits and a
uniform norm bound for their derivative classes. No derivative limit, raw energy,
trace, or limiting distributional identity is assumed. -/
private theorem exists_euler_common_limits_with_dual_bound
    (hDboundary : PParabolic.Analysis.HasLipschitzBoundary D) (b T : ℝ) (hbt : b < T)
    (q₀ : PParabolic.FunctionSpaces.ValueLp D) (M : ℝ) (g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ)
    (hg : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T M g) :
    ∃ C₁ C Cδ Binit : ℝ, 0 ≤ C₁ ∧ 0 ≤ C ∧ 0 ≤ Cδ ∧ 0 ≤ Binit ∧
    ∃ (v₀ : ℕ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
      (u : (j : ℕ) → Fin ((j + 1) + 1) → PParabolic.FunctionSpaces.ValueLp D)
      (w : (j : ℕ) → Fin (j + 1) → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
      (d : (j : ℕ) → Fin (j + 1) → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb),
    (∃ hd : ∀ j, MemLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos j) (d j))
        p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
      ∀ j, ‖(hd j).toLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos j) (d j))‖ ≤
        (Cδ * ((‖q₀‖ + 1) ^ 2 + (T - b) * |M| ^ p.conjugate)) ^ p.conjugate⁻¹) ∧
    (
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
    Tendsto (fun j => ∫ t, ‖Dgap j t‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) atTop (𝓝 0)
    ) ∧
    ∃ A B K : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ K ∧
    let Vknots := fun j => Fin.cases (v₀ j) (w j)
    let Vhat := fun j (t : PParabolic.FunctionSpaces.Evolution.Time b T) => PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt (Nat.succ_pos j) (Vknots j) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
    let Uhat := fun j (t : PParabolic.FunctionSpaces.Evolution.Time b T) => PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt (Nat.succ_pos j) (u j) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
    let Ubar := fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos j) (fun k => u j k.succ)
    let UhatLp := fun j => (PParabolic.Existence.Internal.Evolution.memLp_affineProfile hbt (Nat.succ_pos j) (u j) p.q).toLp (Uhat j)
    let UbarLp := fun j => (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hbt (Nat.succ_pos j)
      (fun k => u j k.succ) p.q).toLp (Ubar j)
    Tendsto (fun j => (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v₀ j)) hp)) atTop (𝓝 q₀) ∧
    Tendsto (fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (j + 1) * ‖v₀ j‖ ^ p.val) atTop (𝓝 0) ∧
    (∀ j, PParabolic.Existence.Internal.IsFiniteDirichletEulerChain hn ho hb p hp (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (j + 1))
      ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v₀ j)) hp)) (PParabolic.Existence.Internal.Evolution.uniformCellReaction hbt (Nat.succ_pos j) g) (u j)) ∧
    (∀ j k, u j k.succ = (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w j k)) hp) ∧
      PParabolic.Existence.Internal.SatisfiesDirichletEulerEquation hn ho hb p hp (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (j + 1)) (u j k.castSucc)
        (PParabolic.Existence.Internal.Evolution.uniformCellReaction hbt (Nat.succ_pos j) g k) (w j k)) ∧
    (∀ j k v, d j k v = (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (j + 1))⁻¹ *
      inner ℝ (u j k.succ - u j k.castSucc) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp))) ∧
    (∀ j, PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative hn p ho hb hp hbt (Nat.succ_pos j) (u j) =
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos j) (d j)) ∧
    (∀ j, PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp
      (PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt (Nat.succ_pos j) (u j))
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos j) (d j))) ∧
    (∀ j t, (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (Vhat j t)) hp) = Uhat j t) ∧
    (∀ j, (∫ t, ‖Vhat j t‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ A) ∧
    (∀ j, (∫ t, ‖PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative hn p ho hb hp hbt (Nat.succ_pos j) (u j) t‖ ^
      p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ B) ∧
    (∀ j t, ‖Uhat j t‖ ≤ K) ∧
    TotallyBounded (range UhatLp) ∧
    (∀ r : ℝ, 1 ≤ r → Tendsto (fun j => eLpNorm (fun t => Uhat j t - Ubar j t)
      (ENNReal.ofReal r) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) atTop (𝓝 0)) ∧
    ∃ U : Lp (PParabolic.FunctionSpaces.ValueLp D) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T), ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Tendsto (UhatLp ∘ φ) atTop (𝓝 U) ∧
      Tendsto (UbarLp ∘ φ) atTop (𝓝 U) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ‖U t‖ ≤ K) ∧
      ∃ z : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap hp).compLpL p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) z = U ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (z t)) hp) = U t) ∧
        (∀ L : StrongDual ℝ (Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)),
          Tendsto (fun j => L ((PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hbt (Nat.succ_pos (φ j))
            (w (φ j)) p.q).toLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos (φ j)) (w (φ j)))))
            atTop (𝓝 (L z))) ∧
        ∃ hU2 : MemLp (fun t => U t) 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
          Tendsto (fun j => (PParabolic.Existence.Internal.Evolution.memLp_affineProfile hbt (Nat.succ_pos (φ j)) (u (φ j)) 2).toLp
            (Uhat (φ j))) atTop (𝓝 (hU2.toLp (fun t => U t))) ∧
          Tendsto (fun j => (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hbt (Nat.succ_pos (φ j))
            (fun k => u (φ j) k.succ) 2).toLp (Ubar (φ j)))
            atTop (𝓝 (hU2.toLp (fun t => U t))) ∧
          ∃ G : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) →ₗᵢ[ℝ]
              Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T),
            (∀ v, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
              G v (x, t) = (v t).gradientLp x) ∧
            (∀ j, G ((PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hbt (Nat.succ_pos j) (w j) p.q).toLp
                (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos j) (w j))) =
              (PParabolic.Existence.Internal.Evolution.memLp_dirichletGradientStepProductProfile hbt (Nat.succ_pos j) (w j)).toLp
                (PParabolic.Existence.Internal.Evolution.dirichletGradientStepProductProfile hbt (Nat.succ_pos j) (w j))) ∧
            (∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)),
              Tendsto (fun j => L
                ((PParabolic.Existence.Internal.Evolution.memLp_dirichletGradientStepProductProfile hbt (Nat.succ_pos (φ j)) (w (φ j))).toLp
                  (PParabolic.Existence.Internal.Evolution.dirichletGradientStepProductProfile hbt (Nat.succ_pos (φ j)) (w (φ j)))))
                atTop (𝓝 (L (G z)))) ∧
            ∃ F : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T),
              (∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)),
                Tendsto (fun j => L
                  ((PParabolic.Existence.Internal.Evolution.memLp_dirichletFluxStepProductProfile hbt (Nat.succ_pos (φ j)) (w (φ j))).toLp
                    (PParabolic.Existence.Internal.Evolution.dirichletFluxStepProductProfile hbt (Nat.succ_pos (φ j)) (w (φ j)))))
                  atTop (𝓝 (L F))) ∧
              ∃ Ujoint : Lp ℝ 2 (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T),
                (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
                  Ujoint (x, t) = U t x) ∧
                (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
                  Ujoint (x, t) = (z t).scalarLp x) ∧
                Tendsto (fun j =>
                  (PParabolic.Existence.Internal.Evolution.memLp_eulerHStepProductProfile (hb := hb) hbt (Nat.succ_pos (φ j)) (u (φ j))).toLp
                    (PParabolic.Existence.Internal.Evolution.eulerHStepProductProfile hbt (Nat.succ_pos (φ j)) (u (φ j))))
                  atTop (𝓝 Ujoint) ∧
                ∃ hscalar : ∀ j, MemLp
                    (PParabolic.Existence.Internal.Evolution.dirichletScalarStepProductProfile hbt (Nat.succ_pos j) (w j))
                    2 (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T),
                  Tendsto (fun j => (hscalar (φ j)).toLp
                    (PParabolic.Existence.Internal.Evolution.dirichletScalarStepProductProfile hbt (Nat.succ_pos (φ j)) (w (φ j))))
                    atTop (𝓝 Ujoint) ∧
                  TendstoInMeasure (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)
                    (fun j => PParabolic.Existence.Internal.Evolution.dirichletScalarStepProductProfile hbt (Nat.succ_pos (φ j)) (w (φ j)))
                    atTop (fun y => Ujoint y) := by
  obtain ⟨C₁, C, Cδ, Binit, hC₁, hC, hCδ, hBinit, v₀, u, w, d, hfamily, hlimits⟩ :=
    PParabolic.Existence.Internal.Evolution.exists_euler_common_limits hn ho hb p hp hDboundary b T hbt q₀ M g hg
  have hfamilySaved := hfamily
  dsimp only at hfamily
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem,
    _, _, _, _, _, _, hbudget, _⟩ := hfamily
  have hd (j : ℕ) : MemLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos j) (d j))
      p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := (hmem j p.dual.q).2.2.1
  refine ⟨C₁, C, Cδ, Binit, hC₁, hC, hCδ, hBinit, v₀, u, w, d,
    ⟨hd, ?_⟩, hfamilySaved, hlimits⟩
  intro j
  exact PParabolic.Existence.Internal.Evolution.norm_toLp_le_of_integral_norm_rpow_bound p.dual (hd j) _ (hbudget j)

end Wiener.Evolution

namespace Wiener.Evolution
variable {b T : ℝ}
variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D}

/-- Assuming initial-value convergence `hinitial`, strong path convergence
`hstrong`, the distributional derivative identity `hweak`, and dual convergence
`hdual`, the limit path has initial value `q₀`. -/
private theorem initial_eq_of_affine_mesh_strong_weak_limits
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    (K : ℕ → ℕ) (hK : ∀ j, 0 < K j)
    (u : (j : ℕ) → Fin (K j + 1) → PParabolic.FunctionSpaces.ValueLp D) (q₀ : PParabolic.FunctionSpaces.ValueLp D)
    (U : PParabolic.FunctionSpaces.Evolution.HPath D b T) {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hweak : PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp U d)
    (hinitial : Tendsto (fun j => u j 0) atTop (𝓝 q₀))
    (hstrong : Tendsto (fun j => PParabolic.FunctionSpaces.Internal.Evolution.closedPathTimeLp p
      (PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt (hK j) (u j))) atTop (𝓝 (PParabolic.FunctionSpaces.Internal.Evolution.closedPathTimeLp p U)))
    (hdual : ∀ L : Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) →L[ℝ] ℝ,
      Tendsto (fun j => L (PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivativeTimeLp hp hbt
        (hK j) (u j))) atTop (𝓝 (L (hd.toLp d)))) :
    U (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = q₀ := by
  apply PParabolic.FunctionSpaces.DirichletSpace.hToDual_injective (hn := hn) (ho := ho) (hb := hb) hp
  apply ContinuousLinearMap.ext
  intro v
  let φ := PParabolic.FunctionSpaces.Internal.Evolution.initialTraceTest b T
  have hφ : ContDiff ℝ (⊤ : ℕ∞) φ := PParabolic.FunctionSpaces.Internal.Evolution.contDiff_initialTraceTest b T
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
        (PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivativeTimeLp hp hbt (hK j) (u j)) =
      B (PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative hn p ho hb hp hbt (hK j) (u j)) := by
    rw [PParabolic.FunctionSpaces.Internal.Evolution.timeLpTestFunctional_apply]
    apply integral_congr_ae
    filter_upwards [PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivativeTimeLp_coeFn hp hbt (hK j) (u j)]
      with t ht
    rw [ht]
    rfl
  have hAU : Tendsto (fun j => A (PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt (hK j) (u j)))
      atTop (𝓝 (A U)) := by
    rw [← hA U]
    exact (((PParabolic.FunctionSpaces.Internal.Evolution.timeLpTestFunctional (b := b) (T := T) p L (deriv φ)
      (hφ.continuous_deriv (by simp))).continuous.tendsto (PParabolic.FunctionSpaces.Internal.Evolution.closedPathTimeLp p U)).comp
        hstrong).congr (fun j => hA _)
  have hBU := hdual (PParabolic.FunctionSpaces.Internal.Evolution.timeLpTestFunctional (b := b) (T := T) p.dual
    (ContinuousLinearMap.apply ℝ ℝ v) φ hφ.continuous)
  rw [PParabolic.FunctionSpaces.Internal.Evolution.timeLpTestFunctional_toLp] at hBU
  simp only [hB] at hBU
  have hq := (L.continuous.tendsto q₀).comp hinitial
  have hfinite (j : ℕ) :
      A (PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt (hK j) (u j)) +
        B (PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative hn p ho hb hp hbt (hK j) (u j)) =
      -L (u j 0) := by
    have he := PParabolic.FunctionSpaces.Internal.Evolution.integral_inner_affinePath_mul_deriv_boundary hn p ho hb hp hbt
      (hK j) (u j) v φ hφ
    simp only [φ, PParabolic.FunctionSpaces.Internal.Evolution.initialTraceTest_terminal, PParabolic.FunctionSpaces.Internal.Evolution.initialTraceTest_initial hbt, mul_zero,
      mul_one, zero_sub] at he
    change A (PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt (hK j) (u j)) =
      -L (u j 0) - B (PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative hn p ho hb hp hbt
        (hK j) (u j)) at he
    linarith only [he]
  have hsum : A U + B d = -L q₀ := tendsto_nhds_unique (hAU.add hBU)
    (hq.neg.congr (fun j => (hfinite j).symm))
  have he := PParabolic.FunctionSpaces.Internal.Evolution.integral_inner_HPath_mul_deriv_boundary hp hbt U
    (hd.integrable p.dual.q_one_lt.le) hweak v hφ
  simp only [φ, PParabolic.FunctionSpaces.Internal.Evolution.initialTraceTest_terminal, PParabolic.FunctionSpaces.Internal.Evolution.initialTraceTest_initial hbt, mul_zero,
    mul_one, zero_sub] at he
  change A U = -L (U (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) - B d at he
  change L (U (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) = L q₀
  linarith only [hsum, he]

/-- Conditional final passage for the same arbitrary finite affine arrays.
The distribution identity and raw closed-H energy path are produced here;
only genuine strong/weak convergence and the shared bounded raw V limit are
inputs. Mesh counts can be the original strict common subsequence. -/
theorem _root_.PParabolic.Existence.Internal.Evolution.existsUnique_energy_path_of_affine_mesh_limits
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    (K : ℕ → ℕ) (hK : ∀ j, 0 < K j)
    (a : (j : ℕ) → Fin (K j + 1) → PParabolic.FunctionSpaces.ValueLp D) (q₀ : PParabolic.FunctionSpaces.ValueLp D)
    (U : Lp (PParabolic.FunctionSpaces.ValueLp D) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (z : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (d : Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hinitial : Tendsto (fun j => a j 0) atTop (𝓝 q₀))
    (hstrong : Tendsto (fun j => PParabolic.FunctionSpaces.Internal.Evolution.closedPathTimeLp p (PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt (hK j) (a j)))
      atTop (𝓝 U))
    (hdual : ∀ L : StrongDual ℝ (Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)),
      Tendsto (fun j => L (PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivativeTimeLp hp hbt (hK j) (a j)))
        atTop (𝓝 (L d)))
    (hshared : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (z t)) hp) = U t)
    (B : ℝ) (hbound : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ‖U t‖ ≤ B) :
    ∃! W : PParabolic.FunctionSpaces.Evolution.HPath D b T,
      (fun t => (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (z t)) hp)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T] W.interior ∧
      W (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = q₀ ∧ (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ‖W t‖ ≤ B) ∧
      Integrable (fun t => d t (z t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp W (fun t => d t) ∧
      ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
        (1/2 : ℝ) * ‖W t‖^2 - (1/2 : ℝ) * ‖W s‖^2 =
          ∫ τ, d τ (z τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  let us : ℕ → PParabolic.FunctionSpaces.Evolution.HPath D b T := fun j => PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt (hK j) (a j)
  let ds := fun j => PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative hn p ho hb hp hbt (hK j) (a j)
  have hu (j : ℕ) : MemLp (us j).interior p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    PParabolic.Existence.Internal.Evolution.memLp_affineProfile hbt (hK j) (a j) p.q
  have hd (j : ℕ) : MemLp (ds j) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    PParabolic.FunctionSpaces.Internal.Evolution.memLp_affineDualDerivative hn p ho hb hp hbt (hK j) (a j) p.dual.q
  have hf (j : ℕ) : PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp (us j) (ds j) :=
    PParabolic.FunctionSpaces.Internal.Evolution.hasDistributionalTimeDerivative_affinePath hn p ho hb hp hbt (hK j) (a j)
  obtain ⟨_, W, hW, huniq⟩ := PParabolic.FunctionSpaces.Internal.Evolution.existsUnique_energy_path_of_strong_weak_limits hp hbt
    us ds hu hd U d z hstrong hdual hf hshared B hbound
  have hclass : PParabolic.FunctionSpaces.Internal.Evolution.closedPathTimeLp p W = U := by
    apply Lp.ext
    filter_upwards [PParabolic.FunctionSpaces.Internal.Evolution.closedPathTimeLp_coeFn p W, hW.1, hshared] with t h1 h2 h3
    exact h1.trans (h2.symm.trans h3)
  have htrace : W (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = q₀ := by
    apply Wiener.Evolution.initial_eq_of_affine_mesh_strong_weak_limits hp hbt K hK a q₀ W
      (Lp.memLp d) hW.2.2.1 hinitial
    · rw [hclass]
      exact hstrong
    · simpa only [Lp.toLp_coeFn] using hdual
  have hbW : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ‖W t‖ ≤ B := by
    apply PParabolic.FunctionSpaces.Internal.Evolution.norm_closedPath_le_of_ae hbt W B
    filter_upwards [hW.1, hshared, hbound] with t h1 h2 h3
    change ‖W.interior t‖ ≤ B
    rw [← h1, h2]
    exact h3
  refine ⟨W, ⟨hW.1, htrace, hbW, hW.2.1, hW.2.2.1, hW.2.2.2⟩, ?_⟩
  intro V hV
  exact huniq V ⟨hV.1, hV.2.2.2⟩

end Wiener.Evolution
end
