/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Existence.Rothe.Variational.EulerDualDensityLimits
public import PParabolic.Existence.Rothe.Variational.EulerReactionLimit
public import PParabolic.Existence.Rothe.Variational.EulerEnergyLimits
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution


/-! The original-data derivative limit and continuous initial-H energy path for
the Euler family. The results include original-dual class identities, weak
derivative convergence, raw closed-time energy, common representatives, and the
linearized physical-flux PDE; this weak equation does not identify the physical
flux with the nonlinear p-flux.
-/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace Wiener.Evolution
variable {n : ℕ} {D : Set (PParabolic.Space n)}

/-- Original H data yield an Euler/reaction family with its original-dual weak
limit and continuous initial-H energy path. The weak equation uses the physical
flux without identifying it with the nonlinear p-flux. -/
theorem _root_.PParabolic.Existence.Internal.Evolution.exists_euler_common_linearized_limits
    (hn : 2 ≤ n) (ho : IsOpen D) (hb : Bornology.IsBounded D) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (hDboundary : PParabolic.Analysis.HasLipschitzBoundary D) (b T : ℝ) (hbt : b < T)
    (q₀ : PParabolic.FunctionSpaces.ValueLp D) (M : ℝ) (g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ)
    (hg : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T M g) :
    ∃ (AF : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) →L[ℝ]
        Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
      (AR : Lp ℝ p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) →L[ℝ]
        Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)),
      ‖AF‖ ≤ 1 ∧ ‖AR‖ ≤ PParabolic.FunctionSpaces.DirichletSpace.reactionDualConstant hn p ho hb ∧
    ∃ C₁ C Cδ Binit : ℝ, 0 ≤ C₁ ∧ 0 ≤ C ∧ 0 ≤ Cδ ∧ 0 ≤ Binit ∧
    ∃ (v₀ : ℕ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
      (u : (j : ℕ) → Fin ((j + 1) + 1) → PParabolic.FunctionSpaces.ValueLp D)
      (w : (j : ℕ) → Fin (j + 1) → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
      (d : (j : ℕ) → Fin (j + 1) → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb),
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
                    atTop (fun y => Ujoint y) ∧
                  AEStronglyMeasurable (fun y => g y.1 y.2 (Ujoint y)) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
                  (∀ q : ℝ≥0∞, MemLp (fun y => g y.1 y.2 (Ujoint y)) q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)) ∧
                  (∀ j q, MemLp (PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile hbt (Nat.succ_pos j) g (u j))
                    q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)) ∧
                  (∀ q : ℝ, 1 ≤ q → Tendsto (fun j => eLpNorm (fun y =>
                    PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile hbt (Nat.succ_pos (φ j)) g (u (φ j)) y -
                      g y.1 y.2 (Ujoint y)) (ENNReal.ofReal q) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)) atTop (𝓝 0)) ∧
                  (∀ r : PParabolic.Exponent, ∃ hR : MemLp (fun y => g y.1 y.2 (Ujoint y)) r.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T),
                    ∃ hRs : ∀ j, MemLp (PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile hbt (Nat.succ_pos j) g (u j))
                      r.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T),
                    Tendsto (fun j => (hRs (φ j)).toLp
                      (PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile hbt (Nat.succ_pos (φ j)) g (u (φ j))))
                      atTop (𝓝 (hR.toLp (fun y => g y.1 y.2 (Ujoint y))))) ∧
                  (∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, ∀ j,
                    PParabolic.Equation.Internal.Evolution.frozenTimeAverage hbt (Nat.succ_pos j) g
                      (PParabolic.Existence.Internal.Evolution.dirichletScalarStepProductProfile hbt (Nat.succ_pos j) (w j)) y =
                    PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile hbt (Nat.succ_pos j) g (u j) y) ∧
                  (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ j, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
                    Integrable (fun x => inner ℝ
                      (PParabolic.Existence.Internal.Evolution.dirichletFluxStepProductProfile hbt (Nat.succ_pos j) (w j) (x, t))
                      (v.gradientLp x)) (PParabolic.FunctionSpaces.spatialMeasure D) ∧
                    Integrable (fun x => PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile hbt (Nat.succ_pos j) g (u j)
                      (x, t) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x)) (PParabolic.FunctionSpaces.spatialMeasure D) ∧
                    PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos j) (d j) t v +
                      (∫ x, inner ℝ (PParabolic.Existence.Internal.Evolution.dirichletFluxStepProductProfile hbt (Nat.succ_pos j) (w j) (x, t))
                        (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
                      ∫ x, PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile hbt (Nat.succ_pos j) g (u j) (x, t) *
                        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) ∧
                  ∃ (hRdual : MemLp (fun y => g y.1 y.2 (Ujoint y))
                      p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
                    (hRfinite : ∀ j, MemLp (PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile hbt
                      (Nat.succ_pos j) g (u j)) p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
                    (hd : ∀ j, MemLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos j) (d j))
                      p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
                    (dlimit : Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
                    (W : PParabolic.FunctionSpaces.Evolution.HPath D b T),
                    dlimit = PParabolic.Equation.Internal.Evolution.dualDensityDifference AF AR
                      (F, hRdual.toLp (fun y => g y.1 y.2 (Ujoint y))) ∧
                    (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ j,
                      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos j) (d j) t =
                        PParabolic.Equation.Internal.Evolution.dualDensityDifference AF AR
                          ((PParabolic.Existence.Internal.Evolution.memLp_dirichletFluxStepProductProfile hbt (Nat.succ_pos j) (w j)).toLp
                            (PParabolic.Existence.Internal.Evolution.dirichletFluxStepProductProfile hbt (Nat.succ_pos j) (w j)),
                           (hRfinite j).toLp
                             (PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile hbt (Nat.succ_pos j) g (u j))) t) ∧
                    (∀ j, (hd j).toLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos j) (d j)) =
                      PParabolic.Equation.Internal.Evolution.dualDensityDifference AF AR
                        ((PParabolic.Existence.Internal.Evolution.memLp_dirichletFluxStepProductProfile hbt (Nat.succ_pos j) (w j)).toLp
                          (PParabolic.Existence.Internal.Evolution.dirichletFluxStepProductProfile hbt (Nat.succ_pos j) (w j)),
                         (hRfinite j).toLp (PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile hbt (Nat.succ_pos j) g (u j)))) ∧
                    (∀ j, PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivativeTimeLp hp hbt (Nat.succ_pos (φ j)) (u (φ j)) =
                      (hd (φ j)).toLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos (φ j)) (d (φ j)))) ∧
                    (∀ L : StrongDual ℝ (Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)),
                      Tendsto (fun j => L ((hd (φ j)).toLp
                        (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos (φ j)) (d (φ j)))))
                        atTop (𝓝 (L dlimit))) ∧
                    PParabolic.FunctionSpaces.Internal.Evolution.closedPathTimeLp p W = U ∧
                    (fun t => (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (z t)) hp)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T] W.interior ∧
                    W (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = q₀ ∧
                    (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ‖W t‖ ≤ K) ∧
                    (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ‖W t‖ ^ 2 ≤
                      (‖q₀‖ + 1) ^ 2 + C * (T - b) * |M| ^ p.conjugate) ∧
                    MemLp (fun t => dlimit t) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
                    Integrable (fun t => dlimit t (z t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
                    PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp W (fun t => dlimit t) ∧
                    (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
                      (1/2 : ℝ) * ‖W t‖^2 - (1/2 : ℝ) * ‖W s‖^2 =
                        ∫ τ, dlimit τ (z τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
                    PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p ho hb W (fun t => z t)
                      (fun y => Ujoint y) (fun y => G z y) ∧
                    (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
                      Integrable (fun x => inner ℝ (F (x, t)) (v.gradientLp x)) (PParabolic.FunctionSpaces.spatialMeasure D) ∧
                      Integrable (fun x => g x t (W.interior t x) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x)) (PParabolic.FunctionSpaces.spatialMeasure D) ∧
                      dlimit t v + (∫ x, inner ℝ (F (x, t)) (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
                        ∫ x, g x t (W.interior t x) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
  obtain ⟨AF, AR, hAF, hAR, hmaps⟩ := PParabolic.Existence.Internal.Evolution.exists_spaceTimeDensityLimit_maps
    (hn := hn) (p := p) (ho := ho) (hb := hb) (b := b) (T := T)
  -- Unpack the long result in stages to avoid costly nested pattern elaboration.
  obtain ⟨C₁, C, Cδ, Binit, hC₁, hC, hCδ, hBinit, hproducerTail1⟩ :=
    PParabolic.Existence.Internal.Evolution.exists_euler_common_reaction_limits hn ho hb p hp hDboundary b T hbt q₀ M g hg
  obtain ⟨v₀, u, w, d, hfamily, A, B, K, hproducerTail2⟩ := hproducerTail1
  obtain ⟨hA, hB, hK, hlimits⟩ := hproducerTail2
  dsimp only at hlimits
  obtain ⟨hinit, hweighted, hchain, hstep, haction, hcanonical, hdist, hJhat, hlimitsTail1⟩ := hlimits
  obtain ⟨hVhat, hD, hbound, ht, hgap, U, σ, hσ, hlimitsTail2⟩ := hlimitsTail1
  obtain ⟨hhat, hbar, hUbound, z, hJz, hJae, hweak, hU2, hlimitsTail3⟩ := hlimitsTail2
  obtain ⟨hhat2, hbar2, G, hGsec, hGstep, hgrad, F, hF, hlimitsTail4⟩ := hlimitsTail3
  obtain ⟨Ujoint, hUjoint, hUscalar, hHjoint, hscalar, hscalarlim, hmeasure, hRm, hlimitsTail5⟩ := hlimitsTail4
  obtain ⟨hR, hRs, hRlim, hRclasses, hRsame, hfinite⟩ := hlimitsTail5
  obtain ⟨hRdual, hRfinite, hRstrong⟩ := hRclasses p.dual
  let ds := fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos j) (d j)
  have hd (j : ℕ) : MemLp (ds j) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hbt (Nat.succ_pos j) (d j) p.dual.q
  let R := hRdual.toLp (fun y => g y.1 y.2 (Ujoint y))
  let dlimit := PParabolic.Equation.Internal.Evolution.dualDensityDifference AF AR (F, R)
  obtain ⟨hdae, hdclass, hdweak, hlinear⟩ := hmaps hp
    (fun j => PParabolic.Existence.Internal.Evolution.dirichletFluxStepProductProfile hbt (Nat.succ_pos j) (w j))
    (fun j => PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile hbt (Nat.succ_pos j) g (u j))
    ds (fun j => PParabolic.Existence.Internal.Evolution.memLp_dirichletFluxStepProductProfile hbt (Nat.succ_pos j) (w j))
    hRfinite hd σ F R (hfinite.mono fun t ht j v => (ht j v).2.2) hF hRstrong
  have hcanonicalClass (j : ℕ) :
      PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivativeTimeLp hp hbt (Nat.succ_pos (σ j)) (u (σ j)) =
        (hd (σ j)).toLp (ds (σ j)) := by
    apply Lp.ext
    filter_upwards [PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivativeTimeLp_coeFn hp hbt (Nat.succ_pos (σ j)) (u (σ j)),
      (hd (σ j)).coeFn_toLp] with t h1 h2
    rw [h1, hcanonical (σ j), h2]
  have hdual : ∀ L : StrongDual ℝ (Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)),
      Tendsto (fun j => L (PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivativeTimeLp hp hbt
        (Nat.succ_pos (σ j)) (u (σ j)))) atTop (𝓝 (L dlimit)) := by
    intro L
    simpa only [hcanonicalClass] using hdweak L
  have hinitial : Tendsto (fun j => u (σ j) 0) atTop (𝓝 q₀) := by
    exact (hinit.comp hσ.tendsto_atTop).congr (fun j => (hchain (σ j)).1.symm)
  have hstrong : Tendsto (fun j => PParabolic.FunctionSpaces.Internal.Evolution.closedPathTimeLp p
      (PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt (Nat.succ_pos (σ j)) (u (σ j)))) atTop (𝓝 U) := hhat
  obtain ⟨W, hW, _⟩ := PParabolic.Existence.Internal.Evolution.existsUnique_energy_path_of_affine_mesh_limits hp hbt
    (fun j => σ j + 1) (fun j => Nat.succ_pos (σ j)) (fun j => u (σ j)) q₀
    U z dlimit hinitial hstrong hdual hJae K hUbound
  have hWU : W.interior =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T] (fun t => U t) := hW.1.symm.trans hJae
  have hWclass : PParabolic.FunctionSpaces.Internal.Evolution.closedPathTimeLp p W = U := by
    apply Lp.ext
    exact (PParabolic.FunctionSpaces.Internal.Evolution.closedPathTimeLp_coeFn p W).trans hWU
  have hWjoint : PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p ho hb W (fun t => z t)
      (fun y => Ujoint y) (fun y => G z y) := by
    refine ⟨Lp.aestronglyMeasurable Ujoint, Lp.aestronglyMeasurable (G z), ?_⟩
    filter_upwards [hUjoint, hGsec z, hWU] with t hU hG hWUt
    rw [hWUt]
    exact ⟨hU, hG⟩
  have hPDE : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      Integrable (fun x => inner ℝ (F (x, t)) (v.gradientLp x)) (PParabolic.FunctionSpaces.spatialMeasure D) ∧
      Integrable (fun x => g x t (W.interior t x) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x)) (PParabolic.FunctionSpaces.spatialMeasure D) ∧
      dlimit t v + (∫ x, inner ℝ (F (x, t)) (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
        ∫ x, g x t (W.interior t x) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
    filter_upwards [hlinear, PParabolic.Existence.Internal.Evolution.ae_spatial_sections_of_ae_spaceTime hRdual.coeFn_toLp,
      hUjoint, hWU] with t hl hr ht hWU_t
    intro v
    have he : (fun x => R (x, t) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => g x t (W.interior t x) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x)) := by
      filter_upwards [hr, ht] with x hx hy
      change hRdual.toLp (fun y => g y.1 y.2 (Ujoint y)) (x, t) = _ at hx
      rw [hx, hy, hWU_t]
    exact ⟨(hl v).1, (hl v).2.1.congr he, (hl v).2.2.trans (integral_congr_ae he)⟩
  let E := (‖q₀‖ + 1) ^ 2 + C * (T - b) * |M| ^ p.conjugate
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hfamilyBounds := hfamily
  dsimp only at hfamilyBounds
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hclosedBound, _⟩ := hfamilyBounds
  have hUsqrt : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ‖U t‖ ≤ Real.sqrt E :=
    PParabolic.FunctionSpaces.Internal.Evolution.ae_norm_le_of_tendsto_timeLp p
      (fun j t => PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt (Nat.succ_pos (σ j)) (u (σ j)) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
      (fun j => (PParabolic.Existence.Internal.Evolution.memLp_affineProfile hbt (Nat.succ_pos (σ j)) (u (σ j)) p.q).aestronglyMeasurable)
      (fun j t => Real.le_sqrt_of_sq_le (hclosedBound (σ j) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))) U hhat
  have hWsq : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ‖W t‖ ^ 2 ≤ E := by
    have hWsqrt := PParabolic.FunctionSpaces.Internal.Evolution.norm_closedPath_le_of_ae hbt W (Real.sqrt E)
      (by
        filter_upwards [hWU, hUsqrt] with t h1 h2
        change ‖W.interior t‖ ≤ Real.sqrt E
        rw [h1]
        exact h2)
    intro t
    calc
      ‖W t‖ ^ 2 ≤ (Real.sqrt E) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr (hWsqrt t)
      _ = E := Real.sq_sqrt hE
  refine ⟨AF, AR, hAF, hAR, C₁, C, Cδ, Binit, hC₁, hC, hCδ, hBinit, v₀, u, w, d,
    hfamily, A, B, K, hA, hB, hK, ?_⟩
  dsimp only
  refine ⟨hinit, hweighted, hchain, hstep, haction, hcanonical, hdist, hJhat,
    hVhat, hD, hbound, ht, hgap, U, σ, hσ, hhat, hbar, hUbound,
    z, hJz, hJae, hweak, hU2, hhat2, hbar2, G, hGsec, hGstep, hgrad,
    F, hF, Ujoint, hUjoint, hUscalar, hHjoint, hscalar, hscalarlim, hmeasure,
    hRm, hR, hRs, hRlim, hRclasses, hRsame, hfinite,
    hRdual, hRfinite, hd, dlimit, W, rfl, hdae, hdclass, hcanonicalClass, hdweak,
    hWclass, hW.1, hW.2.1, hW.2.2.1, hWsq, Lp.memLp dlimit,
    hW.2.2.2.1, hW.2.2.2.2.1, hW.2.2.2.2.2, hWjoint, hPDE⟩

end Wiener.Evolution
end
