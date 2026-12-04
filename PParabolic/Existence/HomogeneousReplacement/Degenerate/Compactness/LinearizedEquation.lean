/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Existence.HomogeneousReplacement.Degenerate.Compactness.EnergyPath
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.Limit.FluxAverageLimits
public import PParabolic.Existence.Rothe.Variational.EulerDualDensityLimits
namespace Wiener
end Wiener
namespace Wiener.Replacement
end Wiener.Replacement
namespace Wiener.Replacement.Compactness
end Wiener.Replacement.Compactness
namespace Wiener.Replacement.Compactness.CommonLimits
end Wiener.Replacement.Compactness.CommonLimits


/-! Generic passage from the actual finite all-V averaged equations to the
shifted linearized equation. The finite equation is an explicit source input
to this lemma, not an assumed limiting PDE. The raw-cell-to-profile composition is supplied separately. The signed source density is r=-f. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal
namespace Wiener.Replacement.Compactness
open Evolution

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T E : ℝ}

/-- Literal original-cylinder cell means of an actual Lp density. -/
def _root_.PParabolic.Existence.Internal.Replacement.Compactness.averageDensity {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (r : PParabolic.Exponent) (hb : Bornology.IsBounded D) (hbt : b < T) {K : ℕ} (hK : 0 < K)
    (f : Lp F r.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)) : Lp F r.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  exact PParabolic.Existence.Internal.Replacement.FluxAverage.averageLp r hbt hK f

theorem _root_.PParabolic.Existence.Internal.Replacement.Compactness.CommonLimits.linearized_equation_of_discrete_equations
    {hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val} {hbt : b < T}
    {w : (j : ℕ) → Fin (j + 1) → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    {a : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)}
    (L : PParabolic.Existence.Internal.Replacement.Compactness.CommonLimits hp hbt w a E) (r : Lp ℝ p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (A : ℝ) (hV : ∀ j, PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (j + 1) * ∑ k, ‖w j k‖ ^ p.val ≤ A)
    (heq : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ j, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative hn p ho hb hp hbt (Nat.succ_pos j) (PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp (w j)) t v +
        (∫ x, inner ℝ (PParabolic.Existence.Internal.Replacement.Compactness.averageDensity p.dual hb hbt (Nat.succ_pos j)
          (PParabolic.Existence.Internal.Replacement.Compactness.shiftedFluxClass a (PParabolic.Existence.Internal.Replacement.Compactness.jointGradient hbt (Nat.succ_pos j) (w j))) (x, t))
          (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
        ∫ x, PParabolic.Existence.Internal.Replacement.Compactness.averageDensity p.dual hb hbt (Nat.succ_pos j) r (x, t) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      Integrable (fun x => inner ℝ (L.flux (x, t)) (v.gradientLp x)) (PParabolic.FunctionSpaces.spatialMeasure D) ∧
      Integrable (fun x => r (x, t) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x)) (PParabolic.FunctionSpaces.spatialMeasure D) ∧
      L.derivative t v + (∫ x, inner ℝ (L.flux (x, t)) (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
        ∫ x, r (x, t) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let Fs := fun j => PParabolic.Existence.Internal.Replacement.Compactness.averageDensity p.dual hb hbt (Nat.succ_pos j)
    (PParabolic.Existence.Internal.Replacement.Compactness.shiftedFluxClass a (PParabolic.Existence.Internal.Replacement.Compactness.jointGradient hbt (Nat.succ_pos j) (w j)))
  let Rs := fun j => PParabolic.Existence.Internal.Replacement.Compactness.averageDensity p.dual hb hbt (Nat.succ_pos j) r
  let ds := fun j => PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative hn p ho hb hp hbt (Nat.succ_pos j) (PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp (w j))
  have hmesh : Tendsto (fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (L.index j + 1)) atTop (𝓝 0) :=
    (PParabolic.Existence.Internal.Evolution.tendsto_uniformStep_succ b T).comp L.strictMono.tendsto_atTop
  have hflux : ∀ K : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)),
      Tendsto (fun j => K (Fs (L.index j))) atTop (𝓝 (K L.flux)) := by
    apply (PParabolic.Existence.Internal.Replacement.FluxAverage.weak_limit_iff_mesh p hbt (fun j => L.index j + 1)
      (fun j => Nat.succ_pos (L.index j)) hmesh
      (fun j => PParabolic.Existence.Internal.Replacement.Compactness.shiftedFluxClass a (PParabolic.Existence.Internal.Replacement.Compactness.jointGradient hbt (Nat.succ_pos (L.index j)) (w (L.index j))))
      (C := (‖a‖ + A ^ p.val⁻¹) ^ (p.val - 1) + ‖a‖ ^ (p.val - 1))
      (fun j => PParabolic.Existence.Internal.Replacement.Compactness.norm_shiftedFluxClass_le a _ (PParabolic.Existence.Internal.Replacement.Compactness.norm_jointGradient_le hbt
        (Nat.succ_pos (L.index j)) (w (L.index j)) (hV (L.index j)))) L.flux).mpr
    exact L.weak_flux
  have hsource : Tendsto (fun j => Rs (L.index j)) atTop (𝓝 r) :=
    (PParabolic.Existence.Internal.Replacement.FluxAverage.tendsto_averageLp p.dual hbt r).comp L.strictMono.tendsto_atTop
  obtain ⟨AF, AR, _, _, hmaps⟩ := PParabolic.Existence.Internal.Evolution.exists_spaceTimeDensityLimit_maps
    (hn := hn) (p := p) (ho := ho) (hb := hb) (b := b) (T := T)
  obtain ⟨_, _, hdual, hlimit⟩ := hmaps hp
    (fun j xt => Fs j xt) (fun j xt => Rs j xt) ds
    (fun j => Lp.memLp (Fs j)) (fun j => Lp.memLp (Rs j))
    (fun j => PParabolic.FunctionSpaces.Internal.Evolution.memLp_affineDualDerivative hn p ho hb hp hbt (Nat.succ_pos j)
      (PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp (w j)) p.dual.q) L.index L.flux r heq
    (by simpa only [Lp.toLp_coeFn] using hflux)
    (by simpa only [Lp.toLp_coeFn] using hsource)
  have hclass : PParabolic.Equation.Internal.Evolution.dualDensityDifference AF AR (L.flux, r) = L.derivative := by
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr
    intro K
    exact tendsto_nhds_unique (hdual K) (L.weak_derivative K)
  rw [hclass] at hlimit
  exact hlimit

end Wiener.Replacement.Compactness
