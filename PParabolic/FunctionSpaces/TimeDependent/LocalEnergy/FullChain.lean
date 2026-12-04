/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.TimeDependent.LocalEnergy.PowerWeights
public import PParabolic.FunctionSpaces.Sobolev.Multiplier.PowerCutoff
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy


/-! Original full-energy applications. The spatial test has zero trace, and
its Bochner membership follows from the full-energy hypotheses. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff ENNReal
namespace Wiener.LocalEnergy
open Wiener.Evolution
variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}

/-- Original full Sobolev energy data and a compact smooth spatial cutoff
produce the signed weighted quadratic chain on every ordered closed pair.
Only the internally constructed weighted test has zero trace. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.fullEnergy_weighted_time_identity
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    {U : PParabolic.FunctionSpaces.Evolution.HPath D b T} {z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho}
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (he : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp U z d)
    (χ : PParabolic.Space n → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hcχ : HasCompactSupport χ) (hsχ : tsupport χ ⊆ D)
    (hχ0 : ∀ x, 0 ≤ χ x) (hχ1 : ∀ x, χ x ≤ 1) :
    let G := PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoffProfile (hn := hn) (hb := hb) (χ := χ) (hχ := hχ)
      (hcχ := hcχ) (hsχ := hsχ) (hχ0 := hχ0) (hχ1 := hχ1) z
    Integrable (fun τ => d τ (G τ)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
        PParabolic.FunctionSpaces.Internal.LocalEnergy.weightedEnergy (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoff p χ) (U t) -
          PParabolic.FunctionSpaces.Internal.LocalEnergy.weightedEnergy (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoff p χ) (U s) =
          ∫ τ, d τ (G τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  have hG := PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.fullEnergy_powerCutoffProfile (χ := χ) (hχ := hχ)
    (hcχ := hcχ) (hsχ := hsχ) (hχ0 := hχ0) (hχ1 := hχ1) hp he
  exact PParabolic.FunctionSpaces.Internal.LocalEnergy.weightedEnergy_time_identity hp hbt U (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoff p χ)
    (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.contDiff_powerCutoff p hχ).continuous.measurable
    (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoff_nonneg p χ hχ0) (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoff_le_one p χ hχ0 hχ1)
    he.2.1 hG.1 he.2.2.2 hG.2.1

/-- The complete original-data temporal cutoff calculation: genuine spatial
V-profile, actual integrability, and the upper-time signed-square energy.
The derivative of theta^p is proved internally, including cutoff zeros. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.fullEnergy_weighted_time_power_upper
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    {U : PParabolic.FunctionSpaces.Evolution.HPath D b T} {z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho}
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (he : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp U z d)
    (χ : PParabolic.Space n → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hcχ : HasCompactSupport χ) (hsχ : tsupport χ ⊆ D)
    (hχ0 : ∀ x, 0 ≤ χ x) (hχ1 : ∀ x, χ x ≤ 1)
    {θ : ℝ → ℝ} (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (hsθ : tsupport θ ⊆ Ioo b T) :
    let G := PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoffProfile (hn := hn) (hb := hb) (χ := χ) (hχ := hχ)
      (hcχ := hcχ) (hsχ := hsχ) (hχ0 := hχ0) (hχ1 := hχ1) z
    Integrable (fun τ => d τ (G τ) * θ τ.val ^ p.val) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      Integrable (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T =>
        (p.val * θ τ.val ^ (p.val-1) * deriv θ τ.val) *
          PParabolic.FunctionSpaces.Internal.LocalEnergy.weightedEnergy (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoff p χ) (PParabolic.FunctionSpaces.Evolution.HPath.interior U τ))
        (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
        (∫ τ, d τ (G τ) * θ τ.val ^ p.val
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t) =
          θ t.val ^ p.val * PParabolic.FunctionSpaces.Internal.LocalEnergy.weightedEnergy (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoff p χ) (U t) -
            ∫ τ, (p.val * θ τ.val ^ (p.val-1) * deriv θ τ.val) *
              PParabolic.FunctionSpaces.Internal.LocalEnergy.weightedEnergy (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoff p χ) (PParabolic.FunctionSpaces.Evolution.HPath.interior U τ)
              ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t := by
  have hG := PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.fullEnergy_powerCutoffProfile (χ := χ) (hχ := hχ)
    (hcχ := hcχ) (hsχ := hsχ) (hχ0 := hχ0) (hχ1 := hχ1) hp he
  have hq := (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.contDiff_powerCutoff p hχ).continuous.measurable
  have hq0 := PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoff_nonneg p χ hχ0
  have hq1 := PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoff_le_one p χ hχ0 hχ1
  have hi := PParabolic.FunctionSpaces.Internal.LocalEnergy.weightedEnergy_time_power_integrable U (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoff p χ)
    hq hq0 hq1 he.2.1 hG.1 hθ
  exact ⟨hi.1, hi.2, fun t => PParabolic.FunctionSpaces.Internal.LocalEnergy.weightedEnergy_time_power_upper hp hbt U
    (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoff p χ) hq hq0 hq1 he.2.1 hG.1 he.2.2.2 hG.2.1 hθ hsθ t⟩

end Wiener.LocalEnergy
end
