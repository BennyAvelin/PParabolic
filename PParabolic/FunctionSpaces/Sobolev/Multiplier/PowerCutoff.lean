/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.Sobolev.Multiplier.CutoffMap
public import PParabolic.FunctionSpaces.TimeDependent.FullEnergy
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Spatial
end Wiener.LocalEnergy.Spatial


/-! Literal real-power spatial localization of full energy profiles. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Function
open scoped ENNReal ContDiff

namespace Wiener.LocalEnergy.Spatial

def _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoff {n : ℕ} (p : PParabolic.Exponent) (χ : PParabolic.Space n → ℝ) (x : PParabolic.Space n) : ℝ :=
  χ x ^ p.val

theorem _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.contDiff_powerCutoff {n : ℕ} (p : PParabolic.Exponent) {χ : PParabolic.Space n → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) : ContDiff ℝ 1 (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoff p χ) :=
  (hχ.of_le (by norm_num) : ContDiff ℝ 1 χ).rpow_const_of_le
    (by simpa only [Nat.cast_one] using p.one_lt.le)

theorem _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.tsupport_powerCutoff_subset {n : ℕ} (p : PParabolic.Exponent) (χ : PParabolic.Space n → ℝ) :
    tsupport (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoff p χ) ⊆ tsupport χ := by
  apply closure_mono
  intro x hx
  contrapose! hx
  apply notMem_support.mpr
  rw [PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoff, notMem_support.mp hx, Real.zero_rpow p.pos.ne']

theorem _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.hasCompactSupport_powerCutoff {n : ℕ} (p : PParabolic.Exponent) {χ : PParabolic.Space n → ℝ}
    (hcχ : HasCompactSupport χ) : HasCompactSupport (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoff p χ) :=
  hcχ.isCompact.of_isClosed_subset isClosed_closure (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.tsupport_powerCutoff_subset p χ)

theorem _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoff_nonneg {n : ℕ} (p : PParabolic.Exponent) (χ : PParabolic.Space n → ℝ)
    (hχ0 : ∀ x, 0 ≤ χ x) (x : PParabolic.Space n) : 0 ≤ PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoff p χ x :=
  Real.rpow_nonneg (hχ0 x) _

theorem _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoff_le_one {n : ℕ} (p : PParabolic.Exponent) (χ : PParabolic.Space n → ℝ)
    (hχ0 : ∀ x, 0 ≤ χ x) (hχ1 : ∀ x, χ x ≤ 1) (x : PParabolic.Space n) :
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoff p χ x ≤ 1 := Real.rpow_le_one (hχ0 x) (hχ1 x) p.pos.le

/-- Exact real-power derivative, including cutoff zeros and 1 < p < 2. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.gradient_powerCutoff {n : ℕ} (p : PParabolic.Exponent) {χ : PParabolic.Space n → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (x : PParabolic.Space n) :
    PParabolic.FunctionSpaces.smoothSpatialGradient (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoff p χ) x =
      (p.val * χ x ^ (p.val - 1)) • PParabolic.FunctionSpaces.smoothSpatialGradient χ x := by
  apply PiLp.ext
  intro i
  change fderiv ℝ (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoff p χ) x (PParabolic.FunctionSpaces.Internal.basisVec i) =
    (p.val * χ x ^ (p.val - 1)) * fderiv ℝ χ x (PParabolic.FunctionSpaces.Internal.basisVec i)
  have hd := ((hχ.differentiable (by norm_num)) x).hasFDerivAt.rpow_const
    (p := p.val) (Or.inr p.one_lt.le)
  rw [show fderiv ℝ (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoff p χ) x =
      (p.val * χ x ^ (p.val - 1)) • fderiv ℝ χ x from hd.fderiv]
  rfl

/-- The literal real-power multiplier, with full Sobolev input and genuine
Dirichlet output. No trace, weak product rule, or approximation is supplied. -/
def _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoffMultiplier {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (χ : PParabolic.Space n → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hcχ : HasCompactSupport χ) (hsχ : tsupport χ ⊆ D)
    (_hχ0 : ∀ x, 0 ≤ χ x) (_hχ1 : ∀ x, χ x ≤ 1) :
    PParabolic.Sobolev p ho →L[ℝ] PParabolic.FunctionSpaces.DirichletSpace hn p ho hb :=
  PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffMultiplier hn hb (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoff p χ) (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.contDiff_powerCutoff p hχ)
    (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.hasCompactSupport_powerCutoff p hcχ) ((PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.tsupport_powerCutoff_subset p χ).trans hsχ)

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D}
    {χ : PParabolic.Space n → ℝ} {hχ : ContDiff ℝ (⊤ : ℕ∞) χ}
    {hcχ : HasCompactSupport χ} {hsχ : tsupport χ ⊆ D}
    {hχ0 : ∀ x, 0 ≤ χ x} {hχ1 : ∀ x, χ x ≤ 1}

private theorem powerCutoffMultiplier_value_ae (z : PParabolic.Sobolev p ho) :
    (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoffMultiplier hn p ho hb χ hχ hcχ hsχ hχ0 hχ1 z).scalarLp
      =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => χ x ^ p.val * z.val.fst x :=
  PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffElement_value_ae hn hb (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoff p χ) (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.contDiff_powerCutoff p hχ)
    (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.hasCompactSupport_powerCutoff p hcχ) ((PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.tsupport_powerCutoff_subset p χ).trans hsχ) z

private theorem powerCutoffMultiplier_gradient_ae (z : PParabolic.Sobolev p ho) :
    (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoffMultiplier hn p ho hb χ hχ hcχ hsχ hχ0 hχ1 z).gradientLp
      =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
        (χ x ^ p.val) • z.val.snd x +
          (z.val.fst x * p.val * χ x ^ (p.val - 1)) • PParabolic.FunctionSpaces.smoothSpatialGradient χ x := by
  have ha := PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffElement_gradient_ae hn hb (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoff p χ)
    (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.contDiff_powerCutoff p hχ) (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.hasCompactSupport_powerCutoff p hcχ)
    ((PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.tsupport_powerCutoff_subset p χ).trans hsχ) z
  apply ha.trans
  filter_upwards with x
  rw [PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.gradient_powerCutoff p hχ, smul_smul]
  change (χ x ^ p.val) • z.val.snd x +
    (z.val.fst x * (p.val * χ x ^ (p.val - 1))) • PParabolic.FunctionSpaces.smoothSpatialGradient χ x = _
  congr 2
  ring

/-- The actual V test profile constructed from the supplied original full
Sobolev profile at every time. -/
def _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoffProfile {b T : ℝ} (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho) :
    PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb :=
  fun t => PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoffMultiplier hn p ho hb χ hχ hcχ hsχ hχ0 hχ1 (z t)

theorem _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.memLp_powerCutoffProfile {b T : ℝ}
    {z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho}
    (hz : MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    MemLp (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoffProfile (hn := hn) (hb := hb) (χ := χ) (hχ := hχ)
      (hcχ := hcχ) (hsχ := hsχ) (hχ0 := hχ0) (hχ1 := hχ1) z)
      p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
  (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoffMultiplier hn p ho hb χ hχ hcχ hsχ hχ0 hχ1).comp_memLp' hz

/-- Original full-energy data yield an actual Bochner V test and sharing
with the original continuous H path. No local test is an input. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.fullEnergy_powerCutoffProfile {b T : ℝ}
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {u : PParabolic.FunctionSpaces.Evolution.HPath D b T} {z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho}
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (he : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp u z d) :
    let G := PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoffProfile (hn := hn) (hb := hb) (χ := χ) (hχ := hχ)
      (hcχ := hcχ) (hsχ := hsχ) (hχ0 := hχ0) (hχ1 := hχ1) z
    MemLp G p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (G t)) hp) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          fun x => χ x ^ p.val * PParabolic.FunctionSpaces.Evolution.HPath.interior u t x) ∧
      (∀ t, (G t).gradientLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
        (χ x ^ p.val) • (z t).val.snd x +
          ((z t).val.fst x * p.val * χ x ^ (p.val - 1)) • PParabolic.FunctionSpaces.smoothSpatialGradient χ x) := by
  dsimp only
  refine ⟨PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.memLp_powerCutoffProfile he.1, ?_, fun t => Wiener.LocalEnergy.Spatial.powerCutoffMultiplier_gradient_ae (z t)⟩
  filter_upwards [he.2.2.1] with t ht
  filter_upwards [(PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoffProfile (hn := hn) (hb := hb) (χ := χ) (hχ := hχ)
    (hcχ := hcχ) (hsχ := hsχ) (hχ0 := hχ0) (hχ1 := hχ1) z t).toValueLp_ae hp,
    Wiener.LocalEnergy.Spatial.powerCutoffMultiplier_value_ae (hn := hn) (hb := hb) (χ := χ) (hχ := hχ)
      (hcχ := hcχ) (hsχ := hsχ) (hχ0 := hχ0) (hχ1 := hχ1) (z t), ht] with x hH hG hz
  exact hH.trans (hG.trans (congrArg (fun r : ℝ => χ x ^ p.val * r) hz))

end Wiener.LocalEnergy.Spatial
