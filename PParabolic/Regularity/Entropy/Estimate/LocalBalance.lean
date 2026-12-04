/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Weak.Trace.LocalPath
public import PParabolic.FunctionSpaces.Sobolev.Nonlinear.Bochner
public import PParabolic.Regularity.Nonlinear.Time.FixedWeight
public import PParabolic.Regularity.Entropy.Calculus.Scalar
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Entropy
end Wiener.LocalEnergy.Entropy
namespace Wiener.LocalEnergy.Entropy.Estimate
end Wiener.LocalEnergy.Entropy.Estimate


/-! Actual entropy tests and balances constructed from literal local weak solutions. -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

namespace Wiener.LocalEnergy.Entropy.Estimate
open Evolution

/-- On an interior cylinder, the local weak equation yields an entropy balance
using the original physical flux, with both auxiliary-cutoff gradient terms
retained. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.exists_local_entropy_balance {n : ℕ} (hn : 2 ≤ n) {p : PParabolic.Exponent}
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hp2 : p.val < 2)
    {D : Set (PParabolic.Space n)} {b T : ℝ}
    {V : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p D b T V G)
    {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, |V y| ≤ M)
    (U : Set (PParabolic.Space n)) (hU : IsOpen U) (hcU : IsCompact (closure U))
    (hUD : closure U ⊆ D) (a c : ℝ) (hba : b < a) (hac : a < c) (hcT : c < T)
    (ξ : PParabolic.Space n → ℝ) (hξ : ContDiff ℝ ∞ ξ)
    (hcξ : HasCompactSupport ξ) (hsξ : tsupport ξ ⊆ U)
    (φ : PParabolic.Space n → ℝ) (hφ : ContDiff ℝ 1 φ)
    (hcφ : HasCompactSupport φ) (hsφ : tsupport φ ⊆ U)
    (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1) :
    ∃ (P : PParabolic.FunctionSpaces.Evolution.HPath U a c) (z : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.Sobolev p hU)
      (d : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hU (hcU.isBounded.subset subset_closure))
      (w : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.FunctionSpaces.DirichletSpace hn p hU (hcU.isBounded.subset subset_closure)),
      PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p hU (hcU.isBounded.subset subset_closure) hp P z d ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
        (P.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U]
          fun x => ξ x * V (x,t.val)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
        ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U]
          fun x => ξ x • G (x,t.val) + V (x,t.val) • PParabolic.FunctionSpaces.smoothSpatialGradient ξ x) ∧
      MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c, (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U]
        fun x => φ x * PParabolic.Regularity.Internal.LocalEnergy.Entropy.slope (PParabolic.Regularity.Internal.LocalEnergy.Entropy.epsilon p.val) (P.interior t x)) ∧
      (∀ t, (w t).gradientLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U] fun x =>
        (φ x * PParabolic.Regularity.Internal.LocalEnergy.Entropy.curvature (PParabolic.Regularity.Internal.LocalEnergy.Entropy.epsilon p.val) ((z t).val.fst x)) • (z t).val.snd x +
          PParabolic.Regularity.Internal.LocalEnergy.Entropy.slope (PParabolic.Regularity.Internal.LocalEnergy.Entropy.epsilon p.val) ((z t).val.fst x) • PParabolic.FunctionSpaces.smoothSpatialGradient φ x) ∧
      Integrable (fun τ => d τ (w τ)) (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) ∧
      Integrable (fun τ => ∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,τ.val)))
        (ξ x • (w τ).gradientLp x + (w τ).scalarLp x • PParabolic.FunctionSpaces.smoothSpatialGradient ξ x)
          ∂PParabolic.FunctionSpaces.spatialMeasure U) (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) ∧
      ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c, s.val ≤ t.val →
        (∫ x, φ x * PParabolic.Regularity.Internal.LocalEnergy.Entropy.entropy (PParabolic.Regularity.Internal.LocalEnergy.Entropy.epsilon p.val) (P t x) ∂PParabolic.FunctionSpaces.spatialMeasure U) -
          (∫ x, φ x * PParabolic.Regularity.Internal.LocalEnergy.Entropy.entropy (PParabolic.Regularity.Internal.LocalEnergy.Entropy.epsilon p.val) (P s x) ∂PParabolic.FunctionSpaces.spatialMeasure U) =
        -(∫ τ, (∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,τ.val)))
          (ξ x • (w τ).gradientLp x + (w τ).scalarLp x • PParabolic.FunctionSpaces.smoothSpatialGradient ξ x)
            ∂PParabolic.FunctionSpaces.spatialMeasure U) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) := by
  have hbU := hcU.isBounded.subset (show U ⊆ closure U from subset_closure)
  have : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure U) :=
    isFiniteMeasure_restrict.mpr hbU.measure_lt_top.ne
  have he : 0 < PParabolic.Regularity.Internal.LocalEnergy.Entropy.epsilon p.val := PParabolic.Regularity.Internal.LocalEnergy.Entropy.epsilon_pos p.one_lt hp2
  have hA : ∀ s, |deriv (PParabolic.Regularity.Internal.LocalEnergy.Entropy.slope (PParabolic.Regularity.Internal.LocalEnergy.Entropy.epsilon p.val)) s| ≤ PParabolic.Regularity.Internal.LocalEnergy.Entropy.epsilon p.val := by
    intro s
    rw [PParabolic.Regularity.Internal.LocalEnergy.Entropy.deriv_slope]
    exact PParabolic.Regularity.Internal.LocalEnergy.Entropy.abs_curvature_le he.le s
  obtain ⟨P, z, d, hP, hPV, hzG, hdphys⟩ :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.exists_local_cutoff_energyPath (hn := hn) hp h hM hbound
      U hU hcU hUD a c hba hac hcT ξ hξ hcξ hsξ
  let w : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.FunctionSpaces.DirichletSpace hn p hU hbU := fun t =>
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.test hn hbU φ hφ hcφ hsφ
      (PParabolic.Regularity.Internal.LocalEnergy.Entropy.slope (PParabolic.Regularity.Internal.LocalEnergy.Entropy.epsilon p.val)) (PParabolic.Regularity.Internal.LocalEnergy.Entropy.contDiff_slope _) hA (z t)
  have hw := PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.fullEnergy_test hbU hp hP φ hφ hcφ hsφ
    (PParabolic.Regularity.Internal.LocalEnergy.Entropy.slope (PParabolic.Regularity.Internal.LocalEnergy.Entropy.epsilon p.val)) (PParabolic.Regularity.Internal.LocalEnergy.Entropy.contDiff_slope _) hA
  have hchain := PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy_time_identity hp hac P
    (PParabolic.Regularity.Internal.LocalEnergy.Entropy.hasDerivAt_entropy (PParabolic.Regularity.Internal.LocalEnergy.Entropy.epsilon p.val)) (PParabolic.Regularity.Internal.LocalEnergy.Entropy.lipschitzWith_slope he.le)
    (PParabolic.Regularity.Internal.LocalEnergy.Entropy.monotone_slope he.le) φ hφ.continuous.measurable hφ0 hφ1
    hP.2.1 hw.1 hP.2.2.2 hw.2.1
  have hwork : (fun τ => ∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,τ.val)))
      (ξ x • (w τ).gradientLp x + (w τ).scalarLp x • PParabolic.FunctionSpaces.smoothSpatialGradient ξ x)
        ∂PParabolic.FunctionSpaces.spatialMeasure U) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a c] (fun τ => -(d τ (w τ))) := by
    filter_upwards [hdphys] with τ hτ
    exact (neg_eq_iff_eq_neg.mpr (hτ (w τ))).symm
  refine ⟨P, z, d, w, hP, hPV, hzG, hw.1, hw.2.1, ?_, hchain.1,
    hchain.1.neg.congr hwork.symm, ?_⟩
  · intro t
    simpa only [PParabolic.Regularity.Internal.LocalEnergy.Entropy.deriv_slope] using hw.2.2 t
  · intro s t hst
    have hid := hchain.2 s t hst
    change (∫ x, φ x * PParabolic.Regularity.Internal.LocalEnergy.Entropy.entropy (PParabolic.Regularity.Internal.LocalEnergy.Entropy.epsilon p.val) (P t x) ∂PParabolic.FunctionSpaces.spatialMeasure U) -
      (∫ x, φ x * PParabolic.Regularity.Internal.LocalEnergy.Entropy.entropy (PParabolic.Regularity.Internal.LocalEnergy.Entropy.epsilon p.val) (P s x) ∂PParabolic.FunctionSpaces.spatialMeasure U) = _ at hid
    rw [hid, ← integral_neg]
    apply integral_congr_ae
    filter_upwards [hwork.filter_mono (ae_mono Measure.restrict_le_self)] with τ hτ
    exact (neg_eq_iff_eq_neg.mpr hτ).symm

end Wiener.LocalEnergy.Entropy.Estimate
