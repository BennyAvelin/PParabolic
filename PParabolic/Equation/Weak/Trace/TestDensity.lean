/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletDensity
public import PParabolic.Equation.Evolution.Equation
public import PParabolic.FunctionSpaces.Sobolev.ZeroTraceDensity
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.Trace
end Wiener.LocalEnergy.Weak.Trace


/-! Density in the actual gradient-norm Dirichlet space. This is spatial
density, rather than a stronger assumption of all-V weak testing. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace Wiener.LocalEnergy.Weak.Trace

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D}

/-- Every original V test is a strong V limit of actual compact smooth tests. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.exists_supportedSmooth_tendsto (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    ∃ (φ : ℕ → PParabolic.Space n → ℝ)
      (hφ : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (φ k))
      (hc : ∀ k, HasCompactSupport (φ k))
      (hs : ∀ k, tsupport (φ k) ⊆ D),
      Tendsto (fun k => PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth (hn := hn) (p := p)
        (ho := ho) (hb := hb) (φ k) (hφ k) (hc k) (hs k)) atTop (𝓝 v) := by
  obtain ⟨zs, hzs, hz⟩ := mem_closure_iff_seq_limit.mp
    (PParabolic.FunctionSpaces.Internal.isZeroTracePair_mem_closure_supportedSmoothPairs p v.toClass.property)
  choose φ hφ hc hs heq using hzs
  let w : ℕ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb := fun k =>
    PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth (φ k) (hφ k) (hc k) (hs k)
  have hpair : ∀ k, (w k).toClass.val = zs k := fun k => (heq k).symm
  have hclass : Tendsto (fun k => (w k).toClass) atTop (𝓝 v.toClass) := by
    apply tendsto_subtype_rng.mpr
    simpa only [hpair] using hz
  have hw := ((PParabolic.FunctionSpaces.DirichletSpace.classContinuousLinearEquiv (hn := hn) (hb := hb)).symm.continuous.tendsto
    v.toClass).comp hclass
  exact ⟨φ, hφ, hc, hs, hw⟩

/-- Equality of continuous real functionals on smooth tests extends to every V
 test by the original zero-trace approximation, with no finite-density input. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.eq_on_dirichlet_of_eq_on_supportedSmooth
    {L R : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb → ℝ} (hL : Continuous L) (hR : Continuous R)
    (h : ∀ (φ : PParabolic.Space n → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
      (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ D),
      L (PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth φ hφ hc hs) =
        R (PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth φ hφ hc hs)) : L = R := by
  funext v
  obtain ⟨φ, hφ, hc, hs, hv⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.exists_supportedSmooth_tendsto v
  apply tendsto_nhds_unique ((hL.tendsto v).comp hv)
  have hright := (hR.tendsto v).comp hv
  exact hright.congr (fun k => (h (φ k) (hφ k) (hc k) (hs k)).symm)

/-- A dual functional annihilating every compact smooth spatial test is zero. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.dual_eq_zero_of_supportedSmooth
    (L : PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (h : ∀ (φ : PParabolic.Space n → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
      (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ D),
      L (PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth φ hφ hc hs) = 0) : L = 0 := by
  apply DFunLike.ext
  have heq := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.eq_on_dirichlet_of_eq_on_supportedSmooth L.continuous
    continuous_const h
  intro v
  exact congrFun heq v

end Wiener.LocalEnergy.Weak.Trace
end
