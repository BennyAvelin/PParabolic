/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- Weak formulation and conversion estimates for the Dirichlet evolution. -/
module
public import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Resolutivity.Dirichlet.OrderedLiftComparison.EnergySolution
public import PParabolic.Equation.Weak.OpenDomain
import PParabolic.Obstacle.Resolutivity.Dirichlet.BarrierSandwich.NeighborhoodGraphEnergy
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence
import PParabolic.Comparison.DifferenceEnergy.PowerCalculus
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

@[expose] public section

noncomputable section

namespace Wiener.Resolutivity.Dirichlet

open Set MeasureTheory Filter Wiener
open Wiener.Evolution Wiener.Replacement
open Wiener.LocalEnergy.Weak

private theorem dd1_dd12_source_unique
    {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a H : ℝ} (hH : 0 < H)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a (a + H)) :
    ∃! W : PParabolic.FunctionSpaces.Evolution.HPath D a (a + H),
      ∃ S : PParabolic.BoxUnionEnergySolution p hD hDb hH F, S.path = W := by
  obtain ⟨S,hS⟩ :=
    @PParabolic.existsUnique_cauchyDirichlet_energySolution n hn p D hD hDb a H hH F
  refine ⟨S.path,⟨S,rfl⟩,?_⟩
  intro W hW
  rcases hW with ⟨S',hS'⟩
  have hPath : S'.path = S.path := by
    apply ContinuousMap.ext
    intro t
    exact hS S' t
  exact hS'.symm.trans hPath

private theorem dd1_smooth_test_value_path_zero_endpoints
    {n : ℕ} {D : Set (PParabolic.Space n)} {a H : ℝ}
    (φ : PParabolic.Analysis.smoothTestSubmodule (D ×ˢ Ioo a (a + H)))
    (Q : ℝ → PParabolic.FunctionSpaces.ValueLp D)
    (hQv : ∀ t, (Q t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => φ.val (x,t)) : Q a = 0 ∧ Q (a + H) = 0 := by
  have hzero (t : ℝ) (ht : t = a ∨ t = a + H) (x : PParabolic.Space n) : φ.val (x,t) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hm
    have htime := (φ.property.2.2 hm).2
    rcases ht with hta | htb
    · linarith only [hta,htime.1]
    · linarith only [htb,htime.2]
  constructor
  · apply Lp.ext
    filter_upwards [hQv a,Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx hz
    exact hx.trans ((hzero a (Or.inl rfl) x).trans hz.symm)
  · apply Lp.ext
    filter_upwards [hQv (a + H),Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx hz
    exact hx.trans ((hzero (a + H) (Or.inr rfl) x).trans hz.symm)

/-- Given an energy solution `S` and its smooth lift, there are a weak solution and coherent
gradient representing `S.path` and its lifted value and gradient, with compact-test admissibility,
both integration-by-parts identities, and the corresponding weak formulation. -/
private theorem dd1_weak_conversion
    {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a H : ℝ} (hH : 0 < H)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a (a + H))
    (S : PParabolic.BoxUnionEnergySolution p hD hDb hH F) :
    ∃ W : PParabolic.FunctionSpaces.Evolution.HPath D a (a + H), S.path = W ∧
    ∃ u : PParabolic.Space n × ℝ → ℝ, ∃ g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a (a + H) u g ∧
          PParabolic.IsWeakSolution p (D ×ˢ Ioo a (a + H)) u ∧
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (D ×ˢ Ioo a (a + H)) u g ∧
          (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H),
            (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
              (fun x => S.path.interior t x + F.toFun (x,t.val)) ∧
            (fun x => g (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
              PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p F S.correction t) ∧
          (∀ φ : PParabolic.Analysis.smoothTestSubmodule (D ×ˢ Ioo a (a + H)),
            ∃ ψ : PParabolic.FunctionSpaces.Evolution.Time a (a + H) → PParabolic.MixedGraph p hD,
              MemLp ψ p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) ∧
              (∀ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H),
                (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (ψ t) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
                  fun x => φ.val (x,t.val)) ∧
              (∀ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H),
                PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2GraphGradient p (hD := hD) (ψ t) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
                  fun x => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val (x,t.val))) ∧
          (∀ φ : PParabolic.Analysis.smoothTestSubmodule (D ×ˢ Ioo a (a + H)),
            ∀ ψ : PParabolic.FunctionSpaces.Evolution.Time a (a + H) → PParabolic.MixedGraph p hD,
              MemLp ψ p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) →
              (∀ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H),
                (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (ψ t) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
                  fun x => φ.val (x,t.val)) →
              Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time a (a + H) => ∫ x,
                PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val (x,t.val) * S.path.interior t x
                  ∂PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) ∧
              (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H), S.derivative t (ψ t)
                ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) =
                -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H), ∫ x,
                  PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val (x,t.val) * S.path.interior t x
                    ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H))) ∧
          (∀ φ : PParabolic.Analysis.smoothTestSubmodule (D ×ˢ Ioo a (a + H)),
            ∀ ψ : PParabolic.FunctionSpaces.Evolution.Time a (a + H) → PParabolic.MixedGraph p hD,
              (∀ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H),
                (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (ψ t) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
                  fun x => φ.val (x,t.val)) →
              Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time a (a + H) => ∫ x,
                PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val (x,t.val) * F.toFun (x,t.val)
                  ∂PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) ∧
              (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H), PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p F t (ψ t)
                ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) =
                -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H), ∫ x,
                  PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val (x,t.val) * F.toFun (x,t.val)
                    ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H))) ∧
          (∀ φ : PParabolic.Analysis.smoothTestSubmodule (D ×ˢ Ioo a (a + H)),
            (∫ y in D ×ˢ Ioo a (a + H),
              -u y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y +
                inner ℝ (PParabolic.Equation.pFlux p (g y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y)) = 0) := by
  have _hNeZero : NeZero n := ⟨by omega⟩
  have hDD12 := dd1_dd12_source_unique hn p hD hDb hH F
  obtain ⟨W,hW,hUnique⟩ := hDD12
  have hSW : S.path = W := hUnique S.path ⟨S,rfl⟩
  have hBase : ∃ u : PParabolic.Space n × ℝ → ℝ, ∃ g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a (a + H) u g ∧
      PParabolic.IsWeakSolution p (D ×ˢ Ioo a (a + H)) u ∧
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (D ×ˢ Ioo a (a + H)) u g ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H),
        (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => S.path.interior t x + F.toFun (x,t.val)) ∧
        (fun x => g (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p F S.correction t :=
    @PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dd2_energy_lift_isWeakSolutionOn n p D hD hDb a H hH F S
  obtain ⟨u,g,henergy,hweak,hcoherent,hshare⟩ := hBase
  have hAdmissible : ∀ φ : PParabolic.Analysis.smoothTestSubmodule (D ×ˢ Ioo a (a + H)),
      ∃ ψ : PParabolic.FunctionSpaces.Evolution.Time a (a + H) → PParabolic.MixedGraph p hD,
        MemLp ψ p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) ∧
        (∀ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H),
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (ψ t) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
            fun x => φ.val (x,t.val)) ∧
        ∀ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H),
          PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2GraphGradient p (hD := hD) (ψ t) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
            fun x => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val (x,t.val) := by
    intro φ
    exact PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dd2_smooth_joint_test_in_X p hD hDb φ
  have hCorrectionIBP : ∀ (φ : PParabolic.Analysis.smoothTestSubmodule (D ×ˢ Ioo a (a + H)))
      (ψ : PParabolic.FunctionSpaces.Evolution.Time a (a + H) → PParabolic.MixedGraph p hD),
      MemLp ψ p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) →
      (∀ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H),
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (ψ t) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          fun x => φ.val (x,t.val)) →
      Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time a (a + H) => ∫ x,
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val (x,t.val) * S.path.interior t x
          ∂PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) ∧
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H), S.derivative t (ψ t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H), ∫ x,
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val (x,t.val) * S.path.interior t x
            ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) := by
    intro φ ψ hψ hψv
    obtain ⟨_ψ₀,_hψ₀,_hψ₀v,_hψ₀g,hpathInt,_hpathIBP⟩ :=
      PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dd2_smooth_joint_test_time_identity p hD hDb hH F S φ
    obtain ⟨Q,hQc,hQv,hQd⟩ := PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dd2_smooth_test_value_path_C1 hDb φ
    obtain ⟨hQa,hQb⟩ := dd1_smooth_test_value_path_zero_endpoints φ Q hQv
    have hψQ (t : PParabolic.FunctionSpaces.Evolution.Time a (a + H)) : PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (ψ t) = Q t.val := by
      apply Lp.ext
      exact (hψv t).trans (hQv t.val).symm
    have hC1 := PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dd2_C1_graph_test_time_identity p hD hDb hH F S ψ hψ Q hQc hψQ hQa hQb
    have hinner (t : PParabolic.FunctionSpaces.Evolution.Time a (a + H)) :
        inner ℝ (deriv Q t.val) (S.path.interior t) =
          ∫ x, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val (x,t.val) * S.path.interior t x
            ∂PParabolic.FunctionSpaces.spatialMeasure D := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hQd t.val] with x hx
      simp only [RCLike.inner_apply,conj_trivial]
      rw [hx]
      ring
    have hinnerInt :
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H), inner ℝ (deriv Q t.val) (S.path.interior t)
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) =
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H), ∫ x,
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val (x,t.val) * S.path.interior t x
            ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) := by
      apply integral_congr_ae
      exact Eventually.of_forall hinner
    rw [hinnerInt] at hC1
    exact ⟨hpathInt,hC1⟩
  have hLiftIBP : ∀ (φ : PParabolic.Analysis.smoothTestSubmodule (D ×ˢ Ioo a (a + H)))
      (ψ : PParabolic.FunctionSpaces.Evolution.Time a (a + H) → PParabolic.MixedGraph p hD),
      (∀ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H),
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (ψ t) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          fun x => φ.val (x,t.val)) →
      Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time a (a + H) => ∫ x,
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val (x,t.val) * F.toFun (x,t.val)
          ∂PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) ∧
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H), PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p F t (ψ t)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H), ∫ x,
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val (x,t.val) * F.toFun (x,t.val)
            ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) := by
    intro φ ψ hψv
    exact PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dd2_smooth_lift_test_time_identity p hD hDb hH F φ ψ hψv
  have hPinned : ∀ φ : PParabolic.Analysis.smoothTestSubmodule (D ×ˢ Ioo a (a + H)),
      (∫ y in D ×ˢ Ioo a (a + H),
        -u y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y +
          inner ℝ (PParabolic.Equation.pFlux p (g y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y)) = 0 := by
    rcases hweak with ⟨hlocal,gWeak,hWeakCoherent,hWeakEquation⟩
    have hU : IsOpen (D ×ˢ Ioo a (a + H)) := hD.prod isOpen_Ioo
    obtain ⟨_gCanonical,_hgCanonicalMeas,_hgCanonicalEnergy,
      _hgCanonicalPairing,hUniqueGradient⟩ :=
      PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p hU u hlocal
    have hgWeak : gWeak =ᵐ[volume.restrict (D ×ˢ Ioo a (a + H))] g := by
      have h1 := hUniqueGradient gWeak hWeakCoherent.1 hWeakCoherent.2
      have h2 := hUniqueGradient g hcoherent.1 hcoherent.2
      exact h1.1.symm.trans h2.1
    have hWeakIntegrand (φ : PParabolic.Analysis.smoothTestSubmodule (D ×ˢ Ioo a (a + H))) :
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u gWeak φ.val =ᵐ[volume.restrict (D ×ˢ Ioo a (a + H))]
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u g φ.val := by
      filter_upwards [hgWeak] with y hy
      simp [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, hy]
    have hIntegral (φ : PParabolic.Analysis.smoothTestSubmodule (D ×ˢ Ioo a (a + H))) :
        (∫ y in D ×ˢ Ioo a (a + H), PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u g φ.val y) = 0 := by
      calc
        _ = ∫ y in D ×ˢ Ioo a (a + H), PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u gWeak φ.val y :=
          integral_congr_ae (hWeakIntegrand φ).symm
        _ = 0 := hWeakEquation φ
    intro φ
    simpa [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand] using hIntegral φ
  exact ⟨W,hSW,u,g,henergy,hweak,hcoherent,hshare,
    hAdmissible,hCorrectionIBP,hLiftIBP,hPinned⟩

/-- The unique correction with its fixed smooth lift is the corresponding weak solution, and its
initial and lateral data are those of the energy solution. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dd1_lifted_evolution
    {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a H : ℝ} (hH : 0 < H)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a (a + H)) :
    ∃! W : PParabolic.FunctionSpaces.Evolution.HPath D a (a + H),
      ∃ S : PParabolic.BoxUnionEnergySolution p hD hDb hH F,
        S.path = W ∧
        ∃ u : PParabolic.Space n × ℝ → ℝ, ∃ g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a (a + H) u g ∧
          PParabolic.IsWeakSolution p (D ×ˢ Ioo a (a + H)) u ∧
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (D ×ˢ Ioo a (a + H)) u g ∧
          ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H),
            (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
              (fun x => S.path.interior t x + F.toFun (x,t.val)) ∧
            (fun x => g (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
              PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p F S.correction t := by
  have _hNeZero : NeZero n := ⟨by omega⟩
  have hDD12 := Wiener.Resolutivity.Dirichlet.dd1_dd12_source_unique hn p hD hDb hH F
  have hDD12source := hDD12
  rcases hDD12 with ⟨W,hW,hUniqueDD12⟩
  rcases hW with ⟨S,hSW⟩
  obtain ⟨Wchild,hSchild,u,g,henergy,hweak,hcoherent,hshare,
    _hAdmissible,_hCorrectionIBP,_hLiftIBP,_hPinned⟩ :=
    Wiener.Resolutivity.Dirichlet.dd1_weak_conversion hn p hD hDb hH F S
  have hWchild : Wchild = W := hUniqueDD12 Wchild ⟨S,hSchild⟩
  subst Wchild
  refine ⟨W,⟨S,hSW,u,g,henergy,hweak,hcoherent,hshare⟩,?_⟩
  intro W' hW'
  rcases hW' with ⟨S',hS',u',g',_henergy',_hweak',_hcoherent',_hshare'⟩
  exact hUniqueDD12 W' ⟨S',hS'⟩

end Wiener.Resolutivity.Dirichlet

end
