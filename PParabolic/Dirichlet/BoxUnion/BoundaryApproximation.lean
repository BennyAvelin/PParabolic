/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
import PParabolic.Analysis.Euclidean
import PParabolic.Analysis.Exponent
import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
import PParabolic.Existence.HomogeneousReplacement.Degenerate.SmoothLiftingStep
public import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Resolutivity.Dirichlet.OrderedLiftComparison.EnergySolution
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Order.Filter.Defs
import Mathlib.Topology.Bornology.Basic
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.UniformSpace.UniformConvergence
import PParabolic.Dirichlet.BoxUnion.SmoothBoundaryApproximation
import PParabolic.Comparison.Energy.BoxUnion.OrderedLiftComparison
import PParabolic.Dirichlet.BoxUnion.BarrierSandwich.LiftBound
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet


@[expose] public section

open MeasureTheory Set Filter Wiener Wiener.Evolution Wiener.Replacement
open scoped ENNReal Topology

noncomputable section

namespace Wiener.Resolutivity.Dirichlet

private def dd42Boundary {n : ℕ} (D : Set (PParabolic.Space n)) (a b : ℝ) :
    Set (PParabolic.Space n × ℝ) :=
  (closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a b)

private def dd42ExtendedBoundary {n : ℕ} (D : Set (PParabolic.Space n)) (a b : ℝ) :
    Set (PParabolic.Space n × ℝ) :=
  (closure D ×ˢ ({a} : Set ℝ)) ∪
    (frontier D ×ˢ Icc a (a + ((b - a) + 1)))

private def dd42Horizon (a b : ℝ) : ℝ := (b - a) + 1

private theorem dd42Horizon_pos {a b : ℝ} (hab : a < b) :
    0 < dd42Horizon a b := by
  dsimp [dd42Horizon]
  linarith

private theorem dd42_smooth_approximation_data
    {n : ℕ} (D : Set (PParabolic.Space n)) (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (a b : ℝ) (hab : a < b)
    (f : dd42Boundary D a b → ℝ) (hf : Continuous f) :
    ∃ q : (PParabolic.Space n × ℝ → ℝ) × (ℕ → PParabolic.Space n × ℝ → ℝ),
      Continuous q.1 ∧
      (∀ z : dd42Boundary D a b, q.1 z = f z) ∧
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (q.2 j)) ∧
      (∀ j z, z ∈ dd42ExtendedBoundary D a b →
        |q.2 j z - q.1 z| ≤ 1 / ((j : ℝ) + 1)) ∧
      TendstoUniformlyOn q.2 q.1 atTop (dd42ExtendedBoundary D a b) := by
  let P : Set (PParabolic.Space n × ℝ) := dd42Boundary D a b
  let Pδ : Set (PParabolic.Space n × ℝ) :=
    (closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a (b + 1))
  let K : Set (PParabolic.Space n × ℝ) := closure D ×ˢ Icc a (b + 1)
  have hEnd : a + ((b - a) + 1) = b + 1 := by ring
  obtain ⟨E₀,E₁,e,L,G,_hP,_hPcompact,_hK,hE₀,heC,heP,
      _heOriginal,_heFrozen,hE₁onK,_hL,_hKL,_hE₁UC,
      _hPsub,hPδK,hGsmooth,hGpoint,_hGuniform⟩ :=
    PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd41_smooth_approximation D hD hDb a b 1 hab zero_lt_one f hf
  have hPδK' : dd42ExtendedBoundary D a b ⊆ K := by
    intro z hz
    have hz' : z ∈ Pδ := by
      simpa [Pδ, dd42ExtendedBoundary, hEnd] using hz
    exact hPδK hz'
  have heP' : ∀ z : dd42Boundary D a b, e z = f z := by
    simpa only [P, dd42Boundary] using heP
  have hGpoint' : ∀ j z, z ∈ dd42ExtendedBoundary D a b →
      |G j z - e z| ≤ 1 / ((j : ℝ) + 1) := by
    intro j z hz
    have hzK : z ∈ K := hPδK' hz
    have heq := hE₁onK z hzK
    calc
      |G j z - e z| = |G j z - E₁ z| := by rw [← heq]
      _ ≤ 1 / ((j : ℝ) + 1) := hGpoint j z hzK
  have hUniform :
      TendstoUniformlyOn G e atTop (dd42ExtendedBoundary D a b) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    obtain ⟨J,hJ⟩ := exists_nat_gt (1 / ε)
    refine Filter.eventually_atTop.2 ⟨J,?_⟩
    intro j hj z hz
    have hj' : 1 / ε < (j : ℝ) := lt_of_lt_of_le hJ (by exact_mod_cast hj)
    have hj'' : 1 / ε < (j : ℝ) + 1 := by linarith
    have hfrac : 1 / ((j : ℝ) + 1) < ε :=
      (div_lt_iff₀ (by positivity : 0 < (j : ℝ) + 1)).2 (by
        nlinarith [((div_lt_iff₀ hε).mp hj'')])
    rw [Real.dist_eq]
    change |e z - G j z| < ε
    rw [abs_sub_comm]
    exact lt_of_le_of_lt (hGpoint' j z hz) hfrac
  refine ⟨(e,G),heC,heP',hGsmooth,?_,?_⟩
  · exact hGpoint'
  · simpa only [Prod.fst, Prod.snd] using hUniform

private noncomputable def dd42ChosenSmoothPair
    {n : ℕ} (D : Set (PParabolic.Space n)) (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (a b : ℝ) (hab : a < b)
    (f : dd42Boundary D a b → ℝ) (hf : Continuous f) :=
  Classical.choose (dd42_smooth_approximation_data D hD hDb a b hab f hf)

private theorem dd42ChosenSmoothPair_spec
    {n : ℕ} (D : Set (PParabolic.Space n)) (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (a b : ℝ) (hab : a < b)
    (f : dd42Boundary D a b → ℝ) (hf : Continuous f) :
    Continuous (dd42ChosenSmoothPair D hD hDb a b hab f hf).1 ∧
    (∀ z : dd42Boundary D a b,
      (dd42ChosenSmoothPair D hD hDb a b hab f hf).1 z = f z) ∧
    (∀ j, ContDiff ℝ (⊤ : ℕ∞) ((dd42ChosenSmoothPair D hD hDb a b hab f hf).2 j)) ∧
    (∀ j z, z ∈ dd42ExtendedBoundary D a b →
      |(dd42ChosenSmoothPair D hD hDb a b hab f hf).2 j z -
        (dd42ChosenSmoothPair D hD hDb a b hab f hf).1 z| ≤
          1 / ((j : ℝ) + 1)) ∧
    TendstoUniformlyOn (dd42ChosenSmoothPair D hD hDb a b hab f hf).2
      (dd42ChosenSmoothPair D hD hDb a b hab f hf).1 atTop
      (dd42ExtendedBoundary D a b) := by
  exact Classical.choose_spec
    (dd42_smooth_approximation_data D hD hDb a b hab f hf)

private noncomputable def dd42ChosenLift
    {n : ℕ} (D : Set (PParabolic.Space n)) (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (a b : ℝ) (hab : a < b)
    (f : dd42Boundary D a b → ℝ) (hf : Continuous f) (j : ℕ) :
    PParabolic.Existence.Replacement.SmoothLifting D a (a + dd42Horizon a b) := by
  refine ⟨(dd42ChosenSmoothPair D hD hDb a b hab f hf).2 j,
    Set.univ,isOpen_univ,subset_univ _,?_⟩
  exact (dd42ChosenSmoothPair_spec D hD hDb a b hab f hf).2.2.1 j |>.contDiffOn

/-- An enlarged-boundary smooth lift family, its energy solutions, and a common
almost-everywhere solution bound. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd42_approximation_stage
    {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent) (D : Set (PParabolic.Space n))
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) (a b : ℝ) (hab : a < b)
    (f : {z : PParabolic.Space n × ℝ // z ∈
      (closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a b)} → ℝ)
    (hf : Continuous f) :
    ∃ e : PParabolic.Space n × ℝ → ℝ,
      ∃ G : ℕ → PParabolic.Space n × ℝ → ℝ,
      ∃ F : ℕ → PParabolic.Existence.Replacement.SmoothLifting D a (a + ((b - a) + 1)),
        Continuous e ∧
        (∀ z : {z : PParabolic.Space n × ℝ // z ∈
          (closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a b)},
          e z = f z) ∧
        (∀ j, ContDiff ℝ (⊤ : ℕ∞) (G j)) ∧
        (∀ j, (F j).toFun = G j) ∧
        TendstoUniformlyOn G e atTop
          ((closure D ×ˢ ({a} : Set ℝ)) ∪
            (frontier D ×ˢ Icc a (a + ((b - a) + 1)))) ∧
        (∀ _hDD12 : ∀ _hn' : 1 ≤ n, ∀ j : ℕ,
          ∃ S : PParabolic.BoxUnionEnergySolution p hD hDb
              (by linarith) (F j),
            ∀ S' : PParabolic.BoxUnionEnergySolution p hD hDb
                (by linarith) (F j),
              ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a + ((b - a) + 1)),
                S'.path t = S.path t,
          ∃ S : ∀ j, PParabolic.BoxUnionEnergySolution p hD hDb
              (by linarith) (F j),
            ∃ M : ℝ, 0 ≤ M ∧
              (∀ j, ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a + ((b - a) + 1)),
                ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
                  |(S j).path t x + (F j).toFun (x,t.val)| ≤ M)) := by
  let Q := Wiener.Resolutivity.Dirichlet.dd42ChosenSmoothPair D hD hDb a b hab f hf
  let F : ℕ → PParabolic.Existence.Replacement.SmoothLifting D a (a + Wiener.Resolutivity.Dirichlet.dd42Horizon a b) :=
    fun j => Wiener.Resolutivity.Dirichlet.dd42ChosenLift D hD hDb a b hab f hf j
  have hQ := Wiener.Resolutivity.Dirichlet.dd42ChosenSmoothPair_spec D hD hDb a b hab f hf
  have hconv : ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
      ∀ z ∈ Wiener.Resolutivity.Dirichlet.dd42ExtendedBoundary D a b,
        |(F j).toFun z - Q.1 z| < ε := by
    intro ε hε
    obtain ⟨J,hJ⟩ := exists_nat_gt (1 / ε)
    refine ⟨J,?_⟩
    intro j hj z hz
    have hj' : 1 / ε < (j : ℝ) := lt_of_lt_of_le hJ (by exact_mod_cast hj)
    have hj'' : 1 / ε < (j : ℝ) + 1 := by linarith
    have hfrac : 1 / ((j : ℝ) + 1) < ε :=
      (div_lt_iff₀ (by positivity : 0 < (j : ℝ) + 1)).2 (by
        nlinarith [((div_lt_iff₀ hε).mp hj'')])
    have hpoint := hQ.2.2.2.1 j z hz
    have hflift : (F j).toFun z = Q.2 j z := by
      change ((Wiener.Resolutivity.Dirichlet.dd42ChosenSmoothPair D hD hDb a b hab f hf).2 j) z = _
      rfl
    rw [hflift]
    exact lt_of_le_of_lt hpoint hfrac
  have hAfter :
      ∀ _hDD12 : ∀ _hn' : 1 ≤ n, ∀ j : ℕ,
        ∃ S : PParabolic.BoxUnionEnergySolution p hD hDb
            (Wiener.Resolutivity.Dirichlet.dd42Horizon_pos hab) (F j),
          ∀ S' : PParabolic.BoxUnionEnergySolution p hD hDb
              (Wiener.Resolutivity.Dirichlet.dd42Horizon_pos hab) (F j),
            ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a + ((b - a) + 1)), S'.path t = S.path t,
      ∃ S : ∀ j, PParabolic.BoxUnionEnergySolution p hD hDb
          (Wiener.Resolutivity.Dirichlet.dd42Horizon_pos hab) (F j),
        ∃ M : ℝ, 0 ≤ M ∧
          (∀ j, ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a + ((b - a) + 1)),
            ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
              |(S j).path t x + (F j).toFun (x,t.val)| ≤ M) := by
    intro hDD12
    let S : ∀ j, PParabolic.BoxUnionEnergySolution p hD hDb (Wiener.Resolutivity.Dirichlet.dd42Horizon_pos hab) (F j) :=
      fun j => Classical.choose (hDD12 hn j)
    have hBound := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd33_lift_boundary_bounds hn p hD hDb
      (Wiener.Resolutivity.Dirichlet.dd42Horizon_pos hab) Q.1 hQ.1.continuousOn F hconv S
    obtain ⟨M,hM,_hFbound,hSolutionBound,_hNear⟩ := hBound
    refine ⟨S,M,hM.le,?_⟩
    simpa only [Wiener.Resolutivity.Dirichlet.dd42Horizon, F, S] using hSolutionBound
  refine ⟨Q.1,Q.2,F,hQ.1,hQ.2.1,?_,?_,?_,hAfter⟩
  · exact hQ.2.2.1
  · intro j
    rfl
  · simpa only [Prod.fst, Prod.snd, Wiener.Resolutivity.Dirichlet.dd42ExtendedBoundary] using hQ.2.2.2.2

end Wiener.Resolutivity.Dirichlet

end
