/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Perron.Perron
public import PParabolic.Supersolutions.Classes
import PParabolic.Analysis.Exponent
import PParabolic.Perron.Perron.UpperMinima
import PParabolic.Perron.Perron.DenseMinimaSelection
namespace Wiener
end Wiener
namespace Wiener.PotentialTheory
end Wiener.PotentialTheory

public section
noncomputable section

namespace Wiener.PotentialTheory

open Set Filter Wiener.Comparison
open scoped Topology

/-- The source Perron upper class, with no dimension or exponent restriction. -/
@[expose] def _root_.PParabolic.Perron.Internal.PotentialTheory.upperPerronClassFull {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (f : ContinuousMap (frontier U) ℝ) :
    Set (PParabolic.Space n × ℝ → EReal) :=
  PParabolic.upperPerronClass p U f

/-- The source Perron lower class, with no dimension or exponent restriction. -/
@[expose] def _root_.PParabolic.Perron.Internal.PotentialTheory.lowerPerronClassFull {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (f : ContinuousMap (frontier U) ℝ) :
    Set (PParabolic.Space n × ℝ → EReal) :=
  PParabolic.lowerPerronClass p U f

/-- The literal extended-real infimum of the full-range upper class. -/
@[expose] noncomputable def _root_.PParabolic.Perron.Internal.PotentialTheory.upperPerronEnvelopeFull {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (f : ContinuousMap (frontier U) ℝ)
    (z : PParabolic.Space n × ℝ) : EReal :=
  PParabolic.upperPerronEnvelope p U f z

/-- The literal extended-real supremum of the full-range lower class. -/
@[expose] noncomputable def _root_.PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelopeFull {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (f : ContinuousMap (frontier U) ℝ)
    (z : PParabolic.Space n × ℝ) : EReal :=
  PParabolic.lowerPerronEnvelope p U f z

/-- A dense Perron witness family obtained from upper-minima and dense-selection
results for the same data and upper envelope. -/
theorem _root_.PParabolic.Perron.Internal.PotentialTheory.upper_perron_dense_minima_dp21_staged {n : ℕ} (_hn : 1 ≤ n)
    (p : PParabolic.Exponent) (U : Set (PParabolic.Space n × ℝ)) (hUne : U.Nonempty)
    (hU : IsOpen U) (hUbdd : Bornology.IsBounded U)
    (f : ContinuousMap (frontier U) ℝ) (Q : Set (PParabolic.Space n × ℝ))
    (hQne : Q.Nonempty) (hQopen : IsOpen Q) (hQU : Q ⊆ U) :
    ∃ m M : ℝ,
      (∃ ζ : frontier U, f ζ = m ∧ ∀ ξ : frontier U, m ≤ f ξ) ∧
      (∃ ζ : frontier U, f ζ = M ∧ ∀ ξ : frontier U, f ξ ≤ M) ∧
      ∃ q : ℕ → Q, DenseRange q ∧
        ∃ u : ℕ → PParabolic.Space n × ℝ → EReal,
          (∀ j, u j ∈ PParabolic.Perron.Internal.PotentialTheory.upperPerronClassFull p U f ∧
            ∀ z ∈ U, (m : EReal) ≤ u j z ∧ u j z ≤ (M : EReal)) ∧
          (∀ z, Antitone (fun j => u j z)) ∧
          ∀ i, Tendsto (fun j => u j (q i).1) atTop
            (𝓝 (PParabolic.Perron.Internal.PotentialTheory.upperPerronEnvelopeFull p U f (q i).1)) := by
  classical
  obtain ⟨m, M, hmEx, hmAll, hMEx, hMAll, _hMClass, _hLower,
    _hPairMin, _hFiniteMin, _hCap, _hEnvelopeBounds, _hEnvelopeInf⟩ :=
      PParabolic.Perron.Internal.PotentialTheory.upper_perron_finite_minima_source _hn p U hUne hU hUbdd f
  obtain ⟨m', M', hmExt', hMExt', q, r, w, u, hq, hr,
    _hw, _hRemainderFiniteness, _hu0, _hus, _huEntry, _hStepDown,
    hu, hAnti, hLimit⟩ :=
      PParabolic.Perron.Internal.PotentialTheory.upper_perron_dense_minima_selection _hn p U hUne hU hUbdd f Q
        hQne hQopen hQU
  have hmEq : m' = m := by
    rcases hmEx with ⟨ζ, hζ⟩
    rcases hmExt' with ⟨ζ', hζ', hmLower'⟩
    have h₁ : m ≤ m' := by rw [← hζ']; exact hmAll ζ'
    have h₂ : m' ≤ m := by rw [← hζ]; exact hmLower' ζ
    linarith
  have hMEq : M' = M := by
    rcases hMEx with ⟨ζ, hζ⟩
    rcases hMExt' with ⟨ζ', hζ', hMUpper'⟩
    have h₁ : M' ≤ M := by rw [← hζ']; exact hMAll ζ'
    have h₂ : M ≤ M' := by rw [← hζ]; exact hMUpper' ζ
    linarith
  subst m'
  subst M'
  rcases hmEx with ⟨ζm, hζm⟩
  rcases hMEx with ⟨ζM, hζM⟩
  refine ⟨m, M, ⟨ζm, hζm, hmAll⟩, ⟨ζM, hζM, hMAll⟩, q, hq, u,
    ?_, hAnti, hLimit⟩
  intro j
  exact ⟨(hu j).1,
    fun z hz => ⟨((hu j).2 z hz).1, ((hu j).2 z hz).2.1⟩⟩

end Wiener.PotentialTheory
end
