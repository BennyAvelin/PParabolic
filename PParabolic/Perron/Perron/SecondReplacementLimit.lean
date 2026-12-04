/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
import PParabolic.Analysis.Exponent
import PParabolic.Analysis.Euclidean
import PParabolic.Supersolutions.Classes
public import PParabolic.Perron.Perron.EnvelopeOrderAndFiniteness
import PParabolic.Equation.Weak.OpenDomain
import PParabolic.Perron.Perron.ConstantClassMembers
import PParabolic.Perron.Perron.BoundedOpenComparison
import PParabolic.Perron.Perron.LowerPoissonModification
public import PParabolic.Perron.Perron.DenseUpperEnvelopeMinima
import PParabolic.Perron.Perron.FirstReplacementLimit
import PParabolic.Perron.Perron.UpperMinima
import PParabolic.Perron.Perron.UpperCompetitorBounds
import PParabolic.Obstacle.Resolutivity.Perron.BoundedMonotoneSolutionLimit
import PParabolic.Perron.Perron.RealClassAdapter
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Perron
end Wiener.Resolutivity.Perron

public section
noncomputable section

open Filter Set Wiener Wiener.Comparison Wiener.LocalEnergy.Weak
open Wiener.PotentialTheory
open scoped Topology

namespace Wiener.Resolutivity.Perron

/- The full-range names in the first-replacement theorem are definitionally
equal to the primed Perron definitions. -/
local syntax "GivenFamily[" term "," term "," term "," term "," term "," term "," term "," term "," term "," term "," term "," term "]" : term
local macro_rules
  | `(GivenFamily[$_n, $p, $U, $f, $_a, $_d, $_s, $_b, $m, $M, $q, $u]) => `(
  (∃ ζ : frontier $U, $f ζ = $m) ∧ (∀ ζ, $m ≤ $f ζ) ∧
  (∃ ζ : frontier $U, $f ζ = $M) ∧ (∀ ζ, $f ζ ≤ $M) ∧
  DenseRange $q ∧
  (∀ j, $u j ∈ _root_.PParabolic.upperPerronClass $p $U $f ∧
    ∀ z ∈ $U, ($m : EReal) ≤ $u j z ∧ $u j z ≤ ($M : EReal)) ∧
  (∀ j z, z ∈ $U → $u (j + 1) z ≤ $u j z) ∧
  (∀ i, Tendsto (fun j => $u j ($q i).1) atTop
    (𝓝 (_root_.PParabolic.upperPerronEnvelope $p $U $f ($q i).1)))
  )

local syntax "GivenOperator[" term "," term "," term "," term "," term "," term "," term "," term "]" : term
local macro_rules
  | `(GivenOperator[$_n, $p, $U, $a, $d, $s, $b, $P]) => `(
  (∀ w, _root_.PParabolic.IsSuperparabolic $p $U (fun z => ($P w z : EReal)) ∧
    (∃ C : ℝ, ∀ z ∈ $U, |$P w z| ≤ C) ∧
    (∀ z ∈ $U, $P w z ≤ w.1 z) ∧
    (∀ z ∈ $U, z ∉ _root_.PParabolic.Analysis.Comparison.spatialBox $a $d ×ˢ Ioc $s $b → $P w z = w.1 z) ∧
    _root_.PParabolic.IsPParabolic $p (_root_.PParabolic.Analysis.Comparison.comparisonBox $a $d $s $b) ($P w)) ∧
  (∀ w₁ w₂, (∀ z ∈ $U, w₁.1 z ≤ w₂.1 z) →
    ∀ z ∈ $U, $P w₁ z ≤ $P w₂ z) ∧
  (Bornology.IsBounded $U → ∀ (g : ContinuousMap (frontier $U) ℝ) w,
    (fun z => (w.1 z : EReal)) ∈ _root_.PParabolic.upperPerronClass $p $U g →
    (fun z => ($P w z : EReal)) ∈ _root_.PParabolic.upperPerronClass $p $U g) ∧
  (∀ w x, x ∈ _root_.PParabolic.Analysis.Comparison.spatialBox $a $d →
    Tendsto (fun t : ℝ => $P w (x,t)) (𝓝[Iio $b] $b)
      (𝓝 ($P w (x,$b))))
  )

local syntax "DP21FamilyInput[" term "," term "," term "," term "," term "," term "," term "," term "]" : term
local macro_rules
  | `(DP21FamilyInput[$_n, $p, $U, $f, $m, $M, $q, $u]) => `(
  (∃ ζ : frontier $U, $f ζ = $m ∧ ∀ ξ : frontier $U, $m ≤ $f ξ) ∧
  (∃ ζ : frontier $U, $f ζ = $M ∧ ∀ ξ : frontier $U, $f ξ ≤ $M) ∧
  DenseRange $q ∧
  (∀ j, $u j ∈ _root_.PParabolic.Perron.Internal.PotentialTheory.upperPerronClassFull $p $U $f ∧
    ∀ z ∈ $U, ($m : EReal) ≤ $u j z ∧ $u j z ≤ ($M : EReal)) ∧
  (∀ z, Antitone (fun j => $u j z)) ∧
  ∀ i, Tendsto (fun j => $u j ($q i).1) atTop
    (𝓝 (_root_.PParabolic.Perron.Internal.PotentialTheory.upperPerronEnvelopeFull $p $U $f ($q i).1))
  )

local syntax "UpperMinimaResult[" term "," term "," term "," term "]" : term
local macro_rules
  | `(UpperMinimaResult[$n, $p, $U, $f]) => `(
  ∃ m M : ℝ,
    (∃ ζ : frontier $U, $f ζ = m) ∧
    (∀ ζ : frontier $U, m ≤ $f ζ) ∧
    (∃ ζ : frontier $U, $f ζ = M) ∧
    (∀ ζ : frontier $U, $f ζ ≤ M) ∧
    (fun _ : _root_.PParabolic.Space $n × ℝ => (M : EReal)) ∈ _root_.PParabolic.upperPerronClass $p $U $f ∧
    (∀ v : _root_.PParabolic.upperPerronClass $p $U $f, ∀ z ∈ $U,
      (m : EReal) ≤ v.1 z) ∧
    (∀ v : _root_.PParabolic.Space $n × ℝ → EReal, v ∈ _root_.PParabolic.upperPerronClass $p $U $f →
      ∀ w : _root_.PParabolic.Space $n × ℝ → EReal, w ∈ _root_.PParabolic.upperPerronClass $p $U $f →
        (fun z => min (v z) (w z)) ∈ _root_.PParabolic.upperPerronClass $p $U $f ∧
        $U ⊆ closure
          ({z | z ∈ $U ∧ v z ≠ ⊤} ∪ {z | z ∈ $U ∧ w z ≠ ⊤}) ∧
        (∀ a b : ℝ,
          (∀ z ∈ $U, (a : EReal) ≤ v z) →
          (∀ z ∈ $U, (b : EReal) ≤ w z) →
          ∀ z ∈ $U, ((min a b : ℝ) : EReal) ≤ min (v z) (w z)) ∧
        LowerSemicontinuousOn (fun z => min (v z) (w z)) $U ∧
        (∀ z ∈ $U, min (v z) (w z) ≠ ⊥) ∧
        $U ⊆ closure {z | z ∈ $U ∧ min (v z) (w z) ≠ ⊤} ∧
        (∀ (a b : _root_.PParabolic.Space $n) (s t : ℝ), (∀ i, a i < b i) → s < t →
          closure (_root_.PParabolic.Analysis.Comparison.comparisonBox a b s t) ⊆ $U →
          ∀ h : _root_.PParabolic.Space $n × ℝ → ℝ,
            ContinuousOn h (closure (_root_.PParabolic.Analysis.Comparison.comparisonBox a b s t)) →
            _root_.PParabolic.IsPParabolic $p (_root_.PParabolic.Analysis.Comparison.comparisonBox a b s t) h →
            (∀ z ∈ _root_.PParabolic.Analysis.Comparison.comparisonBoundary a b s t,
              (h z : EReal) ≤ min (v z) (w z)) →
            ∀ z ∈ _root_.PParabolic.Analysis.Comparison.comparisonBox a b s t,
              (h z : EReal) ≤ min (v z) (w z)) ∧
        (∀ ζ : frontier $U,
          Filter.liminf (fun z : _root_.PParabolic.Space $n × ℝ => min (v z) (w z))
            (𝓝[$U] (ζ : _root_.PParabolic.Space $n × ℝ)) ≥ ($f ζ : EReal))) ∧
    (∀ v : _root_.PParabolic.Space $n × ℝ → EReal, v ∈ _root_.PParabolic.upperPerronClass $p $U $f →
      ∀ vs : List (_root_.PParabolic.Space $n × ℝ → EReal),
        (∀ w ∈ vs, w ∈ _root_.PParabolic.upperPerronClass $p $U $f) →
        vs.foldl (fun a b z => min (a z) (b z)) v ∈
          _root_.PParabolic.upperPerronClass $p $U $f ∧
        LowerSemicontinuousOn
          (vs.foldl (fun a b z => min (a z) (b z)) v) $U ∧
        (∀ z ∈ $U, vs.foldl (fun a b z => min (a z) (b z)) v z ≠ ⊥) ∧
        $U ⊆ closure {z | z ∈ $U ∧
          vs.foldl (fun a b z => min (a z) (b z)) v z ≠ ⊤} ∧
        (∀ (a b : _root_.PParabolic.Space $n) (s t : ℝ), (∀ i, a i < b i) → s < t →
          closure (_root_.PParabolic.Analysis.Comparison.comparisonBox a b s t) ⊆ $U →
          ∀ h : _root_.PParabolic.Space $n × ℝ → ℝ,
            ContinuousOn h (closure (_root_.PParabolic.Analysis.Comparison.comparisonBox a b s t)) →
            _root_.PParabolic.IsPParabolic $p (_root_.PParabolic.Analysis.Comparison.comparisonBox a b s t) h →
            (∀ z ∈ _root_.PParabolic.Analysis.Comparison.comparisonBoundary a b s t,
              (h z : EReal) ≤
                vs.foldl (fun a b z => min (a z) (b z)) v z) →
            ∀ z ∈ _root_.PParabolic.Analysis.Comparison.comparisonBox a b s t,
              (h z : EReal) ≤
                vs.foldl (fun a b z => min (a z) (b z)) v z) ∧
        (∀ ζ : frontier $U,
          Filter.liminf
            (fun z : _root_.PParabolic.Space $n × ℝ =>
              vs.foldl (fun a b z => min (a z) (b z)) v z)
            (𝓝[$U] (ζ : _root_.PParabolic.Space $n × ℝ)) ≥ ($f ζ : EReal))) ∧
    (∀ v : _root_.PParabolic.Space $n × ℝ → EReal, v ∈ _root_.PParabolic.upperPerronClass $p $U $f →
      (fun z => min (v z) (M : EReal)) ∈ _root_.PParabolic.upperPerronClass $p $U $f ∧
      ∀ z ∈ $U,
        (m : EReal) ≤ min (v z) (M : EReal) ∧
        min (v z) (M : EReal) ≤ (M : EReal) ∧
        min (v z) (M : EReal) ≤ v z) ∧
    (∀ z ∈ $U,
      (m : EReal) ≤ _root_.PParabolic.upperPerronEnvelope $p $U $f z ∧
      _root_.PParabolic.upperPerronEnvelope $p $U $f z ≤ (M : EReal) ∧
      _root_.PParabolic.upperPerronEnvelope $p $U $f z ≠ ⊥ ∧
      _root_.PParabolic.upperPerronEnvelope $p $U $f z ≠ ⊤) ∧
    (∀ z ∈ $U,
      _root_.PParabolic.upperPerronEnvelope $p $U $f z =
        ⨅ v : {v : _root_.PParabolic.Space $n × ℝ → EReal //
          v ∈ _root_.PParabolic.upperPerronClass $p $U $f ∧
          ∀ y ∈ $U, (m : EReal) ≤ v y ∧ v y ≤ (M : EReal)}, v.1 z)
  )

local syntax "SecondReplacementResult[" term "," term "," term "," term "," term "," term "," term "," term "," term "," term "," term "," term "," term "]" : term
local macro_rules
  | `(SecondReplacementResult[$n, $p, $U, $f, $a, $d, $s, $b, $m, $M, $q, $u, $P]) => `(
  GivenFamily[$n, $p, $U, $f, $a, $d, $s, $b, $m, $M, $q, $u] ∧
  GivenOperator[$n, $p, $U, $a, $d, $s, $b, $P] ∧
        ∃ h : _root_.PParabolic.Space $n × ℝ → ℝ,
          _root_.PParabolic.IsPParabolic $p (_root_.PParabolic.Analysis.Comparison.comparisonBox $a $d $s $b) h ∧
          (∀ z, z ∈ _root_.PParabolic.Analysis.Comparison.comparisonBox $a $d $s $b → $m ≤ h z ∧ h z ≤ $M) ∧
          (∀ z, z ∈ _root_.PParabolic.Analysis.Comparison.comparisonBox $a $d $s $b →
            _root_.PParabolic.upperPerronEnvelope $p $U $f z ≤ (h z : EReal)) ∧
          (∀ i, (h ($q i).1 : EReal) =
            _root_.PParabolic.upperPerronEnvelope $p $U $f ($q i).1) ∧
            ∃ w₀ : ℕ → {g : _root_.PParabolic.Space $n × ℝ → ℝ //
                  _root_.PParabolic.IsSuperparabolic $p $U (fun z => (g z : EReal)) ∧
                  (∃ C : ℝ, ∀ z ∈ $U, |g z| ≤ C)},
              (∀ j z, z ∈ $U → ((w₀ j).1 z : EReal) = $u j z) ∧
              (∀ j, _root_.PParabolic.IsPParabolic $p (_root_.PParabolic.Analysis.Comparison.comparisonBox $a $d $s $b) ($P (w₀ j))) ∧
              ∃ h₀ : _root_.PParabolic.Space $n × ℝ → ℝ,
                _root_.PParabolic.IsPParabolic $p (_root_.PParabolic.Analysis.Comparison.comparisonBox $a $d $s $b) h₀ ∧
                (∀ K : Set (_root_.PParabolic.Space $n × ℝ), IsCompact K →
                  K ⊆ _root_.PParabolic.Analysis.Comparison.comparisonBox $a $d $s $b →
                  TendstoUniformlyOn (fun j => $P (w₀ j)) h₀ atTop K) ∧
                (∀ z, z ∈ _root_.PParabolic.Analysis.Comparison.comparisonBox $a $d $s $b →
                  h₀ z = ⨅ j, $P (w₀ j) z) ∧
                (∀ z, z ∈ _root_.PParabolic.Analysis.Comparison.comparisonBox $a $d $s $b → h₀ z = h z) ∧
            (∀ v : _root_.PParabolic.Space $n × ℝ → EReal, v ∈ _root_.PParabolic.upperPerronClass $p $U $f →
              let vM := fun z => min (v z) ($M : EReal)
              let t := fun j z => min ($u j z) (vM z)
              (vM ∈ _root_.PParabolic.upperPerronClass $p $U $f ∧
                ∀ z ∈ $U,
                  ($m : EReal) ≤ vM z ∧ vM z ≤ ($M : EReal) ∧ vM z ≤ v z) ∧
              (∀ j, t j ∈ _root_.PParabolic.upperPerronClass $p $U $f ∧
                ∀ z ∈ $U,
                  _root_.PParabolic.upperPerronEnvelope $p $U $f z ≤ t j z ∧
                  ($m : EReal) ≤ t j z ∧ t j z ≤ ($M : EReal) ∧
                  t j z ≤ $u j z ∧ t j z ≤ vM z) ∧
              (∀ j z, z ∈ $U → t (j + 1) z ≤ t j z) ∧
              ∃ w : ℕ → {g : _root_.PParabolic.Space $n × ℝ → ℝ //
                    _root_.PParabolic.IsSuperparabolic $p $U (fun z => (g z : EReal)) ∧
                    (∃ C : ℝ, ∀ z ∈ $U, |g z| ≤ C)},
                (∀ j z, z ∈ $U → ((w j).1 z : EReal) = t j z) ∧
                (∀ j,
                  (fun z => (($P (w j) z : ℝ) : EReal)) ∈
                    _root_.PParabolic.upperPerronClass $p $U $f ∧
                  _root_.PParabolic.IsPParabolic $p (_root_.PParabolic.Analysis.Comparison.comparisonBox $a $d $s $b) ($P (w j)) ∧
                  ∀ z ∈ $U,
                    _root_.PParabolic.upperPerronEnvelope $p $U $f z ≤
                      ($P (w j) z : EReal) ∧
                    ($P (w j) z : EReal) ≤ t j z ∧
                    ($P (w j) z : EReal) ≤ $u j z ∧
                    ($P (w j) z : EReal) ≤ vM z) ∧
                (∀ j k, j ≤ k → ∀ z ∈ $U, $P (w k) z ≤ $P (w j) z) ∧
                ∃ h_v : _root_.PParabolic.Space $n × ℝ → ℝ,
                  _root_.PParabolic.IsPParabolic $p (_root_.PParabolic.Analysis.Comparison.comparisonBox $a $d $s $b) h_v ∧
                  (∀ K : Set (_root_.PParabolic.Space $n × ℝ), IsCompact K →
                    K ⊆ _root_.PParabolic.Analysis.Comparison.comparisonBox $a $d $s $b →
                    TendstoUniformlyOn (fun j => $P (w j)) h_v atTop K) ∧
                  (∀ z, z ∈ _root_.PParabolic.Analysis.Comparison.comparisonBox $a $d $s $b →
                    h_v z = ⨅ j, $P (w j) z) ∧
                  (∀ i, (h_v ($q i).1 : EReal) =
                    _root_.PParabolic.upperPerronEnvelope $p $U $f ($q i).1) ∧
                  (∀ z, z ∈ _root_.PParabolic.Analysis.Comparison.comparisonBox $a $d $s $b → h_v z = h z) ∧
                  (∀ z, z ∈ _root_.PParabolic.Analysis.Comparison.comparisonBox $a $d $s $b →
                    (h z : EReal) ≤ vM z ∧ vM z ≤ v z)) ∧
          ∀ z, z ∈ _root_.PParabolic.Analysis.Comparison.comparisonBox $a $d $s $b →
            (h z : EReal) ≤ _root_.PParabolic.upperPerronEnvelope $p $U $f z ∧
              (h z : EReal) = _root_.PParabolic.upperPerronEnvelope $p $U $f z
  )

private theorem interval_abs_bound {n : ℕ} {U : Set (PParabolic.Space n × ℝ)}
    {m M : ℝ} {g : PParabolic.Space n × ℝ → ℝ}
    (hlo : ∀ z ∈ U, m ≤ g z) (hhi : ∀ z ∈ U, g z ≤ M) :
    ∀ z ∈ U, |g z| ≤ max |m| |M| := by
  intro z hz
  apply abs_le.mpr
  constructor
  · calc
      -max |m| |M| ≤ -|m| := neg_le_neg (le_max_left |m| |M|)
      _ ≤ m := neg_abs_le m
      _ ≤ g z := hlo z hz
  · exact (hhi z hz).trans (le_trans (le_abs_self M) (le_max_right |m| |M|))

/-- Assuming a dense Perron witness family (`hDP21`) and a replacement operator
(`hDP1`), construct the second Perron replacement using the first replacement
limit and the upper-minima theorem. -/
theorem _root_.PParabolic.Perron.Internal.Resolutivity.Perron.second_replacement_limit_of_staged_inputs {n : ℕ}
    (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (hUne : U.Nonempty)
    (hUbdd : Bornology.IsBounded U)
    (f : ContinuousMap (frontier U) ℝ)
    (a d : PParabolic.Space n) (_had : ∀ i, a i < d i) (s b : ℝ) (_hsb : s < b)
    (hQ : closure (PParabolic.Analysis.Comparison.comparisonBox a d s b) ⊆ U)
    (m M : ℝ)
    (q : ℕ → {z : PParabolic.Space n × ℝ // z ∈ PParabolic.Analysis.Comparison.comparisonBox a d s b})
    (u : ℕ → PParabolic.Space n × ℝ → EReal)
    (hDP21 : DP21FamilyInput[n, p, U, f, m, M, q, u])
    (P : {v : PParabolic.Space n × ℝ → ℝ //
      PParabolic.IsSuperparabolic p U (fun z => (v z : EReal)) ∧
      (∃ C : ℝ, ∀ z ∈ U, |v z| ≤ C)} → PParabolic.Space n × ℝ → ℝ)
    (hDP1 : GivenOperator[n, p, U, a, d, s, b, P]) :
    SecondReplacementResult[n, p, U, f, a, d, s, b, m, M, q, u, P] := by
  classical
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.comparisonBox a d s b
  have hQopen : IsOpen Q := (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen a d).prod isOpen_Ioo
  have hQsub : Q ⊆ U := subset_closure.trans hQ
  have hDP21Source := hDP21
  rcases hDP21 with ⟨hmBundle, hMBundle, hq, huBounds, huAntitone, huDense⟩
  rcases hmBundle with ⟨ζm, hζm, hmLower⟩
  rcases hMBundle with ⟨ζM, hζM, hMUpper⟩
  have hmAtt : ∃ ζ : frontier U, f ζ = m := ⟨ζm, hζm⟩
  have hMAtt : ∃ ζ : frontier U, f ζ = M := ⟨ζM, hζM⟩
  have huDecrease : ∀ j z, z ∈ U → u (j + 1) z ≤ u j z := by
    intro j z _hz
    exact huAntitone z (Nat.le_succ j)
  have hDP21Output : GivenFamily[n, p, U, f, a, d, s, b, m, M, q, u] := by
    exact ⟨hmAtt, hmLower, hMAtt, hMUpper, hq, huBounds, huDecrease, huDense⟩
  obtain ⟨mComp, hmCompAtt, hmCompLower, hCompConstant, hCompBounds⟩ :=
    PParabolic.Perron.Internal.PotentialTheory.upper_perron_competitor_lower_bound_source
      hn p U hUne hU hUbdd f
  have hmEqComp : m = mComp := by
    apply le_antisymm
    · obtain ⟨ζ, hζ⟩ := hmCompAtt
      exact (hmLower ζ).trans_eq hζ
    · obtain ⟨ζ, hζ⟩ := hmAtt
      exact (hmCompLower ζ).trans_eq hζ
  have hUpperCompetitor :
      (∃ ζ : frontier U, f ζ = m) ∧
      (∀ ζ : frontier U, m ≤ f ζ) ∧
      (fun _ : PParabolic.Space n × ℝ => (m : EReal)) ∈
        PParabolic.lowerPerronClass p U f ∧
      ∀ v ∈ PParabolic.upperPerronClass p U f, ∀ z ∈ U, (m : EReal) ≤ v z := by
    refine ⟨hmAtt, hmLower, ?_, ?_⟩
    · simpa [hmEqComp] using hCompConstant
    · intro v hv z hz
      have h := hCompBounds v hv z hz
      simpa [hmEqComp] using h
  have hFirstResult :=
    PParabolic.Perron.Internal.Resolutivity.Perron.first_replacement_limit_for_given_family hn p U hU hUne hUbdd f
      a d _had s b _hsb hQ m M q u hDP21Source P hDP1 hUpperCompetitor
  have hUpperMinimaResult :=
    PParabolic.Perron.Internal.PotentialTheory.upper_perron_finite_minima_source hn p U hUne hU hUbdd f
  obtain ⟨_hFamily, _hOperator, _hmClass, _hmBound, w, hwClass, hwBounds,
      hwu, hseq, hseqEq, _hseqBounds, hseqParabolic, _hseqDecrease,
      h, hParabolic, hhBounds, hhUniform, hhInfimum, hhLower, hhDense⟩ := hFirstResult
  obtain ⟨m', M', hm'Att, hm'Lower, hM'Att, hM'Upper,
      hMClass, hMinLower, hMinPair, _hFiniteList, hTrunc,
      hEnvBounds, _hEnvInf⟩ := hUpperMinimaResult
  have hmEq : m' = m := by
    apply le_antisymm
    · obtain ⟨ζ, hζ⟩ := hmAtt
      rw [← hζ]
      exact hm'Lower ζ
    · obtain ⟨ζ, hζ⟩ := hm'Att
      rw [← hζ]
      exact hmLower ζ
  have hMEq : M' = M := by
    apply le_antisymm
    · obtain ⟨ζ, hζ⟩ := hM'Att
      rw [← hζ]
      exact hMUpper ζ
    · obtain ⟨ζ, hζ⟩ := hMAtt
      rw [← hζ]
      exact hM'Upper ζ
  have hTruncSame (v : PParabolic.Space n × ℝ → EReal)
      (hv : v ∈ PParabolic.upperPerronClass p U f) :
      (fun z => min (v z) (M : EReal)) ∈ PParabolic.upperPerronClass p U f ∧
        ∀ z ∈ U,
          (m : EReal) ≤ min (v z) (M : EReal) ∧
          min (v z) (M : EReal) ≤ (M : EReal) ∧
          min (v z) (M : EReal) ≤ v z := by
    simpa [hmEq, hMEq] using hTrunc v hv
  have hMinimaEnvelopeBounds : ∀ z ∈ U,
      (m : EReal) ≤ PParabolic.upperPerronEnvelope p U f z ∧
      PParabolic.upperPerronEnvelope p U f z ≤ (M : EReal) := by
    intro z hz
    have hpair :
        (m' : EReal) ≤ PParabolic.upperPerronEnvelope p U f z ∧
        PParabolic.upperPerronEnvelope p U f z ≤ (M' : EReal) :=
      ⟨(hEnvBounds z hz).1, (hEnvBounds z hz).2.1⟩
    simpa [hmEq, hMEq] using hpair
  have hMinPairSame (v : PParabolic.Space n × ℝ → EReal)
      (hv : v ∈ PParabolic.upperPerronClass p U f)
      (v' : PParabolic.Space n × ℝ → EReal)
      (hv' : v' ∈ PParabolic.upperPerronClass p U f) := by
    simpa [hmEq, hMEq] using hMinPair v hv v' hv'
  have hPForall := hDP1.1
  have hPOrder := hDP1.2.1
  have hPClass := hDP1.2.2.1
  have hPClassFor (w₀ : {g : PParabolic.Space n × ℝ → ℝ //
      PParabolic.IsSuperparabolic p U (fun z => (g z : EReal)) ∧
      (∃ C : ℝ, ∀ z ∈ U, |g z| ≤ C)})
      (hw₀ : PParabolic.IsSuperparabolic p U (fun z => (w₀.1 z : EReal)) ∧
        (∃ c : ℝ, ∀ z ∈ U, (c : EReal) ≤ w₀.1 z) ∧
        ∀ ζ : frontier U,
          (f ζ : EReal) ≤
            Filter.liminf (fun z : PParabolic.Space n × ℝ => (w₀.1 z : EReal))
              (𝓝[U] (ζ : PParabolic.Space n × ℝ))) :
      (fun z => ((P w₀ z : ℝ) : EReal)) ∈ PParabolic.upperPerronClass p U f := by
    have hout := hPClass hUbdd f w₀ hw₀
    exact hout
  have hseqIsP : hseq = fun j z => P (w j) z := by
    funext j z
    exact hseqEq j z

  have hSecondFor (v : PParabolic.Space n × ℝ → EReal)
      (hv : v ∈ PParabolic.upperPerronClass p U f) :
      let vM := fun z => min (v z) (M : EReal)
      let t := fun j z => min (u j z) (vM z)
      (vM ∈ PParabolic.upperPerronClass p U f ∧
        ∀ z ∈ U,
          (m : EReal) ≤ vM z ∧ vM z ≤ (M : EReal) ∧ vM z ≤ v z) ∧
      (∀ j, t j ∈ PParabolic.upperPerronClass p U f ∧
        ∀ z ∈ U,
          PParabolic.upperPerronEnvelope p U f z ≤ t j z ∧
          (m : EReal) ≤ t j z ∧ t j z ≤ (M : EReal) ∧
          t j z ≤ u j z ∧ t j z ≤ vM z) ∧
      (∀ j z, z ∈ U → t (j + 1) z ≤ t j z) ∧
      ∃ w : ℕ → {g : PParabolic.Space n × ℝ → ℝ //
            PParabolic.IsSuperparabolic p U (fun z => (g z : EReal)) ∧
            (∃ C : ℝ, ∀ z ∈ U, |g z| ≤ C)},
        (∀ j z, z ∈ U → ((w j).1 z : EReal) = t j z) ∧
        (∀ j,
          (fun z => ((P (w j) z : ℝ) : EReal)) ∈
            PParabolic.upperPerronClass p U f ∧
          PParabolic.IsPParabolic p Q (P (w j)) ∧
          ∀ z ∈ U,
            PParabolic.upperPerronEnvelope p U f z ≤
              (P (w j) z : EReal) ∧
            (P (w j) z : EReal) ≤ t j z ∧
            (P (w j) z : EReal) ≤ u j z ∧
            (P (w j) z : EReal) ≤ vM z) ∧
        (∀ j k, j ≤ k → ∀ z ∈ U, P (w k) z ≤ P (w j) z) ∧
        ∃ h_v : PParabolic.Space n × ℝ → ℝ,
          PParabolic.IsPParabolic p Q h_v ∧
          (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ Q →
            TendstoUniformlyOn (fun j => P (w j)) h_v atTop K) ∧
          (∀ z, z ∈ Q → h_v z = ⨅ j, P (w j) z) ∧
          (∀ i, (h_v (q i).1 : EReal) =
            PParabolic.upperPerronEnvelope p U f (q i).1) ∧
          (∀ z, z ∈ Q → h_v z = h z) ∧
          (∀ z, z ∈ Q → (h z : EReal) ≤ vM z ∧ vM z ≤ v z) := by
    dsimp only
    let vM : PParabolic.Space n × ℝ → EReal := fun z => min (v z) (M : EReal)
    let t : ℕ → PParabolic.Space n × ℝ → EReal := fun j z => min (u j z) (vM z)
    have hvM := hTruncSame v hv
    refine ⟨?_, ?_⟩
    · refine ⟨hvM.1, ?_⟩
      intro z hz
      exact hvM.2 z hz
    · refine ⟨?_, ?_⟩
      · intro j
        have htClass (j : ℕ) : t j ∈ PParabolic.upperPerronClass p U f :=
          (hMinPairSame (u j) (huBounds j).1 vM hvM.1).1
        have htProps (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ U) :
            PParabolic.upperPerronEnvelope p U f z ≤ t j z ∧
            (m : EReal) ≤ t j z ∧ t j z ≤ (M : EReal) ∧
            t j z ≤ u j z ∧ t j z ≤ vM z := by
          have hUj := (huBounds j).2 z hz
          have hVm := hvM.2 z hz
          have henv : PParabolic.upperPerronEnvelope p U f z ≤ t j z := by
            change (⨅ x : PParabolic.upperPerronClass p U f, x.1 z) ≤ t j z
            exact iInf_le (fun x : PParabolic.upperPerronClass p U f => x.1 z)
              ⟨t j, htClass j⟩
          refine ⟨henv, ?_, ?_, min_le_left _ _, min_le_right _ _⟩
          · calc
              (m : EReal) = min (m : EReal) (m : EReal) := (min_self _).symm
              _ ≤ min (u j z) (vM z) := min_le_min hUj.1 hVm.1
          · exact (min_le_left _ _).trans hUj.2
        exact ⟨htClass j, fun z hz => htProps j z hz⟩
      · refine ⟨?_, ?_⟩
        · intro j z hz
          exact min_le_min (huDecrease j z hz) le_rfl
        · -- The same replacement operator is used on the truncated sequence.
          let C₂ : ℝ := max |m| |M|
          have hC₂ : 0 ≤ C₂ := le_trans (abs_nonneg m) (le_max_left |m| |M|)
          have htClass (j : ℕ) : t j ∈ PParabolic.upperPerronClass p U f :=
            (hMinPairSame (u j) (huBounds j).1 vM hvM.1).1
          have htProps (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ U) :
              PParabolic.upperPerronEnvelope p U f z ≤ t j z ∧
              (m : EReal) ≤ t j z ∧ t j z ≤ (M : EReal) ∧
              t j z ≤ u j z ∧ t j z ≤ vM z := by
            have hUj := (huBounds j).2 z hz
            have hVm := hvM.2 z hz
            have henv : PParabolic.upperPerronEnvelope p U f z ≤ t j z := by
              change (⨅ x : PParabolic.upperPerronClass p U f, x.1 z) ≤ t j z
              exact iInf_le (fun x : PParabolic.upperPerronClass p U f => x.1 z)
                ⟨t j, htClass j⟩
            refine ⟨henv, ?_, ?_, min_le_left _ _, min_le_right _ _⟩
            · calc
                (m : EReal) = min (m : EReal) (m : EReal) := (min_self _).symm
                _ ≤ min (u j z) (vM z) := min_le_min hUj.1 hVm.1
            · exact (min_le_left _ _).trans hUj.2
          have hRawClass (j : ℕ) :
              PParabolic.IsSuperparabolic p U (t j) ∧
              (∃ c : ℝ, ∀ z ∈ U, (c : EReal) ≤ t j z) ∧
              ∀ ζ : frontier U,
                (f ζ : EReal) ≤ Filter.liminf (t j)
                  (𝓝[U] (ζ : PParabolic.Space n × ℝ)) := by
            exact htClass j
          have hRealRep (j : ℕ) :=
            PParabolic.Perron.Internal.PotentialTheory.bounded_upper_perron_real_representative_full p U f (t j)
              (hRawClass j) m M (fun z hz =>
                ⟨(htProps j z hz).2.1, (htProps j z hz).2.2.1⟩)
          have hRealBounds (j : ℕ) : ∀ z ∈ U,
              m ≤ (t j z).toReal ∧ (t j z).toReal ≤ M :=
            hRealRep j |>.2.2
          have hWBound (j : ℕ) : ∀ z ∈ U,
              |(t j z).toReal| ≤ C₂ :=
            Wiener.Resolutivity.Perron.interval_abs_bound (fun z hz => (hRealBounds j z hz).1)
              (fun z hz => (hRealBounds j z hz).2)
          let w : ℕ → {g : PParabolic.Space n × ℝ → ℝ //
                PParabolic.IsSuperparabolic p U (fun z => (g z : EReal)) ∧
                (∃ C : ℝ, ∀ z ∈ U, |g z| ≤ C)} := fun j =>
            ⟨fun z => (t j z).toReal,
              ⟨(hRealRep j).2.1.1, ⟨C₂, hWBound j⟩⟩⟩
          have hwIdentity (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ U) :
              ((w j).1 z : EReal) = t j z := by
            change (((t j z).toReal : ℝ) : EReal) = t j z
            exact (hRealRep j).1 z hz
          have hwInput (j : ℕ) :
              PParabolic.IsSuperparabolic p U (fun z => ((w j).1 z : EReal)) ∧
              (∃ c : ℝ, ∀ z ∈ U, (c : EReal) ≤ (w j).1 z) ∧
              ∀ ζ : frontier U,
                (f ζ : EReal) ≤
                  Filter.liminf (fun z => ((w j).1 z : EReal))
                    (𝓝[U] (ζ : PParabolic.Space n × ℝ)) := by
            simpa only using (hRealRep j).2.1
          have hwMember (j : ℕ) :
              (fun z => ((P (w j) z : ℝ) : EReal)) ∈
                PParabolic.upperPerronClass p U f := hPClassFor (w j) (hwInput j)
          have hPLeT (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ U) :
              (P (w j) z : EReal) ≤ t j z := by
            have hpw := (hPForall (w j)).2.2.1 z hz
            calc
              (P (w j) z : EReal) ≤ (w j).1 z := EReal.coe_le_coe_iff.mpr hpw
              _ = t j z := hwIdentity j z hz
          have hPUpper (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ U) :
              (P (w j) z : EReal) ≤ (M : EReal) :=
            (hPLeT j z hz).trans (htProps j z hz).2.2.1
          have hPLower (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ U) :
              (m : EReal) ≤ (P (w j) z : EReal) := by
            exact (hMinimaEnvelopeBounds z hz).1 |>.trans (by
              change (⨅ x : PParabolic.upperPerronClass p U f, x.1 z) ≤ _
              exact iInf_le (fun x : PParabolic.upperPerronClass p U f => x.1 z)
                ⟨fun y => P (w j) y, hwMember j⟩)
          let g : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z => P (w j) z
          have hGBounds : ∀ j z, z ∈ Q → |g j z| ≤ C₂ := by
            intro j z hz
            have hzU := hQsub hz
            apply abs_le.mpr
            constructor
            · have hlo : m ≤ g j z := EReal.coe_le_coe_iff.mp (hPLower j z hzU)
              calc
                -C₂ ≤ -|m| := neg_le_neg (le_max_left |m| |M|)
                _ ≤ m := neg_abs_le m
                _ ≤ g j z := hlo
            · have hhi : g j z ≤ M := EReal.coe_le_coe_iff.mp (hPUpper j z hzU)
              exact hhi.trans (le_trans (le_abs_self M) (le_max_right |m| |M|))
          have hGParabolic : ∀ j, PParabolic.IsPParabolic p Q (g j) := by
            intro j
            exact (hPForall (w j)).2.2.2.2
          have hGSucc : ∀ j z, z ∈ U → g (j + 1) z ≤ g j z := by
            intro j z hz
            apply hPOrder (w (j + 1)) (w j)
            · intro y hy
              have hE : ((w (j + 1)).1 y : EReal) ≤ ((w j).1 y : EReal) := by
                rw [hwIdentity (j + 1) y hy, hwIdentity j y hy]
                exact min_le_min (huDecrease j y hy) le_rfl
              exact EReal.coe_le_coe_iff.mp hE
            · exact hz
          have hGDecreasing : ∀ j k, j ≤ k → ∀ z, z ∈ U → g k z ≤ g j z := by
            intro j k hjk z hz
            induction k with
            | zero =>
                have : j = 0 := Nat.eq_zero_of_le_zero hjk
                subst j
                exact le_rfl
            | succ k ih =>
                rcases Nat.le_succ_iff_eq_or_le.mp hjk with hEq | hle
                · subst j
                  exact le_rfl
                · exact (hGSucc k z hz).trans (ih hle)
          have hGDecreasingQ : ∀ j z, z ∈ Q → g (j + 1) z ≤ g j z :=
            fun j z hz => hGSucc j z (hQsub hz)
          obtain ⟨h_v, h_vParabolic, h_vBounds, h_vUniform, h_vMono⟩ :=
            PParabolic.Obstacle.Internal.Resolutivity.Perron.bounded_monotone_solution_limit hn p Q hQopen g C₂ hC₂
              hGParabolic hGBounds (Or.inr hGDecreasingQ)
          have h_vDecreasing : ∀ j z, z ∈ Q → g (j + 1) z ≤ g j z :=
            hGDecreasingQ
          have h_vInfimum : ∀ z, z ∈ Q → h_v z = ⨅ j, g j z := by
            intro z hz
            rcases h_vMono with hinc | hdec
            · have hconstant : ∀ j, g j z = g 0 z := by
                intro j
                have hmono : Monotone (fun k => g k z) :=
                  monotone_nat_of_le_succ (fun k => hinc.1 k z hz)
                have hanti : Antitone (fun k => g k z) :=
                  antitone_nat_of_succ_le (fun k => hGDecreasingQ k z hz)
                exact le_antisymm (hanti (Nat.zero_le j))
                  (hmono (Nat.zero_le j))
              rw [hinc.2 z hz]
              have heq : (fun j => g j z) = fun _ => g 0 z := funext hconstant
              rw [heq]
              simp
            · exact hdec.2 z hz
          have hDenseLimit (i : ℕ) :
              (h_v (q i).1 : EReal) = PParabolic.upperPerronEnvelope p U f (q i).1 := by
            have hRealTendsto :
                Tendsto (fun j => g j (q i).1) atTop (𝓝 (h_v (q i).1)) := by
              have hanti : Antitone (fun j => g j (q i).1) :=
                antitone_nat_of_succ_le (fun j =>
                  h_vDecreasing j (q i).1 (q i).2)
              have hbdd : BddBelow (Set.range (fun j => g j (q i).1)) := by
                refine ⟨-C₂, ?_⟩
                rintro y ⟨j, rfl⟩
                exact (abs_le.mp (hGBounds j (q i).1 (q i).2)).1
              rw [h_vInfimum (q i).1 (q i).2]
              exact tendsto_atTop_ciInf hanti hbdd
            have hCoerceTendsto :
                Tendsto (fun j => (g j (q i).1 : EReal)) atTop
                  (𝓝 (h_v (q i).1 : EReal)) :=
              continuous_coe_real_ereal.continuousAt.tendsto.comp hRealTendsto
            have hLower : ∀ j,
                PParabolic.upperPerronEnvelope p U f (q i).1 ≤
                  (g j (q i).1 : EReal) := by
              intro j
              change (⨅ x : PParabolic.upperPerronClass p U f, x.1 (q i).1) ≤ _
              exact iInf_le (fun x : PParabolic.upperPerronClass p U f => x.1 (q i).1)
                ⟨fun z => P (w j) z, hwMember j⟩
            have hUpper : ∀ j,
                (g j (q i).1 : EReal) ≤ u j (q i).1 := by
              intro j
              exact (hPLeT j (q i).1 (hQsub (q i).2)).trans (htProps j (q i).1 (hQsub (q i).2)).2.2.2.1
            have hSqueeze :
                Tendsto (fun j => (g j (q i).1 : EReal)) atTop
                  (𝓝 (PParabolic.upperPerronEnvelope p U f (q i).1)) := by
              apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
                (huDense i)
              · intro j
                exact hLower j
              · intro j
                exact hUpper j
            exact tendsto_nhds_unique hCoerceTendsto hSqueeze
          have h_vEqH : ∀ z, z ∈ Q → h_v z = h z := by
            have hcontV : Continuous (fun z : Q => h_v z.1) :=
              continuousOn_iff_continuous_domRestrict.mp h_vParabolic.1
            have hcontH : Continuous (fun z : Q => h z.1) :=
              continuousOn_iff_continuous_domRestrict.mp hParabolic.1
            have heq : (fun i => h_v (q i).1) = fun i => h (q i).1 := by
              funext i
              apply EReal.coe_injective
              exact (hDenseLimit i).trans (hhDense i).symm
            have heq' := hq.equalizer hcontV hcontH heq
            intro z hz
            exact congrFun heq' ⟨z, hz⟩
          have hLeVM (z : PParabolic.Space n × ℝ) (hz : z ∈ Q) :
              (h z : EReal) ≤ vM z := by
            rw [← h_vEqH z hz]
            have hzU := hQsub hz
            have hvMFinite : ((vM z).toReal : EReal) = vM z := by
              exact EReal.coe_toReal
                (ne_top_of_le_ne_top (EReal.coe_ne_top M) (hvM.2 z hzU).2.1)
                (ne_of_gt ((EReal.bot_lt_coe m).trans_le (hvM.2 z hzU).1))
            have hRealTendsto : Tendsto (fun j => g j z) atTop (𝓝 (h_v z)) := by
              have hanti : Antitone (fun j => g j z) :=
                antitone_nat_of_succ_le (fun j => h_vDecreasing j z hz)
              have hbdd : BddBelow (Set.range (fun j => g j z)) := by
                refine ⟨-C₂, ?_⟩
                rintro y ⟨j, rfl⟩
                exact (abs_le.mp (hGBounds j z hz)).1
              rw [h_vInfimum z hz]
              exact tendsto_atTop_ciInf hanti hbdd
            have hreal : h_v z ≤ (vM z).toReal :=
              le_of_tendsto hRealTendsto (Eventually.of_forall fun j =>
                EReal.coe_le_coe_iff.mp (by
                  calc
                    (g j z : EReal) ≤ t j z := hPLeT j z hzU
                    _ ≤ vM z := (htProps j z hzU).2.2.2.2
                    _ = ((vM z).toReal : EReal) := hvMFinite.symm))
            exact (EReal.coe_le_coe_iff.mpr hreal).trans_eq hvMFinite
          refine ⟨w, hwIdentity, ?_, hGDecreasing, ?_⟩
          · intro j
            refine ⟨hwMember j, hGParabolic j, ?_⟩
            intro z hz
            refine ⟨?_, hPLeT j z hz,
              (hPLeT j z hz).trans (htProps j z hz).2.2.2.1,
              (hPLeT j z hz).trans (htProps j z hz).2.2.2.2⟩
            · change (⨅ x : PParabolic.upperPerronClass p U f, x.1 z) ≤
                (P (w j) z : EReal)
              exact iInf_le (fun x : PParabolic.upperPerronClass p U f => x.1 z)
                ⟨fun y => P (w j) y, hwMember j⟩
          · refine ⟨h_v, h_vParabolic, h_vUniform, ?_, ?_, ?_, ?_⟩
            · intro z hz
              exact h_vInfimum z hz
            · exact hDenseLimit
            · exact h_vEqH
            · intro z hz
              exact ⟨hLeVM z hz, hvM.2 z (hQsub hz) |>.2.2⟩
  have hLeEveryUpper (z : PParabolic.Space n × ℝ) (hz : z ∈ Q) :
      (h z : EReal) ≤ PParabolic.upperPerronEnvelope p U f z := by
    change (h z : EReal) ≤ ⨅ v₀ : PParabolic.upperPerronClass p U f, v₀.1 z
    apply le_iInf
    intro v₀
    have hSecond := hSecondFor v₀.1 v₀.2
    rcases hSecond.2.2.2 with ⟨wV, _hwId, _hwProps, _hWdec,
      hVExist⟩
    rcases hVExist with ⟨h_v, _hVpar, _hVuniform,
      _hVinf, _hVdense, _hVeq, hVle⟩
    exact ((hVle z hz).1).trans (hVle z hz).2
  have hEqEnvelope (z : PParabolic.Space n × ℝ) (hz : z ∈ Q) :
      (h z : EReal) = PParabolic.upperPerronEnvelope p U f z :=
    le_antisymm (hLeEveryUpper z hz) (hhLower z hz)
  refine ⟨hDP21Output, hDP1, h, hParabolic, hhBounds, hhLower, hhDense,
    w, hwu, ?_, h, hParabolic, ?_, ?_, ?_, hSecondFor, ?_⟩
  · intro j
    have hj := hseqParabolic j
    rw [hseqIsP] at hj
    exact hj
  · intro K hK hKsub
    have hconv := hhUniform K hK hKsub
    rw [hseqIsP] at hconv
    exact hconv
  · intro z hz
    have hinf := hhInfimum z hz
    rw [hseqIsP] at hinf
    exact hinf
  · intro z _hz
    rfl
  · intro z hz
    exact ⟨hLeEveryUpper z hz, hEqEnvelope z hz⟩


/-- Construct a dense Perron witness family and a replacement operator, then
apply the second replacement theorem with both choices explicit in the result. -/
private theorem second_replacement_limit_from_landed_choices {n : ℕ}
    (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (hUne : U.Nonempty)
    (hUbdd : Bornology.IsBounded U)
    (f : ContinuousMap (frontier U) ℝ)
    (a d : PParabolic.Space n) (had : ∀ i, a i < d i) (s b : ℝ) (hsb : s < b)
    (hQ : closure (PParabolic.Analysis.Comparison.comparisonBox a d s b) ⊆ U) :
    ∃ m M : ℝ,
      ∃ q : ℕ → {z : PParabolic.Space n × ℝ // z ∈ PParabolic.Analysis.Comparison.comparisonBox a d s b},
        ∃ u : ℕ → PParabolic.Space n × ℝ → EReal,
          ∃ P : {v : PParabolic.Space n × ℝ → ℝ //
            PParabolic.IsSuperparabolic p U (fun z => (v z : EReal)) ∧
            (∃ C : ℝ, ∀ z ∈ U, |v z| ≤ C)} → PParabolic.Space n × ℝ → ℝ,
            DP21FamilyInput[n, p, U, f, m, M, q, u] ∧
            GivenOperator[n, p, U, a, d, s, b, P] ∧
            SecondReplacementResult[n, p, U, f, a, d, s, b, m, M, q, u, P] := by
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.comparisonBox a d s b
  have hQopen : IsOpen Q := (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen a d).prod isOpen_Ioo
  have hQne : Q.Nonempty := by
    let z : PParabolic.Space n × ℝ := (fun i => (a i + d i) / 2, (s + b) / 2)
    refine ⟨z, ?_⟩
    dsimp [z, PParabolic.Analysis.Comparison.comparisonBox]
    constructor
    · intro i
      constructor <;> linarith [had i]
    · constructor <;> linarith [hsb]
  have hQU : Q ⊆ U := subset_closure.trans hQ
  obtain ⟨m, M, hm, hM, q, hq, u, hu, hAnti, hLimit⟩ :=
    PParabolic.Perron.Internal.PotentialTheory.upper_perron_dense_minima_dp21_staged
      hn p U hUne hU hUbdd f Q hQne hQopen hQU
  have hDP21 : DP21FamilyInput[n, p, U, f, m, M, q, u] :=
    ⟨hm, hM, hq, hu, hAnti, hLimit⟩
  obtain ⟨P, hDP1⟩ :=
    PParabolic.Perron.Internal.Resolutivity.Perron.lower_poisson_modification hn p U hU a d had s b hsb hQ
  refine ⟨m, M, q, u, P, hDP21, hDP1, ?_⟩
  exact PParabolic.Perron.Internal.Resolutivity.Perron.second_replacement_limit_of_staged_inputs hn p U hU hUne hUbdd f
    a d had s b hsb hQ m M q u hDP21 P hDP1

end Wiener.Resolutivity.Perron
