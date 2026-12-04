/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Perron.Perron.EnvelopeOrderAndFiniteness
import PParabolic.Perron.Perron.LowerPoissonModification
public import PParabolic.Perron.Perron.DenseUpperEnvelopeMinima
import PParabolic.Perron.Perron.UpperPerronInterior
import PParabolic.Perron.Perron.FirstReplacementLimit
import PParabolic.Perron.Perron.SecondReplacementLimit
import PParabolic.Perron.Perron.PoissonLimitsForUpperEnvelope
import PParabolic.Perron.Perron.UpperMinima
import PParabolic.Equation.Weak.OpenDomain
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Argument
end Wiener.Resolutivity.Argument

public section
noncomputable section
open Filter Set Wiener Wiener.PotentialTheory Wiener.Comparison Wiener.LocalEnergy.Weak
open scoped Topology
namespace Wiener.Resolutivity.Argument
/- Notation for the hypotheses used in the comparison estimate. -/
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

local syntax "D1At[" term "," term "," term "]" : term
local macro_rules
  | `(D1At[$n, $p, $U]) => `(
  ∀ (u v : _root_.PParabolic.Space $n × ℝ → EReal),
    _root_.PParabolic.IsSuperparabolic $p $U u → _root_.PParabolic.IsSubparabolic $p $U v →
    (∃ c : ℝ, ∀ z ∈ $U, (c : EReal) ≤ u z) →
    (∃ c : ℝ, ∀ z ∈ $U, v z ≤ (c : EReal)) →
    (∀ ζ : frontier $U,
      Filter.limsup v (𝓝[$U] (ζ : _root_.PParabolic.Space $n × ℝ)) ≤
        Filter.liminf u (𝓝[$U] (ζ : _root_.PParabolic.Space $n × ℝ))) →
    ∀ z ∈ $U, v z ≤ u z
  )

local syntax "D2At[" term "," term "," term "," term "]" : term
local macro_rules
  | `(D2At[$n, $p, $U, $f]) => `(
  D1At[$n, $p, $U] →
    ∃ m M : ℝ,
      (∃ ζ : frontier $U, $f ζ = m) ∧ (∀ ζ : frontier $U, m ≤ $f ζ) ∧
      (∃ ζ : frontier $U, $f ζ = M) ∧ (∀ ζ : frontier $U, $f ζ ≤ M) ∧
      Nonempty (_root_.PParabolic.upperPerronClass $p $U $f) ∧
      Nonempty (_root_.PParabolic.lowerPerronClass $p $U $f) ∧
      ∀ z ∈ $U,
        (m : EReal) ≤ _root_.PParabolic.lowerPerronEnvelope $p $U $f z ∧
        _root_.PParabolic.lowerPerronEnvelope $p $U $f z ≤ _root_.PParabolic.upperPerronEnvelope $p $U $f z ∧
        _root_.PParabolic.upperPerronEnvelope $p $U $f z ≤ (M : EReal) ∧
        _root_.PParabolic.lowerPerronEnvelope $p $U $f z ≠ ⊥ ∧
        _root_.PParabolic.lowerPerronEnvelope $p $U $f z ≠ ⊤ ∧
        _root_.PParabolic.upperPerronEnvelope $p $U $f z ≠ ⊥ ∧
        _root_.PParabolic.upperPerronEnvelope $p $U $f z ≠ ⊤
  )

local syntax "UpperCompetitorBoundsAt[" term "," term "," term "," term "]" : term
local macro_rules
  | `(UpperCompetitorBoundsAt[$n, $p, $U, $f]) => `(
  ∀ (_hD1 : D1At[$n, $p, $U]) (_hD2 : D2At[$n, $p, $U, $f]),
    ∃ mComp : ℝ,
      (∃ ζ : frontier $U, $f ζ = mComp) ∧
      (∀ ζ : frontier $U, mComp ≤ $f ζ) ∧
      (fun _ : _root_.PParabolic.Space $n × ℝ => (mComp : EReal)) ∈
        _root_.PParabolic.lowerPerronClass $p $U $f ∧
      ∀ v ∈ _root_.PParabolic.upperPerronClass $p $U $f, ∀ z ∈ $U,
        (mComp : EReal) ≤ v z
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

local syntax "UpperMinimaStagedAt[" term "," term "," term "," term "]" : term
local macro_rules
  | `(UpperMinimaStagedAt[$n, $p, $U, $f]) => `(
  (hD1 : D1At[$n, $p, $U]) → (hD2 : D2At[$n, $p, $U, $f]) →
    (hUpperCompetitorBounds : UpperCompetitorBoundsAt[$n, $p, $U, $f]) →
    UpperMinimaResult[$n, $p, $U, $f]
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

local syntax "FirstReplacementStagedAt[" term "," term "," term "," term "," term "," term "," term "," term "," term "," term "," term "," term "," term "]" : term
local macro_rules
  | `(FirstReplacementStagedAt[$n, $p, $U, $f, $a, $d, $s, $b, $m, $M, $q, $u, $P]) => `(
  GivenFamily[$n, $p, $U, $f, $a, $d, $s, $b, $m, $M, $q, $u] →
  GivenOperator[$n, $p, $U, $a, $d, $s, $b, $P] →
  UpperCompetitorBoundsAt[$n, $p, $U, $f] →
  (((∃ ζ : frontier $U, $f ζ = $m) ∧ (∀ ζ, $m ≤ $f ζ) ∧
      (∃ ζ : frontier $U, $f ζ = $M) ∧ (∀ ζ, $f ζ ≤ $M) ∧
      DenseRange $q ∧
      (∀ j, $u j ∈ _root_.PParabolic.upperPerronClass $p $U $f ∧
        ∀ z ∈ $U, ($m : EReal) ≤ $u j z ∧ $u j z ≤ ($M : EReal)) ∧
      (∀ j z, z ∈ $U → $u (j + 1) z ≤ $u j z) ∧
      (∀ i, Tendsto (fun j => $u j ($q i).1) atTop
        (𝓝 (_root_.PParabolic.upperPerronEnvelope $p $U $f ($q i).1)))) ∧
      ((∀ w, _root_.PParabolic.IsSuperparabolic $p $U (fun z => ($P w z : EReal)) ∧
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
          (𝓝 ($P w (x,$b))))) ∧
      (fun _ : _root_.PParabolic.Space $n × ℝ => ($m : EReal)) ∈ _root_.PParabolic.lowerPerronClass $p $U $f ∧
      (∀ v ∈ _root_.PParabolic.upperPerronClass $p $U $f, ∀ z ∈ $U, ($m : EReal) ≤ v z) ∧
      ∃ w : ℕ → {g : _root_.PParabolic.Space $n × ℝ → ℝ //
        _root_.PParabolic.IsSuperparabolic $p $U (fun z => (g z : EReal)) ∧
        (∃ C : ℝ, ∀ z ∈ $U, |g z| ≤ C)},
        (∀ j, (fun z => ((w j).1 z : EReal)) ∈ _root_.PParabolic.upperPerronClass $p $U $f) ∧
        (∀ j z, z ∈ $U → $m ≤ (w j).1 z ∧ (w j).1 z ≤ $M) ∧
        (∀ j z, z ∈ $U → ((w j).1 z : EReal) = $u j z) ∧
        ∃ hseq : ℕ → _root_.PParabolic.Space $n × ℝ → ℝ,
          (∀ j z, hseq j z = $P (w j) z) ∧
          (∀ j z, z ∈ $U →
            ((fun y => (hseq j y : EReal)) ∈ _root_.PParabolic.upperPerronClass $p $U $f ∧
              $m ≤ hseq j z ∧ hseq j z ≤ $M ∧
              _root_.PParabolic.upperPerronEnvelope $p $U $f z ≤ (hseq j z : EReal) ∧
              (hseq j z : EReal) ≤ $u j z)) ∧
          (∀ j, _root_.PParabolic.IsPParabolic $p (_root_.PParabolic.Analysis.Comparison.comparisonBox $a $d $s $b) (hseq j)) ∧
          (∀ j z, z ∈ $U → hseq (j + 1) z ≤ hseq j z) ∧
          ∃ h : _root_.PParabolic.Space $n × ℝ → ℝ,
            _root_.PParabolic.IsPParabolic $p (_root_.PParabolic.Analysis.Comparison.comparisonBox $a $d $s $b) h ∧
            (∀ z, z ∈ _root_.PParabolic.Analysis.Comparison.comparisonBox $a $d $s $b → $m ≤ h z ∧ h z ≤ $M) ∧
            (∀ K : Set (_root_.PParabolic.Space $n × ℝ), IsCompact K →
              K ⊆ _root_.PParabolic.Analysis.Comparison.comparisonBox $a $d $s $b → TendstoUniformlyOn hseq h atTop K) ∧
            (∀ z, z ∈ _root_.PParabolic.Analysis.Comparison.comparisonBox $a $d $s $b → h z = ⨅ j : ℕ, hseq j z) ∧
            (∀ z, z ∈ _root_.PParabolic.Analysis.Comparison.comparisonBox $a $d $s $b →
              _root_.PParabolic.upperPerronEnvelope $p $U $f z ≤ (h z : EReal)) ∧
            (∀ i, (h ($q i).1 : EReal) =
              _root_.PParabolic.upperPerronEnvelope $p $U $f ($q i).1))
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


/-- The source family and the common replacement operator are chosen together;
the first replacement statement is proved at those same objects. -/
private theorem exists_compact_comparison_box {n : ℕ} (U : Set (PParabolic.Space n × ℝ))
    (hU : IsOpen U) (z : U) :
    ∃ (a d : PParabolic.Space n) (s b : ℝ), (∀ i, a i < d i) ∧ s < b ∧
      closure (PParabolic.Analysis.Comparison.comparisonBox a d s b) ⊆ U ∧ z.val ∈ PParabolic.Analysis.Comparison.comparisonBox a d s b := by
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hU z.val z.property
  let r := ε / 2
  have hr : 0 < r := by dsimp [r]; linarith
  let a : PParabolic.Space n := fun i => z.val.1 i - r
  let d : PParabolic.Space n := fun i => z.val.1 i + r
  let s : ℝ := z.val.2 - r
  let b : ℝ := z.val.2 + r
  have had : ∀ i, a i < d i := by intro i; dsimp [a,d]; linarith
  have hsb : s < b := by dsimp [s,b]; linarith
  have hz : z.val ∈ PParabolic.Analysis.Comparison.comparisonBox a d s b := by
    change (∀ i, a i < z.val.1 i ∧ z.val.1 i < d i) ∧ s < z.val.2 ∧ z.val.2 < b
    constructor
    · intro i; dsimp [a,d]; constructor <;> linarith
    · dsimp [s,b]; constructor <;> linarith
  have hQ : PParabolic.Analysis.Comparison.comparisonBox a d s b ⊆ Metric.closedBall z.val r := by
    intro y hy
    change (∀ i, a i < y.1 i ∧ y.1 i < d i) ∧ s < y.2 ∧ y.2 < b at hy
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff]
    constructor
    · apply (dist_pi_le_iff hr.le).2
      intro i
      rw [Real.dist_eq]
      apply abs_le.mpr
      have h := hy.1 i
      dsimp [a,d] at h
      constructor <;> linarith
    · rw [Real.dist_eq]
      apply abs_le.mpr
      dsimp [s,b] at hy
      constructor <;> linarith [hy.2.1,hy.2.2]
  have hcl : closure (PParabolic.Analysis.Comparison.comparisonBox a d s b) ⊆ Metric.closedBall z.val r :=
    closure_minimal hQ Metric.isClosed_closedBall
  refine ⟨a,d,s,b,had,hsb,?_,hz⟩
  intro y hy
  apply hball
  have hy' := hcl hy
  rw [Metric.mem_closedBall] at hy'
  rw [Metric.mem_ball]
  dsimp [r] at hy'
  linarith

/-- The source family and the common replacement operator are chosen together;
the first replacement statement is proved at those same objects. -/
private theorem perron_box_first_inputs {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hUne : U.Nonempty) (hU : IsOpen U)
    (hUbdd : Bornology.IsBounded U) (f : C(frontier U, ℝ))
    (a d : PParabolic.Space n) (had : ∀ i, a i < d i) (s b : ℝ) (hsb : s < b)
    (hQ : closure (PParabolic.Analysis.Comparison.comparisonBox a d s b) ⊆ U) :
    ∃ (m M : ℝ)
      (q : ℕ → {z : PParabolic.Space n × ℝ // z ∈ PParabolic.Analysis.Comparison.comparisonBox a d s b})
      (u : ℕ → PParabolic.Space n × ℝ → EReal)
      (P : {v : PParabolic.Space n × ℝ → ℝ //
        PParabolic.IsSuperparabolic p U (fun z => (v z : EReal)) ∧
        (∃ C : ℝ, ∀ z ∈ U, |v z| ≤ C)} → PParabolic.Space n × ℝ → ℝ),
      DP21FamilyInput[n,p,U,f,m,M,q,u] ∧
      GivenFamily[n,p,U,f,a,d,s,b,m,M,q,u] ∧
      GivenOperator[n,p,U,a,d,s,b,P] ∧
      FirstReplacementStagedAt[n,p,U,f,a,d,s,b,m,M,q,u,P] := by
  classical
  obtain ⟨P,hP⟩ := PParabolic.Perron.Internal.Resolutivity.Perron.lower_poisson_modification
    hn p U hU a d had s b hsb hQ
  have hP' : GivenOperator[n,p,U,a,d,s,b,P] := hP
  obtain ⟨m,M,q,u,hDP21,_hCompetitor,hFirst⟩ :=
    PParabolic.Perron.Internal.Resolutivity.Perron.first_replacement_limit_landed_composition
      hn p U hU hUne hUbdd f a d had s b hsb hQ P hP'
  refine ⟨m,M,q,u,P,hDP21,?_,hP',?_⟩
  · exact hFirst.1
  · intro _ _ _
    exact hFirst
/-- The construction provides source boxes, replacement witnesses, and a
replacement operator for the boundary data. -/
private theorem perron_source_constructions {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hUne : U.Nonempty) (hU : IsOpen U)
    (hUbdd : Bornology.IsBounded U) (f : C(frontier U, ℝ)) :
    ∃ (a d : U → PParabolic.Space n) (s b : U → ℝ),
      (∀ i k, a i k < d i k) ∧ (∀ i, s i < b i) ∧
      (∀ i, closure (PParabolic.Analysis.Comparison.comparisonBox (a i) (d i) (s i) (b i)) ⊆ U) ∧
      (∀ i : U, i.val ∈ PParabolic.Analysis.Comparison.comparisonBox (a i) (d i) (s i) (b i)) ∧
      ∃ (m M : U → ℝ)
        (q : ∀ i : U, ℕ → {z : PParabolic.Space n × ℝ // z ∈ PParabolic.Analysis.Comparison.comparisonBox (a i) (d i) (s i) (b i)})
        (u : U → ℕ → PParabolic.Space n × ℝ → EReal)
        (P : U → ({v : PParabolic.Space n × ℝ → ℝ //
          PParabolic.IsSuperparabolic p U (fun z => (v z : EReal)) ∧
          (∃ C : ℝ, ∀ z ∈ U, |v z| ≤ C)} → PParabolic.Space n × ℝ → ℝ)),
        ∀ i, DP21FamilyInput[n,p,U,f,(m i),(M i),(q i),(u i)] ∧
          GivenFamily[n,p,U,f,(a i),(d i),(s i),(b i),(m i),(M i),(q i),(u i)] ∧
          GivenOperator[n,p,U,(a i),(d i),(s i),(b i),(P i)] ∧
          FirstReplacementStagedAt[n,p,U,f,(a i),(d i),(s i),(b i),
            (m i),(M i),(q i),(u i),(P i)] := by
  classical
  have hboxes : ∀ i : U, ∃ (a d : PParabolic.Space n) (s b : ℝ),
      (∀ k, a k < d k) ∧ s < b ∧ closure (PParabolic.Analysis.Comparison.comparisonBox a d s b) ⊆ U ∧
      i.val ∈ PParabolic.Analysis.Comparison.comparisonBox a d s b := fun i => exists_compact_comparison_box U hU i
  choose a d s b had hsb hQ hcover using hboxes
  have hwitness : ∀ i : U, ∃ (m M : ℝ)
      (q : ℕ → {z : PParabolic.Space n × ℝ // z ∈ PParabolic.Analysis.Comparison.comparisonBox (a i) (d i) (s i) (b i)})
      (u : ℕ → PParabolic.Space n × ℝ → EReal)
      (P : {v : PParabolic.Space n × ℝ → ℝ //
        PParabolic.IsSuperparabolic p U (fun z => (v z : EReal)) ∧
        (∃ C : ℝ, ∀ z ∈ U, |v z| ≤ C)} → PParabolic.Space n × ℝ → ℝ),
      DP21FamilyInput[n,p,U,f,m,M,q,u] ∧
      GivenFamily[n,p,U,f,(a i),(d i),(s i),(b i),m,M,q,u] ∧
      GivenOperator[n,p,U,(a i),(d i),(s i),(b i),P] ∧
      FirstReplacementStagedAt[n,p,U,f,(a i),(d i),(s i),(b i),m,M,q,u,P] := by
    intro i
    exact perron_box_first_inputs hn p U hUne hU hUbdd f (a i) (d i)
      (had i) (s i) (b i) (hsb i) (hQ i)
  choose m M q u P hDP21 hFamily hOperator hFirst using hwitness
  exact ⟨a,d,s,b,had,hsb,hQ,hcover,m,M,q,u,P,
    fun i => ⟨hDP21 i,hFamily i,hOperator i,hFirst i⟩⟩
/-- The source chooses one dependent tuple, and separately proves its defining properties. -/
private theorem perron_source_sigma {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hUne : U.Nonempty) (hU : IsOpen U)
    (hUbdd : Bornology.IsBounded U) (f : C(frontier U, ℝ)) :
    ∃ D : (Σ a : U → PParabolic.Space n, Σ d : U → PParabolic.Space n, Σ s : U → ℝ, Σ b : U → ℝ,
      Σ _m : U → ℝ, Σ _M : U → ℝ,
      Σ _q : (∀ i : U, ℕ → {z : PParabolic.Space n × ℝ // z ∈ PParabolic.Analysis.Comparison.comparisonBox (a i) (d i) (s i) (b i)}),
      Σ _u : U → ℕ → PParabolic.Space n × ℝ → EReal,
      Σ _P : (U → ({v : PParabolic.Space n × ℝ → ℝ //
        PParabolic.IsSuperparabolic p U (fun z => (v z : EReal)) ∧
        (∃ C : ℝ, ∀ z ∈ U, |v z| ≤ C)} → PParabolic.Space n × ℝ → ℝ)), Unit),
      let a := D.1
      let d := D.2.1
      let s := D.2.2.1
      let b := D.2.2.2.1
      let m := D.2.2.2.2.1
      let M := D.2.2.2.2.2.1
      let q := D.2.2.2.2.2.2.1
      let u := D.2.2.2.2.2.2.2.1
      let P := D.2.2.2.2.2.2.2.2.1
      (∀ i k, a i k < d i k) ∧ (∀ i, s i < b i) ∧
      (∀ i, closure (PParabolic.Analysis.Comparison.comparisonBox (a i) (d i) (s i) (b i)) ⊆ U) ∧
      (∀ i : U, i.val ∈ PParabolic.Analysis.Comparison.comparisonBox (a i) (d i) (s i) (b i)) ∧
      (∀ i, DP21FamilyInput[n,p,U,f,(m i),(M i),(q i),(u i)] ∧
        GivenFamily[n,p,U,f,(a i),(d i),(s i),(b i),(m i),(M i),(q i),(u i)] ∧
        GivenOperator[n,p,U,(a i),(d i),(s i),(b i),(P i)] ∧
        FirstReplacementStagedAt[n,p,U,f,(a i),(d i),(s i),(b i),
          (m i),(M i),(q i),(u i),(P i)]) := by
  obtain ⟨a,d,s,b,had,hsb,hQ,hcover,m,M,q,u,P,hdata⟩ :=
    perron_source_constructions hn p U hUne hU hUbdd f
  exact ⟨⟨a,d,s,b,m,M,q,u,P,()⟩,had,hsb,hQ,hcover,hdata⟩

/-- For continuous boundary data on a bounded open set, the upper Perron envelope is finite,
real-valued, and `p`-parabolic in `U`; the proof applies the Perron comparison theorem to a
fixed source covering, replacement witnesses, operator, and replacement family. -/
theorem _root_.PParabolic.Perron.Internal.Resolutivity.Argument.apply_D9a_to_source_boundary {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hUne : U.Nonempty) (hU : IsOpen U)
    (hUbdd : Bornology.IsBounded U)
    (F : PParabolic.Space n × ℝ → ℝ) (hFcont : ContinuousOn F (closure U)) :
    let f : C(frontier U, ℝ) :=
      ⟨fun ζ => F ζ.1, continuousOn_iff_continuous_domRestrict.mp
        (hFcont.mono frontier_subset_closure)⟩
    (∀ z ∈ U, PParabolic.upperPerronEnvelope p U f z ≠ ⊥ ∧
      PParabolic.upperPerronEnvelope p U f z ≠ ⊤) ∧
    PParabolic.IsPParabolic p U (fun z => (PParabolic.upperPerronEnvelope p U f z).toReal) ∧
    (∀ z ∈ U,
      (((PParabolic.upperPerronEnvelope p U f z).toReal : ℝ) : EReal) =
        PParabolic.upperPerronEnvelope p U f z) ∧
    ∀ z ∈ U, ∀ r : ℝ, (r : EReal) = PParabolic.upperPerronEnvelope p U f z →
      r = (PParabolic.upperPerronEnvelope p U f z).toReal := by
  intro f
  let h0 := Wiener.Resolutivity.Argument.perron_source_sigma hn p U hUne hU hUbdd f
  let D := Classical.choose h0
  let a := D.1
  let d := D.2.1
  let s := D.2.2.1
  let b := D.2.2.2.1
  let m := D.2.2.2.2.1
  let M := D.2.2.2.2.2.1
  let q := D.2.2.2.2.2.2.1
  let u := D.2.2.2.2.2.2.2.1
  let P := D.2.2.2.2.2.2.2.2.1
  have hprops := Classical.choose_spec h0
  have hdata := hprops.2.2.2.2
  have hDP21 : ∀ i : U, DP21FamilyInput[n,p,U,f,(m i),(M i),(q i),(u i)] :=
    fun i => (hdata i).1
  have hOperator : ∀ i : U,
      GivenOperator[n,p,U,(a i),(d i),(s i),(b i),(P i)] :=
    fun i => (hdata i).2.2.1
  exact PParabolic.Perron.Internal.PotentialTheory.upper_perron_d9a_full_range_staged
    hn p U hUne hU hUbdd f a d s b hprops.1 hprops.2.1 hprops.2.2.1
    hprops.2.2.2.1 m M q u P hDP21 hOperator
end Wiener.Resolutivity.Argument
