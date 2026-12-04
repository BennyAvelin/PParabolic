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
import PParabolic.Obstacle.Resolutivity.Perron.BoundedMonotoneSolutionLimit
public import PParabolic.Perron.Perron.DenseUpperEnvelopeMinima
import PParabolic.Perron.Perron.SecondReplacementLimit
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

/-- For the given dense family and common replacement operator, the second
replacement limit identifies the literal upper Perron envelope on the box. -/
theorem _root_.PParabolic.Perron.Internal.Resolutivity.Perron.upper_perron_two_poisson_limits_source {n : ℕ}
    (_hn : 1 ≤ n) (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (_hU : IsOpen U) (_hUne : U.Nonempty)
    (_hUbdd : Bornology.IsBounded U)
    (f : ContinuousMap (frontier U) ℝ)
    (a d : PParabolic.Space n) (_had : ∀ i, a i < d i) (s b : ℝ) (_hsb : s < b)
    (_hQ : closure (PParabolic.Analysis.Comparison.comparisonBox a d s b) ⊆ U)
    (m M : ℝ)
    (q : ℕ → {z : PParabolic.Space n × ℝ // z ∈ PParabolic.Analysis.Comparison.comparisonBox a d s b})
    (u : ℕ → PParabolic.Space n × ℝ → EReal)
    (hDP21 : DP21FamilyInput[n, p, U, f, m, M, q, u])
    (P : {v : PParabolic.Space n × ℝ → ℝ //
      PParabolic.IsSuperparabolic p U (fun z => (v z : EReal)) ∧
      (∃ C : ℝ, ∀ z ∈ U, |v z| ≤ C)} → PParabolic.Space n × ℝ → ℝ)
    (hDP1 : GivenOperator[n, p, U, a, d, s, b, P]) :
    GivenFamily[n, p, U, f, a, d, s, b, m, M, q, u] ∧
    GivenOperator[n, p, U, a, d, s, b, P] ∧
    ∃ w : ℕ → {g : PParabolic.Space n × ℝ → ℝ //
      PParabolic.IsSuperparabolic p U (fun z => (g z : EReal)) ∧
      (∃ C : ℝ, ∀ z ∈ U, |g z| ≤ C)},
      (∀ j z, z ∈ U → ((w j).1 z : EReal) = u j z) ∧
      ∃ h : PParabolic.Space n × ℝ → ℝ,
        PParabolic.IsPParabolic p (PParabolic.Analysis.Comparison.comparisonBox a d s b) h ∧
        (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K →
          K ⊆ PParabolic.Analysis.Comparison.comparisonBox a d s b →
          TendstoUniformlyOn (fun j => P (w j)) h atTop K) ∧
        ∀ z, z ∈ PParabolic.Analysis.Comparison.comparisonBox a d s b →
          (h z : EReal) = PParabolic.upperPerronEnvelope p U f z := by
  obtain ⟨hfamily, hoperator, h, _hpar, _hbounds, _hlower, _hdense,
    w, hw, _hwpar, h₀, h₀par, h₀uniform, _h₀inf, h₀eq, _hv, hfinal⟩ :=
    PParabolic.Perron.Internal.Resolutivity.Perron.second_replacement_limit_of_staged_inputs
      _hn p U _hU _hUne _hUbdd f a d _had s b _hsb _hQ m M q u hDP21 P hDP1
  refine ⟨hfamily, hoperator, w, hw, h₀, h₀par, h₀uniform, ?_⟩
  intro z hz
  rw [h₀eq z hz]
  exact (hfinal z hz).2

/-- Assuming a dense Perron witness family (`hDP21`) and a replacement operator
(`hDP1`), identify the two Poisson limits while keeping both supplied objects
fixed. -/
private theorem upper_perron_two_poisson_limits_from_dp21 {n : ℕ}
    (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (hUne : U.Nonempty)
    (hUbdd : Bornology.IsBounded U)
    (f : ContinuousMap (frontier U) ℝ)
    (a d : PParabolic.Space n) (had : ∀ i, a i < d i) (s b : ℝ) (hsb : s < b)
    (hQ : closure (PParabolic.Analysis.Comparison.comparisonBox a d s b) ⊆ U)
    (P : {v : PParabolic.Space n × ℝ → ℝ //
      PParabolic.IsSuperparabolic p U (fun z => (v z : EReal)) ∧
      (∃ C : ℝ, ∀ z ∈ U, |v z| ≤ C)} → PParabolic.Space n × ℝ → ℝ)
    (hDP1 : GivenOperator[n, p, U, a, d, s, b, P]) :
    ∃ m M : ℝ,
      ∃ q : ℕ → {z : PParabolic.Space n × ℝ // z ∈ PParabolic.Analysis.Comparison.comparisonBox a d s b},
        ∃ u : ℕ → PParabolic.Space n × ℝ → EReal,
          GivenFamily[n, p, U, f, a, d, s, b, m, M, q, u] ∧
          GivenOperator[n, p, U, a, d, s, b, P] ∧
          ∃ w : ℕ → {g : PParabolic.Space n × ℝ → ℝ //
            PParabolic.IsSuperparabolic p U (fun z => (g z : EReal)) ∧
            (∃ C : ℝ, ∀ z ∈ U, |g z| ≤ C)},
            (∀ j z, z ∈ U → ((w j).1 z : EReal) = u j z) ∧
            ∃ h : PParabolic.Space n × ℝ → ℝ,
              PParabolic.IsPParabolic p (PParabolic.Analysis.Comparison.comparisonBox a d s b) h ∧
              (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K →
                K ⊆ PParabolic.Analysis.Comparison.comparisonBox a d s b →
                TendstoUniformlyOn (fun j => P (w j)) h atTop K) ∧
              ∀ z, z ∈ PParabolic.Analysis.Comparison.comparisonBox a d s b →
                (h z : EReal) = PParabolic.upperPerronEnvelope p U f z := by
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.comparisonBox a d s b
  have hQopen : IsOpen Q := by
    dsimp [Q]
    exact (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen a d).prod isOpen_Ioo
  have hQne : Q.Nonempty := by
    let z : PParabolic.Space n × ℝ := (fun i => (a i + d i) / 2, (s + b) / 2)
    refine ⟨z, ?_⟩
    dsimp [z, Q, PParabolic.Analysis.Comparison.comparisonBox]
    constructor
    · intro i
      constructor <;> linarith [had i]
    · constructor <;> linarith [hsb]
  have hQU : Q ⊆ U := by
    dsimp [Q]
    exact subset_closure.trans hQ
  obtain ⟨m, M, hm, hM, q, hq, u, hu, hanti, hlimit⟩ :=
    PParabolic.Perron.Internal.PotentialTheory.upper_perron_dense_minima_dp21_staged
      hn p U hUne hU hUbdd f Q hQne hQopen hQU
  have hDP21 : DP21FamilyInput[n, p, U, f, m, M, q, u] :=
    ⟨hm, hM, hq, hu, hanti, hlimit⟩
  refine ⟨m, M, q, u, ?_⟩
  exact PParabolic.Perron.Internal.Resolutivity.Perron.upper_perron_two_poisson_limits_source
    hn p U hU hUne hUbdd f a d had s b hsb hQ m M q u hDP21 P hDP1

end Wiener.Resolutivity.Perron
end
