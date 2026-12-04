/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Perron.Perron.EnvelopeOrderAndFiniteness
import PParabolic.Equation.Weak.OpenDomain
import PParabolic.Perron.Perron.DualityAdapter
import PParabolic.Perron.Perron.UpperPerronInterior
import PParabolic.Supersolutions.Classes
import PParabolic.Supersolutions.Majorants
import PParabolic.Perron.Perron.LowerPoissonModification
import PParabolic.Perron.Perron.DenseUpperEnvelopeMinima
namespace Wiener
end Wiener
namespace Wiener.PotentialTheory
end Wiener.PotentialTheory

public section
noncomputable section

open Filter Set Wiener Wiener.Comparison Wiener.LocalEnergy.Weak
open scoped Topology

namespace Wiener.PotentialTheory

private theorem d9b_exists_box {n : ℕ} (z : PParabolic.Space n × ℝ)
    {O : Set (PParabolic.Space n × ℝ)} (hO : IsOpen O) (hz : z ∈ O) :
    ∃ lo hi : PParabolic.Space n, ∃ s t : ℝ,
      (∀ i, lo i < hi i) ∧ s < t ∧
      z ∈ PParabolic.Analysis.Comparison.comparisonBox lo hi s t ∧
      closure (PParabolic.Analysis.Comparison.comparisonBox lo hi s t) ⊆ O := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds hz)
  let d : ℝ := r / 4
  let lo : PParabolic.Space n := fun i => z.1 i - d
  let hi : PParabolic.Space n := fun i => z.1 i + d
  let s : ℝ := z.2 - d
  let t : ℝ := z.2 + d
  have hd : 0 < d := by dsimp [d]; linarith [hr]
  have hst : s < t := by dsimp [s, t]; linarith [hd]
  have hlohi : ∀ i, lo i < hi i := by
    intro i
    dsimp [lo, hi]
    linarith [hr]
  have hzbox : z ∈ PParabolic.Analysis.Comparison.comparisonBox lo hi s t := by
    change (∀ i, lo i < z.1 i ∧ z.1 i < hi i) ∧ s < z.2 ∧ z.2 < t
    refine ⟨?_, ?_, ?_⟩
    · intro i
      dsimp [lo, hi]
      constructor <;> dsimp [d] <;> linarith [hr]
    · dsimp [s, d]; linarith [hr]
    · dsimp [t, d]; linarith [hr]
  refine ⟨lo, hi, s, t, hlohi, hst, hzbox, ?_⟩
  intro y hy
  apply hball
  rw [Metric.mem_ball]
  rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure lo hi hst] at hy
  rcases hy with ⟨hyx, hyt⟩
  have hcoord (i : Fin n) : lo i ≤ y.1 i ∧ y.1 i ≤ hi i := by
    have hsub : PParabolic.Analysis.Comparison.spatialBox lo hi ⊆ (fun x : PParabolic.Space n => x i) ⁻¹' Icc (lo i) (hi i) := by
      intro x hx
      exact ⟨(hx i).1.le, (hx i).2.le⟩
    exact closure_minimal hsub
      (isClosed_Icc.preimage (continuous_apply i)) hyx
  have hspace : dist y.1 z.1 ≤ d := by
    rw [dist_pi_le_iff hd.le]
    intro i
    rw [Real.dist_eq, abs_le]
    constructor <;> dsimp [lo, hi, d] at * <;> linarith [hcoord i]
  have htime : dist y.2 z.2 ≤ d := by
    rw [Real.dist_eq]
    have hyt' : s ≤ y.2 ∧ y.2 ≤ t := hyt
    rw [abs_le]
    constructor <;> dsimp [s, t, d] at * <;> linarith
  rw [Prod.dist_eq]
  apply lt_of_le_of_lt (max_le hspace htime)
  dsimp [d]
  linarith [hr]

theorem _root_.PParabolic.Perron.Internal.PotentialTheory.d9b_upper_d9a {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hUne : U.Nonempty) (hU : IsOpen U)
    (hUbdd : Bornology.IsBounded U) (f : C(frontier U, ℝ)) :
    (∀ z ∈ U, PParabolic.upperPerronEnvelope p U f z ≠ ⊥ ∧
      PParabolic.upperPerronEnvelope p U f z ≠ ⊤) ∧
    PParabolic.IsPParabolic p U
      (fun z => (PParabolic.upperPerronEnvelope p U f z).toReal) ∧
    ∀ z ∈ U,
      (((PParabolic.upperPerronEnvelope p U f z).toReal : ℝ) : EReal) =
        PParabolic.upperPerronEnvelope p U f z := by
  classical
  have hBoxes (i : U) :
      ∃ lo hi : PParabolic.Space n, ∃ s t : ℝ,
        (∀ k, lo k < hi k) ∧ s < t ∧
        i.val ∈ PParabolic.Analysis.Comparison.comparisonBox lo hi s t ∧
        closure (PParabolic.Analysis.Comparison.comparisonBox lo hi s t) ⊆ U :=
    Wiener.PotentialTheory.d9b_exists_box i.val hU i.property
  choose a d s b had hsb hcoverPoint hQ using hBoxes
  have hQopen (i : U) :
      IsOpen (PParabolic.Analysis.Comparison.comparisonBox (a i) (d i) (s i) (b i)) := by
    change IsOpen (PParabolic.Analysis.Comparison.spatialBox (a i) (d i) ×ˢ Ioo (s i) (b i))
    exact (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen (a i) (d i)).prod isOpen_Ioo
  have hQne (i : U) :
      (PParabolic.Analysis.Comparison.comparisonBox (a i) (d i) (s i) (b i)).Nonempty := by
    let z : PParabolic.Space n × ℝ :=
      (fun k => (a i k + d i k) / 2, (s i + b i) / 2)
    refine ⟨z, ?_⟩
    dsimp [z, PParabolic.Analysis.Comparison.comparisonBox]
    constructor
    · intro k
      constructor <;> linarith [had i k]
    · constructor <;> linarith [hsb i]
  have hQsub (i : U) : PParabolic.Analysis.Comparison.comparisonBox (a i) (d i) (s i) (b i) ⊆ U :=
    fun z hz => hQ i (subset_closure hz)
  have hFamily (i : U) :
      ∃ m M : ℝ,
        (∃ ζ : frontier U, f ζ = m ∧ ∀ ξ : frontier U, m ≤ f ξ) ∧
        (∃ ζ : frontier U, f ζ = M ∧ ∀ ξ : frontier U, f ξ ≤ M) ∧
        ∃ q : ℕ → {z : PParabolic.Space n × ℝ //
          z ∈ PParabolic.Analysis.Comparison.comparisonBox (a i) (d i) (s i) (b i)},
          DenseRange q ∧
          ∃ u : ℕ → PParabolic.Space n × ℝ → EReal,
            (∀ j, u j ∈ PParabolic.Perron.Internal.PotentialTheory.upperPerronClassFull p U f ∧
              ∀ z ∈ U, (m : EReal) ≤ u j z ∧ u j z ≤ (M : EReal)) ∧
            (∀ z, Antitone (fun j => u j z)) ∧
            ∀ k : ℕ, Tendsto (fun j => u j (q k).1) atTop
              (𝓝 (PParabolic.Perron.Internal.PotentialTheory.upperPerronEnvelopeFull p U f (q k).1)) := by
    exact PParabolic.Perron.Internal.PotentialTheory.upper_perron_dense_minima_dp21_staged
      hn p U hUne hU hUbdd f
      (PParabolic.Analysis.Comparison.comparisonBox (a i) (d i) (s i) (b i)) (hQne i) (hQopen i) (hQsub i)
  choose m M hm hM q hq u hu hanti hlimit using hFamily
  have hDP21 : ∀ i : U,
      (∃ ζ : frontier U, f ζ = m i ∧ ∀ ξ : frontier U, m i ≤ f ξ) ∧
      (∃ ζ : frontier U, f ζ = M i ∧ ∀ ξ : frontier U, f ξ ≤ M i) ∧
      DenseRange (q i) ∧
      (∀ j, u i j ∈ PParabolic.Perron.Internal.PotentialTheory.upperPerronClassFull p U f ∧
        ∀ z ∈ U, (m i : EReal) ≤ u i j z ∧ u i j z ≤ (M i : EReal)) ∧
      (∀ z, Antitone (fun j => u i j z)) ∧
      ∀ k : ℕ, Tendsto (fun j => u i j (q i k).1) atTop
        (𝓝 (PParabolic.Perron.Internal.PotentialTheory.upperPerronEnvelopeFull p U f (q i k).1)) := by
    intro i
    exact ⟨hm i, hM i, hq i, hu i, hanti i, hlimit i⟩
  have hOperatorExists (i : U) :
      ∃ P : {v : PParabolic.Space n × ℝ → ℝ //
          PParabolic.IsSuperparabolic p U (fun z => (v z : EReal)) ∧
          (∃ C : ℝ, ∀ z ∈ U, |v z| ≤ C)} → PParabolic.Space n × ℝ → ℝ,
        (∀ w, PParabolic.IsSuperparabolic p U (fun z => (P w z : EReal)) ∧
          (∃ C : ℝ, ∀ z ∈ U, |P w z| ≤ C) ∧
          (∀ z ∈ U, P w z ≤ w.1 z) ∧
          (∀ z ∈ U, z ∉ PParabolic.Analysis.Comparison.spatialBox (a i) (d i) ×ˢ Ioc (s i) (b i) →
            P w z = w.1 z) ∧
          PParabolic.IsPParabolic p (PParabolic.Analysis.Comparison.comparisonBox (a i) (d i) (s i) (b i)) (P w)) ∧
        (∀ w₁ w₂, (∀ z ∈ U, w₁.1 z ≤ w₂.1 z) →
          ∀ z ∈ U, P w₁ z ≤ P w₂ z) ∧
        (Bornology.IsBounded U → ∀ (g : C(frontier U, ℝ)) w,
          (fun z => (w.1 z : EReal)) ∈ PParabolic.upperPerronClass p U g →
          (fun z => (P w z : EReal)) ∈ PParabolic.upperPerronClass p U g) ∧
        (∀ w x, x ∈ PParabolic.Analysis.Comparison.spatialBox (a i) (d i) →
          Tendsto (fun t : ℝ => P w (x,t)) (𝓝[Iio (b i)] (b i))
            (𝓝 (P w (x,b i)))) :=
    PParabolic.Perron.Internal.Resolutivity.Perron.lower_poisson_modification hn p U hU
      (a i) (d i) (had i) (s i) (b i) (hsb i) (hQ i)
  choose P hOperator using hOperatorExists
  have hUpper := PParabolic.Perron.Internal.PotentialTheory.upper_perron_d9a_full_range_staged
    hn p U hUne hU hUbdd f a d s b had hsb hQ hcoverPoint m M q u P hDP21 hOperator
  exact ⟨hUpper.1, hUpper.2.1, hUpper.2.2.1⟩

/-- The lower Perron interior regularity conclusion follows by applying the
full-range upper result to the negated datum and using literal Perron duality. -/
theorem _root_.PParabolic.Perron.Internal.PotentialTheory.lower_perron_interior_full_range_source {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) (U : Set (PParabolic.Space n × ℝ)) (hUne : U.Nonempty)
    (hU : IsOpen U) (hUbdd : Bornology.IsBounded U)
    (f : C(frontier U, ℝ)) :
    (∀ z ∈ U,
      PParabolic.lowerPerronEnvelope p U f z ≠ ⊥ ∧
      PParabolic.lowerPerronEnvelope p U f z ≠ ⊤) ∧
    PParabolic.IsPParabolic p U
      (fun z => (PParabolic.lowerPerronEnvelope p U f z).toReal) ∧
    ∀ z ∈ U,
      (((PParabolic.lowerPerronEnvelope p U f z).toReal : ℝ) : EReal) =
        PParabolic.lowerPerronEnvelope p U f z := by
  classical
  let H : PParabolic.Space n × ℝ → EReal := PParabolic.upperPerronEnvelope p U (-f)
  let L : PParabolic.Space n × ℝ → EReal := PParabolic.lowerPerronEnvelope p U f
  have hUpper := PParabolic.Perron.Internal.PotentialTheory.d9b_upper_d9a hn p U hUne hU hUbdd (-f)
  have hDual := PParabolic.Perron.Internal.PotentialTheory.perron_duality_and_weak_negation p U f
  have hEnvelope (z : PParabolic.Space n × ℝ) : L z = -H z := by
    change (⨆ v : PParabolic.lowerPerronClass p U f, v.1 z) =
      -(⨅ v : PParabolic.upperPerronClass p U (-f), v.1 z)
    exact hDual.2.1 z
  have hFinite : ∀ z ∈ U, L z ≠ ⊥ ∧ L z ≠ ⊤ := by
    intro z hz
    have hH := hUpper.1 z hz
    constructor
    · intro hL
      have hNeg : -H z = ⊥ := by rw [← hEnvelope z]; exact hL
      have hTop : H z = ⊤ := by simpa using congrArg (fun x : EReal => -x) hNeg
      exact hH.2 hTop
    · intro hL
      have hNeg : -H z = ⊤ := by rw [← hEnvelope z]; exact hL
      have hBot : H z = ⊥ := by simpa using congrArg (fun x : EReal => -x) hNeg
      exact hH.1 hBot
  have hRealIdentity : ∀ z ∈ U, (((L z).toReal : ℝ) : EReal) = L z := by
    intro z hz
    calc
      (((L z).toReal : ℝ) : EReal) = ((-(H z).toReal : ℝ) : EReal) := by
        rw [hEnvelope z]
        simp
      _ = -(H z) := by
        rw [EReal.coe_neg, hUpper.2.2 z hz]
      _ = L z := (hEnvelope z).symm
  have hRealFunctions :
      (fun z => (L z).toReal) = (fun z => -(H z).toReal) := by
    funext z
    rw [hEnvelope z]
    simp
  have hContinuous : ContinuousOn (fun z => (L z).toReal) U := by
    rw [hRealFunctions]
    exact hUpper.2.1.1.neg
  have hWeakNeg : PParabolic.IsWeakSolution p U
      (fun z => -(H z).toReal) :=
    hDual.2.2 (fun z => (H z).toReal) hUpper.2.1.2
  have hWeak : PParabolic.IsWeakSolution p U (fun z => (L z).toReal) := by
    rw [hRealFunctions]
    exact hWeakNeg
  exact ⟨hFinite, ⟨hContinuous, hWeak⟩, hRealIdentity⟩

end Wiener.PotentialTheory
