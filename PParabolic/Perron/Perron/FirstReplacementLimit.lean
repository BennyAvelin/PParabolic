/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
import PParabolic.Analysis.Exponent
import PParabolic.Supersolutions.Classes
import PParabolic.Equation.Weak.OpenDomain
import Mathlib.Tactic
import PParabolic.Supersolutions.Majorants
import PParabolic.Perron.Perron.LowerPoissonModification
import PParabolic.Perron.Perron.BoundedOpenComparison
public import PParabolic.Perron.Perron
public import PParabolic.Perron.Perron.EnvelopeOrderAndFiniteness
import PParabolic.Obstacle.Resolutivity.Perron.BoundedMonotoneSolutionLimit
public import PParabolic.Perron.Perron.DenseUpperEnvelopeMinima
import PParabolic.Perron.Perron.UpperCompetitorBounds
import PParabolic.Perron.Perron.RealClassAdapter
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Perron
end Wiener.Resolutivity.Perron

public section
noncomputable section

open Set Filter Wiener Wiener.Comparison Wiener.LocalEnergy.Weak
open scoped Topology

namespace Wiener.Resolutivity.Perron

/-- Full-range literal upper Perron class, with the source's real lower bound
and full-boundary liminf condition. -/
@[expose] def _root_.PParabolic.Perron.Internal.Resolutivity.Perron.upperPerronClassFull {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (f : ContinuousMap (frontier U) ℝ) :
    Set (PParabolic.Space n × ℝ → EReal) :=
  PParabolic.upperPerronClass p U f

/-- Full-range literal extended-real infimum of the upper Perron class. -/
@[expose] noncomputable def _root_.PParabolic.Perron.Internal.Resolutivity.Perron.upperPerronEnvelopeFull {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (f : ContinuousMap (frontier U) ℝ)
    (z : PParabolic.Space n × ℝ) : EReal :=
  PParabolic.upperPerronEnvelope p U f z


/-- Full-range literal lower Perron class used by the competitor theorem. -/
@[expose] def _root_.PParabolic.Perron.Internal.Resolutivity.Perron.lowerPerronClassFull {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (f : ContinuousMap (frontier U) ℝ) :
    Set (PParabolic.Space n × ℝ → EReal) :=
  PParabolic.lowerPerronClass p U f

/-- Full-range literal extended-real supremum of the lower Perron class. -/
@[expose] noncomputable def _root_.PParabolic.Perron.Internal.Resolutivity.Perron.lowerPerronEnvelopeFull {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (f : ContinuousMap (frontier U) ℝ)
    (z : PParabolic.Space n × ℝ) : EReal :=
  PParabolic.lowerPerronEnvelope p U f z

/-- Assuming a dense Perron witness family (`hDP21`), a replacement operator
(`hDP1`), and the competitor lower-bound statement (`hUpperCompetitor`), the
first replacement limit retains these supplied objects in the conclusion. -/
theorem _root_.PParabolic.Perron.Internal.Resolutivity.Perron.first_replacement_limit_for_given_family
    {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (_hU : IsOpen U) (_hUne : U.Nonempty)
    (hUbdd : Bornology.IsBounded U)
    (f : ContinuousMap (frontier U) ℝ)
    (a d : PParabolic.Space n) (_had : ∀ i, a i < d i) (s b : ℝ) (_hsb : s < b)
    (hQ : closure (PParabolic.Analysis.Comparison.comparisonBox a d s b) ⊆ U)
    (m M : ℝ)
    (q : ℕ → {z : PParabolic.Space n × ℝ // z ∈ PParabolic.Analysis.Comparison.comparisonBox a d s b})
    (u : ℕ → PParabolic.Space n × ℝ → EReal)
    (hDP21 : ((∃ ζ : frontier U, f ζ = m ∧ ∀ ξ : frontier U, m ≤ f ξ) ∧
      (∃ ζ : frontier U, f ζ = M ∧ ∀ ξ : frontier U, f ξ ≤ M) ∧
      DenseRange q ∧
      (∀ j, u j ∈ PParabolic.Perron.Internal.PotentialTheory.upperPerronClassFull p U f ∧
        ∀ z ∈ U, (m : EReal) ≤ u j z ∧ u j z ≤ (M : EReal)) ∧
      (∀ z, Antitone (fun j => u j z)) ∧
      ∀ i, Tendsto (fun j => u j (q i).1) atTop
        (𝓝 (PParabolic.Perron.Internal.PotentialTheory.upperPerronEnvelopeFull p U f (q i).1))))
    (P : {v : PParabolic.Space n × ℝ → ℝ //
      PParabolic.IsSuperparabolic p U (fun z => (v z : EReal)) ∧
      (∃ C : ℝ, ∀ z ∈ U, |v z| ≤ C)} → PParabolic.Space n × ℝ → ℝ)
    (hDP1 : ((∀ w, PParabolic.IsSuperparabolic p U (fun z => (P w z : EReal)) ∧
        (∃ C : ℝ, ∀ z ∈ U, |P w z| ≤ C) ∧
        (∀ z ∈ U, P w z ≤ w.1 z) ∧
        (∀ z ∈ U, z ∉ PParabolic.Analysis.Comparison.spatialBox a d ×ˢ Ioc s b → P w z = w.1 z) ∧
        PParabolic.IsPParabolic p (PParabolic.Analysis.Comparison.comparisonBox a d s b) (P w)) ∧
      (∀ w₁ w₂, (∀ z ∈ U, w₁.1 z ≤ w₂.1 z) →
        ∀ z ∈ U, P w₁ z ≤ P w₂ z) ∧
      (Bornology.IsBounded U → ∀ (g : ContinuousMap (frontier U) ℝ) w,
        (fun z => (w.1 z : EReal)) ∈ PParabolic.Perron.Internal.Resolutivity.Perron.upperPerronClassFull p U g →
        (fun z => (P w z : EReal)) ∈ PParabolic.Perron.Internal.Resolutivity.Perron.upperPerronClassFull p U g) ∧
      (∀ w x, x ∈ PParabolic.Analysis.Comparison.spatialBox a d →
        Tendsto (fun t : ℝ => P w (x,t)) (𝓝[Iio b] b)
          (𝓝 (P w (x,b))))))
    (hUpperCompetitor :
      (∃ ζ : frontier U, f ζ = m) ∧
      (∀ ζ : frontier U, m ≤ f ζ) ∧
      (fun _ : PParabolic.Space n × ℝ => (m : EReal)) ∈
        PParabolic.lowerPerronClass p U f ∧
      ∀ v ∈ PParabolic.upperPerronClass p U f,
        ∀ z ∈ U, (m : EReal) ≤ v z) :
      ((∃ ζ : frontier U, f ζ = m) ∧ (∀ ζ, m ≤ f ζ) ∧
      (∃ ζ : frontier U, f ζ = M) ∧ (∀ ζ, f ζ ≤ M) ∧
      DenseRange q ∧
      (∀ j, u j ∈ PParabolic.Perron.Internal.Resolutivity.Perron.upperPerronClassFull p U f ∧
        ∀ z ∈ U, (m : EReal) ≤ u j z ∧ u j z ≤ (M : EReal)) ∧
      (∀ j z, z ∈ U → u (j + 1) z ≤ u j z) ∧
      (∀ i, Tendsto (fun j => u j (q i).1) atTop
        (𝓝 (PParabolic.Perron.Internal.Resolutivity.Perron.upperPerronEnvelopeFull p U f (q i).1)))) ∧
      ((∀ w, PParabolic.IsSuperparabolic p U (fun z => (P w z : EReal)) ∧
        (∃ C : ℝ, ∀ z ∈ U, |P w z| ≤ C) ∧
        (∀ z ∈ U, P w z ≤ w.1 z) ∧
        (∀ z ∈ U, z ∉ PParabolic.Analysis.Comparison.spatialBox a d ×ˢ Ioc s b → P w z = w.1 z) ∧
        PParabolic.IsPParabolic p (PParabolic.Analysis.Comparison.comparisonBox a d s b) (P w)) ∧
      (∀ w₁ w₂, (∀ z ∈ U, w₁.1 z ≤ w₂.1 z) →
        ∀ z ∈ U, P w₁ z ≤ P w₂ z) ∧
      (Bornology.IsBounded U → ∀ (g : ContinuousMap (frontier U) ℝ) w,
        (fun z => (w.1 z : EReal)) ∈ PParabolic.Perron.Internal.Resolutivity.Perron.upperPerronClassFull p U g →
        (fun z => (P w z : EReal)) ∈ PParabolic.Perron.Internal.Resolutivity.Perron.upperPerronClassFull p U g) ∧
      (∀ w x, x ∈ PParabolic.Analysis.Comparison.spatialBox a d →
        Tendsto (fun t : ℝ => P w (x,t)) (𝓝[Iio b] b)
          (𝓝 (P w (x,b))))) ∧
      (fun _ : PParabolic.Space n × ℝ => (m : EReal)) ∈ PParabolic.Perron.Internal.Resolutivity.Perron.lowerPerronClassFull p U f ∧
      (∀ v ∈ PParabolic.Perron.Internal.Resolutivity.Perron.upperPerronClassFull p U f, ∀ z ∈ U, (m : EReal) ≤ v z) ∧
      ∃ w : ℕ → {u : PParabolic.Space n × ℝ → ℝ //
        PParabolic.IsSuperparabolic p U (fun z => (u z : EReal)) ∧
        (∃ C : ℝ, ∀ z ∈ U, |u z| ≤ C)},
        (∀ j, (fun z => ((w j).1 z : EReal)) ∈ PParabolic.Perron.Internal.Resolutivity.Perron.upperPerronClassFull p U f) ∧
        (∀ j z, z ∈ U → m ≤ (w j).1 z ∧ (w j).1 z ≤ M) ∧
        (∀ j z, z ∈ U → ((w j).1 z : EReal) = u j z) ∧
        ∃ hseq : ℕ → PParabolic.Space n × ℝ → ℝ,
          (∀ j z, hseq j z = P (w j) z) ∧
          (∀ j z, z ∈ U →
            ((fun y => (hseq j y : EReal)) ∈ PParabolic.Perron.Internal.Resolutivity.Perron.upperPerronClassFull p U f ∧
              m ≤ hseq j z ∧ hseq j z ≤ M ∧
              PParabolic.Perron.Internal.Resolutivity.Perron.upperPerronEnvelopeFull p U f z ≤ (hseq j z : EReal) ∧
              (hseq j z : EReal) ≤ u j z)) ∧
          (∀ j, PParabolic.IsPParabolic p (PParabolic.Analysis.Comparison.comparisonBox a d s b) (hseq j)) ∧
          (∀ j z, z ∈ U → hseq (j + 1) z ≤ hseq j z) ∧
          ∃ h : PParabolic.Space n × ℝ → ℝ,
            PParabolic.IsPParabolic p (PParabolic.Analysis.Comparison.comparisonBox a d s b) h ∧
            (∀ z, z ∈ PParabolic.Analysis.Comparison.comparisonBox a d s b → m ≤ h z ∧ h z ≤ M) ∧
            (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K →
              K ⊆ PParabolic.Analysis.Comparison.comparisonBox a d s b → TendstoUniformlyOn hseq h atTop K) ∧
            (∀ z, z ∈ PParabolic.Analysis.Comparison.comparisonBox a d s b → h z = ⨅ j : ℕ, hseq j z) ∧
            (∀ z, z ∈ PParabolic.Analysis.Comparison.comparisonBox a d s b →
              PParabolic.Perron.Internal.Resolutivity.Perron.upperPerronEnvelopeFull p U f z ≤ (h z : EReal)) ∧
            (∀ i, (h (q i).1 : EReal) =
              PParabolic.Perron.Internal.Resolutivity.Perron.upperPerronEnvelopeFull p U f (q i).1) := by
  classical
  have hQopen : IsOpen (PParabolic.Analysis.Comparison.comparisonBox a d s b) :=
    (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen a d).prod isOpen_Ioo
  have hQU : PParabolic.Analysis.Comparison.comparisonBox a d s b ⊆ U := fun z hz => hQ (subset_closure hz)
  rcases hDP21 with ⟨hmatt, hMatt, hq, hu, hanti, hconv⟩
  rcases hmatt with ⟨ζm, hζm, hm⟩
  rcases hMatt with ⟨ζM, hζM, hM⟩
  have hmattSource : ∃ ζ : frontier U, f ζ = m := ⟨ζm, hζm⟩
  have hMattSource : ∃ ζ : frontier U, f ζ = M := ⟨ζM, hζM⟩
  have hdec : ∀ j z, z ∈ U → u (j + 1) z ≤ u j z := by
    intro j z _hz
    exact hanti z (Nat.le_succ j)
  have hDP21Source :
      ((∃ ζ : frontier U, f ζ = m) ∧ (∀ ζ, m ≤ f ζ) ∧
        (∃ ζ : frontier U, f ζ = M) ∧ (∀ ζ, f ζ ≤ M) ∧
        DenseRange q ∧
        (∀ j, u j ∈ PParabolic.Perron.Internal.Resolutivity.Perron.upperPerronClassFull p U f ∧
          ∀ z ∈ U, (m : EReal) ≤ u j z ∧ u j z ≤ (M : EReal)) ∧
        (∀ j z, z ∈ U → u (j + 1) z ≤ u j z) ∧
        (∀ i, Tendsto (fun j => u j (q i).1) atTop
          (𝓝 (PParabolic.Perron.Internal.Resolutivity.Perron.upperPerronEnvelopeFull p U f (q i).1)))) := by
    exact ⟨hmattSource, hm, hMattSource, hM, hq, hu, hdec, hconv⟩
  rcases hUpperCompetitor with ⟨_hminatt, _hmin, hconstantSource, hcompSource⟩
  have hconstantLower :
      (fun _ : PParabolic.Space n × ℝ => (m : EReal)) ∈ PParabolic.Perron.Internal.Resolutivity.Perron.lowerPerronClassFull p U f :=
    hconstantSource
  have hcompSame :
      ∀ v ∈ PParabolic.Perron.Internal.Resolutivity.Perron.upperPerronClassFull p U f, ∀ z ∈ U,
        (m : EReal) ≤ v z := hcompSource
  refine ⟨hDP21Source, hDP1, hconstantLower, hcompSame, ?_⟩
  have hPmono := hDP1.2.1
  have hPupper (w : {u : PParabolic.Space n × ℝ → ℝ //
      PParabolic.IsSuperparabolic p U (fun z => (u z : EReal)) ∧
      (∃ C : ℝ, ∀ z ∈ U, |u z| ≤ C)})
      (hw : (fun z => (w.1 z : EReal)) ∈ PParabolic.Perron.Internal.Resolutivity.Perron.upperPerronClassFull p U f) :
      (fun z => (P w z : EReal)) ∈ PParabolic.Perron.Internal.Resolutivity.Perron.upperPerronClassFull p U f :=
    hDP1.2.2.1 hUbdd f w hw
  have hPAdapt (w : {u : PParabolic.Space n × ℝ → ℝ //
      PParabolic.IsSuperparabolic p U (fun z => (u z : EReal)) ∧
      (∃ C : ℝ, ∀ z ∈ U, |u z| ≤ C)}) :
      PParabolic.IsSuperparabolic p U (fun z => (P w z : EReal)) ∧
      (∃ C : ℝ, ∀ z ∈ U, |P w z| ≤ C) ∧
      (∀ z ∈ U, z ∉ PParabolic.Analysis.Comparison.spatialBox a d ×ˢ Ioc s b → P w z = w.1 z) ∧
      PParabolic.IsPParabolic p (PParabolic.Analysis.Comparison.comparisonBox a d s b) (P w) ∧
      (∀ z ∈ U, P w z ≤ w.1 z) ∧
      (∀ x ∈ PParabolic.Analysis.Comparison.spatialBox a d,
        Tendsto (fun t : ℝ => P w (x,t)) (𝓝[Iio b] b)
          (𝓝 (P w (x,b)))) := by
    rcases hDP1.1 w with ⟨hsuper, hbound, hbelow, hagree, hpar⟩
    exact ⟨hsuper, hbound, hagree, hpar, hbelow, hDP1.2.2.2 w⟩
  let C : ℝ := max |m| |M|
  have hCnonneg : 0 ≤ C := by dsimp [C]; positivity
  let ureal : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z => (u j z).toReal
  have hreal_eq (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ U) :
      ((ureal j z : ℝ) : EReal) = u j z := by
    have hbounds := (hu j).2 z hz
    have htop : u j z ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top M) hbounds.2
    have hbot : u j z ≠ ⊥ :=
      ne_of_gt ((EReal.bot_lt_coe m).trans_le hbounds.1)
    exact EReal.coe_toReal htop hbot
  have hreal_class (j : ℕ) :
      (fun z => (ureal j z : EReal)) ∈ PParabolic.Perron.Internal.Resolutivity.Perron.upperPerronClassFull p U f := by
    have hRep := PParabolic.Perron.Internal.PotentialTheory.bounded_upper_perron_real_representative_full p U f (u j)
      (hu j).1 m M (fun z hz => (hu j).2 z hz)
    rcases hRep with ⟨_heq, hcls, _hbound⟩
    have hEq :
        (fun z => (ureal j z : EReal)) = fun z => ((u j z).toReal : EReal) := rfl
    rw [hEq]
    exact hcls
  have hreal_bounds (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ U) :
      m ≤ ureal j z ∧ ureal j z ≤ M := by
    obtain ⟨hlo, hhi⟩ := (hu j).2 z hz
    rw [← hreal_eq j z hz] at hlo hhi
    exact ⟨EReal.coe_le_coe_iff.mp hlo, EReal.coe_le_coe_iff.mp hhi⟩
  let w : ℕ → {u : PParabolic.Space n × ℝ → ℝ //
      PParabolic.IsSuperparabolic p U (fun z => (u z : EReal)) ∧
      (∃ C : ℝ, ∀ z ∈ U, |u z| ≤ C)} := fun j => by
    refine ⟨ureal j, ?_⟩
    refine ⟨?_, ⟨C, ?_⟩⟩
    · exact (hreal_class j).1
    · intro z hz
      obtain ⟨hlo, hhi⟩ := hreal_bounds j z hz
      have hlo' : -|m| ≤ ureal j z := by
        exact le_trans (neg_abs_le m) hlo
      have hhi' : ureal j z ≤ |M| := le_trans hhi (le_abs_self M)
      have hClo : -C ≤ -|m| := by
        dsimp [C]
        exact neg_le_neg (le_max_left _ _)
      have hChi : |M| ≤ C := by
        dsimp [C]
        exact le_max_right _ _
      exact abs_le.mpr ⟨hClo.trans hlo', hhi'.trans hChi⟩
  let hseq : ℕ → PParabolic.Space n × ℝ → ℝ := fun j => P (w j)
  have hseqclass (j : ℕ) :
      (fun z => (hseq j z : EReal)) ∈ PParabolic.Perron.Internal.Resolutivity.Perron.upperPerronClassFull p U f := by
    exact hPupper (w j) (hreal_class j)
  have hseq_parabolic (j : ℕ) :
      PParabolic.IsPParabolic p (PParabolic.Analysis.Comparison.comparisonBox a d s b) (hseq j) := (hPAdapt (w j)).2.2.2.1
  have hseq_le_u (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ U) :
      (hseq j z : EReal) ≤ u j z := by
    have hle := (hPAdapt (w j)).2.2.2.2.1 z hz
    rw [← hreal_eq j z hz]
    exact EReal.coe_le_coe_iff.mpr hle
  have hseq_lower (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ U) :
      m ≤ hseq j z := by
    have hbound := hcompSame
      (fun y => (hseq j y : EReal)) (hseqclass j) z hz
    exact EReal.coe_le_coe_iff.mp hbound
  have hseq_upper (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ U) :
      hseq j z ≤ M := by
    have hle := hseq_le_u j z hz
    have hhi := (hu j).2 z hz |>.2
    exact EReal.coe_le_coe_iff.mp (le_trans hle hhi)
  have hseq_H (j : ℕ) (z : PParabolic.Space n × ℝ) :
      PParabolic.Perron.Internal.Resolutivity.Perron.upperPerronEnvelopeFull p U f z ≤ (hseq j z : EReal) := by
    change (⨅ v : {v : PParabolic.Space n × ℝ → EReal //
        v ∈ PParabolic.Perron.Internal.Resolutivity.Perron.upperPerronClassFull p U f}, v.1 z) ≤ _
    exact iInf_le
      (fun v : {v : PParabolic.Space n × ℝ → EReal //
        v ∈ PParabolic.Perron.Internal.Resolutivity.Perron.upperPerronClassFull p U f} => v.1 z)
      ⟨fun y => (hseq j y : EReal), hseqclass j⟩
  have hseq_decreasing (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ U) :
      hseq (j + 1) z ≤ hseq j z := by
    exact hPmono (w (j + 1)) (w j) (by
      intro y hy
      have huv : (ureal (j + 1) y : EReal) ≤ (ureal j y : EReal) := by
        rw [hreal_eq (j + 1) y hy, hreal_eq j y hy]
        exact hdec j y hy
      exact EReal.coe_le_coe_iff.mp huv) z hz
  have hseq_abs (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ PParabolic.Analysis.Comparison.comparisonBox a d s b) :
      |hseq j z| ≤ C := by
    have hzU := hQU hz
    have hlo := hseq_lower j z hzU
    have hhi := hseq_upper j z hzU
    have hlo' : -|m| ≤ hseq j z := (neg_abs_le m).trans hlo
    have hhi' : hseq j z ≤ |M| := hhi.trans (le_abs_self M)
    have hClo : -C ≤ -|m| := by
      dsimp [C]
      exact neg_le_neg (le_max_left _ _)
    have hChi : |M| ≤ C := by
      dsimp [C]
      exact le_max_right _ _
    exact abs_le.mpr ⟨hClo.trans hlo', hhi'.trans hChi⟩
  have hdecreasingQ : ∀ j z, z ∈ PParabolic.Analysis.Comparison.comparisonBox a d s b →
      hseq (j + 1) z ≤ hseq j z := fun j z hz => hseq_decreasing j z (hQU hz)
  obtain ⟨h, hhpar, hhbound, hhuniform, hhlimit⟩ :=
    PParabolic.Obstacle.Internal.Resolutivity.Perron.bounded_monotone_solution_limit hn p (PParabolic.Analysis.Comparison.comparisonBox a d s b) hQopen
      hseq C hCnonneg hseq_parabolic hseq_abs (Or.inr hdecreasingQ)
  have hpoint (z : PParabolic.Space n × ℝ) (hz : z ∈ PParabolic.Analysis.Comparison.comparisonBox a d s b) :
      Tendsto (fun j => hseq j z) atTop (𝓝 (h z)) := by
    have hUni := hhuniform {z} isCompact_singleton
      (singleton_subset_iff.mpr hz)
    rw [Metric.tendstoUniformlyOn_iff] at hUni
    apply Metric.tendsto_nhds.2
    intro ε hε
    filter_upwards [hUni ε hε] with j hj
    have hjz := hj z (by simp)
    calc
      dist (hseq j z) (h z) = dist (h z) (hseq j z) := dist_comm _ _
      _ < ε := hjz
  have hpointInf (z : PParabolic.Space n × ℝ)
      (hz : z ∈ PParabolic.Analysis.Comparison.comparisonBox a d s b) :
      Tendsto (fun j => hseq j z) atTop (𝓝 (⨅ j : ℕ, hseq j z)) := by
    have hanti : Antitone (fun j => hseq j z) :=
      antitone_nat_of_succ_le (fun j => hdecreasingQ j z hz)
    have hlower : BddBelow (Set.range (fun j => hseq j z)) := by
      refine ⟨m, ?_⟩
      rintro y ⟨j, rfl⟩
      exact hseq_lower j z (hQU hz)
    simpa using tendsto_atTop_ciInf hanti hlower
  have hhinf : ∀ z, z ∈ PParabolic.Analysis.Comparison.comparisonBox a d s b →
      h z = ⨅ j : ℕ, hseq j z := by
    intro z hz
    exact tendsto_nhds_unique (hpoint z hz) (hpointInf z hz)
  have hHleH (z : PParabolic.Space n × ℝ) (hz : z ∈ PParabolic.Analysis.Comparison.comparisonBox a d s b) :
      PParabolic.Perron.Internal.Resolutivity.Perron.upperPerronEnvelopeFull p U f z ≤ (h z : EReal) := by
    have hmH : (m : EReal) ≤ PParabolic.Perron.Internal.Resolutivity.Perron.upperPerronEnvelopeFull p U f z := by
      change (m : EReal) ≤ ⨅ v : {v : PParabolic.Space n × ℝ → EReal //
        v ∈ PParabolic.Perron.Internal.Resolutivity.Perron.upperPerronClassFull p U f}, v.1 z
      apply le_iInf
      intro v
      exact hcompSame v.1 v.2 z (hQU hz)
    have hHhj : PParabolic.Perron.Internal.Resolutivity.Perron.upperPerronEnvelopeFull p U f z ≤ (hseq 0 z : EReal) := hseq_H 0 z
    have hbot : PParabolic.Perron.Internal.Resolutivity.Perron.upperPerronEnvelopeFull p U f z ≠ ⊥ :=
      ne_of_gt ((EReal.bot_lt_coe m).trans_le hmH)
    have htop : PParabolic.Perron.Internal.Resolutivity.Perron.upperPerronEnvelopeFull p U f z ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt hHhj (EReal.coe_lt_top _))
    have hfinite := EReal.coe_toReal htop hbot
    have hrealLower : (PParabolic.Perron.Internal.Resolutivity.Perron.upperPerronEnvelopeFull p U f z).toReal ≤ h z := by
      rw [hhinf z hz]
      apply ge_of_tendsto (hpointInf z hz)
      exact Filter.Eventually.of_forall fun j => by
        have hh := hseq_H j z
        rw [← hfinite] at hh
        exact EReal.coe_le_coe_iff.mp hh
    rw [← hfinite]
    exact EReal.coe_le_coe_iff.mpr hrealLower
  refine ⟨w, ?_, ?_, ?_, hseq, ?_, ?_, ?_, ?_, ?_⟩
  · exact hreal_class
  · intro j z hz
    exact hreal_bounds j z hz
  · intro j z hz
    exact hreal_eq j z hz
  · intro j z
    rfl
  · intro j z hz
    exact ⟨hseqclass j, hseq_lower j z hz, hseq_upper j z hz,
      hseq_H j z, hseq_le_u j z hz⟩
  · exact hseq_parabolic
  · exact hseq_decreasing
  · refine ⟨h, hhpar, ?_, hhuniform, ?_, ?_, ?_⟩
    · intro z hz
      have hlo : m ≤ h z := by
        apply ge_of_tendsto (hpoint z hz)
        exact Filter.Eventually.of_forall (fun j => hseq_lower j z (hQU hz))
      have hhi : h z ≤ M := by
        apply le_of_tendsto (hpoint z hz)
        exact Filter.Eventually.of_forall (fun j => hseq_upper j z (hQU hz))
      exact ⟨hlo, hhi⟩
    · exact hhinf
    · exact hHleH
    · intro i
      let z := (q i).1
      have hzQ : z ∈ PParabolic.Analysis.Comparison.comparisonBox a d s b := (q i).2
      have hzU : z ∈ U := hQU hzQ
      have hbelow : ∀ j, (h z : EReal) ≤ u j z := by
        intro j
        have hseqBdd : BddBelow (Set.range (fun k => hseq k z)) := by
          refine ⟨m, ?_⟩
          rintro y ⟨k, rfl⟩
          exact hseq_lower k z hzU
        have hInf : h z ≤ hseq j z := by
          rw [hhinf z hzQ]
          exact ciInf_le hseqBdd j
        exact (EReal.coe_le_coe_iff.mpr hInf).trans (hseq_le_u j z hzU)
      have hleH : (h z : EReal) ≤ PParabolic.Perron.Internal.Resolutivity.Perron.upperPerronEnvelopeFull p U f z :=
        ge_of_tendsto (hconv i) (Filter.Eventually.of_forall hbelow)
      exact le_antisymm hleH (hHleH z hzQ)


/-- Given a replacement operator (`hDP1`), the dense Perron witness and
competitor bounds supply the predicates required by the fixed-family theorem. -/
theorem _root_.PParabolic.Perron.Internal.Resolutivity.Perron.first_replacement_limit_landed_composition
    {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (hUne : U.Nonempty)
    (hUbdd : Bornology.IsBounded U)
    (f : ContinuousMap (frontier U) ℝ)
    (a d : PParabolic.Space n) (_had : ∀ i, a i < d i) (s b : ℝ) (_hsb : s < b)
    (hQ : closure (PParabolic.Analysis.Comparison.comparisonBox a d s b) ⊆ U)
    (P : {v : PParabolic.Space n × ℝ → ℝ //
      PParabolic.IsSuperparabolic p U (fun z => (v z : EReal)) ∧
      (∃ C : ℝ, ∀ z ∈ U, |v z| ≤ C)} → PParabolic.Space n × ℝ → ℝ)
    (hDP1 : ((∀ w, PParabolic.IsSuperparabolic p U (fun z => (P w z : EReal)) ∧
        (∃ C : ℝ, ∀ z ∈ U, |P w z| ≤ C) ∧
        (∀ z ∈ U, P w z ≤ w.1 z) ∧
        (∀ z ∈ U, z ∉ PParabolic.Analysis.Comparison.spatialBox a d ×ˢ Ioc s b → P w z = w.1 z) ∧
        PParabolic.IsPParabolic p (PParabolic.Analysis.Comparison.comparisonBox a d s b) (P w)) ∧
      (∀ w₁ w₂, (∀ z ∈ U, w₁.1 z ≤ w₂.1 z) →
        ∀ z ∈ U, P w₁ z ≤ P w₂ z) ∧
      (Bornology.IsBounded U → ∀ (g : ContinuousMap (frontier U) ℝ) w,
        (fun z => (w.1 z : EReal)) ∈ PParabolic.Perron.Internal.Resolutivity.Perron.upperPerronClassFull p U g →
        (fun z => (P w z : EReal)) ∈ PParabolic.Perron.Internal.Resolutivity.Perron.upperPerronClassFull p U g) ∧
      (∀ w x, x ∈ PParabolic.Analysis.Comparison.spatialBox a d →
        Tendsto (fun t : ℝ => P w (x,t)) (𝓝[Iio b] b)
          (𝓝 (P w (x,b)))))) :
    ∃ m M : ℝ,
      ∃ q : ℕ → {z : PParabolic.Space n × ℝ // z ∈ PParabolic.Analysis.Comparison.comparisonBox a d s b},
        ∃ u : ℕ → PParabolic.Space n × ℝ → EReal,
          ((∃ ζ : frontier U, f ζ = m ∧ ∀ ξ : frontier U, m ≤ f ξ) ∧
            (∃ ζ : frontier U, f ζ = M ∧ ∀ ξ : frontier U, f ξ ≤ M) ∧
            DenseRange q ∧
            (∀ j, u j ∈ PParabolic.Perron.Internal.PotentialTheory.upperPerronClassFull p U f ∧
              ∀ z ∈ U, (m : EReal) ≤ u j z ∧ u j z ≤ (M : EReal)) ∧
            (∀ z, Antitone (fun j => u j z)) ∧
            ∀ i, Tendsto (fun j => u j (q i).1) atTop
              (𝓝 (PParabolic.Perron.Internal.PotentialTheory.upperPerronEnvelopeFull p U f (q i).1))) ∧
          ((∃ ζ : frontier U, f ζ = m) ∧
            (∀ ζ : frontier U, m ≤ f ζ) ∧
            (fun _ : PParabolic.Space n × ℝ => (m : EReal)) ∈
              PParabolic.lowerPerronClass p U f ∧
            ∀ v ∈ PParabolic.upperPerronClass p U f,
              ∀ z ∈ U, (m : EReal) ≤ v z) ∧
      ((∃ ζ : frontier U, f ζ = m) ∧ (∀ ζ, m ≤ f ζ) ∧
      (∃ ζ : frontier U, f ζ = M) ∧ (∀ ζ, f ζ ≤ M) ∧
      DenseRange q ∧
      (∀ j, u j ∈ PParabolic.Perron.Internal.Resolutivity.Perron.upperPerronClassFull p U f ∧
        ∀ z ∈ U, (m : EReal) ≤ u j z ∧ u j z ≤ (M : EReal)) ∧
      (∀ j z, z ∈ U → u (j + 1) z ≤ u j z) ∧
      (∀ i, Tendsto (fun j => u j (q i).1) atTop
        (𝓝 (PParabolic.Perron.Internal.Resolutivity.Perron.upperPerronEnvelopeFull p U f (q i).1)))) ∧
      ((∀ w, PParabolic.IsSuperparabolic p U (fun z => (P w z : EReal)) ∧
        (∃ C : ℝ, ∀ z ∈ U, |P w z| ≤ C) ∧
        (∀ z ∈ U, P w z ≤ w.1 z) ∧
        (∀ z ∈ U, z ∉ PParabolic.Analysis.Comparison.spatialBox a d ×ˢ Ioc s b → P w z = w.1 z) ∧
        PParabolic.IsPParabolic p (PParabolic.Analysis.Comparison.comparisonBox a d s b) (P w)) ∧
      (∀ w₁ w₂, (∀ z ∈ U, w₁.1 z ≤ w₂.1 z) →
        ∀ z ∈ U, P w₁ z ≤ P w₂ z) ∧
      (Bornology.IsBounded U → ∀ (g : ContinuousMap (frontier U) ℝ) w,
        (fun z => (w.1 z : EReal)) ∈ PParabolic.Perron.Internal.Resolutivity.Perron.upperPerronClassFull p U g →
        (fun z => (P w z : EReal)) ∈ PParabolic.Perron.Internal.Resolutivity.Perron.upperPerronClassFull p U g) ∧
      (∀ w x, x ∈ PParabolic.Analysis.Comparison.spatialBox a d →
        Tendsto (fun t : ℝ => P w (x,t)) (𝓝[Iio b] b)
          (𝓝 (P w (x,b))))) ∧
      (fun _ : PParabolic.Space n × ℝ => (m : EReal)) ∈ PParabolic.Perron.Internal.Resolutivity.Perron.lowerPerronClassFull p U f ∧
      (∀ v ∈ PParabolic.Perron.Internal.Resolutivity.Perron.upperPerronClassFull p U f, ∀ z ∈ U, (m : EReal) ≤ v z) ∧
      ∃ w : ℕ → {u : PParabolic.Space n × ℝ → ℝ //
        PParabolic.IsSuperparabolic p U (fun z => (u z : EReal)) ∧
        (∃ C : ℝ, ∀ z ∈ U, |u z| ≤ C)},
        (∀ j, (fun z => ((w j).1 z : EReal)) ∈ PParabolic.Perron.Internal.Resolutivity.Perron.upperPerronClassFull p U f) ∧
        (∀ j z, z ∈ U → m ≤ (w j).1 z ∧ (w j).1 z ≤ M) ∧
        (∀ j z, z ∈ U → ((w j).1 z : EReal) = u j z) ∧
        ∃ hseq : ℕ → PParabolic.Space n × ℝ → ℝ,
          (∀ j z, hseq j z = P (w j) z) ∧
          (∀ j z, z ∈ U →
            ((fun y => (hseq j y : EReal)) ∈ PParabolic.Perron.Internal.Resolutivity.Perron.upperPerronClassFull p U f ∧
              m ≤ hseq j z ∧ hseq j z ≤ M ∧
              PParabolic.Perron.Internal.Resolutivity.Perron.upperPerronEnvelopeFull p U f z ≤ (hseq j z : EReal) ∧
              (hseq j z : EReal) ≤ u j z)) ∧
          (∀ j, PParabolic.IsPParabolic p (PParabolic.Analysis.Comparison.comparisonBox a d s b) (hseq j)) ∧
          (∀ j z, z ∈ U → hseq (j + 1) z ≤ hseq j z) ∧
          ∃ h : PParabolic.Space n × ℝ → ℝ,
            PParabolic.IsPParabolic p (PParabolic.Analysis.Comparison.comparisonBox a d s b) h ∧
            (∀ z, z ∈ PParabolic.Analysis.Comparison.comparisonBox a d s b → m ≤ h z ∧ h z ≤ M) ∧
            (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K →
              K ⊆ PParabolic.Analysis.Comparison.comparisonBox a d s b → TendstoUniformlyOn hseq h atTop K) ∧
            (∀ z, z ∈ PParabolic.Analysis.Comparison.comparisonBox a d s b → h z = ⨅ j : ℕ, hseq j z) ∧
            (∀ z, z ∈ PParabolic.Analysis.Comparison.comparisonBox a d s b →
              PParabolic.Perron.Internal.Resolutivity.Perron.upperPerronEnvelopeFull p U f z ≤ (h z : EReal)) ∧
            (∀ i, (h (q i).1 : EReal) =
              PParabolic.Perron.Internal.Resolutivity.Perron.upperPerronEnvelopeFull p U f (q i).1) := by
  classical
  have hQne : (PParabolic.Analysis.Comparison.comparisonBox a d s b).Nonempty := by
    let z : PParabolic.Space n × ℝ := (fun i => (a i + d i) / 2, (s + b) / 2)
    refine ⟨z, ?_⟩
    dsimp [z, PParabolic.Analysis.Comparison.comparisonBox]
    constructor
    · intro i
      constructor <;> linarith [_had i]
    · constructor <;> linarith [_hsb]
  have hQopen : IsOpen (PParabolic.Analysis.Comparison.comparisonBox a d s b) :=
    (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen a d).prod isOpen_Ioo
  have hQU : PParabolic.Analysis.Comparison.comparisonBox a d s b ⊆ U := fun z hz => hQ (subset_closure hz)
  obtain ⟨m, M, hmatt, hMatt, q, hq, u, hu, hanti, hconv⟩ :=
    PParabolic.Perron.Internal.PotentialTheory.upper_perron_dense_minima_dp21_staged
      hn p U hUne hU hUbdd f (PParabolic.Analysis.Comparison.comparisonBox a d s b) hQne hQopen hQU
  rcases hmatt with ⟨ζm, hζm, hm⟩
  rcases hMatt with ⟨ζM, hζM, hM⟩
  have hDP21Body :=
    (show
      ((∃ ζ : frontier U, f ζ = m ∧ ∀ ξ : frontier U, m ≤ f ξ) ∧
        (∃ ζ : frontier U, f ζ = M ∧ ∀ ξ : frontier U, f ξ ≤ M) ∧
        DenseRange q ∧
        (∀ j, u j ∈ PParabolic.Perron.Internal.PotentialTheory.upperPerronClassFull p U f ∧
          ∀ z ∈ U, (m : EReal) ≤ u j z ∧ u j z ≤ (M : EReal)) ∧
        (∀ z, Antitone (fun j => u j z)) ∧
        ∀ i, Tendsto (fun j => u j (q i).1) atTop
          (𝓝 (PParabolic.Perron.Internal.PotentialTheory.upperPerronEnvelopeFull p U f (q i).1))) from
      ⟨⟨ζm, hζm, hm⟩, ⟨ζM, hζM, hM⟩, hq, hu, hanti, hconv⟩)
  obtain ⟨mC, hmCatt, hmC, hconstantC, hcompC⟩ :=
    PParabolic.Perron.Internal.PotentialTheory.upper_perron_competitor_lower_bound_source
      hn p U hUne hU hUbdd f
  have hmLeC : m ≤ mC := by
    rcases hmCatt with ⟨ζ, hζ⟩
    rw [← hζ]
    exact hm ζ
  have hmCLe : mC ≤ m := by
    rw [← hζm]
    exact hmC ζm
  have hmEq : mC = m := le_antisymm hmCLe hmLeC
  have hconstantAtm :
      (fun _ : PParabolic.Space n × ℝ => (m : EReal)) ∈
        PParabolic.lowerPerronClass p U f := by
    simpa [hmEq] using hconstantC
  have hcompAtm :
      ∀ v ∈ PParabolic.upperPerronClass p U f,
        ∀ z ∈ U, (m : EReal) ≤ v z := by
    intro v hv z hz
    simpa [hmEq] using hcompC v hv z hz
  have hCompetitorBody :
      (∃ ζ : frontier U, f ζ = m) ∧
      (∀ ζ : frontier U, m ≤ f ζ) ∧
      (fun _ : PParabolic.Space n × ℝ => (m : EReal)) ∈
        PParabolic.lowerPerronClass p U f ∧
      ∀ v ∈ PParabolic.upperPerronClass p U f,
        ∀ z ∈ U, (m : EReal) ≤ v z :=
    ⟨⟨ζm, hζm⟩, hm, hconstantAtm, hcompAtm⟩
  exact ⟨m, M, q, u,
    And.intro hDP21Body
      (And.intro hCompetitorBody
        (PParabolic.Perron.Internal.Resolutivity.Perron.first_replacement_limit_for_given_family hn p U hU hUne hUbdd f
          a d _had s b _hsb hQ m M q u hDP21Body P hDP1 hCompetitorBody))⟩

end Wiener.Resolutivity.Perron
end
