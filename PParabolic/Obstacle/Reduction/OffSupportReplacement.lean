/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.Balayage
public import PParabolic.Analysis.Geometry.ComparisonTopology
public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.Supersolutions.Classes
public import PParabolic.Equation.API.ExplicitGradientWeakSolutions

import PParabolic.Regularity.Continuity.HomogeneousRegularity.Regularity
import PParabolic.Obstacle.Reduction.ContinuousEnvelope
import PParabolic.Obstacle.Reduction.BoundedReduction
import PParabolic.Analysis.Geometry.NestedSpaceTimeBoxes
import PParabolic.Perron.Perron.LowerPoissonModification
import PParabolic.Dirichlet.Comparison.OpenSetComparison
import PParabolic.Equation.Weak.RawCoherentAdapters
import PParabolic.Equation.Weak.OpenDomain.Locality
import PParabolic.Equation.Weak.Locality.OpenCover
import PParabolic.Equation.Weak.EnergyPassage.LocalGradientStability
import PParabolic.Supersolutions.Comparison.TranslationRestriction
import PParabolic.Supersolutions.Comparison.Locality
import PParabolic.Capacity.CountableSelectionSource
import PParabolic.Capacity.Capacity.BoundedReductionEnvelope
import PParabolic.Capacity.ReductionAndPenaltyConvergence

/-! Off-support homogeneous replacements and regularity of the canonical
balayage away from obstacle support. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal

namespace PParabolic.GeneralReference

private theorem lower_poisson_nonneg {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (U : Set (Space n × ℝ)) (a d : Space n) (s t : ℝ)
    (hQU : closure (Analysis.Comparison.comparisonBox a d s t) ⊆ U)
    (hQcompact : IsCompact (closure (Analysis.Comparison.comparisonBox a d s t)))
    (u w : Space n × ℝ → ℝ)
    (hu : IsSuperparabolic p U (fun z => (u z : EReal)))
    (hpatch : ∀ z ∈ U, z ∉ Analysis.Comparison.spatialBox a d ×ˢ Ioc s t → u z = w z)
    (hw : ∀ z ∈ U, 0 ≤ w z)
    (z : Space n × ℝ) (hz : z ∈ Analysis.Comparison.comparisonBox a d s t) :
    0 ≤ u z := by
  have hQopen : IsOpen (Analysis.Comparison.comparisonBox a d s t) :=
    (Equation.Internal.Comparison.spatialBox_isOpen a d).prod isOpen_Ioo
  have hQbounded : Bornology.IsBounded (Analysis.Comparison.comparisonBox a d s t) :=
    hQcompact.isBounded.subset subset_closure
  have hsuperQ := PParabolic.IsSuperparabolic.restrict_open hu hQopen
    (fun y hy => hQU (subset_closure hy))
  have hcompare (δ : ℝ) (hδ : 0 < δ) : (-δ : ℝ) ≤ u z := by
    have hconstSub : IsSubparabolic p (Analysis.Comparison.comparisonBox a d s t)
        (fun _ => ((-δ : ℝ) : EReal)) := by
      change IsSuperparabolic p (Analysis.Comparison.comparisonBox a d s t)
        (fun _ => -((-δ : ℝ) : EReal))
      simpa using IsSuperparabolic.const p _ hQopen δ
    have hbd : ∀ ζ ∈ frontier (Analysis.Comparison.comparisonBox a d s t), ζ.2 < t →
        ⊥ < Filter.liminf (fun y => (u y : EReal))
            (𝓝[Analysis.Comparison.comparisonBox a d s t] ζ) ∧
          Filter.limsup (fun _ : Space n × ℝ => ((-δ : ℝ) : EReal))
            (𝓝[Analysis.Comparison.comparisonBox a d s t] ζ) < ⊤ ∧
          Filter.limsup (fun _ : Space n × ℝ => ((-δ : ℝ) : EReal))
              (𝓝[Analysis.Comparison.comparisonBox a d s t] ζ) ≤
            Filter.liminf (fun y => (u y : EReal))
              (𝓝[Analysis.Comparison.comparisonBox a d s t] ζ) := by
      intro ζ hζ hζt
      have hneBot : NeBot (𝓝[Analysis.Comparison.comparisonBox a d s t] ζ) :=
        mem_closure_iff_nhdsWithin_neBot.mp (frontier_subset_closure hζ)
      have hζU : ζ ∈ U := hQU (frontier_subset_closure hζ)
      have hζnotQ : ζ ∉ Analysis.Comparison.comparisonBox a d s t := by
        rw [hQopen.frontier_eq] at hζ
        exact hζ.2
      have hζnotPatch : ζ ∉ Analysis.Comparison.spatialBox a d ×ˢ Ioc s t := by
        intro hactive
        apply hζnotQ
        exact ⟨hactive.1, hactive.2.1, hζt⟩
      have hζvalue : u ζ = w ζ := hpatch ζ hζU hζnotPatch
      have hζnonneg : (0 : EReal) ≤ (u ζ : EReal) := by
        rw [hζvalue]
        exact EReal.coe_le_coe_iff.mpr (hw ζ hζU)
      have hLSC : LowerSemicontinuousWithinAt (fun y => (u y : EReal)) U ζ := hu.1 ζ hζU
      have hδbelow : ((-δ : ℝ) : EReal) < (u ζ : EReal) := by
        exact (EReal.coe_lt_coe_iff.mpr (by linarith)).trans_le hζnonneg
      have heventU : ∀ᶠ y in 𝓝[U] ζ, ((-δ : ℝ) : EReal) < (u y : EReal) :=
        hLSC _ hδbelow
      have heventQ : ∀ᶠ y in 𝓝[Analysis.Comparison.comparisonBox a d s t] ζ,
          ((-δ : ℝ) : EReal) ≤ (u y : EReal) :=
        (heventU.filter_mono (nhdsWithin_mono ζ
          (fun y hy => hQU (subset_closure hy)))).mono (fun _ hy => hy.le)
      have hlim : ((-δ : ℝ) : EReal) ≤ Filter.liminf (fun y => (u y : EReal))
          (𝓝[Analysis.Comparison.comparisonBox a d s t] ζ) :=
        Filter.le_liminf_of_le (by isBoundedDefault) heventQ
      have hlimsup : Filter.limsup (fun _ : Space n × ℝ => ((-δ : ℝ) : EReal))
          (𝓝[Analysis.Comparison.comparisonBox a d s t] ζ) = ((-δ : ℝ) : EReal) :=
        @Filter.limsup_const EReal (Space n × ℝ) inferInstance
          (𝓝[Analysis.Comparison.comparisonBox a d s t] ζ) hneBot (-δ)
      refine ⟨(EReal.bot_lt_coe (-δ)).trans_le hlim, ?_, ?_⟩
      · rw [hlimsup]
        exact EReal.coe_lt_top (-δ)
      · rw [hlimsup]
        exact hlim
    have hcmp := PParabolic.Dirichlet.Internal.Comparison.open_set_superparabolic_comparison_source
      hn p hp (Analysis.Comparison.comparisonBox a d s t) hQopen hQbounded
      (fun y => (u y : EReal)) (fun _ => ((-δ : ℝ) : EReal)) hsuperQ hconstSub t hbd z hz
    exact EReal.coe_le_coe_iff.mp (hcmp hz.2.2)
  by_contra hnz
  have hneg : u z < 0 := lt_of_not_ge hnz
  have hδ : 0 < -u z / 2 := by linarith
  have h := hcompare (-u z / 2) hδ
  linarith

private theorem lower_poisson_nonneg_on_active {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (U : Set (Space n × ℝ)) (a d : Space n) (s t : ℝ)
    (hQU : closure (Analysis.Comparison.comparisonBox a d s t) ⊆ U)
    (hQcompact : IsCompact (closure (Analysis.Comparison.comparisonBox a d s t)))
    (u w : Space n × ℝ → ℝ)
    (hu : IsSuperparabolic p U (fun z => (u z : EReal)))
    (hpatch : ∀ z ∈ U, z ∉ Analysis.Comparison.spatialBox a d ×ˢ Ioc s t → u z = w z)
    (hw : ∀ z ∈ U, 0 ≤ w z)
    (htrace : ∀ x ∈ Analysis.Comparison.spatialBox a d,
      Tendsto (fun r : ℝ => u (x, r)) (𝓝[Iio t] t) (𝓝 (u (x, t)))) :
    ∀ z ∈ U, z ∈ Analysis.Comparison.spatialBox a d ×ˢ Ioc s t → 0 ≤ u z := by
  have hinside (z : Space n × ℝ)
      (hz : z ∈ Analysis.Comparison.comparisonBox a d s t) : 0 ≤ u z :=
    lower_poisson_nonneg hn p hp U a d s t hQU hQcompact u w hu hpatch hw z hz
  intro z hzU hzactive
  rcases z with ⟨x, r⟩
  rcases hzactive with ⟨hx, hrs, hrt⟩
  rcases lt_or_eq_of_le hrt with hrt | hrt
  · exact hinside (x, r) ⟨hx, hrs, hrt⟩
  · change r = t at hrt
    subst r
    have hEventuallyAbove : ∀ᶠ q in 𝓝[Iio t] t, s < q :=
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hrs)
    have hEventuallyNonneg : ∀ᶠ q in 𝓝[Iio t] t, 0 ≤ u (x, q) := by
      filter_upwards [hEventuallyAbove, self_mem_nhdsWithin] with q hsq hqt
      exact hinside (x, q) ⟨hx, hsq, hqt⟩
    exact le_of_tendsto_of_tendsto tendsto_const_nhds (htrace x hx) hEventuallyNonneg


private theorem antitone_subsequence_tendsto {v : ℕ → ℝ} {f : ℝ}
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (hanti : Antitone v)
    (hsub : Tendsto (fun k => v (φ k)) atTop (𝓝 f)) :
    Tendsto v atTop (𝓝 f) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hnear := (Metric.tendsto_nhds.mp hsub) ε hε
  obtain ⟨k, hk⟩ := hnear.exists
  have hfle (m : ℕ) : f ≤ v m := by
    have hneg : Tendsto (fun j => -v (φ j)) atTop (𝓝 (-f)) := by
      simpa using hsub.neg
    have hnegEventually : ∀ᶠ j in atTop, -v m ≤ -v (φ j) := by
      filter_upwards [hφ.tendsto_atTop.eventually_ge_atTop m] with j hj
      exact neg_le_neg (hanti hj)
    have hlim := _root_.ge_of_tendsto hneg hnegEventually
    linarith
  filter_upwards [Ici_mem_atTop (φ k)] with m hm
  have hupper : v m ≤ v (φ k) := hanti hm
  have hkdist : v (φ k) - f < ε := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hfle (φ k)))] at hk
    exact hk
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hfle m))]
  exact (sub_le_sub_right hupper f).trans_lt hkdist

private theorem bounded_antitone_homogeneous_limit {n : ℕ} {p : Exponent}
    (hn : 2 ≤ n) (hp : IsWienerExponent n p)
    (Q : Set (Space n × ℝ)) (hQ : IsOpen Q) (A : ℝ) (hA : 0 ≤ A)
    (v : ℕ → Space n × ℝ → ℝ)
    (hpara : ∀ i, IsPParabolic p Q (v i))
    (hbound : ∀ i z, z ∈ Q → 0 ≤ v i z ∧ v i z ≤ A)
    (hanti : ∀ z, z ∈ Q → Antitone (fun i => v i z)) :
    ∃ (G : ℕ → Space n × ℝ → HilbertVec n)
      (f : Space n × ℝ → ℝ) (H : Space n × ℝ → HilbertVec n),
      (∀ i, IsWeakSolutionWith p Q (v i) (G i)) ∧
      IsPParabolic p Q f ∧
      Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q f H ∧
      (∀ K : Set (Space n × ℝ), IsCompact K → K ⊆ Q →
        TendstoUniformlyOn v f atTop K) ∧
      (∀ K : Set (Space n × ℝ), IsCompact K → K ⊆ Q →
        Tendsto (fun i => eLpNorm
          (fun z => Equation.pFlux p (G i z) - Equation.pFlux p (H z))
          1 (volume.restrict K)) atTop (𝓝 0)) ∧
      (∀ z, z ∈ Q →
        PParabolic.Analysis.Comparison.lowerRegularization Q
          (fun y => ⨅ i, (v i y : EReal)) z = (f z : EReal)) := by
  classical
  let G : ℕ → Space n × ℝ → HilbertVec n := fun i =>
    Classical.choose ((PParabolic.isWeakSolution_iff_existsWith p Q (v i)).mpr
      (hpara i).2)
  have hG (i : ℕ) : IsWeakSolutionWith p Q (v i) (G i) :=
    Classical.choose_spec ((PParabolic.isWeakSolution_iff_existsWith p Q (v i)).mpr
      (hpara i).2)
  have hweak (i : ℕ) : IsWeakSolution p Q (v i) := (hpara i).2
  have hregularityBound :
      ∀ E : Set (Space n × ℝ), IsCompact E → E ⊆ Q →
        ∃ M : ℝ, 0 ≤ M ∧ ∀ i, ∀ᵐ z ∂volume.restrict E, |v i z| ≤ M := by
    intro E hE hEQ
    refine ⟨A, hA, ?_⟩
    intro i
    filter_upwards [ae_restrict_mem hE.measurableSet] with z hz
    have hb := hbound i z (hEQ hz)
    rw [abs_le]
    exact ⟨(neg_nonpos.mpr hA).trans hb.1, hb.2⟩
  have hpRange :
      (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val :=
    (isWienerExponent_iff n p).mp hp
  obtain ⟨vRep, f, φ, hcompact⟩ :=
    (PParabolic.Regularity.Internal.Legacy.LocalEnergy.Weak.bounded_homogeneous_regularity
      hn p hpRange).2.2.1 Q hQ v hweak hregularityBound
  rcases hcompact with ⟨hRep, hφ, hf, hUniformRep⟩
  have hRepPoint (i : ℕ) : ∀ z ∈ Q, vRep i z = v i z :=
    Measure.eqOn_open_of_ae_eq (hRep i).1 hQ (hRep i).2.1 (hpara i).1
  have hUniform (K : Set (Space n × ℝ)) (hK : IsCompact K) (hKQ : K ⊆ Q) :
      TendstoUniformlyOn (fun j => v (φ j)) f atTop K := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hnear := (Metric.tendstoUniformlyOn_iff.mp (hUniformRep K hK hKQ)) ε hε
    filter_upwards [hnear] with j hj
    intro z hz
    simpa only [hRepPoint (φ j) z (hKQ hz)] using hj z hz
  have hsubseqPoint (z : Space n × ℝ) (hz : z ∈ Q) :
      Tendsto (fun j => v (φ j) z) atTop (𝓝 (f z)) := by
    have hsingle := hUniform {z} isCompact_singleton (by simp [hz])
    exact hsingle.tendsto_at (by simp)
  have hpoint (z : Space n × ℝ) (hz : z ∈ Q) :
      Tendsto (fun i => v i z) atTop (𝓝 (f z)) :=
    antitone_subsequence_tendsto φ hφ (hanti z hz) (hsubseqPoint z hz)
  let g : Space n × ℝ → EReal := fun y => ⨅ i, (v i y : EReal)
  have hInfPoint (z : Space n × ℝ) (hz : z ∈ Q) : g z = (f z : EReal) := by
    change (⨅ i, (v i z : EReal)) = (f z : EReal)
    have hantiE : Antitone (fun i => (v i z : EReal)) := by
      intro i j hij
      exact EReal.coe_le_coe_iff.mpr (hanti z hz hij)
    have hInf := tendsto_atTop_iInf hantiE
    have hReal := EReal.tendsto_coe.mpr (hpoint z hz)
    exact tendsto_nhds_unique hInf hReal
  have hlimitAE : ∀ᵐ z ∂volume.restrict Q,
      Tendsto (fun i => v i z) atTop (𝓝 (f z)) := by
    filter_upwards [ae_restrict_mem hQ.measurableSet] with z hz
    exact hpoint z hz
  have hstableBound :
      ∀ K : Set (Space n × ℝ), IsCompact K → K ⊆ Q →
        ∃ lower upper : ℝ, ∀ i, ∀ᵐ z ∂volume.restrict K,
          lower ≤ v i z ∧ v i z ≤ upper := by
    intro K hK hKQ
    refine ⟨0, A, ?_⟩
    intro i
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    exact hbound i z (hKQ hz)
  have hweakWith (i : ℕ) : IsWeakSupersolutionWith p Q (v i) (G i) :=
    (IsWeakSolutionWith.to_sub_and_raw_super p Q (v i) (G i) (hG i)).2
  obtain ⟨H, hH, hstable⟩ :=
    PParabolic.Equation.LocalEnergy.Weak.exists_coherent_gradient_of_local_ae_limit
      hn hp Q hQ v G f hweakWith hstableBound hlimitAE
  have hflux : ∀ K : Set (Space n × ℝ), IsCompact K → K ⊆ Q →
      Tendsto (fun i => eLpNorm
        (fun z => Equation.pFlux p (G i z) - Equation.pFlux p (H z))
        1 (volume.restrict K)) atTop (𝓝 0) := by
    intro K hK hKQ
    rcases hstable K hK hKQ with ⟨_, _, _, _, _, _, _, hfluxL1, _, _⟩
    exact hfluxL1
  have hregularized : ∀ z, z ∈ Q →
      PParabolic.Analysis.Comparison.lowerRegularization Q g z = (f z : EReal) := by
    have hEnvelope :=
      PParabolic.Analysis.Internal.Comparison.lowerRegularization_is_lsc_envelope Q hQ g
    have hgCont : ContinuousOn g Q :=
      (continuous_coe_real_ereal.comp_continuousOn hf.1).congr
        (fun z hz => hInfPoint z hz)
    have hgLsc : LowerSemicontinuousOn g Q := hgCont.lowerSemicontinuousOn
    intro z hz
    calc
      PParabolic.Analysis.Comparison.lowerRegularization Q g z = g z := by
        apply le_antisymm
        · exact hEnvelope.2.1 z hz
        · exact hEnvelope.2.2 g hgLsc (fun _ _ => le_rfl) z hz
      _ = (f z : EReal) := hInfPoint z hz
  refine ⟨G, f, H, hG, hf, hH, ?_, hflux, ?_⟩
  · intro K hK hKQ
    exact (Antitone.tendstoUniformlyOn_of_forall_tendsto
      (F := v) (f := f) hK (fun i => (hpara i).1.mono hKQ)
      (fun z hz => hanti z (hKQ hz)) (hf.1.mono hKQ)
      (fun z hz => hpoint z (hKQ hz)))
  · intro z hz
    simpa only [g] using hregularized z hz


/-- (manuscript, `def:reduction`; `subsec:capacity-foundations`), (manuscript,
`full:lem:lower-poisson-modification`): one local lower-Poisson operator replaces the same
bounded decreasing full-majorant family on a source-free coordinate box, including its interior
terminal face. -/
theorem exists_homogeneous_replacement_off_support {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p)
    (D : GeneralReference.ReferenceDomain n) (b : ℝ)
    (ψ : GeneralReference.ObstacleDatum D b)
    (A : ℝ) (hA : 0 ≤ A) (v : ℕ → Space n × ℝ → EReal)
    (hv : ∀ i, IsSuperparabolic p (GeneralReference.continuation D b) (v i))
    (hbounds : ∀ i z, z ∈ GeneralReference.continuation D b →
      (0 : EReal) ≤ v i z ∧ v i z ≤ (A : EReal) ∧
        (ψ.function z : EReal) ≤ v i z)
    (hanti : ∀ z, z ∈ GeneralReference.continuation D b →
      Antitone (fun i => v i z)) :
    let U := GeneralReference.continuation D b
    let S := {u : Space n × ℝ → ℝ //
      IsSuperparabolic p U (fun z => (u z : EReal)) ∧
      ∃ M : ℝ, ∀ z ∈ U, |u z| ≤ M}
    ∃ w : ℕ → S,
      (∀ i z, z ∈ U → ((w i).val z : EReal) = v i z) ∧
      (∀ i z, z ∈ U → 0 ≤ (w i).val z ∧ (w i).val z ≤ A) ∧
      (∀ z, z ∈ U → Antitone (fun i => (w i).val z)) ∧
      ∀ z, z ∈ U → z ∉ tsupport ψ.function →
        ∃ a d : Space n, ∃ s t : ℝ,
          (∀ i, a i < d i) ∧ s < t ∧
          z ∈ Analysis.Comparison.comparisonBox a d s t ∧
          closure (Analysis.Comparison.comparisonBox a d s t) ⊆
            (U \ tsupport ψ.function) ∧
          IsCompact (closure (Analysis.Comparison.comparisonBox a d s t)) ∧
          ∃ P : S → Space n × ℝ → ℝ,
            (∀ i,
              IsSuperparabolic p U (fun y => (P (w i) y : EReal)) ∧
              IsPParabolic p (Analysis.Comparison.comparisonBox a d s t) (P (w i)) ∧
              (∀ y, y ∈ U →
                0 ≤ P (w i) y ∧ P (w i) y ≤ A ∧
                (ψ.function y : EReal) ≤ (P (w i) y : EReal) ∧
                P (w i) y ≤ (w i).val y ∧
                (y ∉ Analysis.Comparison.spatialBox a d ×ˢ Ioc s t →
                  P (w i) y = (w i).val y)) ∧
              ∀ x, x ∈ Analysis.Comparison.spatialBox a d →
                Tendsto (fun r : ℝ => P (w i) (x, r)) (𝓝[Iio t] t)
                  (𝓝 (P (w i) (x, t)))) ∧
            ∀ y, y ∈ U → Antitone (fun i => P (w i) y) := by
  classical
  dsimp only
  let U : Set (Space n × ℝ) := GeneralReference.continuation D b
  let vR : ℕ → Space n × ℝ → ℝ := fun i z => if hz : z ∈ U then (v i z).toReal else 0
  have hUopen : IsOpen U := by
    change IsOpen (D.carrier ×ˢ Ioi b)
    exact D.geometry.1.prod isOpen_Ioi
  have hcoe (i : ℕ) (z : Space n × ℝ) (hz : z ∈ U) :
      (vR i z : EReal) = v i z := by
    simpa only [vR, dif_pos hz] using EReal.coe_toReal
      (ne_top_of_le_ne_top (EReal.coe_ne_top A) (hbounds i z hz).2.1)
      (ne_of_gt ((EReal.bot_lt_coe 0).trans_le (hbounds i z hz).1))
  have hvRbounds (i : ℕ) (z : Space n × ℝ) (hz : z ∈ U) :
      0 ≤ vR i z ∧ vR i z ≤ A := by
    constructor
    · apply EReal.coe_le_coe_iff.mp
      rw [hcoe i z hz]
      exact (hbounds i z hz).1
    · apply EReal.coe_le_coe_iff.mp
      rw [hcoe i z hz]
      exact (hbounds i z hz).2.1
  have hvRsuper (i : ℕ) : IsSuperparabolic p U (fun z => (vR i z : EReal)) :=
    PParabolic.IsSuperparabolic.congr_on (hv i)
      (fun z hz => (hcoe i z hz).symm)
  have hvRbounded (i : ℕ) : ∀ z ∈ U, |vR i z| ≤ A := by
    intro z hz
    have hb := hvRbounds i z hz
    rw [abs_le]
    exact ⟨(neg_nonpos.mpr hA).trans hb.1, hb.2⟩
  let S := {u : Space n × ℝ → ℝ //
    IsSuperparabolic p U (fun z => (u z : EReal)) ∧
    ∃ M : ℝ, ∀ z ∈ U, |u z| ≤ M}
  let w : ℕ → S := fun i => ⟨vR i, hvRsuper i, ⟨A, hvRbounded i⟩⟩
  have hwcoe (i : ℕ) (z : Space n × ℝ) (hz : z ∈ U) :
      ((w i).val z : EReal) = v i z := by
    change (vR i z : EReal) = v i z
    exact hcoe i z hz
  have hwbounds (i : ℕ) (z : Space n × ℝ) (hz : z ∈ U) :
      0 ≤ (w i).val z ∧ (w i).val z ≤ A := by
    change 0 ≤ vR i z ∧ vR i z ≤ A
    exact hvRbounds i z hz
  have hweorder (i j : ℕ) (hij : i ≤ j) (z : Space n × ℝ) (hz : z ∈ U) :
      (w j).val z ≤ (w i).val z := by
    apply EReal.coe_le_coe_iff.mp
    rw [hwcoe j z hz, hwcoe i z hz]
    exact hanti z hz hij
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · exact hwcoe
  · exact hwbounds
  · intro z hz i j hij
    exact hweorder i j hij z hz
  · intro z hzU hzSupport
    let W : Set (Space n × ℝ) := U \ tsupport ψ.function
    have hWopen : IsOpen W := hUopen.sdiff (isClosed_tsupport ψ.function)
    obtain ⟨a, d, s, t, had, hst, hzQ, hclosed, hcompact⟩ :=
      PParabolic.Analysis.Internal.Comparison.exists_comparisonBox_cover W hWopen z ⟨hzU, hzSupport⟩
    have hQU : closure (Analysis.Comparison.comparisonBox a d s t) ⊆ U :=
      fun y hy => (hclosed hy).1
    have hn1 : 1 ≤ n := by omega
    have hp' : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val :=
      (isWienerExponent_iff n p).mp hp
    obtain ⟨P, hPall, hPorder, hPtrace⟩ :=
      PParabolic.Perron.Internal.Resolutivity.Perron.lower_poisson_modification
        hn1 p U hUopen a d had s t hst hQU
    obtain ⟨_, hPtrace⟩ := hPtrace
    let active : Set (Space n × ℝ) := Analysis.Comparison.spatialBox a d ×ˢ Ioc s t
    have hactiveClosure : active ⊆ closure (Analysis.Comparison.comparisonBox a d s t) := by
      intro y hy
      rw [Equation.Internal.Comparison.comparisonBox_closure a d hst]
      exact ⟨subset_closure hy.1, ⟨hy.2.1.le, hy.2.2⟩⟩
    have hψzero (y : Space n × ℝ) (hfree : y ∉ tsupport ψ.function) :
        ψ.function y = 0 := by
      by_contra hy
      apply hfree
      change y ∈ closure {q : Space n × ℝ | ψ.function q ≠ 0}
      exact subset_closure hy
    refine ⟨a, d, s, t, had, hst, hzQ, hclosed, hcompact, P, ?_, ?_⟩
    · intro i
      obtain ⟨hPsuper, hPbounded, hPle, hPoutside, hPpara⟩ := hPall (w i)
      have hPtracei (x : Space n) (hx : x ∈ Analysis.Comparison.spatialBox a d) :=
        hPtrace (w i) x hx
      have hPnonneg (y : Space n × ℝ) (hy : y ∈ U) : 0 ≤ P (w i) y := by
        by_cases hya : y ∈ active
        · exact lower_poisson_nonneg_on_active hn p hp' U a d s t hQU hcompact
            (P (w i)) (w i).val hPsuper hPoutside (fun q hq => (hwbounds i q hq).1)
            hPtracei y hy hya
        · rw [hPoutside y hy hya]
          exact (hwbounds i y hy).1
      have hPupper (y : Space n × ℝ) (hy : y ∈ U) : P (w i) y ≤ A := by
        exact hPle y hy |>.trans (hwbounds i y hy).2
      have hPobstacle (y : Space n × ℝ) (hy : y ∈ U) :
          (ψ.function y : EReal) ≤ (P (w i) y : EReal) := by
        by_cases hya : y ∈ active
        · have hyclose : y ∈ closure (Analysis.Comparison.comparisonBox a d s t) :=
            hactiveClosure hya
          have hyfree : y ∉ tsupport ψ.function := (hclosed hyclose).2
          rw [hψzero y hyfree]
          exact EReal.coe_le_coe_iff.mpr (hPnonneg y (hQU hyclose))
        · rw [hPoutside y hy hya, hwcoe i y hy]
          exact (hbounds i y hy).2.2
      refine ⟨hPsuper, hPpara, ?_, hPtracei⟩
      intro y hy
      refine ⟨hPnonneg y hy, hPupper y hy, hPobstacle y hy, ?_, ?_⟩
      · exact hPle y hy
      · intro hnot
        exact hPoutside y hy hnot
    · intro y hy i j hij
      exact hPorder (w j) (w i) (hweorder i j hij) y hy

/-- (manuscript, `subsec:capacity-foundations`) (manuscript, `full:perron-interior`): for the same
bounded decreasing full-majorant family and lower-Poisson replacements, every verified
source-free coordinate box has one locally uniform replacement limit. The limit is homogeneous
and continuous, with the local gradient/flux stability of the same replacement sequence. -/
theorem exists_off_support_homogeneous_limit {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p)
    (D : GeneralReference.ReferenceDomain n) (b : ℝ)
    (ψ : GeneralReference.ObstacleDatum D b)
    (A : ℝ) (hA : 0 ≤ A) (v : ℕ → Space n × ℝ → EReal)
    (hv : ∀ i, IsSuperparabolic p (GeneralReference.continuation D b) (v i))
    (hbounds : ∀ i z, z ∈ GeneralReference.continuation D b →
      (0 : EReal) ≤ v i z ∧ v i z ≤ (A : EReal) ∧
        (ψ.function z : EReal) ≤ v i z)
    (hanti : ∀ z, z ∈ GeneralReference.continuation D b →
      Antitone (fun i => v i z)) :
    let U := GeneralReference.continuation D b
    let S := {u : Space n × ℝ → ℝ //
      IsSuperparabolic p U (fun z => (u z : EReal)) ∧
      ∃ M : ℝ, ∀ z ∈ U, |u z| ≤ M}
    ∃ w : ℕ → S,
      (∀ i z, z ∈ U → ((w i).val z : EReal) = v i z) ∧
      (∀ i z, z ∈ U → 0 ≤ (w i).val z ∧ (w i).val z ≤ A) ∧
      (∀ z, z ∈ U → Antitone (fun i => (w i).val z)) ∧
      ∀ z, z ∈ U → z ∉ tsupport ψ.function →
        ∃ a d : Space n, ∃ s t : ℝ,
          (∀ i, a i < d i) ∧ s < t ∧
          z ∈ Analysis.Comparison.comparisonBox a d s t ∧
          closure (Analysis.Comparison.comparisonBox a d s t) ⊆
            (U \ tsupport ψ.function) ∧
          IsCompact (closure (Analysis.Comparison.comparisonBox a d s t)) ∧
          ∃ P : S → Space n × ℝ → ℝ,
            (∀ i,
              IsSuperparabolic p U (fun y => (P (w i) y : EReal)) ∧
              IsPParabolic p (Analysis.Comparison.comparisonBox a d s t) (P (w i)) ∧
              (∀ y, y ∈ U →
                0 ≤ P (w i) y ∧ P (w i) y ≤ A ∧
                (ψ.function y : EReal) ≤ (P (w i) y : EReal) ∧
                P (w i) y ≤ (w i).val y ∧
                (y ∉ Analysis.Comparison.spatialBox a d ×ˢ Ioc s t →
                  P (w i) y = (w i).val y)) ∧
              ∀ x, x ∈ Analysis.Comparison.spatialBox a d →
                Tendsto (fun r : ℝ => P (w i) (x, r)) (𝓝[Iio t] t)
                  (𝓝 (P (w i) (x, t)))) ∧
            (∀ y, y ∈ U → Antitone (fun i => P (w i) y)) ∧
            ∃ (G : ℕ → Space n × ℝ → HilbertVec n)
              (f : Space n × ℝ → ℝ) (H : Space n × ℝ → HilbertVec n),
              (∀ i, IsWeakSolutionWith p
                (Analysis.Comparison.comparisonBox a d s t) (P (w i)) (G i)) ∧
              IsPParabolic p (Analysis.Comparison.comparisonBox a d s t) f ∧
              Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
                (Analysis.Comparison.comparisonBox a d s t) f H ∧
              (∀ K : Set (Space n × ℝ), IsCompact K →
                K ⊆ Analysis.Comparison.comparisonBox a d s t →
                TendstoUniformlyOn (fun i => P (w i)) f atTop K) ∧
              (∀ K : Set (Space n × ℝ), IsCompact K →
                K ⊆ Analysis.Comparison.comparisonBox a d s t →
                Tendsto (fun i => eLpNorm
                  (fun y => Equation.pFlux p (G i y) - Equation.pFlux p (H y))
                  1 (volume.restrict K)) atTop (𝓝 0)) ∧
              (∀ z, z ∈ Analysis.Comparison.comparisonBox a d s t →
                PParabolic.Analysis.Comparison.lowerRegularization
                  (Analysis.Comparison.comparisonBox a d s t)
                  (fun y => ⨅ i, (P (w i) y : EReal)) z = (f z : EReal)) := by
  classical
  dsimp only
  let U : Set (Space n × ℝ) := GeneralReference.continuation D b
  let S := {u : Space n × ℝ → ℝ //
    IsSuperparabolic p U (fun z => (u z : EReal)) ∧
    ∃ M : ℝ, ∀ z ∈ U, |u z| ≤ M}
  obtain ⟨w, hwcoe, hwbounds, hwanti, hcover⟩ :=
    exists_homogeneous_replacement_off_support hn p hp D b ψ A hA v hv hbounds hanti
  refine ⟨w, hwcoe, hwbounds, hwanti, ?_⟩
  intro z hzU hzfree
  obtain ⟨a, d, s, t, had, hst, hzQ, hclosed, hcompact, P, hPall, hPorder⟩ :=
    hcover z hzU hzfree
  have hQopen : IsOpen (Analysis.Comparison.comparisonBox a d s t) :=
    (Equation.Internal.Comparison.spatialBox_isOpen a d).prod isOpen_Ioo
  have hQU : Analysis.Comparison.comparisonBox a d s t ⊆ U := by
    intro y hy
    exact (hclosed (subset_closure hy)).1
  have hPpara (i : ℕ) :
      IsPParabolic p (Analysis.Comparison.comparisonBox a d s t) (P (w i)) :=
    (hPall i).2.1
  have hPbound (i : ℕ) (y : Space n × ℝ)
      (hy : y ∈ Analysis.Comparison.comparisonBox a d s t) :
      0 ≤ P (w i) y ∧ P (w i) y ≤ A := by
    have hb := (hPall i).2.2.1 y (hQU hy)
    exact ⟨hb.1, hb.2.1⟩
  have hPanti (y : Space n × ℝ)
      (hy : y ∈ Analysis.Comparison.comparisonBox a d s t) :
      Antitone (fun i => P (w i) y) := hPorder y (hQU hy)
  obtain ⟨G, f, H, hG, hf, hH, huniform, hflux, hregularized⟩ :=
    bounded_antitone_homogeneous_limit hn hp
      (Analysis.Comparison.comparisonBox a d s t) hQopen A hA
      (fun i => P (w i)) hPpara hPbound hPanti
  exact ⟨a, d, s, t, had, hst, hzQ, hclosed, hcompact, P, hPall, hPorder,
    G, f, H, hG, hf, hH, huniform, hflux, hregularized⟩

/-- (manuscript, `full:lem:lower-poisson-modification`). For one fixed full-majorant family and its
ordered lower-Poisson replacements, every replacement is again a full majorant, and the local
homogeneous limit is the same canonical balayage representative. The active replacement set
includes the interior terminal face; source-freeness is used on its closure. -/
theorem off_support_envelope_minimal {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p)
    (D : GeneralReference.ReferenceDomain n) (b : ℝ)
    (ψ : GeneralReference.ObstacleDatum D b) :
    let U := GeneralReference.continuation D b
    let S := {u : Space n × ℝ → ℝ //
      IsSuperparabolic p U (fun z => (u z : EReal)) ∧
      ∃ M : ℝ, ∀ z ∈ U, |u z| ≤ M}
    ∃ A : ℝ, 0 ≤ A ∧
    ∃ (v : ℕ → Space n × ℝ → EReal) (g : Space n × ℝ → EReal)
      (uCan : Space n × ℝ → ℝ),
      (∀ i, IsSuperparabolic p U (v i)) ∧
      (∀ i z, z ∈ U →
        (0 : EReal) ≤ v i z ∧ v i z ≤ (A : EReal) ∧
          (ψ.function z : EReal) ≤ v i z) ∧
      (∀ z, z ∈ U → Antitone (fun i => v i z) ∧ g z = ⨅ i, v i z) ∧
      (∀ z : GeneralReference.continuation D b,
        Analysis.Comparison.lowerRegularization U g z.val =
          GeneralReference.balayage p D b ψ z) ∧
      (∀ z : GeneralReference.continuation D b,
        (uCan z.val : EReal) = GeneralReference.balayage p D b ψ z) ∧
      ∃ (w : ℕ → S),
      (∀ i z, z ∈ U → ((w i).val z : EReal) = v i z) ∧
      (∀ i z, z ∈ U → 0 ≤ (w i).val z ∧ (w i).val z ≤ A) ∧
      (∀ z, z ∈ U → Antitone (fun i => (w i).val z)) ∧
      ∀ z, z ∈ U → z ∉ tsupport ψ.function →
        ∃ a d : Space n, ∃ s t : ℝ,
          (∀ i, a i < d i) ∧ s < t ∧
          z ∈ Analysis.Comparison.comparisonBox a d s t ∧
          closure (Analysis.Comparison.comparisonBox a d s t) ⊆
            (U \ tsupport ψ.function) ∧
          IsCompact (closure (Analysis.Comparison.comparisonBox a d s t)) ∧
          ∃ P : S → Space n × ℝ → ℝ,
            (∀ i,
              IsSuperparabolic p U (fun y => (P (w i) y : EReal)) ∧
              IsPParabolic p (Analysis.Comparison.comparisonBox a d s t) (P (w i)) ∧
              (∀ y, y ∈ U →
                0 ≤ P (w i) y ∧ P (w i) y ≤ A ∧
                (ψ.function y : EReal) ≤ (P (w i) y : EReal) ∧
                P (w i) y ≤ (w i).val y ∧
                (y ∉ Analysis.Comparison.spatialBox a d ×ˢ Ioc s t →
                  P (w i) y = (w i).val y)) ∧
              ∀ x, x ∈ Analysis.Comparison.spatialBox a d →
                Tendsto (fun r : ℝ => P (w i) (x, r)) (𝓝[Iio t] t)
                  (𝓝 (P (w i) (x, t)))) ∧
            (∀ y, y ∈ U → Antitone (fun i => P (w i) y)) ∧
            ∃ (G : ℕ → Space n × ℝ → HilbertVec n)
              (f : Space n × ℝ → ℝ) (H : Space n × ℝ → HilbertVec n),
              (∀ i, IsWeakSolutionWith p
                (Analysis.Comparison.comparisonBox a d s t) (P (w i)) (G i)) ∧
              IsPParabolic p (Analysis.Comparison.comparisonBox a d s t) f ∧
              Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
                (Analysis.Comparison.comparisonBox a d s t) f H ∧
              (∀ K : Set (Space n × ℝ), IsCompact K →
                K ⊆ Analysis.Comparison.comparisonBox a d s t →
                TendstoUniformlyOn (fun i => P (w i)) f atTop K) ∧
              (∀ K : Set (Space n × ℝ), IsCompact K →
                K ⊆ Analysis.Comparison.comparisonBox a d s t →
                Tendsto (fun i => eLpNorm
                  (fun y => Equation.pFlux p (G i y) - Equation.pFlux p (H y))
                  1 (volume.restrict K)) atTop (𝓝 0)) ∧
              (∀ y, y ∈ Analysis.Comparison.comparisonBox a d s t →
                Analysis.Comparison.lowerRegularization
                  (Analysis.Comparison.comparisonBox a d s t)
                  (fun q => ⨅ i, (P (w i) q : EReal)) y = (f y : EReal)) ∧
              ∀ y, y ∈ Analysis.Comparison.comparisonBox a d s t →
                f y = uCan y := by
  classical
  dsimp only
  let U : Set (Space n × ℝ) := GeneralReference.continuation D b
  let S := {u : Space n × ℝ → ℝ //
    IsSuperparabolic p U (fun z => (u z : EReal)) ∧
    ∃ M : ℝ, ∀ z ∈ U, |u z| ≤ M}
  have hU0 : IsOpen U := by
    change IsOpen (D.carrier ×ˢ Ioi b)
    exact D.geometry.1.prod isOpen_Ioi
  obtain ⟨A, hA, hψA, _hfinite, _hfiniteAll⟩ :=
    PParabolic.GeneralReference.exists_finite_balayage_bounds hn p hp D b ψ
  have hψU : ∀ z ∈ U, 0 ≤ ψ.function z ∧ ψ.function z ≤ A := fun z _ => ⟨ψ.nonneg z, hψA z⟩
  obtain ⟨_f, v, g, _hf, _hvIndex, hvMajorant, hselection, hsourceEnvelope⟩ :=
    PParabolic.Capacity.Internal.Comparison.bounded_reduction_countable_selection_source
      hn p U hU0 A hA ψ.function hψU
  obtain ⟨uCan, hCan, -, -, -, -⟩ :=
    PParabolic.GeneralReference.exists_bounded_weakSupersolution_eq_balayage hn p hp D b ψ
  have hBoundedFormula :=
    Obstacle.Internal.Comparison.bounded_reduction_source p U hU0 A hA ψ.function hψU
  have hv : ∀ j, IsSuperparabolic p U (v j) := fun j => (hvMajorant j).1.1
  have hbounds : ∀ (j : ℕ) (z : Space n × ℝ), z ∈ U →
      (0 : EReal) ≤ v j z ∧ v j z ≤ (A : EReal) ∧ (ψ.function z : EReal) ≤ v j z :=
    fun j z hz => ⟨((hvMajorant j).1.2 z hz).1, (hvMajorant j).2 z hz, ((hvMajorant j).1.2 z hz).2⟩
  have hfamily : ∀ z ∈ U, Antitone (fun j => v j z) ∧ g z = ⨅ j, v j z :=
    fun z hz => ⟨(hselection z hz).1, (hselection z hz).2.1⟩
  have hregularized : ∀ z : GeneralReference.continuation D b,
      Analysis.Comparison.lowerRegularization U g z.val = GeneralReference.balayage p D b ψ z := by
    intro z
    calc Analysis.Comparison.lowerRegularization U g z.val
        = Obstacle.Internal.Comparison.compactLowerRegularization U g z.val :=
          (hBoundedFormula.2.2.2.1 g z.val z.property).symm
      _ = PParabolic.boundedBalayage p U ψ.function A z.val := hsourceEnvelope z.val z.property
      _ = GeneralReference.balayage p D b ψ z :=
          PParabolic.Capacity.Internal.Evolution.Penalty.bounded_reduction_envelope_regularization_source
            p U hU0 A hA ψ.function hψU z.val z.property
  have hanti (z : Space n × ℝ) (hz : z ∈ U) : Antitone (fun i => v i z) :=
    (hfamily z hz).1
  obtain ⟨w, hwcoe, hwbounds, hwanti, hcover⟩ :=
    exists_off_support_homogeneous_limit hn p hp D b ψ A hA v hv hbounds hanti
  have hUopen : IsOpen U := by
    change IsOpen (D.carrier ×ˢ Ioi b)
    exact D.geometry.1.prod isOpen_Ioi
  refine ⟨A, hA, v, g, uCan, hv, hbounds, hfamily, hregularized, hCan,
    w, hwcoe, hwbounds, hwanti, ?_⟩
  intro z hz hzfree
  obtain ⟨a, d, s, t, had, hst, hzQ, hclosed, hcompact, P, hPall,
      hPorder, G, f, H, hG, hf, hH, huniform, hflux, hlocalreg⟩ :=
    hcover z hz hzfree
  let Q := Analysis.Comparison.comparisonBox a d s t
  have hQopen : IsOpen Q :=
    (Equation.Internal.Comparison.spatialBox_isOpen a d).prod isOpen_Ioo
  have hQU : Q ⊆ U := by
    intro y hy
    exact (hclosed (subset_closure hy)).1
  let raw : Space n × ℝ → EReal :=
    Supersolutions.Comparison.pointwiseReduction p U ψ.function
  let bal : Space n × ℝ → EReal :=
    Analysis.Comparison.lowerRegularization U raw
  let repl : Space n × ℝ → EReal := fun y => ⨅ i, (P (w i) y : EReal)
  have hEnvU := Analysis.Internal.Comparison.lowerRegularization_is_lsc_envelope U hUopen raw
  have hEnvQ := Analysis.Internal.Comparison.lowerRegularization_is_lsc_envelope Q hQopen repl
  have hbalLsc : LowerSemicontinuousOn bal Q := by
    change LowerSemicontinuousOn (Analysis.Comparison.lowerRegularization U raw) Q
    exact hEnvU.1.mono hQU
  have hPmajorant (i : ℕ) :
      (fun y => (P (w i) y : EReal)) ∈
        Supersolutions.Comparison.pointwiseMajorants p U ψ.function := by
    refine ⟨(hPall i).1, ?_⟩
    intro y hy
    have hPy := (hPall i).2.2.1 y hy
    exact ⟨EReal.coe_le_coe_iff.mpr hPy.1, hPy.2.2.1⟩
  have hrawP (i : ℕ) (y : Space n × ℝ) (hy : y ∈ U) : raw y ≤ (P (w i) y : EReal) := by
    change (⨅ v : Supersolutions.Comparison.pointwiseMajorants p U ψ.function, v.val y) ≤ _
    exact iInf_le_of_le ⟨(fun q => (P (w i) q : EReal)), hPmajorant i⟩ le_rfl
  have hbalP (i : ℕ) (y : Space n × ℝ) (hy : y ∈ U) : bal y ≤ (P (w i) y : EReal) := by
    rw [show bal y = Analysis.Comparison.lowerRegularization U raw y from rfl]
    exact (hEnvU.2.1 y hy).trans (hrawP i y hy)
  have hbalLeRepl (y : Space n × ℝ) (hy : y ∈ U) : bal y ≤ repl y := by
    change bal y ≤ ⨅ i, (P (w i) y : EReal)
    exact le_iInf fun i => hbalP i y hy
  have hPbelowV (i : ℕ) (y : Space n × ℝ) (hy : y ∈ U) :
      (P (w i) y : EReal) ≤ v i y := by
    have horder := (hPall i).2.2.1 y hy
    rw [← hwcoe i y hy]
    exact EReal.coe_le_coe_iff.mpr horder.2.2.2.1
  have hReplBelowG (y : Space n × ℝ) (hy : y ∈ U) : repl y ≤ g y := by
    calc
      repl y = ⨅ i, (P (w i) y : EReal) := rfl
      _ ≤ ⨅ i, v i y := by
        apply le_iInf
        intro i
        exact (iInf_le (fun i => (P (w i) y : EReal)) i).trans (hPbelowV i y hy)
      _ = g y := (hfamily y hy).2.symm
  have hfullreg (y : Space n × ℝ) (hy : y ∈ U) :
      Analysis.Comparison.lowerRegularization U g y = bal y := by
    calc
      Analysis.Comparison.lowerRegularization U g y =
          GeneralReference.balayage p D b ψ ⟨y, hy⟩ := hregularized ⟨y, hy⟩
      _ = bal y := rfl
  have hcanBal (y : Space n × ℝ) (hy : y ∈ U) :
      (uCan y : EReal) = bal y := by
    change (uCan y : EReal) =
      Analysis.Comparison.lowerRegularization U raw y
    exact hCan ⟨y, hy⟩
  have hbal_le_f (y : Space n × ℝ) (hy : y ∈ Q) : bal y ≤ (f y : EReal) := by
    rw [← hlocalreg y hy]
    exact hEnvQ.2.2 bal hbalLsc (fun q hq => hbalLeRepl q (hQU hq)) y hy
  have hf_le_bal (y : Space n × ℝ) (hy : y ∈ Q) : (f y : EReal) ≤ bal y := by
    rw [← hlocalreg y hy]
    calc
      Analysis.Comparison.lowerRegularization Q repl y ≤
          Analysis.Comparison.lowerRegularization Q g y :=
        PParabolic.Analysis.Comparison.lowerRegularization_mono_on Q repl g
          (fun q hq => hReplBelowG q (hQU hq)) y
      _ ≤ Analysis.Comparison.lowerRegularization U g y :=
        PParabolic.Analysis.Comparison.lowerRegularization_mono_domain Q U g hQU y
      _ = bal y := hfullreg y (hQU hy)
  have hfBal (y : Space n × ℝ) (hy : y ∈ Q) : (f y : EReal) = bal y :=
    le_antisymm (hf_le_bal y hy) (hbal_le_f y hy)
  have hfCanonical (y : Space n × ℝ) (hy : y ∈ Q) : f y = uCan y := by
    apply EReal.coe_injective
    rw [hfBal y hy, ← hcanBal y (hQU hy)]
  refine ⟨a, d, s, t, had, hst, hzQ, hclosed, hcompact, P, hPall, hPorder,
    G, f, H, hG, hf, hH, huniform, hflux, hlocalreg, hfCanonical⟩

/-- (manuscript, `def:reduction`; `subsec:capacity-foundations`): the literal canonical continuation
balayage is continuous and solves the homogeneous equation on the full open complement of the
obstacle support, for all future times. -/
theorem isPParabolic_balayage_off_support {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p)
    (D : GeneralReference.ReferenceDomain n) (b : ℝ)
    (ψ : GeneralReference.ObstacleDatum D b) :
    let U := GeneralReference.continuation D b
    IsPParabolic p (U \ tsupport ψ.function)
      (fun z => @dite ℝ (z ∈ U) (Classical.propDecidable (z ∈ U))
        (fun hz => (GeneralReference.balayage p D b ψ ⟨z, hz⟩).toReal)
        (fun _ => 0)) := by
  classical
  dsimp only
  let U : Set (Space n × ℝ) := GeneralReference.continuation D b
  let V : Set (Space n × ℝ) := U \ tsupport ψ.function
  let u : Space n × ℝ → ℝ := fun z =>
    if hz : z ∈ U then (GeneralReference.balayage p D b ψ ⟨z, hz⟩).toReal else 0
  have hU : IsOpen U := by
    change IsOpen (D.carrier ×ˢ Ioi b)
    exact D.geometry.1.prod isOpen_Ioi
  have hV : IsOpen V := hU.sdiff (isClosed_tsupport ψ.function)
  obtain ⟨u₀, hu₀, _huSuper, hweak₀, _huNonneg, _huBound⟩ :=
    PParabolic.GeneralReference.exists_bounded_weakSupersolution_eq_balayage hn p hp D b ψ
  have huPoint (z : U) : u₀ z.val = u z.val := by
    have h := congrArg EReal.toReal (hu₀ z)
    dsimp [u]
    rw [dif_pos z.property]
    simpa only [EReal.toReal_coe] using h
  have huAE : u₀ =ᵐ[volume.restrict U] u := by
    filter_upwards [ae_restrict_mem hU.measurableSet] with z hz
    exact huPoint ⟨z, hz⟩
  have hweakU : IsWeakSupersolution p U u :=
    IsWeakSupersolution.congr_ae_open p U hU u₀ u hweak₀ huAE
  have hweakV : IsWeakSupersolution p V u :=
    IsWeakSupersolution.restrict_open p U V hU hV sdiff_subset u hweakU
  have hEnvelope := off_support_envelope_minimal hn p hp D b ψ
  dsimp only at hEnvelope
  obtain ⟨_A, _hA, _v, _g, uCan, _hv, _hbounds, _hfamily, _hregularized,
      hCan, _w, _hwcoe, _hwbounds, _hwanti, hcover⟩ := hEnvelope
  have hLocalData (z : V) :
      ∃ Q : Set (Space n × ℝ), IsOpen Q ∧ z.val ∈ Q ∧ Q ⊆ V ∧
        ∃ f : Space n × ℝ → ℝ,
          IsPParabolic p Q f ∧ ∀ y ∈ Q, f y = u y := by
    obtain ⟨a, d, s, t, _had, _hst, hzQ, hclosed, _hcompact, _P, _hPall,
        _hPorder, _G, f, _H, _hG, hf, _hH, _huniform, _hflux,
        _hlocalreg, hflocalCan⟩ :=
      hcover z.val z.property.1 z.property.2
    let Q := Analysis.Comparison.comparisonBox a d s t
    have hQopen : IsOpen Q :=
      (Equation.Internal.Comparison.spatialBox_isOpen a d).prod isOpen_Ioo
    have hQU : Q ⊆ U := by
      intro y hy
      exact (hclosed (subset_closure hy)).1
    have hQV : Q ⊆ V := by
      intro y hy
      exact hclosed (subset_closure hy)
    have hfU (y : Space n × ℝ) (hy : y ∈ Q) : f y = u y := by
      calc
        f y = uCan y := hflocalCan y hy
        _ = (GeneralReference.balayage p D b ψ ⟨y, hQU hy⟩).toReal := by
          have h := congrArg EReal.toReal (hCan ⟨y, hQU hy⟩)
          simpa only [EReal.toReal_coe] using h
        _ = u y := by
          dsimp [u]
          rw [dif_pos (hQU hy)]
    exact ⟨Q, hQopen, hzQ, hQV, f, hf, hfU⟩
  choose Q hQopen hzQ hQV f hf hfu using hLocalData
  have hcoverV : V ⊆ ⋃ z : V, Q z := by
    intro y hy
    exact mem_iUnion.mpr ⟨⟨y, hy⟩, hzQ ⟨y, hy⟩⟩
  have hLocalWeak (z : V) : IsWeakSolution p (Q z) u :=
    PParabolic.IsWeakSolution.congr_on (hQopen z) (f z) u
      (hf z).2 (hfu z)
  have hLocalData' (z : V) :
      ∃ G : Space n × ℝ → HilbertVec n,
        Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (Q z) u G ∧
        ∀ φ : Analysis.smoothTestSubmodule (Q z),
          (∫ y in Q z, Equation.LocalEnergy.Weak.weakIntegrand p u G φ y) = 0 := by
    rcases hLocalWeak z with ⟨hSob, G, hG, heq⟩
    refine ⟨G, ⟨hSob.1, hG.1, ?_⟩, heq⟩
    intro D hD hc a b hab hs
    have hclosure : closure (spaceTimeCylinder D a b) = closure D ×ˢ Icc a b := by
      rw [spaceTimeCylinder, closure_prod_eq, closure_Ioo hab.ne]
    have hcyl : IsCompact (closure (spaceTimeCylinder D a b)) := by
      rw [hclosure]
      exact hc.prod isCompact_Icc
    have hs' : closure (spaceTimeCylinder D a b) ⊆ Q z := by
      rw [hclosure]
      exact hs
    exact hG.2 D hD a b hab hcyl hs'
  choose G hLocalRaw hLocalEq using hLocalData'
  have hweakSolution : IsWeakSolution p V u :=
    PParabolic.IsWeakSolution.of_open_cover p hV u hweakV.1
      Q hQopen hQV hcoverV G (fun z => ⟨hLocalRaw z, hLocalEq z⟩)
  have hcontinuous : ContinuousOn u V := by
    intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcoverV hz)
    have hcontAt : ContinuousAt (f i) z :=
      (hf i).1.continuousAt ((hQopen i).mem_nhds hi)
    have hevent : f i =ᶠ[𝓝 z] u := by
      filter_upwards [(hQopen i).mem_nhds hi] with y hy
      exact hfu i y hy
    exact (hcontAt.congr hevent).continuousWithinAt
  exact ⟨hcontinuous, hweakSolution⟩

end PParabolic.GeneralReference

end
