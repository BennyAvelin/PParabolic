/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
public import PParabolic.Supersolutions.Classes
public import PParabolic.Analysis.API.ExponentGuards
import PParabolic.Equation.Weak.OpenDomain.Locality
import PParabolic.Supersolutions.ConstantFutureExtension
import PParabolic.Analysis.EssentialLowerLimit
import PParabolic.Supersolutions.API.EssentialLowerLimitIdentification
import PParabolic.Regularity.Singular.Lower.CanonicalBounds

/-! Locality and order properties of superparabolic and p-parabolic functions.-/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace PParabolic

/-- Pointwise equality on an open set preserves the p-parabolic class. -/
theorem IsPParabolic.congr_on {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    (f g : PParabolic.Space n × ℝ → ℝ) (hf : PParabolic.IsPParabolic p U f)
    (hfg : ∀ z ∈ U, f z = g z) : PParabolic.IsPParabolic p U g := by
  refine ⟨hf.1.congr (fun z hz => (hfg z hz).symm),
    PParabolic.IsWeakSolution.congr_on hU f g hf.2 hfg⟩


/-- Pointwise equality on a set preserves superparabolicity. -/
theorem IsSuperparabolic.of_eq_on {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)}
    {f g : PParabolic.Space n × ℝ → EReal}
    (hf : PParabolic.IsSuperparabolic p U f) (hfg : ∀ z ∈ U, f z = g z) :
    PParabolic.IsSuperparabolic p U g := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    apply LowerSemicontinuousWithinAt.congr_of_eventuallyEq (hf.1 z hz) hz
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact hfg y hy
  · intro z hz
    rw [← hfg z hz]
    exact hf.2.1 z hz
  · apply hf.2.2.1.trans
    apply closure_mono
    rintro z ⟨hz, hfinite⟩
    exact ⟨hz, hfg z hz ▸ hfinite⟩
  · intro a b s t hab hst hbox h hcont hpara hbd z hz
    rw [← hfg z (hbox (subset_closure hz))]
    apply hf.2.2.2 a b s t hab hst hbox h hcont hpara ?_ z hz
    intro y hy
    rw [hfg y (hbox
      (PParabolic.Supersolutions.Internal.Comparison.comparisonBoundary_subset_closure_box
        a b s t hst hy))]
    exact hbd y hy

/-- (arXiv:2610.26466v1, `lem:capacity-time-slice`): For bounded superparabolic functions,
almost everywhere order lifts to pointwise order through their literal canonical
essential lower limits.
-/
theorem IsSuperparabolic.le_of_ae_le_of_bounded {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : PParabolic.IsWienerExponent n p)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (f g : PParabolic.Space n × ℝ → ℝ)
    (hf : PParabolic.IsSuperparabolic p U (fun z => (f z : EReal)))
    (hg : PParabolic.IsSuperparabolic p U (fun z => (g z : EReal)))
    (hfbound : ∃ M : ℝ, ∀ z ∈ U, |f z| ≤ M)
    (hgbound : ∃ M : ℝ, ∀ z ∈ U, |g z| ≤ M)
    (hfg : f ≤ᵐ[volume.restrict U] g) :
    ∀ z ∈ U, (f z : EReal) ≤ (g z : EReal) := by
  obtain ⟨Mf, hMf⟩ := hfbound
  obtain ⟨Mg, hMg⟩ := hgbound
  have hlocal (u : PParabolic.Space n × ℝ → ℝ) (M : ℝ)
      (hM : ∀ z ∈ U, |u z| ≤ M) :
      ∀ z ∈ U, ∃ S : Set (PParabolic.Space n × ℝ), S ∈ 𝓝 z ∧
        ∃ C : ℝ, ∀ y ∈ S ∩ U, |u y| ≤ C := by
    intro z hz
    exact ⟨U, hU.mem_nhds hz, M, fun y hy => hM y hy.2⟩
  have hcanonicalF := PParabolic.IsSuperparabolic.eq_essLiminf hn p hp U hU f hf
    (hlocal f Mf hMf)
  have hcanonicalG := PParabolic.IsSuperparabolic.eq_essLiminf hn p hp U hU g hg
    (hlocal g Mg hMg)
  intro z hz
  rw [(hcanonicalF z hz).2, (hcanonicalG z hz).2]
  exact PParabolic.Analysis.LocalEnergy.Singular.Lower.essLiminf_mono_ae U hfg
    ⟨z, hz⟩

/-- Restrict a p-parabolic function to an open subdomain. -/
theorem IsPParabolic.restrict_open {n : ℕ} {p : Exponent}
    (V W : Set (Space n × ℝ)) (_hV : IsOpen V) (_hW : IsOpen W)
    (hWV : W ⊆ V) (u : Space n × ℝ → ℝ)
    (hu : IsPParabolic p V u) : IsPParabolic p W u := by
  exact ⟨hu.1.mono hWV,
    PParabolic.IsWeakSolution.restrict_open hWV u hu.2⟩

end PParabolic
