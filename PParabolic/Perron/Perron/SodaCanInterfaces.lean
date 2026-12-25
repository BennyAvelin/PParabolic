module

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

public import PParabolic.Perron.Perron
public import PParabolic.Perron.Perron.DualityAdapter
public import PParabolic.Perron.API.IsRegularBoundaryPoint
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace PParabolic.Perron.SodaCan

/-- The critical exponent appearing in the soda-can classification. -/
def criticalExponent (n : ℕ) : ℝ :=
  2 * (n : ℝ) / ((n : ℝ) + 1)

theorem criticalExponent_bounds {n : ℕ} (hn : 2 ≤ n) :
    1 < criticalExponent n ∧ criticalExponent n < 2 := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hden : 0 < (n : ℝ) + 1 := by positivity
  constructor
  · rw [criticalExponent, lt_div_iff₀ hden]
    nlinarith
  · rw [criticalExponent, div_lt_iff₀ hden]
    nlinarith

/-- The source upper class, with its one-sided lower bound and traces at every
frontier point. -/
def sourceUpperClass {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (f : C(frontier U, ℝ)) :=
  PParabolic.Perron.Internal.PotentialTheory.upperPerronClass hn p U f

/-- The source lower class, with its one-sided upper bound and traces at every
frontier point. -/
def sourceLowerClass {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (f : C(frontier U, ℝ)) :=
  PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p U f

/-- The source upper envelope is the pointwise infimum of its upper class. -/
noncomputable def sourceUpperEnvelope {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (U : Set (PParabolic.Space n × ℝ))
    (f : C(frontier U, ℝ)) (z : PParabolic.Space n × ℝ) : EReal :=
  PParabolic.Perron.Internal.PotentialTheory.upperPerronEnvelope hn p U f z

/-- The source lower envelope is the pointwise supremum of its lower class. -/
noncomputable def sourceLowerEnvelope {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (U : Set (PParabolic.Space n × ℝ))
    (f : C(frontier U, ℝ)) (z : PParabolic.Space n × ℝ) : EReal :=
  PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p U f z

/-! The source Perron classes are defined for bounded data on the full
frontier, without a continuity assumption.  Keep these literal interfaces
alongside the continuous-data interfaces used by later applications. -/

/-- The source upper class for a bounded, possibly discontinuous frontier
datum. -/
def sourceUpperClassBounded {n : ℕ} (_hn : 2 ≤ n) (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (f : frontier U → ℝ)
    (_hfbdd : ∃ M : ℝ, ∀ ξ, |f ξ| ≤ M) :=
  {v : PParabolic.Space n × ℝ → EReal |
    PParabolic.IsSuperparabolic p U v ∧
    (∃ c : ℝ, ∀ z ∈ U, (c : EReal) ≤ v z) ∧
    ∀ ξ : frontier U,
      (f ξ : EReal) ≤ Filter.liminf v (𝓝[U] (ξ : PParabolic.Space n × ℝ))}

/-- The source lower class for a bounded, possibly discontinuous frontier
datum. -/
def sourceLowerClassBounded {n : ℕ} (_hn : 2 ≤ n) (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (f : frontier U → ℝ)
    (_hfbdd : ∃ M : ℝ, ∀ ξ, |f ξ| ≤ M) :=
  {v : PParabolic.Space n × ℝ → EReal |
    PParabolic.IsSubparabolic p U v ∧
    (∃ c : ℝ, ∀ z ∈ U, v z ≤ (c : EReal)) ∧
    ∀ ξ : frontier U,
      Filter.limsup v (𝓝[U] (ξ : PParabolic.Space n × ℝ)) ≤ (f ξ : EReal)}

/-- The source upper envelope for bounded frontier data, as the pointwise
infimum of the literal upper class. -/
noncomputable def sourceUpperEnvelopeBounded {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (U : Set (PParabolic.Space n × ℝ))
    (f : frontier U → ℝ) (hfbdd : ∃ M : ℝ, ∀ ξ, |f ξ| ≤ M)
    (z : PParabolic.Space n × ℝ) : EReal :=
  ⨅ v : sourceUpperClassBounded hn p U f hfbdd, v.1 z

/-- The source lower envelope for bounded frontier data, as the pointwise
supremum of the literal lower class. -/
noncomputable def sourceLowerEnvelopeBounded {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (U : Set (PParabolic.Space n × ℝ))
    (f : frontier U → ℝ) (hfbdd : ∃ M : ℝ, ∀ ξ, |f ξ| ≤ M)
    (z : PParabolic.Space n × ℝ) : EReal :=
  ⨆ v : sourceLowerClassBounded hn p U f hfbdd, v.1 z

/-- On continuous data with a bound, the bounded-data upper class is exactly
the existing continuous-data interface. -/
theorem sourceUpperClassBounded_eq_continuous {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (U : Set (PParabolic.Space n × ℝ))
    (f : C(frontier U, ℝ)) (hfbdd : ∃ M : ℝ, ∀ ξ, |f ξ| ≤ M) :
    sourceUpperClassBounded hn p U (fun ξ => f ξ) hfbdd =
      sourceUpperClass hn p U f := rfl

/-- On continuous data with a bound, the bounded-data lower class is exactly
the existing continuous-data interface. -/
theorem sourceLowerClassBounded_eq_continuous {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (U : Set (PParabolic.Space n × ℝ))
    (f : C(frontier U, ℝ)) (hfbdd : ∃ M : ℝ, ∀ ξ, |f ξ| ≤ M) :
    sourceLowerClassBounded hn p U (fun ξ => f ξ) hfbdd =
      sourceLowerClass hn p U f := rfl

/-- On continuous data with a bound, the bounded-data upper envelope is
exactly the existing continuous-data interface. -/
theorem sourceUpperEnvelopeBounded_eq_continuous {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (U : Set (PParabolic.Space n × ℝ))
    (f : C(frontier U, ℝ)) (hfbdd : ∃ M : ℝ, ∀ ξ, |f ξ| ≤ M)
    (z : PParabolic.Space n × ℝ) :
    sourceUpperEnvelopeBounded hn p U (fun ξ => f ξ) hfbdd z =
      sourceUpperEnvelope hn p U f z := rfl

/-- On continuous data with a bound, the bounded-data lower envelope is
exactly the existing continuous-data interface. -/
theorem sourceLowerEnvelopeBounded_eq_continuous {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (U : Set (PParabolic.Space n × ℝ))
    (f : C(frontier U, ℝ)) (hfbdd : ∃ M : ℝ, ∀ ξ, |f ξ| ≤ M)
    (z : PParabolic.Space n × ℝ) :
    sourceLowerEnvelopeBounded hn p U (fun ξ => f ξ) hfbdd z =
      sourceLowerEnvelope hn p U f z := rfl

/-- Negation exchanges the bounded-data lower and upper source classes. -/
theorem sourceLowerClassBounded_neg_iff {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (U : Set (PParabolic.Space n × ℝ))
    (f : frontier U → ℝ) (hfbdd : ∃ M : ℝ, ∀ ξ, |f ξ| ≤ M)
    (v : PParabolic.Space n × ℝ → EReal) :
    v ∈ sourceLowerClassBounded hn p U f hfbdd ↔
      (fun z => -v z) ∈ sourceUpperClassBounded hn p U (fun ξ => -f ξ) (by
        rcases hfbdd with ⟨M, hM⟩
        refine ⟨M, ?_⟩
        intro ξ
        simpa using hM ξ) := by
  constructor
  · intro hv
    rcases hv with ⟨hv, ⟨c, hc⟩, hb⟩
    refine ⟨hv, ⟨-c, ?_⟩, ?_⟩
    · intro z hz
      simpa only [EReal.coe_neg] using EReal.neg_le_neg_iff.mpr (hc z hz)
    · intro ξ
      change (-(f ξ) : ℝ) ≤
        Filter.liminf (fun z => -v z) (𝓝[U] (ξ : PParabolic.Space n × ℝ))
      rw [show (fun z => -v z) = -v from rfl, EReal.liminf_neg, EReal.coe_neg]
      exact EReal.neg_le_neg_iff.mpr (hb ξ)
  · intro hv
    rcases hv with ⟨hv, ⟨c, hc⟩, hb⟩
    refine ⟨?_, ⟨-c, ?_⟩, ?_⟩
    · exact hv
    · intro z hz
      simpa only [EReal.coe_neg, neg_neg] using EReal.neg_le_neg_iff.mpr (hc z hz)
    · intro ξ
      have hlim : Filter.limsup v (𝓝[U] (ξ : PParabolic.Space n × ℝ)) =
          Filter.limsup (fun z => - -v z) (𝓝[U] (ξ : PParabolic.Space n × ℝ)) := by
        apply Filter.limsup_congr
        filter_upwards with z
        exact (neg_neg (v z)).symm
      rw [hlim, show (fun z => - -v z) = -(fun z => -v z) by
        funext z
        rfl, EReal.limsup_neg]
      have hh := EReal.neg_le_neg_iff.mpr (hb ξ)
      simpa only [EReal.coe_neg, neg_neg] using hh

/-- The bounded-data source envelopes satisfy the source sign identity on the
full frontier. -/
theorem sourceLowerEnvelopeBounded_eq_neg_upper {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (U : Set (PParabolic.Space n × ℝ))
    (f : frontier U → ℝ) (hfbdd : ∃ M : ℝ, ∀ ξ, |f ξ| ≤ M)
    (z : PParabolic.Space n × ℝ) :
    sourceLowerEnvelopeBounded hn p U f hfbdd z =
      -sourceUpperEnvelopeBounded hn p U (fun ξ => -f ξ) (by
        rcases hfbdd with ⟨M, hM⟩
        refine ⟨M, ?_⟩
        intro ξ
        simpa using hM ξ) z := by
  have hfbddNeg : ∃ M : ℝ, ∀ ξ, |(fun η => -f η) ξ| ≤ M := by
    rcases hfbdd with ⟨M, hM⟩
    refine ⟨M, ?_⟩
    intro ξ
    simpa using hM ξ
  change (⨆ v : sourceLowerClassBounded hn p U f hfbdd, v.1 z) =
    -(⨅ v : sourceUpperClassBounded hn p U (fun ξ => -f ξ) hfbddNeg, v.1 z)
  apply le_antisymm
  · apply iSup_le
    intro v
    have hnegv : (fun y => -v.1 y) ∈
        sourceUpperClassBounded hn p U (fun ξ => -f ξ) hfbddNeg :=
      (sourceLowerClassBounded_neg_iff hn p U f hfbdd v.1).mp v.2
    have hv :
        (⨅ w : sourceUpperClassBounded hn p U (fun ξ => -f ξ) hfbddNeg, w.1 z) ≤ -v.1 z :=
      iInf_le (fun w : sourceUpperClassBounded hn p U (fun ξ => -f ξ) hfbddNeg => w.1 z)
        ⟨fun y => -v.1 y, hnegv⟩
    have hh := EReal.neg_le_neg_iff.mpr hv
    simpa only [neg_neg] using hh
  · have hh : -(⨆ v : sourceLowerClassBounded hn p U f hfbdd, v.1 z) ≤
        (⨅ w : sourceUpperClassBounded hn p U (fun ξ => -f ξ) (by
          rcases hfbdd with ⟨M, hM⟩
          refine ⟨M, ?_⟩
          intro ξ
          simpa using hM ξ), w.1 z) := by
      apply le_iInf
      intro w
      have hnegw : (fun y => -w.1 y) ∈ sourceLowerClassBounded hn p U f hfbdd := by
        apply (sourceLowerClassBounded_neg_iff hn p U f hfbdd (fun y => -w.1 y)).mpr
        simpa only [neg_neg] using w.2
      have hw : -w.1 z ≤ (⨆ v : sourceLowerClassBounded hn p U f hfbdd, v.1 z) :=
        le_iSup (fun v : sourceLowerClassBounded hn p U f hfbdd => v.1 z)
          ⟨fun y => -w.1 y, hnegw⟩
      have ht := EReal.neg_le_neg_iff.mpr hw
      simpa only [neg_neg] using ht
    have ht := EReal.neg_le_neg_iff.mpr hh
    simpa only [neg_neg] using ht

theorem sourceUpperClass_eq_native {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (U : Set (PParabolic.Space n × ℝ))
    (f : C(frontier U, ℝ)) :
    sourceUpperClass hn p U f = PParabolic.upperPerronClass p U f := rfl

theorem sourceLowerClass_eq_native {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (U : Set (PParabolic.Space n × ℝ))
    (f : C(frontier U, ℝ)) :
    sourceLowerClass hn p U f = PParabolic.lowerPerronClass p U f := rfl

theorem sourceUpperEnvelope_eq_native {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (U : Set (PParabolic.Space n × ℝ))
    (f : C(frontier U, ℝ)) (z : PParabolic.Space n × ℝ) :
    sourceUpperEnvelope hn p U f z = PParabolic.upperPerronEnvelope p U f z := rfl

theorem sourceLowerEnvelope_eq_native {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (U : Set (PParabolic.Space n × ℝ))
    (f : C(frontier U, ℝ)) (z : PParabolic.Space n × ℝ) :
    sourceLowerEnvelope hn p U f z = PParabolic.lowerPerronEnvelope p U f z := rfl

/-- Sign reversal exchanges the source lower and upper Perron envelopes. -/
theorem lower_eq_neg_upper {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (f : C(frontier U, ℝ)) (z : PParabolic.Space n × ℝ) :
    PParabolic.lowerPerronEnvelope p U f z =
      -PParabolic.upperPerronEnvelope p U (-f) z := by
  exact (PParabolic.Perron.Internal.PotentialTheory.perron_duality_and_weak_negation
    p U f).2.1 z

/-- The source upper-envelope definition is the public regularity interface. -/
theorem sourceRegularity_iff_public {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (U : Set (PParabolic.Space n × ℝ))
    (ξ : frontier U) :
    PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p U ξ ↔
      PParabolic.IsRegularBoundaryPoint p U ξ := Iff.rfl

/-- The logarithmic radial coordinate in the singular-range calculations. -/
def logarithmicRadius (r : ℝ) : ℝ := Real.log (1 / r)

/-- The normalized time coordinate in the singular-range calculations. -/
def spaceTimeRatio (p r t : ℝ) : ℝ := (-t) / r ^ p

theorem spaceTimeRatio_bounds {p r t : ℝ} (_hp : 0 < p) (hr : 0 < r)
    (ht : 0 < -t) (htr : -t < r ^ p) :
    0 < spaceTimeRatio p r t ∧ spaceTimeRatio p r t < 1 := by
  have hrp : 0 < r ^ p := Real.rpow_pos_of_pos hr p
  rw [spaceTimeRatio]
  constructor
  · exact div_pos ht hrp
  · rw [div_lt_one hrp]
    exact htr

theorem logarithmicRadius_hasDerivAt {r : ℝ} (hr : 0 < r) :
    HasDerivAt logarithmicRadius (-1 / r) r := by
  change HasDerivAt (fun s : ℝ => Real.log (1 / s)) (-1 / r) r
  have hInv : HasDerivAt (fun s : ℝ => s⁻¹) (-(r ^ 2)⁻¹) r :=
    hasDerivAt_inv (ne_of_gt hr)
  have hLog : HasDerivAt Real.log ((r⁻¹)⁻¹) (r⁻¹) :=
    Real.hasDerivAt_log (ne_of_gt (inv_pos.mpr hr))
  have h := hLog.comp r hInv
  have hfun : (fun s : ℝ => Real.log (1 / s)) = Real.log ∘ (fun s : ℝ => s⁻¹) := by
    funext s
    simp [one_div]
  have hderiv : (r⁻¹)⁻¹ * (-(r ^ 2)⁻¹) = -1 / r := by
    field_simp [ne_of_gt hr]
    <;> ring
  rw [hfun]
  exact h.congr_deriv hderiv

theorem spaceTimeRatio_hasDerivAt_r {p r t : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s : ℝ => spaceTimeRatio p s t)
      (-p * spaceTimeRatio p r t / r) r := by
  have hpow : HasDerivAt (fun s : ℝ => s ^ (-p)) ((-p) * r ^ (-p - 1)) r :=
    Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hr))
  have hmul := hpow.const_mul (-t)
  have hrepr : spaceTimeRatio p r t = (-t) * r ^ (-p) := by
    rw [spaceTimeRatio, div_eq_mul_inv, ← Real.rpow_neg hr.le]
  have hderiv : (-t) * ((-p) * r ^ (-p - 1)) =
      -p * spaceTimeRatio p r t / r := by
    rw [hrepr, Real.rpow_sub hr, Real.rpow_one]
    field_simp [ne_of_gt hr] <;> ring
  have heq : (fun s : ℝ => spaceTimeRatio p s t) =ᶠ[𝓝 r]
      (fun s => (-t) * s ^ (-p)) := by
    filter_upwards [eventually_gt_nhds hr] with s hs
    dsimp [spaceTimeRatio]
    rw [div_eq_mul_inv, ← Real.rpow_neg hs.le]
  have hraw := hmul.congr_of_eventuallyEq heq
  exact hraw.congr_deriv hderiv

theorem spaceTimeRatio_hasDerivAt_t {p r t : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s : ℝ => spaceTimeRatio p r s) (-r ^ (-p)) t := by
  have h := ((hasDerivAt_id t).neg).const_mul (r ^ (-p))
  have heq : (fun s : ℝ => spaceTimeRatio p r s) =ᶠ[𝓝 t]
      (fun s => (r ^ (-p)) * (-s)) := by
    filter_upwards [Filter.Eventually.of_forall fun _ => hr] with s _
    dsimp [spaceTimeRatio]
    rw [div_eq_mul_inv, ← Real.rpow_neg hr.le]
    ring
  have hraw := h.congr_of_eventuallyEq heq
  have hderiv : r ^ (-p) * (-1) = -r ^ (-p) := by ring
  exact hraw.congr_deriv hderiv

end PParabolic.Perron.SodaCan

end
