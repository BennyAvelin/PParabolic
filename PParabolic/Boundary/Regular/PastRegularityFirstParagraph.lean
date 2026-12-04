/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Regular.BarrierCharacterization
public import PParabolic.Perron.LowerPerronPast
public import PParabolic.Capacity.CompactReduction
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

public section
noncomputable section
namespace Wiener.Comparison
open Set Filter MeasureTheory Wiener Wiener.PotentialTheory
open scoped Topology ENNReal

/-- The source's quadratic Perron datum and its negative-time boundary limit. -/
private theorem past_regularity_literal_datum_past_limit {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (U : Set (PParabolic.Space n × ℝ)) (hne : U.Nonempty) (hopen : IsOpen U)
    (hbdd : Bornology.IsBounded U) (hξ : ((0 : PParabolic.Space n),0) ∈ frontier U)
    (hξpast : ((0 : PParabolic.Space n),0) ∈ frontier (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart U))
    (hreg : PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart U) ⟨((0 : PParabolic.Space n),0),hξpast⟩) :
    let distE : (PParabolic.Space n × ℝ) × (PParabolic.Space n × ℝ) → ℝ := fun a =>
      Real.sqrt (PParabolic.spatialLength (a.1.1-a.2.1)^2+(a.1.2-a.2.2)^2)
    let D := sSup (distE '' (U ×ˢ U))
    let ψ : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z =>
      (j : ℝ)*((p.val-1)/p.val)*PParabolic.spatialLength z.1^(p.val/(p.val-1)) +
        (j : ℝ)^(p.val-1)*((n : ℝ)/(2*D))*z.2^2
    0 < D ∧ (∀ z ∈ closure U, |z.2| ≤ D) ∧
    ∀ j : ℕ, ∃ g : ContinuousMap (frontier U) ℝ,
      (∀ ζ, g ζ = ψ j ζ.val) ∧
      ContDiff ℝ 1 (ψ j) ∧ PParabolic.IsSubparabolic p U (fun z => (ψ j z : EReal)) ∧
      (∀ z, 0 ≤ ψ j z) ∧
      (fun z => (ψ j z : EReal)) ∈ PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p U g ∧
      (∀ z, (ψ j z : EReal) ≤ PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p U g z) ∧
      (∃ H : PParabolic.Space n × ℝ → ℝ, PParabolic.IsPParabolic p U H ∧
        ∀ z ∈ U, (H z : EReal) = PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p U g z) ∧
      Tendsto (PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p U g) (𝓝[PParabolic.Supersolutions.Internal.Comparison.negativeTimePart U] ((0 : PParabolic.Space n),0)) (𝓝 0) := by
  let distE : (PParabolic.Space n × ℝ) × (PParabolic.Space n × ℝ) → ℝ := fun a =>
      Real.sqrt (PParabolic.spatialLength (a.1.1-a.2.1)^2+(a.1.2-a.2.2)^2)
  let D := sSup (distE '' (U ×ˢ U))
  let ψ : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z =>
      (j : ℝ)*((p.val-1)/p.val)*PParabolic.spatialLength z.1^(p.val/(p.val-1)) +
        (j : ℝ)^(p.val-1)*((n : ℝ)/(2*D))*z.2^2
  have hd := PParabolic.Boundary.Internal.Comparison.source_diameter_time_bound U hne hopen hbdd ((0 : PParabolic.Space n),0) hξ
  have hD : 0 < D := hd.1
  have htime : ∀ z ∈ closure U, |z.2| ≤ D := by simpa using hd.2
  have hU : ∀ z ∈ U, z.2 - 0 ≤ D := fun z hz => by
    simpa only [sub_zero] using (le_abs_self z.2).trans (htime z (subset_closure hz))
  have hPne : (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart U).Nonempty := by
    have hc := frontier_subset_closure hξpast
    by_contra h
    have he : PParabolic.Supersolutions.Internal.Comparison.negativeTimePart U = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    rw [he,closure_empty] at hc
    exact hc
  refine ⟨hD,htime,?_⟩
  intro j
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hdata := PParabolic.Boundary.Internal.Comparison.barrier_data_weak_subsolution p U (0 : PParabolic.Space n) 0 D j hD hj hU
  have hsub := PParabolic.Boundary.Internal.Comparison.barrier_data_subparabolic hn p U hopen (0 : PParabolic.Space n) 0 D j hD hj hU
  obtain ⟨g,hg,hclass,horder,H,hH,hHid⟩ :=
    PParabolic.Boundary.Internal.Comparison.barrier_data_lower_perron hn p hp U hne hopen hbdd (0 : PParabolic.Space n) 0 D j hD hj hU
  have hcont : Continuous (ψ j) := by simpa [ψ] using hdata.1.continuous
  let gU : ContinuousMap (closure U) ℝ := ⟨fun z => ψ j z.val, hcont.comp continuous_subtype_val⟩
  let gP : ContinuousMap (frontier (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart U)) ℝ :=
    ⟨fun z => ψ j z.val, hcont.comp continuous_subtype_val⟩
  let gF : ContinuousMap (frontier U) ℝ := ⟨fun z => ψ j z.val, hcont.comp continuous_subtype_val⟩
  have hgeq : g = gF := by
    apply ContinuousMap.ext
    intro z
    simpa [gF,ψ] using hg z
  have hrestrict := PParabolic.Perron.Internal.PotentialTheory.lower_perron_past_source hn p hp U hopen hbdd hPne gU
  have hrest : ∀ z ∈ PParabolic.Supersolutions.Internal.Comparison.negativeTimePart U,
      PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p U g z = PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart U) gP z := by
    intro z hz
    simpa [gU,gP,gF,hgeq] using hrestrict z hz
  have hzero : gP ⟨((0 : PParabolic.Space n),0),hξpast⟩ = 0 := by
    have hz : PParabolic.HilbertVec.ofVec (0 : PParabolic.Space n) = 0 := by
      apply PiLp.ext
      intro i
      rfl
    simp [gP,ψ,PParabolic.Analysis.spatialLength_eq_norm,hz, Real.zero_rpow
      (ne_of_gt (lt_trans zero_lt_one (PParabolic.Equation.Internal.Comparison.bottom_power_exponent_one_lt p)))]
  have hpast : Tendsto (PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart U) gP)
      (𝓝[PParabolic.Supersolutions.Internal.Comparison.negativeTimePart U] ((0 : PParabolic.Space n),0)) (𝓝 0) := by
    simpa only [hzero,EReal.coe_zero] using
      PParabolic.Boundary.Internal.Comparison.lower_perron_tendsto_at_regular hn p (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart U)
        ⟨((0 : PParabolic.Space n),0),hξpast⟩ hreg gP
  have hlimit : Tendsto (PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p U g)
      (𝓝[PParabolic.Supersolutions.Internal.Comparison.negativeTimePart U] ((0 : PParabolic.Space n),0)) (𝓝 0) := by
    apply hpast.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (hrest z hz).symm
  refine ⟨g, ?_, ?_, ?_, ?_, ?_, ?_, ⟨H,hH,?_⟩,hlimit⟩
  · intro z
    simpa [ψ] using hg z
  · simpa [ψ] using hdata.1
  · simpa [ψ] using hsub
  · intro z
    have hA : 0 ≤ (p.val-1)/p.val := div_nonneg (sub_nonneg.mpr p.one_lt.le) p.pos.le
    have hB : 0 ≤ (n : ℝ)/(2*D) := div_nonneg (Nat.cast_nonneg n) (by positivity)
    exact add_nonneg (mul_nonneg (mul_nonneg hj hA)
      (Real.rpow_nonneg (by rw [PParabolic.Analysis.spatialLength_eq_norm]; exact norm_nonneg _) _))
      (mul_nonneg (mul_nonneg (Real.rpow_nonneg hj _) hB) (sq_nonneg _))
  · simpa [ψ] using hclass
  · intro z
    simpa [ψ] using horder z
  · intro z hz
    exact hHid z hz

/-- Interior points of the joining slice are limits of points in the past. -/
private theorem interior_slice_mem_closure_past {n : ℕ} (U : Set (PParabolic.Space n × ℝ))
    (hU : IsOpen U) (z : PParabolic.Space n × ℝ) (hz : z ∈ U) (ht : z.2 = 0) :
    z ∈ closure (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart U) := by
  apply mem_closure_iff_nhds.mpr
  intro N hN
  obtain ⟨r,hr,hrsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hN (hU.mem_nhds hz))
  let y : PParabolic.Space n × ℝ := (z.1,z.2-r/2)
  have hy : y ∈ Metric.ball z r := by
    simp only [Metric.mem_ball,y,Prod.dist_eq,dist_self,Real.dist_eq]
    have hh : |(z.2-r/2)-z.2| < r := by
      rw [show (z.2-r/2)-z.2 = -(r/2) by ring, abs_neg,abs_of_pos (half_pos hr)]
      linarith
    simpa using hh
  have hyN := hrsub hy
  refine ⟨y,hyN.1,hyN.2,?_⟩
  change z.2-r/2 < 0
  rw [ht]
  linarith

/-- A nonnegative interior-continuous function with past limit zero also
has zero limit on the interior joining slice. -/
private theorem continuous_past_limit_on_interior_slice {n : ℕ} (U : Set (PParabolic.Space n × ℝ))
    (hU : IsOpen U) (f : PParabolic.Space n × ℝ → EReal) (hf : ContinuousOn f U)
    (hnonneg : ∀ z ∈ U, 0 ≤ f z)
    (hpast : Tendsto f (𝓝[PParabolic.Supersolutions.Internal.Comparison.negativeTimePart U] ((0 : PParabolic.Space n),0)) (𝓝 0)) :
    (∀ z ∈ U, z.2 = 0 → Tendsto f (𝓝[PParabolic.Supersolutions.Internal.Comparison.negativeTimePart U] z) (𝓝 (f z))) ∧
    Tendsto f (𝓝[U ∩ {z | z.2 = 0}] ((0 : PParabolic.Space n),0)) (𝓝 0) := by
  constructor
  · intro z hz _ht
    exact ((hf z hz).continuousAt (hU.mem_nhds hz)).tendsto.mono_left nhdsWithin_le_nhds
  · apply tendsto_order.2
    constructor
    · intro b hb
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact lt_of_lt_of_le hb (hnonneg z hz.1)
    · intro b hb
      obtain ⟨a,ha,hab⟩ := exists_between hb
      have hevent : ∀ᶠ z in 𝓝[PParabolic.Supersolutions.Internal.Comparison.negativeTimePart U] ((0 : PParabolic.Space n),0), f z < a :=
        hpast.eventually (Iio_mem_nhds ha)
      have hevent' : ∀ᶠ z in 𝓝 ((0 : PParabolic.Space n),0), z ∈ PParabolic.Supersolutions.Internal.Comparison.negativeTimePart U → f z < a :=
        eventually_nhdsWithin_iff.mp hevent
      obtain ⟨N,hNsub,hNopen,hzeroN⟩ := mem_nhds_iff.mp hevent'
      have hNfilter : N ∈ 𝓝[U ∩ {z | z.2 = 0}] ((0 : PParabolic.Space n),0) :=
        nhdsWithin_le_nhds (hNopen.mem_nhds hzeroN)
      filter_upwards [self_mem_nhdsWithin,hNfilter] with z hz hzN
      have hzcl := interior_slice_mem_closure_past U hU z hz.1 hz.2
      let : (𝓝[PParabolic.Supersolutions.Internal.Comparison.negativeTimePart U] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hzcl
      have hnear : N ∈ 𝓝[PParabolic.Supersolutions.Internal.Comparison.negativeTimePart U] z :=
        nhdsWithin_le_nhds (hNopen.mem_nhds hzN)
      have hupper : ∀ᶠ y in 𝓝[PParabolic.Supersolutions.Internal.Comparison.negativeTimePart U] z, f y ≤ a := by
        filter_upwards [hnear,self_mem_nhdsWithin] with y hyN hyP
        exact (hNsub hyN hyP).le
      have hfAt := ((hf z hz.1).continuousAt (hU.mem_nhds hz.1)).tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[PParabolic.Supersolutions.Internal.Comparison.negativeTimePart U] z ≤ 𝓝 z)
      exact lt_of_le_of_lt (le_of_tendsto hfAt hupper) hab

/-- The source data, negative-time limit and joining-slice limit in one theorem. -/
theorem _root_.PParabolic.Boundary.Internal.Comparison.past_regularity_first_paragraph_source {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (U : Set (PParabolic.Space n × ℝ)) (hne : U.Nonempty) (hopen : IsOpen U)
    (hbdd : Bornology.IsBounded U) (hξ : ((0 : PParabolic.Space n),0) ∈ frontier U)
    (hξpast : ((0 : PParabolic.Space n),0) ∈ frontier (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart U))
    (hreg : PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart U) ⟨((0 : PParabolic.Space n),0),hξpast⟩) :
    let distE : (PParabolic.Space n × ℝ) × (PParabolic.Space n × ℝ) → ℝ := fun a =>
      Real.sqrt (PParabolic.spatialLength (a.1.1-a.2.1)^2+(a.1.2-a.2.2)^2)
    let L := sSup (distE '' (U ×ˢ U))
    let ψ : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z =>
      (j : ℝ)*((p.val-1)/p.val)*PParabolic.spatialLength z.1^(p.val/(p.val-1)) +
        (j : ℝ)^(p.val-1)*((n : ℝ)/(2*L))*z.2^2
    0 < L ∧ (∀ z ∈ closure U, |z.2| ≤ L) ∧
    (∀ η : PParabolic.Space n × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η →
      (∫ z, ∑ i : Fin n, z.1 i * fderiv ℝ η z (PParabolic.FunctionSpaces.Internal.basisVec i,0)) = -((n : ℝ)* ∫ z, η z)) ∧
    ∃ w : ℕ → PParabolic.Space n × ℝ → EReal, ∀ j,
      ContDiff ℝ 1 (ψ j) ∧ PParabolic.IsSubparabolic p U (fun z => (ψ j z : EReal)) ∧
      (∀ z, 0 ≤ ψ j z) ∧
      (∀ z, PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ j) z) =
        (j : ℝ)^(p.val-1) • PParabolic.HilbertVec.ofVec z.1) ∧
      (∀ η : PParabolic.Space n × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η →
        (∫ z, inner ℝ (PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ j) z))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η z)) =
          -(((n : ℝ)*(j : ℝ)^(p.val-1)) * ∫ z, η z)) ∧
      (∀ z, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (ψ j) z - (n : ℝ)*(j : ℝ)^(p.val-1) =
        (j : ℝ)^(p.val-1)*(n : ℝ)*(z.2/L - 1)) ∧
      (∀ z ∈ closure U, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (ψ j) z -
        (n : ℝ)*(j : ℝ)^(p.val-1) ≤ 0) ∧
      ∃ g : ContinuousMap (frontier U) ℝ, (∀ ζ, g ζ = ψ j ζ.val) ∧
        (fun z => (ψ j z : EReal)) ∈ PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p U g ∧
        w j = PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p U g ∧
        (∀ z, (ψ j z : EReal) ≤ w j z) ∧
        (∀ z ∈ U, 0 ≤ w j z) ∧
        ContinuousOn (w j) U ∧
        (∃ H : PParabolic.Space n × ℝ → ℝ, PParabolic.IsPParabolic p U H ∧
          ∀ z ∈ U, (H z : EReal) = w j z) ∧
        Tendsto (w j) (𝓝[PParabolic.Supersolutions.Internal.Comparison.negativeTimePart U] ((0 : PParabolic.Space n),0)) (𝓝 0) ∧
        (∀ z ∈ U, z.2 = 0 → Tendsto (w j) (𝓝[PParabolic.Supersolutions.Internal.Comparison.negativeTimePart U] z) (𝓝 (w j z))) ∧
        Tendsto (w j) (𝓝[U ∩ {z | z.2 = 0}] ((0 : PParabolic.Space n),0)) (𝓝 0) := by
  classical
  let distE : (PParabolic.Space n × ℝ) × (PParabolic.Space n × ℝ) → ℝ := fun a =>
      Real.sqrt (PParabolic.spatialLength (a.1.1-a.2.1)^2+(a.1.2-a.2.2)^2)
  let L := sSup (distE '' (U ×ˢ U))
  let ψ : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z =>
      (j : ℝ)*((p.val-1)/p.val)*PParabolic.spatialLength z.1^(p.val/(p.val-1)) +
        (j : ℝ)^(p.val-1)*((n : ℝ)/(2*L))*z.2^2
  obtain ⟨hL,htime,hall⟩ := Wiener.Comparison.past_regularity_literal_datum_past_limit hn p hp U hne hopen hbdd hξ hξpast hreg
  choose g hg hc hsub hnonneg hclass horder hH hpast using hall
  let w : ℕ → PParabolic.Space n × ℝ → EReal := fun j => PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p U (g j)
  refine ⟨hL,htime,?_,w,?_⟩
  · intro η hη hcη
    simpa using PParabolic.Boundary.Internal.Comparison.source_spatial_identity_distribution (0 : PParabolic.Space n) η hη hcη
  · intro j
    obtain ⟨H,hHsol,hHid⟩ := hH j
    have hcont : ContinuousOn (w j) U :=
      (continuous_coe_real_ereal.comp_continuousOn hHsol.1).congr (fun z hz => (hHid z hz).symm)
    have hnon : ∀ z ∈ U, 0 ≤ w j z := by
      intro z _hz
      exact (EReal.coe_nonneg.mpr (hnonneg j z)).trans (horder j z)
    have hslice := Wiener.Comparison.continuous_past_limit_on_interior_slice U hopen (w j) hcont hnon (hpast j)
    have hU : ∀ z ∈ U, z.2 - 0 ≤ L := fun z hz => by
      simpa only [sub_zero] using (le_abs_self z.2).trans (htime z (subset_closure hz))
    have hdata := PParabolic.Boundary.Internal.Comparison.barrier_data_weak_subsolution p U (0 : PParabolic.Space n) 0 L j hL (Nat.cast_nonneg j) hU
    have heq (z : PParabolic.Space n × ℝ) : PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (ψ j) z -
        (n : ℝ)*(j : ℝ)^(p.val-1) = (j : ℝ)^(p.val-1)*(n : ℝ)*(z.2/L-1) := by
      have ht := hdata.2.1 z
      simp only [sub_zero] at ht
      rw [ht]
      field_simp [ne_of_gt hL]
    have hineq (z : PParabolic.Space n × ℝ) (hz : z ∈ closure U) :
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (ψ j) z - (n : ℝ)*(j : ℝ)^(p.val-1) ≤ 0 := by
      rw [heq z]
      apply mul_nonpos_of_nonneg_of_nonpos
      · exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg j) _) (Nat.cast_nonneg n)
      · have hh := (div_le_one hL).2 ((le_abs_self z.2).trans (htime z hz))
        linarith
    have hfluxj (z : PParabolic.Space n × ℝ) : PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ j) z) =
        (j : ℝ)^(p.val-1) • PParabolic.HilbertVec.ofVec z.1 := by
      simpa [ψ] using hdata.2.2.2.1 z
    have hdiv (η : PParabolic.Space n × ℝ → ℝ) (hη : ContDiff ℝ (⊤ : ℕ∞) η)
        (hcη : HasCompactSupport η) :
        (∫ z, inner ℝ (PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ j) z))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η z)) =
          -(((n : ℝ)*(j : ℝ)^(p.val-1)) * ∫ z, η z) := by
      have hform (z : PParabolic.Space n × ℝ) :
          inner ℝ (PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ j) z))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η z) =
          (j : ℝ)^(p.val-1) * ∑ i : Fin n, z.1 i*fderiv ℝ η z (PParabolic.FunctionSpaces.Internal.basisVec i,0) := by
        rw [hfluxj z,inner_smul_left]
        simp only [conj_trivial,PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient,
          ← PParabolic.Analysis.Internal.spatialPairing_eq_inner,PParabolic.Analysis.Internal.spatialPairing]
      simp_rw [hform]
      rw [integral_const_mul]
      have hh := PParabolic.Boundary.Internal.Comparison.source_spatial_identity_distribution (0 : PParabolic.Space n) η hη hcη
      simp only [Pi.zero_apply,sub_zero] at hh
      rw [hh]
      ring
    exact ⟨hc j,hsub j,hnonneg j,hfluxj,hdiv,heq,hineq,g j,hg j,hclass j,rfl,
      horder j,hnon,hcont,⟨H,hHsol,hHid⟩,hpast j,hslice.1,hslice.2⟩

  end Wiener.Comparison
