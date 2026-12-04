/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Sufficiency.Penalization.EnergyBoundZeroTrace
import PParabolic.Capacity.Infrastructure.Necessity.RestrictedDensityHeightCapacity

/-!
Finite measures for compactly supported penalty densities and bounds on the
total reaction mass.
-/

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal
namespace Wiener.Sufficiency.Penalization

/-- A nonnegative integrable density supported in a compact subset of an
open continuation defines a finite regular measure there, with the expected
mass and smooth-test pairing. -/
theorem _root_.PParabolic.Capacity.Internal.supported_density_measure_properties {n : ℕ}
    (Ω : Set (PParabolic.Space n × ℝ)) (hΩ : IsOpen Ω)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (f : PParabolic.Space n × ℝ → ℝ)
    (hf : Integrable (f) (volume.restrict Ω))
    (hf0 : ∀ y, 0 ≤ f y) (hfsupp : tsupport f ⊆ K) :
    let ν : Measure Ω := Measure.comap (Subtype.val : Ω → PParabolic.Space n × ℝ)
      (volume.withDensity (fun y => ENNReal.ofReal (f y)))
    ν Set.univ < ⊤ ∧ IsLocallyFiniteMeasure ν ∧ Measure.Regular ν ∧
      ν.support ⊆ {z : Ω | z.val ∈ K} ∧
      ν Set.univ = ENNReal.ofReal (∫ y in Ω, f y) ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
        Integrable (fun z : Ω => φ.val z.val) ν ∧
        (∫ z : Ω, φ.val z.val ∂ν) = ∫ y in Ω, f y * φ.val y) := by
  classical
  dsimp only
  let hfm := hf.aestronglyMeasurable
  let fbar := hfm.mk f
  let ν : Measure Ω := Measure.comap (Subtype.val : Ω → PParabolic.Space n × ℝ)
    (volume.withDensity (fun y => ENNReal.ofReal (f y)))
  let νbar : Measure Ω := Measure.comap (Subtype.val : Ω → PParabolic.Space n × ℝ)
    (volume.withDensity (fun y => ENNReal.ofReal
      (PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K fbar y)))
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hΩm : MeasurableSet Ω := hΩ.measurableSet
  have hfK : IntegrableOn f K volume :=
    hf.mono_measure (Measure.restrict_mono hKΩ le_rfl)
  have hfbarK : IntegrableOn fbar K volume := hfK.congr
    (hfm.ae_eq_mk.filter_mono
      (ae_mono (Measure.restrict_mono hKΩ le_rfl)))
  have hrepK : f =ᵐ[volume.restrict K] fbar :=
    hfm.ae_eq_mk.filter_mono (ae_mono (Measure.restrict_mono hKΩ le_rfl))
  have hfbar0 : ∀ᵐ y ∂volume.restrict K, 0 ≤ fbar y := by
    filter_upwards [hrepK] with y hy
    rw [← hy]
    exact hf0 y
  have hFae :
      PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K fbar =ᵐ[volume] f := by
    have hrep : ∀ᵐ y ∂volume, y ∈ K → f y = fbar y :=
      (ae_restrict_iff' hKm).mp hrepK
    filter_upwards [hrep] with y hy
    by_cases hyK : y ∈ K
    · simpa [PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity, hyK] using
        (hy hyK).symm
    · have hzero : f y = 0 := by
        by_contra hne
        exact hyK (hfsupp (subset_tsupport f (Function.mem_support.mpr hne)))
      simp [PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity, hyK, hzero]
  have hρ :
      volume.withDensity (fun y => ENNReal.ofReal (f y)) =
        volume.withDensity (fun y => ENNReal.ofReal
          (PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K fbar y)) := by
    ext A hA
    rw [withDensity_apply _ hA, withDensity_apply _ hA]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae hFae] with y hy
    rw [hy]
  have hνeq : ν = νbar := by
    dsimp [ν, νbar]
    rw [hρ]
  have hνbar := PParabolic.Capacity.Internal.Necessity.source_restricted_density_measure_source
    Ω hΩ K hK hKΩ fbar hfbarK hfbar0
  rcases hνbar with ⟨hfinite, hlocal, hregular, hsupport, hunivK, hmassK, hpair⟩
  have hmassInt : (∫ y in K, f y ∂volume) = ∫ y in Ω, f y ∂volume := by
    have hindicator : (fun y => K.indicator f y) = fun y => Ω.indicator f y := by
      funext y
      by_cases hyK : y ∈ K
      · have hyΩ := hKΩ hyK
        simp [hyK, hyΩ]
      · have hfzero : f y = 0 := by
          by_contra hne
          exact hyK (hfsupp (subset_tsupport f (Function.mem_support.mpr hne)))
        by_cases hyΩ : y ∈ Ω <;> simp [hyK, hyΩ, hfzero]
    calc
      (∫ y in K, f y ∂volume) = ∫ y, K.indicator f y ∂volume := by
        symm
        rw [integral_indicator hKm]
      _ = ∫ y, Ω.indicator f y ∂volume := by rw [hindicator]
      _ = ∫ y in Ω, f y ∂volume := by rw [integral_indicator hΩm]
  have hmass : ν Set.univ = ENNReal.ofReal (∫ y in Ω, f y ∂volume) := by
    calc
      ν Set.univ = νbar Set.univ := by rw [hνeq]
      _ = νbar (Subtype.val ⁻¹' K) := hunivK
      _ = ENNReal.ofReal (∫ y in K, fbar y ∂volume) := hmassK
      _ = ENNReal.ofReal (∫ y in K, f y ∂volume) := by
        congr 1
        exact integral_congr_ae hrepK.symm
      _ = ENNReal.ofReal (∫ y in Ω, f y ∂volume) := by rw [hmassInt]
  have hpair' : ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
      Integrable (fun z : Ω => φ.val z.val) ν ∧
        (∫ z : Ω, φ.val z.val ∂ν) = ∫ y in Ω, f y * φ.val y ∂volume := by
    intro φ
    obtain ⟨hφint, hpairφ⟩ := hpair (hfm.measurable_mk) φ
    refine ⟨?_, ?_⟩
    · change Integrable (fun z : Ω => φ.val z.val)
        (Measure.comap (Subtype.val : Ω → PParabolic.Space n × ℝ)
          (volume.withDensity (fun y => ENNReal.ofReal (f y))))
      rw [hρ]
      exact hφint
    · calc
        (∫ z : Ω, φ.val z.val ∂ν) =
            ∫ z : Ω, φ.val z.val ∂νbar := by
          change (∫ z : Ω, φ.val z.val ∂
            Measure.comap (Subtype.val : Ω → PParabolic.Space n × ℝ)
              (volume.withDensity (fun y => ENNReal.ofReal (f y)))) = _
          rw [hρ]
        _ = ∫ y in Ω,
            PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K fbar y * φ.val y
            ∂volume := hpairφ
        _ = ∫ y in Ω, f y * φ.val y ∂volume := by
          apply integral_congr_ae
          filter_upwards [hFae.filter_mono (ae_mono Measure.restrict_le_self)] with y hy
          rw [← hy]
  have hfinite' : ν Set.univ < ⊤ := by
    change (Measure.comap (Subtype.val : Ω → PParabolic.Space n × ℝ)
      (volume.withDensity (fun y => ENNReal.ofReal (f y)))) Set.univ < ⊤
    rw [hρ]
    exact hfinite
  have hlocal' : IsLocallyFiniteMeasure ν := by
    change IsLocallyFiniteMeasure (Measure.comap (Subtype.val : Ω → PParabolic.Space n × ℝ)
      (volume.withDensity (fun y => ENNReal.ofReal (f y))))
    rw [hρ]
    exact hlocal
  have hregular' : Measure.Regular ν := by
    change Measure.Regular (Measure.comap (Subtype.val : Ω → PParabolic.Space n × ℝ)
      (volume.withDensity (fun y => ENNReal.ofReal (f y))))
    rw [hρ]
    exact hregular
  have hsupport' : ν.support ⊆ {z : Ω | z.val ∈ K} := by
    change (Measure.comap (Subtype.val : Ω → PParabolic.Space n × ℝ)
      (volume.withDensity (fun y => ENNReal.ofReal (f y)))).support ⊆ _
    rw [hρ]
    exact hsupport
  exact ⟨hfinite', hlocal', hregular', hsupport', hmass, hpair'⟩


/-- A bounded total reaction mass yields the exact defect formula and its limit
on the same measure space, including an infinite continuation cylinder. -/
private theorem penalty_defect_global_mass_limit {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (ψ : α → ℝ) (u : ℕ → α → ℝ) (B : ℝ)
    (hInt : ∀ j, Integrable (fun z => ((j+1:ℕ):ℝ) * max (ψ z-u j z) 0) μ)
    (hB : ∀ j, (∫ z, ((j+1:ℕ):ℝ) * max (ψ z-u j z) 0 ∂μ) ≤ B) :
    (∀ j, Integrable (fun z => ((j+1:ℕ):ℝ) * max (ψ z-u j z) 0) μ) ∧
    (∀ j, (∫ z, max (ψ z-u j z) 0 ∂μ) =
      (∫ z, ((j+1:ℕ):ℝ) * max (ψ z-u j z) 0 ∂μ) / ((j+1:ℕ):ℝ)) ∧
    Tendsto (fun j => ∫ z, max (ψ z-u j z) 0 ∂μ) atTop (𝓝 0) := by
  have hformula (j : ℕ) :
      (∫ z, max (ψ z-u j z) 0 ∂μ) =
      (∫ z, ((j+1:ℕ):ℝ) * max (ψ z-u j z) 0 ∂μ) / ((j+1:ℕ):ℝ) := by
    rw [integral_const_mul]
    field_simp
  refine ⟨hInt, hformula, ?_⟩
  have hupper : Tendsto (fun j : ℕ => B / ((j+1:ℕ):ℝ)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun j : ℕ => (((j:ℝ)+1))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop : Tendsto (fun j : ℕ => (j:ℝ)) atTop atTop).atTop_add
          tendsto_const_nhds)
    simpa only [Nat.cast_add,Nat.cast_one,div_eq_mul_inv,mul_zero] using
      tendsto_const_nhds.mul hinv
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
  · intro j
    exact integral_nonneg (fun z => le_max_right _ _)
  · intro j
    change (∫ z, max (ψ z-u j z) 0 ∂μ) ≤ B / ((j+1:ℕ):ℝ)
    rw [hformula j]
    exact div_le_div_of_nonneg_right (hB j) (by positivity)
/-- A function supported in a smaller measurable set has the same integral
on that set and on the containing measurable set. -/
theorem _root_.PParabolic.Capacity.Internal.Sufficiency.Penalization.integral_restrict_of_support_subset {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (Q Ω : Set α) (hQ : MeasurableSet Q) (hΩ : MeasurableSet Ω)
    (hsub : Q ⊆ Ω) (f : α → ℝ)
    (hz : ∀ z ∈ Ω, z ∉ Q → f z = 0) :
    (∫ z, f z ∂μ.restrict Ω) = ∫ z, f z ∂μ.restrict Q := by
  have hzero : ∀ z ∉ Q, Ω.indicator f z = 0 := by
    intro z hzQ
    by_cases hzΩ : z ∈ Ω
    · rw [indicator_of_mem hzΩ, hz z hzΩ hzQ]
    · exact indicator_of_notMem hzΩ _
  have heq : Q.indicator (Ω.indicator f) = Q.indicator f := by
    funext z
    by_cases hzQ : z ∈ Q
    · rw [indicator_of_mem hzQ, indicator_of_mem hzQ, indicator_of_mem (hsub hzQ)]
    · rw [indicator_of_notMem hzQ, indicator_of_notMem hzQ]
  calc
    (∫ z, f z ∂μ.restrict Ω) = ∫ z, Ω.indicator f z ∂μ :=
      (integral_indicator hΩ).symm
    _ = ∫ z, Q.indicator (Ω.indicator f) z ∂μ := by
      rw [integral_indicator hQ, setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    _ = ∫ z, Q.indicator f z ∂μ := by rw [heq]
    _ = ∫ z, f z ∂μ.restrict Q := integral_indicator hQ

/-- Local source-mass bounds on a common support control the full-set mass. -/
theorem _root_.PParabolic.Capacity.Internal.Sufficiency.Penalization.penalty_global_mass_from_support {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (Q Ω : Set α) (hQ : MeasurableSet Q) (hΩ : MeasurableSet Ω)
    (hsub : Q ⊆ Ω) (ψ : α → ℝ) (u : ℕ → α → ℝ) (B : ℝ)
    (hzero : ∀ j z, z ∈ Ω → z ∉ Q → max (ψ z-u j z) 0 = 0)
    (hInt : ∀ j, Integrable (fun z => ((j+1:ℕ):ℝ) * max (ψ z-u j z) 0)
      (μ.restrict Q))
    (hB : ∀ j, (∫ z, ((j+1:ℕ):ℝ) * max (ψ z-u j z) 0 ∂μ.restrict Q) ≤ B) :
    (∀ j, Integrable (fun z => ((j+1:ℕ):ℝ) * max (ψ z-u j z) 0)
      (μ.restrict Ω)) ∧
    (∀ j, (∫ z, max (ψ z-u j z) 0 ∂μ.restrict Ω) =
      (∫ z, ((j+1:ℕ):ℝ) * max (ψ z-u j z) 0 ∂μ.restrict Ω) /
        ((j+1:ℕ):ℝ)) ∧
    Tendsto (fun j => ∫ z, max (ψ z-u j z) 0 ∂μ.restrict Ω) atTop (𝓝 0) := by
  have hIntΩ (j : ℕ) : Integrable
      (fun z => ((j+1:ℕ):ℝ) * max (ψ z-u j z) 0) (μ.restrict Ω) := by
    have hi := ((integrable_indicator_iff hQ).mpr (hInt j)).mono_measure
      (Measure.restrict_le_self : μ.restrict Ω ≤ μ)
    apply hi.congr
    filter_upwards [ae_restrict_mem hΩ] with z hzΩ
    by_cases hzQ : z ∈ Q
    · simp [hzQ]
    · simp [hzQ, hzero j z hzΩ hzQ]
  have hBΩ (j : ℕ) :
      (∫ z, ((j+1:ℕ):ℝ) * max (ψ z-u j z) 0 ∂μ.restrict Ω) ≤ B := by
    rw [PParabolic.Capacity.Internal.Sufficiency.Penalization.integral_restrict_of_support_subset μ Q Ω hQ hΩ hsub
      (fun z => ((j+1:ℕ):ℝ) * max (ψ z-u j z) 0)
      (fun z hzΩ hzQ => by rw [hzero j z hzΩ hzQ, mul_zero])]
    exact hB j
  exact Wiener.Sufficiency.Penalization.penalty_defect_global_mass_limit (μ.restrict Ω) ψ u B hIntΩ hBΩ

/-- A continuous bounded penalty sequence has its full-cylinder defect
formula when its source mass is bounded on a cylinder containing the obstacle. -/
private theorem original_penalty_global_defect {n : ℕ} (R b c a : ℝ)
    (ha : 0 ≤ a) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : Continuous ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hψbounds : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (u : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hcont : ∀ j, ContinuousOn (u j) (PParabolic.Analysis.Comparison.continuationCylinder R b))
    (hbounds : ∀ j z, z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b → 0 ≤ u j z ∧ u j z ≤ a)
    (B : ℝ)
    (hB : ∀ j, ((j+1:ℕ):ℝ) *
      (∫ z, max (ψ z-u j z) 0 ∂volume.restrict
        (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1))) ≤ B) :
    let Ω := PParabolic.Analysis.Comparison.continuationCylinder R b
    (∀ j, Integrable (fun z => ((j+1:ℕ):ℝ) * max (ψ z-u j z) 0)
      (volume.restrict Ω)) ∧
    (∀ j, (∫ z, max (ψ z-u j z) 0 ∂volume.restrict Ω) =
      (∫ z, ((j+1:ℕ):ℝ) * max (ψ z-u j z) 0 ∂volume.restrict Ω) /
        ((j+1:ℕ):ℝ)) ∧
    Tendsto (fun j => ∫ z, max (ψ z-u j z) 0 ∂volume.restrict Ω) atTop (𝓝 0) := by
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder R b
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1)
  have hQ : IsOpen Q := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
  have hΩ : IsOpen Ω := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi
  have hsub : Q ⊆ Ω := fun z hz => ⟨hz.1,hz.2.1⟩
  have hs : tsupport ψ ⊆ Q := by
    intro z hz
    have h := hsψ hz
    exact ⟨h.1,h.2.1,by linarith [h.2.2]⟩
  have hzero (j : ℕ) (z : PParabolic.Space n × ℝ) (hzΩ : z ∈ Ω) (hzQ : z ∉ Q) :
      max (ψ z-u j z) 0 = 0 := by
    have hzS : z ∉ tsupport ψ := fun hz => hzQ (hs hz)
    have hzψ : ψ z = 0 := image_eq_zero_of_notMem_tsupport hzS
    rw [hzψ]
    exact max_eq_right (sub_nonpos.mpr (hbounds j z hzΩ).1)
  have hbounded : Bornology.IsBounded Q :=
    (PParabolic.Analysis.isBounded_euclideanBall R).prod (Metric.isBounded_Ioo _ _)
  let : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.mpr hbounded.measure_lt_top.ne
  have hInt (j : ℕ) : Integrable
      (fun z => ((j+1:ℕ):ℝ) * max (ψ z-u j z) 0) (volume.restrict Q) := by
    have hm : AEStronglyMeasurable (fun z => max (ψ z-u j z) 0) (volume.restrict Q) :=
      (continuousOn_iff_continuous_domRestrict.mpr
        (((hψ.continuousOn.sub ((hcont j).mono hsub)).domRestrict).max continuous_const)).aestronglyMeasurable
        hQ.measurableSet
    have hi : Integrable (fun z => max (ψ z-u j z) 0) (volume.restrict Q) := by
      apply memLp_one_iff_integrable.mp
      apply MemLp.of_bound hm a
      filter_upwards [ae_restrict_mem hQ.measurableSet] with z hz
      rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [(hψbounds z).2,(hbounds j z (hsub hz)).1]) ha
    exact hi.const_mul _
  have hB' (j : ℕ) : (∫ z, ((j+1:ℕ):ℝ) * max (ψ z-u j z) 0
      ∂volume.restrict Q) ≤ B := by
    rw [integral_const_mul]
    exact hB j
  exact PParabolic.Capacity.Internal.Sufficiency.Penalization.penalty_global_mass_from_support volume Q Ω hQ.measurableSet hΩ.measurableSet
    hsub ψ u B hzero hInt hB'

/-- Global defect and mass identity for the original penalty solutions. -/
private theorem original_penalty_global_mass_source
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpRange : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R : ℝ) (hR : 0 < R) (b c a : ℝ) (hbc : b < c) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hψbounds : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (hKψ : p.val < 2 → ∃ Kψ : NNReal,
      ∀ t : ℝ, LipschitzWith Kψ (fun x => ψ (x,t))) :
    let Ω := PParabolic.Analysis.Comparison.continuationCylinder R b
    ∃ u : ℕ → PParabolic.Space n × ℝ → ℝ,
      (∀ j, Integrable (fun z => ((j+1:ℕ):ℝ) * max (ψ z-u j z) 0)
        (volume.restrict Ω)) ∧
      (∀ j, (∫ z, max (ψ z-u j z) 0 ∂volume.restrict Ω) =
        (∫ z, ((j+1:ℕ):ℝ) * max (ψ z-u j z) 0 ∂volume.restrict Ω) /
          ((j+1:ℕ):ℝ)) ∧
      Tendsto (fun j => ∫ z, max (ψ z-u j z) 0 ∂volume.restrict Ω) atTop (𝓝 0) ∧
      ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val,
      ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R b,
        (∀ j T (hT : b < T),
          PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
            (PParabolic.Analysis.isBounded_euclideanBall R) hpE hT 0
            (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j T hT)) ∧
        (∀ j T (hT : b < T),
          ContinuousOn (u j) (closure (PParabolic.euclideanBall R) ×ˢ Icc b T) ∧
          (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
            (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
              (PParabolic.FunctionSpaces.Evolution.HPath.interior (paths j T hT) t : PParabolic.Space n → ℝ))) := by
  obtain ⟨u,_f,hcont,_hfeq,hbounds,_hmono,_hcanonical,_hmajorant,
      _U,_hUcont,_hUF,_hLower,_hDini,_hTrace,hRest⟩ :=
    PParabolic.Capacity.Internal.Necessity.continuous_penalty_energy_obstacle_identification_source
      hn p hpRange R hR b c a hbc ha ψ hψ hcψ hsψ hψbounds hKψ
  rcases hRest with ⟨B,_hB,hSourceBound,_hScaleInt,_hIntScale,_hDefectLimit,hMeasures⟩
  rcases hMeasures with ⟨_v,_G,_H,_μ,_ν,_hvEq,_hvSup,_hweak,_hHGrad,_hMuRep,_hMuUnique,
      _hSeqGrad,_hNuRep,_hReaction,_hNuSupport,_hMuSupport,_hWeakConv,_hMuOutside,
      _hNuMass,_hMuSupportMass,_hSourceEq,_hSourceENNConv,_hCutoff,_hOutsideTests,
      _hSourceRealConv,hSourceSequence⟩
  obtain ⟨hInt,hFormula,hLimit⟩ :=
    original_penalty_global_defect R b c a ha ψ hψ hsψ hψbounds u hcont hbounds B hSourceBound
  exact ⟨u,hInt,hFormula,hLimit,hSourceSequence⟩

end Wiener.Sufficiency.Penalization
end
