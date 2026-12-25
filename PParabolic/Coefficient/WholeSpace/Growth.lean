/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Coefficient.Penalty.Basic
public import PParabolic.Regularity.Continuity.Representatives.ContinuousRepresentativeEqHilbertPathEverySlice
public import PParabolic.Coefficient.WholeSpace.Flux
public import PParabolic.Coefficient.Equation.EnergyPathReflection
public import PParabolic.Coefficient.WholeSpace.Geometry
public import PParabolic.Dirichlet.Comparison.ContinuousDirichlet.PoissonConstruction

/-! Whole-space energy, growth exponents, and waiting-group premises for `lem:growth`
and `lem:forced-waiting`. -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology
open PParabolic.Capacity.Necessity (dyadicTime)
open PParabolic.Boundary.Necessity (iterationTime)
open PParabolic.Equation.LocalEnergy.Weak (cylinderMeasure)
open PParabolic.Capacity.Internal.Necessity
  (growthNu growthLambda growthDelta growth_parameters_and_norm dyadicTime_pos dyadicTime_predecessor)

namespace PParabolic.Coefficient.Internal

set_option linter.unusedVariables false

/-- The critical spatial mass exponent is strictly larger than the dimension. -/
theorem growthSpatialExponent {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (h₂ : 2 < p.val) :
    growthNu n p.val = (n : ℝ) + p.val / (p.val - 2) ∧ (n : ℝ) < growthNu n p.val := by
  have hν := (growth_parameters_and_norm n p.val h₂).1
  have hpos : 0 < p.val / (p.val - 2) :=
    div_pos (lt_trans (by norm_num) h₂) (sub_pos.mpr h₂)
  exact ⟨hν, hν ▸ lt_add_of_pos_right _ hpos⟩

/-- The waiting exponent cancels the temporal scaling power. -/
theorem growthTimeExponent {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (h₂ : 2 < p.val) :
    growthDelta p.val = 1 / (p.val - 2) ∧ growthDelta p.val * (p.val - 2) = 1 := by
  have hδ := (growth_parameters_and_norm n p.val h₂).2.2.2.1
  exact ⟨hδ, hδ ▸ div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr h₂))⟩

/-- The mass norm of `eq:growth-norm` uses the radii strictly above the cutoff. -/
theorem truncatedGrowthNorm_eq {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (h₂ : 2 < p.val)
    (v : Space n × ℝ → ℝ) (hv : ∀ z, 0 ≤ v z) (ρ t : ℝ) (hρ : 0 ≤ ρ) :
    truncatedGrowthNorm p v ρ t = ⨆ R : {R : ℝ // ρ < R},
      ENNReal.ofReal (R.val ^ (-(growthNu n p.val))) * sliceMass (euclideanBall R.val) v t :=
  rfl

/-- The source mass in `eq:group-source` is bounded uniformly in the length of the group. -/
theorem exists_waitingGroupSource {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (h₂ : 2 < p.val)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A : StructureOperator n)
        [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
        (v f : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
        (b ε : ℝ) (hε : 0 < ε) (j : ℤ) (m : ℕ) (hm : 0 < m),
        (@PParabolic.Coefficient.IsWeakSolutionWith n p A
          (Set.univ : Set (Space n × ℝ)) v G f) →
        (∀ᵐ z ∂volume.restrict (Set.univ : Set (Space n × ℝ)), 0 ≤ v z) →
        MemLp v ∞ (volume.restrict (Set.univ : Set (Space n × ℝ))) →
        (∀ᵐ z ∂volume.restrict (Set.univ : Set (Space n × ℝ)), 0 ≤ f z) →
        HasCompactSupport f →
        (∀ᵐ z ∂volume.restrict (Set.univ ×ˢ Iio b), v z = 0 ∧ f z = 0) →
        (∀ (R : ℝ), 0 < R → ∀ i : ℤ,
          sourceMass (euclideanBall R ×ˢ waitingStrip i) f ≤
            ENNReal.ofReal (ε * R ^ (growthNu n p.val) * dyadicTime i ^ (-(growthDelta p.val)))) →
        sourceGrowthNorm p f (-(dyadicTime j)) (-(dyadicTime (j + (m : ℤ)))) ≤
          ENNReal.ofReal (C * ε * dyadicTime (j + (m : ℤ)) ^ (-(growthDelta p.val))) := by
  obtain ⟨C, hC, _, hgroup⟩ :=
    PParabolic.Boundary.Internal.Necessity.forced_waiting_grouped_source (n := n) p.val h₂
  refine ⟨C, hC, ?_⟩
  intro A hA v f G b ε hε j m hm hv _ _ hf hcompact _ hstrip
  have hbounded : MemLp f ∞ (volume : Measure (Space n × ℝ)) := by
    simpa only [Measure.restrict_univ] using hv.1.source_memLp
  have hnonneg : ∀ᵐ z ∂(volume : Measure (Space n × ℝ)), 0 ≤ f z := by
    simpa only [Measure.restrict_univ] using hf
  have hmass (D : Set (Space n)) (I : Set ℝ)
      (hD : IsFiniteMeasure (volume.restrict D)) (hI : IsFiniteMeasure (volume.restrict I)) :
      ENNReal.ofReal (∫ z, f z ∂((volume.restrict D).prod (volume.restrict I))) =
        sourceMass (D ×ˢ I) f := by
    have hμ : ((volume.restrict D).prod (volume.restrict I)) ≤ volume := by
      rw [Measure.prod_restrict]
      exact Measure.restrict_le_self
    have hi : Integrable f ((volume.restrict D).prod (volume.restrict I)) :=
      ((hbounded.mono_measure hμ).mono_exponent (show (1 : ℝ≥0∞) ≤ ∞ from le_top)).integrable le_rfl
    rw [ofReal_integral_eq_lintegral_ofReal hi (ae_mono hμ hnonneg), Measure.prod_restrict]
    rfl
  have hball (R : ℝ) : IsFiniteMeasure ((volume : Measure (Space n)).restrict (euclideanBall R)) :=
    isFiniteMeasure_restrict.mpr (Analysis.isBounded_euclideanBall R).measure_lt_top.ne
  have hstrips (R : ℝ) (hR : 0 < R) (i : ℤ) :
      (∫ z, f z ∂((volume.restrict (euclideanBall R)).prod
        (volume.restrict (waitingStrip i)))) ≤
        ε * R ^ (growthNu n p.val) * dyadicTime i ^ (-(growthDelta p.val)) := by
    have hfin : IsFiniteMeasure ((volume : Measure ℝ).restrict (waitingStrip i)) :=
      isFiniteMeasure_restrict.mpr (isCompact_Icc.measure_lt_top.ne)
    have hpos := dyadicTime_pos i
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
      ((hmass _ _ (hball R) hfin).trans_le (hstrip R hR i))
  have hboundedCylinder (a c : ℝ) :
      MemLp f ∞ (cylinderMeasure (Set.univ : Set (Space n)) a c) := by
    apply hbounded.mono_measure
    rw [cylinderMeasure, Measure.prod_restrict]
    exact Measure.restrict_le_self
  have hK : ∃ K : Set (Space n × ℝ), IsCompact K ∧ ∀ z, z ∉ K → f z = 0 :=
    ⟨tsupport f, hcompact, fun _ hz => image_eq_zero_of_notMem_tsupport hz⟩
  -- The prototype starts at `-2 * dyadicTime (j + 1)`.
  obtain ⟨_, _, hAbove, hSup⟩ := hgroup ε hε.le f hboundedCylinder hK hstrips (j + 1) m
  have hstart : iterationTime (j + 1) = -dyadicTime j := by
    rw [iterationTime, neg_mul, dyadicTime_predecessor, add_sub_cancel_right]
  have hend : iterationTime (j + 1 + (m : ℤ)) = -dyadicTime (j + (m : ℤ)) := by
    rw [show j + 1 + (m : ℤ) = j + (m : ℤ) + 1 by omega, iterationTime, neg_mul,
      dyadicTime_predecessor, add_sub_cancel_right]
  have hscale : 2 * dyadicTime (j + 1 + (m : ℤ)) = dyadicTime (j + (m : ℤ)) := by
    rw [dyadicTime_predecessor, show j + 1 + (m : ℤ) - 1 = j + (m : ℤ) by omega]
  rw [hstart, hend] at hAbove hSup
  rw [hscale] at hSup
  apply iSup_le
  intro R
  have hterm := le_csSup hAbove (Set.mem_range_self R)
  have hconv := hmass (euclideanBall R.val) (Ioo (-(dyadicTime j)) (-(dyadicTime (j + (m : ℤ)))))
    (hball R.val) (isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne)
  change ENNReal.ofReal (R.val ^ (-(growthNu n p.val))) *
    sourceMass (euclideanBall R.val ×ˢ Ioo (-(dyadicTime j))
      (-(dyadicTime (j + (m : ℤ))))) f ≤ _
  rw [← hconv, ← ENNReal.ofReal_mul (Real.rpow_nonneg R.property.le _)]
  exact ENNReal.ofReal_le_ofReal (hterm.trans hSup)

open FunctionSpaces (quantitativePhysicalBall)
open FunctionSpaces.Internal (isOpen_quantitativePhysicalBall)
open Equation.LocalEnergy.Weak (initialTraceFilter)
open Equation.Internal.LocalEnergy.Weak
  (initialTraceFilter_le_ae initialTraceFilter_le_nhdsWithin)

/-- Take almost-everywhere time sections of a restricted product, as used in `lem:forced-waiting`. -/
private theorem waiting_ae_time {n : ℕ} (D : Set (Space n)) (I : Set ℝ)
    {P : Space n × ℝ → Prop} (h : ∀ᵐ z ∂volume.restrict (D ×ˢ I), P z) :
    ∀ᵐ t ∂(volume.restrict I), ∀ᵐ x ∂(volume.restrict D), P (x, t) := by
  change ∀ᵐ z ∂((volume : Measure (Space n)).prod (volume : Measure ℝ)).restrict (D ×ˢ I), P z at h
  rw [← Measure.prod_restrict] at h
  have hswap : MeasurePreserving Prod.swap
      ((volume.restrict I).prod (volume.restrict D))
      ((volume.restrict D).prod (volume.restrict I)) := Measure.measurePreserving_swap
  exact Measure.ae_ae_of_ae_prod (hswap.quasiMeasurePreserving.ae h)

/-- An earlier bottom in the zero prehistory supplies the KP trace for `lem:forced-waiting`. -/
private theorem waiting_zero_trace {n : ℕ} {v : Space n × ℝ → ℝ} {b s c : ℝ}
    (hs : s < b) (hsc : s < c)
    (hpast : ∀ᵐ z ∂volume.restrict (Set.univ ×ˢ Iio b), v z = 0)
    (D : Set (Space n)) (hD : 0 < (volume : Measure (Space n)) D) :
    Propagation.HasZeroInitialTrace D s c v := by
  refine ⟨hD, hsc, ?_⟩
  have hp := waiting_ae_time univ (Iio b) hpast
  rw [Measure.restrict_univ, ae_restrict_iff' measurableSet_Iio] at hp
  have hlt : ∀ᶠ t in initialTraceFilter s c, t < b :=
    Filter.Eventually.filter_mono
      ((initialTraceFilter_le_nhdsWithin s c).trans nhdsWithin_le_nhds) (Iio_mem_nhds hs)
  apply (tendsto_congr' (f₂ := fun _ => (0 : ℝ≥0∞)) ?_).mpr tendsto_const_nhds
  filter_upwards [hp.filter_mono (initialTraceFilter_le_ae s c), hlt] with t ht ht'
  exact eLpNorm_eq_zero_of_ae_zero (ae_mono Measure.restrict_le_self (ht ht'))

/-- A finite-volume support and a bounded state give the essential mass in `lem:forced-waiting`. -/
private theorem waiting_mass_bound {n : ℕ} {v : Space n × ℝ → ℝ} {D : Set (Space n)}
    (hD : MeasurableSet D) (hfin : (volume : Measure (Space n)) D < ⊤)
    {b c M : ℝ} (hM : ∀ᵐ z ∂(volume : Measure (Space n × ℝ)), v z ≤ M)
    (hz : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder Dᶜ b c), v z = 0) :
    essSup (sliceMass (Set.univ : Set (Space n)) v) (volume.restrict (Ioo b c)) < ⊤ := by
  have hB := waiting_ae_time D (Ioo b c) (ae_mono Measure.restrict_le_self hM)
  have hZ := waiting_ae_time Dᶜ (Ioo b c) hz
  refine (essSup_le_of_ae_le (ENNReal.ofReal M * volume D) ?_).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)
  filter_upwards [hB, hZ] with t htB htZ
  change (∫⁻ x, ENNReal.ofReal (v (x, t)) ∂volume.restrict univ) ≤ _
  rw [Measure.restrict_univ]
  conv_lhs => rw [← Measure.restrict_add_restrict_compl (μ := (volume : Measure (Space n))) hD]
  rw [lintegral_add_measure,
    lintegral_congr_ae (g := fun _ => 0) (htZ.mono fun x hx => by rw [hx, ENNReal.ofReal_zero]),
    lintegral_zero, add_zero]
  calc
    _ ≤ ∫⁻ _ : Space n, ENNReal.ofReal M ∂volume.restrict D :=
      lintegral_mono_ae (htB.mono fun _ hx => ENNReal.ofReal_le_ofReal hx)
    _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ]

/-- The KP clock yields finite-horizon exterior support from zero prehistory. -/
private theorem waiting_exterior_support {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (h₂ : 2 < p.val)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (v f : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) (b c : ℝ) (hbc : b < c) :
    (@PParabolic.Coefficient.IsWeakSolutionWith n p A
      (Set.univ : Set (Space n × ℝ)) v G f) →
    (∀ᵐ z ∂volume.restrict (Set.univ : Set (Space n × ℝ)), 0 ≤ v z) →
    MemLp v ∞ (volume.restrict (Set.univ : Set (Space n × ℝ))) →
    (∀ᵐ z ∂volume.restrict (Set.univ : Set (Space n × ℝ)), 0 ≤ f z) →
    HasCompactSupport f →
    (∀ᵐ z ∂volume.restrict (Set.univ ×ˢ Iio b), v z = 0 ∧ f z = 0) →
    ∃ R : ℝ, 0 < R ∧
      (∀ᵐ z ∂volume.restrict (spaceTimeCylinder ((euclideanBall R)ᶜ) b c), v z = 0) ∧
      essSup (sliceMass (Set.univ : Set (Space n)) v) (volume.restrict (Ioo b c)) < ⊤ := by
  intro hv hv₀ hvBound _ hfcomp hpast
  rw [Measure.restrict_univ] at hv₀ hvBound
  have hν := IsPStructure.ν_pos (p := p) (ν := ν) (Λ := Λ) (𝒜 := A)
  have hΛ := IsPStructure.Λ_pos (p := p) (ν := ν) (Λ := Λ) (𝒜 := A)
  obtain ⟨κ, hκ, hprop⟩ := Propagation.exists_finitePropagationAt n hn p h₂ hν hΛ
  have hnorm := hvBound.eLpNorm_lt_top
  rw [eLpNorm_exponent_top hvBound.aestronglyMeasurable] at hnorm
  obtain ⟨M₀, hM₀⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.mp hnorm
  let M : ℝ := (M₀ : ℝ) + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hvM : ∀ᵐ z ∂volume, v z ≤ M := by
    filter_upwards [hM₀] with z hz
    exact (le_abs_self (v z)).trans (by
      rw [← Real.norm_eq_abs]
      exact (show ‖v z‖ ≤ (M₀ : ℝ) from hz).trans (le_add_of_nonneg_right zero_le_one))
  have hbounds : ∀ᵐ z ∂volume, 0 ≤ v z ∧ v z ≤ M := hv₀.and hvM
  let s := b - 1
  have hsb : s < b := sub_lt_self _ zero_lt_one
  have hsc : s < c := hsb.trans hbc
  let d := κ * M ^ (2 - p.val)
  have hd : 0 < d := mul_pos hκ (Real.rpow_pos_of_pos hM _)
  -- Use one radius whose propagation clock reaches the top of the slab.
  let r := ((c - s) / d) ^ p.val⁻¹
  have hrbase := div_pos (sub_pos.mpr hsc) hd
  have hr : 0 < r := Real.rpow_pos_of_pos hrbase _
  have hclock : s + κ * M ^ (2 - p.val) * r ^ p.val = c := by
    change s + d * (((c - s) / d) ^ p.val⁻¹) ^ p.val = c
    rw [Real.rpow_inv_rpow hrbase.le (zero_lt_one.trans p.one_lt).ne',
      mul_comm d, div_mul_cancel₀ _ hd.ne', add_sub_cancel]
  have hcont : Continuous fun z : Space n × ℝ => spatialLength z.1 := by
    simp only [Analysis.spatialLength_eq_norm, ← HilbertVec.ofVecL_apply]
    exact ((HilbertVec.ofVecL n).continuous.comp continuous_fst).norm
  obtain ⟨L, hL⟩ := (hfcomp.image hcont).bddAbove
  have hL' {z : Space n × ℝ} (hz : z ∈ tsupport f) : spatialLength z.1 ≤ L :=
    hL (mem_image_of_mem _ hz)
  -- The radius-r ball around every exterior center misses the source support.
  let R := max L 0 + r
  have hR : 0 < R := add_pos_of_nonneg_of_pos (le_max_right _ _) hr
  have htriangle (x y : Space n) : spatialLength x ≤ spatialLength (x - y) + spatialLength y := by
    simp only [Analysis.spatialLength_eq_norm, ← HilbertVec.ofVecL_apply, map_sub]
    exact norm_le_norm_sub_add _ _
  let E := (euclideanBall (n := n) R)ᶜ
  let B := fun x : E => quantitativePhysicalBall x.val (r / 2)
  have hlocal (x : E) :
      ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (B x) b c), v z = 0 := by
    let D := quantitativePhysicalBall x.val r
    have hD := isOpen_quantitativePhysicalBall x.val r
    let Q := spaceTimeCylinder D s c
    have hQ : IsOpen Q := hD.prod isOpen_Ioo
    have hfQ (z : Space n × ℝ) (hz : z ∈ Q) : f z = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hz'
      have hx : R ≤ spatialLength x.val := le_of_not_gt x.property
      have hy : spatialLength (z.1 - x.val) < r := hz.1
      have hxy : spatialLength (x.val - z.1) = spatialLength (z.1 - x.val) := by
        simp only [Analysis.spatialLength_eq_norm, ← HilbertVec.ofVecL_apply, map_sub, norm_sub_rev]
      have htri := htriangle x.val z.1
      rw [hxy] at htri
      have hzL := hL' hz'
      have hLR : L ≤ max L 0 := le_max_left _ _
      dsimp [R] at hx
      linarith only [hx, hy, htri, hzL, hLR]
    have hres := hv.restrict hQ (subset_univ Q)
    have hsub : PParabolic.Coefficient.IsWeakSubsolutionWith p A Q v G 0 := by
      refine ⟨⟨hres.1.isOpen, hres.1.localBochnerSobolev, hres.1.coherent,
        hres.1.integrableTests, MemLp.zero⟩, ?_⟩
      intro φ _
      have hEq : (fun z => f z * φ.val z) =ᵐ[volume.restrict Q] 0 := by
        filter_upwards [ae_restrict_mem hQ.measurableSet] with z hz
        simp only [hfQ z hz, zero_mul, Pi.zero_apply]
      simpa only [Pi.zero_apply, zero_mul] using
        ((hres.2 φ).trans (integral_congr_ae hEq)).le
    have htrace (ρ : ℝ) (hρ : 0 < ρ) (hρr : ρ < r) :
        Propagation.HasZeroInitialTrace (quantitativePhysicalBall x.val ρ) s c v := by
      apply waiting_zero_trace hsb hsc (hpast.mono fun _ hz => hz.1)
      refine (isOpen_quantitativePhysicalBall x.val ρ).measure_pos volume ⟨x.val, ?_⟩
      simpa only [quantitativePhysicalBall, mem_ofPred_eq, sub_self, Analysis.spatialLength_eq_norm,
        ← HilbertVec.ofVecL_apply, map_zero, norm_zero] using hρ
    have hz := hprop A x.val r M s c v G hr hM hsc hsub
      (ae_mono Measure.restrict_le_self hbounds) htrace
    rw [hclock, min_self] at hz
    exact ae_mono (Measure.restrict_mono (Set.prod_mono subset_rfl (Ioo_subset_Ioo_left hsb.le)) le_rfl) hz
  have hcover : E ⊆ ⋃ x, B x := by
    intro x hx
    refine mem_iUnion.mpr ⟨⟨x, hx⟩, ?_⟩
    simpa only [B, quantitativePhysicalBall, mem_ofPred_eq, sub_self, Analysis.spatialLength_eq_norm,
      ← HilbertVec.ofVecL_apply, map_zero, norm_zero] using half_pos hr
  obtain ⟨J, hJ, hcoverJ⟩ := (HereditarilyLindelofSpace.isLindelof E).elim_countable_subcover
    B (fun x => isOpen_quantitativePhysicalBall x.val _) hcover
  have : Countable J := hJ.to_subtype
  have hcover' : E ⊆ ⋃ x : J, B x.val := by simpa only [iUnion_subtype] using hcoverJ
  have hUnion : ∀ᵐ z ∂volume.restrict ((⋃ x : J, B x.val) ×ˢ Ioo b c), v z = 0 := by
    rw [iUnion_prod_const]
    exact (ae_restrict_iUnion_iff _ _).mpr fun x => hlocal x.val
  have hzero : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder E b c), v z = 0 :=
    ae_mono (Measure.restrict_mono (Set.prod_mono hcover' subset_rfl) le_rfl) hUnion
  exact ⟨R, hR, hzero, waiting_mass_bound (Analysis.isOpen_euclideanBall R).measurableSet
    (Analysis.isBounded_euclideanBall R).measure_lt_top hvM hzero⟩

/-- In dimension at least two and for p > 2, a bounded nonnegative structural whole-space weak
solution with nonnegative compactly supported source above the bottom and zero prehistory
vanishes outside a spatial ball almost everywhere on the finite interval and has essentially
bounded slice mass there. -/
theorem exists_waitingExteriorSupport {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (h₂ : 2 < p.val)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (v f : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) (b c : ℝ) (hbc : b < c) :
    (@PParabolic.Coefficient.IsWeakSolutionWith n p A
      (Set.univ : Set (Space n × ℝ)) v G f) →
    (∀ᵐ z ∂volume.restrict (Set.univ : Set (Space n × ℝ)), 0 ≤ v z) →
    MemLp v ∞ (volume.restrict (Set.univ : Set (Space n × ℝ))) →
    (∀ᵐ z ∂volume.restrict (Set.univ : Set (Space n × ℝ)), 0 ≤ f z) →
    HasCompactSupport f →
    tsupport f ⊆ {z | b < z.2} →
    (∀ᵐ z ∂volume.restrict (Set.univ ×ˢ Iio b), v z = 0 ∧ f z = 0) →
    ∃ R : ℝ, 0 < R ∧
      (∀ᵐ z ∂volume.restrict (spaceTimeCylinder ((euclideanBall R)ᶜ) b c), v z = 0) ∧
      essSup (sliceMass (Set.univ : Set (Space n)) v) (volume.restrict (Ioo b c)) < ⊤ := by
  intro hv hv₀ hvBound hf₀ hfcomp _ hpast
  exact waiting_exterior_support hn p h₂ ν Λ ν₁ A v f G b c hbc hv hv₀ hvBound hf₀ hfcomp hpast

open FunctionSpaces FunctionSpaces.Evolution
open FunctionSpaces.Internal (sourceMixedInclusion)
open Equation.LocalEnergy.Weak (HasEnergyOn)
open Equation.Internal.LocalEnergy.Weak (ae_timeMeasure_iff ae_spatial_sections map_timeMeasure)

private theorem growth_cylinder_measure_eq {n : ℕ} (D : Set (Space n)) (a c : ℝ) :
    cylinderMeasure D a c = volume.restrict (spaceTimeCylinder D a c) := by
  exact Measure.prod_restrict _ _

private theorem iUnion_euclidean_ball_add_nat {n : ℕ} (R : ℝ) :
    (⋃ k : ℕ, euclideanBall (n := n) (R + k)) = Set.univ := by
  apply eq_univ_of_forall
  intro x
  obtain ⟨k, hk⟩ := exists_nat_gt (spatialLength x - R)
  exact mem_iUnion.mpr ⟨k, by change spatialLength x < R + (k : ℝ); linarith⟩

private theorem waiting_memLp_of_ball {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    {w : Space n × ℝ → E} {q : ℝ≥0∞} {D : Set (Space n)} (hD : MeasurableSet D)
    {a c : ℝ} (hw : MemLp w q (cylinderMeasure D a c))
    (hz : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder Dᶜ a c), w z = 0) :
    MemLp w q (cylinderMeasure Set.univ a c) := by
  rw [growth_cylinder_measure_eq] at hw ⊢
  let μ : Measure (Space n × ℝ) := volume.restrict (spaceTimeCylinder Set.univ a c)
  let S : Set (Space n × ℝ) := Prod.fst ⁻¹' D
  have hS : MeasurableSet S := measurable_fst hD
  have hres : μ.restrict S = volume.restrict (spaceTimeCylinder D a c) := by
    rw [Measure.restrict_restrict hS]
    congr 1
    ext z
    simp [S, spaceTimeCylinder, and_comm]
  have hres' : μ.restrict Sᶜ = volume.restrict (spaceTimeCylinder Dᶜ a c) := by
    rw [Measure.restrict_restrict hS.compl]
    congr 1
    ext z
    simp [S, spaceTimeCylinder]
  have hi : MemLp (S.indicator w) q μ := (memLp_indicator_iff_restrict hS.nullMeasurableSet).mpr (hres.symm ▸ hw)
  apply hi.ae_eq
  have hz' := (ae_restrict_iff' (μ := μ) hS.compl).mp (hres'.symm ▸ hz)
  filter_upwards [hz'] with z hz'
  by_cases h : z ∈ S
  · rw [indicator_of_mem h]
  · rw [indicator_of_notMem h, hz' h]

set_option maxHeartbeats 1200000 in
private theorem waiting_supported_energy {n : ℕ} {p : Exponent} {A : StructureOperator n}
    {v f : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    {a c R : ℝ} (hac : a < c)
    (hv : @PParabolic.Coefficient.IsWeakSolutionWith n p A Set.univ v G f)
    (hvz : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (euclideanBall R)ᶜ a c), v z = 0) :
    HasEnergyOn p Set.univ a c v G ∧
      ∀ᵐ t ∂volume.restrict (Ioo a c), ∃ w : W10pFunction (Set.univ : Set (Space n)) p.q,
        (fun x => v (x,t)) =ᵐ[spatialMeasure Set.univ] w.toW1pFunction.toFun ∧
        (fun x i => G (x,t) i) =ᵐ[spatialMeasure Set.univ] w.toW1pFunction.grad := by
  let D (k : ℕ) := euclideanBall (n := n) (R + 1 + k)
  let K := closure (euclideanBall (n := n) R)
  have ho (k : ℕ) : IsOpen (D k) := Analysis.isOpen_euclideanBall _
  have hb (k : ℕ) : Bornology.IsBounded (D k) := Analysis.isBounded_euclideanBall _
  have hK : IsCompact K := (Analysis.isBounded_euclideanBall R).isCompact_closure
  have hKD (k : ℕ) : K ⊆ D k := by
    have hc : Continuous (spatialLength : Space n → ℝ) := by
      have he : (spatialLength : Space n → ℝ) = fun x => ‖(HilbertVec.ofVecL n) x‖ :=
        funext fun x => by rw [HilbertVec.ofVecL_apply, Analysis.spatialLength_eq_norm]
      rw [he]
      exact (HilbertVec.ofVecL n).continuous.norm
    have hcl : K ⊆ {x | spatialLength x ≤ R} :=
      closure_minimal (fun x hx => show spatialLength x ≤ R from le_of_lt hx)
        (isClosed_le hc continuous_const)
    intro x hx
    change spatialLength x < R + 1 + (k : ℝ)
    have h := hcl hx
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    exact h.trans_lt (by linarith)
  have hE (k : ℕ) : HasEnergyOn p (D k) a c v G :=
    hv.1.rawEnergy.2.2 (D k) (ho k) (hb k).isCompact_closure a c hac (subset_univ _)
  have hvzero : ∀ᵐ t ∂volume.restrict (Ioo a c), ∀ᵐ x ∂(volume : Measure (Space n)),
      x ∉ euclideanBall R → v (x,t) = 0 := by
    filter_upwards [waiting_ae_time (euclideanBall R)ᶜ (Ioo a c) hvz] with t ht
    exact (ae_restrict_iff' (Analysis.isOpen_euclideanBall R).measurableSet.compl).mp ht
  have hlocal (k : ℕ) : ∀ᵐ t ∂volume.restrict (Ioo a c),
      ∃ u : W1pFunction (D k) p.q, u.toFun = (fun x => v (x,t)) ∧ u.grad = (fun x i => G (x,t) i) := by
    obtain ⟨Z, _, hZ⟩ := HasEnergyOn.Internal.exists_profile (ho k) (hb k) (hE k)
    filter_upwards [hZ, (hE k).weakGradient] with t ht hw
    refine ⟨⟨fun x => v (x,t), fun x i => G (x,t) i,
      (Lp.memLp (Z t).val.fst).ae_eq ht.1, ?_, hw⟩, rfl, rfl⟩
    intro i
    exact ((Lp.memLp (Z t).val.snd).eval_piLp i).ae_eq (ht.2.fun_comp fun g => g i)
  have hgzero : ∀ᵐ t ∂volume.restrict (Ioo a c), ∀ᵐ x ∂(volume : Measure (Space n)),
      x ∉ K → G (x,t) = 0 := by
    filter_upwards [ae_all_iff.mpr hlocal, hvzero] with t ht htv
    have he (k : ℕ) : ∀ᵐ x ∂spatialMeasure (D k), x ∉ K → G (x,t) = 0 := by
      obtain ⟨u, hu, hg⟩ := ht k
      have h := FunctionSpaces.Internal.CompactSobolev.weakGradient_zero_off_closed p
        (ho k) hK.isClosed u.gradMemLp u.hasWeakGradient (by
          rw [hu]
          exact (show ∀ᵐ x ∂spatialMeasure (D k), x ∉ euclideanBall R → v (x,t) = 0 from
            ae_mono Measure.restrict_le_self htv).mono fun x hx hxK =>
            hx (fun h => hxK (subset_closure h)))
      filter_upwards [ae_all_iff.mpr h] with x hx hxK
      apply PiLp.ext
      intro i
      simpa only [hg, PiLp.zero_apply] using hx i hxK
    have he' := (ae_restrict_iUnion_iff D _).mpr he
    rw [show (⋃ k, D k) = Set.univ from iUnion_euclidean_ball_add_nat (R + 1),
      Measure.restrict_univ] at he'
    exact he'
  have hgout : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (D 0)ᶜ a c), G z = 0 := by
    rw [← growth_cylinder_measure_eq]
    change ∀ᵐ z ∂(spatialMeasure (D 0)ᶜ).prod (volume.restrict (Ioo a c)), G z = 0
    have hm : AEStronglyMeasurable G ((spatialMeasure (D 0)ᶜ).prod (volume.restrict (Ioo a c))) := by
      change AEStronglyMeasurable G (cylinderMeasure (D 0)ᶜ a c)
      rw [growth_cylinder_measure_eq]
      exact hv.1.rawEnergy.2.1.mono_measure (Measure.restrict_mono (subset_univ _) le_rfl)
    apply hm.ae_eq_mk.trans
    have hmeas : MeasurableSet {z | hm.mk G z = (0 : HilbertVec n)} :=
      measurableSet_eq_fun hm.stronglyMeasurable_mk.measurable measurable_const
    apply (Measure.ae_prod_iff_ae_ae hmeas).mpr
    apply (Measure.ae_ae_comm hmeas).mpr
    filter_upwards [hgzero, ae_spatial_sections hm.ae_eq_mk] with t ht ht'
    filter_upwards [ae_mono Measure.restrict_le_self ht, ht',
      ae_restrict_mem (ho 0).measurableSet.compl] with x hx hxeq hxD
    exact hxeq.symm.trans (hx (fun h => hxD (hKD 0 h)))
  have hvout : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (D 0)ᶜ a c), v z = 0 :=
    ae_mono (Measure.restrict_mono (Set.prod_mono
      (compl_subset_compl.mpr (subset_closure.trans (hKD 0))) subset_rfl) le_rfl) hvz
  have htrace : ∀ᵐ t ∂volume.restrict (Ioo a c), ∃ w : W10pFunction (Set.univ : Set (Space n)) p.q,
      (fun x => v (x,t)) =ᵐ[spatialMeasure Set.univ] w.toW1pFunction.toFun ∧
      (fun x i => G (x,t) i) =ᵐ[spatialMeasure Set.univ] w.toW1pFunction.grad := by
    filter_upwards [hlocal 0, hvzero, hgzero] with t ht htv htg
    obtain ⟨u, hu, hg⟩ := ht
    have hs : ∀ᵐ x ∂spatialMeasure (D 0), x ∉ K → u.toFun x = 0 := by
      rw [hu]
      exact (show ∀ᵐ x ∂spatialMeasure (D 0), x ∉ euclideanBall R → v (x,t) = 0 from
        ae_mono Measure.restrict_le_self htv).mono fun x hx hxK =>
        hx (fun h => hxK (subset_closure h))
    let w := FunctionSpaces.Internal.CompactSobolev.zeroExtension p (ho 0) hK (hKD 0) u hs
    have hvw : (fun x => v (x,t)) =ᵐ[spatialMeasure Set.univ] w.toFun := by
      simp only [spatialMeasure, Measure.restrict_univ]
      filter_upwards [htv] with x hx
      change v (x,t) = (D 0).indicator u.toFun x
      by_cases h : x ∈ D 0
      · rw [indicator_of_mem h, hu]
      · rw [indicator_of_notMem h]
        exact hx (fun e => h (hKD 0 (subset_closure e)))
    have hgw : (fun x i => G (x,t) i) =ᵐ[spatialMeasure Set.univ] w.grad := by
      simp only [spatialMeasure, Measure.restrict_univ]
      filter_upwards [htg] with x hx
      funext i
      change G (x,t) i = (D 0).indicator (fun y => u.grad y i) x
      by_cases h : x ∈ D 0
      · rw [indicator_of_mem h, hg]
      · rw [indicator_of_notMem h, hx (fun e => h (hKD 0 e)), PiLp.zero_apply]
    have hws : ∀ᵐ x ∂spatialMeasure Set.univ, x ∉ K → w.toFun x = 0 := by
      filter_upwards [hvw, ae_mono Measure.restrict_le_self htv] with x hx hxv hnot
      exact hx ▸ hxv (fun e => hnot (subset_closure e))
    obtain ⟨W, hW⟩ := FunctionSpaces.Internal.CompactSobolev.exists_w10p_of_compact_ae_support p
      isOpen_univ hK (subset_univ _) w hws
    exact ⟨W, hW ▸ hvw, hW ▸ hgw⟩
  refine ⟨⟨waiting_memLp_of_ball (ho 0).measurableSet (hE 0).value_memLp hvout,
    waiting_memLp_of_ball (ho 0).measurableSet (hE 0).gradient_memLp hgout, ?_⟩, htrace⟩
  filter_upwards [htrace] with t ht
  obtain ⟨w, hvw, hgw⟩ := ht
  exact FunctionSpaces.HasWeakGradientOn.Internal.congr_ae hvw.symm
    (fun i => hgw.symm.fun_comp fun g => g i) w.toW1pFunction.hasWeakGradient

set_option maxHeartbeats 1500000 in
private theorem growth_mixed_dual_eq_zero_of_smooth {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    {D : Set (Space n)} (hD : IsOpen D) (L : StrongDual ℝ (MixedGraph p hD))
    (hL : ∀ (φ : Space n → ℝ) (hs : ContDiff ℝ (⊤ : ℕ∞) φ)
      (hc : HasCompactSupport φ) (hDφ : tsupport φ ⊆ D),
      L ⟨WithLp.toLp 1 (Comparison.Internal.supportedSmoothMixedGraph p hD φ hs hc hDφ).val,
        (Comparison.Internal.supportedSmoothMixedGraph p hD φ hs hc hDφ).property⟩ = 0) :
    L = 0 := by
  have hpos (v : MixedGraph p hD) (hv : ∀ᵐ x ∂spatialMeasure D, 0 ≤ v.val.snd x) :
      L v = 0 := by
    obtain ⟨φ, hs, hc, hDφ, _, V, hV, hlim⟩ :=
      Dirichlet.Internal.Resolutivity.Dirichlet.source_positive_graph_smooth_density p hD v hv
    have hg : (fun k => L (V k)) = fun _ => 0 := by
      funext k
      rw [hV k]
      exact hL (φ k) (hs k) (hc k) (hDφ k)
    have hlim' := (L.continuous.tendsto v).comp hlim
    change Tendsto (fun k => L (V k)) atTop (𝓝 (L v)) at hlim'
    rw [hg] at hlim'
    exact tendsto_nhds_unique hlim' tendsto_const_nhds
  ext v
  let vpos := FunctionSpaces.Internal.sourceMixedPositivePart hn p hD v
  let vneg := FunctionSpaces.Internal.sourceMixedPositivePart hn p hD (-v)
  have hp := (FunctionSpaces.Internal.sourceMixedPositivePart_spec hn p hD v).1
  have hn := (FunctionSpaces.Internal.sourceMixedPositivePart_spec hn p hD (-v)).1
  have hid : vpos - vneg = v := by
    apply FunctionSpaces.Internal.sourceMixedInclusion_injective p hD
    rw [map_sub]
    apply Lp.ext
    have hneg : ((-v).val.snd : Space n → ℝ) =ᵐ[spatialMeasure D] fun x => -v.val.snd x :=
      Lp.coeFn_neg v.val.snd
    filter_upwards [Lp.coeFn_sub vpos.val.snd vneg.val.snd, hp, hn, hneg] with x hx hpx hnx hng
    change (vpos.val.snd-vneg.val.snd) x = v.val.snd x
    rw [hx, Pi.sub_apply]
    change vpos.val.snd x = _ at hpx
    change vneg.val.snd x = _ at hnx
    rw [hpx, hnx, hng]
    by_cases h : 0 ≤ v.val.snd x
    · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    · simp [max_eq_right (le_of_not_ge h), max_eq_left (neg_nonneg.mpr (le_of_not_ge h))]
  rw [← hid, map_sub, hpos vpos, hpos vneg, sub_zero, zero_apply]
  · exact hn.mono fun _ hx => hx ▸ le_max_right _ _
  · exact hp.mono fun _ hx => hx ▸ le_max_right _ _



set_option maxHeartbeats 1500000 in
private theorem growth_mixed_dual {n : ℕ} (p : Exponent) (hp : 2 ≤ p.val)
    {D : Set (Space n)} (hD : IsOpen D) (b c : ℝ)
    (f : Space n × ℝ → ℝ) (F : Space n × ℝ → HilbertVec n)
    (hf : MemLp f 2 (Equation.LocalEnergy.Weak.cylinderMeasure D b c))
    (hF : MemLp F p.dual.q (Equation.LocalEnergy.Weak.cylinderMeasure D b c)) :
    ∃ d : Time b c → StrongDual ℝ (MixedGraph p hD), MemLp d p.dual.q (timeMeasure b c) ∧
      ∀ᵐ t ∂timeMeasure b c, ∀ ψ : MixedGraph p hD,
        d t ψ = (∫ x in D, f (x,t.val) * ψ.val.snd x) -
          (∫ x in D, inner ℝ (F (x,t.val)) (ψ.val.fst.val.snd x)) := by
  obtain ⟨ft, Ft, hft, hFt⟩ :=
    Comparison.Internal.exists_mixed_coefficient_classes p hp D b c f F hf hF
  let _ : NormedAddCommGroup (MixedGraph p hD) := inferInstance
  let _ : NormedSpace ℝ (MixedGraph p hD) := FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
  let _ : NormedAddCommGroup (StrongDual ℝ (MixedGraph p hD)) := inferInstance
  let dualNormed : NormedSpace ℝ (StrongDual ℝ (MixedGraph p hD)) :=
    Existence.Internal.Resolutivity.Dirichlet.dd12ClmSpace (MixedGraph p hD) ℝ
  let _ : NormedSpace ℝ (StrongDual ℝ (MixedGraph p hD)) := dualNormed
  let A : ValueLp D →L[ℝ] StrongDual ℝ (MixedGraph p hD) :=
    FunctionSpaces.Internal.sourceMixedAdjoint p hD
  let B : Lp (HilbertVec n) p.dual.q (spatialMeasure D) →L[ℝ] StrongDual ℝ (MixedGraph p hD) :=
    Existence.Internal.Resolutivity.Dirichlet.dd12FluxDensityToDualLinearMap p hD
  refine ⟨fun t => A (ft t) - B (Ft t), ?_, ?_⟩
  · have hA : MemLp (fun t : Time b c => A (ft t)) p.dual.q (timeMeasure b c) :=
      @ContinuousLinearMap.comp_memLp (Time b c) (ValueLp D) (StrongDual ℝ (MixedGraph p hD))
        inferInstance p.dual.q (timeMeasure b c) inferInstance inferInstance
        ℝ ℝ inferInstance inferInstance inferInstance dualNormed (RingHom.id ℝ) inferInstance A ft
    have hB : MemLp (fun t : Time b c => B (Ft t)) p.dual.q (timeMeasure b c) :=
      @ContinuousLinearMap.comp_memLp (Time b c) (Lp (HilbertVec n) p.dual.q (spatialMeasure D))
        (StrongDual ℝ (MixedGraph p hD)) inferInstance p.dual.q (timeMeasure b c) inferInstance
        inferInstance ℝ ℝ inferInstance inferInstance inferInstance dualNormed (RingHom.id ℝ) inferInstance B Ft
    exact hA.sub hB
  · filter_upwards [hft, hFt] with t hs hg
    intro ψ
    change inner ℝ (ft t) ψ.val.snd -
        Analysis.Internal.fluxLpPairing p (Ft t) ψ.val.fst.val.snd = _
    rw [L2.inner_def, Analysis.Internal.fluxLpPairing_apply]
    apply congrArg₂ Sub.sub
    · apply integral_congr_ae
      filter_upwards [hs] with x hx
      rw [hx, Real.inner_apply, mul_comm]
    · apply integral_congr_ae
      filter_upwards [hg] with x hx
      rw [hx]



/-- The compact smooth test in the literal mixed graph. -/
private def growthSmoothMixedTest {n : ℕ} (p : Exponent) {D : Set (Space n)} (hD : IsOpen D)
    (ψ : Space n → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ D) : MixedGraph p hD :=
  ⟨WithLp.toLp 1 (Comparison.Internal.supportedSmoothMixedGraph p hD ψ hψ hcψ hsψ).val,
    (Comparison.Internal.supportedSmoothMixedGraph p hD ψ hψ hcψ hsψ).property⟩

private theorem growth_dense_mixed_inclusion {n : ℕ} (p : Exponent)
    {D : Set (Space n)} (hD : IsOpen D) : DenseRange (sourceMixedInclusion p hD) := by
  let j := sourceMixedInclusion p hD
  let K := j.range
  have hK : Kᗮ = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr fun g hg => ?_
    have hlocal : LocallyIntegrableOn (g : Space n → ℝ) D volume :=
      locallyIntegrableOn_of_locallyIntegrable_restrict ((Lp.memLp g).locallyIntegrable (by norm_num))
    have hz := hD.ae_eq_zero_of_integral_contDiff_smul_eq_zero hlocal (fun ψ hψ hcψ hsψ => by
      let w := growthSmoothMixedTest p hD ψ hψ hcψ hsψ
      have hw : (j w : Space n → ℝ) =ᵐ[spatialMeasure D] ψ :=
        ((hψ.continuous.memLp_of_hasCompactSupport hcψ).restrict D).coeFn_toLp
      have horth : inner ℝ (j w) g = 0 := (K.mem_orthogonal g).mp hg _ ⟨w, rfl⟩
      rw [L2.inner_def] at horth
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := D)
        (fun x hx => by rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hsψ h)), zero_smul])]
      exact (integral_congr_ae (hw.mono fun x hx => by
        rw [Real.inner_apply, hx, smul_eq_mul, mul_comm])).symm.trans horth)
    apply Lp.ext
    filter_upwards [ae_restrict_of_ae hz, ae_restrict_mem hD.measurableSet,
      Lp.coeFn_zero ℝ 2 (spatialMeasure D)] with x hx hmem hzero
    exact (hx hmem).trans hzero.symm
  have hKt : K.topologicalClosure = ⊤ := by
    rw [← K.orthogonal_orthogonal_eq_closure, hK, Submodule.bot_orthogonal_eq_top]
  intro x
  change x ∈ closure (K : Set (ValueLp D))
  rw [← Submodule.topologicalClosure_coe, hKt]
  exact Submodule.mem_top

set_option maxHeartbeats 900000 in
private theorem growth_mixed_derivative {n : ℕ} (hn : 1 ≤ n) {p : Exponent}
    {D : Set (Space n)} (hD : IsOpen D) {b c : ℝ}
    {u f : Space n × ℝ → ℝ} {F : Space n × ℝ → HilbertVec n}
    (htensor : ∀ (ψ : Space n → ℝ), ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ D → ∀ (η : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η →
        tsupport η ⊆ Ioo b c →
        (∫ τ : Time b c, (∫ x in D, u (x,τ.val) * ψ x) * deriv η τ.val ∂timeMeasure b c) =
          -(∫ τ : Time b c, ((∫ x in D, f (x,τ.val) * ψ x) -
            (∫ x in D, inner ℝ (F (x,τ.val)) (smoothSpatialGradient ψ x))) *
            η τ.val ∂timeMeasure b c))
    {V : Time b c → ValueLp D} (hV : MemLp V ∞ (timeMeasure b c))
    (hVraw : ∀ᵐ t ∂timeMeasure b c, (V t : Space n → ℝ) =ᵐ[spatialMeasure D]
      fun x => u (x, t.val))
    {d : Time b c → StrongDual ℝ (MixedGraph p hD)}
    (hd : MemLp d p.dual.q (timeMeasure b c))
    (hdraw : ∀ᵐ t ∂timeMeasure b c, ∀ ψ : MixedGraph p hD,
      d t ψ = (∫ x in D, f (x,t.val) * ψ.val.snd x) -
        (∫ x in D, inner ℝ (F (x,t.val)) (ψ.val.fst.val.snd x))) :
    HasEnergyDerivative (sourceMixedInclusion p hD) V d := by
  let j := sourceMixedInclusion p hD
  let E := MixedGraph p hD
  let _ : NormedSpace ℝ E := FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
  let _ : NormedSpace ℝ (StrongDual ℝ E) := ContinuousLinearMap.toNormedSpace
    (𝕜 := ℝ) (𝕜₂ := ℝ) (E := E) (F := ℝ) (𝕜' := ℝ)
  let J := FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j
  intro w η hη hcη hsη
  have hiV : Integrable (fun t : Time b c => deriv η t.val • J (V t)) (timeMeasure b c) :=
    ((J.comp_memLp' hV).integrable le_top).smul_of_top_right
      (FunctionSpaces.Internal.Evolution.memLp_time_restriction (hη.continuous_deriv (by simp)) ∞)
  have hid : Integrable (fun t : Time b c => η t.val • d t) (timeMeasure b c) :=
    (hd.integrable p.dual.q_one_lt.le).smul_of_top_right
      (FunctionSpaces.Internal.Evolution.memLp_time_restriction hη.continuous ∞)
  let L : StrongDual ℝ E := ∫ t : Time b c, deriv η t.val • J (V t) ∂timeMeasure b c
  let R : StrongDual ℝ E := ∫ t : Time b c, η t.val • d t ∂timeMeasure b c
  have hL (ψ : E) : L ψ = ∫ t, inner ℝ (V t) (j ψ) * deriv η t.val ∂timeMeasure b c := by
    change (∫ t : Time b c, deriv η t.val • J (V t) ∂timeMeasure b c) ψ = _
    rw [ContinuousLinearMap.integral_apply hiV]
    apply integral_congr_ae
    filter_upwards with t
    change deriv η t.val * J (V t) ψ = _
    rw [FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual_apply, mul_comm]
  have hR (ψ : E) : R ψ = ∫ t, d t ψ * η t.val ∂timeMeasure b c := by
    change (∫ t : Time b c, η t.val • d t ∂timeMeasure b c) ψ = _
    rw [ContinuousLinearMap.integral_apply hid]
    apply integral_congr_ae
    exact ae_of_all _ fun t => mul_comm (η t.val) (d t ψ)
  have hz : L + R = 0 := by
    apply growth_mixed_dual_eq_zero_of_smooth hn p hD
    intro ψ hψ hcψ hsψ
    let W := growthSmoothMixedTest p hD ψ hψ hcψ hsψ
    change (L + R) W = _
    have hW : (j W : Space n → ℝ) =ᵐ[spatialMeasure D] ψ :=
      ((hψ.continuous.memLp_of_hasCompactSupport hcψ).restrict D).coeFn_toLp
    have hWg : (W.val.fst.val.snd : Space n → HilbertVec n) =ᵐ[spatialMeasure D]
        smoothSpatialGradient ψ :=
      (FunctionSpaces.Internal.memLp_smoothSpatialGradient p hψ hcψ).coeFn_toLp
    have hleft : L W = ∫ t : Time b c,
        (∫ x in D, u (x, t.val) * ψ x) * deriv η t.val ∂timeMeasure b c := by
      rw [hL]
      apply integral_congr_ae
      filter_upwards [hVraw] with t ht
      congr 1
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [ht, hW] with x hx hwx
      rw [Real.inner_apply, hx, hwx, mul_comm]
    have hright : R W = ∫ t : Time b c,
        ((∫ x in D, f (x, t.val) * ψ x) -
          (∫ x in D, inner ℝ (F (x,t.val)) (smoothSpatialGradient ψ x))) *
        η t.val ∂timeMeasure b c := by
      rw [hR]
      apply integral_congr_ae
      filter_upwards [hdraw] with t ht
      rw [ht W]
      congr 1
      exact congrArg₂ Sub.sub
        (integral_congr_ae (hW.mono fun x hx => congrArg (f (x,t.val) * ·) hx))
        (integral_congr_ae (hWg.mono fun x hx => congrArg (inner ℝ (F (x,t.val))) hx))
    rw [add_apply, hleft, hright,
      htensor ψ hψ hcψ hsψ η hη hcη hsη, neg_add_cancel]
  have hz' := DFunLike.congr_fun hz w
  rw [add_apply, hL, hR, zero_apply] at hz'
  exact eq_neg_of_add_eq_zero_left hz'

private theorem growth_coherent_profiles
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {n : ℕ} (p : Exponent) {D : Set (Space n)} (hD : IsOpen D)
    {Z : X → SobolevZero p hD} {U : X → ValueLp D}
    (hZ : MemLp Z p.q μ) (hU : MemLp U p.q μ)
    (h : ∀ᵐ t ∂μ, ((Z t).val.fst : Space n → ℝ) =ᵐ[spatialMeasure D] U t) :
    ∃ V : X → MixedGraph p hD, MemLp V p.q μ ∧
      ∀ᵐ t ∂μ, (V t).val.fst = Z t ∧ FunctionSpaces.Internal.sourceMixedInclusion p hD (V t) = U t := by
  classical
  let L := MixedGraph p hD
  let F (t : X) := WithLp.toLp 1 (Z t, U t)
  have he : ∀ᵐ t ∂μ, F t ∈ L := h
  let V (t : X) : L := if ht : F t ∈ L then ⟨F t, ht⟩ else 0
  have heq : (fun t => (V t).val) =ᵐ[μ] F := by
    filter_upwards [he] with t ht
    simp only [V, dif_pos ht]
  have hF : MemLp F p.q μ := memLp_prodLp_iff.mpr ⟨hZ, hU⟩
  have hval : MemLp (fun t => (V t).val) p.q μ := hF.ae_eq heq.symm
  have hn : ∀ᵐ t ∂μ, ‖V t‖ = ‖(V t).val‖ := ae_of_all _ fun _ => rfl
  have hVm := Topology.IsEmbedding.subtypeVal.aestronglyMeasurable_comp_iff.mp
    hval.aestronglyMeasurable
  refine ⟨V, hval.congr_norm hVm (hn.mono fun _ hz => hz.symm), ?_⟩
  filter_upwards [heq] with t ht
  change (V t).val.fst = Z t ∧ (V t).val.snd = U t
  rw [ht]
  exact ⟨rfl, rfl⟩



local instance growthSobolevPairNorm {n : ℕ} (p : Exponent) (D : Set (Space n)) :
    NormedAddCommGroup (SobolevLpPair p D) := WithLp.instProdNormedAddCommGroup _ _ _

local instance growthZeroTraceNorm {n : ℕ} (p : Exponent) {D : Set (Space n)} (hD : IsOpen D) :
    NormedAddCommGroup (ZeroTraceClass p hD) := Submodule.normedAddCommGroup (zeroTraceGraph p hD)

local instance growthMixedGraphNorm {n : ℕ} (p : Exponent) {D : Set (Space n)} (hD : IsOpen D) :
    NormedAddCommGroup (MixedGraph p hD) := Submodule.normedAddCommGroup (MixedGraph p hD)

set_option maxHeartbeats 1000000 in
private theorem growth_raw_mixed_profile {n : ℕ} (p : Exponent) (hp : 2 ≤ p.val)
    {D : Set (Space n)} (hD : IsOpen D) {a c : ℝ}
    {v : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hE : HasEnergyOn p D a c v G)
    (htrace : ∀ᵐ t ∂volume.restrict (Ioo a c), ∃ w : W10pFunction D p.q,
        (fun x => v (x,t)) =ᵐ[spatialMeasure D] w.toW1pFunction.toFun ∧
        (fun x i => G (x,t) i) =ᵐ[spatialMeasure D] w.toW1pFunction.grad)
    (h2 : ∃ C : ℝ, ∀ᵐ t ∂volume.restrict (Ioo a c),
      MemLp (fun x => v (x,t)) 2 (spatialMeasure D) ∧ (∫ x in D, (v (x,t))^2) ≤ C) :
    ∃ Z : Time a c → MixedGraph p hD,
      MemLp Z p.q (timeMeasure a c) ∧
      MemLp (fun t => sourceMixedInclusion p hD (Z t)) ∞ (timeMeasure a c) ∧
      ∀ᵐ t ∂timeMeasure a c,
        (sourceMixedInclusion p hD (Z t) : Space n → ℝ) =ᵐ[spatialMeasure D] (fun x => v (x,t.val)) ∧
        ((Z t).val.fst.val.snd : Space n → HilbertVec n) =ᵐ[spatialMeasure D] (fun x => G (x,t.val)) := by
  obtain ⟨C, hC⟩ := h2
  have hv2 := Comparison.Internal.Necessity.memLp_two_of_uniform_slice_square_bound D a c v
    hE.value_memLp.aestronglyMeasurable C hC
  obtain ⟨V, hV, hVs⟩ := Comparison.Internal.exists_l2_dual_time_profile p hp D a c v hv2
  obtain ⟨Y, hY, hYs⟩ := Existence.Internal.exists_raw_zeroTrace_profile p D hD a c v G
    hE.value_memLp hE.gradient_memLp htrace
  have hVbound : MemLp V ∞ (timeMeasure a c) := by
    refine memLp_top_of_bound hV.aestronglyMeasurable (|C| + 1) ?_
    filter_upwards [hVs, ae_timeMeasure_iff.mpr hC] with t ht htC
    have hsq : ‖V t‖ ^ 2 ≤ C := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine le_trans (le_of_eq ?_) htC.2
      apply integral_congr_ae
      filter_upwards [ht] with x hx
      rw [Real.inner_apply, hx, pow_two]
    have hC' := le_abs_self C
    have hb := abs_nonneg C
    nlinarith only [hsq, hC', hb, sq_nonneg (‖V t‖ - 1)]
  obtain ⟨Z, hZ, hZs⟩ := growth_coherent_profiles p hD hY (hVbound.mono_exponent le_top) (by
    filter_upwards [hVs, hYs] with t ht hyt
    exact hyt.1.trans ht.symm)
  refine ⟨Z, hZ, hVbound.ae_eq (hZs.mono fun _ h => h.2.symm), ?_⟩
  filter_upwards [hVs, hZs, hYs] with t ht hzt hyt
  rw [hzt.1]
  exact ⟨hzt.2 ▸ ht, hyt.2⟩

set_option maxHeartbeats 1200000 in
private theorem growth_closed_path {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (hp : 2 ≤ p.val)
    {ν Λ : ℝ} (A : StructureOperator n) [IsPStructure p ν Λ A]
    {D : Set (Space n)} (hD : IsOpen D) {a c : ℝ} (hac : a < c)
    {v f : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hv : @PParabolic.Coefficient.IsWeakSolutionWith n p A (spaceTimeCylinder D a c) v G f)
    (hE : HasEnergyOn p D a c v G)
    (htrace : ∀ᵐ t ∂volume.restrict (Ioo a c), ∃ w : W10pFunction D p.q,
        (fun x => v (x,t)) =ᵐ[spatialMeasure D] w.toW1pFunction.toFun ∧
        (fun x i => G (x,t) i) =ᵐ[spatialMeasure D] w.toW1pFunction.grad)
    (h2 : ∃ C : ℝ, ∀ᵐ t ∂volume.restrict (Ioo a c),
      MemLp (fun x => v (x,t)) 2 (spatialMeasure D) ∧ (∫ x in D, (v (x,t))^2) ≤ C)
    (hf : MemLp f 2 (cylinderMeasure D a c)) :
    ∃ (U : HPath D a c)
      (Z : Time a c → MixedGraph p hD)
      (d : Time a c → StrongDual ℝ (MixedGraph p hD)),
      MemLp Z p.q (timeMeasure a c) ∧ MemLp d p.dual.q (timeMeasure a c) ∧
      HasEnergyDerivative (sourceMixedInclusion p hD) U.interior d ∧
      (∀ᵐ t ∂timeMeasure a c, sourceMixedInclusion p hD (Z t) = U.interior t ∧
        IsIdentifiedSlice v U (Time.toClosed t) ∧
        ((Z t).val.fst.val.snd : Space n → HilbertVec n) =ᵐ[spatialMeasure D]
          fun x => G (x,t.val)) := by
  let _ : NormedSpace ℝ (MixedGraph p hD) := FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
  let j : MixedGraph p hD →L[ℝ] ValueLp D := sourceMixedInclusion p hD
  obtain ⟨Z, hZ, hUbound, hZs⟩ := growth_raw_mixed_profile p hp hD hE htrace h2
  have hZv := hZs.mono fun _ ht => ht.1
  have hμ : cylinderMeasure D a c ≤ volume := by
    rw [growth_cylinder_measure_eq]
    exact Measure.restrict_le_self
  have hF := PParabolic.Coefficient.memLp_flux p (ν := ν) (Λ := Λ) A hμ hE.gradient_memLp
  obtain ⟨d, hd, hdv⟩ := growth_mixed_dual p hp hD a c f (fun z => A z (G z)) hf hF
  have hder : HasEnergyDerivative j (fun t => j (Z t)) d :=
    @growth_mixed_derivative n hn p D hD a c v f (fun z => A z (G z))
      (hv.integral_tensor_identity (ν := ν) (Λ := Λ)) (fun t => j (Z t)) hUbound hZv d hd hdv
  obtain ⟨U, ⟨hU, _⟩, _⟩ :=
    existsUnique_fullEnergyPath j (FunctionSpaces.Internal.sourceMixedInclusion_injective p hD)
      (growth_dense_mixed_inclusion p hD) p a c hac Z d hZ hd hUbound hder
  have hUder : HasEnergyDerivative j (HPath.interior (D := D) U) d := by
    intro w η hη hcη hsη
    refine (integral_congr_ae ?_).trans (hder w η hη hcη hsη)
    filter_upwards [hU] with t ht
    exact congrArg (fun x : ValueLp D => inner ℝ x (j w) * deriv η t.val) ht.symm
  refine ⟨U, Z, d, hZ, hd, hUder, ?_⟩
  filter_upwards [hU, hZs] with t ht htz
  refine ⟨ht, ?_, htz.2⟩
  change (fun x => v (x,t.val)) =ᵐ[spatialMeasure D] (U (Time.toClosed t) : Space n → ℝ)
  rw [← ht]
  exact htz.1.symm

private theorem growth_source_memLp_two {n : ℕ} {a c : ℝ} {f : Space n × ℝ → ℝ}
    (hf : MemLp f ∞ (volume.restrict (spaceTimeCylinder Set.univ a c)))
    (hcomp : HasCompactSupport f) : MemLp f 2 (cylinderMeasure Set.univ a c) := by
  rw [growth_cylinder_measure_eq]
  let μ : Measure (Space n × ℝ) := volume.restrict (spaceTimeCylinder Set.univ a c)
  let K := tsupport f
  let : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.mpr
    ((Measure.restrict_le_self (μ := (volume : Measure (Space n × ℝ)))) K |>.trans_lt
      hcomp.measure_lt_top).ne
  have h := (hf.restrict K).mono_exponent (show (2 : ℝ≥0∞) ≤ ∞ from le_top)
  exact ((memLp_indicator_iff_restrict (isClosed_tsupport (f := f)).measurableSet.nullMeasurableSet).mpr h).ae_eq
    (ae_of_all _ fun z => by
      by_cases hz : z ∈ K
      · rw [indicator_of_mem hz]
      · rw [indicator_of_notMem hz, image_eq_zero_of_notMem_tsupport hz])

private theorem waiting_uniform_slice_square {n : ℕ} {a c R : ℝ} {v : Space n × ℝ → ℝ}
    (hv : MemLp v ∞ (volume : Measure (Space n × ℝ)))
    (hz : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (euclideanBall R)ᶜ a c), v z = 0) :
    ∃ C : ℝ, ∀ᵐ t ∂volume.restrict (Ioo a c),
      MemLp (fun x => v (x,t)) 2 (spatialMeasure Set.univ) ∧
      (∫ x in Set.univ, (v (x,t)) ^ 2) ≤ C := by
  let D := euclideanBall (n := n) R
  let M := lpNorm v ∞ (volume : Measure (Space n × ℝ))
  have hD := (Analysis.isOpen_euclideanBall (n := n) R).measurableSet
  have hfin := (Analysis.isBounded_euclideanBall (n := n) R).measure_lt_top (μ := volume)
  let : IsFiniteMeasure (spatialMeasure D) := isFiniteMeasure_restrict.mpr hfin.ne
  refine ⟨M ^ 2 * (volume D).toReal, ?_⟩
  have hm : AEStronglyMeasurable v (volume.restrict (spaceTimeCylinder Set.univ a c)) :=
    hv.aestronglyMeasurable.restrict
  rw [← growth_cylinder_measure_eq] at hm
  have hms := hm.prodMk_right
  have hbound := waiting_ae_time Set.univ (Ioo a c) (ae_mono Measure.restrict_le_self
    (ae_le_lpNorm_exponent_top hv))
  filter_upwards [hbound, hms, waiting_ae_time Dᶜ (Ioo a c) hz] with t ht htm htz
  have hvb : MemLp (fun x => v (x,t)) ∞ (spatialMeasure D) := by
    refine memLp_top_of_bound (htm.mono_measure ?_) M (ae_mono ?_ ht)
    all_goals exact Measure.restrict_mono (subset_univ _) le_rfl
  have hv2 : MemLp (fun x => v (x,t)) 2 (spatialMeasure D) := hvb.mono_exponent le_top
  have hzero := (ae_restrict_iff' hD.compl).mp htz
  have heq : D.indicator (fun x => v (x,t)) =ᵐ[volume] (fun x => v (x,t)) := by
    filter_upwards [hzero] with x hx
    by_cases h : x ∈ D
    · exact indicator_of_mem h _
    · rw [indicator_of_notMem h, hx h]
  refine ⟨(((memLp_indicator_iff_restrict hD.nullMeasurableSet).mpr hv2).ae_eq heq).restrict _, ?_⟩
  have heq' : (fun x => (D.indicator (fun x => v (x,t)) x) ^ 2) =ᵐ[volume]
      (fun x => v (x,t) ^ 2) := heq.fun_comp (· ^ (2 : ℕ))
  rw [Measure.restrict_univ, ← integral_congr_ae heq']
  have he : (fun x => (D.indicator (fun x => v (x,t)) x) ^ 2) =
      D.indicator (fun x => v (x,t) ^ 2) := by
    funext x
    by_cases h : x ∈ D <;> simp [h]
  rw [he, integral_indicator hD]
  have hconst : (∫ _ : Space n, M ^ 2 ∂spatialMeasure D) = M ^ 2 * (volume D).toReal := by
    rw [integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul, mul_comm]
  rw [← hconst]
  apply integral_mono_ae hv2.integrable_sq (integrable_const _)
  filter_upwards [show ∀ᵐ x ∂spatialMeasure D, ‖v (x,t)‖ ≤ M from
    ae_mono (Measure.restrict_mono (subset_univ _) le_rfl) ht] with x hx
  rw [← sq_abs, ← Real.norm_eq_abs]
  exact pow_le_pow_left₀ (norm_nonneg _) hx 2

private def growthRestrictValue {n : ℕ} (D : Set (Space n)) :
    ValueLp (Set.univ : Set (Space n)) →L[ℝ] ValueLp D :=
  Lp.LpToLpOfMeasureLeSMul (c := 1) ENNReal.one_ne_top (by
    simp only [one_smul, spatialMeasure, Measure.restrict_univ]
    exact Measure.restrict_le_self)

private theorem growth_restrict_value_ae {n : ℕ} (D : Set (Space n))
    (u : ValueLp (Set.univ : Set (Space n))) :
    (growthRestrictValue D u : Space n → ℝ) =ᵐ[spatialMeasure D] u :=
  Lp.coeFn_LpToLpOfMeasureLeSMul _ _ _

open FunctionSpaces.Internal.Evolution (closedTime_path_eq_of_ae_eq)

private theorem waiting_identified_closed_slices {n : ℕ} {a c : ℝ} (hac : a < c)
    {v v₀ : Space n × ℝ → ℝ}
    (hv₀ : IsWholeSpaceSliceRepresentative v v₀) (U : HPath Set.univ a c)
    (hU : ∀ᵐ t ∂timeMeasure a c, IsIdentifiedSlice v U (Time.toClosed t)) :
    ∀ t : ClosedTime a c, IsIdentifiedSlice v₀ U t := by
  intro t
  have he (k : ℕ) :
      (fun x => v₀ (x,t.val)) =ᵐ[spatialMeasure (euclideanBall (0 + (k : ℝ)))]
        (U t : Space n → ℝ) := by
    let D : Set (Space n) := euclideanBall (0 + (k : ℝ))
    by_cases hk : k = 0
    · have hD : D = ∅ := by
        ext x
        simp [D, hk, euclideanBall, Analysis.spatialLength_eq_norm, not_lt_of_ge (norm_nonneg _)]
      change (fun x => v₀ (x,t.val)) =ᵐ[spatialMeasure D] (U t : Space n → ℝ)
      simp [hD, spatialMeasure, Filter.EventuallyEq]
    obtain ⟨P, hP, hP₀⟩ := hv₀.2 (0 + (k : ℝ)) (by rw [zero_add]; exact_mod_cast Nat.pos_of_ne_zero hk) a c hac
    let Q : HPath D a c := ⟨fun s => growthRestrictValue D (U s),
      (growthRestrictValue D).continuous.comp U.continuous⟩
    have hPQ : P = Q := by
      apply closedTime_path_eq_of_ae_eq hac
      filter_upwards [hP, hU] with τ hτP hτU
      apply Lp.ext
      exact hτP.symm.trans ((hτU.filter_mono (ae_mono (Measure.restrict_mono (subset_univ D) le_rfl))).trans
        (growth_restrict_value_ae D (U (Time.toClosed τ))).symm)
    have h := hP₀ t
    rw [hPQ] at h
    exact h.trans (growth_restrict_value_ae D (U t))
  have hall := (ae_restrict_iUnion_iff (fun k : ℕ => euclideanBall (0 + (k : ℝ))) _).mpr he
  rw [iUnion_euclidean_ball_add_nat] at hall
  exact hall

private theorem growth_lintegral_square {n : ℕ} {D : Set (Space n)} (u : ValueLp D) :
    (∫⁻ x, ENNReal.ofReal ((u x) ^ 2) ∂spatialMeasure D) = ENNReal.ofReal (‖u‖ ^ 2) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (Lp.memLp u).integrable_sq
    (ae_of_all _ fun x => sq_nonneg (u x)), ← real_inner_self_eq_norm_sq, L2.inner_def]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    change (u x) ^ 2 = inner ℝ (u x) (u x)
    rw [Real.inner_apply, pow_two]

private theorem waiting_mass_sup_closed {n : ℕ} {a c R : ℝ} (hac : a < c)
    {v v₀ : Space n × ℝ → ℝ} (U : HPath (Set.univ : Set (Space n)) a c)
    (hU : ∀ᵐ t ∂timeMeasure a c, IsIdentifiedSlice v U (Time.toClosed t))
    (h₀ : ∀ t : ClosedTime a c, IsIdentifiedSlice v₀ U t)
    (hz : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (euclideanBall R)ᶜ a c), v z = 0) :
    (⨆ t : ClosedTime a c, sliceMass Set.univ v₀ t.val) < ⊤ := by
  let D := euclideanBall (n := n) R
  let Q : HPath Dᶜ a c := ⟨fun t => growthRestrictValue Dᶜ (U t),
    (growthRestrictValue Dᶜ).continuous.comp U.continuous⟩
  have hQ : Q = 0 := by
    apply closedTime_path_eq_of_ae_eq hac
    filter_upwards [hU, ae_timeMeasure_iff.mpr (waiting_ae_time Dᶜ (Ioo a c) hz)] with t ht ht'
    apply Lp.ext
    have h := ht.filter_mono (ae_mono (Measure.restrict_mono (subset_univ Dᶜ) le_rfl))
    exact (growth_restrict_value_ae Dᶜ (U (Time.toClosed t))).trans
      (h.symm.trans ((show (fun x => v (x,t.val)) =ᵐ[spatialMeasure Dᶜ] 0 from ht').trans
        (Lp.coeFn_zero ℝ 2 (spatialMeasure Dᶜ)).symm))
  have hz' (t : ClosedTime a c) : (fun x => v₀ (x,t.val)) =ᵐ[spatialMeasure Dᶜ] 0 := by
    have he := growth_restrict_value_ae Dᶜ (U t)
    change (Q t : Space n → ℝ) =ᵐ[spatialMeasure Dᶜ] U t at he
    rw [hQ] at he
    exact ((h₀ t).filter_mono (ae_mono (Measure.restrict_mono (subset_univ Dᶜ) le_rfl))).trans
      (he.symm.trans (Lp.coeFn_zero ℝ 2 (spatialMeasure Dᶜ)))
  have hD := (Analysis.isOpen_euclideanBall (n := n) R).measurableSet
  have hfin := (Analysis.isBounded_euclideanBall (n := n) R).measure_lt_top (μ := volume)
  refine (iSup_le (a := volume D + ENNReal.ofReal (‖U‖ ^ 2)) fun t => ?_).trans_lt
    (ENNReal.add_lt_top.mpr ⟨hfin, ENNReal.ofReal_lt_top⟩)
  change (∫⁻ x, ENNReal.ofReal (v₀ (x,t.val)) ∂spatialMeasure Set.univ) ≤ _
  simp only [spatialMeasure, Measure.restrict_univ]
  conv_lhs => rw [← Measure.restrict_add_restrict_compl (μ := (volume : Measure (Space n))) hD]
  rw [lintegral_add_measure,
    lintegral_congr_ae (g := fun _ => 0) ((hz' t).mono fun x hx => by
      change v₀ (x,t.val) = 0 at hx
      change ENNReal.ofReal (v₀ (x,t.val)) = 0
      rw [hx, ENNReal.ofReal_zero]), lintegral_zero, add_zero]
  have hev := (h₀ t).filter_mono (ae_mono (Measure.restrict_mono (subset_univ D) le_rfl))
  calc
    _ ≤ ∫⁻ x in D, (1 : ℝ≥0∞) + ENNReal.ofReal ((U t x) ^ 2) := by
      apply lintegral_mono_ae
      filter_upwards [hev] with x hx
      change v₀ (x,t.val) = U t x at hx
      rw [hx, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (U t x - 1)])
    _ = volume D + ∫⁻ x in D, ENNReal.ofReal ((U t x) ^ 2) := by
      rw [lintegral_add_left measurable_const, setLIntegral_const, one_mul]
    _ ≤ _ := by
      refine add_le_add_right ?_ _
      calc
        _ ≤ ∫⁻ x, ENNReal.ofReal ((U t x) ^ 2) ∂spatialMeasure Set.univ :=
          lintegral_mono' (Measure.restrict_mono (subset_univ D) le_rfl) le_rfl
        _ = ENNReal.ofReal (‖U t‖ ^ 2) := growth_lintegral_square (U t)
        _ ≤ _ := ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (U.norm_coe_le_norm t) 2)

private theorem waiting_average_from_path {n : ℕ} {a c : ℝ} (hac : a < c)
    {v₀ : Space n × ℝ → ℝ} (U : HPath (Set.univ : Set (Space n)) a c)
    (hs : ∀ t : ClosedTime a c, IsIdentifiedSlice v₀ U t) :
    Tendsto (fun ε : {ε : ℝ // 0 < ε} =>
      positiveInitialSquareAverage Set.univ a (fun z => v₀ z - v₀ (z.1,a)) ε ε.2)
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro δ hδ
  by_cases htop : δ = ∞
  · exact Eventually.of_forall fun _ => htop ▸ le_top
  let r := Real.sqrt (min δ.toReal 1) / 2
  have hδr : 0 < min δ.toReal 1 := lt_min (ENNReal.toReal_pos hδ.ne' htop) zero_lt_one
  have hr : 0 < r := half_pos (Real.sqrt_pos.mpr hδr)
  have hrδ : ENNReal.ofReal (r ^ 2) ≤ δ := by
    have hsq := Real.sq_sqrt hδr.le
    have h : r ^ 2 ≤ δ.toReal := by
      dsimp [r]
      rw [div_pow, hsq]
      exact (div_le_self hδr.le (by norm_num)).trans (min_le_left _ _)
    exact (ENNReal.ofReal_le_ofReal h).trans ENNReal.ofReal_toReal_le
  obtain ⟨d, hd, hU⟩ := Metric.continuousAt_iff.mp
    (U.continuous.continuousAt (x := initialTime hac)) r hr
  have hlim : ∀ᶠ ε : {ε : ℝ // 0 < ε} in comap Subtype.val (𝓝[>] (0 : ℝ)),
      ε.val ∈ Ioo (0 : ℝ) (min d (c - a)) := by
    have h : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo (0 : ℝ) (min d (c - a)) :=
      Ioo_mem_nhdsGT (lt_min hd (sub_pos.mpr hac))
    exact eventually_comap.mpr (h.mono fun _ hs _ he => he ▸ hs)
  filter_upwards [hlim] with ε hε
  have hshort : a + ε.val ≤ c := by linarith [hε.2.trans_le (min_le_right d (c - a))]
  have hbound : ∀ᵐ t ∂volume.restrict (Ioo a (a + ε.val)),
      (∫⁻ x, ENNReal.ofReal ((v₀ (x,t) - v₀ (x,a)) ^ 2) ∂spatialMeasure Set.univ) ≤
        ENNReal.ofReal (r ^ 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    let τ : ClosedTime a c := ⟨t, ht.1.le, ht.2.le.trans hshort⟩
    have he : (fun x => v₀ (x,t) - v₀ (x,a)) =ᵐ[spatialMeasure Set.univ]
        (U τ - U (initialTime hac) : ValueLp Set.univ) :=
      ((hs τ).sub (hs (initialTime hac))).trans (Lp.coeFn_sub _ _).symm
    have he' : (fun x => ENNReal.ofReal ((v₀ (x,t) - v₀ (x,a)) ^ 2)) =ᵐ[spatialMeasure Set.univ]
        (fun x => ENNReal.ofReal (((U τ - U (initialTime hac) : ValueLp Set.univ) x) ^ 2)) :=
      he.fun_comp fun s => ENNReal.ofReal (s ^ 2)
    rw [lintegral_congr_ae he', growth_lintegral_square]
    have hdist : dist τ (initialTime hac) < d := by
      change dist t a < d
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
      linarith [hε.2.trans_le (min_le_left d (c-a)), ht.2]
    have hnorm := hU hdist
    rw [dist_eq_norm] at hnorm
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hnorm.le 2)
  change (ENNReal.ofReal ε.val)⁻¹ * (∫⁻ t in Ioo a (a + ε.val),
    ∫⁻ x, ENNReal.ofReal ((v₀ (x,t) - v₀ (x,a)) ^ 2) ∂spatialMeasure Set.univ) ≤ δ
  calc
    _ ≤ (ENNReal.ofReal ε.val)⁻¹ * (∫⁻ _ in Ioo a (a + ε.val), ENNReal.ofReal (r ^ 2)) :=
      mul_le_mul_of_nonneg_left (lintegral_mono_ae hbound) bot_le
    _ = ENNReal.ofReal (r ^ 2) := by
      rw [setLIntegral_const, Real.volume_Ioo, add_sub_cancel_left, mul_comm (ENNReal.ofReal (r ^ 2)),
        ← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr ε.2).ne' ENNReal.ofReal_ne_top,
        one_mul]
    _ ≤ δ := hrδ

private theorem waiting_group_time_lt (j : ℤ) {m : ℕ} (hm : 0 < m) :
    -dyadicTime j < -dyadicTime (j + (m : ℤ)) := by
  unfold dyadicTime
  apply neg_lt_neg
  apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
  have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  push_cast
  linarith only [hm']

set_option maxHeartbeats 2000000 in
/-- The supported waiting solution has a whole-space energy path on any finite window. -/
private theorem waiting_slab_path {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (h₂ : 2 < p.val)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (v f : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) (b : ℝ)
    {a c : ℝ} (hac : a < c)
    (hv : @PParabolic.Coefficient.IsWeakSolutionWith n p A Set.univ v G f)
    (hv₀ : ∀ᵐ z ∂volume.restrict (Set.univ : Set (Space n × ℝ)), 0 ≤ v z)
    (hvBound : MemLp v ∞ (volume.restrict (Set.univ : Set (Space n × ℝ))))
    (hf₀ : ∀ᵐ z ∂volume.restrict (Set.univ : Set (Space n × ℝ)), 0 ≤ f z)
    (hfcomp : HasCompactSupport f)
    (hpast : ∀ᵐ z ∂volume.restrict (Set.univ ×ˢ Iio b), v z = 0 ∧ f z = 0) :
    ∃ (R : ℝ) (U : HPath (Set.univ : Set (Space n)) a c)
      (Z : Time a c → Sobolev p (isOpen_univ : IsOpen (Set.univ : Set (Space n))))
      (d : Time a c → StrongDual ℝ (MixedGraph p isOpen_univ)),
      IsSlabEnergyPath p isOpen_univ v G U Z d ∧
        ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (euclideanBall R)ᶜ a c), v z = 0 := by
  let s := min b a - 1
  have hsb : s < b := (sub_lt_self _ zero_lt_one).trans_le (min_le_left _ _)
  have hsa : s < a := (sub_lt_self _ zero_lt_one).trans_le (min_le_right _ _)
  have hpasts : ∀ᵐ z ∂volume.restrict (Set.univ ×ˢ Iio s), v z = 0 ∧ f z = 0 :=
    ae_mono (Measure.restrict_mono (Set.prod_mono subset_rfl (Iio_subset_Iio hsb.le)) le_rfl) hpast
  obtain ⟨R, _, hR, _⟩ := waiting_exterior_support hn p h₂ ν Λ ν₁ A v f G s c
    (hsa.trans hac) hv hv₀ hvBound hf₀ hfcomp hpasts
  have hz : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (euclideanBall R)ᶜ a c), v z = 0 :=
    ae_mono (Measure.restrict_mono (Set.prod_mono subset_rfl (Ioo_subset_Ioo_left hsa.le)) le_rfl) hR
  obtain ⟨hE, htrace⟩ := waiting_supported_energy hac hv hz
  have hC := hv.restrict (isOpen_univ.prod isOpen_Ioo) (subset_univ (spaceTimeCylinder Set.univ a c))
  have hf2 := growth_source_memLp_two hC.1.source_memLp hfcomp
  have hvB : MemLp v ∞ volume := by simpa only [Measure.restrict_univ] using hvBound
  have hV := waiting_uniform_slice_square hvB hz
  obtain ⟨U, Z, d, hZ, hd, hder, hU⟩ := growth_closed_path (n := n) (ν := ν) (Λ := Λ)
    (by omega) p h₂.le A isOpen_univ hac hC hE htrace hV hf2
  let S : MixedGraph p (isOpen_univ : IsOpen (Set.univ : Set (Space n))) →L[ℝ]
      Sobolev p (isOpen_univ : IsOpen (Set.univ : Set (Space n))) :=
    (ZeroTraceClass.toSobolev p isOpen_univ).toContinuousLinearMap.comp
      ((WithLp.fstL 1 ℝ _ _).comp (MixedGraph p isOpen_univ).subtypeL)
  have hsob : IsSlabSobolevProfile p isOpen_univ v G (fun t => S (Z t)) := by
    refine ⟨S.comp_memLp' hZ, ?_⟩
    filter_upwards [hU] with t ht
    constructor
    · change ((Z t).val.fst.val.fst : Space n → ℝ) =ᵐ[spatialMeasure Set.univ]
        (fun x => v (x,t.val))
      have hc : ((Z t).val.fst.val.fst : Space n → ℝ) =ᵐ[spatialMeasure Set.univ]
          (sourceMixedInclusion p isOpen_univ (Z t) : Space n → ℝ) := (Z t).property
      rw [ht.1] at hc
      exact hc.trans ht.2.1.symm
    · exact ht.2.2
  have hUv := hU.mono fun _ ht => ht.2.1
  exact ⟨R, U, (fun t => S (Z t)), d, ⟨hsob, hd, hder, hUv⟩, hz⟩

set_option maxHeartbeats 2000000 in
/-- The waiting group has the closed energy path, literal bottom trace, and finite budgets. -/
theorem waitingGroupGrowthPremises {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (h₂ : 2 < p.val)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (v f : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) (b : ℝ) (ε : ℝ) (hε : 0 < ε)
    (j : ℤ) (m : ℕ) (hm : 0 < m) (v₀ : Space n × ℝ → ℝ) :
    (@PParabolic.Coefficient.IsWeakSolutionWith n p A (Set.univ : Set (Space n × ℝ)) v G f) →
    (∀ᵐ z ∂volume.restrict (Set.univ : Set (Space n × ℝ)), 0 ≤ v z) →
    MemLp v ∞ (volume.restrict (Set.univ : Set (Space n × ℝ))) →
    (∀ᵐ z ∂volume.restrict (Set.univ : Set (Space n × ℝ)), 0 ≤ f z) →
    HasCompactSupport f →
    (∀ᵐ z ∂volume.restrict (Set.univ ×ˢ Iio b), v z = 0 ∧ f z = 0) →
    (∀ (R : ℝ), 0 < R → ∀ i : ℤ, sourceMass (euclideanBall R ×ˢ waitingStrip i) f ≤
      ENNReal.ofReal (ε * R ^ (growthNu n p.val) * (dyadicTime i) ^ (-(growthDelta p.val)))) →
    IsWholeSpaceSliceRepresentative v v₀ →
    let groupBottom := -dyadicTime j
    let groupTop := -dyadicTime (j + (m : ℤ))
    ∃ (U : HPath (Set.univ : Set (Space n)) groupBottom groupTop)
      (Z : Time groupBottom groupTop → Sobolev p (isOpen_univ : IsOpen (Set.univ : Set (Space n))))
      (d : Time groupBottom groupTop →
        StrongDual ℝ (MixedGraph p (isOpen_univ : IsOpen (Set.univ : Set (Space n))))),
      IsSlabEnergyPath p isOpen_univ v G U Z d ∧
        MemLp U.interior ∞ (timeMeasure groupBottom groupTop) ∧
        (∀ t : ClosedTime groupBottom groupTop, IsIdentifiedSlice v₀ U t) ∧
        (⨆ t : ClosedTime groupBottom groupTop, sliceMass Set.univ v₀ t.val) < ⊤ ∧
        Tendsto (fun ε : {ε : ℝ // 0 < ε} =>
          positiveInitialSquareAverage Set.univ groupBottom
            (fun z => v₀ z - v₀ (z.1, groupBottom)) ε ε.2)
          (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) ∧
        (truncatedGrowthNorm p v₀ 0 groupBottom < ⊤ →
          truncatedGrowthNorm p v₀ 0 groupBottom + sourceGrowthNorm p f groupBottom groupTop < ⊤) := by
  intro hv hv₀ hvBound hf₀ hfcomp hpast hstrip hrep
  dsimp only
  let a := -dyadicTime j
  let c := -dyadicTime (j + (m : ℤ))
  have hac : a < c := waiting_group_time_lt j hm
  obtain ⟨R, U, Z, d, hU, hz⟩ :=
    waiting_slab_path hn p h₂ ν Λ ν₁ A v f G b hac hv hv₀ hvBound hf₀ hfcomp hpast
  have hUv := hU.2.2.2
  have hU₀ := waiting_identified_closed_slices hac hrep U hUv
  refine ⟨U, Z, d, hU, U.memLp_interior ∞,
    hU₀, waiting_mass_sup_closed hac U hUv hU₀ hz, waiting_average_from_path hac U hU₀, ?_⟩
  intro hbottom
  obtain ⟨C, _, hsource⟩ := exists_waitingGroupSource hn p h₂ ν Λ ν₁
  exact ENNReal.add_lt_top.mpr ⟨hbottom, (hsource A v f G b ε hε j m hm hv hv₀ hvBound
    hf₀ hfcomp hpast hstrip).trans_lt ENNReal.ofReal_lt_top⟩

open Propagation (deficit deficitGradient weightedSliceMoment weightedGradientMoment cutoffError)

private abbrev collarWidth (b c : ℝ) (i : ℕ) : ℝ := (c - b) / ((i : ℝ) + 3)

private theorem collar_pos {b c : ℝ} (hbc : b < c) (i : ℕ) : 0 < collarWidth b c i :=
  div_pos (sub_pos.mpr hbc) (by positivity)

private theorem collar_inner {b c : ℝ} (hbc : b < c) (i : ℕ) :
    b + collarWidth b c i < c - collarWidth b c i := by
  have he : collarWidth b c i ≤ (c - b) / 3 :=
    div_le_div_of_nonneg_left (sub_nonneg.mpr hbc.le) (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) i])
  linarith

private theorem collar_anti {b c : ℝ} (hbc : b < c) : Antitone (collarWidth b c) := by
  intro i j hij
  exact div_le_div_of_nonneg_left (sub_nonneg.mpr hbc.le) (by positivity)
    (add_le_add_left (Nat.cast_le.mpr hij) _)

private theorem collar_tendsto (b c : ℝ) : Tendsto (collarWidth b c) atTop (𝓝 0) := by
  have ht := tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right atTop (3 : ℝ) tendsto_natCast_atTop_atTop)
  have ht' : Tendsto (fun i : ℕ => (c - b) * ((i : ℝ) + 3)⁻¹) atTop (𝓝 ((c-b)*0)) :=
    ht.const_mul (c - b)
  rw [mul_zero] at ht'
  exact ht'.congr (fun i => (div_eq_mul_inv _ _).symm)

private theorem growth_lintegral_collar {n : ℕ} (D : Set (Space n)) {b c : ℝ} (hbc : b < c)
    (g : Space n × ℝ → ℝ≥0∞) :
    (∫⁻ z in spaceTimeCylinder D b c, g z) =
      ⨆ i : ℕ, ∫⁻ z in spaceTimeCylinder D (b + collarWidth b c i) (c - collarWidth b c i), g z := by
  let Q : ℕ → Set (Space n × ℝ) := fun i =>
    spaceTimeCylinder D (b + collarWidth b c i) (c - collarWidth b c i)
  have hQ : Monotone Q := by
    intro i j hij
    exact Set.prod_mono subset_rfl (Ioo_subset_Ioo
      (add_le_add_right (collar_anti hbc hij) _) (sub_le_sub_left (collar_anti hbc hij) _))
  have he : (⋃ i, Q i) = spaceTimeCylinder D b c := by
    ext z
    constructor
    · intro hz
      obtain ⟨i, hi⟩ := mem_iUnion.mp hz
      exact ⟨hi.1, (lt_add_of_pos_right _ (collar_pos hbc i)).trans hi.2.1,
        hi.2.2.trans (sub_lt_self _ (collar_pos hbc i))⟩
    · intro hz
      have hδ : 0 < min (z.2 - b) (c - z.2) := lt_min (sub_pos.mpr hz.2.1) (sub_pos.mpr hz.2.2)
      obtain ⟨i, hi⟩ := ((collar_tendsto b c).eventually (gt_mem_nhds hδ)).exists
      exact mem_iUnion.mpr ⟨i, hz.1, by linarith [hi.trans_le (min_le_left _ _)],
        by linarith [hi.trans_le (min_le_right _ _)]⟩
  rw [← he, setLIntegral_iUnion_of_directed g hQ.directed_le]

set_option maxHeartbeats 600000 in
private theorem growth_deficit_energy_to_slab {n : ℕ} (p : Exponent) {b c : ℝ} (hbc : b < c)
    {D : Set (Space n)} {η : Space n → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n} {k C : ℝ}
    {L E : ℝ≥0∞}
    (hL : ∀ᵐ t ∂volume.restrict (Ioo b c), weightedSliceMoment p D η (deficit k u) t ≤ L)
    (hE : cutoffError p D b c ⟨η,hη⟩ (deficit k u) ≤ E)
    (hgood : ∀ s t : ℝ, b < s → s < t → t < c →
      ∃ good : Set ℝ, (∀ᵐ t' ∂volume.restrict (Ioo s t), t' ∈ good) ∧
        ∀ a' t', a' ∈ good → t' ∈ good → s < a' → a' < t' → t' < t →
          weightedSliceMoment p D η (deficit k u) t' +
            weightedGradientMoment p D a' t' η (deficitGradient k u G) ≤
          ENNReal.ofReal C * (weightedSliceMoment p D η (deficit k u) a' +
            cutoffError p D a' t' ⟨η,hη⟩ (deficit k u))) :
    weightedGradientMoment p D b c η (deficitGradient k u G) ≤ ENNReal.ofReal C * (L + E) := by
  unfold weightedGradientMoment
  rw [growth_lintegral_collar D hbc]
  apply iSup_le
  intro i
  let s := b + collarWidth b c i
  let t := c - collarWidth b c i
  have hbs : b < s := lt_add_of_pos_right _ (collar_pos hbc i)
  have hst : s < t := collar_inner hbc i
  have htc : t < c := sub_lt_self _ (collar_pos hbc i)
  obtain ⟨l, hbl, hls⟩ := exists_between hbs
  obtain ⟨r, htr, hrc⟩ := exists_between htc
  obtain ⟨good, hg, hi⟩ := hgood l r hbl (hls.trans (hst.trans htr)) hrc
  have hchoose {x y : ℝ} (hx : l ≤ x) (hxy : x < y) (hy : y ≤ r) :
      ∃ τ ∈ Ioo x y, τ ∈ good ∧ weightedSliceMoment p D η (deficit k u) τ ≤ L := by
    let μ := (volume : Measure ℝ).restrict (Ioo x y)
    have hpos : (volume : Measure ℝ) (Ioo x y) ≠ 0 := by
      rw [Real.volume_Ioo]
      exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hxy)).ne'
    let : NeBot (ae μ) := ae_neBot.2 (by simpa [μ, Measure.restrict_eq_zero] using hpos)
    have h' := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo hx hy) hg
    have hL' := ae_restrict_of_ae_restrict_of_subset
      (Ioo_subset_Ioo (hbl.le.trans hx) (hy.trans hrc.le)) hL
    obtain ⟨τ, hτ, htG, hτL⟩ := ((ae_restrict_mem (μ := volume) (s := Ioo x y)
      measurableSet_Ioo).and (h'.and hL')).exists
    exact ⟨τ, hτ, htG, hτL⟩
  obtain ⟨a', ha', ha'g, ha'L⟩ := hchoose (x := l) (y := s) le_rfl hls (hst.le.trans htr.le)
  obtain ⟨t', ht', ht'g, _⟩ := hchoose (x := t) (y := r) (hls.le.trans hst.le) htr le_rfl
  have henergy := hi a' t' ha'g ht'g ha'.1 (ha'.2.trans (hst.trans ht'.1)) ht'.2
  have hcut : cutoffError p D a' t' ⟨η,hη⟩ (deficit k u) ≤ E :=
    (lintegral_mono_set (Set.prod_mono subset_rfl (Ioo_subset_Ioo
      (hbl.trans ha'.1).le (ht'.2.trans hrc).le))).trans hE
  exact (lintegral_mono_set (Set.prod_mono subset_rfl (Ioo_subset_Ioo ha'.2.le ht'.1.le))).trans
    (le_add_self.trans (henergy.trans
      (mul_le_mul_of_nonneg_left (add_le_add ha'L hcut) bot_le)))

private theorem carrier_pos_weighted_power_le {r M s : ℝ} (hr : 1 < r)
    (hs : 0 ≤ s) (hM : s ≤ M) :
    ‖s‖ₑ ^ r ≤ ENNReal.ofReal (M ^ (r - 1)) * ENNReal.ofReal s := by
  rw [Real.enorm_eq_ofReal hs, ENNReal.ofReal_rpow_of_nonneg hs (zero_lt_one.trans hr).le,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (hs.trans hM) _)]
  apply ENNReal.ofReal_le_ofReal
  by_cases h : s = 0
  · simp [h, Real.zero_rpow (zero_lt_one.trans hr).ne']
  have hs' : 0 < s := lt_of_le_of_ne hs (Ne.symm h)
  calc
    s ^ r = s ^ (r - 1) * s := by
      conv_lhs => rw [show r = (r - 1) + 1 by ring]
      rw [Real.rpow_add hs', Real.rpow_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hs hM (sub_nonneg.mpr hr.le)) hs

set_option maxHeartbeats 600000 in
private theorem growth_deficit_cutoff_bounds {n : ℕ} (p : Exponent) {D : Set (Space n)}
    {b c : ℝ} {w : Space n × ℝ → ℝ} {η : Space n → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1) {M K : ℝ} (hK : 0 ≤ K) {B : ℝ≥0∞}
    (hηK : ∀ x, ‖smoothSpatialGradient η x‖ ≤ K)
    (hw : AEStronglyMeasurable w (cylinderMeasure D b c))
    (hwb : ∀ᵐ z ∂cylinderMeasure D b c, 0 ≤ w z ∧ w z ≤ M)
    (hwm : ∀ᵐ t ∂volume.restrict (Ioo b c), sliceMass D w t ≤ B) :
    (∀ᵐ t ∂volume.restrict (Ioo b c), weightedSliceMoment p D η w t ≤ ENNReal.ofReal M * B) ∧
      cutoffError p D b c ⟨η,hη⟩ w ≤
        (ENNReal.ofReal (M ^ (p.val - 1)) * ENNReal.ofReal (K ^ p.val)) *
          (B * ENNReal.ofReal (c - b)) := by
  let μ := spatialMeasure D
  let ν := (volume : Measure ℝ).restrict (Ioo b c)
  have he (x : Space n) : ‖η x‖ₑ ^ p.val ≤ 1 := by
    rw [Real.enorm_eq_ofReal (hη01 x).1, ← ENNReal.one_rpow p.val]
    exact ENNReal.rpow_le_rpow (by exact_mod_cast (hη01 x).2) p.pos.le
  constructor
  · filter_upwards [hwm, ae_spatial_sections hwb, hw.prodMk_right] with t ht htB htm
    unfold weightedSliceMoment
    calc
      _ ≤ ∫⁻ x, ENNReal.ofReal M * ENNReal.ofReal (w (x,t)) ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [htB] with x hx
        have h := carrier_pos_weighted_power_le (show (1 : ℝ) < 2 by norm_num) hx.1 hx.2
        rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] at h
        exact (mul_le_mul' h (he x)).trans_eq (mul_one _)
      _ = ENNReal.ofReal M * sliceMass D w t := by
        rw [lintegral_const_mul'' _ htm.aemeasurable.ennreal_ofReal]
        rfl
      _ ≤ _ := mul_le_mul_of_nonneg_left ht bot_le
  have hmass : (∫⁻ z, ENNReal.ofReal (w z) ∂μ.prod ν) ≤ B * ENNReal.ofReal (c - b) := by
    rw [lintegral_prod_symm _ hw.aemeasurable.ennreal_ofReal]
    exact (lintegral_mono_ae hwm).trans_eq (by simp only [lintegral_const,
      Measure.restrict_apply_univ, Real.volume_Ioo])
  unfold cutoffError
  rw [← growth_cylinder_measure_eq]
  calc
    _ ≤ ∫⁻ z, ((ENNReal.ofReal (M ^ (p.val - 1)) * ENNReal.ofReal (K ^ p.val)) *
        ENNReal.ofReal (w z)) ∂μ.prod ν := by
      apply lintegral_mono_ae
      filter_upwards [hwb] with z hz
      have hh := carrier_pos_weighted_power_le p.one_lt hz.1 hz.2
      have hh' : ‖smoothSpatialGradient η z.1‖ₑ ^ p.val ≤ ENNReal.ofReal (K ^ p.val) := by
        rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg hK p.pos.le]
        exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hηK _)) p.pos.le
      exact (mul_le_mul' hh hh').trans_eq (by ac_rfl)
    _ ≤ _ := by
      have hwp : AEMeasurable (fun z => ENNReal.ofReal (w z)) (μ.prod ν) :=
        hw.aemeasurable.ennreal_ofReal
      exact (lintegral_const_mul'' _ hwp).le.trans (mul_le_mul_of_nonneg_left hmass bot_le)

set_option maxHeartbeats 800000 in
private theorem growth_deficit_energy_bound {n : ℕ} (hn : 2 ≤ n) (p : Exponent) {ν Λ : ℝ}
    (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
      {U : Set (Space n × ℝ)} {D : Set (Space n)} {b c : ℝ} {M k K : ℝ} {B : ℝ≥0∞}
      {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n} {η : Space n → ℝ}
      (hD : IsOpen D) (hb : Bornology.IsBounded D) (hbc : b < c)
      (hQ : closure D ×ˢ Ioo b c ⊆ U)
      (hu : PParabolic.Coefficient.IsWeakSupersolutionWith p A U u G)
      (hM : 0 ≤ M) (hK : 0 ≤ K)
      (hfloor : ∀ᵐ z ∂cylinderMeasure D b c, k - M ≤ u z)
      (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hcη : HasCompactSupport η) (hsη : tsupport η ⊆ D)
      (hη01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1) (hηK : ∀ x, ‖smoothSpatialGradient η x‖ ≤ K)
      (hwm : ∀ᵐ t ∂volume.restrict (Ioo b c), sliceMass D (deficit k u) t ≤ B),
      weightedGradientMoment p D b c η (deficitGradient k u G) ≤ ENNReal.ofReal C *
        (ENNReal.ofReal M * B + (ENNReal.ofReal (M ^ (p.val - 1)) * ENNReal.ofReal (K ^ p.val)) *
          (B * ENNReal.ofReal (c - b))) := by
  obtain ⟨C, hC, hdef⟩ :=
    PParabolic.Coefficient.Harnack.Internal.exists_deficit_energy n hn p hν hΛ
  refine ⟨C, hC, ?_⟩
  intro A hA U D b c M k K B u G η hD hb hbc hQ hu hM hK hfloor hη hcη hsη hη01 hηK hwm
  have hw : AEStronglyMeasurable (deficit k u) (cylinderMeasure D b c) := by
    refine ((continuous_const.sub continuous_id).max continuous_const :
      Continuous (fun x : ℝ => max (k - x) 0)).comp_aestronglyMeasurable ?_
    rw [growth_cylinder_measure_eq]
    exact hu.1.rawEnergy.1.mono_measure (Measure.restrict_mono
      ((Set.prod_mono subset_closure subset_rfl).trans hQ) le_rfl)
  have hwb : ∀ᵐ z ∂cylinderMeasure D b c, 0 ≤ deficit k u z ∧ deficit k u z ≤ M := by
    filter_upwards [hfloor] with z hz
    exact ⟨le_max_right _ _, max_le (by linarith only [hz]) hM⟩
  obtain ⟨hL, hE⟩ := growth_deficit_cutoff_bounds p hη hη01 hK hηK hw hwb hwm
  apply growth_deficit_energy_to_slab p hbc hη hL hE
  intro s t hbs hst htc
  have hQ' : closure D ×ˢ Icc s t ⊆ U :=
    (Set.prod_mono subset_rfl (Icc_subset_Ioo hbs htc)).trans hQ
  have hu' := hu.restrict (hD.prod isOpen_Ioo)
    ((Set.prod_mono subset_closure Ioo_subset_Icc_self).trans hQ')
  have hE' := hu.1.rawEnergy.2.2 D hD hb.isCompact_closure s t hst hQ'
  have hf' : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D s t), k - M ≤ u z := by
    rw [growth_cylinder_measure_eq] at hfloor
    exact ae_mono (Measure.restrict_mono (Set.prod_mono subset_rfl
      (Ioo_subset_Ioo hbs.le htc.le)) le_rfl) hfloor
  exact hdef A D s t k M u G η hD hb hst hu' hE' hf' hη hcη hsη hη01 hM


open PParabolic.Analysis.Internal (scaledBallCutoff scaled_ball_cutoff_spec)

private theorem growth_spatial_length_continuous {n : ℕ} : Continuous (spatialLength : Space n → ℝ) := by
  have he : (spatialLength : Space n → ℝ) = fun x => ‖(HilbertVec.ofVecL n) x‖ :=
    funext fun x => by rw [HilbertVec.ofVecL_apply, Analysis.spatialLength_eq_norm]
  rw [he]
  exact (HilbertVec.ofVecL n).continuous.norm

private theorem growth_gradient_lintegral_le_weighted {n : ℕ} (p : Exponent)
    {Q D : Set (Space n)} {b c : ℝ} (hQD : Q ⊆ D) {η : Space n → ℝ}
    (hη : ∀ x ∈ Q, η x = 1) {G H : Space n × ℝ → HilbertVec n}
    (hG : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder Q b c), ‖G z‖ₑ = ‖H z‖ₑ)
    (hQ : MeasurableSet Q) :
    (∫⁻ z in spaceTimeCylinder Q b c, ‖G z‖ₑ ^ p.val) ≤ weightedGradientMoment p D b c η H := by
  calc
    _ = ∫⁻ z in spaceTimeCylinder Q b c, ‖η z.1‖ₑ ^ p.val * ‖H z‖ₑ ^ p.val := by
      apply lintegral_congr_ae
      filter_upwards [hG, ae_restrict_mem (hQ.prod measurableSet_Ioo)] with z hz hzQ
      rw [hz, hη z.1 hzQ.1]
      simp
    _ ≤ _ := lintegral_mono_set (Set.prod_mono hQD subset_rfl)

private theorem growth_outer_cutoff {n : ℕ} {S : ℝ} (hS : 0 < S) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r : ℝ, 1 ≤ r →
      ∃ η : Space n → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧
        tsupport η ⊆ {x | 3 * S / 4 < spatialLength x} ∩ euclideanBall (2*r + 1) ∧
        (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
        (∀ x, ‖smoothSpatialGradient η x‖ ≤ B) ∧
        ∀ x, 2*S ≤ spatialLength x → spatialLength x < r → η x = 1 := by
  obtain ⟨K, hK, hcut⟩ := scaled_ball_cutoff_spec (n := n)
  obtain ⟨hSsm, _, hSsup, hS01, hSone, _, hSder⟩ := hcut S hS
  refine ⟨K + K/S, add_nonneg hK (div_nonneg hK hS.le), ?_⟩
  intro r hr
  have hpos : 0 < r := zero_lt_one.trans_le hr
  obtain ⟨hrsm, hrcp, hrsup, hr01, hrone, _, hrder⟩ := hcut r hpos
  let ψ : Space n → ℝ := fun x => 1 - scaledBallCutoff S x
  let η : Space n → ℝ := scaledBallCutoff r * ψ
  have hψsm : ContDiff ℝ (⊤ : ℕ∞) ψ := contDiff_const.sub hSsm
  have hψ01 (x : Space n) : 0 ≤ ψ x ∧ ψ x ≤ 1 :=
    ⟨sub_nonneg.mpr (hS01 x).2, sub_le_self _ (hS01 x).1⟩
  refine ⟨η, hrsm.mul hψsm, hrcp.mul_right, ?_, ?_, ?_, ?_⟩
  · have hinner : tsupport η ⊆ {x | S ≤ spatialLength x} := by
      apply closure_minimal _ (isClosed_le continuous_const growth_spatial_length_continuous)
      intro x hx
      change S ≤ spatialLength x
      by_contra! h
      exact hx (show η x = 0 by simp [η, ψ, hSone x h.le])
    intro x hx
    have hh : S ≤ spatialLength x := hinner hx
    have hi : 3 * S / 4 < S := by linarith only [hS]
    refine ⟨hi.trans_le hh, ?_⟩
    have ho : spatialLength x < 2 * r := hrsup
      (tsupport_mul_subset_left (f := scaledBallCutoff r) (g := ψ) hx)
    exact ho.trans (lt_add_one _)
  · intro x
    exact ⟨mul_nonneg (hr01 x).1 (hψ01 x).1,
      mul_le_one₀ (hr01 x).2 (hψ01 x).1 (hψ01 x).2⟩
  · intro x
    have hψgrad : smoothSpatialGradient ψ x = -smoothSpatialGradient (scaledBallCutoff S) x := by
      apply PiLp.ext
      intro i
      change fderiv ℝ ψ x (FunctionSpaces.Internal.basisVec i) =
        -(fderiv ℝ (scaledBallCutoff S) x (FunctionSpaces.Internal.basisVec i))
      dsimp only [ψ]
      rw [fderiv_const_sub, neg_apply]
    have h := FunctionSpaces.Internal.smoothSpatialGradient_mul
      (hrsm.differentiable (by simp)) (hψsm.differentiable (by simp)) x
    change smoothSpatialGradient η x = _ at h
    rw [h, hψgrad]
    calc
      _ ≤ ‖scaledBallCutoff r x • -smoothSpatialGradient (scaledBallCutoff S) x‖ +
          ‖ψ x • smoothSpatialGradient (scaledBallCutoff r) x‖ := norm_add_le _ _
      _ ≤ K / S + K / r := by
        simp only [norm_smul, norm_neg, Real.norm_of_nonneg (hr01 x).1, Real.norm_of_nonneg (hψ01 x).1]
        exact add_le_add
          ((mul_le_of_le_one_left (norm_nonneg _) (hr01 x).2).trans (hSder x))
          ((mul_le_of_le_one_left (norm_nonneg _) (hψ01 x).2).trans (hrder x))
      _ ≤ K + K / S := by
        rw [add_comm K]
        exact add_le_add_right (div_le_self hK hr) _
  · intro x hx hxr
    have hχ0 : scaledBallCutoff S x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hz => not_lt_of_ge hx (hSsup hz))
    simp [η, ψ, hχ0, hrone x hxr.le]

set_option maxHeartbeats 1500000 in
/-- The fixed interior complement and the homogeneous exterior deficits control the
moment of the original gradient uniformly over the expanding cylinders. -/
private theorem growth_global_gradient_moment {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    {ν Λ : ℝ} (A : StructureOperator n) [IsPStructure p ν Λ A]
    {b c : ℝ} (hbc : b < c) {v f : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hv : @PParabolic.Coefficient.IsWeakSolutionWith n p A (spaceTimeCylinder Set.univ b c) v G f)
    (hv₀ : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (Set.univ : Set (Space n)) b c), 0 ≤ v z)
    (hvB : MemLp v ∞ (volume.restrict (spaceTimeCylinder Set.univ b c)))
    (hf₀ : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (Set.univ : Set (Space n)) b c), 0 ≤ f z)
    (hfcomp : HasCompactSupport f)
    {S : ℝ≥0∞} (hmass : S < ⊤)
    (hS : ∀ᵐ t ∂volume.restrict (Ioo b c), sliceMass Set.univ v t ≤ S) :
    (∫⁻ z in spaceTimeCylinder (Set.univ : Set (Space n)) b c, ‖G z‖ₑ ^ p.val) < ⊤ := by
  obtain ⟨C, hC, hdef⟩ := growth_deficit_energy_bound hn p
    (IsPStructure.ν_pos (p := p) (ν := ν) (Λ := Λ) (𝒜 := A))
    (IsPStructure.Λ_pos (p := p) (ν := ν) (Λ := Λ) (𝒜 := A))
  let M := lpNorm v ∞ (volume.restrict (spaceTimeCylinder Set.univ b c)) + 1
  have hM : 0 < M := add_pos_of_nonneg_of_pos lpNorm_nonneg zero_lt_one
  have hbounds : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (Set.univ : Set (Space n)) b c),
      0 ≤ v z ∧ v z ≤ M := by
    filter_upwards [hv₀, ae_le_lpNorm_exponent_top hvB] with z hz hz'
    exact ⟨hz, (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hz').trans (le_add_of_nonneg_right zero_le_one))⟩
  have hμ (D : Set (Space n)) : cylinderMeasure D b c ≤
      volume.restrict (spaceTimeCylinder Set.univ b c) := by
    rw [growth_cylinder_measure_eq]
    exact Measure.restrict_mono (Set.prod_mono (subset_univ _) subset_rfl) le_rfl
  have hvbounds (D : Set (Space n)) : ∀ᵐ z ∂cylinderMeasure D b c, 0 ≤ v z ∧ v z ≤ M :=
    ae_mono (hμ D) hbounds
  have hsup : PParabolic.Coefficient.IsWeakSupersolutionWith p A (spaceTimeCylinder Set.univ b c) v G := by
    refine ⟨⟨hv.1.isOpen, hv.1.localBochnerSobolev, hv.1.coherent, hv.1.integrableTests, MemLp.zero⟩, ?_⟩
    intro φ hφ
    rw [hv.2 φ]
    simpa only [Pi.zero_apply, zero_mul, integral_zero] using
      (integral_nonneg_of_ae (hf₀.mono fun z hz => mul_nonneg hz (hφ z)))
  obtain ⟨L, hL⟩ := (hfcomp.image (growth_spatial_length_continuous.comp continuous_fst)).bddAbove
  let R := 2 * max L 0 + 2
  have hR : 0 < R := by dsimp [R]; positivity
  let De := {x : Space n | R/2 < spatialLength x}
  have hoDe : IsOpen De := isOpen_lt continuous_const growth_spatial_length_continuous
  have hWe : PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder De b c) v G f :=
    hv.restrict (hoDe.prod isOpen_Ioo) (Set.prod_mono (subset_univ De) subset_rfl)
  have heF (z : Space n × ℝ) (hz : z ∈ spaceTimeCylinder De b c) : f z = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hz'
    have h₁ : spatialLength z.1 ≤ L := hL (mem_image_of_mem _ hz')
    have h₂ : R/2 < spatialLength z.1 := hz.1
    dsimp [R] at h₂
    linarith only [h₁, h₂, le_max_left L 0]
  have hsube : PParabolic.Coefficient.IsWeakSubsolutionWith p A (spaceTimeCylinder De b c) v G := by
    refine ⟨⟨hWe.1.isOpen, hWe.1.localBochnerSobolev, hWe.1.coherent,
      hWe.1.integrableTests, MemLp.zero⟩, ?_⟩
    intro φ _
    have he := hWe.2 φ
    rw [he]
    apply le_of_eq
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (hoDe.prod isOpen_Ioo).measurableSet] with z hz
    rw [heF z hz, Pi.zero_apply]
  have hsupe : PParabolic.Coefficient.IsWeakSupersolutionWith p A
      (spaceTimeCylinder De b c) (-v) (-G) := by
    simpa only [neg_zero] using hsube.neg (ν := ν) (Λ := Λ)
  let H := M + 1
  have hH : 0 < H := add_pos hM zero_lt_one
  -- On a fixed ball the deficit is the full height complement.
  obtain ⟨K, hK, hcut⟩ := scaled_ball_cutoff_spec (n := n)
  let D := euclideanBall (n := n) (8*R + 1)
  let Q := euclideanBall (n := n) (4*R)
  let η := scaledBallCutoff (n := n) (4*R)
  have hD := Analysis.isOpen_euclideanBall (n := n) (8*R + 1)
  have hbD := Analysis.isBounded_euclideanBall (n := n) (8*R + 1)
  have hQ := Analysis.isOpen_euclideanBall (n := n) (4*R)
  have hQD : Q ⊆ D := fun x hx => (show spatialLength x < 4*R from hx).trans (by linarith)
  obtain ⟨hηsm, hηcp, hηsup, hη01, hηone, _, hηK⟩ := hcut (4*R) (by positivity)
  have hηD : tsupport η ⊆ D := fun x hx =>
    (show spatialLength x < 2*(4*R) from hηsup hx).trans (by linarith)
  let B₀ := ENNReal.ofReal H * volume D
  have hB₀ : B₀ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hbD.measure_lt_top
  have hmass₀ : ∀ᵐ t ∂volume.restrict (Ioo b c), sliceMass D (deficit H v) t ≤ B₀ := by
    filter_upwards [ae_spatial_sections (hvbounds D)] with t ht
    unfold sliceMass
    refine (lintegral_mono_ae ?_).trans_eq (setLIntegral_const _ _)
    filter_upwards [ht] with x hx
    exact ENNReal.ofReal_le_ofReal (max_le (by linarith only [hx.1]) hH.le)
  let B₁ := ENNReal.ofReal C *
    (ENNReal.ofReal H * B₀ + (ENNReal.ofReal (H ^ (p.val - 1)) * ENNReal.ofReal ((K/(4*R)) ^ p.val)) *
      (B₀ * ENNReal.ofReal (c - b)))
  have hB₁ : B₁ < ⊤ := by
    dsimp only [B₁]
    finiteness
  have hinner : (∫⁻ z in spaceTimeCylinder Q b c, ‖G z‖ₑ ^ p.val) ≤ B₁ := by
    refine (growth_gradient_lintegral_le_weighted p hQD (fun x hx => hηone x (le_of_lt hx))
      (H := deficitGradient H v G) ?_ hQ.measurableSet).trans ?_
    · rw [← growth_cylinder_measure_eq]
      filter_upwards [hvbounds Q] with z hz
      have hh : v z < H := hz.2.trans_lt (lt_add_one M)
      simp [deficitGradient, hh]
    · exact hdef A hD hbD hbc (Set.prod_mono (subset_univ _) subset_rfl) hsup hH.le
        (div_nonneg hK (by positivity)) (by
          filter_upwards [hvbounds D] with z hz
          simpa only [sub_self] using hz.1)
        hηsm hηcp hηD hη01 hηK hmass₀
  -- Away from the forcing, use the deficit of the negative solution.
  obtain ⟨K₁, hK₁, hcut₁⟩ := growth_outer_cutoff (n := n) hR
  let B₂ := 1 + S
  have hB₂ : B₂ < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hmass⟩
  let B₃ := ENNReal.ofReal C *
    (ENNReal.ofReal H * B₂ + (ENNReal.ofReal (H ^ (p.val - 1)) * ENNReal.ofReal (K₁ ^ p.val)) *
      (B₂ * ENNReal.ofReal (c - b)))
  have hB₃ : B₃ < ⊤ := by
    dsimp only [B₃]
    finiteness
  have houter (r : ℝ) (hr : 1 ≤ r) :
      (∫⁻ z in spaceTimeCylinder (euclideanBall r \ euclideanBall (2*R)) b c, ‖G z‖ₑ ^ p.val) ≤ B₃ := by
    obtain ⟨χ, hχ, hcχ, hsχ, hχ01, hχK, hχone⟩ := hcut₁ r hr
    let E := {x : Space n | 3*R/4 < spatialLength x} ∩ euclideanBall (2*r + 1)
    have hEo : IsOpen E := (isOpen_lt continuous_const growth_spatial_length_continuous).inter
      (Analysis.isOpen_euclideanBall _)
    have hEb : Bornology.IsBounded E := (Analysis.isBounded_euclideanBall _).subset inter_subset_right
    have hED : closure E ⊆ De := by
      have he : closure E ⊆ {x | 3*R/4 ≤ spatialLength x} :=
        closure_minimal (fun x hx => show 3*R/4 ≤ spatialLength x from le_of_lt hx.1) (isClosed_le continuous_const growth_spatial_length_continuous)
      intro x hx
      exact (show R/2 < 3*R/4 by linarith).trans_le (he hx)
    have hvol : volume E < ⊤ := hEb.measure_lt_top
    let k := (1 + (volume E).toReal)⁻¹
    have hk : 0 < k := inv_pos.mpr (by positivity)
    have hk1 : k ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_right ENNReal.toReal_nonneg)
    have hkE : ENNReal.ofReal k * volume E ≤ 1 := by
      calc
        _ = ENNReal.ofReal k * ENNReal.ofReal (volume E).toReal := by rw [ENNReal.ofReal_toReal hvol.ne]
        _ ≤ _ := by
          rw [← ENNReal.ofReal_mul hk.le, ← ENNReal.ofReal_one]
          apply ENNReal.ofReal_le_ofReal
          dsimp [k]
          rw [← div_eq_inv_mul]
          exact (div_le_one (by positivity)).mpr (by linarith)
    have hmass₁ : ∀ᵐ t ∂volume.restrict (Ioo b c), sliceMass E (deficit k (-v)) t ≤ B₂ := by
      filter_upwards [ae_spatial_sections (hvbounds E), hS] with t ht htS
      unfold sliceMass
      have hh : (fun x => ENNReal.ofReal (deficit k (-v) (x,t))) =ᵐ[spatialMeasure E]
          (fun x => ENNReal.ofReal k + ENNReal.ofReal (v (x,t))) := by
        filter_upwards [ht] with x hx
        rw [deficit, Pi.neg_apply, sub_neg_eq_add, max_eq_left (add_nonneg hk.le hx.1),
          ENNReal.ofReal_add hk.le hx.1]
      rw [lintegral_congr_ae hh, lintegral_add_left measurable_const, setLIntegral_const]
      exact add_le_add hkE ((lintegral_mono_set (subset_univ E)).trans htS)
    let P := euclideanBall (n := n) r \ euclideanBall (2*R)
    have hPE : P ⊆ E := by
      intro x hx
      have hx' : 2 * R ≤ spatialLength x := le_of_not_gt hx.2
      have hx'' : spatialLength x < r := hx.1
      exact ⟨(show 3 * R / 4 < 2 * R by linarith).trans_le hx', by
        change spatialLength x < 2*r+1
        linarith only [hx'', hr]⟩
    refine (growth_gradient_lintegral_le_weighted p hPE
      (fun x hx => hχone x (le_of_not_gt hx.2) hx.1)
      (H := deficitGradient k (-v) (-G)) ?_ ((Analysis.isOpen_euclideanBall r).measurableSet.diff
        (Analysis.isOpen_euclideanBall (2*R)).measurableSet)).trans ?_
    · rw [← growth_cylinder_measure_eq]
      filter_upwards [hvbounds P] with z hz
      have hh : -v z < k := by linarith only [hz.1, hk]
      simp [deficitGradient, hh]
    · exact hdef A hEo hEb hbc (Set.prod_mono hED subset_rfl) hsupe hH.le hK₁ (by
        filter_upwards [hvbounds E] with z hz
        change k - H ≤ -v z
        dsimp [H]
        linarith only [hz.2, hk1])
        hχ hcχ hsχ hχ01 hχK hmass₁
  -- The fixed interior bound and the uniform exterior bound cover every ball.
  let Qr : ℕ → Set (Space n × ℝ) := fun i =>
    spaceTimeCylinder (euclideanBall (1 + (i : ℝ))) b c
  have hQr : Monotone Qr := by
    intro i j hij
    apply Set.prod_mono ?_ subset_rfl
    intro x hx
    exact (show spatialLength x < 1+(i : ℝ) from hx).trans_le
      (add_le_add_right (Nat.cast_le.mpr hij) _)
  have hall : (⋃ i, Qr i) = spaceTimeCylinder (Set.univ : Set (Space n)) b c := by
    ext z
    constructor
    · intro hz
      obtain ⟨i, hi⟩ := mem_iUnion.mp hz
      exact ⟨mem_univ _, hi.2⟩
    · intro hz
      obtain ⟨i, hi⟩ := exists_nat_gt (spatialLength z.1 - 1)
      exact mem_iUnion.mpr ⟨i, (show spatialLength z.1 < 1 + (i : ℝ) by linarith), hz.2⟩
  rw [← hall, setLIntegral_iUnion_of_directed _ hQr.directed_le]
  refine (iSup_le (a := B₁ + B₃) fun i => ?_).trans_lt (ENNReal.add_lt_top.mpr ⟨hB₁,hB₃⟩)
  let r : ℝ := 1 + (i : ℝ)
  have hsub : Qr i ⊆ spaceTimeCylinder Q b c ∪
      spaceTimeCylinder (euclideanBall r \ euclideanBall (2*R)) b c := by
    intro z hz
    by_cases h : spatialLength z.1 < 4*R
    · exact Or.inl ⟨h, hz.2⟩
    · exact Or.inr ⟨⟨hz.1, fun hx => h ((show spatialLength z.1 < 2*R from hx).trans
        (by linarith))⟩, hz.2⟩
  exact (lintegral_mono_set hsub).trans ((lintegral_union_le _ _ _).trans
    (add_le_add hinner (houter r (le_add_of_nonneg_right (Nat.cast_nonneg i)))))


private theorem growth_has_weak_gradient_univ {n : ℕ} {p : Exponent} {A : StructureOperator n}
    {b c : ℝ} (hbc : b < c) {v f : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hv : @PParabolic.Coefficient.IsWeakSolutionWith n p A (spaceTimeCylinder Set.univ b c) v G f) :
    ∀ᵐ t ∂volume.restrict (Ioo b c),
      HasWeakGradientOn (Set.univ : Set (Space n)) (fun x => v (x,t)) (fun x i => G (x,t) i) := by
  let D (j : ℕ) := euclideanBall (n := n) (1 + j)
  let a (j : ℕ) := b + collarWidth b c j
  let d (j : ℕ) := c - collarWidth b c j
  have he (j : ℕ) : HasEnergyOn p (D j) (a j) (d j) v G :=
    hv.1.rawEnergy.2.2 (D j) (Analysis.isOpen_euclideanBall _)
      (Analysis.isBounded_euclideanBall _).isCompact_closure (a j) (d j) (collar_inner hbc j)
      (Set.prod_mono (subset_univ _) (Icc_subset_Ioo
        (lt_add_of_pos_right _ (collar_pos hbc j)) (sub_lt_self _ (collar_pos hbc j))))
  have hloc (j : ℕ) : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Ioo (a j) (d j) →
      HasWeakGradientOn (D j) (fun x => v (x,t)) (fun x i => G (x,t) i) :=
    (ae_restrict_iff' measurableSet_Ioo).mp (he j).weakGradient
  apply (ae_restrict_iff' measurableSet_Ioo).mpr
  filter_upwards [ae_all_iff.mpr hloc] with t ht htI
  intro i φ hφ hcφ _
  obtain ⟨L, hL⟩ := (hcφ.image (growth_spatial_length_continuous (n := n))).bddAbove
  have hδ : 0 < min (t-b) (c-t) := lt_min (sub_pos.mpr htI.1) (sub_pos.mpr htI.2)
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((collar_tendsto b c).eventually (gt_mem_nhds hδ))
  obtain ⟨k, hk⟩ := exists_nat_gt L
  let j := max k N
  have hδj := hN j (le_max_right _ _)
  have htj : t ∈ Ioo (a j) (d j) := by
    exact ⟨by linarith [hδj.trans_le (min_le_left _ _)], by linarith [hδj.trans_le (min_le_right _ _)]⟩
  have hφj : tsupport φ ⊆ D j := by
    intro x hx
    have hLx := hL (mem_image_of_mem _ hx)
    have hkj : (k : ℝ) ≤ j := Nat.cast_le.mpr (le_max_left _ _)
    change spatialLength x < 1+(j : ℝ)
    linarith only [hLx, hk, hkj]
  have hw := ht j htj i φ hφ hcφ hφj
  have hder := (tsupport_fderiv_apply_subset ℝ (FunctionSpaces.Internal.basisVec i) (f := φ)).trans hφj
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := D j)
      (fun x hx => by rw [image_eq_zero_of_notMem_tsupport (fun hy => hx (hder hy)), mul_zero]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (s := D j)
      (fun x hx => by rw [image_eq_zero_of_notMem_tsupport (fun hy => hx (hφj hy)), mul_zero])] at hw
  simpa only [Measure.restrict_univ] using hw

set_option maxHeartbeats 1500000 in
private theorem growth_global_raw_energy {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    {ν Λ : ℝ} (A : StructureOperator n) [IsPStructure p ν Λ A]
    {b c : ℝ} (hbc : b < c) {v f : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hv : @PParabolic.Coefficient.IsWeakSolutionWith n p A (spaceTimeCylinder Set.univ b c) v G f)
    (hv₀ : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (Set.univ : Set (Space n)) b c), 0 ≤ v z)
    (hvB : MemLp v ∞ (volume.restrict (spaceTimeCylinder Set.univ b c)))
    (hf₀ : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (Set.univ : Set (Space n)) b c), 0 ≤ f z)
    (hfcomp : HasCompactSupport f)
    {S : ℝ≥0∞} (hmass : S < ⊤)
    (hS : ∀ᵐ t ∂volume.restrict (Ioo b c), sliceMass Set.univ v t ≤ S) :
    HasEnergyOn p Set.univ b c v G := by
  let μ := cylinderMeasure (Set.univ : Set (Space n)) b c
  have hμ : μ = volume.restrict (spaceTimeCylinder Set.univ b c) := growth_cylinder_measure_eq _ _ _
  have hvB' : MemLp v ∞ μ := hμ.symm ▸ hvB
  have hpv : ∀ᵐ z ∂μ, 0 ≤ v z := hμ.symm ▸ hv₀
  let M := lpNorm v ∞ μ
  have hpos : (∫⁻ z, ENNReal.ofReal (v z) ∂μ) < ⊤ := by
    have hdata : AEMeasurable (fun z => ENNReal.ofReal (v z)) μ := hvB'.aemeasurable.ennreal_ofReal
    change (∫⁻ z, ENNReal.ofReal (v z) ∂(spatialMeasure Set.univ).prod (volume.restrict (Ioo b c))) < ⊤
    rw [lintegral_prod_symm _ hdata]
    exact (lintegral_mono_ae hS).trans_lt (by
      rw [setLIntegral_const, Real.volume_Ioo]
      exact ENNReal.mul_lt_top hmass ENNReal.ofReal_lt_top)
  have hvp : MemLp v p.q μ := by
    apply (memLp_iff_eLpNorm_of_ne_zero p.q_ne_zero).2
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal p.q_ne_zero p.q_lt_top.ne hvB'.aestronglyMeasurable, p.q_toReal]
    apply ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr p.pos.le)
    have hle : (∫⁻ z, ‖v z‖ₑ ^ p.val ∂μ) ≤
        ENNReal.ofReal (M ^ (p.val - 1)) * (∫⁻ z, ENNReal.ofReal (v z) ∂μ) := by
      refine (lintegral_mono_ae ?_).trans_eq (lintegral_const_mul'' _ hvB'.aemeasurable.ennreal_ofReal)
      filter_upwards [hpv, ae_le_lpNorm_exponent_top hvB'] with z hz hz'
      rw [Real.norm_of_nonneg hz] at hz'
      exact carrier_pos_weighted_power_le p.one_lt hz hz'
    exact (hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hpos)).ne
  have hgm := growth_global_gradient_moment hn p (ν := ν) (Λ := Λ) A hbc hv hv₀ hvB hf₀ hfcomp hmass hS
  have hg : MemLp G p.q μ := by
    apply (memLp_iff_eLpNorm_of_ne_zero p.q_ne_zero).2
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal p.q_ne_zero p.q_lt_top.ne
      (hμ.symm ▸ hv.1.rawEnergy.2.1), p.q_toReal, hμ]
    exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr p.pos.le) hgm.ne
  exact ⟨hvp, hg, growth_has_weak_gradient_univ hbc hv⟩

set_option maxHeartbeats 600000 in
private theorem exists_w10p_univ_of_w1p {n : ℕ} (p : PParabolic.Exponent)
    (u : PParabolic.FunctionSpaces.W1pFunction (Set.univ : Set (PParabolic.Space n)) p.q) :
    ∃ z : PParabolic.FunctionSpaces.W10pFunction (Set.univ : Set (PParabolic.Space n)) p.q,
      z.toW1pFunction.toFun = u.toFun ∧ z.toW1pFunction.grad = u.grad := by
  have hu : MemLp u.toFun p.q (volume : Measure (PParabolic.Space n)) := by
    simpa only [PParabolic.FunctionSpaces.Internal.MemLpOn, Measure.restrict_univ] using u.memLp
  have hgrad (i : Fin n) : MemLp (fun x => u.grad x i) p.q (volume : Measure (PParabolic.Space n)) := by
    simpa only [PParabolic.FunctionSpaces.Internal.MemLpOn, Measure.restrict_univ] using u.gradMemLp i
  obtain ⟨χ,C,hC,hχ,hχlim,hχderiv⟩ := PParabolic.FunctionSpaces.Internal.exists_smooth_radial_cutoff_sequence n
  let dχ := fun (k : ℕ) (i : Fin n) (x : PParabolic.Space n) => fderiv ℝ (χ k) x (PParabolic.FunctionSpaces.Internal.basisVec i)
  let wk : ℕ → PParabolic.FunctionSpaces.W1pFunction (Set.univ : Set (PParabolic.Space n)) p.q := fun k =>
    PParabolic.FunctionSpaces.Internal.BoundaryTrace.compactSmooth_mul p isOpen_univ u (χ k) (hχ k).1 (hχ k).2.1
  let zwit : ∀ k, ∃ z : PParabolic.FunctionSpaces.W10pFunction (Set.univ : Set (PParabolic.Space n)) p.q, z.toW1pFunction = wk k := by
    intro k
    exact PParabolic.FunctionSpaces.Internal.CompactSobolev.exists_w10p_of_compact_ae_support p
      isOpen_univ (hχ k).2.1.isCompact (Set.subset_univ _) (wk k)
      (Eventually.of_forall fun x hx => by
        change (χ k x) * u.toFun x = 0
        rw [image_eq_zero_of_notMem_tsupport hx, zero_mul])
  let zk : ℕ → PParabolic.FunctionSpaces.W10pFunction (Set.univ : Set (PParabolic.Space n)) p.q := fun k => (zwit k).choose
  have hzk (k : ℕ) : (zk k).toW1pFunction = wk k := (zwit k).choose_spec
  have hzkV (k : ℕ) : (zk k).toW1pFunction.toFun = fun x => χ k x * u.toFun x := by
    exact congrArg PParabolic.FunctionSpaces.W1pFunction.toFun (hzk k)
  have hzkG (k : ℕ) : (zk k).toW1pFunction.grad =
      fun x i => χ k x * u.grad x i + u.toFun x * dχ k i x := by
    exact congrArg PParabolic.FunctionSpaces.W1pFunction.grad (hzk k)
  have hχae : ∀ᵐ x ∂(volume : Measure (PParabolic.Space n)),
      Tendsto (fun k => χ k x) atTop (𝓝 1) :=
    ae_of_all _ fun x => hχlim x
  have hvalue : Tendsto (fun k => eLpNorm
      (fun x => (zk k).toW1pFunction.toFun x-u.toFun x) p.q volume)
      atTop (𝓝 0) := by
    have ht := PParabolic.FunctionSpaces.Internal.tendsto_eLpNorm_cutoff_mul_sub p.q_ne_zero p.q_lt_top.ne
      (fun k => (hχ k).1.continuous.aestronglyMeasurable)
      (fun k x => (hχ k).2.2.1 x) hχae hu
    apply ht.congr
    intro k
    apply eLpNorm_congr_ae
    filter_upwards with x
    rw [hzkV k]
    rfl
  have hgradient (i : Fin n) : Tendsto (fun k => eLpNorm
      (fun x => (zk k).toW1pFunction.grad x i-u.grad x i) p.q volume)
      atTop (𝓝 0) := by
    let A : ℕ → PParabolic.Space n → ℝ := fun k x => χ k x * u.grad x i-u.grad x i
    let B : ℕ → PParabolic.Space n → ℝ := fun k x => u.toFun x * dχ k i x
    have hA : Tendsto (fun k => eLpNorm (A k) p.q volume) atTop (𝓝 0) := by
      have ht := PParabolic.FunctionSpaces.Internal.tendsto_eLpNorm_cutoff_mul_sub p.q_ne_zero p.q_lt_top.ne
        (fun k => (hχ k).1.continuous.aestronglyMeasurable)
        (fun k x => (hχ k).2.2.1 x) hχae (hgrad i)
      apply ht.congr
      intro k
      apply eLpNorm_congr_ae
      filter_upwards with x
      rfl
    have hBmem (k : ℕ) : MemLp (B k) p.q volume := by
      have hdi : MemLp (dχ k i) ⊤ volume := by
        let hd : PParabolic.Space n → ℝ := dχ k i
        have hcont : Continuous hd := by
          dsimp [hd,dχ]
          exact ((hχ k).1.continuous_fderiv (by norm_num)).clm_apply continuous_const
        have hcompact : HasCompactSupport hd := by
          dsimp [hd,dχ]
          exact HasCompactSupport.fderiv_apply ℝ (hχ k).2.1 (PParabolic.FunctionSpaces.Internal.basisVec i)
        exact hcont.memLp_of_hasCompactSupport hcompact
      exact hu.mul hdi
    have hdiPoint (x : PParabolic.Space n) : Tendsto (fun k => dχ k i x) atTop (𝓝 0) := by
      have hop : Tendsto (fun k => ‖fderiv ℝ (χ k) x‖) atTop (𝓝 0) :=
        by
          have ht := (continuous_norm.tendsto (0 : PParabolic.Space n →L[ℝ] ℝ)).comp (hχderiv x)
          change Tendsto (fun k => ‖fderiv ℝ (χ k) x‖) atTop
            (𝓝 ‖(0 : PParabolic.Space n →L[ℝ] ℝ)‖) at ht
          simpa only [norm_zero] using ht
      have hcoord (k : ℕ) : ‖dχ k i x‖ ≤ ‖fderiv ℝ (χ k) x‖ := by
        have hbasis : ‖PParabolic.FunctionSpaces.Internal.basisVec i‖ ≤ 1 := by simp [PParabolic.FunctionSpaces.Internal.basisVec, Pi.norm_single]
        dsimp [dχ]
        calc
          _ ≤ ‖fderiv ℝ (χ k) x‖ * ‖PParabolic.FunctionSpaces.Internal.basisVec i‖ := (fderiv ℝ (χ k) x).le_opNorm _
          _ ≤ ‖fderiv ℝ (χ k) x‖ := mul_le_of_le_one_right (norm_nonneg _) hbasis
      have hnorm : Tendsto (fun k => ‖dχ k i x‖) atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hop
          (fun _ => norm_nonneg _) hcoord
      exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
    have hBae : ∀ᵐ x ∂(volume : Measure (PParabolic.Space n)),
        Tendsto (fun k => B k x) atTop (𝓝 0) := by
      filter_upwards with x
      simpa only [B, mul_zero] using (hdiPoint x).const_mul (u.toFun x)
    have hbound (k : ℕ) : ∀ᵐ x ∂(volume : Measure (PParabolic.Space n)),
        ‖B k x‖ ≤ ‖C * ‖u.toFun x‖‖ := by
      apply Eventually.of_forall
      intro x
      have hbasis : ‖PParabolic.FunctionSpaces.Internal.basisVec i‖ ≤ 1 := by simp [PParabolic.FunctionSpaces.Internal.basisVec, Pi.norm_single]
      have hdle : ‖dχ k i x‖ ≤ C := by
        calc
          _ ≤ ‖fderiv ℝ (χ k) x‖ * ‖PParabolic.FunctionSpaces.Internal.basisVec i‖ := (fderiv ℝ (χ k) x).le_opNorm _
          _ ≤ (C/((k:ℝ)+1))*1 := by
            exact mul_le_mul ((hχ k).2.2.2 x) hbasis (norm_nonneg _) (div_nonneg hC (by positivity))
          _ = C/((k:ℝ)+1) := by ring
          _ ≤ C := by
            apply (div_le_self hC ?_)
            norm_num
      calc
        ‖B k x‖ = ‖u.toFun x‖ * ‖dχ k i x‖ := norm_mul _ _
        _ ≤ ‖u.toFun x‖ * C := mul_le_mul_of_nonneg_left hdle (norm_nonneg _)
        _ = C * ‖u.toFun x‖ := by ring
        _ = ‖C * ‖u.toFun x‖‖ := by rw [Real.norm_of_nonneg (mul_nonneg hC (norm_nonneg _))]
    have hdom : MemLp (fun x => C * ‖u.toFun x‖) p.q volume := hu.norm.const_mul C
    have hBlim : Tendsto (fun k => eLpNorm (B k) p.q volume) atTop (𝓝 0) := by
      have ht := PParabolic.FunctionSpaces.Internal.SobolevTruncation.tendsto_eLpNorm_sub_zero_of_tendsto_ae_of_dominated
        p.q_ne_zero p.q_lt_top.ne (fun k => (hBmem k).aestronglyMeasurable) MemLp.zero hdom hbound hBae
      have htarget : Tendsto (fun k => eLpNorm
          (fun x => B k x - (0 : PParabolic.Space n → ℝ) x) p.q volume) atTop (𝓝 0) := ht
      simpa only [Pi.zero_apply, sub_zero] using htarget
    have hAm (k : ℕ) : MemLp (A k) p.q volume := by
      have hχm : MemLp (χ k) ⊤ volume :=
        (hχ k).1.continuous.memLp_of_hasCompactSupport (hχ k).2.1
      have hh : MemLp (fun x => χ k x * u.grad x i) p.q volume := hχm.mul (hgrad i)
      exact hh.sub (hgrad i)
    have hdecomp (k : ℕ) : (fun x => (zk k).toW1pFunction.grad x i-u.grad x i) = A k+B k := by
      funext x
      rw [hzkG k]
      dsimp [A,B,dχ]
      ring
    have hsum : Tendsto (fun k => eLpNorm (A k+B k) p.q volume) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using hA.add hBlim)
        (fun _ => zero_le)
      intro k
      exact eLpNorm_add_le Fact.out
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ => zero_le)
    intro k
    apply le_of_eq
    apply eLpNorm_congr_ae
    exact Eventually.of_forall fun x => congrFun (hdecomp k) x
  exact PParabolic.FunctionSpaces.Internal.exists_w10p_of_eLpNorm_tendsto p u.memLp u.gradMemLp zk
    (by simpa only [Measure.restrict_univ] using hvalue)
    (by intro i; simpa only [Measure.restrict_univ] using hgradient i)


set_option maxHeartbeats 600000 in
private theorem growth_whole_space_zero_trace_of_energy {n : ℕ} {p : Exponent} {b c : ℝ}
    {v : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hE : HasEnergyOn p Set.univ b c v G) :
    ∀ᵐ t ∂volume.restrict (Ioo b c), ∃ w : W10pFunction (Set.univ : Set (Space n)) p.q,
        (fun x => v (x,t)) =ᵐ[spatialMeasure Set.univ] w.toW1pFunction.toFun ∧
        (fun x i => G (x,t) i) =ᵐ[spatialMeasure Set.univ] w.toW1pFunction.grad := by
  obtain ⟨V, _, hV⟩ := Existence.Internal.exists_raw_lp_sections_unbounded Set.univ b c p v hE.value_memLp
  obtain ⟨J, _, hJ⟩ := Existence.Internal.exists_raw_lp_sections_unbounded Set.univ b c p G hE.gradient_memLp
  have hav : ∀ᵐ t ∂volume.restrict (Ioo b c), MemLp (fun x => v (x,t)) p.q (spatialMeasure Set.univ) :=
    ae_timeMeasure_iff.mp (hV.mono fun t ht => (Lp.memLp (V t)).ae_eq ht)
  have hag : ∀ᵐ t ∂volume.restrict (Ioo b c), MemLp (fun x => G (x,t)) p.q (spatialMeasure Set.univ) :=
    ae_timeMeasure_iff.mp (hJ.mono fun t ht => (Lp.memLp (J t)).ae_eq ht)
  filter_upwards [hav, hag, hE.weakGradient] with t ht htG htweak
  let u : W1pFunction (Set.univ : Set (Space n)) p.q :=
    ⟨fun x => v (x,t), fun x i => G (x,t) i, ht, fun i => htG.eval_piLp i, htweak⟩
  obtain ⟨w, hw, hg⟩ := exists_w10p_univ_of_w1p p u
  exact ⟨w, EventuallyEq.of_eq hw.symm, EventuallyEq.of_eq hg.symm⟩

private theorem growth_uniform_slice_square_of_mass {n : ℕ} {a c : ℝ} {v : Space n × ℝ → ℝ}
    (hv : MemLp v ∞ (cylinderMeasure Set.univ a c))
    (hpos : ∀ᵐ z ∂cylinderMeasure Set.univ a c, 0 ≤ v z)
    {B : ℝ≥0∞} (hmass : B < ⊤)
    (hB : ∀ᵐ t ∂volume.restrict (Ioo a c), sliceMass Set.univ v t ≤ B) :
    ∃ C : ℝ, ∀ᵐ t ∂volume.restrict (Ioo a c),
      MemLp (fun x => v (x,t)) 2 (spatialMeasure Set.univ) ∧
      (∫ x in Set.univ, (v (x,t)) ^ 2) ≤ C := by
  let μ : Measure (Space n) := spatialMeasure Set.univ
  let ν : Measure ℝ := volume.restrict (Ioo a c)
  let M := lpNorm v ∞ (cylinderMeasure Set.univ a c)
  have hM : 0 ≤ M := lpNorm_nonneg
  have hm : AEStronglyMeasurable v (μ.prod ν) := hv.aestronglyMeasurable
  have hp : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, 0 ≤ v (x,t) := ae_spatial_sections hpos
  have hvb : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, ‖v (x,t)‖ ≤ M :=
    ae_spatial_sections (ae_le_lpNorm_exponent_top hv)
  refine ⟨M * B.toReal, ?_⟩
  filter_upwards [hm.prodMk_right, hp, hvb, hB] with t ht ht₀ htM hmass_t
  have hi : Integrable (fun x => v (x,t)) μ :=
    (lintegral_ofReal_ne_top_iff_integrable ht ht₀).mp (hmass_t.trans_lt hmass).ne
  have hsquare : Integrable (fun x => (v (x,t)) ^ 2) μ := by
    refine (hi.const_mul M).mono' (ht.pow 2) ?_
    filter_upwards [ht₀, htM] with x hx hx'
    rw [Real.norm_of_nonneg hx] at hx'
    rw [Real.norm_of_nonneg (sq_nonneg _), pow_two]
    exact mul_le_mul_of_nonneg_right hx' hx
  have hv2 : MemLp (fun x => v (x,t)) 2 μ := by
    apply (integrable_norm_rpow_iff ht (by norm_num) (by norm_num)).mp
    norm_num
    simpa only [Real.norm_eq_abs, Real.rpow_natCast, sq_abs] using hsquare
  refine ⟨hv2, ?_⟩
  calc
    (∫ x in Set.univ, (v (x,t)) ^ 2) ≤ ∫ x, M * v (x,t) ∂μ := by
      apply integral_mono_ae hsquare (hi.const_mul M)
      filter_upwards [ht₀, htM] with x hx hx'
      rw [Real.norm_of_nonneg hx] at hx'
      exact (pow_two (v (x,t))) ▸ mul_le_mul_of_nonneg_right hx' hx
    _ = M * (sliceMass Set.univ v t).toReal := by
      rw [integral_const_mul, integral_eq_lintegral_of_nonneg_ae ht₀ ht]
      rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hmass.ne hmass_t) hM

open FunctionSpaces.Internal.Evolution (ae_mem_Ioo_imp_of_ae_timeMeasure)
open scoped NNReal

/-- For an existing continuous Hilbert path, the literal square-average inlet
identifies its initial slice if the inlet is spatially a.e. measurable. -/
private theorem identified_slice_of_measurable_square_average {n : ℕ} {D : Set (Space n)}
    {b c : ℝ} (hbc : b < c) (v : Space n × ℝ → ℝ) (U : HPath D b c)
    (hmeas : AEMeasurable (fun x => v (x,b)) (spatialMeasure D))
    (hU : ∀ᵐ t ∂timeMeasure b c, IsIdentifiedSlice v U (Time.toClosed t))
    (htrace : Tendsto (fun ε : {ε : ℝ // 0 < ε} =>
      positiveInitialSquareAverage D b (fun z => v z - v (z.1,b)) ε ε.2)
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0)) :
    IsIdentifiedSlice v U (initialTime hbc) := by
  let μ := spatialMeasure D
  let u₀ := U (initialTime hbc)
  let m (t : ℝ) := ∫⁻ x, ENNReal.ofReal ((v (x,t) - v (x,b)) ^ 2) ∂μ
  have hm (t : ℝ) (ht : AEStronglyMeasurable (fun x => v (x,t)) μ) :
      m t = eLpNorm (fun x => v (x,t) - v (x,b)) 2 μ ^ (2 : ℕ) := by
    have hpow : eLpNorm (fun x => v (x,t) - v (x,b)) 2 μ ^ (2 : ℕ) =
        ∫⁻ x, ‖v (x,t) - v (x,b)‖ₑ ^ (2 : ℕ) ∂μ := by
      simpa using (eLpNorm_nnreal_pow_eq_lintegral (μ := μ)
        (f := fun x => v (x,t) - v (x,b)) (p := (2 : ℝ≥0)) (by norm_num)
        (ht.sub hmeas.aestronglyMeasurable))
    rw [hpow]
    apply lintegral_congr
    intro x
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have hs : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Ioo b c →
      ∃ τ : Time b c, τ.val = t ∧ IsIdentifiedSlice v U (Time.toClosed τ) :=
    ae_mem_Ioo_imp_of_ae_timeMeasure (hU.mono fun t ht => ⟨t, rfl, ht⟩)
  have hnorm : eLpNorm (fun x => v (x,b) - u₀ x) 2 μ = 0 := by
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add ?_) bot_le
    intro k hk _
    rw [zero_add]
    let r : ℝ := (k : ℝ) / 2
    have hr : 0 < r := half_pos (by exact_mod_cast hk)
    obtain ⟨d, hd, hUclose⟩ := Metric.continuousAt_iff.mp
      (U.continuous.continuousAt (x := initialTime hbc)) r hr
    let L := min d (c - b)
    have hL : 0 < L := lt_min hd (sub_pos.mpr hbc)
    let F := comap (Subtype.val : {ε : ℝ // 0 < ε} → ℝ) (𝓝[>] (0 : ℝ))
    have : F.NeBot := comap_coe_neBot_of_le_principal
      (l := 𝓝[>] (0 : ℝ)) (s := Ioi 0) inf_le_right
    have havg : ∀ᶠ ε : {ε : ℝ // 0 < ε} in F,
        positiveInitialSquareAverage D b (fun z => v z - v (z.1,b)) ε ε.2 <
          ENNReal.ofReal (r ^ 2) :=
      htrace.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hr)))
    have hshort : ∀ᶠ ε : {ε : ℝ // 0 < ε} in F, ε.val < L := by
      have hnear : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioo (0 : ℝ) L := Ioo_mem_nhdsGT hL
      exact eventually_comap.mpr (hnear.mono fun _ ht _ he => he ▸ ht.2)
    obtain ⟨ε, hεavg, hεshort⟩ := (havg.and hshort).exists
    let I := Ioo b (b + ε.val)
    have hI : I ⊆ Ioo b c := fun t ht =>
      ⟨ht.1, ht.2.trans (by linarith [hεshort.trans_le (min_le_right d (c-b))])⟩
    have hvol : (volume : Measure ℝ) I = ENNReal.ofReal ε.val := by
      simp [I, Real.volume_Ioo]
    have hchoose : ∃ t : ℝ, t ∈ I ∧ (∃ τ : Time b c, τ.val = t ∧
        IsIdentifiedSlice v U (Time.toClosed τ)) ∧ m t < ENNReal.ofReal (r ^ 2) := by
      by_contra! hnone
      have hlo : (∫⁻ t in I, ENNReal.ofReal (r ^ 2)) ≤ ∫⁻ t in I, m t := by
        apply lintegral_mono_ae
        apply (ae_restrict_iff' measurableSet_Ioo).mpr
        filter_upwards [hs] with t ht htI
        exact hnone t htI (ht (hI htI))
      rw [setLIntegral_const, hvol] at hlo
      have hδ : ENNReal.ofReal ε.val ≠ 0 := (ENNReal.ofReal_pos.mpr ε.2).ne'
      change (ENNReal.ofReal ε.val)⁻¹ * (∫⁻ t in I, m t) < ENNReal.ofReal (r ^ 2) at hεavg
      have hl := mul_le_mul_of_nonneg_left hlo (show 0 ≤ (ENNReal.ofReal ε.val)⁻¹ from bot_le)
      rw [mul_comm (ENNReal.ofReal (r ^ 2)), ← mul_assoc,
        ENNReal.inv_mul_cancel hδ ENNReal.ofReal_ne_top, one_mul] at hl
      exact (not_lt_of_ge hl) hεavg
    obtain ⟨t, htI, ⟨τ, rfl, htU⟩, hmt⟩ := hchoose
    have hvτ : AEStronglyMeasurable (fun x => v (x,τ.val)) μ :=
      htU.memLp.aestronglyMeasurable
    have hdiffv : eLpNorm (fun x => v (x,b) - v (x,τ.val)) 2 μ ≤ ENNReal.ofReal r := by
      rw [hm τ.val hvτ, ENNReal.ofReal_pow hr.le] at hmt
      have hra : eLpNorm (fun x => v (x,τ.val) - v (x,b)) 2 μ < ENNReal.ofReal r := by
        by_contra! hcontra
        exact not_lt_of_ge (pow_le_pow_left' hcontra 2) hmt
      have hev : (fun x => v (x,b) - v (x,τ.val)) =
          -(fun x => v (x,τ.val) - v (x,b)) := by ext x; exact (neg_sub _ _).symm
      simpa only [hev, eLpNorm_neg] using hra.le
    have hdist : dist (Time.toClosed τ) (initialTime hbc) < d := by
      change dist τ.val b < d
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr htI.1)]
      exact (sub_lt_iff_lt_add'.mpr htI.2).trans (hεshort.trans_le (min_le_left d (c-b)))
    have hnormU : ‖U (Time.toClosed τ) - u₀‖ < r := by
      simpa only [dist_eq_norm, u₀] using hUclose hdist
    have hdiffU : eLpNorm (fun x => v (x,τ.val) - u₀ x) 2 μ ≤ ENNReal.ofReal r := by
      have heq : (fun x => v (x,τ.val) - u₀ x) =ᵐ[μ]
          (U (Time.toClosed τ) - u₀ : ValueLp D) := by
        filter_upwards [htU, Lp.coeFn_sub (U (Time.toClosed τ)) u₀] with x hx hsub
        exact (congrArg (fun y : ℝ => y - u₀ x) hx).trans hsub.symm
      rw [eLpNorm_congr_ae heq, ← Lp.enorm_def, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal hnormU.le
    have he : (fun x => v (x,b) - u₀ x) =
        (fun x => v (x,b) - v (x,τ.val)) + (fun x => v (x,τ.val) - u₀ x) := by
      ext x
      simp only [Pi.add_apply, sub_add_sub_cancel]
    calc
      eLpNorm (fun x => v (x,b) - u₀ x) 2 μ ≤
          eLpNorm (fun x => v (x,b) - v (x,τ.val)) 2 μ +
            eLpNorm (fun x => v (x,τ.val) - u₀ x) 2 μ := by
        rw [he]
        exact eLpNorm_add_le (by norm_num)
      _ ≤ ENNReal.ofReal r + ENNReal.ofReal r := add_le_add hdiffv hdiffU
      _ = (k : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_add hr.le hr.le, show r + r = (k : ℝ) by dsimp [r]; ring]
        exact ENNReal.ofReal_coe_nnreal
  have hzero := (eLpNorm_eq_zero_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0)).mp hnorm
  filter_upwards [hzero] with x hx
  exact sub_eq_zero.mp hx

set_option maxHeartbeats 2000000 in
private theorem growth_energy_of_ae_mass_bound {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (h₂ : 2 < p.val)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (b c : ℝ) (hbc : b < c)
    (v f : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) :
    (@PParabolic.Coefficient.IsWeakSolutionWith n p A
      (spaceTimeCylinder (Set.univ : Set (Space n)) b c) v G f) →
    (∀ᵐ z ∂volume.restrict (spaceTimeCylinder (Set.univ : Set (Space n)) b c), 0 ≤ v z) →
    MemLp v ∞ (volume.restrict (spaceTimeCylinder (Set.univ : Set (Space n)) b c)) →
    (∀ᵐ z ∂volume.restrict (spaceTimeCylinder (Set.univ : Set (Space n)) b c), 0 ≤ f z) →
    HasCompactSupport f → ∀ {S : ℝ≥0∞}, S < ⊤ →
    (∀ᵐ t ∂volume.restrict (Ioo b c), sliceMass Set.univ v t ≤ S) →
    AEMeasurable (fun x => v (x,b)) (spatialMeasure (Set.univ : Set (Space n))) →
    Tendsto (fun ε : {ε : ℝ // 0 < ε} =>
      positiveInitialSquareAverage (Set.univ : Set (Space n)) b (fun z => v z - v (z.1,b)) ε ε.2)
      (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) →
    truncatedGrowthNorm p v 0 b + sourceGrowthNorm p f b c < ⊤ →
    ∃ (U : HPath (Set.univ : Set (Space n)) b c)
      (Z : Time b c → MixedGraph p (isOpen_univ : IsOpen (Set.univ : Set (Space n))))
      (d : Time b c → StrongDual ℝ (MixedGraph p (isOpen_univ : IsOpen (Set.univ : Set (Space n))))),
      MemLp Z p.q (timeMeasure b c) ∧ MemLp d p.dual.q (timeMeasure b c) ∧
        HasEnergyDerivative (sourceMixedInclusion p isOpen_univ) U.interior d ∧
        IsIdentifiedSlice v U (initialTime hbc) ∧
        (∀ᵐ t ∂timeMeasure b c, sourceMixedInclusion p isOpen_univ (Z t) = U.interior t ∧
          IsIdentifiedSlice v U (Time.toClosed t) ∧
          ((Z t).val.fst.val.snd : Space n → HilbertVec n) =ᵐ[spatialMeasure (Set.univ : Set (Space n))]
            fun x => G (x,t.val)) := by
  intro hv hv₀ hvB hf₀ hfcomp S hmass hS hmeas htrace _
  have hE := growth_global_raw_energy hn p (ν := ν) (Λ := Λ) A hbc hv hv₀ hvB hf₀ hfcomp hmass hS
  have htraceZ := growth_whole_space_zero_trace_of_energy hE
  have hμ := growth_cylinder_measure_eq (Set.univ : Set (Space n)) b c
  have h2 := growth_uniform_slice_square_of_mass (hμ.symm ▸ hvB) (hμ.symm ▸ hv₀) hmass hS
  have hf2 := growth_source_memLp_two hv.1.source_memLp hfcomp
  obtain ⟨U, Z, d, hZ, hd, hder, hU⟩ := growth_closed_path (n := n) (ν := ν) (Λ := Λ)
    (by omega) p h₂.le A isOpen_univ hbc hv hE htraceZ h2 hf2
  have hbottom := identified_slice_of_measurable_square_average hbc v U hmeas
    (hU.mono fun _ ht => ht.2.1) htrace
  exact ⟨U, Z, d, hZ, hd, hder, hbottom, hU⟩

set_option maxHeartbeats 2000000 in
/-- The whole-space growth solution carries its physical gradient and the literal
averaged incoming slice on one continuous Hilbert path. -/
theorem exists_wholeSpaceGrowthEnergy {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (h₂ : 2 < p.val)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (b c : ℝ) (hbc : b < c)
    (v f : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) :
    (@PParabolic.Coefficient.IsWeakSolutionWith n p A
      (spaceTimeCylinder (Set.univ : Set (Space n)) b c) v G f) →
    (∀ᵐ z ∂volume.restrict (spaceTimeCylinder (Set.univ : Set (Space n)) b c), 0 ≤ v z) →
    MemLp v ∞ (volume.restrict (spaceTimeCylinder (Set.univ : Set (Space n)) b c)) →
    (∀ᵐ z ∂volume.restrict (spaceTimeCylinder (Set.univ : Set (Space n)) b c), 0 ≤ f z) →
    HasCompactSupport f → wholeSpaceMassSup v b c < ⊤ →
    AEMeasurable (fun x => v (x,b)) (spatialMeasure (Set.univ : Set (Space n))) →
    Tendsto (fun ε : {ε : ℝ // 0 < ε} =>
      positiveInitialSquareAverage (Set.univ : Set (Space n)) b (fun z => v z - v (z.1,b)) ε ε.2)
      (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) →
    truncatedGrowthNorm p v 0 b + sourceGrowthNorm p f b c < ⊤ →
    ∃ (U : HPath (Set.univ : Set (Space n)) b c)
      (Z : Time b c → MixedGraph p (isOpen_univ : IsOpen (Set.univ : Set (Space n))))
      (d : Time b c → StrongDual ℝ (MixedGraph p (isOpen_univ : IsOpen (Set.univ : Set (Space n))))),
      MemLp Z p.q (timeMeasure b c) ∧ MemLp d p.dual.q (timeMeasure b c) ∧
        HasEnergyDerivative (sourceMixedInclusion p isOpen_univ) U.interior d ∧
        IsIdentifiedSlice v U (initialTime hbc) ∧
        (∀ᵐ t ∂timeMeasure b c, sourceMixedInclusion p isOpen_univ (Z t) = U.interior t ∧
          IsIdentifiedSlice v U (Time.toClosed t) ∧
          ((Z t).val.fst.val.snd : Space n → HilbertVec n) =ᵐ[spatialMeasure (Set.univ : Set (Space n))]
            fun x => G (x,t.val)) := by
  intro hv hv₀ hvB hf₀ hfcomp hmass hmeas htrace hbudget
  have hS : ∀ᵐ t ∂volume.restrict (Ioo b c), sliceMass Set.univ v t ≤ wholeSpaceMassSup v b c := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact le_iSup (fun τ : Time b c => sliceMass Set.univ v τ.val) ⟨t, ht⟩
  exact growth_energy_of_ae_mass_bound hn p h₂ ν Λ ν₁ A b c hbc v f G
    hv hv₀ hvB hf₀ hfcomp hmass hS hmeas htrace hbudget

/-- The whole-space growth solution has a continuous Hilbert path identifying
its almost-everywhere interior slices and its literal incoming slice. -/
theorem exists_wholeSpaceGrowthPath {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (h₂ : 2 < p.val)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (b c : ℝ) (hbc : b < c)
    (v f : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) :
    (@PParabolic.Coefficient.IsWeakSolutionWith n p A
      (spaceTimeCylinder (Set.univ : Set (Space n)) b c) v G f) →
    (∀ᵐ z ∂volume.restrict (spaceTimeCylinder (Set.univ : Set (Space n)) b c), 0 ≤ v z) →
    MemLp v ∞ (volume.restrict (spaceTimeCylinder (Set.univ : Set (Space n)) b c)) →
    (∀ᵐ z ∂volume.restrict (spaceTimeCylinder (Set.univ : Set (Space n)) b c), 0 ≤ f z) →
    HasCompactSupport f → wholeSpaceMassSup v b c < ⊤ →
    AEMeasurable (fun x => v (x,b)) (spatialMeasure (Set.univ : Set (Space n))) →
    Tendsto (fun ε : {ε : ℝ // 0 < ε} =>
      positiveInitialSquareAverage (Set.univ : Set (Space n)) b (fun z => v z - v (z.1,b)) ε ε.2)
      (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) →
    truncatedGrowthNorm p v 0 b + sourceGrowthNorm p f b c < ⊤ →
    ∃ (U : HPath (Set.univ : Set (Space n)) b c),
      (∀ᵐ t ∂timeMeasure b c, IsIdentifiedSlice v U (Time.toClosed t)) ∧
        IsIdentifiedSlice v U (initialTime hbc) := by
  intro hv hv₀ hvB hf₀ hfcomp hmass hmeas htrace hbudget
  obtain ⟨U, _, _, _, _, _, hbottom, hU⟩ :=
    exists_wholeSpaceGrowthEnergy hn p h₂ ν Λ ν₁ A b c hbc v f G
      hv hv₀ hvB hf₀ hfcomp hmass hmeas htrace hbudget
  exact ⟨U, hU.mono fun _ ht => ht.2.1, hbottom⟩

open scoped Pointwise

private def growthBallMass {n : ℕ} (R : ℝ) (u : ValueLp (Set.univ : Set (Space n))) : ℝ :=
  ∫ x in euclideanBall R, max (u x) 0

private theorem growth_ball_mass_integrable {n : ℕ} (R : ℝ)
    (u : ValueLp (Set.univ : Set (Space n))) :
    IntegrableOn (fun x => max (u x) 0) (euclideanBall R) volume := by
  have : IsFiniteMeasure (volume.restrict (euclideanBall (n := n) R)) :=
    isFiniteMeasure_restrict.mpr
      (Regularity.Internal.LocalEnergy.Moser.volume_euclideanBall_lt_top R).ne
  have hu : MemLp (u : Space n → ℝ) 2 (volume : Measure (Space n)) := by
    simpa only [spatialMeasure, Measure.restrict_univ] using Lp.memLp u
  refine ((hu.restrict (euclideanBall R)).norm.integrable one_le_two).mono'
    (((hu.restrict (euclideanBall R)).aemeasurable.max aemeasurable_const).aestronglyMeasurable) ?_
  exact ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)

private theorem growth_ball_mass_ofReal {n : ℕ} (R : ℝ)
    (u : ValueLp (Set.univ : Set (Space n))) :
    ENNReal.ofReal (growthBallMass R u) = ∫⁻ x in euclideanBall R, ENNReal.ofReal (u x) := by
  rw [growthBallMass, ofReal_integral_eq_lintegral_ofReal (growth_ball_mass_integrable R u)
    (ae_of_all _ fun x => le_max_right (u x) 0)]
  apply lintegral_congr
  intro x
  by_cases hx : 0 ≤ u x
  · rw [max_eq_left hx]
  · rw [max_eq_right (le_of_not_ge hx), ENNReal.ofReal_zero,
      ENNReal.ofReal_eq_zero.mpr (le_of_not_ge hx)]

private theorem growth_ball_mass_sub_le {n : ℕ} (R : ℝ)
    (u w : ValueLp (Set.univ : Set (Space n))) :
    |growthBallMass R u - growthBallMass R w| ≤
      (volume (euclideanBall (n := n) R)).toReal ^ (1 / (2 : ℝ)) * ‖u - w‖ := by
  let μ : Measure (Space n) := volume.restrict (euclideanBall R)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (Regularity.Internal.LocalEnergy.Moser.volume_euclideanBall_lt_top R).ne
  have hu : MemLp ((u - w : ValueLp (Set.univ : Set (Space n))) : Space n → ℝ) 2 volume := by
    simpa only [spatialMeasure, Measure.restrict_univ] using Lp.memLp (u - w)
  have he : (fun x => (u - w) x) =ᵐ[volume] fun x => u x - w x := by
    have he' : (fun x => (u - w) x) =ᵐ[spatialMeasure (Set.univ : Set (Space n))]
        fun x => u x - w x := Lp.coeFn_sub u w
    simpa only [spatialMeasure, Measure.restrict_univ] using he'
  have hd : MemLp (fun x => u x - w x) 2 volume := hu.ae_eq he
  have hdμ := hd.restrict (euclideanBall R)
  have hsq : (∫ x, |u x - w x| ^ (2 : ℝ) ∂μ) ≤ ‖u - w‖ ^ 2 := by
    simp only [Real.rpow_two, sq_abs]
    have heq : (∫ x, (u x - w x) ^ 2) = ‖u - w‖ ^ 2 := by
      have heq' : (∫ x, (u x - w x) ^ 2 ∂spatialMeasure Set.univ) = ‖u - w‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        apply integral_congr_ae
        have h := show (fun x => (u - w) x) =ᵐ[spatialMeasure (Set.univ : Set (Space n))]
          fun x => u x - w x by simpa only [spatialMeasure, Measure.restrict_univ] using he
        filter_upwards [h] with x hx
        rw [hx, Real.inner_apply, pow_two]
      simpa only [spatialMeasure, Measure.restrict_univ] using heq'
    rw [← heq]
    exact setIntegral_le_integral hd.integrable_sq (ae_of_all _ fun x => sq_nonneg _)
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg
    (μ := μ) (show (2 : ℝ).HolderConjugate 2 by norm_num [Real.holderConjugate_iff])
    (ae_of_all _ fun x => abs_nonneg (u x - w x)) (ae_of_all _ fun _ => zero_le_one)
    (by simpa only [ENNReal.ofReal_ofNat, Real.norm_eq_abs] using hdμ.norm)
    (memLp_const (1 : ℝ))
  have hvol : μ.real univ = (volume (euclideanBall (n := n) R)).toReal := by
    simp [μ, measureReal_def]
  simp only [mul_one, Real.one_rpow, integral_const, smul_eq_mul, mul_one, hvol] at hholder
  have hpow : (‖u - w‖ ^ 2) ^ (1 / (2 : ℝ)) = ‖u - w‖ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  calc
    |growthBallMass R u - growthBallMass R w| ≤ ∫ x, |u x - w x| ∂μ := by
      rw [growthBallMass, growthBallMass,
        ← integral_sub (growth_ball_mass_integrable R u) (growth_ball_mass_integrable R w)]
      refine abs_integral_le_integral_abs.trans (integral_mono_ae ?_ ((hdμ.integrable one_le_two).abs) ?_)
      · exact ((growth_ball_mass_integrable R u).sub (growth_ball_mass_integrable R w)).abs
      · exact ae_of_all _ fun x => abs_max_sub_max_le_abs _ _ _
    _ ≤ _ := hholder.trans (by
      rw [mul_comm, ← hpow]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
        (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) hsq (by norm_num))
        (Real.rpow_nonneg ENNReal.toReal_nonneg _))

private theorem growth_ball_volume_scale {n : ℕ} {R : ℝ} (hR : 0 < R) :
    (volume (euclideanBall (n := n) R)).toReal =
      R ^ n * (volume (euclideanBall (n := n) 1)).toReal := by
  have he : euclideanBall (n := n) R = R • euclideanBall (n := n) 1 := by
    ext x
    constructor
    · intro hx
      refine ⟨R⁻¹ • x, ?_, ?_⟩
      · change spatialLength (R⁻¹ • x) < 1
        rw [Analysis.spatialLength_smul, abs_of_pos (inv_pos.mpr hR), ← div_eq_inv_mul]
        exact (div_lt_one hR).mpr hx
      · change R • (R⁻¹ • x) = x
        rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
    · rintro ⟨y, hy, rfl⟩
      change spatialLength (R • y) < R
      rw [Analysis.spatialLength_smul, abs_of_pos hR]
      exact mul_lt_of_lt_one_right hR hy
  rw [he, Measure.addHaar_smul_of_nonneg volume hR.le, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  simp only [Space, Module.finrank_pi, Fintype.card_fin]

private theorem growth_weighted_ball_bound {n : ℕ} (a ρ R : ℝ)
    (ha : (n : ℝ) / 2 ≤ a) (hρ : 0 < ρ) (hR : ρ < R)
    (u w : ValueLp (Set.univ : Set (Space n))) :
    |R ^ (-a) * growthBallMass R u - R ^ (-a) * growthBallMass R w| ≤
      (volume (euclideanBall (n := n) 1)).toReal ^ (1 / (2 : ℝ)) *
        ρ ^ ((n : ℝ) / 2 - a) * ‖u - w‖ := by
  have hR₀ := hρ.trans hR
  have hw : 0 ≤ R ^ (-a) := Real.rpow_nonneg hR₀.le _
  rw [← mul_sub, abs_mul, abs_of_nonneg hw]
  refine (mul_le_mul_of_nonneg_left (growth_ball_mass_sub_le R u w) hw).trans ?_
  rw [growth_ball_volume_scale hR₀, Real.mul_rpow (by positivity) ENNReal.toReal_nonneg,
    ← Real.rpow_natCast, ← Real.rpow_mul hR₀.le, ← mul_assoc, ← mul_assoc,
    ← Real.rpow_add hR₀, mul_comm (R ^ _)]
  rw [show -a + (n : ℝ) * (1 / 2) = (n : ℝ) / 2 - a by ring]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hρ hR.le (sub_nonpos.mpr ha))
      (Real.rpow_nonneg ENNReal.toReal_nonneg _)) (norm_nonneg _)

private theorem growth_norm_on_path {n : ℕ} (p : Exponent) {ρ b c : ℝ}
    (hρ : 0 < ρ) (ha : (n : ℝ) / 2 ≤ growthNu n p.val)
    (U : HPath (Set.univ : Set (Space n)) b c) (v₀ : Space n × ℝ → ℝ)
    (hv₀ : ∀ t : ClosedTime b c, IsIdentifiedSlice v₀ U t) :
    (∀ t : ClosedTime b c, truncatedGrowthNorm p v₀ ρ t.val < ⊤) ∧
    (∀ s t : ClosedTime b c,
      |(truncatedGrowthNorm p v₀ ρ t.val).toReal - (truncatedGrowthNorm p v₀ ρ s.val).toReal| ≤
        (volume (euclideanBall (n := n) 1)).toReal ^ (1 / (2 : ℝ)) *
          ρ ^ ((n : ℝ) / 2 - growthNu n p.val) * ‖U t - U s‖) := by
  let a := growthNu n p.val
  let K := (volume (euclideanBall (n := n) 1)).toReal ^ (1 / (2 : ℝ)) * ρ ^ ((n : ℝ) / 2 - a)
  have hK : 0 ≤ K := mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
    (Real.rpow_nonneg hρ.le _)
  let W (R : {R : ℝ // ρ < R}) (u : ValueLp (Set.univ : Set (Space n))) :=
    R.val ^ (-a) * growthBallMass R.val u
  let N (u : ValueLp (Set.univ : Set (Space n))) := ⨆ R, ENNReal.ofReal (W R u)
  have hN (t : ClosedTime b c) : truncatedGrowthNorm p v₀ ρ t.val = N (U t) := by
    unfold truncatedGrowthNorm N
    congr 1
    funext R
    dsimp only [W]
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (hρ.trans R.2).le _), growth_ball_mass_ofReal]
    congr 1
    apply lintegral_congr_ae
    have he := (hv₀ t).filter_mono (ae_mono (Measure.restrict_mono
      (subset_univ (euclideanBall (n := n) R.val)) (le_refl volume)))
    exact he.mono fun x hx => congrArg ENNReal.ofReal hx
  have hle (u w : ValueLp (Set.univ : Set (Space n))) :
      N u ≤ N w + ENNReal.ofReal (K * ‖u - w‖) := by
    apply iSup_le
    intro R
    have hW : W R u ≤ W R w + K * ‖u - w‖ := by
      have h := growth_weighted_ball_bound a ρ R.val ha hρ R.2 u w
      exact sub_le_iff_le_add'.mp ((le_abs_self _).trans h)
    have hw : 0 ≤ W R w := mul_nonneg (Real.rpow_nonneg (hρ.trans R.2).le _)
      (integral_nonneg fun _ => le_max_right _ _)
    calc
      ENNReal.ofReal (W R u) ≤ ENNReal.ofReal (W R w + K * ‖u - w‖) :=
        ENNReal.ofReal_le_ofReal hW
      _ = ENNReal.ofReal (W R w) + ENNReal.ofReal (K * ‖u - w‖) :=
        ENNReal.ofReal_add hw (mul_nonneg hK (norm_nonneg _))
      _ ≤ N w + ENNReal.ofReal (K * ‖u - w‖) := add_le_add
        (le_iSup (fun R => ENNReal.ofReal (W R w)) R) le_rfl
  have hz : N 0 = 0 := by
    apply le_antisymm (iSup_le fun R => ?_) bot_le
    have hm : growthBallMass R.val (0 : ValueLp (Set.univ : Set (Space n))) = 0 := by
      unfold growthBallMass
      calc
        _ = ∫ x in euclideanBall R.val, (0 : ℝ) := by
          apply integral_congr_ae
          have he := (Lp.coeFn_zero ℝ 2 (spatialMeasure (Set.univ : Set (Space n)))).filter_mono
            (ae_mono (Measure.restrict_mono (subset_univ (euclideanBall R.val)) (le_refl volume)))
          filter_upwards [he] with x hx
          simp only [hx, Pi.zero_apply, max_self]
        _ = 0 := integral_zero _ _
    simp [W, hm]
  have hfin (u : ValueLp (Set.univ : Set (Space n))) : N u < ⊤ := by
    refine (hle u 0).trans_lt ?_
    rw [hz, zero_add]
    exact ENNReal.ofReal_lt_top
  have hreal (u w : ValueLp (Set.univ : Set (Space n))) :
      (N u).toReal - (N w).toReal ≤ K * ‖u - w‖ := by
    apply sub_le_iff_le_add'.mpr
    have h := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨(hfin w).ne, ENNReal.ofReal_ne_top⟩) (hle u w)
    rwa [ENNReal.toReal_add (hfin w).ne ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (mul_nonneg hK (norm_nonneg _))] at h
  refine ⟨fun t => hN t ▸ hfin (U t), fun s t => ?_⟩
  rw [hN t, hN s, abs_sub_le_iff]
  exact ⟨hreal (U t) (U s), norm_sub_rev (U s) (U t) ▸ hreal (U s) (U t)⟩

private theorem growth_running_on_path {n : ℕ} (p : Exponent) {ρ b c : ℝ}
    (v : Space n × ℝ → ℝ)
    (hfin : ∀ t : ClosedTime b c, truncatedGrowthNorm p v ρ t.val < ⊤)
    (hcont : Continuous fun t : ClosedTime b c => (truncatedGrowthNorm p v ρ t.val).toReal) :
    (∀ t : ClosedTime b c, runningGrowthNorm p v ρ b t.val < ⊤ ∧
      ∃ s ∈ Icc b t.val, runningGrowthNorm p v ρ b t.val = truncatedGrowthNorm p v ρ s) ∧
    Continuous (fun t : ClosedTime b c => (runningGrowthNorm p v ρ b t.val).toReal) := by
  let clip (t s : ClosedTime b c) : ClosedTime b c :=
    ⟨min s.val t.val, le_min s.2.1 t.2.1, (min_le_right _ _).trans t.2.2⟩
  let F (t s : ClosedTime b c) := (truncatedGrowthNorm p v ρ (clip t s).val).toReal
  have hF : Continuous (Function.uncurry F) := by
    apply hcont.comp
    exact (continuous_subtype_val.comp continuous_snd |>.min
      (continuous_subtype_val.comp continuous_fst)).subtype_mk _
  have hmax (t : ClosedTime b c) :
      ∃ s ∈ Icc b t.val, runningGrowthNorm p v ρ b t.val = truncatedGrowthNorm p v ρ s ∧
        (runningGrowthNorm p v ρ b t.val).toReal = sSup (F t '' univ) := by
    have hFt : Continuous (F t) := hF.comp ((continuous_const (y := t)).prodMk continuous_id)
    obtain ⟨r, _, hr, hupper⟩ := (isCompact_univ (X := ClosedTime b c)).exists_sSup_image_eq_and_ge
      ⟨t, mem_univ t⟩ hFt.continuousOn
    let s := clip t r
    have hs : s.val ∈ Icc b t.val := ⟨s.2.1, min_le_right _ _⟩
    have hEq : runningGrowthNorm p v ρ b t.val = truncatedGrowthNorm p v ρ s.val := by
      unfold runningGrowthNorm
      refine le_antisymm (iSup_le fun k => ?_)
        (le_iSup (fun k : Icc b t.val => truncatedGrowthNorm p v ρ k.val) ⟨s.val, hs⟩)
      let k' : ClosedTime b c := ⟨k.val, k.2.1, k.2.2.trans t.2.2⟩
      have hk : (clip t k').val = k.val := min_eq_left k.2.2
      have hle := hupper k' (mem_univ k')
      change (truncatedGrowthNorm p v ρ (clip t k').val).toReal ≤
        (truncatedGrowthNorm p v ρ s.val).toReal at hle
      exact (ENNReal.toReal_le_toReal (hfin k').ne (hfin s).ne).mp (hk ▸ hle)
    exact ⟨s.val, hs, hEq, by rw [hEq]; exact hr.symm⟩
  refine ⟨fun t => ?_, ?_⟩
  · obtain ⟨s, hs, he, _⟩ := hmax t
    exact ⟨he ▸ hfin ⟨s, hs.1, hs.2.trans t.2.2⟩, s, hs, he⟩
  · have hc := (isCompact_univ (X := ClosedTime b c)).continuous_sSup (f := F) hF
    exact hc.congr fun t => (hmax t).choose_spec.2.2.symm

/-- The continuous whole-space path determines all truncated growth norms and their
attained running maxima. -/
theorem truncatedGrowthContinuity {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (h₂ : 2 < p.val)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (b c : ℝ) (hbc : b < c)
    (v f : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) (ρ : ℝ) (hρ : 0 < ρ) :
    (@PParabolic.Coefficient.IsWeakSolutionWith n p A
      (spaceTimeCylinder (Set.univ : Set (Space n)) b c) v G f) →
    (∀ᵐ z ∂volume.restrict (spaceTimeCylinder (Set.univ : Set (Space n)) b c), 0 ≤ v z) →
    MemLp v ∞ (volume.restrict (spaceTimeCylinder (Set.univ : Set (Space n)) b c)) →
    (∀ᵐ z ∂volume.restrict (spaceTimeCylinder (Set.univ : Set (Space n)) b c), 0 ≤ f z) →
    HasCompactSupport f →
    essSup (sliceMass (Set.univ : Set (Space n)) v) (volume.restrict (Ioo b c)) < ⊤ →
    AEMeasurable (fun x => v (x,b)) (spatialMeasure (Set.univ : Set (Space n))) →
    Tendsto (fun ε : {ε : ℝ // 0 < ε} =>
      positiveInitialSquareAverage (Set.univ : Set (Space n)) b (fun z => v z - v (z.1,b)) ε ε.2)
      (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) →
    truncatedGrowthNorm p v 0 b + sourceGrowthNorm p f b c < ⊤ →
    ∃ (U : HPath (Set.univ : Set (Space n)) b c) (v₀ : Space n × ℝ → ℝ),
      (∀ t : ClosedTime b c, IsIdentifiedSlice v₀ U t) ∧
      (∀ᵐ t ∂timeMeasure b c, IsIdentifiedSlice v U (Time.toClosed t)) ∧
      IsIdentifiedSlice v U (initialTime hbc) ∧
      (∀ t : ClosedTime b c, truncatedGrowthNorm p v₀ ρ t.val < ⊤ ∧
        runningGrowthNorm p v₀ ρ b t.val < ⊤ ∧
        ∃ s ∈ Icc b t.val, runningGrowthNorm p v₀ ρ b t.val = truncatedGrowthNorm p v₀ ρ s) ∧
      Continuous (fun t : ClosedTime b c => (truncatedGrowthNorm p v₀ ρ t.val).toReal) ∧
      Continuous (fun t : ClosedTime b c => (runningGrowthNorm p v₀ ρ b t.val).toReal) ∧
      ∀ s t : ClosedTime b c,
        |(truncatedGrowthNorm p v₀ ρ t.val).toReal - (truncatedGrowthNorm p v₀ ρ s.val).toReal| ≤
          (volume (euclideanBall (n := n) 1)).toReal ^ (1 / (2 : ℝ)) *
            ρ ^ ((n : ℝ) / 2 - growthNu n p.val) * ‖U t - U s‖ := by
  intro hv hv₀ hvB hf₀ hfcomp hmass hmeas htrace hbudget
  obtain ⟨U, _, _, _, _, _, hbottom, hU⟩ :=
    growth_energy_of_ae_mass_bound hn p h₂ ν Λ ν₁ A b c hbc v f G
      hv hv₀ hvB hf₀ hfcomp hmass (ENNReal.ae_le_essSup _) hmeas htrace hbudget
  let v₀ (z : Space n × ℝ) : ℝ :=
    if ht : z.2 ∈ Icc b c then U ⟨z.2, ht⟩ z.1 else 0
  have hv₀' (t : ClosedTime b c) : IsIdentifiedSlice v₀ U t := by
    exact ae_of_all _ fun x => dif_pos t.2
  have ha : (n : ℝ) / 2 ≤ growthNu n p.val := by
    have h := (growthSpatialExponent hn p h₂).2
    have hn₀ : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith only [h, hn₀]
  obtain ⟨hfin, hmod⟩ := growth_norm_on_path p hρ ha U v₀ hv₀'
  have hcont : Continuous fun t : ClosedTime b c => (truncatedGrowthNorm p v₀ ρ t.val).toReal := by
    let K := (volume (euclideanBall (n := n) 1)).toReal ^ (1 / (2 : ℝ)) *
      ρ ^ ((n : ℝ) / 2 - growthNu n p.val)
    have hK : 0 ≤ K := mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
      (Real.rpow_nonneg hρ.le _)
    apply Metric.continuous_iff.mpr
    intro s ε hε
    obtain ⟨δ, hδ, hUδ⟩ := Metric.continuous_iff.mp U.continuous s
      (ε / (K + 1)) (div_pos hε (by positivity))
    refine ⟨δ, hδ, fun t ht => ?_⟩
    have hlt : ‖U t - U s‖ < ε / (K + 1) := by simpa only [dist_eq_norm] using hUδ t ht
    rw [Real.dist_eq]
    exact (hmod s t).trans_lt (calc
      K * ‖U t - U s‖ ≤ (K + 1) * ‖U t - U s‖ :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
      _ < ε := by
        rw [mul_comm]
        exact (lt_div_iff₀ (by positivity)).mp hlt)
  obtain ⟨hrun, hruncont⟩ := growth_running_on_path p v₀ hfin hcont
  exact ⟨U, v₀, hv₀', hU.mono (fun _ ht => ht.2.1), hbottom,
    (fun t => ⟨hfin t, hrun t⟩), hcont, hruncont, hmod⟩

open FunctionSpaces.Internal.LocalEnergy.Caccioppoli (ae_eq_of_spatial_sections)

private theorem growth_memLp_of_time_sections {n : ℕ} (p : Exponent) {b c : ℝ}
    {X E : Type*} [NormedAddCommGroup X] [NormedAddCommGroup E]
    {F : Space n × ℝ → E} {Z : Time b c → X}
    (hF : AEStronglyMeasurable F (cylinderMeasure Set.univ b c))
    (hZ : MemLp Z p.q (timeMeasure b c))
    (h : ∀ᵐ t ∂timeMeasure b c,
      eLpNorm (fun x => F (x, t.val)) p.q (spatialMeasure Set.univ) ≤ ‖Z t‖ₑ) :
    MemLp F p.q (cylinderMeasure Set.univ b c) := by
  let μ : Measure (Space n) := spatialMeasure Set.univ
  let σ : Measure ℝ := volume.restrict (Ioo b c)
  have hmeas : AEMeasurable (fun z => ‖F z‖ₑ ^ p.val) (μ.prod σ) :=
    hF.enorm.pow_const _
  apply (memLp_iff_eLpNorm_of_ne_zero p.q_ne_zero).2
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal p.q_ne_zero p.q_lt_top.ne hF, p.q_toReal]
  apply ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr p.pos.le)
  change (∫⁻ z, ‖F z‖ₑ ^ p.val ∂μ.prod σ) ≠ ⊤
  rw [lintegral_prod_symm _ hmeas]
  have htime := (MeasurableEmbedding.subtype_coe (s := Ioo b c) measurableSet_Ioo).lintegral_map
    (μ := timeMeasure b c) (fun t => ∫⁻ x, ‖F (x,t)‖ₑ ^ p.val ∂μ)
  rw [map_timeMeasure] at htime
  rw [htime]
  refine ((lintegral_mono_ae ?_).trans_lt
    (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top p.q_ne_zero p.q_lt_top.ne hZ.eLpNorm_lt_top)).ne
  filter_upwards [h, ae_timeMeasure_iff.mpr hF.prodMk_right] with t ht htmeas
  have hpq : 0 < p.q.toReal := p.q_toReal.symm ▸ p.pos
  rw [← p.q_toReal, lintegral_rpow_enorm_eq_rpow_eLpNorm' hpq,
    ← eLpNorm_eq_eLpNorm' p.q_ne_zero p.q_lt_top.ne htmeas]
  exact ENNReal.rpow_le_rpow ht hpq.le

private theorem growth_energy_of_sobolev_profile {n : ℕ} {p : Exponent}
    (A : StructureOperator n) {b c : ℝ} (hbc : b < c)
    {v f : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    {Z : Time b c → Sobolev p (isOpen_univ : IsOpen (Set.univ : Set (Space n)))}
    (hv : @PParabolic.Coefficient.IsWeakSolutionWith n p A
      (spaceTimeCylinder (Set.univ : Set (Space n)) b c) v G f)
    (hprofile : IsSlabSobolevProfile p isOpen_univ v G Z) :
    HasEnergyOn p Set.univ b c v G := by
  have hμ := growth_cylinder_measure_eq (Set.univ : Set (Space n)) b c
  have hm_v : AEStronglyMeasurable v (cylinderMeasure Set.univ b c) := by
    rw [hμ]
    exact hv.1.rawEnergy.1
  have hm_G : AEStronglyMeasurable G (cylinderMeasure Set.univ b c) := by
    rw [hμ]
    exact hv.1.rawEnergy.2.1
  refine ⟨growth_memLp_of_time_sections p hm_v hprofile.1 ?_,
    growth_memLp_of_time_sections p hm_G hprofile.1 ?_,
    growth_has_weak_gradient_univ hbc hv⟩
  · filter_upwards [hprofile.2] with t ht
    rw [← eLpNorm_congr_ae ht.1, ← Lp.enorm_def]
    exact WithLp.enorm_fst_le _ (Z t).val
  · filter_upwards [hprofile.2] with t ht
    rw [← eLpNorm_congr_ae ht.2, ← Lp.enorm_def]
    exact WithLp.enorm_snd_le _ (Z t).val

private theorem growth_zero_of_energy_sign {H : Type*} [NormedAddCommGroup H]
    {b c : ℝ} (hbc : b < c) (P : ClosedTime b c → H) (q : Time b c → ℝ)
    (hbottom : P (initialTime hbc) = 0)
    (henergy : ∀ t : ClosedTime b c,
      (1 / 2 : ℝ) * ‖P t‖ ^ 2 - (1 / 2 : ℝ) * ‖P (initialTime hbc)‖ ^ 2 =
        ∫ τ, q τ ∂timeSliceMeasure (initialTime hbc) t)
    (hq : ∀ᵐ τ ∂timeMeasure b c, q τ ≤ 0) : ∀ t : ClosedTime b c, P t = 0 := by
  intro t
  have he := henergy t
  rw [hbottom, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, sub_zero] at he
  have hi := integral_nonpos_of_ae (ae_mono
    (Measure.restrict_le_self (s := FunctionSpaces.Internal.Evolution.timeSlice (initialTime hbc) t)) hq)
  change (∫ τ, q τ ∂timeSliceMeasure (initialTime hbc) t) ≤ 0 at hi
  rw [← he] at hi
  have hsq : ‖P t‖ ^ 2 ≤ 0 := by linarith only [hi]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))

/-- The actual closed whole-space path with zero initial trace and vanishing
forcing is identically zero, as is the raw solution almost everywhere. -/
theorem wholeSpaceGrowthZeroComparison {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (h₂ : 2 < p.val)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (b c : ℝ) (hbc : b < c)
    (v f : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (U : HPath (Set.univ : Set (Space n)) b c)
    (Z : Time b c → Sobolev p (isOpen_univ : IsOpen (Set.univ : Set (Space n))))
    (d : Time b c → StrongDual ℝ (MixedGraph p (isOpen_univ : IsOpen (Set.univ : Set (Space n))))) :
    (@PParabolic.Coefficient.IsWeakSolutionWith n p A
      (spaceTimeCylinder (Set.univ : Set (Space n)) b c) v G f) →
    (∀ᵐ z ∂volume.restrict (spaceTimeCylinder (Set.univ : Set (Space n)) b c), 0 ≤ v z) →
    MemLp v ∞ (volume.restrict (spaceTimeCylinder (Set.univ : Set (Space n)) b c)) →
    (∀ᵐ z ∂volume.restrict (spaceTimeCylinder (Set.univ : Set (Space n)) b c), 0 ≤ f z) →
    IsSlabEnergyPath p isOpen_univ v G U Z d → HasInitialTrace U hbc.le 0 →
    f =ᵐ[volume.restrict (spaceTimeCylinder (Set.univ : Set (Space n)) b c)] 0 →
    (∀ t : ClosedTime b c, U t = 0) ∧
      v =ᵐ[volume.restrict (spaceTimeCylinder (Set.univ : Set (Space n)) b c)] 0 := by
  intro hv _ _ _ hpath hbottom hfzero
  let D : Set (Space n) := Set.univ
  let hD : IsOpen D := isOpen_univ
  let μ := cylinderMeasure D b c
  have hμ : μ = volume.restrict (spaceTimeCylinder D b c) := growth_cylinder_measure_eq D b c
  have hE := growth_energy_of_sobolev_profile A hbc hv hpath.1
  have hUbound : ∃ C : ℝ, ∀ t : ClosedTime b c, ‖U t‖ ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_univ (X := ClosedTime b c)).bddAbove_image U.continuous.norm.continuousOn
    exact ⟨C, fun t => hC (mem_image_of_mem _ (mem_univ t))⟩
  obtain ⟨C, hC⟩ := hUbound
  have hsq : ∃ C : ℝ, ∀ᵐ t ∂volume.restrict (Ioo b c),
      MemLp (fun x => v (x,t)) 2 (spatialMeasure D) ∧ (∫ x in D, (v (x,t)) ^ 2) ≤ C := by
    refine ⟨(|C| : ℝ) ^ 2, ae_timeMeasure_iff.mp ?_⟩
    filter_upwards [hpath.2.2.2] with t ht
    have hval : (∫ x in D, (v (x,t.val)) ^ 2) = ‖U (Time.toClosed t)‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [ht] with x hx
      change v (x,t.val) = (U (Time.toClosed t) : Space n → ℝ) x at hx
      rw [Real.inner_apply, ← hx, pow_two]
    exact ⟨(Lp.memLp (U (Time.toClosed t))).ae_eq ht.symm, hval.le.trans
      (pow_le_pow_left₀ (norm_nonneg _) ((hC _).trans (le_abs_self C)) 2)⟩
  obtain ⟨W, hW, hWtop, hWs⟩ := growth_raw_mixed_profile p h₂.le hD hE
    (growth_whole_space_zero_trace_of_energy hE) hsq
  let _ : NormedSpace ℝ (MixedGraph p hD) := FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
  let j := sourceMixedInclusion p hD
  have hWU : (fun t => j (W t)) =ᵐ[timeMeasure b c] U.interior := by
    filter_upwards [hWs, hpath.2.2.2] with t hwt hut
    exact Lp.ext (hwt.1.trans hut)
  have hfμ : f =ᵐ[μ] 0 := hμ.symm ▸ hfzero
  have hf2 : MemLp f 2 μ := MemLp.zero.ae_eq hfμ.symm
  have hμle : μ ≤ volume := by rw [hμ]; exact Measure.restrict_le_self
  have hflux := memLp_flux p (ν := ν) (Λ := Λ) A hμle hE.gradient_memLp
  obtain ⟨df, hdf, hdfPair⟩ := growth_mixed_dual p h₂.le hD b c f (fun z => A z (G z)) hf2 hflux
  have hder := @growth_mixed_derivative n (by omega) p D hD b c v f (fun z => A z (G z))
    (hv.integral_tensor_identity (ν := ν) (Λ := Λ)) (fun t => j (W t)) hWtop
    (hWs.mono fun _ ht => ht.1) df hdf hdfPair
  obtain ⟨V, ⟨hV, henergy⟩, _⟩ := existsUnique_fullEnergyPath j
    (FunctionSpaces.Internal.sourceMixedInclusion_injective p hD)
    (growth_dense_mixed_inclusion p hD) p b c hbc W df hW hdf hWtop hder
  have hUV : U = V := closedTime_path_eq_of_ae_eq hbc U V (hWU.symm.trans hV)
  have hpair : ∀ᵐ t ∂timeMeasure b c, df t (W t) ≤ 0 := by
    have hcoer := IsPStructure.coercive (p := p) (ν := ν) (Λ := Λ) (𝒜 := A)
    have hcoerμ : ∀ᵐ z ∂μ, ∀ ξ, ν * ‖ξ‖ ^ p.val ≤ inner ℝ (A z ξ) ξ :=
      ae_mono hμle hcoer
    filter_upwards [hdfPair, hWs, ae_timeMeasure_iff.mpr (ae_spatial_sections hfμ),
      ae_timeMeasure_iff.mpr (ae_spatial_sections hcoerμ)] with t hdt hwt hft hct
    rw [hdt]
    have he : (∫ x in D, f (x,t.val) * (W t).val.snd x) = 0 := by
      rw [← integral_zero (μ := spatialMeasure D) (G := ℝ)]
      apply integral_congr_ae
      filter_upwards [hft] with x hx
      rw [hx, Pi.zero_apply, zero_mul]
    rw [he, sub_nonpos]
    apply integral_nonneg_of_ae
    filter_upwards [hct, hwt.2] with x hc hx
    rw [hx]
    exact (mul_nonneg (IsPStructure.ν_pos (p := p) (ν := ν) (Λ := Λ) (𝒜 := A)).le
      (Real.rpow_nonneg (norm_nonneg _) _)).trans (hc (G (x,t.val)))
  have hV0 : V (initialTime hbc) = 0 := by
    rw [← hUV]
    exact hbottom
  have hVzero := growth_zero_of_energy_sign hbc V (fun t => df t (W t)) hV0
    (fun t => henergy (initialTime hbc) t t.2.1) hpair
  have hzero (t : ClosedTime b c) : U t = 0 :=
    (congrArg (fun P : HPath D b c => P t) hUV).trans (hVzero t)
  refine ⟨hzero, ?_⟩
  rw [← hμ]
  apply ae_eq_of_spatial_sections hE.value_memLp.aestronglyMeasurable aestronglyMeasurable_zero
  apply ae_timeMeasure_iff.mp
  filter_upwards [hpath.2.2.2] with t ht
  have he := hzero (Time.toClosed t)
  change (fun x => v (x,t.val)) =ᵐ[spatialMeasure D]
    (U (Time.toClosed t) : Space n → ℝ) at ht
  rw [he] at ht
  exact ht.trans (Lp.coeFn_zero ℝ 2 (spatialMeasure D))

/-- If the mass at a positive radius has zero weighted value, then that mass is zero. -/
private theorem growth_mass_eq_zero_of_weighted {a R : ℝ} (hR : 0 < R) {m : ℝ≥0∞}
    (h : ENNReal.ofReal (R ^ a) * m ≤ 0) : m = 0 :=
  (mul_eq_zero.mp (le_antisymm h bot_le)).resolve_left
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hR a)).ne'

/-- For an almost-everywhere measurable function on a countable union, zero positive-part integrals
on each set imply almost-everywhere nonpositivity on the union. -/
private theorem growth_ae_nonpos_of_zero_masses {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (s : ℕ → Set X) (w : X → ℝ)
    (hw : AEMeasurable w (μ.restrict (⋃ k, s k)))
    (hzero : ∀ k, (∫⁻ x in s k, ENNReal.ofReal (w x) ∂μ) = 0) :
    ∀ᵐ x ∂μ.restrict (⋃ k, s k), w x ≤ 0 := by
  refine (ae_restrict_iUnion_iff s _).mpr fun k => ?_
  have hmk := hw.mono_ac (Measure.absolutelyContinuous_of_le
    (Measure.restrict_mono (subset_iUnion s k) le_rfl))
  filter_upwards [(lintegral_eq_zero_iff' hmk.ennreal_ofReal).mp (hzero k)] with x hx
  exact ENNReal.ofReal_eq_zero.mp hx

/-- Nonnegativity of the interior slices passes to the identified bottom slice of the continuous L²
path. -/
private theorem growth_bottom_nonneg {n : ℕ} {b c : ℝ} (hbc : b < c)
    {v : Space n × ℝ → ℝ} {U : HPath (Set.univ : Set (Space n)) b c}
    (hv : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder Set.univ b c), 0 ≤ v z)
    (hU : ∀ᵐ t ∂timeMeasure b c, IsIdentifiedSlice v U (Time.toClosed t))
    (hbottom : IsIdentifiedSlice v U (initialTime hbc)) :
    ∀ᵐ x ∂spatialMeasure Set.univ, 0 ≤ v (x,b) := by
  rw [← growth_cylinder_measure_eq] at hv
  let N : HPath (Set.univ : Set (Space n)) b c :=
    ⟨fun t => Lp.negPart (U t), Lp.continuous_negPart.comp U.continuous⟩
  have hN : N = 0 := by
    apply closedTime_path_eq_of_ae_eq hbc
    filter_upwards [hU, ae_timeMeasure_iff.mpr (ae_spatial_sections hv)] with t ht ht₀
    apply Lp.ext
    change (Lp.negPart (U (Time.toClosed t)) : Space n → ℝ) =ᵐ[spatialMeasure Set.univ]
      ((0 : ValueLp (Set.univ : Set (Space n))) : Space n → ℝ)
    filter_upwards [ht, ht₀, Lp.coeFn_negPart_eq_max (U (Time.toClosed t)),
      Lp.coeFn_zero ℝ 2 (spatialMeasure (Set.univ : Set (Space n)))] with x hx hx₀ hneg hz
    change v (x,t.val) = U (Time.toClosed t) x at hx
    rw [hneg, ← hx, hz]
    exact max_eq_right (neg_nonpos.mpr hx₀)
  have hN₀ : Lp.negPart (U (initialTime hbc)) = 0 :=
    congrArg (fun P : HPath (Set.univ : Set (Space n)) b c => P (initialTime hbc)) hN
  have he := Lp.coeFn_negPart_eq_max (U (initialTime hbc))
  rw [hN₀] at he
  filter_upwards [hbottom, he, Lp.coeFn_zero ℝ 2 (spatialMeasure (Set.univ : Set (Space n)))]
    with x hx hneg hz
  change v (x,b) = U (initialTime hbc) x at hx
  rw [hz, ← hx] at hneg
  exact neg_nonpos.mp ((le_max_left _ _).trans_eq hneg.symm)

/-- In dimension at least two and for p > 2, take a bounded nonnegative structural whole-space weak
solution of finite slice mass with nonnegative compactly supported forcing and an
almost-everywhere measurable bottom value attained in the right-averaged L² sense. A zero
weighted mass budget forces the initial value, source and slab value to vanish almost everywhere
on their respective carriers. -/
theorem growthZeroBudget {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (h₂ : 2 < p.val)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (b c : ℝ) (hbc : b < c)
    (v f : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) :
    let B := truncatedGrowthNorm p v 0 b + sourceGrowthNorm p f b c
    let F := sourceGrowthNorm p f b c
    (@PParabolic.Coefficient.IsWeakSolutionWith n p A
      (spaceTimeCylinder (Set.univ : Set (Space n)) b c) v G f) →
    (∀ᵐ z ∂volume.restrict (spaceTimeCylinder (Set.univ : Set (Space n)) b c), 0 ≤ v z) →
    MemLp v ∞ (volume.restrict (spaceTimeCylinder (Set.univ : Set (Space n)) b c)) →
    (∀ᵐ z ∂volume.restrict (spaceTimeCylinder (Set.univ : Set (Space n)) b c), 0 ≤ f z) →
    HasCompactSupport f → wholeSpaceMassSup v b c < ⊤ →
    AEMeasurable (fun x => v (x,b)) (spatialMeasure (Set.univ : Set (Space n))) →
    Tendsto (fun ε : {ε : ℝ // 0 < ε} =>
      positiveInitialSquareAverage (Set.univ : Set (Space n)) b (fun z => v z - v (z.1,b)) ε ε.2)
      (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) →
    truncatedGrowthNorm p v 0 b + sourceGrowthNorm p f b c < ⊤ → B = 0 →
    (∀ᵐ x ∂volume, v (x,b) = 0) ∧
    f =ᵐ[volume.restrict (spaceTimeCylinder (Set.univ : Set (Space n)) b c)] 0 ∧
    v =ᵐ[volume.restrict (spaceTimeCylinder (Set.univ : Set (Space n)) b c)] 0 := by
  dsimp only
  intro hv hv₀ hvB hf₀ hfcomp hmass hmeas htrace hbudget hzero
  obtain ⟨hinit, hforce⟩ := add_eq_zero.mp hzero
  let D (k : ℕ) := euclideanBall (n := n) (1 + (k : ℝ))
  have hD : (⋃ k, D k) = Set.univ := iUnion_euclidean_ball_add_nat 1
  have hR (k : ℕ) : 0 < (1 : ℝ) + k := by positivity
  have hinitMass (k : ℕ) : sliceMass (D k) v b = 0 := by
    apply growth_mass_eq_zero_of_weighted (hR k)
    rw [← hinit]
    exact le_iSup (fun R : {R : ℝ // 0 < R} =>
      ENNReal.ofReal (R.val ^ (-growthNu n p.val)) * sliceMass (euclideanBall R.val) v b)
      ⟨1 + k, hR k⟩
  have hinit₁ : ∀ᵐ x ∂spatialMeasure (Set.univ : Set (Space n)), v (x,b) ≤ 0 := by
    have hmeas' : AEMeasurable (fun x => v (x,b)) (volume.restrict (⋃ k, D k)) := hD.symm ▸ hmeas
    simpa only [hD] using growth_ae_nonpos_of_zero_masses volume D _ hmeas' hinitMass
  let Q (k : ℕ) := spaceTimeCylinder (D k) b c
  have hQ : (⋃ k, Q k) = spaceTimeCylinder Set.univ b c := by
    simp only [Q, spaceTimeCylinder, ← Set.iUnion_prod_const, hD]
  have hfMass (k : ℕ) : sourceMass (Q k) f = 0 := by
    apply growth_mass_eq_zero_of_weighted (hR k)
    rw [← hforce]
    exact le_iSup (fun R : {R : ℝ // 0 < R} =>
      ENNReal.ofReal (R.val ^ (-growthNu n p.val)) * sourceMass (spaceTimeCylinder (euclideanBall R.val) b c) f)
      ⟨1 + k, hR k⟩
  have hfmeas : AEMeasurable f (volume.restrict (⋃ k, Q k)) :=
    hQ.symm ▸ hv.1.source_memLp.aemeasurable
  have hf₁ := growth_ae_nonpos_of_zero_masses volume Q f hfmeas hfMass
  rw [hQ] at hf₁
  have hfzero : f =ᵐ[volume.restrict (spaceTimeCylinder Set.univ b c)] 0 := by
    filter_upwards [hf₀, hf₁] with z hz hz'
    exact le_antisymm hz' hz
  obtain ⟨U, Z, d, hZ, hd, hder, hbottom, hU⟩ :=
    exists_wholeSpaceGrowthEnergy hn p h₂ ν Λ ν₁ A b c hbc v f G
      hv hv₀ hvB hf₀ hfcomp hmass hmeas htrace hbudget
  have hUv := hU.mono fun _ ht => ht.2.1
  have hinitZero : ∀ᵐ x ∂spatialMeasure (Set.univ : Set (Space n)), v (x,b) = 0 := by
    filter_upwards [growth_bottom_nonneg hbc hv₀ hUv hbottom, hinit₁] with x hx hx'
    exact le_antisymm hx' hx
  have htraceZero : HasInitialTrace U hbc.le 0 := by
    apply Lp.ext
    have he : (fun x => v (x,b)) =ᵐ[spatialMeasure Set.univ] 0 := hinitZero
    exact hbottom.symm.trans (he.trans (Lp.coeFn_zero ℝ 2 (spatialMeasure Set.univ)).symm)
  let S := FunctionSpaces.Internal.sourceMixedGraphToSobolev p (isOpen_univ : IsOpen (Set.univ : Set (Space n)))
  have hsob : IsSlabSobolevProfile p isOpen_univ v G (fun t => S (Z t)) := by
    refine ⟨S.comp_memLp' hZ, ?_⟩
    filter_upwards [hU] with t ht
    constructor
    · change ((Z t).val.fst.val.fst : Space n → ℝ) =ᵐ[spatialMeasure Set.univ]
        (fun x => v (x,t.val))
      have hc : ((Z t).val.fst.val.fst : Space n → ℝ) =ᵐ[spatialMeasure Set.univ]
          (sourceMixedInclusion p isOpen_univ (Z t) : Space n → ℝ) := (Z t).property
      rw [ht.1] at hc
      exact hc.trans ht.2.1.symm
    · exact ht.2.2
  have hvzero := (wholeSpaceGrowthZeroComparison hn p h₂ ν Λ ν₁ A b c hbc v f G U
    (fun t => S (Z t)) d hv hv₀ hvB hf₀ ⟨hsob, hd, hder, hUv⟩ htraceZero hfzero).2
  exact ⟨by simpa only [spatialMeasure, Measure.restrict_univ] using hinitZero, hfzero, hvzero⟩

private theorem growth_mass_le_of_weighted {a r : ℝ} (hr : 0 < r) {m N : ℝ≥0∞}
    (h : ENNReal.ofReal (r ^ (-a)) * m ≤ N) : m ≤ ENNReal.ofReal (r ^ a) * N := by
  have hcancel : ENNReal.ofReal (r ^ a) * ENNReal.ofReal (r ^ (-a)) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), ← Real.rpow_add hr,
      add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one]
  calc
    m = ENNReal.ofReal (r ^ a) * (ENNReal.ofReal (r ^ (-a)) * m) := by
      rw [← mul_assoc, hcancel, one_mul]
    _ ≤ ENNReal.ofReal (r ^ a) * N := mul_le_mul' le_rfl h

/-- The running growth budget controls the forced-flux clock on every ball above the cutoff. -/
theorem exists_growthFluxGate {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (h₂ : 2 < p.val)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (cFlux : ℝ) (hcFlux : 0 < cFlux) :
    ∃ (c₀ C : ℝ), 0 < c₀ ∧ 0 < C ∧
      ∀ (A : StructureOperator n)
        [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (b c : ℝ)
        (hbc : b < c) (v f : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
        (ρ : ℝ) (hρ : 0 < ρ) (t : Time b c),
        (@PParabolic.Coefficient.IsWeakSolutionWith n p A
          (spaceTimeCylinder (Set.univ : Set (Space n)) b c) v G f) →
        (∀ᵐ z ∂volume.restrict (spaceTimeCylinder (Set.univ : Set (Space n)) b c), 0 ≤ v z) →
        MemLp v ∞ (volume.restrict (spaceTimeCylinder (Set.univ : Set (Space n)) b c)) →
        (∀ᵐ z ∂volume.restrict (spaceTimeCylinder (Set.univ : Set (Space n)) b c), 0 ≤ f z) →
        HasCompactSupport f →
        essSup (sliceMass (Set.univ : Set (Space n)) v) (volume.restrict (Ioo b c)) < ⊤ →
        AEMeasurable (fun x => v (x, b)) (spatialMeasure (Set.univ : Set (Space n))) →
        Tendsto (fun ε : {ε : ℝ // 0 < ε} =>
          positiveInitialSquareAverage (Set.univ : Set (Space n)) b
            (fun z => v z - v (z.1, b)) ε ε.2)
          (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) →
        truncatedGrowthNorm p v 0 b + sourceGrowthNorm p f b c < ⊤ →
        ∃ (U : HPath (Set.univ : Set (Space n)) b c) (v₀ : Space n × ℝ → ℝ),
          (∀ t : ClosedTime b c, IsIdentifiedSlice v₀ U t) ∧
          (∀ᵐ t ∂timeMeasure b c, IsIdentifiedSlice v U (Time.toClosed t)) ∧
          IsIdentifiedSlice v U (initialTime hbc) ∧
          (ENNReal.ofReal (c - b) *
              (runningGrowthNorm p v₀ ρ b t.val + sourceGrowthNorm p f b c) ^ (p.val - 2) ≤
              ENNReal.ofReal c₀ →
            ∀ R : ℝ, ρ < R →
              let S := forcedFluxBudget (euclideanBall (4 * R)) b t.val v₀ f
              S ≤ ENNReal.ofReal (C * R ^ (growthNu n p.val)) *
                  (runningGrowthNorm p v₀ ρ b t.val + sourceGrowthNorm p f b c) ∧
                ENNReal.ofReal (c - b) * S ^ (p.val - 2) ≤
                  ENNReal.ofReal (cFlux * R ^ (growthLambda n p.val))) := by
  let a := growthNu n p.val
  let q := p.val - 2
  let C : ℝ := 4 ^ a
  let c₀ := cFlux / C ^ q
  have hC : 0 < C := Real.rpow_pos_of_pos (by norm_num) a
  have hCq : 0 < C ^ q := Real.rpow_pos_of_pos hC _
  have hc₀ : 0 < c₀ := div_pos hcFlux hCq
  have hq : 0 ≤ q := sub_nonneg.mpr h₂.le
  have haq : a * q = growthLambda n p.val := (growth_parameters_and_norm n p.val h₂).2.1
  refine ⟨c₀, C, hc₀, hC, ?_⟩
  intro A hA b c hbc v f G ρ hρ t hv hv₀ hvB hf₀ hfcomp hmass hmeas htrace hbudget
  obtain ⟨U, v₀, hrepr, hinterior, hbottom, _⟩ :=
    truncatedGrowthContinuity hn p h₂ ν Λ ν₁ A b c hbc v f G ρ hρ
      hv hv₀ hvB hf₀ hfcomp hmass hmeas htrace hbudget
  refine ⟨U, v₀, hrepr, hinterior, hbottom, ?_⟩
  intro hclock R hR S
  have hR₀ : 0 < R := hρ.trans hR
  have h4R : ρ < 4 * R := hR.trans (by linarith only [hR₀])
  have h4R₀ : 0 < 4 * R := hρ.trans h4R
  let M := runningGrowthNorm p v₀ ρ b t.val
  let F := sourceGrowthNorm p f b c
  change ENNReal.ofReal (c - b) * (M + F) ^ q ≤ ENNReal.ofReal c₀ at hclock
  have hslice : essSup (sliceMass (euclideanBall (4 * R)) v₀)
      (volume.restrict (Ioo b t.val)) ≤ ENNReal.ofReal ((4 * R) ^ a) * M := by
    apply essSup_le_of_ae_le _
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    apply growth_mass_le_of_weighted h4R₀
    calc
      _ ≤ truncatedGrowthNorm p v₀ ρ s :=
        le_iSup (fun r : {r : ℝ // ρ < r} =>
          ENNReal.ofReal (r.val ^ (-a)) * sliceMass (euclideanBall r.val) v₀ s) ⟨4 * R, h4R⟩
      _ ≤ M := le_iSup (fun u : Icc b t.val => truncatedGrowthNorm p v₀ ρ u.val)
        ⟨s, hs.1.le, hs.2.le⟩
  have hsource : sourceMass (spaceTimeCylinder (euclideanBall (4 * R)) b t.val) f ≤
      ENNReal.ofReal ((4 * R) ^ a) * F := by
    refine (lintegral_mono_set (Set.prod_mono subset_rfl (Ioo_subset_Ioo le_rfl t.2.2.le))).trans ?_
    apply growth_mass_le_of_weighted h4R₀
    exact le_iSup (fun r : {r : ℝ // 0 < r} =>
      ENNReal.ofReal (r.val ^ (-a)) * sourceMass (spaceTimeCylinder (euclideanBall r.val) b c) f)
      ⟨4 * R, h4R₀⟩
  have hscale : (4 * R) ^ a = C * R ^ a := Real.mul_rpow (by norm_num) hR₀.le
  have hS : S ≤ ENNReal.ofReal (C * R ^ a) * (M + F) := by
    rw [← hscale, mul_add]
    exact add_le_add hslice hsource
  refine ⟨hS, ?_⟩
  have hpow : ENNReal.ofReal (C * R ^ a) ^ q =
      ENNReal.ofReal (C ^ q) * ENNReal.ofReal (R ^ (growthLambda n p.val)) := by
    have hRa : 0 < R ^ a := Real.rpow_pos_of_pos hR₀ _
    rw [ENNReal.ofReal_mul hC.le, ENNReal.mul_rpow_of_nonneg _ _ hq,
      ENNReal.ofReal_rpow_of_pos hC, ENNReal.ofReal_rpow_of_pos hRa, ← Real.rpow_mul hR₀.le, haq]
  have hthreshold : ENNReal.ofReal (C ^ q) * ENNReal.ofReal c₀ = ENNReal.ofReal cFlux := by
    rw [← ENNReal.ofReal_mul hCq.le]
    congr 1
    exact mul_div_cancel₀ cFlux hCq.ne'
  calc
    ENNReal.ofReal (c - b) * S ^ q ≤
        ENNReal.ofReal (c - b) * (ENNReal.ofReal (C * R ^ a) * (M + F)) ^ q :=
      mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hS hq)
    _ = (ENNReal.ofReal (C ^ q) * ENNReal.ofReal (R ^ (growthLambda n p.val))) *
        (ENNReal.ofReal (c - b) * (M + F) ^ q) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hq, hpow]
      ac_rfl
    _ ≤ (ENNReal.ofReal (C ^ q) * ENNReal.ofReal (R ^ (growthLambda n p.val))) *
        ENNReal.ofReal c₀ := mul_le_mul' le_rfl hclock
    _ = ENNReal.ofReal (cFlux * R ^ (growthLambda n p.val)) := by
      rw [ENNReal.ofReal_mul hcFlux.le, ← hthreshold]
      ac_rfl

/-- The flux clock uses the same budget for any two representatives with
almost-everywhere identified interior slices. -/
private theorem growth_flux_budget_eq {n : ℕ} {b c τ : ℝ} (hτ : τ ≤ c)
    (D : Set (Space n)) {v w f : Space n × ℝ → ℝ}
    (U : HPath (Set.univ : Set (Space n)) b c)
    (hv : ∀ᵐ t ∂timeMeasure b c, IsIdentifiedSlice v U (Time.toClosed t))
    (hw : ∀ t : ClosedTime b c, IsIdentifiedSlice w U t) :
    forcedFluxBudget D b τ v f = forcedFluxBudget D b τ w f := by
  have hmass : ∀ᵐ t ∂timeMeasure b c, sliceMass D v t.val = sliceMass D w t.val := by
    filter_upwards [hv] with t ht
    apply lintegral_congr_ae
    have he := ht.trans (hw (Time.toClosed t)).symm
    filter_upwards [ae_mono (Measure.restrict_mono (subset_univ D) le_rfl) he] with x hx
    exact congrArg ENNReal.ofReal hx
  have hmass' : (sliceMass D v) =ᵐ[volume.restrict (Ioo b τ)] (sliceMass D w) :=
    ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right hτ) le_rfl)
      (ae_timeMeasure_iff.mp hmass)
  unfold forcedFluxBudget
  rw [essSup_congr_ae hmass']

/-- The actual running growth norm satisfies the conditional bootstrap
inequality of `eq:growth-bootstrap` on the closed energy representative. -/
theorem exists_growthBootstrap {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (h₂ : 2 < p.val)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) :
    ∃ (c₀ C₁ C₂ : ℝ), 0 < c₀ ∧ 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (A : StructureOperator n)
        [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (b c : ℝ)
        (hbc : b < c) (v f : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
        (ρ : ℝ) (hρ : 0 < ρ) (t : Time b c),
        let B := truncatedGrowthNorm p v 0 b + sourceGrowthNorm p f b c
        let F := sourceGrowthNorm p f b c
        (@PParabolic.Coefficient.IsWeakSolutionWith n p A
          (spaceTimeCylinder (Set.univ : Set (Space n)) b c) v G f) →
        (∀ᵐ z ∂volume.restrict (spaceTimeCylinder (Set.univ : Set (Space n)) b c), 0 ≤ v z) →
        MemLp v ∞ (volume.restrict (spaceTimeCylinder (Set.univ : Set (Space n)) b c)) →
        (∀ᵐ z ∂volume.restrict (spaceTimeCylinder (Set.univ : Set (Space n)) b c), 0 ≤ f z) →
        HasCompactSupport f →
        essSup (sliceMass (Set.univ : Set (Space n)) v) (volume.restrict (Ioo b c)) < ⊤ →
        AEMeasurable (fun x => v (x, b)) (spatialMeasure (Set.univ : Set (Space n))) →
        Tendsto (fun ε : {ε : ℝ // 0 < ε} =>
          positiveInitialSquareAverage (Set.univ : Set (Space n)) b
            (fun z => v z - v (z.1, b)) ε ε.2)
          (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) →
        truncatedGrowthNorm p v 0 b + sourceGrowthNorm p f b c < ⊤ →
        ∃ (U : HPath (Set.univ : Set (Space n)) b c) (v₀ : Space n × ℝ → ℝ),
          (∀ t : ClosedTime b c, IsIdentifiedSlice v₀ U t) ∧
          (∀ᵐ t ∂timeMeasure b c, IsIdentifiedSlice v U (Time.toClosed t)) ∧
          IsIdentifiedSlice v U (initialTime hbc) ∧
          (ENNReal.ofReal (c - b) * (runningGrowthNorm p v₀ ρ b t.val + F) ^ (p.val - 2) ≤
              ENNReal.ofReal c₀ →
            runningGrowthNorm p v₀ ρ b t.val ≤ ENNReal.ofReal C₁ * B +
              ENNReal.ofReal (C₂ * (c - b) ^ (1 / (growthLambda n p.val))) *
                (runningGrowthNorm p v₀ ρ b t.val + F) ^ (1 + 1 / (growthNu n p.val))) := by
  obtain ⟨cFlux, CFlux, hcFlux, hCFlux, flux⟩ := exists_criticalFluxBound hn p h₂ ν Λ ν₁
  obtain ⟨CCut, hCCut, cutoff⟩ := exists_forcedCutoffGrowth hn p h₂ ν Λ ν₁
  obtain ⟨c₀, CGate, hc₀, hCGate, gate⟩ := exists_growthFluxGate hn p h₂ ν Λ ν₁ cFlux hcFlux
  let a := growthNu n p.val
  let lam := growthLambda n p.val
  let θ := 1 / lam
  let σ := 1 + 1 / a
  have hLam : 0 < lam :=
    add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg n) (sub_pos.mpr h₂).le) p.pos
  have hθ : 0 ≤ θ := one_div_nonneg.mpr hLam.le
  have ha : 0 < a := div_pos hLam (sub_pos.mpr h₂)
  have hσ : 0 ≤ σ := add_nonneg zero_le_one (one_div_nonneg.mpr ha.le)
  have hExponent : 1 + (p.val - 2) / lam = σ := by
    change 1 + (p.val - 2) / lam = 1 + 1 / (lam / (p.val - 2))
    rw [one_div_div]
  let C₁ : ℝ := 2 ^ a
  let C₂ := CCut * CFlux * CGate ^ σ
  have hC₁ : 0 < C₁ := Real.rpow_pos_of_pos (by norm_num) a
  have hGatePow : 0 < CGate ^ σ := Real.rpow_pos_of_pos hCGate σ
  refine ⟨c₀, C₁, C₂, hc₀, hC₁, mul_pos (mul_pos hCCut hCFlux) hGatePow, ?_⟩
  intro A hA b c hbc v f G ρ hρ t B F hv hv₀ hvB hf₀ hfcomp hmass hmeas htrace hbudget
  obtain ⟨U, v₀, hrepr, hinterior, hbottom, hgate⟩ := @gate A hA b c hbc v f G ρ hρ t
    hv hv₀ hvB hf₀ hfcomp hmass hmeas htrace hbudget
  refine ⟨U, v₀, hrepr, hinterior, hbottom, ?_⟩
  intro hclock
  obtain ⟨P, Z, d, hZ, hd, hder, _, hP⟩ :=
    growth_energy_of_ae_mass_bound hn p h₂ ν Λ ν₁ A b c hbc v f G
      hv hv₀ hvB hf₀ hfcomp hmass (ENNReal.ae_le_essSup _) hmeas htrace hbudget
  have hPU : P = U := by
    apply closedTime_path_eq_of_ae_eq hbc
    filter_upwards [hP, hinterior] with s hs hs'
    apply Lp.ext
    exact hs.2.1.symm.trans hs'
  subst P
  let proj := FunctionSpaces.Internal.sourceMixedGraphToSobolev p
    (isOpen_univ : IsOpen (Set.univ : Set (Space n)))
  have hsob : IsSlabSobolevProfile p isOpen_univ v G (fun s => proj (Z s)) := by
    refine ⟨proj.comp_memLp' hZ, ?_⟩
    filter_upwards [hP] with s hs
    constructor
    · change ((Z s).val.fst.val.fst : Space n → ℝ) =ᵐ[spatialMeasure Set.univ]
        (fun x => v (x,s.val))
      have he : ((Z s).val.fst.val.fst : Space n → ℝ) =ᵐ[spatialMeasure Set.univ]
          (sourceMixedInclusion p isOpen_univ (Z s) : Space n → ℝ) := (Z s).property
      rw [hs.1] at he
      exact he.trans hs.2.1.symm
    · exact hs.2.2
  have henergy : IsSlabEnergyPath p isOpen_univ v G U (fun s => proj (Z s)) d :=
    ⟨hsob, hd, hder, hinterior⟩
  let X := runningGrowthNorm p v₀ ρ b t.val + F
  change runningGrowthNorm p v₀ ρ b t.val ≤
    ENNReal.ofReal C₁ * B + ENNReal.ofReal (C₂ * (c - b) ^ θ) * X ^ σ
  refine iSup_le fun s => iSup_le fun r => ?_
  let s' : ClosedTime b c := ⟨s.val, s.2.1, s.2.2.trans t.2.2.le⟩
  let R := r.val
  have hR : 0 < R := hρ.trans r.2
  have h2R : 0 < 2 * R := by positivity
  let D := euclideanBall (n := n) (4 * R)
  let S := forcedFluxBudget D b t.val v f
  let W := ENNReal.ofReal (R ^ (-a))
  let L := ENNReal.ofReal (R ^ a)
  have hRa : 0 < R ^ a := Real.rpow_pos_of_pos hR a
  have hW (K : ℝ) (hK : 0 ≤ K) : W * ENNReal.ofReal (K * R ^ a) = ENNReal.ofReal K := by
    have hWL : W * L = 1 := by
      dsimp only [W, L]
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _), ← Real.rpow_add hR,
        neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one]
    rw [ENNReal.ofReal_mul hK]
    calc
      W * (ENNReal.ofReal K * L) = ENNReal.ofReal K * (W * L) := by ac_rfl
      _ = ENNReal.ofReal K := by rw [hWL, mul_one]
  have hcert := hgate hclock R r.2
  have hSEq : S = forcedFluxBudget D b t.val v₀ f :=
    growth_flux_budget_eq t.2.2.le D U hinterior hrepr
  have hS : S / L ≤ ENNReal.ofReal CGate * X := by
    apply (ENNReal.div_le_iff' (ENNReal.ofReal_pos.mpr hRa).ne' ENNReal.ofReal_ne_top).mpr
    calc
      S ≤ ENNReal.ofReal (CGate * R ^ a) * X := by rw [hSEq]; exact hcert.1
      _ = L * (ENNReal.ofReal CGate * X) := by
        dsimp only [L]
        rw [ENNReal.ofReal_mul hCGate.le]
        ac_rfl
  have hSclock : ENNReal.ofReal (t.val - b) * S ^ (p.val - 2) ≤
      ENNReal.ofReal (cFlux * R ^ lam) := by
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal (sub_le_sub_right t.2.2.le b)) le_rfl).trans ?_
    rw [hSEq]
    exact hcert.2
  have hQ : spaceTimeCylinder D b t.val ⊆ spaceTimeCylinder Set.univ b c :=
    Set.prod_mono (subset_univ _) (Ioo_subset_Ioo_right t.2.2.le)
  have hμ : volume.restrict (spaceTimeCylinder D b t.val) ≤
      volume.restrict (spaceTimeCylinder Set.univ b c) := Measure.restrict_mono hQ le_rfl
  have hflux := @flux A hA R hR b t.val t.2.1 v f G
    (hv.restrict ((Analysis.isOpen_euclideanBall _).prod isOpen_Ioo) hQ)
    (ae_mono hμ hv₀) (hvB.mono_measure hμ) (ae_mono hμ hf₀) hSclock
  change ENNReal.ofReal (1 / R) *
      gradientMoment (spaceTimeCylinder (euclideanBall (2 * R)) b t.val) G (p.val - 1) ≤
    ENNReal.ofReal (CFlux * (t.val - b) ^ θ * R ^ a) * (S / L) ^ (1 + (p.val - 2) / lam) at hflux
  rw [hExponent] at hflux
  have htime : (t.val - b) ^ θ ≤ (c - b) ^ θ :=
    Real.rpow_le_rpow (sub_nonneg.mpr t.2.1.le) (sub_le_sub_right t.2.2.le b) hθ
  have hshort : spaceTimeCylinder (euclideanBall (n := n) (2 * R)) b s.val ⊆
      spaceTimeCylinder (euclideanBall (2 * R)) b t.val :=
    Set.prod_mono subset_rfl (Ioo_subset_Ioo_right s.2.2)
  have htransport : ENNReal.ofReal (CCut / R) *
      gradientMoment (spaceTimeCylinder (euclideanBall (2 * R)) b s.val) G (p.val - 1) ≤
      ENNReal.ofReal (C₂ * (c - b) ^ θ * R ^ a) * X ^ σ := by
    have hflux' : ENNReal.ofReal (1 / R) *
        gradientMoment (spaceTimeCylinder (euclideanBall (2 * R)) b s.val) G (p.val - 1) ≤
        ENNReal.ofReal (CFlux * (c - b) ^ θ * R ^ a) * (ENNReal.ofReal CGate * X) ^ σ :=
      ((mul_le_mul' le_rfl (lintegral_mono_set hshort)).trans hflux).trans
        (mul_le_mul'
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left htime hCFlux.le) hRa.le))
          (ENNReal.rpow_le_rpow hS hσ))
    rw [div_eq_mul_one_div, ENNReal.ofReal_mul hCCut.le, mul_assoc]
    refine (mul_le_mul' le_rfl hflux').trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hσ, ENNReal.ofReal_rpow_of_pos hCGate]
    calc
      _ = (ENNReal.ofReal CCut * ENNReal.ofReal (CFlux * (c - b) ^ θ * R ^ a) *
            ENNReal.ofReal (CGate ^ σ)) * X ^ σ := by ac_rfl
      _ = _ := by
        rw [← ENNReal.ofReal_mul hCCut.le, ← ENNReal.ofReal_mul
          (mul_nonneg hCCut.le (mul_nonneg
            (mul_nonneg hCFlux.le (Real.rpow_nonneg (sub_nonneg.mpr hbc.le) θ)) hRa.le))]
        exact congrArg (fun k : ℝ => ENNReal.ofReal k * X ^ σ) (by dsimp only [C₂]; ring)
  have hscale : (2 * R) ^ a = C₁ * R ^ a := Real.mul_rpow (by norm_num) hR.le
  have hstart : sliceMass (euclideanBall (2 * R)) v b ≤
      ENNReal.ofReal (C₁ * R ^ a) * truncatedGrowthNorm p v 0 b := by
    rw [← hscale]
    apply growth_mass_le_of_weighted h2R
    exact le_iSup (fun u : {u : ℝ // 0 < u} =>
      ENNReal.ofReal (u.val ^ (-a)) * sliceMass (euclideanBall u.val) v b) ⟨2 * R, h2R⟩
  have hsource : sourceMass (spaceTimeCylinder (euclideanBall (2 * R)) b s.val) f ≤
      ENNReal.ofReal (C₁ * R ^ a) * F := by
    refine (lintegral_mono_set (Set.prod_mono subset_rfl
      (Ioo_subset_Ioo_right s'.2.2))).trans ?_
    rw [← hscale]
    apply growth_mass_le_of_weighted h2R
    exact le_iSup (fun u : {u : ℝ // 0 < u} => ENNReal.ofReal (u.val ^ (-a)) *
      sourceMass (spaceTimeCylinder (euclideanBall u.val) b c) f) ⟨2 * R, h2R⟩
  have hcut := @cutoff A hA Set.univ isOpen_univ b c hbc v f G U (fun s => proj (Z s)) d
    R hR (subset_univ _) s' hv hv₀ hvB hf₀ henergy
  have hslice : sliceMass (euclideanBall R) v₀ s.val =
      sliceMass (euclideanBall R) (fun z => (U s' : Space n → ℝ) z.1) s'.val := by
    apply lintegral_congr_ae
    filter_upwards [ae_mono (Measure.restrict_mono (subset_univ _) le_rfl) (hrepr s')] with x hx
    exact congrArg ENNReal.ofReal hx
  have hinitial : sliceMass (euclideanBall (2 * R)) (fun z =>
      (U (initialTime hbc) : Space n → ℝ) z.1) b = sliceMass (euclideanBall (2 * R)) v b := by
    apply lintegral_congr_ae
    filter_upwards [ae_mono (Measure.restrict_mono (subset_univ _) le_rfl) hbottom.symm] with x hx
    exact congrArg ENNReal.ofReal hx
  rw [hinitial] at hcut
  have hmassR : sliceMass (euclideanBall R) v₀ s.val ≤
      ENNReal.ofReal (C₁ * R ^ a) * B +
        ENNReal.ofReal (C₂ * (c - b) ^ θ * R ^ a) * X ^ σ := by
    rw [hslice]
    exact hcut.trans ((add_le_add (add_le_add hstart hsource) htransport).trans_eq
      (by simp only [B, F, mul_add]))
  change W * sliceMass (euclideanBall R) v₀ s.val ≤ _
  refine (mul_le_mul' le_rfl hmassR).trans_eq ?_
  rw [mul_add, ← mul_assoc W, hW C₁ hC₁.le, ← mul_assoc W,
    hW (C₂ * (c - b) ^ θ)
      (mul_nonneg (mul_nonneg (mul_nonneg hCCut.le hCFlux.le) hGatePow.le)
        (Real.rpow_nonneg (sub_nonneg.mpr hbc.le) θ))]


private theorem growth_crossing_constants {q lam a cGate C₁ C₂ : ℝ}
    (hq : 0 < q) (hlam : 0 < lam) (ha : 0 < a) (hscale : a * q = lam)
    (hGate : 0 < cGate) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    ∃ c₀ K : ℝ, 0 < c₀ ∧ 1 < K ∧
      ∀ {T B F : ℝ}, 0 < T → 0 < B → 0 ≤ F → F ≤ B → T * B ^ q ≤ c₀ →
        T * (K * B + F) ^ q ≤ cGate ∧
        C₁ * B + C₂ * T ^ (1 / lam) * (K * B + F) ^ (1 + 1 / a) < K * B := by
  let K := 4 * C₁ + 3
  let σ := 1 + 1 / a
  let D := C₂ * (K + 1) ^ σ
  let δ := (K - C₁) / (2 * D)
  let c₀ := min (cGate / (K + 1) ^ q) (δ ^ lam)
  have hK : 1 < K := by dsimp [K]; linarith
  have hKC : C₁ < K := by dsimp [K]; linarith
  have hKplus : 0 < K + 1 := by linarith
  have hD : 0 < D := mul_pos hC₂ (Real.rpow_pos_of_pos hKplus _)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hKC) (mul_pos (by norm_num) hD)
  have hc₀ : 0 < c₀ := lt_min (div_pos hGate (Real.rpow_pos_of_pos hKplus _))
    (Real.rpow_pos_of_pos hδ _)
  refine ⟨c₀, K, hc₀, hK, ?_⟩
  intro T B F hT hB hF hFB hsmall
  have hsum : 0 ≤ K * B + F := add_nonneg (mul_nonneg (by linarith) hB.le) hF
  have hupper : K * B + F ≤ (K + 1) * B := by
    calc
      K * B + F ≤ K * B + B := add_le_add le_rfl hFB
      _ = (K + 1) * B := by ring
  constructor
  · have hpow : 0 < (K + 1) ^ q := Real.rpow_pos_of_pos hKplus _
    have hcut : T * B ^ q ≤ cGate / (K + 1) ^ q := hsmall.trans (min_le_left _ _)
    calc
      T * (K * B + F) ^ q ≤ T * ((K + 1) * B) ^ q :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hsum hupper hq.le) hT.le
      _ = (T * B ^ q) * (K + 1) ^ q := by rw [Real.mul_rpow hKplus.le hB.le]; ring
      _ ≤ cGate := (le_div_iff₀ hpow).mp hcut
  · have hθ : 0 ≤ 1 / lam := one_div_nonneg.mpr hlam.le
    have hσ : 0 ≤ σ := add_nonneg zero_le_one (one_div_nonneg.mpr ha.le)
    have hpow : (T * B ^ q) ^ (1 / lam) ≤ δ := by
      calc
        (T * B ^ q) ^ (1 / lam) ≤ (δ ^ lam) ^ (1 / lam) :=
          Real.rpow_le_rpow (mul_nonneg hT.le (Real.rpow_nonneg hB.le _))
            (hsmall.trans (min_le_right _ _)) hθ
        _ = δ := by
          rw [← Real.rpow_mul hδ.le, mul_one_div_cancel (ne_of_gt hlam), Real.rpow_one]
    have hexponent : q * (1 / lam) = 1 / a := by
      rw [← hscale]
      field_simp
    have hfactor :
        C₂ * T ^ (1 / lam) * ((K + 1) * B) ^ σ =
          D * (T * B ^ q) ^ (1 / lam) * B := by
      rw [Real.mul_rpow hKplus.le hB.le, Real.mul_rpow hT.le (Real.rpow_nonneg hB.le _),
        ← Real.rpow_mul hB.le, hexponent]
      dsimp only [D, σ]
      rw [Real.rpow_add hB, Real.rpow_one]
      ring
    have hhalf : D * δ = (K - C₁) / 2 := by dsimp only [δ]; field_simp
    calc
      C₁ * B + C₂ * T ^ (1 / lam) * (K * B + F) ^ σ ≤
          C₁ * B + C₂ * T ^ (1 / lam) * ((K + 1) * B) ^ σ :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hsum hupper hσ)
          (mul_nonneg hC₂.le (Real.rpow_nonneg hT.le _)))
      _ = C₁ * B + D * (T * B ^ q) ^ (1 / lam) * B := by rw [hfactor]
      _ ≤ C₁ * B + D * δ * B := by gcongr
      _ < K * B := by
        rw [hhalf, ← add_mul]
        exact mul_lt_mul_of_pos_right (by linarith) hB

private theorem growth_truncated_congr {n : ℕ} (p : Exponent) (ρ t : ℝ)
    {v w : Space n × ℝ → ℝ}
    (h : (fun x => v (x, t)) =ᵐ[spatialMeasure (Set.univ : Set (Space n))]
      (fun x => w (x, t))) :
    truncatedGrowthNorm p v ρ t = truncatedGrowthNorm p w ρ t := by
  unfold truncatedGrowthNorm
  congr 1
  funext R
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_mono (Measure.restrict_mono (subset_univ (euclideanBall R.val)) le_rfl) h]
    with x hx
  exact congrArg ENNReal.ofReal hx

private theorem growth_running_congr {n : ℕ} (p : Exponent) (ρ : ℝ) {b c : ℝ} (hbc : b < c)
    {v w w' : Space n × ℝ → ℝ} (U V : HPath (Set.univ : Set (Space n)) b c)
    (hU : ∀ᵐ s ∂timeMeasure b c, IsIdentifiedSlice v U (Time.toClosed s))
    (hV : ∀ᵐ s ∂timeMeasure b c, IsIdentifiedSlice v V (Time.toClosed s))
    (hw : ∀ s : ClosedTime b c, IsIdentifiedSlice w U s)
    (hw' : ∀ s : ClosedTime b c, IsIdentifiedSlice w' V s) (t : ClosedTime b c) :
    runningGrowthNorm p w ρ b t.val = runningGrowthNorm p w' ρ b t.val := by
  have hUV : U = V := by
    apply closedTime_path_eq_of_ae_eq hbc
    filter_upwards [hU, hV] with s hs hs'
    exact Lp.ext (hs.symm.trans hs')
  subst V
  unfold runningGrowthNorm
  congr 1
  funext s
  let s' : ClosedTime b c := ⟨s.val, s.2.1, s.2.2.trans t.2.2⟩
  exact growth_truncated_congr p ρ s.val ((hw s').trans (hw' s').symm)

/-- The short intrinsic clock prevents the running growth norm of the closed
energy representative from crossing a uniform multiple of the budget. -/
theorem exists_growthFirstCrossing {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (h₂ : 2 < p.val)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) :
    ∃ (c₀ K : ℝ), 0 < c₀ ∧ 0 < K ∧
      ∀ (A : StructureOperator n)
        [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (b c : ℝ)
        (hbc : b < c) (v f : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
        let B := truncatedGrowthNorm p v 0 b + sourceGrowthNorm p f b c
        let F := sourceGrowthNorm p f b c
        (@PParabolic.Coefficient.IsWeakSolutionWith n p A
          (spaceTimeCylinder (Set.univ : Set (Space n)) b c) v G f) →
        (∀ᵐ z ∂volume.restrict (spaceTimeCylinder (Set.univ : Set (Space n)) b c), 0 ≤ v z) →
        MemLp v ∞ (volume.restrict (spaceTimeCylinder (Set.univ : Set (Space n)) b c)) →
        (∀ᵐ z ∂volume.restrict (spaceTimeCylinder (Set.univ : Set (Space n)) b c), 0 ≤ f z) →
        HasCompactSupport f →
        essSup (sliceMass (Set.univ : Set (Space n)) v) (volume.restrict (Ioo b c)) < ⊤ →
        AEMeasurable (fun x => v (x, b)) (spatialMeasure (Set.univ : Set (Space n))) →
        Tendsto (fun ε : {ε : ℝ // 0 < ε} =>
          positiveInitialSquareAverage (Set.univ : Set (Space n)) b
            (fun z => v z - v (z.1, b)) ε ε.2)
          (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) →
        truncatedGrowthNorm p v 0 b + sourceGrowthNorm p f b c < ⊤ →
        0 < B → ENNReal.ofReal (c - b) * B ^ (p.val - 2) ≤ ENNReal.ofReal c₀ →
        ∃ (U : HPath (Set.univ : Set (Space n)) b c) (v₀ : Space n × ℝ → ℝ),
          (∀ t : ClosedTime b c, IsIdentifiedSlice v₀ U t) ∧
          (∀ᵐ t ∂timeMeasure b c, IsIdentifiedSlice v U (Time.toClosed t)) ∧
          IsIdentifiedSlice v U (initialTime hbc) ∧
          ∀ ρ : ℝ, 0 < ρ → ∀ t : ClosedTime b c,
            runningGrowthNorm p v₀ ρ b t.val ≤ ENNReal.ofReal K * B := by
  obtain ⟨cGate, C₁, C₂, hcGate, hC₁, hC₂, bootstrap⟩ := exists_growthBootstrap hn p h₂ ν Λ ν₁
  let a := growthNu n p.val
  let lam := growthLambda n p.val
  let q := p.val - 2
  have hq : 0 < q := sub_pos.mpr h₂
  have hlam : 0 < lam := add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg n) hq.le) p.pos
  have ha : 0 < a := div_pos hlam hq
  have hscale : a * q = lam := (growth_parameters_and_norm n p.val h₂).2.1
  obtain ⟨c₀, K, hc₀, hK, atCrossing⟩ := growth_crossing_constants hq hlam ha hscale hcGate hC₁ hC₂
  have hKpos : 0 < K := zero_lt_one.trans hK
  refine ⟨c₀, K, hc₀, hKpos, ?_⟩
  intro A hA b c hbc v f G B F hv hvnonneg hvbound hf hfcomp hmass hmeas htrace hbudget hB hclock
  have hT : 0 < c - b := sub_pos.mpr hbc
  have hBreal : 0 < B.toReal := ENNReal.toReal_pos hB.ne' hbudget.ne
  have hFB : F ≤ B := le_add_self
  have hFfin : F < ⊤ := hFB.trans_lt hbudget
  have hsmall : (c - b) * B.toReal ^ q ≤ c₀ := by
    apply (ENNReal.ofReal_le_ofReal_iff hc₀.le).mp
    rw [ENNReal.ofReal_mul hT.le, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hq.le,
      ENNReal.ofReal_toReal hbudget.ne]
    exact hclock
  have hBembed : ENNReal.ofReal B.toReal = B := ENNReal.ofReal_toReal hbudget.ne
  have hlevel : ENNReal.ofReal (K * B.toReal) = ENNReal.ofReal K * B := by
    rw [ENNReal.ofReal_mul hKpos.le, hBembed]
  obtain ⟨U, v₀, hrepr, hinterior, hbottom, _⟩ :=
    truncatedGrowthContinuity hn p h₂ ν Λ ν₁ A b c hbc v f G 1 zero_lt_one
      hv hvnonneg hvbound hf hfcomp hmass hmeas htrace hbudget
  refine ⟨U, v₀, hrepr, hinterior, hbottom, ?_⟩
  intro ρ hρ t
  obtain ⟨V, w, hw, hV, _, hfinite, _, hcontinuous, _⟩ :=
    truncatedGrowthContinuity hn p h₂ ν Λ ν₁ A b c hbc v f G ρ hρ
      hv hvnonneg hvbound hf hfcomp hmass hmeas htrace hbudget
  let M (s : ℝ) := runningGrowthNorm p v₀ ρ b s
  have hnorm := growth_running_congr p ρ hbc U V hinterior hV hrepr hw
  have hfin (s : ClosedTime b c) : M s.val < ⊤ := by
    change runningGrowthNorm p v₀ ρ b s.val < ⊤
    rw [hnorm s]
    exact (hfinite s).2.1
  have hcont : ContinuousOn (fun s : ℝ => (M s).toReal) (Icc b c) :=
    continuousOn_iff_continuous_domRestrict.mpr
      (hcontinuous.congr fun s => congrArg ENNReal.toReal (hnorm s).symm)
  have hstart : M b ≤ B := by
    have hbottomNorm := growth_truncated_congr p ρ b ((hrepr (initialTime hbc)).trans hbottom.symm)
    have htruncate : truncatedGrowthNorm p v ρ b ≤ truncatedGrowthNorm p v 0 b := by
      refine iSup_le fun r => ?_
      exact le_iSup_of_le ⟨r.val, hρ.trans r.2⟩ le_rfl
    refine iSup_le fun s => ?_
    have hs : s.val = b := le_antisymm s.2.2 s.2.1
    rw [hs, hbottomNorm]
    exact htruncate.trans le_self_add
  have hstartReal : (M b).toReal < K * B.toReal :=
    (ENNReal.toReal_mono hbudget.ne hstart).trans_lt
      (by simpa only [one_mul] using mul_lt_mul_of_pos_right hK hBreal)
  by_contra! hbad
  change ENNReal.ofReal K * B < M t.val at hbad
  rw [← hlevel] at hbad
  have hendReal : K * B.toReal < (M t.val).toReal := by
    have he := ENNReal.toReal_strict_mono (hfin t).ne hbad
    rwa [ENNReal.toReal_ofReal (mul_nonneg hKpos.le hBreal.le)] at he
  -- A strict violation on the closed interval gives a crossing in the open slab.
  obtain ⟨s, hs, hcross⟩ := (intermediate_value_Ioo t.2.1
    (hcont.mono (Icc_subset_Icc_right t.2.2))) ⟨hstartReal, hendReal⟩
  let s' : Time b c := ⟨s, hs.1, hs.2.trans_le t.2.2⟩
  obtain ⟨W, w', hw', hW, _, hboot⟩ := @bootstrap A hA b c hbc v f G ρ hρ s'
    hv hvnonneg hvbound hf hfcomp hmass hmeas htrace hbudget
  have hsame := growth_running_congr p ρ hbc U W hinterior hW hrepr hw' (Time.toClosed s')
  change M s = runningGrowthNorm p w' ρ b s at hsame
  rw [← hsame] at hboot
  change (M s).toReal = K * B.toReal at hcross
  have hcross' : M s = ENNReal.ofReal (K * B.toReal) := by
    rw [← hcross]
    exact (ENNReal.ofReal_toReal (hfin (Time.toClosed s')).ne).symm
  have hsum : 0 ≤ K * B.toReal + F.toReal := add_nonneg
    (mul_nonneg hKpos.le hBreal.le) ENNReal.toReal_nonneg
  have hsum' : M s + F = ENNReal.ofReal (K * B.toReal + F.toReal) := by
    rw [hcross', ENNReal.ofReal_add (mul_nonneg hKpos.le hBreal.le) ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hFfin.ne]
  obtain ⟨hgate, hstrict⟩ := atCrossing hT hBreal ENNReal.toReal_nonneg
    (ENNReal.toReal_mono hbudget.ne hFB) hsmall
  have hgate' : ENNReal.ofReal (c - b) * (M s + F) ^ q ≤ ENNReal.ofReal cGate := by
    rw [hsum', ENNReal.ofReal_rpow_of_nonneg hsum hq.le, ← ENNReal.ofReal_mul hT.le]
    exact ENNReal.ofReal_le_ofReal hgate
  have hle := hboot hgate'
  have hCtime : 0 ≤ C₂ * (c - b) ^ (1 / lam) := mul_nonneg hC₂.le (Real.rpow_nonneg hT.le _)
  have hσ : 0 ≤ 1 + 1 / a := add_nonneg zero_le_one (one_div_nonneg.mpr ha.le)
  change M s ≤ ENNReal.ofReal C₁ * B + ENNReal.ofReal (C₂ * (c - b) ^ (1 / lam)) *
    (M s + F) ^ (1 + 1 / a) at hle
  have hright : ENNReal.ofReal (C₁ * B.toReal + C₂ * (c - b) ^ (1 / lam) *
      (K * B.toReal + F.toReal) ^ (1 + 1 / a)) =
      ENNReal.ofReal C₁ * B + ENNReal.ofReal (C₂ * (c - b) ^ (1 / lam)) *
        (M s + F) ^ (1 + 1 / a) := by
    rw [ENNReal.ofReal_add (mul_nonneg hC₁.le hBreal.le)
        (mul_nonneg hCtime (Real.rpow_nonneg hsum _)), ENNReal.ofReal_mul hC₁.le, hBembed,
      ENNReal.ofReal_mul hCtime, ← ENNReal.ofReal_rpow_of_nonneg hsum hσ, ← hsum']
  have hlt := (ENNReal.ofReal_lt_ofReal_iff (mul_pos hKpos hBreal)).mpr hstrict
  exact hlt.not_ge (hcross'.symm.le.trans (hle.trans hright.symm.le))

/-- The short intrinsic clock bounds the whole-space growth norm on every
interior slice of the identified closed energy path. -/
theorem exists_shortTimeGrowth {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (h₂ : 2 < p.val)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) :
    ∃ (c₀ K : ℝ), 0 < c₀ ∧ 0 < K ∧
      ∀ (A : StructureOperator n)
        [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (b c : ℝ)
        (hbc : b < c) (v f : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
        let B := truncatedGrowthNorm p v 0 b + sourceGrowthNorm p f b c
        let F := sourceGrowthNorm p f b c
        (@PParabolic.Coefficient.IsWeakSolutionWith n p A
          (spaceTimeCylinder (Set.univ : Set (Space n)) b c) v G f) →
        (∀ᵐ z ∂volume.restrict (spaceTimeCylinder (Set.univ : Set (Space n)) b c), 0 ≤ v z) →
        MemLp v ∞ (volume.restrict (spaceTimeCylinder (Set.univ : Set (Space n)) b c)) →
        (∀ᵐ z ∂volume.restrict (spaceTimeCylinder (Set.univ : Set (Space n)) b c), 0 ≤ f z) →
        HasCompactSupport f → wholeSpaceMassSup v b c < ⊤ →
        AEMeasurable (fun x => v (x, b)) (spatialMeasure (Set.univ : Set (Space n))) →
        Tendsto (fun ε : {ε : ℝ // 0 < ε} =>
          positiveInitialSquareAverage (Set.univ : Set (Space n)) b
            (fun z => v z - v (z.1, b)) ε ε.2)
          (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) →
        truncatedGrowthNorm p v 0 b + sourceGrowthNorm p f b c < ⊤ →
        ENNReal.ofReal (c - b) * B ^ (p.val - 2) ≤ ENNReal.ofReal c₀ →
        ∃ (U : HPath (Set.univ : Set (Space n)) b c) (v₀ : Space n × ℝ → ℝ),
          (∀ t : ClosedTime b c, IsIdentifiedSlice v₀ U t) ∧
          (∀ᵐ t ∂timeMeasure b c, IsIdentifiedSlice v U (Time.toClosed t)) ∧
          IsIdentifiedSlice v U (initialTime hbc) ∧
          ∀ t : Time b c, truncatedGrowthNorm p v₀ 0 t.val ≤ ENNReal.ofReal K * B := by
  obtain ⟨c₀, K, hc₀, hK, firstCrossing⟩ := exists_growthFirstCrossing hn p h₂ ν Λ ν₁
  refine ⟨c₀, K, hc₀, hK, ?_⟩
  intro A hA b c hbc v f G B F hv hvnonneg hvbound hf hfcomp hmass hmeas htrace hbudget hclock
  by_cases hB : B = 0
  · obtain ⟨hbottom, _, hvzero⟩ := growthZeroBudget hn p h₂ ν Λ ν₁ A b c hbc v f G
      hv hvnonneg hvbound hf hfcomp hmass hmeas htrace hbudget hB
    rw [← growth_cylinder_measure_eq] at hvzero
    have hzeroSlice (t : ClosedTime b c) :
        IsIdentifiedSlice (0 : Space n × ℝ → ℝ) (0 : HPath Set.univ b c) t :=
      (Lp.coeFn_zero ℝ 2 (spatialMeasure (Set.univ : Set (Space n)))).symm
    refine ⟨0, 0, hzeroSlice, ?_, ?_, ?_⟩
    · filter_upwards [ae_timeMeasure_iff.mpr (ae_spatial_sections hvzero)] with t ht
      exact Filter.EventuallyEq.trans ht (hzeroSlice (Time.toClosed t))
    · have hbottom' : (fun x => v (x, b)) =ᵐ[spatialMeasure Set.univ] 0 := by
        simpa only [spatialMeasure, Measure.restrict_univ, Filter.EventuallyEq, Pi.zero_apply] using hbottom
      exact Filter.EventuallyEq.trans hbottom' (hzeroSlice (initialTime hbc))
    · intro t
      simp [truncatedGrowthNorm, sliceMass, hB]
  · have hmassEss : essSup (sliceMass (Set.univ : Set (Space n)) v)
        (volume.restrict (Ioo b c)) < ⊤ := by
      refine (essSup_le_of_ae_le (wholeSpaceMassSup v b c) ?_).trans_lt hmass
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact le_iSup (fun s : Time b c => sliceMass Set.univ v s.val) ⟨t, ht⟩
    obtain ⟨U, v₀, hrepr, hinterior, hbottom, hrun⟩ := @firstCrossing A hA b c hbc v f G
      hv hvnonneg hvbound hf hfcomp hmassEss hmeas htrace hbudget (pos_iff_ne_zero.mpr hB) hclock
    refine ⟨U, v₀, hrepr, hinterior, hbottom, fun t => ?_⟩
    -- Every radius in the untruncated supremum lies above a positive cutoff.
    unfold truncatedGrowthNorm
    refine iSup_le fun R => ?_
    have hρ : 0 < R.val / 2 := half_pos R.2
    have hρR : R.val / 2 < R.val := half_lt_self R.2
    calc
      _ ≤ truncatedGrowthNorm p v₀ (R.val / 2) t.val :=
        le_iSup_of_le ⟨R.val, hρR⟩ le_rfl
      _ ≤ runningGrowthNorm p v₀ (R.val / 2) b t.val :=
        le_iSup_of_le ⟨t.val, t.2.1.le, le_rfl⟩ le_rfl
      _ ≤ ENNReal.ofReal K * B := hrun (R.val / 2) hρ (Time.toClosed t)

/-- The short-time growth bound holds at the terminal slice of the same
identified energy path, with the original constants. -/
theorem exists_shortTimeGrowthEndpoint {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (h₂ : 2 < p.val)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) :
    ∃ (c₀ K : ℝ), 0 < c₀ ∧ 0 < K ∧
      ∀ (A : StructureOperator n)
        [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (b c : ℝ)
        (hbc : b < c) (v f : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
        let B := truncatedGrowthNorm p v 0 b + sourceGrowthNorm p f b c
        let F := sourceGrowthNorm p f b c
        (@PParabolic.Coefficient.IsWeakSolutionWith n p A
          (spaceTimeCylinder (Set.univ : Set (Space n)) b c) v G f) →
        (∀ᵐ z ∂volume.restrict (spaceTimeCylinder (Set.univ : Set (Space n)) b c), 0 ≤ v z) →
        MemLp v ∞ (volume.restrict (spaceTimeCylinder (Set.univ : Set (Space n)) b c)) →
        (∀ᵐ z ∂volume.restrict (spaceTimeCylinder (Set.univ : Set (Space n)) b c), 0 ≤ f z) →
        HasCompactSupport f → wholeSpaceMassSup v b c < ⊤ →
        AEMeasurable (fun x => v (x, b)) (spatialMeasure (Set.univ : Set (Space n))) →
        Tendsto (fun ε : {ε : ℝ // 0 < ε} =>
          positiveInitialSquareAverage (Set.univ : Set (Space n)) b
            (fun z => v z - v (z.1, b)) ε ε.2)
          (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) →
        truncatedGrowthNorm p v 0 b + sourceGrowthNorm p f b c < ⊤ →
        ENNReal.ofReal (c - b) * B ^ (p.val - 2) ≤ ENNReal.ofReal c₀ →
        ∃ (U : HPath (Set.univ : Set (Space n)) b c) (v₀ : Space n × ℝ → ℝ),
          (∀ t : ClosedTime b c, IsIdentifiedSlice v₀ U t) ∧
          (∀ᵐ t ∂timeMeasure b c, IsIdentifiedSlice v U (Time.toClosed t)) ∧
          IsIdentifiedSlice v U (initialTime hbc) ∧
          (∀ t : Time b c, truncatedGrowthNorm p v₀ 0 t.val ≤ ENNReal.ofReal K * B) ∧
          truncatedGrowthNorm p v₀ 0 c ≤ ENNReal.ofReal K * B := by
  obtain ⟨c₀, K, hc₀, hK, growth⟩ := exists_shortTimeGrowth hn p h₂ ν Λ ν₁
  refine ⟨c₀, K, hc₀, hK, ?_⟩
  intro A hA b c hbc v f G B F hv hvnonneg hvbound hf hfcomp hmass hmeas htrace hbudget hclock
  obtain ⟨U, v₀, hrepr, hinterior, hbottom, hopen⟩ := @growth A hA b c hbc v f G
    hv hvnonneg hvbound hf hfcomp hmass hmeas htrace hbudget hclock
  refine ⟨U, v₀, hrepr, hinterior, hbottom, hopen, ?_⟩
  have hmassEss : essSup (sliceMass (Set.univ : Set (Space n)) v)
      (volume.restrict (Ioo b c)) < ⊤ := by
    refine (essSup_le_of_ae_le (wholeSpaceMassSup v b c) ?_).trans_lt hmass
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact le_iSup (fun s : Time b c => sliceMass Set.univ v s.val) ⟨t, ht⟩
  have hKfin : ENNReal.ofReal K * B ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hbudget.ne
  unfold truncatedGrowthNorm
  refine iSup_le fun R => ?_
  let ρ := R.val / 2
  have hρ : 0 < ρ := half_pos R.2
  have hρR : ρ < R.val := half_lt_self R.2
  obtain ⟨V, w, hw, hV, _, hfinite, hcontinuous, _, _⟩ :=
    truncatedGrowthContinuity hn p h₂ ν Λ ν₁ A b c hbc v f G ρ hρ
      hv hvnonneg hvbound hf hfcomp hmassEss hmeas htrace hbudget
  have hUV : U = V := by
    apply closedTime_path_eq_of_ae_eq hbc
    filter_upwards [hinterior, hV] with s hs hs'
    exact Lp.ext (hs.symm.trans hs')
  subst V
  have hnorm (t : ClosedTime b c) :
      truncatedGrowthNorm p v₀ ρ t.val = truncatedGrowthNorm p w ρ t.val :=
    growth_truncated_congr p ρ t.val ((hrepr t).trans (hw t).symm)
  have hopenTruncated (t : Time b c) :
      truncatedGrowthNorm p w ρ t.val ≤ ENNReal.ofReal K * B := by
    have hslice : truncatedGrowthNorm p v₀ ρ t.val = truncatedGrowthNorm p w ρ t.val :=
      hnorm (Time.toClosed t)
    rw [← hslice]
    have hle : truncatedGrowthNorm p v₀ ρ t.val ≤ truncatedGrowthNorm p v₀ 0 t.val :=
      iSup_le fun r => le_iSup_of_le ⟨r.val, hρ.trans r.2⟩ le_rfl
    exact hle.trans (hopen t)
  calc
    _ ≤ truncatedGrowthNorm p v₀ ρ c := le_iSup_of_le ⟨R.val, hρR⟩ le_rfl
    _ = truncatedGrowthNorm p w ρ c := hnorm ⟨c, hbc.le, le_rfl⟩
    _ ≤ ENNReal.ofReal K * B := by
      apply (ENNReal.toReal_le_toReal (hfinite ⟨c, hbc.le, le_rfl⟩).1.ne hKfin).mp
      have hclosure : closure (Ioo b c) = Icc b c := closure_Ioo hbc.ne
      have hcont : ContinuousOn (fun s => (truncatedGrowthNorm p w ρ s).toReal)
          (closure (Ioo b c)) := by
        rw [hclosure]
        exact continuousOn_iff_continuous_domRestrict.mpr hcontinuous
      refine le_on_closure (fun s hs => ENNReal.toReal_mono hKfin (hopenTruncated ⟨s, hs⟩))
        hcont continuousOn_const ?_
      rw [hclosure]
      exact ⟨hbc.le, le_rfl⟩

/-- A common grouped source coefficient, endpoint allowance and intrinsic clock
for the dyadic waiting iteration. -/
theorem exists_waitingGroupContraction {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (h₂ : 2 < p.val)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (c₀ C₀ : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) :
    ∃ (Csource : ℝ) (m : ℕ) (K ε₀ : ℝ), 0 < Csource ∧ 0 < m ∧ 0 < K ∧ 0 < ε₀ ∧
      C₀ * (2 : ℝ) ^ (-(m : ℝ) * growthDelta p.val) ≤ 1 / 4 ∧ 2 * C₀ * Csource ≤ K ∧
      ∀ (A : StructureOperator n)
        [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
        (v f : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
        (b ε : ℝ) (hε : 0 < ε) (j : ℤ),
        (@PParabolic.Coefficient.IsWeakSolutionWith n p A
          (Set.univ : Set (Space n × ℝ)) v G f) →
        (∀ᵐ z ∂volume.restrict (Set.univ : Set (Space n × ℝ)), 0 ≤ v z) →
        MemLp v ∞ (volume.restrict (Set.univ : Set (Space n × ℝ))) →
        (∀ᵐ z ∂volume.restrict (Set.univ : Set (Space n × ℝ)), 0 ≤ f z) →
        HasCompactSupport f →
        (∀ᵐ z ∂volume.restrict (Set.univ ×ˢ Iio b), v z = 0 ∧ f z = 0) →
        (∀ (R : ℝ), 0 < R → ∀ i : ℤ, sourceMass (euclideanBall R ×ˢ waitingStrip i) f ≤
          ENNReal.ofReal (ε * R ^ (growthNu n p.val) * dyadicTime i ^ (-(growthDelta p.val)))) →
        ε ≤ ε₀ →
        sourceGrowthNorm p f (-(dyadicTime j)) (-(dyadicTime (j + (m : ℤ)))) ≤
          ENNReal.ofReal (Csource * ε * dyadicTime (j + (m : ℤ)) ^ (-(growthDelta p.val))) ∧
        ∀ (v₀ : Space n × ℝ → ℝ), IsWholeSpaceSliceRepresentative v v₀ →
          truncatedGrowthNorm p v₀ 0 (-(dyadicTime j)) ≤
            ENNReal.ofReal (K * ε * dyadicTime j ^ (-(growthDelta p.val))) →
          let B := truncatedGrowthNorm p v₀ 0 (-(dyadicTime j)) +
            sourceGrowthNorm p f (-(dyadicTime j)) (-(dyadicTime (j + (m : ℤ))))
          B ≤ ENNReal.ofReal ((K * (2 : ℝ) ^ (-(m : ℝ) * growthDelta p.val) + Csource) *
            ε * dyadicTime (j + (m : ℤ)) ^ (-(growthDelta p.val))) ∧
          ENNReal.ofReal C₀ * B <
            ENNReal.ofReal (K * ε * dyadicTime (j + (m : ℤ)) ^ (-(growthDelta p.val))) ∧
          dyadicTime j - dyadicTime (j + (m : ℤ)) ≤ (2 : ℝ) ^ m * dyadicTime (j + (m : ℤ)) ∧
          ENNReal.ofReal (dyadicTime j - dyadicTime (j + (m : ℤ))) * B ^ (p.val - 2) ≤
            ENNReal.ofReal ((2 : ℝ) ^ m *
              (K * (2 : ℝ) ^ (-(m : ℝ) * growthDelta p.val) + Csource) ^ (p.val - 2) *
                ε ^ (p.val - 2)) ∧
          (2 : ℝ) ^ m * (K * (2 : ℝ) ^ (-(m : ℝ) * growthDelta p.val) + Csource) ^ (p.val - 2) *
            ε ^ (p.val - 2) ≤ c₀ := by
  obtain ⟨Csource, hCsource, groupSource⟩ := exists_waitingGroupSource hn p h₂ ν Λ ν₁
  -- Absorption at twice the growth coefficient gives strict contraction at C₀.
  have hdouble : 0 < 2 * C₀ := mul_pos two_pos hC₀
  obtain ⟨m, K, ε₀, hm, hK, hε₀, hshrink, hlarge, hsmall⟩ :=
    PParabolic.Boundary.Internal.Necessity.grouped_waiting_source_constants
      p.val Csource (2 * C₀) c₀ h₂ hCsource hdouble hc₀
  let θ : ℝ := (2 : ℝ) ^ (-(m : ℝ))
  let q : ℝ := θ ^ growthDelta p.val
  let D : ℝ := K * q + Csource
  have htwo : (0 : ℝ) < 2 := two_pos
  have hθ : 0 < θ := Real.rpow_pos_of_pos htwo _
  have hq : 0 ≤ q := Real.rpow_nonneg hθ.le _
  have hD : 0 ≤ D := add_nonneg (mul_nonneg hK.le hq) hCsource.le
  have hqEq : q = (2 : ℝ) ^ (-(m : ℝ) * growthDelta p.val) :=
    (Real.rpow_mul htwo.le _ _).symm
  have hθInv : θ⁻¹ = (2 : ℝ) ^ m := by
    dsimp [θ]
    rw [Real.rpow_neg htwo.le, inv_inv, Real.rpow_natCast]
  change (2 * C₀) * q ≤ 1 / 4 at hshrink
  have hshrink' : C₀ * q ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_right (by linarith only [hC₀]) hq).trans hshrink
  have hlarge' : 2 * C₀ * Csource ≤ K :=
    (mul_le_mul_of_nonneg_right (by linarith only [hC₀]) hCsource.le).trans hlarge
  refine ⟨Csource, m, K, ε₀, hCsource, hm, hK, hε₀, hqEq ▸ hshrink', hlarge', ?_⟩
  intro A hA v f G b ε hε j hv hvnonneg hvbound hf hfcomp hpast hstrip hεle
  have hsource := @groupSource A hA v f G b ε hε j m hm hv hvnonneg hvbound hf hfcomp hpast hstrip
  refine ⟨hsource, ?_⟩
  intro v₀ hrepr hstart B
  let S := dyadicTime (j + (m : ℤ))
  let T := dyadicTime j - S
  let a := ε * S ^ (-(growthDelta p.val))
  have hS : 0 < S := dyadicTime_pos _
  have hT : 0 ≤ T := by
    apply sub_nonneg.mpr
    unfold S dyadicTime
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) m]
  have ha : 0 < a := mul_pos hε (Real.rpow_pos_of_pos hS _)
  have hscale : dyadicTime j = θ⁻¹ * S := by
    rw [hθInv, ← Real.rpow_natCast]
    unfold S dyadicTime
    rw [← Real.rpow_add htwo]
    congr 1
    push_cast
    ring
  have htime : T ≤ θ⁻¹ * S := (sub_le_self _ hS.le).trans_eq hscale
  have hgrowthScale : dyadicTime j ^ (-(growthDelta p.val)) = q * S ^ (-(growthDelta p.val)) := by
    rw [hscale, Real.mul_rpow (inv_nonneg.mpr hθ.le) hS.le, Real.inv_rpow hθ.le,
      Real.rpow_neg hθ.le, inv_inv]
  have hbudget : B ≤ ENNReal.ofReal (D * a) := by
    refine (add_le_add hstart hsource).trans_eq ?_
    rw [hgrowthScale, ← ENNReal.ofReal_add
      (mul_nonneg (mul_nonneg hK.le hε.le) (mul_nonneg hq (Real.rpow_nonneg hS.le _)))
      (mul_nonneg (mul_nonneg hCsource.le hε.le) (Real.rpow_nonneg hS.le _))]
    apply congrArg ENNReal.ofReal
    change K * ε * (q * S ^ (-(growthDelta p.val))) +
      Csource * ε * S ^ (-(growthDelta p.val)) = D * a
    unfold D a
    ring
  obtain ⟨_, _, _, _, _, _, _, _, hbudgetFin⟩ :=
    waitingGroupGrowthPremises hn p h₂ ν Λ ν₁ A v f G b ε hε j m hm v₀
      hv hvnonneg hvbound hf hfcomp hpast hstrip hrepr
  have hBfin : B ≠ ⊤ := (hbudgetFin (hstart.trans_lt ENNReal.ofReal_lt_top)).ne
  have hBreal : B.toReal ≤ D * a := by
    simpa only [ENNReal.toReal_ofReal (mul_nonneg hD ha.le)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hbudget
  have habsorb := PParabolic.Boundary.Internal.Necessity.grouped_waiting_absorption
    (2 * C₀) K Csource q a B.toReal hdouble.le hK.le ha.le hshrink hlarge hBreal
  have hstrict : C₀ * B.toReal < K * a := by
    linarith only [habsorb, mul_pos hK ha]
  have hcontraction : ENNReal.ofReal C₀ * B < ENNReal.ofReal (K * a) := by
    rw [← ENNReal.ofReal_toReal hBfin, ← ENNReal.ofReal_mul hC₀.le]
    exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos hK ha)).mpr hstrict
  have hclock := PParabolic.Boundary.Internal.Necessity.grouped_waiting_duration_bound
    p.val D ε S θ T B.toReal h₂ hD hε.le hS hθ ENNReal.toReal_nonneg htime
    (by simpa only [a, mul_assoc] using hBreal)
  have hclock' : ENNReal.ofReal T * B ^ (p.val - 2) ≤
      ENNReal.ofReal (θ⁻¹ * D ^ (p.val - 2) * ε ^ (p.val - 2)) := by
    rw [← ENNReal.ofReal_toReal hBfin,
      ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr h₂.le),
      ← ENNReal.ofReal_mul hT]
    exact ENNReal.ofReal_le_ofReal hclock
  have hsmall' : θ⁻¹ * D ^ (p.val - 2) * ε ^ (p.val - 2) ≤ c₀ := hsmall ε hε.le hεle
  exact ⟨by simpa only [D, a, hqEq, mul_assoc] using hbudget,
    by simpa only [a, mul_assoc] using hcontraction,
    hθInv ▸ htime, by simpa only [hθInv, D, hqEq] using hclock',
    by simpa only [hθInv, D, hqEq] using hsmall'⟩

open Equation.LocalEnergy.Weak.Trace (restrictPath)
open Equation.Internal.LocalEnergy.Weak.Trace
  (quasiMeasurePreserving_timeWindowInclusion)

private theorem waiting_paths_agree_at {n : ℕ} {a c a' c' : ℝ}
    {v : Space n × ℝ → ℝ} (U : HPath Set.univ a c) (V : HPath Set.univ a' c')
    (hU : ∀ᵐ s ∂timeMeasure a c, IsIdentifiedSlice v U (Time.toClosed s))
    (hV : ∀ᵐ s ∂timeMeasure a' c', IsIdentifiedSlice v V (Time.toClosed s))
    (hinter : max a a' < min c c') (t : ClosedTime a c) (t' : ClosedTime a' c')
    (ht : t.val = t'.val) :
    U t = V t' := by
  let U' := restrictPath U (le_max_left a a') (min_le_left c c')
  let V' := restrictPath V (le_max_right a a') (min_le_right c c')
  have hUV : U' = V' := by
    apply closedTime_path_eq_of_ae_eq hinter
    filter_upwards [
      (quasiMeasurePreserving_timeWindowInclusion (le_max_left a a') (min_le_left c c')).ae hU,
      (quasiMeasurePreserving_timeWindowInclusion (le_max_right a a') (min_le_right c c')).ae hV]
      with s hs hs'
    apply Lp.ext
    exact hs.symm.trans hs'
  have ht' : t.val ∈ Icc a' c' := ht.symm ▸ t'.2
  let s : ClosedTime (max a a') (min c c') :=
    ⟨t.val, max_le t.2.1 ht'.1, le_min t.2.2 ht'.2⟩
  have he := congrArg (fun P : HPath Set.univ (max a a') (min c c') => P s) hUV
  change U t = V ⟨t.val, ht'⟩ at he
  exact he.trans (congrArg (fun s => V s) (Subtype.ext ht))

/-- Patch the closed whole-space paths on a countable exhaustion. On the common
full-measure set of good time slices the representative can keep the raw values. -/
private theorem waiting_slice_representative {n : ℕ} (v : Space n × ℝ → ℝ)
    (hpath : ∀ a c : ℝ, a < c → ∃ U : HPath (Set.univ : Set (Space n)) a c,
      ∀ᵐ t ∂timeMeasure a c, IsIdentifiedSlice v U (Time.toClosed t)) :
    ∃ v₀ : Space n × ℝ → ℝ, IsWholeSpaceSliceRepresentative v v₀ ∧
      ∀ {a c : ℝ}, a < c → ∀ U : HPath (Set.univ : Set (Space n)) a c,
        (∀ᵐ t ∂timeMeasure a c, IsIdentifiedSlice v U (Time.toClosed t)) →
        ∀ t : ClosedTime a c, IsIdentifiedSlice v₀ U t := by
  classical
  let r (k : ℕ) : ℝ := (k : ℝ) + 1
  have hr (k : ℕ) : -r k < r k := by
    dsimp [r]
    linarith only [Nat.cast_nonneg (α := ℝ) k]
  choose P hP using fun k => hpath (-r k) (r k) (hr k)
  have hcover (t : ℝ) : ∃ k : ℕ, t ∈ Ioo (-r k) (r k) := by
    obtain ⟨k, hk⟩ := exists_nat_gt |t|
    have hlo := neg_abs_le t
    have hhi := le_abs_self t
    exact ⟨k, by dsimp [r]; constructor <;> linarith only [hk, hlo, hhi]⟩
  choose k hk using hcover
  let good (t : ℝ) : Prop := ∀ i (hi : t ∈ Ioo (-r i) (r i)),
    IsIdentifiedSlice v (P i) ⟨t, hi.1.le, hi.2.le⟩
  have hgood : ∀ᵐ t ∂(volume : Measure ℝ), good t := by
    apply ae_all_iff.mpr
    intro i
    have hi := (ae_restrict_iff' measurableSet_Ioo).mp
      ((ae_timeMeasure_iff (P := fun t => ∀ ht : t ∈ Ioo (-r i) (r i),
        IsIdentifiedSlice v (P i) ⟨t, ht.1.le, ht.2.le⟩)).mp
        ((hP i).mono fun _ ht _ => ht))
    exact hi.mono fun _ ht hs => ht hs hs
  let v₀ (z : Space n × ℝ) : ℝ :=
    if good z.2 then v z else P (k z.2) ⟨z.2, (hk z.2).1.le, (hk z.2).2.le⟩ z.1
  have hae : v₀ =ᵐ[volume] v := by
    have hs : ∀ᵐ z : Space n × ℝ ∂volume, good z.2 :=
      Measure.quasiMeasurePreserving_snd.ae hgood
    exact hs.mono fun z hz => if_pos hz
  have hclosed {a c : ℝ} (hac : a < c) (U : HPath Set.univ a c)
      (hU : ∀ᵐ t ∂timeMeasure a c, IsIdentifiedSlice v U (Time.toClosed t))
      (t : ClosedTime a c) : IsIdentifiedSlice v₀ U t := by
    let i := k t.val
    have hi : t.val ∈ Ioo (-r i) (r i) := hk t.val
    let t' : ClosedTime (-r i) (r i) := ⟨t.val, hi.1.le, hi.2.le⟩
    have hoverlap : max a (-r i) < min c (r i) :=
      max_lt (lt_min hac (t.2.1.trans_lt hi.2)) (lt_min (hi.1.trans_le t.2.2) (hr i))
    have he := waiting_paths_agree_at U (P i) hU (hP i) hoverlap t t' rfl
    change (fun x => if good t.val then v (x, t.val) else P i t' x)
      =ᵐ[spatialMeasure Set.univ] (U t : Space n → ℝ)
    rw [he]
    by_cases hg : good t.val
    · simp only [if_pos hg]
      exact hg i hi
    · simp only [if_neg hg]
      exact Filter.EventuallyEq.rfl
  refine ⟨v₀, ⟨hae, ?_⟩, hclosed⟩
  intro R hR a c hac
  obtain ⟨U, hU⟩ := hpath a c hac
  let D := euclideanBall (n := n) R
  let V : HPath D a c := ⟨fun t => growthRestrictValue D (U t),
    (growthRestrictValue D).continuous.comp U.continuous⟩
  have hrestrict {w : Space n × ℝ → ℝ} {t : ClosedTime a c}
      (ht : IsIdentifiedSlice w U t) : IsIdentifiedSlice w V t :=
    Filter.EventuallyEq.trans
      (ae_mono (Measure.restrict_mono (subset_univ D) le_rfl) ht)
      (growth_restrict_value_ae D (U t)).symm
  exact ⟨V, hU.mono fun _ ht => hrestrict ht, fun t => hrestrict (hclosed hac U hU t)⟩

private theorem waiting_solution_congr_value {n : ℕ} {p : Exponent} {ν Λ : ℝ}
    {A : StructureOperator n} [IsPStructure p ν Λ A]
    {D : Set (Space n × ℝ)} {v v₀ f : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hv : @PParabolic.Coefficient.IsWeakSolutionWith n p A D v G f)
    (he : v =ᵐ[volume.restrict D] v₀) :
    @PParabolic.Coefficient.IsWeakSolutionWith n p A D v₀ G f := by
  refine ⟨PParabolic.Coefficient.WeakData.of_rawEnergy (ν := ν) (Λ := Λ) hv.1.isOpen
    (Equation.LocalEnergy.Weak.raw_energy_congr_ae_open hv.1.rawEnergy he)
    hv.1.source_memLp, ?_⟩
  intro φ
  have h := integral_congr_ae (he.mono fun z hz => by
    simp only [PParabolic.Coefficient.weakIntegrand, hz] :
    PParabolic.Coefficient.weakIntegrand A v G φ.val =ᵐ[volume.restrict D]
      PParabolic.Coefficient.weakIntegrand A v₀ G φ.val)
  exact h.symm.trans (hv.2 φ)

private theorem waiting_exists_start (b : ℝ) : ∃ j : ℤ, -dyadicTime j < b := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (-b) (show (1 : ℝ) < 2 by norm_num)
  refine ⟨-(k : ℤ), ?_⟩
  have he : dyadicTime (-(k : ℤ)) = (2 : ℝ) ^ k := by
    simp only [dyadicTime, Int.cast_neg, Int.cast_natCast, neg_neg, Real.rpow_natCast]
  rw [he]
  linarith only [hk]

set_option maxHeartbeats 1500000 in
/-- One dyadic clock and one slice representative carry the waiting bounds
through every open group and its actual terminal slice. -/
theorem exists_waitingGroupedEndpoint {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (h₂ : 2 < p.val)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) :
    ∃ (c₀ C₀ Csource : ℝ) (m : ℕ) (K ε₀ : ℝ),
      0 < c₀ ∧ 0 < C₀ ∧ 0 < Csource ∧ 0 < m ∧ 0 < K ∧ 0 < ε₀ ∧
      ∀ (A : StructureOperator n)
        [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
        (v f : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) (b ε : ℝ) (hε : 0 < ε),
        (@PParabolic.Coefficient.IsWeakSolutionWith n p A
          (Set.univ : Set (Space n × ℝ)) v G f) →
        (∀ᵐ z ∂volume.restrict (Set.univ : Set (Space n × ℝ)), 0 ≤ v z) →
        MemLp v ∞ (volume.restrict (Set.univ : Set (Space n × ℝ))) →
        (∀ᵐ z ∂volume.restrict (Set.univ : Set (Space n × ℝ)), 0 ≤ f z) →
        HasCompactSupport f →
        (∀ᵐ z ∂volume.restrict (Set.univ ×ˢ Iio b), v z = 0 ∧ f z = 0) →
        (∀ (R : ℝ), 0 < R → ∀ i : ℤ, sourceMass (euclideanBall R ×ˢ waitingStrip i) f ≤
          ENNReal.ofReal (ε * R ^ (growthNu n p.val) * dyadicTime i ^ (-(growthDelta p.val)))) →
        ε ≤ ε₀ →
        ∃ v₀ : Space n × ℝ → ℝ, IsWholeSpaceSliceRepresentative v v₀ ∧
          ∃ j₀ : ℤ, -dyadicTime j₀ < b ∧ ∀ k : ℕ,
            truncatedGrowthNorm p v₀ 0 (-(dyadicTime (j₀ + (k : ℤ) * (m : ℤ)))) ≤
              ENNReal.ofReal (K * ε * dyadicTime (j₀ + (k : ℤ) * (m : ℤ)) ^ (-(growthDelta p.val))) ∧
            (let B := truncatedGrowthNorm p v₀ 0 (-(dyadicTime (j₀ + (k : ℤ) * (m : ℤ)))) +
              sourceGrowthNorm p f (-(dyadicTime (j₀ + (k : ℤ) * (m : ℤ))))
                (-(dyadicTime (j₀ + ((k : ℤ) + 1) * (m : ℤ))))
             B ≤ ENNReal.ofReal ((K * (2 : ℝ) ^ (-(m : ℝ) * growthDelta p.val) + Csource) *
                ε * dyadicTime (j₀ + ((k : ℤ) + 1) * (m : ℤ)) ^ (-(growthDelta p.val))) ∧
             ENNReal.ofReal (dyadicTime (j₀ + (k : ℤ) * (m : ℤ)) -
                dyadicTime (j₀ + ((k : ℤ) + 1) * (m : ℤ))) * B ^ (p.val - 2) ≤ ENNReal.ofReal c₀ ∧
             truncatedGrowthNorm p v₀ 0 (-(dyadicTime (j₀ + ((k : ℤ) + 1) * (m : ℤ)))) ≤
                ENNReal.ofReal C₀ * B ∧
             ∀ t : ℝ, -(dyadicTime (j₀ + (k : ℤ) * (m : ℤ))) < t →
                t < -(dyadicTime (j₀ + ((k : ℤ) + 1) * (m : ℤ))) →
                truncatedGrowthNorm p v₀ 0 t ≤ ENNReal.ofReal C₀ * B) := by
  obtain ⟨c₀, C₀, hc₀, hC₀, growthEndpoint⟩ := exists_shortTimeGrowthEndpoint hn p h₂ ν Λ ν₁
  obtain ⟨Csource, m, K, ε₀, hCsource, hm, hK, hε₀, _, _, contraction⟩ :=
    exists_waitingGroupContraction hn p h₂ ν Λ ν₁ c₀ C₀ hc₀ hC₀
  refine ⟨c₀, C₀, Csource, m, K, ε₀, hc₀, hC₀, hCsource, hm, hK, hε₀, ?_⟩
  intro A hA v f G b ε hε hv hvnonneg hvbound hf hfcomp hpast hstrip hεle
  obtain ⟨v₀, hrep, hclosed⟩ := waiting_slice_representative v (fun a c hac => by
    obtain ⟨_, U, _, _, hU, _⟩ :=
      waiting_slab_path hn p h₂ ν Λ ν₁ A v f G b hac hv hvnonneg hvbound hf hfcomp hpast
    exact ⟨U, hU.2.2.2⟩)
  obtain ⟨j₀, hj₀⟩ := waiting_exists_start b
  let allowance (j : ℤ) := ENNReal.ofReal (K * ε * dyadicTime j ^ (-(growthDelta p.val)))
  have hbase : truncatedGrowthNorm p v₀ 0 (-(dyadicTime j₀)) ≤ allowance j₀ := by
    let a := -dyadicTime j₀
    let c := (a + b) / 2
    have hac : a < c := by dsimp [a, c]; linarith only [hj₀]
    have hcb : c < b := by dsimp [a, c]; linarith only [hj₀]
    let U : HPath (Set.univ : Set (Space n)) a c := 0
    have htime : Ioo a c ⊆ Iio b := fun _ ht => ht.2.trans hcb
    have hz : ∀ᵐ z ∂volume.restrict (Set.univ ×ˢ Ioo a c), v z = 0 :=
      ae_mono (Measure.restrict_mono (Set.prod_mono subset_rfl htime) le_rfl)
        (hpast.mono fun _ hz => hz.1)
    have hU : ∀ᵐ t ∂timeMeasure a c, IsIdentifiedSlice v U (Time.toClosed t) := by
      filter_upwards [ae_timeMeasure_iff.mpr (waiting_ae_time univ (Ioo a c) hz)] with t ht
      exact Filter.EventuallyEq.trans ht (Lp.coeFn_zero ℝ 2 (spatialMeasure Set.univ)).symm
    have ha := hclosed hac U hU (initialTime hac)
    have hzero : (fun x => v₀ (x, a)) =ᵐ[spatialMeasure Set.univ]
        (fun x => (0 : Space n × ℝ → ℝ) (x, a)) :=
      ha.trans (Lp.coeFn_zero ℝ 2 (spatialMeasure Set.univ))
    rw [growth_truncated_congr p 0 a hzero]
    simp [truncatedGrowthNorm, sliceMass]
  have hstep (j : ℤ) (hstart : truncatedGrowthNorm p v₀ 0 (-(dyadicTime j)) ≤ allowance j) :
      let a := -dyadicTime j
      let c := -dyadicTime (j + (m : ℤ))
      let B := truncatedGrowthNorm p v₀ 0 a + sourceGrowthNorm p f a c
      truncatedGrowthNorm p v₀ 0 c ≤ allowance (j + (m : ℤ)) ∧
        B ≤ ENNReal.ofReal ((K * (2 : ℝ) ^ (-(m : ℝ) * growthDelta p.val) + Csource) *
          ε * dyadicTime (j + (m : ℤ)) ^ (-(growthDelta p.val))) ∧
        ENNReal.ofReal (dyadicTime j - dyadicTime (j + (m : ℤ))) * B ^ (p.val - 2) ≤
          ENNReal.ofReal c₀ ∧
        truncatedGrowthNorm p v₀ 0 c ≤ ENNReal.ofReal C₀ * B ∧
        ∀ t : ℝ, a < t → t < c → truncatedGrowthNorm p v₀ 0 t ≤ ENNReal.ofReal C₀ * B := by
    intro a c B
    have hac : a < c := waiting_group_time_lt j hm
    obtain ⟨_, hclock⟩ := @contraction A hA v f G b ε hε j hv hvnonneg hvbound hf
      hfcomp hpast hstrip hεle
    obtain ⟨hB, habsorb, _, hduration, hsmall⟩ := hclock v₀ hrep hstart
    have hgate := hduration.trans (ENNReal.ofReal_le_ofReal hsmall)
    obtain ⟨U, _, _, hU, _, hU₀, hmassClosed, htrace, hfinite⟩ :=
      waitingGroupGrowthPremises hn p h₂ ν Λ ν₁ A v f G b ε hε j m hm v₀
        hv hvnonneg hvbound hf hfcomp hpast hstrip hrep
    have hbudget : B < ⊤ := hfinite (hstart.trans_lt ENNReal.ofReal_lt_top)
    have hlength : c - a = dyadicTime j - dyadicTime (j + (m : ℤ)) := by
      dsimp only [c, a]
      ring
    have hgate' : ENNReal.ofReal (c - a) * B ^ (p.val - 2) ≤ ENNReal.ofReal c₀ := by
      rw [hlength]
      exact hgate
    let D := spaceTimeCylinder (Set.univ : Set (Space n)) a c
    have hle : volume.restrict D ≤ volume.restrict (Set.univ : Set (Space n × ℝ)) :=
      Measure.restrict_mono (subset_univ D) le_rfl
    have he : v =ᵐ[volume.restrict D] v₀ :=
      hrep.1.symm.filter_mono (ae_mono Measure.restrict_le_self)
    have hv₀ := waiting_solution_congr_value (ν := ν) (Λ := Λ)
      (hv.restrict (isOpen_univ.prod isOpen_Ioo) (subset_univ D)) he
    have hnonneg : ∀ᵐ z ∂volume.restrict D, 0 ≤ v₀ z := by
      filter_upwards [ae_mono hle hvnonneg, he] with z hz hz'
      rwa [← hz']
    have hbounded := (hvbound.mono_measure hle).ae_eq he
    have hmass : wholeSpaceMassSup v₀ a c < ⊤ :=
      (iSup_le fun t : Time a c => le_iSup_of_le (Time.toClosed t) le_rfl).trans_lt hmassClosed
    have hmeas : AEMeasurable (fun x => v₀ (x, a)) (spatialMeasure Set.univ) :=
      (Lp.aestronglyMeasurable (U (initialTime hac))).aemeasurable.congr
        (hU₀ (initialTime hac)).symm
    obtain ⟨V, w, hw, hV, _, hopen, hend⟩ := @growthEndpoint A hA a c hac v₀ f G hv₀
      hnonneg hbounded (ae_mono hle hf) hfcomp hmass hmeas htrace hbudget hgate'
    have hUV : U = V := by
      apply closedTime_path_eq_of_ae_eq hac
      have hU₀' := ae_of_all (timeMeasure a c) fun t => hU₀ (Time.toClosed t)
      filter_upwards [hU₀', hV] with t ht ht'
      exact Lp.ext (ht.symm.trans ht')
    subst V
    have hnorm (t : ClosedTime a c) :
        truncatedGrowthNorm p v₀ 0 t.val = truncatedGrowthNorm p w 0 t.val :=
      growth_truncated_congr p 0 t.val ((hU₀ t).trans (hw t).symm)
    have hend' : truncatedGrowthNorm p v₀ 0 c ≤ ENNReal.ofReal C₀ * B := by
      have heq : truncatedGrowthNorm p v₀ 0 c = truncatedGrowthNorm p w 0 c :=
        hnorm ⟨c, hac.le, le_rfl⟩
      rw [heq]
      exact hend
    refine ⟨hend'.trans habsorb.le, hB, hgate, hend', ?_⟩
    intro t hat htc
    rw [hnorm ⟨t, hat.le, htc.le⟩]
    exact hopen ⟨t, hat, htc⟩
  let j (k : ℕ) := j₀ + (k : ℤ) * (m : ℤ)
  have hj (k : ℕ) : j (k + 1) = j k + (m : ℤ) := by
    simp only [j, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_assoc]
  have hstart (k : ℕ) : truncatedGrowthNorm p v₀ 0 (-(dyadicTime (j k))) ≤ allowance (j k) := by
    induction k with
    | zero => simpa only [j, Nat.cast_zero, zero_mul, add_zero] using hbase
    | succ k ih =>
      rw [hj k]
      exact (hstep (j k) ih).1
  refine ⟨v₀, hrep, j₀, hj₀, fun k => ⟨hstart k, ?_⟩⟩
  simpa only [j, ← add_assoc, ← add_mul, ← Nat.cast_succ, hj] using
    (hstep (j k) (hstart k)).2

/-- The identified ball paths give zero mass at every time in the zero prehistory. -/
private theorem waiting_growth_eq_zero_before {n : ℕ} (p : Exponent)
    {v v₀ : Space n × ℝ → ℝ} {b t : ℝ} (ht : t < b)
    (hrep : IsWholeSpaceSliceRepresentative v v₀)
    (hpast : ∀ᵐ z ∂volume.restrict (Set.univ ×ˢ Iio b), v z = 0) :
    truncatedGrowthNorm p v₀ 0 t = 0 := by
  apply le_antisymm ?_ bot_le
  unfold truncatedGrowthNorm
  refine iSup_le fun R => ?_
  let D := euclideanBall (n := n) R.val
  obtain ⟨U, hU, hU₀⟩ := hrep.2 R.val R.property t b ht
  have hz : ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo t b), v z = 0 :=
    ae_mono (Measure.restrict_mono (Set.prod_mono (subset_univ D) Ioo_subset_Iio_self) le_rfl) hpast
  have hzero := ae_timeMeasure_iff.mpr (waiting_ae_time D (Ioo t b) hz)
  have hUzero : U = 0 := by
    apply closedTime_path_eq_of_ae_eq ht
    filter_upwards [hU, hzero] with s hUs hzs
    apply Lp.ext
    exact hUs.symm.trans
      (Filter.EventuallyEq.trans hzs (Lp.coeFn_zero ℝ 2 (spatialMeasure D)).symm)
  have hslice := hU₀ (initialTime ht)
  rw [hUzero] at hslice
  have hmass : sliceMass D v₀ t = 0 := by
    unfold sliceMass
    calc
      _ = ∫⁻ x in D, (0 : ℝ≥0∞) := by
        apply lintegral_congr_ae
        exact (hslice.trans (Lp.coeFn_zero ℝ 2 (spatialMeasure D))).mono fun x hx => by
          change v₀ (x, t) = 0 at hx
          simp [hx]
      _ = 0 := lintegral_zero
  rw [show sliceMass (euclideanBall R.val) v₀ t = 0 from hmass, mul_zero]
  exact le_rfl

/-- Every negative time is covered by the zero prehistory or by the grouped
waiting estimates on the same closed-slice representative. -/
theorem exists_waitingGrowth {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (h₂ : 2 < p.val)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) :
    ∃ (ε₀ C : ℝ), 0 < ε₀ ∧ 0 < C ∧
      ∀ (A : StructureOperator n)
        [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
        (v f : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
        (b : ℝ) (ε : ℝ) (hε : 0 < ε),
        (@PParabolic.Coefficient.IsWeakSolutionWith n p A
          (Set.univ : Set (Space n × ℝ)) v G f) →
        (∀ᵐ z ∂(volume.restrict (Set.univ : Set (Space n × ℝ))), 0 ≤ v z) →
        MemLp v ∞ (volume.restrict (Set.univ : Set (Space n × ℝ))) →
        (∀ᵐ z ∂(volume.restrict (Set.univ : Set (Space n × ℝ))), 0 ≤ f z) →
        HasCompactSupport f →
        (∀ᵐ z ∂volume.restrict (Set.univ ×ˢ Iio b), v z = 0 ∧ f z = 0) →
        (∀ (R : ℝ), 0 < R → ∀ i : ℤ, sourceMass (euclideanBall R ×ˢ waitingStrip i) f ≤
          ENNReal.ofReal (ε * R ^ (growthNu n p.val) * dyadicTime i ^ (-(growthDelta p.val)))) →
        ε ≤ ε₀ →
        ∃ v₀ : Space n × ℝ → ℝ, IsWholeSpaceSliceRepresentative v v₀ ∧
          ∀ t : ℝ, t < 0 →
            truncatedGrowthNorm p v₀ 0 t ≤ ENNReal.ofReal (C * ε * (-t) ^ (-(growthDelta p.val))) := by
  obtain ⟨c₀, C₀, Csource, m, K, ε₀, _, hC₀, hCsource, hm, hK, hε₀, hgroup⟩ :=
    exists_waitingGroupedEndpoint hn p h₂ ν Λ ν₁
  let δ := growthDelta p.val
  let q := (2 : ℝ) ^ (m : ℝ)
  let D := K * (2 : ℝ) ^ (-(m : ℝ) * δ) + Csource
  let C := max K (C₀ * D * q ^ δ)
  have hδ : 0 < δ := one_div_pos.mpr (sub_pos.mpr h₂)
  have hq : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hD : 0 ≤ D :=
    add_nonneg (mul_nonneg hK.le (Real.rpow_nonneg (by norm_num) _)) hCsource.le
  refine ⟨ε₀, C, hε₀, hK.trans_le (le_max_left _ _), ?_⟩
  intro A hA v f G b ε hε hv hvnonneg hvbound hf hfcomp hpast hstrip hεle
  obtain ⟨v₀, hrep, j₀, hj₀, hbounds⟩ :=
    @hgroup A hA v f G b ε hε hv hvnonneg hvbound hf hfcomp hpast hstrip hεle
  let j (k : ℕ) := j₀ + (k : ℤ) * (m : ℤ)
  let s (k : ℕ) := dyadicTime (j k)
  have hs (k : ℕ) : 0 < s k := dyadicTime_pos _
  refine ⟨v₀, hrep, ?_⟩
  intro t ht
  by_cases hearly : t < -s 0
  · have hstart : -s 0 < b := by simpa only [s, j, Nat.cast_zero, zero_mul, add_zero] using hj₀
    rw [waiting_growth_eq_zero_before p (hearly.trans hstart) hrep (hpast.mono fun _ hz => hz.1)]
    exact bot_le
  have hscale (k : ℕ) : s k = q * s (k + 1) := by
    simp only [s, q, j, dyadicTime, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    push_cast
    ring
  have hqOne : 1 < q := Real.one_lt_rpow (by norm_num) (by exact_mod_cast hm)
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (s 0 / (-t)) hqOne
  have hfactor (k : ℕ) : s 0 = q ^ k * s k := by
    induction k with
    | zero => rw [pow_zero, one_mul]
    | succ k ih => calc
      s 0 = q ^ k * s k := ih
      _ = q ^ (k + 1) * s (k + 1) := by rw [hscale k, pow_succ, mul_assoc]
  have hupper : t < -s N := by
    have hprod := (div_lt_iff₀ (neg_pos.mpr ht)).mp hN
    rw [hfactor N] at hprod
    have hlt := lt_of_mul_lt_mul_left hprod (pow_nonneg hq.le N)
    simpa only [neg_neg] using neg_lt_neg hlt
  have hcover (N : ℕ) (hN : t < -s N) :
      ∃ k : ℕ, -s k ≤ t ∧ t < -s (k + 1) := by
    induction N with
    | zero => exact (hearly hN).elim
    | succ k ih =>
      by_cases h : t < -s k
      · exact ih h
      · exact ⟨k, le_of_not_gt h, hN⟩
  obtain ⟨k, hlo, hhi⟩ := hcover N hupper
  rcases hlo.eq_or_lt with heq | htlo
  · rw [← heq, neg_neg]
    apply (hbounds k).1.trans
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left K _) hε.le) (Real.rpow_nonneg (hs k).le _))
  · let B := truncatedGrowthNorm p v₀ 0 (-s k) + sourceGrowthNorm p f (-s k) (-s (k + 1))
    have hB : B ≤ ENNReal.ofReal (D * ε * s (k + 1) ^ (-δ)) := by
      simpa only [B, D, δ, s, j, Nat.cast_add, Nat.cast_one] using (hbounds k).2.1
    have hopen : truncatedGrowthNorm p v₀ 0 t ≤ ENNReal.ofReal C₀ * B := by
      simpa only [B, s, j, Nat.cast_add, Nat.cast_one] using (hbounds k).2.2.2.2 t htlo
        (by simpa only [s, j, Nat.cast_add, Nat.cast_one] using hhi)
    have hcomparison : (-t) / q ≤ s (k + 1) := by
      apply (div_le_iff₀ hq).mpr
      rw [mul_comm, ← hscale k]
      simpa only [neg_neg] using neg_le_neg hlo
    have hpow := Real.rpow_le_rpow_of_nonpos (div_pos (neg_pos.mpr ht) hq)
      hcomparison (neg_nonpos.mpr hδ.le)
    rw [Real.div_rpow (neg_nonneg.mpr ht.le) hq.le, Real.rpow_neg hq.le, div_inv_eq_mul] at hpow
    calc
      _ ≤ ENNReal.ofReal C₀ * B := hopen
      _ ≤ ENNReal.ofReal C₀ * ENNReal.ofReal (D * ε * s (k + 1) ^ (-δ)) :=
        mul_le_mul' le_rfl hB
      _ = ENNReal.ofReal (C₀ * (D * ε) * s (k + 1) ^ (-δ)) := by
        rw [← ENNReal.ofReal_mul hC₀.le]
        exact congrArg ENNReal.ofReal (mul_assoc C₀ (D * ε) _).symm
      _ ≤ ENNReal.ofReal (C * ε * (-t) ^ (-δ)) := by
        apply ENNReal.ofReal_le_ofReal
        calc
          _ ≤ C₀ * (D * ε) * ((-t) ^ (-δ) * q ^ δ) :=
            mul_le_mul_of_nonneg_left hpow (mul_nonneg hC₀.le (mul_nonneg hD hε.le))
          _ = (C₀ * D * q ^ δ) * ε * (-t) ^ (-δ) := by ring
          _ ≤ C * ε * (-t) ^ (-δ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right K _) hε.le)
              (Real.rpow_nonneg (neg_nonneg.mpr ht.le) _)

/-- Dividing the waiting-growth bound by the ball volume gives the estimate and
the vanishing spatial averages. -/
theorem exists_waitingBallAverages {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (h₂ : 2 < p.val)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) :
    ∃ (ε₀ C : ℝ), 0 < ε₀ ∧ 0 < C ∧
      ∀ (A : StructureOperator n)
        [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
        (v f : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
        (b : ℝ) (ε : ℝ) (hε : 0 < ε),
        (@PParabolic.Coefficient.IsWeakSolutionWith n p A
          (Set.univ : Set (Space n × ℝ)) v G f) →
        (∀ᵐ z ∂(volume.restrict (Set.univ : Set (Space n × ℝ))), 0 ≤ v z) →
        MemLp v ∞ (volume.restrict (Set.univ : Set (Space n × ℝ))) →
        (∀ᵐ z ∂(volume.restrict (Set.univ : Set (Space n × ℝ))), 0 ≤ f z) →
        HasCompactSupport f →
        (∀ᵐ z ∂volume.restrict (Set.univ ×ˢ Iio b), v z = 0 ∧ f z = 0) →
        (∀ (R : ℝ), 0 < R → ∀ i : ℤ, sourceMass (euclideanBall R ×ˢ waitingStrip i) f ≤
          ENNReal.ofReal (ε * R ^ (growthNu n p.val) * dyadicTime i ^ (-(growthDelta p.val)))) →
        ε ≤ ε₀ →
        ∃ v₀ : Space n × ℝ → ℝ, IsWholeSpaceSliceRepresentative v v₀ ∧
          ∀ t : ℝ, t < 0 →
            (∀ R : ℝ, 0 < R →
              sliceMass (euclideanBall R) v₀ t / volume (euclideanBall (n := n) R) ≤
                ENNReal.ofReal (C * ε * (-t) ^ (-(growthDelta p.val)) *
                  R ^ (p.val / (p.val - 2)))) ∧
            Tendsto (fun R : ℝ =>
              sliceMass (euclideanBall R) v₀ t / volume (euclideanBall (n := n) R))
              (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨ε₀, Cgrowth, hε₀, hCgrowth, hgrowth⟩ := exists_waitingGrowth hn p h₂ ν Λ ν₁
  obtain ⟨hν, hdim⟩ := growthSpatialExponent hn p h₂
  have hexponent : growthNu n p.val - (n : ℝ) = p.val / (p.val - 2) := by
    rw [hν, add_sub_cancel_left]
  have hpower : 0 < p.val / (p.val - 2) := hexponent ▸ sub_pos.mpr hdim
  let V := (volume (euclideanBall (n := n) 1)).toReal
  have hV : 0 < V := ENNReal.toReal_pos
    (Regularity.LocalEnergy.Moser.volume_euclideanBall_pos (by norm_num : (0 : ℝ) < 1)).ne'
    (Regularity.Internal.LocalEnergy.Moser.volume_euclideanBall_lt_top 1).ne
  let C := Cgrowth / V
  refine ⟨ε₀, C, hε₀, div_pos hCgrowth hV, ?_⟩
  intro A hA v f G b ε hε hv hvnonneg hvbound hf hfcomp hpast hstrip hεle
  obtain ⟨v₀, hrep, hbound⟩ :=
    @hgrowth A hA v f G b ε hε hv hvnonneg hvbound hf hfcomp hpast hstrip hεle
  refine ⟨v₀, hrep, ?_⟩
  intro t ht
  have havg (R : ℝ) (hR : 0 < R) :
      sliceMass (euclideanBall R) v₀ t / volume (euclideanBall (n := n) R) ≤
        ENNReal.ofReal (C * ε * (-t) ^ (-(growthDelta p.val)) *
          R ^ (p.val / (p.val - 2))) := by
    have hweighted : ENNReal.ofReal (R ^ (-(growthNu n p.val))) *
        sliceMass (euclideanBall R) v₀ t ≤ truncatedGrowthNorm p v₀ 0 t := by
      unfold truncatedGrowthNorm
      exact le_iSup_of_le ⟨R, hR⟩ le_rfl
    have hmass := growth_mass_le_of_weighted hR (hweighted.trans (hbound t ht))
    rw [mul_comm, ← ENNReal.ofReal_mul
      (mul_nonneg (mul_nonneg hCgrowth.le hε.le) (Real.rpow_nonneg (neg_nonneg.mpr ht.le) _))]
      at hmass
    have hvol : volume (euclideanBall (n := n) R) = ENNReal.ofReal (R ^ n * V) := by
      rw [← growth_ball_volume_scale hR, ENNReal.ofReal_toReal
        (Regularity.Internal.LocalEnergy.Moser.volume_euclideanBall_lt_top R).ne]
    refine (ENNReal.div_le_div_right hmass _).trans_eq ?_
    rw [hvol, ← ENNReal.ofReal_div_of_pos (mul_pos (pow_pos hR n) hV)]
    congr 1
    rw [mul_comm (R ^ n) V, mul_div_mul_comm, ← Real.rpow_sub_natCast hR.ne', hexponent]
    dsimp only [C]
    ring
  refine ⟨havg, ?_⟩
  have hpowlim : Tendsto (fun R : ℝ => R ^ (p.val / (p.val - 2)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [Real.zero_rpow hpower.ne'] using
      (Real.continuousAt_rpow_const 0 (p.val / (p.val - 2))
        (Or.inr hpower.le)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hlim : Tendsto (fun R : ℝ => ENNReal.ofReal
      (C * ε * (-t) ^ (-(growthDelta p.val)) * R ^ (p.val / (p.val - 2))))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero, ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal (hpowlim.const_mul (C * ε * (-t) ^ (-(growthDelta p.val))))
  refine tendsto_const_nhds.squeeze' hlim (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with R hR
  exact havg R hR

/-- Glue bounded-source interior representatives on an exhaustion by open cylinders. -/
private theorem waiting_continuous_representative {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (h₂ : 2 < p.val) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ)
    (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    {v f : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hv : @PParabolic.Coefficient.IsWeakSolutionWith n p A Set.univ v G f)
    {M F : ℝ} (hb : ∀ᵐ z ∂volume, |v z| ≤ M ∧ 0 ≤ f z ∧ f z ≤ F) :
    ∃ V : Space n × ℝ → ℝ, Continuous V ∧ V =ᵐ[volume] v := by
  classical
  let r (k : ℕ) : ℝ := (k : ℝ) + 1
  have hr (k : ℕ) : 0 < r k := by dsimp [r]; positivity
  let Q (k : ℕ) : ReferenceCylinder n :=
    ⟨ReferenceDomain.ofBall (r k) (hr k), -r k, r k, (neg_lt_zero.mpr (hr k)).trans (hr k)⟩
  let U (k : ℕ) := spaceTimeCylinder (euclideanBall (n := n) (r k)) (-r k) (r k)
  have hopen (k : ℕ) : IsOpen (U k) :=
    (Analysis.isOpen_euclideanBall (r k)).prod isOpen_Ioo
  have hlocal (k : ℕ) : ∃ w : Space n × ℝ → ℝ,
      w =ᵐ[volume.restrict (U k)] v ∧ ContinuousOn w (U k) :=
    Internal.degenerateForcedInterior hn p h₂ ν Λ ν₁ A (Q k) (r k) (Q k).bottom_lt_top v G f M F
      (ae_mono Measure.restrict_le_self hb) (hv.restrict (hopen k) (subset_univ _))
  choose w hw hcw using hlocal
  have hcover (z : Space n × ℝ) : ∃ k : ℕ, z ∈ U k := by
    obtain ⟨k, hk⟩ := exists_nat_gt (max (spatialLength z.1) |z.2|)
    have hx := (le_max_left (spatialLength z.1) |z.2|).trans_lt hk
    have ht := (le_max_right (spatialLength z.1) |z.2|).trans_lt hk
    refine ⟨k, ?_⟩
    change spatialLength z.1 < r k ∧ (-r k < z.2 ∧ z.2 < r k)
    exact ⟨hx.trans (lt_add_one _), abs_lt.mp (ht.trans (lt_add_one _))⟩
  have hunion : (⋃ k, U k) = univ := eq_univ_of_forall fun z => mem_iUnion.mpr (hcover z)
  choose idx hidx using hcover
  let V (z : Space n × ℝ) := w (idx z) z
  have hcongr (k : ℕ) : EqOn V (w k) (U k) := by
    intro z hz
    have hi : w (idx z) =ᵐ[volume.restrict (U (idx z) ∩ U k)] v :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left (hw (idx z))
    have hj : w k =ᵐ[volume.restrict (U (idx z) ∩ U k)] v :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (hw k)
    exact Measure.eqOn_open_of_ae_eq (hi.trans hj.symm)
      ((hopen (idx z)).inter (hopen k))
      ((hcw (idx z)).mono inter_subset_left) ((hcw k).mono inter_subset_right) ⟨hidx z, hz⟩
  refine ⟨V, continuous_iff_continuousAt.mpr fun z => ?_, ?_⟩
  · have hmem := (hopen (idx z)).mem_nhds (hidx z)
    exact ((hcw (idx z)).continuousAt hmem).congr
      (Filter.mem_of_superset hmem (fun _ hx => (hcongr (idx z) hx).symm))
  · have hAE : V =ᵐ[volume.restrict (⋃ k, U k)] v := by
      apply (ae_restrict_iUnion_iff U _).mpr
      intro k
      filter_upwards [hw k, ae_restrict_mem (hopen k).measurableSet] with z he hz
      exact (hcongr k hz).trans he
    simpa only [hunion, Measure.restrict_univ] using hAE

/-- Identify the continuous representative at every closed time by evaluating
the same local Hilbert path inside a larger time window. -/
private theorem waiting_continuous_rep_identified {n : ℕ}
    {v w V : Space n × ℝ → ℝ} (hw : IsWholeSpaceSliceRepresentative v w)
    (hV : Continuous V) (hVv : V =ᵐ[volume] v) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ z, |V z| ≤ M) :
    IsWholeSpaceSliceRepresentative v V ∧
      ∀ R : ℝ, 0 < R → ∀ t : ℝ,
        (fun x => V (x,t)) =ᵐ[spatialMeasure (euclideanBall R)] (fun x => w (x,t)) := by
  have hpath (R : ℝ) (hR : 0 < R) (a c : ℝ) (hac : a < c) :
      ∃ U : HPath (euclideanBall R) a c,
        (∀ᵐ t ∂timeMeasure a c, IsIdentifiedSlice v U (Time.toClosed t)) ∧
          ∀ t : ClosedTime a c, IsIdentifiedSlice V U t ∧ IsIdentifiedSlice w U t := by
    let D : Set (Space n) := euclideanBall R
    let b := a - 1
    let T := c + 1
    have hba : b < a := sub_lt_self _ zero_lt_one
    have hcT : c < T := lt_add_one _
    have hbT : b < T := hba.trans (hac.trans hcT)
    obtain ⟨P, hP, hPw⟩ := hw.2 R hR b T hbT
    have hVslice : ∀ᵐ t ∂timeMeasure b T,
        (fun x => V (x,t.val)) =ᵐ[spatialMeasure D] (fun x => v (x,t.val)) :=
      ae_timeMeasure_iff.mpr (waiting_ae_time D (Ioo b T) (ae_mono Measure.restrict_le_self hVv))
    have hshare : ∀ᵐ t ∂timeMeasure b T, IsIdentifiedSlice V P (Time.toClosed t) := by
      filter_upwards [hVslice, hP] with t he ht using he.trans ht
    have hinterior := PParabolic.continuous_representative_eq_hpath_every_slice D
      (Analysis.isOpen_euclideanBall R) (Analysis.isBounded_euclideanBall R) b T hbT V
      hV.continuousOn M hM (fun z _ => hbound z) P hshare
    refine ⟨restrictPath P hba.le hcT.le,
      (quasiMeasurePreserving_timeWindowInclusion hba.le hcT.le).ae hP, ?_⟩
    intro t
    let s : Time b T := ⟨t.val, hba.trans_le t.2.1, t.2.2.trans_lt hcT⟩
    exact ⟨hinterior s, hPw (Time.toClosed s)⟩
  refine ⟨⟨hVv, ?_⟩, ?_⟩
  · intro R hR a c hac
    obtain ⟨U, hU, hclosed⟩ := hpath R hR a c hac
    exact ⟨U, hU, fun t => (hclosed t).1⟩
  · intro R hR t
    have ht : t < t + 1 := lt_add_one t
    obtain ⟨U, _, hclosed⟩ := hpath R hR t (t + 1) ht
    obtain ⟨hVt, hwt⟩ := hclosed (initialTime ht)
    exact hVt.trans hwt.symm

/-- A nonnegative continuous spatial slice with vanishing ball averages is
zero at the center. -/
private theorem waiting_axis_eq_zero {n : ℕ} {V : Space n × ℝ → ℝ} {t : ℝ}
    (hV : Continuous V) (hzero : 0 ≤ V (0,t))
    (hlim : Tendsto (fun R : ℝ =>
      sliceMass (euclideanBall R) V t / volume (euclideanBall (n := n) R))
      (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    V (0,t) = 0 := by
  by_contra hne
  let m := V (0,t) / 2
  have hm : 0 < m := half_pos (lt_of_le_of_ne hzero (Ne.symm hne))
  have hnear : {x : Space n | m < V (x,t)} ∈ 𝓝 (0 : Space n) :=
    (hV.comp (continuous_id.prodMk continuous_const)).continuousAt.eventually
      (Ioi_mem_nhds (half_lt_self (lt_of_le_of_ne hzero (Ne.symm hne))))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnear
  have hlow : ∀ᶠ R in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal m ≤ sliceMass (euclideanBall R) V t / volume (euclideanBall (n := n) R) := by
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr)] with R hR hRr
    have hopen := Analysis.isOpen_euclideanBall (n := n) R
    have hvpos := Regularity.LocalEnergy.Moser.volume_euclideanBall_pos (n := n) hR
    have hvfin := Regularity.Internal.LocalEnergy.Moser.volume_euclideanBall_lt_top (n := n) R
    apply (ENNReal.le_div_iff_mul_le (Or.inl hvpos.ne') (Or.inl hvfin.ne)).mpr
    calc
      _ = ∫⁻ _ : Space n in euclideanBall R, ENNReal.ofReal m := by
        rw [lintegral_const, Measure.restrict_apply_univ]
      _ ≤ _ := ?_
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hopen.measurableSet] with x hx
    apply ENNReal.ofReal_le_ofReal
    have hxr : x ∈ Metric.ball (0 : Space n) r := by
      rw [Metric.mem_ball, dist_zero_right]
      exact (FunctionSpaces.norm_le_spatialLength x).trans_lt
        ((show spatialLength x < R from hx).trans hRr)
    exact (hball hxr).le
  exact (ENNReal.ofReal_pos.mpr hm).not_ge (ge_of_tendsto hlim hlow)

/-- The continuous representative vanishes on the axis at every negative time. -/
theorem exists_waitingAxisVanishing {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (h₂ : 2 < p.val)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) :
    ∃ (ε₀ : ℝ), 0 < ε₀ ∧
      ∀ (A : StructureOperator n)
        [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
        (v f : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
        (b : ℝ) (ε : ℝ) (hε : 0 < ε),
        (@PParabolic.Coefficient.IsWeakSolutionWith n p A
          (Set.univ : Set (Space n × ℝ)) v G f) →
        (∀ᵐ z ∂(volume.restrict (Set.univ : Set (Space n × ℝ))), 0 ≤ v z) →
        MemLp v ∞ (volume.restrict (Set.univ : Set (Space n × ℝ))) →
        (∀ᵐ z ∂(volume.restrict (Set.univ : Set (Space n × ℝ))), 0 ≤ f z) →
        HasCompactSupport f →
        (∀ᵐ z ∂volume.restrict (Set.univ ×ˢ Iio b), v z = 0 ∧ f z = 0) →
        (∀ (R : ℝ), 0 < R → ∀ i : ℤ, sourceMass (euclideanBall R ×ˢ waitingStrip i) f ≤
          ENNReal.ofReal (ε * R ^ (growthNu n p.val) * dyadicTime i ^ (-(growthDelta p.val)))) →
        ε ≤ ε₀ →
        ∃ v₀ : Space n × ℝ → ℝ, IsWholeSpaceSliceRepresentative v v₀ ∧ Continuous v₀ ∧
          ∀ t : ℝ, t < 0 → v₀ (0,t) = 0 := by
  obtain ⟨ε₀, _, hε₀, _, havg⟩ := exists_waitingBallAverages hn p h₂ ν Λ ν₁
  refine ⟨ε₀, hε₀, ?_⟩
  intro A hA v f G b ε hε hv hvnonneg hvbound hf hfcomp hpast hstrip hεle
  obtain ⟨w, hw, hwavg⟩ := @havg A hA v f G b ε hε hv hvnonneg hvbound hf hfcomp hpast hstrip hεle
  have hvLp : MemLp v ∞ volume := by simpa only [Measure.restrict_univ] using hvbound
  have hfLp : MemLp f ∞ volume := by simpa only [Measure.restrict_univ] using hv.1.source_memLp
  let M := lpNorm v ∞ volume
  let F := lpNorm f ∞ volume
  have hb : ∀ᵐ z ∂volume, |v z| ≤ M ∧ 0 ≤ f z ∧ f z ≤ F := by
    filter_upwards [ae_le_lpNorm_exponent_top hvLp, ae_le_lpNorm_exponent_top hfLp,
      (by simpa only [Measure.restrict_univ] using hf : ∀ᵐ z ∂volume, 0 ≤ f z)]
      with z hz hzf hfz
    exact ⟨hz, hfz, (le_abs_self (f z)).trans hzf⟩
  obtain ⟨V, hV, hVv⟩ := waiting_continuous_representative hn p h₂ ν Λ ν₁ A hv hb
  have hVbound : ∀ z, |V z| ≤ M := by
    have hae : (fun z => |V z|) ≤ᵐ[volume.restrict univ] fun _ => M := by
      rw [Measure.restrict_univ]
      filter_upwards [hVv, hb] with z he hz using he ▸ hz.1
    exact fun z => Dirichlet.Internal.Comparison.continuous_ae_order_on_open_spacetime univ
      isOpen_univ _ _ hV.abs.continuousOn continuousOn_const hae z (mem_univ z)
  have hVnonneg : ∀ z, 0 ≤ V z := by
    have hae : (fun _ => 0) ≤ᵐ[volume.restrict univ] V := by
      filter_upwards [ae_mono Measure.restrict_le_self hVv, hvnonneg] with z he hz
      rwa [he]
    exact fun z => Dirichlet.Internal.Comparison.continuous_ae_order_on_open_spacetime univ
      isOpen_univ _ _ continuousOn_const hV.continuousOn hae z (mem_univ z)
  obtain ⟨hrep, hslice⟩ := waiting_continuous_rep_identified hw hV hVv lpNorm_nonneg hVbound
  refine ⟨V, hrep, hV, fun t ht => waiting_axis_eq_zero hV (hVnonneg (0,t)) ?_⟩
  apply (hwavg t ht).2.congr'
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with R hR
  apply congrArg (fun mass => mass / volume (euclideanBall (n := n) R))
  exact lintegral_congr_ae ((hslice R hR t).fun_comp ENNReal.ofReal).symm

/-- In `lem:forced-waiting`, a source ending strictly before zero gives a
homogeneous neighborhood where the negative-time axis values extend to zero. -/
theorem exists_waitingSourceFreeTerminal {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (h₂ : 2 < p.val)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) :
    ∃ (ε₀ : ℝ), 0 < ε₀ ∧
      ∀ (A : StructureOperator n)
        [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
        (v f : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
        (b : ℝ) (ε : ℝ) (hε : 0 < ε),
        (@PParabolic.Coefficient.IsWeakSolutionWith n p A
          (Set.univ : Set (Space n × ℝ)) v G f) →
        (∀ᵐ z ∂(volume.restrict (Set.univ : Set (Space n × ℝ))), 0 ≤ v z) →
        MemLp v ∞ (volume.restrict (Set.univ : Set (Space n × ℝ))) →
        (∀ᵐ z ∂(volume.restrict (Set.univ : Set (Space n × ℝ))), 0 ≤ f z) →
        HasCompactSupport f →
        (∀ᵐ z ∂volume.restrict (Set.univ ×ˢ Iio b), v z = 0 ∧ f z = 0) →
        (∀ (R : ℝ), 0 < R → ∀ i : ℤ, sourceMass (euclideanBall R ×ˢ waitingStrip i) f ≤
          ENNReal.ofReal (ε * R ^ (growthNu n p.val) * dyadicTime i ^ (-(growthDelta p.val)))) →
        ε ≤ ε₀ → (∃ a : ℝ, a < 0 ∧ tsupport f ⊆ Set.univ ×ˢ Iic a) →
        ∃ v₀ : Space n × ℝ → ℝ, IsWholeSpaceSliceRepresentative v v₀ ∧
          Continuous v₀ ∧ v₀ (0,0) = 0 := by
  obtain ⟨ε₀, hε₀, haxis⟩ := exists_waitingAxisVanishing hn p h₂ ν Λ ν₁
  refine ⟨ε₀, hε₀, ?_⟩
  intro A hA v f G b ε hε hv hvnonneg hvbound hf hfcomp hpast hstrip hεle hsource
  obtain ⟨V, hrep, hV, hvanish⟩ :=
    @haxis A hA v f G b ε hε hv hvnonneg hvbound hf hfcomp hpast hstrip hεle
  obtain ⟨a, ha, hsupp⟩ := hsource
  let D := euclideanBall (n := n) 1
  let Q := spaceTimeCylinder D a 1
  have hD : IsOpen D := Analysis.isOpen_euclideanBall 1
  have hQ : IsOpen Q := hD.prod isOpen_Ioo
  have hμ : volume.restrict Q ≤ volume.restrict (Set.univ : Set (Space n × ℝ)) :=
    Measure.restrict_mono (subset_univ Q) le_rfl
  have hres := hv.restrict hQ (subset_univ Q)
  have hhom : PParabolic.Coefficient.IsWeakSolutionWith p A Q v G 0 := by
    refine ⟨⟨hQ, hres.1.localBochnerSobolev, hres.1.coherent, hres.1.integrableTests,
      MemLp.zero⟩, ?_⟩
    intro φ
    rw [hres.2 φ]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hQ.measurableSet] with z hz
    have hfz : f z = 0 := image_eq_zero_of_notMem_tsupport fun hzs =>
      (not_le_of_gt hz.2.1) (hsupp hzs).2
    rw [hfz, Pi.zero_apply]
  obtain ⟨W, hW, hWv⟩ := exists_continuousHomogeneousRepresentative hn p h₂ ν Λ ν₁
    A D hD a 1 (ha.trans zero_lt_one) v G hhom (hvbound.mono_measure hμ)
  have hVv : V =ᵐ[volume.restrict Q] v := ae_mono Measure.restrict_le_self hrep.1
  have hsame : EqOn W V Q :=
    Measure.eqOn_open_of_ae_eq (hWv.trans hVv.symm) hQ hW hV.continuousOn
  have hcenter : (0 : Space n) ∈ D := by
    change spatialLength (0 : Space n) < 1
    simp [Analysis.spatialLength_eq_norm]
  have hzero : (0, 0) ∈ Q := ⟨hcenter, ha, zero_lt_one⟩
  refine ⟨V, hrep, hV, ?_⟩
  rw [← hsame hzero]
  have hcont : ContinuousWithinAt (fun t : ℝ => W (0,t)) (Ioo a 0) 0 :=
    ((hW.continuousAt (hQ.mem_nhds hzero)).comp
      (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  have hclosure : (0 : ℝ) ∈ closure (Ioo a 0) := by
    rw [closure_Ioo ha.ne]
    exact ⟨ha.le, le_rfl⟩
  refine hcont.eq_const_of_mem_closure hclosure fun t ht => ?_
  exact (hsame ⟨hcenter, ht.1, ht.2.trans zero_lt_one⟩).trans (hvanish t ht.2)

/-- The negative-time growth and vanishing conclusions hold on one continuous
representative, with the terminal value supplied when the source ends before zero. -/
theorem exists_forcedWaiting {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (h₂ : 2 < p.val)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) :
    ∃ (ε₀ C : ℝ), 0 < ε₀ ∧ 0 < C ∧
      ∀ (A : StructureOperator n)
        [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
        (v f : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
        (b : ℝ) (ε : ℝ) (hε : 0 < ε),
        (@PParabolic.Coefficient.IsWeakSolutionWith n p A
          (Set.univ : Set (Space n × ℝ)) v G f) →
        (∀ᵐ z ∂(volume.restrict (Set.univ : Set (Space n × ℝ))), 0 ≤ v z) →
        MemLp v ∞ (volume.restrict (Set.univ : Set (Space n × ℝ))) →
        (∀ᵐ z ∂(volume.restrict (Set.univ : Set (Space n × ℝ))), 0 ≤ f z) →
        HasCompactSupport f →
        (∀ᵐ z ∂volume.restrict (Set.univ ×ˢ Iio b), v z = 0 ∧ f z = 0) →
        (∀ (R : ℝ), 0 < R → ∀ i : ℤ, sourceMass (euclideanBall R ×ˢ waitingStrip i) f ≤
          ENNReal.ofReal (ε * R ^ (growthNu n p.val) * dyadicTime i ^ (-(growthDelta p.val)))) →
        ε ≤ ε₀ →
        ∃ v₀ : Space n × ℝ → ℝ, IsWholeSpaceSliceRepresentative v v₀ ∧ Continuous v₀ ∧
          (∀ t : ℝ, t < 0 →
            truncatedGrowthNorm p v₀ 0 t ≤ ENNReal.ofReal (C * ε * (-t) ^ (-(growthDelta p.val)))) ∧
          (∀ t : ℝ, t < 0 → v₀ (0,t) = 0) ∧
          ((∃ a : ℝ, a < 0 ∧ tsupport f ⊆ Set.univ ×ˢ Iic a) → v₀ (0,0) = 0) := by
  obtain ⟨εgrowth, C, hεgrowth, hC, hgrowth⟩ := exists_waitingGrowth hn p h₂ ν Λ ν₁
  obtain ⟨εaxis, hεaxis, haxis⟩ := exists_waitingAxisVanishing hn p h₂ ν Λ ν₁
  obtain ⟨εterminal, hεterminal, hterminal⟩ := exists_waitingSourceFreeTerminal hn p h₂ ν Λ ν₁
  refine ⟨min εgrowth (min εaxis εterminal), C,
    lt_min hεgrowth (lt_min hεaxis hεterminal), hC, ?_⟩
  intro A hA v f G b ε hε hv hvnonneg hvbound hf hfcomp hpast hstrip hεle
  have hεother : ε ≤ min εaxis εterminal := hεle.trans (min_le_right _ _)
  obtain ⟨w, hw, hwgrowth⟩ :=
    @hgrowth A hA v f G b ε hε hv hvnonneg hvbound hf hfcomp hpast hstrip
      (hεle.trans (min_le_left _ _))
  obtain ⟨V, hVrep, hV, hVaxis⟩ :=
    @haxis A hA v f G b ε hε hv hvnonneg hvbound hf hfcomp hpast hstrip
      (hεother.trans (min_le_left _ _))
  refine ⟨V, hVrep, hV, ?_, hVaxis, ?_⟩
  · intro t ht
    have hnorm : truncatedGrowthNorm p V 0 t = truncatedGrowthNorm p w 0 t := by
      unfold truncatedGrowthNorm
      congr 1
      funext R
      have htc : t < t + 1 := lt_add_one t
      obtain ⟨U, hU, hVU⟩ := hVrep.2 R.val R.property t (t + 1) htc
      obtain ⟨W, hW, hwW⟩ := hw.2 R.val R.property t (t + 1) htc
      have hUW : U = W := by
        apply closedTime_path_eq_of_ae_eq htc
        filter_upwards [hU, hW] with s hUs hWs
        exact Lp.ext (hUs.symm.trans hWs)
      subst W
      congr 1
      exact lintegral_congr_ae
        (((hVU (initialTime htc)).trans (hwW (initialTime htc)).symm).fun_comp ENNReal.ofReal)
    exact hnorm.le.trans (hwgrowth t ht)
  · intro hsource
    obtain ⟨W, hWrep, hW, hWzero⟩ :=
      @hterminal A hA v f G b ε hε hv hvnonneg hvbound hf hfcomp hpast hstrip
        (hεother.trans (min_le_right _ _)) hsource
    have hae : V =ᵐ[volume.restrict (Set.univ : Set (Space n × ℝ))] W := by
      rw [Measure.restrict_univ]
      exact hVrep.1.trans hWrep.1.symm
    have hsame : EqOn V W Set.univ :=
      Measure.eqOn_open_of_ae_eq hae isOpen_univ hV.continuousOn hW.continuousOn
    exact (hsame (mem_univ (0, 0))).trans hWzero

end PParabolic.Coefficient.Internal
