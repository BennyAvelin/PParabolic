/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import PParabolic.Regularity.Coefficient.Harnack.Tests
public import PParabolic.Equation.Coefficient.AffineTransport
public import PParabolic.Regularity.Degenerate.Cold.GradientFactors
public import PParabolic.Regularity.Degenerate.Cold.MassAndSlice
public import PParabolic.Regularity.Degenerate.Cold.ParabolicGN
public import PParabolic.Regularity.Degenerate.Cold.TransformedSlices
public import PParabolic.Regularity.Moser.Iteration.HoleFilling
public import PParabolic.Regularity.Degenerate.Cold.LiteralDefinitions
import PParabolic.Regularity.Degenerate.Cold.ReverseHolderNumerics

/-! # Cold-branch moments and mass tests

Tail moments, the weak mass test and time-slice selection.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace PParabolic.Coefficient.Harnack

open FunctionSpaces

open Regularity.Internal.LocalEnergy.Degenerate (coldTail)

/-- The common good times for the positive-parameter cold alternative give
its literal tail bound in `eq:weak-harnack`. -/
theorem cold_tail_of_common_good_times {n : ℕ} {p : Exponent} (σ : Set.Ioi (0 : ℝ))
    {u : Space n × ℝ → ℝ}
    (h : ∀ᵐ t ∂volume.restrict (Ioo 0 ((2 : ℝ)^p.val)),
      ∀ k : ℝ, (8 : ℝ)^(1/(σ : ℝ)) ≤ k →
        volume {x ∈ quantitativePhysicalBall (0 : Space n) 2 | 8*k^(1+(σ : ℝ)) < u (x,t)} ≤
          ENNReal.ofReal (8*k^(-(σ : ℝ))) * volume (quantitativePhysicalBall (0 : Space n) 2)) :
    coldTail p.val σ u := by
  intro k hk
  simpa only [FunctionSpaces.Internal.quantitativePhysicalBall_zero] using
    h.mono (fun _ ht => ht k hk)

/-- Cold signed power, before applying Young to the mixed term.
For a negative exponent this is an upper bound on the principal term. (`eq:weak-harnack`) -/
theorem cold_negative_principal_le {n : ℕ} (p : Exponent) (ν : ℝ)
    (F G D : HilbertVec n) {e v φ : ℝ} (he : e ≤ 0) (hv : 0 < v) (hφ : 0 ≤ φ)
    (hc : ν * ‖G‖^p.val ≤ inner ℝ F G) :
    inner ℝ F ((e * v^(e-1) * φ^p.val) • G + (p.val * v^e * φ^(p.val-1)) • D) ≤
      (e * v^(e-1) * φ^p.val) * (ν * ‖G‖^p.val) +
        (p.val * v^e * φ^(p.val-1)) * inner ℝ F D := by
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  -- The sign of e is the reason the coercivity bound reverses here.
  exact add_le_add_left
    (mul_le_mul_of_nonpos_left hc
      (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg he (Real.rpow_nonneg hv.le _))
        (Real.rpow_nonneg hφ _))) _

/-- The Hölder complement of the negative gradient weight is exactly the
cold moment exponent, which lies below the reverse Hölder ceiling. (`eq:weak-harnack`). -/
theorem cold_factor_exponents (n : ℕ) (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val) :
    let e := p.val/(2*(n : ℝ)*(p.val-1))
    let q := p.val-1+p.val/(2*n)
    0 < e ∧ e < 1 ∧ 1 < q ∧ (1+e)*(p.val-1) = q ∧ q < p.val-1+p.val/n := by
  dsimp only
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hp1 : 0 < p.val - 1 := by linarith
  have hd : 0 < 2 * (n : ℝ) * (p.val - 1) := by positivity
  refine ⟨div_pos p.pos hd, (div_lt_one hd).2 ?_, ?_, ?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_right hnR (show 0 ≤ 2 * (p.val - 1) by positivity)
    nlinarith only [h, hp]
  · have h := div_pos p.pos (show 0 < 2 * (n : ℝ) by positivity)
    linarith only [h, hp]
  · field_simp [hn0.ne', hp1.ne']
  · have h := div_lt_div_of_pos_left p.pos hn0 (show (n : ℝ) < 2 * n by linarith)
    linarith only [h]

/-- The prototype weighted Hölder theorem is field free. Growth converts
its gradient output to the actual flux of the mass test on every subwindow. (`eq:weak-harnack`). -/
private theorem coefficient_mass_flux_bound {n : ℕ} (p : Exponent) (hp : 2 < p.val)
    {ν Λ : ℝ} (A : StructureOperator n) [IsPStructure p ν Λ A]
    {μ : Measure (Space n × ℝ)} (hμ : μ ≤ volume)
    (e : ℝ) (v : Space n × ℝ → ℝ) (G D : Space n × ℝ → HilbertVec n)
    (hG : AEStronglyMeasurable G μ) (hD : AEStronglyMeasurable D μ)
    (hv : ∀ᵐ z ∂μ, 1 ≤ v z)
    (hW : Integrable (fun z => ‖G z‖^p.val * (v z)^(-1-e)) μ)
    (hV : Integrable (fun z => (v z)^((1+e)*(p.val-1))) μ)
    {L : ℝ} (hL : 0 ≤ L) (hDb : ∀ᵐ z ∂μ, ‖D z‖ ≤ L)
    {μ' : Measure (Space n × ℝ)} (hμ' : μ' ≤ μ) :
    let F := fun z => inner ℝ (A z (G z)) (D z)
    Integrable F μ ∧
      |∫ z, F z ∂μ'| ≤ Λ * L *
        (∫ z, ‖G z‖^p.val * (v z)^(-1-e) ∂μ)^((p.val-1)/p.val) *
        (∫ z, (v z)^((1+e)*(p.val-1)) ∂μ)^(1/p.val) := by
  dsimp only
  obtain ⟨hGi, hGb⟩ := Regularity.Internal.LocalEnergy.Degenerate.cold_weighted_gradient_holder
    p hp e v G μ hv hW hV
  let F := fun z => inner ℝ (A z (G z)) (D z)
  let bound := fun z => (Λ * L) * ‖G z‖^(p.val-1)
  have hΛ := IsPStructure.Λ_pos (p := p) (ν := ν) (Λ := Λ) (𝒜 := A)
  have hbound0 : 0 ≤ᵐ[μ] bound := Eventually.of_forall fun z =>
    mul_nonneg (mul_nonneg hΛ.le hL) (Real.rpow_nonneg (norm_nonneg _) _)
  have hbound : ∀ᵐ z ∂μ, ‖F z‖ ≤ bound z := by
    filter_upwards [ae_mono hμ (IsPStructure.growth (p := p) (ν := ν) (Λ := Λ) (𝒜 := A)), hDb]
      with z hg hd
    rw [Real.norm_eq_abs]
    calc
      _ ≤ ‖A z (G z)‖ * ‖D z‖ := abs_real_inner_le_norm _ _
      _ ≤ (Λ * ‖G z‖^(p.val-1)) * L :=
        mul_le_mul (hg _) hd (norm_nonneg _) (mul_nonneg hΛ.le (Real.rpow_nonneg (norm_nonneg _) _))
      _ = bound z := by dsimp only [bound]; ring
  have hboundI : Integrable bound μ := hGi.const_mul _
  have hF : Integrable F μ :=
    hboundI.mono' ((aestronglyMeasurable_flux (p := p) (ν := ν) (Λ := Λ) (A := A) hμ hG).inner hD)
      hbound
  refine ⟨hF, ?_⟩
  calc
    |∫ z, F z ∂μ'| ≤ ∫ z, ‖F z‖ ∂μ' := norm_integral_le_integral_norm F
    _ ≤ ∫ z, bound z ∂μ' :=
      integral_mono_ae (hF.mono_measure hμ').norm (hboundI.mono_measure hμ') (ae_mono hμ' hbound)
    _ ≤ ∫ z, bound z ∂μ := integral_mono_measure hμ' hbound0 hboundI
    _ = (Λ * L) * ∫ z, ‖G z‖^(p.val-1) ∂μ := integral_const_mul _ _
    _ ≤ _ := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hGb (mul_nonneg hΛ.le hL)

/-- A bottom mass of at least 2K, flux error at most K in absolute value, and the weighted mass
inequality imply a later mass of at least K. -/
private theorem mass_lower_of_flux_error {K M₀ M₁ E W₀ W₁ : ℝ}
    (hSeed : 2*K ≤ M₀) (hBottom : M₀ ≤ W₀) (hTop : W₁ ≤ M₁)
    (hFlux : |E| ≤ K) (hWeak : W₀ - E ≤ W₁) : K ≤ M₁ := by
  have hE := (le_abs_self E).trans hFlux
  linarith only [hSeed, hBottom, hTop, hE, hWeak]

/-- For q > 1, invert the Hölder bound to choose a density in (0, 1) with strict room for the slice
selection. -/
private theorem exists_cold_density_fraction {q K C V : ℝ}
    (hq : 1 < q) (hK : 0 < K) (hC : 0 < C) (hV : 0 < V) :
    ∃ δ : ℝ, δ ∈ Ioo 0 1 ∧
      ∀ m : ℝ, 0 ≤ m → K/2 ≤ C^(1/q) * m^(1-1/q) → δ * V < m := by
  have hq0 := zero_lt_one.trans hq
  let α := 1 - 1/q
  have hα : 0 < α := sub_pos.mpr ((div_lt_one hq0).mpr hq)
  have hCq : 0 < C^(1/q) := Real.rpow_pos_of_pos hC _
  let ρ := ((K/2)/C^(1/q))^(1/α)
  have hBase : 0 < (K/2)/C^(1/q) := div_pos (by positivity) hCq
  have hρ : 0 < ρ := Real.rpow_pos_of_pos hBase _
  let δ := min (1/2) (ρ/(2*V))
  refine ⟨δ, ⟨lt_min (by norm_num) (div_pos hρ (by positivity)),
    (min_le_left _ _).trans_lt (by norm_num)⟩, ?_⟩
  intro m hm hHolder
  have hDiv : (K/2)/C^(1/q) ≤ m^α := (div_le_iff₀ hCq).mpr (by
    rw [mul_comm]; exact hHolder)
  have hρm := Real.rpow_le_rpow hBase.le hDiv (one_div_nonneg.mpr hα.le)
  have hInv : α * (1/α) = 1 := by field_simp
  rw [← Real.rpow_mul hm, hInv, Real.rpow_one] at hρm
  have hδV : δ*V ≤ ρ/2 := by
    calc
      _ ≤ (ρ/(2*V))*V := mul_le_mul_of_nonneg_right (min_le_right _ _) hV.le
      _ = _ := by field_simp
  exact (hδV.trans_lt (by linarith only [hρ])).trans_le hρm

/-- Positive excess of the mean slice density gives one time from any
prescribed conull good set. This is the final Fubini step of MassAndSlice. (`eq:weak-harnack`). -/
private theorem exists_good_donor_of_integrated_density {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {m : X → ℝ} {a : ℝ} {P : X → Prop}
    (hm : Integrable m μ) (hP : ∀ᵐ t ∂μ, P t)
    (hMass : a * (μ univ).toReal < ∫ t, m t ∂μ) :
    ∃ t, P t ∧ a < m t := by
  by_contra! h
  have ha : m ≤ᵐ[μ] (fun _ => a) := hP.mono h
  have hle := integral_mono_ae hm (integrable_const a) ha
  have heq : (∫ _ : X, a ∂μ) = a * (μ univ).toReal := by
    simp [Measure.real, smul_eq_mul, mul_comm]
  exact hMass.not_ge (hle.trans_eq heq)

/-- A strict product-density bound for a null-measurable subset of a finite spatial carrier times a
finite measurable time window yields a slice with the strict density bound satisfying all
prescribed almost-everywhere time conditions. -/
private theorem exists_good_donor_of_product_density {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] {B : Set X} {I : Set ℝ} (hB : μ B ≠ (⊤ : ℝ≥0∞))
    (hI : MeasurableSet I) (hIfin : volume I ≠ (⊤ : ℝ≥0∞)) {E : Set (X × ℝ)}
    (hE : NullMeasurableSet E (μ.prod volume)) (hSub : E ⊆ B ×ˢ I)
    {δ : ℝ} (hδ : 0 ≤ δ) {GoodTime : ℝ → Prop}
    (hGood : ∀ᵐ t ∂volume.restrict I, GoodTime t)
    (hMass : δ * (μ B).toReal * (volume I).toReal < ((μ.prod volume) E).toReal) :
    ∃ t ∈ I, GoodTime t ∧ ENNReal.ofReal δ * μ B < μ {x | (x,t) ∈ E} := by
  let m := fun t : ℝ => (μ {x | (x,t) ∈ E}).toReal
  obtain ⟨_, hm, hF⟩ :=
    Regularity.Internal.LocalEnergy.Hot.finite_slice_mass_real_fubini μ E hE B hB
      (hSub.trans (Set.prod_mono subset_rfl (subset_univ I))) I hI hIfin
  have heq : E ∩ (univ ×ˢ I) = E :=
    Set.inter_eq_left.mpr (hSub.trans (Set.prod_mono (subset_univ B) subset_rfl))
  rw [heq] at hF
  let : IsFiniteMeasure (volume.restrict I) := isFiniteMeasure_restrict.mpr hIfin
  have hGood' := hGood.and (ae_restrict_mem (μ := volume) hI)
  obtain ⟨t, ⟨htGood, htI⟩, ht⟩ := exists_good_donor_of_integrated_density
    (volume.restrict I) hm hGood' (a := δ*(μ B).toReal) (by
      rw [Measure.restrict_apply_univ, hF]
      exact hMass)
  have htFin : μ {x | (x,t) ∈ E} ≠ (⊤ : ℝ≥0∞) :=
    ne_top_of_le_ne_top hB (measure_mono (fun x hx => (hSub hx).1))
  refine ⟨t, htI, htGood, ?_⟩
  apply (ENNReal.toReal_lt_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB) htFin).mp
  simpa only [m, ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ] using ht

/-- A sufficient bottom mass gives the later almost-everywhere mass bound and a slice with the
stated superlevel fraction and both one-sided L² traces. -/
private def ColdDonorAt {n : ℕ} (p : Exponent) (K N δ : ℝ)
    (u : Space n × ℝ → ℝ) (bottom : Space n → ℝ) : Prop :=
  2*K ≤ (∫ x in quantitativePhysicalBall (0 : Space n) 1, bottom x) →
  (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
    K ≤ ∫ x in quantitativePhysicalBall (0 : Space n) (5/4), u (x,t)) ∧
  ∃ t ∈ Ioo (0 : ℝ) 1, Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u t ∧
    Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (quantitativePhysicalBall (0 : Space n) (5/4)) u t 1 ∧
    Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (quantitativePhysicalBall (0 : Space n) (5/4)) u t (-1) ∧
    ENNReal.ofReal δ * volume (quantitativePhysicalBall (0 : Space n) (5/4)) ≤
      volume {x ∈ quantitativePhysicalBall (0 : Space n) (5/4) | N < u (x,t)}


/-- The cold-branch data consist of a nonnegative bounded path weak supersolution in the energy
class, with an L² initial datum attained from the right and interior L² slice continuity. -/
private def ColdDataAt {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsEnergyExponent n p)
    (A : StructureOperator n) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (bottom : Space n → ℝ) : Prop :=
  let T := (2 : ℝ)^p.val
  let Q := spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) 8) 0 T
  IsPathWeakSupersolution hn p hp A Q u G ∧
  (∃ M, ∀ᵐ z ∂volume.restrict Q, 0 ≤ u z ∧ u z ≤ M) ∧
  (let μ := spatialMeasure (quantitativePhysicalBall (0 : Space n) (5/4));
    MemLp bottom 2 μ ∧
    Tendsto (fun t => eLpNorm (fun x => u (x,t) - bottom x) 2 μ) (𝓝[Ioo 0 T] 0) (𝓝 0) ∧
    ∀ t ∈ Ioo 0 T, MemLp (fun x => u (x,t)) 2 μ ∧
      Tendsto (fun s => eLpNorm (fun x => u (x,s) - u (x,t)) 2 μ) (𝓝[Ioo 0 T] t) (𝓝 0))

/-- Restrict the common good-time set for the raw coefficient energy pair to the time window for
slice selection. -/
theorem cold_ae_value_good_times {n : ℕ} {p : Exponent} {U : Set (Space n × ℝ)}
    {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hu : Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G)
    (hQ : spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) 8) 0 1 ⊆ U) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u t :=
  Regularity.Internal.LocalEnergy.Hot.raw_ae_isLebesgueTime p hu hQ

/-- Convert a genuine interior strong trace to either of the source's
one-sided averaged L² witnesses. (`eq:weak-harnack`). -/
theorem l2LebesgueSlice_of_interior_continuity {n : ℕ} {D : Set (Space n)}
    {u : Space n × ℝ → ℝ} {a c t : ℝ} (ht : t ∈ Ioo a c)
    (hmem : MemLp (fun x => u (x,t)) 2 (spatialMeasure D))
    (hcont : Tendsto (fun r => eLpNorm (fun x => u (x,r) - u (x,t)) 2 (spatialMeasure D))
      (𝓝[Ioo a c] t) (𝓝 0)) (direction : ℝ) :
    Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice D u t direction := by
  have hid : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hshift : Tendsto (fun r => t + direction*r) (𝓝[>] 0) (𝓝 t) := by
    simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (tendsto_const_nhds.mul hid)
  have hWithin : Tendsto (fun r => t + direction*r) (𝓝[>] 0) (𝓝[Ioo a c] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨hshift, hshift.eventually (isOpen_Ioo.mem_nhds ht)⟩
  exact ⟨hmem, Regularity.Internal.LocalEnergy.Hot.right_average_of_strong_trace
    _ (hcont.comp hWithin)⟩

/-- Product Hölder transfers the cold-branch mass and moment bounds to an
actual superlevel fraction in `eq:weak-harnack`. -/
private theorem superlevel_measure_of_mass_moment {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {u : X → ℝ} {K N C q : ℝ} (hq : 1 < q)
    (hu : MemLp u (ENNReal.ofReal q) μ) (hu0 : ∀ᵐ z ∂μ, 0 ≤ u z)
    (hN0 : 0 ≤ N) (hMass : K ≤ ∫ z, u z ∂μ) (hN : N * (μ univ).toReal = K/2)
    (hMoment : (∫ z, (u z)^q ∂μ) ≤ C) :
    K/2 ≤ C^(1/q) * (μ {z | N < u z}).toReal^(1-1/q) := by
  let E := {z | N < u z}
  let μE := μ.restrict E
  let r := 1/(1-1/q)
  let : IsFiniteMeasure μE := isFiniteMeasure_restrict.mpr (measure_ne_top μ E)
  have hE : NullMeasurableSet E μ :=
    hu.aestronglyMeasurable.aemeasurable.nullMeasurableSet_preimage measurableSet_Ioi
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hinv : 0 < 1 / q := one_div_pos.mpr hq0
  have hinv₁ : 1 / q < 1 := (div_lt_one hq0).mpr hq
  have hconj : q.HolderConjugate r := by
    simpa only [r, one_div, inv_inv] using Real.HolderConjugate.inv_one_sub_inv hinv hinv₁
  have hInt : Integrable u μ := hu.integrable (ENNReal.one_le_ofReal.mpr hq.le)
  have hIE : Integrable (E.indicator u) μ :=
    hInt.indicator₀ hE
  have hLe : (∫ z, u z ∂μ) ≤ ∫ z, N + E.indicator u z ∂μ := by
    apply integral_mono_ae hInt ((integrable_const N).add hIE)
    filter_upwards with z
    by_cases hz : N < u z
    · simp [E, hz, hN0]
    · simpa [E, hz] using le_of_not_gt hz
  have hm := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μE) hconj
    (ae_mono Measure.restrict_le_self hu0) (Eventually.of_forall fun _ => zero_le_one)
    (hu.mono_measure Measure.restrict_le_self) (memLp_const (1 : ℝ))
  have hPower : Integrable (fun z => (u z)^q) μ := by
    have hi := hu.norm_rpow ((ENNReal.ofReal_pos.mpr hq0).ne') ENNReal.ofReal_ne_top
    have hi' := memLp_one_iff_integrable.mp (by simpa only [ENNReal.toReal_ofReal hq0.le] using hi)
    apply hi'.congr
    filter_upwards [hu0] with z hz
    rw [Real.norm_of_nonneg hz]
  have hPowerNonneg : 0 ≤ᵐ[μ] (fun z => (u z)^q) :=
    hu0.mono fun _ hz => Real.rpow_nonneg hz _
  have hPowE : (∫ z, (u z)^q ∂μE) ≤ C :=
    (integral_mono_measure Measure.restrict_le_self hPowerNonneg hPower).trans hMoment
  have hPow0 : 0 ≤ ∫ z, (u z)^q ∂μE :=
    integral_nonneg_of_ae (ae_mono Measure.restrict_le_self hPowerNonneg)
  have hInv : 1/r = 1-1/q := by
    dsimp only [r]
    rw [one_div_div, div_one]
  simp only [mul_one, Real.one_rpow, integral_const, Measure.real, smul_eq_mul, hInv] at hm
  rw [show μE univ = μ E from Measure.restrict_apply_univ E] at hm
  rw [integral_add (integrable_const N) hIE, integral_const, Measure.real, smul_eq_mul,
    mul_comm (μ univ).toReal N, hN, integral_indicator₀ hE] at hLe
  have hh : K/2 ≤ ∫ z, u z ∂μE := by linarith only [hMass, hLe]
  exact hh.trans (hm.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow hPow0 hPowE hinv.le) (Real.rpow_nonneg ENNReal.toReal_nonneg _)))

/-- The uniform cold moment and lower mass yield a time slice on both admissible
one-sided L² traces. -/
private theorem exists_cold_donor_of_mass_moment {n : ℕ} (p : Exponent) {K C q : ℝ}
    (hK : 0 < K) (hC : 0 < C) (hq : 1 < q) :
    let D := quantitativePhysicalBall (0 : Space n) (5/4)
    let N := K / (2 * (volume D).toReal)
    let Q := spaceTimeCylinder D 0 1
    ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ {hn : 2 ≤ n} {hp : IsEnergyExponent n p}
      {A : StructureOperator n} {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
      {bottom : Space n → ℝ},
      ColdDataAt hn p hp A u G bottom →
      MemLp u (ENNReal.ofReal q) (volume.restrict Q) →
      (∫ z in Q, (u z)^q) ≤ C →
      (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), K ≤ ∫ x in D, u (x,t)) →
      ∃ t ∈ Ioo (0 : ℝ) 1, Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u t ∧
        Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice D u t 1 ∧ Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice D u t (-1) ∧
        ENNReal.ofReal δ * volume D ≤ volume {x ∈ D | N < u (x,t)} := by
  intro D N Q
  let I := Ioo (0 : ℝ) 1
  let μ := volume.restrict Q
  have hDb := FunctionSpaces.Internal.isBounded_quantitativePhysicalBall (0 : Space n) (5/4)
  have hDfin : volume D ≠ ⊤ := hDb.measure_lt_top.ne
  have hDo := FunctionSpaces.Internal.isOpen_quantitativePhysicalBall (0 : Space n) (5/4)
  have hDpos : 0 < volume D := by
    simpa only [D, FunctionSpaces.Internal.quantitativePhysicalBall_zero] using
      Regularity.LocalEnergy.Moser.volume_euclideanBall_pos (n := n) (by norm_num : (0 : ℝ) < 5/4)
  have hDV := ENNReal.toReal_pos hDpos.ne' hDfin
  have hN0 : 0 ≤ N := by dsimp only [N]; positivity
  obtain ⟨δ, hδ, hselect⟩ := exists_cold_density_fraction hq hK hC hDV
  refine ⟨δ, hδ, ?_⟩
  intro hn hp A u G bottom hu huLp hmoment hmass
  have hTop : (1 : ℝ) < (2 : ℝ)^p.val := by
    simpa only [Real.one_rpow] using
      Real.rpow_lt_rpow zero_le_one (by norm_num : (1 : ℝ) < 2) p.pos
  have hsub : Q ⊆ spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) 8) 0 ((2 : ℝ)^p.val) :=
    Set.prod_mono (fun _ hx => (show _ < (5/4 : ℝ) from hx).trans (by norm_num))
      (Ioo_subset_Ioo_right hTop.le)
  obtain ⟨M, hM⟩ := hu.2.1
  have hnon : ∀ᵐ z ∂μ, 0 ≤ u z :=
    hM.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl)) |>.mono fun _ hz => hz.1
  have hQm : MeasurableSet Q := hDo.measurableSet.prod measurableSet_Ioo
  have hμ : μ = (volume.restrict D).prod (volume.restrict I) :=
    (Measure.prod_restrict D I).symm
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (hDb.prod (Metric.isBounded_Ioo _ _)).measure_lt_top.ne
  have hI : volume I = 1 := by simp [I, Real.volume_Ioo]
  have hV : μ univ = volume D := by
    rw [hμ, ← univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ, Measure.restrict_apply_univ,
      hI, mul_one]
  have hint : Integrable u μ := huLp.integrable (ENNReal.one_le_ofReal.mpr hq.le)
  have hmass' : K ≤ ∫ z, u z ∂μ := by
    have hint' := hμ ▸ hint
    rw [hμ, integral_prod_symm u hint']
    simpa only [integral_const, Measure.real, Measure.restrict_apply_univ, hI, ENNReal.toReal_one, one_smul] using
      (integral_mono_ae (integrable_const K) hint'.integral_prod_right hmass)
  have hN : N * (μ univ).toReal = K/2 := by rw [hV]; dsimp only [N]; field_simp
  have hH := superlevel_measure_of_mass_moment μ hq huLp hnon hN0 hmass' hN hmoment
  let E := Q ∩ {z | N < u z}
  have hEm : NullMeasurableSet E volume :=
    by
      change NullMeasurableSet (Q ∩ {z | N < u z}) volume
      rw [inter_comm]
      exact (nullMeasurableSet_restrict hQm.nullMeasurableSet).mp
        (huLp.aemeasurable.nullMeasurableSet_preimage measurableSet_Ioi)
  have hMeasure : μ {z | N < u z} = volume E := by
    rw [Measure.restrict_apply' hQm, inter_comm]
  rw [hMeasure] at hH
  have hlower := hselect ((volume E).toReal) ENNReal.toReal_nonneg hH
  obtain ⟨t, ht, hgood, hd⟩ := exists_good_donor_of_product_density volume (I := I) hDfin measurableSet_Ioo
    measure_Ioo_lt_top.ne (by simpa only [← Measure.volume_eq_prod] using hEm)
    (show E ⊆ D ×ˢ I from inter_subset_left) hδ.1.le (cold_ae_value_good_times hu.1.1.1.rawEnergy
      (Set.prod_mono subset_rfl (Ioo_subset_Ioo_right hTop.le)))
    (by simpa only [hI, ENNReal.toReal_one, mul_one, ← Measure.volume_eq_prod] using hlower)
  have htT : t ∈ Ioo 0 ((2 : ℝ)^p.val) := ⟨ht.1, ht.2.trans hTop⟩
  obtain ⟨htLp, htCont⟩ := hu.2.2.2.2 t htT
  refine ⟨t, ht, hgood, l2LebesgueSlice_of_interior_continuity htT htLp htCont 1,
    l2LebesgueSlice_of_interior_continuity htT htLp htCont (-1), ?_⟩
  exact hd.le.trans (measure_mono fun _ hx => ⟨hx.1.1, hx.2⟩)

/-- The layer-cake estimate of the cold alternative in `eq:weak-harnack`
uses only the nonnegative raw slices and the cold tail. -/
theorem exists_cold_tail_moment_bound (n : ℕ) (p : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : Space n × ℝ → ℝ,
      let T := (2 : ℝ)^p
      let D := euclideanBall (n := n) 2
      (∀ᵐ t ∂volume.restrict (Ioo 0 T),
        AEStronglyMeasurable (fun x => u (x,t)) (volume.restrict D) ∧
        ∀ᵐ x ∂volume.restrict D, 0 ≤ u (x,t)) →
      coldTail p σ u →
      ∀ᵐ t ∂volume.restrict (Ioo 0 T),
        (∀ l : ℝ, 1 + 8 * (8 ^ (1 / σ)) ^ (1+σ) ≤ l →
          volume {x ∈ D | l < u (x,t)+1} ≤
            ENNReal.ofReal (C * l ^ (-σ/(1+σ))) * volume D) ∧
        IntegrableOn (fun x => (u (x,t)+1)^(σ/(2+2*σ))) D ∧
        (∫⁻ x in D, ENNReal.ofReal ((u (x,t)+1)^(σ/(2+2*σ)))) =
          (∫⁻ l in Ioi (0 : ℝ), ENNReal.ofReal ((σ/(2+2*σ))*l^(σ/(2+2*σ)-1)) *
            volume {x ∈ D | l < u (x,t)+1}) ∧
        (∫ x in D, (u (x,t)+1)^(σ/(2+2*σ))) ≤ C :=
  Regularity.Internal.LocalEnergy.Degenerate.cold_tail_small_moment n p σ hσ

open Equation.LocalEnergy.Weak (cylinderMeasure testTimeDerivative testSpatialGradient)
open Equation.Internal.LocalEnergy.Weak.Trace (productTest contDiff_productTest
  hasCompactSupport_productTest tsupport_productTest productTest_timeDerivative
  productTest_spatialGradient)

/-- The tensor test underlying the cold mass bound for `eq:weak-harnack`.
It uses the original coefficient flux on the complete open time window. -/
theorem Internal.cold_mass_distribution {n : ℕ} {p : Exponent} {A : StructureOperator n}
    {D : Set (Space n)} {s t : ℝ} {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hu : IsWeakSupersolutionWith p A (spaceTimeCylinder D s t) u G)
    {η : Space n → ℝ} (hη : ContDiff ℝ ∞ η) (hcη : HasCompactSupport η) (hsη : tsupport η ⊆ D)
    (hη0 : ∀ x, 0 ≤ η x) (hDb : Bornology.IsBounded D)
    (hU : IntegrableOn (fun z => u z * η z.1) (spaceTimeCylinder D s t))
    (hF : IntegrableOn (fun z => inner ℝ (A z (G z)) (smoothSpatialGradient η z.1))
      (spaceTimeCylinder D s t)) :
    let M := fun a => ∫ x in D, u (x,a) * η x
    let F := fun a => ∫ x in D, inner ℝ (A (x,a) (G (x,a))) (smoothSpatialGradient η x)
    ∀ {θ : ℝ → ℝ}, ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ Ioo s t →
      (∀ a, 0 ≤ θ a) →
      (∫ a in Ioo s t, M a * deriv θ a) ≤ ∫ a in Ioo s t, F a * θ a := by
  intro M F θ hθ hcθ hsθ hθ0
  let ψ : Analysis.smoothTestSubmodule (spaceTimeCylinder D s t) :=
    ⟨productTest η θ, contDiff_productTest hη hθ, hasCompactSupport_productTest hcη hcθ,
      fun z hz => ⟨hsη (tsupport_productTest hz).1, hsθ (tsupport_productTest hz).2⟩⟩
  let U := fun z : Space n × ℝ => u z * η z.1
  let B := fun z : Space n × ℝ => inner ℝ (A z (G z)) (smoothSpatialGradient η z.1)
  let μ := cylinderMeasure D s t
  have hμ : μ = volume.restrict (spaceTimeCylinder D s t) := Measure.prod_restrict D (Ioo s t)
  have hU' : Integrable U μ := hμ ▸ hU
  have hF' : Integrable B μ := hμ ▸ hF
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  have hθb : MemLp (fun z : Space n × ℝ => θ z.2) ⊤ μ :=
    ((hθ.continuous.memLp_of_hasCompactSupport hcθ : MemLp θ ⊤ (volume.restrict (Ioo s t)))).comp_snd _
  have hdb : MemLp (fun z : Space n × ℝ => deriv θ z.2) ⊤ μ :=
    (((hθ.continuous_deriv (by simp)).memLp_of_hasCompactSupport hcθ.deriv :
      MemLp (deriv θ) ⊤ (volume.restrict (Ioo s t)))).comp_snd _
  have hT : Integrable (fun z => U z * deriv θ z.2) μ := hU'.mul_of_top_left hdb
  have hS : Integrable (fun z => B z * θ z.2) μ := hF'.mul_of_top_left hθb
  have h := hu.2 ψ (fun z => mul_nonneg (hη0 _) (hθ0 _))
  simp only [Pi.zero_apply, zero_mul, integral_zero] at h
  rw [← hμ] at h
  have hEq : weakIntegrand A u G ψ = (fun z => B z * θ z.2 - U z * deriv θ z.2) := by
    funext z
    dsimp only [weakIntegrand, ψ, U, B]
    rw [productTest_timeDerivative hη hθ, productTest_spatialGradient hη hθ, real_inner_smul_right]
    ring
  rw [hEq, integral_sub hS hT] at h
  have hFubini (Z : Space n × ℝ → ℝ) (g : ℝ → ℝ)
      (hi : Integrable (fun z => Z z * g z.2) μ) :
      (∫ z, Z z * g z.2 ∂μ) = ∫ a in Ioo s t, (∫ x in D, Z (x,a)) * g a := by
    change (∫ z, Z z * g z.2 ∂(volume.restrict D).prod (volume.restrict (Ioo s t))) = _
    rw [integral_prod_symm _ hi]
    simp_rw [integral_mul_const]
  rw [hFubini B θ hS, hFubini U (deriv θ) hT] at h
  exact sub_nonneg.mp h

/-- An endpoint strong scalar trace supplies the averaged trace required
by the cold mass tests of `eq:weak-harnack`. -/
private theorem tendsto_mean_abs_of_tendsto {f : ℝ → ℝ} {L : ℝ}
    (h : Tendsto f (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun ε : ℝ => ENNReal.ofReal ε⁻¹ *
      ∫⁻ a in Ioo (0 : ℝ) ε, ENNReal.ofReal |f a - L|)
      (𝓝[>] 0) (𝓝 0) := by
  have h0 : Tendsto (fun a => ENNReal.ofReal |f a - L|) (𝓝[>] 0) (𝓝 0) := by
    simpa only [sub_self, abs_zero, ENNReal.ofReal_zero, Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (continuous_abs.continuousAt.tendsto.comp (h.sub_const L))
  exact Regularity.Internal.LocalEnergy.Hot.right_average_of_strong_trace _ h0

open Equation.Internal.LocalEnergy.Weak (cappedEnergyTimeWindow
  cappedEnergyTimeWindow_contDiff cappedEnergyTimeWindow_admissible)

/-- The weak scalar mass inequality of `eq:weak-harnack` retains the literal
integrated flux at the two prescribed strong endpoints. -/
private theorem mass_endpoint_of_distribution {s t : ℝ} (hst : s < t)
    {M F : ℝ → ℝ} {M₀ M₁ : ℝ}
    (hM : IntegrableOn M (Ioo s t)) (hF : IntegrableOn F (Ioo s t))
    (hBottom : Tendsto (fun ε : ℝ => M (s + ε)) (𝓝[>] 0) (𝓝 M₀))
    (hTop : Tendsto (fun ε : ℝ => M (t - ε)) (𝓝[>] 0) (𝓝 M₁))
    (hSign : ∀ {θ : ℝ → ℝ}, ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ Ioo s t →
      (∀ a, 0 ≤ θ a) →
      (∫ a in Ioo s t, M a * deriv θ a) ≤ ∫ a in Ioo s t, F a * θ a) :
    M₀ - (∫ a in Ioo s t, F a) ≤ M₁ := by
  let P := fun u => ∫ a in s..u, F a
  let W := fun u => -M u - P u
  have hFi := (intervalIntegrable_iff_integrableOn_Ioo_of_le hst.le).mpr hF
  have hPc : ContinuousOn P (Icc s t) := by
    simpa only [uIcc_of_le hst.le] using intervalIntegral.continuousOn_primitive_interval' hFi left_mem_uIcc
  have hPi : IntegrableOn P (Ioo s t) := hPc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hWi : IntegrableOn W (Ioo s t) := hM.neg.sub hPi
  have he : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ≤ t - s :=
    he.eventually (Iic_mem_nhds (sub_pos.mpr hst))
  have hR : Tendsto (fun ε : ℝ => s + ε) (𝓝[>] 0) (𝓝[Icc s t] s) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using tendsto_const_nhds.add he, ?_⟩
    filter_upwards [self_mem_nhdsWithin, hsmall] with ε hε hle
    exact ⟨le_add_of_nonneg_right hε.le, by linarith⟩
  have hL : Tendsto (fun ε : ℝ => t - ε) (𝓝[>] 0) (𝓝[Icc s t] t) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using tendsto_const_nhds.sub he, ?_⟩
    filter_upwards [self_mem_nhdsWithin, hsmall] with ε hε hle
    exact ⟨by linarith, sub_le_self _ hε.le⟩
  have hPR := (hPc s (left_mem_Icc.mpr hst.le)).tendsto.comp hR
  have hPL := (hPc t (right_mem_Icc.mpr hst.le)).tendsto.comp hL
  have hP₀ : P s = 0 := intervalIntegral.integral_same
  have hW := Regularity.Internal.LocalEnergy.Degenerate.endpoint_comparison_of_interior_windows
    (E := 0) hst W hWi (tendsto_mean_abs_of_tendsto (hBottom.neg.sub hPR))
    (tendsto_mean_abs_of_tendsto (hTop.neg.sub hPL)) ?_
  · have hP₁ : P t = ∫ a in Ioo s t, F a := by
      change (∫ a in s..t, F a) = _
      rw [intervalIntegral.integral_of_le hst.le, integral_Ioc_eq_integral_Ioo]
    rw [hP₀, hP₁] at hW
    linarith only [hW]
  · intro ε hε hfit
    let θ := cappedEnergyTimeWindow s (t - 2*ε) ε
    have hθ : ContDiff ℝ ∞ θ := cappedEnergyTimeWindow_contDiff _ _ _
    obtain ⟨_, hcθ, hsθ, hθb⟩ := cappedEnergyTimeWindow_admissible hε
      (show s+ε ≤ t-2*ε by linarith) (show t-2*ε+ε < t by linarith)
    have h := hSign hθ hcθ hsθ (fun u => (hθb u).1)
    have hp := Regularity.Internal.LocalEnergy.Power.integral_primitive_mul_deriv hst hF hθ hsθ
    have hdθ : MemLp (deriv θ) ⊤ (volume.restrict (Ioo s t)) :=
      (hθ.continuous_deriv (by simp)).memLp_of_hasCompactSupport hcθ.deriv
    have hI : (∫ u in Ioo s t, W u * deriv θ u) =
        -(∫ u in Ioo s t, M u * deriv θ u) - (∫ u in Ioo s t, P u * deriv θ u) := by
      have hMi : IntegrableOn (fun u => M u * deriv θ u) (Ioo s t) := hM.mul_of_top_left hdθ
      have hPi' : IntegrableOn (fun u => P u * deriv θ u) (Ioo s t) := hPi.mul_of_top_left hdθ
      simp only [W, sub_mul, neg_mul]
      exact (integral_sub (f := fun u => -(M u * deriv θ u))
        (g := fun u => P u * deriv θ u) hMi.neg hPi').trans (by rw [integral_neg])
    rw [add_zero, hI, hp]
    linarith only [h]

/-- Pair a strong L² slice with the fixed spatial cutoff of `eq:weak-harnack`. -/
private theorem tendsto_cutoff_mass {X Y : Type*} [MeasurableSpace X] {μ : Measure X}
    {l : Filter Y} {η b : X → ℝ} {U : Y → X → ℝ}
    (hη : MemLp η 2 μ) (hb : MemLp b 2 μ) (hU : ∀ᶠ t in l, MemLp (U t) 2 μ)
    (htrace : Tendsto (fun t => eLpNorm (fun x => U t x - b x) 2 μ) l (𝓝 0)) :
    Tendsto (fun t => ∫ x, U t x * η x ∂μ) l (𝓝 (∫ x, b x * η x ∂μ)) := by
  let p : Exponent := ⟨2, by norm_num⟩
  have hp : p.q = 2 := by norm_num [p, Exponent.q]
  have hp' : p.dual.q = 2 := by norm_num [p, Exponent.dual_q, Exponent.dual_val, Exponent.conjugate]
  simpa only [mul_comm] using
    Regularity.Internal.LocalEnergy.Weak.Raw.tendsto_integral_mul_fixed_eventually p
      (hp'.symm ▸ hη) (hp.symm ▸ hb) (hp.symm ▸ hU) (hp.symm ▸ htrace)

/-- The weak sign in the bounded cold branch carries the bottom mass to
each interior time, with the original flux integral as the error term
in `eq:weak-harnack`. -/
private theorem cold_cutoff_mass_lower {n : ℕ} {hn : 2 ≤ n} {p : Exponent} {hp : IsEnergyExponent n p}
    {A : StructureOperator n} {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    {bottom : Space n → ℝ} (hu : ColdDataAt hn p hp A u G bottom)
    {η : Space n → ℝ} (hη : ContDiff ℝ ∞ η) (hcη : HasCompactSupport η)
    (hsη : tsupport η ⊆ quantitativePhysicalBall (0 : Space n) (5/4)) (hηb : ∀ x, 0 ≤ η x ∧ η x ≤ 1) :
    let D := quantitativePhysicalBall (0 : Space n) (5/4)
    let F := fun z : Space n × ℝ => inner ℝ (A z (G z)) (smoothSpatialGradient η z.1)
    IntegrableOn F (spaceTimeCylinder D 0 1) →
    ∀ t ∈ Ioo (0 : ℝ) 1,
      (∫ x in D, bottom x * η x) - (∫ z in spaceTimeCylinder D 0 t, F z) ≤
        ∫ x in D, u (x,t) * η x := by
  intro D F hFlux t ht
  let T := (2 : ℝ)^p.val
  let Q := spaceTimeCylinder D 0 t
  let μx := spatialMeasure D
  let M := fun a => ∫ x in D, u (x,a) * η x
  let f := fun a => ∫ x in D, F (x,a)
  have ho : IsOpen D := FunctionSpaces.Internal.isOpen_quantitativePhysicalBall _ _
  have hb : Bornology.IsBounded D := FunctionSpaces.Internal.isBounded_quantitativePhysicalBall _ _
  have hTop : 1 < T := by
    simpa only [T, Real.one_rpow] using
      Real.rpow_lt_rpow zero_le_one (by norm_num : (1 : ℝ) < 2) p.pos
  have htT : t ∈ Ioo 0 T := ⟨ht.1, ht.2.trans hTop⟩
  have hsub : Q ⊆ spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) 8) 0 T :=
    Set.prod_mono (fun _ hx => (show _ < (5/4 : ℝ) from hx).trans (by norm_num))
      (Ioo_subset_Ioo_right htT.2.le)
  have hWeak := hu.1.1.restrict (ho.prod isOpen_Ioo) hsub
  have hF : IntegrableOn F Q := hFlux.mono_set
    (Set.prod_mono subset_rfl (Ioo_subset_Ioo_right ht.2.le))
  have hU : IntegrableOn (fun z => u z * η z.1) Q := by
    let : IsFiniteMeasure (volume.restrict Q) :=
      isFiniteMeasure_restrict.mpr (hb.prod (Metric.isBounded_Ioo _ _)).measure_lt_top.ne
    obtain ⟨M, hM⟩ := hu.2.1
    apply (integrable_const (μ := volume.restrict Q) |M|).mono'
      (hWeak.1.rawEnergy.1.mul (hη.continuous.comp continuous_fst).aestronglyMeasurable)
    filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) hM] with z hz
    change |u z * η z.1| ≤ |M|
    rw [abs_of_nonneg (mul_nonneg hz.1 (hηb z.1).1)]
    exact (mul_le_of_le_one_right hz.1 (hηb z.1).2).trans (hz.2.trans (le_abs_self _))
  have hμ : cylinderMeasure D 0 t = volume.restrict Q := Measure.prod_restrict D (Ioo 0 t)
  have hU' : Integrable (fun z => u z * η z.1) (cylinderMeasure D 0 t) := hμ ▸ hU
  have hF' : Integrable F (cylinderMeasure D 0 t) := hμ ▸ hF
  let : IsFiniteMeasure μx := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hη₂ : MemLp η 2 μx :=
    (hη.continuous.memLp_of_hasCompactSupport hcη : MemLp η ⊤ μx).mono_exponent le_top
  obtain ⟨hBottom, hTrace₀, hS⟩ := hu.2.2
  have hMem (a : ℝ) : ∀ᶠ b in 𝓝[Ioo 0 T] a, MemLp (fun x => u (x,b)) 2 μx := by
    filter_upwards [self_mem_nhdsWithin] with b hb
    exact (hS b hb).1
  have hM₀ := tendsto_cutoff_mass (μ := μx) hη₂ hBottom (hMem 0) hTrace₀
  obtain ⟨hL₂, hTrace₁⟩ := hS t htT
  have hM₁ := tendsto_cutoff_mass (μ := μx) hη₂ hL₂ (hMem t) hTrace₁
  have he : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have he₀ : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝[Ioo 0 T] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨he, ?_⟩
    filter_upwards [self_mem_nhdsWithin, he.eventually (Iio_mem_nhds (htT.1.trans htT.2))]
      with ε hε hεT
    exact ⟨hε, hεT⟩
  have heSub : Tendsto (fun ε : ℝ => t-ε) (𝓝[>] 0) (𝓝 t) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub he
  have he₁ : Tendsto (fun ε : ℝ => t-ε) (𝓝[>] 0) (𝓝[Ioo 0 T] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨heSub, heSub.eventually (isOpen_Ioo.mem_nhds htT)⟩
  have h := mass_endpoint_of_distribution (M := M) (F := f) ht.1
    hU'.integral_prod_right hF'.integral_prod_right
    (by simpa only [zero_add, Function.comp_def, M] using hM₀.comp he₀) (hM₁.comp he₁)
    (fun {θ} hθ hcθ hsθ hθ0 => Internal.cold_mass_distribution hWeak hη hcη hsη
      (fun x => (hηb x).1) hb hU hF (θ := θ) hθ hcθ hsθ hθ0)
  change (∫ x in D, bottom x * η x) - (∫ z, F z ∂volume.restrict Q) ≤ _
  rw [← hμ]
  change (∫ x in D, bottom x * η x) - (∫ z, F z ∂(volume.restrict D).prod (volume.restrict (Ioo 0 t))) ≤ _
  rw [integral_prod_symm _ hF']
  exact h

open Equation.LocalEnergy.Weak (HasEnergyOn)
open Equation.Internal.LocalEnergy.Weak.Renormalized (nonlinearGradient)

/-- For a fixed spatial cutoff the compact nonlinear tests of
`eq:weak-harnack` give the primitive increment between admissible endpoints
inside the energy window. -/
theorem Internal.renormalized_cutoff_endpoint {n : ℕ} (hn : 2 ≤ n) {p : Exponent} (hp : 2 < p.val)
    {ν Λ : ℝ} {A : StructureOperator n} [IsPStructure p ν Λ A]
    {D : Set (Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {a c s t : ℝ} (has : a ≤ s) (hst : s < t) (htc : t < c)
    {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hu : IsWeakSupersolutionWith p A (spaceTimeCylinder D a c) u G)
    (hE : HasEnergyOn p D a c u G)
    {η : Space n → ℝ} (hη : ContDiff ℝ ∞ η) (hcη : HasCompactSupport η)
    (hsη : tsupport η ⊆ D) (hη0 : ∀ x, 0 ≤ η x)
    {N J : ℝ → ℝ} (hN : ContDiff ℝ 1 N) (hJ : ContDiff ℝ 1 J)
    (hder : ∀ r, HasDerivAt J (N r) r) (hN0 : ∀ r, 0 ≤ N r) (hN1 : ∀ r, N r ≤ 1)
    {L : ℝ} (hL : ∀ r, |deriv N r| ≤ L)
    {M₀ M₁ : ℝ}
    (hBottom : Tendsto (fun ε : ℝ => ∫ x in D, η x * J (u (x,s+ε))) (𝓝[>] 0) (𝓝 M₀))
    (hTop : Tendsto (fun ε : ℝ => ∫ x in D, η x * J (u (x,t-ε))) (𝓝[>] 0) (𝓝 M₁)) :
    let F := fun z : Space n × ℝ => inner ℝ (A z (G z))
      ((η z.1 * deriv N (u z)) • G z + N (u z) • smoothSpatialGradient η z.1)
    Integrable F (cylinderMeasure D s t) ∧ M₀ - (∫ z, F z ∂cylinderMeasure D s t) ≤ M₁ := by
  intro F
  let μx := spatialMeasure D
  let μt := volume.restrict (Ioo s t)
  let μ := cylinderMeasure D s t
  let M := fun b => ∫ x in D, η x * J (u (x,b))
  let f := fun b => ∫ x in D, F (x,b)
  let W := fun z : Space n × ℝ => η z.1 * J (u z)
  let : IsFiniteMeasure μx := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure μt := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (μx.prod μt))
  have hsub : μ ≤ cylinderMeasure D a c :=
    Measure.prod_mono le_rfl (Measure.restrict_mono (Ioo_subset_Ioo has htc.le) le_rfl)
  have hμ : μ ≤ volume := by
    change cylinderMeasure D s t ≤ volume
    rw [show cylinderMeasure D s t = volume.restrict (spaceTimeCylinder D s t)
      from Measure.prod_restrict D (Ioo s t)]
    exact Measure.restrict_le_self
  have hUm := hE.value_memLp.mono_measure hsub
  have hGm := hE.gradient_memLp.mono_measure hsub
  have hηm : MemLp (fun z : Space n × ℝ => η z.1) ⊤ μ :=
    (hη.continuous.memLp_of_hasCompactSupport hcη : MemLp η ⊤ μx).comp_fst μt
  have hdηc := FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient
    (hη.of_le (by simp))
  have hdηm : MemLp (fun z : Space n × ℝ => smoothSpatialGradient η z.1) ⊤ μ :=
    (hdηc.memLp_of_hasCompactSupport
      (FunctionSpaces.Internal.LocalEnergy.Spatial.hasCompactSupport_spatialGradient hcη) :
        MemLp (smoothSpatialGradient η) ⊤ μx).comp_fst μt
  have hJN (r : ℝ) : |deriv J r| ≤ 1 := by rw [(hder r).deriv, abs_of_nonneg (hN0 r)]; exact hN1 r
  have hJU := FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.memLp_comp hUm hJ hJN
  have hWi : Integrable W μ := by
    apply (hJU.integrable p.q_one_lt.le).mul_of_top_left hηm |>.congr
    exact Eventually.of_forall fun z => mul_comm _ _
  have hNU := FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.memLp_comp hUm hN hL
  have hG₁ : MemLp (fun z => η z.1 • (deriv N (u z) • G z)) p.q μ :=
    hηm.smul (FunctionSpaces.Internal.memLp_deriv_smul_of_global_deriv_bound
      hUm.aestronglyMeasurable hGm hN hL)
  have hG₂ : MemLp (fun z => N (u z) • smoothSpatialGradient η z.1) p.q μ := hNU.smul hdηm
  have hF : Integrable F μ := by
    apply (Analysis.Internal.integrable_dual_inner p (memLp_flux p (ν := ν) (Λ := Λ) A hμ hGm)
      (hG₁.add hG₂)).congr
    exact Eventually.of_forall fun z => by simp only [F, Pi.add_apply, smul_smul]
  refine ⟨hF, ?_⟩
  have h := mass_endpoint_of_distribution (M := M) (F := f) hst
    hWi.integral_prod_right hF.integral_prod_right hBottom hTop ?_
  · change M₀ - (∫ z, F z ∂μx.prod μt) ≤ M₁
    rw [integral_prod_symm _ hF]
    exact h
  · intro θ hθ hcθ hsθ hθ0
    let ψ := productTest η θ
    have hψ := contDiff_productTest hη hθ
    have hcψ := hasCompactSupport_productTest hcη hcθ
    have hsψ : tsupport ψ ⊆ spaceTimeCylinder D s t := fun z hz =>
      ⟨hsη (tsupport_productTest hz).1, hsθ (tsupport_productTest hz).2⟩
    have hs := Internal.renormalized_super_nonneg (ν := ν) (Λ := Λ) hn hp ho hb has hst htc hu hE
      hψ hcψ hsψ (fun z => mul_nonneg (hη0 _) (hθ0 _)) hN hJ hder hN0 hN1 hL
    have h₁ (z : Space n × ℝ) : J (u z) * testTimeDerivative ψ z = W z * deriv θ z.2 := by
      rw [productTest_timeDerivative hη hθ]
      dsimp only [W]
      ring
    have h₂ (z : Space n × ℝ) : inner ℝ (A z (G z)) (nonlinearGradient ψ N u G z) = F z * θ z.2 := by
      unfold nonlinearGradient ψ
      rw [productTest_spatialGradient hη hθ]
      change inner ℝ (A z (G z))
        ((η z.1 * θ z.2 * deriv N (u z)) • G z + N (u z) • (θ z.2 • smoothSpatialGradient η z.1)) = _
      simp only [F, inner_add_right, real_inner_smul_right]
      ring
    change 0 ≤ -(∫ z, J (u z) * testTimeDerivative ψ z ∂μ) +
      (∫ z, inner ℝ (A z (G z)) (nonlinearGradient ψ N u G z) ∂μ) at hs
    simp_rw [h₁, h₂] at hs
    have hFubini (Z : Space n × ℝ → ℝ) (g : ℝ → ℝ) (hz : Integrable Z μ)
        (hg : MemLp g ⊤ μt) :
        (∫ z, Z z * g z.2 ∂μ) = ∫ b, (∫ x, Z (x,b) ∂μx) * g b ∂μt := by
      change (∫ z, Z z * g z.2 ∂μx.prod μt) = _
      have hi : Integrable (fun z => Z z * g z.2) μ := hz.mul_of_top_left (hg.comp_snd μx)
      rw [integral_prod_symm _ hi]
      simp_rw [integral_mul_const]
      rfl
    rw [hFubini W (deriv θ) hWi
      ((hθ.continuous_deriv (by simp)).memLp_of_hasCompactSupport hcθ.deriv),
      hFubini F θ hF (hθ.continuous.memLp_of_hasCompactSupport hcθ)] at hs
    exact le_of_sub_nonneg (by simpa only [sub_eq_add_neg, add_comm] using hs)

open FunctionSpaces.Evolution (HPath ClosedTime Time timeMeasure)
open Equation.Internal.LocalEnergy.Weak.Renormalized
  (nonlinearValue continuous_testSpatialGradient_C1 testTimeDerivative_eq_zero_of_notMem_tsupport
    nonlinearGradient_eq_zero)

/-- Time localization of the nonlinear test in `eq:weak-harnack`. The top of
the integration window may be the top of the original energy cylinder. -/
private theorem source_le_nonlinear_test_of_le {n : ℕ} (hn : 2 ≤ n) {p : Exponent}
    (hp : 2 < p.val) {ν Λ : ℝ} {A : StructureOperator n} [IsPStructure p ν Λ A]
    {D : Set (Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {a c s t : ℝ} (has : a ≤ s) (hst : s < t) (htc : t ≤ c)
    {u f : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hu : IsWeakSupersolutionWith p A (spaceTimeCylinder D a c) u G f)
    (hE : HasEnergyOn p D a c u G)
    {φ : Space n × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hcφ : HasCompactSupport φ)
    (hsφ : tsupport φ ⊆ spaceTimeCylinder D s t) (hφ0 : ∀ z, 0 ≤ φ z)
    {N J : ℝ → ℝ} (hN : ContDiff ℝ 1 N) (hJ : ContDiff ℝ 1 J)
    (hder : ∀ r, HasDerivAt J (N r) r) (hN0 : ∀ r, 0 ≤ N r) (hN1 : ∀ r, N r ≤ 1)
    {L : ℝ} (hL : ∀ r, |deriv N r| ≤ L) :
    (∫ z, f z * nonlinearValue φ N u z ∂cylinderMeasure D s t) ≤
      -(∫ z, J (u z) * testTimeDerivative φ z ∂cylinderMeasure D s t) +
      (∫ z, inner ℝ (A z (G z)) (nonlinearGradient φ N u G z) ∂cylinderMeasure D s t) := by
  let K := Prod.snd '' tsupport φ
  have hcK : IsCompact K := hcφ.isCompact.image continuous_snd
  have hsK : K ⊆ Ioo s t := by rintro _ ⟨z, hz, rfl⟩; exact (hsφ hz).2
  obtain ⟨b, hb', hKb⟩ : ∃ b ∈ Ioo s t, K ⊆ Iio b := by
    by_cases h : K.Nonempty
    · obtain ⟨r, hr, hmax⟩ := hcK.exists_isGreatest h
      have hr' := hsK hr
      exact ⟨(r+t)/2, ⟨by linarith [hr'.1, hr'.2], by linarith [hr'.2]⟩,
        fun v hv => (hmax hv).trans_lt (by linarith [hr'.2])⟩
    · rw [not_nonempty_iff_eq_empty] at h
      exact ⟨(s+t)/2, ⟨by linarith, by linarith⟩, h ▸ empty_subset _⟩
  have hsφb : tsupport φ ⊆ spaceTimeCylinder D s b := fun z hz =>
    ⟨(hsφ hz).1, (hsφ hz).2.1, hKb (mem_image_of_mem _ hz)⟩
  have h := Internal.source_le_renormalized_super (ν := ν) (Λ := Λ) hn hp ho hb
    has hb'.1 (hb'.2.trans_le htc) hu hE hφ hcφ hsφb hφ0 hN hJ hder hN0 hN1 hL
  have hloc (F : Space n × ℝ → ℝ) (hz : ∀ z ∉ tsupport φ, F z = 0) :
      (∫ z, F z ∂cylinderMeasure D s b) = ∫ z, F z ∂cylinderMeasure D s t := by
    rw [show cylinderMeasure D s b = volume.restrict (spaceTimeCylinder D s b)
      from Measure.prod_restrict D (Ioo s b),
      show cylinderMeasure D s t = volume.restrict (spaceTimeCylinder D s t)
      from Measure.prod_restrict D (Ioo s t)]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz' => hz z (fun hs' => hz' (hsφb hs'))),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz' => hz z (fun hs' => hz' (hsφ hs')))]
  rw [hloc _ (fun z hz => by
      rw [nonlinearValue, image_eq_zero_of_notMem_tsupport hz, zero_mul, mul_zero]),
    hloc _ (fun z hz => by rw [testTimeDerivative_eq_zero_of_notMem_tsupport hz, mul_zero]),
    hloc _ (fun z hz => by rw [nonlinearGradient_eq_zero φ N u G hz, inner_zero_right])] at h
  exact h

/-- Differentiating the temporal factor in the joint cutoff of `eq:weak-harnack`. -/
private theorem temporal_mul_cutoff_derivatives {n : ℕ} {η : Space n × ℝ → ℝ}
    {θ : ℝ → ℝ} (hη : ContDiff ℝ 1 η) (hθ : ContDiff ℝ ∞ θ) (z : Space n × ℝ) :
    testTimeDerivative (fun w => θ w.2 * η w) z =
        deriv θ z.2 * η z + θ z.2 * testTimeDerivative η z ∧
      testSpatialGradient (fun w => θ w.2 * η w) z = θ z.2 • testSpatialGradient η z := by
  have ht := ((hθ.differentiable (by simp) z.2).hasDerivAt).comp_hasFDerivAt z
    (hasFDerivAt_snd (𝕜 := ℝ) (p := z))
  have hd := (ht.mul (hη.differentiable (by simp) z).hasFDerivAt).fderiv
  constructor
  · have he := congrArg (fun L : (Space n × ℝ) →L[ℝ] ℝ => L (0, 1)) hd
    change testTimeDerivative (fun w => θ w.2 * η w) z =
      θ z.2 * testTimeDerivative η z + η z * (deriv θ z.2 * 1) at he
    rw [he, mul_one, mul_comm (η z), add_comm]
  · apply PiLp.ext
    intro i
    have he := congrArg (fun L : (Space n × ℝ) →L[ℝ] ℝ =>
      L (FunctionSpaces.Internal.basisVec i, 0)) hd
    change testSpatialGradient (fun w => θ w.2 * η w) z i =
      θ z.2 * testSpatialGradient η z i + η z * (deriv θ z.2 * 0) at he
    simpa only [mul_zero, add_zero, PiLp.smul_apply, smul_eq_mul] using he

/-- Continuity of the primitive evaluated on the genuine L² pivot in
`eq:weak-harnack`, with the time-dependent spatial weight. -/
private theorem continuous_path_primitive {n : ℕ} {D : Set (Space n)}
    (hb : Bornology.IsBounded D) {a c : ℝ} (P : HPath D a c)
    {η : Space n × ℝ → ℝ} (hη : Continuous η) (hcη : HasCompactSupport η)
    {J : ℝ → ℝ} (hJ : ContDiff ℝ 1 J) {M : ℝ} (hM : ∀ r, |deriv J r| ≤ M) :
    Continuous (fun t : ClosedTime a c => ∫ x in D, η (x,t.val) * J (P t x)) := by
  let μ := spatialMeasure D
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨B, hB⟩ := hη.norm.bddAbove_range_of_hasCompactSupport hcη.norm
  let q : Exponent := ⟨2, by norm_num⟩
  have hq : q.q = 2 := by norm_num [q, Exponent.q]
  have hJp (v : ValueLp D) : MemLp (fun x => J (v x)) 2 μ := by
    have hv : MemLp (fun x => v x) q.q μ := by simpa only [hq] using Lp.memLp v
    simpa only [hq] using FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.memLp_comp hv hJ hM
  have hηp (t : ClosedTime a c) : MemLp (fun x => η (x,t.val)) 2 μ :=
    MemLp.of_bound (hη.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable B
      (Eventually.of_forall fun x => hB (mem_range_self (x,t.val)))
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have hηlim : Tendsto (fun r : ClosedTime a c =>
      eLpNorm (fun x => η (x,r.val) - η (x,t.val)) 2 μ) (𝓝 t) (𝓝 0) := by
    have hlim : Tendsto (fun r : ClosedTime a c => ∫ x, ‖η (x,r.val) - η (x,t.val)‖ ^ (2 : ℝ) ∂μ)
        (𝓝 t) (𝓝 0) := by
      rw [← integral_zero (α := Space n) (G := ℝ) (μ := μ)]
      apply tendsto_integral_filter_of_dominated_convergence (fun _ => (B+B) ^ (2 : ℝ))
      · exact Eventually.of_forall fun r => (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 2)).comp_aestronglyMeasurable
          ((hηp r).sub (hηp t)).aestronglyMeasurable.norm
      · exact Eventually.of_forall fun r => Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
          exact Real.rpow_le_rpow (norm_nonneg _) ((norm_sub_le _ _).trans
            (add_le_add (hB (mem_range_self _)) (hB (mem_range_self _)))) (by norm_num)
      · exact integrable_const _
      · exact Eventually.of_forall fun x => by
          have hcont : Continuous fun r : ClosedTime a c =>
              ‖η (x,r.val) - η (x,t.val)‖ ^ (2 : ℝ) :=
            ((hη.comp (continuous_const.prodMk continuous_subtype_val)).sub continuous_const).norm.rpow_const
              (fun _ => Or.inr (by norm_num))
          simpa only [sub_self, norm_zero, Real.zero_rpow (by norm_num : (2 : ℝ) ≠ 0)] using hcont.tendsto t
    have h₀ := (ENNReal.continuous_ofReal.tendsto 0).comp hlim
    have h₁ := (ENNReal.continuous_rpow_const (y := 1 / 2)).continuousAt.tendsto.comp h₀
    convert h₁ using 1
    · funext r
      change eLpNorm (fun x => η (x,r.val) - η (x,t.val)) 2 μ =
        (ENNReal.ofReal (∫ x, ‖η (x,r.val) - η (x,t.val)‖ ^ (2 : ℝ) ∂μ)) ^ (1 / 2 : ℝ)
      have hm : MemLp (fun x => η (x,r.val) - η (x,t.val)) 2 μ :=
        (hηp r).sub (hηp t)
      rw [hm.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
        ENNReal.toReal_ofNat, ENNReal.ofReal_rpow_of_nonneg
          (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _) (by norm_num)]
      norm_num [one_div]
    · simp
  have hPlim : Tendsto (fun r : ClosedTime a c =>
      eLpNorm (fun x => P r x - P t x) 2 μ) (𝓝 t) (𝓝 0) := by
    have h : Tendsto (fun r : ClosedTime a c => edist (P r) (P t)) (𝓝 t) (𝓝 0) := by
      simpa only [edist_self] using
        (P.continuous.edist (continuous_const (y := P t))).tendsto t
    simpa only [Lp.edist_def, Pi.sub_def] using h
  have hJlim : Tendsto (fun r : ClosedTime a c =>
      eLpNorm (fun x => J (P r x) - J (P t x)) 2 μ) (𝓝 t) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using (ENNReal.continuous_const_mul (a := ENNReal.ofReal M)
        ENNReal.ofReal_ne_top).continuousAt.tendsto.comp hPlim) (fun _ => bot_le) ?_
    intro r
    change eLpNorm (fun x => J (P r x) - J (P t x)) 2 μ ≤
      ENNReal.ofReal M * eLpNorm (fun x => P r x - P t x) 2 μ
    have I := FunctionSpaces.Internal.deriv_bound_nonneg hM
    rw [← Real.enorm_of_nonneg I, ← eLpNorm_const_smul]
    apply eLpNorm_mono ((hJp (P r)).sub (hJp (P t))).aestronglyMeasurable
    intro x
    have h := (FunctionSpaces.Internal.lipschitzWith_of_global_deriv_bound hJ hM).dist_le_mul
      (P r x) (P t x)
    simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, norm_mul, Real.norm_of_nonneg
      (FunctionSpaces.Internal.deriv_bound_nonneg hM), Real.dist_eq, Real.norm_eq_abs,
      Real.coe_toNNReal _ (FunctionSpaces.Internal.deriv_bound_nonneg hM)] using h
  exact Analysis.Internal.EnergyDiagonal.tendsto_integral_mul_of_eLpNorm
    hηp (fun r => hJp (P r)) (hηp t) (hJp (P t)) hηlim hJlim

/-- The nonlinear test of `eq:weak-harnack` between actual closed path
slices, with joint cutoff, bounded source and the designated weak gradient. -/
theorem Internal.source_le_renormalized_path_endpoints {n : ℕ} (hn : 2 ≤ n) {p : Exponent}
    (hp : 2 < p.val) {ν Λ : ℝ} {A : StructureOperator n} [IsPStructure p ν Λ A]
    {D : Set (Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {a c : ℝ} (hac : a < c)
    {u f : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n} (P : HPath D a c)
    (hu : IsWeakSupersolutionWith p A (spaceTimeCylinder D a c) u G f)
    (hE : HasEnergyOn p D a c u G)
    (hP : ∀ᵐ r ∂timeMeasure a c, IsIdentifiedSlice u P (Time.toClosed r))
    {η : Space n × ℝ → ℝ} (hη : ContDiff ℝ 1 η) (hη0 : ∀ z, 0 ≤ η z)
    (hsη : ∃ K : Set (Space n), IsCompact K ∧ K ⊆ D ∧
      ∀ r ∈ Icc a c, tsupport (fun x => η (x,r)) ⊆ K)
    {N J : ℝ → ℝ} (hN : ContDiff ℝ 1 N) (hJ : ContDiff ℝ 1 J)
    (hder : ∀ r, HasDerivAt J (N r) r) (hN0 : ∀ r, 0 ≤ N r)
    {M L : ℝ} (hNM : ∀ r, N r ≤ M) (hL : ∀ r, |deriv N r| ≤ L)
    {s t : ClosedTime a c} (hst : s.val < t.val) :
    let μ := cylinderMeasure D s.val t.val
    let E := fun r : ClosedTime a c => ∫ x in D, η (x,r.val) * J (P r x)
    let T := fun z => J (u z) * testTimeDerivative η z
    let F := fun z => inner ℝ (A z (G z)) (nonlinearGradient η N u G z)
    let S := fun z => f z * nonlinearValue η N u z
    Integrable T μ ∧ Integrable F μ ∧ Integrable S μ ∧
      (∫ z, S z ∂μ) ≤ E t - E s - (∫ z, T z ∂μ) + (∫ z, F z ∂μ) := by
  intro μ E T F S
  let μx := spatialMeasure D
  let μt := volume.restrict (Ioo s.val t.val)
  let : IsFiniteMeasure μx := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure μt := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (μx.prod μt))
  have hsub : μ ≤ cylinderMeasure D a c :=
    Measure.prod_mono le_rfl (Measure.restrict_mono (Ioo_subset_Ioo s.property.1 t.property.2) le_rfl)
  have hE' : HasEnergyOn p D s.val t.val u G := HasEnergyOn.Internal.restrict hE
    subset_rfl (Ioo_subset_Ioo s.property.1 t.property.2)
  have hMb (r : ℝ) : |N r| ≤ M := by rw [abs_of_nonneg (hN0 r)]; exact hNM r
  have hJb (r : ℝ) : |deriv J r| ≤ M := by rw [(hder r).deriv]; exact hMb r
  obtain ⟨K, hcK, hKD, hK⟩ := hsη
  have hcomp : IsCompact (closure D ×ˢ Icc a c) :=
    hb.isCompact_closure.prod isCompact_Icc
  obtain ⟨r, hr, hball⟩ := hcomp.isBounded.subset_ball_lt 0 (0 : Space n × ℝ)
  let χ : ContDiffBump (0 : Space n × ℝ) := ⟨r, r+1, hr, lt_add_one _⟩
  let η₀ := fun z => χ z * η z
  have hη₀ : ContDiff ℝ 1 η₀ := χ.contDiff.mul hη
  have hcη₀ : HasCompactSupport η₀ := χ.hasCompactSupport.mul_right
  have hηeq (z : Space n × ℝ) (hz : z ∈ closure D ×ˢ Icc a c) : η₀ z = η z := by
    change χ z * η z = η z
    rw [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall (hball hz)), one_mul]
  have hEq (z : Space n × ℝ) (hz : z ∈ spaceTimeCylinder D s.val t.val) :
      η₀ z = η z ∧ fderiv ℝ η₀ z = fderiv ℝ η z := by
    have hz' : z ∈ closure D ×ˢ Icc a c :=
      ⟨subset_closure hz.1, s.property.1.trans hz.2.1.le, hz.2.2.le.trans t.property.2⟩
    refine ⟨hηeq z hz', ?_⟩
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [(ho.prod isOpen_Ioo).mem_nhds hz] with y hy
    exact hηeq y ⟨subset_closure hy.1, s.property.1.trans hy.2.1.le,
      hy.2.2.le.trans t.property.2⟩
  have hμ : μ = volume.restrict (spaceTimeCylinder D s.val t.val) :=
    Measure.prod_restrict D (Ioo s.val t.val)
  have hAe : ∀ᵐ z ∂μ, z ∈ spaceTimeCylinder D s.val t.val := by
    rw [hμ]
    exact ae_restrict_mem (ho.measurableSet.prod measurableSet_Ioo)
  obtain ⟨hTi, hFi⟩ := renormalized_pairings_integrable (ν := ν) (Λ := Λ)
    (A := A) hb hE'.value_memLp hE'.gradient_memLp hη₀ hcη₀ hN hJ hder hMb hL
  have hT : Integrable T μ := hTi.congr (hAe.mono fun z hz => by
    simp only [T, testTimeDerivative, (hEq z hz).2])
  have hF : Integrable F μ := hFi.congr (hAe.mono fun z hz => by
    simp only [F, nonlinearGradient, testSpatialGradient, (hEq z hz).1, (hEq z hz).2])
  have hf : MemLp f ⊤ μ := by
    apply hu.1.source_memLp.mono_measure
    rwa [← show cylinderMeasure D a c = volume.restrict (spaceTimeCylinder D a c)
      from Measure.prod_restrict D (Ioo a c)]
  have hηm : MemLp η ⊤ μ := (hη₀.continuous.memLp_of_hasCompactSupport hcη₀).ae_eq
    (hAe.mono fun z hz => (hEq z hz).1)
  have hNmu : MemLp (fun z => N (u z)) p.q μ :=
    FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.memLp_comp hE'.value_memLp hN hL
  have hS : Integrable S μ := by
    apply ((hNmu.integrable p.q_one_lt.le).mul_of_top_left hηm).mul_of_top_left hf |>.congr
    exact Eventually.of_forall fun z => by simp only [S, nonlinearValue, Pi.mul_apply]; ring
  let W := fun z : Space n × ℝ => η z * J (u z)
  have hW : Integrable W μ := by
    apply ((FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.memLp_comp
      hE'.value_memLp hJ hJb).integrable p.q_one_lt.le).mul_of_top_left hηm |>.congr
    exact Eventually.of_forall fun z => mul_comm _ _
  let Y := fun z => F z - T z - S z
  have hY : Integrable Y μ := (hF.sub hT).sub hS
  refine ⟨hT, hF, hS, ?_⟩
  let V := fun b => E (projIcc a c hac.le b)
  let B := fun b => ∫ x, Y (x,b) ∂μx
  have hcV : Continuous V := by
    have he (r : ClosedTime a c) :
        (∫ x in D, η₀ (x,r.val) * J (P r x)) = E r := by
      apply setIntegral_congr_fun ho.measurableSet
      intro x hx
      change η₀ (x,r.val) * J (P r x) = η (x,r.val) * J (P r x)
      rw [hηeq _ ⟨subset_closure hx, r.property⟩]
    simp only [V, ← he]
    exact (continuous_path_primitive hb P hη₀.continuous hcη₀ hJ hJb).comp continuous_projIcc
  have hEqV : V =ᵐ[μt] fun b => ∫ x, W (x,b) ∂μx := by
    have hP' : ∀ᵐ b ∂volume.restrict (Ioo a c), ∀ hb : b ∈ Ioo a c,
        IsIdentifiedSlice u P (Time.toClosed (⟨b,hb⟩ : Time a c)) :=
      (ae_restrict_iff_subtype measurableSet_Ioo).mpr (by
        filter_upwards [hP] with b hb
        intro h
        exact hb)
    have hP'' := ae_restrict_of_ae_restrict_of_subset
      (Ioo_subset_Ioo s.property.1 t.property.2) hP'
    filter_upwards [hP'', ae_restrict_mem (μ := volume) (s := Ioo s.val t.val) measurableSet_Ioo]
      with b hbP hb'
    have hbc : b ∈ Ioo a c := ⟨s.property.1.trans_lt hb'.1, hb'.2.trans_le t.property.2⟩
    have hProj : projIcc a c hac.le b = Time.toClosed (⟨b,hbc⟩ : Time a c) :=
      projIcc_of_mem hac.le ⟨hbc.1.le,hbc.2.le⟩
    simp only [V, hProj, E, W]
    apply integral_congr_ae
    filter_upwards [hbP hbc] with x hx
    exact congrArg (fun y => η (x,b) * J y) hx.symm
  have hV : Integrable V μt := hW.integral_prod_right.congr hEqV.symm
  have hVs : V s.val = E s := congrArg E (projIcc_of_mem hac.le s.property)
  have hVt : V t.val = E t := congrArg E (projIcc_of_mem hac.le t.property)
  have hε : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hR : Tendsto (fun ε : ℝ => V (s.val + ε)) (𝓝[>] 0) (𝓝 (E s)) := by
    rw [← hVs]
    exact (hcV.tendsto s.val).comp (by simpa using (tendsto_const_nhds (x := s.val)).add hε)
  have hL' : Tendsto (fun ε : ℝ => V (t.val - ε)) (𝓝[>] 0) (𝓝 (E t)) := by
    rw [← hVt]
    exact (hcV.tendsto t.val).comp (by simpa using (tendsto_const_nhds (x := t.val)).sub hε)
  have hend := mass_endpoint_of_distribution (M := V) (F := B)
    hst hV hY.integral_prod_right hR hL' ?_
  · change E s - (∫ b, (∫ x, Y (x,b) ∂μx) ∂μt) ≤ E t at hend
    rw [← integral_prod_symm _ hY] at hend
    change E s - (∫ z, Y z ∂μ) ≤ E t at hend
    dsimp only [Y] at hend
    rw [integral_sub (f := fun z => F z - T z) (hF.sub hT) hS, integral_sub hF hT] at hend
    linarith only [hend]
  · intro θ hθ hcθ hsθ hθ0
    let φ := fun z : Space n × ℝ => θ z.2 * η z
    have hφ : ContDiff ℝ 1 φ := ((hθ.of_le (by simp)).comp contDiff_snd).mul hη
    have hsup : tsupport φ ⊆ K ×ˢ tsupport θ := by
      apply closure_minimal _ (hcK.isClosed.prod (isClosed_tsupport θ))
      intro z hz
      have hzθ := subset_tsupport θ (mul_ne_zero_iff.mp hz).1
      exact ⟨hK z.2 (Ioo_subset_Icc_self (Ioo_subset_Ioo s.property.1 t.property.2
        (hsθ hzθ))) (subset_tsupport _ (mul_ne_zero_iff.mp hz).2), hzθ⟩
    have hcφ : HasCompactSupport φ :=
      (hcK.prod hcθ.isCompact).of_isClosed_subset (isClosed_tsupport φ) hsup
    have hsφ : tsupport φ ⊆ spaceTimeCylinder D s.val t.val :=
      hsup.trans (Set.prod_mono hKD hsθ)
    let C := max 1 M
    have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let N' := fun r => C⁻¹ * N r
    let J' := fun r => C⁻¹ * J r
    have hN' : ContDiff ℝ 1 N' := contDiff_const.mul hN
    have hJ' : ContDiff ℝ 1 J' := contDiff_const.mul hJ
    have hN'd (r : ℝ) : deriv N' r = C⁻¹ * deriv N r :=
      (((hN.differentiable (by simp) r).hasDerivAt).const_mul C⁻¹).deriv
    have hsign := source_le_nonlinear_test_of_le (ν := ν) (Λ := Λ) hn hp ho hb
      s.property.1 hst t.property.2 hu hE hφ hcφ hsφ (fun z => mul_nonneg (hθ0 _) (hη0 _))
      hN' hJ' (fun r => (hder r).const_mul C⁻¹) (fun r => mul_nonneg (inv_nonneg.mpr hC.le) (hN0 r))
      (fun r => by
        change C⁻¹ * N r ≤ 1
        rw [← div_eq_inv_mul]
        exact (div_le_one hC).mpr ((hNM r).trans (le_max_right _ _)))
      (L := C⁻¹ * L) (fun r => by
        rw [hN'd, abs_mul, abs_of_nonneg (inv_nonneg.mpr hC.le)]
        exact mul_le_mul_of_nonneg_left (hL r) (inv_nonneg.mpr hC.le))
    have hnorm (z : Space n × ℝ) :
        nonlinearGradient φ N' u G z = C⁻¹ • nonlinearGradient φ N u G z := by
      simp only [nonlinearGradient, hN'd, N', smul_add, smul_smul]
      rw [mul_left_comm (φ z)]
    simp_rw [hnorm, real_inner_smul_right, J', nonlinearValue, N'] at hsign
    have h₀ (z : Space n × ℝ) : f z * (φ z * (C⁻¹ * N (u z))) = C⁻¹ * (S z * θ z.2) := by
      simp only [S, nonlinearValue, φ]
      ring
    have h₁ (z : Space n × ℝ) :
        C⁻¹ * J (u z) * testTimeDerivative φ z =
          C⁻¹ * (W z * deriv θ z.2 + T z * θ z.2) := by
      rw [(temporal_mul_cutoff_derivatives hη hθ z).1]
      simp only [W, T]
      ring
    have h₂ (z : Space n × ℝ) : inner ℝ (A z (G z)) (nonlinearGradient φ N u G z) = F z * θ z.2 := by
      simp only [nonlinearGradient, (temporal_mul_cutoff_derivatives hη hθ z).2,
        F, φ, inner_add_right, real_inner_smul_right, smul_smul]
      ring
    simp_rw [h₀, h₁, h₂, integral_const_mul, ← neg_mul] at hsign
    have hsign' : (∫ z, S z * θ z.2 ∂μ) ≤
        -(∫ z, W z * deriv θ z.2 + T z * θ z.2 ∂μ) + (∫ z, F z * θ z.2 ∂μ) :=
      le_of_mul_le_mul_left (by rw [mul_add, mul_neg, ← neg_mul]; exact hsign) (inv_pos.mpr hC)
    have hθm : MemLp θ ⊤ μt := hθ.continuous.memLp_of_hasCompactSupport hcθ
    have hθd : MemLp (deriv θ) ⊤ μt :=
      (hθ.continuous_deriv (by simp)).memLp_of_hasCompactSupport hcθ.deriv
    have hθi (Z : Space n × ℝ → ℝ) (hZ : Integrable Z μ) :
        Integrable (fun z => Z z * θ z.2) μ := hZ.mul_of_top_left (hθm.comp_snd μx)
    have hWd : Integrable (fun z => W z * deriv θ z.2) μ :=
      hW.mul_of_top_left (hθd.comp_snd μx)
    rw [integral_add hWd (hθi T hT)] at hsign'
    have hprodW : (∫ z, W z * deriv θ z.2 ∂μ) = ∫ b, V b * deriv θ b ∂μt := by
      change (∫ z, W z * deriv θ z.2 ∂μx.prod μt) = _
      rw [integral_prod_symm _ hWd]
      simp_rw [integral_mul_const]
      exact integral_congr_ae (hEqV.symm.mono fun b hb => congrArg (· * deriv θ b) hb)
    have hprodY : (∫ z, Y z * θ z.2 ∂μ) = ∫ b, B b * θ b ∂μt := by
      change (∫ z, Y z * θ z.2 ∂μx.prod μt) = _
      rw [integral_prod_symm _ (hθi Y hY)]
      simp_rw [integral_mul_const]
      rfl
    rw [← hprodW, ← hprodY]
    simp only [Y, sub_mul]
    rw [integral_sub (f := fun z => F z * θ z.2 - T z * θ z.2)
      ((hθi F hF).sub (hθi T hT)) (hθi S hS), integral_sub (hθi F hF) (hθi T hT)]
    linarith only [hsign']

/-- A bounded global multiplier and primitive for the negative test in
`eq:weak-harnack`. On the entire active range the value, derivative and
primitive are the unregularized powers. -/
theorem exists_negative_power_test {e : ℝ} (he₀ : -1 < e) (he₁ : e < 0) :
    ∃ (N J : ℝ → ℝ) (M L : ℝ),
      ContDiff ℝ 1 N ∧ ContDiff ℝ 1 J ∧ (∀ r, HasDerivAt J (N r) r) ∧
      (∀ r, 0 ≤ N r ∧ N r ≤ M ∧ |deriv N r| ≤ L) ∧
      ∀ r, 1 ≤ r → N r = r^e ∧ deriv N r = e*r^(e-1) ∧ J r = r^(1+e)/(1+e) := by
  let θ (r : ℝ) := Real.smoothTransition (2*r-1)
  have hθ : ContDiff ℝ ∞ θ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hθ0 (r : ℝ) : 0 ≤ θ r := Real.smoothTransition.nonneg _
  have hθ1 (r : ℝ) : θ r ≤ 1 := Real.smoothTransition.le_one _
  have hleft (r : ℝ) (hr : r ≤ 1/2) : θ r = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hright (r : ℝ) (hr : 1 ≤ r) : θ r = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  have hθd (r : ℝ) (hr : r ∉ Icc (1/2 : ℝ) 1) : deriv θ r = 0 := by
    have hor : r < 1/2 ∨ 1 < r := by
      simpa only [mem_Icc, not_and_or, not_le] using hr
    rcases hor with hr | hr
    · have h : θ =ᶠ[𝓝 r] fun _ => 0 :=
        (gt_mem_nhds hr).mono fun v hv => hleft v hv.le
      exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq h |>.deriv
    · have h : θ =ᶠ[𝓝 r] fun _ => 1 :=
        (lt_mem_nhds hr).mono fun v hv => hright v hv.le
      exact (hasDerivAt_const r (1 : ℝ)).congr_of_eventuallyEq h |>.deriv
  let V (r : ℝ) := 1 + (r-1)*θ r
  have hV : ContDiff ℝ ∞ V := by
    exact contDiff_const.add ((contDiff_id.sub contDiff_const).mul hθ)
  have hVb (r : ℝ) : 1/2 ≤ V r := by
    rcases le_or_gt r (1/2) with hr | hr
    · norm_num [V, hleft r hr]
    rcases le_or_gt 1 r with hr' | hr'
    · simpa [V, hright r hr'] using (show (1/2 : ℝ) ≤ r by linarith)
    · calc
        (1/2 : ℝ) ≤ 1 + (r-1)*1 := by linarith
        _ ≤ V r := add_le_add_right
          (mul_le_mul_of_nonpos_left (hθ1 r) (sub_nonpos.mpr hr'.le)) _
  have hVp (r : ℝ) : 0 < V r := lt_of_lt_of_le (by norm_num) (hVb r)
  have hVd (r : ℝ) : HasDerivAt V (θ r + (r-1)*deriv θ r) r := by
    have h := (((hasDerivAt_id r).sub_const 1).mul
      ((hθ.differentiable (by simp) r).hasDerivAt)).const_add 1
    simpa only [V, id_eq, Pi.mul_apply, one_mul, add_comm] using h
  have hVeq (r : ℝ) (hr : 1 ≤ r) : V r = r := by simp [V, hright r hr]
  have hVdeq (r : ℝ) (hr : 1 ≤ r) : deriv V r = 1 := by
    rw [(hVd r).deriv, hright r hr]
    rcases hr.eq_or_lt with he | hlt
    · rw [← he, sub_self, zero_mul, add_zero]
    · rw [hθd r (fun hm => (not_lt_of_ge hm.2) hlt), mul_zero, add_zero]
  let g (r : ℝ) := (r-1)*deriv θ r
  have hg : Continuous g := (continuous_id.sub continuous_const).mul
    (hθ.continuous_deriv (by simp))
  have hgK : HasCompactSupport g := by
    apply HasCompactSupport.of_support_subset_isCompact (K := Icc (1/2 : ℝ) 1) isCompact_Icc
    intro x hx
    by_contra hn
    exact hx (by simp only [g, hθd x hn, mul_zero])
  obtain ⟨B, hB⟩ := hg.norm.bddAbove_range_of_hasCompactSupport hgK.norm
  have hB0 : 0 ≤ B := (norm_nonneg (g 0)).trans (hB (mem_range_self 0))
  have hVdb (r : ℝ) : |deriv V r| ≤ 1+B := by
    rw [(hVd r).deriv]
    exact (abs_add_le _ _).trans (add_le_add (by rw [abs_of_nonneg (hθ0 r)]; exact hθ1 r)
      (hB (mem_range_self r)))
  let N (r : ℝ) := (V r)^e
  let J (r : ℝ) := (1+e)⁻¹ + ∫ x in (1 : ℝ)..r, N x
  have hN : ContDiff ℝ 1 N := by
    exact (hV.of_le (by simp)).rpow_const_of_ne (fun r => (hVp r).ne')
  have hNd (r : ℝ) : deriv N r = e * (V r)^(e-1) * deriv V r := by
    have h := (((hV.differentiable (by simp) r).hasDerivAt).rpow_const
      (p := e) (Or.inl (hVp r).ne')).deriv
    rw [h]
    ring
  have hJd (r : ℝ) : HasDerivAt J (N r) r :=
    (intervalIntegral.integral_hasDerivAt_right (hN.continuous.intervalIntegrable 1 r)
      hN.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hN.continuous.continuousAt).const_add _
  have hJ : ContDiff ℝ 1 J := by
    apply contDiff_one_iff_deriv.mpr
    exact ⟨fun r => (hJd r).differentiableAt, by
      rw [show deriv J = N from funext fun r => (hJd r).deriv]
      exact hN.continuous⟩
  refine ⟨N, J, (1/2:ℝ)^e, |e| * (1/2:ℝ)^(e-1) * (1+B),
    hN, hJ, hJd, ?_, ?_⟩
  · intro r
    refine ⟨Real.rpow_nonneg (hVp r).le _, Real.rpow_le_rpow_of_nonpos (by norm_num)
      (hVb r) he₁.le, ?_⟩
    rw [hNd, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (hVp r).le _)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by norm_num)
      (hVb r) (by linarith)) (abs_nonneg _)) (hVdb r) (abs_nonneg _) (by positivity)
  · intro r hr
    refine ⟨by simp only [N, hVeq r hr], by rw [hNd, hVeq r hr, hVdeq r hr, mul_one], ?_⟩
    have hD (x : ℝ) (hx : x ∈ uIcc 1 r) :
        HasDerivAt (fun y : ℝ => y^(1+e)/(1+e)) (N x) x := by
      rw [uIcc_of_le hr] at hx
      have hx0 : 0 < x := zero_lt_one.trans_le hx.1
      have h := (((hasDerivAt_id x).rpow_const (p := 1+e) (Or.inl hx0.ne')).div_const (1+e))
      simp only [id_eq, one_mul, show 1+e-1=e by ring] at h
      rw [mul_comm (1+e), mul_div_cancel_right₀ _ (by linarith : 1+e ≠ 0)] at h
      simpa only [N, hVeq x hx.1] using h
    dsimp only [J]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hD (hN.continuous.intervalIntegrable 1 r),
      Real.one_rpow, one_div]
    ring

/-- Coercivity absorbs the mixed gradient term of the cold power test in
`eq:weak-harnack`. The loss is independent of the exponent of the test. -/
theorem exists_cold_flux_upper_constant (p : Exponent) {ν Λ : ℝ} (hν : 0 < ν)
    (hΛ : 0 < Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (F G D : HilbertVec n) (e v φ : ℝ),
      e < 0 → 0 < v → 0 ≤ φ →
      ν * ‖G‖^p.val ≤ inner ℝ F G →
      |inner ℝ F D| ≤ Λ * ‖G‖^(p.val-1) * ‖D‖ →
      inner ℝ F ((e * v^(e-1) * φ^p.val) • G +
        (p.val * v^e * φ^(p.val-1)) • D) ≤
      -(ν/2) * |e| * (v^(e-1)*‖G‖^p.val*φ^p.val) +
        C * |e| ^ (1-p.val)*(v^(p.val-1+e)*‖D‖^p.val) := by
  obtain ⟨C, hC, hY⟩ :=
    Regularity.Internal.LocalEnergy.Power.exists_power_cutoff_young_constant p
  refine ⟨ν*(C+1)*(Λ/ν)^p.val, by positivity, ?_⟩
  intro n F G D e v φ he hv hφ hcoer hgrowth
  let a := v^((e-1)/p.val)
  let b := v^((p.val-1+e)/p.val)
  let ratio := Λ/ν
  let g := a * ‖G‖
  let d := b * (ratio * ‖D‖)
  have ha : 0 ≤ a := Real.rpow_nonneg hv.le _
  have hb : 0 ≤ b := Real.rpow_nonneg hv.le _
  have hr : 0 ≤ ratio := (div_pos hΛ hν).le
  have hh := hY |e| 1 g φ d (abs_pos.mpr he.ne) one_pos
    (mul_nonneg ha (norm_nonneg _)) hφ (mul_nonneg hb (mul_nonneg hr (norm_nonneg _)))
  have hg (x : ℝ) : g^x = v^(((e-1)/p.val)*x)*‖G‖^x := by
    rw [show g = a * ‖G‖ from rfl, Real.mul_rpow ha (norm_nonneg _)]
    simp only [a, ← Real.rpow_mul hv.le]
  have hdp : d^p.val = v^(p.val-1+e)*(ratio^p.val*‖D‖^p.val) := by
    rw [show d = b * (ratio * ‖D‖) from rfl, Real.mul_rpow hb (by positivity),
      Real.mul_rpow hr (norm_nonneg _)]
    dsimp only [b]
    rw [← Real.rpow_mul hv.le, div_mul_cancel₀ _ p.pos.ne']
  have heq : ((e-1)/p.val)*(p.val-1) + (p.val-1+e)/p.val = e := by
    field_simp [p.pos.ne']
    ring
  have hgd : g^(p.val-1)*d = v^e*(‖G‖^(p.val-1)*(ratio*‖D‖)) := by
    rw [hg, show d = b * (ratio * ‖D‖) from rfl]
    dsimp only [b]
    rw [mul_mul_mul_comm, ← Real.rpow_add hv, heq]
  simp only [Real.one_rpow, mul_one] at hh
  have hgp : g^p.val = v^(e-1)*‖G‖^p.val := by
    rw [hg, div_mul_cancel₀ _ p.pos.ne']
  have hh' : p.val * φ^(p.val-1) * (g^(p.val-1)*d) ≤
      (|e|/2) * (v^(e-1)*‖G‖^p.val) * φ^p.val +
        C * |e|^(1-p.val) * (v^(p.val-1+e)*(ratio^p.val*‖D‖^p.val)) := by
    rw [← hdp, ← hgp]
    convert hh using 1
    ring
  have hνratio : ν * ratio = Λ := mul_div_cancel₀ _ hν.ne'
  have hm := mul_le_mul_of_nonneg_left hh' hν.le
  rw [hgd] at hm
  have hl : ν * (p.val * φ^(p.val-1) * (v^e*(‖G‖^(p.val-1)*(ratio*‖D‖)))) =
      (p.val * v^e * φ^(p.val-1)) * (Λ*‖G‖^(p.val-1)*‖D‖) := by
    rw [← hνratio]
    ring
  rw [hl] at hm
  have hc := cold_negative_principal_le p ν F G D he.le hv hφ hcoer
  have hc₀ : 0 ≤ p.val * v^e * φ^(p.val-1) :=
    mul_nonneg (mul_nonneg p.pos.le (Real.rpow_nonneg hv.le _))
      (Real.rpow_nonneg hφ _)
  have hmix := mul_le_mul_of_nonneg_left ((le_abs_self (inner ℝ F D)).trans hgrowth) hc₀
  rw [abs_of_neg he] at hm ⊢
  rw [← show ratio = Λ/ν from rfl]
  have hloss : 0 ≤ ν * ratio^p.val * (-e)^(1-p.val) *
      (v^(p.val-1+e)*‖D‖^p.val) :=
    mul_nonneg (mul_nonneg (mul_nonneg hν.le (Real.rpow_nonneg hr _))
      (Real.rpow_nonneg (neg_nonneg.mpr he.le) _))
      (mul_nonneg (Real.rpow_nonneg hv.le _) (Real.rpow_nonneg (norm_nonneg _) _))
  linarith only [hc, hmix, hm, hloss]

set_option maxHeartbeats 600000 in
/-- Structural cold negative-power energy on a closed testing window in
`eq:weak-harnack`. The time top carries a zero cutoff and the lower energy
uses the actual pivot. The coefficient flux pairs with the designated gradient. -/
private theorem exists_cold_negative_power_energy (n : ℕ) (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
      (D : Set (Space n)) (_ho : IsOpen D) (_hb : Bornology.IsBounded D)
      (a c : ℝ) (_hac : a < c)
      (v : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) (P : HPath D a c),
      IsWeakSupersolutionWith p A (spaceTimeCylinder D a c) v G →
      HasEnergyOn p D a c v G →
      (∀ᵐ r ∂timeMeasure a c, IsIdentifiedSlice v P (Time.toClosed r)) →
      (∃ K : ℝ, ∀ᵐ z ∂cylinderMeasure D a c, 1 ≤ v z ∧ v z ≤ K) →
      ∀ (e : ℝ), -1 < e → e < 0 →
      ∀ (φ : Space n × ℝ → ℝ), ContDiff ℝ 1 φ → HasCompactSupport φ →
      (∀ z, 0 ≤ φ z ∧ φ z ≤ 1) →
      (∃ K : Set (Space n), IsCompact K ∧ K ⊆ D ∧
        ∀ r ∈ Icc a c, tsupport (fun x => φ (x,r)) ⊆ K) →
      ∀ (s t : ClosedTime a c), s.val < t.val →
      (∀ x ∈ D, φ (x,t.val) = 0) →
      (∀ᵐ x ∂spatialMeasure D, 1 ≤ P s x) →
      let μ := cylinderMeasure D s.val t.val
      let W := fun z => v z^(e-1)*‖G z‖^p.val*φ z^p.val
      let B := fun z => v z^(p.val-1+e)*‖testSpatialGradient φ z‖^p.val
      let E := fun x => (P s x)^(1+e)*φ (x,s.val)^p.val/(1+e)
      let T := fun z => v z^(1+e)*φ z^(p.val-1)*|testTimeDerivative φ z|
      Integrable W μ ∧ Integrable B μ ∧ Integrable T μ ∧
        (∫ x in D, E x) + (ν/2) * |e| * (∫ z, W z ∂μ) ≤
          C * |e| ^ (1-p.val)*(∫ z, B z ∂μ) + (p.val/(1+e))*(∫ z, T z ∂μ) := by
  obtain ⟨C, hC, hbound⟩ := exists_cold_flux_upper_constant p hν hΛ
  refine ⟨C, hC, ?_⟩
  intro A _ D ho hb a c hac v G P hv hE hP hvr e he₀ he₁ φ hφ hcφ hφb hsφ s t hst htop hsP μ W B E T
  have he : 0 < 1+e := by linarith
  have hsub : μ ≤ cylinderMeasure D a c :=
    Measure.prod_mono le_rfl (Measure.restrict_mono (Ioo_subset_Ioo s.property.1 t.property.2) le_rfl)
  let μx := spatialMeasure D
  let : IsFiniteMeasure μx := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo s.val t.val) : Measure ℝ) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ :=
    inferInstanceAs (IsFiniteMeasure (μx.prod (volume.restrict (Ioo s.val t.val))))
  obtain ⟨K, hK⟩ := hvr
  have hrange := ae_mono hsub hK
  have hvmeas := (hE.value_memLp.mono_measure hsub).aestronglyMeasurable
  have hG := hE.gradient_memLp.mono_measure hsub
  have hη : ContDiff ℝ 1 (fun z => φ z^p.val) :=
    hφ.rpow_const_of_le (by simpa using p.one_lt.le)
  let η := fun z => φ z^p.val
  obtain ⟨B₀, hBK, hBD, hB₀⟩ := hsφ
  have hsη : ∃ K : Set (Space n), IsCompact K ∧ K ⊆ D ∧
      ∀ r ∈ Icc a c, tsupport (fun x => η (x,r)) ⊆ K := by
    refine ⟨B₀, hBK, hBD, fun r hr => ?_⟩
    apply (closure_minimal _ (isClosed_tsupport (fun x => φ (x,r)))).trans (hB₀ r hr)
    intro x hx
    apply subset_tsupport
    intro hz
    exact hx (by simp only [η, hz, Real.zero_rpow p.pos.ne'])
  obtain ⟨N, J, M, L, hN, hJ, hder, hNM, hNJ⟩ := exists_negative_power_test he₀ he₁
  have Hend := Internal.source_le_renormalized_path_endpoints (ν := ν) (Λ := Λ) hn hp ho hb hac P hv hE hP
    hη (fun z => Real.rpow_nonneg (hφb z).1 _) hsη hN hJ hder
    (fun r => (hNM r).1) (fun r => (hNM r).2.1) (fun r => (hNM r).2.2) hst
  dsimp only at Hend
  obtain ⟨hTi, hFi, _, hsign⟩ := Hend
  have htopE : (∫ x in D, η (x,t.val) * J (P t x)) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    rw [show η (x,t.val) = 0 by simp only [η, htop x hx, Real.zero_rpow p.pos.ne'], zero_mul]
  have hstartE : (∫ x in D, η (x,s.val) * J (P s x)) = ∫ x in D, E x := by
    apply integral_congr_ae
    filter_upwards [hsP] with x hx
    rw [(hNJ (P s x) hx).2.2]
    simp only [η, E]
    ring
  have hdη (z : Space n × ℝ) :
      testTimeDerivative η z =
        (p.val*φ z^(p.val-1))*testTimeDerivative φ z ∧
      testSpatialGradient η z = (p.val*φ z^(p.val-1)) • testSpatialGradient φ z := by
    have h := (hφ.differentiable (by simp) z).hasFDerivAt.rpow_const
      (p := p.val) (Or.inr p.one_lt.le)
    constructor
    · simp only [testTimeDerivative, h.fderiv, smul_apply, smul_eq_mul, η]
    · apply PiLp.ext
      intro i
      simp only [testSpatialGradient, h.fderiv, smul_apply, smul_eq_mul,
        HilbertVec.ofVec, PiLp.toLp_apply, PiLp.smul_apply, η]
  have hpow (d : ℝ) : MemLp (fun z => v z^d) ⊤ μ := by
    refine MemLp.of_bound (hvmeas.aemeasurable.pow_const d).aestronglyMeasurable (max 1 (K^d)) ?_
    filter_upwards [hrange] with z hz
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hz.1) _)]
    rcases le_or_gt 0 d with hd | hd
    · exact (Real.rpow_le_rpow (zero_le_one.trans hz.1) hz.2 hd).trans (le_max_right _ _)
    · apply le_trans _ (le_max_left _ _)
      simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos one_pos hz.1 hd.le
  have hφm (d : ℝ) (hd : 0 ≤ d) : MemLp (fun z => φ z^d) ⊤ μ :=
    MemLp.of_bound (hφ.continuous.aemeasurable.pow_const d).aestronglyMeasurable 1 (Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hφb z).1 _)]
        exact Real.rpow_le_one (hφb z).1 (hφb z).2 hd)
  have hGp : Integrable (fun z => ‖G z‖^p.val) μ := by
    simpa only [p.q_toReal] using hG.integrable_norm_rpow (by
      exact (ENNReal.ofReal_pos.mpr p.pos).ne') ENNReal.ofReal_ne_top
  have hW : Integrable W μ := by
    exact (hGp.mul_of_top_left (hpow (e-1))).mul_of_top_left (hφm p.val p.pos.le) |>.congr
      (Eventually.of_forall fun z => by simp only [W, Pi.mul_apply]; ring)
  have hDφ' : MemLp (testSpatialGradient φ) p.q μ :=
    (continuous_testSpatialGradient_C1 hφ).memLp_of_hasCompactSupport
      (Equation.Internal.LocalEnergy.Weak.Renormalized.hasCompactSupport_testSpatialGradient hcφ)
  have hDφp : Integrable (fun z => ‖testSpatialGradient φ z‖^p.val) μ := by
    simpa only [p.q_toReal] using hDφ'.integrable_norm_rpow
      (ENNReal.ofReal_pos.mpr p.pos).ne' ENNReal.ofReal_ne_top
  have hB : Integrable B μ := (hDφp.mul_of_top_left (hpow _)).congr
    (Eventually.of_forall fun z => by simp only [B, Pi.mul_apply]; ring)
  have htφ : MemLp (testTimeDerivative φ) ⊤ μ :=
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hcφ.fderiv_apply ℝ (0,1))
  have hT : Integrable T μ := by
    apply ((htφ.norm.integrable le_top).mul_of_top_left (hpow (1+e))).mul_of_top_left
      (hφm (p.val-1) (sub_nonneg.mpr p.one_lt.le)) |>.congr
    exact Eventually.of_forall fun z => by simp only [T, Real.norm_eq_abs, Pi.mul_apply]; ring
  have hm : μ ≤ volume := by
    change cylinderMeasure D s.val t.val ≤ volume
    rw [show cylinderMeasure D s.val t.val = volume.restrict (spaceTimeCylinder D s.val t.val)
      from Measure.prod_restrict D (Ioo s.val t.val)]
    exact Measure.restrict_le_self
  have hFle : ∀ᵐ z ∂μ,
      inner ℝ (A z (G z)) (nonlinearGradient η N v G z) ≤
        (-(ν/2)*|e|)*W z + (C * |e| ^ (1-p.val))*B z := by
    filter_upwards [hrange, ae_flux_bounds p (ν := ν) (Λ := Λ) A hm] with z hz hA
    have h := hNJ (v z) hz.1
    rw [nonlinearGradient, h.1, h.2.1, (hdη z).2, smul_smul]
    have h₁ : η z * (e * v z^(e-1)) = e * v z^(e-1) * φ z^p.val := by
      dsimp only [η]; ring
    rw [h₁, mul_left_comm (v z^e), ← mul_assoc]
    obtain ⟨hcoer, hgrowth⟩ := hA (G z) (testSpatialGradient φ z)
    exact hbound (A z (G z)) (G z) (testSpatialGradient φ z) e (v z) (φ z)
      he₁ (zero_lt_one.trans_le hz.1) (hφb z).1 hcoer hgrowth
  have hTle : ∀ᵐ z ∂μ,
      -(J (v z) * testTimeDerivative η z) ≤ (p.val/(1+e))*T z := by
    filter_upwards [hrange] with z hz
    rw [(hNJ (v z) hz.1).2.2, (hdη z).1]
    have heq : -(v z^(1+e)/(1+e) *
        (p.val*φ z^(p.val-1)*testTimeDerivative φ z)) =
        (p.val/(1+e)*v z^(1+e)*φ z^(p.val-1)) * (-testTimeDerivative φ z) := by ring
    rw [heq]
    change _ ≤ (p.val/(1+e))*(v z^(1+e)*φ z^(p.val-1)*|testTimeDerivative φ z|)
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (neg_le_abs _)
      (mul_nonneg (mul_nonneg (div_nonneg p.pos.le he.le)
        (Real.rpow_nonneg (zero_le_one.trans hz.1) _)) (Real.rpow_nonneg (hφb z).1 _))
  have hf := integral_mono_ae hFi
    ((hW.const_mul (-(ν/2)*|e|)).add (hB.const_mul (C * |e| ^ (1-p.val)))) hFle
  have ht := integral_mono_ae hTi.neg (hT.const_mul (p.val/(1+e))) hTle
  simp only [Pi.zero_apply, zero_mul, integral_zero] at hsign
  rw [htopE, hstartE] at hsign
  simp only [Pi.add_apply] at hf
  rw [integral_add (hW.const_mul (-(ν/2)*|e|)) (hB.const_mul (C * |e| ^ (1-p.val))),
    integral_const_mul, integral_const_mul] at hf
  change (∫ z, -(J (v z) * testTimeDerivative η z) ∂μ) ≤
    ∫ z, (p.val/(1+e))*T z ∂μ at ht
  rw [integral_neg, integral_const_mul] at ht
  exact ⟨hW, hB, hT, by linarith only [hsign, hf, ht]⟩

open Regularity.Internal.LocalEnergy.Degenerate
  (cold_transformed_power_parameters exists_cold_gn_subcritical_exponent
    exists_transformed_w10_slices_common_support cold_parabolic_gn_zeroTrace_real
    cold_transformed_gradient_power cold_transformed_cutoff_gradient_power)

/-- The parabolic Sobolev gain in the cold branch of `eq:weak-harnack`.
It converts the literal weighted energy and weighted slice moment into
the next power of the shifted state. -/
theorem exists_cold_moment_gain (n : ℕ) (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val)
    (e : ℝ) (he₀ : -1 < e) (he₁ : e < 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : Set (Space n)), IsOpen D → Bornology.IsBounded D →
      ∀ (a c : ℝ), a < c → ∀ (v : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
      HasEnergyOn p D a c v G →
      (∃ L, ∀ᵐ z ∂cylinderMeasure D a c, 1 ≤ v z ∧ v z ≤ L) →
      ∀ (φ : Space n × ℝ → ℝ), ContDiff ℝ 1 φ →
      (∀ z, 0 ≤ φ z ∧ φ z ≤ 1) →
      (∃ K : Set (Space n), IsCompact K ∧ K ⊆ D ∧
        ∀ r ∈ Ioo a c, tsupport (fun x => φ (x,r)) ⊆ K) →
      ∀ (D' : Set (Space n)) (s t : ℝ), MeasurableSet D' → D' ⊆ D → a ≤ s → t ≤ c →
      (∀ z ∈ spaceTimeCylinder D' s t, φ z = 1) →
      let μ := cylinderMeasure D a c
      let S := essSup (fun τ => ∫⁻ x in D,
        ENNReal.ofReal (v (x,τ)^(1+e)*φ (x,τ)^p.val)) (volume.restrict (Ioo a c))
      let W := ∫⁻ z, ENNReal.ofReal (v z^(e-1)*‖G z‖^p.val*φ z^p.val) ∂μ
      let B := ∫⁻ z, ENNReal.ofReal (v z^(p.val-1+e)*‖testSpatialGradient φ z‖^p.val) ∂μ
      (∫⁻ z in spaceTimeCylinder D' s t, ENNReal.ofReal (v z^(p.val-1+p.val/n+(1+p.val/n)*e))) ≤
        ENNReal.ofReal C * (W+B) * S^(p.val/(n:ℝ)) := by
  let α := p.val-1+e
  let β := p.val*α/(1+e)
  let d := p.val*(1+e)/α
  let κ := 1+p.val*(1+e)/((n:ℝ)*α)
  obtain ⟨hα, hβ, hd, hd₂, heα, heβ, _, _, hq, hq'⟩ :=
    cold_transformed_power_parameters n hn p hp e he₀ he₁
  change 0 < α at hα
  change 1 < β/p.val at hβ
  change 0 < d at hd
  change d < 2 at hd₂
  change α/p.val*d = 1+e at heα
  change β/p.val*d = p.val at heβ
  change κ*α = p.val-1+p.val/n+(1+p.val/n)*e at hq
  change κ*p.val = p.val+p.val*d/n at hq'
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hcα : 0 < α/p.val := div_pos hα p.pos
  have hcβ : 0 < β/p.val := zero_lt_one.trans hβ
  have hβp : p.val ≤ β := (le_div_iff₀ p.pos).mp hβ.le |>.trans_eq' (one_mul _)
  have hκp : 0 ≤ κ*p.val := by rw [hq']; positivity
  obtain ⟨r, hr₁, hrP, hrN, hrT⟩ := exists_cold_gn_subcritical_exponent n hn p hp
  let C₀ := (((SNormLESNormFDerivOfEqConst ℝ (volume : Measure (Space n)) r : ℝ≥0∞) *
    (n:ℝ≥0∞)*ENNReal.ofReal ((p.val+2*p.val/(n:ℝ))/(r*(n:ℝ)/((n:ℝ)-r)))+1)^p.val).toReal
  let C₁ := (2:ℝ)^(p.val-1)*((α/p.val)^p.val+(β/p.val)^p.val+1)
  have hC₁ : 0 < C₁ := by positivity
  have hC₀ : 0 < C₀ := by
    have h := (cold_parabolic_gn_zeroTrace_real hn p hp (D := ∅) isOpen_empty
      Bornology.isBounded_empty r hr₁ hrP hrN hrT d hd hd₂.le 0 le_rfl
      (0 : Measure ℝ) (fun _ _ => 0) (fun _ _ => 0)
      (by simp) (by simp) (by simp)).1
    exact h
  refine ⟨C₀*C₁, mul_pos hC₀ hC₁, ?_⟩
  intro D hD hb a c hac v G hE hV φ hφ hφb hsφ D' s t hmD' hD' has htc hone μ S W B
  let μx := spatialMeasure D
  let μt := volume.restrict (Ioo a c)
  let w (z : Space n × ℝ) := v z^(α/p.val)*φ z^(β/p.val)
  let g (z : Space n × ℝ) :=
    ((α/p.val)*v z^(α/p.val-1)*φ z^(β/p.val)) • G z +
    ((β/p.val)*v z^(α/p.val)*φ z^(β/p.val-1)) • testSpatialGradient φ z
  obtain ⟨L, hL⟩ := hV
  obtain ⟨K, hcK, hKD, hK⟩ := hsφ
  have hlocal : Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p D a c v G :=
    ⟨hE.value_memLp.aestronglyMeasurable, hE.gradient_memLp.aestronglyMeasurable, fun U _ _ hUD b t hab hbt htc =>
      HasEnergyOn.Internal.restrict hE (subset_closure.trans hUD) (Ioo_subset_Ioo hab.le htc.le)⟩
  have hslices := exists_transformed_w10_slices_common_support hn p hp hlocal hac hD subset_rfl
    hcK hKD he₀ he₁ hL hφ.contDiffOn (fun x t _ => (hφb (x,t)).1) hK
  have hβeq : β/p.val = α/(1+e) := by dsimp only [β]; field_simp
  have hslices' : ∀ᵐ τ ∂μt, ∃ f : W10pFunction D p.q,
      (fun x => w (x,τ)) =ᵐ[μx] f.toFun ∧
      (fun x => g (x,τ)) =ᵐ[μx] (fun x => HilbertVec.ofVec (f.grad x)) := by
    dsimp only [w, g, α] at *
    simpa only [hβeq, α] using hslices
  have hwB : ∀ᵐ z ∂μ, 0 ≤ w z ∧ w z ≤ (max L 1)^(α/p.val) := by
    filter_upwards [hL] with z hz
    have hv0 := zero_le_one.trans hz.1
    have hφ0 := (hφb z).1
    exact ⟨mul_nonneg (Real.rpow_nonneg hv0 _) (Real.rpow_nonneg hφ0 _),
      (mul_le_of_le_one_right (Real.rpow_nonneg hv0 _) (Real.rpow_le_one hφ0
        (hφb z).2 hcβ.le)).trans
        (Real.rpow_le_rpow hv0 (hz.2.trans (le_max_left _ _)) hcα.le)⟩
  have hwd : (fun τ => ∫⁻ x, ‖w (x,τ)‖ₑ ^ d ∂μx) =ᵐ[μt]
      (fun τ => ∫⁻ x, ENNReal.ofReal (v (x,τ)^(1+e)*φ (x,τ)^p.val) ∂μx) := by
    filter_upwards [Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hL] with τ hτ
    apply lintegral_congr_ae
    filter_upwards [hτ] with x hx
    have hv0 := zero_le_one.trans hx.1
    have hφ0 := (hφb (x,τ)).1
    have hw0 : 0 ≤ w (x,τ) :=
      mul_nonneg (Real.rpow_nonneg hv0 _) (Real.rpow_nonneg hφ0 _)
    rw [Real.enorm_eq_ofReal hw0]
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hd.le]
    dsimp only [w]
    rw [Real.mul_rpow (Real.rpow_nonneg hv0 _) (Real.rpow_nonneg hφ0 _),
      ← Real.rpow_mul hv0, ← Real.rpow_mul hφ0, heα, heβ]
  have hSf : S ≠ ⊤ := by
    let C : ℝ≥0∞ := ENNReal.ofReal ((max L 1)^(1+e))
    refine ne_top_of_le_ne_top (b := C * volume D)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hb.measure_lt_top (μ := volume)).ne) ?_
    refine essSup_le_of_ae_le _ ?_
    filter_upwards [Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hL] with τ hτ
    calc
      _ ≤ ∫⁻ _ : Space n, C ∂μx := by
        apply lintegral_mono_ae
        filter_upwards [hτ] with x hx
        apply ENNReal.ofReal_le_ofReal
        exact (mul_le_of_le_one_right (Real.rpow_nonneg (zero_le_one.trans hx.1) _)
          (Real.rpow_le_one (hφb (x,τ)).1 (hφb (x,τ)).2 p.pos.le)).trans
          (Real.rpow_le_rpow (zero_le_one.trans hx.1) (hx.2.trans (le_max_left _ _)) (by linarith))
      _ = C * volume D := by rw [lintegral_const]; simp only [μx, spatialMeasure, Measure.restrict_apply_univ]
  have hsup : essSup (fun τ => ∫⁻ x, ‖w (x,τ)‖ₑ ^ d ∂μx) μt = S :=
    essSup_congr_ae hwd
  have hG := (cold_parabolic_gn_zeroTrace_real hn p hp hD hb r hr₁ hrP hrN hrT d hd hd₂.le
    ((max L 1)^(α/p.val)) (Real.rpow_nonneg (zero_le_one.trans (le_max_right _ _)) _)
    μt (fun τ x => w (x,τ)) (fun τ x => g (x,τ)) hslices'
    (Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hwB) (by rwa [hsup])).2
  have hvmeas := hE.value_memLp.aestronglyMeasurable.aemeasurable
  have hw : AEMeasurable w μ :=
    (hvmeas.pow_const _).mul (hφ.continuous.aemeasurable.pow_const _)
  have hdφ := continuous_testSpatialGradient_C1 hφ
  have hg : AEStronglyMeasurable g μ := by
    have hv (r : ℝ) : AEStronglyMeasurable (fun z => v z^r) μ :=
      (hvmeas.pow_const _).aestronglyMeasurable
    have hφ' (r : ℝ) : AEStronglyMeasurable (fun z => φ z^r) μ :=
      (hφ.continuous.aemeasurable.pow_const _).aestronglyMeasurable
    exact (((hv _).const_mul _).mul (hφ' _)).smul hE.gradient_memLp.aestronglyMeasurable |>.add
      ((((hv _).const_mul _).mul (hφ' _)).smul hdφ.aestronglyMeasurable)
  rw [← hq', hsup, ← lintegral_prod_symm _ (hw.enorm.pow_const _),
    ← lintegral_prod_symm _ (hg.enorm.pow_const _)] at hG
  have hpoint : ∀ᵐ z ∂μ, ‖g z‖ₑ^p.val ≤ ENNReal.ofReal C₁ *
      (ENNReal.ofReal (v z^(e-1)*‖G z‖^p.val*φ z^p.val) +
        ENNReal.ofReal (v z^α*‖testSpatialGradient φ z‖^p.val)) := by
    filter_upwards [hL] with z hz
    have hv0 := zero_le_one.trans hz.1
    have hφ0 := (hφb z).1
    let x := ((α/p.val)*v z^(α/p.val-1)*φ z^(β/p.val)) • G z
    let y := ((β/p.val)*v z^(α/p.val)*φ z^(β/p.val-1)) • testSpatialGradient φ z
    have hx : ‖x‖^p.val ≤ (α/p.val)^p.val*(v z^(e-1)*‖G z‖^p.val*φ z^p.val) := by
      dsimp only [x]
      have hc : 0 ≤ (α/p.val)*v z^(α/p.val-1)*φ z^(β/p.val) :=
        mul_nonneg (mul_nonneg hcα.le (Real.rpow_nonneg hv0 _)) (Real.rpow_nonneg hφ0 _)
      rw [norm_smul, Real.norm_of_nonneg hc, Real.mul_rpow hc (norm_nonneg _)]
      change (((p.val-1+e)/p.val)*v z^((p.val-1+e)/p.val-1)*φ z^(β/p.val))^p.val * _ ≤ _
      rw [cold_transformed_gradient_power p e β (v z) (φ z) hp he₀ hv0 hφ0]
      calc
        _ = ((α/p.val)^p.val*v z^(e-1)*‖G z‖^p.val)*φ z^β := by ring
        _ ≤ _ := by
          rw [← mul_assoc, ← mul_assoc]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge' hφ0 (hφb z).2 p.pos.le hβp) (by positivity)
    have hy : ‖y‖^p.val ≤ (β/p.val)^p.val*(v z^α*‖testSpatialGradient φ z‖^p.val) := by
      dsimp only [y]
      rw [norm_smul, Real.norm_of_nonneg (by positivity), Real.mul_rpow (by positivity) (norm_nonneg _),
        cold_transformed_cutoff_gradient_power p α β (v z) (φ z) (p.pos.le.trans hβp) hv0 hφ0]
      have hh := Real.rpow_le_one hφ0 (hφb z).2 (sub_nonneg.mpr hβp)
      calc
        _ ≤ (β/p.val)^p.val*v z^α*1*‖testSpatialGradient φ z‖^p.val :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by positivity)) (by positivity)
        _ = _ := by ring
    let I := v z^(e-1)*‖G z‖^p.val*φ z^p.val
    let J := v z^α*‖testSpatialGradient φ z‖^p.val
    have hI : 0 ≤ I := by dsimp only [I]; positivity
    have hJ : 0 ≤ J := by dsimp only [J]; positivity
    have hxy : ‖g z‖ₑ^p.val ≤ ENNReal.ofReal ((2:ℝ)^(p.val-1)) *
        (ENNReal.ofReal (‖x‖^p.val) + ENNReal.ofReal (‖y‖^p.val)) := by
      change ‖x+y‖ₑ ^ p.val ≤ _
      rw [← ENNReal.ofReal_rpow_of_nonneg (by norm_num) (sub_nonneg.mpr p.one_lt.le),
        ENNReal.ofReal_ofNat, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) p.pos.le,
        ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) p.pos.le, ofReal_norm, ofReal_norm]
      exact (ENNReal.rpow_le_rpow (enorm_add_le _ _) p.pos.le).trans
        (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ p.one_lt.le)
    have he : (α/p.val)^p.val*I + (β/p.val)^p.val*J ≤
        ((α/p.val)^p.val+(β/p.val)^p.val+1)*(I+J) := by
      have h₁ : 0 ≤ (α/p.val)^p.val*J := by positivity
      have h₂ : 0 ≤ (β/p.val)^p.val*I := by positivity
      linarith only [h₁, h₂, hI, hJ]
    have hI' : 0 ≤ (α/p.val)^p.val * I := mul_nonneg (Real.rpow_nonneg hcα.le _) hI
    have hJ' : 0 ≤ (β/p.val)^p.val * J := mul_nonneg (Real.rpow_nonneg hcβ.le _) hJ
    have hZ : ENNReal.ofReal (‖x‖^p.val) + ENNReal.ofReal (‖y‖^p.val) ≤
        ENNReal.ofReal ((α/p.val)^p.val*I + (β/p.val)^p.val*J) := by
      rw [ENNReal.ofReal_add hI' hJ']
      exact add_le_add (ENNReal.ofReal_le_ofReal hx) (ENNReal.ofReal_le_ofReal hy)
    refine hxy.trans (mul_le_mul' le_rfl (hZ.trans (ENNReal.ofReal_le_ofReal he))) |>.trans_eq ?_
    dsimp only [C₁]
    rw [← ENNReal.ofReal_add hI hJ, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hG' := lintegral_mono_ae hpoint
  let I := fun z : Space n × ℝ => ENNReal.ofReal (v z^(e-1)*‖G z‖^p.val*φ z^p.val)
  let J := fun z : Space n × ℝ => ENNReal.ofReal (v z^α*‖testSpatialGradient φ z‖^p.val)
  have hI : AEMeasurable I μ := ((hvmeas.pow_const _).mul
    (hE.gradient_memLp.aestronglyMeasurable.aemeasurable.norm.pow_const _)|>.mul
      (hφ.continuous.aemeasurable.pow_const _)).ennreal_ofReal
  have hJ : AEMeasurable J μ := ((hvmeas.pow_const _).mul
    (hdφ.aemeasurable.norm.pow_const _)).ennreal_ofReal
  change (∫⁻ z, ‖g z‖ₑ^p.val ∂μ) ≤ ∫⁻ z, ENNReal.ofReal C₁ * (I z + J z) ∂μ at hG'
  have he : AEMeasurable (fun z => I z + J z) μ := hI.add hJ
  rw [lintegral_const_mul'' _ he, lintegral_add_left' hI] at hG'
  have hsub : volume.restrict (spaceTimeCylinder D' s t) ≤ μ := by
    change _ ≤ cylinderMeasure D a c
    rw [show cylinderMeasure D a c = volume.restrict (spaceTimeCylinder D a c) from Measure.prod_restrict _ _]
    exact Measure.restrict_mono (Set.prod_mono hD' (Ioo_subset_Ioo has htc)) le_rfl
  have hhigh : (∫⁻ z, ‖w z‖ₑ^(κ*p.val) ∂μ) ≤
      ENNReal.ofReal C₀ * (∫⁻ z, ‖g z‖ₑ^p.val ∂μ) * S^(p.val/(n:ℝ)) := hG
  calc
    _ ≤ ∫⁻ z, ‖w z‖ₑ^(κ*p.val) ∂μ := by
      calc
        _ = ∫⁻ z in spaceTimeCylinder D' s t, ‖w z‖ₑ^(κ*p.val) := by
          apply lintegral_congr_ae
          have ha : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D' s t), φ z = 1 := by
            exact (ae_restrict_mem (hmD'.prod measurableSet_Ioo)).mono hone
          filter_upwards [ae_mono hsub hL, ha] with z hz hφz
          have hw₀ : 0 ≤ w z := mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hz.1) _)
            (Real.rpow_nonneg (hφb z).1 _)
          rw [Real.enorm_eq_ofReal hw₀, ENNReal.ofReal_rpow_of_nonneg hw₀ hκp]
          dsimp only [w]
          rw [Regularity.Internal.LocalEnergy.Degenerate.cold_transformed_inner_power p α β κ _
            (φ z) (zero_le_one.trans hz.1) hφz, hq]
        _ ≤ _ := lintegral_mono' hsub le_rfl
    _ ≤ _ := hhigh.trans (by
      have H := mul_le_mul' (mul_le_mul' (le_rfl (a := ENNReal.ofReal C₀)) hG')
        (le_rfl (a := S^(p.val/(n:ℝ))))
      rw [← mul_assoc, ← ENNReal.ofReal_mul hC₀.le] at H
      exact H)

/-- Uniform-in-time cold energy for the negative test in `eq:weak-harnack`.
The actual energy density and the spatial slice bound follow from the
same testing window, with the time cutoff zero at its top. -/
private theorem exists_cold_energy_window (n : ℕ) (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val)
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) (e : ℝ) (he₀ : -1 < e) (he₁ : e < 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
      (D : Set (Space n)) (_ho : IsOpen D) (_hb : Bornology.IsBounded D)
      (a c : ℝ) (_hac : a < c)
      (v : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) (P : HPath D a c),
      IsWeakSupersolutionWith p A (spaceTimeCylinder D a c) v G →
      HasEnergyOn p D a c v G →
      (∀ᵐ r ∂timeMeasure a c, IsIdentifiedSlice v P (Time.toClosed r)) →
      (∃ K : ℝ, ∀ᵐ z ∂cylinderMeasure D a c, 1 ≤ v z ∧ v z ≤ K) →
      ∀ φ : Space n × ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      (∀ z, 0 ≤ φ z ∧ φ z ≤ 1) →
      (∃ K : Set (Space n), IsCompact K ∧ K ⊆ D ∧
        ∀ r ∈ Icc a c, tsupport (fun x => φ (x,r)) ⊆ K) →
      (∀ x ∈ D, φ (x,c) = 0) →
      let μ := cylinderMeasure D a c
      let S := essSup (fun τ => ∫⁻ x in D,
        ENNReal.ofReal (v (x,τ)^(1+e)*φ (x,τ)^p.val)) (volume.restrict (Ioo a c))
      let W := ∫⁻ z, ENNReal.ofReal (v z^(e-1)*‖G z‖^p.val*φ z^p.val) ∂μ
      let B := ∫⁻ z, ENNReal.ofReal (v z^(p.val-1+e)*‖testSpatialGradient φ z‖^p.val) ∂μ
      let T := ∫⁻ z, ENNReal.ofReal (v z^(1+e)*φ z^(p.val-1)*|testTimeDerivative φ z|) ∂μ
      B ≠ ⊤ ∧ T ≠ ⊤ ∧ W ≤ ENNReal.ofReal C * (B+T) ∧ S ≤ ENNReal.ofReal C * (B+T) := by
  obtain ⟨C, hC, hEnergy⟩ := exists_cold_negative_power_energy n hn p hp hν hΛ
  let cG := (ν/2)*|e|
  let cB := C*|e|^(1-p.val)
  let cT := p.val/(1+e)
  have he : 0 < 1+e := by linarith
  have hcG : 0 < cG := mul_pos (by positivity) (abs_pos.mpr he₁.ne)
  have hcB : 0 < cB := mul_pos hC (Real.rpow_pos_of_pos (abs_pos.mpr he₁.ne) _)
  have hcT : 0 < cT := div_pos p.pos he
  let L := (cB+cT)*(cG⁻¹ + 1+e)
  have hL : 0 < L := mul_pos (add_pos hcB hcT) (by linarith [inv_pos.mpr hcG])
  refine ⟨L, hL, ?_⟩
  intro A _ D ho hb a c hac v G P hv hE hP hvr φ hφ hcφ hφb hsφ htop μ S W B T
  let μx := spatialMeasure D
  let μt := volume.restrict (Ioo a c)
  let : IsFiniteMeasure μx := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let r₀ : ClosedTime a c := ⟨a,left_mem_Icc.mpr hac.le⟩
  let r₁ : ClosedTime a c := ⟨c,right_mem_Icc.mpr hac.le⟩
  let w := fun z => v z^(e-1)*‖G z‖^p.val*φ z^p.val
  let b := fun z => v z^(p.val-1+e)*‖testSpatialGradient φ z‖^p.val
  let t := fun z => v z^(1+e)*φ z^(p.val-1)*|testTimeDerivative φ z|
  obtain ⟨K, hK⟩ := hvr
  have hvr' : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D a c), 1 ≤ v z := by
    rw [← show cylinderMeasure D a c = volume.restrict (spaceTimeCylinder D a c)
      from Measure.prod_restrict _ _]
    exact hK.mono fun _ hz => hz.1
  have hwpos : ∀ᵐ z ∂μ, 0 ≤ w z := hK.mono fun z hz => by
    dsimp only [w]
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hz.1) _)
      (Real.rpow_nonneg (norm_nonneg _) _)) (Real.rpow_nonneg (hφb z).1 _)
  have hbpos : ∀ᵐ z ∂μ, 0 ≤ b z := hK.mono fun z hz =>
    mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hz.1) _) (Real.rpow_nonneg (norm_nonneg _) _)
  have htpos : ∀ᵐ z ∂μ, 0 ≤ t z := hK.mono fun z hz => by
    dsimp only [t]
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hz.1) _)
      (Real.rpow_nonneg (hφb z).1 _)) (abs_nonneg _)
  have hfloor := Propagation.closed_path_floor hac P hP hvr'
  have H := hEnergy A D ho hb a c hac v G P hv hE hP ⟨K,hK⟩ e he₀ he₁ φ hφ hcφ hφb hsφ r₀ r₁ hac htop (hfloor r₀)
  obtain ⟨hwi, hbi, hti, hbound⟩ := H
  have hW : ENNReal.ofReal (∫ z, w z ∂μ) = W := ofReal_integral_eq_lintegral_ofReal hwi hwpos
  have hB : ENNReal.ofReal (∫ z, b z ∂μ) = B := ofReal_integral_eq_lintegral_ofReal hbi hbpos
  have hT : ENNReal.ofReal (∫ z, t z ∂μ) = T := ofReal_integral_eq_lintegral_ofReal hti htpos
  have hW₀ := integral_nonneg_of_ae hwpos
  have hB₀ := integral_nonneg_of_ae hbpos
  have hT₀ := integral_nonneg_of_ae htpos
  let E := fun r : ClosedTime a c => ∫ x in D, (P r x)^(1+e)*φ (x,r.val)^p.val/(1+e)
  have hE₀ (r : ClosedTime a c) : 0 ≤ E r := by
    apply integral_nonneg_of_ae
    filter_upwards [hfloor r] with x hx
    exact div_nonneg (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hx) _)
      (Real.rpow_nonneg (hφb _).1 _)) he.le
  let R := (∫ z, b z ∂μ) + ∫ z, t z ∂μ
  have hR : 0 ≤ R := add_nonneg hB₀ hT₀
  have hRe : ENNReal.ofReal R = B+T := by
    dsimp only [R]
    rw [ENNReal.ofReal_add hB₀ hT₀, hB, hT]
  have hcost : cB*(∫ z, b z ∂μ) + cT*(∫ z, t z ∂μ) ≤ (cB+cT)*R := by
    dsimp only [R]
    linarith only [mul_nonneg hcB.le hT₀, mul_nonneg hcT.le hB₀]
  have hG : ∫ z, w z ∂μ ≤ L*R := by
    change E r₀ + cG*(∫ z, w z ∂μ) ≤ _ at hbound
    have hh := (le_add_of_nonneg_left (hE₀ r₀)).trans (hbound.trans hcost)
    have h := (le_div_iff₀ hcG).mpr ((mul_comm cG _).symm ▸ hh)
    refine h.trans ?_
    dsimp only [L]
    rw [div_eq_mul_inv]
    linarith only [mul_nonneg (mul_nonneg (add_nonneg hcB.le hcT.le) he.le) hR]
  refine ⟨hB.symm ▸ ENNReal.ofReal_ne_top, hT.symm ▸ ENNReal.ofReal_ne_top, ?_, ?_⟩
  · rw [← hW, ← hRe, ← ENNReal.ofReal_mul hL.le]
    exact ENNReal.ofReal_le_ofReal hG
  · apply essSup_le_of_ae_le _
    have hi : ∀ᵐ τ ∂μt, ∀ h : τ ∈ Ioo a c, IsIdentifiedSlice v P (Time.toClosed ⟨τ,h⟩) :=
      (ae_restrict_iff_subtype measurableSet_Ioo).mpr (by
        filter_upwards [hP] with r hr
        intro h
        exact hr)
    filter_upwards [hi, Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hK,
      ae_restrict_mem (μ := volume) (s := Ioo a c) measurableSet_Ioo] with τ hτP hτv hτ
    let r : ClosedTime a c := Time.toClosed (⟨τ,hτ⟩ : Time a c)
    have h := hEnergy A D ho hb a c hac v G P hv hE hP ⟨K,hK⟩ e he₀ he₁ φ hφ hcφ hφb hsφ
      r r₁ hτ.2 htop (hfloor r)
    obtain ⟨hwi', hbi', hti', h⟩ := h
    let μ' := cylinderMeasure D τ c
    have hsub : μ' ≤ μ :=
      Measure.prod_mono le_rfl (Measure.restrict_mono (Ioo_subset_Ioo_left hτ.1.le) le_rfl)
    have hb' : (∫ z, b z ∂μ') ≤ ∫ z, b z ∂μ := integral_mono_measure hsub hbpos hbi
    have ht' : (∫ z, t z ∂μ') ≤ ∫ z, t z ∂μ := integral_mono_measure hsub htpos hti
    have hW' : 0 ≤ ∫ z, w z ∂μ' := integral_nonneg_of_ae (ae_mono hsub hwpos)
    have hh : E r ≤ (cB+cT)*R :=
      (le_add_of_nonneg_right (mul_nonneg hcG.le hW')).trans
        (h.trans ((add_le_add (mul_le_mul_of_nonneg_left hb' hcB.le)
          (mul_le_mul_of_nonneg_left ht' hcT.le)).trans hcost))
    let f := fun x => v (x,τ)^(1+e)*φ (x,τ)^p.val
    have hfi : Integrable f μx := by
      have hfm : AEStronglyMeasurable f μx := by
        have hPv : (fun x => v (x,τ)) =ᵐ[μx] (P r : Space n → ℝ) := hτP hτ
        exact ((((Lp.memLp (P r)).aestronglyMeasurable.congr hPv.symm).aemeasurable.pow_const _).aestronglyMeasurable).mul
          ((hφ.continuous.comp (continuous_id.prodMk continuous_const)).rpow_const
            (fun _ => Or.inr p.pos.le)).aestronglyMeasurable
      apply (integrable_const ((max K 1)^(1+e))).mono' hfm
      filter_upwards [hτv] with x hx
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hx.1) _)
        (Real.rpow_nonneg (hφb _).1 _))]
      exact (mul_le_of_le_one_right (Real.rpow_nonneg (zero_le_one.trans hx.1) _)
        (Real.rpow_le_one (hφb _).1 (hφb _).2 p.pos.le)).trans
        (Real.rpow_le_rpow (zero_le_one.trans hx.1) (hx.2.trans (le_max_left _ _)) he.le)
    have heq : E r = (∫ x, f x ∂μx)/(1+e) := by
      dsimp only [E]
      rw [← integral_div]
      apply integral_congr_ae
      filter_upwards [hτP hτ] with x hx
      change ((P r x)^(1+e)*φ (x,τ)^p.val)/(1+e) = f x/(1+e)
      rw [← hx]
      rfl
    have hM : (∫ x, f x ∂μx) ≤ L*R := by
      have h := (div_le_iff₀ he).mp (heq ▸ hh)
      dsimp only [L]
      linarith only [h, mul_nonneg (mul_nonneg (add_nonneg hcB.le hcT.le)
        (inv_nonneg.mpr hcG.le)) hR]
    rw [← hRe, ← ENNReal.ofReal_mul hL.le]
    change (∫⁻ x, ENNReal.ofReal (f x) ∂μx) ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal hfi]
    · exact ENNReal.ofReal_le_ofReal hM
    · filter_upwards [hτv] with x hx
      exact mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hx.1) _) (Real.rpow_nonneg (hφb _).1 _)

/-- A structural reverse Hölder step for `eq:weak-harnack`. The gain
from the actual weighted slice bound also gives the linear estimate used
at the seed exponent. -/
private theorem exists_cold_reverse_holder_step (n : ℕ) (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val)
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) (e : ℝ) (he₀ : -1 < e) (he₁ : e < 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
      (D : Set (Space n)) (_ho : IsOpen D) (_hb : Bornology.IsBounded D)
      (a c : ℝ) (_hac : a < c)
      (v : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) (P : HPath D a c),
      IsWeakSupersolutionWith p A (spaceTimeCylinder D a c) v G →
      HasEnergyOn p D a c v G →
      (∀ᵐ r ∂timeMeasure a c, IsIdentifiedSlice v P (Time.toClosed r)) →
      (∃ K : ℝ, ∀ᵐ z ∂cylinderMeasure D a c, 1 ≤ v z ∧ v z ≤ K) →
      ∀ φ : Space n × ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      (∀ z, 0 ≤ φ z ∧ φ z ≤ 1) →
      (∃ K : Set (Space n), IsCompact K ∧ K ⊆ D ∧
        ∀ r ∈ Icc a c, tsupport (fun x => φ (x,r)) ⊆ K) →
      (∀ x ∈ D, φ (x,c) = 0) →
      ∀ Kx Kt : ℝ, 0 ≤ Kx → 0 ≤ Kt →
      (∀ z, ‖testSpatialGradient φ z‖ ≤ Kx ∧ |testTimeDerivative φ z| ≤ Kt) →
      ∀ (D' : Set (Space n)) (s t : ℝ), MeasurableSet D' → D' ⊆ D → a ≤ s → t ≤ c →
      (∀ z ∈ spaceTimeCylinder D' s t, φ z = 1) →
      let μ := cylinderMeasure D a c
      let S := essSup (fun τ => ∫⁻ x in D,
        ENNReal.ofReal (v (x,τ)^(1+e)*φ (x,τ)^p.val)) (volume.restrict (Ioo a c))
      let J := ENNReal.ofReal (Kx^p.val+Kt) * ∫⁻ z, ENNReal.ofReal (v z^(p.val-1+e)) ∂μ
      let I := ∫⁻ z in spaceTimeCylinder D' s t,
        ENNReal.ofReal (v z^(p.val-1+p.val/n+(1+p.val/n)*e))
      (∫⁻ z in spaceTimeCylinder D' s t, ENNReal.ofReal (v z^(e-1)*‖G z‖^p.val)) ≤
        ENNReal.ofReal C * J ∧ S ≤ ENNReal.ofReal C * J ∧ I ≤ ENNReal.ofReal C * J * S^(p.val/(n:ℝ)) ∧
        I ≤ (ENNReal.ofReal C * J)^(1+p.val/(n:ℝ)) := by
  obtain ⟨CE, hCE, hEn⟩ := exists_cold_energy_window n hn p hp hν hΛ e he₀ he₁
  obtain ⟨CS, hCS, hGain⟩ := exists_cold_moment_gain n hn p hp e he₀ he₁
  let C := CE+CS*(CE+1)
  have hC : 0 < C := by positivity
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  refine ⟨C, hC, ?_⟩
  intro A _ D ho hb a c hac v G P hv hE hP hvr φ hφ hcφ hφb hsφ htop Kx Kt hKx hKt hgrad
    D' s t hmD' hD' has htc hone μ S J I
  let B := fun z => v z^(p.val-1+e)*‖testSpatialGradient φ z‖^p.val
  let T := fun z => v z^(1+e)*φ z^(p.val-1)*|testTimeDerivative φ z|
  let R := ∫⁻ z, ENNReal.ofReal (v z^(p.val-1+e)) ∂μ
  obtain ⟨_, _, hW, hS⟩ := hEn A D ho hb a c hac v G P hv hE hP hvr φ hφ hcφ hφb hsφ htop
  let W := ∫⁻ z, ENNReal.ofReal (v z^(e-1)*‖G z‖^p.val*φ z^p.val) ∂μ
  obtain ⟨L, hL⟩ := hvr
  have hRm : AEMeasurable (fun z => ENNReal.ofReal (v z^(p.val-1+e))) μ :=
    (hE.value_memLp.aestronglyMeasurable.aemeasurable.pow_const _).ennreal_ofReal
  have hB : (∫⁻ z, ENNReal.ofReal (B z) ∂μ) ≤ ENNReal.ofReal (Kx^p.val)*R := by
    rw [← lintegral_const_mul'' _ hRm]
    apply lintegral_mono_ae
    filter_upwards [hL] with z hz
    dsimp only [B]
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hKx _), mul_comm (Kx^p.val)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) (hgrad z).1 p.pos.le)
      (Real.rpow_nonneg (zero_le_one.trans hz.1) _))
  have hT : (∫⁻ z, ENNReal.ofReal (T z) ∂μ) ≤ ENNReal.ofReal Kt*R := by
    rw [← lintegral_const_mul'' _ hRm]
    apply lintegral_mono_ae
    filter_upwards [hL] with z hz
    dsimp only [T]
    rw [← ENNReal.ofReal_mul hKt, mul_comm Kt]
    apply ENNReal.ofReal_le_ofReal
    have H := Real.rpow_le_rpow_of_exponent_le hz.1 (show 1+e ≤ p.val-1+e by linarith)
    exact mul_le_mul ((mul_le_of_le_one_right (Real.rpow_nonneg (zero_le_one.trans hz.1) _)
      (Real.rpow_le_one (hφb z).1 (hφb z).2 (sub_nonneg.mpr p.one_lt.le))).trans H)
      (hgrad z).2 (abs_nonneg _) (Real.rpow_nonneg (zero_le_one.trans hz.1) _)
  have hR : (∫⁻ z, ENNReal.ofReal (B z) ∂μ) + (∫⁻ z, ENNReal.ofReal (T z) ∂μ) ≤ J := by
    apply (add_le_add hB hT).trans_eq
    change ENNReal.ofReal (Kx^p.val)*R + ENNReal.ofReal Kt*R =
      ENNReal.ofReal (Kx^p.val+Kt)*R
    rw [← add_mul, ← ENNReal.ofReal_add (Real.rpow_nonneg hKx _) hKt]
  have hS' : S ≤ ENNReal.ofReal C*J := hS.trans (mul_le_mul'
    (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (by positivity))) hR)
  have hG := hGain D ho hb a c hac v G hE ⟨L,hL⟩ φ hφ hφb
    (by obtain ⟨K,hK,hKD,hKs⟩ := hsφ; exact ⟨K,hK,hKD,fun r hr => hKs r (Ioo_subset_Icc_self hr)⟩)
    D' s t hmD' hD' has htc hone
  have hW' : W+(∫⁻ z, ENNReal.ofReal (B z) ∂μ) ≤ ENNReal.ofReal (CE+1)*J := by
    have hl := add_le_add (hW.trans (mul_le_mul' le_rfl hR)) (le_self_add.trans hR)
    apply hl.trans_eq
    rw [ENNReal.ofReal_add hCE.le zero_le_one, ENNReal.ofReal_one, add_mul, one_mul]
  have hI : I ≤ ENNReal.ofReal C * J * S^(p.val/(n:ℝ)) := by
    apply hG.trans
    have H := mul_le_mul' (mul_le_mul' (le_rfl (a := ENNReal.ofReal CS)) hW')
      (le_rfl (a := S^(p.val/(n:ℝ))))
    rw [← mul_assoc, ← ENNReal.ofReal_mul hCS.le] at H
    exact H.trans (mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal
      (le_add_of_nonneg_left hCE.le)) le_rfl) le_rfl)
  have hsub : volume.restrict (spaceTimeCylinder D' s t) ≤ μ := by
    change _ ≤ cylinderMeasure D a c
    rw [show cylinderMeasure D a c = volume.restrict (spaceTimeCylinder D a c)
      from Measure.prod_restrict _ _]
    exact Measure.restrict_mono (Set.prod_mono hD' (Ioo_subset_Ioo has htc)) le_rfl
  have hW'' : (∫⁻ z in spaceTimeCylinder D' s t, ENNReal.ofReal (v z^(e-1)*‖G z‖^p.val)) ≤ W := by
    calc
      _ = ∫⁻ z in spaceTimeCylinder D' s t, ENNReal.ofReal (v z^(e-1)*‖G z‖^p.val*φ z^p.val) := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem (hmD'.prod measurableSet_Ioo)] with z hz
        rw [hone z hz, Real.one_rpow, mul_one]
      _ ≤ _ := lintegral_mono' hsub le_rfl
  have hw : (∫⁻ z in spaceTimeCylinder D' s t,
      ENNReal.ofReal (v z^(e-1)*‖G z‖^p.val)) ≤ ENNReal.ofReal C * J :=
    hW''.trans (hW.trans (mul_le_mul'
      (ENNReal.ofReal_le_ofReal (show CE ≤ C from le_add_of_nonneg_right (by positivity))) hR))
  refine ⟨hw, hS', hI, hI.trans ?_⟩
  have hP₀ : (0 : ℝ) ≤ p.val/(n:ℝ) := by positivity
  rw [ENNReal.rpow_add_of_nonneg _ _ zero_le_one hP₀, ENNReal.rpow_one]
  exact mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hS' hP₀)

/-- Product cutoff for the normalized cold cylinders in `eq:weak-harnack`. -/
theorem exists_cold_nested_cutoffs :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (r R s t : ℝ), 0 < r → r < R → 0 < s → s < t →
      ∃ (K : Set (Space n)) (φ : Space n × ℝ → ℝ),
        IsCompact K ∧ K ⊆ quantitativePhysicalBall (0 : Space n) R ∧
        ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
        (∀ z, 0 ≤ φ z ∧ φ z ≤ 1) ∧
        (∀ τ, tsupport (fun x => φ (x,τ)) ⊆ K) ∧
        (∀ z ∈ quantitativePhysicalBall (0 : Space n) r ×ˢ Icc 0 s, φ z = 1) ∧
        (∀ x, φ (x,t) = 0) ∧
        (∀ z, ‖testSpatialGradient φ z‖ ≤ C/(R-r) ∧
          |testTimeDerivative φ z| ≤ C*(1+(t-s)⁻¹)) := by
  obtain ⟨C, hC, hcut⟩ := Propagation.exists_nested_ball_cutoffs
  obtain ⟨B, hB, hB'⟩ := Regularity.Internal.LocalEnergy.Moser.exists_transition_derivative_bound
  let L := C+B+1
  have hL : 0 < L := by linarith
  refine ⟨L, hL, ?_⟩
  intro n r R s t hr hrR hs hst
  obtain ⟨η, hη, hcη, hsη, hη01, hη1, hgrad⟩ := hcut (0 : Space n) hr hrR
  let a := fun x : ℝ => Real.smoothTransition (x+1)
  let b := fun x : ℝ => 1-Real.smoothTransition ((x-s)/(t-s))
  let θ := fun x => a x*b x
  have ha : ContDiff ℝ ∞ a := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hb : ContDiff ℝ ∞ b := contDiff_const.sub (Real.smoothTransition.contDiff.comp (by fun_prop))
  have hθ : ContDiff ℝ ∞ θ := ha.mul hb
  have ha₀ (x : ℝ) : 0 ≤ a x ∧ a x ≤ 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hb₀ (x : ℝ) : 0 ≤ b x ∧ b x ≤ 1 := ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
    sub_le_self _ (Real.smoothTransition.nonneg _)⟩
  have hθ₀ (x : ℝ) : 0 ≤ θ x ∧ θ x ≤ 1 :=
    ⟨mul_nonneg (ha₀ x).1 (hb₀ x).1, mul_le_one₀ (ha₀ x).2 (hb₀ x).1 (hb₀ x).2⟩
  have hθ₁ (x : ℝ) (hx : x ∈ Icc 0 s) : θ x = 1 := by
    have H₁ : a x = 1 := Real.smoothTransition.one_of_one_le (by linarith [hx.1])
    have H₂ : b x = 1 := sub_eq_self.mpr <| Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx.2) (sub_nonneg.mpr hst.le))
    change a x * b x = 1
    rw [H₁, H₂, mul_one]
  have htop (x : ℝ) (hx : t ≤ x) : θ x = 0 := by
    have H : b x = 0 := sub_eq_zero.mpr (Real.smoothTransition.one_of_one_le
      ((le_div_iff₀ (sub_pos.mpr hst)).mpr (by linarith))).symm
    change a x * b x = 0
    rw [H, mul_zero]
  have hcθ : HasCompactSupport θ := by
    apply HasCompactSupport.of_support_subset_isCompact (K := Icc (-1:ℝ) t) isCompact_Icc
    intro x hx
    refine ⟨?_, le_of_not_gt (fun h => hx (htop x h.le))⟩
    by_contra! h
    exact hx (show a x * b x = 0 by
      rw [show a x = 0 from Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul])
  let φ := productTest η θ
  have hφ := contDiff_productTest hη hθ
  have hcφ := hasCompactSupport_productTest hcη hcθ
  refine ⟨tsupport η, φ, hcη.isCompact, hsη, hφ, hcφ, ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    exact ⟨mul_nonneg (hη01 _).1 (hθ₀ _).1, mul_le_one₀ (hη01 _).2 (hθ₀ _).1 (hθ₀ _).2⟩
  · intro τ
    apply closure_minimal _ (isClosed_tsupport η)
    intro x hx
    exact subset_tsupport η (mul_ne_zero_iff.mp hx).1
  · intro z hz
    change η z.1 * θ z.2 = 1
    rw [hη1 _ hz.1, hθ₁ _ hz.2, mul_one]
  · intro x
    change η x * θ t = 0
    rw [htop _ le_rfl, mul_zero]
  · intro z
    constructor
    · rw [productTest_spatialGradient hη hθ, norm_smul, Real.norm_of_nonneg (hθ₀ _).1]
      exact ((mul_le_of_le_one_left (norm_nonneg _) (hθ₀ _).2).trans (hgrad z.1)).trans
        (div_le_div_of_nonneg_right (by dsimp only [L]; linarith) (sub_nonneg.mpr hrR.le))
    · have hda (x : ℝ) : |deriv a x| ≤ B := by
        have h := ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) (x+1)).hasDerivAt.comp x
          ((hasDerivAt_id x).add_const 1)
        have he : deriv a x = deriv Real.smoothTransition (x+1) := by
          simpa only [a, Function.comp_def, mul_one, id_eq] using h.deriv
        rw [he]
        exact hB' _
      have hdb (x : ℝ) : |deriv b x| ≤ B*(t-s)⁻¹ := by
        have h := ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) ((x-s)/(t-s))).hasDerivAt.comp x
          (((hasDerivAt_id x).sub_const s).div_const (t-s))
        have he : deriv b x = -(deriv Real.smoothTransition ((x-s)/(t-s))*(t-s)⁻¹) := by
          simpa only [b, Function.comp_apply, one_div, id_eq] using (h.const_sub 1).deriv
        rw [he, abs_neg, abs_mul, abs_of_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hst.le))]
        exact mul_le_mul_of_nonneg_right (hB' _) (by positivity)
      have hdθ (x : ℝ) : |deriv θ x| ≤ B*(1+(t-s)⁻¹) := by
        have h := ((ha.differentiable (by simp) x).hasDerivAt.mul
          (hb.differentiable (by simp) x).hasDerivAt).deriv
        change deriv θ x = _ at h
        rw [h]
        apply (abs_add_le ..).trans
        rw [abs_mul, abs_mul, abs_of_nonneg (ha₀ _).1, abs_of_nonneg (hb₀ _).1, mul_add, mul_one]
        exact add_le_add
          ((mul_le_of_le_one_right (abs_nonneg _) (hb₀ x).2).trans (hda x))
          ((mul_le_of_le_one_left (abs_nonneg _) (ha₀ x).2).trans (hdb x))
      rw [productTest_timeDerivative hη hθ, abs_mul, abs_of_nonneg (hη01 _).1]
      exact ((mul_le_of_le_one_left (abs_nonneg _) (hη01 _).2).trans (hdθ _)).trans
        (mul_le_mul_of_nonneg_right (by dsimp only [L]; linarith) (by positivity))

/-- The cold reverse Hölder step through the open bottom at time zero in
`eq:weak-harnack`. The radii and time tops may shrink independently. -/
theorem exists_cold_nested_window_step (n : ℕ) (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val)
    (hpE : IsEnergyExponent n p) {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ)
    (e : ℝ) (he₀ : -1 < e) (he₁ : e < 0) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
      (v : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
      let U := spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) 8) 0 ((2:ℝ)^p.val)
      IsPathWeakSupersolution hn p hpE A U v G →
      (∃ L, ∀ᵐ z ∂volume.restrict U, 1 ≤ v z ∧ v z ≤ L) →
      ∀ r R s t : ℝ, 0 < r → r < R → R ≤ 2 → 0 < s → s < t → t < (2:ℝ)^p.val →
      let S := essSup (fun τ => ∫⁻ x in quantitativePhysicalBall (0 : Space n) R,
        ENNReal.ofReal (v (x,τ)^(1+e))) (volume.restrict (Ioo 0 t))
      let J := ENNReal.ofReal ((K/(R-r))^p.val+K*(1+(t-s)⁻¹)) *
        ∫⁻ z in spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) R) 0 t, ENNReal.ofReal (v z^(p.val-1+e))
      let I := ∫⁻ z in spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) r) 0 s,
        ENNReal.ofReal (v z^(p.val-1+p.val/n+(1+p.val/n)*e))
      (∫⁻ z in spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) r) 0 s,
        ENNReal.ofReal (v z^(e-1)*‖G z‖^p.val)) ≤ ENNReal.ofReal C * J ∧
        I ≤ ENNReal.ofReal C * J * S^(p.val/(n:ℝ)) ∧
        I ≤ (ENNReal.ofReal C * J)^(1+p.val/(n:ℝ)) := by
  obtain ⟨C, hC, hstep⟩ := exists_cold_reverse_holder_step n hn p hp hν hΛ e he₀ he₁
  obtain ⟨K, hK, hcut⟩ := exists_cold_nested_cutoffs
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  refine ⟨C, K, hC, hK, ?_⟩
  intro A _ v G U hv hvr r R s t hr hrR hR hs hst ht S J I
  let D := quantitativePhysicalBall (0 : Space n) R
  let D' := quantitativePhysicalBall (0 : Space n) r
  have hD := FunctionSpaces.Internal.isOpen_quantitativePhysicalBall (0 : Space n) R
  have hD' := FunctionSpaces.Internal.isOpen_quantitativePhysicalBall (0 : Space n) r
  have hbD := FunctionSpaces.Internal.isBounded_quantitativePhysicalBall (0 : Space n) R
  have hDD : D' ⊆ D := Propagation.quantitativePhysicalBall_mono _ hrR.le
  let Kx := K/(R-r)
  let Kt := K*(1+(t-s)⁻¹)
  have hKx : 0 ≤ Kx := by dsimp only [Kx]; positivity
  have hKt : 0 ≤ Kt := by dsimp only [Kt]; positivity
  obtain ⟨K₀, φ, hcK, hKD, hφ, hcφ, hφb, hsφ, hone, htop, hdφ⟩ :=
    hcut (n := n) r R s t hr hrR hs hst
  obtain ⟨L, hL⟩ := hvr
  let f := fun z : Space n × ℝ => ENNReal.ofReal (v z^(p.val-1+p.val/n+(1+p.val/n)*e))
  let g := fun z : Space n × ℝ => ENNReal.ofReal (v z^(e-1)*‖G z‖^p.val)
  have hrad : R < 8 := hR.trans_lt (by norm_num)
  have hQ (a : ℝ) (ha : 0 < a) (has : a < s) : closure D ×ˢ Icc a t ⊆ U :=
    fun z hz => ⟨Propagation.closure_quantitativePhysicalBall_subset hrad hz.1,
      ha.trans_le hz.2.1, hz.2.2.trans_lt ht⟩
  have hlocal (a : ℝ) (ha : 0 < a) (has : a < s) :
      (∫⁻ z in spaceTimeCylinder D' a s, g z) ≤ ENNReal.ofReal C * J ∧
      (∫⁻ z in spaceTimeCylinder D' a s, f z) ≤ ENNReal.ofReal C * J * S^(p.val/(n:ℝ)) ∧
      (∫⁻ z in spaceTimeCylinder D' a s, f z) ≤ (ENNReal.ofReal C * J)^(1+p.val/(n:ℝ)) := by
    have hat := has.trans hst
    have hm : spaceTimeCylinder D a t ⊆ U :=
      fun z hz => hQ a ha has ⟨subset_closure hz.1, Ioo_subset_Icc_self hz.2⟩
    have hE := hv.1.1.rawEnergy.2.2 D hD hbD.isCompact_closure a t hat (hQ a ha has)
    obtain ⟨P, Z, F, hZ⟩ := hv.2 D hD hbD hbD.isCompact_closure a t hat (hQ a ha has)
    have hP : ∀ᵐ r ∂timeMeasure a t, IsIdentifiedSlice v P (Time.toClosed r) :=
      hZ.slices.mono fun _ hr => hr.1
    have hv' := hv.1.restrict (hD.prod isOpen_Ioo) hm
    have hL' : ∀ᵐ z ∂cylinderMeasure D a t, 1 ≤ v z ∧ v z ≤ L := by
      rw [show cylinderMeasure D a t = volume.restrict (spaceTimeCylinder D a t)
        from Measure.prod_restrict _ _]
      exact ae_mono (Measure.restrict_mono hm le_rfl) hL
    have HH := hstep A D hD hbD a t hat v G P hv' hE hP ⟨L,hL'⟩ φ
      (hφ.of_le (by simp)) hcφ hφb ⟨K₀,hcK,hKD,fun r _ => hsφ r⟩
      (fun x _ => htop x) Kx Kt hKx hKt hdφ D' a s hD'.measurableSet hDD le_rfl hst.le
      (fun z hz => hone z ⟨hz.1, ha.le.trans hz.2.1.le, hz.2.2.le⟩)
    let S' := essSup (fun τ => ∫⁻ x in D,
      ENNReal.ofReal (v (x,τ)^(1+e)*φ (x,τ)^p.val)) (volume.restrict (Ioo a t))
    let J' := ENNReal.ofReal (Kx^p.val+Kt) *
      ∫⁻ z, ENNReal.ofReal (v z^(p.val-1+e)) ∂cylinderMeasure D a t
    have hJ' : J' ≤ J := by
      apply mul_le_mul' le_rfl
      rw [show cylinderMeasure D a t = volume.restrict (spaceTimeCylinder D a t)
        from Measure.prod_restrict _ _]
      exact lintegral_mono_set (Set.prod_mono subset_rfl (Ioo_subset_Ioo_left ha.le))
    have hS' : S' ≤ S := by
      have hm' : (volume.restrict (Ioo a t) : Measure ℝ) ≤ volume.restrict (Ioo 0 t) :=
        Measure.restrict_mono (Ioo_subset_Ioo_left ha.le) le_rfl
      apply le_trans (b := essSup (fun τ => ∫⁻ x in D,
        ENNReal.ofReal (v (x,τ)^(1+e))) (volume.restrict (Ioo a t)))
      swap
      · exact essSup_mono_measure' hm'
      refine essSup_mono_ae ?_
      filter_upwards [Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hL'] with τ hτ
      apply lintegral_mono_ae
      filter_upwards [hτ] with x hx
      exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right
        (Real.rpow_nonneg (zero_le_one.trans hx.1) _)
        (Real.rpow_le_one (hφb (x,τ)).1 (hφb (x,τ)).2 p.pos.le))
    exact ⟨HH.1.trans (mul_le_mul' le_rfl hJ'),
      HH.2.2.1.trans (mul_le_mul' (mul_le_mul' le_rfl hJ') (ENNReal.rpow_le_rpow hS' (by positivity))),
      HH.2.2.2.trans (ENNReal.rpow_le_rpow (mul_le_mul' le_rfl hJ') (by positivity))⟩
  let a (j : ℕ) := s / ((j : ℝ)+2)
  have ha (j : ℕ) : 0 < a j := by dsimp only [a]; positivity
  have ha' (j : ℕ) : a j < s := div_lt_self hs (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have halim : Tendsto a atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    simpa only [a, Function.comp_apply, Nat.cast_add, Nat.cast_one, add_assoc,
      show (1+1 : ℝ) = 2 by norm_num, mul_one_div, mul_zero] using h.const_mul s
  have hAnti : Antitone a := fun i j hij =>
    div_le_div_of_nonneg_left hs.le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 2)
  have hdir : Directed (· ⊆ ·) (fun j => spaceTimeCylinder D' (a j) s) := fun i j =>
    ⟨max i j,
      Set.prod_mono subset_rfl (Ioo_subset_Ioo_left (hAnti (le_max_left i j))),
      Set.prod_mono subset_rfl (Ioo_subset_Ioo_left (hAnti (le_max_right i j)))⟩
  have he : (⋃ j, spaceTimeCylinder D' (a j) s) = spaceTimeCylinder D' 0 s := by
    ext z
    constructor
    · intro hz
      obtain ⟨j,hj⟩ := mem_iUnion.mp hz
      exact ⟨hj.1, (ha j).trans hj.2.1, hj.2.2⟩
    · intro hz
      obtain ⟨j,hj⟩ := (halim.eventually (gt_mem_nhds hz.2.1)).exists
      exact mem_iUnion.mpr ⟨j, hz.1, hj, hz.2.2⟩
  change (∫⁻ z in spaceTimeCylinder D' 0 s, g z) ≤ _ ∧
    (∫⁻ z in spaceTimeCylinder D' 0 s, f z) ≤ _ ∧ (∫⁻ z in spaceTimeCylinder D' 0 s, f z) ≤ _
  rw [← he, setLIntegral_iUnion_of_directed g hdir, setLIntegral_iUnion_of_directed f hdir]
  exact ⟨iSup_le (fun j => (hlocal _ (ha j) (ha' j)).1),
    iSup_le (fun j => (hlocal _ (ha j) (ha' j)).2.1),
    iSup_le (fun j => (hlocal _ (ha j) (ha' j)).2.2)⟩

/-- Nested cylinders for the cold moment iteration in `eq:weak-harnack`. -/
private def coldCylinder (n : ℕ) (r : ℝ) : Set (Space n × ℝ) :=
  spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) r) 0 (2*r-1)

/-- The set inclusion used in the cold moment iteration in `eq:weak-harnack`. -/
private theorem coldCylinder_mono {n : ℕ} {r R : ℝ} (h : r ≤ R) :
    coldCylinder n r ⊆ coldCylinder n R :=
  Set.prod_mono (Propagation.quantitativePhysicalBall_mono _ h) (Ioo_subset_Ioo_right (by linarith))

/-- The gauge cylinder stays inside the equation domain in `eq:weak-harnack`. -/
private theorem coldCylinder_subset {n : ℕ} (p : Exponent) (hp : 2 < p.val)
    {r : ℝ} (hr : r ≤ 2) :
    coldCylinder n r ⊆ spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) 8) 0 ((2:ℝ)^p.val) := by
  have h4 : (4 : ℝ) ≤ (2:ℝ)^p.val := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hp.le
    simpa only [Real.rpow_two, show (2:ℝ)^2 = 4 by norm_num] using h
  exact Set.prod_mono (Propagation.quantitativePhysicalBall_mono _ (hr.trans (by norm_num)))
    (Ioo_subset_Ioo_right (by linarith))

/-- Power integrals are finite on bounded windows for the bounded state of `eq:weak-harnack`. -/
private theorem bounded_cold_power {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {v : X → ℝ} (hv : AEMeasurable v μ) {L : ℝ}
    (hL : ∀ᵐ z ∂μ, 1 ≤ v z ∧ v z ≤ L) {q : ℝ} (hq : 0 ≤ q) :
    Integrable (fun z => v z^q) μ := by
  refine (integrable_const ((max L 1)^q)).mono' (hv.pow_const q).aestronglyMeasurable ?_
  filter_upwards [hL] with z hz
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hz.1) _)]
  exact Real.rpow_le_rpow (zero_le_one.trans hz.1) (hz.2.trans (le_max_left _ _)) hq

/-- Absorption of an interpolated radius inequality for the seed of `eq:weak-harnack`. -/
private theorem exists_cold_seed_radius_bound {p α A : ℝ} (hp : 0 < p) (hα : 0 < α)
    (hα' : α < 1) (hA : 0 < A) :
    ∃ B > 0, ∀ X : ℝ → ℝ, (∀ r, 0 ≤ X r) →
      (∃ L, ∀ r ∈ Ico (7/4:ℝ) 2, X r ≤ L) →
      (∀ r R : ℝ, 7/4 ≤ r → r < R → R < 2 →
        X r ≤ A*(R-r)^(-p)*(X R)^α) → X (7/4) ≤ B := by
  let β := 1-α
  have hβ : 0 < β := sub_pos.mpr hα'
  let b := p/β
  have hb : 0 < b := div_pos hp hβ
  have hc : α⁻¹.HolderConjugate β⁻¹ :=
    Real.holderConjugate_iff.mpr ⟨(one_lt_inv₀ hα).mpr hα', by simp [β]⟩
  let D := ((α⁻¹*(1/2:ℝ))^(-β⁻¹/α⁻¹)/β⁻¹)*A^β⁻¹
  have hD : 0 < D := by dsimp only [D]; positivity
  obtain ⟨l, hl, hl', hsmall⟩ :=
    Regularity.Internal.LocalEnergy.Moser.Iteration.exists_hole_filling_ratio
      (theta := (1/2:ℝ)) (by norm_num) (by norm_num) hb
  refine ⟨D*(2-(7/4:ℝ))^(-b)*(1-l)^(-b)/(1-(1/2:ℝ)*l^(-b)),
    div_pos (by positivity) (sub_pos.mpr hsmall), ?_⟩
  intro X hx hB hstep
  obtain ⟨L,hL⟩ := hB
  apply Regularity.Internal.LocalEnergy.Moser.Iteration.radius_hole_filling
    (by norm_num) (by norm_num) (by norm_num) hl hl' hsmall hL
  intro r R hr hrR hR
  have hg := sub_pos.mpr hrR
  have hy := Analysis.Internal.young_epsilon_reciprocal_power α⁻¹ β⁻¹ (1/2)
    ((X R)^α) (A*(R-r)^(-p)) hc (by norm_num)
    (Real.rpow_nonneg (hx _) _) (by positivity)
  rw [← Real.rpow_mul (hx _), mul_inv_cancel₀ hα.ne', Real.rpow_one,
    Real.mul_rpow hA.le (Real.rpow_nonneg hg.le _), ← Real.rpow_mul hg.le] at hy
  calc
    X r ≤ A*(R-r)^(-p)*(X R)^α := hstep _ _ hr hrR hR
    _ ≤ (1/2:ℝ)*X R+D*(R-r)^(-b) := by
      simpa only [D, b, neg_div, div_eq_mul_inv, neg_mul, mul_assoc, mul_comm, mul_left_comm] using hy

/-- A single bound on the unweighted slices supplies the seed power in
`eq:weak-harnack`. The bound is uniform over bounded coefficient supersolutions. -/
private theorem exists_cold_seed_moment (n : ℕ) (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val)
    (hpE : IsEnergyExponent n p) {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ)
    (δ M : ℝ) (hδ : 0 < δ) (hδ' : δ < 1) (hM : 0 < M) :
    ∃ B > 0, ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
      (v : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
      let U := spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) 8) 0 ((2:ℝ)^p.val)
      IsPathWeakSupersolution hn p hpE A U v G →
      (∃ L, ∀ᵐ z ∂volume.restrict U, 1 ≤ v z ∧ v z ≤ L) →
      (∀ᵐ τ ∂volume.restrict (Ioo 0 ((2:ℝ)^p.val)),
        (∫⁻ x in quantitativePhysicalBall (0 : Space n) 2, ENNReal.ofReal (v (x,τ)^δ)) ≤ ENNReal.ofReal M) →
      (∫⁻ z in spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) (7/4)) 0 (5/2),
        ENNReal.ofReal (v z^(p.val-2+(1+p.val/n)*δ))) ≤ ENNReal.ofReal B := by
  let q := p.val-2+δ
  let Q := p.val-2+(1+p.val/n)*δ
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hq : 0 < q := by dsimp only [q]; linarith
  have hqQ : q < Q := by
    have h := mul_pos (div_pos p.pos hnR) hδ
    dsimp only [q, Q]
    nlinarith only [h]
  let α := q/Q
  have hQ : 0 < Q := hq.trans hqQ
  have hα : 0 < α := div_pos hq hQ
  have hα' : α < 1 := (div_lt_one hQ).mpr hqQ
  have hαeq : q / α = Q := by dsimp only [α]; field_simp
  have he : -1 < δ-1 := by linarith
  obtain ⟨C,K,hC,hK,hstep⟩ := exists_cold_nested_window_step n hn p hp hpE hν hΛ
    (δ-1) he (by linarith)
  let μr (r : ℝ) := volume.restrict (coldCylinder n r)
  have hm (r : ℝ) : IsFiniteMeasure (μr r) := isFiniteMeasure_restrict.mpr
    (((FunctionSpaces.Internal.isBounded_quantitativePhysicalBall (0 : Space n) r).prod
      (Metric.isBounded_Ioo (0:ℝ) (2*r-1))).measure_lt_top.ne)
  let V := (volume (coldCylinder n 2)).toReal
  let D := C*(K^p.val+2*K)*M^(p.val/n)*(V+1)^(1-α)
  have hD : 0 < D := by dsimp only [D]; positivity
  obtain ⟨B,hB,hAbs⟩ := exists_cold_seed_radius_bound p.pos hα hα' hD
  refine ⟨B,hB,?_⟩
  intro A _ v G U hv hvr hSlices
  obtain ⟨L,hL⟩ := hvr
  have hUm := hv.1.1.rawEnergy.1
  have hloc (r : ℝ) (hr : r ≤ 2) : μr r ≤ volume.restrict U :=
    Measure.restrict_mono (coldCylinder_subset p hp hr) le_rfl
  have hInt (r e : ℝ) (hr : r ≤ 2) (he : 0 ≤ e) : Integrable (fun z => v z^e) (μr r) :=
    @bounded_cold_power _ _ _ (hm r) v (hUm.aemeasurable.mono_measure (hloc r hr)) L
      (ae_mono (hloc r hr) hL) e he
  let X (r : ℝ) := (∫⁻ z, ENNReal.ofReal (v z^Q) ∂μr r).toReal
  have hx (r : ℝ) (hr : r ≤ 2) :
      (∫⁻ z, ENNReal.ofReal (v z^Q) ∂μr r) ≠ ⊤ :=
    ((lintegral_ofReal_le_lintegral_enorm _).trans_lt (hInt r Q hr hQ.le).2).ne
  have hy (r : ℝ) (hr : r ≤ 2) :
      (∫⁻ z, ENNReal.ofReal (v z^q) ∂μr r) ≠ ⊤ :=
    ((lintegral_ofReal_le_lintegral_enorm _).trans_lt (hInt r q hr hq.le).2).ne
  have hX : X (7/4) ≤ B := by
    apply hAbs X (fun _ => ENNReal.toReal_nonneg)
    · refine ⟨X 2, fun r hr => (ENNReal.toReal_le_toReal (hx r hr.2.le) (hx 2 le_rfl)).mpr ?_⟩
      exact lintegral_mono_set (coldCylinder_mono hr.2.le)
    intro r R hr hrR hR
    have h4 : (4:ℝ) ≤ (2:ℝ)^p.val := by
      have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hp.le
      simpa only [Real.rpow_two, show (2:ℝ)^2 = 4 by norm_num] using h
    have hT : 2*R-1 < (2:ℝ)^p.val := (show 2*R-1 < 4 by linarith).trans_le h4
    have hS : essSup (fun τ => ∫⁻ x in quantitativePhysicalBall (0 : Space n) R,
        ENNReal.ofReal (v (x,τ)^δ)) (volume.restrict (Ioo 0 (2*R-1))) ≤ ENNReal.ofReal M := by
      refine essSup_le_of_ae_le _ ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hT.le) hSlices]
        with τ hτ
      exact (lintegral_mono_set (Propagation.quantitativePhysicalBall_mono _ hR.le)).trans hτ
    have he₁ : 1+(δ-1)=δ := by ring
    have he₂ : p.val-1+(δ-1)=q := by dsimp only [q]; ring
    have he₃ : p.val-1+p.val/n+(1+p.val/n)*(δ-1)=Q := by dsimp only [Q]; ring
    have H := (hstep A v G hv ⟨L,hL⟩ r R (2*r-1) (2*R-1) (by linarith) hrR hR.le
      (by linarith) (by linarith) hT).2.1
    rw [he₁,he₂,he₃] at H
    let J := (K/(R-r))^p.val+K*(1+(2*R-1-(2*r-1))⁻¹)
    have hgap := sub_pos.mpr hrR
    have hgap' : 0 < 2*R-1-(2*r-1) := by linarith
    have hJ : 0 ≤ J := by dsimp only [J]; positivity
    have H' := H.trans (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hS (by positivity)))
    have hfin : ENNReal.ofReal C * (ENNReal.ofReal J *
        ∫⁻ z, ENNReal.ofReal (v z^q) ∂μr R) * (ENNReal.ofReal M)^(p.val/n) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hy R hR.le)))
        (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
    have Hreal := (ENNReal.toReal_le_toReal (hx r (hrR.le.trans hR.le)) hfin).mpr H'
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.le,
      ENNReal.toReal_ofReal hJ, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hM.le] at Hreal
    let d := R-r
    have hd : 0 < d := sub_pos.mpr hrR
    have hd' : d ≤ 1 := by dsimp only [d]; linarith
    have hdp : d^(-p.val) ≥ 1 := by
      rw [← Real.one_rpow (-p.val)]
      exact Real.rpow_le_rpow_of_nonpos hd hd' (by linarith [p.pos])
    have hd1 : (2*d)⁻¹ ≤ d^(-p.val) := calc
      _ ≤ d⁻¹ := inv_anti₀ hd (by linarith)
      _ = d^(-1:ℝ) := (Real.rpow_neg_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hd hd' (by linarith)
    have hJb : J ≤ (K^p.val+2*K)*d^(-p.val) := by
      dsimp only [J]
      rw [show 2*R-1-(2*r-1)=2*d by dsimp only [d]; ring,
        Real.div_rpow hK.le hd.le, div_eq_mul_inv, ← Real.rpow_neg hd.le]
      nlinarith only [mul_le_mul_of_nonneg_left (add_le_add hdp hd1) hK.le]
    have hvrR : ∀ᵐ z ∂μr R, 1 ≤ v z :=
      (hL.filter_mono (ae_mono (hloc R hR.le))).mono fun _ hz => hz.1
    have hrepr (a : ℝ) (ha : 0 ≤ a) : (fun z => (ENNReal.ofReal (v z))^a) =ᵐ[μr R]
        (fun z => ENNReal.ofReal (v z^a)) := by
      filter_upwards [hvrR] with z hz
      exact ENNReal.ofReal_rpow_of_nonneg (zero_le_one.trans hz) ha
    have hY := Propagation.power_moment_le_higher_moment (μr R) hα hα'
      (hUm.aemeasurable.mono_measure (hloc R hR.le)).ennreal_ofReal q
    rw [hαeq, lintegral_congr_ae (hrepr q hq.le), lintegral_congr_ae (hrepr Q hQ.le)] at hY
    have hvol : μr R univ ≤ volume (coldCylinder n 2) := by
      rw [Measure.restrict_apply_univ]
      exact measure_mono (coldCylinder_mono hR.le)
    have hvol₂ : volume (coldCylinder n 2) ≠ ⊤ := by
      simpa only [μr, Measure.restrict_apply_univ] using (hm 2).measure_univ_lt_top.ne
    have hvol' : μr R univ ≠ ⊤ := ne_top_of_le_ne_top hvol₂ hvol
    have hYreal := (ENNReal.toReal_le_toReal (hy R hR.le)
      (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hα.le (hx R hR.le))
        (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hα'.le) hvol'))).mpr hY
    rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at hYreal
    have hV : (μr R univ).toReal ≤ V+1 :=
      ((ENNReal.toReal_le_toReal hvol' hvol₂).mpr hvol).trans
        (le_add_of_nonneg_right zero_le_one)
    calc
      X r ≤ C*(J*(∫⁻ z, ENNReal.ofReal (v z^q) ∂μr R).toReal)*M^(p.val/n) := Hreal
      _ ≤ C*(((K^p.val+2*K)*d^(-p.val))*(X R^α*(V+1)^(1-α)))*M^(p.val/n) := by
        gcongr
        exact hYreal.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow ENNReal.toReal_nonneg hV (sub_nonneg.mpr hα'.le)) (by positivity))
      _ = D*(R-r)^(-p.val)*X R^α := by dsimp only [D,d]; ring
  have h := (ENNReal.toReal_le_toReal (hx (7/4) (by norm_num)) ENNReal.ofReal_ne_top).mp
    (hX.trans_eq (ENNReal.toReal_ofReal hB.le).symm)
  simpa only [μr, coldCylinder, show 2*(7/4:ℝ)-1=5/2 by norm_num] using h

/-- Finite reverse Hölder iteration from the seed to the higher power
in `eq:weak-harnack`. Every radius remains above the inner radius. -/
private theorem exists_cold_high_moment (n : ℕ) (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val)
    (hpE : IsEnergyExponent n p) {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ)
    (q q₀ B₀ : ℝ) (hq : p.val-2 < q) (hq' : q < p.val-1+p.val/n)
    (hq₀ : p.val-2 < q₀) (hB₀ : 0 < B₀) :
    ∃ B > 0, ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
      (v : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
      let U := spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) 8) 0 ((2:ℝ)^p.val)
      IsPathWeakSupersolution hn p hpE A U v G →
      (∃ L, ∀ᵐ z ∂volume.restrict U, 1 ≤ v z ∧ v z ≤ L) →
      (∫⁻ z in spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) (7/4)) 0 (5/2),
        ENNReal.ofReal (v z^q₀)) ≤ ENNReal.ofReal B₀ →
      (∫⁻ z in spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) (3/2)) 0 2,
        ENNReal.ofReal (v z^q)) ≤ ENNReal.ofReal B := by
  let γ := 1+p.val/n
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hγ : 1 < γ := by dsimp only [γ]; linarith [div_pos p.pos hnR]
  have hlim : Tendsto (fun m : ℕ => γ^(-(m:ℝ)-1)*(q-p.val+2)) atTop (𝓝 0) := by
    have H := (tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop_atTop_of_one_lt hγ).comp
      (tendsto_add_atTop_nat 1))).mul_const (q-p.val+2)
    simp only [Function.comp_apply, zero_mul] at H
    convert H using 1
    ext m
    rw [show -(m:ℝ)-1 = -((m:ℝ)+1) by ring, Real.rpow_neg (zero_le_one.trans hγ.le),
      ← Nat.cast_one, ← Nat.cast_add, Real.rpow_natCast]
  obtain ⟨M,hM⟩ := (hlim.eventually (gt_mem_nhds (show 0 < q₀-(p.val-2) by linarith))).exists
  let e (j : ℕ) := γ^j*((-1+γ^(-(M:ℝ)-1)*(q-p.val+2))+1)-1
  obtain ⟨h0,hN,_,hExp,_,_⟩ :=
    Regularity.Internal.LocalEnergy.Degenerate.cold_reverse_holder_exponent_identities n hn p hp q hq hq' M
  have he0 : p.val-1+e 0 ≤ q₀ := by
    change p.val-1+e 0 = p.val-2+γ^(-(M:ℝ)-1)*(q-p.val+2) at h0
    rw [h0]
    change γ^(-(M:ℝ)-1)*(q-p.val+2) < q₀-(p.val-2) at hM
    linarith
  let r (j : ℕ) : ℝ := 7/4-(j:ℝ)/(4*((M:ℝ)+1))
  have hr₀ : r 0 = 7/4 := by simp [r]
  have hrN : r (M+1) = 3/2 := by dsimp only [r]; push_cast; field_simp; norm_num
  have hD : 0 < 4*((M:ℝ)+1) := by positivity
  have hr (j : ℕ) (hj : j ≤ M+1) : 3/2 ≤ r j := by
    change (3:ℝ)/2 ≤ 7/4-(j:ℝ)/(4*((M:ℝ)+1))
    have hj' : (j:ℝ) ≤ (M:ℝ)+1 := by exact_mod_cast hj
    have H := (div_le_iff₀ hD).mpr (show (j:ℝ) ≤ (1/4:ℝ)*(4*((M:ℝ)+1)) by linarith)
    linarith
  have hr' (j : ℕ) : r j ≤ 7/4 := sub_le_self _ (div_nonneg (Nat.cast_nonneg _) hD.le)
  have hshr (j : ℕ) : r (j+1) < r j := by
    dsimp only [r]
    push_cast
    exact sub_lt_sub_left (div_lt_div_of_pos_right (by linarith) hD) _
  let U := spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) 8) 0 ((2:ℝ)^p.val)
  have h4 : (4 : ℝ) ≤ (2:ℝ)^p.val := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hp.le
    simpa only [Real.rpow_two, show (2:ℝ)^2 = 4 by norm_num] using h
  let Seed (v : Space n × ℝ → ℝ) :=
    (∫⁻ z in coldCylinder n (7/4), ENNReal.ofReal (v z^q₀)) ≤ ENNReal.ofReal B₀
  let Stage (j : ℕ) := ∃ B > 0, ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
    (v : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
    IsPathWeakSupersolution hn p hpE A U v G →
    (∃ L, ∀ᵐ z ∂volume.restrict U, 1 ≤ v z ∧ v z ≤ L) → Seed v →
    (∫⁻ z in coldCylinder n (r j), ENNReal.ofReal (v z^(p.val-1+e j))) ≤ ENNReal.ofReal B
  have hGood (j : ℕ) (hj : j ≤ M+1) : Stage j := by
    induction j with
    | zero =>
      refine ⟨B₀,hB₀,?_⟩
      intro A _ v G _ hv hSeed
      rw [hr₀]
      apply le_trans _ hSeed
      obtain ⟨L,hL⟩ := hv
      apply lintegral_mono_ae
      filter_upwards [ae_mono (Measure.restrict_mono
        (coldCylinder_subset (n := n) p hp (show (7/4:ℝ) ≤ 2 by norm_num)) le_rfl) hL] with z hz
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le hz.1 he0)
    | succ j ih =>
      obtain ⟨B,hB,hB'⟩ := ih (by omega)
      have H := hExp j (by omega)
      change -1 < e j ∧ e j < 0 ∧ p.val-1+p.val/n+γ*e j = p.val-1+e (j+1) ∧ _ at H
      obtain ⟨C,K,hC,hK,hstep⟩ := exists_cold_nested_window_step n hn p hp hpE hν hΛ _ H.1 H.2.1
      let J := (K/(r j-r (j+1)))^p.val+K*(1+(2*r j-1-(2*r (j+1)-1))⁻¹)
      have hgap := sub_pos.mpr (hshr j)
      have hgap' : 0 < 2*r j-1-(2*r (j+1)-1) := by linarith [hshr j]
      have hJ : 0 < J := by dsimp only [J]; positivity
      refine ⟨(C*(J*B))^γ, by positivity, ?_⟩
      intro A _ v G hv hvr hSeed
      have hrj := hr j (by omega)
      have hrj' := hr (j+1) hj
      have hrjU := hr' j
      have hs := hshr j
      have ht : 2*r j-1 < (2:ℝ)^p.val := (show 2*r j-1 < 4 by linarith).trans_le h4
      have h := (hstep A v G hv hvr (r (j+1)) (r j) (2*r (j+1)-1) (2*r j-1) (by linarith)
        hs (by linarith) (by linarith) (by linarith) ht).2.2
      rw [show p.val-1+p.val/n+(1+p.val/n)*e j = p.val-1+e (j+1) from H.2.2.1] at h
      refine h.trans ((ENNReal.rpow_le_rpow
        (mul_le_mul' le_rfl (mul_le_mul' (le_rfl (a := ENNReal.ofReal J))
          (hB' A v G hv hvr hSeed))) (zero_le_one.trans hγ.le)).trans_eq ?_)
      rw [← ENNReal.ofReal_mul hJ.le, ← ENNReal.ofReal_mul hC.le,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (zero_le_one.trans hγ.le)]
  obtain ⟨B,hB,hB'⟩ := hGood (M+1) le_rfl
  refine ⟨B,hB,?_⟩
  intro A _ v G _ hv hvr hSeed
  have H := hB' A v G hv hvr (by simpa only [Seed, coldCylinder, show 2*(7/4:ℝ)-1=5/2 by norm_num] using hSeed)
  change p.val-1+e (M+1)=q at hN
  rw [hrN,hN] at H
  simpa only [coldCylinder, show 2*(3/2:ℝ)-1=2 by norm_num] using H

/-- A nonnegative state with the strong bottom trace used in
`eq:weak-harnack` has a nonnegative bottom value. -/
private theorem bottom_nonneg_of_trace {n : ℕ} {D : Set (Space n)} {s t : ℝ} (hst : s < t)
    {u : Space n × ℝ → ℝ} {b : Space n → ℝ} (hb : MemLp b 2 (spatialMeasure D))
    (hTrace : Tendsto (fun r => eLpNorm (fun x => u (x,r) - b x) 2 (spatialMeasure D))
      (𝓝[Ioo s t] s) (𝓝 0))
    (hNon : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D s t), 0 ≤ u z) :
    ∀ᵐ x ∂spatialMeasure D, 0 ≤ b x := by
  let ℓ := Equation.LocalEnergy.Weak.initialTraceFilter s t
  let : NeBot ℓ := Equation.Internal.LocalEnergy.Weak.initialTraceFilter_neBot hst
  have hℓn : ℓ ≤ 𝓝[Ioo s t] s :=
    Equation.Internal.LocalEnergy.Weak.initialTraceFilter_le_nhdsWithin s t
  have hℓae : ℓ ≤ ae volume := Equation.Internal.LocalEnergy.Weak.initialTraceFilter_le_ae s t
  rw [← show cylinderMeasure D s t = volume.restrict (spaceTimeCylinder D s t)
    from Measure.prod_restrict D (Ioo s t)] at hNon
  have hSec := (ae_restrict_iff' measurableSet_Ioo).mp
    (Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hNon)
  let w := fun x => max (-b x) 0
  have hw : AEStronglyMeasurable w (spatialMeasure D) :=
    (continuous_id.neg.max continuous_const).comp_aestronglyMeasurable hb.aestronglyMeasurable
  have hi : eLpNorm w 2 (spatialMeasure D) ≤ 0 := by
    refine ge_of_tendsto (hTrace.mono_left hℓn) ?_
    filter_upwards [hℓae hSec, hℓn self_mem_nhdsWithin] with r hr hrt
    apply eLpNorm_mono_ae hw
    filter_upwards [hr hrt] with x hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ w x from le_max_right _ _)]
    exact max_le ((by linarith : -b x ≤ u (x,r) - b x).trans (le_abs_self _)) (abs_nonneg _)
  have hz := (eLpNorm_eq_zero_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0)).mp (le_antisymm hi bot_le)
  filter_upwards [hz] with x hx
  exact neg_nonpos.mp ((le_max_left (-b x) 0).trans_eq hx)

/-- In dimension at least two and the energy exponent range, use the bounded nonnegative cold data
with their right L² trace, the smooth compactly supported cutoff, the L^q moment bound for q >
1, and the integrated flux bound to obtain the cold-branch mass and time-slice conclusions. -/
private theorem exists_cold_donor_of_flux_bound {n : ℕ} (p : Exponent) {K C q : ℝ}
    (hK : 0 < K) (hC : 0 < C) (hq : 1 < q) :
    let D := quantitativePhysicalBall (0 : Space n) (5/4)
    let N := K / (2 * (volume D).toReal)
    let Q := spaceTimeCylinder D 0 1
    ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ {hn : 2 ≤ n} {hp : IsEnergyExponent n p}
      {A : StructureOperator n} {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
      {bottom : Space n → ℝ} {η : Space n → ℝ},
      ColdDataAt hn p hp A u G bottom →
      ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ D →
      (∀ x, 0 ≤ η x ∧ η x ≤ 1) → (∀ x ∈ quantitativePhysicalBall (0 : Space n) 1, η x = 1) →
      MemLp u (ENNReal.ofReal q) (volume.restrict Q) →
      (∫ z in Q, (u z)^q) ≤ C →
      let F := fun z : Space n × ℝ => inner ℝ (A z (G z)) (smoothSpatialGradient η z.1)
      IntegrableOn F Q →
      (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), |∫ z in spaceTimeCylinder D 0 t, F z| ≤ K) →
      ColdDonorAt p K N δ u bottom := by
  intro D N Q
  obtain ⟨δ, hδ, hselect⟩ := exists_cold_donor_of_mass_moment (n := n) p hK hC hq
  refine ⟨δ, hδ, ?_⟩
  intro hn hp A u G bottom η hu hη hcη hsη hηb hη₁ huLp hMoment F hF hBound hMass
  let T := (2 : ℝ)^p.val
  let B := quantitativePhysicalBall (0 : Space n) 1
  let μx := spatialMeasure D
  have hDb : Bornology.IsBounded D := FunctionSpaces.Internal.isBounded_quantitativePhysicalBall _ _
  have hDo : IsOpen D := FunctionSpaces.Internal.isOpen_quantitativePhysicalBall _ _
  have hBD : B ⊆ D := fun _ hx => (show _ < (1 : ℝ) from hx).trans (by norm_num)
  have hB : MeasurableSet B := (FunctionSpaces.Internal.isOpen_quantitativePhysicalBall _ _).measurableSet
  have hT : (1 : ℝ) < T := by
    simpa only [T, Real.one_rpow] using
      Real.rpow_lt_rpow zero_le_one (by norm_num : (1 : ℝ) < 2) p.pos
  have hDT : spaceTimeCylinder D 0 T ⊆ spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) 8) 0 T :=
    Set.prod_mono (fun _ hx => (show _ < (5/4 : ℝ) from hx).trans (by norm_num)) subset_rfl
  obtain ⟨M, hM⟩ := hu.2.1
  have hnon : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D 0 T), 0 ≤ u z :=
    hM.filter_mono (ae_mono (Measure.restrict_mono hDT le_rfl)) |>.mono fun _ hz => hz.1
  obtain ⟨hBottom, hTrace₀, hS⟩ := hu.2.2
  have hBnon := bottom_nonneg_of_trace (zero_lt_one.trans hT) hBottom hTrace₀ hnon
  let : IsFiniteMeasure μx := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  have hη₂ : MemLp η 2 μx :=
    (hη.continuous.memLp_of_hasCompactSupport hcη : MemLp η ⊤ μx).mono_exponent le_top
  have hBottomI : IntegrableOn (fun x => bottom x * η x) D := hBottom.integrable_mul hη₂
  have hMass₀ : (∫ x in B, bottom x) ≤ ∫ x in D, bottom x * η x := by
    have hsub : (∫ x in B, bottom x) = ∫ x in B, bottom x * η x :=
      setIntegral_congr_fun hB fun x hx => by rw [hη₁ x hx, mul_one]
    rw [hsub]
    exact setIntegral_mono_set hBottomI
      (hBnon.mono fun x hx => mul_nonneg hx (hηb x).1) (Eventually.of_forall hBD)
  have hs : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), ∀ᵐ x ∂μx, 0 ≤ u (x,t) := by
    rw [← show cylinderMeasure D 0 T = volume.restrict (spaceTimeCylinder D 0 T)
      from Measure.prod_restrict D (Ioo 0 T)] at hnon
    exact ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hT.le)
      (Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hnon)
  have hMass₁ : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), K ≤ ∫ x in D, u (x,t) := by
    filter_upwards [hs, hBound, ae_restrict_mem measurableSet_Ioo] with t ht0 hB' ht
    have hL₂ := (hS t ⟨ht.1, ht.2.trans hT⟩).1
    have hcut : (∫ x in D, u (x,t) * η x) ≤ ∫ x in D, u (x,t) := by
      apply integral_mono_ae (hL₂.integrable_mul hη₂) (hL₂.integrable (by norm_num))
      filter_upwards [ht0] with x hx
      exact mul_le_of_le_one_right hx (hηb x).2
    exact mass_lower_of_flux_error hMass hMass₀ hcut hB'
      (cold_cutoff_mass_lower hu hη hcη hsη hηb hF t ht)
  exact ⟨hMass₁, hselect hu huLp hMoment hMass₁⟩

/-- The structural cold branch of `eq:weak-harnack`, with constants
chosen before the field and the state. -/
theorem coldMomentsAt {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val)
    (hpE : IsEnergyExponent n p) {ν Λ σ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ)
    (hσ : 0 < σ) :
  ∃ (C K N δ : ℝ) (η : Space n → ℝ),
    0 < C ∧ 0 < K ∧ 0 < N ∧ δ ∈ Ioo 0 1 ∧
    N = K/(2*(volume (quantitativePhysicalBall (0 : Space n) (5/4))).toReal) ∧
    ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ tsupport η ⊆ quantitativePhysicalBall (0 : Space n) (5/4) ∧
    (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧ (∀ x ∈ quantitativePhysicalBall (0 : Space n) 1, η x = 1) ∧
    (∀ x, ‖smoothSpatialGradient η x‖ ≤ C) ∧
    ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
      (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
      let T := (2 : ℝ)^p.val
      let U := spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) 8) 0 T
      let D := quantitativePhysicalBall (0 : Space n) (5/4)
      let μx := spatialMeasure D
      IsPathWeakSupersolution hn p hpE A U u G →
      (∃ M, ∀ᵐ z ∂volume.restrict U, 0 ≤ u z ∧ u z ≤ M) →
      coldTail p.val σ u →
      let q := p.val-1+p.val/(2*n)
      let e := p.val/(2*(n : ℝ)*(p.val-1))
      let Q := spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) (5/4)) 0 1
      let Qm := spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) (3/2)) 0 2
      let V := fun z => u z + 1
      let F := fun z => inner ℝ (A z (G z)) (smoothSpatialGradient η z.1)
      IntegrableOn (fun z => (V z)^q) Qm ∧
      (∫ z in Qm, (V z)^q) ≤ C ∧
      IntegrableOn (fun z => ‖G z‖^p.val * (V z)^(-1-e)) Q ∧
      (∫ z in Q, ‖G z‖^p.val * (V z)^(-1-e)) ≤ C ∧
      IntegrableOn F Q ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 1),
        |∫ z in spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) (5/4)) 0 t, F z| ≤ K) ∧
      (∀ bottom : Space n → ℝ,
        MemLp bottom 2 μx →
        Tendsto (fun t => eLpNorm (fun x => u (x,t) - bottom x) 2 μx) (𝓝[Ioo 0 T] 0) (𝓝 0) →
        (∀ t ∈ Ioo 0 T, MemLp (fun x => u (x,t)) 2 μx ∧
          Tendsto (fun s => eLpNorm (fun x => u (x,s) - u (x,t)) 2 μx) (𝓝[Ioo 0 T] t) (𝓝 0)) →
        2*K ≤ (∫ x in quantitativePhysicalBall (0 : Space n) 1, bottom x) →
        (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), K ≤ ∫ x in D, u (x,t)) ∧
        ∃ t ∈ Ioo (0 : ℝ) 1, Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u t ∧ Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice D u t 1 ∧ Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice D u t (-1) ∧
          ENNReal.ofReal δ * volume D ≤ volume {x ∈ D | N < u (x,t)}) := by
  let d := σ/(2+2*σ)
  let q := p.val-1+p.val/(2*n)
  let e := p.val/(2*(n : ℝ)*(p.val-1))
  let D := quantitativePhysicalBall (0 : Space n) (5/4)
  let Q := spaceTimeCylinder D 0 1
  let Qm := spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) (3/2)) 0 2
  let T := (2:ℝ)^p.val
  let U := spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) 8) 0 T
  have hd : 0 < d := by dsimp only [d]; positivity
  have hd' : d < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h4 : (4 : ℝ) ≤ T := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hp.le
    simpa only [T, Real.rpow_two, show (2:ℝ)^2 = 4 by norm_num] using h
  obtain ⟨he, he', hq, heq, hq'⟩ := cold_factor_exponents n hn p hp
  change 0 < e at he
  change e < 1 at he'
  change 1 < q at hq
  change (1+e)*(p.val-1) = q at heq
  change q < p.val-1+p.val/n at hq'
  have hei : -1 < -e := by linarith
  have heineg : -e < 0 := neg_neg_of_pos he
  obtain ⟨M,hM,hTail⟩ := exists_cold_tail_moment_bound n p.val hσ
  obtain ⟨B₀,hB₀,hSeed⟩ := exists_cold_seed_moment n hn p hp hpE hν hΛ d M hd hd' hM
  have hg : 0 < (1+p.val/n)*d := by positivity
  have hqlo : p.val-2 < q := by dsimp only [q]; linarith [div_pos p.pos (show 0 < 2*(n:ℝ) by positivity)]
  obtain ⟨B,hB,hHigh⟩ := exists_cold_high_moment n hn p hp hpE hν hΛ q
    (p.val-2+(1+p.val/n)*d) B₀ hqlo hq' (by linarith) hB₀
  obtain ⟨CG,KG,hCG,hKG,hGrad⟩ := exists_cold_nested_window_step n hn p hp hpE hν hΛ (-e) hei heineg
  obtain ⟨L,hL,hcut⟩ := Propagation.exists_nested_ball_cutoffs
  obtain ⟨η,hη,hcη,hsη,hη01,hη1,hηgrad⟩ := hcut (0 : Space n)
    (r := 1) (R := 5/4) (by norm_num) (by norm_num)
  let H := L/(5/4-1)
  have hH : 0 < H := div_pos hL (by norm_num)
  let J := (KG/((3:ℝ)/2-5/4))^p.val+KG*(1+((2:ℝ)-1)⁻¹)
  have hJ : 0 < J := by dsimp only [J]; positivity
  let C := B+CG*(J*B)+H+1
  have hC : 0 < C := by dsimp only [C]; positivity
  have hBC : B ≤ C := by dsimp only [C]; linarith [mul_nonneg hCG.le (mul_nonneg hJ.le hB.le)]
  have hWC : CG*(J*B) ≤ C := by dsimp only [C]; linarith
  let K := 1+Λ*H*C^((p.val-1)/p.val)*C^(1/p.val)
  have hK : 0 < K := by dsimp only [K]; positivity
  let N := K/(2*(volume D).toReal)
  have hDpos : 0 < volume D := by
    simpa only [D, FunctionSpaces.Internal.quantitativePhysicalBall_zero] using
      Regularity.LocalEnergy.Moser.volume_euclideanBall_pos (n := n) (by norm_num : (0 : ℝ) < 5/4)
  have hDb := FunctionSpaces.Internal.isBounded_quantitativePhysicalBall (0 : Space n) (5/4)
  have hN : 0 < N := by
    dsimp only [N]
    exact div_pos hK (mul_pos (by norm_num) (ENNReal.toReal_pos hDpos.ne' hDb.measure_lt_top.ne))
  obtain ⟨δ,hδ,hDonor⟩ := exists_cold_donor_of_flux_bound (n := n) p hK hC hq
  refine ⟨C,K,N,δ,η,hC,hK,hN,hδ,rfl,hη,hcη,hsη,hη01,hη1,?_,?_⟩
  · intro x
    exact (hηgrad x).trans (show H ≤ C by dsimp only [C]; linarith [mul_nonneg hCG.le (mul_nonneg hJ.le hB.le)])
  intro A _ u G _ _ _ _ hPath hRange ht
  let v := fun z => u z+1
  let μ := volume.restrict Q
  let μm := volume.restrict Qm
  let Q₂ := spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) 2) 0 T
  have h₂ : Q₂ ⊆ U := Set.prod_mono (Propagation.quantitativePhysicalBall_mono _ (by norm_num)) subset_rfl
  have hqm₂ : Qm ⊆ Q₂ := Set.prod_mono (Propagation.quantitativePhysicalBall_mono _ (by norm_num))
    (Ioo_subset_Ioo_right (by linarith))
  have hqmq : Q ⊆ Qm := Set.prod_mono (Propagation.quantitativePhysicalBall_mono _ (by norm_num))
    (Ioo_subset_Ioo_right (by norm_num))
  have hsub : μ ≤ μm := Measure.restrict_mono hqmq le_rfl
  have hmu : μm ≤ volume.restrict U := Measure.restrict_mono (hqm₂.trans h₂) le_rfl
  have hsup := hPath.add_const 1
  obtain ⟨L₀,hL₀⟩ := hRange
  have hv : ∃ L, ∀ᵐ z ∂volume.restrict U, 1 ≤ v z ∧ v z ≤ L :=
    ⟨L₀+1,hL₀.mono fun _ hz => ⟨by dsimp only [v]; linarith [hz.1], add_le_add hz.2 le_rfl⟩⟩
  have hu₂' : ∀ᵐ z ∂volume.restrict Q₂, 0 ≤ u z :=
    (hL₀.filter_mono (ae_mono (Measure.restrict_mono h₂ le_rfl))).mono fun _ hz => hz.1
  have hQ₂ : cylinderMeasure (quantitativePhysicalBall (0 : Space n) 2) 0 T = volume.restrict Q₂ :=
    Measure.prod_restrict _ _
  have hm := hPath.1.1.rawEnergy.1.mono_measure (Measure.restrict_mono h₂ le_rfl)
  rw [← hQ₂] at hm hu₂'
  have hn₂ := Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hu₂'
  have hb₂ := FunctionSpaces.Internal.quantitativePhysicalBall_zero (n := n) (2 : ℝ)
  have hs := hTail u (by simpa only [hb₂] using hm.prodMk_right.and hn₂) ht
  have hs₂ : ∀ᵐ τ ∂volume.restrict (Ioo 0 T),
      (∫⁻ x in quantitativePhysicalBall (0 : Space n) 2, ENNReal.ofReal (v (x,τ)^d)) ≤ ENNReal.ofReal M := by
    rw [hb₂] at hn₂ ⊢
    filter_upwards [hs, hn₂] with τ hτ hnτ
    rw [← ofReal_integral_eq_lintegral_ofReal hτ.2.1]
    · exact ENNReal.ofReal_le_ofReal hτ.2.2.2
    · exact hnτ.mono fun _ hx => Real.rpow_nonneg (by linarith) _
  have hHigh' := hHigh A v G hsup hv (hSeed A v G hsup hv hs₂)
  obtain ⟨L₁,hL₁⟩ := hv
  have hvm : ∀ᵐ z ∂μm, 1 ≤ v z ∧ v z ≤ L₁ := ae_mono hmu hL₁
  have hVnon : ∀ᵐ z ∂μm, 0 ≤ v z^q :=
    hvm.mono fun _ hz => Real.rpow_nonneg (zero_le_one.trans hz.1) _
  have hVm := hsup.1.1.rawEnergy.1.mono_measure hmu
  have hVI : IntegrableOn (fun z => v z^q) Qm :=
    (lintegral_ofReal_ne_top_iff_integrable (hVm.aemeasurable.pow_const q).aestronglyMeasurable hVnon).mp
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hHigh')
  have hVB : (∫ z in Qm, v z^q) ≤ B := by
    rw [← ofReal_integral_eq_lintegral_ofReal hVI hVnon] at hHigh'
    exact (ENNReal.ofReal_le_ofReal_iff hB.le).mp hHigh'
  have hVi : Integrable (fun z => v z^q) μ := Integrable.mono_measure hVI hsub
  have hVb : (∫ z, v z^q ∂μ) ≤ B :=
    (integral_mono_measure hsub hVnon hVI).trans hVB
  have hPow : p.val-1+-e ≤ q := by
    dsimp only [q]
    linarith [div_pos p.pos (show 0 < 2*(n:ℝ) by positivity)]
  have hI : (∫⁻ z, ENNReal.ofReal (v z^(p.val-1+-e)) ∂μm) ≤ ENNReal.ofReal B := by
    apply le_trans _ hHigh'
    apply lintegral_mono_ae
    filter_upwards [hvm] with z hz
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le hz.1 hPow)
  let W z := ‖G z‖^p.val * (v z)^(-1-e)
  have hW : (∫⁻ z, ENNReal.ofReal (W z) ∂μ) ≤ ENNReal.ofReal (CG*(J*B)) := by
    have H₀ := (hGrad A v G hsup ⟨L₁,hL₁⟩ (5/4) (3/2) 1 2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith)).1
    rw [show -e-1 = -1-e by ring] at H₀
    calc
      _ = ∫⁻ z, ENNReal.ofReal (v z^(-1-e)*‖G z‖^p.val) ∂μ :=
        lintegral_congr_ae (Eventually.of_forall fun z => congrArg ENNReal.ofReal (mul_comm _ _))
      _ ≤ _ := H₀
      _ ≤ _ := by
        rw [ENNReal.ofReal_mul hCG.le, ENNReal.ofReal_mul hJ.le]
        exact mul_le_mul' le_rfl (mul_le_mul' le_rfl hI)
  have hGm := hPath.1.1.rawEnergy.2.1.mono_measure (hsub.trans hmu)
  have hWm : AEStronglyMeasurable W μ :=
    ((hGm.aemeasurable.norm.pow_const _).mul ((hVm.mono_measure hsub).aemeasurable.pow_const _)).aestronglyMeasurable
  have hvrQ := hvm.filter_mono (ae_mono hsub)
  have hWnon : ∀ᵐ z ∂μ, 0 ≤ W z := hvrQ.mono fun _ hz =>
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (zero_le_one.trans hz.1) _)
  have hWI : Integrable W μ := (lintegral_ofReal_ne_top_iff_integrable hWm hWnon).mp
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hW)
  have hWB : (∫ z, W z ∂μ) ≤ CG*(J*B) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hWI hWnon] at hW
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hW
  have hηm : AEStronglyMeasurable (fun z : Space n × ℝ => smoothSpatialGradient η z.1) μ :=
    ((FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient
      (hη.of_le (by simp))).comp continuous_fst).aestronglyMeasurable
  have hFlux (μ' : Measure (Space n × ℝ)) (hμ' : μ' ≤ μ) :
      Integrable (fun z => inner ℝ (A z (G z)) (smoothSpatialGradient η z.1)) μ ∧
      |∫ z, inner ℝ (A z (G z)) (smoothSpatialGradient η z.1) ∂μ'| ≤ K := by
    obtain ⟨hF,hFb⟩ := coefficient_mass_flux_bound p hp (ν := ν) (Λ := Λ) A
      (show μ ≤ volume from Measure.restrict_le_self)
      e v G (fun z => smoothSpatialGradient η z.1) hGm hηm
      (hvrQ.mono fun _ hz => hz.1) hWI (by rw [heq]; exact hVi)
      hH.le (Eventually.of_forall fun z => hηgrad z.1) hμ'
    rw [heq] at hFb
    refine ⟨hF,hFb.trans ?_⟩
    have hW₀ := integral_nonneg_of_ae hWnon
    have hV₀ := integral_nonneg_of_ae (ae_mono hsub hVnon)
    have hP₀ : 0 ≤ (p.val-1)/p.val := div_nonneg (sub_nonneg.mpr p.one_lt.le) p.pos.le
    have hP₁ : 0 ≤ 1/p.val := by positivity
    have hF₀ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hW₀ (hWB.trans hWC) hP₀) (mul_nonneg hΛ.le hH.le)
    have hF₁ := Real.rpow_le_rpow hV₀ (hVb.trans hBC) hP₁
    exact (mul_le_mul hF₀ hF₁ (Real.rpow_nonneg hV₀ _)
      (mul_nonneg (mul_nonneg hΛ.le hH.le) (Real.rpow_nonneg hC.le _))).trans
      (le_add_of_nonneg_left zero_le_one)
  have hFc := (hFlux μ le_rfl).1
  have hFb : ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 1),
      |∫ z in spaceTimeCylinder D 0 t, inner ℝ (A z (G z)) (smoothSpatialGradient η z.1)| ≤ K := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
    exact (hFlux _ (Measure.restrict_mono (Set.prod_mono subset_rfl (Ioo_subset_Ioo_right ht.2.le)) le_rfl)).2
  have huv := ae_mono (hsub.trans hmu) hL₀
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (hDb.prod
    (Metric.isBounded_Ioo (0:ℝ) 1)).measure_lt_top.ne
  have huLp : MemLp u (ENNReal.ofReal q) μ :=
    memLp_of_bounded (a := 0) (b := L₀) huv (hPath.1.1.rawEnergy.1.mono_measure (hsub.trans hmu)) _
  have huB : (∫ z, (u z)^q ∂μ) ≤ C := by
    have hum := huLp.aestronglyMeasurable.aemeasurable
    have huI := bounded_cold_power (v := v) (hVm.mono_measure hsub).aemeasurable (ae_mono hsub hvm)
      (zero_le_one.trans hq.le)
    have huI' : Integrable (fun z => (u z)^q) μ := by
      refine huI.mono' (hum.pow_const q).aestronglyMeasurable ?_
      filter_upwards [huv] with z hz
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hz.1 _)]
      exact Real.rpow_le_rpow hz.1 (le_add_of_nonneg_right zero_le_one) (zero_le_one.trans hq.le)
    refine (integral_mono_ae huI' hVi ?_).trans (hVb.trans hBC)
    filter_upwards [huv] with z hz
    exact Real.rpow_le_rpow hz.1 (le_add_of_nonneg_right zero_le_one) (zero_le_one.trans hq.le)
  refine ⟨hVI,hVB.trans hBC,hWI,hWB.trans hWC,hFc,hFb,?_⟩
  intro bottom hBottom hTrace hCont hMass
  exact hDonor ⟨hPath, ⟨L₀, hL₀⟩, hBottom, hTrace, hCont⟩ hη hcη hsη hη01 hη1 huLp huB hFc hFb hMass

/-- The buffered closed-path nonlinear test in `eq:weak-harnack` and
`lem:reception`, with the actual cutoff, source and designated gradient. -/
theorem source_le_renormalized_path_endpoints {n : ℕ} (hn : 2 ≤ n) {p : Exponent}
    (hp : 2 < p.val) {ν Λ : ℝ} {A : StructureOperator n} [IsPStructure p ν Λ A]
    {D : Set (Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {a c : ℝ} (hac : a < c)
    {u f : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n} (P : HPath D a c)
    {U : Set (Space n × ℝ)} (hQ : closure D ×ˢ Icc a c ⊆ U)
    (hu : IsWeakSupersolutionWith p A U u G f)
    (hP : ∀ᵐ r ∂timeMeasure a c, IsIdentifiedSlice u P (Time.toClosed r))
    {η : Space n × ℝ → ℝ} (hη : ContDiff ℝ 1 η) (hη0 : ∀ z, 0 ≤ η z)
    (hsη : ∃ K : Set (Space n), IsCompact K ∧ K ⊆ D ∧
      ∀ r ∈ Icc a c, tsupport (fun x => η (x,r)) ⊆ K)
    {N J : ℝ → ℝ} (hN : ContDiff ℝ 1 N) (hJ : ContDiff ℝ 1 J)
    (hder : ∀ r, HasDerivAt J (N r) r) (hN0 : ∀ r, 0 ≤ N r)
    {M L : ℝ} (hNM : ∀ r, N r ≤ M) (hL : ∀ r, |deriv N r| ≤ L)
    {s t : ClosedTime a c} (hst : s.val < t.val) :
    let μ := cylinderMeasure D s.val t.val
    let E := fun r : ClosedTime a c => ∫ x in D, η (x,r.val) * J (P r x)
    let T := fun z => J (u z) * testTimeDerivative η z
    let F := fun z => inner ℝ (A z (G z)) (nonlinearGradient η N u G z)
    let S := fun z => f z * nonlinearValue η N u z
    Integrable T μ ∧ Integrable F μ ∧ Integrable S μ ∧
      (∫ z, S z ∂μ) ≤ E t - E s - (∫ z, T z ∂μ) + (∫ z, F z ∂μ) := by
  have hE := hu.1.rawEnergy.2.2 D ho hb.isCompact_closure a c hac hQ
  have hW := hu.restrict (ho.prod isOpen_Ioo) (fun z hz =>
    hQ ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩)
  exact Internal.source_le_renormalized_path_endpoints (ν := ν) (Λ := Λ)
    hn hp ho hb hac P hW hE hP hη hη0 hsη hN hJ hder hN0 hNM hL hst

/-- The local tensor test in `eq:weak-harnack` for the actual cutoff mass
and flux, with finite pairings obtained from the buffered weak cylinder. -/
theorem cold_mass_distribution {n : ℕ} {p : Exponent} {ν Λ : ℝ} {A : StructureOperator n}
    [IsPStructure p ν Λ A] {U : Set (Space n × ℝ)}
    {D : Set (Space n)} {s t : ℝ} {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hu : IsWeakSupersolutionWith p A U u G) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hst : s < t) (hQ : closure D ×ˢ Icc s t ⊆ U)
    {η : Space n → ℝ} (hη : ContDiff ℝ ∞ η) (hcη : HasCompactSupport η) (hsη : tsupport η ⊆ D)
    (hη0 : ∀ x, 0 ≤ η x) :
    let M := fun a => ∫ x in D, u (x,a) * η x
    let F := fun a => ∫ x in D, inner ℝ (A (x,a) (G (x,a))) (smoothSpatialGradient η x)
    ∀ {θ : ℝ → ℝ}, ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ Ioo s t →
      (∀ a, 0 ≤ θ a) →
      (∫ a in Ioo s t, M a * deriv θ a) ≤ ∫ a in Ioo s t, F a * θ a := by
  have hE := hu.1.rawEnergy.2.2 D hD hDb.isCompact_closure s t hst hQ
  have hW := hu.restrict (hD.prod isOpen_Ioo) (fun z hz =>
    hQ ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩)
  let μ := cylinderMeasure D s t
  have hμ : μ = volume.restrict (spaceTimeCylinder D s t) := Measure.prod_restrict D (Ioo s t)
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo s t)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure
    ((volume.restrict D).prod (volume.restrict (Ioo s t))))
  have hηm : MemLp (fun z : Space n × ℝ => η z.1) ⊤ μ :=
    (hη.continuous.memLp_of_hasCompactSupport hcη : MemLp η ⊤ (volume.restrict D)).comp_fst _
  have hgrad : MemLp (fun z : Space n × ℝ => smoothSpatialGradient η z.1) p.q μ :=
    ((FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient
      (hη.of_le (by simp))).memLp_of_hasCompactSupport
        (FunctionSpaces.Internal.LocalEnergy.Spatial.hasCompactSupport_spatialGradient hcη) :
        MemLp (smoothSpatialGradient η) ⊤ (volume.restrict D)).comp_fst _ |>.mono_exponent le_top
  have hUi := (hE.value_memLp.integrable p.q_one_lt.le).mul_of_top_left hηm
  have hFi := Analysis.Internal.integrable_dual_inner p
    (Propagation.memLp_flux_on_cylinder p (ν := ν) (Λ := Λ) A hE.gradient_memLp) hgrad
  have hU' : IntegrableOn (fun z => u z * η z.1) (spaceTimeCylinder D s t) := by
    rw [IntegrableOn, ← hμ]
    exact hUi
  have hF' : IntegrableOn (fun z => inner ℝ (A z (G z)) (smoothSpatialGradient η z.1))
      (spaceTimeCylinder D s t) := by
    rwa [IntegrableOn, ← hμ]
  intro M F θ hθ hcθ hsθ hθ0
  exact Internal.cold_mass_distribution hW hη hcη hsη hη0 hDb hU' hF' hθ hcθ hsθ hθ0

open FunctionSpaces.Evolution (DirichletDual)

set_option maxHeartbeats 800000 in
/-- In dimension at least two and for p > 2 in the energy class, a bounded p-Laplace energy trace
supplies the initial data for the cold-case weak Harnack argument. -/
private theorem cold_data_of_frozen {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val)
    (hpE : IsEnergyExponent n p) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (h : Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p 0 ((2 : ℝ)^p.val) u G) :
    ColdDataAt hn p hpE (pLaplace p) u G (fun x => u (x,0)) := by
  let T := (2 : ℝ)^p.val
  let U := spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) 8) 0 T
  have h8 : quantitativePhysicalBall (0 : Space n) 8 = euclideanBall 8 := FunctionSpaces.Internal.quantitativePhysicalBall_zero _
  have hT : 0 < T := by dsimp [T]; positivity
  have hU : IsOpen U := (FunctionSpaces.Internal.isOpen_quantitativePhysicalBall _ _).prod isOpen_Ioo
  have hw : Coefficient.IsWeakSupersolutionWith p (pLaplace p) U u G :=
    (Coefficient.isWeakSupersolutionWith_pLaplace_of_isOpen hU).mpr
      (by simpa only [U, h8, euclideanBall, spaceTimeCylinder, T] using h.1)
  refine ⟨⟨hw,?_⟩, ?_, ?_⟩
  · intro D ho hb hc a c hac hsub
    by_cases hD : D.Nonempty
    · obtain ⟨x,hx⟩ := hD
      have ha := (hsub (show (x,a) ∈ closure D ×ˢ Icc a c from ⟨subset_closure hx, le_rfl, hac.le⟩)).2.1
      have hcT := (hsub (show (x,c) ∈ closure D ×ˢ Icc a c from ⟨subset_closure hx, hac.le, le_rfl⟩)).2.2
      have hd : closure D ⊆ euclideanBall 8 := by
        intro y hy
        exact h8 ▸ (hsub (show (y,a) ∈ closure D ×ˢ Icc a c from ⟨hy,le_rfl,hac.le⟩)).1
      obtain ⟨P,z,d,hf,hs⟩ :=
        Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace.Internal.local_source_energy_paths hp h
          D ho hb hc hd a c ha hac hcT
      exact ⟨P,z,d,⟨hf,hs⟩⟩
    · have hD0 : D = ∅ := Set.not_nonempty_iff_eq_empty.mp hD
      let P : HPath D a c := 0
      let d : Time a c → DirichletDual hn p ho hb := 0
      have hE := hw.1.rawEnergy.2.2 D ho hc a c hac hsub
      have hd : MemLp d p.dual.q (timeMeasure a c) := by
        change MemLp (fun _ : Time a c => (0 : DirichletDual hn p ho hb)) p.dual.q (timeMeasure a c)
        exact MemLp.zero' (α := Time a c) (ε := DirichletDual hn p ho hb) (p := p.dual.q) (μ := timeMeasure a c)
      obtain ⟨z,hz⟩ := Coefficient.exists_fullEnergyOn_of_energyOn (hp := hpE) (P := P) (d := d)
        hac hE (ae_of_all _ (fun t => by simp [spatialMeasure, hD0, Filter.EventuallyEq]))
        (by simpa only [Exponent.dual_q] using hd)
        (by
          unfold FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative
          intro v φ hφ hφc hφs
          have hz (t : Time a c) : (0 : HPath D a c).interior t = 0 := rfl
          simp [P,d,hz])
      exact ⟨P,z,d,hz.toIsFullEnergyOn⟩
  · simpa only [U, h8, euclideanBall, spaceTimeCylinder, T] using h.2.1
  · have hrBall := FunctionSpaces.Internal.quantitativePhysicalBall_zero (n := n) (5/4)
    have hr : (0 : ℝ) < 5/4 := by norm_num
    have hr8 : (5/4 : ℝ) < 8 := by norm_num
    have hI : Ioo (0:ℝ) T ⊆ Ico 0 T := fun _ h => ⟨h.1.le,h.2⟩
    obtain ⟨hm,hlim⟩ := h.2.2.2 (5/4) hr hr8 0 ⟨le_rfl,hT⟩
    refine ⟨?_,?_,?_⟩
    · simpa only [spatialMeasure, hrBall, euclideanBall] using hm
    · simpa only [spatialMeasure, hrBall, euclideanBall] using hlim.mono_left (nhdsWithin_mono _ hI)
    · intro t ht
      obtain ⟨hm,hlim⟩ := h.2.2.2 (5/4) hr hr8 t (hI ht)
      exact ⟨by simpa only [spatialMeasure, hrBall, euclideanBall] using hm,
        by simpa only [spatialMeasure, hrBall, euclideanBall] using hlim.mono_left (nhdsWithin_mono _ hI)⟩

/-- In dimension at least two and for p > 2, the bounded p-Laplace energy trace, cold-tail
assumption and sufficient initial mass give the almost-everywhere mass bound and an admissible
slice with both L² traces and positive superlevel fraction. -/
theorem exists_cold_mass_and_slice_constants_pLaplace (n : ℕ) (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val) (σ : ℝ) (hσ : 0 < σ) :
    ∃ C₀ N₀ δ₀ : ℝ, 0 < C₀ ∧ 0 < N₀ ∧ 0 < δ₀ ∧ δ₀ < 1 ∧
      N₀ = C₀/(2*(volume (euclideanBall (n := n) (5/4))).toReal) ∧
      ∀ (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
      Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p 0 ((2 : ℝ)^p.val) u G →
      Regularity.Internal.LocalEnergy.Degenerate.coldTail p.val σ u →
      2*C₀ ≤ (∫ x in euclideanBall (n := n) 1, u (x,0)) →
      (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
        C₀ ≤ (∫ x in euclideanBall (n := n) (5/4), u (x,t))) ∧
      ∃ t ∈ Ioo (0 : ℝ) 1, Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u t ∧
        Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (euclideanBall (n := n) (5/4)) u t 1 ∧
        Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (euclideanBall (n := n) (5/4)) u t (-1) ∧
        ENNReal.ofReal δ₀ * volume (euclideanBall (n := n) (5/4)) ≤
          volume {x ∈ euclideanBall (n := n) (5/4) | N₀ < u (x,t)} := by
  have hpE : IsEnergyExponent n p := Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp
  obtain ⟨C,K,N,δ,η,hC,hK,hN,hδ,heq,hs,hc,hsup,h01,h1,hgrad,hh⟩ :=
    coldMomentsAt hn p hp hpE (ν := 1) (Λ := 1) one_pos one_pos hσ
  have hb (r : ℝ) := FunctionSpaces.Internal.quantitativePhysicalBall_zero (n := n) r
  refine ⟨K,N,δ,hK,hN,hδ.1,hδ.2,by simpa only [hb] using heq,?_⟩
  intro u G h htail hmass
  obtain ⟨hPath,hRange,hBottom,hTrace,hCont⟩ := cold_data_of_frozen hn p hp hpE u G h
  obtain ⟨_,_,_,_,_,_,hd⟩ := hh (pLaplace p) u G hPath hRange htail
  simpa only [hb] using hd (fun x => u (x,0)) hBottom hTrace hCont (by simpa only [hb] using hmass)

end PParabolic.Coefficient.Harnack
