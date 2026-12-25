/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Coefficient.Foundations.Obstacle
import PParabolic.Coefficient.Penalty.RieszBounds
import PParabolic.Coefficient.Resolutivity.Compactness
import PParabolic.Regularity.LocalEnergy.Weak.AveragedResidual.OriginalSourceResidual
import PParabolic.Equation.Weak.Testing.CappedComparison

/-! Local energy, truncation and flux compactness for bounded weak supersolutions. -/

public section
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace PParabolic.Coefficient.Internal

open Coefficient.Internal (noncontact obstacleReaction slabSobolev)
open FunctionSpaces (spatialMeasure ZeroTraceClass)
open FunctionSpaces.Evolution (HPath Time timeMeasure initialTime)
open Equation.LocalEnergy.Weak
  (HasEnergyOn cylinderMeasure testTimeDerivative testSpatialGradient SignedCapDistribution
    BottomCapAverage bottomCapAverage_of_zero_initial_path)
open Equation.Internal.LocalEnergy.Weak
  (ae_timeMeasure_iff ae_spatial_sections cappedPositivePart hasEnergyOn_of_profile)
open Equation.Internal.LocalEnergy.Weak.AveragedResidual
  (sourceTimeExtension sourceTimeExtension_memLp backwardDifference_forced_residual)

/-- The compact-set estimates give one bound
for all bounded pairs realizing their positive residuals. -/
private theorem bounded_riesz_energy_mass_on_compact {n : ℕ} (p : Exponent) {ν Λ : ℝ}
    (A : StructureOperator n) [IsPStructure p ν Λ A]
    {U : Set (Space n × ℝ)} (hU : IsOpen U) {M : ℝ} (hM : 0 ≤ M)
    (K : Set (Space n × ℝ)) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) (μ : Measure U),
        IsRieszMeasureWith p A U u G μ →
        (∀ᵐ z ∂volume.restrict U, ‖u z‖ ≤ M) →
        (∫ z in K, ‖G z‖ ^ p.val) + (μ (Subtype.val ⁻¹' K)).toReal ≤ C := by
  classical
  -- An unbounded family would give a sequence violating every common cutoff bound.
  by_contra! h
  have hbad (j : ℕ) := h (j : ℝ) (Nat.cast_nonneg j)
  choose u G μ hμ hu hlarge using hbad
  have hG := Internal.rieszGradientBound (ν := ν) (Λ := Λ) A hU hM u G μ hμ hu
  have hF (L : Set (Space n × ℝ)) (hL : IsCompact L) (hLU : L ⊆ U) :
      ∃ D : ℝ, 0 ≤ D ∧ ∀ j,
        MemLp (fun z => A z (G j z)) 1 (volume.restrict L) ∧
        eLpNorm (fun z => A z (G j z)) 1 (volume.restrict L) ≤ ENNReal.ofReal D := by
    let : IsFiniteMeasure (volume.restrict L) := isFiniteMeasure_restrict.mpr hL.measure_lt_top.ne
    obtain ⟨_, D, _, hD, hflux⟩ :=
      Internal.rieszFluxBounds p (ν := ν) (Λ := Λ) A G hG L hL hLU
    exact ⟨D, hD, fun j => ⟨(hflux j).1.mono_exponent p.dual.q_one_lt.le, (hflux j).2.2⟩⟩
  obtain ⟨B, hB, hgrad⟩ := hG K hK hKU
  obtain ⟨D, _, hmass⟩ := Internal.rieszMassBound hU hM u G μ hμ hu hF K hK hKU
  obtain ⟨j, hj⟩ := exists_nat_gt (B ^ p.val + D)
  have henergy : (∫ z in K, ‖G j z‖ ^ p.val) ≤ B ^ p.val := by
    have hle := (hgrad j).2
    rw [(hgrad j).1.eLpNorm_eq_integral_rpow_norm p.q_ne_zero p.q_lt_top.ne, p.q_toReal] at hle
    have hnonneg : 0 ≤ ∫ z in K, ‖G j z‖ ^ p.val :=
      integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
    have hpower := Real.rpow_le_rpow (Real.rpow_nonneg hnonneg _)
      ((ENNReal.ofReal_le_ofReal_iff hB).mp hle) p.pos.le
    rwa [← Real.rpow_mul hnonneg, inv_mul_cancel₀ p.pos.ne', Real.rpow_one] at hpower
  exact (not_lt_of_ge (add_le_add henergy (hmass j))) (hj.trans (hlarge j))

/-- A common compact-set bound for gradient energy and Riesz mass. -/
theorem _root_.PParabolic.Coefficient.Internal.boundedRieszEnergyMassOnCompact {n : ℕ} (p : Exponent) {ν Λ : ℝ}
    (A : StructureOperator n) [IsPStructure p ν Λ A]
    {U : Set (Space n × ℝ)} (hU : IsOpen U) {M : ℝ} (hM : 0 ≤ M)
    (K : Set (Space n × ℝ)) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) (μ : Measure U),
        IsRieszMeasureWith p A U u G μ →
        (∀ᵐ z ∂volume.restrict U, ‖u z‖ ≤ M) →
        (∫ z in K, ‖G z‖ ^ p.val) + (μ (Subtype.val ⁻¹' K)).toReal ≤ C :=
  bounded_riesz_energy_mass_on_compact p (ν := ν) (Λ := Λ) A hU hM K hK hKU

set_option linter.unusedVariables false in
/-- Bounded weak supersolutions have uniformly bounded local gradient energy
and Riesz mass. -/
theorem boundedSupersolutionLocalEnergySource {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (U : Set (Space n × ℝ)) (hU : IsOpen U) (M : ℝ) (hM : 0 ≤ M)
    (Q : Set (Space n × ℝ)) (hQ : IsOpen Q) (hQc : IsCompact (closure Q))
    (hQU : closure Q ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u : (Space n × ℝ) → ℝ) (G : (Space n × ℝ) → HilbertVec n),
        _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A U u G →
        (∀ᵐ z ∂volume.restrict U, u z ∈ Icc 0 M) →
        ∃ μ : Measure U, IsRieszMeasureWith p A U u G μ ∧
          (∫ z in Q, ‖G z‖ ^ p.val) + (μ (Subtype.val ⁻¹' Q)).toReal ≤ C := by
  obtain ⟨C, hC, hbound⟩ :=
    bounded_riesz_energy_mass_on_compact p (ν := ν) (Λ := Λ) A hU hM (closure Q) hQc hQU
  refine ⟨C, hC, fun u G hu hb => ?_⟩
  obtain ⟨μ, hμ⟩ := (existsUnique_rieszMeasureWith hu).exists
  have hb' : ∀ᵐ z ∂volume.restrict U, ‖u z‖ ≤ M :=
    hb.mono fun _ hz => (Real.norm_of_nonneg hz.1).trans_le hz.2
  have hG := (hμ.1.rawEnergy.memLp_compact hU hQc hQU).2
  have hGi : Integrable (fun z => ‖G z‖ ^ p.val) (volume.restrict (closure Q)) := by
    simpa only [p.q_toReal] using
      memLp_one_iff_integrable.mp (hG.norm_rpow p.q_ne_zero p.q_lt_top.ne)
  have henergy : (∫ z in Q, ‖G z‖ ^ p.val) ≤ ∫ z in closure Q, ‖G z‖ ^ p.val :=
    setIntegral_mono_set hGi
      (Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)
      (Eventually.of_forall subset_closure)
  let : IsLocallyFiniteMeasure μ := hμ.2.1
  have hK : IsCompact (Subtype.val ⁻¹' closure Q : Set U) :=
    Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hQc
      (by simpa only [Subtype.range_coe] using hQU)
  have hmass : (μ (Subtype.val ⁻¹' Q)).toReal ≤ (μ (Subtype.val ⁻¹' closure Q)).toReal :=
    ENNReal.toReal_mono hK.measure_lt_top.ne (measure_mono (preimage_mono subset_closure))
  exact ⟨μ, hμ, (add_le_add henergy hmass).trans (hbound u G μ hμ hb')⟩

set_option linter.unusedVariables false in
/-- The monotonicity pairing on the value band of two bounded weak supersolutions
is bounded linearly in the band width. -/
theorem twoSupersolutionTruncation {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (U : Set (Space n × ℝ)) (hU : IsOpen U) (M : ℝ) (hM : 0 ≤ M)
    (Q : Set (Space n × ℝ)) (hQ : IsOpen Q) (hQc : IsCompact (closure Q))
    (hQU : closure Q ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (v w : (Space n × ℝ) → ℝ) (G H : (Space n × ℝ) → HilbertVec n),
        _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A U v G → _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A U w H →
        (∀ᵐ z ∂volume.restrict U, v z ∈ Icc 0 M) →
        (∀ᵐ z ∂volume.restrict U, w z ∈ Icc 0 M) →
        ∀ ε ∈ Ioo (0 : ℝ) 1,
          (∫ z in Q ∩ {z | |v z - w z| < ε},
            inner ℝ (A z (G z) - A z (H z)) (G z - H z)) ≤ C * ε := by
  classical
  -- Interleave the two supersolutions of each putative counterexample so that
  -- the signed Riesz test applies to all of them with one constant.
  by_contra! h
  have hbad (j : ℕ) := h (j : ℝ) (Nat.cast_nonneg j)
  choose v w G H hv hw hvb hwb ε hε hlarge using hbad
  choose μ hμ using fun j => (existsUnique_rieszMeasureWith (hv j)).exists
  choose η hη using fun j => (existsUnique_rieszMeasureWith (hw j)).exists
  let u (k : ℕ) := if k % 2 = 0 then v (k / 2) else w (k / 2)
  let D (k : ℕ) := if k % 2 = 0 then G (k / 2) else H (k / 2)
  let ρ (k : ℕ) := if k % 2 = 0 then μ (k / 2) else η (k / 2)
  have hρ (k : ℕ) : IsRieszMeasureWith p A U (u k) (D k) (ρ k) := by
    by_cases hk : k % 2 = 0
    · simpa only [u, D, ρ, if_pos hk] using hμ (k / 2)
    · simpa only [u, D, ρ, if_neg hk] using hη (k / 2)
  have hb (k : ℕ) : ∀ᵐ z ∂volume.restrict U, ‖u k z‖ ≤ M := by
    have hcap : ∀ᵐ z ∂volume.restrict U, u k z ∈ Icc 0 M := by
      by_cases hk : k % 2 = 0
      · simpa only [u, if_pos hk] using hvb (k / 2)
      · simpa only [u, if_neg hk] using hwb (k / 2)
    exact hcap.mono fun _ hz => (Real.norm_of_nonneg hz.1).trans_le hz.2
  -- Use the compact form of the local energy and source estimate on each collar.
  have hlocal (K : Set (Space n × ℝ)) (hK : IsCompact K) (hKU : K ⊆ U) :
      ∃ B : ℝ, 0 ≤ B ∧ ∀ k,
        (∫ z in K, ‖D k z‖ ^ p.val) + (ρ k).real (Subtype.val ⁻¹' K) ≤ B := by
    obtain ⟨B, hB, hest⟩ :=
      bounded_riesz_energy_mass_on_compact p (ν := ν) (Λ := Λ) A hU hM K hK hKU
    exact ⟨B, hB, fun k => hest (u k) (D k) (ρ k) (hρ k) (hb k)⟩
  have hgrad (K : Set (Space n × ℝ)) (hK : IsCompact K) (hKU : K ⊆ U) :
      ∃ B : ℝ, 0 ≤ B ∧ ∀ k,
        MemLp (D k) p.q (volume.restrict K) ∧
          eLpNorm (D k) p.q (volume.restrict K) ≤ ENNReal.ofReal B := by
    obtain ⟨B, hB, hest⟩ := hlocal K hK hKU
    refine ⟨B ^ p.val⁻¹, Real.rpow_nonneg hB _, fun k => ?_⟩
    have hD := ((hρ k).1.rawEnergy.memLp_compact hU hK hKU).2
    refine ⟨hD, ?_⟩
    rw [hD.eLpNorm_eq_integral_rpow_norm p.q_ne_zero p.q_lt_top.ne, p.q_toReal]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
      (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)
      ((le_add_of_nonneg_right ENNReal.toReal_nonneg).trans (hest k))
      (inv_nonneg.mpr p.pos.le))
  have hflux (K : Set (Space n × ℝ)) (hK : IsCompact K) (hKU : K ⊆ U) :
      ∃ B : ℝ, 0 ≤ B ∧ ∀ k,
        MemLp (fun z => A z (D k z)) p.dual.q (volume.restrict K) ∧
          eLpNorm (fun z => A z (D k z)) 1 (volume.restrict K) ≤ ENNReal.ofReal B := by
    obtain ⟨_, B, _, hB, hest⟩ := Internal.rieszFluxBounds p (ν := ν) (Λ := Λ) A D hgrad K hK hKU
    exact ⟨B, hB, fun k => ⟨(hest k).1, (hest k).2.2⟩⟩
  have hmass (K : Set (Space n × ℝ)) (hK : IsCompact K) (hKU : K ⊆ U) :
      ∃ B : ℝ, 0 ≤ B ∧ ∀ k, (ρ k).real (Subtype.val ⁻¹' K) ≤ B := by
    obtain ⟨B, hB, hest⟩ := hlocal K hK hKU
    exact ⟨B, hB, fun k => (le_add_of_nonneg_left
      (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)).trans (hest k)⟩
  obtain ⟨B, _, hband⟩ := Internal.rieszDefectBand p (ν := ν) (Λ := Λ) A hU hM u D ρ
    hρ hb hflux hmass (closure Q) hQc hQU
  obtain ⟨j, hj⟩ := exists_nat_gt B
  have hindices : (2 * j) % 2 = 0 ∧ (2 * j + 1) % 2 ≠ 0 ∧
      (2 * j) / 2 = j ∧ (2 * j + 1) / 2 = j := by omega
  have hbound := hband (2 * j) (2 * j + 1) (hε j).1
  simp only [u, D, if_pos hindices.1, if_neg hindices.2.1, hindices.2.2.1,
    hindices.2.2.2] at hbound
  let S := {z | |v j z - w j z| < ε j}
  let r := fun z => inner ℝ (A z (G j z) - A z (H j z)) (G j z - H j z)
  have hG := ((hv j).1.rawEnergy.memLp_compact hU hQc hQU).2
  have hH := ((hw j).1.rawEnergy.memLp_compact hU hQc hQU).2
  have hF := (memLp_flux p (ν := ν) (Λ := Λ) A Measure.restrict_le_self hG).sub
    (memLp_flux p (ν := ν) (Λ := Λ) A Measure.restrict_le_self hH)
  have hr : Integrable r (volume.restrict (closure Q)) :=
    Analysis.Internal.integrable_dual_inner p hF (hG.sub hH)
  have hrpos : ∀ᵐ z ∂volume.restrict (closure Q ∩ S), 0 ≤ r z := by
    filter_upwards [ae_mono Measure.restrict_le_self
      (IsPStructure.strictMono (p := p) (ν := ν) (Λ := Λ) (𝒜 := A))] with z hz
    by_cases heq : G j z = H j z
    · simp [r, heq]
    · exact (hz _ _ heq).le
  have hmono : (∫ z in Q ∩ S, r z) ≤ ∫ z in closure Q ∩ S, r z :=
    setIntegral_mono_set (hr.mono_measure (Measure.restrict_mono inter_subset_left le_rfl))
      hrpos (Eventually.of_forall (inter_subset_inter_left S subset_closure))
  exact (not_lt_of_ge (hmono.trans hbound))
    ((mul_lt_mul_of_pos_right hj (hε j).1).trans (hlarge j))

/-- On each compact subset, the measurable monotonicity gap and the
value-band estimate control the separated-gradient set. -/
private theorem gradient_cauchy_of_truncation {n : ℕ} (p : Exponent) {ν Λ : ℝ}
    (A : StructureOperator n) [IsPStructure p ν Λ A]
    {K : Set (Space n × ℝ)} (hK : IsCompact K)
    (u : ℕ → (Space n × ℝ) → ℝ) (G : ℕ → (Space n × ℝ) → HilbertVec n)
    (v : (Space n × ℝ) → ℝ)
    (hu : ∀ i, AEStronglyMeasurable (u i) (volume.restrict K))
    (hlim : ∀ᵐ z ∂volume.restrict K, Tendsto (fun j => u j z) atTop (𝓝 (v z)))
    {B C : ℝ} (hB : 0 ≤ B)
    (hG : ∀ i, MemLp (G i) p.q (volume.restrict K) ∧
      eLpNorm (G i) p.q (volume.restrict K) ≤ ENNReal.ofReal B)
    (hC : 0 ≤ C)
    (hband : ∀ i j (e : ℝ), e ∈ Ioo (0 : ℝ) 1 →
      (∫ z in K ∩ {z | |u i z - u j z| < e},
        inner ℝ (A z (G i z) - A z (G j z)) (G i z - G j z)) ≤ C * e)
    (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun ij : ℕ × ℕ => (volume.restrict K) {z | δ ≤ ‖G ij.1 z - G ij.2 z‖})
      (atTop ×ˢ atTop) (𝓝 0) := by
  let μ : Measure (Space n × ℝ) := volume.restrict K
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  let b := min ε 1 / 2 / 2 / 2
  have hb : 0 < b := ENNReal.half_pos
    (ENNReal.half_pos (ENNReal.half_pos (lt_min hε zero_lt_one).ne').ne').ne'
  have hbtop : b ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top
    (ENNReal.half_le_self.trans (ENNReal.half_le_self.trans
      (ENNReal.half_le_self.trans (min_le_right _ _))))
  have hbudget : ((b + b) + (b + b)) + b ≤ ε := by
    calc
      _ ≤ ((b + b) + (b + b)) + ((b + b) + (b + b)) :=
        add_le_add le_rfl ((le_self_add : b ≤ b + b).trans le_self_add)
      _ ≤ ε := by simp only [b, ENNReal.add_halves, min_le_left]
  have hGn (i : ℕ) : MemLp (G i) p.q μ ∧ lpNorm (G i) p.q μ ≤ B := by
    refine ⟨(hG i).1, ?_⟩
    rw [← toReal_eLpNorm]
    exact ENNReal.toReal_le_of_le_ofReal hB (hG i).2
  obtain ⟨R, htail⟩ := Internal.exists_uniform_gradient_tail p G hGn b hb hbtop
  have hfield := ae_mono (Measure.restrict_le_self (s := K))
    ((IsPStructure.continuous (p := p) (ν := ν) (Λ := Λ) (𝒜 := A)).and
      (IsPStructure.strictMono (p := p) (ν := ν) (Λ := Λ) (𝒜 := A)))
  obtain ⟨gap, hgap, hgapPos⟩ := Internal.exists_field_gap A
    (fun ξ => ((IsPStructure.measurable (p := p) (ν := ν) (Λ := Λ) (𝒜 := A) ξ).aemeasurable).mono_measure
      Measure.restrict_le_self)
    hfield R δ hδ
  obtain ⟨t, ht, hsmall⟩ := Internal.exists_small_gap_sublevel
    hgap (hgapPos.mono fun _ hz => hz.1) b hb
  let e := min (1 / 2 : ℝ) (t * b.toReal / (C + 1))
  have hCp : 0 < C + 1 := add_pos_of_nonneg_of_pos hC one_pos
  have hbReal := ENNReal.toReal_pos hb.ne' hbtop
  have he : e ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min (by norm_num) (div_pos (mul_pos ht hbReal) hCp),
      (min_le_left _ _).trans_lt (by norm_num)⟩
  have heC : C * e ≤ t * b.toReal := by
    calc
      C * e ≤ C * (t * b.toReal / (C + 1)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC
      _ ≤ t * b.toReal := by
        rw [← mul_div_assoc, div_le_iff₀ hCp, mul_add, mul_one, mul_comm C]
        exact le_add_of_nonneg_right (mul_nonneg ht.le hbReal.le)
  have hval := (tendstoInMeasure_iff_norm.mp (tendstoInMeasure_of_tendsto_ae hu hlim))
    (e / 2) (half_pos he.1)
  have hvalSmall := ENNReal.tendsto_nhds_zero.mp hval (b / 2) (ENNReal.half_pos hb.ne')
  filter_upwards [hvalSmall.prod_mk hvalSmall] with ij hij
  let P := {z | |u ij.1 z - u ij.2 z| < e}
  let T (i : ℕ) := {z | R ≤ ‖G i z‖}
  let E := {z | gap z ≤ t}
  let S := {z | δ ≤ ‖G ij.1 z - G ij.2 z‖} ∩
    ({z | ‖G ij.1 z‖ ≤ R} ∩ ({z | ‖G ij.2 z‖ ≤ R} ∩ ({z | t ≤ gap z} ∩ P)))
  let d := fun z => inner ℝ (A z (G ij.1 z) - A z (G ij.2 z)) (G ij.1 z - G ij.2 z)
  have hP : NullMeasurableSet P μ := by
    simpa only [P, ← Real.norm_eq_abs, Pi.sub_apply] using
      nullMeasurableSet_lt ((hu ij.1).sub (hu ij.2)).aemeasurable.norm (aemeasurable_const (b := e))
  have hnorm (i : ℕ) : AEMeasurable (fun z => ‖G i z‖) μ := (hG i).1.aemeasurable.norm
  have hdiff : AEMeasurable (fun z => ‖G ij.1 z - G ij.2 z‖) μ :=
    ((hG ij.1).1.sub (hG ij.2).1).aemeasurable.norm
  have hS : NullMeasurableSet S μ :=
    (hdiff.nullMeasurableSet_preimage measurableSet_Ici).inter
      (((hnorm ij.1).nullMeasurableSet_preimage measurableSet_Iic).inter
        (((hnorm ij.2).nullMeasurableSet_preimage measurableSet_Iic).inter
          ((hgap.aemeasurable.nullMeasurableSet_preimage measurableSet_Ici).inter hP)))
  have hbad : μ Pᶜ ≤ b := by
    have hsub : Pᶜ ⊆ {z | e / 2 ≤ ‖u ij.1 z - v z‖} ∪ {z | e / 2 ≤ ‖u ij.2 z - v z‖} := by
      intro z hz
      by_contra hn
      simp only [mem_union, mem_ofPred_eq, not_or, not_le, Real.norm_eq_abs] at hn
      have hz' : e ≤ dist (u ij.1 z) (u ij.2 z) := by
        simpa only [P, mem_compl_iff, mem_ofPred_eq, not_lt, Real.dist_eq] using hz
      have htri := dist_triangle (u ij.1 z) (v z) (u ij.2 z)
      rw [dist_comm (v z) (u ij.2 z)] at htri
      simp only [Real.dist_eq] at hz' htri
      linarith only [hz', htri, hn.1, hn.2]
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by
      rw [← ENNReal.add_halves b]
      exact add_le_add hij.1 hij.2))
  have hF (i : ℕ) := memLp_flux p (ν := ν) (Λ := Λ) A Measure.restrict_le_self (hG i).1
  have hd : Integrable d μ := Analysis.Internal.integrable_dual_inner p
    ((hF ij.1).sub (hF ij.2)) ((hG ij.1).1.sub (hG ij.2).1)
  have hd₀ : 0 ≤ᵐ[μ] d := by
    filter_upwards [hfield] with z hz
    by_cases h : G ij.1 z = G ij.2 z
    · simp [d, h]
    · exact (hz.2 _ _ h).le
  have hmass : ENNReal.ofReal t * μ S ≤ ∫⁻ z, ENNReal.ofReal (d z) ∂(μ.restrict P) := by
    rw [← lintegral_indicator_const₀ hS, ← lintegral_indicator₀ hP]
    apply lintegral_mono_ae
    filter_upwards [hgapPos] with z hz
    by_cases h : z ∈ S
    · rw [indicator_of_mem h, indicator_of_mem h.2.2.2.2]
      exact ENNReal.ofReal_le_ofReal (h.2.2.2.1.trans (hz.2 _ _ h.2.1 h.2.2.1 h.1))
    · rw [indicator_of_notMem h]
      exact bot_le
  have hrestrict : μ.restrict P = volume.restrict (K ∩ P) := by
    rw [Measure.restrict_restrict₀ hP, inter_comm]
  have hSsmall : μ S ≤ b := by
    apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top).mp
    refine hmass.trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hd.mono_measure Measure.restrict_le_self)
      (ae_mono Measure.restrict_le_self hd₀), hrestrict, ← ENNReal.ofReal_toReal hbtop,
      ← ENNReal.ofReal_mul ht.le]
    exact ENNReal.ofReal_le_ofReal ((hband ij.1 ij.2 e he).trans heC)
  have hcover : {z | δ ≤ ‖G ij.1 z - G ij.2 z‖} ⊆ ((T ij.1 ∪ T ij.2) ∪ (E ∪ Pᶜ)) ∪ S := by
    intro z hz
    by_cases h₁ : z ∈ T ij.1
    · exact Or.inl (Or.inl (Or.inl h₁))
    by_cases h₂ : z ∈ T ij.2
    · exact Or.inl (Or.inl (Or.inr h₂))
    by_cases h₃ : z ∈ E
    · exact Or.inl (Or.inr (Or.inl h₃))
    by_cases h₄ : z ∈ P
    · have h₁' : ‖G ij.1 z‖ ≤ R := le_of_not_ge h₁
      have h₂' : ‖G ij.2 z‖ ≤ R := le_of_not_ge h₂
      have h₃' : t ≤ gap z := le_of_not_ge h₃
      exact Or.inr ⟨hz, h₁', h₂', h₃', h₄⟩
    · exact Or.inl (Or.inr (Or.inr h₄))
  calc
    _ ≤ μ (((T ij.1 ∪ T ij.2) ∪ (E ∪ Pᶜ)) ∪ S) := measure_mono hcover
    _ ≤ ((μ (T ij.1) + μ (T ij.2)) + (μ E + μ Pᶜ)) + μ S :=
      (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
        (add_le_add (measure_union_le _ _) (measure_union_le _ _))) le_rfl)
    _ ≤ ((b + b) + (b + b)) + b :=
      add_le_add (add_le_add (add_le_add (htail _) (htail _)) (add_le_add hsmall hbad)) hSsmall
    _ ≤ ε := hbudget

set_option linter.unusedVariables false in
/-- In dimension at least two and the Wiener exponent range, a uniformly bounded nonnegative
sequence of weak supersolutions on an open set for one structural field with an
almost-everywhere limit has a weak supersolution as its limit. The gradients converge locally in
measure and the fluxes converge against local dual tests, with the same limiting gradient. -/
theorem boundedSupersolutionFluxCompactness {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (U : Set (Space n × ℝ)) (hU : IsOpen U) (M : ℝ) (hM : 0 ≤ M)
    (uj : ℕ → (Space n × ℝ) → ℝ) (Gj : ℕ → (Space n × ℝ) → HilbertVec n)
    (u : (Space n × ℝ) → ℝ) (hj : ∀ j, _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A U (uj j) (Gj j))
    (hcap : ∀ j, ∀ᵐ z ∂volume.restrict U, uj j z ∈ Icc 0 M)
    (hae : ∀ᵐ z ∂volume.restrict U, Tendsto (fun j => uj j z) atTop (𝓝 (u z))) :
    ∃ G : (Space n × ℝ) → HilbertVec n, _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A U u G ∧
      (∀ (Q : Set (Space n × ℝ)) (hQ : IsOpen Q) (hQc : IsCompact (closure Q))
        (hQU : closure Q ⊆ U), TendstoInMeasure (volume.restrict Q) Gj atTop G ∧
        (∀ j, MemLp (fun z => A z (Gj j z)) p.dual.q (volume.restrict Q)) ∧
        MemLp (fun z => A z (G z)) p.dual.q (volume.restrict Q) ∧
        ∀ H : (Space n × ℝ) → HilbertVec n, MemLp H p.q (volume.restrict Q) →
          Tendsto (fun j => ∫ z in Q, inner ℝ (A z (Gj j z)) (H z)) atTop
            (𝓝 (∫ z in Q, inner ℝ (A z (G z)) (H z)))) ∧
      (∀ φ : Analysis.smoothTestSubmodule U,
        Tendsto (fun j => ∫ z in U, weakIntegrand A (uj j) (Gj j) φ z) atTop
          (𝓝 (∫ z in U, weakIntegrand A u G φ z))) := by
  choose ρ hρ using fun j => (existsUnique_rieszMeasureWith (hj j)).exists
  have hb (j : ℕ) : ∀ᵐ z ∂volume.restrict U, ‖uj j z‖ ≤ M :=
    (hcap j).mono fun _ hz => (Real.norm_of_nonneg hz.1).trans_le hz.2
  have hgrad := Internal.rieszGradientBound (ν := ν) (Λ := Λ) A hU hM uj Gj ρ hρ hb
  have hmeas (j : ℕ) := (hj j).1.rawEnergy.1
  have hband (K : Set (Space n × ℝ)) (hK : IsCompact K) (hKU : K ⊆ U) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ i j (e : ℝ), e ∈ Ioo (0 : ℝ) 1 →
        (∫ z in K ∩ {z | |uj i z - uj j z| < e},
          inner ℝ (A z (Gj i z) - A z (Gj j z)) (Gj i z - Gj j z)) ≤ C * e := by
    obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU hKU
    have hcl : closure (interior L) ⊆ L := closure_minimal interior_subset hL.isClosed
    obtain ⟨C, hC, hest⟩ := twoSupersolutionTruncation hn p hp ν Λ ν₁ A U hU M hM
      (interior L) isOpen_interior (hL.of_isClosed_subset isClosed_closure hcl) (hcl.trans hLU)
    refine ⟨C, hC, fun i j e he => ?_⟩
    let P := {z | |uj i z - uj j z| < e}
    let d := fun z => inner ℝ (A z (Gj i z) - A z (Gj j z)) (Gj i z - Gj j z)
    have hGi (k : ℕ) := ((hj k).1.rawEnergy.memLp_compact hU hL hLU).2
    have hF (k : ℕ) := memLp_flux p (ν := ν) (Λ := Λ) A Measure.restrict_le_self (hGi k)
    have hd : Integrable d (volume.restrict L) := Analysis.Internal.integrable_dual_inner p
      ((hF i).sub (hF j)) ((hGi i).sub (hGi j))
    have hd₀ : 0 ≤ᵐ[volume.restrict (interior L ∩ P)] d := by
      filter_upwards [ae_mono Measure.restrict_le_self
        (IsPStructure.strictMono (p := p) (ν := ν) (Λ := Λ) (𝒜 := A))] with z hz
      by_cases h : Gj i z = Gj j z
      · simp [d, h]
      · exact (hz _ _ h).le
    exact (setIntegral_mono_set
      (hd.mono_measure (Measure.restrict_mono_set _ (inter_subset_left.trans interior_subset)))
      hd₀ (Eventually.of_forall (inter_subset_inter_left P hKL))).trans
      (hest (uj i) (uj j) (Gj i) (Gj j) (hj i) (hj j) (hcap i) (hcap j) e he)
  obtain ⟨G, hGmeas, hlocal⟩ :=
    Regularity.Internal.LocalEnergy.Weak.exists_global_limit_of_compact_cauchy p U hU Gj hgrad
      (fun K hK hKU δ hδ => by
        obtain ⟨B, hB, hGb⟩ := hgrad K hK hKU
        obtain ⟨C, hC, hCb⟩ := hband K hK hKU
        have hm : volume.restrict K ≤ volume.restrict U := Measure.restrict_mono_set _ hKU
        rw [← prod_atTop_atTop_eq]
        exact gradient_cauchy_of_truncation p (ν := ν) (Λ := Λ) A hK uj Gj u
          (fun j => (hmeas j).mono_measure hm) (ae_mono hm hae) hB hGb hC hCb δ hδ)
  have hval := Regularity.Internal.LocalEnergy.Weak.bounded_values_tendsto_eLpNorm
    p U M uj u hmeas hcap hae
  have henergy : Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G := by
    refine ⟨aestronglyMeasurable_of_tendsto_ae atTop hmeas hae, hGmeas, ?_⟩
    intro D hD hDc a b hab hQ
    let K := closure D ×ˢ Icc a b
    have hK : IsCompact K := hDc.prod isCompact_Icc
    have hsub : spaceTimeCylinder D a b ⊆ K := by
      intro z hz
      exact ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩
    have hm : cylinderMeasure D a b ≤ volume.restrict K := by
      rw [show cylinderMeasure D a b = volume.restrict (spaceTimeCylinder D a b)
        from Measure.prod_restrict D (Ioo a b)]
      exact Measure.restrict_mono_set _ hsub
    obtain ⟨hGmem, hGlim, _⟩ := hlocal K hK hQ
    obtain ⟨humem, hulim⟩ := hval K hK hQ
    exact Equation.LocalEnergy.Weak.HasEnergyOn.Internal.of_valueLp_gradientL1_limit p D
      (hDc.isBounded.subset subset_closure) a b uj Gj u G
      (fun j => (hj j).1.rawEnergy.2.2 D hD hDc a b hab hQ)
      (humem.mono_measure hm) (hGmem.mono_measure hm)
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hulim
        (fun _ => bot_le) (fun _ => eLpNorm_mono_measure _ hm))
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hGlim
        (fun _ => bot_le) (fun _ => eLpNorm_mono_measure _ hm))
  let F (j : ℕ) (z : Space n × ℝ) := A z (Gj j z)
  let L (z : Space n × ℝ) := A z (G z)
  have hflux (K : Set (Space n × ℝ)) (hK : IsCompact K) (hKU : K ⊆ U)
      (S : Set (Space n × ℝ)) (hSK : S ⊆ K) :
      TendstoInMeasure (volume.restrict S) Gj atTop G ∧
      (∀ j, MemLp (F j) p.dual.q (volume.restrict S)) ∧ MemLp L p.dual.q (volume.restrict S) ∧
      ∀ H : (Space n × ℝ) → HilbertVec n, MemLp H p.q (volume.restrict S) →
        Tendsto (fun j => ∫ z in S, inner ℝ (F j z) (H z)) atTop
          (𝓝 (∫ z in S, inner ℝ (L z) (H z))) := by
    let m := (volume : Measure (Space n × ℝ)).restrict S
    have hm : m ≤ volume.restrict K := Measure.restrict_mono_set _ hSK
    let : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
    let : IsFiniteMeasure m := isFiniteMeasure_of_le _ hm
    obtain ⟨hGmem, _, hlim⟩ := hlocal K hK hKU
    have hGs : TendstoInMeasure m Gj atTop G := by
      intro δ hδ
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hlim δ hδ)
        (fun _ => bot_le) (fun _ => hm _)
    obtain ⟨C, _, hC, _, hbound⟩ := Internal.rieszFluxBounds p (ν := ν) (Λ := Λ) A Gj hgrad K hK hKU
    have hF (j : ℕ) : MemLp (F j) p.dual.q m := ((hbound j).1).mono_measure hm
    have hL : MemLp L p.dual.q m :=
      memLp_flux p (ν := ν) (Λ := Λ) A Measure.restrict_le_self (hGmem.mono_measure hm)
    have hFm : TendstoInMeasure m F atTop L := by
      apply (exists_seq_tendstoInMeasure_atTop_iff fun j => (hF j).aestronglyMeasurable).mpr
      intro σ hσ
      obtain ⟨τ, hτ, hlimG⟩ := (hGs.comp hσ.tendsto_atTop).exists_seq_tendsto_ae
      refine ⟨τ, hτ, ?_⟩
      filter_upwards [hlimG, ae_mono Measure.restrict_le_self
        (IsPStructure.continuous (p := p) (ν := ν) (Λ := Λ) (𝒜 := A))] with z hz hc
      exact (hc.tendsto (G z)).comp hz
    exact ⟨hGs, hF, hL, Internal.tendsto_integral_inner_of_bounded_flux
      m p F L hF hL C hC
      (fun j => (eLpNorm_mono_measure _ hm).trans (hbound j).2.1) hFm⟩
  have htest (φ : Analysis.smoothTestSubmodule U) :
      Tendsto (fun j => ∫ z in U, weakIntegrand A (uj j) (Gj j) φ z) atTop
        (𝓝 (∫ z in U, weakIntegrand A u G φ z)) := by
    let K := tsupport φ.val
    let m := (volume : Measure (Space n × ℝ)).restrict K
    have hK : IsCompact K := φ.property.2.1
    have hKU : K ⊆ U := φ.property.2.2
    obtain ⟨_, hF, hL, hpair⟩ := hflux K hK hKU K subset_rfl
    obtain ⟨humem, hulim⟩ := hval K hK hKU
    have huj (j : ℕ) := ((hj j).1.rawEnergy.memLp_compact hU hK hKU).1
    let dt := testTimeDerivative φ.val
    let dx := testSpatialGradient φ.val
    have hdt : MemLp dt p.dual.q m :=
      Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative φ.property.1 φ.property.2.1 p.dual.q m
    have hdx : MemLp dx p.q m :=
      Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient φ.property.1 φ.property.2.1 p.q m
    let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
    have ht := Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_integral_mul_fixed
      hdt humem huj hulim
    have hsplit (w : Space n × ℝ → ℝ) (J : Space n × ℝ → HilbertVec n) (hw : MemLp w p.q m)
        (hJ : MemLp (fun z => A z (J z)) p.dual.q m) :
        (∫ z in U, weakIntegrand A w J φ z) =
          -(∫ z, dt z * w z ∂m) + ∫ z, inner ℝ (A z (J z)) (dx z) ∂m := by
      have hoff (z : Space n × ℝ) (hz : z ∉ K) : weakIntegrand A w J φ z = 0 :=
        weakIntegrand_eq_zero_of_notMem_tsupport hz
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => hoff z (fun hk => hz (hKU hk))),
        ← setIntegral_eq_integral_of_forall_compl_eq_zero hoff]
      have heq : weakIntegrand A w J φ = fun z =>
          -(dt z * w z) + inner ℝ (A z (J z)) (dx z) := by
        funext z
        simp only [weakIntegrand, dt, dx, neg_mul, mul_comm (w z)]
      rw [heq]
      have htInt : Integrable (fun z => -(dt z * w z)) m := (hdt.integrable_mul hw).neg
      calc
        _ = (∫ z, -(dt z * w z) ∂m) + ∫ z, inner ℝ (A z (J z)) (dx z) ∂m :=
          integral_add htInt (Analysis.Internal.integrable_dual_inner p hJ hdx)
        _ = _ := by rw [integral_neg]
    simp_rw [hsplit (uj _) (Gj _) (huj _) (hF _), hsplit u G humem hL]
    exact ht.neg.add (hpair dx hdx)
  refine ⟨G, ⟨WeakData.of_rawEnergy (ν := ν) (Λ := Λ) hU henergy MemLp.zero, ?_⟩,
    fun Q _ hQc hQU => hflux (closure Q) hQc hQU Q subset_closure, htest⟩
  intro φ hφ
  exact ge_of_tendsto (htest φ) (Eventually.of_forall fun j => (hj j).2 φ hφ)

end PParabolic.Coefficient.Internal
