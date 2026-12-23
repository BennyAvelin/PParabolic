/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Coefficient.Continuity.Clocks
public import PParabolic.Regularity.Coefficient.Continuity.Positivity
import PParabolic.Regularity.Continuity.LogarithmicChangeOfVariables
import PParabolic.Regularity.Continuity.LogarithmicClock
import PParabolic.Regularity.Continuity.LowSetTimeSegments
import PParabolic.Regularity.Continuity.RawTruncationEnergy
import PParabolic.Regularity.Continuity.ZeroSetPoincareOnCube

/-! # Structural singular forward positivity

Expansion of positivity for singular supersolutions with measurable coefficients.
The lower bound enters the structural interior Hölder estimate. -/

noncomputable section

section

/-! Energy estimates with zero initial data. -/

open Set Filter MeasureTheory
open scoped ENNReal Topology ContDiff InnerProductSpace

namespace PParabolic.Coefficient.Propagation

open Equation.LocalEnergy.Weak (cylinderMeasure initialTraceFilter)
open Equation.Internal.LocalEnergy.Weak.AveragedResidual
  (sourceTimeExtension forwardDifferenceQuotient)

open FunctionSpaces
open Analysis.Internal (movingTimeAverage)

/-- Conjugate integrability of the actual coefficient flux on a cylinder (forthcoming revision of
arXiv:2610.26466, `eq:coefficient-growth`). -/
private theorem dr8_memLp_flux_on_cylinder {n : ℕ} (p : Exponent) {ν Λ : ℝ} (A : StructureOperator n)
    [IsPStructure p ν Λ A] {D : Set (Space n)} {a c : ℝ}
    {G : Space n × ℝ → HilbertVec n} (hG : MemLp G p.q (cylinderMeasure D a c)) :
    MemLp (fun z => A z (G z)) p.dual.q (Equation.LocalEnergy.Weak.cylinderMeasure D a c) := by
  apply memLp_flux p (ν := ν) (Λ := Λ) A _ hG
  rw [show Equation.LocalEnergy.Weak.cylinderMeasure D a c =
      volume.restrict (spaceTimeCylinder D a c) from Measure.prod_restrict D (Ioo a c)]
  exact Measure.restrict_le_self

public theorem _root_.PParabolic.Coefficient.Internal.memLp_flux_on_cylinder
    {n : ℕ} (p : Exponent) {ν Λ : ℝ} (A : StructureOperator n)
    [IsPStructure p ν Λ A] {D : Set (Space n)} {a c : ℝ}
    {G : Space n × ℝ → HilbertVec n} (hG : MemLp G p.q (cylinderMeasure D a c)) :
    MemLp (fun z => A z (G z)) p.dual.q (Equation.LocalEnergy.Weak.cylinderMeasure D a c) :=
  _root_.PParabolic.Coefficient.Propagation.dr8_memLp_flux_on_cylinder p (ν := ν) (Λ := Λ) A hG

/-- Structural Young absorption for the cutoff error (`lem:persistence`). -/
private theorem dr8_exists_structural_cutoff_young_constant (p : Exponent) {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} (F G d : HilbertVec n) (u η : ℝ),
      0 ≤ η → ‖F‖ ≤ Λ * ‖G‖ ^ (p.val - 1) →
      |(p.val * η ^ (p.val - 1) * u) * inner ℝ F d| ≤
        (ν / 2) * (η ^ p.val * ‖G‖ ^ p.val) + C * (|u| ^ p.val * ‖d‖ ^ p.val) := by
  let q := p.dual
  have hq : q.conjugate = p.val := (Real.HolderConjugate.conjExponent p.one_lt).symm.conjugate_eq.symm
  have hexp : (p.val - 1) * q.val = p.val :=
    (Real.HolderConjugate.conjExponent p.one_lt).sub_one_mul_conj
  obtain ⟨C, hC, hY⟩ := Existence.Internal.exists_scaled_young_constant q (p.val * Λ / ν)
    (div_nonneg (mul_nonneg p.pos.le hΛ.le) hν.le)
  refine ⟨ν * C, mul_nonneg hν.le hC, ?_⟩
  intro n F G d u η hη hF
  have h := hY (|u| * ‖d‖) ((η * ‖G‖) ^ (p.val - 1))
    (mul_nonneg (abs_nonneg _) (norm_nonneg _)) (Real.rpow_nonneg (mul_nonneg hη (norm_nonneg _)) _)
  rw [hq, ← Real.rpow_mul (mul_nonneg hη (norm_nonneg _)), hexp,
    Real.mul_rpow hη (norm_nonneg _), Real.mul_rpow hη (norm_nonneg _),
    Real.mul_rpow (abs_nonneg _) (norm_nonneg _)] at h
  have hcomp := mul_le_mul_of_nonneg_left h hν.le
  have hi := (abs_real_inner_le_norm F d).trans (mul_le_mul_of_nonneg_right hF (norm_nonneg d))
  calc
    _ = (p.val * η ^ (p.val - 1) * |u|) * |inner ℝ F d| := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos p.pos, abs_of_nonneg (Real.rpow_nonneg hη _)]
    _ ≤ (p.val * η ^ (p.val - 1) * |u|) * ((Λ * ‖G‖ ^ (p.val - 1)) * ‖d‖) :=
      mul_le_mul_of_nonneg_left hi (mul_nonneg (mul_nonneg p.pos.le (Real.rpow_nonneg hη _)) (abs_nonneg _))
    _ = ν * (|u| * ‖d‖ * (p.val * Λ / ν) * (η ^ (p.val - 1) * ‖G‖ ^ (p.val - 1))) := by
      field_simp
    _ ≤ _ := hcomp.trans_eq (by ring)

/-- Weighted slice moment (`lem:persistence`). -/
private def dr8WeightedSliceMoment {n : ℕ} (p : Exponent) (D : Set (Space n)) (η : Space n → ℝ)
    (u : Space n × ℝ → ℝ) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in D, ‖u (x,t)‖ₑ ^ (2 : ℝ) * ‖η x‖ₑ ^ p.val

public abbrev _root_.PParabolic.Coefficient.Internal.weightedSliceMoment
    {n : ℕ} (p : Exponent) (D : Set (Space n)) (η : Space n → ℝ) (u : Space n × ℝ → ℝ)
    (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in D, ‖u (x,t)‖ₑ ^ (2 : ℝ) * ‖η x‖ₑ ^ p.val

/-- Weighted gradient moment (`lem:persistence`). -/
private def dr8WeightedGradientMoment {n : ℕ} (p : Exponent) (D : Set (Space n)) (s c : ℝ)
    (η : Space n → ℝ) (G : Space n × ℝ → HilbertVec n) : ℝ≥0∞ :=
  ∫⁻ z in spaceTimeCylinder D s c, ‖η z.1‖ₑ ^ p.val * ‖G z‖ₑ ^ p.val

public abbrev _root_.PParabolic.Coefficient.Internal.weightedGradientMoment
    {n : ℕ} (p : Exponent) (D : Set (Space n)) (s c : ℝ) (η : Space n → ℝ)
    (G : Space n × ℝ → HilbertVec n) : ℝ≥0∞ :=
  ∫⁻ z in spaceTimeCylinder D s c, ‖η z.1‖ₑ ^ p.val * ‖G z‖ₑ ^ p.val

/-- Cutoff error (`lem:persistence`). -/
private def dr8CutoffError {n : ℕ} (p : Exponent) (D : Set (Space n)) (s c : ℝ)
    (η : {η : Space n → ℝ // ContDiff ℝ ∞ η}) (u : Space n × ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ z in spaceTimeCylinder D s c, ‖u z‖ₑ ^ p.val * ‖smoothSpatialGradient η.val z.1‖ₑ ^ p.val

public abbrev _root_.PParabolic.Coefficient.Internal.cutoffError
    {n : ℕ} (p : Exponent) (D : Set (Space n)) (s c : ℝ)
    (η : {η : Space n → ℝ // ContDiff ℝ ∞ η}) (u : Space n × ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ z in spaceTimeCylinder D s c, ‖u z‖ₑ ^ p.val * ‖smoothSpatialGradient η.val z.1‖ₑ ^ p.val

variable {n : ℕ}

open Equation.Internal.LocalEnergy.Weak.AveragedResidual
  (forwardDifferenceQuotient sourceTimeExtension sourceTimeExtension_memLp
    memLp_forwardDifferenceQuotient memLp_spatialMovingTimeAverage)

open Analysis.Internal (movingTimeAverage)
open Equation.LocalEnergy.Weak (HasEnergyOn testSpatialGradient)

open Equation.Internal.LocalEnergy.Weak.Trace
open FunctionSpaces.Evolution (Time timeMeasure)

open Equation.Internal.LocalEnergy.Weak (movingTimeAverage_hilbertVec_coord_ae
  memLp_joint_vector_average)

/-- The time extension of the actual flux of `eq:coefficient-equation` (forthcoming revision of
arXiv:2610.26466) has the same conjugate integrability on the full product. -/
private theorem memLp_flux_time_extension {p : Exponent} {D : Set (Space n)}
    {a c : ℝ} {ν Λ : ℝ} (A : StructureOperator n) [IsPStructure p ν Λ A]
    {G : Space n × ℝ → HilbertVec n}
    (hG : MemLp G p.q (cylinderMeasure D a c)) :
    MemLp ((Set.univ ×ˢ Ioo a c).indicator (fun z => A z (G z))) p.dual.q
      ((volume.restrict D).prod volume) := by
  rw [memLp_indicator_iff_restrict (MeasurableSet.univ.prod measurableSet_Ioo),
    ← Measure.prod_restrict (μ := volume.restrict D) (ν := volume),
    Measure.restrict_univ]
  exact dr8_memLp_flux_on_cylinder p (ν := ν) (Λ := Λ) A hG

/-- Real cutoff powers in the energy and Sobolev tests of `lem:persistence`. -/
private theorem dr8_cutoff_rpow {η : Space n → ℝ} {a : ℝ} (ha : 1 ≤ a)
    (hη : ContDiff ℝ ∞ η) (hcη : HasCompactSupport η) :
    ContDiff ℝ 1 (fun x => η x ^ a) ∧ HasCompactSupport (fun x => η x ^ a) ∧
    tsupport (fun x => η x ^ a) ⊆ tsupport η ∧
    ∀ x, smoothSpatialGradient (fun x => η x ^ a) x =
      (a * η x ^ (a - 1)) • smoothSpatialGradient η x := by
  have hc : ContDiff ℝ 1 (fun x => η x ^ a) :=
    (Real.contDiff_rpow_const_of_le (n := 1) (by simpa using ha)).comp (hη.of_le (by simp))
  have hs : tsupport (fun x => η x ^ a) ⊆ tsupport η := by
    refine closure_minimal ?_ (isClosed_tsupport η)
    intro x hx
    by_contra h
    exact (Function.mem_support.mp hx) (by rw [image_eq_zero_of_notMem_tsupport h,
      Real.zero_rpow (by linarith : a ≠ 0)])
  refine ⟨hc, HasCompactSupport.of_support_subset_isCompact hcη.isCompact
    ((subset_tsupport _).trans hs), hs, fun x => ?_⟩
  have hd := ((hη.differentiable (by simp) x).hasFDerivAt.rpow_const (p := a) (Or.inr ha)).fderiv
  apply PiLp.ext
  intro i
  simp only [smoothSpatialGradient, hd, PiLp.smul_apply, HilbertVec.ofVec, PiLp.toLp_apply,
    smul_apply]

open Equation.Internal.LocalEnergy.Weak.Renormalized
  (averagedValue averagedGradient averaged_hasEnergyOn averagedValue_range)

open FunctionSpaces.Internal.LocalEnergy.Spatial
  (cutoffElement cutoffElement_value_ae cutoffElement_gradient_ae
    continuous_spatialGradient hasCompactSupport_spatialGradient)

/-- Strong convergence of the forward averages on an interior subslab in
`lem:persistence`. The actual flux is averaged before taking its limit. -/
private theorem dr8_tendsto_forward_averages_on_cylinder {p : Exponent} {D : Set (Space n)}
    (ho : IsOpen D) {a c d e : ℝ} (had : a ≤ d) (hec : e ≤ c)
    {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    {ν Λ : ℝ} {A : StructureOperator n} [IsPStructure p ν Λ A]
    (hUlp : MemLp u p.q (cylinderMeasure D a c))
    (hGlp : MemLp G p.q (cylinderMeasure D a c))
    {ε : ℕ → ℝ} (hepos : ∀ j, 0 < ε j) (helim : Tendsto ε atTop (𝓝 0)) :
    let μ := cylinderMeasure D d e
    let V (j : ℕ) := averagedValue (ε j) a c u
    let H (j : ℕ) := averagedGradient (ε j) a c G
    let F (z : Space n × ℝ) := A z (G z)
    let Fh (j : ℕ) (z : Space n × ℝ) := movingTimeAverage (ε j)
      (fun r => (Ioo a c).indicator (fun r => F (z.1,r)) r) z.2
    (∀ j, MemLp (Fh j) p.dual.q μ) ∧
      Tendsto (fun j => eLpNorm (V j - u) p.q μ) atTop (𝓝 0) ∧
      Tendsto (fun j => eLpNorm (H j - G) p.q μ) atTop (𝓝 0) ∧
      Tendsto (fun j => eLpNorm (Fh j - F) p.dual.q μ) atTop (𝓝 0) := by
  dsimp only
  let μx := volume.restrict D
  let μ := cylinderMeasure D d e
  let μ₀ := μx.prod (volume : Measure ℝ)
  let S : Set (Space n × ℝ) := Set.univ ×ˢ Ioo a c
  let F : Space n × ℝ → HilbertVec n := S.indicator (fun z => A z (G z))
  let H : Space n × ℝ → HilbertVec n := S.indicator G
  let U := sourceTimeExtension a c u
  let Fh (j : ℕ) (z : Space n × ℝ) := movingTimeAverage (ε j) (fun r => F (z.1,r)) z.2
  have hfEq (j : ℕ) (z : Space n × ℝ) : Fh j z = movingTimeAverage (ε j)
      (fun r => (Ioo a c).indicator (fun r => A (z.1,r) (G (z.1,r))) r) z.2 := by
    change movingTimeAverage (ε j) (fun r => F (z.1,r)) z.2 = _
    apply congrArg (fun f => movingTimeAverage (ε j) f z.2)
    funext r
    by_cases hr : r ∈ Ioo a c <;> simp [F, S, hr]
  let Hh (j : ℕ) := averagedGradient (ε j) a c G
  let Uh (j : ℕ) := averagedValue (ε j) a c u
  have hF := memLp_flux_time_extension (ν := ν) (Λ := Λ) A hGlp
  have hU := sourceTimeExtension_memLp u hUlp
  have hH : MemLp H p.q μ₀ := by
    rw [show H = S.indicator G from rfl, memLp_indicator_iff_restrict (MeasurableSet.univ.prod measurableSet_Ioo),
      ← Measure.prod_restrict (μ := μx) (ν := volume), Measure.restrict_univ]
    exact hGlp
  have hHh (j : ℕ) : Hh j =ᵐ[μ₀] fun z => movingTimeAverage (ε j) (fun r => H (z.1,r)) z.2 := by
    filter_upwards [movingTimeAverage_hilbertVec_coord_ae μx p hH (ε j)] with z hz
    apply PiLp.ext
    intro i
    change movingTimeAverage (ε j) (fun r => sourceTimeExtension a c (fun y => G y i) (z.1,r)) z.2 =
      (movingTimeAverage (ε j) (fun r => H (z.1,r)) z.2) i
    rw [hz i]
    apply congrArg (fun f => movingTimeAverage (ε j) f z.2)
    funext r
    by_cases hr : r ∈ Ioo a c <;> simp [H, S, sourceTimeExtension, hr]
  have hμμ : μ ≤ μ₀ := Measure.prod_mono le_rfl Measure.restrict_le_self
  have hre : ∀ᵐ z ∂μ, z ∈ S := by
    have hz : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D d e), z ∈ spaceTimeCylinder D d e :=
      ae_restrict_mem (ho.prod isOpen_Ioo).measurableSet
    have hμeq : μ = volume.restrict (spaceTimeCylinder D d e) := Measure.prod_restrict D (Ioo d e)
    exact (hμeq ▸ hz).mono fun z hz => ⟨mem_univ _, had.trans_lt hz.2.1, hz.2.2.trans_le hec⟩
  have hrestrict {Y : Type} [NormedAddCommGroup Y] {b : ℕ → Space n × ℝ → Y}
      {r : ℝ≥0∞} (h : Tendsto (fun j => eLpNorm (b j) r μ₀) atTop (𝓝 0)) :
      Tendsto (fun j => eLpNorm (b j) r μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
      (fun j => eLpNorm_mono_measure (p := r) (b j) hμμ)
  have hFt₀ : Tendsto (fun j => eLpNorm (Fh j - F) p.dual.q μ₀) atTop (𝓝 0) := by
    exact Equation.Internal.LocalEnergy.Weak.tendsto_eLpNorm_joint_vector_average_sub
      μx p.dual (f := F) hF hepos helim
  have hFt : Tendsto (fun j => eLpNorm (Fh j - F) p.dual.q μ) atTop (𝓝 0) :=
    hrestrict hFt₀
  let Hbar (j : ℕ) (z : Space n × ℝ) :=
    movingTimeAverage (ε j) (fun r => H (z.1,r)) z.2
  have hHbar : Tendsto (fun j => eLpNorm (Hbar j - H) p.q μ) atTop (𝓝 0) :=
    hrestrict (b := fun j => Hbar j - H)
      (Equation.Internal.LocalEnergy.Weak.tendsto_eLpNorm_joint_vector_average_sub
        μx p hH hepos helim)
  have hHt : Tendsto (fun j => eLpNorm (Hh j - H) p.q μ) atTop (𝓝 0) := by
    refine hHbar.congr fun j => eLpNorm_congr_ae ?_
    have heq : Hh j =ᵐ[μ] Hbar j := (hHh j).filter_mono (ae_mono hμμ)
    exact heq.symm.sub (EventuallyEq.rfl (l := ae μ) (f := H))
  have hUt : Tendsto (fun j => eLpNorm (Uh j - U) p.q μ) atTop (𝓝 0) :=
    hrestrict (b := fun j => Uh j - U)
      (Equation.Internal.LocalEnergy.Weak.tendsto_eLpNorm_joint_average_sub
        μx p hU hepos helim)
  have hFm (j : ℕ) : MemLp (Fh j) p.dual.q μ :=
    (memLp_joint_vector_average μx p.dual hF (hepos j)).mono_measure hμμ
  have hUeq : U =ᵐ[μ] u := hre.mono fun z hz => indicator_of_mem hz _
  have hHeq : H =ᵐ[μ] G := hre.mono fun z hz => indicator_of_mem hz _
  have hFeq : F =ᵐ[μ] fun z => A z (G z) := hre.mono fun z hz => indicator_of_mem hz _
  refine ⟨fun j => (hFm j).ae_eq (Eventually.of_forall (hfEq j)), ?_, ?_, ?_⟩
  · exact hUt.congr fun j => eLpNorm_congr_ae (EventuallyEq.rfl.sub hUeq)
  · exact hHt.congr fun j => eLpNorm_congr_ae (EventuallyEq.rfl.sub hHeq)
  · refine hFt.congr fun j => eLpNorm_congr_ae ?_
    have heq : Fh j =ᵐ[μ] _ := Eventually.of_forall (hfEq j)
    exact heq.sub hFeq

end PParabolic.Coefficient.Propagation

end

section

/-! Estimates on the cylinders receiving the positivity bound. -/

open Set Filter MeasureTheory
open scoped ENNReal Topology ContDiff InnerProductSpace

namespace PParabolic.Coefficient.Propagation

open Equation.LocalEnergy.Weak (cylinderMeasure initialTraceFilter)
open Equation.Internal.LocalEnergy.Weak.AveragedResidual
  (sourceTimeExtension sourceTimeExtension_memLp forwardDifferenceQuotient)

open FunctionSpaces
open FunctionSpaces.Evolution (HPath ClosedTime)

open Analysis.Internal (movingTimeAverage)
open Equation.Internal.LocalEnergy.Weak (ae_spatial_sections)

/-- Positive part of the deficit below a floor (`lem:persistence`). -/
private def dr8Deficit {X : Type*} (b : ℝ) (v : X → ℝ) : X → ℝ := fun z => max (b - v z) 0

public abbrev _root_.PParabolic.Coefficient.Internal.deficit
    {X : Type*} (b : ℝ) (v : X → ℝ) : X → ℝ :=
  fun z => max (b - v z) 0

/-- Spatial gradient associated to the deficit below a floor (`lem:persistence`). -/
private def dr8DeficitGradient {n : ℕ} (b : ℝ) (v : Space n × ℝ → ℝ)
    (G : Space n × ℝ → HilbertVec n) : Space n × ℝ → HilbertVec n :=
  fun z => if v z < b then -G z else 0

public abbrev _root_.PParabolic.Coefficient.Internal.deficitGradient
    {n : ℕ} (b : ℝ) (v : Space n × ℝ → ℝ)
    (G : Space n × ℝ → HilbertVec n) : Space n × ℝ → HilbertVec n :=
  fun z => if v z < b then -G z else 0

/-- The Sobolev and integrability data of the deficit with its masked gradient (`lem:persistence`). -/
private theorem dr8_deficit_weak_data {n : ℕ} (p : Exponent) {ν Λ : ℝ} (A : StructureOperator n)
    [IsPStructure p ν Λ A] {U : Set (Space n × ℝ)}
    {v : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hv : WeakData p A U v G 0) (b : ℝ) :
    WeakData p A U (dr8Deficit b v) (dr8DeficitGradient b v G) 0 := by
  have hm := WeakData.of_rawEnergy (p := p) (ν := ν) (Λ := Λ) (A := A) hv.isOpen
    (hv.rawEnergy.min_const b) hv.source_memLp
  have hn := (hm.neg (ν := ν) (Λ := Λ)).add_const b
  have hval : (fun z => (-(fun y => min (v y) b)) z + b) = dr8Deficit b v := by
    funext z
    change -min (v z) b + b = max (b - v z) 0
    rcases le_total (v z) b with h | h
    · rw [min_eq_left h, max_eq_left (sub_nonneg.mpr h)]
      ring
    · rw [min_eq_right h, max_eq_right (sub_nonpos.mpr h)]
      ring
  have hgrad : -(fun z => if v z < b then G z else 0) = dr8DeficitGradient b v G := by
    funext z
    by_cases h : v z < b <;> simp [dr8DeficitGradient, h]
  simpa only [hval, hgrad, neg_zero] using hn

end PParabolic.Coefficient.Propagation

end

section

/-! Truncation test functions and their estimates. -/

open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology InnerProductSpace ContDiff

namespace PParabolic.Coefficient.Harnack

/-- Two pointwise inequalities used by the power, logarithmic and mass tests. (`eq:weak-harnack`) -/
private theorem dr8_ae_flux_bounds {n : ℕ} (p : Exponent) {ν Λ : ℝ} (A : StructureOperator n)
    [IsPStructure p ν Λ A] {μ : Measure (Space n × ℝ)} (hμ : μ ≤ volume) :
    ∀ᵐ z ∂μ, ∀ G D : HilbertVec n,
      ν * ‖G‖^p.val ≤ inner ℝ (A z G) G ∧
      |inner ℝ (A z G) D| ≤ Λ * ‖G‖^(p.val-1) * ‖D‖ := by
  filter_upwards [
    (IsPStructure.coercive (p := p) (ν := ν) (Λ := Λ) (𝒜 := A)).filter_mono (ae_mono hμ),
    (IsPStructure.growth (p := p) (ν := ν) (Λ := Λ) (𝒜 := A)).filter_mono (ae_mono hμ)]
    with z hc hg G D
  exact ⟨hc G, (abs_real_inner_le_norm (A z G) D).trans
    (mul_le_mul_of_nonneg_right (hg G) (norm_nonneg D))⟩

open Analysis.Internal (movingTimeAverage)
open Equation.Internal.LocalEnergy.Weak.AveragedResidual
  (sourceTimeExtension sourceTimeExtension_memLp forwardDifferenceQuotient)

open Equation.LocalEnergy.Weak (HasEnergyOn cylinderMeasure testSpatialGradient testTimeDerivative)
open Equation.Internal.LocalEnergy.Weak (memLp_joint_vector_average
  movingTimeAverage_hilbertVec_coord_ae)

open Equation.Internal.LocalEnergy.Weak.Renormalized (averagedValue averagedGradient
  averaged_hasEnergyOn nonlinearValue nonlinearGradient continuous_testSpatialGradient_C1
  memLp_testSpatialGradient_C1 tsupport_spatial_section_subset hasCompactSupport_spatial_section
  fderiv_spatial_section)

open FunctionSpaces (DirichletSpace spatialMeasure smoothSpatialGradient)
open FunctionSpaces.Evolution (Time timeMeasure)

open Equation.Internal.LocalEnergy.Weak.Trace (productTest contDiff_productTest
  hasCompactSupport_productTest tsupport_productTest productTest_spatialGradient)

open Equation.Internal.LocalEnergy.Weak.AveragedResidual
  (forwardDifference_forced_residual memLp_spatialMovingTimeAverage)

open Equation.Internal.LocalEnergy.Weak.Density Analysis.Internal.SpatialLpMollification in
/-- Joint convolution approximates the bounded tests in `eq:coefficient-equation` (forthcoming
revision of arXiv:2610.26466) in the conjugate value norm and the physical gradient norm. -/
private theorem nonnegative_spatial_density_conjugate {n : ℕ} (p : Exponent)
    (Ω K : Set (Space n × ℝ)) (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (f : Space n × ℝ → ℝ) (g : Space n × ℝ → HilbertVec n)
    (hsupp : Function.support f ⊆ K) (hf2 : MemLp f 2 volume)
    (hfd : MemLp f p.dual.q volume) (hf0 : ∀ y, 0 ≤ f y)
    (hg : MemLp g p.q volume) (hweak : HasSpatialDistributionGradient f g) :
    ∃ ψ : ℕ → Space n × ℝ → ℝ,
      (∀ j, ContDiff ℝ ∞ (ψ j) ∧ HasCompactSupport (ψ j) ∧ ∀ y, 0 ≤ ψ j y) ∧
      (∀ᶠ j in atTop, tsupport (ψ j) ⊆ Ω) ∧
      Tendsto (fun j => eLpNorm (fun y => ψ j y-f y) p.dual.q volume) atTop (𝓝 0) ∧
      Tendsto (fun j => eLpNorm (fun y => testSpatialGradient (ψ j) y-g y) p.q volume)
        atTop (𝓝 0) := by
  let e := spaceTimeCoordinate (n := n)
  let fc : Space (n+1) → ℝ := fun x => f (e.symm x)
  let gc : Space (n+1) → HilbertVec n := fun x => g (e.symm x)
  let Kc := e '' K
  let Ωc := e '' Ω
  have hfc : MemLp fc p.dual.q volume := spaceTimeCoordinate_symmPullback_memLp hfd
  have hgc : MemLp gc p.q volume := spaceTimeCoordinate_symmPullback_memLp hg
  have hKc : IsCompact Kc := hK.image e.continuous
  have hΩc : IsOpen Ωc := e.toHomeomorph.isOpenMap Ω hΩ
  have hKcΩ : Kc ⊆ Ωc := Set.image_mono hKΩ
  have hfs : Function.support fc ⊆ Kc := by
    intro x hx
    exact ⟨e.symm x, hsupp hx, e.apply_symm_apply x⟩
  let φ : ℕ → Space (n+1) → ℝ := fun j => smooth (sequenceRadius j) fc
  let ψ : ℕ → Space n × ℝ → ℝ := fun j => jointSmooth (sequenceRadius j) f
  have hφ (j : ℕ) : ContDiff ℝ ∞ (φ j) := contDiff_smooth p.dual hfc _
  have hcφ (j : ℕ) : HasCompactSupport (φ j) :=
    (hasCompactSupport_kernel (n+1) (sequenceRadius j)).convolution
      (L := ContinuousLinearMap.lsmul ℝ ℝ) (HasCompactSupport.of_support_subset_isCompact hKc hfs)
  have hψ (j : ℕ) : ContDiff ℝ ∞ (ψ j) := (hφ j).comp e.contDiff
  have hcψ (j : ℕ) : HasCompactSupport (ψ j) := (hcφ j).comp_homeomorph e.toHomeomorph
  obtain ⟨δ, hδ, hδΩ⟩ := hKc.exists_cthickening_subset_open hΩc hKcΩ
  have hsmall : ∀ᶠ j in atTop, (sequenceRadius j).val < δ :=
    tendsto_sequenceRadius.eventually (gt_mem_nhds hδ)
  have hsupport : ∀ᶠ j in atTop, tsupport (ψ j) ⊆ Ω := by
    filter_upwards [hsmall] with j hj
    have hφs : Function.support (φ j) ⊆ Metric.cthickening δ Kc := by
      intro x hx
      obtain ⟨y, hy, z, hz, hsum⟩ := support_convolution_subset
        (L := ContinuousLinearMap.lsmul ℝ ℝ) hx
      have hzK := hfs hz
      have hylen := norm_le_radius_of_kernel_ne_zero (sequenceRadius j) hy
      rw [Metric.mem_cthickening_iff]
      calc
        Metric.infEDist x Kc ≤ edist x z := Metric.infEDist_le_edist_of_mem hzK
        _ = ENNReal.ofReal ‖y‖ := by rw [← hsum]; simp only [edist_dist, dist_eq_norm, add_sub_cancel_right]
        _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal (hylen.trans hj.le)
    have hφts : tsupport (φ j) ⊆ Ωc :=
      (closure_minimal hφs Metric.isClosed_cthickening).trans hδΩ
    have hpre : tsupport (ψ j) = e ⁻¹' tsupport (φ j) :=
      tsupport_comp_eq_preimage (φ j) e.toHomeomorph
    intro y hy
    rw [hpre] at hy
    obtain ⟨z, hz, hez⟩ := hφts hy
    exact (e.injective hez) ▸ hz
  have hval := tendsto_eLpNorm_smooth_sub p.dual hfc
  have hgrad := tendsto_eLpNorm_smooth_sub p hgc
  refine ⟨ψ, fun j => ⟨hψ j, hcψ j, jointSmooth_nonneg _ hf0⟩, hsupport, ?_, ?_⟩
  · have heq (j : ℕ) : eLpNorm (fun y => ψ j y-f y) p.dual.q volume =
        eLpNorm (fun x => φ j x-fc x) p.dual.q volume := by
      have he := eLpNorm_comp_spaceTimeCoordinate (q := p.dual.q)
        (f := fun x => φ j x-fc x)
        ((hφ j).continuous.aestronglyMeasurable.sub hfc.1)
      simpa only [φ, ψ, fc, e, jointSmooth, spaceTimeCoordinate.symm_apply_apply] using he
    exact hval.congr (fun j => (heq j).symm)
  · have heq (j : ℕ) : eLpNorm (fun y => testSpatialGradient (ψ j) y-g y) p.q volume =
        eLpNorm (fun x => smooth (sequenceRadius j) gc x-gc x) p.q volume := by
      have he := eLpNorm_comp_spaceTimeCoordinate (q := p.q)
        (f := fun x => smooth (sequenceRadius j) gc x-gc x)
        ((memLp_smooth p hgc _).1.sub hgc.1)
      have hformula (y : Space n × ℝ) :
          testSpatialGradient (ψ j) y = smooth (sequenceRadius j) gc (e y) :=
        testSpatialGradient_smooth_pullback p hf2 hg hweak _ y
      change eLpNorm (fun y => smooth (sequenceRadius j) gc (e y)-gc (e y)) p.q volume = _ at he
      simp_rw [← hformula] at he
      simpa only [gc, e, spaceTimeCoordinate.symm_apply_apply] using he
    exact hgrad.congr (fun j => (heq j).symm)

open Equation.Internal.LocalEnergy.Weak.Density in
/-- The compact tests of `eq:coefficient-equation` (forthcoming revision of arXiv:2610.26466) pair
with the original scalar residual in Lᵖ and the original flux in its conjugate space. -/
private theorem bounded_residual_nonpos {n : ℕ} (p : Exponent)
    {D : Set (Space n)} {a c : ℝ} (hD : IsOpen D)
    {K : Set (Space n × ℝ)} (hK : IsCompact K) (hKQ : K ⊆ spaceTimeCylinder D a c)
    {f : Space n × ℝ → ℝ} {g : Space n × ℝ → HilbertVec n}
    (hs : Function.support f ⊆ K) (hf2 : MemLp f 2 volume) (hfd : MemLp f p.dual.q volume)
    (hf0 : ∀ᵐ z ∂volume, 0 ≤ f z) (hg : MemLp g p.q volume)
    (hweak : HasSpatialDistributionGradient f g)
    {Q : Space n × ℝ → ℝ} {F : Space n × ℝ → HilbertVec n}
    (hQ : MemLp Q p.q ((volume.restrict D).prod volume))
    (hF : MemLp F p.dual.q ((volume.restrict D).prod volume))
    (hres : ∀ φ : Analysis.smoothTestSubmodule (spaceTimeCylinder D a c), (∀ z, 0 ≤ φ.val z) →
      (∫ z, Q z * φ.val z + inner ℝ (F z) (testSpatialGradient φ.val z)
        ∂(volume.restrict D).prod volume) ≤ 0) :
    (∫ z, Q z * f z + inner ℝ (F z) (g z) ∂(volume.restrict D).prod volume) ≤ 0 := by
  let μ : Measure (Space n × ℝ) := (volume.restrict D).prod volume
  have hμ : μ ≤ volume := Measure.prod_mono Measure.restrict_le_self le_rfl
  let f₀ := fun z => max (f z) 0
  have he : f₀ =ᵐ[volume] f := hf0.mono fun _ hz => max_eq_left hz
  have hs₀ : Function.support f₀ ⊆ K := by
    intro z hz
    exact hs (fun hz₀ => hz (by simp only [f₀, hz₀, max_self]))
  have hweak₀ : HasSpatialDistributionGradient f₀ g := by
    intro i φ hφ hcφ
    exact (integral_congr_ae (he.mono fun z hz =>
      congrArg (· * fderiv ℝ φ z (FunctionSpaces.Internal.basisVec i, 0)) hz)).trans
        (hweak i φ hφ hcφ)
  obtain ⟨ψ, hψ, hsψ, hval, hgrad⟩ :=
    nonnegative_spatial_density_conjugate p _ K (hD.prod isOpen_Ioo) hK hKQ f₀ g
      hs₀ (hf2.ae_eq he.symm) (hfd.ae_eq he.symm) (fun _ => le_max_right _ _) hg hweak₀
  have hfμ := hfd.mono_measure hμ
  have hgμ := hg.mono_measure hμ
  have hψm (j : ℕ) : MemLp (ψ j) p.dual.q μ :=
    (hψ j).1.continuous.memLp_of_hasCompactSupport (hψ j).2.1
  have hdψm (j : ℕ) : MemLp (testSpatialGradient (ψ j)) p.q μ :=
    (memLp_testSpatialGradient_C1 ((hψ j).1.of_le (by simp)) (hψ j).2.1 p.q volume).mono_measure hμ
  have hvalt : Tendsto (fun j => eLpNorm (fun z => ψ j z - f z) p.dual.q μ) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hval (fun _ => bot_le)
    intro j
    have heμ : f₀ =ᵐ[μ] f := ae_mono hμ he
    change eLpNorm (fun z => ψ j z - f z) p.dual.q μ ≤ eLpNorm (fun z => ψ j z - f₀ z) p.dual.q volume
    rw [← eLpNorm_congr_ae (heμ.mono fun z hz => congrArg (ψ j z - ·) hz)]
    exact eLpNorm_mono_measure _ hμ
  have hgradt : Tendsto (fun j => eLpNorm (fun z => testSpatialGradient (ψ j) z - g z) p.q μ)
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgrad
      (fun _ => bot_le) (fun _ => eLpNorm_mono_measure _ hμ)
  let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  have ht := Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_integral_mul_fixed
    hQ hfμ hψm hvalt
  have hFt : Tendsto (fun _ : ℕ => eLpNorm (fun z => F z - F z) p.dual.q μ) atTop (𝓝 0) := by
    simp only [sub_self, ← Pi.zero_def, eLpNorm_zero]
    exact tendsto_const_nhds
  have hx := Regularity.Internal.LocalEnergy.Weak.tendsto_integral_inner_of_strong_pair p hF hgμ
    (fun _ => hF) hdψm hFt hgradt
  rw [integral_add (f := fun z => Q z * f z) (hQ.integrable_mul hfμ)
    (Analysis.Internal.integrable_dual_inner p hF hgμ)]
  apply le_of_tendsto (ht.add hx)
  filter_upwards [hsψ] with j hj
  rw [← integral_add (f := fun z => Q z * ψ j z) (hQ.integrable_mul (hψm j)) (Analysis.Internal.integrable_dual_inner p hF (hdψm j))]
  exact hres ⟨ψ j, (hψ j).1, (hψ j).2.1, hj⟩ (hψ j).2.2

/-- The bounded nonlinear multiplier for `eq:coefficient-equation` (forthcoming revision of
arXiv:2610.26466) has the chain-rule gradient on the full product cylinder. -/
private theorem has_energy_on_comp {n : ℕ} {p : Exponent} {D : Set (Space n)}
    (ho : IsOpen D) (hb : Bornology.IsBounded D) {a c : ℝ}
    {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hE : HasEnergyOn p D a c u G) {N : ℝ → ℝ} (hN : ContDiff ℝ 1 N)
    {L : ℝ} (hL : ∀ r, |deriv N r| ≤ L) :
    HasEnergyOn p D a c (fun z => N (u z)) (fun z => deriv N (u z) • G z) := by
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a c)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (cylinderMeasure D a c) := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo a c))))
  refine ⟨FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.memLp_comp hE.value_memLp hN hL,
    FunctionSpaces.Internal.memLp_deriv_smul_of_global_deriv_bound
      hE.value_memLp.1 hE.gradient_memLp hN hL, ?_⟩
  filter_upwards [Analysis.Internal.ae_memLp_sections p hE.value_memLp,
    Analysis.Internal.ae_memLp_sections p hE.gradient_memLp, hE.weakGradient] with t hu hG hw
  let v : FunctionSpaces.W1pFunction D p.q :=
    ⟨fun x => u (x,t), fun x i => G (x,t) i, hu, fun i => hG.eval_piLp i, hw⟩
  simpa only [PiLp.smul_apply, smul_eq_mul] using
    FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.local_weakGradient_comp p ho hb v hN hL

open Equation.Internal.LocalEnergy.Weak.Density in
/-- The actual forced forward residual of `eq:coefficient-equation` (forthcoming revision of
arXiv:2610.26466) acts on bounded compact Sobolev tests at every energy exponent. -/
private theorem forward_forced_test_nonpos {n : ℕ} {p : Exponent}
    {D : Set (Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {a c h : ℝ} (hh : 0 < h) {u f : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    {ν Λ : ℝ} {A : StructureOperator n} [IsPStructure p ν Λ A]
    (hu : IsWeakSubsolutionWith p A (spaceTimeCylinder D a c) u G f)
    (hE : HasEnergyOn p D a c u G)
    {K : Set (Space n × ℝ)} (hK : IsCompact K) (hKQ : K ⊆ spaceTimeCylinder D a (c - h))
    {v : Space n × ℝ → ℝ} {H : Space n × ℝ → HilbertVec n}
    (hvs : Function.support v ⊆ K) (hv2 : MemLp v 2 volume) (hvd : MemLp v p.dual.q volume)
    (hv0 : ∀ᵐ z ∂volume, 0 ≤ v z) (hH : MemLp H p.q volume)
    (hweak : HasSpatialDistributionGradient v H) :
    let μ := (volume.restrict D).prod (volume : Measure ℝ)
    let Q := forwardDifferenceQuotient h (sourceTimeExtension a c u)
    let R := fun z : Space n × ℝ => movingTimeAverage h (fun r => sourceTimeExtension a c f (z.1,r)) z.2
    let Fh := fun z : Space n × ℝ => movingTimeAverage h
      (fun r => (Ioo a c).indicator (fun r => A (z.1,r) (G (z.1,r))) r) z.2
    (∫ z, (Q z - R z) * v z + inner ℝ (Fh z) (H z) ∂μ) ≤ 0 := by
  dsimp only
  let μx := spatialMeasure D
  let μ := μx.prod (volume : Measure ℝ)
  let U := sourceTimeExtension a c u
  let S := sourceTimeExtension a c f
  let B := (univ ×ˢ Ioo a c).indicator (fun z => A z (G z))
  let Q := forwardDifferenceQuotient h U
  let R := fun z : Space n × ℝ => movingTimeAverage h (fun r => S (z.1,r)) z.2
  let F := fun z : Space n × ℝ => movingTimeAverage h (fun r => B (z.1,r)) z.2
  let : IsFiniteMeasure μx := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a c)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (cylinderMeasure D a c) :=
    inferInstanceAs (IsFiniteMeasure (μx.prod (volume.restrict (Ioo a c))))
  have hU := sourceTimeExtension_memLp u hE.value_memLp
  have hUi := sourceTimeExtension_memLp u (memLp_one_iff_integrable.mpr
    (hE.value_memLp.integrable p.q_one_lt.le))
  have hf : MemLp f ⊤ (cylinderMeasure D a c) := by
    rw [show cylinderMeasure D a c = volume.restrict (spaceTimeCylinder D a c)
      from Measure.prod_restrict D (Ioo a c)]
    exact hu.1.source_memLp
  have hS : MemLp S p.dual.q μ := sourceTimeExtension_memLp f (hf.mono_exponent le_top)
  have hSp : MemLp S p.q μ := sourceTimeExtension_memLp f (hf.mono_exponent le_top)
  have hB : MemLp B p.dual.q μ := by
    rw [show B = (univ ×ˢ Ioo a c).indicator (fun z => A z (G z)) from rfl,
      memLp_indicator_iff_restrict (MeasurableSet.univ.prod measurableSet_Ioo),
      ← Measure.prod_restrict (μ := μx) (ν := volume), Measure.restrict_univ]
    exact Propagation.dr8_memLp_flux_on_cylinder p (ν := ν) (Λ := Λ) A hE.gradient_memLp
  have hQ : MemLp Q p.q μ :=
    Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_forwardDifferenceQuotient hU h
  have hR : MemLp R p.q μ := memLp_spatialMovingTimeAverage μx p hSp hh
  have hF : MemLp F p.dual.q μ := memLp_joint_vector_average μx p.dual hB hh
  have hres (φ : Analysis.smoothTestSubmodule (spaceTimeCylinder D a c))
      (hφ : ∀ z, 0 ≤ φ.val z) :
      (∫ z, -U z * testTimeDerivative φ.val z + (∑ i, B z i *
        testSpatialGradient φ.val z i) - S z * φ.val z ∂μ) ≤ 0 := by
    have h := hu.2 φ hφ
    rw [← show cylinderMeasure D a c = volume.restrict (spaceTimeCylinder D a c)
      from Measure.prod_restrict D (Ioo a c)] at h
    have heq : (fun z => -U z * testTimeDerivative φ.val z + (∑ i, B z i *
          testSpatialGradient φ.val z i) - S z * φ.val z) =
        sourceTimeExtension a c (fun z => weakIntegrand A u G φ z - f z * φ.val z) := by
      funext z
      by_cases hz : z ∈ (univ : Set (Space n)) ×ˢ Ioo a c
      · simp only [U, B, S, sourceTimeExtension, indicator_of_mem hz, weakIntegrand,
          PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
        simp_rw [mul_comm (A z (G z) _)]
      · simp only [U, B, S, sourceTimeExtension, indicator_of_notMem hz,
          PiLp.zero_apply, zero_mul, neg_zero, Finset.sum_const_zero, add_zero, sub_zero]
    rw [heq]
    change (∫ z, (univ ×ˢ Ioo a c).indicator
      (fun z => weakIntegrand A u G φ z - f z * φ.val z) z ∂μ) ≤ 0
    rw [integral_indicator (MeasurableSet.univ.prod measurableSet_Ioo),
      ← Measure.prod_restrict, Measure.restrict_univ, integral_sub]
    · exact sub_nonpos.mpr h
    · rw [show (μx.prod (volume.restrict (Ioo a c))) =
          volume.restrict (spaceTimeCylinder D a c) from Measure.prod_restrict D (Ioo a c)]
      exact hu.1.integrableTests φ
    · exact (hf.integrable_mul (φ.property.1.continuous.memLp_of_hasCompactSupport
        φ.property.2.1 : MemLp φ.val 1 (cylinderMeasure D a c)))
  have hsign (φ : Analysis.smoothTestSubmodule (spaceTimeCylinder D a (c-h)))
      (hφ : ∀ z, 0 ≤ φ.val z) :
      (∫ z, (Q z - R z) * φ.val z + inner ℝ (F z) (testSpatialGradient φ.val z) ∂μ) ≤ 0 := by
    obtain ⟨_, _, _, hresφ⟩ := forwardDifference_forced_residual p U (fun i z => B z i)
      S hU (memLp_one_iff_integrable.mp hUi) (fun i => hB.eval_piLp i) hS hres hh φ hφ
    refine (integral_congr_ae ?_).trans_le hresφ
    filter_upwards [movingTimeAverage_hilbertVec_coord_ae μx p.dual hB h] with z hz
    have hinner : inner ℝ (F z) (testSpatialGradient φ.val z) =
        ∑ i, movingTimeAverage h (fun t => B (z.1,t) i) z.2 * testSpatialGradient φ.val z i := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_comm]
      exact congrArg (· * _) (hz i)
    rw [hinner]
    dsimp only [Q, R]
    ring
  have hresult := bounded_residual_nonpos p ho hK hKQ hvs hv2 hvd hv0 hH hweak (hQ.sub hR) hF hsign
  refine (integral_congr_ae (Eventually.of_forall fun z => ?_)).trans_le hresult
  have hF_eq : (movingTimeAverage h (fun r => (Ioo a c).indicator (fun r => A (z.1,r) (G (z.1,r))) r) z.2) = F z := by
    apply congrArg (fun J => movingTimeAverage h J z.2)
    funext r
    by_cases hr : r ∈ Ioo a c <;> simp [B, hr]
  rw [hF_eq]
  rfl

/-- The compact smooth state multiplier used for the deficit in
`lem:persistence` is a legitimate test of the actual averaged equation. -/
private theorem integral_forward_nonlinear_nonpos {n : ℕ} {p : Exponent}
    {D : Set (Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {a c d e h : ℝ} (hh : 0 < h) (had : a ≤ d) (hde : d < e) (hec : e ≤ c - h)
    {u f₀ : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    {ν Λ : ℝ} {A : StructureOperator n} [IsPStructure p ν Λ A]
    (hu : IsWeakSubsolutionWith p A (spaceTimeCylinder D a c) u G f₀)
    (hE : HasEnergyOn p D a c u G)
    {φ : Space n × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hcφ : HasCompactSupport φ)
    (hsφ : tsupport φ ⊆ spaceTimeCylinder D d e) (hφ0 : ∀ z, 0 ≤ φ z)
    {N J : ℝ → ℝ} (hN : ContDiff ℝ 1 N) (hJ : ContDiff ℝ 1 J)
    (hder : ∀ r, HasDerivAt J (N r) r)
    (hN0 : ∀ᵐ z ∂cylinderMeasure D d e, 0 ≤ N (averagedValue h a c u z))
    (hN1 : ∀ r, |N r| ≤ 1)
    {L : ℝ} (hL : ∀ r, |deriv N r| ≤ L) :
    let V := averagedValue h a c u
    let H := averagedGradient h a c G
    let Fh := fun z : Space n × ℝ => movingTimeAverage h
      (fun r => (Ioo a c).indicator (fun r => A (z.1,r) (G (z.1,r))) r) z.2;
    let R := fun z : Space n × ℝ => movingTimeAverage h
      (fun r => sourceTimeExtension a c f₀ (z.1,r)) z.2;
    -(∫ z, J (V z) * testTimeDerivative φ z ∂cylinderMeasure D d e) +
      (∫ z, inner ℝ (Fh z) (nonlinearGradient φ N V H z) ∂cylinderMeasure D d e) ≤
      ∫ z, R z * nonlinearValue φ N V z ∂cylinderMeasure D d e := by
  dsimp only
  let μx := volume.restrict D
  let μt := volume.restrict (Ioo d e)
  let μ := cylinderMeasure D d e
  let : IsFiniteMeasure μx := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure μt := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (μx.prod μt))
  let V := averagedValue h a c u
  let H := averagedGradient h a c G
  let f := sourceTimeExtension a c u
  let Q := forwardDifferenceQuotient h f
  let R := fun z : Space n × ℝ => movingTimeAverage h
    (fun r => sourceTimeExtension a c f₀ (z.1,r)) z.2
  let : IsFiniteMeasure (volume.restrict (Ioo a c) : Measure ℝ) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (cylinderMeasure D a c) :=
    inferInstanceAs (IsFiniteMeasure (μx.prod (volume.restrict (Ioo a c))))
  have hsource : MemLp f₀ ⊤ (cylinderMeasure D a c) := by
    rw [show cylinderMeasure D a c = volume.restrict (spaceTimeCylinder D a c)
      from Measure.prod_restrict D (Ioo a c)]
    exact hu.1.source_memLp
  let F : Space n × ℝ → HilbertVec n :=
    (Set.univ ×ˢ Ioo a c).indicator (fun z => A z (G z))
  let Fh : Space n × ℝ → HilbertVec n := fun z => movingTimeAverage h
    (fun r => (Ioo a c).indicator (fun r => A (z.1,r) (G (z.1,r))) r) z.2
  have hF : MemLp F p.dual.q (μx.prod volume) := by
    change MemLp ((Set.univ ×ˢ Ioo a c).indicator (fun z => A z (G z))) p.dual.q _
    rw [memLp_indicator_iff_restrict (MeasurableSet.univ.prod measurableSet_Ioo),
      ← Measure.prod_restrict (μ := μx) (ν := volume), Measure.restrict_univ]
    exact Propagation.dr8_memLp_flux_on_cylinder p (ν := ν) (Λ := Λ) A hE.gradient_memLp
  have hμ : μ ≤ μx.prod volume := Measure.prod_mono le_rfl Measure.restrict_le_self
  have hFh : MemLp Fh p.dual.q μ := by
    apply ((memLp_joint_vector_average μx p.dual hF hh).mono_measure hμ).ae_eq
    filter_upwards with z
    apply congrArg (fun F => movingTimeAverage h F z.2)
    funext r
    by_cases hr : r ∈ Ioo a c <;> simp [F,hr]
  have hAv := averaged_hasEnergyOn hb hE hh d e
  have hf := sourceTimeExtension_memLp u hE.value_memLp
  have hQ := (Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_forwardDifferenceQuotient
    hf h).mono_measure hμ
  have hNb : MemLp (fun z => N (V z)) ⊤ μ :=
    memLp_top_of_bound (hN.continuous.comp_aestronglyMeasurable hAv.value_memLp.1) 1
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hN1 _)
  have hφtop : MemLp φ ⊤ μ := hφ.continuous.memLp_of_hasCompactSupport hcφ
  have hNVtop : MemLp (nonlinearValue φ N V) ⊤ μ := by
    change MemLp (φ * fun z => N (V z)) ⊤ μ
    exact MemLp.mul (p := ⊤) (q := ⊤) (r := ⊤) hNb hφtop
  have hNVp : MemLp (nonlinearValue φ N V) p.q μ := hNVtop.mono_exponent le_top
  have hmain := FunctionSpaces.Internal.memLp_deriv_smul_of_global_deriv_bound
    hAv.value_memLp.1 hAv.gradient_memLp hN hL
  have hg : MemLp (nonlinearGradient φ N V H) p.q μ := by
    have hg₁ : MemLp (fun z => φ z • (deriv N (V z) • H z)) p.q μ := hmain.smul hφtop
    have hg₂ : MemLp (fun z => N (V z) • testSpatialGradient φ z) p.q μ :=
      (memLp_testSpatialGradient_C1 hφ hcφ ⊤ μ).smul (hNb.mono_exponent le_top : MemLp (fun z => N (V z)) p.q μ)
    apply (hg₁.add hg₂).ae_eq
    filter_upwards with z
    change φ z • (deriv N (V z) • H z) + N (V z) • testSpatialGradient φ z =
      nonlinearGradient φ N V H z
    rw [nonlinearGradient, smul_smul]
  have hi : Integrable (fun z => Q z * nonlinearValue φ N V z) μ :=
    (hQ.integrable p.q_one_lt.le).mul_of_top_left hNVtop
  have hR : MemLp R p.dual.q μ := (memLp_spatialMovingTimeAverage μx p.dual
    (sourceTimeExtension_memLp f₀ (hsource.mono_exponent le_top)) hh).mono_measure hμ
  have hr : Integrable (fun z => R z * nonlinearValue φ N V z) μ := by
    let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
    exact hR.integrable_mul hNVp
  have hj : Integrable (fun z => inner ℝ (Fh z) (nonlinearGradient φ N V H z)) μ :=
    Analysis.Internal.integrable_dual_inner p hFh hg
  let γ := nonlinearValue φ N V
  let Γ := nonlinearGradient φ N V H
  have hs : tsupport φ ⊆ spaceTimeCylinder D a (c-h) :=
    hsφ.trans (Set.prod_mono subset_rfl (Ioo_subset_Ioo had hec))
  have hcomp := has_energy_on_comp ho hb (averaged_hasEnergyOn hb hE hh a (c-h)) hN hL
  have hbound : ∀ᵐ z ∂cylinderMeasure D a (c-h), ‖N (V z)‖ ≤ 1 :=
    Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hN1 _
  have hid : ∀ r, |deriv (id : ℝ → ℝ) r| ≤ 1 := by simp only [deriv_id, abs_one, le_refl, implies_true]
  have hΓeq : nonlinearGradient φ id (fun z => N (V z)) (fun z => deriv N (V z) • H z) = Γ := by
    funext z
    simp only [nonlinearGradient, id_eq, deriv_id, mul_one, smul_smul, Γ]
  obtain ⟨hγ, hΓ⟩ := Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearTest_memLp
    ho hb hcomp 1 hbound φ hφ hcφ hs id contDiff_id hid
  change MemLp γ 2 volume at hγ
  rw [hΓeq] at hΓ
  have hw := Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearTest_spatialDistribution
    ho hb hcomp 1 hbound φ hφ hcφ hs id contDiff_id hid
  rw [hΓeq] at hw
  have hgZero (z : Space n × ℝ) (hz : z ∉ spaceTimeCylinder D d e) : Γ z = 0 :=
    Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient_eq_zero φ N V H
      (fun hz' => hz (hsφ hz'))
  have hvZero (z : Space n × ℝ) (hz : z ∉ spaceTimeCylinder D d e) : γ z = 0 :=
    Function.notMem_support.mp fun hz' =>
      hz (hsφ (Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearValue_support φ N V hz'))
  have hγ0 : ∀ᵐ z ∂volume, 0 ≤ γ z := by
    rw [show cylinderMeasure D d e = volume.restrict (spaceTimeCylinder D d e) from Measure.prod_restrict D (Ioo d e)] at hN0
    filter_upwards [(ae_restrict_iff' (ho.measurableSet.prod measurableSet_Ioo)).mp hN0] with z hz
    by_cases hzQ : z ∈ spaceTimeCylinder D d e
    · exact mul_nonneg (hφ0 z) (hz hzQ)
    · rw [hvZero z hzQ]
  have hγd : MemLp γ p.dual.q volume := by
    obtain ⟨B, hB⟩ := hφ.continuous.norm.bddAbove_range_of_hasCompactSupport hcφ.norm
    let : IsFiniteMeasure (volume.restrict (tsupport φ)) := isFiniteMeasure_restrict.mpr hcφ.measure_lt_top.ne
    refine Equation.Internal.LocalEnergy.Weak.Renormalized.memLp_global_of_support
      (isClosed_tsupport φ).measurableSet (MemLp.of_bound hγ.1.restrict B ?_)
      (Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearValue_support φ N V)
    exact Eventually.of_forall fun z => by
      rw [show ‖γ z‖ = ‖φ z‖ * |N (V z)| from norm_mul _ _]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hN1 _)).trans (hB (mem_range_self _))
  have h := forward_forced_test_nonpos ho hb hh (ν := ν) (Λ := Λ) hu hE
    (K := tsupport φ) hcφ hs (Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearValue_support φ N V)
    hγ hγd hγ0 hΓ hw
  have hμr : μ = (μx.prod (volume : Measure ℝ)).restrict (univ ×ˢ Ioo d e) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
    rfl
  change (∫ z, (Q z - R z) * γ z + inner ℝ (Fh z) (Γ z) ∂μx.prod volume) ≤ 0 at h
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := univ ×ˢ Ioo d e)
    (fun z hz => by
      have hzQ : z ∉ spaceTimeCylinder D d e := fun hzQ => hz ⟨mem_univ _, hzQ.2⟩
      simp only [hvZero z hzQ, hgZero z hzQ, mul_zero, inner_zero_right, add_zero]), ← hμr] at h
  change (∫ z, (Q z - R z) * γ z + inner ℝ (Fh z) (Γ z) ∂μ) ≤ 0 at h
  simp_rw [sub_mul] at h
  rw [integral_add (f := fun z => Q z * γ z - R z * γ z) (hi.sub hr) hj,
    integral_sub (f := fun z => Q z * γ z) hi hr] at h
  have hle : (∫ z, Q z * γ z ∂μ) + (∫ z, inner ℝ (Fh z) (Γ z) ∂μ) ≤ ∫ z, R z * γ z ∂μ := by
    linarith only [h]
  have hψt : MemLp (testTimeDerivative φ) ⊤ μ :=
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hcφ.fderiv_apply ℝ (0,1))
  have hJV : MemLp (fun z => J (V z)) p.q μ :=
    FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.memLp_comp hAv.value_memLp hJ
      (fun r => by rw [(hder r).deriv]; exact hN1 _)
  have hJi : Integrable (fun z => J (V z) * testTimeDerivative φ z) μ :=
    (hJV.integrable p.q_one_lt.le).mul_of_top_left hψt
  have htime : (∫ z, Q z * nonlinearValue φ N V z ∂μ) =
      -(∫ z, J (V z) * testTimeDerivative φ z ∂μ) := by
    change (∫ z, Q z * nonlinearValue φ N V z ∂μx.prod μt) =
      -(∫ z, J (V z) * testTimeDerivative φ z ∂μx.prod μt)
    rw [integral_prod _ hi, integral_prod _ hJi, ← integral_neg]
    apply integral_congr_ae
    filter_upwards [Equation.Internal.LocalEnergy.Weak.ae_memLp_time_fibers μx p hf] with x hx
    let ψ : ℝ → ℝ := fun t => φ (x,t)
    have hψ : ContDiff ℝ 1 ψ := hφ.comp (contDiff_const.prodMk contDiff_id)
    have hψd : ψ d = 0 := by
      change φ (x,d) = 0
      exact image_eq_zero_of_notMem_tsupport (fun hz => (lt_irrefl d) (hsφ hz).2.1)
    have hψe : ψ e = 0 := by
      change φ (x,e) = 0
      exact image_eq_zero_of_notMem_tsupport (fun hz => (lt_irrefl e) (hsφ hz).2.2)
    have h := Equation.Internal.LocalEnergy.Weak.Testing.integral_steklov_nonlinear_time
      (hx.locallyIntegrable p.q_one_lt.le) hJ hh
      (hψ.contDiffOn.absolutelyContinuousOnInterval (a := d) (b := e))
    rw [hψd, hψe, mul_zero, mul_zero, sub_self, zero_sub, intervalIntegral.integral_of_le hde.le,
      intervalIntegral.integral_of_le hde.le, ← restrict_Ioo_eq_restrict_Ioc] at h
    have hderJ : deriv J = N := funext fun r => (hder r).deriv
    have hderψ : deriv ψ = fun b => testTimeDerivative φ (x,b) :=
      funext fun b => by
        have h := (hφ.differentiable (by simp) (x,b)).hasFDerivAt.comp_hasDerivAt b
          ((hasDerivAt_const b x).prodMk (hasDerivAt_id b))
        exact h.deriv
    rw [hderJ, hderψ] at h
    convert h using 1
    · apply integral_congr_ae
      filter_upwards with b
      simp only [Q, V, forwardDifferenceQuotient, averagedValue, nonlinearValue, ψ]
      ring
    · rfl
  change (∫ z, Q z * nonlinearValue φ N V z ∂μ) +
    (∫ z, inner ℝ (Fh z) (nonlinearGradient φ N V H z) ∂μ) ≤ ∫ z, R z * nonlinearValue φ N V z ∂μ at hle
  exact htime ▸ hle

/-- Strong convergence of the two chain-rule gradient terms at a fixed
smooth level in the proof of `lem:persistence`. -/
private theorem tendsto_nonlinear_gradient_of_strong {n : ℕ} (p : Exponent)
    {μ : Measure (Space n × ℝ)} {φ : Space n × ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hcφ : HasCompactSupport φ)
    {N : ℝ → ℝ} (hN : ContDiff ℝ 1 N) {L : ℝ} (hL : ∀ s, |deriv N s| ≤ L)
    {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    {v : ℕ → Space n × ℝ → ℝ} {H : ℕ → Space n × ℝ → HilbertVec n}
    (hu : AEStronglyMeasurable u μ) (hG : MemLp G p.q μ)
    (hv : ∀ j, AEStronglyMeasurable (v j) μ) (hH : ∀ j, MemLp (H j) p.q μ)
    (hvlim : Tendsto (fun j => eLpNorm (v j - u) p.q μ) atTop (𝓝 0))
    (hHlim : Tendsto (fun j => eLpNorm (H j - G) p.q μ) atTop (𝓝 0)) :
    Tendsto (fun j => eLpNorm (nonlinearGradient φ N (v j) (H j) -
      nonlinearGradient φ N u G) p.q μ) atTop (𝓝 0) := by
  let dφ := testSpatialGradient φ
  have hdφ := continuous_testSpatialGradient_C1 hφ
  obtain ⟨C, hC⟩ := hφ.continuous.norm.bddAbove_range_of_hasCompactSupport hcφ.norm
  obtain ⟨B, hB⟩ := hdφ.norm.bddAbove_range_of_hasCompactSupport
    (Equation.Internal.LocalEnergy.Weak.Renormalized.hasCompactSupport_testSpatialGradient hcφ).norm
  have hpt := FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.tendsto_deriv_smul p
    hv hu hH hG hvlim hHlim hN hL
  let f (j : ℕ) (z : Space n × ℝ) :=
    φ z • (deriv N (v j z) • H j z - deriv N (u z) • G z)
  let g (j : ℕ) (z : Space n × ℝ) := (N (v j z) - N (u z)) • dφ z
  have h₁ := Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_eLpNorm_of_norm_le_mul
    hpt (C := C) (f := f) (fun j => Eventually.of_forall fun z => by
      dsimp only [f]
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hC (mem_range_self _)) (norm_nonneg _))
  have hL0 := FunctionSpaces.Internal.deriv_bound_nonneg hL
  have h₂ := Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_eLpNorm_of_norm_le_mul
    hvlim (C := L * B) (f := g) (fun j => Eventually.of_forall fun z => by
      have h := (FunctionSpaces.Internal.lipschitzWith_of_global_deriv_bound hN hL).dist_le_mul
        (v j z) (u z)
      have hh : ‖N (v j z) - N (u z)‖ ≤ L * ‖v j z - u z‖ := by
        simpa only [Real.dist_eq, Real.norm_eq_abs, Real.coe_toNNReal _ hL0] using h
      dsimp only [g, Pi.sub_apply]
      rw [norm_smul]
      exact (mul_le_mul hh (hB (mem_range_self _)) (norm_nonneg _) (by positivity)).trans_eq (by ring))
  have hderc := hN.continuous_deriv (by norm_num)
  apply (Analysis.Internal.tendsto_eLpNorm_add_zero p.q_one_lt.le
    (fun j => hφ.continuous.aestronglyMeasurable.smul
      (((hderc.comp_aestronglyMeasurable (hv j)).smul (hH j).1).sub
        ((hderc.comp_aestronglyMeasurable hu).smul hG.1)))
    (fun j => ((hN.continuous.comp_aestronglyMeasurable (hv j)).sub
        (hN.continuous.comp_aestronglyMeasurable hu)).smul hdφ.aestronglyMeasurable)
    h₁ h₂).congr
  intro j
  apply eLpNorm_congr_ae
  filter_upwards with z
  change f j z + g j z = nonlinearGradient φ N (v j) (H j) z - nonlinearGradient φ N u G z
  dsimp only [f, g, nonlinearGradient, dφ]
  rw [smul_sub, sub_smul, smul_smul, smul_smul]
  abel

/-- At each fixed smooth level the original coefficient flux is recovered
before discarding the coercive term in the proof of `lem:persistence`. -/
private theorem renormalized_sub_le_source_of_average_nonneg {n : ℕ} {p : Exponent}
    {D : Set (Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {a c d e : ℝ} (had : a ≤ d) (hde : d < e) (hec : e < c)
    {u f : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    {ν Λ : ℝ} {A : StructureOperator n} [IsPStructure p ν Λ A]
    (hu : IsWeakSubsolutionWith p A (spaceTimeCylinder D a c) u G f)
    (hE : HasEnergyOn p D a c u G)
    {φ : Space n × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hcφ : HasCompactSupport φ)
    (hsφ : tsupport φ ⊆ spaceTimeCylinder D d e) (hφ0 : ∀ z, 0 ≤ φ z)
    {N J : ℝ → ℝ} (hN : ContDiff ℝ 1 N) (hJ : ContDiff ℝ 1 J)
    (hder : ∀ r, HasDerivAt J (N r) r)
    (hN0 : ∀ h : ℝ, 0 < h → e ≤ c-h →
      ∀ᵐ z ∂cylinderMeasure D d e, 0 ≤ N (averagedValue h a c u z))
    (hN1 : ∀ r, |N r| ≤ 1)
    {L : ℝ} (hL : ∀ r, |deriv N r| ≤ L) :
    -(∫ z, J (u z) * testTimeDerivative φ z ∂cylinderMeasure D d e) +
      (∫ z, inner ℝ (A z (G z)) (nonlinearGradient φ N u G z) ∂cylinderMeasure D d e) ≤
      ∫ z, f z * nonlinearValue φ N u z ∂cylinderMeasure D d e := by
  let μx := volume.restrict D
  let μt := volume.restrict (Ioo d e)
  let μ := cylinderMeasure D d e
  let : IsFiniteMeasure μx := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure μt := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (μx.prod μt))
  let ε (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  have hepos (j : ℕ) : 0 < ε j := by dsimp [ε]; positivity
  have helim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let V (j : ℕ) := averagedValue (ε j) a c u
  let H (j : ℕ) := averagedGradient (ε j) a c G
  let Fh (j : ℕ) (z : Space n × ℝ) := movingTimeAverage (ε j)
    (fun r => (Ioo a c).indicator (fun r => A (z.1,r) (G (z.1,r))) r) z.2
  obtain ⟨hFm, hVt, hHt, hFt⟩ := Propagation.dr8_tendsto_forward_averages_on_cylinder ho had hec.le
    (ν := ν) (Λ := Λ) (A := A) hE.value_memLp hE.gradient_memLp hepos helim
  have hEz (j : ℕ) := averaged_hasEnergyOn hb hE (hepos j) d e
  have hsub : μ ≤ cylinderMeasure D a c :=
    Measure.prod_mono le_rfl (Measure.restrict_mono (Ioo_subset_Ioo had hec.le) le_rfl)
  have hUm := hE.value_memLp.mono_measure hsub
  have hGm := hE.gradient_memLp.mono_measure hsub
  have hFm₀ := (Propagation.dr8_memLp_flux_on_cylinder p (ν := ν) (Λ := Λ) A hE.gradient_memLp).mono_measure hsub
  have hφtop : MemLp φ ⊤ μ := hφ.continuous.memLp_of_hasCompactSupport hcφ
  have hdφtop := memLp_testSpatialGradient_C1 hφ hcφ ⊤ μ
  have hgm {v : Space n × ℝ → ℝ} {g : Space n × ℝ → HilbertVec n}
      (hv : MemLp v p.q μ) (hg : MemLp g p.q μ) : MemLp (nonlinearGradient φ N v g) p.q μ := by
    have h₁ : MemLp (fun z => φ z • (deriv N (v z) • g z)) p.q μ :=
      (FunctionSpaces.Internal.memLp_deriv_smul_of_global_deriv_bound hv.1 hg hN hL).smul hφtop
    have h₂ : MemLp (fun z => N (v z) • testSpatialGradient φ z) p.q μ :=
      hdφtop.smul (FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.memLp_comp hv hN hL)
    apply (h₁.add h₂).ae_eq
    filter_upwards with z
    change φ z • (deriv N (v z) • g z) + N (v z) • testSpatialGradient φ z =
      nonlinearGradient φ N v g z
    rw [nonlinearGradient, smul_smul]
  have hgt := tendsto_nonlinear_gradient_of_strong p hφ hcφ hN hL hUm.1 hGm
    (fun j => (hEz j).value_memLp.1) (fun j => (hEz j).gradient_memLp) hVt hHt
  have hflux := Regularity.Internal.LocalEnergy.Weak.tendsto_integral_inner_of_strong_pair p
    hFm₀ (hgm hUm hGm) hFm (fun j => hgm (hEz j).value_memLp (hEz j).gradient_memLp) hFt hgt
  have hJ' (r : ℝ) : |deriv J r| ≤ 1 := by rw [(hder r).deriv]; exact hN1 _
  have hJt := Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_eLpNorm_of_norm_le_mul
    hVt (C := 1) (f := fun j z => J (V j z) - J (u z))
    (fun j => Eventually.of_forall fun z => by
      have hh := (FunctionSpaces.Internal.lipschitzWith_of_global_deriv_bound hJ hJ').dist_le_mul
        (V j z) (u z)
      simpa only [Real.dist_eq, Real.norm_eq_abs, NNReal.coe_one, Real.toNNReal_one,
        Pi.sub_apply, one_mul] using hh)
  have hdt : MemLp (testTimeDerivative φ) p.dual.q μ :=
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hcφ.fderiv_apply ℝ (0,1))
  have ht := Regularity.Internal.LocalEnergy.Weak.Raw.tendsto_integral_mul_fixed_eventually p
    hdt (FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.memLp_comp hUm hJ hJ')
    (Eventually.of_forall fun j => FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.memLp_comp
      (hEz j).value_memLp hJ hJ') hJt
  have ht' : Tendsto (fun j => -(∫ z, J (V j z) * testTimeDerivative φ z ∂μ)) atTop
      (𝓝 (-(∫ z, J (u z) * testTimeDerivative φ z ∂μ))) := by simpa only [mul_comm] using ht.neg
  let : IsFiniteMeasure (volume.restrict (Ioo a c) : Measure ℝ) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (cylinderMeasure D a c) :=
    inferInstanceAs (IsFiniteMeasure (μx.prod (volume.restrict (Ioo a c))))
  have hf : MemLp f ⊤ (cylinderMeasure D a c) := by
    rw [show cylinderMeasure D a c = volume.restrict (spaceTimeCylinder D a c)
      from Measure.prod_restrict D (Ioo a c)]
    exact hu.1.source_memLp
  let S := sourceTimeExtension a c f
  let R (j : ℕ) (z : Space n × ℝ) :=
    movingTimeAverage (ε j) (fun r => S (z.1,r)) z.2
  have hS : MemLp S p.dual.q (μx.prod volume) :=
    sourceTimeExtension_memLp f (hf.mono_exponent le_top)
  have hμ : μ ≤ μx.prod volume := Measure.prod_mono le_rfl Measure.restrict_le_self
  have hR (j : ℕ) : MemLp (R j) p.dual.q μ :=
    (memLp_spatialMovingTimeAverage μx p.dual hS (hepos j)).mono_measure hμ
  have hSe : S =ᵐ[μ] f := by
    have hm : μ ≤ volume.restrict (spaceTimeCylinder D a c) := by
      rw [← show cylinderMeasure D a c = volume.restrict (spaceTimeCylinder D a c)
        from Measure.prod_restrict D (Ioo a c)]
      exact hsub
    filter_upwards [ae_mono hm (ae_restrict_mem ((ho.measurableSet).prod measurableSet_Ioo))]
      with z hz
    change (univ ×ˢ Ioo a c).indicator f z = f z
    exact indicator_of_mem (show z ∈ univ ×ˢ Ioo a c from ⟨mem_univ _, hz.2⟩) _
  have hRt := Equation.Internal.LocalEnergy.Weak.tendsto_eLpNorm_joint_average_sub
    μx p.dual hS hepos helim
  have hRt' : Tendsto (fun j => eLpNorm (fun z => R j z - f z) p.dual.q μ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hRt
      (fun _ => bot_le) (fun j => ?_)
    rw [← eLpNorm_congr_ae (hSe.mono fun z hz => congrArg (R j z - ·) hz :
      (fun z => R j z - S z) =ᵐ[μ] fun z => R j z - f z)]
    exact eLpNorm_mono_measure _ hμ
  have hNV {v : Space n × ℝ → ℝ} (hv : MemLp v p.q μ) :
      MemLp (nonlinearValue φ N v) p.q μ := by
    exact MemLp.mul (p := ⊤) (q := p.q) (r := p.q)
      (FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.memLp_comp hv hN hL) hφtop
  obtain ⟨B, hB⟩ := hφ.continuous.norm.bddAbove_range_of_hasCompactSupport hcφ.norm
  have hL0 := FunctionSpaces.Internal.deriv_bound_nonneg hL
  have hNVt := Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_eLpNorm_of_norm_le_mul
    hVt (C := B * L) (f := fun j z => nonlinearValue φ N (V j) z - nonlinearValue φ N u z)
    (fun j => Eventually.of_forall fun z => by
      have hh := (FunctionSpaces.Internal.lipschitzWith_of_global_deriv_bound hN hL).dist_le_mul
        (V j z) (u z)
      have hd : ‖N (V j z) - N (u z)‖ ≤ L * ‖V j z - u z‖ := by
        simpa only [Real.dist_eq, Real.norm_eq_abs, Real.coe_toNNReal _ hL0] using hh
      rw [nonlinearValue, nonlinearValue, ← mul_sub, norm_mul, Pi.sub_apply]
      exact (mul_le_mul (hB (mem_range_self _)) hd (norm_nonneg _)
        (le_trans (norm_nonneg _) (hB (mem_range_self z)))).trans_eq (by ring))
  have hsource := Equation.Internal.LocalEnergy.Weak.tendsto_integral_mul_of_strong_pair p
    ((hf.mono_exponent le_top).mono_measure hsub) (hNV hUm) hR
    (fun j => hNV (hEz j).value_memLp) hRt' hNVt
  apply le_of_tendsto_of_tendsto (ht'.add hflux) hsource
  filter_upwards [helim.eventually (gt_mem_nhds (sub_pos.mpr hec))] with j hj
  exact integral_forward_nonlinear_nonpos ho hb (hepos j) had hde (by linarith)
    (ν := ν) (Λ := Λ) hu hE hφ hcφ hsφ hφ0 hN hJ hder (hN0 _ (hepos j) (by linarith)) hN1 hL

/-- The nonnegative renormalized multiplier on the reflected weak state in
`lem:persistence`, with no L² requirement on the state before truncation. -/
private theorem Internal.dr8_renormalized_sub_nonpos_of_bounded_multiplier {n : ℕ} {p : Exponent}
    {D : Set (Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {a c d e : ℝ} (had : a ≤ d) (hde : d < e) (hec : e < c)
    {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    {ν Λ : ℝ} {A : StructureOperator n} [IsPStructure p ν Λ A]
    (hu : IsWeakSubsolutionWith p A (spaceTimeCylinder D a c) u G)
    (hE : HasEnergyOn p D a c u G)
    {φ : Space n × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hcφ : HasCompactSupport φ)
    (hsφ : tsupport φ ⊆ spaceTimeCylinder D d e) (hφ0 : ∀ z, 0 ≤ φ z)
    {N J : ℝ → ℝ} (hN : ContDiff ℝ 1 N) (hJ : ContDiff ℝ 1 J)
    (hder : ∀ r, HasDerivAt J (N r) r) (hN0 : ∀ r, 0 ≤ N r) (hN1 : ∀ r, N r ≤ 1)
    {L : ℝ} (hL : ∀ r, |deriv N r| ≤ L) :
    -(∫ z, J (u z) * testTimeDerivative φ z ∂cylinderMeasure D d e) +
      (∫ z, inner ℝ (A z (G z)) (nonlinearGradient φ N u G z) ∂cylinderMeasure D d e) ≤ 0 := by
  simpa only [Pi.zero_apply, zero_mul, integral_zero] using
    renormalized_sub_le_source_of_average_nonneg ho hb had hde hec (ν := ν) (Λ := Λ)
      hu hE hφ hcφ hsφ hφ0 hN hJ hder (fun _ _ _ => Eventually.of_forall fun _ => hN0 _)
      (fun r => (abs_of_nonneg (hN0 r)).symm ▸ hN1 r) hL

/-- The compact quadratic subsolution test used for lower levels in
`eq:weak-harnack`. The positivity condition is needed only on the range
of the independently averaged states. -/
private theorem Internal.dr8_quadratic_sub_nonpos {n : ℕ} (_hn : 2 ≤ n) {p : Exponent}
    {ν Λ : ℝ} {A : StructureOperator n} [IsPStructure p ν Λ A]
    {D : Set (Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {a c d e : ℝ} (had : a ≤ d) (hde : d < e) (hec : e < c)
    {w : Space n × ℝ → ℝ} {H : Space n × ℝ → HilbertVec n}
    (hu : IsWeakSubsolutionWith p A (spaceTimeCylinder D a c) w H)
    (hE : HasEnergyOn p D a c w H) {M : ℝ} (hM : 0 ≤ M)
    (hw : ∀ᵐ z ∂cylinderMeasure D a c, 0 ≤ w z ∧ w z ≤ M)
    {φ : Space n × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hcφ : HasCompactSupport φ)
    (hsφ : tsupport φ ⊆ spaceTimeCylinder D d e) (hφ0 : ∀ z, 0 ≤ φ z) :
    -(∫ z, (w z)^2/2 * testTimeDerivative φ z ∂cylinderMeasure D d e) +
      (∫ z, inner ℝ (A z (H z)) (φ z • H z + w z • testSpatialGradient φ z)
        ∂cylinderMeasure D d e) ≤ 0 := by
  let χ : ContDiffBump (0 : ℝ) :=
    ⟨M+1, M+2, by positivity, by linarith⟩
  let N := fun r : ℝ => r * χ r
  have hN : ContDiff ℝ ∞ N := contDiff_id.mul χ.contDiff
  have hcN : HasCompactSupport N := χ.hasCompactSupport.mul_left
  obtain ⟨C, hC⟩ := hN.continuous.norm.bddAbove_range_of_hasCompactSupport hcN.norm
  obtain ⟨L, hL⟩ := (hN.continuous_deriv (by simp)).norm.bddAbove_range_of_hasCompactSupport hcN.deriv.norm
  let B := max 1 C
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  let N' := fun r => B⁻¹ * N r
  have hN' : ContDiff ℝ 1 N' := contDiff_const.mul (hN.of_le (by simp))
  have hN'd (r : ℝ) : HasDerivAt N' (B⁻¹ * deriv N r) r :=
    ((hN.differentiable (by simp) r).hasDerivAt).const_mul _
  have hN0 (r : ℝ) (hr : 0 ≤ r) : 0 ≤ N' r :=
    mul_nonneg (inv_nonneg.mpr hB.le) (mul_nonneg hr χ.nonneg)
  have hNB (r : ℝ) : |N' r| ≤ 1 := by
    change |B⁻¹*N r| ≤ 1
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hB.le), ← div_eq_inv_mul]
    exact (div_le_one hB).mpr ((hC (mem_range_self r)).trans (le_max_right _ _))
  have hNL (r : ℝ) : |deriv N' r| ≤ B⁻¹*L := by
    rw [(hN'd r).deriv, abs_mul, abs_of_nonneg (inv_nonneg.mpr hB.le)]
    exact mul_le_mul_of_nonneg_left (hL (mem_range_self r)) (inv_nonneg.mpr hB.le)
  let J := fun r : ℝ => ∫ x in (0:ℝ)..r, N' x
  have hJd (r : ℝ) : HasDerivAt J (N' r) r :=
    intervalIntegral.integral_hasDerivAt_right (hN'.continuous.intervalIntegrable 0 r)
      hN'.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hN'.continuous.continuousAt
  have hJ : ContDiff ℝ 1 J := contDiff_one_iff_deriv.mpr
    ⟨fun r => (hJd r).differentiableAt, by
      rw [show deriv J = N' from funext fun r => (hJd r).deriv]
      exact hN'.continuous⟩
  have hN'eq (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ M) :
      N' r = B⁻¹*r ∧ deriv N' r = B⁻¹ := by
    have hr : r ∈ Metric.ball (0 : ℝ) χ.rIn := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hr₀]
      exact hr₁.trans_lt (lt_add_one _)
    have hχ := χ.eventuallyEq_one_of_mem_ball hr
    have he : N' =ᶠ[𝓝 r] fun x => B⁻¹ * x :=
      hχ.mono fun x hx => by dsimp only [N', N]; rw [hx, Pi.one_apply, mul_one]
    exact ⟨he.eq_of_nhds, ((hasDerivAt_id r).const_mul B⁻¹ |>.congr_of_eventuallyEq he).deriv.trans (mul_one _)⟩
  have hJeq (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ M) : J r = B⁻¹ * (r^2/2) := by
    have h (x : ℝ) (hx : x ∈ uIcc 0 r) :
        HasDerivAt (fun y : ℝ => B⁻¹ * (y^2/2)) (N' x) x := by
      rw [uIcc_of_le hr₀] at hx
      rw [(hN'eq x hx.1 (hx.2.trans hr₁)).1]
      have h := (((hasDerivAt_id x).pow 2).div_const 2).const_mul B⁻¹
      have he : B⁻¹ * ((2:ℕ) * id x ^ (2-1:ℕ) * 1 / 2) = B⁻¹ * x := by
        norm_num [id]
      rw [he] at h
      exact h
    dsimp only [J]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h (hN'.continuous.intervalIntegrable 0 r)]
    ring
  have hA (h : ℝ) (hh : 0 < h) (heh : e ≤ c-h) :
      ∀ᵐ z ∂cylinderMeasure D d e, 0 ≤ N' (averagedValue h a c w z) :=
    (Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue_range hb hE hw hh had
      (by linarith)).mono fun z hz => hN0 _ hz.1
  have h := renormalized_sub_le_source_of_average_nonneg (ν := ν) (Λ := Λ) ho hb
    had hde hec hu hE hφ hcφ hsφ hφ0 hN' hJ hJd hA hNB hNL
  simp only [Pi.zero_apply, zero_mul, integral_zero] at h
  have hsub : cylinderMeasure D d e ≤ cylinderMeasure D a c :=
    Measure.prod_mono le_rfl (Measure.restrict_mono (Ioo_subset_Ioo had hec.le) le_rfl)
  have hJ' : (fun z => J (w z) * testTimeDerivative φ z) =ᵐ[cylinderMeasure D d e]
      fun z => B⁻¹ * ((w z)^2/2 * testTimeDerivative φ z) := by
    filter_upwards [ae_mono hsub hw] with z hz
    rw [hJeq _ hz.1 hz.2, mul_assoc]
  have hF' : (fun z => inner ℝ (A z (H z)) (nonlinearGradient φ N' w H z))
      =ᵐ[cylinderMeasure D d e] fun z => B⁻¹ *
        inner ℝ (A z (H z)) (φ z • H z + w z • testSpatialGradient φ z) := by
    filter_upwards [ae_mono hsub hw] with z hz
    simp only [nonlinearGradient, (hN'eq _ hz.1 hz.2).1, (hN'eq _ hz.1 hz.2).2,
      inner_add_right, real_inner_smul_right]
    ring
  rw [integral_congr_ae hJ', integral_congr_ae hF', integral_const_mul, integral_const_mul,
    ← mul_neg, ← mul_add] at h
  exact nonpos_of_mul_nonpos_right h (inv_pos.mpr hB)

/-- The primitive of the smooth positive multiplier used in `lem:persistence`
approximates the positive part with error at most the transition width. -/
private theorem Internal.dr8_integral_smooth_transition_bounds {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    let J := ∫ t in (0 : ℝ)..r, Real.smoothTransition (t / ε)
    0 ≤ J ∧ J ≤ max r 0 ∧ max r 0 - ε ≤ J := by
  let N := fun t => Real.smoothTransition (t / ε)
  have hc : Continuous N := Real.smoothTransition.continuous.comp (continuous_id.div_const ε)
  have hN0 (t : ℝ) : 0 ≤ N t := Real.smoothTransition.nonneg _
  have hN1 (t : ℝ) : N t ≤ 1 := Real.smoothTransition.le_one _
  change 0 ≤ (∫ t in (0 : ℝ)..r, N t) ∧ (∫ t in (0 : ℝ)..r, N t) ≤ max r 0 ∧
    max r 0 - ε ≤ (∫ t in (0 : ℝ)..r, N t)
  rcases le_or_gt r 0 with hr | hr
  · have hzero : (∫ t in (0 : ℝ)..r, N t) = 0 := by
      rw [intervalIntegral.integral_symm, neg_eq_zero]
      rw [intervalIntegral.integral_of_le hr]
      apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc r 0) measurableSet_Ioc] with t ht
      exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ht.2 hε.le)
    simp [hzero, max_eq_right hr, hε.le]
  · have h0 := intervalIntegral.integral_nonneg_of_forall hr.le hN0 (μ := volume)
    have h1 : (∫ t in (0 : ℝ)..r, N t) ≤ r := by
      calc
        _ ≤ ∫ _ in (0 : ℝ)..r, (1 : ℝ) :=
          intervalIntegral.integral_mono_on hr.le (hc.intervalIntegrable _ _)
            (intervalIntegrable_const) (fun t _ => hN1 t)
        _ = _ := by simp
    rw [max_eq_left hr.le]
    refine ⟨h0, h1, ?_⟩
    by_cases h : r ≤ ε
    · exact (sub_nonpos.mpr h).trans h0
    have hh : ε ≤ r := le_of_not_ge h
    have htail : (∫ t in ε..r, N t) = r - ε := by
      calc
        _ = ∫ _ in ε..r, (1 : ℝ) := intervalIntegral.integral_congr fun t ht =>
          Real.smoothTransition.one_of_one_le ((le_div_iff₀ hε).mpr
            (by rw [one_mul, ← min_eq_left hh]; exact ht.1))
        _ = _ := by simp
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 ε) (hc.intervalIntegrable ε r), htail]
    exact le_add_of_nonneg_left (intervalIntegral.integral_nonneg_of_forall hε.le hN0)

end PParabolic.Coefficient.Harnack

end

section

/-! Bounds for spatial cutoff functions and level sets. -/

open Set Filter MeasureTheory
open scoped ENNReal Topology ContDiff InnerProductSpace

namespace PParabolic.Coefficient.Harnack

open Propagation FunctionSpaces
open FunctionSpaces.Evolution (HPath ClosedTime)

open FunctionSpaces
open Equation.LocalEnergy.Weak (HasEnergyOn cylinderMeasure testTimeDerivative testSpatialGradient)

open Equation.Internal.LocalEnergy.Weak.Renormalized (nonlinearGradient memLp_testSpatialGradient_C1)

/-- Passage through the smooth levels for the reflected subsolution in
`lem:persistence`. Coercivity is used on the original gradient and flux. -/
private theorem integral_positive_part_nonpos {n : ℕ} (_hn : 2 ≤ n) {p : Exponent}
    {D : Set (Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {a c e : ℝ} (hae : a < e) (hec : e < c)
    {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    {ν Λ : ℝ} {A : StructureOperator n} [IsPStructure p ν Λ A]
    (hu : IsWeakSubsolutionWith p A (spaceTimeCylinder D a c) u G)
    (hE : HasEnergyOn p D a c u G)
    {φ : Space n × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcφ : HasCompactSupport φ)
    (hsφ : tsupport φ ⊆ spaceTimeCylinder D a e) (hφ0 : ∀ z, 0 ≤ φ z) :
    (∫ z, weakIntegrand A (fun z => max (u z) 0) (fun z => if 0 < u z then G z else 0)
      φ z ∂cylinderMeasure D a e) ≤ 0 := by
  let μ := cylinderMeasure D a e
  have hμ : μ ≤ volume := by
    rw [show μ = volume.restrict (spaceTimeCylinder D a e) from Measure.prod_restrict D (Ioo a e)]
    exact Measure.restrict_le_self
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a e)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs
    (IsFiniteMeasure ((spatialMeasure D).prod (volume.restrict (Ioo a e))))
  have hsub : μ ≤ cylinderMeasure D a c :=
    Measure.prod_mono le_rfl (Measure.restrict_mono (Ioo_subset_Ioo_right hec.le) le_rfl)
  let ε (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  have hepos (j : ℕ) : 0 < ε j := by dsimp [ε]; positivity
  have helim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let N (j : ℕ) (r : ℝ) := Real.smoothTransition (r / ε j)
  let J (j : ℕ) (r : ℝ) := ∫ t in (0 : ℝ)..r, N j t
  let F : Space n × ℝ → HilbertVec n := fun z => A z (G z)
  let dφ := testSpatialGradient φ
  let dₜφ := testTimeDerivative φ
  have hN (j : ℕ) : ContDiff ℝ 1 (N j) :=
    Real.smoothTransition.contDiff.comp (contDiff_id.div_const _)
  have hN0 (j : ℕ) (r : ℝ) : 0 ≤ N j r := Real.smoothTransition.nonneg _
  have hN1 (j : ℕ) (r : ℝ) : N j r ≤ 1 := Real.smoothTransition.le_one _
  have hder (j : ℕ) (r : ℝ) : HasDerivAt (J j) (N j r) r :=
    intervalIntegral.integral_hasDerivAt_right
      ((hN j).continuous.intervalIntegrable _ _)
      ((hN j).continuous.stronglyMeasurableAtFilter volume (𝓝 r)) (hN j).continuous.continuousAt
  have hJ (j : ℕ) : ContDiff ℝ 1 (J j) := by
    apply contDiff_one_iff_deriv.mpr
    refine ⟨fun r => (hder j r).differentiableAt, ?_⟩
    rw [show deriv (J j) = N j from funext (fun r => (hder j r).deriv)]
    exact (hN j).continuous
  have hNₘ (j : ℕ) : Monotone (N j) :=
    fun r s hrs => Real.smoothTransition.monotone (div_le_div_of_nonneg_right hrs (hepos j).le)
  obtain ⟨L, hL0, hL⟩ := Analysis.exists_nonneg_bound_abs_deriv_smoothTransition
  have hNder (j : ℕ) (r : ℝ) : |deriv (N j) r| ≤ L / ε j := by
    have hdiff : Differentiable ℝ Real.smoothTransition :=
      (Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable (by simp)
    have h := (hdiff (r / ε j)).hasDerivAt.comp r
      ((hasDerivAt_id r).div_const (ε j))
    change HasDerivAt (N j) (deriv Real.smoothTransition (r / ε j) * (1 / ε j)) r at h
    rw [h.deriv, abs_mul, abs_of_pos (one_div_pos.mpr (hepos j)), ← div_eq_mul_one_div]
    exact div_le_div_of_nonneg_right (hL _) (hepos j).le
  have hUm := hE.value_memLp.mono_measure hsub
  have hGm := hE.gradient_memLp.mono_measure hsub
  have hFm := (dr8_memLp_flux_on_cylinder p (ν := ν) (Λ := Λ) A hE.gradient_memLp).mono_measure hsub
  have hφ1 := hφ.of_le (show (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by simp)
  have hi := Analysis.Internal.integrable_dual_inner p hFm
    (memLp_testSpatialGradient_C1 hφ1 hcφ p.q μ)
  have hdt : MemLp dₜφ ⊤ μ :=
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hcφ.fderiv_apply ℝ (0,1))
  let S (j : ℕ) (z : Space n × ℝ) := N j (u z) * inner ℝ (F z) (dφ z)
  let B (j : ℕ) (z : Space n × ℝ) := φ z * deriv (N j) (u z) * inner ℝ (F z) (G z)
  have hS (j : ℕ) : Integrable (S j) μ := hi.norm.mono'
    (((hN j).continuous.comp_aestronglyMeasurable hUm.1).mul hi.1)
    (Eventually.of_forall fun z => by
      dsimp only [S]
      rw [norm_mul, Real.norm_of_nonneg (hN0 j _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (hN1 j _))
  have hB (j : ℕ) : Integrable (B j) μ := by
    have hm := FunctionSpaces.Internal.memLp_deriv_smul_of_global_deriv_bound hUm.1 hGm (hN j) (hNder j)
    have hf := Analysis.Internal.integrable_dual_inner p hFm
      (hm.smul (hφ.continuous.memLp_of_hasCompactSupport hcφ : MemLp φ ⊤ μ))
    apply hf.congr
    filter_upwards with z
    change inner ℝ (F z) (φ z • (deriv (N j) (u z) • G z)) = B j z
    rw [smul_smul, inner_smul_right]
  have hB0 (j : ℕ) : 0 ≤ ∫ z, B j z ∂μ := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_mono hμ (IsPStructure.coercive (p := p) (ν := ν) (Λ := Λ) (𝒜 := A))]
      with z hz
    exact mul_nonneg (mul_nonneg (hφ0 _) ((hNₘ j).deriv_nonneg))
      ((mul_nonneg (IsPStructure.ν_pos (p := p) (ν := ν) (Λ := Λ) (𝒜 := A)).le (Real.rpow_nonneg (norm_nonneg _) _)).trans (hz (G z)))
  have hsign (j : ℕ) : -(∫ z, J j (u z) * dₜφ z ∂μ) + ∫ z, S j z ∂μ ≤ 0 := by
    have h := Internal.dr8_renormalized_sub_nonpos_of_bounded_multiplier ho hb le_rfl hae hec (ν := ν) (Λ := Λ)
      hu hE hφ1 hcφ hsφ hφ0 (hN j) (hJ j) (hder j) (hN0 j) (hN1 j) (hNder j)
    have heq : (fun z => inner ℝ (F z) (nonlinearGradient φ (N j) u G z)) = B j + S j := by
      funext z
      simp only [nonlinearGradient, inner_add_right, inner_smul_right, Pi.add_apply, B, S, dφ]
    rw [heq] at h
    change -(∫ z, J j (u z) * dₜφ z ∂μ) + (∫ z, B j z + S j z ∂μ) ≤ 0 at h
    rw [integral_add (hB j) (hS j)] at h
    linarith only [h, hB0 j]
  have hJlim (r : ℝ) : Tendsto (fun j => J j r) atTop (𝓝 (max r 0)) := by
    have hbelow : Tendsto (fun j => max r 0 - ε j) atTop (𝓝 (max r 0)) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := max r 0)).sub helim
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le hbelow tendsto_const_nhds
    · exact fun j => (Internal.dr8_integral_smooth_transition_bounds (hepos j) r).2.2
    · exact fun j => (Internal.dr8_integral_smooth_transition_bounds (hepos j) r).2.1
  have hNlim (r : ℝ) : Tendsto (fun j => N j r) atTop (𝓝 (if 0 < r then 1 else 0)) := by
    by_cases hr : 0 < r
    · rw [if_pos hr]
      apply tendsto_const_nhds.congr'
      filter_upwards [helim.eventually (gt_mem_nhds hr)] with j hj
      exact (Real.smoothTransition.one_of_one_le ((le_div_iff₀ (hepos j)).2
        (by simpa only [one_mul] using hj.le))).symm
    · rw [if_neg hr]
      exact tendsto_const_nhds.congr fun j =>
        (Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
          (le_of_not_gt hr) (hepos j).le)).symm
  have ht := tendsto_integral_filter_of_dominated_convergence
    (fun z => ‖u z‖ * ‖dₜφ z‖)
    (Eventually.of_forall fun j => ((hJ j).continuous.comp_aestronglyMeasurable hUm.1).mul hdt.1)
    (Eventually.of_forall fun j => Eventually.of_forall fun z => by
      change ‖J j (u z) * dₜφ z‖ ≤ _
      have hJ0 : 0 ≤ J j (u z) := (Internal.dr8_integral_smooth_transition_bounds (hepos j) (u z)).1
      rw [norm_mul, Real.norm_of_nonneg hJ0]
      exact mul_le_mul_of_nonneg_right
        ((Internal.dr8_integral_smooth_transition_bounds (hepos j) (u z)).2.1.trans
          (max_le (by exact le_abs_self _) (norm_nonneg _))) (norm_nonneg _))
    ((hUm.integrable p.q_one_lt.le).norm.mul_of_top_left hdt.norm)
    (Eventually.of_forall fun z => (hJlim (u z)).mul tendsto_const_nhds)
  have hs := tendsto_integral_filter_of_dominated_convergence
    (fun z => ‖inner ℝ (F z) (dφ z)‖) (Eventually.of_forall fun j => (hS j).1)
    (Eventually.of_forall fun j => Eventually.of_forall fun z => by
      dsimp only [S]
      rw [norm_mul, Real.norm_of_nonneg (hN0 j _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (hN1 j _))
    hi.norm (Eventually.of_forall fun z => (hNlim (u z)).mul tendsto_const_nhds)
  have hlimit := le_of_tendsto (ht.neg.add hs) (Eventually.of_forall hsign)
  have hIt : Integrable (fun z => -(max (u z) 0 * dₜφ z)) μ := by
    apply ((hUm.integrable p.q_one_lt.le).norm.mul_of_top_left hdt.norm).mono'
    · exact (((continuous_id.max continuous_const).comp_aestronglyMeasurable hUm.1).mul hdt.1).neg
    · filter_upwards with z
      simp only [norm_neg, norm_mul, Real.norm_of_nonneg (le_max_right (u z) 0)]
      exact mul_le_mul_of_nonneg_right (max_le (le_abs_self _) (norm_nonneg _)) (norm_nonneg _)
  have hIs : Integrable (fun z => (if 0 < u z then 1 else 0) * inner ℝ (F z) (dφ z)) μ := by
    have hm := hUm.1.aemeasurable
    have hmask : AEMeasurable (fun z => if 0 < u z then (1 : ℝ) else 0) μ := by
      have hs : MeasurableSet {z | 0 < hm.mk u z} :=
        measurableSet_lt measurable_const hm.measurable_mk
      refine ((measurable_const (a := (1 : ℝ))).indicator hs).aemeasurable.congr ?_
      filter_upwards [hm.ae_eq_mk] with z hz
      by_cases h : 0 < u z <;> simp [← hz, h]
    apply hi.norm.mono' (hmask.aestronglyMeasurable.mul hi.1)
    filter_upwards with z
    by_cases hz : 0 < u z <;> simp [hz]
  have heq :
      weakIntegrand A (fun z => max (u z) 0) (fun z => if 0 < u z then G z else 0) φ =ᵐ[μ]
        fun z => -(max (u z) 0 * dₜφ z) +
          (if 0 < u z then 1 else 0) * inner ℝ (F z) (dφ z) := by
    filter_upwards [ae_mono hμ (ae_flux_zero p (ν := ν) (Λ := Λ) A)] with z hz
    by_cases hh : 0 < u z <;> simp [weakIntegrand, F, dₜφ, dφ, hh, hz, neg_mul]
  rw [integral_congr_ae heq, integral_add hIt hIs, integral_neg]
  exact hlimit

/-- The reflected deficit is a subsolution with its masked gradient,
on the raw carrier of `eq:weak-harnack`. -/
private theorem deficit_is_weak_subsolution_with_all_exponents {n : ℕ} (hn : 2 ≤ n) {p : Exponent}
    {ν Λ : ℝ} {A : StructureOperator n} [IsPStructure p ν Λ A]
    {D₀ : Set (Space n)} (hD : IsOpen D₀) {s T : ℝ} (hsT : s < T)
    {v : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hv : IsWeakSupersolutionWith p A (spaceTimeCylinder D₀ s T) v G) (b : ℝ) :
    IsWeakSubsolutionWith p A (spaceTimeCylinder D₀ s T) (dr8Deficit b v) (dr8DeficitGradient b v G) := by
  let Q := spaceTimeCylinder D₀ s T
  have hd := dr8_deficit_weak_data p (ν := ν) (Λ := Λ) A hv.1 b
  refine ⟨hd, ?_⟩
  · intro φ hφ0
    simp only [Pi.zero_apply, zero_mul, integral_zero]
    obtain ⟨D, ho, hcD, hDQ, a, e, hsa, hae, heT, hsφ⟩ :=
      Equation.Internal.LocalEnergy.Weak.exists_enclosing_subcylinder hD hsT
        φ.property.2.1.isCompact φ.property.2.2
    let c := (e + T) / 2
    have hec : e < c := by dsimp [c]; linarith
    have hcT : c < T := by dsimp [c]; linarith
    have hinc : closure D ×ˢ Icc a c ⊆ Q := by
      intro z hz
      exact ⟨hDQ hz.1, hsa.trans_le hz.2.1, hz.2.2.trans_lt hcT⟩
    let f := fun z => b - v z
    have hu : IsWeakSubsolutionWith p A Q f (-G) := by
      simpa only [neg_zero] using hv.const_sub (ν := ν) (Λ := Λ) b
    have hE := hu.1.rawEnergy.2.2 D ho hcD a c (hae.trans hec) hinc
    have hsub : spaceTimeCylinder D a c ⊆ Q :=
      (Set.prod_mono subset_closure Ioo_subset_Icc_self).trans hinc
    have h := integral_positive_part_nonpos hn ho (hcD.isBounded.subset subset_closure)
      hae hec (ν := ν) (Λ := Λ) (hu.restrict (ho.prod isOpen_Ioo) hsub) hE
      φ.property.1 φ.property.2.1 hsφ hφ0
    have heq : (fun z => if 0 < f z then (-G) z else 0) = dr8DeficitGradient b v G := by
      funext z
      simp only [f, sub_pos, dr8DeficitGradient, Pi.neg_apply]
    rw [heq] at h
    change (∫ z, weakIntegrand A (dr8Deficit b v) (dr8DeficitGradient b v G) φ.val z
      ∂cylinderMeasure D a e) ≤ 0 at h
    rw [show cylinderMeasure D a e = volume.restrict (spaceTimeCylinder D a e)
      from Measure.prod_restrict D (Ioo a e)] at h
    let ψ : Analysis.smoothTestSubmodule (spaceTimeCylinder D a e) :=
      ⟨φ.val, φ.property.1, φ.property.2.1, hsφ⟩
    exact (integral_weakIntegrand_of_subset (u := dr8Deficit b v) (G := dr8DeficitGradient b v G)
      (A := A) ((Set.prod_mono subset_rfl (Ioo_subset_Ioo_right hec.le)).trans hsub) ψ) ▸ h

open Equation.Internal.LocalEnergy.Weak (cappedEnergyTimeWindow
  cappedEnergyTimeWindow_admissible cappedEnergyTimeWindow_contDiff) in

/-- The scalar distribution inequality in `eq:weak-harnack` gives the
energy comparison at every pair from one full-measure set of times. -/
private theorem exists_energy_endpoints_of_distribution {a c : ℝ} (hac : a < c)
    {E F : ℝ → ℝ} (hE : IntegrableOn E (Ioo a c)) (hF : IntegrableOn F (Ioo a c))
    (hweak : ∀ {θ : ℝ → ℝ}, ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ Ioo a c →
      (∀ r, 0 ≤ θ r) → (∫ r in Ioo a c, F r * θ r) ≤ ∫ r in Ioo a c, E r * deriv θ r) :
    ∃ good : Set ℝ, (∀ᵐ r ∂volume.restrict (Ioo a c), r ∈ good) ∧
      ∀ s t, s ∈ good → t ∈ good → a < s → s < t → t < c →
        E t + (∫ r in Ioo s t, F r) ≤ E s := by
  let P := fun t => ∫ r in a..t, F r
  let W := fun t => E t + P t
  let Z := (Ioo a c).indicator W
  have hFi := (intervalIntegrable_iff_integrableOn_Ioo_of_le hac.le).mpr hF
  have hPc : ContinuousOn P (Icc a c) := by
    simpa only [uIcc_of_le hac.le] using intervalIntegral.continuousOn_primitive_interval' hFi left_mem_uIcc
  have hPi : IntegrableOn P (Ioo a c) := hPc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hWi : IntegrableOn W (Ioo a c) := hE.add hPi
  have hZi : Integrable Z volume := (integrable_indicator_iff measurableSet_Ioo).mpr hWi
  have hgood := Regularity.Internal.LocalEnergy.Degenerate.ae_one_sided_averaged_norm_traces Z
    hZi.locallyIntegrable
  refine ⟨_, ae_restrict_of_ae hgood, ?_⟩
  intro s t hs ht has hst htc
  have hR : Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
      ∫⁻ v in Ioo 0 h, ENNReal.ofReal |W (s+v)-W s|) (𝓝[>] 0) (𝓝 0) := by
    apply hs.1.congr'
    filter_upwards [(eventually_lt_nhds (sub_pos.mpr (hst.trans htc))).filter_mono nhdsWithin_le_nhds] with h hh
    congr 1
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo 0 h) measurableSet_Ioo] with v hv
    have hsv : s + v ∈ Ioo a c := ⟨by linarith [hv.1], by linarith [hv.2]⟩
    rw [show Z (s+v) = W (s+v) from indicator_of_mem hsv _,
      show Z s = W s from indicator_of_mem (show s ∈ Ioo a c from ⟨has, hst.trans htc⟩) _, Real.enorm_eq_ofReal_abs]
  have hL : Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
      ∫⁻ v in Ioo 0 h, ENNReal.ofReal |W (t-v)-W t|) (𝓝[>] 0) (𝓝 0) := by
    apply ht.2.congr'
    filter_upwards [(eventually_lt_nhds (sub_pos.mpr (has.trans hst))).filter_mono nhdsWithin_le_nhds] with h hh
    congr 1
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo 0 h) measurableSet_Ioo] with v hv
    have htv : t - v ∈ Ioo a c := ⟨by linarith [hv.2], by linarith [hv.1]⟩
    rw [show Z (t-v) = W (t-v) from indicator_of_mem htv _,
      show Z t = W t from indicator_of_mem (show t ∈ Ioo a c from ⟨has.trans hst, htc⟩) _, Real.enorm_eq_ofReal_abs]
  have hST : Ioo s t ⊆ Ioo a c := Ioo_subset_Ioo has.le htc.le
  have hmono := Regularity.Internal.LocalEnergy.Degenerate.endpoint_comparison_of_interior_windows
    (E := 0) hst W (hWi.mono_set hST) hR hL ?_
  · have hadd := intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le has.le).mpr
        (hF.mono_set (Ioo_subset_Ioo_right (hst.trans htc).le)))
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hst.le).mpr (hF.mono_set hST))
    have hP : P s + (∫ r in Ioo s t, F r) = P t := by
      change (∫ r in a..s, F r) + (∫ r in Ioo s t, F r) = ∫ r in a..t, F r
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hst.le]
      exact hadd
    dsimp only [W] at hmono
    linarith only [hmono, hP]
  · intro ε hε hfit
    let θ := cappedEnergyTimeWindow s (t-2*ε) ε
    have hθ : ContDiff ℝ ∞ θ := cappedEnergyTimeWindow_contDiff _ _ _
    obtain ⟨_, hcθ, hsθ, hθb⟩ := cappedEnergyTimeWindow_admissible hε
      (show s+ε ≤ t-2*ε by linarith) (show t-2*ε+ε < t by linarith)
    have h := hweak hθ hcθ (hsθ.trans hST) (fun u => (hθb u).1)
    have hp := Regularity.Internal.LocalEnergy.Power.integral_primitive_mul_deriv
      hac hF hθ (hsθ.trans hST)
    have hdθ : MemLp (deriv θ) ⊤ (volume.restrict (Ioo a c)) :=
      (hθ.continuous_deriv (by simp)).memLp_of_hasCompactSupport hcθ.deriv
    have heq : (∫ r in Ioo a c, W r * deriv θ r) =
        (∫ r in Ioo a c, E r * deriv θ r) + (∫ r in Ioo a c, P r * deriv θ r) := by
      simp only [W, add_mul]
      exact integral_add (hE.mul_of_top_left hdθ) (hPi.mul_of_top_left hdθ)
    rw [add_zero, Regularity.Internal.LocalEnergy.Degenerate.integral_time_derivative_localization
      W θ hsθ (hsθ.trans hST), heq, hp]
    linarith only [h]

open Equation.Internal.LocalEnergy.Weak.Trace (productTest tsupport_productTest
  hasCompactSupport_productTest) in

open FunctionSpaces.Internal.LocalEnergy.Spatial in
/-- The bounded quadratic test for `eq:weak-harnack` integrated against a
temporal test, with the actual same-gradient coefficient flux. -/
private theorem exists_good_bounded_square_energy {n : ℕ} (hn : 2 ≤ n) {p : Exponent}
    {D : Set (Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {a c : ℝ} (hac : a < c) {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    {ν Λ : ℝ} {A : StructureOperator n} [IsPStructure p ν Λ A]
    (hu : IsWeakSubsolutionWith p A (spaceTimeCylinder D a c) u G)
    (hE : HasEnergyOn p D a c u G)
    {M : ℝ} (hM : 0 ≤ M) (hB : ∀ᵐ z ∂cylinderMeasure D a c, 0 ≤ u z ∧ u z ≤ M)
    (q : Space n → ℝ) (hq : ContDiff ℝ 1 q) (hcq : HasCompactSupport q)
    (hsq : tsupport q ⊆ D) (hq0 : ∀ x, 0 ≤ q x) :
    ∃ good : Set ℝ, (∀ᵐ t ∂volume.restrict (Ioo a c), t ∈ good) ∧
      ∀ s t, s ∈ good → t ∈ good → a < s → s < t → t < c →
      MemLp (fun x => u (x,s)) 2 (volume.restrict D) ∧
      MemLp (fun x => u (x,t)) 2 (volume.restrict D) ∧
      (∫ x in D, (1/2 : ℝ) * q x * (u (x,t))^2) +
        (∫ z, inner ℝ (A z (G z)) (q z.1 • G z + u z • smoothSpatialGradient q z.1)
          ∂cylinderMeasure D s t) ≤
      ∫ x in D, (1/2 : ℝ) * q x * (u (x,s))^2 := by
  let μx := spatialMeasure D
  let μt := volume.restrict (Ioo a c)
  let μ := cylinderMeasure D a c
  let E := fun z : Space n × ℝ => (1/2 : ℝ) * q z.1 * (u z)^2
  let F := fun z : Space n × ℝ =>
    inner ℝ (A z (G z)) (q z.1 • G z + u z • smoothSpatialGradient q z.1)
  let E₁ := fun t => ∫ x, E (x,t) ∂μx
  let F₁ := fun t => ∫ x, F (x,t) ∂μx
  let : IsFiniteMeasure μx := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure μt := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (μx.prod μt))
  have hu2 : MemLp u 2 μ := MemLp.of_bound hE.value_memLp.1 M
    (hB.mono fun z hz => by simpa only [Real.norm_of_nonneg hz.1] using hz.2)
  have hqtop : MemLp (fun z : Space n × ℝ => q z.1) ⊤ μ :=
    (hq.continuous.memLp_of_hasCompactSupport hcq : MemLp q ⊤ μx).comp_fst μt
  have hEi : Integrable E μ := by
    have hs : Integrable (fun z => u z * u z) μ := hu2.integrable_mul hu2
    exact ((hs.mul_of_top_left hqtop).const_mul (1/2)).congr
      (Eventually.of_forall fun z => by simp only [E, Pi.mul_apply]; ring)
  have hdqtop : MemLp (fun z : Space n × ℝ => smoothSpatialGradient q z.1) ⊤ μ :=
    ((continuous_spatialGradient hq).memLp_of_hasCompactSupport (hasCompactSupport_spatialGradient hcq)
      : MemLp (smoothSpatialGradient q) ⊤ μx).comp_fst μt
  have hFi : Integrable F μ := Analysis.Internal.integrable_dual_inner p
    (Propagation.dr8_memLp_flux_on_cylinder p (ν := ν) (Λ := Λ) A hE.gradient_memLp)
    ((hE.gradient_memLp.smul hqtop).add (MemLp.smul (p := p.q) (q := ⊤) (r := p.q)
      hdqtop hE.value_memLp))
  have hw {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hcθ : HasCompactSupport θ)
      (hsθ : tsupport θ ⊆ Ioo a c) (hθ0 : ∀ r, 0 ≤ θ r) :
      (∫ r in Ioo a c, F₁ r * θ r) ≤ ∫ r in Ioo a c, E₁ r * deriv θ r := by
    have hθe : ∃ e ∈ Ioo a c, tsupport θ ⊆ Ioo a e := by
      by_cases h : (tsupport θ).Nonempty
      · obtain ⟨b, hb', hbmax⟩ := hcθ.isCompact.exists_isGreatest h
        have hbc := hsθ hb'
        refine ⟨(b+c)/2, ⟨by linarith [hbc.1, hbc.2], by linarith [hbc.2]⟩, ?_⟩
        intro r hr
        exact ⟨(hsθ hr).1, by linarith [hbmax hr, hbc.2]⟩
      · exact ⟨(a+c)/2, ⟨by linarith, by linarith⟩, by rw [Set.not_nonempty_iff_eq_empty.mp h]; exact empty_subset _⟩
    obtain ⟨e, he, hsθe⟩ := hθe
    let φ := productTest q θ
    have hθ₁ : ContDiff ℝ 1 θ := hθ.of_le (by simp)
    have hφ : ContDiff ℝ 1 φ := (hq.comp contDiff_fst).mul (hθ₁.comp contDiff_snd)
    have hcφ : HasCompactSupport φ := hasCompactSupport_productTest hcq hcθ
    have hsφ : tsupport φ ⊆ spaceTimeCylinder D a e :=
      tsupport_productTest.trans (Set.prod_mono hsq hsθe)
    have hsign := Internal.dr8_quadratic_sub_nonpos (ν := ν) (Λ := Λ) hn ho hb le_rfl he.1 he.2
      hu hE hM hB hφ hcφ hsφ (fun z => mul_nonneg (hq0 z.1) (hθ0 z.2))
    have htd (z : Space n × ℝ) : testTimeDerivative φ z = q z.1 * deriv θ z.2 := by
      have h := (hφ.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt z.2
        ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))
      change HasDerivAt (fun t => q z.1 * θ t) _ _ at h
      exact h.unique (((hθ₁.differentiable (by simp) z.2).hasDerivAt).const_mul _)
    have hsd (z : Space n × ℝ) : testSpatialGradient φ z =
        θ z.2 • smoothSpatialGradient q z.1 := by
      apply PiLp.ext
      intro i
      rw [PiLp.smul_apply, smul_eq_mul]
      change fderiv ℝ φ z (FunctionSpaces.Internal.basisVec i, 0) =
        θ z.2 * fderiv ℝ q z.1 (FunctionSpaces.Internal.basisVec i)
      rw [← Equation.Internal.LocalEnergy.Weak.Renormalized.fderiv_spatial_section
        (hφ.differentiable (by simp)) z.1 z.2]
      rw [show (fun x => φ (x,z.2)) = fun x => θ z.2 * q x from
        funext fun x => mul_comm (q x) (θ z.2)]
      rw [((hq.differentiable (by simp) z.1).hasFDerivAt.const_mul _).fderiv]
      rfl
    have hTeq : (fun z => (u z)^2/2 * testTimeDerivative φ z) = fun z => E z * deriv θ z.2 := by
      funext z
      rw [htd]
      dsimp only [E]
      ring
    have hFeq : (fun z => inner ℝ (A z (G z)) (φ z • G z + u z • testSpatialGradient φ z)) =
        fun z => F z * θ z.2 := by
      funext z
      rw [hsd]
      have heq : φ z • G z + u z • (θ z.2 • smoothSpatialGradient q z.1) =
          θ z.2 • (q z.1 • G z + u z • smoothSpatialGradient q z.1) := by
        dsimp only [φ, productTest]
        simp only [smul_add, smul_smul, mul_comm]
      rw [heq, real_inner_smul_right, mul_comm]
    rw [hTeq, hFeq] at hsign
    have hθm : MemLp (fun z : Space n × ℝ => θ z.2) ⊤ μ :=
      (hθ.continuous.memLp_of_hasCompactSupport hcθ : MemLp θ ⊤ μt).comp_snd μx
    have hdθm : MemLp (fun z : Space n × ℝ => deriv θ z.2) ⊤ μ :=
      ((hθ.continuous_deriv (by simp)).memLp_of_hasCompactSupport hcθ.deriv :
        MemLp (deriv θ) ⊤ μt).comp_snd μx
    have hθi : Integrable (fun z => F z * θ z.2) (μx.prod μt) := hFi.mul_of_top_left hθm
    have hdθi : Integrable (fun z => E z * deriv θ z.2) (μx.prod μt) := hEi.mul_of_top_left hdθm
    have hl (g : Space n × ℝ → ℝ) (ψ : ℝ → ℝ) (hψ : Function.support ψ ⊆ Ioo a e) :
        (∫ z, g z * ψ z.2 ∂cylinderMeasure D a e) = ∫ z, g z * ψ z.2 ∂μ := by
      have heq : cylinderMeasure D a e = μ.restrict (univ ×ˢ Ioo a e) := by
        change μx.prod (volume.restrict (Ioo a e)) = (μx.prod μt).restrict (univ ×ˢ Ioo a e)
        rw [← Measure.prod_restrict, Measure.restrict_univ, Measure.restrict_restrict measurableSet_Ioo,
          inter_eq_left.mpr (Ioo_subset_Ioo_right he.2.le)]
      rw [heq]
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      rw [Function.notMem_support.mp (fun h => hz ⟨mem_univ _, hψ h⟩), mul_zero]
    rw [hl E (deriv θ) ((subset_tsupport _).trans (tsupport_deriv_subset.trans hsθe)),
      hl F θ ((subset_tsupport _).trans hsθe)] at hsign
    change -(∫ z, E z * deriv θ z.2 ∂μx.prod μt) +
      (∫ z, F z * θ z.2 ∂μx.prod μt) ≤ 0 at hsign
    rw [integral_prod_symm _ hdθi, integral_prod_symm _ hθi] at hsign
    simp_rw [integral_mul_const] at hsign
    exact le_of_sub_nonpos (by simpa only [sub_eq_add_neg, add_comm] using hsign)
  obtain ⟨good, hgood, hbound⟩ := exists_energy_endpoints_of_distribution hac
    hEi.integral_prod_right hFi.integral_prod_right hw
  refine ⟨{t | t ∈ good ∧ MemLp (fun x => u (x,t)) 2 μx}, ?_, ?_⟩
  · let two : Exponent := ⟨2, by norm_num⟩
    have htwo : two.q = 2 := by norm_num [two, Exponent.q]
    have hsub : MemLp u two.q (μx.prod μt) := by
      rw [htwo]
      exact hu2
    simpa only [mem_ofPred_eq, htwo] using hgood.and (Analysis.Internal.ae_memLp_sections two hsub)
  · intro s t hs ht has hst htc
    refine ⟨hs.2, ht.2, ?_⟩
    have hsub : cylinderMeasure D s t ≤ μ :=
      Measure.prod_mono le_rfl (Measure.restrict_mono (Ioo_subset_Ioo has.le htc.le) le_rfl)
    change E₁ t + (∫ z, F z ∂μx.prod (volume.restrict (Ioo s t))) ≤ E₁ s
    rw [integral_prod_symm _ (hFi.mono_measure hsub)]
    exact hbound s t hs.1 ht.1 has hst htc

open FunctionSpaces.Internal.LocalEnergy.Spatial in
/-- Young absorption in the interior square estimate of `lem:persistence`,
with the coercivity and growth constants fixed before the coefficient field. -/
private theorem exists_bounded_weighted_energy_absorption (p : Exponent) {ν Λ : ℝ}
    (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (A : StructureOperator n) [IsPStructure p ν Λ A]
      {D : Set (Space n)} {a t : ℝ} {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
      {η : Space n → ℝ}, (hη : ContDiff ℝ ∞ η) → HasCompactSupport η →
      (∀ x, 0 ≤ η x ∧ η x ≤ 1) → MemLp u p.q (cylinderMeasure D a t) →
      MemLp G p.q (cylinderMeasure D a t) →
      ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y →
      X/2 + (∫ z, inner ℝ (A z (G z)) (η z.1 ^ p.val • G z +
        u z • ((p.val * η z.1 ^ (p.val - 1)) • smoothSpatialGradient η z.1))
        ∂cylinderMeasure D a t) ≤ Y/2 →
      ENNReal.ofReal X + dr8WeightedGradientMoment p D a t η G ≤
        ENNReal.ofReal C * (ENNReal.ofReal Y + dr8CutoffError p D a t ⟨η, hη⟩ u) := by
  obtain ⟨C₀, hC₀, hYoung⟩ := dr8_exists_structural_cutoff_young_constant p hν hΛ
  let L := max 1 ν⁻¹
  let C := L * max 1 (2 * C₀)
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  have hC : 0 < C := mul_pos hL (zero_lt_one.trans_le (le_max_left _ _))
  refine ⟨C, hC, ?_⟩
  intro n A _ D a t u G η hη hcη hη01 hu hG X Y hX hY henergy
  let μ := cylinderMeasure D a t
  let q := fun x => η x ^ p.val
  let F := fun z => A z (G z)
  let dη := smoothSpatialGradient η
  let g := fun z : Space n × ℝ => q z.1 * ‖G z‖ ^ p.val
  let e := fun z : Space n × ℝ => ‖u z‖ ^ p.val * ‖dη z.1‖ ^ p.val
  let B := fun z : Space n × ℝ => q z.1 • G z + u z • smoothSpatialGradient q z.1
  obtain ⟨hq, hcq, _, hdq⟩ := dr8_cutoff_rpow p.one_lt.le hη hcη
  let : IsFiniteMeasure (volume.restrict (Ioo a t)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hqtop : MemLp (fun z : Space n × ℝ => q z.1) ⊤ μ :=
    (hq.continuous.memLp_of_hasCompactSupport hcq : MemLp q ⊤ (volume.restrict D)).comp_fst _
  have htop : MemLp (fun z : Space n × ℝ => smoothSpatialGradient q z.1) ⊤ μ :=
    ((continuous_spatialGradient hq).memLp_of_hasCompactSupport (hasCompactSupport_spatialGradient hcq)
      : MemLp (smoothSpatialGradient q) ⊤ (volume.restrict D)).comp_fst _
  have hF : MemLp F p.dual.q μ := memLp_flux p (ν := ν) (Λ := Λ) A
    (by rw [show μ = volume.restrict (spaceTimeCylinder D a t)
      from Measure.prod_restrict D (Ioo a t)]; exact Measure.restrict_le_self) hG
  have hBi : MemLp B p.q μ :=
    (hG.smul hqtop).add (MemLp.smul (p := p.q) (q := ⊤) (r := p.q) htop hu)
  have hpair := Analysis.Internal.integrable_dual_inner p hF hBi
  have hg0 : ∀ z, 0 ≤ g z := fun z => mul_nonneg (Real.rpow_nonneg (hη01 z.1).1 _) (by positivity)
  have he0 : ∀ z, 0 ≤ e z := fun _ => by dsimp [e]; positivity
  have hiG : Integrable (fun z => ‖G z‖ ^ p.val) μ := by
    simpa [p.q_toReal, ENNReal.div_self p.q_ne_zero ENNReal.ofReal_ne_top,
      memLp_one_iff_integrable] using hG.norm_rpow p.q_ne_zero ENNReal.ofReal_ne_top
  have hiU : Integrable (fun z => ‖u z‖ ^ p.val) μ := by
    simpa [p.q_toReal, ENNReal.div_self p.q_ne_zero ENNReal.ofReal_ne_top,
      memLp_one_iff_integrable] using hu.norm_rpow p.q_ne_zero ENNReal.ofReal_ne_top
  have hgi : Integrable g μ := hiG.mul_of_top_right hqtop
  have hdηc := continuous_spatialGradient (hη.of_le (by simp))
  have hdηk := hasCompactSupport_spatialGradient hcη
  have hdηtop : MemLp (fun z : Space n × ℝ => ‖dη z.1‖ ^ p.val) ⊤ μ := by
    have hc : Continuous (fun x => ‖dη x‖ ^ p.val) :=
      (Real.continuous_rpow_const p.pos.le).comp hdηc.norm
    have hk : HasCompactSupport (fun x => ‖dη x‖ ^ p.val) := by
      apply hdηk.mono
      intro x hx
      by_contra h
      exact (Function.mem_support.mp hx) (by rw [show dη x = 0 from Function.notMem_support.mp h, norm_zero,
        Real.zero_rpow p.pos.ne'])
    exact (hc.memLp_of_hasCompactSupport hk : MemLp _ ⊤ (volume.restrict D)).comp_fst _
  have hei : Integrable e μ := hiU.mul_of_top_left hdηtop
  have hstruct : ∀ᵐ z ∂μ, ∀ ξ : HilbertVec n,
      ν * ‖ξ‖ ^ p.val ≤ inner ℝ (A z ξ) ξ ∧ ‖A z ξ‖ ≤ Λ * ‖ξ‖ ^ (p.val - 1) := by
    have hμ : μ ≤ volume := by
      rw [show μ = volume.restrict (spaceTimeCylinder D a t)
        from Measure.prod_restrict D (Ioo a t)]
      exact Measure.restrict_le_self
    filter_upwards [ae_mono hμ (IsPStructure.coercive (p := p) (ν := ν) (Λ := Λ) (𝒜 := A)),
      ae_mono hμ (IsPStructure.growth (p := p) (ν := ν) (Λ := Λ) (𝒜 := A))] with z hz hz' ξ
    exact ⟨hz ξ, hz' ξ⟩
  have hpoint : ∀ᵐ z ∂μ, (ν / 2) * g z - C₀ * e z ≤ inner ℝ (F z) (B z) := by
    filter_upwards [hstruct] with z hz
    have hmain := mul_le_mul_of_nonneg_left (hz (G z)).1
      (Real.rpow_nonneg (hη01 z.1).1 p.val)
    have herror := hYoung (F z) (G z) (dη z.1) (u z) (η z.1) (hη01 z.1).1 (hz (G z)).2
    have habs := (neg_abs_le ((p.val * η z.1 ^ (p.val - 1) * u z) * inner ℝ (F z) (dη z.1)))
    dsimp only [B, g, e, q, dη]
    rw [inner_add_right, inner_smul_right, hdq, smul_smul, inner_smul_right]
    simp only [Real.norm_eq_abs] at herror ⊢
    rw [mul_comm (u z) (p.val * η z.1 ^ (p.val - 1))]
    nlinarith only [hmain, herror, habs]
  have hpairLower := integral_mono_ae ((hgi.const_mul (ν / 2)).sub (hei.const_mul C₀))
    hpair hpoint
  have hsplit := integral_sub (hgi.const_mul (ν / 2)) (hei.const_mul C₀)
  change (∫ z, (ν / 2) * g z - C₀ * e z ∂μ) ≤ _ at hpairLower
  rw [hsplit, integral_const_mul, integral_const_mul] at hpairLower
  simp_rw [← hdq] at henergy
  have henergy' : X + ν * (∫ z, g z ∂μ) ≤ Y + 2 * C₀ * (∫ z, e z ∂μ) := by
    linarith only [henergy, hpairLower]
  have hG0 := integral_nonneg (f := g) hg0 (μ := μ)
  have hE0 := integral_nonneg (f := e) he0 (μ := μ)
  have hνL : 1 ≤ L * ν := by
    calc
      1 = ν⁻¹ * ν := (inv_mul_cancel₀ hν.ne').symm
      _ ≤ L * ν := mul_le_mul_of_nonneg_right (le_max_right _ _) hν.le
  have hscaled : X + (∫ z, g z ∂μ) ≤ C * (Y + (∫ z, e z ∂μ)) := by
    calc
      _ ≤ L * (X + ν * (∫ z, g z ∂μ)) := by
        rw [mul_add, ← mul_assoc]
        exact add_le_add (le_mul_of_one_le_left hX (le_max_left _ _))
          (le_mul_of_one_le_left hG0 hνL)
      _ ≤ L * (Y + 2 * C₀ * (∫ z, e z ∂μ)) := mul_le_mul_of_nonneg_left henergy' hL.le
      _ ≤ L * (max 1 (2 * C₀) * Y + max 1 (2 * C₀) * (∫ z, e z ∂μ)) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (le_mul_of_one_le_left hY (le_max_left _ _))
            (mul_le_mul_of_nonneg_right (le_max_right _ _) hE0)) hL.le
      _ = _ := by dsimp only [C]; ring
  have hμ : μ = volume.restrict (spaceTimeCylinder D a t) := Measure.prod_restrict D (Ioo a t)
  have hgm : dr8WeightedGradientMoment p D a t η G = ENNReal.ofReal (∫ z, g z ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hgi (Eventually.of_forall hg0)]
    unfold dr8WeightedGradientMoment
    rw [← hμ]
    apply lintegral_congr
    intro z
    change _ = ENNReal.ofReal (η z.1 ^ p.val * ‖G z‖ ^ p.val)
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (hη01 z.1).1 _),
      ← ENNReal.ofReal_rpow_of_nonneg (hη01 z.1).1 p.pos.le, Real.enorm_eq_ofReal (hη01 z.1).1,
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) p.pos.le, ofReal_norm]
  have hem : dr8CutoffError p D a t ⟨η, hη⟩ u = ENNReal.ofReal (∫ z, e z ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hei (Eventually.of_forall he0)]
    unfold dr8CutoffError
    rw [← hμ]
    apply lintegral_congr
    intro z
    change ‖u z‖ₑ ^ p.val * ‖dη z.1‖ₑ ^ p.val =
      ENNReal.ofReal (‖u z‖ ^ p.val * ‖dη z.1‖ ^ p.val)
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _),
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) p.pos.le,
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) p.pos.le, ofReal_norm, ofReal_norm]
  rw [hgm, hem, ← ENNReal.ofReal_add hX hG0, ← ENNReal.ofReal_add hY hE0,
    ← ENNReal.ofReal_mul hC.le]
  exact ENNReal.ofReal_le_ofReal hscaled

/-- The buffered cutoff estimate for `lem:persistence`, with one common
full-measure set for the lower and upper endpoints. -/
private theorem exists_bounded_interior_energy_at (n : ℕ) (hn : 2 ≤ n) (p : Exponent)
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : StructureOperator n) [IsPStructure p ν Λ A],
      ∀ (D : Set (Space n)) (a c : ℝ) (u : Space n × ℝ → ℝ)
        (G : Space n × ℝ → HilbertVec n) (η : Space n → ℝ) (M : ℝ),
        IsOpen D → Bornology.IsBounded D → a < c →
        IsWeakSubsolutionWith p A (spaceTimeCylinder D a c) u G →
        Equation.LocalEnergy.Weak.HasEnergyOn p D a c u G →
        (∀ᵐ z ∂volume.restrict (spaceTimeCylinder D a c), 0 ≤ u z ∧ u z ≤ M) →
        (hη : ContDiff ℝ ∞ η) → HasCompactSupport η → tsupport η ⊆ D → (∀ x, 0 ≤ η x ∧ η x ≤ 1) →
        ∃ good : Set ℝ, (∀ᵐ t ∂volume.restrict (Ioo a c), t ∈ good) ∧
          ∀ a' t, a' ∈ good → t ∈ good → a < a' → a' < t → t < c →
            dr8WeightedSliceMoment p D η u t + dr8WeightedGradientMoment p D a' t η G ≤
              ENNReal.ofReal C * (dr8WeightedSliceMoment p D η u a' + dr8CutoffError p D a' t ⟨η, hη⟩ u) := by
  obtain ⟨C, hC, hAbsorb⟩ := exists_bounded_weighted_energy_absorption p hν hΛ
  refine ⟨C, hC, ?_⟩
  intro A _ D a c u G η M ho hb hac hu hE hB hη hcη hsη hη01
  let q := fun x => η x ^ p.val
  obtain ⟨hq, hcq, hqs, hdq⟩ := dr8_cutoff_rpow p.one_lt.le hη hcη
  have hq0 (x : Space n) : 0 ≤ q x := Real.rpow_nonneg (hη01 x).1 _
  have hq1 (x : Space n) : q x ≤ 1 := Real.rpow_le_one (hη01 x).1 (hη01 x).2 p.pos.le
  have hB' : ∀ᵐ z ∂cylinderMeasure D a c, 0 ≤ u z ∧ u z ≤ M := by
    rw [show cylinderMeasure D a c = volume.restrict (spaceTimeCylinder D a c)
      from Measure.prod_restrict D (Ioo a c)]
    exact hB
  obtain ⟨good, hgood, hest⟩ :=
    exists_good_bounded_square_energy hn ho hb hac (ν := ν) (Λ := Λ) hu hE (le_max_right M 0)
      (hB'.mono fun _ hz => ⟨hz.1, hz.2.trans (le_max_left M 0)⟩) q hq hcq
      (hqs.trans hsη) hq0
  refine ⟨good, hgood, ?_⟩
  intro a' t ha' ht' ha hat ht
  obtain ⟨ha2, ht2, hab⟩ := hest a' t ha' ht' ha hat ht
  let X (t : ℝ) := ∫ x in D, q x * (u (x,t))^2
  have hX0 (t : ℝ) : 0 ≤ X t := integral_nonneg fun x => mul_nonneg (hq0 x) (sq_nonneg _)
  have heq (b : ℝ) (hb : MemLp (fun x => u (x,b)) 2 (volume.restrict D)) :
      dr8WeightedSliceMoment p D η u b = ENNReal.ofReal (X b) := by
    have hi : Integrable (fun x => q x * (u (x,b))^2) (volume.restrict D) := by
      have hi := FunctionSpaces.Internal.LocalEnergy.integrable_weighted_square q hq.continuous.measurable
        hq0 hq1 (hb.toLp _)
      apply hi.congr
      filter_upwards [hb.coeFn_toLp] with x hx
      rw [hx]
    dsimp only [X]
    rw [ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall fun x => mul_nonneg (hq0 x) (sq_nonneg _))]
    apply lintegral_congr
    intro x
    have hsquare : ‖u (x,b)‖ₑ ^ (2 : ℝ) = ENNReal.ofReal ((u (x,b))^2) := by
      rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
        Real.rpow_two, sq_abs]
    rw [hsquare, ENNReal.ofReal_mul (hq0 x), Real.enorm_eq_ofReal (hη01 x).1,
      ← ENNReal.ofReal_rpow_of_nonneg (hη01 x).1 p.pos.le, mul_comm]

  rw [heq a' ha2, heq t ht2]
  have hμ : cylinderMeasure D a' t ≤ cylinderMeasure D a c :=
    Measure.prod_mono le_rfl (Measure.restrict_mono (Ioo_subset_Ioo ha.le ht.le) le_rfl)
  apply hAbsorb A hη hcη hη01 (hE.value_memLp.mono_measure hμ)
    (hE.gradient_memLp.mono_measure hμ) (X t) (X a') (hX0 _) (hX0 _)
  have hHalf (b : ℝ) : (∫ x in D, (1/2 : ℝ) * q x * (u (x,b))^2) = X b / 2 := by
    simp_rw [mul_assoc]
    rw [integral_const_mul]
    change (1/2 : ℝ) * X b = X b / 2
    ring
  rw [hHalf, hHalf] at hab
  dsimp only [q] at hab
  simp_rw [hdq] at hab
  exact hab

/-- Structural energy on one common set of admissible slices for the
lower deficit in `eq:weak-harnack`. The two terms use the actual cutoff
and the same masked gradient as the weak sign. -/
private theorem Internal.dr8_exists_deficit_energy (n : ℕ) (hn : 2 ≤ n) (p : Exponent)
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
      (D : Set (Space n)) (s t k M : ℝ) (u : Space n × ℝ → ℝ)
      (G : Space n × ℝ → HilbertVec n) (η : Space n → ℝ),
      IsOpen D → Bornology.IsBounded D → s < t →
      IsWeakSupersolutionWith p A (spaceTimeCylinder D s t) u G →
      HasEnergyOn p D s t u G →
      (∀ᵐ z ∂volume.restrict (spaceTimeCylinder D s t), k - M ≤ u z) →
      (hη : ContDiff ℝ ∞ η) → HasCompactSupport η → tsupport η ⊆ D →
      (∀ x, 0 ≤ η x ∧ η x ≤ 1) → 0 ≤ M →
      ∃ good : Set ℝ, (∀ᵐ t' ∂volume.restrict (Ioo s t), t' ∈ good) ∧
        ∀ a' t', a' ∈ good → t' ∈ good → s < a' → a' < t' → t' < t →
          dr8WeightedSliceMoment p D η (dr8Deficit k u) t' +
            dr8WeightedGradientMoment p D a' t' η (dr8DeficitGradient k u G) ≤
          ENNReal.ofReal C * (dr8WeightedSliceMoment p D η (dr8Deficit k u) a' +
            dr8CutoffError p D a' t' ⟨η, hη⟩ (dr8Deficit k u)) := by
  obtain ⟨C, hC, hEnergy⟩ := exists_bounded_interior_energy_at n hn p hν hΛ
  refine ⟨C, hC, ?_⟩
  intro A _ D s t k M u G η hD hb hst hu hE hfloor hη hcη hsη hηb hM
  have hw := deficit_is_weak_subsolution_with_all_exponents hn (ν := ν) (Λ := Λ) hD hst hu k
  have hwBounds : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D s t),
      0 ≤ dr8Deficit k u z ∧ dr8Deficit k u z ≤ M := by
    filter_upwards [hfloor] with z hz
    exact ⟨le_max_right _ _, max_le (by linarith) hM⟩
  have hDef := HasEnergyOn.Internal.neg_value_gradient
    (HasEnergyOn.Internal.min_const hD hb hE k)
  have he := HasEnergyOn.Internal.add_const_bounded hb hDef k
  have hval : (fun z => (-(fun y => min (u y) k)) z + k) = dr8Deficit k u := by
    funext z
    dsimp [dr8Deficit]
    rcases le_total (u z) k with h | h
    · rw [min_eq_left h, max_eq_left (sub_nonneg.mpr h)]
      ring
    · rw [min_eq_right h, max_eq_right (sub_nonpos.mpr h)]
      ring
  have hgrad : (fun z => -(if u z < k then G z else 0)) = dr8DeficitGradient k u G := by
    funext z
    by_cases h : u z < k <;> simp [dr8DeficitGradient, h]
  simp only [Pi.neg_apply] at hval
  rw [hval, hgrad] at he
  exact hEnergy A D s t _ _ η M hD hb hst hw he
    hwBounds hη hcη hsη hηb

/-- Past time collar for the structural lower-truncation estimate of
`eq:weak-harnack`. Averaging over the admissible bottom times allows the
same spatial cutoff to be used on the entire later open window. -/
private theorem Internal.dr8_exists_deficit_energy_after (n : ℕ) (hn : 2 ≤ n) (p : Exponent)
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
      (D : Set (Space n)) (s c t k M : ℝ) (u : Space n × ℝ → ℝ)
      (G : Space n × ℝ → HilbertVec n) (η : Space n → ℝ),
      IsOpen D → Bornology.IsBounded D → s < c → c < t →
      IsWeakSupersolutionWith p A (spaceTimeCylinder D s t) u G →
      HasEnergyOn p D s t u G →
      (∀ᵐ z ∂volume.restrict (spaceTimeCylinder D s t), k - M ≤ u z) →
      (hη : ContDiff ℝ ∞ η) → HasCompactSupport η → tsupport η ⊆ D →
      (∀ x, 0 ≤ η x ∧ η x ≤ 1) → 0 ≤ M →
      essSup (dr8WeightedSliceMoment p D η (dr8Deficit k u)) (volume.restrict (Ioo c t)) +
        dr8WeightedGradientMoment p D c t η (dr8DeficitGradient k u G) ≤
        ENNReal.ofReal C *
          ((ENNReal.ofReal (c-s))⁻¹ *
            (∫⁻ a in Ioo s c, dr8WeightedSliceMoment p D η (dr8Deficit k u) a) +
            dr8CutoffError p D s t ⟨η, hη⟩ (dr8Deficit k u)) := by
  obtain ⟨C, hC, hEnergy⟩ := Internal.dr8_exists_deficit_energy n hn p hν hΛ
  refine ⟨2*C, mul_pos (by norm_num) hC, ?_⟩
  intro A _ D s c t k M u G η hD hb hsc hct hu hE hfloor hη hcη hsη hη01 hM
  obtain ⟨good, hg, hineq⟩ := hEnergy A D s t k M u G η hD hb
    (hsc.trans hct) hu hE hfloor hη hcη hsη hη01 hM
  let m := dr8WeightedSliceMoment p D η (dr8Deficit k u)
  let W := dr8CutoffError p D s t ⟨η, hη⟩ (dr8Deficit k u)
  let H := ENNReal.ofReal (c-s)
  let b := H⁻¹ * (∫⁻ a in Ioo s c, m a) + W
  let L := ENNReal.ofReal C * b
  let g := fun z : Space n × ℝ => ‖η z.1‖ₑ ^ p.val * ‖dr8DeficitGradient k u G z‖ₑ ^ p.val
  let μx := spatialMeasure D
  let μa := volume.restrict (Ioo s c)
  have hH₁ : H ≠ 0 := (ENNReal.ofReal_pos.mpr (sub_pos.mpr hsc)).ne'
  have hH₂ : H ≠ ⊤ := ENNReal.ofReal_ne_top
  have hμa : μa univ = H := by simp only [μa, Measure.restrict_apply_univ, Real.volume_Ioo, H]
  have hm : AEMeasurable m μa := by
    have huM := hE.value_memLp.1.mono_measure
      (show μx.prod μa ≤ cylinderMeasure D s t from
        Measure.prod_mono le_rfl (Measure.restrict_mono (Ioo_subset_Ioo_right hct.le) le_rfl))
    have hw : AEStronglyMeasurable (dr8Deficit k u) (μx.prod μa) :=
      ((continuous_const.sub continuous_id).max continuous_const :
        Continuous (fun x : ℝ => max (k-x) 0)).comp_aestronglyMeasurable huM
    have hm' : AEMeasurable
        (fun z : Space n × ℝ => ‖dr8Deficit k u z‖ₑ ^ (2 : ℝ) * ‖η z.1‖ₑ ^ p.val)
        (μx.prod μa) := (hw.enorm.pow_const _).mul
          ((hη.continuous.comp continuous_fst).aestronglyMeasurable.enorm.pow_const _)
    exact hm'.lintegral_prod_left'
  have hg₁ := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hct.le) hg
  have hg₂ := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left hsc.le) hg
  have hlocal (τ : ℝ) (hτ : τ ∈ Ioo c t) (hτg : τ ∈ good) :
      m τ + (∫⁻ z in spaceTimeCylinder D c τ, g z) ≤ L := by
    let x := m τ + ∫⁻ z in spaceTimeCylinder D c τ, g z
    have hright : ∀ᵐ a ∂μa, x ≤ ENNReal.ofReal C * (m a + W) := by
      filter_upwards [hg₁, ae_restrict_mem (μ := volume) (s := Ioo s c) measurableSet_Ioo]
        with a ha ha'
      have h := hineq a τ ha hτg ha'.1 (ha'.2.trans hτ.1) hτ.2
      have h₁ : dr8WeightedGradientMoment p D c τ η (dr8DeficitGradient k u G) ≤
          dr8WeightedGradientMoment p D a τ η (dr8DeficitGradient k u G) :=
        lintegral_mono_set (Set.prod_mono subset_rfl (Ioo_subset_Ioo_left ha'.2.le))
      have h₂ : dr8CutoffError p D a τ ⟨η, hη⟩ (dr8Deficit k u) ≤ W :=
        lintegral_mono_set (Set.prod_mono subset_rfl (Ioo_subset_Ioo ha'.1.le hτ.2.le))
      exact (add_le_add_right h₁ _).trans (h.trans (mul_le_mul' le_rfl (add_le_add_right h₂ _)))
    have hh := lintegral_mono_ae hright
    have hm' : AEMeasurable (fun a => m a + W) μa := hm.add aemeasurable_const
    rw [lintegral_const, hμa, lintegral_const_mul'' _ hm',
      lintegral_add_left' hm, lintegral_const, hμa] at hh
    calc
      x = H⁻¹ * (x * H) := by rw [mul_comm x H, ← mul_assoc, ENNReal.inv_mul_cancel hH₁ hH₂, one_mul]
      _ ≤ H⁻¹ * (ENNReal.ofReal C * ((∫⁻ a in Ioo s c, m a) + W * H)) :=
        mul_le_mul' le_rfl hh
      _ = L := by
        dsimp only [L, b, μa] at *
        rw [mul_left_comm, mul_add, mul_comm W H, ← mul_assoc,
          ENNReal.inv_mul_cancel hH₁ hH₂, one_mul]
  have hs : essSup m (volume.restrict (Ioo c t)) ≤ L := by
    apply essSup_le_of_ae_le L
    filter_upwards [hg₂, ae_restrict_mem (μ := volume) (s := Ioo c t) measurableSet_Ioo]
      with τ hτg hτ
    exact le_self_add.trans (hlocal τ hτ hτg)
  have hprefix (d : ℝ) (hd : d < t) : (∫⁻ z in spaceTimeCylinder D c d, g z) ≤ L := by
    have hpos : volume (Ioo (max c d) t) ≠ 0 := by
      rw [Real.volume_Ioo]
      exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr (max_lt hct hd))).ne'
    have hgood := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left (le_max_left c d)) hg₂
    let : NeBot (ae (volume.restrict (Ioo (max c d) t))) :=
      ae_neBot.2 (by simpa [Measure.restrict_eq_zero] using hpos)
    obtain ⟨τ, hτg, hτ⟩ :=
      (hgood.and (ae_restrict_mem (μ := volume) (s := Ioo (max c d) t) measurableSet_Ioo)).exists
    exact (lintegral_mono_set (Set.prod_mono subset_rfl
      (Ioo_subset_Ioo_right ((le_max_right c d).trans hτ.1.le)))).trans
        (le_add_self.trans (hlocal τ ⟨(le_max_left c d).trans_lt hτ.1, hτ.2⟩ hτg))
  have hgrad : (∫⁻ z in spaceTimeCylinder D c t, g z) ≤ L := by
    let q (j : ℕ) := t - 1 / ((j : ℝ) + 1)
    have hq : Tendsto q atTop (𝓝 t) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := t)).sub
        tendsto_one_div_add_atTop_nhds_zero_nat
    have hq' (j : ℕ) : q j < t := sub_lt_self _ (by positivity)
    have hmon : Monotone q := fun i j hij =>
      sub_le_sub_left (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hij)) _
    have he : (⋃ j, spaceTimeCylinder D c (q j)) = spaceTimeCylinder D c t := by
      ext z
      constructor
      · intro hz
        obtain ⟨j, hj⟩ := mem_iUnion.mp hz
        exact ⟨hj.1, hj.2.1, hj.2.2.trans (hq' j)⟩
      · intro hz
        obtain ⟨j, hj⟩ := (hq.eventually (lt_mem_nhds hz.2.2)).exists
        exact mem_iUnion.mpr ⟨j, hz.1, hz.2.1, hj⟩
    have hdir : Directed (· ⊆ ·) (fun j => spaceTimeCylinder D c (q j)) :=
      fun i j => ⟨max i j,
        Set.prod_mono subset_rfl (Ioo_subset_Ioo_right (hmon (le_max_left i j))),
        Set.prod_mono subset_rfl (Ioo_subset_Ioo_right (hmon (le_max_right i j)))⟩
    rw [← he, setLIntegral_iUnion_of_directed g hdir]
    exact iSup_le (fun j => hprefix _ (hq' j))
  change essSup m (volume.restrict (Ioo c t)) + (∫⁻ z in spaceTimeCylinder D c t, g z) ≤
    ENNReal.ofReal (2*C) * b
  calc
    _ ≤ L + L := add_le_add hs hgrad
    _ = _ := by
      dsimp only [L]
      rw [← add_mul, ← ENNReal.ofReal_add hC.le hC.le, two_mul]

public theorem _root_.PParabolic.Coefficient.Internal.exists_deficit_energy_after (n : ℕ) (hn : 2 ≤ n) (p : Exponent)
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
      (D : Set (Space n)) (s c t k M : ℝ) (u : Space n × ℝ → ℝ)
      (G : Space n × ℝ → HilbertVec n) (η : Space n → ℝ),
      IsOpen D → Bornology.IsBounded D → s < c → c < t →
      IsWeakSupersolutionWith p A (spaceTimeCylinder D s t) u G →
      HasEnergyOn p D s t u G →
      (∀ᵐ z ∂volume.restrict (spaceTimeCylinder D s t), k - M ≤ u z) →
      (hη : ContDiff ℝ ∞ η) → HasCompactSupport η → tsupport η ⊆ D →
      (∀ x, 0 ≤ η x ∧ η x ≤ 1) → 0 ≤ M →
      essSup (Coefficient.Internal.weightedSliceMoment p D η (Coefficient.Internal.deficit k u)) (volume.restrict (Ioo c t)) +
        Coefficient.Internal.weightedGradientMoment p D c t η (Coefficient.Internal.deficitGradient k u G) ≤
        ENNReal.ofReal C *
          ((ENNReal.ofReal (c-s))⁻¹ *
            (∫⁻ a in Ioo s c, Coefficient.Internal.weightedSliceMoment p D η (Coefficient.Internal.deficit k u) a) +
            Coefficient.Internal.cutoffError p D s t ⟨η, hη⟩ (Coefficient.Internal.deficit k u)) :=
  _root_.PParabolic.Coefficient.Harnack.Internal.dr8_exists_deficit_energy_after n hn p hν hΛ

open FunctionSpaces.Internal.LocalEnergy.Spatial
  (cutoffPair_mem_zeroTrace cutoffPair_value_ae cutoffPair_gradient_ae)

/-- The cutoff localization used with the structural energy of
`eq:weak-harnack` has the same value and gradient on each good slice. -/
private theorem ae_cutoff_deficit_zero_trace {n : ℕ} {p : Exponent}
    {D : Set (Space n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    {c t : ℝ} {w : Space n × ℝ → ℝ} {H : Space n × ℝ → HilbertVec n}
    (hE : HasEnergyOn p D c t w H)
    {q : Space n → ℝ} (hq : ContDiff ℝ 1 q) (hcq : HasCompactSupport q)
    (hsq : tsupport q ⊆ D) :
    ∀ᵐ τ ∂volume.restrict (Ioo c t), ∃ f : W10pFunction D p.q,
      (fun x => q x * w (x,τ)) =ᵐ[spatialMeasure D] f.toFun ∧
      (fun x => q x • H (x,τ) + w (x,τ) • smoothSpatialGradient q x)
        =ᵐ[spatialMeasure D] fun x => HilbertVec.ofVec (f.grad x) := by
  obtain ⟨z, _, hzs⟩ := HasEnergyOn.Internal.exists_profile (h := hE) hD hb
  filter_upwards [hzs] with τ hτ
  obtain ⟨f, hf, hfg⟩ := cutoffPair_mem_zeroTrace (z τ) q hq hcq hsq
  refine ⟨f, ?_, ?_⟩
  · apply EventuallyEq.trans _ hf
    filter_upwards [hτ.1, cutoffPair_value_ae (z τ) q hq hcq] with x hx hx'
    rw [hx', hx]
  · filter_upwards [hτ.1, hτ.2, cutoffPair_gradient_ae (z τ) q hq hcq, hfg] with x hx hxg hgrad hwx
    rw [← hx, ← hxg, ← hgrad]
    exact hwx

/-- The spatially localized deficit keeps the square weight and has
controlled product gradient in the Sobolev gain of `eq:weak-harnack`. -/
private theorem deficit_cutoff_gradient_bound (p : Exponent) {α : ℝ} (hα : 1 ≤ α)
    {n : ℕ} {e w : ℝ} (he : 0 ≤ e) (he₁ : e ≤ 1) (G Dη : HilbertVec n) :
    ‖e ^ (α) • G + (w * (α * e ^ (α - 1))) • Dη‖ₑ ^ p.val ≤
      ((2 : ℝ≥0∞) ^ (p.val - 1) * (1 + ENNReal.ofReal ((α) ^ p.val))) *
        (‖e‖ₑ ^ p.val * ‖G‖ₑ ^ p.val + ‖w‖ₑ ^ p.val * ‖Dη‖ₑ ^ p.val) := by
  let P := (2 : ℝ≥0∞) ^ (p.val - 1)
  let C := ENNReal.ofReal ((α) ^ p.val)
  have e₁ : ‖e‖ₑ ≤ 1 := by
    rw [Real.enorm_eq_ofReal he]
    simpa using ENNReal.ofReal_le_ofReal he₁
  have pow_eq (a : ℝ) (ha : 0 ≤ a) : ‖e ^ a‖ₑ = ‖e‖ₑ ^ a := by
    rw [Real.enorm_eq_ofReal (Real.rpow_nonneg he _), Real.enorm_eq_ofReal he,
      ENNReal.ofReal_rpow_of_nonneg he ha]
  have hmain : ‖e ^ (α) • G‖ₑ ^ p.val ≤ ‖e‖ₑ ^ p.val * ‖G‖ₑ ^ p.val := by
    rw [enorm_smul, pow_eq _ (by positivity), ENNReal.mul_rpow_of_nonneg _ _ p.pos.le,
      ← ENNReal.rpow_mul]
    exact mul_le_mul' (ENNReal.rpow_le_rpow_of_exponent_ge e₁
      (le_mul_of_one_le_left p.pos.le (by linarith))) le_rfl
  have herr : ‖(w * (α * e ^ (α - 1))) • Dη‖ₑ ^ p.val ≤
      C * (‖w‖ₑ ^ p.val * ‖Dη‖ₑ ^ p.val) := by
    have hcoeff : ‖α‖ₑ ^ p.val = C := by
      rw [Real.enorm_eq_ofReal (by positivity : 0 ≤ α)]
      exact ENNReal.ofReal_rpow_of_nonneg (by positivity : 0 ≤ α) p.pos.le
    rw [enorm_smul, enorm_mul, enorm_mul, pow_eq _ (by linarith),
      ENNReal.mul_rpow_of_nonneg _ _ p.pos.le, ENNReal.mul_rpow_of_nonneg _ _ p.pos.le,
      ENNReal.mul_rpow_of_nonneg _ _ p.pos.le, hcoeff, ← ENNReal.rpow_mul]
    have hpow : ‖e‖ₑ ^ ((α - 1) * p.val) ≤ 1 := by
      rw [← ENNReal.one_rpow ((α - 1) * p.val)]
      exact ENNReal.rpow_le_rpow e₁ (mul_nonneg (by linarith) p.pos.le)
    calc
      _ ≤ ‖w‖ₑ ^ p.val * (C * 1) * ‖Dη‖ₑ ^ p.val :=
        mul_le_mul' (mul_le_mul' le_rfl (mul_le_mul' le_rfl hpow)) le_rfl
      _ = _ := by rw [mul_one]; ac_rfl
  calc
    _ ≤ (‖e ^ (α) • G‖ₑ + ‖(w * (α * e ^ (α - 1))) • Dη‖ₑ) ^ p.val :=
      ENNReal.rpow_le_rpow (enorm_add_le _ _) p.pos.le
    _ ≤ P * (‖e ^ (α) • G‖ₑ ^ p.val +
        ‖(w * (α * e ^ (α - 1))) • Dη‖ₑ ^ p.val) := by
      simpa only [P, mul_add] using ENNReal.rpow_add_le_mul_rpow_add_rpow
        ‖e ^ (α) • G‖ₑ ‖(w * (α * e ^ (α - 1))) • Dη‖ₑ p.one_lt.le
    _ ≤ P * (‖e‖ₑ ^ p.val * ‖G‖ₑ ^ p.val + C * (‖w‖ₑ ^ p.val * ‖Dη‖ₑ ^ p.val)) :=
      mul_le_mul' le_rfl (add_le_add hmain herr)
    _ ≤ _ := by
      change P * (_ + _) ≤ (P * (1 + C)) * (_ + _)
      rw [mul_assoc]
      apply mul_le_mul' le_rfl
      rw [mul_add]
      exact add_le_add (by exact le_mul_of_one_le_left' (le_self_add (a := 1)))
        (mul_le_mul' le_add_self le_rfl)

/-- One lower-iteration step of `eq:weak-harnack` with a quantified time
collar and cutoff gap. The next low set is estimated by a strictly
superlinear power of the preceding low-set measure. -/
private theorem Internal.dr8_exists_deficit_sublevel_step (n : ℕ) (hn : 2 ≤ n) (p : Exponent)
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
      (D D' : Set (Space n)) (s c t k M d B : ℝ) (u : Space n × ℝ → ℝ)
      (G : Space n × ℝ → HilbertVec n) (η : Space n → ℝ),
      IsOpen D → Bornology.IsBounded D → MeasurableSet D' → D' ⊆ D →
      s < c → c < t → 0 < d → 0 ≤ M → 0 ≤ B →
      IsWeakSupersolutionWith p A (spaceTimeCylinder D s t) u G →
      HasEnergyOn p D s t u G →
      (∀ᵐ z ∂volume.restrict (spaceTimeCylinder D s t), k - M ≤ u z) →
      ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ D →
      (∀ x, 0 ≤ η x ∧ η x ≤ 1) →
      (∀ x ∈ D', η x = 1) → (∀ x, ‖smoothSpatialGradient η x‖ ≤ B) →
      let q := p.val * (n+2)/(n:ℝ)
      let Y := volume {z ∈ spaceTimeCylinder D s t | u z < k}
      let Z := volume {z ∈ spaceTimeCylinder D' c t | u z < k-d}
      ENNReal.ofReal (d^q) * Z ≤ ENNReal.ofReal C *
        (ENNReal.ofReal (M^2/(c-s) + M^p.val*B^p.val)*Y)^(1+p.val/(n:ℝ)) := by
  obtain ⟨CE, hCE, hEnergy⟩ := Internal.dr8_exists_deficit_energy_after n hn p hν hΛ
  obtain ⟨CS, hCS, hSob⟩ := Regularity.Internal.exists_parabolic_sobolev_all_exponents n hn p
  let α := max (p.val/2) 1
  have hα : 1 ≤ α := le_max_right _ _
  have hαp : p.val/2 ≤ α := le_max_left _ _
  let K := (2 : ℝ)^(p.val-1)*(1 + (α)^p.val)
  let P := CE + K*(CE+1)
  have hK : 0 < K := by positivity
  have hP : 0 < P := by positivity
  have hp0 : 0 < p.val := p.pos
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  refine ⟨CS * P^(1+p.val/(n:ℝ)), by positivity, ?_⟩
  intro A _ D D' s c t k M d B u G η hD hb hD' hDD hsc hct hd hM hB hu hE hfloor
    hη hcη hsη hη01 hone hgrad q Y Z
  let μx := spatialMeasure D
  let μt := volume.restrict (Ioo c t)
  let μ := cylinderMeasure D c t
  let μ₀ := cylinderMeasure D s t
  let w := dr8Deficit k u
  let H := dr8DeficitGradient k u G
  let X := ENNReal.ofReal (M^2/(c-s) + M^p.val*B^p.val)*Y
  let J := dr8WeightedGradientMoment p D c t η H
  let E := dr8CutoffError p D s t ⟨η, hη⟩ w
  have hμ₀ : μ₀ = volume.restrict (spaceTimeCylinder D s t) := Measure.prod_restrict _ _
  have hμ : μ = volume.restrict (spaceTimeCylinder D c t) := Measure.prod_restrict _ _
  have hcut := hEnergy A D s c t k M u G η hD hb hsc hct hu hE hfloor hη hcη hsη hη01 hM
  have hwE : HasEnergyOn p D c t w H := by
    have he := HasEnergyOn.Internal.add_const_bounded hb
      (HasEnergyOn.Internal.neg_value_gradient
        (HasEnergyOn.Internal.min_const hD hb (HasEnergyOn.Internal.restrict hE
          subset_rfl (Ioo_subset_Ioo_left hsc.le)) k)) k
    have h₁ : (fun z => -(min (u z) k) + k) = w := by
      funext z
      rcases le_total (u z) k with hz | hz
      · rw [min_eq_left hz]; simp only [w, dr8Deficit, max_eq_left (sub_nonneg.mpr hz)]; ring
      · rw [min_eq_right hz]; simp only [w, dr8Deficit, max_eq_right (sub_nonpos.mpr hz), neg_add_cancel]
    have h₂ : (fun z => -(if u z < k then G z else 0)) = H := by
      funext z
      by_cases hz : u z < k <;> simp [H, dr8DeficitGradient, hz]
    rw [h₁, h₂] at he
    exact he
  have hw₀ : AEStronglyMeasurable w μ₀ :=
    ((continuous_const.sub continuous_id).max continuous_const :
      Continuous (fun x : ℝ => max (k-x) 0)).comp_aestronglyMeasurable hE.value_memLp.1
  have hwB : ∀ᵐ z ∂μ₀, 0 ≤ w z ∧ w z ≤ M := by
    rw [← hμ₀] at hfloor
    filter_upwards [hfloor] with z hz
    exact ⟨le_max_right _ _, max_le (by linarith) hM⟩
  let low := {z | u z < k}
  have hmeas₀ : MeasurableSet (spaceTimeCylinder D s t) := hD.measurableSet.prod measurableSet_Ioo
  have hmeas : MeasurableSet (spaceTimeCylinder D c t) := hD.measurableSet.prod measurableSet_Ioo
  have hY : μ₀ low = Y := by rw [hμ₀, Measure.restrict_apply' hmeas₀, inter_comm]; rfl
  have hYf : Y ≠ ⊤ := by
    have hfin : volume (spaceTimeCylinder D s t) < ⊤ :=
      (hb.prod (Metric.isBounded_Ioo s t)).measure_lt_top
    exact ne_top_of_le_ne_top hfin.ne (measure_mono (fun _ hz => hz.1))
  have hlowm : NullMeasurableSet low μ₀ :=
    nullMeasurableSet_lt hE.value_memLp.1.aemeasurable aemeasurable_const
  have hmoment (r : ℝ) (hr : 0 < r) :
      ∫⁻ z, ‖w z‖ₑ ^ r ∂μ₀ ≤ ENNReal.ofReal (M^r) * Y := by
    have hpoint : ∀ᵐ z ∂μ₀, ‖w z‖ₑ ^ r ≤ low.indicator (fun _ => ENNReal.ofReal (M^r)) z := by
      filter_upwards [hwB] with z hz
      by_cases h : z ∈ low
      · rw [indicator_of_mem h]
        calc
          ‖w z‖ₑ ^ r ≤ (ENNReal.ofReal M)^r := ENNReal.rpow_le_rpow
            ((Real.enorm_eq_ofReal hz.1).trans_le (ENNReal.ofReal_le_ofReal hz.2)) hr.le
          _ = ENNReal.ofReal (M^r) := ENNReal.ofReal_rpow_of_nonneg hM hr.le
      · have hz' : w z = 0 := max_eq_right (sub_nonpos.mpr (le_of_not_gt h))
        rw [hz', enorm_zero, ENNReal.zero_rpow_of_pos hr, indicator_of_notMem h]
    exact (lintegral_mono_ae hpoint).trans_eq (by rw [lintegral_indicator_const₀ hlowm, hY])
  have hErr : E ≤ ENNReal.ofReal (M^p.val*B^p.val)*Y := by
    change (∫⁻ z in spaceTimeCylinder D s t, ‖w z‖ₑ ^ p.val *
      ‖smoothSpatialGradient η z.1‖ₑ ^ p.val) ≤ _
    rw [← hμ₀]
    calc
      _ ≤ ∫⁻ z, ENNReal.ofReal (B^p.val)*‖w z‖ₑ ^ p.val ∂μ₀ := by
        apply lintegral_mono
        intro z
        change ‖w z‖ₑ ^ p.val * ‖smoothSpatialGradient η z.1‖ₑ ^ p.val ≤
          ENNReal.ofReal (B^p.val) * ‖w z‖ₑ ^ p.val
        rw [mul_comm (ENNReal.ofReal (B^p.val)), ← ENNReal.ofReal_rpow_of_nonneg hB p.pos.le]
        exact mul_le_mul' le_rfl (ENNReal.rpow_le_rpow ((ofReal_norm _).symm.trans_le
          (ENNReal.ofReal_le_ofReal (hgrad z.1))) p.pos.le)
      _ ≤ _ := by
        rw [lintegral_const_mul'' _ (hw₀.enorm.pow_const _)]
        have h := mul_le_mul' (a := ENNReal.ofReal (B^p.val)) le_rfl (hmoment _ p.pos)
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hB _), mul_comm (B^p.val)] at h
        exact h
  have hA : (∫⁻ r in Ioo s c, dr8WeightedSliceMoment p D η w r) ≤ ENNReal.ofReal (M^2)*Y := by
    let μa := volume.restrict (Ioo s c)
    have hle : μx.prod μa ≤ μ₀ :=
      Measure.prod_mono le_rfl (Measure.restrict_mono (Ioo_subset_Ioo_right hct.le) le_rfl)
    calc
      _ ≤ ∫⁻ r, ∫⁻ x, ‖w (x,r)‖ₑ ^ (2 : ℝ) ∂μx ∂μa := by
        apply lintegral_mono
        intro r
        apply lintegral_mono
        intro x
        have hηx : ‖η x‖ₑ ≤ 1 := by
          rw [Real.enorm_eq_ofReal (hη01 x).1]
          exact ENNReal.ofReal_le_one.mpr (hη01 x).2
        exact mul_le_of_le_one_right' (ENNReal.rpow_le_one hηx p.pos.le)
      _ ≤ _ := by
        rw [← lintegral_prod_symm _ ((hw₀.mono_measure hle).enorm.pow_const _)]
        exact (lintegral_mono' hle le_rfl).trans (by simpa only [Real.rpow_two] using hmoment 2 (by norm_num))
  have hX : (ENNReal.ofReal (c-s))⁻¹ *
      (∫⁻ r in Ioo s c, dr8WeightedSliceMoment p D η w r) + E ≤ X := by
    refine (add_le_add (mul_le_mul' le_rfl hA) hErr).trans_eq ?_
    have heq : (c-s)⁻¹ * M^2 = M^2/(c-s) := by rw [div_eq_inv_mul]
    rw [← mul_assoc, ← ENNReal.ofReal_inv_of_pos (sub_pos.mpr hsc),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (sub_nonneg.mpr hsc.le)), heq,
      ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hCe := hcut.trans (mul_le_mul' le_rfl hX)
  let U := ENNReal.ofReal P * X
  have hJ : J ≤ ENNReal.ofReal CE * X := le_add_self.trans hCe
  have hS : essSup (dr8WeightedSliceMoment p D η w) μt ≤ ENNReal.ofReal CE * X :=
    le_self_add.trans hCe
  have hEx : E ≤ X := hErr.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal
    (le_add_of_nonneg_left (show 0 ≤ M^2/(c-s) by positivity))) le_rfl)
  let η₀ := fun x => η x^α
  obtain ⟨hη₀, hcη₀, hsη₀, hdη₀⟩ := Propagation.dr8_cutoff_rpow hα hη hcη
  let V := fun z : Space n × ℝ => η₀ z.1 * w z
  let F := fun z : Space n × ℝ => η₀ z.1 • H z + w z • smoothSpatialGradient η₀ z.1
  have hVm : AEStronglyMeasurable V μ :=
    (hη₀.continuous.comp continuous_fst).aestronglyMeasurable.mul hwE.value_memLp.1
  have hFm : AEStronglyMeasurable F μ :=
    ((hη₀.continuous.comp continuous_fst).aestronglyMeasurable.smul hwE.gradient_memLp.1).add
      (hwE.value_memLp.1.smul ((FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient
        hη₀).comp continuous_fst).aestronglyMeasurable)
  have hSm : (essSup (fun r => ∫⁻ x, ‖V (x,r)‖ₑ^(2 : ℝ) ∂μx) μt) ≤ U := by
    have he (r : ℝ) : (∫⁻ x, ‖V (x,r)‖ₑ^(2 : ℝ) ∂μx) ≤ dr8WeightedSliceMoment p D η w r := by
      apply lintegral_mono
      intro x
      dsimp only [V, η₀, dr8WeightedSliceMoment]
      rw [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
        Real.enorm_eq_ofReal (Real.rpow_nonneg (hη01 x).1 _),
        ← ENNReal.ofReal_rpow_of_nonneg (hη01 x).1 (by positivity), ← ENNReal.rpow_mul,
        Real.enorm_eq_ofReal (hη01 x).1, mul_comm]
      exact mul_le_mul' le_rfl (ENNReal.rpow_le_rpow_of_exponent_ge
        (ENNReal.ofReal_le_one.mpr (hη01 x).2) (by linarith))
    exact (essSup_mono_ae (Eventually.of_forall he)).trans (hS.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal
      (le_add_of_nonneg_right (show 0 ≤ K*(CE+1) by positivity))) le_rfl))
  have hGm : (∫⁻ z, ‖F z‖ₑ ^ p.val ∂μ) ≤ U := by
    let g := fun z : Space n × ℝ => ‖η z.1‖ₑ ^ p.val * ‖H z‖ₑ ^ p.val
    let e := fun z : Space n × ℝ => ‖w z‖ₑ ^ p.val * ‖smoothSpatialGradient η z.1‖ₑ ^ p.val
    have hg : AEMeasurable g μ := (((hη.continuous.comp continuous_fst).aestronglyMeasurable.enorm
      (μ := μ)).pow_const _).mul (hwE.gradient_memLp.1.enorm.pow_const _)
    have he : AEMeasurable e μ := (hwE.value_memLp.1.enorm.pow_const _).mul
      (((FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient
        (hη.of_le (by simp))).comp continuous_fst).aestronglyMeasurable.enorm.pow_const _)
    have hKeq : ENNReal.ofReal K =
      (2 : ℝ≥0∞) ^ (p.val - 1) * (1 + ENNReal.ofReal ((α) ^ p.val)) := by
      dsimp only [K]
      rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_nonneg (by norm_num)
        (sub_nonneg.mpr p.one_lt.le), ENNReal.ofReal_ofNat, ENNReal.ofReal_add zero_le_one
        (by positivity), ENNReal.ofReal_one]
    have hpoint : ∀ z, ‖F z‖ₑ ^ p.val ≤ ENNReal.ofReal K * (g z + e z) := by
      intro z
      dsimp only [F, η₀, g, e]
      rw [hdη₀, smul_smul, hKeq]
      exact deficit_cutoff_gradient_bound p hα (hη01 z.1).1 (hη01 z.1).2 (H z) _
    have hi := lintegral_mono (μ := μ) hpoint
    have hm : AEMeasurable (fun z => g z + e z) μ := hg.add he
    rw [lintegral_const_mul'' _ hm, lintegral_add_left' hg] at hi
    have h₁ : (∫⁻ z, g z ∂μ) ≤ ENNReal.ofReal CE * X := hμ.symm ▸ hJ
    have h₂ : (∫⁻ z, e z ∂μ) ≤ X := by
      rw [hμ]
      exact (lintegral_mono_set (Set.prod_mono subset_rfl (Ioo_subset_Ioo_left hsc.le))).trans hEx
    apply hi.trans (mul_le_mul' le_rfl (add_le_add h₁ h₂)) |>.trans
    change ENNReal.ofReal K * (ENNReal.ofReal CE * X + X) ≤ ENNReal.ofReal P * X
    have heq : ENNReal.ofReal CE * X + X = ENNReal.ofReal (CE+1) * X := by
      rw [ENNReal.ofReal_add hCE.le zero_le_one, ENNReal.ofReal_one, add_mul, one_mul]
    rw [heq, ← mul_assoc, ← ENNReal.ofReal_mul hK.le]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left hCE.le)) le_rfl
  have hUf : U ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hYf)
  have hFin := hSob D hD hb μt (fun r x => V (x,r)) (fun r x => F (x,r))
    (ae_cutoff_deficit_zero_trace hD hb hwE hη₀ hcη₀ (hsη₀.trans hsη))
    (ne_top_of_le_ne_top hUf hSm)
  rw [← lintegral_prod_symm _ (hVm.enorm.pow_const _),
    ← lintegral_prod_symm _ (hFm.enorm.pow_const _)] at hFin
  have hhigh : (∫⁻ z, ‖V z‖ₑ ^ q ∂μ) ≤ ENNReal.ofReal CS * U^(1+p.val/(n:ℝ)) := by
    apply hFin.trans
    have hexp : 0 ≤ p.val / (n : ℝ) := div_nonneg p.pos.le hnR.le
    rw [ENNReal.rpow_add_of_nonneg _ _ zero_le_one hexp, ENNReal.rpow_one, ← mul_assoc]
    exact mul_le_mul' (mul_le_mul' le_rfl hGm) (ENNReal.rpow_le_rpow hSm hexp)
  let I := {z ∈ spaceTimeCylinder D' c t | u z < k-d}
  have hZ : μ I = Z := by
    have hID : I ⊆ spaceTimeCylinder D c t := fun z hz => ⟨hDD hz.1.1, hz.1.2⟩
    rw [hμ, Measure.restrict_apply' hmeas, inter_eq_left.mpr hID]
  have hIm : NullMeasurableSet I μ := (hD'.prod measurableSet_Ioo).nullMeasurableSet.inter
    (nullMeasurableSet_lt (hE.value_memLp.1.mono_measure
      (Measure.prod_mono le_rfl (Measure.restrict_mono (Ioo_subset_Ioo_left hsc.le) le_rfl))).aemeasurable
      aemeasurable_const)
  have hq₀ : 0 ≤ q := div_nonneg (mul_nonneg p.pos.le (by positivity)) hnR.le
  have hpoint : ∀ z, I.indicator (fun _ => ENNReal.ofReal (d^q)) z ≤ ‖V z‖ₑ ^ q := by
    intro z
    by_cases hz : z ∈ I
    · have hδ : d ≤ w z := le_trans (by linarith [hz.2]) (le_max_left _ _)
      have hV : V z = w z := by simp [V, η₀, hone z.1 hz.1.1]
      rw [indicator_of_mem hz, hV, ← ENNReal.ofReal_rpow_of_nonneg hd.le hq₀,
        Real.enorm_eq_ofReal (hd.le.trans hδ)]
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hδ) hq₀
    · rw [indicator_of_notMem hz]
      exact bot_le
  have hlow : ENNReal.ofReal (d^q) * Z ≤ ∫⁻ z, ‖V z‖ₑ ^ q ∂μ := by
    have h := lintegral_mono (μ := μ) hpoint
    rw [lintegral_indicator_const₀ hIm, hZ] at h
    exact h
  refine hlow.trans (hhigh.trans_eq ?_)
  change ENNReal.ofReal CS * (ENNReal.ofReal P * X)^(1+p.val/(n:ℝ)) =
    ENNReal.ofReal (CS * P^(1+p.val/(n:ℝ))) * X^(1+p.val/(n:ℝ))
  have hq' : 0 ≤ 1+p.val/(n:ℝ) := by positivity
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq', ENNReal.ofReal_rpow_of_nonneg hP.le hq',
    ← mul_assoc, ← ENNReal.ofReal_mul hCS.le]

/-- A uniform structural threshold for nested lower sublevels in
`eq:weak-harnack`. Spatial gradients, time gaps and level gaps are controlled
geometrically. The threshold is chosen before the field and the weak state. -/
private theorem Internal.dr8_exists_deficit_sublevel_threshold (n : ℕ) (hn : 2 ≤ n) (p : Exponent)
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ)
    (M δ γ K : ℝ) (hM : 0 < M) (hδ : 0 < δ) (hγ : 0 < γ) (hK : 0 < K) :
    ∃ β : ℝ, 0 < β ∧ ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
      (D : ℕ → Set (Space n)) (s k : ℕ → ℝ) (t R : ℝ)
      (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
      (η : ℕ → Space n → ℝ),
      0 < R →
      (∀ j, IsOpen (D j) ∧ Bornology.IsBounded (D j)) →
      (∀ j, D (j+1) ⊆ D j) →
      (∀ j, s j < t) →
      (∀ j, γ * R^p.val / (2:ℝ)^j ≤ s (j+1) - s j) →
      (∀ j, δ / (2:ℝ)^j ≤ k j - k (j+1)) →
      (∀ j, IsWeakSupersolutionWith p A (spaceTimeCylinder (D j) (s j) t) u G) →
      (∀ j, HasEnergyOn p (D j) (s j) t u G) →
      (∀ j, ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (D j) (s j) t), k j - M ≤ u z) →
      (∀ j, ContDiff ℝ ∞ (η j) ∧ HasCompactSupport (η j) ∧ tsupport (η j) ⊆ D j ∧
        (∀ x, 0 ≤ η j x ∧ η j x ≤ 1) ∧ (∀ x ∈ D (j+1), η j x = 1) ∧
        (∀ x, ‖smoothSpatialGradient (η j) x‖ ≤ K * (2:ℝ)^j / R)) →
      (volume {z ∈ spaceTimeCylinder (D 0) (s 0) t | u z < k 0}).toReal / R^((n:ℝ)+p.val) ≤ β →
      ∀ (S : Set (Space n × ℝ)),
        (∀ j, S ⊆ {z ∈ spaceTimeCylinder (D j) (s j) t | u z < k j}) →
        volume S = 0 := by
  obtain ⟨C, hC, hstep⟩ := Internal.dr8_exists_deficit_sublevel_step n hn p hν hΛ
  let q := p.val*(n+2)/(n:ℝ)
  let b := 1+p.val/(n:ℝ)
  let N := (n:ℝ)/p.val
  let L := M^2/γ + M^p.val*K^p.val
  let C₀ := C*L^b/δ^q
  let B := (2:ℝ)^(p.val*b+q)
  have hp0 : 0 < p.val := p.pos
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hq : 0 < q := by positivity
  have hb : 0 < b := by positivity
  have hL : 0 < L := by positivity
  have hN : 0 < N := by positivity
  have hC₀ : 0 < C₀ := by positivity
  have hB : 1 < B := by
    simpa only [B, Real.one_rpow] using
      Real.rpow_lt_rpow (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) < 2)
        (show 0 < p.val*b+q by positivity)
  have hβ : 0 < C₀^(-N)*B^(-N^2) := by positivity
  refine ⟨_, hβ, ?_⟩
  intro A _ D s k t R u G η hR hD hDD hst htime hlevel hu hE hfloor hη hsmall S hS
  let Q (j : ℕ) := spaceTimeCylinder (D j) (s j) t
  let Ys (j : ℕ) := {z ∈ Q j | u z < k j}
  let d := (n:ℝ)+p.val
  let V := R^d
  let Y (j : ℕ) := (volume (Ys j)).toReal / V
  have hRp : 0 < R^p.val := Real.rpow_pos_of_pos hR _
  have hV : 0 < V := Real.rpow_pos_of_pos hR _
  have hscl : (V / R^p.val)^b = V := by
    dsimp only [V]
    rw [← Real.rpow_sub hR, ← Real.rpow_mul hR.le]
    congr 1
    dsimp only [d, b]
    field_simp
    ring
  have hYf (j : ℕ) : volume (Ys j) ≠ ⊤ := by
    have hfin : volume (Q j) < ⊤ :=
      ((hD j).2.prod (Metric.isBounded_Ioo (s j) t)).measure_lt_top
    exact ne_top_of_le_ne_top hfin.ne (measure_mono (fun _ hz => hz.1))
  have hrecur (j : ℕ) : Y (j+1) ≤ C₀ * B^j * Y j^(1+1/N) := by
    let m := (2:ℝ)^j
    have hm : 0 < m := pow_pos (by norm_num) _
    have hm₁ : 1 ≤ m := one_le_pow₀ (by norm_num)
    have hgap : 0 < s (j+1) - s j := (div_pos (mul_pos hγ hRp) hm).trans_le (htime j)
    have hd : 0 < δ/m := div_pos hδ hm
    obtain ⟨hsη, hcη, hKη, hη01, hη1, hdη⟩ := hη j
    have h := hstep A (D j) (D (j+1)) (s j) (s (j+1)) t (k j) M (δ/m) (K*m/R)
      u G (η j) (hD j).1 (hD j).2 (hD (j+1)).1.measurableSet (hDD j)
      (sub_pos.mp hgap) (hst (j+1)) hd hM.le (by positivity)
      (hu j) (hE j) (hfloor j) hsη hcη hKη hη01 hη1 hdη
    let Z := {z ∈ Q (j+1) | u z < k j - δ/m}
    have hsub : Ys (j+1) ⊆ Z := fun z hz => ⟨hz.1, hz.2.trans_le (by linarith [hlevel j])⟩
    let L₁ := M^2/(s (j+1)-s j)+M^p.val*(K*m/R)^p.val
    have hbnd : L₁ ≤ L*m^p.val/R^p.val := by
      have ht₁ := div_le_div_of_nonneg_left (sq_nonneg M) (div_pos (mul_pos hγ hRp) hm) (htime j)
      have ht₂ : M^2/(γ*R^p.val/m) = (M^2/γ*m)/R^p.val := by field_simp
      rw [ht₂] at ht₁
      have hmP : m ≤ m^p.val := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hm₁ p.one_lt.le
      have ht₃ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hmP (show 0 ≤ M^2/γ by positivity)) hRp.le
      dsimp only [L₁, L]
      rw [Real.div_rpow (mul_nonneg hK.le hm.le) hR.le, Real.mul_rpow hK.le hm.le,
        add_mul, add_div]
      exact add_le_add (ht₁.trans ht₃) (by ring_nf; exact le_rfl)
    have hYstep : ENNReal.ofReal ((δ/m)^q) * volume (Ys (j+1)) ≤
        ENNReal.ofReal C * (ENNReal.ofReal (L*m^p.val/R^p.val)*volume (Ys j))^b := by
      refine (mul_le_mul' le_rfl (measure_mono hsub)).trans (h.trans ?_)
      exact mul_le_mul' le_rfl (ENNReal.rpow_le_rpow
        (mul_le_mul' (ENNReal.ofReal_le_ofReal hbnd) le_rfl) hb.le)
    have hf : ENNReal.ofReal C * (ENNReal.ofReal (L*m^p.val/R^p.val)*volume (Ys j))^b ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.rpow_ne_top_of_nonneg hb.le (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hYf j)))
    have hr := ENNReal.toReal_mono hf hYstep
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hd.le _),
      ENNReal.toReal_ofReal hC.le, ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal (show 0 ≤ L*m^p.val/R^p.val by positivity)] at hr
    have hrr : (δ/m)^q * Y (j+1) ≤ C * (L*m^p.val*Y j)^b := by
      have he (j : ℕ) : (volume (Ys j)).toReal = Y j * V := (div_mul_cancel₀ _ hV.ne').symm
      rw [he (j+1), he j, ← mul_assoc,
        show L*m^p.val/R^p.val*(Y j*V) = (L*m^p.val*Y j)*(V/R^p.val) by ring,
        Real.mul_rpow (by positivity : 0 ≤ L*m^p.val*Y j) (by positivity), hscl] at hr
      rw [← mul_assoc] at hr
      exact le_of_mul_le_mul_right hr hV
    apply ((le_div_iff₀ (Real.rpow_pos_of_pos hd q)).mpr
      (show Y (j+1) * (δ/m)^q ≤ _ by simpa only [mul_comm] using hrr)).trans_eq
    have hbn : 1+1/N = b := by dsimp only [N, b]; field_simp
    have hmB : m^(p.val*b+q) = B^j := by
      dsimp only [m, B]
      rw [← Real.rpow_natCast (2:ℝ) j, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
        mul_comm (j:ℝ), Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast]
    have hY₀ : 0 ≤ Y j := div_nonneg ENNReal.toReal_nonneg hV.le
    rw [hbn, Real.mul_rpow (by positivity : 0 ≤ L*m^p.val) hY₀,
      Real.mul_rpow hL.le (Real.rpow_nonneg hm.le _), ← Real.rpow_mul hm.le,
      Real.div_rpow hδ.le hm.le, div_div_eq_mul_div]
    calc
      _ = C * L^b * (m^(p.val*b)*m^q) * Y j^b / δ^q := by dsimp only [Y]; ring
      _ = _ := by rw [← Real.rpow_add hm, hmB]; dsimp only [C₀]; ring
  have hLim := (Regularity.Internal.nonlinear_iteration_threshold N C₀ B hN hC₀ hB
    Y (fun _ => div_nonneg ENNReal.toReal_nonneg hV.le) hrecur hsmall).2
  have hZero : (volume S).toReal / V ≤ 0 := ge_of_tendsto hLim
    (Eventually.of_forall fun j => div_le_div_of_nonneg_right
      (ENNReal.toReal_mono (hYf j) (measure_mono (hS j))) hV.le)
  have hz : (volume S).toReal ≤ 0 := by simpa only [zero_mul] using (div_le_iff₀ hV).mp hZero
  exact ((ENNReal.toReal_eq_zero_iff (volume S)).mp (le_antisymm hz ENNReal.toReal_nonneg)).resolve_right
    (ne_top_of_le_ne_top (hYf 0) (measure_mono (hS 0)))

open Regularity.Internal.LocalEnergy.Degenerate
  (measureToPointBackwardCube measureToPointBackwardRadius measureToPointBackwardRadius_bounds
    measureToPointBackwardRadius_gap measureToPointBackwardRadius_antitone
    measureToPointBackwardCube_open_compact measureToPointBackwardLevel
    measureToPointBackwardCylinder measureToPointBackwardNestedCylinder measureToPointBackwardLowSet
    measureToPointCenteredFactor)

open Regularity.LocalEnergy.Degenerate (measureToPointCylinder)

/-- Structural backward-cube iteration on the cylinders of
`eq:weak-harnack`. The time top and shrinking levels are those of the
centered measure-to-point proof. -/
private theorem exists_backward_lower_iteration_on_backward (n : ℕ) (hn : 2 ≤ n) (p : Exponent)
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) (a M : ℝ) (_ha : 0 < a) (ha1 : a < 1) (hM : 0 < M) :
    ∃ β : ℝ, 0 < β ∧ β < 1 ∧ ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
      (U : Set (Space n × ℝ)), IsOpen U →
      ∀ (x₀ : Space n) (t₀ r k : ℝ), 0 < r →
      closure (measureToPointBackwardCylinder x₀ t₀ r p) ⊆ U →
      ∀ (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
      IsWeakSupersolutionWith p A U u G →
      (∀ᵐ z ∂volume.restrict (measureToPointBackwardCylinder x₀ t₀ r p), k ≤ u z) →
      volume (measureToPointBackwardLowSet x₀ t₀ r p u k M a 0) ≤
        ENNReal.ofReal β * volume (measureToPointBackwardNestedCylinder x₀ t₀ r p 0) →
      ∀ᵐ z ∂volume.restrict (measureToPointBackwardCylinder x₀ t₀ (3*r/4) p), k+a*M ≤ u z := by
  obtain ⟨_, _, hcut⟩ :=
    Regularity.Internal.LocalEnergy.Degenerate.exists_measureToPoint_backward_cutoffs p
  obtain ⟨K, hK, hcut⟩ := hcut n hn
  let δ := (1-a)*M/2
  let γ := (3/4:ℝ)^(p.val-1)/8
  obtain ⟨β, hβ, hThreshold⟩ := Internal.dr8_exists_deficit_sublevel_threshold n hn p hν hΛ
    M δ γ K hM (by dsimp only [δ]; positivity) (by positivity) hK
  let β₀ := min (1/2) (β / (2:ℝ)^n)
  have hβ₀ : 0 < β₀ := lt_min (by norm_num) (by positivity)
  have hβ₁ := (min_le_left (1/2 : ℝ) (β / (2:ℝ)^n)).trans_lt (by norm_num : (1/2:ℝ)<1)
  refine ⟨β₀, hβ₀, hβ₁, ?_⟩
  intro A _ U hU x₀ t₀ r k hr hQ u G hu hfloor hsmall
  let R := measureToPointBackwardRadius
  let D (j : ℕ) := measureToPointBackwardCube x₀ (r*R j)
  let s (j : ℕ) := t₀-(r*R j)^p.val
  let L := measureToPointBackwardLevel k M a
  have hR (j : ℕ) : 0 < R j := (by norm_num : (0:ℝ)<3/4).trans_le
    (measureToPointBackwardRadius_bounds j).1
  have hs (j : ℕ) : s j < t₀ := sub_lt_self _ (Real.rpow_pos_of_pos (mul_pos hr (hR j)) _)
  have hD (j : ℕ) : IsOpen (D j) ∧ IsCompact (closure (D j)) :=
    measureToPointBackwardCube_open_compact x₀ (mul_pos hr (hR j))
  have hb (j : ℕ) : Bornology.IsBounded (D j) := ((hD j).2.isBounded).subset subset_closure
  have hDsub (j : ℕ) : D (j+1) ⊆ D j := fun z hz i =>
    (hz i).trans_le (mul_le_mul_of_nonneg_left
      (measureToPointBackwardRadius_antitone (Nat.le_succ j)) hr.le)
  have hDlarge (j : ℕ) : D j ⊆ measureToPointBackwardCube x₀ r := fun x hx i =>
    (hx i).trans_le (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (measureToPointBackwardRadius_bounds j).2 hr.le)
  have htlarge (j : ℕ) : t₀-r^p.val ≤ s j := by
    apply sub_le_sub_left
    exact Real.rpow_le_rpow (mul_nonneg hr.le (hR j).le)
      (by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (measureToPointBackwardRadius_bounds j).2 hr.le) p.pos.le
  have hclosed : closure (measureToPointBackwardCylinder x₀ t₀ r p) =
      closure (measureToPointBackwardCube x₀ r) ×ˢ Icc (t₀-r^p.val) t₀ := by
    rw [measureToPointBackwardCylinder, Real.rpow_eq_pow, closure_prod_eq, closure_Ioo
      (sub_lt_self t₀ (Real.rpow_pos_of_pos hr p.val)).ne]
  have hlocal (j : ℕ) : closure (D j) ×ˢ Icc (s j) t₀ ⊆ U := by
    rw [hclosed] at hQ
    exact (Set.prod_mono (closure_mono (hDlarge j)) (Icc_subset_Icc_left (htlarge j))).trans hQ
  have hE (j : ℕ) : HasEnergyOn p (D j) (s j) t₀ u G :=
    hu.1.rawEnergy.2.2 _ (hD j).1 (hD j).2 _ _ (hs j) (hlocal j)
  have hu' (j : ℕ) : IsWeakSupersolutionWith p A (spaceTimeCylinder (D j) (s j) t₀) u G :=
    hu.restrict ((hD j).1.prod isOpen_Ioo) (fun z hz =>
      hlocal j ⟨subset_closure hz.1, Ioo_subset_Icc_self hz.2⟩)
  have hkk (j : ℕ) : L j - M ≤ k := by
    have hh := div_le_self (mul_nonneg (sub_nonneg.mpr ha1.le) hM.le)
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := j))
    dsimp only [L, measureToPointBackwardLevel]
    linarith
  have hf (j : ℕ) : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (D j) (s j) t₀), L j - M ≤ u z :=
    (hfloor.filter_mono (ae_mono (Measure.restrict_mono
      (Set.prod_mono (hDlarge j) (Ioo_subset_Ioo_left (htlarge j))) le_rfl))).mono
      (fun z hz => (hkk j).trans hz)
  have hlevel (j : ℕ) : δ/(2:ℝ)^j ≤ L j - L (j+1) := by
    apply le_of_eq
    dsimp only [L, δ, measureToPointBackwardLevel]
    rw [pow_succ]
    field_simp
    ring
  have htime (j : ℕ) : γ*r^p.val/(2:ℝ)^j ≤ s (j+1) - s j := by
    have hgap : R j - R (j+1) = (1/8)/(2:ℝ)^j := by
      rw [measureToPointBackwardRadius_gap, show (1/2:ℝ) = (2:ℝ)⁻¹ by norm_num,
        inv_pow]
      exact (div_eq_mul_inv _ _).symm
    have hmul {x : ℝ} (hx : 0 < x) : x^p.val = x*x^(p.val-1) := by
      calc
        x^p.val = x^(1+(p.val-1)) := by congr 1; ring
        _ = _ := by rw [Real.rpow_add hx, Real.rpow_one]
    have hgap' : (3/4:ℝ)^(p.val-1)*(R j - R (j+1)) ≤ (R j)^p.val - (R (j+1))^p.val := by
      have hh := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 3/4)
        (measureToPointBackwardRadius_bounds (j+1)).1 (sub_nonneg.mpr p.one_lt.le)
      have hm := Real.rpow_le_rpow (hR (j+1)).le
        (measureToPointBackwardRadius_antitone (Nat.le_succ j)) (sub_nonneg.mpr p.one_lt.le)
      rw [hmul (hR j), hmul (hR (j+1))]
      calc
        _ ≤ (R (j+1))^(p.val-1)*(R j-R (j+1)) :=
          mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr (measureToPointBackwardRadius_antitone (Nat.le_succ j)))
        _ ≤ _ := by
          have hm' := mul_le_mul_of_nonneg_left hm (hR j).le
          linarith only [hm']
    have hh := mul_le_mul_of_nonneg_left hgap' (Real.rpow_nonneg hr.le p.val)
    rw [hgap, mul_sub] at hh
    dsimp only [γ, s]
    rw [Real.mul_rpow hr.le (hR j).le, Real.mul_rpow hr.le (hR (j+1)).le]
    calc
      _ = r^p.val*((3/4:ℝ)^(p.val-1)*((1/8)/(2:ℝ)^j)) := by ring
      _ ≤ _ := hh.trans_eq (by ring)
  obtain ⟨ζ, hζ⟩ := hcut x₀ t₀ r hr
  let η (j : ℕ) (x : Space n) := ζ j (x,(s (j+1)+t₀)/2)
  have hη (j : ℕ) : ContDiff ℝ ∞ (η j) ∧ HasCompactSupport (η j) ∧ tsupport (η j) ⊆ D j ∧
        (∀ x, 0 ≤ η j x ∧ η j x ≤ 1) ∧ (∀ x ∈ D (j+1), η j x = 1) ∧
        (∀ x, ‖smoothSpatialGradient (η j) x‖ ≤ K * (2:ℝ)^j / r) := by
    obtain ⟨hζj, hc, h01, hsp, _, _, hOne, hgrad, _⟩ := hζ j
    refine ⟨hζj.comp (contDiff_id.prodMk contDiff_const),
      Equation.Internal.LocalEnergy.Weak.Renormalized.hasCompactSupport_spatial_section hc _,
      hsp _, fun x => h01 _, ?_, ?_⟩
    · intro x hx
      have ht₀ := hs (j+1)
      have ht : (s (j+1)+t₀)/2 ∈ Ioo (s (j+1)) t₀ := ⟨by linarith, by linarith⟩
      exact hOne (x,(s (j+1)+t₀)/2) ⟨hx, ht⟩
    · intro x
      have he : smoothSpatialGradient (η j) x = testSpatialGradient (ζ j) (x,(s (j+1)+t₀)/2) := by
        apply PiLp.ext
        intro i
        exact Equation.Internal.LocalEnergy.Weak.Renormalized.fderiv_spatial_section
          (hζj.differentiable (by simp)) x _ _
      rw [he]
      exact hgrad _
  have hfit : (volume (measureToPointBackwardLowSet x₀ t₀ r p u k M a 0)).toReal /
      r^((n:ℝ)+p.val) ≤ β := by
    have htop : volume (measureToPointBackwardNestedCylinder x₀ t₀ r p 0) ≠ ⊤ := by
      have hf : volume (spaceTimeCylinder (D 0) (s 0) t₀) < ⊤ :=
        ((hb 0).prod (Metric.isBounded_Ioo (s 0) t₀)).measure_lt_top
      exact hf.ne
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop) hsmall
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hβ₀.le] at h
    apply (div_le_iff₀ (Real.rpow_pos_of_pos hr _)).mpr (h.trans ?_)
    apply (mul_le_mul_of_nonneg_left
      (Regularity.Internal.LocalEnergy.Degenerate.measureToPoint_nested_volume_bounds p x₀ t₀ hr 0).2.2
        hβ₀.le).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mp (min_le_right _ _)) (by positivity)
  let Q' := measureToPointBackwardCylinder x₀ t₀ (3*r/4) p
  let Bad := {z ∈ Q' | u z < k+a*M}
  have hnull : volume Bad = 0 := by
    apply hThreshold A D s L t₀ r u G η hr (fun j => ⟨(hD j).1, hb j⟩)
      hDsub hs htime hlevel hu' hE hf hη hfit
    intro j z hz
    have hR' : (3/4 : ℝ) < R j :=
      lt_add_of_pos_right _ (pow_pos (by norm_num) _)
    have hwidth : 3*r/4 < r*R j := by linarith [mul_lt_mul_of_pos_left hR' hr]
    have hpow := Real.rpow_lt_rpow (by positivity : 0 ≤ 3*r/4) hwidth p.pos
    exact ⟨⟨fun i => (hz.1.1 i).trans hwidth, (sub_lt_sub_left hpow _).trans hz.1.2.1, hz.1.2.2⟩,
      hz.2.trans_le (le_add_of_nonneg_right (by positivity : 0 ≤ (1-a)*M/(2:ℝ)^j))⟩
  have hm : MeasurableSet Q' := (measureToPointBackwardCube_open_compact x₀ (by positivity : 0 < 3*r/4)).1.measurableSet.prod measurableSet_Ioo
  rw [ae_iff, Measure.restrict_apply' hm]
  have he : {z | ¬ k+a*M ≤ u z} ∩ Q' = Bad := by
    ext z
    simp only [Bad, mem_inter_iff, mem_ofPred_eq, not_le, and_comm]
  rw [he]
  exact hnull

public theorem _root_.PParabolic.Coefficient.Internal.exists_backward_lower_iteration_on_backward (n : ℕ) (hn : 2 ≤ n) (p : Exponent)
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) (a M : ℝ) (_ha : 0 < a) (ha1 : a < 1) (hM : 0 < M) :
    ∃ β : ℝ, 0 < β ∧ β < 1 ∧ ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
      (U : Set (Space n × ℝ)), IsOpen U →
      ∀ (x₀ : Space n) (t₀ r k : ℝ), 0 < r →
      closure (measureToPointBackwardCylinder x₀ t₀ r p) ⊆ U →
      ∀ (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
      IsWeakSupersolutionWith p A U u G →
      (∀ᵐ z ∂volume.restrict (measureToPointBackwardCylinder x₀ t₀ r p), k ≤ u z) →
      volume (measureToPointBackwardLowSet x₀ t₀ r p u k M a 0) ≤
        ENNReal.ofReal β * volume (measureToPointBackwardNestedCylinder x₀ t₀ r p 0) →
      ∀ᵐ z ∂volume.restrict (measureToPointBackwardCylinder x₀ t₀ (3*r/4) p), k+a*M ≤ u z :=
  _root_.PParabolic.Coefficient.Harnack.exists_backward_lower_iteration_on_backward n hn p hν hΛ a M _ha ha1 hM

/-- Structural backward-cube iteration on the cylinders of
`eq:weak-harnack`. The time top and shrinking levels are those of the
centered measure-to-point proof. -/
private theorem dr8_exists_backward_lower_iteration (n : ℕ) (hn : 2 ≤ n) (p : Exponent)
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) (a M : ℝ) (_ha : 0 < a) (ha1 : a < 1) (hM : 0 < M) :
    ∃ β : ℝ, 0 < β ∧ β < 1 ∧ ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
      (U : Set (Space n × ℝ)), IsOpen U →
      ∀ (x₀ : Space n) (t₀ r k : ℝ), 0 < r →
      closure (measureToPointCylinder x₀ t₀ r p) ⊆ U →
      ∀ (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
      IsWeakSupersolutionWith p A U u G →
      (∀ᵐ z ∂volume.restrict (measureToPointCylinder x₀ t₀ r p), k ≤ u z) →
      volume (measureToPointBackwardLowSet x₀ t₀ r p u k M a 0) ≤
        ENNReal.ofReal β * volume (measureToPointBackwardNestedCylinder x₀ t₀ r p 0) →
      ∀ᵐ z ∂volume.restrict (measureToPointBackwardCylinder x₀ t₀ (3*r/4) p), k+a*M ≤ u z := by
  obtain ⟨β, hβ, hβ1, htest⟩ :=
    exists_backward_lower_iteration_on_backward n hn p hν hΛ a M _ha ha1 hM
  refine ⟨β, hβ, hβ1, ?_⟩
  intro A _ U hU x₀ t₀ r k hr hQ u G hu hfloor hsmall
  have hsub : measureToPointBackwardCylinder x₀ t₀ r p ⊆ measureToPointCylinder x₀ t₀ r p :=
    Set.prod_mono subset_rfl (Ioo_subset_Ioo_right (le_add_of_nonneg_right (Real.rpow_nonneg hr.le _)))
  exact htest A U hU x₀ t₀ r k hr ((closure_mono hsub).trans hQ) u G hu
    (ae_mono (Measure.restrict_mono hsub le_rfl) hfloor) hsmall

end PParabolic.Coefficient.Harnack

end

section

/-! Right-averaged initial traces for expansion of positivity. -/

open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace PParabolic.Coefficient.Continuity

namespace Internal

/-- The iterated real integral of the absolute deviation from the initial slice is less than
`ε * h` for every sufficiently small `h > 0` and each `ε > 0`. If the deviation is integrable
on a right-hand product window, this is the vanishing right-averaged L¹ error. -/
private abbrev Dr8RawRightTrace {n : ℕ} (D : Set (Space n)) (s : ℝ) (u : Space n × ℝ → ℝ) : Prop :=
  ∀ ε > 0, ∃ d > 0, ∀ h : ℝ, 0 < h → h < d →
    (∫ t in Ioo s (s+h), ∫ x in D, |u (x,t)-u (x,s)|) < ε*h

/-- The physical positivity estimate for nonnegative structural weak supersolutions on domains
containing the closed radius-16r cylinder. An integrable initial slice with a raw right trace
and a positive fraction at height M > 0 gives the almost-everywhere bound η*M on the radius-2r
terminal window, with clock `T = c * M^(2-p) * r^p`. -/
private def Dr8PositivityEstimate (n : ℕ) (p : Exponent) (ν Λ α η c lag : ℝ) : Prop :=
  ∀ (A : StructureOperator n), IsPStructure p ν Λ A →
    ∀ (y : Space n) (s M r : ℝ), 0 < M → 0 < r →
    ∀ (U : Set (Space n × ℝ)) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
      IsWeakSupersolutionWith p A U u G →
      let T : ℝ := c * M^(2-p.val) * r^p.val
      closure (cube (16*r) y) ×ˢ Icc s (s+T) ⊆ U →
      (∀ᵐ z ∂volume.restrict (cube (16*r) y ×ˢ Ioo s (s+T)), 0 ≤ u z) →
      Integrable (fun x => u (x,s)) (volume.restrict (cube r y)) →
      Dr8RawRightTrace (cube r y) s u →
      α * (volume (cube r y)).toReal ≤
        volume.real (cube r y ∩ {x | M ≤ u (x,s)}) →
      ∀ᵐ z ∂volume.restrict (cube (2*r) y ×ˢ Ioo (s+lag*T) (s+T)), η*M ≤ u z

/-- The unit-cube positivity estimate for nonnegative structural weak supersolutions on the buffered
cylinder, with an integrable initial slice, raw right trace and an initial fraction at level
one. -/
private def Dr8UnitPositivityEstimate (n : ℕ) (p : Exponent) (ν Λ α η c lag : ℝ) : Prop :=
  ∀ (A : StructureOperator n), IsPStructure p ν Λ A →
    ∀ (U : Set (Space n × ℝ)) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
      IsWeakSupersolutionWith p A U u G →
      closure (cube 16 0) ×ˢ Icc 0 c ⊆ U →
      (∀ᵐ z ∂volume.restrict (cube 16 0 ×ˢ Ioo 0 c), 0 ≤ u z) →
      Integrable (fun x => u (x,0)) (volume.restrict (cube 1 0)) →
      Dr8RawRightTrace (cube 1 0) 0 u →
      α * (volume (cube (n := n) 1 0)).toReal ≤
        volume.real (cube 1 0 ∩ {x | 1 ≤ u (x,0)}) →
      ∀ᵐ z ∂volume.restrict (cube 2 0 ×ˢ Ioo (lag*c) c), η ≤ u z

open Equation.LocalEnergy.Scaling (affineSpace affineSpaceTime affineSpaceHomeomorph)
open Equation.Internal.LocalEnergy.Scaling (scaledValue affineTime_preimage_Ioo ae_affineSpaceTime_iff)

open Regularity.Internal.LocalEnergy.Weak (affine_l1_trace_limit affineSpace_volume_image)

/-- The positivity property with a gain, positive clock coefficient and a terminal lag of the form 1
- ε, with ε in (0, 1). -/
private def Dr8SingularPositivity (n : ℕ) (p : Exponent) (ν Λ α : ℝ) : Prop :=
  ∃ η δ ε : ℝ, η ∈ Ioo 0 1 ∧ δ ∈ Ioo 0 1 ∧ ε ∈ Ioo 0 1 ∧
    Dr8PositivityEstimate n p ν Λ α η δ (1-ε)

end Internal

end PParabolic.Coefficient.Continuity

end

section

/-! Expansion of positivity on the singular intrinsic time scale. -/

section SingularPositivity

open Set MeasureTheory
open scoped ENNReal

/- The singular forward positivity proof first obtains a backward receiver on a segment of the
logarithmic clock. The physical-slice and short forward-window estimates below
carry its floor to the end of the original time window. -/
namespace PParabolic.Coefficient.Continuity.Internal

open Equation.LocalEnergy.Scaling
open Equation.Internal.LocalEnergy.Scaling (scaledValue affineTime_preimage_Ioo ae_affineSpaceTime_iff)

open Regularity.Internal.LocalEnergy.Weak (intrinsic_affine_jacobian)
open Regularity.LocalEnergy.Degenerate (measureToPointCylinder)

open Regularity.Internal.LocalEnergy.Degenerate

private theorem affine_time_only_zero (n : ℕ) :
    affineSpace (0 : Space n) 1 = id := by
  funext x
  simp [affineSpace]

private theorem affine_time_only_preimage_volume {n : ℕ} (b : ℝ) {s : ℝ} (hs : 0 < s)
    (E : Set (Space n × ℝ)) :
    volume (affineSpaceTime 0 b 1 s ⁻¹' E) = ENNReal.ofReal s⁻¹ * volume E := by
  have h := intrinsic_affine_jacobian (univ : Set (Space n × ℝ)) 0 1 s b one_pos hs
  simp only [preimage_univ, Measure.restrict_univ, one_pow, one_mul] at h
  have hp := (affineSpaceTimeEquiv (0 : Space n) b one_pos hs).map_apply (μ := volume) E
  rw [coe_affineSpaceTimeEquiv, h, Measure.smul_apply, smul_eq_mul] at hp
  exact hp.symm

/-- In dimension at least two, a nonnegative structural weak supersolution on the radius-sixteen
cube for positive times has a lower bound k/2 almost everywhere on the radius-four cube over the
specified terminal portion of the segment, provided the radius-eight sublevel measure is small
and the segment fits the intrinsic clock. -/
private theorem exists_log_segment_receiver (n : ℕ) (hn : 2 ≤ n) (p : Exponent) {ν Λ : ℝ}
    (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ β : ℝ, 0 < β ∧ β < 1 ∧
      ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
        (w : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
        IsWeakSupersolutionWith p A (cube 16 0 ×ˢ Ioi (0 : ℝ)) w G →
        (∀ᵐ z ∂volume.restrict (cube 16 0 ×ˢ Ioi (0 : ℝ)), 0 ≤ w z) →
        ∀ (a b k : ℝ), 0 < a → 0 < k →
          k^(2-p.val)/2 ≤ b-a → b-a ≤ k^(2-p.val) →
          volume.real {z ∈ cube (n := n) 8 0 ×ˢ Ioo a b | w z < k} ≤
            β * (b-a) * volume.real (cube (n := n) 8 0) →
          ∀ᵐ z ∂volume.restrict
            (cube (n := n) 4 0 ×ˢ
              Ioo (b- (k^(2-p.val)/(2*(8:ℝ)^p.val))*(6:ℝ)^p.val) b),
            k/2 ≤ w z := by
  let R : ℝ := (8:ℝ)^p.val
  have hR : 0 < R := by dsimp [R]; positivity
  let c : ℝ := 1/(2*R)
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨β, hβ, hβ₁, hreceive⟩ :=
    Harnack.dr8_exists_backward_lower_iteration n hn p (mul_pos hc hν) (mul_pos hc hΛ)
      (1/2) 1 (by norm_num) (by norm_num) one_pos
  refine ⟨β/2, half_pos hβ, by linarith, ?_⟩
  intro A hA w G hw hw₀ a b k ha hk hab hab' hlow
  let K := k^(2-p.val)
  have hK : 0 < K := Real.rpow_pos_of_pos hk _
  let s := K/(2*R)
  have hs : 0 < s := div_pos hK (mul_pos (by norm_num) hR)
  have hsR : s*R = K/2 := by dsimp [s]; field_simp
  have hs₂R : s*(2*R) = K := by linarith only [hsR]
  let z₀ : Space n × ℝ := (0,b)
  let Φ := affineSpaceTime (0 : Space n) b 1 s
  let V := cube (n := n) 16 0 ×ˢ Ioi (0 : ℝ)
  let B := positiveTimedAffineOperator p A z₀ 1 k s one_pos hk hs
  let v := scaledValue (0 : Space n) b 1 s k w
  let H := scaledGradient (0 : Space n) b 1 s k G
  have hΦ (z : Space n × ℝ) : Φ z = (z.1, b+s*z.2) := by
    change (affineSpace 0 1 z.1, _) = _
    rw [affine_time_only_zero]
    rfl
  have hmult : positiveAffineTimeMultiplier p 1 k s one_pos hk hs = c := by
    change s / (K * (1:ℝ)^p.val) = c
    rw [Real.one_rpow, mul_one]
    dsimp only [s, c]
    field_simp
  have hB : IsPStructure p (c*ν) (c*Λ) B := by
    simpa only [hmult] using
      isPStructure_timedAffineOperator (p := p) (A := A) (ν := ν) (Λ := Λ) z₀ one_pos hk hs
  have hv : IsWeakSupersolutionWith p B (Φ ⁻¹' V) v H := by
    have hz : positiveAffineSource z₀ 1 k s (0 : Space n × ℝ → ℝ) one_pos hk hs = 0 := by
      funext z
      exact mul_zero _
    simpa only [hz] using (isWeakSupersolutionWith_affine_iff
      (p := p) (A := A) (ν := ν) (Λ := Λ) z₀ one_pos hk hs).mpr hw
  have hnonneg : ∀ᵐ z ∂volume.restrict (Φ ⁻¹' V), 0 ≤ v z := by
    have hj := intrinsic_affine_jacobian V (0 : Space n) 1 s b one_pos hs
    have ht := (affineSpaceTimeEquiv (0 : Space n) b one_pos hs).measurableEmbedding.ae_map_iff
      (μ := volume.restrict (Φ ⁻¹' V)) (p := fun z => 0 ≤ w z)
    have hmap : Measure.map Φ (volume.restrict (Φ ⁻¹' V)) =
        ENNReal.ofReal s⁻¹ • volume.restrict V := by
      simpa only [one_pow, one_mul] using hj
    rw [coe_affineSpaceTimeEquiv, hmap] at ht
    have hh := ht.mp ((Measure.ae_ennreal_smul_measure_iff (by positivity)).mpr hw₀)
    exact hh.mono fun z hz => mul_nonneg (inv_nonneg.mpr hk.le) hz
  let Q := measureToPointCylinder (0 : Space n) 0 8 p
  let Qb := measureToPointBackwardCylinder (0 : Space n) 0 8 p
  have hQ : closure Q ⊆ Φ ⁻¹' V := by
    change closure (measureToPointBackwardCube (0 : Space n) 8 ×ˢ Ioo (0-R) (0+R)) ⊆ Φ ⁻¹' V
    rw [closure_prod_eq, measureToPointBackwardCube_closure _ (by norm_num : (0:ℝ)<8),
      closure_Ioo (ne_of_lt (by linarith : 0-R < 0+R))]
    intro z hz
    rw [mem_preimage, hΦ]
    refine ⟨fun i => (hz.1 i).trans_lt (by norm_num), ?_⟩
    change 0 < b+s*z.2
    have ht := mul_le_mul_of_nonneg_left hz.2.1 hs.le
    rw [mul_sub, mul_zero, hsR] at ht
    linarith only [ht, ha, hab]
  have hQb : Qb = measureToPointBackwardNestedCylinder (0 : Space n) 0 8 p 0 := by
    simp [Qb, measureToPointBackwardCylinder, measureToPointBackwardNestedCylinder,
      measureToPointBackwardRadius]
    norm_num
  let E := {z ∈ cube (n := n) 8 0 ×ˢ Ioo a b | w z < k}
  have hpre : measureToPointBackwardLowSet (0 : Space n) 0 8 p v 0 1 (1/2) 0 ⊆
      Φ ⁻¹' E := by
    intro z hz
    obtain ⟨hzQ, hzv⟩ := hz
    rw [← hQb] at hzQ
    have ht₁ := mul_lt_mul_of_pos_left hzQ.2.1 hs
    have ht₂ := mul_lt_mul_of_pos_left hzQ.2.2 hs
    change s*(0-R) < s*z.2 at ht₁
    rw [mul_sub, mul_zero, hsR] at ht₁
    rw [mul_zero] at ht₂
    have hvz : k⁻¹ * w (Φ z) < 1 := by
      change k⁻¹ * w (Φ z) < _ at hzv
      simpa only [measureToPointBackwardLevel, pow_zero,
        div_one, mul_one, zero_add, add_sub_cancel] using hzv
    have hkz := (div_lt_iff₀ hk).mp (by rwa [div_eq_inv_mul] : w (Φ z) / k < 1)
    refine ⟨?_, by simpa only [one_mul] using hkz⟩
    rw [hΦ]
    exact ⟨hzQ.1, by constructor <;> linarith only [ht₁, ht₂, hab]⟩
  have hV8 : volume (cube (n := n) 8 0) = ENNReal.ofReal ((16:ℝ)^n) := by
    change volume (measureToPointBackwardCube (0 : Space n) 8) = _
    rw [measureToPointBackwardCube_volume _ (by norm_num : (0:ℝ) ≤ 8)]
    norm_num
  have hEfin : volume E ≠ ⊤ := by
    apply measure_ne_top_of_subset (show E ⊆ cube (n := n) 8 0 ×ˢ Ioo a b from fun _ hz => hz.1)
    rw [Measure.volume_eq_prod, Measure.prod_prod, hV8, Real.volume_Ioo]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hmeasure : volume (measureToPointBackwardLowSet (0 : Space n) 0 8 p v 0 1 (1/2) 0) ≤
      ENNReal.ofReal β * volume Qb := by
    have hvol : volume Qb = ENNReal.ofReal ((16:ℝ)^n * R) := by
      dsimp only [Qb]
      rw [measureToPointBackwardCylinder_volume p _ _ (by norm_num : (0:ℝ)≤8)]
      norm_num [R]
    have hlow' : volume E ≤ ENNReal.ofReal (β / 2 * K * (16:ℝ)^n) := by
      rw [← ENNReal.ofReal_toReal hEfin]
      apply ENNReal.ofReal_le_ofReal
      rw [show (16:ℝ)^n = volume.real (cube (n := n) 8 0) by
        rw [measureReal_def, hV8, ENNReal.toReal_ofReal (by positivity)]]
      exact hlow.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hab' (half_pos hβ).le) ENNReal.toReal_nonneg)
    calc
      _ ≤ volume (Φ ⁻¹' E) := measure_mono hpre
      _ = ENNReal.ofReal s⁻¹ * volume E := affine_time_only_preimage_volume b hs E
      _ ≤ ENNReal.ofReal s⁻¹ * ENNReal.ofReal (β / 2 * K * (16:ℝ)^n) :=
        by gcongr
      _ = ENNReal.ofReal β * volume Qb := by
        rw [hvol, ← ENNReal.ofReal_mul (inv_nonneg.mpr hs.le), ← ENNReal.ofReal_mul hβ.le]
        congr 1
        apply (inv_mul_eq_iff_eq_mul₀ hs.ne').mpr
        rw [show s * (β * ((16:ℝ)^n * R)) = (s*R) * (β*(16:ℝ)^n) by ring, hsR]
        ring
  have hresult := hreceive B (Φ ⁻¹' V) hv.1.isOpen 0 0 8 0 (by norm_num) hQ v H hv
    (ae_mono (Measure.restrict_mono (subset_closure.trans hQ) le_rfl) hnonneg)
    (by simpa only [← hQb] using hmeasure)
  have hsmall : (cube (n := n) 4 0 ×ˢ Ioo (0-(6:ℝ)^p.val) 0) ⊆
      measureToPointBackwardCylinder (0 : Space n) 0 (3*8/4) p := by
    norm_num only [show (3:ℝ)*8/4 = 6 by norm_num]
    exact Set.prod_mono (fun _ hz i => (hz i).trans_le (by norm_num)) Subset.rfl
  have hρ : affineSpace (0 : Space n) 1 ⁻¹' cube 4 0 = cube 4 0 := by
    rw [affine_time_only_zero, preimage_id]
  have hτ : affineTime b s ⁻¹' Ioo (b-s*(6:ℝ)^p.val) b = Ioo (0-(6:ℝ)^p.val) 0 := by
    rw [show b-s*(6:ℝ)^p.val = b+s*(0-(6:ℝ)^p.val) by ring,
      show Ioo (b+s*(0-(6:ℝ)^p.val)) b = Ioo (b+s*(0-(6:ℝ)^p.val)) (b+s*0) by ring_nf,
      affineTime_preimage_Ioo b hs]
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  apply (ae_affineSpaceTime_iff (0 : Space n) b one_pos hs _ _ (fun z => k/2 ≤ w z)).mp
  rw [hρ, hτ, Measure.prod_restrict, ← Measure.volume_eq_prod]
  filter_upwards [ae_mono (Measure.restrict_mono hsmall le_rfl) hresult] with z hz
  change 0+(1/2)*1 ≤ k⁻¹ * w (Φ z) at hz
  rw [zero_add, mul_one, ← div_eq_inv_mul, le_div_iff₀ hk] at hz
  linarith only [hz]

open Regularity.Internal.Resolutivity.Regularity (segment_low_measure)

/-- Select and receive one level segment from the full logarithmic window.
The set where the raw supersolution is below the level can be arbitrary. -/
private theorem exists_log_window_receiver (n : ℕ) (hn : 2 ≤ n) (p : Exponent) {ν Λ : ℝ}
    (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ β : ℝ, 0 < β ∧ β < 1 ∧
      ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
        (w : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
        IsWeakSupersolutionWith p A (cube 16 0 ×ˢ Ioi (0 : ℝ)) w G →
        (∀ᵐ z ∂volume.restrict (cube 16 0 ×ˢ Ioi (0 : ℝ)), 0 ≤ w z) →
        ∀ (a L k : ℝ), 0 < a → 0 < k → k^(2-p.val) ≤ L →
          volume.real {z ∈ cube (n := n) 8 0 ×ˢ Ioo a (a+L) | w z < k} ≤
            β * L * volume.real (cube (n := n) 8 0) →
          ∃ l b : ℝ, a ≤ l ∧ l < b ∧ b ≤ a+L ∧
            ∀ᵐ z ∂volume.restrict (cube (n := n) 4 0 ×ˢ Ioo l b), k/2 ≤ w z := by
  obtain ⟨β, hβ, hβ₁, hreceive⟩ := exists_log_segment_receiver n hn p hν hΛ
  refine ⟨β, hβ, hβ₁, ?_⟩
  intro A hA w G hw hnonneg a L k ha hk hLen hLow
  let D := cube (n := n) 8 0
  let Q := D ×ˢ Ioo a (a+L)
  let Bad := {z ∈ Q | w z < k}
  let Cover := Q ∩ toMeasurable volume Bad
  have hD₀ : D = Metric.ball (0 : Space n) 8 :=
    Regularity.Internal.Resolutivity.Regularity.dr86Cube_eq_ball (by omega) (by norm_num) _
  have hD : MeasurableSet D := hD₀ ▸ Metric.isOpen_ball.measurableSet
  have hDfin : volume D ≠ ⊤ := hD₀ ▸ Metric.isBounded_ball.measure_lt_top.ne
  have hCover : MeasurableSet Cover :=
    (hD.prod measurableSet_Ioo).inter (measurableSet_toMeasurable _ _)
  have hsub : Bad ⊆ Cover := fun z hz => ⟨hz.1, subset_toMeasurable _ _ hz⟩
  have hCoverVol : volume Cover = volume Bad :=
    le_antisymm ((measure_mono inter_subset_right).trans_eq (measure_toMeasurable _))
      (measure_mono hsub)
  let h := k^(2-p.val)
  have hh : 0 < h := Real.rpow_pos_of_pos hk _
  have hL : 0 < L := hh.trans_le hLen
  obtain ⟨j, hj, hjLow, hdlo, hdhi, hN, _⟩ :=
    segment_low_measure D Cover a L h β hD hDfin hCover inter_subset_left hL hh hβ hLen
      (by rwa [measureReal_def, hCoverVol, ← measureReal_def])
  let N := Nat.ceil (L/h)
  let d := L/(N:ℝ)
  let q := a+(j:ℝ)*d
  let b := a+((j:ℝ)+1)*d
  have hd : 0 < d := div_pos hL (Nat.cast_pos.mpr hN)
  have hq : a ≤ q := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hd.le)
  have hb : b ≤ a+L := by
    have hjN : (j:ℝ)+1 ≤ (N:ℝ) := by exact_mod_cast hj
    have hNd : (N:ℝ)*d = L := mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne')
    dsimp only [b]
    exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right hjN hd.le).trans_eq hNd)
  have hdiff : b-q = d := by dsimp only [b, q]; ring
  have hqLow : volume.real {z ∈ D ×ˢ Ioo q b | w z < k} ≤ β*(b-q)*volume.real D := by
    rw [hdiff]
    have hsub' : {z ∈ D ×ˢ Ioo q b | w z < k} ⊆ Cover ∩ (D ×ˢ Ioo q b) := by
      intro z hz
      have hBad : z ∈ Bad :=
        ⟨⟨hz.1.1, hq.trans_lt hz.1.2.1, hz.1.2.2.trans_le hb⟩, hz.2⟩
      exact ⟨hsub hBad, hz.1⟩
    have hfin : volume (Cover ∩ (D ×ˢ Ioo q b)) ≠ ⊤ := by
      apply measure_ne_top_of_subset inter_subset_right
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
      exact ENNReal.mul_ne_top hDfin ENNReal.ofReal_ne_top
    exact (measureReal_mono hsub' hfin).trans hjLow
  have hlow := hreceive A w G hw hnonneg q b k (ha.trans_le hq) hk
    (by rw [hdiff]; exact hdlo.le) (by rw [hdiff]; exact hdhi) hqLow
  let s := h/(2*(8:ℝ)^p.val)
  have hs : 0 < s := by dsimp [s]; positivity
  have hs₈ : s*(8:ℝ)^p.val = h/2 := by dsimp [s]; field_simp
  have hs₆ : s*(6:ℝ)^p.val ≤ h/2 :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by norm_num) (by norm_num) p.pos.le)
      hs.le).trans_eq hs₈
  refine ⟨b-s*(6:ℝ)^p.val, b, ?_, ?_, hb, hlow⟩
  · have hg : h/2 ≤ b-q := by rw [hdiff]; exact hdlo.le
    linarith only [hs₆, hq, hg]
  · exact sub_lt_self _ (mul_pos hs (by positivity))

public theorem _root_.PParabolic.Coefficient.Internal.exists_log_window_receiver (n : ℕ) (hn : 2 ≤ n) (p : Exponent) {ν Λ : ℝ}
    (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ β : ℝ, 0 < β ∧ β < 1 ∧
      ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
        (w : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
        IsWeakSupersolutionWith p A (cube 16 0 ×ˢ Ioi (0 : ℝ)) w G →
        (∀ᵐ z ∂volume.restrict (cube 16 0 ×ˢ Ioi (0 : ℝ)), 0 ≤ w z) →
        ∀ (a L k : ℝ), 0 < a → 0 < k → k^(2-p.val) ≤ L →
          volume.real {z ∈ cube (n := n) 8 0 ×ˢ Ioo a (a+L) | w z < k} ≤
            β * L * volume.real (cube (n := n) 8 0) →
          ∃ l b : ℝ, a ≤ l ∧ l < b ∧ b ≤ a+L ∧
            ∀ᵐ z ∂volume.restrict (cube (n := n) 4 0 ×ˢ Ioo l b), k/2 ≤ w z :=
  _root_.PParabolic.Coefficient.Continuity.Internal.exists_log_window_receiver n hn p hν hΛ

end PParabolic.Coefficient.Continuity.Internal

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace PParabolic.Coefficient.Continuity.Internal

open Equation.LocalEnergy.Scaling (affineSpace)
open Equation.Internal.LocalEnergy.Scaling (ae_affineSpace_iff)

open Regularity.Internal.LocalEnergy.Weak (dr86_local_energy_bochner_trace)

private theorem logarithmic_time_nonsingular (s : ℝ) {T : ℝ} (hT : 0 < T) :
    Measure.QuasiMeasurePreserving (fun τ : ℝ => s+T*(1-Real.exp (-τ))) volume volume := by
  let t (τ : ℝ) := s+T*(1-Real.exp (-τ))
  let J (τ : ℝ) := T * Real.exp (-τ)
  have hJ : Measurable J := by dsimp [J]; fun_prop
  have ht (τ : ℝ) : HasDerivAt t (J τ) τ := by
    have hexp := ((Real.hasDerivAt_exp (-τ)).comp τ (hasDerivAt_neg τ))
    simpa [t, J] using ((hexp.const_sub 1).const_mul T).const_add s
  have hpos (τ : ℝ) : 0 < J τ := mul_pos hT (Real.exp_pos _)
  have hmono : StrictMono t := strictMono_of_deriv_pos fun τ => (ht τ).deriv ▸ hpos τ
  have hmeas : Measurable t :=
    (continuous_iff_continuousAt.mpr fun τ => (ht τ).continuousAt).measurable
  have hmap : Measure.map t (volume.withDensity (fun τ => ENNReal.ofReal (J τ))) =
      volume.restrict (Set.range t) := by
    simpa only [Set.image_univ, Measure.restrict_univ, ContinuousLinearMap.det_toSpanSingleton,
      abs_of_pos (hpos _)] using
      MeasureTheory.map_withDensity_abs_det_fderiv_eq_addHaar volume
        (MeasurableSet.univ : MeasurableSet (Set.univ : Set ℝ)).nullMeasurableSet
        (fun τ _ => (ht τ).hasDerivWithinAt.hasFDerivWithinAt) hmono.injective.injOn
  have habs := (withDensity_absolutelyContinuous' (μ := (volume : Measure ℝ)) hJ.ennreal_ofReal.aemeasurable
    (Filter.Eventually.of_forall fun τ => (ENNReal.ofReal_pos.mpr (hpos τ)).ne')).map hmeas
  rw [hmap] at habs
  exact ⟨hmeas, habs.trans Measure.absolutelyContinuous_restrict⟩

private theorem affine_space_preimage_cube {n : ℕ} (y : Space n) {r : ℝ}
    (hr : 0 < r) (R : ℝ) :
    affineSpace y r ⁻¹' cube (r*R) y = cube R 0 := by
  ext x
  change (∀ i, |(y+r • x) i-y i| < r*R) ↔ (∀ i, |x i-(0 : Space n) i| < R)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left, Pi.zero_apply, sub_zero,
    abs_mul, abs_of_pos hr, mul_lt_mul_iff_right₀ hr]

/-- Select a good physical bottom inside a logarithmic receiving segment.
The weak data are used only to obtain energy and the one-sided L¹ trace. -/
private theorem exists_log_segment_physical_slice {n : ℕ} (hn : 1 ≤ n) {p : Exponent}
    {A : StructureOperator n} {U : Set (Space n × ℝ)}
    {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hu : IsWeakSupersolutionWith p A U u G)
    (y : Space n) {s T r M k a b : ℝ}
    (hT : 0 < T) (hr : 0 < r) (hM : 0 < M) (ha : 0 < a) (hab : a < b)
    (hroom : closure (cube (4*r) y) ×ˢ Icc s (s+T) ⊆ U)
    (hfloor : ∀ᵐ z ∂volume.restrict (cube (n := n) 4 0 ×ˢ Ioo a b),
      k ≤ M⁻¹*Real.exp (z.2/(2-p.val)) *
        u (y+r • z.1,s+T*(1-Real.exp (-z.2)))) :
    ∃ τ ∈ Ioo a b, let t := s+T*(1-Real.exp (-τ))
      t ∈ Ioo s (s+T) ∧
      (∀ᵐ x ∂volume.restrict (cube (4*r) y), M*Real.exp (-τ/(2-p.val))*k ≤ u (x,t)) ∧
      Integrable (fun x => u (x,t)) (volume.restrict (cube (4*r) y)) ∧
      Tendsto (fun h : ℝ => (ENNReal.ofReal h)⁻¹ * ∫⁻ v in Ioo 0 h,
        eLpNorm (fun x => u (x,t+v)-u (x,t)) 1 (volume.restrict (cube (4*r) y)))
        (𝓝[>] 0) (𝓝 0) := by
  let D := cube (4*r) y
  let t (τ : ℝ) := s+T*(1-Real.exp (-τ))
  have hD : D = Metric.ball y (4*r) :=
    Regularity.Internal.Resolutivity.Regularity.dr86Cube_eq_ball hn (by positivity) _
  have hDb : Bornology.IsBounded D := hD ▸ Metric.isBounded_ball
  have hDo : IsOpen D := hD ▸ Metric.isOpen_ball
  have hs : s < s+T := lt_add_of_pos_right _ hT
  have hclosure : closure (spaceTimeCylinder D s (s+T)) = closure D ×ˢ Icc s (s+T) := by
    rw [spaceTimeCylinder, closure_prod_eq, closure_Ioo hs.ne]
  have hcompact : IsCompact (closure (spaceTimeCylinder D s (s+T))) := by
    rw [hclosure]
    exact hDb.isCompact_closure.prod isCompact_Icc
  have hE := hu.1.coherent.2 D hDo s (s+T) hs hcompact (hclosure ▸ hroom)
  obtain ⟨F, _, hF, htrace, _, _⟩ := dr86_local_energy_bochner_trace p D hDb s (s+T) u G hE
  have htmem (τ : ℝ) (hp : 0 < τ) : t τ ∈ Ioo s (s+T) := by
    have he := Real.exp_pos (-τ)
    have he' := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hp)
    dsimp only [t]
    exact ⟨lt_add_of_pos_right _ (mul_pos hT (sub_pos.mpr he')),
      add_lt_add_of_le_of_lt le_rfl (mul_lt_of_lt_one_right hT (sub_lt_self _ he))⟩
  have hgood := hF.and htrace
  have hall := (ae_restrict_iff' measurableSet_Ioo).mp hgood
  have hτ := ae_mono (Measure.restrict_le_self (μ := volume) (s := Ioo a b)) ((logarithmic_time_nonsingular s hT).ae hall)
  have hfloor' : ∀ᵐ τ ∂volume.restrict (Ioo a b),
      ∀ᵐ x ∂volume.restrict (cube (n := n) 4 0),
        k ≤ M⁻¹ * Real.exp (τ/(2-p.val)) * u (y+r • x,t τ) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hfloor
    exact Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hfloor)
  have hpick : ∀ᵐ τ ∂volume.restrict (Ioo a b), τ ∈ Ioo a b ∧
      ((F (t τ) : Space n → ℝ) =ᵐ[volume.restrict D] fun x => u (x,t τ)) ∧
      Tendsto (fun h : ℝ => (ENNReal.ofReal h)⁻¹ * ∫⁻ v in Ioo 0 h,
        eLpNorm (fun x => u (x,t τ+v)-u (x,t τ)) 1 (volume.restrict D)) (𝓝[>] 0) (𝓝 0) ∧
      (∀ᵐ x ∂volume.restrict (cube (n := n) 4 0),
        k ≤ M⁻¹ * Real.exp (τ/(2-p.val)) * u (y+r • x,t τ)) := by
    filter_upwards [hτ, ae_restrict_mem measurableSet_Ioo, hfloor'] with τ hh hmem hf
    obtain ⟨hFτ, htr⟩ := hh (htmem τ (ha.trans hmem.1))
    refine ⟨hmem, hFτ, htr.2.1.congr' ?_, hf⟩
    filter_upwards [self_mem_nhdsWithin] with h hh
    rw [ENNReal.ofReal_inv_of_pos (show 0 < h from hh)]
  have hμ : volume.restrict (Ioo a b) ≠ 0 := by
    intro hz
    have hz' := congrArg (fun μ : Measure ℝ => μ univ) hz
    apply hab.not_ge
    change volume.restrict (Ioo a b) univ = 0 at hz'
    simpa only [Measure.restrict_apply_univ, Real.volume_Ioo, ENNReal.ofReal_eq_zero, sub_nonpos] using hz'
  let : NeZero (volume.restrict (Ioo a b)) := ⟨hμ⟩
  obtain ⟨τ, hτmem, hFτ, htr, hf⟩ := hpick.exists
  refine ⟨τ, hτmem, htmem τ (ha.trans hτmem.1), ?_, (memLp_one_iff_integrable.mp (Lp.memLp (F (t τ)))).congr hFτ, htr⟩
  have hDpre : affineSpace y r ⁻¹' D = cube (n := n) 4 0 := by
    rw [show D = cube (r*4) y by dsimp [D]; rw [mul_comm], affine_space_preimage_cube y hr]
  apply (ae_affineSpace_iff y hr D _).mp
  rw [hDpre]
  filter_upwards [hf] with x hx
  change M*Real.exp (-τ/(2-p.val))*k ≤ u (y+r • x,t τ)
  have hv : 0 < M * Real.exp (-τ/(2-p.val)) := mul_pos hM (Real.exp_pos _)
  have hc : M * Real.exp (-τ/(2-p.val)) * (M⁻¹ * Real.exp (τ/(2-p.val))) = 1 := by
    rw [show -τ/(2-p.val) = -(τ/(2-p.val)) by ring, Real.exp_neg]
    field_simp
  simpa only [← mul_assoc, hc, one_mul] using mul_le_mul_of_nonneg_left hx hv.le

public theorem _root_.PParabolic.Coefficient.Internal.exists_log_segment_physical_slice {n : ℕ} (hn : 1 ≤ n) {p : Exponent}
    {A : StructureOperator n} {U : Set (Space n × ℝ)}
    {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hu : IsWeakSupersolutionWith p A U u G)
    (y : Space n) {s T r M k a b : ℝ}
    (hT : 0 < T) (hr : 0 < r) (hM : 0 < M) (ha : 0 < a) (hab : a < b)
    (hroom : closure (cube (4*r) y) ×ˢ Icc s (s+T) ⊆ U)
    (hfloor : ∀ᵐ z ∂volume.restrict (cube (n := n) 4 0 ×ˢ Ioo a b),
      k ≤ M⁻¹*Real.exp (z.2/(2-p.val)) *
        u (y+r • z.1,s+T*(1-Real.exp (-z.2)))) :
    ∃ τ ∈ Ioo a b, let t := s+T*(1-Real.exp (-τ))
      t ∈ Ioo s (s+T) ∧
      (∀ᵐ x ∂volume.restrict (cube (4*r) y), M*Real.exp (-τ/(2-p.val))*k ≤ u (x,t)) ∧
      Integrable (fun x => u (x,t)) (volume.restrict (cube (4*r) y)) ∧
      Tendsto (fun h : ℝ => (ENNReal.ofReal h)⁻¹ * ∫⁻ v in Ioo 0 h,
        eLpNorm (fun x => u (x,t+v)-u (x,t)) 1 (volume.restrict (cube (4*r) y)))
        (𝓝[>] 0) (𝓝 0) :=
  _root_.PParabolic.Coefficient.Continuity.Internal.exists_log_segment_physical_slice hn hu y hT hr hM ha hab hroom hfloor

end PParabolic.Coefficient.Continuity.Internal

namespace PParabolic.Coefficient.Continuity.Internal

/-- Superlevel density on the logarithmic window after normalizing the
initial amplitude and radius to one. -/
private theorem logarithmic_donor_density {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (hp : p.val < 2)
    (u : Space n × ℝ → ℝ) {T L ell β τ₀ S : ℝ} (hT : 0 < T)
    (hell : 0 < ell) (hellL : ell ≤ L) (hβ : 0 < β) (hτ₀ : 0 < τ₀)
    (hDonor : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ENNReal.ofReal β * volume (cube (n := n) 4 0) ≤
        volume {x ∈ cube (n := n) 4 0 | L < u (x,t)}) :
    let k₀ := ell * Real.exp (τ₀/(2-p.val))
    let w (z : Space n × ℝ) := Real.exp (z.2/(2-p.val))*u (z.1,T*(1-Real.exp (-z.2)))
    ∀ᵐ τ ∂volume.restrict (Ioo τ₀ (τ₀+S)),
      (β * volume.real (cube (n := n) 4 0) / volume.real (cube (n := n) 8 0)) *
          volume.real (cube (n := n) 8 0) ≤
        volume.real {x ∈ cube (n := n) 8 0 | k₀ < w (x,τ)} := by
  intro k₀ w
  let D := cube (n := n) 4 0
  let E := cube (n := n) 8 0
  let t (τ : ℝ) := T * (1-Real.exp (-τ))
  have hD : D = Metric.ball (0 : Space n) 4 :=
    Regularity.Internal.Resolutivity.Regularity.dr86Cube_eq_ball hn (by norm_num) _
  have hE : E = Metric.ball (0 : Space n) 8 :=
    Regularity.Internal.Resolutivity.Regularity.dr86Cube_eq_ball hn (by norm_num) _
  have hEfin : volume E ≠ ⊤ := hE ▸ Metric.isBounded_ball.measure_lt_top.ne
  have hEpos : 0 < volume.real E := by
    rw [measureReal_def, hE]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos volume _ (by norm_num)).ne'
      Metric.isBounded_ball.measure_lt_top.ne
  have hsubset : D ⊆ E := fun x hx i => (hx i).trans_le (by norm_num)
  have ht : Measure.QuasiMeasurePreserving t volume volume := by
    simpa only [zero_add] using logarithmic_time_nonsingular 0 hT
  have hDae := ht.ae ((ae_restrict_iff' measurableSet_Ioo).mp hDonor)
  filter_upwards [ae_mono (Measure.restrict_le_self (μ := volume) (s := Ioo τ₀ (τ₀+S))) hDae,
    ae_restrict_mem measurableSet_Ioo] with τ hdτ hmem
  have hτ : 0 < τ := hτ₀.trans hmem.1
  have hexp : 0 < Real.exp (-τ) := Real.exp_pos _
  have hexp₁ : Real.exp (-τ) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hτ)
  have hmass := hdτ ⟨mul_pos hT (sub_pos.mpr hexp₁),
    mul_lt_of_lt_one_right hT (sub_lt_self _ hexp)⟩
  have hmono : Real.exp (τ₀/(2-p.val)) ≤ Real.exp (τ/(2-p.val)) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hmem.1.le (sub_nonneg.mpr hp.le))
  have hlevel : {x ∈ D | L < u (x,t τ)} ⊆ {x ∈ E | k₀ < w (x,τ)} := by
    intro x hx
    refine ⟨hsubset hx.1, ?_⟩
    exact (mul_le_mul_of_nonneg_left hmono hell.le).trans_lt
      (mul_lt_mul_of_pos_right (hellL.trans_lt hx.2) (Real.exp_pos _)) |>.trans_eq (mul_comm _ _)
  have horder := hmass.trans (measure_mono hlevel)
  have hf : volume {x ∈ E | k₀ < w (x,τ)} ≠ ⊤ :=
    measure_ne_top_of_subset (fun x hx => hx.1) hEfin
  have hreal := ENNReal.toReal_mono hf horder
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hβ.le] at hreal
  change β * volume.real D / volume.real E * volume.real E ≤ _
  rw [div_mul_cancel₀ _ hEpos.ne']
  exact hreal

public theorem _root_.PParabolic.Coefficient.Internal.logarithmic_donor_density {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (hp : p.val < 2)
    (u : Space n × ℝ → ℝ) {T L ell β τ₀ S : ℝ} (hT : 0 < T)
    (hell : 0 < ell) (hellL : ell ≤ L) (hβ : 0 < β) (hτ₀ : 0 < τ₀)
    (hDonor : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ENNReal.ofReal β * volume (cube (n := n) 4 0) ≤
        volume {x ∈ cube (n := n) 4 0 | L < u (x,t)}) :
    let k₀ := ell * Real.exp (τ₀/(2-p.val))
    let w (z : Space n × ℝ) := Real.exp (z.2/(2-p.val))*u (z.1,T*(1-Real.exp (-z.2)))
    ∀ᵐ τ ∂volume.restrict (Ioo τ₀ (τ₀+S)),
      (β * volume.real (cube (n := n) 4 0) / volume.real (cube (n := n) 8 0)) *
          volume.real (cube (n := n) 8 0) ≤
        volume.real {x ∈ cube (n := n) 8 0 | k₀ < w (x,τ)} :=
  _root_.PParabolic.Coefficient.Continuity.Internal.logarithmic_donor_density hn p hp u hT hell hellL hβ hτ₀ hDonor

end PParabolic.Coefficient.Continuity.Internal

open Set Filter MeasureTheory
open scoped ENNReal Topology ContDiff InnerProductSpace

namespace PParabolic.Coefficient.Harnack

open Propagation (dr8Deficit dr8DeficitGradient dr8WeightedSliceMoment dr8WeightedGradientMoment dr8CutoffError)
open Equation.LocalEnergy.Weak (HasEnergyOn cylinderMeasure)

namespace Internal

/-- In dimension at least two, bound the weighted deficit energy of a structural weak supersolution
with an energy profile and a lower bound on a slab over a bounded open base. The smooth
compactly supported spatial cutoff takes values in [0, 1], and the right-averaged weighted
initial deficit tends to zero. -/
private theorem exists_deficit_energy_of_zero_average (n : ℕ) (hn : 2 ≤ n) (p : Exponent)
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
      (D : Set (Space n)) (s t k M : ℝ) (u : Space n × ℝ → ℝ)
      (G : Space n × ℝ → HilbertVec n) (η : Space n → ℝ),
      IsOpen D → Bornology.IsBounded D → s < t →
      IsWeakSupersolutionWith p A (spaceTimeCylinder D s t) u G →
      HasEnergyOn p D s t u G →
      (∀ᵐ z ∂volume.restrict (spaceTimeCylinder D s t), k - M ≤ u z) →
      (hη : ContDiff ℝ ∞ η) → HasCompactSupport η → tsupport η ⊆ D →
      (∀ x, 0 ≤ η x ∧ η x ≤ 1) → 0 ≤ M →
      Tendsto (fun c : ℝ => (ENNReal.ofReal (c-s))⁻¹ *
        ∫⁻ a in Ioo s c, dr8WeightedSliceMoment p D η (dr8Deficit k u) a) (𝓝[>] s) (𝓝 0) →
      essSup (dr8WeightedSliceMoment p D η (dr8Deficit k u)) (volume.restrict (Ioo s t)) +
        dr8WeightedGradientMoment p D s t η (dr8DeficitGradient k u G) ≤
          ENNReal.ofReal C * dr8CutoffError p D s t ⟨η, hη⟩ (dr8Deficit k u) := by
  obtain ⟨C, hC, henergy⟩ := dr8_exists_deficit_energy_after n hn p hν hΛ
  refine ⟨2*C, by positivity, ?_⟩
  intro A _ D s t k M u G η hD hb hst hu hE hfloor hη hcη hsη hη01 hM htrace
  let m := dr8WeightedSliceMoment p D η (dr8Deficit k u)
  let W := dr8CutoffError p D s t ⟨η, hη⟩ (dr8Deficit k u)
  let g := fun z : Space n × ℝ => ‖η z.1‖ₑ ^ p.val * ‖dr8DeficitGradient k u G z‖ₑ ^ p.val
  let B := ENNReal.ofReal C * W
  have hlim : Tendsto (fun a : ℝ => ENNReal.ofReal C *
      ((ENNReal.ofReal (a-s))⁻¹ * (∫⁻ r in Ioo s a, m r) + W)) (𝓝[>] s) (𝓝 B) := by
    simpa only [B, zero_add] using
      ENNReal.Tendsto.const_mul (htrace.add_const W) (a := ENNReal.ofReal C)
        (Or.inr ENNReal.ofReal_ne_top)
  have hcBound (c : ℝ) (hsc : s < c) (hct : c < t) :
      essSup m (volume.restrict (Ioo c t)) + ∫⁻ z in spaceTimeCylinder D c t, g z ≤ B := by
    apply ge_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hsc).filter_mono nhdsWithin_le_nhds] with a ha hac
    have ha' : s < a := ha
    have hac' : a < c := hac
    have hsct : Ioo c t ⊆ Ioo a t := Ioo_subset_Ioo_left hac'.le
    exact (add_le_add (essSup_mono_measure' (Measure.restrict_mono hsct le_rfl))
      (lintegral_mono_set (Set.prod_mono Subset.rfl hsct))).trans
      (henergy A D s a t k M u G η hD hb ha' (hac'.trans hct) hu hE hfloor hη hcη hsη hη01 hM)
  let c (j : ℕ) : ℝ := s + (t-s)/((j:ℝ)+2)
  have hsc (j : ℕ) : s < c j := lt_add_of_pos_right _ (div_pos (sub_pos.mpr hst) (by positivity))
  have hct (j : ℕ) : c j < t := by
    have hden : 1 < (j:ℝ)+2 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have hh := div_lt_self (sub_pos.mpr hst) hden
    dsimp only [c]
    linarith
  have hcAnti : Antitone c := by
    intro j l hjl
    have hpos : 0 < (j:ℝ)+2 := by positivity
    have hle : (j:ℝ)+2 ≤ (l:ℝ)+2 := add_le_add_left (by exact_mod_cast hjl) 2
    have hdiv : (t-s)/((j:ℝ)+2) ≥ (t-s)/((l:ℝ)+2) :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr hst.le) hpos hle
    exact add_le_add_right hdiv s
  have hcLim : Tendsto c atTop (𝓝 s) := by
    have hbase : Tendsto (fun j : ℕ => 1/((j:ℝ)+1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hd := hbase.comp (tendsto_add_atTop_nat 1)
    have he := (hd.const_mul (t-s)).const_add s
    simpa [c, Function.comp_def, div_eq_mul_inv, add_assoc, ← one_add_one_eq_two] using he
  have htime : (⋃ j, Ioo (c j) t) = Ioo s t := by
    ext x
    constructor
    · intro hx
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      exact ⟨(hsc j).trans hj.1, hj.2⟩
    · intro hx
      obtain ⟨j, hj⟩ := (hcLim.eventually (Iio_mem_nhds hx.1)).exists
      exact mem_iUnion.mpr ⟨j, hj, hx.2⟩
  have hs : essSup m (volume.restrict (Ioo s t)) ≤ B := by
    apply essSup_le_of_ae_le B
    change ∀ᵐ r ∂volume.restrict (Ioo s t), m r ≤ B
    rw [← htime, ae_restrict_iUnion_iff]
    intro j
    exact (ae_le_essSup (f := m) (μ := volume.restrict (Ioo (c j) t))).mono fun _ hr => hr.trans (le_self_add.trans (hcBound (c j) (hsc j) (hct j)))
  have hg : dr8WeightedGradientMoment p D s t η (dr8DeficitGradient k u G) ≤ B := by
    have hprod : (⋃ j, spaceTimeCylinder D (c j) t) = spaceTimeCylinder D s t := by
      change (⋃ j, D ×ˢ Ioo (c j) t) = D ×ˢ Ioo s t
      rw [← prod_iUnion, htime]
    have hmono : Monotone (fun j => spaceTimeCylinder D (c j) t) :=
      fun j l hjl => Set.prod_mono Subset.rfl (Ioo_subset_Ioo_left (hcAnti hjl))
    change ∫⁻ z in spaceTimeCylinder D s t, g z ≤ B
    rw [← hprod, setLIntegral_iUnion_of_directed _ hmono.directed_le]
    exact iSup_le (fun j => le_add_self.trans (hcBound (c j) (hsc j) (hct j)))
  calc
    _ ≤ B + B := add_le_add hs hg
    _ = _ := by
      dsimp only [B, W]
      rw [← add_mul, ← ENNReal.ofReal_add hC.le hC.le, two_mul]

open FunctionSpaces
open FunctionSpaces.Internal.LocalEnergy.Spatial
  (cutoffPair_mem_zeroTrace cutoffPair_value_ae cutoffPair_gradient_ae)

/-- The sublevel recurrence with a vanishing averaged bottom deficit. -/
private theorem exists_deficit_sublevel_step_of_zero_average (n : ℕ) (hn : 2 ≤ n) (p : Exponent)
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
      (D D' : Set (Space n)) (s t k M d B : ℝ) (u : Space n × ℝ → ℝ)
      (G : Space n × ℝ → HilbertVec n) (η : Space n → ℝ),
      IsOpen D → Bornology.IsBounded D → MeasurableSet D' → D' ⊆ D →
      s < t → 0 < d → 0 ≤ M → 0 ≤ B →
      IsWeakSupersolutionWith p A (spaceTimeCylinder D s t) u G →
      HasEnergyOn p D s t u G →
      (∀ᵐ z ∂volume.restrict (spaceTimeCylinder D s t), k - M ≤ u z) →
      ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ D →
      (∀ x, 0 ≤ η x ∧ η x ≤ 1) →
      (∀ x ∈ D', η x = 1) → (∀ x, ‖smoothSpatialGradient η x‖ ≤ B) →
      Tendsto (fun c : ℝ => (ENNReal.ofReal (c-s))⁻¹ *
        ∫⁻ a in Ioo s c, dr8WeightedSliceMoment p D η (dr8Deficit k u) a) (𝓝[>] s) (𝓝 0) →
      let q := p.val * (n+2)/(n:ℝ)
      let Y := volume {z ∈ spaceTimeCylinder D s t | u z < k}
      let Z := volume {z ∈ spaceTimeCylinder D' s t | u z < k-d}
      ENNReal.ofReal (d^q) * Z ≤ ENNReal.ofReal C *
        (ENNReal.ofReal (M^p.val*B^p.val)*Y)^(1+p.val/(n:ℝ)) := by
  obtain ⟨CE, hCE, hEnergy⟩ := Internal.exists_deficit_energy_of_zero_average n hn p hν hΛ
  obtain ⟨CS, hCS, hSob⟩ := Regularity.Internal.exists_parabolic_sobolev_all_exponents n hn p
  let α := max (p.val/2) 1
  have hα : 1 ≤ α := le_max_right _ _
  have hαp : p.val/2 ≤ α := le_max_left _ _
  let K := (2 : ℝ)^(p.val-1)*(1 + (α)^p.val)
  let P := CE + K*(CE+1)
  have hK : 0 < K := by positivity
  have hP : 0 < P := by positivity
  have hp0 : 0 < p.val := p.pos
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  refine ⟨CS * P^(1+p.val/(n:ℝ)), by positivity, ?_⟩
  intro A _ D D' s t k M d B u G η hD hb hD' hDD hst hd hM hB hu hE hfloor
    hη hcη hsη hη01 hone hgrad htrace q Y Z
  let μx := spatialMeasure D
  let μt := volume.restrict (Ioo s t)
  let μ := cylinderMeasure D s t
  let μ₀ := cylinderMeasure D s t
  let w := dr8Deficit k u
  let H := dr8DeficitGradient k u G
  let X := ENNReal.ofReal (M^p.val*B^p.val)*Y
  let J := dr8WeightedGradientMoment p D s t η H
  let E := dr8CutoffError p D s t ⟨η, hη⟩ w
  have hμ₀ : μ₀ = volume.restrict (spaceTimeCylinder D s t) := Measure.prod_restrict _ _
  have hμ : μ = volume.restrict (spaceTimeCylinder D s t) := Measure.prod_restrict _ _
  have hcut := hEnergy A D s t k M u G η hD hb hst hu hE hfloor hη hcη hsη hη01 hM htrace
  have hwE : HasEnergyOn p D s t w H := by
    have he := HasEnergyOn.Internal.add_const_bounded hb
      (HasEnergyOn.Internal.neg_value_gradient
        (HasEnergyOn.Internal.min_const hD hb hE k)) k
    have h₁ : (fun z => -(min (u z) k) + k) = w := by
      funext z
      rcases le_total (u z) k with hz | hz
      · rw [min_eq_left hz]; simp only [w, dr8Deficit, max_eq_left (sub_nonneg.mpr hz)]; ring
      · rw [min_eq_right hz]; simp only [w, dr8Deficit, max_eq_right (sub_nonpos.mpr hz), neg_add_cancel]
    have h₂ : (fun z => -(if u z < k then G z else 0)) = H := by
      funext z
      by_cases hz : u z < k <;> simp [H, dr8DeficitGradient, hz]
    rw [h₁, h₂] at he
    exact he
  have hw₀ : AEStronglyMeasurable w μ₀ :=
    ((continuous_const.sub continuous_id).max continuous_const :
      Continuous (fun x : ℝ => max (k-x) 0)).comp_aestronglyMeasurable hE.value_memLp.1
  have hwB : ∀ᵐ z ∂μ₀, 0 ≤ w z ∧ w z ≤ M := by
    rw [← hμ₀] at hfloor
    filter_upwards [hfloor] with z hz
    exact ⟨le_max_right _ _, max_le (by linarith) hM⟩
  let low := {z | u z < k}
  have hmeas₀ : MeasurableSet (spaceTimeCylinder D s t) := hD.measurableSet.prod measurableSet_Ioo
  have hmeas : MeasurableSet (spaceTimeCylinder D s t) := hD.measurableSet.prod measurableSet_Ioo
  have hY : μ₀ low = Y := by rw [hμ₀, Measure.restrict_apply' hmeas₀, inter_comm]; rfl
  have hYf : Y ≠ ⊤ := by
    have hfin : volume (spaceTimeCylinder D s t) < ⊤ :=
      (hb.prod (Metric.isBounded_Ioo s t)).measure_lt_top
    exact ne_top_of_le_ne_top hfin.ne (measure_mono (fun _ hz => hz.1))
  have hlowm : NullMeasurableSet low μ₀ :=
    nullMeasurableSet_lt hE.value_memLp.1.aemeasurable aemeasurable_const
  have hmoment (r : ℝ) (hr : 0 < r) :
      ∫⁻ z, ‖w z‖ₑ ^ r ∂μ₀ ≤ ENNReal.ofReal (M^r) * Y := by
    have hpoint : ∀ᵐ z ∂μ₀, ‖w z‖ₑ ^ r ≤ low.indicator (fun _ => ENNReal.ofReal (M^r)) z := by
      filter_upwards [hwB] with z hz
      by_cases h : z ∈ low
      · rw [indicator_of_mem h]
        calc
          ‖w z‖ₑ ^ r ≤ (ENNReal.ofReal M)^r := ENNReal.rpow_le_rpow
            ((Real.enorm_eq_ofReal hz.1).trans_le (ENNReal.ofReal_le_ofReal hz.2)) hr.le
          _ = ENNReal.ofReal (M^r) := ENNReal.ofReal_rpow_of_nonneg hM hr.le
      · have hz' : w z = 0 := max_eq_right (sub_nonpos.mpr (le_of_not_gt h))
        rw [hz', enorm_zero, ENNReal.zero_rpow_of_pos hr, indicator_of_notMem h]
    exact (lintegral_mono_ae hpoint).trans_eq (by rw [lintegral_indicator_const₀ hlowm, hY])
  have hErr : E ≤ ENNReal.ofReal (M^p.val*B^p.val)*Y := by
    change (∫⁻ z in spaceTimeCylinder D s t, ‖w z‖ₑ ^ p.val *
      ‖smoothSpatialGradient η z.1‖ₑ ^ p.val) ≤ _
    rw [← hμ₀]
    calc
      _ ≤ ∫⁻ z, ENNReal.ofReal (B^p.val)*‖w z‖ₑ ^ p.val ∂μ₀ := by
        apply lintegral_mono
        intro z
        change ‖w z‖ₑ ^ p.val * ‖smoothSpatialGradient η z.1‖ₑ ^ p.val ≤
          ENNReal.ofReal (B^p.val) * ‖w z‖ₑ ^ p.val
        rw [mul_comm (ENNReal.ofReal (B^p.val)), ← ENNReal.ofReal_rpow_of_nonneg hB p.pos.le]
        exact mul_le_mul' le_rfl (ENNReal.rpow_le_rpow ((ofReal_norm _).symm.trans_le
          (ENNReal.ofReal_le_ofReal (hgrad z.1))) p.pos.le)
      _ ≤ _ := by
        rw [lintegral_const_mul'' _ (hw₀.enorm.pow_const _)]
        have h := mul_le_mul' (a := ENNReal.ofReal (B^p.val)) le_rfl (hmoment _ p.pos)
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hB _), mul_comm (B^p.val)] at h
        exact h
  have hCe := hcut.trans (mul_le_mul' le_rfl hErr)
  let U := ENNReal.ofReal P * X
  have hJ : J ≤ ENNReal.ofReal CE * X := le_add_self.trans hCe
  have hS : essSup (dr8WeightedSliceMoment p D η w) μt ≤ ENNReal.ofReal CE * X :=
    le_self_add.trans hCe
  let η₀ := fun x => η x^α
  obtain ⟨hη₀, hcη₀, hsη₀, hdη₀⟩ := Propagation.dr8_cutoff_rpow hα hη hcη
  let V := fun z : Space n × ℝ => η₀ z.1 * w z
  let F := fun z : Space n × ℝ => η₀ z.1 • H z + w z • smoothSpatialGradient η₀ z.1
  have hVm : AEStronglyMeasurable V μ :=
    (hη₀.continuous.comp continuous_fst).aestronglyMeasurable.mul hwE.value_memLp.1
  have hFm : AEStronglyMeasurable F μ :=
    ((hη₀.continuous.comp continuous_fst).aestronglyMeasurable.smul hwE.gradient_memLp.1).add
      (hwE.value_memLp.1.smul ((FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient
        hη₀).comp continuous_fst).aestronglyMeasurable)
  have hSm : (essSup (fun r => ∫⁻ x, ‖V (x,r)‖ₑ^(2 : ℝ) ∂μx) μt) ≤ U := by
    have he (r : ℝ) : (∫⁻ x, ‖V (x,r)‖ₑ^(2 : ℝ) ∂μx) ≤ dr8WeightedSliceMoment p D η w r := by
      apply lintegral_mono
      intro x
      dsimp only [V, η₀, dr8WeightedSliceMoment]
      rw [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
        Real.enorm_eq_ofReal (Real.rpow_nonneg (hη01 x).1 _),
        ← ENNReal.ofReal_rpow_of_nonneg (hη01 x).1 (by positivity), ← ENNReal.rpow_mul,
        Real.enorm_eq_ofReal (hη01 x).1, mul_comm]
      exact mul_le_mul' le_rfl (ENNReal.rpow_le_rpow_of_exponent_ge
        (ENNReal.ofReal_le_one.mpr (hη01 x).2) (by linarith))
    exact (essSup_mono_ae (Eventually.of_forall he)).trans (hS.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal
      (le_add_of_nonneg_right (show 0 ≤ K*(CE+1) by positivity))) le_rfl))
  have hGm : (∫⁻ z, ‖F z‖ₑ ^ p.val ∂μ) ≤ U := by
    let g := fun z : Space n × ℝ => ‖η z.1‖ₑ ^ p.val * ‖H z‖ₑ ^ p.val
    let e := fun z : Space n × ℝ => ‖w z‖ₑ ^ p.val * ‖smoothSpatialGradient η z.1‖ₑ ^ p.val
    have hg : AEMeasurable g μ := (((hη.continuous.comp continuous_fst).aestronglyMeasurable.enorm
      (μ := μ)).pow_const _).mul (hwE.gradient_memLp.1.enorm.pow_const _)
    have he : AEMeasurable e μ := (hwE.value_memLp.1.enorm.pow_const _).mul
      (((FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient
        (hη.of_le (by simp))).comp continuous_fst).aestronglyMeasurable.enorm.pow_const _)
    have hKeq : ENNReal.ofReal K =
      (2 : ℝ≥0∞) ^ (p.val - 1) * (1 + ENNReal.ofReal ((α) ^ p.val)) := by
      dsimp only [K]
      rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_nonneg (by norm_num)
        (sub_nonneg.mpr p.one_lt.le), ENNReal.ofReal_ofNat, ENNReal.ofReal_add zero_le_one
        (by positivity), ENNReal.ofReal_one]
    have hpoint : ∀ z, ‖F z‖ₑ ^ p.val ≤ ENNReal.ofReal K * (g z + e z) := by
      intro z
      dsimp only [F, η₀, g, e]
      rw [hdη₀, smul_smul, hKeq]
      exact deficit_cutoff_gradient_bound p hα (hη01 z.1).1 (hη01 z.1).2 (H z) _
    have hi := lintegral_mono (μ := μ) hpoint
    have hm : AEMeasurable (fun z => g z + e z) μ := hg.add he
    rw [lintegral_const_mul'' _ hm, lintegral_add_left' hg] at hi
    have h₁ : (∫⁻ z, g z ∂μ) ≤ ENNReal.ofReal CE * X := hμ.symm ▸ hJ
    have h₂ : (∫⁻ z, e z ∂μ) ≤ X := by
      rw [hμ]
      exact hErr
    apply hi.trans (mul_le_mul' le_rfl (add_le_add h₁ h₂)) |>.trans
    change ENNReal.ofReal K * (ENNReal.ofReal CE * X + X) ≤ ENNReal.ofReal P * X
    have heq : ENNReal.ofReal CE * X + X = ENNReal.ofReal (CE+1) * X := by
      rw [ENNReal.ofReal_add hCE.le zero_le_one, ENNReal.ofReal_one, add_mul, one_mul]
    rw [heq, ← mul_assoc, ← ENNReal.ofReal_mul hK.le]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left hCE.le)) le_rfl
  have hUf : U ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hYf)
  have hFin := hSob D hD hb μt (fun r x => V (x,r)) (fun r x => F (x,r))
    (ae_cutoff_deficit_zero_trace hD hb hwE hη₀ hcη₀ (hsη₀.trans hsη))
    (ne_top_of_le_ne_top hUf hSm)
  rw [← lintegral_prod_symm _ (hVm.enorm.pow_const _),
    ← lintegral_prod_symm _ (hFm.enorm.pow_const _)] at hFin
  have hhigh : (∫⁻ z, ‖V z‖ₑ ^ q ∂μ) ≤ ENNReal.ofReal CS * U^(1+p.val/(n:ℝ)) := by
    apply hFin.trans
    have hexp : 0 ≤ p.val / (n : ℝ) := div_nonneg p.pos.le hnR.le
    rw [ENNReal.rpow_add_of_nonneg _ _ zero_le_one hexp, ENNReal.rpow_one, ← mul_assoc]
    exact mul_le_mul' (mul_le_mul' le_rfl hGm) (ENNReal.rpow_le_rpow hSm hexp)
  let I := {z ∈ spaceTimeCylinder D' s t | u z < k-d}
  have hZ : μ I = Z := by
    have hID : I ⊆ spaceTimeCylinder D s t := fun z hz => ⟨hDD hz.1.1, hz.1.2⟩
    rw [hμ, Measure.restrict_apply' hmeas, inter_eq_left.mpr hID]
  have hIm : NullMeasurableSet I μ := (hD'.prod measurableSet_Ioo).nullMeasurableSet.inter
    (nullMeasurableSet_lt hE.value_memLp.1.aemeasurable aemeasurable_const)
  have hq₀ : 0 ≤ q := div_nonneg (mul_nonneg p.pos.le (by positivity)) hnR.le
  have hpoint : ∀ z, I.indicator (fun _ => ENNReal.ofReal (d^q)) z ≤ ‖V z‖ₑ ^ q := by
    intro z
    by_cases hz : z ∈ I
    · have hδ : d ≤ w z := le_trans (by linarith [hz.2]) (le_max_left _ _)
      have hV : V z = w z := by simp [V, η₀, hone z.1 hz.1.1]
      rw [indicator_of_mem hz, hV, ← ENNReal.ofReal_rpow_of_nonneg hd.le hq₀,
        Real.enorm_eq_ofReal (hd.le.trans hδ)]
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hδ) hq₀
    · rw [indicator_of_notMem hz]
      exact bot_le
  have hlow : ENNReal.ofReal (d^q) * Z ≤ ∫⁻ z, ‖V z‖ₑ ^ q ∂μ := by
    have h := lintegral_mono (μ := μ) hpoint
    rw [lintegral_indicator_const₀ hIm, hZ] at h
    exact h
  refine hlow.trans (hhigh.trans_eq ?_)
  change ENNReal.ofReal CS * (ENNReal.ofReal P * X)^(1+p.val/(n:ℝ)) =
    ENNReal.ofReal (CS * P^(1+p.val/(n:ℝ))) * X^(1+p.val/(n:ℝ))
  have hq' : 0 ≤ 1+p.val/(n:ℝ) := by positivity
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq', ENNReal.ofReal_rpow_of_nonneg hP.le hq',
    ← mul_assoc, ← ENNReal.ofReal_mul hCS.le]

/-- On nested structural supersolution cylinders with a common time interval and vanishing
right-averaged initial deficits, choose a threshold for the first sublevel set. Under the
energy, cutoff and level-spacing hypotheses, if its normalized measure is at most the threshold,
the intersection of all sublevel sets has measure zero. -/
private theorem exists_deficit_sublevel_threshold_of_zero_average (n : ℕ) (hn : 2 ≤ n) (p : Exponent)
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ)
    (M δ K : ℝ) (hM : 0 < M) (hδ : 0 < δ) (hK : 0 < K) :
    ∃ β : ℝ, 0 < β ∧ ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
      (D : ℕ → Set (Space n)) (k : ℕ → ℝ) (s t R : ℝ)
      (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
      (η : ℕ → Space n → ℝ),
      0 < R →
      (∀ j, IsOpen (D j) ∧ Bornology.IsBounded (D j)) →
      (∀ j, D (j+1) ⊆ D j) →
      s < t →
      (∀ j, δ / (2:ℝ)^j ≤ k j - k (j+1)) →
      (∀ j, IsWeakSupersolutionWith p A (spaceTimeCylinder (D j) s t) u G) →
      (∀ j, HasEnergyOn p (D j) s t u G) →
      (∀ j, ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (D j) s t), k j - M ≤ u z) →
      (∀ j, ContDiff ℝ ∞ (η j) ∧ HasCompactSupport (η j) ∧ tsupport (η j) ⊆ D j ∧
        (∀ x, 0 ≤ η j x ∧ η j x ≤ 1) ∧ (∀ x ∈ D (j+1), η j x = 1) ∧
        (∀ x, ‖smoothSpatialGradient (η j) x‖ ≤ K * (2:ℝ)^j / R)) →
      (∀ j, Tendsto (fun c : ℝ => (ENNReal.ofReal (c-s))⁻¹ *
        ∫⁻ a in Ioo s c, dr8WeightedSliceMoment p (D j) (η j) (dr8Deficit (k j) u) a)
          (𝓝[>] s) (𝓝 0)) →
      (volume {z ∈ spaceTimeCylinder (D 0) s t | u z < k 0}).toReal / R^((n:ℝ)+p.val) ≤ β →
      ∀ (S : Set (Space n × ℝ)),
        (∀ j, S ⊆ {z ∈ spaceTimeCylinder (D j) s t | u z < k j}) →
        volume S = 0 := by
  obtain ⟨C, hC, hstep⟩ := exists_deficit_sublevel_step_of_zero_average n hn p hν hΛ
  let q := p.val*(n+2)/(n:ℝ)
  let b := 1+p.val/(n:ℝ)
  let N := (n:ℝ)/p.val
  let L := M^p.val*K^p.val
  let C₀ := C*L^b/δ^q
  let B := (2:ℝ)^(p.val*b+q)
  have hp0 : 0 < p.val := p.pos
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hq : 0 < q := by positivity
  have hb : 0 < b := by positivity
  have hL : 0 < L := by positivity
  have hN : 0 < N := by positivity
  have hC₀ : 0 < C₀ := by positivity
  have hB : 1 < B := by
    simpa only [B, Real.one_rpow] using
      Real.rpow_lt_rpow (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) < 2)
        (show 0 < p.val*b+q by positivity)
  have hβ : 0 < C₀^(-N)*B^(-N^2) := by positivity
  refine ⟨_, hβ, ?_⟩
  intro A _ D k s t R u G η hR hD hDD hst hlevel hu hE hfloor hη htrace hsmall S hS
  let Q (j : ℕ) := spaceTimeCylinder (D j) s t
  let Ys (j : ℕ) := {z ∈ Q j | u z < k j}
  let d := (n:ℝ)+p.val
  let V := R^d
  let Y (j : ℕ) := (volume (Ys j)).toReal / V
  have hRp : 0 < R^p.val := Real.rpow_pos_of_pos hR _
  have hV : 0 < V := Real.rpow_pos_of_pos hR _
  have hscl : (V / R^p.val)^b = V := by
    dsimp only [V]
    rw [← Real.rpow_sub hR, ← Real.rpow_mul hR.le]
    congr 1
    dsimp only [d, b]
    field_simp
    ring
  have hYf (j : ℕ) : volume (Ys j) ≠ ⊤ := by
    have hfin : volume (Q j) < ⊤ :=
      ((hD j).2.prod (Metric.isBounded_Ioo s t)).measure_lt_top
    exact ne_top_of_le_ne_top hfin.ne (measure_mono (fun _ hz => hz.1))
  have hrecur (j : ℕ) : Y (j+1) ≤ C₀ * B^j * Y j^(1+1/N) := by
    let m := (2:ℝ)^j
    have hm : 0 < m := pow_pos (by norm_num) _
    have hd : 0 < δ/m := div_pos hδ hm
    obtain ⟨hsη, hcη, hKη, hη01, hη1, hdη⟩ := hη j
    have h := hstep A (D j) (D (j+1)) s t (k j) M (δ/m) (K*m/R)
      u G (η j) (hD j).1 (hD j).2 (hD (j+1)).1.measurableSet (hDD j)
      hst hd hM.le (by positivity)
      (hu j) (hE j) (hfloor j) hsη hcη hKη hη01 hη1 hdη (htrace j)
    let Z := {z ∈ Q (j+1) | u z < k j - δ/m}
    have hsub : Ys (j+1) ⊆ Z := fun z hz => ⟨hz.1, hz.2.trans_le (by linarith [hlevel j])⟩
    have hbnd : M^p.val*(K*m/R)^p.val ≤ L*m^p.val/R^p.val := by
      rw [Real.div_rpow (mul_nonneg hK.le hm.le) hR.le, Real.mul_rpow hK.le hm.le]
      dsimp only [L]
      ring_nf
      exact le_rfl
    have hYstep : ENNReal.ofReal ((δ/m)^q) * volume (Ys (j+1)) ≤
        ENNReal.ofReal C * (ENNReal.ofReal (L*m^p.val/R^p.val)*volume (Ys j))^b := by
      refine (mul_le_mul' le_rfl (measure_mono hsub)).trans (h.trans ?_)
      exact mul_le_mul' le_rfl (ENNReal.rpow_le_rpow
        (mul_le_mul' (ENNReal.ofReal_le_ofReal hbnd) le_rfl) hb.le)
    have hf : ENNReal.ofReal C * (ENNReal.ofReal (L*m^p.val/R^p.val)*volume (Ys j))^b ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.rpow_ne_top_of_nonneg hb.le (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hYf j)))
    have hr := ENNReal.toReal_mono hf hYstep
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hd.le _),
      ENNReal.toReal_ofReal hC.le, ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal (show 0 ≤ L*m^p.val/R^p.val by positivity)] at hr
    have hrr : (δ/m)^q * Y (j+1) ≤ C * (L*m^p.val*Y j)^b := by
      have he (j : ℕ) : (volume (Ys j)).toReal = Y j * V := (div_mul_cancel₀ _ hV.ne').symm
      rw [he (j+1), he j, ← mul_assoc,
        show L*m^p.val/R^p.val*(Y j*V) = (L*m^p.val*Y j)*(V/R^p.val) by ring,
        Real.mul_rpow (by positivity : 0 ≤ L*m^p.val*Y j) (by positivity), hscl] at hr
      rw [← mul_assoc] at hr
      exact le_of_mul_le_mul_right hr hV
    apply ((le_div_iff₀ (Real.rpow_pos_of_pos hd q)).mpr
      (show Y (j+1) * (δ/m)^q ≤ _ by simpa only [mul_comm] using hrr)).trans_eq
    have hbn : 1+1/N = b := by dsimp only [N, b]; field_simp
    have hmB : m^(p.val*b+q) = B^j := by
      dsimp only [m, B]
      rw [← Real.rpow_natCast (2:ℝ) j, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
        mul_comm (j:ℝ), Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast]
    have hY₀ : 0 ≤ Y j := div_nonneg ENNReal.toReal_nonneg hV.le
    rw [hbn, Real.mul_rpow (by positivity : 0 ≤ L*m^p.val) hY₀,
      Real.mul_rpow hL.le (Real.rpow_nonneg hm.le _), ← Real.rpow_mul hm.le,
      Real.div_rpow hδ.le hm.le, div_div_eq_mul_div]
    calc
      _ = C * L^b * (m^(p.val*b)*m^q) * Y j^b / δ^q := by dsimp only [Y]; ring
      _ = _ := by rw [← Real.rpow_add hm, hmB]; dsimp only [C₀]; ring
  have hLim := (Regularity.Internal.nonlinear_iteration_threshold N C₀ B hN hC₀ hB
    Y (fun _ => div_nonneg ENNReal.toReal_nonneg hV.le) hrecur hsmall).2
  have hZero : (volume S).toReal / V ≤ 0 := ge_of_tendsto hLim
    (Eventually.of_forall fun j => div_le_div_of_nonneg_right
      (ENNReal.toReal_mono (hYf j) (measure_mono (hS j))) hV.le)
  have hz : (volume S).toReal ≤ 0 := by simpa only [zero_mul] using (div_le_iff₀ hV).mp hZero
  exact ((ENNReal.toReal_eq_zero_iff (volume S)).mp (le_antisymm hz ENNReal.toReal_nonneg)).resolve_right
    (ne_top_of_le_ne_top (hYf 0) (measure_mono (hS 0)))

end Internal

end PParabolic.Coefficient.Harnack

namespace PParabolic.Coefficient.Harnack.Internal

open Continuity (cube)
open FunctionSpaces (smoothSpatialGradient)

open Propagation (dr8Deficit dr8WeightedSliceMoment)
open Equation.LocalEnergy.Weak (HasEnergyOn testSpatialGradient)

open Regularity.Internal.LocalEnergy.Degenerate

private theorem tendsto_weighted_deficit_average_of_l1 {n : ℕ} (p : Exponent)
    {D E : Set (Space n)} (hDE : D ⊆ E) {t k : ℝ} (ht : 0 < t) (hk : 0 < k)
    (u : Space n × ℝ → ℝ) (η : Space n → ℝ)
    (hη : ∀ x, 0 ≤ η x ∧ η x ≤ 1) (hDf : volume D ≠ ⊤)
    (hnon : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D 0 t), 0 ≤ u z)
    (hfull : ∀ᵐ x ∂volume.restrict D, k ≤ u (x,0))
    (htrace : Tendsto (fun h : ℝ => (ENNReal.ofReal h)⁻¹ *
      ∫⁻ a in Ioo 0 h, eLpNorm (fun x => u (x,a)-u (x,0)) 1 (volume.restrict E))
      (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun c : ℝ => (ENNReal.ofReal (c-0))⁻¹ *
      ∫⁻ a in Ioo 0 c, dr8WeightedSliceMoment p D η (dr8Deficit k u) a) (𝓝[>] 0) (𝓝 0) := by
  let μ := volume.restrict D
  let τ := volume.restrict (Ioo 0 t)
  let m := dr8WeightedSliceMoment p D η (dr8Deficit k u)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hDf
  let : IsFiniteMeasure τ := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hnon' : ∀ᵐ a ∂τ, ∀ᵐ x ∂μ, 0 ≤ u (x,a) := by
    change ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo 0 t), 0 ≤ u z at hnon
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hnon
    exact Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hnon)
  have hm : ∀ᵐ a ∂τ, m a ≤ ENNReal.ofReal k *
      eLpNorm (fun x => u (x,a)-u (x,0)) 1 (volume.restrict E) := by
    filter_upwards [hnon'] with a ha
    rw [eLpNorm_one_eq_lintegral_enorm]
    apply le_trans _ (mul_le_mul' le_rfl (lintegral_mono' (Measure.restrict_mono hDE le_rfl) le_rfl))
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [ha, hfull] with x hux hfx
    let w := dr8Deficit k u (x,a)
    have hw : 0 ≤ w := le_max_right _ _
    have hwk : w ≤ k := max_le (sub_le_self _ hux) hk.le
    have hwe : w ≤ |u (x,a)-u (x,0)| :=
      max_le ((sub_le_sub_right hfx _).trans (by rw [← neg_sub]; exact neg_le_abs _))
        (abs_nonneg _)
    have hηx : ‖η x‖ₑ ^ p.val ≤ 1 := by
      rw [Real.enorm_eq_ofReal (hη x).1]
      exact ENNReal.rpow_le_one (ENNReal.ofReal_le_one.mpr (hη x).2) p.pos.le
    change ‖w‖ₑ ^ (2:ℝ) * ‖η x‖ₑ ^ p.val ≤ ENNReal.ofReal k * ‖u (x,a)-u (x,0)‖ₑ
    rw [Real.enorm_eq_ofReal hw, ENNReal.rpow_two, ← ENNReal.ofReal_pow hw,
      Real.enorm_eq_ofReal_abs (u (x,a)-u (x,0)), ← ENNReal.ofReal_mul hk.le]
    exact (mul_le_of_le_one_right' hηx).trans
      (ENNReal.ofReal_le_ofReal (by rw [pow_two]; exact mul_le_mul hwk hwe hw hk.le))
  have hlim := ENNReal.Tendsto.const_mul htrace (a := ENNReal.ofReal k) (.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · exact .of_forall fun _ => bot_le
  · filter_upwards [(eventually_lt_nhds ht).filter_mono nhdsWithin_le_nhds] with c hct
    have hc : volume.restrict (Ioo (0:ℝ) c) ≤ τ := Measure.restrict_mono (Ioo_subset_Ioo_right hct.le) le_rfl
    simp only [sub_zero]
    rw [mul_left_comm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul' le_rfl (lintegral_mono_ae (ae_mono hc hm))

end PParabolic.Coefficient.Harnack.Internal

namespace PParabolic.Coefficient.Harnack.Internal

open Continuity (cube)
open FunctionSpaces (smoothSpatialGradient)

open Equation.LocalEnergy.Weak (HasEnergyOn testSpatialGradient)
open Regularity.Internal.LocalEnergy.Degenerate

/-- In dimension at least two, let a structural weak supersolution have a domain containing the
closed unit-cube window. Nonnegativity almost everywhere in the open cylinder, the
almost-everywhere initial lower bound 1, and the right-averaged L¹ trace give 1/2 ≤ u almost
everywhere on the half-size cube over the prescribed short time interval. -/
private theorem exists_unit_forward_lower_of_average_trace (n : ℕ) (hn : 2 ≤ n) (p : Exponent)
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
      (U : Set (Space n × ℝ)) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
      (t : ℝ), 0 < t → t ≤ τ →
      IsWeakSupersolutionWith p A U u G →
      closure (cube (n := n) 1 0) ×ˢ Icc 0 t ⊆ U →
      (∀ᵐ z ∂volume.restrict (spaceTimeCylinder (cube (n := n) 1 0) 0 t), 0 ≤ u z) →
      (∀ᵐ x ∂volume.restrict (cube (n := n) 1 0), 1 ≤ u (x,0)) →
      Tendsto (fun h : ℝ => (ENNReal.ofReal h)⁻¹ * ∫⁻ a in Ioo 0 h,
        eLpNorm (fun x => u (x,a)-u (x,0)) 1 (volume.restrict (cube (n := n) 1 0)))
        (𝓝[>] 0) (𝓝 0) →
      ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (cube (n := n) (1/2) 0) 0 t), 1/2 ≤ u z := by
  obtain ⟨_, _, hcutoffs⟩ := exists_measureToPoint_backward_cutoffs p
  obtain ⟨C, hC, hmake⟩ := hcutoffs n hn
  obtain ⟨β, hβ, hiter⟩ :=
    exists_deficit_sublevel_threshold_of_zero_average n hn p hν hΛ
      1 (1/4) C one_pos (by norm_num) hC
  refine ⟨β/(2:ℝ)^n, by positivity, ?_⟩
  intro A hA U u G t ht hτ hu hroom hnon hfull htrace
  obtain ⟨ζ, hζ⟩ := hmake (0 : Space n) 0 1 one_pos
  let R (j : ℕ) := measureToPointBackwardRadius j
  let D (j : ℕ) := cube (n := n) (R j) 0
  let k (j : ℕ) := measureToPointBackwardLevel 0 1 (1/2) j
  let Q (j : ℕ) := spaceTimeCylinder (D j) 0 t
  have hR (j : ℕ) : 0 < R j := (by norm_num : (0:ℝ)<3/4).trans_le
    (measureToPointBackwardRadius_bounds j).1
  have hRmono (j : ℕ) : R (j+1) ≤ R j := by
    exact sub_nonneg.mp (by rw [measureToPointBackwardRadius_gap]; positivity)
  have hR₁ (j : ℕ) : R j ≤ 1 := (measureToPointBackwardRadius_bounds j).2
  have hD₁ (j : ℕ) : D j ⊆ cube (n := n) 1 0 :=
    fun x hx i => (hx i).trans_le (hR₁ j)
  have hDmon (j : ℕ) : D (j+1) ⊆ D j := fun x hx i => (hx i).trans_le (hRmono j)
  have hDb (j : ℕ) : D j = Metric.ball (0 : Space n) (R j) :=
    Regularity.Internal.Resolutivity.Regularity.dr86Cube_eq_ball (by omega) (hR j) _
  have hD (j : ℕ) : IsOpen (D j) ∧ Bornology.IsBounded (D j) := by
    rw [hDb j]
    exact ⟨Metric.isOpen_ball, Metric.isBounded_ball⟩
  have hQ (j : ℕ) : Q j ⊆ spaceTimeCylinder (cube (n := n) 1 0) 0 t :=
    Set.prod_mono (hD₁ j) Subset.rfl
  have hclosed (j : ℕ) : closure (Q j) = closure (D j) ×ˢ Icc 0 t := by
    change closure (D j ×ˢ Ioo 0 t) = _
    rw [closure_prod_eq, closure_Ioo ht.ne]
  have hfit (j : ℕ) : closure (Q j) ⊆ U := by
    rw [hclosed j]
    exact (Set.prod_mono (closure_mono (hD₁ j)) Subset.rfl).trans hroom
  have hE (j : ℕ) : HasEnergyOn p (D j) 0 t u G :=
    hu.1.coherent.2 (D j) (hD j).1 0 t ht
      (by change IsCompact (closure (Q j)); rw [hclosed j]
          exact (hD j).2.isCompact_closure.prod isCompact_Icc)
      (hfit j)
  have hu' (j : ℕ) : IsWeakSupersolutionWith p A (Q j) u G :=
    hu.restrict ((hD j).1.prod isOpen_Ioo) (subset_closure.trans (hfit j))
  have hk (j : ℕ) : k j = 1/2 + (1/2)/(2:ℝ)^j := by norm_num [k, measureToPointBackwardLevel]
  have hk₀ (j : ℕ) : 0 < k j := by rw [hk]; positivity
  have hk₁ (j : ℕ) : k j ≤ 1 := by
    rw [hk]
    have hpow : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
    have hpart : (1/2:ℝ)/(2:ℝ)^j ≤ 1/2 :=
      (div_le_iff₀ (by positivity)).mpr (by linarith only [hpow])
    linarith only [hpart]
  have hgap (j : ℕ) : (1/4:ℝ)/(2:ℝ)^j ≤ k j - k (j+1) := by
    rw [hk, hk, pow_succ]
    field_simp
    ring_nf
    norm_num
  let a (j : ℕ) : ℝ := -(R (j+1))^p.val/2
  let η (j : ℕ) (x : Space n) := ζ j (x, a j)
  have ha (j : ℕ) : a j ∈ Ioo (0-(R (j+1))^p.val) 0 := by
    have hh := Real.rpow_pos_of_pos (hR (j+1)) p.val
    dsimp [a]
    constructor <;> linarith only [hh]
  have hη (j : ℕ) : ContDiff ℝ ∞ (η j) ∧ HasCompactSupport (η j) ∧ tsupport (η j) ⊆ D j ∧
      (∀ x, 0 ≤ η j x ∧ η j x ≤ 1) ∧ (∀ x ∈ D (j+1), η j x = 1) ∧
      (∀ x, ‖smoothSpatialGradient (η j) x‖ ≤ C * (2:ℝ)^j / 1) := by
    obtain ⟨hcd, _, hval, hsupport, _, _, hOne, hgrad, _⟩ := hζ j
    have hc : ContDiff ℝ ∞ (η j) := hcd.comp (contDiff_id.prodMk contDiff_const)
    have hsub : tsupport (η j) ⊆ D j := by
      change tsupport (fun x => ζ j (x,a j)) ⊆ measureToPointBackwardCube 0 (R j)
      simpa only [one_mul, R] using hsupport (a j)
    refine ⟨hc, ((hD j).2.subset hsub).isCompact_closure.of_isClosed_subset
      (isClosed_tsupport _) subset_closure, hsub, fun x => hval (x,a j), ?_, ?_⟩
    · intro x hx
      apply hOne (x,a j)
      change (x,a j) ∈ measureToPointBackwardCube 0 (1*R (j+1)) ×ˢ
        Ioo (0-(1*R (j+1))^p.val) 0
      rw [one_mul]
      exact ⟨hx, ha j⟩
    · intro x
      have he : smoothSpatialGradient (η j) x = testSpatialGradient (ζ j) (x,a j) := by
        apply PiLp.ext
        intro i
        exact Equation.Internal.LocalEnergy.Weak.Renormalized.fderiv_spatial_section
          (hcd.differentiable (by simp)) x _ _
      rw [he]
      exact hgrad _
  have hsmall : (volume {z ∈ Q 0 | u z < k 0}).toReal / (1:ℝ)^((n:ℝ)+p.val) ≤ β := by
    rw [Real.one_rpow, div_one]
    have hv : volume.real (spaceTimeCylinder (cube (n := n) 1 0) 0 t) = (2:ℝ)^n*t := by
      rw [measureReal_def, spaceTimeCylinder, Measure.volume_eq_prod, Measure.prod_prod,
        show cube (n := n) 1 0 = measureToPointBackwardCube (0 : Space n) 1 from rfl,
        measureToPointBackwardCube_volume _ (by norm_num : (0:ℝ) ≤ 1), Real.volume_Ioo,
        sub_zero, mul_one, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
        ENNReal.toReal_ofReal ht.le]
    have hf : volume (spaceTimeCylinder (cube (n := n) 1 0) 0 t) ≠ ⊤ := by
      rw [spaceTimeCylinder, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo,
        show cube (n := n) 1 0 = measureToPointBackwardCube (0 : Space n) 1 from rfl,
        measureToPointBackwardCube_volume _ (by norm_num : (0:ℝ) ≤ 1)]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    calc
      _ ≤ volume.real (spaceTimeCylinder (cube (n := n) 1 0) 0 t) :=
        measureReal_mono (fun z hz => hQ 0 hz.1) hf
      _ ≤ β := by rw [hv, mul_comm]; exact (le_div_iff₀ (by positivity)).mp hτ
  let Q' := spaceTimeCylinder (cube (n := n) (1/2) 0) 0 t
  let S := {z ∈ Q' | u z < 1/2}
  have hnon' (j : ℕ) : ∀ᵐ z ∂volume.restrict (Q j), 0 ≤ u z :=
    ae_mono (Measure.restrict_mono (hQ j) le_rfl) hnon
  have hdonor (j : ℕ) : ∀ᵐ x ∂volume.restrict (D j), 1 ≤ u (x,0) :=
    ae_mono (Measure.restrict_mono (hD₁ j) le_rfl) hfull
  have hlim (j : ℕ) := tendsto_weighted_deficit_average_of_l1 p (hD₁ j) ht (hk₀ j)
    u (η j) (hη j).2.2.2.1 (hD j).2.measure_lt_top.ne (hnon' j)
    ((hdonor j).mono fun _ hz => (hk₁ j).trans hz) htrace
  have hnull := hiter A D k 0 t 1 u G η one_pos hD hDmon ht hgap hu' hE
    (fun j => (hnon' j).mono (fun z hz => (sub_nonpos.mpr (hk₁ j)).trans hz))
    hη hlim hsmall S (by
      intro j z hz
      have hjr : (1/2:ℝ) ≤ R j :=
        (by norm_num : (1/2:ℝ) ≤ 3/4).trans (measureToPointBackwardRadius_bounds j).1
      refine ⟨⟨fun i => (hz.1.1 i).trans_le hjr, hz.1.2⟩, hz.2.trans_le ?_⟩
      rw [hk]
      exact le_add_of_nonneg_right (by positivity))
  have hQ' : MeasurableSet Q' := by
    change MeasurableSet (cube (n := n) (1/2) 0 ×ˢ Ioo 0 t)
    have hb : cube (n := n) (1/2) 0 = Metric.ball (0 : Space n) (1/2) :=
      Regularity.Internal.Resolutivity.Regularity.dr86Cube_eq_ball (by omega) (by norm_num) _
    rw [hb]
    exact Metric.isOpen_ball.measurableSet.prod measurableSet_Ioo
  change ∀ᵐ z ∂volume.restrict Q', 1/2 ≤ u z
  rw [ae_iff, Measure.restrict_apply' hQ']
  have he : {z | ¬ (1/2:ℝ) ≤ u z} ∩ Q' = S := by
    ext z
    simp only [S, mem_inter_iff, mem_ofPred_eq, not_le, and_comm]
  rw [he]
  exact hnull

end PParabolic.Coefficient.Harnack.Internal

namespace PParabolic.Coefficient.Harnack.Internal

open Continuity (cube isWeakSupersolutionWith_rescaled)
open Equation.LocalEnergy.Scaling

open Equation.Internal.LocalEnergy.Scaling
  (scaledValue eLpNorm_affineSpace affineTimeEquiv coe_affineTimeEquiv affineTime_preimage_Ioo
    map_affineTime_restrict ae_affineSpace_iff ae_affineSpaceTime_iff)

private theorem affine_space_preimage_rescaled_cube {n : ℕ} (y : Space n) {r : ℝ}
    (hr : 0 < r) (R : ℝ) :
    affineSpace y r ⁻¹' cube (r*R) y = cube R 0 := by
  ext x
  change (∀ i, |(y+r • x) i-y i| < r*R) ↔ (∀ i, |x i-(0 : Space n) i| < R)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left, Pi.zero_apply, sub_zero,
    abs_mul, abs_of_pos hr, mul_lt_mul_iff_right₀ hr]

private theorem averaged_l1_trace_affine {n : ℕ} (y : Space n) (s : ℝ)
    {r T M : ℝ} (hr : 0 < r) (hT : 0 < T) (hM : 0 < M)
    (D : Set (Space n)) (u : Space n × ℝ → ℝ)
    (htrace : Tendsto (fun h : ℝ => (ENNReal.ofReal h)⁻¹ * ∫⁻ v in Ioo 0 h,
      eLpNorm (fun x => u (x,s+v)-u (x,s)) 1 (volume.restrict D)) (𝓝[>] 0) (𝓝 0)) :
    let v := scaledValue y s r T M u
    Tendsto (fun h : ℝ => (ENNReal.ofReal h)⁻¹ * ∫⁻ a in Ioo 0 h,
      eLpNorm (fun x => v (x,a)-v (x,0)) 1 (volume.restrict (affineSpace y r ⁻¹' D)))
      (𝓝[>] 0) (𝓝 0) := by
  intro v
  let f (a : ℝ) (x : Space n) := u (x,s+a)-u (x,s)
  let F (a : ℝ) := eLpNorm (f a) 1 (volume.restrict D)
  let c : ℝ≥0∞ := ENNReal.ofReal M⁻¹ * ENNReal.ofReal (r^n)⁻¹
  have hc : c ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hslice (a : ℝ) :
      eLpNorm (fun x => v (x,a)-v (x,0)) 1 (volume.restrict (affineSpace y r ⁻¹' D)) =
        c * F (T*a) := by
    have hv : (fun x => v (x,a)-v (x,0)) = M⁻¹ • (f (T*a) ∘ affineSpace y r) := by
      funext x
      simp only [v, f, scaledValue, affineSpace, mul_zero, add_zero, Pi.smul_apply,
        Function.comp_apply, smul_eq_mul, mul_sub]
    rw [hv, eLpNorm_const_smul, eLpNorm_affineSpace y hr]
    simp only [ENNReal.toReal_one, div_one, ENNReal.rpow_one, Real.enorm_eq_ofReal (inv_nonneg.mpr hM.le),
      c, F, mul_assoc]
  have htime : Tendsto (fun h : ℝ => T*h) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · have hcont : Continuous fun h : ℝ => T*h := continuous_const.mul continuous_id
      simpa only [mul_zero] using (hcont.continuousAt (x := (0:ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact mul_pos hT hh
  have hlim := ENNReal.Tendsto.const_mul (htrace.comp htime) (a := c) (Or.inr hc)
  rw [mul_zero] at hlim
  have hEq : (fun h : ℝ => (ENNReal.ofReal h)⁻¹ * ∫⁻ a in Ioo 0 h,
      eLpNorm (fun x => v (x,a)-v (x,0)) 1 (volume.restrict (affineSpace y r ⁻¹' D))) =ᶠ[𝓝[>] 0]
      (fun h : ℝ => c*((ENNReal.ofReal (T*h))⁻¹ * ∫⁻ a in Ioo 0 (T*h), F a)) := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hpre : affineTime 0 T ⁻¹' Ioo 0 (T*h) = Ioo 0 h := by
      simpa only [zero_add, mul_zero] using affineTime_preimage_Ioo 0 hT 0 h
    have hint : (∫⁻ a in Ioo 0 h, F (T*a)) =
        ENNReal.ofReal T⁻¹ * ∫⁻ a in Ioo 0 (T*h), F a := by
      have hm := (affineTimeEquiv 0 hT).measurableEmbedding.lintegral_map
        (μ := volume.restrict (affineTime 0 T ⁻¹' Ioo 0 (T*h))) (f := F)
      rw [coe_affineTimeEquiv, map_affineTime_restrict 0 hT, lintegral_smul_measure, hpre] at hm
      simpa only [affineTime, zero_add, smul_eq_mul] using hm.symm
    simp only [hslice]
    rw [lintegral_const_mul' _ _ hc, hint, ENNReal.ofReal_mul hT.le,
      ENNReal.mul_inv (by simp) (by simp)]
    rw [← ENNReal.ofReal_inv_of_pos hT]
    ac_rfl
  exact hlim.congr' hEq.symm

/-- In dimension at least two, let a structural weak supersolution have a domain containing the
closed cylinder. Nonnegativity almost everywhere in the interior, the almost-everywhere initial
lower bound M > 0, and the right-averaged L¹ trace give M/2 ≤ u almost everywhere on the
half-size cube over the short intrinsic interval. -/
private theorem exists_forward_lower_of_average_trace (n : ℕ) (hn : 2 ≤ n) (p : Exponent)
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
      (U : Set (Space n × ℝ)) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
      (y : Space n) (s r M d : ℝ), 0 < r → 0 < M → 0 < d → d ≤ τ →
      let T := M^(2-p.val)*r^p.val
      IsWeakSupersolutionWith p A U u G →
      closure (cube r y) ×ˢ Icc s (s+T*d) ⊆ U →
      (∀ᵐ z ∂volume.restrict (cube r y ×ˢ Ioo s (s+T*d)), 0 ≤ u z) →
      (∀ᵐ x ∂volume.restrict (cube r y), M ≤ u (x,s)) →
      Tendsto (fun h : ℝ => (ENNReal.ofReal h)⁻¹ * ∫⁻ a in Ioo 0 h,
        eLpNorm (fun x => u (x,s+a)-u (x,s)) 1 (volume.restrict (cube r y)))
        (𝓝[>] 0) (𝓝 0) →
      ∀ᵐ z ∂volume.restrict (cube (r/2) y ×ˢ Ioo s (s+T*d)), M/2 ≤ u z := by
  obtain ⟨τ, hτ, hunit⟩ := exists_unit_forward_lower_of_average_trace n hn p hν hΛ
  refine ⟨τ, hτ, ?_⟩
  intro A hA U u G y s r M d hr hM hd hdτ T hu hroom hnon hfloor htrace
  have hT : 0 < T := by dsimp [T]; positivity
  let Φ := affineSpaceTime y s r T
  let V := Φ ⁻¹' U
  let v := scaledValue y s r T M u
  let H := scaledGradient y s r T M G
  let B := rescaledOperator p A (y,s) r M hr hM
  have hBv : IsPStructure p ν Λ B ∧ IsWeakSupersolutionWith p B V v H :=
    isWeakSupersolutionWith_rescaled hu (y,s) hr hM
  let : IsPStructure p ν Λ B := hBv.1
  have hD₁ : affineSpace y r ⁻¹' cube r y = cube (n := n) 1 0 := by
    simpa only [mul_one] using affine_space_preimage_rescaled_cube y hr 1
  have hDhalf : affineSpace y r ⁻¹' cube (r/2) y = cube (n := n) (1/2) 0 := by
    simpa only [mul_one_div] using affine_space_preimage_rescaled_cube y hr (1/2)
  have hI : affineTime s T ⁻¹' Ioo s (s+T*d) = Ioo 0 d := by
    simpa only [mul_zero, add_zero] using affineTime_preimage_Ioo s hT 0 d
  have hfit : closure (cube (n := n) 1 0) ×ˢ Icc 0 d ⊆ V := by
    intro z hz
    refine hroom ⟨?_, ?_⟩
    · have hcl := (affineSpaceHomeomorph y hr).preimage_closure (cube r y)
      change affineSpace y r ⁻¹' closure (cube r y) =
        closure (affineSpace y r ⁻¹' cube r y) at hcl
      change z.1 ∈ affineSpace y r ⁻¹' closure (cube r y)
      rw [hcl, hD₁]
      exact hz.1
    · change s+T*z.2 ∈ Icc s (s+T*d)
      exact ⟨le_add_of_nonneg_right (mul_nonneg hT.le hz.2.1),
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hz.2.2 hT.le)⟩
  have hv₀ : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (cube (n := n) 1 0) 0 d), 0 ≤ v z := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hnon
    have h := (ae_affineSpaceTime_iff y s hr hT _ _ (fun z => 0 ≤ u z)).mpr hnon
    rw [hD₁, hI, Measure.prod_restrict, ← Measure.volume_eq_prod] at h
    exact h.mono fun z hz => mul_nonneg (inv_nonneg.mpr hM.le) hz
  have hv₁ : ∀ᵐ x ∂volume.restrict (cube (n := n) 1 0), 1 ≤ v (x,0) := by
    have h := (ae_affineSpace_iff y hr _ (fun x => M ≤ u (x,s))).mpr hfloor
    rw [hD₁] at h
    filter_upwards [h] with x hx
    change 1 ≤ M⁻¹*u (affineSpace y r x,s+T*0)
    rw [mul_zero, add_zero, ← div_eq_inv_mul, le_div_iff₀ hM, one_mul]
    exact hx
  have htr := averaged_l1_trace_affine y s hr hT hM (cube r y) u htrace
  dsimp only at htr
  rw [hD₁] at htr
  have h := hunit B V v H d hd hdτ hBv.2 hfit hv₀ hv₁ htr
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  apply (ae_affineSpaceTime_iff y s hr hT _ _ (fun z => M/2 ≤ u z)).mp
  rw [hDhalf, hI, Measure.prod_restrict, ← Measure.volume_eq_prod]
  filter_upwards [h] with z hz
  change 1/2 ≤ M⁻¹*u (Φ z) at hz
  rw [← div_eq_inv_mul, le_div_iff₀ hM] at hz
  linarith only [hz]

public theorem _root_.PParabolic.Coefficient.Internal.exists_forward_lower_of_average_trace (n : ℕ) (hn : 2 ≤ n) (p : Exponent)
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
      (U : Set (Space n × ℝ)) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
      (y : Space n) (s r M d : ℝ), 0 < r → 0 < M → 0 < d → d ≤ τ →
      let T := M^(2-p.val)*r^p.val
      IsWeakSupersolutionWith p A U u G →
      closure (cube r y) ×ˢ Icc s (s+T*d) ⊆ U →
      (∀ᵐ z ∂volume.restrict (cube r y ×ˢ Ioo s (s+T*d)), 0 ≤ u z) →
      (∀ᵐ x ∂volume.restrict (cube r y), M ≤ u (x,s)) →
      Tendsto (fun h : ℝ => (ENNReal.ofReal h)⁻¹ * ∫⁻ a in Ioo 0 h,
        eLpNorm (fun x => u (x,s+a)-u (x,s)) 1 (volume.restrict (cube r y)))
        (𝓝[>] 0) (𝓝 0) →
      ∀ᵐ z ∂volume.restrict (cube (r/2) y ×ˢ Ioo s (s+T*d)), M/2 ≤ u z :=
  _root_.PParabolic.Coefficient.Harnack.Internal.exists_forward_lower_of_average_trace n hn p hν hΛ

end PParabolic.Coefficient.Harnack.Internal

open Set Filter MeasureTheory
open scoped ENNReal Topology ContDiff InnerProductSpace

namespace PParabolic.Coefficient.Harnack

open Propagation FunctionSpaces
open Equation.LocalEnergy.Weak (HasEnergyOn cylinderMeasure testTimeDerivative testSpatialGradient)

open Equation.Internal.LocalEnergy.Weak.Renormalized (nonlinearGradient memLp_testSpatialGradient_C1)
open Regularity.Internal.LocalEnergy.Degenerate
  (IsL2LebesgueSlice endpoint_comparison_of_interior_windows integrable_capped_quadratic_profile
    capped_energy_right_trace_on_source capped_energy_left_trace_on_source
    integral_time_derivative_localization)

open Equation.Internal.LocalEnergy.Weak
  (cappedEnergyTimeWindow cappedEnergyTimeWindow_admissible cappedEnergyTimeWindow_contDiff)

/-- In dimension at least two, take a nonnegative structural weak supersolution on a fitted slab
with precompact open base and a smooth compactly supported cutoff taking values in [0, 1]. Given
the weighted quadratic trace limits at both ends, the final weighted deficit is bounded by the
initial energy with coefficient one plus the cutoff error. -/
private theorem exists_quadratic_deficit_endpoint_of_profile_traces (n : ℕ) (hn : 2 ≤ n) (p : Exponent)
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
      (U : Set (Space n × ℝ)) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
      IsWeakSupersolutionWith p A U u G →
      ∀ (D : Set (Space n)), IsOpen D → IsCompact (closure D) →
      ∀ (s t : ℝ), s < t → closure D ×ˢ Ioo s t ⊆ U →
      (∀ᵐ z ∂volume.restrict (spaceTimeCylinder D s t), 0 ≤ u z) →
      ∀ (η : Space n → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ D →
      (∀ x, 0 ≤ η x ∧ η x ≤ 1) →
      ∀ B : ℝ, 0 ≤ B → (∀ x, ‖smoothSpatialGradient η x‖ ≤ B) →
      ∀ k : ℝ, 0 < k → ∀ E₀ : ℝ,
      Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
        ∫⁻ a in Ioo 0 h, ENNReal.ofReal |(∫ x in D,
          (min k (dr8Deficit k u (x,s+a)))^2 * (η x)^p.val)-E₀|) (𝓝[>] 0) (𝓝 0) →
      Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
        ∫⁻ a in Ioo 0 h, ENNReal.ofReal |(∫ x in D,
          (min k (dr8Deficit k u (x,t-a)))^2 * (η x)^p.val)-
            (∫ x in D, (min k (dr8Deficit k u (x,t)))^2 * (η x)^p.val)|) (𝓝[>] 0) (𝓝 0) →
      (∫ x in D, (min k (dr8Deficit k u (x,t)))^2 * (η x)^p.val) ≤
        E₀ +
          C*k^p.val*B^p.val*(volume D).toReal*(t-s) := by
  obtain ⟨C, hC, hY⟩ := dr8_exists_structural_cutoff_young_constant p hν hΛ
  refine ⟨2*(C+1), by positivity, ?_⟩
  intro A _ U u G hu D hD hcD s t hst hQ hnon η hη hcη hsη hη01 B hB hgrad k hk E₀ hER hEL
  have hb : Bornology.IsBounded D := hcD.isBounded.subset subset_closure
  let μx := spatialMeasure D
  let : IsFiniteMeasure μx := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let w := dr8Deficit k u
  let H := dr8DeficitGradient k u G
  let E := fun r => ∫ x in D, (min k (w (x,r)))^2 * (η x)^p.val
  have hsub : spaceTimeCylinder D s t ⊆ U := (Set.prod_mono subset_closure subset_rfl).trans hQ
  have hu₀ := hu.restrict (hD.prod isOpen_Ioo) hsub
  have hum := hu₀.1.rawEnergy.1
  have hum' : AEStronglyMeasurable u (cylinderMeasure D s t) := by
    rwa [show cylinderMeasure D s t = volume.restrict (spaceTimeCylinder D s t) from Measure.prod_restrict _ _]
  have hEi : IntegrableOn E (Ioo s t) :=
    integrable_capped_quadratic_profile hb.measure_lt_top.ne hk.le p.pos.le u hum' η hη.continuous hη01
  apply endpoint_comparison_of_interior_windows hst E hEi hER hEL
  intro ε hε hgap
  let a := s+ε/2
  let c := t-ε/2
  let e := t-3*ε/4
  let θ := cappedEnergyTimeWindow s (t-2*ε) ε
  have hae : a < e := by dsimp only [a,e]; linarith
  have hec : e < c := by dsimp only [e,c]; linarith
  have hsc : a < c := hae.trans hec
  have hθ : ContDiff ℝ ∞ θ := cappedEnergyTimeWindow_contDiff _ _ _
  obtain ⟨_, hcθ, hsθ, hθ01⟩ := cappedEnergyTimeWindow_admissible hε
    (show s+ε ≤ t-2*ε by linarith) (show t-2*ε+ε < t by linarith)
  have hsθ' : tsupport θ ⊆ Ioo a e := by
    have hh := Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow_support hε
      (show s+ε ≤ t-2*ε by linarith)
    intro r hr
    have hz := hh hr
    dsimp only [a, e]
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  let φ := fun z : Space n × ℝ => θ z.2 * (η z.1)^p.val
  have hφ : ContDiff ℝ 1 φ :=
    ((hθ.of_le (by simp)).comp contDiff_snd).mul
      (((hη.of_le (by simp)).comp contDiff_fst).rpow_const_of_le (by simpa using p.one_lt.le))
  have hsφ₀ : tsupport φ ⊆ tsupport η ×ˢ tsupport θ := by
    apply closure_minimal _ ((isClosed_tsupport η).prod (isClosed_tsupport θ))
    intro z hz
    refine ⟨subset_tsupport η ?_, subset_tsupport θ (mul_ne_zero_iff.mp hz).1⟩
    intro hηz
    exact (mul_ne_zero_iff.mp hz).2 (by rw [hηz, Real.zero_rpow p.pos.ne'])
  have hcφ : HasCompactSupport φ :=
    (hcη.isCompact.prod hcθ.isCompact).of_isClosed_subset (isClosed_tsupport φ) hsφ₀
  have hsφ : tsupport φ ⊆ spaceTimeCylinder D a e :=
    hsφ₀.trans (Set.prod_mono hsη hsθ')
  have hφ0 (z : Space n × ℝ) : 0 ≤ φ z := mul_nonneg (hθ01 _).1 (Real.rpow_nonneg (hη01 _).1 _)
  have hac : Icc a c ⊆ Ioo s t := fun r hr =>
    ⟨by dsimp only [a] at hr; linarith [hr.1], by dsimp only [c] at hr; linarith [hr.2]⟩
  have hlocal : closure D ×ˢ Icc a c ⊆ U := (Set.prod_mono subset_rfl hac).trans hQ
  have hu' := hu.restrict (hD.prod isOpen_Ioo)
    ((Set.prod_mono subset_closure Ioo_subset_Icc_self).trans hlocal)
  have hw' := deficit_is_weak_subsolution_with_all_exponents hn (ν := ν) (Λ := Λ) hD hsc hu' k
  have hE := hu.1.rawEnergy.2.2 D hD hcD a c hsc hlocal
  have hEw : HasEnergyOn p D a c w H := by
    have h := HasEnergyOn.Internal.add_const_bounded hb
      (HasEnergyOn.Internal.neg_value_gradient (HasEnergyOn.Internal.min_const hD hb hE k)) k
    have hw_eq : (fun z => -(min (u z) k) + k) = w := by
      funext z
      rcases le_total (u z) k with hz | hz
      · rw [min_eq_left hz]; simp only [w, dr8Deficit, max_eq_left (sub_nonneg.mpr hz)]; ring
      · rw [min_eq_right hz]; simp only [w, dr8Deficit, max_eq_right (sub_nonpos.mpr hz), neg_add_cancel]
    have hH_eq : (fun z => -(if u z < k then G z else 0)) = H := by
      funext z
      by_cases hz : u z < k <;> simp [H, dr8DeficitGradient, hz]
    rw [hw_eq, hH_eq] at h
    exact h
  have hμ {x y : ℝ} : cylinderMeasure D x y = volume.restrict (spaceTimeCylinder D x y) :=
    Measure.prod_restrict _ _
  have hwn : ∀ᵐ z ∂cylinderMeasure D a c, 0 ≤ w z ∧ w z ≤ k := by
    rw [hμ]
    filter_upwards [ae_mono (Measure.restrict_mono
      (Set.prod_mono subset_rfl (Ioo_subset_Icc_self.trans hac)) le_rfl) hnon] with z hz
    exact ⟨le_max_right _ _, max_le (by linarith) hk.le⟩
  let μ := cylinderMeasure D a e
  have hsig := Harnack.Internal.dr8_quadratic_sub_nonpos (ν := ν) (Λ := Λ) hn hD hb le_rfl hae hec
    hw' hEw hk.le hwn hφ hcφ hsφ hφ0
  have hm : μ ≤ volume := by change cylinderMeasure D a e ≤ volume; rw [hμ]; exact Measure.restrict_le_self
  have hsubE : μ ≤ cylinderMeasure D a c :=
    Measure.prod_mono le_rfl (Measure.restrict_mono (Ioo_subset_Ioo_right hec.le) le_rfl)
  let dη := fun z : Space n × ℝ => η z.1
  have hdη : ContDiff ℝ ∞ dη := hη.comp contDiff_fst
  have hspace (z : Space n × ℝ) :
      testSpatialGradient φ z =
        (θ z.2*(p.val*η z.1^(p.val-1))) • smoothSpatialGradient η z.1 := by
    rw [Regularity.Internal.LocalEnergy.Power.testSpatialGradient_temporal_mul_power p
      (hdη.differentiable (by simp) z) (hθ.differentiable (by simp) z.2)]
    rw [(Regularity.Internal.LocalEnergy.Degenerate.stationary_test_derivatives hη z).1]
  have htime (z : Space n × ℝ) :
      testTimeDerivative φ z = η z.1^p.val * deriv θ z.2 := by
    rw [Regularity.Internal.LocalEnergy.Power.testTimeDerivative_temporal_mul_power p
      (hdη.differentiable (by simp) z) (hθ.differentiable (by simp) z.2),
      (Regularity.Internal.LocalEnergy.Degenerate.stationary_test_derivatives hη z).2,
      mul_zero, mul_zero, add_zero, mul_comm]
  have hF : ∀ᵐ z ∂μ, -(C*(w z)^p.val*‖smoothSpatialGradient η z.1‖^p.val*θ z.2) ≤
      inner ℝ (A z (H z)) (φ z • H z + w z • testSpatialGradient φ z) := by
    filter_upwards [dr8_ae_flux_bounds p (ν := ν) (Λ := Λ) A hm,
      ae_mono hsubE hwn, ae_mono hm (IsPStructure.growth (p := p) (ν := ν) (Λ := Λ) (𝒜 := A))]
      with z hz hwz hgrowth
    have hc := (hz (H z) (smoothSpatialGradient η z.1)).1
    have hh := hY (A z (H z)) (H z) (smoothSpatialGradient η z.1) (w z) (η z.1)
      (hη01 _).1 (hgrowth (H z))
    have hh' : |(p.val * η z.1^(p.val-1)*w z)*inner ℝ (A z (H z)) (smoothSpatialGradient η z.1)| ≤
        (ν/2)*(η z.1^p.val*‖H z‖^p.val)+C*((w z)^p.val*‖smoothSpatialGradient η z.1‖^p.val) := by
      simpa only [abs_of_nonneg hwz.1] using hh
    rw [hspace, inner_add_right, smul_smul, real_inner_smul_right, real_inner_smul_right]
    change _ ≤ θ z.2 * η z.1^p.val * inner ℝ (A z (H z)) (H z) + _
    have h₁ := mul_le_mul_of_nonneg_left hc
      (mul_nonneg (hθ01 z.2).1 (Real.rpow_nonneg (hη01 z.1).1 p.val))
    have h₂ := mul_le_mul_of_nonneg_left ((neg_le_abs
      ((p.val * η z.1^(p.val-1)*w z)*inner ℝ (A z (H z)) (smoothSpatialGradient η z.1))).trans hh')
      (hθ01 z.2).1
    have h₃ : 0 ≤ θ z.2*(ν/2)*(η z.1^p.val*‖H z‖^p.val) :=
      mul_nonneg (mul_nonneg (hθ01 z.2).1 (by positivity))
        (mul_nonneg (Real.rpow_nonneg (hη01 z.1).1 _) (Real.rpow_nonneg (norm_nonneg _) _))
    linarith only [h₁, h₂, h₃]
  let : IsFiniteMeasure (volume.restrict (Ioo a e) : Measure ℝ) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (μx.prod (volume.restrict (Ioo a e))))
  have hfini : Integrable (fun z => inner ℝ (A z (H z))
      (φ z • H z + w z • testSpatialGradient φ z)) μ := by
    have hφm : MemLp φ ⊤ μ := hφ.continuous.memLp_of_hasCompactSupport hcφ
    have hdφm := memLp_testSpatialGradient_C1 hφ hcφ ⊤ μ
    exact Analysis.Internal.integrable_dual_inner p (memLp_flux p (ν := ν) (Λ := Λ) A hm
      (hEw.gradient_memLp.mono_measure hsubE))
      (((hEw.gradient_memLp.mono_measure hsubE).smul hφm).add
        (hdφm.smul (hEw.value_memLp.mono_measure hsubE)))
  have hflux : -(C*k^p.val*B^p.val*(volume D).toReal*(t-s)) ≤
      ∫ z, inner ℝ (A z (H z)) (φ z • H z + w z • testSpatialGradient φ z) ∂μ := by
    have H₀ : ∀ᵐ z ∂μ, -(C*k^p.val*B^p.val) ≤ inner ℝ (A z (H z))
        (φ z • H z + w z • testSpatialGradient φ z) := by
      filter_upwards [hF, ae_mono hsubE hwn] with z hz hzw
      apply le_trans _ hz
      apply neg_le_neg
      have h₁ := Real.rpow_le_rpow hzw.1 hzw.2 p.pos.le
      have h₂ := Real.rpow_le_rpow (norm_nonneg _) (hgrad z.1) p.pos.le
      have h₃ := mul_nonneg hC (Real.rpow_nonneg hzw.1 p.val)
      exact (mul_le_of_le_one_right (mul_nonneg h₃ (Real.rpow_nonneg (norm_nonneg _) p.val)) (hθ01 z.2).2).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left h₁ hC) h₂ (Real.rpow_nonneg (norm_nonneg _) p.val)
          (mul_nonneg hC (Real.rpow_nonneg hk.le p.val)))
    have H₁ := integral_mono_ae (integrable_const _) hfini H₀
    rw [integral_const, Measure.real] at H₁
    have heq : (μ univ).toReal = (volume D).toReal*(e-a) := by
      change ((μx.prod (volume.restrict (Ioo a e))) univ).toReal = _
      rw [← Set.univ_prod_univ, Measure.prod_prod, ENNReal.toReal_mul, Measure.restrict_apply_univ,
        Measure.restrict_apply_univ, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hae.le)]
    rw [show (μ univ).toReal = _ from heq, smul_eq_mul] at H₁
    apply le_trans _ H₁
    have he₁ : e-a ≤ t-s := by dsimp only [e,a]; linarith
    have h := mul_le_mul_of_nonneg_left he₁
      (show 0 ≤ C*k^p.val*B^p.val*(volume D).toReal by positivity)
    linarith only [h]
  have htime_eq : (∫ z, w z ^ 2 / 2 * testTimeDerivative φ z ∂μ) =
      (1/2 : ℝ) * (∫ r in Ioo s t, E r * deriv θ r) := by
    let W := fun z : Space n × ℝ => (min k (w z))^2*(η z.1)^p.val
    have hW : Integrable W μ := by
      have hv := (hEw.value_memLp.mono_measure hsubE).1
      refine (integrable_const (k^2)).mono'
        ((((continuous_const.min continuous_id).comp_aestronglyMeasurable hv).pow 2).mul
          ((hη.continuous.rpow_const (fun _ => Or.inr p.pos.le)).comp continuous_fst).aestronglyMeasurable) ?_
      filter_upwards [ae_mono hsubE hwn] with z hz
      rw [Real.norm_of_nonneg (show 0 ≤ W z from mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hη01 z.1).1 _))]
      exact mul_le_of_le_one_right (sq_nonneg _) (Real.rpow_le_one (hη01 z.1).1 (hη01 z.1).2 p.pos.le) |>.trans
        (pow_le_pow_left₀ (le_min hk.le hz.1) (min_le_left _ _) 2)
    have hθm : MemLp (deriv θ) ⊤ (volume.restrict (Ioo a e)) :=
      (hθ.continuous_deriv (by simp)).memLp_of_hasCompactSupport hcθ.deriv
    have hi : Integrable (fun z => W z * deriv θ z.2) μ := hW.mul_of_top_left (hθm.comp_snd μx)
    have heq : (fun z => w z^2/2*testTimeDerivative φ z) =ᵐ[μ]
        fun z => (1/2 : ℝ)*(W z*deriv θ z.2) := by
      filter_upwards [ae_mono hsubE hwn] with z hz
      simp only [htime, W, min_eq_right hz.2]
      ring
    rw [integral_congr_ae heq, integral_const_mul]
    congr 1
    change (∫ z, W z * deriv θ z.2 ∂μx.prod (volume.restrict (Ioo a e))) = _
    rw [integral_prod_symm _ hi]
    simp_rw [integral_mul_const]
    apply integral_time_derivative_localization E θ hsθ' hsθ
  change -(∫ z, w z^2/2 * testTimeDerivative φ z ∂μ) +
    (∫ z, inner ℝ (A z (H z)) (φ z • H z + w z • testSpatialGradient φ z) ∂μ) ≤ 0 at hsig
  rw [htime_eq] at hsig
  linarith only [hsig, hflux, show 0 ≤ k^p.val*B^p.val*(volume D).toReal*(t-s) by positivity]

/-- A fixed cutoff for concentric cubes in `subsec:coefficient-equivalences` (forthcoming revision
of arXiv:2610.26466). -/
private theorem exists_cube_cutoff {n : ℕ} {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    ∃ (η : Space n → ℝ) (B : ℝ), 0 < B ∧ ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
      tsupport η ⊆ Metric.ball 0 R ∧ (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
      (∀ x ∈ Metric.ball 0 r, η x = 1) ∧ (∀ x, ‖smoothSpatialGradient η x‖ ≤ B) := by
  let χ : ContDiffBump (0 : Space n) := ⟨r,(r+R)/2,hr,by linarith⟩
  have hχ : ContDiff ℝ ∞ (χ : Space n → ℝ) := χ.contDiff
  have hg := FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient (hχ.of_le (by simp))
  have hcg := FunctionSpaces.Internal.LocalEnergy.Spatial.hasCompactSupport_spatialGradient χ.hasCompactSupport
  obtain ⟨B,hB⟩ := hg.norm.bddAbove_range_of_hasCompactSupport hcg.norm
  refine ⟨χ, max 1 B, zero_lt_one.trans_le (le_max_left _ _), hχ, χ.hasCompactSupport, ?_,
    fun _ => ⟨χ.nonneg, χ.le_one⟩,
    fun x hx => χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx),
    fun x => (hB (mem_range_self x)).trans (le_max_right _ _)⟩
  rw [χ.tsupport_eq]
  exact Metric.closedBall_subset_ball (by dsimp only [χ]; linarith)

public theorem _root_.PParabolic.Coefficient.Internal.exists_cube_cutoff {n : ℕ} {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    ∃ (η : Space n → ℝ) (B : ℝ), 0 < B ∧ ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
      tsupport η ⊆ Metric.ball 0 R ∧ (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
      (∀ x ∈ Metric.ball 0 r, η x = 1) ∧ (∀ x, ‖smoothSpatialGradient η x‖ ≤ B) :=
  _root_.PParabolic.Coefficient.Harnack.exists_cube_cutoff (n := n) hr hrR

/-- For integrable space-time values and an integrable initial datum, vanishing real right averages
of the absolute deviation imply that the right-averaged L¹ norm tends to zero. -/
private theorem right_averaged_l1_trace_of_integral {n : ℕ} {D : Set (Space n)}
    (hDf : volume D ≠ ⊤) {s T : ℝ} (hsT : s < T) (u : Space n × ℝ → ℝ)
    (hu : IntegrableOn u (spaceTimeCylinder D s T))
    (f₀ : Space n → ℝ) (hf₀ : IntegrableOn f₀ D)
    (htrace : ∀ ε > 0, ∃ d > 0, ∀ h : ℝ, 0 < h → h < d →
      (∫ t in Ioo s (s+h), ∫ x in D, |u (x,t)-f₀ x|) < ε*h) :
    Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
      ∫⁻ a in Ioo 0 h, eLpNorm (fun x => u (x,s+a)-f₀ x) 1 (volume.restrict D))
      (𝓝[>] 0) (𝓝 0) := by
  let μ := volume.restrict D
  let ν := volume.restrict (Ioo s T)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hDf
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hu' : Integrable u (μ.prod ν) := by
    rw [show μ.prod ν = volume.restrict (spaceTimeCylinder D s T) from Measure.prod_restrict _ _]
    exact hu
  let e := fun z : Space n × ℝ => u z - f₀ z.1
  let F := fun t => ∫ x, |e (x,t)| ∂μ
  have he : Integrable e (μ.prod ν) := hu'.sub (hf₀.comp_fst ν)
  have hFi : Integrable F ν := he.abs.integral_prod_right
  have hF0 (t : ℝ) : 0 ≤ F t := integral_nonneg (fun _ => abs_nonneg _)
  have hm (h : ℝ) (hh : 0 < h) (hhT : h < T-s) :
      (∫⁻ a in Ioo 0 h, eLpNorm (fun x => e (x,s+a)) 1 μ) =
        ENNReal.ofReal (∫ t in Ioo s (s+h), F t) := by
    have hc : MeasurePreserving (fun a : ℝ => s+a) (volume.restrict (Ioo 0 h))
        (volume.restrict (Ioo s (s+h))) := by
      simpa only [add_sub_cancel_left] using
        Regularity.Internal.LocalEnergy.Degenerate.measurePreserving_right_collar s (s+h)
    have hν : volume.restrict (Ioo s (s+h)) ≤ ν :=
      Measure.restrict_mono (Ioo_subset_Ioo_right (by linarith)) le_rfl
    have hFi' := hc.integrable_comp_of_integrable (hFi.mono_measure hν)
    have hs := hc.quasiMeasurePreserving.ae (ae_mono hν he.prod_left_ae)
    have hnorm :
        (fun a => eLpNorm (fun x => e (x,s+a)) 1 μ) =ᵐ[volume.restrict (Ioo 0 h)]
          fun a => ENNReal.ofReal (F (s+a)) := by
      filter_upwards [hs] with a ha
      change eLpNorm (fun x => e (x,s+a)) 1 μ =
        ENNReal.ofReal (∫ x, |e (x,s+a)| ∂μ)
      rw [eLpNorm_one_eq_lintegral_enorm, ofReal_integral_eq_lintegral_ofReal ha.abs
        (Eventually.of_forall fun _ => abs_nonneg _)]
      exact lintegral_congr fun _ => Real.enorm_eq_ofReal_abs _
    have hFi'' : Integrable (fun a => F (s+a)) (volume.restrict (Ioo 0 h)) := hFi'
    rw [lintegral_congr_ae hnorm, ← ofReal_integral_eq_lintegral_ofReal hFi''
      (Eventually.of_forall fun _ => hF0 _)]
    congr 1
    exact hc.integral_comp (Homeomorph.addLeft s).measurableEmbedding F
  apply ENNReal.tendsto_nhds_zero.2
  intro ε hε
  let δ := (min ε 1).toReal
  have hδ : 0 < δ := ENNReal.toReal_pos (lt_min hε zero_lt_one).ne'
    (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))
  have hδε : ENNReal.ofReal δ ≤ ε := by
    rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))]
    exact min_le_left _ _
  obtain ⟨d,hd,hsmall⟩ := htrace δ hδ
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds hd).filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds (sub_pos.mpr hsT)).filter_mono nhdsWithin_le_nhds] with h hh hhd hhT
  have hh0 : 0 < h := hh
  change ENNReal.ofReal h⁻¹ * (∫⁻ a in Ioo 0 h, eLpNorm (fun x => e (x,s+a)) 1 μ) ≤ ε
  rw [hm h hh0 hhT, ← ENNReal.ofReal_mul (inv_nonneg.mpr hh0.le)]
  apply le_trans (ENNReal.ofReal_le_ofReal ?_) hδε
  rw [← div_eq_inv_mul, div_le_iff₀ hh0]
  exact (hsmall h hh0 hhd).le

/-- In dimension at least two, let a structural weak supersolution be nonnegative on the buffered
unit-ball cylinder, with an integrable initial datum identified by a raw right-averaged trace
and a fraction at least γ at or above k > 0 on the unit ball. A fraction at least β of the
radius-four ball then lies strictly above L*k for almost every time in the short intrinsic
interval. -/
private theorem exists_donor_persistence_of_right_l1_trace_all_exponents (n : ℕ) (hn : 2 ≤ n) (p : Exponent)
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ)
    (γ : ℝ) (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    ∃ c L β : ℝ, 0 < c ∧ c < 1 ∧ 0 < L ∧ 0 < β ∧ β ≤ 1/2 ∧
      ∀ (k s : ℝ), 0 < k →
      let T := s+c*k^(2-p.val)
      let D := Metric.ball (0 : Space n) 1
      let K := Metric.ball (0 : Space n) 4
      ∀ (U : Set (Space n × ℝ)) (A : StructureOperator n) [IsPStructure p ν Λ A]
        (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) (f₀ : Space n → ℝ),
        closure D ×ˢ Icc s T ⊆ U →
        IsWeakSupersolutionWith p A U u G →
        (∀ᵐ z ∂volume.restrict (spaceTimeCylinder D s T), 0 ≤ u z) →
        Integrable f₀ (volume.restrict D) →
        (∀ ε > 0, ∃ d > 0, ∀ h : ℝ, 0 < h → h < d →
          (∫ t in Ioo s (s+h), ∫ x in D, |u (x,t)-f₀ x|) < ε*h) →
        ENNReal.ofReal γ * volume D ≤ (volume.restrict D) {x | k ≤ f₀ x} →
        ∀ᵐ t ∂volume.restrict (Ioo s T),
          ENNReal.ofReal β * volume K ≤ volume {x | x ∈ K ∧ L*k < u (x,t)} := by
  obtain ⟨C, hC, henergy⟩ := exists_quadratic_deficit_endpoint_of_profile_traces n hn p hν hΛ
  let D := Metric.ball (0 : Space n) 1
  let K := Metric.ball (0 : Space n) 4
  let r := 1-γ/(4*(n:ℝ))
  have hnR : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hε : 0 < γ/(4*(n:ℝ)) := by positivity
  have hr : 0 < r := by
    dsimp only [r]
    have h := (div_lt_one (show 0 < 4*(n:ℝ) by positivity)).2
      (show γ < 4*(n:ℝ) by linarith only [hγ1, hnR])
    linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  let d := Metric.ball (0 : Space n) r
  let μ := volume.restrict D
  have hdD : d ⊆ D := Metric.ball_subset_ball hr1.le
  have hDK : D ⊆ K := Metric.ball_subset_ball (by norm_num)
  have hD : IsOpen D := Metric.isOpen_ball
  have hDf : volume D ≠ ⊤ := Metric.isBounded_ball.measure_lt_top.ne
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hDf
  let V := (volume D).toReal
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hvol (R : ℝ) (hR : 0 < R) : volume (Metric.ball (0 : Space n) R) =
      ENNReal.ofReal ((2*R)^n) := by
    simpa only [Fintype.card_fin] using Real.volume_pi_ball (0 : Space n) hR
  have hsmallShell : (volume d).toReal ≥ (1-γ/4)*V := by
    change (volume (Metric.ball (0 : Space n) r)).toReal ≥ (1-γ/4)*
      (volume (Metric.ball (0 : Space n) 1)).toReal
    rw [hvol r hr, hvol 1 one_pos,
      ENNReal.toReal_ofReal (pow_nonneg (by positivity) _),
      ENNReal.toReal_ofReal (pow_nonneg (by positivity) _), mul_pow, mul_one]
    have hpow := one_add_mul_sub_le_pow (show (-1:ℝ) ≤ r by linarith) n
    have hcoef : 1 + (n:ℝ)*(r-1) = 1-γ/4 := by dsimp only [r]; field_simp [ne_of_gt hn0]; ring
    rw [hcoef] at hpow
    simpa only [mul_comm (1-γ/4)] using mul_le_mul_of_nonneg_left hpow
      (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) n)
  obtain ⟨η, B, hB, hη, hcη, hsη, hη01, hηone, hgrad⟩ := exists_cube_cutoff (n := n) hr hr1
  let c := min (1/2) (γ/(4*C*B^p.val))
  have hc : 0 < c := lt_min (by norm_num) (by positivity)
  have hc1 : c < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hbudget : C*B^p.val*c ≤ γ/4 := by
    have h := (le_div_iff₀ (show 0 < 4*C*B^p.val by positivity)).1
      (min_le_right (1/2 : ℝ) (γ/(4*C*B^p.val)))
    linarith only [show c*(4*C*B^p.val) = 4*(C*B^p.val*c) by ring, h]
  let β := (γ/8)/(4:ℝ)^n
  have hβ : 0 < β := by dsimp only [β]; positivity
  have hβ1 : β ≤ 1/2 := by
    have hpow : 1 ≤ (4:ℝ)^n := one_le_pow₀ (by norm_num)
    exact (div_le_self (by positivity) hpow).trans (by linarith only [hγ1])
  have hVβ : ENNReal.ofReal β * volume K = ENNReal.ofReal (γ/8) * volume D := by
    change ENNReal.ofReal β * volume (Metric.ball (0 : Space n) 4) =
      ENNReal.ofReal (γ/8) * volume (Metric.ball (0 : Space n) 1)
    rw [hvol 4 (by norm_num), hvol 1 one_pos, ← ENNReal.ofReal_mul hβ.le,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ γ/8), mul_pow, mul_one]
    congr 1
    dsimp only [β]
    have hpow : (4:ℝ)^n ≠ 0 := by positivity
    field_simp
  refine ⟨c, γ/8, β, hc, hc1, by positivity, hβ, hβ1, ?_⟩
  intro k s hk T D' K' U A _ u G f₀ hQ hu hnon hf₀ htrace hdonor
  change closure D ×ˢ Icc s T ⊆ U at hQ
  change ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D s T), 0 ≤ u z at hnon
  change Integrable f₀ μ at hf₀
  change ENNReal.ofReal γ * volume D ≤ μ {x | k ≤ f₀ x} at hdonor
  have hst : s < T := lt_add_of_pos_right _ (mul_pos hc (Real.rpow_pos_of_pos hk _))
  have hcD : IsCompact (closure D) :=
    Metric.isBounded_ball.isCompact_closure
  have hE := hu.1.rawEnergy.2.2 D hD hcD s T hst hQ
  have hμeq (a b : ℝ) : cylinderMeasure D a b = volume.restrict (spaceTimeCylinder D a b) :=
    Measure.prod_restrict _ _
  let : IsFiniteMeasure (volume.restrict (Ioo s T)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (cylinderMeasure D s T) := inferInstanceAs
    (IsFiniteMeasure (μ.prod (volume.restrict (Ioo s T))))
  have huInt : IntegrableOn u (spaceTimeCylinder D s T) := by
    change Integrable u (volume.restrict (spaceTimeCylinder D s T))
    rw [← hμeq]
    exact hE.value_memLp.integrable p.q_one_lt.le
  have htrace' := right_averaged_l1_trace_of_integral hDf hst u huInt f₀ hf₀ htrace
  let E (t : ℝ) := ∫ x in D, (min k (dr8Deficit k u (x,t)))^2 * (η x)^p.val
  have huMeas : AEStronglyMeasurable u (cylinderMeasure D s T) := hE.value_memLp.1
  have hEi : IntegrableOn E (Ioo s T) :=
    integrable_capped_quadratic_profile hDf hk.le p.pos.le u huMeas η hη.continuous hη01
  let Z := (Ioo s T).indicator E
  have hZi : Integrable Z volume := (integrable_indicator_iff measurableSet_Ioo).mpr hEi
  have hgood := ae_restrict_of_ae
    (Regularity.Internal.LocalEnergy.Degenerate.ae_one_sided_averaged_norm_traces Z
      hZi.locallyIntegrable) (s := Ioo s T)
  have huSlice : ∀ᵐ t ∂volume.restrict (Ioo s T), AEStronglyMeasurable (fun x => u (x,t)) μ :=
    huMeas.prodMk_right
  have hnonSlice : ∀ᵐ t ∂volume.restrict (Ioo s T), ∀ᵐ x ∂μ, 0 ≤ u (x,t) := by
    rw [← hμeq] at hnon
    have hswap : MeasurePreserving Prod.swap ((volume.restrict (Ioo s T)).prod μ)
        (μ.prod (volume.restrict (Ioo s T))) := Measure.measurePreserving_swap
    exact Measure.ae_ae_of_ae_prod (hswap.quasiMeasurePreserving.ae hnon)
  have htraceE (t : ℝ) (ht : t ∈ Ioo s T) :
      Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
        ∫⁻ a in Ioo 0 h, ENNReal.ofReal |(∫ x in D,
          (min k (dr8Deficit k u (x,s+a)))^2 * (η x)^p.val)-
            (∫ x in D, (min k (max (k-f₀ x) 0))^2*(η x)^p.val)|) (𝓝[>] 0) (𝓝 0) := by
    refine Regularity.Internal.Resolutivity.Regularity.capped_energy_right_l1_trace_on_source
      D hDf ht.1 hk.le u ?_ f₀ (memLp_one_iff_integrable.mpr hf₀) htrace' _ ?_ ?_
    · change AEStronglyMeasurable u (volume.restrict (spaceTimeCylinder D s t))
      rw [← hμeq]
      exact hE.value_memLp.1.mono_measure (Measure.prod_mono le_rfl
        (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2.le) le_rfl))
    · exact (hη.continuous.rpow_const (fun _ => Or.inr p.pos.le)).aestronglyMeasurable
    · exact Eventually.of_forall fun x =>
        ⟨Real.rpow_nonneg (hη01 x).1 _, Real.rpow_le_one (hη01 x).1 (hη01 x).2 p.pos.le⟩
  let q (f : Space n → ℝ) (x : Space n) := (min k (max (k-f x) 0))^2
  have hqb (f : Space n → ℝ) (x : Space n) : q f x ≤ k^2 :=
    pow_le_pow_left₀ (le_min hk.le (le_max_right _ _)) (min_le_left _ _) 2
  have he₀ : (∫ x, q f₀ x * (η x)^p.val ∂μ) ≤ (1-γ)*k^2*V := by
    let F : Set (Space n) := {x | k ≤ f₀ x}
    have hF : NullMeasurableSet F μ := nullMeasurableSet_le aemeasurable_const hf₀.1.aemeasurable
    have hqf := Regularity.Internal.LocalEnergy.Degenerate.integrable_capped_quadratic μ hk.le f₀ hf₀.1
    have hηm : MemLp (fun x => (η x)^p.val) ⊤ μ :=
      memLp_top_of_bound ((hη.continuous.rpow_const (fun _ => Or.inr p.pos.le)).aestronglyMeasurable) 1
        (Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (hη01 x).1 _)]
          exact Real.rpow_le_one (hη01 x).1 (hη01 x).2 p.pos.le)
    have hdom : ∀ᵐ x ∂μ, q f₀ x * (η x)^p.val ≤ Fᶜ.indicator (fun _ => k^2) x := by
      filter_upwards with x
      by_cases hx : x ∈ F
      · change k ≤ f₀ x at hx
        have hnx : x ∉ Fᶜ := fun h => h hx
        simp only [q, max_eq_right (sub_nonpos.mpr hx), min_eq_right hk.le, zero_pow (by decide : 2 ≠ 0),
          zero_mul, indicator_of_notMem hnx, le_refl]
      · rw [indicator_of_mem (mem_compl hx)]
        exact (mul_le_of_le_one_right (sq_nonneg _) (Real.rpow_le_one (hη01 x).1 (hη01 x).2 p.pos.le)).trans
          (hqb f₀ x)
    have h := integral_mono_ae (hqf.mul_of_top_left hηm)
      ((integrable_const (k^2)).indicator₀ hF.compl) hdom
    rw [integral_indicator₀ hF.compl, integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ] at h
    have hMass := measureReal_add_measureReal_compl₀ hF
    simp only [Measure.real] at hMass
    rw [show μ univ = volume D from Measure.restrict_apply_univ D] at hMass
    have hγmass := (ENNReal.toReal_mono (measure_ne_top μ _) hdonor)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hγ.le] at hγmass
    apply h.trans
    have hV' : (volume D).toReal = V := rfl
    nlinarith only [hMass, hγmass, hV', sq_nonneg k,
      mul_le_mul_of_nonneg_right (show (μ (Fᶜ)).toReal ≤ (1-γ)*V by linarith) (sq_nonneg k)]
  filter_upwards [hgood, huSlice, hnonSlice,
    ae_restrict_mem (μ := volume) (s := Ioo s T) measurableSet_Ioo] with t htgood htmeas htnon ht
  have hleft : Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
      ∫⁻ a in Ioo 0 h, ENNReal.ofReal |E (t-a)-E t|) (𝓝[>] 0) (𝓝 0) := by
    apply htgood.2.congr'
    filter_upwards [(eventually_lt_nhds (sub_pos.mpr ht.1)).filter_mono nhdsWithin_le_nhds]
      with h hh
    congr 1
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo 0 h) measurableSet_Ioo] with a ha
    have hta : t-a ∈ Ioo s T := ⟨by linarith [ha.2], by linarith [ha.1, ht.2]⟩
    rw [show Z (t-a) = E (t-a) from indicator_of_mem hta _,
      show Z t = E t from indicator_of_mem ht _, Real.enorm_eq_ofReal_abs]
  have hsub : Icc s t ⊆ Icc s T := Icc_subset_Icc_right ht.2.le
  have htQ := (Set.prod_mono subset_rfl (Ioo_subset_Icc_self.trans hsub)).trans hQ
  have hin : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D s t), 0 ≤ u z :=
    ae_mono (Measure.restrict_mono (Set.prod_mono subset_rfl (Ioo_subset_Ioo_right ht.2.le)) le_rfl) hnon
  have hbound := henergy A U u G hu D hD hcD s t ht.1 htQ hin
    η hη hcη hsη hη01 B hB.le hgrad k hk _ (htraceE t ht) hleft
  have herror : C*k^p.val*B^p.val*V*(t-s) ≤ (γ/4)*k^2*V := by
    have hkcancel : k^p.val*k^(2-p.val) = k^2 := by
      rw [← Real.rpow_add hk, show p.val+(2-p.val) = 2 by ring, Real.rpow_two]
    calc
      _ ≤ C*k^p.val*B^p.val*V*(c*k^(2-p.val)) :=
        mul_le_mul_of_nonneg_left (by dsimp only [T] at ht; linarith [ht.2]) (by positivity)
      _ = (C*B^p.val*c)*(k^p.val*k^(2-p.val))*V := by ring
      _ ≤ _ := by
        rw [hkcancel]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hbudget (sq_nonneg k)) hV
  let ft := fun x => u (x,t)
  have hqft := Regularity.Internal.LocalEnergy.Degenerate.integrable_capped_quadratic μ hk.le ft htmeas
  have hdm : MeasurableSet d := Metric.isOpen_ball.measurableSet
  have hinner := (Regularity.Internal.LocalEnergy.Degenerate.cutoff_energy_sandwich μ d D hdm
    hD.measurableSet (q ft) η p.pos hqft (Eventually.of_forall fun _ => sq_nonneg _)
    hη.continuous.aestronglyMeasurable hη01 hηone
    (fun x hx => image_eq_zero_of_notMem_tsupport (fun h => hx (hsη h)))).1
  have hdiff : (μ (dᶜ)).toReal ≤ (γ/4)*V := by
    have hm := measure_add_measure_compl (μ := μ) hdm
    apply_fun ENNReal.toReal at hm
    rw [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _),
      Measure.restrict_apply hdm, inter_eq_left.mpr hdD, Measure.restrict_apply_univ] at hm
    change (volume d).toReal + (μ (dᶜ)).toReal = V at hm
    linarith only [hm, hsmallShell]
  have hshell : (∫ x in dᶜ, q ft x ∂μ) ≤ (γ/4)*k^2*V := by
    calc
      _ ≤ ∫ _x in dᶜ, k^2 ∂μ :=
        integral_mono hqft.integrableOn (integrable_const _) (hqb ft)
      _ = k^2*(μ (dᶜ)).toReal := by
        rw [integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul, mul_comm]
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hdiff (sq_nonneg k)]
  have heq : (∫ x, (max (k-ft x) 0)^2 ∂μ) = ∫ x, q ft x ∂μ := by
    apply integral_congr_ae
    filter_upwards [htnon] with x hx
    dsimp only [q, ft]
    rw [min_eq_right (max_le (by linarith) hk.le)]
  have he : (∫ x, (max (k-ft x) 0)^2 ∂μ) ≤ (1-γ/2)*k^2*(μ univ).toReal := by
    rw [heq, ← integral_add_compl hdm hqft, Measure.restrict_apply_univ]
    change _ ≤ (1-γ/2)*k^2*V
    change (∫ x, q ft x * (η x)^p.val ∂μ) ≤
      (∫ x, q f₀ x * (η x)^p.val ∂μ) + C*k^p.val*B^p.val*V*(t-s) at hbound
    linarith only [hinner, hbound, he₀, herror, hshell]
  have hfrac := Regularity.Internal.LocalEnergy.Degenerate.positive_level_measure_of_quadratic_energy
    μ ft γ k hγ hγ1 hk htmeas htnon he
  change ENNReal.ofReal β * volume K ≤ volume {x | x ∈ K ∧ γ/8*k < u (x,t)}
  rw [hVβ]
  rw [show μ univ = volume D from Measure.restrict_apply_univ D,
    show μ {x | γ*k/8 < ft x} = volume ({x | γ*k/8 < ft x} ∩ D) from
      Measure.restrict_apply' hD.measurableSet] at hfrac
  apply hfrac.trans
  apply measure_mono
  rintro x ⟨hx,hxD⟩
  exact ⟨hDK hxD, by
    change γ*k/8 < u (x,t) at hx
    rwa [show γ/8*k = γ*k/8 by ring]⟩

public theorem _root_.PParabolic.Coefficient.Internal.exists_donor_persistence_of_right_l1_trace_all_exponents (n : ℕ) (hn : 2 ≤ n) (p : Exponent)
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ)
    (γ : ℝ) (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    ∃ c L β : ℝ, 0 < c ∧ c < 1 ∧ 0 < L ∧ 0 < β ∧ β ≤ 1/2 ∧
      ∀ (k s : ℝ), 0 < k →
      let T := s+c*k^(2-p.val)
      let D := Metric.ball (0 : Space n) 1
      let K := Metric.ball (0 : Space n) 4
      ∀ (U : Set (Space n × ℝ)) (A : StructureOperator n) [IsPStructure p ν Λ A]
        (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) (f₀ : Space n → ℝ),
        closure D ×ˢ Icc s T ⊆ U →
        IsWeakSupersolutionWith p A U u G →
        (∀ᵐ z ∂volume.restrict (spaceTimeCylinder D s T), 0 ≤ u z) →
        Integrable f₀ (volume.restrict D) →
        (∀ ε > 0, ∃ d > 0, ∀ h : ℝ, 0 < h → h < d →
          (∫ t in Ioo s (s+h), ∫ x in D, |u (x,t)-f₀ x|) < ε*h) →
        ENNReal.ofReal γ * volume D ≤ (volume.restrict D) {x | k ≤ f₀ x} →
        ∀ᵐ t ∂volume.restrict (Ioo s T),
          ENNReal.ofReal β * volume K ≤ volume {x | x ∈ K ∧ L*k < u (x,t)} :=
  _root_.PParabolic.Coefficient.Harnack.exists_donor_persistence_of_right_l1_trace_all_exponents n hn p hν hΛ γ hγ hγ1

private theorem exists_log_window_exhaustion (s : ℝ) {S : ℝ} (hS : 0 < S) :
    ∃ b : ℕ → ℝ, Monotone b ∧ (∀ j, s+S/2 < b j ∧ b j < s+S) ∧
      (⋃ j, Ioo (s+S/2) (b j)) = Ioo (s+S/2) (s+S) := by
  let b (j : ℕ) := s+S - S/4*(1/((j:ℝ)+1))
  have hb (j : ℕ) : s+S/2 < b j ∧ b j < s+S := by
    have hden : 1 ≤ (j:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
    have hpos : 0 < 1/((j:ℝ)+1) := by positivity
    have hle : 1/((j:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).2 hden
    dsimp only [b]
    exact ⟨by nlinarith only [hS, mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ S/4)],
      sub_lt_self _ (mul_pos (by positivity) hpos)⟩
  have hm : Monotone b := by
    intro i j hij
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le
      (by positivity) (by exact_mod_cast Nat.succ_le_succ hij)) (by positivity)) _
  have ht : Tendsto b atTop (𝓝 (s+S)) := by
    simpa only [b, mul_zero, sub_zero] using
      (tendsto_const_nhds (x := s+S)).sub (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (S/4))
  refine ⟨b,hm,hb,?_⟩
  ext t
  constructor
  · intro ht
    obtain ⟨i,hi⟩ := mem_iUnion.mp ht
    exact ⟨hi.1,hi.2.trans (hb i).2⟩
  · intro h
    obtain ⟨i,hi⟩ := (ht.eventually (lt_mem_nhds h.2)).exists
    exact mem_iUnion.mpr ⟨i,h.1,hi⟩

public theorem _root_.PParabolic.Coefficient.Internal.exists_log_window_exhaustion (s : ℝ) {S : ℝ} (hS : 0 < S) :
    ∃ b : ℕ → ℝ, Monotone b ∧ (∀ j, s+S/2 < b j ∧ b j < s+S) ∧
      (⋃ j, Ioo (s+S/2) (b j)) = Ioo (s+S/2) (s+S) :=
  _root_.PParabolic.Coefficient.Harnack.exists_log_window_exhaustion s hS

private theorem strict_slice_band_bound_radius_eight {n : ℕ} (hn : 2 ≤ n) {p : Exponent} {a b k β L : ℝ}
    (hk : 0 < k) (hkL : k ≤ L) (hβ : 0 < β) (hβ1 : β ≤ 1)
    {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hE : HasEnergyOn p (Metric.ball 0 8) a b u G)
    (hfrac : ∀ᵐ t ∂volume.restrict (Ioo a b),
      β*(volume (Metric.ball (0 : Space n) 8)).toReal ≤
        (volume {x | x ∈ Metric.ball (0 : Space n) 8 ∧ L < u (x,t)}).toReal) :
    ∀ᵐ t ∂volume.restrict (Ioo a b),
      (k/2)*(volume.restrict (Metric.ball (0 : Space n) 8)).real {x | u (x,t) ≤ k/2} ≤
        (16*(1+β⁻¹)*(n:ℝ)) * ∫ x in {x | k/2 < u (x,t) ∧ u (x,t) < k}, ‖G (x,t)‖
          ∂volume.restrict (Metric.ball (0 : Space n) 8) := by
  have hcub := Regularity.Internal.dr64_coordinate_cube_eq_ball_export (n := n) 8 (by norm_num)
  rw [← hcub] at hE hfrac ⊢
  let D : Set (Space n) := {x | ∀ i, |x i| < 8}
  let μ := volume.restrict D
  have hDo : IsOpen D := by change IsOpen {x : Space n | ∀ i, |x i| < 8}; rw [hcub]; exact Metric.isOpen_ball
  have hDb : Bornology.IsBounded D := by
    change Bornology.IsBounded {x : Space n | ∀ i, |x i| < 8}
    rw [hcub]
    exact Metric.isBounded_ball
  have hD : MeasurableSet D := hDo.measurableSet
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  open Equation.Internal.LocalEnergy.Weak in
  let v : Space n × ℝ → ℝ := fun z => cappedPositivePart (k/2) (k-u z)
  let H : Space n × ℝ → HilbertVec n := fun z => if k/2 < u z ∧ u z < k then -G z else 0
  have hC : HasEnergyOn p D a b v H := by
    simpa only [v,H,show k-k/2 = k/2 by ring] using
      HasEnergyOn.Internal.capped_lower hE hDo hDb k (k/2) (by positivity)
  filter_upwards [hfrac, Analysis.Internal.ae_memLp_sections p hE.value_memLp,
    Analysis.Internal.ae_memLp_sections p hE.gradient_memLp, hC.weakGradient,
    Analysis.Internal.ae_memLp_sections p hC.value_memLp, Analysis.Internal.ae_memLp_sections p hC.gradient_memLp]
    with t ht hu hG hgrad hv hH
  let w := fun x => u (x,t)
  let w₀ := hu.1.mk w
  have hw₀ : Measurable w₀ := hu.1.stronglyMeasurable_mk.measurable
  have hw : w =ᵐ[μ] w₀ := hu.1.ae_eq_mk
  let E := {x | x ∈ D ∧ L < w₀ x}
  have hEm : MeasurableSet E := hD.inter (measurableSet_lt measurable_const hw₀)
  have hED : E ⊆ D := fun _ hx => hx.1
  have hvol : volume {x | x ∈ D ∧ L < w x} = volume E := by
    apply measure_congr
    filter_upwards [(ae_restrict_iff' hD).mp hw] with x hx
    change (x ∈ D ∧ L < w x) = (x ∈ D ∧ L < w₀ x)
    by_cases h : x ∈ D
    · rw [hx h]
    · simp only [h, false_and]
  have hsize : β*(volume D).toReal ≤ (volume E).toReal := hvol ▸ ht
  let f : FunctionSpaces.Internal.W11Function D :=
    { toFun := fun x => v (x,t)
      grad := fun x => (H (x,t)).toVec
      memLp := hv.mono_exponent p.q_one_lt.le
      gradMemLp := fun i => (hH.eval_piLp i).mono_exponent p.q_one_lt.le
      hasWeakGradient := hgrad }
  have hzero : ∀ᵐ x ∂volume.restrict E, f x = 0 := by
    filter_upwards [ae_mono (Measure.restrict_mono hED le_rfl) hw, ae_restrict_mem hEm]
      with x hx hxE
    have hw' : L < w x := hx.symm ▸ hxE.2
    change min (k/2) (max (k-w x) 0) = 0
    rw [max_eq_right (sub_nonpos.mpr (hkL.trans hw'.le)), min_eq_right (by positivity)]
  have hP : (∫ x, |v (x,t)| ∂μ) ≤
      16*(1+β⁻¹)*∑ i : Fin n, ∫ x, |H (x,t) i| ∂μ := by
    have := Regularity.Internal.dr6_1_zero_set_poincare (by omega : 1 ≤ n) (by norm_num : (0:ℝ)<8)
      hβ hβ1 f E hEm hED hsize hzero
    simpa only [f, D, μ, HilbertVec.toVec,
      show (2:ℝ)*8 = 16 by norm_num] using this
  let low := {x | w x ≤ k/2}
  let band := {x | k/2 < w x ∧ w x < k}
  have hmLow : NullMeasurableSet low μ := nullMeasurableSet_le hu.1.aemeasurable aemeasurable_const
  have hmBand : NullMeasurableSet band μ :=
    (nullMeasurableSet_lt aemeasurable_const hu.1.aemeasurable).inter
      (nullMeasurableSet_lt hu.1.aemeasurable aemeasurable_const)
  have hg1 := hG.integrable p.q_one_lt.le
  have hv1 := hv.integrable p.q_one_lt.le
  have hlow : (k/2)*μ.real low ≤ ∫ x, |v (x,t)| ∂μ := by
    calc
      _ = ∫ x in low, k/2 ∂μ := by
        rw [integral_const, measureReal_restrict_apply_univ, smul_eq_mul, mul_comm]
      _ = ∫ x, low.indicator (fun _ => k/2) x ∂μ := (integral_indicator₀ hmLow).symm
      _ ≤ _ := integral_mono ((integrable_const _).indicator₀ hmLow) hv1.abs (fun x => by
        by_cases hx : x ∈ low
        · rw [indicator_of_mem hx]
          change k/2 ≤ |min (k/2) (max (k-w x) 0)|
          rw [min_eq_left (le_max_of_le_left (by change w x ≤ k/2 at hx; linarith)),
            abs_of_nonneg (by positivity)]
        · rw [indicator_of_notMem hx]
          exact abs_nonneg _)
  have hcoord (i : Fin n) : (∫ x, |H (x,t) i| ∂μ) ≤ ∫ x in band, ‖G (x,t)‖ ∂μ := by
    rw [← integral_indicator₀ hmBand]
    apply integral_mono ((hH.eval_piLp i).integrable p.q_one_lt.le).abs (hg1.norm.indicator₀ hmBand)
    intro x
    by_cases hx : x ∈ band
    · rw [indicator_of_mem hx]
      have h := PiLp.norm_apply_le (G (x,t)) i
      change k/2 < u (x,t) ∧ u (x,t) < k at hx
      simpa only [H, if_pos hx, PiLp.neg_apply, abs_neg, Real.norm_eq_abs] using h
    · rw [indicator_of_notMem hx]
      change ¬ (k/2 < u (x,t) ∧ u (x,t) < k) at hx
      simp only [H, if_neg hx, PiLp.zero_apply, abs_zero, le_rfl]
  refine hlow.trans (hP.trans ?_)
  calc
    _ ≤ 16*(1+β⁻¹)*∑ _i : Fin n, (∫ x in band, ‖G (x,t)‖ ∂μ) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hcoord i) (by positivity)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

public theorem _root_.PParabolic.Coefficient.Internal.strict_slice_band_bound_radius_eight {n : ℕ} (hn : 2 ≤ n) {p : Exponent} {a b k β L : ℝ}
    (hk : 0 < k) (hkL : k ≤ L) (hβ : 0 < β) (hβ1 : β ≤ 1)
    {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hE : HasEnergyOn p (Metric.ball 0 8) a b u G)
    (hfrac : ∀ᵐ t ∂volume.restrict (Ioo a b),
      β*(volume (Metric.ball (0 : Space n) 8)).toReal ≤
        (volume {x | x ∈ Metric.ball (0 : Space n) 8 ∧ L < u (x,t)}).toReal) :
    ∀ᵐ t ∂volume.restrict (Ioo a b),
      (k/2)*(volume.restrict (Metric.ball (0 : Space n) 8)).real {x | u (x,t) ≤ k/2} ≤
        (16*(1+β⁻¹)*(n:ℝ)) * ∫ x in {x | k/2 < u (x,t) ∧ u (x,t) < k}, ‖G (x,t)‖
          ∂volume.restrict (Metric.ball (0 : Space n) 8) :=
  _root_.PParabolic.Coefficient.Harnack.strict_slice_band_bound_radius_eight hn hk hkL hβ hβ1 hE hfrac

private theorem exists_forward_band_energy_on_log_window (n : ℕ) (hn : 2 ≤ n) (p : Exponent)
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ C > 0, ∀ (s S k : ℝ), 0 < S → 0 < k → k^2 ≤ k^p.val*S →
      ∀ (U : Set (Space n × ℝ)) (A : StructureOperator n) [IsPStructure p ν Λ A]
        (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
        let Q := spaceTimeCylinder (Metric.ball (0 : Space n) 16) s (s+S)
        let W := spaceTimeCylinder (Metric.ball (0 : Space n) 8) (s+S/2) (s+S)
        Q ⊆ U → IsWeakSupersolutionWith p A U u G →
        (∀ᵐ z ∂volume.restrict Q, 0 ≤ u z) →
        let g := fun z => ‖dr8DeficitGradient k u G z‖^p.val
        Integrable g (volume.restrict W) ∧ ∫ z in W, g z ≤ C*k^p.val*S := by
  obtain ⟨C, hC, henergy⟩ := Harnack.Internal.dr8_exists_deficit_energy_after n hn p hν hΛ
  obtain ⟨η,B,hB,hη,hcη,hsη,hη01,hηone,hgrad⟩ := exists_cube_cutoff (n := n)
    (r := 8) (R := 12) (by norm_num) (by norm_num)
  let D := Metric.ball (0 : Space n) 12
  let V := (volume D).toReal
  have hDf : volume D ≠ ⊤ := Metric.isBounded_ball.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hDf
  have hV : 0 < V := ENNReal.toReal_pos (Metric.measure_ball_pos volume _ (by norm_num)).ne' hDf
  let C₁ := C*(1+B^p.val)*V
  refine ⟨C₁, by dsimp only [C₁]; positivity, ?_⟩
  intro s S k hS hk hkS U A _ u G Q W hQU hu hnon g
  obtain ⟨b,hbMon,hb,hbUnion⟩ := exists_log_window_exhaustion s hS
  let D₈ := Metric.ball (0 : Space n) 8
  let a := s+S/4
  let c := s+S/2
  let f := fun z => ‖dr8DeficitGradient k u G z‖ₑ^p.val
  have hDcl : closure D ⊆ Metric.ball (0 : Space n) 16 :=
    Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball (by norm_num))
  have hac : a < c := by dsimp only [a,c]; linarith
  have ha : s < a := by dsimp only [a]; linarith
  have hbound (j : ℕ) : ∫⁻ z in spaceTimeCylinder D₈ c (b j), f z ≤
      ENNReal.ofReal (C₁*k^p.val*S) := by
    let t := b j
    have hct : c < t := (hb j).1
    have htS : t < s+S := (hb j).2
    have hQt : closure D ×ˢ Icc a t ⊆ Q := by
      exact Set.prod_mono hDcl (fun r hr => ⟨ha.trans_le hr.1, hr.2.trans_lt htS⟩)
    have hsub : spaceTimeCylinder D a t ⊆ Q :=
      (Set.prod_mono subset_closure Ioo_subset_Icc_self).trans hQt
    have hsup := hu.restrict (Metric.isOpen_ball.prod isOpen_Ioo) (hsub.trans hQU)
    have hE := hu.1.rawEnergy.2.2 D Metric.isOpen_ball Metric.isBounded_ball.isCompact_closure
      a t (hac.trans hct) (hQt.trans hQU)
    have hW : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D a t), 0 ≤ dr8Deficit k u z ∧ dr8Deficit k u z ≤ k := by
      filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) hnon] with z hz
      exact ⟨le_max_right _ _, max_le (sub_le_self _ hz) hk.le⟩
    have hnon' : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D a t), 0 ≤ u z :=
      ae_mono (Measure.restrict_mono hsub le_rfl) hnon
    have he := henergy A D a c t k k u G η Metric.isOpen_ball Metric.isBounded_ball hac hct
      hsup hE (by rwa [sub_self])
      hη hcη hsη hη01 hk.le
    have hden : 0 < c-a := sub_pos.mpr hac
    let μx := spatialMeasure D
    let μt := volume.restrict (Ioo a c)
    have hWac : ∀ᵐ z ∂μx.prod μt, 0 ≤ dr8Deficit k u z ∧ dr8Deficit k u z ≤ k := by
      rw [show μx.prod μt = volume.restrict (spaceTimeCylinder D a c) from Measure.prod_restrict _ _]
      exact ae_mono (Measure.restrict_mono (Set.prod_mono subset_rfl (Ioo_subset_Ioo_right hct.le)) le_rfl) hW
    have hswap : MeasurePreserving Prod.swap (μt.prod μx) (μx.prod μt) := Measure.measurePreserving_swap
    have hWslice := Measure.ae_ae_of_ae_prod (hswap.quasiMeasurePreserving.ae hWac)
    have hA : (∫⁻ s in Ioo a c, dr8WeightedSliceMoment p D η (dr8Deficit k u) s) ≤
        ENNReal.ofReal (c-a)*(ENNReal.ofReal (k^2)*volume D) := by
      calc
        _ ≤ ∫⁻ _s in Ioo a c, ENNReal.ofReal (k^2)*volume D := by
          apply lintegral_mono_ae
          filter_upwards [hWslice] with s hs
          calc
            _ ≤ ∫⁻ _x, ENNReal.ofReal (k^2) ∂μx := by
              apply lintegral_mono_ae
              filter_upwards [hs] with x hx
              have hh : ‖η x‖ₑ ≤ 1 := by
                rw [Real.enorm_eq_ofReal (hη01 x).1]
                exact ENNReal.ofReal_le_one.mpr (hη01 x).2
              change 0 ≤ dr8Deficit k u (x,s) ∧ dr8Deficit k u (x,s) ≤ k at hx
              change ‖dr8Deficit k u (x,s)‖ₑ^(2:ℝ) * ‖η x‖ₑ^p.val ≤ _
              rw [Real.enorm_eq_ofReal hx.1, ENNReal.rpow_two, ← ENNReal.ofReal_pow hx.1]
              exact (mul_le_of_le_one_right' (ENNReal.rpow_le_one hh p.pos.le)).trans
                (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hx.1 hx.2 2))
            _ = _ := by simp only [lintegral_const, μx, spatialMeasure, Measure.restrict_apply_univ]
        _ = _ := by simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]; ac_rfl
    have hInit : (ENNReal.ofReal (c-a))⁻¹ *
        (∫⁻ s in Ioo a c, dr8WeightedSliceMoment p D η (dr8Deficit k u) s) ≤
        ENNReal.ofReal (k^p.val*S*V) := by
      have hh := mul_le_mul' (a := (ENNReal.ofReal (c-a))⁻¹) le_rfl hA
      rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hden).ne'
        ENNReal.ofReal_ne_top, one_mul, ← ENNReal.ofReal_toReal hDf,
        ← ENNReal.ofReal_mul (sq_nonneg k)] at hh
      exact hh.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hkS hV.le))
    have hVt : volume (spaceTimeCylinder D a t) ≤ ENNReal.ofReal (V*S) := by
      change ((volume : Measure (Space n)).prod (volume : Measure ℝ)) (D ×ˢ Ioo a t) ≤ _
      rw [Measure.prod_prod, Real.volume_Ioo, ← ENNReal.ofReal_toReal hDf,
        ← ENNReal.ofReal_mul hV.le]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by linarith) hV.le)
    have hErr : dr8CutoffError p D a t ⟨η, hη⟩ (dr8Deficit k u) ≤ ENNReal.ofReal (k^p.val*B^p.val*V*S) := by
      calc
        _ ≤ ∫⁻ _z in spaceTimeCylinder D a t, ENNReal.ofReal (k^p.val*B^p.val) := by
          apply lintegral_mono_ae
          filter_upwards [hW] with z hz
          rw [Real.enorm_eq_ofReal hz.1, ← ofReal_norm,
            ENNReal.ofReal_rpow_of_nonneg hz.1 p.pos.le,
            ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) p.pos.le,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg hz.1 _)]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul
            (Real.rpow_le_rpow hz.1 hz.2 p.pos.le)
            (Real.rpow_le_rpow (norm_nonneg _) (hgrad z.1) p.pos.le)
            (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg hk.le _))
        _ ≤ _ := by
          rw [lintegral_const, Measure.restrict_apply_univ]
          exact (mul_le_mul' le_rfl hVt).trans_eq (by
            rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ k^p.val*B^p.val)]
            congr 1; ring)
    have hgradBound : dr8WeightedGradientMoment p D c t η (dr8DeficitGradient k u G) ≤
        ENNReal.ofReal (C₁*k^p.val*S) := by
      refine le_add_self.trans (he.trans ((mul_le_mul' le_rfl (add_le_add hInit hErr)).trans_eq ?_))
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hC.le]
      congr 1
      dsimp only [C₁]
      ring
    apply le_trans _ hgradBound
    have hsub₈ : spaceTimeCylinder D₈ c t ⊆ spaceTimeCylinder D c t :=
      Set.prod_mono (Metric.ball_subset_ball (by norm_num)) subset_rfl
    have heq : ∫⁻ z in spaceTimeCylinder D₈ c t, f z =
        ∫⁻ z in spaceTimeCylinder D₈ c t, ‖η z.1‖ₑ^p.val * f z := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) (s := spaceTimeCylinder D₈ c t)
        (Metric.isOpen_ball.measurableSet.prod measurableSet_Ioo)] with z hz
      rw [hηone z.1 hz.1, enorm_one, ENNReal.one_rpow, one_mul]
    rw [heq]
    exact lintegral_mono_set hsub₈
  have hUnion : (⋃ j, spaceTimeCylinder D₈ c (b j)) = W := by
    change (⋃ j, D₈ ×ˢ Ioo c (b j)) = D₈ ×ˢ Ioo c (s+S)
    rw [← prod_iUnion, hbUnion]
  have hmon : Monotone (fun j => spaceTimeCylinder D₈ c (b j)) :=
    fun i j hij => Set.prod_mono subset_rfl (Ioo_subset_Ioo_right (hbMon hij))
  have hfin : ∫⁻ z in W, f z ≤ ENNReal.ofReal (C₁*k^p.val*S) := by
    rw [← hUnion, setLIntegral_iUnion_of_directed _ hmon.directed_le]
    exact iSup_le hbound
  have hWU : W ⊆ U := (Set.prod_mono (Metric.ball_subset_ball (by norm_num : (8:ℝ) ≤ 16))
    (Ioo_subset_Ioo_left (by linarith : s ≤ s+S/2))).trans hQU
  have hraw := (hu.restrict (Metric.isOpen_ball.prod isOpen_Ioo) hWU).1.rawEnergy
  have hGm : AEStronglyMeasurable (dr8DeficitGradient k u G) (volume.restrict W) := by
    have hs := nullMeasurableSet_lt hraw.1.aemeasurable (aemeasurable_const (b := k))
    apply (hraw.2.1.neg.indicator₀ hs).congr
    exact Eventually.of_forall fun z => by
      by_cases hz : u z < k <;> simp [dr8DeficitGradient, hz, Pi.neg_apply]
  have hfg : (fun z => ENNReal.ofReal (g z)) = f := by
    funext z
    dsimp only [g,f]
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) p.pos.le]
  have hg0 : ∀ᵐ z ∂volume.restrict W, 0 ≤ g z := Eventually.of_forall fun z =>
    Real.rpow_nonneg (norm_nonneg _) _
  have hgi : Integrable g (volume.restrict W) :=
    ⟨(continuous_id.rpow_const (fun _ => Or.inr p.pos.le)).comp_aestronglyMeasurable hGm.norm, (hasFiniteIntegral_iff_ofReal hg0).mpr
      (by rw [hfg]; exact hfin.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hgi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hg0 hgi.1, hfg]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hfin).trans_eq (ENNReal.toReal_ofReal (by positivity))

public theorem _root_.PParabolic.Coefficient.Internal.exists_forward_band_energy_on_log_window (n : ℕ) (hn : 2 ≤ n) (p : Exponent)
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ C > 0, ∀ (s S k : ℝ), 0 < S → 0 < k → k^2 ≤ k^p.val*S →
      ∀ (U : Set (Space n × ℝ)) (A : StructureOperator n) [IsPStructure p ν Λ A]
        (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
        let Q := spaceTimeCylinder (Metric.ball (0 : Space n) 16) s (s+S)
        let W := spaceTimeCylinder (Metric.ball (0 : Space n) 8) (s+S/2) (s+S)
        Q ⊆ U → IsWeakSupersolutionWith p A U u G →
        (∀ᵐ z ∂volume.restrict Q, 0 ≤ u z) →
        let g := fun z => ‖Coefficient.Internal.deficitGradient k u G z‖^p.val
        Integrable g (volume.restrict W) ∧ ∫ z in W, g z ≤ C*k^p.val*S :=
  _root_.PParabolic.Coefficient.Harnack.exists_forward_band_energy_on_log_window n hn p hν hΛ

/-- Low-set decay on the upper half of the logarithmic window. -/
private theorem exists_log_window_low_set (n : ℕ) (hn : 2 ≤ n) (p : Exponent)
    (hp : p.val < 2) {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ)
    (β : ℝ) (hβ : 0 < β) (hβ1 : β ≤ 1) :
    ∃ C > 0, ∀ (m : ℕ), 1 ≤ m → ∀ (L₀ s S : ℝ), 0 < L₀ → 2*L₀^(2-p.val) ≤ S →
      let D := Metric.ball (0 : Space n) 8
      let Q := spaceTimeCylinder (Metric.ball (0 : Space n) 16) s (s+S)
      let W := spaceTimeCylinder D (s+S/2) (s+S)
      ∀ (U : Set (Space n × ℝ)) (A : StructureOperator n) [IsPStructure p ν Λ A]
        (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
        Q ⊆ U → IsWeakSupersolutionWith p A U u G →
        (∀ᵐ z ∂volume.restrict Q, 0 ≤ u z) →
        (∀ᵐ t ∂volume.restrict (Ioo s (s+S)), β*(volume D).toReal ≤
          (volume {x | x ∈ D ∧ L₀ < u (x,t)}).toReal) →
        volume (W ∩ {z | u z < L₀/(2:ℝ)^m}) ≤ ENNReal.ofReal
          (C*S*(m:ℝ)^(-((p.val-1)/p.val))) := by
  obtain ⟨C₀,hC₀,henergy⟩ := exists_forward_band_energy_on_log_window n hn p hν hΛ
  let D := Metric.ball (0 : Space n) 8
  let V := (volume D).toReal
  have hDf : volume D ≠ ⊤ := Metric.isBounded_ball.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hDf
  have hV : 0 < V := ENNReal.toReal_pos (Metric.measure_ball_pos volume _ (by norm_num)).ne' hDf
  let H := 16*(1+β⁻¹)*(n:ℝ)
  let E := 2*C₀/V
  let K := (2*H)^(p.val/(p.val-1))*E^(1/(p.val-1))
  let C₁ := (V/2)*K^((p.val-1)/p.val)
  have hH : 0 < H := by dsimp only [H]; positivity
  have hE : 0 < E := by dsimp only [E]; positivity
  have hC₁ : 0 < C₁ := by dsimp only [C₁,K]; positivity
  refine ⟨C₁, hC₁, ?_⟩
  intro m hm L₀ s S hL₀ hLS D' Q W U A _ u G hQU hu hnon hfrac
  have hS : 0 < S := (mul_pos (by norm_num) (Real.rpow_pos_of_pos hL₀ _)).trans_le hLS
  have hDcl : closure D ⊆ Metric.ball (0 : Space n) 16 :=
    Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball (by norm_num))
  have hDW : W ⊆ Q := Set.prod_mono (subset_closure.trans hDcl)
    (Ioo_subset_Ioo_left (by linarith : s ≤ s+S/2))
  have hraw := (hu.restrict (Metric.isOpen_ball.prod isOpen_Ioo) (hDW.trans hQU)).1.rawEnergy
  have hnonW := ae_mono (Measure.restrict_mono hDW le_rfl) hnon
  have hvol : (volume.restrict W).real univ = V*S/2 := by
    change (volume.restrict (spaceTimeCylinder D (s+S/2) (s+S))).real univ = _
    rw [← show cylinderMeasure D (s+S/2) (s+S) = volume.restrict (spaceTimeCylinder D (s+S/2) (s+S))
      from Measure.prod_restrict _ _]
    rw [Measure.real, Regularity.Internal.dr64_cylinderMeasure_univ_export,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith : 0 ≤ (s+S)-(s+S/2))]
    change V*((s+S)-(s+S/2)) = _
    ring
  have hEb (j : ℕ) (_hj : j < m) :
      let l := L₀/(2:ℝ)^j
      Integrable (fun z => ‖dr8DeficitGradient l u G z‖^p.val) (volume.restrict W) ∧
        (∫ z in W, ‖dr8DeficitGradient l u G z‖^p.val) ≤ C₀*l^p.val*S := by
    let l := L₀/(2:ℝ)^j
    have hl : 0 < l := by dsimp only [l]; positivity
    have hlL : l ≤ L₀ := div_le_self hL₀.le (one_le_pow₀ (by norm_num))
    have ht : l^(2-p.val) ≤ S :=
      (Real.rpow_le_rpow hl.le hlL (sub_nonneg.mpr hp.le)).trans
        ((le_mul_of_one_le_left (Real.rpow_nonneg hL₀.le _) (by norm_num : (1:ℝ) ≤ 2)).trans hLS)
    have hpow : l^2 = l^p.val*l^(2-p.val) := by
      rw [← Real.rpow_add hl, show p.val+(2-p.val) = 2 by ring, Real.rpow_two]
    exact henergy s S l hS hl (hpow ▸ mul_le_mul_of_nonneg_left ht (Real.rpow_nonneg hl.le _))
      U A u G hQU hu hnon
  have hSlice (j : ℕ) (_hj : j < m) :
      let l := L₀/(2:ℝ)^j
      ∀ᵐ t ∂volume.restrict (Ioo (s+S/2) (s+S)),
        (l/2)*(spatialMeasure D).real {x | u (x,t) < L₀/(2:ℝ)^(j+1)} ≤
          H * ∫ x in {x | L₀/(2:ℝ)^(j+1) ≤ u (x,t) ∧ u (x,t) < l}, ‖G (x,t)‖ ∂spatialMeasure D := by
    let l := L₀/(2:ℝ)^j
    have hl : 0 < l := by dsimp only [l]; positivity
    have hlL : l ≤ L₀ := div_le_self hL₀.le (one_le_pow₀ (by norm_num))
    have hhalf : L₀/(2:ℝ)^(j+1) = l/2 := by rw [pow_succ, ← div_div]
    obtain ⟨b,_,hb,huni⟩ := exists_log_window_exhaustion s hS
    rw [← huni, ae_restrict_iUnion_iff]
    intro i
    have htSub : Icc (s+S/2) (b i) ⊆ Ioo s (s+S) := fun t ht =>
      ⟨(by linarith : s < s+S/2).trans_le ht.1, ht.2.trans_lt (hb i).2⟩
    have hloc : closure D ×ˢ Icc (s+S/2) (b i) ⊆ U := (Set.prod_mono hDcl htSub).trans hQU
    let : IsFiniteMeasure (volume.restrict (Ioo (S/8) (b i))) :=
      isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
    have hEn := hu.1.rawEnergy.2.2 D Metric.isOpen_ball Metric.isBounded_ball.isCompact_closure
      (s+S/2) (b i) (hb i).1 hloc
    have hfrac' := ae_mono (Measure.restrict_mono (Ioo_subset_Ioo (by linarith : s ≤ s+S/2)
      (hb i).2.le) le_rfl) hfrac
    filter_upwards [strict_slice_band_bound_radius_eight hn hl hlL hβ hβ1 hEn hfrac',
      Analysis.Internal.ae_memLp_sections p hEn.gradient_memLp] with t ht htG
    change (l/2)*(volume.restrict D).real {x | u (x,t) < L₀/(2:ℝ)^(j+1)} ≤ _
    rw [hhalf]
    have hLow : (volume.restrict D).real {x | u (x,t) < l/2} ≤
        (volume.restrict D).real {x | u (x,t) ≤ l/2} :=
      measureReal_mono (fun x (hx : u (x,t) < l/2) => hx.le) (measure_ne_top _ _)
    refine (mul_le_mul_of_nonneg_left hLow (by positivity)).trans (ht.trans ?_)
    exact mul_le_mul_of_nonneg_left (setIntegral_mono_set (htG.norm.integrable p.q_one_lt.le).integrableOn
      (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall fun x (hx : l/2 < u (x,t) ∧ u (x,t) < l) => ⟨hx.1.le,hx.2⟩)) hH.le
  have hmass (j : ℕ) (hj : j < m) :
      let l := L₀/(2:ℝ)^j
      Integrable (fun z => ‖if u z < l then -G z else 0‖^p.val) (volume.restrict W) ∧
        (∫ z in W, ‖if u z < l then -G z else 0‖^p.val) ≤
          E*l^p.val*(volume.restrict W).real univ := by
    let l := L₀/(2:ℝ)^j
    obtain ⟨hi,hb⟩ := hEb j hj
    refine ⟨hi, hb.trans_eq ?_⟩
    rw [hvol]
    dsimp only [E]
    field_simp [hV.ne']
  have hlow := Regularity.Internal.Resolutivity.Regularity.dr87_complete
    (by omega : 1 ≤ n) p (0 : Space n) 8 (s+S/2) (s+S) L₀ H E
    (by norm_num) (by linarith) hL₀ hH hE m (by omega) u G hraw hnonW hSlice hmass
  change (volume.restrict W).real (W ∩ {z | u z < L₀/(2:ℝ)^m}) ≤
    (K/(m:ℝ))^((p.val-1)/p.val) * (volume.restrict W).real univ at hlow
  have hWm : MeasurableSet W := Metric.isOpen_ball.measurableSet.prod measurableSet_Ioo
  rw [Measure.real, Measure.restrict_apply' hWm, inter_eq_left.mpr inter_subset_left, hvol] at hlow
  have hfin : volume (W ∩ {z | u z < L₀/(2:ℝ)^m}) ≠ ⊤ :=
    ne_top_of_le_ne_top (Metric.isBounded_ball.prod
      (Metric.isBounded_Ioo (s+S/2) (s+S))).measure_lt_top.ne (measure_mono inter_subset_left)
  rw [← ENNReal.ofReal_toReal hfin]
  apply ENNReal.ofReal_le_ofReal (hlow.trans_eq ?_)
  rw [Real.div_rpow (by dsimp only [K]; positivity) (Nat.cast_nonneg m),
    Real.rpow_neg (Nat.cast_nonneg m)]
  dsimp only [C₁]
  ring

public theorem _root_.PParabolic.Coefficient.Internal.exists_log_window_low_set (n : ℕ) (hn : 2 ≤ n) (p : Exponent)
    (hp : p.val < 2) {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ)
    (β : ℝ) (hβ : 0 < β) (hβ1 : β ≤ 1) :
    ∃ C > 0, ∀ (m : ℕ), 1 ≤ m → ∀ (L₀ s S : ℝ), 0 < L₀ → 2*L₀^(2-p.val) ≤ S →
      let D := Metric.ball (0 : Space n) 8
      let Q := spaceTimeCylinder (Metric.ball (0 : Space n) 16) s (s+S)
      let W := spaceTimeCylinder D (s+S/2) (s+S)
      ∀ (U : Set (Space n × ℝ)) (A : StructureOperator n) [IsPStructure p ν Λ A]
        (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
        Q ⊆ U → IsWeakSupersolutionWith p A U u G →
        (∀ᵐ z ∂volume.restrict Q, 0 ≤ u z) →
        (∀ᵐ t ∂volume.restrict (Ioo s (s+S)), β*(volume D).toReal ≤
          (volume {x | x ∈ D ∧ L₀ < u (x,t)}).toReal) →
        volume (W ∩ {z | u z < L₀/(2:ℝ)^m}) ≤ ENNReal.ofReal
          (C*S*(m:ℝ)^(-((p.val-1)/p.val))) :=
  _root_.PParabolic.Coefficient.Harnack.exists_log_window_low_set n hn p hp hν hΛ β hβ hβ1

end PParabolic.Coefficient.Harnack

namespace PParabolic.Coefficient.Continuity.Internal

open Set Filter MeasureTheory
open scoped ENNReal Topology

open Regularity.Internal.Resolutivity.Regularity (dr86Cube_eq_ball logarithmic_clock)

private theorem forward_from_selected_slice {n : ℕ} {p : Exponent} {A : StructureOperator n}
    {U : Set (Space n × ℝ)} {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    {d t M δ a η : ℝ} (ht : 0 ≤ t) (_hM : 0 < M) (hta : t ≤ a) (hη : η ≤ M/2)
    (hend : t + (M^(2-p.val)*(4:ℝ)^p.val)*d = δ)
    (hroom : closure (cube (n := n) 4 0) ×ˢ Icc 0 δ ⊆ U)
    (hnon : ∀ᵐ z ∂volume.restrict (cube (n := n) 16 0 ×ˢ Ioo 0 δ), 0 ≤ u z)
    (hfloor : ∀ᵐ x ∂volume.restrict (cube (n := n) 4 0), M ≤ u (x,t))
    (htrace : Tendsto (fun h : ℝ => (ENNReal.ofReal h)⁻¹ * ∫⁻ v in Ioo 0 h,
      eLpNorm (fun x => u (x,t+v)-u (x,t)) 1 (volume.restrict (cube (n := n) 4 0))) (𝓝[>] 0) (𝓝 0))
    (hforward : let T := M^(2-p.val)*(4:ℝ)^p.val
      IsWeakSupersolutionWith p A U u G →
      closure (cube (n := n) 4 0) ×ˢ Icc t (t+T*d) ⊆ U →
      (∀ᵐ z ∂volume.restrict (cube (n := n) 4 0 ×ˢ Ioo t (t+T*d)), 0 ≤ u z) →
      (∀ᵐ x ∂volume.restrict (cube (n := n) 4 0), M ≤ u (x,t)) →
      Tendsto (fun h : ℝ => (ENNReal.ofReal h)⁻¹ * ∫⁻ v in Ioo 0 h,
        eLpNorm (fun x => u (x,t+v)-u (x,t)) 1 (volume.restrict (cube (n := n) 4 0))) (𝓝[>] 0) (𝓝 0) →
      ∀ᵐ z ∂volume.restrict (cube (n := n) (4/2) 0 ×ˢ Ioo t (t+T*d)), M/2 ≤ u z)
    (hu : IsWeakSupersolutionWith p A U u G) :
    ∀ᵐ z ∂volume.restrict (cube (n := n) 2 0 ×ˢ Ioo a δ), η ≤ u z := by
  let T := M^(2-p.val)*(4:ℝ)^p.val
  have hroom' : closure (cube (n := n) 4 0) ×ˢ Icc t (t+T*d) ⊆ U := by
    rw [hend]
    exact (Set.prod_mono Subset.rfl (Icc_subset_Icc_left ht)).trans hroom
  have hnon' : ∀ᵐ z ∂volume.restrict (cube (n := n) 4 0 ×ˢ Ioo t (t+T*d)), 0 ≤ u z := by
    rw [hend]
    have hD : cube (n := n) 4 0 ⊆ cube (n := n) 16 0 :=
      fun x hx i => (hx i).trans_le (by norm_num)
    exact ae_mono (Measure.restrict_mono (Set.prod_mono hD (Ioo_subset_Ioo_left ht)) le_rfl) hnon
  have hfinal := hforward hu hroom' hnon' hfloor htrace
  rw [hend, show (4:ℝ)/2 = 2 by norm_num] at hfinal
  have hfinal' : ∀ᵐ z ∂volume.restrict (cube (n := n) 2 0 ×ˢ Ioo a δ), M/2 ≤ u z :=
    ae_mono (Measure.restrict_mono (Set.prod_mono Subset.rfl (Ioo_subset_Ioo_left hta)) le_rfl) hfinal
  exact hfinal'.mono fun _ hz => hη.trans hz

public theorem _root_.PParabolic.Coefficient.Internal.forward_from_selected_slice {n : ℕ} {p : Exponent} {A : StructureOperator n}
    {U : Set (Space n × ℝ)} {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    {d t M δ a η : ℝ} (ht : 0 ≤ t) (_hM : 0 < M) (hta : t ≤ a) (hη : η ≤ M/2)
    (hend : t + (M^(2-p.val)*(4:ℝ)^p.val)*d = δ)
    (hroom : closure (cube (n := n) 4 0) ×ˢ Icc 0 δ ⊆ U)
    (hnon : ∀ᵐ z ∂volume.restrict (cube (n := n) 16 0 ×ˢ Ioo 0 δ), 0 ≤ u z)
    (hfloor : ∀ᵐ x ∂volume.restrict (cube (n := n) 4 0), M ≤ u (x,t))
    (htrace : Tendsto (fun h : ℝ => (ENNReal.ofReal h)⁻¹ * ∫⁻ v in Ioo 0 h,
      eLpNorm (fun x => u (x,t+v)-u (x,t)) 1 (volume.restrict (cube (n := n) 4 0))) (𝓝[>] 0) (𝓝 0))
    (hforward : let T := M^(2-p.val)*(4:ℝ)^p.val
      IsWeakSupersolutionWith p A U u G →
      closure (cube (n := n) 4 0) ×ˢ Icc t (t+T*d) ⊆ U →
      (∀ᵐ z ∂volume.restrict (cube (n := n) 4 0 ×ˢ Ioo t (t+T*d)), 0 ≤ u z) →
      (∀ᵐ x ∂volume.restrict (cube (n := n) 4 0), M ≤ u (x,t)) →
      Tendsto (fun h : ℝ => (ENNReal.ofReal h)⁻¹ * ∫⁻ v in Ioo 0 h,
        eLpNorm (fun x => u (x,t+v)-u (x,t)) 1 (volume.restrict (cube (n := n) 4 0))) (𝓝[>] 0) (𝓝 0) →
      ∀ᵐ z ∂volume.restrict (cube (n := n) (4/2) 0 ×ˢ Ioo t (t+T*d)), M/2 ≤ u z)
    (hu : IsWeakSupersolutionWith p A U u G) :
    ∀ᵐ z ∂volume.restrict (cube (n := n) 2 0 ×ˢ Ioo a δ), η ≤ u z :=
  _root_.PParabolic.Coefficient.Continuity.Internal.forward_from_selected_slice ht _hM hta hη hend hroom hnon hfloor htrace hforward hu

/-- In dimension at least two and for p < 2, the unit-cylinder expansion of positivity gives a
terminal lower bound with constants independent of the structural field and weak supersolution. -/
private theorem exists_singular_unit_positivity (n : ℕ) (hn : 2 ≤ n) (p : Exponent)
    (hp : p.val < 2) {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ η δ ε : ℝ, η ∈ Ioo 0 1 ∧ δ ∈ Ioo 0 1 ∧ ε ∈ Ioo 0 1 ∧
      Dr8UnitPositivityEstimate n p ν Λ (1/2) η δ (1-ε) := by
  have hn₁ : 1 ≤ n := by omega
  have hpq : 0 < 2-p.val := sub_pos.mpr hp
  obtain ⟨δ,L,γ,hδ,hδ₁,hL,hγ,hγ₁,hDonor⟩ :=
    Harnack.exists_donor_persistence_of_right_l1_trace_all_exponents n hn p hν hΛ
      (1/2) (by norm_num) (by norm_num)
  obtain ⟨dmax, hdmax, hforward⟩ := Harnack.Internal.exists_forward_lower_of_average_trace n hn p hν hΛ
  obtain ⟨β,hβ,_,hreceive⟩ := exists_log_window_receiver n hn p (mul_pos hδ hν) (mul_pos hδ hΛ)
  let D (r : ℝ) := cube (n := n) r 0
  have hball {r : ℝ} (hr : 0 < r) : D r = Metric.ball (0 : Space n) r := dr86Cube_eq_ball hn₁ hr _
  have hVol (r : ℝ) (hr : 0 < r) : 0 < volume.real (D r) := by
    rw [measureReal_def, hball hr]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos volume _ hr).ne' Metric.isBounded_ball.measure_lt_top.ne
  have hVfin (r : ℝ) (hr : 0 < r) : volume (D r) ≠ ⊤ := by
    rw [hball hr]
    exact Metric.isBounded_ball.measure_lt_top.ne
  let γ' := γ * volume.real (D 4) / volume.real (D 8)
  have hγ' : 0 < γ' := div_pos (mul_pos hγ (hVol 4 (by norm_num))) (hVol 8 (by norm_num))
  have hγ'₁ : γ' ≤ 1 := (div_le_one (hVol 8 (by norm_num))).mpr
    ((mul_le_of_le_one_left (hVol 4 (by norm_num)).le (hγ₁.trans (by norm_num))).trans
      (measureReal_mono (fun x hx i => (hx i).trans_le (by norm_num : (4:ℝ) ≤ 8))
        (hVfin 8 (by norm_num))))
  obtain ⟨C,hC,hBand⟩ :=
    Harnack.exists_log_window_low_set n hn p hp (mul_pos hδ hν) (mul_pos hδ hΛ) γ' hγ' hγ'₁
  let q := (p.val-1)/p.val
  have hq : 0 < q := div_pos (sub_pos.mpr p.one_lt) p.pos
  have hlimit : Tendsto (fun j : ℕ => (j:ℝ)^(-q)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hq).comp tendsto_natCast_atTop_atTop
  have hbound : ∀ᶠ j : ℕ in atTop, (j:ℝ)^(-q) < β * volume.real (D 8)/(2*C) :=
    hlimit.eventually (gt_mem_nhds (div_pos (mul_pos hβ (hVol 8 (by norm_num))) (by positivity)))
  obtain ⟨J, hJpos, hJ⟩ := ((eventually_ge_atTop (1:ℕ)).and hbound).exists
  have hJ' : C*2*(J:ℝ)^(-q) ≤ β * volume.real (D 8) := by
    have hh := (lt_div_iff₀ (by positivity : 0 < 2*C)).mp hJ
    linarith only [hh]
  let ell := min L (1/2)
  have hell : 0 < ell := lt_min hL (by norm_num)
  have hell₁ : ell < 1 := (min_le_right _ _).trans_lt (by norm_num)
  let σ := ell / (2:ℝ)^(J+1)
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have hσ₁ : σ < 1 := (div_le_self hell.le (one_le_pow₀ (by norm_num))).trans_lt hell₁
  let d := min dmax (δ/(2*((4:ℝ)^p.val * σ^(2-p.val))))
  have hd : 0 < d := lt_min hdmax (by positivity)
  have hd' : d ≤ dmax := min_le_left _ _
  have hsmall : (4:ℝ)^p.val*d*σ^(2-p.val) < δ := by
    let B := (4:ℝ)^p.val*σ^(2-p.val)
    have hB : 0 < B := by dsimp [B]; positivity
    have hb : d ≤ δ/(2*B) := min_le_right _ _
    have hb' : d*(2*B) ≤ δ := (le_div_iff₀ (by positivity)).mp hb
    change (4:ℝ)^p.val*d*σ^(2-p.val) < δ
    have heq : (4:ℝ)^p.val*d*σ^(2-p.val) = d*B := by dsimp [B]; ring
    rw [heq]
    linarith only [hb', hδ]
  let τ₀ := Real.log (δ / ((4:ℝ)^p.val*d*σ^(2-p.val)))
  have hτ₀ : 0 < τ₀ := Real.log_pos ((one_lt_div (by positivity)).mpr hsmall)
  let k₀ := ell * Real.exp (τ₀/(2-p.val))
  let H := k₀^(2-p.val)
  have hk₀ : 0 < k₀ := mul_pos hell (Real.exp_pos _)
  have hH : 0 < H := Real.rpow_pos_of_pos hk₀ _
  let k := k₀/(2:ℝ)^J
  have hk : 0 < k := by dsimp [k]; positivity
  have hkH : k^(2-p.val) ≤ H := Real.rpow_le_rpow hk.le
    (div_le_self hk₀.le (one_le_pow₀ (by norm_num))) hpq.le
  let ε := Real.exp (-τ₀-2*H)
  let η := (1/2:ℝ)*σ*Real.exp (-2*H/(2-p.val))
  have hε : ε ∈ Ioo 0 1 := ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩
  have hη : η ∈ Ioo 0 1 := by
    refine ⟨by dsimp [η]; positivity, ?_⟩
    have hexp : Real.exp (-2*H/(2-p.val)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hpq.le)
    exact (mul_le_of_le_one_right (by positivity) hexp).trans_lt (by linarith)
  refine ⟨η,δ,ε,hη,⟨hδ,hδ₁⟩,hε,?_⟩
  intro A hA U u G hu hroom hnon hint htrace hmeasure
  let : IsPStructure p ν Λ A := hA
  have hsubD {r : ℝ} (hr : r ≤ 16) : D r ⊆ D 16 :=
    fun x hx i => (hx i).trans_le hr
  have hroom1 : closure (D 1) ×ˢ Icc 0 δ ⊆ U :=
    (Set.prod_mono (closure_mono (hsubD (by norm_num : (1:ℝ) ≤ 16)))
      Subset.rfl).trans hroom
  have hnon1 : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (D 1) 0 δ), 0 ≤ u z :=
    ae_mono (Measure.restrict_mono (Set.prod_mono (hsubD (by norm_num : (1:ℝ) ≤ 16)) Subset.rfl) le_rfl) hnon
  have hmeasure' : ENNReal.ofReal (1/2) * volume (D 1) ≤ (volume.restrict (D 1)) {x | 1 ≤ u (x,0)} := by
    have hD₁ : MeasurableSet (D 1) := by rw [hball one_pos]; exact Metric.isOpen_ball.measurableSet
    rw [Measure.restrict_apply' hD₁, inter_comm]
    have hfin : volume (D 1 ∩ {x | 1 ≤ u (x,0)}) ≠ ⊤ :=
      measure_ne_top_of_subset inter_subset_left (hVfin 1 one_pos)
    rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_toReal (hVfin 1 one_pos),
      ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (1/2:ℝ))]
    exact ENNReal.ofReal_le_ofReal hmeasure
  have hdonor : ∀ᵐ t ∂volume.restrict (Ioo 0 δ),
      ENNReal.ofReal γ * volume (D 4) ≤ volume {x ∈ D 4 | L < u (x,t)} := by
    have hball1 := hball (r := 1) one_pos
    have hball4 := hball (r := 4) (by norm_num)
    change Integrable (fun x => u (x,0)) (volume.restrict (D 1)) at hint
    change Dr8RawRightTrace (D 1) 0 u at htrace
    rw [hball1] at hroom1 hnon1 hint htrace hmeasure' 
    simpa only [hball4, Real.one_rpow, mul_one, zero_add] using
      hDonor 1 0 one_pos U A u G (fun x => u (x,0))
        (by simpa only [Real.one_rpow, mul_one, zero_add] using hroom1) hu
        (by simpa only [Real.one_rpow, mul_one, zero_add] using hnon1) hint htrace hmeasure'
  have hOpenRoom : D 16 ×ˢ Ioo 0 δ ⊆ U := (Set.prod_mono subset_closure Ioo_subset_Icc_self).trans hroom
  obtain ⟨B,_,_,hB,hwC,hwnon,_,_⟩ := exists_isClockSupersolutionWith_logarithmic (ν := ν) (Λ := Λ)
    hn₁ A hp 1 1 δ one_pos one_pos hδ 0 0 hu (by
      rw [mul_one, Real.one_rpow, Real.one_rpow, mul_one, mul_one, zero_add]
      exact hOpenRoom)
  let V := D 16 ×ˢ Ioi (0 : ℝ)
  let w (z : Space n × ℝ) := Real.exp (z.2/(2-p.val))*u (z.1,δ*(1-Real.exp (-z.2)))
  let Gw (z : Space n × ℝ) := Real.exp (z.2/(2-p.val)) • G (z.1,δ*(1-Real.exp (-z.2)))
  let Bδ : StructureOperator n := fun z ξ => δ • B z ξ
  let : IsPStructure p (δ*ν) (δ*Λ) Bδ := hB
  have hw₀ : ∀ᵐ z ∂volume.restrict V, 0 ≤ w z := by
    simpa only [Real.one_rpow, mul_one, one_mul, inv_one, zero_add, one_smul] using
      hwnon (by simpa only [Real.one_rpow, mul_one, zero_add] using hnon)
  have hwC' : IsClockSupersolutionWith p Bδ V w Gw (2-p.val)⁻¹ := by
    simpa only [Real.one_rpow, mul_one, one_mul, inv_one, zero_add, one_smul] using hwC
  have hw := hwC'.to_isWeakSupersolutionWith (ν := δ*ν) (Λ := δ*Λ) (inv_nonneg.mpr hpq.le) hw₀
  have hsub : spaceTimeCylinder (D 16) τ₀ (τ₀+2*H) ⊆ V :=
    Set.prod_mono Subset.rfl (fun _ hz => hτ₀.trans hz.1)
  have hw₀' : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (D 16) τ₀ (τ₀+2*H)), 0 ≤ w z :=
    ae_mono (Measure.restrict_mono hsub le_rfl) hw₀
  have hDensity := logarithmic_donor_density hn₁ p hp u (S := 2*H) hδ hell
    (show ell ≤ L from min_le_left _ _) hγ hτ₀ hdonor
  have hball16 := hball (r := 16) (by norm_num)
  have hball8 := hball (r := 8) (by norm_num)
  have hDensity' : ∀ᵐ t ∂volume.restrict (Ioo τ₀ (τ₀+2*H)),
      γ' * (volume (Metric.ball (0 : Space n) 8)).toReal ≤
        (volume {x | x ∈ Metric.ball (0 : Space n) 8 ∧ k₀ < w (x,t)}).toReal := by
    rw [← hball8]
    exact hDensity
  have hLow₀ := hBand J hJpos k₀ τ₀ (2*H) hk₀ le_rfl V Bδ w Gw
    (by simpa only [hball16] using hsub) hw
    (by simpa only [hball16] using hw₀') hDensity'
  have hLow : volume.real {z ∈ D 8 ×ˢ Ioo (τ₀+H) (τ₀+H+H) | w z < k} ≤
      β * H * volume.real (D 8) := by
    have hdbl : (2*H)/2 = H := by ring
    have hsum : τ₀+2*H = τ₀+H+H := by ring
    have he : {z ∈ D 8 ×ˢ Ioo (τ₀+H) (τ₀+H+H) | w z < k} =
        (spaceTimeCylinder (Metric.ball (0 : Space n) 8) (τ₀+(2*H)/2) (τ₀+2*H)) ∩
          {z | w z < k} := by
      rw [hdbl, hsum, spaceTimeCylinder, ← hball8]
      rfl
    rw [he, measureReal_def]
    have hf := ENNReal.toReal_mono ENNReal.ofReal_ne_top hLow₀
    rw [ENNReal.toReal_ofReal (by positivity)] at hf
    apply hf.trans
    have hg := mul_le_mul_of_nonneg_right hJ' hH.le
    calc
      _ = C*2*(J:ℝ)^(-q)*H := by dsimp [q]; ring
      _ ≤ β * volume.real (D 8) * H := hg
      _ = _ := by ring
  obtain ⟨a,b,ha,hab,hb,hfloor⟩ :=
    hreceive Bδ w Gw hw hw₀ (τ₀+H) H k (by positivity) hk hkH hLow
  have hroom4 : closure (D 4) ×ˢ Icc 0 (0+δ) ⊆ U := by
    rw [zero_add]
    exact (Set.prod_mono (closure_mono (hsubD (by norm_num : (4:ℝ) ≤ 16))) Subset.rfl).trans hroom
  obtain ⟨τ,hτ,ht,hphy,_,htrace'⟩ := exists_log_segment_physical_slice hn₁ hu 0
    (r := 1) (M := 1) hδ one_pos one_pos (hτ₀.trans_le (le_add_of_nonneg_right hH.le) |>.trans_le ha)
    hab (by simpa only [mul_one] using hroom4)
    (by simpa only [inv_one, one_mul, one_smul, zero_add] using hfloor)
  have hτrange : τ₀ + H ≤ τ ∧ τ ≤ τ₀+2*H := ⟨ha.trans hτ.1.le, by linarith [hb,hτ.2]⟩
  let t := δ*(1-Real.exp (-τ))
  let M₀ := σ*Real.exp (-(τ-τ₀)/(2-p.val))
  have hM₀ : 0 < M₀ := mul_pos hσ (Real.exp_pos _)
  have h₀ : M₀ = Real.exp (-τ/(2-p.val))*k/2 := by
    dsimp only [M₀, σ, k, k₀]
    rw [show -(τ-τ₀)/(2-p.val) = -τ/(2-p.val)+τ₀/(2-p.val) by ring, Real.exp_add, pow_succ]
    ring
  have hclock := logarithmic_clock (M := 1) (ρ := 1) (s := 0)
    p.one_lt hp hδ hell hσ hd one_pos one_pos hsmall hτrange
  dsimp only at hclock
  rcases hclock with ⟨_,_,_,_,hwindow,hheight,_,_,hend⟩
  have hwin : t ≤ (1-ε)*δ := by
    simpa only [Real.one_rpow, mul_one, zero_add, τ₀, H, k₀, ε, t] using hwindow
  have hheight' : η ≤ M₀/2 := by simpa only [Real.one_rpow, mul_one, zero_add, τ₀, H, k₀, η, M₀] using hheight
  let T := M₀^(2-p.val)*(4:ℝ)^p.val
  have hend' : t+T*d = δ := by
    rw [show T*d = d*M₀^(2-p.val)*(4:ℝ)^p.val from
      mul_comm _ _ |>.trans (mul_assoc _ _ _).symm]
    simpa only [Real.one_rpow, mul_one, zero_add, t, M₀, τ₀] using hend
  have ht' : t ∈ Ioo 0 δ := by simpa only [zero_add, t] using ht
  have hfloor' : ∀ᵐ x ∂volume.restrict (D 4), M₀ ≤ u (x,t) := by
    rw [h₀, mul_div_assoc]
    simpa only [mul_one, one_mul, zero_add, t] using hphy
  have htrace'' : Tendsto (fun h : ℝ => (ENNReal.ofReal h)⁻¹ * ∫⁻ v in Ioo 0 h,
      eLpNorm (fun x => u (x,t+v)-u (x,t)) 1 (volume.restrict (D 4))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_add, mul_one, t] using htrace'
  exact forward_from_selected_slice ht'.1.le hM₀ hwin hheight' hend'
    (by simpa only [zero_add] using hroom4) hnon hfloor' htrace''
    (hforward A U u G 0 t 4 M₀ d (by norm_num) hM₀ hd hd') hu

end PParabolic.Coefficient.Continuity.Internal

namespace PParabolic.Coefficient.Continuity.Internal

open Set Filter MeasureTheory
open scoped ENNReal Topology

open Equation.LocalEnergy.Scaling (affineSpace affineSpaceTime affineSpaceHomeomorph)
open Equation.Internal.LocalEnergy.Scaling (scaledValue affineTime_preimage_Ioo ae_affineSpaceTime_iff)

open Regularity.Internal.LocalEnergy.Weak (affine_l1_trace_limit affineSpace_volume_image)

/-- Change of variables on the raw right trace in `eq:coefficient-scaling` (forthcoming revision of
arXiv:2610.26466). -/
private theorem right_trace_scaled_value {n : ℕ} (y : Space n) (s : ℝ) {r τ M : ℝ}
    (hr : 0 < r) (hτ : 0 < τ) (hM : 0 < M) {D : Set (Space n)}
    {u : Space n × ℝ → ℝ} (h : Dr8RawRightTrace D s u) :
    Dr8RawRightTrace (affineSpace y r ⁻¹' D) 0 (scaledValue y s r τ M u) := by
  have h' := affine_l1_trace_limit y s r τ M hr hτ hM D u (fun x => u (x,s)) h
  simpa only [Dr8RawRightTrace, scaledValue, affineSpaceTime,
    Equation.LocalEnergy.Scaling.affineTime, affineSpace, mul_zero, add_zero, zero_add] using h'

/-- The unit positivity estimate gives the physical receiver with the
same field bounds and trace. -/
private theorem Dr8UnitPositivityEstimate.to_positivity_estimate {n : ℕ} {p : Exponent}
    {ν Λ α η c lag : ℝ} (hUnit : Dr8UnitPositivityEstimate n p ν Λ α η c lag) :
    Dr8PositivityEstimate n p ν Λ α η c lag := by
  intro A hA y s M r hM hr U u G hu T hClosed hNonneg hDonorInt hTrace hDonor
  let : IsPStructure p ν Λ A := hA
  let τ : ℝ := M^(2-p.val)*r^p.val
  have hτ : 0 < τ := mul_pos (Real.rpow_pos_of_pos hM _) (Real.rpow_pos_of_pos hr _)
  let F := affineSpaceTime y s r τ
  let V := F ⁻¹' U
  let v := scaledValue y s r τ M u
  let H := Equation.LocalEnergy.Scaling.scaledGradient y s r τ M G
  let B := rescaledOperator p A (y,s) r M hr hM
  have hScale : T = τ*c := by dsimp only [T, τ]; ring
  obtain ⟨hB,hv⟩ := isWeakSupersolutionWith_rescaled (ν := ν) (Λ := Λ) hu (y,s) hr hM
  have hPre (R : ℝ) : affineSpace y r ⁻¹' cube (R*r) y = cube R 0 := by
    ext x
    change (∀ i, |(affineSpace y r x) i-y i| < R*r) ↔ ∀ i, |x i-(0:Space n) i| < R
    have hcoord (i : Fin n) : (affineSpace y r x) i-y i = r*x i := by
      simp [affineSpace]
    simp only [hcoord, abs_mul, abs_of_pos hr, Pi.zero_apply, sub_zero, mul_comm R r,
      mul_lt_mul_iff_right₀ hr]
  have hImg (R : ℝ) : affineSpace y r '' cube R 0 = cube (R*r) y := by
    rw [← hPre R]
    exact (affineSpaceHomeomorph y hr).image_preimage _
  have hPreOne : affineSpace y r ⁻¹' cube r y = cube 1 0 := by
    simpa only [one_mul] using hPre 1
  have hClosedV : closure (cube 16 0) ×ˢ Icc 0 c ⊆ V := by
    intro z hz
    apply hClosed
    refine ⟨?_, ?_, ?_⟩
    · change affineSpace y r z.1 ∈ closure (cube (16*r) y)
      rw [← hImg 16]
      exact image_closure_subset_closure_image (affineSpaceHomeomorph y hr).continuous
        (mem_image_of_mem _ hz.1)
    · change s ≤ s+τ*z.2
      linarith [mul_nonneg hτ.le hz.2.1]
    · change s+τ*z.2 ≤ s+T
      rw [hScale]
      exact add_le_add_right (mul_le_mul_of_nonneg_left hz.2.2 hτ.le) s
  have hTime : Equation.LocalEnergy.Scaling.affineTime s τ ⁻¹' Ioo s (s+T) = Ioo 0 c := by
    simpa only [hScale, zero_mul, mul_zero, add_zero] using affineTime_preimage_Ioo s hτ 0 c
  have hNonnegV : ∀ᵐ z ∂volume.restrict (cube 16 0 ×ˢ Ioo 0 c), 0 ≤ v z := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hNonneg
    have hh := (ae_affineSpaceTime_iff y s hr hτ _ _ (fun z => 0 ≤ u z)).mpr hNonneg
    rw [hPre 16,hTime,Measure.prod_restrict,← Measure.volume_eq_prod] at hh
    exact hh.mono fun z hz => mul_nonneg (inv_nonneg.mpr hM.le) hz
  have hIntV : Integrable (fun x => v (x,0)) (volume.restrict (cube 1 0)) := by
    have hp := (Equation.Internal.LocalEnergy.Scaling.memLp_affineSpace_iff y hr (cube r y)
      (fun x => u (x,s)) 1).mpr (memLp_one_iff_integrable.mpr hDonorInt)
    have hh := (memLp_one_iff_integrable.mp hp).const_mul M⁻¹
    rw [hPreOne] at hh
    simpa only [IntegrableOn, v, scaledValue, affineSpaceTime, Equation.LocalEnergy.Scaling.affineTime,
      affineSpace, Function.comp_apply, mul_zero, add_zero] using hh
  have hTraceV : Dr8RawRightTrace (cube 1 0) 0 v :=
    hPreOne ▸ right_trace_scaled_value y s hr hτ hM hTrace
  let E := cube 1 0 ∩ {x | 1 ≤ v (x,0)}
  have hLevel (x : Space n) : 1 ≤ v (x,0) ↔ M ≤ u (affineSpace y r x,s) := by
    change 1 ≤ M⁻¹*u (affineSpace y r x,s+τ*0) ↔ _
    rw [mul_zero,add_zero,← div_eq_inv_mul,le_div_iff₀ hM,one_mul]
  have hImgE : affineSpace y r '' E = cube r y ∩ {x | M ≤ u (x,s)} := by
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      refine ⟨?_, (hLevel a).mp ha.2⟩
      change a ∈ affineSpace y r ⁻¹' cube r y
      rw [hPreOne]
      exact ha.1
    · intro hx
      obtain ⟨a,ha,rfl⟩ : x ∈ affineSpace y r '' cube 1 0 := by
        simpa only [hImg 1,one_mul] using hx.1
      exact ⟨a,⟨ha,(hLevel a).mpr hx.2⟩,rfl⟩
  have hImgOne : affineSpace y r '' cube 1 0 = cube r y := by simpa only [one_mul] using hImg 1
  have hDonorV : α * (volume (cube (n := n) 1 0)).toReal ≤ volume.real E := by
    rw [← hImgE, ← hImgOne, Measure.real_def, affineSpace_volume_image y r hr (cube 1 0),
      affineSpace_volume_image y r hr E,
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le n)] at hDonor
    rw [Measure.real_def]
    apply (mul_le_mul_iff_right₀ (pow_pos hr n)).mp
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hDonor
  have hResult := hUnit B hB V v H hv hClosedV hNonnegV hIntV hTraceV hDonorV
  have hTime' : Equation.LocalEnergy.Scaling.affineTime s τ ⁻¹' Ioo (s+lag*T) (s+T) =
      Ioo (lag*c) c := by
    rw [show s+lag*T = s+τ*(lag*c) by rw [hScale]; ring, hScale]
    exact affineTime_preimage_Ioo s hτ _ _
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  apply (ae_affineSpaceTime_iff y s hr hτ _ _ (fun z => η*M ≤ u z)).mp
  rw [hPre 2,hTime',Measure.prod_restrict,← Measure.volume_eq_prod]
  filter_upwards [hResult] with z hz
  change η ≤ M⁻¹ * u (F z) at hz
  rw [← div_eq_inv_mul, le_div_iff₀ hM] at hz
  exact hz

end PParabolic.Coefficient.Continuity.Internal

end SingularPositivity

end

public section

open Set MeasureTheory

namespace PParabolic.Coefficient.Continuity.Internal

open Equation.LocalEnergy.Scaling (affineSpace)

/-- Spatial identity for the time-only affine rescaling. -/
theorem _root_.PParabolic.Coefficient.Internal.dr8_affine_timeOnly_zero (n : ℕ) :
    affineSpace (0 : Space n) 1 = id :=
  affine_time_only_zero n

/-- In dimension at least two and for p < 2, obtain the structural unit-cube expansion of positivity
with lag 1 - ε. -/
theorem _root_.PParabolic.Coefficient.Internal.dr8_exists_singular_unit_positivity
    (n : ℕ) (hn : 2 ≤ n) (p : Exponent)
    (hp : p.val < 2) {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ η δ ε : ℝ, η ∈ Ioo 0 1 ∧ δ ∈ Ioo 0 1 ∧ ε ∈ Ioo 0 1 ∧
      _root_.PParabolic.Coefficient.Continuity.Internal.UnitPositivityEstimate n p ν Λ (1/2) η δ (1-ε) :=
  exists_singular_unit_positivity n hn p hp hν hΛ

/-- Transport the normalized estimate to the physical receiver. -/
theorem _root_.PParabolic.Coefficient.Internal.dr8_unit_positivity_to_positivityEstimate
    {n : ℕ} {p : Exponent} {ν Λ α η c lag : ℝ}
    (hUnit : _root_.PParabolic.Coefficient.Continuity.Internal.UnitPositivityEstimate
      n p ν Λ α η c lag) :
    _root_.PParabolic.Coefficient.Continuity.Internal.PositivityEstimate n p ν Λ α η c lag :=
  Dr8UnitPositivityEstimate.to_positivity_estimate hUnit

/-- In dimension at least two and for p < 2, a nonnegative structural weak supersolution on the
buffered cube cylinder with an integrable initial slice, raw right trace and an initial
superlevel set of measure at least half the initial cube has an almost-everywhere lower bound on
the terminal window. -/
theorem _root_.PParabolic.Coefficient.Internal.structural_singular_positivity
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hb : p.val < 2) (ν Λ : ℝ) :
    ∃ η δ ε : ℝ, η ∈ Ioo 0 1 ∧ δ ∈ Ioo 0 1 ∧ ε ∈ Ioo 0 1 ∧
      ∀ (A : StructureOperator n), IsPStructure p ν Λ A →
        ∀ (y : Space n) (s M r : ℝ), 0 < M → 0 < r →
          ∀ (U : Set (Space n × ℝ)) (u : Space n × ℝ → ℝ)
            (G : Space n × ℝ → HilbertVec n),
            PParabolic.Coefficient.IsWeakSupersolutionWith p A U u G →
            let T : ℝ := δ * M ^ (2 - p.val) * r ^ p.val;
            closure (PParabolic.Coefficient.Continuity.cube (16 * r) y) ×ˢ Icc s (s + T) ⊆ U →
            (∀ᵐ z ∂volume.restrict
              (PParabolic.Coefficient.Continuity.cube (16 * r) y ×ˢ Ioo s (s + T)), 0 ≤ u z) →
            Integrable (fun x => u (x, s))
              (volume.restrict (PParabolic.Coefficient.Continuity.cube r y)) →
            (∀ e > 0, ∃ d > 0, ∀ h : ℝ, 0 < h → h < d →
              (∫ t in Ioo s (s + h),
                ∫ x in PParabolic.Coefficient.Continuity.cube r y, |u (x, t) - u (x, s)|) <
                e * h) →
            (1 / 2 : ℝ) * (volume (PParabolic.Coefficient.Continuity.cube r y)).toReal ≤
              volume.real (PParabolic.Coefficient.Continuity.cube r y ∩ {x | M ≤ u (x, s)}) →
            ∀ᵐ z ∂volume.restrict (PParabolic.Coefficient.Continuity.cube (2 * r) y ×ˢ
              Ioo (s + (1 - ε) * T) (s + T)), η * M ≤ u z := by
  change Dr8SingularPositivity n p ν Λ (1 / 2)
  by_cases h : 0 < ν ∧ 0 < Λ
  · obtain ⟨η, δ, ε, hη, hδ, hε, hunit⟩ :=
      exists_singular_unit_positivity n hn p hb h.1 h.2
    exact ⟨η, δ, ε, hη, hδ, hε, Dr8UnitPositivityEstimate.to_positivity_estimate hunit⟩
  · refine ⟨1 / 2, 1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    intro A hA
    exact (h ⟨hA.ν_pos, hA.Λ_pos⟩).elim

end PParabolic.Coefficient.Continuity.Internal
