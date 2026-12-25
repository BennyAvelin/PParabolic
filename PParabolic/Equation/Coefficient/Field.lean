/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Elliptic.Equation.Structure
public import PParabolic.Equation.Scaling.Geometry
import PParabolic.Analysis.Monotone.Nemytskii.Caratheodory
import PParabolic.Equation.Scaling.Measure

/-!
# Measurable coefficient fields

The structural classes for `eq:coefficient-growth`, `eq:coefficient-symmetry`,
`eq:coefficient-monotonicity` and `eq:resol-coefficient-continuity` act on a single supplied
Borel field. Here we give its gradient composition and conjugate integrability, and prove
structural invariance under the affine chart of `eq:coefficient-scaling`.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace PParabolic.Coefficient

variable {n : ℕ}

/-- The extra constant of `eq:coefficient-monotonicity` is supplied only when `2 < p.val`.
At the other exponents, the existing Wiener class uses the positive placeholder `1`. -/
def wienerMonotonicityConstant (p : Exponent) (ν₁ : 2 < p.val → ℝ) : ℝ :=
  if hp : 2 < p.val then ν₁ hp else 1

/-- At `p ≤ 2` the constant slot for `eq:coefficient-monotonicity` is normalized to one. -/
theorem wienerMonotonicityConstant_of_le_two (p : Exponent) (hp : p.val ≤ 2)
    (ν₁ : 2 < p.val → ℝ) : wienerMonotonicityConstant p ν₁ = 1 :=
  dif_neg (not_lt.mpr hp)

/-- At `2 < p` the class uses the supplied constant of `eq:coefficient-monotonicity`. -/
theorem wienerMonotonicityConstant_of_two_lt (p : Exponent) (hp : 2 < p.val)
    (ν₁ : 2 < p.val → ℝ) : wienerMonotonicityConstant p ν₁ = ν₁ hp :=
  dif_pos hp

/-- At `p ≤ 2` the Wiener class needs only `eq:coefficient-growth` and
`eq:coefficient-symmetry`. -/
theorem isWienerStructure_of_le_two (p : Exponent) (hp : p.val ≤ 2)
    (ν Λ : ℝ) (A : StructureOperator n) [IsPStructure p ν Λ A] :
    IsWienerStructure p ν Λ 1 A := by
  exact {
    toIsPStructure := inferInstance
    ν₁_pos := one_pos
    uniformMono := fun h => (not_lt.mpr hp h).elim }

/-- The prototype satisfies `eq:coefficient-growth` and `eq:coefficient-symmetry`
with unit coercivity and growth constants. -/
theorem isPStructure_pLaplace (p : Exponent) :
    IsPStructure p 1 1 (pLaplace (n := n) p) :=
  inferInstance

/-- The prototype has the exact frozen constant in `eq:coefficient-monotonicity`. -/
theorem isWienerStructure_pLaplace (p : Exponent) :
    IsWienerStructure p 1 1 ((2 : ℝ) ^ (2 - p.val)) (pLaplace (n := n) p) :=
  inferInstance

/-- The prototype has constant `2 ^ (2 - p.val)` in `eq:coefficient-monotonicity`,
with the normalized Wiener interface that takes this constant only for `p > 2`. -/
theorem isWienerStructure_pLaplace_normalized (p : Exponent) :
    IsWienerStructure p 1 1 (wienerMonotonicityConstant p (fun _ => (2 : ℝ) ^ (2 - p.val)))
      (pLaplace (n := n) p) := by
  rcases le_or_gt p.val 2 with hp | hp
  · rw [wienerMonotonicityConstant_of_le_two p hp]
    exact isWienerStructure_of_le_two p hp 1 1 _
  · rw [wienerMonotonicityConstant_of_two_lt p hp]
    infer_instance

/-- The prototype satisfies `eq:resol-coefficient-continuity` at every exponent. -/
theorem isResolutivityStructure_pLaplace (p : Exponent) :
    IsResolutivityStructure p 1 1 (pLaplace (n := n) p) :=
  inferInstance

/-- Carathéodory composition in `eq:coefficient-growth` is Borel when the gradient
fibers are continuous at every point of the chart. -/
theorem measurable_flux_comp {X : Type*} [MeasurableSpace X]
    {A : StructureOperator n} {Z : X → Space n × ℝ} {G : X → HilbertVec n}
    (hA : ∀ ξ, Measurable (fun z => A z ξ)) (hZ : Measurable Z)
    (hcont : ∀ x, Continuous (A (Z x))) (hG : Measurable G) :
    Measurable (fun x => A (Z x) (G x)) := by
  have hg := hG.stronglyMeasurable
  apply measurable_of_tendsto_metrizable (f := fun k x => A (Z x) (hg.approx k x))
  · intro k
    exact (hg.approx k).measurable_bind (fun ξ x => A (Z x) ξ) (fun ξ => (hA ξ).comp hZ)
  · exact tendsto_pi_nhds.mpr fun x => (hcont x).continuousAt.tendsto.comp (hg.tendsto_approx x)

/-- Carathéodory composition in `eq:coefficient-growth`, allowing a measurable coordinate map
whose pullback has continuous gradient fibers almost everywhere. -/
theorem aestronglyMeasurable_flux_comp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {A : StructureOperator n} {Z : X → Space n × ℝ} {G : X → HilbertVec n}
    (hA : ∀ ξ, Measurable (fun z => A z ξ)) (hZ : Measurable Z)
    (hcont : ∀ᵐ x ∂μ, Continuous (A (Z x))) (hG : AEStronglyMeasurable G μ) :
    AEStronglyMeasurable (fun x => A (Z x) (G x)) μ :=
  Analysis.Internal.aestronglyMeas_nemytskii_of_aestronglyMeas_of_continuous_of_aestronglyMeas
    (fun ξ => ((hA ξ).comp hZ).aestronglyMeasurable) hcont hG

section Flux

variable (p : Exponent) {ν Λ : ℝ} (A : StructureOperator n) [hA : IsPStructure p ν Λ A]
include hA

/-- Continuity and all the fiber bounds of `eq:coefficient-growth` and
`eq:coefficient-symmetry` hold on the same full-measure set. -/
theorem ae_field_properties : ∀ᵐ z ∂(volume : Measure (Space n × ℝ)),
    Continuous (A z) ∧
      (∀ ξ, ν * ‖ξ‖ ^ p.val ≤ inner ℝ (A z ξ) ξ) ∧
      (∀ ξ, ‖A z ξ‖ ≤ Λ * ‖ξ‖ ^ (p.val - 1)) ∧
      (∀ ξ η, ξ ≠ η → 0 < inner ℝ (A z ξ - A z η) (ξ - η)) ∧
      (∀ ξ, A z (-ξ) = -A z ξ) :=
  hA.continuous.and (hA.coercive.and (hA.growth.and (hA.strictMono.and hA.odd)))

/-- The flux in `def:weak-solutions` is a.e. strongly measurable under any measure dominated
by space–time volume. -/
theorem aestronglyMeasurable_flux {μ : Measure (Space n × ℝ)} (hμ : μ ≤ volume)
    {G : Space n × ℝ → HilbertVec n} (hG : AEStronglyMeasurable G μ) :
    AEStronglyMeasurable (fun z => A z (G z)) μ :=
  aestronglyMeasurable_flux_comp hA.measurable measurable_id (ae_mono hμ hA.continuous) hG

/-- Carathéodory composition for the flux of `def:weak-solutions` with an a.e. measurable
gradient. -/
theorem aemeasurable_flux {μ : Measure (Space n × ℝ)} (hμ : μ ≤ volume)
    {G : Space n × ℝ → HilbertVec n} (hG : AEMeasurable G μ) :
    AEMeasurable (fun z => A z (G z)) μ :=
  (aestronglyMeasurable_flux p (ν := ν) (Λ := Λ) A hμ hG.aestronglyMeasurable).aemeasurable

/-- The growth in `eq:coefficient-growth` gives zero flux on the zero gradient. -/
theorem ae_flux_zero : ∀ᵐ z ∂(volume : Measure (Space n × ℝ)), A z 0 = 0 := by
  filter_upwards [hA.growth] with z hz
  have h := hz 0
  rw [norm_zero, Real.zero_rpow (sub_pos.mpr p.one_lt).ne', mul_zero] at h
  exact norm_le_zero_iff.mp h

/-- The growth in `eq:coefficient-growth` sends an `Lᵖ` gradient to an `Lᵖʹ` flux,
including under restricted volume on a local cylinder. -/
theorem memLp_flux {μ : Measure (Space n × ℝ)} (hμ : μ ≤ volume)
    {G : Space n × ℝ → HilbertVec n} (hG : MemLp G p.q μ) :
    MemLp (fun z => A z (G z)) p.dual.q μ := by
  rw [Exponent.dual_q]
  apply ((Equation.Internal.memLp_pFlux p hG).const_smul Λ).mono
    (aestronglyMeasurable_flux p (ν := ν) (Λ := Λ) A hμ hG.aestronglyMeasurable)
  filter_upwards [ae_mono hμ hA.growth] with z hz
  simpa only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hA.Λ_pos,
    Equation.Internal.norm_pFlux] using hz (G z)

/-- The growth in `eq:coefficient-growth` sends a locally `Lᵖ` gradient on `U` to a
locally `Lᵖʹ` flux, expressed on compact subsets. -/
theorem memLp_flux_on_compacts {U : Set (Space n × ℝ)} {G : Space n × ℝ → HilbertVec n}
    (hG : ∀ K ⊆ U, IsCompact K → MemLp G p.q (volume.restrict K)) :
    ∀ K ⊆ U, IsCompact K → MemLp (fun z => A z (G z)) p.dual.q (volume.restrict K) :=
  fun K hKU hK => memLp_flux p (ν := ν) (Λ := Λ) A Measure.restrict_le_self (hG K hKU hK)

end Flux

/-- Agreement of coefficient fields on one full-measure set for all gradient fibers,
as in `eq:coefficient-growth` and `eq:resol-coefficient-growth`. -/
def FieldsAgree (U : Set (Space n × ℝ)) (A B : StructureOperator n) : Prop :=
  ∀ᵐ z ∂volume.restrict U, ∀ ξ, A z ξ = B z ξ

/-- The common full-measure agreement for `eq:coefficient-growth` restricts to smaller sets. -/
theorem FieldsAgree.mono {U V : Set (Space n × ℝ)} {A B : StructureOperator n}
    (h : FieldsAgree U A B) (hVU : V ⊆ U) : FieldsAgree V A B :=
  ae_mono (Measure.restrict_mono hVU le_rfl) h

/-- Fields agreeing on all fibers give the same flux in `def:weak-solutions` for any
gradient representative. -/
theorem FieldsAgree.flux_ae_eq {U : Set (Space n × ℝ)} {A B : StructureOperator n}
    (h : FieldsAgree U A B) (G : Space n × ℝ → HilbertVec n) :
    (fun z => A z (G z)) =ᵐ[volume.restrict U] (fun z => B z (G z)) := by
  have h' : ∀ᵐ z ∂volume.restrict U, ∀ ξ, A z ξ = B z ξ := h
  exact h'.mono fun z hz => hz (G z)

/-- A completed-measurable field with a.e. continuous fibers admits a Borel representative
on one full-measure set for every gradient, as used in `eq:resol-coefficient-growth`. -/
theorem exists_borelRepresentative (U : Set (Space n × ℝ)) (A : StructureOperator n)
    (hA : ∀ ξ, AEMeasurable (fun z => A z ξ) (volume.restrict U))
    (hcont : ∀ᵐ z ∂volume.restrict U, Continuous (A z)) :
    ∃ B : StructureOperator n, (∀ ξ, Measurable (fun z => B z ξ)) ∧ FieldsAgree U A B := by
  classical
  let μ : Measure (Space n × ℝ) := volume.restrict U
  let e (k : ℕ) := (stronglyMeasurable_id (α := HilbertVec n)).approx k
  let mk (ξ : HilbertVec n) := (hA ξ).mk (fun z => A z ξ)
  have he (k : ℕ) : ∀ᵐ z ∂μ, ∀ ξ : (e k).range, A z ξ = mk ξ z :=
    ae_all_iff.2 (fun ξ => (hA ξ.val).ae_eq_mk)
  have hgood : ∀ᵐ z ∂μ, Continuous (A z) ∧ ∀ k (ξ : (e k).range), A z ξ = mk ξ z :=
    hcont.and (ae_all_iff.2 he)
  obtain ⟨N, hNsub, hNmeas, hNnull⟩ := exists_measurable_superset_of_null (ae_iff.mp hgood)
  let B : StructureOperator n := fun z ξ => if z ∈ N then 0 else A z ξ
  refine ⟨B, ?_, ?_⟩
  · intro ξ
    let Bk (k : ℕ) : Space n × ℝ → HilbertVec n :=
      N.piecewise (fun _ => 0) (mk (e k ξ))
    apply measurable_of_tendsto_metrizable (f := Bk)
      (fun k => measurable_const.piecewise hNmeas (hA (e k ξ)).measurable_mk)
    apply tendsto_pi_nhds.mpr
    intro z
    by_cases hz : z ∈ N
    · simpa only [Bk, piecewise_eq_of_mem _ _ _ hz, B, if_pos hz] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : HilbertVec n)) atTop (𝓝 0))
    · have h := not_not.mp (fun hbad => hz (hNsub hbad))
      have hc : Continuous (A z) := h.1
      have heq (k : ℕ) : mk (e k ξ) z = A z (e k ξ) :=
        (h.2 k ⟨e k ξ, SimpleFunc.mem_range_self _ _⟩).symm
      simpa only [Bk, piecewise_eq_of_notMem _ _ _ hz, heq, B, if_neg hz, Function.comp_def, e] using
        (hc.tendsto ξ).comp ((stronglyMeasurable_id (α := HilbertVec n)).tendsto_approx ξ)
  · have hnot : ∀ᵐ z ∂μ, z ∉ N := compl_mem_ae_iff.mpr hNnull
    filter_upwards [hnot] with z hz ξ
    simp [B, hz]

/-- The assumptions of `eq:resol-coefficient-growth` and `eq:resol-coefficient-continuity`
on the given open set, including completed measurability of each section. -/
structure IsLocalResolutivityStructure (p : Exponent) (ν Λ : ℝ)
    (U : Set (Space n × ℝ)) (A : StructureOperator n) : Prop where
  ν_pos : 0 < ν
  Λ_pos : 0 < Λ
  measurable : ∀ ξ, AEMeasurable (fun z => A z ξ) (volume.restrict U)
  continuous : ∀ᵐ z ∂volume.restrict U, Continuous (A z)
  coercive : ∀ᵐ z ∂volume.restrict U, ∀ ξ, ν * ‖ξ‖ ^ p.val ≤ inner ℝ (A z ξ) ξ
  growth : ∀ᵐ z ∂volume.restrict U, ∀ ξ, ‖A z ξ‖ ≤ Λ * ‖ξ‖ ^ (p.val - 1)
  strictMono : ∀ᵐ z ∂volume.restrict U, ∀ ξ η, ξ ≠ η → 0 < inner ℝ (A z ξ - A z η) (ξ - η)
  odd : ∀ᵐ z ∂volume.restrict U, ∀ ξ, A z (-ξ) = -A z ξ
  uniformContinuous : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ᵐ z ∂volume.restrict U, ∀ ξ η,
    ‖A z ξ - A z η‖ ≤ ε * (‖ξ‖ + ‖η‖) ^ (p.val - 1) + C * ‖ξ - η‖ ^ (p.val - 1)

/-- Extend a local field satisfying `eq:resol-coefficient-continuity` by a fixed good gradient
fiber. Its continuity estimates are chosen on countably
many positive scales, which also give the estimates at every positive real scale. -/
theorem exists_globalResolutivityExtension (p : Exponent) (ν Λ : ℝ)
    (U : Set (Space n × ℝ)) (hU : IsOpen U) (hne : U.Nonempty) (A : StructureOperator n)
    (hA : IsLocalResolutivityStructure p ν Λ U A) :
    ∃ C : StructureOperator n, IsResolutivityStructure p ν Λ C ∧ FieldsAgree U A C := by
  classical
  let μ : Measure (Space n × ℝ) := volume.restrict U
  let ε (k : ℕ) : ℝ := 1 / (k + 1 : ℝ)
  have hε (k : ℕ) : 0 < ε k := by dsimp [ε]; positivity
  choose M hM using fun k => hA.uniformContinuous (ε k) (hε k)
  obtain ⟨B, hBm, hAB⟩ := exists_borelRepresentative U A hA.measurable hA.continuous
  let Good (F : HilbertVec n → HilbertVec n) : Prop :=
    Continuous F ∧
    (∀ ξ, ν * ‖ξ‖ ^ p.val ≤ inner ℝ (F ξ) ξ) ∧
    (∀ ξ, ‖F ξ‖ ≤ Λ * ‖ξ‖ ^ (p.val - 1)) ∧
    (∀ ξ η, ξ ≠ η → 0 < inner ℝ (F ξ - F η) (ξ - η)) ∧
    (∀ ξ, F (-ξ) = -F ξ) ∧
    ∀ k : ℕ, ∀ ξ η,
      ‖F ξ - F η‖ ≤ ε k * (‖ξ‖ + ‖η‖) ^ (p.val - 1) + M k * ‖ξ - η‖ ^ (p.val - 1)
  have hGoodA : ∀ᵐ z ∂μ, Good (A z) := by
    filter_upwards [hA.continuous, hA.coercive, hA.growth, hA.strictMono, hA.odd,
      ae_all_iff.2 hM] with z hc hco hg hs ho hu
    exact ⟨hc, hco, hg, hs, ho, hu⟩
  have hGoodB : ∀ᵐ z ∂μ, Good (B z) := by
    filter_upwards [hGoodA, hAB] with z ha hab
    rw [← funext hab]
    exact ha
  have hμ : μ ≠ 0 := by
    intro hz
    have hu := hU.measure_pos (volume : Measure (Space n × ℝ)) hne
    rw [← Measure.restrict_apply_univ, ← show μ = volume.restrict U from rfl, hz] at hu
    simp at hu
  let : NeBot (ae μ) := ae_neBot.2 hμ
  obtain ⟨z₀, hz₀, _⟩ := (hGoodB.and (ae_restrict_mem hU.measurableSet)).exists
  let C : StructureOperator n := fun z => if z ∈ U then B z else B z₀
  have hGoodC : ∀ᵐ z ∂(volume : Measure (Space n × ℝ)), Good (C z) := by
    filter_upwards [(ae_restrict_iff' hU.measurableSet).1 hGoodB] with z hz
    by_cases hzU : z ∈ U
    · simpa only [C, if_pos hzU] using hz hzU
    · simpa only [C, if_neg hzU] using hz₀
  refine ⟨C, ?_, ?_⟩
  · refine {
      ν_pos := hA.ν_pos
      Λ_pos := hA.Λ_pos
      measurable := fun ξ => by
        have hm : Measurable (U.piecewise (fun z => B z ξ) (fun _ => B z₀ ξ)) :=
          (hBm ξ).piecewise hU.measurableSet measurable_const
        convert hm using 1
        funext z
        by_cases hz : z ∈ U <;> simp [C, Set.piecewise, hz]
      continuous := hGoodC.mono (fun _ h => h.1)
      coercive := hGoodC.mono (fun _ h => h.2.1)
      growth := hGoodC.mono (fun _ h => h.2.2.1)
      strictMono := hGoodC.mono (fun _ h => h.2.2.2.1)
      odd := hGoodC.mono (fun _ h => h.2.2.2.2.1)
      uniformContinuous := ?_ }
    intro δ hδ
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
    refine ⟨M k, hGoodC.mono (fun z hz ξ η => (hz.2.2.2.2.2 k ξ η).trans ?_)⟩
    exact add_le_add
      (mul_le_mul_of_nonneg_right (show ε k ≤ δ from hk.le)
        (Real.rpow_nonneg (show 0 ≤ ‖ξ‖ + ‖η‖ by positivity) _)) le_rfl
  · filter_upwards [hAB, ae_restrict_mem hU.measurableSet] with z hz hzU ξ
    simpa only [C, if_pos hzU] using hz ξ

open Equation.LocalEnergy.Scaling (affineSpaceTime affineSpaceTimeEquiv)
open Equation.Internal.LocalEnergy.Scaling (ae_affineSpaceTime_iff)

/-- The normalized gradient and flux factors of `eq:coefficient-scaling`, pulled back by a
space–time affine map with time scale `s`. -/
def affineOperator (p : Exponent) (A : StructureOperator n) (z₀ : Space n × ℝ)
    (r q s : ℝ) : StructureOperator n :=
  fun z ξ => (r / q) ^ (p.val - 1) •
    A (affineSpaceTime z₀.1 z₀.2 r s z) ((q / r) • ξ)

/-- The coefficient pullback of `eq:coefficient-scaling` on a positive affine chart. -/
def positiveAffineOperator (p : Exponent) (A : StructureOperator n)
    (z₀ : Space n × ℝ) (r q s : ℝ) (_hr : 0 < r) (_hq : 0 < q) (_hs : 0 < s) :
    StructureOperator n :=
  affineOperator p A z₀ r q s

/-- On a positive chart the two field formulas for `eq:coefficient-scaling` agree. -/
theorem positiveAffineOperator_eq_affineOperator (p : Exponent) (A : StructureOperator n)
    (z₀ : Space n × ℝ) (r q s : ℝ) (hr : 0 < r) (hq : 0 < q) (hs : 0 < s) :
    positiveAffineOperator p A z₀ r q s hr hq hs = affineOperator p A z₀ r q s :=
  rfl

/-- The intrinsic coefficient field in `eq:coefficient-scaling`, with time scale
`q ^ (2 - p.val) * r ^ p.val` for positive spatial scale `r` and amplitude `q`. -/
def rescaledOperator (p : Exponent) (A : StructureOperator n) (z₀ : Space n × ℝ)
    (r q : ℝ) (_hr : 0 < r) (_hq : 0 < q) : StructureOperator n :=
  affineOperator p A z₀ r q (q ^ (2 - p.val) * r ^ p.val)

/-- A positive affine chart in `eq:coefficient-scaling` pulls back full-volume predicates. -/
private theorem ae_affine (z₀ : Space n × ℝ) {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (P : Space n × ℝ → Prop) (h : ∀ᵐ z ∂(volume : Measure (Space n × ℝ)), P z) :
    ∀ᵐ z ∂(volume : Measure (Space n × ℝ)), P (affineSpaceTime z₀.1 z₀.2 r s z) := by
  have he := ae_affineSpaceTime_iff z₀.1 z₀.2 hr hs (univ : Set (Space n)) (univ : Set ℝ) P
  simp only [preimage_univ, Measure.restrict_univ] at he
  exact he.2 h

/-- The reciprocal powers of `eq:coefficient-scaling` cancel in the flux growth bound. -/
private theorem scale_power_cancel (p : Exponent) {r q : ℝ} (hr : 0 < r) (hq : 0 < q) :
    (r / q) ^ (p.val - 1) * (q / r) ^ (p.val - 1) = 1 := by
  rw [← Real.mul_rpow (div_nonneg hr.le hq.le) (div_nonneg hq.le hr.le),
    show (r / q) * (q / r) = 1 by field_simp, Real.one_rpow]

/-- In the coercivity and monotonicity bounds of `eq:coefficient-scaling`, one gradient
scale remains after cancelling the flux scale. -/
private theorem scale_power_cancel_full (p : Exponent) {r q : ℝ} (hr : 0 < r) (hq : 0 < q) :
    (r / q) ^ (p.val - 1) * (q / r) ^ p.val = q / r := by
  let k := q / r
  have hk : 0 < k := div_pos hq hr
  have hp : k ^ p.val = k ^ (p.val - 1) * k := by
    calc
      _ = k ^ (p.val - 1 + 1) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add hk, Real.rpow_one]
  change _ * k ^ p.val = k
  rw [hp, ← mul_assoc, scale_power_cancel p hr hq, one_mul]

/-- The positive gradient scale of `eq:coefficient-scaling` factors out of a norm power. -/
private theorem norm_smul_rpow (k : ℝ) (hk : 0 < k) (ξ : HilbertVec n) (a : ℝ) :
    ‖k • ξ‖ ^ a = k ^ a * ‖ξ‖ ^ a := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hk, Real.mul_rpow hk.le (norm_nonneg ξ)]

/-- An affine pullback as in `eq:coefficient-scaling` preserves `eq:coefficient-growth`
and `eq:coefficient-symmetry`, with the same coercivity and growth constants. -/
theorem isPStructure_affineOperator (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [hA : IsPStructure p ν Λ A]
    (z₀ : Space n × ℝ) (r q s : ℝ) (hr : 0 < r) (hq : 0 < q) (hs : 0 < s) :
    IsPStructure p ν Λ (positiveAffineOperator p A z₀ r q s hr hq hs) := by
  let k := q / r
  let c := (r / q) ^ (p.val - 1)
  have hk : 0 < k := div_pos hq hr
  have hc : 0 < c := by dsimp [c]; positivity
  have hck : c * k ^ (p.val - 1) = 1 := scale_power_cancel p hr hq
  have hckp : c * k ^ p.val = k := scale_power_cancel_full p hr hq
  let τ := affineSpaceTime z₀.1 z₀.2 r s
  refine {
    ν_pos := hA.ν_pos
    Λ_pos := hA.Λ_pos
    measurable := fun ξ => ?_
    continuous := ?_
    coercive := ?_
    growth := ?_
    strictMono := ?_
    odd := ?_ }
  · have hm : Measurable τ := (affineSpaceTimeEquiv z₀.1 z₀.2 hr hs).measurable
    exact ((hA.measurable (k • ξ)).comp hm).const_smul c
  · filter_upwards [ae_affine z₀ hr hs _ hA.continuous] with z hz
    exact (hz.comp (continuous_id.const_smul k)).const_smul c
  · filter_upwards [ae_affine z₀ hr hs _ hA.coercive] with z hz
    intro ξ
    have hh := mul_le_mul_of_nonneg_left (hz (k • ξ)) hc.le
    rw [norm_smul_rpow k hk, real_inner_smul_right] at hh
    change ν * ‖ξ‖ ^ p.val ≤ inner ℝ (c • A (τ z) (k • ξ)) ξ
    rw [real_inner_smul_left]
    apply (mul_le_mul_iff_right₀ hk).mp
    calc
      k * (ν * ‖ξ‖ ^ p.val) = (c * k ^ p.val) * (ν * ‖ξ‖ ^ p.val) :=
        congrArg (fun t => t * (ν * ‖ξ‖ ^ p.val)) hckp.symm
      _ = c * (ν * (k ^ p.val * ‖ξ‖ ^ p.val)) := by ring
      _ ≤ c * (k * inner ℝ (A (τ z) (k • ξ)) ξ) := hh
      _ = k * (c * inner ℝ (A (τ z) (k • ξ)) ξ) := by ring
  · filter_upwards [ae_affine z₀ hr hs _ hA.growth] with z hz
    intro ξ
    change ‖c • A (τ z) (k • ξ)‖ ≤ Λ * ‖ξ‖ ^ (p.val - 1)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    calc
      c * ‖A (τ z) (k • ξ)‖ ≤ c * (Λ * ‖k • ξ‖ ^ (p.val - 1)) :=
        mul_le_mul_of_nonneg_left (hz (k • ξ)) hc.le
      _ = (c * k ^ (p.val - 1)) * (Λ * ‖ξ‖ ^ (p.val - 1)) := by
        rw [norm_smul_rpow k hk]
        ring
      _ = _ := by rw [hck, one_mul]
  · filter_upwards [ae_affine z₀ hr hs _ hA.strictMono] with z hz
    intro ξ η hne
    have hkne : k • ξ ≠ k • η := fun h => hne (smul_right_injective (HilbertVec n) hk.ne' h)
    have h := hz (k • ξ) (k • η) hkne
    rw [← smul_sub, real_inner_smul_right] at h
    change 0 < inner ℝ (c • A (τ z) (k • ξ) - c • A (τ z) (k • η)) (ξ - η)
    rw [← smul_sub, real_inner_smul_left]
    exact mul_pos hc (pos_of_mul_pos_right h hk.le)
  · filter_upwards [ae_affine z₀ hr hs _ hA.odd] with z hz
    intro ξ
    change c • A (τ z) (k • -ξ) = -(c • A (τ z) (k • ξ))
    rw [smul_neg, hz, smul_neg]

/-- An affine pullback as in `eq:coefficient-scaling` preserves the constant of
`eq:coefficient-monotonicity` when `2 < p.val`. -/
theorem isWienerStructure_affineOperator (p : Exponent) (ν Λ ν₁ : ℝ)
    (A : StructureOperator n) [hA : IsWienerStructure p ν Λ ν₁ A]
    (z₀ : Space n × ℝ) (r q s : ℝ) (hr : 0 < r) (hq : 0 < q) (hs : 0 < s) :
    IsWienerStructure p ν Λ ν₁ (positiveAffineOperator p A z₀ r q s hr hq hs) := by
  let k := q / r
  let c := (r / q) ^ (p.val - 1)
  let τ := affineSpaceTime z₀.1 z₀.2 r s
  have hk : 0 < k := div_pos hq hr
  have hc : 0 < c := by dsimp [c]; positivity
  have hckp : c * k ^ p.val = k := scale_power_cancel_full p hr hq
  refine {
    toIsPStructure := isPStructure_affineOperator p ν Λ A z₀ r q s hr hq hs
    ν₁_pos := hA.ν₁_pos
    uniformMono := ?_ }
  intro hp
  filter_upwards [ae_affine z₀ hr hs _ (hA.uniformMono hp)] with z hz
  intro ξ η
  have h := mul_le_mul_of_nonneg_left (hz (k • ξ) (k • η)) hc.le
  rw [← smul_sub, real_inner_smul_right, norm_smul_rpow k hk] at h
  change ν₁ * ‖ξ - η‖ ^ p.val ≤
    inner ℝ (c • A (τ z) (k • ξ) - c • A (τ z) (k • η)) (ξ - η)
  rw [← smul_sub, real_inner_smul_left]
  apply (mul_le_mul_iff_right₀ hk).mp
  calc
    k * (ν₁ * ‖ξ - η‖ ^ p.val) = (c * k ^ p.val) * (ν₁ * ‖ξ - η‖ ^ p.val) :=
      congrArg (fun t => t * (ν₁ * ‖ξ - η‖ ^ p.val)) hckp.symm
    _ = c * (ν₁ * (k ^ p.val * ‖ξ - η‖ ^ p.val)) := by ring
    _ ≤ c * (k * inner ℝ (A (τ z) (k • ξ) - A (τ z) (k • η)) (ξ - η)) := h
    _ = k * (c * inner ℝ (A (τ z) (k • ξ) - A (τ z) (k • η)) (ξ - η)) := by ring

/-- An affine pullback as in `eq:coefficient-scaling` preserves the same constants
for `eq:resol-coefficient-continuity`. -/
theorem isResolutivityStructure_affineOperator (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [hA : IsResolutivityStructure p ν Λ A]
    (z₀ : Space n × ℝ) (r q s : ℝ) (hr : 0 < r) (hq : 0 < q) (hs : 0 < s) :
    IsResolutivityStructure p ν Λ (positiveAffineOperator p A z₀ r q s hr hq hs) := by
  let k := q / r
  let c := (r / q) ^ (p.val - 1)
  let τ := affineSpaceTime z₀.1 z₀.2 r s
  have hk : 0 < k := div_pos hq hr
  have hc : 0 < c := by dsimp [c]; positivity
  have hck : c * k ^ (p.val - 1) = 1 := scale_power_cancel p hr hq
  refine {
    toIsPStructure := isPStructure_affineOperator p ν Λ A z₀ r q s hr hq hs
    uniformContinuous := ?_ }
  intro ε hε
  obtain ⟨C, hC⟩ := hA.uniformContinuous ε hε
  refine ⟨C, ?_⟩
  filter_upwards [ae_affine z₀ hr hs _ hC] with z hz
  intro ξ η
  have h := mul_le_mul_of_nonneg_left (hz (k • ξ) (k • η)) hc.le
  have hsum : ‖k • ξ‖ + ‖k • η‖ = k * (‖ξ‖ + ‖η‖) := by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hk, mul_add]
  rw [hsum, Real.mul_rpow hk.le (by positivity), ← smul_sub, norm_smul_rpow k hk] at h
  change ‖c • A (τ z) (k • ξ) - c • A (τ z) (k • η)‖ ≤
    ε * (‖ξ‖ + ‖η‖) ^ (p.val - 1) + C * ‖ξ - η‖ ^ (p.val - 1)
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
  refine h.trans_eq ?_
  calc
    _ = (c * k ^ (p.val - 1)) * (ε * (‖ξ‖ + ‖η‖) ^ (p.val - 1) +
        C * ‖ξ - η‖ ^ (p.val - 1)) := by ring
    _ = _ := by rw [hck, one_mul]

/-- Intrinsic normalization in `eq:coefficient-scaling` preserves `eq:coefficient-growth`
with the same constants. -/
theorem isPStructure_rescaledOperator (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsPStructure p ν Λ A]
    (z₀ : Space n × ℝ) (r q : ℝ) (hr : 0 < r) (hq : 0 < q) :
    IsPStructure p ν Λ (rescaledOperator p A z₀ r q hr hq) :=
  isPStructure_affineOperator p ν Λ A z₀ r q _ hr hq (by positivity)

/-- Intrinsic normalization in `eq:coefficient-scaling` preserves `eq:coefficient-monotonicity`
with the same constants. -/
theorem isWienerStructure_rescaledOperator (p : Exponent) (ν Λ ν₁ : ℝ)
    (A : StructureOperator n) [IsWienerStructure p ν Λ ν₁ A]
    (z₀ : Space n × ℝ) (r q : ℝ) (hr : 0 < r) (hq : 0 < q) :
    IsWienerStructure p ν Λ ν₁ (rescaledOperator p A z₀ r q hr hq) :=
  isWienerStructure_affineOperator p ν Λ ν₁ A z₀ r q _ hr hq (by positivity)

/-- Intrinsic normalization in `eq:coefficient-scaling` preserves `eq:resol-coefficient-continuity`
with the same constants. -/
theorem isResolutivityStructure_rescaledOperator (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (z₀ : Space n × ℝ) (r q : ℝ) (hr : 0 < r) (hq : 0 < q) :
    IsResolutivityStructure p ν Λ (rescaledOperator p A z₀ r q hr hq) :=
  isResolutivityStructure_affineOperator p ν Λ A z₀ r q _ hr hq (by positivity)

/-- The intrinsic pullback in `eq:coefficient-scaling` fixes the p-Laplacian field. -/
theorem rescaledOperator_pLaplace (p : Exponent)
    (z₀ : Space n × ℝ) (r q : ℝ) (hr : 0 < r) (hq : 0 < q) :
    rescaledOperator p (pLaplace p) z₀ r q hr hq = pLaplace p := by
  funext z ξ
  change (r / q) ^ (p.val - 1) • Equation.pFlux p ((q / r) • ξ) = Equation.pFlux p ξ
  rw [Equation.Internal.LocalEnergy.Scaling.pFlux_smul_pos p (div_pos hq hr),
    smul_smul, scale_power_cancel p hr hq, one_smul]

end PParabolic.Coefficient
