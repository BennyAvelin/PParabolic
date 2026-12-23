/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Coefficient.Penalty.Definitions
public import PParabolic.Coefficient.Wiener.Sufficiency.Difference
public import PParabolic.Coefficient.WholeSpace.Exhaustion
public import PParabolic.Coefficient.Capacity.ParabolicCapacity
public import PParabolic.Coefficient.Capacity.CompactPotential
import PParabolic.Coefficient.Capacity.CompactPotentialCharacterization
import PParabolic.Coefficient.Capacity.Reference
import PParabolic.Coefficient.Obstacle.LowerPoisson
import PParabolic.Coefficient.Reception.OuterObstacles
import PParabolic.Coefficient.Obstacle.Approximation
import PParabolic.Coefficient.Wiener.Statements
import PParabolic.Coefficient.Wiener.Sufficiency.DifferenceProofs
import PParabolic.Coefficient.Foundations.Representatives
import PParabolic.Coefficient.Capacity.Characterization
import PParabolic.Coefficient.Penalty.Basic
import PParabolic.Coefficient.Penalty.Approximation

/-! Penalty estimates and their transfer to the obstacle removal theorem. -/

public section

set_option autoImplicit false
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace PParabolic.Coefficient.Internal

open FunctionSpaces (ValueLp spatialMeasure ZeroTraceClass)
open FunctionSpaces.Evolution (ClosedTime HPath Time timeMeasure)
open Equation.LocalEnergy.Weak (HasEnergyOn cylinderMeasure)
open Equation.Internal.LocalEnergy.Weak (hasEnergyOn_of_profile)
open FunctionSpaces.Internal.Evolution (closedTime_path_eq_of_ae_eq)

variable {n : ℕ}

/-- The continuous representative of a penalty on a compact closed slab gives a path of
its literal spatial slices in the Hilbert pivot used in `thm:removal`. -/
private theorem continuous_penalty_slice_path (D : ReferenceDomain n) {b T : ℝ}
    {u : Space n × ℝ → ℝ} (hu : ContinuousOn u (closure D.carrier ×ˢ Icc b T)) :
    ∃ R : HPath D.carrier b T, ∀ t, IsIdentifiedSlice u R t := by
  let μ := spatialMeasure D.carrier
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr D.isBounded.measure_lt_top.ne
  let K := closure D.carrier ×ˢ Icc b T
  have hK : IsCompact K := D.isBounded.isCompact_closure.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hu
  have hmem (t : ClosedTime b T) : MemLp (fun x => u (x, t.val)) 2 μ := by
    have hc : ContinuousOn (fun x => u (x, t.val)) D.carrier :=
      hu.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ hx => ⟨subset_closure hx, t.property⟩)
    exact MemLp.of_bound (hc.aestronglyMeasurable D.isOpen.measurableSet) M
      ((ae_restrict_mem D.isOpen.measurableSet).mono fun x hx =>
        hM (x, t.val) ⟨subset_closure hx, t.property⟩)
  let R (t : ClosedTime b T) : ValueLp D.carrier := (hmem t).toLp (fun x => u (x, t.val))
  have hR (t : ClosedTime b T) : (R t : Space n → ℝ) =ᵐ[μ] fun x => u (x, t.val) :=
    (hmem t).coeFn_toLp
  have hcont : Continuous R := by
    rw [Metric.continuous_iff]
    intro t ε hε
    let C : ℝ := (measureUnivNNReal μ : ℝ) ^ ((2 : ℝ≥0∞).toReal)⁻¹
    have hC : 0 ≤ C := by dsimp [C]; positivity
    let r := ε / (C + 1)
    have hr : 0 < r := div_pos hε (by positivity)
    obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp
      (hK.uniformContinuousOn_of_continuous hu) r hr
    refine ⟨δ, hδ, fun s hs => ?_⟩
    have hbound : ∀ᵐ x ∂μ, ‖(R s - R t) x‖ ≤ r := by
      filter_upwards [hR s, hR t, Lp.coeFn_sub (R s) (R t),
        ae_restrict_mem D.isOpen.measurableSet] with x hxs hxt hsub hx
      rw [hsub, Pi.sub_apply, hxs, hxt, ← dist_eq_norm]
      exact (hclose (x, s.val) ⟨subset_closure hx, s.property⟩
        (x, t.val) ⟨subset_closure hx, t.property⟩
        (by rw [dist_prod_same_left]; exact hs)).le
    rw [dist_eq_norm]
    calc
      ‖R s - R t‖ ≤ C * r := Lp.norm_le_of_ae_bound hr.le hbound
      _ < (C + 1) * r := mul_lt_mul_of_pos_right (lt_add_one _) hr
      _ = ε := by rw [mul_comm]; exact div_mul_cancel₀ _ (by positivity)
  exact ⟨⟨R, hcont⟩, fun t => (hR t).symm⟩

set_option linter.unusedVariables false in
/-- Restrict the penalty ray to the common reference slab in `thm:removal`, preserving
the gradient, the positive-index reaction, and the actual closed time slices. -/
theorem _root_.PParabolic.Coefficient.Internal.referencePenaltyOfRay
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p) (ν Λ : ℝ)
    (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Q : ReferenceCylinder n) (ψ : ObstacleDatum Q.domain Q.bottom)
    (k : Internal.PositiveIndex) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (hpen : Internal.HasPenaltyRay p A Q ψ k u G)
    (hclosed : Internal.HasClosedZeroValues Q.domain Q.bottom Q.top u) :
    (∃ P : HPath Q.domain.carrier Q.bottom Q.top,
      IsReferencePenalty p A Q k.val ψ.function u G P) ∧
    obstaclePenalty k.val ψ.function u = Internal.penaltySource k ψ.function u := by
  obtain ⟨hweak, hlateral, P, hinitial, hP⟩ := hpen Q.top Q.bottom_lt_top
  have hmeasure : cylinderMeasure Q.domain.carrier Q.bottom Q.top =
      volume.restrict (cylinder Q) := Measure.prod_restrict Q.domain.carrier (Ioo Q.bottom Q.top)
  have henergy : HasEnergyOn p Q.domain.carrier Q.bottom Q.top u G := by
    obtain ⟨w, hw, hrep⟩ := hlateral
    let incl := ZeroTraceClass.toSobolev p Q.domain.isOpen
    exact hasEnergyOn_of_profile Q.domain.isOpen Q.domain.isBounded (fun t => incl (w t))
      (incl.toContinuousLinearMap.comp_memLp' hw)
      (hmeasure.symm ▸ hweak.1.rawEnergy.1) (hmeasure.symm ▸ hweak.1.rawEnergy.2.1) hrep
  obtain ⟨R, hR⟩ := continuous_penalty_slice_path Q.domain hclosed.1
  have hRP : R = P := by
    apply closedTime_path_eq_of_ae_eq Q.bottom_lt_top
    filter_upwards [hP] with t ht
    exact Lp.ext ((hR (Time.toClosed t)).symm.trans ht)
  exact ⟨⟨P, hweak, henergy, hlateral, hinitial, hRP ▸ hR⟩, rfl⟩

open Filter

private theorem zero_slab_of_is_reference_penalty {p : Exponent} {A : StructureOperator n}
    {Q : ReferenceCylinder n} {k : ℕ} {ψ u : Space n × ℝ → ℝ}
    {G : Space n × ℝ → HilbertVec n} {P : HPath Q.domain.carrier Q.bottom Q.top}
    (hu : IsReferencePenalty p A Q k ψ u G P) :
    Internal.HasZeroSlabSolution p A Q.domain Q.bottom_lt_top u G (obstaclePenalty k ψ u) :=
  ⟨hu.1, hu.2.2.1, P, hu.2.2.2.1, Eventually.of_forall fun t => hu.2.2.2.2 (Time.toClosed t)⟩

/-- Transfer the height bounds from the ray construction to a given finite-slab solution. -/
private theorem reference_penalty_bounds (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Q : ReferenceCylinder n) (a : ℝ) (ha : 0 ≤ a)
    {ψ : Space n × ℝ → ℝ} (hc : Continuous ψ) (hb : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a)
    (hs : HasCompactSupport ψ) (hfit : tsupport ψ ⊆ cylinder Q)
    {k : ℕ} {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    {P : HPath Q.domain.carrier Q.bottom Q.top} (hu : IsReferencePenalty p A Q k ψ u G P) :
    ∀ᵐ y ∂volume.restrict (cylinder Q), 0 ≤ u y ∧ u y ≤ a := by
  by_cases hk : k = 0
  · subst k
    have hu0 := Internal.penalty_slab_zero (ν := ν) (Λ := Λ) (zero_slab_of_is_reference_penalty hu)
      (Eventually.of_forall fun y => by simp [obstaclePenalty])
    exact hu0.mono fun y hy => ⟨ge_of_eq hy, hy.trans_le ha⟩
  let j : Internal.PositiveIndex := ⟨k, Nat.pos_of_ne_zero hk⟩
  have hsub : cylinder Q ⊆ continuation Q.domain Q.bottom := fun _ hy => ⟨hy.1, hy.2.1⟩
  let ψ₀ : ObstacleDatum Q.domain Q.bottom :=
    ⟨ψ, fun y => (hb y).1, ⟨a, by rintro _ ⟨y, rfl⟩; exact (hb y).2⟩, hs, hfit.trans hsub⟩
  obtain ⟨w, J, hray, hbounds, hclosed, _⟩ :=
    Internal.penaltyApproximation hn p hp ν Λ ν₁ A Q a ha ψ₀ hc (fun y => (hb y).2) hfit
  obtain ⟨⟨R, hw⟩, _⟩ :=
    referencePenaltyOfRay hn p hp ν Λ ν₁ A Q ψ₀ j (w j) (J j)
      (hray j) (hclosed j Q.top Q.bottom_lt_top)
  have heq : u =ᵐ[volume.restrict (cylinder Q)] w j :=
    Internal.zero_slab_reaction_unique p (ν := ν) (Λ := Λ) A Q.domain Q.bottom_lt_top
      (fun y s => (k : ℝ) * max (ψ y - s) 0)
      (fun _ _ _ hst => mul_le_mul_of_nonneg_left
        (max_le_max_right _ (sub_le_sub_left hst _)) (Nat.cast_nonneg k))
      (zero_slab_of_is_reference_penalty hw) (zero_slab_of_is_reference_penalty hu)
  filter_upwards [heq, ae_restrict_mem hu.1.1.isOpen.measurableSet] with y hy hyQ
  obtain ⟨hlo, hstep, hhi⟩ := hbounds j y (hsub hyQ)
  rw [hy]
  exact ⟨hlo, hstep.trans hhi⟩

private theorem reference_penalty_le (hn : 2 ≤ n) {p : Exponent} {ν Λ : ℝ}
    {A : StructureOperator n} [IsPStructure p ν Λ A] {Q : ReferenceCylinder n} {k : ℕ}
    {ψ χ u v : Space n × ℝ → ℝ} {Gu Gv : Space n × ℝ → HilbertVec n}
    {Pu Pv : HPath Q.domain.carrier Q.bottom Q.top}
    (hu : IsReferencePenalty p A Q k ψ u Gu Pu) (hv : IsReferencePenalty p A Q k χ v Gv Pv)
    (hv₀ : ∀ᵐ y ∂volume.restrict (cylinder Q), 0 ≤ v y) (hψχ : ∀ y, ψ y ≤ χ y) :
    ∀ᵐ y ∂volume.restrict (cylinder Q), u y ≤ v y := by
  refine PParabolic.Coefficient.Internal.slab_compare_on_positive_set hn p (ν := ν) (Λ := Λ) A Q.domain.isOpen
    Q.domain.isBounded Q.bottom_lt_top hu.1.to_super_and_sub.2 hv.1.to_super_and_sub.1
    hu.2.1 hv.2.1 hu.2.2.1 hu.2.2.2.1
    (Eventually.of_forall fun t ht => hu.2.2.2.2 ⟨t, ht⟩) hv₀ ?_
  exact Eventually.of_forall fun y hy =>
    mul_le_mul_of_nonneg_left (max_le_max_right _
      (sub_le_sub (hψχ y) hy.le)) (Nat.cast_nonneg k)

private theorem zero_lateral_profile_sub {p : Exponent} {D : ReferenceDomain n} {I : Set ℝ}
    {u v : Space n × ℝ → ℝ} {Gu Gv : Space n × ℝ → HilbertVec n}
    (hu : HasZeroLateralProfile p D I u Gu) (hv : HasZeroLateralProfile p D I v Gv) :
    HasZeroLateralProfile p D I (fun y => v y - u y) (fun y => Gv y - Gu y) := by
  obtain ⟨U, hU, hUrep⟩ := hu
  obtain ⟨V, hV, hVrep⟩ := hv
  refine ⟨V - U, hV.sub hU, ?_⟩
  filter_upwards [hUrep, hVrep] with t htU htV
  exact ⟨(Lp.coeFn_sub _ _).trans (htV.1.sub htU.1),
    (Lp.coeFn_sub _ _).trans (htV.2.sub htU.2)⟩

set_option linter.unusedVariables false in
/-- Order the finite reference penalties in the removal argument and bound the
incremental reaction by the reaction of the added obstacle alone. -/
theorem _root_.PParabolic.Coefficient.Internal.penaltySourceComparison
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p) (hp₂ : 2 < p.val)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (d : PParabolic.Coefficient.CapacityDatum n) (ψ φ : Space n × ℝ → ℝ)
    (hcψ : Continuous ψ) (hcφ : Continuous φ)
    (hψ : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ d.height) (hφ : ∀ z, 0 ≤ φ z ∧ φ z ≤ d.height)
    (hsψ : HasCompactSupport ψ) (hfitψ : tsupport ψ ⊆ cylinder d.toReferenceCylinder)
    (hsφ : tsupport φ ⊆ d.compactSet) (k : ℕ)
    (u z v : Space n × ℝ → ℝ) (Gu Gz Gv : Space n × ℝ → HilbertVec n)
    (Pu Pz Pv : HPath d.domain.carrier d.bottom d.top)
    (hu : IsReferencePenalty p A d.toReferenceCylinder k ψ u Gu Pu)
    (hz : IsReferencePenalty p A d.toReferenceCylinder k φ z Gz Pz)
    (hv : IsReferencePenalty p A d.toReferenceCylinder k (fun y => max (ψ y) (φ y)) v Gv Pv) :
    (∀ᵐ y ∂volume.restrict (cylinder d.toReferenceCylinder),
      (0 ≤ u y ∧ 0 ≤ z y) ∧ (u y ≤ v y ∧ z y ≤ v y) ∧ v y ≤ d.height) ∧
    (∀ η : Analysis.smoothTestSubmodule (cylinder d.toReferenceCylinder),
      (∫ y in cylinder d.toReferenceCylinder, differenceResidual A u v Gu Gv η y) =
        ∫ y in cylinder d.toReferenceCylinder,
          (obstaclePenalty k (fun y => max (ψ y) (φ y)) v y - obstaclePenalty k ψ u y) * η.val y) ∧
    (∀ᵐ y ∂volume.restrict (cylinder d.toReferenceCylinder),
      obstaclePenalty k (fun y => max (ψ y) (φ y)) v y - obstaclePenalty k ψ u y ≤
        obstaclePenalty k φ z y) ∧
    HasZeroLateralProfile p d.domain (Ioo d.bottom d.top)
      (fun y => v y - u y) (fun y => Gv y - Gu y) ∧
    HasInitialTrace (Pv - Pu) d.bottom_lt_top.le 0 := by
  let Q := d.toReferenceCylinder
  let χ : Space n × ℝ → ℝ := fun y => max (ψ y) (φ y)
  have hsφ' : HasCompactSupport φ := d.isCompact.of_isClosed_subset (isClosed_tsupport φ) hsφ
  have hsupport : tsupport χ ⊆ tsupport ψ ∪ tsupport φ :=
    closure_minimal
      ((Function.support_max ψ φ).trans (union_subset_union subset_closure subset_closure))
      ((isClosed_tsupport ψ).union (isClosed_tsupport φ))
  have hsχ : HasCompactSupport χ :=
    (hsψ.union hsφ').of_isClosed_subset (isClosed_tsupport χ) hsupport
  have hfitφ : tsupport φ ⊆ cylinder Q := hsφ.trans d.subset
  have hfitχ : tsupport χ ⊆ cylinder Q := hsupport.trans (union_subset hfitψ hfitφ)
  have hχ (y : Space n × ℝ) : 0 ≤ χ y ∧ χ y ≤ d.height :=
    ⟨(hψ y).1.trans (le_max_left _ _), max_le (hψ y).2 (hφ y).2⟩
  have hub := reference_penalty_bounds hn p hp ν Λ ν₁ A Q d.height d.height_pos.le hcψ hψ hsψ hfitψ hu
  have hzb := reference_penalty_bounds hn p hp ν Λ ν₁ A Q d.height d.height_pos.le hcφ hφ hsφ' hfitφ hz
  have hvb := reference_penalty_bounds hn p hp ν Λ ν₁ A Q d.height d.height_pos.le
    (hcψ.max hcφ) hχ hsχ hfitχ hv
  have huv := reference_penalty_le hn (ν := ν) (Λ := Λ) hu hv
    (hvb.mono fun _ hy => hy.1) (fun _ => le_max_left _ _)
  have hzv := reference_penalty_le hn (ν := ν) (Λ := Λ) hz hv
    (hvb.mono fun _ hy => hy.1) (fun _ => le_max_right _ _)
  refine ⟨?_, ?_, ?_, zero_lateral_profile_sub hu.2.2.1 hv.2.2.1, ?_⟩
  · filter_upwards [hub, hzb, hvb, huv, hzv] with y hyu hyz hyv hyuv hyzv
    exact ⟨⟨hyu.1, hyz.1⟩, ⟨hyuv, hyzv⟩, hyv.2⟩
  · intro η
    have hiu := hu.1.1.integrableTests η
    have hiv := hv.1.1.integrableTests η
    have hfu := integrable_source_mul_test hu.1.1.source_memLp η
    have hfv := integrable_source_mul_test hv.1.1.source_memLp η
    calc
      _ = (∫ y in cylinder Q, weakIntegrand A v Gv η.val y) -
          (∫ y in cylinder Q, weakIntegrand A u Gu η.val y) := integral_sub hiv hiu
      _ = (∫ y in cylinder Q, obstaclePenalty k χ v y * η.val y) -
          (∫ y in cylinder Q, obstaclePenalty k ψ u y * η.val y) := by
        rw [hv.1.2 η, hu.1.2 η]
      _ = _ := by
        simpa only [Pi.sub_apply, sub_mul] using (integral_sub hfv hfu).symm
  · filter_upwards [huv, hzv] with y hyu hyz
    apply sub_le_iff_le_add.mpr
    change (k : ℝ) * max (max (ψ y) (φ y) - v y) 0 ≤
      (k : ℝ) * max (φ y - z y) 0 + (k : ℝ) * max (ψ y - u y) 0
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg k)
    rw [← max_sub_sub_right]
    refine max_le (max_le ?_ ?_) (add_nonneg (le_max_right _ _) (le_max_right _ _))
    · exact (sub_le_sub_left hyu _).trans ((le_max_left _ _).trans (le_add_of_nonneg_left
        (le_max_right _ _)))
    · exact (sub_le_sub_left hyz _).trans ((le_max_left _ _).trans (le_add_of_nonneg_right
        (le_max_right _ _)))
  · have hu₀ := hu.2.2.2.1
    have hv₀ := hv.2.2.2.1
    unfold HasInitialTrace at hu₀ hv₀ ⊢
    rw [ContinuousMap.sub_apply, hv₀, hu₀, sub_zero]

open FunctionSpaces (DirichletSpace)
open FunctionSpaces.Evolution (initialTime)
open Equation.LocalEnergy.Weak (bottomCapAverage_of_zero_initial_path testTimeDerivative
  testSpatialGradient)
open Equation.Internal.LocalEnergy.Weak (ae_timeMeasure_iff ae_spatial_sections
  ae_terminal_energy_of_capped_distribution cappedPositiveEnergy cappedPositiveEnergy_eq_linear
  cappedPositiveEnergy_nonneg cappedPositivePart integral_spatial_profile_mul)
open scoped Topology

/-- Drop the monotone flux in the finite-cap test for `thm:removal`. -/
private theorem removal_cap_prefix {D : Set (Space n)} {b T k : ℝ} (hbt : b < T)
    (hk : 0 < k) {w f : Space n × ℝ → ℝ} {G F : Space n × ℝ → HilbertVec n}
    (hcap : Equation.LocalEnergy.Weak.SignedCapDistribution D b T k w G F f)
    (hbottom : Equation.LocalEnergy.Weak.BottomCapAverage D b T k w)
    (hf : Integrable f (cylinderMeasure D b T))
    (hf0 : ∀ᵐ y ∂cylinderMeasure D b T, 0 ≤ f y)
    (hmono : ∀ᵐ y ∂cylinderMeasure D b T, 0 ≤ inner ℝ (F y) (G y)) :
    ∀ᵐ t ∂volume.restrict (Ioo b T),
      Integrable (fun x => cappedPositiveEnergy k (w (x,t))) (volume.restrict D) ∧
      (∫ x in D, cappedPositiveEnergy k (w (x,t))) ≤
        k * (∫ s in Ioo b t, ∫ x in D, f (x,s)) := by
  obtain ⟨hEi, _, _, htest⟩ := hcap
  have hweak : ∀ θ : ℝ → ℝ, ContDiff ℝ 1 θ → HasCompactSupport θ →
      tsupport θ ⊆ Ioo b T → (∀ t, 0 ≤ θ t ∧ θ t ≤ 1) →
      0 ≤ (∫ t in Ioo b T, (∫ x in D, cappedPositiveEnergy k (w (x,t))) * deriv θ t) +
        ∫ t in Ioo b T, (k * ∫ x in D, f (x,t)) * θ t := by
    intro θ hθ hcθ hsθ hθ01
    have hleft : 0 ≤ ∫ y, inner ℝ (F y)
        (θ y.2 • (if 0 < w y ∧ w y < k then G y else 0)) ∂cylinderMeasure D b T := by
      apply integral_nonneg_of_ae
      filter_upwards [hmono] with y hy
      rw [real_inner_smul_right]
      apply mul_nonneg (hθ01 y.2).1
      split_ifs
      · exact hy
      · rw [inner_zero_right]
    obtain ⟨J, hJ⟩ := hcθ.deriv.exists_bound_of_continuous (hθ.continuous_deriv le_rfl)
    have hEpair := (integral_spatial_profile_mul D b T
      (fun y => cappedPositiveEnergy k (w y)) hEi (deriv θ) (measurable_deriv θ) J
      (fun t => by simpa only [Real.norm_eq_abs] using hJ t)).2.2
    have hfpair := integral_spatial_profile_mul D b T f hf θ hθ.continuous.measurable 1
      (fun t => by rw [Real.norm_of_nonneg (hθ01 t).1]; exact (hθ01 t).2)
    have hsrc : (∫ y, f y * (θ y.2 * cappedPositivePart k (w y))
          ∂cylinderMeasure D b T) ≤ k * (∫ y, f y * θ y.2 ∂cylinderMeasure D b T) := by
      rw [← integral_const_mul]
      refine integral_mono_of_nonneg ?_ (hfpair.1.const_mul k) ?_
      · filter_upwards [hf0] with y hy
        exact mul_nonneg hy
          (mul_nonneg (hθ01 y.2).1 (le_min hk.le (le_max_right _ _)))
      · filter_upwards [hf0] with y hy
        calc
          f y * (θ y.2 * cappedPositivePart k (w y)) ≤ f y * (θ y.2 * k) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (min_le_left _ _) (hθ01 y.2).1) hy
          _ = k * (f y * θ y.2) := by ring
    have h := hleft.trans (htest θ hθ hcθ hsθ hθ01)
    rw [hEpair] at h
    rw [hfpair.2.2, ← integral_const_mul] at hsrc
    conv_rhs at hsrc => simp only [← mul_assoc]
    exact h.trans (add_le_add le_rfl hsrc)
  have hterm := ae_terminal_energy_of_capped_distribution hbt hEi.integral_prod_right
    (K := fun _ => 0) (integrable_zero ℝ ℝ (volume.restrict (Ioo b T)))
    (hf.integral_prod_right.const_mul k)
    (fun t => integral_nonneg fun x => cappedPositiveEnergy_nonneg hk.le (w (x,t)))
    hbottom (fun θ hθ hcθ hsθ hθ01 => by
      simpa only [zero_mul, integral_zero] using hweak θ hθ hcθ hsθ hθ01)
  filter_upwards [hEi.prod_left_ae, hterm] with t hi ht
  exact ⟨hi, by simpa only [integral_zero, add_zero, integral_const_mul] using ht.2.2⟩

/-- The spatial mass of an identified (L^2) slice is continuous in the pivot. -/
private theorem removal_slice_mass_continuous {D : Set (Space n)} {b T : ℝ}
    (hDb : Bornology.IsBounded D) (P : HPath D b T) :
    Continuous (fun t => ∫ x in D, (P t : Space n → ℝ) x) := by
  let μ := spatialMeasure D
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let hOne : MemLp (fun _ : Space n => (1 : ℝ)) 2 μ := memLp_const 1
  let one : Lp ℝ 2 μ := hOne.toLp (fun _ => 1)
  let I : Lp ℝ 2 μ →L[ℝ] ℝ :=
    ((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ 2 2).flip one
  refine (I.continuous.comp P.continuous).congr fun t => ?_
  change ((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ 2 2 (P t)) one = _
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [hOne.coeFn_toLp] with x hx
  change P t x * one x = P t x
  rw [show one x = 1 from hx, mul_one]

open PParabolic.Coefficient.Internal renaming
  obstacle_signedCap_of_residual → signedCap_of_residual in
set_option linter.unusedVariables false in
/-- Test the forced difference at level zero to bound its mass on every actual
time slice, as in `thm:removal`. -/
theorem _root_.PParabolic.Coefficient.Internal.forcedZeroLevelSign
    (hn : 2 ≤ n)
    (p : Exponent)
    (hp : IsWienerExponent n p)
    (hp₂ : 2 < p.val)
    (ν Λ : ℝ)
    (ν₁ : 2 < p.val → ℝ)
    (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Q : ReferenceCylinder n)
    (u v f : Space n × ℝ → ℝ)
    (Gu Gv : Space n × ℝ → HilbertVec n)
    (Pu Pv : HPath Q.domain.carrier Q.bottom Q.top)
    (hu : Equation.LocalEnergy.Weak.HasEnergyOn p Q.domain.carrier Q.bottom Q.top u Gu)
    (hv : Equation.LocalEnergy.Weak.HasEnergyOn p Q.domain.carrier Q.bottom Q.top v Gv)
    (htr : HasZeroLateralProfile p Q.domain (Ioo Q.bottom Q.top) (fun y => v y - u y) (fun y => Gv y - Gu y))
    (hinit : HasInitialTrace (Pv - Pu) Q.bottom_lt_top.le 0)
    (hsections : ∀ t : ClosedTime Q.bottom Q.top, IsIdentifiedSlice u Pu t ∧ IsIdentifiedSlice v Pv t)
    (hpos : ∀ᵐ y ∂volume.restrict (cylinder Q), 0 ≤ v y - u y)
    (hbdd : ∃ B : ℝ, ∀ᵐ y ∂volume.restrict (cylinder Q), v y - u y ≤ B ∧ 0 ≤ f y ∧ f y ≤ B)
    (hf : AEStronglyMeasurable f (volume.restrict (cylinder Q)))
    (hw : WeakDifferenceLe A (cylinder Q) u v Gu Gv f) :
    (∀ t : ClosedTime Q.bottom Q.top,
      (∫ x in Q.domain.carrier, v (x,t.val) - u (x,t.val)) ≤
        ∫ y in spaceTimeCylinder Q.domain.carrier Q.bottom t.val, f y) ∧
    ∀ C : Set (Space n × ℝ), IsCompact C → C ⊆ cylinder Q →
      (∀ᵐ y ∂volume.restrict (cylinder Q \ C), f y = 0) →
      ∀ t : ClosedTime Q.bottom Q.top, (∫ x in Q.domain.carrier, v (x,t.val) - u (x,t.val)) ≤ ∫ y in C, f y := by
  let D := Q.domain.carrier
  let b := Q.bottom
  let T := Q.top
  let μx := spatialMeasure D
  let ρ := (volume : Measure ℝ).restrict (Ioo b T)
  let μ := cylinderMeasure D b T
  have hD := Q.domain.isOpen
  have hDb := Q.domain.isBounded
  have hbt : b < T := Q.bottom_lt_top
  have hμ : μ = volume.restrict (cylinder Q) := Measure.prod_restrict D (Ioo b T)
  let : IsFiniteMeasure μx := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : IsFiniteMeasure ρ := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (μx.prod ρ))
  let w : Space n × ℝ → ℝ := fun y => v y - u y
  let G : Space n × ℝ → HilbertVec n := fun y => Gv y - Gu y
  let F : Space n × ℝ → HilbertVec n := fun y => A y (Gv y) - A y (Gu y)
  let P : HPath D b T := Pv - Pu
  have hP (t : ClosedTime b T) : IsIdentifiedSlice w P t :=
    ((hsections t).2.sub (hsections t).1).trans (Lp.coeFn_sub _ _).symm
  have hP0 : P (initialTime hbt) = 0 := hinit
  obtain ⟨B, hB⟩ := hbdd
  rw [← hμ] at hB
  have hhf0 : ∀ᵐ y ∂μ, 0 ≤ f y := hB.mono fun _ hy => hy.2.1
  have hfb : MemLp f ∞ μ :=
    memLp_top_of_bound (hμ.symm ▸ hf) B
      (hB.mono fun y hy => (Real.norm_of_nonneg hy.2.1).trans_le hy.2.2)
  have hfi : Integrable f μ := hfb.integrable le_top
  have hwE : HasEnergyOn p D b T w G := HasEnergyOn.Internal.sub_value_gradient hD hDb hv hu
  have hμle : μ ≤ volume := hμ ▸ Measure.restrict_le_self
  have hF : MemLp F p.dual.q μ := (memLp_flux p (ν := ν) (Λ := Λ) A hμle hv.gradient_memLp).sub
    (memLp_flux p (ν := ν) (Λ := Λ) A hμle hu.gradient_memLp)
  have hmono : ∀ᵐ y ∂μ, 0 ≤ inner ℝ (F y) (G y) := by
    filter_upwards [ae_mono hμle (inferInstance : IsPStructure p ν Λ A).strictMono] with y hy
    by_cases h : Gv y = Gu y
    · simp [G, h]
    · exact (hy (Gv y) (Gu y) h).le
  have hres : ∀ φ : Analysis.smoothTestSubmodule (spaceTimeCylinder D b T), (∀ y, 0 ≤ φ.val y) →
      (∫ y, -w y * testTimeDerivative φ.val y +
        (∑ i, F y i * testSpatialGradient φ.val y i) - f y * φ.val y ∂μ) ≤ 0 := by
    intro φ hφ
    have hφlp : MemLp φ.val 1 μ :=
      φ.property.1.continuous.memLp_of_hasCompactSupport φ.property.2.1
    have hfiφ : Integrable (fun y => f y * φ.val y) μ := hfb.integrable_mul hφlp
    have hvi := integrable_weakIntegrand_on_cylinder (ν := ν) (Λ := Λ) (A := A) hv φ
    have hui := integrable_weakIntegrand_on_cylinder (ν := ν) (Λ := Λ) (A := A) hu φ
    have heq (y : Space n × ℝ) :
        -w y * testTimeDerivative φ.val y + (∑ i, F y i * testSpatialGradient φ.val y i) -
          f y * φ.val y = differenceResidual A u v Gu Gv φ.val y - f y * φ.val y := by
      have hinner : ∑ i, F y i * testSpatialGradient φ.val y i =
          inner ℝ (F y) (testSpatialGradient φ.val y) := by
        rw [PiLp.inner_apply]
        simp only [RCLike.inner_apply, conj_trivial]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [hinner]
      simp only [w, F, differenceResidual, weakIntegrand, inner_sub_left]
      ring
    rw [integral_congr_ae (Eventually.of_forall heq)]
    have hdiff : Integrable (differenceResidual A u v Gu Gv φ.val) μ := hvi.sub hui
    rw [integral_sub hdiff hfiφ, hμ]
    exact sub_nonpos.mpr (hw φ hφ)
  obtain ⟨W, _, hW⟩ := htr
  let Z : Time b T → DirichletSpace hn p hD hDb :=
    fun t => DirichletSpace.fromClass (W t.val)
  have hZ : ∀ᵐ t ∂timeMeasure b T,
      (fun x => w (x,t.val)) =ᵐ[μx] (Z t).scalarLp ∧
      (fun x => G (x,t.val)) =ᵐ[μx] (Z t).gradientLp := by
    have hWt := ae_timeMeasure_iff.mpr hW
    filter_upwards [hWt] with t ht
    exact ⟨ht.1.symm, ht.2.symm⟩
  have hE0 : HasEnergyOn p D b T (fun _ => 0) (fun _ => 0) := by
    simpa only [sub_self] using HasEnergyOn.Internal.sub_value_gradient hD hDb hu hu
  have hZ0 : ∀ᵐ t : Time b T ∂timeMeasure b T,
      (((0 : Sobolev p hD).val.fst : Space n → ℝ) =ᵐ[μx] fun _ => 0) ∧
      (((0 : Sobolev p hD).val.snd : Space n → HilbertVec n) =ᵐ[μx] fun _ => 0) := by
    exact Eventually.of_forall fun _ => ⟨Lp.coeFn_zero ℝ p.q μx, Lp.coeFn_zero (HilbertVec n) p.q μx⟩
  have hZ0nonneg : ∀ᵐ t : Time b T ∂timeMeasure b T,
      ∀ᵐ x ∂μx, 0 ≤ (0 : Sobolev p hD).val.fst x := by
    filter_upwards [hZ0] with t ht
    exact ht.1.mono fun _ hx => hx.ge
  obtain ⟨z, hz⟩ :=
    PParabolic.Existence.Internal.LocalEnergy.Weak.Testing.exists_original_difference_positive_path
      hwE hE0 Z (fun _ => 0) hZ hZ0 hZ0nonneg
  have hposSections : ∀ᵐ t ∂timeMeasure b T, ∀ᵐ x ∂μx, 0 ≤ w (x,t.val) :=
    ae_timeMeasure_iff.mpr (ae_spatial_sections (show ∀ᵐ y ∂μ, 0 ≤ w y from hμ.symm ▸ hpos))
  have hdom : ∀ᵐ t ∂timeMeasure b T, ∀ᵐ x ∂μx, max (w (x,t.val)) 0 ≤ P.interior t x := by
    filter_upwards [hposSections] with t ht
    filter_upwards [ht, hP (Time.toClosed t)] with x hx hxe
    exact ((max_eq_left hx).trans hxe).le
  let g : ℝ → ℝ := fun t => ∫ x in D, f (x,t)
  have hg : Integrable g ρ := hfi.integral_prod_right
  let M : ℝ → ℝ := fun t => ∫ s in Ioo b t, g s
  have hcap (k : ℝ) (hk : 0 < k) : ∀ᵐ t ∂ρ,
      Integrable (fun x => cappedPositiveEnergy k (w (x,t))) μx ∧
      (∫ x in D, cappedPositiveEnergy k (w (x,t))) ≤ k * M t := by
    have htest := signedCap_of_residual hn p hD hDb hbt hk w G F f hwE hF
      (hfb.mono_exponent le_top) z (by simpa only [sub_zero] using hz) hres
    exact removal_cap_prefix hbt hk htest
      (bottomCapAverage_of_zero_initial_path p D hDb hbt hk w G hwE P hP0 hdom) hfi hhf0 hmono
  -- The normalized cap differs from the mass by at most the cap times the spatial volume.
  let k : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  have hk (j : ℕ) : 0 < k j := by dsimp [k]; positivity
  have hk0 : Tendsto k atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hmassAE : ∀ᵐ s ∂timeMeasure b T, (∫ x in D, w (x,s.val)) ≤ M s.val := by
    have hall := ae_timeMeasure_iff.mpr (ae_all_iff.mpr (fun j => hcap (k j) (hk j)))
    filter_upwards [hall] with t ht
    have hwi : Integrable (fun x => w (x,t.val)) μx :=
      ((Lp.memLp (P (Time.toClosed t))).integrable (by norm_num)).congr (hP (Time.toClosed t)).symm
    have hbnd (j : ℕ) : (∫ x in D, w (x,t.val)) ≤ M t.val + (μx Set.univ).toReal * k j := by
      have hpoint (r : ℝ) : k j * r ≤ cappedPositiveEnergy (k j) r + k j * k j := by
        by_cases h : r ≤ k j
        · exact (mul_le_mul_of_nonneg_left h (hk j).le).trans
            (le_add_of_nonneg_left (cappedPositiveEnergy_nonneg (hk j).le r))
        · rw [cappedPositiveEnergy_eq_linear (hk j).le (le_of_not_ge h)]
          nlinarith only [sq_nonneg (k j)]
      have hi := integral_mono (hwi.const_mul (k j)) ((ht j).1.add (integrable_const (k j * k j)))
        (fun x => hpoint (w (x,t.val)))
      change (∫ x, k j * w (x,t.val) ∂μx) ≤
        (∫ x, cappedPositiveEnergy (k j) (w (x,t.val)) + k j * k j ∂μx) at hi
      rw [integral_const_mul, integral_add (ht j).1 (integrable_const (k j * k j)),
        integral_const, smul_eq_mul] at hi
      apply le_of_mul_le_mul_left _ (hk j)
      calc
        k j * (∫ x in D, w (x,t.val)) ≤
            (∫ x in D, cappedPositiveEnergy (k j) (w (x,t.val))) +
              (μx Set.univ).toReal * (k j * k j) := hi
        _ ≤ k j * M t.val + (μx Set.univ).toReal * (k j * k j) :=
          add_le_add (ht j).2 le_rfl
        _ = k j * (M t.val + (μx Set.univ).toReal * k j) := by ring
    have hlim : Tendsto (fun j => M t.val + (μx Set.univ).toReal * k j) atTop (𝓝 (M t.val)) := by
      simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (hk0.const_mul (μx Set.univ).toReal)
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall hbnd)
  have hprefix (t : ClosedTime b T) : ∫ s in b..t.val, g s ∂ρ = M t.val := by
    rw [intervalIntegral.integral_of_le t.property.1, integral_Ioc_eq_integral_Ioo]
    change ∫ s, g s ∂ρ.restrict (Ioo b t.val) = _
    rw [Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.mpr (Ioo_subset_Ioo_right t.property.2)]
  have hM : Continuous (fun t : ClosedTime b T => M t.val) := by
    exact ((hg.continuous_primitive b).comp continuous_subtype_val).congr hprefix
  let m : C(ClosedTime b T, ℝ) :=
    ⟨fun t => ∫ x in D, (P t : Space n → ℝ) x, removal_slice_mass_continuous hDb P⟩
  let m' : C(ClosedTime b T, ℝ) := ⟨fun t => min (m t) (M t.val), m.continuous.min hM⟩
  have hm (t : ClosedTime b T) : (∫ x in D, w (x,t.val)) = m t := integral_congr_ae (hP t)
  -- Both the identified slice mass and the accumulated source are continuous.
  have hmeq : m = m' := by
    apply closedTime_path_eq_of_ae_eq hbt
    filter_upwards [hmassAE] with t ht
    have ht' : m (Time.toClosed t) ≤ M (Time.toClosed t).val := (hm (Time.toClosed t)).symm.le.trans ht
    exact (min_eq_left ht').symm
  have hsource (t : ClosedTime b T) :
      M t.val = ∫ y in spaceTimeCylinder D b t.val, f y := by
    have hpμ : (volume.restrict D).prod (volume.restrict (Ioo b t.val)) =
        volume.restrict (spaceTimeCylinder D b t.val) := Measure.prod_restrict D (Ioo b t.val)
    have hfi' : Integrable f ((volume.restrict D).prod (volume.restrict (Ioo b t.val))) :=
      hfi.mono_measure (Measure.prod_mono le_rfl (Measure.restrict_mono
        (Ioo_subset_Ioo_right t.property.2) le_rfl))
    rw [← hpμ, integral_prod_symm _ hfi']
  have hmain (t : ClosedTime b T) :
      (∫ x in D, w (x,t.val)) ≤ ∫ y in spaceTimeCylinder D b t.val, f y := by
    rw [hm t, ← hsource t, congrArg (fun q : C(ClosedTime b T, ℝ) => q t) hmeq]
    exact min_le_right _ _
  refine ⟨hmain, fun C hC hsub hzero t => (hmain t).trans ?_⟩
  have hwhole : IntegrableOn f (cylinder Q) :=
    show Integrable f (volume.restrict (cylinder Q)) from hμ ▸ hfi
  have hwhole0 : 0 ≤ᵐ[volume.restrict (cylinder Q)] f := hμ ▸ hhf0
  have heq : (∫ y in cylinder Q, f y) = ∫ y in C, f y := by
    have hz : (∫ y in cylinder Q \ C, f y) = 0 := integral_eq_zero_of_ae hzero
    rw [setIntegral_sdiff hC.measurableSet hwhole hsub] at hz
    exact sub_eq_zero.mp hz
  rw [← heq]
  exact integral_mono_measure (Measure.restrict_mono
    (prod_mono Subset.rfl (Ioo_subset_Ioo_right t.property.2)) le_rfl) hwhole0 hwhole

/-- The added-only reaction bounds the mass increment at every closed time and
is itself bounded by the capacity of the added compact set. -/
theorem _root_.PParabolic.Coefficient.Internal.penaltyMass
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p) (hp₂ : 2 < p.val)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (d : PParabolic.Coefficient.CapacityDatum n) (ψ φ : Space n × ℝ → ℝ)
    (hcψ : Continuous ψ) (hcφ : Continuous φ)
    (hψ : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ d.height) (hφ : ∀ z, 0 ≤ φ z ∧ φ z ≤ d.height)
    (hsψ : HasCompactSupport ψ) (hfitψ : tsupport ψ ⊆ cylinder d.toReferenceCylinder)
    (hsφ : tsupport φ ⊆ d.compactSet) (k : ℕ) (hk : 0 < k)
    (u z v : Space n × ℝ → ℝ) (Gu Gz Gv : Space n × ℝ → HilbertVec n)
    (Pu Pz Pv : HPath d.domain.carrier d.bottom d.top)
    (hu : IsReferencePenalty p A d.toReferenceCylinder k ψ u Gu Pu)
    (hz : IsReferencePenalty p A d.toReferenceCylinder k φ z Gz Pz)
    (hv : IsReferencePenalty p A d.toReferenceCylinder k (fun y => max (ψ y) (φ y)) v Gv Pv) :
    let M := fun t : ClosedTime d.bottom d.top => ∫ x in d.domain.carrier, v (x,t.val) - u (x,t.val);
    let F := ∫ y in d.compactSet, obstaclePenalty k φ z y;
    BddAbove (Set.range M) ∧ sSup (Set.range M) ≤ F ∧
      F ≤ PParabolic.Coefficient.parabolicCapacity hn p hp ν Λ ν₁ A d := by
  intro M F
  let Q := d.toReferenceCylinder
  let f := obstaclePenalty k φ z
  obtain ⟨horder, hres, hreaction, htrace, hinit⟩ :=
    penaltySourceComparison hn p hp hp₂ ν Λ ν₁ A d ψ φ hcψ hcφ hψ hφ hsψ hfitψ hsφ
      k u z v Gu Gz Gv Pu Pz Pv hu hz hv
  have hw : WeakDifferenceLe A (cylinder Q) u v Gu Gv f := by
    intro η hη
    rw [hres η]
    apply integral_mono_ae
      (integrable_source_mul_test (hv.1.1.source_memLp.sub hu.1.1.source_memLp) η)
      (integrable_source_mul_test hz.1.1.source_memLp η)
    exact hreaction.mono fun y hy => mul_le_mul_of_nonneg_right hy (hη y)
  have hpos : ∀ᵐ y ∂volume.restrict (cylinder Q), 0 ≤ v y - u y :=
    horder.mono fun _ hy => sub_nonneg.mpr hy.2.1.1
  have hf₀ (y : Space n × ℝ) : 0 ≤ f y :=
    mul_nonneg (Nat.cast_nonneg k) (le_max_right _ _)
  have hbdd : ∃ B : ℝ, ∀ᵐ y ∂volume.restrict (cylinder Q), v y - u y ≤ B ∧ 0 ≤ f y ∧ f y ≤ B := by
    refine ⟨max d.height ((k : ℝ) * d.height), horder.mono fun y hy => ?_⟩
    refine ⟨(sub_le_self _ hy.1.1).trans (hy.2.2.trans (le_max_left _ _)), hf₀ y, ?_⟩
    exact (mul_le_mul_of_nonneg_left
      (max_le ((sub_le_self _ hy.1.2).trans (hφ y).2) d.height_pos.le)
      (Nat.cast_nonneg k)).trans (le_max_right _ _)
  have hzero : ∀ᵐ y ∂volume.restrict (cylinder Q \ d.compactSet), f y = 0 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset sdiff_subset horder,
      ae_restrict_mem ((isOpen_cylinder Q).measurableSet.diff d.isCompact.measurableSet)] with y hy hyout
    have hφy : φ y = 0 := image_eq_zero_of_notMem_tsupport (fun hyφ => hyout.2 (hsφ hyφ))
    simp only [f, obstaclePenalty, hφy, max_eq_right (sub_nonpos.mpr hy.1.2), mul_zero]
  have hslices : ∀ t : ClosedTime d.bottom d.top, M t ≤ F :=
    (forcedZeroLevelSign hn p hp hp₂ ν Λ ν₁ A Q u v f Gu Gv Pu Pv hu.2.1 hv.2.1 htrace hinit
      (fun t => ⟨hu.2.2.2.2 t, hv.2.2.2.2 t⟩) hpos hbdd hz.1.1.source_memLp.aestronglyMeasurable hw).2
        d.compactSet d.isCompact d.subset hzero
  have hupper : F ∈ upperBounds (Set.range M) := by
    rintro _ ⟨t, rfl⟩
    exact hslices t
  refine ⟨⟨F, hupper⟩, csSup_le ⟨M _, ⟨initialTime d.bottom_lt_top, rfl⟩⟩ hupper, ?_⟩
  -- Identify the given added-only slab with the corresponding ray at the same index.
  let j : Internal.PositiveIndex := ⟨k, hk⟩
  have hsφc : HasCompactSupport φ := d.isCompact.of_isClosed_subset (isClosed_tsupport φ) hsφ
  have hsφQ : tsupport φ ⊆ cylinder Q := hsφ.trans d.subset
  have hQΩ : cylinder Q ⊆ continuation Q.domain Q.bottom := fun _ hy => ⟨hy.1, hy.2.1⟩
  let Φ : ObstacleDatum Q.domain Q.bottom :=
    ⟨φ, fun y => (hφ y).1, ⟨d.height, by rintro _ ⟨y, rfl⟩; exact (hφ y).2⟩,
      hsφc, hsφQ.trans hQΩ⟩
  obtain ⟨w, J, hray, hb, hclosed, _⟩ :=
    Internal.penaltyApproximation hn p hp ν Λ ν₁ A Q d.height d.height_pos.le Φ hcφ
      (fun y => (hφ y).2) hsφQ
  obtain ⟨⟨R, hwref⟩, hreactionEq⟩ :=
    referencePenaltyOfRay hn p hp ν Λ ν₁ A Q Φ j (w j) (J j) (hray j)
      (hclosed j Q.top Q.bottom_lt_top)
  have hzw : z =ᵐ[volume.restrict (cylinder Q)] w j :=
    Internal.zero_slab_reaction_unique p (ν := ν) (Λ := Λ) A Q.domain Q.bottom_lt_top
      (fun y s => (k : ℝ) * max (φ y - s) 0)
      (fun _ _ _ hst => mul_le_mul_of_nonneg_left
        (max_le_max_right _ (sub_le_sub_left hst _)) (Nat.cast_nonneg k))
      (zero_slab_of_is_reference_penalty hwref) (zero_slab_of_is_reference_penalty hz)
  have hmassEq : (∫ y in continuation Q.domain Q.bottom, Internal.penaltySource j Φ.function (w j) y) =
      ∫ y in d.compactSet, Internal.penaltySource j Φ.function (w j) y := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (isOpen_continuation Q.domain Q.bottom).measurableSet (d.subset.trans hQΩ)
    intro y hy
    have hφy : φ y = 0 := image_eq_zero_of_notMem_tsupport (fun hyφ => hy.2 (hsφ hyφ))
    change (k : ℝ) * max (φ y - w j y) 0 = 0
    rw [hφy, max_eq_right (sub_nonpos.mpr (hb j y hy.1).1), mul_zero]
  let dφ : PParabolic.Coefficient.CapacityDatum n :=
    ⟨Q, d.height, tsupport φ, d.height_pos, hsφc, hsφQ⟩
  calc
    F = ∫ y in d.compactSet, Internal.penaltySource j Φ.function (w j) y := by
      apply integral_congr_ae
      rw [← hreactionEq]
      exact (ae_restrict_of_ae_restrict_of_subset d.subset hzw).mono fun y hy => by
        change (k : ℝ) * max (φ y - z y) 0 = (k : ℝ) * max (φ y - w j y) 0
        rw [hy]
    _ = ∫ y in continuation Q.domain Q.bottom, Internal.penaltySource j Φ.function (w j) y := hmassEq.symm
    _ ≤ PParabolic.Coefficient.parabolicCapacity hn p hp ν Λ ν₁ A dφ :=
      (Internal.penaltyCapacityBounds hn p hp ν Λ ν₁ A Q d.height d.height_pos.le Φ hcφ
        (fun y => (hφ y).2) hsφQ d.height_pos j (w j) (J j) (hray j)).1
    _ ≤ PParabolic.Coefficient.parabolicCapacity hn p hp ν Λ ν₁ A d :=
      Internal.capacityMonoSet hn p hp ν Λ ν₁ A dφ d rfl rfl hsφ

private theorem removal_le_on_open {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} [μ.IsOpenPosMeasure] {U : Set X}
    (hU : IsOpen U) {f g : X → ℝ} (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (hle : ∀ᵐ x ∂μ.restrict U, f x ≤ g x) :
    ∀ x ∈ U, f x ≤ g x := by
  have heq : f =ᵐ[μ.restrict U] fun x => min (f x) (g x) :=
    hle.mono fun _ hx => (min_eq_left hx).symm
  intro x hx
  have hc : ContinuousOn (fun x => min (f x) (g x)) U :=
    continuous_min.continuousOn.comp (hf.prodMk hg) (fun _ _ => mem_univ _)
  exact (Measure.eqOn_open_of_ae_eq heq hU hf hc hx).le.trans (min_le_right _ _)

set_option linter.unusedVariables false in
/-- Start smoothing the penalty increment after the added obstacle's support ends. -/
theorem _root_.PParabolic.Coefficient.Internal.removalPenaltyTimeWindow
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p) (hp₂ : 2 < p.val)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (d : PParabolic.Coefficient.CapacityDatum n) (ψ φ : Space n × ℝ → ℝ)
    (hcψ : Continuous ψ) (hcφ : Continuous φ)
    (hψ : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ d.height) (hφ : ∀ z, 0 ≤ φ z ∧ φ z ≤ d.height)
    (hsψ : HasCompactSupport ψ) (hfitψ : tsupport ψ ⊆ cylinder d.toReferenceCylinder)
    (hsφ : tsupport φ ⊆ d.compactSet) (tstar : ℝ)
    (hstop : d.compactSet ⊆ {y | y.2 ≤ tstar}) (k : ℕ)
    (u z v : Space n × ℝ → ℝ) (Gu Gz Gv : Space n × ℝ → HilbertVec n)
    (Pu Pz Pv : HPath d.domain.carrier d.bottom d.top)
    (hu : IsReferencePenalty p A d.toReferenceCylinder k ψ u Gu Pu)
    (hz : IsReferencePenalty p A d.toReferenceCylinder k φ z Gz Pz)
    (hv : IsReferencePenalty p A d.toReferenceCylinder k (fun y => max (ψ y) (φ y)) v Gv Pv)
    (hucont : ContinuousOn u (cylinder d.toReferenceCylinder))
    (hvcont : ContinuousOn v (cylinder d.toReferenceCylinder)),
    ∀ y ∈ cylinder d.toReferenceCylinder, tstar < y.2 → let δ := v y - u y;
    0 ≤ δ ∧ δ ≤ min d.height (C * (PParabolic.Coefficient.parabolicCapacity hn p hp ν Λ ν₁ A d) ^
      (p.val / ((n : ℝ) * (p.val - 2) + p.val)) *
      (y.2 - tstar) ^ (-(n : ℝ) / ((n : ℝ) * (p.val - 2) + p.val))) := by
  obtain ⟨C, hC, hsmooth⟩ := differenceSmoothing hn p hp hp₂ ν Λ ν₁
  refine ⟨C, hC, ?_⟩
  intro A hA d ψ φ hcψ hcφ hψ hφ hsψ hfitψ hsφ tstar hstop k u z v Gu Gz Gv Pu Pz Pv
    hu hz hv hucont hvcont
  let Q := d.toReferenceCylinder
  let cap := PParabolic.Coefficient.parabolicCapacity hn p hp ν Λ ν₁ A d
  let lam : ℝ := (n : ℝ) * (p.val - 2) + p.val
  let B (t : ℝ) := C * cap ^ (p.val / lam) * (t - tstar) ^ (-(n : ℝ) / lam)
  let w (y : Space n × ℝ) := v y - u y
  have hcap : 0 ≤ cap :=
    (Classical.choose_spec (existsUnique_parabolicCapacity hn p hp ν Λ ν₁ A d).exists).1.1
  have hφ_after (y : Space n × ℝ) (hy : tstar < y.2) : φ y = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hyφ => (not_le_of_gt hy) (hstop (hsφ hyφ)))
  intro y hy hyt
  change 0 ≤ w y ∧ w y ≤ min d.height (B y.2)
  by_cases hstart : 0 < k ∧ d.bottom < tstar
  · obtain ⟨hk, hbtstar⟩ := hstart
    let D := d.domain.carrier
    let I := Ioo tstar d.top
    let W := spaceTimeCylinder D tstar d.top
    have hI : I ⊆ Ioo d.bottom d.top := Ioo_subset_Ioo_left hbtstar.le
    have hW : W ⊆ cylinder Q := prod_mono Subset.rfl hI
    have hWo : IsOpen W := d.domain.isOpen.prod isOpen_Ioo
    have hyW : y ∈ W := ⟨hy.1, hyt, hy.2.2⟩
    obtain ⟨horder, _, hreaction, htrace, _⟩ :=
      penaltySourceComparison hn p hp hp₂ ν Λ ν₁ A d ψ φ hcψ hcφ hψ hφ hsψ hfitψ hsφ
        k u z v Gu Gz Gv Pu Pz Pv hu hz hv
    have horderW := ae_restrict_of_ae_restrict_of_subset hW horder
    have hw : ∀ᵐ q ∂volume.restrict W, 0 ≤ w q ∧ w q ≤ d.height :=
      horderW.mono fun q hq =>
        ⟨sub_nonneg.mpr hq.2.1.1, (sub_le_self _ hq.1.1).trans hq.2.2⟩
    have hwc : ContinuousOn w W := (hvcont.sub hucont).mono hW
    refine ⟨removal_le_on_open hWo continuousOn_const hwc (hw.mono fun _ hq => hq.1) y hyW,
      le_min (removal_le_on_open hWo hwc continuousOn_const (hw.mono fun _ hq => hq.2) y hyW) ?_⟩
    have huW := hu.1.restrict hWo hW
    have hvW := hv.1.restrict hWo hW
    have hweak : WeakDifferenceLe A W u v Gu Gv 0 := by
      intro η hη
      have hfu := integrable_source_mul_test huW.1.source_memLp η
      have hfv := integrable_source_mul_test hvW.1.source_memLp η
      simp only [Pi.zero_apply, zero_mul, integral_zero]
      calc
        _ = (∫ q in W, weakIntegrand A v Gv η.val q) -
            (∫ q in W, weakIntegrand A u Gu η.val q) :=
          integral_sub (hvW.1.integrableTests η) (huW.1.integrableTests η)
        _ = ∫ q in W, (obstaclePenalty k (fun q => max (ψ q) (φ q)) v q -
              obstaclePenalty k ψ u q) * η.val q := by
          rw [hvW.2 η, huW.2 η]
          simpa only [Pi.sub_apply, sub_mul] using (integral_sub hfv hfu).symm
        _ ≤ 0 := by
          apply integral_nonpos_of_ae
          filter_upwards [ae_restrict_of_ae_restrict_of_subset hW hreaction,
            horderW, ae_restrict_mem hWo.measurableSet] with q hq hqorder hqW
          have hf : obstaclePenalty k φ z q = 0 := by
            simp only [obstaclePenalty, hφ_after q hqW.2.1,
              max_eq_right (sub_nonpos.mpr hqorder.1.2), mul_zero]
          exact mul_nonpos_of_nonpos_of_nonneg (hq.trans_eq hf) (hη q)
    obtain ⟨hMbound, hMF, hFcap⟩ :=
      penaltyMass hn p hp hp₂ ν Λ ν₁ A d ψ φ hcψ hcφ hψ hφ hsψ hfitψ hsφ
        k hk u z v Gu Gz Gv Pu Pz Pv hu hz hv
    have hmass (t : ClosedTime d.bottom d.top) : (∫ x in D, w (x,t.val)) ≤ cap :=
      (le_csSup hMbound ⟨t, rfl⟩).trans (hMF.trans hFcap)
    let μ := volume.restrict D
    let ρ := volume.restrict I
    let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr d.domain.isBounded.measure_lt_top.ne
    have hprod : μ.prod ρ = volume.restrict W := by
      change (volume.restrict D).prod (volume.restrict I) = volume.restrict (D ×ˢ I)
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    have hsliceOrder : ∀ᵐ t ∂ρ, ∀ᵐ x ∂μ,
        (0 ≤ u (x,t) ∧ 0 ≤ z (x,t)) ∧ (u (x,t) ≤ v (x,t) ∧ z (x,t) ≤ v (x,t)) ∧
          v (x,t) ≤ d.height := by
      rw [← hprod] at horderW
      exact Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae horderW)
    have hsliceLp (t : ClosedTime d.bottom d.top) :
        MemLp (fun x => u (x,t.val)) 2 μ ∧ MemLp (fun x => v (x,t.val)) 2 μ :=
      ⟨(memLp_congr_ae (hu.2.2.2.2 t)).2 (Lp.memLp (Pu t)),
       (memLp_congr_ae (hv.2.2.2.2 t)).2 (Lp.memLp (Pv t))⟩
    have hL2 : ∃ K : ℝ, ∀ᵐ t ∂ρ,
        MemLp (fun x => u (x,t)) 2 μ ∧ MemLp (fun x => v (x,t)) 2 μ ∧
          (∫ x, u (x,t) ^ 2 ∂μ) + (∫ x, v (x,t) ^ 2 ∂μ) ≤ K := by
      refine ⟨2 * (∫ _ : Space n, d.height ^ 2 ∂μ), ?_⟩
      filter_upwards [hsliceOrder, ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht htI
      have ht' := hI htI
      obtain ⟨hu₂, hv₂⟩ := hsliceLp ⟨t, ht'.1.le, ht'.2.le⟩
      refine ⟨hu₂, hv₂, ?_⟩
      rw [two_mul]
      exact add_le_add
        (integral_mono_ae hu₂.integrable_sq (integrable_const _) (ht.mono fun x hx =>
          pow_le_pow_left₀ hx.1.1 (hx.2.1.1.trans hx.2.2) 2))
        (integral_mono_ae hv₂.integrable_sq (integrable_const _) (ht.mono fun x hx =>
          pow_le_pow_left₀ (hx.1.1.trans hx.2.1.1) hx.2.2 2))
    have hmassAE : ∀ᵐ t ∂ρ, (∫⁻ x, ENNReal.ofReal (w (x,t)) ∂μ) ≤ ENNReal.ofReal cap := by
      filter_upwards [hsliceOrder, ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht htI
      have ht' := hI htI
      let τ : ClosedTime d.bottom d.top := ⟨t, ht'.1.le, ht'.2.le⟩
      obtain ⟨hu₂, hv₂⟩ := hsliceLp τ
      have hi : Integrable (fun x => w (x,t)) μ := (hv₂.sub hu₂).integrable (by norm_num)
      rw [← ofReal_integral_eq_lintegral_ofReal hi (ht.mono fun _ hx => sub_nonneg.mpr hx.2.1.1)]
      exact ENNReal.ofReal_le_ofReal (hmass τ)
    have huE := Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict hu.2.1
      (Subset.rfl : D ⊆ D) hI
    have hvE := Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict hv.2.1
      (Subset.rfl : D ⊆ D) hI
    have hbound := (hsmooth A D d.domain.isOpen (Or.inr ⟨d.domain, rfl⟩)
      tstar d.top (hyt.trans hy.2.2) u v Gu Gv huE hvE hL2 ⟨d.height, hw⟩
      (htrace.restrict hI) hweak cap hcap hmassAE).1
    -- First use continuity in space on the conull time set, then continuity in time.
    have htime : ∀ᵐ t ∂ρ, w (y.1,t) ≤ B t := by
      filter_upwards [hbound, ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht htI
      have hc : ContinuousOn (fun x => w (x,t)) D :=
        hwc.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hx => ⟨hx, htI⟩)
      exact removal_le_on_open d.domain.isOpen hc continuousOn_const ht y.1 hy.1
    have hc : ContinuousOn (fun t => w (y.1,t)) I :=
      hwc.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ ht => ⟨hy.1, ht⟩)
    have hBc : ContinuousOn B I := by
      intro t ht
      exact (continuousAt_const.mul ((continuous_id.continuousAt.sub continuousAt_const).rpow_const
        (Or.inl (sub_ne_zero.mpr ht.1.ne')))).continuousWithinAt
    exact removal_le_on_open isOpen_Ioo hc hBc htime y.2 hyW.2
  · -- The reactions agree on the whole reference slab in either degenerate case.
    have hs : obstaclePenalty k (fun q => max (ψ q) (φ q)) = obstaclePenalty k ψ := by
      by_cases hk : 0 < k
      · have hb : tstar ≤ d.bottom := le_of_not_gt fun h => hstart ⟨hk, h⟩
        have hφzero (q : Space n × ℝ) : φ q = 0 := by
          apply image_eq_zero_of_notMem_tsupport
          intro hq
          exact (not_le_of_gt (d.subset (hsφ hq)).2.1) ((hstop (hsφ hq)).trans hb)
        apply congrArg (obstaclePenalty k)
        funext q
        rw [hφzero q, max_eq_left (hψ q).1]
      · have hk₀ : k = 0 := Nat.eq_zero_of_not_pos hk
        funext a q
        simp only [hk₀, obstaclePenalty, Nat.cast_zero, zero_mul]
    have hv₀ := zero_slab_of_is_reference_penalty hv
    rw [hs] at hv₀
    have heq : v =ᵐ[volume.restrict (cylinder Q)] u :=
      Internal.zero_slab_reaction_unique p (ν := ν) (Λ := Λ) A Q.domain Q.bottom_lt_top
        (fun q s => (k : ℝ) * max (ψ q - s) 0)
        (fun _ _ _ hst => mul_le_mul_of_nonneg_left
          (max_le_max_right _ (sub_le_sub_left hst _)) (Nat.cast_nonneg k))
        (zero_slab_of_is_reference_penalty hu) hv₀
    have hyEq := Measure.eqOn_open_of_ae_eq heq (isOpen_cylinder Q) hvcont hucont hy
    have hw₀ : w y = 0 := sub_eq_zero.mpr hyEq
    have hB₀ : 0 ≤ B y.2 :=
      mul_nonneg (mul_nonneg hC.le (Real.rpow_nonneg hcap _))
        (Real.rpow_nonneg (sub_pos.mpr hyt).le _)
    rw [hw₀]
    exact ⟨le_rfl, le_min d.height_pos.le hB₀⟩

open scoped Classical Topology

private theorem removal_fatou_of_tendsto {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : ℕ → X → ℝ} {g : X → ℝ} {M : ℝ} {mass : ℕ → ℝ} (hM : 0 ≤ M)
    (hf : ∀ j, Integrable (f j) μ) (hf₀ : ∀ j, 0 ≤ᵐ[μ] f j)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun j => f j x) atTop (𝓝 (g x)))
    (hmass : ∀ j, (∫ x, f j x ∂μ) ≤ mass j)
    (hmasslim : Tendsto mass atTop (𝓝 M)) :
    Integrable g μ ∧ (∫ x, g x ∂μ) ≤ M := by
  have hg₀ : 0 ≤ᵐ[μ] g := by
    filter_upwards [hlim, ae_all_iff.mpr hf₀] with x hx hfx
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds hx hfx
  have hmass' : (∫⁻ x, ENNReal.ofReal (g x) ∂μ) ≤ ENNReal.ofReal M := calc
    _ = ∫⁻ x, liminf (fun j => ENNReal.ofReal (f j x)) atTop ∂μ :=
      lintegral_congr_ae (hlim.mono fun _ hx =>
        (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hx).liminf_eq.symm)
    _ ≤ liminf (fun j => ∫⁻ x, ENNReal.ofReal (f j x) ∂μ) atTop :=
      lintegral_liminf_le' (fun j => (hf j).aemeasurable.ennreal_ofReal)
    _ ≤ ENNReal.ofReal M := by
      have hbound : ∀ᶠ j : ℕ in atTop,
          (∫⁻ x, ENNReal.ofReal (f j x) ∂μ) ≤ ENNReal.ofReal (mass j) :=
        Eventually.of_forall fun j => by
          rw [← ofReal_integral_eq_lintegral_ofReal (hf j) (hf₀ j)]
          exact ENNReal.ofReal_le_ofReal (hmass j)
      exact (liminf_le_liminf hbound).trans_eq
        (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hmasslim).liminf_eq
  have hg : Integrable g μ :=
    ⟨aestronglyMeasurable_of_tendsto_ae atTop (fun j => (hf j).1) hlim,
      (hasFiniteIntegral_iff_ofReal hg₀).2 (hmass'.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hg, (ENNReal.ofReal_le_ofReal_iff hM).mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hg hg₀]
  exact hmass'

private theorem removal_fatou {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : ℕ → X → ℝ} {g : X → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ j, Integrable (f j) μ) (hf₀ : ∀ j, 0 ≤ᵐ[μ] f j)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun j => f j x) atTop (𝓝 (g x)))
    (hmass : ∀ j, (∫ x, f j x ∂μ) ≤ M) :
    Integrable g μ ∧ (∫ x, g x ∂μ) ≤ M :=
  removal_fatou_of_tendsto hM hf hf₀ hlim hmass tendsto_const_nhds

private theorem removal_max_support {ψ φ : Space n × ℝ → ℝ} :
    tsupport (fun y => max (ψ y) (φ y)) ⊆ tsupport ψ ∪ tsupport φ := by
  apply closure_minimal _ (isClosed_closure.union isClosed_closure)
  intro y hy
  by_contra hn
  have hψ := image_eq_zero_of_notMem_tsupport (f := ψ) (fun h => hn (Or.inl h))
  have hφ := image_eq_zero_of_notMem_tsupport (f := φ) (fun h => hn (Or.inr h))
  exact hy (show max (ψ y) (φ y) = 0 by rw [hψ, hφ, max_self])

private theorem removal_domain_eq {D E : ReferenceDomain n} (h : D.carrier = E.carrier) :
    D = E := by
  cases D
  cases E
  cases h
  rfl

open Analysis.Comparison (lowerRegularization lowerRegularization_mono_domain
  lowerRegularization_mono_on)
open Analysis.Internal.Comparison (lowerRegularization_is_lsc_envelope)

private theorem removal_balayage_mono_reference (p : Exponent) (A : StructureOperator n)
    {D E : ReferenceDomain n} {b : ℝ} (hDE : D.carrier ⊆ E.carrier)
    (ψ : ObstacleDatum D b) (φ : ObstacleDatum E b) (hψφ : ψ.function = φ.function)
    (y : continuation D b) :
    balayage p A D b ψ y ≤ balayage p A E b φ ⟨y.val, hDE y.property.1, y.property.2⟩ := by
  let U := continuation D b
  let V := continuation E b
  have hUV : U ⊆ V := prod_mono hDE subset_rfl
  change lowerRegularization U (Internal.pointwiseReduction p A U ψ.function) y.val ≤
    lowerRegularization V (Internal.pointwiseReduction p A V φ.function) y.val
  rw [hψφ]
  refine (lowerRegularization_mono_on U _ _ ?_ y.val).trans
    (lowerRegularization_mono_domain U V _ hUV y.val)
  intro x _
  apply le_iInf
  intro v
  let w : Internal.pointwiseMajorants p A U φ.function :=
    ⟨v.val, v.property.1.restrict (isOpen_continuation D b) hUV,
      fun z hz => v.property.2 z (hUV hz)⟩
  exact iInf_le (fun w : Internal.pointwiseMajorants p A U φ.function => w.val x) w

set_option linter.unusedVariables false in
/-- Transfer the synchronized penalty estimates to the continuous balayage limits. -/
theorem _root_.PParabolic.Coefficient.Internal.removalContinuousTransfer (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p) (hp₂ : 2 < p.val) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : StructureOperator n)
      [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
      (d : PParabolic.Coefficient.CapacityDatum n) (ψ φ : ObstacleDatum d.domain d.bottom)
      (hcψ : Continuous ψ.function) (hcφ : Continuous φ.function)
      (hψ : ∀ y, ψ.function y ≤ d.height) (hφ : ∀ y, φ.function y ≤ d.height)
      (hsφ : tsupport φ.function ⊆ d.compactSet) (tstar : ℝ) (hstop : d.compactSet ⊆ {y | y.2 ≤ tstar}),
      (let δ := fun y : continuation d.domain d.bottom =>
          (balayage p A d.domain d.bottom (maxReferenceObstacle ψ φ) y).toReal -
            (balayage p A d.domain d.bottom ψ y).toReal;
        (∀ y, 0 ≤ δ y) ∧
        (∀ y : continuation d.domain d.bottom, tstar < y.val.2 →
          let δ := δ y; 0 ≤ δ ∧ δ ≤ min d.height
            (C * (PParabolic.Coefficient.parabolicCapacity hn p hp ν Λ ν₁ A d) ^
               (p.val / ((n : ℝ) * (p.val - 2) + p.val)) *
              (y.val.2 - tstar) ^ (-(n : ℝ) / ((n : ℝ) * (p.val - 2) + p.val)))) ∧
        (∀ᵐ t ∂volume.restrict (Ioi d.bottom), ∀ ht : d.bottom < t,
          IntegrableOn (fun x => if hx : x ∈ d.domain.carrier then δ ⟨(x,t),hx,ht⟩ else 0) d.domain.carrier ∧
          (∫ x in d.domain.carrier, if hx : x ∈ d.domain.carrier then δ ⟨(x,t),hx,ht⟩ else 0) ≤
            PParabolic.Coefficient.parabolicCapacity hn p hp ν Λ ν₁ A d)) ∧
      (∀ (m : ℝ) (hm : IsWholeSpaceCompactCapacity p A d.bottom d.compactSet d.height m),
        let δ := fun y : {y : Space n × ℝ // d.bottom < y.2} =>
          (wholeSpaceBalayage p A d.bottom (maxReferenceObstacle ψ φ).function
            (maxReferenceObstacle ψ φ).nonneg (maxReferenceObstacle ψ φ).bounded
            (maxReferenceObstacle ψ φ).compactSupport
            (fun y hy => ((maxReferenceObstacle ψ φ).support_subset hy).2) y).toReal -
          (wholeSpaceBalayage p A d.bottom (ψ).function (ψ).nonneg
            (ψ).bounded (ψ).compactSupport (fun y hy => ((ψ).support_subset hy).2) y).toReal;
        (∀ y, 0 ≤ δ y) ∧
        (∀ y : {y : Space n × ℝ // d.bottom < y.2}, tstar < y.val.2 →
          0 ≤ δ y ∧ δ y ≤ min d.height
            (C * m ^ (p.val / ((n : ℝ) * (p.val - 2) + p.val)) *
              (y.val.2 - tstar) ^ (-(n : ℝ) / ((n : ℝ) * (p.val - 2) + p.val)))) ∧
        (∀ᵐ t ∂volume.restrict (Ioi d.bottom), ∀ ht : d.bottom < t, Integrable (fun x => δ ⟨(x,t),ht⟩) ∧
          (∫ x, δ ⟨(x,t),ht⟩) ≤ m)) := by
  obtain ⟨C, hC, hwindow⟩ := removalPenaltyTimeWindow hn p hp hp₂ ν Λ ν₁
  refine ⟨C, hC, ?_⟩
  intro A hA d ψ φ hcψ hcφ hψ hφ hsφ tstar hstop
  let cap := PParabolic.Coefficient.parabolicCapacity hn p hp ν Λ ν₁ A
  let lambda : ℝ := (n : ℝ) * (p.val - 2) + p.val
  let wait (a m t : ℝ) := min a (C * m ^ (p.val / lambda) * (t - tstar) ^ (-(n : ℝ) / lambda))
  let diff (e : CapacityDatum n) (ψ φ : ObstacleDatum e.domain e.bottom)
      (y : continuation e.domain e.bottom) :=
    (balayage p A e.domain e.bottom (maxReferenceObstacle ψ φ) y).toReal -
      (balayage p A e.domain e.bottom ψ y).toReal
  have hfinite (e : CapacityDatum n) (ψ φ : ObstacleDatum e.domain e.bottom)
      (hcψ : Continuous ψ.function) (hcφ : Continuous φ.function)
      (hψ : ∀ y, ψ.function y ≤ e.height) (hφ : ∀ y, φ.function y ≤ e.height)
      (hsφ : tsupport φ.function ⊆ e.compactSet)
      (hstop : e.compactSet ⊆ {y | y.2 ≤ tstar}) (t : ℝ) (ht : e.bottom < t) :
      (∀ x (hx : x ∈ e.domain.carrier), 0 ≤ diff e ψ φ ⟨(x,t),hx,ht⟩ ∧
        (tstar < t → diff e ψ φ ⟨(x,t),hx,ht⟩ ≤ wait e.height (cap e) t)) ∧
      IntegrableOn (fun x => if hx : x ∈ e.domain.carrier then diff e ψ φ ⟨(x,t),hx,ht⟩ else 0)
        e.domain.carrier ∧
      (∫ x in e.domain.carrier, if hx : x ∈ e.domain.carrier then diff e ψ φ ⟨(x,t),hx,ht⟩
        else 0) ≤ cap e := by
    -- The old obstacle and the evaluation time may both extend past the given top.
    obtain ⟨s, hs⟩ := ψ.compactSupport.bddAbove_image continuous_snd.continuousOn
    let T := max (max t e.top) s + 1
    have htT : t < T := ((le_max_left t e.top).trans (le_max_left _ s)).trans_lt (lt_add_one _)
    have heT : e.top < T := ((le_max_right t e.top).trans (le_max_left _ s)).trans_lt (lt_add_one _)
    let E : CapacityDatum n :=
      ⟨⟨e.domain, e.bottom, T, e.bottom_lt_top.trans heT⟩, e.height, e.compactSet,
        e.height_pos, e.isCompact, fun y hy =>
          ⟨(e.subset hy).1, (e.subset hy).2.1, (e.subset hy).2.2.trans heT⟩⟩
    let Q := E.toReferenceCylinder
    -- The two admissible-source suprema are on the same continuation.
    have hcap : cap E = cap e := by
      obtain ⟨hE, hmassE⟩ := parabolicCapacityFormula hn p hp ν Λ ν₁ A E
      obtain ⟨he, hmasse⟩ := parabolicCapacityFormula hn p hp ν Λ ν₁ A e
      exact (ENNReal.ofReal_eq_ofReal_iff hE.1 he.1).mp (hmassE.trans hmasse.symm)
    have hψfit : tsupport ψ.function ⊆ cylinder Q := fun y hy =>
      ⟨(ψ.support_subset hy).1, (ψ.support_subset hy).2,
        (hs ⟨y, hy, rfl⟩).trans_lt ((le_max_right _ s).trans_lt (lt_add_one _))⟩
    have hφfit : tsupport φ.function ⊆ cylinder Q := hsφ.trans E.subset
    let χ := maxReferenceObstacle ψ φ
    have hχc : Continuous χ.function := hcψ.max hcφ
    have hχb (y) : χ.function y ≤ e.height := max_le (hψ y) (hφ y)
    have hχfit : tsupport χ.function ⊆ cylinder Q :=
      removal_max_support.trans (union_subset hψfit hφfit)
    obtain ⟨u, Gu, hu, _, huc, U, _, hU, _, hUlim, _⟩ :=
      Internal.penaltyApproximation hn p hp ν Λ ν₁ A Q e.height e.height_pos.le ψ hcψ hψ hψfit
    obtain ⟨z, Gz, hz, _, hzc, _⟩ :=
      Internal.penaltyApproximation hn p hp ν Λ ν₁ A Q e.height e.height_pos.le φ hcφ hφ hφfit
    obtain ⟨v, Gv, hv, _, hvc, V, _, hV, _, hVlim, _⟩ :=
      Internal.penaltyApproximation hn p hp ν Λ ν₁ A Q e.height e.height_pos.le χ hχc hχb hχfit
    let w (k : Internal.PositiveIndex) (x : Space n) := v k (x,t) - u k (x,t)
    have hdata (k : Internal.PositiveIndex) :
        (∀ x ∈ e.domain.carrier, 0 ≤ w k x ∧
          (tstar < t → w k x ≤ wait e.height (cap e) t)) ∧
        IntegrableOn (w k) e.domain.carrier ∧ (∫ x in e.domain.carrier, w k x) ≤ cap e := by
      have hucl := huc k T Q.bottom_lt_top
      have hzcl := hzc k T Q.bottom_lt_top
      have hvcl := hvc k T Q.bottom_lt_top
      obtain ⟨⟨Pu, hPu⟩, _⟩ := referencePenaltyOfRay hn p hp ν Λ ν₁ A Q ψ k (u k) (Gu k)
        (hu k) hucl
      obtain ⟨⟨Pz, hPz⟩, _⟩ := referencePenaltyOfRay hn p hp ν Λ ν₁ A Q φ k (z k) (Gz k)
        (hz k) hzcl
      obtain ⟨⟨Pv, hPv⟩, _⟩ := referencePenaltyOfRay hn p hp ν Λ ν₁ A Q χ k (v k) (Gv k)
        (hv k) hvcl
      have hclosed : cylinder Q ⊆ closure e.domain.carrier ×ˢ Icc e.bottom T :=
        prod_mono subset_closure Ioo_subset_Icc_self
      have hcu := hucl.1.mono hclosed
      have hcv := hvcl.1.mono hclosed
      have hargs (y) := And.intro (ψ.nonneg y) (hψ y)
      have hargφ (y) := And.intro (φ.nonneg y) (hφ y)
      have horder := (penaltySourceComparison hn p hp hp₂ ν Λ ν₁ A E ψ.function φ.function
        hcψ hcφ hargs hargφ ψ.compactSupport hψfit hsφ k.val
        (u k) (z k) (v k) (Gu k) (Gz k) (Gv k) Pu Pz Pv hPu hPz hPv).1
      refine ⟨fun x hx => ⟨?_, ?_⟩, ?_, ?_⟩
      · exact sub_nonneg.mpr (removal_le_on_open (isOpen_cylinder Q) hcu hcv
          (horder.mono fun _ hy => hy.2.1.1) (x,t) ⟨hx,ht,htT⟩)
      · intro htt
        have h := (hwindow A E ψ.function φ.function hcψ hcφ hargs hargφ
          ψ.compactSupport hψfit hsφ tstar hstop k.val (u k) (z k) (v k)
          (Gu k) (Gz k) (Gv k) Pu Pz Pv hPu hPz hPv hcu hcv (x,t) ⟨hx,ht,htT⟩ htt).2
        change w k x ≤ wait e.height (cap E) t at h
        rwa [hcap] at h
      · have hc : ContinuousOn (w k) (closure e.domain.carrier) :=
          (hvcl.1.sub hucl.1).comp (continuous_id.prodMk continuous_const).continuousOn
            (fun _ hx => ⟨hx,ht.le,htT.le⟩)
        exact (hc.integrableOn_compact e.domain.isBounded.isCompact_closure).mono_set subset_closure
      · obtain ⟨hM, hMF, hF⟩ :=
          penaltyMass hn p hp hp₂ ν Λ ν₁ A E ψ.function φ.function hcψ hcφ hargs hargφ
            ψ.compactSupport hψfit hsφ k.val k.property
            (u k) (z k) (v k) (Gu k) (Gz k) (Gv k) Pu Pz Pv hPu hPz hPv
        rw [← hcap]
        exact (le_csSup hM ⟨⟨t, ht.le, htT.le⟩, rfl⟩).trans (hMF.trans hF)
    let g (x : Space n) := if hx : x ∈ e.domain.carrier then diff e ψ φ ⟨(x,t),hx,ht⟩ else 0
    have hlim (x : Space n) (hx : x ∈ e.domain.carrier) :
        Tendsto (fun k => w k x) atTop (𝓝 (g x)) := by
      have hUeq := congrArg EReal.toReal (hU ⟨(x,t),hx,ht⟩)
      have hVeq := congrArg EReal.toReal (hV ⟨(x,t),hx,ht⟩)
      rw [EReal.toReal_coe] at hUeq hVeq
      have hvu := (hVlim.tendsto_at (show (x,t) ∈ continuation e.domain e.bottom from ⟨hx,ht⟩)).sub
        (hUlim.tendsto_at (show (x,t) ∈ continuation e.domain e.bottom from ⟨hx,ht⟩))
      let y : continuation e.domain e.bottom := ⟨(x,t),hx,ht⟩
      change U (x,t) = (balayage p A e.domain e.bottom ψ y).toReal at hUeq
      change V (x,t) =
        (balayage p A e.domain e.bottom (maxReferenceObstacle ψ φ) y).toReal at hVeq
      have hgx : g x =
          (balayage p A e.domain e.bottom (maxReferenceObstacle ψ φ) y).toReal -
            (balayage p A e.domain e.bottom ψ y).toReal := dif_pos hx
      rw [hgx, ← hUeq, ← hVeq]
      exact hvu
    refine ⟨fun x hx => ?_, ?_⟩
    · have hlimx := hlim x hx
      rw [show g x = diff e ψ φ ⟨(x,t),hx,ht⟩ by exact dif_pos hx] at hlimx
      exact ⟨le_of_tendsto_of_tendsto' tendsto_const_nhds hlimx (fun k => ((hdata k).1 x hx).1),
        fun htt => le_of_tendsto_of_tendsto' hlimx tendsto_const_nhds
          (fun k => ((hdata k).1 x hx).2 htt)⟩
    · have hcap₀ := (parabolicCapacityFormula hn p hp ν Λ ν₁ A e).1.1
      exact removal_fatou hcap₀ (fun j => (hdata (Internal.positiveIndexIso j)).2.1)
        (fun j => (ae_restrict_mem e.domain.isOpen.measurableSet).mono fun x hx =>
          ((hdata (Internal.positiveIndexIso j)).1 x hx).1)
        ((ae_restrict_mem e.domain.isOpen.measurableSet).mono fun x hx =>
          (hlim x hx).comp Internal.positiveIndexIso.tendsto_atTop)
        (fun j => (hdata (Internal.positiveIndexIso j)).2.2)
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro y
    exact ((hfinite d ψ φ hcψ hcφ hψ hφ hsφ hstop y.val.2 y.property.2).1
      y.val.1 y.property.1).1
  · intro y hy
    obtain ⟨h₀, hle⟩ := (hfinite d ψ φ hcψ hcφ hψ hφ hsφ hstop y.val.2 y.property.2).1
      y.val.1 y.property.1
    exact ⟨h₀, hle hy⟩
  · exact Eventually.of_forall fun t ht => (hfinite d ψ φ hcψ hcφ hψ hφ hsφ hstop t ht).2
  · intro m hm
    let χ := maxReferenceObstacle ψ φ
    let whole (ω : ObstacleDatum d.domain d.bottom) (y : {y : Space n × ℝ // d.bottom < y.2}) :=
      (wholeSpaceBalayage p A d.bottom ω.function ω.nonneg ω.bounded ω.compactSupport
        (fun _ hy => (ω.support_subset hy).2) y).toReal
    let δ (y : {y : Space n × ℝ // d.bottom < y.2}) := whole χ y - whole ψ y
    have hcχ : Continuous χ.function := hcψ.max hcφ
    have hhχ (y) : χ.function y ≤ d.height := max_le (hψ y) (hφ y)
    obtain ⟨r₀, hr₀⟩ := (ψ.compactSupport.union φ.compactSupport).bddAbove_image
      (Analysis.continuous_spatialLength.comp continuous_fst).continuousOn
    let r := max 0 r₀ + 1
    have hr : 0 < r := (le_max_left 0 r₀).trans_lt (lt_add_one _)
    have hrad {y : Space n × ℝ} (hy : y ∈ tsupport ψ.function ∪ tsupport φ.function) :
        y.1 ∈ euclideanBall r :=
      (hr₀ ⟨y, hy, rfl⟩).trans_lt ((le_max_right 0 r₀).trans_lt (lt_add_one _))
    have hfitψ : tsupport ψ.function ⊆ euclideanBall r ×ˢ Ioi d.bottom :=
      fun _ hy => ⟨hrad (Or.inl hy), (ψ.support_subset hy).2⟩
    have hfitφ : tsupport φ.function ⊆ euclideanBall r ×ˢ Ioi d.bottom :=
      fun _ hy => ⟨hrad (Or.inr hy), (φ.support_subset hy).2⟩
    have hfitχ : tsupport χ.function ⊆ euclideanBall r ×ˢ Ioi d.bottom :=
      removal_max_support.trans (union_subset hfitψ hfitφ)
    have hwholeAt (t : ℝ) (ht : d.bottom < t) :
        (∀ x, 0 ≤ δ ⟨(x,t),ht⟩ ∧ (tstar < t → δ ⟨(x,t),ht⟩ ≤ wait d.height m t)) ∧
        Integrable (fun x => δ ⟨(x,t),ht⟩) ∧ (∫ x, δ ⟨(x,t),ht⟩) ≤ m := by
      -- Choose a cofinal sequence entirely in the stabilized capacity range.
      have hselect (j : ℕ) :
          ∃ (R : ℝ) (hR : 0 < R), (r < R ∧ (j : ℝ) < R) ∧
            ∃ (S : ℝ) (hS : d.bottom < S)
              (hK : d.compactSet ⊆ cylinder ⟨ReferenceDomain.ofBall R hR, d.bottom, S, hS⟩),
              IsRealCapacity p A
                ⟨⟨ReferenceDomain.ofBall R hR, d.bottom, S, hS⟩,
                  d.height, d.compactSet, d.height_pos, d.isCompact, hK⟩ m := by
        obtain ⟨R, ⟨e, heD, heB, heK, heH, heM⟩, hRc, hRj⟩ :=
          (hm.and ((eventually_gt_atTop r).and (eventually_gt_atTop (j : ℝ)))).exists
        have hR : 0 < R := hr.trans hRc
        have hD : e.domain = ReferenceDomain.ofBall R hR := removal_domain_eq heD
        rcases e with ⟨⟨D, b, S, hbS⟩, a, K, ha, hK, hsub⟩
        change D = ReferenceDomain.ofBall R hR at hD
        change b = d.bottom at heB
        change K = d.compactSet at heK
        change a = d.height at heH
        subst D b K a
        exact ⟨R, hR, ⟨hRc, hRj⟩, S, hbS, hsub, heM⟩
      choose R hR hlarge S hS hK hmass using hselect
      let e (j : ℕ) : CapacityDatum n :=
        ⟨⟨ReferenceDomain.ofBall (R j) (hR j), d.bottom, S j, hS j⟩,
          d.height, d.compactSet, d.height_pos, d.isCompact, hK j⟩
      have hcap (j : ℕ) : cap (e j) = m :=
        (hmass j).mass_eq (parabolicCapacityFormula hn p hp ν Λ ν₁ A (e j)).1 |>.symm
      let lift (j : ℕ) (ω : ObstacleDatum d.domain d.bottom)
          (hω : tsupport ω.function ⊆ euclideanBall r ×ˢ Ioi d.bottom) :
          ObstacleDatum (e j).domain (e j).bottom :=
        ⟨ω.function, ω.nonneg, ω.bounded, ω.compactSupport, fun _ hy =>
          ⟨(hω hy).1.trans (hlarge j).1, (hω hy).2⟩⟩
      have hradii (s : ℝ) : ∀ᶠ j in atTop, s < R j := by
        obtain ⟨j₀, hj₀⟩ := exists_nat_gt s
        exact (eventually_ge_atTop j₀).mono fun j hj =>
          (hj₀.trans_le (Nat.cast_le.mpr hj)).trans (hlarge j).2
      have hvalue (ω : ObstacleDatum d.domain d.bottom) (hhω : ∀ y, ω.function y ≤ d.height)
          (hω : tsupport ω.function ⊆ euclideanBall r ×ˢ Ioi d.bottom) (x : Space n) :
          Tendsto (fun j => if hx : x ∈ (e j).domain.carrier then
            (balayage p A (e j).domain (e j).bottom (lift j ω hω) ⟨(x,t),hx,ht⟩).toReal else 0)
            atTop (𝓝 (whole ω ⟨(x,t),ht⟩)) := by
        let I := {L : {L : ℝ // 0 < L} //
          tsupport ω.function ⊆ continuation (ReferenceDomain.ofBall L.val L.property) d.bottom ∧
            (x,t) ∈ continuation (ReferenceDomain.ofBall L.val L.property) d.bottom}
        let val (L : I) := balayage p A (ReferenceDomain.ofBall L.val.val L.val.property) d.bottom
          ⟨ω.function, ω.nonneg, ω.bounded, ω.compactSupport, L.property.1⟩ ⟨(x,t),L.property.2⟩
        let L (j : ℕ) (hx : x ∈ (e j).domain.carrier) : I :=
          ⟨⟨R j, hR j⟩, (lift j ω hω).support_subset, ⟨hx,ht⟩⟩
        have hle (L₁ L₂ : I) (hL : L₁.val.val ≤ L₂.val.val) : val L₁ ≤ val L₂ :=
          removal_balayage_mono_reference p A
            (D := ReferenceDomain.ofBall L₁.val.val L₁.val.property)
            (E := ReferenceDomain.ofBall L₂.val.val L₂.val.property)
            (fun y hy => (show spatialLength y < L₁.val.val from hy).trans_le hL) _ _ rfl _
        have hxcover : ∀ᶠ j in atTop, x ∈ (e j).domain.carrier := hradii (spatialLength x)
        have hvalBound (i : I) : val i ≤ (d.height : EReal) := by
          let D := ReferenceDomain.ofBall (n := n) i.val.val i.val.property
          let U := continuation D d.bottom
          let w : Internal.pointwiseMajorants p A U ω.function :=
            ⟨fun _ => (d.height : EReal),
              (Internal.realConstants hn p hp ν Λ ν₁ A U (isOpen_continuation D d.bottom)
                d.height).2.1.2,
              fun y _ => ⟨EReal.coe_nonneg.mpr d.height_pos.le, EReal.coe_le_coe_iff.mpr (hhω y)⟩⟩
          exact ((lowerRegularization_is_lsc_envelope U (isOpen_continuation D d.bottom)
            (Internal.pointwiseReduction p A U ω.function)).2.1 (x,t) i.property.2).trans
              (iInf_le (fun v : Internal.pointwiseMajorants p A U ω.function => v.val (x,t)) w)
        have hsupBound : (⨆ i, val i) < ⊤ := (iSup_le hvalBound).trans_lt (EReal.coe_lt_top _)
        have hsupNonneg : (⊥ : EReal) < ⨆ i, val i := by
          obtain ⟨j, hx⟩ := hxcover.exists
          exact (EReal.bot_lt_coe (0 : ℝ)).trans_le
            ((balayage_nonneg p A _ _ : 0 ≤ val (L j hx)).trans (le_iSup val (L j hx)))
        have hlimE : Tendsto (fun j => if hx : x ∈ (e j).domain.carrier then val (L j hx) else 0)
            atTop (𝓝 (⨆ i, val i)) := by
          apply tendsto_order.2
          constructor
          · intro a ha
            obtain ⟨i, hi⟩ := lt_iSup_iff.mp ha
            filter_upwards [hxcover, hradii i.val.val] with j hx hj
            rw [dif_pos hx]
            exact hi.trans_le (hle i (L j hx) hj.le)
          · intro a ha
            filter_upwards [hxcover] with j hx
            rw [dif_pos hx]
            exact (le_iSup val (L j hx)).trans_lt ha
        refine ((EReal.tendsto_toReal hsupBound.ne hsupNonneg.ne').comp hlimE).congr' ?_
        filter_upwards [hxcover] with j hx
        simp only [Function.comp_apply, dif_pos hx]
        rfl
      let ψj (j) := lift j ψ hfitψ
      let φj (j) := lift j φ hfitφ
      let F (j : ℕ) (x : Space n) :=
        if hx : x ∈ (e j).domain.carrier then diff (e j) (ψj j) (φj j) ⟨(x,t),hx,ht⟩ else 0
      have hF (j) := hfinite (e j) (ψj j) (φj j) hcψ hcφ hψ hφ hsφ hstop t ht
      have hcover (x : Space n) : ∀ᶠ j in atTop, x ∈ (e j).domain.carrier :=
        hradii (spatialLength x)
      have hlim (x : Space n) : Tendsto (fun j => F j x) atTop (𝓝 (δ ⟨(x,t),ht⟩)) := by
        refine ((hvalue χ hhχ hfitχ x).sub (hvalue ψ hψ hfitψ x)).congr' ?_
        filter_upwards [hcover x] with j hx
        simp only [F, dif_pos hx, diff]
        rfl
      refine ⟨fun x => ?_, ?_⟩
      · refine ⟨ge_of_tendsto (hlim x) ?_, fun htt => le_of_tendsto (hlim x) ?_⟩
        · filter_upwards [hcover x] with j hx
          simpa only [F, dif_pos hx] using ((hF j).1 x hx).1
        · filter_upwards [hcover x] with j hx
          simpa only [F, dif_pos hx, hcap j] using ((hF j).1 x hx).2 htt
      · have hind (j : ℕ) : (e j).domain.carrier.indicator (F j) = F j := by
          funext x
          by_cases hx : x ∈ (e j).domain.carrier
          · exact indicator_of_mem hx _
          · rw [indicator_of_notMem hx]
            simp only [F, dif_neg hx]
        have hmeas (j : ℕ) : MeasurableSet (e j).domain.carrier := (e j).domain.isOpen.measurableSet
        have hI (j : ℕ) : Integrable (F j) := by
          rw [← hind j, integrable_indicator_iff (hmeas j)]
          exact (hF j).2.1
        have hM (j : ℕ) : (∫ x, F j x) ≤ m := by
          calc
            (∫ x, F j x) = ∫ x in (e j).domain.carrier, F j x :=
              (congrArg (fun f : Space n → ℝ => ∫ x, f x) (hind j).symm).trans
                (integral_indicator (hmeas j))
            _ ≤ cap (e j) := (hF j).2.2
            _ = m := hcap j
        have hF₀ (j : ℕ) : 0 ≤ᵐ[volume] F j := Eventually.of_forall fun x => by
          change 0 ≤ F j x
          by_cases hx : x ∈ (e j).domain.carrier
          · simpa only [F, dif_pos hx] using ((hF j).1 x hx).1
          · simp only [F, dif_neg hx, le_rfl]
        exact removal_fatou (hmass 0).1 hI hF₀ (Eventually.of_forall hlim) hM
    refine ⟨fun y => ((hwholeAt y.val.2 y.property).1 y.val.1).1, ?_,
      Eventually.of_forall fun t ht => (hwholeAt t ht).2⟩
    intro y hy
    exact ⟨((hwholeAt y.val.2 y.property).1 y.val.1).1,
      ((hwholeAt y.val.2 y.property).1 y.val.1).2 hy⟩

private theorem removal_outer_limit (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (d : CapacityDatum n)
    (ψ : ℕ → ObstacleDatum d.domain d.bottom) (N : ℕ → Set (Space n × ℝ))
    (hψ : Internal.IsOuterObstacleFamily d ψ N) (hc : ∀ j, Continuous (ψ j).function) :
    ∃ u : Space n × ℝ → ℝ,
      (∀ y : continuation d.domain d.bottom,
        u y.val = compactPotential hn p hp ν Λ ν₁ A d y ∧ u y.val ∈ Icc 0 d.height) ∧
      Coefficient.IsSuperparabolic p A (continuation d.domain d.bottom) (fun y => (u y : EReal)) ∧
      ∀ᵐ y ∂volume.restrict (continuation d.domain d.bottom),
        ∀ hy : y ∈ continuation d.domain d.bottom,
          Tendsto (fun j => (balayage p A d.domain d.bottom (ψ j) ⟨y,hy⟩).toReal)
            atTop (𝓝 (u y)) := by
  let P (j : ℕ) := Classical.choice (Internal.exists_capacityObstacleApproximation hn p hp ν Λ ν₁ A
    d.toReferenceCylinder d.height d.height_pos (ψ j) (hc j)
    (fun z => ((hψ.2.2.1 j).2.2.2.2 z).1)
    ((hψ.2.2.1 j).2.2.2.1.trans (hψ.2.2.1 j).2.2.1))
  obtain ⟨w, _, hw, _, hlim, _⟩ := Internal.outerObstacleConvergence hn p hp ν Λ ν₁ A
    d ψ N hψ hc (fun j => (P j).potential) (fun j => (P j).source)
    (fun j => ⟨(P j).identifies, (P j).riesz⟩)
  obtain ⟨u, hu, hsuper⟩ := Internal.boundedBalayageRealComparison hn p hp ν Λ ν₁ A
    d.domain d.bottom (compactObstacle d) d.height d.height_pos.le
    (indicator_le_self' (fun _ _ => d.height_pos.le))
  have hchosen := (compactPotential_characterization hn p hp ν Λ ν₁ A d _).mpr rfl
  refine ⟨u, fun y => ⟨EReal.coe_injective ((hu y).1.trans (hchosen y).1.symm), (hu y).2⟩,
    hsuper, hlim.mono fun y hy hyU => ?_⟩
  let z : continuation d.domain d.bottom := ⟨y,hyU⟩
  have heq : w y = u y := EReal.coe_injective ((hw z).trans (hu z).1.symm)
  rw [← heq]
  exact hy.congr fun j => by
    have hj := congrArg EReal.toReal ((P j).identifies z)
    exact (EReal.toReal_coe _).symm.trans hj

private def removalCompactDatum (d : CapacityDatum n) (K : Set (Space n × ℝ))
    (hK : IsCompact K) (hKQ : K ⊆ cylinder d.toReferenceCylinder) : CapacityDatum n :=
  ⟨d.toReferenceCylinder, d.height, K, d.height_pos, hK, hKQ⟩

private abbrev removalPotential (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (d : CapacityDatum n)
    (K : Set (Space n × ℝ)) (hK : IsCompact K) (hKQ : K ⊆ cylinder d.toReferenceCylinder) :=
  compactPotential hn p hp ν Λ ν₁ A (removalCompactDatum d K hK hKQ)

private abbrev removalWait (n : ℕ) (p : Exponent) (C a m s t : ℝ) : ℝ :=
  min a (C * m ^ (p.val / ((n : ℝ) * (p.val - 2) + p.val)) *
    (t - s) ^ (-(n : ℝ) / ((n : ℝ) * (p.val - 2) + p.val)))

private theorem removal_compact_finite (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (hp₂ : 2 < p.val) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : StructureOperator n)
      [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
      (d : CapacityDatum n) (E : Set (Space n × ℝ)) (hE : IsCompact E)
      (hEQ : E ⊆ cylinder d.toReferenceCylinder) (tstar : ℝ)
      (hstop : d.compactSet ⊆ {y | y.2 ≤ tstar}),
      let cap := parabolicCapacity hn p hp ν Λ ν₁ A d
      let δ := fun y : continuation d.domain d.bottom =>
        removalPotential hn p hp ν Λ ν₁ A d (E ∪ d.compactSet) (hE.union d.isCompact)
          (union_subset hEQ d.subset) y - removalPotential hn p hp ν Λ ν₁ A d E hE hEQ y
      (∀ y, 0 ≤ δ y) ∧
      (∀ y, tstar < y.val.2 → δ y ≤ removalWait n p C d.height cap tstar y.val.2) ∧
      (∀ᵐ t ∂volume.restrict (Ioi d.bottom), ∀ ht : d.bottom < t,
        let f := fun x => if hx : x ∈ d.domain.carrier then δ ⟨(x,t),hx,ht⟩ else 0
        IntegrableOn f d.domain.carrier ∧ (∫ x in d.domain.carrier, f x) ≤ cap) := by
  obtain ⟨C, hC, hcontinuous⟩ := removalContinuousTransfer hn p hp hp₂ ν Λ ν₁
  refine ⟨C, hC, ?_⟩
  intro A hA d E hE hEQ tstar hstop
  let e := removalCompactDatum d E hE hEQ
  let eu := removalCompactDatum d (E ∪ d.compactSet) (hE.union d.isCompact) (union_subset hEQ d.subset)
  let U := continuation d.domain d.bottom
  have hU : IsOpen U := isOpen_continuation _ _
  let cap := parabolicCapacity hn p hp ν Λ ν₁ A
  obtain ⟨ψ, N, hψ, hsψ, _⟩ := Internal.generalOuterObstacles e
  obtain ⟨φ, K, hφ, hsφ, hKn⟩ := Internal.generalOuterObstacles d
  let χ (j : ℕ) := maxReferenceObstacle (ψ j) (φ j)
  let L (j : ℕ) := N j ∪ K j
  have hL : (⋂ j, L j) = eu.compactSet := by
    change (⋂ j, L j) = E ∪ d.compactSet
    have hNe : (⋂ j, N j) = E := hψ.2.1
    rw [← hNe, ← hφ.2.1]
    ext y
    simp only [mem_iInter, mem_union, L]
    constructor
    · intro hy
      by_contra h
      push Not at h
      obtain ⟨i, hi⟩ := h.1
      obtain ⟨j, hj⟩ := h.2
      exact (hy (max i j)).elim (fun h => hi (hψ.1 (le_max_left i j) h))
        (fun h => hj (hφ.1 (le_max_right i j) h))
    · rintro (h | h) j
      · exact Or.inl (h j)
      · exact Or.inr (h j)
  have hcψ (j : ℕ) : Continuous (ψ j).function := (hsψ j).1.continuous
  have hcφ (j : ℕ) : Continuous (φ j).function := (hsφ j).1.continuous
  have hhψ (j : ℕ) (z : Space n × ℝ) : (ψ j).function z ≤ d.height :=
    ((hψ.2.2.1 j).2.2.2.2 z).1
  have hhφ (j : ℕ) (z : Space n × ℝ) : (φ j).function z ≤ d.height :=
    ((hφ.2.2.1 j).2.2.2.2 z).1
  have hχ : Internal.IsOuterObstacleFamily eu χ L := by
    refine ⟨fun i j hij => union_subset_union (hψ.1 hij) (hφ.1 hij), hL, ?_, ?_⟩
    · intro j
      obtain ⟨hNj, hENj, hNQ, hψN, hψb⟩ := hψ.2.2.1 j
      obtain ⟨hKj, hCKj, hKQ, hφK, hφb⟩ := hφ.2.2.1 j
      refine ⟨hNj.union hKj,
        union_subset (hENj.trans (interior_mono subset_union_left))
          (hCKj.trans (interior_mono subset_union_right)),
        union_subset hNQ hKQ, removal_max_support.trans (union_subset_union hψN hφK), ?_⟩
      intro z
      refine ⟨max_le (hhψ j z) (hhφ j z), ?_⟩
      rintro (hz | hz)
      · exact (max_eq_left ((hψb z).2 hz ▸ hhφ j z)).trans ((hψb z).2 hz)
      · exact (max_eq_right ((hφb z).2 hz ▸ hhψ j z)).trans ((hφb z).2 hz)
    · intro z i j hij
      exact max_le_max (hψ.2.2.2 z hij) (hφ.2.2.2 z hij)
  obtain ⟨u, hu, hus, hulim⟩ := removal_outer_limit hn p hp ν Λ ν₁ A e ψ N hψ hcψ
  obtain ⟨v, hv, hvs, hvlim⟩ := removal_outer_limit hn p hp ν Λ ν₁ A eu χ L hχ
    (fun j => (hcψ j).max (hcφ j))
  let diff (j : ℕ) (y : U) :=
    (balayage p A d.domain d.bottom (χ j) y).toReal -
      (balayage p A d.domain d.bottom (ψ j) y).toReal
  have hlim : ∀ᵐ z ∂volume.restrict U, ∀ hz : z ∈ U,
      Tendsto (fun j => diff j ⟨z,hz⟩) atTop (𝓝 (v z - u z)) := by
    filter_upwards [hulim, hvlim] with z hzu hzv hz
    exact (hzv hz).sub (hzu hz)
  let dK (j : ℕ) := removalCompactDatum d (K j) (hφ.2.2.1 j).1 (hφ.2.2.1 j).2.2.1
  have hcaplim : Tendsto (fun j => cap (dK j)) atTop (𝓝 (cap d)) :=
    (Internal.decreasingCompactCapacity hn p hp ν Λ ν₁ A dK d
      (fun _ => ⟨rfl,rfl⟩) hφ.1 hφ.2.1.symm).2
  have hpre (j : ℕ) (s : ℝ) (hs : K j ⊆ {z | z.2 ≤ s}) :=
    (hcontinuous A (dK j) (ψ j) (φ j) (hcψ j) (hcφ j) (hhψ j) (hhφ j)
      (hφ.2.2.1 j).2.2.2.1 s hs).1
  have htop (j : ℕ) : K j ⊆ {z | z.2 ≤ d.top} := fun z hz =>
    ((hφ.2.2.1 j).2.2.1 hz).2.2.le
  have horder (y : U) : 0 ≤
      removalPotential hn p hp ν Λ ν₁ A d (E ∪ d.compactSet) (hE.union d.isCompact)
        (union_subset hEQ d.subset) y - removalPotential hn p hp ν Λ ν₁ A d E hE hEQ y := by
    apply sub_nonneg.mpr
    apply EReal.coe_le_coe_iff.mp
    change (compactPotential hn p hp ν Λ ν₁ A e y : EReal) ≤
      (compactPotential hn p hp ν Λ ν₁ A eu y : EReal)
    have he := ((compactPotential_characterization hn p hp ν Λ ν₁ A e _).mpr rfl y).1
    have heu := ((compactPotential_characterization hn p hp ν Λ ν₁ A eu _).mpr rfl y).1
    rw [he, heu]
    apply balayage_mono _ y
    intro z _
    change E.indicator (fun _ => d.height) z ≤ (E ∪ d.compactSet).indicator (fun _ => d.height) z
    exact indicator_le_indicator_of_subset subset_union_left (fun _ => d.height_pos.le) z
  refine ⟨horder, ?_, ?_⟩
  · have hlambda : 0 < (n : ℝ) * (p.val - 2) + p.val :=
      add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg _) (sub_pos.mpr hp₂).le) p.pos
    have hα : 0 ≤ p.val / ((n : ℝ) * (p.val - 2) + p.val) := (div_pos p.pos hlambda).le
    have hafter (s : ℝ) (hs : tstar < s) :
        ∀ z ∈ U, s < z.2 → v z - u z ≤ removalWait n p C d.height (cap d) s z.2 := by
      let O := d.domain.carrier ×ˢ Ioi (max d.bottom s)
      have hO : IsOpen O := d.domain.isOpen.prod isOpen_Ioi
      have hOU : O ⊆ U := prod_mono subset_rfl (Ioi_subset_Ioi (le_max_left _ _))
      -- The same outer neighborhoods used for the capacity limit eventually end before s.
      have hns : ∀ᶠ j in atTop, K j ⊆ {z | z.2 < s} :=
        hKn _ (isOpen_Iio.preimage continuous_snd) (fun z hz => (hstop hz).trans_lt hs)
      have hAE : ∀ᵐ z ∂volume.restrict O,
          v z - u z ≤ removalWait n p C d.height (cap d) s z.2 := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hOU hlim,
          ae_restrict_mem hO.measurableSet] with z hz hzO
        have hsz : s < z.2 := (le_max_right _ _).trans_lt hzO.2
        have hm := (Real.continuousAt_rpow_const _ _ (Or.inr hα)).tendsto.comp hcaplim
        have hB : Tendsto (fun j => removalWait n p C d.height (cap (dK j)) s z.2)
            atTop (𝓝 (removalWait n p C d.height (cap d) s z.2)) :=
          (tendsto_const_nhds (x := d.height)).min ((hm.const_mul C).mul tendsto_const_nhds)
        refine le_of_tendsto_of_tendsto (hz (hOU hzO)) hB ?_
        filter_upwards [hns] with j hj
        have hjs : K j ⊆ {y | y.2 ≤ s} := fun y hy => (show y.2 < s from hj hy).le
        exact ((hpre j s hjs).2.1 ⟨z,hOU hzO⟩ hsz).2
      have hb (w : Space n × ℝ → ℝ) (hw : ∀ z : U, w z.val ∈ Icc 0 d.height) :
          locallyBoundedValues O w :=
        Internal.capacity_locallyBounded (fun z hz => hw ⟨z,hOU hz⟩)
      have hpu := Internal.pastRepresentative hn p hp ν Λ ν₁ A O hO u
        (hb u fun z => (hu z).2) (hus.restrict hO hOU)
      have hpv := Internal.pastRepresentative hn p hp ν Λ ν₁ A O hO v
        (hb v fun z => (hv z).2) (hvs.restrict hO hOU)
      have hB (z : Space n × ℝ) (hz : z ∈ O) :
          ContinuousAt (removalWait n p C d.height (cap d) s) z.2 := by
        have hsz : s < z.2 := (le_max_right _ _).trans_lt hz.2
        have hsub : ContinuousAt (fun t : ℝ => t - s) z.2 :=
          continuousAt_id.sub continuousAt_const
        exact continuousAt_const.min (continuousAt_const.mul
          (hsub.rpow_const (Or.inl (sub_pos.mpr hsz).ne')))
      exact fun z hz hsz => pastRepresentativeTransfer O hO u v _ hAE hB
        (fun q => (hpu q).symm) (fun q => (hpv q).symm) z ⟨hz.1, max_lt hz.2 hsz⟩
    intro y hy
    change compactPotential hn p hp ν Λ ν₁ A eu y - compactPotential hn p hp ν Λ ν₁ A e y ≤ _
    rw [← (hu y).1, ← (hv y).1]
    let s (j : ℕ) := tstar + 1 / ((j : ℝ) + 1)
    have hs : Tendsto s atTop (𝓝 tstar) := by
      simpa only [add_zero] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add tstar
    have hb (j : ℕ) : tstar < s j := lt_add_of_pos_right _ (by positivity)
    have hsub : ContinuousAt (fun s : ℝ => y.val.2 - s) tstar :=
      continuousAt_const.sub continuousAt_id
    have hB : ContinuousAt (fun s => removalWait n p C d.height (cap d) s y.val.2) tstar :=
      continuousAt_const.min (continuousAt_const.mul
        (hsub.rpow_const (Or.inl (sub_pos.mpr hy).ne')))
    refine ge_of_tendsto (hB.tendsto.comp hs) ?_
    filter_upwards [hs.eventually_lt_const hy] with j hj
    exact hafter (s j) (hb j) y.val y.property hj
  · let μ : Measure (Space n) := volume.restrict d.domain.carrier
    let ρ : Measure ℝ := volume.restrict (Ioi d.bottom)
    have hprod : μ.prod ρ = volume.restrict U := by
      change (volume.restrict d.domain.carrier).prod (volume.restrict (Ioi d.bottom)) =
        volume.restrict (d.domain.carrier ×ˢ Ioi d.bottom)
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    have hslice : ∀ᵐ t ∂ρ, ∀ᵐ x ∂μ, ∀ hz : (x,t) ∈ U,
        Tendsto (fun j => diff j ⟨(x,t),hz⟩) atTop (𝓝 (v (x,t) - u (x,t))) := by
      rw [← hprod] at hlim
      exact Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hlim)
    filter_upwards [hslice, ae_all_iff.mpr (fun j => (hpre j d.top (htop j)).2.2)] with t htlim htall
    intro ht
    let f (j : ℕ) (x : Space n) := if hx : x ∈ d.domain.carrier then diff j ⟨(x,t),hx,ht⟩ else 0
    have hf₀ (j : ℕ) : 0 ≤ᵐ[μ] f j :=
      (ae_restrict_mem d.domain.isOpen.measurableSet).mono fun x hx => by
        change 0 ≤ f j x
        rw [show f j x = diff j ⟨(x,t),hx,ht⟩ by exact dif_pos hx]
        exact (hpre j d.top (htop j)).1 ⟨(x,t),hx,ht⟩
    refine removal_fatou_of_tendsto (f := f) (parabolicCapacityFormula hn p hp ν Λ ν₁ A d).1.1
      (fun j => (htall j ht).1) hf₀ ?_ (fun j => (htall j ht).2) hcaplim
    filter_upwards [htlim, ae_restrict_mem d.domain.isOpen.measurableSet] with x hx hxD
    let y : U := ⟨(x,t),hxD,ht⟩
    simp only [dif_pos hxD]
    change Tendsto (fun j => f j x) atTop
      (𝓝 (compactPotential hn p hp ν Λ ν₁ A eu y - compactPotential hn p hp ν Λ ν₁ A e y))
    rw [← (hu y).1, ← (hv y).1]
    exact (hx y.property).congr (fun _ => (dif_pos hxD).symm)

set_option linter.unusedVariables false in
/-- Pass the waiting and slice mass estimates to compact obstacles. -/
theorem _root_.PParabolic.Coefficient.Internal.removalCompactTransfer (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p) (hp₂ : 2 < p.val)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : StructureOperator n)
      [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
      (d : PParabolic.Coefficient.CapacityDatum n) (E : Set (Space n × ℝ))
      (hE : IsCompact E) (hEQ : E ⊆ cylinder d.toReferenceCylinder)
      (tstar : ℝ) (hstop : d.compactSet ⊆ {y | y.2 ≤ tstar}),
      (let δ := fun y : continuation d.domain d.bottom =>
          PParabolic.Coefficient.compactPotential hn p hp ν Λ ν₁ A
            (show PParabolic.Coefficient.CapacityDatum n from
              ⟨d.toReferenceCylinder,d.height,E ∪ d.compactSet,d.height_pos,hE.union d.isCompact,
                union_subset hEQ d.subset⟩) y -
          PParabolic.Coefficient.compactPotential hn p hp ν Λ ν₁ A
            (show PParabolic.Coefficient.CapacityDatum n from
              ⟨d.toReferenceCylinder, d.height, E, d.height_pos,hE,hEQ⟩) y;
        (∀ y : continuation d.domain d.bottom, tstar < y.val.2 →
          let δ := δ y; 0 ≤ δ ∧ δ ≤ min d.height
            (C * (PParabolic.Coefficient.parabolicCapacity hn p hp ν Λ ν₁ A d) ^
              (p.val / ((n : ℝ) * (p.val - 2) + p.val)) *
              (y.val.2 - tstar) ^ (-(n : ℝ) / ((n : ℝ) * (p.val - 2) + p.val)))) ∧
        (∀ᵐ t ∂volume.restrict (Ioi d.bottom), ∀ ht : d.bottom < t,
          (∫ x in d.domain.carrier, if hx : x ∈ d.domain.carrier then (δ) ⟨(x,t),hx,ht⟩ else 0) ≤
          PParabolic.Coefficient.parabolicCapacity hn p hp ν Λ ν₁ A d)) ∧
      (∀ (m : ℝ) (hm : IsWholeSpaceCompactCapacity p A d.bottom d.compactSet d.height m),
        let δ := fun y : {y : Space n × ℝ // d.bottom < y.2} =>
          (wholeSpaceCompactBalayage p A d.bottom (E ∪ d.compactSet) (hE.union d.isCompact)
            (fun z hz => ((union_subset hEQ d.subset) hz).2.1) d.height d.height_pos y).toReal -
          (wholeSpaceCompactBalayage p A d.bottom (E) (hE) (fun z hz => ((hEQ) hz).2.1)
            d.height d.height_pos y).toReal;
        (∀ y : {y : Space n × ℝ // d.bottom < y.2}, tstar < y.val.2 →
          0 ≤ δ y ∧ δ y ≤ min d.height
            (C * m ^ (p.val / ((n : ℝ) * (p.val - 2) + p.val)) *
              (y.val.2 - tstar) ^ (-(n : ℝ) / ((n : ℝ) * (p.val - 2) + p.val)))) ∧
        (∀ᵐ t ∂volume.restrict (Ioi d.bottom), ∀ ht : d.bottom < t,
          Integrable (fun x => δ ⟨(x,t),ht⟩) ∧ (∫ x, δ ⟨(x,t),ht⟩) ≤ m)) := by
  obtain ⟨C, hC, hfinite⟩ := removal_compact_finite hn p hp hp₂ ν Λ ν₁
  refine ⟨C, hC, ?_⟩
  intro A hA d E hE hEQ tstar hstop
  obtain ⟨h₀, hwait, hslices⟩ := hfinite A d E hE hEQ tstar hstop
  refine ⟨⟨fun y hy => ⟨h₀ y, hwait y hy⟩, hslices.mono fun t ht hbt => (ht hbt).2⟩, ?_⟩
  intro m hm
  let K := E ∪ d.compactSet
  have hK := hE.union d.isCompact
  obtain ⟨r₀, hr₀⟩ := hK.bddAbove_image
    (Analysis.continuous_spatialLength.comp continuous_fst).continuousOn
  let r := max 0 r₀ + 1
  have hr : 0 < r := (le_max_left 0 r₀).trans_lt (lt_add_one _)
  have hrad {z : Space n × ℝ} (hz : z ∈ K) : z.1 ∈ euclideanBall r :=
    (hr₀ ⟨z,hz,rfl⟩).trans_lt ((le_max_right 0 r₀).trans_lt (lt_add_one _))
  -- Use a cofinal sequence of centered balls in the stabilized mass range.
  have hselect (j : ℕ) :
      ∃ (R : ℝ) (hR : 0 < R), (r < R ∧ (j : ℝ) < R) ∧
        ∃ (S : ℝ) (hS : d.bottom < S)
          (hD : d.compactSet ⊆ cylinder ⟨ReferenceDomain.ofBall R hR, d.bottom, S, hS⟩),
          IsRealCapacity p A
            ⟨⟨ReferenceDomain.ofBall R hR, d.bottom, S, hS⟩,
              d.height, d.compactSet, d.height_pos, d.isCompact, hD⟩ m := by
    obtain ⟨R, ⟨q, hqD, hqB, hqK, hqH, hqM⟩, hRc, hRj⟩ :=
      (hm.and ((eventually_gt_atTop r).and (eventually_gt_atTop (j : ℝ)))).exists
    have hR : 0 < R := hr.trans hRc
    have hD : q.domain = ReferenceDomain.ofBall R hR := removal_domain_eq hqD
    rcases q with ⟨⟨D, b, S, hbS⟩, a, J, ha, hJ, hsub⟩
    change D = ReferenceDomain.ofBall R hR at hD
    change b = d.bottom at hqB
    change J = d.compactSet at hqK
    change a = d.height at hqH
    subst D b J a
    exact ⟨R, hR, ⟨hRc,hRj⟩, S, hbS, hsub, hqM⟩
  choose R hR hlarge S hS hD hmass using hselect
  let q (j : ℕ) : CapacityDatum n :=
    ⟨⟨ReferenceDomain.ofBall (R j) (hR j), d.bottom, S j, hS j⟩,
      d.height, d.compactSet, d.height_pos, d.isCompact, hD j⟩
  let Q (j : ℕ) : ReferenceCylinder n :=
    ⟨(q j).domain, d.bottom, max (S j) d.top, (hS j).trans_le (le_max_left _ _)⟩
  have hfit (j : ℕ) : K ⊆ cylinder (Q j) := by
    intro z hz
    have hzQ := (union_subset hEQ d.subset) hz
    exact ⟨(hrad hz).trans (hlarge j).1, hzQ.2.1, hzQ.2.2.trans_le (le_max_right _ _)⟩
  let e (j : ℕ) : CapacityDatum n :=
    ⟨Q j, d.height, d.compactSet, d.height_pos, d.isCompact, (subset_union_right.trans (hfit j))⟩
  let cap := parabolicCapacity hn p hp ν Λ ν₁ A
  have hcap (j : ℕ) : cap (e j) = m := by
    obtain ⟨he, heq⟩ := parabolicCapacityFormula hn p hp ν Λ ν₁ A (e j)
    obtain ⟨hq, hqeq⟩ := parabolicCapacityFormula hn p hp ν Λ ν₁ A (q j)
    have hsame : cap (e j) = cap (q j) :=
      (ENNReal.ofReal_eq_ofReal_iff he.1 hq.1).mp (heq.trans hqeq.symm)
    exact hsame.trans ((hmass j).mass_eq hq).symm
  have hradii (s : ℝ) : ∀ᶠ j in atTop, s < R j := by
    obtain ⟨j₀, hj₀⟩ := exists_nat_gt s
    exact (eventually_ge_atTop j₀).mono fun j hj =>
      (hj₀.trans_le (Nat.cast_le.mpr hj)).trans (hlarge j).2
  let hol (J : Set (Space n × ℝ)) (hJ : IsCompact J) (hJb : J ⊆ {z | d.bottom < z.2})
      (y : {y : Space n × ℝ // d.bottom < y.2}) :=
    (wholeSpaceCompactBalayage p A d.bottom J hJ hJb d.height d.height_pos y).toReal
  let hKb : K ⊆ {z | d.bottom < z.2} := fun z hz => ((union_subset hEQ d.subset) hz).2.1
  let hEb : E ⊆ {z | d.bottom < z.2} := fun z hz => (hEQ hz).2.1
  let δ (y : {y : Space n × ℝ // d.bottom < y.2}) := hol K hK hKb y - hol E hE hEb y
  let he (j : ℕ) : E ⊆ cylinder (e j).toReferenceCylinder := subset_union_left.trans (hfit j)
  let hjoint (j : ℕ) : K ⊆ cylinder (e j).toReferenceCylinder := hfit j
  have hvalue (J : Set (Space n × ℝ)) (hJ : IsCompact J) (hJb : J ⊆ {z | d.bottom < z.2})
      (hJQ : ∀ j, J ⊆ cylinder (e j).toReferenceCylinder) (x : Space n) (t : ℝ) (ht : d.bottom < t) :
      Tendsto (fun j => if hx : x ∈ (e j).domain.carrier then
        removalPotential hn p hp ν Λ ν₁ A (e j) J hJ (hJQ j) ⟨(x,t),hx,ht⟩ else 0)
        atTop (𝓝 (hol J hJ hJb ⟨(x,t),ht⟩)) := by
    let ψ := J.indicator (fun _ => d.height)
    let I := {L : {L : ℝ // 0 < L} //
      tsupport ψ ⊆ continuation (ReferenceDomain.ofBall L.val L.property) d.bottom ∧
        (x,t) ∈ continuation (ReferenceDomain.ofBall L.val L.property) d.bottom}
    let ob (i : I) : ObstacleDatum (ReferenceDomain.ofBall i.val.val i.val.property) d.bottom :=
      ⟨ψ, fun z => indicator_nonneg (fun _ _ => d.height_pos.le) z,
        ⟨d.height, by rintro _ ⟨z,rfl⟩; exact indicator_le_self' (fun _ _ => d.height_pos.le) z⟩,
        hJ.of_isClosed_subset isClosed_closure (closure_minimal support_indicator_subset hJ.isClosed),
        i.property.1⟩
    let val (i : I) := balayage p A _ _ (ob i) ⟨(x,t), i.property.2⟩
    let L (j : ℕ) (hx : x ∈ (e j).domain.carrier) : I :=
      ⟨⟨R j, hR j⟩, (compactObstacle (removalCompactDatum (e j) J hJ (hJQ j))).support_subset,
        ⟨hx,ht⟩⟩
    have hchosen (j : ℕ) (hx : x ∈ (e j).domain.carrier) :
        ((removalPotential hn p hp ν Λ ν₁ A (e j) J hJ (hJQ j) ⟨(x,t),hx,ht⟩ : ℝ) : EReal) =
          val (L j hx) ∧
        removalPotential hn p hp ν Λ ν₁ A (e j) J hJ (hJQ j) ⟨(x,t),hx,ht⟩ ∈ Icc 0 d.height :=
      ((compactPotential_characterization hn p hp ν Λ ν₁ A
        (removalCompactDatum (e j) J hJ (hJQ j)) _).mpr rfl) ⟨(x,t),hx,ht⟩
    have hle (i k : I) (hik : i.val.val ≤ k.val.val) : val i ≤ val k :=
      removal_balayage_mono_reference p A
        (D := ReferenceDomain.ofBall i.val.val i.val.property)
        (E := ReferenceDomain.ofBall k.val.val k.val.property)
        (fun y hy => (show spatialLength y < i.val.val from hy).trans_le hik) (ob i) (ob k) rfl _
    have hxcover : ∀ᶠ j in atTop, x ∈ (e j).domain.carrier := hradii (spatialLength x)
    have hsupBound : (⨆ i, val i) < ⊤ := by
      refine (iSup_le (fun i => ?_)).trans_lt (EReal.coe_lt_top d.height)
      obtain ⟨j, hx, hj⟩ := (hxcover.and (hradii i.val.val)).exists
      exact (hle i (L j hx) hj.le).trans (by
        rw [← (hchosen j hx).1]
        exact EReal.coe_le_coe_iff.mpr (hchosen j hx).2.2)
    have hsupNonneg : (⊥ : EReal) < ⨆ i, val i := by
      obtain ⟨j,hx⟩ := hxcover.exists
      exact (EReal.bot_lt_coe (0 : ℝ)).trans_le
        ((balayage_nonneg p A _ _ : 0 ≤ val (L j hx)).trans (le_iSup val (L j hx)))
    have hlimE : Tendsto (fun j => if hx : x ∈ (e j).domain.carrier then val (L j hx) else 0)
        atTop (𝓝 (⨆ i, val i)) := by
      apply tendsto_order.2
      constructor
      · intro a ha
        obtain ⟨i, hi⟩ := lt_iSup_iff.mp ha
        filter_upwards [hxcover, hradii i.val.val] with j hx hj
        rw [dif_pos hx]
        exact hi.trans_le (hle i (L j hx) hj.le)
      · intro a ha
        filter_upwards [hxcover] with j hx
        rw [dif_pos hx]
        exact (le_iSup val (L j hx)).trans_lt ha
    refine ((EReal.tendsto_toReal hsupBound.ne hsupNonneg.ne').comp hlimE).congr' ?_
    filter_upwards [hxcover] with j hx
    simp only [Function.comp_apply, dif_pos hx, ← (hchosen j hx).1, EReal.toReal_coe]
  let diff (j : ℕ) (y : continuation (e j).domain (e j).bottom) :=
    removalPotential hn p hp ν Λ ν₁ A (e j) K hK (hjoint j) y -
      removalPotential hn p hp ν Λ ν₁ A (e j) E hE (he j) y
  let F (j : ℕ) (t : ℝ) (ht : d.bottom < t) (x : Space n) :=
    if hx : x ∈ (e j).domain.carrier then diff j ⟨(x,t),hx,ht⟩ else 0
  have hlocal (j : ℕ) := hfinite A (e j) E hE (he j) tstar hstop
  have hlim (x : Space n) (t : ℝ) (ht : d.bottom < t) :
      Tendsto (fun j => F j t ht x) atTop (𝓝 (δ ⟨(x,t),ht⟩)) := by
    refine ((hvalue K hK hKb hjoint x t ht).sub (hvalue E hE hEb he x t ht)).congr' ?_
    filter_upwards [hradii (spatialLength x)] with j hj
    have hx : x ∈ (e j).domain.carrier := hj
    simp only [F, dif_pos hx, diff]
    rfl
  refine ⟨?_, ?_⟩
  · intro y hy
    refine ⟨ge_of_tendsto (hlim y.val.1 y.val.2 y.property) ?_,
      le_of_tendsto (hlim y.val.1 y.val.2 y.property) ?_⟩
    · filter_upwards [hradii (spatialLength y.val.1)] with j hj
      have hx : y.val.1 ∈ (e j).domain.carrier := hj
      simpa only [F, dif_pos hx] using (hlocal j).1 ⟨y.val,hx,y.property⟩
    · filter_upwards [hradii (spatialLength y.val.1)] with j hj
      have hx : y.val.1 ∈ (e j).domain.carrier := hj
      have h := (hlocal j).2.1 ⟨y.val,hx,y.property⟩ hy
      change diff j ⟨y.val,hx,y.property⟩ ≤ removalWait n p C d.height (cap (e j)) tstar y.val.2 at h
      rw [hcap j] at h
      simpa only [F, dif_pos hx] using h
  · filter_upwards [ae_all_iff.mpr (fun j => (hlocal j).2.2)] with t hall
    intro ht
    have hind (j : ℕ) : (e j).domain.carrier.indicator (F j t ht) = F j t ht := by
      funext x
      by_cases hx : x ∈ (e j).domain.carrier
      · exact indicator_of_mem hx _
      · rw [indicator_of_notMem hx]
        simp only [F, dif_neg hx]
    have hmeas (j : ℕ) : MeasurableSet (e j).domain.carrier := (e j).domain.isOpen.measurableSet
    have hI (j : ℕ) : Integrable (F j t ht) := by
      rw [← hind j, integrable_indicator_iff (hmeas j)]
      exact (hall j ht).1
    have hM (j : ℕ) : (∫ x, F j t ht x) ≤ m := by
      calc
        (∫ x, F j t ht x) = ∫ x in (e j).domain.carrier, F j t ht x :=
          (congrArg (fun f : Space n → ℝ => ∫ x, f x) (hind j).symm).trans
            (integral_indicator (hmeas j))
        _ ≤ cap (e j) := (hall j ht).2
        _ = m := hcap j
    have hF₀ (j : ℕ) : 0 ≤ᵐ[volume] F j t ht := Eventually.of_forall fun x => by
      change 0 ≤ F j t ht x
      by_cases hx : x ∈ (e j).domain.carrier
      · simpa only [F, dif_pos hx] using (hlocal j).1 ⟨(x,t),hx,ht⟩
      · simp only [F, dif_neg hx, le_rfl]
    exact removal_fatou (hmass 0).1 hI hF₀ (Eventually.of_forall fun x => hlim x t ht) hM

private theorem removal_enlarge_constant {C C' height δ a b : ℝ} (hC : 0 < C) (hCC' : C ≤ C')
    (hδ : 0 ≤ δ ∧ δ ≤ min height (C * a * b)) :
    0 ≤ δ ∧ δ ≤ min height (C' * a * b) := by
  have hbound : δ ≤ C * a * b := hδ.2.trans (min_le_right _ _)
  have hab : 0 ≤ a * b := nonneg_of_mul_nonneg_right
    (by rw [← mul_assoc]; exact hδ.1.trans hbound) hC
  refine ⟨hδ.1, hδ.2.trans (min_le_min le_rfl ?_)⟩
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hCC' hab

set_option linter.unusedVariables false in
/-- The change in an obstacle potential obeys the same waiting and mass bounds for compact
and continuous obstacles, in finite references and in the whole space. -/
theorem _root_.PParabolic.Coefficient.Internal.removal (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p) (hp₂ : 2 < p.val)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : StructureOperator n)
      [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A],
      (∀ (d : PParabolic.Coefficient.CapacityDatum n) (E : Set (Space n × ℝ))
        (hE : IsCompact E) (hEQ : E ⊆ cylinder d.toReferenceCylinder)
        (tstar : ℝ) (hstop : d.compactSet ⊆ {y | y.2 ≤ tstar}),
        (let δ := fun y : continuation d.domain d.bottom =>
          PParabolic.Coefficient.compactPotential hn p hp ν Λ ν₁ A
            (show PParabolic.Coefficient.CapacityDatum n from
              ⟨d.toReferenceCylinder,d.height,E ∪ d.compactSet,d.height_pos,hE.union d.isCompact,
                union_subset hEQ d.subset⟩) y -
          PParabolic.Coefficient.compactPotential hn p hp ν Λ ν₁ A
            (show PParabolic.Coefficient.CapacityDatum n from
              ⟨d.toReferenceCylinder, d.height, E, d.height_pos,hE,hEQ⟩) y;
          (∀ y : continuation d.domain d.bottom, tstar < y.val.2 →
            let δ := δ y; 0 ≤ δ ∧ δ ≤ min d.height
              (C * (PParabolic.Coefficient.parabolicCapacity hn p hp ν Λ ν₁ A d) ^
                (p.val / ((n : ℝ) * (p.val - 2) + p.val)) *
                (y.val.2 - tstar) ^ (-(n : ℝ) / ((n : ℝ) * (p.val - 2) + p.val)))) ∧
          (∀ᵐ t ∂volume.restrict (Ioi d.bottom), ∀ ht : d.bottom < t,
            (∫ x in d.domain.carrier, if hx : x ∈ d.domain.carrier then (δ) ⟨(x,t),hx,ht⟩ else 0) ≤
            PParabolic.Coefficient.parabolicCapacity hn p hp ν Λ ν₁ A d)) ∧
        (∀ (m : ℝ) (hm : IsWholeSpaceCompactCapacity p A d.bottom d.compactSet d.height m),
          let δ := fun y : {y : Space n × ℝ // d.bottom < y.2} =>
            (wholeSpaceCompactBalayage p A d.bottom (E ∪ d.compactSet) (hE.union d.isCompact)
              (fun z hz => ((union_subset hEQ d.subset) hz).2.1) d.height d.height_pos y).toReal -
            (wholeSpaceCompactBalayage p A d.bottom (E) (hE) (fun z hz => ((hEQ) hz).2.1)
              d.height d.height_pos y).toReal;
          (∀ y : {y : Space n × ℝ // d.bottom < y.2}, tstar < y.val.2 →
            0 ≤ δ y ∧ δ y ≤ min d.height
              (C * m ^ (p.val / ((n : ℝ) * (p.val - 2) + p.val)) *
                (y.val.2 - tstar) ^ (-(n : ℝ) / ((n : ℝ) * (p.val - 2) + p.val)))) ∧
          (∀ᵐ t ∂volume.restrict (Ioi d.bottom), ∀ ht : d.bottom < t,
            Integrable (fun x => δ ⟨(x,t),ht⟩) ∧ (∫ x, δ ⟨(x,t),ht⟩) ≤ m))) ∧
      (∀ (d : PParabolic.Coefficient.CapacityDatum n) (ψ φ : ObstacleDatum d.domain d.bottom)
        (hcψ : Continuous ψ.function) (hcφ : Continuous φ.function)
        (hψ : ∀ y, ψ.function y ≤ d.height) (hφ : ∀ y, φ.function y ≤ d.height)
        (hsφ : tsupport φ.function ⊆ d.compactSet) (tstar : ℝ)
        (hstop : d.compactSet ⊆ {y | y.2 ≤ tstar}),
        (let δ := fun y : continuation d.domain d.bottom =>
          (balayage p A d.domain d.bottom (maxReferenceObstacle ψ φ) y).toReal -
            (balayage p A d.domain d.bottom ψ y).toReal;
          (∀ y : continuation d.domain d.bottom, tstar < y.val.2 →
            let δ := δ y; 0 ≤ δ ∧ δ ≤ min d.height
              (C * (PParabolic.Coefficient.parabolicCapacity hn p hp ν Λ ν₁ A d) ^
                (p.val / ((n : ℝ) * (p.val - 2) + p.val)) *
                (y.val.2 - tstar) ^ (-(n : ℝ) / ((n : ℝ) * (p.val - 2) + p.val)))) ∧
          (∀ᵐ t ∂volume.restrict (Ioi d.bottom), ∀ ht : d.bottom < t,
            (∫ x in d.domain.carrier, if hx : x ∈ d.domain.carrier then (δ) ⟨(x,t),hx,ht⟩ else 0) ≤
            PParabolic.Coefficient.parabolicCapacity hn p hp ν Λ ν₁ A d)) ∧
        (∀ (m : ℝ) (hm : IsWholeSpaceCompactCapacity p A d.bottom d.compactSet d.height m),
          let δ := fun y : {y : Space n × ℝ // d.bottom < y.2} =>
            (wholeSpaceBalayage p A d.bottom (maxReferenceObstacle ψ φ).function
              (maxReferenceObstacle ψ φ).nonneg (maxReferenceObstacle ψ φ).bounded
              (maxReferenceObstacle ψ φ).compactSupport
              (fun y hy => ((maxReferenceObstacle ψ φ).support_subset hy).2) y).toReal -
            (wholeSpaceBalayage p A d.bottom (ψ).function (ψ).nonneg (ψ).bounded
              (ψ).compactSupport (fun y hy => ((ψ).support_subset hy).2) y).toReal;
          (∀ y : {y : Space n × ℝ // d.bottom < y.2}, tstar < y.val.2 →
            0 ≤ δ y ∧ δ y ≤ min d.height
              (C * m ^ (p.val / ((n : ℝ) * (p.val - 2) + p.val)) *
                (y.val.2 - tstar) ^ (-(n : ℝ) / ((n : ℝ) * (p.val - 2) + p.val)))) ∧
          (∀ᵐ t ∂volume.restrict (Ioi d.bottom), ∀ ht : d.bottom < t,
            Integrable (fun x => δ ⟨(x,t),ht⟩) ∧ (∫ x, δ ⟨(x,t),ht⟩) ≤ m))) := by
  obtain ⟨Ccompact, hCcompact, hcompact⟩ := removalCompactTransfer hn p hp hp₂ ν Λ ν₁
  obtain ⟨Ccontinuous, hCcontinuous, hcontinuous⟩ := removalContinuousTransfer hn p hp hp₂ ν Λ ν₁
  have hcompact_le : Ccompact ≤ max Ccompact Ccontinuous := le_max_left _ _
  have hcontinuous_le : Ccontinuous ≤ max Ccompact Ccontinuous := le_max_right _ _
  refine ⟨max Ccompact Ccontinuous, hCcompact.trans_le hcompact_le, fun A _ => ⟨?_, ?_⟩⟩
  · intro d E hE hEQ tstar hstop
    obtain ⟨hfinite, hwhole⟩ := hcompact A d E hE hEQ tstar hstop
    refine ⟨⟨fun y hy => removal_enlarge_constant hCcompact hcompact_le (hfinite.1 y hy),
      hfinite.2⟩, ?_⟩
    intro m hm
    have h := hwhole m hm
    exact ⟨fun y hy => removal_enlarge_constant hCcompact hcompact_le (h.1 y hy), h.2⟩
  · intro d ψ φ hcψ hcφ hψ hφ hsφ tstar hstop
    obtain ⟨hfinite, hwhole⟩ := hcontinuous A d ψ φ hcψ hcφ hψ hφ hsφ tstar hstop
    refine ⟨⟨fun y hy => removal_enlarge_constant hCcontinuous hcontinuous_le (hfinite.2.1 y hy),
      hfinite.2.2.mono fun _ ht hbt => (ht hbt).2⟩, ?_⟩
    intro m hm
    have h := hwhole m hm
    exact ⟨fun y hy => removal_enlarge_constant hCcontinuous hcontinuous_le (h.2.1 y hy), h.2.2⟩

end PParabolic.Coefficient.Internal
