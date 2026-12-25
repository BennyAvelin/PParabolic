/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Coefficient.WholeSpace.Exhaustion
public import PParabolic.Coefficient.Wiener.Sufficiency.Difference
public import PParabolic.Coefficient.Penalty.ExteriorPropagation
public import PParabolic.Coefficient.WholeSpace.Bounds
public import PParabolic.Coefficient.Penalty.Approximation
public import PParabolic.Coefficient.Wiener.Statements
public import PParabolic.Coefficient.Obstacle.LowerPoisson
public import PParabolic.Coefficient.Reception.OuterObstacles
public import PParabolic.Coefficient.Capacity.Characterization
public import PParabolic.Coefficient.Capacity.ParabolicCapacityCharacterization
import PParabolic.Coefficient.Penalty.Basic
import PParabolic.FunctionSpaces.Sobolev.Dirichlet.SobolevZeroViews

@[expose] public section

/-! Centered-ball exhaustion at the fixed initial time in `subsec:whole-space-potentials`. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open Set Filter
open scoped Topology

namespace PParabolic.Coefficient.Internal

variable {n : ℕ}

open Analysis.Comparison (lowerRegularization lowerRegularization_mono_domain
  lowerRegularization_mono_on)

/-- Restricting majorants to an open subdomain orders the regularized reductions. -/
theorem regularizedReduction_le_of_subset {p : Exponent} {A : StructureOperator n}
    {U V : Set (Space n × ℝ)} (hU : IsOpen U) (hUV : U ⊆ V)
    {ψ φ : Space n × ℝ → ℝ} (hψφ : ∀ y ∈ U, ψ y ≤ φ y) (z : Space n × ℝ) :
    lowerRegularization U (pointwiseReduction p A U ψ) z ≤
      lowerRegularization V (pointwiseReduction p A V φ) z := by
  refine (lowerRegularization_mono_on U _ _ ?_ z).trans
    (lowerRegularization_mono_domain U V _ hUV z)
  intro y _
  apply le_iInf
  intro v
  have hw : v.val ∈ pointwiseMajorants p A U ψ := by
    refine ⟨v.property.1.restrict hU hUV, ?_⟩
    intro x hx
    exact ⟨(v.property.2 x (hUV hx)).1,
      (EReal.coe_le_coe_iff.mpr (hψφ x hx)).trans (v.property.2 x (hUV hx)).2⟩
  exact iInf_le (fun w : pointwiseMajorants p A U ψ => w.val y) ⟨v.val, hw⟩

/-- The admissible centered ball radii are cofinal in the real line. -/
private theorem exists_admissible_radius_ge {ψ : Space n × ℝ → ℝ}
    (hcs : HasCompactSupport ψ) {b : ℝ} (hbψ : tsupport ψ ⊆ {y | b < y.2})
    {z : Space n × ℝ} (hz : b < z.2) (s : ℝ) :
    ∃ R : {R : {R : ℝ // 0 < R} //
        tsupport ψ ⊆ continuation (ReferenceDomain.ofBall R.val R.property) b ∧
          z ∈ continuation (ReferenceDomain.ofBall R.val R.property) b}, s ≤ R.val.val := by
  have hc : IsCompact (insert z (tsupport ψ)) := hcs.insert z
  obtain ⟨m, hm⟩ := hc.bddAbove_image
    (Analysis.continuous_spatialLength.comp continuous_fst).continuousOn
  let r := max (max s m) 0 + 1
  have hmax : max (max s m) 0 < r := lt_add_one _
  have hr : 0 < r := (le_max_right _ _).trans_lt hmax
  have hball : ∀ y ∈ insert z (tsupport ψ), spatialLength y.1 < r := by
    intro y hy
    exact (hm ⟨y, hy, rfl⟩).trans_lt
      (((le_max_right s m).trans (le_max_left (max s m) 0)).trans_lt hmax)
  exact ⟨⟨⟨r, hr⟩, fun y hy => ⟨hball y (mem_insert_of_mem _ hy), hbψ hy⟩,
    ⟨hball z (mem_insert _ _), hz⟩⟩,
    (((le_max_left s m).trans (le_max_left (max s m) 0)).trans_lt hmax).le⟩

/-- The exhaustion converges to the supremum along the admissible radii. -/
private theorem tendsto_whole_space_balayage (p : Exponent) (A : StructureOperator n) (b : ℝ)
    (ψ : Space n × ℝ → ℝ) (hnonneg : ∀ z, 0 ≤ ψ z) (hbounded : BddAbove (range ψ))
    (hcs : HasCompactSupport ψ) (hbψ : tsupport ψ ⊆ {z | b < z.2})
    (z : Space n × ℝ) (hz : b < z.2) :
    Tendsto (fun R : {R : {R : ℝ // 0 < R} //
        tsupport ψ ⊆ continuation (ReferenceDomain.ofBall R.val R.property) b ∧
          z ∈ continuation (ReferenceDomain.ofBall R.val R.property) b} =>
      Coefficient.balayage p A (ReferenceDomain.ofBall R.val.val R.val.property) b
        ⟨ψ, hnonneg, hbounded, hcs, R.property.1⟩ ⟨z, R.property.2⟩)
      (Filter.comap (fun R => R.val.val) atTop)
      (𝓝 (wholeSpaceBalayage p A b ψ hnonneg hbounded hcs hbψ ⟨z, hz⟩)) := by
  let I := {R : {R : ℝ // 0 < R} //
    tsupport ψ ⊆ continuation (ReferenceDomain.ofBall R.val R.property) b ∧
      z ∈ continuation (ReferenceDomain.ofBall R.val R.property) b}
  let value (R : I) :=
    Coefficient.balayage p A (ReferenceDomain.ofBall R.val.val R.val.property) b
      ⟨ψ, hnonneg, hbounded, hcs, R.property.1⟩ ⟨z, R.property.2⟩
  change Tendsto value (Filter.comap (fun R : I => R.val.val) atTop) (𝓝 (⨆ R, value R))
  rw [Filter.comap_embedding_atTop (e := fun R : I => R.val.val) (fun _ _ => Iff.rfl)
    (exists_admissible_radius_ge hcs hbψ hz)]
  refine tendsto_atTop_iSup ?_
  intro R S hRS
  have hsub : continuation (ReferenceDomain.ofBall (n := n) R.val.val R.val.property) b ⊆
      continuation (ReferenceDomain.ofBall S.val.val S.val.property) b := by
    rintro y ⟨hy, hby⟩
    exact ⟨(show spatialLength y.1 < R.val.val from hy).trans_le hRS, hby⟩
  exact regularizedReduction_le_of_subset (isOpen_continuation _ b) hsub
    (fun _ _ => le_rfl) z

/-- The ambient height obstacle on the support bounds every member of the exhaustion. -/
private theorem whole_space_balayage_le_ambient (p : Exponent) (A : StructureOperator n) (b : ℝ)
    {ψ : Space n × ℝ → ℝ} {a : ℝ} (hψ : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (hcs : HasCompactSupport ψ) (hbψ : tsupport ψ ⊆ {z | b < z.2})
    (z : Space n × ℝ) (hz : b < z.2) :
    wholeSpaceBalayage p A b ψ (fun y => (hψ y).1)
      ⟨a, by rintro _ ⟨y, rfl⟩; exact (hψ y).2⟩ hcs hbψ ⟨z, hz⟩ ≤
      ambientCompactBalayage p A (tsupport ψ) a z := by
  unfold wholeSpaceBalayage
  refine iSup_le fun R => ?_
  refine regularizedReduction_le_of_subset (isOpen_continuation _ b) (subset_univ _)
    (fun y _ => ?_) z
  change ψ y ≤ (tsupport ψ).indicator (fun _ => a) y
  by_cases hy : y ∈ tsupport ψ
  · rw [indicator_of_mem hy]
    exact (hψ y).2
  · rw [indicator_of_notMem hy, Function.notMem_support.mp (fun h => hy (subset_closure h))]

set_option linter.unusedVariables false in
/-- At the fixed earlier bottom, centered-ball balayage converges to the exhaustion
supremum and vanishes before the obstacle support. -/
theorem _root_.PParabolic.Coefficient.Internal.kkkpWholeSpaceExhaustion
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p) (hp₂ : 2 < p.val)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (a : ℝ) (ha : 0 < a)
    (b : ℝ) (ψ : Space n × ℝ → ℝ) (hψ : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (hcs : HasCompactSupport ψ) (hbψ : tsupport ψ ⊆ {z | b < z.2})
    (z : Space n × ℝ) (hz : b < z.2) :
    Tendsto (fun R : {R : {R : ℝ // 0 < R} //
        tsupport ψ ⊆ continuation (ReferenceDomain.ofBall R.val R.property) b ∧
          z ∈ continuation (ReferenceDomain.ofBall R.val R.property) b} =>
      balayage p A (ReferenceDomain.ofBall R.val.val R.val.property) b
        ⟨ψ, fun y => (hψ y).1, ⟨a, by rintro _ ⟨y, rfl⟩; exact (hψ y).2⟩, hcs, R.property.1⟩
        ⟨z, R.property.2⟩) (Filter.comap (fun R => R.val.val) atTop)
      (𝓝 (wholeSpaceBalayage p A b ψ (fun z => (hψ z).1)
        ⟨a, by rintro _ ⟨z, rfl⟩; exact (hψ z).2⟩ hcs hbψ ⟨z, hz⟩)) ∧
    ((∀ y ∈ tsupport ψ, z.2 < y.2) → wholeSpaceBalayage p A b ψ (fun z => (hψ z).1)
      ⟨a, by rintro _ ⟨z, rfl⟩; exact (hψ z).2⟩ hcs hbψ ⟨z, hz⟩ = 0) := by
  refine ⟨tendsto_whole_space_balayage p A b ψ (fun y => (hψ y).1)
    ⟨a, by rintro _ ⟨y, rfl⟩; exact (hψ y).2⟩ hcs hbψ z hz, ?_⟩
  intro hpast
  have hzero := Coefficient.Internal.wholeSpaceZeroPrehistory hn p hp ν Λ ν₁ A
    (tsupport ψ) hcs a ha z hpast
  apply le_antisymm
  · exact (whole_space_balayage_le_ambient p A b hψ hcs hbψ z hz).trans_eq hzero
  · obtain ⟨R, _⟩ := exists_admissible_radius_ge hcs hbψ hz 0
    unfold wholeSpaceBalayage
    exact le_iSup_of_le R (Coefficient.balayage_nonneg p A _ _)

/-- The exhaustion convention applied to the whole-space potential at the fixed physical
bottom. -/
theorem _root_.PParabolic.Coefficient.Internal.wholeSpaceExhaustion
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p) (hp₂ : 2 < p.val)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (a : ℝ) (ha : 0 < a)
    (b : ℝ) (ψ : Space n × ℝ → ℝ) (hψ : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (hcs : HasCompactSupport ψ) (hbψ : tsupport ψ ⊆ {z | b < z.2})
    (z : Space n × ℝ) (hz : b < z.2) :
    Tendsto (fun R : {R : {R : ℝ // 0 < R} //
        tsupport ψ ⊆ continuation (ReferenceDomain.ofBall R.val R.property) b ∧
          z ∈ continuation (ReferenceDomain.ofBall R.val R.property) b} =>
      balayage p A (ReferenceDomain.ofBall R.val.val R.val.property) b
        ⟨ψ, fun y => (hψ y).1, ⟨a, by rintro _ ⟨y, rfl⟩; exact (hψ y).2⟩, hcs, R.property.1⟩
        ⟨z, R.property.2⟩) (Filter.comap (fun R => R.val.val) atTop)
      (𝓝 (wholeSpaceBalayage p A b ψ (fun z => (hψ z).1)
        ⟨a, by rintro _ ⟨z, rfl⟩; exact (hψ z).2⟩ hcs hbψ ⟨z, hz⟩)) ∧
    ((∀ y ∈ tsupport ψ, z.2 < y.2) → wholeSpaceBalayage p A b ψ (fun z => (hψ z).1)
      ⟨a, by rintro _ ⟨z, rfl⟩; exact (hψ z).2⟩ hcs hbψ ⟨z, hz⟩ = 0) :=
  kkkpWholeSpaceExhaustion hn p hp hp₂ ν Λ ν₁ A a ha b ψ hψ hcs hbψ z hz

open MeasureTheory FunctionSpaces FunctionSpaces.Evolution in
set_option linter.unusedVariables false in
/-- Uniform exterior support for the original penalties on the closed exhaustion horizon. -/
theorem _root_.PParabolic.Coefficient.Internal.exists_exteriorSupport
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p) (hp₂ : 2 < p.val)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (b T : ℝ) (hbt : b < T) (a : ℝ) (ha : 0 < a)
    (r : ℝ) (hr : 0 < r) :
    ∃ c : ℝ, r < c ∧ ∀ (R : ℝ) (hR : 0 < R) (hcR : c < R)
      (A : StructureOperator n)
      [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
      (ψ : Space n × ℝ → ℝ) (hψ : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a) (hcs : HasCompactSupport ψ)
      (hbψ : tsupport ψ ⊆ {z | b < z.2}) (hsub : tsupport ψ ⊆ euclideanBall r ×ˢ Ioi b)
      (k : ℕ) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
      (P : HPath (euclideanBall (n := n) R) b T)
      (hpen : IsReferencePenalty p A (exhaustionCylinder n R b T hR hbt) k ψ u G P)
      (hcont : ContinuousOn u (euclideanBall R ×ˢ Icc b T))
      (hub : ∀ z ∈ euclideanBall R ×ˢ Icc b T, 0 ≤ u z ∧ u z ≤ a),
      ∀ z ∈ euclideanBall R ×ˢ Icc b T, c < spatialLength z.1 → u z = 0 := by
  by_cases hstruct : 0 < ν ∧ 0 < Λ
  · obtain ⟨c, hrc, hprop⟩ :=
      Internal.uniform_penalty_exterior_propagation hn p hp ν Λ ν₁ hp₂
        hstruct.1 hstruct.2 r a ha b T hbt
    refine ⟨c, hrc, ?_⟩
    intro R hR hcR A _ ψ hψ hcs hbψ hsub k u G P hpen hcont hub
    let D := quantitativePhysicalBall (0 : Space n) R
    have hD : IsOpen D := FunctionSpaces.Internal.isOpen_quantitativePhysicalBall _ _
    have hball : D = euclideanBall R :=
      FunctionSpaces.Internal.quantitativePhysicalBall_zero R
    let Q := spaceTimeCylinder D b T
    have hQ : IsOpen Q := hD.prod isOpen_Ioo
    let f := Q.indicator (obstaclePenalty k ψ u)
    -- Transport the original closed path to the physical-ball presentation.
    have hdata (E : Set (Space n)) (hE : IsOpen E) (hEq : E = euclideanBall R) :
        ∃ P' : HPath E b T,
          HasZeroLateralProfileOn p hE (Ioo b T) u G ∧
          P' (initialTime hbt) = 0 ∧ ∀ τ : ClosedTime b T, IsIdentifiedSlice u P' τ := by
      subst E
      exact ⟨P, hpen.2.2.1, hpen.2.2.2.1, hpen.2.2.2.2⟩
    obtain ⟨P', htrace, hzero, hId⟩ := hdata D hD hball
    have hweakOriginal :
        Coefficient.IsWeakSolutionWith p A Q u G (obstaclePenalty k ψ u) := by
      change Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D b T) u G _
      rw [hball]
      exact hpen.1
    -- The weak equation sees only the source on the reference cylinder.
    have hf : obstaclePenalty k ψ u =ᵐ[volume.restrict Q] f := by
      filter_upwards [ae_restrict_mem hQ.measurableSet] with z hz
      exact (indicator_of_mem hz _).symm
    have hweak : Coefficient.IsWeakSolutionWith p A Q u G f := by
      refine ⟨{ hweakOriginal.1 with
        source_memLp := (memLp_congr_ae hf).mp hweakOriginal.1.source_memLp },
        fun φ => (hweakOriginal.2 φ).trans ?_⟩
      exact integral_congr_ae (hf.mono fun z hz => congrArg (fun y => y * φ.val z) hz)
    have hsource :
        ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (Harnack.exterior r) b T), f z = 0 := by
      have hExt : IsOpen (Harnack.exterior (n := n) r) :=
        isOpen_lt continuous_const Analysis.continuous_spatialLength
      apply ae_restrict_of_forall_mem (hExt.prod isOpen_Ioo).measurableSet
      intro z hz
      by_cases hzQ : z ∈ Q
      · have hzψ : ψ z = 0 := Function.notMem_support.mp fun hzψ => by
          have hrz : r < spatialLength z.1 := hz.1
          have hzr : spatialLength z.1 < r := (hsub (subset_closure hzψ)).1
          exact (not_lt_of_ge hrz.le) hzr
        have hzu := (hub z
          ⟨hball ▸ hzQ.1, hzQ.2.1.le, hzQ.2.2.le⟩).1
        rw [show f z = obstaclePenalty k ψ u z from indicator_of_mem hzQ _,
          obstaclePenalty, hzψ, zero_sub, max_eq_right (neg_nonpos.mpr hzu), mul_zero]
      · exact indicator_of_notMem hzQ _
    have hbound : ∀ᵐ z ∂volume.restrict Q, u z ∈ Icc 0 a :=
      ae_restrict_of_forall_mem hQ.measurableSet fun z hz =>
        hub z ⟨hball ▸ hz.1, hz.2.1.le, hz.2.2.le⟩
    have hext := Internal.penalty_exterior_weak_extension hn p hp ν Λ ν₁ hp₂ A r a ha b T hbt
      R u G f P' hweak htrace hzero hId hsource hbound
    have hvanish := (hprop A R u G f P' hweak htrace hzero hId hsource hbound hcR hext.1).2
    -- Each closed time slice has spatially continuous values on the reference ball.
    intro z hz hcz
    let τ : ClosedTime b T := ⟨z.2, hz.2⟩
    let U := D ∩ Harnack.exterior c
    have hU : IsOpen U := hD.inter (isOpen_lt continuous_const Analysis.continuous_spatialLength)
    have hae : (fun x => u (x, z.2)) =ᵐ[volume.restrict U] (fun _ => 0) := by
      have hs := ae_restrict_of_ae_restrict_of_subset
        (inter_subset_right : U ⊆ Harnack.exterior c) (hvanish τ)
      filter_upwards [hs, ae_restrict_mem hU.measurableSet] with x hx hxU
      change (Prod.fst ⁻¹' D).indicator u (x, z.2) = 0 at hx
      exact (indicator_of_mem (show (x, z.2) ∈ Prod.fst ⁻¹' D from hxU.1) u).symm.trans hx
    have hcontSlice : ContinuousOn (fun x => u (x, z.2)) U :=
      hcont.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun x hx => ⟨hball ▸ hx.1, hz.2⟩)
    exact Measure.eqOn_open_of_ae_eq hae hU hcontSlice continuousOn_const
      (show z.1 ∈ U from ⟨hball.symm ▸ hz.1, hcz⟩)
  · refine ⟨r + 1, lt_add_one _, ?_⟩
    intro R hR hcR A _
    exact (hstruct ⟨IsPStructure.ν_pos (p := p) (ν := ν) (Λ := Λ) (𝒜 := A),
      IsPStructure.Λ_pos (p := p) (ν := ν) (Λ := Λ) (𝒜 := A)⟩).elim

open MeasureTheory FunctionSpaces FunctionSpaces.Evolution in
open Equation.LocalEnergy.Weak (HasEnergyOn cylinderMeasure testTimeDerivative testSpatialGradient) in
open scoped ENNReal in
set_option linter.unusedVariables false in
/-- A penalty supported inside the smaller ball extends with the same equation
and closed time slices across the zero collar. -/
theorem _root_.PParabolic.Coefficient.Internal.zeroCollarPenaltyExtension
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p) (hp₂ : 2 < p.val)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (b T : ℝ) (hbt : b < T)
    (a : ℝ) (ha : 0 < a) (ψ : Space n × ℝ → ℝ) (hψ : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (hcs : HasCompactSupport ψ) (hbψ : tsupport ψ ⊆ {z | b < z.2})
    (r : ℝ) (hr : 0 < r) (R R' : ℝ) (hsub : tsupport ψ ⊆ euclideanBall r ×ˢ Ioi b)
    (hR : r < R) (hRR' : R < R') (k : ℕ)
    (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (P : HPath (euclideanBall (n := n) R) b T)
    (hpen : IsReferencePenalty p A (exhaustionCylinder n R b T (by linarith) hbt) k ψ u G P)
    (hcut : ∀ z ∈ euclideanBall R ×ˢ Icc b T, r < spatialLength z.1 → u z = 0) :
    let S := Prod.fst ⁻¹' (euclideanBall (n := n) R);
    ∃ P' : HPath (euclideanBall (n := n) R') b T,
      IsReferencePenalty p A (exhaustionCylinder n R' b T (by linarith) hbt) k ψ
        (S.indicator u) (S.indicator G) P' := by
  classical
  intro S
  let D := euclideanBall (n := n) R
  let D' := euclideanBall (n := n) R'
  let U := spaceTimeCylinder D b T
  let V := spaceTimeCylinder D' b T
  let u' := S.indicator u
  let G' := S.indicator G
  let f := obstaclePenalty k ψ u
  let f' := obstaclePenalty k ψ u'
  have hD : IsOpen D := Analysis.isOpen_euclideanBall R
  have hD' : IsOpen D' := Analysis.isOpen_euclideanBall R'
  have hbD : Bornology.IsBounded D := Analysis.isBounded_euclideanBall R
  have hbD' : Bornology.IsBounded D' := Analysis.isBounded_euclideanBall R'
  have hDD' : D ⊆ D' := fun _ hx => lt_trans hx hRR'
  have hU : IsOpen U := hD.prod isOpen_Ioo
  have hV : IsOpen V := hD'.prod isOpen_Ioo
  have hUV : U ⊆ V := prod_mono hDD' subset_rfl
  have hweak : Coefficient.IsWeakSolutionWith p A U u G f := hpen.1
  have henergy : HasEnergyOn p D b T u G := hpen.2.1
  have htrace : HasZeroLateralProfileOn p hD (Ioo b T) u G := hpen.2.2.1
  have hmeasure (E : Set (Space n)) :
      cylinderMeasure E b T = volume.restrict (spaceTimeCylinder E b T) :=
    Measure.prod_restrict _ _
  have hslice {X : Type} [Zero X] (g : Space n × ℝ → X) (x : Space n) (t : ℝ) :
      S.indicator g (x,t) = D.indicator (fun y => g (y,t)) x := by
    by_cases hx : x ∈ D
    · rw [indicator_of_mem (show (x,t) ∈ S from hx), indicator_of_mem hx]
    · rw [indicator_of_notMem (show (x,t) ∉ S from hx), indicator_of_notMem hx]
  have hmask {X : Type} [Zero X] (g : Space n × ℝ → X) {z : Space n × ℝ}
      (hz : z ∈ V) : S.indicator g z = U.indicator g z := by
    by_cases hx : z.1 ∈ D
    · rw [indicator_of_mem (show z ∈ S from hx), indicator_of_mem (show z ∈ U from ⟨hx, hz.2⟩)]
    · rw [indicator_of_notMem (show z ∉ S from hx), indicator_of_notMem (show z ∉ U from fun h => hx h.1)]
  have hextMemLp {X : Type} [NormedAddCommGroup X] {q : ℝ≥0∞}
      {g : Space n × ℝ → X} (hg : MemLp g q (volume.restrict U)) :
      MemLp (S.indicator g) q (volume.restrict V) :=
    (((memLp_indicator_iff_restrict hU.measurableSet.nullMeasurableSet).mpr hg).restrict V).ae_eq
      ((ae_restrict_mem hV.measurableSet).mono fun _ hz => (hmask g hz).symm)
  -- The pivot and the zero-trace profile extend by the spatial indicator.
  let P' := P.spatialZeroExtension hD hDD'
  refine ⟨P', ?_⟩
  have hP' (t : ClosedTime b T) : IsIdentifiedSlice u' P' t := by
    have ht := DirichletSpace.zeroExtension_indicator_ae (hoU := hD) (D := D')
      (show IsIdentifiedSlice u P t from hpen.2.2.2.2 t)
    filter_upwards [ht, Obstacle.Internal.Evolution.valueZeroExtension_ae hD hDD' (P t)]
      with x hx hxe
    exact (hslice u x t.val).trans (hx.trans hxe.symm)
  have hstart : HasInitialTrace P' hbt.le 0 := by
    change Obstacle.Internal.Evolution.valueZeroExtension hD hDD' (P (initialTime hbt)) = 0
    rw [show P (initialTime hbt) = 0 from hpen.2.2.2.1, map_zero]
  let e := SobolevZero.Internal.dirichletSpaceEquiv hn p hD hbD
  let e' := SobolevZero.Internal.dirichletSpaceEquiv hn p hD' hbD'
  let Z : SobolevZero p hD →L[ℝ] SobolevZero p hD' :=
    e'.symm.toContinuousLinearMap.comp
      ((DirichletSpace.zeroExtension hDD').comp e.toContinuousLinearMap)
  obtain ⟨w, hw, hrep⟩ := htrace
  have hrep' : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ((Z (w t)).val.fst : Space n → ℝ) =ᵐ[spatialMeasure D'] (fun x => u' (x,t)) ∧
      ((Z (w t)).val.snd : Space n → HilbertVec n) =ᵐ[spatialMeasure D'] (fun x => G' (x,t)) := by
    filter_upwards [hrep] with t ht
    refine ⟨(DirichletSpace.zeroExtension_scalarLp_ae hDD' (e (w t))).trans ?_,
      (DirichletSpace.zeroExtension_gradientLp_ae hDD' (e (w t))).trans ?_⟩
    · exact (DirichletSpace.zeroExtension_indicator_ae (hoU := hD) ht.1).trans
        (Eventually.of_forall fun x => (hslice u x t).symm)
    · exact (DirichletSpace.zeroExtension_indicator_ae (hoU := hD) ht.2).trans
        (Eventually.of_forall fun x => (hslice G x t).symm)
  have htrace' : HasZeroLateralProfileOn p hD' (Ioo b T) u' G' :=
    ⟨fun t => Z (w t), Z.comp_memLp' hw, hrep'⟩
  have henergy' : HasEnergyOn p D' b T u' G' := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hmeasure]
      exact hextMemLp (hmeasure D ▸ henergy.value_memLp)
    · rw [hmeasure]
      exact hextMemLp (hmeasure D ▸ henergy.gradient_memLp)
    · filter_upwards [hrep'] with t ht
      apply HasWeakGradientOn.Internal.congr_ae ht.1 _
        ((ZeroTraceClass.toSobolev p hD') (Z (w t))).property
      intro i
      exact ht.2.mono fun x hx => congrArg (fun v : HilbertVec n => v i) hx
  -- The cutoff equals one on a neighborhood of the closed support ball.
  let K : Set (Space n) := {x | spatialLength x ≤ r}
  have hKclosed : IsClosed K := isClosed_le Analysis.continuous_spatialLength continuous_const
  have hKbounded : Bornology.IsBounded K :=
    (Analysis.isBounded_euclideanBall (r + 1)).subset fun x hx =>
      show spatialLength x < r + 1 from lt_of_le_of_lt (show spatialLength x ≤ r from hx)
        (lt_add_one r)
  have hK : IsCompact K := hKbounded.isCompact_closure.of_isClosed_subset hKclosed subset_closure
  have hKD : K ⊆ D := fun _ hx => lt_of_le_of_lt hx hR
  have hψzero (z : Space n × ℝ) (hz : z.1 ∉ K) : ψ z = 0 := by
    apply Function.notMem_support.mp
    intro hzψ
    exact hz (le_of_lt (show spatialLength z.1 < r from (hsub (subset_closure hzψ)).1))
  have hfmask : U.indicator f =ᵐ[volume.restrict V] f' := by
    filter_upwards [ae_restrict_mem hV.measurableSet] with z hz
    by_cases hzU : z ∈ U
    · rw [indicator_of_mem hzU]
      change f z = obstaclePenalty k ψ (S.indicator u) z
      simp only [f, obstaclePenalty, indicator_of_mem (show z ∈ S from hzU.1)]
    · have hzD : z.1 ∉ D := fun hx => hzU ⟨hx,hz.2⟩
      rw [indicator_of_notMem hzU]
      change 0 = obstaclePenalty k ψ (S.indicator u) z
      rw [obstaclePenalty, indicator_of_notMem (show z ∉ S from hzD),
        hψzero z (fun hk => hzD (hKD hk))]
      simp
  have hf' : MemLp f' ∞ (volume.restrict V) :=
    (((memLp_indicator_iff_restrict hU.measurableSet.nullMeasurableSet).mpr hweak.1.source_memLp).restrict V).ae_eq hfmask
  have hcarrier := (HasEnergyOn.Internal.toLocalEnergy henergy').open_carriers
  refine ⟨⟨⟨hV, hcarrier.1, hcarrier.2,
    hasIntegrableTests_of_coherent (ν := ν) (Λ := Λ) hV hcarrier.2, hf'⟩, ?_⟩,
    henergy', htrace', hstart, hP'⟩
  have hGzero : ∀ᵐ z ∂volume.restrict U, u z = 0 → G z = 0 := by
    rw [← hmeasure]
    exact HasEnergyOn.Internal.gradient_zero_on_level henergy hD hbD 0
  have hflux : ∀ᵐ z ∂(volume : Measure (Space n × ℝ)), A z 0 = 0 :=
    Coefficient.ae_flux_zero (p := p) (ν := ν) (Λ := Λ) (A := A)
  obtain ⟨χ, hχ, _, hsχ, _, hχone⟩ := Analysis.Internal.exists_smooth_compact_cutoff hK hD hKD
  intro φ
  let φ₀ : Space n × ℝ → ℝ := fun z => χ z.1 * φ.val z
  have hφ₀ : tsupport φ₀ ⊆ U := by
    intro z hz
    exact ⟨hsχ (tsupport_comp_subset_preimage χ continuous_fst (tsupport_mul_subset_left hz)),
      (φ.property.2.2 (tsupport_mul_subset_right hz)).2⟩
  let φ' : Analysis.smoothTestSubmodule U :=
    ⟨φ₀, (hχ.comp contDiff_fst).mul φ.property.1, φ.property.2.1.mul_left, hφ₀⟩
  have hnear (z : Space n × ℝ) (hz : z.1 ∈ K) : φ₀ =ᶠ[𝓝 z] φ.val := by
    have hh := eventually_nhdsSet_iff_forall.mp hχone z.1 hz
    filter_upwards [continuous_fst.continuousAt.eventually hh] with y hy
    simp [φ₀, hy]
  have hpair : weakIntegrand A u' G' φ.val =ᵐ[volume.restrict V]
      U.indicator (weakIntegrand A u G φ'.val) := by
    filter_upwards [ae_restrict_mem hV.measurableSet,
      ae_mono Measure.restrict_le_self hflux,
      ae_mono Measure.restrict_le_self ((ae_restrict_iff' hU.measurableSet).mp hGzero)]
      with z hz hzflux hzG
    by_cases hzU : z ∈ U
    · rw [indicator_of_mem hzU]
      have hzS : z ∈ S := hzU.1
      simp only [weakIntegrand, u', G', indicator_of_mem hzS]
      by_cases hzK : z.1 ∈ K
      · have hd := (hnear z hzK).fderiv_eq (𝕜 := ℝ)
        change fderiv ℝ φ'.val z = fderiv ℝ φ.val z at hd
        simp only [testTimeDerivative, testSpatialGradient, hd]
      · have hz0 := hcut z ⟨hzU.1, Ioo_subset_Icc_self hzU.2⟩ (lt_of_not_ge hzK)
        simp [hz0, hzG hzU hz0, hzflux]
    · have hzS : z ∉ S := fun hs => hzU ⟨hs,hz.2⟩
      simp [weakIntegrand, u', G', indicator_of_notMem hzS, indicator_of_notMem hzU, hzflux]
  have hsource : (fun z => f' z * φ.val z) =ᵐ[volume.restrict V]
      U.indicator (fun z => f z * φ'.val z) := by
    filter_upwards [hfmask] with z hz
    by_cases hzU : z ∈ U
    · rw [indicator_of_mem hzU] at hz ⊢
      by_cases hzK : z.1 ∈ K
      · rw [← hz, show φ'.val z = φ.val z from (hnear z hzK).eq_of_nhds]
      · have hz0 := hcut z ⟨hzU.1, Ioo_subset_Icc_self hzU.2⟩ (lt_of_not_ge hzK)
        have hzero : f z = 0 := by simp [f, obstaclePenalty, hψzero z hzK, hz0]
        simp [← hz, hzero]
    · rw [indicator_of_notMem hzU] at hz ⊢
      simp [← hz]
  change (∫ z in V, weakIntegrand A u' G' φ.val z) = ∫ z in V, f' z * φ.val z
  rw [integral_congr_ae hpair, integral_congr_ae hsource, integral_indicator hU.measurableSet,
    integral_indicator hU.measurableSet, Measure.restrict_restrict_of_subset hUV]
  exact hweak.2 φ'

section FiniteHorizon

open MeasureTheory FunctionSpaces FunctionSpaces.Evolution PParabolic.Coefficient.Internal

/-- Continuous functions that agree almost everywhere on the open slab agree on the closed slab. -/
theorem eqOn_closedSlab_of_ae_eq {D : Set (Space n)} (hD : IsOpen D)
    {b T : ℝ} (hbt : b < T) {u v : Space n × ℝ → ℝ}
    (heq : u =ᵐ[volume.restrict (spaceTimeCylinder D b T)] v)
    (hu : ContinuousOn u (D ×ˢ Icc b T)) (hv : ContinuousOn v (D ×ˢ Icc b T)) :
    EqOn u v (D ×ˢ Icc b T) := by
  have hsub : spaceTimeCylinder D b T ⊆ D ×ˢ Icc b T :=
    prod_mono subset_rfl Ioo_subset_Icc_self
  refine (Measure.eqOn_open_of_ae_eq heq (hD.prod isOpen_Ioo) (hu.mono hsub)
    (hv.mono hsub)).of_subset_closure hu hv hsub ?_
  change D ×ˢ Icc b T ⊆ closure (D ×ˢ Ioo b T)
  rw [closure_prod_eq, closure_Ioo hbt.ne]
  exact prod_mono subset_closure subset_rfl

private theorem reference_penalty_zero_slab {p : Exponent} {A : StructureOperator n}
    {Q : ReferenceCylinder n} {k : ℕ} {ψ u : Space n × ℝ → ℝ}
    {G : Space n × ℝ → HilbertVec n} {P : HPath Q.domain.carrier Q.bottom Q.top}
    (hu : IsReferencePenalty p A Q k ψ u G P) :
    HasZeroSlabSolution p A Q.domain Q.bottom_lt_top u G (obstaclePenalty k ψ u) :=
  ⟨hu.1, hu.2.2.1, P, hu.2.2.2.1, Eventually.of_forall fun t => hu.2.2.2.2 (Time.toClosed t)⟩

private theorem reference_penalty_eqOn {p : Exponent} {ν Λ : ℝ} {A : StructureOperator n}
    [IsPStructure p ν Λ A] {Q : ReferenceCylinder n} {k : ℕ}
    {ψ u v : Space n × ℝ → ℝ} {Gu Gv : Space n × ℝ → HilbertVec n}
    {P P' : HPath Q.domain.carrier Q.bottom Q.top}
    (hu : IsReferencePenalty p A Q k ψ u Gu P)
    (hv : IsReferencePenalty p A Q k ψ v Gv P')
    (huc : ContinuousOn u (Q.domain.carrier ×ˢ Icc Q.bottom Q.top))
    (hvc : ContinuousOn v (Q.domain.carrier ×ˢ Icc Q.bottom Q.top)) :
    EqOn v u (Q.domain.carrier ×ˢ Icc Q.bottom Q.top) := by
  refine eqOn_closedSlab_of_ae_eq Q.domain.isOpen Q.bottom_lt_top
    (Internal.zero_slab_reaction_unique p (ν := ν) (Λ := Λ) A Q.domain Q.bottom_lt_top
      (fun z s => (k : ℝ) * max (ψ z - s) 0) ?_
      (reference_penalty_zero_slab hu) (reference_penalty_zero_slab hv)) hvc huc
  intro z s t hst
  exact mul_le_mul_of_nonneg_left (max_le_max_right _ (sub_le_sub_left hst _))
    (Nat.cast_nonneg k)

/-- The rays from the penalty lemma have the full finite-slab energy and
identified closed slices of the reference penalty predicate. -/
private theorem reference_penalty_approximation
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (R : ℝ) (hR : 0 < R) (b S T : ℝ) (hbs : b < S) (hbt : b < T)
    (a : ℝ) (ha : 0 ≤ a)
    (ψ : ObstacleDatum (ReferenceDomain.ofBall (n := n) R hR) b)
    (hψ : Continuous ψ.function) (hψa : ∀ z, ψ.function z ≤ a)
    (hsupp : tsupport ψ.function ⊆ spaceTimeCylinder (euclideanBall R) b S) :
    ∃ (u : PositiveIndex → Space n × ℝ → ℝ) (G : PositiveIndex → Space n × ℝ → HilbertVec n)
      (v : Space n × ℝ → ℝ),
      (∀ k, ∃ P : HPath (euclideanBall (n := n) R) b T,
        IsReferencePenalty p A (exhaustionCylinder n R b T hR hbt) k.val ψ.function (u k) (G k) P ∧
        ContinuousOn (u k) (euclideanBall R ×ˢ Icc b T) ∧
        ∀ z ∈ euclideanBall R ×ˢ Icc b T, 0 ≤ u k z ∧ u k z ≤ a) ∧
      IsObstaclePotential p A (exhaustionCylinder n R b S hR hbs) ψ v ∧
      TendstoLocallyUniformlyOn u v atTop (continuation (ReferenceDomain.ofBall R hR) b) := by
  let Q := exhaustionCylinder n R b S hR hbs
  let B := euclideanBall (n := n) R ×ˢ Icc b T
  let U := spaceTimeCylinder (euclideanBall (n := n) R) b T
  have hD : IsOpen (euclideanBall (n := n) R) := Q.domain.isOpen
  have hU : IsOpen U := hD.prod isOpen_Ioo
  have hUB : U ⊆ B := prod_mono subset_rfl Ioo_subset_Icc_self
  obtain ⟨u, G, hu, _, hclosed, v, _, hv, _, hlim, _⟩ :=
    penaltyApproximation hn p hp ν Λ ν₁ A Q a ha ψ hψ hψa hsupp
  refine ⟨u, G, v, ?_, hv, hlim⟩
  intro k
  obtain ⟨w, hw, hwclosed, hwbound, hwSlice⟩ :=
    penaltyClosedHorizonContinuity hn p hp ν Λ ν₁ A Q a ha ψ hψ hψa hsupp k (u k) (G k)
      (hu k) T hbt
  have huc : ContinuousOn (u k) B := (hclosed k T hbt).1.mono (prod_mono subset_closure subset_rfl)
  have hwc : ContinuousOn w B := hwclosed.1.mono (prod_mono subset_closure subset_rfl)
  have heq : EqOn w (u k) B := eqOn_closedSlab_of_ae_eq hD hbt hw hwc huc
  have hbound : ∀ z ∈ B, 0 ≤ u k z ∧ u k z ≤ a := by
    intro z hz
    rw [← heq hz]
    exact hwbound z ⟨subset_closure hz.1, hz.2⟩
  obtain ⟨he, hlat, P, hP₀, hP⟩ := hu k T hbt
  refine ⟨P, ⟨he, ?_, hlat, hP₀, ?_⟩, huc, hbound⟩
  · apply Internal.energy_of_zero_lateral p Q.domain (ν := ν) (Λ := Λ) he hlat a
    filter_upwards [ae_restrict_mem hU.measurableSet] with z hz
    have hz' := hbound z (hUB hz)
    exact (abs_of_nonneg hz'.1).trans_le hz'.2
  · intro t
    have hslice := hwSlice P hP t
    filter_upwards [hslice, ae_restrict_mem hD.measurableSet] with x hx hxD
    exact (heq (show (x, t.val) ∈ B from ⟨hxD, t.property⟩)).symm.trans hx

private theorem continuousOn_zero_collar_indicator {R c b T : ℝ}
    {u : Space n × ℝ → ℝ}
    (hcR : c < R) (hu : ContinuousOn u (euclideanBall R ×ˢ Icc b T))
    (hcut : ∀ z ∈ euclideanBall R ×ˢ Icc b T, c < spatialLength z.1 → u z = 0)
    (R' : ℝ) :
    ContinuousOn ((Prod.fst ⁻¹' euclideanBall R).indicator u)
      (euclideanBall R' ×ˢ Icc b T) := by
  apply continuousOn_of_locally_continuousOn
  intro z hz
  by_cases hzR : z.1 ∈ euclideanBall R
  · let U : Set (Space n × ℝ) := Prod.fst ⁻¹' euclideanBall R
    refine ⟨U, (Analysis.isOpen_euclideanBall R).preimage continuous_fst, hzR, ?_⟩
    refine (hu.mono ?_).congr (fun y hy => indicator_of_mem hy.2 _)
    exact fun y hy => ⟨hy.2, hy.1.2⟩
  · let U : Set (Space n × ℝ) := {y | c < spatialLength y.1}
    have hU : IsOpen U := isOpen_lt continuous_const
      (Analysis.continuous_spatialLength.comp continuous_fst)
    have hzU : z ∈ U := hcR.trans_le (le_of_not_gt hzR)
    refine ⟨U, hU, hzU, (continuousOn_const (c := (0 : ℝ))).congr ?_⟩
    intro y hy
    by_cases hyR : y.1 ∈ euclideanBall R
    · exact (indicator_of_mem (show y ∈ Prod.fst ⁻¹' euclideanBall R from hyR) u).trans (hcut y ⟨hyR, hy.1.2⟩ hy.2)
    · exact indicator_of_notMem (show y ∉ Prod.fst ⁻¹' euclideanBall R from hyR) u

set_option linter.unusedVariables false in
/-- The uniform exterior radius stabilizes both the penalties on the closed slab
and their balayage values through the same horizon. -/
theorem _root_.PParabolic.Coefficient.Internal.exists_penaltyFiniteHorizonStabilization
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p) (hp₂ : 2 < p.val)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (b T : ℝ) (hbt : b < T)
    (a : ℝ) (ha : 0 < a) (r : ℝ) (hr : 0 < r) :
    ∃ c : ℝ, r < c ∧ ∀ (A : StructureOperator n)
      [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
      (ψ : Space n × ℝ → ℝ) (hψ : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
      (hcs : HasCompactSupport ψ) (hbψ : tsupport ψ ⊆ {z | b < z.2})
      (hsub : tsupport ψ ⊆ euclideanBall r ×ˢ Ioi b) (hcont : Continuous ψ)
      (R : ℝ) (hRpos : 0 < R) (hcR : c < R),
      (∀ (hfit : tsupport ψ ⊆ continuation (ReferenceDomain.ofBall R hRpos) b)
        (z : Space n × ℝ) (hz : z ∈ continuation (ReferenceDomain.ofBall R hRpos) b),
        z.2 ≤ T →
        let ψR : ObstacleDatum (ReferenceDomain.ofBall R hRpos) b :=
          ⟨ψ, fun z => (hψ z).1, ⟨a, by rintro _ ⟨z, rfl⟩; exact (hψ z).2⟩, hcs, hfit⟩;
        balayage p A (ReferenceDomain.ofBall R hRpos) b ψR ⟨z, hz⟩ =
          wholeSpaceBalayage p A b ψ (fun z => (hψ z).1)
            ⟨a, by rintro _ ⟨z, rfl⟩; exact (hψ z).2⟩ hcs hbψ ⟨z, hz.2⟩) ∧
      (∀ (k : ℕ) (u : Space n × ℝ → ℝ) (Gu : Space n × ℝ → HilbertVec n)
        (P : HPath (euclideanBall (n := n) R) b T),
        IsReferencePenalty p A (exhaustionCylinder n R b T hRpos hbt) k ψ u Gu P →
        ContinuousOn u (euclideanBall R ×ˢ Icc b T) →
        ∀ z ∈ euclideanBall R ×ˢ Icc b T, c < spatialLength z.1 → u z = 0) ∧
      ∀ (R' : ℝ) (hcR' : R ≤ R') (k : ℕ) (u v : Space n × ℝ → ℝ)
        (Gu Gv : Space n × ℝ → HilbertVec n) (P : HPath (euclideanBall (n := n) R) b T)
        (P' : HPath (euclideanBall (n := n) R') b T)
        (hu : IsReferencePenalty p A (exhaustionCylinder n R b T hRpos hbt) k ψ u Gu P)
        (hv : IsReferencePenalty p A (exhaustionCylinder n R' b T
          (lt_of_lt_of_le hRpos hcR') hbt) k ψ v Gv P')
        (hucont : ContinuousOn u (euclideanBall R ×ˢ Icc b T))
        (hvcont : ContinuousOn v (euclideanBall R' ×ˢ Icc b T)),
        ∀ z ∈ euclideanBall R' ×ˢ Icc b T, v z = (Prod.fst ⁻¹' euclideanBall R).indicator u z := by
  obtain ⟨c, hrc, hexterior⟩ := exists_exteriorSupport hn p hp hp₂ ν Λ ν₁ b T hbt a ha r hr
  refine ⟨c, hrc, ?_⟩
  intro A _ ψ hψ hcs hbψ hsub hcont R hRpos hcR
  -- The obstacle may continue past T. Its compact support fits below a later
  -- reference top, and the rays on that reference still restrict to [b, T].
  obtain ⟨m, hm⟩ := hcs.bddAbove_image continuous_snd.continuousOn
  let S := max T m + 1
  have hbS : b < S := hbt.trans ((le_max_left T m).trans_lt (lt_add_one _))
  let datum (L : ℝ) (hL : 0 < L)
      (hfit : tsupport ψ ⊆ continuation (ReferenceDomain.ofBall L hL) b) :
      ObstacleDatum (ReferenceDomain.ofBall L hL) b :=
    ⟨ψ, fun z => (hψ z).1, ⟨a, by rintro _ ⟨z, rfl⟩; exact (hψ z).2⟩, hcs, hfit⟩
  have hfits (L : ℝ) (hL : 0 < L) (hcL : c < L) :
      tsupport ψ ⊆ continuation (ReferenceDomain.ofBall L hL) b := by
    intro z hz
    exact ⟨(hsub hz).1.trans (hrc.trans hcL), (hsub hz).2⟩
  have hsupp (L : ℝ) (hL : 0 < L) (hcL : c < L) :
      tsupport ψ ⊆ spaceTimeCylinder (euclideanBall L) b S := by
    intro z hz
    have h := hfits L hL hcL hz
    exact ⟨h.1, h.2, ((hm ⟨z, hz, rfl⟩).trans (le_max_right T m)).trans_lt (lt_add_one _)⟩
  have happrox (L : ℝ) (hL : 0 < L) (hcL : c < L) :=
    reference_penalty_approximation hn p hp ν Λ ν₁ A L hL b S T hbS hbt a ha.le
      (datum L hL (hfits L hL hcL)) hcont (fun z => (hψ z).2) (hsupp L hL hcL)
  obtain ⟨uR, GR, vR, hpenR, hvalR, hlimR⟩ := happrox R hRpos hcR
  have hcut (k : ℕ) (u : Space n × ℝ → ℝ) (Gu : Space n × ℝ → HilbertVec n)
      (P : HPath (euclideanBall (n := n) R) b T)
      (hu : IsReferencePenalty p A (exhaustionCylinder n R b T hRpos hbt) k ψ u Gu P)
      (huc : ContinuousOn u (euclideanBall R ×ˢ Icc b T)) :
      ∀ z ∈ euclideanBall R ×ˢ Icc b T, c < spatialLength z.1 → u z = 0 := by
    have hub : ∀ z ∈ euclideanBall R ×ˢ Icc b T, 0 ≤ u z ∧ u z ≤ a := by
      rcases k.eq_zero_or_pos with hk | hk
      · subst k
        have hae := Internal.penalty_slab_zero (ν := ν) (Λ := Λ) (reference_penalty_zero_slab hu)
          (Eventually.of_forall fun z => by simp [obstaclePenalty])
        have heq := eqOn_closedSlab_of_ae_eq (Analysis.isOpen_euclideanBall R) hbt
          hae huc continuousOn_const
        intro z hz
        rw [heq hz]
        exact ⟨le_rfl, ha.le⟩
      · let j : PositiveIndex := ⟨k, hk⟩
        obtain ⟨P₀, hpen, huc₀, hub⟩ := hpenR j
        have heq := reference_penalty_eqOn (ν := ν) (Λ := Λ) hpen hu huc₀ huc
        intro z hz
        rw [heq hz]
        exact hub z hz
    exact hexterior R hRpos hcR A ψ hψ hcs hbψ hsub k u Gu P hu huc hub
  have hagree (R' : ℝ) (hcR' : R ≤ R') (k : ℕ) (u v : Space n × ℝ → ℝ)
      (Gu Gv : Space n × ℝ → HilbertVec n)
      (P : HPath (euclideanBall (n := n) R) b T)
      (P' : HPath (euclideanBall (n := n) R') b T)
      (hu : IsReferencePenalty p A (exhaustionCylinder n R b T hRpos hbt) k ψ u Gu P)
      (hv : IsReferencePenalty p A (exhaustionCylinder n R' b T
        (lt_of_lt_of_le hRpos hcR') hbt) k ψ v Gv P')
      (huc : ContinuousOn u (euclideanBall R ×ˢ Icc b T))
      (hvc : ContinuousOn v (euclideanBall R' ×ˢ Icc b T)) :
      EqOn v ((Prod.fst ⁻¹' euclideanBall R).indicator u) (euclideanBall R' ×ˢ Icc b T) := by
    rcases hcR'.eq_or_lt with heq | hlt
    · subst R'
      intro z hz
      exact (reference_penalty_eqOn (ν := ν) (Λ := Λ) hu hv huc hvc hz).trans
        (indicator_of_mem (show z ∈ Prod.fst ⁻¹' euclideanBall R from hz.1) u).symm
    · have hsupport : tsupport ψ ⊆ euclideanBall c ×ˢ Ioi b :=
        hsub.trans (prod_mono (fun _ hx => lt_trans hx hrc) subset_rfl)
      obtain ⟨Pext, hext⟩ :=
        zeroCollarPenaltyExtension hn p hp hp₂ ν Λ ν₁ A b T hbt a ha ψ hψ hcs hbψ
          c (hr.trans hrc) R R' hsupport hcR hlt k u Gu P hu (hcut k u Gu P hu huc)
      exact reference_penalty_eqOn (ν := ν) (Λ := Λ) hext hv
        (continuousOn_zero_collar_indicator hcR huc (hcut k u Gu P hu huc) R') hvc
  refine ⟨?_, hcut, hagree⟩
  intro hfit z hz hzT
  show balayage p A (ReferenceDomain.ofBall R hRpos) b (datum R hRpos hfit) ⟨z, hz⟩ = _
  let I := {L : {L : ℝ // 0 < L} //
    tsupport ψ ⊆ continuation (ReferenceDomain.ofBall L.val L.property) b ∧
      z ∈ continuation (ReferenceDomain.ofBall L.val L.property) b}
  let ρ (L : I) := L.val.val
  let value (L : I) :=
    balayage p A (ReferenceDomain.ofBall (ρ L) L.val.property) b
      (datum (ρ L) L.val.property L.property.1) ⟨z, L.property.2⟩
  let baseValue := balayage p A (ReferenceDomain.ofBall R hRpos) b (datum R hRpos hfit) ⟨z, hz⟩
  have hbal (L : I) (hRL : R ≤ ρ L) : value L = baseValue := by
    obtain ⟨uL, gradL, vL, hpenL, hvalL, hlimL⟩ :=
      happrox (ρ L) L.val.property (hcR.trans_le hRL)
    have hzL : z ∈ euclideanBall (ρ L) ×ˢ Icc b T :=
      ⟨L.property.2.1, L.property.2.2.le, hzT⟩
    have hpoint (j : PositiveIndex) : uL j z = uR j z := by
      obtain ⟨P, hpR, hucR, _⟩ := hpenR j
      obtain ⟨P', hpL, hucL, _⟩ := hpenL j
      exact (hagree (ρ L) hRL j.val (uR j) (uL j) (GR j) (gradL j) P P' hpR hpL hucR hucL
        hzL).trans (indicator_of_mem (show z ∈ Prod.fst ⁻¹' euclideanBall R from hz.1) _)
    have hval : vL z = vR z := tendsto_nhds_unique (hlimL.tendsto_at L.property.2)
      ((hlimR.tendsto_at hz).congr fun j => (hpoint j).symm)
    exact (hvalL ⟨z, L.property.2⟩).symm.trans
      ((congrArg (fun x : ℝ => (x : EReal)) hval).trans (hvalR ⟨z, hz⟩))
  have hlim : Tendsto value (Filter.comap ρ atTop) (𝓝 _) :=
    (wholeSpaceExhaustion hn p hp hp₂ ν Λ ν₁ A a ha b ψ hψ hcs hbψ z hz.2).1
  have hconst : (fun _ : I => baseValue) =ᶠ[Filter.comap ρ atTop] value :=
    Filter.eventually_comap.mpr ((eventually_ge_atTop R).mono fun _ hL L hρ =>
      (hbal L (hL.trans hρ.ge)).symm)
  let : (Filter.comap ρ atTop).NeBot := Filter.comap_neBot fun s hs => by
    obtain ⟨M, hM⟩ := eventually_atTop.mp hs
    obtain ⟨L, hL⟩ := exists_admissible_radius_ge hcs hbψ hz.2 M
    exact ⟨L, hM (ρ L) hL⟩
  exact tendsto_nhds_unique ((tendsto_const_nhds (x := baseValue)).congr' hconst) hlim

end FiniteHorizon

section WholeSpaceApplication

open MeasureTheory FunctionSpaces FunctionSpaces.Evolution PParabolic.Coefficient.Internal
open Equation.Internal.LocalEnergy.Weak.Raw (HasEnergyOnOpen)

private theorem compact_subset_large_ball (C : Set (Space n × ℝ)) (hC : IsCompact C)
    (s : ℝ) : ∃ L : ℝ, s < L ∧ C ⊆ Prod.fst ⁻¹' euclideanBall L := by
  obtain ⟨m, hm⟩ := hC.bddAbove_image
    (Analysis.continuous_spatialLength.comp continuous_fst).continuousOn
  exact ⟨max s m + 1, (le_max_left _ _).trans_lt (lt_add_one _), fun z hz =>
    (hm ⟨z, hz, rfl⟩).trans_lt ((le_max_right _ _).trans_lt (lt_add_one _))⟩

private theorem ray_reference_penalty_on_top
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Q : ReferenceCylinder n) (a : ℝ) (ha : 0 ≤ a)
    (ψ : ObstacleDatum Q.domain Q.bottom) (hψ : Continuous ψ.function)
    (hψa : ∀ z, ψ.function z ≤ a) (hs : tsupport ψ.function ⊆ cylinder Q)
    (k : PositiveIndex) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (hu : HasPenaltyRay p A Q ψ k u G) :
    ∃ (w : Space n × ℝ → ℝ) (P : HPath Q.domain.carrier Q.bottom Q.top),
      w =ᵐ[volume.restrict (cylinder Q)] u ∧
      IsReferencePenalty p A Q k.val ψ.function w G P ∧
      ContinuousOn w (Q.domain.carrier ×ˢ Icc Q.bottom Q.top) := by
  obtain ⟨w, hw, hwclosed, hwbound, hwSlice⟩ :=
    penaltyClosedHorizonContinuity hn p hp ν Λ ν₁ A Q a ha ψ hψ hψa hs k u G hu _ Q.bottom_lt_top
  have hb (z) (hz : z ∈ Q.domain.carrier ×ˢ Icc Q.bottom Q.top) :=
    hwbound z ⟨subset_closure hz.1, hz.2⟩
  have hslab := hu Q.top Q.bottom_lt_top
  have hwu : w =ᵐ[volume.restrict (spaceTimeCylinder Q.domain.carrier Q.bottom Q.top)] u := hw
  have hf : penaltySource k ψ.function u =ᵐ[volume.restrict (cylinder Q)]
      penaltySource k ψ.function w :=
    hwu.mono fun z hz => by simp only [penaltySource, hz]
  obtain ⟨he, hlat, _⟩ := Internal.penalty_slab_congr (ν := ν) (Λ := Λ) hslab hwu.symm .rfl hf
  let P := hslab.2.2.choose
  have hP := hslab.2.2.choose_spec
  refine ⟨w, P, hw, ⟨he, ?_, hlat, hP.1, hwSlice P hP.2⟩,
    hwclosed.1.mono (prod_mono subset_closure subset_rfl)⟩
  · apply Internal.energy_of_zero_lateral p Q.domain (ν := ν) (Λ := Λ) he hlat a
    filter_upwards [ae_restrict_mem (isOpen_cylinder Q).measurableSet] with z hz
    have hz' := hb z ⟨hz.1, Ioo_subset_Icc_self hz.2⟩
    exact (abs_of_nonneg hz'.1).trans_le hz'.2

private theorem whole_space_weak_of_ball_extensions {p : Exponent} {A : StructureOperator n}
    {ν Λ : ℝ} [IsPStructure p ν Λ A] {b T R : ℝ}
    {u f : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hu : AEStronglyMeasurable u (volume.restrict (spaceTimeCylinder univ b T)))
    (hG : AEStronglyMeasurable G (volume.restrict (spaceTimeCylinder univ b T)))
    (hf : MemLp f ⊤ (volume.restrict (spaceTimeCylinder univ b T)))
    (hball : ∀ L > R, Coefficient.IsWeakSolutionWith p A
      (spaceTimeCylinder (euclideanBall L) b T) u G f) :
    Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder univ b T) u G f := by
  let V := spaceTimeCylinder (univ : Set (Space n)) b T
  have hraw : HasEnergyOnOpen p V u G := by
    refine ⟨hu, hG, ?_⟩
    intro E hE hc s t hst hsub
    obtain ⟨L, hL, hfit⟩ := compact_subset_large_ball _ (hc.prod isCompact_Icc) R
    exact (hball L hL).1.rawEnergy.2.2 E hE hc s t hst
      (fun z hz => ⟨hfit hz, (hsub hz).2⟩)
  refine ⟨WeakData.of_rawEnergy (ν := ν) (Λ := Λ) (isOpen_univ.prod isOpen_Ioo) hraw hf, ?_⟩
  intro φ
  obtain ⟨L, hL, hfit⟩ := compact_subset_large_ball _ φ.property.2.1.isCompact R
  let W := spaceTimeCylinder (euclideanBall (n := n) L) b T
  have hWV : W ⊆ V := prod_mono (subset_univ _) subset_rfl
  let φ' : Analysis.smoothTestSubmodule W :=
    ⟨φ.val, φ.property.1, φ.property.2.1, fun _ hz => ⟨hfit hz, (φ.property.2.2 hz).2⟩⟩
  have he : smoothTestOfSubset hWV φ' = φ := Subtype.ext rfl
  rw [← he, ← integral_weakIntegrand_of_subset hWV, ← integral_source_of_subset hWV]
  exact (hball L hL).2 φ'

end WholeSpaceApplication

end PParabolic.Coefficient.Internal

namespace PParabolic.Coefficient

open MeasureTheory FunctionSpaces FunctionSpaces.Evolution PParabolic.Coefficient.Internal
open PParabolic.Coefficient.Internal (compact_subset_large_ball ray_reference_penalty_on_top whole_space_weak_of_ball_extensions
  exists_penaltyFiniteHorizonStabilization exhaustionCylinder zeroCollarPenaltyExtension
  IsReferencePenalty)

/-- A common interior support radius gives the original-law whole-space
penalties and equality of their zero extensions on the prescribed horizon. -/
theorem _root_.PParabolic.Coefficient.Internal.penaltyWholeSpaceApplication
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val) (ν Λ : ℝ)
    (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (K : Set (Space n × ℝ)) (hK : IsCompact K) (a b T : ℝ) (ha : 0 ≤ a) (hT : b < T)
    (hKtime : K ⊆ (univ : Set (Space n)) ×ˢ Ioo b T) :
    ∃ R₀ R : ℝ, 0 < R₀ ∧ R₀ < R ∧ K ⊆ spaceTimeCylinder (euclideanBall R₀) b T ∧
      ∀ (R' : ℝ) (hR' : 0 < R'), R ≤ R' →
        ∀ (ψ : ObstacleDatum (ReferenceDomain.ofBall R' hR') b),
          Continuous ψ.function → tsupport ψ.function ⊆ K → (∀ z, ψ.function z ≤ a) →
          ∀ (k : PositiveIndex) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
            HasPenaltyRay p A ⟨ReferenceDomain.ofBall R' hR', b, T, hT⟩ ψ k u G →
            (∀ᵐ z ∂volume.restrict (spaceTimeCylinder (euclideanBall R') b T),
              z ∉ spaceTimeCylinder (euclideanBall R₀) b T → u z = 0) ∧
            IsWeakSolutionWith p A (spaceTimeCylinder univ b T)
              ((spaceTimeCylinder (euclideanBall R') b T).indicator u)
              ((spaceTimeCylinder (euclideanBall R') b T).indicator G)
              (penaltySource k ψ.function ((spaceTimeCylinder (euclideanBall R') b T).indicator u)) ∧
            ∀ (R'' : ℝ) (hR'' : 0 < R''), R ≤ R'' →
              ∀ (ψ' : ObstacleDatum (ReferenceDomain.ofBall R'' hR'') b), ψ'.function = ψ.function →
                ∀ (v : Space n × ℝ → ℝ) (J : Space n × ℝ → HilbertVec n),
                  HasPenaltyRay p A ⟨ReferenceDomain.ofBall R'' hR'', b, T, hT⟩ ψ' k v J →
                  (spaceTimeCylinder (euclideanBall R') b T).indicator u
                    =ᵐ[volume.restrict (spaceTimeCylinder univ b T)]
                      (spaceTimeCylinder (euclideanBall R'') b T).indicator v := by
  let hpW : IsWienerExponent n p := Or.inr hp
  obtain ⟨r, hr, hKr⟩ := compact_subset_large_ball K hK 0
  let a' := a + 1
  have ha' : 0 < a' := by dsimp [a']; linarith
  obtain ⟨c, hrc, hstab⟩ :=
    exists_penaltyFiniteHorizonStabilization hn p hpW hp ν Λ ν₁ b T hT a' ha' r hr
  let R₀ := c + 1
  let R := R₀ + 1
  have hc₀ : c < R₀ := lt_add_one c
  have h₀R : R₀ < R := lt_add_one R₀
  refine ⟨R₀, R, hr.trans (hrc.trans hc₀), h₀R, ?_, ?_⟩
  · exact fun z hz => ⟨(hKr hz).trans (hrc.trans hc₀), (hKtime hz).2⟩
  intro R' hR' hLR ψ hψ hs hψa k u G hu
  let U := spaceTimeCylinder (euclideanBall (n := n) R') b T
  let V := spaceTimeCylinder (univ : Set (Space n)) b T
  have hU : IsOpen U := (Analysis.isOpen_euclideanBall R').prod isOpen_Ioo
  have hV : IsOpen V := isOpen_univ.prod isOpen_Ioo
  have hfit : tsupport ψ.function ⊆ U := fun z hz =>
    ⟨(hKr (hs hz)).trans (hrc.trans (hc₀.trans (h₀R.trans_le hLR))), (hKtime (hs hz)).2⟩
  have hbψ : tsupport ψ.function ⊆ {z | b < z.2} := fun z hz => (hfit hz).2.1
  have hsub : tsupport ψ.function ⊆ euclideanBall r ×ˢ Ioi b :=
    fun z hz => ⟨hKr (hs hz), hbψ hz⟩
  have hbnd (z) : 0 ≤ ψ.function z ∧ ψ.function z ≤ a' :=
    ⟨ψ.nonneg z, (hψa z).trans (lt_add_one a).le⟩
  have hcR' : c < R' := hc₀.trans (h₀R.trans_le hLR)
  obtain ⟨w, P, hwu, hw, hwc⟩ :=
    ray_reference_penalty_on_top hn p hpW ν Λ ν₁ A (exhaustionCylinder n R' b T hR' hT)
      a' ha'.le ψ hψ (fun z => (hbnd z).2) hfit k u G hu
  have hcut := (hstab A ψ.function hbnd ψ.compactSupport hbψ hsub hψ R' hR' hcR').2.1
    k.val w G P hw hwc
  have hvanish :
      ∀ᵐ z ∂volume.restrict U, z ∉ spaceTimeCylinder (euclideanBall R₀) b T → u z = 0 := by
    filter_upwards [hwu, ae_restrict_mem hU.measurableSet] with z hz hzU hz₀
    rw [← hz]
    exact hcut z ⟨hzU.1, Ioo_subset_Icc_self hzU.2⟩
      (hc₀.trans_le (le_of_not_gt fun hm => hz₀ ⟨hm, hzU.2⟩))
  have hind : U.indicator w =ᵐ[volume] U.indicator u :=
    (ae_eq_restrict_iff_indicator_ae_eq hU.measurableSet).mp hwu
  have hmask {X : Type} [Zero X] (g : Space n × ℝ → X) {z : Space n × ℝ}
      (hz : z ∈ V) : (Prod.fst ⁻¹' euclideanBall R').indicator g z = U.indicator g z := by
    by_cases h : z.1 ∈ euclideanBall R'
    · rw [indicator_of_mem (show z ∈ Prod.fst ⁻¹' euclideanBall R' from h),
        indicator_of_mem (show z ∈ U from ⟨h, hz.2⟩)]
    · rw [indicator_of_notMem (show z ∉ Prod.fst ⁻¹' euclideanBall R' from h),
        indicator_of_notMem (show z ∉ U from fun hzU => h hzU.1)]
  have hext (L : ℝ) (hL : R' < L) :
      Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder (euclideanBall L) b T)
        (U.indicator u) (U.indicator G) (penaltySource k ψ.function (U.indicator u)) := by
    have hsc : tsupport ψ.function ⊆ euclideanBall c ×ˢ Ioi b :=
      hsub.trans (prod_mono (fun _ hz => lt_trans hz hrc) subset_rfl)
    obtain ⟨_, hpen⟩ :=
      zeroCollarPenaltyExtension hn p hpW hp ν Λ ν₁ A b T hT a' ha' ψ.function hbnd
        ψ.compactSupport hbψ c (hr.trans hrc) R' L hsc hcR' hL k.val w G P hw hcut
    let W := spaceTimeCylinder (euclideanBall (n := n) L) b T
    have hW : IsOpen W := (Analysis.isOpen_euclideanBall L).prod isOpen_Ioo
    have hm : W ⊆ V := prod_mono (subset_univ _) subset_rfl
    have hval : (Prod.fst ⁻¹' euclideanBall R').indicator w =ᵐ[volume.restrict W] U.indicator u := by
      filter_upwards [ae_restrict_mem hW.measurableSet, ae_mono Measure.restrict_le_self hind]
        with z hz hz'
      exact (hmask w (hm hz)).trans hz'
    exact Internal.penalty_weak_congr (ν := ν) (Λ := Λ) hpen.1 hval
      ((ae_restrict_mem hW.measurableSet).mono fun _ hz => hmask G (hm hz))
      (hval.mono fun z hz => by
        change (k.val : ℝ) * max (ψ.function z - _) 0 = (k.val : ℝ) * max (ψ.function z - _) 0
        rw [hz])
  have hdata : WeakData p A U u G (penaltySource k ψ.function u) := (hu T hT).1.1
  have hraw := hdata.rawEnergy
  have hsrc : U.indicator (penaltySource k ψ.function u) =ᵐ[volume.restrict V]
      penaltySource k ψ.function (U.indicator u) := by
    filter_upwards [ae_restrict_mem hV.measurableSet] with z _
    by_cases hzU : z ∈ U
    · simp [penaltySource, indicator_of_mem hzU]
    · have hψ₀ := image_eq_zero_of_notMem_tsupport (fun hz => hzU (hfit hz))
      simp [penaltySource, indicator_of_notMem hzU, hψ₀]
  refine ⟨hvanish, whole_space_weak_of_ball_extensions (ν := ν) (Λ := Λ)
    ((aestronglyMeasurable_indicator_iff hU.measurableSet).mpr hraw.1).restrict
    ((aestronglyMeasurable_indicator_iff hU.measurableSet).mpr hraw.2.1).restrict
    ((((memLp_indicator_iff_restrict hU.measurableSet.nullMeasurableSet).mpr hdata.source_memLp).restrict V).ae_eq hsrc)
    hext, ?_⟩
  intro R'' hR'' hLR'' ψ' hψ' v J hv
  let W := spaceTimeCylinder (euclideanBall (n := n) R'') b T
  have hW : IsOpen W := (Analysis.isOpen_euclideanBall R'').prod isOpen_Ioo
  have hcR'' : c < R'' := hc₀.trans (h₀R.trans_le hLR'')
  have hfit' : tsupport ψ'.function ⊆ W := by
    rw [hψ']
    exact fun z hz => ⟨(hsub hz).1.trans (hrc.trans hcR''), (hfit hz).2⟩
  obtain ⟨w', P', hwv, hw', hwc'⟩ :=
    ray_reference_penalty_on_top hn p hpW ν Λ ν₁ A (exhaustionCylinder n R'' b T hR'' hT)
      a' ha'.le ψ' (by rwa [hψ']) (by rw [hψ']; exact fun z => (hbnd z).2) hfit' k v J hv
  rw [hψ'] at hw'
  have hind' : W.indicator w' =ᵐ[volume] W.indicator v :=
    (ae_eq_restrict_iff_indicator_ae_eq hW.measurableSet).mp hwv
  have hcompare :
      ∀ (L M : ℝ) (hL : 0 < L) (hM : 0 < M), c < L → L ≤ M →
      ∀ (vL vM : Space n × ℝ → ℝ) (gradL gradM : Space n × ℝ → HilbertVec n)
        (PL : HPath (euclideanBall (n := n) L) b T) (PM : HPath (euclideanBall (n := n) M) b T),
        IsReferencePenalty p A (exhaustionCylinder n L b T hL hT) k.val ψ.function vL gradL PL →
        IsReferencePenalty p A (exhaustionCylinder n M b T hM hT) k.val ψ.function vM gradM PM →
        ContinuousOn vL (euclideanBall L ×ˢ Icc b T) →
        ContinuousOn vM (euclideanBall M ×ˢ Icc b T) →
        (spaceTimeCylinder (euclideanBall L) b T).indicator vL =
          (spaceTimeCylinder (euclideanBall M) b T).indicator vM := by
    intro L M hL hM hcL hLM vL vM gradL gradM PL PM hpenL hpenM hcontL hcontM
    have hagree := (hstab A ψ.function hbnd ψ.compactSupport hbψ hsub hψ L hL hcL).2.2
      M hLM k.val vL vM gradL gradM PL PM hpenL hpenM hcontL hcontM
    funext z
    by_cases hzM : z ∈ spaceTimeCylinder (euclideanBall M) b T
    · rw [indicator_of_mem hzM, hagree z ⟨hzM.1, Ioo_subset_Icc_self hzM.2⟩]
      by_cases hzL : z.1 ∈ euclideanBall L
      · rw [indicator_of_mem (show z ∈ spaceTimeCylinder (euclideanBall L) b T from ⟨hzL, hzM.2⟩),
          indicator_of_mem (show z ∈ Prod.fst ⁻¹' euclideanBall L from hzL)]
      · rw [indicator_of_notMem (show z ∉ spaceTimeCylinder (euclideanBall L) b T from
            fun hz => hzL hz.1),
          indicator_of_notMem (show z ∉ Prod.fst ⁻¹' euclideanBall L from hzL)]
    · rw [indicator_of_notMem hzM, indicator_of_notMem (show
        z ∉ spaceTimeCylinder (euclideanBall L) b T from fun hz => hzM ⟨hz.1.trans_le hLM, hz.2⟩)]
  have heq : U.indicator w = W.indicator w' := by
    rcases le_total R' R'' with h | h
    · exact hcompare R' R'' hR' hR'' hcR' h w w' G J P P' hw hw' hwc hwc'
    · exact (hcompare R'' R' hR'' hR' hcR'' h w' w J G P' P hw' hw hwc' hwc).symm
  exact ae_mono Measure.restrict_le_self (hind.symm.trans (heq ▸ hind'))

end PParabolic.Coefficient

namespace PParabolic.Coefficient.Internal

open MeasureTheory PParabolic.Coefficient.Internal
variable {n : ℕ}
open scoped ENNReal

open Analysis.Comparison (lowerRegularization)
open Analysis.LocalEnergy.Singular.Lower (essLiminf_congr_ae)

private theorem compact_reduction_eq_ess_liminf
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (d : CapacityDatum n)
    (w : Space n × ℝ → ℝ)
    (hw : ∀ z : continuation d.domain d.bottom,
      (w z.val : EReal) = continuationReduction p A d z)
    (V : Set (Space n × ℝ)) (hV : IsOpen V) (hVU : V ⊆ continuation d.domain d.bottom)
    (z : V) :
    continuationReduction p A d ⟨z.val, hVU z.property⟩ = essLiminf V w z := by
  obtain ⟨u, hu, hs⟩ := Internal.boundedBalayageRealComparison hn p hp ν Λ ν₁ A d.domain d.bottom
    (compactObstacle d) d.height d.height_pos.le
    (indicator_le_self' (fun _ _ => d.height_pos.le))
  have hb := Internal.capacity_locallyBounded (fun y hy => (hu ⟨y, hy⟩).2)
  have hc := Internal.pointwiseCanonical hn p hp ν Λ ν₁ A _
    (isOpen_continuation _ _) u hb hs
  have heq : u =ᵐ[volume.restrict V] w :=
    (ae_restrict_mem hV.measurableSet).mono fun y hy => EReal.coe_injective
      ((hu ⟨y, hVU hy⟩).1.trans (hw ⟨y, hVU hy⟩).symm)
  exact (hu ⟨z.val, hVU z.property⟩).1.symm.trans
    ((hc ⟨z.val, hVU z.property⟩).trans
      ((Internal.capacity_essLiminf_restrict hV hVU u z).trans (essLiminf_congr_ae V heq z)))

private def compactBallDatum (R : ℝ) (hR : 0 < R) (a : ℝ) (ha : 0 < a)
    (b S : ℝ) (hb : b < S) (K : Set (Space n × ℝ)) (hK : IsCompact K)
    (hs : K ⊆ spaceTimeCylinder (euclideanBall R) b S) : CapacityDatum n :=
  ⟨exhaustionCylinder n R b S hR hb, a, K, ha, hK, hs⟩

private theorem continuation_reduction_eq_of_data {p : Exponent} {A : StructureOperator n}
    (d e : CapacityDatum n) (hD : d.domain = e.domain) (hb : d.bottom = e.bottom)
    (hK : d.compactSet = e.compactSet) (ha : d.height = e.height)
    (z : Space n × ℝ) (hz : z ∈ continuation d.domain d.bottom)
    (hz' : z ∈ continuation e.domain e.bottom) :
    continuationReduction p A d ⟨z, hz⟩ = continuationReduction p A e ⟨z, hz'⟩ := by
  change lowerRegularization (continuation d.domain d.bottom)
      (pointwiseReduction p A (continuation d.domain d.bottom)
        (d.compactSet.indicator fun _ => d.height)) z =
    lowerRegularization (continuation e.domain e.bottom)
      (pointwiseReduction p A (continuation e.domain e.bottom)
        (e.compactSet.indicator fun _ => e.height)) z
  rw [hD, hb, hK, ha]

/-- At each open horizon the same family of compact outer obstacles may be
placed in every larger ball. The full essential lower representatives agree
on the common open slab. -/
private theorem exists_compact_reduction_stabilization
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p) (hp₂ : 2 < p.val)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (a : ℝ) (ha : 0 < a)
    (b S H : ℝ) (hb : b < S) (hbH : b < H) (r : ℝ) (hr : 0 < r) :
    ∃ c : ℝ, r < c ∧ ∀ (A : StructureOperator n)
      [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
      (K : Set (Space n × ℝ)) (hK : IsCompact K) (hs : K ⊆ euclideanBall r ×ˢ Ioo b S)
      (R : ℝ) (hR : 0 < R), c < R → ∀ (d : CapacityDatum n),
      d.domain = ReferenceDomain.ofBall R hR → d.bottom = b → d.height = a → d.compactSet = K →
      ∀ z : continuation d.domain d.bottom, z.val.2 < H → ∀ hz : b < z.val.2,
        continuationReduction p A d z =
          wholeSpaceCompactBalayage p A b K hK (fun _ hy => (hs hy).2.1) a ha ⟨z.val, hz⟩ := by
  obtain ⟨c, hrc, hstab⟩ :=
    exists_penaltyFiniteHorizonStabilization hn p hp hp₂ ν Λ ν₁ b H hbH a ha r hr
  refine ⟨c, hrc, ?_⟩
  intro A _ K hK hs R hR hcR d hD hb' ha' hK' z hzH hzb
  let d₀ := compactBallDatum r hr a ha b S hb K hK hs
  obtain ⟨ψ₀, N, hf, hsmooth, _⟩ := generalOuterObstacles d₀
  have hlarge (L : ℝ) (hcL : c < L) :
      spaceTimeCylinder (euclideanBall (n := n) r) b S ⊆
        spaceTimeCylinder (euclideanBall L) b S :=
    prod_mono (fun _ hz => lt_trans hz (hrc.trans hcL)) subset_rfl
  let dL (L : ℝ) (hL : 0 < L) (hcL : c < L) :=
    compactBallDatum L hL a ha b S hb K hK (hs.trans (hlarge L hcL))
  let ψ (L : ℝ) (hL : 0 < L) (hcL : c < L) (j : ℕ) :
      ObstacleDatum (dL L hL hcL).domain b :=
    { ψ₀ j with support_subset := fun z hz =>
        ⟨(hlarge L hcL ((hf.2.2.1 j).2.2.1 ((hf.2.2.1 j).2.2.2.1 hz))).1,
          ((ψ₀ j).support_subset hz).2⟩ }
  have hfamily (L : ℝ) (hL : 0 < L) (hcL : c < L) :
      IsOuterObstacleFamily (dL L hL hcL) (ψ L hL hcL) N := by
    refine ⟨hf.1, hf.2.1, fun j => ?_, hf.2.2.2⟩
    obtain ⟨hNj, hKNj, hNjQ, hψNj, hψb⟩ := hf.2.2.1 j
    exact ⟨hNj, hKNj, hNjQ.trans (hlarge L hcL), hψNj, hψb⟩
  have hseq (L : ℝ) (hL : 0 < L) (hcL : c < L) :
      ∃ (v : ℕ → Space n × ℝ → ℝ) (w : Space n × ℝ → ℝ),
        (∀ j, IsObstaclePotential p A (dL L hL hcL).toReferenceCylinder (ψ L hL hcL j) (v j)) ∧
        (∀ y : continuation (ReferenceDomain.ofBall L hL) b,
          (w y.val : EReal) = continuationReduction p A (dL L hL hcL) y) ∧
        (∀ᵐ y ∂volume.restrict (continuation (ReferenceDomain.ofBall L hL) b),
          Tendsto (fun j => v j y) atTop (𝓝 (w y))) := by
    have hcψ (j : ℕ) : Continuous (ψ L hL hcL j).function := (hsmooth j).1.continuous
    have hv (j : ℕ) : ∃ (v : Space n × ℝ → ℝ)
        (μ : Measure (continuation (ReferenceDomain.ofBall L hL) b)),
        IsObstaclePotential p A (dL L hL hcL).toReferenceCylinder (ψ L hL hcL j) v ∧
        IsRieszMeasure p A _ v μ := by
      obtain ⟨_, _, _, _, _, v, μ, hval, _, _, hμ, _, _⟩ :=
        penaltyApproximation hn p hp ν Λ ν₁ A (dL L hL hcL).toReferenceCylinder a ha.le
          (ψ L hL hcL j) (hcψ j) (fun y => ((hf.2.2.1 j).2.2.2.2 y).1)
          ((hf.2.2.1 j).2.2.2.1.trans ((hf.2.2.1 j).2.2.1.trans (hlarge L hcL)))
      exact ⟨v, μ, hval, hμ⟩
    choose v μ hv using hv
    obtain ⟨w, _, hw, _, hlim, _⟩ := outerObstacleConvergence hn p hp ν Λ ν₁ A
      (dL L hL hcL) (ψ L hL hcL) N (hfamily L hL hcL) hcψ v μ hv
    exact ⟨v, w, fun j => (hv j).1, hw, hlim⟩
  have hballEq (L M : ℝ) (hL : 0 < L) (hM : 0 < M) (hcL : c < L)
      (hcM : c < M) (hLM : L ≤ M) (y : Space n × ℝ)
      (hy : y ∈ continuation (ReferenceDomain.ofBall L hL) b) (hyH : y.2 < H) :
      continuationReduction p A (dL L hL hcL) ⟨y, hy⟩ =
        continuationReduction p A (dL M hM hcM) ⟨y, hy.1.trans_le hLM, hy.2⟩ := by
    let V := spaceTimeCylinder (euclideanBall (n := n) L) b H
    have hV : IsOpen V := (Analysis.isOpen_euclideanBall L).prod isOpen_Ioo
    have hVL : V ⊆ continuation (ReferenceDomain.ofBall L hL) b :=
      fun _ hy => ⟨hy.1, hy.2.1⟩
    have hVM : V ⊆ continuation (ReferenceDomain.ofBall M hM) b :=
      fun _ hy => ⟨hy.1.trans_le hLM, hy.2.1⟩
    obtain ⟨vL, wL, hvL, hwL, hlimL⟩ := hseq L hL hcL
    obtain ⟨vM, wM, hvM, hwM, hlimM⟩ := hseq M hM hcM
    have hvEq (j : ℕ) (x : V) : vL j x.val = vM j x.val := by
      let g := (ψ₀ j).function
      have hgb (x) : 0 ≤ g x ∧ g x ≤ a :=
        ⟨(ψ₀ j).nonneg x, ((hf.2.2.1 j).2.2.2.2 x).1⟩
      have hgs : tsupport g ⊆ euclideanBall r ×ˢ Ioi b := fun _ hz =>
        (ψ₀ j).support_subset hz
      have hgbot : tsupport g ⊆ {x | b < x.2} := fun _ hz => (hgs hz).2
      have hval (B : ℝ) (hB : 0 < B) (hcB : c < B)
          (hxB : x.val ∈ continuation (ReferenceDomain.ofBall B hB) b) :=
        (hstab A g hgb (ψ₀ j).compactSupport hgbot hgs (hsmooth j).1.continuous
          B hB hcB).1 (ψ B hB hcB j).support_subset x.val hxB x.property.2.2.le
      apply EReal.coe_injective
      exact ((hvL j ⟨x.val, hVL x.property⟩).trans (hval L hL hcL (hVL x.property))).trans
        ((hvM j ⟨x.val, hVM x.property⟩).trans (hval M hM hcM (hVM x.property))).symm
    have heq : wL =ᵐ[volume.restrict V] wM := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hVL hlimL,
        ae_restrict_of_ae_restrict_of_subset hVM hlimM, ae_restrict_mem hV.measurableSet]
        with x hxL hxM hx
      exact tendsto_nhds_unique hxL (hxM.congr fun j => (hvEq j ⟨x, hx⟩).symm)
    let yV : V := ⟨y, hy.1, hy.2, hyH⟩
    rw [compact_reduction_eq_ess_liminf hn p hp ν Λ ν₁ A _ wL hwL V hV hVL yV,
      compact_reduction_eq_ess_liminf hn p hp ν Λ ν₁ A _ wM hwM V hV hVM yV]
    exact essLiminf_congr_ae V heq yV
  have hzR : z.val ∈ continuation (ReferenceDomain.ofBall R hR) b := (hD ▸ hb' ▸ z.property)
  rw [continuation_reduction_eq_of_data d (dL R hR hcR) hD hb' hK' ha' z.val z.property hzR]
  unfold wholeSpaceCompactBalayage wholeSpaceBalayage
  let g := K.indicator (fun _ => a)
  have hg : tsupport g ⊆ K := closure_minimal Set.support_indicator_subset hK.isClosed
  have hgR : tsupport g ⊆ continuation (ReferenceDomain.ofBall R hR) b := fun _ hx =>
    ⟨(hs (hg hx)).1.trans (hrc.trans hcR), (hs (hg hx)).2.1⟩
  apply le_antisymm
  · exact le_iSup_of_le ⟨⟨R, hR⟩, hgR, hzR⟩ le_rfl
  · apply iSup_le
    intro L
    let M := max R L.val.val
    have hRM : R ≤ M := le_max_left _ _
    have hLM : L.val.val ≤ M := le_max_right _ _
    have hcM := hcR.trans_le hRM
    have hM := hR.trans_le hRM
    have hzM : z.val ∈ continuation (ReferenceDomain.ofBall M hM) b :=
      ⟨hzR.1.trans_le hRM, hzR.2⟩
    have hmon := regularizedReduction_le_of_subset (p := p) (A := A)
      (isOpen_continuation (ReferenceDomain.ofBall L.val.val L.val.property) b)
      (show continuation (ReferenceDomain.ofBall L.val.val L.val.property) b ⊆
        continuation (ReferenceDomain.ofBall M hM) b from
        prod_mono (fun _ hy => lt_of_lt_of_le hy hLM) subset_rfl)
      (ψ := g) (φ := g) (fun _ _ => le_rfl) z.val
    exact hmon.trans_eq ((hballEq R M hR hM hcR hcM hRM z.val hzR hzH).symm)

private theorem comap_inclusion_mass {V U K : Set (Space n × ℝ)} (hV : IsOpen V)
    (hVU : V ⊆ U) (hK : K ⊆ V) (μ : Measure U) :
    μ.comap (Set.inclusion hVU) (Subtype.val ⁻¹' K) = μ (Subtype.val ⁻¹' K) := by
  have hi : Topology.IsOpenEmbedding (Set.inclusion hVU) :=
    .inclusion hVU (hV.preimage continuous_subtype_val)
  rw [hi.measurableEmbedding.comap_apply]
  congr 1
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hx
    exact ⟨⟨x.val, hK hx⟩, hx, Subtype.ext rfl⟩

set_option linter.unusedVariables false in
/-- Stabilize compact values through the prescribed horizon and the total
Riesz mass on a slab that already contains the compact source. -/
theorem _root_.PParabolic.Coefficient.Internal.exists_compactFiniteHorizonStabilization
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p) (hp₂ : 2 < p.val)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (a : ℝ) (ha : 0 < a) (b Tsrc T : ℝ)
    (hb : b < Tsrc) (hT : Tsrc ≤ T) (r : ℝ) (hr : 0 < r) :
    ∃ Rvalue Rmass : ℝ, r < Rvalue ∧ r < Rmass ∧ ∀ (A : StructureOperator n)
      [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
      (K : Set (Space n × ℝ)) (hK : IsCompact K) (hs : K ⊆ euclideanBall r ×ˢ Ioo b Tsrc),
      (∀ (R : ℝ) (hR : 0 < R) (hlarge : Rvalue < R) (d : PParabolic.Coefficient.CapacityDatum n),
        d.domain = ReferenceDomain.ofBall R hR → d.bottom = b → d.height = a → d.compactSet = K →
        ∀ z : continuation d.domain d.bottom, z.val.2 ≤ T → ∀ hz : b < z.val.2,
          (PParabolic.Coefficient.compactPotential hn p hp ν Λ ν₁ A d z : EReal) =
            wholeSpaceCompactBalayage p A b K hK (fun y hy => (hs hy).2.1) a ha ⟨z.val,hz⟩) ∧
      ∃ m : ℝ, IsWholeSpaceCompactCapacity p A b K a m ∧
        ∀ (R : ℝ) (hR : 0 < R) (hlarge : Rmass < R) (d : PParabolic.Coefficient.CapacityDatum n),
          d.domain = ReferenceDomain.ofBall R hR → d.bottom = b → Tsrc ≤ d.top → d.height = a →
          d.compactSet = K → PParabolic.Coefficient.parabolicCapacity hn p hp ν Λ ν₁ A d = m ∧
          ∃ (μ : Measure (continuation d.domain d.bottom)), IsContinuationMeasure p A d μ ∧
            μ.support ⊆ Subtype.val ⁻¹' K ∧ μ (Subtype.val ⁻¹' K) = ENNReal.ofReal m := by
  obtain ⟨Rvalue, hrv, hvalue⟩ :=
    exists_compact_reduction_stabilization hn p hp hp₂ ν Λ ν₁ a ha b Tsrc (T + 1)
      hb (hb.trans (hT.trans_lt (lt_add_one T))) r hr
  obtain ⟨Rmass, hrm, hmass⟩ :=
    exists_compact_reduction_stabilization hn p hp hp₂ ν Λ ν₁ a ha b Tsrc Tsrc hb hb r hr
  refine ⟨Rvalue, Rmass, hrv, hrm, ?_⟩
  intro A _ K hK hs
  refine ⟨?_, ?_⟩
  · intro R hR hlarge d hD hb' ha' hK' z hz hz'
    exact (compactPotentialFormula hn p hp ν Λ ν₁ A d z).1.trans
      (hvalue A K hK hs R hR hlarge d hD hb' ha' hK' z (hz.trans_lt (lt_add_one T)) hz')
  let datum (R : ℝ) (hR : 0 < R) (hlarge : Rmass < R) :=
    compactBallDatum R hR a ha b Tsrc hb K hK
      (hs.trans (prod_mono (fun _ hz => lt_trans hz (hrm.trans hlarge)) subset_rfl))
  let L := Rmass + 1
  have hL : Rmass < L := lt_add_one _
  let hLp := hr.trans (hrm.trans hL)
  let dL := datum L hLp hL
  let m := Coefficient.parabolicCapacity hn p hp ν Λ ν₁ A dL
  obtain ⟨hm, _, μL, uL, huL, hμL, _, _, hmassL⟩ :=
    (Coefficient.parabolicCapacity_characterization hn p hp ν Λ ν₁ A dL m).2 rfl
  have hstable (R : ℝ) (hR : 0 < R) (hlarge : Rmass < R) (d : CapacityDatum n)
      (hD : d.domain = ReferenceDomain.ofBall R hR) (hb' : d.bottom = b)
      (ha' : d.height = a) (hK' : d.compactSet = K) :
      Coefficient.parabolicCapacity hn p hp ν Λ ν₁ A d = m ∧
      ∃ μ : Measure (continuation d.domain d.bottom), IsContinuationMeasure p A d μ ∧
        μ.support ⊆ Subtype.val ⁻¹' K ∧ μ (Subtype.val ⁻¹' K) = ENNReal.ofReal m := by
    let md := Coefficient.parabolicCapacity hn p hp ν Λ ν₁ A d
    obtain ⟨hmd, _, μd, ud, hud, hμd, _, hsupp, hmassd⟩ :=
      (Coefficient.parabolicCapacity_characterization hn p hp ν Λ ν₁ A d md).2 rfl
    let V := spaceTimeCylinder (euclideanBall (n := n) r) b Tsrc
    have hV : IsOpen V := (Analysis.isOpen_euclideanBall r).prod isOpen_Ioo
    have hVL : V ⊆ continuation dL.domain dL.bottom :=
      fun _ hz => ⟨hz.1.trans (hrm.trans hL), hz.2.1⟩
    have hVd : V ⊆ continuation d.domain d.bottom := by
      rw [hD, hb']
      exact fun _ hz => ⟨hz.1.trans (hrm.trans hlarge), hz.2.1⟩
    have heq : EqOn uL ud V := by
      intro z hz
      apply EReal.coe_injective
      have hvL := hmass A K hK hs L hLp hL dL rfl rfl rfl rfl ⟨z, hVL hz⟩ hz.2.2 hz.2.1
      have hvd := hmass A K hK hs R hR hlarge d hD hb' ha' hK' ⟨z, hVd hz⟩ hz.2.2 hz.2.1
      exact ((huL ⟨z, hVL hz⟩).1.trans hvL).trans (((hud ⟨z, hVd hz⟩).1.trans hvd).symm)
    have hmeas : μL.comap (Set.inclusion hVL) = μd.comap (Set.inclusion hVd) := by
      obtain ⟨_, hGL⟩ := (hμL.restrict hV hVL).congr_on heq
      obtain ⟨_, hGD⟩ := hμd.restrict hV hVd
      exact hGL.measure_eq hGD
    have hmdm : md = m := by
      apply (ENNReal.ofReal_eq_ofReal_iff hmd.1 hm.1).mp
      rw [hmassd, hmassL, hK']
      change μd (Subtype.val ⁻¹' K) = μL (Subtype.val ⁻¹' K)
      rw [← comap_inclusion_mass hV hVd hs μd, ← comap_inclusion_mass hV hVL hs μL, hmeas]
    refine ⟨hmdm, μd, ⟨ud, fun z => (hud z).1, hμd⟩, ?_, ?_⟩
    · simpa only [hK'] using hsupp
    · rw [← hmdm, hmassd, hK']
  refine ⟨m, ?_, fun R hR hlarge d hD hb' _ ha' hK' => hstable R hR hlarge d hD hb' ha' hK'⟩
  filter_upwards [eventually_gt_atTop Rmass] with R hlarge
  have hR := hr.trans (hrm.trans hlarge)
  let d := datum R hR hlarge
  have hcap := ((Coefficient.parabolicCapacity_characterization hn p hp ν Λ ν₁ A d m).2
    (hstable R hR hlarge d rfl rfl rfl rfl).1.symm).1
  exact ⟨d, rfl, rfl, rfl, rfl, hcap⟩

open FunctionSpaces FunctionSpaces.Evolution
open Equation.LocalEnergy.Weak.Trace (restrictPath)
open Equation.Internal.LocalEnergy.Weak.Trace (quasiMeasurePreserving_timeWindowInclusion)

/-- Restart the original penalty on a later slice in its zero prehistory. -/
private theorem penalty_slab_restart {p : Exponent} {ν Λ : ℝ} {A : StructureOperator n}
    [IsPStructure p ν Λ A] {D : ReferenceDomain n} {b c T : ℝ}
    (hbc : b ≤ c) (hcT : c < T) {u f : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (h : ∀ S (hbS : b < S), HasZeroSlabSolution p A D hbS u G f)
    (hf : f =ᵐ[volume.restrict (spaceTimeCylinder D.carrier b c)] 0) :
    HasZeroSlabSolution p A D hcT u G f := by
  obtain ⟨he, hlat, P, hP₀, hP⟩ := h T (hbc.trans_lt hcT)
  have hPzero : P ⟨c, hbc, hcT.le⟩ = 0 := by
    rcases hbc.lt_or_eq with hlt | rfl
    · exact Internal.penalty_path_zero_at hlt hcT.le P hP
        (Internal.penalty_slab_zero (ν := ν) (Λ := Λ) (h c hlt) hf)
    · exact hP₀
  refine ⟨he.restrict (D.isOpen.prod isOpen_Ioo)
    (prod_mono subset_rfl (Ioo_subset_Ioo_left hbc)), hlat.restrict (Ioo_subset_Ioo_left hbc),
    restrictPath P hbc le_rfl, hPzero, ?_⟩
  exact (quasiMeasurePreserving_timeWindowInclusion hbc (le_refl T)).ae hP

/-- A common obstacle has the same potential after the later pre-source bottom. -/
private theorem obstacle_potential_eq_of_earlier_bottom
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (D : ReferenceDomain n) {b c S : ℝ} (hbc : b ≤ c) (hcS : c < S)
    (a : ℝ) (ha : 0 ≤ a) (ψ : ObstacleDatum D c) (hψ : Continuous ψ.function)
    (hψa : ∀ z, ψ.function z ≤ a) (hs : tsupport ψ.function ⊆ spaceTimeCylinder D.carrier c S) :
    let ψb : ObstacleDatum D b :=
      { ψ with support_subset := fun _ hz =>
          ⟨(ψ.support_subset hz).1, hbc.trans_lt (ψ.support_subset hz).2⟩ }
    ∃ (v w : Space n × ℝ → ℝ)
      (μ : Measure (continuation D b)) (η : Measure (continuation D c)),
      (IsObstaclePotential p A ⟨D, b, S, hbc.trans_lt hcS⟩ ψb v ∧
        IsRieszMeasure p A (continuation D b) v μ) ∧
      (IsObstaclePotential p A ⟨D, c, S, hcS⟩ ψ w ∧
        IsRieszMeasure p A (continuation D c) w η) ∧
      EqOn v w (continuation D c) := by
  intro ψb
  let Qb : ReferenceCylinder n := ⟨D, b, S, hbc.trans_lt hcS⟩
  let Qc : ReferenceCylinder n := ⟨D, c, S, hcS⟩
  have hsb : tsupport ψb.function ⊆ cylinder Qb :=
    hs.trans (prod_mono subset_rfl (Ioo_subset_Ioo_left hbc))
  obtain ⟨u, Gu, hu, hub, huc, v, μ, hv, _, hvlim, hμ, _, _⟩ :=
    penaltyApproximation hn p hp ν Λ ν₁ A Qb a ha ψb hψ hψa hsb
  obtain ⟨u', Gu', hu', _, huc', w, η, hw, _, hwlim, hη, _, _⟩ :=
    penaltyApproximation hn p hp ν Λ ν₁ A Qc a ha ψ hψ hψa hs
  have hsub : continuation D c ⊆ continuation D b :=
    prod_mono subset_rfl (Ioi_subset_Ioi hbc)
  refine ⟨v, w, μ, η, ⟨hv, hμ⟩, ⟨hw, hη⟩, ?_⟩
  intro z hz
  have heq (k : PositiveIndex) : u k z = u' k z := by
    let T := z.2 + 1
    have hzT : z.2 < T := lt_add_one _
    have hcT : c < T := hz.2.trans hzT
    have hV : IsOpen (spaceTimeCylinder D.carrier c T) := D.isOpen.prod isOpen_Ioo
    have hf : penaltySource k ψ.function (u k) =ᵐ[volume.restrict
        (spaceTimeCylinder D.carrier b c)] 0 := by
      filter_upwards [ae_restrict_mem (D.isOpen.prod isOpen_Ioo).measurableSet] with x hx
      have hzero := image_eq_zero_of_notMem_tsupport (f := ψ.function)
        (fun hxψ => lt_asymm (hs hxψ).2.1 hx.2.2)
      have hnonneg := (hub k x ⟨hx.1, hx.2.1⟩).1
      simp only [penaltySource, hzero, zero_sub, max_eq_right (neg_nonpos.mpr hnonneg),
        mul_zero, Pi.zero_apply]
    have hur := penalty_slab_restart (ν := ν) (Λ := Λ) hbc hcT (hu k) hf
    let g (x : Space n × ℝ) (s : ℝ) := (k.val : ℝ) * max (ψ.function x - s) 0
    have hg (x) : Antitone (g x) := fun _ _ hst =>
      mul_le_mul_of_nonneg_left (max_le_max_right _ (sub_le_sub_left hst _)) (Nat.cast_nonneg _)
    have h := Internal.zero_slab_reaction_unique p (ν := ν) (Λ := Λ) A D hcT g hg (hu' k T hcT) hur
    exact Measure.eqOn_open_of_ae_eq h hV
      ((huc k T (hbc.trans_lt hcT)).1.mono fun _ hx =>
        ⟨subset_closure hx.1, hbc.trans hx.2.1.le, hx.2.2.le⟩)
      ((huc' k T hcT).1.mono fun _ hx =>
        ⟨subset_closure hx.1, hx.2.1.le, hx.2.2.le⟩) ⟨hz.1, hz.2, hzT⟩
  exact tendsto_nhds_unique (hvlim.tendsto_at (hsub hz))
    ((hwlim.tendsto_at hz).congr fun k => (heq k).symm)

/-- Agreement of the compact potentials on the later continuation preserves the
mass, since the later continuation still contains the entire compact source. -/
private theorem capacity_eq_of_continuation_reduction
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (d e : CapacityDatum n)
    (hK : d.compactSet = e.compactSet)
    (hsub : continuation e.domain e.bottom ⊆ continuation d.domain d.bottom)
    (heq : ∀ z : continuation e.domain e.bottom,
      continuationReduction p A d ⟨z.val, hsub z.property⟩ = continuationReduction p A e z) :
    Coefficient.parabolicCapacity hn p hp ν Λ ν₁ A d =
      Coefficient.parabolicCapacity hn p hp ν Λ ν₁ A e := by
  obtain ⟨hd, _, μ, u, hu, hμ, _, _, hmass⟩ :=
    (Coefficient.parabolicCapacity_characterization hn p hp ν Λ ν₁ A d _).2 rfl
  obtain ⟨he, _, η, v, hv, hη, _, _, hmass'⟩ :=
    (Coefficient.parabolicCapacity_characterization hn p hp ν Λ ν₁ A e _).2 rfl
  have hUV := isOpen_continuation e.domain e.bottom
  have hval : EqOn u v (continuation e.domain e.bottom) := by
    intro z hz
    apply EReal.coe_injective
    exact (hu ⟨z, hsub hz⟩).1.trans ((heq ⟨z, hz⟩).trans (hv ⟨z, hz⟩).1.symm)
  obtain ⟨_, hG⟩ := (hμ.restrict hUV hsub).congr_on hval
  obtain ⟨_, hH⟩ := hη
  have hmeas := hG.measure_eq hH
  have hKe : e.compactSet ⊆ continuation e.domain e.bottom :=
    e.subset.trans (cylinder_subset_continuation e.toReferenceCylinder)
  apply (ENNReal.ofReal_eq_ofReal_iff hd.1 he.1).mp
  rw [hmass, hmass', hK, ← comap_inclusion_mass hUV hsub hKe μ, hmeas]

/-- Compare compact reductions using a common outer family inside the later
reference cylinder. The earlier reference has the same physical coefficients. -/
private theorem capacity_eq_of_earlier_bottom
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (d e : CapacityDatum n)
    (hD : d.domain = e.domain) (hb : d.bottom ≤ e.bottom)
    (hK : d.compactSet = e.compactSet) (ha : d.height = e.height) :
    Coefficient.parabolicCapacity hn p hp ν Λ ν₁ A d =
      Coefficient.parabolicCapacity hn p hp ν Λ ν₁ A e := by
  let f : CapacityDatum n :=
    ⟨⟨e.domain, d.bottom, e.top, hb.trans_lt e.bottom_lt_top⟩,
      e.height, e.compactSet, e.height_pos, e.isCompact, fun z hz =>
        ⟨(e.subset hz).1, hb.trans_lt (e.subset hz).2.1, (e.subset hz).2.2⟩⟩
  let V := continuation e.domain e.bottom
  have hV : IsOpen V := isOpen_continuation _ _
  have hVf : V ⊆ continuation f.domain f.bottom :=
    prod_mono subset_rfl (Ioi_subset_Ioi hb)
  have hVd : V ⊆ continuation d.domain d.bottom := by
    rw [hD]
    exact hVf
  apply capacity_eq_of_continuation_reduction hn p hp ν Λ ν₁ A d e hK hVd
  obtain ⟨ψ, N, hfamily, hsmooth, _⟩ := generalOuterObstacles e
  let φ (j : ℕ) : ObstacleDatum f.domain f.bottom :=
    { ψ j with support_subset := fun _ hz =>
        ⟨((ψ j).support_subset hz).1, hb.trans_lt ((ψ j).support_subset hz).2⟩ }
  have hfamily' : IsOuterObstacleFamily f φ N := by
    refine ⟨hfamily.1, hfamily.2.1, fun j => ?_, hfamily.2.2.2⟩
    obtain ⟨hNj, hKNj, hNjQ, hψNj, hψb⟩ := hfamily.2.2.1 j
    exact ⟨hNj, hKNj, hNjQ.trans (prod_mono subset_rfl (Ioo_subset_Ioo_left hb)), hψNj, hψb⟩
  have hcont (j : ℕ) : Continuous (ψ j).function := (hsmooth j).1.continuous
  have hpair (j : ℕ) : ∃ (v w : Space n × ℝ → ℝ)
      (μ : Measure (continuation f.domain f.bottom)) (η : Measure V),
      (IsObstaclePotential p A f.toReferenceCylinder (φ j) v ∧
        IsRieszMeasure p A (continuation f.domain f.bottom) v μ) ∧
      (IsObstaclePotential p A e.toReferenceCylinder (ψ j) w ∧
        IsRieszMeasure p A V w η) ∧ EqOn v w V :=
    obstacle_potential_eq_of_earlier_bottom hn p hp ν Λ ν₁ A e.domain hb e.bottom_lt_top
      e.height e.height_pos.le (ψ j) (hcont j)
      (fun z => ((hfamily.2.2.1 j).2.2.2.2 z).1)
      ((hfamily.2.2.1 j).2.2.2.1.trans (hfamily.2.2.1 j).2.2.1)
  choose v w μ η hpair using hpair
  obtain ⟨u, _, hu, _, hulim, _⟩ := outerObstacleConvergence hn p hp ν Λ ν₁ A f φ N hfamily'
    (fun j => hcont j) v μ (fun j => (hpair j).1)
  obtain ⟨q, _, hq, _, hqlim, _⟩ := outerObstacleConvergence hn p hp ν Λ ν₁ A e ψ N hfamily
    hcont w η (fun j => (hpair j).2.1)
  have heq : u =ᵐ[volume.restrict V] q := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hVf hulim, hqlim,
      ae_restrict_mem hV.measurableSet] with z hz₁ hz₂ hzV
    exact tendsto_nhds_unique hz₁ (hz₂.congr fun j => ((hpair j).2.2 hzV).symm)
  intro z
  rw [continuation_reduction_eq_of_data d f hD rfl hK ha z.val (hVd z.property) (hVf z.property),
    compact_reduction_eq_ess_liminf hn p hp ν Λ ν₁ A f u hu V hV hVf z,
    compact_reduction_eq_ess_liminf hn p hp ν Λ ν₁ A e q hq V hV subset_rfl z]
  exact essLiminf_congr_ae V heq z

private theorem capacity_eq_of_same_domain
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (d e : CapacityDatum n)
    (hD : d.domain = e.domain) (hK : d.compactSet = e.compactSet) (ha : d.height = e.height) :
    Coefficient.parabolicCapacity hn p hp ν Λ ν₁ A d =
      Coefficient.parabolicCapacity hn p hp ν Λ ν₁ A e := by
  rcases le_total d.bottom e.bottom with h | h
  · exact capacity_eq_of_earlier_bottom hn p hp ν Λ ν₁ A d e hD h hK ha
  · exact (capacity_eq_of_earlier_bottom hn p hp ν Λ ν₁ A e d hD.symm h hK.symm ha.symm).symm

private theorem reference_domain_eq_of_carrier {D E : ReferenceDomain n}
    (h : D.carrier = E.carrier) : D = E := by
  cases D
  cases E
  cases h
  rfl

/-- The stabilized mass is independent of the earlier initial time and is the
infimum over the centered-ball references that contain the compact source. -/
theorem _root_.PParabolic.Coefficient.Internal.wholeSpaceCompactCapacityInfimum
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (hp₂ : 2 < p.val)
    (K : Set (Space n × ℝ)) (hK : IsCompact K) (a : ℝ) (ha : 0 < a) (b : ℝ)
    (hb : K ⊆ {z | b < z.2}) (m : ℝ) (hm : IsWholeSpaceCompactCapacity p A b K a m) :
    (∀ (b' : ℝ), K ⊆ {z | b' < z.2} → IsWholeSpaceCompactCapacity p A b' K a m ∧
      ∀ᶠ R : ℝ in atTop, ∀ (hR : 0 < R) (d : PParabolic.Coefficient.CapacityDatum n),
        d.domain = ReferenceDomain.ofBall R hR → d.bottom = b' → d.compactSet = K →
        d.height = a → PParabolic.Coefficient.parabolicCapacity hn p hp ν Λ ν₁ A d = m) ∧
    m = sInf {c : ℝ | ∃ (d : PParabolic.Coefficient.CapacityDatum n) (R : ℝ) (hR : 0 < R),
      d.domain = ReferenceDomain.ofBall R hR ∧ d.height = a ∧ d.compactSet = K ∧
        c = PParabolic.Coefficient.parabolicCapacity hn p hp ν Λ ν₁ A d} := by
  obtain ⟨r, hr, hKr⟩ := compact_subset_large_ball K hK 0
  obtain ⟨s, hs⟩ := hK.bddAbove_image continuous_snd.continuousOn
  let S := max b s + 1
  have hbS : b < S := (le_max_left _ _).trans_lt (lt_add_one _)
  have hKS : K ⊆ euclideanBall r ×ˢ Ioo b S := fun z hz =>
    ⟨hKr hz, hb hz, (hs ⟨z, hz, rfl⟩).trans_lt ((le_max_right _ _).trans_lt (lt_add_one _))⟩
  obtain ⟨_, M, _, hrM, hstab⟩ :=
    exists_compactFiniteHorizonStabilization hn p hp hp₂ ν Λ ν₁ a ha b S S hbS le_rfl r hr
  obtain ⟨m₀, _, hstable⟩ := (hstab A K hK hKS).2
  let base (R : ℝ) (hR : 0 < R) (hMR : M < R) :=
    compactBallDatum R hR a ha b S hbS K hK
      (hKS.trans (prod_mono (fun _ hx => hx.trans (hrM.trans hMR)) subset_rfl))
  have hbase (R : ℝ) (hR : 0 < R) (hMR : M < R) :
      Coefficient.parabolicCapacity hn p hp ν Λ ν₁ A (base R hR hMR) = m₀ :=
    (hstable R hR hMR (base R hR hMR) rfl rfl le_rfl rfl rfl).1
  have hmm : m₀ = m := by
    unfold IsWholeSpaceCompactCapacity at hm
    obtain ⟨R, ⟨d, hD, _, hKd, had, hmd⟩, hMR⟩ := (hm.and (eventually_gt_atTop M)).exists
    have hR : 0 < R := hr.trans (hrM.trans hMR)
    have hDe : d.domain = ReferenceDomain.ofBall R hR := reference_domain_eq_of_carrier hD
    have hmd' := hmd.mass_eq (parabolicCapacityFormula hn p hp ν Λ ν₁ A d).1
    exact (hbase R hR hMR).symm.trans
      ((capacity_eq_of_same_domain hn p hp ν Λ ν₁ A d (base R hR hMR)
        hDe hKd had).symm.trans hmd'.symm)
  have hcap {R : ℝ} (hR : 0 < R) (hMR : M < R) (d : CapacityDatum n)
      (hD : d.domain = ReferenceDomain.ofBall R hR) (hKd : d.compactSet = K)
      (had : d.height = a) : Coefficient.parabolicCapacity hn p hp ν Λ ν₁ A d = m :=
    (capacity_eq_of_same_domain hn p hp ν Λ ν₁ A d (base R hR hMR) hD hKd had).trans
      ((hbase R hR hMR).trans hmm)
  constructor
  · intro b' hb'
    constructor
    · filter_upwards [eventually_gt_atTop M] with R hMR
      have hR : 0 < R := hr.trans (hrM.trans hMR)
      let S' := max b' S + 1
      have hbS' : b' < S' := (le_max_left _ _).trans_lt (lt_add_one _)
      have hKS' : K ⊆ spaceTimeCylinder (euclideanBall R) b' S' := fun z hz =>
        ⟨(hKS hz).1.trans (hrM.trans hMR), hb' hz,
          (hKS hz).2.2.trans ((le_max_right _ _).trans_lt (lt_add_one _))⟩
      let d := compactBallDatum R hR a ha b' S' hbS' K hK hKS'
      have hmd := (parabolicCapacityFormula hn p hp ν Λ ν₁ A d).1
      exact ⟨d, rfl, rfl, rfl, rfl, hcap hR hMR d rfl rfl rfl ▸ hmd⟩
    · exact (eventually_gt_atTop M).mono fun _ hMR hR d hD _ hKd had =>
        hcap hR hMR d hD hKd had
  · let C := {c : ℝ | ∃ (d : CapacityDatum n) (R : ℝ) (hR : 0 < R),
        d.domain = ReferenceDomain.ofBall R hR ∧ d.height = a ∧ d.compactSet = K ∧
          c = Coefficient.parabolicCapacity hn p hp ν Λ ν₁ A d}
    change m = sInf C
    have hmC : m ∈ C := by
      let L := M + 1
      have hML : M < L := lt_add_one _
      have hL : 0 < L := hr.trans (hrM.trans hML)
      exact ⟨base L hL hML, L, hL, rfl, rfl, rfl, ((hbase L hL hML).trans hmm).symm⟩
    have hlower : m ∈ lowerBounds C := by
      rintro c ⟨d, R, hR, hD, had, hKd, rfl⟩
      let L := max R M + 1
      have hRL : R < L := (le_max_left _ _).trans_lt (lt_add_one _)
      have hML : M < L := (le_max_right _ _).trans_lt (lt_add_one _)
      have hL := hR.trans hRL
      have hsub : cylinder d.toReferenceCylinder ⊆
          spaceTimeCylinder (euclideanBall L) d.bottom d.top := by
        intro z hz
        have hx : z.1 ∈ d.domain.carrier := hz.1
        rw [hD] at hx
        exact ⟨(show spatialLength z.1 < R from hx).trans hRL, hz.2⟩
      let e := compactBallDatum L hL d.height d.height_pos d.bottom d.top d.bottom_lt_top
        d.compactSet d.isCompact (d.subset.trans hsub)
      exact (hcap hL hML e rfl hKd had).symm.trans_le
        (Internal.capacityAntitoneReference hn p hp ν Λ ν₁ A d e hsub rfl rfl)
    exact le_antisymm (le_csInf ⟨m, hmC⟩ hlower) (csInf_le ⟨m, hlower⟩ hmC)

end PParabolic.Coefficient.Internal
