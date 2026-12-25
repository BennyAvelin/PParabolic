/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import Mathlib.Analysis.Calculus.Deriv.Prod

public import PParabolic.Perron.Coefficient.Vocabulary
public import PParabolic.Coefficient.Resolutivity.Geometry
public import PParabolic.Coefficient.Equation.Evolution
public import PParabolic.Coefficient.Equation.Levels
public import PParabolic.Coefficient.Dirichlet.ContinuousData
public import Mathlib.Topology.TietzeExtension
public import PParabolic.Equation.Weak.OpenDomain.Locality
public import PParabolic.Obstacle.Shifted.MovingTruncationSpatial
public import PParabolic.Obstacle.Resolutivity.Dirichlet.BarrierSandwich.NeighborhoodGraphEnergy
public import PParabolic.Coefficient.Equation.ZeroExtension
import all PParabolic.Regularity.Upper.Energy.JointSections
import PParabolic.Obstacle.Resolutivity.Dirichlet.BoundaryApproximation.UniformLimit
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.MintyLimsup

/-! The enclosing field, smooth frontier data, and reaction problem for boundary approximation. -/

@[expose] public section

open Set
open scoped ContDiff

namespace PParabolic.Coefficient.Internal

open FunctionSpaces.Evolution (initialTime)

/-- Enclose the inner cylinder and extend its local field by the prescribed power flux. -/
theorem exists_approximation_outer_field {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    (D₀ : Set (Space n)) (b₀ T : ℝ)
    (hD₀ : ∃ x : Space n, ∃ r : ℝ, 0 < r ∧ D₀ = {y | spatialLength (y-x) < r})
    (hT : 0 < T) (ν Λ : ℝ) (A : StructureOperator n)
    (hA : IsLocalResolutivityStructure p ν Λ (spaceTimeCylinder D₀ b₀ (b₀ + T)) A) :
    ∃ (D : Set (Space n)) (b c : ℝ), b < c ∧
      (∃ (x : Space n) (r : ℝ), 0 < r ∧ D = {y | spatialLength (y-x) < r}) ∧
      closure (spaceTimeCylinder D₀ b₀ (b₀ + T)) ⊆ (spaceTimeCylinder D b c) ∧
      ∃ B : StructureOperator n, (∀ ξ, Measurable (fun z => B z ξ)) ∧
        FieldsAgree (spaceTimeCylinder D₀ b₀ (b₀ + T)) A B ∧
        IsResolutivityStructure p ν Λ (powerFluxExtension p Λ (spaceTimeCylinder D₀ b₀ (b₀ + T)) B) ∧
        FieldsAgree (spaceTimeCylinder D₀ b₀ (b₀ + T)) A (powerFluxExtension p Λ (spaceTimeCylinder D₀ b₀ (b₀ + T)) B) := by
  obtain ⟨x, r, hr, rfl⟩ := hD₀
  have htime := lt_add_of_pos_right b₀ hT
  have hopen : IsOpen (spaceTimeCylinder {y | spatialLength (y - x) < r} b₀ (b₀ + T)) :=
    (PParabolic.Regularity.Internal.LocalEnergy.Power.isOpen_spatialLength_ball x r).prod
      isOpen_Ioo
  have hcenter : spatialLength (x - x) < r := by
    simpa [sub_self, Analysis.spatialLength_eq_norm] using hr
  have hne : (spaceTimeCylinder {y | spatialLength (y - x) < r} b₀ (b₀ + T)).Nonempty :=
    ⟨(x, (b₀ + (b₀ + T)) / 2), hcenter, by linarith only [htime], by linarith only [htime]⟩
  have hlength : Continuous (fun y : Space n => spatialLength (y - x)) :=
    Analysis.continuous_spatialLength.comp (continuous_id.sub continuous_const)
  have hspace : closure {y | spatialLength (y - x) < r} ⊆ {y | spatialLength (y - x) ≤ r} :=
    closure_minimal (fun y hy => (show spatialLength (y - x) < r from hy).le)
      (isClosed_le hlength continuous_const)
  refine ⟨{y | spatialLength (y - x) < r + 1}, b₀ - 1, b₀ + T + 1,
    by linarith only [htime], ⟨x, r + 1, by linarith only [hr], rfl⟩, ?_,
    exists_powerFluxExtension_resolutivity hn p ν Λ _ hopen hne A hA⟩
  dsimp only [spaceTimeCylinder]
  rw [closure_prod_eq, closure_Ioo htime.ne]
  intro z hz
  refine ⟨(hspace hz.1).trans_lt (lt_add_one r), ?_, ?_⟩
  · exact (sub_lt_self b₀ zero_lt_one).trans_le hz.2.1
  · exact hz.2.2.trans_lt (lt_add_one (b₀ + T))

set_option linter.unusedVariables false in
/-- Extend the frontier datum and approximate it on the closed inner cylinder by a smooth
function supported compactly inside the outer cylinder. -/
theorem exists_smooth_frontier_datum {n : ℕ} (D₀ : Set (Space n)) (b₀ T : ℝ)
    (hD₀ : ∃ x : Space n, ∃ r : ℝ, 0 < r ∧ D₀ = {y | spatialLength (y-x) < r})
    (hT : 0 < T) (D : Set (Space n)) (b c : ℝ) (hbc : b < c)
    (hD : ∃ x : Space n, ∃ r : ℝ, 0 < r ∧ D = {y | spatialLength (y-x) < r})
    (hQQ : closure (spaceTimeCylinder D₀ b₀ (b₀ + T)) ⊆ (spaceTimeCylinder D b c))
    (Θ : PerronDomain n) (hΘ : closure Θ.carrier ⊆ (spaceTimeCylinder D₀ b₀ (b₀ + T)))
    (f : C(frontier Θ.carrier, ℝ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ (g G : (Space n × ℝ → ℝ)),
      Continuous g ∧ (∀ z : frontier Θ.carrier, g z = f z) ∧
      (ContDiff ℝ (⊤ : ℕ∞) G ∧ HasCompactSupport G ∧ tsupport G ⊆ (spaceTimeCylinder D b c)) ∧
      ∀ z ∈ closure (spaceTimeCylinder D₀ b₀ (b₀ + T)), |G z - g z| < ε := by
  obtain ⟨g, hg⟩ := f.exists_extension isClosed_frontier.isClosedEmbedding_subtypeVal
  obtain ⟨x₀, r₀, -, rfl⟩ := hD₀
  obtain ⟨x, r, -, rfl⟩ := hD
  let K := closure (spaceTimeCylinder {y | spatialLength (y - x₀) < r₀} b₀ (b₀ + T))
  let U := spaceTimeCylinder {y | spatialLength (y - x) < r} b c
  have hK : IsCompact K := by
    dsimp only [K, spaceTimeCylinder]
    rw [closure_prod_eq, closure_Ioo (lt_add_of_pos_right b₀ hT).ne]
    exact (PParabolic.Regularity.Internal.LocalEnergy.Power.isCompact_closure_spatialLength_ball
      x₀ r₀).prod isCompact_Icc
  have hU : IsOpen U :=
    (PParabolic.Regularity.Internal.LocalEnergy.Power.isOpen_spatialLength_ball x r).prod
      isOpen_Ioo
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU hQQ
  obtain ⟨χ, hχd, hχc, hχL, _, hχone⟩ :=
    Analysis.Internal.exists_smooth_compact_cutoff hK isOpen_interior hKL
  let g₀ : Space n × ℝ → ℝ := χ * g
  have hg₀ : Continuous g₀ := hχd.continuous.mul g.continuous
  have hg₀c : HasCompactSupport g₀ := hχc.mul_right
  have hg₀L : tsupport g₀ ⊆ interior L := tsupport_mul_subset_left.trans hχL
  obtain ⟨G, hGd, hGc, hGL, hGerr⟩ :=
    Analysis.Internal.exists_smooth_approximation_in_compact hg₀ hg₀c hL hg₀L (half_pos hε)
  refine ⟨g, G, g.continuous, ?_, ⟨hGd, hGc, hGL.trans hLU⟩, ?_⟩
  · intro z
    exact DFunLike.congr_fun hg z
  · intro z hz
    have hgz : g₀ z = g z := by
      change χ z * g z = g z
      rw [hχone.self_of_nhdsSet z hz, one_mul]
    rw [← hgz]
    exact (hGerr z).trans_lt (half_lt_self hε)

set_option linter.unusedVariables false in
/-- The penalized approximation problem is the mixed slab balance with zero initial trace. -/
theorem coefficient_approximation_problem {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    (D : Set (Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (b c : ℝ) (hbc : b < c) (A : StructureOperator n) (G : (Space n × ℝ → ℝ))
    (hG : ContDiff ℝ (⊤ : ℕ∞) G ∧ HasCompactSupport G ∧ tsupport G ⊆ (spaceTimeCylinder D b c))
    (parameter₀ : ℝ) (hparameter : 0 < parameter₀) (W : CorrectionSlab p hD b c) :
    SolvesDataReaction hbc A G parameter₀ W ↔ W.path (initialTime hbc) = 0 ∧
      MixedSlabBalance W A 0 0 (fun z => G z / parameter₀) parameter₀⁻¹ :=
  Iff.rfl

/-- Solve the penalized problem with zero initial and lateral data. -/
theorem exists_data_reaction_solve {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A] (D : Set (Space n))
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) (b c : ℝ) (hbc : b < c)
    (G : (Space n × ℝ → ℝ))
    (hG : ContDiff ℝ (⊤ : ℕ∞) G ∧ HasCompactSupport G ∧ tsupport G ⊆ (spaceTimeCylinder D b c))
    (parameter₀ : ℝ) (hparameter : 0 < parameter₀) :
    ∃ W : CorrectionSlab p hD b c, SolvesDataReaction hbc A G parameter₀ W := by
  have hslab :=
    (exists_specialized_mixed_slab_evolution hn p ν Λ A D hD hDb b c hbc).1 inferInstance
  exact hslab.2.2.2 G hG parameter₀ hparameter

section DataReactionEstimates

open Set MeasureTheory Filter
open scoped ENNReal InnerProductSpace

open FunctionSpaces (ValueLp spatialMeasure)
open FunctionSpaces.Evolution
open FunctionSpaces.Internal (sourceMixedInclusion)
open FunctionSpaces.Internal.Evolution (integral_timeMeasure_comp integral_timeSliceMeasure_comp)
open Equation.LocalEnergy.Weak (cylinderMeasure testSpatialGradient testTimeDerivative)
open Equation.Internal.LocalEnergy.Weak
  (ae_timeMeasure_iff ae_spatial_sections memLp_testSpatialGradient memLp_testTimeDerivative)
open Existence.Internal.Resolutivity.Dirichlet (HasDD2GraphDerivative dd2_graphDerivative_sub)
open Obstacle.Internal (sourceMixedNegativeLevelPart sourceMixedNegativeLevelPart_spec
  sourceMixedNegativeLevelPart_continuous)
open Obstacle.Internal.Resolutivity.Dirichlet
  (dd2_smooth_joint_test_in_X dd2_smooth_test_value_path_C1 dd2_C1_value_path_graph_dual
    dd2_graph_path_product)
open Analysis.Internal.Analysis (constantThreshold coeFn_constantThreshold)


private theorem data_cylinder_measure_eq {n : ℕ} (D : Set (Space n)) (b c : ℝ) :
    cylinderMeasure D b c = volume.restrict (spaceTimeCylinder D b c) := by
  rw [cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
  rfl

set_option maxHeartbeats 1000000 in
private theorem data_constant_path_derivative {n : ℕ} {D : Set (Space n)} {hD : IsOpen D}
    {p : Exponent} {b c : ℝ} (hbc : b < c) (k : ValueLp D) :
    HasDD2GraphDerivative p hD (ContinuousMap.const (ClosedTime b c) k) 0 := by
  constructor
  intro ψ η hη _ hs
  have hi := intervalIntegral.integral_deriv_eq_sub
    (a := b) (b := c) (fun x _ => hη.differentiable (by simp) x)
    ((hη.continuous_deriv (by simp)).intervalIntegrable b c)
  have hb : η b = 0 := image_eq_zero_of_notMem_tsupport (fun h => (hs h).1.false)
  have hc : η c = 0 := image_eq_zero_of_notMem_tsupport (fun h => (hs h).2.false)
  rw [hb, hc, sub_self, intervalIntegral.integral_of_le hbc.le, integral_Ioc_eq_integral_Ioo] at hi
  change (∫ t : Time b c, inner ℝ k (sourceMixedInclusion p hD ψ) * deriv η t.val
    ∂timeMeasure b c) = -(∫ t : Time b c, (0 : StrongDual ℝ (MixedGraph p hD)) ψ * η t.val
    ∂timeMeasure b c)
  rw [integral_const_mul, integral_timeMeasure_comp (deriv η), hi]
  simp only [mul_zero, zero_apply, zero_mul, integral_zero, neg_zero]

set_option maxHeartbeats 1000000 in
/-- Compare the reaction solution with the constants given by the datum's supremum. -/
theorem data_reaction_constant_bounds {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A] (D : Set (Space n))
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) (b c : ℝ) (hbc : b < c)
    (G : (Space n × ℝ → ℝ))
    (hG : ContDiff ℝ (⊤ : ℕ∞) G ∧ HasCompactSupport G ∧ tsupport G ⊆ (spaceTimeCylinder D b c))
    (parameter₀ : ℝ) (hparameter : 0 < parameter₀) (W : CorrectionSlab p hD b c)
    (hW : SolvesDataReaction hbc A G parameter₀ W) :
    ∀ᵐ z ∂(volume.restrict (spaceTimeCylinder D b c)),
      -(⨆ y : (spaceTimeCylinder D b c), |G y|) ≤ W.value z ∧
        W.value z ≤ ⨆ y : (spaceTimeCylinder D b c), |G y| := by
  let Q := spaceTimeCylinder D b c
  let M := ⨆ y : Q, |G y|
  by_cases hQ : Q.Nonempty
  swap
  · have hzero : volume.restrict Q = 0 := by rw [Set.not_nonempty_iff_eq_empty.mp hQ, Measure.restrict_empty]
    rw [hzero]
    simp
  obtain ⟨z₀, hz₀⟩ := hQ
  have hbdd : BddAbove (range fun y : Q => |G y|) :=
    (hG.1.continuous.abs.bddAbove_range_of_hasCompactSupport hG.2.1.abs).mono
      (range_comp_subset_range Subtype.val (fun z => |G z|))
  have hM (z : Q) : |G z| ≤ M := le_ciSup hbdd z
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM ⟨z₀, hz₀⟩)
  let μ := timeMeasure b c
  let α := parameter₀⁻¹
  let : IsFiniteMeasure (spatialMeasure D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let K (k : ℝ) : HPath D b c := ContinuousMap.const _ (constantThreshold k)
  have hK (k : ℝ) (t : ClosedTime b c) :
      (K k t : Space n → ℝ) =ᵐ[spatialMeasure D] fun _ => k := coeFn_constantThreshold k
  have hKd (k : ℝ) : HasDD2GraphDerivative p hD (K k) 0 :=
    data_constant_path_derivative hbc _
  have hload : ∀ᵐ t ∂μ, ∀ᵐ x ∂spatialMeasure D, -M ≤ G (x,t.val) ∧ G (x,t.val) ≤ M := by
    apply (ae_timeMeasure_iff (P := fun t => ∀ᵐ x ∂spatialMeasure D,
      -M ≤ G (x,t) ∧ G (x,t) ≤ M)).mpr
    have h : ∀ᵐ z ∂cylinderMeasure D b c, -M ≤ G z ∧ G z ≤ M := by
      rw [data_cylinder_measure_eq]
      exact (ae_restrict_mem (hD.prod isOpen_Ioo).measurableSet).mono
        fun z hz => abs_le.mp (hM ⟨z, hz⟩)
    exact ae_spatial_sections h
  have hA0 : ∀ᵐ t ∂μ, ∀ᵐ x ∂spatialMeasure D, A (x,t.val) 0 = 0 :=
    ae_timeMeasure_iff.mpr (ae_spatial_sections (show ∀ᵐ z ∂cylinderMeasure D b c, A z 0 = 0 by
      rw [data_cylinder_measure_eq]
      exact ae_restrict_of_ae (ae_flux_zero p (ν := ν) (Λ := Λ) A)))
  have hbal := hW.2
  unfold MixedSlabBalance at hbal
  -- Subtract the reaction of the constant barrier from the load.
  have hshift : ∀ᵐ t ∂μ, ∀ (k : ℝ) (ψ : MixedGraph p hD),
      W.derivative t ψ +
          (∫ x in D, inner ℝ (A (x,t.val) (W.gradient (x,t.val))) (ψ.val.fst.val.snd x)) +
          α * inner ℝ ((W.path - K k).interior t) (sourceMixedInclusion p hD ψ) =
        ∫ x in D, ((G (x,t.val) - k) / parameter₀) * ψ.val.snd x := by
    filter_upwards [hbal] with t ht k ψ
    let ψ₀ := sourceMixedInclusion p hD ψ
    have hcint : Integrable (fun x => k * ψ₀ x) (spatialMeasure D) := by
      apply (L2.integrable_inner (𝕜 := ℝ) (K k (Time.toClosed t)) ψ₀).congr
      filter_upwards [hK k (Time.toClosed t)] with x hx
      simp only [Real.inner_apply, hx]
    have hc : inner ℝ (K k (Time.toClosed t)) ψ₀ = ∫ x in D, k * ψ₀ x := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hK k (Time.toClosed t)] with x hx
      simp only [Real.inner_apply, hx]
    have h := (ht ψ).2.2
    simp only [Pi.zero_apply, zero_add, sub_zero] at h
    change W.derivative t ψ + _ + α * inner ℝ
      (W.path.interior t - K k (Time.toClosed t)) ψ₀ = _
    rw [inner_sub_left, hc, mul_sub, ← add_sub_assoc, h]
    rw [← integral_const_mul, ← integral_sub (ht ψ).2.1 (hcint.const_mul α)]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      change G (x,t.val) / parameter₀ * ψ₀ x - α * (k * ψ₀ x) =
        (G (x,t.val) - k) / parameter₀ * ψ₀ x
      simp only [α, div_eq_mul_inv]
      ring
  have hdiff (k : ℝ) (t : ClosedTime b c) :
      ((W.path - K k) t : Space n → ℝ) =ᵐ[spatialMeasure D] fun x => W.path t x - k := by
    filter_upwards [Lp.coeFn_sub (W.path t) (K k t), hK k t] with x hx hk
    change (W.path t - K k t) x = _
    rw [hx, Pi.sub_apply, hk]
  have hdiff' (k : ℝ) (t : ClosedTime b c) :
      ((K k - W.path) t : Space n → ℝ) =ᵐ[spatialMeasure D] fun x => k - W.path t x := by
    filter_upwards [Lp.coeFn_sub (K k t) (W.path t), hK k t] with x hx hk
    change (K k t - W.path t) x = _
    rw [hx, Pi.sub_apply, hk]
  -- The signed level truncations give zero-trace positive parts of the two differences.
  let trunc := sourceMixedNegativeLevelPart hn p hD (⟨M, hM₀⟩ : Ici (0 : ℝ))
  have htrunc (v : Time b c → MixedGraph p hD) (hv : MemLp v p.q μ) :
      MemLp (fun t => trunc (v t)) p.q μ := by
    have hc : Continuous trunc :=
      (sourceMixedNegativeLevelPart_continuous hn p hD hDb).comp (continuous_const.prodMk continuous_id)
    exact hv.of_le (hc.comp_aestronglyMeasurable hv.aestronglyMeasurable)
      (ae_of_all _ fun t => (sourceMixedNegativeLevelPart_spec hn p hD ⟨M, hM₀⟩ (v t)).2.2.2)
  have hval (k : ℝ) : ∀ᵐ t ∂μ,
      (fun x => W.value (x,t.val) - k) =ᵐ[spatialMeasure D] ((W.path - K k).interior t : Space n → ℝ) := by
    filter_upwards [W.value_eq] with t ht
    filter_upwards [ht, hdiff k (Time.toClosed t)] with x hx hy
    simpa only [HPath.interior, hx] using hy.symm
  have hval' (k : ℝ) : ∀ᵐ t ∂μ,
      (fun x => k - W.value (x,t.val)) =ᵐ[spatialMeasure D] ((K k - W.path).interior t : Space n → ℝ) := by
    filter_upwards [W.value_eq] with t ht
    filter_upwards [ht, hdiff' k (Time.toClosed t)] with x hx hy
    simpa only [HPath.interior, hx] using hy.symm
  have hini' : ∀ᵐ x ∂spatialMeasure D, W.path (initialTime hbc) x = 0 := by
    rw [hW.1]
    exact Lp.coeFn_zero _ _ _
  have hupper : W.value ≤ᵐ[volume.restrict Q] (fun _ => M) := by
    let d := W.path - K M
    have hd : HasDD2GraphDerivative p hD d W.derivative := by
      simpa only [sub_zero] using dd2_graphDerivative_sub p hD W.path (K M) W.derivative 0
        W.derivative_memLp MemLp.zero W.derivative_eq (hKd M)
    have hs : ∀ᵐ t ∂μ,
        (sourceMixedInclusion p hD (trunc (-W.profile t)) : Space n → ℝ) =ᵐ[spatialMeasure D]
          fun x => positivePart (d.interior t x) := by
      filter_upwards [W.profile_eq] with t ht
      filter_upwards [(sourceMixedNegativeLevelPart_spec hn p hD ⟨M, hM₀⟩ (-W.profile t)).1,
        Lp.coeFn_neg (W.profile t).val.snd, hdiff M (Time.toClosed t)] with x hx hneg hy
      change (W.profile t).val.snd = W.path.interior t at ht
      change (trunc (-W.profile t)).val.snd x = _
      change (-(W.profile t).val.snd) x = _ at hneg
      rw [hx]
      change max (-M - (-(W.profile t).val.snd) x) 0 = _
      rw [hneg, ht]
      simp only [Pi.neg_apply, positivePart, d, HPath.interior, hy]
      congr 1
      ring
    have hini : ∀ᵐ x ∂spatialMeasure D, d (initialTime hbc) x ≤ 0 := by
      filter_upwards [hini', hdiff M (initialTime hbc)] with x hx hy
      rw [hy, hx, zero_sub]
      exact neg_nonpos.mpr hM₀
    refine (mixed_weak_cylinder_order hn p ν Λ A D hD hDb b c hbc α (inv_nonneg.mpr hparameter.le)
      0 MemLp.zero W.value (fun _ => M) W.gradient 0 W.energy
      (Equation.Internal.Comparison.constant_energy p hDb b c M) d W.derivative
      W.derivative_memLp hd _ (htrunc (-W.profile) W.profile_memLp.neg) hs hini (hval M) ?_).1
    intro φ ψ hφ _ hψ
    apply integral_nonpos_of_ae
    filter_upwards [hshift, hψ, hA0, hload] with t ht hrep hzero hG'
    simp only [Pi.zero_apply, zero_add]
    have hflux : (∫ x in D, inner ℝ (A (x,t.val) (W.gradient (x,t.val)) - A (x,t.val) 0)
        ((ψ t).val.fst.val.snd x)) =
        ∫ x in D, inner ℝ (A (x,t.val) (W.gradient (x,t.val))) ((ψ t).val.fst.val.snd x) := by
      apply integral_congr_ae
      filter_upwards [hzero] with x hx
      rw [hx, sub_zero]
    rw [hflux, ht M]
    apply integral_nonpos_of_ae
    filter_upwards [hrep, hG'] with x hx hg
    rw [hx]
    exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hg.2)
      hparameter.le) (hφ (x,t.val))
  have hlower : (fun _ => -M) ≤ᵐ[volume.restrict Q] W.value := by
    let d := K (-M) - W.path
    have hd : HasDD2GraphDerivative p hD d (-W.derivative) := by
      simpa only [zero_sub] using dd2_graphDerivative_sub p hD (K (-M)) W.path 0 W.derivative
        MemLp.zero W.derivative_memLp (hKd (-M)) W.derivative_eq
    have hs : ∀ᵐ t ∂μ,
        (sourceMixedInclusion p hD (trunc (W.profile t)) : Space n → ℝ) =ᵐ[spatialMeasure D]
          fun x => positivePart (d.interior t x) := by
      filter_upwards [W.profile_eq] with t ht
      change (W.profile t).val.snd = W.path.interior t at ht
      exact (sourceMixedNegativeLevelPart_spec hn p hD ⟨M, hM₀⟩ (W.profile t)).1.trans
        ((hdiff' (-M) (Time.toClosed t)).symm.mono fun x hx => by
          change max (-M - (W.profile t).val.snd x) 0 = _
          rw [ht]
          exact congrArg (fun r : ℝ => max r 0) hx)
    have hini : ∀ᵐ x ∂spatialMeasure D, d (initialTime hbc) x ≤ 0 := by
      filter_upwards [hini', hdiff' (-M) (initialTime hbc)] with x hx hy
      rw [hy, hx, sub_zero]
      exact neg_nonpos.mpr hM₀
    refine (mixed_weak_cylinder_order hn p ν Λ A D hD hDb b c hbc α (inv_nonneg.mpr hparameter.le)
      0 MemLp.zero (fun _ => -M) W.value 0 W.gradient (Equation.Internal.Comparison.constant_energy p hDb b c (-M))
      W.energy d (-W.derivative) W.derivative_memLp.neg hd _ (htrunc W.profile W.profile_memLp)
      hs hini (hval' (-M)) ?_).1
    intro φ ψ hφ _ hψ
    apply integral_nonpos_of_ae
    filter_upwards [hshift, hψ, hA0, hload] with t ht hrep hzero hG'
    simp only [Pi.zero_apply, zero_add, Pi.neg_apply, neg_apply]
    have hflux : (∫ x in D, inner ℝ (A (x,t.val) 0 - A (x,t.val) (W.gradient (x,t.val)))
        ((ψ t).val.fst.val.snd x)) =
        -(∫ x in D, inner ℝ (A (x,t.val) (W.gradient (x,t.val))) ((ψ t).val.fst.val.snd x)) := by
      rw [← integral_neg]
      apply integral_congr_ae
      filter_upwards [hzero] with x hx
      rw [hx, zero_sub, inner_neg_left]
    have hinner : inner ℝ (d.interior t) (sourceMixedInclusion p hD (ψ t)) =
        -inner ℝ ((W.path - K (-M)).interior t) (sourceMixedInclusion p hD (ψ t)) := by
      dsimp only [d, HPath.interior]
      rw [← inner_neg_left]
      congr 1
      exact (neg_sub _ _).symm
    rw [hflux, hinner, mul_neg, ← neg_add, ← neg_add, ht (-M)]
    apply neg_nonpos.mpr
    apply integral_nonneg_of_ae
    filter_upwards [hrep, hG'] with x hx hg
    rw [hx]
    exact mul_nonneg (div_nonneg (sub_nonneg.mpr hg.1) hparameter.le) (hφ (x,t.val))
  exact hlower.and hupper

private theorem data_value_norm_sq {n : ℕ} {D : Set (Space n)} (v : ValueLp D) :
    ‖v‖ ^ 2 = ∫ x in D, (v x)^2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by simp only [Real.inner_apply, pow_two]

private theorem data_path_value_memLp {n : ℕ} {D : Set (Space n)} (hDb : Bornology.IsBounded D)
    {b c : ℝ} (P : HPath D b c) (u : Space n × ℝ → ℝ)
    (hu : AEStronglyMeasurable u (cylinderMeasure D b c))
    (hP : ∀ᵐ τ ∂timeMeasure b c, (fun x => u (x,τ.val)) =ᵐ[spatialMeasure D] P.interior τ) :
    MemLp u 2 (cylinderMeasure D b c) := by
  let : IsFiniteMeasure (spatialMeasure D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  apply (memLp_two_iff_integrable_sq hu).mpr
  change Integrable (fun z => u z ^ 2) ((spatialMeasure D).prod (volume.restrict (Ioo b c)))
  refine (integrable_prod_iff' (hu.pow 2)).mpr ⟨?_, ?_⟩
  · apply ae_timeMeasure_iff.mp
    filter_upwards [hP] with τ hτ
    exact (Lp.memLp (P.interior τ)).integrable_sq.congr
      (hτ.symm.fun_comp fun r : ℝ => r ^ 2)
  · have hnorm := (P.memLp_interior 2).norm.integrable_sq
    have hsec : ∀ᵐ τ ∂volume.restrict (Ioo b c),
        ∫ x, ‖u (x,τ) ^ 2‖ ∂spatialMeasure D =
          (if ht : τ ∈ Ioo b c then ‖P.interior ⟨τ, ht⟩‖ ^ 2 else 0) := by
      apply ae_timeMeasure_iff.mp
      filter_upwards [hP] with τ hτ
      rw [dif_pos τ.property, data_value_norm_sq]
      apply integral_congr_ae
      filter_upwards [hτ] with x hx
      rw [Real.norm_of_nonneg (sq_nonneg _), hx]
    have hi : Integrable (fun τ => if ht : τ ∈ Ioo b c then ‖P.interior ⟨τ, ht⟩‖ ^ 2 else 0)
        (volume.restrict (Ioo b c)) := by
      change IntegrableOn _ (Ioo b c) volume
      rw [integrableOn_iff_comap_subtypeVal measurableSet_Ioo]
      refine hnorm.congr (ae_of_all _ fun τ => ?_)
      change ‖P.interior τ‖ ^ 2 = (if ht : τ.val ∈ Ioo b c then ‖P.interior ⟨τ.val, ht⟩‖ ^ 2 else 0)
      rw [dif_pos τ.property]
    exact hi.congr (Filter.EventuallyEq.symm hsec)

private theorem data_slice_integral {n : ℕ} {D : Set (Space n)} (hDb : Bornology.IsBounded D)
    {b c : ℝ} (hbc : b < c) (t : ClosedTime b c) (f : Space n × ℝ → ℝ)
    (hf : Integrable f (cylinderMeasure D b t.val)) :
    (∫ τ, ∫ x, f (x,τ.val) ∂spatialMeasure D ∂timeSliceMeasure (initialTime hbc) t) =
      ∫ z, f z ∂cylinderMeasure D b t.val := by
  let : IsFiniteMeasure (spatialMeasure D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  rw [integral_timeSliceMeasure_comp (initialTime hbc) t t.property.1
    (fun τ => ∫ x, f (x,τ) ∂spatialMeasure D)]
  change (∫ τ in b..t.val, ∫ x, f (x,τ) ∂spatialMeasure D) = _
  rw [intervalIntegral.integral_of_le t.property.1, integral_Ioc_eq_integral_Ioo]
  exact (integral_prod_symm f hf).symm

private theorem data_spatial_young (p : Exponent) {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {n : ℕ} (F J g : HilbertVec n),
      ‖F‖ ≤ Λ * ‖J‖ ^ (p.val - 1) → ν * ‖J‖ ^ p.val ≤ inner ℝ F J →
        ν / 2 * ‖J‖ ^ p.val - K * ‖g‖ ^ p.val ≤ inner ℝ F (J - g) := by
  let q := p.dual
  have hq : q.conjugate = p.val := p.real_holder_conjugate.symm.conjugate_eq.symm
  have hexp : (p.val - 1) * q.val = p.val := p.real_holder_conjugate.sub_one_mul_conj
  obtain ⟨C, hC, hY⟩ := Existence.Internal.exists_scaled_young_constant q (Λ / ν)
    (div_nonneg hΛ.le hν.le)
  refine ⟨ν * C + 1, by positivity, ?_⟩
  intro n F J g hF hJ
  have hy := hY ‖g‖ (‖J‖ ^ (p.val - 1)) (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
  rw [hq, ← Real.rpow_mul (norm_nonneg _), hexp] at hy
  have hy' := mul_le_mul_of_nonneg_left hy hν.le
  have habs : inner ℝ F g ≤ Λ * ‖J‖ ^ (p.val - 1) * ‖g‖ :=
    (real_inner_le_norm F g).trans (mul_le_mul_of_nonneg_right hF (norm_nonneg _))
  have hid : ν * (‖g‖ * (Λ / ν) * ‖J‖ ^ (p.val - 1)) =
      Λ * ‖J‖ ^ (p.val - 1) * ‖g‖ := by field_simp
  rw [hid] at hy'
  rw [inner_sub_right]
  nlinarith only [hJ, habs, hy', Real.rpow_nonneg (norm_nonneg g) p.val]

set_option linter.unusedVariables false in
set_option maxHeartbeats 1500000 in
/-- Test the reaction balance with the actual error, using its closed-time energy path. -/
theorem data_reaction_energy {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
      (D : Set (Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D) (b c : ℝ) (hbc : b < c)
      (G : (Space n × ℝ → ℝ))
      (hG : ContDiff ℝ (⊤ : ℕ∞) G ∧ HasCompactSupport G ∧ tsupport G ⊆ (spaceTimeCylinder D b c))
      (parameter₀ : ℝ) (hparameter : 0 < parameter₀) (W : CorrectionSlab p hD b c)
      (hW : SolvesDataReaction hbc A G parameter₀ W), ∀ t : ClosedTime b c,
      (∫ x in D, (W.path t x - G (x,t.val)) ^ (2 : ℕ)) / 2 +
        ν / 2 * (∫ z in spaceTimeCylinder D b t.val, ‖W.gradient z‖ ^ p.val) +
        1 / (2 * parameter₀) * (∫ z in spaceTimeCylinder D b t.val, (W.value z - G z) ^ (2 : ℕ)) ≤
        K * (∫ z in spaceTimeCylinder D b t.val, ‖testSpatialGradient G z‖ ^ p.val) +
        parameter₀ / 2 * (∫ z in spaceTimeCylinder D b t.val, (testTimeDerivative G z) ^ (2 : ℕ)) := by
  obtain ⟨K, hK, hYoung⟩ := data_spatial_young p hν hΛ
  refine ⟨K, hK, ?_⟩
  intro A hA D hD hDb b c hbc G hG parameter₀ hparameter W hW t
  obtain ⟨H, rfl⟩ : ∃ H, c = b + H := ⟨c - b, by ring⟩
  have hH : 0 < H := by linarith only [hbc]
  let φ : Analysis.smoothTestSubmodule (spaceTimeCylinder D b (b + H)) := ⟨G, hG⟩
  obtain ⟨S, hS, hSv, hSg⟩ := dd2_smooth_joint_test_in_X p hD hDb φ
  obtain ⟨Q, hQc, hQ, hQd⟩ := dd2_smooth_test_value_path_C1 hDb φ
  obtain ⟨B, hB, hBv, hBder⟩ := dd2_C1_value_path_graph_dual p hD (a := b) (H := H) Q hQc
  let V : HPath D b (b + H) := ⟨fun τ => Q τ.val, hQc.continuous.comp continuous_subtype_val⟩
  -- Subtract the smooth datum in the Hilbert path, the graph profile, and the dual derivative.
  let P := W.path - V
  let Z := W.profile - S
  let e := W.derivative - B
  let μ := timeMeasure b (b + H)
  let μt := timeSliceMeasure (initialTime hbc) t
  let m := cylinderMeasure D b (b + H)
  let mt := cylinderMeasure D b t.val
  let U := W.value - G
  let J := W.gradient - testSpatialGradient G
  let F := fun z => A z (W.gradient z)
  have hZ := W.profile_memLp.sub hS
  have he := W.derivative_memLp.sub hB
  have hder : HasDD2GraphDerivative p hD P e :=
    dd2_graphDerivative_sub p hD W.path V W.derivative B W.derivative_memLp hB W.derivative_eq ⟨hBder⟩
  have hV (τ : ClosedTime b (b + H)) :
      (V τ : Space n → ℝ) =ᵐ[spatialMeasure D] fun x => G (x,τ.val) := hQ τ.val
  have hP (τ : ClosedTime b (b + H)) :
      (P τ : Space n → ℝ) =ᵐ[spatialMeasure D] fun x => W.path τ x - G (x,τ.val) := by
    filter_upwards [Lp.coeFn_sub (W.path τ) (V τ), hV τ] with x hx hv
    change (W.path τ - V τ) x = _
    rw [hx, Pi.sub_apply, hv]
  have hrep : ∀ᵐ τ ∂μ, sourceMixedInclusion p hD (Z τ) = P.interior τ := by
    filter_upwards [W.profile_eq] with τ hτ
    change sourceMixedInclusion p hD (W.profile τ - S τ) = W.path.interior τ - V.interior τ
    rw [map_sub, hτ, Lp.ext ((hSv τ).trans (hV (Time.toClosed τ)).symm)]
    rfl
  have hU : ∀ᵐ τ ∂μ, (fun x => U (x,τ.val)) =ᵐ[spatialMeasure D] P.interior τ := by
    filter_upwards [W.value_eq] with τ hτ
    filter_upwards [hτ, hP (Time.toClosed τ)] with x hx hp
    change W.value (x,τ.val) - G (x,τ.val) = P.interior τ x
    change P.interior τ x = W.path.interior τ x - G (x,τ.val) at hp
    rw [hp, hx]
  have hJ : ∀ᵐ τ ∂μ, (fun x => (Z τ).val.fst.val.snd x) =ᵐ[spatialMeasure D]
      fun x => J (x,τ.val) := by
    filter_upwards [W.gradient_eq] with τ hτ
    filter_upwards [hτ, hSg τ, Lp.coeFn_sub (W.profile τ).val.fst.val.snd (S τ).val.fst.val.snd]
      with x hw hs hx
    change ((W.profile τ).val.fst.val.snd - (S τ).val.fst.val.snd) x = _
    change (S τ).val.fst.val.snd x = testSpatialGradient G (x,τ.val) at hs
    rw [hx, Pi.sub_apply, ← hw, hs]
    rfl
  have hP₀ : P (initialTime hbc) = 0 := by
    apply Lp.ext
    filter_upwards [hP (initialTime hbc)] with x hx
    have hg : G (x,b) = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hz => (hG.2.2 hz).2.1.false)
    rw [hx, hW.1]
    change (0 : ValueLp D) x - G (x,b) = (0 : ValueLp D) x
    rw [hg, sub_zero]
  have henergy := dd2_graph_path_product p hD hH Z Z P P e e hZ hZ he he hrep hrep hder hder
    (initialTime hbc) t t.property.1
  simp only [hP₀, inner_zero_right, sub_zero, real_inner_self_eq_norm_sq] at henergy
  have hend : ‖P t‖ ^ 2 = ∫ x in D, (W.path t x - G (x,t.val)) ^ (2 : ℕ) := by
    rw [data_value_norm_sq]
    exact integral_congr_ae ((hP t).fun_comp fun r : ℝ => r ^ 2)
  have hUi : MemLp U 2 m := data_path_value_memLp hDb P U
    (W.energy.value_memLp.aestronglyMeasurable.sub hG.1.continuous.aestronglyMeasurable) hU
  have hGg : MemLp (testSpatialGradient G) p.q m := by
    rw [show m = volume.restrict (spaceTimeCylinder D b (b + H)) from data_cylinder_measure_eq ..]
    exact (memLp_testSpatialGradient hG.1 hG.2.1 p.q volume).mono_measure Measure.restrict_le_self
  have hGt : MemLp (testTimeDerivative G) 2 m := by
    rw [show m = volume.restrict (spaceTimeCylinder D b (b + H)) from data_cylinder_measure_eq ..]
    exact (memLp_testTimeDerivative hG.1 hG.2.1 2 volume).mono_measure Measure.restrict_le_self
  have hmt : mt ≤ m := Measure.prod_mono le_rfl
    (Measure.restrict_mono (Ioo_subset_Ioo_right t.property.2) le_rfl)
  have hmv : m ≤ volume := by
    rw [show m = volume.restrict (spaceTimeCylinder D b (b + H)) from data_cylinder_measure_eq ..]
    exact Measure.restrict_le_self
  have hF := memLp_flux p (ν := ν) (Λ := Λ) A hmv W.energy.gradient_memLp
  let f := fun z => inner ℝ (F z) (J z)
  let g := fun z => U z ^ (2 : ℕ)
  let r := fun z => testTimeDerivative G z * U z
  have hfi : Integrable f mt :=
    (Analysis.Internal.integrable_dual_inner p hF (W.energy.gradient_memLp.sub hGg)).mono_measure hmt
  have hgi : Integrable g mt := hUi.integrable_sq.mono_measure hmt
  have hri : Integrable r mt := (hGt.integrable_mul hUi).mono_measure hmt
  -- The scalar load cancels the datum part of the reaction pairing.
  have hbalance : ∀ᵐ τ ∂μ, e τ (Z τ) =
      - (∫ x in D, (f (x,τ.val) + parameter₀⁻¹ * g (x,τ.val) + r (x,τ.val))) := by
    have hw := hW.2
    unfold MixedSlabBalance at hw
    filter_upwards [hw, hrep, hU, hJ, W.value_eq] with τ hτ hrepτ hUτ hJτ hvτ
    let ψ := Z τ
    have hψ : (ψ.val.snd : Space n → ℝ) =ᵐ[spatialMeasure D] fun x => U (x,τ.val) := by
      change (sourceMixedInclusion p hD ψ : Space n → ℝ) =ᵐ[spatialMeasure D] _
      rw [show sourceMixedInclusion p hD ψ = P.interior τ from hrepτ]
      exact hUτ.symm
    have hflux : (fun x => inner ℝ (F (x,τ.val)) (ψ.val.fst.val.snd x)) =ᵐ[spatialMeasure D]
        fun x => f (x,τ.val) := by
      filter_upwards [hJτ] with x hx
      simp only [ψ, hx, f]
    have hderτ : B τ ψ = ∫ x in D, r (x,τ.val) := by
      rw [hBv, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hQd τ.val, hψ] with x hx hy
      rw [Real.inner_apply, hx, show (sourceMixedInclusion p hD ψ) x = _ from hy]
    have h := (hτ ψ).2.2
    simp only [Pi.zero_apply, zero_add, sub_zero] at h
    have hfiτ : Integrable (fun x => f (x,τ.val)) (spatialMeasure D) :=
      (hτ ψ).1.congr (by simpa only [Pi.zero_apply, zero_add, sub_zero] using hflux)
    have hgiτ : Integrable (fun x => g (x,τ.val)) (spatialMeasure D) :=
      (Lp.memLp (P.interior τ)).integrable_sq.congr (hUτ.symm.fun_comp fun s : ℝ => s^2)
    have hriτ : Integrable (fun x => r (x,τ.val)) (spatialMeasure D) := by
      apply (L2.integrable_inner (𝕜 := ℝ) (deriv Q τ.val) (sourceMixedInclusion p hD ψ)).congr
      filter_upwards [hQd τ.val, hψ] with x hx hy
      rw [Real.inner_apply, hx, show (sourceMixedInclusion p hD ψ) x = _ from hy]
    have hgi' : Integrable (fun x => parameter₀⁻¹ * g (x,τ.val)) (spatialMeasure D) :=
      hgiτ.const_mul _
    have hfg : Integrable (fun x => f (x,τ.val) + parameter₀⁻¹ * g (x,τ.val)) (spatialMeasure D) :=
      hfiτ.add hgi'
    rw [integral_add hfg hriτ, integral_add hfiτ hgi', integral_const_mul]
    change W.derivative τ ψ - B τ ψ = _
    rw [hderτ, ← integral_congr_ae hflux]
    simp only [L2.inner_def, Real.inner_apply] at h
    have hrx : parameter₀⁻¹ * (∫ x in D, W.path.interior τ x * (sourceMixedInclusion p hD ψ) x) =
        parameter₀⁻¹ * (∫ x in D, g (x,τ.val)) +
          ∫ x in D, G (x,τ.val) / parameter₀ * ψ.val.snd x := by
      have hload : Integrable (fun x => G (x,τ.val) / parameter₀ * ψ.val.snd x)
          (spatialMeasure D) := (hτ ψ).2.1
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add hgi' hload]
      apply integral_congr_ae
      filter_upwards [hψ, hvτ] with x hx hv
      change parameter₀⁻¹ * (W.path.interior τ x * ψ.val.snd x) =
        parameter₀⁻¹ * g (x,τ.val) + G (x,τ.val) / parameter₀ * ψ.val.snd x
      rw [← hv, hx]
      simp only [g, U, Pi.sub_apply, div_eq_mul_inv]
      ring
    rw [hrx] at h
    linarith only [h]
  have hgi' : Integrable (fun z => parameter₀⁻¹ * g z) mt := hgi.const_mul _
  have hfg : Integrable (fun z => f z + parameter₀⁻¹ * g z) mt := hfi.add hgi'
  have hfgr : Integrable (fun z => f z + parameter₀⁻¹ * g z + r z) mt := hfg.add hri
  have htested : (∫ τ, e τ (Z τ) ∂μt) =
      - ((∫ z, f z ∂mt) + parameter₀⁻¹ * (∫ z, g z ∂mt) + ∫ z, r z ∂mt) := by
    calc
      _ = ∫ τ, -(∫ x in D, f (x,τ.val) + parameter₀⁻¹ * g (x,τ.val) + r (x,τ.val)) ∂μt :=
        integral_congr_ae (ae_mono Measure.restrict_le_self hbalance)
      _ = -(∫ z, (f z + parameter₀⁻¹ * g z + r z) ∂mt) := by
        rw [integral_neg]
        congr 1
        exact data_slice_integral hDb hbc t _ hfgr
      _ = _ := by
        rw [integral_add hfg hri, integral_add hfi hgi', integral_const_mul]
  let a := fun z => ‖W.gradient z‖ ^ p.val
  let d := fun z => ‖testSpatialGradient G z‖ ^ p.val
  let s := fun z => testTimeDerivative G z ^ (2 : ℕ)
  have hint (v : Space n × ℝ → HilbertVec n) (hv : MemLp v p.q m) :
      Integrable (fun z => ‖v z‖ ^ p.val) mt := by
    simpa only [p.q_toReal] using (hv.mono_measure hmt).integrable_norm_rpow
      (ENNReal.ofReal_pos.mpr p.pos).ne' ENNReal.ofReal_ne_top
  have hai : Integrable a mt := hint _ W.energy.gradient_memLp
  have hdi : Integrable d mt := hint _ hGg
  have hsi : Integrable s mt := hGt.integrable_sq.mono_measure hmt
  have hspace : ν / 2 * (∫ z, a z ∂mt) - K * (∫ z, d z ∂mt) ≤ ∫ z, f z ∂mt := by
    have hpw : ∀ᵐ z ∂mt, ν / 2 * a z - K * d z ≤ f z := by
      filter_upwards [ae_mono (hmt.trans hmv) hA.growth, ae_mono (hmt.trans hmv) hA.coercive]
        with z hg hc
      exact hYoung (F z) (W.gradient z) (testSpatialGradient G z) (hg _) (hc _)
    have h := integral_mono_ae ((hai.const_mul (ν / 2)).sub (hdi.const_mul K)) hfi hpw
    change (∫ z, ν / 2 * a z - K * d z ∂mt) ≤ _ at h
    rwa [integral_sub (hai.const_mul (ν / 2)) (hdi.const_mul K), integral_const_mul,
      integral_const_mul] at h
  have htime : -(1 / (2 * parameter₀)) * (∫ z, g z ∂mt) - parameter₀ / 2 * (∫ z, s z ∂mt) ≤ ∫ z, r z ∂mt := by
    have hpw (z : Space n × ℝ) : -(1 / (2 * parameter₀)) * g z - parameter₀ / 2 * s z ≤ r z := by
      have hh := mul_nonneg (inv_nonneg.mpr hparameter.le) (sq_nonneg (U z + parameter₀ * testTimeDerivative G z))
      dsimp only [g, s, r]
      field_simp
      field_simp at hh
      nlinarith only [hh]
    have h := integral_mono_ae ((hgi.const_mul (-(1 / (2 * parameter₀)))).sub (hsi.const_mul (parameter₀ / 2))) hri
      (ae_of_all _ hpw)
    change (∫ z, -(1 / (2 * parameter₀)) * g z - parameter₀ / 2 * s z ∂mt) ≤ _ at h
    rwa [integral_sub (hgi.const_mul (-(1 / (2 * parameter₀)))) (hsi.const_mul (parameter₀ / 2)), integral_const_mul,
      integral_const_mul] at h
  rw [htested, hend] at henergy
  rw [← data_cylinder_measure_eq D b t.val]
  change _ / 2 + ν / 2 * (∫ z, a z ∂mt) + 1 / (2 * parameter₀) * (∫ z, g z ∂mt) ≤
    K * (∫ z, d z ∂mt) + parameter₀ / 2 * (∫ z, s z ∂mt)
  have hparameterEq : parameter₀⁻¹ = 2 * (1 / (2 * parameter₀)) := by field_simp
  rw [hparameterEq] at henergy
  linarith only [henergy, hspace, htime]

open scoped Topology


/-- Identify the bounded source on the whole open reaction cylinder. -/
theorem data_reaction_bounded_source {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A] (D : Set (Space n))
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) (b c : ℝ) (hbc : b < c)
    (G : (Space n × ℝ → ℝ))
    (hG : ContDiff ℝ (⊤ : ℕ∞) G ∧ HasCompactSupport G ∧ tsupport G ⊆ (spaceTimeCylinder D b c))
    (parameter₀ : ℝ) (hparameter : 0 < parameter₀) (W : CorrectionSlab p hD b c)
    (hW : SolvesDataReaction hbc A G parameter₀ W)
    (hbound : (∀ᵐ z ∂(volume.restrict (spaceTimeCylinder D b c)),
      |W.value z| ≤ (⨆ y : (spaceTimeCylinder D b c), |G y|))) :
    PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D b c) W.value W.gradient
      (reactionSource G W.value parameter₀) := by
  let Q := spaceTimeCylinder D b c
  let m := cylinderMeasure D b c
  let S := reactionSource G W.value parameter₀
  let M := ⨆ y : Q, |G y|
  have hm : m = volume.restrict Q := data_cylinder_measure_eq D b c
  let : IsFiniteMeasureOnCompacts m := hm.symm ▸
    inferInstanceAs (IsFiniteMeasureOnCompacts (volume.restrict Q))
  have hQ : IsOpen Q := hD.prod isOpen_Ioo
  have hP : IsPStructure p ν Λ A := IsResolutivityStructure.toIsPStructure
  let : IsFiniteMeasure (spatialMeasure D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  have hg (z : Q) : |G z| ≤ M := le_ciSup
    ((hG.1.continuous.abs.bddAbove_range_of_hasCompactSupport hG.2.1.abs).mono
      (range_comp_subset_range Subtype.val (fun z => |G z|))) z
  have hval : MemLp W.value p.q (volume.restrict Q) := hm ▸ W.energy.value_memLp
  have hs : MemLp S ∞ (volume.restrict Q) := by
    refine memLp_top_of_bound
      ((hG.1.continuous.aemeasurable.sub hval.aemeasurable).div_const parameter₀).aestronglyMeasurable
      ((M + M) / parameter₀) ?_
    filter_upwards [ae_restrict_mem hQ.measurableSet, hbound] with z hz hw
    change |(G z - W.value z) / parameter₀| ≤ (M + M) / parameter₀
    rw [abs_div, abs_of_pos hparameter]
    apply div_le_div_of_nonneg_right _ hparameter.le
    exact (by simpa only [Real.norm_eq_abs] using norm_sub_le (G z) (W.value z) :
      |G z - W.value z| ≤ |G z| + |W.value z|).trans (add_le_add (hg ⟨z, hz⟩) hw)
  have hraw := Equation.Internal.Comparison.coherentGradient_hasRawEnergy
    hval.aestronglyMeasurable (Equation.LocalEnergy.Weak.HasEnergyOn.Internal.toLocalEnergy W.energy).open_carriers.2
  refine ⟨PParabolic.Coefficient.WeakData.of_rawEnergy (ν := ν) (Λ := Λ) hQ hraw hs, fun φ => ?_⟩
  have hbal := ((coefficient_approximation_problem hn p D hD hDb b c hbc A G hG
    parameter₀ hparameter W).mp hW).2
  obtain ⟨ψ, hψ, hψv, hψg, htime⟩ := Internal.smooth_data_mixed_joint_test hDb hbc W φ
  let T (z : Space n × ℝ) := W.value z * testTimeDerivative φ.val z
  let F (z : Space n × ℝ) := inner ℝ (A z (W.gradient z)) (testSpatialGradient φ.val z)
  let L (z : Space n × ℝ) := S z * φ.val z
  let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  have hT : Integrable T m := W.energy.value_memLp.integrable_mul
    (memLp_testTimeDerivative φ.property.1 φ.property.2.1 p.dual.q m)
  have hF : Integrable F m := Analysis.Internal.integrable_dual_inner p
    (memLp_flux p (ν := ν) (Λ := Λ) A (hm.symm ▸ Measure.restrict_le_self)
      W.energy.gradient_memLp)
    (memLp_testSpatialGradient φ.property.1 φ.property.2.1 p.q m)
  have hL : Integrable L m := hm.symm ▸ PParabolic.Coefficient.integrable_source_mul_test hs φ
  have hfub (f : Space n × ℝ → ℝ) (hf : Integrable f m) :
      (∫ z, f z ∂m) =
        ∫ t : Time b c, ∫ x, f (x,t.val) ∂spatialMeasure D ∂timeMeasure b c := by
    rw [integral_timeMeasure_comp (fun t => ∫ x, f (x,t) ∂spatialMeasure D)]
    exact integral_prod_symm f hf
  have hψInt := FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p W.derivative_memLp hψ
  have hFInt : Integrable (fun t : Time b c => ∫ x, F (x,t.val) ∂spatialMeasure D)
      (timeMeasure b c) := memLp_one_iff_integrable.mp
    (Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mpr
      (memLp_one_iff_integrable.mpr hF.integral_prod_right))
  have hslice : ∀ᵐ t ∂timeMeasure b c, W.derivative t (ψ t) +
      (∫ x, F (x,t.val) ∂spatialMeasure D) = ∫ x, L (x,t.val) ∂spatialMeasure D := by
    filter_upwards [hbal, W.value_eq] with t ht hv
    let ψ₀ := sourceMixedInclusion p hD (ψ t)
    have h := (ht (ψ t)).2.2
    simp only [Pi.zero_apply, zero_add, sub_zero] at h
    have hflux : (∫ x in D, inner ℝ (A (x,t.val) (W.gradient (x,t.val))) ((ψ t).val.fst.val.snd x)) =
        ∫ x, F (x,t.val) ∂spatialMeasure D :=
      integral_congr_ae ((hψg t).mono fun x hx => congrArg
        (inner ℝ (A (x,t.val) (W.gradient (x,t.val)))) hx)
    have hreact : Integrable (fun x => inner ℝ (W.path.interior t x) (ψ₀ x))
        (spatialMeasure D) := L2.integrable_inner (W.path.interior t) ψ₀
    have hsource : (∫ x in D, G (x,t.val) / parameter₀ * (ψ t).val.snd x) -
        parameter₀⁻¹ * inner ℝ (W.path.interior t) ψ₀ =
        ∫ x, L (x,t.val) ∂spatialMeasure D := by
      rw [L2.inner_def, ← integral_const_mul, ← integral_sub (ht (ψ t)).2.1 (hreact.const_mul _)]
      apply integral_congr_ae
      filter_upwards [hψv t, hv] with x hx hw
      change G (x,t.val) / parameter₀ * ψ₀ x -
        parameter₀⁻¹ * inner ℝ (W.path.interior t x) (ψ₀ x) = L (x,t.val)
      rw [Real.inner_apply, hx, ← hw]
      simp only [L, S, reactionSource, div_eq_mul_inv]
      ring
    rw [hflux] at h
    rw [← hsource]
    linarith only [h]
  have hEq := integral_congr_ae hslice
  rw [integral_add hψInt hFInt, htime, ← hfub T hT, ← hfub F hF, ← hfub L hL] at hEq
  change (∫ z, PParabolic.Coefficient.weakIntegrand A W.value W.gradient φ z
    ∂volume.restrict Q) = ∫ z, L z ∂volume.restrict Q
  rw [← hm]
  simp only [PParabolic.Coefficient.weakIntegrand, neg_mul]
  change (∫ z, -T z + F z ∂m) = ∫ z, L z ∂m
  have hneg : Integrable (fun z => -T z) m := hT.neg
  rw [integral_add hneg hF, integral_neg]
  exact hEq

private theorem data_eLpNorm_two_pow {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f 2 μ) :
    eLpNorm f 2 μ ^ (2 : ℝ) = ENNReal.ofReal (∫ z, (f z) ^ (2 : ℕ) ∂μ) := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := μ) (p := 2) (by norm_num) hf.aestronglyMeasurable
  rw [ofReal_integral_eq_lintegral_ofReal hf.integrable_sq (ae_of_all _ fun z => sq_nonneg (f z))]
  have h' : eLpNorm f 2 μ ^ (2 : ℝ) = ∫⁻ z, ‖f z‖ₑ ^ (2 : ℝ) ∂μ := by
    simpa only [NNReal.coe_ofNat, ENNReal.coe_ofNat] using h
  rw [h']
  apply lintegral_congr
  intro z
  calc
    ‖f z‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖f z‖ ^ (2 : ℝ)) := by
      rw [← ofReal_norm (f z), ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
    _ = _ := by rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

set_option linter.unusedVariables false in
/-- At the terminal time the spacetime energy term gives the uniform squared error rate. -/
theorem data_reaction_l2_error {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A] (D : Set (Space n))
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) (b c : ℝ) (hbc : b < c)
    (G : (Space n × ℝ → ℝ))
    (hG : ContDiff ℝ (⊤ : ℕ∞) G ∧ HasCompactSupport G ∧ tsupport G ⊆ (spaceTimeCylinder D b c)) :
    ∃ K : ℝ, 0 < K ∧ (∀ (parameter : {r : ℝ // 0 < r}) (W : CorrectionSlab p hD b c),
      SolvesDataReaction hbc A G parameter.val W → parameter.val ≤ 1 →
      (∫ z in (spaceTimeCylinder D b c), (W.value z - G z) ^ (2 : ℕ)) ≤ K * parameter.val) ∧
      ∀ (W : {parameter : ℝ // 0 < parameter} → CorrectionSlab p hD b c)
        (hW : ∀ parameter : {parameter : ℝ // 0 < parameter},
          SolvesDataReaction hbc A G parameter.val (W parameter)),
        Tendsto (fun parameter : {r : ℝ // 0 < r} =>
          eLpNorm ((W parameter).value - G) 2 (volume.restrict (spaceTimeCylinder D b c)))
          (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) := by
  have hP : IsPStructure p ν Λ A := IsResolutivityStructure.toIsPStructure
  obtain ⟨C, hC, henergy⟩ := data_reaction_energy hn p ν Λ hP.ν_pos hP.Λ_pos
  let Q := spaceTimeCylinder D b c
  let μ := volume.restrict Q
  let X := ∫ z in Q, ‖testSpatialGradient G z‖ ^ p.val
  let Y := ∫ z in Q, (testTimeDerivative G z) ^ (2 : ℕ)
  let K := 2 * C * X + Y + 1
  have hX : 0 ≤ X := integral_nonneg fun z => Real.rpow_nonneg (norm_nonneg _) _
  have hY : 0 ≤ Y := integral_nonneg fun z => sq_nonneg _
  have hK : 0 < K := by positivity
  have hr (parameter : {r : ℝ // 0 < r}) (W : CorrectionSlab p hD b c)
      (hW : SolvesDataReaction hbc A G parameter.val W) (hsmall : parameter.val ≤ 1) :
      (∫ z in Q, (W.value z - G z) ^ (2 : ℕ)) ≤ K * parameter.val := by
    have h := henergy A D hD hDb b c hbc G hG parameter.val parameter.property W hW
      (terminalTime hbc)
    let E := ∫ z in Q, (W.value z - G z) ^ (2 : ℕ)
    let U := ∫ x in D, (W.path (terminalTime hbc) x - G (x,c)) ^ (2 : ℕ)
    let J := ∫ z in Q, ‖W.gradient z‖ ^ p.val
    change U / 2 + ν / 2 * J + 1 / (2 * parameter.val) * E ≤ C * X + parameter.val / 2 * Y at h
    have hU : 0 ≤ U := integral_nonneg fun x => sq_nonneg _
    have hJ : 0 ≤ ν / 2 * J := mul_nonneg (half_pos hP.ν_pos).le
      (integral_nonneg fun z => Real.rpow_nonneg (norm_nonneg _) _)
    have hY' : parameter.val / 2 * Y ≤ Y / 2 := by
      linarith only [mul_le_mul_of_nonneg_right hsmall hY]
    have hE : E / (2 * parameter.val) ≤ K / 2 := by
      rw [one_div] at h
      rw [div_eq_inv_mul]
      dsimp only [K]
      linarith only [h, hU, hJ, hY']
    have hE' := (div_le_iff₀ (mul_pos zero_lt_two parameter.property)).mp hE
    calc E ≤ K / 2 * (2 * parameter.val) := hE'
      _ = K * parameter.val := by ring
  refine ⟨K, hK, hr, ?_⟩
  intro W hW
  let l := comap (Subtype.val : {r : ℝ // 0 < r} → ℝ) (𝓝[>] (0 : ℝ))
  have hparam : Tendsto (Subtype.val : {r : ℝ // 0 < r} → ℝ) l (𝓝 0) :=
    tendsto_comap.mono_right nhdsWithin_le_nhds
  have hupper : Tendsto (fun r : {r : ℝ // 0 < r} =>
      (ENNReal.ofReal (K * r.val)) ^ (1 / 2 : ℝ)) l (𝓝 0) := by
    have ht : Tendsto (fun r : {r : ℝ // 0 < r} => K * r.val) l (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := K)).mul hparam
    have ho : Tendsto (fun r => ENNReal.ofReal (K * r.val)) l (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal ht
    have hpow := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0
    simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      using hpow.comp ho
  refine tendsto_const_nhds.squeeze' hupper (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hparam.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with r hr'
  have hWm : MemLp (W r).value 2 μ := by
    change MemLp _ 2 (volume.restrict (spaceTimeCylinder D b c))
    rw [← data_cylinder_measure_eq]
    exact data_path_value_memLp hDb (W r).path (W r).value
      (W r).energy.value_memLp.aestronglyMeasurable (W r).value_eq
  have hGm : MemLp G 2 μ :=
    (hG.1.continuous.memLp_of_hasCompactSupport hG.2.1).mono_measure Measure.restrict_le_self
  have hb := ENNReal.ofReal_le_ofReal (hr r (W r) (hW r) hr'.le)
  change ENNReal.ofReal (∫ z, ((W r).value - G) z ^ (2 : ℕ) ∂μ) ≤ _ at hb
  rw [← data_eLpNorm_two_pow (hWm.sub hGm)] at hb
  have hroot := ENNReal.rpow_le_rpow hb (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  rwa [← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one] at hroot

end DataReactionEstimates

open MeasureTheory

set_option linter.unusedVariables false in
/-- A bounded structural weak solution has a continuous representative with the same gradient. -/
theorem bounded_homogeneous_interior_continuous_representative {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsPStructure p ν Λ A] (D : Set (Space n)) (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (b c : ℝ) (hbc : b < c) (v : (Space n × ℝ → ℝ))
    (J : (Space n × ℝ → HilbertVec n))
    (hv : PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D b c) v J)
    (M : ℝ) (hM : (∀ᵐ z ∂(volume.restrict (spaceTimeCylinder D b c)), |v z| ≤ M)) :
    ∃ w : (Space n × ℝ → ℝ), ContinuousOn w (spaceTimeCylinder D b c) ∧
      w =ᵐ[volume.restrict (spaceTimeCylinder D b c)] v ∧
      PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D b c) w J := by
  have hA : IsPStructure p ν Λ A := inferInstance
  obtain ⟨_, _, _, _, _, hmod⟩ :=
    PParabolic.Coefficient.Internal.bounded_homogeneous_interior_modulus_open
      hn p ν Λ hA.ν_pos hA.Λ_pos (spaceTimeCylinder D b c) (hD.prod isOpen_Ioo) ∅ isCompact_empty (empty_subset _) M
  obtain ⟨w, hw, hwae, _⟩ := hmod A v ⟨J, hv⟩ hM
  refine ⟨w, hw, hwae, WeakData.of_rawEnergy (ν := ν) (Λ := Λ) hv.1.isOpen
    (Equation.LocalEnergy.Weak.raw_energy_congr_ae_open hv.1.rawEnergy hwae.symm)
    hv.1.source_memLp, ?_⟩
  intro φ
  have heq : weakIntegrand A w J φ =ᵐ[volume.restrict (spaceTimeCylinder D b c)]
      weakIntegrand A v J φ := by
    filter_upwards [hwae] with z hz
    simp only [weakIntegrand, hz]
  rw [integral_congr_ae heq]
  exact hv.2 φ

section RoughReactionLift

open Set Filter MeasureTheory
open scoped ENNReal InnerProductSpace ContDiff Topology NNReal BoundedContinuousFunction

open FunctionSpaces (ValueLp spatialMeasure)
open FunctionSpaces.DirichletSpace (zeroExtension_indicator_ae)
open FunctionSpaces.Evolution
open FunctionSpaces.Internal (sourceMixedInclusion sourceMixedInclusion_injective)
open Equation.LocalEnergy.Weak (HasEnergyOn)
open Equation.LocalEnergy.Weak.Trace (closedWindowInclusion)
open Equation.Internal.LocalEnergy.Weak.Trace (spatialRestrictPath restrictValue restrictValue_ae)
open Existence.Internal.Resolutivity.Dirichlet (HasDD2GraphDerivative)

set_option maxHeartbeats 850000 in
private noncomputable def dataExtendGraph {n : ℕ} (p : Exponent) {E D : Set (Space n)}
    (hE : IsOpen E) (hD : IsOpen D) (hED : E ⊆ D) :
    MixedGraph p hE →L[ℝ] MixedGraph p hD := by
  let ext (v : MixedGraph p hE) : MixedGraph p hD :=
    ⟨WithLp.toLp 1 (slab_zeroTraceExtension hE hD hED v.val.fst,
      slab_zeroExtensionLp hE v.val.snd),
      (slab_zeroExtensionLp_ae hE v.val.fst.val.fst).trans
        ((zeroExtension_indicator_ae (hoU := hE) v.property).trans
          (slab_zeroExtensionLp_ae hE v.val.snd).symm)⟩
  have he (v : MixedGraph p hE) :
      (sourceMixedInclusion p hD (ext v) : Space n → ℝ) =ᵐ[spatialMeasure D]
        E.indicator (sourceMixedInclusion p hE v : Space n → ℝ) :=
    slab_zeroExtensionLp_ae hE v.val.snd
  refine LinearMap.mkContinuous
    { toFun := ext
      map_add' v w := ?_
      map_smul' r v := ?_ } 1 ?_
  · apply sourceMixedInclusion_injective p hD
    refine Eq.trans ?_ ((sourceMixedInclusion p hD).map_add (ext v) (ext w)).symm
    apply Lp.ext
    filter_upwards [he (v + w), he v, he w,
      Lp.coeFn_add (sourceMixedInclusion p hD (ext v)) (sourceMixedInclusion p hD (ext w)),
      zeroExtension_indicator_ae (hoU := hE)
        (Lp.coeFn_add (sourceMixedInclusion p hE v) (sourceMixedInclusion p hE w))]
      with x hsum hv hw hadd hi
    have hs : sourceMixedInclusion p hE (v + w) =
        sourceMixedInclusion p hE v + sourceMixedInclusion p hE w := map_add _ _ _
    rw [hs] at hsum
    rw [hsum, hi, hadd, Pi.add_apply, hv, hw]
    exact congrFun (Set.indicator_add E _ _) x
  · apply sourceMixedInclusion_injective p hD
    refine Eq.trans ?_ ((sourceMixedInclusion p hD).map_smul r (ext v)).symm
    apply Lp.ext
    filter_upwards [he (r • v), he v, Lp.coeFn_smul r (sourceMixedInclusion p hD (ext v)),
      zeroExtension_indicator_ae (hoU := hE) (Lp.coeFn_smul r (sourceMixedInclusion p hE v))]
      with x hrv hv hsm hi
    have hs : sourceMixedInclusion p hE (r • v) = r • sourceMixedInclusion p hE v :=
      (sourceMixedInclusion p hE).map_smul r v
    rw [hs] at hrv
    change (sourceMixedInclusion p hD (ext (r • v)) : Space n → ℝ) x =
      (r • sourceMixedInclusion p hD (ext v) : ValueLp D) x
    change (r • sourceMixedInclusion p hD (ext v) : ValueLp D) x =
      r • (sourceMixedInclusion p hD (ext v) : Space n → ℝ) x at hsm
    calc
      _ = E.indicator (r • (sourceMixedInclusion p hE v : Space n → ℝ)) x :=
        hrv.trans hi
      _ = r • E.indicator (sourceMixedInclusion p hE v : Space n → ℝ) x :=
        Set.indicator_const_smul_apply E r _ x
      _ = _ := (congrArg (r • ·) hv.symm).trans hsm.symm
  · intro v
    change ‖ext v‖ ≤ 1 * ‖v‖
    rw [one_mul, FunctionSpaces.Internal.sourceMixedGraph_norm p hD,
      FunctionSpaces.Internal.sourceMixedGraph_norm p hE]
    apply le_of_eq
    congr 1
    · change ‖(slab_zeroTraceExtension hE hD hED v.val.fst).val‖ = ‖v.val.fst.val‖
      have hp : 0 < p.q.toReal := by rw [Exponent.q_toReal]; exact p.pos
      rw [WithLp.prod_norm_eq_add hp, WithLp.prod_norm_eq_add hp]
      change (‖slab_zeroExtensionLp hE (D₀ := D) v.val.fst.val.fst‖ ^ p.q.toReal +
        ‖slab_zeroExtensionLp hE (D₀ := D) v.val.fst.val.snd‖ ^ p.q.toReal) ^ (1 / p.q.toReal) = _
      rw [slab_zeroExtensionLp_norm hE hED, slab_zeroExtensionLp_norm hE hED]
    · exact slab_zeroExtensionLp_norm hE hED v.val.snd

set_option maxHeartbeats 850000 in
private theorem data_restrict_graph_inner {n : ℕ} (p : Exponent) {E D : Set (Space n)}
    (hE : IsOpen E) (hD : IsOpen D) (hED : E ⊆ D) (U : ValueLp D) (v : MixedGraph p hE) :
    inner ℝ (restrictValue hED U) (sourceMixedInclusion p hE v) =
      inner ℝ U (sourceMixedInclusion p hD (dataExtendGraph p hE hD hED v)) := by
  rw [L2.inner_def, L2.inner_def]
  have houter : (fun x => inner ℝ (U x) (sourceMixedInclusion p hD
      (dataExtendGraph p hE hD hED v) x)) =ᵐ[spatialMeasure D]
      E.indicator (fun x => inner ℝ (U x) (sourceMixedInclusion p hE v x)) := by
    have hrep : (sourceMixedInclusion p hD (dataExtendGraph p hE hD hED v) : Space n → ℝ)
        =ᵐ[spatialMeasure D] E.indicator (sourceMixedInclusion p hE v : Space n → ℝ) :=
      slab_zeroExtensionLp_ae (D₀ := D) hE v.val.snd
    filter_upwards [hrep] with x hx
    refine (congrArg (inner ℝ (U x)) hx).trans ?_
    by_cases h : x ∈ E
    · simp only [indicator_of_mem h]
    · simp only [indicator_of_notMem h, inner_zero_right]
  rw [integral_congr_ae houter, integral_indicator hE.measurableSet]
  change _ = ∫ x, _ ∂(volume.restrict D).restrict E
  rw [Measure.restrict_restrict_of_subset hED]
  apply integral_congr_ae
  filter_upwards [restrictValue_ae hED U] with x hx
  exact congrArg (fun a : ℝ => inner ℝ a (sourceMixedInclusion p hE v x)) hx

private theorem data_precompose_dual {ι X Y : Type*} [MeasurableSpace ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (J : X →L[ℝ] Y) {d : ι → StrongDual ℝ Y} {μ : Measure ι} {q : ℝ≥0∞}
    (hd : MemLp d q μ) : MemLp (fun t => (d t).comp J) q μ :=
  ((ContinuousLinearMap.compL ℝ X Y ℝ).flip J).comp_memLp' hd

set_option maxHeartbeats 850000 in
set_option linter.unusedVariables false in
/-- Restrict the solved reaction lift to its actual closed local Hilbert path. -/
theorem data_reaction_rough_lift {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A] (D : Set (Space n))
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) (b c : ℝ) (hbc : b < c)
    (G : (Space n × ℝ → ℝ))
    (hG : ContDiff ℝ (⊤ : ℕ∞) G ∧ HasCompactSupport G ∧ tsupport G ⊆ (spaceTimeCylinder D b c))
    (parameter₀ : ℝ) (hparameter : 0 < parameter₀) (W : CorrectionSlab p hD b c)
    (hW : SolvesDataReaction hbc A G parameter₀ W) (E : Set (Space n))
    (hE : IsOpen E) (hEb : Bornology.IsBounded E) (s t : ℝ) (hst : s < t)
    (hED : closure (spaceTimeCylinder E s t) ⊆ (spaceTimeCylinder D b c)) :
    ∃ P : HPath E s t, (∀ t₀ : ClosedTime s t, ∀ t₁ : ClosedTime b c, t₀.val = t₁.val →
      (P t₀ : Space n → ℝ) =ᵐ[spatialMeasure E] (W.path t₁ : Space n → ℝ)) ∧
      HasEnergyOn p E s t W.value W.gradient ∧
      ∃ e : Time s t → StrongDual ℝ (MixedGraph p hE), MemLp e p.dual.q (timeMeasure s t) ∧
        HasDD2GraphDerivative p hE P e := by
  by_cases hempty : E = ∅
  · have hm : spatialMeasure E = 0 := by simp [hempty, spatialMeasure]
    have hμ : Equation.LocalEnergy.Weak.cylinderMeasure E s t = 0 := by
      simp [Equation.LocalEnergy.Weak.cylinderMeasure, hm]
    have hae (f g : Space n → ℝ) : f =ᵐ[spatialMeasure E] g := by
      simp only [hm, ae_zero, Filter.EventuallyEq, Filter.eventually_bot]
    refine ⟨0, fun t₀ t₁ _ => hae _ _, ⟨?_, ?_, ?_⟩, 0, MemLp.zero, ⟨?_⟩⟩
    · simp [hμ]
    · simp [hμ]
    · exact ae_of_all _ fun _ _ _ _ _ _ => by simp [hempty]
    · intro v φ _ _ _
      simp [HPath.interior]
  · obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hempty
    have hsub : spaceTimeCylinder E s t ⊆ spaceTimeCylinder D b c := subset_closure.trans hED
    have hEsub : E ⊆ D := fun y hy => (hsub (show (y,(s+t)/2) ∈ spaceTimeCylinder E s t from
      ⟨hy, by linarith only [hst], by linarith only [hst]⟩)).1
    have htime : Ioo s t ⊆ Ioo b c := fun r hr => (hsub
      (show (x,r) ∈ spaceTimeCylinder E s t from ⟨hx, hr⟩)).2
    have htime' : Icc s t ⊆ Icc b c := by
      rw [← closure_Ioo hst.ne, ← closure_Ioo hbc.ne]
      exact closure_mono htime
    have hbs : b ≤ s := (htime' (left_mem_Icc.mpr hst.le)).1
    have htc : t ≤ c := (htime' (right_mem_Icc.mpr hst.le)).2
    let V := restrict_correction_slab hbs htc W
    let P := spatialRestrictPath hEsub V.path
    let J := dataExtendGraph p hE hD hEsub
    let e : Time s t → StrongDual ℝ (MixedGraph p hE) := fun r => (V.derivative r).comp J
    have he : MemLp e p.dual.q (timeMeasure s t) := data_precompose_dual J V.derivative_memLp
    refine ⟨P, ?_, HasEnergyOn.Internal.restrict W.energy hEsub htime, e, he, ⟨?_⟩⟩
    · intro t₀ t₁ ht
      change (restrictValue hEsub (W.path (closedWindowInclusion hbs htc t₀)) :
        Space n → ℝ) =ᵐ[spatialMeasure E] W.path t₁
      rw [show closedWindowInclusion hbs htc t₀ = t₁ from Subtype.ext ht]
      exact restrictValue_ae hEsub _
    · intro v φ hφ hcφ hsφ
      calc
        _ = ∫ r, inner ℝ (V.path.interior r) (sourceMixedInclusion p hD (J v)) *
            deriv φ r.val ∂timeMeasure s t := by
          apply integral_congr_ae
          exact ae_of_all _ fun r => congrArg (· * deriv φ r.val)
            (data_restrict_graph_inner p hE hD hEsub (V.path.interior r) v)
        _ = _ := V.derivative_eq.test (J v) φ hφ hcφ hsφ

end RoughReactionLift

section HomogeneousReactionReplacement

open FunctionSpaces (spatialMeasure)
open FunctionSpaces.Evolution
open FunctionSpaces.Internal.Evolution (integral_timeMeasure_comp integrable_dual_pairing_time)
open Equation.LocalEnergy.Weak (cylinderMeasure testSpatialGradient testTimeDerivative)
open Equation.Internal.LocalEnergy.Weak (memLp_testSpatialGradient memLp_testTimeDerivative)

set_option linter.unusedVariables false in
set_option maxHeartbeats 850000 in
/-- Solve the shifted mixed evolution and cancel the two signed sources on the inner cylinder. -/
theorem data_reaction_homogeneous_replacement {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A] (D : Set (Space n))
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) (b c : ℝ) (hbc : b < c)
    (G : (Space n × ℝ → ℝ))
    (hG : ContDiff ℝ (⊤ : ℕ∞) G ∧ HasCompactSupport G ∧ tsupport G ⊆ (spaceTimeCylinder D b c))
    (parameter₀ : ℝ) (hparameter : 0 < parameter₀) (W : CorrectionSlab p hD b c)
    (hW : SolvesDataReaction hbc A G parameter₀ W) (E : Set (Space n)) (hE : IsOpen E)
    (hEb : Bornology.IsBounded E) (s t : ℝ) (hst : s < t)
    (hED : closure (spaceTimeCylinder E s t) ⊆ (spaceTimeCylinder D b c)) (P : HPath E s t)
    (hP : ∀ t₀ : ClosedTime s t, ∀ t₁ : ClosedTime b c, t₀.val = t₁.val →
      (P t₀ : Space n → ℝ) =ᵐ[spatialMeasure E] (W.path t₁ : Space n → ℝ)) :
    ∃ V : CorrectionSlab p hE s t, V.path (initialTime hst) = 0 ∧
      V.Solves A W.gradient (-reactionSource G W.value parameter₀) ∧
      PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder E s t)
        (W.value + V.value) (W.gradient + V.gradient) := by
  let Q := spaceTimeCylinder E s t
  let m := cylinderMeasure E s t
  let f := reactionSource G W.value parameter₀
  have hm : m = volume.restrict Q := data_cylinder_measure_eq E s t
  let : IsFiniteMeasureOnCompacts m := hm.symm ▸
    inferInstanceAs (IsFiniteMeasureOnCompacts (volume.restrict Q))
  have hm_le : cylinderMeasure E s t ≤ volume := by
    change m ≤ volume
    rw [hm]
    exact Measure.restrict_le_self
  have hQ : IsOpen Q := hE.prod isOpen_Ioo
  have hsub : Q ⊆ spaceTimeCylinder D b c := subset_closure.trans hED
  have hPstr : IsPStructure p ν Λ A := IsResolutivityStructure.toIsPStructure
  let : IsFiniteMeasure (spatialMeasure E) := isFiniteMeasure_restrict.mpr hEb.measure_lt_top.ne
  have hbound := (data_reaction_constant_bounds hn p ν Λ A D hD hDb b c hbc G hG
    parameter₀ hparameter W hW).mono fun _ hz => abs_le.mpr hz
  have hbase := (data_reaction_bounded_source hn p ν Λ A D hD hDb b c hbc G hG
    parameter₀ hparameter W hW hbound).restrict hQ hsub
  obtain ⟨_, _, henergy, _⟩ :=
    data_reaction_rough_lift hn p ν Λ A D hD hDb b c hbc G hG
      parameter₀ hparameter W hW E hE hEb s t hst hED
  obtain ⟨V, hV, hV₀⟩ :=
    ((exists_specialized_mixed_slab_evolution hn p ν Λ A E hE hEb s t hst).1
      inferInstance).2.2.1 G W.value parameter₀ W.gradient hparameter henergy hbase.1.source_memLp
  refine ⟨V, hV₀, hV, ?_⟩
  let J := fun z => A z (W.gradient z + V.gradient z) - A z (W.gradient z)
  have hJ : MemLp J p.dual.q m := by
    exact (memLp_flux p (ν := ν) (Λ := Λ) A hm_le
      (henergy.gradient_memLp.add V.energy.gradient_memLp)).sub
      (memLp_flux p (ν := ν) (Λ := Λ) A hm_le
        henergy.gradient_memLp)
  have htotal := Equation.LocalEnergy.Weak.HasEnergyOn.Internal.add_raw hE hEb henergy V.energy
  refine ⟨PParabolic.Coefficient.WeakData.of_rawEnergy (ν := ν) (Λ := Λ) hQ
      (Equation.LocalEnergy.Weak.HasEnergyOn.Internal.toRawHasEnergyOnOpen htotal) MemLp.zero,
    fun φ => ?_⟩
  obtain ⟨ψ, hψ, hψv, hψg, htime⟩ := Internal.smooth_data_mixed_joint_test hEb hst V φ
  let T (z : Space n × ℝ) := -V.value z * testTimeDerivative φ.val z
  let F (z : Space n × ℝ) := inner ℝ (J z) (testSpatialGradient φ.val z)
  let L (z : Space n × ℝ) := f z * φ.val z
  let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  have hT : Integrable T m := V.energy.value_memLp.neg.integrable_mul
    (memLp_testTimeDerivative φ.property.1 φ.property.2.1 p.dual.q m)
  have hF : Integrable F m := Analysis.Internal.integrable_dual_inner p hJ
    (memLp_testSpatialGradient φ.property.1 φ.property.2.1 p.q m)
  have hL : Integrable L m :=
    hm.symm ▸ PParabolic.Coefficient.integrable_source_mul_test hbase.1.source_memLp φ
  have hfub (g : Space n × ℝ → ℝ) (hg : Integrable g m) :
      (∫ z, g z ∂m) =
        ∫ τ : Time s t, ∫ x, g (x,τ.val) ∂spatialMeasure E ∂timeMeasure s t := by
    rw [integral_timeMeasure_comp (fun τ => ∫ x, g (x,τ) ∂spatialMeasure E)]
    exact integral_prod_symm g hg
  have hFInt : Integrable (fun τ : Time s t => ∫ x, F (x,τ.val) ∂spatialMeasure E)
      (timeMeasure s t) := memLp_one_iff_integrable.mp
    (Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mpr
      (memLp_one_iff_integrable.mpr hF.integral_prod_right))
  have hslice : ∀ᵐ τ ∂timeMeasure s t, V.derivative τ (ψ τ) +
      (∫ x, F (x,τ.val) ∂spatialMeasure E) = ∫ x, -L (x,τ.val) ∂spatialMeasure E := by
    filter_upwards [hV] with τ hτ
    have hg : (∫ x in E, inner ℝ (J (x,τ.val)) ((ψ τ).val.fst.val.snd x)) =
        ∫ x, F (x,τ.val) ∂spatialMeasure E :=
      integral_congr_ae ((hψg τ).mono fun x hx => congrArg (inner ℝ (J (x,τ.val))) hx)
    have hv : (∫ x in E, (-f) (x,τ.val) * (ψ τ).val.snd x) =
        ∫ x, -L (x,τ.val) ∂spatialMeasure E :=
      integral_congr_ae ((hψv τ).mono fun x hx => by
        change (-f (x,τ.val)) * (ψ τ).val.snd x = _
        change (ψ τ).val.snd x = φ.val (x,τ.val) at hx
        rw [hx, neg_mul])
    exact (congrArg (V.derivative τ (ψ τ) + ·) hg).symm.trans ((hτ (ψ τ)).2.2.trans hv)
  have htime' : (∫ τ, V.derivative τ (ψ τ) ∂timeMeasure s t) = ∫ z, T z ∂m := by
    rw [htime]
    have hi : Integrable (fun z => V.value z * testTimeDerivative φ.val z) m :=
      V.energy.value_memLp.integrable_mul
        (memLp_testTimeDerivative φ.property.1 φ.property.2.1 p.dual.q m)
    simp only [T, neg_mul, integral_neg, hfub _ hi]
  have hEq := integral_congr_ae hslice
  rw [integral_add (integrable_dual_pairing_time p V.derivative_memLp hψ) hFInt,
    htime', ← hfub F hF, ← hfub (fun z => -L z) hL.neg, integral_neg] at hEq
  have hcorr : (∫ z, T z + F z ∂m) = -(∫ z, L z ∂m) := by
    rw [integral_add hT hF]
    exact hEq
  have hadd (z : Space n × ℝ) :
      PParabolic.Coefficient.weakIntegrand A (W.value + V.value) (W.gradient + V.gradient) φ z =
        PParabolic.Coefficient.weakIntegrand A W.value W.gradient φ z + (T z + F z) := by
    simp only [PParabolic.Coefficient.weakIntegrand, T, F, J, Pi.add_apply, inner_sub_left]
    ring
  simp only [Pi.zero_apply, zero_mul, integral_zero]
  simp_rw [hadd]
  rw [integral_add (hbase.1.integrableTests φ) (hm ▸ hT.add hF), hbase.2 φ, ← hm, hcorr]
  exact add_neg_cancel _

end HomogeneousReactionReplacement

section ReactionDriftComparison

open Set Filter MeasureTheory
open scoped ENNReal InnerProductSpace ContDiff

open FunctionSpaces (spatialMeasure)
open FunctionSpaces.Evolution
open FunctionSpaces.Internal (sourceMixedAdjoint sourceMixedInclusion)
open Equation.LocalEnergy.Weak (cylinderMeasure HasEnergyOn)
open Equation.Internal.LocalEnergy.Weak (ae_timeMeasure_iff ae_spatial_sections)
open Existence.Internal.Resolutivity.Dirichlet
  (HasDD2GraphDerivative dd2_graphDerivative_sub orderedLift_hpath_and_timeDerivative)
open Obstacle.Internal (sourceMixedNegativeLevelPart sourceMixedNegativeLevelPart_spec
  sourceMixedNegativeLevelPart_continuous)

/-- Compare a zero-initial correction with a spatially constant upper drift. -/
private theorem data_correction_affine_upper {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    {E : Set (Space n)} {hE : IsOpen E} (hEb : Bornology.IsBounded E)
    {s t : ℝ} (hst : s < t) (a : Space n × ℝ → HilbertVec n)
    (ha : MemLp a p.q (volume.restrict (spaceTimeCylinder E s t)))
    (q : Space n × ℝ → ℝ) (V : CorrectionSlab p hE s t) (hV : V.Solves A a q)
    (hV₀ : V.path (initialTime hst) = 0) (M : ℝ) (hM : 0 ≤ M)
    (hq : ∀ᵐ z ∂(volume.restrict (spaceTimeCylinder E s t)), q z ≤ M) :
    ∀ᵐ z ∂(volume.restrict (spaceTimeCylinder E s t)), V.value z ≤ M * (z.2 - s) := by
  let : IsFiniteMeasure (spatialMeasure E) := isFiniteMeasure_restrict.mpr hEb.measure_lt_top.ne
  let f (z : Space n × ℝ) := M * (z.2 - s)
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := by dsimp only [f]; fun_prop
  let F : Existence.Replacement.SmoothLifting E s t :=
    ⟨f, univ, isOpen_univ, subset_univ _, hf.contDiffOn⟩
  obtain ⟨L, Ld, _, hL, hLd, _⟩ := orderedLift_hpath_and_timeDerivative hE hEb F
  let J (τ : ClosedTime s t) := sourceMixedAdjoint p hE (Ld τ)
  let l (τ : Time s t) := J (Time.toClosed τ)
  have hJ : Continuous J := (sourceMixedAdjoint p hE).continuous.comp Ld.continuous
  have hl : MemLp l p.dual.q (timeMeasure s t) := Internal.memLp_interior_of_continuous_closed hJ _
  have hLder : HasDD2GraphDerivative p hE L l := by
    constructor
    intro v θ hθ hcθ hsθ
    exact neg_eq_iff_eq_neg.mp
      (Dirichlet.Internal.Resolutivity.Dirichlet.original_lift_graph_weak_time_derivative
        p hE hEb F L Ld hL hLd v θ hθ hcθ hsθ).symm
  let d := V.path - L
  have hdval (τ : ClosedTime s t) :
      ∀ᵐ x ∂spatialMeasure E, d τ x = V.path τ x - M * (τ.val - s) := by
    filter_upwards [hL τ, Lp.coeFn_sub (V.path τ) (L τ)] with x hx hsub
    change L τ x = M * (τ.val - s) at hx
    change (V.path τ - L τ) x = _
    rw [hsub, Pi.sub_apply, hx]
  let k (τ : Time s t) : Ici (0 : ℝ) :=
    ⟨M * (τ.val - s), mul_nonneg hM (sub_nonneg.mpr τ.property.1.le)⟩
  have hk : Continuous k :=
    (continuous_const.mul (continuous_subtype_val.sub continuous_const)).subtype_mk _
  let Y (τ : Time s t) := sourceMixedNegativeLevelPart hn p hE (k τ) (-V.profile τ)
  have hprof := V.profile_memLp.neg
  have hY : MemLp Y p.q (timeMeasure s t) := by
    exact hprof.of_le
      ((sourceMixedNegativeLevelPart_continuous hn p hE hEb).comp_aestronglyMeasurable
        (hk.aestronglyMeasurable.prodMk hprof.aestronglyMeasurable))
      (ae_of_all _ fun τ => (sourceMixedNegativeLevelPart_spec hn p hE (k τ) (-V.profile τ)).2.2.2)
  have hYpos : ∀ᵐ τ ∂timeMeasure s t,
      (sourceMixedInclusion p hE (Y τ) : Space n → ℝ) =ᵐ[spatialMeasure E]
        fun x => positivePart (d.interior τ x) := by
    filter_upwards [V.profile_eq] with τ hτ
    change (V.profile τ).val.snd = V.path.interior τ at hτ
    filter_upwards [(sourceMixedNegativeLevelPart_spec hn p hE (k τ) (-V.profile τ)).1,
      Lp.coeFn_neg (V.profile τ).val.snd, hdval (Time.toClosed τ)] with x hx hneg hd
    change (Y τ).val.snd x = _
    change (-(V.profile τ).val.snd) x = -(V.profile τ).val.snd x at hneg
    rw [hx]
    change max (-(M * (τ.val - s)) - (-(V.profile τ).val.snd) x) 0 = _
    rw [hneg, hτ]
    rw [positivePart, show d.interior τ x = V.path.interior τ x - M * (τ.val - s) from hd]
    rw [sub_neg_eq_add, add_comm, ← sub_eq_add_neg]
  have hini : ∀ᵐ x ∂spatialMeasure E, d (initialTime hst) x ≤ 0 := by
    have hz : ∀ᵐ x ∂spatialMeasure E, V.path (initialTime hst) x = 0 := by
      rw [hV₀]
      exact Lp.coeFn_zero _ _ _
    filter_upwards [hdval (initialTime hst), hz] with x hx hzero
    rw [hx, hzero]
    change 0 - M * (s - s) ≤ 0
    simp
  have hvals : ∀ᵐ τ ∂timeMeasure s t, (fun x => V.value (x,τ.val) - f (x,τ.val))
      =ᵐ[spatialMeasure E] (d.interior τ : Space n → ℝ) := by
    filter_upwards [V.value_eq] with τ hτ
    filter_upwards [hτ, hdval (Time.toClosed τ)] with x hx hd
    change V.value (x,τ.val) - M * (τ.val - s) = _
    rw [hx]
    exact hd.symm
  have hlpair (τ : Time s t) (ψ : MixedGraph p hE) :
      l τ ψ = ∫ x in E, M * ψ.val.snd x := by
    change inner ℝ (Ld.interior τ) (sourceMixedInclusion p hE ψ) = _
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hLd (Time.toClosed τ)] with x hx
    change Ld.interior τ x = fderiv ℝ f (x,τ.val) (0,1) at hx
    have hdf : fderiv ℝ f (x,τ.val) (0,1) = M := by
      dsimp only [f]
      rw [fderiv_const_mul (differentiableAt_snd.sub_const s), fderiv_sub_const, fderiv_snd]
      simp
    change ψ.val.snd x * Ld.interior τ x = _
    rw [hx, hdf, mul_comm]
  have hfenergy : HasEnergyOn p E s t f 0 := by
    have he := correction_affine_barrier_energy p hE hEb (b := s) (c := t) le_rfl hM
    change HasEnergyOn p E s t f (fun _ => 0)
    simpa only [f, neg_mul, neg_neg, Pi.zero_apply, neg_zero] using
      Equation.LocalEnergy.Weak.HasEnergyOn.Internal.neg_value_gradient he
  have hqtime : ∀ᵐ τ ∂timeMeasure s t, ∀ᵐ x ∂spatialMeasure E, q (x,τ.val) ≤ M :=
    ae_timeMeasure_iff.mpr (ae_spatial_sections ((data_cylinder_measure_eq E s t).symm ▸ hq))
  refine (mixed_weak_cylinder_order hn p ν Λ A E hE hEb s t hst 0 le_rfl a ha
    V.value f V.gradient 0 V.energy hfenergy d (V.derivative - l)
    (V.derivative_memLp.sub hl)
    (dd2_graphDerivative_sub p hE V.path L V.derivative l V.derivative_memLp hl V.derivative_eq hLder)
    Y hY hYpos hini hvals ?_).1
  intro φ ψ hφ _ hψ
  simp only [zero_mul, add_zero, Pi.zero_apply, Pi.sub_apply, sub_apply]
  apply integral_nonpos_of_ae
  filter_upwards [hV, hqtime, hψ] with τ hbal hqτ hψτ
  have htest : (∫ x in E, q (x,τ.val) * (ψ τ).val.snd x) ≤
      ∫ x in E, M * (ψ τ).val.snd x := by
    have hψint : Integrable ((ψ τ).val.snd : Space n → ℝ) (spatialMeasure E) :=
      (Lp.memLp (ψ τ).val.snd).integrable (by norm_num)
    apply integral_mono_ae (hbal (ψ τ)).2.1 (hψint.const_mul _)
    filter_upwards [hqτ, hψτ] with x hqx hx
    change (ψ τ).val.snd x = φ.val (x,τ.val) at hx
    exact mul_le_mul_of_nonneg_right hqx (by rw [hx]; exact hφ (x,τ.val))
  change (V.derivative τ (ψ τ) - l τ (ψ τ)) +
    (∫ x in E, inner ℝ (shiftedField A a (x,τ.val) (V.gradient (x,τ.val)))
      ((ψ τ).val.fst.val.snd x)) ≤ 0
  rw [sub_add_eq_add_sub, (hbal (ψ τ)).2.2, hlpair]
  exact sub_nonpos.mpr htest

set_option linter.unusedVariables false in
/-- Trap the homogeneous replacement between the two time drifts of the reaction solution. -/
theorem data_reaction_drift_comparison {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A] (D : Set (Space n))
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) (b c : ℝ) (hbc : b < c)
    (G : (Space n × ℝ → ℝ))
    (hG : ContDiff ℝ (⊤ : ℕ∞) G ∧ HasCompactSupport G ∧ tsupport G ⊆ (spaceTimeCylinder D b c))
    (parameter₀ : ℝ) (hparameter : 0 < parameter₀) (W : CorrectionSlab p hD b c)
    (hW : SolvesDataReaction hbc A G parameter₀ W) (E : Set (Space n)) (hE : IsOpen E)
    (hEb : Bornology.IsBounded E) (s t : ℝ) (hst : s < t)
    (hED : closure (spaceTimeCylinder E s t) ⊆ (spaceTimeCylinder D b c)) (P : HPath E s t)
    (hP : ∀ t₀ : ClosedTime s t, ∀ t₁ : ClosedTime b c, t₀.val = t₁.val →
      (P t₀ : Space n → ℝ) =ᵐ[spatialMeasure E] (W.path t₁ : Space n → ℝ))
    (V : CorrectionSlab p hE s t) (hV₀ : V.path (initialTime hst) = 0)
    (hbal : V.Solves A W.gradient (-reactionSource G W.value parameter₀))
    (hsol : PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder E s t)
      (W.value + V.value) (W.gradient + V.gradient))
    (M : ℝ) (hM : (∀ᵐ z ∂(volume.restrict (spaceTimeCylinder E s t)),
      |(reactionSource G W.value parameter₀) z| ≤ M)) :
    (∀ᵐ z ∂(volume.restrict (spaceTimeCylinder E s t)),
      |W.value z - (W.value + V.value) z| ≤ (t - s) * M) ∧
    MemLp (W.value + V.value) ∞ (volume.restrict (spaceTimeCylinder E s t)) := by
  let Q := spaceTimeCylinder E s t
  change (∀ᵐ z ∂volume.restrict Q, _) ∧ MemLp _ ∞ (volume.restrict Q)
  have hQ : IsOpen Q := hsol.1.isOpen
  by_cases hne : Q.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hne, Measure.restrict_empty]
    simp
  have hμ : volume.restrict Q ≠ 0 := by
    intro hzero
    have h := hQ.measure_ne_zero volume hne
    apply h
    rw [← Measure.restrict_apply_univ, hzero]
    simp
  let : (ae (volume.restrict Q)).NeBot := ae_neBot.mpr hμ
  obtain ⟨_, hz⟩ := hM.exists
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans hz
  have hsub : Q ⊆ spaceTimeCylinder D b c := subset_closure.trans hED
  have hle : volume.restrict Q ≤ volume.restrict (spaceTimeCylinder D b c) :=
    Measure.restrict_mono hsub le_rfl
  have hgrad : MemLp W.gradient p.q (volume.restrict (spaceTimeCylinder D b c)) :=
    (data_cylinder_measure_eq D b c) ▸ W.energy.gradient_memLp
  let q := -reactionSource G W.value parameter₀
  have hq : ∀ᵐ z ∂volume.restrict Q, -M ≤ q z ∧ q z ≤ M := by
    filter_upwards [hM] with z hz
    exact abs_le.mp (by simpa only [q, Pi.neg_apply, abs_neg] using hz)
  have hinit : ∀ᵐ x ∂spatialMeasure E, -M * (s - s) ≤ V.path (initialTime hst) x := by
    rw [hV₀]
    filter_upwards [Lp.coeFn_zero ℝ 2 (spatialMeasure E)] with x hx
    rw [hx, sub_self, mul_zero, Pi.zero_apply]
  have hlo := (correction_slab_affine_lower hn p ν Λ A hEb hst W.gradient (hgrad.mono_measure hle) q V
    hbal s M le_rfl hM₀ (hq.mono fun _ hz => hz.1) hinit).1
  have hhi := data_correction_affine_upper hn p ν Λ A hEb hst W.gradient (hgrad.mono_measure hle) q V
    hbal hV₀ M hM₀ (hq.mono fun _ hz => hz.2)
  have hVbound : ∀ᵐ z ∂volume.restrict Q, |V.value z| ≤ (t - s) * M := by
    filter_upwards [hlo, hhi, ae_restrict_mem hQ.measurableSet] with z hl hu hz
    have htime : M * (z.2 - s) ≤ (t - s) * M :=
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hz.2.2.le s) hM₀).trans_eq (mul_comm _ _)
    apply abs_le.mpr
    exact ⟨(neg_le_neg htime).trans (by simpa only [← neg_mul] using hl), hu.trans htime⟩
  refine ⟨hVbound.mono ?_, ?_⟩
  · intro z hz
    simpa only [Pi.add_apply, sub_add_eq_sub_sub, sub_self, zero_sub, abs_neg] using hz
  · let K := ⨆ y : (spaceTimeCylinder D b c), |G y|
    have hWbound : ∀ᵐ z ∂volume.restrict Q, |W.value z| ≤ K :=
      ae_mono hle ((data_reaction_constant_bounds hn p ν Λ A D hD hDb b c hbc G hG
        parameter₀ hparameter W hW).mono fun _ hz => abs_le.mpr hz)
    have hWval : MemLp W.value p.q (volume.restrict (spaceTimeCylinder D b c)) :=
      (data_cylinder_measure_eq D b c) ▸ W.energy.value_memLp
    have hVval : MemLp V.value p.q (volume.restrict Q) :=
      (data_cylinder_measure_eq E s t) ▸ V.energy.value_memLp
    refine memLp_top_of_bound ((hWval.aestronglyMeasurable.mono_measure hle).add hVval.aestronglyMeasurable)
      (K + (t - s) * M) ?_
    filter_upwards [hWbound, hVbound] with z hw hv
    exact (norm_add_le (W.value z) (V.value z)).trans (add_le_add hw hv)

end ReactionDriftComparison

end PParabolic.Coefficient.Internal

noncomputable section

namespace PParabolic.Coefficient.Internal

section SignedReactionTest


open Set Filter MeasureTheory
open FunctionSpaces.SobolevTruncation (levelGradient)
open scoped ENNReal InnerProductSpace ContDiff Topology NNReal BoundedContinuousFunction

open FunctionSpaces (ValueLp spatialMeasure ZeroTraceClass smoothSpatialGradient)
open FunctionSpaces.Evolution
open FunctionSpaces.Internal
  (sourceMixedInclusion sourceMixedGraphToSobolev sourceMixedPositivePart
    sourceMixedPositivePart_spec source_A5_positivePart_continuity basisVec)
open Equation.LocalEnergy.Weak (cylinderMeasure testTimeDerivative testSpatialGradient)
open Equation.Internal.LocalEnergy.Weak (ae_timeMeasure_iff memLp_timeMeasure_iff)
open Regularity.Internal.LocalEnergy.Upper.Energy (compactSection continuous_compactSection)
open Regularity.Internal.LocalEnergy.Nonlinear.Time
  (primitiveL1 primitivePairing primitiveEnergy continuous_primitiveL1 primitivePairing_primitiveL1)
open FunctionSpaces.Internal.LocalEnergy.Spatial
  (cutoffPair cutoffPair_value_ae cutoffPair_gradient_ae cutoffPair_mem_zeroTrace)
open Dirichlet.Internal.Resolutivity.Dirichlet (combine_zeroTrace_and_L2_paths)
open Wiener.LocalEnergy.Upper.Energy (hasDerivAt_boundedSections)

private theorem data_section_memLp_top {n : ℕ} {X : Type*} [NormedAddCommGroup X]
    (f : CompactlySupportedContinuousMap (Space n × ℝ) X) (b c : ℝ) :
    MemLp (fun t : Time b c => compactSection f t.val) ∞ (timeMeasure b c) := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuous_compactSection f).continuousOn (s := Icc b c))
  exact memLp_top_of_bound ((continuous_compactSection f).comp
    continuous_subtype_val).aestronglyMeasurable K
    (ae_of_all _ fun t => hK t.val (Ioo_subset_Icc_self t.property))

private theorem data_section_holder {n : ℕ} {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedAddCommGroup Z]
    [NormedSpace ℝ X] [NormedSpace ℝ Y] [NormedSpace ℝ Z]
    {D : Set (Space n)} [IsFiniteMeasure (spatialMeasure D)] {b c : ℝ}
    (f : CompactlySupportedContinuousMap (Space n × ℝ) X) {r a : ℝ≥0∞} [Fact (1 ≤ r)]
    (B : X →L[ℝ] Y →L[ℝ] Z)
    (u : Time b c → Lp Y r (spatialMeasure D)) (hu : MemLp u a (timeMeasure b c)) :
    ∃ V : Time b c → Lp Z r (spatialMeasure D), MemLp V a (timeMeasure b c) ∧
      ∀ t, (V t : Space n → Z) =ᵐ[spatialMeasure D] fun x => B (f (x,t.val)) (u t x) := by
  let μ := spatialMeasure D
  let : ENNReal.HolderTriple ∞ r r := (ENNReal.holderTriple_iff ∞ r r).2 (by simp)
  let : ENNReal.HolderTriple ∞ a a := (ENNReal.holderTriple_iff ∞ a a).2 (by simp)
  let F := BoundedContinuousFunction.toLp (E := X) ∞ μ ℝ
  let V := fun t : Time b c => B.holderL μ ∞ r r (F (compactSection f t.val)) (u t)
  refine ⟨V, (B.holderL μ ∞ r r).memLp_of_bilin a
    (F.comp_memLp' (data_section_memLp_top f b c)) hu, fun t => ?_⟩
  filter_upwards [B.coeFn_holder (r := r) (F (compactSection f t.val)) (u t),
    BoundedContinuousFunction.coeFn_toLp ∞ μ ℝ (compactSection f t.val)] with x hx hy
  change V t x = _
  change V t x = _ at hx
  rw [hx, show F (compactSection f t.val) x = f (x,t.val) from hy]

set_option maxHeartbeats 2000000 in
private theorem data_cutoff_mixed_profile_with_gradient {n : ℕ} (p : Exponent) {D : Set (Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) {b c : ℝ}
    (u : Time b c → MixedGraph p hD) (hu : MemLp u p.q (timeMeasure b c))
    (χ : Space n × ℝ → ℝ) (hχ : ContDiff ℝ 1 χ) (hcχ : HasCompactSupport χ)
    (hsχ : tsupport χ ⊆ D ×ˢ univ) :
    ∃ v : Time b c → MixedGraph p hD, MemLp v p.q (timeMeasure b c) ∧
      (∀ᵐ t ∂timeMeasure b c, ((v t).val.snd : Space n → ℝ) =ᵐ[spatialMeasure D]
        fun x => χ (x,t.val) * (u t).val.snd x) ∧
      (∀ᵐ t ∂timeMeasure b c, ((v t).val.fst.val.snd : Space n → HilbertVec n)
          =ᵐ[spatialMeasure D] fun x =>
        χ (x,t.val) • (u t).val.fst.val.snd x +
          (u t).val.snd x • testSpatialGradient χ (x,t.val)) := by
  let μ := spatialMeasure D
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let z := fun t => sourceMixedGraphToSobolev p hD (u t)
  let Vp := (WithLp.fstL p.q ℝ _ _).comp
    ((FunctionSpaces.Internal.sobolevGraph p hD).subtypeL.comp (sourceMixedGraphToSobolev p hD))
  let Gp := (WithLp.sndL p.q ℝ _ _).comp
    ((FunctionSpaces.Internal.sobolevGraph p hD).subtypeL.comp (sourceMixedGraphToSobolev p hD))
  let K : CompactlySupportedContinuousMap (Space n × ℝ) ℝ := ⟨⟨χ,hχ.continuous⟩,hcχ⟩
  have hd : Continuous (testSpatialGradient χ) := by
    apply (PiLp.continuous_toLp 2 _).comp
    exact continuous_pi fun i =>
      (hχ.continuous_fderiv (by norm_num)).clm_apply
        (continuous_const (y := (basisVec i, (0 : ℝ))))
  have hdc : HasCompactSupport (testSpatialGradient χ) := by
    apply hcχ.isCompact.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (isClosed_tsupport χ)
    intro x hx
    by_contra hn
    apply hx
    apply PiLp.ext
    intro i
    change fderiv ℝ χ x (basisVec i,0) = 0
    rw [fderiv_of_notMem_tsupport ℝ hn, zero_apply]
  let dK : CompactlySupportedContinuousMap (Space n × ℝ) (HilbertVec n) :=
    ⟨⟨testSpatialGradient χ,hd⟩,hdc⟩
  obtain ⟨a, ha, hav⟩ := data_section_holder K (ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ))
    (fun t => Vp (u t)) (Vp.comp_memLp' hu)
  obtain ⟨g, hg, hgv⟩ := data_section_holder K (ContinuousLinearMap.lsmul ℝ ℝ (E := HilbertVec n))
    (fun t => Gp (u t)) (Gp.comp_memLp' hu)
  obtain ⟨e, he, hev⟩ := data_section_holder dK (ContinuousLinearMap.lsmul ℝ ℝ (E := HilbertVec n)).flip
    (fun t => Vp (u t)) (Vp.comp_memLp' hu)
  obtain ⟨H, hH, hHv⟩ := data_section_holder K (ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ))
    (fun t => sourceMixedInclusion p hD (u t)) ((sourceMixedInclusion p hD).comp_memLp' hu)
  let χt (t : Time b c) := fun x => χ (x,t.val)
  have htD (t : Time b c) : tsupport (χt t) ⊆ D := by
    have hproj : tsupport (χt t) ⊆ Prod.fst '' tsupport χ := by
      apply closure_minimal _ (hcχ.image continuous_fst).isClosed
      intro x hx
      exact ⟨(x,t.val),subset_tsupport χ hx,rfl⟩
    rintro x hx
    obtain ⟨y,hy,rfl⟩ := hproj hx
    exact (hsχ hy).1
  have htC (t : Time b c) : HasCompactSupport (χt t) := by
    apply (hcχ.image continuous_fst).of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (hcχ.image continuous_fst).isClosed
    intro x hx
    exact ⟨(x,t.val),subset_tsupport χ hx,rfl⟩
  have htDiff (t : Time b c) : ContDiff ℝ 1 (χt t) :=
    hχ.comp (contDiff_id.prodMk contDiff_const)
  have hgrad (t : Time b c) (x : Space n) :
      smoothSpatialGradient (χt t) x = testSpatialGradient χ (x,t.val) := by
    apply PiLp.ext
    intro i
    change fderiv ℝ (χt t) x (basisVec i) = fderiv ℝ χ (x,t.val) (basisVec i,0)
    have ha : HasFDerivAt (fun y : Space n => (y,t.val))
        ((ContinuousLinearMap.id ℝ (Space n)).prod (0 : Space n →L[ℝ] ℝ)) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const t.val x)
    have h := (hχ.differentiable (by norm_num) (x,t.val)).hasFDerivAt.comp x ha
    exact congrArg (fun L : Space n →L[ℝ] ℝ => L (basisVec i)) h.fderiv
  let w (t : Time b c) : ZeroTraceClass p hD :=
    ⟨cutoffPair (z t) (χt t) (htDiff t) (htC t),
      cutoffPair_mem_zeroTrace (z t) (χt t) (htDiff t) (htC t) (htD t)⟩
  have hw (t : Time b c) : (w t).val = WithLp.toLp p.q (a t, g t + e t) := by
    apply WithLp.ofLp_injective p.q
    apply Prod.ext
    · apply Lp.ext
      exact (cutoffPair_value_ae (z t) (χt t) (htDiff t) (htC t)).trans (hav t).symm
    · apply Lp.ext
      filter_upwards [cutoffPair_gradient_ae (z t) _ (htDiff t) (htC t),
        hgv t, hev t, Lp.coeFn_add (g t) (e t)] with x h₁ h₂ h₃ h₄
      change (w t).val.snd x = (g t + e t) x
      rw [h₁, h₄, Pi.add_apply, h₂, h₃, hgrad]
      rfl
  have hpair : MemLp (fun t => WithLp.toLp p.q (a t,g t + e t)) p.q (timeMeasure b c) :=
    memLp_prodLp_iff.mpr ⟨ha,hg.add he⟩
  have hwm : MemLp w p.q (timeMeasure b c) := by
    have hc : MemLp (fun t => (w t).val) p.q (timeMeasure b c) :=
      hpair.ae_eq (ae_of_all _ fun t => (hw t).symm)
    exact hc.congr_norm (Topology.IsEmbedding.aestronglyMeasurable_comp_iff
      Topology.IsEmbedding.subtypeVal |>.mp hc.aestronglyMeasurable) (ae_of_all _ fun _ => rfl)
  obtain ⟨v,hv,hvrep⟩ := combine_zeroTrace_and_L2_paths p hD w H hwm hH
    (ae_of_all _ fun t => by
      refine (cutoffPair_value_ae (z t) _ (htDiff t) (htC t)).trans ?_
      filter_upwards [hHv t,(u t).property] with x hx hux
      change χ (x,t.val) * (u t).val.fst.val.fst x = H t x
      rw [hux]
      exact hx.symm)
  refine ⟨v, hv, hvrep.mono (fun t ht => ht.2 ▸ hHv t), ?_⟩
  filter_upwards [hvrep] with t ht
  rw [ht.1]
  filter_upwards [cutoffPair_gradient_ae (z t) _ (htDiff t) (htC t), (u t).property]
    with x hx hux
  rw [hx, hgrad]
  change χ (x,t.val) • (u t).val.fst.val.snd x +
    (u t).val.fst.val.fst x • testSpatialGradient χ (x,t.val) = _
  rw [hux]


open FunctionSpaces.Internal.Evolution (IntervalPartition.zeroExtend ae_mem_Ioo_imp_of_ae_timeMeasure
  integral_timeSliceMeasure_comp)

set_option maxHeartbeats 2000000 in
private theorem data_weighted_chain_with_slices {n : ℕ} {p : Exponent} {D : Set (Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) {b c : ℝ} (hbc : b < c)
    (W : CorrectionSlab p hD b c) (χ : Space n × ℝ → ℝ)
    (hχ : ContDiff ℝ 1 χ) (hcχ : HasCompactSupport χ) (hχ₀ : ∀ z, 0 ≤ χ z)
    (w : Time b c → MixedGraph p hD) (hw : MemLp w p.q (timeMeasure b c))
    {J g : ℝ → ℝ} (hJ : ∀ r, HasDerivAt J (g r) r) (hg : LipschitzWith 1 g) (hmon : Monotone g)
    (hwv : ∀ᵐ τ ∂timeMeasure b c, ((w τ).val.snd : Space n → ℝ) =ᵐ[spatialMeasure D]
      fun x => χ (x,τ.val) * g (W.value (x,τ.val)))
    (l : Time b c) {r : ℝ} (hlr : l.val ≤ r) (hr : r < c)
    (hsup : ∀ z ∈ tsupport χ, z.2 ∈ Ioo l.val r)
    (hi : Integrable (fun z => J (W.value z) * testTimeDerivative χ z) (cylinderMeasure D b c)) :
    ((∫ τ, W.derivative τ (w τ) ∂timeMeasure b c) =
      -(∫ z, J (W.value z) * testTimeDerivative χ z ∂cylinderMeasure D b c)) ∧
    ∀ t : Time b c, l.val ≤ t.val →
      (∫ x, χ (x,t.val) * J (W.path.interior t x) ∂spatialMeasure D) =
        ∫ τ, W.derivative τ (w τ) +
          (∫ x, J (W.value (x,τ.val)) * testTimeDerivative χ (x,τ.val) ∂spatialMeasure D)
          ∂timeSliceMeasure (Time.toClosed l) (Time.toClosed t) := by
  have hl := l.property.1
  let μ := spatialMeasure D
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let f : CompactlySupportedContinuousMap (Space n × ℝ) ℝ := ⟨⟨χ,hχ.continuous⟩,hcχ⟩
  let Q := compactSection f
  have hdt : Continuous (testTimeDerivative χ) :=
    (hχ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hdc : HasCompactSupport (testTimeDerivative χ) := hcχ.fderiv_apply ℝ (0,1)
  let df : CompactlySupportedContinuousMap (Space n × ℝ) ℝ :=
    ⟨⟨testTimeDerivative χ,hdt⟩,hdc⟩
  have hQ (t : ℝ) (x : Space n) : Q t x = χ (x,t) := rfl
  have hdQ (t : ℝ) : HasDerivAt Q (compactSection df t) t := by
    apply hasDerivAt_boundedSections Q (compactSection df) (continuous_compactSection df)
    intro t x
    have hh := (hχ.differentiable (by norm_num) (x,t)).hasFDerivAt.comp_hasDerivAt t
      (HasDerivAt.prodMk (hasDerivAt_const t x) (hasDerivAt_id t))
    change HasDerivAt (fun s => χ (x,s)) (testTimeDerivative χ (x,t)) t
    simpa only [testTimeDerivative,Function.comp_def,zero_prod,one_smul] using hh
  have hQder : deriv Q = compactSection df := funext fun t => (hdQ t).deriv
  have hQc : ContDiff ℝ 1 Q :=
    contDiff_one_iff_deriv.mpr ⟨fun t => (hdQ t).differentiableAt,
      hQder ▸ continuous_compactSection df⟩
  obtain ⟨K, hK⟩ := (hdc.isCompact_range hdt).isBounded.exists_norm_le
  have hK₀ : 0 ≤ K := (norm_nonneg _).trans (hK _ (mem_range_self (0,0)))
  have hQl : LipschitzWith K.toNNReal Q := by
    apply lipschitzWith_of_nnnorm_deriv_le (f := Q) (hQc.differentiable (by norm_num))
    intro t
    change ‖deriv Q t‖ ≤ (K.toNNReal : ℝ)
    rw [hQder, Real.coe_toNNReal _ hK₀]
    exact (BoundedContinuousFunction.norm_le hK₀).mpr (fun x => hK _ (mem_range_self (x,t)))
  have hwQ : ∀ᵐ τ ∂timeMeasure b c, (sourceMixedInclusion p hD (w τ) : Space n → ℝ)
      =ᵐ[μ] fun x => Q τ.val x * g (W.path.interior τ x) := by
    filter_upwards [hwv, W.value_eq] with t ht he
    filter_upwards [ht, he] with x hx hxe
    change (w t).val.snd x = _
    rw [hx, hxe, hQ]
  let Z := fun t => W.path (projIcc b c hbc.le t)
  let F := fun t => primitivePairing (Q t) (primitiveL1 hJ hg (Z t))
  let C₁ := fun t => primitivePairing (deriv Q t) (primitiveL1 hJ hg (Z t))
  let Dd := IntervalPartition.zeroExtend W.derivative
  let S := IntervalPartition.zeroExtend w
  have hχz (t : ℝ) (ht : t ∉ Ioo l.val r) (x : Space n) :
      χ (x,t) = 0 ∧ testTimeDerivative χ (x,t) = 0 := by
    have hz : (x,t) ∉ tsupport χ := fun h => ht (hsup (x,t) h)
    exact ⟨image_eq_zero_of_notMem_tsupport hz, by rw [testTimeDerivative,
      fderiv_of_notMem_tsupport ℝ hz, zero_apply]⟩
  have hzero (t : ℝ) (ht : t ∉ Ioo l.val r) : F t = 0 ∧ C₁ t = 0 := by
    have hq : Q t = 0 := by ext x; exact (hχz t ht x).1
    have hd : deriv Q t = 0 := by rw [hQder]; ext x; exact (hχz t ht x).2
    exact ⟨by simp [F, hq], by simp [C₁, hd]⟩
  let H := fun z => J (W.value z) * testTimeDerivative χ z
  have hCae : ∀ᵐ τ : Time b c ∂timeMeasure b c,
      C₁ τ.val = ∫ x, H (x,τ.val) ∂μ := by
    filter_upwards [W.value_eq] with τ hv
    change primitivePairing (deriv Q τ.val) (primitiveL1 hJ hg (Z τ.val)) = _
    rw [primitivePairing_primitiveL1, primitiveEnergy,
      show Z τ.val = W.path.interior τ from congrArg W.path
        (projIcc_of_mem hbc.le (Time.toClosed τ).property)]
    apply integral_congr_ae
    filter_upwards [hv] with x hx
    rw [hQder]
    change testTimeDerivative χ (x,τ.val) * J (W.path.interior τ x) =
      J (W.value (x,τ.val)) * testTimeDerivative χ (x,τ.val)
    rw [hx, mul_comm]
  constructor
  swap
  · intro t hlt
    have hinc := weighted_pivot_increment hbc p (sourceMixedInclusion p hD) W.path
      W.derivative_memLp W.derivative_eq.test hw hJ hg hmon hQc hQl (fun t x => hχ₀ (x,t))
      hwQ hl hlt t.property.2
    change F t.val - F l.val = ∫ u in Icc l.val t.val, Dd u (S u) + C₁ u at hinc
    rw [(hzero l.val (fun h => lt_irrefl _ h.1)).1, sub_zero, integral_Icc_eq_integral_Ioo,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hlt] at hinc
    have hslice := integral_timeSliceMeasure_comp (Time.toClosed l) (Time.toClosed t) hlt
      (fun u => Dd u (S u) + C₁ u)
    change _ = ∫ u in l.val..t.val, Dd u (S u) + C₁ u at hslice
    rw [← hslice] at hinc
    have hFt : F t.val = ∫ x, χ (x,t.val) * J (W.path.interior t x) ∂μ := by
      change primitivePairing (Q t.val) (primitiveL1 hJ hg (Z t.val)) = _
      rw [primitivePairing_primitiveL1, primitiveEnergy,
        show Z t.val = W.path.interior t from congrArg W.path
          (projIcc_of_mem hbc.le (Time.toClosed t).property)]
      rfl
    rw [← hFt, hinc]
    apply integral_congr_ae
    filter_upwards [ae_mono Measure.restrict_le_self hCae] with τ hτ
    rw [show Dd τ.val = W.derivative τ from Internal.evolution_timeZeroExtend_coe W.derivative τ,
      show S τ.val = w τ from Internal.evolution_timeZeroExtend_coe w τ, hτ]
  have hinc := weighted_pivot_increment hbc p (sourceMixedInclusion p hD) W.path
    W.derivative_memLp W.derivative_eq.test hw hJ hg hmon hQc hQl (fun t x => hχ₀ (x,t))
    hwQ hl hlr hr
  change F r - F l.val = ∫ t in Icc l.val r, Dd t (S t) + C₁ t at hinc
  rw [(hzero r (fun h => lt_irrefl _ h.2)).1, (hzero l (fun h => lt_irrefl _ h.1)).1,
    sub_self] at hinc
  have hszero : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ Icc l.val r → S t = 0 := by
    have hs' : ∀ᵐ t ∂volume, t ∈ Ioo b c → t ∉ Icc l.val r → S t = 0 := by
      apply ae_mem_Ioo_imp_of_ae_timeMeasure
      filter_upwards [hwv] with τ hτ hnmem
      rw [show S τ.val = w τ from Internal.evolution_timeZeroExtend_coe w τ]
      apply (FunctionSpaces.Internal.sourceMixedInclusion_injective p hD)
      rw [map_zero]
      apply Lp.ext
      filter_upwards [hτ, Lp.coeFn_zero ℝ 2 μ] with x hx hz
      change ((w τ).val.snd : Space n → ℝ) x = (0 : ValueLp D) x
      rw [hx, hz, Pi.zero_apply, (hχz τ.val (fun h => hnmem (Ioo_subset_Icc_self h)) x).1,
        zero_mul]
    filter_upwards [hs'] with t ht htr
    by_cases h : t ∈ Ioo b c
    · exact ht h htr
    · exact dif_neg h
  have hsum : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ Icc l.val r → Dd t (S t) + C₁ t = 0 := by
    filter_upwards [hszero] with t ht htr
    rw [ht htr, map_zero, (hzero t (fun h => htr (Ioo_subset_Icc_self h))).2, add_zero]
  have hwhole : (∫ τ : Time b c, W.derivative τ (w τ) + C₁ τ.val ∂timeMeasure b c) = 0 := by
    rw [setIntegral_eq_integral_of_ae_compl_eq_zero hsum] at hinc
    have hsum' := hsum.mono fun t ht (hn : t ∉ Ioo b c) =>
      ht (fun h => hn ⟨hl.trans_le h.1, h.2.trans_lt hr⟩)
    rw [← setIntegral_eq_integral_of_ae_compl_eq_zero hsum',
      ← integral_subtype_comap measurableSet_Ioo] at hinc
    exact (integral_congr_ae (ae_of_all _ fun τ => by
      rw [show Dd τ.val = W.derivative τ from Internal.evolution_timeZeroExtend_coe W.derivative τ,
        show S τ.val = w τ from Internal.evolution_timeZeroExtend_coe w τ])).symm.trans hinc.symm
  have hCcont : Continuous C₁ :=
    (primitivePairing.continuous.comp (contDiff_one_iff_deriv.mp hQc).2).clm_apply
      ((continuous_primitiveL1 hJ hg hmon).comp (W.path.continuous.comp continuous_projIcc))
  have hCi := (Internal.evolution_continuous_memLp_on_Icc hCcont b c 1).mono_measure
    (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
  have hCi' : Integrable (fun τ : Time b c => C₁ τ.val) (timeMeasure b c) :=
    (memLp_timeMeasure_iff.mpr hCi).integrable le_rfl
  rw [integral_add (Internal.evolution_dual_pairing_integrable p hw W.derivative_memLp) hCi'] at hwhole
  have hCeq := integral_congr_ae hCae
  have hprod : (∫ τ : Time b c, ∫ x, H (x,τ.val) ∂μ ∂timeMeasure b c) =
      ∫ z, H z ∂cylinderMeasure D b c :=
    (integral_subtype_comap (μ := volume) measurableSet_Ioo
      (fun t => ∫ x, H (x,t) ∂μ)).trans (integral_prod_symm H hi).symm
  rw [hCeq, hprod] at hwhole
  exact eq_neg_of_add_eq_zero_left hwhole


set_option linter.unusedVariables false in
set_option maxHeartbeats 2000000 in
/-- The signed interior level test has a restoring source and the weighted quadratic primitive. -/
private theorem data_reaction_signed_test_full {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A] (D : Set (Space n))
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) (b c : ℝ) (hbc : b < c)
    (G : (Space n × ℝ → ℝ))
    (hG : ContDiff ℝ (⊤ : ℕ∞) G ∧ HasCompactSupport G ∧ tsupport G ⊆ (spaceTimeCylinder D b c))
    (parameter₀ : ℝ) (hparameter : 0 < parameter₀) (W : CorrectionSlab p hD b c)
    (hW : SolvesDataReaction hbc A G parameter₀ W)
    (C : Set (Space n × ℝ)) (hC : IsOpen C) (hCc : IsCompact (closure C))
    (hsub : closure C ⊆ (spaceTimeCylinder D b c)) (s : ℝ) (hs : s = 1 ∨ s = -1)
    (k : ℝ) (hk : ∀ z ∈ C, s * G z ≤ k)
    (η : Analysis.smoothTestSubmodule C) (hη : ∀ z, 0 ≤ η.val z) :
    (∫ z in C, reactionSource G W.value parameter₀ z *
      (s * (fun z => positivePart (s * W.value z - k)) z) * η.val z ^ p.val) ≤ 0 ∧
    ∃ v : Time b c → MixedGraph p hD, MemLp v p.q (timeMeasure b c) ∧
      (∀ᵐ t ∂timeMeasure b c, (fun x => (v t).val.snd x) =ᵐ[spatialMeasure D]
        fun x => s * (fun z => positivePart (s * W.value z - k)) (x,t.val) *
          η.val (x,t.val) ^ p.val) ∧
      (∀ᵐ t ∂timeMeasure b c, ((v t).val.fst.val.snd : Space n → HilbertVec n)
          =ᵐ[spatialMeasure D] fun x =>
        s • (η.val (x,t.val) ^ p.val •
          levelGradient k (s • W.value) (s • W.gradient) (x,t.val) +
          positivePart (s * W.value (x,t.val) - k) •
            testSpatialGradient (fun z => η.val z ^ p.val) (x,t.val))) ∧
      (∫ t, W.derivative t (v t) ∂timeMeasure b c) =
        -(∫ z in C, ((fun z => positivePart (s * W.value z - k)) z ^ (2 : ℕ) / 2) *
          testTimeDerivative (fun z => η.val z ^ p.val) z) ∧
      ∃ l : Time b c, (∀ t : ℝ, t ≤ l.val → ∀ x, η.val (x,t) = 0) ∧
        ∀ t : Time b c, l.val ≤ t.val →
          (∫ x in D, η.val (x,t.val) ^ p.val *
            (positivePart (s * W.path.interior t x - k) ^ (2 : ℕ) / 2)) =
            ∫ τ, W.derivative τ (v τ) +
              (∫ x in D, (positivePart (s * W.value (x,τ.val) - k) ^ (2 : ℕ) / 2) *
                testTimeDerivative (fun z => η.val z ^ p.val) (x,τ.val))
              ∂timeSliceMeasure (Time.toClosed l) (Time.toClosed t) := by
  let Q := spaceTimeCylinder D b c
  have hCQ : C ⊆ Q := subset_closure.trans hsub
  let χ := fun z => η.val z ^ p.val
  have hχ : ContDiff ℝ 1 χ :=
    (η.property.1.of_le (by simp) : ContDiff ℝ 1 η.val).rpow_const_of_le
      (by simpa only [Nat.cast_one] using p.one_lt.le)
  have hχ₀ (z : Space n × ℝ) : 0 ≤ χ z := Real.rpow_nonneg (hη z) _
  have hsχη : tsupport χ ⊆ tsupport η.val :=
    tsupport_comp_subset (g := fun r : ℝ => r ^ p.val) (Real.zero_rpow p.pos.ne') η.val
  have hcχ : HasCompactSupport χ := η.property.2.1.of_isClosed_subset (isClosed_tsupport χ) hsχη
  have hsχ := hsχη.trans η.property.2.2
  let g := fun u : ℝ => s * positivePart (s * u - k)
  let J := fun u : ℝ => positivePart (s * u - k) ^ (2 : ℕ) / 2
  refine ⟨?_, ?_⟩
  · apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_mem hC.measurableSet] with z hz
    change reactionSource G W.value parameter₀ z * g (W.value z) * χ z ≤ 0
    apply mul_nonpos_of_nonpos_of_nonneg _ (hχ₀ z)
    by_cases h : s * W.value z ≤ k
    · simp [g, positivePart, max_eq_right (sub_nonpos.mpr h)]
    · have hdiff : s * G z - s * W.value z ≤ 0 :=
        sub_nonpos.mpr ((hk z hz).trans (le_of_not_ge h))
      have hterm : (s * G z - s * W.value z) / parameter₀ *
          positivePart (s * W.value z - k) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hdiff hparameter.le)
          (le_max_right _ _)
      have he : reactionSource G W.value parameter₀ z * g (W.value z) =
          (s * G z - s * W.value z) / parameter₀ * positivePart (s * W.value z - k) := by
        dsimp only [reactionSource, g]
        ring
      rw [he]
      exact hterm
  obtain ⟨θ,hθd,hθc,hθQ,_,hθone⟩ :=
    Analysis.Internal.exists_smooth_compact_cutoff η.property.2.1 (hD.prod isOpen_Ioo)
      (η.property.2.2.trans hCQ)
  let φ : Analysis.smoothTestSubmodule Q := ⟨θ,hθd,hθc,hθQ⟩
  obtain ⟨a,ha,hav,hag,_⟩ := Internal.smooth_data_mixed_joint_test hDb hbc W φ
  let U := fun t => s • W.profile t - k • a t
  have hU : MemLp U p.q (timeMeasure b c) :=
    (W.profile_memLp.const_smul s).sub (ha.const_smul k)
  let P := fun t => sourceMixedPositivePart hn p hD (U t)
  have hP : MemLp P p.q (timeMeasure b c) := by
    have hc := (source_A5_positivePart_continuity hn p hD 1 one_pos).1
    exact hU.of_le (hc.comp_aestronglyMeasurable hU.aestronglyMeasurable)
      (ae_of_all _ fun t => (sourceMixedPositivePart_spec hn p hD (U t)).2.2.2)
  obtain ⟨w,hw,hwv,hwg⟩ := data_cutoff_mixed_profile_with_gradient p hD hDb P hP χ hχ hcχ
    (hsχ.trans (hCQ.trans fun _ hz => ⟨hz.1,mem_univ _⟩))
  let v := fun t => s • w t
  have hv := hw.const_smul s
  have hvv : ∀ᵐ t ∂timeMeasure b c, ((v t).val.snd : Space n → ℝ) =ᵐ[spatialMeasure D]
      fun x => χ (x,t.val) * g (W.value (x,t.val)) := by
    filter_upwards [hwv,W.profile_eq,W.value_eq] with t hwt hp hu
    change (W.profile t).val.snd = W.path.interior t at hp
    filter_upwards [hwt, hu, hav t, (sourceMixedPositivePart_spec hn p hD (U t)).1,
      Lp.coeFn_smul s (w t).val.snd,
      Lp.coeFn_sub (s • (W.profile t).val.snd) (k • (a t).val.snd),
      Lp.coeFn_smul s (W.profile t).val.snd, Lp.coeFn_smul k (a t).val.snd]
      with x hx hux hax hpos hsv hsub' hsW hka
    change (s • (w t).val.snd : ValueLp D) x = _
    rw [hsv, Pi.smul_apply, smul_eq_mul, hx, hpos]
    change s * (χ (x,t.val) * max
      ((s • (W.profile t).val.snd - k • (a t).val.snd : ValueLp D) x) 0) = _
    rw [hsub', Pi.sub_apply, hsW, hka, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, hp, ← hux]
    change (a t).val.snd x = θ (x,t.val) at hax
    rw [hax]
    by_cases hxη : (x,t.val) ∈ tsupport η.val
    · rw [hθone.self_of_nhdsSet _ hxη, mul_one]
      simp only [g, positivePart]
      ring
    · have hz : χ (x,t.val) = 0 := image_eq_zero_of_notMem_tsupport (fun h => hxη (hsχη h))
      simp only [hz,mul_zero,zero_mul]
  have hvg : ∀ᵐ t ∂timeMeasure b c, ((v t).val.fst.val.snd : Space n → HilbertVec n)
      =ᵐ[spatialMeasure D] fun x =>
      s • (χ (x,t.val) • levelGradient k (s • W.value) (s • W.gradient) (x,t.val) +
        positivePart (s * W.value (x,t.val) - k) • testSpatialGradient χ (x,t.val)) := by
    filter_upwards [hwg, W.profile_eq, W.value_eq, W.gradient_eq] with t hwt hp hu hG
    change (W.profile t).val.snd = W.path.interior t at hp
    filter_upwards [hwt, hu, hG, hav t, hag t, (U t).property,
      (sourceMixedPositivePart_spec hn p hD (U t)).1,
      (sourceMixedPositivePart_spec hn p hD (U t)).2.2.1,
      Lp.coeFn_smul s (w t).val.fst.val.snd,
      Lp.coeFn_sub (s • (W.profile t).val.snd) (k • (a t).val.snd),
      Lp.coeFn_smul s (W.profile t).val.snd, Lp.coeFn_smul k (a t).val.snd,
      Lp.coeFn_sub (s • (W.profile t).val.fst.val.snd) (k • (a t).val.fst.val.snd),
      Lp.coeFn_smul s (W.profile t).val.fst.val.snd,
      Lp.coeFn_smul k (a t).val.fst.val.snd]
      with x hx hux hGx hax hagx hUval hpos hposg hsv hsub' hsW hka hsubg hsG hkg
    change (s • (w t).val.fst.val.snd : Lp (HilbertVec n) p.q (spatialMeasure D)) x = _
    rw [hsv, Pi.smul_apply, hx, hpos, hposg]
    have hUv : (U t).val.snd x = s * W.value (x,t.val) - k * θ (x,t.val) := by
      change (s • (W.profile t).val.snd - k • (a t).val.snd : ValueLp D) x = _
      rw [hsub', Pi.sub_apply, hsW, hka, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul, hp, ← hux]
      change (a t).val.snd x = θ (x,t.val) at hax
      rw [hax]
    by_cases hz : (x,t.val) ∈ tsupport η.val
    · have hθg : testSpatialGradient θ (x,t.val) = 0 := by
        have hθeq : θ =ᶠ[𝓝 (x,t.val)] (fun _ => (1 : ℝ)) :=
          hθone.filter_mono (nhds_le_nhdsSet hz)
        apply PiLp.ext
        intro j
        change fderiv ℝ θ (x,t.val) (basisVec j,0) = 0
        simp [hθeq.fderiv_eq]
      have hUg : (U t).val.fst.val.snd x = s • W.gradient (x,t.val) := by
        change (s • (W.profile t).val.fst.val.snd - k • (a t).val.fst.val.snd :
          Lp (HilbertVec n) p.q (spatialMeasure D)) x = _
        rw [hsubg, Pi.sub_apply, hsG, hkg, Pi.smul_apply, Pi.smul_apply, ← hGx, hagx, hθg,
          smul_zero, sub_zero]
      rw [hθone.self_of_nhdsSet _ hz, mul_one] at hUv
      change s • (χ (x,t.val) •
        levelGradient 0 ((U t).val.fst.val.fst : Space n → ℝ)
          ((U t).val.fst.val.snd : Space n → HilbertVec n) x +
        max ((U t).val.snd x) 0 • testSpatialGradient χ (x,t.val)) = _
      by_cases ha : k < s * W.value (x,t.val)
      · rw [show levelGradient 0 ((U t).val.fst.val.fst : Space n → ℝ)
            ((U t).val.fst.val.snd : Space n → HilbertVec n) x = (U t).val.fst.val.snd x from
          indicator_of_mem (show x ∈ {y : Space n | 0 < (U t).val.fst.val.fst y} by
            change 0 < (U t).val.fst.val.fst x
            rw [hUval, hUv]
            exact sub_pos.mpr ha) _,
          show levelGradient k (s • W.value) (s • W.gradient) (x,t.val) =
            s • W.gradient (x,t.val) from indicator_of_mem (show (x,t.val) ∈
              {z : Space n × ℝ | k < (s • W.value) z} from ha) _, hUg, hUv]
      · rw [show levelGradient 0 ((U t).val.fst.val.fst : Space n → ℝ)
            ((U t).val.fst.val.snd : Space n → HilbertVec n) x = 0 from
          indicator_of_notMem (show x ∉ {y : Space n | 0 < (U t).val.fst.val.fst y} by
            change ¬ 0 < (U t).val.fst.val.fst x
            rw [hUval, hUv]
            exact mt sub_pos.mp ha) _,
          show levelGradient k (s • W.value) (s • W.gradient) (x,t.val) = 0 from
            indicator_of_notMem (show (x,t.val) ∉
              {z : Space n × ℝ | k < (s • W.value) z} from ha) _, hUv]
    · have hχz : (x,t.val) ∉ tsupport χ := fun h => hz (hsχη h)
      have hz₀ : χ (x,t.val) = 0 := image_eq_zero_of_notMem_tsupport hχz
      have hzg : testSpatialGradient χ (x,t.val) = 0 := by
        apply PiLp.ext
        intro j
        change fderiv ℝ χ (x,t.val) (basisVec j,0) = 0
        rw [fderiv_of_notMem_tsupport ℝ hχz, zero_apply]
      simp only [hz₀, hzg, zero_smul, smul_zero, add_zero]
  refine ⟨v,hv,hvv.mono (fun _ ht => ht.mono (fun x hx => hx.trans (mul_comm _ _))),hvg,?_⟩
  have hJ (u : ℝ) : HasDerivAt J (g u) u := by
    have h := (Regularity.Internal.LocalEnergy.Degenerate.hasDerivAt_positive_rpow
      (v := s * u - k) (gamma := 2) (by norm_num)).div_const (2 : ℝ)
    have h' := h.comp u (((hasDerivAt_id u).const_mul s).sub_const k)
    have he : 2 * max (s * u - k) 0 ^ ((2 : ℝ) - 1) / 2 * (s * 1) = g u := by
      simp only [g, positivePart, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
      ring
    rw [he] at h'
    simpa only [J, positivePart, Function.comp_def, id_eq, Real.rpow_two] using h'
  have hg : LipschitzWith 1 g := by
    have htrans : LipschitzWith 1 (fun u : ℝ => u - k) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      simp only [Real.dist_eq, NNReal.coe_one, one_mul, sub_sub_sub_cancel_right, le_rfl]
    have hbase := htrans.max_const 0
    rcases hs with rfl | rfl
    · simpa only [g, one_mul, positivePart] using hbase
    · have hneg : LipschitzWith 1 (fun u : ℝ => -u) := LipschitzWith.id.neg
      simpa only [g, neg_one_mul, positivePart, Function.comp_def, one_mul] using
        hneg.comp (hbase.comp hneg)
  have hmon : Monotone g := by
    intro u v huv
    rcases hs with rfl | rfl
    · simp only [g, positivePart, one_mul]
      exact max_le_max (sub_le_sub_right huv _) le_rfl
    · simp only [g, positivePart, neg_one_mul]
      exact neg_le_neg (max_le_max (sub_le_sub_right (neg_le_neg huv) _) le_rfl)
  let μ := cylinderMeasure D b c
  let : IsFiniteMeasure (spatialMeasure D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo b c)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure
    ((spatialMeasure D).prod (volume.restrict (Ioo b c))))
  have hWm := data_path_value_memLp hDb W.path W.value
    W.energy.value_memLp.aestronglyMeasurable W.value_eq
  have hshift : MemLp (fun z => s * W.value z - k) 2 μ :=
    (hWm.const_smul s).sub (memLp_const k)
  have htrunc : MemLp (fun z => positivePart (s * W.value z - k)) 2 μ :=
    hshift.of_le ((continuous_id.max continuous_const).comp_aestronglyMeasurable hshift.aestronglyMeasurable)
      (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
        exact max_le (le_abs_self _) (abs_nonneg _))
  have hJi : Integrable (fun z => J (W.value z)) μ := htrunc.integrable_sq.div_const _
  have hd : Continuous (testTimeDerivative χ) :=
    (hχ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hdc : HasCompactSupport (testTimeDerivative χ) := hcχ.fderiv_apply ℝ (0,1)
  obtain ⟨M,hM⟩ := (hdc.isCompact_range hd).isBounded.exists_norm_le
  have hi := hJi.mul_bdd hd.aestronglyMeasurable (ae_of_all μ fun z => hM _ (mem_range_self z))
  let ηQ : Analysis.smoothTestSubmodule Q :=
    ⟨η.val,η.property.1,η.property.2.1,η.property.2.2.trans hCQ⟩
  obtain ⟨l,r,hl,hlr,hr,hsup⟩ := smooth_test_time_window hbc ηQ
  let a₀ : Time b c := ⟨l, hl, hlr.trans_lt hr⟩
  obtain ⟨hwhole,hpart⟩ := data_weighted_chain_with_slices hD hDb hbc W χ hχ hcχ hχ₀ v hv hJ hg hmon
    hvv a₀ hlr hr (fun z hz => hsup z (hsχη hz)) hi
  refine ⟨?_, a₀, ?_, hpart⟩
  · rw [hwhole, data_cylinder_measure_eq]
    congr 1
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (hD.prod isOpen_Ioo).measurableSet hCQ
    intro z hz
    have hzχ : z ∉ tsupport χ := fun h => hz.2 (hsχ h)
    change J (W.value z) * testTimeDerivative χ z = 0
    rw [testTimeDerivative, fderiv_of_notMem_tsupport ℝ hzχ, zero_apply, mul_zero]
  · intro t ht x
    exact image_eq_zero_of_notMem_tsupport (fun hz => not_lt_of_ge ht (hsup (x,t) hz).1)

/-- The signed interior level test has a restoring source and the weighted quadratic primitive. -/
theorem data_reaction_signed_truncation {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A] (D : Set (Space n))
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) (b c : ℝ) (hbc : b < c)
    (G : (Space n × ℝ → ℝ))
    (hG : ContDiff ℝ (⊤ : ℕ∞) G ∧ HasCompactSupport G ∧ tsupport G ⊆ (spaceTimeCylinder D b c))
    (parameter₀ : ℝ) (hparameter : 0 < parameter₀) (W : CorrectionSlab p hD b c)
    (hW : SolvesDataReaction hbc A G parameter₀ W)
    (C : Set (Space n × ℝ)) (hC : IsOpen C) (hCc : IsCompact (closure C))
    (hsub : closure C ⊆ (spaceTimeCylinder D b c)) (s : ℝ) (hs : s = 1 ∨ s = -1)
    (k : ℝ) (hk : ∀ z ∈ C, s * G z ≤ k)
    (η : Analysis.smoothTestSubmodule C) (hη : ∀ z, 0 ≤ η.val z) :
    (∫ z in C, reactionSource G W.value parameter₀ z *
      (s * (fun z => positivePart (s * W.value z - k)) z) * η.val z ^ p.val) ≤ 0 ∧
    ∃ v : Time b c → MixedGraph p hD, MemLp v p.q (timeMeasure b c) ∧
      (∀ᵐ t ∂timeMeasure b c, (fun x => (v t).val.snd x) =ᵐ[spatialMeasure D]
        fun x => s * (fun z => positivePart (s * W.value z - k)) (x,t.val) *
          η.val (x,t.val) ^ p.val) ∧
      (∫ t, W.derivative t (v t) ∂timeMeasure b c) =
        -(∫ z in C, ((fun z => positivePart (s * W.value z - k)) z ^ (2 : ℕ) / 2) *
          testTimeDerivative (fun z => η.val z ^ p.val) z) := by
  obtain ⟨hsource, v, hv, hvalue, _, htime, _⟩ :=
    data_reaction_signed_test_full hn p ν Λ A D hD hDb b c hbc G hG parameter₀ hparameter
      W hW C hC hCc hsub s hs k hk η hη
  exact ⟨hsource, v, hv, hvalue, htime⟩

open Filter
open FunctionSpaces.Internal (sourceMixedInclusion)
open FunctionSpaces.Internal.Evolution (integral_timeMeasure_comp)
open Equation.Internal.LocalEnergy.Weak (ae_spatial_sections)
open scoped InnerProductSpace

set_option maxHeartbeats 2000000 in
private theorem data_reaction_cutoff_energy {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (D : Set (Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (b c : ℝ) (hbc : b < c) (G : Space n × ℝ → ℝ)
    (hG : ContDiff ℝ (⊤ : ℕ∞) G ∧ HasCompactSupport G ∧ tsupport G ⊆ spaceTimeCylinder D b c) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (parameter₀ : ℝ) (_hparameter : 0 < parameter₀) (W : CorrectionSlab p hD b c)
        (_hW : SolvesDataReaction hbc A G parameter₀ W)
        (C : Set (Space n × ℝ)) (_hC : IsOpen C) (_hCc : IsCompact (closure C))
        (_hsub : closure C ⊆ spaceTimeCylinder D b c) (s : ℝ) (_hs : s = 1 ∨ s = -1)
        (k : ℝ) (_hk : ∀ z ∈ C, s * G z ≤ k)
        (η : Analysis.smoothTestSubmodule C) (_hη : ∀ z, η.val z ∈ Icc (0 : ℝ) 1),
      let u := fun z => positivePart (s * W.value z - k)
      squareSliceSup D b c u η.val p.val +
        (∫⁻ z in C, ‖levelGradient k (s • W.value) (s • W.gradient) z‖ₑ ^ p.val *
          ENNReal.ofReal (η.val z ^ p.val)) ≤
        ENNReal.ofReal K * (∫⁻ z in C, ENNReal.ofReal
          (u z ^ p.val * ‖testSpatialGradient η.val z‖ ^ p.val +
            u z ^ (2 : ℕ) * |testTimeDerivative (fun z => η.val z ^ p.val) z|)) := by
  have hν : 0 < ν := IsPStructure.ν_pos (p := p) (Λ := Λ) (𝒜 := A)
  have hΛ : 0 < Λ := IsPStructure.Λ_pos (p := p) (ν := ν) (𝒜 := A)
  obtain ⟨Y, hY, hYoung⟩ := Propagation.exists_structural_cutoff_young_constant p hν hΛ
  let B := max Y 1
  let K := (2 + 2 / ν) * B
  have hB : 0 ≤ B := zero_le_one.trans (le_max_right _ _)
  have hK : 0 < K := mul_pos (by positivity) (one_pos.trans_le (le_max_right _ _))
  refine ⟨K, hK, ?_⟩
  intro parameter₀ hparameter W hW C hC hCc hsub s hs k hk η hη u
  obtain ⟨_, v, hvm, hv, hvg, hwhole, l, hl, hpart⟩ :=
    data_reaction_signed_test_full hn p ν Λ A D hD hDb b c hbc G hG parameter₀ hparameter
      W hW C hC hCc hsub s hs k hk η (fun z => (hη z).1)
  let μ := cylinderMeasure D b c
  let Q := spaceTimeCylinder D b c
  have hCQ : C ⊆ Q := subset_closure.trans hsub
  have hμ : μ = volume.restrict Q := data_cylinder_measure_eq D b c
  have hμvol : μ ≤ volume := hμ ▸ Measure.restrict_le_self
  let : IsFiniteMeasure (spatialMeasure D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo b c)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure
    ((spatialMeasure D).prod (volume.restrict (Ioo b c))))
  let χ := fun z => η.val z ^ p.val
  let J := levelGradient k (s • W.value) (s • W.gradient)
  let E := fun z => χ z * ‖J z‖ ^ p.val
  let X := fun z => u z ^ p.val * ‖testSpatialGradient η.val z‖ ^ p.val
  let T := fun z => u z ^ (2 : ℕ) * testTimeDerivative χ z / 2
  let P := fun z => Y * X z + |T z|
  let R := fun z => reactionSource G W.value parameter₀ z * (s * u z * χ z)
  let F := fun z => inner ℝ (A z (W.gradient z))
    (s • (χ z • J z + u z • testSpatialGradient χ z))
  have hu₀ (z : Space n × ℝ) : 0 ≤ u z := le_max_right _ _
  have hχ₀ (z : Space n × ℝ) : 0 ≤ χ z := Real.rpow_nonneg (hη z).1 _
  have hχ₁ (z : Space n × ℝ) : χ z ≤ 1 := Real.rpow_le_one (hη z).1 (hη z).2 p.pos.le
  have hχ : ContDiff ℝ 1 χ :=
    (η.property.1.of_le (by simp) : ContDiff ℝ 1 η.val).rpow_const_of_le
      (by simpa only [Nat.cast_one] using p.one_lt.le)
  have hsχ : tsupport χ ⊆ C :=
    (tsupport_comp_subset (g := fun r : ℝ => r ^ p.val) (Real.zero_rpow p.pos.ne') η.val).trans
      η.property.2.2
  have hcχ : HasCompactSupport χ :=
    η.property.2.1.of_isClosed_subset (isClosed_tsupport χ)
      (tsupport_comp_subset (g := fun r : ℝ => r ^ p.val) (Real.zero_rpow p.pos.ne') η.val)
  have hgrad (z : Space n × ℝ) :
      testSpatialGradient χ z = (p.val * η.val z ^ (p.val - 1)) • testSpatialGradient η.val z := by
    have hd := (η.property.1.differentiable (by simp) z).hasFDerivAt.rpow_const
      (p := p.val) (Or.inr p.one_lt.le)
    apply PiLp.ext
    intro i
    simp only [testSpatialGradient, hd.fderiv, smul_apply, smul_eq_mul,
      HilbertVec.ofVec, PiLp.toLp_apply, PiLp.smul_apply, χ]
  have hw₂ := data_path_value_memLp hDb W.path W.value
    W.energy.value_memLp.aestronglyMeasurable W.value_eq
  have hu_mem {r : ℝ≥0∞} (hw : MemLp W.value r μ) : MemLp u r μ := by
    have hshift : MemLp (fun z => s * W.value z - k) r μ :=
      (hw.const_smul s).sub (memLp_const k)
    exact hshift.of_le ((continuous_id.max continuous_const).comp_aestronglyMeasurable hshift.aestronglyMeasurable)
      (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hu₀ z), Real.norm_eq_abs]
        exact max_le (le_abs_self _) (abs_nonneg _))
  have hJ : MemLp J p.q μ :=
    FunctionSpaces.Internal.SobolevTruncation.memLp_levelGradient
      (W.energy.value_memLp.aestronglyMeasurable.const_smul s) (W.energy.gradient_memLp.const_smul s) k
  have hp_integrable {H : Type} [NormedAddCommGroup H] {f : Space n × ℝ → H}
      (hf : MemLp f p.q μ) : Integrable (fun z => ‖f z‖ ^ p.val) μ := by
    simpa only [p.q_toReal] using hf.integrable_norm_rpow p.q_ne_zero ENNReal.ofReal_ne_top
  have hEi : Integrable E μ := by
    refine ((hp_integrable hJ).mul_bdd hχ.continuous.aestronglyMeasurable
      (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (hχ₀ z)]; exact hχ₁ z)).congr ?_
    exact ae_of_all _ fun z => mul_comm (‖J z‖ ^ p.val) (χ z)
  have hηd : ContDiff ℝ 1 η.val := η.property.1.of_le (by simp)
  have hdη : Continuous (testSpatialGradient η.val) := by
    apply (PiLp.continuous_toLp 2 _).comp
    exact continuous_pi fun i =>
      (hηd.continuous_fderiv (by simp)).clm_apply (continuous_const (y := (basisVec i, (0 : ℝ))))
  have hcdη : HasCompactSupport (testSpatialGradient η.val) := by
    apply η.property.2.1.isCompact.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (isClosed_tsupport η.val)
    intro z hz
    by_contra hnz
    apply hz
    apply PiLp.ext
    intro i
    change fderiv ℝ η.val z (basisVec i, 0) = 0
    rw [fderiv_of_notMem_tsupport ℝ hnz, zero_apply]
  obtain ⟨M, hM⟩ := (hcdη.isCompact_range hdη).isBounded.exists_norm_le
  have hXi : Integrable X μ := by
    have hi := hp_integrable (hu_mem W.energy.value_memLp)
    have hb : ∀ᵐ z ∂μ, ‖‖testSpatialGradient η.val z‖ ^ p.val‖ ≤ M ^ p.val := by
      apply ae_of_all
      intro z
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact Real.rpow_le_rpow (norm_nonneg _) (hM _ (mem_range_self z)) p.pos.le
    refine (hi.mul_bdd (hdη.norm.rpow_const fun _ => Or.inr p.pos.le).aestronglyMeasurable hb).congr ?_
    apply ae_of_all
    intro z
    change ‖u z‖ ^ p.val * ‖testSpatialGradient η.val z‖ ^ p.val = X z
    rw [Real.norm_of_nonneg (hu₀ z)]
  have hdχ : Continuous (testTimeDerivative χ) :=
    (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨N, hN⟩ := ((hcχ.fderiv_apply ℝ (0,1)).isCompact_range hdχ).isBounded.exists_norm_le
  have hTi : Integrable T μ :=
    (((hu_mem hw₂).integrable_sq.mul_bdd hdχ.aestronglyMeasurable
      (ae_of_all _ fun z => hN _ (mem_range_self z))).div_const 2)
  have hPi : Integrable P μ := (hXi.const_mul _).add hTi.abs
  have hP₀ (z : Space n × ℝ) : 0 ≤ P z :=
    add_nonneg (mul_nonneg hY (mul_nonneg (Real.rpow_nonneg (hu₀ z) _) (Real.rpow_nonneg (norm_nonneg _) _)))
      (abs_nonneg _)
  have hE₀ (z : Space n × ℝ) : 0 ≤ E z := mul_nonneg (hχ₀ z) (Real.rpow_nonneg (norm_nonneg _) _)
  have hR₀ (z : Space n × ℝ) : R z ≤ 0 := by
    by_cases hz : z ∈ C
    · by_cases hw : k < s * W.value z
      · have hb : (s * G z - s * W.value z) / parameter₀ ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ((hk z hz).trans hw.le)) hparameter.le
        have hR : R z = ((s * G z - s * W.value z) / parameter₀) * (u z * χ z) := by
          dsimp only [R, reactionSource]
          ring
        rw [hR]
        exact mul_nonpos_of_nonpos_of_nonneg hb (mul_nonneg (hu₀ z) (hχ₀ z))
      · have he : u z = 0 := max_eq_right (sub_nonpos.mpr (le_of_not_gt hw))
        simp [R, he]
    · have hzero : χ z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hz (hsχ h))
      simp [R, hzero]
  have hF_lower : ∀ᵐ z ∂μ, (ν / 2) * E z - Y * X z ≤ F z := by
    filter_upwards [ae_mono hμvol (IsPStructure.coercive (p := p) (ν := ν) (Λ := Λ) (𝒜 := A)),
      ae_mono hμvol (IsPStructure.growth (p := p) (ν := ν) (Λ := Λ) (𝒜 := A))] with z hco hg
    by_cases hw : k < s * W.value z
    · have hJz : J z = s • W.gradient z :=
        indicator_of_mem (show z ∈ {z | k < (s • W.value) z} from hw) _
      have hnorm : ‖J z‖ = ‖W.gradient z‖ := by
        rw [hJz, norm_smul]
        rcases hs with rfl | rfl <;> simp
      have hnormF : ‖s • A z (W.gradient z)‖ = ‖A z (W.gradient z)‖ := by
        rw [norm_smul]
        rcases hs with rfl | rfl <;> simp
      have hco' := mul_le_mul_of_nonneg_left (hco (W.gradient z)) (hχ₀ z)
      have hY' := hYoung (s • A z (W.gradient z)) (J z) (testSpatialGradient η.val z)
        (u z) (η.val z) (hη z).1 (by rw [hnormF, hnorm]; exact hg _)
      have hcross := (neg_le_neg hY').trans (neg_abs_le _)
      have hflux : F z = χ z * inner ℝ (A z (W.gradient z)) (W.gradient z) +
          (p.val * η.val z ^ (p.val - 1) * u z) *
            inner ℝ (s • A z (W.gradient z)) (testSpatialGradient η.val z) := by
        simp only [F, hgrad, hJz, smul_add, smul_smul, inner_add_right, real_inner_smul_right,
          real_inner_smul_left]
        obtain hss : s * s = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
        linear_combination
          (χ z * inner ℝ (A z (W.gradient z)) (W.gradient z)) * hss
      rw [hflux]
      rw [abs_of_nonneg (hu₀ z)] at hcross
      dsimp only [E, X]
      rw [hnorm]
      rw [hnorm] at hcross
      dsimp only [χ] at hco' ⊢
      linarith only [hco', hcross]
    · have hJz : J z = 0 :=
        indicator_of_notMem (show z ∉ {z | k < (s • W.value) z} from hw) _
      have he : u z = 0 := max_eq_right (sub_nonpos.mpr (le_of_not_gt hw))
      simp [E, X, F, hJz, he, Real.zero_rpow p.pos.ne']
  have hsections : ∀ᵐ τ ∂timeMeasure b c,
      W.derivative τ (v τ) ≤ ∫ x in D, (Y * X (x,τ.val) - (ν / 2) * E (x,τ.val)) := by
    have hbal := hW.2
    unfold MixedSlabBalance at hbal
    filter_upwards [hbal, hv, hvg, W.value_eq, ae_timeMeasure_iff.mpr (ae_spatial_sections hF_lower),
      ae_timeMeasure_iff.mpr hEi.prod_left_ae, ae_timeMeasure_iff.mpr hXi.prod_left_ae]
      with τ hbal hval hgrad' hWτ hFlow hEτ hXτ
    have hflux : (fun x => inner ℝ (A (x,τ.val) (W.gradient (x,τ.val)))
          ((v τ).val.fst.val.snd x)) =ᵐ[spatialMeasure D] fun x => F (x,τ.val) :=
      hgrad'.mono (fun x hx => by dsimp only [F, χ, J, u]; rw [hx])
    have hψ : Integrable (fun x => W.path.interior τ x * (v τ).val.snd x) (spatialMeasure D) := by
      exact (L2.integrable_inner (𝕜 := ℝ) (W.path.interior τ) (sourceMixedInclusion p hD (v τ))).congr
        (ae_of_all _ fun x => by simp only [Real.inner_apply]; rfl)
    have hφ := (hbal (v τ)).1
    have hload := (hbal (v τ)).2.1
    have h := (hbal (v τ)).2.2
    simp only [Pi.zero_apply, zero_add, sub_zero, L2.inner_def, Real.inner_apply] at hφ h
    change W.derivative τ (v τ) +
        (∫ x in D, inner ℝ (A (x,τ.val) (W.gradient (x,τ.val))) ((v τ).val.fst.val.snd x)) +
        parameter₀⁻¹ * (∫ x in D, W.path.interior τ x * (v τ).val.snd x) =
        ∫ x in D, G (x,τ.val) / parameter₀ * (v τ).val.snd x at h
    have hsource : (∫ x in D, G (x,τ.val) / parameter₀ * (v τ).val.snd x) -
        parameter₀⁻¹ * (∫ x in D, W.path.interior τ x * (v τ).val.snd x) ≤ 0 := by
      rw [← integral_const_mul, ← integral_sub hload (hψ.const_mul _)]
      apply integral_nonpos_of_ae
      filter_upwards [hval, hWτ] with x hx hw
      have hx' : (v τ).val.snd x = s * u (x,τ.val) * χ (x,τ.val) := hx
      rw [hx', ← hw]
      have he : G (x,τ.val) / parameter₀ * (s * u (x,τ.val) * χ (x,τ.val)) -
          parameter₀⁻¹ * (W.value (x,τ.val) * (s * u (x,τ.val) * χ (x,τ.val))) =
          R (x,τ.val) := by dsimp only [R, reactionSource]; rw [div_eq_mul_inv, div_eq_mul_inv]; ring
      rw [he]
      exact hR₀ _
    have hlower := integral_mono_ae ((hEτ.const_mul (ν / 2)).sub (hXτ.const_mul Y))
      (hφ.congr hflux) hFlow
    change (∫ x in D, (ν / 2) * E (x,τ.val) - Y * X (x,τ.val)) ≤
      ∫ x in D, F (x,τ.val) at hlower
    rw [← integral_congr_ae hflux, integral_sub (hEτ.const_mul _) (hXτ.const_mul _),
      integral_const_mul, integral_const_mul] at hlower
    rw [integral_sub (hXτ.const_mul _) (hEτ.const_mul _), integral_const_mul, integral_const_mul]
    linarith only [h, hsource, hlower]
  let timeInt (f : Space n × ℝ → ℝ) (τ : Time b c) := ∫ x in D, f (x,τ.val)
  have htime {f : Space n × ℝ → ℝ} (hf : Integrable f μ) :
      Integrable (timeInt f) (timeMeasure b c) := by
    have hi := hf.integral_prod_right
    change IntegrableOn (fun τ => ∫ x in D, f (x,τ)) (Ioo b c) volume at hi
    rwa [integrableOn_iff_comap_subtypeVal measurableSet_Ioo] at hi
  have hFubini {f : Space n × ℝ → ℝ} (hf : Integrable f μ) :
      (∫ τ, timeInt f τ ∂timeMeasure b c) = ∫ z, f z ∂μ := by
    exact (integral_timeMeasure_comp (b := b) (T := c) (fun τ => ∫ x in D, f (x,τ))).trans
      (integral_prod_symm f hf).symm
  have hder := Internal.evolution_dual_pairing_integrable p hvm W.derivative_memLp
  have hTd (z : Space n × ℝ) (hz : z ∉ C) : testTimeDerivative χ z = 0 := by
    rw [testTimeDerivative, fderiv_of_notMem_tsupport ℝ (fun h => hz (hsχ h)), zero_apply]
  have hT_eq : (∫ z, T z ∂μ) = ∫ z in C, T z := by
    rw [hμ]
    exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (f := T) (μ := volume)
      (hD.prod isOpen_Ioo).measurableSet hCQ (fun z hz => by simp [T, hTd z hz.2])
  have hwhole' : (∫ τ, W.derivative τ (v τ) ∂timeMeasure b c) = -(∫ z, T z ∂μ) := by
    rw [hwhole, hT_eq]
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ (fun z => by dsimp only [T, u, χ]; ring)
  have hfull := integral_mono_ae hder (htime ((hXi.const_mul Y).sub (hEi.const_mul (ν / 2)))) hsections
  change _ ≤ ∫ τ, timeInt ((fun z => Y * X z) - (fun z => (ν / 2) * E z)) τ
    ∂timeMeasure b c at hfull
  rw [hFubini ((hXi.const_mul Y).sub (hEi.const_mul (ν / 2)))] at hfull
  change _ ≤ ∫ z, Y * X z - (ν / 2) * E z ∂μ at hfull
  rw [integral_sub (hXi.const_mul Y) (hEi.const_mul (ν / 2)), integral_const_mul,
    integral_const_mul, hwhole'] at hfull
  have hTabs : (∫ z, T z ∂μ) ≤ ∫ z, |T z| ∂μ :=
    integral_mono_ae hTi hTi.abs (ae_of_all _ fun z => le_abs_self _)
  have hPint : (∫ z, P z ∂μ) = Y * (∫ z, X z ∂μ) + ∫ z, |T z| ∂μ := by
    exact (integral_add (hXi.const_mul Y) hTi.abs).trans (by rw [integral_const_mul])
  have hEint : (∫ z, E z ∂μ) ≤ (2 / ν) * (∫ z, P z ∂μ) := by
    have hbound : (∫ z, E z ∂μ) * (ν / 2) ≤ ∫ z, P z ∂μ := by
      rw [hPint]
      linarith only [hfull, hTabs]
    calc
      _ ≤ (∫ z, P z ∂μ) / (ν / 2) := (le_div_iff₀ (half_pos hν)).mpr hbound
      _ = _ := by rw [div_eq_mul_inv, mul_comm, inv_div]
  let S := fun z => u z ^ (2 : ℕ) * χ z
  have hS₀ (z : Space n × ℝ) : 0 ≤ S z := mul_nonneg (sq_nonneg _) (hχ₀ z)
  have hSi : Integrable S μ :=
    (hu_mem hw₂).integrable_sq.mul_bdd hχ.continuous.aestronglyMeasurable
      (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (hχ₀ z)]; exact hχ₁ z)
  have hPS : ∀ᵐ τ ∂timeMeasure b c,
      W.derivative τ (v τ) + timeInt T τ ≤ timeInt P τ := by
    filter_upwards [hsections, ae_timeMeasure_iff.mpr hXi.prod_left_ae,
      ae_timeMeasure_iff.mpr hEi.prod_left_ae, ae_timeMeasure_iff.mpr hTi.prod_left_ae]
      with τ hτ hx he ht
    have het : 0 ≤ timeInt E τ := integral_nonneg (fun x => hE₀ (x,τ.val))
    have ht' := integral_mono_ae ht ht.abs (ae_of_all _ fun x => le_abs_self (T (x,τ.val)))
    change timeInt T τ ≤ _ at ht'
    rw [integral_sub (hx.const_mul _) (he.const_mul _), integral_const_mul, integral_const_mul] at hτ
    have heta : 0 ≤ (ν / 2) * timeInt E τ := mul_nonneg (half_pos hν).le het
    change _ ≤ ∫ x in D, Y * X (x,τ.val) + |T (x,τ.val)|
    rw [integral_add (hx.const_mul Y) ht.abs, integral_const_mul]
    change _ ≤ Y * (∫ x in D, X (x,τ.val)) + _
    change 0 ≤ (ν / 2) * (∫ x in D, E (x,τ.val)) at heta
    linarith only [hτ, ht', heta]
  have hSup : squareSliceSup D b c u η.val p.val ≤ ENNReal.ofReal (2 * ∫ z, P z ∂μ) := by
    unfold squareSliceSup
    refine essSup_le_of_ae_le _ ?_ (by isBoundedDefault)
    apply ae_timeMeasure_iff.mp
    filter_upwards [W.value_eq, ae_timeMeasure_iff.mpr hSi.prod_left_ae] with τ hτ hsi
    change (∫⁻ x in D, ENNReal.ofReal (S (x,τ.val))) ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal hsi (ae_of_all _ fun x => hS₀ (x,τ.val))]
    apply ENNReal.ofReal_le_ofReal
    by_cases hlt : l.val ≤ τ.val
    · let m := timeSliceMeasure (Time.toClosed l) (Time.toClosed τ)
      have hm : m ≤ timeMeasure b c := Measure.restrict_le_self
      have hpart' : (∫ x in D, S (x,τ.val)) / 2 =
          ∫ r, W.derivative r (v r) + timeInt T r ∂m := by
        rw [← integral_div]
        refine (integral_congr_ae ?_).trans ((hpart τ hlt).trans (integral_congr_ae ?_))
        · filter_upwards [hτ] with x hx
          dsimp only [S, u, χ]
          rw [hx]
          ring
        · exact ae_of_all _ fun r => congrArg (W.derivative r (v r) + ·)
            (integral_congr_ae (ae_of_all _ fun x => by dsimp only [timeInt, T, u, χ]; ring))
      have hle := integral_mono_ae ((hder.add (htime hTi)).mono_measure hm)
        ((htime hPi).mono_measure hm) (ae_mono hm hPS)
      change (∫ r, W.derivative r (v r) + timeInt T r ∂m) ≤
        ∫ r, timeInt P r ∂m at hle
      rw [← hpart'] at hle
      have hle' := integral_mono_measure hm
        (ae_of_all _ fun r => integral_nonneg fun x => hP₀ (x,r.val)) (htime hPi)
      rw [hFubini hPi] at hle'
      linarith only [hle, hle']
    · have hzero : (∫ x in D, S (x,τ.val)) = 0 := by
        simp [S, χ, hl τ.val (le_of_not_ge hlt), Real.zero_rpow p.pos.ne']
      rw [hzero]
      exact mul_nonneg (by norm_num) (integral_nonneg hP₀)
  let Err := fun z => X z + u z ^ (2 : ℕ) * |testTimeDerivative χ z|
  have hTabs_eq (z : Space n × ℝ) : |T z| = u z ^ (2 : ℕ) * |testTimeDerivative χ z| / 2 := by
    rw [show T z = _ from rfl, abs_div, abs_mul, abs_of_nonneg (sq_nonneg (u z)), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hErr : Integrable Err μ := (hXi.add (hTi.abs.const_mul 2)).congr (ae_of_all _ fun z => by
    change X z + 2 * |T z| = X z + u z ^ (2 : ℕ) * |testTimeDerivative χ z|
    rw [hTabs_eq]
    ring)
  have hErr₀ (z : Space n × ℝ) : 0 ≤ Err z :=
    add_nonneg (mul_nonneg (Real.rpow_nonneg (hu₀ z) _) (Real.rpow_nonneg (norm_nonneg _) _))
      (mul_nonneg (sq_nonneg _) (abs_nonneg _))
  have hP_le : (∫ z, P z ∂μ) ≤ B * (∫ z, Err z ∂μ) := by
    rw [← integral_const_mul]
    apply integral_mono_ae hPi (hErr.const_mul B)
    apply ae_of_all
    intro z
    have hx : 0 ≤ X z := mul_nonneg (Real.rpow_nonneg (hu₀ z) _) (Real.rpow_nonneg (norm_nonneg _) _)
    have ht : 0 ≤ u z ^ (2 : ℕ) * |testTimeDerivative χ z| := mul_nonneg (sq_nonneg _) (abs_nonneg _)
    dsimp only [P, Err]
    rw [hTabs_eq, mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hx)
      (by have h := mul_le_mul_of_nonneg_right ((by norm_num : (1 : ℝ) / 2 ≤ 1).trans
            (le_max_right Y 1)) ht
          linarith only [h])
  have hE_eq : (∫⁻ z in C, ‖J z‖ₑ ^ p.val * ENNReal.ofReal (χ z)) =
      ENNReal.ofReal (∫ z, E z ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hEi (ae_of_all _ hE₀), hμ]
    have hEq : (fun z => ‖J z‖ₑ ^ p.val * ENNReal.ofReal (χ z)) = fun z => ENNReal.ofReal (E z) := by
      funext z
      change ‖J z‖ₑ ^ p.val * ENNReal.ofReal (χ z) = ENNReal.ofReal (χ z * ‖J z‖ ^ p.val)
      rw [← ofReal_norm (J z), ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (J z)) p.pos.le,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg (J z)) _), mul_comm]
    rw [hEq, ← inter_eq_left.mpr hCQ, ← setLIntegral_indicator hC.measurableSet]
    apply setLIntegral_congr_fun (hD.prod isOpen_Ioo).measurableSet
    intro z _
    by_cases hc : z ∈ C
    · rw [indicator_of_mem hc]
    · have hzero : χ z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hc (hsχ h))
      simp [hc, E, hzero]
  have hErr_eq : (∫⁻ z in C, ENNReal.ofReal (Err z)) =
      ENNReal.ofReal (∫ z, Err z ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hErr (ae_of_all _ hErr₀), hμ,
      ← inter_eq_left.mpr hCQ, ← setLIntegral_indicator hC.measurableSet]
    apply setLIntegral_congr_fun (hD.prod isOpen_Ioo).measurableSet
    intro z _
    by_cases hc : z ∈ C
    · rw [indicator_of_mem hc]
    · have hd : testSpatialGradient η.val z = 0 := by
        apply PiLp.ext
        intro j
        simp [testSpatialGradient, fderiv_of_notMem_tsupport ℝ (fun h => hc (η.property.2.2 h))]
      simp [hc, Err, X, hd, hTd z hc, Real.zero_rpow p.pos.ne']
  change squareSliceSup D b c u η.val p.val +
    (∫⁻ z in C, ‖J z‖ₑ ^ p.val * ENNReal.ofReal (χ z)) ≤
      ENNReal.ofReal K * (∫⁻ z in C, ENNReal.ofReal (Err z))
  rw [hE_eq, hErr_eq, ← ENNReal.ofReal_mul hK.le]
  refine (add_le_add hSup (ENNReal.ofReal_le_ofReal hEint)).trans ?_
  have hPpos : 0 ≤ ∫ z, P z ∂μ := integral_nonneg hP₀
  rw [← ENNReal.ofReal_add (mul_nonneg (by norm_num) hPpos) (mul_nonneg (by positivity) hPpos),
    ← add_mul]
  exact ENNReal.ofReal_le_ofReal (by
    dsimp only [K]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hP_le (by positivity))

end SignedReactionTest
end PParabolic.Coefficient.Internal

namespace PParabolic.Coefficient.Internal

open Set MeasureTheory
open scoped ENNReal
open Equation.LocalEnergy.Weak (testSpatialGradient testTimeDerivative)
open FunctionSpaces.SobolevTruncation (levelGradient)

private theorem abs_time_derivative_cutoff_rpow_le {n : ℕ} (p : Exponent)
    {η : Space n × ℝ → ℝ} (hd : Differentiable ℝ η)
    (hη : ∀ z, η z ∈ Icc (0 : ℝ) 1) (z : Space n × ℝ) :
    |testTimeDerivative (fun y => η y ^ p.val) z| ≤ p.val * |testTimeDerivative η z| := by
  have h := (Regularity.Internal.LocalEnergy.Degenerate.hasDerivAt_positive_rpow
    (v := η z) p.one_lt).comp_hasFDerivAt z (hd z).hasFDerivAt
  have he : (fun y => max (η y) 0 ^ p.val) = fun y => η y ^ p.val := by
    funext y
    rw [max_eq_left (hη y).1]
  change HasFDerivAt (fun y => max (η y) 0 ^ p.val)
    ((p.val * max (η z) 0 ^ (p.val - 1)) • fderiv ℝ η z) z at h
  rw [he, max_eq_left (hη z).1] at h
  have hr : 0 ≤ η z ^ (p.val - 1) := Real.rpow_nonneg (hη z).1 _
  have hr₁ : η z ^ (p.val - 1) ≤ 1 := Real.rpow_le_one (hη z).1 (hη z).2
    (sub_nonneg.mpr p.one_lt.le)
  rw [testTimeDerivative, h.fderiv, smul_apply, smul_eq_mul, abs_mul,
    abs_of_nonneg (mul_nonneg p.pos.le hr), testTimeDerivative]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right p.pos.le hr₁) (abs_nonneg _)

/-- The cutoff errors admit their own datum-dependent prefactor, uniformly in the reaction parameter. -/
private theorem data_reaction_interior_cutoff_bound {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (D : Set (Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (b c : ℝ) (hbc : b < c) (G : Space n × ℝ → ℝ)
    (hG : ContDiff ℝ (⊤ : ℕ∞) G ∧ HasCompactSupport G ∧ tsupport G ⊆ spaceTimeCylinder D b c)
    (C₀ : ℕ → Set (Space n × ℝ))
    (hsub : ∀ i, C₀ i ⊆ spaceTimeCylinder D b c)
    (hC₀ : ∀ i, MeasurableSet (C₀ i))
    (η : ℕ → Space n × ℝ → ℝ) (hη : HasNestedCutoffs C₀ η)
    (L : ℝ) (hL : ∀ i z, ‖testSpatialGradient (η i) z‖ + |testTimeDerivative (η i) z| ≤ L * 2 ^ i)
    (s : ℝ) (hs : s = 1 ∨ s = -1) (k ε : ℝ) (hε : 0 < ε) :
    ∃ J > 0, ∀ (parameter₀ : ℝ) (_hparameter : 0 < parameter₀)
      (W : CorrectionSlab p hD b c) (_hW : SolvesDataReaction hbc A G parameter₀ W) (i : ℕ),
      let v := fun z => positivePart (s * W.value z - interiorLevel k ε i)
      (∫⁻ z in C₀ i, ENNReal.ofReal
        (v z ^ p.val * ‖testSpatialGradient (η i) z‖ ^ p.val +
          v z ^ (2 : ℕ) * |testTimeDerivative (fun y => η i y ^ p.val) z|)) ≤
        ENNReal.ofReal (J * ((2 : ℝ) ^ p.val) ^ i) *
          levelMeasure (C₀ i) (s • W.value) (interiorLevel k ε i) := by
  let Q := spaceTimeCylinder D b c
  let M := ⨆ z : Q, |G z|
  let H := max M 0 + |k|
  let l := max L 1
  let J := H ^ p.val * l ^ p.val + H ^ (2 : ℕ) * (p.val * l) + 1
  have hH : 0 ≤ H := add_nonneg (le_max_right _ _) (abs_nonneg _)
  have hl : 0 ≤ l := (zero_le_one' ℝ).trans (le_max_right _ _)
  have hJ : 0 < J := by
    dsimp [J]
    exact add_pos_of_nonneg_of_pos
      (add_nonneg (mul_nonneg (Real.rpow_nonneg hH _) (Real.rpow_nonneg hl _))
        (mul_nonneg (sq_nonneg _) (mul_nonneg p.pos.le hl))) one_pos
  refine ⟨J, hJ, ?_⟩
  intro parameter₀ hparameter W hW i v
  have htwo : 0 ≤ (2 : ℝ) ^ i := by positivity
  have hpow : ((2 : ℝ) ^ i) ^ p.val = ((2 : ℝ) ^ p.val) ^ i := by
    rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm,
      Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  have htwo_le : (2 : ℝ) ^ i ≤ ((2 : ℝ) ^ p.val) ^ i := by
    have h := Real.rpow_le_rpow_of_exponent_le (x := (2 : ℝ) ^ i)
      (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) p.one_lt.le
    simpa only [Real.rpow_one, hpow] using h
  have hbase : 0 ≤ ((2 : ℝ) ^ p.val) ^ i := by positivity
  have hlevel : k ≤ interiorLevel k ε i := by
    have hden : (1 : ℝ) ≤ 2 ^ (i + 1) := one_le_pow₀ (by norm_num)
    have hdiv := div_le_self hε.le hden
    unfold interiorLevel
    linarith only [hdiv]
  have hw := data_reaction_constant_bounds hn p ν Λ A D hD hDb b c hbc
    G hG parameter₀ hparameter W hW
  let S := {z | interiorLevel k ε i < (s • W.value) z}
  refine (lintegral_mono_ae (g := S.indicator
    (fun _ => ENNReal.ofReal (J * ((2 : ℝ) ^ p.val) ^ i))) ?_).trans ?_
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset (hsub i) hw] with z hz
    by_cases hzS : z ∈ S
    · rw [indicator_of_mem hzS]
      have hsw : s * W.value z ≤ M := by
        rcases hs with rfl | rfl
        · simpa only [one_mul] using hz.2
        · simpa only [neg_one_mul] using neg_le.mp hz.1
      have hv : 0 ≤ v z := le_max_right _ _
      have hvH : v z ≤ H := by
        apply max_le _ hH
        exact (sub_le_sub hsw hlevel).trans
          (add_le_add (le_max_left M 0) (neg_le_abs k))
      have hd : ‖testSpatialGradient (η i) z‖ ≤ l * 2 ^ i :=
        (le_add_of_nonneg_right (abs_nonneg _)).trans
          ((hL i z).trans (mul_le_mul_of_nonneg_right (le_max_left L 1) htwo))
      have ht : |testTimeDerivative (η i) z| ≤ l * 2 ^ i :=
        (le_add_of_nonneg_left (norm_nonneg _)).trans
          ((hL i z).trans (mul_le_mul_of_nonneg_right (le_max_left L 1) htwo))
      have hηt := abs_time_derivative_cutoff_rpow_le p
        ((hη i).1.differentiable (by simp)) (hη i).2.2.2.1 z
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ H ^ p.val * (l * 2 ^ i) ^ p.val +
            H ^ (2 : ℕ) * (p.val * (l * 2 ^ i)) := by
          refine add_le_add (mul_le_mul (Real.rpow_le_rpow hv hvH p.pos.le)
            (Real.rpow_le_rpow (norm_nonneg _) hd p.pos.le)
            (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg hH _)) ?_
          exact mul_le_mul (pow_le_pow_left₀ hv hvH _)
            (hηt.trans (mul_le_mul_of_nonneg_left ht p.pos.le)) (abs_nonneg _) (sq_nonneg _)
        _ ≤ J * ((2 : ℝ) ^ p.val) ^ i := by
          rw [Real.mul_rpow hl htwo, hpow]
          have ht' := mul_le_mul_of_nonneg_left htwo_le
            (mul_nonneg (sq_nonneg H) (mul_nonneg p.pos.le hl))
          calc
            _ = H ^ p.val * l ^ p.val * ((2 : ℝ) ^ p.val) ^ i +
                H ^ (2 : ℕ) * (p.val * l) * 2 ^ i := by ring
            _ ≤ H ^ p.val * l ^ p.val * ((2 : ℝ) ^ p.val) ^ i +
                H ^ (2 : ℕ) * (p.val * l) * ((2 : ℝ) ^ p.val) ^ i := add_le_add_right ht' _
            _ ≤ J * ((2 : ℝ) ^ p.val) ^ i := by
              rw [← add_mul]
              exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hbase
    · have hnot : s * W.value z ≤ interiorLevel k ε i := le_of_not_gt hzS
      have hv : v z = 0 := max_eq_right (sub_nonpos.mpr hnot)
      simp [indicator_of_notMem hzS, hv, Real.zero_rpow p.pos.ne']
  · refine (lintegral_indicator_const_le _ _).trans_eq ?_
    rw [Measure.restrict_apply' (hC₀ i), levelMeasure, inter_comm]

set_option linter.unusedVariables false in
theorem data_reaction_interior_level_energy {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ) (A : StructureOperator n) [IsResolutivityStructure p ν Λ A] (D : Set (Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D) (b c : ℝ) (hbc : b < c) (G : (Space n × ℝ → ℝ)) (hG : ContDiff ℝ (⊤ : ℕ∞) G ∧ HasCompactSupport G ∧ tsupport G ⊆ (spaceTimeCylinder D b c)) (C : Set (Space n × ℝ)) (hC : IsOpen C) (hCc : IsCompact (closure C)) (hsub : closure C ⊆ (spaceTimeCylinder D b c)) (C₀ : ℕ → Set (Space n × ℝ)) (hC₀ : ∀ j, IsOpen (C₀ j) ∧ closure (C₀ (j+1)) ⊆ C₀ j ∧ C₀ j ⊆ C) (η : ℕ → (Space n × ℝ → ℝ)) (hη : HasNestedCutoffs C₀ η) (L : ℝ) (hL : ∀ j z, ‖testSpatialGradient (η j) z‖ + |testTimeDerivative (η j) z| ≤ L * 2 ^ j) (s : ℝ) (hs : s = 1 ∨ s = -1) (k : ℝ) (hk : ∀ z ∈ C, s * G z ≤ k) (ε : ℝ) (hε : 0 < ε) : ∃ K K₁ B₀ : ℝ, 0 < K ∧ 0 < K₁ ∧ 1 < B₀ ∧ ∀ (parameter₀ : ℝ) (hparameter : 0 < parameter₀) (W : CorrectionSlab p hD b c) (hW : SolvesDataReaction hbc A G parameter₀ W), ∀ i : ℕ, squareSliceSup D b c (fun z => positivePart (s * W.value z - (interiorLevel k ε i))) (η i) p.val + (∫⁻ z in C₀ i, ‖(levelGradient (interiorLevel k ε i) (s • W.value) (s • W.gradient)) z‖ₑ ^ p.val * ENNReal.ofReal (η i z ^ p.val)) ≤ ENNReal.ofReal K * (∫⁻ z in C₀ i, ENNReal.ofReal ((fun z => positivePart (s * W.value z - (interiorLevel k ε i))) z ^ p.val * ‖testSpatialGradient (η i) z‖ ^ p.val + (fun z => positivePart (s * W.value z - (interiorLevel k ε i))) z ^ (2 : ℕ) * |testTimeDerivative (fun z => η i z ^ p.val) z|)) ∧ ENNReal.ofReal K * (∫⁻ z in C₀ i, ENNReal.ofReal ((fun z => positivePart (s * W.value z - (interiorLevel k ε i))) z ^ p.val * ‖testSpatialGradient (η i) z‖ ^ p.val + (fun z => positivePart (s * W.value z - (interiorLevel k ε i))) z ^ (2 : ℕ) * |testTimeDerivative (fun z => η i z ^ p.val) z|)) ≤ ENNReal.ofReal (K₁ * B₀ ^ i) * (fun i : ℕ => levelMeasure (C₀ i) (s • W.value) (interiorLevel k ε i)) i := by
  obtain ⟨K, hK, henergy⟩ := data_reaction_cutoff_energy hn p ν Λ A D hD hDb b c hbc G hG
  have hCsub (i : ℕ) : closure (C₀ i) ⊆ spaceTimeCylinder D b c :=
    (closure_mono (hC₀ i).2.2).trans hsub
  have hCsub' (i : ℕ) : C₀ i ⊆ spaceTimeCylinder D b c :=
    subset_closure.trans (hCsub i)
  obtain ⟨J, hJ, hcutoff⟩ := data_reaction_interior_cutoff_bound hn p ν Λ A D hD hDb b c hbc
    G hG C₀ hCsub' (fun i => (hC₀ i).1.measurableSet) η hη L hL s hs k ε hε
  let B₀ := (2 : ℝ) ^ p.val
  have hB₀ : 1 < B₀ := Real.one_lt_rpow (by norm_num) p.pos
  refine ⟨K, K * J, B₀, hK, mul_pos hK hJ, hB₀, ?_⟩
  intro parameter₀ hparameter W hW i
  have hlevel : k ≤ interiorLevel k ε i := by
    have hden : (1 : ℝ) ≤ 2 ^ (i + 1) := one_le_pow₀ (by norm_num)
    have hdiv := div_le_self hε.le hden
    unfold interiorLevel
    linarith only [hdiv]
  let ξ : Analysis.smoothTestSubmodule (C₀ i) := ⟨η i, (hη i).1, (hη i).2.1, (hη i).2.2.1⟩
  refine ⟨henergy parameter₀ hparameter W hW (C₀ i) (hC₀ i).1
    (hCc.of_isClosed_subset isClosed_closure (closure_mono (hC₀ i).2.2)) (hCsub i)
    s hs (interiorLevel k ε i) (fun z hz => (hk z ((hC₀ i).2.2 hz)).trans hlevel)
    ξ (hη i).2.2.2.1, ?_⟩
  calc
    _ ≤ ENNReal.ofReal K * (ENNReal.ofReal (J * B₀ ^ i) *
        levelMeasure (C₀ i) (s • W.value) (interiorLevel k ε i)) :=
      by gcongr; exact hcutoff parameter₀ hparameter W hW i
    _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul hK.le, mul_assoc]
end PParabolic.Coefficient.Internal


namespace PParabolic.Coefficient.Internal

open Set Filter MeasureTheory
open scoped ENNReal ContDiff Topology


private theorem data_oscillation_of_ae_interval {n : ℕ} {U : Set (Space n × ℝ)}
    (hU : IsOpen U) (hne : U.Nonempty) {f : Space n × ℝ → ℝ} {a d : ℝ}
    (h : ∀ᵐ z ∂volume.restrict U, a ≤ f z ∧ f z ≤ d) :
    0 ≤ localEssentialOscillation U f ∧ localEssentialOscillation U f ≤ d - a := by
  let μ : Measure (Space n × ℝ) := volume.restrict U
  let : (ae μ).NeBot := ae_restrict_neBot.mpr (hU.measure_ne_zero volume hne)
  have hlo : ∀ᵐ z ∂μ, a ≤ f z := h.mono fun _ hz => hz.1
  have hhi : ∀ᵐ z ∂μ, f z ≤ d := h.mono fun _ hz => hz.2
  have hmin : a ≤ essInf f μ :=
    le_essInf_of_ae_le a hlo (isCoboundedUnder_ge_of_eventually_le _ hhi)
  have hmax : essSup f μ ≤ d :=
    essSup_le_of_ae_le d hhi (isCoboundedUnder_le_of_eventually_le _ hlo)
  have horder : essInf f μ ≤ essSup f μ := liminf_le_limsup ⟨d, hhi⟩ ⟨a, hlo⟩
  exact ⟨sub_nonneg.mpr horder, sub_le_sub hmax hmin⟩

set_option linter.unusedVariables false in
/-- On short interior slabs, homogeneous replacement transfers continuity to essential oscillation. -/
theorem data_reaction_local_essential_oscillation {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A] (D : Set (Space n))
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) (b c : ℝ) (hbc : b < c)
    (G : (Space n × ℝ → ℝ))
    (hG : ContDiff ℝ (⊤ : ℕ∞) G ∧ HasCompactSupport G ∧ tsupport G ⊆ (spaceTimeCylinder D b c))
    (parameter₀ : ℝ) (hparameter : 0 < parameter₀) (W : CorrectionSlab p hD b c)
    (hW : SolvesDataReaction hbc A G parameter₀ W)
    (hs : MemLp (reactionSource G W.value parameter₀) ∞ (volume.restrict (spaceTimeCylinder D b c))) :
    (∀ x ∈ (spaceTimeCylinder D b c), Tendsto (fun r : ℝ => localEssentialOscillation (Metric.ball x r) W.value)
      (𝓝[>] 0) (𝓝 0)) ∧ ∀ (E : Set (Space n)) (hE : IsOpen E) (hEb : Bornology.IsBounded E)
      (s t : ℝ) (hst : s < t), closure (spaceTimeCylinder E s t) ⊆ (spaceTimeCylinder D b c) →
      ∀ (v : (Space n × ℝ → ℝ)) (M : ℝ), ContinuousOn v (spaceTimeCylinder E s t) →
      (∀ᵐ z ∂(volume.restrict (spaceTimeCylinder E s t)), |W.value z - v z| ≤ (t - s) * M) →
      ∀ U : Set (Space n × ℝ), U.Nonempty → IsOpen U → IsCompact (closure U) →
      closure U ⊆ (spaceTimeCylinder E s t) →
      localEssentialOscillation U W.value ≤
        (⨆ z : U, v z) - (⨅ z : U, v z) + 2 * (t - s) * M := by
  refine ⟨?_, ?_⟩
  · intro x hx
    apply Metric.tendsto_nhds.2
    intro ε hε
    let Q := spaceTimeCylinder D b c
    let q := reactionSource G W.value parameter₀
    let M := (eLpNorm q ∞ (volume.restrict Q)).toReal
    have hM : 0 ≤ M := ENNReal.toReal_nonneg
    have hq : ∀ᵐ z ∂volume.restrict Q, |q z| ≤ M := by
      simpa only [Real.norm_eq_abs] using Internal.ae_norm_le_eLpNorm_top hs
    obtain ⟨δ, hδ, hδQ⟩ := Metric.isOpen_iff.mp (hD.prod isOpen_Ioo) x hx
    let ρ := min (δ / 2) (ε / (16 * (M + 1)))
    have hpos : 0 < ρ := lt_min (by positivity) (by positivity)
    have hρδ : ρ < δ := (min_le_left _ _).trans_lt (by linarith)
    have hρM : ρ * (M + 1) ≤ ε / 16 := by
      have h := (le_div_iff₀ (show 0 < 16 * (M + 1) by positivity)).mp
        (min_le_right (δ / 2) (ε / (16 * (M + 1))))
      linarith only [h]
    let E := Metric.ball x.1 ρ
    let s := x.2 - ρ
    let t := x.2 + ρ
    let R := spaceTimeCylinder E s t
    have hE : IsOpen E := Metric.isOpen_ball
    have hEb : Bornology.IsBounded E := Metric.isBounded_ball
    have hst : s < t := by dsimp [s, t]; linarith
    have hR : R = Metric.ball x ρ := by
      change Metric.ball x.1 ρ ×ˢ Ioo (x.2 - ρ) (x.2 + ρ) = _
      rw [← Real.ball_eq_Ioo, ball_prod_same]
    have hRQ : closure R ⊆ Q := by
      rw [hR]
      exact Metric.closure_ball_subset_closedBall.trans
        ((Metric.closedBall_subset_ball hρδ).trans hδQ)
    have hxR : x ∈ R := hR.symm ▸ Metric.mem_ball_self hpos
    obtain ⟨P, hP, _, _⟩ :=
      data_reaction_rough_lift hn p ν Λ A D hD hDb b c hbc G hG parameter₀ hparameter W hW
        E hE hEb s t hst hRQ
    obtain ⟨V, hV₀, hbal, hsol⟩ :=
      data_reaction_homogeneous_replacement hn p ν Λ A D hD hDb b c hbc G hG parameter₀
        hparameter W hW E hE hEb s t hst hRQ P hP
    obtain ⟨hclose, hbounded⟩ :=
      data_reaction_drift_comparison hn p ν Λ A D hD hDb b c hbc G hG parameter₀
        hparameter W hW E hE hEb s t hst hRQ P hP V hV₀ hbal hsol M
        (ae_mono (Measure.restrict_mono (subset_closure.trans hRQ) le_rfl) hq)
    let L := (eLpNorm (W.value + V.value) ∞ (volume.restrict R)).toReal
    have hL : ∀ᵐ z ∂volume.restrict R, |(W.value + V.value) z| ≤ L := by
      simpa only [Real.norm_eq_abs] using Internal.ae_norm_le_eLpNorm_top hbounded
    obtain ⟨v, hv, hvae, _⟩ :=
      bounded_homogeneous_interior_continuous_representative hn p ν Λ A E hE hEb s t hst
        (W.value + V.value) (W.gradient + V.gradient) hsol L hL
    have hclose' : ∀ᵐ z ∂volume.restrict R, |W.value z - v z| ≤ (t - s) * M := by
      filter_upwards [hclose, hvae] with z hz heq
      rwa [heq]
    obtain ⟨η, hη, hvη⟩ := Metric.continuousWithinAt_iff.mp (hv x hxR)
      (ε / 4) (by positivity)
    have hrnear : ∀ᶠ r : ℝ in 𝓝[>] 0, r < min ρ η :=
      (gt_mem_nhds (lt_min hpos hη)).filter_mono nhdsWithin_le_nhds
    filter_upwards [hrnear, self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with r hr hrg
    have hrpos : 0 < r := hrg
    have hsub : Metric.ball x r ⊆ R := by
      rw [hR]
      exact Metric.ball_subset_ball (hr.le.trans (min_le_left _ _))
    let error := ε / 4 + (t - s) * M
    have hinter : ∀ᵐ z ∂volume.restrict (Metric.ball x r),
        v x - error ≤ W.value z ∧ W.value z ≤ v x + error := by
      filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) hclose',
        ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz hzr
      have hvz := hvη (hsub hzr)
        ((Metric.mem_ball.mp hzr).trans (hr.trans_le (min_le_right _ _)))
      have hvz' := abs_lt.mp (Real.dist_eq (v z) (v x) ▸ hvz)
      have hz' := abs_le.mp hz
      dsimp [error]
      constructor <;> linarith
    obtain ⟨hlo, hhi⟩ := data_oscillation_of_ae_interval Metric.isOpen_ball
      ⟨x, Metric.mem_ball_self hrpos⟩ hinter
    have htime : (t - s) * M ≤ ε / 8 := by
      dsimp [s, t]
      nlinarith only [hρM, hpos]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hlo]
    dsimp [error] at hhi
    linarith only [hhi, htime, hε]
  · intro E _ _ s t _ _ v M hv hdist U hne hU hUc hsub
    have hUsub : U ⊆ spaceTimeCylinder E s t := subset_closure.trans hsub
    obtain ⟨C, hC⟩ := hUc.exists_bound_of_continuousOn (hv.mono hsub)
    have hb (z : U) : |v z| ≤ C := by
      simpa only [Real.norm_eq_abs] using hC z (subset_closure z.property)
    have hUpper : BddAbove (range fun z : U => v z) :=
      ⟨C, forall_mem_range.mpr fun z => (abs_le.mp (hb z)).2⟩
    have hLower : BddBelow (range fun z : U => v z) :=
      ⟨-C, forall_mem_range.mpr fun z => (abs_le.mp (hb z)).1⟩
    have hinter : ∀ᵐ z ∂volume.restrict U,
        (⨅ y : U, v y) - (t - s) * M ≤ W.value z ∧
        W.value z ≤ (⨆ y : U, v y) + (t - s) * M := by
      filter_upwards [ae_mono (Measure.restrict_mono hUsub le_rfl) hdist,
        ae_restrict_mem hU.measurableSet] with z hz hmem
      have hlo := ciInf_le hLower (⟨z, hmem⟩ : U)
      have hhi := le_ciSup hUpper (⟨z, hmem⟩ : U)
      have hz' := abs_le.mp hz
      constructor <;> linarith
    have h := (data_oscillation_of_ae_interval hU hne hinter).2
    linarith only [h]

end PParabolic.Coefficient.Internal

noncomputable section

namespace PParabolic.Coefficient.Internal

open Set Filter MeasureTheory
open scoped ENNReal ContDiff Topology
open FunctionSpaces (spatialMeasure W1pFunction W10pFunction smoothSpatialGradient)
open FunctionSpaces.Evolution (timeMeasure)
open Equation.LocalEnergy.Weak (HasEnergyOn HasCoherentSpatialGradient cylinderMeasure
  testSpatialGradient testTimeDerivative smoothSpatialGradient_slice_eq_testSpatialGradient)
open Equation.Internal.LocalEnergy.Weak (ae_timeMeasure_iff weakGradient_const)
open FunctionSpaces.Internal (basisVec weakGradient_add_of_memLp weakGradient_smul)
open FunctionSpaces.Internal.Replacement.Order (positivePartW1p)
open FunctionSpaces.SobolevTruncation (levelGradient)
open FunctionSpaces.Internal.SobolevTruncation (memLp_levelGradient)

/-- The signed level truncation of the slab profile in the interior energy space. -/
private theorem data_signed_level_has_energy_on {n : ℕ} (p : Exponent)
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) {b c : ℝ}
    (W : CorrectionSlab p hD b c) (s k : ℝ) :
    HasEnergyOn p D b c (fun z => positivePart (s * W.value z - k))
      (levelGradient k (s • W.value) (s • W.gradient)) := by
  let μ := spatialMeasure D
  let τ := volume.restrict (Ioo b c)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : IsFiniteMeasure τ := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (cylinderMeasure D b c) := inferInstanceAs (IsFiniteMeasure (μ.prod τ))
  have hu : MemLp (fun z => s * W.value z - k) p.q (cylinderMeasure D b c) :=
    (W.energy.value_memLp.const_mul s).sub (memLp_const k)
  have hg := W.energy.gradient_memLp.const_smul s
  have hpos : LipschitzWith 1 (fun r : ℝ => max r 0) := LipschitzWith.id.max_const 0
  refine ⟨hpos.comp_memLp (by norm_num) hu,
    memLp_levelGradient (W.energy.value_memLp.const_smul s).aestronglyMeasurable hg k, ?_⟩
  filter_upwards [Analysis.Internal.ae_memLp_sections p W.energy.value_memLp,
    Analysis.Internal.ae_memLp_sections p hg, W.energy.weakGradient] with t hv ht hw
  have hv' := hv.const_mul s
  let u : W1pFunction D p.q :=
    { toFun := fun x => s * W.value (x,t) - k
      grad := fun x i => (s • W.gradient (x,t)) i
      memLp := hv'.sub (memLp_const k)
      gradMemLp := fun i => ht.eval_piLp i
      hasWeakGradient := by
        simpa only [smul_eq_mul, sub_eq_add_neg, add_zero, Pi.smul_apply, PiLp.smul_apply] using
          weakGradient_add_of_memLp hD p hv' (memLp_const (-k))
            (fun i => ht.eval_piLp i) (fun _ => memLp_const 0)
            (weakGradient_smul s hw) (weakGradient_const D (-k)) }
  have hwpos := (positivePartW1p p hD u).hasWeakGradient
  apply FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := hwpos) EventuallyEq.rfl
  intro i
  filter_upwards with x
  change (if 0 < s * W.value (x,t) - k then (s • W.gradient (x,t)) i else 0) =
    (levelGradient k (s • W.value) (s • W.gradient) (x,t)) i
  unfold levelGradient
  by_cases hx : k < s * W.value (x,t)
  · rw [if_pos (sub_pos.mpr hx),
      indicator_of_mem (show (x,t) ∈ {z | k < (s • W.value) z} from hx)]
    rfl
  · rw [if_neg (mt sub_pos.mp hx),
      indicator_of_notMem (show (x,t) ∉ {z | k < (s • W.value) z} from hx)]
    rfl

/-- A compact space-time multiplier preserves energy and gives actual zero-trace slices. -/
private theorem data_interior_sobolev_product {n : ℕ} (p : Exponent)
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) {b c : ℝ}
    {v : Space n × ℝ → ℝ} {H : Space n × ℝ → HilbertVec n}
    (hE : HasEnergyOn p D b c v H)
    {q : Space n × ℝ → ℝ} (hq : ContDiff ℝ 1 q) (hqc : HasCompactSupport q)
    (hqD : tsupport q ⊆ D ×ˢ univ) :
    let J := fun z => q z • H z + v z • testSpatialGradient q z
    HasEnergyOn p D b c (fun z => v z * q z) J ∧
      ∀ᵐ t ∂timeMeasure b c, ∃ w : W10pFunction D p.q,
        (fun x => v (x,t.val) * q (x,t.val)) =ᵐ[spatialMeasure D] w.toFun ∧
        (fun x => J (x,t.val)) =ᵐ[spatialMeasure D] fun x => HilbertVec.ofVec (w.grad x) := by
  let μ := cylinderMeasure D b c
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo b c)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let J := fun z => q z • H z + v z • testSpatialGradient q z
  have hd : Continuous (testSpatialGradient q) := by
    apply (PiLp.continuous_toLp 2 _).comp
    exact continuous_pi fun i =>
      (hq.continuous_fderiv (by norm_num)).clm_apply
        (continuous_const (y := (basisVec i, (0 : ℝ))))
  have hdc : HasCompactSupport (testSpatialGradient q) := by
    apply hqc.isCompact.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (isClosed_tsupport q)
    intro z hz
    by_contra hn
    apply hz
    apply PiLp.ext
    intro i
    change fderiv ℝ q z (basisVec i,0) = 0
    rw [fderiv_of_notMem_tsupport ℝ hn, zero_apply]
  have hqtop : MemLp q ⊤ μ := hq.continuous.memLp_top_of_hasCompactSupport hqc μ
  have hdtop : MemLp (testSpatialGradient q) ⊤ μ := hd.memLp_top_of_hasCompactSupport hdc μ
  have hvq : MemLp (fun z => v z * q z) p.q μ := hE.value_memLp.mul hqtop
  have hJ : MemLp J p.q μ := (hqtop.smul hE.gradient_memLp).add (hE.value_memLp.smul hdtop)
  have hs : ∀ᵐ t ∂volume.restrict (Ioo b c),
      PParabolic.FunctionSpaces.HasWeakGradientOn D
        (fun x => v (x,t) * q (x,t)) (fun x i => J (x,t) i) ∧
      ∃ w : W10pFunction D p.q,
        (fun x => v (x,t) * q (x,t)) =ᵐ[spatialMeasure D] w.toFun ∧
        (fun x => J (x,t)) =ᵐ[spatialMeasure D] fun x => HilbertVec.ofVec (w.grad x) := by
    filter_upwards [Analysis.Internal.ae_memLp_sections p hE.value_memLp,
      Analysis.Internal.ae_memLp_sections p hE.gradient_memLp, hE.weakGradient,
      Analysis.Internal.ae_memLp_sections p hvq, Analysis.Internal.ae_memLp_sections p hJ]
      with t hv hg hw hvqt hJt
    let qt := fun x : Space n => q (x,t)
    have hqt : ContDiff ℝ 1 qt := hq.comp (contDiff_id.prodMk contDiff_const)
    have hqts : tsupport qt ⊆ Prod.fst '' tsupport q := by
      apply closure_minimal _ (hqc.isCompact.image continuous_fst).isClosed
      intro x hx
      exact ⟨(x,t), subset_tsupport q hx, rfl⟩
    have hqtc : HasCompactSupport qt :=
      (hqc.isCompact.image continuous_fst).of_isClosed_subset (isClosed_tsupport _) hqts
    have hqtD : tsupport qt ⊆ D := hqts.trans (by
      rintro x ⟨z,hz,rfl⟩
      exact (hqD hz).1)
    let w : W1pFunction D p.q :=
      { toFun := fun x => v (x,t)
        grad := fun x i => H (x,t) i
        memLp := hv
        gradMemLp := fun i => hg.eval_piLp i
        hasWeakGradient := hw }
    have hweak : FunctionSpaces.HasWeakGradientOn D
        (fun x => v (x,t) * q (x,t)) (fun x i => J (x,t) i) := by
      have hh := FunctionSpaces.Internal.LocalEnergy.Spatial.local_weakGradient_mul_C1
        p hD w hqt hqtc hqtD
      have hgrad (x : Space n) (i : Fin n) :
          fderiv ℝ qt x (basisVec i) = testSpatialGradient q (x,t) i :=
        congrArg (fun y : HilbertVec n => y i)
          (smoothSpatialGradient_slice_eq_testSpatialGradient (hq.differentiable (by simp)) x t)
      simpa only [w, qt, mul_comm (v (_, _)) (q (_, _)), ← hgrad, J, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul] using hh
    let wq : W1pFunction D p.q :=
      { toFun := fun x => v (x,t) * q (x,t)
        grad := fun x i => J (x,t) i
        memLp := hvqt
        gradMemLp := fun i => hJt.eval_piLp i
        hasWeakGradient := hweak }
    obtain ⟨w₀, hw₀⟩ := FunctionSpaces.Internal.CompactSobolev.exists_w10p_of_compact_ae_support
      p hD hqtc.isCompact hqtD wq (ae_of_all _ fun x hx => by
        change v (x,t) * qt x = 0
        rw [image_eq_zero_of_notMem_tsupport hx, mul_zero])
    exact ⟨hweak, w₀, by rw [hw₀], by rw [hw₀]⟩
  exact ⟨⟨hvq, hJ, hs.mono fun _ ht => ht.1⟩, ae_timeMeasure_iff.mpr (hs.mono fun _ ht => ht.2)⟩


/-- The selected power controls the square weight and has a bounded differentiated factor. -/
private theorem data_sobolev_cutoff_power_properties {n : ℕ} (p : Exponent)
    {η : Space n × ℝ → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hηb : ∀ z, η z ∈ Icc (0 : ℝ) 1) :
    let a := sobolevCutoffPower p
    let q := fun z => η z ^ a
    1 ≤ a ∧ ContDiff ℝ 1 q ∧ tsupport q ⊆ tsupport η ∧
      (∀ z, q z ^ (2 : ℝ) ≤ η z ^ p.val) ∧
      (∀ z, 0 ≤ q z ∧ q z ≤ η z) ∧
      ∀ z, ‖testSpatialGradient q z‖ ≤ a * ‖testSpatialGradient η z‖ := by
  let a := sobolevCutoffPower p
  let q := fun z => η z ^ a
  have ha : 1 ≤ a := by
    by_cases hp : p.val < 2
    · simp [a, sobolevCutoffPower, hp]
    · simp only [a, sobolevCutoffPower, if_neg hp]
      linarith only [le_of_not_gt hp]
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hpa : p.val ≤ a * 2 := by
    by_cases hp : p.val < 2
    · simpa [a, sobolevCutoffPower, hp] using hp.le
    · simp [a, sobolevCutoffPower, hp]
  refine ⟨ha, (hη.of_le (by simp) : ContDiff ℝ 1 η).rpow_const_of_le (by simpa using ha),
    tsupport_comp_subset (g := fun r : ℝ => r ^ a) (Real.zero_rpow ha0.ne') η, ?_, ?_, ?_⟩
  · intro z
    change (η z ^ a) ^ (2 : ℝ) ≤ _
    rw [← Real.rpow_mul (hηb z).1]
    exact Real.rpow_le_rpow_of_exponent_ge' (hηb z).1 (hηb z).2 p.pos.le hpa
  · intro z
    refine ⟨Real.rpow_nonneg (hηb z).1 _, ?_⟩
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge' (hηb z).1 (hηb z).2 zero_le_one ha
  · intro z
    have hg : testSpatialGradient q z = (a * η z ^ (a - 1)) • testSpatialGradient η z := by
      apply PiLp.ext
      intro i
      change fderiv ℝ q z (basisVec i,0) =
        (a * η z ^ (a - 1)) * fderiv ℝ η z (basisVec i,0)
      have hd := ((hη.differentiable (by simp)) z).hasFDerivAt.rpow_const (p := a) (Or.inr ha)
      rw [show fderiv ℝ q z = _ from hd.fderiv]
      rfl
    have hr : 0 ≤ η z ^ (a - 1) := Real.rpow_nonneg (hηb z).1 _
    have hr₁ := Real.rpow_le_one (hηb z).1 (hηb z).2 (sub_nonneg.mpr ha)
    rw [hg, norm_smul, Real.norm_of_nonneg (mul_nonneg ha0.le hr)]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right ha0.le hr₁) (norm_nonneg _)

/-- The spatial product rule costs the weighted gradient and the spatial cutoff error. -/
private theorem data_sobolev_product_pointwise {n : ℕ} (p : Exponent)
    {a v q e : ℝ} (ha : 0 ≤ a) (hv : 0 ≤ v) (hq : 0 ≤ q) (hqe : q ≤ e)
    (H F E : HilbertVec n) (hd : ‖F‖ ≤ a * ‖E‖) :
    ‖q • H + v • F‖ₑ ^ p.val ≤
      (2 : ℝ≥0∞) ^ (p.val - 1) *
        (‖H‖ₑ ^ p.val * ENNReal.ofReal (e ^ p.val) +
          ENNReal.ofReal (a ^ p.val) * ENNReal.ofReal (v ^ p.val * ‖E‖ ^ p.val)) := by
  refine (ENNReal.rpow_le_rpow (enorm_add_le _ _) p.pos.le).trans ?_
  refine (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ p.one_lt.le).trans ?_
  apply mul_le_mul' le_rfl
  have hmain : ‖q • H‖ₑ ^ p.val ≤ ‖H‖ₑ ^ p.val * ENNReal.ofReal (e ^ p.val) := by
    rw [enorm_smul, Real.enorm_eq_ofReal hq, ENNReal.mul_rpow_of_nonneg _ _ p.pos.le,
      ENNReal.ofReal_rpow_of_nonneg hq p.pos.le, mul_comm]
    exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hq hqe p.pos.le))
  refine add_le_add hmain ?_
  have hnorm : ‖v • F‖ ≤ a * (v * ‖E‖) := by
    rw [norm_smul, Real.norm_of_nonneg hv]
    exact (mul_le_mul_of_nonneg_left hd hv).trans_eq (by ring)
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) p.pos.le]
  refine (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) hnorm p.pos.le)).trans_eq ?_
  rw [Real.mul_rpow ha (mul_nonneg hv (norm_nonneg _)), Real.mul_rpow hv (norm_nonneg _),
    ENNReal.ofReal_mul (Real.rpow_nonneg ha _)]

set_option linter.unusedVariables false in
/-- The interior Sobolev cutoff factors in the signed iteration of `lem:coefficient-data`
(forthcoming revision of arXiv:2610.26466). -/
theorem interior_sobolev_cutoff_powers {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (D : Set (Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (b c : ℝ) (hbc : b < c) (G : (Space n × ℝ → ℝ))
    (hG : ContDiff ℝ (⊤ : ℕ∞) G ∧ HasCompactSupport G ∧ tsupport G ⊆ (spaceTimeCylinder D b c))
    (C : Set (Space n × ℝ)) (hC : IsOpen C) (hCc : IsCompact (closure C)) (hsub : closure C ⊆ (spaceTimeCylinder D b c))
    (C₀ : ℕ → Set (Space n × ℝ))
    (hC₀ : ∀ j, IsOpen (C₀ j) ∧ closure (C₀ (j+1)) ⊆ C₀ j ∧ C₀ j ⊆ C)
    (η : ℕ → (Space n × ℝ → ℝ)) (hη : HasNestedCutoffs C₀ η)
    (L : ℝ) (hL : ∀ j z, ‖testSpatialGradient (η j) z‖ + |testTimeDerivative (η j) z| ≤ L * 2 ^ j)
    (s : ℝ) (hs : s = 1 ∨ s = -1) (k : ℝ) (hk : ∀ z ∈ C, s * G z ≤ k) (ε : ℝ) (hε : 0 < ε)
    (K B₀ : ℝ) (hK : 0 < K) (hB : 1 < B₀) (hB₂ : (2 : ℝ) ^ p.val ≤ B₀) :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ (parameter₀ : ℝ) (hparameter : 0 < parameter₀)
        (W : CorrectionSlab p hD b c) (hW : SolvesDataReaction hbc A G parameter₀ W), ∀ i : ℕ,
          squareSliceSup D b c (fun z => positivePart (s * W.value z - (interiorLevel k ε i)))
              (η i) p.val
            + (∫⁻ z in C₀ i,
              ‖(levelGradient (interiorLevel k ε i) (s • W.value) (s • W.gradient)) z‖ₑ ^ p.val
                * ENNReal.ofReal (η i z ^ p.val))
            ≤ ENNReal.ofReal (K * B₀ ^ i) *
              (fun i : ℕ => levelMeasure (C₀ i) (s • W.value) (interiorLevel k ε i)) i →
          ∃ J : (Space n × ℝ → HilbertVec n),
            HasCoherentSpatialGradient p (spaceTimeCylinder D b c)
              (fun z => (fun z => positivePart (s * W.value z - (interiorLevel k ε i))) z
                * (fun z => η i z ^ sobolevCutoffPower p) z) J ∧
            (∀ᵐ t ∂timeMeasure b c, ∃ v : W10pFunction D p.q,
              (fun x => (fun z => positivePart (s * W.value z - (interiorLevel k ε i))) (x,t.val)
                * (fun z => η i z ^ sobolevCutoffPower p) (x,t.val))
                =ᵐ[spatialMeasure D] v.toFun ∧
              (fun x => J (x,t.val)) =ᵐ[spatialMeasure D] (fun x => HilbertVec.ofVec (v.grad x))) ∧
            squareSliceSup D b c (fun z => positivePart (s * W.value z - (interiorLevel k ε i)))
                (fun z => η i z ^ sobolevCutoffPower p) 2
              + gradientPower (spaceTimeCylinder D b c) p J
              ≤ ENNReal.ofReal (C₁ * B₀ ^ i) *
                (fun i : ℕ => levelMeasure (C₀ i) (s • W.value) (interiorLevel k ε i)) i := by
  let Q := spaceTimeCylinder D b c
  have hCQ (i : ℕ) : C₀ i ⊆ Q := (hC₀ i).2.2.trans (subset_closure.trans hsub)
  obtain ⟨K₀,hK₀,herror⟩ := data_reaction_interior_cutoff_bound hn p ν Λ A D hD hDb b c hbc
    G hG C₀ hCQ (fun i => (hC₀ i).1.measurableSet) η hη L hL s hs k ε hε
  let a := sobolevCutoffPower p
  let m := (2 : ℝ) ^ (p.val - 1)
  have hm : 0 < m := Real.rpow_pos_of_pos (by norm_num) _
  have ha₀ : 0 ≤ a := by
    unfold a sobolevCutoffPower
    split
    · exact zero_le_one
    · exact div_nonneg p.pos.le (by norm_num)
  have haP : 0 ≤ a ^ p.val := Real.rpow_nonneg ha₀ _
  have hKa : 0 ≤ K + a ^ p.val * K₀ := add_nonneg hK.le (mul_nonneg haP hK₀.le)
  let C₁ := K + m * (K + a ^ p.val * K₀)
  have hC₁ : 0 < C₁ := add_pos_of_pos_of_nonneg hK (mul_nonneg hm.le hKa)
  refine ⟨C₁, hC₁, ?_⟩
  intro parameter₀ hparameter W hW i hbudget
  let kᵢ := interiorLevel k ε i
  let v := fun z => positivePart (s * W.value z - kᵢ)
  let H := levelGradient kᵢ (s • W.value) (s • W.gradient)
  let q := fun z => η i z ^ a
  let J := fun z => q z • H z + v z • testSpatialGradient q z
  obtain ⟨_,hq,hqs,hq₂,hqη,hqd⟩ :=
    data_sobolev_cutoff_power_properties p (hη i).1 (hη i).2.2.2.1
  have hqC : tsupport q ⊆ C₀ i := hqs.trans (hη i).2.2.1
  have hqc : HasCompactSupport q :=
    (hη i).2.1.isCompact.of_isClosed_subset (isClosed_tsupport q) hqs
  have hVH := data_signed_level_has_energy_on p hD hDb W s kᵢ
  obtain ⟨hE, hslices⟩ := data_interior_sobolev_product p hD hDb hVH hq hqc
    (hqC.trans (hCQ i |>.trans (fun _ hz => ⟨hz.1, mem_univ _⟩)))
  refine ⟨J, hE.hasCoherentSpatialGradient p D b c _ _, hslices, ?_⟩
  let Y := ENNReal.ofReal (B₀ ^ i) * levelMeasure (C₀ i) (s • W.value) kᵢ
  let f := fun z => ‖H z‖ₑ ^ p.val * ENNReal.ofReal (η i z ^ p.val)
  let e := fun z => ENNReal.ofReal (v z ^ p.val * ‖testSpatialGradient (η i) z‖ ^ p.val)
  change squareSliceSup D b c v (η i) p.val + (∫⁻ z in C₀ i, f z) ≤
    ENNReal.ofReal (K * B₀ ^ i) * levelMeasure (C₀ i) (s • W.value) kᵢ at hbudget
  rw [ENNReal.ofReal_mul hK.le, mul_assoc] at hbudget
  have hS : squareSliceSup D b c v q 2 ≤ ENNReal.ofReal K * Y := by
    refine (essSup_mono_ae ?_ (by isBoundedDefault) (by isBoundedDefault)).trans
      ((le_add_right le_rfl).trans hbudget)
    exact ae_of_all _ fun t => lintegral_mono fun x =>
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hq₂ (x,t)) (sq_nonneg _))
  have hF : (∫⁻ z in C₀ i, f z) ≤ ENNReal.ofReal K * Y :=
    (le_add_left le_rfl).trans hbudget
  have hError : (∫⁻ z in C₀ i, e z) ≤ ENNReal.ofReal K₀ * Y := by
    refine (lintegral_mono (fun z => ENNReal.ofReal_le_ofReal
      (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (abs_nonneg _))))).trans
      ((herror parameter₀ hparameter W hW i).trans ?_)
    rw [ENNReal.ofReal_mul hK₀.le, mul_assoc]
    exact mul_le_mul' le_rfl (mul_le_mul'
      (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) hB₂ i)) le_rfl)
  have hgrad_support : gradientPower Q p J = ∫⁻ z in C₀ i, ‖J z‖ₑ ^ p.val := by
    let F : Space n × ℝ → ℝ≥0∞ := fun z => ‖J z‖ₑ ^ p.val
    have hF0 : F = (C₀ i).indicator F := by
      funext z
      by_cases hz : z ∈ C₀ i
      · exact (indicator_of_mem hz F).symm
      · have ht : z ∉ tsupport q := fun h => hz (hqC h)
        have hd : testSpatialGradient q z = 0 := by
          simp [testSpatialGradient, fderiv_of_notMem_tsupport ℝ ht, HilbertVec.ofVec_zero]
        rw [indicator_of_notMem hz]
        simp [F, J, image_eq_zero_of_notMem_tsupport ht, hd, ENNReal.zero_rpow_of_pos p.pos]
    change (∫⁻ z in Q, F z) = ∫⁻ z in C₀ i, F z
    calc
      _ = ∫⁻ z in Q, (C₀ i).indicator F z := lintegral_congr (congrFun hF0)
      _ = _ := by
        rw [lintegral_indicator (hC₀ i).1.measurableSet,
          Measure.restrict_restrict (hC₀ i).1.measurableSet, inter_eq_left.mpr (hCQ i)]
  have hf : AEMeasurable f (volume.restrict (C₀ i)) := by
    have hμ : cylinderMeasure D b c = volume.restrict Q := data_cylinder_measure_eq D b c
    have hmH := hμ ▸ hVH.gradient_memLp.aestronglyMeasurable
    exact ((hmH.mono_measure (Measure.restrict_mono (hCQ i) le_rfl)).enorm.pow_const _).mul
      (((hη i).1.continuous.aemeasurable.pow_const _).ennreal_ofReal)
  have hm' : (2 : ℝ≥0∞) ^ (p.val - 1) = ENNReal.ofReal m := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      (sub_nonneg.mpr p.one_lt.le)]
    norm_num
  have hJ : gradientPower Q p J ≤ ENNReal.ofReal m *
      (ENNReal.ofReal K * Y + ENNReal.ofReal (a ^ p.val) * (ENNReal.ofReal K₀ * Y)) := by
    rw [hgrad_support]
    calc
      _ ≤ ∫⁻ z in C₀ i, ENNReal.ofReal m * (f z + ENNReal.ofReal (a ^ p.val) * e z) := by
        apply lintegral_mono
        intro z
        rw [← hm']
        exact data_sobolev_product_pointwise p ha₀ (le_max_right _ _) (hqη z).1 (hqη z).2
          _ _ _ (hqd z)
      _ ≤ _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left' hf,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul' le_rfl (add_le_add hF (mul_le_mul' le_rfl hError))
  change squareSliceSup D b c v q 2 + gradientPower Q p J ≤ _
  refine (add_le_add hS hJ).trans_eq ?_
  rw [ENNReal.ofReal_mul hC₁.le, mul_assoc]
  change _ = ENNReal.ofReal (K + m * (K + a ^ p.val * K₀)) * Y
  rw [ENNReal.ofReal_add hK.le (mul_nonneg hm.le hKa), ENNReal.ofReal_mul hm.le,
    ENNReal.ofReal_add hK.le (mul_nonneg haP hK₀.le), ENNReal.ofReal_mul haP]
  ring

end PParabolic.Coefficient.Internal

namespace PParabolic.Coefficient.Internal

open Set Filter MeasureTheory
open scoped Topology

set_option linter.unusedVariables false in
/-- Vanishing local essential oscillation gives a continuous version of the fixed reaction value. -/
theorem exists_data_reaction_continuous_representative {n : ℕ} (D : Set (Space n))
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) (b c : ℝ) (hbc : b < c)
    (u : (Space n × ℝ → ℝ)) (M : ℝ)
    (hM : (∀ᵐ z ∂(volume.restrict (spaceTimeCylinder D b c)), |u z| ≤ M))
    (hmeas : AEStronglyMeasurable u (volume.restrict (spaceTimeCylinder D b c)))
    (hosc : ∀ x ∈ (spaceTimeCylinder D b c),
      Tendsto (fun r : ℝ => localEssentialOscillation (Metric.ball x r) u) (𝓝[>] 0) (𝓝 0)) :
    ∃ v : (Space n × ℝ → ℝ), ContinuousOn v (spaceTimeCylinder D b c) ∧
      v =ᵐ[volume.restrict (spaceTimeCylinder D b c)] u := by
  let Q := spaceTimeCylinder D b c
  have hQ : IsOpen Q := hD.prod isOpen_Ioo
  have hball : ∀ y : Q, ∃ δ > 0, Metric.ball (y : Space n × ℝ) δ ⊆ Q :=
    fun y => Metric.isOpen_iff.mp hQ y y.property
  choose δ hδ hδQ using hball
  let r (y : Q) (j : ℕ) : ℝ := min (δ y) (1 / ((j : ℝ) + 1))
  have hr (y : Q) (j : ℕ) : 0 < r y j :=
    lt_min (hδ y) (by positivity)
  have hrlim (y : Q) : Tendsto (r y) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall (hr y)⟩
    simpa only [r, min_eq_right (hδ y).le] using
      (tendsto_const_nhds (x := δ y)).min (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  let C (y : Q) (j : ℕ) := Metric.ball (y : Space n × ℝ) (r y j)
  refine Regularity.exists_continuous_representative_of_ae_interval_bounds Q hQ C
    (fun _ _ => Metric.isOpen_ball) (fun y j => Metric.mem_ball_self (hr y j))
    (fun y j => localEssentialOscillation (C y j) u)
    (fun y => (hosc y y.property).comp (hrlim y)) u ?_
  intro y j
  have hCQ : C y j ⊆ Q :=
    (Metric.ball_subset_ball (min_le_left (δ y) _)).trans (hδQ y)
  let μ : Measure (Space n × ℝ) := volume.restrict (C y j)
  have hbound : ∀ᵐ z ∂μ, |u z| ≤ M :=
    ae_mono (Measure.restrict_mono hCQ le_rfl) hM
  have hlower : ∀ᵐ z ∂μ, -M ≤ u z := hbound.mono fun _ hz => (abs_le.mp hz).1
  have hupper : ∀ᵐ z ∂μ, u z ≤ M := hbound.mono fun _ hz => (abs_le.mp hz).2
  exact ⟨essInf u μ, essSup u μ, rfl, (ae_essInf_le ⟨-M, hlower⟩).and (ae_le_essSup ⟨M, hupper⟩)⟩

end PParabolic.Coefficient.Internal

noncomputable section

namespace PParabolic.Coefficient.Internal

open Set Filter MeasureTheory
open scoped ENNReal ContDiff Topology
open FunctionSpaces (spatialMeasure W10pFunction quantitativePhysicalBall)
open FunctionSpaces.Evolution (timeMeasure)
open Equation.LocalEnergy.Weak (testSpatialGradient testTimeDerivative)
open Equation.Internal.LocalEnergy.Weak (ae_timeMeasure_iff)
open FunctionSpaces.SobolevTruncation (levelGradient)

/-- Positive moments of the joint zero extension agree with the original moments. -/
private theorem data_zero_extension_moment {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] (μ : Measure X) {U V : Set X} (hU : MeasurableSet U)
    (hUV : U ⊆ V) (f : X → E) {r : ℝ} (hr : 0 < r) :
    (∫⁻ z in V, ‖U.indicator f z‖ₑ ^ r ∂μ) = ∫⁻ z in U, ‖f z‖ₑ ^ r ∂μ := by
  have heq : (fun z => ‖U.indicator f z‖ₑ ^ r) =
      U.indicator (fun z => ‖f z‖ₑ ^ r) := by
    funext z
    by_cases hz : z ∈ U <;> simp [hz, ENNReal.zero_rpow_of_pos hr]
  rw [heq, lintegral_indicator hU, Measure.restrict_restrict_of_subset hUV]

/-- Apply the initial parabolic Sobolev estimate after extension to a containing ball. -/
private theorem data_interior_parabolic_sobolev {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    (d : ℝ) (hd : max (n : ℝ) p.val < d) {D : Set (Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) {b c : ℝ} (hbc : b < c) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (w : Space n × ℝ → ℝ) (J : Space n × ℝ → HilbertVec n),
        AEStronglyMeasurable w (volume.restrict (spaceTimeCylinder D b c)) →
        MemLp J p.q (volume.restrict (spaceTimeCylinder D b c)) →
        (∀ᵐ t ∂volume.restrict (Ioo b c), ∃ v : W10pFunction D p.q,
          (fun x => w (x,t)) =ᵐ[spatialMeasure D] v.toFun ∧
          (fun x => J (x,t)) =ᵐ[spatialMeasure D] (fun x => HilbertVec.ofVec (v.grad x))) →
        squareSliceSup D b c w 1 1 ≠ ⊤ →
        (∫⁻ z in spaceTimeCylinder D b c, ‖w z‖ₑ ^ (p.val * (1 + 2 / d))) ≤
          ENNReal.ofReal K * (squareSliceSup D b c w 1 1) ^ (p.val / d) *
            gradientPower (spaceTimeCylinder D b c) p J := by
  obtain ⟨M, hM⟩ :=
    hDb.isCompact_closure.bddAbove_image Analysis.continuous_spatialLength.continuousOn
  let R := max 1 M + 1
  have hR : 0 < R := add_pos_of_nonneg_of_pos (zero_le_one.trans (le_max_left _ _)) zero_lt_one
  let B := quantitativePhysicalBall (0 : Space n) R
  have hDB : D ⊆ B := by
    intro x hx
    change spatialLength (x - 0) < R
    rw [sub_zero]
    exact (hM (mem_image_of_mem _ (subset_closure hx))).trans_lt
      (lt_add_of_le_of_pos (le_max_right _ _) zero_lt_one)
  obtain ⟨K, hK, hSob⟩ := initial_parabolic_sobolev hn p d hd 0 R hR
  refine ⟨K, hK, ?_⟩
  intro w J hw hJ hslices hS
  let U := spaceTimeCylinder D b c
  let V := spaceTimeCylinder B b c
  have hU : MeasurableSet U := hD.measurableSet.prod measurableSet_Ioo
  have hUV : U ⊆ V := prod_mono hDB subset_rfl
  have hrestrict : (volume.restrict V).restrict U = volume.restrict U :=
    Measure.restrict_restrict_of_subset hUV
  let wB := U.indicator w
  let JB := U.indicator J
  have hwB : AEStronglyMeasurable wB (volume.restrict V) :=
    (aestronglyMeasurable_indicator_iff hU).mpr (hrestrict.symm ▸ hw)
  have hJB : MemLp JB p.q (volume.restrict V) :=
    (memLp_indicator_iff_restrict hU.nullMeasurableSet).mpr (hrestrict.symm ▸ hJ)
  have hsect {E : Type} [Zero E] (f : Space n × ℝ → E) {t : ℝ} (ht : t ∈ Ioo b c) :
      (fun x => U.indicator f (x,t)) = D.indicator (fun x => f (x,t)) := by
    funext x
    by_cases hx : x ∈ D
    · simp only [indicator_of_mem hx, indicator_of_mem (show (x,t) ∈ U from ⟨hx, ht⟩)]
    · simp only [indicator_of_notMem hx, indicator_of_notMem (show (x,t) ∉ U from fun h => hx h.1)]
  have hSB : squareSliceSup B b c wB 1 1 = squareSliceSup D b c w 1 1 := by
    unfold squareSliceSup
    apply essSup_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
    simp only [Pi.one_apply, Real.one_rpow, mul_one]
    have hwsect (x : Space n) : wB (x,t) = D.indicator (fun y => w (y,t)) x :=
      congrFun (hsect w ht) x
    have hm (r : ℝ) : ENNReal.ofReal (r ^ (2 : ℕ)) = ‖r‖ₑ ^ (2 : ℝ) := by
      rw [ENNReal.rpow_ofNat, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      simp [Real.norm_eq_abs]
    calc
      _ = ∫⁻ x in B, ENNReal.ofReal ((D.indicator (fun y => w (y,t)) x) ^ (2 : ℕ)) :=
        lintegral_congr fun x => congrArg (fun a : ℝ => ENNReal.ofReal (a ^ (2 : ℕ))) (hwsect x)
      _ = _ := by
        simp only [hm]
        exact data_zero_extension_moment volume hD.measurableSet hDB _ (by norm_num)
  have hBslices : ∀ᵐ t ∂volume.restrict (Ioo b c), ∃ v : W10pFunction B p.q,
      (fun x => wB (x,t)) =ᵐ[spatialMeasure B] v.toFun ∧
      (fun x => JB (x,t)) =ᵐ[spatialMeasure B] fun x => HilbertVec.ofVec (v.grad x) := by
    filter_upwards [hslices, ae_restrict_mem (μ := volume) measurableSet_Ioo] with t hslice ht
    obtain ⟨v, hv, hgrad⟩ := hslice
    let vB := FunctionSpaces.DirichletSpace.zeroExtensionWitness (hoU := hD) hDB v
    refine ⟨vB, ?_, ?_⟩
    · rw [show (fun x => wB (x,t)) = D.indicator (fun x => w (x,t)) from hsect w ht]
      exact ((ae_eq_restrict_iff_indicator_ae_eq hD.measurableSet).mp hv).filter_mono
        (ae_mono Measure.restrict_le_self)
    · refine Eventually.filter_mono (ae_mono Measure.restrict_le_self) ?_
      filter_upwards [(ae_eq_restrict_iff_indicator_ae_eq hD.measurableSet).mp hgrad]
        with x hx
      rw [show JB (x,t) = D.indicator (fun x => J (x,t)) x from congrFun (hsect J ht) x]
      by_cases hxD : x ∈ D
      · simpa only [vB, FunctionSpaces.DirichletSpace.zeroExtensionWitness, indicator_of_mem hxD]
          using hx
      · simp only [vB, FunctionSpaces.DirichletSpace.zeroExtensionWitness, indicator_of_notMem hxD]
        exact (map_zero (HilbertVec.ofVecL n)).symm
  have hmoment := hSob b c hbc wB JB hwB hJB hBslices (hSB ▸ hS)
  have hdpos : 0 < d := p.pos.trans ((le_max_right _ _).trans_lt hd)
  have hr : 0 < p.val * (1 + 2 / d) :=
    mul_pos p.pos (add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (by norm_num) hdpos.le))
  change (∫⁻ z in V, ‖U.indicator w z‖ₑ ^ (p.val * (1 + 2 / d))) ≤
    ENNReal.ofReal K * (squareSliceSup B b c wB 1 1) ^ (p.val / d) *
      (∫⁻ z in V, ‖U.indicator J z‖ₑ ^ p.val) at hmoment
  rwa [data_zero_extension_moment volume hU hUV w hr, hSB,
    data_zero_extension_moment volume hU hUV J p.pos] at hmoment

/-- The gap to the next level gives the lower bound on the truncation moment. -/
private theorem data_interior_level_gap_moment {n : ℕ} (C : Set (Space n × ℝ))
    (hC : MeasurableSet C) (u : Space n × ℝ → ℝ)
    (hu : AEMeasurable u (volume.restrict C)) (k ε r : ℝ)
    (hε : 0 < ε) (hr : 0 ≤ r) (i : ℕ) :
    ENNReal.ofReal ((ε / 2 ^ (i + 2)) ^ r) * levelMeasure C u (interiorLevel k ε (i+1)) ≤
      ∫⁻ z in C, ENNReal.ofReal (positivePart (u z - interiorLevel k ε i) ^ r) := by
  let S := {z | interiorLevel k ε (i+1) < u z}
  let δ := ε / 2 ^ (i+2)
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hgap : interiorLevel k ε (i+1) - interiorLevel k ε i = δ := by
    simp only [interiorLevel, δ, Nat.add_assoc, pow_add, pow_one]
    ring
  calc
    _ = ∫⁻ z in S, ENNReal.ofReal (δ ^ r) ∂(volume.restrict C) := by
      rw [lintegral_const, Measure.restrict_apply_univ, Measure.restrict_apply' hC, inter_comm S C]
      rfl
    _ ≤ ∫⁻ z in S, ENNReal.ofReal (positivePart (u z - interiorLevel k ε i) ^ r)
        ∂(volume.restrict C) := by
      have hS : NullMeasurableSet S (volume.restrict C) :=
        hu.nullMeasurableSet_preimage measurableSet_Ioi
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem₀ hS] with z hz
      have hδz : δ ≤ positivePart (u z - interiorLevel k ε i) := by
        rw [← hgap]
        exact (sub_le_sub_right (show interiorLevel k ε (i+1) ≤ u z from le_of_lt hz) _).trans
          (le_max_left _ _)
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hδ hδz hr)
    _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl

set_option linter.unusedVariables false in
/-- The gap and parabolic Sobolev bounds for the interior signed levels. -/
theorem data_reaction_level_sobolev {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (D : Set (Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (b c : ℝ) (hbc : b < c) (G : (Space n × ℝ → ℝ))
    (hG : ContDiff ℝ (⊤ : ℕ∞) G ∧ HasCompactSupport G ∧ tsupport G ⊆ (spaceTimeCylinder D b c))
    (C : Set (Space n × ℝ)) (hC : IsOpen C) (hCc : IsCompact (closure C))
    (hsub : closure C ⊆ (spaceTimeCylinder D b c))
    (C₀ : ℕ → Set (Space n × ℝ))
    (hC₀ : ∀ j, IsOpen (C₀ j) ∧ closure (C₀ (j+1)) ⊆ C₀ j ∧ C₀ j ⊆ C)
    (η : ℕ → (Space n × ℝ → ℝ)) (hη : HasNestedCutoffs C₀ η)
    (L : ℝ) (hL : ∀ j z, ‖testSpatialGradient (η j) z‖ + |testTimeDerivative (η j) z| ≤ L * 2 ^ j)
    (s : ℝ) (hs : s = 1 ∨ s = -1) (k : ℝ) (hk : ∀ z ∈ C, s * G z ≤ k)
    (ε : ℝ) (hε : 0 < ε) (d : ℝ) (hd : max (n : ℝ) p.val < d)
    (B₀ : ℝ) (hB₀ : 1 < B₀) (hB₂ : (2 : ℝ) ^ p.val ≤ B₀) (K₀ : ℝ) (hK₀ : 0 < K₀) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (parameter₀ : ℝ) (hparameter : 0 < parameter₀)
        (W : CorrectionSlab p hD b c) (hW : SolvesDataReaction hbc A G parameter₀ W),
        (∀ i : ℕ,
          squareSliceSup D b c (fun z => positivePart (s * W.value z - (interiorLevel k ε i)))
              (η i) p.val
            + (∫⁻ z in C₀ i,
              ‖(levelGradient (interiorLevel k ε i) (s • W.value) (s • W.gradient)) z‖ₑ ^ p.val
                * ENNReal.ofReal (η i z ^ p.val))
            ≤ ENNReal.ofReal (K₀ * B₀ ^ i) *
              (fun i : ℕ => levelMeasure (C₀ i) (s • W.value) (interiorLevel k ε i)) i) →
        ∀ i : ℕ,
          ENNReal.ofReal ((ε / 2 ^ (i + 2)) ^ (p.val * (1 + 2 / d))) *
            (fun i : ℕ => levelMeasure (C₀ i) (s • W.value) (interiorLevel k ε i)) (i + 1)
          ≤ (∫⁻ z in C₀ (i+1), ENNReal.ofReal
            ((fun z => positivePart (s * W.value z - (interiorLevel k ε i))) z ^ (p.val * (1 + 2 / d)))) ∧
          (∫⁻ z in C₀ (i+1), ENNReal.ofReal
            ((fun z => positivePart (s * W.value z - (interiorLevel k ε i))) z ^ (p.val * (1 + 2 / d))))
          ≤ ENNReal.ofReal K * (ENNReal.ofReal (B₀ ^ i) *
            (fun i : ℕ => levelMeasure (C₀ i) (s • W.value) (interiorLevel k ε i)) i) ^ (1 + p.val / d) := by
  obtain ⟨C₁, hC₁, hcut⟩ := interior_sobolev_cutoff_powers hn p ν Λ A D hD hDb b c hbc
    G hG C hC hCc hsub C₀ hC₀ η hη L hL s hs k hk ε hε K₀ B₀ hK₀ hB₀ hB₂
  obtain ⟨C₂, hC₂, hSob⟩ := data_interior_parabolic_sobolev hn p d hd hD hDb hbc
  let α := p.val / d
  let r := p.val * (1 + 2 / d)
  have hdpos : 0 < d := p.pos.trans ((le_max_right _ _).trans_lt hd)
  have hα : 0 ≤ α := div_nonneg p.pos.le hdpos.le
  have hr : 0 < r :=
    mul_pos p.pos (add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (by norm_num) hdpos.le))
  refine ⟨C₂ * C₁ ^ (1 + α), mul_pos hC₂ (Real.rpow_pos_of_pos hC₁ _), ?_⟩
  intro parameter₀ hparameter W hW hbudget i
  let Q := spaceTimeCylinder D b c
  let μ : Measure (Space n × ℝ) := volume.restrict Q
  let u := s • W.value
  let v := fun z => positivePart (u z - interiorLevel k ε i)
  let q := fun z => η i z ^ sobolevCutoffPower p
  let w := fun z => v z * q z
  let X := ENNReal.ofReal (B₀ ^ i) * levelMeasure (C₀ i) u (interiorLevel k ε i)
  have hCQ (j : ℕ) : C₀ j ⊆ Q := (hC₀ j).2.2.trans (subset_closure.trans hsub)
  have hμ : Equation.LocalEnergy.Weak.cylinderMeasure D b c = μ :=
    data_cylinder_measure_eq D b c
  have hu : AEStronglyMeasurable u μ :=
    hμ ▸ (W.energy.value_memLp.const_smul s).aestronglyMeasurable
  have hv : AEStronglyMeasurable v μ :=
    (((continuous_id.sub continuous_const).max continuous_const :
      Continuous (fun x : ℝ => max (x - interiorLevel k ε i) 0)).comp_aestronglyMeasurable hu)
  have hw : AEStronglyMeasurable w μ :=
    hv.mul (((hη i).1.continuous.aemeasurable.pow_const (sobolevCutoffPower p)).aestronglyMeasurable)
  refine ⟨data_interior_level_gap_moment (C₀ (i+1)) (hC₀ (i+1)).1.measurableSet u
    (hu.aemeasurable.mono_measure (Measure.restrict_mono (hCQ (i+1)) le_rfl)) k ε r hε hr.le i, ?_⟩
  obtain ⟨J, hcoh, hslices, henergy⟩ := hcut parameter₀ hparameter W hW i (hbudget i)
  have hX : X ≠ ⊤ := by
    apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    refine ne_of_lt ((measure_mono ?_).trans_lt hCc.measure_lt_top)
    exact (inter_subset_left : C₀ i ∩ _ ⊆ C₀ i).trans ((hC₀ i).2.2.trans subset_closure)
  have hE : squareSliceSup D b c v q 2 + gradientPower Q p J ≤ ENNReal.ofReal C₁ * X := by
    change squareSliceSup D b c v q 2 + gradientPower Q p J ≤
      ENNReal.ofReal (C₁ * B₀ ^ i) * levelMeasure (C₀ i) u (interiorLevel k ε i) at henergy
    rwa [ENNReal.ofReal_mul hC₁.le, mul_assoc] at henergy
  have hS : squareSliceSup D b c w 1 1 ≤ ENNReal.ofReal C₁ * X := by
    have hsq : squareSliceSup D b c w 1 1 = squareSliceSup D b c v q 2 := by
      simp only [squareSliceSup, w, Pi.one_apply, Real.one_rpow, mul_one, mul_pow, Real.rpow_ofNat]
    exact hsq.le.trans ((le_add_right le_rfl).trans hE)
  have hJ : gradientPower Q p J ≤ ENNReal.ofReal C₁ * X :=
    (le_add_left le_rfl).trans hE
  have hfin : ENNReal.ofReal C₁ * X ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hX
  have hJlp : MemLp J p.q μ := by
    apply (memLp_iff_eLpNorm_of_ne_zero p.q_ne_zero).2
    apply (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top p.q_ne_zero ENNReal.ofReal_ne_top hcoh.1).mpr
    rw [p.q_toReal]
    exact hJ.trans_lt hfin.lt_top
  have hbound := hSob w J hw hJlp (ae_timeMeasure_iff.mp hslices) (ne_of_lt (hS.trans_lt hfin.lt_top))
  calc
    (∫⁻ z in C₀ (i+1), ENNReal.ofReal (v z ^ r)) = ∫⁻ z in C₀ (i+1), ‖w z‖ₑ ^ r := by
      apply setLIntegral_congr_fun (hC₀ (i+1)).1.measurableSet
      intro z hz
      have hwz : w z = v z := by simp [w, q, (hη i).2.2.2.2 z hz]
      have hvz : 0 ≤ v z := le_max_right _ _
      change ENNReal.ofReal (v z ^ r) = ‖w z‖ₑ ^ r
      rw [hwz, Real.enorm_eq_ofReal hvz, ENNReal.ofReal_rpow_of_nonneg hvz hr.le]
    _ ≤ ∫⁻ z in Q, ‖w z‖ₑ ^ r := lintegral_mono' (Measure.restrict_mono (hCQ (i+1)) le_rfl) le_rfl
    _ ≤ ENNReal.ofReal C₂ * (ENNReal.ofReal C₁ * X) ^ α * (ENNReal.ofReal C₁ * X) :=
      hbound.trans (mul_le_mul' (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hS hα)) hJ)
    _ = ENNReal.ofReal (C₂ * C₁ ^ (1 + α)) * X ^ (1 + α) := by
      have hsum : 0 ≤ 1 + α := add_nonneg zero_le_one hα
      calc
        _ = ENNReal.ofReal C₂ * (ENNReal.ofReal C₁ * X) ^ (1 + α) := by
          rw [ENNReal.rpow_add_of_nonneg _ _ zero_le_one hα, ENNReal.rpow_one]
          ac_rfl
        _ = _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hsum, ENNReal.ofReal_rpow_of_pos hC₁,
            ← mul_assoc, ← ENNReal.ofReal_mul hC₂.le]

/-- Divide the moment bound by the exact level gap and collect the geometric factors. -/
private theorem data_level_recurrence_of_gap (ε q α K B : ℝ) (hε : 0 < ε) (hα : 0 ≤ α)
    (hK : 0 ≤ K) (hB : 0 ≤ B) (i : ℕ) (X Y : ℝ≥0∞)
    (h : ENNReal.ofReal ((ε / 2 ^ (i + 2)) ^ q) * Y ≤
      ENNReal.ofReal K * (ENNReal.ofReal (B ^ i) * X) ^ α) :
    Y ≤ ENNReal.ofReal ((4 / ε) ^ q * K * ((2 : ℝ) ^ q * B ^ α) ^ i) * X ^ α := by
  let a := (4 / ε) ^ q
  let g := (2 : ℝ) ^ q
  have hpow (x : ℝ) (hx : 0 ≤ x) (t : ℝ) : (x ^ i) ^ t = (x ^ t) ^ i := by
    rw [← Real.rpow_natCast_mul hx, mul_comm (i : ℝ) t, Real.rpow_mul_natCast hx]
  have hreal : (4 / ε) * (2 : ℝ) ^ i * (ε / 2 ^ (i + 2)) = 1 := by
    rw [pow_add]
    norm_num
    field_simp
  have hcancel : ENNReal.ofReal (a * g ^ i) * ENNReal.ofReal ((ε / 2 ^ (i + 2)) ^ q) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ a * g ^ i)]
    dsimp only [a, g]
    rw [← hpow 2 (by norm_num) q, ← Real.mul_rpow (by positivity : 0 ≤ 4 / ε) (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity), hreal, Real.one_rpow, ENNReal.ofReal_one]
  calc
    Y = ENNReal.ofReal (a * g ^ i) * (ENNReal.ofReal ((ε / 2 ^ (i + 2)) ^ q) * Y) := by
      rw [← mul_assoc, hcancel, one_mul]
    _ ≤ ENNReal.ofReal (a * g ^ i) * (ENNReal.ofReal K * (ENNReal.ofReal (B ^ i) * X) ^ α) :=
      mul_le_mul' le_rfl h
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hα,
        ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hB _) hα, hpow B hB α]
      change _ = ENNReal.ofReal (a * K * (g * B ^ α) ^ i) * X ^ α
      rw [mul_pow, ENNReal.ofReal_mul (by positivity : 0 ≤ a * K),
        ENNReal.ofReal_mul (by positivity : 0 ≤ a), ENNReal.ofReal_mul (by positivity : 0 ≤ a),
        ENNReal.ofReal_mul (by positivity : 0 ≤ g ^ i)]
      ac_rfl

/-- Chebyshev's inequality at the initial signed level. -/
private theorem data_reaction_initial_level_measure {n : ℕ} (p : Exponent)
    {D : Set (Space n)} {hD : IsOpen D} (hDb : Bornology.IsBounded D) {b c : ℝ}
    (W : CorrectionSlab p hD b c) (G : Space n × ℝ → ℝ)
    (hG : Continuous G) (hGc : HasCompactSupport G)
    (E : Set (Space n × ℝ)) (hE : E ⊆ spaceTimeCylinder D b c)
    (s : ℝ) (hs : s = 1 ∨ s = -1) (k : ℝ) (hk : ∀ z ∈ E, s * G z ≤ k)
    (ε : ℝ) (hε : 0 < ε) :
    levelMeasure E (s • W.value) (interiorLevel k ε 0) ≤
      ENNReal.ofReal (4 / ε ^ (2 : ℕ) *
        ∫ z in (spaceTimeCylinder D b c), (W.value z - G z) ^ (2 : ℕ)) := by
  let Q := spaceTimeCylinder D b c
  let μ : Measure (Space n × ℝ) := volume.restrict Q
  let f := W.value - G
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hWm : MemLp W.value 2 μ := by
    change MemLp _ 2 (volume.restrict (spaceTimeCylinder D b c))
    rw [← data_cylinder_measure_eq]
    exact data_path_value_memLp hDb W.path W.value W.energy.value_memLp.aestronglyMeasurable W.value_eq
  have hGm : MemLp G 2 μ :=
    (hG.memLp_of_hasCompactSupport hGc).mono_measure Measure.restrict_le_self
  have hf : MemLp f 2 μ := hWm.sub hGm
  let S := {z | ENNReal.ofReal δ ≤ ‖f z‖ₑ}
  have hlevel : interiorLevel k ε 0 = k + δ := by
    norm_num [interiorLevel, δ]
    ring
  have hmeasure : levelMeasure E (s • W.value) (interiorLevel k ε 0) ≤ μ S := by
    have hQ : MeasurableSet Q := (hD.prod isOpen_Ioo).measurableSet
    rw [show μ S = volume (S ∩ Q) by exact Measure.restrict_apply' hQ]
    apply measure_mono
    rintro z ⟨hzE, hz⟩
    refine ⟨?_, hE hzE⟩
    change ENNReal.ofReal δ ≤ ‖f z‖ₑ
    rw [← ofReal_norm (f z)]
    apply ENNReal.ofReal_le_ofReal
    change interiorLevel k ε 0 < s * W.value z at hz
    rw [hlevel] at hz
    have hdiff : δ ≤ s * (W.value z - G z) := by
      rw [mul_sub]
      linarith only [hz, hk z hzE]
    change δ ≤ s * f z at hdiff
    rcases hs with rfl | rfl
    · exact (by simpa only [one_mul] using hdiff : δ ≤ f z).trans (le_abs_self _)
    · exact (by simpa only [neg_one_mul] using hdiff : δ ≤ -(f z)).trans (neg_le_abs _)
  have hcheb : ENNReal.ofReal (δ ^ (2 : ℕ)) * μ S ≤ eLpNorm f 2 μ ^ (2 : ℝ) := by
    have hb := mul_meas_ge_le_pow_eLpNorm' (p := 2) (f := f) μ (by norm_num) (by norm_num) (ENNReal.ofReal δ)
    have hδsq : ENNReal.ofReal (δ ^ (2 : ℕ)) = ENNReal.ofReal δ ^ (2 : ℝ) := by
      rw [← Real.rpow_two, ENNReal.ofReal_rpow_of_nonneg hδ.le (by norm_num)]
    rw [hδsq]
    simpa only [ENNReal.toReal_ofNat] using hb
  have hfactor : 4 / ε ^ (2 : ℕ) * δ ^ (2 : ℕ) = 1 := by
    dsimp only [δ]
    field_simp
    ring
  have hcancel : ENNReal.ofReal (4 / ε ^ (2 : ℕ)) * ENNReal.ofReal (δ ^ (2 : ℕ)) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), hfactor, ENNReal.ofReal_one]
  calc
    _ ≤ μ S := hmeasure
    _ = ENNReal.ofReal (4 / ε ^ (2 : ℕ)) * (ENNReal.ofReal (δ ^ (2 : ℕ)) * μ S) := by
      rw [← mul_assoc, hcancel, one_mul]
    _ ≤ ENNReal.ofReal (4 / ε ^ (2 : ℕ)) * eLpNorm f 2 μ ^ (2 : ℝ) :=
      mul_le_mul' le_rfl hcheb
    _ = _ := by
      rw [data_eLpNorm_two_pow hf, ← ENNReal.ofReal_mul (by positivity)]
      rfl

set_option linter.unusedVariables false in
/-- The uniform nonlinear recurrence with its squared-error initial bound. -/
theorem data_reaction_level_recurrence {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (D : Set (Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (b c : ℝ) (hbc : b < c) (G : (Space n × ℝ → ℝ))
    (hG : ContDiff ℝ (⊤ : ℕ∞) G ∧ HasCompactSupport G ∧ tsupport G ⊆ (spaceTimeCylinder D b c))
    (C : Set (Space n × ℝ)) (hC : IsOpen C) (hCc : IsCompact (closure C))
    (hsub : closure C ⊆ (spaceTimeCylinder D b c))
    (C₀ : ℕ → Set (Space n × ℝ))
    (hC₀ : ∀ j, IsOpen (C₀ j) ∧ closure (C₀ (j+1)) ⊆ C₀ j ∧ C₀ j ⊆ C)
    (η : ℕ → (Space n × ℝ → ℝ)) (hη : HasNestedCutoffs C₀ η)
    (L : ℝ) (hL : ∀ j z, ‖testSpatialGradient (η j) z‖ + |testTimeDerivative (η j) z| ≤ L * 2 ^ j)
    (s : ℝ) (hs : s = 1 ∨ s = -1) (k : ℝ) (hk : ∀ z ∈ C, s * G z ≤ k)
    (ε : ℝ) (hε : 0 < ε) (d : ℝ) (hd : max (n : ℝ) p.val < d) :
    ∃ K B₀ : ℝ, 0 < K ∧ 1 < B₀ ∧
      ∀ (parameter₀ : ℝ) (hparameter : 0 < parameter₀) (W : CorrectionSlab p hD b c)
        (hW : SolvesDataReaction hbc A G parameter₀ W),
        (∀ i : ℕ, (fun i : ℕ => levelMeasure (C₀ i) (s • W.value) (interiorLevel k ε i)) (i + 1)
          ≤ ENNReal.ofReal (K * B₀ ^ i) *
            ((fun i : ℕ => levelMeasure (C₀ i) (s • W.value) (interiorLevel k ε i)) i) ^ (1 + p.val / d))
        ∧ (fun i : ℕ => levelMeasure (C₀ i) (s • W.value) (interiorLevel k ε i)) 0 ≤
          ENNReal.ofReal (4 / ε ^ (2 : ℕ) * ∫ z in (spaceTimeCylinder D b c), (W.value z - G z) ^ (2 : ℕ)) := by
  obtain ⟨_, K₀, B, _, hK₀, hB, henergy⟩ := data_reaction_interior_level_energy hn p ν Λ A
    D hD hDb b c hbc G hG C hC hCc hsub C₀ hC₀ η hη L hL s hs k hk ε hε
  let B₁ := max ((2 : ℝ) ^ p.val) B
  have hB₁ : 1 < B₁ := hB.trans_le (le_max_right _ _)
  have hB₁pos : 0 < B₁ := zero_lt_one.trans hB₁
  obtain ⟨K, hK, hSob⟩ := data_reaction_level_sobolev hn p ν Λ A D hD hDb b c hbc G hG
    C hC hCc hsub C₀ hC₀ η hη L hL s hs k hk ε hε d hd B₁ hB₁ (le_max_left _ _) K₀ hK₀
  let q := p.val * (1 + 2 / d)
  let α := 1 + p.val / d
  have hdpos : 0 < d := p.pos.trans ((le_max_right _ _).trans_lt hd)
  have hp := p.pos
  have hq : 0 < q := by dsimp [q]; positivity
  have hα : 0 ≤ α := by dsimp [α]; positivity
  have hbase : 1 < (2 : ℝ) ^ q * B₁ ^ α :=
    one_lt_mul_of_lt_of_le (Real.one_lt_rpow (by norm_num) hq) (Real.one_le_rpow hB₁.le hα)
  refine ⟨(4 / ε) ^ q * K, (2 : ℝ) ^ q * B₁ ^ α, by positivity, hbase, ?_⟩
  intro parameter₀ hparameter W hW
  constructor
  · intro i
    have hscale (j : ℕ) : ENNReal.ofReal (K₀ * B ^ j) ≤ ENNReal.ofReal (K₀ * B₁ ^ j) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (zero_lt_one.trans hB).le (le_max_right _ _) _) hK₀.le)
    obtain ⟨hgap, hmoment⟩ := hSob parameter₀ hparameter W hW (fun j =>
      let hj := henergy parameter₀ hparameter W hW j
      hj.1.trans (hj.2.trans (mul_le_mul' (hscale j) le_rfl))) i
    exact data_level_recurrence_of_gap ε q α K B₁ hε hα hK.le hB₁pos.le i _ _ (hgap.trans hmoment)
  · exact data_reaction_initial_level_measure p hDb W G hG.1.continuous hG.2.1 (C₀ 0)
      ((hC₀ 0).2.2.trans (subset_closure.trans hsub)) s hs k (fun z hz => hk z ((hC₀ 0).2.2 hz)) ε hε

/-- Smooth superlevels give nested neighborhoods with dyadically controlled cutoffs. -/
private theorem data_bracketing_cutoffs {n : ℕ} {C K : Set (Space n × ℝ)}
    (hC : IsOpen C) (hK : IsCompact K) (hKC : K ⊆ C) :
    ∃ (C₀ : ℕ → Set (Space n × ℝ)) (η : ℕ → Space n × ℝ → ℝ) (L : ℝ),
      (∀ i, IsOpen (C₀ i) ∧ closure (C₀ (i + 1)) ⊆ C₀ i ∧ C₀ i ⊆ C) ∧
      (∀ i, K ⊆ C₀ i) ∧ HasNestedCutoffs C₀ η ∧
      ∀ i z, ‖testSpatialGradient (η i) z‖ + |testTimeDerivative (η i) z| ≤ L * 2 ^ i := by
  obtain ⟨χ, hχ, hχc, hχC, _, hχone⟩ :=
    Analysis.Internal.exists_smooth_compact_cutoff hK hC hKC
  let R (i : ℕ) : ℝ := 16 * 2 ^ i
  let a (i : ℕ) : ℝ := 1 / 2 - 4 / R i
  let m (i : ℕ) : ℝ := 1 / 2 - 3 / R i
  let C₀ (i : ℕ) := {z | a i < χ z}
  let F (i : ℕ) (t : ℝ) := Real.smoothTransition (R i * (t - 1 / 2) + 3)
  let η (i : ℕ) (z : Space n × ℝ) := F i (χ z)
  have hR (i : ℕ) : 0 < R i := by dsimp [R]; positivity
  have ha (i : ℕ) : 0 < a i := by
    have hpow : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
    have hscale : 16 ≤ R i := by dsimp [R]; linarith only [hpow]
    dsimp [a]
    have hdiv : 4 / R i ≤ 1 / 4 := (div_le_iff₀ (hR i)).2 (by linarith only [hscale])
    linarith only [hdiv]
  have hlt (i : ℕ) : a i < m i := by
    dsimp [a, m]
    exact sub_lt_sub_left (div_lt_div_of_pos_right (by norm_num) (hR i)) _
  have hnext (i : ℕ) : a (i + 1) = 1 / 2 - 2 / R i := by
    have hr : R (i + 1) = R i * 2 := by simp only [R, pow_succ, mul_assoc]
    simp only [a, hr]
    field_simp
    ring
  have hstep (i : ℕ) : m i < a (i + 1) := by
    rw [hnext]
    exact sub_lt_sub_left (div_lt_div_of_pos_right (by norm_num) (hR i)) _
  have hFC (i : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (F i) :=
    Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul (contDiff_id.sub contDiff_const)).add contDiff_const)
  have hC₀C (i : ℕ) : C₀ i ⊆ C := by
    intro z hz
    exact hχC (subset_tsupport χ (ne_of_gt ((ha i).trans hz)))
  have hηm (i : ℕ) : tsupport (η i) ⊆ {z | m i ≤ χ z} := by
    apply closure_minimal _ (isClosed_le continuous_const hχ.continuous)
    intro z hz
    by_contra h
    have hz' : χ z - 1 / 2 ≤ -(3 / R i) := by
      have ht : χ z < m i := lt_of_not_ge h
      dsimp [m] at ht
      linarith only [ht]
    have hmul := mul_le_mul_of_nonneg_left hz' (hR i).le
    rw [mul_neg, mul_div_cancel₀ _ (hR i).ne'] at hmul
    exact hz (Real.smoothTransition.zero_of_nonpos (by linarith only [hmul]))
  obtain ⟨M, hM, htransition⟩ := Analysis.exists_nonneg_bound_abs_deriv_smoothTransition
  have hχ₁ : ContDiff ℝ 1 χ := hχ.of_le (by simp)
  obtain ⟨B, hB⟩ := HasCompactSupport.exists_bound_of_continuous
    (Equation.Internal.LocalEnergy.Weak.Renormalized.hasCompactSupport_testSpatialGradient hχc)
    (Equation.Internal.LocalEnergy.Weak.Renormalized.continuous_testSpatialGradient_C1 hχ₁)
  have htimeCont : Continuous (testTimeDerivative χ) :=
    (hχ₁.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have htimeSupp : HasCompactSupport (testTimeDerivative χ) :=
    hχc.fderiv_apply ℝ (0, 1)
  obtain ⟨T, hT⟩ := HasCompactSupport.exists_bound_of_continuous htimeSupp htimeCont
  refine ⟨C₀, η, M * (B + T) * 16, ?_, ?_, ?_, ?_⟩
  · intro i
    refine ⟨isOpen_lt continuous_const hχ.continuous, ?_, hC₀C i⟩
    have hc : closure (C₀ (i + 1)) ⊆ {z | a (i + 1) ≤ χ z} :=
      closure_minimal (fun z hz => show a (i + 1) ≤ χ z from le_of_lt hz) (isClosed_le continuous_const hχ.continuous)
    exact fun z hz => ((hlt i).trans (hstep i)).trans_le (hc hz)
  · intro i z hz
    have hhalf : a i ≤ 1 / 2 := sub_le_self _ (div_nonneg (by norm_num) (hR i).le)
    change a i < χ z
    rw [hχone.self_of_nhdsSet z hz]
    exact hhalf.trans_lt (by norm_num)
  · intro i
    have hm : tsupport (η i) ⊆ C₀ i := fun z hz => (hlt i).trans_le (hηm i hz)
    have hcompact : HasCompactSupport (η i) := by
      apply hχc.of_isClosed_subset isClosed_closure
      intro z hz
      exact subset_tsupport χ (ne_of_gt ((ha i).trans (hm hz)))
    refine ⟨(hFC i).comp hχ, hcompact, hm, fun z => ⟨Real.smoothTransition.nonneg _,
      Real.smoothTransition.le_one _⟩, ?_⟩
    intro z hz
    have hz' : -(2 / R i) ≤ χ z - 1 / 2 := by
      change a (i + 1) < χ z at hz
      rw [hnext] at hz
      linarith only [hz]
    have hmul := mul_le_mul_of_nonneg_left hz' (hR i).le
    rw [mul_neg, mul_div_cancel₀ _ (hR i).ne'] at hmul
    exact Real.smoothTransition.one_of_one_le (by linarith only [hmul])
  · intro i z
    let r := R i * (χ z - 1 / 2) + 3
    let v := deriv Real.smoothTransition r * R i
    have hχd := ((hχ₁.differentiable (by norm_num)) z).hasFDerivAt
    have hinner : HasFDerivAt (fun y => R i * (χ y - 1 / 2) + 3)
        (R i • fderiv ℝ χ z) z :=
      ((hχd.sub_const _).const_smul (R i)).add_const _
    have hηd : fderiv ℝ (η i) z = v • fderiv ℝ χ z := by
      have hd : DifferentiableAt ℝ Real.smoothTransition r :=
        ((Real.smoothTransition.contDiff : ContDiff ℝ (⊤ : ℕ∞) _).differentiable (by simp)) r
      change fderiv ℝ (Real.smoothTransition ∘ fun y => R i * (χ y - 1 / 2) + 3) z =
        (deriv Real.smoothTransition r * R i) • fderiv ℝ χ z
      simpa only [smul_smul] using (hd.hasDerivAt.comp_hasFDerivAt z hinner).fderiv
    have hg : testSpatialGradient (η i) z = v • testSpatialGradient χ z := by
      apply PiLp.ext
      intro j
      simp only [testSpatialGradient, HilbertVec.ofVec, PiLp.smul_apply, hηd, smul_apply]
    have ht : testTimeDerivative (η i) z = v * testTimeDerivative χ z := by
      simp only [testTimeDerivative, hηd, smul_apply, smul_eq_mul]
    have hv : |v| ≤ M * R i := by
      rw [show |v| = |deriv Real.smoothTransition r| * R i by
        dsimp [v]; rw [abs_mul, abs_of_pos (hR i)]]
      exact mul_le_mul_of_nonneg_right (htransition r) (hR i).le
    rw [hg, ht, norm_smul, Real.norm_eq_abs, abs_mul v (testTimeDerivative χ z), ← mul_add]
    calc
      _ ≤ (M * R i) * (B + T) :=
        mul_le_mul hv (add_le_add (hB z) (by simpa only [Real.norm_eq_abs] using hT z))
          (by positivity) (mul_nonneg hM (hR i).le)
      _ = _ := by dsimp [R]; ring

/-- A fixed signed level above the datum bounds the solution once the reaction parameter is small. -/
private theorem data_reaction_signed_local_bound {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    (ν Λ : ℝ) (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (D : Set (Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (b c : ℝ) (hbc : b < c) (G : Space n × ℝ → ℝ)
    (hG : ContDiff ℝ (⊤ : ℕ∞) G ∧ HasCompactSupport G ∧ tsupport G ⊆ spaceTimeCylinder D b c)
    (C : Set (Space n × ℝ)) (hC : IsOpen C) (hCc : IsCompact (closure C))
    (hsub : closure C ⊆ spaceTimeCylinder D b c)
    (C' : Set (Space n × ℝ)) (hC' : IsOpen C')
    (C₀ : ℕ → Set (Space n × ℝ))
    (hC₀ : ∀ i, IsOpen (C₀ i) ∧ closure (C₀ (i + 1)) ⊆ C₀ i ∧ C₀ i ⊆ C)
    (hinner : ∀ i, C' ⊆ C₀ i)
    (η : ℕ → Space n × ℝ → ℝ) (hη : HasNestedCutoffs C₀ η)
    (L : ℝ) (hL : ∀ i z, ‖testSpatialGradient (η i) z‖ + |testTimeDerivative (η i) z| ≤ L * 2 ^ i)
    (s : ℝ) (hs : s = 1 ∨ s = -1) (k : ℝ) (hk : ∀ z ∈ C, s * G z ≤ k)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ (parameter₀ : ℝ) (_ : 0 < parameter₀) (W : CorrectionSlab p hD b c),
      SolvesDataReaction hbc A G parameter₀ W → parameter₀ < δ →
      ∀ᵐ z ∂volume.restrict C', s * W.value z ≤ k + ε := by
  let d := max (n : ℝ) p.val + 1
  let α := p.val / d
  have hd : max (n : ℝ) p.val < d := lt_add_one _
  have hdpos : 0 < d := p.pos.trans ((le_max_right _ _).trans_lt hd)
  have hα : 0 < α := div_pos p.pos hdpos
  obtain ⟨K, B, hK, hB, hrec⟩ := data_reaction_level_recurrence hn p ν Λ A D hD hDb b c hbc G
    hG C hC hCc hsub C₀ hC₀ η hη L hL s hs k hk ε hε d hd
  obtain ⟨σ, hσ, hfast⟩ := tendsto_zero_of_small_power_recurrence K B α hK hB hα
  obtain ⟨J, hJ, herror, _⟩ := data_reaction_l2_error hn p ν Λ A D hD hDb b c hbc G hG
  let M := (4 / ε ^ (2 : ℕ)) * J
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨min 1 (σ / M), lt_min zero_lt_one (div_pos hσ hM), ?_⟩
  intro parameter₀ hparameter W hW hsmall
  let Y (i : ℕ) := levelMeasure (C₀ i) (s • W.value) (interiorLevel k ε i)
  have hYfin (i : ℕ) : Y i ≠ ⊤ := by
    have hbound : Y i ≤ volume (closure C) :=
      measure_mono (fun _ hz => subset_closure ((hC₀ i).2.2 hz.1))
    exact (hbound.trans_lt hCc.measure_lt_top).ne
  obtain ⟨hstep, hseed⟩ := hrec parameter₀ hparameter W hW
  have herr := herror ⟨parameter₀, hparameter⟩ W hW
    (hsmall.le.trans (min_le_left _ _))
  have hseed' : (Y 0).toReal ≤ σ := calc
    _ ≤ (ENNReal.ofReal (M * parameter₀)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (hseed.trans (ENNReal.ofReal_le_ofReal (by
        dsimp only [M]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left herr (by positivity))))
    _ = M * parameter₀ := ENNReal.toReal_ofReal (mul_nonneg hM.le hparameter.le)
    _ ≤ σ := by
      rw [mul_comm]
      exact (le_div_iff₀ hM).mp (hsmall.le.trans (min_le_right _ _))
  have hlim : Tendsto (fun i => (Y i).toReal) atTop (𝓝 0) := by
    refine hfast _ (fun _ => ENNReal.toReal_nonneg) hseed' (fun i => ?_)
    have hfin : ENNReal.ofReal (K * B ^ i) * (Y i) ^ (1 + α) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by positivity) (hYfin i))
    have h := ENNReal.toReal_mono hfin (hstep i)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal
      (mul_nonneg hK.le (pow_nonneg (zero_lt_one.trans hB).le _)), ← ENNReal.toReal_rpow] at h
  let S := C' ∩ {z | k + ε < s * W.value z}
  have hSY (i : ℕ) : volume S ≤ Y i := by
    apply measure_mono
    intro z hz
    have hlevel : interiorLevel k ε i ≤ k + ε := by
      unfold interiorLevel
      exact sub_le_self _ (by positivity)
    exact ⟨hinner i hz.1, hlevel.trans_lt hz.2⟩
  have hzero : (volume S).toReal = 0 := by
    apply le_antisymm _ ENNReal.toReal_nonneg
    exact ge_of_tendsto hlim (Eventually.of_forall fun i => ENNReal.toReal_mono (hYfin i) (hSY i))
  have hSfin : volume S ≠ ⊤ := ((hSY 0).trans_lt (lt_top_iff_ne_top.mpr (hYfin 0))).ne
  have hSzero : volume S = 0 := ((ENNReal.toReal_eq_zero_iff _).1 hzero).resolve_right hSfin
  rw [ae_iff, Measure.restrict_apply' hC'.measurableSet]
  simpa only [not_le, inter_comm] using hSzero

set_option linter.unusedVariables false in
/-- Bracket the reaction solution on a compactly contained open set using the nearby datum. -/
theorem data_reaction_local_bracketing {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    (ν Λ : ℝ) (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (D : Set (Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (b c : ℝ) (hbc : b < c) (G : (Space n × ℝ → ℝ))
    (hG : ContDiff ℝ (⊤ : ℕ∞) G ∧ HasCompactSupport G ∧ tsupport G ⊆ (spaceTimeCylinder D b c))
    (C : Set (Space n × ℝ)) (hC : IsOpen C) (hCc : IsCompact (closure C))
    (hsub : closure C ⊆ (spaceTimeCylinder D b c))
    (C' : Set (Space n × ℝ)) (hC' : IsOpen C') (hne : C'.Nonempty) (hC'C : closure C' ⊆ C)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ (parameter₀ : ℝ) (hparameter : 0 < parameter₀) (W : CorrectionSlab p hD b c)
      (hW : SolvesDataReaction hbc A G parameter₀ W), parameter₀ < δ →
      (⨅ z : C, G z) - ε ≤ essInf W.value (volume.restrict C') ∧
        essInf W.value (volume.restrict C') ≤ essSup W.value (volume.restrict C') ∧
        essSup W.value (volume.restrict C') ≤ (⨆ z : C, G z) + ε := by
  have hK : IsCompact (closure C') :=
    hCc.of_isClosed_subset isClosed_closure (hC'C.trans subset_closure)
  obtain ⟨C₀, η, L, hC₀, hinner, hη, hL⟩ := data_bracketing_cutoffs hC hK hC'C
  have hGcompact : IsCompact (G '' closure C) := hCc.image hG.1.continuous
  have hGrange : range (fun z : C => G z) ⊆ G '' closure C := by
    rintro _ ⟨z, rfl⟩
    exact ⟨z, subset_closure z.property, rfl⟩
  let lo := ⨅ z : C, G z
  let hi := ⨆ z : C, G z
  have hlo (z : Space n × ℝ) (hz : z ∈ C) : (-1 : ℝ) * G z ≤ -lo := by
    rw [neg_one_mul, neg_le_neg_iff]
    exact ciInf_le (hGcompact.bddBelow.mono hGrange) ⟨z, hz⟩
  have hhi (z : Space n × ℝ) (hz : z ∈ C) : (1 : ℝ) * G z ≤ hi := by
    rw [one_mul]
    exact le_ciSup (hGcompact.bddAbove.mono hGrange) ⟨z, hz⟩
  have hbounds := data_reaction_signed_local_bound hn p ν Λ A D hD hDb b c hbc G hG
    C hC hCc hsub C' hC' C₀ hC₀ (fun i => subset_closure.trans (hinner i)) η hη L hL
  obtain ⟨δlo, hδlo, hlower⟩ := hbounds (-1) (Or.inr rfl) (-lo) hlo ε hε
  obtain ⟨δhi, hδhi, hupper⟩ := hbounds 1 (Or.inl rfl) hi hhi ε hε
  refine ⟨min δlo δhi, lt_min hδlo hδhi, ?_⟩
  intro parameter₀ hparameter W hW hsmall
  let μ : Measure (Space n × ℝ) := volume.restrict C'
  let : (ae μ).NeBot := ae_restrict_neBot.mpr (hC'.measure_ne_zero volume hne)
  have hmin : ∀ᵐ z ∂μ, lo - ε ≤ W.value z := by
    filter_upwards [hlower parameter₀ hparameter W hW (hsmall.trans_le (min_le_left _ _))]
      with z hz
    rw [neg_one_mul] at hz
    linarith only [hz]
  have hmax : ∀ᵐ z ∂μ, W.value z ≤ hi + ε := by
    simpa only [one_mul] using hupper parameter₀ hparameter W hW
      (hsmall.trans_le (min_le_right _ _))
  exact ⟨le_essInf_of_ae_le _ hmin (isCoboundedUnder_ge_of_eventually_le _ hmax),
    liminf_le_limsup ⟨_, hmax⟩ ⟨_, hmin⟩,
    essSup_le_of_ae_le _ hmax (isCoboundedUnder_le_of_eventually_le _ hmin)⟩

set_option linter.unusedVariables false in
/-- Local bracketing on a finite cover gives a common threshold on each interior compact set. -/
theorem data_reaction_essential_uniform {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    (ν Λ : ℝ) (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (D : Set (Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (b c : ℝ) (hbc : b < c) (G : (Space n × ℝ → ℝ))
    (hG : ContDiff ℝ (⊤ : ℕ∞) G ∧ HasCompactSupport G ∧ tsupport G ⊆ (spaceTimeCylinder D b c))
    (K : Set (Space n × ℝ)) (hK : IsCompact K) (hKD : K ⊆ (spaceTimeCylinder D b c))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ (parameter₀ : ℝ) (hparameter : 0 < parameter₀) (W : CorrectionSlab p hD b c)
      (hW : SolvesDataReaction hbc A G parameter₀ W), parameter₀ < δ →
      ∀ᵐ z ∂(volume.restrict K), |W.value z - G z| ≤ 2 * ε := by
  classical
  by_cases hKne : K.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty.mp hKne, Measure.restrict_empty]
    exact ⟨1, zero_lt_one, fun _ _ _ _ _ => by simp⟩
  let Q := spaceTimeCylinder D b c
  have hQ : IsOpen Q := hD.prod isOpen_Ioo
  have hroom (x : K) :
      ∃ r > 0, Metric.ball (x : Space n × ℝ) r ⊆
        Q ∩ G ⁻¹' Metric.ball (G x) (ε / 2) := by
    have hopen : IsOpen (Q ∩ G ⁻¹' Metric.ball (G x) (ε / 2)) :=
      hQ.inter (Metric.isOpen_ball.preimage hG.1.continuous)
    exact Metric.isOpen_iff.mp hopen x
      ⟨hKD x.property, Metric.mem_ball_self (half_pos hε)⟩
  choose r hr hroom using hroom
  let C (x : K) := Metric.ball (x : Space n × ℝ) (r x / 2)
  let U (x : K) := Metric.ball (x : Space n × ℝ) (r x / 4)
  have hxU (x : K) : (x : Space n × ℝ) ∈ U x :=
    Metric.mem_ball_self (div_pos (hr x) (by norm_num))
  have hUC (x : K) : closure (U x) ⊆ C x :=
    Metric.closure_ball_subset_closedBall.trans
      (Metric.closedBall_subset_ball (by linarith only [hr x]))
  have hCroom (x : K) : closure (C x) ⊆ Q ∩ G ⁻¹' Metric.ball (G x) (ε / 2) :=
    Metric.closure_ball_subset_closedBall.trans
      ((Metric.closedBall_subset_ball (by linarith only [hr x])).trans (hroom x))
  have hUQ (x : K) : U x ⊆ Q :=
    subset_closure.trans ((hUC x).trans (subset_closure.trans ((hCroom x).trans inter_subset_left)))
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U (fun _ => Metric.isOpen_ball)
    (fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, hxU ⟨z, hz⟩⟩)
  have htne : t.Nonempty := by
    obtain ⟨z, hz⟩ := hKne
    obtain ⟨x, hxt, _⟩ := mem_iUnion₂.mp (ht hz)
    exact ⟨x, hxt⟩
  have hlocal (x : K) :
      ∃ δ > 0, ∀ (parameter₀ : ℝ), 0 < parameter₀ → ∀ (W : CorrectionSlab p hD b c),
        SolvesDataReaction hbc A G parameter₀ W → parameter₀ < δ →
        ∀ᵐ z ∂volume.restrict (U x), |W.value z - G z| ≤ 2 * ε := by
    have hCc : IsCompact (closure (C x)) :=
      (isCompact_closedBall (x : Space n × ℝ) (r x / 2)).of_isClosed_subset
        isClosed_closure Metric.closure_ball_subset_closedBall
    have hdatum (z : C x) : -(ε / 2) ≤ G z - G x ∧ G z - G x ≤ ε / 2 := by
      have hz := (hCroom x (subset_closure z.property)).2
      change dist (G z) (G x) < ε / 2 at hz
      rw [Real.dist_eq] at hz
      exact abs_le.mp hz.le
    let : Nonempty (C x) := ⟨⟨x, hUC x (subset_closure (hxU x))⟩⟩
    have hlo : G x - ε / 2 ≤ ⨅ z : C x, G z :=
      le_ciInf fun z => by linarith only [(hdatum z).1]
    have hhi : (⨆ z : C x, G z) ≤ G x + ε / 2 :=
      ciSup_le fun z => by linarith only [(hdatum z).2]
    obtain ⟨δ, hδ, hbracket⟩ := data_reaction_local_bracketing hn p ν Λ A D hD hDb b c hbc G
      hG (C x) Metric.isOpen_ball hCc ((hCroom x).trans inter_subset_left)
      (U x) Metric.isOpen_ball ⟨x, hxU x⟩ (hUC x) ε hε
    refine ⟨δ, hδ, ?_⟩
    intro parameter₀ hparameter W hW hsmall
    obtain ⟨hlower, _, hupper⟩ := hbracket parameter₀ hparameter W hW hsmall
    let M := ⨆ z : Q, |G z|
    have hbounded : ∀ᵐ z ∂volume.restrict (U x), -M ≤ W.value z ∧ W.value z ≤ M :=
      ae_mono (Measure.restrict_mono (hUQ x) le_rfl)
        (data_reaction_constant_bounds hn p ν Λ A D hD hDb b c hbc G hG parameter₀ hparameter W hW)
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet,
      ae_essInf_le ⟨-M, hbounded.mono fun _ hz => hz.1⟩,
      ae_le_essSup ⟨M, hbounded.mono fun _ hz => hz.2⟩] with z hz hmin hmax
    have hgz := hdatum ⟨z, hUC x (subset_closure hz)⟩
    have hwlo := hlower.trans hmin
    have hwhi := hmax.trans hupper
    exact abs_le.mpr ⟨by linarith only [hlo, hwlo, hgz.2],
      by linarith only [hhi, hwhi, hgz.1]⟩
  choose δ hδ hbound using hlocal
  refine ⟨t.inf' htne δ, (Finset.lt_inf'_iff _).mpr (fun x _ => hδ x), ?_⟩
  intro parameter₀ hparameter W hW hsmall
  apply ae_mono (Measure.restrict_mono ht le_rfl)
  exact (ae_restrict_biUnion_finset_iff U t _).mpr fun x hx =>
    hbound x parameter₀ hparameter W hW (hsmall.trans_le (Finset.inf'_le δ hx))

set_option linter.unusedVariables false in
/-- Transfer the essential uniform bound to continuous representatives on the open neighborhood
in the proof of boundary data approximation. -/
theorem data_reaction_pointwise_uniform {n : ℕ} (D : Set (Space n)) (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (b c : ℝ) (hbc : b < c) (U : Set (Space n × ℝ))
    (hU : IsOpen U) (hUD : U ⊆ (spaceTimeCylinder D b c)) (K : Set (Space n × ℝ))
    (hK : K ⊆ U) (G : (Space n × ℝ → ℝ)) (hG : ContinuousOn G U)
    (u : {parameter : ℝ // 0 < parameter} → (Space n × ℝ → ℝ))
    (v : {parameter : ℝ // 0 < parameter} → (Space n × ℝ → ℝ))
    (hv : ∀ parameter, ContinuousOn (v parameter) U)
    (hvu : ∀ parameter, v parameter =ᵐ[volume.restrict U] u parameter)
    (hae : ∀ ε > 0, ∃ δ > 0, ∀ parameter : {parameter : ℝ // 0 < parameter},
      parameter.val < δ → ∀ᵐ z ∂volume.restrict U, |u parameter z - G z| ≤ ε) :
    TendstoUniformlyOn v G (comap Subtype.val (𝓝[>] (0 : ℝ))) K := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hbound⟩ := hae (ε / 2) (half_pos hε)
  have hevent : ∀ᶠ parameter : {parameter : ℝ // 0 < parameter}
      in comap Subtype.val (𝓝[>] (0 : ℝ)), parameter.val < δ :=
    tendsto_comap.eventually
      (show ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t < δ from nhdsWithin_le_nhds (Iio_mem_nhds hδ))
  filter_upwards [hevent] with parameter hparameter
  let error : Space n × ℝ → ℝ := fun z => |v parameter z - G z|
  have herror : ContinuousOn error U := ((hv parameter).sub hG).abs
  have hclip : error =ᵐ[volume.restrict U] fun z => min (error z) (ε / 2) := by
    filter_upwards [hvu parameter, hbound parameter hparameter] with z hz hle
    exact (min_eq_left (show error z ≤ ε / 2 by simpa only [error, hz] using hle)).symm
  have heq := Measure.eqOn_open_of_ae_eq hclip hU herror (herror.inf continuousOn_const)
  intro z hz
  have hle : error z ≤ ε / 2 := (heq (hK hz)).trans_le (min_le_right _ _)
  rw [dist_comm, Real.dist_eq]
  exact hle.trans_lt (half_lt_self hε)

/-- Choose a smooth boundary approximation and a continuous solution of its reaction equation. -/
theorem data_reaction_boundary_approximation {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    (D₀ : Set (Space n)) (b T : ℝ)
    (hD₀ : ∃ x : Space n, ∃ r : ℝ, 0 < r ∧ D₀ = {y | spatialLength (y-x) < r})
    (hT : 0 < T) (Θ : PerronDomain n)
    (hΘ : closure Θ.carrier ⊆ (spaceTimeCylinder D₀ b (b + T)))
    (ν Λ : ℝ) (A : StructureOperator n)
    (hA : IsLocalResolutivityStructure p ν Λ (spaceTimeCylinder D₀ b (b + T)) A)
    (f : C(frontier Θ.carrier, ℝ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ U : Set (Space n × ℝ), IsOpen U ∧ closure (spaceTimeCylinder D₀ b (b + T)) ⊆ U ∧
      ∃ G : (Space n × ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) G ∧ HasCompactSupport G ∧ tsupport G ⊆ U ∧
        ((⨆ z : frontier Θ.carrier, |G z - f z|) < ε / 2) ∧
        ∃ parameter₀ > (0 : ℝ), ∃ (F : (Space n × ℝ → ℝ)) (J : (Space n × ℝ → HilbertVec n)),
          ContinuousOn F U ∧ MemLp J p.q (volume.restrict (spaceTimeCylinder D₀ b (b + T))) ∧
          PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D₀ b (b + T)) F J
            (reactionSource G F parameter₀) ∧ (⨆ z : frontier Θ.carrier, |F z - f z|) < ε := by
  classical
  let Q := spaceTimeCylinder D₀ b (b + T)
  obtain ⟨D, s, t, hst, hDball, hQU, B, _, _, hB, hAB⟩ :=
    exists_approximation_outer_field hn p D₀ b T hD₀ hT ν Λ A hA
  let U := spaceTimeCylinder D s t
  let E := powerFluxExtension p Λ Q B
  let : IsResolutivityStructure p ν Λ E := hB
  let : IsPStructure p ν Λ E := IsResolutivityStructure.toIsPStructure
  have hD : IsOpen D := by
    obtain ⟨x, r, _, rfl⟩ := hDball
    exact PParabolic.Regularity.Internal.LocalEnergy.Power.isOpen_spatialLength_ball x r
  have hDb : Bornology.IsBounded D := by
    obtain ⟨x, r, _, rfl⟩ := hDball
    exact (PParabolic.Regularity.Internal.LocalEnergy.Power.isCompact_closure_spatialLength_ball
      x r).isBounded.subset subset_closure
  have hU : IsOpen U := hD.prod isOpen_Ioo
  have hQ : IsOpen Q := by
    obtain ⟨x, r, _, rfl⟩ := hD₀
    exact (PParabolic.Regularity.Internal.LocalEnergy.Power.isOpen_spatialLength_ball x r).prod
      isOpen_Ioo
  have hQc : IsCompact (closure Q) := by
    obtain ⟨x, r, _, rfl⟩ := hD₀
    dsimp only [Q, spaceTimeCylinder]
    rw [closure_prod_eq, closure_Ioo (lt_add_of_pos_right b hT).ne]
    exact (PParabolic.Regularity.Internal.LocalEnergy.Power.isCompact_closure_spatialLength_ball
      x r).prod isCompact_Icc
  have hsub : Q ⊆ U := subset_closure.trans hQU
  have hfront : frontier Θ.carrier ⊆ Q := frontier_subset_closure.trans hΘ
  have hquarter : 0 < ε / 4 := by positivity
  obtain ⟨g, G, _, hgf, hG, hclose⟩ :=
    exists_smooth_frontier_datum D₀ b T hD₀ hT D s t hst hDball hQU Θ hΘ f (ε / 4) hquarter
  have hGf (z : frontier Θ.carrier) : |G z - f z| ≤ ε / 4 := by
    rw [← hgf z]
    exact (hclose z (subset_closure (hfront z.property))).le
  have hGsup : (⨆ z : frontier Θ.carrier, |G z - f z|) < ε / 2 :=
    (Real.iSup_le hGf hquarter.le).trans_lt (by linarith only [hε])
  refine ⟨U, hU, hQU, G, hG.1, hG.2.1, hG.2.2, hGsup, ?_⟩
  let Parameter := {parameter : ℝ // 0 < parameter}
  have hsolve (parameter : Parameter) : ∃ W : CorrectionSlab p hD s t,
      SolvesDataReaction hst E G parameter.val W :=
    exists_data_reaction_solve hn p ν Λ E D hD hDb s t hst G hG parameter.val parameter.property
  choose W hW using hsolve
  have hμ := data_cylinder_measure_eq D s t
  have hbound (parameter : Parameter) :
      ∀ᵐ z ∂volume.restrict U, |(W parameter).value z| ≤ (⨆ y : U, |G y|) :=
    (data_reaction_constant_bounds hn p ν Λ E D hD hDb s t hst G hG
      parameter.val parameter.property (W parameter) (hW parameter)).mono fun _ hz => abs_le.mpr hz
  have hweak (parameter : Parameter) :
      PParabolic.Coefficient.IsWeakSolutionWith p E U (W parameter).value (W parameter).gradient
        (reactionSource G (W parameter).value parameter.val) :=
    data_reaction_bounded_source hn p ν Λ E D hD hDb s t hst G hG
      parameter.val parameter.property (W parameter) (hW parameter) (hbound parameter)
  have hrep (parameter : Parameter) : ∃ F : Space n × ℝ → ℝ,
      ContinuousOn F U ∧ F =ᵐ[volume.restrict U] (W parameter).value := by
    have hmeas : AEStronglyMeasurable (W parameter).value (volume.restrict U) :=
      hμ ▸ (W parameter).energy.value_memLp.aestronglyMeasurable
    have hosc := (data_reaction_local_essential_oscillation hn p ν Λ E D hD hDb s t hst G hG
      parameter.val parameter.property (W parameter) (hW parameter) (hweak parameter).1.source_memLp).1
    exact exists_data_reaction_continuous_representative D hD hDb s t hst
      (W parameter).value _ (hbound parameter) hmeas hosc
  choose F hF hFW using hrep
  have hae : ∀ a > (0 : ℝ), ∃ δ > 0, ∀ parameter : Parameter, parameter.val < δ →
      ∀ᵐ z ∂volume.restrict Q, |(W parameter).value z - G z| ≤ a := by
    intro a ha
    obtain ⟨δ, hδ, hδbound⟩ := data_reaction_essential_uniform hn p ν Λ E D hD hDb
      s t hst G hG (closure Q) hQc hQU (a / 2) (half_pos ha)
    refine ⟨δ, hδ, fun parameter hparameter => ?_⟩
    have h := ae_mono (Measure.restrict_mono (subset_closure (s := Q)) le_rfl)
      (hδbound parameter.val parameter.property (W parameter) (hW parameter) hparameter)
    rwa [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at h
  let parameterFilter := comap (Subtype.val : Parameter → ℝ) (𝓝[>] (0 : ℝ))
  have : NeBot parameterFilter := by
    apply NeBot.comap_of_range_mem (f := 𝓝[>] (0 : ℝ)) inferInstance
    exact mem_of_superset (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))
      fun x hx => ⟨(⟨x, hx⟩ : Parameter), rfl⟩
  have huniform : TendstoUniformlyOn F G parameterFilter (frontier Θ.carrier) :=
    data_reaction_pointwise_uniform D hD hDb s t hst Q hQ hsub _ hfront G
      hG.1.continuous.continuousOn (fun parameter => (W parameter).value) F
      (fun parameter => (hF parameter).mono hsub)
      (fun parameter => (hFW parameter).filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))) hae
  obtain ⟨parameter, hparameter⟩ := ((Metric.tendstoUniformlyOn_iff.mp huniform) (ε / 4) hquarter).exists
  have hJ : MemLp (W parameter).gradient p.q (volume.restrict U) := hμ ▸ (W parameter).energy.gradient_memLp
  refine ⟨parameter.val, parameter.property, F parameter, (W parameter).gradient, hF parameter,
    hJ.mono_measure (Measure.restrict_mono hsub le_rfl), ?_, ?_⟩
  · have hsource : reactionSource G (W parameter).value parameter.val =ᵐ[volume.restrict U]
        reactionSource G (F parameter) parameter.val :=
      (hFW parameter).symm.mono fun z hz => by simp only [reactionSource, hz]
    have henergy := Equation.LocalEnergy.Weak.raw_energy_congr_ae_open
      (hweak parameter).1.rawEnergy (hFW parameter).symm
    have hweakF : PParabolic.Coefficient.IsWeakSolutionWith p E U (F parameter) (W parameter).gradient
        (reactionSource G (F parameter) parameter.val) := by
      refine ⟨WeakData.of_rawEnergy (ν := ν) (Λ := Λ) hU henergy
        (MemLp.ae_eq hsource (hweak parameter).1.source_memLp), ?_⟩
      intro φ
      calc
        _ = ∫ z in U, weakIntegrand E (W parameter).value (W parameter).gradient φ z :=
          integral_congr_ae ((hFW parameter).mono fun z hz => by simp only [weakIntegrand, hz])
        _ = ∫ z in U, reactionSource G (W parameter).value parameter.val z * φ.val z := (hweak parameter).2 φ
        _ = _ := integral_congr_ae (hsource.mono fun z hz => congrArg (· * φ.val z) hz)
    have hEA : FieldsAgree Q E A := Filter.Eventually.mono hAB fun _ hz ξ => (hz ξ).symm
    exact (hweakF.restrict hQ hsub).congr_field hEA
  · refine (Real.iSup_le (a := ε / 2) ?_ (half_pos hε).le).trans_lt (half_lt_self hε)
    intro z
    have hz := hparameter z z.property
    rw [dist_comm, Real.dist_eq] at hz
    exact (abs_sub_le (F parameter z) (G z) (f z)).trans (by linarith only [hz, hGf z])

/-- Approximate continuous frontier data by continuous weak solutions with bounded source. -/
theorem exists_coefficient_bounded_source_boundary_approximation {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    (D₀ : Set (Space n)) (b T : ℝ)
    (hD₀ : ∃ x : Space n, ∃ r : ℝ, 0 < r ∧ D₀ = {y | spatialLength (y-x) < r})
    (hT : 0 < T) (Θ : PerronDomain n)
    (hΘ : closure Θ.carrier ⊆ (spaceTimeCylinder D₀ b (b + T)))
    (ν Λ : ℝ) (A : StructureOperator n)
    (hA : IsLocalResolutivityStructure p ν Λ (spaceTimeCylinder D₀ b (b + T)) A)
    (f : C(frontier Θ.carrier, ℝ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ (U : Set (Space n × ℝ)) (F : (Space n × ℝ → ℝ)) (J : (Space n × ℝ → HilbertVec n))
      (q : (Space n × ℝ → ℝ)), IsOpen U ∧ closure (spaceTimeCylinder D₀ b (b + T)) ⊆ U ∧
      ContinuousOn F U ∧ MemLp J p.q (volume.restrict (spaceTimeCylinder D₀ b (b + T))) ∧
      PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D₀ b (b + T)) F J q ∧
      (⨆ z : frontier Θ.carrier, |F z - f z|) < ε := by
  obtain ⟨U, hU, hQU, G, _, _, _, _, parameter₀, _, F, J, hF, hJ, hweak, happrox⟩ :=
    data_reaction_boundary_approximation hn p D₀ b T hD₀ hT Θ hΘ ν Λ A hA f ε hε
  exact ⟨U, F, J, reactionSource G F parameter₀, hU, hQU, hF, hJ, hweak, happrox⟩

/-- Choose bounded-source data on the fixed reference cylinder of the resolutivity proof. -/
theorem exists_resolutivity_bounded_source_data {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (D₀ : Set (Space n)) (b T : ℝ) (hD₀ : ∃ r : ℝ, 0 < r ∧ D₀ = euclideanBall r)
    (hT : 0 < T) (Θ : PerronDomain n)
    (hΘ : closure Θ.carrier ⊆ (spaceTimeCylinder D₀ b (b + T)))
    (f : C(frontier Θ.carrier, ℝ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ (F : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) (S : Space n × ℝ → ℝ),
      (∃ V : Set (Space n × ℝ), IsOpen V ∧ closure (spaceTimeCylinder D₀ b (b + T)) ⊆ V ∧
        ContinuousOn F V) ∧
      MemLp G p.q (volume.restrict (spaceTimeCylinder D₀ b (b + T))) ∧
      PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D₀ b (b + T)) F G S ∧
      ∀ ζ : frontier Θ.carrier, |F ζ.val - f ζ| < ε := by
  have hA := (inferInstance : IsResolutivityStructure p ν Λ A)
  have hlocal : IsLocalResolutivityStructure p ν Λ (spaceTimeCylinder D₀ b (b + T)) A := by
    refine ⟨hA.ν_pos, hA.Λ_pos, fun ξ => (hA.measurable ξ).aemeasurable,
      ae_restrict_of_ae hA.continuous, ae_restrict_of_ae hA.coercive,
      ae_restrict_of_ae hA.growth, ae_restrict_of_ae hA.strictMono, ae_restrict_of_ae hA.odd, ?_⟩
    intro δ hδ
    obtain ⟨C, hC⟩ := hA.uniformContinuous δ hδ
    exact ⟨C, ae_restrict_of_ae hC⟩
  have hball : ∃ x : Space n, ∃ r : ℝ, 0 < r ∧ D₀ = {y | spatialLength (y-x) < r} := by
    obtain ⟨r, hr, hDr⟩ := hD₀
    exact ⟨0, r, hr, by simpa only [euclideanBall, sub_zero] using hDr⟩
  obtain ⟨V, F, G, S, hV, hQV, hF, hG, hweak, hsup⟩ :=
    exists_coefficient_bounded_source_boundary_approximation hn p D₀ b T hball hT Θ hΘ
      ν Λ A hlocal f ε hε
  refine ⟨F, G, S, ⟨V, hV, hQV, hF⟩, hG, hweak, ?_⟩
  have hfront : IsCompact (frontier Θ.carrier) :=
    Θ.isBounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  let : CompactSpace (frontier Θ.carrier) := isCompact_iff_compactSpace.mp hfront
  have hFV : Continuous (fun ζ : frontier Θ.carrier => F ζ.val) :=
    hF.comp_continuous continuous_subtype_val
      (fun ζ => hQV (subset_closure (hΘ (frontier_subset_closure ζ.property))))
  have herror : Continuous (fun ζ : frontier Θ.carrier => |F ζ.val - f ζ|) :=
    (hFV.sub f.continuous).abs
  intro ζ
  exact (le_ciSup (isCompact_range herror).bddAbove ζ).trans_lt hsup

end PParabolic.Coefficient.Internal

end
