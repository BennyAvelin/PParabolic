/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.API.IntrinsicWienerMeasure
public import PParabolic.Wiener.Reception.ExistsReceptionSaturationFiniteCumulative.SelectedFrame

import PParabolic.Boundary.Necessity.PotentialSingularConstruction
import PParabolic.Boundary.Necessity.SingularAmbientPenalties
import PParabolic.Boundary.Necessity.UpperMainCompactComparison
import PParabolic.Boundary.Necessity.SingularTailBudgetIterationPotential
import PParabolic.Obstacle.Penalty.Necessity.ContinuousPenaltyRepresentativeUniqueness
import PParabolic.Boundary.Necessity.PotentialDomainOrder
import PParabolic.Boundary.Necessity.PotentialSingularBudget
import PParabolic.Boundary.Necessity.PotentialSingularIteration

/-! Singular ball exposure glue for finite cumulative reception saturation. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace PParabolic.Internal.TierC.ExistsReceptionSaturationFiniteCumulative
open Set MeasureTheory Filter Wiener Wiener.Evolution Wiener.Evolution.Penalty Wiener.Comparison
  Wiener.Capacity Wiener.Sufficiency Wiener.LocalEnergy.Weak
open scoped Topology ENNReal NNReal BigOperators

private theorem potential_singular_fixed_family_penalty_limit {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpc : 2 * (n : ℝ) / ((n : ℝ)+1) < p.val) (hp2 : p.val < 2)
    (R b c a : ℝ) (hR : 0 < R) (hbc : b < c) (ha : 0 < a)
    (M : ℕ) (ψi : ℕ → PParabolic.Space n × ℝ → ℝ)
    (O L E : ℕ → Set (PParabolic.Space n × ℝ))
    (hψdata : ∀ i, i ≤ M → ContDiff ℝ (⊤ : ℕ∞) (ψi i) ∧
      HasCompactSupport (ψi i) ∧ tsupport (ψi i) ⊆ O i ∪ L i ∧
      (∀ z, 0 ≤ ψi i z ∧ ψi i z ≤ a) ∧
      (∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧ E i ⊆ V ∧ ∀ z ∈ V, ψi i z = a))
    (href : ∀ i, i ≤ M → O i ∪ L i ⊆
      PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    :
    let I := Finset.range (M+1)
    let hI : I.Nonempty := ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ M)⟩
    let ψ := I.sup' hI ψi
    ∃ hpE : 2 * (n : ℝ) / ((n : ℝ)+2) < p.val,
    ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R b,
    ∃ u : ℕ → PParabolic.Space n × ℝ → ℝ, ∃ f U : PParabolic.Space n × ℝ → ℝ,
      (∀ j T (hT : b < T), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) hpE hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j T hT)) ∧
      (∀ j T (hT : b < T) (w : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T),
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
          hpE hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) w → w = paths j T hT) ∧
      (∀ j, ContinuousOn (u j) (PParabolic.Analysis.Comparison.continuationCylinder R b)) ∧
      (∀ j T (hT : b < T), ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] (paths j T hT).interior t) ∧
      (∀ j z, z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b → 0 ≤ u j z ∧ u j z ≤ a) ∧
      (∀ z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b, Monotone (fun j => u j z)) ∧
      (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b →
        TendstoUniformlyOn (fun j z => u j z) f atTop K) ∧
      (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1) →
        TendstoUniformlyOn (fun j z => u j z)
          (fun z => (PParabolic.balayage p R b ψ z).toReal) atTop K) ∧
      (∀ z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b, ∀ j, u j z ≤ U z) ∧
      (∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1),
        Tendsto (fun j => u j z) atTop (𝓝 ((PParabolic.balayage p R b ψ z).toReal))) ∧
      (∀ z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b, f z = U z ∧ 0 ≤ U z ∧ U z ≤ a ∧ ψ z ≤ U z) ∧
      (∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1),
        PParabolic.balayage p R b ψ z = (U z : EReal)) ∧
      (∀ z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b, PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Analysis.Comparison.continuationCylinder R b) ψ z = (U z : EReal)) ∧
      (∀ i, i ≤ M → ∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧ E i ⊆ V ∧
        ∀ z ∈ V ∩ PParabolic.Analysis.Comparison.continuationCylinder R b, U z = a) ∧
      ∀ (D : PParabolic.CapacityDatum n), D.radius = R → D.bottom = b →
        D.height = a → D.compactSet = ⋃ i ∈ I, E i →
        ∀ z : PParabolic.Capacity.continuation D,
          (PParabolic.Capacity.reducedContinuation p D z).toReal ≤ U z.val := by
  classical
  let I : Finset ℕ := Finset.range (M+1)
  have hI : I.Nonempty := ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ M)⟩
  have hψ' : ∀ i ∈ I, ContDiff ℝ (⊤ : ℕ∞) (ψi i) ∧
      HasCompactSupport (ψi i) ∧ tsupport (ψi i) ⊆ O i ∪ L i ∧
      ∀ z, 0 ≤ ψi i z ∧ ψi i z ≤ a := by
    intro i hi
    have him : i ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact ⟨(hψdata i him).1,(hψdata i him).2.1,(hψdata i him).2.2.1,(hψdata i him).2.2.2.1⟩
  have href' : ∀ i ∈ I, O i ∪ L i ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c := by
    intro i hi
    exact href i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  obtain ⟨_hc,_hcompact,_hsupp,_hbound,hpE,paths,u,f,U,_G,_H,_μ,_ν,_B,_C,hall,_hmore⟩ :=
    PParabolic.Capacity.Internal.Necessity.necessity_finite_max_potentials_use_source hn p (Or.inl ⟨hpc,hp2⟩) R hR b c a hbc ha.le I hI ψi O L hψ' href'
  obtain ⟨P,hP,hUP,_henergy⟩ := _hmore
  rcases hP with ⟨_,_,_,_,_,_,_,_,_,_,hPred,_⟩
  rcases hall with ⟨hsol,huniq,hcont,hrep,hbounded,hmono,_hf,hconv,_hUcont,hU,hbal,_rest⟩
  refine ⟨hpE,paths,u,f,U,hsol,huniq,hcont,?_,hbounded,hmono,hconv,?_,?_,?_,?_,hbal,?_,?_,?_⟩
  · intro j T hT
    exact (hrep j T hT).2
  · intro K hK hKQ
    have hKΩ : K ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b := by
      intro z hz
      exact ⟨(hKQ hz).1,(hKQ hz).2.1⟩
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp (hconv K hK hKΩ)) ε hε] with j hj
    intro z hz
    have hfU := (hU z (hKΩ hz)).1
    have hbalU := hbal z (hKQ hz)
    have heq : (PParabolic.balayage p R b (I.sup' hI ψi) z).toReal = f z := by
      rw [hbalU,EReal.toReal_coe,← hfU]
    change dist (PParabolic.balayage p R b (I.sup' hI ψi) z).toReal (u j z) < ε
    rw [heq]
    exact hj z hz
  · intro z hz j
    have hb : BddAbove (Set.range (fun k => u k z)) := by
      refine ⟨a,?_⟩
      rintro x ⟨k,rfl⟩
      exact (hbounded k z hz).2
    have hs : u j z ≤ sSup (Set.range (fun k => u k z)) := le_csSup hb ⟨j,rfl⟩
    have hfz := congrFun _hf z
    change f z = sSup (Set.range (fun k => u k z)) at hfz
    rw [← hfz, (hU z hz).1] at hs
    exact hs
  · intro z hz
    have hk : ({z} : Set (PParabolic.Space n × ℝ)) ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1) := by
      simpa only [singleton_subset_iff] using hz
    have hunif : TendstoUniformlyOn (fun j y => u j y)
        (fun y => (PParabolic.balayage p R b (I.sup' hI ψi) y).toReal) atTop {z} := by
      have hΩ : ({z} : Set (PParabolic.Space n × ℝ)) ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b := by
        intro y hy
        have hy' := hk hy
        exact ⟨hy'.1,hy'.2.1⟩
      have hbase := hconv {z} isCompact_singleton hΩ
      apply Metric.tendstoUniformlyOn_iff.mpr
      intro ε hε
      filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hbase) ε hε] with j hj
      intro y hy
      have hyΩ := hΩ hy
      have hyQ := hk hy
      have heq : (PParabolic.balayage p R b (I.sup' hI ψi) y).toReal = f y := by
        rw [hbal y hyQ,EReal.toReal_coe,← (hU y hyΩ).1]
      change dist (PParabolic.balayage p R b (I.sup' hI ψi) y).toReal (u j y) < ε
      rw [heq]
      exact hj y hy
    exact hunif.tendsto_at (mem_singleton z)
  · intro z hz
    exact ⟨(hU z hz).1,(hU z hz).2.1,(hU z hz).2.2.1,(hU z hz).2.2.2.1⟩
  · intro z hz
    rw [hUP z hz]
    exact (hPred z hz).1
  · intro i hi
    obtain ⟨V,hV,hEV,hplateau⟩ := (hψdata i hi).2.2.2.2
    refine ⟨V,hV,hEV,?_⟩
    intro z hz
    have hzΩ := hz.2
    have hiI : i ∈ I := Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hi)
    have hmax : ψi i z ≤ (I.sup' hI ψi) z := (Finset.le_sup' ψi hiI) z
    rw [hplateau z hz.1] at hmax
    exact le_antisymm (hU z hzΩ).2.2.1 (hmax.trans (hU z hzΩ).2.2.2.1)
  · intro D hDr hDb hDa hDE z
    have hψnonneg : ∀ y ∈ PParabolic.Capacity.continuation D, 0 ≤ (I.sup' hI ψi) y := by
      intro y _hy
      exact (_hbound y).1
    have hψK : ∀ y ∈ D.compactSet, D.height ≤ (I.sup' hI ψi) y := by
      intro y hy
      rw [hDE] at hy
      simp only [mem_iUnion] at hy
      obtain ⟨i,hi,hy⟩ := hy
      have him : i ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      obtain ⟨V,_hV,hEV,hplateau⟩ := (hψdata i him).2.2.2.2
      have hh := (Finset.le_sup' ψi hi) y
      rw [hplateau y (hEV hy)] at hh
      simpa only [hDa] using hh
    have hzΩ : z.val ∈ PParabolic.Analysis.Comparison.continuationCylinder R b := by
      have hz := z.property
      change z.val ∈ PParabolic.Analysis.Comparison.continuationCylinder D.radius D.bottom at hz
      simpa only [hDr, hDb] using hz
    have hred := (hPred z.val hzΩ).1
    rw [← hUP z.val hzΩ] at hred
    have hh := PParabolic.Boundary.Internal.Necessity.compact_reduction_le_obstacle_potential p D (I.sup' hI ψi)
      hψnonneg hψK z (U z.val) (by
        change PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Analysis.Comparison.continuationCylinder D.radius D.bottom) (I.sup' hI ψi) z.val = (U z.val : EReal)
        simpa only [hDr,hDb] using hred)
    exact hh

private theorem potential_singular_source_union_reindex {α : Type*} (E : ℕ → Set α)
    (N m : ℕ) (hNm : N ≤ m) :
    (⋃ i ∈ Finset.range (m-N+1), E (N+i)) = ⋃ j ∈ Finset.Icc N m, E j := by
  ext z
  simp only [mem_iUnion, Finset.mem_range, Finset.mem_Icc]
  constructor
  · rintro ⟨i,hi,hz⟩
    exact ⟨N+i,⟨by omega,by omega⟩,hz⟩
  · rintro ⟨j,hj,hz⟩
    refine ⟨j-N,by omega,?_⟩
    simpa only [Nat.add_sub_of_le hj.1] using hz

private theorem potential_raw_forced_congr_ae {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (b c : ℝ) (u v f g : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (huv : u =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c] v)
    (hfg : f =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c] g)
    (h : PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p D b c u f G) :
    PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p D b c v g G := by
  intro φ
  have hleft : (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c) =
      ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ.val z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c := by
    apply integral_congr_ae
    filter_upwards [huv] with z hz
    simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,hz]
  have hright : (∫ z, f z * φ.val z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c) =
      ∫ z, g z * φ.val z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c := by
    apply integral_congr_ae
    filter_upwards [hfg] with z hz
    rw [hz]
  exact hleft.symm.trans ((h φ).trans hright)

private theorem potential_cylinder_eq_ae {n : ℕ} (D : Set (PParabolic.Space n)) (hD : IsOpen D)
    (b c : ℝ) (u v : PParabolic.Space n × ℝ → ℝ)
    (h : EqOn u v (PParabolic.spaceTimeCylinder D b c)) :
    u =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c] v := by
  rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (hD.measurableSet.prod measurableSet_Ioo)] with z hz
  exact h hz

/-- Source-data construction of the fixed finite obstacle family together with
its actual penalty limit for all references satisfying the chosen thresholds. -/
private theorem potential_singular_source_family_limit {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpc : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hp2 : p.val < 2)
    (Lrec Cstar : ℝ)
    (hLrec : Lrec = Classical.choose
      (PParabolic.exists_capacitaryReception n hn p (Or.inl ⟨hpc,hp2⟩)))
    (hCstar : Cstar = Classical.choose (Classical.choose_spec
      (PParabolic.exists_capacitaryReception n hn p (Or.inl ⟨hpc,hp2⟩)))) :
    let hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val := Or.inl ⟨hpc,hp2⟩
    let K := 2/(PParabolic.Capacity.Necessity.regularizationAlpha p.val*PParabolic.Capacity.Necessity.regularizationGamma p.val)
    ∃ ε C0 : ℝ, 0 < ε ∧ 0 < C0 ∧ ∀ (T : PParabolic.IntrinsicData n p), T.scale = Lrec → T.threshold = Cstar →
    ∀ (a R0 : ℝ) (ha : 0 < a), 0 < R0 → ∀ (N m : ℕ), 1 ≤ N → N ≤ m →
    ∀ ξ : ℝ, 0 < ξ → (∑ j ∈ Finset.Icc N m, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j) + ξ < ε*a →
    ∃ (d : ℕ → ℝ) (O L : ℕ → Set (PParabolic.Space n × ℝ)) (R : ℝ) (ψ : ℕ → PParabolic.Space n × ℝ → ℝ),
      (∀ i, 0 ≤ d i) ∧ (∀ i, m-N < i → d i = 0) ∧
      (∀ i, i ≤ m-N → PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha (N+i) < d i) ∧
      Summable d ∧ (∃ i, 0 < d i) ∧
      (∑' i, d i) ≤ (∑ j ∈ Finset.Icc N m, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j)+ξ ∧
      (∑' i, d i) < ε*a ∧
      (∀ i, i ≤ m-N → tsupport (ψ i) ⊆ O i ∪ L i) ∧ R0 < R ∧
        (∀ i, i ≤ m-N →
          let j := N+i
          let ρ := PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius ((N:ℤ)-1) p.val K d i
          let E := T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
            Set.Icc (-4*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ)) (-2*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ)))
          IsCompact (O i) ∧ IsCompact (L i) ∧
          PParabolic.Capacity.Internal.Necessity.innerCore E ρ ⊆ interior (O i) ∧ PParabolic.Capacity.Internal.Necessity.outerRemainder E ρ ⊆ interior (L i) ∧
          E ⊆ interior (O i) ∪ interior (L i) ∧
          L i ⊆ {z | 3*ρ/4 < PParabolic.spatialLength z.1 ∧
            z.2 ∈ Set.Icc (-9*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ)/2) (-3*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ)/2)} ∧
          (PParabolic.Capacity.Internal.Necessity.outerRemainder E ρ = ∅ → L i = ∅) ∧
          O i ⊆ PParabolic.euclideanBall (2*ρ) ×ˢ Ioo (-9*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ)/2) (-3*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ)/2) ∧
          ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧
          (∀ z, 0 ≤ ψ i z ∧ ψ i z ≤ a) ∧
          (∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧ E ⊆ V ∧ ∀ z ∈ V, ψ i z = a) ∧
          tsupport (ψ i) ⊆ O i ∪ L i ∧
          tsupport (ψ i) ⊆ PParabolic.euclideanBall R ×ˢ (univ : Set ℝ) ∧
          let q := PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ ((N:ℤ)-1) p.val K d i
          ∃ (hq : 0 < q) (hOc : IsCompact (O i))
            (hOQ : O i ⊆ PParabolic.Capacity.cylinder (PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j q hq)),
            let dO : PParabolic.CapacityDatum n := { PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j q hq with
              compactSet := O i, isCompact := hOc, subset := hOQ }
            (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp dO) (Subtype.val ⁻¹' O i) < ⊤ ∧
            ((PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp dO) (Subtype.val ⁻¹' O i)).toReal ≤
              2*T.threshold*q*ρ^n ) ∧
      let E : ℕ → Set (PParabolic.Space n × ℝ) := fun i => T.thetaᶜ ∩
        ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
          Set.Icc (-4*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)) (-2*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)))
      ∃ Rmin bmax c : ℝ, 0 < Rmin ∧ bmax < 0 ∧ 0 < c ∧
      ∀ R b : ℝ, Rmin ≤ R → b ≤ bmax →
        let base : ℤ := (N:ℤ)-1
        let ρ : ℕ → ℝ := fun i => PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K d i
        let r : ℕ → ℝ := fun i => PParabolic.Capacity.Necessity.intrinsicRadius p.val
          (PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d i) (base+i)
        b < -10*PParabolic.Capacity.Necessity.dyadicTime (N:ℤ) ∧ b < c ∧
        T.theta ⊆ PParabolic.euclideanBall R ×ˢ Ioi b ∧
        (∀ i, i ≤ m-N → O i ∪ L i ⊆ PParabolic.euclideanBall R ×ˢ Ioo b c) ∧
        (∀ i, i ≤ m-N → tsupport (ψ i) ⊆ PParabolic.euclideanBall R ×ˢ Ioo b c) ∧
        (∀ i, i ≤ m-N → closure (PParabolic.euclideanBall (n := n) (64*ρ i)) ×ˢ
          Ioo (-5*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)) (PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)) ⊆
            PParabolic.euclideanBall R ×ˢ Ioo b c) ∧
        (∀ k : ℕ, closure (PParabolic.euclideanBall (n := n) (r k)) ×ˢ
          Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime (base+k)) (-2*PParabolic.Capacity.Necessity.dyadicTime (base+k)) ⊆
            PParabolic.euclideanBall R ×ˢ Ioo b c) ∧
        ∀ c' : ℝ, 0 < c' →
          (∀ i, i ≤ m-N → tsupport (ψ i) ⊆ PParabolic.euclideanBall R ×ˢ Ioo b c') →
        let t := m-N
        let I := Finset.range (t+1)
        let hI : I.Nonempty := ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
        let ψmax := I.sup' hI ψ
        let θ : ℝ := (2:ℝ)^((-1:ℝ)/(2*p.val))
        let hθ0 : 0 < θ := Real.rpow_pos_of_pos (by norm_num) _
        let hθ1 : θ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
          (div_neg_of_neg_of_pos (by norm_num) (mul_pos (by norm_num) p.pos))
        let Cθ := Classical.choose (PParabolic.Boundary.Internal.Legacy.Necessity.exists_one_step_excess_estimate_with_penalized_applications n hn p hpc hp2 θ hθ0 hθ1)
        let C := Cθ*(C0^(p.val/(p.val+(n:ℝ)*(p.val-2)))+(2:ℝ)^(1/(2-p.val)))
        ∃ hpE : 2*(n:ℝ)/((n:ℝ)+2) < p.val,
        ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R b,
        ∃ u : ℕ → PParabolic.Space n × ℝ → ℝ, ∃ U : PParabolic.Space n × ℝ → ℝ,
          (∀ j t (ht : b < t), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
            (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) hpE ht 0
            (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψmax) (paths j t ht)) ∧
          (∀ j t (ht : b < t) (w : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b t),
            PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
              hpE ht 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψmax) w → w = paths j t ht) ∧
          (∀ j, ContinuousOn (u j) (PParabolic.Analysis.Comparison.continuationCylinder R b)) ∧
          (∀ j t (ht : b < t), ∀ᵐ s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b t,
            (fun x => u j (x,s.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
              (paths j t ht).interior s) ∧
          (∀ j z, z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b → 0 ≤ u j z ∧ u j z ≤ a) ∧
          (∃ (P : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R b)
              (v : ℕ → PParabolic.Space n × ℝ → ℝ) (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
            (∀ j, EqOn (v j) (u j) (PParabolic.Analysis.Comparison.continuationCylinder R b)) ∧
            (∀ j S (hS : b < S), P j S hS = paths j S hS) ∧
            (∀ j, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
              (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1)) (v j) (G j)) ∧
            (∀ j k : ℕ, let i : ℤ := (N:ℤ)-1+k
              let rr := PParabolic.Capacity.Necessity.intrinsicRadius p.val (PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d k) i
              let s := PParabolic.Boundary.Necessity.iterationTime (i-1)
              let t := s+2*PParabolic.Capacity.Necessity.dyadicTime i
              PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall rr) s t (v j) (G j) ∧
              PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p (PParabolic.euclideanBall rr) s t (v j)
                (fun z => ((j+1:ℕ):ℝ)*max (ψmax z-v j z) 0) (G j)) ∧
            (∃ t0 : ℝ, b ≤ t0 ∧ t0 < 0 ∧ ∀ j,
              PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p (PParabolic.euclideanBall R) t0 (c+1) (v j) (fun _ => 0) (G j)) ∧
            (∀ j S (hS : b < S) (ht0 : b ≤ PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2))
              (h0 : PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2) ≤ S),
              (P j S hS) ⟨PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2),⟨ht0,h0⟩⟩ = 0)) ∧
          (∃ G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
            (∀ j k : ℕ, let i : ℤ := (N:ℤ)-1+k
              let rr := PParabolic.Capacity.Necessity.intrinsicRadius p.val (PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d k) i
              let s := PParabolic.Boundary.Necessity.iterationTime (i-1)
              let τ := s+2*PParabolic.Capacity.Necessity.dyadicTime i
              PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall rr) s τ (u j) (G j) ∧
              PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p (PParabolic.euclideanBall rr) s τ (u j)
                (fun z => ((j+1:ℕ):ℝ)*max (ψmax z-u j z) 0) (G j)) ∧
            (∃ t0 : ℝ, b ≤ t0 ∧ t0 < 0 ∧ ∀ j,
              PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p (PParabolic.euclideanBall R) t0 (c+1) (u j) (fun _ => 0) (G j))) ∧
          (∀ j S (hS : b < S) (ht0 : b ≤ PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2))
            (h0 : PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2) ≤ S),
            (paths j S hS) ⟨PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2),⟨ht0,h0⟩⟩ = 0) ∧
          (∀ j (P : PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R b) (v : PParabolic.Space n × ℝ → ℝ),
            (∀ t (ht : b < t), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
              (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) hpE ht 0
              (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψmax) (P t ht)) →
            ContinuousOn v (PParabolic.Analysis.Comparison.continuationCylinder R b) →
            (∀ t (ht : b < t), ∀ᵐ s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b t,
              (fun x => v (x,s.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
                (P t ht).interior s) →
            EqOn (u j) v (PParabolic.Analysis.Comparison.continuationCylinder R b) ∧
            EqOn (fun z => ((j+1:ℕ):ℝ)*max (ψmax z-u j z) 0)
              (fun z => ((j+1:ℕ):ℝ)*max (ψmax z-v z) 0) (PParabolic.Analysis.Comparison.continuationCylinder R b) ∧
            ∀ A : Set (PParabolic.Space n × ℝ), MeasurableSet A → A ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b →
              (∫ z in A, ((j+1:ℕ):ℝ)*max (ψmax z-u j z) 0 ∂(volume.prod volume)) =
              (∫ z in A, ((j+1:ℕ):ℝ)*max (ψmax z-v z) 0 ∂(volume.prod volume))) ∧
          (∀ j k, (∫ z in PParabolic.euclideanBall (r k) ×ˢ
            Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime (base+k)) (-2*PParabolic.Capacity.Necessity.dyadicTime (base+k)),
            ((j+1:ℕ):ℝ)*max (ψmax z-u j z) 0 ∂(volume.prod volume)) ≤
              C0 * PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d k * r k ^ n) ∧
          (∀ z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b, ∀ j, u j z ≤ U z) ∧
          (∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c'+1),
            PParabolic.balayage p R b ψmax z = (U z : EReal)) ∧
          (∀ A : Set (PParabolic.Space n × ℝ), IsCompact A →
            A ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c'+1) →
            TendstoUniformlyOn (fun j z => u j z)
              (fun z => (PParabolic.balayage p R b ψmax z).toReal) atTop A) ∧
          (∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c'+1),
            Tendsto (fun j => u j z) atTop (𝓝 ((PParabolic.balayage p R b ψmax z).toReal))) ∧
          (∀ j, u j (0,0) ≤ C*(∑' k : ℕ, PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d k)) ∧
          (C*(∑' k : ℕ, PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d k) ≤
            (C*(K*((1+PParabolic.Capacity.Necessity.regularizationAlpha p.val)/(1-PParabolic.Capacity.Necessity.regularizationAlpha p.val))))*(∑' i, d i)) ∧
          (C*(∑' k : ℕ, PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d k) ≤
            (C*(K*((1+PParabolic.Capacity.Necessity.regularizationAlpha p.val)/(1-PParabolic.Capacity.Necessity.regularizationAlpha p.val))))*
              (∑ i ∈ Finset.range (t+1), d i)) ∧
          U (0,0) ≤ (C*(K*((1+PParabolic.Capacity.Necessity.regularizationAlpha p.val)/(1-PParabolic.Capacity.Necessity.regularizationAlpha p.val))))*
            (∑ i ∈ Finset.range (t+1), d i) ∧
          U (0,0) ≤ (C*(K*((1+PParabolic.Capacity.Necessity.regularizationAlpha p.val)/(1-PParabolic.Capacity.Necessity.regularizationAlpha p.val))))*(∑' i, d i) ∧
          (∀ z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b, PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Analysis.Comparison.continuationCylinder R b) ψmax z = (U z : EReal)) ∧
          (∀ i, i ≤ t → ∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧ E i ⊆ V ∧
            ∀ z ∈ V ∩ PParabolic.Analysis.Comparison.continuationCylinder R b, U z = a) ∧
          ∀ (D : PParabolic.CapacityDatum n), D.radius = R → D.bottom = b → D.height = a →
            D.compactSet = (⋃ j ∈ Finset.Icc N (N+t),
              T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
                Set.Icc (-4*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ)) (-2*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ)))) →
            ∀ z : PParabolic.Capacity.continuation D,
              (PParabolic.Capacity.reducedContinuation p D z).toReal ≤ U z.val ∧
              (z.val = (0 : PParabolic.Space n × ℝ) →
                (PParabolic.Capacity.reducedContinuation p D z).toReal ≤
                  (C*(K*((1+PParabolic.Capacity.Necessity.regularizationAlpha p.val)/(1-PParabolic.Capacity.Necessity.regularizationAlpha p.val))))*
                    ((∑ j ∈ Finset.Icc N m, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j)+ξ)) := by
  classical
  dsimp only
  obtain ⟨ε,hε,hsource⟩ := PParabolic.Boundary.Internal.Necessity.potential_singular_reference_thresholds hn p hpc hp2
  obtain ⟨C0,hC0,hbudget0⟩ := PParabolic.Boundary.Internal.Necessity.potential_singular_fixed_family_iteration hn p hpc hp2
  refine ⟨ε,C0,hε,hC0,?_⟩
  intro T hL hC a R0 ha hR0 N m hN hm ξ hξ hsmall
  have hL' : T.scale = Classical.choose
      (PParabolic.exists_capacitaryReception n hn p (Or.inl ⟨hpc,hp2⟩)) := hL.trans hLrec
  have hC' : T.threshold = Classical.choose (Classical.choose_spec
      (PParabolic.exists_capacitaryReception n hn p (Or.inl ⟨hpc,hp2⟩))) := hC.trans hCstar
  obtain ⟨d,O,L,Rfamily,ψ,hd,hzero,hω,hs,hne,hbudget,hsmallD,hRfamily,hfamily,
    _Rmin,_bmax,_c,_hRm,_hbm,_hc,_hbm10,_hradius,_href⟩ :=
    hsource T hL' hC' a R0 ha hR0 N m hN hm ξ hξ hsmall
  obtain ⟨Rmin,bmax,c,hRm,hbm,hc,_hbm10,_hradius,href,hbudgetall⟩ :=
    hbudget0 T hL' hC' a R0 ha N (m-N) d O L Rfamily ψ hd hs hne hzero hfamily
  have hsupports : ∀ i, i ≤ m-N → tsupport (ψ i) ⊆ O i ∪ L i := by
    intro i hi
    obtain ⟨_hO,_hLc,_hci,_hfo,_hcover,_hband,_hempty,_hgeom,_hsm,_hcompact,
      _hbound,_hnear,hsupport,_hspatial,_hcap⟩ := hfamily i hi
    exact hsupport
  refine ⟨d,O,L,Rfamily,ψ,hd,hzero,hω,hs,hne,hbudget,hsmallD,hsupports,hRfamily,hfamily,Rmin,bmax,c,hRm,hbm,hc,?_⟩
  intro R b hRref hb
  have hR : 0 < R := hRm.trans_le hRref
  obtain ⟨hb10,hbc,hΘ,hsets,hsupport,hcyl,hiter⟩ := href R b hRref hb
  let K : ℝ := 2/(PParabolic.Capacity.Necessity.regularizationAlpha p.val*PParabolic.Capacity.Necessity.regularizationGamma p.val)
  let base : ℤ := (N:ℤ)-1
  let ρ : ℕ → ℝ := fun i => PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K d i
  let r : ℕ → ℝ := fun i => PParabolic.Capacity.Necessity.intrinsicRadius p.val
    (PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d i) (base+i)
  let E : ℕ → Set (PParabolic.Space n × ℝ) := fun i => T.thetaᶜ ∩
    ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
      Set.Icc (-4*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)) (-2*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)))
  refine ⟨hb10,hbc,hΘ,hsets,hsupport,hcyl,hiter,?_⟩
  intro c' hc' hsupport'
  let t : ℕ := m-N
  have ht : t ≤ m-N := le_rfl
  obtain ⟨budgetPaths,budgetU,hbudsol,hbudcont,hbudrep,hbuduniq,hbudmass,hseqbound,hdbound,hfinitebound,hgrad⟩ :=
    hbudgetall R b hRref hb
  have hbc' : b < c' := (lt_of_le_of_lt hb hbm).trans hc'
  let O' : ℕ → Set (PParabolic.Space n × ℝ) := fun i => tsupport (ψ i)
  let L' : ℕ → Set (PParabolic.Space n × ℝ) := fun _ => ∅
  have hψ : ∀ i, i ≤ t → ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧
      HasCompactSupport (ψ i) ∧ tsupport (ψ i) ⊆ O' i ∪ L' i ∧
      (∀ z, 0 ≤ ψ i z ∧ ψ i z ≤ a) ∧
      (∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧ E i ⊆ V ∧ ∀ z ∈ V, ψ i z = a) := by
    intro i hi
    obtain ⟨_hO,_hLc,_hci,_hfo,_hcover,_hband,_hempty,_hgeom,hsm,hcompact,
      hbound,hnear,hsupport,_hspatial,_hcap⟩ := hfamily i (hi.trans ht)
    exact ⟨hsm,hcompact,by simp [O',L'],hbound,hnear⟩
  have href' : ∀ i, i ≤ t → O' i ∪ L' i ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c' := by
    intro i hi
    simpa only [O',L',union_empty,PParabolic.spaceTimeCylinder] using hsupport' i (hi.trans ht)
  obtain ⟨hpE,paths,u,_f,U,hsol,huniq,hcont,hrep,hbounded,_hmono,_hconv,hconvBal,
    hbelow,hpoint,_hU,hbal,hred,hplateau,hcompact⟩ :=
      potential_singular_fixed_family_penalty_limit hn p hpc hp2 R b c' a hR hbc' ha t ψ O' L' E hψ href'
  have hmass : ∀ j k, (∫ z in PParabolic.euclideanBall (r k) ×ˢ
      Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime (base+k)) (-2*PParabolic.Capacity.Necessity.dyadicTime (base+k)),
      ((j+1:ℕ):ℝ)*max (((Finset.range (t+1)).sup'
        ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩ ψ) z-u j z) 0 ∂(volume.prod volume)) ≤
          C0 * PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d k * r k ^ n := by
    intro j k
    have heq := hbuduniq j (paths j) (u j) (hsol j) (hcont j) (hrep j)
    let A := PParabolic.euclideanBall (n := n) (r k) ×ˢ Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime (base+k)) (-2*PParabolic.Capacity.Necessity.dyadicTime (base+k))
    have hA : A ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b := by
      intro z hz
      have hh := hiter k ⟨subset_closure hz.1,hz.2⟩
      exact ⟨hh.1,hh.2.1⟩
    have hmeas : MeasurableSet A := (PParabolic.Analysis.isOpen_euclideanBall (r k)).measurableSet.prod measurableSet_Ioo
    have hint : (∫ z in A, ((j+1:ℕ):ℝ)*max (((Finset.range (t+1)).sup'
        ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩ ψ) z-u j z) 0 ∂(volume.prod volume)) =
      (∫ z in A, ((j+1:ℕ):ℝ)*max (((Finset.range (t+1)).sup'
        ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩ ψ) z-budgetU j z) 0 ∂(volume.prod volume)) := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards [MeasureTheory.ae_restrict_mem hmeas] with z hz
      simp only [heq (hA hz)]
    rw [hint]
    exact hbudmass j k
  have hident : ∀ j (P : PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R b) (v : PParabolic.Space n × ℝ → ℝ),
      (∀ S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
        (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) hpE hS 0
        (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ((Finset.range (t+1)).sup'
          ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩ ψ)) (P S hS)) →
      ContinuousOn v (PParabolic.Analysis.Comparison.continuationCylinder R b) →
      (∀ S (hS : b < S), ∀ᵐ s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S,
        (fun x => v (x,s.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] (P S hS).interior s) →
      EqOn (u j) v (PParabolic.Analysis.Comparison.continuationCylinder R b) := by
    intro j P v hP hv hvrep z hz
    have hleft := hbuduniq j (paths j) (u j) (hsol j) (hcont j) (hrep j)
    have hright := hbuduniq j P v hP hv hvrep
    exact (hleft hz).symm.trans (hright hz)
  have hidentAll : ∀ j (P : PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R b) (v : PParabolic.Space n × ℝ → ℝ),
      (∀ S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
        (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) hpE hS 0
        (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ((Finset.range (t+1)).sup'
          ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩ ψ)) (P S hS)) →
      ContinuousOn v (PParabolic.Analysis.Comparison.continuationCylinder R b) →
      (∀ S (hS : b < S), ∀ᵐ s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S,
        (fun x => v (x,s.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] (P S hS).interior s) →
      let ψmax := (Finset.range (t+1)).sup' ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩ ψ
      EqOn (u j) v (PParabolic.Analysis.Comparison.continuationCylinder R b) ∧
      EqOn (fun z => ((j+1:ℕ):ℝ)*max (ψmax z-u j z) 0)
        (fun z => ((j+1:ℕ):ℝ)*max (ψmax z-v z) 0) (PParabolic.Analysis.Comparison.continuationCylinder R b) ∧
      ∀ A : Set (PParabolic.Space n × ℝ), MeasurableSet A → A ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b →
        (∫ z in A, ((j+1:ℕ):ℝ)*max (ψmax z-u j z) 0 ∂(volume.prod volume)) =
        (∫ z in A, ((j+1:ℕ):ℝ)*max (ψmax z-v z) 0 ∂(volume.prod volume)) := by
    intro j P v hP hv hvrep
    have heq := hident j P v hP hv hvrep
    refine ⟨heq,?_,?_⟩
    · intro z hz
      simp only [heq hz]
    · intro A hA hsub
      apply MeasureTheory.integral_congr_ae
      filter_upwards [MeasureTheory.ae_restrict_mem hA] with z hz
      simp only [heq (hsub hz)]
  let θ : ℝ := (2:ℝ)^((-1:ℝ)/(2*p.val))
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos (by norm_num) _
  have hθ1 : θ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    (div_neg_of_neg_of_pos (by norm_num) (mul_pos (by norm_num) p.pos))
  let Cθ := Classical.choose (PParabolic.Boundary.Internal.Legacy.Necessity.exists_one_step_excess_estimate_with_penalized_applications n hn p hpc hp2 θ hθ0 hθ1)
  let C := Cθ*(C0^(p.val/(p.val+(n:ℝ)*(p.val-2)))+(2:ℝ)^(1/(2-p.val)))
  have hzlen : PParabolic.spatialLength (0 : PParabolic.Space n) = 0 := by
    rw [PParabolic.Analysis.spatialLength_eq_norm]
    change ‖(0 : PParabolic.HilbertVec n)‖ = 0
    exact norm_zero
  have hbneg : b < 0 := lt_of_le_of_lt hb hbm
  have hzΩ : (0 : PParabolic.Space n × ℝ) ∈ PParabolic.Analysis.Comparison.continuationCylinder R b := by
    change PParabolic.spatialLength (0 : PParabolic.Space n) < R ∧ b < (0:ℝ)
    rw [hzlen]
    exact ⟨hR,hbneg⟩
  have hzQ : (0 : PParabolic.Space n × ℝ) ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c'+1) := by
    change PParabolic.spatialLength (0 : PParabolic.Space n) < R ∧ b < (0:ℝ) ∧ (0:ℝ) < c'+1
    rw [hzlen]
    exact ⟨hR,hbneg,by linarith⟩
  have hseq : ∀ j, u j (0,0) ≤ C*(∑' k : ℕ, PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d k) := by
    intro j
    have heq := hbuduniq j (paths j) (u j) (hsol j) (hcont j) (hrep j)
    have hh := hseqbound j
    have heq0 : budgetU j (0,0) = u j (0,0) := heq hzΩ
    rw [heq0] at hh
    exact hh
  have hlimit : U (0,0) ≤ C*(∑' k : ℕ, PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d k) := by
    have hconv := hpoint (0,0) hzQ
    rw [hbal (0,0) hzQ, EReal.toReal_coe] at hconv
    exact le_of_tendsto hconv (Filter.Eventually.of_forall hseq)
  obtain ⟨G,hG,hlocal,htail,htrace⟩ := hgrad
  have hphysics : ∃ (P : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R b)
      (v : ℕ → PParabolic.Space n × ℝ → ℝ) (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      (∀ j, EqOn (v j) (u j) (PParabolic.Analysis.Comparison.continuationCylinder R b)) ∧
      (∀ j S (hS : b < S), P j S hS = paths j S hS) ∧
      (∀ j, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
        (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1)) (v j) (G j)) ∧
      (∀ j k : ℕ, let i : ℤ := (N:ℤ)-1+k
        let rr := PParabolic.Capacity.Necessity.intrinsicRadius p.val (PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d k) i
        let s := PParabolic.Boundary.Necessity.iterationTime (i-1)
        let τ := s+2*PParabolic.Capacity.Necessity.dyadicTime i
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall rr) s τ (v j) (G j) ∧
        PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p (PParabolic.euclideanBall rr) s τ (v j)
          (fun z => ((j+1:ℕ):ℝ)*max (((Finset.range (t+1)).sup'
            ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩ ψ) z-v j z) 0) (G j)) ∧
      (∃ t0 : ℝ, b ≤ t0 ∧ t0 < 0 ∧ ∀ j,
        PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p (PParabolic.euclideanBall R) t0 (c+1) (v j) (fun _ => 0) (G j)) ∧
      (∀ j S (hS : b < S) (ht0 : b ≤ PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2))
        (h0 : PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2) ≤ S),
        (P j S hS) ⟨PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2),⟨ht0,h0⟩⟩ = 0) := by
    refine ⟨budgetPaths,budgetU,G,?_,?_,hG,hlocal,htail,htrace⟩
    · intro j
      exact hbuduniq j (paths j) (u j) (hsol j) (hcont j) (hrep j)
    · intro j S hS
      exact huniq j S hS (budgetPaths j S hS) (hbudsol j S hS)
  have hphysicsU : ∃ G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      (∀ j k : ℕ, let i : ℤ := (N:ℤ)-1+k
        let rr := PParabolic.Capacity.Necessity.intrinsicRadius p.val (PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d k) i
        let s := PParabolic.Boundary.Necessity.iterationTime (i-1)
        let τ := s+2*PParabolic.Capacity.Necessity.dyadicTime i
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall rr) s τ (u j) (G j) ∧
        PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p (PParabolic.euclideanBall rr) s τ (u j)
          (fun z => ((j+1:ℕ):ℝ)*max (((Finset.range (t+1)).sup'
            ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩ ψ) z-u j z) 0) (G j)) ∧
      (∃ t0 : ℝ, b ≤ t0 ∧ t0 < 0 ∧ ∀ j,
        PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p (PParabolic.euclideanBall R) t0 (c+1) (u j) (fun _ => 0) (G j)) := by
    refine ⟨G,?_,?_⟩
    · intro j k
      let i : ℤ := (N:ℤ)-1+k
      let rr := PParabolic.Capacity.Necessity.intrinsicRadius p.val (PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d k) i
      let s := PParabolic.Boundary.Necessity.iterationTime (i-1)
      let τ := s+2*PParabolic.Capacity.Necessity.dyadicTime i
      have hid := PParabolic.Boundary.Internal.Necessity.iteration_time_identities i
      have hs : s = -4*PParabolic.Capacity.Necessity.dyadicTime i := hid.1
      have hτ : τ = -2*PParabolic.Capacity.Necessity.dyadicTime i := by dsimp [τ]; rw [hs]; ring
      have hsub : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) rr) s τ ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b := by
        intro z hz
        have hw := hiter k ⟨subset_closure hz.1, by simpa only [hs,hτ] using hz.2⟩
        exact ⟨hw.1,hw.2.1⟩
      have heq := hbuduniq j (paths j) (u j) (hsol j) (hcont j) (hrep j)
      have hae : budgetU j =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall rr) s τ] u j :=
        potential_cylinder_eq_ae (PParabolic.euclideanBall rr) (PParabolic.Analysis.isOpen_euclideanBall rr) s τ
          (budgetU j) (u j) (fun _ hz => heq (hsub hz))
      have hsrc : (fun z => ((j+1:ℕ):ℝ)*max (((Finset.range (t+1)).sup'
          ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩ ψ) z-budgetU j z) 0) =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall rr) s τ]
        (fun z => ((j+1:ℕ):ℝ)*max (((Finset.range (t+1)).sup'
          ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩ ψ) z-u j z) 0) := by
        filter_upwards [hae] with z hz
        simp only [hz]
      exact ⟨(PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := (hlocal j k).1) hae EventuallyEq.rfl),
        potential_raw_forced_congr_ae p (PParabolic.euclideanBall rr) s τ (budgetU j) (u j) _ _ (G j) hae hsrc (hlocal j k).2⟩
    · obtain ⟨t0,hbt,htneg,hzero⟩ := htail
      refine ⟨t0,hbt,htneg,?_⟩
      intro j
      have heq := hbuduniq j (paths j) (u j) (hsol j) (hcont j) (hrep j)
      have hsub : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) t0 (c+1) ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b := by
        intro z hz
        exact ⟨hz.1,hbt.trans_lt hz.2.1⟩
      have hae : budgetU j =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R) t0 (c+1)] u j :=
        potential_cylinder_eq_ae (PParabolic.euclideanBall R) (PParabolic.Analysis.isOpen_euclideanBall R) t0 (c+1)
          (budgetU j) (u j) (fun _ hz => heq (hsub hz))
      exact potential_raw_forced_congr_ae p (PParabolic.euclideanBall R) t0 (c+1) (budgetU j) (u j)
        (fun _ => 0) (fun _ => 0) (G j) hae EventuallyEq.rfl (hzero j)
  have htracePaths : ∀ j S (hS : b < S) (ht0 : b ≤ PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2))
      (h0 : PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2) ≤ S),
      (paths j S hS) ⟨PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2),⟨ht0,h0⟩⟩ = 0 := by
    intro j S hS ht0 h0
    have heq := huniq j S hS (budgetPaths j S hS) (hbudsol j S hS)
    rw [← heq]
    exact htrace j S hS ht0 h0
  refine ⟨hpE,paths,u,U,hsol,huniq,hcont,hrep,hbounded,hphysics,hphysicsU,htracePaths,hidentAll,hmass,hbelow,hbal,hconvBal,hpoint,hseq,hdbound,hfinitebound,hlimit.trans hfinitebound,hlimit.trans hdbound,hred,hplateau,?_⟩
  intro D hDr hDb hDa hDE z
  have hreindex := potential_singular_source_union_reindex
    (fun j : ℕ => T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
      Set.Icc (-4*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ)) (-2*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ)))) N (N+t) (Nat.le_add_right N t)
  have hDE' : D.compactSet = ⋃ i ∈ Finset.range (t+1), E i := by
    rw [hDE, ← hreindex]
    simp only [Nat.add_sub_cancel_left, E]
  have hcompare := hcompact D hDr hDb hDa hDE' z
  refine ⟨hcompare,?_⟩
  intro hz
  have hα1 : PParabolic.Capacity.Necessity.regularizationAlpha p.val < 1 := by
    dsimp [PParabolic.Capacity.Necessity.regularizationAlpha]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ) < 2)
      (div_neg_of_neg_of_pos (by norm_num) (by linarith [p.one_lt]))
  have hCθ : 0 < Cθ := (Classical.choose_spec
    (PParabolic.Boundary.Internal.Legacy.Necessity.exists_one_step_excess_estimate_with_penalized_applications n hn p hpc hp2 θ hθ0 hθ1)).1
  have hcoef : 0 ≤ C*(K*((1+PParabolic.Capacity.Necessity.regularizationAlpha p.val)/(1-PParabolic.Capacity.Necessity.regularizationAlpha p.val))) := by
    dsimp [C,K,PParabolic.Capacity.Necessity.regularizationAlpha,PParabolic.Capacity.Necessity.regularizationGamma] at *
    positivity
  have hcost := mul_le_mul_of_nonneg_left hbudget hcoef
  rw [hz] at hcompare
  exact hcompare.trans (hlimit.trans hdbound |>.trans hcost)
theorem singular_continuous_exposure_selected {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p) (hp₂ : p.val < 2) :
    let F := tc_c79_selected_frame hn p hp
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ 2 / ε ≤ C ∧
      ∀ (T : IntrinsicData n p), T.scale = F.L → T.threshold = F.Cstar →
      ∀ (a R₀ : ℝ) (ha : 0 < a), 0 < R₀ →
      ∀ (N m : ℕ), 1 ≤ N → N ≤ m →
      let W := ∑ j ∈ Finset.Icc N m, intrinsicWienerTerm hn p hp T a ha j
      ∀ ξ : ℝ, 0 < ξ → W + ξ < ε * a →
      let I := Finset.range (m - N + 1)
      let hI : I.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
      let E : ℕ → Set (Space n × ℝ) := fun i =>
        T.thetaᶜ ∩ (closure (euclideanBall R₀) ×ˢ
          Icc (-4 * intrinsicTime (N + i)) (-2 * intrinsicTime (N + i)))
      ∃ (d : ℕ → ℝ) (O L : ℕ → Set (Space n × ℝ))
        (ψ : ℕ → Space n × ℝ → ℝ),
        (∀ i, 0 ≤ d i) ∧ (∀ i ∉ I, d i = 0) ∧
        (∀ i ∈ I, intrinsicWienerTerm hn p hp T a ha (N + i) < d i) ∧
        Summable d ∧ (∑' i, d i) ≤ W + ξ ∧
        (∀ i ∈ I, IsCompact (O i) ∧ IsCompact (L i) ∧
          E i ⊆ interior (O i) ∪ interior (L i) ∧
          ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧
          tsupport (ψ i) ⊆ O i ∪ L i ∧
          (∀ z, 0 ≤ ψ i z ∧ ψ i z ≤ a) ∧
          (∃ G : Set (Space n × ℝ), IsOpen G ∧ E i ⊆ G ∧ ∀ z ∈ G, ψ i z = a)) ∧
        let Ψ := I.sup' hI ψ
        let S := ⋃ i ∈ I, tsupport (ψ i)
        (∀ z ∈ S, z.2 < 0) ∧
        ∃ Rmin bmax c : ℝ, 0 < Rmin ∧ bmax < 0 ∧ 0 < c ∧
          ∀ R b : ℝ, Rmin ≤ R → b ≤ bmax →
          S ⊆ spaceTimeCylinder (euclideanBall R) b c ∧
          let Ω := Analysis.Comparison.continuationCylinder (n := n) R b
          ∃ U : Space n × ℝ → ℝ,
            U 0 ≤ C * (W + ξ) ∧
            ∀ z ∈ Ω, Supersolutions.Comparison.pointwiseReduction p Ω Ψ z = (U z : EReal) := by
  classical
  dsimp only
  have hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val := by
    rcases hp with ⟨hpc, _⟩ | hpLarge
    · exact hpc
    · exact False.elim (not_lt_of_ge hpLarge.le hp₂)
  let F : PParabolic.Internal.TierC.C79SelectedFrame hn p hp :=
    PParabolic.Internal.TierC.tc_c79_selected_frame hn p hp
  obtain ⟨hLrec, hCstar, _hc₀, _hη⟩ := F.singularMatch hpc hp₂
  obtain ⟨ε, C0, hε, hC0, hmain⟩ :=
    potential_singular_source_family_limit hn p hpc hp₂ F.L F.Cstar hLrec hCstar
  let θ : ℝ := (2 : ℝ) ^ ((-1 : ℝ) / (2 * p.val))
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos (by norm_num) _
  have hθ1 : θ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    (div_neg_of_neg_of_pos (by norm_num) (mul_pos (by norm_num) p.pos))
  let Cθ := Classical.choose
    (PParabolic.Boundary.Internal.Legacy.Necessity.exists_one_step_excess_estimate_with_penalized_applications
      n hn p hpc hp₂ θ hθ0 hθ1)
  let Cfamily : ℝ := Cθ *
    (C0 ^ (p.val / (p.val + (n : ℝ) * (p.val - 2))) + (2 : ℝ) ^ (1 / (2 - p.val)))
  let α : ℝ := PParabolic.Capacity.Necessity.regularizationAlpha p.val
  let K : ℝ := 2 / (α * PParabolic.Capacity.Necessity.regularizationGamma p.val)
  let B : ℝ := Cfamily * (K * ((1 + α) / (1 - α)))
  let Cchosen : ℝ := max (2 / ε) B
  have hα1 : PParabolic.Capacity.Necessity.regularizationAlpha p.val < 1 := by
    dsimp [PParabolic.Capacity.Necessity.regularizationAlpha]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2)
      (div_neg_of_neg_of_pos (by norm_num) (by linarith [p.one_lt]))
  have hCθ : 0 < Cθ := (Classical.choose_spec
    (PParabolic.Boundary.Internal.Legacy.Necessity.exists_one_step_excess_estimate_with_penalized_applications
      n hn p hpc hp₂ θ hθ0 hθ1)).1
  have hB : 0 ≤ B := by
    dsimp [B, Cfamily, Cθ, K, α,
      PParabolic.Capacity.Necessity.regularizationAlpha,
      PParabolic.Capacity.Necessity.regularizationGamma] at *
    positivity
  have hCchosen : 0 < Cchosen :=
    lt_of_lt_of_le (div_pos (by norm_num) hε) (le_max_left _ _)
  have hCchosen₂ : 2 / ε ≤ Cchosen := le_max_left _ _
  have hCchosenB : B ≤ Cchosen := le_max_right _ _
  refine ⟨ε, Cchosen, hε, hCchosen, hCchosen₂, ?_⟩
  intro T hTL hTC a R₀ ha hR₀ N m hN hm
  let W : ℝ := ∑ j ∈ Finset.Icc N m, intrinsicWienerTerm hn p hp T a ha j
  intro ξ hξ hsmall
  have hpsing : hp = (Or.inl ⟨hpc, hp₂⟩) := Subsingleton.elim _ _
  have hWsmall :
      (∑ j ∈ Finset.Icc N m,
        PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p
          (Or.inl ⟨hpc, hp₂⟩) T a ha j) + ξ < ε * a := by
    simpa [W, intrinsicWienerTerm, hpsing] using hsmall
  have htime (j : ℕ) : intrinsicTime j =
      PParabolic.Capacity.Necessity.dyadicTime (j : ℤ) := by
    simp [intrinsicTime, PParabolic.Capacity.Necessity.dyadicTime,
      Real.rpow_neg, Real.rpow_natCast, inv_pow]
  have hball : closure (euclideanBall R₀) =
      {x : Space n | spatialLength x ≤ R₀} :=
    PParabolic.Capacity.Internal.Capacity.closure_euclideanBall_source (n := n) R₀ hR₀
  obtain ⟨d, O, L, Rfamily, ψ, hd, hzero, hω, hs, _hne, hcost, _hsmallD,
      _hsupportFamily, hRfamily, hfamily, Rmin, bmax, c, hRmin, hbmax, hc, href⟩ :=
    hmain T hTL hTC a R₀ ha hR₀ N m hN hm ξ hξ hWsmall
  have hcostW : (∑' i, d i) ≤ W + ξ := by
    simpa [W, intrinsicWienerTerm, hpsing] using hcost
  let I : Finset ℕ := Finset.range (m - N + 1)
  let hI : I.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
  let E : ℕ → Set (Space n × ℝ) := fun i => T.thetaᶜ ∩
    (closure (euclideanBall R₀) ×ˢ
      Icc (-4 * intrinsicTime (N + i)) (-2 * intrinsicTime (N + i)))
  let Ψ : Space n × ℝ → ℝ := I.sup' hI ψ
  let S : Set (Space n × ℝ) := ⋃ i ∈ I, tsupport (ψ i)
  have hEeq (i : ℕ) : E i = T.thetaᶜ ∩
      ({x : Space n | spatialLength x ≤ R₀} ×ˢ
        Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime ((N + i : ℕ) : ℤ))
          (-2 * PParabolic.Capacity.Necessity.dyadicTime ((N + i : ℕ) : ℤ))) := by
    dsimp only [E]
    rw [hball, htime]
  have hzero' : ∀ i, i ∉ I → d i = 0 := by
    intro i hi
    apply hzero i
    have hnot : ¬ i < m - N + 1 := by
      simpa only [I, Finset.mem_range] using hi
    omega
  have hω' : ∀ i ∈ I,
      intrinsicWienerTerm hn p hp T a ha (N + i) < d i := by
    intro i hi
    have hi' : i ≤ m - N := by
      have hrange : i < m - N + 1 := by
        simpa only [I, Finset.mem_range] using hi
      omega
    simpa only [PParabolic.intrinsicWienerTerm, hpsing] using hω i hi'
  have hfamily' : ∀ i ∈ I,
      IsCompact (O i) ∧ IsCompact (L i) ∧
      E i ⊆ interior (O i) ∪ interior (L i) ∧
      ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧
      tsupport (ψ i) ⊆ O i ∪ L i ∧
      (∀ z, 0 ≤ ψ i z ∧ ψ i z ≤ a) ∧
      (∃ G : Set (Space n × ℝ), IsOpen G ∧ E i ⊆ G ∧ ∀ z ∈ G, ψ i z = a) := by
    intro i hi
    have hi' : i ≤ m - N := by
      have hrange : i < m - N + 1 := by
        simpa only [I, Finset.mem_range] using hi
      omega
    obtain ⟨hOc, hLc, _hci, _hfo, hcover, _hband, _hempty, _hgeom,
        hsm, hcompact, hbound, hnear, hsupport, _hspatial, _hcap⟩ := hfamily i hi'
    have hcover' : E i ⊆ interior (O i) ∪ interior (L i) := by
      rw [hEeq]
      exact hcover
    obtain ⟨G, hG, hE, hplateau⟩ := hnear
    have hE' : E i ⊆ G := by
      rw [hEeq]
      exact hE
    exact ⟨hOc, hLc, hcover', hsm, hcompact, hsupport, hbound,
      ⟨G, hG, hE', hplateau⟩⟩
  have hSneg : ∀ z ∈ S, z.2 < 0 := by
    intro z hz
    simp only [S, Set.mem_iUnion] at hz
    obtain ⟨i, hi, hz⟩ := hz
    have hi' : i ≤ m - N := by
      have hrange : i < m - N + 1 := by
        simpa only [I, Finset.mem_range] using hi
      omega
    obtain ⟨_hOc, _hLc, _hci, _hfo, _hcover, hband, _hempty, hgeom,
        _hsm, _hcompact, _hbound, _hnear, hsupport, _hspatial, _hcap⟩ := hfamily i hi'
    rcases hsupport hz with hzO | hzL
    · have htime' := (hgeom hzO).2.2
      have hτ := PParabolic.Capacity.Internal.Necessity.dyadicTime_pos ((N + i : ℕ) : ℤ)
      linarith
    · have htime' := (hband hzL).2.2
      have hτ := PParabolic.Capacity.Internal.Necessity.dyadicTime_pos ((N + i : ℕ) : ℤ)
      linarith
  refine ⟨d, O, L, ψ, hd, hzero', hω', hs, hcostW, hfamily', hSneg,
    Rmin, bmax, c, hRmin, hbmax, hc, ?_⟩
  intro R b hRref hb
  obtain ⟨hb10, hbc, hTheta, hsets, hsupport, hcyl, hiter, hcontinue⟩ :=
    href R b hRref hb
  have hSenc : S ⊆ PParabolic.spaceTimeCylinder (euclideanBall R) b c := by
    intro z hz
    simp only [S, Set.mem_iUnion] at hz
    obtain ⟨i, hi, hz⟩ := hz
    have hi' : i ≤ m - N := by
      have hrange : i < m - N + 1 := by
        simpa only [I, Finset.mem_range] using hi
      omega
    have hz' := hsupport i hi' hz
    simpa only [PParabolic.spaceTimeCylinder] using hz'
  refine ⟨hSenc, ?_⟩
  obtain ⟨_hpE, _paths, _u, U, _hsol, _huniq, _hcont, _hrep, _hbounded,
      _hphysics, _hphysicsU, _htracePaths, _hident, _hmass, _hbelow, _hbal,
      _hconv, _hpoint, _hseq, _hdbound, _hfinitebound, _hUfinite, hUtsum,
      hred, _hplateau, _hcompact⟩ := hcontinue c hc hsupport
  have hWξ : 0 ≤ W + ξ := le_trans (tsum_nonneg hd) hcostW
  have hUbound : U 0 ≤ Cchosen * (W + ξ) := by
    calc
      U 0 ≤ B * (∑' i, d i) := hUtsum
      _ ≤ B * (W + ξ) := mul_le_mul_of_nonneg_left hcostW hB
      _ ≤ Cchosen * (W + ξ) :=
        mul_le_mul_of_nonneg_right hCchosenB hWξ
  refine ⟨U, hUbound, ?_⟩
  intro z hz
  exact hred z hz

private theorem potential_singular_bounded_upper {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpc : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hp2 : p.val < 2)
    (Lrec Cstar : ℝ)
    (hLrec : Lrec = Classical.choose
      (PParabolic.exists_capacitaryReception n hn p (Or.inl ⟨hpc,hp2⟩)))
    (hCstar : Cstar = Classical.choose (Classical.choose_spec
      (PParabolic.exists_capacitaryReception n hn p (Or.inl ⟨hpc,hp2⟩)))) :
    let hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val := Or.inl ⟨hpc,hp2⟩
    ∃ C : ℝ, 0 < C ∧ ∀ (T : PParabolic.IntrinsicData n p), T.scale = Lrec → T.threshold = Cstar →
      ∀ (a R0 : ℝ) (ha : 0 < a), 0 < R0 → ∀ (N m : ℕ), 1 ≤ N → N ≤ m →
      ∀ ξ : ℝ, 0 < ξ → ∃ Rmin bmax : ℝ, 0 < Rmin ∧ bmax < 0 ∧ bmax < -10*PParabolic.Capacity.Necessity.dyadicTime (N:ℤ) ∧
      ∀ (D : PParabolic.CapacityDatum n), Rmin ≤ D.radius → D.bottom ≤ bmax → 0 < D.top →
        D.height = a → D.compactSet = (⋃ i ∈ Finset.Icc N m,
          T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
            Set.Icc (-4*PParabolic.Capacity.Necessity.dyadicTime (i:ℤ)) (-2*PParabolic.Capacity.Necessity.dyadicTime (i:ℤ)))) →
        ∀ hz : (0 : PParabolic.Space n × ℝ) ∈ PParabolic.Capacity.cylinder D,
        (PParabolic.capacitaryPotential p D ⟨0,hz⟩).toReal ≤
          min a (C*((∑ i ∈ Finset.Icc N m, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha i)+ξ)) := by
  classical
  dsimp only
  obtain ⟨ε,C0,hε,hC0,hmain⟩ :=
    potential_singular_source_family_limit hn p hpc hp2 Lrec Cstar hLrec hCstar
  let θ : ℝ := (2:ℝ)^((-1:ℝ)/(2*p.val))
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos (by norm_num) _
  have hθ1 : θ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    (div_neg_of_neg_of_pos (by norm_num) (mul_pos (by norm_num) p.pos))
  let Cθ := Classical.choose (PParabolic.Boundary.Internal.Legacy.Necessity.exists_one_step_excess_estimate_with_penalized_applications n hn p hpc hp2 θ hθ0 hθ1)
  let C := Cθ*(C0^(p.val/(p.val+(n:ℝ)*(p.val-2)))+(2:ℝ)^(1/(2-p.val)))
  let K : ℝ := 2/(PParabolic.Capacity.Necessity.regularizationAlpha p.val*PParabolic.Capacity.Necessity.regularizationGamma p.val)
  let B : ℝ := C*(K*((1+PParabolic.Capacity.Necessity.regularizationAlpha p.val)/(1-PParabolic.Capacity.Necessity.regularizationAlpha p.val)))
  let Cbig : ℝ := max (2/ε) B
  have hCbig : 0 < Cbig := lt_of_lt_of_le (div_pos (by norm_num) hε) (le_max_left _ _)
  have hα1 : PParabolic.Capacity.Necessity.regularizationAlpha p.val < 1 := by
    dsimp [PParabolic.Capacity.Necessity.regularizationAlpha]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ) < 2)
      (div_neg_of_neg_of_pos (by norm_num) (by linarith [p.one_lt]))
  have hCθ : 0 < Cθ := (Classical.choose_spec
    (PParabolic.Boundary.Internal.Legacy.Necessity.exists_one_step_excess_estimate_with_penalized_applications n hn p hpc hp2 θ hθ0 hθ1)).1
  have hB : 0 ≤ B := by dsimp [B,C,K,PParabolic.Capacity.Necessity.regularizationAlpha,PParabolic.Capacity.Necessity.regularizationGamma] at *; positivity
  refine ⟨Cbig,hCbig,?_⟩
  intro T hL hC a R0 ha hR0 N m hN hm ξ hξ
  let W : ℝ := ∑ j ∈ Finset.Icc N m, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc,hp2⟩) T a ha j
  have hsN : 0 < PParabolic.Capacity.Necessity.dyadicTime (N:ℤ) := PParabolic.Capacity.Internal.Necessity.dyadicTime_pos _
  by_cases hlarge : ε*a/2 ≤ W
  · refine ⟨1,-10*PParabolic.Capacity.Necessity.dyadicTime (N:ℤ)-1,by norm_num,by linarith,by linarith,?_⟩
    intro D _hR _hb _ht hheight _hset hz
    have hbounds := (PParabolic.Capacity.Internal.Legacy.Capacity.compact_reduction_bounds p D).2.2.2.2 ⟨0,hz⟩
    have hbot : PParabolic.capacitaryPotential p D ⟨0,hz⟩ ≠ ⊥ := ne_of_gt ((EReal.bot_lt_coe 0).trans_le hbounds.1)
    have hheightBound : (PParabolic.capacitaryPotential p D ⟨0,hz⟩).toReal ≤ a := by
      have h := EReal.toReal_le_toReal hbounds.2 hbot (EReal.coe_ne_top D.height)
      simpa only [EReal.toReal_coe,hheight] using h
    have haW : a ≤ (2/ε)*W := by
      have hm : a*ε ≤ 2*W := by nlinarith
      apply (le_div_iff₀ hε).2 at hm
      calc
        a ≤ (2*W)/ε := hm
        _ = (2/ε)*W := by ring
    have hεa : 0 < ε*a := mul_pos hε ha
    have hWξ : 0 ≤ W+ξ := by linarith [hlarge,hεa,hξ]
    have hbig := mul_le_mul_of_nonneg_right (le_max_left (2/ε) B) hWξ
    refine le_min hheightBound (hheightBound.trans ?_)
    have hmult : (2/ε)*W ≤ (2/ε)*(W+ξ) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    exact haW.trans (hmult.trans hbig)
  · have hWsmall : W < ε*a/2 := lt_of_not_ge hlarge
    let η : ℝ := min ξ (ε*a/4)
    have hη : 0 < η := lt_min hξ (by positivity)
    have hηξ : η ≤ ξ := min_le_left _ _
    have hηsmall : W+η < ε*a := by have := min_le_right ξ (ε*a/4); dsimp [η] at *; nlinarith [hε,ha]
    obtain ⟨d,O,L,Rfamily,ψ,hd,hzero,hω,hs,hne,hcost,hsmalld,hsupp,hRfamily,hfamily,
      Rmin,bmax,c,hRm,hbm,hc,href⟩ := hmain T hL hC a R0 ha hR0 N m hN hm η hη hηsmall
    have hbm10 := (href Rmin bmax le_rfl le_rfl).1
    refine ⟨Rmin,bmax,hRm,hbm,hbm10,?_⟩
    intro D hDR hDb hDtop hheight hset hz
    obtain ⟨_hb10,_hbc,_hΘ,hsets,_hsupport,_hcyl,_hiter,hcontinue⟩ := href D.radius D.bottom hDR hDb
    have hsupp' : ∀ i, i ≤ m-N → tsupport (ψ i) ⊆ PParabolic.euclideanBall D.radius ×ˢ Ioo D.bottom D.top := by
      intro i hi z hzψ
      have hzset := hsets i hi (hsupp i hi hzψ)
      obtain ⟨_hO,_hLc,_hci,_hfo,_hcover,hband,_hempty,hgeom,_rest⟩ := hfamily i hi
      have hztime : z.2 < 0 := by
        rcases hsupp i hi hzψ with hzO | hzL
        · have hh := (hgeom hzO).2.2
          have ht := PParabolic.Capacity.Internal.Necessity.dyadicTime_pos ((N+i:ℕ):ℤ)
          linarith
        · have hh := (hband hzL).2.2
          have ht := PParabolic.Capacity.Internal.Necessity.dyadicTime_pos ((N+i:ℕ):ℤ)
          linarith
      exact ⟨hzset.1,hzset.2.1,hztime.trans hDtop⟩
    obtain ⟨hpE,paths,u,U,hsol,huniq,hcont,hrep,_hbounded,_hphysics,_hphysicsU,_htracePaths,hident,hmass,hbelow,hbal,hconv,hpoint,hseq,hdbound,_hfinite,_hlimitfinite,hlimit,hred,hplateau,hcompact⟩ :=
      hcontinue D.top hDtop hsupp'
    have hset' : D.compactSet = (⋃ j ∈ Finset.Icc N (N+(m-N)),
        T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
          Set.Icc (-4*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ)) (-2*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ)))) := by
      simpa only [Nat.add_sub_of_le hm] using hset
    have hzcont : (0 : PParabolic.Space n × ℝ) ∈ PParabolic.Capacity.continuation D := ⟨hz.1,hz.2.1⟩
    have hh := hcompact D rfl rfl hheight hset' ⟨0,hzcont⟩
    have hcostBound : (PParabolic.capacitaryPotential p D ⟨0,hz⟩).toReal ≤ B*(W+η) := by
      apply hh.2
      rfl
    have hnonnegW : 0 ≤ W+ξ := by
      have hd0 : 0 ≤ ∑' i, d i := tsum_nonneg hd
      dsimp [W] at hcost ⊢
      linarith
    have hBbig := mul_le_mul_of_nonneg_right (le_max_right (2/ε) B) hnonnegW
    have hBη : B*(W+η) ≤ B*(W+ξ) := mul_le_mul_of_nonneg_left (by linarith) hB
    have hbounds := (PParabolic.Capacity.Internal.Legacy.Capacity.compact_reduction_bounds p D).2.2.2.2 ⟨0,hz⟩
    have hbot : PParabolic.capacitaryPotential p D ⟨0,hz⟩ ≠ ⊥ := ne_of_gt ((EReal.bot_lt_coe 0).trans_le hbounds.1)
    have hheightBound : (PParabolic.capacitaryPotential p D ⟨0,hz⟩).toReal ≤ a := by
      have h := EReal.toReal_le_toReal hbounds.2 hbot (EReal.coe_ne_top D.height)
      simpa only [EReal.toReal_coe,hheight] using h
    exact le_min hheightBound (hcostBound.trans (hBη.trans hBbig))

end PParabolic.Internal.TierC.ExistsReceptionSaturationFiniteCumulative

namespace PParabolic.Internal.TierC.ExistsReceptionSaturationFiniteCumulative
/-- (forthcoming revision of arXiv:2610.26466, `subsec:singular-upper-proof`):
conditionally expose the finite-reference cumulative upper bound for a 
frame identified with the canonical frame used by the source producers. -/
theorem singular_ball_exposure {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p) (hp2 : p.val < 2)
    (hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val)
    (L Cstar c₀ η : ℝ) (hL : 4 < L) (_hCstar : 0 < Cstar)
    (_hc₀ : 0 < c₀) (_hc₀le : c₀ ≤ 1) (_hη : 0 < η) (_hη4 : η < 1 / 4)
    (_hLsing : p.val < 2 → L = 8)
    (_hReception : CapacitaryReception hn p hp L Cstar c₀ η hL)
    (hLcanonical : L = Classical.choose
      (PParabolic.exists_capacitaryReception n hn p (Or.inl ⟨hpc,hp2⟩)))
    (hCcanonical : Cstar = Classical.choose (Classical.choose_spec
      (PParabolic.exists_capacitaryReception n hn p (Or.inl ⟨hpc,hp2⟩)))) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (T : IntrinsicData n p), T.scale = L → T.threshold = Cstar →
      ∀ (a R₀ : ℝ) (ha : 0 < a), 0 < R₀ →
      ∀ (N m : ℕ), 1 ≤ N → N ≤ m →
      ∀ (D : CapacityDatum n), D.height = a →
        D.compactSet = (⋃ j ∈ Finset.Icc N m,
          T.thetaᶜ ∩ (closure (euclideanBall R₀) ×ˢ
            Set.Icc (-4 * intrinsicTime j) (-2 * intrinsicTime j))) →
        ∀ hz : (0 : Space n × ℝ) ∈ Capacity.cylinder D,
          (capacitaryPotential p D ⟨0, hz⟩).toReal ≤
            min a (C * ∑ j ∈ Finset.Icc N m, intrinsicWienerTerm hn p hp T a ha j) := by
  classical
  obtain ⟨C, hC, hbound⟩ :=
    potential_singular_bounded_upper hn p hpc hp2 L Cstar
      hLcanonical hCcanonical
  refine ⟨C, hC, ?_⟩
  intro T hTL hTC a R₀ ha hR₀ N m hN hm D hheight hset hz
  have hball : closure (euclideanBall R₀) = {x | spatialLength x ≤ R₀} :=
    Capacity.Internal.Capacity.closure_euclideanBall_source (n := n) R₀ hR₀
  have htime (j : ℕ) : intrinsicTime j = Capacity.Necessity.dyadicTime (j : ℤ) := by
    simp [intrinsicTime, Capacity.Necessity.dyadicTime, Real.rpow_neg,
      Real.rpow_natCast, inv_pow]
  have hset' : D.compactSet = (⋃ i ∈ Finset.Icc N m,
      T.thetaᶜ ∩ ({x : Space n | spatialLength x ≤ R₀} ×ˢ
        Set.Icc (-4 * Capacity.Necessity.dyadicTime (i : ℤ))
          (-2 * Capacity.Necessity.dyadicTime (i : ℤ)))) := by
    simpa only [hball, htime] using hset
  let W : ℝ := ∑ i ∈ Finset.Icc N m,
    Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc, hp2⟩) T a ha i
  have hsum : W = ∑ i ∈ Finset.Icc N m, intrinsicWienerTerm hn p hp T a ha i := by
    dsimp [W]
    simp only [intrinsicWienerTerm]
  have hcost :
      (capacitaryPotential p D ⟨0, hz⟩).toReal ≤ C * W := by
    apply le_of_forall_pos_le_add
    intro δ hδ
    have hξ : 0 < δ / C := div_pos hδ hC
    obtain ⟨Rmin, bmax, hRmin, hbmax, hbmaxN, hslack⟩ :=
      hbound T hTL hTC a R₀ ha hR₀ N m hN hm (δ / C) hξ
    let Rbig : ℝ := max D.radius Rmin
    let bsmall : ℝ := min D.bottom bmax
    have hballMono : euclideanBall (n := n) D.radius ⊆ euclideanBall (n := n) Rbig := by
      intro x hx
      change spatialLength x < Rbig
      change spatialLength x < D.radius at hx
      exact lt_of_lt_of_le hx (le_max_left _ _)
    have htimeMono : Set.Ioo D.bottom D.top ⊆ Set.Ioo bsmall D.top := by
      intro t ht
      exact ⟨lt_of_le_of_lt (min_le_left _ _) ht.1, ht.2⟩
    have hsubset : D.compactSet ⊆ spaceTimeCylinder (euclideanBall Rbig) bsmall D.top := by
      intro z hzD
      have hzC := D.subset hzD
      change z.1 ∈ euclideanBall D.radius ∧ z.2 ∈ Set.Ioo D.bottom D.top at hzC
      change z.1 ∈ euclideanBall Rbig ∧ z.2 ∈ Set.Ioo bsmall D.top
      exact ⟨hballMono hzC.1, htimeMono hzC.2⟩
    let Dξ : CapacityDatum n := {
      radius := Rbig
      bottom := bsmall
      top := D.top
      height := D.height
      compactSet := D.compactSet
      radius_pos := lt_of_lt_of_le D.radius_pos (le_max_left _ _)
      bottom_lt_top := lt_of_le_of_lt (min_le_left _ _) D.bottom_lt_top
      height_pos := D.height_pos
      isCompact := D.isCompact
      subset := hsubset
    }
    have hRcomp : Rmin ≤ Dξ.radius := by
      dsimp [Dξ, Rbig]
      exact le_max_right _ _
    have hbcomp : Dξ.bottom ≤ bmax := by
      dsimp [Dξ, bsmall]
      exact min_le_right _ _
    have htop : 0 < D.top := by
      change (0 : Space n) ∈ euclideanBall D.radius ∧
        (0 : ℝ) ∈ Set.Ioo D.bottom D.top at hz
      exact hz.2.2
    have hheightξ : Dξ.height = a := by simpa [Dξ] using hheight
    have hsetξ : Dξ.compactSet = (⋃ i ∈ Finset.Icc N m,
        T.thetaᶜ ∩ ({x : Space n | spatialLength x ≤ R₀} ×ˢ
          Set.Icc (-4 * Capacity.Necessity.dyadicTime (i : ℤ))
            (-2 * Capacity.Necessity.dyadicTime (i : ℤ)))) := by
      simpa [Dξ] using hset'
    have hzξ : (0 : Space n × ℝ) ∈ Capacity.cylinder Dξ := by
      change (0 : Space n) ∈ euclideanBall Rbig ∧
        (0 : ℝ) ∈ Set.Ioo bsmall D.top
      change (0 : Space n) ∈ euclideanBall D.radius ∧
        (0 : ℝ) ∈ Set.Ioo D.bottom D.top at hz
      exact ⟨hballMono hz.1, htimeMono hz.2⟩
    have hupper := hslack Dξ hRcomp hbcomp htop hheightξ hsetξ hzξ
    have horder :=
      Boundary.Internal.Necessity.compact_potential_domain_order_toReal p D Dξ
        (by simp [Dξ])
        (by simp [Dξ])
        (by dsimp [Dξ, bsmall]; exact min_le_left _ _)
        (by dsimp [Dξ, Rbig]; exact le_max_left _ _)
        ⟨(0 : Space n × ℝ), hz⟩ hzξ
    have heq : C * (W + δ / C) = C * W + δ := by
      field_simp [ne_of_gt hC]
    calc
      (capacitaryPotential p D ⟨0, hz⟩).toReal ≤
          (capacitaryPotential p Dξ ⟨0, hzξ⟩).toReal := horder
      _ ≤ min a (C * (W + δ / C)) := hupper
      _ ≤ C * (W + δ / C) := min_le_right _ _
      _ = C * W + δ := heq
  have hbounds :=
    (Capacity.Internal.Legacy.Capacity.compact_reduction_bounds p D).2.2.2.2 ⟨0, hz⟩
  have hbot : capacitaryPotential p D ⟨0, hz⟩ ≠ ⊥ :=
    ne_of_gt ((EReal.bot_lt_coe 0).trans_le hbounds.1)
  have hheightBound : (capacitaryPotential p D ⟨0, hz⟩).toReal ≤ a := by
    have h := EReal.toReal_le_toReal hbounds.2 hbot (EReal.coe_ne_top D.height)
    simpa only [EReal.toReal_coe, hheight] using h
  rw [hsum] at hcost
  exact le_min hheightBound hcost

/-- (forthcoming revision of arXiv:2610.26466, `subsec:singular-upper-proof`):
use the fixed selected frame to expose the unconditional singular
finite-reference upper bound. -/
theorem singular_ball_exposure_selected {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p) (hp₂ : p.val < 2) :
    let F := tc_c79_selected_frame hn p hp
    ∃ C : ℝ, 0 < C ∧
      ∀ (T : IntrinsicData n p), T.scale = F.L → T.threshold = F.Cstar →
      ∀ (a R₀ : ℝ) (ha : 0 < a), 0 < R₀ →
      ∀ (N m : ℕ), 1 ≤ N → N ≤ m →
      ∀ (D : CapacityDatum n), D.height = a →
        D.compactSet = (⋃ j ∈ Finset.Icc N m,
          T.thetaᶜ ∩ (closure (euclideanBall R₀) ×ˢ
            Set.Icc (-4 * intrinsicTime j) (-2 * intrinsicTime j))) →
        ∀ hz : (0 : Space n × ℝ) ∈ Capacity.cylinder D,
          (capacitaryPotential p D ⟨0, hz⟩).toReal ≤
            min a (C * ∑ j ∈ Finset.Icc N m,
              intrinsicWienerTerm hn p hp T a ha j) := by
  have hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val := by
    rcases hp with ⟨hpc, _⟩ | hpLarge
    · exact hpc
    · exact False.elim (not_lt_of_ge hpLarge.le hp₂)
  let F := tc_c79_selected_frame hn p hp
  exact singular_ball_exposure hn p hp hp₂ hpc
    F.L F.Cstar F.c₀ F.η F.hL F.hCstar F.hc₀ F.hc₀le F.hη F.hη4
    F.hLsing F.reception (F.singularMatch hpc hp₂).1
    (F.singularMatch hpc hp₂).2.1

end PParabolic.Internal.TierC.ExistsReceptionSaturationFiniteCumulative
end
