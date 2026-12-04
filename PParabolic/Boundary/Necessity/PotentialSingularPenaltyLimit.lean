/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.PotentialSingularConstruction
public import PParabolic.Boundary.Necessity.SingularAmbientPenalties
public import PParabolic.Boundary.Necessity.UpperMainCompactComparison
public import PParabolic.Boundary.Necessity.SingularTailBudgetIterationPotential
public import PParabolic.Obstacle.Penalty.Necessity.ContinuousPenaltyRepresentativeUniqueness
import PParabolic.Boundary.Necessity.PotentialDomainOrder
import PParabolic.Boundary.Necessity.PotentialSingularBudget
import PParabolic.Boundary.Necessity.PotentialSingularIteration
import PParabolic.Wiener.Reception.WholeSpaceCompactBalayageLeCumulativeSingular
import PParabolic.Capacity.WholeSpace.Balayage.CapacitaryPotentialLeWholeSpaceCompactBalayage
import PParabolic.GeneralReference.Capacity.CapacitaryPotentialOfBall
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set MeasureTheory Filter Wiener Wiener.Evolution Wiener.Evolution.Penalty Wiener.Comparison
open scoped Topology ENNReal NNReal

/-- For one fixed finite source family, the penalty limit is its actual
continuation-cylinder balayage and reaches the source height on its plateaus. -/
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
end Wiener.Necessity
end

public section
noncomputable section
namespace Wiener.Necessity
open Set MeasureTheory Filter Wiener Wiener.Capacity Wiener.Sufficiency Wiener.Evolution Wiener.Evolution.Penalty Wiener.Comparison Wiener.LocalEnergy.Weak
open scoped Topology ENNReal NNReal BigOperators

/-- Reindex the finite source union without changing the source set. -/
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
 :
    let hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val := Or.inl ⟨hpc,hp2⟩
    let recp := PParabolic.exists_capacitaryReception n hn p hp
    let Lrec := Classical.choose recp
    let Cstar := Classical.choose (Classical.choose_spec recp)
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
            Icc (-4*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ)) (-2*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ)))
          IsCompact (O i) ∧ IsCompact (L i) ∧
          PParabolic.Capacity.Internal.Necessity.innerCore E ρ ⊆ interior (O i) ∧ PParabolic.Capacity.Internal.Necessity.outerRemainder E ρ ⊆ interior (L i) ∧
          E ⊆ interior (O i) ∪ interior (L i) ∧
          L i ⊆ {z | 3*ρ/4 < PParabolic.spatialLength z.1 ∧
            z.2 ∈ Icc (-9*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ)/2) (-3*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ)/2)} ∧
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
          Icc (-4*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)) (-2*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)))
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
                Icc (-4*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ)) (-2*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ)))) →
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
  obtain ⟨d,O,L,Rfamily,ψ,hd,hzero,hω,hs,hne,hbudget,hsmallD,hRfamily,hfamily,
    _Rmin,_bmax,_c,_hRm,_hbm,_hc,_hbm10,_hradius,_href⟩ :=
    hsource T hL hC a R0 ha hR0 N m hN hm ξ hξ hsmall
  obtain ⟨Rmin,bmax,c,hRm,hbm,hc,_hbm10,_hradius,href,hbudgetall⟩ :=
    hbudget0 T hL hC a R0 ha N (m-N) d O L Rfamily ψ hd hs hne hzero hfamily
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
      Icc (-4*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)) (-2*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)))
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
      Icc (-4*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ)) (-2*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ)))) N (N+t) (Nat.le_add_right N t)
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
private theorem potential_singular_bounded_upper {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpc : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hp2 : p.val < 2)
 :
    let hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val := Or.inl ⟨hpc,hp2⟩
    let recp := PParabolic.exists_capacitaryReception n hn p hp
    let Lrec := Classical.choose recp
    let Cstar := Classical.choose (Classical.choose_spec recp)
    ∃ C : ℝ, 0 < C ∧ ∀ (T : PParabolic.IntrinsicData n p), T.scale = Lrec → T.threshold = Cstar →
      ∀ (a R0 : ℝ) (ha : 0 < a), 0 < R0 → ∀ (N m : ℕ), 1 ≤ N → N ≤ m →
      ∀ ξ : ℝ, 0 < ξ → ∃ Rmin bmax : ℝ, 0 < Rmin ∧ bmax < 0 ∧ bmax < -10*PParabolic.Capacity.Necessity.dyadicTime (N:ℤ) ∧
      ∀ (D : PParabolic.CapacityDatum n), Rmin ≤ D.radius → D.bottom ≤ bmax → 0 < D.top →
        D.height = a → D.compactSet = (⋃ i ∈ Finset.Icc N m,
          T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
            Icc (-4*PParabolic.Capacity.Necessity.dyadicTime (i:ℤ)) (-2*PParabolic.Capacity.Necessity.dyadicTime (i:ℤ)))) →
        ∀ hz : (0 : PParabolic.Space n × ℝ) ∈ PParabolic.Capacity.cylinder D,
        (PParabolic.capacitaryPotential p D ⟨0,hz⟩).toReal ≤
          min a (C*((∑ i ∈ Finset.Icc N m, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha i)+ξ)) := by
  classical
  dsimp only
  obtain ⟨ε,C0,hε,hC0,hmain⟩ := potential_singular_source_family_limit hn p hpc hp2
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
          Icc (-4*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ)) (-2*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ)))) := by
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
private theorem potential_single_source_upper_from_reference_estimate {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpc : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hp2 : p.val < 2)
    (T : PParabolic.IntrinsicData n p) (a : ℝ) (ha : 0 < a) (j : ℕ) (_hj : 1 ≤ j)
    (C : ℝ) (hC : 0 < C)
    (hbound : ∀ ξ : ℝ, 0 < ξ → ∃ Rmin bmax : ℝ, 0 < Rmin ∧ bmax < 0 ∧ bmax < -10*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ) ∧
      ∀ (D : PParabolic.CapacityDatum n), Rmin ≤ D.radius → D.bottom ≤ bmax → 0 < D.top →
        D.height = a → D.compactSet = (⋃ i ∈ Finset.Icc j j,
          T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ PParabolic.potentialScale p j} ×ˢ
            Icc (-4*PParabolic.Capacity.Necessity.dyadicTime (i:ℤ)) (-2*PParabolic.Capacity.Necessity.dyadicTime (i:ℤ)))) →
        ∀ hz : (0 : PParabolic.Space n × ℝ) ∈ PParabolic.Capacity.cylinder D,
        (PParabolic.capacitaryPotential p D ⟨0,hz⟩).toReal ≤
          min a (C*((∑ i ∈ Finset.Icc j j, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc,hp2⟩) T a ha i)+ξ))) :
    (PParabolic.capacitaryPotential p (PParabolic.Boundary.Internal.Necessity.potentialTestData p T.theta T.isOpen a ha j)
      ⟨0,PParabolic.Boundary.Internal.Necessity.potential_origin_mem p T.theta T.isOpen a ha j⟩).toReal ≤
      C*PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc,hp2⟩) T a ha j := by
  classical
  let r : ℝ := PParabolic.potentialScale p j
  let s : ℝ := PParabolic.intrinsicTime j
  have hr : 0 < r := PParabolic.Boundary.Necessity.potentialScale_pos p j
  have hs : 0 < s := by dsimp [s,PParabolic.intrinsicTime]; positivity
  apply le_of_forall_pos_le_add
  intro δ hδ
  let ξ : ℝ := δ/C
  have hξ : 0 < ξ := div_pos hδ hC
  obtain ⟨Rmin,bmax,_hRm,_hbm,_hbm10,hboundedD⟩ :=
    hbound ξ hξ
  let R : ℝ := max Rmin (2*r)+1
  let b : ℝ := min bmax (-5*s)-1
  let c : ℝ := s+1
  have hRmin : Rmin ≤ R := by dsimp [R]; linarith [le_max_left Rmin (2*r)]
  have hRlarge : 2*r ≤ R := by dsimp [R]; linarith [le_max_right Rmin (2*r)]
  have hR : 0 < R := by nlinarith
  have hbmax : b ≤ bmax := by dsimp [b]; linarith [min_le_left bmax (-5*s)]
  have hb : b ≤ -5*s := by dsimp [b]; linarith [min_le_right bmax (-5*s)]
  have hbc : b < c := by dsimp [c]; linarith
  have hc : 0 < c := by dsimp [c]; linarith
  have hsub : PParabolic.potentialTestSet p T.theta j ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c := by
    intro z hz
    have ht := PParabolic.Boundary.Internal.Necessity.potentialTestSet_subset p T.theta j hz
    change PParabolic.spatialLength z.1 < 2*r ∧ -5*s < z.2 ∧ z.2 < s at ht
    change PParabolic.spatialLength z.1 < R ∧ b < z.2 ∧ z.2 < c
    exact ⟨lt_of_lt_of_le ht.1 hRlarge,lt_of_le_of_lt hb ht.2.1,by dsimp [c]; linarith [ht.2.2]⟩
  let D : PParabolic.CapacityDatum n :=
    { radius := R
      bottom := b
      top := c
      height := a
      compactSet := PParabolic.potentialTestSet p T.theta j
      radius_pos := hR
      bottom_lt_top := hbc
      height_pos := ha
      isCompact := PParabolic.Boundary.Internal.Necessity.potentialTestSet_compact p T.theta T.isOpen j
      subset := hsub }
  have hDzero : (0 : PParabolic.Space n × ℝ) ∈ PParabolic.Capacity.cylinder D := by
    have hz := PParabolic.Boundary.Internal.Necessity.potential_origin_mem p T.theta T.isOpen a ha j
    change PParabolic.spatialLength (0 : PParabolic.Space n) < 2*r ∧ -5*s < (0:ℝ) ∧ (0:ℝ) < s at hz
    change PParabolic.spatialLength (0 : PParabolic.Space n) < R ∧ b < (0:ℝ) ∧ (0:ℝ) < c
    exact ⟨lt_of_lt_of_le hz.1 hRlarge,lt_of_le_of_lt hb hz.2.1,by dsimp [c]; linarith⟩
  have hDset : D.compactSet = (⋃ i ∈ Finset.Icc j j,
      T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ r} ×ˢ
        Icc (-4*PParabolic.Capacity.Necessity.dyadicTime (i:ℤ)) (-2*PParabolic.Capacity.Necessity.dyadicTime (i:ℤ)))) := by
    have hU : (⋃ i ∈ Finset.Icc j j,
        T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ r} ×ˢ
          Icc (-4*PParabolic.Capacity.Necessity.dyadicTime (i:ℤ)) (-2*PParabolic.Capacity.Necessity.dyadicTime (i:ℤ)))) =
        T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ r} ×ˢ
          Icc (-4*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ)) (-2*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ))) := by
      ext z
      simp
    rw [hU]
    change PParabolic.potentialTestSet p T.theta j = T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ r} ×ˢ
      Icc (-4*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ)) (-2*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ)))
    rw [PParabolic.Boundary.Internal.Necessity.potential_test_set_eq_single_source, PParabolic.Capacity.Internal.Capacity.closure_euclideanBall_source r hr]
    simp [PParabolic.intrinsicTime,PParabolic.Capacity.Necessity.dyadicTime,Real.rpow_neg,Real.rpow_natCast,inv_pow]
  have hbig := hboundedD D hRmin hbmax hc rfl hDset hDzero
  have horder := PParabolic.Boundary.Internal.Necessity.compact_potential_domain_order_toReal p (PParabolic.Boundary.Internal.Necessity.potentialTestData p T.theta T.isOpen a ha j) D
    (by change PParabolic.potentialTestSet p T.theta j ⊆ D.compactSet; exact Subset.rfl) (by change a ≤ a; rfl)
    (by change b ≤ -5*s; exact hb) (by change 2*r ≤ R; exact hRlarge)
    ⟨0,PParabolic.Boundary.Internal.Necessity.potential_origin_mem p T.theta T.isOpen a ha j⟩ hDzero
  have hsum : (∑ i ∈ Finset.Icc j j, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc,hp2⟩) T a ha i) =
      PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc,hp2⟩) T a ha j := by simp
  have hfinal := horder.trans (le_trans hbig (min_le_right _ _))
  rw [hsum] at hfinal
  have hδid : C*ξ = δ := by dsimp [ξ]; field_simp
  calc
    _ ≤ C*(PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc,hp2⟩) T a ha j + ξ) := hfinal
    _ = C * PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc,hp2⟩) T a ha j + δ := by rw [mul_add,hδid]

/-- Direct comparison with an explicitly selected larger source reference. -/
private theorem potential_single_source_reference_witness {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpc : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hp2 : p.val < 2)
    (T : PParabolic.IntrinsicData n p) (a : ℝ) (ha : 0 < a) (j : ℕ) (_hj : 1 ≤ j)
    (C : ℝ) (_hC : 0 < C)
    (hbound : ∀ ξ : ℝ, 0 < ξ → ∃ Rmin bmax : ℝ, 0 < Rmin ∧ bmax < 0 ∧ bmax < -10*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ) ∧
      ∀ (D : PParabolic.CapacityDatum n), Rmin ≤ D.radius → D.bottom ≤ bmax → 0 < D.top →
        D.height = a → D.compactSet = (⋃ i ∈ Finset.Icc j j,
          T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ PParabolic.potentialScale p j} ×ˢ
            Icc (-4*PParabolic.Capacity.Necessity.dyadicTime (i:ℤ)) (-2*PParabolic.Capacity.Necessity.dyadicTime (i:ℤ)))) →
        ∀ hz : (0 : PParabolic.Space n × ℝ) ∈ PParabolic.Capacity.cylinder D,
        (PParabolic.capacitaryPotential p D ⟨0,hz⟩).toReal ≤
          min a (C*((∑ i ∈ Finset.Icc j j, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc,hp2⟩) T a ha i)+ξ))) :
    ∀ ξ : ℝ, 0 < ξ → ∃ (Rmin bmax : ℝ) (D : PParabolic.CapacityDatum n),
      0 < Rmin ∧ bmax < 0 ∧ bmax < -10*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ) ∧
      Rmin ≤ D.radius ∧ D.bottom ≤ bmax ∧ 2*PParabolic.potentialScale p j ≤ D.radius ∧ D.bottom ≤ -5*PParabolic.intrinsicTime j ∧
      0 < D.top ∧ D.height = a ∧ D.compactSet = PParabolic.potentialTestSet p T.theta j ∧
      PParabolic.potentialTestSet p T.theta j ⊆ PParabolic.Capacity.cylinder D ∧
      ∃ hz : (0 : PParabolic.Space n × ℝ) ∈ PParabolic.Capacity.cylinder D,
        (PParabolic.capacitaryPotential p (PParabolic.Boundary.Internal.Necessity.potentialTestData p T.theta T.isOpen a ha j)
          ⟨0,PParabolic.Boundary.Internal.Necessity.potential_origin_mem p T.theta T.isOpen a ha j⟩).toReal ≤ (PParabolic.capacitaryPotential p D ⟨0,hz⟩).toReal ∧
        (PParabolic.capacitaryPotential p D ⟨0,hz⟩).toReal ≤ C*(PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc,hp2⟩) T a ha j+ξ) := by
  classical
  intro ξ hξ
  let r : ℝ := PParabolic.potentialScale p j
  let s : ℝ := PParabolic.intrinsicTime j
  have hr : 0 < r := PParabolic.Boundary.Necessity.potentialScale_pos p j
  have hs : 0 < s := by dsimp [s,PParabolic.intrinsicTime]; positivity
  obtain ⟨Rmin,bmax,hRm,hbm,hbm10,hboundedD⟩ :=
    hbound ξ hξ
  let R : ℝ := max Rmin (2*r)+1
  let b : ℝ := min bmax (-5*s)-1
  let c : ℝ := s+1
  have hRmin : Rmin ≤ R := by dsimp [R]; linarith [le_max_left Rmin (2*r)]
  have hRlarge : 2*r ≤ R := by dsimp [R]; linarith [le_max_right Rmin (2*r)]
  have hR : 0 < R := by nlinarith
  have hbmax : b ≤ bmax := by dsimp [b]; linarith [min_le_left bmax (-5*s)]
  have hb : b ≤ -5*s := by dsimp [b]; linarith [min_le_right bmax (-5*s)]
  have hbc : b < c := by dsimp [c]; linarith
  have hc : 0 < c := by dsimp [c]; linarith
  have hsub : PParabolic.potentialTestSet p T.theta j ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c := by
    intro z hz
    have ht := PParabolic.Boundary.Internal.Necessity.potentialTestSet_subset p T.theta j hz
    change PParabolic.spatialLength z.1 < 2*r ∧ -5*s < z.2 ∧ z.2 < s at ht
    change PParabolic.spatialLength z.1 < R ∧ b < z.2 ∧ z.2 < c
    exact ⟨lt_of_lt_of_le ht.1 hRlarge,lt_of_le_of_lt hb ht.2.1,by dsimp [c]; linarith [ht.2.2]⟩
  let D : PParabolic.CapacityDatum n :=
    { radius := R
      bottom := b
      top := c
      height := a
      compactSet := PParabolic.potentialTestSet p T.theta j
      radius_pos := hR
      bottom_lt_top := hbc
      height_pos := ha
      isCompact := PParabolic.Boundary.Internal.Necessity.potentialTestSet_compact p T.theta T.isOpen j
      subset := hsub }
  have hDzero : (0 : PParabolic.Space n × ℝ) ∈ PParabolic.Capacity.cylinder D := by
    have hz := PParabolic.Boundary.Internal.Necessity.potential_origin_mem p T.theta T.isOpen a ha j
    change PParabolic.spatialLength (0 : PParabolic.Space n) < 2*r ∧ -5*s < (0:ℝ) ∧ (0:ℝ) < s at hz
    change PParabolic.spatialLength (0 : PParabolic.Space n) < R ∧ b < (0:ℝ) ∧ (0:ℝ) < c
    exact ⟨lt_of_lt_of_le hz.1 hRlarge,lt_of_le_of_lt hb hz.2.1,by dsimp [c]; linarith⟩
  have hDset : D.compactSet = (⋃ i ∈ Finset.Icc j j,
      T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ r} ×ˢ
        Icc (-4*PParabolic.Capacity.Necessity.dyadicTime (i:ℤ)) (-2*PParabolic.Capacity.Necessity.dyadicTime (i:ℤ)))) := by
    have hU : (⋃ i ∈ Finset.Icc j j,
        T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ r} ×ˢ
          Icc (-4*PParabolic.Capacity.Necessity.dyadicTime (i:ℤ)) (-2*PParabolic.Capacity.Necessity.dyadicTime (i:ℤ)))) =
        T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ r} ×ˢ
          Icc (-4*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ)) (-2*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ))) := by
      ext z
      simp
    rw [hU]
    change PParabolic.potentialTestSet p T.theta j = T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ r} ×ˢ
      Icc (-4*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ)) (-2*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ)))
    rw [PParabolic.Boundary.Internal.Necessity.potential_test_set_eq_single_source, PParabolic.Capacity.Internal.Capacity.closure_euclideanBall_source r hr]
    simp [PParabolic.intrinsicTime,PParabolic.Capacity.Necessity.dyadicTime,Real.rpow_neg,Real.rpow_natCast,inv_pow]
  have hbig := hboundedD D hRmin hbmax hc rfl hDset hDzero
  have horder := PParabolic.Boundary.Internal.Necessity.compact_potential_domain_order_toReal p (PParabolic.Boundary.Internal.Necessity.potentialTestData p T.theta T.isOpen a ha j) D
    (by change PParabolic.potentialTestSet p T.theta j ⊆ D.compactSet; exact Subset.rfl) (by change a ≤ a; rfl)
    (by change b ≤ -5*s; exact hb) (by change 2*r ≤ R; exact hRlarge)
    ⟨0,PParabolic.Boundary.Internal.Necessity.potential_origin_mem p T.theta T.isOpen a ha j⟩ hDzero
  have hsum : (∑ i ∈ Finset.Icc j j, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc,hp2⟩) T a ha i) =
      PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc,hp2⟩) T a ha j := by simp
  refine ⟨Rmin,bmax,D,hRm,hbm,hbm10,hRmin,hbmax,hRlarge,hb,hc,rfl,rfl,hsub,hDzero,horder,?_⟩
  have hbound' := le_trans hbig (min_le_right _ _)
  rw [hsum] at hbound'
  exact hbound'


private theorem potential_singular_direct_ball_comparison :
    ∀ {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
      (hpc : 2 * (n : ℝ) / ((n : ℝ)+1) < p.val) (hp2 : p.val < 2),
      let recp := PParabolic.exists_capacitaryReception n hn p (Or.inl ⟨hpc,hp2⟩)
      let L := Classical.choose recp
      let Cstar := Classical.choose (Classical.choose_spec recp)
      ∃ C : ℝ, 0 < C ∧ ∀ (T : PParabolic.IntrinsicData n p), T.scale = L → T.threshold = Cstar →
        ∀ (a : ℝ) (ha : 0 < a) (j : ℕ), 1 ≤ j →
          (∀ ξ : ℝ, 0 < ξ → ∃ (Rmin bmax : ℝ) (D : PParabolic.CapacityDatum n),
            0 < Rmin ∧ bmax < 0 ∧ bmax < -10*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ) ∧
            Rmin ≤ D.radius ∧ D.bottom ≤ bmax ∧ 2*PParabolic.potentialScale p j ≤ D.radius ∧ D.bottom ≤ -5*PParabolic.intrinsicTime j ∧
            0 < D.top ∧ D.height = a ∧ D.compactSet = PParabolic.potentialTestSet p T.theta j ∧
            PParabolic.potentialTestSet p T.theta j ⊆ PParabolic.Capacity.cylinder D ∧
            ∃ hz : (0 : PParabolic.Space n × ℝ) ∈ PParabolic.Capacity.cylinder D,
              (PParabolic.capacitaryPotential p (PParabolic.Boundary.Internal.Necessity.potentialTestData p T.theta T.isOpen a ha j)
                ⟨0,PParabolic.Boundary.Internal.Necessity.potential_origin_mem p T.theta T.isOpen a ha j⟩).toReal ≤ (PParabolic.capacitaryPotential p D ⟨0,hz⟩).toReal ∧
              (PParabolic.capacitaryPotential p D ⟨0,hz⟩).toReal ≤ C*(PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc,hp2⟩) T a ha j+ξ)) ∧
          (PParabolic.capacitaryPotential p (PParabolic.Boundary.Internal.Necessity.potentialTestData p T.theta T.isOpen a ha j)
            ⟨0,PParabolic.Boundary.Internal.Necessity.potential_origin_mem p T.theta T.isOpen a ha j⟩).toReal ≤
              C*PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc,hp2⟩) T a ha j := by
  classical
  intro n hn p hpc hp2
  dsimp only
  obtain ⟨C,hC,hbound⟩ := potential_singular_bounded_upper hn p hpc hp2
  refine ⟨C,hC,?_⟩
  intro T hL hCstar a ha j hj
  have hsite : ∀ ξ : ℝ, 0 < ξ → ∃ Rmin bmax : ℝ, 0 < Rmin ∧ bmax < 0 ∧ bmax < -10*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ) ∧
      ∀ (D : PParabolic.CapacityDatum n), Rmin ≤ D.radius → D.bottom ≤ bmax → 0 < D.top →
        D.height = a → D.compactSet = (⋃ i ∈ Finset.Icc j j,
          T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ PParabolic.potentialScale p j} ×ˢ
            Icc (-4*PParabolic.Capacity.Necessity.dyadicTime (i:ℤ)) (-2*PParabolic.Capacity.Necessity.dyadicTime (i:ℤ)))) →
        ∀ hz : (0 : PParabolic.Space n × ℝ) ∈ PParabolic.Capacity.cylinder D,
        (PParabolic.capacitaryPotential p D ⟨0,hz⟩).toReal ≤
          min a (C*((∑ i ∈ Finset.Icc j j, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc,hp2⟩) T a ha i)+ξ)) :=
    hbound T hL hCstar a (PParabolic.potentialScale p j) ha (PParabolic.Boundary.Necessity.potentialScale_pos p j) j j hj le_rfl
  constructor
  · exact potential_single_source_reference_witness hn p hpc hp2 T a ha j hj C hC hsite
  · exact potential_single_source_upper_from_reference_estimate hn p hpc hp2 T a ha j hj C hC hsite

theorem _root_.PParabolic.Boundary.Internal.Necessity.potential_upper_singular
 :
    ∀ {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
      (hpc : 2 * (n : ℝ) / ((n : ℝ)+1) < p.val) (hp2 : p.val < 2),
      let recp := PParabolic.exists_capacitaryReception n hn p (Or.inl ⟨hpc,hp2⟩)
      let L := Classical.choose recp
      let Cstar := Classical.choose (Classical.choose_spec recp)
      let hL := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec recp))))
      let hh := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec recp))))
      ∃ C : ℝ, 0 < C ∧ ∀ (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ)
        (hbΘ : Bornology.IsBounded Θ) (hzero : (0 : PParabolic.Space n × ℝ) ∈ frontier Θ),
        let T : PParabolic.IntrinsicData n p := ⟨Θ,L,Cstar,hΘ,hbΘ,hzero,hL,hh.1,hh.2.2.2.2.2.1⟩
        ∀ (a : ℝ) (ha : 0 < a) (j : ℕ), 1 ≤ j →
          (PParabolic.capacitaryPotential p (PParabolic.Boundary.Internal.Necessity.potentialTestData p Θ hΘ a ha j)
            ⟨0,PParabolic.Boundary.Internal.Necessity.potential_origin_mem p Θ hΘ a ha j⟩).toReal ≤
            C * PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc,hp2⟩) T a ha j := by
  classical
  intro n hn p hpc hp2
  dsimp only
  have intrinsicData_eq {n : ℕ} {p : PParabolic.Exponent}
      (T U : PParabolic.IntrinsicData n p) (hTheta : T.theta = U.theta)
      (hL : T.scale = U.scale) (hC : T.threshold = U.threshold) : T = U := by
    cases T
    cases U
    simp_all
  let hp : PParabolic.IsWienerExponent n p := Or.inl ⟨hpc,hp2⟩
  let F := PParabolic.Internal.TierC.tc_c79_selected_frame hn p hp
  let recp := PParabolic.exists_capacitaryReception n hn p (Or.inl ⟨hpc,hp2⟩)
  let L := Classical.choose recp
  let Cstar := Classical.choose (Classical.choose_spec recp)
  let c₀ := Classical.choose (Classical.choose_spec (Classical.choose_spec recp))
  let η := Classical.choose (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec recp)))
  let hL := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec recp))))
  let hh := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec recp))))
  have hFrame : F.L = L ∧ F.Cstar = Cstar ∧ F.c₀ = c₀ ∧ F.η = η :=
    F.singularMatch hpc hp2
  obtain ⟨C,hC,hUpper⟩ :=
    PParabolic.GeneralReference.wholeSpaceCompactBalayage_le_cumulative_singular
      hn p hp hp2
  refine ⟨C,hC,?_⟩
  intro Θ hΘ hbΘ hzero
  let T : PParabolic.IntrinsicData n p :=
    ⟨Θ,L,Cstar,hΘ,hbΘ,hzero,hL,hh.1,hh.2.2.2.2.2.1⟩
  intro a ha j hj
  let TF : PParabolic.IntrinsicData n p :=
    ⟨Θ,F.L,F.Cstar,hΘ,hbΘ,hzero,F.hL,F.hCstar,F.hLsing⟩
  have hData : TF = T := intrinsicData_eq TF T rfl hFrame.1 hFrame.2.1
  let d := PParabolic.Boundary.Internal.Necessity.potentialTestData p Θ hΘ a ha j
  let z : PParabolic.Capacity.cylinder d :=
    ⟨0,PParabolic.Boundary.Internal.Necessity.potential_origin_mem p Θ hΘ a ha j⟩
  let zRef : PParabolic.GeneralReference.cylinder
      (PParabolic.GeneralReference.ofBall d).toReferenceCylinder :=
    ⟨0,z.property⟩
  have hFinite :=
    PParabolic.GeneralReference.capacitaryPotential_le_wholeSpaceCompactBalayage
      hn p hp hp2 (PParabolic.GeneralReference.ofBall d) zRef
  rw [PParabolic.GeneralReference.capacitaryPotential_ofBall hn p hp d zRef] at hFinite
  have hOne := hUpper Θ hΘ hbΘ hzero a (PParabolic.potentialScale p j) ha
    (PParabolic.Boundary.Necessity.potentialScale_pos p j) j j hj le_rfl
  change ∃ hK : IsCompact (⋃ k ∈ Finset.Icc j j,
      Θᶜ ∩ (closure (PParabolic.euclideanBall (PParabolic.potentialScale p j)) ×ˢ
        Icc (-4 * PParabolic.intrinsicTime k) (-2 * PParabolic.intrinsicTime k))),
    PParabolic.GeneralReference.wholeSpaceCompactBalayage hn p hp hp2 _ hK a ha 0 ≤
      ((min a (C * ∑ k ∈ Finset.Icc j j,
        PParabolic.intrinsicWienerTerm hn p hp TF a ha k) : ℝ) : EReal)
    at hOne
  have hSingleton : ∃ hK : IsCompact (PParabolic.potentialTestSet p Θ j),
      PParabolic.GeneralReference.wholeSpaceCompactBalayage hn p hp hp2 _ hK a ha 0 ≤
        ((min a (C * PParabolic.intrinsicWienerTerm hn p hp T a ha j) : ℝ) : EReal) := by
    simpa only [Finset.Icc_self, Finset.mem_singleton, Finset.sum_singleton,
      iUnion_iUnion_eq_left,
      ← PParabolic.Boundary.Internal.Necessity.potential_test_set_eq_single_source,
      hData] using hOne
  obtain ⟨hK,hBound⟩ := hSingleton
  have hWhole := hFinite.trans
    (hBound.trans (EReal.coe_le_coe_iff.mpr (min_le_right _ _)))
  have hValue :=
    PParabolic.Boundary.Internal.Necessity.potential_value_bounds p Θ hΘ a ha j
  have hbot : PParabolic.capacitaryPotential p d z ≠ ⊥ :=
    ne_of_gt ((EReal.bot_lt_coe 0).trans_le hValue.1)
  have hReal := EReal.toReal_le_toReal hWhole hbot (EReal.coe_ne_top _)
  simpa only [EReal.toReal_coe, z, zRef, d, PParabolic.intrinsicWienerTerm] using hReal
end Wiener.Necessity
end
