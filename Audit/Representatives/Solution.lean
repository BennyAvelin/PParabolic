/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Boundary.Necessity.ForcedWaitingVanishing
public import PParabolic.Boundary.Necessity.GrowthShortTime
public import PParabolic.Equation.API.CauchyDirichletSolution
public import PParabolic.Equation.API.WeakForcedSolution
public import PParabolic.Equation.Weak.Energy.ExistsForcedFluxBoundOfEnergy
public import PParabolic.Regularity.Continuity.HomogeneousRegularity.EvolutionRepresentative
public import PParabolic.Regularity.Continuity.Representatives.ContinuousRepresentativeEqHilbertPathEverySlice
public import PParabolic.Regularity.Continuity.Representatives.ContinuousRepresentativeEqL1PathEverySlice
public import PParabolic.Regularity.Continuity.Representatives.ExistsContinuousBallEvolutionRepresentativeIoc
public import PParabolic.Regularity.Continuity.Representatives.ExistsContinuousForcedGlobalRepresentative
public import PParabolic.Regularity.Continuity.Representatives.ExistsContinuousForcedSlabRepresentative
public import PParabolic.Regularity.Continuity.ShortTime.ExistsForcedWaitingRepresentative
public import PParabolic.Regularity.Continuity.ShortTime.ExistsShortTimeGrowthBoundOfEnergy
public import PParabolic.Regularity.Degenerate.InteriorContinuity
public import PParabolic.Regularity.Degenerate.Necessity.ForcedFlux
public import PParabolic.Regularity.Singular.Lower
public import PParabolic.Regularity.Singular.Lower.Extension
public import PParabolic.Regularity.Singular.LowerBounds.ExistsSingularLowerBound

/-! Comparator solution declarations for Representatives. -/

@[expose] public section

namespace PParabolic.Comparator.Representatives
end PParabolic.Comparator.Representatives

namespace PParabolic

section solution_001

open Set MeasureTheory Filter

open scoped ENNReal Topology

theorem _root_.PParabolic.Comparator.Representatives.exists_continuous_ball_evolution_representative_Ioc
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpLow : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hpHigh : p.val < 2)
    (R T : ℝ) (hR : 0 < R) (hT : 0 < T)
    (u0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) R))
    (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) R) 0 T)
    (hsol : PParabolic.IsCauchyDirichletSolution hn p
      (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
      (PParabolic.Regularity.LocalEnergy.Singular.Lower.embedding_threshold n hn p hpLow)
      hT u0 (fun _ _ _ => 0) u)
    (M : ℝ)
    (hi : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
      0 ≤ u0 x ∧ u0 x ≤ M) :
    ∃ U : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn U (PParabolic.euclideanBall R ×ˢ Ioc 0 T) ∧
      ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, 0 < t.val →
        (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
          (u t : PParabolic.Space n → ℝ) := by
  first | exact PParabolic.exists_continuous_ball_evolution_representative_Ioc | (apply PParabolic.exists_continuous_ball_evolution_representative_Ioc; all_goals assumption)

end solution_001

end PParabolic

namespace PParabolic.Comparator.Representatives

end PParabolic.Comparator.Representatives

namespace PParabolic

section solution_002

open Set MeasureTheory Filter

open scoped ENNReal Topology

theorem _root_.PParabolic.Comparator.Representatives.exists_singular_lower_bound
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpLow : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hpHigh : p.val < 2) :
    ∃ cStar c : ℝ, 0 < cStar ∧ 0 < c ∧
    ∀ (R T M : ℝ) (hR : 0 < R) (hT : 0 < T)
      (u0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) (6*R)))
      (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) (6*R)) 0 T),
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R)),
        0 ≤ u0 x ∧ u0 x ≤ M) →
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R)),
        x ∉ PParabolic.euclideanBall R → u0 x = 0) →
      PParabolic.IsCauchyDirichletSolution hn p
        (PParabolic.Analysis.isOpen_euclideanBall (6*R)) (PParabolic.Analysis.isBounded_euclideanBall (6*R))
        (PParabolic.Regularity.LocalEnergy.Singular.Lower.embedding_threshold n hn p hpLow)
        hT u0 (fun _ _ _ => 0) u →
      0 < (∫ x in PParabolic.euclideanBall R, u0 x) →
      ∃ U : PParabolic.Space n × ℝ → ℝ,
        ContinuousOn U (PParabolic.euclideanBall (6*R) ×ˢ Ioc 0 T) ∧
        (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, 0 < t.val →
          (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R))]
            (u t : PParabolic.Space n → ℝ)) ∧
        ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, 0 < t.val →
          t.val ≤ cStar * R^(p.val-(n:ℝ)*(2-p.val)) *
            (∫ x in PParabolic.euclideanBall R, u0 x)^(2-p.val) →
          ∀ x ∈ PParabolic.euclideanBall R,
            c*(t.val/R^p.val)^(1/(2-p.val)) ≤ U (x,t.val) := by
  first | exact PParabolic.exists_singular_lower_bound | (apply PParabolic.exists_singular_lower_bound; all_goals assumption)

end solution_002

end PParabolic

namespace PParabolic.Comparator.Representatives

end PParabolic.Comparator.Representatives

namespace PParabolic

section solution_003

open Set MeasureTheory Filter

open scoped ENNReal Topology

theorem _root_.PParabolic.Comparator.Representatives.exists_continuous_forced_slab_representative
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (b T M : ℝ) (hbt : b < T) (hM : 0 ≤ M)
    (U f : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hlocal : PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p univ b T U G)
    (heq : PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p univ b T U f G)
    (hf : MemLp f ⊤ (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ b T))
    (hbound : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ b T, |U z| ≤ M) :
    ∃ V : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn V (PParabolic.spaceTimeCylinder univ b T) ∧
      V =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ b T] U ∧
      (∀ z ∈ PParabolic.spaceTimeCylinder univ b T, |V z| ≤ M) := by
  first | exact PParabolic.exists_continuous_forced_slab_representative | (apply PParabolic.exists_continuous_forced_slab_representative; all_goals assumption)

end solution_003

end PParabolic

namespace PParabolic.Comparator.Representatives

end PParabolic.Comparator.Representatives

namespace PParabolic

section solution_004

open Set MeasureTheory Filter

open scoped ENNReal Topology

theorem _root_.PParabolic.Comparator.Representatives.exists_continuous_forced_global_representative
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (U f : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hlocal : ∀ a b : ℝ, a < b →
      PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p univ a b U G)
    (heq : ∀ a b : ℝ, a < b →
      PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p univ a b U f G)
    (hf : ∀ a b : ℝ, MemLp f ⊤ (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a b))
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ᵐ z ∂volume, |U z| ≤ M) :
    ∃ V : PParabolic.Space n × ℝ → ℝ,
      Continuous V ∧ V =ᵐ[volume] U ∧ (∀ z, |V z| ≤ M) := by
  first | exact PParabolic.exists_continuous_forced_global_representative | (apply PParabolic.exists_continuous_forced_global_representative; all_goals assumption)

end solution_004

end PParabolic

namespace PParabolic.Comparator.Representatives

end PParabolic.Comparator.Representatives

namespace PParabolic

section solution_005

open Set MeasureTheory Filter

open scoped ENNReal Topology

theorem _root_.PParabolic.Comparator.Representatives.continuous_representative_eq_l1_path_every_slice
    {n : ℕ} (b T : ℝ) (hbt : b < T)
    (V : PParabolic.Space n × ℝ → ℝ)
    (hV : ContinuousOn V (PParabolic.spaceTimeCylinder univ b T))
    (Q : C(Ico b T, Lp ℝ 1 (volume : Measure (PParabolic.Space n))))
    (hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => V (x,t.val)) =ᵐ[volume]
        (Q ⟨t.val,t.property.1.le,t.property.2⟩ : PParabolic.Space n → ℝ)) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.Time b T,
      (fun x => V (x,t.val)) =ᵐ[volume]
        (Q ⟨t.val,t.property.1.le,t.property.2⟩ : PParabolic.Space n → ℝ) := by
  first | exact PParabolic.continuous_representative_eq_l1_path_every_slice | (apply PParabolic.continuous_representative_eq_l1_path_every_slice; all_goals assumption)

end solution_005

end PParabolic

namespace PParabolic.Comparator.Representatives

end PParabolic.Comparator.Representatives

namespace PParabolic

section solution_006

open Set MeasureTheory Filter

open scoped ENNReal Topology

theorem _root_.PParabolic.Comparator.Representatives.continuous_representative_eq_hpath_every_slice
    {n : ℕ} (D : Set (PParabolic.Space n)) (hD : IsOpen D)
    (hbD : Bornology.IsBounded D) (b T : ℝ) (hbt : b < T)
    (V : PParabolic.Space n × ℝ → ℝ)
    (hV : ContinuousOn V (PParabolic.spaceTimeCylinder D b T))
    (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ z ∈ PParabolic.spaceTimeCylinder D b T, |V z| ≤ M)
    (u : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (u.interior t : PParabolic.Space n → ℝ)) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.Time b T,
      (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (u.interior t : PParabolic.Space n → ℝ) := by
  first | exact PParabolic.continuous_representative_eq_hpath_every_slice | (apply PParabolic.continuous_representative_eq_hpath_every_slice; all_goals assumption)

end solution_006

end PParabolic

namespace PParabolic.Comparator.Representatives

end PParabolic.Comparator.Representatives

namespace PParabolic

section solution_007

open Set MeasureTheory Filter

open scoped ENNReal Topology

theorem _root_.PParabolic.Comparator.Representatives.exists_forced_flux_bound_of_energy
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (R : ℝ) (hR : 0 < R) (b T : ℝ) (hbt : b < T),
    let D := PParabolic.euclideanBall (n := n) (4*R)
    let ho := PParabolic.Analysis.isOpen_euclideanBall (n := n) (4*R)
    let hb := PParabolic.Analysis.isBounded_euclideanBall (n := n) (4*R)
    let hp := PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp2
    ∀ (u : PParabolic.FunctionSpaces.Evolution.HPath D b T)
      (f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ),
      (∃ M : ℝ, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
          0 ≤ (u.interior t) x ∧ (u.interior t) x ≤ M) →
      MemLp f ⊤ (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) →
      (∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, 0 ≤ f y) →
      (∃ z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho,
        ∃ d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb,
          PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp u z d ∧
          PParabolic.IsWeakForcedSolution hn p ho hb hp f z d) →
      let S := essSup (fun t : PParabolic.FunctionSpaces.Evolution.Time b T =>
          ∫ x, (u.interior t) x ∂PParabolic.FunctionSpaces.spatialMeasure D)
          (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) +
        ∫ y, f y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T
      (T-b)*S^(p.val-2) ≤ c*R^((n:ℝ)*(p.val-2)+p.val) →
      ∃ (A : PParabolic.Space n × ℝ → ℝ)
        (Gu : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T A Gu ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
          (fun x => A (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
            (u.interior t : PParabolic.Space n → ℝ)) ∧
        Integrable (fun y => ‖Gu y‖^(p.val-1))
          (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (2*R)) b T) ∧
        (∫ y, ‖Gu y‖^(p.val-1)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (2*R)) b T) ≤
          C*(T-b)^(1/((n:ℝ)*(p.val-2)+p.val))*
            S^(1+(p.val-2)/((n:ℝ)*(p.val-2)+p.val)) := by
  first | exact PParabolic.exists_forced_flux_bound_of_energy | (apply PParabolic.exists_forced_flux_bound_of_energy; all_goals assumption)

end solution_007

end PParabolic

namespace PParabolic.Comparator.Representatives

end PParabolic.Comparator.Representatives

namespace PParabolic

section solution_008

open Set MeasureTheory Filter

open scoped ENNReal Topology

theorem _root_.PParabolic.Comparator.Representatives.exists_short_time_growth_bound_of_energy
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val) :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧
    ∀ (b T : ℝ) (hT : 0 < T)
      (U f : PParabolic.Space n × ℝ → ℝ)
      (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      (∀ R : ℝ, 0 < R → PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall R) b (b+T) U G) →
      PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p univ b (b+T) U f G →
      MemLp f ⊤ (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ b (b+T)) →
      (∃ Kf : Set (PParabolic.Space n × ℝ), IsCompact Kf ∧
        ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ b (b+T),
          y ∉ Kf → f y = 0) →
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ b (b+T), 0 ≤ f y) →
      (∃ M : ℝ, ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ b (b+T),
        0 ≤ U y ∧ U y ≤ M) →
    ∀ (Q : C(Ico b (b+T), Lp ℝ 1 (volume : Measure (PParabolic.Space n)))),
      (∀ t : PParabolic.FunctionSpaces.Evolution.Time b (b+T),
        (Q ⟨t.val,t.property.1.le,t.property.2⟩ : PParabolic.Space n → ℝ) =ᵐ[volume]
          (fun x => U (x,t.val))) →
      let ν := (n:ℝ)+p.val/(p.val-2)
      let N₀ := Set.range (fun r : {r : ℝ // 0 < r} =>
        r.val^(-ν) * ∫ x in PParabolic.euclideanBall r.val, Q ⟨b,le_rfl,by linarith⟩ x)
      let FI := Set.range (fun r : {r : ℝ // 0 < r} =>
        r.val^(-ν) * ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
          (PParabolic.euclideanBall r.val) b (b+T))
      BddAbove N₀ → BddAbove FI →
      let B := sSup N₀+sSup FI
      T*B^(p.val-2) ≤ c₀ →
      let A := fun t : PParabolic.FunctionSpaces.Evolution.Time b (b+T) =>
        Set.range (fun r : {r : ℝ // 0 < r} => r.val^(-ν) *
          ∫ x in PParabolic.euclideanBall r.val, Q ⟨t.val,t.property.1.le,t.property.2⟩ x)
      (∀ t, BddAbove (A t)) ∧
      BddAbove (Set.range (fun t => sSup (A t))) ∧
      (∀ t r, r ∈ A t → r ≤ C₀*B) ∧
      sSup (Set.range (fun t => sSup (A t))) ≤ C₀*B := by
  first | exact PParabolic.exists_short_time_growth_bound_of_energy | (apply PParabolic.exists_short_time_growth_bound_of_energy; all_goals assumption)

end solution_008

end PParabolic

namespace PParabolic.Comparator.Representatives

end PParabolic.Comparator.Representatives

namespace PParabolic

section solution_009

open Set MeasureTheory Filter

open scoped ENNReal Topology

theorem _root_.PParabolic.Comparator.Representatives.exists_forced_waiting_representative
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
    ∀ (U f : PParabolic.Space n × ℝ → ℝ)
      (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      (∀ a b : ℝ, a < b →
        PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p univ a b U G) →
      (∀ a b : ℝ, a < b →
        PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p univ a b U f G) →
      MemLp f ⊤ (volume : Measure (PParabolic.Space n × ℝ)) →
      (∃ K : Set (PParabolic.Space n × ℝ), IsCompact K ∧
        ∀ᵐ z ∂volume, z ∉ K → f z = 0) →
      (∀ᵐ z ∂volume, 0 ≤ f z) →
      (∃ M : ℝ, ∀ᵐ z ∂volume, 0 ≤ U z ∧ U z ≤ M) →
      (∀ R : ℝ, 0 < R → ∀ j : ℤ,
        (∫ z, f z ∂((volume.restrict (PParabolic.euclideanBall R)).prod
          (volume.restrict (Icc (-4*(2:ℝ)^(-(j:ℝ))) (-2*(2:ℝ)^(-(j:ℝ))))))) ≤
          ε*R^((n:ℝ)+p.val/(p.val-2))*((2:ℝ)^(-(j:ℝ)))^(-(1/(p.val-2)))) →
      (∃ τ : ℝ, U =ᵐ[volume.restrict (univ ×ˢ Iio τ)] (fun _ => 0)) →
      ∃ V : PParabolic.Space n × ℝ → ℝ,
        Continuous V ∧ V =ᵐ[volume] U ∧ (∀ z, 0 ≤ V z) ∧
        (∀ t : ℝ, t < 0 →
          let A := Set.range (fun r : {r : ℝ // 0 < r} =>
            r.val^(-((n:ℝ)+p.val/(p.val-2))) *
              ∫ x in PParabolic.euclideanBall r.val, V (x,t))
          BddAbove A ∧ sSup A ≤ C*ε*(-t)^(-(1/(p.val-2)))) ∧
        (∀ t : ℝ, t < 0 → V (0,t) = 0) ∧
        (∀ τ : ℝ, τ < 0 →
          f =ᵐ[volume.restrict (univ ×ˢ Ici τ)] (fun _ => 0) → V (0,0) = 0) := by
  first | exact PParabolic.exists_forced_waiting_representative | (apply PParabolic.exists_forced_waiting_representative; all_goals assumption)

end solution_009

end PParabolic

namespace PParabolic.Comparator.Representatives

end PParabolic.Comparator.Representatives
