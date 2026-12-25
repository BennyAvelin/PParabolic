/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ReplacementFlux.ReplacementSmoothingAndEnergy
public import PParabolic.Regularity.Degenerate.ReplacementFlux.RegularizedMoments
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.Necessity
open Evolution

/-- The COMPLETE original data produce the SAME raw replacement with weighted
energy, actual smoothing and the quantitative regularized J1 bound. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.exists_replacement_with_energy_smoothing_and_moments
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val) :
    ∃ C c Cm Cj C1 C2 : ℝ, 0 ≤ C ∧ 0 < c ∧ 0 < Cm ∧ 0 < Cj ∧ 0 < C1 ∧ 0 < C2 ∧ ∀ (R : ℝ) (_hR : 0 < R) (b T : ℝ) (hbt : b < T),
    let D := PParabolic.euclideanBall (n := n) (4*R)
    let ho := PParabolic.Analysis.isOpen_euclideanBall (n := n) (4*R)
    let hb := PParabolic.Analysis.isBounded_euclideanBall (n := n) (4*R)
    let hp := PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp2
    ∀ (u : PParabolic.FunctionSpaces.Evolution.HPath D b T) (U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
      (f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ),
      ContinuousOn U (D ×ˢ Set.univ) →
      (∃ M : ℝ, ∀ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T, y.1 ∈ D → |U y| ≤ M) →
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => U (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (PParabolic.FunctionSpaces.Evolution.HPath.interior u t : PParabolic.Space n → ℝ)) →
      (∀ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T, y.1 ∈ D → 0 ≤ U y) →
      MemLp f ⊤ (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) →
      (∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, 0 ≤ f y) →
      (∃ z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho,
        ∃ d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb,
          PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp u z d ∧
          PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp f z d) →
      ∃ v : PParabolic.FunctionSpaces.Evolution.HPath D b T,
      ∃ z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho,
      ∃ d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb,
      ∃ M : ℝ, 0 ≤ M ∧
        v (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = u (PParabolic.FunctionSpaces.Evolution.initialTime hbt) ∧
        PParabolic.FunctionSpaces.Internal.Legacy.Evolution.HasLateralAgreement hn p ho hb hp v u ∧
        PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp v z d ∧
        PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp (fun _ => 0) z d ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
          0 ≤ (z t).val.fst x ∧ (z t).val.fst x ≤ M) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        0 ≤ PParabolic.FunctionSpaces.Evolution.HPath.interior v t x ∧ PParabolic.FunctionSpaces.Evolution.HPath.interior v t x ≤ U (x,t)) ∧
      ∃ (V0 : PParabolic.Space n × ℝ → ℝ) (G0 : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V0 G0 ∧
        PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p D b T V0 G0 ∧
        Integrable f (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
        (∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, 0 ≤ V0 (y.1,y.2.val) ∧ V0 (y.1,y.2.val) ≤ U y) ∧
        essSup (fun t : ℝ => ∫ x in D, V0 (x,t)) (volume.restrict (Ioo b T)) ≤
          essSup (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => ∫ x, U (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) +
            (∫ y, f y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
          (fun x => V0 (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((z t).val.fst : PParabolic.Space n → ℝ) ∧
          (fun x => G0 (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n)) ∧
      (∀ eps : ℝ, 0 < eps → (T-b)*((essSup (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => ∫ x, U (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) + (∫ y, f y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))+eps*(volume D).toReal)^(p.val-2) ≤ c*R^((n:ℝ)*(p.val-2)+p.val) →
        ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (3*R)) b T,
          V0 y+eps ≤ Cm*(y.2-b)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val))*((essSup (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => ∫ x, U (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) + (∫ y, f y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))+eps*(volume D).toReal)^(p.val/((n:ℝ)*(p.val-2)+p.val))) ∧
      (∀ eps : ℝ, 0 < eps → (T-b)*((essSup (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => ∫ x, U (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) + (∫ y, f y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))+eps*(volume D).toReal)^(p.val-2) ≤ c*R^((n:ℝ)*(p.val-2)+p.val) →
        Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => (y.2.val-b)^(-(1:ℝ)/2)*(V0 (y.1,y.2.val)+eps)^(p.val/2))
          (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (2*R)) b T) ∧
        (∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T, (y.2.val-b)^(-(1:ℝ)/2)*(V0 (y.1,y.2.val)+eps)^(p.val/2)
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (2*R)) b T) ≤
          Cj*((essSup (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => ∫ x, U (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) + (∫ y, f y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))+eps*(volume D).toReal)^(1+p.val*(p.val-2)/(2*((n:ℝ)*(p.val-2)+p.val)))*(T-b)^(p.val/(2*((n:ℝ)*(p.val-2)+p.val)))) ∧
      (∀ eps : ℝ, 0 < eps → (T-b)*((essSup (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => ∫ x, U (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) + (∫ y, f y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))+eps*(volume D).toReal)^(p.val-2) ≤ c*R^((n:ℝ)*(p.val-2)+p.val) →
      let L := (n:ℝ)*(p.val-2)+p.val
      let beta := (p.val-2)/(2*(p.val-1))
      let gamma := 1/(2*(p.val-1))
      (Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => (y.2.val-b)^(gamma-1)*((V0 (y.1,y.2.val)+eps))^(1+beta))
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (3*R)) b T) ∧
       (∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T, (y.2.val-b)^(gamma-1)*((V0 (y.1,y.2.val)+eps))^(1+beta)
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (3*R)) b T) ≤
        C1*((essSup (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => ∫ x, U (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) + (∫ y, f y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))+eps*(volume D).toReal)^(1+p.val*beta/L)*(T-b)^(gamma-(n:ℝ)*beta/L)) ∧
      (Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => (y.2.val-b)^gamma*((V0 (y.1,y.2.val)+eps))^(p.val-1+beta))
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (3*R)) b T) ∧
       (∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T, (y.2.val-b)^gamma*((V0 (y.1,y.2.val)+eps))^(p.val-1+beta)
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (3*R)) b T) ≤
        C2*((essSup (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => ∫ x, U (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) + (∫ y, f y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))+eps*(volume D).toReal)^(1+p.val*(p.val-2+beta)/L)*(T-b)^(1+gamma-(n:ℝ)*(p.val-2+beta)/L))) ∧
      ∀ (beta eps : ℝ) (_hbeta : 0 < beta) (_hbeta1 : beta ≤ 1) (_heps : 0 < eps)
    (chi : PParabolic.Space n → ℝ) (_hchi : ContDiff ℝ (⊤ : ℕ∞) chi)
    (_hcchi : HasCompactSupport chi) (_hschi : tsupport chi ⊆ D)
    (_hchi01 : ∀ x, 0 ≤ chi x ∧ chi x ≤ 1)
    (gamma : ℝ) (_hgamma : 0 < gamma),
      (beta/2)*(∫ τ : PParabolic.FunctionSpaces.Evolution.Time b T, (∫ x, (τ.val-b)^gamma*
        ((V0 (x,τ.val)+eps)^(beta-1)*‖G0 (x,τ.val)‖^p.val*(chi x)^p.val)
        ∂PParabolic.FunctionSpaces.spatialMeasure D) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
      (∫ τ : PParabolic.FunctionSpaces.Evolution.Time b T, (∫ x, (gamma*(τ.val-b)^(gamma-1)*(chi x)^p.val)*
        ((PParabolic.FunctionSpaces.Evolution.HPath.interior v τ x+eps)^(1+beta)/(1+beta)) ∂PParabolic.FunctionSpaces.spatialMeasure D) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) +
      C*(∫ τ : PParabolic.FunctionSpaces.Evolution.Time b T, (∫ x, (τ.val-b)^gamma*beta^(1-p.val)*
        (V0 (x,τ.val)+eps)^(p.val-1+beta)*‖PParabolic.FunctionSpaces.smoothSpatialGradient chi x‖^p.val
        ∂PParabolic.FunctionSpaces.spatialMeasure D) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  obtain ⟨C,cs,Cm,Cj,hC,hcs,hCm,hCj,H⟩ := PParabolic.Regularity.Internal.Necessity.exists_replacement_with_energy_smoothing_and_J1 n hn p hp2
  obtain ⟨cj,C1,C2,hcj,hC1,hC2,Hj⟩ := PParabolic.Regularity.Internal.Necessity.exists_regularized_energy_moment_constants n hn p hp2
  let c0 := min cs cj
  refine ⟨C,c0,Cm,Cj,C1,C2,hC,lt_min hcs hcj,hCm,hCj,hC1,hC2,?_⟩
  intro R hR b T hbt
  dsimp only
  intro u U f hcont hbound hshare hnonneg hf hf0 henergy
  obtain ⟨v,z,d,M,hM,hinit,hlat,hE,heq,hr,horder,V0,G0,hraw,hweak,hfi,hpo,hmass,hs0,hsmoothed,hj1,hweighted⟩ :=
    H R hR b T hbt u U f hcont hbound hshare hnonneg hf hf0 henergy
  have hV := (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.memLp_on_spaceTime hraw.value_memLp).aestronglyMeasurable
  have hsections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (4*R)),
      0 ≤ V0 (x,t.val) ∧ V0 (x,t.val) ≤ M := by
    filter_upwards [hs0,hr] with t ht htr
    filter_upwards [ht.1,htr] with x hx hxr
    rwa [hx]
  have hlo := PParabolic.Regularity.Internal.Necessity.ae_prod_le_of_ae_sections (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (4*R))) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
    (fun _ => 0) (fun y => V0 (y.1,y.2.val)) aestronglyMeasurable_const hV
    (hsections.mono fun _ h => h.mono fun _ k => k.1)
  have hhi := PParabolic.Regularity.Internal.Necessity.ae_prod_le_of_ae_sections (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (4*R))) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
    (fun y => V0 (y.1,y.2.val)) (fun _ => M) hV aestronglyMeasurable_const
    (hsections.mono fun _ h => h.mono fun _ k => k.2)
  have hrange : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (4*R)) b T,
      0 ≤ V0 y ∧ V0 y ≤ M := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mp (hlo.and hhi)
  refine ⟨v,z,d,M,hM,hinit,hlat,hE,heq,hr,horder,V0,G0,hraw,hweak,hfi,hpo,hmass,hs0,?_,?_,?_,hweighted⟩
  · intro eps heps hs
    apply hsmoothed eps heps
    exact hs.trans (mul_le_mul_of_nonneg_right (min_le_left cs cj) (Real.rpow_nonneg hR.le _))
  · intro eps heps hs
    apply hj1 eps heps
    exact hs.trans (mul_le_mul_of_nonneg_right (min_le_left cs cj) (Real.rpow_nonneg hR.le _))
  · intro eps heps hs
    apply Hj R b T M _ hR hbt V0 G0 hraw hweak hrange hmass eps heps
    exact hs.trans (mul_le_mul_of_nonneg_right (min_le_right cs cj) (Real.rpow_nonneg hR.le _))
end Wiener.Necessity
