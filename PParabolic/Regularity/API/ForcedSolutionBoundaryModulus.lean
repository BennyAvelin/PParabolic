/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Elliptic.LocalEnergy.Degenerate.DegenerateContinuity

/-! Uniform continuity up to the closed cylinder boundary for bounded forced solutions. -/

@[expose] public section

open Set MeasureTheory Filter
open scoped Topology ENNReal

/-- Uniform continuity up to the closed cylinder boundary for bounded forced solutions. -/
theorem PParabolic.IsWeakForcedSolution.continuous_closure_uniform_modulus
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (R0 L F M : ℝ) (hR0 : 0 < R0) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ b T : ℝ, (hTL : T-b=L) → (hbt : b<T) →
    ∀ (u f : PParabolic.Space n×ℝ→ℝ) (G : PParabolic.Space n×ℝ→PParabolic.HilbertVec n),
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall R0) b T u G →
      AEStronglyMeasurable f (volume.restrict (PParabolic.euclideanBall R0×ˢIoo b T)) →
      (∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall R0×ˢIoo b T), |f z|≤F) →
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.euclideanBall R0×ˢIoo b T),
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val)
          (volume.restrict (PParabolic.euclideanBall R0×ˢIoo b T)) ∧
        Integrable (fun z=>f z*φ.val z)
          (volume.restrict (PParabolic.euclideanBall R0×ˢIoo b T)) ∧
        (∫ z,PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z ∂volume.restrict
            (PParabolic.euclideanBall R0×ˢIoo b T))=
          ∫ z,f z*φ.val z ∂volume.restrict (PParabolic.euclideanBall R0×ˢIoo b T)) →
      (∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall R0×ˢIoo b T), |u z|≤M) →
      (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R0) b T) →
      (a : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Analysis.isOpen_euclideanBall R0)
        (PParabolic.Analysis.isBounded_euclideanBall R0)) →
      (du : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p (PParabolic.Analysis.isOpen_euclideanBall R0)
        (PParabolic.Analysis.isBounded_euclideanBall R0)) →
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p (PParabolic.Analysis.isOpen_euclideanBall R0)
        (PParabolic.Analysis.isBounded_euclideanBall R0) (PParabolic.Elliptic.LocalEnergy.Degenerate.two_lt_implies_energy_embedding hp)
        (fun x t _=>f (x,t.val)) P a du →
      P (PParabolic.FunctionSpaces.Evolution.initialTime hbt)=0 →
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x=>u (x,t.val))=ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R0)]
          (P.interior t : PParabolic.Space n→ℝ)) →
      ∃ V : (closure (PParabolic.euclideanBall (n:=n) R0)×ˢIcc b T)→ℝ,
        Continuous V ∧
        (∀ q, |V q|≤min (PParabolic.Elliptic.LocalEnergy.Degenerate.ballTorsion p R0 F q.1.1) (F*(q.1.2-b))) ∧
        (∀ q, q.1.1∉PParabolic.euclideanBall R0 ∨ q.1.2=b→V q=0) ∧
        (∀ ε' : ℝ, 0<ε'→∃ δx δt : ℝ, 0<δx∧0<δt∧
          ∀ q : closure (PParabolic.euclideanBall (n:=n) R0)×ˢIcc b T,
            ((∃ y,y∈frontier (PParabolic.euclideanBall (n:=n) R0)∧dist q.1.1 y<δx)∨
              q.1.2-b<δt)→
              |min (PParabolic.Elliptic.LocalEnergy.Degenerate.ballTorsion p R0 F q.1.1) (F*(q.1.2-b))|<ε') ∧
        (∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall R0×ˢIoo b T),
          ∀ hz : z∈PParabolic.euclideanBall R0×ˢIoo b T,
            V ⟨z,⟨subset_closure hz.1,⟨hz.2.1.le,hz.2.2.le⟩⟩⟩=u z) ∧
        ∀ q q' : closure (PParabolic.euclideanBall (n:=n) R0)×ˢIcc b T,
          dist q q'<δ→|V q-V q'|<ε :=
  @PParabolic.IsWeakForcedSolution.Internal.continuous_closure_uniform_modulus n hn p hp R0 L F M hR0
