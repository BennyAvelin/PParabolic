/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ForcedFlux.SourceFlux
public import PParabolic.Regularity.Degenerate.ForcedFlux.ReplacementMatch
public import PParabolic.Regularity.Degenerate.ForcedFlux.Recombination
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Wiener.Necessity
theorem _root_.PParabolic.Regularity.Internal.Necessity.exists_forced_flux_difference_decomposition
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (R : ℝ) (_hR : 0 < R) (b T : ℝ) (hbt : b < T),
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
      let S := essSup (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => ∫ x, U (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D)
        (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) + (∫ y, f y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)
      (T-b)*S^(p.val-2) ≤ c*R^((n:ℝ)*(p.val-2)+p.val) →
      let L := (n:ℝ)*(p.val-2)+p.val
      let M := ∫ y, f y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T
      ∃ (v : PParabolic.FunctionSpaces.Evolution.HPath D b T)
        (A V : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
        v (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = u (PParabolic.FunctionSpaces.Evolution.initialTime hbt) ∧
        PParabolic.FunctionSpaces.Internal.Legacy.Evolution.HasLateralAgreement hn p ho hb hp v u ∧
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T A Gu ∧
        PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p D b T V Gv ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
          (fun x => A (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => U (x,t))) ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
          (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
            (PParabolic.FunctionSpaces.Evolution.HPath.interior v t : PParabolic.Space n → ℝ)) ∧
        (∃ H : ℝ, ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T,
          0 ≤ V y ∧ V y ≤ A y ∧ A y-V y ≤ H) ∧
        (∀ᵐ t ∂volume.restrict (Ioo b T), ∃ w : PParabolic.FunctionSpaces.W10pFunction D p.q,
          (fun x => A (x,t)-V (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] w.toW1pFunction.toFun ∧
          (fun x i => (Gu (x,t)-Gv (x,t)) i) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
            w.toW1pFunction.grad) ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T),
          (∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T,
            -(A (y.1,y.2.val)-V (y.1,y.2.val))*
                PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ (y.1,y.2.val) +
              inner ℝ (PParabolic.Equation.pFlux p (Gu (y.1,y.2.val))-PParabolic.Equation.pFlux p (Gv (y.1,y.2.val)))
                (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ (y.1,y.2.val))
              ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) =
            ∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T, f y * (φ : PParabolic.Space n × ℝ → ℝ) (y.1,y.2.val)
              ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
        Integrable f (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧ 0 ≤ M ∧ M ≤ S ∧
        Integrable (fun y => ‖Gu y-Gv y‖^(p.val-1))
          (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ∧
        (∫ y, ‖Gu y-Gv y‖^(p.val-1) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ≤
          C*(T-b)^(1/L)*M^(1+(p.val-2)/L) ∧
        (∫ y, ‖Gu y-Gv y‖^(p.val-1) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (2*R)) b T) ≤
          C*(T-b)^(1/L)*S^(1+(p.val-2)/L) ∧
        (∫ y, ‖Gv y‖^(p.val-1) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (2*R)) b T) ≤
          C*(T-b)^(1/L)*S^(1+(p.val-2)/L) ∧
        Integrable (fun y => ‖Gu y‖^(p.val-1))
          (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (2*R)) b T) ∧
        (∫ y, ‖Gu y‖^(p.val-1) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (2*R)) b T) ≤
          (2:ℝ)^(p.val-2)*
            ((∫ y, ‖Gv y‖^(p.val-1) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (2*R)) b T) +
             (∫ y, ‖Gu y-Gv y‖^(p.val-1) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (2*R)) b T)) ∧
        (∫ y, ‖Gu y‖^(p.val-1) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (2*R)) b T) ≤
          (2:ℝ)^(p.val-1)*C*(T-b)^(1/L)*S^(1+(p.val-2)/L) := by
  obtain ⟨Ci,Cf,hCi,hCf,Hdiff⟩ := PParabolic.Regularity.Internal.Necessity.exists_forced_raw_difference_flux n hn p hp2
  obtain ⟨c,Ch,hc,hCh,Hhom⟩ := PParabolic.homogeneousReplacement_flux n hn p hp2
  let C := Cf+Ch
  have hC : 0 < C := add_pos hCf hCh
  refine ⟨c,C,hc,hC,?_⟩
  intro R hR b T hbt
  dsimp only
  intro u U f hcont hbound hshare hnonneg hf hf0 henergy hsmall
  obtain ⟨v,zu,zv,du,dv,A,V,Gu,Gv,hinit,hlat,hEu,hEv,hequ,heqv,hrawA,hrawV,hweakV,hsA,hsV,hsU,horder,htrace,hjoint,hfi,hM,hMS,hrest⟩ :=
    Hdiff R hR b T hbt u U f hcont hbound hshare hnonneg hf hf0 henergy
  rcases hrest with ⟨_,_,_,_,_,_,_,_,hflux,hfluxbound⟩
  obtain ⟨w,hwinit,hwlat,hwe,W,Gw,hwweak,hwshare,_,_,hwhom⟩ :=
    Hhom R hR b T hbt u U f hcont hbound hshare hnonneg hf hf0 henergy hsmall
  let D := PParabolic.euclideanBall (n := n) (4*R)
  let B := PParabolic.euclideanBall (n := n) (2*R)
  let lam := (n:ℝ)*(p.val-2)+p.val
  let M := ∫ y, f y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T
  let S := essSup (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => ∫ x, U (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)+M
  have hlam : 0 < lam := add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg n) (by linarith)) p.pos
  have heexp : 0 ≤ 1+(p.val-2)/lam := by positivity
  have hS : 0 ≤ S := hM.trans hMS
  have hd : 0 ≤ (T-b)^(1/lam) := Real.rpow_nonneg (sub_pos.mpr hbt).le _
  have hm : 0 ≤ M^(1+(p.val-2)/lam) := Real.rpow_nonneg hM _
  have hs : 0 ≤ S^(1+(p.val-2)/lam) := Real.rpow_nonneg hS _
  have hCfC : Cf ≤ C := le_add_of_nonneg_right hCh.le
  have hChC : Ch ≤ C := le_add_of_nonneg_left hCf.le
  have hfull : (∫ y, ‖Gu y-Gv y‖^(p.val-1) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ≤
      C*(T-b)^(1/lam)*M^(1+(p.val-2)/lam) :=
    hfluxbound.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCfC hd) hm)
  have hBD : B ⊆ D := by
    intro x hx
    change PParabolic.spatialLength x < 4*R
    change PParabolic.spatialLength x < 2*R at hx
    linarith
  have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B b T ≤ PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T :=
    PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono hBD (Subset.refl _)
  have hrestricted : (∫ y, ‖Gu y-Gv y‖^(p.val-1) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B b T) ≤
      C*(T-b)^(1/lam)*S^(1+(p.val-2)/lam) := by
    apply (integral_mono_measure hmeasure (ae_of_all _ (fun y => Real.rpow_nonneg (norm_nonneg _) _)) hflux).trans
    exact hfull.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hM hMS heexp) (mul_nonneg hC.le hd))
  have hsVpath : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (PParabolic.FunctionSpaces.Evolution.HPath.interior v t : PParabolic.Space n → ℝ) := by
    filter_upwards [hsV,hEv.2.2.1] with t ht hP
    exact ht.1.trans hP
  have hmatch := PParabolic.Regularity.Internal.Necessity.homogeneous_replacement_gradient_match hn p R hR b T hbt
    (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp2) u v w ⟨hinit,hlat,zv,dv,hEv,heqv⟩
    ⟨hwinit,hwlat,hwe⟩ V W Gv Gw hrawV hwweak.toHasLocalEnergy hsVpath hwshare
  have hhom : (∫ y, ‖Gv y‖^(p.val-1) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B b T) ≤
      C*(T-b)^(1/lam)*S^(1+(p.val-2)/lam) := by
    have heflux : (fun y => ‖Gv y‖^(p.val-1)) =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B b T]
        (fun y => ‖Gw y‖^(p.val-1)) := by
      filter_upwards [hmatch] with y hy
      exact congrArg (fun z : PParabolic.HilbertVec n => ‖z‖^(p.val-1)) hy
    rw [integral_congr_ae heflux]
    exact hwhom.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hChC hd) hs)
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure B) := isFiniteMeasure_restrict.mpr (PParabolic.Analysis.isBounded_euclideanBall (n := n) (2*R)).measure_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B b T) :=
    inferInstanceAs (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure B).prod (volume.restrict (Ioo b T))))
  have hgv := hrawV.gradient_memLp.mono_measure hmeasure
  have hgvp : Integrable (fun y => ‖Gv y‖^p.val) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B b T) := by
    simpa only [p.q_toReal] using hgv.integrable_norm_rpow (ENNReal.ofReal_pos.mpr p.pos).ne' ENNReal.ofReal_ne_top
  have hgvflux := (PParabolic.Regularity.Internal.Necessity.integral_gradient_flux_le_energy_measure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B b T) p Gv hgvp).1
  obtain ⟨hgu,hrecomb⟩ := PParabolic.Regularity.Internal.Necessity.integral_flux_recombination (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B b T) p hp2 Gu Gv
    (hrawA.gradient_memLp.aestronglyMeasurable.mono_measure hmeasure) hgvflux (hflux.mono_measure hmeasure)
  refine ⟨v,A,V,Gu,Gv,hinit,hlat,hrawA,hweakV,hsU,hsVpath,horder,htrace,hjoint,hfi,hM,hMS,hflux,hfull,hrestricted,hhom,hgu,hrecomb,?_⟩
  apply hrecomb.trans
  calc
    _ ≤ (2:ℝ)^(p.val-2)*(C*(T-b)^(1/lam)*S^(1+(p.val-2)/lam)+C*(T-b)^(1/lam)*S^(1+(p.val-2)/lam)) :=
      mul_le_mul_of_nonneg_left (add_le_add hhom hrestricted) (Real.rpow_nonneg (by norm_num) _)
    _ = _ := by
      have ht : (2:ℝ)^(p.val-1) = (2:ℝ)^(p.val-2)*2 := by
        rw [show p.val-1=(p.val-2)+1 by ring,Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_one]
      rw [ht]
      ring
end Wiener.Necessity
