/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Regularity.Degenerate.Necessity.ForcedFlux
public import PParabolic.Regularity.Degenerate.InteriorContinuity
public import PParabolic.Boundary.Necessity.GrowthShortTime
public import PParabolic.Boundary.Necessity.ForcedWaitingVanishing
public import PParabolic.Equation.API.WeakForcedSolution
public import PParabolic.Regularity.Degenerate.ForcedBallRepresentative
public import PParabolic.Regularity.Degenerate.ForcedFlux.RawProfiles
import PParabolic.Regularity.Continuity.RepresentativeOverlap

/-! Proof of theorem `PParabolic.exists_forced_flux_bound_of_energy`.
The implementation composes the fixed-profile adapters and the existing
continuous-input flux estimate.-/

public section
open Set MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section

set_option linter.unusedVariables false in
/-- (manuscript, `lem:forced-flux`): The constants are fixed before the data, and the
supplied full-energy witnesses are retained through the representative
construction.
-/
theorem PParabolic.Internal.TierB.exists_forced_flux_bound_of_energy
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
          (fun x => A (x, t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
            (u.interior t : PParabolic.Space n → ℝ)) ∧
        Integrable (fun y => ‖Gu y‖^(p.val-1))
          (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (2*R)) b T) ∧
        (∫ y, ‖Gu y‖^(p.val-1)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (2*R)) b T) ≤
          C*(T-b)^(1/((n:ℝ)*(p.val-2)+p.val))*
            S^(1+(p.val-2)/((n:ℝ)*(p.val-2)+p.val)) := by
  classical
  obtain ⟨c, C, hc, hC, hflux⟩ := PParabolic.forcedFlux_bound n hn p hp2
  refine ⟨c, C, hc, hC, ?_⟩
  intro R hR b T hbt
  dsimp only
  intro u f hbound hf hf_nonneg hprofiles hsmall
  obtain ⟨z, d, hfull, hforced⟩ := hprofiles
  let D := PParabolic.euclideanBall (n := n) (4 * R)
  let ho := PParabolic.Analysis.isOpen_euclideanBall (n := n) (4 * R)
  let hb := PParabolic.Analysis.isBounded_euclideanBall (n := n) (4 * R)
  let hp := PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp2
  obtain ⟨A, G, henergy, hprofileShare, hAbound⟩ :=
    _root_.PParabolic.Regularity.Internal.Necessity.exists_raw_profile_of_fullEnergyWitness hn p hp2 ho hb hbt u z d hfull hbound
  have hequation := _root_.PParabolic.Regularity.Internal.Necessity.satisfiesRawForcedEquation_of_profile_sections
    hn p hp2 ho hb hbt u z d hfull f hforced hf hf_nonneg A G henergy hprofileShare
  obtain ⟨hraw, hfhat, hfhat_nonneg⟩ := hequation
  let fhat : PParabolic.Space n × ℝ → ℝ := fun y =>
    if ht : y.2 ∈ Ioo b T then f (y.1, ⟨y.2, ht⟩) else 0
  obtain ⟨M, hAbound⟩ := hAbound
  let M0 := max M 0
  have hM0 : 0 ≤ M0 := le_max_right M 0
  have hAclosed : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T,
      0 ≤ A y ∧ A y ≤ M0 := by
    filter_upwards [hAbound] with y hy
    exact ⟨hy.1, hy.2.trans (le_max_left M 0)⟩
  let Ccyl := PParabolic.spaceTimeCylinder D b T
  have hDopen : IsOpen D := by
    simpa only [D] using PParabolic.Analysis.isOpen_euclideanBall (n := n) (4 * R)
  have hCopen : IsOpen Ccyl := by
    dsimp [Ccyl, PParabolic.spaceTimeCylinder]
    exact hDopen.prod isOpen_Ioo
  have hmeasure :
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T = volume.restrict Ccyl := by
    change (volume.restrict D).prod (volume.restrict (Ioo b T)) =
      volume.restrict (D ×ˢ Ioo b T)
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hAclosed' : ∀ᵐ y ∂volume.restrict Ccyl, 0 ≤ A y ∧ A y ≤ M0 := by
    simpa only [hmeasure] using hAclosed
  have hAabs : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T,
      |A y| ≤ M0 := by
    filter_upwards [hAclosed] with y hy
    exact abs_le.mpr ⟨(neg_nonpos.mpr hM0).trans hy.1, hy.2⟩
  have henergyLocal :=
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.toLocalEnergy henergy
  obtain ⟨V, hVcont, hVA, hVbound⟩ :=
    _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_continuousOn_representative_of_raw_forced_equation hn p hp2
      (show 0 < 4 * R by positivity) hbt hM0
      A fhat G henergyLocal hraw hfhat hAabs
  let U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ :=
    fun y => V (y.1, y.2.val)
  have hpoint := _root_.PParabolic.Regularity.Internal.eqOn_overlap_and_bounds_of_continuous_representatives.2.1
    Ccyl A V 0 M0 hCopen hVcont hVA hAclosed'
  have hVnonneg : ∀ z ∈ Ccyl, 0 ≤ V z := by
    intro y hy
    exact (hpoint y hy).1
  have hUcont : ContinuousOn U (D ×ˢ (Set.univ :
      Set (PParabolic.FunctionSpaces.Evolution.Time b T))) := by
    dsimp [U]
    apply hVcont.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousOn
    intro y hy
    rcases Set.mem_prod.mp hy with ⟨hyD, _⟩
    change (y.1, y.2.val) ∈ D ×ˢ Ioo b T
    exact ⟨hyD, y.2.property⟩
  have hUbound : ∃ M : ℝ, ∀ y : PParabolic.Space n ×
      PParabolic.FunctionSpaces.Evolution.Time b T, y.1 ∈ D → |U y| ≤ M := by
    refine ⟨M0, ?_⟩
    intro y hy
    apply hVbound (y.1, y.2.val)
    exact ⟨hy, y.2.property⟩
  have hUnonneg : ∀ y : PParabolic.Space n ×
      PParabolic.FunctionSpaces.Evolution.Time b T, y.1 ∈ D → 0 ≤ U y := by
    intro y hy
    apply hVnonneg (y.1, y.2.val)
    exact ⟨hy, y.2.property⟩
  have hVA_cyl : V =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T] A := by
    simpa only [hmeasure] using hVA
  have hVA_sub : (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
        V (y.1, y.2.val)) =ᵐ[PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T]
      (fun y => A (y.1, y.2.val)) := by
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff
      (D := D) (b := b) (T := T) (P := fun y => V y = A y)).mpr hVA_cyl
  have hVA_sections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        V (x, t.val) = A (x, t.val) := by
    have hswap := (Measure.measurePreserving_swap
      (μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
      (ν := PParabolic.FunctionSpaces.spatialMeasure D)).quasiMeasurePreserving.ae hVA_sub
    filter_upwards [Measure.ae_ae_of_ae_prod hswap] with t ht
    filter_upwards [ht] with x hx
    simpa only [Prod.swap_prod_mk] using hx
  have hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => U (x, t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (u.interior t : PParabolic.Space n → ℝ) := by
    filter_upwards [hVA_sections, hprofileShare] with t ht hprof
    filter_upwards [ht, hprof.1] with x hx hAx
    exact hx.trans hAx
  have hmass : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (∫ x, U (x, t) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
        ∫ x, (u.interior t) x ∂PParabolic.FunctionSpaces.spatialMeasure D := by
    filter_upwards [hshare] with t ht
    exact integral_congr_ae ht
  have hS :
      essSup (fun t : PParabolic.FunctionSpaces.Evolution.Time b T =>
          ∫ x, U (x, t) ∂PParabolic.FunctionSpaces.spatialMeasure D)
          (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) +
        ∫ y, f y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T =
      essSup (fun t : PParabolic.FunctionSpaces.Evolution.Time b T =>
          ∫ x, (u.interior t) x ∂PParabolic.FunctionSpaces.spatialMeasure D)
          (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) +
        ∫ y, f y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
    rw [essSup_congr_ae hmass]
  have hsmallFlux :
      (T-b)*(essSup (fun t : PParabolic.FunctionSpaces.Evolution.Time b T =>
          ∫ x, U (x, t) ∂PParabolic.FunctionSpaces.spatialMeasure D)
          (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) +
        ∫ y, f y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)^(p.val-2) ≤
        c*R^((n:ℝ)*(p.val-2)+p.val) := by
    rw [hS]
    exact hsmall
  obtain ⟨Aout, Gu, hEout, hAoutU, hgi, hfinal⟩ :=
    hflux R hR b T hbt u U f hUcont hUbound hshare hUnonneg hf hf_nonneg
      ⟨z, d, hfull, hforced⟩ hsmallFlux
  have hAoutUu : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => Aout (x, t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (u.interior t : PParabolic.Space n → ℝ) := by
    filter_upwards [hAoutU, hshare] with t hAU hUu
    exact hAU.trans hUu
  rw [hS] at hfinal
  exact ⟨Aout, Gu, hEout, hAoutUu, hgi, hfinal⟩

end
