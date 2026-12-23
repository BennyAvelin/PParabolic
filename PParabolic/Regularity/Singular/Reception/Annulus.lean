/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Singular.Reception.SourceFree
public import PParabolic.Regularity.Singular.Reception.Annulus.Geometry
public import PParabolic.Regularity.Upper.Energy.Terminal
public import PParabolic.Regularity.Singular.Mass.LocalCover
public import PParabolic.Existence.Reaction.IntervalInvariance
namespace Wiener
end Wiener
namespace Wiener.Reception
end Wiener.Reception
namespace Wiener.Reception.Singular
end Wiener.Reception.Singular


/-! The annular height estimate from the original forced energy data and an earlier mass bound in the singular range. -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.Reception.Singular
open Wiener Evolution LocalEnergy Upper.Energy
private theorem annular_joint_bound {n : ℕ}
    (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) 64) (-5) 1) (K : ℝ)
    (hbound : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) 1, t.val ∈ PParabolic.Regularity.Internal.LocalEnergy.Annular.closedOuterTime →
      ∀ᵐ x ∂volume.restrict (PParabolic.Regularity.Internal.LocalEnergy.Annular.closedOuterAnnulus n), |P t x| ≤ K)
    (U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time (-5) 1 → ℝ)
    (hU : AEStronglyMeasurable U (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall 64) (-5) 1))
    (hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (-5) 1,
      (fun x => U (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64)] P.interior t) :
    ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall 64) (-5) 1,
      y.1 ∈ PParabolic.Regularity.Internal.LocalEnergy.Annular.closedOuterAnnulus n → y.2.val ∈ PParabolic.Regularity.Internal.LocalEnergy.Annular.closedOuterTime → |U y| ≤ K := by
  let D := PParabolic.euclideanBall (n := n) 64
  let μ := PParabolic.FunctionSpaces.spatialMeasure D
  let ν := PParabolic.FunctionSpaces.Evolution.timeMeasure (-5) 1
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (PParabolic.Analysis.isBounded_euclideanBall (n := n) 64).measure_lt_top.ne
  have hA : MeasurableSet (PParabolic.Regularity.Internal.LocalEnergy.Annular.closedOuterAnnulus n) :=
    (PParabolic.Regularity.Internal.LocalEnergy.Annular.isCompact_closedOuterAnnulus n).measurableSet
  let V := hU.mk U
  have hUV : U =ᵐ[PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D (-5) 1] V := hU.ae_eq_mk
  have hsections := Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hUV)
  have htime : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ,
      x ∈ PParabolic.Regularity.Internal.LocalEnergy.Annular.closedOuterAnnulus n → t.val ∈ PParabolic.Regularity.Internal.LocalEnergy.Annular.closedOuterTime → |V (x,t)| ≤ K := by
    filter_upwards [hshare,hsections] with t ht he
    by_cases hj : t.val ∈ PParabolic.Regularity.Internal.LocalEnergy.Annular.closedOuterTime
    · have hs : ∀ᵐ x ∂μ, x ∈ PParabolic.Regularity.Internal.LocalEnergy.Annular.closedOuterAnnulus n → |P.interior t x| ≤ K := by
        apply (ae_restrict_iff' hA).mp
        simpa only [μ,D,PParabolic.FunctionSpaces.spatialMeasure,Measure.restrict_restrict hA,
          inter_eq_left.mpr (PParabolic.Regularity.Internal.Reception.Singular.closedOuterAnnulus_subset_ball64 n),PParabolic.FunctionSpaces.Evolution.HPath.interior]
          using hbound (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) hj
      filter_upwards [ht,he,hs] with x hx hex hbx
      intro hxin _
      change U (x,t) = V (x,t) at hex
      rw [← hex,hx]
      exact hbx hxin
    · exact Eventually.of_forall fun _ _ h => (hj h).elim
  have hmeas : MeasurableSet {y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time (-5) 1 |
      y.1 ∈ PParabolic.Regularity.Internal.LocalEnergy.Annular.closedOuterAnnulus n → y.2.val ∈ PParabolic.Regularity.Internal.LocalEnergy.Annular.closedOuterTime → |V y| ≤ K} := by
    simp only [imp_iff_not_or]
    exact (hA.preimage measurable_fst).compl.union
      (((measurableSet_Icc.preimage (measurable_subtype_coe.comp measurable_snd)).compl).union
        (measurableSet_le (continuous_abs.measurable.comp hU.stronglyMeasurable_mk.measurable) measurable_const))
  have hV : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D (-5) 1,
      y.1 ∈ PParabolic.Regularity.Internal.LocalEnergy.Annular.closedOuterAnnulus n → y.2.val ∈ PParabolic.Regularity.Internal.LocalEnergy.Annular.closedOuterTime → |V y| ≤ K :=
    (Measure.ae_prod_iff_ae_ae hmeas).mpr ((Measure.ae_ae_comm hmeas).mpr htime)
  filter_upwards [hV,hUV] with y hy he
  rwa [he]

theorem _root_.PParabolic.Regularity.Internal.Reception.Singular.exists_annular_height_constant :
    ∀ (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (_hpLow : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (_hpHigh : p.val < 2),
    ∃ C : ℝ, 0 < C ∧ ∀ (B : ℝ), 0 ≤ B →
    ∀ (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
      (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) 64) (-5) 1)
      (z : PParabolic.FunctionSpaces.Evolution.Time (-5) 1 → PParabolic.Sobolev p (PParabolic.Analysis.isOpen_euclideanBall 64))
      (d : PParabolic.FunctionSpaces.Evolution.Time (-5) 1 → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p (PParabolic.Analysis.isOpen_euclideanBall 64)
        (PParabolic.Analysis.isBounded_euclideanBall 64))
      (f : PParabolic.Space n × ℝ → ℝ) (Mu Mf : ℝ),
      PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p (PParabolic.Analysis.isOpen_euclideanBall 64) (PParabolic.Analysis.isBounded_euclideanBall 64)
        hp P z d →
      PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p (PParabolic.Analysis.isOpen_euclideanBall 64)
        (PParabolic.Analysis.isBounded_euclideanBall 64) hp (fun y => f (y.1,y.2.val)) z d →
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) 1, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64),
        0 ≤ P t x ∧ P t x ≤ Mu) →
      AEStronglyMeasurable f (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 64) (-5) 1) →
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 64) (-5) 1, 0 ≤ f y ∧ f y ≤ Mf) →
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 64) (-5) 1,
        ¬ (PParabolic.spatialLength y.1 ≤ (9/8:ℝ) ∧ y.2 ∈ Icc (-33/8) (-15/8)) →
          f y = 0) →
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) 1, t.val ∈ Icc (-17/4) (-7/4) →
        (∫ x in PParabolic.euclideanBall 2, P t x) ≤ B) →
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) 1, t.val ∈ PParabolic.Regularity.Internal.LocalEnergy.Annular.closedOuterTime →
        ∀ᵐ x ∂volume.restrict (PParabolic.Regularity.Internal.LocalEnergy.Annular.closedOuterAnnulus n),
          |P t x| ≤ C*(B^(p.val/PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val)+1)) ∧
      (∀ U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time (-5) 1 → ℝ,
        AEStronglyMeasurable U (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall 64) (-5) 1) →
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (-5) 1,
          (fun x => U (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64)] P.interior t) →
        ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall 64) (-5) 1,
          y.1 ∈ PParabolic.Regularity.Internal.LocalEnergy.Annular.closedOuterAnnulus n → y.2.val ∈ PParabolic.Regularity.Internal.LocalEnergy.Annular.closedOuterTime →
            |U y| ≤ C*(B^(p.val/PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val)+1)) := by
  intro n hn p hpLow hpHigh
  obtain ⟨C0,hC0,hsmooth⟩ := PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.exists_terminal_smoothing_constant n hn p hpLow hpHigh
    (1/2) (by norm_num) (by norm_num)
  let δ : ℝ := 1/256
  let R : ℝ := 1/128
  let α : ℝ := δ^(-(n:ℝ)/PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val)
  let β : ℝ := (δ/R^p.val)^(1/(2-p.val))
  have hδ : 0 < δ := by norm_num [δ]
  have hR : 0 < R := by norm_num [R]
  have hα : 0 ≤ α := Real.rpow_nonneg hδ.le _
  have hβ : 0 ≤ β := Real.rpow_nonneg (div_nonneg hδ.le (Real.rpow_nonneg hR.le _)) _
  have hcoef : 0 < α+β+1 := by positivity
  refine ⟨C0*(α+β+1),mul_pos hC0 hcoef,?_⟩
  intro B hB hp P z d f Mu Mf hE heq hP hf hfb hsupport hmass
  let D := PParabolic.euclideanBall (n := n) 64
  let ho := PParabolic.Analysis.isOpen_euclideanBall (n := n) 64
  let hb := PParabolic.Analysis.isBounded_euclideanBall (n := n) 64
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo (-5:ℝ) 1)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D (-5) 1) := inferInstanceAs
    (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure D).prod (volume.restrict (Ioo (-5:ℝ) 1))))
  let F : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time (-5) 1 → ℝ := fun y => f (y.1,y.2.val)
  have hF : AEStronglyMeasurable F (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D (-5) 1) := by
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff (q := (1:ℝ≥0∞))).mpr
      (MemLp.of_bound hf |Mf| (hfb.mono fun y hy =>
        (abs_of_nonneg hy.1).trans_le (hy.2.trans (le_abs_self Mf)))) |>.aestronglyMeasurable
  have hFb : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D (-5) 1, |F y| ≤ |Mf| := by
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mpr
      (hfb.mono fun y hy => (abs_of_nonneg hy.1).trans_le (hy.2.trans (le_abs_self Mf)))
  obtain ⟨u,g,hraw,hshare,hjoint⟩ := PParabolic.Regularity.Internal.Reception.Singular.exists_raw_of_forced_fullEnergy hn p ho hb hp
    (by norm_num : (-5:ℝ)<1) P z d F |Mf| hE heq hF hFb
  have hU : AEStronglyMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time (-5) 1 => u (y.1,y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D (-5) 1) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff.mpr hraw.value_memLp).aestronglyMeasurable
  have hinterval := PParabolic.Existence.Internal.Evolution.ae_spaceTime_interval_of_slices hb P Mu hU
    (hshare.mono fun _ ht => ht.1) (Eventually.of_forall fun t => hP (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
  have hrange : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D (-5) 1, 0 ≤ u y ∧ u y ≤ Mu :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mp hinterval
  have hubound : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D (-5) 1, |u y| ≤ |Mu| :=
    hrange.mono fun _ ht => (abs_of_nonneg ht.1).trans_le (ht.2.trans (le_abs_self Mu))
  let A : Set (PParabolic.Space n) := {x | (9/8:ℝ) < PParabolic.spatialLength x ∧ PParabolic.spatialLength x < (2:ℝ)}
  have hAD : A ⊆ D := by
    intro x hx
    change PParabolic.spatialLength x < 64
    linarith only [hx.2]
  have hsource : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D (-5) 1,
      y.1 ∈ A → y.2.val ∈ Ioo (-17/4) (-7/4) → F y = 0 := by
    have hs : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D (-5) 1,
        ¬ (PParabolic.spatialLength y.1 ≤ (9/8:ℝ) ∧ y.2.val ∈ Icc (-33/8) (-15/8)) → F y = 0 :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mpr hsupport
    filter_upwards [hs] with y hy hx _
    exact hy (fun h => (not_le_of_gt hx.1) h.1)
  have hlocal := PParabolic.Regularity.Internal.Reception.Singular.sourceFree_of_forced_joint hAD (by norm_num : (-5:ℝ)≤ -17/4)
    (by norm_num : (-7/4:ℝ)≤1) u g F hraw hjoint hsource
  have hslices : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) 1, t.val ∈ PParabolic.Regularity.Internal.LocalEnergy.Annular.closedOuterTime →
      ∀ᵐ x ∂volume.restrict (PParabolic.Regularity.Internal.LocalEnergy.Annular.closedOuterAnnulus n),
        |P t x| ≤ (C0*(α+β+1))*(B^(p.val/PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val)+1) := by
    intro t ht
    apply PParabolic.Regularity.Internal.LocalEnergy.Singular.mass_ae_of_physical_ball_neighborhoods _
      (r := (1/256:ℝ)) (by norm_num)
    intro x0 hx0
    have hballA : PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R ⊆ A := PParabolic.Regularity.Internal.Reception.Singular.annular_ball_geometry hx0
    have hballD : PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R ⊆ D := hballA.trans hAD
    have hball2 : PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R ⊆ PParabolic.euclideanBall 2 := fun x hx => (hballA hx).2
    let a : ℝ := t.val-δ
    have haI : a ∈ Icc (-17/4) (-7/4) := by
      constructor <;> dsimp only [a,δ] <;> linarith only [ht.1,ht.2]
    have hab : (-5:ℝ) ≤ a := by linarith only [haI.1]
    have hIba : (-17/4:ℝ) ≤ a := haI.1
    have hc : a+δ = t.val := sub_add_cancel _ _
    have hcT : a+δ ≤ (1:ℝ) := by rw [hc]; exact t.property.2
    have hcI : a+δ ≤ (-7/4:ℝ) := by rw [hc]; linarith only [ht.2]
    let Q := PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath P hab hcT
    have hshareQ : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+δ),
        (fun x => u (x,τ.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] Q.interior τ := by
      exact (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.quasiMeasurePreserving_timeWindowInclusion hab hcT).ae
        (hshare.mono fun _ ht => ht.1)
    have htrace := PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.initial_L1_trace_of_HPath hb (lt_add_of_pos_right a hδ) Q u hshareQ
    let s : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) 1 :=
      PParabolic.Equation.LocalEnergy.Weak.Trace.closedWindowInclusion hab hcT (PParabolic.FunctionSpaces.Evolution.initialTime (lt_add_of_pos_right a hδ))
    have hsval : s.val = a := rfl
    have hmasss : (∫ x in PParabolic.euclideanBall 2, P s x) ≤ B := hmass s (by rw [hsval]; exact haI)
    have hnn : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ P s x := (hP s).mono fun _ hx => hx.1
    have hq : 0 ≤ p.val/PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val :=
      (div_pos p.pos (PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.lambda_pos hpLow)).le
    let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
    have hiD : Integrable (P s : PParabolic.Space n → ℝ) (PParabolic.FunctionSpaces.spatialMeasure D) :=
      (Lp.memLp (P s)).integrable (by norm_num)
    have hnn2 : ∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall (n := n) 2), 0 ≤ P s x :=
      ae_mono (Measure.restrict_mono (by intro x hx; change PParabolic.spatialLength x < 2 at hx; change PParabolic.spatialLength x < 64; linarith only [hx]) le_rfl) hnn
    have hi2 : IntegrableOn (P s : PParabolic.Space n → ℝ) (PParabolic.euclideanBall 2) :=
      hiD.mono_measure (Measure.restrict_mono (by intro x hx; change PParabolic.spatialLength x < 2 at hx; change PParabolic.spatialLength x < 64; linarith only [hx]) le_rfl)
    have hm : (∫ x in PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R, P s x) ≤ B :=
      (integral_mono_measure (Measure.restrict_mono hball2 le_rfl) hnn2 hi2).trans hmasss
    have hm0 : 0 ≤ ∫ x in PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R, P s x :=
      integral_nonneg_of_ae (ae_mono (Measure.restrict_mono hballD le_rfl) hnn)
    have hμ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono hballD
      (show Ioo a (a+δ) ⊆ Ioo (-5:ℝ) 1 from fun _ ht => ⟨hab.trans_lt ht.1,ht.2.trans_le hcT⟩)
    have he := hsmooth D x0 a R δ u g |Mu| (P s) Q hR hδ hballD
      ((PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution.Internal.restrict (h := hlocal) hballA hIba hcI)) (abs_nonneg Mu) (ae_mono hμ hubound)
      (ae_mono hμ (hrange.mono fun _ ht => ht.1))
      (hiD.mono_measure (Measure.restrict_mono hballD le_rfl))
      (PParabolic.Regularity.Internal.LocalEnergy.Upper.Physical.Singular.initial_trace_restrict hballD htrace)
      (hshareQ.mono fun _ ht => ae_mono (Measure.restrict_mono hballD le_rfl) ht)
    have hQt : Q (PParabolic.FunctionSpaces.Evolution.terminalTime (lt_add_of_pos_right a hδ)) = P t := by
      apply congrArg P
      apply Subtype.ext
      exact hc
    rw [hQt] at he
    have hnnball : ∀ᵐ x ∂volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (1/256)), 0 ≤ P t x := by
      have hsub : PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (1/256) ⊆ PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R :=
        by
          intro x hx
          exact hx.trans_le (show (1/256:ℝ) ≤ R by norm_num [R])
      exact ae_mono (Measure.restrict_mono (hsub.trans hballD) le_rfl) ((hP t).mono fun _ hx => hx.1)
    have hradius : (1/2:ℝ)*R = (1/256:ℝ) := by norm_num [R]
    rw [hradius] at he
    filter_upwards [he,hnnball] with x hx hnx
    rw [abs_of_nonneg hnx]
    calc
      _ ≤ C0*(α*(∫ x in PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R, P s x)^(p.val/PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val)+β) := hx
      _ ≤ C0*(α*B^(p.val/PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val)+β) :=
        mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hm0 hm hq) hα) le_rfl) hC0.le
      _ ≤ (C0*(α+β+1))*(B^(p.val/PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val)+1) := by
        have hBp := Real.rpow_nonneg hB (p.val/PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val)
        calc
          _ ≤ C0*((α+β+1)*(B^(p.val/PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val)+1)) := by
            apply mul_le_mul_of_nonneg_left _ hC0.le
            nlinarith only [mul_nonneg hβ hBp,hα,hBp]
          _ = _ := (mul_assoc _ _ _).symm
  exact ⟨hslices,Wiener.Reception.Singular.annular_joint_bound P _ hslices⟩
end Wiener.Reception.Singular
