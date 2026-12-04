/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
import PParabolic.GeneralReference.Capacity.TimeSlice.CapacityTimeSlice.FutureRawProfile
import PParabolic.Supersolutions.Continuation.ZeroPastPasting
public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.Existence.Evolution.HomogeneousSemigroup
public import PParabolic.GeneralReference.Capacity.TimeSlice.CapacityTimeSlice.ContractionCoherence
import PParabolic.GeneralReference.Capacity.TimeSlice.CapacityTimeSlice.SmoothFuture
public import PParabolic.Analysis.EssentialLowerLimit
import PParabolic.Supersolutions.Capacity.WeakToSuperparabolicLsc
import PParabolic.Equation.Weak.Basic.MeasureAdapters
import PParabolic.Equation.Weak.CarrierAdapters
import PParabolic.Existence.CauchyDirichlet.Uniqueness
import PParabolic.Supersolutions.Continuation.HomogeneousRay
import Mathlib.MeasureTheory.Measure.OpenPos
import PParabolic.Supersolutions.Comparison.TranslationRestriction

/-! Proof-specific pasting and essential lower-limit identities for pure-zero time slices. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open MeasureTheory Filter Set
open PParabolic.FunctionSpaces PParabolic.FunctionSpaces.Evolution
open PParabolic.Internal.TierC
open scoped ENNReal Topology ContDiff

namespace PParabolic.Internal.TierC.CapacityTimeSlice

private theorem finite_path_section_eq_semigroup {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p)
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    (s c : ℝ) (hsc : s < c) (g : PParabolic.FunctionSpaces.ValueLp D.carrier)
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime s c) :
    PParabolic.Equation.Evolution.homogeneousPath hn p hp D s g c hsc t =
      PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D s
        ⟨t.val - s, sub_nonneg.mpr t.property.1⟩ g := by
  let R := s + (t.val - s) + 1
  let τ : Set.Ici (0 : ℝ) := ⟨t.val - s, sub_nonneg.mpr t.property.1⟩
  have hsR : s < R := by dsimp [R]; linarith [t.property.1]
  have htimeR : t.val ≤ R := by dsimp [R]; linarith
  let C := min c R
  have hsC : s < C := lt_min hsc hsR
  have hCt : t.val ≤ C := le_min t.property.2 htimeR
  let tC : PParabolic.FunctionSpaces.Evolution.ClosedTime s C :=
    ⟨t.val, t.property.1, hCt⟩
  let tLarge : PParabolic.FunctionSpaces.Evolution.ClosedTime s c := t
  let tR : PParabolic.FunctionSpaces.Evolution.ClosedTime s R :=
    ⟨t.val, t.property.1, htimeR⟩
  have hCCompat := PParabolic.Equation.Evolution.homogeneousPath_compatible
    hn p hp D s C c hsC (min_le_left _ _) g tC
  have hRCompat := PParabolic.Equation.Evolution.homogeneousPath_compatible
    hn p hp D s C R hsC (min_le_right _ _) g tC
  have hCeq :
      PParabolic.Equation.Evolution.homogeneousPath hn p hp D s g c hsc tLarge =
        PParabolic.Equation.Evolution.homogeneousPath hn p hp D s g C hsC tC := by
    simpa [tC, tLarge] using hCCompat.symm
  have hReq :
      PParabolic.Equation.Evolution.homogeneousPath hn p hp D s g C hsC tC =
        PParabolic.Equation.Evolution.homogeneousPath hn p hp D s g R hsR tR := by
    simpa [tC, tR] using hRCompat
  have hEval :
      PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D s τ g =
        PParabolic.Equation.Evolution.homogeneousPath hn p hp D s g R hsR tR := by
    unfold PParabolic.Equation.Evolution.homogeneousSemigroup
    apply congrArg (PParabolic.Equation.Evolution.homogeneousPath hn p hp D s g R hsR)
    apply Subtype.ext
    dsimp [R, τ]
    ring
  calc
    PParabolic.Equation.Evolution.homogeneousPath hn p hp D s g c hsc tLarge =
        PParabolic.Equation.Evolution.homogeneousPath hn p hp D s g C hsC tC := hCeq
    _ = PParabolic.Equation.Evolution.homogeneousPath hn p hp D s g R hsR tR := hReq
    _ = PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D s τ g := hEval.symm

private theorem zero_past_essLiminf {n : ℕ}
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {b s c : ℝ}
    (hbs : b < s) (hsc : s < c)
    (v : PParabolic.Space n × ℝ → ℝ)
    (hv : ContinuousOn v (closure D ×ˢ Icc s c))
    (hnonneg : ∀ z ∈ D ×ˢ Ioo s c, 0 ≤ v z)
    (x : PParabolic.Space n) (t : ℝ) (hxt : (x,t) ∈ D ×ˢ Ioo b c) :
    PParabolic.essLiminf (D ×ˢ Ioo b c)
      (fun y => if s < y.2 then v y else 0) ⟨(x,t),hxt⟩ =
        ((if s < t then v (x,t) else 0 : ℝ) : EReal) := by
  let U : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo b c
  let J : PParabolic.Space n × ℝ → ℝ := fun y => if s < y.2 then v y else 0
  have hU : IsOpen U := hD.prod isOpen_Ioo
  by_cases hts : t < s
  · have hpast : IsOpen (D ×ˢ Ioo b s) := hD.prod isOpen_Ioo
    have hzPast : (x,t) ∈ D ×ˢ Ioo b s := ⟨hxt.1, hxt.2.1, hts⟩
    have hAt : ContinuousAt J (x,t) := by
      apply (continuousAt_const : ContinuousAt (fun _ : PParabolic.Space n × ℝ => (0 : ℝ)) (x,t)).congr
      filter_upwards [hpast.mem_nhds hzPast] with y hy
      have hnot : ¬ s < y.2 := not_lt_of_ge hy.2.2.le
      simp [J, hnot]
    simpa [U, J] using
      (PParabolic.Analysis.LocalEnergy.Singular.Lower.essLiminf_eq_of_continuousAt
        U hU J ⟨(x,t),hxt⟩ hAt)
  · by_cases hst : s < t
    · have hfuture : IsOpen (D ×ˢ Ioo s c) := hD.prod isOpen_Ioo
      have hzFuture : (x,t) ∈ D ×ˢ Ioo s c := ⟨hxt.1, hst, hxt.2.2⟩
      have hsubset : D ×ˢ Ioo s c ⊆ closure D ×ˢ Icc s c := by
        rintro y ⟨hyD, hys, hyc⟩
        exact ⟨subset_closure hyD, hys.le, hyc.le⟩
      have hvFuture : ContinuousOn v (D ×ˢ Ioo s c) := hv.mono hsubset
      have hAtV : ContinuousAt v (x,t) :=
        (hvFuture (x,t) hzFuture).continuousAt (hfuture.mem_nhds hzFuture)
      have hAt : ContinuousAt J (x,t) := by
        apply hAtV.congr
        filter_upwards [hfuture.mem_nhds hzFuture] with y hy
        simp [J, hy.2.1]
      simpa [U, J] using
        (PParabolic.Analysis.LocalEnergy.Singular.Lower.essLiminf_eq_of_continuousAt
          U hU J ⟨(x,t),hxt⟩ hAt)
    · have hts : t = s := le_antisymm (le_of_not_gt hst) (le_of_not_gt hts)
      subst t
      have hnonnegU : ∀ᵐ y ∂volume.restrict U, 0 ≤ J y := by
        filter_upwards [ae_restrict_mem hU.measurableSet] with y hy
        by_cases hys : s < y.2
        · simpa [J, hys] using hnonneg y ⟨hy.1, hys, hy.2.2⟩
        · simp [J, hys]
      have hlow : (0 : EReal) ≤ PParabolic.essLiminf U J ⟨(x,s),hxt⟩ := by
        have hzero := PParabolic.Analysis.LocalEnergy.Singular.Lower.essLiminf_eq_of_continuousAt
          U hU (fun _ : PParabolic.Space n × ℝ => (0 : ℝ)) ⟨(x,s),hxt⟩ continuousAt_const
        calc
          (0 : EReal) = PParabolic.essLiminf U (fun _ : PParabolic.Space n × ℝ => (0 : ℝ))
              ⟨(x,s),hxt⟩ := hzero.symm
          _ ≤ PParabolic.essLiminf U J ⟨(x,s),hxt⟩ :=
            PParabolic.Analysis.LocalEnergy.Singular.Lower.essLiminf_mono_ae U hnonnegU
              ⟨(x,s),hxt⟩
      have hupp : PParabolic.essLiminf U J ⟨(x,s),hxt⟩ ≤ (0 : EReal) := by
        rw [PParabolic.Analysis.LocalEnergy.Singular.Lower.essLiminf_eq_sSup]
        apply sSup_le
        intro q hq
        by_cases hq0 : q ≤ (0 : EReal)
        · exact hq0
        · have h0q : (0 : EReal) < q := lt_of_not_ge hq0
          rcases hq with ⟨V, hV, hVzero⟩
          obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hV
          obtain ⟨rD, hrD, hballD⟩ := Metric.mem_nhds_iff.mp (hD.mem_nhds hxt.1)
          let δ := min (r / 4) (min ((s - b) / 4) (rD / 2))
          have hδ : 0 < δ := lt_min (by positivity) (lt_min (by linarith [hbs]) (by positivity))
          have hδr : δ ≤ r / 4 := min_le_left _ _
          have hδb : δ ≤ (s - b) / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
          have hδD : δ ≤ rD / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
          let y₀ : PParabolic.Space n × ℝ := (x, s - δ)
          let O := Metric.ball y₀ (δ / 2)
          have hOopen : IsOpen O := Metric.isOpen_ball
          have hOpos : 0 < volume O := Measure.measure_pos_of_mem_nhds volume
            (hOopen.mem_nhds (Metric.mem_ball_self (by positivity)))
          have hOsub : O ⊆ V ∩ U ∩ {y | y.2 < s} := by
            intro y hy
            have hyRadius := Metric.mem_ball.mp hy
            have hfst : dist y.1 x ≤ dist y y₀ := by
              rw [Prod.dist_eq]
              exact le_max_left _ _
            have hsnd : dist y.2 (s - δ) ≤ dist y y₀ := by
              rw [Prod.dist_eq]
              exact le_trans (le_max_right _ _) (le_rfl)
            have hfst' : dist y.1 x < rD := hfst.trans_lt
              (lt_of_lt_of_le hyRadius (by linarith [hδD, hrD]))
            have hsnd' : dist y.2 (s - δ) < δ / 2 := hsnd.trans_lt hyRadius
            have htime := (abs_lt.mp (by simpa [Real.dist_eq] using hsnd'))
            have hballV : y ∈ Metric.ball (x,s) r := by
              rw [Metric.mem_ball]
              calc
                dist y (x,s) ≤ dist y y₀ + dist y₀ (x,s) := dist_triangle _ _ _
                _ < δ / 2 + δ := by
                  have hdist₀ : dist y₀ (x,s) = δ := by
                    dsimp [y₀]
                    rw [dist_prod_same_left, Real.dist_eq]
                    rw [abs_of_neg (by linarith : s - δ - s < 0)]
                    ring
                  rw [hdist₀]
                  linarith [hyRadius]
                _ < r := by linarith [hδr, hr]
            have hxD : y.1 ∈ D := hballD (by
              rw [Metric.mem_ball]
              exact hfst')
            have htimePast : b < y.2 ∧ y.2 < s := by
              constructor
              · have : s - δ - δ / 2 < y.2 := by linarith [htime.1]
                linarith [hδb]
              · linarith [htime.2]
            refine ⟨⟨hball hballV,
              ⟨hxD, ⟨htimePast.1, lt_trans htimePast.2 hsc⟩⟩⟩, htimePast.2⟩
          have hOmeas : MeasurableSet O := hOopen.measurableSet
          have hμO : (volume.restrict U).restrict V O = volume O := by
            rw [Measure.restrict_apply₀ (μ := volume.restrict U)
              (hOmeas.nullMeasurableSet)]
            rw [Set.inter_eq_left.mpr (fun y hy => (hOsub hy).1.1)]
            rw [Measure.restrict_apply hOmeas]
            rw [Set.inter_eq_left.mpr (fun y hy => (hOsub hy).1.2)]
          have hOevent : O ⊆ {y | (J y : EReal) < q} := by
            intro y hy
            have hyPast := (hOsub hy).2
            change y.2 < s at hyPast
            simp [J, not_lt_of_ge hyPast.le]
            exact h0q
          have hcontr :
              ((volume.restrict U).restrict V) O ≤
                ((volume.restrict U).restrict V) {y | (J y : EReal) < q} :=
            measure_mono hOevent
          rw [hVzero] at hcontr
          rw [hμO] at hcontr
          exact False.elim ((not_lt_of_ge hcontr) hOpos)
      simpa [J] using le_antisymm hupp hlow

/-- The same fixed homogeneous path and representatives glue to one comparison-
superparabolic continuous future with literal zero past and seam, identified
pointwise as the essential lower representative. -/

theorem pure_zero_past_glue {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p)
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    {b s c : ℝ} (hbs : b < s) (hsc : s < c)
    (f : PParabolic.Space n → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f)
    (_hsupp : tsupport f ⊆ D.carrier)
    (M : ℝ) (_hM : 0 ≤ M)
    (_hf0 : ∀ x, 0 ≤ f x) (_hfM : ∀ x, f x ≤ M)
    (g : PParabolic.FunctionSpaces.ValueLp D.carrier)
    (hgf : g = ((hf.continuous.memLp_of_hasCompactSupport hc).restrict D.carrier).toLp f)
    (P : PParabolic.FunctionSpaces.Evolution.HPath D.carrier s c)
    (hsol : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
      D.geometry.1 D.geometry.2.2.1 (PParabolic.IsWienerExponent.isEnergyExponent hn p hp) hsc g
      (fun _ _ _ => (0 : ℝ)) P)
    (Z : PParabolic.FunctionSpaces.Evolution.Time s c →
      PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1)
    (hbound : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
      0 ≤ g x ∧ g x ≤ M)
    (V : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hfuture :
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D.carrier s c V G ∧
      PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p D.carrier s c V G ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure s c,
        (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D.carrier]
            (P.interior t : PParabolic.Space n → ℝ) ∧
          (fun x => G (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D.carrier]
            (Z t).gradientLp) ∧
      ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier s c,
        0 ≤ V y ∧ V y ≤ M)
    (v : PParabolic.Space n × ℝ → ℝ)
    (hsmooth :
      ContinuousOn v (closure D.carrier ×ˢ Icc s c) ∧
      PParabolic.IsWeakSolution p (D.carrier ×ˢ Ioo s c) v ∧
      PParabolic.IsSubparabolic p (D.carrier ×ˢ Ioo s c) (fun z => (v z : EReal)) ∧
      (∀ x ∈ closure D.carrier, v (x,s) = f x) ∧
      (∀ x ∈ frontier D.carrier, ∀ t ∈ Icc s c, v (x,t) = 0) ∧
      (∀ z ∈ closure D.carrier ×ˢ Icc s c, 0 ≤ v z ∧ v z ≤ M) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime s c,
        (fun x => v (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D.carrier]
          (PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D s
            ⟨t.val - s, sub_nonneg.mpr t.property.1⟩
            (((hf.continuous.memLp_of_hasCompactSupport hc).restrict D.carrier).toLp f) :
              PParabolic.Space n → ℝ))) :
    PParabolic.IsSuperparabolic p (D.carrier ×ˢ Ioo b c)
      (fun z => ((if s < z.2 then v z else 0 : ℝ) : EReal)) ∧
    (∀ z : D.carrier ×ˢ Ioo b c,
      PParabolic.essLiminf (D.carrier ×ˢ Ioo b c)
        (fun y => if s < y.2 then V y else 0) z =
          ((if s < z.val.2 then v z.val else 0 : ℝ) : EReal)) := by
  classical
  rcases hsmooth with ⟨hvcont,_,_,_,_,hvbounds,hvsections⟩
  rcases hfuture with ⟨henergy,hlocal,hsections,hrawbounds⟩
  have hPg : P (PParabolic.FunctionSpaces.Evolution.initialTime hsc) = g := hsol.1
  have hg0 : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier, 0 ≤ g x :=
    hbound.mono fun _ h => h.1
  have hjump := PParabolic.Supersolutions.isWeakSupersolution_zero_before_trace
    hn p D hbs hsc g P hPg hg0 Z M V G
      ⟨henergy,hlocal,hsections,hrawbounds⟩
  let A : Set (PParabolic.Space n × ℝ) := {y | s < y.2}
  let J : PParabolic.Space n × ℝ → ℝ := A.indicator V
  let H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := A.indicator G
  let W : PParabolic.Space n × ℝ → ℝ := fun y => if s < y.2 then v y else 0
  let U : Set (PParabolic.Space n × ℝ) := D.carrier ×ˢ Ioo b c
  have hU : IsOpen U := D.geometry.1.prod isOpen_Ioo
  have hreaction := PParabolic.Supersolutions.Internal.Continuation.homogeneous_zero_reaction D.carrier s c
  have hcanonical :=
    PParabolic.Equation.Evolution.homogeneousPath_spec hn p hp D s g c hsc
  have hPcanon : P =
      PParabolic.Equation.Evolution.homogeneousPath hn p hp D s g c hsc :=
    PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution.eq
      (PParabolic.IsWienerExponent.isEnergyExponent hn p hp) hsc hreaction hsol hcanonical.1
  have hPsections : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime s c,
      P t = PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D s
        ⟨t.val - s, sub_nonneg.mpr t.property.1⟩ g := by
    intro t
    calc
      P t = PParabolic.Equation.Evolution.homogeneousPath hn p hp D s g c hsc t := by
        exact congrArg (fun Q : PParabolic.FunctionSpaces.Evolution.HPath D.carrier s c => Q t)
          hPcanon
      _ = PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D s
          ⟨t.val - s, sub_nonneg.mpr t.property.1⟩ g :=
        finite_path_section_eq_semigroup hn p hp D s c hsc g t
  have hfutureAE : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier s c,
      V (y.1,y.2.val) = v (y.1,y.2.val) := by
    have htime : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure s c,
        (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D.carrier]
          fun x => v (x,t.val) := by
      filter_upwards [hsections] with t ht
      let t' := PParabolic.FunctionSpaces.Evolution.Time.toClosed t
      have hP := hPsections t'
      have hPae : (P.interior t : PParabolic.Space n → ℝ) =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure D.carrier]
          (PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D s
            ⟨t.val-s, by change 0 ≤ t.val-s; exact sub_nonneg.mpr (le_of_lt t.property.1)⟩
            g) := by
        simpa [t', PParabolic.FunctionSpaces.Evolution.HPath.interior] using
          Lp.ext_iff.mp hP
      have hPae' : (P.interior t : PParabolic.Space n → ℝ) =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure D.carrier]
          (fun x => (PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D s
            ⟨t.val-s, by change 0 ≤ t.val-s; exact sub_nonneg.mpr (le_of_lt t.property.1)⟩
            (((hf.continuous.memLp_of_hasCompactSupport hc).restrict D.carrier).toLp f)) x) := by
        simpa only [hgf] using hPae
      have hvsec := hvsections t'
      filter_upwards [ht.1, hPae', hvsec] with x hxV hxP hxv
      exact hxV.trans (hxP.trans hxv.symm)
    have hmV : AEStronglyMeasurable
        (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time s c =>
          V (y.1,y.2.val))
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier s c) := by
      have hm := henergy.value_memLp.aestronglyMeasurable
      rw [← PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure
        D.carrier s c] at hm
      exact PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime
        s c |>.aestronglyMeasurable_map_iff.mp hm
    have hmW : AEStronglyMeasurable
        (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time s c =>
          v (y.1,y.2.val))
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier s c) := by
      have hQ : IsOpen (D.carrier ×ˢ Ioo s c) := D.geometry.1.prod isOpen_Ioo
      have hsub : D.carrier ×ˢ Ioo s c ⊆ closure D.carrier ×ˢ Icc s c := by
        rintro y ⟨hy,hys,hyc⟩
        exact ⟨subset_closure hy, hys.le, hyc.le⟩
      have hmraw : AEStronglyMeasurable v
          (volume.restrict (D.carrier ×ˢ Ioo s c)) :=
        (hvcont.mono hsub).aestronglyMeasurable hQ.measurableSet
      have hm := hmraw
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hm
      change AEStronglyMeasurable v
        (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier s c) at hm
      have hmap := PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure
        D.carrier s c
      rw [← hmap] at hm
      exact PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime
        s c |>.aestronglyMeasurable_map_iff.mp hm
    let F := hmV.mk (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time s c =>
      V (y.1,y.2.val))
    let Wrep := hmW.mk (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time s c =>
      v (y.1,y.2.val))
    have hFsec : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure s c,
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
          V (x,t.val) = F (x,t) :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hmV.ae_eq_mk
    have hWsec : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure s c,
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
          v (x,t.val) = Wrep (x,t) :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hmW.ae_eq_mk
    have hFWsec : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure s c,
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
          F (x,t) = Wrep (x,t) := by
      filter_upwards [htime,hFsec,hWsec] with t htv hf hw
      filter_upwards [htv,hf,hw] with x htvx hfx hwx
      rw [← hfx, ← hwx]
      exact htvx
    have hmeas : MeasurableSet {y : PParabolic.Space n ×
        PParabolic.FunctionSpaces.Evolution.Time s c | F y = Wrep y} :=
      measurableSet_eq_fun hmV.measurable_mk hmW.measurable_mk
    have hFW := (Measure.ae_prod_iff_ae_ae hmeas).2
      ((Measure.ae_ae_comm hmeas).2 hFWsec)
    have hraw : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier s c,
        V (y.1,y.2.val) = v (y.1,y.2.val) := by
      filter_upwards [hFW,hmV.ae_eq_mk,hmW.ae_eq_mk] with y heq hv hw
      rw [hv,hw]
      exact heq
    exact hraw
  have hjoint : V =ᵐ[volume.restrict (D.carrier ×ˢ Ioo s c)] v := by
    have hjoint' : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier s c,
        V (y.1,y.2.val) = v (y.1,y.2.val) := hfutureAE
    have hcyl : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier s c =
        volume.restrict (D.carrier ×ˢ Ioo s c) := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
        Measure.volume_eq_prod, ← Measure.prod_restrict]
    have hraw := (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff
      (D := D.carrier) (b := s) (T := c)
      (P := fun y => V y = v y)).mp hjoint'
    rw [← hcyl]
    exact hraw
  have hfutureRestrict : (volume.restrict U).restrict A =
      volume.restrict (D.carrier ×ˢ Ioo s c) := by
    have hsets : A ∩ U = D.carrier ×ˢ Ioo s c := by
      ext y
      simp only [U, A, mem_inter_iff, mem_prod, mem_Ioo]
      constructor
      · rintro ⟨hys,⟨hyD,hbt,htc⟩⟩
        exact ⟨hyD,hys,htc⟩
      · rintro ⟨hyD,hys,htc⟩
        exact ⟨hys,⟨hyD,lt_trans hbs hys,htc⟩⟩
    rw [Measure.restrict_restrict (show MeasurableSet A from
      measurableSet_lt measurable_const measurable_snd), hsets]
  have hJae : J =ᵐ[volume.restrict U] W := by
    have hfutureU : ∀ᵐ y ∂(volume.restrict U).restrict A, V y = v y := by
      rw [hfutureRestrict]
      exact hjoint
    have hfutureU' : ∀ᵐ y ∂volume.restrict U, y ∈ A → V y = v y :=
      (ae_restrict_iff' (show MeasurableSet A from
        measurableSet_lt measurable_const measurable_snd)).mp hfutureU
    filter_upwards [hfutureU'] with y hy
    by_cases hys : s < y.2
    · have hVv := hy (by simpa [A] using hys)
      simp [J, W, A, hys, hVv]
    · simp [J, W, A, hys]
  have hweakW : PParabolic.IsWeakSupersolution p U W := by
    apply PParabolic.IsWeakSupersolution.congr_ae_open p U hU J W hjump.2.1
    exact hJae
  have hWnonneg : ∀ y ∈ U, 0 ≤ W y := by
    intro y hy
    by_cases hys : s < y.2
    · simpa [W, hys] using (hvbounds y ⟨subset_closure hy.1, hys.le, hy.2.2.le⟩).1
    · simp [W, hys]
  have hLower : ∀ z ∈ U, ∃ V₀ : Set (PParabolic.Space n × ℝ),
      V₀ ∈ 𝓝 z ∧ ∃ m : ℝ,
        ∀ᵐ y ∂(volume.restrict U).restrict V₀, m ≤ W y := by
    intro z hz
    refine ⟨U, hU.mem_nhds hz, 0, ?_⟩
    filter_upwards [ae_restrict_mem hU.measurableSet] with y hy
    exact hWnonneg y hy
  obtain ⟨vcan,hrep,hcanonicalSuper⟩ :=
    PParabolic.Supersolutions.Internal.Comparison.weak_to_superparabolic_lsc_source
      hn p U hU W hweakW hLower
  have hrepEq : EqOn vcan (fun z => (W z : EReal)) U := by
    intro z hz
    have hess := zero_past_essLiminf D.geometry.1 hbs hsc v hvcont
      (fun y hy => (hvbounds y ⟨subset_closure hy.1, hy.2.1.le, hy.2.2.le⟩).1)
      z.1 z.2 hz
    rw [hrep ⟨z,hz⟩, hess]
  have hsuperW : PParabolic.IsSuperparabolic p U (fun z => (W z : EReal)) :=
    PParabolic.IsSuperparabolic.congr_on hcanonicalSuper hrepEq
  constructor
  · simpa [U, W] using hsuperW
  · intro z
    have hrawAE : (fun y => if s < y.2 then V y else 0) =ᵐ[volume.restrict U] W := by
      filter_upwards [hJae] with y hy
      by_cases hys : s < y.2
      · have hVv : V y = v y := by simpa [J, A, W, hys] using hy
        simpa [W, hys] using hVv
      · simp [W, hys]
    have hrepRaw := PParabolic.Analysis.LocalEnergy.Singular.Lower.essLiminf_congr_ae U
      hrawAE z
    rw [hrepRaw]
    exact zero_past_essLiminf D.geometry.1 hbs hsc v hvcont
      (fun y hy => (hvbounds y ⟨subset_closure hy.1, hy.2.1.le, hy.2.2.le⟩).1)
      z.val.1 z.val.2 z.property

end PParabolic.Internal.TierC.CapacityTimeSlice
