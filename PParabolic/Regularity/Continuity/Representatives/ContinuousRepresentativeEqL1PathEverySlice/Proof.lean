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
import PParabolic.FunctionSpaces.TimeDependent.LocalL1Paths

/-! Proof module for `PParabolic.continuous_representative_eq_l1_path_every_slice`. -/

public section
open Set MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section

namespace PParabolic.Internal.TierB

private def b1_l1_restrict {n : ℕ} (D : Set (PParabolic.Space n))
    (u : Lp ℝ 1 (volume : Measure (PParabolic.Space n))) :
    Lp ℝ 1 (PParabolic.FunctionSpaces.spatialMeasure D) :=
  ((Lp.memLp u).restrict D).toLp u

private theorem b1_l1_restrict_lipschitz {n : ℕ} (D : Set (PParabolic.Space n)) :
    LipschitzWith 1 (b1_l1_restrict D) := by
  apply LipschitzWith.of_dist_le_mul
  intro f g
  rw [Lp.dist_def, Lp.dist_def]
  have hf : (b1_l1_restrict D f : PParabolic.Space n → ℝ) =ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure D] (f : PParabolic.Space n → ℝ) :=
    ((Lp.memLp f).restrict D).coeFn_toLp
  have hg : (b1_l1_restrict D g : PParabolic.Space n → ℝ) =ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure D] (g : PParabolic.Space n → ℝ) :=
    ((Lp.memLp g).restrict D).coeFn_toLp
  have hlocal :
      (↑(b1_l1_restrict D f) - ↑(b1_l1_restrict D g) : PParabolic.Space n → ℝ) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => (f : PParabolic.Space n → ℝ) x - g x) := by
    filter_upwards [hf, hg] with x hf hg
    change (b1_l1_restrict D f : PParabolic.Space n → ℝ) x -
      (b1_l1_restrict D g : PParabolic.Space n → ℝ) x = _
    exact congrArg₂ (fun u v : ℝ => u - v) hf hg
  have hfg : MemLp (fun x => (f : PParabolic.Space n → ℝ) x - g x) 1 volume :=
    (Lp.memLp f).sub (Lp.memLp g)
  rw [eLpNorm_congr_ae hlocal]
  have hbound := ENNReal.toReal_mono hfg.eLpNorm_ne_top
    (eLpNorm_restrict_le (fun x => (f : PParabolic.Space n → ℝ) x - g x) 1 volume D)
  convert hbound using 1
  · rw [NNReal.coe_one, one_mul]
    congr 1

private theorem b1_continuous_l1_path_slice_on_ball
    {n : ℕ} {b T a c r : ℝ} (hba : b < a) (hac : a < c)
    (hcT : c < T) (hr : 0 < r)
    (V : PParabolic.Space n × ℝ → ℝ)
    (hV : ContinuousOn V (Set.univ ×ˢ Ioo b T))
    (Q : C(Ico b T, Lp ℝ 1 (volume : Measure (PParabolic.Space n))))
    (hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => V (x,t.val)) =ᵐ[volume]
        (Q ⟨t.val,t.property.1.le,t.property.2⟩ : PParabolic.Space n → ℝ))
    (t : PParabolic.FunctionSpaces.Evolution.Time b T)
    (hat : a < t.val) (htc : t.val < c) :
    (fun x => V (x,t.val)) =ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) r)]
        (Q ⟨t.val,t.property.1.le,t.property.2⟩ : PParabolic.Space n → ℝ) := by
  let D := PParabolic.euclideanBall (n := n) r
  let μ := PParabolic.FunctionSpaces.spatialMeasure D
  obtain ⟨P,hP⟩ := _root_.PParabolic.FunctionSpaces.Internal.Evolution.exists_continuous_l1Path_of_continuousOn_ball_time hba (le_of_lt hac) hcT hr V hV
  let qtime (s : PParabolic.FunctionSpaces.Evolution.ClosedTime a c) : Ico b T :=
    ⟨s.val, hba.le.trans s.property.1, s.property.2.trans_lt hcT⟩
  have hqtime : Continuous qtime := by
    fun_prop
  let qlocal (s : PParabolic.FunctionSpaces.Evolution.ClosedTime a c) : Lp ℝ 1 μ :=
    b1_l1_restrict D (Q (qtime s))
  let clamp (s : PParabolic.FunctionSpaces.Evolution.Time b T) :
      PParabolic.FunctionSpaces.Evolution.ClosedTime a c :=
    ⟨max a (min s.val c), le_max_left _ _,
      max_le (le_of_lt hac) (min_le_right _ _)⟩
  have hclamp : Continuous clamp := by
    exact (continuous_const.max (continuous_subtype_val.min continuous_const)).subtype_mk
      (fun s => ⟨le_max_left _ _, max_le (le_of_lt hac) (min_le_right _ _)⟩)
  let pbar (s : PParabolic.FunctionSpaces.Evolution.Time b T) : Lp ℝ 1 μ :=
    P (clamp s)
  let qbar (s : PParabolic.FunctionSpaces.Evolution.Time b T) : Lp ℝ 1 μ :=
    qlocal (clamp s)
  have hpbar : Continuous pbar := P.continuous.comp hclamp
  have hqbar : Continuous qbar := by
    exact (b1_l1_restrict_lipschitz D).continuous.comp
      (Q.continuous.comp (hqtime.comp hclamp))
  let U : Set (PParabolic.FunctionSpaces.Evolution.Time b T) :=
    {s | s.val ∈ Ioo a c}
  have hU : IsOpen U := by
    dsimp [U]
    exact isOpen_Ioo.preimage continuous_subtype_val
  have hae : pbar =ᵐ[(PParabolic.FunctionSpaces.Evolution.timeMeasure b T).restrict U] qbar := by
    filter_upwards [ae_restrict_of_ae hshare, ae_restrict_mem hU.measurableSet] with s hs hsU
    have hval : (clamp s).val = s.val := by
      simp [clamp, max_eq_right hsU.1.le, min_eq_left hsU.2.le]
    have hqarg : qtime (clamp s) = ⟨s.val, s.property.1.le, s.property.2⟩ := by
      apply Subtype.ext
      exact hval
    apply Lp.ext
    have hPV : (P (clamp s) : PParabolic.Space n → ℝ) =ᵐ[μ]
        (fun x => V (x,s.val)) := by
      simpa only [hval] using hP (clamp s)
    have hVQ : (fun x => V (x,s.val)) =ᵐ[μ]
        (Q ⟨s.val,s.property.1.le,s.property.2⟩ : PParabolic.Space n → ℝ) := by
      exact ae_mono Measure.restrict_le_self hs
    have hQlocal : (qlocal (clamp s) : PParabolic.Space n → ℝ) =ᵐ[μ]
        (Q (qtime (clamp s)) : PParabolic.Space n → ℝ) := by
      exact ((Lp.memLp (Q (qtime (clamp s)))).restrict D).coeFn_toLp
    have hQlocal' : (qlocal (clamp s) : PParabolic.Space n → ℝ) =ᵐ[μ]
        (Q ⟨s.val,s.property.1.le,s.property.2⟩ : PParabolic.Space n → ℝ) := by
      simpa only [hqarg] using hQlocal
    exact hPV.trans (hVQ.trans hQlocal'.symm)
  let : (PParabolic.FunctionSpaces.Evolution.timeMeasure b T).IsOpenPosMeasure :=
    Measure.IsOpenPosMeasure.comap volume isOpen_Ioo.isOpenEmbedding_subtypeVal
  have hpeq : pbar t = qbar t :=
    (Measure.eqOn_open_of_ae_eq hae hU hpbar.continuousOn hqbar.continuousOn) ⟨hat,htc⟩
  let htclosed : PParabolic.FunctionSpaces.Evolution.ClosedTime a c :=
    ⟨t.val, hat.le, htc.le⟩
  have hqtarget : qtime htclosed = ⟨t.val,t.property.1.le,t.property.2⟩ := by
    apply Subtype.ext
    simp [qtime, htclosed]
  have htclamp : clamp t = htclosed := by
    apply Subtype.ext
    simp [clamp, htclosed, max_eq_right hat.le, min_eq_left htc.le]
  have hpaths : P htclosed = qlocal htclosed := by
    simpa only [pbar, qbar, htclamp] using hpeq
  have hPV : (P htclosed : PParabolic.Space n → ℝ) =ᵐ[μ]
      (fun x => V (x,t.val)) := by
    simpa [htclosed] using hP htclosed
  have hPQ : (P htclosed : PParabolic.Space n → ℝ) =ᵐ[μ]
      (qlocal htclosed : PParabolic.Space n → ℝ) := by
    rw [Lp.ext_iff] at hpaths
    exact hpaths
  have hQlocal : (qlocal htclosed : PParabolic.Space n → ℝ) =ᵐ[μ]
      (Q (qtime htclosed) : PParabolic.Space n → ℝ) := by
    exact ((Lp.memLp (Q (qtime htclosed))).restrict D).coeFn_toLp
  apply hPV.symm.trans
  exact hPQ.trans (by simpa only [hqtarget] using hQlocal)

/-- A supplied continuous global L¹ path agrees with the continuous scalar representative on every
interior slice. -/
theorem continuous_representative_eq_l1_path_every_slice
    {n : ℕ} (b T : ℝ) (_hbt : b < T)
    (V : PParabolic.Space n × ℝ → ℝ)
    (hV : ContinuousOn V (PParabolic.spaceTimeCylinder univ b T))
    (Q : C(Ico b T, Lp ℝ 1 (volume : Measure (PParabolic.Space n))))
    (hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => V (x,t.val)) =ᵐ[volume]
        (Q ⟨t.val,t.property.1.le,t.property.2⟩ : PParabolic.Space n → ℝ)) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.Time b T,
      (fun x => V (x,t.val)) =ᵐ[volume]
        (Q ⟨t.val,t.property.1.le,t.property.2⟩ : PParabolic.Space n → ℝ) := by
  have hV' : ContinuousOn V (Set.univ ×ˢ Ioo b T) := by
    simpa [PParabolic.spaceTimeCylinder] using hV
  intro t
  have hlocal (r : ℝ) (hr : 0 < r) :
      (fun x => V (x,t.val)) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) r)]
          (Q ⟨t.val,t.property.1.le,t.property.2⟩ : PParabolic.Space n → ℝ) := by
    obtain ⟨a, hba, hat⟩ := exists_between t.property.1
    obtain ⟨c, htc, hcT⟩ := exists_between t.property.2
    exact b1_continuous_l1_path_slice_on_ball hba (hat.trans htc) hcT hr
      V hV' Q hshare t hat htc
  have hcover (x : PParabolic.Space n) :
      ∃ k : ℕ, x ∈ PParabolic.euclideanBall (n := n) ((k : ℝ) + 1) := by
    obtain ⟨k,hk⟩ := exists_nat_gt (PParabolic.spatialLength x)
    refine ⟨k, ?_⟩
    change PParabolic.spatialLength x < (k : ℝ) + 1
    linarith
  have hglobal : ∀ᵐ x ∂volume, ∀ k : ℕ,
      x ∈ PParabolic.euclideanBall (n := n) ((k : ℝ) + 1) →
        V (x,t.val) = (Q ⟨t.val,t.property.1.le,t.property.2⟩ : PParabolic.Space n → ℝ) x := by
    apply ae_all_iff.mpr
    intro k
    have hball := hlocal ((k : ℝ) + 1) (by positivity)
    have hball' : (fun x => V (x,t.val)) =ᵐ[
        volume.restrict (PParabolic.euclideanBall (n := n) ((k : ℝ) + 1))]
        (Q ⟨t.val,t.property.1.le,t.property.2⟩ : PParabolic.Space n → ℝ) := by
      simpa [PParabolic.FunctionSpaces.spatialMeasure] using hball
    exact (ae_restrict_iff' (PParabolic.Analysis.isOpen_euclideanBall _).measurableSet).mp hball'
  filter_upwards [hglobal] with x hx
  obtain ⟨k,hxk⟩ := hcover x
  exact hx k hxk

end PParabolic.Internal.TierB
end
