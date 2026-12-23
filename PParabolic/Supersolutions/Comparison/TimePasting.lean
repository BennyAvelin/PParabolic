/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.EssentialLowerLimit

/-! Essential lower-limit identities for time-pasted profiles.-/

public section
set_option autoImplicit false
noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace PParabolic.Supersolutions.Comparison

/-- (arXiv:2610.26466v1, `lem:capacity-time-slice`): At the seam, the essential lower limit of
the pasted profile equals the value of the continuous old profile when the future
profile dominates it almost everywhere after the seam.
-/
theorem essLiminf_paste_at_seam {n : ℕ}
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) {b T c : ℝ}
    (hbT : b < T) (hTc : T < c)
    (v V : PParabolic.Space n × ℝ → ℝ)
    (hvcont : ContinuousOn v (D ×ˢ Set.Ioo b c))
    (hfuture : ∀ᵐ y ∂volume.restrict (D ×ˢ Set.Ioo T c), v y ≤ V y)
    (x : PParabolic.Space n) (hx : x ∈ D) :
    PParabolic.essLiminf (D ×ˢ Set.Ioo b c)
      (fun y => if T < y.2 then V y else v y)
      ⟨(x, T), hx, hbT, hTc⟩ = (v (x, T) : EReal) := by
  classical
  let U : Set (PParabolic.Space n × ℝ) := D ×ˢ Set.Ioo b c
  let F : Set (PParabolic.Space n × ℝ) := D ×ˢ Set.Ioo T c
  let A : Set (PParabolic.Space n × ℝ) := {y | T < y.2}
  let W : PParabolic.Space n × ℝ → ℝ := fun y => if T < y.2 then V y else v y
  have hU : IsOpen U := hD.prod isOpen_Ioo
  have hA : MeasurableSet A := measurableSet_lt measurable_const measurable_snd
  have hfutureSet : (volume.restrict U).restrict A = volume.restrict F := by
    rw [Measure.restrict_restrict hA]
    congr 1
    ext ⟨y, t⟩
    simp only [U, A, F, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Ioo]
    constructor
    · rintro ⟨hTt, hy, hbt, htc⟩
      exact ⟨hy, hTt, htc⟩
    · rintro ⟨hy, hTt, htc⟩
      exact ⟨hTt, hy, hbT.trans hTt, htc⟩
  have hfutureU : ∀ᵐ y ∂(volume.restrict U).restrict A, v y ≤ V y := by
    rw [hfutureSet]
    exact hfuture
  have hfutureU' : ∀ᵐ y ∂volume.restrict U, y ∈ A → v y ≤ V y :=
    (ae_restrict_iff' hA).mp hfutureU
  have hle : v ≤ᵐ[volume.restrict U] W := by
    filter_upwards [hfutureU'] with y hy
    by_cases hyt : T < y.2
    · simpa [W, hyt] using hy (by simp [A, hyt])
    · simp [W, hyt]
  let z : PParabolic.Space n × ℝ := (x, T)
  have hzU : z ∈ U := ⟨hx, hbT, hTc⟩
  have hAt : ContinuousAt v z :=
    (hvcont z hzU).continuousAt (hU.mem_nhds hzU)
  have hzero : PParabolic.essLiminf U v ⟨z, hzU⟩ = (v z : EReal) :=
    PParabolic.Analysis.LocalEnergy.Singular.Lower.essLiminf_eq_of_continuousAt
      U hU v ⟨z, hzU⟩ hAt
  have hlow : (v z : EReal) ≤ PParabolic.essLiminf U W ⟨z, hzU⟩ := by
    rw [← hzero]
    exact PParabolic.Analysis.LocalEnergy.Singular.Lower.essLiminf_mono_ae
      U hle ⟨z, hzU⟩
  have hupp : PParabolic.essLiminf U W ⟨z, hzU⟩ ≤ (v z : EReal) := by
    rw [PParabolic.Analysis.LocalEnergy.Singular.Lower.essLiminf_eq_sSup]
    apply sSup_le
    intro q hq
    by_cases hqv : q ≤ (v z : EReal)
    · exact hqv
    · have hvq : (v z : EReal) < q := lt_of_not_ge hqv
      obtain ⟨qR, hvqR, hqRq⟩ := EReal.lt_iff_exists_real_btwn.mp hvq
      have hvqR' : v z < qR := EReal.coe_lt_coe_iff.mp hvqR
      obtain ⟨N, hN, hNzero⟩ := hq
      obtain ⟨r, hr, hNr⟩ := Metric.mem_nhds_iff.mp hN
      have hnearV : ∀ᶠ y in 𝓝 z, v y < qR :=
        hAt.eventually (isOpen_Iio.mem_nhds hvqR')
      obtain ⟨rV, hrV, hballV⟩ := Metric.mem_nhds_iff.mp hnearV
      obtain ⟨rD, hrD, hballD⟩ := Metric.mem_nhds_iff.mp (hD.mem_nhds hx)
      let δ := min (r / 4) (min ((T - b) / 4) (min (rD / 2) (rV / 4)))
      have hδ : 0 < δ := by
        dsimp [δ]
        exact lt_min (by positivity)
          (lt_min (by linarith [hbT]) (lt_min (by positivity) (by positivity)))
      have hδr : δ ≤ r / 4 := min_le_left _ _
      have hδrest : δ ≤ min ((T - b) / 4) (min (rD / 2) (rV / 4)) :=
        min_le_right _ _
      have hδb : δ ≤ (T - b) / 4 := le_trans hδrest (min_le_left _ _)
      have hδrest' : δ ≤ min (rD / 2) (rV / 4) :=
        le_trans hδrest (min_le_right _ _)
      have hδD : δ ≤ rD / 2 := le_trans hδrest' (min_le_left _ _)
      have hδV : δ ≤ rV / 4 := le_trans hδrest' (min_le_right _ _)
      let y₀ : PParabolic.Space n × ℝ := (x, T - δ)
      let O : Set (PParabolic.Space n × ℝ) := Metric.ball y₀ (δ / 2)
      have hOopen : IsOpen O := Metric.isOpen_ball
      have hOpos : 0 < volume O := Measure.measure_pos_of_mem_nhds volume
        (hOopen.mem_nhds (Metric.mem_ball_self (by positivity)))
      have hdist₀ : dist y₀ z = δ := by
        dsimp [y₀, z]
        rw [dist_prod_same_left, Real.dist_eq]
        rw [abs_of_neg (by linarith : T - δ - T < 0)]
        ring
      have hOsub : O ⊆ N ∩ (U ∩ ({y | y.2 < T} ∩ {y | v y < qR})) := by
        intro y hy
        have hyRadius : dist y y₀ < δ / 2 := Metric.mem_ball.mp hy
        have hfst : dist y.1 x ≤ dist y y₀ := by
          rw [Prod.dist_eq]
          exact le_max_left _ _
        have hsnd : dist y.2 (T - δ) ≤ dist y y₀ := by
          rw [Prod.dist_eq]
          exact le_trans (le_max_right _ _) le_rfl
        have hfst' : dist y.1 x < rD := hfst.trans_lt
          (lt_of_lt_of_le hyRadius (by linarith [hδD, hrD]))
        have hballN : y ∈ Metric.ball z r := by
          rw [Metric.mem_ball]
          calc
            dist y z ≤ dist y y₀ + dist y₀ z := dist_triangle _ _ _
            _ < δ / 2 + δ := by rw [hdist₀]; linarith [hyRadius]
            _ < r := by linarith [hδr, hr]
        have hyN : y ∈ N := hNr hballN
        have hyD : y.1 ∈ D := hballD (Metric.mem_ball.mpr hfst')
        have hsnd' : dist y.2 (T - δ) < δ / 2 := hsnd.trans_lt hyRadius
        have htimeAbs : |y.2 - (T - δ)| < δ / 2 := by
          simpa only [Real.dist_eq] using hsnd'
        rcases abs_lt.mp htimeAbs with ⟨hlo, hhi⟩
        have hyPast : b < y.2 := by nlinarith [hδb]
        have hyBefore : y.2 < T := by linarith
        have hyNearV : dist y z < rV := by
          calc
            dist y z ≤ dist y y₀ + dist y₀ z := dist_triangle _ _ _
            _ < δ / 2 + δ := by rw [hdist₀]; linarith [hyRadius]
            _ < rV := by linarith [hδV, hrV]
        have hyV : v y < qR := hballV (Metric.mem_ball.mpr hyNearV)
        exact ⟨hyN, ⟨⟨hyD, hyPast, hyBefore.trans hTc⟩, ⟨hyBefore, hyV⟩⟩⟩
      have hOmeas : MeasurableSet O := hOopen.measurableSet
      have hμO : ((volume.restrict U).restrict N) O = volume O := by
        rw [Measure.restrict_apply₀ (μ := volume.restrict U) hOmeas.nullMeasurableSet]
        rw [Set.inter_eq_left.mpr (fun y hy => (hOsub hy).1)]
        rw [Measure.restrict_apply hOmeas]
        rw [Set.inter_eq_left.mpr (fun y hy => (hOsub hy).2.1)]
      have hOevent : O ⊆ {y | (W y : EReal) < q} := by
        intro y hy
        have hyPast := (hOsub hy).2.2.1
        change y.2 < T at hyPast
        have hyV := (hOsub hy).2.2.2
        change v y < qR at hyV
        have hnot : ¬ T < y.2 := not_lt.mpr (le_of_lt hyPast)
        change (W y : EReal) < q
        have hWv : W y = v y := by simp [W, hnot]
        rw [hWv]
        exact (EReal.coe_lt_coe_iff.mpr hyV).trans hqRq
      have hcontr : ((volume.restrict U).restrict N) O ≤
          ((volume.restrict U).restrict N) {y | (W y : EReal) < q} :=
        measure_mono hOevent
      rw [hNzero, hμO] at hcontr
      exact False.elim ((not_lt_of_ge hcontr) hOpos)
  simpa [U, W, z] using le_antisymm hupp hlow

/-- (arXiv:2610.26466v1, `lem:capacity-time-slice`): Before the jump, the pasted function has
the old continuous canonical representative.
-/
theorem essLiminf_paste_before_seam {n : ℕ}
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) {b T c : ℝ}
    (v V : PParabolic.Space n × ℝ → ℝ)
    (hvcont : ContinuousOn v (D ×ˢ Set.Ioo b c))
    (x : PParabolic.Space n) (t : ℝ) (hxt : (x, t) ∈ D ×ˢ Set.Ioo b c)
    (ht : t < T) :
    PParabolic.essLiminf (D ×ˢ Set.Ioo b c)
      (fun y => if T < y.2 then V y else v y) ⟨(x, t), hxt⟩ = (v (x, t) : EReal) := by
  let U : Set (PParabolic.Space n × ℝ) := D ×ˢ Set.Ioo b c
  let W : PParabolic.Space n × ℝ → ℝ := fun y => if T < y.2 then V y else v y
  have hU : IsOpen U := hD.prod isOpen_Ioo
  have hPast : IsOpen (D ×ˢ Set.Ioo b T) := hD.prod isOpen_Ioo
  have hzPast : (x, t) ∈ D ×ˢ Set.Ioo b T :=
    ⟨hxt.1, hxt.2.1, ht⟩
  have hvAt : ContinuousAt v (x, t) :=
    (hvcont (x, t) hxt).continuousAt (hU.mem_nhds hxt)
  have hAt : ContinuousAt W (x, t) := by
    apply hvAt.congr
    filter_upwards [hPast.mem_nhds hzPast] with y hy
    simp [W, not_lt_of_ge hy.2.2.le]
  have hTnot : ¬ T < t := not_lt_of_ge ht.le
  simpa [U, W, hTnot] using
    (PParabolic.Analysis.LocalEnergy.Singular.Lower.essLiminf_eq_of_continuousAt
      U hU W ⟨(x, t), hxt⟩ hAt)


end PParabolic.Supersolutions.Comparison
