/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.Equation.Coefficient.Weak
import PParabolic.Coefficient.Regularity.SingularPositivity
meta import Batteries.Tactic.OpenPrivate
import PParabolic.Regularity.Continuity.General.RegularityBackEnd
import PParabolic.Regularity.Continuity.RepresentativeOverlap
import PParabolic.Regularity.Continuity.ZeroSetPoincareOnCube
import Mathlib.Data.Nat.Nth

/-! # Uniform interior Hölder regularity for structural homogeneous solutions

The two Wiener ranges supply positivity on the forward receiving window.
The fixed-top contraction then gives shrinking almost-everywhere intervals
on metric balls about all points of the open domain.
-/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace

namespace PParabolic.Coefficient.Internal

open Coefficient.Continuity (cube)
open Coefficient.Continuity
open FunctionSpaces (spatialMeasure)
open Equation.LocalEnergy.Weak (HasEnergyOn cylinderMeasure)
open Regularity.Internal.LocalEnergy.Degenerate
  (measureToPointBackwardCube_open_compact measureToPointBackwardRadius
    measureToPointBackwardLevel measureToPointBackwardCylinder
    measureToPointBackwardNestedCylinder measureToPointBackwardLowSet)
open Regularity.Internal (dr64ReceiverTarget dr64ReceiverLargeRegion dr64ReceiverRegion)

section DegenerateReceiver

open scoped ContDiff

-- Use the structural energy proofs at their all-exponent hypotheses.
/-- In the normalized forward window of `subsec:coefficient-equivalences` (forthcoming revision of
arXiv:2610.26466), a small low set on the product cylinder gives the floor on a countable cover by
backward receivers. The local tests retain their actual cutoffs. -/
private theorem exists_normalized_forward_receiver (n : ℕ) (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ δ > 0, ∀ (U : Set (Space n × ℝ)) (A : StructureOperator n) [IsPStructure p ν Λ A]
      (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
      let Q := spaceTimeCylinder (Metric.ball (0 : Space n) 4) 1 8
      Q ⊆ U → _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A U u G →
      (∀ᵐ z ∂volume.restrict Q, 0 ≤ u z) →
      volume (Q ∩ {z | u z ≤ 1}) < ENNReal.ofReal δ →
      (∃ I : Set (dr64ReceiverTarget n), I.Countable ∧
        dr64ReceiverTarget n ⊆ ⋃ q ∈ I, dr64ReceiverRegion p q ∧
        ∀ q ∈ I, closure (dr64ReceiverLargeRegion p q) ⊆ U ∧
          ∀ᵐ z ∂volume.restrict (dr64ReceiverRegion p q), (1/2:ℝ) ≤ u z) ∧
      ∀ᵐ z ∂volume.restrict (dr64ReceiverTarget n), (1/2:ℝ) ≤ u z := by
  obtain ⟨β, hβ, _, htest⟩ :=
    Coefficient.Internal.exists_backward_lower_iteration_on_backward n hn p hν hΛ (1/2) 1
      (by norm_num) (by norm_num) one_pos
  let r := min (1/4:ℝ) (4^(-1/p.val))
  have hr : 0 < r := by dsimp only [r]; positivity
  let δ := β*((2*r)^n*r^p.val)
  refine ⟨δ, by dsimp only [δ]; positivity, ?_⟩
  intro U A _ u G Q hQU hu hnon hsmall
  let R (q : dr64ReceiverTarget n) := dr64ReceiverRegion p q
  let L (q : dr64ReceiverTarget n) := dr64ReceiverLargeRegion p q
  let top (q : dr64ReceiverTarget n) := min (q.val.2+r^p.val*(3/4)^p.val/2) ((q.val.2+8)/2)
  have hcub := Regularity.Internal.dr64_coordinate_cube_eq_ball_export (n := n) 4 (by norm_num)
  have hgeom (q : dr64ReceiverTarget n) :
      closure (L q) ⊆ Q ∧ q.val ∈ R q := by
    obtain ⟨_, _, _, _, _, hcl, hpoint⟩ :=
      Regularity.Internal.dr64_step1_claim5_receiver_geometry p hp q.val.1 q.val.2
        q.property.1 q.property.2
    exact ⟨by simpa only [L, dr64ReceiverLargeRegion, r, hcub, Q, spaceTimeCylinder] using hcl,
      hpoint⟩
  have hopen (q : dr64ReceiverTarget n) : IsOpen (R q) := by
    apply (measureToPointBackwardCube_open_compact q.val.1 (show 0 < 3*r/4 by positivity)).1.prod isOpen_Ioo
  have hlocals (q : dr64ReceiverTarget n) :
      closure (L q) ⊆ U ∧ ∀ᵐ z ∂volume.restrict (R q), (1/2:ℝ) ≤ u z := by
    have hcl := (hgeom q).1.trans hQU
    have hsub := subset_closure.trans (hgeom q).1
    have hvol : volume (L q) = ENNReal.ofReal ((2*r)^n*r^p.val) :=
      Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder_volume
        p q.val.1 (top q) hr.le
    have hlow :
        measureToPointBackwardLowSet q.val.1 (top q) r p u 0 1 (1/2) 0 ⊆ Q ∩ {z | u z ≤ 1} := by
      intro z hz
      have hrad : measureToPointBackwardRadius 0 = 1 := by norm_num [measureToPointBackwardRadius]
      have hlev : measureToPointBackwardLevel 0 1 (1/2) 0 = 1 := by norm_num [measureToPointBackwardLevel]
      change z ∈ measureToPointBackwardNestedCylinder q.val.1 (top q) r p 0 ∧
        u z < measureToPointBackwardLevel 0 1 (1/2) 0 at hz
      simp only [measureToPointBackwardNestedCylinder, hrad, mul_one, hlev] at hz
      exact ⟨hsub hz.1, hz.2.le⟩
    have hb :
        volume (measureToPointBackwardLowSet q.val.1 (top q) r p u 0 1 (1/2) 0) ≤
          ENNReal.ofReal β * volume (measureToPointBackwardNestedCylinder q.val.1 (top q) r p 0) := by
      have hrad : measureToPointBackwardRadius 0 = 1 := by norm_num [measureToPointBackwardRadius]
      have heq : measureToPointBackwardNestedCylinder q.val.1 (top q) r p 0 = L q := by
        simp only [measureToPointBackwardNestedCylinder, L, dr64ReceiverLargeRegion, r, top, hrad,
          mul_one, measureToPointBackwardCylinder]
      rw [heq, hvol, ← ENNReal.ofReal_mul hβ.le]
      exact (measure_mono hlow).trans hsmall.le
    refine ⟨hcl, ?_⟩
    simpa only [R, dr64ReceiverRegion, top, r, zero_add, mul_one] using
      htest A U hu.1.isOpen q.val.1 (top q) r 0 hr hcl u G hu
        (ae_mono (Measure.restrict_mono hsub le_rfl) hnon) hb
  have hcover : dr64ReceiverTarget n ⊆ ⋃ q, R q := fun z hz =>
    mem_iUnion.mpr ⟨⟨z,hz⟩, (hgeom ⟨z,hz⟩).2⟩
  obtain ⟨I, hI, hcov⟩ := (HereditarilyLindelofSpace.isLindelof (dr64ReceiverTarget n)).elim_countable_subcover
    R hopen hcover
  have hAE := (ae_restrict_biUnion_iff (μ := volume) R hI
    (fun z => (1/2:ℝ) ≤ u z)).mpr (fun q _ => (hlocals q).2)
  exact ⟨⟨I,hI,hcov,fun q _ => hlocals q⟩, ae_mono (Measure.restrict_mono hcov le_rfl) hAE⟩

/-- A compact exhaustion of the top of the forward window in
`subsec:coefficient-equivalences` (forthcoming revision of arXiv:2610.26466). -/
private theorem exists_forward_time_exhaustion {S : ℝ} (hS : 0 < S) :
    ∃ b : ℕ → ℝ, Monotone b ∧ (∀ j, S/8 < b j ∧ b j < S) ∧
      (⋃ j, Ioo (S/8) (b j)) = Ioo (S/8) S := by
  let b (j : ℕ) := S - S/2*(1/((j:ℝ)+1))
  have hb (j : ℕ) : S/8 < b j ∧ b j < S := by
    have hden : 1 ≤ (j:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
    have hpos : 0 < 1/((j:ℝ)+1) := by positivity
    have hle : 1/((j:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).2 hden
    dsimp only [b]
    exact ⟨by nlinarith only [hS, mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ S/2)],
      sub_lt_self _ (mul_pos (by positivity) hpos)⟩
  have hm : Monotone b := by
    intro i j hij
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le
      (by positivity) (by exact_mod_cast Nat.succ_le_succ hij)) (by positivity)) _
  have ht : Tendsto b atTop (𝓝 S) := by
    simpa only [b, mul_zero, sub_zero] using
      (tendsto_const_nhds (x := S)).sub (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (S/2))
  refine ⟨b,hm,hb,?_⟩
  ext t
  constructor
  · intro ht
    obtain ⟨i,hi⟩ := mem_iUnion.mp ht
    exact ⟨hi.1,hi.2.trans (hb i).2⟩
  · intro h
    obtain ⟨i,hi⟩ := (ht.eventually (lt_mem_nhds h.2)).exists
    exact mem_iUnion.mpr ⟨i,h.1,hi⟩

/-- The spatial zero-set inequality on strict slices of the forward receiver in
`subsec:coefficient-equivalences` (forthcoming revision of arXiv:2610.26466). The cap uses the same
gradient as the raw energy. -/
private theorem strict_slice_band_bound {n : ℕ} (hn : 2 ≤ n) {p : Exponent} {a b k β L : ℝ}
    (hk : 0 < k) (hkL : k ≤ L) (hβ : 0 < β) (hβ1 : β ≤ 1)
    {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hE : HasEnergyOn p (Metric.ball 0 4) a b u G)
    (hfrac : ∀ᵐ t ∂volume.restrict (Ioo a b),
      β*(volume (Metric.ball (0 : Space n) 4)).toReal ≤
        (volume {x | x ∈ Metric.ball (0 : Space n) 4 ∧ L < u (x,t)}).toReal) :
    ∀ᵐ t ∂volume.restrict (Ioo a b),
      (k/2)*(volume.restrict (Metric.ball (0 : Space n) 4)).real {x | u (x,t) ≤ k/2} ≤
        (8*(1+β⁻¹)*(n:ℝ)) * ∫ x in {x | k/2 < u (x,t) ∧ u (x,t) < k}, ‖G (x,t)‖
          ∂volume.restrict (Metric.ball (0 : Space n) 4) := by
  have hcub := Regularity.Internal.dr64_coordinate_cube_eq_ball_export (n := n) 4 (by norm_num)
  rw [← hcub] at hE hfrac ⊢
  let D : Set (Space n) := {x | ∀ i, |x i| < 4}
  let μ := volume.restrict D
  have hDo : IsOpen D := by change IsOpen {x : Space n | ∀ i, |x i| < 4}; rw [hcub]; exact Metric.isOpen_ball
  have hDb : Bornology.IsBounded D := by
    change Bornology.IsBounded {x : Space n | ∀ i, |x i| < 4}
    rw [hcub]
    exact Metric.isBounded_ball
  have hD : MeasurableSet D := hDo.measurableSet
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  open Equation.Internal.LocalEnergy.Weak in
  let v : Space n × ℝ → ℝ := fun z => cappedPositivePart (k/2) (k-u z)
  let H : Space n × ℝ → HilbertVec n := fun z => if k/2 < u z ∧ u z < k then -G z else 0
  have hC : HasEnergyOn p D a b v H := by
    simpa only [v,H,show k-k/2 = k/2 by ring] using
      HasEnergyOn.Internal.capped_lower hE hDo hDb k (k/2) (by positivity)
  filter_upwards [hfrac, Analysis.Internal.ae_memLp_sections p hE.value_memLp,
    Analysis.Internal.ae_memLp_sections p hE.gradient_memLp, hC.weakGradient,
    Analysis.Internal.ae_memLp_sections p hC.value_memLp, Analysis.Internal.ae_memLp_sections p hC.gradient_memLp]
    with t ht hu hG hgrad hv hH
  let w := fun x => u (x,t)
  let w₀ := hu.aestronglyMeasurable.mk w
  have hw₀ : Measurable w₀ := hu.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hw : w =ᵐ[μ] w₀ := hu.aestronglyMeasurable.ae_eq_mk
  let E := {x | x ∈ D ∧ L < w₀ x}
  have hEm : MeasurableSet E := hD.inter (measurableSet_lt measurable_const hw₀)
  have hED : E ⊆ D := fun _ hx => hx.1
  have hvol : volume {x | x ∈ D ∧ L < w x} = volume E := by
    apply measure_congr
    filter_upwards [(ae_restrict_iff' hD).mp hw] with x hx
    change (x ∈ D ∧ L < w x) ↔ (x ∈ D ∧ L < w₀ x)
    by_cases h : x ∈ D
    · rw [hx h]
    · simp only [h, false_and]
  have hsize : β*(volume D).toReal ≤ (volume E).toReal := hvol ▸ ht
  let f : FunctionSpaces.Internal.W11Function D :=
    { toFun := fun x => v (x,t)
      grad := fun x => (H (x,t)).toVec
      memLp := hv.mono_exponent p.q_one_lt.le
      gradMemLp := fun i => (hH.eval_piLp i).mono_exponent p.q_one_lt.le
      hasWeakGradient := hgrad }
  have hzero : ∀ᵐ x ∂volume.restrict E, f x = 0 := by
    filter_upwards [ae_mono (Measure.restrict_mono hED le_rfl) hw, ae_restrict_mem hEm]
      with x hx hxE
    have hw' : L < w x := hx.symm ▸ hxE.2
    change min (k/2) (max (k-w x) 0) = 0
    rw [max_eq_right (sub_nonpos.mpr (hkL.trans hw'.le)), min_eq_right (by positivity)]
  have hP : (∫ x, |v (x,t)| ∂μ) ≤
      8*(1+β⁻¹)*∑ i : Fin n, ∫ x, |H (x,t) i| ∂μ := by
    have := Regularity.Internal.dr6_1_zero_set_poincare (by omega : 1 ≤ n) (by norm_num : (0:ℝ)<4)
      hβ hβ1 f E hEm hED hsize hzero
    simpa only [f, D, μ, HilbertVec.toVec,
      show (2:ℝ)*4 = 8 by norm_num] using this
  let low := {x | w x ≤ k/2}
  let band := {x | k/2 < w x ∧ w x < k}
  have hmLow : NullMeasurableSet low μ := nullMeasurableSet_le hu.aemeasurable aemeasurable_const
  have hmBand : NullMeasurableSet band μ :=
    (nullMeasurableSet_lt aemeasurable_const hu.aemeasurable).inter
      (nullMeasurableSet_lt hu.aemeasurable aemeasurable_const)
  have hg1 := hG.integrable p.q_one_lt.le
  have hv1 := hv.integrable p.q_one_lt.le
  have hlow : (k/2)*μ.real low ≤ ∫ x, |v (x,t)| ∂μ := by
    calc
      _ = ∫ x in low, k/2 ∂μ := by
        rw [integral_const, measureReal_restrict_apply_univ, smul_eq_mul, mul_comm]
      _ = ∫ x, low.indicator (fun _ => k/2) x ∂μ := (integral_indicator₀ hmLow).symm
      _ ≤ _ := integral_mono ((integrable_const _).indicator₀ hmLow) hv1.abs (fun x => by
        by_cases hx : x ∈ low
        · rw [indicator_of_mem hx]
          change k/2 ≤ |min (k/2) (max (k-w x) 0)|
          rw [min_eq_left (le_max_of_le_left (by change w x ≤ k/2 at hx; linarith)),
            abs_of_nonneg (by positivity)]
        · rw [indicator_of_notMem hx]
          exact abs_nonneg _)
  have hcoord (i : Fin n) : (∫ x, |H (x,t) i| ∂μ) ≤ ∫ x in band, ‖G (x,t)‖ ∂μ := by
    rw [← integral_indicator₀ hmBand]
    apply integral_mono ((hH.eval_piLp i).integrable p.q_one_lt.le).abs (hg1.norm.indicator₀ hmBand)
    intro x
    by_cases hx : x ∈ band
    · rw [indicator_of_mem hx]
      have h := PiLp.norm_apply_le (G (x,t)) i
      change k/2 < u (x,t) ∧ u (x,t) < k at hx
      simpa only [H, if_pos hx, PiLp.neg_apply, abs_neg, Real.norm_eq_abs] using h
    · rw [indicator_of_notMem hx]
      change ¬ (k/2 < u (x,t) ∧ u (x,t) < k) at hx
      simp only [H, if_neg hx, PiLp.zero_apply, abs_zero, le_rfl]
  refine hlow.trans (hP.trans ?_)
  calc
    _ ≤ 8*(1+β⁻¹)*∑ _i : Fin n, (∫ x in band, ‖G (x,t)‖ ∂μ) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hcoord i) (by positivity)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Uniform forward truncated-gradient energy, with a spatial collar and a time collar before the
receiving window of `subsec:coefficient-equivalences` (forthcoming revision of arXiv:2610.26466). -/
private theorem exists_forward_band_energy (n : ℕ) (hn : 2 ≤ n) (p : Exponent)
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ C > 0, ∀ (S k : ℝ), 0 < S → 0 < k → k^2 ≤ k^p.val*S →
      ∀ (U : Set (Space n × ℝ)) (A : StructureOperator n) [IsPStructure p ν Λ A]
        (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
        let Q := spaceTimeCylinder (Metric.ball (0 : Space n) 16) 0 S
        let W := spaceTimeCylinder (Metric.ball (0 : Space n) 4) (S/8) S
        Q ⊆ U → _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A U u G →
        (∀ᵐ z ∂volume.restrict Q, 0 ≤ u z) →
        let g := fun z => ‖Coefficient.Internal.deficitGradient k u G z‖^p.val
        Integrable g (volume.restrict W) ∧ ∫ z in W, g z ≤ C*k^p.val*S := by
  obtain ⟨C, hC, henergy⟩ := Coefficient.Internal.exists_deficit_energy_after n hn p hν hΛ
  obtain ⟨η,B,hB,hη,hcη,hsη,hη01,hηone,hgrad⟩ := Coefficient.Internal.exists_cube_cutoff (n := n)
    (r := 4) (R := 8) (by norm_num) (by norm_num)
  let D := Metric.ball (0 : Space n) 8
  let V := (volume D).toReal
  have hDf : volume D ≠ ⊤ := Metric.isBounded_ball.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hDf
  have hV : 0 < V := ENNReal.toReal_pos (Metric.measure_ball_pos volume _ (by norm_num)).ne' hDf
  let C₁ := C*(1+B^p.val)*V
  refine ⟨C₁, by dsimp only [C₁]; positivity, ?_⟩
  intro S k hS hk hkS U A _ u G Q W hQU hu hnon g
  obtain ⟨b,hbMon,hb,hbUnion⟩ := exists_forward_time_exhaustion hS
  let D₄ := Metric.ball (0 : Space n) 4
  let a := S/16
  let c := S/8
  let f := fun z => ‖Coefficient.Internal.deficitGradient k u G z‖ₑ^p.val
  have hDcl : closure D ⊆ Metric.ball (0 : Space n) 16 :=
    Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball (by norm_num))
  have hac : a < c := by dsimp only [a,c]; linarith
  have ha : 0 < a := by dsimp only [a]; positivity
  have hbound (j : ℕ) : ∫⁻ z in spaceTimeCylinder D₄ c (b j), f z ≤
      ENNReal.ofReal (C₁*k^p.val*S) := by
    let t := b j
    have hct : c < t := (hb j).1
    have htS : t < S := (hb j).2
    have hQt : closure D ×ˢ Icc a t ⊆ Q := by
      exact Set.prod_mono hDcl (fun r hr => ⟨ha.trans_le hr.1, hr.2.trans_lt htS⟩)
    have hsub : spaceTimeCylinder D a t ⊆ Q :=
      (Set.prod_mono subset_closure Ioo_subset_Icc_self).trans hQt
    have hsup := hu.restrict (Metric.isOpen_ball.prod isOpen_Ioo) (hsub.trans hQU)
    have hE := hu.1.rawEnergy.2.2 D Metric.isOpen_ball Metric.isBounded_ball.isCompact_closure
      a t (hac.trans hct) (hQt.trans hQU)
    have hW : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D a t), 0 ≤ Coefficient.Internal.deficit k u z ∧ Coefficient.Internal.deficit k u z ≤ k := by
      filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) hnon] with z hz
      exact ⟨le_max_right _ _, max_le (sub_le_self _ hz) hk.le⟩
    have hnon' : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D a t), 0 ≤ u z :=
      ae_mono (Measure.restrict_mono hsub le_rfl) hnon
    have he := henergy A D a c t k k u G η Metric.isOpen_ball Metric.isBounded_ball hac hct
      hsup hE (by rwa [sub_self])
      hη hcη hsη hη01 hk.le
    have hden : 0 < c-a := sub_pos.mpr hac
    let μx := spatialMeasure D
    let μt := volume.restrict (Ioo a c)
    have hWac : ∀ᵐ z ∂μx.prod μt, 0 ≤ Coefficient.Internal.deficit k u z ∧ Coefficient.Internal.deficit k u z ≤ k := by
      rw [show μx.prod μt = volume.restrict (spaceTimeCylinder D a c) from Measure.prod_restrict _ _]
      exact ae_mono (Measure.restrict_mono (Set.prod_mono subset_rfl (Ioo_subset_Ioo_right hct.le)) le_rfl) hW
    have hswap : MeasurePreserving Prod.swap (μt.prod μx) (μx.prod μt) := Measure.measurePreserving_swap
    have hWslice := Measure.ae_ae_of_ae_prod (hswap.quasiMeasurePreserving.ae hWac)
    have hA : (∫⁻ s in Ioo a c, Coefficient.Internal.weightedSliceMoment p D η (Coefficient.Internal.deficit k u) s) ≤
        ENNReal.ofReal (c-a)*(ENNReal.ofReal (k^2)*volume D) := by
      calc
        _ ≤ ∫⁻ _s in Ioo a c, ENNReal.ofReal (k^2)*volume D := by
          apply lintegral_mono_ae
          filter_upwards [hWslice] with s hs
          calc
            _ ≤ ∫⁻ _x, ENNReal.ofReal (k^2) ∂μx := by
              apply lintegral_mono_ae
              filter_upwards [hs] with x hx
              have hh : ‖η x‖ₑ ≤ 1 := by
                rw [Real.enorm_eq_ofReal (hη01 x).1]
                exact ENNReal.ofReal_le_one.mpr (hη01 x).2
              change 0 ≤ Coefficient.Internal.deficit k u (x,s) ∧ Coefficient.Internal.deficit k u (x,s) ≤ k at hx
              change ‖Coefficient.Internal.deficit k u (x,s)‖ₑ^(2:ℝ) * ‖η x‖ₑ^p.val ≤ _
              rw [Real.enorm_eq_ofReal hx.1, ENNReal.rpow_two, ← ENNReal.ofReal_pow hx.1]
              exact (mul_le_of_le_one_right' (ENNReal.rpow_le_one hh p.pos.le)).trans
                (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hx.1 hx.2 2))
            _ = _ := by simp only [lintegral_const, μx, spatialMeasure, Measure.restrict_apply_univ]
        _ = _ := by simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]; ac_rfl
    have hInit : (ENNReal.ofReal (c-a))⁻¹ *
        (∫⁻ s in Ioo a c, Coefficient.Internal.weightedSliceMoment p D η (Coefficient.Internal.deficit k u) s) ≤
        ENNReal.ofReal (k^p.val*S*V) := by
      have hh := mul_le_mul' (a := (ENNReal.ofReal (c-a))⁻¹) le_rfl hA
      rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hden).ne'
        ENNReal.ofReal_ne_top, one_mul, ← ENNReal.ofReal_toReal hDf,
        ← ENNReal.ofReal_mul (sq_nonneg k)] at hh
      exact hh.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hkS hV.le))
    have hVt : volume (spaceTimeCylinder D a t) ≤ ENNReal.ofReal (V*S) := by
      change ((volume : Measure (Space n)).prod (volume : Measure ℝ)) (D ×ˢ Ioo a t) ≤ _
      rw [Measure.prod_prod, Real.volume_Ioo, ← ENNReal.ofReal_toReal hDf,
        ← ENNReal.ofReal_mul hV.le]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by linarith) hV.le)
    have hErr : Coefficient.Internal.cutoffError p D a t ⟨η, hη⟩ (Coefficient.Internal.deficit k u) ≤ ENNReal.ofReal (k^p.val*B^p.val*V*S) := by
      calc
        _ ≤ ∫⁻ _z in spaceTimeCylinder D a t, ENNReal.ofReal (k^p.val*B^p.val) := by
          apply lintegral_mono_ae
          filter_upwards [hW] with z hz
          rw [Real.enorm_eq_ofReal hz.1, ← ofReal_norm,
            ENNReal.ofReal_rpow_of_nonneg hz.1 p.pos.le,
            ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) p.pos.le,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg hz.1 _)]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul
            (Real.rpow_le_rpow hz.1 hz.2 p.pos.le)
            (Real.rpow_le_rpow (norm_nonneg _) (hgrad z.1) p.pos.le)
            (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg hk.le _))
        _ ≤ _ := by
          rw [lintegral_const, Measure.restrict_apply_univ]
          exact (mul_le_mul' le_rfl hVt).trans_eq (by
            rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ k^p.val*B^p.val)]
            congr 1; ring)
    have hgradBound : Coefficient.Internal.weightedGradientMoment p D c t η (Coefficient.Internal.deficitGradient k u G) ≤
        ENNReal.ofReal (C₁*k^p.val*S) := by
      refine le_add_self.trans (he.trans ((mul_le_mul' le_rfl (add_le_add hInit hErr)).trans_eq ?_))
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hC.le]
      congr 1
      dsimp only [C₁]
      ring
    apply le_trans _ hgradBound
    have hsub₄ : spaceTimeCylinder D₄ c t ⊆ spaceTimeCylinder D c t :=
      Set.prod_mono (Metric.ball_subset_ball (by norm_num)) subset_rfl
    have heq : ∫⁻ z in spaceTimeCylinder D₄ c t, f z =
        ∫⁻ z in spaceTimeCylinder D₄ c t, ‖η z.1‖ₑ^p.val * f z := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) (s := spaceTimeCylinder D₄ c t)
        (Metric.isOpen_ball.measurableSet.prod measurableSet_Ioo)] with z hz
      rw [hηone z.1 hz.1, enorm_one, ENNReal.one_rpow, one_mul]
    rw [heq]
    exact lintegral_mono_set hsub₄
  have hUnion : (⋃ j, spaceTimeCylinder D₄ c (b j)) = W := by
    change (⋃ j, D₄ ×ˢ Ioo c (b j)) = D₄ ×ˢ Ioo c S
    rw [← prod_iUnion, hbUnion]
  have hmon : Monotone (fun j => spaceTimeCylinder D₄ c (b j)) :=
    fun i j hij => Set.prod_mono subset_rfl (Ioo_subset_Ioo_right (hbMon hij))
  have hfin : ∫⁻ z in W, f z ≤ ENNReal.ofReal (C₁*k^p.val*S) := by
    rw [← hUnion, setLIntegral_iUnion_of_directed _ hmon.directed_le]
    exact iSup_le hbound
  have hWU : W ⊆ U := (Set.prod_mono (Metric.ball_subset_ball (by norm_num : (4:ℝ) ≤ 16))
    (Ioo_subset_Ioo_left (by positivity : 0 ≤ S/8))).trans hQU
  have hraw := (hu.restrict (Metric.isOpen_ball.prod isOpen_Ioo) hWU).1.rawEnergy
  have hGm : AEStronglyMeasurable (Coefficient.Internal.deficitGradient k u G) (volume.restrict W) := by
    have hs := nullMeasurableSet_lt hraw.1.aemeasurable (aemeasurable_const (b := k))
    apply (hraw.2.1.neg.indicator₀ hs).congr
    exact Eventually.of_forall fun z => by
      by_cases hz : u z < k <;> simp [Coefficient.Internal.deficitGradient, hz, Pi.neg_apply]
  have hfg : (fun z => ENNReal.ofReal (g z)) = f := by
    funext z
    dsimp only [g,f]
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) p.pos.le]
  have hg0 : ∀ᵐ z ∂volume.restrict W, 0 ≤ g z := Eventually.of_forall fun z =>
    Real.rpow_nonneg (norm_nonneg _) _
  have hgi : Integrable g (volume.restrict W) :=
    ⟨(continuous_id.rpow_const (fun _ => Or.inr p.pos.le)).comp_aestronglyMeasurable hGm.norm, (hasFiniteIntegral_iff_ofReal hg0).mpr
      (by rw [hfg]; exact hfin.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hgi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hg0 hgi.1, hfg]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hfin).trans_eq (ENNReal.toReal_ofReal (by positivity))

/-- Structural strict-band energy and the forward product low-set bound of
`subsec:coefficient-equivalences` (forthcoming revision of arXiv:2610.26466). All levels use the
original gradient. -/
private theorem exists_forward_strict_band_low_set (n : ℕ) (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ)
    (β : ℝ) (hβ : 0 < β) (hβ1 : β ≤ 1) :
    ∃ C > 0, ∀ (m : ℕ), 1 ≤ m → ∀ L₀ : ℝ, 0 < L₀ →
      let k := L₀/(2:ℝ)^m
      let S := 8*k^(2-p.val)
      let D := Metric.ball (0 : Space n) 4
      let Q := spaceTimeCylinder (Metric.ball (0 : Space n) 16) 0 S
      let W := spaceTimeCylinder D (S/8) S
      ∀ (U : Set (Space n × ℝ)) (A : StructureOperator n) [IsPStructure p ν Λ A]
        (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
        Q ⊆ U → _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A U u G →
        (∀ᵐ z ∂volume.restrict Q, 0 ≤ u z) →
        (∀ᵐ t ∂volume.restrict (Ioo 0 S), β*(volume D).toReal ≤
          (volume {x | x ∈ D ∧ L₀ < u (x,t)}).toReal) →
        (∀ j < m, let l := L₀/(2:ℝ)^j
          let B := {z | l/2 < u z ∧ u z < l}
          Integrable (fun z => ‖G z‖^p.val) ((volume.restrict W).restrict B) ∧
          (∫ z in B, ‖G z‖^p.val ∂volume.restrict W) ≤ C*l^p.val*S) ∧
        volume (W ∩ {z | u z ≤ k}) ≤ ENNReal.ofReal (C*S*(m:ℝ)^(-((p.val-1)/p.val))) := by
  obtain ⟨C₀,hC₀,henergy⟩ := exists_forward_band_energy n hn p hν hΛ
  let D := Metric.ball (0 : Space n) 4
  let V := (volume D).toReal
  have hDf : volume D ≠ ⊤ := Metric.isBounded_ball.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hDf
  have hV : 0 < V := ENNReal.toReal_pos (Metric.measure_ball_pos volume _ (by norm_num)).ne' hDf
  let H := 8*(1+β⁻¹)*(n:ℝ)
  let E := 8*C₀/(7*V)
  let K := (2*H)^(p.val/(p.val-1))*E^(1/(p.val-1))
  let C₁ := V*(1+(K*2)^((p.val-1)/p.val))
  have hH : 0 < H := by dsimp only [H]; positivity
  have hE : 0 < E := by dsimp only [E]; positivity
  have hC₁ : 0 < C₁ := by dsimp only [C₁,K]; positivity
  refine ⟨C₀+C₁, add_pos hC₀ hC₁, ?_⟩
  intro m hm L₀ hL₀ k S D' Q W U A _ u G hQU hu hnon hfrac
  have hS : 0 < S := by dsimp only [S,k]; positivity
  have hSdef : S = 8*(L₀/(2:ℝ)^m)^(2-p.val) := rfl
  have hDcl : closure D ⊆ Metric.ball (0 : Space n) 16 :=
    Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball (by norm_num))
  have hDW : W ⊆ Q := Set.prod_mono (subset_closure.trans hDcl)
    (Ioo_subset_Ioo_left (by positivity : 0 ≤ S/8))
  have hraw := (hu.restrict (Metric.isOpen_ball.prod isOpen_Ioo) (hDW.trans hQU)).1.rawEnergy
  have hnonW := ae_mono (Measure.restrict_mono hDW le_rfl) hnon
  have hvol : (volume.restrict W).real univ = V*(7/8)*S := by
    change (volume.restrict (spaceTimeCylinder D (S/8) S)).real univ = _
    rw [← show cylinderMeasure D (S/8) S = volume.restrict (spaceTimeCylinder D (S/8) S)
      from Measure.prod_restrict _ _]
    rw [Measure.real, Regularity.Internal.dr64_cylinderMeasure_univ_export,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith : 0 ≤ S-S/8)]
    change V*(S-S/8) = _
    ring
  have hEb (j : ℕ) (hj : j < m) :
      let l := L₀/(2:ℝ)^j
      Integrable (fun z => ‖Coefficient.Internal.deficitGradient l u G z‖^p.val) (volume.restrict W) ∧
        (∫ z in W, ‖Coefficient.Internal.deficitGradient l u G z‖^p.val) ≤ C₀*l^p.val*S := by
    have hh := (Regularity.Internal.dr64_level_scale_export p.val L₀ hp hL₀ j m hj.le).2.2
    exact henergy S (L₀/(2:ℝ)^j) hS (by positivity) (by rwa [Real.rpow_two] at hh)
      U A u G hQU hu hnon
  have hSlice (j : ℕ) (_hj : j < m) :
      let l := L₀/(2:ℝ)^j
      ∀ᵐ t ∂volume.restrict (Ioo (S/8) S),
        (l/2)*(spatialMeasure D).real {x | u (x,t) < L₀/(2:ℝ)^(j+1)} ≤
          H * ∫ x in {x | L₀/(2:ℝ)^(j+1) ≤ u (x,t) ∧ u (x,t) < l}, ‖G (x,t)‖ ∂spatialMeasure D := by
    let l := L₀/(2:ℝ)^j
    have hl : 0 < l := by dsimp only [l]; positivity
    have hlL : l ≤ L₀ := div_le_self hL₀.le (one_le_pow₀ (by norm_num))
    have hhalf : L₀/(2:ℝ)^(j+1) = l/2 := by rw [pow_succ, ← div_div]
    obtain ⟨b,_,hb,huni⟩ := exists_forward_time_exhaustion hS
    rw [← huni, ae_restrict_iUnion_iff]
    intro i
    have htSub : Icc (S/8) (b i) ⊆ Ioo (0:ℝ) S := fun t ht =>
      ⟨(by positivity : 0 < S/8).trans_le ht.1, ht.2.trans_lt (hb i).2⟩
    have hloc : closure D ×ˢ Icc (S/8) (b i) ⊆ U := (Set.prod_mono hDcl htSub).trans hQU
    let : IsFiniteMeasure (volume.restrict (Ioo (S/8) (b i))) :=
      isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
    have hEn := hu.1.rawEnergy.2.2 D Metric.isOpen_ball Metric.isBounded_ball.isCompact_closure
      (S/8) (b i) (hb i).1 hloc
    have hfrac' := ae_mono (Measure.restrict_mono (Ioo_subset_Ioo (by positivity : 0 ≤ S/8)
      (hb i).2.le) le_rfl) hfrac
    filter_upwards [strict_slice_band_bound hn hl hlL hβ hβ1 hEn hfrac',
      Analysis.Internal.ae_memLp_sections p hEn.gradient_memLp] with t ht htG
    change (l/2)*(volume.restrict D).real {x | u (x,t) < L₀/(2:ℝ)^(j+1)} ≤ _
    rw [hhalf]
    have hLow : (volume.restrict D).real {x | u (x,t) < l/2} ≤
        (volume.restrict D).real {x | u (x,t) ≤ l/2} :=
      measureReal_mono (fun x (hx : u (x,t) < l/2) => hx.le) (measure_ne_top _ _)
    refine (mul_le_mul_of_nonneg_left hLow (by positivity)).trans (ht.trans ?_)
    exact mul_le_mul_of_nonneg_left (setIntegral_mono_set (htG.norm.integrable p.q_one_lt.le).integrableOn
      (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall fun x (hx : l/2 < u (x,t) ∧ u (x,t) < l) => ⟨hx.1.le,hx.2⟩)) hH.le
  have hmass (j : ℕ) (hj : j < m) :
      let l := L₀/(2:ℝ)^j
      Integrable (fun z => ‖if u z < l then -G z else 0‖^p.val) (volume.restrict W) ∧
        (∫ z in W, ‖if u z < l then -G z else 0‖^p.val) ≤
          E*l^p.val*(volume.restrict W).real univ := by
    let l := L₀/(2:ℝ)^j
    obtain ⟨hi,hb⟩ := hEb j hj
    refine ⟨hi, hb.trans_eq ?_⟩
    rw [hvol]
    dsimp only [E]
    field_simp [hV.ne']
  have hlow := Regularity.Internal.dr64_step1_claim3c_displayed_bound
    (by omega : 1 ≤ n) hp m hm L₀ H E S hL₀ hH hE hSdef u G hraw hnonW hSlice hmass
  refine ⟨?_, ?_⟩
  · intro j hj l B
    obtain ⟨hi, hb⟩ := hEb j hj
    have heq : ∀ᵐ z ∂(volume.restrict W).restrict B,
        ‖Coefficient.Internal.deficitGradient l u G z‖^p.val = ‖G z‖^p.val := by
      have hB : NullMeasurableSet B (volume.restrict W) :=
        (nullMeasurableSet_lt aemeasurable_const hraw.1.aemeasurable).inter
          (nullMeasurableSet_lt hraw.1.aemeasurable aemeasurable_const)
      filter_upwards [ae_restrict_mem₀ hB] with z hz
      have hz' : u z < l := hz.2
      simp only [Coefficient.Internal.deficitGradient, if_pos hz', norm_neg]
    refine ⟨(hi.mono_measure Measure.restrict_le_self).congr heq, ?_⟩
    rw [← integral_congr_ae heq]
    exact (setIntegral_le_integral hi (Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)).trans
      (hb.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC₁.le)
          (Real.rpow_nonneg (by positivity) _)) hS.le))
  · have hWm : MeasurableSet W := Metric.isOpen_ball.measurableSet.prod measurableSet_Ioo
    have hfin : volume (W ∩ {z | u z ≤ k}) ≠ ⊤ :=
      ne_top_of_le_ne_top (Metric.isBounded_ball.prod (Metric.isBounded_Ioo (S/8) S)).measure_lt_top.ne
        (measure_mono inter_subset_left)
    have hlow' : (volume (W ∩ {z | u z ≤ k})).toReal ≤ C₁*S*(m:ℝ)^(-((p.val-1)/p.val)) := by
      have h := hlow
      change (volume.restrict W).real {z | u z ≤ k} ≤ C₁*S*(m:ℝ)^(-((p.val-1)/p.val)) at h
      rw [Measure.real, Measure.restrict_apply' hWm, inter_comm] at h
      exact h
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal (hlow'.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₀.le) hS.le) (by positivity)))

open Equation.LocalEnergy.Scaling (affineSpaceTime affineSpaceTimeHomeomorph)

/-- In dimension at least two and for p > 2, a nonnegative structural weak supersolution on the
buffered radius-sixteen cylinder with a uniform fraction above L₀ on almost every slice of the
radius-four ball has an almost-everywhere lower bound on the radius-two ball in the final
quarter of the forward window. The level is fixed before the field is supplied. -/
private theorem exists_forward_strict_band_receiver_local (n : ℕ) (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ)
    (β : ℝ) (hβ : 0 < β) (hβ1 : β ≤ 1) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → ∀ L₀ : ℝ, 0 < L₀ →
      ∃ k S : ℝ, k = L₀/(2:ℝ)^m ∧ S = 8*k^(2-p.val) ∧ 0 < k ∧ 0 < S ∧
        ∀ (U : Set (Space n × ℝ)) (A : StructureOperator n) [IsPStructure p ν Λ A]
          (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
          let Q := spaceTimeCylinder (Metric.ball (0 : Space n) 16) 0 S
          let D := Metric.ball (0 : Space n) 4
          Q ⊆ U → _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A U u G →
          (∀ᵐ z ∂volume.restrict Q, 0 ≤ u z) →
          (∀ᵐ t ∂volume.restrict (Ioo 0 S), β*(volume D).toReal ≤
            (volume {x | x ∈ D ∧ L₀ < u (x,t)}).toReal) →
          ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (Metric.ball (0 : Space n) 2) (3*S/4) S), k/2 ≤ u z := by
  obtain ⟨C,hC,hband⟩ := exists_forward_strict_band_low_set n hn p hp hν hΛ β hβ hβ1
  obtain ⟨δ,hδ,hreceiver⟩ := exists_normalized_forward_receiver n hn p hp hν hΛ
  let r := (p.val-1)/p.val
  have hr : 0 < r := div_pos (sub_pos.mpr p.one_lt) p.pos
  have hlim : Tendsto (fun m : ℕ => 8*C*(m:ℝ)^(-r)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using ((tendsto_rpow_neg_atTop hr).comp
      tendsto_natCast_atTop_atTop).const_mul (8*C)
  obtain ⟨m₁, hm₁⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hδ))
  refine ⟨max 1 m₁, le_max_left _ _, ?_⟩
  intro m hm L₀ hL₀
  let k := L₀/(2:ℝ)^m
  let τ := k^(2-p.val)
  let S := 8*τ
  have hk : 0 < k := by dsimp only [k]; positivity
  have hτ : 0 < τ := Real.rpow_pos_of_pos hk _
  have hS : 0 < S := by dsimp only [S]; positivity
  have hmpos : 1 ≤ m := (le_max_left 1 m₁).trans hm
  refine ⟨k,S,rfl,rfl,hk,hS,?_⟩
  intro U A _ u G Q D hQU hu hnon hfrac
  let z₀ : Space n × ℝ := (0,0)
  let F := affineSpaceTime z₀.1 z₀.2 1 τ
  let A' := rescaledOperator p A z₀ 1 k one_pos hk
  let v := Equation.Internal.LocalEnergy.Scaling.scaledValue z₀.1 z₀.2 1 τ k u
  let G' := Equation.LocalEnergy.Scaling.scaledGradient z₀.1 z₀.2 1 τ k G
  let U' := F ⁻¹' U
  let W := spaceTimeCylinder (Metric.ball (0 : Space n) 4) (S/8) S
  let W' := spaceTimeCylinder (Metric.ball (0 : Space n) 4) 1 8
  let T := spaceTimeCylinder (Metric.ball (0 : Space n) 2) (3*S/4) S
  have hF (y : Space n × ℝ) : F y = (y.1, τ*y.2) := by
    simp [F, z₀, affineSpaceTime, Equation.LocalEnergy.Scaling.affineSpace,
      Equation.LocalEnergy.Scaling.affineTime]
  have hv (y : Space n × ℝ) : v y = k⁻¹*u (F y) := rfl
  have hpreW : F ⁻¹' W = W' := by
    ext y
    change F y ∈ W ↔ y ∈ W'
    rw [hF]
    change (y.1 ∈ Metric.ball 0 4 ∧ τ*y.2 ∈ Ioo (S/8) S) ↔ _
    rw [show S/8 = τ*1 by dsimp only [S]; ring, show S = τ*8 by dsimp only [S]; ring]
    simp only [W', spaceTimeCylinder, mem_prod, mem_Ioo, mul_lt_mul_iff_right₀ hτ]
  have hpreT : F ⁻¹' T = dr64ReceiverTarget n := by
    ext y
    change F y ∈ T ↔ (∀ i, |y.1 i| < 2) ∧ y.2 ∈ Ioo (6:ℝ) 8
    rw [hF]
    have hcub := Regularity.Internal.dr64_coordinate_cube_eq_ball_export (n := n) 2 (by norm_num)
    change (y.1 ∈ Metric.ball 0 2 ∧ τ*y.2 ∈ Ioo (3*S/4) S) ↔ _
    rw [← hcub, show 3*S/4 = τ*6 by dsimp only [S]; ring,
      show S = τ*8 by dsimp only [S]; ring]
    simp only [mem_ofPred_eq, mem_Ioo, mul_lt_mul_iff_right₀ hτ]
  have hWQ : W ⊆ Q := Set.prod_mono (Metric.ball_subset_ball (by norm_num))
    (Ioo_subset_Ioo_left (by positivity : 0 ≤ S/8))
  have hW'U' : W' ⊆ U' := by
    rw [← hpreW]
    exact preimage_mono (hWQ.trans hQU)
  have hvnon : ∀ᵐ y ∂volume.restrict W', 0 ≤ v y := by
    have hh := (ae_affine_preimage_iff z₀ one_pos hτ W (fun z => 0 ≤ u z)).2
      (ae_mono (Measure.restrict_mono hWQ le_rfl) hnon)
    change ∀ᵐ y ∂volume.restrict (F ⁻¹' W), 0 ≤ u (F y) at hh
    rw [hpreW] at hh
    exact hh.mono (fun y hy => hv y ▸ mul_nonneg (inv_nonneg.mpr hk.le) hy)
  let : IsPStructure p ν Λ A' :=
    isPStructure_rescaledOperator p ν Λ A z₀ 1 k one_pos hk
  have hweak : _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A' U' v G' := by
    have hSourceZero (s : ℝ) (hs : 0 < s) :
        positiveAffineSource z₀ 1 k s (0 : Space n × ℝ → ℝ) one_pos hk hs = 0 := by
      funext y
      simp only [positiveAffineSource_eq_affineSource, affineSource, Pi.zero_apply, mul_zero]
    simpa only [hSourceZero, Real.one_rpow, mul_one] using
      (isWeakSupersolutionWith_rescaled_iff (ν := ν) (Λ := Λ) z₀ one_pos hk).2 hu
  have hlow := (hband m hmpos L₀ hL₀ U A u G hQU hu hnon hfrac).2
  have hset : F ⁻¹' (W ∩ {z | u z ≤ k}) = W' ∩ {y | v y ≤ 1} := by
    rw [preimage_inter, hpreW]
    congr 1
    ext y
    change u (F y) ≤ k ↔ v y ≤ 1
    rw [hv, inv_mul_le_iff₀ hk, mul_one]
  let e := affineSpaceTimeHomeomorph z₀.1 z₀.2 one_pos hτ
  have himg : F '' (W' ∩ {y | v y ≤ 1}) = W ∩ {z | u z ≤ k} := by
    rw [← hset]
    exact e.image_preimage _
  have hvol := Regularity.Internal.LocalEnergy.Weak.affineSpaceTime_volume_image
    z₀.1 z₀.2 1 τ one_pos hτ (W' ∩ {y | v y ≤ 1})
  change volume (F '' _) = _ at hvol
  rw [himg, one_pow, one_mul] at hvol
  change volume (W ∩ {z | u z ≤ k}) ≤ ENNReal.ofReal (C*S*(m:ℝ)^(-r)) at hlow
  have hsmall : volume (W' ∩ {y | v y ≤ 1}) < ENNReal.ofReal δ := by
    have hm' := hm₁ m ((le_max_right 1 m₁).trans hm)
    have hlt : C*S*(m:ℝ)^(-r) < τ*δ := by
      calc
        _ = τ*(8*C*(m:ℝ)^(-r)) := by dsimp only [S]; ring
        _ < _ := mul_lt_mul_of_pos_left hm' hτ
    have hmain := hlow.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (mul_pos hτ hδ)).2 hlt)
    rw [hvol, ENNReal.ofReal_mul hτ.le] at hmain
    exact lt_of_not_ge (fun hh => (not_lt_of_ge (mul_le_mul' le_rfl hh)) hmain)
  have hvfloor := (hreceiver U' A' v G' hW'U' hweak hvnon hsmall).2
  have hfloor : ∀ᵐ y ∂volume.restrict (F ⁻¹' T), k/2 ≤ u (F y) := by
    rw [hpreT]
    filter_upwards [hvfloor] with y hy
    rw [hv, le_inv_mul_iff₀ hk] at hy
    linarith only [hy]
  exact (ae_affine_preimage_iff z₀ one_pos hτ T (fun z => k/2 ≤ u z)).1 hfloor

public theorem _root_.PParabolic.Coefficient.Internal.exists_forward_strict_band_receiver
    (n : ℕ) (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ)
    (β : ℝ) (hβ : 0 < β) (hβ1 : β ≤ 1) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → ∀ L₀ : ℝ, 0 < L₀ →
      ∃ k S : ℝ, k = L₀/(2:ℝ)^m ∧ S = 8*k^(2-p.val) ∧ 0 < k ∧ 0 < S ∧
        ∀ (U : Set (Space n × ℝ)) (A : StructureOperator n) [IsPStructure p ν Λ A]
          (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
          let Q := spaceTimeCylinder (Metric.ball (0 : Space n) 16) 0 S
          let D := Metric.ball (0 : Space n) 4
          Q ⊆ U → _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A U u G →
          (∀ᵐ z ∂volume.restrict Q, 0 ≤ u z) →
          (∀ᵐ t ∂volume.restrict (Ioo 0 S), β*(volume D).toReal ≤
            (volume {x | x ∈ D ∧ L₀ < u (x,t)}).toReal) →
          ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (Metric.ball (0 : Space n) 2) (3*S/4) S),
            k/2 ≤ u z :=
  PParabolic.Coefficient.Internal.exists_forward_strict_band_receiver_local n hn p hp hν hΛ β hβ hβ1

end DegenerateReceiver

/-- The iterated real integral of the absolute deviation from the initial slice is less than
`ε * h` for every sufficiently small `h > 0` and each `ε > 0`. If the deviation is integrable
on a right-hand product window, this is the vanishing right-averaged L¹ error. -/
private abbrev RawRightTrace {n : ℕ} (D : Set (Space n)) (s : ℝ) (u : Space n × ℝ → ℝ) : Prop :=
  ∀ ε > 0, ∃ d > 0, ∀ h : ℝ, 0 < h → h < d →
    (∫ t in Ioo s (s+h), ∫ x in D, |u (x,t)-u (x,s)|) < ε*h


/-- The physical positivity estimate for nonnegative structural weak supersolutions on domains
containing the closed radius-16r cylinder. An integrable initial slice with a raw right trace
and a positive fraction at height M > 0 gives the almost-everywhere bound η*M on the radius-2r
terminal window, with clock `T = c * M^(2-p) * r^p`. -/
private def PositivityEstimate (n : ℕ) (p : Exponent) (ν Λ α η c lag : ℝ) : Prop :=
  ∀ (A : StructureOperator n), IsPStructure p ν Λ A →
    ∀ (y : Space n) (s M r : ℝ), 0 < M → 0 < r →
    ∀ (U : Set (Space n × ℝ)) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
      _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A U u G →
      let T : ℝ := c * M^(2-p.val) * r^p.val
      closure (cube (16*r) y) ×ˢ Icc s (s+T) ⊆ U →
      (∀ᵐ z ∂volume.restrict (cube (16*r) y ×ˢ Ioo s (s+T)), 0 ≤ u z) →
      Integrable (fun x => u (x,s)) (volume.restrict (cube r y)) →
      RawRightTrace (cube r y) s u →
      α * (volume (cube r y)).toReal ≤
        volume.real (cube r y ∩ {x | M ≤ u (x,s)}) →
      ∀ᵐ z ∂volume.restrict (cube (2*r) y ×ˢ Ioo (s+lag*T) (s+T)), η*M ≤ u z

/-- The unit-cube positivity estimate for nonnegative structural weak supersolutions on the buffered
cylinder, with an integrable initial slice, raw right trace and an initial fraction at level
one. -/
private def UnitPositivityEstimate (n : ℕ) (p : Exponent) (ν Λ α η c lag : ℝ) : Prop :=
  ∀ (A : StructureOperator n), IsPStructure p ν Λ A →
    ∀ (U : Set (Space n × ℝ)) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
      _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A U u G →
      closure (cube 16 0) ×ˢ Icc 0 c ⊆ U →
      (∀ᵐ z ∂volume.restrict (cube 16 0 ×ˢ Ioo 0 c), 0 ≤ u z) →
      Integrable (fun x => u (x,0)) (volume.restrict (cube 1 0)) →
      RawRightTrace (cube 1 0) 0 u →
      α * (volume (cube (n := n) 1 0)).toReal ≤
        volume.real (cube 1 0 ∩ {x | 1 ≤ u (x,0)}) →
      ∀ᵐ z ∂volume.restrict (cube 2 0 ×ˢ Ioo (lag*c) c), η ≤ u z

open Equation.LocalEnergy.Scaling (affineSpace affineSpaceTime affineSpaceHomeomorph)
open Equation.Internal.LocalEnergy.Scaling (scaledValue affineTime_preimage_Ioo ae_affineSpaceTime_iff)
open Regularity.Internal.LocalEnergy.Weak (affine_l1_trace_limit affineSpace_volume_image)

/-- Change of variables on the raw right trace in `eq:coefficient-scaling` (forthcoming revision of
arXiv:2610.26466). -/
private theorem right_trace_scaled_value {n : ℕ} (y : Space n) (s : ℝ) {r τ M : ℝ}
    (hr : 0 < r) (hτ : 0 < τ) (hM : 0 < M) {D : Set (Space n)}
    {u : Space n × ℝ → ℝ} (h : RawRightTrace D s u) :
    RawRightTrace (affineSpace y r ⁻¹' D) 0 (scaledValue y s r τ M u) := by
  have h' := affine_l1_trace_limit y s r τ M hr hτ hM D u (fun x => u (x,s)) h
  simpa only [RawRightTrace, scaledValue, affineSpaceTime,
    Equation.LocalEnergy.Scaling.affineTime, affineSpace, mul_zero, add_zero, zero_add] using h'

/-- The unit positivity estimate gives the physical receiver with the
same field bounds and trace. -/
private theorem UnitPositivityEstimate.to_positivity_estimate {n : ℕ} {p : Exponent}
    {ν Λ α η c lag : ℝ} (hUnit : UnitPositivityEstimate n p ν Λ α η c lag) :
    PositivityEstimate n p ν Λ α η c lag := by
  intro A hA y s M r hM hr U u G hu T hClosed hNonneg hDonorInt hTrace hDonor
  let : IsPStructure p ν Λ A := hA
  let τ : ℝ := M^(2-p.val)*r^p.val
  have hτ : 0 < τ := mul_pos (Real.rpow_pos_of_pos hM _) (Real.rpow_pos_of_pos hr _)
  let F := affineSpaceTime y s r τ
  let V := F ⁻¹' U
  let v := scaledValue y s r τ M u
  let H := Equation.LocalEnergy.Scaling.scaledGradient y s r τ M G
  let B := rescaledOperator p A (y,s) r M hr hM
  have hScale : T = τ*c := by dsimp only [T, τ]; ring
  obtain ⟨hB,hv⟩ := isWeakSupersolutionWith_rescaled (ν := ν) (Λ := Λ) hu (y,s) hr hM
  have hPre (R : ℝ) : affineSpace y r ⁻¹' cube (R*r) y = cube R 0 := by
    ext x
    change (∀ i, |(affineSpace y r x) i-y i| < R*r) ↔ ∀ i, |x i-(0:Space n) i| < R
    have hcoord (i : Fin n) : (affineSpace y r x) i-y i = r*x i := by
      simp [affineSpace]
    simp only [hcoord, abs_mul, abs_of_pos hr, Pi.zero_apply, sub_zero, mul_comm R r,
      mul_lt_mul_iff_right₀ hr]
  have hImg (R : ℝ) : affineSpace y r '' cube R 0 = cube (R*r) y := by
    rw [← hPre R]
    exact (affineSpaceHomeomorph y hr).image_preimage _
  have hPreOne : affineSpace y r ⁻¹' cube r y = cube 1 0 := by
    simpa only [one_mul] using hPre 1
  have hClosedV : closure (cube 16 0) ×ˢ Icc 0 c ⊆ V := by
    intro z hz
    apply hClosed
    refine ⟨?_, ?_, ?_⟩
    · change affineSpace y r z.1 ∈ closure (cube (16*r) y)
      rw [← hImg 16]
      exact image_closure_subset_closure_image (affineSpaceHomeomorph y hr).continuous
        (mem_image_of_mem _ hz.1)
    · change s ≤ s+τ*z.2
      linarith [mul_nonneg hτ.le hz.2.1]
    · change s+τ*z.2 ≤ s+T
      rw [hScale]
      exact add_le_add_right (mul_le_mul_of_nonneg_left hz.2.2 hτ.le) s
  have hTime : Equation.LocalEnergy.Scaling.affineTime s τ ⁻¹' Ioo s (s+T) = Ioo 0 c := by
    simpa only [hScale, zero_mul, mul_zero, add_zero] using affineTime_preimage_Ioo s hτ 0 c
  have hNonnegV : ∀ᵐ z ∂volume.restrict (cube 16 0 ×ˢ Ioo 0 c), 0 ≤ v z := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hNonneg
    have hh := (ae_affineSpaceTime_iff y s hr hτ _ _ (fun z => 0 ≤ u z)).mpr hNonneg
    rw [hPre 16,hTime,Measure.prod_restrict,← Measure.volume_eq_prod] at hh
    exact hh.mono fun z hz => mul_nonneg (inv_nonneg.mpr hM.le) hz
  have hIntV : Integrable (fun x => v (x,0)) (volume.restrict (cube 1 0)) := by
    have hp := (Equation.Internal.LocalEnergy.Scaling.memLp_affineSpace_iff y hr (cube r y)
      (fun x => u (x,s)) 1).mpr (memLp_one_iff_integrable.mpr hDonorInt)
    have hh := (memLp_one_iff_integrable.mp hp).const_mul M⁻¹
    rw [hPreOne] at hh
    simpa only [IntegrableOn, v, scaledValue, affineSpaceTime, Equation.LocalEnergy.Scaling.affineTime,
      affineSpace, Function.comp_apply, mul_zero, add_zero] using hh
  have hTraceV : RawRightTrace (cube 1 0) 0 v :=
    hPreOne ▸ right_trace_scaled_value y s hr hτ hM hTrace
  let E := cube 1 0 ∩ {x | 1 ≤ v (x,0)}
  have hLevel (x : Space n) : 1 ≤ v (x,0) ↔ M ≤ u (affineSpace y r x,s) := by
    change 1 ≤ M⁻¹*u (affineSpace y r x,s+τ*0) ↔ _
    rw [mul_zero,add_zero,← div_eq_inv_mul,le_div_iff₀ hM,one_mul]
  have hImgE : affineSpace y r '' E = cube r y ∩ {x | M ≤ u (x,s)} := by
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      refine ⟨?_, (hLevel a).mp ha.2⟩
      change a ∈ affineSpace y r ⁻¹' cube r y
      rw [hPreOne]
      exact ha.1
    · intro hx
      obtain ⟨a,ha,rfl⟩ : x ∈ affineSpace y r '' cube 1 0 := by
        simpa only [hImg 1,one_mul] using hx.1
      exact ⟨a,⟨ha,(hLevel a).mpr hx.2⟩,rfl⟩
  have hImgOne : affineSpace y r '' cube 1 0 = cube r y := by simpa only [one_mul] using hImg 1
  have hDonorV : α * (volume (cube (n := n) 1 0)).toReal ≤ volume.real E := by
    rw [← hImgE, ← hImgOne, Measure.real_def, affineSpace_volume_image y r hr (cube 1 0),
      affineSpace_volume_image y r hr E,
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le n)] at hDonor
    rw [Measure.real_def]
    apply (mul_le_mul_iff_right₀ (pow_pos hr n)).mp
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hDonor
  have hResult := hUnit B hB V v H hv hClosedV hNonnegV hIntV hTraceV hDonorV
  have hTime' : Equation.LocalEnergy.Scaling.affineTime s τ ⁻¹' Ioo (s+lag*T) (s+T) =
      Ioo (lag*c) c := by
    rw [show s+lag*T = s+τ*(lag*c) by rw [hScale]; ring, hScale]
    exact affineTime_preimage_Ioo s hτ _ _
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  apply (ae_affineSpaceTime_iff y s hr hτ _ _ (fun z => η*M ≤ u z)).mp
  rw [hPre 2,hTime',Measure.prod_restrict,← Measure.volume_eq_prod]
  filter_upwards [hResult] with z hz
  change η ≤ M⁻¹ * u (F z) at hz
  rw [← div_eq_inv_mul, le_div_iff₀ hM] at hz
  exact hz

/-- Expansion of positivity with the degenerate clock. -/
private def DegeneratePositivity (n : ℕ) (p : Exponent) (ν Λ α : ℝ) : Prop :=
  ∃ η δ b : ℝ, η ∈ Ioo 0 1 ∧ δ ∈ Ioo 0 1 ∧ 1 < b ∧
    PositivityEstimate n p ν Λ α η (b^(p.val-2)*η^(2-p.val)*δ) (1/2)


section DegeneratePositivityProof

/-- The derivative of the degenerate clock. -/
private theorem hasDerivAt_degenerate_clock {c : ℝ} (hc : 0 < c) (τ : ℝ) :
    HasDerivAt (fun σ : ℝ => c * Real.exp (σ/c)) (Real.exp (τ/c)) τ := by
  have h := ((Real.hasDerivAt_exp (τ/c)).comp τ
    ((hasDerivAt_id τ).div_const c)).const_mul c
  have hderiv : c*(Real.exp (τ/c)*(1/c)) = Real.exp (τ/c) := by
    field_simp [hc.ne']
  rw [hderiv] at h
  simpa only [Function.comp_apply, id_eq] using h

/-- Equivalence of null sets under the exponential time change. -/
private theorem degenerate_clock_map {c : ℝ} (hc : 0 < c) (l r : ℝ) :
    let q (τ : ℝ) := c * Real.exp (τ/c)
    let μ := volume.restrict (Ioo l r)
    let target := volume.restrict (Ioo (q l) (q r))
    MeasurableEmbedding q ∧ (Measure.map q μ ≪ target) ∧ (target ≪ Measure.map q μ) := by
  intro q μ target
  let d (τ : ℝ) := ENNReal.ofReal (Real.exp (τ/c))
  have hq : Continuous q := by dsimp only [q]; fun_prop
  have hd : Measurable d := by dsimp only [d]; fun_prop
  have hmono : StrictMono q := fun _ _ hab =>
    mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (div_lt_div_of_pos_right hab hc)) hc
  have hmap : Measure.map q (μ.withDensity d) = target := by
    change _ = volume.restrict (Ioo (q l) (q r))
    rw [← hq.image_Ioo_of_strictMono hmono]
    simpa only [μ, d, ContinuousLinearMap.det_toSpanSingleton, abs_of_pos (Real.exp_pos _)] using
      map_withDensity_abs_det_fderiv_eq_addHaar (f := q) volume
        (measurableSet_Ioo (a := l) (b := r)).nullMeasurableSet
        (fun τ _ => (hasDerivAt_degenerate_clock hc τ).hasDerivWithinAt.hasFDerivWithinAt)
        hmono.injective.injOn
  refine ⟨hq.measurableEmbedding hmono.injective, ?_, ?_⟩
  · rw [← hmap]
    exact (withDensity_absolutelyContinuous' hd.aemeasurable
      (Eventually.of_forall fun _ => (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')).map hq.measurable
  · rw [← hmap]
    exact (withDensity_absolutelyContinuous μ d).map hq.measurable

/-- In the degenerate range, persistence at scale-dependent levels yields the same superlevel
fraction at a fixed level for the rescaled value at almost every time in the exponential window. -/
private theorem ae_exponential_donor_fraction {n : ℕ} {p : Exponent} (hp : 2 < p.val)
    {c L β S : ℝ} (hc : 0 < c) (hL : 0 < L)
    {u : Space n × ℝ → ℝ}
    (hPersist : ∀ q : ℚ, c < (q : ℝ) → (q : ℝ) < c * Real.exp (S/c) →
      ∀ᵐ t ∂volume.restrict (Ioo 0 (q : ℝ)),
        ENNReal.ofReal β * volume (Metric.ball (0 : Space n) 4) ≤
          volume {x | x ∈ Metric.ball (0 : Space n) 4 ∧
            L * (c/(q : ℝ))^((p.val-2)⁻¹) < u (x,t)}) :
    ∀ᵐ τ ∂volume.restrict (Ioo 0 S),
      ENNReal.ofReal β * volume (Metric.ball (0 : Space n) 4) ≤
        volume {x | x ∈ Metric.ball (0 : Space n) 4 ∧
          L * (2:ℝ)^(-(p.val-2)⁻¹) <
            Real.exp (τ/(c*(p.val-2))) * u (x,c * Real.exp (τ/c))} := by
  let T := c * Real.exp (S/c)
  let a := (p.val-2)⁻¹
  let D := Metric.ball (0 : Space n) 4
  let P (t : ℝ) := ENNReal.ofReal β * volume D ≤
    volume {x | x ∈ D ∧ L * (c/(2*t))^a < u (x,t)}
  have ha : 0 < a := inv_pos.mpr (sub_pos.mpr hp)
  have hGlobal : ∀ᵐ t ∂volume, ∀ q : ℚ, c < (q : ℝ) → (q : ℝ) < T →
      t ∈ Ioo 0 (q : ℝ) → ENNReal.ofReal β * volume D ≤
        volume {x | x ∈ D ∧ L * (c/(q : ℝ))^a < u (x,t)} := by
    apply ae_all_iff.mpr
    intro q
    by_cases hq : c < (q : ℝ) ∧ (q : ℝ) < T
    · filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp (hPersist q hq.1 hq.2)]
        with t ht _ _ htq
      exact ht htq
    · exact Eventually.of_forall fun _ h₁ h₂ _ => (hq ⟨h₁,h₂⟩).elim
  have hSource : ∀ᵐ t ∂volume.restrict (Ioo c T), P t := by
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    filter_upwards [hGlobal] with t ht hct
    have ht₀ := hc.trans hct.1
    obtain ⟨q, htq, hq⟩ := exists_rat_btwn
      (lt_min (show t < 2*t by linarith) hct.2)
    have hqT := hq.trans_le (min_le_right (2*t) T)
    have hq₂ := hq.trans_le (min_le_left (2*t) T)
    have hpow : (c/(2*t))^a ≤ (c/(q : ℝ))^a :=
      Real.rpow_le_rpow (by positivity)
        (div_le_div_of_nonneg_left hc.le (ht₀.trans htq) hq₂.le) ha.le
    exact (ht q (hct.1.trans htq) hqT ⟨ht₀,htq⟩).trans
      (measure_mono fun x hx => ⟨hx.1, (mul_le_mul_of_nonneg_left hpow hL.le).trans_lt hx.2⟩)
  let clock (τ : ℝ) := c * Real.exp (τ/c)
  obtain ⟨hEmb,hMap,_⟩ := degenerate_clock_map hc 0 S
  have hqmp : QuasiMeasurePreserving clock (volume.restrict (Ioo 0 S))
      (volume.restrict (Ioo c T)) := by
    refine ⟨hEmb.measurable.aemeasurable, ?_⟩
    simpa only [clock, T, zero_div, Real.exp_zero, mul_one] using hMap
  filter_upwards [hqmp.ae hSource] with τ hτ
  let E := Real.exp (τ/c)
  have hE : 0 < E := Real.exp_pos _
  have hbase : E * (c/(2*(c*E))) = 1/2 := by field_simp
  have hamp : Real.exp (τ/(c*(p.val-2))) = E^a := by
    rw [Real.rpow_def_of_pos hE, show Real.log E = τ/c from Real.log_exp _]
    simp only [a, div_eq_mul_inv, mul_inv_rev, mul_comm (p.val-2)⁻¹, mul_assoc]
  have hlevel : Real.exp (τ/(c*(p.val-2))) * (L * (c/(2*(c*E)))^a) =
      L * (2:ℝ)^(-a) := by
    rw [hamp, mul_left_comm, ← Real.mul_rpow hE.le (by positivity), hbase, one_div,
      Real.inv_rpow (by norm_num : (0:ℝ) ≤ 2), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
  exact hτ.trans (measure_mono fun x hx => ⟨hx.1, by
    change L * (2:ℝ)^(-a) < Real.exp (τ/(c*(p.val-2))) * u (x,c*E)
    rw [← hlevel]
    exact mul_lt_mul_of_pos_left hx.2 (Real.exp_pos _)⟩)

/-- In dimension at least two, degenerate expansion of positivity from a right-averaged initial
trace gives an almost-everywhere lower bound on the final half-window for nonnegative structural
weak supersolutions with a positive initial superlevel fraction. The constants are uniform in
the measurable field. -/
private theorem exists_degenerate_positivity (n : ℕ) (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) {ν Λ α : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ)
    (hα : 0 < α) (hα₁ : α ≤ 1) :
    DegeneratePositivity n p ν Λ α := by
  obtain ⟨c,L,β,hc,hc₁,hL,hβ,hβ₂,hPersist⟩ :=
    Coefficient.Internal.exists_donor_persistence_of_right_l1_trace_all_exponents n hn p hν hΛ α hα hα₁
  let a := (p.val-2)⁻¹
  let L₀ := L * (2:ℝ)^(-a)
  have hL₀ : 0 < L₀ := mul_pos hL (Real.rpow_pos_of_pos (by norm_num) _)
  obtain ⟨m₀,_,hBand⟩ := exists_forward_strict_band_receiver_local n hn p hp hν hΛ
    β hβ (hβ₂.trans (by norm_num))
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt L₀ (by norm_num : (1:ℝ) < 2)
  let m := max m₀ j
  obtain ⟨k,S,hkEq,hSEq,hk,hS,hReceive⟩ := hBand m (le_max_left _ _) L₀ hL₀
  have hk₁ : k ≤ 1 := by
    rw [hkEq, div_le_one₀ (pow_pos (by norm_num) _)]
    exact hj.le.trans (pow_le_pow_right₀ (by norm_num) (le_max_right m₀ j))
  have hS₈ : 8 ≤ S := by
    have hkpow : 1 ≤ k^(2-p.val) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hk hk₁ (sub_nonpos.mpr hp.le)
    rw [hSEq]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hkpow (by norm_num : (0:ℝ) ≤ 8)
  have hlog₂ : Real.log 2 ≤ 1 := by
    simpa only [show (2:ℝ)-1 = 1 by norm_num] using
      Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  have hcLog : c * Real.log 2 ≤ c := by
    simpa using mul_le_mul_of_nonneg_left hlog₂ hc.le
  let T := c * Real.exp (S/c)
  let μ := (k/2) * Real.exp (-S/(c*(p.val-2)))
  have hcT : c < T := by
    simpa only [T, mul_one] using
      mul_lt_mul_of_pos_left (Real.one_lt_exp_iff.mpr (div_pos hS hc)) hc
  have hμ : 0 < μ := by dsimp only [μ]; positivity
  obtain ⟨η,δ,b,hη,hη₁,_,hημ,hδ,hδ₁,hb,_,_,hClock,_,_⟩ :=
    Regularity.Internal.Resolutivity.exists_receiver_clock p.val T μ hp (hc.trans hcT) hμ
  refine ⟨η,δ,b,⟨hη,hη₁⟩,⟨hδ,hδ₁⟩,hb,?_⟩
  apply UnitPositivityEstimate.to_positivity_estimate
  rw [← hClock]
  intro A hA U u G hu hClosed hNonneg hInt hTrace hDonor
  let : IsPStructure p ν Λ A := hA
  have hcube {r : ℝ} (hr : 0 < r) : cube r (0 : Space n) = Metric.ball 0 r :=
    Regularity.Internal.Resolutivity.Regularity.dr86Cube_eq_ball (by omega) hr 0
  rw [hcube (by norm_num : (0:ℝ) < 16)] at hClosed hNonneg
  rw [hcube one_pos] at hInt hTrace hDonor
  rw [hcube (by norm_num : (0:ℝ) < 2)]
  let D₁ := Metric.ball (0 : Space n) 1
  let D₄ := Metric.ball (0 : Space n) 4
  let D₁₆ := Metric.ball (0 : Space n) 16
  have hBox : D₁₆ ×ˢ Ioo 0 T ⊆ U :=
    (Set.prod_mono subset_closure Ioo_subset_Icc_self).trans hClosed
  have hDonor₁ : ENNReal.ofReal α * volume D₁ ≤
      (volume.restrict D₁) {x | 1 ≤ u (x,0)} := by
    rw [Measure.restrict_apply' (show MeasurableSet D₁ from Metric.isOpen_ball.measurableSet),
      inter_comm]
    have hD₁f : volume D₁ ≠ ⊤ := Metric.isBounded_ball.measure_lt_top.ne
    calc
      ENNReal.ofReal α * volume D₁ = ENNReal.ofReal (α * (volume D₁).toReal) := by
        rw [ENNReal.ofReal_mul hα.le, ENNReal.ofReal_toReal hD₁f]
      _ ≤ ENNReal.ofReal (volume.real (D₁ ∩ {x | 1 ≤ u (x,0)})) :=
        ENNReal.ofReal_le_ofReal hDonor
      _ ≤ _ := ENNReal.ofReal_toReal_le
  have hRat (q : ℚ) (hcq : c < (q : ℝ)) (hqT : (q : ℝ) < T) :
      ∀ᵐ t ∂volume.restrict (Ioo 0 (q : ℝ)),
        ENNReal.ofReal β * volume D₄ ≤
          volume {x | x ∈ D₄ ∧ L*(c/(q : ℝ))^a < u (x,t)} := by
    have hq : 0 < (q : ℝ) := hc.trans hcq
    let M := (c/(q : ℝ))^a
    have hM : 0 < M := Real.rpow_pos_of_pos (div_pos hc hq) _
    have hM₁ : M ≤ 1 := by
      rw [← Real.one_rpow a]
      exact Real.rpow_le_rpow (div_nonneg hc.le hq.le) ((div_le_one₀ hq).mpr hcq.le)
        (inv_nonneg.mpr (sub_nonneg.mpr hp.le))
    have hTime : 0+c*M^(2-p.val) = (q : ℝ) := by
      dsimp only [M]
      rw [← Real.rpow_mul (div_nonneg hc.le hq.le), show a*(2-p.val) = -1 by
        dsimp only [a]
        field_simp [(sub_pos.mpr hp).ne']
        ring, Real.rpow_neg_one]
      rw [zero_add]
      field_simp
    have hClosed₁ : closure D₁ ×ˢ Icc 0 (q : ℝ) ⊆ U :=
      (Set.prod_mono (closure_mono (Metric.ball_subset_ball (by norm_num : (1:ℝ) ≤ 16)))
        (Icc_subset_Icc le_rfl hqT.le)).trans hClosed
    have hNonneg₁ : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D₁ 0 (q : ℝ)), 0 ≤ u z :=
      ae_mono (Measure.restrict_mono
        (Set.prod_mono (Metric.ball_subset_ball (by norm_num : (1:ℝ) ≤ 16))
          (Ioo_subset_Ioo le_rfl hqT.le)) le_rfl) hNonneg
    have hMDonor : ENNReal.ofReal α * volume D₁ ≤ (volume.restrict D₁) {x | M ≤ u (x,0)} :=
      hDonor₁.trans (measure_mono fun _ hx => hM₁.trans hx)
    have hApply := hPersist M 0 hM U A u G (fun x => u (x,0))
    rw [hTime] at hApply
    exact hApply hClosed₁ hu hNonneg₁ hInt hTrace hMDonor
  have hEnd : c * Real.log (T/c) = S := by
    rw [show T/c = Real.exp (S/c) by dsimp only [T]; field_simp, Real.log_exp]
    field_simp
  obtain ⟨B,hB,_,hWeak,hNonnegW⟩ :=
    exists_isWeakSupersolutionWith_exponential (ν := ν) (Λ := Λ) A hp hc hcT Metric.isOpen_ball hBox hu hNonneg
  rw [hEnd] at hWeak hNonnegW
  let : IsPStructure p ν Λ B := hB
  let q (τ : ℝ) := c * Real.exp (τ/c)
  let w (z : Space n × ℝ) := Real.exp (z.2/(c*(p.val-2))) * u (z.1,q z.2)
  have hFrac : ∀ᵐ t ∂volume.restrict (Ioo 0 S), β * (volume D₄).toReal ≤
      (volume {x | x ∈ D₄ ∧ L₀ < w (x,t)}).toReal := by
    filter_upwards [ae_exponential_donor_fraction hp hc hL hRat] with t ht
    have hf : volume {x | x ∈ D₄ ∧ L₀ < w (x,t)} ≠ ⊤ :=
      ne_top_of_le_ne_top Metric.isBounded_ball.measure_lt_top.ne
        (measure_mono fun _ hx => hx.1)
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hβ.le] using ENNReal.toReal_mono hf ht
  have hFloor := hReceive (D₁₆ ×ˢ Ioo 0 S) B w _ Subset.rfl hWeak hNonnegW hFrac
  let D₂ := Metric.ball (0 : Space n) 2
  have hFloor' : ∀ᵐ z ∂volume.restrict (D₂ ×ˢ Ioo (3*S/4) S), η ≤ u (z.1,q z.2) := by
    filter_upwards [hFloor, ae_restrict_mem (Metric.isOpen_ball.measurableSet.prod measurableSet_Ioo)]
      with z hz hmem
    have hden : 0 < c*(p.val-2) := mul_pos hc (sub_pos.mpr hp)
    have hAmp : Real.exp (-S/(c*(p.val-2))) ≤ Real.exp (-(z.2/(c*(p.val-2)))) :=
      Real.exp_le_exp.mpr (by rw [neg_div]; gcongr; exact hmem.2.2.le)
    calc
      η ≤ μ := hημ
      _ ≤ Real.exp (-(z.2/(c*(p.val-2)))) * (k/2) := by
        simpa only [μ, mul_comm (k/2)] using
          mul_le_mul_of_nonneg_right hAmp (div_nonneg hk.le (by norm_num : (0:ℝ) ≤ 2))
      _ ≤ Real.exp (-(z.2/(c*(p.val-2)))) * w z :=
        mul_le_mul_of_nonneg_left hz (Real.exp_pos _).le
      _ = u (z.1,q z.2) := by simp only [w, ← mul_assoc, ← Real.exp_add, neg_add_cancel,
        Real.exp_zero, one_mul]
  obtain ⟨hEmb,_,hInv⟩ := degenerate_clock_map hc (3*S/4) S
  have hBack : ∀ᵐ z ∂volume.restrict (D₂ ×ˢ Ioo (q (3*S/4)) (q S)), η ≤ u z := by
    let F : Space n × ℝ → Space n × ℝ := Prod.map id q
    have hF : MeasurableEmbedding F := MeasurableEmbedding.id.prodMap hEmb
    have hMap := (hF.ae_map_iff (p := fun z => η ≤ u z)).mpr hFloor'
    dsimp only [F] at hMap
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.map_prod_map
      _ _ measurable_id hEmb.measurable, Measure.map_id] at hMap
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact (Measure.AbsolutelyContinuous.rfl.prod hInv).ae_le hMap
  have hLeft : q (3*S/4) ≤ T/2 := by
    have hArg : (3*S/4)/c ≤ S/c - Real.log 2 := by
      rw [div_le_iff₀ hc, sub_mul, div_mul_cancel₀ _ hc.ne', mul_comm (Real.log 2)]
      linarith
    have hExp := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hArg) hc.le
    rw [Real.exp_sub, Real.exp_log (by norm_num : (0:ℝ) < 2), ← mul_div_assoc] at hExp
    exact hExp
  exact ae_mono (Measure.restrict_mono
    (Set.prod_mono Subset.rfl (Ioo_subset_Ioo (by simpa only [mul_comm (1/2:ℝ), mul_one_div] using hLeft)
      (show T ≤ q S from le_rfl))) le_rfl) hBack


end DegeneratePositivityProof

/-- The oscillation contraction property for structural weak solutions bounded almost everywhere
in an interval of positive width on the buffered intrinsic cylinder, with a smaller interval
containing the value almost everywhere on the open terminal cylinder. -/
private def ContractionEstimate (n : ℕ) (p : Exponent) (ν Λ K β θ : ℝ) : Prop :=
  ∀ (A : StructureOperator n), IsPStructure p ν Λ A →
    ∀ (U : Set (Space n × ℝ)) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
    _root_.PParabolic.Coefficient.IsWeakSolutionWith p A U u G →
    ∀ (y : Space n) (e m r ω : ℝ), 0 < r → 0 < ω →
      let H : ℝ := K * ω^(2-p.val) * r^p.val
      closure (cube (16*r) y) ×ˢ Icc (e-H) e ⊆ U →
      (∀ᵐ z ∂volume.restrict (cube (16*r) y ×ˢ Ioo (e-H) e), m ≤ u z ∧ u z ≤ m+ω) →
      ∃ l : ℝ, ∀ᵐ z ∂volume.restrict (cube (2*r) y ×ˢ Ioo (e-β*H) e),
        l ≤ u z ∧ u z ≤ l+θ*ω

/-- Spatial L¹ norm for the initial trace. -/
private theorem norm_Lp_one_eq_integral {n : ℕ} (D : Set (PParabolic.Space n))
    (f : Lp ℝ 1 (volume.restrict D)) :
    ‖f‖ = ∫ x in D, |(f : PParabolic.Space n → ℝ) x| := by
  have hq0 : (1 : ℝ≥0∞) ≠ 0 := by norm_num
  have hqtop : (1 : ℝ≥0∞) ≠ ⊤ := by simp
  rw [Lp.norm_def, toReal_eLpNorm]
  rw [lpNorm_eq_integral_norm_rpow_toReal hq0 hqtop
    (Lp.aestronglyMeasurable f)]
  simp only [ENNReal.toReal_one, Real.rpow_one, inv_one, Real.norm_eq_abs]

/-- Restrict the Bochner differentiation estimate to the right half of the
averaging interval. -/
private theorem right_trace_of_bochner_average {n : ℕ}
    (D : Set (PParabolic.Space n))
    (F : ℝ → Lp ℝ 1 (volume.restrict D)) (a b : ℝ)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hFint : IntegrableOn F (Ioo a b) volume)
    (hFsec : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (F t : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] fun x => u (x,t))
    (s : ℝ) (hs : s ∈ Ioo a b)
    (hFs : (F s : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] fun x => u (x,s))
    (J : Set ℝ) (hJ : Ioo a b ⊆ J)
    (hLeb : Tendsto
      (fun rho : ℝ => ⨍ t in Metric.closedBall s rho,
        ‖J.indicator F t - F s‖)
      (𝓝[>] 0) (𝓝 0)) :
    ∀ eps : ℝ, 0 < eps → ∃ d : ℝ, 0 < d ∧
      ∀ h : ℝ, 0 < h → h < d →
        (∫ t in Ioo s (s+h), ∫ x in D,
          |u (x,t)-u (x,s)|) < eps*h := by
  have hFdiffInt : Integrable (fun t : ℝ => F t-F s)
      (volume.restrict (Ioo a b)) := by
    exact hFint.sub (integrable_const _)
  have hgInt : Integrable (fun t : ℝ => ‖F t-F s‖)
      (volume.restrict (Ioo a b)) := hFdiffInt.norm
  intro eps heps
  have hnear : ∀ᶠ rho : ℝ in 𝓝[>] 0,
      (⨍ t in Metric.closedBall s rho, ‖J.indicator F t-F s‖) < eps/4 := by
    have hball := (Metric.tendsto_nhds.1 hLeb (eps/4) (by positivity))
    filter_upwards [hball] with rho hrho
    have hdist : |(⨍ t in Metric.closedBall s rho,
        ‖J.indicator F t-F s‖) - 0| < eps/4 := by
      simpa only [Real.dist_eq, sub_zero] using hrho
    simpa using (abs_lt.mp hdist).2
  rcases Metric.nhdsWithin_basis_ball.mem_iff.mp hnear with
    ⟨d0,hd0,hd0spec⟩
  let d : ℝ := min d0 (min (s-a) (b-s))
  have hd : 0 < d := by
    dsimp [d]
    exact lt_min hd0 (lt_min (sub_pos.mpr hs.1) (sub_pos.mpr hs.2))
  refine ⟨d,hd,?_⟩
  intro h hh hhd
  have hhd0 : h < d0 := lt_of_lt_of_le hhd (min_le_left _ _)
  have hleft : h < s-a := lt_of_lt_of_le hhd
    (le_trans (min_le_right _ _) (min_le_left _ _))
  have hright : h < b-s := lt_of_lt_of_le hhd
    (le_trans (min_le_right _ _) (min_le_right _ _))
  have hmeanIndicator :
      (⨍ t in Metric.closedBall s h, ‖J.indicator F t-F s‖) < eps/4 := by
    apply hd0spec
    constructor
    · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hh]
      exact hhd0
    · exact hh
  let B : Set ℝ := Metric.closedBall s h
  have hBsub : B ⊆ Ioo a b := by
    intro t ht
    change t ∈ Metric.closedBall s h at ht
    rw [Real.closedBall_eq_Icc] at ht
    constructor <;> nlinarith [ht.1,ht.2,hleft,hright,hs.1,hs.2]
  have hIooSub : Ioo s (s+h) ⊆ B := by
    intro t ht
    change t ∈ Metric.closedBall s h
    rw [Real.closedBall_eq_Icc]
    rcases ht with ⟨hst,hth⟩
    constructor <;> linarith
  have hFIndicatorAE : (fun t : ℝ => ‖J.indicator F t-F s‖) =ᵐ[
      volume.restrict B] fun t => ‖F t-F s‖ := by
    filter_upwards [ae_restrict_mem (Metric.isClosed_closedBall.measurableSet)]
      with t ht
    have hJt : t ∈ J := hJ (hBsub ht)
    simp only [Set.indicator_of_mem hJt]
  have hmeanEq : (⨍ t in B, ‖J.indicator F t-F s‖) =
      (⨍ t in B, ‖F t-F s‖) := by
    rw [MeasureTheory.average_eq, MeasureTheory.average_eq]
    congr 1
    exact integral_congr_ae hFIndicatorAE
  have hvol : (volume.restrict B).real Set.univ = 2*h := by
    dsimp [B]
    rw [Measure.real_def, Measure.restrict_apply_univ,
      Real.closedBall_eq_Icc, Real.volume_Icc]
    rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ (s+h)-(s-h))]
    ring
  have hmeanFormula : (⨍ t in B, ‖F t-F s‖) =
      (2*h)⁻¹ * ∫ t in B, ‖F t-F s‖ := by
    rw [MeasureTheory.average_eq]
    simp only [smul_eq_mul]
    rw [hvol]
  have hmean : (⨍ t in B, ‖F t-F s‖) < eps/4 := by
    rw [← hmeanEq]
    exact hmeanIndicator
  have hIntegralB : (∫ t in B, ‖F t-F s‖) < eps*h/2 := by
    have hmul := mul_lt_mul_of_pos_left hmean (by positivity : 0 < 2*h)
    rw [hmeanFormula] at hmul
    field_simp [ne_of_gt (by positivity : 0 < 2*h)] at hmul
    nlinarith
  have hBint : IntegrableOn (fun t : ℝ => ‖F t-F s‖) B volume :=
    hgInt.mono_measure (Measure.restrict_mono hBsub le_rfl)
  have hclosedControl : ∫ t in Ioo s (s+h), ‖F t-F s‖ ≤
      ∫ t in B, ‖F t-F s‖ := by
    apply MeasureTheory.setIntegral_mono_set hBint
    · exact ae_of_all _ (fun t => norm_nonneg _)
    · exact Filter.Eventually.of_forall hIooSub
  have hsmallSub : Ioo s (s+h) ⊆ Ioo a b := hIooSub.trans hBsub
  have hFsecSub : ∀ᵐ t ∂volume.restrict (Ioo s (s+h)),
      (F t : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] fun x => u (x,t) :=
    hFsec.filter_mono (ae_mono (Measure.restrict_mono hsmallSub le_rfl))
  have hinnerEq : (fun t : ℝ => ∫ x in D, |u (x,t)-u (x,s)|) =ᵐ[
      volume.restrict (Ioo s (s+h))] fun t => ‖F t-F s‖ := by
    filter_upwards [hFsecSub] with t hFt
    have hdiff : (F t-F s : Lp ℝ 1 (volume.restrict D)) =ᵐ[
        volume.restrict D] fun x => u (x,t)-u (x,s) := by
      filter_upwards [Lp.coeFn_sub (F t) (F s),hFt,hFs] with x hsub ht hsx
      simp only [hsub,Pi.sub_apply,ht,hsx]
    symm
    rw [norm_Lp_one_eq_integral D (F t-F s)]
    apply integral_congr_ae
    filter_upwards [hdiff] with x hx
    simp only [hx]
  have htimeEq : (∫ t in Ioo s (s+h),
      ∫ x in D, |u (x,t)-u (x,s)|) =
      ∫ t in Ioo s (s+h), ‖F t-F s‖ := by
    exact integral_congr_ae hinnerEq
  calc
    (∫ t in Ioo s (s+h), ∫ x in D, |u (x,t)-u (x,s)|) =
        ∫ t in Ioo s (s+h), ‖F t-F s‖ := htimeEq
    _ ≤ ∫ t in B, ‖F t-F s‖ := hclosedControl
    _ < eps*h := by nlinarith [hIntegralB,heps,hh]

/-- If two sets cover the space almost everywhere, one has at least half its real-valued measure. -/
private theorem measure_real_half_of_ae_union {α : Type*}
    [MeasurableSpace α] (μ : Measure α) (A B : Set α)
    (hcover : ∀ᵐ x ∂μ, x ∈ A ∨ x ∈ B) :
    μ.real A ≥ μ.real univ / 2 ∨ μ.real B ≥ μ.real univ / 2 := by
  have hUnionAE : Set.union A B =ᵐ[μ] univ := by
    filter_upwards [hcover] with x hx
    change (x ∈ A ∨ x ∈ B) ↔ True
    simpa using hx
  have hUnionMeasure : μ (Set.union A B) = μ univ := measure_congr hUnionAE
  have hUnion : μ.real (Set.union A B) = μ.real univ :=
    congrArg ENNReal.toReal hUnionMeasure
  have hle := measureReal_union_le (μ := μ) A B
  by_contra hn
  push Not at hn
  have hltA : μ.real A < μ.real univ / 2 := hn.1
  have hltB : μ.real B < μ.real univ / 2 := hn.2
  have hsum : μ.real univ ≤ μ.real A + μ.real B := by
    rw [← hUnion]
    exact hle
  linarith

/-- Approach the fixed top through good time slices. -/
private theorem exists_strictMono_tendsto_of_ae
    {a b : ℝ} (hab : a < b) {P : ℝ → Prop}
    (hP : ∀ᵐ t ∂volume.restrict (Ioo a b), P t) :
    ∃ s : ℕ → ℝ, StrictMono s ∧ Tendsto s atTop (𝓝 b) ∧
      ∀ j, s j ∈ Ioo a b ∧ P (s j) := by
  let S : Set ℝ := {t | t ∈ Ioo a b ∧ P t}
  have hcofinal : ∀ c : ℝ, c < b → ∃ t ∈ S, c < t := by
    intro c hcb
    let J : Set ℝ := Ioo (max a c) b
    have hleft : max a c < b := max_lt hab hcb
    have hJ : J ⊆ Ioo a b := by
      intro t ht
      exact ⟨lt_of_le_of_lt (le_max_left a c) ht.1, ht.2⟩
    have hPj : ∀ᵐ t ∂volume.restrict J, P t :=
      hP.filter_mono (ae_mono (Measure.restrict_mono hJ le_rfl))
    obtain ⟨t, htJ, hPt⟩ :=
      Measure.exists_mem_of_measure_ne_zero_of_ae
        (μ := volume) (s := J)
        (ne_of_gt ((Measure.measure_Ioo_pos volume).2 hleft)) hPj
    refine ⟨t, ?_, ?_⟩
    · exact ⟨hJ htJ, hPt⟩
    · exact lt_of_le_of_lt (le_max_right a c) htJ.1
  have hSupper : b ∈ upperBounds S := by
    intro t htS
    exact htS.1.2.le
  have hSnonempty : S.Nonempty := by
    obtain ⟨t, htS, _⟩ := hcofinal a hab
    exact ⟨t, htS⟩
  have hSleast : b ∈ lowerBounds (upperBounds S) := by
    intro y hy
    by_contra hnot
    have hyb : y < b := lt_of_not_ge hnot
    obtain ⟨t, htS, hyt⟩ := hcofinal y hyb
    exact (not_lt_of_ge (hy htS)) hyt
  have hLUB : IsLUB S b := ⟨hSupper, hSleast⟩
  have hbnot : b ∉ S := by
    rintro ⟨ht, _⟩
    exact (lt_irrefl b ht.2)
  obtain ⟨s, hsStrict, hslt, hsTendsto, hsMem⟩ :=
    hLUB.exists_seq_strictMono_tendsto_of_notMem hbnot hSnonempty
  refine ⟨s, hsStrict, hsTendsto, ?_⟩
  intro j
  exact hsMem j

/-- In dimension at least one, a weak solution with a coherent gradient and two-sided
almost-everywhere bounds on a fitted cube slab has integrable initial slices with a raw right
trace and the same bounds at almost every time. -/
private theorem ae_donor_slices {n : ℕ} {p : Exponent} {A : StructureOperator n}
    {U : Set (Space n × ℝ)} {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hu : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A U u G) (hn : 1 ≤ n)
    (y : Space n) (r a b l h : ℝ) (hr : 0 < r) (hab : a < b)
    (hcover : closure (cube r y) ×ˢ Icc a b ⊆ U)
    (hbound : ∀ᵐ z ∂volume.restrict (cube r y ×ˢ Ioo a b), l ≤ u z ∧ u z ≤ h) :
    ∀ᵐ s ∂volume.restrict (Ioo a b),
      Integrable (fun x => u (x,s)) (volume.restrict (cube r y)) ∧
      RawRightTrace (cube r y) s u ∧
      (∀ᵐ x ∂volume.restrict (cube r y), l ≤ u (x,s) ∧ u (x,s) ≤ h) := by
  have hball : cube r y = Metric.ball y r :=
    PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube_eq_ball hn hr y
  rw [hball] at hbound hcover ⊢
  let D := Metric.ball y r
  have hclosure : closure (spaceTimeCylinder D a b) = closure D ×ˢ Icc a b := by
    rw [spaceTimeCylinder, closure_prod_eq, closure_Ioo hab.ne]
  have hcompact : IsCompact (closure (spaceTimeCylinder D a b)) := by
    rw [hclosure]
    exact Metric.isBounded_ball.isCompact_closure.prod isCompact_Icc
  have henergy := hu.1.coherent.2 D Metric.isOpen_ball a b hab hcompact (hclosure ▸ hcover)
  obtain ⟨F, hF, hsec, hleb, hFb, _⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.dr86_local_energy_bochner_trace
      p D Metric.isBounded_ball a b u G henergy
  have hbounds := hFb l h (by
    simpa only [Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict,
      ← Measure.volume_eq_prod] using hbound)
  filter_upwards [hsec, hleb, hbounds, ae_restrict_mem measurableSet_Ioo] with s hFs hsLeb hsBounds hs
  refine ⟨(memLp_one_iff_integrable.mp (Lp.memLp (F s))).congr hFs, ?_, ?_⟩
  · exact right_trace_of_bochner_average D F a b u hF hsec s hs hFs _ Subset.rfl hsLeb.1
  · filter_upwards [hFs, hsBounds] with x hx hxBounds
    simpa only [← hx] using hxBounds

/-- The right trace of the height complements. -/
private theorem right_trace_signed_height {n : ℕ} {D : Set (Space n)} {s : ℝ}
    {u : Space n × ℝ → ℝ} (h : RawRightTrace D s u) (v : Space n × ℝ → ℝ) (m ω : ℝ)
    (hv : v = (fun z => u z - m) ∨ v = (fun z => m + ω - u z)) :
    RawRightTrace D s v := by
  rcases hv with rfl | rfl
  · simpa only [RawRightTrace, sub_sub_sub_cancel_right] using h
  · simpa only [RawRightTrace, sub_sub_sub_cancel_left, abs_sub_comm] using h

/-- In dimension at least one, a physical positivity estimate with positive clock coefficient,
interior lag, and gain in (0, 1) gives a structural oscillation contraction estimate. The proof
uses a fixed sign along a sequence of initial slices and a countable cover of the terminal
window. -/
private theorem exists_contraction_of_positivity_estimate {n : ℕ} (hn : 1 ≤ n)
    {p : Exponent} {ν Λ η c lag : ℝ}
    (hη : η ∈ Ioo 0 1) (hc : 0 < c) (hlag : lag ∈ Ioo 0 1)
    (hpos : PositivityEstimate n p ν Λ (1/2) η c lag) :
    ∃ K β θ : ℝ, 0 < K ∧ β ∈ Ioo 0 1 ∧ θ ∈ Ioo 0 1 ∧
      ContractionEstimate n p ν Λ K β θ := by
  classical
  let K : ℝ := 2*c*4^(p.val-2)
  let β : ℝ := (1-lag)/2
  let θ : ℝ := 1-η/4
  have hK : 0 < K := by dsimp [K]; positivity
  have hβ : β ∈ Ioo 0 1 := ⟨by dsimp [β]; linarith [hlag.2], by dsimp [β]; linarith [hlag.1]⟩
  have hθ : θ ∈ Ioo 0 1 := ⟨by dsimp [θ]; linarith [hη.2], by dsimp [θ]; linarith [hη.1]⟩
  refine ⟨K, β, θ, hK, hβ, hθ, ?_⟩
  intro A hA U u G hu y e m r ω hr hω H hcover hbounds
  let : IsPStructure p ν Λ A := hA
  have hH : 0 < H := by dsimp [H]; positivity
  have hT : c * (ω/4)^(2-p.val) * r^p.val = H/2 := by
    rw [Real.div_rpow hω.le (by norm_num : (0 : ℝ) ≤ 4), div_eq_mul_inv,
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), show -(2-p.val) = p.val-2 by ring]
    dsimp [H,K]
    ring
  let D := cube r y
  let D16 := cube (16*r) y
  let D2 := cube (2*r) y
  have hDBall : D = Metric.ball y r :=
    PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube_eq_ball hn hr y
  have hD2Ball : D2 = Metric.ball y (2*r) :=
    PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube_eq_ball hn (by positivity) y
  have hD : IsOpen D := by rw [hDBall]; exact Metric.isOpen_ball
  have hD2 : IsOpen D2 := by rw [hD2Ball]; exact Metric.isOpen_ball
  let : IsFiniteMeasure (volume.restrict D) := by
    apply isFiniteMeasure_restrict.mpr
    rw [hDBall]
    exact Metric.isBounded_ball.measure_lt_top.ne
  have hsmall : D ⊆ D16 := fun x hx i => (hx i).trans_le (by linarith)
  have hsmall2 : D2 ⊆ D16 := fun x hx i => (hx i).trans_le (by linarith)
  have hhalfTime : Ioo (e-H) (e-H/2) ⊆ Ioo (e-H) e :=
    Ioo_subset_Ioo le_rfl (by linarith)
  have hhalfClosed : Icc (e-H) (e-H/2) ⊆ Icc (e-H) e :=
    Icc_subset_Icc le_rfl (by linarith)
  have hDonorCover : closure D ×ˢ Icc (e-H) (e-H/2) ⊆ U :=
    (Set.prod_mono (closure_mono hsmall) hhalfClosed).trans hcover
  have hDonorBound : ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo (e-H) (e-H/2)),
      m ≤ u z ∧ u z ≤ m+ω :=
    hbounds.filter_mono (ae_mono (Measure.restrict_mono (Set.prod_mono hsmall hhalfTime) le_rfl))
  have hGood := ae_donor_slices hu hn y r (e-H) (e-H/2) m (m+ω) hr
    (by linarith) hDonorCover hDonorBound
  let plus := fun z => u z-m
  let minus := fun z => m+ω-u z
  let Donates (v : Space n × ℝ → ℝ) (s : ℝ) : Prop :=
    (1/2:ℝ) * (volume D).toReal ≤ volume.real (D ∩ {x | ω/4 ≤ v (x,s)})
  have hGood' : ∀ᵐ s ∂volume.restrict (Ioo (e-H) (e-H/2)),
      (Integrable (fun x => u (x,s)) (volume.restrict D) ∧ RawRightTrace D s u) ∧
      (Donates plus s ∨ Donates minus s) := by
    filter_upwards [hGood] with s hs
    refine ⟨⟨hs.1, hs.2.1⟩, ?_⟩
    let P := {x | ω/2 ≤ plus (x,s)}
    let M := {x | ω/2 ≤ minus (x,s)}
    have hUnion : ∀ᵐ x ∂volume.restrict D, x ∈ P ∨ x ∈ M := by
      refine Eventually.of_forall fun x => ?_
      change ω/2 ≤ plus (x,s) ∨ ω/2 ≤ minus (x,s)
      dsimp only [plus, minus]
      rcases le_or_gt (ω/2) (u (x,s)-m) with h | h
      · exact Or.inl h
      · exact Or.inr (by linarith)
    have hDonates (v : Space n × ℝ → ℝ)
        (hv : (volume.restrict D).real univ / 2 ≤
          (volume.restrict D).real {x | ω/2 ≤ v (x,s)}) : Donates v s := by
      have hsub : {x | ω/2 ≤ v (x,s)} ⊆ {x | ω/4 ≤ v (x,s)} :=
        fun x hx => (show ω/4 ≤ ω/2 by linarith).trans hx
      have hquarter := hv.trans (measureReal_mono (μ := volume.restrict D) hsub (measure_ne_top _ _))
      simp only [Donates, Measure.real_def] at hquarter ⊢
      rw [Measure.restrict_apply_univ, Measure.restrict_apply' hD.measurableSet, inter_comm _ D]
        at hquarter
      linarith only [hquarter]
    rcases measure_real_half_of_ae_union (volume.restrict D) P M hUnion with hp | hm
    · exact Or.inl (hDonates plus hp)
    · exact Or.inr (hDonates minus hm)
  obtain ⟨s₀, _hs₀, hlim₀, hAt⟩ :=
    exists_strictMono_tendsto_of_ae (by linarith : e-H < e-H/2) hGood'
  have hSigned (v : Space n × ℝ → ℝ) (Gv : Space n × ℝ → HilbertVec n)
      (hv : v = plus ∨ v = minus)
      (hvWeak : _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A U v Gv)
      (hk : (Set.ofPred (fun j => Donates v (s₀ j))).Infinite) :
      ∀ᵐ z ∂volume.restrict (D2 ×ˢ Ioo (e-β*H) e), η*(ω/4) ≤ v z := by
    let k := Nat.nth (fun j => Donates v (s₀ j))
    have hkMono : StrictMono k := Nat.nth_strictMono hk
    let s := s₀ ∘ k
    have hsLim : Tendsto s atTop (𝓝 (e-H/2)) := hlim₀.comp hkMono.tendsto_atTop
    have hs (j : ℕ) : s j ∈ Ioo (e-H) (e-H/2) := (hAt (k j)).1
    have hReceivers (j : ℕ) :
        ∀ᵐ z ∂volume.restrict (D2 ×ˢ Ioo (s j+lag*(H/2)) (s j+H/2)), η*(ω/4) ≤ v z := by
      have hTime : Icc (s j) (s j+H/2) ⊆ Icc (e-H) e :=
        Icc_subset_Icc (hs j).1.le (by linarith [(hs j).2])
      have hTimeOpen : Ioo (s j) (s j+H/2) ⊆ Ioo (e-H) e :=
        Ioo_subset_Ioo (hs j).1.le (by linarith [(hs j).2])
      have hCoverJ : closure D16 ×ˢ Icc (s j) (s j+H/2) ⊆ U :=
        (Set.prod_mono Subset.rfl hTime).trans hcover
      have hBoundsJ := hbounds.filter_mono (ae_mono
        (Measure.restrict_mono (Set.prod_mono (Subset.rfl : D16 ⊆ D16) hTimeOpen) le_rfl))
      have hNonneg : ∀ᵐ z ∂volume.restrict (D16 ×ˢ Ioo (s j) (s j+H/2)), 0 ≤ v z := by
        filter_upwards [hBoundsJ] with z hz
        rcases hv with rfl | rfl
        · exact sub_nonneg.mpr hz.1
        · exact sub_nonneg.mpr hz.2
      have hInt : Integrable (fun x => v (x,s j)) (volume.restrict D) := by
        rcases hv with rfl | rfl
        · exact (hAt (k j)).2.1.1.sub (integrable_const m)
        · exact (integrable_const (m+ω)).sub (hAt (k j)).2.1.1
      have hTrace := right_trace_signed_height (hAt (k j)).2.1.2 v m ω hv
      have hDonate : Donates v (s j) := by
        have hmem : k j ∈ Set.ofPred (fun i => Donates v (s₀ i)) := by
          rw [← Nat.range_nth_of_infinite hk]
          exact ⟨j, rfl⟩
        exact hmem
      have hApply := hpos A hA y (s j) (ω/4) r (by positivity) hr U v Gv hvWeak
      dsimp only at hApply
      rw [hT] at hApply
      exact hApply hCoverJ hNonneg hInt hTrace hDonate
    have hAll : ∀ᵐ z ∂volume, ∀ j,
        z ∈ D2 ×ˢ Ioo (s j+lag*(H/2)) (s j+H/2) → η*(ω/4) ≤ v z := by
      apply ae_all_iff.mpr
      intro j
      exact (ae_restrict_iff' (hD2.prod isOpen_Ioo).measurableSet).mp (hReceivers j)
    apply (ae_restrict_iff' (hD2.prod isOpen_Ioo).measurableSet).mpr
    filter_upwards [hAll] with z hz hmem
    have hlo : z.2 - H/2 < e-H/2 := by linarith [hmem.2.2]
    obtain ⟨j, hj⟩ := (hsLim.eventually (eventually_gt_nhds hlo)).exists
    have hLeft : s j+lag*(H/2) < z.2 := by
      have hs' := (hs j).2
      have hmem' := hmem.2.1
      dsimp [β] at hmem'
      linarith
    exact hz j ⟨hmem.1, hLeft, by linarith⟩
  have hTargetTime : Ioo (e-β*H) e ⊆ Ioo (e-H) e :=
    Ioo_subset_Ioo (by nlinarith [hβ.2]) le_rfl
  have hTargetBound := hbounds.filter_mono
    (ae_mono (Measure.restrict_mono (Set.prod_mono hsmall2 hTargetTime) le_rfl))
  by_cases hPlus : (Set.ofPred (fun j => Donates plus (s₀ j))).Infinite
  · have hWeak : _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A U plus G := by
      simpa only [plus, sub_eq_add_neg] using (hu.add_const (-m)).to_super_and_sub.1
    have hFloor := hSigned plus G (Or.inl rfl) hWeak hPlus
    refine ⟨m+η*ω/4, ?_⟩
    filter_upwards [hTargetBound, hFloor] with z hz hf
    dsimp [plus] at hf
    dsimp [θ]
    constructor <;> nlinarith [hz.2, hf]
  · have hMinus : (Set.ofPred (fun j => Donates minus (s₀ j))).Infinite := by
      by_contra hnMinus
      have hunion : Set.ofPred (fun j => Donates plus (s₀ j)) ∪
          Set.ofPred (fun j => Donates minus (s₀ j)) = Set.univ := by
        ext j
        simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact (hAt j).2.2
      exact Set.infinite_univ (hunion ▸ (Set.not_infinite.mp hPlus).union (Set.not_infinite.mp hnMinus))
    have hWeak : _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A U minus (-G) := by
      simpa only [minus, neg_zero] using
        (hu.const_sub (ν := ν) (Λ := Λ) (m+ω)).to_super_and_sub.1
    have hFloor := hSigned minus (-G) (Or.inr rfl) hWeak hMinus
    refine ⟨m, ?_⟩
    filter_upwards [hTargetBound, hFloor] with z hz hf
    dsimp [minus] at hf
    dsimp [θ]
    exact ⟨hz.1, by nlinarith⟩

/-- Turn geometric oscillation decay into a power bound at any positive distance. -/
private theorem oscillation_le_rpow {d r σ θ α : ℝ}
    (hd : 0 < d) (hr : 0 < r) (hσ : 0 < σ) (hσ₁ : σ < 1)
    (hα : 0 < α) (hpower : σ ^ α = θ) (w : ℝ)
    (hunit : w ≤ 1) (hsmall : ∀ j : ℕ, d < r * σ ^ j → w ≤ θ ^ j) :
    w ≤ ((r * σ) ^ α)⁻¹ * d ^ α := by
  have hbase : 0 < (r * σ) ^ α := Real.rpow_pos_of_pos (mul_pos hr hσ) _
  rw [← div_eq_inv_mul, le_div_iff₀ hbase]
  by_cases hlarge : r ≤ d
  · calc
      w * (r * σ) ^ α ≤ 1 * (r * σ) ^ α := mul_le_mul_of_nonneg_right hunit hbase.le
      _ = (r * σ) ^ α := one_mul _
      _ ≤ d ^ α := Real.rpow_le_rpow (mul_nonneg hr.le hσ.le)
        ((mul_le_of_le_one_right hr.le hσ₁.le).trans hlarge) hα.le
  · have hlim : Tendsto (fun j : ℕ => r * σ ^ j) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hσ.le hσ₁).const_mul r
    have hex : ∃ j : ℕ, r * σ ^ j ≤ d :=
      ((hlim.eventually (gt_mem_nhds hd)).mono fun _ hj => hj.le).exists
    have hfind := Nat.find_spec hex
    cases hj : Nat.find hex with
    | zero =>
        rw [hj, pow_zero, mul_one] at hfind
        exact (hlarge hfind).elim
    | succ j =>
        have hjlt : j < Nat.find hex := by rw [hj]; exact Nat.lt_succ_self j
        have hprev : d < r * σ ^ j := lt_of_not_ge (Nat.find_min hex hjlt)
        rw [hj] at hfind
        have hpowj : (σ ^ j) ^ α = θ ^ j := by
          calc
            (σ ^ j) ^ α = (σ ^ (j : ℝ)) ^ α := by rw [Real.rpow_natCast]
            _ = (σ ^ α) ^ (j : ℝ) := by
              rw [← Real.rpow_mul hσ.le, ← Real.rpow_mul hσ.le, mul_comm (j : ℝ) α]
            _ = θ ^ j := by rw [hpower, Real.rpow_natCast]
        have hpow : θ ^ j * (r * σ) ^ α = (r * σ ^ (j + 1)) ^ α := by
          rw [pow_succ, ← mul_assoc, mul_right_comm r, Real.mul_rpow (mul_nonneg hr.le hσ.le)
            (pow_nonneg hσ.le j), hpowj, mul_comm]
        calc
          w * (r * σ) ^ α ≤ θ ^ j * (r * σ) ^ α :=
            mul_le_mul_of_nonneg_right (hsmall j hprev) hbase.le
          _ = (r * σ ^ (j + 1)) ^ α := hpow
          _ ≤ d ^ α := Real.rpow_le_rpow (mul_nonneg hr.le (pow_nonneg hσ.le _)) hfind hα.le

/-- Restrict an a.e. interval bound to an open subset and pass to the continuous representative. -/
private theorem pointwise_interval {n : ℕ} {S U : Set (Space n × ℝ)} (hS : IsOpen S)
    (hSU : S ⊆ U) {u v : Space n × ℝ → ℝ} (hv : ContinuousOn v U)
    (hvu : v =ᵐ[volume.restrict U] u) {a b : ℝ}
    (hbound : ∀ᵐ z ∂volume.restrict S, a ≤ u z ∧ u z ≤ b) :
    ∀ z ∈ S, a ≤ v z ∧ v z ≤ b :=
  Regularity.Internal.eqOn_overlap_and_bounds_of_continuous_representatives.2.1
    S u v a b hS (hv.mono hSU) (ae_restrict_of_ae_restrict_of_subset hSU hvu) hbound

/-- The compact-buffer and representative argument for geometrically shrinking interval bounds. -/
private theorem compact_modulus_of_ae_ball_bounds {n : ℕ}
    (U : Set (Space n × ℝ)) (hU : IsOpen U) (K : Set (Space n × ℝ))
    (hK : IsCompact K) (hKU : K ⊆ U) (M ω σ θ : ℝ)
    (hω : 0 < ω) (hMω : 2 * M ≤ ω) (hσ : 0 < σ) (hσθ : σ ≤ θ)
    (hθ : θ < 1) (r : ℝ → ℝ) (hr : ∀ δ > 0, 0 < r δ ∧ r δ ≤ δ) :
    ∃ α C : ℝ, 0 < α ∧ α ≤ 1 ∧ 0 < C ∧
      ∀ (u : Space n × ℝ → ℝ),
        (∀ᵐ z ∂volume.restrict U, |u z| ≤ M) →
        (∀ (x : Space n × ℝ) (δ : ℝ), 0 < δ → Metric.ball x δ ⊆ U →
          ∀ j : ℕ, ∃ a : ℝ, ∀ᵐ z ∂volume.restrict (Metric.ball x (r δ * σ ^ j)),
            a ≤ u z ∧ u z ≤ a + ω * θ ^ j) →
        ∃ v : Space n × ℝ → ℝ, ContinuousOn v U ∧ v =ᵐ[volume.restrict U] u ∧
          ∀ x ∈ K, ∀ y ∈ K, |v x - v y| ≤ C * dist x y ^ α := by
  classical
  have hθ₀ := hσ.trans_le hσθ
  have hσ₁ := hσθ.trans_lt hθ
  let α := Real.log θ / Real.log σ
  have hlogσ := Real.log_neg hσ hσ₁
  have hα : 0 < α := div_pos_of_neg_of_neg (Real.log_neg hθ₀ hθ) hlogσ
  have hα₁ : α ≤ 1 := by
    apply (div_le_iff_of_neg hlogσ).mpr
    simpa only [one_mul] using Real.log_le_log hσ hσθ
  have hpower : σ ^ α = θ := by
    rw [Real.rpow_def_of_pos hσ]
    have hlog : Real.log σ * α = Real.log θ := by
      dsimp only [α]
      field_simp [hlogσ.ne]
    rw [hlog, Real.exp_log hθ₀]
  obtain ⟨δK, hδK, hKδ⟩ := hK.exists_thickening_subset_open hU hKU
  have hRK := (hr δK hδK).1
  let C := ω * ((r δK * σ) ^ α)⁻¹
  refine ⟨α, C, hα, hα₁, mul_pos hω
    (inv_pos.mpr (Real.rpow_pos_of_pos (mul_pos hRK hσ) _)), ?_⟩
  intro u hub hinterval
  have hlocal (x : U) : ∃ δ > 0, Metric.ball (x : Space n × ℝ) δ ⊆ U :=
    Metric.isOpen_iff.mp hU x x.property
  choose δ hδ hδsub using hlocal
  let B (x : U) (j : ℕ) := Metric.ball (x : Space n × ℝ) (r (δ x) * σ ^ j)
  obtain ⟨v, hv, hvae⟩ := Regularity.exists_continuous_representative_of_ae_interval_bounds
    U hU B (fun _ _ => Metric.isOpen_ball)
    (fun x j => Metric.mem_ball_self (mul_pos (hr (δ x) (hδ x)).1 (pow_pos hσ j)))
    (fun _ j => ω * θ ^ j)
    (fun _ => by
      simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ₀.le hθ).const_mul ω)
    u (fun x j => by
      obtain ⟨a, ha⟩ := hinterval x (δ x) (hδ x) (hδsub x) j
      exact ⟨a, a + ω * θ ^ j, add_sub_cancel_left _ _, ha⟩)
  have hbound := pointwise_interval hU Subset.rfl hv hvae (hub.mono fun _ hz => abs_le.mp hz)
  refine ⟨v, hv, hvae, ?_⟩
  intro x hx y hy
  by_cases hxy : x = y
  · subst y
    simp [Real.zero_rpow hα.ne']
  have hdist : 0 < dist x y := dist_pos.mpr hxy
  have hw : |v x - v y| / ω ≤ ((r δK * σ) ^ α)⁻¹ * dist x y ^ α := by
    apply oscillation_le_rpow hdist hRK hσ hσ₁ hα hpower
    · rw [div_le_iff₀ hω, one_mul, abs_le]
      have hxb := hbound x (hKU hx)
      have hyb := hbound y (hKU hy)
      constructor <;> linarith only [hxb.1, hxb.2, hyb.1, hyb.2, hMω]
    · intro j hd
      let S := Metric.ball x (r δK * σ ^ j)
      have h0 : Metric.ball x δK ⊆ U := (Metric.ball_subset_thickening hx δK).trans hKδ
      have hS : S ⊆ U :=
        (Metric.ball_subset_ball
          ((mul_le_of_le_one_right hRK.le (pow_le_one₀ hσ.le hσ₁.le)).trans
            (hr δK hδK).2)).trans h0
      obtain ⟨a, ha⟩ := hinterval x δK hδK h0 j
      have hp := pointwise_interval Metric.isOpen_ball hS hv hvae ha
      have hxb := hp x (Metric.mem_ball_self (mul_pos hRK (pow_pos hσ j)))
      have hyb := hp y (Metric.mem_ball.mpr (by rwa [dist_comm]))
      rw [div_le_iff₀ hω, abs_le]
      rw [mul_comm (θ ^ j) ω]
      constructor <;> linarith only [hxb.1, hxb.2, hyb.1, hyb.2]
  exact (div_le_iff₀ hω).mp hw |>.trans_eq (by dsimp only [C]; ring)

/-- Shrink the metric cube and its time interval so that both fit in the
terminal region of the oscillation contraction. -/
private theorem exists_contraction_scale (p : Exponent) {β : ℝ} (θ : ℝ) (hβ : 0 < β) :
    ∃ σ > 0, σ ≤ 1/8 ∧ θ^(2-p.val)*σ^p.val < β := by
  let f (s : ℝ) := θ^(2-p.val)*s^p.val
  have hc : Continuous f := (Real.continuous_rpow_const p.pos.le).const_mul _
  have hev : ∀ᶠ s in 𝓝 0, f s < β := hc.continuousAt
    (gt_mem_nhds (by simpa only [f, Real.zero_rpow p.pos.ne', mul_zero] using hβ))
  obtain ⟨ε,hε,hfit⟩ := Metric.eventually_nhds_iff.mp hev
  let σ : ℝ := min (1/8) (ε/2)
  have hσ : 0 < σ := lt_min (by norm_num) (half_pos hε)
  have hσd : dist σ 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hσ]
    exact (min_le_right _ _).trans_lt (half_lt_self hε)
  exact ⟨σ,hσ,min_le_left _ _,hfit hσd⟩

private theorem cube_eq_metric_ball {n : ℕ} (a : ℝ) (x : Space n) (ha : 0 < a) :
    Continuity.cube a x = Metric.ball x a := by
  ext y
  show (∀ i, |y i - x i| < a) ↔ dist y x < a
  rw [dist_eq_norm, pi_norm_lt_iff ha]
  simp only [Pi.sub_apply, Real.norm_eq_abs]

/-- A fixed-top contraction gives a uniform compact modulus. At each scale
choose a top so that the requested center lies in the middle of that scale's
time interval. -/
private theorem compact_modulus_of_contraction {n : ℕ} (p : Exponent) (ν Λ : ℝ)
    {κ β θ : ℝ} (hκ : 0 < κ) (hβ : β ∈ Ioo 0 1) (hθ : θ ∈ Ioo 0 1)
    (hcontract : ContractionEstimate n p ν Λ κ β θ)
    (U : Set (Space n × ℝ)) (hU : IsOpen U)
    (K : Set (Space n × ℝ)) (hK : IsCompact K) (hKU : K ⊆ U) (M : ℝ) :
    ∃ α C : ℝ, 0 < α ∧ α ≤ 1 ∧ 0 < C ∧
      ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
        (u : Space n × ℝ → ℝ), PParabolic.Coefficient.IsWeakSolution p A U u →
        (∀ᵐ z ∂volume.restrict U, |u z| ≤ M) →
        ∃ v : Space n × ℝ → ℝ, ContinuousOn v U ∧ v =ᵐ[volume.restrict U] u ∧
          ∀ x ∈ K, ∀ y ∈ K, |v x - v y| ≤ C * dist x y ^ α := by
  classical
  obtain ⟨σ,hσ,hσ₁,hclock⟩ := exists_contraction_scale p θ hβ.1
  let q := θ^(2-p.val)*σ^p.val
  have hq : 0 < q := mul_pos (Real.rpow_pos_of_pos hθ.1 _) (Real.rpow_pos_of_pos hσ _)
  have hq₁ : q < 1 := hclock.trans hβ.2
  let τ := min σ (min q θ)
  have hτ : 0 < τ := lt_min hσ (lt_min hq hθ.1)
  have hτσ : τ ≤ σ := min_le_left _ _
  have hτq : τ ≤ q := (min_le_right _ _).trans (min_le_left _ _)
  have hτθ : τ ≤ θ := (min_le_right _ _).trans (min_le_right _ _)
  let ω : ℝ := max 1 (2 * M)
  have hω : 0 < ω := zero_lt_one.trans_le (le_max_left _ _)
  have hMω : 2 * M ≤ ω := le_max_right _ _
  let H₀ (R : ℝ) := κ * ω ^ (2 - p.val) * R ^ p.val
  have hH₀ (R : ℝ) (hR : 0 < R) : 0 < H₀ R :=
    mul_pos (mul_pos hκ (Real.rpow_pos_of_pos hω _)) (Real.rpow_pos_of_pos hR _)
  have hRadius (δ : ℝ) (hδ : 0 < δ) :
      ∃ R : ℝ, 0 < R ∧ 16 * R < δ ∧ H₀ R < δ := by
    have hc : Continuous (fun R : ℝ => max (16 * R) (H₀ R)) :=
      (continuous_const.mul continuous_id).max
        ((Real.continuous_rpow_const p.pos.le).const_mul _)
    have hlim : ∀ᶠ R : ℝ in 𝓝 0, max (16 * R) (H₀ R) < δ :=
      hc.continuousAt (gt_mem_nhds (by simpa [H₀, Real.zero_rpow p.pos.ne'] using hδ))
    obtain ⟨ε, hε, hεroom⟩ := Metric.eventually_nhds_iff.mp hlim
    have hlt : dist (ε / 2) 0 < ε := by
      simpa only [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)] using half_lt_self hε
    have hfit := max_lt_iff.mp (hεroom hlt)
    exact ⟨ε / 2, half_pos hε, hfit.1, hfit.2⟩
  choose R hR hspace htime using hRadius
  let r (δ : ℝ) := if hδ : 0 < δ then min (16 * R δ hδ) (H₀ (R δ hδ) / 2) else 0
  have hr (δ : ℝ) (hδ : 0 < δ) : 0 < r δ ∧ r δ ≤ δ := by
    simp only [r, dif_pos hδ]
    exact ⟨lt_min (mul_pos (by norm_num) (hR δ hδ)) (half_pos (hH₀ _ (hR δ hδ))),
      (min_le_left _ _).trans (hspace δ hδ).le⟩
  obtain ⟨α,C,hα,hα₁,hC,hcompact⟩ :=
    compact_modulus_of_ae_ball_bounds U hU K hK hKU M ω τ θ hω hMω hτ hτθ hθ.2 r hr
  refine ⟨α,C,hα,hα₁,hC,?_⟩
  intro A hA u hu hbound
  obtain ⟨G,hG⟩ := hu
  apply hcompact u hbound
  intro x δ hδ hx j
  let R₀ := R δ hδ
  let Rj (i : ℕ) := σ^i * R₀
  let ωj (i : ℕ) := θ^i * ω
  let H (i : ℕ) := H₀ R₀ * q^i
  let e := x.2 + H j / 2
  let S (i : ℕ) := Continuity.cube (16 * Rj i) x.1 ×ˢ Ioo (e-H i) e
  have hRp (i : ℕ) : 0 < Rj i := mul_pos (pow_pos hσ _) (hR δ hδ)
  have hωp (i : ℕ) : 0 < ωj i := mul_pos (pow_pos hθ.1 _) hω
  have hHp (i : ℕ) : 0 < H i := mul_pos (hH₀ R₀ (hR δ hδ)) (pow_pos hq _)
  have hHle (i : ℕ) : H i ≤ H₀ R₀ :=
    mul_le_of_le_one_right (hH₀ R₀ (hR δ hδ)).le (pow_le_one₀ hq.le hq₁.le)
  have htime_eq (i : ℕ) : κ * (ωj i)^(2-p.val) * (Rj i)^p.val = H i := by
    dsimp only [ωj, Rj, H, H₀, q]
    rw [Real.mul_rpow (pow_nonneg hθ.1.le _) hω.le,
      Real.mul_rpow (pow_nonneg hσ.le _) (hR δ hδ).le, mul_pow,
      ← Real.rpow_natCast_mul hθ.1.le, ← Real.rpow_natCast_mul hσ.le,
      mul_comm (i:ℝ) (2-p.val), mul_comm (i:ℝ) p.val,
      Real.rpow_mul_natCast hθ.1.le, Real.rpow_mul_natCast hσ.le]
    ring
  have hfit (i : ℕ) : closure (Continuity.cube (16*Rj i) x.1) ×ˢ Icc (e-H i) e ⊆ U := by
    intro z hz
    apply hx
    apply Metric.mem_ball.mpr
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq]
    constructor
    · have heq := cube_eq_metric_ball (16*Rj i) x.1 (mul_pos (by norm_num) (hRp i))
      have hsp : dist z.1 x.1 ≤ 16*Rj i := by
        exact (closure_minimal (fun y hy => (Metric.mem_ball.mp hy).le)
          (isClosed_le (continuous_id.dist continuous_const) continuous_const))
          (by simpa only [heq] using hz.1)
      have hRle : Rj i ≤ R₀ :=
        mul_le_of_le_one_left (hR δ hδ).le (pow_le_one₀ hσ.le (hσ₁.trans (by norm_num)))
      exact (hsp.trans (mul_le_mul_of_nonneg_left hRle (by norm_num))).trans_lt (hspace δ hδ)
    · apply abs_lt.mpr
      have hlo := hz.2.1
      have hhi := hz.2.2
      dsimp only [e] at hlo hhi
      constructor <;> linarith only [hlo,hhi,htime δ hδ,hHle i,hHle j,hHp j]
  have hnest (i : ℕ) : S (i+1) ⊆ Continuity.cube (2*Rj i) x.1 ×ˢ Ioo (e-β*H i) e := by
    apply Set.prod_mono
    · rw [cube_eq_metric_ball _ _ (mul_pos (by norm_num) (hRp _)),
        cube_eq_metric_ball _ _ (mul_pos (by norm_num) (hRp _))]
      apply Metric.ball_subset_ball
      have h : Rj (i+1) = σ * Rj i := by dsimp only [Rj]; rw [pow_succ]; ring
      rw [h, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith only [hσ₁]) (hRp i).le
    · apply Ioo_subset_Ioo_left
      have h : H (i+1) = q * H i := by dsimp only [H]; rw [pow_succ]; ring
      rw [h]
      exact sub_le_sub_left (mul_le_mul_of_nonneg_right hclock.le (hHp i).le) _
  have hinterval (i : ℕ) : ∃ k : ℝ, ∀ᵐ z ∂volume.restrict (S i), k ≤ u z ∧ u z ≤ k+ωj i := by
    induction i with
    | zero =>
      have hS0 : S 0 ⊆ U := (Set.prod_mono subset_closure Ioo_subset_Icc_self).trans (hfit 0)
      refine ⟨-M, (ae_restrict_of_ae_restrict_of_subset hS0 hbound).mono ?_⟩
      intro z hz
      have ha := abs_le.mp hz
      have heq : ωj 0 = ω := by simp only [ωj,pow_zero,one_mul]
      exact ⟨ha.1, ha.2.trans (by rw [heq]; linarith only [hMω])⟩
    | succ i hi =>
      obtain ⟨k,hk⟩ := hi
      obtain ⟨l,hl⟩ := hcontract A hA U u G hG x.1 e k (Rj i) (ωj i) (hRp i) (hωp i)
        (by simpa only [htime_eq i] using hfit i)
        (by simpa only [htime_eq i] using hk)
      rw [htime_eq i] at hl
      have hw : ωj (i+1) = θ * ωj i := by dsimp only [ωj]; rw [pow_succ]; ring
      exact ⟨l, by rw [hw]; exact ae_restrict_of_ae_restrict_of_subset (hnest i) hl⟩
  obtain ⟨k,hk⟩ := hinterval j
  refine ⟨k, ?_⟩
  have hball : Metric.ball x (r δ * τ^j) ⊆ S j := by
    intro z hz
    have hd := Metric.mem_ball.mp hz
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq] at hd
    have hs : r δ ≤ 16*R₀ := by simp only [r, dif_pos hδ]; exact min_le_left _ _
    have ht : r δ ≤ H₀ R₀ / 2 := by simp only [r, dif_pos hδ]; exact min_le_right _ _
    refine ⟨?_,?_⟩
    · rw [cube_eq_metric_ball _ _ (mul_pos (by norm_num) (hRp j))]
      apply Metric.mem_ball.mpr
      refine hd.1.trans_le ?_
      calc
        r δ * τ^j ≤ (16*R₀)*σ^j :=
          mul_le_mul hs (pow_le_pow_left₀ hτ.le hτσ _) (pow_nonneg hτ.le _) (by positivity [hR δ hδ])
        _ = 16 * Rj j := by dsimp only [Rj]; ring
    · have hh : r δ * τ^j ≤ H j / 2 := by
        calc
          _ ≤ (H₀ R₀ / 2)*q^j :=
            mul_le_mul ht (pow_le_pow_left₀ hτ.le hτq _) (pow_nonneg hτ.le _)
              (half_pos (hH₀ _ (hR δ hδ))).le
          _ = H j / 2 := by dsimp only [H]; ring
      have hab := abs_lt.mp (hd.2.trans_le hh)
      change e-H j < z.2 ∧ z.2 < e
      dsimp only [e]
      constructor <;> linarith only [hab.1,hab.2]
  simpa only [ωj, mul_comm ω (θ^j)] using ae_restrict_of_ae_restrict_of_subset hball hk

public section

/-- Bounded homogeneous solutions have continuous representatives with one Hölder
modulus on the compact interior set for all fields with the prescribed bounds. -/
theorem _root_.PParabolic.Coefficient.Internal.sourceFreeInteriorHolder {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (ν Λ : ℝ) (U K : Set (Space n × ℝ))
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) (M : ℝ) :
    ∃ α C : ℝ, 0 < α ∧ α ≤ 1 ∧ 0 < C ∧
      ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
        (u : Space n × ℝ → ℝ), PParabolic.Coefficient.IsWeakSolution p A U u →
        (∀ᵐ z ∂volume.restrict U, |u z| ≤ M) →
        ∃ v : Space n × ℝ → ℝ, ContinuousOn v U ∧ v =ᵐ[volume.restrict U] u ∧
          ∀ x ∈ K, ∀ y ∈ K, |v x - v y| ≤ C * dist x y ^ α := by
  by_cases h : 0 < ν ∧ 0 < Λ
  · have hpos : ∃ η c lag : ℝ, η ∈ Ioo 0 1 ∧ 0 < c ∧ lag ∈ Ioo 0 1 ∧
        PositivityEstimate n p ν Λ (1/2) η c lag := by
      rcases (isWienerExponent_iff n p).mp hp with ⟨_, hp⟩ | hp
      · obtain ⟨η, δ, ε, hη, hδ, hε, hEst⟩ :=
          Internal.structural_singular_positivity hn p hp ν Λ
        exact ⟨η, δ, 1 - ε, hη, hδ.1,
          ⟨sub_pos.mpr hε.2, sub_lt_self _ hε.1⟩, hEst⟩
      · obtain ⟨η, δ, b, hη, hδ, hb, hEst⟩ :=
          exists_degenerate_positivity n hn p hp h.1 h.2
            (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
        exact ⟨η, _, 1 / 2, hη,
          mul_pos (mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hb) _)
            (Real.rpow_pos_of_pos hη.1 _)) hδ.1, by norm_num, hEst⟩
    obtain ⟨η, c, lag, hη, hc, hlag, hEst⟩ := hpos
    obtain ⟨κ, β, θ, hκ, hβ, hθ, hcontract⟩ :=
      exists_contraction_of_positivity_estimate (by omega : 1 ≤ n) hη hc hlag hEst
    exact compact_modulus_of_contraction p ν Λ hκ hβ hθ hcontract U hU K hK hKU M
  · refine ⟨1, 1, zero_lt_one, le_rfl, zero_lt_one, ?_⟩
    intro A hA
    exact (h ⟨hA.ν_pos, hA.Λ_pos⟩).elim

/-- A fixed height bound gives one interior modulus for all Wiener fields with
the prescribed structural bounds. -/
theorem _root_.PParabolic.Coefficient.Internal.sourceFreeFamilyModulus {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ)
    (B : ℝ) (U K : Set (Space n × ℝ)) (hU : IsOpen U) (hK : IsCompact K) (hsub : K ⊆ U) :
    ∀ e : ℝ, 0 < e → ∃ δ : ℝ, 0 < δ ∧
      ∀ (A : StructureOperator n) [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A],
      ∀ (u : Space n × ℝ → ℝ), _root_.PParabolic.Coefficient.IsWeakSolution p A U u →
        (∀ᵐ z ∂volume.restrict U, u z ∈ Icc 0 B) →
        ∃ v : Space n × ℝ → ℝ, ContinuousOn v U ∧ v =ᵐ[volume.restrict U] u ∧
          ∀ x ∈ K, ∀ y ∈ K, dist x y < δ → dist (v x) (v y) ≤ e := by
  intro e he
  obtain ⟨α, C, hα, _, hC, hholder⟩ := sourceFreeInteriorHolder hn p hp ν Λ U K hU hK hsub |B|
  have heC : 0 < e / C := div_pos he hC
  refine ⟨(e / C) ^ α⁻¹, Real.rpow_pos_of_pos heC _, ?_⟩
  intro A hA u hu hbound
  have habs : ∀ᵐ z ∂volume.restrict U, |u z| ≤ |B| :=
    hbound.mono fun z hz => (abs_of_nonneg hz.1).trans_le (hz.2.trans (le_abs_self B))
  obtain ⟨v, hv, hvae, hosc⟩ := hholder A u hu habs
  refine ⟨v, hv, hvae, ?_⟩
  intro x hx y hy hxy
  calc
    dist (v x) (v y) = |v x - v y| := Real.dist_eq _ _
    _ ≤ C * dist x y ^ α := hosc x hx y hy
    _ ≤ C * ((e / C) ^ α⁻¹) ^ α :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hxy.le hα.le) hC.le
    _ = e := by rw [Real.rpow_inv_rpow heC.le hα.ne', mul_div_cancel₀ _ hC.ne']

end

end PParabolic.Coefficient.Internal
