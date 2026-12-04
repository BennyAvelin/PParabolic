/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.FunctionSpaces.Sobolev.Periodic.PhysicalTorus
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.MeasureTheory.Group.Measure

@[expose] public section

open MeasureTheory Set Topology

namespace PParabolic.FunctionSpaces.Internal.Periodic

theorem measurePreserving_add_torus {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)] (y : FlatTorus n ℓ) :
    MeasurePreserving (fun z => z + y) (torusVolume n ℓ) (torusVolume n ℓ) := by
  let μ : Fin n → Measure (AddCircle ℓ) := fun _ => volume
  have hcoord (i : Fin n) :
      MeasurePreserving (fun z : AddCircle ℓ => z + y i) (μ i) (μ i) := by
    simpa [μ, add_comm] using measurePreserving_add_right (volume : Measure (AddCircle ℓ)) (y i)
  have h := measurePreserving_pi μ μ hcoord
  change MeasurePreserving (fun z i => z i + y i)
    (Measure.pi (fun _ : Fin n => (volume : Measure (AddCircle ℓ))))
    (Measure.pi (fun _ : Fin n => (volume : Measure (AddCircle ℓ))))
  exact h

theorem torusVolume_ball_pos {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)] (z : FlatTorus n ℓ)
    {r : ℝ} (hr : 0 < r) :
    0 < torusVolume n ℓ (Metric.ball z r) ∧
      torusVolume n ℓ (Metric.ball z r) = torusVolume n ℓ (Metric.ball 0 r) := by
  constructor
  · exact Metric.measure_ball_pos (torusVolume n ℓ) z hr
  · let f : FlatTorus n ℓ → FlatTorus n ℓ := fun w => w + z
    have hf := measurePreserving_add_torus z
    have hpre : f ⁻¹' Metric.ball z r = Metric.ball 0 r := by
      ext w
      simp [f, Metric.mem_ball, dist_eq_norm, sub_eq_add_neg, add_assoc, add_comm]
    calc
      torusVolume n ℓ (Metric.ball z r) =
          ((torusVolume n ℓ).map f) (Metric.ball z r) := by rw [hf.map_eq]
      _ = torusVolume n ℓ (f ⁻¹' Metric.ball z r) :=
        Measure.map_apply hf.measurable measurableSet_ball
      _ = torusVolume n ℓ (Metric.ball 0 r) := by rw [hpre]

theorem quotient_dist_le {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)] (x y : Space n) :
    dist (quotient ℓ x) (quotient ℓ y) ≤ ‖x - y‖ ∧
      dist (quotient ℓ x) (quotient ℓ y) ≤ ‖HilbertVec.ofVec (x - y)‖ := by
  constructor
  · rw [dist_pi_le_iff (norm_nonneg _)]
    intro i
    rw [dist_eq_norm]
    calc
      ‖(x i : AddCircle ℓ) - (y i : AddCircle ℓ)‖ =
          ‖((x - y) i : AddCircle ℓ)‖ := by simp
      _ ≤ ‖(x - y) i‖ := QuotientAddGroup.norm_mk_le_norm
      _ ≤ ‖x - y‖ := norm_le_pi_norm _ _
  · rw [dist_pi_le_iff (norm_nonneg _)]
    intro i
    rw [dist_eq_norm]
    calc
      ‖(x i : AddCircle ℓ) - (y i : AddCircle ℓ)‖ =
          ‖((x - y) i : AddCircle ℓ)‖ := by simp
      _ ≤ ‖(x - y) i‖ := QuotientAddGroup.norm_mk_le_norm
      _ = ‖(HilbertVec.ofVec (x - y)) i‖ := rfl
      _ ≤ ‖HilbertVec.ofVec (x - y)‖ := PiLp.norm_apply_le _ _

theorem chartRep_norm_eq_dist {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)] (z : FlatTorus n ℓ) :
    ‖chartRep ℓ z‖ = dist z 0 := by
  rw [dist_eq_norm]
  rw [Pi.norm_def, Pi.norm_def]
  congr 1
  apply Finset.sup_congr rfl
  intro i hi
  have hℓ : 0 < ℓ := Fact.out
  have hco := congrFun (quotient_chartRep ℓ z) i
  have hco' : (chartRep ℓ z i : AddCircle ℓ) = z i := by
    simpa [quotient] using hco
  have hi' := (AddCircle.equivIoc ℓ (-(ℓ / 2)) (z i)).2
  have hi'' : chartRep ℓ z i ∈ Ioc (-(ℓ / 2)) (-(ℓ / 2) + ℓ) := by
    simpa [chartRep] using hi'
  have habs : |chartRep ℓ z i| ≤ ℓ / 2 := by
    rw [abs_le]
    constructor <;> linarith [hi''.1, hi''.2, hℓ]
  have habs' : |chartRep ℓ z i| ≤ |ℓ| / 2 := by
    rwa [abs_of_pos hℓ]
  have hnorm : ‖z i‖ = |chartRep ℓ z i| := by
    rw [← hco']
    exact (AddCircle.norm_coe_eq_abs_iff ℓ (ne_of_gt hℓ)).2 habs'
  have hnn : ‖chartRep ℓ z i‖₊ = ‖z i‖₊ := by
    apply NNReal.coe_injective
    rw [coe_nnnorm, coe_nnnorm, Real.norm_eq_abs]
    exact hnorm.symm
  simpa only [sub_zero] using hnn

theorem continuous_torus_ae_le {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)]
    {f g : FlatTorus n ℓ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ᵐ z ∂(torusVolume n ℓ), f z ≤ g z) :
    ∀ z, f z ≤ g z := by
  intro z
  by_contra hfg
  have hz : g z < f z := lt_of_not_ge hfg
  let s : Set (FlatTorus n ℓ) := {w | g w < f w}
  have hs : IsOpen s := isOpen_lt hg hf
  have hsnull : torusVolume n ℓ s = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [h] with w hw
    exact not_lt_of_ge hw
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hs z hz
  have hballpos : 0 < torusVolume n ℓ (Metric.ball z r) :=
    (torusVolume_ball_pos z hr).1
  have hpos : 0 < torusVolume n ℓ s :=
    lt_of_lt_of_le hballpos (measure_mono hball)
  exact (ne_of_gt hpos) hsnull

end PParabolic.FunctionSpaces.Internal.Periodic
