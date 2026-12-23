/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.Exponent
public import PParabolic.Analysis.Euclidean
public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.Equation.Weak.RawOpen
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Topology.Defs.Basic
public import Mathlib.Order.Filter.Defs
public import PParabolic.Equation.Scaling.Definitions
public import PParabolic.Equation.Scaling.Geometry
public import PParabolic.Regularity.Degenerate.MeasureToPointBackwardEnergy
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import PParabolic.Regularity.Continuity.RawTruncationEnergy
import PParabolic.Regularity.Continuity.IntrinsicAffineEnergyTransport
import PParabolic.Regularity.Continuity.BackwardMeasureToPoint
import PParabolic.Regularity.Degenerate.MeasureToPoint.CylinderGeometry

import PParabolic.Regularity.Continuity.LowerTruncationEnergy
import PParabolic.Analysis.SmoothCompactCutoff
public import PParabolic.Equation.Weak.JointTest
import PParabolic.Equation.Weak.TruncatedEnergy
import PParabolic.Equation.Weak.TruncatedEnergySteps
import PParabolic.Equation.Weak.WeakTruncation
import PParabolic.Regularity.Continuity.ZeroSetPoincareOnCube
import PParabolic.Regularity.Continuity.RawTruncationEnergy
import Mathlib.Tactic

import PParabolic.Regularity.Continuity.StrictBandEnergy.StrictSliceVectorBands
namespace Wiener
end Wiener


public section

open Set MeasureTheory
open Filter
open scoped ENNReal NNReal Topology


namespace Wiener

private def dr64TimeWindow (S : ℝ) (N : ℕ) : Set ℝ :=
  Ioo (S/8 + S/(8*((N:ℝ)+1))) (S - S/(8*((N:ℝ)+1)))

private theorem dr64TimeWindow_cover {S : ℝ} (hS : 0 < S) :
    (⋃ N : ℕ, dr64TimeWindow S N) = Ioo (S/8) S := by
  ext t
  constructor
  · intro ht
    rcases mem_iUnion.mp ht with ⟨N, hN⟩
    dsimp [dr64TimeWindow] at hN
    have hd : 0 < S/(8*((N:ℝ)+1)) := by positivity
    constructor
    · have hleft : S/8 < S/8 + S/(8*((N:ℝ)+1)) := by linarith
      exact hleft.trans hN.1
    · have hright : S - S/(8*((N:ℝ)+1)) < S := by linarith
      exact hN.2.trans hright
  · intro ht
    have hdelta : 0 < min (t-S/8) (S-t) := by
      apply lt_min <;> linarith [ht.1, ht.2]
    obtain ⟨N, hN⟩ := exists_nat_gt (S/(8*min (t-S/8) (S-t)))
    have hratio : S/(8*min (t-S/8) (S-t)) < (N:ℝ) := by
      exact_mod_cast hN
    have hmul' : S < (N:ℝ)*(8*min (t-S/8) (S-t)) :=
      (div_lt_iff₀ (by positivity : 0 < 8*min (t-S/8) (S-t))).mp hratio
    have hmul : S < 8*min (t-S/8) (S-t)*(N:ℝ) := by nlinarith [hmul']
    have hgap : S/(8*((N:ℝ)+1)) < min (t-S/8) (S-t) := by
      apply (div_lt_iff₀ (by positivity : 0 < 8*((N:ℝ)+1))).2
      have hNlt : (N:ℝ) < (N:ℝ)+1 := by linarith
      have hprod := mul_lt_mul_of_pos_left hNlt
        (by positivity : 0 < 8*min (t-S/8) (S-t))
      nlinarith [hmul]
    apply mem_iUnion.mpr ⟨N, ?_⟩
    dsimp [dr64TimeWindow]
    constructor
    · have hmin := min_le_left (t-S/8) (S-t)
      linarith
    · have hmin := min_le_right (t-S/8) (S-t)
      linarith

private theorem dr64TimeWindow_bounds {S : ℝ} (hS : 0 < S) (N : ℕ) :
    let a := S/8 + S/(8*((N:ℝ)+1))
    let b := S - S/(8*((N:ℝ)+1))
    0 < a ∧ a < b ∧ b < S := by
  dsimp only
  have hN : 1 ≤ (N:ℝ)+1 := by
    exact_mod_cast (Nat.succ_le_succ (Nat.zero_le N))
  have hdpos : 0 < 8*((N:ℝ)+1) := by positivity
  have hdle : S/(8*((N:ℝ)+1)) ≤ S/8 := by
    apply (div_le_div_iff₀ hdpos (by norm_num : (0:ℝ)<8)).2
    nlinarith [hS.le, hN]
  have hdpos' : 0 < S/(8*((N:ℝ)+1)) := by positivity
  constructor
  · positivity
  constructor
  · nlinarith [hdle, hS]
  · linarith


private theorem dr64_strict_band_coordinates_le_vector_integral
    {n : ℕ} (μ : Measure (PParabolic.Space n)) (w : PParabolic.Space n → ℝ)
    (G : PParabolic.Space n → PParabolic.HilbertVec n) (klo khi : ℝ)
    (hw : AEMeasurable w μ) (hG : Integrable G μ) :
    ∑ i : Fin n, ∫ x,
      |if klo < w x ∧ w x < khi then -G x i else 0| ∂μ ≤
      (n:ℝ) * ∫ x in {x | klo < w x ∧ w x < khi}, ‖G x‖ ∂μ := by
  classical
  let B : Set (PParabolic.Space n) := {x | klo < w x ∧ w x < khi}
  have hB : NullMeasurableSet B μ := by
    dsimp [B]
    exact (nullMeasurableSet_lt aemeasurable_const hw).inter
      (nullMeasurableSet_lt hw aemeasurable_const)
  have hGtoVec : Integrable (fun x => (G x).toVec) μ :=
    (PParabolic.HilbertVec.continuousLinearEquivVec n).toContinuousLinearMap.integrable_comp hG
  have hcoord : ∀ i : Fin n, Integrable (fun x => G x i) μ := by
    intro i
    simpa only [PParabolic.HilbertVec.toVec] using (integrable_pi_iff.mp hGtoVec) i
  have hpoint (x : PParabolic.Space n) (i : Fin n) : |G x i| ≤ ‖G x‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (G x) i
  have hcoordBand (i : Fin n) :
      ∫ x, |if klo < w x ∧ w x < khi then -G x i else 0| ∂μ ≤
        ∫ x in B, ‖G x‖ ∂μ := by
    have hiden : (fun x => |if klo < w x ∧ w x < khi then -G x i else 0|) =ᵐ[μ]
        fun x => B.indicator (fun x => |G x i|) x := by
      filter_upwards with x
      by_cases hlow : klo < w x
      · by_cases hhi : w x < khi <;> simp [B, hlow, hhi]
      · simp [B, hlow]
    have hnorm : Integrable (fun x => ‖G x‖) μ := hG.norm
    have hcoordB : Integrable (fun x => |G x i|) (μ.restrict B) :=
      (hcoord i).abs.mono_measure Measure.restrict_le_self
    have hnormB : Integrable (fun x => ‖G x‖) (μ.restrict B) :=
      hnorm.mono_measure Measure.restrict_le_self
    calc
      ∫ x, |if klo < w x ∧ w x < khi then -G x i else 0| ∂μ
          = ∫ x, B.indicator (fun x => |G x i|) x ∂μ := integral_congr_ae hiden
      _ = ∫ x in B, |G x i| ∂μ := integral_indicator₀ hB
      _ ≤ ∫ x in B, ‖G x‖ ∂μ := integral_mono hcoordB hnormB (fun x => hpoint x i)
  calc
    ∑ i : Fin n, ∫ x,
        |if klo < w x ∧ w x < khi then -G x i else 0| ∂μ
        ≤ ∑ i : Fin n, ∫ x in B, ‖G x‖ ∂μ := Finset.sum_le_sum fun i _ => hcoordBand i
    _ = (n:ℝ) * ∫ x in B, ‖G x‖ ∂μ := by simp [B]

end Wiener

namespace Wiener

/-- For nonnegative weak supersolutions satisfying the stated positive-level fraction
bound, the band estimate holds with its structural constant fixed before the
solution data and one raw gradient in every conclusion. -/
theorem _root_.PParabolic.Regularity.Internal.dr64_step1_claim3_source_node {n : ℕ} (hn : 1 ≤ n)
    {p : PParabolic.Exponent} (hp : 2 < p.val) (β : ℝ) (hβ : 0 < β) (hβ1 : β ≤ 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (m : ℕ), 1 ≤ m → ∀ (L0 : ℝ), 0 < L0 →
      ∀ (S : ℝ), S = 8*(L0/(2:ℝ)^m)^(2-p.val) →
      ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      ({x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioo (0:ℝ) S ⊆ U) →
      ∀ (w : PParabolic.Space n × ℝ → ℝ),
        PParabolic.IsWeakSupersolution p U w →
        (∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
          {x : PParabolic.Space n | ∀ i, |x i| < 16} 0 S, 0 ≤ w z) →
        (∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) S),
          β*(volume {x : PParabolic.Space n | ∀ i, |x i| < 4}).toReal ≤
            (volume {x | (∀ i, |x i| < 4) ∧ L0 < w (x,t)}).toReal) →
        ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.IsWeakSupersolutionWith p U w G ∧
          let K4 : Set (PParabolic.Space n) := Metric.ball (0:PParabolic.Space n) 4
          let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder K4 (S/8) S
          let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict Q
          let A : Set (PParabolic.Space n × ℝ) := {z | z ∈ Q ∧ w z ≤ L0/(2:ℝ)^m}
          let D : ℕ → Set (PParabolic.Space n × ℝ) := fun j =>
            {z | z ∈ Q ∧ L0/(2:ℝ)^(j+1) < w z ∧ w z < L0/(2:ℝ)^j}
          A = {z | w z ≤ L0/(2:ℝ)^m} ∩ Q ∧
          (∀ (j : ℕ), j < m → D j =
            {z | L0/(2:ℝ)^(j+1) < w z} ∩ {z | w z < L0/(2:ℝ)^j} ∩ Q) ∧
          (∀ (i : ℕ), i < m → ∀ (j : ℕ), j < m → i ≠ j → Disjoint (D i) (D j)) ∧
          (∀ (j : ℕ), j < m → μ (D j) = volume (D j)) ∧
          (∑ j ∈ Finset.range m, volume (D j)) ≤ volume K4 * ENNReal.ofReal S ∧
          (let r : ℝ := (p.val-1)/p.val
           ∀ (j : ℕ), j < m →
             μ.real A ≤ C * S^(1/p.val) * (μ.real (D j))^r) ∧
          (let r : ℝ := (p.val-1)/p.val
           μ.real A ≤ C * S * (m:ℝ)^(-r)) := by
  obtain ⟨C0,hC0,hClaim1⟩ := PParabolic.Regularity.Internal.dr64_step1_claim1 hn p hp
  let K4 : Set (PParabolic.Space n) := Metric.ball (0:PParabolic.Space n) 4
  let V : ℝ := (volume K4).toReal
  let H : ℝ := 8*(1+β⁻¹)*(n:ℝ)
  let E : ℝ := 8*C0/(7*V)
  let r : ℝ := (p.val-1)/p.val
  let K : ℝ := (2*H)^(p.val/(p.val-1))*E^(1/(p.val-1))
  let Cband : ℝ := 2*H*C0^(1/p.val)
  let Cfinal : ℝ := V*(1+(K*2)^r)
  have hVposENN : 0 < volume K4 := Metric.measure_ball_pos volume 0 (by norm_num)
  have hVtop : volume K4 ≠ ∞ :=
    (Metric.isBounded_ball : Bornology.IsBounded K4).measure_lt_top.ne
  have hVpos : 0 < V := ENNReal.toReal_pos hVposENN.ne' hVtop
  have hH : 0 < H := by dsimp [H]; positivity
  have hE : 0 < E := by dsimp [E]; positivity
  have hr : 0 < r := by
    dsimp [r]
    have hp1 : 1 < p.val := lt_trans (by norm_num) hp
    exact div_pos (by linarith) (by linarith)
  have hCband : 0 < Cband := by dsimp [Cband]; positivity
  have hCfinal : 0 < Cfinal := by dsimp [Cfinal]; positivity
  refine ⟨Cband+Cfinal, by positivity, ?_⟩
  intro m hm L0 hL0 S hS U hU hcontain w hw hnon hfrac
  have hSpos : 0 < S := by rw [hS]; positivity
  have hmpos : 0 < (m:ℝ) := by exact_mod_cast hm
  rcases hClaim1 m hm L0 hL0 S hS with
    ⟨η,θ,Lη,Lθ,hη,hcη,hsη,hη01,hηone,hηlip,hηderiv,
      hθ,hcθ,hsθ,hθ01,hθone,hθlip,hθderiv,hclaim1data⟩
  rcases hclaim1data U hU hcontain w hw hnon with ⟨G,hRaw,hBands⟩
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder K4 (S/8) S
  let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict Q
  let A : Set (PParabolic.Space n × ℝ) := {z | z ∈ Q ∧ w z ≤ L0/(2:ℝ)^m}
  let Dband : ℕ → Set (PParabolic.Space n × ℝ) := fun j =>
    {z | z ∈ Q ∧ L0/(2:ℝ)^(j+1) < w z ∧ w z < L0/(2:ℝ)^j}
  have hballCube : {x : PParabolic.Space n | ∀ i, |x i| < 4} = K4 := by
    simpa [K4] using (PParabolic.Regularity.Internal.dr64_coordinate_cube_eq_ball_export 4 (by norm_num : (0:ℝ)<4))
  have hpartition := PParabolic.Regularity.Internal.dr64_step1_claim3_source_partition_measure p m L0 S hL0 hSpos
    U hcontain w hw
  have hpartition' :
      A = {z | w z ≤ L0/(2:ℝ)^m} ∩ Q ∧
      (∀ j < m, Dband j =
        {z | L0/(2:ℝ)^(j+1) < w z} ∩ {z | w z < L0/(2:ℝ)^j} ∩ Q) ∧
      (∀ i < m, ∀ j < m, i ≠ j → Disjoint (Dband i) (Dband j)) ∧
      (⋃ j ∈ Finset.range m, Dband j) ⊆ Q ∧
      (∀ j < m, μ (Dband j) = volume (Dband j)) ∧
      (∑ j ∈ Finset.range m, volume (Dband j)) ≤ volume K4 * ENNReal.ofReal S := by
    simpa only [K4,Q,μ,A,Dband,hballCube,PParabolic.spaceTimeCylinder] using hpartition
  let Dsp : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 4}
  have hKopen : IsOpen Dsp :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.source_cube_open_compact (n := n) (by norm_num : (0:ℝ)<4)).1
  have hKcompact : IsCompact (closure Dsp) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.source_cube_open_compact (n := n) (by norm_num : (0:ℝ)<4)).2
  have hK16 : closure Dsp ⊆ {x : PParabolic.Space n | ∀ i, |x i| < 16} := by
    have hK8 : Dsp ⊆ {x : PParabolic.Space n | ∀ i, |x i| < 8} := by
      intro x hx i
      exact lt_trans (hx i) (by norm_num : (4:ℝ)<8)
    exact (closure_mono hK8).trans (PParabolic.Regularity.Internal.dr64_closure_cube8_subset_cube16_export (n := n))
  have hmuCylinder : μ = PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K4 (S/8) S := by
    dsimp [μ,Q,PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure]
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
    rfl
  have hspaceTimeMeasure : μ =
      (volume.restrict Dsp).prod (volume.restrict (Ioo (S/8) S)) := by
    calc
      μ = PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K4 (S/8) S := hmuCylinder
      _ = (volume.restrict Dsp).prod (volume.restrict (Ioo (S/8) S)) :=
        congrArg (fun D => (volume.restrict D).prod
          (volume.restrict (Ioo (S/8) S))) hballCube.symm
  have hmuMass : μ.real Set.univ = V*S*(7/8:ℝ) := by
    rw [Measure.real,hmuCylinder,PParabolic.Regularity.Internal.dr64_cylinderMeasure_univ_export]
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by linarith [hSpos] : 0 ≤ S-S/8)]
    ring
  have hQfinite : volume Q ≠ ∞ := by
    dsimp [Q,PParabolic.spaceTimeCylinder]
    exact (Metric.isBounded_ball.prod (Metric.isBounded_Ioo (S/8) S)).measure_lt_top.ne
  have hμtop : μ Set.univ ≠ ∞ := by
    simpa [μ,Measure.restrict_apply_univ] using hQfinite
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hQfinite
  have hrawQ : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Q w G := by
    apply PParabolic.Regularity.Internal.dr64_raw_energy_restrict_open_export ?_ hRaw.1
    intro z hz
    change z.1 ∈ K4 ∧ z.2 ∈ Ioo (S/8) S at hz
    have hx : z.1 ∈ {x : PParabolic.Space n | ∀ i, |x i| < 4} := hballCube.symm ▸ hz.1
    exact hcontain ⟨by
      intro i
      exact lt_trans (hx i) (by norm_num : (4:ℝ)<16),
      ⟨by linarith [hSpos,hz.2.1],hz.2.2⟩⟩
  have hrawNonneg : ∀ᵐ z ∂μ, 0 ≤ w z := by
    have hbigEq : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
        {x : PParabolic.Space n | ∀ i, |x i| < 16} 0 S =
        volume.restrict ({x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioo (0:ℝ) S) := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
    have hbig : ∀ᵐ z ∂volume.restrict
        ({x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioo (0:ℝ) S), 0 ≤ w z := by
      simpa [hbigEq] using hnon
    have hQsub : Q ⊆ {x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioo (0:ℝ) S := by
      intro z hz
      change z.1 ∈ K4 ∧ z.2 ∈ Ioo (S/8) S at hz
      have hx : z.1 ∈ {x : PParabolic.Space n | ∀ i, |x i| < 4} := hballCube.symm ▸ hz.1
      exact ⟨by
        intro i
        exact lt_trans (hx i) (by norm_num : (4:ℝ)<16),
        ⟨by linarith [hSpos,hz.2.1],hz.2.2⟩⟩
    exact hbig.filter_mono (ae_mono (Measure.restrict_mono hQsub le_rfl))
  let H0 : ℝ := 8*(1+β⁻¹)
  have hpointRaw := PParabolic.Regularity.Internal.dr64_step1_claim2_for_raw_export hn hp m L0 β S hL0 hβ hβ1 hS
    U hcontain w G hRaw hfrac
  have hcover := Wiener.dr64TimeWindow_cover hSpos
  have hDspBounded : Bornology.IsBounded Dsp := hKcompact.isBounded.subset subset_closure
  let : IsFiniteMeasure (volume.restrict Dsp) :=
    isFiniteMeasure_restrict.mpr hDspBounded.measure_lt_top.ne
  have hMemN : ∀ N : ℕ,
      ∀ᵐ t ∂volume.restrict (Wiener.dr64TimeWindow S N),
        MemLp (fun x => G (x,t)) p.q (volume.restrict Dsp) ∧
        MemLp (fun x => w (x,t)) p.q (volume.restrict Dsp) := by
    intro N
    let a : ℝ := S/8 + S/(8*((N:ℝ)+1))
    let b : ℝ := S - S/(8*((N:ℝ)+1))
    have hbounds := Wiener.dr64TimeWindow_bounds hSpos N
    have ha : 0 < a := by simpa [a] using hbounds.1
    have hab : a < b := by simpa [a,b] using hbounds.2.1
    have hb : b < S := by simpa [b] using hbounds.2.2
    have htime : Icc a b ⊆ Ioo (0:ℝ) S := by
      intro t ht
      exact ⟨lt_of_lt_of_le ha ht.1, lt_of_le_of_lt ht.2 hb⟩
    have hQ : closure Dsp ×ˢ Icc a b ⊆ U := by
      intro z hz
      exact hcontain ⟨hK16 hz.1,htime hz.2⟩
    let : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
      isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
    have hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p Dsp a b w G :=
      hRaw.1.2.2 Dsp hKopen hKcompact a b hab hQ
    have hGtMem' : ∀ᵐ t ∂volume.restrict (Ioo a b),
        MemLp (fun x => G (x,t)) p.q (volume.restrict Dsp) :=
      PParabolic.Analysis.Internal.ae_memLp_sections p hE.gradient_memLp
    have hWtMem' : ∀ᵐ t ∂volume.restrict (Ioo a b),
        MemLp (fun x => w (x,t)) p.q (volume.restrict Dsp) :=
      PParabolic.Analysis.Internal.ae_memLp_sections p hE.value_memLp
    have habEq : Wiener.dr64TimeWindow S N = Ioo a b := by
      simp [Wiener.dr64TimeWindow,a,b]
    rw [habEq]
    filter_upwards [hGtMem',hWtMem'] with t hGt hWt
    exact ⟨hGt,hWt⟩
  have hGtMem : ∀ᵐ t ∂volume.restrict (Ioo (S/8) S),
      MemLp (fun x => G (x,t)) p.q (volume.restrict Dsp) := by
    rw [← hcover]
    exact (ae_restrict_iUnion_iff (Wiener.dr64TimeWindow S) _).2
      (fun N => (hMemN N).mono fun _ h => h.1)
  have hWtMem : ∀ᵐ t ∂volume.restrict (Ioo (S/8) S),
      MemLp (fun x => w (x,t)) p.q (volume.restrict Dsp) := by
    rw [← hcover]
    exact (ae_restrict_iUnion_iff (Wiener.dr64TimeWindow S) _).2
      (fun N => (hMemN N).mono fun _ h => h.2)
  have hStrictSlice : ∀ j < m, ∀ᵐ t ∂volume.restrict (Ioo (S/8) S),
      (L0/(2:ℝ)^(j+1)) *
        (volume.restrict Dsp).real {x | w (x,t) ≤ L0/(2:ℝ)^(j+1)} ≤
      H * ∫ x in {x | L0/(2:ℝ)^(j+1) < w (x,t) ∧
          w (x,t) < L0/(2:ℝ)^j}, ‖G (x,t)‖ ∂(volume.restrict Dsp) := by
    intro j hj
    filter_upwards [hpointRaw,hGtMem,hWtMem] with t hpnt hGt hWt
    have hGint : Integrable (fun x => G (x,t)) (volume.restrict Dsp) :=
      hGt.integrable p.q_one_lt.le
    have hwAE : AEMeasurable (fun x => w (x,t)) (volume.restrict Dsp) := hWt.aemeasurable
    have hlowNull : NullMeasurableSet {x | w (x,t) ≤ L0/(2:ℝ)^(j+1)}
        (volume.restrict Dsp) := nullMeasurableSet_le hwAE aemeasurable_const
    have hlowMeasure : volume {x | x ∈ Dsp ∧ w (x,t) ≤ L0/(2:ℝ)^(j+1)} =
        (volume.restrict Dsp) {x | w (x,t) ≤ L0/(2:ℝ)^(j+1)} := by
      rw [Measure.restrict_apply₀ hlowNull]
      congr 1
      ext x
      simp [and_comm]
    have hlowReal :
        (volume {x | (∀ i, |x i| < 4) ∧ w (x,t) ≤ L0/(2:ℝ)^(j+1)}).toReal =
          ((volume.restrict Dsp).real {x | w (x,t) ≤ L0/(2:ℝ)^(j+1)}) := by
      have hsource : volume {x | (∀ i, |x i| < 4) ∧ w (x,t) ≤ L0/(2:ℝ)^(j+1)} =
          volume {x | x ∈ Dsp ∧ w (x,t) ≤ L0/(2:ℝ)^(j+1)} := by
        congr 1
      rw [hsource]
      simp [Measure.real_def,hlowMeasure]
    have hnext : L0/(2:ℝ)^(j+1) = (L0/(2:ℝ)^j)/2 := by
      rw [pow_succ]
      ring
    have hpt := hpnt j hj
    rw [hnext.symm] at hpt
    have hpt' : (L0/(2:ℝ)^(j+1)) *
        ((volume.restrict Dsp).real {x | w (x,t) ≤ L0/(2:ℝ)^(j+1)}) ≤
        H0 * ∑ i : Fin n,
          ∫ x in Dsp,
            |if L0/(2:ℝ)^(j+1) < w (x,t) ∧ w (x,t) < L0/(2:ℝ)^j then
              -G (x,t) i else 0| := by
      rw [hlowReal] at hpt
      simpa [H0] using hpt
    have hvec := Wiener.dr64_strict_band_coordinates_le_vector_integral
      (volume.restrict Dsp) (fun x => w (x,t)) (fun x => G (x,t))
      (L0/(2:ℝ)^(j+1)) (L0/(2:ℝ)^j) hwAE hGint
    have hcoef : 0 ≤ H0 := by dsimp [H0]; positivity
    calc
      _ ≤ H0 * ∑ i : Fin n,
          ∫ x in Dsp,
            |if L0/(2:ℝ)^(j+1) < w (x,t) ∧ w (x,t) < L0/(2:ℝ)^j then
              -G (x,t) i else 0| := hpt'
      _ ≤ H0 * ((n:ℝ) *
          ∫ x in {x | L0/(2:ℝ)^(j+1) < w (x,t) ∧
              w (x,t) < L0/(2:ℝ)^j}, ‖G (x,t)‖ ∂(volume.restrict Dsp)) :=
            mul_le_mul_of_nonneg_left hvec hcoef
      _ = H * ∫ x in {x | L0/(2:ℝ)^(j+1) < w (x,t) ∧
              w (x,t) < L0/(2:ℝ)^j}, ‖G (x,t)‖ ∂(volume.restrict Dsp) := by
            dsimp [H,H0]
            ring
  have hEnergy : ∀ j < m,
      Integrable (fun z => ‖(if w z < L0/(2:ℝ)^j then -G z else 0)‖ ^ p.val) μ ∧
      (∫ z, ‖(if w z < L0/(2:ℝ)^j then -G z else 0)‖ ^ p.val ∂μ) ≤
        E*(L0/(2:ℝ)^j)^p.val*μ.real Set.univ := by
    intro j hj
    let kj : ℝ := L0/(2:ℝ)^j
    let f : PParabolic.Space n × ℝ → ℝ := fun z => ‖(if w z < kj then -G z else 0)‖ ^ p.val
    let wM : PParabolic.Space n × ℝ → ℝ := AEMeasurable.mk w hrawQ.1.aemeasurable
    let GM : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := AEMeasurable.mk G hrawQ.2.1.aemeasurable
    have hwM : Measurable wM := hrawQ.1.aemeasurable.measurable_mk
    have hGM : Measurable GM := hrawQ.2.1.aemeasurable.measurable_mk
    let gM : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => if wM z < kj then -GM z else 0
    have hset : MeasurableSet {z | wM z < kj} := measurableSet_lt hwM measurable_const
    have hgM : Measurable gM := by
      dsimp [gM]
      exact Measurable.ite hset hGM.neg measurable_const
    have hfM : Measurable (fun z => ‖gM z‖ ^ p.val) := by fun_prop
    have hf : AEStronglyMeasurable f μ := by
      apply hfM.aestronglyMeasurable.congr
      filter_upwards [hrawQ.1.aemeasurable.ae_eq_mk,
        hrawQ.2.1.aemeasurable.ae_eq_mk] with z hwz hGz
      simp [f,kj,gM,wM,GM,hwz,hGz]
    have hf0 : ∀ᵐ z ∂μ, 0 ≤ f z := by filter_upwards with z; positivity
    rcases hBands j (Nat.le_of_lt hj) with ⟨_,_,hbound2⟩
    have hbound : (∫⁻ z, ENNReal.ofReal (f z) ∂μ) ≤
        ENNReal.ofReal (C0*(L0/(2:ℝ)^j)^p.val*S) := by
      simpa [f,kj,μ,Q,PParabolic.spaceTimeCylinder,hballCube] using hbound2
    have hμfinite : μ Set.univ ≠ ∞ := by
      simpa [μ,Measure.restrict_apply_univ] using
        (Metric.isBounded_ball.prod (Metric.isBounded_Ioo (S/8) S)).measure_lt_top.ne
    have hmassnonneg : 0 ≤ μ.real Set.univ := ENNReal.toReal_nonneg
    have hEeq : E*(L0/(2:ℝ)^j)^p.val*μ.real Set.univ =
        C0*(L0/(2:ℝ)^j)^p.val*S := by
      dsimp [E]
      rw [hmuMass]
      have hVne : V ≠ 0 := ne_of_gt hVpos
      field_simp
    have hBnon : 0 ≤ E*(L0/(2:ℝ)^j)^p.val*μ.real Set.univ := by positivity
    exact PParabolic.Regularity.Internal.dr64_real_integrable_of_lintegral_bound_export μ f hf hf0
      (E*(L0/(2:ℝ)^j)^p.val*μ.real Set.univ) hBnon (by simpa [hEeq] using hbound)
  have hBandVector := PParabolic.Regularity.Internal.dr64_claim2_to_vector_bands_export hn hp m L0 β S hL0 hβ hβ1 hS
    U hcontain w G hRaw hfrac
  have hSlice : ∀ j < m, ∀ᵐ t ∂volume.restrict (Ioo (S/8) S),
      ((L0/(2:ℝ)^j)/2) * (PParabolic.FunctionSpaces.spatialMeasure K4).real
          {x | w (x,t) < L0/(2:ℝ)^(j+1)} ≤
        H * ∫ x in {x | L0/(2:ℝ)^(j+1) ≤ w (x,t) ∧
            w (x,t) < L0/(2:ℝ)^j}, ‖G (x,t)‖ ∂PParabolic.FunctionSpaces.spatialMeasure K4 := by
    intro j hj
    filter_upwards [hBandVector] with t ht
    have hball : Metric.ball (0:PParabolic.Space n) 4 = K4 := rfl
    simpa [H,K4,hball] using ht j hj
  have hHolderExponent : p.val.HolderConjugate (p.val/(p.val-1)) :=
    Real.HolderConjugate.conjExponent (by linarith : 1 < p.val)
  have hqpos : 0 < p.val/(p.val-1) := div_pos (by linarith : 0 < p.val)
    (by linarith : 0 < p.val-1)
  have hqexp : 0 ≤ 1/(p.val/(p.val-1)) := le_of_lt (one_div_pos.mpr hqpos)
  have hpexp : 0 ≤ 1/p.val := le_of_lt (one_div_pos.mpr (by linarith : 0 < p.val))
  have hStrictHolder : ∀ j < m,
      μ.real A ≤ Cband*S^(1/p.val)*(μ.real (Dband j))^r := by
    intro j hj
    let kj : ℝ := L0/(2:ℝ)^j
    let klo : ℝ := L0/(2:ℝ)^(j+1)
    let B : Set (PParabolic.Space n × ℝ) := {z | klo < w z ∧ w z < kj}
    have hBnull : NullMeasurableSet B μ := by
      dsimp [B,klo,kj]
      exact (nullMeasurableSet_lt aemeasurable_const hrawQ.1.aemeasurable).inter
        (nullMeasurableSet_lt hrawQ.1.aemeasurable aemeasurable_const)
    let Bm : Set (PParabolic.Space n × ℝ) := toMeasurable μ B
    have hBm : MeasurableSet Bm := measurableSet_toMeasurable μ B
    have hBae : Bm =ᵐ[μ] B := NullMeasurableSet.toMeasurable_ae_eq hBnull
    have hQmeas : MeasurableSet Q := by
      dsimp [Q,PParabolic.spaceTimeCylinder]
      exact MeasurableSet.prod measurableSet_ball measurableSet_Ioo
    have hQae : ∀ᵐ z ∂μ, z ∈ Q := ae_restrict_mem hQmeas
    let ν : Measure (PParabolic.Space n × ℝ) := μ.restrict Bm
    have hνeq : ν = μ.restrict B := Measure.restrict_congr_set hBae
    have hBsupport : ∀ᵐ z ∂ν, z ∈ B := by
      have hmem : ∀ᵐ z ∂ν, z ∈ Bm := by
        change ∀ᵐ z ∂(μ.restrict Bm), z ∈ Bm
        exact ae_restrict_mem hBm
      have hBaeν : Bm =ᵐ[ν] B := by
        dsimp [ν]
        exact hBae.filter_mono
          (ae_mono (Measure.restrict_le_self : μ.restrict Bm ≤ μ))
      filter_upwards [hmem,hBaeν] with z hz hiff
      exact hiff.mp hz
    have hbandEnergy :
        (∫⁻ z, (‖‖G z‖‖ₑ)^p.val ∂ν) ≤
          ENNReal.ofReal (C0*kj^p.val*S) := by
      let fG : PParabolic.Space n × ℝ → ℝ≥0∞ := fun z => (‖‖G z‖‖ₑ)^p.val
      let fE : PParabolic.Space n × ℝ → ℝ≥0∞ := fun z =>
        ENNReal.ofReal (‖if w z < kj then -G z else 0‖^p.val)
      have hpoint : ∀ᵐ z ∂ν, fG z ≤ fE z := by
        filter_upwards [hBsupport] with z hz
        have htop : w z < kj := by dsimp [B,klo,kj] at hz; exact hz.2
        have hleft : fG z = (ENNReal.ofReal (‖G z‖))^p.val := by
          simp [fG]
        have hright : fE z = (ENNReal.ofReal (‖G z‖))^p.val := by
          change ENNReal.ofReal
            (‖if w z < kj then -G z else 0‖^p.val) = _
          rw [if_pos htop,norm_neg]
          rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (G z))
            (by linarith : 0 ≤ p.val)]
        rw [hleft,hright]
      have hmon : (∫⁻ z, fG z ∂ν) ≤ ∫⁻ z, fE z ∂ν :=
        lintegral_mono_ae hpoint
      have hmonMeasure : (∫⁻ z, fE z ∂ν) ≤ ∫⁻ z, fE z ∂μ := by
        exact lintegral_mono' (Measure.restrict_le_self) (by intro z; exact le_rfl)
      rcases hBands j (Nat.le_of_lt hj) with ⟨_,_,hbound2⟩
      have hbound : (∫⁻ z, fE z ∂μ) ≤ ENNReal.ofReal (C0*kj^p.val*S) := by
        simpa [fE,kj,μ,Q,PParabolic.spaceTimeCylinder,hballCube] using hbound2
      exact hmon.trans (hmonMeasure.trans hbound)
    have hνfinite : IsFiniteMeasure ν := by
      apply isFiniteMeasure_restrict.mpr
      have hμtop : μ Set.univ ≠ ∞ := by
        simpa [μ,Measure.restrict_apply_univ] using
          (Metric.isBounded_ball.prod (Metric.isBounded_Ioo (S/8) S)).measure_lt_top.ne
      exact measure_ne_top_of_subset (subset_univ Bm) hμtop
    have hνmass : ν.real Set.univ = μ.real (Dband j) := by
      rw [Measure.real_def,hνeq,Measure.restrict_apply_univ]
      have hBmass : μ B = μ (Dband j) := by
        have hBDae : B =ᵐ[μ] Dband j := by
          filter_upwards [hQae] with z hz
          change z.1 ∈ K4 ∧ z.2 ∈ Ioo (S/8) S at hz
          apply propext
          dsimp only [B,Dband]
          change (klo < w z ∧ w z < kj) ↔
            (z ∈ Q ∧ L0/(2:ℝ)^(j+1) < w z ∧ w z < L0/(2:ℝ)^j)
          constructor
          · rintro ⟨hl,hhi⟩
            exact ⟨by exact ⟨hz.1,hz.2⟩, by simpa [klo] using hl,
              by simpa [kj] using hhi⟩
          · rintro ⟨_,hl,hhi⟩
            exact ⟨by simpa [klo] using hl, by simpa [kj] using hhi⟩
        exact measure_congr hBDae
      rw [hBmass]
      rfl
    have hνmeasure : ν Set.univ ≤ ENNReal.ofReal (ν.real Set.univ) := by
      change ν Set.univ ≤ ENNReal.ofReal (ENNReal.toReal (ν Set.univ))
      rw [ENNReal.ofReal_toReal hνfinite.measure_univ_lt_top.ne]
    have hGraw : AEStronglyMeasurable G ν :=
      hrawQ.2.1.mono_measure Measure.restrict_le_self
    have hGae : AEMeasurable (fun z => ‖G z‖) ν := hGraw.norm.aemeasurable
    have hholder := PParabolic.Regularity.Internal.dr64_holder_lintegral_bound_export p.val (p.val/(p.val-1))
      (by linarith : 0 < p.val) hqpos hHolderExponent (fun z => ‖G z‖)
      hGae (C0*kj^p.val*S) (ν.real Set.univ) hbandEnergy hνmeasure
    have hGnonneg : 0 ≤ᵐ[ν] fun z => ‖G z‖ := by filter_upwards with z; positivity
    have hholderTop :
        ENNReal.ofReal (C0*kj^p.val*S)^(1/p.val) *
          ENNReal.ofReal (ν.real Set.univ)^(1/(p.val/(p.val-1))) ≠ ∞ := by
      apply ENNReal.mul_ne_top
      · intro htop
        have h := (ENNReal.rpow_eq_top_iff).mp htop
        rcases h with ⟨_,hexp⟩ | ⟨hbase,_⟩
        · have hexp' : 0 < 1/p.val := one_div_pos.mpr (by linarith : 0 < p.val)
          linarith
        · exact ENNReal.ofReal_ne_top hbase
      · intro htop
        have h := (ENNReal.rpow_eq_top_iff).mp htop
        rcases h with ⟨_,hexp⟩ | ⟨hbase,_⟩
        · have hexp' : 0 < 1/(p.val/(p.val-1)) := one_div_pos.mpr hqpos
          linarith
        · exact ENNReal.ofReal_ne_top hbase
    have hGfinite : (∫⁻ z, ENNReal.ofReal (‖G z‖) ∂ν) ≠ ∞ := by
      have hEq : (∫⁻ z, ENNReal.ofReal (‖G z‖) ∂ν) =
          ∫⁻ z, ‖‖G z‖‖ₑ ∂ν := by simp
      rw [hEq]
      exact ne_top_of_le_ne_top hholderTop hholder
    have hGintν : Integrable (fun z => ‖G z‖) ν :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.integrable_of_nonneg_lintegral_ne_top hGraw.norm
        (by filter_upwards with z; positivity) hGfinite
    have hGintegral : ENNReal.ofReal (∫ z, ‖G z‖ ∂ν) =
        ∫⁻ z, ‖‖G z‖‖ₑ ∂ν := by
      simpa using ofReal_integral_eq_lintegral_ofReal hGintν hGnonneg
    have hHolderReal :
        (∫ z, ‖G z‖ ∂ν) ≤
          (C0*kj^p.val*S)^(1/p.val) * (ν.real Set.univ)^(1/(p.val/(p.val-1))) := by
      have hright : ENNReal.ofReal
          ((C0*kj^p.val*S)^(1/p.val) *
            (ν.real Set.univ)^(1/(p.val/(p.val-1)))) =
          (ENNReal.ofReal (C0*kj^p.val*S))^(1/p.val) *
            (ENNReal.ofReal (ν.real Set.univ))^(1/(p.val/(p.val-1))) := by
        have hA := ENNReal.ofReal_rpow_of_nonneg
          (by positivity : 0 ≤ C0*kj^p.val*S) hpexp
        have hV := ENNReal.ofReal_rpow_of_nonneg
          (by positivity : 0 ≤ ν.real Set.univ) hqexp
        rw [ENNReal.ofReal_mul,hA.symm,hV.symm]
        positivity
      apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
      rw [hGintegral,hright]
      exact hholder
    have hVband : ν.real Set.univ = μ.real (Dband j) := hνmass
    have hsubsetLow : {z | w z ≤ L0/(2:ℝ)^m} ⊆ {z | w z ≤ klo} := by
      intro z hz
      have hlevels := PParabolic.Regularity.Internal.dr64_level_scale_export p.val L0 hp hL0 (j+1) m (by omega)
      have hkmle : L0/(2:ℝ)^m ≤ klo := by simpa [klo] using hlevels.2.1
      exact le_trans hz hkmle
    have hlowQ :
        μ.real A ≤ μ.real {z | w z ≤ klo} := by
      have hAeq : μ A = μ {z | w z ≤ L0/(2:ℝ)^m} := by
        have hAae : A =ᵐ[μ] {z | w z ≤ L0/(2:ℝ)^m} := by
          filter_upwards [hQae] with z hz
          apply propext
          change (z ∈ Q ∧ w z ≤ L0/(2:ℝ)^m) ↔ w z ≤ L0/(2:ℝ)^m
          exact ⟨fun h => h.2, fun h => ⟨hz,h⟩⟩
        exact measure_congr hAae
      have hlowTop : μ {z | w z ≤ klo} ≠ ∞ := measure_lt_top μ _ |>.ne
      have hmeasure : μ {z | w z ≤ L0/(2:ℝ)^m} ≤
          μ {z | w z ≤ klo} := measure_mono hsubsetLow
      change ENNReal.toReal (μ A) ≤ ENNReal.toReal (μ {z | w z ≤ klo})
      rw [hAeq]
      exact ENNReal.toReal_mono hlowTop hmeasure
    have hsliceStrict : ∀ᵐ t ∂volume.restrict (Ioo (S/8) S),
        klo * (volume.restrict Dsp).real {x | w (x,t) ≤ klo} ≤
          H * ∫ x in {x | klo < w (x,t) ∧ w (x,t) < kj},
            ‖G (x,t)‖ ∂(volume.restrict Dsp) := by
      have hs := hStrictSlice j hj
      simpa [klo,kj,pow_succ] using hs
    have hGrestrict :
        (∫ z, ‖G z‖ ∂ν) = (∫ z in B, ‖G z‖ ∂μ) := by
      calc
        (∫ z, ‖G z‖ ∂ν) = (∫ z in Bm, ‖G z‖ ∂μ) := by
          dsimp [ν]
        _ = (∫ z in B, ‖G z‖ ∂μ) := setIntegral_congr_set hBae
    have hIntSlice :
        klo * μ.real {z | w z ≤ L0/(2:ℝ)^m} ≤ H * ∫ z in B, ‖G z‖ ∂μ := by
      let νS : Measure (PParabolic.Space n) := volume.restrict Dsp
      let νT : Measure ℝ := volume.restrict (Ioo (S/8) S)
      let f : PParabolic.Space n × ℝ → ℝ := fun z =>
        klo * (if w z ≤ L0/(2:ℝ)^m then 1 else 0)
      let g : PParabolic.Space n × ℝ → ℝ := fun z =>
        H * (if klo < w z ∧ w z < kj then ‖G z‖ else 0)
      let wM : PParabolic.Space n × ℝ → ℝ := AEMeasurable.mk w hrawQ.1.aemeasurable
      let GM : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := AEMeasurable.mk G hrawQ.2.1.aemeasurable
      have hwM : Measurable wM := hrawQ.1.aemeasurable.measurable_mk
      have hGM : Measurable GM := hrawQ.2.1.aemeasurable.measurable_mk
      let fM : PParabolic.Space n × ℝ → ℝ := fun z =>
        klo * (if wM z ≤ L0/(2:ℝ)^m then 1 else 0)
      let gM : PParabolic.Space n × ℝ → ℝ := fun z => H *
        (if klo < wM z ∧ wM z < kj then ‖GM z‖ else 0)
      have hfM : Measurable fM := by
        dsimp [fM]
        exact measurable_const.mul
          (Measurable.ite (measurableSet_le hwM measurable_const)
            measurable_const measurable_const)
      have hgM : Measurable gM := by
        dsimp [gM]
        apply measurable_const.mul
        exact Measurable.ite
          ((measurableSet_lt measurable_const hwM).inter
            (measurableSet_lt hwM measurable_const)) hGM.norm measurable_const
      have hfstrong : AEStronglyMeasurable f μ := by
        apply hfM.aestronglyMeasurable.congr
        filter_upwards [hrawQ.1.aemeasurable.ae_eq_mk] with z hwz
        simp [f,fM,wM,hwz]
      have hgstrong : AEStronglyMeasurable g μ := by
        apply hgM.aestronglyMeasurable.congr
        filter_upwards [hrawQ.1.aemeasurable.ae_eq_mk,
          hrawQ.2.1.aemeasurable.ae_eq_mk] with z hwz hGz
        simp [g,gM,wM,GM,hwz,hGz]
      have hf : Integrable f μ := by
        apply (integrable_const |klo|).mono' hfstrong
        filter_upwards with z
        change |klo * (if w z ≤ L0/(2:ℝ)^m then (1:ℝ) else 0)| ≤ |klo|
        have hklo : 0 ≤ klo := by dsimp [klo]; positivity
        by_cases hz : w z ≤ L0/(2:ℝ)^m
        · simp [hz, abs_of_nonneg hklo]
        · simp [hz]
      have hGintBand : Integrable (fun z => H * ‖G z‖) ν := hGintν.const_mul H
      have hGintIndicator : Integrable
          (Bm.indicator (fun z => H * ‖G z‖)) μ := by
        apply (integrable_indicator_iff hBm).2
        simpa [ν, MeasureTheory.IntegrableOn] using hGintBand
      have hgEq : g =ᵐ[μ] Bm.indicator (fun z => H * ‖G z‖) := by
        filter_upwards [hBae] with z hiff
        have hiff' : Bm z ↔ klo < w z ∧ w z < kj := by
          have hBz : B z ↔ klo < w z ∧ w z < kj := by rfl
          rw [hiff]
          exact hBz
        by_cases hz : klo < w z ∧ w z < kj
        · have hzM : Bm z := hiff'.mpr hz
          have hzMmem : z ∈ Bm := by change Bm z; exact hzM
          simp [g,hz,hzMmem]
        · have hzM : z ∉ Bm := by
            intro hzM
            exact hz (hiff'.mp hzM)
          have hzMmem : z ∉ Bm := by change ¬ Bm z; exact hzM
          simp [g,hz,hzMmem]
      have hg : Integrable g μ := hGintIndicator.congr hgEq.symm
      have hfg : ∀ᵐ t ∂νT,
          (∫ x, f (x,t) ∂νS) ≤ ∫ x, g (x,t) ∂νS := by
        filter_upwards [hsliceStrict,hWtMem] with t ht hWt
        have hwAE : AEMeasurable (fun x => w (x,t)) νS := hWt.aemeasurable
        have hlowMeas : NullMeasurableSet
            {x | w (x,t) ≤ L0/(2:ℝ)^m} νS :=
          nullMeasurableSet_le hwAE aemeasurable_const
        have hlowInt :
            ∫ x, f (x,t) ∂νS = klo * νS.real {x | w (x,t) ≤ L0/(2:ℝ)^m} := by
          have hindicator :
              (fun x => (if w (x,t) ≤ L0/(2:ℝ)^m then (1:ℝ) else 0)) =ᵐ[νS]
                {x | w (x,t) ≤ L0/(2:ℝ)^m}.indicator (fun _ => (1:ℝ)) := by
            filter_upwards with x
            by_cases hx : w (x,t) ≤ L0/(2:ℝ)^m <;> simp [hx]
          rw [show (fun x => f (x,t)) = fun x => klo *
              (if w (x,t) ≤ L0/(2:ℝ)^m then (1:ℝ) else 0) by rfl]
          rw [integral_const_mul]
          rw [integral_congr_ae hindicator,integral_indicator₀ hlowMeas]
          simp [Measure.real_def]
        have hbandMeas : NullMeasurableSet {x | klo < w (x,t) ∧ w (x,t) < kj} νS := by
          exact (nullMeasurableSet_lt aemeasurable_const hwAE).inter
            (nullMeasurableSet_lt hwAE aemeasurable_const)
        have hbandInt :
            ∫ x, g (x,t) ∂νS = H * ∫ x in {x | klo < w (x,t) ∧ w (x,t) < kj},
                ‖G (x,t)‖ ∂νS := by
          have hindicator :
              (fun x => (if klo < w (x,t) ∧ w (x,t) < kj then ‖G (x,t)‖ else 0)) =ᵐ[νS]
                {x | klo < w (x,t) ∧ w (x,t) < kj}.indicator
                  (fun x => ‖G (x,t)‖) := by
            filter_upwards with x
            by_cases hlow : klo < w (x,t)
            · by_cases hhi : w (x,t) < kj <;> simp [hlow,hhi]
            · simp [hlow]
          rw [show (fun x => g (x,t)) = fun x => H *
              (if klo < w (x,t) ∧ w (x,t) < kj then ‖G (x,t)‖ else 0) by rfl]
          rw [integral_const_mul,integral_congr_ae hindicator,integral_indicator₀ hbandMeas]
        have hlevels := PParabolic.Regularity.Internal.dr64_level_scale_export p.val L0 hp hL0 (j+1) m (by omega)
        have hkmle : L0/(2:ℝ)^m ≤ klo := by simpa [klo] using hlevels.2.1
        have hsubset : {x | w (x,t) ≤ L0/(2:ℝ)^m} ⊆ {x | w (x,t) ≤ klo} := by
          intro x hx
          exact le_trans hx hkmle
        have htop : νS {x | w (x,t) ≤ klo} ≠ ∞ := measure_lt_top νS _ |>.ne
        have hmeasure : νS.real {x | w (x,t) ≤ L0/(2:ℝ)^m} ≤
            νS.real {x | w (x,t) ≤ klo} := by
          change ENNReal.toReal _ ≤ ENNReal.toReal _
          exact ENNReal.toReal_mono htop (measure_mono hsubset)
        have hAint :
            ∫ x, (if w (x,t) ≤ L0/(2:ℝ)^m then (1:ℝ) else 0) ∂νS ≤
              νS.real {x | w (x,t) ≤ klo} := by
          have hAmeas : NullMeasurableSet {x | w (x,t) ≤ L0/(2:ℝ)^m} νS :=
            nullMeasurableSet_le hwAE aemeasurable_const
          have hI :
              ∫ x, (if w (x,t) ≤ L0/(2:ℝ)^m then (1:ℝ) else 0) ∂νS =
                νS.real {x | w (x,t) ≤ L0/(2:ℝ)^m} := by
            have hindicator :
                (fun x => (if w (x,t) ≤ L0/(2:ℝ)^m then (1:ℝ) else 0)) =ᵐ[νS]
                  {x | w (x,t) ≤ L0/(2:ℝ)^m}.indicator (fun _ => (1:ℝ)) := by
              filter_upwards with x
              by_cases hx : w (x,t) ≤ L0/(2:ℝ)^m <;> simp [hx]
            rw [integral_congr_ae hindicator,integral_indicator₀ hAmeas]
            simp [Measure.real_def]
          rw [hI]
          exact hmeasure
        have hlowCoeff : 0 ≤ klo := by dsimp [klo]; positivity
        have hsource := ht
        calc
          ∫ x, f (x,t) ∂νS
              = klo * ∫ x, (if w (x,t) ≤ L0/(2:ℝ)^m then (1:ℝ) else 0) ∂νS := by
                rw [show (fun x => f (x,t)) = fun x => klo *
                  (if w (x,t) ≤ L0/(2:ℝ)^m then (1:ℝ) else 0) by rfl]
                rw [integral_const_mul]
          _ ≤ klo * νS.real {x | w (x,t) ≤ klo} := by
                exact mul_le_mul_of_nonneg_left hAint hlowCoeff
          _ ≤ H * ∫ x in {x | klo < w (x,t) ∧ w (x,t) < kj},
                ‖G (x,t)‖ ∂νS := by simpa [hlowInt,hbandInt] using ht
          _ = ∫ x, g (x,t) ∂νS := hbandInt.symm
      have hfprod : Integrable f ((volume.restrict Dsp).prod νT) := by
        simpa [hspaceTimeMeasure] using hf
      have hgprod : Integrable g ((volume.restrict Dsp).prod νT) := by
        simpa [hspaceTimeMeasure] using hg
      have hprod := PParabolic.Regularity.Internal.dr64_step1_claim3a_integrate_slices_export f g hfprod hgprod hfg
      have hprod' :
          ∫ z, f z ∂μ ≤ ∫ z, g z ∂μ := by
        simpa [hspaceTimeMeasure] using hprod
      have hAintegral :
          ∫ z, f z ∂μ = klo * μ.real {z | w z ≤ L0/(2:ℝ)^m} := by
        have hAmeas : NullMeasurableSet {z | w z ≤ L0/(2:ℝ)^m} μ :=
          nullMeasurableSet_le hrawQ.1.aemeasurable aemeasurable_const
        have hindicator :
            (fun z => (if w z ≤ L0/(2:ℝ)^m then (1:ℝ) else 0)) =ᵐ[μ]
              {z | w z ≤ L0/(2:ℝ)^m}.indicator (fun _ => (1:ℝ)) := by
          filter_upwards with z
          by_cases hz : w z ≤ L0/(2:ℝ)^m <;> simp [hz]
        rw [show (fun z => f z) = fun z => klo *
            (if w z ≤ L0/(2:ℝ)^m then (1:ℝ) else 0) by rfl]
        rw [integral_const_mul,integral_congr_ae hindicator,integral_indicator₀ hAmeas]
        simp [Measure.real_def]
      have hBintegral :
          ∫ z, g z ∂μ = H * ∫ z in B, ‖G z‖ ∂μ := by
        have hpoint : (fun z => g z) = fun z =>
            H * (if z ∈ B then ‖G z‖ else 0) := by
          funext z
          change H * (if klo < w z ∧ w z < kj then ‖G z‖ else 0) =
            H * (if z ∈ B then ‖G z‖ else 0)
          congr 1
        have hindicator :
            (fun z => (if z ∈ B then ‖G z‖ else 0)) =ᵐ[μ]
              B.indicator (fun z => ‖G z‖) := by
          filter_upwards with z
          by_cases hz : z ∈ B <;> simp [hz]
        rw [hpoint,integral_const_mul,integral_congr_ae hindicator,
          integral_indicator₀ hBnull]
      have hI := hprod'
      rw [hAintegral,hBintegral] at hI
      exact hI
    have hbandReal := hHolderReal
    rw [hνmass] at hbandReal
    have hlowSetMeasure :
        μ.real A = μ.real {z | w z ≤ L0/(2:ℝ)^m} := by
      have hAae : A =ᵐ[μ] {z | w z ≤ L0/(2:ℝ)^m} := by
        filter_upwards [hQae] with z hz
        dsimp only [A]
        apply propext
        change (z ∈ Q ∧ w z ≤ L0/(2:ℝ)^m) ↔ w z ≤ L0/(2:ℝ)^m
        constructor
        · exact And.right
        · exact fun hwz => ⟨hz,hwz⟩
      calc
        μ.real A = (μ A).toReal := rfl
        _ = (μ {z | w z ≤ L0/(2:ℝ)^m}).toReal :=
          congrArg ENNReal.toReal (measure_congr hAae)
        _ = μ.real {z | w z ≤ L0/(2:ℝ)^m} := rfl
    rw [← hlowSetMeasure] at hIntSlice
    rw [← hGrestrict] at hIntSlice
    have hfinalBand : μ.real A ≤ Cband*S^(1/p.val)*(μ.real (Dband j))^r := by
      have hconst : (C0*kj^p.val*S)^(1/p.val) =
          C0^(1/p.val)*kj*S^(1/p.val) := by
        rw [Real.mul_rpow (by positivity) (by positivity)]
        rw [Real.mul_rpow (by positivity) (by positivity)]
        rw [← Real.rpow_mul (by positivity : 0 ≤ kj),
          mul_one_div_cancel (by positivity : p.val ≠ 0), Real.rpow_one]
      have hfactor : (1/(p.val/(p.val-1))) = r := by
        dsimp [r]
        field_simp
      have hbound := hIntSlice.trans (mul_le_mul_of_nonneg_left hbandReal (by positivity : 0 ≤ H))
      have hmul : klo * μ.real A ≤ H *
          ((C0*kj^p.val*S)^(1/p.val) * (μ.real (Dband j))^r) := by
        rw [hfactor] at hbound
        exact hbound
      have hklo : klo = kj/2 := by
        dsimp [klo,kj]
        rw [pow_succ]
        ring
      have hkjpos : 0 < kj := by dsimp [kj]; positivity
      rw [hklo,hconst] at hmul
      have hfactorNonneg : 0 ≤ (μ.real (Dband j))^r := by positivity
      have hresult : μ.real A ≤ 2*H*C0^(1/p.val)*S^(1/p.val)*
            (μ.real (Dband j))^r := by
        have hmul' := hmul
        rw [mul_assoc,mul_assoc] at hmul'
        have hcancel : (kj/2) * μ.real A ≤
            (kj/2) * (2*H*C0^(1/p.val)*S^(1/p.val)*(μ.real (Dband j))^r) := by
          calc
            (kj/2)*μ.real A ≤ H*(C0^(1/p.val)*kj*S^(1/p.val))*(μ.real (Dband j))^r := by
              nlinarith [hmul']
            _ = (kj/2) * (2*H*C0^(1/p.val)*S^(1/p.val)*(μ.real (Dband j))^r) := by ring
        exact le_of_mul_le_mul_left hcancel (by positivity : (0:ℝ)<kj/2)
      simpa [Cband,mul_assoc,mul_left_comm,mul_comm] using hresult
    exact hfinalBand
  have hfinal := PParabolic.Regularity.Internal.dr64_step1_claim3c_displayed_bound hn hp m hm L0 H E S hL0 hH hE hS
    w G hrawQ hrawNonneg hSlice hEnergy
  have hlowSetMeasureFinal :
      μ.real A = μ.real {z | w z ≤ L0/(2:ℝ)^m} := by
    have hQaeFinal : ∀ᵐ z ∂μ, z ∈ Q := ae_restrict_mem (by
      dsimp [Q,PParabolic.spaceTimeCylinder]
      exact MeasurableSet.prod measurableSet_ball measurableSet_Ioo)
    have hAae : A =ᵐ[μ] {z | w z ≤ L0/(2:ℝ)^m} := by
      filter_upwards [hQaeFinal] with z hz
      dsimp only [A]
      apply propext
      change (z ∈ Q ∧ w z ≤ L0/(2:ℝ)^m) ↔ w z ≤ L0/(2:ℝ)^m
      constructor
      · exact And.right
      · exact fun hwz => ⟨hz,hwz⟩
    calc
      μ.real A = (μ A).toReal := rfl
      _ = (μ {z | w z ≤ L0/(2:ℝ)^m}).toReal :=
        congrArg ENNReal.toReal (measure_congr hAae)
      _ = μ.real {z | w z ≤ L0/(2:ℝ)^m} := rfl
  have hfinal' : μ.real A ≤ Cfinal*S*(m:ℝ)^(-r) := by
    rw [hlowSetMeasureFinal]
    simpa [K4,Q,μ,Cfinal,K,H,E,V,r,PParabolic.spaceTimeCylinder] using hfinal
  have hfinal'' : μ.real A ≤ (Cband+Cfinal)*S*(m:ℝ)^(-r) := by
    have hnonneg : 0 ≤ S*(m:ℝ)^(-r) := by positivity
    calc
      μ.real A ≤ Cfinal * (S*(m:ℝ)^(-r)) := by simpa [mul_assoc] using hfinal'
      _ ≤ (Cband+Cfinal) * (S*(m:ℝ)^(-r)) :=
        mul_le_mul_of_nonneg_right (by linarith [hCband] : Cfinal ≤ Cband+Cfinal) hnonneg
      _ = (Cband+Cfinal)*S*(m:ℝ)^(-r) := by ring
  refine ⟨G,hRaw,?_⟩
  constructor
  · simpa only [K4,Q,μ,A,Dband,PParabolic.spaceTimeCylinder] using hpartition'.1
  constructor
  · intro j hj
    simpa only [K4,Q,μ,A,Dband,PParabolic.spaceTimeCylinder] using hpartition'.2.1 j hj
  constructor
  · intro i hi j hj hij
    simpa only [K4,Q,μ,A,Dband,PParabolic.spaceTimeCylinder] using hpartition'.2.2.1 i hi j hj hij
  constructor
  · intro j hj
    simpa only [K4,Q,μ,A,Dband,PParabolic.spaceTimeCylinder] using hpartition'.2.2.2.2.1 j hj
  constructor
  · simpa only [K4,Q,μ,A,Dband,PParabolic.spaceTimeCylinder] using hpartition'.2.2.2.2.2
  constructor
  · intro r j hj
    have h := hStrictHolder j hj
    have hnonneg : 0 ≤ S^(1/p.val)*(μ.real (Dband j))^r := by positivity
    calc
      μ.real A ≤ Cband * (S^(1/p.val)*(μ.real (Dband j))^r) := by simpa [mul_assoc] using h
      _ ≤ (Cband+Cfinal) * (S^(1/p.val)*(μ.real (Dband j))^r) :=
        mul_le_mul_of_nonneg_right (by linarith [hCfinal] : Cband ≤ Cband+Cfinal) hnonneg
      _ = (Cband+Cfinal)*S^(1/p.val)*(μ.real (Dband j))^r := by ring
  · intro r
    exact hfinal''

end Wiener
