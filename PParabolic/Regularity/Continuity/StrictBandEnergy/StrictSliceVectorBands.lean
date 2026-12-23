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
namespace Wiener
end Wiener


public section

open Set MeasureTheory
open Filter
open scoped ENNReal NNReal Topology

namespace Wiener

private def dr64Cube {n : ℕ} (r : ℝ) : Set (PParabolic.Space n) :=
  {x | ∀ i, |x i| < r}

private theorem dr64_closure_cube8_subset_cube16 {n : ℕ} :
    closure (dr64Cube (n := n) 8) ⊆ dr64Cube (n := n) 16 := by
  let C : Set (PParabolic.Space n) := ⋂ i : Fin n,
    (fun x : PParabolic.Space n => x i) ⁻¹' Icc (-9 : ℝ) 9
  have hC : IsClosed C :=
    isClosed_iInter fun i => isClosed_Icc.preimage (continuous_apply i)
  have hsub : dr64Cube (n := n) 8 ⊆ C := by
    intro x hx
    dsimp only [C]
    rw [mem_iInter]
    intro i
    change x i ∈ Icc (-9 : ℝ) 9
    have hi := hx i
    rw [abs_lt] at hi
    exact ⟨by linarith, by linarith⟩
  have hc := closure_minimal hsub hC
  intro x hx i
  have hcx : x ∈ C := hc hx
  have hi := (mem_iInter.mp hcx) i
  change |x i| < 16
  rw [mem_preimage, mem_Icc] at hi
  rw [abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Fixed spatial and normalized time cutoffs for the band estimate. Their
supports and derivative bounds depend only on the dimension. -/
private theorem dr64_cutoffs (n : ℕ) :
    ∃ (η : PParabolic.Space n → ℝ) (θ : ℝ → ℝ) (Lη Lθ : ℝ≥0),
      ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧
      tsupport η ⊆ dr64Cube 8 ∧
      (∀ x, η x ∈ Icc 0 1) ∧
      (∀ x ∈ closure (dr64Cube 4), η x = 1) ∧
      LipschitzWith Lη η ∧
      (∀ x i, |fderiv ℝ η x (PParabolic.FunctionSpaces.Internal.basisVec i)| ≤ (Lη : ℝ)) ∧
      ContDiff ℝ (⊤ : ℕ∞) θ ∧ HasCompactSupport θ ∧
      tsupport θ ⊆ Ioo (1 / 16 : ℝ) 2 ∧
      (∀ t, θ t ∈ Icc 0 1) ∧
      (∀ t ∈ Icc (1 / 8 : ℝ) 1, θ t = 1) ∧
      LipschitzWith Lθ θ ∧
      (∀ t, |deriv θ t| ≤ (Lθ : ℝ)) := by
  classical
  let K4 : Set (PParabolic.Space n) := dr64Cube 4
  let K5 : Set (PParabolic.Space n) := ⋂ i : Fin n, (fun x : PParabolic.Space n => x i) ⁻¹' Icc (-5 : ℝ) 5
  have hK5closed : IsClosed K5 :=
    isClosed_iInter fun i => isClosed_Icc.preimage (continuous_apply i)
  have hK4K5 : K4 ⊆ K5 := by
    intro x hx
    dsimp only [K5]
    rw [mem_iInter]
    intro i
    change x i ∈ Icc (-5 : ℝ) 5
    have hi := hx i
    rw [abs_lt] at hi
    exact ⟨by linarith, by linarith⟩
  have hclosureK5 : closure K4 ⊆ K5 := closure_minimal hK4K5 hK5closed
  have hKcompact : IsCompact (closure K4) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.source_cube_open_compact (n := n) (by norm_num : (0 : ℝ) < 4)).2
  have hK8open : IsOpen (dr64Cube 8) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.source_cube_open_compact (n := n) (by norm_num : (0 : ℝ) < 8)).1
  have hK4K8 : closure K4 ⊆ dr64Cube 8 := by
    intro x hx i
    have hi := (mem_iInter.mp (hclosureK5 hx)) i
    change |x i| < 8
    rw [mem_preimage, mem_Icc] at hi
    rw [abs_lt]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨η, hη, hcη, hsη, hη01, hηone⟩ :=
    PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hKcompact hK8open hK4K8
  have hηC1 : ContDiff ℝ 1 η := hη.of_le (by simp)
  obtain ⟨Lη, hηlip⟩ :=
    ContDiff.lipschitzWith_of_hasCompactSupport hcη hηC1 (by simp)
  have hηderiv (x : PParabolic.Space n) (i : Fin n) :
      |fderiv ℝ η x (PParabolic.FunctionSpaces.Internal.basisVec i)| ≤ (Lη : ℝ) := by
    have hDf : ‖fderiv ℝ η x‖ ≤ (Lη : ℝ) :=
      norm_fderiv_le_of_lipschitz ℝ hηlip
    have hdir : ‖PParabolic.FunctionSpaces.Internal.basisVec i‖ ≤ 1 := by
      simp [PParabolic.FunctionSpaces.Internal.basisVec, Pi.norm_single]
    calc
      |fderiv ℝ η x (PParabolic.FunctionSpaces.Internal.basisVec i)| = ‖fderiv ℝ η x (PParabolic.FunctionSpaces.Internal.basisVec i)‖ := by
        rw [Real.norm_eq_abs]
      _ ≤ ‖fderiv ℝ η x‖ * ‖PParabolic.FunctionSpaces.Internal.basisVec i‖ := (fderiv ℝ η x).le_opNorm _
      _ ≤ (Lη : ℝ) * 1 := mul_le_mul hDf hdir (norm_nonneg _) (by positivity)
      _ = (Lη : ℝ) := by ring
  let J : Set ℝ := Icc (1 / 8 : ℝ) 1
  let V : Set ℝ := Ioo (1 / 16 : ℝ) 2
  have hJcompact : IsCompact J := isCompact_Icc
  have hVopen : IsOpen V := isOpen_Ioo
  have hJV : J ⊆ V := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨θ, hθ, hcθ, hsθ, hθ01, hθone⟩ :=
    PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hJcompact hVopen hJV
  have hθC1 : ContDiff ℝ 1 θ := hθ.of_le (by simp)
  obtain ⟨Lθ, hθlip⟩ :=
    ContDiff.lipschitzWith_of_hasCompactSupport hcθ hθC1 (by simp)
  have hθderiv (t : ℝ) : |deriv θ t| ≤ (Lθ : ℝ) :=
    norm_deriv_le_of_lipschitz hθlip
  refine ⟨η, θ, Lη, Lθ, hη, hcη, hsη, hη01, ?_, hηlip, hηderiv,
    hθ, hcθ, hsθ, hθ01, ?_, hθlip, hθderiv⟩
  · intro x hx
    exact hηone.self_of_nhdsSet x hx
  · intro t ht
    exact hθone.self_of_nhdsSet t ht

end Wiener





namespace Wiener

private theorem dr64_holder_lintegral_bound
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (p q : ℝ) (hp : 0 < p) (hq : 0 < q)
    (hpq : p.HolderConjugate q) (f : α → ℝ)
    (hf : AEMeasurable f μ) (E V : ℝ)
    (henergy : ∫⁻ x, (‖f x‖ₑ)^p ∂μ ≤ ENNReal.ofReal E)
    (hmeasure : μ Set.univ ≤ ENNReal.ofReal V) :
    ∫⁻ x, ‖f x‖ₑ ∂μ ≤
      (ENNReal.ofReal E)^(1/p)*(ENNReal.ofReal V)^(1/q) := by
  let F : α → ℝ≥0∞ := fun x => ‖f x‖ₑ
  have hF : AEMeasurable F μ := hf.enorm
  have hOne : AEMeasurable (fun _ : α => (1:ℝ≥0∞)) μ := aemeasurable_const
  have hHolder := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hF hOne
  have hpExp : 0 ≤ 1/p := le_of_lt (one_div_pos.mpr hp)
  have hqExp : 0 ≤ 1/q := le_of_lt (one_div_pos.mpr hq)
  calc
    ∫⁻ x, ‖f x‖ₑ ∂μ = ∫⁻ x, F x * 1 ∂μ := by simp [F]
    _ ≤ (∫⁻ x, F x^p ∂μ)^(1/p) *
          (∫⁻ x, (1:ℝ≥0∞)^q ∂μ)^(1/q) := by simpa using hHolder
    _ ≤ (ENNReal.ofReal E)^(1/p)*(ENNReal.ofReal V)^(1/q) := by
      apply mul_le_mul
      · exact ENNReal.rpow_le_rpow henergy hpExp
      · rw [lintegral_const]
        simpa [mul_comm] using ENNReal.rpow_le_rpow hmeasure hqExp
      · exact zero_le
      · exact zero_le

/-- Apply the private Hölder estimate to the source band itself.  The vector
field `G` is fixed in the statement, and the displayed integral is over
`{k₀/2^(j+1) ≤ w < k₀/2^j}` with that same field. -/
private theorem dr64_step1_claim3a_per_band {n : ℕ}
    (_hn : 1 ≤ n) (p : PParabolic.Exponent) (q k0 E S : ℝ)
    (hp : 0 < p.val) (hq : 0 < q)
    (hpq : p.val.HolderConjugate q) (j : ℕ)
    (w : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hraw : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p
      (PParabolic.spaceTimeCylinder (Metric.ball (0 : PParabolic.Space n) 4) (S/8) S) w G)
    (henergy : ∫⁻ z,
      (‖‖G z‖‖ₑ)^p.val ∂(volume.restrict
        (PParabolic.spaceTimeCylinder (Metric.ball (0 : PParabolic.Space n) 4) (S/8) S)).restrict
          {z | k0/(2:ℝ)^(j+1) ≤ w z ∧ w z < k0/(2:ℝ)^j} ≤ ENNReal.ofReal E) :
    ∫⁻ z, ‖‖G z‖‖ₑ ∂(volume.restrict
      (PParabolic.spaceTimeCylinder (Metric.ball (0 : PParabolic.Space n) 4) (S/8) S)).restrict
        {z | k0/(2:ℝ)^(j+1) ≤ w z ∧ w z < k0/(2:ℝ)^j} ≤
      (ENNReal.ofReal E)^(1/p.val) *
        (ENNReal.ofReal (Measure.real
          ((volume.restrict
            (PParabolic.spaceTimeCylinder (Metric.ball (0 : PParabolic.Space n) 4) (S/8) S)).restrict
              {z | k0/(2:ℝ)^(j+1) ≤ w z ∧ w z < k0/(2:ℝ)^j})
          Set.univ))^(1/q) := by
  classical
  let Q : Set (PParabolic.Space n × ℝ) :=
    PParabolic.spaceTimeCylinder (Metric.ball (0 : PParabolic.Space n) 4) (S/8) S
  let B : Set (PParabolic.Space n × ℝ) :=
    {z | k0/(2:ℝ)^(j+1) ≤ w z ∧ w z < k0/(2:ℝ)^j}
  let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict Q
  let ν : Measure (PParabolic.Space n × ℝ) := μ.restrict B
  have hQbounded : Bornology.IsBounded Q :=
    (Metric.isBounded_ball : Bornology.IsBounded (Metric.ball (0 : PParabolic.Space n) 4)).prod
      (Metric.isBounded_Ioo (S/8) S)
  have hμtop : μ Set.univ ≠ ∞ := by
    simpa [μ, Q, Measure.restrict_apply_univ] using hQbounded.measure_lt_top.ne
  have hBtop : μ B ≠ ∞ := measure_ne_top_of_subset (subset_univ B) hμtop
  have hνfinite : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hBtop
  have hνtop : ν Set.univ ≠ ∞ := hνfinite.measure_univ_lt_top.ne
  have hGraw : AEStronglyMeasurable G μ := hraw.2.1
  have hGrawBand : AEStronglyMeasurable G ν :=
    hGraw.mono_measure Measure.restrict_le_self
  have hf : AEMeasurable (fun z => ‖G z‖) ν := hGrawBand.norm.aemeasurable
  have hmeasure : ν Set.univ ≤ ENNReal.ofReal (ν.real Set.univ) := by
    change ν Set.univ ≤ ENNReal.ofReal (ENNReal.toReal (ν Set.univ))
    rw [ENNReal.ofReal_toReal hνtop]
  have hHolder := dr64_holder_lintegral_bound p.val q hp hq hpq
    (fun z => ‖G z‖) hf E (ν.real Set.univ) henergy hmeasure
  simpa [Q, B, μ, ν] using hHolder

/-- Assuming the slice band bound (`hSlice`) and truncated-gradient energy
bounds (`hEnergy`), the finite-band recurrence and telescoping estimate hold
for the same source data and fixed gradient field. -/
private theorem dr64_step1_claim3b_band_sum {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (y : PParabolic.Space n) (R a b k0 H G : ℝ) (hR : 0 < R) (hab : a < b)
    (hk0 : 0 < k0) (hH : 0 < H) (hGpos : 0 < G) (J : ℕ) (hJ : 0 < J)
    (v : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hraw : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p
      (PParabolic.spaceTimeCylinder (Metric.ball y R) a b) v g)
    (_hvnonneg : ∀ᵐ z ∂volume.restrict
      (PParabolic.spaceTimeCylinder (Metric.ball y R) a b), 0 ≤ v z)
    (hSlice : ∀ j < J, ∀ᵐ t ∂volume.restrict (Ioo a b),
      (k0 / (2:ℝ)^j / 2) * (PParabolic.FunctionSpaces.spatialMeasure (Metric.ball y R)).real
          {x | v (x,t) < k0 / (2:ℝ)^(j+1)} ≤
        H * ∫ x in {x | k0 / (2:ℝ)^(j+1) ≤ v (x,t) ∧
            v (x,t) < k0 / (2:ℝ)^j}, ‖g (x,t)‖ ∂PParabolic.FunctionSpaces.spatialMeasure (Metric.ball y R))
    (hEnergy : ∀ j < J,
      Integrable (fun z => ‖(if v z < k0 / (2:ℝ)^j then -g z else 0)‖ ^ p.val)
        (volume.restrict (PParabolic.spaceTimeCylinder (Metric.ball y R) a b)) ∧
      (∫ z, ‖(if v z < k0 / (2:ℝ)^j then -g z else 0)‖ ^ p.val
        ∂volume.restrict (PParabolic.spaceTimeCylinder (Metric.ball y R) a b)) ≤
        G * (k0 / (2:ℝ)^j)^p.val *
          (volume.restrict (PParabolic.spaceTimeCylinder (Metric.ball y R) a b)).real Set.univ) :
    let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder (Metric.ball y R) a b
    let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict Q
    let k : ℕ → ℝ := fun j => k0 / (2:ℝ)^j
    let A : ℕ → Set (PParabolic.Space n × ℝ) := fun j => {z | v z < k j}
    let C : ℝ := (2*H)^(p.val/(p.val-1)) * G^(1/(p.val-1))
    (∀ j < J, (μ.real (A (j+1)))^(p.val/(p.val-1)) ≤
      C * (μ.real Set.univ)^(1/(p.val-1)) * μ.real (A j \ A (j+1))) ∧
    ((J:ℝ) * (μ.real (A J))^(p.val/(p.val-1)) ≤
      C * (μ.real Set.univ)^(p.val/(p.val-1))) ∧
    μ.real (A J) ≤ (C/(J:ℝ))^((p.val-1)/p.val) * μ.real Set.univ := by
  exact PParabolic.Regularity.Internal.Resolutivity.Regularity.dr87_step1_claim2 hn p y R a b k0 H G
    hR hab hk0 hH hGpos J hJ v g hraw _hvnonneg hSlice hEnergy

/-- The finite telescoping estimate controls the source low set at the last
fixed-fraction level. The larger set `{w ≤ k_m}` is contained in the strict
source level `{w < k_(m-1)}`. -/
private theorem dr64_step1_claim3_power_bound {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (L0 H E S : ℝ) (hL0 : 0 < L0) (hH : 0 < H) (hE : 0 < E)
    (hS : 0 < S) (m : ℕ) (hm : 2 ≤ m)
    (w : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hraw : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p
      (PParabolic.spaceTimeCylinder (Metric.ball (0 : PParabolic.Space n) 4) (S/8) S) w G)
    (hnon : ∀ᵐ z ∂volume.restrict
      (PParabolic.spaceTimeCylinder (Metric.ball (0 : PParabolic.Space n) 4) (S/8) S), 0 ≤ w z)
    (hSlice : ∀ j < m, ∀ᵐ t ∂volume.restrict (Ioo (S/8) S),
      ((L0/(2:ℝ)^j)/2) *
        (PParabolic.FunctionSpaces.spatialMeasure (Metric.ball (0 : PParabolic.Space n) 4)).real
          {x | w (x,t) < L0/(2:ℝ)^(j+1)} ≤
      H * ∫ x in {x | L0/(2:ℝ)^(j+1) ≤ w (x,t) ∧
          w (x,t) < L0/(2:ℝ)^j}, ‖G (x,t)‖
            ∂PParabolic.FunctionSpaces.spatialMeasure (Metric.ball (0 : PParabolic.Space n) 4))
    (hEnergy : ∀ j < m,
      Integrable (fun z => ‖(if w z < L0/(2:ℝ)^j then -G z else 0)‖ ^ p.val)
        (volume.restrict (PParabolic.spaceTimeCylinder (Metric.ball (0 : PParabolic.Space n) 4) (S/8) S)) ∧
      (∫ z, ‖(if w z < L0/(2:ℝ)^j then -G z else 0)‖ ^ p.val
        ∂volume.restrict (PParabolic.spaceTimeCylinder (Metric.ball (0 : PParabolic.Space n) 4) (S/8) S)) ≤
        E * (L0/(2:ℝ)^j)^p.val *
          (volume.restrict
            (PParabolic.spaceTimeCylinder (Metric.ball (0 : PParabolic.Space n) 4) (S/8) S)).real univ) :
    (volume.restrict
      (PParabolic.spaceTimeCylinder (Metric.ball (0 : PParabolic.Space n) 4) (S/8) S)).real
        {z | w z ≤ L0/(2:ℝ)^m} ≤
      (((2*H)^(p.val/(p.val-1))*E^(1/(p.val-1)))/((m-1:ℕ):ℝ))^
        ((p.val-1)/p.val) *
          (volume.restrict
            (PParabolic.spaceTimeCylinder (Metric.ball (0 : PParabolic.Space n) 4) (S/8) S)).real
              (Set.univ : Set (PParabolic.Space n × ℝ)) := by
  classical
  let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict
    (PParabolic.spaceTimeCylinder (Metric.ball (0 : PParabolic.Space n) 4) (S/8) S)
  have hJ : 0 < m-1 := by omega
  have hstep := dr64_step1_claim3b_band_sum
    hn p (0 : PParabolic.Space n) 4 (S/8) S L0 H E (by norm_num) (by linarith)
    hL0 hH hE (m-1) hJ w G hraw hnon
    (by
      intro j hj
      have hjm : j < m := by omega
      have hs := hSlice j hjm
      filter_upwards [hs] with t ht
      have hlowSub : {x | w (x,t) < L0/(2:ℝ)^(j+1)} ⊆
          {x | w (x,t) < L0/(2:ℝ)^(j+1)} := Set.Subset.rfl
      simpa using ht)
    (by
      intro j hj
      exact hEnergy j (by omega))
  obtain ⟨_, _, hfinal⟩ := hstep
  have hlevel : {z | w z ≤ L0/(2:ℝ)^m} ⊆
      {z | w z < L0/(2:ℝ)^(m-1)} := by
    intro z hz
    have hmsucc : (m-1)+1=m := by omega
    have hpow : (2:ℝ)^m = (2:ℝ)^(m-1) * 2 := by
      calc
        (2:ℝ)^m = (2:ℝ)^((m-1)+1) := by rw [hmsucc]
        _ = (2:ℝ)^(m-1) * 2 := by rw [pow_succ]
    have hk : L0/(2:ℝ)^m = (L0/(2:ℝ)^(m-1))/2 := by rw [hpow]; ring
    have hpositive : 0 < L0/(2:ℝ)^(m-1) := by positivity
    rw [hk] at hz
    change w z ≤ (L0/(2:ℝ)^(m-1))/2 at hz
    change w z < L0/(2:ℝ)^(m-1)
    linarith
  have hμbounded : Bornology.IsBounded
      (PParabolic.spaceTimeCylinder (Metric.ball (0:PParabolic.Space n) 4) (S/8) S) :=
    (Metric.isBounded_ball : Bornology.IsBounded (Metric.ball (0:PParabolic.Space n) 4)).prod
      (Metric.isBounded_Ioo (S/8) S)
  have hμtop : μ Set.univ ≠ ∞ := by
    simpa [μ, Measure.restrict_apply_univ] using hμbounded.measure_lt_top.ne
  have hsupTop : μ {z | w z < L0/(2:ℝ)^(m-1)} ≠ ∞ :=
    measure_ne_top_of_subset (subset_univ _) hμtop
  have hbound := measureReal_mono hlevel hsupTop
  have hfinal' := hfinal
  dsimp [μ] at hbound hfinal'
  exact hbound.trans hfinal'

end Wiener

namespace Wiener

private theorem dr64_cylinderMeasure_univ {n : ℕ} (D : Set (PParabolic.Space n)) (a b : ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b Set.univ =
      volume D * ENNReal.ofReal (b-a) := by
  rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, ← Set.univ_prod_univ, Measure.prod_prod,
    Measure.restrict_apply_univ, Measure.restrict_apply_univ, Real.volume_Ioo]

/-- The final finite-band estimate, in the source form `C S m^(-r)`.  The
fixed vector field `G` is the one used simultaneously in the raw energy,
slice inequality, and band energy hypotheses. -/
theorem _root_.PParabolic.Regularity.Internal.dr64_step1_claim3c_displayed_bound {n : ℕ} (hn : 1 ≤ n)
    {p : PParabolic.Exponent} (hp : 2 < p.val) (m : ℕ) (hm : 1 ≤ m)
    (L0 H E S : ℝ) (hL0 : 0 < L0) (hH : 0 < H) (hE : 0 < E)
    (hS : S = 8*(L0/(2:ℝ)^m)^(2-p.val))
    (w : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hraw : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p
      (PParabolic.spaceTimeCylinder (Metric.ball (0 : PParabolic.Space n) 4) (S/8) S) w G)
    (hnon : ∀ᵐ z ∂volume.restrict
      (PParabolic.spaceTimeCylinder (Metric.ball (0 : PParabolic.Space n) 4) (S/8) S), 0 ≤ w z)
    (hSlice : ∀ j < m, ∀ᵐ t ∂volume.restrict (Ioo (S/8) S),
      ((L0/(2:ℝ)^j)/2) * (PParabolic.FunctionSpaces.spatialMeasure (Metric.ball (0 : PParabolic.Space n) 4)).real
          {x | w (x,t) < L0/(2:ℝ)^(j+1)} ≤
        H * ∫ x in {x | L0/(2:ℝ)^(j+1) ≤ w (x,t) ∧
            w (x,t) < L0/(2:ℝ)^j}, ‖G (x,t)‖
              ∂PParabolic.FunctionSpaces.spatialMeasure (Metric.ball (0 : PParabolic.Space n) 4))
    (hEnergy : ∀ j < m,
      Integrable (fun z => ‖(if w z < L0/(2:ℝ)^j then -G z else 0)‖ ^ p.val)
        (volume.restrict
          (PParabolic.spaceTimeCylinder (Metric.ball (0 : PParabolic.Space n) 4) (S/8) S)) ∧
      (∫ z, ‖(if w z < L0/(2:ℝ)^j then -G z else 0)‖ ^ p.val
        ∂volume.restrict
          (PParabolic.spaceTimeCylinder (Metric.ball (0 : PParabolic.Space n) 4) (S/8) S)) ≤
        E * (L0/(2:ℝ)^j)^p.val *
          (volume.restrict
            (PParabolic.spaceTimeCylinder (Metric.ball (0 : PParabolic.Space n) 4) (S/8) S)).real
              (Set.univ : Set (PParabolic.Space n × ℝ))) :
    let r : ℝ := (p.val-1)/p.val
    let K : ℝ := (2*H)^(p.val/(p.val-1))*E^(1/(p.val-1))
    let C : ℝ := (volume (Metric.ball (0 : PParabolic.Space n) 4)).toReal *
      (1 + (K*2)^r)
    (volume.restrict
      (PParabolic.spaceTimeCylinder (Metric.ball (0 : PParabolic.Space n) 4) (S/8) S)).real
        {z | w z ≤ L0/(2:ℝ)^m} ≤ C * S * (m:ℝ)^(-r) := by
  classical
  let D : Set (PParabolic.Space n) := Metric.ball (0 : PParabolic.Space n) 4
  let Q : Set (PParabolic.Space n × ℝ) :=
    PParabolic.spaceTimeCylinder D (S/8) S
  let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict Q
  let r : ℝ := (p.val-1)/p.val
  let K : ℝ := (2*H)^(p.val/(p.val-1))*E^(1/(p.val-1))
  let C : ℝ := (volume D).toReal * (1 + (K*2)^r)
  change μ.real {z | w z ≤ L0/(2:ℝ)^m} ≤ C * S * (m:ℝ)^(-r)
  have hSpos : 0 < S := by rw [hS]; positivity
  have hrpos : 0 < r := by
    dsimp [r]
    have hp1 : 1 < p.val := lt_trans (by norm_num) hp
    exact div_pos (by linarith) (by linarith)
  have hrnon : 0 ≤ r := hrpos.le
  have hKpos : 0 < K := by dsimp [K]; positivity
  have hVnon : 0 ≤ (volume D).toReal := ENNReal.toReal_nonneg
  have hQbounded : Bornology.IsBounded Q := by
    dsimp [Q, D, PParabolic.spaceTimeCylinder]
    exact (Metric.isBounded_ball : Bornology.IsBounded
      (Metric.ball (0 : PParabolic.Space n) 4)).prod (Metric.isBounded_Ioo (S/8) S)
  have hμtop : μ Set.univ ≠ ∞ := by
    simpa [μ, Q, Measure.restrict_apply_univ] using hQbounded.measure_lt_top.ne
  have hprod : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D (S/8) S Set.univ =
      volume D * ENNReal.ofReal (S-S/8) :=
    Wiener.dr64_cylinderMeasure_univ D (S/8) S
  have hμcyl : μ = PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D (S/8) S := by
    dsimp [μ, Q, PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, PParabolic.spaceTimeCylinder]
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hμmass : μ.real Set.univ = (volume D).toReal * S * (7/8:ℝ) := by
    rw [Measure.real, hμcyl, hprod]
    rw [ENNReal.toReal_mul]
    rw [ENNReal.toReal_ofReal (by linarith [hSpos] : 0 ≤ S-S/8)]
    ring
  have hμbound : μ.real Set.univ ≤ (volume D).toReal * S := by
    rw [hμmass]
    have hcoef : (0:ℝ) ≤ (volume D).toReal := hVnon
    nlinarith [mul_nonneg hcoef hSpos.le]
  by_cases hm2 : 2 ≤ m
  · have hpower := Wiener.dr64_step1_claim3_power_bound hn p L0 H E S hL0 hH hE
      hSpos m hm2 w G hraw hnon hSlice hEnergy
    have hmReal : (2:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm2
    have hmpos : (0:ℝ) < (m:ℝ) := by linarith
    have hdenpos : (0:ℝ) < (m:ℝ)-1 := by linarith
    have hKnon : 0 ≤ K := hKpos.le
    have hmcast : ((m-1:ℕ):ℝ) = (m:ℝ)-1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ m)]
      simp
    have hden : K/((m:ℝ)-1) ≤ (K*2)/(m:ℝ) := by
      apply (div_le_div_iff₀ hdenpos hmpos).2
      nlinarith [mul_nonneg hKnon (show 0 ≤ (m:ℝ)-2 by linarith)]
    have hcoeff : (K/((m:ℝ)-1))^r ≤ ((K*2)/(m:ℝ))^r :=
      Real.rpow_le_rpow (div_nonneg hKnon (by linarith)) hden hrnon
    have hsplit : ((K*2)/(m:ℝ))^r = (K*2)^r * (m:ℝ)^(-r) := by
      rw [Real.div_rpow (mul_nonneg hKnon (by norm_num)) (by linarith)]
      rw [div_eq_mul_inv, Real.rpow_neg (by positivity : 0 ≤ (m:ℝ))]
    have hfactor : 0 ≤ (K*2)^r * (m:ℝ)^(-r) := by positivity
    have hpower' : μ.real {z | w z ≤ L0/(2:ℝ)^m} ≤
        (K/((m:ℝ)-1))^r * μ.real Set.univ := by
      simpa [μ, Q, D, PParabolic.spaceTimeCylinder, K, r, hmcast] using hpower
    calc
      μ.real {z | w z ≤ L0/(2:ℝ)^m} ≤
          (K/((m:ℝ)-1))^r * μ.real Set.univ := hpower'
      _ ≤ ((K*2)/(m:ℝ))^r * μ.real Set.univ :=
        mul_le_mul_of_nonneg_right hcoeff measureReal_nonneg
      _ = (K*2)^r * (m:ℝ)^(-r) * μ.real Set.univ := by rw [hsplit]
      _ ≤ (K*2)^r * (m:ℝ)^(-r) * ((volume D).toReal * S) :=
        mul_le_mul_of_nonneg_left hμbound hfactor
      _ ≤ C * S * (m:ℝ)^(-r) := by
        dsimp [C]
        have hbase : 0 ≤ (volume D).toReal * S := by positivity
        have ht : 0 ≤ (m:ℝ)^(-r) := by positivity
        have hTstep : (K*2)^r * (m:ℝ)^(-r) ≤
            (1+(K*2)^r) * (m:ℝ)^(-r) :=
          mul_le_mul_of_nonneg_right (by linarith) ht
        calc
          (K*2)^r * (m:ℝ)^(-r) * ((volume D).toReal * S) =
              ((volume D).toReal * S) * ((K*2)^r * (m:ℝ)^(-r)) := by ring
          _ ≤ ((volume D).toReal * S) * ((1+(K*2)^r) * (m:ℝ)^(-r)) :=
            mul_le_mul_of_nonneg_left hTstep hbase
          _ = (volume D).toReal * (1+(K*2)^r) * S * (m:ℝ)^(-r) := by ring
  · have hmEq : m = 1 := by omega
    subst m
    have hAmono : {z | w z ≤ L0/(2:ℝ)^1} ⊆ Set.univ := subset_univ _
    have hAboundReal : μ.real {z | w z ≤ L0/(2:ℝ)^1} ≤ μ.real Set.univ :=
      measureReal_mono hAmono hμtop
    have hsource : μ.real {z | w z ≤ L0/(2:ℝ)^1} ≤ C*S := by
      calc
        μ.real {z | w z ≤ L0/(2:ℝ)^1} ≤ (volume D).toReal * S :=
          hAboundReal.trans hμbound
        _ ≤ (volume D).toReal * S * (1+(K*2)^r) := by
          have htail : 0 ≤ (volume D).toReal * S := by positivity
          have hpow : 0 ≤ (K*2)^r := Real.rpow_nonneg (by positivity) r
          have hcoef : 1 ≤ 1+(K*2)^r := by linarith
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hcoef htail
        _ = C*S := by dsimp [C]; ring
    simpa [Real.one_rpow] using hsource

private theorem dr64_terminal_integral_limit {n : ℕ} {S : ℝ} (hS : 0 < S)
    (F : PParabolic.Space n × ℝ → ℝ≥0∞) (B : ℝ≥0∞)
    (hbound : ∀ N : ℕ,
      (∫⁻ z in dr64Cube (n := n) 4 ×ˢ
        Ioo (S/8) (S-S/(8*((N:ℝ)+1))), F z) ≤ B) :
    (∫⁻ z in dr64Cube (n := n) 4 ×ˢ Ioo (S/8) S, F z) ≤ B := by
  let Q : ℕ → Set (PParabolic.Space n × ℝ) := fun N =>
    dr64Cube 4 ×ˢ Ioo (S/8) (S-S/(8*((N:ℝ)+1)))
  have hmono : Monotone Q := by
    intro i j hij z hz
    refine ⟨hz.1,hz.2.1,?_⟩
    have hden : (i:ℝ)+1 ≤ (j:ℝ)+1 := by exact_mod_cast Nat.add_le_add_right hij 1
    have hgap : S/(8*((j:ℝ)+1)) ≤ S/(8*((i:ℝ)+1)) := by
      apply (div_le_div_iff₀ (by positivity : 0 < 8*((j:ℝ)+1))
        (by positivity : 0 < 8*((i:ℝ)+1))).2
      nlinarith [hS.le,hden]
    exact hz.2.2.trans_le (sub_le_sub_left hgap _)
  have hUnion : (⋃ N : ℕ, Q N) =
      dr64Cube 4 ×ˢ Ioo (S/8) S := by
    ext z
    constructor
    · intro hz
      obtain ⟨N,hN⟩ := mem_iUnion.mp hz
      have hgap : 0 < S/(8*((N:ℝ)+1)) := by positivity
      exact ⟨hN.1,hN.2.1,hN.2.2.trans (by linarith)⟩
    · intro hz
      have hgap : 0 < z.2-S/8 := by linarith [hz.2.1]
      have hst : 0 < S-z.2 := by linarith [hz.2.2]
      obtain ⟨N,hN⟩ := exists_nat_gt (S/(8*(S-z.2)))
      have hN' : S/(8*(S-z.2)) < (N:ℝ) := by exact_mod_cast hN
      have hNs : (N:ℝ) < (N:ℝ)+1 := by exact_mod_cast Nat.lt_succ_self N
      have hN'' : S/(8*(S-z.2)) < (N:ℝ)+1 := lt_trans hN' hNs
      have hmul : S < 8*((N:ℝ)+1)*(S-z.2) := by
        have hmul' : S < ((N:ℝ)+1)*(8*(S-z.2)) :=
          (div_lt_iff₀ (by positivity : 0 < 8*(S-z.2))).mp hN''
        calc
          S < ((N:ℝ)+1)*(8*(S-z.2)) := hmul'
          _ = 8*((N:ℝ)+1)*(S-z.2) := by ring
      have hgapN : S/(8*((N:ℝ)+1)) < S-z.2 := by
        apply (div_lt_iff₀ (by positivity : 0 < 8*((N:ℝ)+1))).2
        nlinarith [hmul]
      apply mem_iUnion.mpr ⟨N,?_⟩
      change z ∈ dr64Cube (n := n) 4 ×ˢ
        Ioo (S/8) (S-S/(8*((N:ℝ)+1)))
      exact ⟨hz.1,hz.2.1,by linarith⟩
  let μ := volume.withDensity F
  have hQmeas : ∀ N, MeasurableSet (Q N) := by
    intro N
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.source_cube_open_compact (n := n) (by norm_num : (0:ℝ)<4)).1.measurableSet.prod
      measurableSet_Ioo
  have hQbound (N : ℕ) : μ (Q N) ≤ B := by
    rw [withDensity_apply F (hQmeas N)]
    exact hbound N
  have hlim := tendsto_measure_iUnion_atTop (μ := μ) hmono
  have hglobal := le_of_tendsto hlim (Eventually.of_forall hQbound)
  rw [hUnion] at hglobal
  change (volume.withDensity F) (dr64Cube 4 ×ˢ Ioo (S/8) S) ≤ B at hglobal
  calc
    (∫⁻ z in dr64Cube (n := n) 4 ×ˢ Ioo (S/8) S, F z) =
        (volume.withDensity F) (dr64Cube 4 ×ˢ Ioo (S/8) S) :=
      (withDensity_apply F
        ((PParabolic.Equation.Internal.LocalEnergy.Weak.source_cube_open_compact (n := n)
          (by norm_num : (0:ℝ)<4)).1.measurableSet.prod measurableSet_Ioo)).symm
    _ ≤ B := hglobal

private theorem dr64_lintegral_majorant {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (F : α → ℝ) (B M : ℝ)
    (hB : 0 ≤ B) (_hM : 0 ≤ M)
    (hμ : μ Set.univ ≤ ENNReal.ofReal M)
    (hF : ∀ᵐ x ∂μ, 0 ≤ F x ∧ F x ≤ B) :
    (∫⁻ x, ENNReal.ofReal (F x) ∂μ) ≤ ENNReal.ofReal (B*M) := by
  calc
    _ ≤ ∫⁻ _ : α, ENNReal.ofReal B ∂μ :=
      lintegral_mono_ae (hF.mono fun _ hx => ENNReal.ofReal_le_ofReal hx.2)
    _ = ENNReal.ofReal B * μ Set.univ := by rw [lintegral_const]
    _ ≤ ENNReal.ofReal B * ENNReal.ofReal M := by
      simpa only [mul_comm] using mul_le_mul_left hμ (ENNReal.ofReal B)
    _ = ENNReal.ofReal (B*M) := by
      rw [← ENNReal.ofReal_mul hB]

private theorem dr64_energy_rhs_pointwise {n : ℕ} (p : PParabolic.Exponent)
    (hp : 2 < p.val) {k : ℝ} (hk : 0 < k)
    (A B : ℝ)
    (Z : PParabolic.Space n × ℝ → ℝ) (w : PParabolic.Space n × ℝ → ℝ)
    (hz : PParabolic.Space n × ℝ) (hZ : Z hz ∈ Icc 0 1)
    (hsp : ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient Z hz‖ ≤ A)
    (htime : |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative Z hz| ≤ B)
    (hw : 0 ≤ w hz) :
    (max (k-w hz) 0)^p.val * Z hz^(p.val-p.val) *
        ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient Z hz‖^p.val +
      (max (k-w hz) 0)^2 * Z hz^(p.val-1) *
        |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative Z hz| ≤
      k^p.val*A^p.val+k^2*B := by
  have hu0 : 0 ≤ max (k-w hz) 0 := le_max_right _ _
  have huk : max (k-w hz) 0 ≤ k := max_le (by linarith) hk.le
  have hpowu : (max (k-w hz) 0)^p.val ≤ k^p.val :=
    Real.rpow_le_rpow hu0 huk p.pos.le
  have hpowg : ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient Z hz‖^p.val ≤ A^p.val :=
    Real.rpow_le_rpow (norm_nonneg _) hsp p.pos.le
  have hfirst :
      (max (k-w hz) 0)^p.val * Z hz^(p.val-p.val) *
        ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient Z hz‖^p.val ≤ k^p.val*A^p.val := by
    rw [sub_self, Real.rpow_zero, mul_one]
    exact mul_le_mul hpowu hpowg (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_nonneg hk.le _)
  have hpowZ : Z hz^(p.val-1) ≤ 1 :=
    Real.rpow_le_one hZ.1 hZ.2 (sub_nonneg.mpr (by linarith [p.one_lt]))
  have hpowZ0 : 0 ≤ Z hz^(p.val-1) := Real.rpow_nonneg hZ.1 _
  have huSq : (max (k-w hz) 0)^2 ≤ k^2 := by
    nlinarith [hu0, huk, hk]
  have huSq0 : 0 ≤ (max (k-w hz) 0)^2 := sq_nonneg _
  have hkSq0 : 0 ≤ k^2 := sq_nonneg _
  have hprod : (max (k-w hz) 0)^2*Z hz^(p.val-1) ≤ k^2 := by
    calc
      _ ≤ k^2*Z hz^(p.val-1) :=
        mul_le_mul_of_nonneg_right huSq hpowZ0
      _ ≤ k^2*1 := mul_le_mul_of_nonneg_left hpowZ hkSq0
      _ = k^2 := by ring
  have hsecond :
      (max (k-w hz) 0)^2 * Z hz^(p.val-1) *
        |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative Z hz| ≤ k^2*B := by
    calc
      _ ≤ k^2*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative Z hz| :=
        mul_le_mul_of_nonneg_right hprod (abs_nonneg _)
      _ ≤ k^2*B := mul_le_mul_of_nonneg_left htime hkSq0
  linarith

end Wiener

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

end Wiener

namespace Wiener

private theorem dr64_deriv_cappedBand {lo hi r : ℝ} (hlohi : lo < hi)
    (hrlo : r ≠ lo) (hrhi : r ≠ hi) :
    deriv (fun s : ℝ => min (max (hi-s) 0) (hi-lo)) r =
      if lo < r ∧ r < hi then -1 else 0 := by
  rcases lt_or_gt_of_ne hrlo with hr | hr
  · have hlocal : (fun s : ℝ => min (max (hi-s) 0) (hi-lo)) =ᶠ[𝓝 r]
        (fun _ => hi-lo) := by
      filter_upwards [Iio_mem_nhds hr] with s hs
      change s < lo at hs
      have hnonneg : 0 ≤ hi-s := by linarith
      have hcap : hi-lo ≤ hi-s := by linarith
      simp [max_eq_left hnonneg, min_eq_right hcap]
    rw [hlocal.deriv_eq, deriv_const]
    have hnot : ¬ (lo < r ∧ r < hi) := by
      rintro ⟨hlt, _⟩
      exact (not_lt_of_gt hr) hlt
    simp [hnot]
  · rcases lt_or_gt_of_ne hrhi with hr' | hr'
    · have hlocal : (fun s : ℝ => min (max (hi-s) 0) (hi-lo)) =ᶠ[𝓝 r]
          (fun s => hi-s) := by
        filter_upwards [Ioo_mem_nhds hr hr'] with s hs
        change lo < s ∧ s < hi at hs
        have hnonneg : 0 ≤ hi-s := by linarith
        have hcap : hi-s ≤ hi-lo := by linarith
        simp [max_eq_left hnonneg, min_eq_left hcap]
      have hderiv : deriv (fun s : ℝ => hi-s) r = -1 :=
        ((hasDerivAt_id r).const_sub hi).deriv
      rw [hlocal.deriv_eq, hderiv]
      simp [hr, hr']
    · have hlocal : (fun s : ℝ => min (max (hi-s) 0) (hi-lo)) =ᶠ[𝓝 r]
          (fun _ => 0) := by
        filter_upwards [Ioi_mem_nhds hr'] with s hs
        change hi < s at hs
        have hnonpos : hi-s ≤ 0 := by linarith
        simp [max_eq_right hnonpos, min_eq_left (sub_pos.mpr hlohi).le]
      rw [hlocal.deriv_eq, deriv_const]
      have hnot : ¬ (lo < r ∧ r < hi) := by
        rintro ⟨_, hlt⟩
        exact (not_lt_of_gt hr') hlt
      simp [hnot]

private theorem dr64_cappedBand_hasWeakGradientOn {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (w : PParabolic.FunctionSpaces.W1pFunction D p.q) {lo hi : ℝ} (hlohi : lo < hi) :
    PParabolic.FunctionSpaces.HasWeakGradientOn D
      (fun x => min (max (hi-w x) 0) (hi-lo))
      (fun x i => if lo < w x ∧ w x < hi then -w.grad x i else 0) := by
  let F : ℝ → ℝ := fun r => min (max (hi-r) 0) (hi-lo)
  have hlin : LipschitzWith 1 (fun r : ℝ => hi-r) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [Real.dist_eq, sub_sub_sub_cancel_left, abs_sub_comm, id_eq] using
      (LipschitzWith.id.dist_le_mul x y)
  have hF : LipschitzWith 1 F := (hlin.max_const 0).min_const (hi-lo)
  have hcomp := PParabolic.FunctionSpaces.Internal.lipschitz_weakGradient D hD hb p w F 1 hF
  have hzeroLo := PParabolic.FunctionSpaces.Internal.sobolev_gradient_zero_on_null_preimage D hD hb p w
    {lo} (measure_singleton lo)
  have hzeroHi := PParabolic.FunctionSpaces.Internal.sobolev_gradient_zero_on_null_preimage D hD hb p w
    {hi} (measure_singleton hi)
  apply (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := hcomp) EventuallyEq.rfl)
  intro i
  filter_upwards [hzeroLo, hzeroHi] with x hxlo hxhi
  by_cases hxl : w x = lo
  · have hz := hxlo (by simpa only [mem_singleton_iff] using hxl)
    simp [F, hxl, hz]
  · by_cases hxh : w x = hi
    · have hz := hxhi (by simpa only [mem_singleton_iff] using hxh)
      simp [F, hxh, hz]
    · have hd := dr64_deriv_cappedBand hlohi hxl hxh
      rw [hd]
      by_cases hband : lo < w x ∧ w x < hi <;> simp [hband]

private theorem dr64_cappedBand_slice_W11 {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    {a b : ℝ} {W : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b W G) {lo hi : ℝ}
    (hlohi : lo < hi) :
    ∀ᵐ t ∂volume.restrict (Ioo a b),
      MemLp (fun x => min (max (hi-W (x,t)) 0) (hi-lo)) 1 (volume.restrict D) ∧
      MemLp (fun x => if lo < W (x,t) ∧ W (x,t) < hi then -G (x,t) else 0)
        1 (volume.restrict D) ∧
      PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => min (max (hi-W (x,t)) 0) (hi-lo))
        (fun x => ((if lo < W (x,t) ∧ W (x,t) < hi then -G (x,t) else 0).toVec)) ∧
      (∀ x, hi ≤ W (x,t) → min (max (hi-W (x,t)) 0) (hi-lo) = 0) ∧
      (∀ x, W (x,t) ≤ lo → min (max (hi-W (x,t)) 0) (hi-lo) = hi-lo) := by
  let μ := volume.restrict D
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  filter_upwards [PParabolic.Analysis.Internal.ae_memLp_sections p hE.value_memLp,
    PParabolic.Analysis.Internal.ae_memLp_sections p hE.gradient_memLp, hE.weakGradient] with t hWt hGt hweak
  let w : PParabolic.FunctionSpaces.W1pFunction D p.q :=
    { toFun := fun x => W (x,t)
      grad := fun x i => G (x,t) i
      memLp := hWt
      gradMemLp := fun i => hGt.eval_piLp i
      hasWeakGradient := hweak }
  have hcapGrad := dr64_cappedBand_hasWeakGradientOn hD hb w hlohi
  let f : PParabolic.Space n → ℝ := fun x => min (max (hi-W (x,t)) 0) (hi-lo)
  let g : PParabolic.Space n → PParabolic.HilbertVec n :=
    fun x => if lo < W (x,t) ∧ W (x,t) < hi then -G (x,t) else 0
  have hmask : NullMeasurableSet {x | lo < W (x,t) ∧ W (x,t) < hi} μ :=
    (nullMeasurableSet_lt aemeasurable_const hWt.1.aemeasurable).inter
      (nullMeasurableSet_lt hWt.1.aemeasurable aemeasurable_const)
  have hgmeas : AEStronglyMeasurable g μ := by
    apply (hGt.1.neg.indicator₀ hmask).congr
    filter_upwards with x
    by_cases hx : lo < W (x,t) ∧ W (x,t) < hi
    · simp [g, Set.indicator, hx]
    · simp [g, Set.indicator, hx]
  have hgq : MemLp g p.q μ := by
    apply hGt.norm.mono' hgmeas
    filter_upwards with x
    change ‖if lo < W (x,t) ∧ W (x,t) < hi then -G (x,t) else 0‖ ≤ ‖G (x,t)‖
    split_ifs
    · exact (norm_neg _).le
    · simpa only [norm_zero] using norm_nonneg (G (x,t))
  have hgm : MemLp g 1 μ := hgq.mono_exponent (show 1 ≤ p.q from Fact.out)
  have hfmeas : AEStronglyMeasurable f μ := by
    have hcont : Continuous (fun r : ℝ => min (max (hi-r) 0) (hi-lo)) :=
      by fun_prop
    exact (hcont.comp_aestronglyMeasurable hWt.1).congr (by
      filter_upwards with x
      rfl)
  have hfmq : MemLp f p.q μ := by
    apply MemLp.of_bound hfmeas (hi-lo)
    filter_upwards with x
    rw [Real.norm_eq_abs,
      abs_of_nonneg (le_min (le_max_right _ _) (sub_nonneg.mpr hlohi.le))]
    exact min_le_right _ _
  have hfm : MemLp f 1 μ := hfmq.mono_exponent (show 1 ≤ p.q from Fact.out)
  have hgrad : PParabolic.FunctionSpaces.HasWeakGradientOn D f (fun x => (g x).toVec) := by
    apply (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := hcapGrad) EventuallyEq.rfl)
    intro i
    filter_upwards with x
    by_cases hx : lo < W (x,t) ∧ W (x,t) < hi <;> simp [w, g, hx]
  have hzero : ∀ x, hi ≤ W (x,t) → f x = 0 := by
    intro x hx
    dsimp [f]
    rw [max_eq_right (sub_nonpos.mpr hx), min_eq_left (sub_nonneg.mpr hlohi.le)]
  have hsat : ∀ x, W (x,t) ≤ lo → f x = hi-lo := by
    intro x hx
    dsimp [f]
    rw [max_eq_left (sub_nonneg.mpr (by linarith)), min_eq_right (by linarith)]
  exact ⟨hfm, hgm, hgrad, hzero, hsat⟩

private theorem dr64_restricted_predicate_congr {n : ℕ}
    {B : Set (PParabolic.Space n)} (hB : MeasurableSet B) {f g : PParabolic.Space n → ℝ}
    (hfg : f =ᵐ[volume.restrict B] g) (P : ℝ → Prop) :
    {x | x ∈ B ∧ P (f x)} =ᵐ[volume] {x | x ∈ B ∧ P (g x)} := by
  filter_upwards [(ae_restrict_iff' hB).mp hfg] with x hx
  change (x ∈ B ∧ P (f x)) = (x ∈ B ∧ P (g x))
  by_cases hxB : x ∈ B
  · rw [hx hxB]
  · simp only [hxB, false_and]

private theorem dr64_fixed_slice_poincare {n : ℕ} (hn : 1 ≤ n)
    {p : PParabolic.Exponent} {a b : ℝ} {W : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n} (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p
      (dr64Cube (n := n) 4) a b W G) (L0 β hi : ℝ)
    (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hhi : 0 < hi) (hhiL0 : hi ≤ L0)
    (hhigh : ∀ᵐ t ∂volume.restrict (Ioo a b),
      β * (volume (dr64Cube (n := n) 4)).toReal ≤
        (volume {x | x ∈ dr64Cube (n := n) 4 ∧ L0 < W (x,t)}).toReal) :
    ∀ᵐ t ∂volume.restrict (Ioo a b),
      (∀ x, L0 < W (x,t) → min (max (hi-W (x,t)) 0) (hi/2) = 0) ∧
      (∀ x, W (x,t) ≤ hi/2 → min (max (hi-W (x,t)) 0) (hi/2) = hi/2) ∧
      PParabolic.FunctionSpaces.HasWeakGradientOn (dr64Cube 4)
        (fun x => min (max (hi-W (x,t)) 0) (hi/2))
        (fun x => (if hi/2 < W (x,t) ∧ W (x,t) < hi then -G (x,t) else 0).toVec) ∧
      (hi/2 * (volume {x | x ∈ dr64Cube 4 ∧ W (x,t) ≤ hi/2}).toReal ≤
        2*4*(1+β⁻¹) * ∑ i : Fin n,
          ∫ x in dr64Cube 4,
            |if hi/2 < W (x,t) ∧ W (x,t) < hi then -G (x,t) i else 0|) := by
  let B : Set (PParabolic.Space n) := dr64Cube (n := n) 4
  let μ := volume.restrict B
  have hBopen : IsOpen B :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.source_cube_open_compact (n := n)
      (by norm_num : (0:ℝ) < 4)).1
  have hBcompact : IsCompact (closure B) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.source_cube_open_compact (n := n)
      (by norm_num : (0:ℝ) < 4)).2
  have hB : MeasurableSet B := hBopen.measurableSet
  have hBbound : Bornology.IsBounded B := hBcompact.isBounded.subset subset_closure
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hBbound.measure_lt_top.ne
  have hcap := dr64_cappedBand_slice_W11 hBopen hBbound hE
    (show hi/2 < hi by linarith)
  filter_upwards [hcap, PParabolic.Analysis.Internal.ae_memLp_sections p hE.value_memLp, hhigh]
    with t ht hWt hhight
  rcases ht with ⟨hf, hg, hgrad, hzero, hsat⟩
  let f : PParabolic.Space n → ℝ := fun x => min (max (hi-W (x,t)) 0) (hi-hi/2)
  let g : PParabolic.Space n → PParabolic.HilbertVec n :=
    fun x => if hi/2 < W (x,t) ∧ W (x,t) < hi then -G (x,t) else 0
  let w0 := hWt.1.mk (fun x => W (x,t))
  have hw0 : Measurable w0 := hWt.1.stronglyMeasurable_mk.measurable
  have heq : (fun x => W (x,t)) =ᵐ[μ] w0 := hWt.1.ae_eq_mk
  let E : Set (PParabolic.Space n) := {x | x ∈ B ∧ L0 < w0 x}
  let L : Set (PParabolic.Space n) := {x | x ∈ B ∧ w0 x ≤ hi/2}
  have hEmeas : MeasurableSet E := hB.inter (measurableSet_lt measurable_const hw0)
  have hLmeas : MeasurableSet L := hB.inter (measurableSet_le hw0 measurable_const)
  have hEsub : E ⊆ B := fun _ hx => hx.1
  have hLsub : L ⊆ B := fun _ hx => hx.1
  have hEeq : volume {x | x ∈ B ∧ L0 < W (x,t)} = volume E :=
    measure_congr (dr64_restricted_predicate_congr hB heq (fun r => L0 < r))
  have hLeq : volume {x | x ∈ B ∧ W (x,t) ≤ hi/2} = volume L :=
    measure_congr (dr64_restricted_predicate_congr hB heq (fun r => r ≤ hi/2))
  have hsize : β * (volume B).toReal ≤ (volume E).toReal := by
    rw [← hEeq]
    exact hhight
  have hzeroE : ∀ᵐ x ∂volume.restrict E, f x = 0 := by
    have heqE := heq.filter_mono
      (ae_mono (Measure.restrict_mono hEsub le_rfl))
    filter_upwards [heqE, ae_restrict_mem hEmeas] with x hx hxE
    have hxactual : L0 < W (x,t) := by rw [hx]; exact hxE.2
    exact hzero x (lt_of_le_of_lt hhiL0 hxactual).le
  let u : PParabolic.FunctionSpaces.Internal.W11Function B :=
    { toFun := f
      grad := fun x => (g x).toVec
      memLp := hf
      gradMemLp := fun i => by
        simpa only [PParabolic.HilbertVec.toVec] using hg.eval_piLp i
      hasWeakGradient := by simpa only [PParabolic.HilbertVec.toVec] using hgrad }
  have hPoincare := PParabolic.Regularity.Internal.dr6_1_zero_set_poincare hn
    (show (0:ℝ) < 4 by norm_num) hβ hβ1 u E hEmeas hEsub hsize hzeroE
  have heqL := heq.filter_mono (ae_mono (Measure.restrict_mono hLsub le_rfl))
  have hsatL : (fun x => |f x|) =ᵐ[volume.restrict L] (fun _ => hi-hi/2) := by
    filter_upwards [heqL, ae_restrict_mem hLmeas] with x hx hxL
    have hval := hsat x (by rw [hx]; exact hxL.2)
    dsimp only [f]
    rw [hval, abs_of_pos (by linarith : 0 < hi-hi/2)]
  have hlowcap : (hi-hi/2) * (volume L).toReal ≤
      (∫ x in B, |f x|) := by
    calc
      (hi-hi/2) * (volume L).toReal = ∫ x in L, hi-hi/2 := by
        simp only [integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul,
          mul_comm (volume L).toReal]
      _ = ∫ x in L, |f x| := by rw [integral_congr_ae hsatL]
      _ ≤ ∫ x in B, |f x| := setIntegral_mono_set
        ((memLp_one_iff_integrable.mp hf).abs)
        (ae_of_all _ (fun x => abs_nonneg (f x)))
        (ae_of_all _ (fun x hx => hx.1))
  have hlow := hlowcap.trans (by simpa [u, B, dr64Cube] using hPoincare)
  have hfinal : (hi/2) * (volume {x | x ∈ B ∧ W (x,t) ≤ hi/2}).toReal ≤
      2*4*(1+β⁻¹) * ∑ i : Fin n,
        ∫ x in B, |if hi/2 < W (x,t) ∧ W (x,t) < hi then -G (x,t) i else 0| := by
    have hwidth : hi-hi/2=hi/2 := by ring
    have hLeq' : volume {x | x ∈ B ∧ W (x,t) ≤ hi-hi/2} = volume L := by
      simpa only [hwidth] using hLeq
    have hLowSet : {x | x ∈ B ∧ W (x,t) ≤ hi/2} =
        {x | x ∈ B ∧ W (x,t) ≤ hi-hi/2} := by
      ext x
      constructor
      · rintro ⟨hxB, hx⟩
        exact ⟨hxB, by nlinarith [hwidth]⟩
      · rintro ⟨hxB, hx⟩
        exact ⟨hxB, by nlinarith [hwidth]⟩
    have hLeqSource : volume {x | x ∈ B ∧ W (x,t) ≤ hi/2} = volume L := by
      rw [hLowSet, hLeq']
    calc
      _ = (hi/2) * (volume L).toReal := by rw [hLeqSource]
      _ = (hi-hi/2) * (volume L).toReal := by congr 1; ring
      _ ≤ _ := by
        have hcoordSum :
            (∑ i : Fin n, ∫ x in dr64Cube 4, |(g x).toVec i|) =
              ∑ i : Fin n, ∫ x in dr64Cube 4,
                |if hi/2 < W (x,t) ∧ W (x,t) < hi then -G (x,t) i else 0| := by
          apply Finset.sum_congr rfl
          intro i _
          apply integral_congr_ae
          filter_upwards with x
          by_cases hx : hi/2 < W (x,t) ∧ W (x,t) < hi <;>
            simp [g, hx, PParabolic.HilbertVec.toVec]
        simp only [dr64Cube] at hcoordSum
        have hlow' := hlow
        rw [hcoordSum] at hlow'
        exact hlow'
  have hzeroSrc : ∀ x, L0 < W (x,t) →
      min (max (hi-W (x,t)) 0) (hi/2) = 0 := by
    intro x hx
    have h := hzero x (lt_of_le_of_lt hhiL0 hx).le
    simpa only [show hi-hi/2=hi/2 by ring] using h
  have hsatSrc : ∀ x, W (x,t) ≤ hi/2 →
      min (max (hi-W (x,t)) 0) (hi/2) = hi/2 := by
    intro x hx
    have h := hsat x hx
    simpa only [show hi-hi/2=hi/2 by ring] using h
  have hgradSrc : PParabolic.FunctionSpaces.HasWeakGradientOn B
      (fun x => min (max (hi-W (x,t)) 0) (hi/2))
      (fun x => (if hi/2 < W (x,t) ∧ W (x,t) < hi then -G (x,t) else 0).toVec) := by
    simpa only [show hi-hi/2=hi/2 by ring] using hgrad
  exact ⟨hzeroSrc, hsatSrc, hgradSrc, hfinal⟩

end Wiener

namespace Wiener

private theorem dr64_level_scale (p L : ℝ) (hp : 2 < p) (hL : 0 < L)
    (j m : ℕ) (hjm : j ≤ m) :
    let kj : ℝ := L / (2 : ℝ) ^ j
    let km : ℝ := L / (2 : ℝ) ^ m
    0 < km ∧ km ≤ kj ∧ kj ^ (2 : ℝ) ≤ kj ^ p * (8 * km ^ (2-p)) := by
  dsimp only
  let kj : ℝ := L / (2 : ℝ) ^ j
  let km : ℝ := L / (2 : ℝ) ^ m
  have hpow : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hjm
  have hcross : L * (2 : ℝ) ^ j ≤ L * (2 : ℝ) ^ m :=
    mul_le_mul_of_nonneg_left hpow hL.le
  have hkm : 0 < km := by dsimp [km]; positivity
  have hkj : 0 < kj := by dsimp [kj]; positivity
  have hkmkj : km ≤ kj := by
    dsimp [km, kj]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact hcross
  have hpowNeg : kj ^ (2-p) ≤ km ^ (2-p) :=
    Real.rpow_le_rpow_of_nonpos hkm hkmkj (by linarith)
  have hid : p + (2-p) = 2 := by ring
  have hrpow : kj ^ (2 : ℝ) = kj ^ p * kj ^ (2-p) := by
    calc
      kj ^ (2 : ℝ) = kj ^ (p + (2-p)) := by rw [hid]
      _ = kj ^ p * kj ^ (2-p) := Real.rpow_add hkj p (2-p)
  refine ⟨hkm, hkmkj, ?_⟩
  rw [hrpow]
  calc
    kj ^ p * kj ^ (2-p) ≤ kj ^ p * km ^ (2-p) :=
      mul_le_mul_of_nonneg_left hpowNeg (Real.rpow_nonneg hkj.le _)
    _ ≤ kj ^ p * (8 * km ^ (2-p)) := by
      have hkpow : 0 ≤ km ^ (2-p) := Real.rpow_nonneg hkm.le _
      have hone : km ^ (2-p) ≤ 8 * km ^ (2-p) := by nlinarith
      exact mul_le_mul_of_nonneg_left hone (Real.rpow_nonneg hkj.le _)

end Wiener

namespace Wiener

private theorem dr64_product_cutoff {n : ℕ} (S : ℝ) (hS : 0 < S)
    (η : PParabolic.Space n → ℝ) (θ : ℝ → ℝ) (Lη Lθ : ℝ≥0)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (_hcη : HasCompactSupport η)
    (hsη : tsupport η ⊆ dr64Cube 8) (hη01 : ∀ x, η x ∈ Icc 0 1)
    (hηone : ∀ x ∈ closure (dr64Cube 4), η x = 1)
    (hηlip : LipschitzWith Lη η)
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (_hcθ : HasCompactSupport θ)
    (hsθ : tsupport θ ⊆ Ioo (1 / 16 : ℝ) 2)
    (hθ01 : ∀ t, θ t ∈ Icc 0 1)
    (hθone : ∀ t ∈ Icc (1 / 8 : ℝ) 1, θ t = 1)
    (hθlip : LipschitzWith Lθ θ) :
    ∃ (Z : PParabolic.Space n × ℝ → ℝ),
      Z = PParabolic.Equation.Internal.LocalEnergy.Weak.tensorTest η (fun t => θ (S⁻¹ * t)) ∧
      LipschitzWith (Lη + Lθ * ‖S⁻¹‖₊) Z ∧
      (∀ z, Z z ∈ Icc 0 1) ∧
      (∀ t, tsupport (fun x : PParabolic.Space n => Z (x,t)) ⊆ closure (dr64Cube 8)) ∧
      (∀ x, Z (x,S/32) = 0) ∧
      (∀ x ∈ closure (dr64Cube 4), ∀ t ∈ Icc (S/8) S, Z (x,t) = 1) ∧
      (∀ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient Z z‖ ≤
        (n : ℝ) * (Lη : ℝ)) ∧
      (∀ z, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative Z z| ≤
        (Lθ : ℝ) * ‖S⁻¹‖₊) := by
  let θS : ℝ → ℝ := fun t => θ (S⁻¹ • t)
  let Z : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.LocalEnergy.Weak.tensorTest η θS
  have hθSC1 : ContDiff ℝ (⊤ : ℕ∞) θS := by
    dsimp [θS]
    exact hθ.comp (contDiff_id.const_smul S⁻¹)
  have hscale : LipschitzWith ‖S⁻¹‖₊ (fun t : ℝ => S⁻¹ • t) :=
    lipschitzWith_smul (S⁻¹ : ℝ)
  have hθSlip : LipschitzWith (Lθ * ‖S⁻¹‖₊) θS := by
    dsimp [θS]
    exact hθlip.comp hscale
  have hηJoint : LipschitzWith Lη
      (fun z : PParabolic.Space n × ℝ => η z.1) := by
    simpa only [Function.comp_def, mul_one] using hηlip.comp LipschitzWith.prod_fst
  have hθJoint : LipschitzWith (Lθ * ‖S⁻¹‖₊)
      (fun z : PParabolic.Space n × ℝ => θS z.2) := by
    simpa only [Function.comp_def, mul_one] using hθSlip.comp LipschitzWith.prod_snd
  have h01η (z : PParabolic.Space n × ℝ) : 0 ≤ η z.1 ∧ η z.1 ≤ 1 := hη01 z.1
  have h01θ (z : PParabolic.Space n × ℝ) : 0 ≤ θS z.2 ∧ θS z.2 ≤ 1 := by
    exact hθ01 (S⁻¹ • z.2)
  have hZlip : LipschitzWith (Lη + Lθ * ‖S⁻¹‖₊) Z := by
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.lipschitz_mul_unit_cutoffs hηJoint hθJoint h01η h01θ
  have hηC1 : ContDiff ℝ 1 η := hη.of_le (by simp)
  have hθSC1' : ContDiff ℝ 1 θS := hθSC1.of_le (by simp)
  have hspgrad (x : PParabolic.Space n) :
      ‖PParabolic.FunctionSpaces.smoothSpatialGradient η x‖ ≤ (n : ℝ) * (Lη : ℝ) := by
    have hDf : ‖fderiv ℝ η x‖ ≤ (Lη : ℝ) :=
      norm_fderiv_le_of_lipschitz ℝ hηlip
    have hcoord (i : Fin n) :
        |fderiv ℝ η x (PParabolic.FunctionSpaces.Internal.basisVec i)| ≤ (Lη : ℝ) := by
      have hdir : ‖PParabolic.FunctionSpaces.Internal.basisVec i‖ ≤ 1 := by simp [PParabolic.FunctionSpaces.Internal.basisVec, Pi.norm_single]
      calc
        |fderiv ℝ η x (PParabolic.FunctionSpaces.Internal.basisVec i)| =
            ‖fderiv ℝ η x (PParabolic.FunctionSpaces.Internal.basisVec i)‖ := by rw [Real.norm_eq_abs]
        _ ≤ ‖fderiv ℝ η x‖ * ‖PParabolic.FunctionSpaces.Internal.basisVec i‖ := (fderiv ℝ η x).le_opNorm _
        _ ≤ (Lη : ℝ) * 1 := mul_le_mul hDf hdir (norm_nonneg _) (by positivity)
        _ = (Lη : ℝ) := by ring
    calc
      ‖PParabolic.FunctionSpaces.smoothSpatialGradient η x‖ =
          ‖PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ η x (PParabolic.FunctionSpaces.Internal.basisVec i))‖ := rfl
      _ ≤ ∑ i : Fin n, |fderiv ℝ η x (PParabolic.FunctionSpaces.Internal.basisVec i)| :=
        PParabolic.FunctionSpaces.Internal.norm_ofVec_le_sum_abs _
      _ ≤ ∑ _i : Fin n, (Lη : ℝ) := Finset.sum_le_sum (fun i _ => hcoord i)
      _ = (n : ℝ) * (Lη : ℝ) := by simp
  have hsp (z : PParabolic.Space n × ℝ) :
      ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient Z z‖ ≤ (n : ℝ) * (Lη : ℝ) := by
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.testSpatialGradient_tensorTest hηC1 hθSC1' z]
    rw [norm_smul]
    have hθnonneg : 0 ≤ θS z.2 := (h01θ z).1
    rw [Real.norm_eq_abs, abs_of_nonneg hθnonneg]
    calc
      θS z.2 * ‖PParabolic.FunctionSpaces.smoothSpatialGradient η z.1‖ ≤
          1 * ((n : ℝ) * (Lη : ℝ)) :=
        mul_le_mul (h01θ z).2 (hspgrad z.1) (norm_nonneg _) (by positivity)
      _ = (n : ℝ) * (Lη : ℝ) := by ring
  have hderivS (t : ℝ) : |deriv θS t| ≤ (Lθ * ‖S⁻¹‖₊ : ℝ) :=
    norm_deriv_le_of_lipschitz hθSlip
  have htime (z : PParabolic.Space n × ℝ) :
      |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative Z z| ≤ (Lθ : ℝ) * ‖S⁻¹‖₊ := by
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.testTimeDerivative_tensorTest hηC1 hθSC1' z]
    rw [abs_mul, abs_of_nonneg (hη01 z.1).1]
    have hηle : η z.1 ≤ 1 := (hη01 z.1).2
    have hderiv : 0 ≤ |deriv θS z.2| := abs_nonneg _
    have hbound := hderivS z.2
    calc
      η z.1 * |deriv θS z.2| ≤ 1 * |deriv θS z.2| :=
        mul_le_mul_of_nonneg_right hηle hderiv
      _ = |deriv θS z.2| := by ring
      _ ≤ (Lθ : ℝ) * ‖S⁻¹‖₊ := hbound
  have hZ01 (z : PParabolic.Space n × ℝ) : Z z ∈ Icc 0 1 := by
    change η z.1 * θS z.2 ∈ Icc 0 1
    exact ⟨mul_nonneg (hη01 z.1).1 (h01θ z).1,
      mul_le_one₀ (hη01 z.1).2 (h01θ z).1 (h01θ z).2⟩
  have hsZ (t : ℝ) :
      tsupport (fun x : PParabolic.Space n => Z (x,t)) ⊆ closure (dr64Cube 8) := by
    change closure (Function.support (fun x : PParabolic.Space n => Z (x,t))) ⊆ _
    apply closure_minimal _ isClosed_closure
    intro x hx
    have hZne : Z (x,t) ≠ 0 := by simpa only [Function.mem_support] using hx
    have hηne : η x ≠ 0 := left_ne_zero_of_mul (by simpa [Z, θS,
      PParabolic.Equation.Internal.LocalEnergy.Weak.tensorTest] using hZne)
    exact subset_closure (hsη (subset_tsupport η (Function.mem_support.mpr hηne)))
  have hbottom : ∀ x, Z (x,S/32) = 0 := by
    intro x
    have hnot : S⁻¹ • (S/32) ∉ tsupport θ := by
      intro ht
      have hmem := hsθ ht
      have heq : S⁻¹ • (S/32) = (1/32 : ℝ) := by
        rw [smul_eq_mul]
        field_simp
      rw [heq] at hmem
      norm_num at hmem
    have htheta0 : θ (S⁻¹ • (S/32)) = 0 := by
      apply Function.notMem_support.mp
      intro hmem
      exact hnot (subset_tsupport θ hmem)
    change η x * θ (S⁻¹ • (S/32)) = 0
    exact mul_eq_zero.mpr (Or.inr htheta0)
  have hone : ∀ x ∈ closure (dr64Cube 4), ∀ t ∈ Icc (S/8) S,
      Z (x,t) = 1 := by
    intro x hx t ht
    have ht' : S⁻¹ • t ∈ Icc (1/8 : ℝ) 1 := by
      have harg : S⁻¹ • t = t / S := by
        rw [smul_eq_mul]
        field_simp
      rw [harg]
      constructor
      · apply (le_div_iff₀ hS).2
        nlinarith [ht.1]
      · apply (div_le_iff₀ hS).2
        nlinarith [ht.2]
    have hηone' := hηone x hx
    have hθone' := hθone (S⁻¹ • t) ht'
    change η x * θ (S⁻¹ • t) = 1
    rw [hηone', hθone']
    ring
  exact ⟨Z, rfl, hZlip, hZ01, hsZ, hbottom, hone, hsp, htime⟩

end Wiener

namespace Wiener

private theorem dr64_product_cutoff_bottom {n : ℕ} {S a : ℝ}
    (hS : 0 < S) (ha : a < S/16) {η : PParabolic.Space n → ℝ} {θ : ℝ → ℝ}
    {Z : PParabolic.Space n × ℝ → ℝ}
    (hsθ : tsupport θ ⊆ Ioo (1/16 : ℝ) 2)
    (hZ : Z = PParabolic.Equation.Internal.LocalEnergy.Weak.tensorTest η (fun t => θ (S⁻¹*t))) :
    ∀ x, Z (x,a)=0 := by
  intro x
  have harg : S⁻¹*a < (1/16 : ℝ) := by
    rw [inv_mul_eq_div]
    apply (div_lt_iff₀ hS).2
    nlinarith only [ha]
  have hnot : S⁻¹*a ∉ tsupport θ := by
    intro h
    have hh := hsθ h
    linarith only [hh.1,harg]
  have hθ : θ (S⁻¹*a)=0 := by
    apply Function.notMem_support.mp
    intro h
    exact hnot (subset_tsupport θ h)
  rw [hZ]
  simp only [PParabolic.Equation.Internal.LocalEnergy.Weak.tensorTest, hθ, mul_zero]

private theorem dr64_inv_norm_real {S : ℝ} (hS : 0 < S) :
    (‖S⁻¹‖₊ : ℝ) = 1/S := by
  have hnorm : (‖S⁻¹‖₊ : ℝ) = ‖S⁻¹‖ := by simp
  rw [hnorm, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hS)]
  simp only [one_div]

end Wiener

namespace Wiener

private theorem dr64_raw_of_weak {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {w : PParabolic.Space n × ℝ → ℝ}
    (hu : PParabolic.IsWeakSupersolution p U w) :
    ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.IsWeakSupersolutionWith p U w G := by
  rcases hu with ⟨hSob, G, hG, hsource⟩
  refine ⟨G, ⟨?_, hsource⟩⟩
  refine ⟨hSob.1, hG.1, ?_⟩
  intro D hD hDc a b hab hsub
  have hcl : closure (PParabolic.spaceTimeCylinder D a b) =
      closure D ×ˢ Icc a b := by
    rw [PParabolic.spaceTimeCylinder, closure_prod_eq, closure_Ioo hab.ne]
  have hcylinder : IsCompact (closure (PParabolic.spaceTimeCylinder D a b)) := by
    rw [hcl]
    exact hDc.prod isCompact_Icc
  have hsubset : closure (PParabolic.spaceTimeCylinder D a b) ⊆ U := by
    rw [hcl]
    exact hsub
  exact hG.2 D hD a b hab hcylinder hsubset

end Wiener

namespace Wiener

/-- Compact-cylinder energy control from the local energy inequality and its
terminal-time limit. -/
theorem _root_.PParabolic.Regularity.Internal.dr64_step1_claim1 {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (m : ℕ), 1 ≤ m → ∀ (L0 : ℝ), 0 < L0 →
    ∀ (S : ℝ), S = 8*(L0/(2:ℝ)^m)^(2-p.val) →
    ∃ (η : PParabolic.Space n → ℝ) (θ : ℝ → ℝ) (Lη Lθ : ℝ≥0),
      ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧
      tsupport η ⊆ {x : PParabolic.Space n | ∀ i, |x i| < 8} ∧
      (∀ x, η x ∈ Icc 0 1) ∧
      (∀ x ∈ closure {x : PParabolic.Space n | ∀ i, |x i| < 4}, η x=1) ∧
      LipschitzWith Lη η ∧
      (∀ x i, |fderiv ℝ η x (PParabolic.FunctionSpaces.Internal.basisVec i)| ≤ (Lη:ℝ)) ∧
      ContDiff ℝ (⊤ : ℕ∞) θ ∧ HasCompactSupport θ ∧
      tsupport θ ⊆ Ioo (1/16:ℝ) 2 ∧ (∀ t, θ t ∈ Icc 0 1) ∧
      (∀ t∈Icc (1/8:ℝ) 1, θ t=1) ∧ LipschitzWith Lθ θ ∧
      (∀ t, |deriv θ t| ≤ (Lθ:ℝ)) ∧
    ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
    ({x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioo (0:ℝ) S ⊆ U) →
    ∀ (w : PParabolic.Space n × ℝ → ℝ),
      PParabolic.IsWeakSupersolution p U w →
      (∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
        {x : PParabolic.Space n | ∀ i, |x i| < 16} 0 S, 0 ≤ w z) →
    ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.IsWeakSupersolutionWith p U w G ∧
      ∀ j ≤ m,
        (∀ᵐ t ∂volume.restrict (Ioo (S/8) S),
          PParabolic.FunctionSpaces.HasWeakGradientOn {x : PParabolic.Space n | ∀ i, |x i| < 4}
            (fun x => max (L0/(2:ℝ)^j - w (x,t)) 0)
            (fun x i => if w (x,t) < L0/(2:ℝ)^j then -G (x,t) i else 0)) ∧
        ((∫⁻ z in {x : PParabolic.Space n | ∀ i, |x i| < 4} ×ˢ Ioo (S/8) S,
          ENNReal.ofReal (‖if w z < L0/(2:ℝ)^j then -G z else 0‖^p.val)
            ∂volume ≤ ENNReal.ofReal
              (C*((L0/(2:ℝ)^j)^p.val*S+(L0/(2:ℝ)^j)^2))) ∧
         (∫⁻ z in {x : PParabolic.Space n | ∀ i, |x i| < 4} ×ˢ Ioo (S/8) S,
          ENNReal.ofReal (‖if w z < L0/(2:ℝ)^j then -G z else 0‖^p.val)
            ∂volume ≤ ENNReal.ofReal (C*(L0/(2:ℝ)^j)^p.val*S))) := by
  classical
  have hq : max p.val 2 ≤ p.val := max_le_iff.mpr ⟨le_rfl,hp.le⟩
  obtain ⟨C0,hC0,hDR1⟩ := PParabolic.Regularity.Internal.dr1_lower_truncation_energy p p.val hq
  obtain ⟨η,θ,Lη,Lθ,hη,hcη,hsη,hη01,hηone,hηlip,hηderiv,
      hθ,hcθ,hsθ,hθ01,hθone,hθlip,hθderiv⟩ := Wiener.dr64_cutoffs n
  let K16 : Set (PParabolic.Space n) := Wiener.dr64Cube (n := n) 16
  have hK16compact : IsCompact (closure K16) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.source_cube_open_compact (n := n)
      (by norm_num : (0:ℝ)<16)).2
  have hK16bounded : Bornology.IsBounded K16 :=
    hK16compact.isBounded.subset subset_closure
  have hVfinite : volume K16 ≠ ∞ := hK16bounded.measure_lt_top.ne
  let V : ℝ := (volume K16).toReal
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  let A : ℝ := (n:ℝ)*(Lη:ℝ)
  let Cbase : ℝ := C0*(V+1)*(A^p.val+(Lθ:ℝ)+1)
  let C : ℝ := 2*Cbase
  have hAp : 0 ≤ A^p.val := Real.rpow_nonneg (by positivity : 0 ≤ A) _
  have hC : 0 < C := by
    dsimp [C]
    have hV1 : 0 < V+1 := by linarith
    have hA1 : 0 < A^p.val+(Lθ:ℝ)+1 := by positivity
    positivity
  have hCbase : 0 < Cbase := by
    dsimp [Cbase]
    positivity
  have hCbase_le_C : Cbase ≤ C := by dsimp [C]; linarith [hCbase]
  have hsη' : tsupport η ⊆ {x : PParabolic.Space n | ∀ i, |x i| < 8} := by
    simpa [Wiener.dr64Cube] using hsη
  have hηone' : ∀ x ∈ closure {x : PParabolic.Space n | ∀ i, |x i| < 4}, η x=1 := by
    simpa [Wiener.dr64Cube] using hηone
  refine ⟨C,hC,?_⟩
  intro m hm L0 hL0 S hS
  refine ⟨η,θ,Lη,Lθ,hη,hcη,hsη',hη01,hηone',hηlip,hηderiv,
    hθ,hcθ,hsθ,hθ01,hθone,hθlip,hθderiv,?_⟩
  intro U hU hcontain w hw hnonneg
  rcases Wiener.dr64_raw_of_weak hw with ⟨G,hRaw⟩
  have hSpos : 0 < S := by rw [hS]; positivity
  have hVeq : volume K16 = ENNReal.ofReal V :=
    (ENNReal.ofReal_toReal hVfinite).symm
  have hK4open : IsOpen (Wiener.dr64Cube (n := n) 4) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.source_cube_open_compact (n := n)
      (by norm_num : (0:ℝ)<4)).1
  have hK4compact : IsCompact (closure (Wiener.dr64Cube (n := n) 4)) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.source_cube_open_compact (n := n)
      (by norm_num : (0:ℝ)<4)).2
  have hK4K8 : Wiener.dr64Cube (n := n) 4 ⊆ Wiener.dr64Cube (n := n) 8 := by
    intro x hx i
    have hi := hx i
    rw [abs_lt] at hi ⊢
    exact ⟨by linarith,by linarith⟩
  have hclK4 : closure (Wiener.dr64Cube (n := n) 4) ⊆ K16 :=
    (closure_mono hK4K8).trans Wiener.dr64_closure_cube8_subset_cube16
  have hrawExists : PParabolic.IsWeakSupersolutionWith p U w G := hRaw
  refine ⟨G,hrawExists,?_⟩
  intro j hj
  let kj : ℝ := L0/(2:ℝ)^j
  have hkj : 0 < kj := by dsimp [kj]; positivity
  have hkjp : 0 ≤ kj^p.val := Real.rpow_nonneg hkj.le _
  have hscale : kj^2 ≤ kj^p.val*S := by
    have hlevel := Wiener.dr64_level_scale p.val L0 hp hL0 j m hj
    rw [hS]
    simpa [kj, Real.rpow_natCast] using hlevel.2.2
  have hSsmall (N : ℕ) :
      S/8 < S-S/(8*((N:ℝ)+1)) ∧ S-S/(8*((N:ℝ)+1)) < S := by
    have hden : 1 ≤ (N:ℝ)+1 := by
      have hNnonneg : 0 ≤ (N:ℝ) := Nat.cast_nonneg N
      linarith
    have hdelta : 0 < S/(8*((N:ℝ)+1)) := by positivity
    have hdelta_le : S/(8*((N:ℝ)+1)) ≤ S/8 := by
      apply (div_le_div_iff₀ (by positivity : (0:ℝ)<8*((N:ℝ)+1))
        (by norm_num : (0:ℝ)<8)).2
      nlinarith [hSpos.le,hden]
    constructor
    · nlinarith [hSpos,hdelta_le]
    · linarith [hdelta]
  have hDR1N : ∀ N : ℕ,
      (∫⁻ z in {x : PParabolic.Space n | ∀ i, |x i| < 4} ×ˢ
          Ioo (S/8) (S-S/(8*((N:ℝ)+1))),
        ENNReal.ofReal (‖if w z < kj then -G z else 0‖^p.val) ∂volume ≤
        ENNReal.ofReal (Cbase*((kj)^p.val*S+(kj)^2))) ∧
      (∀ᵐ t ∂volume.restrict
        (Ioo (S/8) (S-S/(8*((N:ℝ)+1)))),
        PParabolic.FunctionSpaces.HasWeakGradientOn {x : PParabolic.Space n | ∀ i, |x i| < 4}
          (fun x => max (kj-w (x,t)) 0)
          (fun x i => if w (x,t)<kj then -G (x,t) i else 0)) := by
    intro N
    let a : ℝ := S/32
    let b : ℝ := S-S/(8*((N:ℝ)+1))
    have ha : 0 < a := by dsimp [a]; positivity
    have ha16 : a < S/16 := by dsimp [a]; linarith [hSpos]
    have hb : S/8 < b ∧ b < S := by simpa [b] using hSsmall N
    have hab : a < b := by dsimp [a]; linarith [hb.1,hSpos]
    have htimeSub : Ioo a b ⊆ Ioo (0:ℝ) S := by
      intro t ht
      exact ⟨lt_trans ha ht.1,lt_trans ht.2 hb.2⟩
    have hQ : {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i|<16} ×ˢ Ioo a b ⊆ U := by
      intro z hz
      exact hcontain ⟨by simpa [sub_zero] using hz.1,htimeSub hz.2⟩
    rcases Wiener.dr64_product_cutoff S hSpos η θ Lη Lθ hη hcη hsη hη01 hηone hηlip
      hθ hcθ hsθ hθ01 hθone hθlip with
      ⟨Z,hZeq,hZlip,hZ01,hZsupport,hZbottom,hZone,hsp,htime⟩
    have hZsupport16 (t : ℝ) (ht : t∈Icc a b) :
        tsupport (fun x : PParabolic.Space n => Z (x,t)) ⊆
          closure {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i|<16} := by
      intro x hx
      exact subset_closure
        (by simpa [K16,Wiener.dr64Cube,sub_zero] using
          Wiener.dr64_closure_cube8_subset_cube16 (hZsupport t hx))
    have hbottomA : ∀ x, Z (x,a)=0 := by
      have h := Wiener.dr64_product_cutoff_bottom hSpos ha16 hsθ hZeq
      simpa [a] using h
    have hApply := hDR1 n hn U hU w G hRaw (0:PParabolic.Space n) 16 a b kj
      (by norm_num) hab hQ Z (Lη+Lθ*‖S⁻¹‖₊) hZlip hZ01 hZsupport16 hbottomA
    have htimeClosed : Icc a b ⊆ Ioo (0:ℝ) S := by
      intro t ht
      exact ⟨lt_of_lt_of_le ha ht.1,lt_of_le_of_lt ht.2 hb.2⟩
    have hgradientA :
        ∀ᵐ t ∂volume.restrict (Ioo a b),
          PParabolic.FunctionSpaces.HasWeakGradientOn {x : PParabolic.Space n | ∀ i, |x i|<4}
            (fun x => max (kj-w (x,t)) 0)
            (fun x i => if w (x,t)<kj then -G (x,t) i else 0) := by
      apply hApply.1 {x : PParabolic.Space n | ∀ i, |x i|<4} hK4open hK4compact a b hab
      intro z hz
      exact hcontain ⟨by simpa [K16,Wiener.dr64Cube,sub_zero] using hclK4 hz.1,
        htimeClosed hz.2⟩
    have hnonnegK16 : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K16 0 S, 0≤w z := by
      simpa [K16,Wiener.dr64Cube] using hnonneg
    have hsmallNonneg :
        ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K16 a b, 0≤w z := by
      have heqSmall : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K16 a b =
          volume.restrict (K16 ×ˢ Ioo a b) := by
        rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict]
        rw [Measure.volume_eq_prod]
      have heqFull : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K16 0 S =
          volume.restrict (K16 ×ˢ Ioo (0:ℝ) S) := by
        rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict]
        rw [Measure.volume_eq_prod]
      rw [heqSmall]
      rw [heqFull] at hnonnegK16
      exact hnonnegK16.filter_mono (ae_mono
        (Measure.restrict_mono (Set.prod_mono (Subset.rfl) htimeSub) le_rfl))
    let F : PParabolic.Space n × ℝ → ℝ := fun z =>
      (max (kj-w z) 0)^p.val*Z z^(p.val-p.val)*
          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient Z z‖^p.val +
        (max (kj-w z) 0)^2*Z z^(p.val-1)*
          |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative Z z|
    have hA : 0 ≤ (n:ℝ)*(Lη:ℝ) := by positivity
    have htime' (z : PParabolic.Space n × ℝ) :
        |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative Z z| ≤ (Lθ:ℝ)/S := by
      calc
        _ ≤ (Lθ:ℝ)*‖S⁻¹‖₊ := htime z
        _ = (Lθ:ℝ)/S := by rw [Wiener.dr64_inv_norm_real hSpos]; ring
    have hFbound :
        ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K16 a b,
          0≤F z ∧ F z ≤ kj^p.val*((n:ℝ)*(Lη:ℝ))^p.val+kj^2*((Lθ:ℝ)/S) := by
      filter_upwards [hsmallNonneg] with z hwz
      constructor
      · dsimp [F]
        have hu0 : 0 ≤ max (kj-w z) 0 := le_max_right _ _
        have hZ0 : 0 ≤ Z z := (hZ01 z).1
        have hg0 : 0 ≤ ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient Z z‖ := norm_nonneg _
        exact add_nonneg
          (mul_nonneg
            (mul_nonneg (Real.rpow_nonneg hu0 _) (Real.rpow_nonneg hZ0 _))
            (Real.rpow_nonneg hg0 _))
          (mul_nonneg
            (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hZ0 _))
            (abs_nonneg _))
      · exact Wiener.dr64_energy_rhs_pointwise p hp hkj ((n:ℝ)*(Lη:ℝ))
          ((Lθ:ℝ)/S) Z w z (hZ01 z) (hsp z) (htime' z) hwz
    have hK16compact : IsCompact (closure K16) :=
      (PParabolic.Equation.Internal.LocalEnergy.Weak.source_cube_open_compact (n := n)
        (by norm_num : (0:ℝ)<16)).2
    have hK16bounded : Bornology.IsBounded K16 :=
      hK16compact.isBounded.subset subset_closure
    have hVfinite : volume K16 ≠ ∞ := hK16bounded.measure_lt_top.ne
    have hmuBound :
        PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K16 a b Set.univ ≤ ENNReal.ofReal (V*S) := by
      rw [Wiener.dr64_cylinderMeasure_univ]
      calc
        volume K16*ENNReal.ofReal (b-a) = ENNReal.ofReal (V*(b-a)) := by
          rw [(ENNReal.ofReal_toReal hVfinite).symm,← ENNReal.ofReal_mul hV]
        _ ≤ ENNReal.ofReal (V*S) := ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left (by linarith [ha,hb.2] : b-a≤S) hV)
    have hB0 : 0≤kj^p.val*((n:ℝ)*(Lη:ℝ))^p.val+kj^2*((Lθ:ℝ)/S) := by
      positivity
    have hM0 : 0≤V*S := mul_nonneg hV hSpos.le
    have hInt := Wiener.dr64_lintegral_majorant
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K16 a b) F
      (kj^p.val*((n:ℝ)*(Lη:ℝ))^p.val+kj^2*((Lθ:ℝ)/S)) (V*S)
      hB0 hM0 hmuBound hFbound
    have henergy := hApply.2
    have hGradBound :
        (∫⁻ z, ENNReal.ofReal (Z z^p.val*
          ‖if w z<kj then -G z else 0‖^p.val)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K16 a b) ≤
          ENNReal.ofReal (C0*((kj^p.val*((n:ℝ)*(Lη:ℝ))^p.val+
            kj^2*((Lθ:ℝ)/S))*(V*S))) := by
      have htotal :
          (essSup (fun t => ∫⁻ x in K16,
              ENNReal.ofReal (Z (x,t)^p.val*(max (kj-w (x,t)) 0)^2))
            (volume.restrict (Ioo a b))+
           ∫⁻ z, ENNReal.ofReal (Z z^p.val*
              ‖if w z<kj then -G z else 0‖^p.val)
              ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K16 a b) ≤
          ENNReal.ofReal C0*∫⁻ z, ENNReal.ofReal (F z)
              ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K16 a b := by
        simpa [F,kj,K16,Wiener.dr64Cube,sub_zero] using henergy
      have hgradle :
          (∫⁻ z, ENNReal.ofReal (Z z^p.val*
            ‖if w z<kj then -G z else 0‖^p.val)
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K16 a b) ≤
          (essSup (fun t => ∫⁻ x in K16,
              ENNReal.ofReal (Z (x,t)^p.val*(max (kj-w (x,t)) 0)^2))
            (volume.restrict (Ioo a b))+
           ∫⁻ z, ENNReal.ofReal (Z z^p.val*
              ‖if w z<kj then -G z else 0‖^p.val)
              ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K16 a b) := by
        have hs0 : 0 ≤ essSup (fun t => ∫⁻ x in K16,
            ENNReal.ofReal (Z (x,t)^p.val*(max (kj-w (x,t)) 0)^2))
              (volume.restrict (Ioo a b)) := bot_le
        calc
          _ = 0 + (∫⁻ z, ENNReal.ofReal (Z z^p.val*
              ‖if w z<kj then -G z else 0‖^p.val)
                ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K16 a b) := by simp
          _ ≤ _ := by
            calc
              0 + (∫⁻ z, ENNReal.ofReal (Z z^p.val*
                  ‖if w z<kj then -G z else 0‖^p.val)
                    ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K16 a b) ≤
                  (∫⁻ z, ENNReal.ofReal (Z z^p.val*
                    ‖if w z<kj then -G z else 0‖^p.val)
                      ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K16 a b)+
                  essSup (fun t => ∫⁻ x in K16,
                    ENNReal.ofReal (Z (x,t)^p.val*(max (kj-w (x,t)) 0)^2))
                      (volume.restrict (Ioo a b)) := by
                rw [zero_add]
                exact le_add_of_nonneg_right hs0
              _ = _ := add_comm _ _
      calc
        _ ≤ _ := hgradle.trans htotal
        _ ≤ ENNReal.ofReal C0*
            ENNReal.ofReal ((kj^p.val*((n:ℝ)*(Lη:ℝ))^p.val+
              kj^2*((Lθ:ℝ)/S))*(V*S)) :=
          (by
            simpa only [mul_comm] using
              (mul_le_mul_left hInt (ENNReal.ofReal C0)))
        _ = _ := by rw [← ENNReal.ofReal_mul hC0.le]
    let E : Set (PParabolic.Space n × ℝ) :=
      Wiener.dr64Cube (n := n) 4 ×ˢ Ioo (S/8) b
    let Fset : Set (PParabolic.Space n × ℝ) := K16 ×ˢ Ioo a b
    let g : PParabolic.Space n × ℝ → ℝ≥0∞ := fun z =>
      ENNReal.ofReal (Z z^p.val*‖if w z<kj then -G z else 0‖^p.val)
    have hEsub : E ⊆ Fset := by
      intro z hz
      refine ⟨?_,⟨by dsimp [a]; linarith [hSpos,hz.2.1],hz.2.2⟩⟩
      intro i
      have hi := hz.1 i
      rw [abs_lt] at hi ⊢
      exact ⟨by linarith,by linarith⟩
    have hEmeas : MeasurableSet E :=
      (PParabolic.Equation.Internal.LocalEnergy.Weak.source_cube_open_compact (n := n)
        (by norm_num : (0:ℝ)<4)).1.measurableSet.prod measurableSet_Ioo
    have hZoneE : ∀ᵐ z ∂volume.restrict E,
        ENNReal.ofReal (‖if w z<kj then -G z else 0‖^p.val)=g z := by
      filter_upwards [ae_restrict_mem hEmeas] with z hz
      have hZ1 := hZone z.1 (subset_closure hz.1)
        z.2 ⟨le_of_lt hz.2.1,le_of_lt (lt_trans hz.2.2 hb.2)⟩
      dsimp [g]
      simp [hZ1]
    have htarget :
        (∫⁻ z in E, ENNReal.ofReal (‖if w z<kj then -G z else 0‖^p.val)
            ∂volume) ≤ ∫⁻ z in Fset, g z ∂volume := by
      calc
        _ = ∫⁻ z in E, g z ∂volume := lintegral_congr_ae hZoneE
        _ ≤ ∫⁻ z in Fset, g z ∂volume := lintegral_mono_set hEsub
    have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K16 a b=
        volume.restrict Fset := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict]
      rw [Measure.volume_eq_prod]
    have htargetEq :
        (∫⁻ z in Fset, g z ∂volume) =
          ∫⁻ z, ENNReal.ofReal (Z z^p.val*
            ‖if w z<kj then -G z else 0‖^p.val)
              ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K16 a b := by
      rw [hmeasure]
    have hterminalN :
        (∫⁻ z in E, ENNReal.ofReal (‖if w z<kj then -G z else 0‖^p.val)
            ∂volume) ≤ ENNReal.ofReal (C0*((kj^p.val*((n:ℝ)*(Lη:ℝ))^p.val+
              kj^2*((Lθ:ℝ)/S))*(V*S))) :=
      htarget.trans (htargetEq ▸ hGradBound)
    have hcoeff :
        C0*((kj^p.val*((n:ℝ)*(Lη:ℝ))^p.val+kj^2*((Lθ:ℝ)/S))*(V*S)) ≤
          Cbase*((kj^p.val*S+kj^2)) := by
      have hX : 0≤kj^p.val*S := mul_nonneg hkjp hSpos.le
      have hY : 0≤kj^2 := sq_nonneg _
      have hA' : 0≤((n:ℝ)*(Lη:ℝ))^p.val := by positivity
      have hLθ' : 0≤(Lθ:ℝ) := by positivity
      have hin :
          V*(kj^p.val*S*((n:ℝ)*(Lη:ℝ))^p.val+kj^2*(Lθ:ℝ)) ≤
            (V+1)*(A^p.val+(Lθ:ℝ)+1)*(kj^p.val*S+kj^2) := by
        have hstep1 := mul_le_mul_of_nonneg_right
          (show V≤V+1 by linarith) (add_nonneg
            (mul_nonneg hX hA') (mul_nonneg hY hLθ'))
        have hstep2 : kj^p.val*S*((n:ℝ)*(Lη:ℝ))^p.val+kj^2*(Lθ:ℝ) ≤
            (A^p.val+(Lθ:ℝ)+1)*(kj^p.val*S+kj^2) := by
          dsimp [A]
          nlinarith [mul_nonneg hX hLθ',mul_nonneg hY hA',
            mul_nonneg hX (add_nonneg hA' hLθ')]
        calc
          _ ≤ (V+1)*(kj^p.val*S*((n:ℝ)*(Lη:ℝ))^p.val+kj^2*(Lθ:ℝ)) := hstep1
          _ ≤ (V+1)*((A^p.val+(Lθ:ℝ)+1)*(kj^p.val*S+kj^2)) :=
            mul_le_mul_of_nonneg_left hstep2 (by linarith)
          _ = _ := by ring
      have halg :
          (kj^p.val*((n:ℝ)*(Lη:ℝ))^p.val+kj^2*((Lθ:ℝ)/S))*(V*S) =
            V*(kj^p.val*S*((n:ℝ)*(Lη:ℝ))^p.val+kj^2*(Lθ:ℝ)) := by
        field_simp [ne_of_gt hSpos]
      rw [halg]
      calc
        C0*(V*(kj^p.val*S*((n:ℝ)*(Lη:ℝ))^p.val+kj^2*(Lθ:ℝ))) ≤
            C0*((V+1)*(A^p.val+(Lθ:ℝ)+1)*(kj^p.val*S+kj^2)) :=
          mul_le_mul_of_nonneg_left hin hC0.le
        _ = Cbase*(kj^p.val*S+kj^2) := by dsimp [Cbase]; ring
    have hboundCoarseBase := hterminalN.trans (ENNReal.ofReal_le_ofReal hcoeff)
    have hgradN :
        ∀ᵐ t ∂volume.restrict (Ioo (S/8) b),
          PParabolic.FunctionSpaces.HasWeakGradientOn {x : PParabolic.Space n | ∀ i, |x i|<4}
            (fun x => max (kj-w (x,t)) 0)
            (fun x i => if w (x,t)<kj then -G (x,t) i else 0) := by
      exact hgradientA.filter_mono (ae_mono
        (Measure.restrict_mono (by
          intro t ht
          exact ⟨by linarith [ht.1,ha],ht.2⟩) le_rfl))
    have hErewrite : E =
        Wiener.dr64Cube (n := n) 4 ×ˢ Ioo (S/8) (S-S/(8*((N:ℝ)+1))) := by
      ext z
      simp [E,b]
    refine ⟨?_,?_⟩
    · simpa [Wiener.dr64Cube,hErewrite] using hboundCoarseBase
    · simpa [kj] using hgradN
  have hcover := Wiener.dr64TimeWindow_cover hSpos
  have hGradBand :
      ∀ᵐ t ∂volume.restrict (Ioo (S/8) S),
        PParabolic.FunctionSpaces.HasWeakGradientOn {x : PParabolic.Space n | ∀ i, |x i|<4}
          (fun x => max (kj-w (x,t)) 0)
          (fun x i => if w (x,t)<kj then -G (x,t) i else 0) := by
    have hallN : ∀ N : ℕ,
        ∀ᵐ t ∂volume.restrict (Wiener.dr64TimeWindow S N),
          PParabolic.FunctionSpaces.HasWeakGradientOn {x : PParabolic.Space n | ∀ i, |x i|<4}
            (fun x => max (kj-w (x,t)) 0)
            (fun x i => if w (x,t)<kj then -G (x,t) i else 0) := by
      intro N
      have hwindow : Wiener.dr64TimeWindow S N ⊆
          Ioo (S/8) (S-S/(8*((N:ℝ)+1))) := by
        intro t ht
        dsimp [Wiener.dr64TimeWindow] at ht
        have hdelta : 0 < S/(8*((N:ℝ)+1)) := by positivity
        exact ⟨by linarith [ht.1,hdelta],ht.2⟩
      exact (hDR1N N).2.filter_mono
        (ae_mono (Measure.restrict_mono hwindow le_rfl))
    rw [← hcover]
    exact (ae_restrict_iUnion_iff (Wiener.dr64TimeWindow S) _).2 hallN
  have hterminal := Wiener.dr64_terminal_integral_limit hSpos
    (fun z => ENNReal.ofReal (‖if w z<kj then -G z else 0‖^p.val))
    (ENNReal.ofReal (Cbase*(kj^p.val*S+kj^2))) (fun N => (hDR1N N).1)
  have hscaleFinal : kj^2≤kj^p.val*S := hscale
  have hboundBoth :
      (∫⁻ z in {x : PParabolic.Space n | ∀ i, |x i|<4} ×ˢ Ioo (S/8) S,
        ENNReal.ofReal (‖if w z<kj then -G z else 0‖^p.val) ∂volume ≤
        ENNReal.ofReal (C*(kj^p.val*S+kj^2))) ∧
      (∫⁻ z in {x : PParabolic.Space n | ∀ i, |x i|<4} ×ˢ Ioo (S/8) S,
        ENNReal.ofReal (‖if w z<kj then -G z else 0‖^p.val) ∂volume ≤
        ENNReal.ofReal (C*kj^p.val*S)) := by
    constructor
    · exact hterminal.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hCbase_le_C
          (add_nonneg (mul_nonneg hkjp hSpos.le) (sq_nonneg _))))
    · have hsum : kj^p.val*S+kj^2 ≤ 2*(kj^p.val*S) := by
        nlinarith [hscaleFinal]
      have hfin : Cbase*(kj^p.val*S+kj^2) ≤ C*kj^p.val*S := by
        calc
          _ ≤ Cbase*(2*(kj^p.val*S)) := mul_le_mul_of_nonneg_left hsum hCbase.le
          _ = C*kj^p.val*S := by dsimp [C]; ring
      exact hterminal.trans (ENNReal.ofReal_le_ofReal hfin)
  refine ⟨hGradBand,?_⟩
  simpa [kj] using hboundBoth

/-- The fixed-gradient zero-set Poincaré and truncation estimate in the band
argument. -/
private theorem dr64_step1_claim2_for_raw {n : ℕ} (hn : 1 ≤ n) {p : PParabolic.Exponent}
    (_hp : 2 < p.val) (m : ℕ) (L0 β S : ℝ)
    (hL0 : 0 < L0) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hS : S = 8*(L0/(2:ℝ)^m)^(2-p.val))
    (U : Set (PParabolic.Space n × ℝ))
    (hcontain : {x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioo (0:ℝ) S ⊆ U)
    (w : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hRaw : PParabolic.IsWeakSupersolutionWith p U w G)
    (hfrac : ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) S),
      β*(volume {x : PParabolic.Space n | ∀ i, |x i| < 4}).toReal ≤
        (volume {x | (∀ i, |x i| < 4) ∧ L0 < w (x,t)}).toReal) :
    ∀ᵐ t ∂volume.restrict (Ioo (S/8) S), ∀ j < m,
        ((L0/(2:ℝ)^j)/2 *
          (volume {x : PParabolic.Space n | (∀ i, |x i| < 4) ∧ w (x,t) ≤ (L0/(2:ℝ)^j)/2}).toReal ≤
          8*(1+β⁻¹) * ∑ i : Fin n,
            ∫ x in {x : PParabolic.Space n | ∀ i, |x i| < 4},
              |if (L0/(2:ℝ)^j)/2 < w (x,t) ∧ w (x,t) < L0/(2:ℝ)^j then
                -G (x,t) i else 0|) := by
  have hSpos : 0 < S := by rw [hS]; positivity
  let B : Set (PParabolic.Space n) := dr64Cube 4
  have hBopen : IsOpen B :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.source_cube_open_compact (n := n)
      (by norm_num : (0:ℝ)<4)).1
  have hBcompact : IsCompact (closure B) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.source_cube_open_compact (n := n)
      (by norm_num : (0:ℝ)<4)).2
  let C : Set (PParabolic.Space n) := ⋂ i : Fin n,
    (fun x : PParabolic.Space n => x i) ⁻¹' Icc (-5:ℝ) 5
  have hCclosed : IsClosed C :=
    isClosed_iInter fun i => isClosed_Icc.preimage (continuous_apply i)
  have hBsub : B ⊆ C := by
    intro x hx
    dsimp only [C]
    rw [mem_iInter]
    intro i
    change x i ∈ Icc (-5:ℝ) 5
    have hi := hx i
    rw [abs_lt] at hi
    exact ⟨by linarith, by linarith⟩
  have hclosureC : closure B ⊆ C := closure_minimal hBsub hCclosed
  have hspace : closure B ⊆ dr64Cube 16 := by
    intro x hx i
    have hi := (mem_iInter.mp (hclosureC hx)) i
    change x i ∈ Icc (-5:ℝ) 5 at hi
    rcases hi with ⟨hil, hih⟩
    change |x i| < 16
    rw [abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hN : ∀ N : ℕ, ∀ j < m,
      ∀ᵐ t ∂volume.restrict (dr64TimeWindow S N),
        ((L0/(2:ℝ)^j)/2 *
          (volume {x | x ∈ B ∧ w (x,t) ≤ (L0/(2:ℝ)^j)/2}).toReal ≤
          8*(1+β⁻¹) * ∑ i : Fin n,
            ∫ x in B,
              |if (L0/(2:ℝ)^j)/2 < w (x,t) ∧ w (x,t) < L0/(2:ℝ)^j then
                -G (x,t) i else 0|) := by
    intro N j hj
    let a : ℝ := S/8 + S/(8*((N:ℝ)+1))
    let b : ℝ := S - S/(8*((N:ℝ)+1))
    have hbounds := dr64TimeWindow_bounds hSpos N
    have ha : 0 < a := by simpa [a] using hbounds.1
    have hab : a < b := by simpa [a,b] using hbounds.2.1
    have hb : b < S := by simpa [b] using hbounds.2.2
    have htime : Icc a b ⊆ Ioo (0:ℝ) S := by
      intro t ht
      exact ⟨lt_of_lt_of_le ha ht.1, lt_of_le_of_lt ht.2 hb⟩
    have hQ : closure B ×ˢ Icc a b ⊆ U := by
      intro z hz
      exact hcontain ⟨hspace hz.1, htime hz.2⟩
    have hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p B a b w G := by
      exact hRaw.1.2.2 B hBopen hBcompact a b hab hQ
    have hfracab : ∀ᵐ t ∂volume.restrict (Ioo a b),
        β*(volume B).toReal ≤
          (volume {x | x ∈ B ∧ L0 < w (x,t)}).toReal := by
      have hsub : Ioo a b ⊆ Ioo (0:ℝ) S := by
        intro t ht
        exact ⟨lt_trans ha ht.1, lt_trans ht.2 hb⟩
      filter_upwards [hfrac.filter_mono
        (ae_mono (Measure.restrict_mono hsub le_rfl))] with t ht
      simpa [B, dr64Cube] using ht
    let kj : ℝ := L0/(2:ℝ)^j
    have hkj : 0 < kj := by dsimp [kj]; positivity
    have hkjL0 : kj ≤ L0 := by
      dsimp [kj]
      have hpow : (1:ℝ) ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
      exact div_le_self hL0.le hpow
    have hslice := dr64_fixed_slice_poincare hn hE L0 β kj hβ hβ1 hkj hkjL0 hfracab
    filter_upwards [hslice] with t ht
    simpa only [B, kj, dr64Cube,
      show 2*4*(1+β⁻¹)=8*(1+β⁻¹) by ring] using ht.2.2.2
  have hcover := dr64TimeWindow_cover hSpos
  have hallN : ∀ N : ℕ,
      ∀ᵐ t ∂volume.restrict (dr64TimeWindow S N),
        ∀ j < m,
          ((L0/(2:ℝ)^j)/2 *
            (volume {x | x ∈ B ∧ w (x,t) ≤ (L0/(2:ℝ)^j)/2}).toReal ≤
            8*(1+β⁻¹) * ∑ i : Fin n,
              ∫ x in B,
                |if (L0/(2:ℝ)^j)/2 < w (x,t) ∧ w (x,t) < L0/(2:ℝ)^j then
                  -G (x,t) i else 0|) := by
    intro N
    apply (ae_all_iff).2
    intro j
    by_cases hj : j < m
    · filter_upwards [hN N j hj] with t ht
      intro _
      exact ht
    · filter_upwards with t
      intro hj'
      exact False.elim (hj hj')
  have htime : ∀ᵐ t ∂volume.restrict (Ioo (S/8) S),
      ∀ j < m,
        ((L0/(2:ℝ)^j)/2 *
          (volume {x | x ∈ B ∧ w (x,t) ≤ (L0/(2:ℝ)^j)/2}).toReal ≤
          8*(1+β⁻¹) * ∑ i : Fin n,
            ∫ x in B,
              |if (L0/(2:ℝ)^j)/2 < w (x,t) ∧ w (x,t) < L0/(2:ℝ)^j then
                -G (x,t) i else 0|) := by
    rw [← hcover]
    exact (ae_restrict_iUnion_iff (dr64TimeWindow S) _).2 hallN
  simpa [B, dr64Cube] using htime

/-- The zero-set Poincaré and truncation estimate in the band argument. -/
private theorem dr64_step1_claim2 {n : ℕ} (hn : 1 ≤ n) {p : PParabolic.Exponent}
    (hp : 2 < p.val) (m : ℕ) (L0 β S : ℝ)
    (hL0 : 0 < L0) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hS : S = 8*(L0/(2:ℝ)^m)^(2-p.val))
    (U : Set (PParabolic.Space n × ℝ))
    (hcontain : {x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioo (0:ℝ) S ⊆ U)
    (w : PParabolic.Space n × ℝ → ℝ)
    (hw : PParabolic.IsWeakSupersolution p U w)
    (hfrac : ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) S),
      β*(volume {x : PParabolic.Space n | ∀ i, |x i| < 4}).toReal ≤
        (volume {x | (∀ i, |x i| < 4) ∧ L0 < w (x,t)}).toReal) :
    ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.IsWeakSupersolutionWith p U w G ∧
      ∀ᵐ t ∂volume.restrict (Ioo (S/8) S), ∀ j < m,
        ((L0/(2:ℝ)^j)/2 *
          (volume {x : PParabolic.Space n | (∀ i, |x i| < 4) ∧ w (x,t) ≤ (L0/(2:ℝ)^j)/2}).toReal ≤
          8*(1+β⁻¹) * ∑ i : Fin n,
            ∫ x in {x : PParabolic.Space n | ∀ i, |x i| < 4},
              |if (L0/(2:ℝ)^j)/2 < w (x,t) ∧ w (x,t) < L0/(2:ℝ)^j then
                -G (x,t) i else 0|) := by
  rcases dr64_raw_of_weak hw with ⟨G, hRaw⟩
  exact ⟨G, hRaw, dr64_step1_claim2_for_raw hn hp m L0 β S hL0 hβ hβ1
    hS U hcontain w G hRaw hfrac⟩

private theorem dr64_step1_claim3a_integrate_slices
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    (f g : α × β → ℝ)
    (hf : Integrable f (μ.prod ν)) (hg : Integrable g (μ.prod ν))
    (hfg : ∀ᵐ t ∂ν, (∫ x, f (x,t) ∂μ) ≤ ∫ x, g (x,t) ∂μ) :
    (∫ z, f z ∂(μ.prod ν)) ≤ ∫ z, g z ∂(μ.prod ν) := by
  have hfi : Integrable (fun t => ∫ x, f (x,t) ∂μ) ν := hf.integral_prod_right
  have hgi : Integrable (fun t => ∫ x, g (x,t) ∂μ) ν := hg.integral_prod_right
  calc
    (∫ z, f z ∂(μ.prod ν)) = ∫ t, ∫ x, f (x,t) ∂μ ∂ν :=
      integral_prod_symm _ hf
    _ ≤ ∫ t, ∫ x, g (x,t) ∂μ ∂ν := integral_mono_ae hfi hgi hfg
    _ = ∫ z, g z ∂(μ.prod ν) := (integral_prod_symm _ hg).symm

end Wiener


namespace Wiener

/-- Intrinsic time scaling preserves the raw supersolution properties with
the same gradient in the original and normalized coordinates. -/
private theorem dr64_step1_claim4_scale_supersolution {n : ℕ} (p : PParabolic.Exponent)
    (k : ℝ) (hk : 0 < k) (U : Set (PParabolic.Space n × ℝ))
    (w : PParabolic.Space n × ℝ → ℝ)
    (hw : PParabolic.IsWeakSupersolution p U w) :
    let τ := k ^ (2-p.val)
    let F := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) 0 1 τ
    let z := PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue 0 0 1 τ k w
    ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.IsWeakSupersolutionWith p U w G ∧
      PParabolic.IsWeakSupersolutionWith p (F ⁻¹' U) z
        (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient 0 0 1 τ k G) ∧
      PParabolic.IsWeakSupersolution p (F ⁻¹' U) z := by
  let τ : ℝ := k ^ (2-p.val)
  let F : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ :=
    PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) 0 1 τ
  let z : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue 0 0 1 τ k w
  have hτ : 0 < τ := Real.rpow_pos_of_pos hk _
  have hscale : τ * k ^ (p.val-2) / (1:ℝ)^p.val = 1 := by
    have he : k ^ (2-p.val) * k ^ (p.val-2) = 1 := by
      rw [← Real.rpow_add hk]
      have hz : 2-p.val+(p.val-2)=0 := by ring
      rw [hz, Real.rpow_zero]
    dsimp [τ]
    rw [he]
    simp
  obtain ⟨G,hraw⟩ := dr64_raw_of_weak hw
  have hscaled : PParabolic.IsWeakSupersolutionWith p (F ⁻¹' U) z
      (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient 0 0 1 τ k G) := by
    let ψscale := PParabolic.Regularity.Internal.LocalEnergy.Weak.affine_raw_and_coherent_energy
      p U w G hraw.1 (0 : PParabolic.Space n) k 1 τ 0 hk (by norm_num) hτ
    have hpos : ∀ φ : PParabolic.Analysis.smoothTestSubmodule (F ⁻¹' U),
        (∀ y, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) y) →
        0 ≤ ∫ y in F ⁻¹' U,
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p z
            (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient 0 0 1 τ k G) φ y := by
      intro φ hφ
      let ψ : PParabolic.Analysis.smoothTestSubmodule U :=
        ⟨PParabolic.Equation.LocalEnergy.Scaling.pushedTest 0 0 1 τ φ,
          PParabolic.Regularity.Internal.LocalEnergy.Weak.translated_pushedTest_open_mem
            U (0 : PParabolic.Space n) 1 τ 0 (by norm_num) hτ φ⟩
      have hidentity := PParabolic.Regularity.Internal.LocalEnergy.Weak.integral_translated_affine_open_residual
        p U w G (0 : PParabolic.Space n) k 1 τ 0 hk (by norm_num) hτ hscale φ
      change 0 ≤ ∫ y in F ⁻¹' U,
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p z
          (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient 0 0 1 τ k G) φ y
      rw [hidentity]
      have hψpos : ∀ y, 0 ≤ (ψ : PParabolic.Space n × ℝ → ℝ) y := by
        intro y
        dsimp [ψ, PParabolic.Equation.LocalEnergy.Scaling.pushedTest]
        exact hφ ((1:ℝ)⁻¹ • (y.1 - (0 : PParabolic.Space n)), (y.2 - 0) / τ)
      exact mul_nonneg (inv_pos.mpr (mul_pos hk (pow_pos (by norm_num : (0:ℝ)<1) n))).le
        (hraw.2 ψ hψpos)
    exact ⟨ψscale.1, hpos⟩
  have hweak := PParabolic.IsWeakSupersolutionWith.Internal.toOpenSupersolution hscaled
  exact ⟨G,hraw,hscaled,hweak⟩

end Wiener


namespace Wiener

/-- Change of variables for the normalized low set on the source cylinder.
The same physical function `w` and the intrinsic time map are used in both
sets; the factor is the exact source factor `S = 8*k^(2-p)`. -/
private theorem dr64_step1_claim4_lowset_transport {n : ℕ} (p : PParabolic.Exponent)
    (k S C : ℝ) (m : ℕ) (w : PParabolic.Space n × ℝ → ℝ)
    (hk : 0 < k)
    (hS : S = 8*k^(2-p.val))
    (hbound : volume {z : PParabolic.Space n × ℝ |
        z ∈ PParabolic.spaceTimeCylinder (Metric.ball (0 : PParabolic.Space n) 4) (S/8) S ∧
          w z ≤ k} ≤ ENNReal.ofReal (C*S*(m:ℝ)^(-((p.val-1)/p.val)))) :
    let τ := k^(2-p.val)
    let z := PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue 0 0 1 τ k w
    volume {y : PParabolic.Space n × ℝ |
        y ∈ PParabolic.spaceTimeCylinder (Metric.ball (0 : PParabolic.Space n) 4) 1 8 ∧
          z y ≤ 1} ≤ ENNReal.ofReal (8*C*(m:ℝ)^(-((p.val-1)/p.val))) := by
  let τ : ℝ := k^(2-p.val)
  let F : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ :=
    PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) 0 1 τ
  let z : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue 0 0 1 τ k w
  let Q' : Set (PParabolic.Space n × ℝ) :=
    PParabolic.spaceTimeCylinder (Metric.ball (0 : PParabolic.Space n) 4) 1 8
  let Q : Set (PParabolic.Space n × ℝ) :=
    PParabolic.spaceTimeCylinder (Metric.ball (0 : PParabolic.Space n) 4) (S/8) S
  let B : Set (PParabolic.Space n × ℝ) := {y | y ∈ Q' ∧ z y ≤ 1}
  let A : Set (PParabolic.Space n × ℝ) := {y | y ∈ Q ∧ w y ≤ k}
  have hτ : 0 < τ := Real.rpow_pos_of_pos hk _
  have hτeq : S = 8*τ := by simpa [τ] using hS
  have hgeom : F '' Q' = Q := by
    have hh := PParabolic.Regularity.Internal.LocalEnergy.Weak.affine_cylinder_image
      (0 : PParabolic.Space n) 0 1 τ (by norm_num) hτ (Metric.ball (0 : PParabolic.Space n) 4) 1 8
    have hsp : PParabolic.Equation.LocalEnergy.Scaling.affineSpace (0 : PParabolic.Space n) 1 ''
        Metric.ball (0 : PParabolic.Space n) 4 = Metric.ball (0 : PParabolic.Space n) 4 := by
      ext x
      simp [PParabolic.Equation.LocalEnergy.Scaling.affineSpace]
    rw [hsp] at hh
    change PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) 0 1 τ ''
      (Metric.ball (0 : PParabolic.Space n) 4 ×ˢ Ioo 1 8) =
      Metric.ball (0 : PParabolic.Space n) 4 ×ˢ Ioo (S/8) S
    rw [hτeq]
    have hlow : (8*τ)/8=τ := by field_simp
    rw [hlow]
    simpa [F,Q',PParabolic.spaceTimeCylinder,PParabolic.Equation.LocalEnergy.Scaling.affineTime,
      mul_comm] using hh
  let e := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph
    (0 : PParabolic.Space n) 0 (by norm_num : (0:ℝ)<1) hτ
  have hpre : F ⁻¹' Q = Q' := by
    rw [← hgeom]
    exact e.injective.preimage_image Q'
  have hset : F '' B = A := by
    have hB : B = F ⁻¹' A := by
      ext y
      constructor
      · intro hy
        change y ∈ Q' ∧ z y ≤ 1 at hy
        change F y ∈ A
        change F y ∈ Q ∧ w (F y) ≤ k
        constructor
        · change y ∈ F ⁻¹' Q
          rw [hpre]
          exact hy.1
        · have hv : k⁻¹ * w (F y) ≤ 1 := by
            dsimp [z,PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue,F] at hy
            simpa [F,PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime,PParabolic.Equation.LocalEnergy.Scaling.affineSpace,
              PParabolic.Equation.LocalEnergy.Scaling.affineTime] using hy.2
          simpa using (inv_mul_le_iff₀ hk).mp hv
      · intro hy
        change F y ∈ A at hy
        change F y ∈ Q ∧ w (F y) ≤ k at hy
        change y ∈ Q' ∧ z y ≤ 1
        constructor
        · rw [← hpre]
          exact hy.1
        · dsimp [z,PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue,F]
          apply (inv_mul_le_iff₀ hk).2
          simpa [F,PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime,PParabolic.Equation.LocalEnergy.Scaling.affineSpace,
            PParabolic.Equation.LocalEnergy.Scaling.affineTime] using hy.2
    rw [hB]
    exact e.image_preimage A
  have hvol := PParabolic.Regularity.Internal.LocalEnergy.Weak.affineSpaceTime_volume_image
    (0 : PParabolic.Space n) 0 1 τ (by norm_num) hτ B
  have hvol' : volume A = ENNReal.ofReal τ * volume B := by
    rw [hset] at hvol
    simpa [F,one_pow,mul_one] using hvol
  have hfac : ENNReal.ofReal τ⁻¹ * ENNReal.ofReal τ = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ τ⁻¹), inv_mul_cancel₀ hτ.ne',
      ENNReal.ofReal_one]
  have hBbound : volume B ≤ ENNReal.ofReal (τ⁻¹ * (C*S*(m:ℝ)^(-((p.val-1)/p.val)))) := by
    have hbound' : volume A ≤ ENNReal.ofReal (C*S*(m:ℝ)^(-((p.val-1)/p.val))) := hbound
    have hmul := mul_le_mul_of_nonneg_left hbound'
      (by positivity : 0 ≤ ENNReal.ofReal (τ⁻¹))
    rw [hvol'] at hmul
    rw [← mul_assoc, hfac, one_mul] at hmul
    calc
      volume B ≤ ENNReal.ofReal (τ⁻¹) *
          ENNReal.ofReal (C*S*(m:ℝ)^(-((p.val-1)/p.val))) := hmul
      _ = ENNReal.ofReal (τ⁻¹ * (C*S*(m:ℝ)^(-((p.val-1)/p.val)))) := by
        rw [← ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ τ⁻¹)]
  have htarget : τ⁻¹ * (C*S*(m:ℝ)^(-((p.val-1)/p.val))) =
      8*C*(m:ℝ)^(-((p.val-1)/p.val)) := by
    rw [hτeq]
    field_simp [ne_of_gt hτ]
  change volume B ≤ ENNReal.ofReal (8*C*(m:ℝ)^(-((p.val-1)/p.val)))
  rw [← htarget]
  exact hBbound

/-- Nonnegativity on the normalized source cylinder is the affine pullback
of the original a.e. nonnegativity, with the original `w` fixed. -/
private theorem dr64_step1_claim4_floor_transport {n : ℕ} (p : PParabolic.Exponent)
    (k S : ℝ) (hk : 0 < k) (hS : S = 8*k^(2-p.val))
    (w : PParabolic.Space n × ℝ → ℝ)
    (hnon : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
      {x : PParabolic.Space n | ∀ i, |x i| < 16} 0 S, 0 ≤ w y) :
    let τ := k^(2-p.val)
    let z := PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue 0 0 1 τ k w
    ∀ᵐ y ∂volume.restrict
      ({x : PParabolic.Space n | ∀ i, |x i| < 4} ×ˢ Ioo (1:ℝ) 8), 0 ≤ z y := by
  dsimp only
  let τ : ℝ := k^(2-p.val)
  let F : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ :=
    PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime 0 0 1 τ
  let D16 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 16}
  let I : Set ℝ := Ioo (0:ℝ) S
  let B : Set (PParabolic.Space n × ℝ) := {x : PParabolic.Space n | ∀ i, |x i| < 4} ×ˢ Ioo (1:ℝ) 8
  have hτ : 0 < τ := Real.rpow_pos_of_pos hk _
  have hnon' : ∀ᵐ y ∂volume.restrict (D16 ×ˢ I), 0 ≤ w y := by
    simpa [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,D16,I,
      Measure.prod_restrict,← Measure.volume_eq_prod] using hnon
  have hpre := (PParabolic.Regularity.Internal.LocalEnergy.Weak.affine_ae_cylinder (0:PParabolic.Space n) 0 1 τ
      (by norm_num) hτ D16 I (fun y => 0 ≤ w y)).mpr hnon'
  have hBpre : B ⊆
      ((PParabolic.Equation.LocalEnergy.Scaling.affineSpace 0 1) ⁻¹' D16) ×ˢ
        ((PParabolic.Equation.LocalEnergy.Scaling.affineTime 0 τ) ⁻¹' I) := by
    intro y hy
    refine ⟨?_,?_
      ⟩
    · change PParabolic.Equation.LocalEnergy.Scaling.affineSpace 0 1 y.1 ∈ D16
      change ∀ i, |(0 + (1:ℝ) • y.1) i| < 16
      simpa [PParabolic.Equation.LocalEnergy.Scaling.affineSpace] using
        (show ∀ i, |y.1 i| < 16 from fun i => (hy.1 i).trans (by norm_num))
    · change PParabolic.Equation.LocalEnergy.Scaling.affineTime 0 τ y.2 ∈ I
      change 0 < 0 + τ*y.2 ∧ 0 + τ*y.2 < S
      simp only [zero_add]
      rcases hy.2 with ⟨hy1,hy8⟩
      constructor
      · exact mul_pos hτ (by linarith)
      · rw [hS]
        nlinarith [mul_lt_mul_of_pos_left hy8 hτ]
  have hfloor : ∀ᵐ y ∂volume.restrict B, 0 ≤ w (F y) :=
    ae_mono (Measure.restrict_mono hBpre le_rfl) hpre
  change ∀ᵐ y ∂volume.restrict B,
    0 ≤ PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue 0 0 1 τ k w y
  filter_upwards [hfloor] with y hy
  dsimp [PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue,F,
    PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime,PParabolic.Equation.LocalEnergy.Scaling.affineSpace,
    PParabolic.Equation.LocalEnergy.Scaling.affineTime]
  exact mul_nonneg (inv_pos.mpr hk).le hy

/-- Intrinsic scaling of the source supersolution transports nonnegativity and
the global low-set bound to the normalized cylinder while retaining its raw
gradient. -/
private theorem dr64_step1_claim4_source_composition {n : ℕ} (p : PParabolic.Exponent)
    (k S C : ℝ) (m : ℕ) (hk : 0 < k)
    (hS : S = 8*k^(2-p.val)) (w : PParabolic.Space n × ℝ → ℝ)
    (U : Set (PParabolic.Space n × ℝ))
    (hw : PParabolic.IsWeakSupersolution p U w)
    (hnon : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
      {x : PParabolic.Space n | ∀ i, |x i| < 16} 0 S, 0 ≤ w y)
    (hbound : volume {y : PParabolic.Space n × ℝ |
        y ∈ PParabolic.spaceTimeCylinder (Metric.ball (0:PParabolic.Space n) 4) (S/8) S ∧
          w y ≤ k} ≤ ENNReal.ofReal (C*S*(m:ℝ)^(-((p.val-1)/p.val)))) :
    let τ := k^(2-p.val)
    let F := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0:PParabolic.Space n) 0 1 τ
    let z := PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue 0 0 1 τ k w
    ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.IsWeakSupersolutionWith p U w G ∧
      PParabolic.IsWeakSupersolutionWith p (F ⁻¹' U) z
        (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient 0 0 1 τ k G) ∧
      PParabolic.IsWeakSupersolution p (F ⁻¹' U) z ∧
      (∀ᵐ y ∂volume.restrict
        ({x : PParabolic.Space n | ∀ i, |x i| < 4} ×ˢ Ioo (1:ℝ) 8), 0 ≤ z y) ∧
      volume {y : PParabolic.Space n × ℝ |
        y ∈ PParabolic.spaceTimeCylinder (Metric.ball (0:PParabolic.Space n) 4) 1 8 ∧
          z y ≤ 1} ≤ ENNReal.ofReal (8*C*(m:ℝ)^(-((p.val-1)/p.val))) := by
  let τ : ℝ := k^(2-p.val)
  let F : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ :=
    PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0:PParabolic.Space n) 0 1 τ
  let z : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue 0 0 1 τ k w
  obtain ⟨G,hraw,hscaledRaw,hscaledWeak⟩ :=
    dr64_step1_claim4_scale_supersolution p k hk U w hw
  have hfloor := dr64_step1_claim4_floor_transport p k S hk hS w hnon
  have hlow := dr64_step1_claim4_lowset_transport p k S C m w hk hS hbound
  exact ⟨G,hraw,hscaledRaw,hscaledWeak,hfloor,hlow⟩

end Wiener


namespace Wiener

/-- The source backward-receiver choice, including large-cylinder containment
and membership of the chosen point in the strict smaller receiver. -/
theorem _root_.PParabolic.Regularity.Internal.dr64_step1_claim5_receiver_geometry {n : ℕ} (p : PParabolic.Exponent)
    (hp : 2 < p.val) (x : PParabolic.Space n) (t : ℝ)
    (hx : ∀ i, |x i| < 2) (ht : 6 < t ∧ t < 8) :
    let h := min (1/4 : ℝ) (4 ^ (-1/p.val))
    let t₀ := min (t + h^p.val*(3/4)^p.val/2) ((t+8)/2)
    0 < h ∧ h ≤ 1/4 ∧ h^p.val ≤ 1/4 ∧ t < t₀ ∧ t₀ < 8 ∧
    closure (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x t₀ h p) ⊆
      ({y : PParabolic.Space n | ∀ i, |y i| < 4} ×ˢ Ioo (1:ℝ) 8) ∧
    (x,t) ∈ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x t₀ (3*h/4) p := by
  let h : ℝ := min (1/4 : ℝ) (4 ^ (-1/p.val))
  let t₀ : ℝ := min (t + h^p.val*(3/4)^p.val/2) ((t+8)/2)
  have hpos : 0 < h := by
    dsimp [h]
    positivity
  have hle : h ≤ 1/4 := min_le_left _ _
  have hltone : h < 1 := by linarith
  have hlog : Real.log h < 0 := Real.log_neg hpos hltone
  have hpone : 1 ≤ p.val := by linarith
  have hpow_le : h^p.val ≤ h := by
    rw [Real.rpow_def_of_pos hpos, ← Real.exp_log hpos]
    apply Real.exp_le_exp.mpr
    simpa [mul_comm] using mul_le_mul_of_nonpos_right hpone hlog.le
  have hpow : h^p.val ≤ 1/4 := hpow_le.trans hle
  have hinnerpos : 0 < (3*h/4)^p.val := by positivity
  have hprod : (3*h/4)^p.val = h^p.val*(3/4)^p.val := by
    have hmul : 3*h/4 = (3/4)*h := by ring
    rw [hmul, Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3/4) hpos.le]
    ring
  have hshiftpos : 0 < h^p.val*(3/4)^p.val/2 := by positivity
  have ht0gt : t < t₀ := by
    dsimp [t₀]
    apply lt_min
    · linarith
    · linarith [ht.2]
  have ht0lt : t₀ < 8 := by
    dsimp [t₀]
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith [ht.2])
  have ht0low : 1 < t₀-h^p.val := by linarith [ht.1, ht0gt, hpow]
  have hdelay : t₀-t ≤ h^p.val*(3/4)^p.val/2 := by
    dsimp [t₀]
    calc
      min (t + h^p.val*(3/4)^p.val/2) ((t+8)/2) - t ≤
          (t + h^p.val*(3/4)^p.val/2) - t := sub_le_sub_right (min_le_left _ _) t
      _ = h^p.val*(3/4)^p.val/2 := by ring
  have hdelay_lt : t₀-t < (3*h/4)^p.val := by
    rw [hprod]
    linarith [hshiftpos]
  have hclosedCube : IsClosed
      (⋂ i : Fin n, (fun y : PParabolic.Space n => y i-x i) ⁻¹' Icc (-h) h) := by
    refine isClosed_iInter fun i => ?_
    exact isClosed_Icc.preimage ((continuous_apply i).sub continuous_const)
  have hcubeSub :
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube x h ⊆
        ⋂ i : Fin n, (fun y : PParabolic.Space n => y i-x i) ⁻¹' Icc (-h) h := by
    intro y hy
    rw [Set.mem_iInter]
    intro i
    have hi := hy i
    rw [abs_lt] at hi
    exact ⟨le_of_lt hi.1, le_of_lt hi.2⟩
  have hclosureCube : closure (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube x h) ⊆
      ⋂ i : Fin n, (fun y : PParabolic.Space n => y i-x i) ⁻¹' Icc (-h) h :=
    closure_minimal hcubeSub hclosedCube
  have hintervalClosure : closure (Ioo (t₀-h^p.val) t₀) ⊆ Icc (t₀-h^p.val) t₀ := by
    apply closure_minimal
    · intro s hs
      exact ⟨hs.1.le,hs.2.le⟩
    · exact isClosed_Icc
  have hclosureCylinder :
      closure (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x t₀ h p) ⊆
        closure (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube x h) ×ˢ
          Icc (t₀-h^p.val) t₀ := by
    rw [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder, closure_prod_eq]
    exact Set.prod_mono Set.Subset.rfl hintervalClosure
  have hlarge :
      closure (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x t₀ h p) ⊆
        {y : PParabolic.Space n | ∀ i, |y i| < 4} ×ˢ Ioo (1:ℝ) 8 := by
    intro z hz
    have hprod := hclosureCylinder hz
    rcases hprod with ⟨hzx,hzt⟩
    refine ⟨?_, ?_⟩
    · intro i
      have hCi := (Set.mem_iInter.mp (hclosureCube hzx)) i
      have hcoord : |z.1 i - x i| ≤ h := by
        rw [abs_le]
        exact hCi
      calc
        |z.1 i| = |(z.1 i-x i)+x i| := by congr 1; ring
        _ ≤ |z.1 i-x i|+|x i| := abs_add_le _ _
        _ ≤ h+|x i| := by nlinarith [hcoord]
        _ < 1/4+2 := add_lt_add_of_le_of_lt hle (hx i)
        _ < 4 := by norm_num
    · refine ⟨?_, ?_⟩
      · exact lt_of_lt_of_le ht0low hzt.1
      · exact lt_of_le_of_lt hzt.2 ht0lt
  have hreceiver :
      (x,t) ∈ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x t₀ (3*h/4) p := by
    rw [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder,
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube]
    refine ⟨?_, ?_⟩
    · intro i
      simp only [sub_self, abs_zero]
      positivity
    · change t₀-(3*h/4)^p.val < t ∧ t < t₀
      constructor
      · linarith [hdelay_lt]
      · exact ht0gt
  dsimp [h,t₀]
  exact ⟨hpos,hle,hpow,ht0gt,ht0lt,hlarge,hreceiver⟩

/-- The normalized target cylinder for the receiver estimate. -/
@[expose] def _root_.PParabolic.Regularity.Internal.dr64ReceiverTarget (n : ℕ) : Set (PParabolic.Space n × ℝ) :=
  {y | (∀ i, |y.1 i| < 2) ∧ y.2 ∈ Ioo (6:ℝ) 8}

/-- The large backward cylinder attached to a normalized target point. -/
@[expose] def _root_.PParabolic.Regularity.Internal.dr64ReceiverLargeRegion {n : ℕ} (p : PParabolic.Exponent)
    (q : {y : PParabolic.Space n × ℝ // y ∈ PParabolic.Regularity.Internal.dr64ReceiverTarget n}) : Set (PParabolic.Space n × ℝ) :=
  let h := min (1/4:ℝ) (4^(-1/p.val))
  PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder q.val.1
    (min (q.val.2+h^p.val*(3/4)^p.val/2) ((q.val.2+8)/2)) h p

/-- The fixed backward receiver attached to a normalized target point. -/
@[expose] def _root_.PParabolic.Regularity.Internal.dr64ReceiverRegion {n : ℕ} (p : PParabolic.Exponent)
    (q : {y : PParabolic.Space n × ℝ // y ∈ PParabolic.Regularity.Internal.dr64ReceiverTarget n}) : Set (PParabolic.Space n × ℝ) :=
  let h := min (1/4:ℝ) (4^(-1/p.val))
  PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder q.val.1
    (min (q.val.2+h^p.val*(3/4)^p.val/2) ((q.val.2+8)/2)) (3*h/4) p

/-- For a nonnegative weak supersolution, assuming the low-set measure bound
(`hsmall`), a countable cover gives the lower bound on the normalized target
cylinder using the same normalized function on every set. -/
private theorem dr64_step1_claim5_receiver_cover {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ νb : ℝ, 0 < νb ∧ νb < 1 ∧
      ∀ (U : Set (PParabolic.Space n × ℝ)) (_hU : IsOpen U)
        (_hUbig : {y : PParabolic.Space n × ℝ | (∀ i, |y.1 i| < 4) ∧ y.2 ∈ Ioo (1:ℝ) 8} ⊆ U)
        (Z : PParabolic.Space n × ℝ → ℝ),
        PParabolic.IsWeakSupersolution p U Z →
        (∀ᵐ y ∂volume.restrict
          {y : PParabolic.Space n × ℝ | (∀ i, |y.1 i| < 4) ∧ y.2 ∈ Ioo (1:ℝ) 8},
          0 ≤ Z y) →
        volume ({y : PParabolic.Space n × ℝ | (∀ i, |y.1 i| < 4) ∧ y.2 ∈ Ioo (1:ℝ) 8} ∩
          {y | Z y ≤ 1}) ≤
          ENNReal.ofReal (νb*((2*(min (1/4:ℝ) (4^(-1/p.val))))^n *
            (min (1/4:ℝ) (4^(-1/p.val)))^p.val)) →
        ∃ I : Set {q : PParabolic.Space n × ℝ // q ∈ PParabolic.Regularity.Internal.dr64ReceiverTarget n}, I.Countable ∧
          PParabolic.Regularity.Internal.dr64ReceiverTarget n ⊆
            ⋃ q : PParabolic.Space n × ℝ, ⋃ hq : q ∈ PParabolic.Regularity.Internal.dr64ReceiverTarget n,
              ⋃ _hqI : (⟨q,hq⟩ ∈ I), PParabolic.Regularity.Internal.dr64ReceiverRegion p ⟨q,hq⟩ ∧
          (∀ q ∈ I,
            closure (PParabolic.Regularity.Internal.dr64ReceiverLargeRegion p q) ⊆ U ∧
            (∀ᵐ y ∂volume.restrict (PParabolic.Regularity.Internal.dr64ReceiverLargeRegion p q), 0 ≤ Z y) ∧
            volume (PParabolic.Regularity.Internal.dr64ReceiverLargeRegion p q) =
              ENNReal.ofReal ((2*(min (1/4:ℝ) (4^(-1/p.val))))^n *
                (min (1/4:ℝ) (4^(-1/p.val)))^p.val) ∧
            volume (PParabolic.Regularity.Internal.dr64ReceiverLargeRegion p q ∩ {y | Z y ≤ 1}) ≤
              ENNReal.ofReal νb * volume (PParabolic.Regularity.Internal.dr64ReceiverLargeRegion p q) ∧
            ∀ᵐ y ∂volume.restrict (PParabolic.Regularity.Internal.dr64ReceiverRegion p q), (1/2:ℝ) ≤ Z y) ∧
          ∀ᵐ y ∂volume.restrict
            {y : PParabolic.Space n × ℝ | (∀ i, |y.1 i| < 2) ∧ y.2 ∈ Ioo (6:ℝ) 8},
            (1/2:ℝ) ≤ Z y := by
  obtain ⟨νb,hνb,hνb1,hDR4a⟩ :=
    PParabolic.Regularity.Internal.Resolutivity.Regularity.dr4a_parent n hn p (1/2:ℝ) 1
      (by norm_num) (by norm_num) (by norm_num)
  refine ⟨νb,hνb,hνb1,?_⟩
  intro U hU hUbig Z hZ hfloor hsmall
  classical
  let h : ℝ := min (1/4:ℝ) (4^(-1/p.val))
  let K4 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 4}
  let K2 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 2}
  let B : Set (PParabolic.Space n × ℝ) := K4 ×ˢ Ioo (1:ℝ) 8
  let T : Set (PParabolic.Space n × ℝ) := PParabolic.Regularity.Internal.dr64ReceiverTarget n
  let Q : T → Set (PParabolic.Space n × ℝ) := fun q => PParabolic.Regularity.Internal.dr64ReceiverLargeRegion p q
  let R : T → Set (PParabolic.Space n × ℝ) := fun q => PParabolic.Regularity.Internal.dr64ReceiverRegion p q
  have hBsub : B ⊆ U := by
    intro y hy
    exact hUbig ⟨hy.1,hy.2⟩
  have hK4open : IsOpen K4 := by
    dsimp only [K4]
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i : Fin n =>
      isOpen_lt ((continuous_apply i).abs) continuous_const
  have hBopen : IsOpen B := hK4open.prod isOpen_Ioo
  have hTcover : T ⊆ ⋃ q, R q := by
    intro y hy
    change y.1 ∈ K2 ∧ y.2 ∈ Ioo (6:ℝ) 8 at hy
    let q : T := ⟨y,hy⟩
    have hg := PParabolic.Regularity.Internal.dr64_step1_claim5_receiver_geometry p hp q.val.1 q.val.2 hy.1 hy.2
    rcases hg with ⟨_,_,_,_,_,_,hreceiver⟩
    apply Set.mem_iUnion.mpr
    refine ⟨q,?_⟩
    simpa [R, PParabolic.Regularity.Internal.dr64ReceiverRegion, h] using hreceiver
  have hRopen : ∀ q, IsOpen (R q) := by
    intro q
    have hc : IsOpen
        (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube q.val.1 (3*h/4)) := by
      dsimp only [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube]
      simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i : Fin n =>
        isOpen_lt ((continuous_apply i).sub continuous_const).abs continuous_const
    dsimp only [R, PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder]
    exact hc.prod isOpen_Ioo
  have hlocal : ∀ q,
      closure (Q q) ⊆ U ∧
      (∀ᵐ y ∂volume.restrict (Q q), 0 ≤ Z y) ∧
      volume (Q q) = ENNReal.ofReal ((2*h)^n*h^p.val) ∧
      volume (Q q ∩ {y | Z y ≤ 1}) ≤ ENNReal.ofReal νb * volume (Q q) ∧
      ∀ᵐ y ∂volume.restrict (R q), (1/2:ℝ) ≤ Z y := by
    intro q
    have hg := PParabolic.Regularity.Internal.dr64_step1_claim5_receiver_geometry p hp q.val.1 q.val.2 q.property.1 q.property.2
    rcases hg with ⟨hh0,hh14,hhpow,htt0,ht0eight,hclosure,hreceiver⟩
    have hQsub : Q q ⊆ B := by
      intro y hy
      have hc : y ∈ closure (Q q) := subset_closure hy
      exact hclosure hc
    have hQinU : closure (Q q) ⊆ U := hclosure.trans hBsub
    have hQfloor : ∀ᵐ y ∂volume.restrict (Q q), 0 ≤ Z y :=
      ae_mono (Measure.restrict_mono hQsub le_rfl) hfloor
    let t₀ := min (q.val.2+h^p.val*(3/4)^p.val/2) ((q.val.2+8)/2)
    have hQvol : volume (Q q) = ENNReal.ofReal ((2*h)^n*h^p.val) := by
      dsimp [Q, PParabolic.Regularity.Internal.dr64ReceiverLargeRegion]
      simpa [h, t₀] using
        (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder_volume p q.val.1 t₀
          (r := h) (by positivity))
    have hsmallQ :
        volume (Q q ∩ {y | Z y ≤ 1}) ≤
          ENNReal.ofReal νb * volume (Q q) := by
      have hQlow : Q q ∩ {y | Z y ≤ 1} ⊆ B ∩ {y | Z y ≤ 1} :=
        Set.inter_subset_inter_left _ hQsub
      have hmono : volume (Q q ∩ {y | Z y ≤ 1}) ≤ volume (B ∩ {y | Z y ≤ 1}) :=
        measure_mono hQlow
      have htarget :
          ENNReal.ofReal (νb*((2*h)^n*h^p.val)) =
            ENNReal.ofReal νb * volume (Q q) := by
        rw [hQvol,← ENNReal.ofReal_mul hνb.le]
      have hsmallB :
          volume (B ∩ {y | Z y ≤ 1}) ≤ ENNReal.ofReal (νb*((2*h)^n*h^p.val)) := by
        have hBeq : B = {y : PParabolic.Space n × ℝ |
            (∀ i, |y.1 i| < 4) ∧ y.2 ∈ Ioo (1:ℝ) 8} := by
          ext y
          simp [B,K4]
        rw [hBeq]
        simpa [h] using hsmall
      calc
        volume (Q q ∩ {y | Z y ≤ 1}) ≤ volume (B ∩ {y | Z y ≤ 1}) := hmono
        _ ≤ ENNReal.ofReal (νb*((2*h)^n*h^p.val)) := hsmallB
        _ = ENNReal.ofReal νb * volume (Q q) := htarget
    have hsmallQ' :
        volume {y | y ∈ Q q ∧ Z y ≤ 1} ≤ ENNReal.ofReal νb * volume (Q q) := by
      have heq : Q q ∩ {y | Z y ≤ 1} = {y | y ∈ Q q ∧ Z y ≤ 1} := by
        ext y
        simp
      rw [← heq]
      exact hsmallQ
    have hApplied := hDR4a h (by positivity) q.val.1 t₀ 0 U hU hQinU Z hZ hQfloor
      (by simpa [Q, PParabolic.Regularity.Internal.dr64ReceiverLargeRegion, t₀, h] using hsmallQ')
    have hApplied' : ∀ᵐ y ∂volume.restrict (R q), (1/2:ℝ) ≤ Z y := by
      simpa [R, PParabolic.Regularity.Internal.dr64ReceiverRegion, t₀, h] using hApplied
    refine ⟨hQinU,hQfloor,?_,?_,hApplied'⟩
    · exact hQvol
    · exact hsmallQ
  obtain ⟨I,hI,hcov⟩ := (HereditarilyLindelofSpace.isLindelof T).elim_countable_subcover
    R hRopen hTcover
  have hlocalAE : ∀ q, ∀ᵐ y ∂volume.restrict (R q), (1/2:ℝ) ≤ Z y :=
    fun q => (hlocal q).2.2.2.2
  have hAE := (ae_restrict_biUnion_iff (μ := volume) R hI
      (fun y => (1/2:ℝ) ≤ Z y)).mpr (fun q _ => hlocalAE q)
  have hfinal := ae_mono (Measure.restrict_mono hcov le_rfl) hAE
  exact ⟨I, hI, by simpa [T, PParabolic.Regularity.Internal.dr64ReceiverTarget, R, PParabolic.Regularity.Internal.dr64ReceiverRegion, h] using hcov,
    fun q hq => by
      simpa [Q, PParabolic.Regularity.Internal.dr64ReceiverLargeRegion, R, PParabolic.Regularity.Internal.dr64ReceiverRegion, h] using hlocal q,
    hfinal⟩

/-- Return the normalized a.e. receiver bound to the source time interval and
the original height, using the same intrinsic affine map. -/
private theorem dr64_step1_claim5_rescale_lower_bound {n : ℕ}
    (p : PParabolic.Exponent) (k S : ℝ) (hk : 0 < k)
    (hS : S = 8*k^(2-p.val)) (w : PParabolic.Space n × ℝ → ℝ)
    (hnorm : ∀ᵐ y ∂volume.restrict
      ({x : PParabolic.Space n | ∀ i, |x i| < 2} ×ˢ Ioo (6:ℝ) 8),
      (1/2:ℝ) ≤ PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue 0 0 1
        (k^(2-p.val)) k w y) :
    ∀ᵐ y ∂volume.restrict
      ({x : PParabolic.Space n | ∀ i, |x i| < 2} ×ˢ Ioo (3*S/4) S),
      k/2 ≤ w y := by
  let τ : ℝ := k^(2-p.val)
  let D : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 2}
  let I : Set ℝ := Ioo (3*S/4) S
  let B : Set (PParabolic.Space n × ℝ) :=
    {y | (∀ i, |y.1 i| < 2) ∧ y.2 ∈ Ioo (6:ℝ) 8}
  let F : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ :=
    PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime 0 0 1 τ
  have hτ : 0 < τ := Real.rpow_pos_of_pos hk _
  have hSτ : S = 8*τ := by simpa [τ] using hS
  have hscaled : ∀ᵐ y ∂volume.restrict B, k/2 ≤ w (F y) := by
    filter_upwards [hnorm] with y hy
    have hy' : (1/2:ℝ) ≤ k⁻¹*w (F y) := by
      simpa [PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue,F,
        PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime,PParabolic.Equation.LocalEnergy.Scaling.affineSpace,
        PParabolic.Equation.LocalEnergy.Scaling.affineTime,τ] using hy
    calc
      k/2 = k*(1/2:ℝ) := by ring
      _ ≤ k*(k⁻¹*w (F y)) := mul_le_mul_of_nonneg_left hy hk.le
      _ = w (F y) := by rw [← mul_assoc,mul_inv_cancel₀ hk.ne',one_mul]
  have hspace : (PParabolic.Equation.LocalEnergy.Scaling.affineSpace (0:PParabolic.Space n) 1) ⁻¹' D = D := by
    ext x
    simp [D,PParabolic.Equation.LocalEnergy.Scaling.affineSpace]
  have htime : (PParabolic.Equation.LocalEnergy.Scaling.affineTime 0 τ) ⁻¹' I = Ioo (6:ℝ) 8 := by
    ext t
    simp only [Set.mem_preimage,PParabolic.Equation.LocalEnergy.Scaling.affineTime,zero_add,mem_Ioo]
    dsimp only [I]
    rw [hSτ,show 3*(8*τ)/4 = 6*τ by ring]
    constructor
    · rintro ⟨hlt,hgt⟩
      constructor
      · have hh : 6*τ < τ*t := by nlinarith [hlt]
        exact (mul_lt_mul_iff_of_pos_left hτ).mp (by nlinarith only [hh])
      · have hh : τ*t < 8*τ := by nlinarith [hgt]
        exact (mul_lt_mul_iff_of_pos_left hτ).mp (by nlinarith only [hh])
    · rintro ⟨hlt,hgt⟩
      constructor
      · have hh := (mul_lt_mul_iff_of_pos_left hτ).mpr hlt
        nlinarith [hh]
      · have hh := (mul_lt_mul_iff_of_pos_left hτ).mpr hgt
        nlinarith [hh]
  have hBprod : D ×ˢ Ioo (6:ℝ) 8 = B := by
    ext y
    simp [B,D]
  have hpre :
      ((PParabolic.Equation.LocalEnergy.Scaling.affineSpace (0:PParabolic.Space n) 1) ⁻¹' D) ×ˢ
        ((PParabolic.Equation.LocalEnergy.Scaling.affineTime 0 τ) ⁻¹' I) = B := by
    rw [hspace,htime,hBprod]
  have hsource : ∀ᵐ y ∂volume.restrict (D ×ˢ I), k/2 ≤ w y := by
    have hiff := PParabolic.Regularity.Internal.LocalEnergy.Weak.affine_ae_cylinder (0:PParabolic.Space n) 0 1 τ
      (by norm_num) hτ D I (fun y => k/2 ≤ w y)
    apply hiff.mp
    simpa [F,hpre] using hscaled
  exact hsource

private theorem dr64_coordinate_cube_eq_ball {n : ℕ} (r : ℝ) (hr : 0 < r) :
    {x : PParabolic.Space n | ∀ i, |x i| < r} = Metric.ball (0 : PParabolic.Space n) r := by
  ext x
  rw [Metric.mem_ball,dist_eq_norm,sub_zero]
  exact (pi_norm_lt_iff (x := x) hr).symm

/-- For a nonnegative weak supersolution, assuming the source low-set bound
(`hbound`) and the large-`m` smallness condition (`hsmall`), the receiver cover
gives the scaled lower bound. The scaled value, domain, and floor all come from
the same `w`. -/
theorem _root_.PParabolic.Regularity.Internal.dr64_step1_claim5_source_application {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ νb : ℝ, 0 < νb ∧ νb < 1 ∧
      ∀ (k S C : ℝ) (m : ℕ), 0 < k → S = 8*k^(2-p.val) → 0 < C →
      1 ≤ m →
      ∀ (U : Set (PParabolic.Space n × ℝ)) (_hU : IsOpen U)
        (_hcontain : {x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioo (0:ℝ) S ⊆ U)
        (w : PParabolic.Space n × ℝ → ℝ),
        PParabolic.IsWeakSupersolution p U w →
        (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
          {x : PParabolic.Space n | ∀ i, |x i| < 16} 0 S, 0 ≤ w y) →
        volume {y : PParabolic.Space n × ℝ |
          y ∈ PParabolic.spaceTimeCylinder (Metric.ball (0:PParabolic.Space n) 4) (S/8) S ∧
            w y ≤ k} ≤ ENNReal.ofReal (C*S*(m:ℝ)^(-((p.val-1)/p.val))) →
        (8*C*(m:ℝ)^(-((p.val-1)/p.val)) ≤
          νb*((2*(min (1/4:ℝ) (4^(-1/p.val))))^n*
            (min (1/4:ℝ) (4^(-1/p.val)))^p.val) →
          ∃ I : Set {q : PParabolic.Space n × ℝ // q ∈ PParabolic.Regularity.Internal.dr64ReceiverTarget n}, I.Countable ∧
            PParabolic.Regularity.Internal.dr64ReceiverTarget n ⊆
              ⋃ q : PParabolic.Space n × ℝ, ⋃ hq : q ∈ PParabolic.Regularity.Internal.dr64ReceiverTarget n,
                ⋃ _hqI : (⟨q,hq⟩ ∈ I), PParabolic.Regularity.Internal.dr64ReceiverRegion p ⟨q,hq⟩ ∧
            (∀ q ∈ I,
              closure (PParabolic.Regularity.Internal.dr64ReceiverLargeRegion p q) ⊆
                (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0:PParabolic.Space n) 0 1
                  (k^(2-p.val))) ⁻¹' U ∧
              (∀ᵐ y ∂volume.restrict (PParabolic.Regularity.Internal.dr64ReceiverLargeRegion p q),
                0 ≤ PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue 0 0 1
                  (k^(2-p.val)) k w y) ∧
              volume (PParabolic.Regularity.Internal.dr64ReceiverLargeRegion p q) =
                ENNReal.ofReal ((2*(min (1/4:ℝ) (4^(-1/p.val))))^n *
                  (min (1/4:ℝ) (4^(-1/p.val)))^p.val) ∧
              volume (PParabolic.Regularity.Internal.dr64ReceiverLargeRegion p q ∩
                {y | PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue 0 0 1
                  (k^(2-p.val)) k w y ≤ 1}) ≤
                ENNReal.ofReal νb * volume (PParabolic.Regularity.Internal.dr64ReceiverLargeRegion p q) ∧
              ∀ᵐ y ∂volume.restrict (PParabolic.Regularity.Internal.dr64ReceiverRegion p q),
                (1/2:ℝ) ≤ PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue 0 0 1
                  (k^(2-p.val)) k w y) ∧
            (∀ᵐ y ∂volume.restrict (PParabolic.Regularity.Internal.dr64ReceiverTarget n),
              (1/2:ℝ) ≤ PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue 0 0 1
                (k^(2-p.val)) k w y) ∧
            ∀ᵐ y ∂volume.restrict
              ({x : PParabolic.Space n | ∀ i, |x i| < 2} ×ˢ Ioo (3*S/4) S), k/2 ≤ w y) := by
  obtain ⟨νb,hνb,hνb1,hReceiver⟩ :=
    Wiener.dr64_step1_claim5_receiver_cover hn p hp
  refine ⟨νb,hνb,hνb1,?_⟩
  intro k S C m hk hS hC hm U hU hcontain w hw hnon hbound hsmall
  let τ : ℝ := k^(2-p.val)
  let F : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ :=
    PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime 0 0 1 τ
  let U' : Set (PParabolic.Space n × ℝ) := F ⁻¹' U
  let z : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue 0 0 1 τ k w
  have hτ : 0 < τ := Real.rpow_pos_of_pos hk _
  have hSτ : S=8*τ := by simpa [τ] using hS
  have hU' : IsOpen U' := by
    dsimp [U',F]
    exact hU.preimage (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph
      (0:PParabolic.Space n) 0 (by norm_num) hτ).continuous_toFun
  have hbig :
      {y : PParabolic.Space n × ℝ | (∀ i, |y.1 i| < 4) ∧ y.2 ∈ Ioo (1:ℝ) 8} ⊆ U' := by
    intro y hy
    change F y ∈ U
    apply hcontain
    refine ⟨?_,?_⟩
    · intro i
      change |(0+(1:ℝ)•y.1) i| < 16
      simpa [PParabolic.Equation.LocalEnergy.Scaling.affineSpace] using
        (lt_trans (hy.1 i) (by norm_num : (4:ℝ)<16))
    · change PParabolic.Equation.LocalEnergy.Scaling.affineTime 0 τ y.2 ∈ Ioo (0:ℝ) S
      change 0 < 0+τ*y.2 ∧ 0+τ*y.2 < S
      simp only [zero_add]
      constructor
      · exact mul_pos hτ (by linarith [hy.2.1])
      · rw [hSτ]
        simpa [mul_comm] using mul_lt_mul_of_pos_left hy.2.2 hτ
  obtain ⟨G,hraw,hscaledRaw,hscaledWeak⟩ :=
    Wiener.dr64_step1_claim4_scale_supersolution p k hk U w hw
  have hfloor := Wiener.dr64_step1_claim4_floor_transport p k S hk hS w hnon
  have hlow := Wiener.dr64_step1_claim4_lowset_transport p k S C m w hk hS hbound
  let K4 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 4}
  let B : Set (PParabolic.Space n × ℝ) := K4 ×ˢ Ioo (1:ℝ) 8
  have hBall : Metric.ball (0:PParabolic.Space n) 4 = K4 :=
    (Wiener.dr64_coordinate_cube_eq_ball 4 (by norm_num)).symm
  have hsmallB :
      volume (B ∩ {y | z y ≤ 1}) ≤
        ENNReal.ofReal (νb*((2*(min (1/4:ℝ) (4^(-1/p.val))))^n*
          (min (1/4:ℝ) (4^(-1/p.val)))^p.val)) := by
    have hlow' : volume (B ∩ {y | z y ≤ 1}) ≤
        ENNReal.ofReal (8*C*(m:ℝ)^(-((p.val-1)/p.val))) := by
      have hset : {y : PParabolic.Space n × ℝ |
          y ∈ PParabolic.spaceTimeCylinder (Metric.ball (0:PParabolic.Space n) 4) 1 8 ∧ z y ≤ 1} =
          B ∩ {y | z y ≤ 1} := by
        ext y
        simp [B,K4,hBall,PParabolic.spaceTimeCylinder]
      rw [← hset]
      simpa [z] using hlow
    exact hlow'.trans (ENNReal.ofReal_le_ofReal (by simpa using hsmall))
  obtain ⟨I,hI,hcov,hlocal,hscaledAE⟩ :=
    hReceiver U' hU' hbig z hscaledWeak hfloor hsmallB
  have hphysical := Wiener.dr64_step1_claim5_rescale_lower_bound p k S hk hS w hscaledAE
  exact ⟨I,hI,hcov,hlocal,hscaledAE,hphysical⟩

end Wiener


namespace Wiener

/-- Intrinsic rescaling of a previously fixed raw source gradient.  This
variant keeps the input field literally unchanged before applying the
source's scaling map. -/
private theorem dr64_step1_scale_fixed_raw {n : ℕ} (p : PParabolic.Exponent)
    (k : ℝ) (hk : 0 < k) (U : Set (PParabolic.Space n × ℝ))
    (w : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hRaw : PParabolic.IsWeakSupersolutionWith p U w G) :
    let τ := k ^ (2-p.val)
    let F := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) 0 1 τ
    let z := PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue 0 0 1 τ k w
    PParabolic.IsWeakSupersolutionWith p (F ⁻¹' U) z
        (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient 0 0 1 τ k G) ∧
      PParabolic.IsWeakSupersolution p (F ⁻¹' U) z := by
  let τ : ℝ := k ^ (2-p.val)
  let F : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ :=
    PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) 0 1 τ
  let z : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue 0 0 1 τ k w
  have hτ : 0 < τ := Real.rpow_pos_of_pos hk _
  have hscale : τ * k ^ (p.val-2) / (1:ℝ)^p.val = 1 := by
    have he : k ^ (2-p.val) * k ^ (p.val-2) = 1 := by
      rw [← Real.rpow_add hk]
      have hz : 2-p.val+(p.val-2)=0 := by ring
      rw [hz, Real.rpow_zero]
    dsimp [τ]
    rw [he]
    simp
  have hscaled : PParabolic.IsWeakSupersolutionWith p (F ⁻¹' U) z
      (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient 0 0 1 τ k G) := by
    let ψscale := PParabolic.Regularity.Internal.LocalEnergy.Weak.affine_raw_and_coherent_energy
      p U w G hRaw.1 (0 : PParabolic.Space n) k 1 τ 0 hk (by norm_num) hτ
    have hpos : ∀ φ : PParabolic.Analysis.smoothTestSubmodule (F ⁻¹' U),
        (∀ y, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) y) →
        0 ≤ ∫ y in F ⁻¹' U,
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p z
            (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient 0 0 1 τ k G) φ y := by
      intro φ hφ
      let ψ : PParabolic.Analysis.smoothTestSubmodule U :=
        ⟨PParabolic.Equation.LocalEnergy.Scaling.pushedTest 0 0 1 τ φ,
          PParabolic.Regularity.Internal.LocalEnergy.Weak.translated_pushedTest_open_mem
            U (0 : PParabolic.Space n) 1 τ 0 (by norm_num) hτ φ⟩
      have hidentity := PParabolic.Regularity.Internal.LocalEnergy.Weak.integral_translated_affine_open_residual
        p U w G (0 : PParabolic.Space n) k 1 τ 0 hk (by norm_num) hτ hscale φ
      change 0 ≤ ∫ y in F ⁻¹' U,
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p z
          (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient 0 0 1 τ k G) φ y
      rw [hidentity]
      have hψpos : ∀ y, 0 ≤ (ψ : PParabolic.Space n × ℝ → ℝ) y := by
        intro y
        dsimp [ψ, PParabolic.Equation.LocalEnergy.Scaling.pushedTest]
        exact hφ ((1:ℝ)⁻¹ • (y.1 - (0 : PParabolic.Space n)), (y.2 - 0) / τ)
      exact mul_nonneg (inv_pos.mpr (mul_pos hk (pow_pos (by norm_num : (0:ℝ)<1) n))).le
        (hRaw.2 ψ hψpos)
    exact ⟨ψscale.1, hpos⟩
  exact ⟨hscaled, (PParabolic.IsWeakSupersolutionWith.Internal.toOpenSupersolution (hu := hscaled))⟩

end Wiener


namespace Wiener

/-- Transfer a real restricted-measure estimate to the source volume of the
corresponding cutout.  A measurable representative is used only to justify the
restricted-measure identity; the cutout remains the original function. -/
private theorem dr64_restricted_real_bound_to_volume
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (Q : Set α)
    (hQ : MeasurableSet Q) (hQfinite : μ Q ≠ ∞)
    (w : α → ℝ) (k B : ℝ) (hw : AEStronglyMeasurable w (μ.restrict Q))
    (hB : 0 ≤ B)
    (hbound : (μ.restrict Q).real {x | w x ≤ k} ≤ B) :
    μ {x | x ∈ Q ∧ w x ≤ k} ≤ ENNReal.ofReal B := by
  let wM : α → ℝ := AEMeasurable.mk w hw.aemeasurable
  let L : Set α := {x | w x ≤ k}
  let LM : Set α := {x | wM x ≤ k}
  have hwM : Measurable wM := hw.aemeasurable.measurable_mk
  have hLM : MeasurableSet LM := by
    dsimp [LM, wM]
    exact measurableSet_le hwM measurable_const
  have hL : L =ᵐ[μ.restrict Q] LM := by
    filter_upwards [hw.aemeasurable.ae_eq_mk] with x hx
    apply propext
    change (w x ≤ k) ↔ (wM x ≤ k)
    rw [hx]
  have hLfinite : (μ.restrict Q) L ≠ ∞ :=
    measure_ne_top_of_subset (subset_univ L)
      (by simpa [Measure.restrict_apply_univ] using hQfinite)
  have hBoundENN : (μ.restrict Q) L ≤ ENNReal.ofReal B := by
    rw [← ENNReal.ofReal_toReal hLfinite]
    exact (ENNReal.ofReal_le_ofReal_iff hB).2 hbound
  have hLpred : ∀ᵐ x ∂μ.restrict Q, x ∈ L ↔ x ∈ LM := by
    filter_upwards [hL] with x hx
    change L x ↔ LM x
    rw [hx]
  have hAEall : ∀ᵐ x ∂μ, x ∈ Q → (x ∈ L ↔ x ∈ LM) :=
    (ae_restrict_iff' hQ).mp hLpred
  have hInter : {x | x ∈ Q ∧ x ∈ L} =ᵐ[μ]
      {x | x ∈ Q ∧ x ∈ LM} := by
    filter_upwards [hAEall] with x hx
    apply propext
    constructor
    · rintro ⟨hxQ, hxL⟩
      exact ⟨hxQ, (hx hxQ).mp hxL⟩
    · rintro ⟨hxQ, hxLM⟩
      exact ⟨hxQ, (hx hxQ).mpr hxLM⟩
  calc
    μ {x | x ∈ Q ∧ x ∈ L} = μ {x | x ∈ Q ∧ x ∈ LM} := measure_congr hInter
    _ = (μ.restrict Q) LM := by
      rw [Measure.restrict_apply hLM]
      congr 1
      ext x
      exact and_comm
    _ = (μ.restrict Q) L := (measure_congr hL).symm
    _ ≤ ENNReal.ofReal B := hBoundENN

end Wiener

namespace Wiener

/-- The cutoff energy and zero-set band estimate use the same solution data
and fixed raw gradient `G`. -/
private theorem dr64_step1_common_gradient_claims12 {n : ℕ} (hn : 1 ≤ n)
    {p : PParabolic.Exponent} (hp : 2 < p.val) (m : ℕ) (L0 β S : ℝ)
    (hm : 1 ≤ m) (hL0 : 0 < L0) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hS : S = 8*(L0/(2:ℝ)^m)^(2-p.val))
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (hcontain : {x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioo (0:ℝ) S ⊆ U)
    (w : PParabolic.Space n × ℝ → ℝ)
    (hw : PParabolic.IsWeakSupersolution p U w)
    (hnon : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
      {x : PParabolic.Space n | ∀ i, |x i| < 16} 0 S, 0 ≤ w z)
    (hfrac : ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) S),
      β*(volume {x : PParabolic.Space n | ∀ i, |x i| < 4}).toReal ≤
        (volume {x | (∀ i, |x i| < 4) ∧ L0 < w (x,t)}).toReal) :
    ∃ C : ℝ, 0 < C ∧
    ∃ (η : PParabolic.Space n → ℝ) (θ : ℝ → ℝ) (Lη Lθ : ℝ≥0),
      ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧
      tsupport η ⊆ {x : PParabolic.Space n | ∀ i, |x i| < 8} ∧
      (∀ x, η x ∈ Icc 0 1) ∧
      (∀ x ∈ closure {x : PParabolic.Space n | ∀ i, |x i| < 4}, η x=1) ∧
      LipschitzWith Lη η ∧
      (∀ x i, |fderiv ℝ η x (PParabolic.FunctionSpaces.Internal.basisVec i)| ≤ (Lη:ℝ)) ∧
      ContDiff ℝ (⊤ : ℕ∞) θ ∧ HasCompactSupport θ ∧
      tsupport θ ⊆ Ioo (1/16:ℝ) 2 ∧ (∀ t, θ t ∈ Icc 0 1) ∧
      (∀ t∈Icc (1/8:ℝ) 1, θ t=1) ∧ LipschitzWith Lθ θ ∧
      (∀ t, |deriv θ t| ≤ (Lθ:ℝ)) ∧
      ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.IsWeakSupersolutionWith p U w G ∧
        (∀ j ≤ m,
          (∀ᵐ t ∂volume.restrict (Ioo (S/8) S),
            PParabolic.FunctionSpaces.HasWeakGradientOn {x : PParabolic.Space n | ∀ i, |x i| < 4}
              (fun x => max (L0/(2:ℝ)^j - w (x,t)) 0)
              (fun x i => if w (x,t) < L0/(2:ℝ)^j then -G (x,t) i else 0)) ∧
          ((∫⁻ z in {x : PParabolic.Space n | ∀ i, |x i| < 4} ×ˢ Ioo (S/8) S,
            ENNReal.ofReal (‖if w z < L0/(2:ℝ)^j then -G z else 0‖^p.val)
              ∂volume ≤ ENNReal.ofReal
                (C*((L0/(2:ℝ)^j)^p.val*S+(L0/(2:ℝ)^j)^2))) ∧
           (∫⁻ z in {x : PParabolic.Space n | ∀ i, |x i| < 4} ×ˢ Ioo (S/8) S,
            ENNReal.ofReal (‖if w z < L0/(2:ℝ)^j then -G z else 0‖^p.val)
              ∂volume ≤ ENNReal.ofReal (C*(L0/(2:ℝ)^j)^p.val*S)))) ∧
        ∀ᵐ t ∂volume.restrict (Ioo (S/8) S), ∀ j < m,
          ((L0/(2:ℝ)^j)/2 *
            (volume {x : PParabolic.Space n | (∀ i, |x i| < 4) ∧
              w (x,t) ≤ (L0/(2:ℝ)^j)/2}).toReal ≤
            8*(1+β⁻¹) * ∑ i : Fin n,
              ∫ x in {x : PParabolic.Space n | ∀ i, |x i| < 4},
                |if (L0/(2:ℝ)^j)/2 < w (x,t) ∧ w (x,t) < L0/(2:ℝ)^j then
                  -G (x,t) i else 0|) := by
  obtain ⟨C,hC,hCspec⟩ := PParabolic.Regularity.Internal.dr64_step1_claim1 hn p hp
  obtain ⟨η,θ,Lη,Lθ,hη,hcη,hsη,hη01,hηone,hηlip,hηderiv,
      hθ,hcθ,hsθ,hθ01,hθone,hθlip,hθderiv,hdata⟩ :=
    hCspec m hm L0 hL0 S hS
  obtain ⟨G,hRaw,hBands⟩ := hdata U hU hcontain w hw hnon
  have hband := dr64_step1_claim2_for_raw hn hp m L0 β S hL0 hβ hβ1 hS
    U hcontain w G hRaw hfrac
  refine ⟨C,hC,η,θ,Lη,Lθ,hη,hcη,hsη,hη01,hηone,hηlip,hηderiv,
    hθ,hcθ,hsθ,hθ01,hθone,hθlip,hθderiv,G,hRaw,?_,hband⟩
  intro j hj
  rcases hBands j hj with ⟨hgrad,hbound1,hbound2⟩
  exact ⟨hgrad,hbound1,hbound2⟩

end Wiener

namespace Wiener

/-- The strict-band coordinate integrals from the zero-set estimate are
bounded by the inclusive band integral of the Euclidean gradient. The level
boundary is handled using the original weak gradient's level-set property. -/
private theorem dr64_band_coordinates_le_vector_integral {n : ℕ}
    (μ : Measure (PParabolic.Space n)) (w : PParabolic.Space n → ℝ) (G : PParabolic.Space n → PParabolic.HilbertVec n)
    (klo khi : ℝ) (hw : AEMeasurable w μ) (hG : Integrable G μ)
    (hzero : ∀ᵐ x ∂μ, w x = klo → G x = 0) :
    ∑ i : Fin n, ∫ x,
      |if klo < w x ∧ w x < khi then -G x i else 0| ∂μ ≤
      (n:ℝ) * ∫ x in {x | klo ≤ w x ∧ w x < khi}, ‖G x‖ ∂μ := by
  classical
  let B0 : Set (PParabolic.Space n) := {x | klo ≤ w x ∧ w x < khi}
  let B1 : Set (PParabolic.Space n) := {x | klo < w x ∧ w x < khi}
  have hB0 : NullMeasurableSet B0 μ := by
    dsimp [B0]
    exact (nullMeasurableSet_le aemeasurable_const hw).inter
      (nullMeasurableSet_lt hw aemeasurable_const)
  have hB1 : NullMeasurableSet B1 μ := by
    dsimp [B1]
    exact (nullMeasurableSet_lt aemeasurable_const hw).inter
      (nullMeasurableSet_lt hw aemeasurable_const)
  have hGtoVec : Integrable (fun x => (G x).toVec) μ :=
    (PParabolic.HilbertVec.continuousLinearEquivVec n).toContinuousLinearMap.integrable_comp hG
  have hcoord : ∀ i : Fin n, Integrable (fun x => G x i) μ := by
    intro i
    simpa only [PParabolic.HilbertVec.toVec] using (integrable_pi_iff.mp hGtoVec) i
  have hcoord_le (i : Fin n) :
      ∫ x, |if klo < w x ∧ w x < khi then -G x i else 0| ∂μ ≤
        ∫ x in B0, ‖G x‖ ∂μ := by
    have hBiden : (fun x =>
        |if klo < w x ∧ w x < khi then -G x i else 0|) =ᵐ[μ]
        fun x => B1.indicator (fun x => |G x i|) x := by
      filter_upwards with x
      by_cases hlow : klo < w x
      · by_cases hhi : w x < khi
        · simp [B1, hlow, hhi]
        · simp [B1, hlow, hhi]
      · simp [B1, hlow]
    have hBcongr : (fun x => B0.indicator (fun x => |G x i|) x) =ᵐ[μ]
        fun x => B1.indicator (fun x => |G x i|) x := by
      filter_upwards [hzero] with x hx
      by_cases hlow : klo < w x
      · have hlowle : klo ≤ w x := hlow.le
        by_cases hhi : w x < khi <;> simp [B0, B1, hlow, hlowle, hhi]
      · by_cases hle : klo ≤ w x
        · have hEq : w x = klo := le_antisymm (le_of_not_gt hlow) hle
          have hGi : G x i = 0 := congrArg (fun v : PParabolic.HilbertVec n => v i) (hx hEq)
          simp [B0, B1, hEq, hGi]
        · simp [B0, B1, hlow, hle]
    have hseteq : ∫ x in B1, |G x i| ∂μ = ∫ x in B0, |G x i| ∂μ := by
      rw [← integral_indicator₀ hB1, ← integral_indicator₀ hB0]
      exact integral_congr_ae hBcongr.symm
    have hcoordB : Integrable (fun x => |G x i|) (μ.restrict B0) :=
      (hcoord i).abs.mono_measure Measure.restrict_le_self
    have hnormB : Integrable (fun x => ‖G x‖) (μ.restrict B0) :=
      hG.norm.mono_measure Measure.restrict_le_self
    have hpoint : ∀ x, |G x i| ≤ ‖G x‖ := by
      intro x
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (G x) i
    calc
      ∫ x, |if klo < w x ∧ w x < khi then -G x i else 0| ∂μ
          = ∫ x, B1.indicator (fun x => |G x i|) x ∂μ :=
              integral_congr_ae hBiden
      _ = ∫ x in B1, |G x i| ∂μ := integral_indicator₀ hB1
      _ = ∫ x in B0, |G x i| ∂μ := hseteq
      _ ≤ ∫ x in B0, ‖G x‖ ∂μ := integral_mono hcoordB hnormB
          (fun x => hpoint x)
  calc
    ∑ i : Fin n, ∫ x,
        |if klo < w x ∧ w x < khi then -G x i else 0| ∂μ
      ≤ ∑ i : Fin n, ∫ x in B0, ‖G x‖ ∂μ := Finset.sum_le_sum
          (fun i hi => hcoord_le i)
    _ = (n:ℝ) * ∫ x in B0, ‖G x‖ ∂μ := by simp

end Wiener

namespace Wiener

/-- The spatial Sobolev gradient vanishes on a fixed level for almost every
spatial section, with the source representative fixed throughout. -/
private theorem dr64_level_zero_sections {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {a b : ℝ} {w : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b w G)
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) (c : ℝ) :
    ∀ᵐ t ∂volume.restrict (Ioo a b),
      ∀ᵐ x ∂volume.restrict D, w (x,t) = c → G (x,t) = 0 := by
  let : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  filter_upwards [PParabolic.Analysis.Internal.ae_memLp_sections p hE.value_memLp,
      PParabolic.Analysis.Internal.ae_memLp_sections p hE.gradient_memLp, hE.weakGradient]
      with t hwt hGt hweak
  let u : PParabolic.FunctionSpaces.W1pFunction D p.q :=
    { toFun := fun x => w (x,t)
      grad := fun x i => G (x,t) i
      memLp := hwt
      gradMemLp := fun i => hGt.eval_piLp i
      hasWeakGradient := hweak }
  have hzero :=
    PParabolic.FunctionSpaces.Internal.sobolev_gradient_zero_on_null_preimage
      D hD hDb p u {c} (measure_singleton c)
  filter_upwards [hzero] with x hx
  intro he
  have hGx : G (x,t) = 0 := by
    apply PiLp.ext
    intro i
    exact congrFun (hx (by simp [u, he])) i
  exact hGx

/-- Convert the pointwise zero-set Poincare estimate into the Euclidean
band-integral form required by the finite-band summation, on one good time
section. -/
private theorem dr64_slice_bound_vector {n : ℕ}
    (μ : Measure (PParabolic.Space n)) [IsFiniteMeasure μ]
    (w : PParabolic.Space n → ℝ) (G : PParabolic.Space n → PParabolic.HilbertVec n)
    (klo H : ℝ) (hklo : 0 ≤ klo) (hH : 0 ≤ H)
    (hpoint : klo/2 * (μ.real {x | w x ≤ klo/2}) ≤
      H * ∑ i : Fin n, ∫ x,
        |if klo/2 < w x ∧ w x < klo then -G x i else 0| ∂μ)
    (hw : AEMeasurable w μ) (hG : Integrable G μ)
    (hzero : ∀ᵐ x ∂μ, w x = klo/2 → G x = 0) :
    klo/2 * (μ.real {x | w x < klo/2}) ≤
      (H*(n:ℝ)) * ∫ x in {x | klo/2 ≤ w x ∧ w x < klo}, ‖G x‖ ∂μ := by
  have hband := dr64_band_coordinates_le_vector_integral μ w G (klo/2) klo
    hw hG hzero
  have hlowset : {x | w x < klo/2} ⊆ {x | w x ≤ klo/2} :=
    by
      intro x hx
      change w x < klo/2 at hx
      exact le_of_lt hx
  have hlowENN : μ {x | w x < klo/2} ≤ μ {x | w x ≤ klo/2} :=
    measure_mono hlowset
  have hlowTop : μ {x | w x ≤ klo/2} ≠ ∞ := measure_lt_top μ _ |>.ne
  have hlow : μ.real {x | w x < klo/2} ≤ μ.real {x | w x ≤ klo/2} := by
    change ENNReal.toReal (μ {x | w x < klo/2}) ≤ _
    exact ENNReal.toReal_mono hlowTop hlowENN
  have hcoef : 0 ≤ klo/2 := by linarith [hklo]
  calc
    klo/2 * (μ.real {x | w x < klo/2}) ≤
        klo/2 * (μ.real {x | w x ≤ klo/2}) := mul_le_mul_of_nonneg_left hlow hcoef
    _ ≤ H * ∑ i : Fin n, ∫ x,
        |if klo/2 < w x ∧ w x < klo then -G x i else 0| ∂μ := hpoint
    _ ≤ H * ((n:ℝ) * ∫ x in {x | klo/2 ≤ w x ∧ w x < klo}, ‖G x‖ ∂μ) :=
          mul_le_mul_of_nonneg_left hband hH
    _ = (H*(n:ℝ)) * ∫ x in {x | klo/2 ≤ w x ∧ w x < klo}, ‖G x‖ ∂μ := by ring

end Wiener

namespace Wiener

/-- The fixed raw gradient turns the a.e.-time Poincare inequalities into the
vector band inequality on the source cylinder.  Compact time windows exhaust
`(S/8,S)` so no terminal trace is assumed. -/
private theorem dr64_claim2_to_vector_bands {n : ℕ} (hn : 1 ≤ n)
    {p : PParabolic.Exponent} (hp : 2 < p.val) (m : ℕ) (L0 β S : ℝ)
    (hL0 : 0 < L0) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hS : S = 8*(L0/(2:ℝ)^m)^(2-p.val))
    (U : Set (PParabolic.Space n × ℝ))
    (hcontain : {x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioo (0:ℝ) S ⊆ U)
    (w : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hRaw : PParabolic.IsWeakSupersolutionWith p U w G)
    (hfrac : ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) S),
      β*(volume {x : PParabolic.Space n | ∀ i, |x i| < 4}).toReal ≤
        (volume {x | (∀ i, |x i| < 4) ∧ L0 < w (x,t)}).toReal) :
    ∀ᵐ t ∂volume.restrict (Ioo (S/8) S), ∀ j < m,
      ((L0/(2:ℝ)^j)/2 *
        (PParabolic.FunctionSpaces.spatialMeasure (Metric.ball (0:PParabolic.Space n) 4)).real
          {x | w (x,t) < L0/(2:ℝ)^(j+1)} ≤
        (8*(1+β⁻¹)*(n:ℝ)) *
          ∫ x in {x | L0/(2:ℝ)^(j+1) ≤ w (x,t) ∧
            w (x,t) < L0/(2:ℝ)^j}, ‖G (x,t)‖
              ∂PParabolic.FunctionSpaces.spatialMeasure (Metric.ball (0:PParabolic.Space n) 4)) := by
  have hSpos : 0 < S := by rw [hS]; positivity
  let B : Set (PParabolic.Space n) := dr64Cube 4
  have hBopen : IsOpen B :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.source_cube_open_compact (n := n)
      (by norm_num : (0:ℝ) < 4)).1
  have hBcompact : IsCompact (closure B) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.source_cube_open_compact (n := n)
      (by norm_num : (0:ℝ) < 4)).2
  have hBbound : Bornology.IsBounded B := hBcompact.isBounded.subset subset_closure
  let : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.mpr hBbound.measure_lt_top.ne
  have hB8 : B ⊆ dr64Cube (n := n) 8 := by
    intro x hx i
    exact lt_trans (hx i) (by norm_num)
  have hspace : closure B ⊆ dr64Cube (n := n) 16 :=
    (closure_mono hB8).trans (dr64_closure_cube8_subset_cube16 (n := n))
  have hpointAll := dr64_step1_claim2_for_raw hn hp m L0 β S hL0 hβ hβ1 hS
    U hcontain w G hRaw hfrac
  have hcover := dr64TimeWindow_cover hSpos
  have hallN : ∀ N : ℕ,
      ∀ᵐ t ∂volume.restrict (dr64TimeWindow S N), ∀ j < m,
        ((L0/(2:ℝ)^j)/2 *
          (PParabolic.FunctionSpaces.spatialMeasure (Metric.ball (0:PParabolic.Space n) 4)).real
            {x | w (x,t) < L0/(2:ℝ)^(j+1)} ≤
          (8*(1+β⁻¹)*(n:ℝ)) *
            ∫ x in {x | L0/(2:ℝ)^(j+1) ≤ w (x,t) ∧
              w (x,t) < L0/(2:ℝ)^j}, ‖G (x,t)‖
                ∂PParabolic.FunctionSpaces.spatialMeasure (Metric.ball (0:PParabolic.Space n) 4)) := by
    intro N
    let a : ℝ := S/8 + S/(8*((N:ℝ)+1))
    let b : ℝ := S - S/(8*((N:ℝ)+1))
    have hbounds := dr64TimeWindow_bounds hSpos N
    have ha : 0 < a := by simpa [a] using hbounds.1
    have hab : a < b := by simpa [a,b] using hbounds.2.1
    have hb : b < S := by simpa [b] using hbounds.2.2
    have htime : Icc a b ⊆ Ioo (0:ℝ) S := by
      intro t ht
      exact ⟨lt_of_lt_of_le ha ht.1, lt_of_le_of_lt ht.2 hb⟩
    have hQ : closure B ×ˢ Icc a b ⊆ U := by
      intro z hz
      exact hcontain ⟨hspace hz.1, htime hz.2⟩
    let : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
      isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
    have hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p B a b w G :=
      hRaw.1.2.2 B hBopen hBcompact a b hab hQ
    have hGtMem : ∀ᵐ t ∂volume.restrict (Ioo a b),
        MemLp (fun x => G (x,t)) p.q (volume.restrict B) :=
      PParabolic.Analysis.Internal.ae_memLp_sections p hE.gradient_memLp
    have hWtMem : ∀ᵐ t ∂volume.restrict (Ioo a b),
        MemLp (fun x => w (x,t)) p.q (volume.restrict B) :=
      PParabolic.Analysis.Internal.ae_memLp_sections p hE.value_memLp
    have hzerAll : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ j < m,
        ∀ᵐ x ∂volume.restrict B,
          w (x,t) = (L0/(2:ℝ)^j)/2 → G (x,t) = 0 := by
      apply (ae_all_iff).2
      intro j
      by_cases hjm : j < m
      · filter_upwards [dr64_level_zero_sections hE hBopen hBbound
          ((L0/(2:ℝ)^j)/2)] with t hzt
        exact fun _ => hzt
      · exact Filter.Eventually.of_forall (fun t hj => False.elim (hjm hj))
    have hpointN : ∀ᵐ t ∂volume.restrict (dr64TimeWindow S N), ∀ j < m,
        ((L0/(2:ℝ)^j)/2 *
          (volume {x | x ∈ B ∧ w (x,t) ≤ (L0/(2:ℝ)^j)/2}).toReal ≤
          8*(1+β⁻¹) * ∑ i : Fin n,
            ∫ x in B,
              |if (L0/(2:ℝ)^j)/2 < w (x,t) ∧ w (x,t) < L0/(2:ℝ)^j then
                -G (x,t) i else 0|) := by
      have hNsub : dr64TimeWindow S N ⊆ Ioo (S/8) S := by
        intro t ht
        exact ⟨lt_trans (by linarith [hbounds.1]) ht.1,
          lt_trans ht.2 (by linarith [hbounds.2.2])⟩
      exact hpointAll.filter_mono
        (ae_mono (Measure.restrict_mono hNsub le_rfl))
    filter_upwards [hpointN, hGtMem, hWtMem, hzerAll]
      with t ht hGt hWt hzts
    have hGint : Integrable (fun x => G (x,t)) (volume.restrict B) :=
      hGt.integrable p.q_one_lt.le
    have hwA : AEMeasurable (fun x => w (x,t)) (volume.restrict B) := hWt.aemeasurable
    intro j hj
    let kj : ℝ := L0/(2:ℝ)^j
    have hkj : 0 ≤ kj := by dsimp [kj]; positivity
    have hlowNull : NullMeasurableSet {x | w (x,t) ≤ kj/2}
        (volume.restrict B) := by
      exact nullMeasurableSet_le hwA aemeasurable_const
    have hlowMeasure :
        volume {x | x ∈ B ∧ w (x,t) ≤ kj/2} =
          (volume.restrict B) {x | w (x,t) ≤ kj/2} := by
      rw [Measure.restrict_apply₀ hlowNull]
      congr 1
      ext x
      simp [and_comm]
    have hlowReal :
        (volume {x | x ∈ B ∧ w (x,t) ≤ kj/2}).toReal =
          ((volume.restrict B).real {x | w (x,t) ≤ kj/2}) := by
      simp [Measure.real_def, hlowMeasure]
    have hpnt : kj/2 * ((volume.restrict B).real {x | w (x,t) ≤ kj/2}) ≤
        8*(1+β⁻¹) * ∑ i : Fin n,
          ∫ x in B,
            |if kj/2 < w (x,t) ∧ w (x,t) < kj then -G (x,t) i else 0| := by
      simpa [kj, hlowReal] using ht j hj
    have hvect := dr64_slice_bound_vector (volume.restrict B) (fun x => w (x,t))
      (fun x => G (x,t)) kj (8*(1+β⁻¹)) hkj (by positivity) hpnt hwA hGint (hzts j hj)
    have hball : Metric.ball (0:PParabolic.Space n) 4 = B :=
      (dr64_coordinate_cube_eq_ball 4 (by norm_num)).symm
    have hnext : L0/(2:ℝ)^(j+1) = kj/2 := by
      rw [pow_succ]
      dsimp [kj]
      field_simp
    simpa [kj, B, PParabolic.FunctionSpaces.spatialMeasure, hball, hnext] using hvect
  have htime : ∀ᵐ t ∂volume.restrict (Ioo (S/8) S), ∀ j < m,
      ((L0/(2:ℝ)^j)/2 *
        (PParabolic.FunctionSpaces.spatialMeasure (Metric.ball (0:PParabolic.Space n) 4)).real
          {x | w (x,t) < L0/(2:ℝ)^(j+1)} ≤
        (8*(1+β⁻¹)*(n:ℝ)) *
          ∫ x in {x | L0/(2:ℝ)^(j+1) ≤ w (x,t) ∧
            w (x,t) < L0/(2:ℝ)^j}, ‖G (x,t)‖
              ∂PParabolic.FunctionSpaces.spatialMeasure (Metric.ball (0:PParabolic.Space n) 4)) := by
    rw [← hcover]
    exact (ae_restrict_iUnion_iff (dr64TimeWindow S) _).2 hallN
  exact htime

end Wiener

namespace Wiener

/-- A finite `ofReal` integral proves ordinary real integrability and recovers
the corresponding real integral estimate. -/
private theorem dr64_real_integrable_of_lintegral_bound {α : Type*}
    [MeasurableSpace α] (μ : Measure α) (f : α → ℝ)
    (hf : AEStronglyMeasurable f μ)
    (hf0 : ∀ᵐ x ∂μ, 0 ≤ f x) (B : ℝ) (hB : 0 ≤ B)
    (hbound : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal B) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ B := by
  have hfinite : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound
  have hfi : Integrable f μ :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.integrable_of_nonneg_lintegral_ne_top hf hf0 hfinite
  have hEq := ofReal_integral_eq_lintegral_ofReal hfi hf0
  rw [← hEq] at hbound
  exact ⟨hfi, (ENNReal.ofReal_le_ofReal_iff hB).mp hbound⟩

/-- Restrict a raw local energy representative to an open subdomain. -/
private theorem dr64_raw_energy_restrict_open {n : ℕ} {p : PParabolic.Exponent}
    {U V : Set (PParabolic.Space n × ℝ)} {w : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hVU : V ⊆ U)
    (hRaw : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U w G) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p V w G := by
  refine ⟨hRaw.1.mono_measure (Measure.restrict_mono hVU le_rfl),
    hRaw.2.1.mono_measure (Measure.restrict_mono hVU le_rfl), ?_⟩
  intro D hD hcompact a b hab hQ
  exact hRaw.2.2 D hD hcompact a b hab (hQ.trans hVU)

end Wiener

namespace Wiener

/-- For a nonnegative weak supersolution satisfying the positive-level fraction bound
(`hfrac`), the cutoff energy, fixed-gradient band Poincaré estimate, and
finite-band sum use one field `G` in the raw supersolution, every level
truncation, the slice bands, and the global low-set estimate. -/
private theorem dr64_step1_source_band_composition {n : ℕ} (hn : 1 ≤ n)
    {p : PParabolic.Exponent} (hp : 2 < p.val) (m : ℕ) (hm : 1 ≤ m)
    (L0 β S : ℝ) (hL0 : 0 < L0) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hS : S = 8*(L0/(2:ℝ)^m)^(2-p.val))
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (hcontain : {x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioo (0:ℝ) S ⊆ U)
    (w : PParabolic.Space n × ℝ → ℝ)
    (hw : PParabolic.IsWeakSupersolution p U w)
    (hnon : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
      {x : PParabolic.Space n | ∀ i, |x i| < 16} 0 S, 0 ≤ w z)
    (hfrac : ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) S),
      β*(volume {x : PParabolic.Space n | ∀ i, |x i| < 4}).toReal ≤
        (volume {x | (∀ i, |x i| < 4) ∧ L0 < w (x,t)}).toReal) :
    ∃ C : ℝ, 0 < C ∧
    ∃ (η : PParabolic.Space n → ℝ) (θ : ℝ → ℝ) (Lη Lθ : ℝ≥0),
      ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧
      tsupport η ⊆ {x : PParabolic.Space n | ∀ i, |x i| < 8} ∧
      (∀ x, η x ∈ Icc 0 1) ∧
      (∀ x ∈ closure {x : PParabolic.Space n | ∀ i, |x i| < 4}, η x=1) ∧
      LipschitzWith Lη η ∧
      (∀ x i, |fderiv ℝ η x (PParabolic.FunctionSpaces.Internal.basisVec i)| ≤ (Lη:ℝ)) ∧
      ContDiff ℝ (⊤ : ℕ∞) θ ∧ HasCompactSupport θ ∧
      tsupport θ ⊆ Ioo (1/16:ℝ) 2 ∧ (∀ t, θ t ∈ Icc 0 1) ∧
      (∀ t∈Icc (1/8:ℝ) 1, θ t=1) ∧ LipschitzWith Lθ θ ∧
      (∀ t, |deriv θ t| ≤ (Lθ:ℝ)) ∧
      ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.IsWeakSupersolutionWith p U w G ∧
        (∀ j ≤ m,
          (∀ᵐ t ∂volume.restrict (Ioo (S/8) S),
            PParabolic.FunctionSpaces.HasWeakGradientOn {x : PParabolic.Space n | ∀ i, |x i| < 4}
              (fun x => max (L0/(2:ℝ)^j - w (x,t)) 0)
              (fun x i => if w (x,t) < L0/(2:ℝ)^j then -G (x,t) i else 0)) ∧
          ((∫⁻ z in {x : PParabolic.Space n | ∀ i, |x i| < 4} ×ˢ Ioo (S/8) S,
            ENNReal.ofReal (‖if w z < L0/(2:ℝ)^j then -G z else 0‖^p.val)
              ∂volume ≤ ENNReal.ofReal
                (C*((L0/(2:ℝ)^j)^p.val*S+(L0/(2:ℝ)^j)^2))) ∧
           (∫⁻ z in {x : PParabolic.Space n | ∀ i, |x i| < 4} ×ˢ Ioo (S/8) S,
            ENNReal.ofReal (‖if w z < L0/(2:ℝ)^j then -G z else 0‖^p.val)
              ∂volume ≤ ENNReal.ofReal (C*(L0/(2:ℝ)^j)^p.val*S)))) ∧
        (∀ᵐ t ∂volume.restrict (Ioo (S/8) S), ∀ j < m,
          ((L0/(2:ℝ)^j)/2 *
            (volume {x : PParabolic.Space n | (∀ i, |x i| < 4) ∧
              w (x,t) ≤ (L0/(2:ℝ)^j)/2}).toReal ≤
            8*(1+β⁻¹) * ∑ i : Fin n,
              ∫ x in {x : PParabolic.Space n | ∀ i, |x i| < 4},
                |if (L0/(2:ℝ)^j)/2 < w (x,t) ∧ w (x,t) < L0/(2:ℝ)^j then
                  -G (x,t) i else 0|)) ∧
        (∀ j < m,
          Integrable (fun z => ‖(if w z < L0/(2:ℝ)^j then -G z else 0)‖ ^ p.val)
            (volume.restrict (PParabolic.spaceTimeCylinder
              (Metric.ball (0 : PParabolic.Space n) 4) (S/8) S)) ∧
          (∫ z, ‖(if w z < L0/(2:ℝ)^j then -G z else 0)‖ ^ p.val
            ∂volume.restrict (PParabolic.spaceTimeCylinder
              (Metric.ball (0 : PParabolic.Space n) 4) (S/8) S)) ≤
            (8*C/(7*(volume (Metric.ball (0 : PParabolic.Space n) 4)).toReal)) *
              (L0/(2:ℝ)^j)^p.val *
              (volume.restrict (PParabolic.spaceTimeCylinder
                (Metric.ball (0 : PParabolic.Space n) 4) (S/8) S)).real Set.univ) ∧
        (∀ j < m, ∀ᵐ t ∂volume.restrict (Ioo (S/8) S),
          ((L0/(2:ℝ)^j)/2) *
            (PParabolic.FunctionSpaces.spatialMeasure (Metric.ball (0 : PParabolic.Space n) 4)).real
              {x | w (x,t) < L0/(2:ℝ)^(j+1)} ≤
          (8*(1+β⁻¹)*(n:ℝ)) *
            ∫ x in {x | L0/(2:ℝ)^(j+1) ≤ w (x,t) ∧
              w (x,t) < L0/(2:ℝ)^j}, ‖G (x,t)‖
                ∂PParabolic.FunctionSpaces.spatialMeasure (Metric.ball (0:PParabolic.Space n) 4)) ∧
        (let r : ℝ := (p.val-1)/p.val
         let K : ℝ := (2*(8*(1+β⁻¹)*(n:ℝ)))^(p.val/(p.val-1)) *
            (8*C/(7*(volume (Metric.ball (0 : PParabolic.Space n) 4)).toReal))^(1/(p.val-1))
         let Cfinal : ℝ := (volume (Metric.ball (0 : PParabolic.Space n) 4)).toReal *
            (1+(K*2)^r)
         (volume.restrict
           (PParabolic.spaceTimeCylinder (Metric.ball (0 : PParabolic.Space n) 4) (S/8) S)).real
           {z | w z ≤ L0/(2:ℝ)^m} ≤ Cfinal*S*(m:ℝ)^(-r)) ∧
        (∃ νb : ℝ, 0 < νb ∧ νb < 1 ∧
          let r : ℝ := (p.val-1)/p.val
          let K : ℝ := (2*(8*(1+β⁻¹)*(n:ℝ)))^(p.val/(p.val-1)) *
            (8*C/(7*(volume (Metric.ball (0 : PParabolic.Space n) 4)).toReal))^(1/(p.val-1))
          let Cfinal : ℝ := (volume (Metric.ball (0 : PParabolic.Space n) 4)).toReal * (1+(K*2)^r)
          let hh : ℝ := min (1/4:ℝ) (4^(-1/p.val))
          let Vsmall : ℝ := (2*hh)^n*hh^p.val
          (8*Cfinal*(m:ℝ)^(-r) < νb*Vsmall) →
          let τ : ℝ := (L0/(2:ℝ)^m)^(2-p.val)
          let F : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ :=
            PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0:PParabolic.Space n) 0 1 τ
          let z : PParabolic.Space n × ℝ → ℝ :=
            PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue 0 0 1 τ (L0/(2:ℝ)^m) w
          let U' : Set (PParabolic.Space n × ℝ) := F ⁻¹' U
          (PParabolic.IsWeakSupersolutionWith p U w G ∧
            PParabolic.IsWeakSupersolutionWith p U' z
              (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient 0 0 1 τ (L0/(2:ℝ)^m) G) ∧
            PParabolic.IsWeakSupersolution p U' z) ∧
          (∀ᵐ y ∂volume.restrict
            ({x : PParabolic.Space n | ∀ i, |x i| < 4} ×ˢ Ioo (1:ℝ) 8), 0 ≤ z y) ∧
          volume {y : PParabolic.Space n × ℝ |
            y ∈ PParabolic.spaceTimeCylinder (Metric.ball (0:PParabolic.Space n) 4) 1 8 ∧ z y ≤ 1} ≤
            ENNReal.ofReal (8*Cfinal*(m:ℝ)^(-r)) ∧
          ∃ I : Set {q : PParabolic.Space n × ℝ // q ∈ PParabolic.Regularity.Internal.dr64ReceiverTarget n}, I.Countable ∧
            PParabolic.Regularity.Internal.dr64ReceiverTarget n ⊆
              ⋃ q : PParabolic.Space n × ℝ, ⋃ hq : q ∈ PParabolic.Regularity.Internal.dr64ReceiverTarget n,
                ⋃ _hqI : (⟨q,hq⟩ ∈ I), PParabolic.Regularity.Internal.dr64ReceiverRegion p ⟨q,hq⟩ ∧
            (∀ q ∈ I,
              closure (PParabolic.Regularity.Internal.dr64ReceiverLargeRegion p q) ⊆ U' ∧
              (∀ᵐ y ∂volume.restrict (PParabolic.Regularity.Internal.dr64ReceiverLargeRegion p q), 0 ≤ z y) ∧
              volume (PParabolic.Regularity.Internal.dr64ReceiverLargeRegion p q) = ENNReal.ofReal Vsmall ∧
              volume (PParabolic.Regularity.Internal.dr64ReceiverLargeRegion p q ∩ {y | z y ≤ 1}) ≤
                ENNReal.ofReal νb * volume (PParabolic.Regularity.Internal.dr64ReceiverLargeRegion p q) ∧
              ∀ᵐ y ∂volume.restrict (PParabolic.Regularity.Internal.dr64ReceiverRegion p q), (1/2:ℝ) ≤ z y) ∧
            (∀ᵐ y ∂volume.restrict (PParabolic.Regularity.Internal.dr64ReceiverTarget n), (1/2:ℝ) ≤ z y) ∧
            ∀ᵐ y ∂volume.restrict
              ({x : PParabolic.Space n | ∀ i, |x i| < 2} ×ˢ Ioo (3*S/4) S),
              (L0/(2:ℝ)^m)/2 ≤ w y) := by
  obtain ⟨C,hC,hcommon⟩ := dr64_step1_common_gradient_claims12
    hn hp m L0 β S hm hL0 hβ hβ1 hS U hU hcontain w hw hnon hfrac
  rcases hcommon with ⟨η,θ,Lη,Lθ,hη,hcη,hsη,hη01,hηone,hηlip,hηderiv,
      hθ,hcθ,hsθ,hθ01,hθone,hθlip,hθderiv,G,hRaw,hBands,hpoint⟩
  let D : Set (PParabolic.Space n) := Metric.ball (0 : PParabolic.Space n) 4
  have hballCube : dr64Cube (n := n) 4 = D := by
    dsimp [D]
    exact dr64_coordinate_cube_eq_ball 4 (by norm_num)
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder D (S/8) S
  let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict Q
  let H : ℝ := 8*(1+β⁻¹)*(n:ℝ)
  let E : ℝ := 8*C/(7*(volume D).toReal)
  have hSpos : 0 < S := by rw [hS]; positivity
  have hVposENN : 0 < volume D := Metric.measure_ball_pos volume 0 (by norm_num)
  have hVtop : volume D ≠ ∞ := (Metric.isBounded_ball : Bornology.IsBounded D).measure_lt_top.ne
  have hVpos : 0 < (volume D).toReal := ENNReal.toReal_pos hVposENN.ne' hVtop
  have hCpos : 0 < C := hC
  have hH : 0 < H := by dsimp [H]; positivity
  have hE : 0 < E := by dsimp [E]; positivity
  have hRawQ : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Q w G := by
    apply dr64_raw_energy_restrict_open ?_ hRaw.1
    intro z hz
    change z.1 ∈ D ∧ z.2 ∈ Ioo (S/8) S at hz
    have hx : z.1 ∈ dr64Cube (n := n) 4 := hballCube.symm ▸ hz.1
    exact hcontain ⟨by intro i; exact lt_trans (hx i) (by norm_num : (4:ℝ)<16),
      ⟨by linarith [hz.2.1], hz.2.2⟩⟩
  have hmuCylinder : μ = PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D (S/8) S := by
    dsimp [μ,Q,PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,PParabolic.spaceTimeCylinder]
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hmuMass : μ.real Set.univ = (volume D).toReal * S * (7/8:ℝ) := by
    rw [Measure.real, hmuCylinder, dr64_cylinderMeasure_univ]
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith [hSpos] : 0 ≤ S-S/8)]
    ring
  have hrawNonneg : ∀ᵐ z ∂μ, 0 ≤ w z := by
    have hbigEq : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
        {x : PParabolic.Space n | ∀ i, |x i| < 16} 0 S =
        volume.restrict ({x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioo (0:ℝ) S) := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
    have hbig : ∀ᵐ z ∂volume.restrict
        ({x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioo (0:ℝ) S), 0 ≤ w z := by
      simpa [hbigEq] using hnon
    have hQsub : Q ⊆ {x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioo (0:ℝ) S := by
      intro z hz
      change z.1 ∈ D ∧ z.2 ∈ Ioo (S/8) S at hz
      have hx : z.1 ∈ dr64Cube (n := n) 4 := hballCube.symm ▸ hz.1
      exact ⟨by
        intro i
        exact lt_trans (hx i) (by norm_num : (4:ℝ)<16),
        ⟨by
          have h0 : (0:ℝ) < S/8 := by linarith
          exact lt_trans h0 hz.2.1,
          hz.2.2⟩⟩
    exact hbig.filter_mono (ae_mono (Measure.restrict_mono hQsub le_rfl))
  have hBandVector := dr64_claim2_to_vector_bands hn hp m L0 β S hL0 hβ hβ1 hS
    U hcontain w G hRaw hfrac
  have hSlice : ∀ j < m, ∀ᵐ t ∂volume.restrict (Ioo (S/8) S),
      ((L0/(2:ℝ)^j)/2) * (PParabolic.FunctionSpaces.spatialMeasure D).real
          {x | w (x,t) < L0/(2:ℝ)^(j+1)} ≤
        H * ∫ x in {x | L0/(2:ℝ)^(j+1) ≤ w (x,t) ∧
            w (x,t) < L0/(2:ℝ)^j}, ‖G (x,t)‖ ∂PParabolic.FunctionSpaces.spatialMeasure D := by
    intro j hj
    filter_upwards [hBandVector] with t ht
    exact ht j hj
  have hEnergy : ∀ j < m,
      Integrable (fun z => ‖(if w z < L0/(2:ℝ)^j then -G z else 0)‖ ^ p.val) μ ∧
      (∫ z, ‖(if w z < L0/(2:ℝ)^j then -G z else 0)‖ ^ p.val ∂μ) ≤
        E*(L0/(2:ℝ)^j)^p.val*μ.real Set.univ := by
    intro j hj
    let kj : ℝ := L0/(2:ℝ)^j
    let f : PParabolic.Space n × ℝ → ℝ := fun z => ‖(if w z < kj then -G z else 0)‖ ^ p.val
    let wM : PParabolic.Space n × ℝ → ℝ := AEMeasurable.mk w hRawQ.1.aemeasurable
    let GM : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := AEMeasurable.mk G hRawQ.2.1.aemeasurable
    have hwM : Measurable wM := hRawQ.1.aemeasurable.measurable_mk
    have hGM : Measurable GM := hRawQ.2.1.aemeasurable.measurable_mk
    let gM : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => if wM z < kj then -GM z else 0
    have hset : MeasurableSet {z | wM z < kj} := measurableSet_lt hwM measurable_const
    have hgM : Measurable gM := by
      dsimp [gM]
      exact Measurable.ite hset hGM.neg measurable_const
    have hfM : Measurable (fun z => ‖gM z‖ ^ p.val) := by fun_prop
    have hf : AEStronglyMeasurable f μ := by
      apply hfM.aestronglyMeasurable.congr
      filter_upwards [hRawQ.1.aemeasurable.ae_eq_mk,
        hRawQ.2.1.aemeasurable.ae_eq_mk] with z hwz hGz
      simp [f,kj,gM,wM,GM,hwz,hGz]
    have hf0 : ∀ᵐ z ∂μ, 0 ≤ f z := by
      filter_upwards with z
      positivity
    rcases hBands j (Nat.le_of_lt hj) with ⟨_,hbound1,hbound2⟩
    have hbound : (∫⁻ z, ENNReal.ofReal (f z) ∂μ) ≤
        ENNReal.ofReal (C*kj^p.val*S) := by
      simpa [f,kj,μ,Q,PParabolic.spaceTimeCylinder,dr64Cube,
        dr64_coordinate_cube_eq_ball 4 (by norm_num)] using hbound2
    have hμfinite : μ Set.univ ≠ ∞ := by
      simpa [μ,Q,Measure.restrict_apply_univ] using
        (Metric.isBounded_ball.prod (Metric.isBounded_Ioo (S/8) S)).measure_lt_top.ne
    have hmassnonneg : 0 ≤ μ.real Set.univ := ENNReal.toReal_nonneg
    have hEeq : E*kj^p.val*μ.real Set.univ = C*kj^p.val*S := by
      dsimp [E]
      rw [hmuMass]
      have hV : (volume D).toReal ≠ 0 := ne_of_gt hVpos
      field_simp
    have hBnon : 0 ≤ E*kj^p.val*μ.real Set.univ := by positivity
    have hreal := dr64_real_integrable_of_lintegral_bound μ f hf hf0
      (E*kj^p.val*μ.real Set.univ) hBnon (by simpa [hEeq] using hbound)
    exact hreal
  have hboundVector := PParabolic.Regularity.Internal.dr64_step1_claim3c_displayed_bound hn hp m hm L0 H E S
    hL0 hH hE hS w G hRawQ hrawNonneg hSlice hEnergy
  refine ⟨C,hC,η,θ,Lη,Lθ,hη,hcη,hsη,hη01,hηone,hηlip,hηderiv,
    hθ,hcθ,hsθ,hθ01,hθone,hθlip,hθderiv,G,hRaw,?_,?_,hEnergy,hSlice,?_,?_⟩
  · intro j hj
    rcases hBands j hj with ⟨ha,hb,hc⟩
    exact ⟨ha,hb,hc⟩
  · exact hpoint
  · simpa [D,H,E] using hboundVector
  · obtain ⟨νb,hνb,hνb1,hReceiver⟩ := dr64_step1_claim5_receiver_cover hn p hp
    refine ⟨νb,hνb,hνb1,?_⟩
    dsimp only
    intro hsmall
    let k : ℝ := L0/(2:ℝ)^m
    let r : ℝ := (p.val-1)/p.val
    let K : ℝ := (2*H)^(p.val/(p.val-1))*E^(1/(p.val-1))
    let Cfinal : ℝ := (volume D).toReal*(1+(K*2)^r)
    let hh : ℝ := min (1/4:ℝ) (4^(-1/p.val))
    let Vsmall : ℝ := (2*hh)^n*hh^p.val
    let τ : ℝ := k^(2-p.val)
    let F : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ :=
      PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0:PParabolic.Space n) 0 1 τ
    let z : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue 0 0 1 τ k w
    let U' : Set (PParabolic.Space n × ℝ) := F ⁻¹' U
    let Q' : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder D 1 8
    have hk : 0 < k := by dsimp [k]; positivity
    have hτ : 0 < τ := Real.rpow_pos_of_pos hk _
    have hSscaled : S = 8*τ := by
      dsimp [τ,k]
      rw [hS]
    have hVsmall : 0 < Vsmall := by dsimp [Vsmall,hh]; positivity
    have hCfinalPos : 0 < Cfinal := by dsimp [Cfinal,K,r,H,E]; positivity
    have hQmeas : MeasurableSet Q := by
      dsimp [Q,PParabolic.spaceTimeCylinder]
      exact measurableSet_ball.prod measurableSet_Ioo
    have hQfinite : volume Q ≠ ∞ := by
      dsimp [Q,PParabolic.spaceTimeCylinder]
      exact (Metric.isBounded_ball.prod (Metric.isBounded_Ioo (S/8) S)).measure_lt_top.ne
    have hW : AEStronglyMeasurable w μ := hRawQ.1
    have hlowReal : μ.real {y | w y ≤ k} ≤ Cfinal*S*(m:ℝ)^(-r) := by
      simpa [μ,Q,k,r,Cfinal,K,H,E,D] using hboundVector
    have hlowVolume : volume {y : PParabolic.Space n × ℝ | y ∈ Q ∧ w y ≤ k} ≤
        ENNReal.ofReal (Cfinal*S*(m:ℝ)^(-r)) := by
      have hB : 0 ≤ Cfinal*S*(m:ℝ)^(-r) := by positivity
      exact dr64_restricted_real_bound_to_volume volume Q hQmeas hQfinite w k
        (Cfinal*S*(m:ℝ)^(-r)) hW hB hlowReal
    have hscaled := dr64_step1_scale_fixed_raw p k hk U w G hRaw
    have hfloor := dr64_step1_claim4_floor_transport p k S hk
      (by simpa [k] using hS) w hnon
    have hlow := dr64_step1_claim4_lowset_transport p k S Cfinal m w hk
      (by simpa [k] using hS) hlowVolume
    have hU' : IsOpen U' := by
      dsimp [U',F]
      exact hU.preimage (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph
        (0:PParabolic.Space n) 0 (by norm_num) hτ).continuous_toFun
    have hbig : {y : PParabolic.Space n × ℝ | (∀ i, |y.1 i| < 4) ∧ y.2 ∈ Ioo (1:ℝ) 8} ⊆ U' := by
      intro y hy
      change F y ∈ U
      apply hcontain
      refine ⟨?_,?_⟩
      · intro i
        change |(0+(1:ℝ)•y.1) i| < 16
        simpa [PParabolic.Equation.LocalEnergy.Scaling.affineSpace] using
          (lt_trans (hy.1 i) (by norm_num : (4:ℝ)<16))
      · change PParabolic.Equation.LocalEnergy.Scaling.affineTime 0 τ y.2 ∈ Ioo (0:ℝ) S
        change 0 < 0+τ*y.2 ∧ 0+τ*y.2 < S
        simp only [zero_add]
        constructor
        · exact mul_pos hτ (by linarith [hy.2.1])
        · rw [hSscaled]
          nlinarith [mul_lt_mul_of_pos_left hy.2.2 hτ]
    have hsmallB : volume
        ({y : PParabolic.Space n × ℝ | (∀ i, |y.1 i| < 4) ∧ y.2 ∈ Ioo (1:ℝ) 8} ∩
          {y | z y ≤ 1}) ≤ ENNReal.ofReal (νb*Vsmall) := by
      have hlow : volume {y : PParabolic.Space n × ℝ |
          y ∈ PParabolic.spaceTimeCylinder D 1 8 ∧ z y ≤ 1} ≤
            ENNReal.ofReal (8*Cfinal*(m:ℝ)^(-r)) := by
        simpa [k,r,Cfinal,H,E,D] using hlow
      let B4 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 4}
      let B : Set (PParabolic.Space n × ℝ) := B4 ×ˢ Ioo (1:ℝ) 8
      have hBall : Metric.ball (0:PParabolic.Space n) 4 = B4 :=
        (dr64_coordinate_cube_eq_ball 4 (by norm_num)).symm
      have hset : {y : PParabolic.Space n × ℝ |
          y ∈ PParabolic.spaceTimeCylinder D 1 8 ∧ z y ≤ 1} =
          {y : PParabolic.Space n × ℝ | (∀ i, |y.1 i| < 4) ∧ y.2 ∈ Ioo (1:ℝ) 8} ∩
            {y | z y ≤ 1} := by
        ext y
        simp [D,B4,PParabolic.spaceTimeCylinder,hBall]
      calc
        volume ({y : PParabolic.Space n × ℝ | (∀ i, |y.1 i| < 4) ∧
            y.2 ∈ Ioo (1:ℝ) 8} ∩ {y | z y ≤ 1}) =
            volume {y : PParabolic.Space n × ℝ |
              y ∈ PParabolic.spaceTimeCylinder D 1 8 ∧ z y ≤ 1} :=
          congrArg volume hset.symm
        _ ≤ ENNReal.ofReal (νb*Vsmall) :=
          hlow.trans (ENNReal.ofReal_le_ofReal (le_of_lt hsmall))
    let B4 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 4}
    let B : Set (PParabolic.Space n × ℝ) := B4 ×ˢ Ioo (1:ℝ) 8
    have hBset : B = {y : PParabolic.Space n × ℝ |
        (∀ i, |y.1 i| < 4) ∧ y.2 ∈ Ioo (1:ℝ) 8} := by
      ext y
      simp [B,B4]
    have hfloor' : ∀ᵐ y ∂volume.restrict
        {y : PParabolic.Space n × ℝ | (∀ i, |y.1 i| < 4) ∧ y.2 ∈ Ioo (1:ℝ) 8}, 0 ≤ z y := by
      rw [← hBset]
      simpa [z,τ,k] using hfloor
    obtain ⟨I,hI,hcov,hlocal,hscaledAE⟩ :=
      hReceiver U' hU' hbig z hscaled.2 hfloor' hsmallB
    have hphysical := dr64_step1_claim5_rescale_lower_bound p k S hk
      (by simpa [k] using hS) w hscaledAE
    exact ⟨⟨hRaw,hscaled.1,hscaled.2⟩, hfloor, hlow, I, hI, hcov, hlocal,
      hscaledAE, hphysical⟩

end Wiener


namespace Wiener

/-- The finite-band estimate with a fixed cutoff-energy constant and the same
raw gradient as the source supersolution. -/
private theorem dr64_step1_lowset_from_fixed_band_data {n : ℕ} (hn : 1 ≤ n)
    {p : PParabolic.Exponent} (hp : 2 < p.val) (m : ℕ) (hm : 1 ≤ m)
    (L0 β S C : ℝ) (hL0 : 0 < L0) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hC : 0 < C) (hS : S = 8*(L0/(2:ℝ)^m)^(2-p.val))
    (U : Set (PParabolic.Space n × ℝ))
    (hcontain : {x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioo (0:ℝ) S ⊆ U)
    (w : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hRaw : PParabolic.IsWeakSupersolutionWith p U w G)
    (hnon : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
      {x : PParabolic.Space n | ∀ i, |x i| < 16} 0 S, 0 ≤ w z)
    (hfrac : ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) S),
      β*(volume {x : PParabolic.Space n | ∀ i, |x i| < 4}).toReal ≤
        (volume {x | (∀ i, |x i| < 4) ∧ L0 < w (x,t)}).toReal)
    (hBandEnergy : ∀ j ≤ m,
      (∫⁻ z in {x : PParabolic.Space n | ∀ i, |x i| < 4} ×ˢ Ioo (S/8) S,
        ENNReal.ofReal (‖if w z < L0/(2:ℝ)^j then -G z else 0‖^p.val)
          ∂volume ≤ ENNReal.ofReal (C*(L0/(2:ℝ)^j)^p.val*S))) :
    let r : ℝ := (p.val-1)/p.val
    let K : ℝ := (2*(8*(1+β⁻¹)*(n:ℝ)))^(p.val/(p.val-1)) *
      (8*C/(7*(volume (Metric.ball (0 : PParabolic.Space n) 4)).toReal))^(1/(p.val-1))
    let Cfinal : ℝ := (volume (Metric.ball (0 : PParabolic.Space n) 4)).toReal * (1+(K*2)^r)
    (volume.restrict (PParabolic.spaceTimeCylinder (Metric.ball (0 : PParabolic.Space n) 4) (S/8) S)).real
      {z | w z ≤ L0/(2:ℝ)^m} ≤ Cfinal*S*(m:ℝ)^(-r) := by
  let D : Set (PParabolic.Space n) := Metric.ball (0 : PParabolic.Space n) 4
  have hballCube : dr64Cube (n := n) 4 = D := by
    dsimp [D]
    exact dr64_coordinate_cube_eq_ball 4 (by norm_num)
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder D (S/8) S
  let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict Q
  let H : ℝ := 8*(1+β⁻¹)*(n:ℝ)
  let E : ℝ := 8*C/(7*(volume D).toReal)
  have hSpos : 0 < S := by rw [hS]; positivity
  have hVposENN : 0 < volume D := Metric.measure_ball_pos volume 0 (by norm_num)
  have hVtop : volume D ≠ ∞ := (Metric.isBounded_ball : Bornology.IsBounded D).measure_lt_top.ne
  have hVpos : 0 < (volume D).toReal := ENNReal.toReal_pos hVposENN.ne' hVtop
  have hCpos : 0 < C := hC
  have hH : 0 < H := by dsimp [H]; positivity
  have hE : 0 < E := by dsimp [E]; positivity
  have hRawQ : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Q w G := by
    apply dr64_raw_energy_restrict_open ?_ hRaw.1
    intro z hz
    change z.1 ∈ D ∧ z.2 ∈ Ioo (S/8) S at hz
    have hx : z.1 ∈ dr64Cube (n := n) 4 := hballCube.symm ▸ hz.1
    exact hcontain ⟨by intro i; exact lt_trans (hx i) (by norm_num : (4:ℝ)<16),
      ⟨by linarith [hz.2.1], hz.2.2⟩⟩
  have hmuCylinder : μ = PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D (S/8) S := by
    dsimp [μ,Q,PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,PParabolic.spaceTimeCylinder]
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hmuMass : μ.real Set.univ = (volume D).toReal * S * (7/8:ℝ) := by
    rw [Measure.real, hmuCylinder, dr64_cylinderMeasure_univ]
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith [hSpos] : 0 ≤ S-S/8)]
    ring
  have hrawNonneg : ∀ᵐ z ∂μ, 0 ≤ w z := by
    have hbigEq : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
        {x : PParabolic.Space n | ∀ i, |x i| < 16} 0 S =
        volume.restrict ({x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioo (0:ℝ) S) := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
    have hbig : ∀ᵐ z ∂volume.restrict
        ({x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioo (0:ℝ) S), 0 ≤ w z := by
      simpa [hbigEq] using hnon
    have hQsub : Q ⊆ {x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioo (0:ℝ) S := by
      intro z hz
      change z.1 ∈ D ∧ z.2 ∈ Ioo (S/8) S at hz
      have hx : z.1 ∈ dr64Cube (n := n) 4 := hballCube.symm ▸ hz.1
      exact ⟨by
        intro i
        exact lt_trans (hx i) (by norm_num : (4:ℝ)<16),
        ⟨by
          have h0 : (0:ℝ) < S/8 := by linarith
          exact lt_trans h0 hz.2.1,
          hz.2.2⟩⟩
    exact hbig.filter_mono (ae_mono (Measure.restrict_mono hQsub le_rfl))
  have hBandVector := dr64_claim2_to_vector_bands hn hp m L0 β S hL0 hβ hβ1 hS
    U hcontain w G hRaw hfrac
  have hSlice : ∀ j < m, ∀ᵐ t ∂volume.restrict (Ioo (S/8) S),
      ((L0/(2:ℝ)^j)/2) * (PParabolic.FunctionSpaces.spatialMeasure D).real
          {x | w (x,t) < L0/(2:ℝ)^(j+1)} ≤
        H * ∫ x in {x | L0/(2:ℝ)^(j+1) ≤ w (x,t) ∧
            w (x,t) < L0/(2:ℝ)^j}, ‖G (x,t)‖ ∂PParabolic.FunctionSpaces.spatialMeasure D := by
    intro j hj
    filter_upwards [hBandVector] with t ht
    exact ht j hj
  have hEnergy : ∀ j < m,
      Integrable (fun z => ‖(if w z < L0/(2:ℝ)^j then -G z else 0)‖ ^ p.val) μ ∧
      (∫ z, ‖(if w z < L0/(2:ℝ)^j then -G z else 0)‖ ^ p.val ∂μ) ≤
        E*(L0/(2:ℝ)^j)^p.val*μ.real Set.univ := by
    intro j hj
    let kj : ℝ := L0/(2:ℝ)^j
    let f : PParabolic.Space n × ℝ → ℝ := fun z => ‖(if w z < kj then -G z else 0)‖ ^ p.val
    let wM : PParabolic.Space n × ℝ → ℝ := AEMeasurable.mk w hRawQ.1.aemeasurable
    let GM : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := AEMeasurable.mk G hRawQ.2.1.aemeasurable
    have hwM : Measurable wM := hRawQ.1.aemeasurable.measurable_mk
    have hGM : Measurable GM := hRawQ.2.1.aemeasurable.measurable_mk
    let gM : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => if wM z < kj then -GM z else 0
    have hset : MeasurableSet {z | wM z < kj} := measurableSet_lt hwM measurable_const
    have hgM : Measurable gM := by
      dsimp [gM]
      exact Measurable.ite hset hGM.neg measurable_const
    have hfM : Measurable (fun z => ‖gM z‖ ^ p.val) := by fun_prop
    have hf : AEStronglyMeasurable f μ := by
      apply hfM.aestronglyMeasurable.congr
      filter_upwards [hRawQ.1.aemeasurable.ae_eq_mk,
        hRawQ.2.1.aemeasurable.ae_eq_mk] with z hwz hGz
      simp [f,kj,gM,wM,GM,hwz,hGz]
    have hf0 : ∀ᵐ z ∂μ, 0 ≤ f z := by
      filter_upwards with z
      positivity
    have hbound2 := hBandEnergy j (Nat.le_of_lt hj)
    have hbound : (∫⁻ z, ENNReal.ofReal (f z) ∂μ) ≤
        ENNReal.ofReal (C*kj^p.val*S) := by
      simpa [f,kj,μ,Q,PParabolic.spaceTimeCylinder,dr64Cube,
        dr64_coordinate_cube_eq_ball 4 (by norm_num)] using hbound2
    have hμfinite : μ Set.univ ≠ ∞ := by
      simpa [μ,Q,Measure.restrict_apply_univ] using
        (Metric.isBounded_ball.prod (Metric.isBounded_Ioo (S/8) S)).measure_lt_top.ne
    have hmassnonneg : 0 ≤ μ.real Set.univ := ENNReal.toReal_nonneg
    have hEeq : E*kj^p.val*μ.real Set.univ = C*kj^p.val*S := by
      dsimp [E]
      rw [hmuMass]
      have hV : (volume D).toReal ≠ 0 := ne_of_gt hVpos
      field_simp
    have hBnon : 0 ≤ E*kj^p.val*μ.real Set.univ := by positivity
    have hreal := dr64_real_integrable_of_lintegral_bound μ f hf hf0
      (E*kj^p.val*μ.real Set.univ) hBnon (by simpa [hEeq] using hbound)
    exact hreal
  have hboundVector := PParabolic.Regularity.Internal.dr64_step1_claim3c_displayed_bound hn hp m hm L0 H E S
    hL0 hH hE hS w G hRawQ hrawNonneg hSlice hEnergy
  simpa [D,H,E] using hboundVector

end Wiener

namespace Wiener

/-- For nonnegative weak supersolutions satisfying the stated positive-level fraction
bound, a source-dependent scale threshold works for every larger finite band
count, with the same gradient in the cutoff energy, band sum, intrinsic
pullback, and receiver cover. -/
private theorem dr64_parent_fixed_fraction {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (L0 β : ℝ)
    (hL0 : 0 < L0) (hβ : 0 < β) (hβ1 : β ≤ 1) :
    ∃ m0 : ℕ, 1 ≤ m0 ∧
      ∀ m : ℕ, m0 ≤ m →
        ∃ k S : ℝ, k = L0/(2:ℝ)^m ∧ S = 8*k^(2-p.val) ∧
          0 < k ∧ 0 < S ∧
          ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
            {x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioo (0:ℝ) S ⊆ U →
            ∀ (w : PParabolic.Space n × ℝ → ℝ),
              PParabolic.IsWeakSupersolution p U w →
              (∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
                {x : PParabolic.Space n | ∀ i, |x i| < 16} 0 S, 0 ≤ w z) →
              (∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) S),
                β*(volume {x : PParabolic.Space n | ∀ i, |x i| < 4}).toReal ≤
                  (volume {x | (∀ i, |x i| < 4) ∧ L0 < w (x,t)}).toReal) →
              ∀ᵐ z ∂volume.restrict
                ({x : PParabolic.Space n | ∀ i, |x i| < 2} ×ˢ Ioo (3*S/4) S),
                k/2 ≤ w z := by
  obtain ⟨C,hC,hCspec⟩ := PParabolic.Regularity.Internal.dr64_step1_claim1 hn p hp
  obtain ⟨νb,hνb,hνb1,hReceiver⟩ := dr64_step1_claim5_receiver_cover hn p hp
  let D : Set (PParabolic.Space n) := Metric.ball (0:PParabolic.Space n) 4
  let H : ℝ := 8*(1+β⁻¹)*(n:ℝ)
  let E : ℝ := 8*C/(7*(volume D).toReal)
  let r : ℝ := (p.val-1)/p.val
  let K : ℝ := (2*H)^(p.val/(p.val-1))*E^(1/(p.val-1))
  let Cfinal : ℝ := (volume D).toReal*(1+(K*2)^r)
  let hh : ℝ := min (1/4:ℝ) (4^(-1/p.val))
  let Vsmall : ℝ := (2*hh)^n*hh^p.val
  let target : ℝ := νb*Vsmall
  have hVposENN : 0 < volume D := Metric.measure_ball_pos volume 0 (by norm_num)
  have hVtop : volume D ≠ ∞ := (Metric.isBounded_ball : Bornology.IsBounded D).measure_lt_top.ne
  have hVpos : 0 < (volume D).toReal := ENNReal.toReal_pos hVposENN.ne' hVtop
  have hH : 0 < H := by dsimp [H]; positivity
  have hE : 0 < E := by dsimp [E]; positivity
  have hr : 0 < r := by
    dsimp [r]
    have hp1 : 1 < p.val := lt_trans (by norm_num) hp
    exact div_pos (by linarith) (by linarith)
  have hK : 0 < K := by dsimp [K]; positivity
  have hCfinal : 0 < Cfinal := by dsimp [Cfinal]; positivity
  have hhh : 0 < hh := by dsimp [hh]; positivity
  have hVsmall : 0 < Vsmall := by dsimp [Vsmall]; positivity
  have htarget : 0 < target := by dsimp [target]; positivity
  have hcoeff : 0 < 8*Cfinal := by positivity
  have hpowTendsto : Tendsto (fun m : ℕ => (m:ℝ)^(-r)) atTop (𝓝 (0:ℝ)) :=
    (tendsto_rpow_neg_atTop hr).comp tendsto_natCast_atTop_atTop
  have hsmallEventually : ∀ᶠ m : ℕ in atTop,
      (m:ℝ)^(-r) < target/(8*Cfinal) := by
    have hI : Iio (target/(8*Cfinal)) ∈ 𝓝 (0:ℝ) :=
      Iio_mem_nhds (by positivity : (0:ℝ) < target/(8*Cfinal))
    exact hpowTendsto.eventually hI
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp hsmallEventually
  let m0 : ℕ := max N 1
  have hm0 : 1 ≤ m0 := le_max_right N 1
  refine ⟨m0,hm0,?_⟩
  intro m hm
  let k : ℝ := L0/(2:ℝ)^m
  let S : ℝ := 8*k^(2-p.val)
  have hm1 : 1 ≤ m := le_trans hm0 hm
  have hk : 0 < k := by dsimp [k]; positivity
  have hS : S = 8*k^(2-p.val) := rfl
  have hSsource : S = 8*(L0/(2:ℝ)^m)^(2-p.val) := by rfl
  have hSpos : 0 < S := by rw [hSsource]; positivity
  have hsmallPower : 8*Cfinal*(m:ℝ)^(-r) < target := by
    have hmN : N ≤ m := le_trans (le_max_left N 1) hm
    have hpow := hN m hmN
    have hmul := mul_lt_mul_of_pos_left hpow hcoeff
    have hcoeffid : 8*Cfinal*(target/(8*Cfinal)) = target := by field_simp
    nlinarith
  refine ⟨k,S,rfl,hS,hk,hSpos,?_⟩
  intro U hU hcontain w hw hnon hfrac
  obtain ⟨η,θ,Lη,Lθ,hη,hcη,hsη,hη01,hηone,hηlip,hηderiv,
      hθ,hcθ,hsθ,hθ01,hθone,hθlip,hθderiv,hdata⟩ :=
    hCspec m hm1 L0 hL0 S hSsource
  obtain ⟨G,hRaw,hBands⟩ := hdata U hU hcontain w hw hnon
  have hBandEnergy : ∀ j ≤ m,
      (∫⁻ z in {x : PParabolic.Space n | ∀ i, |x i| < 4} ×ˢ Ioo (S/8) S,
        ENNReal.ofReal (‖if w z < L0/(2:ℝ)^j then -G z else 0‖^p.val)
          ∂volume ≤ ENNReal.ofReal (C*(L0/(2:ℝ)^j)^p.val*S)) := by
    intro j hj
    exact (hBands j hj).2.2
  have hlowReal := dr64_step1_lowset_from_fixed_band_data hn hp m hm1
    L0 β S C hL0 hβ hβ1 hC hSsource U hcontain w G hRaw hnon hfrac hBandEnergy
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder D (S/8) S
  have hQU : Q ⊆ U := by
    intro z hz
    change z.1 ∈ D ∧ z.2 ∈ Ioo (S/8) S at hz
    have hballCube : dr64Cube (n := n) 4 = D := by
      dsimp [D]; exact dr64_coordinate_cube_eq_ball 4 (by norm_num)
    have hx : z.1 ∈ dr64Cube (n := n) 4 := hballCube.symm ▸ hz.1
    have hSpos : 0 < S := by rw [hSsource]; positivity
    exact hcontain ⟨by intro i; exact lt_trans (hx i) (by norm_num : (4:ℝ)<16),
      ⟨lt_trans (by linarith : (0:ℝ) < S/8) hz.2.1, hz.2.2⟩⟩
  have hW : AEStronglyMeasurable w (volume.restrict Q) :=
    hRaw.1.1.mono_measure (Measure.restrict_mono hQU le_rfl)
  have hQmeas : MeasurableSet Q := by
    dsimp [Q,PParabolic.spaceTimeCylinder]
    exact measurableSet_ball.prod measurableSet_Ioo
  have hQfinite : volume Q ≠ ∞ := by
    dsimp [Q,PParabolic.spaceTimeCylinder]
    exact (Metric.isBounded_ball.prod (Metric.isBounded_Ioo (S/8) S)).measure_lt_top.ne
  have hB : 0 ≤ Cfinal*S*(m:ℝ)^(-r) := by positivity
  have hlowVolume : volume {z : PParabolic.Space n × ℝ | z ∈ Q ∧ w z ≤ k} ≤
      ENNReal.ofReal (Cfinal*S*(m:ℝ)^(-r)) := by
    simpa [Q,k,Cfinal,r,D,H,E,K] using
      dr64_restricted_real_bound_to_volume volume Q hQmeas hQfinite w k
        (Cfinal*S*(m:ℝ)^(-r)) hW hB hlowReal
  have hscaled := dr64_step1_scale_fixed_raw p k hk U w G hRaw
  have hrawScaled : PParabolic.IsWeakSupersolutionWith p
      ((PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0:PParabolic.Space n) 0 1 (k^(2-p.val))) ⁻¹' U)
      (PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue 0 0 1 (k^(2-p.val)) k w)
      (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient 0 0 1 (k^(2-p.val)) k G) := by
    simpa using hscaled.1
  have hweakScaled : PParabolic.IsWeakSupersolution p
      ((PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0:PParabolic.Space n) 0 1 (k^(2-p.val))) ⁻¹' U)
      (PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue 0 0 1 (k^(2-p.val)) k w) := by
    simpa using hscaled.2
  have hfloor := dr64_step1_claim4_floor_transport p k S hk hS w hnon
  have hlow := dr64_step1_claim4_lowset_transport p k S Cfinal m w hk hS hlowVolume
  let F : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ :=
    PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0:PParabolic.Space n) 0 1 (k^(2-p.val))
  let U' : Set (PParabolic.Space n × ℝ) := F ⁻¹' U
  let z : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue 0 0 1
    (k^(2-p.val)) k w
  let B4 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 4}
  let B : Set (PParabolic.Space n × ℝ) := B4 ×ˢ Ioo (1:ℝ) 8
  have hU' : IsOpen U' := by
    dsimp [U',F]
    exact hU.preimage (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph
      (0:PParabolic.Space n) 0 (by norm_num) (Real.rpow_pos_of_pos hk _)).continuous_toFun
  have hbig : B ⊆ U' := by
    intro y hy
    change F y ∈ U
    apply hcontain
    refine ⟨?_,?_⟩
    · intro i
      change |(0+(1:ℝ)•y.1) i| < 16
      simpa [PParabolic.Equation.LocalEnergy.Scaling.affineSpace] using
        (lt_trans (hy.1 i) (by norm_num : (4:ℝ)<16))
    · change PParabolic.Equation.LocalEnergy.Scaling.affineTime 0 (k^(2-p.val)) y.2 ∈ Ioo (0:ℝ) S
      change 0 < 0+k^(2-p.val)*y.2 ∧ 0+k^(2-p.val)*y.2 < S
      simp only [zero_add]
      constructor
      · exact mul_pos (Real.rpow_pos_of_pos hk _) (by linarith [hy.2.1])
      · rw [hS]
        simpa [mul_comm] using mul_lt_mul_of_pos_left hy.2.2
          (Real.rpow_pos_of_pos hk _)
  have hsmallReceiver : volume (B ∩ {y | z y ≤ 1}) ≤ ENNReal.ofReal (target) := by
    have hset : {y : PParabolic.Space n × ℝ |
        y ∈ PParabolic.spaceTimeCylinder (Metric.ball (0:PParabolic.Space n) 4) 1 8 ∧ z y ≤ 1} =
        B ∩ {y | z y ≤ 1} := by
      ext y
      simp [B,B4,dr64_coordinate_cube_eq_ball 4 (by norm_num),
        PParabolic.spaceTimeCylinder]
    rw [← hset]
    have hlowNorm : volume {y : PParabolic.Space n × ℝ |
        y ∈ PParabolic.spaceTimeCylinder (Metric.ball (0:PParabolic.Space n) 4) 1 8 ∧ z y ≤ 1} ≤
        ENNReal.ofReal (8*Cfinal*(m:ℝ)^(-r)) := by
      simpa [z] using hlow
    exact hlowNorm.trans (ENNReal.ofReal_le_ofReal (le_of_lt hsmallPower))
  have hfloor' : ∀ᵐ y ∂volume.restrict B, 0 ≤ z y := by
    simpa [B,B4,z] using hfloor
  have hBset : B =
      {y : PParabolic.Space n × ℝ | (∀ i, |y.1 i| < 4) ∧ y.2 ∈ Ioo (1:ℝ) 8} := by
    ext y
    simp [B,B4]
  have hsmallReceiver' : volume
      ({y : PParabolic.Space n × ℝ | (∀ i, |y.1 i| < 4) ∧ y.2 ∈ Ioo (1:ℝ) 8} ∩
        {y | z y ≤ 1}) ≤ ENNReal.ofReal target := by
    rw [← hBset]
    simpa [hh,Vsmall,target] using hsmallReceiver
  obtain ⟨I,hI,hcov,hlocal,hscaledAE⟩ :=
    hReceiver U' hU' hbig z hweakScaled hfloor' hsmallReceiver' 
  have hphysical := dr64_step1_claim5_rescale_lower_bound p k S hk hS w hscaledAE
  exact hphysical

end Wiener

namespace Wiener

/-- The pointwise truncation facts and per-time estimate use the raw gradient
of the original supersolution. -/
private theorem dr64_step1_claim2_fully_exported {n : ℕ} (hn : 1 ≤ n) {p : PParabolic.Exponent}
    (_hp : 2 < p.val) (m : ℕ) (L0 β S : ℝ)
    (hL0 : 0 < L0) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hS : S = 8*(L0/(2:ℝ)^m)^(2-p.val))
    (U : Set (PParabolic.Space n × ℝ))
    (hcontain : {x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioo (0:ℝ) S ⊆ U)
    (w : PParabolic.Space n × ℝ → ℝ)
    (hw : PParabolic.IsWeakSupersolution p U w)
    (hfrac : ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) S),
      β*(volume {x : PParabolic.Space n | ∀ i, |x i| < 4}).toReal ≤
        (volume {x | (∀ i, |x i| < 4) ∧ L0 < w (x,t)}).toReal) :
    ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.IsWeakSupersolutionWith p U w G ∧
      (∀ᵐ t ∂volume.restrict (Ioo (S/8) S),
        β*(volume {x : PParabolic.Space n | ∀ i, |x i| < 4}).toReal ≤
          (volume {x | (∀ i, |x i| < 4) ∧ L0 < w (x,t)}).toReal) ∧
      (∀ᵐ t ∂volume.restrict (Ioo (S/8) S), ∀ j < m,
        (∀ x, L0 < w (x,t) →
          min (max (L0/(2:ℝ)^j-w (x,t)) 0) ((L0/(2:ℝ)^j)/2) = 0) ∧
        (∀ x, w (x,t) ≤ (L0/(2:ℝ)^j)/2 →
          min (max (L0/(2:ℝ)^j-w (x,t)) 0) ((L0/(2:ℝ)^j)/2) =
            (L0/(2:ℝ)^j)/2) ∧
        PParabolic.FunctionSpaces.HasWeakGradientOn {x : PParabolic.Space n | ∀ i, |x i| < 4}
          (fun x => min (max (L0/(2:ℝ)^j-w (x,t)) 0) ((L0/(2:ℝ)^j)/2))
          (fun x => (if (L0/(2:ℝ)^j)/2 < w (x,t) ∧
              w (x,t) < L0/(2:ℝ)^j then -G (x,t) else 0).toVec) ∧
        ((L0/(2:ℝ)^j)/2 *
          (volume {x : PParabolic.Space n | (∀ i, |x i| < 4) ∧
            w (x,t) ≤ (L0/(2:ℝ)^j)/2}).toReal ≤
          8*(1+β⁻¹) * ∑ i : Fin n,
            ∫ x in {x : PParabolic.Space n | ∀ i, |x i| < 4},
              |if (L0/(2:ℝ)^j)/2 < w (x,t) ∧
                w (x,t) < L0/(2:ℝ)^j then -G (x,t) i else 0|)) := by
  classical
  obtain ⟨G,hRaw⟩ := dr64_raw_of_weak hw
  have hSpos : 0 < S := by rw [hS]; positivity
  let B : Set (PParabolic.Space n) := dr64Cube (n := n) 4
  have hBopen : IsOpen B :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.source_cube_open_compact (n := n)
      (by norm_num : (0:ℝ)<4)).1
  have hBcompact : IsCompact (closure B) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.source_cube_open_compact (n := n)
      (by norm_num : (0:ℝ)<4)).2
  have hB16 : closure B ⊆ dr64Cube (n := n) 16 := by
    have hB8 : B ⊆ dr64Cube (n := n) 8 := by
      intro x hx i
      exact lt_trans (hx i) (by norm_num : (4:ℝ)<8)
    exact (closure_mono hB8).trans dr64_closure_cube8_subset_cube16
  have hfracBand : ∀ᵐ t ∂volume.restrict (Ioo (S/8) S),
      β*(volume B).toReal ≤ (volume {x | x ∈ B ∧ L0 < w (x,t)}).toReal := by
    have hsub : Ioo (S/8) S ⊆ Ioo (0:ℝ) S := by
      intro t ht
      exact ⟨by linarith [hSpos,ht.1],ht.2⟩
    filter_upwards [hfrac.filter_mono
      (ae_mono (Measure.restrict_mono hsub le_rfl))] with t ht
    simpa [B,dr64Cube] using ht
  have hcover := dr64TimeWindow_cover hSpos
  have hN : ∀ N : ℕ, ∀ j < m,
      ∀ᵐ t ∂volume.restrict (dr64TimeWindow S N),
        (∀ x, L0 < w (x,t) →
          min (max (L0/(2:ℝ)^j-w (x,t)) 0) ((L0/(2:ℝ)^j)/2) = 0) ∧
        (∀ x, w (x,t) ≤ (L0/(2:ℝ)^j)/2 →
          min (max (L0/(2:ℝ)^j-w (x,t)) 0) ((L0/(2:ℝ)^j)/2) =
            (L0/(2:ℝ)^j)/2) ∧
        PParabolic.FunctionSpaces.HasWeakGradientOn B
          (fun x => min (max (L0/(2:ℝ)^j-w (x,t)) 0) ((L0/(2:ℝ)^j)/2))
          (fun x => (if (L0/(2:ℝ)^j)/2 < w (x,t) ∧
              w (x,t) < L0/(2:ℝ)^j then -G (x,t) else 0).toVec) ∧
        ((L0/(2:ℝ)^j)/2 *
          (volume {x | x ∈ B ∧ w (x,t) ≤ (L0/(2:ℝ)^j)/2}).toReal ≤
          8*(1+β⁻¹) * ∑ i : Fin n,
            ∫ x in B,
              |if (L0/(2:ℝ)^j)/2 < w (x,t) ∧
                w (x,t) < L0/(2:ℝ)^j then -G (x,t) i else 0|) := by
    intro N j hj
    let a : ℝ := S/8 + S/(8*((N:ℝ)+1))
    let b : ℝ := S-S/(8*((N:ℝ)+1))
    have hbounds := dr64TimeWindow_bounds hSpos N
    have ha : 0 < a := by simpa [a] using hbounds.1
    have hab : a < b := by simpa [a,b] using hbounds.2.1
    have hb : b < S := by simpa [b] using hbounds.2.2
    have hQ : closure B ×ˢ Icc a b ⊆ U := by
      intro z hz
      have hx : z.1 ∈ dr64Cube (n := n) 16 := hB16 hz.1
      have ht : z.2 ∈ Ioo (0:ℝ) S :=
        ⟨lt_of_lt_of_le ha hz.2.1,lt_of_le_of_lt hz.2.2 hb⟩
      exact hcontain ⟨hx,ht⟩
    have hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p B a b w G :=
      hRaw.1.2.2 B hBopen hBcompact a b hab hQ
    have hfracab : ∀ᵐ t ∂volume.restrict (Ioo a b),
        β*(volume B).toReal ≤
          (volume {x | x ∈ B ∧ L0 < w (x,t)}).toReal := by
      have hsub : Ioo a b ⊆ Ioo (0:ℝ) S := by
        intro t ht
        exact ⟨lt_trans ha ht.1,lt_trans ht.2 hb⟩
      exact hfrac.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
    have hslice := dr64_fixed_slice_poincare hn hE L0 β
      (L0/(2:ℝ)^j) hβ hβ1 (by positivity) (by
        have hpow : (1:ℝ) ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
        exact div_le_self hL0.le hpow) hfracab
    have hwindow : dr64TimeWindow S N ⊆ Ioo a b := by
      intro t ht
      have hbd := dr64TimeWindow_bounds hSpos N
      exact ⟨by simpa [a] using ht.1,by simpa [b] using ht.2⟩
    have hslice' := hslice.filter_mono
      (ae_mono (Measure.restrict_mono hwindow le_rfl))
    filter_upwards [hslice'] with t ht
    rcases ht with ⟨hzero,hsaturate,hgradient,hpoint⟩
    refine ⟨?_,?_,?_,?_⟩
    · intro x hx
      exact hzero x hx
    · exact hsaturate
    · simpa [B,dr64Cube] using hgradient
    · simpa [B,dr64Cube,show 2*4*(1+β⁻¹)=8*(1+β⁻¹) by ring] using hpoint
  have hNall : ∀ N : ℕ,
      ∀ᵐ t ∂volume.restrict (dr64TimeWindow S N), ∀ j < m,
        (∀ x, L0 < w (x,t) →
          min (max (L0/(2:ℝ)^j-w (x,t)) 0) ((L0/(2:ℝ)^j)/2) = 0) ∧
        (∀ x, w (x,t) ≤ (L0/(2:ℝ)^j)/2 →
          min (max (L0/(2:ℝ)^j-w (x,t)) 0) ((L0/(2:ℝ)^j)/2) =
            (L0/(2:ℝ)^j)/2) ∧
        PParabolic.FunctionSpaces.HasWeakGradientOn B
          (fun x => min (max (L0/(2:ℝ)^j-w (x,t)) 0) ((L0/(2:ℝ)^j)/2))
          (fun x => (if (L0/(2:ℝ)^j)/2 < w (x,t) ∧
              w (x,t) < L0/(2:ℝ)^j then -G (x,t) else 0).toVec) ∧
        ((L0/(2:ℝ)^j)/2 *
          (volume {x | x ∈ B ∧ w (x,t) ≤ (L0/(2:ℝ)^j)/2}).toReal ≤
          8*(1+β⁻¹) * ∑ i : Fin n,
            ∫ x in B,
              |if (L0/(2:ℝ)^j)/2 < w (x,t) ∧
                w (x,t) < L0/(2:ℝ)^j then -G (x,t) i else 0|) := by
    intro N
    apply (ae_all_iff).2
    intro j
    by_cases hj : j < m
    · filter_upwards [hN N j hj] with t ht
      intro _
      exact ht
    · filter_upwards with t
      intro hj'
      exact False.elim (hj hj')
  have htime : ∀ᵐ t ∂volume.restrict (Ioo (S/8) S), ∀ j < m,
      (∀ x, L0 < w (x,t) →
        min (max (L0/(2:ℝ)^j-w (x,t)) 0) ((L0/(2:ℝ)^j)/2) = 0) ∧
      (∀ x, w (x,t) ≤ (L0/(2:ℝ)^j)/2 →
        min (max (L0/(2:ℝ)^j-w (x,t)) 0) ((L0/(2:ℝ)^j)/2) =
          (L0/(2:ℝ)^j)/2) ∧
      PParabolic.FunctionSpaces.HasWeakGradientOn B
        (fun x => min (max (L0/(2:ℝ)^j-w (x,t)) 0) ((L0/(2:ℝ)^j)/2))
        (fun x => (if (L0/(2:ℝ)^j)/2 < w (x,t) ∧
            w (x,t) < L0/(2:ℝ)^j then -G (x,t) else 0).toVec) ∧
      ((L0/(2:ℝ)^j)/2 *
        (volume {x | x ∈ B ∧ w (x,t) ≤ (L0/(2:ℝ)^j)/2}).toReal ≤
        8*(1+β⁻¹) * ∑ i : Fin n,
          ∫ x in B,
            |if (L0/(2:ℝ)^j)/2 < w (x,t) ∧
              w (x,t) < L0/(2:ℝ)^j then -G (x,t) i else 0|) := by
    rw [← hcover]
    exact (ae_restrict_iUnion_iff (dr64TimeWindow S) _).2 hNall
  refine ⟨G,hRaw,hfracBand,?_⟩
  filter_upwards [htime] with t ht
  intro j hj
  rcases ht j hj with ⟨hz,hs,hg,hi⟩
  exact ⟨hz,hs,by simpa [B,dr64Cube] using hg,
    by simpa [B,dr64Cube] using hi⟩

end Wiener

namespace Wiener

/-- The common cutoffs and compact-interior restriction facts for the estimate.
The product test is fixed once, so its bounds do not depend on the later
choices of `a` and `S'`. -/
theorem _root_.PParabolic.Regularity.Internal.dr64_step1_claim1_interior_geometry {n : ℕ} (S : ℝ) (hS : 0 < S) :
    ∃ (η : PParabolic.Space n → ℝ) (θ : ℝ → ℝ) (Lη Lθ : ℝ≥0),
      ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧
      tsupport η ⊆ {x : PParabolic.Space n | ∀ i, |x i| < 8} ∧
      (∀ x, η x ∈ Icc 0 1) ∧
      (∀ x ∈ closure {x : PParabolic.Space n | ∀ i, |x i| < 4}, η x = 1) ∧
      LipschitzWith Lη η ∧
      (∀ x i, |fderiv ℝ η x (PParabolic.FunctionSpaces.Internal.basisVec i)| ≤ (Lη:ℝ)) ∧
      ContDiff ℝ (⊤ : ℕ∞) θ ∧ HasCompactSupport θ ∧
      tsupport θ ⊆ Ioo (1/16:ℝ) 2 ∧ (∀ t, θ t ∈ Icc 0 1) ∧
      (∀ t∈Icc (1/8:ℝ) 1, θ t = 1) ∧ LipschitzWith Lθ θ ∧
      (∀ t, |deriv θ t| ≤ (Lθ:ℝ)) ∧
      ∃ Z : PParabolic.Space n × ℝ → ℝ,
        Z = PParabolic.Equation.Internal.LocalEnergy.Weak.tensorTest η (fun t => θ (S⁻¹*t)) ∧
        (∀ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient Z z‖ ≤
          (n:ℝ)*(Lη:ℝ)) ∧
        (∀ z, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative Z z| ≤ (Lθ:ℝ)/S) ∧
        (∀ a S' : ℝ, 0 < a → a < S/16 → S/8 < S' → S' < S →
          IsCompact (closure ({x : PParabolic.Space n | ∀ i, |x i| < 8} ×ˢ Ioo a S')) ∧
          closure ({x : PParabolic.Space n | ∀ i, |x i| < 8} ×ˢ Ioo a S') ⊆
            {x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioo (0:ℝ) S ∧
          (∀ x, Z (x,a) = 0)) := by
  obtain ⟨η,θ,Lη,Lθ,hη,hcη,hsη,hη01,hηone,hηlip,hηderiv,
      hθ,hcθ,hsθ,hθ01,hθone,hθlip,hθderiv⟩ := Wiener.dr64_cutoffs n
  obtain ⟨Z,hZeq,hZlip,hZ01,hsZ,hbottom,hZone,hsp,htime⟩ :=
    Wiener.dr64_product_cutoff S hS η θ Lη Lθ hη hcη hsη hη01 hηone hηlip
      hθ hcθ hsθ hθ01 hθone hθlip
  have hsη' : tsupport η ⊆ {x : PParabolic.Space n | ∀ i, |x i| < 8} := by
    simpa [Wiener.dr64Cube] using hsη
  have hηone' : ∀ x ∈ closure {x : PParabolic.Space n | ∀ i, |x i| < 4}, η x = 1 := by
    simpa [Wiener.dr64Cube] using hηone
  have htimeS : ∀ z, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative Z z| ≤
      (Lθ:ℝ)/S := by
    intro z
    rw [Wiener.dr64_inv_norm_real hS] at htime
    simpa [div_eq_mul_inv, mul_comm] using htime z
  refine ⟨η,θ,Lη,Lθ,hη,hcη,hsη',hη01,hηone',hηlip,hηderiv,
    hθ,hcθ,hsθ,hθ01,hθone,hθlip,hθderiv,Z,hZeq,hsp,htimeS,?_⟩
  intro a S' ha ha16 hS' hS'lt
  have hab : a < S' := by linarith
  have hK8compact : IsCompact
      (closure {x : PParabolic.Space n | ∀ i, |x i| < 8}) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.source_cube_open_compact (n := n)
      (by norm_num : (0:ℝ)<8)).2
  have hclosure : closure
      ({x : PParabolic.Space n | ∀ i, |x i| < 8} ×ˢ Ioo a S') =
      closure {x : PParabolic.Space n | ∀ i, |x i| < 8} ×ˢ Icc a S' := by
    rw [closure_prod_eq, closure_Ioo hab.ne]
  have hcompact : IsCompact
      (closure ({x : PParabolic.Space n | ∀ i, |x i| < 8} ×ˢ Ioo a S')) := by
    rw [hclosure]
    exact hK8compact.prod isCompact_Icc
  have htimeSub : Icc a S' ⊆ Ioo (0:ℝ) S := by
    intro t ht
    exact ⟨lt_of_lt_of_le ha ht.1,lt_of_le_of_lt ht.2 hS'lt⟩
  have hsubset : closure
      ({x : PParabolic.Space n | ∀ i, |x i| < 8} ×ˢ Ioo a S') ⊆
      {x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioo (0:ℝ) S := by
    rw [hclosure]
    have hspace : closure {x : PParabolic.Space n | ∀ i, |x i| < 8} ⊆
        {x : PParabolic.Space n | ∀ i, |x i| < 16} := by
      simpa [Wiener.dr64Cube] using (Wiener.dr64_closure_cube8_subset_cube16 (n := n))
    exact Set.prod_mono hspace htimeSub
  exact ⟨hcompact,hsubset,Wiener.dr64_product_cutoff_bottom hS ha16 hsθ hZeq⟩

end Wiener

namespace Wiener

/-- For the fixed raw gradient, intrinsic scaling, domain inclusion, the
transported floor, and the low-set measure estimate hold without a smallness
condition on the receiver threshold. -/
theorem _root_.PParabolic.Regularity.Internal.dr64_step1_claim4_fully_exported {n : ℕ} (p : PParabolic.Exponent)
    (k S C : ℝ) (m : ℕ) (hk : 0 < k)
    (hS : S = 8*k^(2-p.val))
    (U : Set (PParabolic.Space n × ℝ))
    (hcontain : {x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioo (0:ℝ) S ⊆ U)
    (w : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hRaw : PParabolic.IsWeakSupersolutionWith p U w G)
    (hnon : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
      {x : PParabolic.Space n | ∀ i, |x i| < 16} 0 S, 0 ≤ w y)
    (hbound : volume {z : PParabolic.Space n × ℝ |
        z ∈ PParabolic.spaceTimeCylinder (Metric.ball (0 : PParabolic.Space n) 4) (S/8) S ∧
          w z ≤ k} ≤ ENNReal.ofReal (C*S*(m:ℝ)^(-((p.val-1)/p.val)))) :
    let τ := k^(2-p.val)
    let F := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) 0 1 τ
    let z := PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue 0 0 1 τ k w
    let U' := F ⁻¹' U
    let B := {x : PParabolic.Space n | ∀ i, |x i| < 4} ×ˢ Ioo (1:ℝ) 8
    PParabolic.IsWeakSupersolutionWith p U w G ∧
      PParabolic.IsWeakSupersolutionWith p U' z
        (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient 0 0 1 τ k G) ∧
      PParabolic.IsWeakSupersolution p U' z ∧
      B ⊆ U' ∧
      (∀ᵐ y ∂volume.restrict B, 0 ≤ z y) ∧
      volume {y : PParabolic.Space n × ℝ | y ∈ PParabolic.spaceTimeCylinder
          (Metric.ball (0 : PParabolic.Space n) 4) 1 8 ∧ z y ≤ 1} ≤
        ENNReal.ofReal (8*C*(m:ℝ)^(-((p.val-1)/p.val))) := by
  classical
  let τ : ℝ := k^(2-p.val)
  let F : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ :=
    PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) 0 1 τ
  let z : PParabolic.Space n × ℝ → ℝ :=
    PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue 0 0 1 τ k w
  let U' : Set (PParabolic.Space n × ℝ) := F ⁻¹' U
  let B : Set (PParabolic.Space n × ℝ) :=
    {x : PParabolic.Space n | ∀ i, |x i| < 4} ×ˢ Ioo (1:ℝ) 8
  have hτ : 0 < τ := Real.rpow_pos_of_pos hk _
  have hscaled := Wiener.dr64_step1_scale_fixed_raw p k hk U w G hRaw
  have hweak : PParabolic.IsWeakSupersolution p U' z :=
    by simpa [τ,F,z,U'] using hscaled.2
  have hfloor := Wiener.dr64_step1_claim4_floor_transport p k S hk hS w hnon
  have hlow := Wiener.dr64_step1_claim4_lowset_transport p k S C m w hk hS hbound
  have hSscaled : S = 8*τ := by simpa [τ] using hS
  have hbig : B ⊆ U' := by
    intro y hy
    change F y ∈ U
    apply hcontain
    refine ⟨?_,?_⟩
    · intro i
      change |(0+(1:ℝ)•y.1) i| < 16
      simpa [PParabolic.Equation.LocalEnergy.Scaling.affineSpace] using
        (lt_trans (hy.1 i) (by norm_num : (4:ℝ)<16))
    · change PParabolic.Equation.LocalEnergy.Scaling.affineTime 0 τ y.2 ∈ Ioo (0:ℝ) S
      change 0 < 0+τ*y.2 ∧ 0+τ*y.2 < S
      simp only [zero_add]
      constructor
      · exact mul_pos hτ (by linarith [hy.2.1])
      · rw [hSscaled]
        simpa [mul_comm] using mul_lt_mul_of_pos_left hy.2.2 hτ
  have hfloor' : ∀ᵐ y ∂volume.restrict B, 0 ≤ z y := by
    simpa [B,z,τ] using hfloor
  exact ⟨hRaw,by simpa [τ,F,z,U'] using hscaled.1,hweak,hbig,hfloor',hlow⟩

/-- The receiver estimate and fixed backward-cylinder geometry hold at every
point of the normalized target. -/
private theorem dr64_step1_claim5_fully_exported {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    (∃ νb : ℝ, 0 < νb ∧ νb < 1 ∧
      ∀ (k S C : ℝ) (m : ℕ), 0 < k → S = 8*k^(2-p.val) → 0 < C →
      1 ≤ m →
      ∀ (U : Set (PParabolic.Space n × ℝ)) (_hU : IsOpen U)
        (_hcontain : {x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioo (0:ℝ) S ⊆ U)
        (w : PParabolic.Space n × ℝ → ℝ),
        PParabolic.IsWeakSupersolution p U w →
        (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
          {x : PParabolic.Space n | ∀ i, |x i| < 16} 0 S, 0 ≤ w y) →
        volume {y : PParabolic.Space n × ℝ |
          y ∈ PParabolic.spaceTimeCylinder (Metric.ball (0:PParabolic.Space n) 4) (S/8) S ∧
            w y ≤ k} ≤ ENNReal.ofReal (C*S*(m:ℝ)^(-((p.val-1)/p.val))) →
        (8*C*(m:ℝ)^(-((p.val-1)/p.val)) ≤
          νb*((2*(min (1/4:ℝ) (4^(-1/p.val))))^n*
            (min (1/4:ℝ) (4^(-1/p.val)))^p.val) →
          ∃ I : Set {q : PParabolic.Space n × ℝ // q ∈ PParabolic.Regularity.Internal.dr64ReceiverTarget n}, I.Countable ∧
            PParabolic.Regularity.Internal.dr64ReceiverTarget n ⊆
              ⋃ q : PParabolic.Space n × ℝ, ⋃ hq : q ∈ PParabolic.Regularity.Internal.dr64ReceiverTarget n,
                ⋃ _hqI : (⟨q,hq⟩ ∈ I), PParabolic.Regularity.Internal.dr64ReceiverRegion p ⟨q,hq⟩ ∧
            (∀ q ∈ I,
              closure (PParabolic.Regularity.Internal.dr64ReceiverLargeRegion p q) ⊆
                (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0:PParabolic.Space n) 0 1
                  (k^(2-p.val))) ⁻¹' U ∧
              (∀ᵐ y ∂volume.restrict (PParabolic.Regularity.Internal.dr64ReceiverLargeRegion p q),
                0 ≤ PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue 0 0 1
                  (k^(2-p.val)) k w y) ∧
              volume (PParabolic.Regularity.Internal.dr64ReceiverLargeRegion p q) =
                ENNReal.ofReal ((2*(min (1/4:ℝ) (4^(-1/p.val))))^n *
                  (min (1/4:ℝ) (4^(-1/p.val)))^p.val) ∧
              volume (PParabolic.Regularity.Internal.dr64ReceiverLargeRegion p q ∩
                {y | PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue 0 0 1
                  (k^(2-p.val)) k w y ≤ 1}) ≤
                ENNReal.ofReal νb * volume (PParabolic.Regularity.Internal.dr64ReceiverLargeRegion p q) ∧
              ∀ᵐ y ∂volume.restrict (PParabolic.Regularity.Internal.dr64ReceiverRegion p q),
                (1/2:ℝ) ≤ PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue 0 0 1
                  (k^(2-p.val)) k w y) ∧
            (∀ᵐ y ∂volume.restrict (PParabolic.Regularity.Internal.dr64ReceiverTarget n),
              (1/2:ℝ) ≤ PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue 0 0 1
                (k^(2-p.val)) k w y) ∧
            ∀ᵐ y ∂volume.restrict
              ({x : PParabolic.Space n | ∀ i, |x i| < 2} ×ˢ Ioo (3*S/4) S), k/2 ≤ w y)) ∧
      ∀ x : PParabolic.Space n, ∀ t : ℝ, (∀ i, |x i| < 2) → 6 < t → t < 8 →
        let h := min (1/4:ℝ) (4^(-1/p.val))
        let t₀ := min (t+h^p.val*(3/4)^p.val/2) ((t+8)/2)
        0 < h ∧ h ≤ 1/4 ∧ h^p.val ≤ 1/4 ∧ t < t₀ ∧ t₀ < 8 ∧
        closure (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x t₀ h p) ⊆
          ({y : PParabolic.Space n | ∀ i, |y i| < 4} ×ˢ Ioo (1:ℝ) 8) ∧
        (x,t) ∈ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x t₀ (3*h/4) p := by
  refine ⟨PParabolic.Regularity.Internal.dr64_step1_claim5_source_application hn p hp,?_⟩
  intro x t hx htlo hthi
  exact PParabolic.Regularity.Internal.dr64_step1_claim5_receiver_geometry p hp x t hx ⟨htlo,hthi⟩

end Wiener

namespace Wiener

/-- The source's low set and strict bands are fixed as product-space sets.  In
particular, the strict dyadic bands are pairwise disjoint. -/
private theorem dr64_step1_claim3_source_band_sets {n : ℕ} (m : ℕ)
    (L0 S : ℝ) (hL0 : 0 < L0) (w : PParabolic.Space n × ℝ → ℝ) :
    let K4 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 4}
    let Q : Set (PParabolic.Space n × ℝ) := K4 ×ˢ Ioo (S/8) S
    let A : Set (PParabolic.Space n × ℝ) := {z | z ∈ Q ∧ w z ≤ L0/(2:ℝ)^m}
    let D : ℕ → Set (PParabolic.Space n × ℝ) := fun j =>
      {z | z ∈ Q ∧ L0/(2:ℝ)^(j+1) < w z ∧ w z < L0/(2:ℝ)^j}
    A = {z | w z ≤ L0/(2:ℝ)^m} ∩ Q ∧
      (∀ j < m, D j =
        {z | L0/(2:ℝ)^(j+1) < w z} ∩ {z | w z < L0/(2:ℝ)^j} ∩ Q) ∧
      (∀ i < m, ∀ j < m, i ≠ j → Disjoint (D i) (D j)) ∧
      (⋃ j ∈ Finset.range m, D j) ⊆ Q := by
  classical
  let K4 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 4}
  let Q : Set (PParabolic.Space n × ℝ) := K4 ×ˢ Ioo (S/8) S
  let A : Set (PParabolic.Space n × ℝ) := {z | z ∈ Q ∧ w z ≤ L0/(2:ℝ)^m}
  let D : ℕ → Set (PParabolic.Space n × ℝ) := fun j =>
    {z | z ∈ Q ∧ L0/(2:ℝ)^(j+1) < w z ∧ w z < L0/(2:ℝ)^j}
  have hlevel_mono (i j : ℕ) (hij : i ≤ j) :
      L0/(2:ℝ)^j ≤ L0/(2:ℝ)^i := by
    have hpow : (2:ℝ)^i ≤ (2:ℝ)^j :=
      pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hij
    apply (div_le_div_iff₀ (by positivity : (0:ℝ) < (2:ℝ)^j)
      (by positivity : (0:ℝ) < (2:ℝ)^i)).2
    nlinarith [mul_le_mul_of_nonneg_left hpow hL0.le]
  have hA : A = {z | w z ≤ L0/(2:ℝ)^m} ∩ Q := by
    ext z
    simp [A,Q,and_comm]
  have hD (j : ℕ) : D j =
      {z | L0/(2:ℝ)^(j+1) < w z} ∩ {z | w z < L0/(2:ℝ)^j} ∩ Q := by
    ext z
    simp [D,Q,and_comm,and_left_comm,and_assoc]
  have hdisj : ∀ i < m, ∀ j < m, i ≠ j → Disjoint (D i) (D j) := by
    intro i hi j hj hij
    by_cases hij' : i < j
    · have hi1 : i+1 ≤ j := by omega
      have hlevel : L0/(2:ℝ)^j ≤ L0/(2:ℝ)^(i+1) := hlevel_mono (i+1) j hi1
      apply Set.disjoint_left.mpr
      intro z hzi hzj
      have hzi' := hzi.2.1
      have hzj' := hzj.2.2
      exact (not_lt_of_ge (le_trans hlevel (le_of_lt hzi'))) hzj'
    · have hji : j < i := by omega
      have hj1 : j+1 ≤ i := by omega
      have hlevel : L0/(2:ℝ)^i ≤ L0/(2:ℝ)^(j+1) := hlevel_mono (j+1) i hj1
      apply Set.disjoint_left.mpr
      intro z hzi hzj
      have hzi' := hzi.2.2
      have hzj' := hzj.2.1
      exact (not_lt_of_ge (le_trans hlevel (le_of_lt hzj'))) hzi'
  have hUnion : (⋃ j ∈ Finset.range m, D j) ⊆ Q := by
    intro z hz
    rcases Set.mem_iUnion.mp hz with ⟨j,hzj⟩
    rcases Set.mem_iUnion.mp hzj with ⟨hj,hzj⟩
    exact hzj.1
  exact ⟨hA,fun j hj => hD j,hdisj,hUnion⟩

/-- Every source strict band is null measurable for the restricted spacetime
measure on the source cylinder.  This side fact is used to disjointize
measurable representatives without changing any source band. -/
private theorem dr64_step1_claim3_band_null_measurable {n : ℕ} (p : PParabolic.Exponent)
    (L0 S : ℝ) (hS : 0 < S) (U : Set (PParabolic.Space n × ℝ))
    (hcontain : {x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioo (0:ℝ) S ⊆ U)
    (w : PParabolic.Space n × ℝ → ℝ)
    (hw : PParabolic.IsWeakSupersolution p U w) :
    let K4 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 4}
    let Q : Set (PParabolic.Space n × ℝ) := K4 ×ˢ Ioo (S/8) S
    let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict Q
    let D : ℕ → Set (PParabolic.Space n × ℝ) := fun j =>
      {z | z ∈ Q ∧ L0/(2:ℝ)^(j+1) < w z ∧ w z < L0/(2:ℝ)^j}
    ∀ j, NullMeasurableSet (D j) μ := by
  classical
  let K4 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 4}
  let Q : Set (PParabolic.Space n × ℝ) := K4 ×ˢ Ioo (S/8) S
  let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict Q
  let D : ℕ → Set (PParabolic.Space n × ℝ) := fun j =>
    {z | z ∈ Q ∧ L0/(2:ℝ)^(j+1) < w z ∧ w z < L0/(2:ℝ)^j}
  obtain ⟨G,hRaw⟩ := dr64_raw_of_weak hw
  have hQcyl : Q = PParabolic.spaceTimeCylinder (Metric.ball (0:PParabolic.Space n) 4)
      (S/8) S := by
    dsimp [Q,K4,PParabolic.spaceTimeCylinder]
    rw [dr64_coordinate_cube_eq_ball 4 (by norm_num)]
  have hQcylU : PParabolic.spaceTimeCylinder (Metric.ball (0:PParabolic.Space n) 4)
      (S/8) S ⊆ U := by
    intro z hz
    have hx : ∀ i, |z.1 i| < 4 := by
      have hball : Metric.ball (0:PParabolic.Space n) 4 = K4 := by
        dsimp [K4]
        exact (dr64_coordinate_cube_eq_ball 4 (by norm_num)).symm
      rw [hball] at hz
      exact hz.1
    exact hcontain ⟨fun i => lt_trans (hx i) (by norm_num : (4:ℝ)<16),
      ⟨lt_trans (by positivity : (0:ℝ)<S/8) hz.2.1,hz.2.2⟩⟩
  have hRawQ := dr64_raw_energy_restrict_open hQcylU hRaw.1
  have hμeq : μ = volume.restrict
      (PParabolic.spaceTimeCylinder (Metric.ball (0:PParabolic.Space n) 4) (S/8) S) := by
    change volume.restrict Q = _
    rw [hQcyl]
  have hW : AEMeasurable w μ := by
    rw [hμeq]
    exact hRawQ.1.aemeasurable
  have hQmeas : MeasurableSet Q := by
    rw [hQcyl]
    exact (measurableSet_ball.prod measurableSet_Ioo)
  dsimp only
  intro j
  have hlow : NullMeasurableSet {z | L0/(2:ℝ)^(j+1) < w z} μ :=
    nullMeasurableSet_lt
      (aemeasurable_const : AEMeasurable
        (fun _ : PParabolic.Space n × ℝ => L0/(2:ℝ)^(j+1)) μ) hW
  have hhigh : NullMeasurableSet {z | w z < L0/(2:ℝ)^j} μ :=
    nullMeasurableSet_lt hW
      (aemeasurable_const : AEMeasurable
        (fun _ : PParabolic.Space n × ℝ => L0/(2:ℝ)^j) μ)
  exact hQmeas.nullMeasurableSet.inter (hlow.inter hhigh)

/-- The strict source bands have total restricted measure at most the measure
of the source cylinder. The measurable sets used in the finite additivity
argument are auxiliary representatives; the family in the conclusion remains
the literal source family `D j`. -/
private theorem dr64_step1_claim3_band_measure_sum {n : ℕ} (p : PParabolic.Exponent)
    (m : ℕ) (L0 S : ℝ) (hL0 : 0 < L0) (hS : 0 < S)
    (U : Set (PParabolic.Space n × ℝ))
    (hcontain : {x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioo (0:ℝ) S ⊆ U)
    (w : PParabolic.Space n × ℝ → ℝ)
    (hw : PParabolic.IsWeakSupersolution p U w) :
    let K4 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 4}
    let Q : Set (PParabolic.Space n × ℝ) := K4 ×ˢ Ioo (S/8) S
    let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict Q
    let D : ℕ → Set (PParabolic.Space n × ℝ) := fun j =>
      {z | z ∈ Q ∧ L0/(2:ℝ)^(j+1) < w z ∧ w z < L0/(2:ℝ)^j}
    (∀ j, μ (D j) = volume (D j)) ∧
      (∑ j ∈ Finset.range m, volume (D j)) ≤
        volume K4 * ENNReal.ofReal S := by
  classical
  let K4 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 4}
  let Q : Set (PParabolic.Space n × ℝ) := K4 ×ˢ Ioo (S/8) S
  let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict Q
  let D : ℕ → Set (PParabolic.Space n × ℝ) := fun j =>
    {z | z ∈ Q ∧ L0/(2:ℝ)^(j+1) < w z ∧ w z < L0/(2:ℝ)^j}
  have hsets := dr64_step1_claim3_source_band_sets m L0 S hL0 w
  rcases hsets with ⟨_,_,hdisj,_⟩
  have hnull := dr64_step1_claim3_band_null_measurable p L0 S hS
    U hcontain w hw
  have hQcyl : Q = PParabolic.spaceTimeCylinder (Metric.ball (0:PParabolic.Space n) 4)
      (S/8) S := by
    dsimp [Q,K4,PParabolic.spaceTimeCylinder]
    rw [dr64_coordinate_cube_eq_ball 4 (by norm_num)]
  have hμcyl : μ = PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
      (Metric.ball (0:PParabolic.Space n) 4) (S/8) S := by
    dsimp [μ,PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure]
    rw [hQcyl,PParabolic.spaceTimeCylinder,Measure.prod_restrict,
      ← Measure.volume_eq_prod]
  have hQmeas : MeasurableSet Q := by
    rw [hQcyl]
    exact measurableSet_ball.prod measurableSet_Ioo
  have hQnm : NullMeasurableSet Q volume := hQmeas.nullMeasurableSet
  have hmeasureEq (j : ℕ) : μ (D j) = volume (D j) := by
    change (volume.restrict Q) (D j) = volume (D j)
    rw [Measure.restrict_apply₀' hQnm]
    rw [Set.inter_eq_left.mpr (by
      intro z hz
      exact hz.1)]
  have hK4ball : K4 = Metric.ball (0:PParabolic.Space n) 4 :=
    dr64_coordinate_cube_eq_ball 4 (by norm_num)
  have hμuniv : μ Set.univ = volume K4 * ENNReal.ofReal (S-S/8) := by
    rw [hμcyl,dr64_cylinderMeasure_univ]
    exact congrArg (fun v : ℝ≥0∞ => v * ENNReal.ofReal (S-S/8))
      (congrArg volume hK4ball.symm)
  let T : ℕ → Set (PParabolic.Space n × ℝ) := fun j => toMeasurable μ (D j)
  let E : ℕ → Set (PParabolic.Space n × ℝ) := fun j =>
    (T j ∩ Q) \ ⋃ i ∈ Finset.range j, T i
  have hTmeas : ∀ j, MeasurableSet (T j) := fun j => measurableSet_toMeasurable μ (D j)
  have hTae : ∀ j, T j =ᵐ[μ] D j := fun j =>
    NullMeasurableSet.toMeasurable_ae_eq (hnull j)
  have hTaeMem : ∀ j, ∀ᵐ z ∂μ, z ∈ T j ↔ z ∈ D j := by
    intro j
    filter_upwards [hTae j] with z hz
    exact Iff.of_eq hz
  have hprevmeas : ∀ j, MeasurableSet (⋃ i ∈ Finset.range j, T i) := by
    intro j
    apply MeasurableSet.iUnion
    intro i
    apply MeasurableSet.iUnion
    intro hi
    exact hTmeas i
  have hEmeas : ∀ j, MeasurableSet (E j) := by
    intro j
    dsimp [E]
    exact (hTmeas j).inter (by
      rw [hQcyl]
      exact measurableSet_ball.prod measurableSet_Ioo) |>.diff (hprevmeas j)
  have hEae : ∀ j < m, E j =ᵐ[μ] D j := by
    intro j hj
    have hprev : ∀ᵐ z ∂μ, ∀ i ∈ Finset.range j,
        (z ∈ T i ↔ z ∈ D i) :=
      (Finset.range j).eventually_all.mpr (by
        intro i hi
        exact hTaeMem i)
    filter_upwards [hTaeMem j,hprev] with z hzj hzprev
    apply propext
    dsimp only [E]
    change ((z ∈ T j ∧ z ∈ Q) ∧ z ∉ ⋃ i ∈ Finset.range j, T i) ↔ z ∈ D j
    constructor
    · intro hz
      exact hzj.mp hz.1.1
    · intro hz
      refine ⟨⟨hzj.mpr hz,hz.1⟩,?_⟩
      intro hmem
      rcases Set.mem_iUnion.mp hmem with ⟨i,hmem⟩
      rcases Set.mem_iUnion.mp hmem with ⟨hi,hti⟩
      have hiD := (hzprev i hi).mp hti
      have hi_lt_j := Finset.mem_range.mp hi
      have hi_lt_m : i < m := lt_trans hi_lt_j hj
      have hij : i ≠ j := Nat.ne_of_lt hi_lt_j
      have hji := hdisj i hi_lt_m j hj hij
      exact (Set.disjoint_left.mp hji) hiD hz
  let s : Finset ℕ := Finset.range m
  have hEd : (↑s : Set ℕ).PairwiseDisjoint E := by
    intro i hi j hj hij
    rcases lt_or_gt_of_ne hij with hij' | hji'
    · apply Set.disjoint_left.mpr
      intro z hzi hzj
      apply hzj.2
      exact Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr
        ⟨Finset.mem_range.mpr hij',hzi.1.1⟩⟩
    · exact (Set.disjoint_left.mpr (by
        intro z hzj hzi
        apply hzi.2
        exact Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr
          ⟨Finset.mem_range.mpr hji',hzj.1.1⟩⟩)).symm
  have hsum : (∑ j ∈ s, μ (D j)) ≤ μ Set.univ := by
    calc
      (∑ j ∈ s, μ (D j)) = ∑ j ∈ s, μ (E j) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [← measure_congr (hEae j (Finset.mem_range.mp hj))]
      _ = μ (⋃ j ∈ s, E j) := (measure_biUnion_finset hEd (by
        intro j hj
        exact hEmeas j)).symm
      _ ≤ μ Set.univ := measure_mono (Set.subset_univ _)
  refine ⟨hmeasureEq,?_⟩
  calc
    (∑ j ∈ Finset.range m, volume (D j)) =
        ∑ j ∈ Finset.range m, μ (D j) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [hmeasureEq]
    _ ≤ volume K4 * ENNReal.ofReal S := by
      calc
        _ ≤ μ Set.univ := by simpa [s] using hsum
        _ = volume K4 * ENNReal.ofReal (S-S/8) := hμuniv
        _ ≤ volume K4 * ENNReal.ofReal S := by
          exact mul_le_mul_of_nonneg_left
            (ENNReal.ofReal_le_ofReal (by linarith)) (by positivity)

end Wiener

namespace Wiener

/-- The literal partition and finite-measure assertions for all strict source
bands. -/
theorem _root_.PParabolic.Regularity.Internal.dr64_step1_claim3_source_partition_measure {n : ℕ}
    (p : PParabolic.Exponent) (m : ℕ) (L0 S : ℝ) (hL0 : 0 < L0) (hS : 0 < S)
    (U : Set (PParabolic.Space n × ℝ))
    (hcontain : {x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioo (0:ℝ) S ⊆ U)
    (w : PParabolic.Space n × ℝ → ℝ)
    (hw : PParabolic.IsWeakSupersolution p U w) :
    let K4 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 4}
    let Q : Set (PParabolic.Space n × ℝ) := K4 ×ˢ Ioo (S/8) S
    let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict Q
    let A : Set (PParabolic.Space n × ℝ) := {z | z ∈ Q ∧ w z ≤ L0/(2:ℝ)^m}
    let D : ℕ → Set (PParabolic.Space n × ℝ) := fun j =>
      {z | z ∈ Q ∧ L0/(2:ℝ)^(j+1) < w z ∧ w z < L0/(2:ℝ)^j}
    A = {z | w z ≤ L0/(2:ℝ)^m} ∩ Q ∧
      (∀ j < m, D j =
        {z | L0/(2:ℝ)^(j+1) < w z} ∩ {z | w z < L0/(2:ℝ)^j} ∩ Q) ∧
      (∀ i < m, ∀ j < m, i ≠ j → Disjoint (D i) (D j)) ∧
      (⋃ j ∈ Finset.range m, D j) ⊆ Q ∧
      (∀ j < m, μ (D j) = volume (D j)) ∧
      (∑ j ∈ Finset.range m, volume (D j)) ≤
        volume K4 * ENNReal.ofReal S := by
  let K4 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 4}
  let Q : Set (PParabolic.Space n × ℝ) := K4 ×ˢ Ioo (S/8) S
  let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict Q
  let A : Set (PParabolic.Space n × ℝ) := {z | z ∈ Q ∧ w z ≤ L0/(2:ℝ)^m}
  let D : ℕ → Set (PParabolic.Space n × ℝ) := fun j =>
    {z | z ∈ Q ∧ L0/(2:ℝ)^(j+1) < w z ∧ w z < L0/(2:ℝ)^j}
  have hsets := Wiener.dr64_step1_claim3_source_band_sets m L0 S hL0 w
  have hmeasure := Wiener.dr64_step1_claim3_band_measure_sum p m L0 S hL0 hS
    U hcontain w hw
  dsimp only [A,D,Q,K4,μ]
  exact ⟨hsets.1, hsets.2.1, hsets.2.2.1, hsets.2.2.2,
    fun j hj => hmeasure.1 j, hmeasure.2⟩

end Wiener

namespace Wiener

/-- The local energy inequality with exponent `p` gives the floor comparison
for a fixed cutoff, raw gradient, cylinder, and level. -/
theorem _root_.PParabolic.Regularity.Internal.dr64_dr1_application_q_eq_p {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p U u G →
      ∀ (x₀ : PParabolic.Space n) (R a b k : ℝ), 0 < R → a < b → 0 < k →
      {x : PParabolic.Space n | ∀ i, |x i - x₀ i| < R} ×ˢ Ioo a b ⊆ U →
      ∀ (ζ : PParabolic.Space n × ℝ → ℝ) (L : ℝ≥0),
      LipschitzWith L ζ →
      (∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1) →
      (∀ t ∈ Icc a b,
        tsupport (fun x : PParabolic.Space n => ζ (x,t)) ⊆
          closure {x : PParabolic.Space n | ∀ i, |x i - x₀ i| < R}) →
      (∀ x, ζ (x,a) = 0) →
      (∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
          {x : PParabolic.Space n | ∀ i, |x i - x₀ i| < R} a b, 0 ≤ u z) →
      ((∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
          {x : PParabolic.Space n | ∀ i, |x i - x₀ i| < R} a b,
          max (k-u z) 0 ≤ k) ∧
        PParabolic.IsWeakSupersolutionWith p U u G ∧
        (∀ (D : Set (PParabolic.Space n)), IsOpen D → IsCompact (closure D) →
          ∀ c d : ℝ, c < d → closure D ×ˢ Icc c d ⊆ U →
            ∀ᵐ t ∂volume.restrict (Ioo c d),
              PParabolic.FunctionSpaces.HasWeakGradientOn D
                (fun x => max (k-u (x,t)) 0)
                (fun x i => if u (x,t) < k then -G (x,t) i else 0)) ∧
        (let D : Set (PParabolic.Space n) :=
          {x | ∀ i, |x i - x₀ i| < R};
          (essSup (fun t => ∫⁻ x in D,
            ENNReal.ofReal (ζ (x,t)^p.val * (max (k-u (x,t)) 0)^2))
            (volume.restrict (Ioo a b)) +
          ∫⁻ z, ENNReal.ofReal
            (ζ z^p.val * ‖if u z < k then -G z else 0‖^p.val)
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b ≤
          ENNReal.ofReal C *
            ∫⁻ z, ENNReal.ofReal
              ((max (k-u z) 0)^p.val * ζ z^(p.val-p.val) *
                  ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖^p.val +
                (max (k-u z) 0)^2 * ζ z^(p.val-1) *
                  |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z|)
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b))) := by
  have hq : max p.val 2 ≤ p.val :=
    max_le_iff.mpr ⟨le_rfl, hp.le⟩
  obtain ⟨C,hC,hDR1⟩ := PParabolic.Regularity.Internal.dr1_lower_truncation_energy p p.val hq
  refine ⟨C,hC,?_⟩
  intro U hU u G hRaw x₀ R a b k hR hab hk hQ ζ L hζ hζ01 hζsupp hζbottom hnon
  have h := hDR1 n hn U hU u G hRaw x₀ R a b k hR hab hQ
    ζ L hζ hζ01 hζsupp hζbottom
  have hfloor : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
      {x : PParabolic.Space n | ∀ i, |x i - x₀ i| < R} a b,
      max (k-u z) 0 ≤ k := by
    filter_upwards [hnon] with z hz
    apply max_le
    · linarith
    · exact hk.le
  rcases h with ⟨hgrad,henergy⟩
  exact ⟨hfloor,hRaw,hgrad,henergy⟩

end Wiener

namespace Wiener

private theorem dr64_step1_claim2_node {n : ℕ} (hn : 1 ≤ n) {p : PParabolic.Exponent}
    (hp : 2 < p.val) (m : ℕ) (L0 β S : ℝ)
    (hL0 : 0 < L0) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hS : S = 8*(L0/(2:ℝ)^m)^(2-p.val))
    (U : Set (PParabolic.Space n × ℝ))
    (hcontain : {x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioo (0:ℝ) S ⊆ U)
    (w : PParabolic.Space n × ℝ → ℝ)
    (hw : PParabolic.IsWeakSupersolution p U w)
    (hfrac : ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) S),
      β*(volume {x : PParabolic.Space n | ∀ i, |x i| < 4}).toReal ≤
        (volume {x | (∀ i, |x i| < 4) ∧ L0 < w (x,t)}).toReal) :
    ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.IsWeakSupersolutionWith p U w G ∧
      (∀ᵐ t ∂volume.restrict (Ioo (S/8) S),
        β*(volume {x : PParabolic.Space n | ∀ i, |x i| < 4}).toReal ≤
          (volume {x | (∀ i, |x i| < 4) ∧ L0 < w (x,t)}).toReal) ∧
      (∀ᵐ t ∂volume.restrict (Ioo (S/8) S), ∀ j < m,
        (∀ x, L0 < w (x,t) →
          min (max (L0/(2:ℝ)^j-w (x,t)) 0) ((L0/(2:ℝ)^j)/2) = 0) ∧
        (∀ x, w (x,t) ≤ (L0/(2:ℝ)^j)/2 →
          min (max (L0/(2:ℝ)^j-w (x,t)) 0) ((L0/(2:ℝ)^j)/2) =
            (L0/(2:ℝ)^j)/2) ∧
        PParabolic.FunctionSpaces.HasWeakGradientOn {x : PParabolic.Space n | ∀ i, |x i| < 4}
          (fun x => min (max (L0/(2:ℝ)^j-w (x,t)) 0) ((L0/(2:ℝ)^j)/2))
          (fun x => (if (L0/(2:ℝ)^j)/2 < w (x,t) ∧
              w (x,t) < L0/(2:ℝ)^j then -G (x,t) else 0).toVec) ∧
        ((L0/(2:ℝ)^j)/2 *
          (volume {x : PParabolic.Space n | (∀ i, |x i| < 4) ∧
            w (x,t) ≤ (L0/(2:ℝ)^j)/2}).toReal ≤
          8*(1+β⁻¹) * ∑ i : Fin n,
            ∫ x in {x : PParabolic.Space n | ∀ i, |x i| < 4},
              |if (L0/(2:ℝ)^j)/2 < w (x,t) ∧
                w (x,t) < L0/(2:ℝ)^j then -G (x,t) i else 0|)) := by
  obtain ⟨G, hRaw, hfracBand, hclaims⟩ :=
    dr64_step1_claim2_fully_exported hn hp m L0 β S hL0 hβ hβ1 hS
      U hcontain w hw hfrac
  exact ⟨G, hRaw, hfracBand, hclaims⟩

end Wiener


namespace Wiener

/-- For the original weak-supersolution data, the structural cutoff constant
is fixed before the data, and the same raw gradient is used in the intrinsic
rescaling and transported low-set estimate. -/
private theorem dr64_step1_claim4_node {n : ℕ} (hn : 1 ≤ n) {p : PParabolic.Exponent}
    (hp : 2 < p.val) (m : ℕ) (hm : 1 ≤ m) (L0 β S : ℝ)
    (hL0 : 0 < L0) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hS : S = 8*(L0/(2:ℝ)^m)^(2-p.val)) :
    ∃ C0 : ℝ, 0 < C0 ∧
      let D : Set (PParabolic.Space n) := Metric.ball (0:PParabolic.Space n) 4
      let H : ℝ := 8*(1+β⁻¹)*(n:ℝ)
      let E : ℝ := 8*C0/(7*(volume D).toReal)
      let r : ℝ := (p.val-1)/p.val
      let K : ℝ := (2*H)^(p.val/(p.val-1))*E^(1/(p.val-1))
      let Cscale : ℝ := (volume D).toReal*(1+(K*2)^r)
      Cscale = (volume D).toReal*(1+(K*2)^r) ∧ 0 < Cscale ∧
      ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
        {x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioo (0:ℝ) S ⊆ U →
        ∀ (w : PParabolic.Space n × ℝ → ℝ),
          PParabolic.IsWeakSupersolution p U w →
          (∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
            {x : PParabolic.Space n | ∀ i, |x i| < 16} 0 S, 0 ≤ w z) →
          (∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) S),
            β*(volume {x : PParabolic.Space n | ∀ i, |x i| < 4}).toReal ≤
              (volume {x | (∀ i, |x i| < 4) ∧ L0 < w (x,t)}).toReal) →
          ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
            PParabolic.IsWeakSupersolutionWith p U w G ∧
            (let k : ℝ := L0/(2:ℝ)^m
             let τ : ℝ := k^(2-p.val)
             let F : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ :=
               PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0:PParabolic.Space n) 0 1 τ
             let z : PParabolic.Space n × ℝ → ℝ :=
               PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue 0 0 1 τ k w
             let U' : Set (PParabolic.Space n × ℝ) := F ⁻¹' U
             let B : Set (PParabolic.Space n × ℝ) :=
               {x : PParabolic.Space n | ∀ i, |x i| < 4} ×ˢ Ioo (1:ℝ) 8
             PParabolic.IsWeakSupersolutionWith p U w G ∧
             PParabolic.IsWeakSupersolutionWith p U' z
               (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient 0 0 1 τ k G) ∧
             PParabolic.IsWeakSupersolution p U' z ∧
             B ⊆ U' ∧
             (∀ᵐ y ∂volume.restrict B, 0 ≤ z y) ∧
             volume {y : PParabolic.Space n × ℝ |
               y ∈ PParabolic.spaceTimeCylinder (Metric.ball (0:PParabolic.Space n) 4) 1 8 ∧ z y ≤ 1} ≤
               ENNReal.ofReal (8*Cscale*(m:ℝ)^(-((p.val-1)/p.val)))) := by
  obtain ⟨C0,hC0,hCspec⟩ := PParabolic.Regularity.Internal.dr64_step1_claim1 hn p hp
  let D : Set (PParabolic.Space n) := Metric.ball (0:PParabolic.Space n) 4
  let H : ℝ := 8*(1+β⁻¹)*(n:ℝ)
  let E : ℝ := 8*C0/(7*(volume D).toReal)
  let r : ℝ := (p.val-1)/p.val
  let K : ℝ := (2*H)^(p.val/(p.val-1))*E^(1/(p.val-1))
  let Cscale : ℝ := (volume D).toReal*(1+(K*2)^r)
  have hDposENN : 0 < volume D := Metric.measure_ball_pos volume 0 (by norm_num)
  have hDtop : volume D ≠ ∞ :=
    (Metric.isBounded_ball : Bornology.IsBounded D).measure_lt_top.ne
  have hDpos : 0 < (volume D).toReal := ENNReal.toReal_pos hDposENN.ne' hDtop
  have hV : (volume D).toReal = (2*4:ℝ)^n := by
    dsimp [D]
    rw [← dr64_coordinate_cube_eq_ball 4 (by norm_num)]
    exact PParabolic.Regularity.Internal.dr6_1_cube_volume (by norm_num)
  have hSpos : 0 < S := by rw [hS]; positivity
  have hmpos : 0 < (m:ℝ) := by exact_mod_cast hm
  have hH : 0 < H := by dsimp [H]; positivity
  have hE : 0 < E := by dsimp [E]; positivity
  have hr : 0 < r := by
    dsimp [r]
    have hp1 : 1 < p.val := lt_trans (by norm_num) hp
    exact div_pos (by linarith) (by linarith)
  have hK : 0 < K := by dsimp [K]; positivity
  have hCscale : 0 < Cscale := by dsimp [Cscale]; positivity
  refine ⟨C0,hC0,?_,?_⟩
  · rfl
  · refine ⟨hCscale, ?_⟩
    intro U hU hcontain w hw hnon hfrac
    obtain ⟨η,θ,Lη,Lθ,hη,hcη,hsη,hη01,hηone,hηlip,hηderiv,
      hθ,hcθ,hsθ,hθ01,hθone,hθlip,hθderiv,hdata⟩ :=
        hCspec m hm L0 hL0 S hS
    obtain ⟨G,hRaw,hBands⟩ := hdata U hU hcontain w hw hnon
    have hBandEnergy : ∀ j ≤ m,
        (∫⁻ z in {x : PParabolic.Space n | ∀ i, |x i| < 4} ×ˢ Ioo (S/8) S,
          ENNReal.ofReal (‖if w z < L0/(2:ℝ)^j then -G z else 0‖^p.val)
            ∂volume ≤ ENNReal.ofReal (C0*(L0/(2:ℝ)^j)^p.val*S)) := by
      intro j hj
      exact (hBands j hj).2.2
    have hlowReal := dr64_step1_lowset_from_fixed_band_data hn hp m hm
      L0 β S C0 hL0 hβ hβ1 hC0 hS U hcontain w G hRaw hnon hfrac hBandEnergy
    have hlowReal' :
        (volume.restrict (PParabolic.spaceTimeCylinder D (S/8) S)).real
          {z | w z ≤ L0/(2:ℝ)^m} ≤ Cscale*S*(m:ℝ)^(-r) := by
      simpa [D,H,E,r,K,Cscale] using hlowReal
    let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder D (S/8) S
    have hQmeas : MeasurableSet Q := by
      dsimp [Q,PParabolic.spaceTimeCylinder]
      exact measurableSet_ball.prod measurableSet_Ioo
    have hQtop : volume Q ≠ ∞ := by
      dsimp [Q,PParabolic.spaceTimeCylinder]
      exact (Metric.isBounded_ball.prod (Metric.isBounded_Ioo (S/8) S)).measure_lt_top.ne
    have hQsub : Q ⊆ U := by
      intro z hz
      change z.1 ∈ D ∧ z.2 ∈ Ioo (S/8) S at hz
      have hx : z.1 ∈ {x : PParabolic.Space n | ∀ i, |x i| < 4} := by
        simpa [D,dr64_coordinate_cube_eq_ball 4 (by norm_num)] using hz.1
      exact hcontain ⟨by intro i; exact lt_trans (hx i) (by norm_num : (4:ℝ)<16),
        ⟨by linarith [hz.2.1],hz.2.2⟩⟩
    have hW : AEStronglyMeasurable w (volume.restrict Q) :=
      hRaw.1.1.mono_measure (Measure.restrict_mono hQsub le_rfl)
    have hbound : volume {z : PParabolic.Space n × ℝ | z ∈ Q ∧ w z ≤ L0/(2:ℝ)^m} ≤
        ENNReal.ofReal (Cscale*S*(m:ℝ)^(-r)) := by
      have hpowm : 0 < (m:ℝ)^(-r) := Real.rpow_pos_of_pos hmpos _
      have hnonneg : 0 ≤ Cscale*S*(m:ℝ)^(-r) := by positivity
      exact dr64_restricted_real_bound_to_volume volume Q hQmeas hQtop w
        (L0/(2:ℝ)^m) (Cscale*S*(m:ℝ)^(-r)) hW hnonneg hlowReal'
    have hk : 0 < L0/(2:ℝ)^m := by positivity
    have hSk : S = 8*(L0/(2:ℝ)^m)^(2-p.val) := hS
    have hscaled := PParabolic.Regularity.Internal.dr64_step1_claim4_fully_exported p (L0/(2:ℝ)^m) S
      Cscale m hk hSk U hcontain w G hRaw hnon hbound
    exact ⟨G,hRaw,by simpa [D,Cscale,hV,H,E,r,K] using hscaled⟩

end Wiener

namespace Wiener

/-- The source time scale dominates every preceding level's intrinsic time. -/
private theorem dr64_level_intrinsic_time (p L S : ℝ) (hp : 2 < p) (hL : 0 < L)
    (j m : ℕ) (hjm : j ≤ m) (hS : S = 8 * (L / (2 : ℝ) ^ m) ^ (2-p)) :
    (L / (2 : ℝ) ^ j) ^ (2-p) ≤ S := by
  have hkm : 0 < L / (2 : ℝ) ^ m := by positivity
  have hlevels := dr64_level_scale p L hp hL j m hjm
  have hpow := Real.rpow_le_rpow_of_nonpos hkm hlevels.2.1 (by linarith : 2-p ≤ 0)
  rw [hS]
  have hnonneg : 0 ≤ (L / (2 : ℝ) ^ m) ^ (2-p) := by positivity
  nlinarith

end Wiener

namespace Wiener

theorem _root_.PParabolic.Regularity.Internal.dr64_coordinate_cube_eq_ball_export {n : ℕ} (r : ℝ) (hr : 0 < r) :
    {x : PParabolic.Space n | ∀ i, |x i| < r} = Metric.ball (0 : PParabolic.Space n) r := by
  exact Wiener.dr64_coordinate_cube_eq_ball r hr

end Wiener

namespace Wiener

theorem _root_.PParabolic.Regularity.Internal.dr64_closure_cube8_subset_cube16_export {n : ℕ} :
    closure {x : PParabolic.Space n | ∀ i, |x i| < 8} ⊆ {x : PParabolic.Space n | ∀ i, |x i| < 16} := by
  simpa [Wiener.dr64Cube] using (Wiener.dr64_closure_cube8_subset_cube16 (n := n))

end Wiener

namespace Wiener

theorem _root_.PParabolic.Regularity.Internal.dr64_cylinderMeasure_univ_export {n : ℕ} (D : Set (PParabolic.Space n)) (a b : ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b Set.univ =
      volume D * ENNReal.ofReal (b-a) := by
  exact Wiener.dr64_cylinderMeasure_univ D a b

end Wiener

namespace Wiener

theorem _root_.PParabolic.Regularity.Internal.dr64_raw_energy_restrict_open_export {n : ℕ} {p : PParabolic.Exponent}
    {U V : Set (PParabolic.Space n × ℝ)} {w : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hVU : V ⊆ U)
    (hRaw : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U w G) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p V w G := by
  exact Wiener.dr64_raw_energy_restrict_open hVU hRaw

end Wiener

namespace Wiener

theorem _root_.PParabolic.Regularity.Internal.dr64_step1_claim2_for_raw_export {n : ℕ} (hn : 1 ≤ n) {p : PParabolic.Exponent}
    (_hp : 2 < p.val) (m : ℕ) (L0 β S : ℝ)
    (hL0 : 0 < L0) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hS : S = 8*(L0/(2:ℝ)^m)^(2-p.val))
    (U : Set (PParabolic.Space n × ℝ))
    (hcontain : {x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioo (0:ℝ) S ⊆ U)
    (w : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hRaw : PParabolic.IsWeakSupersolutionWith p U w G)
    (hfrac : ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) S),
      β*(volume {x : PParabolic.Space n | ∀ i, |x i| < 4}).toReal ≤
        (volume {x | (∀ i, |x i| < 4) ∧ L0 < w (x,t)}).toReal) :
    ∀ᵐ t ∂volume.restrict (Ioo (S/8) S), ∀ j < m,
        ((L0/(2:ℝ)^j)/2 *
          (volume {x : PParabolic.Space n | (∀ i, |x i| < 4) ∧ w (x,t) ≤ (L0/(2:ℝ)^j)/2}).toReal ≤
          8*(1+β⁻¹) * ∑ i : Fin n,
            ∫ x in {x : PParabolic.Space n | ∀ i, |x i| < 4},
              |if (L0/(2:ℝ)^j)/2 < w (x,t) ∧ w (x,t) < L0/(2:ℝ)^j then
                -G (x,t) i else 0|) := by
  exact Wiener.dr64_step1_claim2_for_raw hn _hp m L0 β S hL0 hβ hβ1 hS U hcontain w G hRaw hfrac

end Wiener

namespace Wiener

theorem _root_.PParabolic.Regularity.Internal.dr64_real_integrable_of_lintegral_bound_export {α : Type*}
    [MeasurableSpace α] (μ : Measure α) (f : α → ℝ)
    (hf : AEStronglyMeasurable f μ)
    (hf0 : ∀ᵐ x ∂μ, 0 ≤ f x) (B : ℝ) (hB : 0 ≤ B)
    (hbound : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal B) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ B := by
  exact Wiener.dr64_real_integrable_of_lintegral_bound μ f hf hf0 B hB hbound

end Wiener

namespace Wiener

theorem _root_.PParabolic.Regularity.Internal.dr64_claim2_to_vector_bands_export {n : ℕ} (hn : 1 ≤ n)
    {p : PParabolic.Exponent} (hp : 2 < p.val) (m : ℕ) (L0 β S : ℝ)
    (hL0 : 0 < L0) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hS : S = 8*(L0/(2:ℝ)^m)^(2-p.val))
    (U : Set (PParabolic.Space n × ℝ))
    (hcontain : {x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioo (0:ℝ) S ⊆ U)
    (w : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hRaw : PParabolic.IsWeakSupersolutionWith p U w G)
    (hfrac : ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) S),
      β*(volume {x : PParabolic.Space n | ∀ i, |x i| < 4}).toReal ≤
        (volume {x | (∀ i, |x i| < 4) ∧ L0 < w (x,t)}).toReal) :
    ∀ᵐ t ∂volume.restrict (Ioo (S/8) S), ∀ j < m,
      ((L0/(2:ℝ)^j)/2 *
        (PParabolic.FunctionSpaces.spatialMeasure (Metric.ball (0:PParabolic.Space n) 4)).real
          {x | w (x,t) < L0/(2:ℝ)^(j+1)} ≤
        (8*(1+β⁻¹)*(n:ℝ)) *
          ∫ x in {x | L0/(2:ℝ)^(j+1) ≤ w (x,t) ∧
            w (x,t) < L0/(2:ℝ)^j}, ‖G (x,t)‖
              ∂PParabolic.FunctionSpaces.spatialMeasure (Metric.ball (0:PParabolic.Space n) 4)) := by
  exact Wiener.dr64_claim2_to_vector_bands hn hp m L0 β S hL0 hβ hβ1 hS U hcontain w G hRaw hfrac

end Wiener

namespace Wiener

theorem _root_.PParabolic.Regularity.Internal.dr64_holder_lintegral_bound_export
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (p q : ℝ) (hp : 0 < p) (hq : 0 < q)
    (hpq : p.HolderConjugate q) (f : α → ℝ)
    (hf : AEMeasurable f μ) (E V : ℝ)
    (henergy : ∫⁻ x, (‖f x‖ₑ)^p ∂μ ≤ ENNReal.ofReal E)
    (hmeasure : μ Set.univ ≤ ENNReal.ofReal V) :
    ∫⁻ x, ‖f x‖ₑ ∂μ ≤
      (ENNReal.ofReal E)^(1/p)*(ENNReal.ofReal V)^(1/q) := by
  exact Wiener.dr64_holder_lintegral_bound p q hp hq hpq f hf E V henergy hmeasure

end Wiener

namespace Wiener

theorem _root_.PParabolic.Regularity.Internal.dr64_level_scale_export (p L : ℝ) (hp : 2 < p) (hL : 0 < L)
    (j m : ℕ) (hjm : j ≤ m) :
    let kj : ℝ := L / (2 : ℝ) ^ j
    let km : ℝ := L / (2 : ℝ) ^ m
    0 < km ∧ km ≤ kj ∧ kj ^ (2 : ℝ) ≤ kj ^ p * (8 * km ^ (2-p)) := by
  exact Wiener.dr64_level_scale p L hp hL j m hjm

end Wiener

namespace Wiener

theorem _root_.PParabolic.Regularity.Internal.dr64_step1_claim3a_integrate_slices_export
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    (f g : α × β → ℝ)
    (hf : Integrable f (μ.prod ν)) (hg : Integrable g (μ.prod ν))
    (hfg : ∀ᵐ t ∂ν, (∫ x, f (x,t) ∂μ) ≤ ∫ x, g (x,t) ∂μ) :
    (∫ z, f z ∂(μ.prod ν)) ≤ ∫ z, g z ∂(μ.prod ν) := by
  exact Wiener.dr64_step1_claim3a_integrate_slices f g hf hg hfg

end Wiener

namespace Wiener

theorem _root_.PParabolic.Regularity.Internal.dr64_step1_claim2_fixed_raw {n : ℕ} (hn : 1 ≤ n) {p : PParabolic.Exponent}
    (_hp : 2 < p.val) (m : ℕ) (L0 β S : ℝ)
    (hL0 : 0 < L0) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hS : S = 8*(L0/(2:ℝ)^m)^(2-p.val))
    (U : Set (PParabolic.Space n × ℝ))
    (hcontain : {x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioo (0:ℝ) S ⊆ U)
    (w : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hRaw : PParabolic.IsWeakSupersolutionWith p U w G)
    (hfrac : ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) S),
      β*(volume {x : PParabolic.Space n | ∀ i, |x i| < 4}).toReal ≤
        (volume {x | (∀ i, |x i| < 4) ∧ L0 < w (x,t)}).toReal) :
    PParabolic.IsWeakSupersolutionWith p U w G ∧
      (∀ᵐ t ∂volume.restrict (Ioo (S/8) S),
        β*(volume {x : PParabolic.Space n | ∀ i, |x i| < 4}).toReal ≤
          (volume {x | (∀ i, |x i| < 4) ∧ L0 < w (x,t)}).toReal) ∧
      (∀ᵐ t ∂volume.restrict (Ioo (S/8) S), ∀ j < m,
        (∀ x, L0 < w (x,t) →
          min (max (L0/(2:ℝ)^j-w (x,t)) 0) ((L0/(2:ℝ)^j)/2) = 0) ∧
        (∀ x, w (x,t) ≤ (L0/(2:ℝ)^j)/2 →
          min (max (L0/(2:ℝ)^j-w (x,t)) 0) ((L0/(2:ℝ)^j)/2) =
            (L0/(2:ℝ)^j)/2) ∧
        PParabolic.FunctionSpaces.HasWeakGradientOn {x : PParabolic.Space n | ∀ i, |x i| < 4}
          (fun x => min (max (L0/(2:ℝ)^j-w (x,t)) 0) ((L0/(2:ℝ)^j)/2))
          (fun x => (if (L0/(2:ℝ)^j)/2 < w (x,t) ∧
              w (x,t) < L0/(2:ℝ)^j then -G (x,t) else 0).toVec) ∧
        ((L0/(2:ℝ)^j)/2 *
          (volume {x : PParabolic.Space n | (∀ i, |x i| < 4) ∧
            w (x,t) ≤ (L0/(2:ℝ)^j)/2}).toReal ≤
          8*(1+β⁻¹) * ∑ i : Fin n,
            ∫ x in {x : PParabolic.Space n | ∀ i, |x i| < 4},
              |if (L0/(2:ℝ)^j)/2 < w (x,t) ∧
                w (x,t) < L0/(2:ℝ)^j then -G (x,t) i else 0|)) := by
  classical
  have hSpos : 0 < S := by rw [hS]; positivity
  let B : Set (PParabolic.Space n) := Wiener.dr64Cube (n := n) 4
  have hBopen : IsOpen B :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.source_cube_open_compact (n := n)
      (by norm_num : (0:ℝ)<4)).1
  have hBcompact : IsCompact (closure B) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.source_cube_open_compact (n := n)
      (by norm_num : (0:ℝ)<4)).2
  have hB16 : closure B ⊆ Wiener.dr64Cube (n := n) 16 := by
    have hB8 : B ⊆ Wiener.dr64Cube (n := n) 8 := by
      intro x hx i
      exact lt_trans (hx i) (by norm_num : (4:ℝ)<8)
    exact (closure_mono hB8).trans Wiener.dr64_closure_cube8_subset_cube16
  have hfracBand : ∀ᵐ t ∂volume.restrict (Ioo (S/8) S),
      β*(volume B).toReal ≤ (volume {x | x ∈ B ∧ L0 < w (x,t)}).toReal := by
    have hsub : Ioo (S/8) S ⊆ Ioo (0:ℝ) S := by
      intro t ht
      exact ⟨by linarith [hSpos,ht.1],ht.2⟩
    filter_upwards [hfrac.filter_mono
      (ae_mono (Measure.restrict_mono hsub le_rfl))] with t ht
    simpa [B,Wiener.dr64Cube] using ht
  have hcover := Wiener.dr64TimeWindow_cover hSpos
  have hN : ∀ N : ℕ, ∀ j < m,
      ∀ᵐ t ∂volume.restrict (Wiener.dr64TimeWindow S N),
        (∀ x, L0 < w (x,t) →
          min (max (L0/(2:ℝ)^j-w (x,t)) 0) ((L0/(2:ℝ)^j)/2) = 0) ∧
        (∀ x, w (x,t) ≤ (L0/(2:ℝ)^j)/2 →
          min (max (L0/(2:ℝ)^j-w (x,t)) 0) ((L0/(2:ℝ)^j)/2) =
            (L0/(2:ℝ)^j)/2) ∧
        PParabolic.FunctionSpaces.HasWeakGradientOn B
          (fun x => min (max (L0/(2:ℝ)^j-w (x,t)) 0) ((L0/(2:ℝ)^j)/2))
          (fun x => (if (L0/(2:ℝ)^j)/2 < w (x,t) ∧
              w (x,t) < L0/(2:ℝ)^j then -G (x,t) else 0).toVec) ∧
        ((L0/(2:ℝ)^j)/2 *
          (volume {x | x ∈ B ∧ w (x,t) ≤ (L0/(2:ℝ)^j)/2}).toReal ≤
          8*(1+β⁻¹) * ∑ i : Fin n,
            ∫ x in B,
              |if (L0/(2:ℝ)^j)/2 < w (x,t) ∧
                w (x,t) < L0/(2:ℝ)^j then -G (x,t) i else 0|) := by
    intro N j hj
    let a : ℝ := S/8 + S/(8*((N:ℝ)+1))
    let b : ℝ := S-S/(8*((N:ℝ)+1))
    have hbounds := Wiener.dr64TimeWindow_bounds hSpos N
    have ha : 0 < a := by simpa [a] using hbounds.1
    have hab : a < b := by simpa [a,b] using hbounds.2.1
    have hb : b < S := by simpa [b] using hbounds.2.2
    have hQ : closure B ×ˢ Icc a b ⊆ U := by
      intro z hz
      have hx : z.1 ∈ Wiener.dr64Cube (n := n) 16 := hB16 hz.1
      have ht : z.2 ∈ Ioo (0:ℝ) S :=
        ⟨lt_of_lt_of_le ha hz.2.1,lt_of_le_of_lt hz.2.2 hb⟩
      exact hcontain ⟨hx,ht⟩
    have hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p B a b w G :=
      hRaw.1.2.2 B hBopen hBcompact a b hab hQ
    have hfracab : ∀ᵐ t ∂volume.restrict (Ioo a b),
        β*(volume B).toReal ≤
          (volume {x | x ∈ B ∧ L0 < w (x,t)}).toReal := by
      have hsub : Ioo a b ⊆ Ioo (0:ℝ) S := by
        intro t ht
        exact ⟨lt_trans ha ht.1,lt_trans ht.2 hb⟩
      exact hfrac.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
    have hslice := Wiener.dr64_fixed_slice_poincare hn hE L0 β
      (L0/(2:ℝ)^j) hβ hβ1 (by positivity) (by
        have hpow : (1:ℝ) ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
        exact div_le_self hL0.le hpow) hfracab
    have hwindow : Wiener.dr64TimeWindow S N ⊆ Ioo a b := by
      intro t ht
      have hbd := Wiener.dr64TimeWindow_bounds hSpos N
      exact ⟨by simpa [a] using ht.1,by simpa [b] using ht.2⟩
    have hslice' := hslice.filter_mono
      (ae_mono (Measure.restrict_mono hwindow le_rfl))
    filter_upwards [hslice'] with t ht
    rcases ht with ⟨hzero,hsaturate,hgradient,hpoint⟩
    refine ⟨?_,?_,?_,?_⟩
    · intro x hx
      exact hzero x hx
    · exact hsaturate
    · simpa [B,Wiener.dr64Cube] using hgradient
    · simpa [B,Wiener.dr64Cube,show 2*4*(1+β⁻¹)=8*(1+β⁻¹) by ring] using hpoint
  have hNall : ∀ N : ℕ,
      ∀ᵐ t ∂volume.restrict (Wiener.dr64TimeWindow S N), ∀ j < m,
        (∀ x, L0 < w (x,t) →
          min (max (L0/(2:ℝ)^j-w (x,t)) 0) ((L0/(2:ℝ)^j)/2) = 0) ∧
        (∀ x, w (x,t) ≤ (L0/(2:ℝ)^j)/2 →
          min (max (L0/(2:ℝ)^j-w (x,t)) 0) ((L0/(2:ℝ)^j)/2) =
            (L0/(2:ℝ)^j)/2) ∧
        PParabolic.FunctionSpaces.HasWeakGradientOn B
          (fun x => min (max (L0/(2:ℝ)^j-w (x,t)) 0) ((L0/(2:ℝ)^j)/2))
          (fun x => (if (L0/(2:ℝ)^j)/2 < w (x,t) ∧
              w (x,t) < L0/(2:ℝ)^j then -G (x,t) else 0).toVec) ∧
        ((L0/(2:ℝ)^j)/2 *
          (volume {x | x ∈ B ∧ w (x,t) ≤ (L0/(2:ℝ)^j)/2}).toReal ≤
          8*(1+β⁻¹) * ∑ i : Fin n,
            ∫ x in B,
              |if (L0/(2:ℝ)^j)/2 < w (x,t) ∧
                w (x,t) < L0/(2:ℝ)^j then -G (x,t) i else 0|) := by
    intro N
    apply (ae_all_iff).2
    intro j
    by_cases hj : j < m
    · filter_upwards [hN N j hj] with t ht
      intro _
      exact ht
    · filter_upwards with t
      intro hj'
      exact False.elim (hj hj')
  have htime : ∀ᵐ t ∂volume.restrict (Ioo (S/8) S), ∀ j < m,
      (∀ x, L0 < w (x,t) →
        min (max (L0/(2:ℝ)^j-w (x,t)) 0) ((L0/(2:ℝ)^j)/2) = 0) ∧
      (∀ x, w (x,t) ≤ (L0/(2:ℝ)^j)/2 →
        min (max (L0/(2:ℝ)^j-w (x,t)) 0) ((L0/(2:ℝ)^j)/2) =
          (L0/(2:ℝ)^j)/2) ∧
      PParabolic.FunctionSpaces.HasWeakGradientOn B
        (fun x => min (max (L0/(2:ℝ)^j-w (x,t)) 0) ((L0/(2:ℝ)^j)/2))
        (fun x => (if (L0/(2:ℝ)^j)/2 < w (x,t) ∧
            w (x,t) < L0/(2:ℝ)^j then -G (x,t) else 0).toVec) ∧
      ((L0/(2:ℝ)^j)/2 *
        (volume {x | x ∈ B ∧ w (x,t) ≤ (L0/(2:ℝ)^j)/2}).toReal ≤
        8*(1+β⁻¹) * ∑ i : Fin n,
          ∫ x in B,
            |if (L0/(2:ℝ)^j)/2 < w (x,t) ∧
              w (x,t) < L0/(2:ℝ)^j then -G (x,t) i else 0|) := by
    rw [← hcover]
    exact (ae_restrict_iUnion_iff (Wiener.dr64TimeWindow S) _).2 hNall
  refine ⟨hRaw,hfracBand,?_⟩
  filter_upwards [htime] with t ht
  intro j hj
  rcases ht j hj with ⟨hz,hs,hg,hi⟩
  exact ⟨hz,hs,by simpa [B,Wiener.dr64Cube] using hg,
    by simpa [B,Wiener.dr64Cube] using hi⟩


end Wiener

namespace Wiener

private theorem dr64_strict_coordinates_to_vector {n : ℕ}
    (μ : Measure (PParabolic.Space n)) (w : PParabolic.Space n → ℝ) (G : PParabolic.Space n → PParabolic.HilbertVec n)
    (klo khi : ℝ) (hw : AEMeasurable w μ) (hG : Integrable G μ)
    (_hzero : ∀ᵐ x ∂μ, w x = klo → G x = 0) :
    ∑ i : Fin n, ∫ x,
      |if klo < w x ∧ w x < khi then -G x i else 0| ∂μ ≤
      (n:ℝ) * ∫ x in {x | klo < w x ∧ w x < khi}, ‖G x‖ ∂μ := by
  classical
  let B0 : Set (PParabolic.Space n) := {x | klo < w x ∧ w x < khi}
  let B1 : Set (PParabolic.Space n) := {x | klo < w x ∧ w x < khi}
  have hB1 : NullMeasurableSet B1 μ := by
    dsimp [B1]
    exact (nullMeasurableSet_lt aemeasurable_const hw).inter
      (nullMeasurableSet_lt hw aemeasurable_const)
  have hGtoVec : Integrable (fun x => (G x).toVec) μ :=
    (PParabolic.HilbertVec.continuousLinearEquivVec n).toContinuousLinearMap.integrable_comp hG
  have hcoord : ∀ i : Fin n, Integrable (fun x => G x i) μ := by
    intro i
    simpa only [PParabolic.HilbertVec.toVec] using (integrable_pi_iff.mp hGtoVec) i
  have hcoord_le (i : Fin n) :
      ∫ x, |if klo < w x ∧ w x < khi then -G x i else 0| ∂μ ≤
        ∫ x in B0, ‖G x‖ ∂μ := by
    have hBiden : (fun x =>
        |if klo < w x ∧ w x < khi then -G x i else 0|) =ᵐ[μ]
        fun x => B1.indicator (fun x => |G x i|) x := by
      filter_upwards with x
      by_cases hlow : klo < w x
      · by_cases hhi : w x < khi
        · simp [B1, hlow, hhi]
        · simp [B1, hlow, hhi]
      · simp [B1, hlow]
    have hseteq : ∫ x in B1, |G x i| ∂μ = ∫ x in B0, |G x i| ∂μ := by rfl
    have hcoordB : Integrable (fun x => |G x i|) (μ.restrict B0) :=
      (hcoord i).abs.mono_measure Measure.restrict_le_self
    have hnormB : Integrable (fun x => ‖G x‖) (μ.restrict B0) :=
      hG.norm.mono_measure Measure.restrict_le_self
    have hpoint : ∀ x, |G x i| ≤ ‖G x‖ := by
      intro x
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (G x) i
    calc
      ∫ x, |if klo < w x ∧ w x < khi then -G x i else 0| ∂μ
          = ∫ x, B1.indicator (fun x => |G x i|) x ∂μ :=
              integral_congr_ae hBiden
      _ = ∫ x in B1, |G x i| ∂μ := integral_indicator₀ hB1
      _ = ∫ x in B0, |G x i| ∂μ := hseteq
      _ ≤ ∫ x in B0, ‖G x‖ ∂μ := integral_mono hcoordB hnormB
          (fun x => hpoint x)
  calc
    ∑ i : Fin n, ∫ x,
        |if klo < w x ∧ w x < khi then -G x i else 0| ∂μ
      ≤ ∑ i : Fin n, ∫ x in B0, ‖G x‖ ∂μ := Finset.sum_le_sum
          (fun i hi => hcoord_le i)
    _ = (n:ℝ) * ∫ x in B0, ‖G x‖ ∂μ := by simp



private theorem dr64_strict_slice_vector {n : ℕ}
    (μ : Measure (PParabolic.Space n)) [IsFiniteMeasure μ]
    (w : PParabolic.Space n → ℝ) (G : PParabolic.Space n → PParabolic.HilbertVec n)
    (klo H : ℝ) (_hklo : 0 ≤ klo) (hH : 0 ≤ H)
    (hpoint : klo/2 * (μ.real {x | w x ≤ klo/2}) ≤
      H * ∑ i : Fin n, ∫ x,
        |if klo/2 < w x ∧ w x < klo then -G x i else 0| ∂μ)
    (hw : AEMeasurable w μ) (hG : Integrable G μ)
    (hzero : ∀ᵐ x ∂μ, w x = klo/2 → G x = 0) :
    klo/2 * (μ.real {x | w x ≤ klo/2}) ≤
      (H*(n:ℝ)) * ∫ x in {x | klo/2 < w x ∧ w x < klo}, ‖G x‖ ∂μ := by
  have hband := dr64_strict_coordinates_to_vector μ w G (klo/2) klo hw hG hzero
  calc
    klo/2 * (μ.real {x | w x ≤ klo/2}) ≤
        H * ∑ i : Fin n, ∫ x,
          |if klo/2 < w x ∧ w x < klo then -G x i else 0| ∂μ := hpoint
    _ ≤ H * ((n:ℝ) * ∫ x in {x | klo/2 < w x ∧ w x < klo}, ‖G x‖ ∂μ) :=
      mul_le_mul_of_nonneg_left hband hH
    _ = (H*(n:ℝ)) * ∫ x in {x | klo/2 < w x ∧ w x < klo}, ‖G x‖ ∂μ := by ring


theorem _root_.PParabolic.Regularity.Internal.dr64_claim2_to_strict_vector_bands {n : ℕ} (hn : 1 ≤ n)
    {p : PParabolic.Exponent} (hp : 2 < p.val) (m : ℕ) (L0 β S : ℝ)
    (hL0 : 0 < L0) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hS : S = 8*(L0/(2:ℝ)^m)^(2-p.val))
    (U : Set (PParabolic.Space n × ℝ))
    (hcontain : {x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioo (0:ℝ) S ⊆ U)
    (w : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hRaw : PParabolic.IsWeakSupersolutionWith p U w G)
    (hfrac : ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) S),
      β*(volume {x : PParabolic.Space n | ∀ i, |x i| < 4}).toReal ≤
        (volume {x | (∀ i, |x i| < 4) ∧ L0 < w (x,t)}).toReal) :
    ∀ᵐ t ∂volume.restrict (Ioo (S/8) S), ∀ j < m,
      ((L0/(2:ℝ)^j)/2 *
        (PParabolic.FunctionSpaces.spatialMeasure (Metric.ball (0:PParabolic.Space n) 4)).real
          {x | w (x,t) ≤ L0/(2:ℝ)^(j+1)} ≤
        (8*(1+β⁻¹)*(n:ℝ)) *
          ∫ x in {x | L0/(2:ℝ)^(j+1) < w (x,t) ∧
            w (x,t) < L0/(2:ℝ)^j}, ‖G (x,t)‖
              ∂PParabolic.FunctionSpaces.spatialMeasure (Metric.ball (0:PParabolic.Space n) 4)) := by
  have hSpos : 0 < S := by rw [hS]; positivity
  let B : Set (PParabolic.Space n) := Wiener.dr64Cube 4
  have hBopen : IsOpen B :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.source_cube_open_compact (n := n)
      (by norm_num : (0:ℝ) < 4)).1
  have hBcompact : IsCompact (closure B) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.source_cube_open_compact (n := n)
      (by norm_num : (0:ℝ) < 4)).2
  have hBbound : Bornology.IsBounded B := hBcompact.isBounded.subset subset_closure
  let : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.mpr hBbound.measure_lt_top.ne
  have hB8 : B ⊆ Wiener.dr64Cube (n := n) 8 := by
    intro x hx i
    exact lt_trans (hx i) (by norm_num)
  have hspace : closure B ⊆ Wiener.dr64Cube (n := n) 16 :=
    (closure_mono hB8).trans (Wiener.dr64_closure_cube8_subset_cube16 (n := n))
  have hpointAll := Wiener.dr64_step1_claim2_for_raw hn hp m L0 β S hL0 hβ hβ1 hS
    U hcontain w G hRaw hfrac
  have hcover := Wiener.dr64TimeWindow_cover hSpos
  have hallN : ∀ N : ℕ,
      ∀ᵐ t ∂volume.restrict (Wiener.dr64TimeWindow S N), ∀ j < m,
        ((L0/(2:ℝ)^j)/2 *
          (PParabolic.FunctionSpaces.spatialMeasure (Metric.ball (0:PParabolic.Space n) 4)).real
            {x | w (x,t) ≤ L0/(2:ℝ)^(j+1)} ≤
          (8*(1+β⁻¹)*(n:ℝ)) *
            ∫ x in {x | L0/(2:ℝ)^(j+1) < w (x,t) ∧
              w (x,t) < L0/(2:ℝ)^j}, ‖G (x,t)‖
                ∂PParabolic.FunctionSpaces.spatialMeasure (Metric.ball (0:PParabolic.Space n) 4)) := by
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
    have hQ : closure B ×ˢ Icc a b ⊆ U := by
      intro z hz
      exact hcontain ⟨hspace hz.1, htime hz.2⟩
    let : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
      isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
    have hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p B a b w G :=
      hRaw.1.2.2 B hBopen hBcompact a b hab hQ
    have hGtMem : ∀ᵐ t ∂volume.restrict (Ioo a b),
        MemLp (fun x => G (x,t)) p.q (volume.restrict B) :=
      PParabolic.Analysis.Internal.ae_memLp_sections p hE.gradient_memLp
    have hWtMem : ∀ᵐ t ∂volume.restrict (Ioo a b),
        MemLp (fun x => w (x,t)) p.q (volume.restrict B) :=
      PParabolic.Analysis.Internal.ae_memLp_sections p hE.value_memLp
    have hzerAll : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ j < m,
        ∀ᵐ x ∂volume.restrict B,
          w (x,t) = (L0/(2:ℝ)^j)/2 → G (x,t) = 0 := by
      apply (ae_all_iff).2
      intro j
      by_cases hjm : j < m
      · filter_upwards [Wiener.dr64_level_zero_sections hE hBopen hBbound
          ((L0/(2:ℝ)^j)/2)] with t hzt
        exact fun _ => hzt
      · exact Filter.Eventually.of_forall (fun t hj => False.elim (hjm hj))
    have hpointN : ∀ᵐ t ∂volume.restrict (Wiener.dr64TimeWindow S N), ∀ j < m,
        ((L0/(2:ℝ)^j)/2 *
          (volume {x | x ∈ B ∧ w (x,t) ≤ (L0/(2:ℝ)^j)/2}).toReal ≤
          8*(1+β⁻¹) * ∑ i : Fin n,
            ∫ x in B,
              |if (L0/(2:ℝ)^j)/2 < w (x,t) ∧ w (x,t) < L0/(2:ℝ)^j then
                -G (x,t) i else 0|) := by
      have hNsub : Wiener.dr64TimeWindow S N ⊆ Ioo (S/8) S := by
        intro t ht
        exact ⟨lt_trans (by linarith [hbounds.1]) ht.1,
          lt_trans ht.2 (by linarith [hbounds.2.2])⟩
      exact hpointAll.filter_mono
        (ae_mono (Measure.restrict_mono hNsub le_rfl))
    filter_upwards [hpointN, hGtMem, hWtMem, hzerAll]
      with t ht hGt hWt hzts
    have hGint : Integrable (fun x => G (x,t)) (volume.restrict B) :=
      hGt.integrable p.q_one_lt.le
    have hwA : AEMeasurable (fun x => w (x,t)) (volume.restrict B) := hWt.aemeasurable
    intro j hj
    let kj : ℝ := L0/(2:ℝ)^j
    have hkj : 0 ≤ kj := by dsimp [kj]; positivity
    have hlowNull : NullMeasurableSet {x | w (x,t) ≤ kj/2}
        (volume.restrict B) := by
      exact nullMeasurableSet_le hwA aemeasurable_const
    have hlowMeasure :
        volume {x | x ∈ B ∧ w (x,t) ≤ kj/2} =
          (volume.restrict B) {x | w (x,t) ≤ kj/2} := by
      rw [Measure.restrict_apply₀ hlowNull]
      congr 1
      ext x
      simp [and_comm]
    have hlowReal :
        (volume {x | x ∈ B ∧ w (x,t) ≤ kj/2}).toReal =
          ((volume.restrict B).real {x | w (x,t) ≤ kj/2}) := by
      simp [Measure.real_def, hlowMeasure]
    have hpnt : kj/2 * ((volume.restrict B).real {x | w (x,t) ≤ kj/2}) ≤
        8*(1+β⁻¹) * ∑ i : Fin n,
          ∫ x in B,
            |if kj/2 < w (x,t) ∧ w (x,t) < kj then -G (x,t) i else 0| := by
      simpa [kj, hlowReal] using ht j hj
    have hvect := Wiener.dr64_strict_slice_vector (volume.restrict B) (fun x => w (x,t))
      (fun x => G (x,t)) kj (8*(1+β⁻¹)) hkj (by positivity) hpnt hwA hGint (hzts j hj)
    have hball : Metric.ball (0:PParabolic.Space n) 4 = B :=
      (Wiener.dr64_coordinate_cube_eq_ball 4 (by norm_num)).symm
    have hnext : L0/(2:ℝ)^(j+1) = kj/2 := by
      rw [pow_succ]
      dsimp [kj]
      field_simp
    simpa [kj, B, PParabolic.FunctionSpaces.spatialMeasure, hball, hnext] using hvect
  have htime : ∀ᵐ t ∂volume.restrict (Ioo (S/8) S), ∀ j < m,
      ((L0/(2:ℝ)^j)/2 *
        (PParabolic.FunctionSpaces.spatialMeasure (Metric.ball (0:PParabolic.Space n) 4)).real
          {x | w (x,t) ≤ L0/(2:ℝ)^(j+1)} ≤
        (8*(1+β⁻¹)*(n:ℝ)) *
          ∫ x in {x | L0/(2:ℝ)^(j+1) < w (x,t) ∧
            w (x,t) < L0/(2:ℝ)^j}, ‖G (x,t)‖
              ∂PParabolic.FunctionSpaces.spatialMeasure (Metric.ball (0:PParabolic.Space n) 4)) := by
    rw [← hcover]
    exact (ae_restrict_iUnion_iff (Wiener.dr64TimeWindow S) _).2 hallN
  exact htime


end Wiener
