/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Continuity.HomogeneousRegularity.SingularIteration
public import PParabolic.Regularity.Continuity.HomogeneousRegularity.LocallyUniformLimit
public import PParabolic.Regularity.Singular.Lower.Exponent
public import PParabolic.Regularity.Singular.Lower.FinalConsumer
public import PParabolic.Regularity.Singular.Mass.Consumer
public import PParabolic.Regularity.LocalEnergy.Weak.Continuous.CompactCylinder
public import PParabolic.Regularity.Degenerate.ReplacementFlux.AEOpenCover
public import PParabolic.Equation.Weak.Basic.Restriction
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
open Wiener Wiener.Evolution Wiener.LocalEnergy Wiener.LocalEnergy.Weak
  Wiener.LocalEnergy.Singular
namespace Wiener.LocalEnergy.Singular

private theorem exists_mem_of_ae_on_open {n : ℕ} (S : Set (PParabolic.Space n × ℝ))
    (hS : IsOpen S) (hne : S.Nonempty) (P Q : PParabolic.Space n × ℝ → Prop)
    (hP : ∀ᵐ z ∂volume.restrict S, P z)
    (hQ : ∀ᵐ z ∂volume.restrict S, Q z) :
    ∃ z, z ∈ S ∧ P z ∧ Q z := by
  have hvol : volume S ≠ 0 := hS.measure_ne_zero volume hne
  have hμ : volume.restrict S ≠ 0 := by
    intro hzero
    apply hvol
    have hUniv := congrArg (fun μ : Measure (PParabolic.Space n × ℝ) => μ univ) hzero
    simpa [Measure.restrict_apply_univ, hS.measurableSet] using hUniv
  have hGood : ∀ᵐ z ∂volume.restrict S, P z ∧ Q z := by
    filter_upwards [hP, hQ] with z hp hq
    exact ⟨hp, hq⟩
  have hnull : volume.restrict S {z | ¬(P z ∧ Q z)} = 0 := ae_iff.mp hGood
  by_contra hnone
  have hSsub : S ⊆ {z | ¬(P z ∧ Q z)} := by
    intro z hzS hPQ
    exact hnone ⟨z, hzS, hPQ.1, hPQ.2⟩
  have hzero : volume S = 0 := by
    apply le_antisymm
    · calc
        volume S = volume.restrict S S := by simp [Measure.restrict_apply, hS.measurableSet]
        _ ≤ volume.restrict S {z | ¬(P z ∧ Q z)} := measure_mono hSsub
        _ = 0 := hnull
    · positivity
  exact hvol hzero

private theorem exists_overlap_interval_values {n : ℕ}
    {u : PParabolic.Space n × ℝ → ℝ} {C D : Set (PParabolic.Space n × ℝ)}
    (hC : IsOpen C) (hD : IsOpen D)
    (hne : ∃ z, z ∈ C ∧ z ∈ D)
    {a b c d : ℝ}
    (hCae : ∀ᵐ z ∂volume.restrict C, a ≤ u z ∧ u z ≤ b)
    (hDae : ∀ᵐ z ∂volume.restrict D, c ≤ u z ∧ u z ≤ d) :
    ∃ z, a ≤ u z ∧ u z ≤ b ∧ c ≤ u z ∧ u z ≤ d := by
  let S := C ∩ D
  have hS : IsOpen S := hC.inter hD
  obtain ⟨z, hzS, hzC, hzD⟩ := exists_mem_of_ae_on_open S hS hne
    (fun z => a ≤ u z ∧ u z ≤ b) (fun z => c ≤ u z ∧ u z ≤ d)
    (ae_mono (Measure.restrict_mono inter_subset_left le_rfl) hCae)
    (ae_mono (Measure.restrict_mono inter_subset_right le_rfl) hDae)
  exact ⟨z, hzC.1, hzC.2, hzD.1, hzD.2⟩

private theorem interval_abs_distance_le {a b x y ω : ℝ}
    (hwidth : b - a = ω) (hx : a ≤ x ∧ x ≤ b) (hy : a ≤ y ∧ y ≤ b) :
    |x-y| ≤ ω := by
  rw [abs_le]
  constructor <;> linarith

private theorem interval_abs_distance_le_two {a b c d x y z ω : ℝ}
    (hab : b-a=ω) (hcd : d-c=ω)
    (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d)
    (hz₁ : a ≤ z ∧ z ≤ b) (hz₂ : c ≤ z ∧ z ≤ d) :
    |x-y| ≤ 2*ω := by
  rw [abs_le]
  constructor <;> linarith

private theorem exists_local_continuous_limit_of_ae_intervals {n : ℕ}
    (N : Set (PParabolic.Space n × ℝ)) (hN : IsOpen N)
    (C : N → ℕ → Set (PParabolic.Space n × ℝ))
    (hCopen : ∀ y j, IsOpen (C y j))
    (hCcenter : ∀ y j, (y : PParabolic.Space n × ℝ) ∈ C y j)
    (Ω : ℕ → ℝ) (hΩ : Tendsto Ω atTop (𝓝 0))
    (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ) (M : ℝ)
    (hM : ∀ᵐ z ∂volume.restrict U, |u z| ≤ M)
    (hCsubU : ∀ y j, C y j ⊆ U)
    (hstage : ∀ y j, ∃ a b : ℝ, b-a=Ω j ∧
      ∀ᵐ z ∂volume.restrict (C y j), a ≤ u z ∧ u z ≤ b) :
    ∃ W : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn W N ∧ W =ᵐ[volume.restrict N] u ∧
      (∀ z ∈ N, |W z| ≤ M) ∧
      ∀ y : N, ∀ j, ∃ a b : ℝ, b-a=Ω j ∧ a ≤ W y ∧ W y ≤ b ∧
        ∀ᵐ z ∂volume.restrict (C y j), a ≤ u z ∧ u z ≤ b := by
  classical
  choose lo hi hwidth hbounds using hstage
  let mid : N → ℕ → ℝ := fun y j => (lo y j + hi y j)/2
  have hMeet (y z : N) (i j : ℕ)
      (hinter : ∃ x, x ∈ C y i ∧ x ∈ C z j) :
      ∃ x, lo y i ≤ u x ∧ u x ≤ hi y i ∧ lo z j ≤ u x ∧ u x ≤ hi z j := by
    exact exists_overlap_interval_values (hCopen y i) (hCopen z j) hinter
      (hbounds y i) (hbounds z j)
  have hlow_le_high (y : N) (j : ℕ) : lo y j ≤ hi y j := by
    obtain ⟨x, hx⟩ := hMeet y y j j ⟨y, hCcenter y j, hCcenter y j⟩
    exact le_trans hx.1 hx.2.1
  have hmid_mem (y : N) (j : ℕ) :
      lo y j ≤ mid y j ∧ mid y j ≤ hi y j := by
    dsimp [mid]
    constructor <;> linarith [hlow_le_high y j]
  have hmid_dist (y : N) (i j : ℕ) :
      dist (mid y i) (mid y j) ≤ (Ω i + Ω j)/2 := by
    obtain ⟨x, hx⟩ := hMeet y y i j ⟨y, hCcenter y i, hCcenter y j⟩
    rw [Real.dist_eq, abs_le]
    constructor <;> dsimp [mid] <;> linarith [hwidth y i, hwidth y j]
  have hCauchy (y : N) : CauchySeq (mid y) := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    have hevent : ∀ᶠ j : ℕ in atTop, Ω j < ε :=
      hΩ.eventually (gt_mem_nhds hε)
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 hevent
    refine ⟨N₀, ?_⟩
    intro j hj
    have hdist := hmid_dist y j N₀
    have hωj := hN₀ j hj
    have hωN := hN₀ N₀ le_rfl
    exact lt_of_le_of_lt hdist (by linarith)
  choose w hw using fun y : N => cauchySeq_tendsto_of_complete (hCauchy y)
  let W : PParabolic.Space n × ℝ → ℝ := fun z => if hz : z ∈ N then w ⟨z, hz⟩ else 0
  have hlow_tend (y : N) : Tendsto (fun j => lo y j) atTop (𝓝 (w y)) := by
    have hbase : Tendsto (fun j => mid y j - Ω j/2) atTop (𝓝 (w y)) := by
      simpa using (hw y).sub (hΩ.div_const 2)
    apply hbase.congr'
    filter_upwards [] with j
    dsimp [mid]
    linarith [hwidth y j]
  have hhigh_tend (y : N) : Tendsto (fun j => hi y j) atTop (𝓝 (w y)) := by
    have hbase : Tendsto (fun j => mid y j + Ω j/2) atTop (𝓝 (w y)) := by
      simpa using (hw y).add (hΩ.div_const 2)
    apply hbase.congr'
    filter_upwards [] with j
    dsimp [mid]
    linarith [hwidth y j]
  have hW_interval_center (y : N) (j : ℕ) :
      lo y j ≤ W y ∧ W y ≤ hi y j := by
    have hlo (k : ℕ) : lo y j ≤ hi y k := by
      obtain ⟨x, hx⟩ := hMeet y y j k ⟨y, hCcenter y j, hCcenter y k⟩
      exact le_trans hx.1 hx.2.2.2
    have hhi (k : ℕ) : lo y k ≤ hi y j := by
      obtain ⟨x, hx⟩ := hMeet y y k j ⟨y, hCcenter y k, hCcenter y j⟩
      exact le_trans hx.1 hx.2.2.2
    constructor
    · simpa [W] using ge_of_tendsto (hhigh_tend y)
        (Eventually.of_forall hlo)
    · simpa [W] using le_of_tendsto (hlow_tend y)
        (Eventually.of_forall hhi)
  have hW_interval_on (y z : N) (j : ℕ)
      (hzC : (z : PParabolic.Space n × ℝ) ∈ C y j) :
      lo y j ≤ W z ∧ W z ≤ hi y j := by
    have hlo (k : ℕ) : lo y j ≤ hi z k := by
      obtain ⟨x, hx⟩ := hMeet y z j k ⟨z, hzC, hCcenter z k⟩
      exact le_trans hx.1 hx.2.2.2
    have hhi (k : ℕ) : lo z k ≤ hi y j := by
      obtain ⟨x, hx⟩ := hMeet y z j k ⟨z, hzC, hCcenter z k⟩
      exact le_trans hx.2.2.1 hx.2.1
    constructor
    · simpa [W] using ge_of_tendsto (hhigh_tend z)
        (Eventually.of_forall hlo)
    · simpa [W] using le_of_tendsto (hlow_tend z)
        (Eventually.of_forall hhi)
  have hW_bound_point (y : N) : |W y| ≤ M := by
    have hMcy (j : ℕ) :
        ∀ᵐ z ∂volume.restrict (C y j), |u z| ≤ M :=
      ae_mono (Measure.restrict_mono (hCsubU y j) le_rfl) hM
    have hbound (j : ℕ) : |W y| ≤ M + Ω j := by
      obtain ⟨z, hzC, huz, hMz⟩ := exists_mem_of_ae_on_open (C y j)
        (hCopen y j) ⟨y, hCcenter y j⟩
        (fun z => lo y j ≤ u z ∧ u z ≤ hi y j) (fun z => |u z| ≤ M)
        (hbounds y j) (hMcy j)
      have hWy := hW_interval_center y j
      have hdist : |W y-u z| ≤ Ω j :=
        interval_abs_distance_le (hwidth y j) hWy huz
      calc
        |W y| = |(W y-u z)+u z| := by congr 1; ring
        _ ≤ |W y-u z|+|u z| := abs_add_le _ _
        _ ≤ Ω j+M := add_le_add hdist hMz
        _ = M+Ω j := by ring
    have hMtend : Tendsto (fun j => M+Ω j) atTop (𝓝 M) := by
      simpa using tendsto_const_nhds.add hΩ
    exact ge_of_tendsto hMtend (Eventually.of_forall hbound)
  have hWcontinuous : ContinuousOn W N := hN.continuousOn_iff.mpr (by
    intro z hz
    apply Metric.continuousAt_iff.mpr
    intro ε hε
    let y : N := ⟨z, hz⟩
    have hsmall := hΩ.eventually (gt_mem_nhds (half_pos hε))
    obtain ⟨j, hj⟩ := Filter.eventually_atTop.1 hsmall
    have hΩj : Ω j < ε/2 := hj j le_rfl
    obtain ⟨δN, hδN, hballN⟩ := Metric.mem_nhds_iff.mp (hN.mem_nhds hz)
    obtain ⟨δC, hδC, hballC⟩ := Metric.mem_nhds_iff.mp
      ((hCopen y j).mem_nhds (hCcenter y j))
    refine ⟨min δN δC, lt_min hδN hδC, ?_⟩
    intro z' hdist
    have hz'N : z' ∈ N := hballN (Metric.mem_ball.mpr (lt_of_lt_of_le hdist (min_le_left _ _)))
    have hz'C : z' ∈ C y j := hballC (Metric.mem_ball.mpr (lt_of_lt_of_le hdist (min_le_right _ _)))
    let y' : N := ⟨z', hz'N⟩
    obtain ⟨x, hx⟩ := hMeet y y' j j ⟨z', hz'C, hCcenter y' j⟩
    have hIy := hW_interval_center y j
    have hIy' := hW_interval_center y' j
    have hWz : W z = w y := by simp [W, y, hz]
    have hWz' : W z' = w y' := by simp [W, y', hz'N]
    change lo y j ≤ W z ∧ W z ≤ hi y j at hIy
    change lo y' j ≤ W z' ∧ W z' ≤ hi y' j at hIy'
    rw [hWz] at hIy
    rw [hWz'] at hIy'
    have hwIy : lo y j ≤ w y ∧ w y ≤ hi y j := hIy
    have hwIy' : lo y' j ≤ w y' ∧ w y' ≤ hi y' j := hIy'
    have hdiff : |w y' - w y| ≤ 2 * Ω j :=
      interval_abs_distance_le_two (hwidth y' j) (hwidth y j)
        hwIy' hwIy
        ⟨hx.2.2.1, hx.2.2.2⟩ ⟨hx.1, hx.2.1⟩
    rw [hWz, hWz', Real.dist_eq]
    exact lt_of_le_of_lt hdiff (by linarith [hΩj]))
  have hAEj (j : ℕ) : ∀ᵐ z ∂volume.restrict N, |W z-u z| ≤ Ω j := by
    apply PParabolic.Regularity.Internal.Necessity.ae_restrict_of_open_cover volume N
      (HereditarilyLindelofSpace.isLindelof N) hN.measurableSet
      (fun y : N => C y j ∩ N)
      (fun y => (hCopen y j).inter hN)
      (by
        intro z hz
        refine mem_iUnion.mpr ⟨⟨z, hz⟩, ?_⟩
        exact ⟨hCcenter ⟨z, hz⟩ j, hz⟩)
      (fun z => |W z-u z| ≤ Ω j)
      (by
        intro y
        have hOopen : IsOpen (C y j ∩ N) := (hCopen y j).inter hN
        have hBound : ∀ᵐ z ∂volume.restrict (C y j ∩ N),
            lo y j ≤ u z ∧ u z ≤ hi y j :=
          ae_mono (Measure.restrict_mono inter_subset_left le_rfl) (hbounds y j)
        filter_upwards [hBound, ae_restrict_mem hOopen.measurableSet] with z hzB hzO
        have hWz := hW_interval_on y ⟨z, hzO.2⟩ j hzO.1
        have hdiff : |W z-u z| ≤ Ω j :=
          interval_abs_distance_le (hwidth y j) hWz hzB
        exact hdiff)
  have hAEall : ∀ᵐ z ∂volume.restrict N, ∀ j, |W z-u z| ≤ Ω j :=
    ae_all_iff.mpr hAEj
  have hWAe : W =ᵐ[volume.restrict N] u := by
    filter_upwards [hAEall] with z hz
    have habs : |W z-u z| ≤ 0 :=
      ge_of_tendsto hΩ (Eventually.of_forall fun j => hz j)
    have hzero : W z-u z = 0 := abs_eq_zero.mp
      (le_antisymm habs (abs_nonneg _))
    exact sub_eq_zero.mp hzero
  refine ⟨W, hWcontinuous, hWAe, ?_, ?_⟩
  · intro z hz
    exact hW_bound_point ⟨z, hz⟩
  · intro y j
    exact ⟨lo y j, hi y j, hwidth y j,
      (hW_interval_center y j).1, (hW_interval_center y j).2, hbounds y j⟩

private theorem exists_singular_small_radius
    (p : PParabolic.Exponent) (K ω0 : ℝ) (hK : 0 < K) (hω0 : 0 < ω0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ R0 : ℝ, 0 < R0 ∧ 8*R0 < ε ∧
      2*(K*ω0^(2-p.val)*R0^p.val) < ε := by
  let A : ℝ := K*ω0^(2-p.val)
  have hA : 0 < A := by
    dsimp [A]
    exact mul_pos hK (Real.rpow_pos_of_pos hω0 _)
  have hpow : Continuous (fun r : ℝ => r^p.val) :=
    Real.continuous_rpow_const p.pos.le
  have hsmallFun : Continuous (fun r : ℝ => max (8*r) (2*A*r^p.val)) := by
    exact (continuous_const.mul continuous_id).max (hpow.const_mul (2*A))
  have hsmallZero : max (8*(0:ℝ)) (2*A*(0:ℝ)^p.val) < ε := by
    rw [Real.zero_rpow p.pos.ne']
    simp only [mul_zero, max_self]
    exact hε
  have hsmall : ∀ᶠ r : ℝ in 𝓝 0, max (8*r) (2*A*r^p.val) < ε :=
    hsmallFun.continuousAt.eventually (gt_mem_nhds hsmallZero)
  obtain ⟨δ, hδ, hδball⟩ := Metric.mem_nhds_iff.mp hsmall
  let R0 : ℝ := δ/2
  have hR0 : 0 < R0 := by dsimp [R0]; linarith
  have hR0ball : R0 ∈ Metric.ball (0:ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hR0]
    dsimp [R0]
    linarith
  have hsmallR := hδball hR0ball
  have hspaceSmall : 8*R0 < ε := (max_lt_iff.mp hsmallR).1
  have htimeSmall : 2*A*R0^p.val < ε := (max_lt_iff.mp hsmallR).2
  refine ⟨R0,hR0,hspaceSmall,?_⟩
  simpa only [A, mul_assoc] using htimeSmall

private theorem singular_starting_cylinder_subset_of_ball {n : ℕ}
    (p : PParabolic.Exponent) (K ω0 : ℝ) (hK : 0 < K) (hω0 : 0 < ω0)
    (U : Set (PParabolic.Space n × ℝ)) (z : PParabolic.Space n × ℝ) (R0 ε : ℝ)
    (hspaceSmall : 8*R0 < ε)
    (htimeSmall : 2*(K*ω0^(2-p.val)*R0^p.val) < ε)
    (hball : Metric.ball z ε ⊆ U) :
    closure {x : PParabolic.Space n | PParabolic.spatialLength (x-z.1) < 8*R0} ×ˢ
      Icc (z.2-2*(K*ω0^(2-p.val)*R0^p.val))
        (z.2+2*(K*ω0^(2-p.val)*R0^p.val)) ⊆ U := by
  let A : ℝ := K*ω0^(2-p.val)
  let H0 : ℝ := A*R0^p.val
  have hA : 0 < A := by
    dsimp [A]
    exact mul_pos hK (Real.rpow_pos_of_pos hω0 _)
  have hcenterContinuous : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength (x-z.1)) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm, Function.comp_apply, Pi.sub_apply, id_eq,
      PParabolic.HilbertVec.ofVecL_apply] using
      ((PParabolic.HilbertVec.ofVecL n).continuous.comp (continuous_id.sub continuous_const)).norm
  have hclosure : closure {x : PParabolic.Space n | PParabolic.spatialLength (x-z.1) < 8*R0} ⊆
      {x | PParabolic.spatialLength (x-z.1) ≤ 8*R0} :=
    closure_minimal (fun x hx => by
      change PParabolic.spatialLength (x-z.1) < 8*R0 at hx
      exact hx.le)
      (isClosed_le hcenterContinuous continuous_const)
  have hQ : closure {x : PParabolic.Space n | PParabolic.spatialLength (x-z.1) < 8*R0} ×ˢ
      Icc (z.2-2*H0) (z.2+2*H0) ⊆ U := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    have hspatial : PParabolic.spatialLength (x-z.1) ≤ 8*R0 := hclosure hx
    have htime : |t-z.2| ≤ 2*H0 := by
      rw [abs_le]
      constructor <;> dsimp [H0, A] at ht ⊢ <;> nlinarith only [ht.1, ht.2]
    have hspaceDist : dist x z.1 < ε := by
      rw [dist_eq_norm]
      have hnorm : ‖x-z.1‖ ≤ PParabolic.spatialLength (x-z.1) := by
        rw [PParabolic.Analysis.spatialLength_eq_norm]
        apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
        intro i
        exact PiLp.norm_apply_le (PParabolic.HilbertVec.ofVec (x-z.1)) i
      exact lt_of_le_of_lt (hnorm.trans hspatial) hspaceSmall
    have htimeDist : dist t z.2 < ε := by
      rw [Real.dist_eq]
      exact lt_of_le_of_lt htime (by nlinarith [htimeSmall])
    have hdist : dist (x,t) z < ε := by
      rw [Prod.dist_eq]
      exact max_lt hspaceDist htimeDist
    exact hball hdist
  simpa only [H0, A] using hQ

private theorem exists_singular_local_starting_cylinder {n : ℕ}
    (p : PParabolic.Exponent) (K ω0 : ℝ) (hK : 0 < K) (hω0 : 0 < ω0)
    (U : Set (PParabolic.Space n × ℝ)) (z : PParabolic.Space n × ℝ) (ε : ℝ) (hε : 0 < ε)
    (hball : Metric.ball z ε ⊆ U) :
    ∃ R0 : ℝ, 0 < R0 ∧
      closure {x : PParabolic.Space n | PParabolic.spatialLength (x-z.1) < 8*R0} ×ˢ
        Icc (z.2-2*(K*ω0^(2-p.val)*R0^p.val))
          (z.2+2*(K*ω0^(2-p.val)*R0^p.val)) ⊆ U := by
  obtain ⟨R0,hR0,hspace,htime⟩ :=
    exists_singular_small_radius p K ω0 hK hω0 ε hε
  refine ⟨R0,hR0,?_⟩
  exact singular_starting_cylinder_subset_of_ball p K ω0 hK hω0 U z R0 ε
    hspace htime hball

private theorem exists_singular_local_starting_cylinder_open {n : ℕ}
    (p : PParabolic.Exponent) (K ω0 : ℝ) (hK : 0 < K) (hω0 : 0 < ω0)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (z : PParabolic.Space n × ℝ) (hz : z ∈ U) :
    ∃ R0 : ℝ, 0 < R0 ∧
      closure {x : PParabolic.Space n | PParabolic.spatialLength (x-z.1) < 8*R0} ×ˢ
        Icc (z.2-2*(K*ω0^(2-p.val)*R0^p.val))
          (z.2+2*(K*ω0^(2-p.val)*R0^p.val)) ⊆ U := by
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hU z hz
  exact exists_singular_local_starting_cylinder p K ω0 hK hω0 U z ε hε hball

private theorem continuous_spatialLength_sub {n : ℕ} (x : PParabolic.Space n) :
    Continuous (fun y : PParabolic.Space n => PParabolic.spatialLength (y-x)) := by
  simpa only [PParabolic.Analysis.spatialLength_eq_norm, Function.comp_apply, Pi.sub_apply, id_eq,
    PParabolic.HilbertVec.ofVecL_apply] using
    ((PParabolic.HilbertVec.ofVecL n).continuous.comp (continuous_id.sub continuous_const)).norm

private theorem continuous_ae_mem_interval {n : ℕ}
    (N : Set (PParabolic.Space n × ℝ)) (hN : IsOpen N)
    (C : Set (PParabolic.Space n × ℝ)) (hC : IsOpen C) (y : PParabolic.Space n × ℝ)
    (hyN : y ∈ N) (hyC : y ∈ C) (_hCN : C ⊆ N)
    (W u : PParabolic.Space n × ℝ → ℝ) (hW : ContinuousOn W N)
    (hWAe : W =ᵐ[volume.restrict N] u) {a b : ℝ}
    (hbound : ∀ᵐ z ∂volume.restrict C, a ≤ u z ∧ u z ≤ b) :
    a ≤ W y ∧ W y ≤ b := by
  have hWcont : ContinuousAt W y := hN.continuousOn_iff.mp hW hyN
  constructor
  · by_contra h
    have hylt : W y < a := lt_of_not_ge h
    let ε := (a-W y)/2
    have hε : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨δ,hδ,hball⟩ := Metric.continuousAt_iff.mp hWcont ε hε
    let S := C ∩ (N ∩ Metric.ball y δ)
    have hSopen : IsOpen S := hC.inter (hN.inter Metric.isOpen_ball)
    have hyS : y ∈ S := ⟨hyC, hyN, Metric.mem_ball_self hδ⟩
    have hSbound : ∀ᵐ z ∂volume.restrict S, a ≤ u z ∧ u z ≤ b :=
      ae_mono (Measure.restrict_mono (by intro z hz; exact hz.1) le_rfl) hbound
    have hSAe : ∀ᵐ z ∂volume.restrict S, W z = u z :=
      ae_mono (Measure.restrict_mono (by intro z hz; exact hz.2.1) le_rfl) hWAe
    obtain ⟨z, hzS, hzB, hzEq⟩ := exists_mem_of_ae_on_open S hSopen ⟨y,hyS⟩
      (fun z => a ≤ u z ∧ u z ≤ b) (fun z => W z = u z) hSbound hSAe
    have hclose := hball (Metric.mem_ball.mp hzS.2.2)
    rw [Real.dist_eq] at hclose
    rw [← hzEq] at hzB
    dsimp [ε] at hclose
    rw [abs_lt] at hclose
    linarith
  · by_contra h
    have hygt : b < W y := lt_of_not_ge h
    let ε := (W y-b)/2
    have hε : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨δ,hδ,hball⟩ := Metric.continuousAt_iff.mp hWcont ε hε
    let S := C ∩ (N ∩ Metric.ball y δ)
    have hSopen : IsOpen S := hC.inter (hN.inter Metric.isOpen_ball)
    have hyS : y ∈ S := ⟨hyC, hyN, Metric.mem_ball_self hδ⟩
    have hSbound : ∀ᵐ z ∂volume.restrict S, a ≤ u z ∧ u z ≤ b :=
      ae_mono (Measure.restrict_mono (by intro z hz; exact hz.1) le_rfl) hbound
    have hSAe : ∀ᵐ z ∂volume.restrict S, W z = u z :=
      ae_mono (Measure.restrict_mono (by intro z hz; exact hz.2.1) le_rfl) hWAe
    obtain ⟨z, hzS, hzB, hzEq⟩ := exists_mem_of_ae_on_open S hSopen ⟨y,hyS⟩
      (fun z => a ≤ u z ∧ u z ≤ b) (fun z => W z = u z) hSbound hSAe
    have hclose := hball (Metric.mem_ball.mp hzS.2.2)
    rw [Real.dist_eq] at hclose
    rw [← hzEq] at hzB
    dsimp [ε] at hclose
    rw [abs_lt] at hclose
    linarith

private theorem rawHomogeneous_ae_value {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u V : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Regularity.LocalEnergy.Weak.Raw.IsHomogeneousOn p U u G)
    (hVU : V =ᵐ[volume.restrict U] u) :
    PParabolic.Regularity.LocalEnergy.Weak.Raw.IsHomogeneousOn p U V G := by
  refine ⟨?_, ?_⟩
  · refine ⟨h.1.1.congr hVU.symm, h.1.2.1, ?_⟩
    intro D hD hDc a b hab hDU
    have hsub : D ×ˢ Ioo a b ⊆ U := by
      intro z hz
      exact hDU ⟨subset_closure hz.1, ⟨le_of_lt hz.2.1, le_of_lt hz.2.2⟩⟩
    have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b ≤ volume.restrict U := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact Measure.restrict_mono hsub le_rfl
    have hVcyl : V =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b] u := ae_mono hμ hVU
    exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := (h.1.2.2 D hD hDc a b hab hDU)) hVcyl.symm EventuallyEq.rfl)
  · intro φ
    have hEq : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V G φ.val =ᵐ[volume.restrict U]
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val := by
      filter_upwards [hVU] with z hz
      simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand]
      rw [hz]
    refine ⟨(h.2 φ).1.congr hEq.symm, ?_⟩
    rw [integral_congr_ae hEq]
    exact (h.2 φ).2

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.exists_singular_continuous_homogeneous_representative
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpLow : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hpHigh : p.val < 2)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Regularity.LocalEnergy.Weak.Raw.IsHomogeneousOn p U u G)
    (M : ℝ) (hM : ∀ᵐ z ∂volume.restrict U, |u z| ≤ M) :
    ∃ V : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn V U ∧ V =ᵐ[volume.restrict U] u ∧
      PParabolic.Regularity.LocalEnergy.Weak.Raw.IsHomogeneousOn p U V G ∧
      (∀ z ∈ U, |V z| ≤ M) ∧
      (∀ W : PParabolic.Space n × ℝ → ℝ, ContinuousOn W U →
        W =ᵐ[volume.restrict U] u → ∀ z ∈ U, W z = V z) := by
  obtain ⟨K, θ, σ, q, hK, hθ, hσ, h8σ, _hdecay, _hq, hqgt, hiteration⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.exists_singular_fixed_top_iteration
      hn p hpLow hpHigh
  let ω0 : ℝ := 2*(|M|+1)
  have hω0 : 0 < ω0 := by dsimp [ω0]; positivity
  have hstartbound : ∀ᵐ z ∂volume.restrict U, |u z| ≤ ω0/2 := by
    filter_upwards [hM] with z hz
    dsimp [ω0]
    have hMle : M ≤ |M| := le_abs_self M
    linarith
  let Ω : ℕ → ℝ := fun j => θ^j*ω0
  have hΩ : Tendsto Ω atTop (𝓝 0) := by
    dsimp [Ω]
    simpa using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hθ.1.le hθ.2).mul_const ω0
  let N : Set (PParabolic.Space n × ℝ) := U
  have hσlt : σ < 1 := by nlinarith [h8σ]
  have hpExp : 0 < 2-p.val := sub_pos.mpr hpHigh
  have hθpowle (j : ℕ) : θ^j ≤ 1 := pow_le_one₀ hθ.1.le hθ.2.le
  have hσpowle (j : ℕ) : σ^j ≤ 1 := pow_le_one₀ hσ.le hσlt.le
  choose R0 hR0 hQ0 using fun y : N =>
    Wiener.LocalEnergy.Singular.exists_singular_local_starting_cylinder_open p K ω0 hK hω0 U hU y.1 y.2
  let R : N → ℕ → ℝ := fun y j => σ^j*R0 y
  let H : N → ℕ → ℝ := fun y j =>
    K*(θ^j*ω0)^(2-p.val)*(σ^j*R0 y)^p.val
  let Hbase : N → ℝ := fun y => K*ω0^(2-p.val)*(R0 y)^p.val
  let C : N → ℕ → Set (PParabolic.Space n × ℝ) := fun y j =>
    {x : PParabolic.Space n | PParabolic.spatialLength (x-y.1.1) < 8*R y j} ×ˢ
      Ioo (y.1.2+H y j/2-H y j) (y.1.2+H y j/2)
  have hHbase (y : N) : 0 < Hbase y := by
    dsimp [Hbase]
    exact mul_pos (mul_pos hK (Real.rpow_pos_of_pos hω0 _))
      (Real.rpow_pos_of_pos (hR0 y) _)
  have hHpos (y : N) (j : ℕ) : 0 < H y j := by
    dsimp [H]
    exact mul_pos (mul_pos hK
      (Real.rpow_pos_of_pos (mul_pos (pow_pos hθ.1 j) hω0) _))
      (Real.rpow_pos_of_pos (mul_pos (pow_pos hσ j) (hR0 y)) _)
  have hHle (y : N) (j : ℕ) : H y j ≤ Hbase y := by
    have hθbase : θ^j*ω0 ≤ ω0 :=
      by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (hθpowle j) hω0.le
    have hσbase : σ^j*R0 y ≤ R0 y :=
      by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (hσpowle j) (hR0 y).le
    have hθrpow := Real.rpow_le_rpow
      (le_of_lt (mul_pos (pow_pos hθ.1 j) hω0)) hθbase hpExp.le
    have hσrpow := Real.rpow_le_rpow
      (le_of_lt (mul_pos (pow_pos hσ j) (hR0 y))) hσbase p.pos.le
    have hθrpow' : K*(θ^j*ω0)^(2-p.val) ≤ K*ω0^(2-p.val) :=
      mul_le_mul_of_nonneg_left hθrpow hK.le
    calc
      H y j ≤ K*(θ^j*ω0)^(2-p.val)*(R0 y)^p.val :=
        mul_le_mul_of_nonneg_left hσrpow
          (mul_nonneg hK.le (Real.rpow_pos_of_pos
            (mul_pos (pow_pos hθ.1 j) hω0) _).le)
      _ ≤ K*ω0^(2-p.val)*(R0 y)^p.val :=
        mul_le_mul_of_nonneg_right hθrpow' (Real.rpow_pos_of_pos (hR0 y) _).le
      _ = Hbase y := by rfl
  have hCopen (y : N) (j : ℕ) : IsOpen (C y j) := by
    change IsOpen
      ({x : PParabolic.Space n | PParabolic.spatialLength (x-y.1.1) < 8*R y j} ×ˢ
        Ioo (y.1.2+H y j/2-H y j) (y.1.2+H y j/2))
    exact (isOpen_lt (Wiener.LocalEnergy.Singular.continuous_spatialLength_sub y.1.1)
      (continuous_const : Continuous fun _ : PParabolic.Space n => (8*R y j))).prod isOpen_Ioo
  have hCcenter (y : N) (j : ℕ) : (y.1 : PParabolic.Space n × ℝ) ∈ C y j := by
    change PParabolic.spatialLength (y.1.1-y.1.1) < 8*R y j ∧
      y.1.2 ∈ Ioo (y.1.2+H y j/2-H y j) (y.1.2+H y j/2)
    constructor
    · have hz : PParabolic.spatialLength (0 : PParabolic.Space n) = 0 := by
        rw [PParabolic.Analysis.spatialLength_eq_norm]
        simp
      rw [sub_self, hz]
      exact mul_pos (by norm_num) (mul_pos (pow_pos hσ j) (hR0 y))
    · rw [mem_Ioo]
      constructor <;> linarith [hHpos y j]
  have hCsubU (y : N) (j : ℕ) : C y j ⊆ U := by
    intro z hz
    change PParabolic.spatialLength (z.1-y.1.1) < 8*R y j ∧
      z.2 ∈ Ioo (y.1.2+H y j/2-H y j) (y.1.2+H y j/2) at hz
    have hRle : R y j ≤ R0 y := by
      dsimp [R]
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (hσpowle j) (hR0 y).le
    have hsp : z.1 ∈ {x : PParabolic.Space n | PParabolic.spatialLength (x-y.1.1) < 8*R0 y} := by
      change PParabolic.spatialLength (z.1-y.1.1) < 8*R0 y
      exact lt_of_lt_of_le hz.1 (by nlinarith [hRle])
    have htimeLo : y.1.2-2*Hbase y ≤ y.1.2+H y j/2-H y j := by
      have hh := hHle y j
      have hh0 := hHbase y
      nlinarith
    have htimeHi : y.1.2+H y j/2 ≤ y.1.2+2*Hbase y := by
      have hh := hHle y j
      have hh0 := hHbase y
      nlinarith
    exact hQ0 y ⟨subset_closure hsp,
      ⟨htimeLo.trans (le_of_lt hz.2.1), (le_of_lt hz.2.2).trans htimeHi⟩⟩
  have hstage : ∀ y : N, ∀ j : ℕ, ∃ a b : ℝ, b-a=Ω j ∧
      ∀ᵐ z ∂volume.restrict (C y j), a ≤ u z ∧ u z ≤ b := by
    intro y j
    let top : ℝ := y.1.2+H y j/2
    have hQiter : closure {x : PParabolic.Space n | PParabolic.spatialLength (x-y.1.1) < 8*R0 y} ×ˢ
        Icc (top-H y 0) top ⊆ U := by
      intro z hz
      rcases z with ⟨x,t⟩
      rcases hz with ⟨hx,ht⟩
      have hHzero : H y 0 = Hbase y := by simp [H,Hbase]
      have htimeLo : y.1.2-2*Hbase y ≤ top-H y 0 := by
        dsimp [top]
        have hh := hHle y j
        have hh0 := hHbase y
        have hhpos := hHpos y j
        rw [hHzero]
        nlinarith
      have htimeHi : top ≤ y.1.2+2*Hbase y := by
        dsimp [top]
        have hh := hHle y j
        have hh0 := hHbase y
        nlinarith
      exact hQ0 y ⟨hx, ⟨htimeLo.trans ht.1, ht.2.trans htimeHi⟩⟩
    have hQiter' : closure {x : PParabolic.Space n | PParabolic.spatialLength (x-y.1.1) < 8*R0 y} ×ˢ
        Icc (top-K*ω0^(2-p.val)*(R0 y)^p.val) top ⊆ U := by
      simpa [top, H] using hQiter
    have hQiter'' : closure ((fun r : ℝ =>
        {x : PParabolic.Space n | PParabolic.spatialLength (x-y.1.1) < r}) (8*R0 y)) ×ˢ
        Icc (top-(fun k : ℕ => K*(θ^k*ω0)^(2-p.val)*(σ^k*R0 y)^p.val) 0) top ⊆ U := by
      simpa only [pow_zero, one_mul] using hQiter'
    obtain ⟨l,h,hw,hmono,hboundsIter,_hnested,_hgeom⟩ :=
      hiteration (R0 y) ω0 top y.1.1 (hR0 y) hω0 U hU hQiter'' u G hu hstartbound
    refine ⟨l j,h j,?_,?_⟩
    · simpa [Ω] using hw j
    · simpa [C,R,H,top] using hboundsIter j
  obtain ⟨V,hVcont,hVAe,hVbound,hVinterval⟩ :=
    Wiener.LocalEnergy.Singular.exists_local_continuous_limit_of_ae_intervals N hU C hCopen hCcenter Ω hΩ
      U u M hM hCsubU hstage
  refine ⟨V,hVcont,hVAe,Wiener.LocalEnergy.Singular.rawHomogeneous_ae_value hu hVAe,hVbound,?_⟩
  intro W hW hWAe z hz
  let y : N := ⟨z,hz⟩
  have hpoint (j : ℕ) : |W z-V z| ≤ Ω j := by
    obtain ⟨a,b,hab,haV,hbV,hboundsC⟩ := hVinterval y j
    have hWbounds := Wiener.LocalEnergy.Singular.continuous_ae_mem_interval U hU (C y j) (hCopen y j)
      z hz (hCcenter y j) (hCsubU y j) W u hW hWAe hboundsC
    exact Wiener.LocalEnergy.Singular.interval_abs_distance_le hab ⟨hWbounds.1,hWbounds.2⟩
      ⟨haV,hbV⟩
  have hzero : |W z-V z| ≤ 0 :=
    ge_of_tendsto hΩ (Eventually.of_forall hpoint)
  have hsub : W z-V z=0 := abs_eq_zero.mp
    (le_antisymm hzero (abs_nonneg _))
  exact sub_eq_zero.mp hsub

end Wiener.LocalEnergy.Singular
