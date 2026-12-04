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
public import PParabolic.Regularity.Continuity.HomogeneousRegularity.SingularRepresentative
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

private abbrev singularRepresentativeAlias {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpLow : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hpHigh : p.val < 2)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Regularity.LocalEnergy.Weak.Raw.IsHomogeneousOn p U u G) (M : ℝ)
    (hM : ∀ᵐ z ∂volume.restrict U, |u z| ≤ M) :=
  PParabolic.Regularity.Internal.LocalEnergy.Singular.exists_singular_continuous_homogeneous_representative
    hn p hpLow hpHigh U hU u G hu M hM

private theorem common_exists_mem_of_ae_on_open {n : ℕ}
    (S : Set (PParabolic.Space n × ℝ)) (hS : IsOpen S) (hne : S.Nonempty)
    (P Q : PParabolic.Space n × ℝ → Prop)
    (hP : ∀ᵐ z ∂volume.restrict S, P z)
    (hQ : ∀ᵐ z ∂volume.restrict S, Q z) :
    ∃ z, z ∈ S ∧ P z ∧ Q z := by
  have hvol : volume S ≠ 0 := hS.measure_ne_zero volume hne
  have hGood : ∀ᵐ z ∂volume.restrict S, P z ∧ Q z := by
    filter_upwards [hP,hQ] with z hp hq
    exact ⟨hp,hq⟩
  have hnull : volume.restrict S {z | ¬(P z ∧ Q z)} = 0 := ae_iff.mp hGood
  by_contra hnone
  have hSsub : S ⊆ {z | ¬(P z ∧ Q z)} := by
    intro z hz hPQ
    exact hnone ⟨z,hz,hPQ.1,hPQ.2⟩
  have hzero : volume S = 0 := by
    apply le_antisymm
    · calc
        volume S = volume.restrict S S := by simp [hS.measurableSet]
        _ ≤ volume.restrict S {z | ¬(P z ∧ Q z)} := measure_mono hSsub
        _ = 0 := hnull
    · positivity
  exact hvol hzero

private theorem common_interval_abs_distance_le {a b x y ω : ℝ}
    (hwidth : b-a=ω) (hx : a≤x ∧ x≤b) (hy : a≤y ∧ y≤b) :
    |x-y|≤ω := by
  rw [abs_le]
  constructor <;> linarith

private theorem common_continuous_spatialLength_sub {_n : ℕ} (x : PParabolic.Space _n) :
    Continuous (fun y : PParabolic.Space _n => PParabolic.spatialLength (y-x)) := by
  simpa only [PParabolic.Analysis.spatialLength_eq_norm, Function.comp_apply, Pi.sub_apply, id_eq,
    PParabolic.HilbertVec.ofVecL_apply] using
    ((PParabolic.HilbertVec.ofVecL _n).continuous.comp (continuous_id.sub continuous_const)).norm

private theorem common_exists_singular_small_radius
    (p : PParabolic.Exponent) (K ω0 : ℝ) (hK : 0<K) (hω0 : 0<ω0)
    (ε : ℝ) (hε : 0<ε) :
    ∃ R0 : ℝ, 0<R0 ∧ 8*R0<ε ∧
      2*(K*ω0^(2-p.val)*R0^p.val)<ε := by
  let A : ℝ := K*ω0^(2-p.val)
  have hA : 0<A := by dsimp [A]; exact mul_pos hK (Real.rpow_pos_of_pos hω0 _)
  have hpow : Continuous (fun r : ℝ => r^p.val) := Real.continuous_rpow_const p.pos.le
  have hsmallFun : Continuous (fun r : ℝ => max (8*r) (2*A*r^p.val)) := by
    exact (continuous_const.mul continuous_id).max (hpow.const_mul (2*A))
  have hsmallZero : max (8*(0:ℝ)) (2*A*(0:ℝ)^p.val)<ε := by
    rw [Real.zero_rpow p.pos.ne']
    simp only [mul_zero,max_self]
    exact hε
  have hsmall : ∀ᶠ r : ℝ in 𝓝 0, max (8*r) (2*A*r^p.val)<ε :=
    hsmallFun.continuousAt.eventually (gt_mem_nhds hsmallZero)
  obtain ⟨δ,hδ,hδball⟩ := Metric.mem_nhds_iff.mp hsmall
  let R0 : ℝ := δ/2
  have hR0 : 0<R0 := by dsimp [R0]; linarith
  have hR0ball : R0∈Metric.ball (0:ℝ) δ := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hR0]
    dsimp [R0]
    linarith
  have hs := hδball hR0ball
  have hs' : max (8*R0) (2*(K*ω0^(2-p.val)*R0^p.val))<ε := by
    simpa only [Set.mem_ofPred_eq,A,mul_assoc] using hs
  exact ⟨R0,hR0,(max_lt_iff.mp hs').1,(max_lt_iff.mp hs').2⟩

private theorem common_starting_cylinder_subset_of_ball {n : ℕ}
    (p : PParabolic.Exponent) (K ω0 : ℝ) (hK : 0<K) (hω0 : 0<ω0)
    (U : Set (PParabolic.Space n × ℝ)) (z : PParabolic.Space n × ℝ) (R0 ε : ℝ)
    (hspaceSmall : 8*R0<ε)
    (htimeSmall : 2*(K*ω0^(2-p.val)*R0^p.val)<ε)
    (hball : Metric.ball z ε⊆U) :
    closure {x : PParabolic.Space n | PParabolic.spatialLength (x-z.1)<8*R0} ×ˢ
      Icc (z.2-2*(K*ω0^(2-p.val)*R0^p.val))
        (z.2+2*(K*ω0^(2-p.val)*R0^p.val))⊆U := by
  let A : ℝ := K*ω0^(2-p.val)
  let H0 : ℝ := A*R0^p.val
  have hA : 0<A := by dsimp [A]; exact mul_pos hK (Real.rpow_pos_of_pos hω0 _)
  have hc : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength (x-z.1)) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm,Function.comp_apply,Pi.sub_apply,id_eq,
      PParabolic.HilbertVec.ofVecL_apply] using
      ((PParabolic.HilbertVec.ofVecL n).continuous.comp (continuous_id.sub continuous_const)).norm
  have hclosure : closure {x : PParabolic.Space n | PParabolic.spatialLength (x-z.1)<8*R0} ⊆
      {x | PParabolic.spatialLength (x-z.1)≤8*R0} :=
    closure_minimal (fun x hx => by
      change PParabolic.spatialLength (x-z.1)<8*R0 at hx
      exact hx.le) (isClosed_le hc continuous_const)
  have hQ : closure {x : PParabolic.Space n | PParabolic.spatialLength (x-z.1)<8*R0} ×ˢ
      Icc (z.2-2*H0) (z.2+2*H0)⊆U := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    have hsp : PParabolic.spatialLength (x-z.1)≤8*R0 := hclosure hx
    have htime : |t-z.2|≤2*H0 := by
      rw [abs_le]
      constructor <;> dsimp [H0,A] at ht ⊢ <;> nlinarith only [ht.1,ht.2]
    have hnorm : ‖x-z.1‖≤PParabolic.spatialLength (x-z.1) := by
      rw [PParabolic.Analysis.spatialLength_eq_norm]
      apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
      intro i
      exact PiLp.norm_apply_le (PParabolic.HilbertVec.ofVec (x-z.1)) i
    have hspace : dist x z.1<ε := by
      rw [dist_eq_norm]
      exact lt_of_le_of_lt (hnorm.trans hsp) hspaceSmall
    have htimedist : dist t z.2<ε := by
      rw [Real.dist_eq]
      exact lt_of_le_of_lt htime (by nlinarith [htimeSmall])
    have hdist : dist (x,t) z<ε := by rw [Prod.dist_eq]; exact max_lt hspace htimedist
    exact hball hdist
  simpa only [H0,A] using hQ

private theorem common_continuous_ae_mem_interval {n : ℕ}
    (N : Set (PParabolic.Space n × ℝ)) (hN : IsOpen N)
    (C : Set (PParabolic.Space n × ℝ)) (hC : IsOpen C) (y : PParabolic.Space n × ℝ)
    (hyN : y ∈ N) (hyC : y ∈ C)
    (W u : PParabolic.Space n × ℝ → ℝ) (hW : ContinuousOn W N)
    (hWAe : W =ᵐ[volume.restrict N] u) {a b : ℝ}
    (hbound : ∀ᵐ z ∂volume.restrict C, a≤u z ∧ u z≤b) :
    a≤W y ∧ W y≤b := by
  have hWcont : ContinuousAt W y := hN.continuousOn_iff.mp hW hyN
  constructor
  · by_contra h
    have hylt : W y<a := lt_of_not_ge h
    let ε := (a-W y)/2
    have hε : 0<ε := by dsimp [ε]; linarith
    obtain ⟨δ,hδ,hball⟩ := Metric.continuousAt_iff.mp hWcont ε hε
    let S := C ∩ (N ∩ Metric.ball y δ)
    have hSopen : IsOpen S := hC.inter (hN.inter Metric.isOpen_ball)
    have hyS : y∈S := ⟨hyC,hyN,Metric.mem_ball_self hδ⟩
    have hSbound : ∀ᵐ z ∂volume.restrict S, a≤u z ∧ u z≤b :=
      ae_mono (Measure.restrict_mono (by intro z hz; exact hz.1) le_rfl) hbound
    have hSAe : ∀ᵐ z ∂volume.restrict S, W z=u z :=
      ae_mono (Measure.restrict_mono (by intro z hz; exact hz.2.1) le_rfl) hWAe
    obtain ⟨z,hzS,hzB,hzEq⟩ := common_exists_mem_of_ae_on_open S hSopen ⟨y,hyS⟩
      (fun z => a≤u z ∧ u z≤b) (fun z => W z=u z) hSbound hSAe
    have hclose := hball (Metric.mem_ball.mp hzS.2.2)
    rw [Real.dist_eq] at hclose
    rw [← hzEq] at hzB
    dsimp [ε] at hclose
    rw [abs_lt] at hclose
    linarith
  · by_contra h
    have hygt : b<W y := lt_of_not_ge h
    let ε := (W y-b)/2
    have hε : 0<ε := by dsimp [ε]; linarith
    obtain ⟨δ,hδ,hball⟩ := Metric.continuousAt_iff.mp hWcont ε hε
    let S := C ∩ (N ∩ Metric.ball y δ)
    have hSopen : IsOpen S := hC.inter (hN.inter Metric.isOpen_ball)
    have hyS : y∈S := ⟨hyC,hyN,Metric.mem_ball_self hδ⟩
    have hSbound : ∀ᵐ z ∂volume.restrict S, a≤u z ∧ u z≤b :=
      ae_mono (Measure.restrict_mono (by intro z hz; exact hz.1) le_rfl) hbound
    have hSAe : ∀ᵐ z ∂volume.restrict S, W z=u z :=
      ae_mono (Measure.restrict_mono (by intro z hz; exact hz.2.1) le_rfl) hWAe
    obtain ⟨z,hzS,hzB,hzEq⟩ := common_exists_mem_of_ae_on_open S hSopen ⟨y,hyS⟩
      (fun z => a≤u z ∧ u z≤b) (fun z => W z=u z) hSbound hSAe
    have hclose := hball (Metric.mem_ball.mp hzS.2.2)
    rw [Real.dist_eq] at hclose
    rw [← hzEq] at hzB
    dsimp [ε] at hclose
    rw [abs_lt] at hclose
    linarith

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.singular_common_local_modulus
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpLow : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hpHigh : p.val < 2)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (M : ℝ)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Regularity.LocalEnergy.Weak.Raw.IsHomogeneousOn p U u G →
      (∀ᵐ z ∂volume.restrict U, |u z| ≤ M) →
      ∃ V : PParabolic.Space n × ℝ → ℝ,
        ContinuousOn V U ∧ V =ᵐ[volume.restrict U] u ∧
        ∀ z ∈ K, ∀ w ∈ K, dist z w < δ → |V z - V w| < ε := by
  intro ε hε
  obtain ⟨ρ,hρ,hbuffer⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨k0,θ,σ,q,hk0,hθ,hσ,h8σ,_hdecay,_hq,hqgt,hiteration⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.exists_singular_fixed_top_iteration
      hn p hpLow hpHigh
  let ω0 : ℝ := 2*(|M|+1)
  have hω0 : 0<ω0 := by dsimp [ω0]; positivity
  let Cnorm : ℝ := ‖PParabolic.HilbertVec.ofVecL n‖
  have hCnorm : 0≤Cnorm := norm_nonneg _
  have hstartbound (u : PParabolic.Space n × ℝ → ℝ)
      (hM : ∀ᵐ z ∂volume.restrict U, |u z|≤M) :
      ∀ᵐ z ∂volume.restrict U, |u z|≤ω0/2 := by
    filter_upwards [hM] with z hz
    dsimp [ω0]
    linarith [le_abs_self M]
  have hballK (y : {z // z∈K}) : Metric.ball y.1 ρ ⊆ U := by
    intro z hz
    apply hbuffer
    apply Metric.mem_cthickening_of_dist_le z y.1 ρ K y.2
    exact (Metric.mem_ball.mp hz).le
  obtain ⟨R0,hR0,hspaceSmall,htimeSmall⟩ :=
    Wiener.LocalEnergy.Singular.common_exists_singular_small_radius p k0 ω0 hk0 hω0 ρ hρ
  have hσlt : σ<1 := by nlinarith [h8σ]
  have hθpowle (j : ℕ) : θ^j≤1 := pow_le_one₀ hθ.1.le hθ.2.le
  have hσpowle (j : ℕ) : σ^j≤1 := pow_le_one₀ hσ.le hσlt.le
  have hQstart (y : {z // z∈K}) :
      closure {x : PParabolic.Space n | PParabolic.spatialLength (x-y.1.1) < 8*R0} ×ˢ
        Icc (y.1.2-2*(k0*ω0^(2-p.val)*R0^p.val))
          (y.1.2+2*(k0*ω0^(2-p.val)*R0^p.val)) ⊆ U :=
    Wiener.LocalEnergy.Singular.common_starting_cylinder_subset_of_ball p k0 ω0 hk0 hω0 U y.1 R0 ρ
      hspaceSmall htimeSmall (hballK y)
  let Ω : ℕ → ℝ := fun j => θ^j*ω0
  have hΩ : Tendsto Ω atTop (𝓝 0) := by
    dsimp [Ω]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ.1.le hθ.2).mul_const ω0
  have hevent : ∀ᶠ j : ℕ in atTop, Ω j<ε := hΩ.eventually (gt_mem_nhds hε)
  obtain ⟨j,hj⟩ := Filter.eventually_atTop.1 hevent
  have hΩj : Ω j<ε := hj j le_rfl
  let R : ℕ → ℝ := fun k => σ^k*R0
  let H : ℕ → ℝ := fun k => k0*(θ^k*ω0)^(2-p.val)*(σ^k*R0)^p.val
  let Hbase : ℝ := k0*ω0^(2-p.val)*R0^p.val
  let C : {z // z∈K} → ℕ → Set (PParabolic.Space n × ℝ) := fun y k =>
    {x : PParabolic.Space n | PParabolic.spatialLength (x-y.1.1) < 8*R k} ×ˢ
      Ioo (y.1.2+H k/2-H k) (y.1.2+H k/2)
  have hHbase : 0<Hbase := by
    dsimp [Hbase]
    exact mul_pos (mul_pos hk0 (Real.rpow_pos_of_pos hω0 _))
      (Real.rpow_pos_of_pos hR0 _)
  have hpExp : 0<2-p.val := sub_pos.mpr hpHigh
  have hHpos (k : ℕ) : 0<H k := by
    dsimp [H]
    exact mul_pos (mul_pos hk0
      (Real.rpow_pos_of_pos (mul_pos (pow_pos hθ.1 k) hω0) _))
      (Real.rpow_pos_of_pos (mul_pos (pow_pos hσ k) hR0) _)
  have hHle (k : ℕ) : H k≤Hbase := by
    have hθbase : θ^k*ω0≤ω0 := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (hθpowle k) hω0.le
    have hσbase : σ^k*R0≤R0 := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (hσpowle k) hR0.le
    have hθrpow := Real.rpow_le_rpow
      (le_of_lt (mul_pos (pow_pos hθ.1 k) hω0)) hθbase hpExp.le
    have hσrpow := Real.rpow_le_rpow
      (le_of_lt (mul_pos (pow_pos hσ k) hR0)) hσbase p.pos.le
    have hθrpow' : k0*(θ^k*ω0)^(2-p.val)≤k0*ω0^(2-p.val) :=
      mul_le_mul_of_nonneg_left hθrpow hk0.le
    calc
      H k≤k0*(θ^k*ω0)^(2-p.val)*R0^p.val :=
        mul_le_mul_of_nonneg_left hσrpow
          (mul_nonneg hk0.le (Real.rpow_pos_of_pos (mul_pos (pow_pos hθ.1 k) hω0) _).le)
      _≤k0*ω0^(2-p.val)*R0^p.val :=
        mul_le_mul_of_nonneg_right hθrpow' (Real.rpow_pos_of_pos hR0 _).le
      _=Hbase := by rfl
  have hCopen (y : {z // z∈K}) (k : ℕ) : IsOpen (C y k) := by
    change IsOpen ({x : PParabolic.Space n | PParabolic.spatialLength (x-y.1.1)<8*R k} ×ˢ
      Ioo (y.1.2+H k/2-H k) (y.1.2+H k/2))
    exact (isOpen_lt (Wiener.LocalEnergy.Singular.common_continuous_spatialLength_sub y.1.1)
      (continuous_const : Continuous fun _ : PParabolic.Space n => 8*R k)).prod isOpen_Ioo
  have hCcenter (y : {z // z∈K}) (k : ℕ) : (y.1 : PParabolic.Space n × ℝ)∈C y k := by
    change PParabolic.spatialLength (y.1.1-y.1.1)<8*R k ∧
      y.1.2∈Ioo (y.1.2+H k/2-H k) (y.1.2+H k/2)
    constructor
    · have hz : PParabolic.spatialLength (0:PParabolic.Space n)=0 := by rw [PParabolic.Analysis.spatialLength_eq_norm]; simp
      rw [sub_self,hz]
      exact mul_pos (by norm_num) (mul_pos (pow_pos hσ k) hR0)
    · rw [mem_Ioo]
      constructor <;> linarith [hHpos k]
  have hCsubU (y : {z // z∈K}) (k : ℕ) : C y k⊆U := by
    intro z hz
    change PParabolic.spatialLength (z.1-y.1.1)<8*R k ∧
      z.2∈Ioo (y.1.2+H k/2-H k) (y.1.2+H k/2) at hz
    have hRle : R k≤R0 := by dsimp [R]; simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (hσpowle k) hR0.le
    have hsp : z.1∈{x : PParabolic.Space n | PParabolic.spatialLength (x-y.1.1)<8*R0} := by
      change PParabolic.spatialLength (z.1-y.1.1)<8*R0
      exact lt_of_lt_of_le hz.1 (by nlinarith [hRle])
    have htimeLo : y.1.2-2*Hbase≤y.1.2+H k/2-H k := by nlinarith [hHle k,hHbase]
    have htimeHi : y.1.2+H k/2≤y.1.2+2*Hbase := by nlinarith [hHle k,hHbase]
    exact hQstart y ⟨subset_closure hsp,
      ⟨htimeLo.trans (le_of_lt hz.2.1),(le_of_lt hz.2.2).trans htimeHi⟩⟩
  have hstage (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
      (hu : PParabolic.Regularity.LocalEnergy.Weak.Raw.IsHomogeneousOn p U u G)
      (hM : ∀ᵐ z ∂volume.restrict U, |u z|≤M) :
      ∀ y : {z // z∈K}, ∃ a b : ℝ, b-a=Ω j ∧
      ∀ᵐ z ∂volume.restrict (C y j), a≤u z ∧ u z≤b := by
    intro y
    let top : ℝ := y.1.2+H j/2
    have hQiter : closure {x : PParabolic.Space n | PParabolic.spatialLength (x-y.1.1)<8*R0} ×ˢ
        Icc (top-H 0) top⊆U := by
      intro z hz
      rcases z with ⟨x,t⟩
      rcases hz with ⟨hx,ht⟩
      have hHzero : H 0=Hbase := by simp [H,Hbase]
      have hlo : y.1.2-2*Hbase≤top-H 0 := by
        dsimp [top]
        have hh:=hHle j
        have hh0:=hHbase
        have hhpos:=hHpos j
        rw [hHzero]
        nlinarith
      have hhi : top≤y.1.2+2*Hbase := by
        dsimp [top]
        nlinarith [hHle j,hHbase]
      exact hQstart y ⟨hx,⟨hlo.trans ht.1,ht.2.trans hhi⟩⟩
    have hQiter' : closure {x : PParabolic.Space n | PParabolic.spatialLength (x-y.1.1)<8*R0} ×ˢ
        Icc (top-k0*ω0^(2-p.val)*R0^p.val) top⊆U := by
      simpa [top,H] using hQiter
    obtain ⟨l,h,hw,_hmono,hboundsIter,_hnested,_hgeom⟩ :=
      hiteration R0 ω0 top y.1.1 hR0 hω0 U hU
        (by simpa [pow_zero,one_mul,Real.one_rpow] using hQiter') u G hu
        (hstartbound u hM)
    refine ⟨l j,h j,?_ ,?_⟩
    · simpa [Ω] using hw j
    · simpa [C,R,H,top] using hboundsIter j
  let δ : ℝ := min (4*R j/(Cnorm+1)) (H j/2)
  have hδ : 0<δ := by
    dsimp [δ]
    apply lt_min
    · exact div_pos (by positivity) (by positivity)
    · linarith [hHpos j]
  have hδspace : δ≤4*R j/(Cnorm+1) := min_le_left _ _
  have hδtime : δ≤H j/2 := min_le_right _ _
  have hratio : Cnorm/(Cnorm+1)<1 := by
    rw [div_lt_iff₀ (by positivity : 0<Cnorm+1)]
    nlinarith [hCnorm]
  refine ⟨δ,hδ,?_⟩
  intro u G hu hM
  obtain ⟨V,hVcont,hVAe,_hVhom,_hVbound,_hVuniq⟩ :=
    Wiener.LocalEnergy.Singular.singularRepresentativeAlias hn p hpLow hpHigh U hU u G hu M hM
  refine ⟨V,hVcont,hVAe,?_⟩
  intro z hz w hw hdist
  let y : {z // z∈K} := ⟨z,hz⟩
  obtain ⟨a,b,hab,hbounds⟩ := hstage u G hu hM y
  have hdz : dist w z<δ := by simpa only [dist_comm] using hdist
  have hspatialNorm : PParabolic.spatialLength (w.1-z.1)≤Cnorm*dist w.1 z.1 := by
    rw [PParabolic.Analysis.spatialLength_eq_norm]
    exact (PParabolic.HilbertVec.ofVecL n).le_opNorm (w.1-z.1)
  have hspatialDist : dist w.1 z.1≤dist w z := by
    rw [Prod.dist_eq]
    exact le_max_left _ _
  have hspatial : PParabolic.spatialLength (w.1-z.1)<8*R j := by
    have hprod : dist w z<4*R j/(Cnorm+1) := lt_of_lt_of_le hdz hδspace
    have hCprod : Cnorm*dist w z≤Cnorm*(4*R j/(Cnorm+1)) :=
      mul_le_mul_of_nonneg_left hprod.le hCnorm
    have hRj : 0<R j := by dsimp [R]; exact mul_pos (pow_pos hσ j) hR0
    have hupper : Cnorm*(4*R j/(Cnorm+1))<4*R j := by
      calc
        Cnorm*(4*R j/(Cnorm+1)) = (4*R j)*(Cnorm/(Cnorm+1)) := by ring
        _ < (4*R j)*1 := mul_lt_mul_of_pos_left hratio (by positivity : 0<4*R j)
        _ = 4*R j := by ring
    have hspacele : PParabolic.spatialLength (w.1-z.1)≤Cnorm*(4*R j/(Cnorm+1)) :=
      (hspatialNorm.trans (mul_le_mul_of_nonneg_left hspatialDist hCnorm)).trans hCprod
    exact lt_of_le_of_lt hspacele (lt_of_lt_of_le hupper (by nlinarith [hRj]))
  have htimeDist : dist w.2 z.2≤dist w z := by
    rw [Prod.dist_eq]
    exact le_max_right _ _
  have htime : |w.2-z.2|<H j/2 := by
    rw [← Real.dist_eq]
    exact lt_of_le_of_lt htimeDist (lt_of_lt_of_le hdz hδtime)
  have htimeabs : -(H j/2)<w.2-z.2 ∧ w.2-z.2<H j/2 := by
    rw [abs_lt] at htime
    exact htime
  have hwC : w∈C y j := by
    change PParabolic.spatialLength (w.1-z.1)<8*R j ∧
      w.2∈Ioo (z.2+H j/2-H j) (z.2+H j/2)
    constructor
    · exact hspatial
    · rw [mem_Ioo]
      constructor <;> linarith only [htimeabs.1,htimeabs.2]
  have hzC : z∈C y j := hCcenter y j
  have hzU : z∈U := hKU hz
  have hwU : w∈U := hKU hw
  have hVz := Wiener.LocalEnergy.Singular.common_continuous_ae_mem_interval U hU (C y j) (hCopen y j)
    z hzU hzC V u hVcont hVAe hbounds
  have hVw := Wiener.LocalEnergy.Singular.common_continuous_ae_mem_interval U hU (C y j) (hCopen y j)
    w hwU hwC V u hVcont hVAe hbounds
  have hdiff : |V z-V w|≤Ω j :=
    Wiener.LocalEnergy.Singular.common_interval_abs_distance_le hab ⟨hVz.1,hVz.2⟩ ⟨hVw.1,hVw.2⟩
  exact lt_of_le_of_lt hdiff hΩj

end Wiener.LocalEnergy.Singular
