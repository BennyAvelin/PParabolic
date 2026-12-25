/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Regular.BarrierLocality
public import PParabolic.Supersolutions.Explicit.BottomPowerBarriers
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

public section
noncomputable section
namespace Wiener.Comparison
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal

/-- The literal spatial-power, linear-time source barrier is homogeneous. -/
theorem _root_.PParabolic.Boundary.Internal.Comparison.earliest_power_barrier_homogeneous {n : ℕ} (p : PParabolic.Exponent)
    (x0 : PParabolic.Space n) (t0 j : ℝ) (hj : 0 ≤ j) :
    let b : PParabolic.Space n × ℝ → ℝ := fun z =>
      j*((p.val-1)/p.val)*PParabolic.spatialLength (z.1-x0)^(p.val/(p.val-1)) +
        (n : ℝ)*j^(p.val-1)*(z.2-t0)
    ContDiff ℝ 1 b ∧
    (∀ z, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative b z = (n : ℝ)*j^(p.val-1)) ∧
    (∀ z, PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient b z) =
      j^(p.val-1) • PParabolic.HilbertVec.ofVec (z.1-x0)) ∧
    PParabolic.IsPParabolic p univ b := by
  let K := j*((p.val-1)/p.val)
  let L := (n : ℝ)*j^(p.val-1)
  let b := PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x0 t0 K L
  have hK : 0 ≤ K := mul_nonneg hj (div_nonneg (sub_nonneg.mpr p.one_lt.le) p.pos.le)
  have he : K*(p.val/(p.val-1)) = j := by
    dsimp [K]
    field_simp [ne_of_gt p.pos,ne_of_gt (sub_pos.mpr p.one_lt)]
  have hc : ContDiff ℝ 1 b := PParabolic.Equation.Internal.Comparison.bottomPowerBarrier_contDiff p x0 t0 K L
  have ht : ∀ z, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative b z = L := PParabolic.Equation.Internal.Comparison.bottomPowerBarrier_timeDerivative p x0 t0 K L
  have hf : ∀ z, PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient b z) =
      j^(p.val-1) • PParabolic.HilbertVec.ofVec (z.1-x0) := by
    intro z
    rw [PParabolic.Equation.Internal.Comparison.bottomPowerBarrier_flux p x0 t0 K L hK,he]
  have hweak : PParabolic.IsWeakSolution p univ b := by
    obtain ⟨hS,hG⟩ := PParabolic.Equation.Internal.Comparison.contDiff_local_energy_carriers p univ hc
    refine ⟨hS,PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient b,hG,?_⟩
    intro η
    rw [Measure.restrict_univ,PParabolic.Equation.Internal.Comparison.integral_weakIntegrand_affine_flux p b _ hc x0 L (j^(p.val-1)) ht hf
      η.val η.property.1 η.property.2.1]
    simp [L]
  have hbeq : b = fun z : PParabolic.Space n × ℝ =>
      j*((p.val-1)/p.val)*PParabolic.spatialLength (z.1-x0)^(p.val/(p.val-1)) +
        (n : ℝ)*j^(p.val-1)*(z.2-t0) := by
    funext z
    simp [b,PParabolic.Equation.Internal.Comparison.bottomPowerBarrier,K,L]
  rw [← hbeq]
  exact ⟨hc,ht,hf,hc.continuous.continuousOn,hweak⟩

/-- On the future half-space the source's linear-time distance is
nonnegative and vanishes only at the distinguished point. -/
private theorem earliest_power_distance {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (x0 : PParabolic.Space n) (t0 : ℝ) :
    let d : PParabolic.Space n × ℝ → ℝ := fun z =>
      ((p.val-1)/p.val)*PParabolic.spatialLength (z.1-x0)^(p.val/(p.val-1)) +
        (n : ℝ)*(z.2-t0)
    Continuous d ∧ (∀ z, t0 ≤ z.2 → 0 ≤ d z ∧ (d z = 0 ↔ z = (x0,t0))) := by
  have hdata := PParabolic.Boundary.Internal.Comparison.earliest_power_barrier_homogeneous (n := n) p x0 t0 1 (by norm_num)
  have hc := hdata.1.continuous
  refine ⟨?_,?_⟩
  · simpa using hc
  · intro z hz
    have hA : 0 < (p.val-1)/p.val := div_pos (sub_pos.mpr p.one_lt) p.pos
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hn)
    have hr : 0 ≤ PParabolic.spatialLength (z.1-x0)^(p.val/(p.val-1)) :=
      Real.rpow_nonneg (by rw [PParabolic.Analysis.spatialLength_eq_norm]; exact norm_nonneg _) _
    have ht : 0 ≤ z.2-t0 := sub_nonneg.mpr hz
    have hnon := add_nonneg (mul_nonneg hA.le hr) (mul_nonneg hn0.le ht)
    refine ⟨hnon,?_⟩
    constructor
    · intro he
      have hx : z.1 = x0 := by
        by_contra hne
        have hv : PParabolic.HilbertVec.ofVec (z.1-x0) ≠ 0 := by
          intro hh
          apply hne
          apply sub_eq_zero.mp
          have hh' := congrArg PParabolic.HilbertVec.toVec hh
          change PParabolic.HilbertVec.toVec (PParabolic.HilbertVec.ofVec (z.1-x0)) = PParabolic.HilbertVec.toVec (0 : PParabolic.HilbertVec n) at hh'
          rw [PParabolic.HilbertVec.toVec_ofVec] at hh'
          exact hh'
        have hp : 0 < PParabolic.spatialLength (z.1-x0)^(p.val/(p.val-1)) := by
          apply Real.rpow_pos_of_pos
          rw [PParabolic.Analysis.spatialLength_eq_norm]
          exact norm_pos_iff.mpr hv
        have hpos := add_pos_of_pos_of_nonneg (mul_pos hA hp) (mul_nonneg hn0.le ht)
        linarith
      have ht0 : z.2 = t0 := by
        by_contra hne
        have htp : 0 < z.2-t0 := lt_of_le_of_ne ht (Ne.symm (sub_ne_zero.mpr hne))
        have hpos := add_pos_of_nonneg_of_pos (mul_nonneg hA.le hr) (mul_pos hn0 htp)
        linarith
      exact Prod.ext hx ht0
    · intro he
      subst z
      have hz : PParabolic.HilbertVec.ofVec (0 : PParabolic.Space n) = 0 := by
        apply PiLp.ext
        intro i
        rfl
      simp [PParabolic.Analysis.spatialLength_eq_norm,hz,Real.zero_rpow
        (ne_of_gt (lt_trans zero_lt_one (PParabolic.Equation.Internal.Comparison.bottom_power_exponent_one_lt p)))]

/-- The source's linear-time barriers have the stated common growth. -/
private theorem earliest_power_growth {n : ℕ} (p : PParabolic.Exponent) (x0 : PParabolic.Space n)
    (t0 j : ℝ) (z : PParabolic.Space n × ℝ) (ht : t0 ≤ z.2) :
    min j (j^(p.val-1)) *
      (((p.val-1)/p.val)*PParabolic.spatialLength (z.1-x0)^(p.val/(p.val-1)) +
        (n : ℝ)*(z.2-t0)) ≤
      j*((p.val-1)/p.val)*PParabolic.spatialLength (z.1-x0)^(p.val/(p.val-1)) +
        (n : ℝ)*j^(p.val-1)*(z.2-t0) := by
  let X := ((p.val-1)/p.val)*PParabolic.spatialLength (z.1-x0)^(p.val/(p.val-1))
  let Y := (n : ℝ)*(z.2-t0)
  have hX : 0 ≤ X := mul_nonneg (div_nonneg (sub_nonneg.mpr p.one_lt.le) p.pos.le)
    (Real.rpow_nonneg (by rw [PParabolic.Analysis.spatialLength_eq_norm]; exact norm_nonneg _) _)
  have hY : 0 ≤ Y := mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr ht)
  have h1 := mul_le_mul_of_nonneg_right (min_le_left j (j^(p.val-1))) hX
  have h2 := mul_le_mul_of_nonneg_right (min_le_right j (j^(p.val-1))) hY
  dsimp [X,Y] at *
  nlinarith

private theorem earliest_superparabolic_restrict_open {n : ℕ} {p : PParabolic.Exponent}
    {U V : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → EReal}
    (hv : PParabolic.IsSuperparabolic p U v) (hV : IsOpen V) (hVU : V ⊆ U) :
    PParabolic.IsSuperparabolic p V v := by
  refine ⟨hv.1.mono hVU, fun z hz => hv.2.1 z (hVU hz), ?_, ?_⟩
  · intro z hz
    apply mem_closure_iff.mpr
    intro N hN hzN
    obtain ⟨y, hy⟩ := mem_closure_iff.mp (hv.2.2.1 (hVU hz))
      (N ∩ V) (hN.inter hV) ⟨hzN, hz⟩
    exact ⟨y, ⟨hy.1.1, ⟨hy.1.2, hy.2.2⟩⟩⟩
  · intro a b s t hab hst hbox h hcont hpara hbd z hz
    exact hv.2.2.2 a b s t hab hst (hbox.trans hVU) h hcont hpara hbd z hz


/-- On a future domain the literal homogeneous power barriers form a
strong source barrier family. -/
private theorem earliest_power_barrier_family {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (G : Set (PParabolic.Space n × ℝ)) (hG : IsOpen G) (hbdd : Bornology.IsBounded G)
    (x0 : PParabolic.Space n) (t0 : ℝ) (htime : ∀ z ∈ G, t0 ≤ z.2) :
    let ξ : PParabolic.Space n × ℝ := (x0,t0)
    let d : PParabolic.Space n × ℝ → ℝ := fun z =>
      ((p.val-1)/p.val)*PParabolic.spatialLength (z.1-x0)^(p.val/(p.val-1)) +
        (n : ℝ)*(z.2-t0)
    let b : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z =>
      (j+1 : ℝ)*((p.val-1)/p.val)*PParabolic.spatialLength (z.1-x0)^(p.val/(p.val-1)) +
        (n : ℝ)*(j+1 : ℝ)^(p.val-1)*(z.2-t0)
    Continuous d ∧ (∀ z ∈ closure G, 0 ≤ d z ∧ (d z = 0 ↔ z = ξ)) ∧
    (∀ j, PParabolic.IsPParabolic p univ (b j)) ∧
    (∀ (j : ℕ) z, z ∈ G → min (j+1 : ℝ) ((j+1 : ℝ)^(p.val-1))*d z ≤ b j z) ∧
    ∃ w : ℕ → PParabolic.Space n × ℝ → EReal, (∀ j z, w j z = (b j z : EReal)) ∧
      PParabolic.Supersolutions.Internal.Comparison.IsStrongBarrierFamily p G ξ w ∧
      (∀ k : ℕ, 1 ≤ k → ∃ j, ∀ z ∈ G, ((k : ℝ)*d z : EReal) ≤ w j z) := by
  classical
  let ξ : PParabolic.Space n × ℝ := (x0,t0)
  let d : PParabolic.Space n × ℝ → ℝ := fun z =>
      ((p.val-1)/p.val)*PParabolic.spatialLength (z.1-x0)^(p.val/(p.val-1)) +
        (n : ℝ)*(z.2-t0)
  let b : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z =>
      (j+1 : ℝ)*((p.val-1)/p.val)*PParabolic.spatialLength (z.1-x0)^(p.val/(p.val-1)) +
        (n : ℝ)*(j+1 : ℝ)^(p.val-1)*(z.2-t0)
  let w : ℕ → PParabolic.Space n × ℝ → EReal := fun j z => (b j z : EReal)
  have hd := earliest_power_distance hn p x0 t0
  have htimeCl : ∀ z ∈ closure G, t0 ≤ z.2 :=
    closure_minimal (t := Prod.snd ⁻¹' Ici t0) (fun z hz => htime z hz)
      (isClosed_Ici.preimage continuous_snd)
  have hdCl : ∀ z ∈ closure G, 0 ≤ d z ∧ (d z = 0 ↔ z = ξ) :=
    fun z hz => hd.2 z (htimeCl z hz)
  have hb (j : ℕ) := PParabolic.Boundary.Internal.Comparison.earliest_power_barrier_homogeneous (n := n) p x0 t0 (j+1 : ℝ) (by positivity)
  have hgrowth (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ G) :
      min (j+1 : ℝ) ((j+1 : ℝ)^(p.val-1))*d z ≤ b j z :=
    earliest_power_growth p x0 t0 (j+1 : ℝ) z (htime z hz)
  have hwcont (j : ℕ) : ContinuousOn (w j) G :=
    (continuous_coe_real_ereal.comp (hb j).1.continuous).continuousOn
  have hsuper (j : ℕ) : PParabolic.IsSuperparabolic p G (w j) := by
    have hweak : PParabolic.IsWeakSupersolution p univ (b j) := by
      rcases (hb j).2.2.2.2 with ⟨hS,H,hH,heq⟩
      exact ⟨hS,H,hH,fun φ _ => (heq φ).symm.le⟩
    have hS := PParabolic.Boundary.Internal.Comparison.continuous_weak_supersolution_is_superparabolic hn p univ isOpen_univ (b j)
      (hb j).1.continuous.continuousOn hweak
    exact earliest_superparabolic_restrict_open hS hG (subset_univ _)
  have hWzero (j : ℕ) : Tendsto (w j) (𝓝[G] ξ) (𝓝 0) := by
    have hzero : b j ξ = 0 := by
      simp [b,ξ,PParabolic.Analysis.spatialLength_eq_norm,Real.zero_rpow
        (ne_of_gt (lt_trans zero_lt_one (PParabolic.Equation.Internal.Comparison.bottom_power_exponent_one_lt p)))]
    have hh := (continuous_coe_real_ereal.comp (hb j).1.continuous).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[G] ξ ≤ 𝓝 ξ)
    change Tendsto (w j) (𝓝[G] ξ) (𝓝 ((b j ξ : ℝ) : EReal)) at hh
    simpa only [hzero,EReal.coe_zero] using hh
  have hg : ∀ k : ℕ, 1 ≤ k → ∃ j, ∀ z ∈ G, ((k : ℝ)*d z : EReal) ≤ w j z := by
    intro k _hk
    have hlim : Tendsto (fun j : ℕ => min ((j+1 : ℕ) : ℝ)
        (((j+1 : ℕ) : ℝ)^(p.val-1))) atTop atTop :=
      (PParabolic.Boundary.Internal.Comparison.barrier_growth_factor_tendsto_atTop p).comp (tendsto_add_atTop_nat 1)
    obtain ⟨j,hj⟩ := (tendsto_atTop.1 hlim (k : ℝ)).exists
    refine ⟨j,?_⟩
    intro z hz
    have hmul := mul_le_mul_of_nonneg_right hj (hdCl z (subset_closure hz)).1
    exact EReal.coe_le_coe_iff.mpr (hmul.trans (by simpa only [Nat.cast_add,Nat.cast_one] using hgrowth j z hz))
  have hsep := PParabolic.Boundary.Internal.Comparison.strong_growth_boundary_separation_on_closure G hbdd ξ d hd.1.continuousOn hdCl w hg
  have hwpos (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ G) (hξ : ξ ∉ G) : 0 < w j z := by
    have hneq : z ≠ ξ := fun he => hξ (he ▸ hz)
    have hdz : 0 < d z := lt_of_le_of_ne (hdCl z (subset_closure hz)).1
      (Ne.symm (fun he => hneq ((hdCl z (subset_closure hz)).2.mp he)))
    have hfactor : 0 < min (j+1 : ℝ) ((j+1 : ℝ)^(p.val-1)) :=
      lt_min (by positivity) (Real.rpow_pos_of_pos (by positivity) _)
    exact EReal.coe_pos.mpr ((mul_pos hfactor hdz).trans_le (hgrowth j z hz))
  refine ⟨hd.1,hdCl,fun j => (hb j).2.2.2, hgrowth,w,fun _ _ => rfl,?_,hg⟩
  refine ⟨⟨?_,hsep⟩,hwcont,d,hd.1.continuousOn,hdCl,hg⟩
  intro j
  refine ⟨?_,hsuper j,hWzero j⟩
  intro z hz
  by_cases hξ : ξ ∈ G
  · have hzero : d ξ = 0 := (hdCl ξ (subset_closure hξ)).2.mpr rfl
    have hbad := (hG.mem_nhds hξ)
    obtain ⟨r,hr,hrsub⟩ := Metric.mem_nhds_iff.mp hbad
    let y : PParabolic.Space n × ℝ := (x0,t0-r/2)
    have hy : y ∈ Metric.ball ξ r := by
      simp only [Metric.mem_ball,y,ξ,Prod.dist_eq,dist_self,Real.dist_eq]
      have hh : |(t0-r/2)-t0| < r := by
        rw [show (t0-r/2)-t0 = -(r/2) by ring,abs_neg,abs_of_pos (half_pos hr)]
        linarith
      simpa using hh
    have hyG := hrsub hy
    have hytime := htime y hyG
    dsimp [y] at hytime
    linarith
  · exact hwpos j z hz hξ

/-- The source's no-past assumption supplies an actual Euclidean ball
whose intersection with U lies in the future. -/
private theorem earliest_point_future_ball {n : ℕ} (U : Set (PParabolic.Space n × ℝ))
    (hU : IsOpen U) (x0 : PParabolic.Space n) (t0 : ℝ)
    (hnot : (x0,t0) ∉ frontier (U ∩ {z | z.2 < t0})) :
    ∃ r : ℝ, 0 < r ∧ (x0,t0) ∈ PParabolic.Analysis.Internal.Comparison.spaceTimeBall (x0,t0) r ∧
      Disjoint (PParabolic.Analysis.Internal.Comparison.spaceTimeBall (x0,t0) r) (U ∩ {z | z.2 < t0}) ∧
      (∀ z ∈ U ∩ PParabolic.Analysis.Internal.Comparison.spaceTimeBall (x0,t0) r, t0 ≤ z.2) := by
  let P := U ∩ {z : PParabolic.Space n × ℝ | z.2 < t0}
  have hPopen : IsOpen P := hU.inter (isOpen_lt continuous_snd continuous_const)
  have hnotP : (x0,t0) ∉ P := by simp [P]
  have hnotcl : (x0,t0) ∉ closure P := by
    intro hc
    apply hnot
    rw [hPopen.frontier_eq]
    exact ⟨hc,hnotP⟩
  have hnb : (closure P)ᶜ ∈ 𝓝 (x0,t0) := isClosed_closure.isOpen_compl.mem_nhds hnotcl
  obtain ⟨r,hr,hrsub⟩ := PParabolic.Analysis.Internal.Comparison.spaceTimeBall_small (x0,t0) hnb
  refine ⟨r,hr,PParabolic.Analysis.Internal.Comparison.mem_spaceTimeBall_self (x0,t0) hr,?_ ,?_⟩
  · apply Set.disjoint_left.mpr
    intro z hzB hzP
    exact (hrsub hzB) (subset_closure hzP)
  · intro z hz
    by_contra hh
    have hzP : z ∈ P := ⟨hz.1,lt_of_not_ge hh⟩
    exact (hrsub hz.2) (subset_closure hzP)

private theorem earliest_weak_solution_restrict_to_subset {n : ℕ} (p : PParabolic.Exponent)
    (O W : Set (PParabolic.Space n × ℝ)) (hWO : W ⊆ O)
    (u : PParabolic.Space n × ℝ → ℝ) (hu : PParabolic.IsWeakSolution p O u) :
    PParabolic.IsWeakSolution p W u := by
  obtain ⟨hloc,G,hG,heq⟩ := hu
  refine ⟨⟨hloc.1.mono_measure (Measure.restrict_mono hWO le_rfl), ?_⟩,
    G, ⟨hG.1.mono_measure (Measure.restrict_mono hWO le_rfl), ?_⟩, ?_⟩
  · intro D hD b T hbT hc hs
    exact hloc.2 D hD b T hbT hc (hs.trans hWO)
  · intro D hD b T hbT hc hs
    exact hG.2 D hD b T hbT hc (hs.trans hWO)
  · intro φ
    let Φ : PParabolic.Analysis.smoothTestSubmodule O :=
      ⟨φ.val,φ.property.1,φ.property.2.1,φ.property.2.2.trans hWO⟩
    have hzeroW (z) (hz : z ∉ W) : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z = 0 :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u G φ.val
        (fun hm => hz (φ.property.2.2 hm))
    have hzeroO (z) (hz : z ∉ O) : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G Φ.val z = 0 :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u G Φ.val
        (fun hm => hz (Φ.property.2.2 hm))
    calc
      _ = ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z ∂volume :=
        setIntegral_eq_integral_of_forall_compl_eq_zero hzeroW
      _ = ∫ z in O, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G Φ.val z ∂volume :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero hzeroO).symm
      _ = 0 := heq Φ



/-- The source's future ball and homogeneous strong-barrier construction. -/
private theorem earliest_point_regular_paragraph_source {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (U : Set (PParabolic.Space n × ℝ)) (hne : U.Nonempty) (hU : IsOpen U)
    (hbdd : Bornology.IsBounded U) (x0 : PParabolic.Space n) (t0 : ℝ)
    (hξ : (x0,t0) ∈ frontier U)
    (hnot : (x0,t0) ∉ frontier (U ∩ {z | z.2 < t0})) :
    ∃ r : ℝ, 0 < r ∧ (x0,t0) ∈ PParabolic.Analysis.Internal.Comparison.spaceTimeBall (x0,t0) r ∧
      Disjoint (PParabolic.Analysis.Internal.Comparison.spaceTimeBall (x0,t0) r) (U ∩ {z | z.2 < t0}) ∧
      let G := U ∩ PParabolic.Analysis.Internal.Comparison.spaceTimeBall (x0,t0) r
      let d : PParabolic.Space n × ℝ → ℝ := fun z =>
        ((p.val-1)/p.val)*PParabolic.spatialLength (z.1-x0)^(p.val/(p.val-1)) +
          (n : ℝ)*(z.2-t0)
      let b : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z =>
        (j+1 : ℝ)*((p.val-1)/p.val)*PParabolic.spatialLength (z.1-x0)^(p.val/(p.val-1)) +
          (n : ℝ)*(j+1 : ℝ)^(p.val-1)*(z.2-t0)
      ∃ hξG : (x0,t0) ∈ frontier G,
        (∀ z ∈ G, t0 ≤ z.2) ∧ Continuous d ∧
        (∀ z ∈ closure G, 0 ≤ d z ∧ (d z = 0 ↔ z = (x0,t0))) ∧
        (∀ η : PParabolic.Space n × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η →
          (∫ z, ∑ i : Fin n, (z.1 i-x0 i)*fderiv ℝ η z (PParabolic.FunctionSpaces.Internal.basisVec i,0)) =
            -((n : ℝ)* ∫ z, η z)) ∧
        (∀ j : ℕ, ContDiff ℝ 1 (b j) ∧
          (∀ z, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (b j) z = (n : ℝ)*(j+1 : ℝ)^(p.val-1)) ∧
          (∀ z, PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (b j) z) =
            (j+1 : ℝ)^(p.val-1) • PParabolic.HilbertVec.ofVec (z.1-x0)) ∧
          (∀ η : PParabolic.Space n × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η →
            (∫ z, inner ℝ (PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (b j) z))
              (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η z)) =
              -(((n : ℝ)*(j+1 : ℝ)^(p.val-1)) * ∫ z, η z)) ∧
          PParabolic.IsPParabolic p G (b j) ∧
          (∀ z ∈ G, min (j+1 : ℝ) ((j+1 : ℝ)^(p.val-1))*d z ≤ b j z)) ∧
        ∃ w : ℕ → PParabolic.Space n × ℝ → EReal,
          (∀ j z, w j z = (b j z : EReal)) ∧ PParabolic.Supersolutions.Internal.Comparison.IsStrongBarrierFamily p G (x0,t0) w ∧
          (∀ k : ℕ, 1 ≤ k → ∃ j, ∀ z ∈ G, ((k : ℝ)*d z : EReal) ≤ w j z) ∧
          (∀ j, (∀ z ∈ G, 0 < (b j z : EReal)) ∧
            Tendsto (fun z => (b j z : EReal)) (𝓝[G] (x0,t0)) (𝓝 0)) ∧
          PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p G ⟨(x0,t0),hξG⟩ ∧
          PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p U ⟨(x0,t0),hξ⟩ := by
  obtain ⟨r,hr,hξB,hdis,htime⟩ := earliest_point_future_ball U hU x0 t0 hnot
  let G := U ∩ PParabolic.Analysis.Internal.Comparison.spaceTimeBall (x0,t0) r
  have hGopen : IsOpen G := hU.inter (PParabolic.Analysis.Internal.Comparison.isOpen_spaceTimeBall (x0,t0) r)
  have hGbdd : Bornology.IsBounded G := hbdd.subset inter_subset_left
  obtain ⟨hξG,hlocality⟩ := PParabolic.Boundary.Internal.Comparison.barrier_locality_source hn p hp U hne hU hbdd
    (x0,t0) (x0,t0) r hξ hξB
  have hGcl : (x0,t0) ∈ closure G := frontier_subset_closure hξG
  have hGne : G.Nonempty := by
    by_contra h
    have he : G = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    rw [he,closure_empty] at hGcl
    exact hGcl
  obtain ⟨hdc,hd,hpara,hgrowth,w,hweq,hw,hgrowthW⟩ :=
    earliest_power_barrier_family hn p G hGopen hGbdd x0 t0 htime
  have hregG := ((PParabolic.Boundary.Internal.Comparison.barrier_characterization_source hn p hp G hGne hGopen hGbdd
    (x0,t0) hξG).2).mpr ⟨w,hw⟩
  have hregU := hlocality.mpr hregG
  refine ⟨r,hr,hξB,hdis,hξG,htime,hdc,hd,?_,?_,w,hweq,hw,hgrowthW,?_,hregG,hregU⟩
  · intro η hη hcη
    exact PParabolic.Boundary.Internal.Comparison.source_spatial_identity_distribution x0 η hη hcη
  · intro j
    have hj := PParabolic.Boundary.Internal.Comparison.earliest_power_barrier_homogeneous (n := n) p x0 t0 (j+1 : ℝ) (by positivity)
    refine ⟨hj.1,hj.2.1,hj.2.2.1,?_,?_,hgrowth j⟩
    · intro η hη hcη
      have hform (z : PParabolic.Space n × ℝ) :
          inner ℝ (PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
            (fun y => (j+1 : ℝ)*((p.val-1)/p.val)*PParabolic.spatialLength (y.1-x0)^(p.val/(p.val-1)) +
              (n : ℝ)*(j+1 : ℝ)^(p.val-1)*(y.2-t0)) z))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η z) =
          (j+1 : ℝ)^(p.val-1) * ∑ i : Fin n, (z.1 i-x0 i)*fderiv ℝ η z (PParabolic.FunctionSpaces.Internal.basisVec i,0) := by
        rw [hj.2.2.1 z,inner_smul_left]
        simp only [conj_trivial,PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient,
          ← PParabolic.Analysis.Internal.spatialPairing_eq_inner,PParabolic.Analysis.Internal.spatialPairing,Pi.sub_apply]
      simp_rw [hform]
      rw [integral_const_mul,PParabolic.Boundary.Internal.Comparison.source_spatial_identity_distribution x0 η hη hcη]
      ring
    · exact ⟨hj.1.continuous.continuousOn,
        earliest_weak_solution_restrict_to_subset p univ G (subset_univ _) _ hj.2.2.2.2⟩
  · intro j
    constructor
    · intro z hz
      rw [← hweq j z]
      exact (hw.1.1 j).1 z hz
    · have he := funext (hweq j)
      rw [← he]
      exact (hw.1.1 j).2.2

/-- Earliest-point regularity, including the earliest-time-slice corollary. -/
theorem _root_.PParabolic.Boundary.Internal.Comparison.earliest_point_regular_source {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (U : Set (PParabolic.Space n × ℝ)) (hne : U.Nonempty) (hU : IsOpen U)
    (hbdd : Bornology.IsBounded U) (x0 : PParabolic.Space n) (t0 : ℝ)
    (hξ : (x0,t0) ∈ frontier U) :
    ((x0,t0) ∉ frontier (U ∩ {z | z.2 < t0}) →
      PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p U ⟨(x0,t0),hξ⟩) ∧
    ((∀ z ∈ U, t0 ≤ z.2) →
      PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p U ⟨(x0,t0),hξ⟩) := by
  have hfirst (hnot : (x0,t0) ∉ frontier (U ∩ {z | z.2 < t0})) :
      PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p U ⟨(x0,t0),hξ⟩ := by
    obtain ⟨_r,_hr,_hξB,_hdis,_hξG,_ht,_hdc,_hd,_hdiv,_hb,_w,_hweq,_hw,_hgrowthW,_hpositive,_hregG,hreg⟩ :=
      Wiener.Comparison.earliest_point_regular_paragraph_source hn p hp U hne hU hbdd x0 t0 hξ hnot
    exact hreg
  refine ⟨hfirst,?_⟩
  intro htime
  apply hfirst
  have he : U ∩ {z : PParabolic.Space n × ℝ | z.2 < t0} = ∅ := by
    ext z
    simp only [mem_inter_iff,mem_ofPred_eq,mem_empty_iff_false,iff_false,not_and]
    intro hz hlt
    exact (not_lt_of_ge (htime z hz)) hlt
  simp [he]

end Wiener.Comparison
