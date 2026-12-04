/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

import PParabolic.Regularity.Singular.PlateauBarrier
public import PParabolic.Analysis.Geometry.EuclideanBall
public import PParabolic.Equation.Weak.OpenDomain
import PParabolic.Equation.Weak.CarrierAdapters
import PParabolic.Regularity.Continuity.LocalSourceBounds
import Mathlib.Tactic

/-! Shifted singular barriers and their quantitative consequences. -/

public section
noncomputable section

namespace PParabolic.Regularity.Internal.LocalEnergy.Singular

open Set MeasureTheory Filter
open scoped Topology

private theorem exists_shifted_raw_singular_barrier {n : ℕ}
    (hn : 2 ≤ n) (p : {p : Exponent // p.val < 2}) :
    ∃ Cbar : ℝ, 0 < Cbar ∧ ∀ (R b s T ε : ℝ),
      0 < R → 0 < b → s < T → 0 < ε →
      ∃ (B : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
        IsWeakSupersolutionWith p.val (euclideanBall R ×ˢ Ioo (s-ε) T) B G ∧
        ∀ y ∈ euclideanBall R ×ˢ Ico s T,
          B y = Cbar*(y.2-s+ε)^(1/(2-p.val.val))*R^(-p.val.val/(2-p.val.val))*
            (1-(spatialLength y.1/R)^(p.val.val/(p.val.val-1)))^(-p.val.val/(2-p.val.val)) := by
  have hall := Regularity.Internal.LocalEnergy.Singular.exists_singular_plateau_barrier
    (n := n) (by omega : 1 ≤ n) p
  dsimp only at hall
  obtain ⟨_h1,_h2,_h3,Cphi,hCphi,P,H,F,_hP,_hH,_hPC,_hF1,_hF2,_hFC,_hdiv,hbar⟩ := hall
  let α := 2-p.val.val
  have hα : 0 < α := sub_pos.mpr p.property
  let Cbar := (Cphi*α)^(α⁻¹)
  have hCbar : 0 < Cbar := Real.rpow_pos_of_pos (mul_pos hCphi hα) _
  have hpow : Cbar^α = Cphi*α := Real.rpow_inv_rpow (mul_pos hCphi hα).le hα.ne'
  have hcoeff : Cphi ≤ Cbar^(2-p.val.val)/(2-p.val.val) := by
    change Cphi ≤ Cbar^α/α
    rw [hpow,mul_div_cancel_right₀ Cphi hα.ne']
  refine ⟨Cbar,hCbar,?_⟩
  intro R b s T ε hR hb hsT hε
  obtain ⟨B,G,hform,_hder,hraw,_hinit,_hlat⟩ :=
    hbar ⟨Cbar,hCbar⟩ ⟨R,hR⟩ (s-ε) T (by linarith) hcoeff
  refine ⟨B,G,hraw,?_⟩
  intro y hy
  have hf := hform y ⟨hy.1,by linarith only [hy.2.1,hε]⟩
  have ht : y.2-(s-ε) = y.2-s+ε := by ring
  simpa only [Regularity.Internal.LocalEnergy.Singular.singularPlateauBarrier,ht,neg_div] using hf

/-- For each `n,p`, one coefficient chosen before the cylinder data gives the shifted singular
barrier as a weak supersolution, continuous through the closed time interval on the open spatial
ball, and nonnegative there.
-/
theorem exists_shifted_singularLayer_weak_supersolution {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : p.val < 2) :
    ∃ Cbar : ℝ, 0 < Cbar ∧ ∀ (R b s T ε : ℝ),
      0 < R → 0 < b → s < T → 0 < ε →
      let B := fun y : Space n × ℝ =>
        Cbar*(y.2-s+ε)^(1/(2-p.val))*R^(-p.val/(2-p.val))*
          (1-(spatialLength y.1/R)^(p.val/(p.val-1)))^(-p.val/(2-p.val))
      IsWeakSupersolution p (spaceTimeCylinder (euclideanBall R) s T) B ∧
      ContinuousOn B (euclideanBall R ×ˢ Icc s T) ∧
      (∀ y ∈ euclideanBall R ×ˢ Icc s T, 0 ≤ B y) := by
  let ps : {p : Exponent // p.val < 2} := ⟨p,hp⟩
  obtain ⟨Cbar,hCbar,hraw⟩ := exists_shifted_raw_singular_barrier hn ps
  refine ⟨Cbar,hCbar,?_⟩
  intro R b s T ε hR hb hsT hε
  dsimp only
  let B : Space n × ℝ → ℝ := fun y =>
    Cbar*(y.2-s+ε)^(1/(2-p.val))*R^(-p.val/(2-p.val))*
      (1-(spatialLength y.1/R)^(p.val/(p.val-1)))^(-p.val/(2-p.val))
  let U : Set (Space n × ℝ) := euclideanBall R ×ˢ Ioo s T
  let U0 : Set (Space n × ℝ) := euclideanBall R ×ˢ Ioo (s-ε) T
  have hU : IsOpen U := (Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
  have hU0 : IsOpen U0 := (Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
  obtain ⟨B0,G0,hB0,hB0form⟩ := hraw R b s T ε hR hb hsT hε
  have hUsubset : U ⊆ U0 := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    exact ⟨hx,by linarith only [ht.1,hε],ht.2⟩
  have hEq : ∀ y ∈ U, B0 y = B y := by
    intro y hy
    have hfy := hB0form y ⟨hy.1,hy.2.1.le,hy.2.2⟩
    simpa only [B] using hfy
  have hEqAE : B0 =ᵐ[volume.restrict U] B := by
    filter_upwards [ae_restrict_mem hU.measurableSet] with y hy
    exact hEq y hy
  have hweak0 : IsWeakSupersolution p U0 B0 := by
    exact IsWeakSupersolutionWith.Internal.toOpenSupersolution (by
      simpa only [U0] using hB0)
  have hweakOnU : IsWeakSupersolution p U B0 :=
    IsWeakSupersolution.restrict_open p U0 U hU0 hU hUsubset B0 hweak0
  have hweakB : IsWeakSupersolution p U B :=
    IsWeakSupersolution.congr_ae_open p U hU B0 B hweakOnU hEqAE
  have hlarge : euclideanBall (n := n) R ×ˢ Icc s T ⊆
      euclideanBall R ×ˢ Ioo (s-ε) (T+1) := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    exact ⟨hx,by linarith only [ht.1,hε],by linarith only [ht.2]⟩
  have hcontBase :=
    (Regularity.Internal.LocalEnergy.Singular.plateau_joint_barrier_contDiff
      (n := n) ps Cbar R (s-ε) (T+1) hR).continuousOn
  have hcontB : ContinuousOn B (euclideanBall R ×ˢ Icc s T) := by
    have hcontBig : ContinuousOn B (euclideanBall R ×ˢ Ioo (s-ε) (T+1)) := by
      apply hcontBase.congr
      intro y hy
      dsimp only
      have ht : y.2-(s-ε) = y.2-s+ε := by ring
      have hx := plateau_scaled_length R hR y.1
      dsimp [B]
      rw [ht, hx]
      simp only [ps, neg_div]
    exact hcontBig.mono hlarge
  have hnonneg : ∀ y ∈ euclideanBall R ×ˢ Icc s T, 0 ≤ B y := by
    intro y hy
    have hx0 : 0 ≤ spatialLength y.1 := by
      rw [Analysis.spatialLength_eq_norm]
      exact norm_nonneg _
    have hd : 0 < p.val/(p.val-1) :=
      div_pos (lt_trans zero_lt_one p.one_lt) (sub_pos.mpr p.one_lt)
    have hbase : 0 ≤ 1-(spatialLength y.1/R)^(p.val/(p.val-1)) := by
      apply le_of_lt
      apply sub_pos.mpr
      exact Real.rpow_lt_one (div_nonneg hx0 hR.le)
        ((div_lt_one hR).mpr hy.1) hd
    have htime : 0 ≤ y.2-s+ε := by linarith only [hy.2.1,hε]
    exact mul_nonneg (mul_nonneg (mul_nonneg hCbar.le
      (Real.rpow_nonneg htime _)) (Real.rpow_nonneg hR.le _))
      (Real.rpow_nonneg hbase _)
  refine ⟨?_,hcontB,hnonneg⟩
  · change IsWeakSupersolution p (euclideanBall R ×ˢ Ioo s T) B
    exact hweakB

private theorem singular_plateau_scale_identity (p : {p : Exponent // p.val < 2})
    {R τ : ℝ} (hR : 0 < R) (hτ : 0 ≤ τ) :
    τ^(1/(2-p.val.val))*R^(-p.val.val/(2-p.val.val)) =
      (τ/R^p.val.val)^(1/(2-p.val.val)) := by
  rw [Real.div_rpow hτ (Real.rpow_nonneg hR.le _), ← Real.rpow_mul hR.le]
  rw [show -p.val.val/(2-p.val.val) = -(p.val.val*(1/(2-p.val.val))) by ring,
    Real.rpow_neg hR.le, div_eq_mul_inv]
  simp only [div_eq_mul_inv]

private theorem exists_inner_loss_constant_subtype (p : {p : Exponent // p.val < 2})
    {Cbar : ℝ} (hCbar : 0 < Cbar) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (R s t : ℝ), 0 < R → s < t →
      ∀ x : Space n, spatialLength x ≤ R/2 →
      Cbar*(t-s)^(1/(2-p.val.val))*R^(-p.val.val/(2-p.val.val))*
        (1-(spatialLength x/R)^(p.val.val/(p.val.val-1)))^(-p.val.val/(2-p.val.val)) ≤
      C*((t-s)/R^p.val.val)^(1/(2-p.val.val)) := by
  let d := p.val.val/(p.val.val-1)
  let β := p.val.val/(2-p.val.val)
  have hd : 0 < d := div_pos p.val.pos (sub_pos.mpr p.val.one_lt)
  have hβ : 0 < β := div_pos p.val.pos (sub_pos.mpr p.property)
  have hbase : 0 < 1-(1/2:ℝ)^d :=
    sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) hd)
  let L := (1-(1/2:ℝ)^d)^(-β)
  have hL : 0 < L := Real.rpow_pos_of_pos hbase _
  refine ⟨Cbar*L,mul_pos hCbar hL,?_⟩
  intro n R s t hR hst x hx
  have hx0 : 0 ≤ spatialLength x := by
    rw [Analysis.spatialLength_eq_norm]
    exact norm_nonneg _
  have hq : spatialLength x/R ≤ 1/2 := (div_le_iff₀ hR).mpr (by linarith only [hx])
  have hp : (spatialLength x/R)^d ≤ (1/2:ℝ)^d :=
    Real.rpow_le_rpow (div_nonneg hx0 hR.le) hq hd.le
  have hbases : 1-(1/2:ℝ)^d ≤ 1-(spatialLength x/R)^d := by
    linarith only [hp]
  have hbaseX : 0 < 1-(spatialLength x/R)^d := hbase.trans_le hbases
  have hprofile : (1-(spatialLength x/R)^d)^(-β) ≤ L := by
    rw [Real.rpow_neg hbaseX.le]
    dsimp only [L]
    rw [Real.rpow_neg hbase.le]
    exact (inv_le_inv₀ (Real.rpow_pos_of_pos hbaseX _) (Real.rpow_pos_of_pos hbase _)).mpr
      (Real.rpow_le_rpow hbase.le hbases hβ.le)
  have hA : 0 ≤ Cbar*(t-s)^(1/(2-p.val.val))*R^(-p.val.val/(2-p.val.val)) :=
    mul_nonneg (mul_nonneg hCbar.le (Real.rpow_nonneg (sub_pos.mpr hst).le _))
      (Real.rpow_nonneg hR.le _)
  calc
    Cbar*(t-s)^(1/(2-p.val.val))*R^(-p.val.val/(2-p.val.val))*
        (1-(spatialLength x/R)^(p.val.val/(p.val.val-1)))^(-p.val.val/(2-p.val.val)) ≤
      Cbar*(t-s)^(1/(2-p.val.val))*R^(-p.val.val/(2-p.val.val))*L := by
        simpa only [d,β,neg_div] using mul_le_mul_of_nonneg_left hprofile hA
    _ = (Cbar*L)*((t-s)/R^p.val.val)^(1/(2-p.val.val)) := by
      rw [← singular_plateau_scale_identity p hR (sub_pos.mpr hst).le]
      ring

/-- The constant is chosen from `p` and `Cbar` before the dimension, radius, times, and spatial
point; the estimate includes the closed half-radius endpoint. -/
theorem exists_singularLayer_inner_loss_constant (p : Exponent) (hp : p.val < 2) {Cbar : ℝ}
    (hCbar : 0 < Cbar) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (R s t : ℝ), 0 < R → s < t →
      ∀ x : Space n, spatialLength x ≤ R/2 →
      Cbar*(t-s)^(1/(2-p.val))*R^(-p.val/(2-p.val))*
        (1-(spatialLength x/R)^(p.val/(p.val-1)))^(-p.val/(2-p.val)) ≤
      C*((t-s)/R^p.val)^(1/(2-p.val)) := by
  let ps : {p : Exponent // p.val < 2} := ⟨p,hp⟩
  simpa only using exists_inner_loss_constant_subtype ps hCbar

/-- For every positive coefficient in the exact shifted singular profile, its lateral blowup gives
one annular collar, uniformly for times in `[s,T]`. -/
theorem exists_shifted_singularLayer_collar_le {n : ℕ} (p : Exponent) (hp : p.val < 2)
    (Cbar R b ε s T : ℝ) (hCbar : 0 < Cbar) (hR : 0 < R) (_hb : 0 < b)
    (_hsT : s < T) (hε : 0 < ε) :
    ∃ r0 : ℝ, R/2 < r0 ∧ r0 < R ∧
      ∀ x : Space n, r0 < spatialLength x → spatialLength x < R →
        ∀ t ∈ Icc s T,
          b ≤ Cbar*(t-s+ε)^(1/(2-p.val))*R^(-p.val/(2-p.val))*
            (1-(spatialLength x/R)^(p.val/(p.val-1)))^(-p.val/(2-p.val)) := by
  let ps : {p : Exponent // p.val < 2} := ⟨p, hp⟩
  let d := p.val/(p.val-1)
  let β := p.val/(2-p.val)
  let δ := 1/(2-p.val)
  have hd : 0 < d := div_pos (lt_trans zero_lt_one p.one_lt)
    (sub_pos.mpr p.one_lt)
  have hδ : 0 < δ := one_div_pos.mpr (sub_pos.mpr hp)
  have hbl := Regularity.Internal.LocalEnergy.Singular.plateau_lateral_blowup
    ps Cbar R (s-ε) s hCbar hR (by linarith only [hε])
  dsimp only at hbl
  have heps : s-(s-ε) = ε := by ring
  rw [heps] at hbl
  have hev : ∀ᶠ r : ℝ in 𝓝[<] R,
      b ≤ Cbar*ε^δ*R^(-β)*(1-(r/R)^d)^(-β) :=
    hbl.eventually (eventually_ge_atTop b)
  obtain ⟨U,hU,hUS⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hev
  obtain ⟨a,q,⟨haR,hRq⟩,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hU
  let q0 := max (R/2) a
  have hq0R : q0 < R := max_lt (half_lt_self hR) haR
  let r0 := (q0+R)/2
  have hr0 : R/2 < r0 := by
    dsimp [r0, q0]
    linarith [le_max_left (R/2) a]
  have hr0a : a < r0 := by
    dsimp [r0, q0]
    linarith [le_max_right (R/2) a]
  have hr0R : r0 < R := by
    dsimp [r0]
    linarith
  refine ⟨r0,hr0,hr0R,?_⟩
  intro x hr0x hxR t ht
  let r := spatialLength x
  have hr0r : r0 < r := by simpa only [r] using hr0x
  have hrR : r < R := by simpa only [r] using hxR
  have hr : 0 < r := (half_pos hR).trans (hr0.trans hr0r)
  have hbound : b ≤ Cbar*ε^δ*R^(-β)*(1-(r/R)^d)^(-β) := by
    apply hUS
    exact ⟨hsub ⟨hr0a.trans hr0r,hrR.trans hRq⟩,hrR⟩
  have htime : ε ≤ t-s+ε := by linarith only [ht.1]
  have hpow : ε^δ ≤ (t-s+ε)^δ := Real.rpow_le_rpow hε.le htime hδ.le
  have hbase : 0 ≤ 1-(r/R)^d := by
    have hh := Real.rpow_lt_one (div_nonneg hr.le hR.le)
      ((div_lt_one hR).mpr hrR) hd
    exact sub_nonneg.mpr hh.le
  have hspatial : 0 ≤ R^(-β)*(1-(r/R)^d)^(-β) :=
    mul_nonneg (Real.rpow_nonneg hR.le _) (Real.rpow_nonneg hbase _)
  have hmul := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpow hCbar.le) hspatial
  have hbound' : b ≤ Cbar*(t-s+ε)^δ*R^(-β)*(1-(r/R)^d)^(-β) := by
    exact hbound.trans (by simpa only [mul_assoc] using hmul)
  simpa only [r, d, β, δ, neg_div] using hbound'

end PParabolic.Regularity.Internal.LocalEnergy.Singular
end
