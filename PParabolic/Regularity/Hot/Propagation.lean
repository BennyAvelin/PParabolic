/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Hot.DyadicStage
public import PParabolic.Regularity.Hot.OneStepComposition
public import PParabolic.Regularity.Harnack.Selection.Geometry
public import PParabolic.Regularity.Degenerate.PersistenceRightTrace
-- The spatial triangle estimate gives the finite-walk bound.
import PParabolic.Regularity.Singular.Mass.Geometry
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Hot
end Wiener.LocalEnergy.Hot

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Wiener.LocalEnergy.Hot

@[expose] def _root_.PParabolic.Regularity.Internal.LocalEnergy.Hot.hotWalkHeight (μ H : ℝ) (L : ℕ) : ℝ := μ^(L+1)*H
@[expose] def _root_.PParabolic.Regularity.Internal.LocalEnergy.Hot.hotActualWindow (p s A H : ℝ) : Set ℝ :=
  Ioo (s+(A+1)*H^(2-p)) (s+(A+2)*H^(2-p))

private theorem hot_sync_duration_eq {pval Tstep muO eta H kappa : ℝ}
    (hmuO : 0 < muO) (heta : 0 < eta) (hH : 0 < H)
    (hkappa : kappa = Tstep*muO^(pval-2)) :
    Tstep*(eta*H/muO)^(2-pval)*(1/4:ℝ)^pval =
      kappa*(eta*H)^(2-pval)*(1/4:ℝ)^pval := by
  have hdiv : (eta*H/muO)^(2-pval) =
      (eta*H)^(2-pval)/muO^(2-pval) := by
    exact Real.div_rpow (mul_nonneg heta.le hH.le) hmuO.le _
  have hmuPow : muO^(2-pval) = (muO^(pval-2))⁻¹ := by
    rw [show 2-pval = -(pval-2) by ring, Real.rpow_neg hmuO.le]
  have hscale : (eta*H/muO)^(2-pval) =
      (eta*H)^(2-pval)*muO^(pval-2) := by
    rw [hdiv, hmuPow]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos hmuO _)]
  calc
    Tstep*(eta*H/muO)^(2-pval)*(1/4:ℝ)^pval =
        Tstep*(eta*H)^(2-pval)*muO^(pval-2)*(1/4:ℝ)^pval := by
      rw [hscale]
      ring
    _ = Tstep*muO^(pval-2)*(eta*H)^(2-pval)*(1/4:ℝ)^pval := by ring
    _ = kappa*(eta*H)^(2-pval)*(1/4:ℝ)^pval := by rw [hkappa]

private theorem boundedEnergyTrace_restrict_top {n : ℕ} {hn : 2 ≤ n}
    {p : PParabolic.Exponent} {s T T' : ℝ} {u : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n} (hT : T' ≤ T)
    (hu : PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p s T u G) :
    PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p s T' u G := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · let U : Set (PParabolic.Space n × ℝ) :=
      {x : PParabolic.Space n | PParabolic.spatialLength x < 8} ×ˢ Ioo s T
    let V : Set (PParabolic.Space n × ℝ) :=
      {x : PParabolic.Space n | PParabolic.spatialLength x < 8} ×ˢ Ioo s T'
    have hVU : V ⊆ U := by
      rintro ⟨x,t⟩ ⟨hx,ht⟩
      exact ⟨hx, ⟨ht.1, lt_of_lt_of_le ht.2 hT⟩⟩
    have hraw : PParabolic.IsWeakSupersolutionWith p V u G := by
      refine ⟨?_, ?_⟩
      · refine ⟨?_, ?_, ?_⟩
        · exact hu.1.1.1.mono_measure (Measure.restrict_mono hVU le_rfl)
        · exact hu.1.1.2.1.mono_measure (Measure.restrict_mono hVU le_rfl)
        · intro D hD hDc a b hab hDU
          exact hu.1.1.2.2 D hD hDc a b hab (fun z hz => hVU (hDU hz))
      · intro φ hφ
        let φU : PParabolic.Analysis.smoothTestSubmodule U :=
          ⟨φ.val, φ.property.1, φ.property.2.1, φ.property.2.2.trans hVU⟩
        have hpos := hu.1.2 φU (fun z => hφ z)
        have heq : (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z
              ∂volume.restrict V) =
            ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φU.val z
              ∂volume.restrict U := by
          rw [setIntegral_eq_integral_of_forall_compl_eq_zero
            (fun z hz => PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
              p u G φ.val (fun hs => hz (φ.property.2.2 hs))),
            setIntegral_eq_integral_of_forall_compl_eq_zero
            (fun z hz => PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
              p u G φU.val (fun hs => hz (φU.property.2.2 hs)))]
        rw [heq]
        exact hpos
    simpa only [U, V] using hraw
  · obtain ⟨M,hM⟩ := hu.2.1
    let hVU : ({x : PParabolic.Space n | PParabolic.spatialLength x < 8} ×ˢ Ioo s T') ⊆
        ({x : PParabolic.Space n | PParabolic.spatialLength x < 8} ×ˢ Ioo s T) := by
      rintro ⟨x,t⟩ ⟨hx,ht⟩
      exact ⟨hx, ⟨ht.1, lt_of_lt_of_le ht.2 hT⟩⟩
    refine ⟨M, ae_mono (Measure.restrict_mono hVU le_rfl) hM⟩
  · intro D ho hb hD a b hsa hab hbT'
    exact hu.2.2.1 D ho hb hD a b hsa hab (lt_of_lt_of_le hbT' hT)
  · intro R hR hR8 t ht
    obtain ⟨hm, hcont⟩ := hu.2.2.2 R hR hR8 t
      ⟨ht.1, ht.2.trans_le hT⟩
    have hsub : Ico s T' ⊆ Ico s T := by
      rintro x ⟨hxs, hxT'⟩
      exact ⟨hxs, hxT'.trans_le hT⟩
    exact ⟨hm, hcont.mono_left (nhdsWithin_mono t hsub)⟩

private theorem hot_select_strict_slice {n : ℕ} {D : Set (PParabolic.Space n)}
    {a b H : ℝ} (hab : a < b) (u : PParabolic.Space n × ℝ → ℝ)
    (horder : ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo a b), H < u z) :
    ∃ t ∈ Ioo a b,
      ∀ᵐ x ∂volume.restrict D, H < u (x,t) := by
  let μ : Measure (PParabolic.Space n) := volume.restrict D
  let J : Set ℝ := Ioo a b
  have hprod : ∀ᵐ z ∂μ.prod (volume.restrict J), H < u z := by
    simpa only [μ, J, Measure.prod_restrict, ← Measure.volume_eq_prod] using horder
  have hsections := Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := volume.restrict J) (ν := μ)).quasiMeasurePreserving.ae hprod)
  have htime : ∀ᵐ t ∂volume.restrict J,
      ∀ᵐ x ∂μ, H < u (x,t) := by
    simpa only [μ, J, ae_restrict_iff_subtype measurableSet_Ioo,
      Prod.swap_prod_mk] using hsections
  have hJne : volume J ≠ 0 := by
    change volume (Ioo a b) ≠ 0
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
  obtain ⟨t, ht, hs⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hJne htime
  exact ⟨t, ht, hs⟩

private theorem hot_cover_ae {n L : ℕ} (z : Fin (L+1) → PParabolic.Space n)
    (a b : ℝ) (P : PParabolic.Space n × ℝ → Prop)
    (hcover : PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0:PParabolic.Space n) 4 ⊆ ⋃ i, PParabolic.Regularity.LocalEnergy.Hot.spatialBall (z i) (1/8:ℝ))
    (hlocal : ∀ i, ∀ᵐ w ∂volume.restrict
      (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (z i) (1/8:ℝ) ×ˢ Ioo a b), P w) :
    ∀ᵐ w ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0:PParabolic.Space n) 4 ×ˢ Ioo a b), P w := by
  have hraw : ∀ᵐ w ∂volume, ∀ i : Fin (L+1),
      w ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (z i) (1/8:ℝ) ×ˢ Ioo a b → P w := by
    apply ae_all_iff.mpr
    intro i
    exact (ae_restrict_iff'
      ((PParabolic.Regularity.Internal.LocalEnergy.Hot.isOpen_spatialBall (z i) (1/8:ℝ)).measurableSet.prod measurableSet_Ioo)).mp
      (hlocal i)
  apply (ae_restrict_iff'
    ((PParabolic.Regularity.Internal.LocalEnergy.Hot.isOpen_spatialBall (0:PParabolic.Space n) 4).measurableSet.prod measurableSet_Ioo)).2
  filter_upwards [hraw] with w hw hwB
  rcases w with ⟨x,t⟩
  rcases hwB with ⟨hx,ht⟩
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hcover hx)
  exact hw i ⟨hi,ht⟩

private theorem hot_product_ae_slices {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ}
    (P : PParabolic.Space n × ℝ → Prop)
    (hP : ∀ᵐ w ∂volume.restrict (D ×ˢ Ioo a b), P w) :
    ∀ᵐ t ∂volume.restrict (Ioo a b),
      ∀ᵐ x ∂volume.restrict D, P (x,t) := by
  let μ : Measure (PParabolic.Space n) := volume.restrict D
  let J : Set ℝ := Ioo a b
  have hprod : ∀ᵐ w ∂μ.prod (volume.restrict J), P w := by
    simpa only [μ, J, Measure.prod_restrict, ← Measure.volume_eq_prod] using hP
  have hsections := Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := volume.restrict J) (ν := μ)).quasiMeasurePreserving.ae hprod)
  simpa only [μ, J, ae_restrict_iff_subtype measurableSet_Ioo,
    Prod.swap_prod_mk] using hsections

private theorem hot_final_assembly {n L : ℕ} (p : PParabolic.Exponent)
    (u : PParabolic.Space n × ℝ → ℝ) (z : Fin (L+1) → PParabolic.Space n) (a b : ℝ)
    (hab : a < b) (P : PParabolic.Space n × ℝ → Prop)
    (hcover : PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0:PParabolic.Space n) 4 ⊆ ⋃ i, PParabolic.Regularity.LocalEnergy.Hot.spatialBall (z i) (1/8:ℝ))
    (hlocal : ∀ i, ∀ᵐ w ∂volume.restrict
      (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (z i) (1/8:ℝ) ×ˢ Ioo a b), P w)
    (hLeb : ∀ᵐ t ∂volume.restrict (Ioo a b), PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u t) :
    (∀ᵐ w ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0:PParabolic.Space n) 4 ×ˢ Ioo a b), P w) ∧
    ∃ t ∈ Ioo a b, PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u t ∧
      ∀ᵐ x ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0:PParabolic.Space n) 4), P (x,t) := by
  have hglobal := hot_cover_ae z a b P hcover hlocal
  have hsections := hot_product_ae_slices P hglobal
  have hgood := hLeb.and hsections
  have hJne : volume (Ioo a b) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
  obtain ⟨t, ht, ⟨htLeb, hslice⟩⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hJne hgood
  exact ⟨hglobal,t,ht,htLeb,hslice⟩

private theorem hot_raw_ae_isLebesgueTime_of_energy {n : ℕ} (p : PParabolic.Exponent)
    {a b : ℝ} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p
      ({x : PParabolic.Space n | PParabolic.spatialLength x < 8} ×ˢ Ioo a b) u G) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u t := by
  apply PParabolic.Regularity.Internal.LocalEnergy.Hot.raw_ae_isLebesgueTime p hu
  rintro ⟨x,t⟩ ⟨hx,ht⟩
  have hx' : PParabolic.spatialLength x < 8 := by
    change PParabolic.spatialLength (x-(0:PParabolic.Space n))<8 at hx
    simpa only [sub_zero] using hx
  exact ⟨Set.mem_ofPred_eq.mpr hx',ht⟩

private theorem hot_ae_restrict_Ioo {a b c d : ℝ} {P : ℝ → Prop}
    (hsub : Ioo a b ⊆ Ioo c d)
    (hP : ∀ᵐ t ∂volume.restrict (Ioo c d), P t) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), P t := by
  exact ae_mono (Measure.restrict_mono_set volume hsub) hP

private theorem hot_left_window_increment_pos {A Hq : ℝ}
    (hA : 0 < A) (hHq : 0 < Hq) : 0 < (A+1)*Hq :=
  mul_pos (add_pos hA zero_lt_one) hHq

private theorem hot_local_actualWindow {n : ℕ} (p s A H eta : ℝ)
    (z : PParabolic.Space n) (u : PParabolic.Space n × ℝ → ℝ)
    (h : ∀ᵐ w ∂volume.restrict
      (PParabolic.Regularity.LocalEnergy.Hot.spatialBall z (1/8:ℝ) ×ˢ
        Ioo (s+(A+1)*H^(2-p)) (s+(A+2)*H^(2-p))), eta*H ≤ u w) :
    ∀ᵐ w ∂volume.restrict
      (PParabolic.Regularity.LocalEnergy.Hot.spatialBall z (1/8:ℝ) ×ˢ PParabolic.Regularity.Internal.LocalEnergy.Hot.hotActualWindow p s A H), eta*H ≤ u w := h

private theorem hot_slice_lower {n : ℕ} (u : PParabolic.Space n × ℝ → ℝ)
    {cδ N r theta eta H H0 τ : ℝ}
    (hslice : ∀ᵐ x ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0:PParabolic.Space n) 4),
      eta*H ≤ u (x,τ))
    (hNr : cδ*N*r^theta ≤ eta*H) (hH0 : cδ*H0 ≤ eta*H) :
    ∀ᵐ x ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0:PParabolic.Space n) 4),
      cδ*N*r^theta ≤ u (x,τ) ∧ cδ*H0 ≤ u (x,τ) := by
  filter_upwards [hslice] with x hx
  exact ⟨hNr.trans hx,hH0.trans hx⟩

private theorem hot_spatial_walk (n : ℕ) :
    ∃ L : ℕ, ∀ y ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 3,
      ∃ z : Fin (L+1) → PParabolic.Space n,
        z ⟨0, Nat.zero_lt_succ L⟩ = y ∧
        (∀ i, PParabolic.spatialLength (z i) ≤ 4) ∧
        (∀ i : Fin L, PParabolic.spatialLength (z i.succ-z i.castSucc) ≤ (1/8:ℝ)) ∧
        PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 4 ⊆ ⋃ i, PParabolic.Regularity.LocalEnergy.Hot.spatialBall (z i) (1/8) ∧
        (∀ i, PParabolic.Regularity.LocalEnergy.Hot.spatialBall (z i) (1/2) ⊆ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 (9/2)) ∧
        (∀ i : Fin L, PParabolic.Regularity.LocalEnergy.Hot.spatialBall (z i.succ) (1/8) ⊆
          PParabolic.Regularity.LocalEnergy.Hot.spatialBall (z i.castSucc) (1/4)) := by
  obtain ⟨L, hwalk⟩ := PParabolic.Regularity.Internal.Selection.Hot.finite_spatial_walk n
  refine ⟨L, ?_⟩
  intro y hy
  have hy' : PParabolic.HilbertVec.ofVec y ∈ Metric.ball (0 : PParabolic.HilbertVec n) 3 := by
    simpa [Metric.mem_ball, dist_eq_norm, PParabolic.Regularity.LocalEnergy.Hot.spatialBall, PParabolic.Analysis.spatialLength_eq_norm] using hy
  obtain ⟨zH, hz0, hzclosed, hzstep, hzcover, hzballs, _hcompact, _hinside⟩ :=
    hwalk (PParabolic.HilbertVec.ofVec y) hy'
  let z : Fin (L+1) → PParabolic.Space n := fun i => (zH i).toVec
  have hzlen : ∀ i : Fin L,
      PParabolic.spatialLength (z i.succ-z i.castSucc) ≤ (1/8:ℝ) := by
    intro i
    have heq : PParabolic.spatialLength (z i.succ-z i.castSucc) =
        dist (zH i.castSucc) (zH i.succ) := by
      rw [PParabolic.Analysis.spatialLength_eq_norm]
      simpa [z, dist_eq_norm] using (norm_sub_rev (zH i.castSucc) (zH i.succ)).symm
    rw [heq]
    exact hzstep i
  refine ⟨z, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [z] using congrArg PParabolic.HilbertVec.toVec hz0
  · intro i
    have hi := hzclosed i
    simpa [z, dist_eq_norm, PParabolic.Analysis.spatialLength_eq_norm] using hi
  · intro i
    exact hzlen i
  · intro x hx
    have hxH : PParabolic.HilbertVec.ofVec x ∈ Metric.ball (0 : PParabolic.HilbertVec n) 4 := by
      simpa [Metric.mem_ball, dist_eq_norm, PParabolic.Regularity.LocalEnergy.Hot.spatialBall, PParabolic.Analysis.spatialLength_eq_norm] using hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hzcover hxH)
    apply Set.mem_iUnion.mpr
    refine ⟨i, ?_⟩
    have heq : PParabolic.spatialLength (x-z i) = dist (zH i) (PParabolic.HilbertVec.ofVec x) := by
      rw [PParabolic.Analysis.spatialLength_eq_norm]
      simpa [z, dist_eq_norm] using (norm_sub_rev (zH i) (PParabolic.HilbertVec.ofVec x)).symm
    change PParabolic.spatialLength (x-z i) < 1/8
    rw [heq]
    change dist (PParabolic.HilbertVec.ofVec x) (zH i) < 1/8 at hi
    simpa [dist_comm] using hi
  · intro i x hx
    have hx' : PParabolic.spatialLength (x-z i) < 1/2 := hx
    have htri : PParabolic.spatialLength x ≤ PParabolic.spatialLength (x-z i)+PParabolic.spatialLength (z i) := by
      have h := PParabolic.Regularity.LocalEnergy.Singular.mass_spatialLength_add_le (x-z i) (z i)
      simpa only [sub_add_cancel] using h
    have hzi : PParabolic.spatialLength (z i) ≤ 4 := by
      simpa [z, dist_eq_norm, PParabolic.Analysis.spatialLength_eq_norm] using hzclosed i
    change PParabolic.spatialLength (x-(0:PParabolic.Space n)) < 9/2
    simpa only [sub_zero] using lt_of_le_of_lt htri (by linarith [hx', hzi])
  · intro i x hx
    have hx' : PParabolic.spatialLength (x-z i.succ) < 1/8 := hx
    have htri : PParabolic.spatialLength (x-z i.castSucc) ≤
        PParabolic.spatialLength (x-z i.succ)+PParabolic.spatialLength (z i.succ-z i.castSucc) := by
      have h := PParabolic.Regularity.LocalEnergy.Singular.mass_spatialLength_add_le
        (x-z i.succ) (z i.succ-z i.castSucc)
      convert h using 1
      abel
    change PParabolic.spatialLength (x-z i.castSucc) < 1/4
    exact lt_of_le_of_lt htri (by linarith [hx', hzlen i])

private theorem hot_walk_step_cost_bound {k : ℕ} {nu alpha Hj H N0 Tstep Tstar pval : ℝ}
    (hTstep : 0 < Tstep) (hTstepLe : Tstep ≤ Tstar)
    (hTstarPos : 0 < Tstar) (hTalpha : Tstep*alpha^(2-pval) ≤ Tstar)
    (hnuPos : 0 < nu) (hN0Pos : 0 < N0)
    (halphaPos : 0 < alpha) (hHjPos : 0 < Hj) (hHpos : 0 < H)
    (hHjPowH : Hj^(2-pval) ≤ H^(2-pval))
    (hNkPow : (nu^k*N0)^(2-pval) ≤ H^(2-pval))
    (hRad : (1/8:ℝ)^pval ≤ 1)
    (hN0 : N0 = alpha*Hj) :
    Tstep*(nu^k*N0)^(2-pval)*(1/8:ℝ)^pval ≤ Tstar*H^(2-pval) := by
  by_cases hk0 : k=0
  · subst k
    have hN0pow : N0^(2-pval) = alpha^(2-pval)*Hj^(2-pval) := by
      rw [hN0, Real.mul_rpow (le_of_lt halphaPos) (le_of_lt hHjPos)]
    have hradBound : Tstep*N0^(2-pval)*(1/8:ℝ)^pval ≤ Tstep*N0^(2-pval) := by
      have hcoef : 0 ≤ Tstep*N0^(2-pval) := by positivity
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hRad hcoef
    calc
      Tstep*(nu^0*N0)^(2-pval)*(1/8:ℝ)^pval ≤ Tstep*N0^(2-pval) := by
        simpa only [pow_zero,one_mul] using hradBound
      _ = (Tstep*alpha^(2-pval))*Hj^(2-pval) := by rw [hN0pow]; ring
      _ ≤ Tstar*Hj^(2-pval) :=
        mul_le_mul_of_nonneg_right hTalpha (by positivity)
      _ ≤ Tstar*H^(2-pval) :=
        mul_le_mul_of_nonneg_left hHjPowH hTstarPos.le
  · have hprod : Tstep*(nu^k*N0)^(2-pval) ≤ Tstar*H^(2-pval) :=
      mul_le_mul hTstepLe hNkPow (by positivity) (by positivity)
    calc
      Tstep*(nu^k*N0)^(2-pval)*(1/8:ℝ)^pval ≤
          (Tstar*H^(2-pval))*(1/8:ℝ)^pval :=
        mul_le_mul_of_nonneg_right hprod (by positivity)
      _ ≤ Tstar*H^(2-pval) := by
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left hRad (mul_nonneg hTstarPos.le (Real.rpow_nonneg hHpos.le _))

private theorem hot_prefix_walk_cost_bound {L k : ℕ} {f : ℕ → ℝ} {Tstar Hq : ℝ}
    (hC : 0 ≤ Tstar*Hq) (hk : k ≤ L) (hf : ∀ m, m ≤ L → f m ≤ Tstar*Hq) :
    ∑ m ∈ Finset.range (k+1), f m ≤ ((L+1:ℝ)*Tstar)*Hq := by
  calc
    ∑ m ∈ Finset.range (k+1), f m ≤
      ∑ m ∈ Finset.range (k+1), Tstar*Hq :=
        Finset.sum_le_sum (fun m hm =>
          hf m ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)).trans hk))
    _ = ((k+1:ℕ):ℝ)*(Tstar*Hq) := by simp
    _ ≤ ((L+1:ℝ)*Tstar)*Hq := by
      calc
        ((k+1:ℕ):ℝ)*(Tstar*Hq) ≤ ((L+1:ℝ)*(Tstar*Hq)) := by
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hk 1) hC
        _ = ((L+1:ℝ)*Tstar)*Hq := by ring

private theorem hot_A0_le_clock_coefficient {Cclock Cwalk mudelta pval : ℝ}
    (hCclock : 0 ≤ Cclock)
    (hmudelta : 0 < mudelta) (hmudeltaOne : mudelta ≤ 1)
    (hp : 2 < pval) :
    Cclock+Cwalk ≤ Cclock*mudelta^(2-pval)+Cwalk := by
  have hinv : 1 ≤ mudelta⁻¹ := by
    rw [inv_eq_one_div]
    apply (le_div_iff₀ hmudelta).2
    calc
      1*mudelta ≤ 1*1 := mul_le_mul_of_nonneg_left hmudeltaOne (by norm_num)
      _ = 1 := by ring
  have hbeta : 0 ≤ pval-2 := sub_nonneg.mpr hp.le
  have hpow : 1 ≤ (mudelta⁻¹)^(pval-2) := Real.one_le_rpow hinv hbeta
  have heq : mudelta^(2-pval) = (mudelta⁻¹)^(pval-2) := by
    rw [show 2-pval = -(pval-2) by ring, Real.rpow_neg_eq_inv_rpow]
  have hmuPow : 1 ≤ mudelta^(2-pval) := by rw [heq]; exact hpow
  have hmul : Cclock ≤ Cclock*mudelta^(2-pval) :=
    le_mul_of_one_le_right hCclock hmuPow
  calc
    Cclock+Cwalk ≤ Cclock*mudelta^(2-pval)+Cwalk := add_le_add_left hmul Cwalk

private theorem hot_horizon_product_bound {A0 Cbound Cdelta Hq H0q : ℝ}
    (hA0 : 0 ≤ A0) (hbound : Hq ≤ Cdelta*H0q)
    (hcoeff : A0 ≤ Cbound) (hCdelta : 0 ≤ Cdelta) (hH0q : 0 ≤ H0q) :
    A0*Hq ≤ Cbound*Cdelta*H0q := by
  calc
    A0*Hq ≤ A0*(Cdelta*H0q) := mul_le_mul_of_nonneg_left hbound hA0
    _ = (A0*Cdelta)*H0q := by ring
    _ ≤ (Cbound*Cdelta)*H0q := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcoeff hCdelta) hH0q
    _ = Cbound*Cdelta*H0q := by ring

private theorem hot_walk_level_lower {L k : ℕ} {mu nu alpha Hj H N0 : ℝ}
    (hmuPos : 0 < mu) (hmuOne : mu ≤ 1) (hmuNu : mu ≤ nu)
    (hnuPos : 0 < nu) (hHj : 0 ≤ Hj)
    (halpha : alpha = mu/nu) (halphaLower : mu ≤ alpha)
    (hHle : H ≤ mu*Hj) (hHdef : H = mu^(L+1)*Hj)
    (hN0def : N0 = alpha*Hj) (hk : k ≤ L) :
    H ≤ nu^k*N0 := by
  by_cases hk0 : k=0
  · subst k
    calc
      H ≤ mu*Hj := hHle
      _ ≤ alpha*Hj := mul_le_mul_of_nonneg_right halphaLower hHj
      _ = nu^0*N0 := by rw [hN0def]; simp
  · have hkpos : 1 ≤ k := by omega
    have hnuPow : mu^(k-1) ≤ nu^(k-1) :=
      pow_le_pow_left₀ hmuPos.le hmuNu (k-1)
    have hnuSplit : nu^k*N0 = mu*nu^(k-1)*Hj := by
      rw [hN0def,halpha]
      have hpow : nu^k = nu^(k-1)*nu := by
        calc
          nu^k = nu^(k-1+1) := by congr 1; omega
          _ = nu^(k-1)*nu := by rw [pow_succ]
      rw [hpow]
      field_simp [ne_of_gt hnuPos]
    have hmuPow : mu^(L+1) ≤ mu^k :=
      pow_le_pow_of_le_one hmuPos.le hmuOne (m := k) (n := L+1) (by omega)
    have hmuSplit : mu^k = mu*mu^(k-1) := by
      calc
        mu^k = mu^(k-1+1) := by congr 1; omega
        _ = mu^(k-1)*mu := by rw [pow_succ]
        _ = mu*mu^(k-1) := by ring
    calc
      H = mu^(L+1)*Hj := hHdef
      _ ≤ mu^k*Hj := mul_le_mul_of_nonneg_right hmuPow hHj
      _ = mu*mu^(k-1)*Hj := by rw [hmuSplit]
      _ ≤ mu*nu^(k-1)*Hj :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hnuPow hmuPos.le) hHj
      _ = nu^k*N0 := hnuSplit.symm

private theorem hot_mu_walk_level_lower {L k : ℕ} {mu Hj H : ℝ}
    (hmuPos : 0 < mu) (hmuOne : mu ≤ 1) (hHj : 0 ≤ Hj)
    (hHdef : H = mu^(L+1)*Hj) (hk : k ≤ L) :
    H ≤ mu^k*Hj := by
  have hpow : mu^(L+1) ≤ mu^k :=
    pow_le_pow_of_le_one hmuPos.le hmuOne (m := k) (n := L+1) (by omega)
  calc
    H = mu^(L+1)*Hj := hHdef
    _ ≤ mu^k*Hj := mul_le_mul_of_nonneg_right hpow hHj

private theorem hot_walk_dyadic_term_bound {k : ℕ}
    {Tstep Tstar alpha nu mu Hj N0 rad pval : ℝ}
    (hp : 2 < pval) (hTstep : 0 < Tstep) (hTstepLe : Tstep ≤ Tstar)
    (hTalpha : Tstep*alpha^(2-pval) ≤ Tstar)
    (hnuPos : 0 < nu) (hmuPos : 0 < mu) (hmuNu : mu ≤ nu)
    (halpha : alpha = mu/nu) (halphaPos : 0 < alpha) (hN0 : N0 = alpha*Hj)
    (hHj : 0 < Hj)
    (hrad : 0 ≤ rad) :
    Tstep*(nu^k*N0)^(2-pval)*rad^pval ≤
      Tstar*(mu^k*Hj)^(2-pval)*rad^pval := by
  have hN0Pos : 0 < N0 := by rw [hN0]; exact mul_pos halphaPos hHj
  have hTstarPos : 0 < Tstar := lt_of_lt_of_le hTstep hTstepLe
  have hradPowNonneg : 0 ≤ rad^pval := Real.rpow_nonneg hrad _
  by_cases hk0 : k=0
  · subst k
    have hN0pow : N0^(2-pval) = alpha^(2-pval)*Hj^(2-pval) := by
      rw [hN0, Real.mul_rpow halphaPos.le hHj.le]
    have hcoef : Tstep*N0^(2-pval) ≤ Tstar*Hj^(2-pval) := by
      calc
        Tstep*N0^(2-pval) = (Tstep*alpha^(2-pval))*Hj^(2-pval) := by
          rw [hN0pow]
          ring
        _ ≤ Tstar*Hj^(2-pval) :=
          mul_le_mul_of_nonneg_right hTalpha (Real.rpow_nonneg hHj.le _)
    calc
      Tstep*(nu^0*N0)^(2-pval)*rad^pval ≤
          (Tstar*Hj^(2-pval))*rad^pval := by
        simpa only [pow_zero,one_mul] using
          mul_le_mul_of_nonneg_right hcoef hradPowNonneg
      _ = Tstar*(mu^0*Hj)^(2-pval)*rad^pval := by simp
  · have hkpos : 1 ≤ k := by omega
    have hpow : mu^(k-1) ≤ nu^(k-1) :=
      pow_le_pow_left₀ hmuPos.le hmuNu (k-1)
    have hsplit : mu^k = mu*mu^(k-1) := by
      calc
        mu^k = mu^(k-1+1) := by congr 1; omega
        _ = mu^(k-1)*mu := by rw [pow_succ]
        _ = mu*mu^(k-1) := by ring
    have hnuSplit : nu^k*N0 = mu*nu^(k-1)*Hj := by
      rw [hN0,halpha]
      have hpow : nu^k = nu^(k-1)*nu := by
        calc
          nu^k = nu^(k-1+1) := by congr 1; omega
          _ = nu^(k-1)*nu := by rw [pow_succ]
      rw [hpow]
      field_simp [ne_of_gt hnuPos]
    have hlevel : mu^k*Hj ≤ nu^k*N0 := by
      calc
        mu^k*Hj = mu*mu^(k-1)*Hj := by rw [hsplit]
        _ ≤ mu*nu^(k-1)*Hj := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow hmuPos.le) hHj.le
        _ = nu^k*N0 := hnuSplit.symm
    have hq : 2-pval ≤ 0 := sub_nonpos.mpr hp.le
    have hpowReverse : (nu^k*N0)^(2-pval) ≤ (mu^k*Hj)^(2-pval) :=
      Real.rpow_le_rpow_of_nonpos (mul_pos (pow_pos hmuPos _) hHj) hlevel hq
    have hprod : Tstep*(nu^k*N0)^(2-pval) ≤
        Tstar*(mu^k*Hj)^(2-pval) := by
      calc
        Tstep*(nu^k*N0)^(2-pval) ≤ Tstar*(nu^k*N0)^(2-pval) :=
          mul_le_mul_of_nonneg_right hTstepLe
            (Real.rpow_nonneg (mul_nonneg (pow_nonneg hnuPos.le _) hN0Pos.le) _)
        _ ≤ Tstar*(mu^k*Hj)^(2-pval) :=
          mul_le_mul_of_nonneg_left hpowReverse hTstarPos.le
    exact mul_le_mul_of_nonneg_right hprod hradPowNonneg

private theorem hot_walk_total_cost_bound {L : ℕ}
    {mu Hj H Tstar radPow Cwalk pval : ℝ}
    (hTstar : 0 < Tstar) (hmuPos : 0 < mu) (hmuOne : mu ≤ 1)
    (hHj : 0 < Hj) (hH : 0 < H) (hHdef : H = mu^(L+1)*Hj)
    (hq : 2-pval ≤ 0) (hradNonneg : 0 ≤ radPow) (hrad : radPow ≤ 1)
    (hCwalk : Cwalk = (L+1:ℝ)*Tstar) :
    Tstar*radPow*∑ k ∈ Finset.range (L+1), (mu^k*Hj)^(2-pval) ≤
      Cwalk*H^(2-pval) := by
  have hlevel : ∀ k : ℕ, k ≤ L → H ≤ mu^k*Hj := by
    intro k hk
    exact hot_mu_walk_level_lower hmuPos hmuOne hHj.le hHdef hk
  have hterm (k : ℕ) (hk : k ∈ Finset.range (L+1)) :
      Tstar*radPow*(mu^k*Hj)^(2-pval) ≤ Tstar*H^(2-pval) := by
    have hkL : k ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hpow := Real.rpow_le_rpow_of_nonpos hH (hlevel k hkL) hq
    have hfirst : Tstar*radPow*(mu^k*Hj)^(2-pval) ≤
        Tstar*radPow*H^(2-pval) :=
      mul_le_mul_of_nonneg_left hpow (mul_nonneg hTstar.le hradNonneg)
    have hsecond : Tstar*radPow*H^(2-pval) ≤ Tstar*H^(2-pval) := by
      calc
        Tstar*radPow*H^(2-pval) ≤ Tstar*1*H^(2-pval) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hrad hTstar.le)
            (Real.rpow_nonneg hH.le _)
        _ = Tstar*H^(2-pval) := by ring
    exact hfirst.trans hsecond
  calc
    Tstar*radPow*∑ k ∈ Finset.range (L+1), (mu^k*Hj)^(2-pval) ≤
        ∑ k ∈ Finset.range (L+1), Tstar*H^(2-pval) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun k hk => hterm k hk)
    _ = ((L+1:ℕ):ℝ)*(Tstar*H^(2-pval)) := by simp
    _ = Cwalk*H^(2-pval) := by
      rw [hCwalk, Nat.cast_add, Nat.cast_one]
      ring

private theorem hot_walk_iterate {n L : ℕ} (p : PParabolic.Exponent)
    (s S Tstep ν μo H N0 t0 : ℝ) (u : PParabolic.Space n × ℝ → ℝ)
    (z : Fin (L+1) → PParabolic.Space n)
    (hTstep : 0 < Tstep) (hν : 0 < ν)
    (hH : ∀ i : ℕ, i ≤ L → H < μo*(ν^i*N0))
    (hN0 : 0 < N0) (hs : s ≤ t0)
    (hneighbor : ∀ i : Fin L,
      PParabolic.Regularity.LocalEnergy.Hot.spatialBall (z i.succ) (1/8:ℝ) ⊆ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (z i.castSucc) (1/4:ℝ))
    (hball8 : ∀ i, PParabolic.Regularity.LocalEnergy.Hot.spatialBall (z i) (1/2:ℝ) ⊆ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0:PParabolic.Space n) 8)
    (hseed0 : ENNReal.ofReal (1/2:ℝ) * volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (z 0) (1/8:ℝ)) ≤
      volume {x | x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (z 0) (1/8:ℝ) ∧ N0 < u (x,t0)})
    (hseedStep : ∀ (y : PParabolic.Space n) (N t : ℝ),
      0 < N → t ∈ Ico s S → PParabolic.Regularity.LocalEnergy.Hot.spatialBall y (1/2:ℝ) ⊆ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0:PParabolic.Space n) 8 →
      t+Tstep*N^(2-p.val)*(1/8:ℝ)^p.val ≤ S →
      ENNReal.ofReal (1/2:ℝ)*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y (1/8:ℝ)) ≤
        volume {x | x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall y (1/8:ℝ) ∧ N < u (x,t)} →
      ∃ a b τ : ℝ,
        t < a ∧ a < b ∧ b ≤ t+Tstep*N^(2-p.val)*(1/8:ℝ)^p.val ∧
        (∀ᵐ w ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y (1/4:ℝ) ×ˢ Ioo a b), μo*N ≤ u w) ∧
        τ ∈ Ioo a b ∧ PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u τ ∧
        ∀ᵐ x ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y (1/4:ℝ)), ν*N < u (x,τ))
    (hbudget : ∀ k : ℕ, k ≤ L →
      t0 + ∑ j ∈ Finset.range (k+1),
        Tstep*(ν^j*N0)^(2-p.val)*(1/8:ℝ)^p.val ≤ S) :
    ∃ a b τ : Fin (L+1) → ℝ,
      (∀ i, s < a i ∧ a i < b i ∧
        b i ≤ t0+Tstep*(1/8:ℝ)^p.val *
          ∑ j ∈ Finset.range (i.val+1), (ν^j*N0)^(2-p.val)) ∧
      (∀ i, τ i ∈ Ioo (a i) (b i) ∧ PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u (τ i) ∧
        ∀ᵐ x ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (z i) (1/4:ℝ)),
          ν^(i.val+1)*N0 < u (x,τ i)) ∧
      (∀ i, ∀ᵐ w ∂volume.restrict
        (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (z i) (1/4:ℝ) ×ˢ Ioo (a i) (b i)), H < u w) := by
  let D : ℕ → ℝ := fun k => Tstep*(ν^k*N0)^(2-p.val)*(1/8:ℝ)^p.val
  have hDpos (k : ℕ) : 0 < D k := by
    dsimp [D]
    positivity
  have hP : ∀ k : ℕ, (hkle : k ≤ L) →
      ∃ a b τ : ℕ → ℝ,
        ∀ i, (hi : i ≤ k) →
          (s < a i ∧ a i < b i ∧ b i ≤ t0+∑ j ∈ Finset.range (i+1), D j) ∧
          (τ i ∈ Ioo (a i) (b i) ∧ PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u (τ i) ∧
            ∀ᵐ x ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (z ⟨i, by omega⟩) (1/4:ℝ)),
              ν^(i+1)*N0 < u (x,τ i)) ∧
          (∀ᵐ w ∂volume.restrict
            (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (z ⟨i, by omega⟩) (1/4:ℝ) ×ˢ Ioo (a i) (b i)),
              H < u w) := by
    intro k
    induction k with
    | zero =>
        intro hkL
        have hbudget0 := hbudget 0 (Nat.zero_le L)
        have hsource0 : t0+D 0 ≤ S := by
          simpa [D] using hbudget0
        have ht0 : t0 ∈ Ico s S := by
          refine ⟨hs, ?_⟩
          have : 0 < D 0 := hDpos 0
          linarith
        obtain ⟨a0,b0,tau0,ht0a,ha0b,hb0,ho0,htau0,hLeb0,hslice0⟩ :=
          hseedStep (z 0) N0 t0 hN0 ht0 (hball8 0) (by simpa [D] using hsource0) hseed0
        let a : ℕ → ℝ := fun i => if i = 0 then a0 else 0
        let b : ℕ → ℝ := fun i => if i = 0 then b0 else 0
        let tau : ℕ → ℝ := fun i => if i = 0 then tau0 else 0
        refine ⟨a,b,tau,?_⟩
        intro i hi
        have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
        subst i
        have hlevel := hH 0 (Nat.zero_le L)
        refine ⟨?_, ?_, ?_⟩
        · simp only [a, b, if_pos rfl]
          refine ⟨hs.trans_lt ht0a, ha0b, ?_⟩
          simpa [D] using hb0
        · simp only [tau, a, b, if_pos rfl]
          refine ⟨htau0, hLeb0, ?_⟩
          simpa using hslice0
        · simp only [a, b, if_pos rfl]
          filter_upwards [ho0] with w hw
          have hlevel' : H < μo*N0 := by simpa using hlevel
          exact hlevel'.trans_le hw
    | succ k ih =>
        intro hkL
        have hkLt : k < L := by omega
        obtain ⟨a,b,tau,hdata⟩ := ih (by omega)
        let i : Fin L := ⟨k,hkLt⟩
        let ip : Fin (L+1) := i.castSucc
        let inext : Fin (L+1) := i.succ
        have hip : ip = ⟨k, by omega⟩ := by
          apply Fin.ext
          rfl
        have hinext : inext = ⟨k+1, by omega⟩ := by
          apply Fin.ext
          rfl
        let Nprev := ν^k*N0
        let Nnext := ν^(k+1)*N0
        have hprev := hdata k (Nat.le_refl k)
        rcases hprev with ⟨⟨hask,hakb,hbk⟩,⟨htauk,hLebk,hslicek⟩,horderk⟩
        have htaukBound : tau k ≤ t0+∑ j ∈ Finset.range (k+1), D j :=
          (le_of_lt htauk.2).trans hbk
        have hsum : (∑ j ∈ Finset.range (k+2), D j) =
            (∑ j ∈ Finset.range (k+1), D j)+D (k+1) := by
          simpa [Nat.succ_eq_add_one] using (Finset.sum_range_succ (fun j => D j) (k+1))
        have hsourceNext : tau k + D (k+1) ≤ S := by
          calc
            tau k + D (k+1) ≤ t0+(∑ j ∈ Finset.range (k+1),D j)+D (k+1) :=
              add_le_add_left htaukBound _
            _ = t0+(∑ j ∈ Finset.range (k+1),D j+D (k+1)) := by ring
            _ = t0+∑ j ∈ Finset.range (k+2),D j := by rw [← hsum]
            _ ≤ S := hbudget (k+1) (by omega)
        have htimeNext : tau k ∈ Ico s S := by
          refine ⟨(hask.trans htauk.1).le, ?_⟩
          exact (lt_of_lt_of_le htauk.2 hbk).trans_le (hbudget k (by omega))
        have hsliceNext : ∀ᵐ x ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (z ip) (1/4:ℝ)),
            Nnext < u (x,tau k) := by
          have h := hslicek
          simpa [Nnext, ip, i, hip] using h
        have hsliceSmall : ∀ᵐ x ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (z inext) (1/8:ℝ)),
            Nnext < u (x,tau k) :=
          ae_mono (Measure.restrict_mono (hneighbor i) le_rfl) hsliceNext
        have hseedNext := PParabolic.Regularity.Internal.LocalEnergy.Hot.hot_full_seed_measure (z inext) (1/8:ℝ) Nnext (tau k) u hsliceSmall
        have hNnext : 0 < Nnext := by
          dsimp [Nnext]
          positivity
        obtain ⟨an,bn,tn,hqna,hanb,hbn,hon,htn,hLbn,hslicen⟩ :=
          hseedStep (z inext) Nnext (tau k) hNnext htimeNext (hball8 inext)
            (by simpa [D, Nnext, pow_succ, mul_assoc] using hsourceNext) hseedNext
        have hboundNew : bn ≤ t0+∑ j ∈ Finset.range (k+2), D j := by
          calc
            bn ≤ tau k+D (k+1) := by simpa [D,Nnext] using hbn
            _ ≤ t0+(∑ j ∈ Finset.range (k+1),D j)+D (k+1) :=
              add_le_add_left htaukBound _
            _ = t0+(∑ j ∈ Finset.range (k+1),D j+D (k+1)) := by ring
            _ = t0+∑ j ∈ Finset.range (k+2),D j := by rw [← hsum]
        have hlevelNew := hH (k+1) (by omega)
        let a' : ℕ → ℝ := fun j => if j = k+1 then an else a j
        let b' : ℕ → ℝ := fun j => if j = k+1 then bn else b j
        let tau' : ℕ → ℝ := fun j => if j = k+1 then tn else tau j
        refine ⟨a',b',tau',?_⟩
        intro j hj
        by_cases hjeq : j = k+1
        · subst j
          simp only [a', b', tau', if_pos rfl]
          refine ⟨⟨(hask.trans htauk.1).trans hqna, hanb, ?_⟩,
            ⟨htn,hLbn,?_⟩, ?_⟩
          · simpa [D] using hboundNew
          · rw [← hinext]
            simpa [Nnext, pow_succ, mul_assoc, mul_comm, mul_left_comm] using hslicen
          · rw [← hinext]
            filter_upwards [hon] with w hw
            have hlevel' : H < μo*Nnext := by simpa [Nnext] using hlevelNew
            exact hlevel'.trans_le hw
        · have hjk : j ≤ k := by omega
          have hold := hdata j hjk
          simp only [a', b', tau', if_neg hjeq]
          exact hold
  obtain ⟨a,b,tau,hdata⟩ := hP L (Nat.le_refl L)
  let aF : Fin (L+1) → ℝ := fun i => a i.val
  let bF : Fin (L+1) → ℝ := fun i => b i.val
  let tauF : Fin (L+1) → ℝ := fun i => tau i.val
  refine ⟨aF,bF,tauF,?_,?_,?_⟩
  · intro i
    have hiL : i.val ≤ L := by omega
    have h := hdata i.val hiL
    rcases h with ⟨htime,hrest⟩
    rcases htime with ⟨hsa,hab,hb⟩
    refine ⟨hsa,hab,?_⟩
    simpa [aF,bF,D, Finset.mul_sum, mul_assoc, mul_comm, mul_left_comm] using hb
  · intro i
    have hiL : i.val ≤ L := by omega
    have h := hdata i.val hiL
    rcases h with ⟨_, htime, _⟩
    simpa [tauF,aF,bF] using htime
  · intro i
    have hiL : i.val ≤ L := by omega
    have h := hdata i.val hiL
    rcases h with ⟨_, _, horder⟩
    simpa [aF,bF] using horder

private theorem hot_dyadic_scaling {μ θ r : ℝ} (j : ℕ)
    (hμ : 0 < μ) (hθ : θ = -Real.log μ / Real.log 2) (hr : 0 < r) :
    μ^j = (2:ℝ)^(-(j:ℝ)*θ) ∧
      μ^j = r^θ*((2:ℝ)^j*r)^(-θ) := by
  have hbase : (2:ℝ)^(-θ) = μ := by
    apply (Real.mul_log_eq_log_iff (by norm_num) hμ).mp
    rw [hθ]
    have hlog2 : Real.log (2:ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
    field_simp [hlog2]
  have hnat : μ^j = (2:ℝ)^(-(j:ℝ)*θ) := by
    calc
      μ^j = ((2:ℝ)^(-θ))^j := by rw [hbase]
      _ = (2:ℝ)^((-θ)*(j:ℝ)) := by
        rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2) (-θ) j]
      _ = (2:ℝ)^(-(j:ℝ)*θ) := by congr 1; ring
  have hR : μ^j = r^θ*((2:ℝ)^j*r)^(-θ) := by
    rw [Real.mul_rpow (by positivity : 0 ≤ (2:ℝ)^j) hr.le]
    have hrcancel : r^θ*r^(-θ) = 1 := by
      rw [← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero]
    calc
      μ^j = (2:ℝ)^(-(j:ℝ)*θ) := hnat
      _ = ((2:ℝ)^j)^(-θ) := by
        rw [← Real.rpow_natCast (2:ℝ) j,
          ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2) (j:ℝ) (-θ)]
        congr 1
        ring
      _ = r^θ*(((2:ℝ)^j)^(-θ)*r^(-θ)) := by
        calc
          ((2:ℝ)^j)^(-θ) = ((2:ℝ)^j)^(-θ)*(r^θ*r^(-θ)) := by simp [hrcancel]
          _ = r^θ*(((2:ℝ)^j)^(-θ)*r^(-θ)) := by ring
  exact ⟨hnat,hR⟩

private theorem hot_walk_energy_term_succ {pval mu0 mustar N r : ℝ}
    (_hp : 2 < pval) (hmu0 : 0 < mu0) (hmustar : 0 < mustar)
    (hN : 0 < N) (hr : 0 < r)
    (i : ℕ) (hi : 1 ≤ i) :
    (mu0*mustar^i*N)^(2-pval) * ((2:ℝ)^(i+1)*r)^pval =
      ((2:ℝ)^pval * mustar^(2-pval)) *
        ((mu0*mustar^(i-1)*N)^(2-pval) * ((2:ℝ)^i*r)^pval) := by
  have hheight : mu0*mustar^i*N = mustar*(mu0*mustar^(i-1)*N) := by
    have hpw : mustar^i = mustar^(i-1)*mustar := by
      calc
        mustar^i = mustar^(i-1+1) := by congr 1; omega
        _ = mustar^(i-1)*mustar := by rw [pow_succ]
    rw [hpw]
    ring
  have hradius : (2:ℝ)^(i+1)*r = 2*((2:ℝ)^i*r) := by
    rw [pow_succ]
    ring
  rw [hheight, hradius, Real.mul_rpow (le_of_lt hmustar)
      (by positivity : 0 ≤ mu0*mustar^(i-1)*N),
    Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ))
      (by positivity : 0 ≤ (2:ℝ)^i*r)]
  ring

private theorem hot_sum_Icc_geometric_bound {f : ℕ → ℝ} {lam : ℝ}
    (hlam : 1 < lam) (hf : ∀ i, 0 ≤ f i)
    (hrec : ∀ i, 1 ≤ i → f (i+1) = lam*f i) (j : ℕ) :
    (∑ i ∈ Finset.Icc 1 j, f i) ≤ f j*(lam/(lam-1)) := by
  induction j with
  | zero =>
      simp
      exact mul_nonneg (hf 0) (div_nonneg (by linarith [hlam])
        (le_of_lt (sub_pos.mpr hlam)))
  | succ j ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      by_cases hj : j = 0
      · subst j
        simp
        have hfactor : 1 ≤ lam/(lam-1) := by
          apply (le_div_iff₀ (sub_pos.mpr hlam)).2
          calc
            1*(lam-1) = lam-1 := by ring
            _ ≤ lam := sub_le_self lam (by norm_num)
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hfactor (hf 1)
      · have hjpos : 1 ≤ j := by omega
        calc
          (∑ i ∈ Finset.Icc 1 j, f i) + f (j+1) ≤
              f j*(lam/(lam-1))+f (j+1) := add_le_add ih le_rfl
          _ = f (j+1)*(lam/(lam-1)) := by
            rw [hrec j hjpos]
            field_simp [ne_of_gt (sub_pos.mpr hlam)]
            ring

/-- Select the initial time slice from a dyadic plateau and transfer its
height and geometry to the finite-walk scale. -/
private theorem hot_stage_selection {n : ℕ}
    (y : PParabolic.Space n) (r N mudelta mustar mudy theta alpha : ℝ) (j : ℕ)
    (aD bD : ℝ)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hylen : PParabolic.spatialLength y < 3) (hr : 0 < r) (hr16 : r ≤ 1/16)
    (hN : 0 < N) (hmudelta : 0 < mudelta) (hmustar : 0 < mustar)
    (hmuD : mustar ≤ mudy) (hthetaPos : 0 < theta)
    (halphaLt : alpha < 1)
    (hjlo : (1/16:ℝ) ≤ (2:ℝ)^j*r) (hjhi : (2:ℝ)^j*r < 1/8)
    (hmuR : mustar^j = r^theta*((2:ℝ)^j*r)^(-theta))
    (habD : aD < bD)
    (horderD : ∀ᵐ z ∂volume.restrict
        (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y (2*((2:ℝ)^j*r)) ×ˢ Ioo aD bD),
        mudelta*mudy^j*N < u z) :
    ∃ t0 : ℝ,
      t0 ∈ Ioo aD bD ∧
      (∀ᵐ z ∂volume.restrict
        (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y (2*((2:ℝ)^j*r)) ×ˢ Ioo aD bD),
        mudelta*mustar^j*N < u z) ∧
      (∀ᵐ x ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y (1/8:ℝ)),
        alpha*(mudelta*mustar^j*N) < u (x,t0)) ∧
      mudelta*N*r^theta ≤ mudelta*mustar^j*N ∧
      (∀ i : ℕ, i ≤ j →
        PParabolic.Regularity.LocalEnergy.Hot.spatialBall y (4*((2:ℝ)^i*r)) ⊆ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 (7/2)) := by
  let R : ℝ := (2:ℝ)^j*r
  let Hj : ℝ := mudelta*mustar^j*N
  let N0 : ℝ := alpha*Hj
  let Hstage : ℝ := mudelta*mudy^j*N
  have hRlo : (1/16:ℝ) ≤ R := by simpa [R] using hjlo
  have hRhi : R < 1/8 := by simpa [R] using hjhi
  have hRpos : 0 < R := lt_of_lt_of_le (by norm_num) hRlo
  have hHjPos : 0 < Hj := by dsimp [Hj]; positivity
  have hmuPowLe : mustar^j ≤ mudy^j :=
    pow_le_pow_left₀ hmustar.le hmuD j
  have hHjLeStage : Hj ≤ Hstage := by
    dsimp [Hj,Hstage]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmuPowLe hmudelta.le) hN.le
  have hplateauOrder : ∀ᵐ z ∂volume.restrict
      (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y (2*R) ×ˢ Ioo aD bD), Hj < u z := by
    filter_upwards [horderD] with z hz
    exact lt_of_le_of_lt hHjLeStage hz
  obtain ⟨t0,ht0,hseedSliceD⟩ := hot_select_strict_slice habD u horderD
  have hballSeed : PParabolic.Regularity.LocalEnergy.Hot.spatialBall y (1/8:ℝ) ⊆ PParabolic.Regularity.LocalEnergy.Hot.spatialBall y (2*R) := by
    intro x hx
    change PParabolic.spatialLength (x-y)<1/8 at hx
    change PParabolic.spatialLength (x-y)<2*R
    have hrad : (1/8:ℝ) ≤ 2*R := by
      calc
        (1/8:ℝ) = 2*(1/16) := by norm_num
        _ ≤ 2*R := mul_le_mul_of_nonneg_left hRlo (by norm_num)
    exact lt_of_lt_of_le hx hrad
  have hseedSlice : ∀ᵐ x ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y (1/8:ℝ)),
      N0 < u (x,t0) := by
    have hle := ae_mono (Measure.restrict_mono hballSeed le_rfl) hseedSliceD
    have hN0stage : N0 < Hstage := by
      have hratio : alpha*Hj < Hj := by
        simpa only [one_mul] using mul_lt_mul_of_pos_right halphaLt hHjPos
      exact hratio.trans_le hHjLeStage
    filter_upwards [hle] with x hx
    exact hN0stage.trans hx
  have hRpow : 1 < R^(-theta) :=
    Real.one_lt_rpow_of_pos_of_lt_one_of_neg hRpos (by linarith [hRhi])
      (by linarith [hthetaPos])
  have hHjLower : mudelta*N*r^theta ≤ Hj := by
    have hbase : 0 < mudelta*N*r^theta := by positivity
    have hmul : mudelta*N*r^theta < (mudelta*N*r^theta)*R^(-theta) :=
      (by simpa only [mul_one] using mul_lt_mul_of_pos_left hRpow hbase)
    calc
      mudelta*N*r^theta ≤ (mudelta*N*r^theta)*R^(-theta) := hmul.le
      _ = mudelta*N*(r^theta*((2:ℝ)^j*r)^(-theta)) := by dsimp [R]; ring
      _ = mudelta*N*mustar^j := by rw [hmuR]
      _ = Hj := by dsimp [Hj]; ring
  have hstageBall : ∀ i : ℕ, i ≤ j →
      PParabolic.Regularity.LocalEnergy.Hot.spatialBall y (4*((2:ℝ)^i*r)) ⊆ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 (7/2) := by
    intro i hi x hx
    have hpow : (2:ℝ)^i ≤ (2:ℝ)^j :=
      pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi
    have hrad : 4*((2:ℝ)^i*r) ≤ 4*R := by
      dsimp [R]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hpow hr.le) (by norm_num)
    have hradlt : 4*R < (1/2:ℝ) := by
      calc
        4*R < 4*(1/8) := mul_lt_mul_of_pos_left hRhi (by norm_num)
        _ = (1/2:ℝ) := by norm_num
    have htri : PParabolic.spatialLength x ≤ PParabolic.spatialLength (x-y)+PParabolic.spatialLength y := by
      have h := PParabolic.Regularity.LocalEnergy.Singular.mass_spatialLength_add_le (x-y) y
      simpa only [sub_add_cancel] using h
    have hx' : PParabolic.spatialLength (x-y) < 1/2 :=
      lt_of_lt_of_le hx (le_trans hrad (le_of_lt hradlt))
    have hsum := add_lt_add hx' hylen
    have hsum' : PParabolic.spatialLength (x-y)+PParabolic.spatialLength y < 7/2 := by
      simpa only [show (1/2:ℝ)+3=7/2 by norm_num] using hsum
    change PParabolic.spatialLength (x-(0:PParabolic.Space n)) < 7/2
    simpa only [sub_zero] using lt_of_le_of_lt htri hsum'
  exact ⟨t0,ht0,hplateauOrder,hseedSlice,hHjLower,hstageBall⟩

private theorem hot_pack_walk_geometry {n L : ℕ} (p : PParabolic.Exponent)
    (Tstar muStar Cwalk : ℝ) (y : PParabolic.Space n) (s : ℝ)
    (u : PParabolic.Space n × ℝ → ℝ) (Hj H clock : ℝ)
    (z : Fin (L+1) → PParabolic.Space n) (a b : Fin (L+1) → ℝ)
    (hz0 : z ⟨0,Nat.zero_lt_succ L⟩ = y)
    (hzlen : ∀ i, PParabolic.spatialLength (z i) ≤ 4)
    (hzstep : ∀ i : Fin L,
      PParabolic.spatialLength (z i.succ-z i.castSucc) ≤ (1/8:ℝ))
    (hcover : PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0:PParabolic.Space n) 4 ⊆ ⋃ i, PParabolic.Regularity.LocalEnergy.Hot.spatialBall (z i) (1/8:ℝ))
    (hballhalf : ∀ i, PParabolic.Regularity.LocalEnergy.Hot.spatialBall (z i) (1/2:ℝ) ⊆ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0:PParabolic.Space n) (9/2:ℝ))
    (hneighbor : ∀ i : Fin L,
      PParabolic.Regularity.LocalEnergy.Hot.spatialBall (z i.succ) (1/8:ℝ) ⊆ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (z i.castSucc) (1/4:ℝ))
    (htime : ∀ i, s<a i ∧ a i<b i ∧
      b i ≤ s+clock+Tstar*(1/8:ℝ)^p.val*
        ∑ k ∈ Finset.range (L+1), (muStar^k*Hj)^(2-p.val))
    (horder : ∀ i, ∀ᵐ w ∂volume.restrict
      (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (z i) (1/4:ℝ) ×ˢ Ioo (a i) (b i)), H < u w)
    (hcost : Tstar*(1/8:ℝ)^p.val*
      (∑ k ∈ Finset.range (L+1), (muStar^k*Hj)^(2-p.val)) ≤
        Cwalk*H^(2-p.val)) :
    z ⟨0,Nat.zero_lt_succ L⟩ = y ∧
      (∀ i, PParabolic.spatialLength (z i) ≤ 4) ∧
      (∀ i : Fin L, PParabolic.spatialLength (z i.succ-z i.castSucc) ≤ (1/8:ℝ)) ∧
      PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0:PParabolic.Space n) 4 ⊆ ⋃ i, PParabolic.Regularity.LocalEnergy.Hot.spatialBall (z i) (1/8:ℝ) ∧
      (∀ i, PParabolic.Regularity.LocalEnergy.Hot.spatialBall (z i) (1/2:ℝ) ⊆ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0:PParabolic.Space n) (9/2:ℝ)) ∧
      (∀ i : Fin L,
        PParabolic.Regularity.LocalEnergy.Hot.spatialBall (z i.succ) (1/8:ℝ) ⊆ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (z i.castSucc) (1/4:ℝ)) ∧
      (∀ i, s<a i ∧ a i<b i ∧
        b i ≤ s+clock+Tstar*(1/8:ℝ)^p.val*
          ∑ k ∈ Finset.range (L+1), (muStar^k*Hj)^(2-p.val)) ∧
      (∀ i, ∀ᵐ w ∂volume.restrict
        (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (z i) (1/4:ℝ) ×ˢ Ioo (a i) (b i)), H < u w) ∧
      Tstar*(1/8:ℝ)^p.val*
        (∑ k ∈ Finset.range (L+1), (muStar^k*Hj)^(2-p.val)) ≤ Cwalk*H^(2-p.val) := by
  exact ⟨hz0,hzlen,hzstep,hcover,hballhalf,hneighbor,htime,horder,hcost⟩

private theorem hot_tau_before_end (p s A H Aδ H0 τ : ℝ)
    (hτ : τ ∈ PParabolic.Regularity.Internal.LocalEnergy.Hot.hotActualWindow p s A H)
    (hEnd : s+(A+2)*H^(2-p) ≤ s+Aδ*H0^(2-p)) :
    τ<s+Aδ*H0^(2-p) := lt_of_lt_of_le hτ.2 hEnd

private theorem hot_pack_walk_sync {n L : ℕ} (p : PParabolic.Exponent)
    (kappa theta cδ Cδ Aδ eta A : ℝ)
    (r N H0 s H : ℝ) (u : PParabolic.Space n × ℝ → ℝ)
    (z : Fin (L+1) → PParabolic.Space n) (a b : Fin (L+1) → ℝ) (τ : ℝ)
    (hsync : ∀ i, ∃ t ∈ Ioo (a i) (b i),
      t ≤ s+A*H^(2-p.val) ∧
      PParabolic.Regularity.Internal.LocalEnergy.Hot.hotActualWindow p.val s A H ⊆
        Ioo t (t+kappa*(eta*H)^(2-p.val)*(1/4:ℝ)^p.val) ∧
      ∀ᵐ w ∂volume.restrict
        (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (z i) (1/8:ℝ) ×ˢ PParabolic.Regularity.Internal.LocalEnergy.Hot.hotActualWindow p.val s A H), eta*H ≤ u w)
    (hglobal : ∀ᵐ w ∂volume.restrict
      (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0:PParabolic.Space n) 4 ×ˢ PParabolic.Regularity.Internal.LocalEnergy.Hot.hotActualWindow p.val s A H), eta*H ≤ u w)
    (hNr : cδ*N*r^theta ≤ eta*H) (hH0 : cδ*H0 ≤ eta*H)
    (hHpow : H^(2-p.val) ≤ Cδ*H0^(2-p.val))
    (hEnd : s+(A+2)*H^(2-p.val) ≤ s+Aδ*H0^(2-p.val))
    (hτwindow : τ ∈ PParabolic.Regularity.Internal.LocalEnergy.Hot.hotActualWindow p.val s A H)
    (hτLeb : PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u τ) (hsτ : s<τ) (hτS : τ<s+Aδ*H0^(2-p.val))
    (hτslice : ∀ᵐ x ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0:PParabolic.Space n) 4),
      cδ*N*r^theta ≤ u (x,τ) ∧ cδ*H0 ≤ u (x,τ)) :
    (∀ i, ∃ t ∈ Ioo (a i) (b i), t ≤ s+A*H^(2-p.val) ∧
      PParabolic.Regularity.Internal.LocalEnergy.Hot.hotActualWindow p.val s A H ⊆
        Ioo t (t+kappa*(eta*H)^(2-p.val)*(1/4:ℝ)^p.val) ∧
      ∀ᵐ w ∂volume.restrict
        (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (z i) (1/8:ℝ) ×ˢ PParabolic.Regularity.Internal.LocalEnergy.Hot.hotActualWindow p.val s A H), eta*H ≤ u w) ∧
    (∀ᵐ w ∂volume.restrict
      (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0:PParabolic.Space n) 4 ×ˢ PParabolic.Regularity.Internal.LocalEnergy.Hot.hotActualWindow p.val s A H), eta*H ≤ u w) ∧
    cδ*N*r^theta ≤ eta*H ∧ cδ*H0 ≤ eta*H ∧ H^(2-p.val) ≤ Cδ*H0^(2-p.val) ∧
    s+(A+2)*H^(2-p.val) ≤ s+Aδ*H0^(2-p.val) ∧
    ∃ τ' ∈ PParabolic.Regularity.Internal.LocalEnergy.Hot.hotActualWindow p.val s A H, PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u τ' ∧ s<τ' ∧
      τ'<s+Aδ*H0^(2-p.val) ∧
      ∀ᵐ x ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0:PParabolic.Space n) 4),
        cδ*N*r^theta ≤ u (x,τ') ∧ cδ*H0 ≤ u (x,τ') := by
  exact ⟨hsync,hglobal,hNr,hH0,hHpow,hEnd,⟨τ,hτwindow,hτLeb,hsτ,hτS,hτslice⟩⟩


private theorem hot_post_walk_sync {n L : ℕ} (p : PParabolic.Exponent) (hp : 2 < p.val)
    (Tstep Tstar alpha muO nu muStar kappa Cwalk theta Cclock A0 Ksync eta A cδ Cδ Aδ
      Hj H clock N0 : ℝ) (r N H0 s t0 : ℝ)
    (u : PParabolic.Space n × ℝ → ℝ)
    (z : Fin (L+1) → PParabolic.Space n) (a b tau : Fin (L+1) → ℝ)
    (hTstep : 0 < Tstep) (hTstepLe : Tstep ≤ Tstar)
    (hTstar : 0 < Tstar) (hTstarWalk : Tstep*alpha^(2-p.val) ≤ Tstar)
    (hCwalkDef : Cwalk = (L+1:ℝ)*Tstar)
    (hA0Def : A0 = Cclock+Cwalk)
    (halpha : alpha = muStar/nu) (halphaPos : 0 < alpha)
    (hN0def : N0 = alpha*Hj)
    (hnuPos : 0 < nu) (hmuO : 0 < muO) (hmuPos : 0 < muStar)
    (hmuLeNu : muStar ≤ nu) (hmuLeOne : muStar ≤ 1)
    (hHjPos : 0 < Hj) (hHpos : 0 < H)
    (hHdef : H = muStar^(L+1)*Hj)
    (hHlevel : ∀ i : ℕ, i ≤ L → H < muO*(nu^i*N0))
    (hcover : PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0:PParabolic.Space n) 4 ⊆ ⋃ i, PParabolic.Regularity.LocalEnergy.Hot.spatialBall (z i) (1/8))
    (hzlen : ∀ i, PParabolic.spatialLength (z i) ≤ 4)
    (hadata : ∀ i : Fin (L+1), s<a i ∧ a i<b i ∧
      b i ≤ t0+Tstep*(1/8:ℝ)^p.val *
        ∑ j ∈ Finset.range (i.val+1), (nu^j*N0)^(2-p.val))
    (hτdata : ∀ i : Fin (L+1),
      tau i ∈ Ioo (a i) (b i) ∧ PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u (tau i) ∧
        ∀ᵐ x ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (z i) (1/4:ℝ)),
          nu^(i.val+1)*N0 < u (x,tau i))
    (ht0Clock : t0 ≤ s+clock) (hclockHwalk : clock ≤ Cclock*H^(2-p.val))
    (hApos : 0 < A) (hADef : A=A0+Ksync/2)
    (hsyncWindow : A+2 ≤ Ksync)
    (hHpowBound : H^(2-p.val) ≤ Cδ*H0^(2-p.val))
    (hA0leA : A0 ≤ A)
    (hA0horizon : A0*H^(2-p.val) ≤ Aδ*H0^(2-p.val))
    (hA0syncHorizon : (A0+Ksync)*H^(2-p.val) ≤ Aδ*H0^(2-p.val))
    (hKsyncPos : 0 < Ksync) (hetaPos : 0 < eta) (hetaLeNu : eta ≤ nu)
    (hcδNr : cδ*N*r^theta ≤ eta*H) (hcδH0 : cδ*H0 ≤ eta*H)
    (hEnd : s+(A+2)*H^(2-p.val) ≤ s+Aδ*H0^(2-p.val))
    (hduration : Tstep*(eta*H/muO)^(2-p.val)*(1/4:ℝ)^p.val = Ksync*H^(2-p.val))
    (hdurationTarget : kappa*(eta*H)^(2-p.val)*(1/4:ℝ)^p.val = Ksync*H^(2-p.val))
    (hseedSync : ∀ (yy : PParabolic.Space n) (NN tt : ℝ),
      0 < NN → tt ∈ Ico s (s+Aδ*H0^(2-p.val)) →
      PParabolic.Regularity.LocalEnergy.Hot.spatialBall yy 1 ⊆ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0:PParabolic.Space n) 8 →
      tt+Tstep*NN^(2-p.val)*(1/4:ℝ)^p.val ≤ s+Aδ*H0^(2-p.val) →
      ENNReal.ofReal (1/2:ℝ)*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall yy (1/4:ℝ)) ≤
        volume {x | x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall yy (1/4:ℝ) ∧ NN < u (x,tt)} →
      ∃ a b : ℝ,
        a = tt+Tstep*NN^(2-p.val)*(1/4:ℝ)^p.val/2 ∧
        b = tt+Tstep*NN^(2-p.val)*(1/4:ℝ)^p.val ∧
        (∀ᵐ w ∂volume.restrict
          (PParabolic.Regularity.LocalEnergy.Hot.spatialBall yy (1/2:ℝ) ×ˢ Ioo a b), muO*NN ≤ u w))
    (hLebRaw : ∀ᵐ t ∂volume.restrict (Ioo s (s+Aδ*H0^(2-p.val))),
      PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u t) :
    (∀ i : Fin (L+1), s<a i ∧ a i<b i ∧
      b i ≤ s+clock+Tstar*(1/8:ℝ)^p.val *
        ∑ k ∈ Finset.range (L+1), (muStar^k*Hj)^(2-p.val)) ∧
    Tstar*(1/8:ℝ)^p.val *
      ∑ k ∈ Finset.range (L+1), (muStar^k*Hj)^(2-p.val) ≤ Cwalk*H^(2-p.val) ∧
    ((∀ i : Fin (L+1), ∃ t ∈ Ioo (a i) (b i),
        t ≤ s+A*H^(2-p.val) ∧
        PParabolic.Regularity.Internal.LocalEnergy.Hot.hotActualWindow p.val s A H ⊆
          Ioo t (t+kappa*(eta*H)^(2-p.val)*(1/4:ℝ)^p.val) ∧
        ∀ᵐ w ∂volume.restrict
          (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (z i) (1/8) ×ˢ PParabolic.Regularity.Internal.LocalEnergy.Hot.hotActualWindow p.val s A H), eta*H ≤ u w) ∧
      (∀ᵐ w ∂volume.restrict
        (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0:PParabolic.Space n) 4 ×ˢ PParabolic.Regularity.Internal.LocalEnergy.Hot.hotActualWindow p.val s A H), eta*H ≤ u w) ∧
      cδ*N*r^theta ≤ eta*H ∧ cδ*H0 ≤ eta*H ∧
      H^(2-p.val) ≤ Cδ*H0^(2-p.val) ∧
      s+(A+2)*H^(2-p.val) ≤ s+Aδ*H0^(2-p.val) ∧
      ∃ τ ∈ PParabolic.Regularity.Internal.LocalEnergy.Hot.hotActualWindow p.val s A H,
        PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u τ ∧ s<τ ∧ τ<s+Aδ*H0^(2-p.val) ∧
        ∀ᵐ x ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0:PParabolic.Space n) 4),
          cδ*N*r^theta ≤ u (x,τ) ∧ cδ*H0 ≤ u (x,τ)) := by
  let rad : ℝ := (1/8:ℝ)^p.val
  let q : ℝ := 2-p.val
  let NN : ℝ := eta*H/muO
  let wlo : ℝ := s+(A+1)*H^(2-p.val)
  let whi : ℝ := s+(A+2)*H^(2-p.val)
  have hHqPos : 0 < H^q := Real.rpow_pos_of_pos hHpos _
  have hmuNN : muO*NN = eta*H := by
    dsimp [NN]
    field_simp [ne_of_gt hmuO]
  have hN0pos : 0 < N0 := by
    rw [hN0def]
    exact mul_pos halphaPos hHjPos
  have hradP : (1/8:ℝ)^p.val ≤ 1 := by
    calc
      (1/8:ℝ)^p.val ≤ (1:ℝ)^p.val :=
        Real.rpow_le_rpow (by norm_num) (by norm_num) p.pos.le
      _ = 1 := by simp
  have hball1 : ∀ i, PParabolic.Regularity.LocalEnergy.Hot.spatialBall (z i) 1 ⊆ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0:PParabolic.Space n) 8 := by
    intro i x hx
    have hx' : PParabolic.spatialLength (x-z i)<1 := hx
    have htri : PParabolic.spatialLength x ≤ PParabolic.spatialLength (x-z i)+PParabolic.spatialLength (z i) := by
      have h := PParabolic.Regularity.LocalEnergy.Singular.mass_spatialLength_add_le (x-z i) (z i)
      simpa only [sub_add_cancel] using h
    have hzi : PParabolic.spatialLength (z i) ≤ 4 := hzlen i
    change PParabolic.spatialLength (x-(0:PParabolic.Space n))<8
    simpa only [sub_zero] using lt_of_le_of_lt htri (by linarith [hx',hzi])
  have hdyadicTerm (k : ℕ) :
      Tstep*(nu^k*N0)^q*rad ≤ Tstar*(muStar^k*Hj)^q*rad := by
    exact hot_walk_dyadic_term_bound hp hTstep hTstepLe hTstarWalk
      hnuPos hmuPos hmuLeNu halpha halphaPos hN0def hHjPos (by positivity)
  have hcostPrefix (i : Fin (L+1)) :
      Tstep*rad*∑ k ∈ Finset.range (i.val+1), (nu^k*N0)^q ≤
        Tstar*rad*∑ k ∈ Finset.range (L+1), (muStar^k*Hj)^q := by
    have hterms :
        (∑ k ∈ Finset.range (i.val+1), Tstep*(nu^k*N0)^q*rad) ≤
          ∑ k ∈ Finset.range (i.val+1), Tstar*(muStar^k*Hj)^q*rad := by
      apply Finset.sum_le_sum
      intro k hk
      exact hdyadicTerm k
    have hrange : Finset.range (i.val+1) ⊆ Finset.range (L+1) :=
      Finset.range_mono (Nat.succ_le_succ (Nat.lt_succ_iff.mp i.isLt))
    have htail :
        (∑ k ∈ Finset.range (i.val+1), Tstar*(muStar^k*Hj)^q*rad) ≤
          ∑ k ∈ Finset.range (L+1), Tstar*(muStar^k*Hj)^q*rad := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hrange
      intro k hk _
      positivity
    calc
      Tstep*rad*∑ k ∈ Finset.range (i.val+1), (nu^k*N0)^q =
          ∑ k ∈ Finset.range (i.val+1), Tstep*(nu^k*N0)^q*rad := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        ring
      _ ≤ ∑ k ∈ Finset.range (i.val+1), Tstar*(muStar^k*Hj)^q*rad := hterms
      _ ≤ ∑ k ∈ Finset.range (L+1), Tstar*(muStar^k*Hj)^q*rad := htail
      _ = Tstar*rad*∑ k ∈ Finset.range (L+1), (muStar^k*Hj)^q := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        ring
  have htimeBound (i : Fin (L+1)) :
      b i ≤ s+clock+Tstar*rad*
        ∑ k ∈ Finset.range (L+1), (muStar^k*Hj)^q := by
    calc
      b i ≤ t0+Tstep*rad*∑ k ∈ Finset.range (i.val+1),
          (nu^k*N0)^q := (hadata i).2.2
      _ ≤ t0+Tstar*rad*∑ k ∈ Finset.range (L+1),
          (muStar^k*Hj)^q  := add_le_add_right (hcostPrefix i) t0
      _ ≤ s+clock+Tstar*rad*∑ k ∈ Finset.range (L+1),
          (muStar^k*Hj)^q  := add_le_add_left ht0Clock _
  have hwalkcost : Tstar*(1/8:ℝ)^p.val*
      ∑ k ∈ Finset.range (L+1), (muStar^k*Hj)^q ≤ Cwalk*H^q :=
    hot_walk_total_cost_bound hTstar hmuPos hmuLeOne hHjPos hHpos
      hHdef (sub_nonpos.mpr hp.le)
      (Real.rpow_nonneg (by norm_num : (0:ℝ)≤(1/8:ℝ)) _) hradP hCwalkDef
  have hclockwalk : clock+Tstar*rad*
      ∑ k ∈ Finset.range (L+1), (muStar^k*Hj)^q ≤ A0*H^q := by
    dsimp [rad]
    calc
      clock+Tstar*(1/8:ℝ)^p.val*
          ∑ k ∈ Finset.range (L+1), (muStar^k*Hj)^q ≤
        Cclock*H^q+Cwalk*H^q := add_le_add hclockHwalk hwalkcost
      _ = A0*H^q := by rw [hA0Def]; ring
  have htauBound (i : Fin (L+1)) : tau i ≤ s+A0*H^q := by
    have hτin := (hτdata i).1
    calc
      tau i ≤ b i := hτin.2.le
      _ ≤ s+clock+Tstar*rad*
          ∑ k ∈ Finset.range (L+1), (muStar^k*Hj)^q := htimeBound i
      _ = s+(clock+Tstar*rad*
          ∑ k ∈ Finset.range (L+1), (muStar^k*Hj)^q) := by ring
      _ ≤ s+A0*H^q := add_le_add_right hclockwalk s
  have htimeStepRoom (i : Fin (L+1)) :
      tau i+Tstep*NN^q*(1/4:ℝ)^p.val ≤ s+Aδ*H0^q := by
    calc
      tau i+Tstep*NN^q*(1/4:ℝ)^p.val = tau i+Ksync*H^q := by rw [hduration]
      _ ≤ s+(A0+Ksync)*H^q := by
        calc
          tau i+Ksync*H^q ≤ s+A0*H^q+Ksync*H^q :=
            add_le_add_left (htauBound i) _
          _ = s+(A0+Ksync)*H^q := by ring
      _ ≤ s+Aδ*H0^q := add_le_add_right hA0syncHorizon s
  have hwindowBounds (i : Fin (L+1)) :
      tau i+Ksync*H^q/2 < wlo ∧ whi < tau i+Ksync*H^q := by
    have hmid : tau i+Ksync*H^q/2 < s+(A+1)*H^q := by
      have hle : tau i+Ksync*H^q/2 ≤ s+(A0+Ksync/2)*H^q := by
        calc
          tau i+Ksync*H^q/2 ≤ s+A0*H^q+Ksync*H^q/2 :=
            add_le_add_left (htauBound i) _
          _ = s+(A0+Ksync/2)*H^q := by ring
      have hlt : A0+Ksync/2 < A0+Ksync/2+1 := by linarith
      have hlt' : s+(A0+Ksync/2)*H^q <
          s+(A0+Ksync/2+1)*H^q := by
        exact add_lt_add_right (mul_lt_mul_of_pos_right hlt hHqPos) s
      calc
        tau i+Ksync*H^q/2 ≤ s+(A0+Ksync/2)*H^q := hle
        _ < s+(A+1)*H^q := by
          rw [hADef]
          exact hlt'
    have hupper : s+(A+2)*H^q < tau i+Ksync*H^q := by
      have hle : s+(A+2)*H^q ≤ s+Ksync*H^q :=
        add_le_add_right (mul_le_mul_of_nonneg_right hsyncWindow hHqPos.le) s
      exact lt_of_le_of_lt hle (add_lt_add_left
        (lt_trans (hadata i).1 ((hτdata i).1).1) (Ksync*H^q))
    have hmid' : tau i+Ksync*H^q/2 < s+(A+1)*H^q := hmid
    exact ⟨by simpa [wlo] using hmid', by simpa [whi] using hupper⟩
  have hlocal (i : Fin (L+1)) :
      ∀ᵐ w ∂volume.restrict
        (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (z i) (1/8:ℝ) ×ˢ Ioo wlo whi), eta*H ≤ u w := by
    have hHleveli := hHlevel i.val (Nat.lt_succ_iff.mp i.isLt)
    have hscaled : eta*H < muO*(nu^(i.val+1)*N0) := by
      calc
        eta*H < eta*(muO*(nu^i.val*N0)) :=
          mul_lt_mul_of_pos_left hHleveli hetaPos
        _ ≤ nu*(muO*(nu^i.val*N0)) :=
          mul_le_mul_of_nonneg_right hetaLeNu
            (mul_nonneg hmuO.le (mul_nonneg (pow_nonneg hnuPos.le _) hN0pos.le))
        _ = muO*(nu^(i.val+1)*N0) := by rw [pow_succ]; ring
    have hNNlt : NN < nu^(i.val+1)*N0 := by
      dsimp [NN]
      have hscaled' : eta*H < (nu^(i.val+1)*N0)*muO := by
        calc
          eta*H < muO*(nu^(i.val+1)*N0) := hscaled
          _ = (nu^(i.val+1)*N0)*muO := by ring
      exact (div_lt_iff₀ hmuO).2 hscaled'
    have hτhigh : ∀ᵐ x ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (z i) (1/4:ℝ)),
        nu^(i.val+1)*N0 < u (x,tau i) := by
      simpa only [Nat.cast_add, Nat.cast_one] using (hτdata i).2.2
    have hNNhigh : ∀ᵐ x ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (z i) (1/4:ℝ)),
        NN < u (x,tau i) := by
      filter_upwards [hτhigh] with x hx
      exact hNNlt.trans hx
    have hseed : ENNReal.ofReal (1/2:ℝ)*
        volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (z i) (1/4:ℝ)) ≤
          volume {x | x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (z i) (1/4:ℝ) ∧ NN < u (x,tau i)} := by
      simpa only [PParabolic.Regularity.LocalEnergy.Hot.spatialBall, Set.mem_ofPred_eq] using
        (PParabolic.Regularity.Internal.LocalEnergy.Hot.hot_full_seed_measure (z i) (1/4:ℝ) NN (tau i) u hNNhigh)
    have hti : tau i ∈ Ico s (s+Aδ*H0^q) := by
      have hτin := (hτdata i).1
      constructor
      · exact (lt_trans (hadata i).1 hτin.1).le
      · have hbEnd : b i ≤ s+A0*H^q := by
          calc
            b i ≤ s+clock+Tstar*rad*
                ∑ k ∈ Finset.range (L+1), (muStar^k*Hj)^q := htimeBound i
            _ = s+(clock+Tstar*rad*
                ∑ k ∈ Finset.range (L+1), (muStar^k*Hj)^q) := by ring
            _ ≤ s+A0*H^q := add_le_add_right hclockwalk s
        exact lt_of_lt_of_le hτin.2
          (le_trans hbEnd (add_le_add_right hA0horizon s))
    have hNNpos : 0 < NN := by dsimp [NN]; positivity
    obtain ⟨aa,bb,haa,hbb,horder⟩ :=
      hseedSync (z i) NN (tau i) hNNpos hti (hball1 i) (htimeStepRoom i) hseed
    have haa' : aa = tau i+Ksync*H^q/2 := by
      rw [haa, hduration]
    have hbb' : bb = tau i+Ksync*H^q := by rw [hbb,hduration]
    have hsub : PParabolic.Regularity.LocalEnergy.Hot.spatialBall (z i) (1/8:ℝ) ×ˢ Ioo wlo whi ⊆
        PParabolic.Regularity.LocalEnergy.Hot.spatialBall (z i) (1/2:ℝ) ×ˢ Ioo aa bb := by
      rintro ⟨x,t⟩ ⟨hx,ht⟩
      have hx' : x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (z i) (1/2:ℝ) := by
        change PParabolic.spatialLength (x-z i)<1/8 at hx
        change PParabolic.spatialLength (x-z i)<1/2
        exact lt_trans hx (by norm_num)
      have ht' : t ∈ Ioo aa bb := by
        change wlo<t ∧ t<whi at ht
        change aa<t ∧ t<bb
        constructor
        · rw [haa']
          exact (hwindowBounds i).1.trans ht.1
        · rw [hbb']
          exact lt_trans ht.2 (hwindowBounds i).2
      exact ⟨hx',ht'⟩
    have hsmallSource : ∀ᵐ w ∂volume.restrict
        (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (z i) (1/8:ℝ) ×ˢ Ioo wlo whi), muO*NN ≤ u w :=
      ae_mono (Measure.restrict_mono hsub le_rfl) horder
    have hsmall : ∀ᵐ w ∂volume.restrict
        (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (z i) (1/8:ℝ) ×ˢ Ioo wlo whi), eta*H ≤ u w := by
      filter_upwards [hsmallSource] with w hw
      rw [← hmuNN]
      exact hw
    exact hsmall
  have hWab : wlo < whi := by
    dsimp [wlo,whi]
    have hcoef : A+1 < A+2 :=
      add_lt_add_right (show (1:ℝ)<2 by norm_num) A
    exact add_lt_add_right (mul_lt_mul_of_pos_right hcoef hHqPos) s
  have hWsubsetS : Ioo wlo whi ⊆ Ioo s (s+Aδ*H0^q) := by
    intro t ht
    constructor
    · have hleft : s < wlo := by
        dsimp [wlo]
        exact lt_add_of_pos_right s
          (hot_left_window_increment_pos hApos hHqPos)
      exact lt_trans hleft ht.1
    · exact lt_of_lt_of_le ht.2 hEnd
  have hLebWindow : ∀ᵐ t ∂volume.restrict (Ioo wlo whi),
      PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u t := hot_ae_restrict_Ioo hWsubsetS hLebRaw
  let P : PParabolic.Space n × ℝ → Prop := fun w => eta*H ≤ u w
  have hlocalP : ∀ i, ∀ᵐ w ∂volume.restrict
      (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (z i) (1/8:ℝ) ×ˢ Ioo wlo whi), P w := by
    intro i
    simpa only [P] using hlocal i
  have hfinal :
      (∀ᵐ w ∂volume.restrict
        (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0:PParabolic.Space n) 4 ×ˢ Ioo wlo whi), P w) ∧
      ∃ t ∈ Ioo wlo whi, PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u t ∧
        ∀ᵐ x ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0:PParabolic.Space n) 4), P (x,t) :=
    @hot_final_assembly n L p u z wlo whi hWab P hcover hlocalP hLebWindow
  rcases hfinal.2 with ⟨τ,hτwindow,hτLeb,hslice⟩
  have hglobal : ∀ᵐ w ∂volume.restrict
      (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0:PParabolic.Space n) 4 ×ˢ PParabolic.Regularity.Internal.LocalEnergy.Hot.hotActualWindow p.val s A H), eta*H ≤ u w := hfinal.1
  have htotalCost : Tstar*(1/8:ℝ)^p.val*
      ∑ k ∈ Finset.range (L+1), (muStar^k*Hj)^q ≤ Cwalk*H^q := hwalkcost
  have htimeOutput : ∀ i, s<a i ∧ a i<b i ∧
      b i ≤ s+clock+Tstar*rad*
        ∑ k ∈ Finset.range (L+1), (muStar^k*Hj)^q := by
    intro i
    exact ⟨(hadata i).1,(hadata i).2.1,htimeBound i⟩
  have hsyncOutput : ∀ i, ∃ t ∈ Ioo (a i) (b i),
      t ≤ s+A*H^q ∧
      PParabolic.Regularity.Internal.LocalEnergy.Hot.hotActualWindow p.val s A H ⊆
        Ioo t (t+kappa*(eta*H)^q*(1/4:ℝ)^p.val) ∧
      ∀ᵐ w ∂volume.restrict
        (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (z i) (1/8:ℝ) ×ˢ PParabolic.Regularity.Internal.LocalEnergy.Hot.hotActualWindow p.val s A H), eta*H ≤ u w := by
    intro i
    refine ⟨tau i,(hτdata i).1,?_,?_,?_⟩
    · exact (htauBound i).trans
        (add_le_add_right (mul_le_mul_of_nonneg_right hA0leA hHqPos.le) s)
    · intro t ht
      change wlo<t ∧ t<whi at ht
      change tau i<t ∧ t<tau i+kappa*(eta*H)^q*(1/4:ℝ)^p.val
      constructor
      · have hpos : 0 < Ksync*H^q/2 :=
          div_pos (mul_pos hKsyncPos hHqPos) zero_lt_two
        exact (lt_add_of_pos_right (tau i) hpos).trans
          ((hwindowBounds i).1.trans ht.1)
      · rw [hdurationTarget]
        exact lt_trans ht.2 (hwindowBounds i).2
    · exact hot_local_actualWindow p.val s A H eta (z i) u (hlocal i)
  have hτInWindow : τ ∈ PParabolic.Regularity.Internal.LocalEnergy.Hot.hotActualWindow p.val s A H := hτwindow
  have hleft : s<wlo := by
    dsimp [wlo]
    exact lt_add_of_pos_right s
      (hot_left_window_increment_pos hApos hHqPos)
  have hsτ : s<τ := lt_trans hleft hτwindow.1
  have hτS : τ<s+Aδ*H0^q :=
    hot_tau_before_end p.val s A H Aδ H0 τ hτwindow hEnd
  exact ⟨htimeOutput, htotalCost,
    @hot_pack_walk_sync n L p kappa theta cδ Cδ Aδ eta A r N H0 s H u z a b τ
        hsyncOutput hglobal hcδNr hcδH0 hHpowBound hEnd hτInWindow hτLeb hsτ hτS
        (hot_slice_lower u hslice hcδNr hcδH0)⟩


/-- Original seed to dyadic plateau, finite walk, synchronized actual-height
window, and the final energy Lebesgue time. No plateau is assumed as input. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Hot.exists_hot_propagation_construction (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ (L : ℕ) (Tstar μstar θ κ Cwalk : ℝ),
      0 < Tstar ∧ 0 < μstar ∧ μstar ≤ 1/2 ∧
      θ = -Real.log μstar/Real.log 2 ∧ 0 < θ ∧
      0 < κ ∧ 0 < Cwalk ∧
      ∀ δ : ℝ, δ ∈ Ioo 0 1 →
      ∃ Tδ μδ c1 cδ Cδ Aδ η A : ℝ,
      0 < Tδ ∧ 0 < μδ ∧ μδ ≤ 1/2 ∧ 0 < c1 ∧ 0 < cδ ∧ 0 < Cδ ∧ 0 < Aδ ∧ 0 < η ∧ η < 1 ∧ 0 < A ∧
      A+2 ≤ κ*η^(2-p.val)*(1/4:ℝ)^p.val ∧
      ∀ (y : PParabolic.Space n) (r N H0 s : ℝ), y ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 3 →
      0 < r → r ≤ 1/16 → 0 < N → 0 < H0 → H0 ≤ N*r^θ →
      ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p s (s+Aδ*H0^(2-p.val)) u G →
      ENNReal.ofReal δ*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y r) ≤
        volume {x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall y r | N < u (x,s)} →
      ∃ j : ℕ,
      (1/16:ℝ) ≤ (2:ℝ)^j*r ∧ (2:ℝ)^j*r < 1/8 ∧
      (∀ i : ℕ, i < j → (2:ℝ)^i*r < 1/16) ∧
      let R := (2:ℝ)^j*r
      let Hj := μδ*μstar^j*N
      let H := PParabolic.Regularity.Internal.LocalEnergy.Hot.hotWalkHeight μstar Hj L
      let clock := Tδ*N^(2-p.val)*r^p.val +
        Tstar*∑ i ∈ Finset.Icc 1 j,
          (μδ*μstar^(i-1)*N)^(2-p.val)*((2:ℝ)^i*r)^p.val
      μstar^j = (2:ℝ)^(-(j:ℝ)*θ) ∧ μstar^j = r^θ*R^(-θ) ∧
      c1*N*r^θ ≤ Hj ∧
      (∀ i : ℕ, i ≤ j → PParabolic.Regularity.LocalEnergy.Hot.spatialBall y (4*((2:ℝ)^i*r)) ⊆ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 (7/2)) ∧
      (∃ a b : ℝ, s < a ∧ a < b ∧ b ≤ s+clock ∧
        ∀ᵐ z ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y (2*R) ×ˢ Ioo a b), Hj < u z) ∧
      ∃ (z : Fin (L+1) → PParabolic.Space n) (a b : Fin (L+1) → ℝ),
      z ⟨0, Nat.zero_lt_succ L⟩ = y ∧
      (∀ i, PParabolic.spatialLength (z i) ≤ 4) ∧
      (∀ i : Fin L, PParabolic.spatialLength (z i.succ-z i.castSucc) ≤ 1/8) ∧
      PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 4 ⊆ ⋃ i, PParabolic.Regularity.LocalEnergy.Hot.spatialBall (z i) (1/8) ∧
      (∀ i, PParabolic.Regularity.LocalEnergy.Hot.spatialBall (z i) (1/2) ⊆ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 (9/2)) ∧
      (∀ i : Fin L, PParabolic.Regularity.LocalEnergy.Hot.spatialBall (z i.succ) (1/8) ⊆ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (z i.castSucc) (1/4)) ∧
      (∀ i, s < a i ∧ a i < b i ∧
        b i ≤ s+clock+Tstar*(1/8:ℝ)^p.val*
          ∑ k ∈ Finset.range (L+1), (μstar^k*Hj)^(2-p.val)) ∧
      (∀ i, ∀ᵐ w ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (z i) (1/4) ×ˢ Ioo (a i) (b i)), H < u w) ∧
      Tstar*(1/8:ℝ)^p.val*(∑ k ∈ Finset.range (L+1), (μstar^k*Hj)^(2-p.val)) ≤
        Cwalk*H^(2-p.val) ∧
      (∀ i, ∃ t ∈ Ioo (a i) (b i), t ≤ s+A*H^(2-p.val) ∧
        PParabolic.Regularity.Internal.LocalEnergy.Hot.hotActualWindow p.val s A H ⊆ Ioo t (t+κ*(η*H)^(2-p.val)*(1/4:ℝ)^p.val) ∧
        ∀ᵐ w ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (z i) (1/8) ×ˢ PParabolic.Regularity.Internal.LocalEnergy.Hot.hotActualWindow p.val s A H),
          η*H ≤ u w) ∧
      (∀ᵐ w ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 4 ×ˢ PParabolic.Regularity.Internal.LocalEnergy.Hot.hotActualWindow p.val s A H),
        η*H ≤ u w) ∧
      cδ*N*r^θ ≤ η*H ∧ cδ*H0 ≤ η*H ∧ H^(2-p.val) ≤ Cδ*H0^(2-p.val) ∧
      s+(A+2)*H^(2-p.val) ≤ s+Aδ*H0^(2-p.val) ∧
      ∃ τ ∈ PParabolic.Regularity.Internal.LocalEnergy.Hot.hotActualWindow p.val s A H,
        PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u τ ∧ s < τ ∧ τ < s+Aδ*H0^(2-p.val) ∧
        ∀ᵐ x ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 4),
          cδ*N*r^θ ≤ u (x,τ) ∧ cδ*H0 ≤ u (x,τ) := by
  obtain ⟨L, hwalk⟩ := Wiener.LocalEnergy.Hot.hot_spatial_walk n
  obtain ⟨Tdy, mudy, thetady, hTdy, hmudy, hmudyHalf, hthetadyEq,
      hthetadyPos, hLamdy, hdyadic⟩ := PParabolic.Regularity.Internal.LocalEnergy.Hot.dyadic_hot_stage n hn p hp
  obtain ⟨astep, hastep, Tmap, Omap, Nmap, Nstar, thetaStep,
      hNstarEq, hthetaStepEq, hstepConstants, hthetaStepPos, hstep⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Hot.exists_scaled_one_step_expansion_with_lebesgue_time n hn p hp
  let alphaStar : {x : ℝ // x ∈ Ioo (0:ℝ) 1} := ⟨(1/2:ℝ), by norm_num⟩
  let Tstep := Tmap alphaStar
  let muO := Omap alphaStar
  let nu := Nstar
  let muStar := (1/2:ℝ)*min mudy nu
  let theta := -Real.log muStar / Real.log 2
  let alpha := muStar/nu
  let Tstar := max Tdy (Tstep*alpha^(2-p.val))
  let kappa := Tstep*muO^(p.val-2)
  let Cwalk := (L+1:ℝ)*Tstar
  have hTstep : 0 < Tstep := (hstepConstants alphaStar).1
  have hmuO : 0 < muO := (hstepConstants alphaStar).2.1
  have hnuEq : nu = (1/2:ℝ)*min muO 1 := by
    simpa [nu, muO, alphaStar, hNstarEq] using (hstepConstants alphaStar).2.2.1
  have hsafe := PParabolic.Regularity.Internal.LocalEnergy.Hot.safe_loss_constants muO hmuO
  have hnuPos : 0 < nu := by rw [hnuEq]; exact hsafe.1
  have hnuHalf : nu ≤ 1/2 := by rw [hnuEq]; exact hsafe.2.1
  have hnuLtMuO : nu < muO := by rw [hnuEq]; exact hsafe.2.2.1
  have hmuPos : 0 < muStar := by
    dsimp [muStar]
    positivity
  have hminPos : 0 < min mudy nu := lt_min hmudy hnuPos
  have hmuLeD : muStar ≤ mudy := by
    dsimp [muStar]
    calc
      (1/2:ℝ)*min mudy nu ≤ 1*min mudy nu :=
        mul_le_mul_of_nonneg_right (by norm_num) hminPos.le
      _ ≤ mudy := by simpa only [one_mul] using (min_le_left mudy nu)
  have hmuLeNu : muStar ≤ nu := by
    dsimp [muStar]
    calc
      (1/2:ℝ)*min mudy nu ≤ 1*min mudy nu :=
        mul_le_mul_of_nonneg_right (by norm_num) hminPos.le
      _ ≤ nu := by simpa only [one_mul] using (min_le_right mudy nu)
  have hmuLtNu : muStar < nu := by
    dsimp [muStar]
    calc
      (1/2:ℝ)*min mudy nu ≤ (1/2:ℝ)*nu :=
        mul_le_mul_of_nonneg_left (min_le_right mudy nu) (by norm_num)
      _ < 1*nu := mul_lt_mul_of_pos_right (by norm_num) hnuPos
      _ = nu := by simp
  have hmuLtMuO : muStar < muO := hmuLtNu.trans hnuLtMuO
  have hmuHalf : muStar ≤ 1/2 := by
    dsimp [muStar]
    calc
      (1/2:ℝ)*min mudy nu ≤ (1/2:ℝ)*1 :=
        mul_le_mul_of_nonneg_left
          (min_le_right mudy nu |>.trans (hnuHalf.trans (by norm_num))) (by norm_num)
      _ = 1/2 := by norm_num
  have htheta : theta = -Real.log muStar / Real.log 2 := rfl
  have hthetaPos : 0 < theta := by
    dsimp [theta]
    exact div_pos (neg_pos.mpr (Real.log_neg hmuPos
      (lt_of_le_of_lt hmuHalf (by norm_num))))
      (Real.log_pos (by norm_num))
  have hLam : 1 < (2:ℝ)^p.val*muStar^(2-p.val) := by
    have hq : 2-p.val ≤ 0 := by linarith
    have hpow : mudy^(2-p.val) ≤ muStar^(2-p.val) :=
      Real.rpow_le_rpow_of_nonpos hmuPos hmuLeD hq
    calc
      1 < (2:ℝ)^p.val*mudy^(2-p.val) := hLamdy
      _ ≤ (2:ℝ)^p.val*muStar^(2-p.val) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
  have halphaPos : 0 < alpha := by
    dsimp [alpha]
    exact div_pos hmuPos hnuPos
  have halphaLt : alpha < 1 := by
    dsimp [alpha]
    exact (div_lt_one hnuPos).2 hmuLtNu
  have hTstar : 0 < Tstar := by
    dsimp [Tstar]
    apply lt_of_lt_of_le hTdy
    exact le_max_left _ _
  have hTstarD : Tdy ≤ Tstar := by
    dsimp [Tstar]
    exact le_max_left _ _
  have hTstarWalk : Tstep*alpha^(2-p.val) ≤ Tstar := by
    dsimp [Tstar]
    exact le_max_right _ _
  have hkappa : 0 < kappa := by
    dsimp [kappa]
    exact mul_pos hTstep (Real.rpow_pos_of_pos hmuO _)
  have hCwalk : 0 < Cwalk := by
    dsimp [Cwalk]
    positivity
  refine ⟨L,Tstar,muStar,theta,kappa,Cwalk,hTstar,hmuPos,hmuHalf,
    htheta,hthetaPos,hkappa,hCwalk,?_⟩
  intro δ hδ
  obtain ⟨Tδ, mudelta, c1dy, Cdy, Ady, hTδ, hmudelta, hmudeltaHalf,
      hc1dy, hCdy, hAdy, hstageδ⟩ := hdyadic δ hδ.1 hδ.2
  let c1 := mudelta
  let lam := (2:ℝ)^p.val*muStar^(2-p.val)
  let Cclock := Tδ*mudelta^(p.val-2)+Tstar*lam/(lam-1)
  let A0 := Cclock+Cwalk
  let Kbase := kappa*(1/4:ℝ)^p.val
  let M := 2*A0+8
  let root := (Kbase/M)^(1/(p.val-2))
  let eta := min (1/2:ℝ) (min (muO/2) root)
  let Ksync := Kbase*eta^(2-p.val)
  let A := A0+Ksync/2
  let cδ := eta*muStar^(L+1)*mudelta
  let Cδ := (cδ/eta)^(2-p.val)
  let Areq := (Cclock*mudelta^(2-p.val)+Cwalk+Ksync)*Cδ
  let Aδ := max Ady Areq
  have hTδPos : 0 < Tδ := hTδ
  have hmuδPos : 0 < mudelta := hmudelta
  have hmuδHalf : mudelta ≤ 1/2 := hmudeltaHalf
  have hlamPos : 0 < lam := by
    dsimp [lam]
    positivity
  have hlamgt : 1 < lam := by
    dsimp [lam]
    exact hLam
  have hCclockPos : 0 < Cclock := by
    dsimp [Cclock]
    positivity
  have hA0Pos : 0 < A0 := by
    dsimp [A0]
    positivity
  have hKbasePos : 0 < Kbase := by
    dsimp [Kbase]
    positivity
  have hMPos : 0 < M := by
    dsimp [M]
    positivity
  have hKMPos : 0 < Kbase/M := div_pos hKbasePos hMPos
  have hrootPos : 0 < root := by
    dsimp [root]
    exact Real.rpow_pos_of_pos hKMPos _
  have hetaPos : 0 < eta := by
    dsimp [eta]
    positivity
  have hKsyncPos : 0 < Ksync := by
    dsimp [Ksync]
    exact mul_pos hKbasePos (Real.rpow_pos_of_pos hetaPos _)
  have hetaLeHalf : eta ≤ 1/2 := by
    dsimp [eta]
    exact min_le_left _ _
  have hetaLeMuOhalf : eta ≤ muO/2 := by
    dsimp [eta]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hetaLeRoot : eta ≤ root := by
    dsimp [eta]
    exact (min_le_right _ _).trans (min_le_right _ _)
  have hetaLtOne : eta < 1 := lt_of_le_of_lt hetaLeHalf (by norm_num)
  have hetaLtMuO : eta < muO := by
    have h := hetaLeMuOhalf
    linarith [hmuO]
  have hbeta : 0 < p.val-2 := by linarith
  have hetaBeta : eta^(p.val-2) ≤ Kbase/M := by
    calc
      eta^(p.val-2) ≤ root^(p.val-2) :=
        Real.rpow_le_rpow hetaPos.le hetaLeRoot hbeta.le
      _ = Kbase/M := by
        dsimp [root]
        rw [← Real.rpow_mul hKMPos.le (1/(p.val-2)) (p.val-2)]
        rw [show (1/(p.val-2))*(p.val-2)=1 by field_simp, Real.rpow_one]
  have hInv : M/Kbase ≤ eta^(2-p.val) := by
    have hetaBetaPos : 0 < eta^(p.val-2) := Real.rpow_pos_of_pos hetaPos _
    have hrecip := (inv_le_inv₀ hKMPos hetaBetaPos).2 hetaBeta
    have hEtaPowEq : eta^(2-p.val) = (eta^(p.val-2))⁻¹ := by
      rw [show 2-p.val = -(p.val-2) by ring, Real.rpow_neg hetaPos.le]
    have hratio : M/Kbase = (Kbase/M)⁻¹ := by
      field_simp
    calc
      M/Kbase = (Kbase/M)⁻¹ := hratio
      _ ≤ (eta^(p.val-2))⁻¹ := hrecip
      _ = eta^(2-p.val) := hEtaPowEq.symm
  have hKsyncLarge : M ≤ Kbase*eta^(2-p.val) := by
    have htemp := (div_le_iff₀ hKbasePos).mp hInv
    calc
      M ≤ eta^(2-p.val)*Kbase := htemp
      _ = Kbase*eta^(2-p.val) := mul_comm _ _
  have hApos : 0 < A := by
    dsimp [A]
    positivity
  have hsyncWindow : A+2 ≤ Ksync := by
    have hlarge : 2*A0+8 ≤ Ksync := by simpa [M,Ksync] using hKsyncLarge
    dsimp [A]
    linarith
  have hsyncWindow' : A+2 ≤ kappa*eta^(2-p.val)*(1/4:ℝ)^p.val := by
    calc
      A+2 ≤ Ksync := hsyncWindow
      _ = kappa*eta^(2-p.val)*(1/4:ℝ)^p.val := by
        dsimp [Ksync,Kbase]
        ring
  have hc1Pos : 0 < c1 := by simpa [c1] using hmudelta
  have hcδPos : 0 < cδ := by
    dsimp [cδ]
    positivity
  have hCδPos : 0 < Cδ := by
    dsimp [Cδ]
    exact Real.rpow_pos_of_pos (div_pos hcδPos hetaPos) _
  have hAδPos : 0 < Aδ := by
    dsimp [Aδ]
    have hAreq : 0 < Areq := by
      dsimp [Areq]
      positivity
    positivity
  refine ⟨Tδ,mudelta,c1,cδ,Cδ,Aδ,eta,A,hTδPos,hmuδPos,hmuδHalf,
    hc1Pos,hcδPos,hCδPos,hAδPos,hetaPos,hetaLtOne,hApos,hsyncWindow',?_⟩
  intro y r N H0 s hy hr hr16 hN hH0 hH0N u G hu hseed
  have hthetaD : thetady ≤ theta := by
    rw [hthetadyEq, htheta]
    have hlog := Real.log_le_log hmuPos hmuLeD
    have hneg : -Real.log mudy ≤ -Real.log muStar := neg_le_neg hlog
    exact div_le_div_of_nonneg_right hneg (le_of_lt (Real.log_pos (by norm_num)))
  have hrle1 : r ≤ 1 := hr16.trans (by norm_num)
  have hrpowD : r^theta ≤ r^thetady :=
    Real.rpow_le_rpow_of_exponent_ge hr hrle1 hthetaD
  have hstageHeight : H0 ≤ N*r^thetady := by
    exact hH0N.trans (mul_le_mul_of_nonneg_left hrpowD hN.le)
  have hAδAdy : Ady ≤ Aδ := by
    dsimp [Aδ]
    exact le_max_left _ _
  have hH0pow : 0 < H0^(2-p.val) := Real.rpow_pos_of_pos hH0 _
  have htop : s+Ady*H0^(2-p.val) ≤ s+Aδ*H0^(2-p.val) := by
    exact add_le_add_right (mul_le_mul_of_nonneg_right hAδAdy hH0pow.le) s
  have huStage := Wiener.LocalEnergy.Hot.boundedEnergyTrace_restrict_top htop hu
  have hylen : PParabolic.spatialLength y < 3 := by
    simpa [PParabolic.Regularity.LocalEnergy.Hot.spatialBall, sub_zero] using hy
  have hseedStage : ENNReal.ofReal δ *
      volume {x : PParabolic.Space n | PParabolic.spatialLength (x-y)<r} ≤
      volume {x : PParabolic.Space n | PParabolic.spatialLength (x-y)<r ∧ N<u (x,s)} := by
    simpa only [PParabolic.Regularity.LocalEnergy.Hot.spatialBall, Set.mem_ofPred_eq] using hseed
  obtain ⟨j,hjlo,hjhi,hjearly,hmuNatD,hmuRD,hlowerD,hratioD,
      hclockDbound,hclockDlt,hplateau⟩ :=
    hstageδ y hylen r N H0 s hr hr16 hH0 hstageHeight u G huStage hseedStage
  let R : ℝ := (2:ℝ)^j*r
  let Hj : ℝ := mudelta*muStar^j*N
  let N0 : ℝ := alpha*Hj
  let H : ℝ := PParabolic.Regularity.Internal.LocalEnergy.Hot.hotWalkHeight muStar Hj L
  let clock : ℝ := Tδ*N^(2-p.val)*r^p.val+
    Tstar*∑ i ∈ Finset.Icc 1 j,
      (mudelta*muStar^(i-1)*N)^(2-p.val)*((2:ℝ)^i*r)^p.val
  let Hstage := mudelta*mudy^j*N
  have hRlo : (1/16:ℝ) ≤ R := by simpa [R] using hjlo
  have hRhi : R < 1/8 := by simpa [R] using hjhi
  have hRpos : 0 < R := lt_of_lt_of_le (by norm_num) hRlo
  have hHpos : 0 < H := by
    dsimp [H,PParabolic.Regularity.Internal.LocalEnergy.Hot.hotWalkHeight,Hj]
    positivity
  have hHjPos : 0 < Hj := by
    dsimp [Hj]
    positivity
  obtain ⟨aD,bD,hsaD,habD,hbD,horderD⟩ := hplateau
  have hscale := Wiener.LocalEnergy.Hot.hot_dyadic_scaling j hmuPos htheta hr
  have hmuNat : muStar^j = (2:ℝ)^(-(j:ℝ)*theta) := hscale.1
  have hmuR : muStar^j = r^theta*((2:ℝ)^j*r)^(-theta) := hscale.2
  have horderD' : ∀ᵐ z ∂volume.restrict
      (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y (2*R) ×ˢ Ioo aD bD), Hstage < u z := by
    simpa [R,Hstage,PParabolic.Regularity.LocalEnergy.Hot.spatialBall,Set.mem_ofPred_eq] using horderD
  obtain ⟨t0,ht0,hplateauOrder,hseedSlice,hHjLower,hstageBall⟩ :=
    Wiener.LocalEnergy.Hot.hot_stage_selection y r N mudelta muStar mudy theta alpha j aD bD u
      hylen hr hr16 hN hmudelta hmuPos hmuLeD hthetaPos halphaLt
      hjlo hjhi hmuR habD horderD'
  have hHjH0 : mudelta*H0 ≤ Hj := by
    calc
      mudelta*H0 ≤ mudelta*(N*r^theta) :=
        mul_le_mul_of_nonneg_left hH0N (le_of_lt hmudelta)
      _ = mudelta*N*r^theta := by ring
      _ ≤ Hj := hHjLower
  have htermDle (i : ℕ) (hi : i ∈ Finset.Icc 1 j) :
      (mudelta*mudy^(i-1)*N)^(2-p.val)*((2:ℝ)^i*r)^p.val ≤
        (mudelta*muStar^(i-1)*N)^(2-p.val)*((2:ℝ)^i*r)^p.val := by
    have hpow : muStar^(i-1) ≤ mudy^(i-1) :=
      pow_le_pow_left₀ hmuPos.le hmuLeD (i-1)
    have hbase : 0 < mudelta*muStar^(i-1)*N := by positivity
    have hbaseLe : mudelta*muStar^(i-1)*N ≤ mudelta*mudy^(i-1)*N := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow (le_of_lt hmudelta)) hN.le
    have hpowRev := Real.rpow_le_rpow_of_nonpos hbase hbaseLe (z := 2-p.val) (by linarith [hp])
    exact mul_le_mul_of_nonneg_right hpowRev (by positivity)
  have htermDstar (i : ℕ) (hi : i ∈ Finset.Icc 1 j) :
      Tdy*((mudelta*mudy^(i-1)*N)^(2-p.val)*((2:ℝ)^i*r)^p.val) ≤
        Tstar*((mudelta*muStar^(i-1)*N)^(2-p.val)*((2:ℝ)^i*r)^p.val) := by
    exact mul_le_mul hTstarD (htermDle i hi) (by positivity) (by positivity)
  have hclockDle :
      Tδ*N^(2-p.val)*r^p.val + Tdy*∑ i ∈ Finset.Icc 1 j,
        (mudelta*mudy^(i-1)*N)^(2-p.val)*((2:ℝ)^i*r)^p.val ≤ clock := by
    change Tδ*N^(2-p.val)*r^p.val + Tdy*∑ i ∈ Finset.Icc 1 j,
        (mudelta*mudy^(i-1)*N)^(2-p.val)*((2:ℝ)^i*r)^p.val ≤
      Tδ*N^(2-p.val)*r^p.val + Tstar*∑ i ∈ Finset.Icc 1 j,
        (mudelta*muStar^(i-1)*N)^(2-p.val)*((2:ℝ)^i*r)^p.val
    have hsum := Finset.sum_le_sum (fun i hi => htermDstar i hi)
    calc
      Tδ*N^(2-p.val)*r^p.val + Tdy*∑ i ∈ Finset.Icc 1 j,
          (mudelta*mudy^(i-1)*N)^(2-p.val)*((2:ℝ)^i*r)^p.val =
        Tδ*N^(2-p.val)*r^p.val + ∑ i ∈ Finset.Icc 1 j,
          Tdy*((mudelta*mudy^(i-1)*N)^(2-p.val)*((2:ℝ)^i*r)^p.val) := by
            rw [Finset.mul_sum]
      _ ≤ Tδ*N^(2-p.val)*r^p.val + ∑ i ∈ Finset.Icc 1 j,
          Tstar*((mudelta*muStar^(i-1)*N)^(2-p.val)*((2:ℝ)^i*r)^p.val) :=
            add_le_add_right hsum _
      _ = Tδ*N^(2-p.val)*r^p.val + Tstar*∑ i ∈ Finset.Icc 1 j,
          (mudelta*muStar^(i-1)*N)^(2-p.val)*((2:ℝ)^i*r)^p.val := by
            rw [Finset.mul_sum]
  refine ⟨j,hjlo,hjhi,hjearly,hmuNat,hmuR,hHjLower,hstageBall,?_,?_⟩
  · refine ⟨aD,bD,hsaD,habD,?_,hplateauOrder⟩
    exact le_trans hbD (add_le_add_right hclockDle s)
  ·
    obtain ⟨z,hz0,hzlen,hzstep,hcover,hballhalf,hneighbor⟩ := hwalk y hy
    clear hwalk hdyadic hstepConstants
    have hseedSmall : ∀ᵐ x ∂volume.restrict
        {x : PParabolic.Space n | PParabolic.spatialLength (x-y)<(1/8:ℝ)}, N0 < u (x,t0) := by
      simpa only [PParabolic.Regularity.LocalEnergy.Hot.spatialBall] using hseedSlice
    have hz0' : z (0:Fin (L+1)) = y := by simpa using hz0
    have hseedSmall0 : ∀ᵐ x ∂volume.restrict
        {x : PParabolic.Space n | PParabolic.spatialLength (x-z 0)<(1/8:ℝ)}, N0 < u (x,t0) := by
      simpa only [hz0'] using hseedSmall
    have hseed0 : ENNReal.ofReal (1/2:ℝ) * volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (z 0) (1/8:ℝ)) ≤
        volume {x | x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (z 0) (1/8:ℝ) ∧ N0 < u (x,t0)} := by
      simpa only [PParabolic.Regularity.LocalEnergy.Hot.spatialBall, Set.mem_ofPred_eq] using
        (PParabolic.Regularity.Internal.LocalEnergy.Hot.hot_full_seed_measure (z 0) (1/8:ℝ) N0 t0 u hseedSmall0)
    have hball8 : ∀ i, PParabolic.Regularity.LocalEnergy.Hot.spatialBall (z i) (1/2:ℝ) ⊆ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0:PParabolic.Space n) 8 := by
      intro i x hx
      have hx' : x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0:PParabolic.Space n) (9/2:ℝ) := hballhalf i hx
      have hxlen : PParabolic.spatialLength (x-(0:PParabolic.Space n)) < 9/2 := by
        change PParabolic.spatialLength (x-(0:PParabolic.Space n)) < 9/2 at hx'
        simpa only [sub_zero] using hx'
      change PParabolic.spatialLength (x-(0:PParabolic.Space n)) < 8
      exact lt_trans hxlen (by norm_num)
    have hmuLeOne : muStar ≤ 1 := by linarith [hmuHalf]
    have hHleMuHj : H ≤ muStar*Hj := by
      have hpow : muStar^(L+1) ≤ muStar := by
        have hpow' : muStar^(L+1) ≤ muStar^1 :=
          pow_le_pow_of_le_one hmuPos.le hmuLeOne (m := 1) (n := L+1) (by omega)
        simpa only [pow_one] using hpow'
      calc
        H = muStar^(L+1)*Hj := by dsimp [H,PParabolic.Regularity.Internal.LocalEnergy.Hot.hotWalkHeight]
        _ ≤ muStar*Hj := mul_le_mul_of_nonneg_right hpow hHjPos.le
    have hHlevel : ∀ i : ℕ, i ≤ L → H < muO*(nu^i*N0) := by
      intro i hi
      by_cases hi0 : i=0
      · subst i
        have hratio : 1 < muO/nu := (lt_div_iff₀ hnuPos).2 (by simpa using hnuLtMuO)
        have hstrict : muStar*Hj < muO*(alpha*Hj) := by
          calc
            muStar*Hj < (muO/nu)*(muStar*Hj) :=
              (by simpa only [one_mul] using
                mul_lt_mul_of_pos_right hratio (mul_pos hmuPos hHjPos))
            _ = muO*(alpha*Hj) := by
              dsimp [alpha]
              field_simp [ne_of_gt hnuPos]
        calc
          H ≤ muStar*Hj := hHleMuHj
          _ < muO*(nu^0*N0) := by simpa [N0] using hstrict
      · have hiPos : 1 ≤ i := by omega
        have hnuPow : muStar^(i-1) ≤ nu^(i-1) :=
          pow_le_pow_left₀ hmuPos.le hmuLeNu (i-1)
        have hnuSplit : nu^i*N0 = muStar*nu^(i-1)*Hj := by
          dsimp [N0,alpha]
          have hpow : nu^i = nu^(i-1)*nu := by
            calc
              nu^i = nu^(i-1+1) := by congr 1; omega
              _ = nu^(i-1)*nu := by rw [pow_succ]
          rw [hpow]
          field_simp [ne_of_gt hnuPos]
        have hmuSplit : muStar^i = muStar^(i-1)*muStar := by
          calc
            muStar^i = muStar^(i-1+1) := by congr 1; omega
            _ = muStar^(i-1)*muStar := by rw [pow_succ]
        have hcoeff : muStar^i < muO*nu^(i-1) := by
          calc
            muStar^i = muStar^(i-1)*muStar := hmuSplit
            _ ≤ nu^(i-1)*muStar := mul_le_mul_of_nonneg_right hnuPow hmuPos.le
            _ < nu^(i-1)*muO := mul_lt_mul_of_pos_left hmuLtMuO (pow_pos hnuPos _)
            _ = muO*nu^(i-1) := by ring
        have hstrict : muStar^(i+1)*Hj < muO*(muStar*nu^(i-1)*Hj) := by
          calc
            muStar^(i+1)*Hj = muStar^i*(muStar*Hj) := by rw [pow_succ]; ring
            _ < (muO*nu^(i-1))*(muStar*Hj) :=
              mul_lt_mul_of_pos_right hcoeff (mul_pos hmuPos hHjPos)
            _ = muO*(muStar*nu^(i-1)*Hj) := by ring
        have hpow : muStar^(L+1) ≤ muStar^(i+1) :=
          pow_le_pow_of_le_one hmuPos.le hmuLeOne (by omega)
        calc
          H = muStar^(L+1)*Hj := by dsimp [H,PParabolic.Regularity.Internal.LocalEnergy.Hot.hotWalkHeight]
          _ ≤ muStar^(i+1)*Hj := mul_le_mul_of_nonneg_right hpow hHjPos.le
          _ < muO*(nu^i*N0) := by rw [hnuSplit]; exact hstrict
    have hseedStep : ∀ (yy : PParabolic.Space n) (NN tt : ℝ),
        0 < NN → tt ∈ Ico s (s+Aδ*H0^(2-p.val)) →
        PParabolic.Regularity.LocalEnergy.Hot.spatialBall yy (1/2:ℝ) ⊆ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0:PParabolic.Space n) 8 →
        tt+Tstep*NN^(2-p.val)*(1/8:ℝ)^p.val ≤ s+Aδ*H0^(2-p.val) →
        ENNReal.ofReal (1/2:ℝ)*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall yy (1/8:ℝ)) ≤
          volume {x | x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall yy (1/8:ℝ) ∧ NN < u (x,tt)} →
        ∃ a b τ : ℝ,
          tt < a ∧ a < b ∧ b ≤ tt+Tstep*NN^(2-p.val)*(1/8:ℝ)^p.val ∧
          (∀ᵐ w ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall yy (1/4:ℝ) ×ˢ Ioo a b),
            muO*NN ≤ u w) ∧
          τ ∈ Ioo a b ∧ PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u τ ∧
          ∀ᵐ x ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall yy (1/4:ℝ)), nu*NN < u (x,τ) := by
      intro yy NN tt hNN htt hball hroom hseed
      let d : ℝ := Tstep*NN^(2-p.val)*(1/8:ℝ)^p.val
      let a : ℝ := tt+d/2
      let b : ℝ := tt+d
      have hdpos : 0 < d := by dsimp [d]; positivity
      have hroom' : {x : PParabolic.Space n | PParabolic.spatialLength (x-yy)<4*(1/8:ℝ)} ⊆
          {x : PParabolic.Space n | PParabolic.spatialLength x<8} := by
        intro x hx
        have hxball : x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall yy (1/2:ℝ) := by
          change PParabolic.spatialLength (x-yy)<1/2
          change PParabolic.spatialLength (x-yy)<4*(1/8:ℝ) at hx
          simpa only [show (4:ℝ)*(1/8)=1/2 by norm_num] using hx
        have hx0 := hball hxball
        have hx0' : PParabolic.spatialLength (x-(0:PParabolic.Space n))<8 := by
          change PParabolic.spatialLength (x-(0:PParabolic.Space n))<8 at hx0
          exact hx0
        exact Set.mem_ofPred_eq.mpr (by simpa only [sub_zero] using hx0')
      have hseed' : ENNReal.ofReal (1/2:ℝ)*
          volume {x : PParabolic.Space n | PParabolic.spatialLength (x-yy)<(1/8:ℝ)} ≤
            volume {x | PParabolic.spatialLength (x-yy)<(1/8:ℝ) ∧ NN<u (x,tt)} := by
        simpa only [PParabolic.Regularity.LocalEnergy.Hot.spatialBall, Set.mem_ofPred_eq] using hseed
      obtain ⟨horder, _hsliceEvery, ⟨τ,hτ,hLeb,_htraces,hslice⟩⟩ :=
        hstep alphaStar s (s+Aδ*H0^(2-p.val)) u G hu yy (1/8:ℝ) NN tt
          (by norm_num) hNN htt hroom' (by simpa [d] using hroom) hseed'
      have horder' : ∀ᵐ w ∂volume.restrict
          (PParabolic.Regularity.LocalEnergy.Hot.spatialBall yy (1/4:ℝ) ×ˢ Ioo a b), muO*NN ≤ u w := by
        simpa only [PParabolic.Regularity.LocalEnergy.Hot.spatialBall,a,b,d,
          show (2:ℝ)*(1/8)=1/4 by norm_num] using horder
      have hslice' : ∀ᵐ x ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall yy (1/4:ℝ)),
          nu*NN < u (x,τ) := by
        simpa only [PParabolic.Regularity.LocalEnergy.Hot.spatialBall, nu, hNstarEq,
          show (2:ℝ)*(1/8)=1/4 by norm_num] using hslice
      refine ⟨a,b,τ,?_,?_,?_,horder',?_,hLeb,hslice'⟩
      · dsimp [a,d]
        linarith [hdpos]
      · dsimp [a,b]
        linarith [hdpos]
      · dsimp [b,d]
        exact le_rfl
      · simpa only [a,b,d,
          show (2:ℝ)*(1/8)=1/4 by norm_num] using hτ
    have hseedSync : ∀ (yy : PParabolic.Space n) (NN tt : ℝ),
        0 < NN → tt ∈ Ico s (s+Aδ*H0^(2-p.val)) →
        PParabolic.Regularity.LocalEnergy.Hot.spatialBall yy 1 ⊆ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0:PParabolic.Space n) 8 →
        tt+Tstep*NN^(2-p.val)*(1/4:ℝ)^p.val ≤ s+Aδ*H0^(2-p.val) →
        ENNReal.ofReal (1/2:ℝ)*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall yy (1/4:ℝ)) ≤
          volume {x | x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall yy (1/4:ℝ) ∧ NN < u (x,tt)} →
        ∃ a b : ℝ,
          a = tt+Tstep*NN^(2-p.val)*(1/4:ℝ)^p.val/2 ∧
          b = tt+Tstep*NN^(2-p.val)*(1/4:ℝ)^p.val ∧
          (∀ᵐ w ∂volume.restrict
            (PParabolic.Regularity.LocalEnergy.Hot.spatialBall yy (1/2:ℝ) ×ˢ Ioo a b), muO*NN ≤ u w) := by
      intro yy NN tt hNN htt hball hroom hseed
      let d : ℝ := Tstep*NN^(2-p.val)*(1/4:ℝ)^p.val
      let a : ℝ := tt+d/2
      let b : ℝ := tt+d
      have hroom' : {x : PParabolic.Space n | PParabolic.spatialLength (x-yy)<4*(1/4:ℝ)} ⊆
          {x : PParabolic.Space n | PParabolic.spatialLength x<8} := by
        intro x hx
        have hxball : x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall yy 1 := by
          change PParabolic.spatialLength (x-yy)<4*(1/4:ℝ) at hx
          change PParabolic.spatialLength (x-yy)<1
          simpa only [show (4:ℝ)*(1/4)=1 by norm_num] using hx
        have hx0 := hball hxball
        have hx0' : PParabolic.spatialLength (x-(0:PParabolic.Space n))<8 := by
          change PParabolic.spatialLength (x-(0:PParabolic.Space n))<8 at hx0
          exact hx0
        exact Set.mem_ofPred_eq.mpr (by simpa only [sub_zero] using hx0')
      have hseed' : ENNReal.ofReal (1/2:ℝ)*
          volume {x : PParabolic.Space n | PParabolic.spatialLength (x-yy)<(1/4:ℝ)} ≤
            volume {x | PParabolic.spatialLength (x-yy)<(1/4:ℝ) ∧ NN<u (x,tt)} := by
        simpa only [PParabolic.Regularity.LocalEnergy.Hot.spatialBall, Set.mem_ofPred_eq] using hseed
      obtain ⟨horder, _hseedEvery, _hrest⟩ :=
        hstep alphaStar s (s+Aδ*H0^(2-p.val)) u G hu yy (1/4:ℝ) NN tt
          (by norm_num) hNN htt hroom' (by simpa [d] using hroom) hseed'
      have horder' : ∀ᵐ w ∂volume.restrict
          (PParabolic.Regularity.LocalEnergy.Hot.spatialBall yy (1/2:ℝ) ×ˢ Ioo a b), muO*NN ≤ u w := by
        simpa only [PParabolic.Regularity.LocalEnergy.Hot.spatialBall,a,b,d,
          show (2:ℝ)*(1/4)=1/2 by norm_num] using horder
      exact ⟨a,b,by rfl,by rfl,horder'⟩
    let E : ℕ → ℝ := fun i =>
      (mudelta*muStar^(i-1)*N)^(2-p.val)*((2:ℝ)^i*r)^p.val
    have hEpos (i : ℕ) : 0 < E i := by
      dsimp [E]
      positivity
    have hErec (i : ℕ) (hi : 1 ≤ i) : E (i+1) = lam*E i := by
      dsimp [E,lam]
      simpa only [E,lam] using
        (Wiener.LocalEnergy.Hot.hot_walk_energy_term_succ hp hmudelta hmuPos hN hr i hi)
    have hgeom : ∑ i ∈ Finset.Icc 1 j, E i ≤ E j*(lam/(lam-1)) :=
      Wiener.LocalEnergy.Hot.hot_sum_Icc_geometric_bound hlamgt (fun i => (hEpos i).le) hErec j
    have hmuPowOne : muStar^j ≤ 1 := pow_le_one₀ hmuPos.le hmuLeOne
    have hHjleMudN : Hj ≤ mudelta*N := by
      dsimp [Hj]
      calc
        mudelta*muStar^j*N ≤ mudelta*1*N := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hmuPowOne (le_of_lt hmudelta)) hN.le
        _ = mudelta*N := by ring
    have hNscale : mudelta^(p.val-2)*(mudelta*N)^(2-p.val) = N^(2-p.val) := by
      calc
        mudelta^(p.val-2)*(mudelta*N)^(2-p.val) =
            mudelta^(p.val-2)*(mudelta^(2-p.val)*N^(2-p.val)) := by
              rw [Real.mul_rpow (le_of_lt hmudelta) (le_of_lt hN)]
        _ = N^(2-p.val) := by
          calc
            mudelta^(p.val-2)*(mudelta^(2-p.val)*N^(2-p.val)) =
                (mudelta^(p.val-2)*mudelta^(2-p.val))*N^(2-p.val) := by ring
            _ = mudelta^((p.val-2)+(2-p.val))*N^(2-p.val) := by
              rw [← Real.rpow_add hmudelta]
            _ = N^(2-p.val) := by
              have he : (p.val-2)+(2-p.val)=0 := by ring
              rw [he,Real.rpow_zero,one_mul]
    have hHjPow : (mudelta*N)^(2-p.val) ≤ Hj^(2-p.val) :=
      Real.rpow_le_rpow_of_nonpos hHjPos hHjleMudN (z := 2-p.val) (by linarith [hp])
    have hrpowOne : r^p.val ≤ 1 := by
      calc
        r^p.val ≤ (1:ℝ)^p.val := Real.rpow_le_rpow hr.le hrle1 p.pos.le
        _ = 1 := by simp
    have hfirst : Tδ*N^(2-p.val)*r^p.val ≤
        Tδ*mudelta^(p.val-2)*Hj^(2-p.val) := by
      calc
        Tδ*N^(2-p.val)*r^p.val ≤ Tδ*N^(2-p.val) := by
          have hcoef : 0 ≤ Tδ*N^(2-p.val) := by positivity
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hrpowOne hcoef
        _ = Tδ*(mudelta^(p.val-2)*(mudelta*N)^(2-p.val)) := by
          rw [← hNscale]
        _ = Tδ*mudelta^(p.val-2)*(mudelta*N)^(2-p.val) := by ring
        _ ≤ Tδ*mudelta^(p.val-2)*Hj^(2-p.val) := by
          exact mul_le_mul_of_nonneg_left hHjPow (by positivity)
    have hRpowP : R^p.val ≤ 1 := by
      calc
        R^p.val ≤ (1:ℝ)^p.val :=
          Real.rpow_le_rpow hRpos.le (by linarith [hRhi]) p.pos.le
        _ = 1 := by simp
    have hEheight : (mudelta*muStar^(j-1)*N)^(2-p.val) ≤ Hj^(2-p.val) := by
      have hbase : 0 < Hj := hHjPos
      have hbaseLe : Hj ≤ mudelta*muStar^(j-1)*N := by
        by_cases hj0 : j=0
        · subst j
          simp [Hj]
        · have hjpos : 1 ≤ j := by omega
          have hpow : muStar^j ≤ muStar^(j-1) :=
            pow_le_pow_of_le_one hmuPos.le hmuLeOne (m := j-1) (n := j) (by omega)
          dsimp [Hj]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow (le_of_lt hmudelta)) hN.le
      exact Real.rpow_le_rpow_of_nonpos hbase hbaseLe (z := 2-p.val) (by linarith [hp])
    have hEend : E j ≤ Hj^(2-p.val) := by
      dsimp [E]
      simpa only [mul_one] using
        mul_le_mul hEheight hRpowP (by positivity) (by positivity)
    have hratioPos : 0 < lam/(lam-1) := by positivity
    have hsumGeom : Tstar*∑ i ∈ Finset.Icc 1 j, E i ≤
        Tstar*(Hj^(2-p.val)*(lam/(lam-1))) := by
      calc
        Tstar*∑ i ∈ Finset.Icc 1 j, E i ≤ Tstar*(E j*(lam/(lam-1))) :=
          mul_le_mul_of_nonneg_left hgeom hTstar.le
        _ ≤ Tstar*(Hj^(2-p.val)*(lam/(lam-1))) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hEend hratioPos.le) hTstar.le
    have hclockBound : clock ≤ Cclock*Hj^(2-p.val) := by
      change Tδ*N^(2-p.val)*r^p.val + Tstar*∑ i ∈ Finset.Icc 1 j, E i ≤
        Cclock*Hj^(2-p.val)
      calc
        _ ≤ Tδ*mudelta^(p.val-2)*Hj^(2-p.val) +
            Tstar*(Hj^(2-p.val)*(lam/(lam-1))) := add_le_add hfirst hsumGeom
        _ = Cclock*Hj^(2-p.val) := by dsimp [Cclock]; ring
    have hqneg : 2-p.val < 0 := by linarith [hp]
    have hHleHj : H ≤ Hj := by
      have hpow : muStar^(L+1) ≤ 1 := pow_le_one₀ hmuPos.le hmuLeOne
      calc
        H = muStar^(L+1)*Hj := by dsimp [H,PParabolic.Regularity.Internal.LocalEnergy.Hot.hotWalkHeight]
        _ ≤ 1*Hj := mul_le_mul_of_nonneg_right hpow hHjPos.le
        _ = Hj := by ring
    have hHjPowH : Hj^(2-p.val) ≤ H^(2-p.val) :=
      Real.rpow_le_rpow_of_nonpos hHpos hHleHj (z := 2-p.val) hqneg.le
    have hcRatio : cδ/eta = muStar^(L+1)*mudelta := by
      dsimp [cδ]
      field_simp [ne_of_gt hetaPos]
    have hcRatioPos : 0 < cδ/eta := by rw [hcRatio]; positivity
    have hratioH0 : (cδ/eta)*H0 ≤ H := by
      rw [hcRatio]
      calc
        (muStar^(L+1)*mudelta)*H0 = muStar^(L+1)*(mudelta*H0) := by ring
        _ ≤ muStar^(L+1)*Hj :=
          mul_le_mul_of_nonneg_left hHjH0 (pow_nonneg hmuPos.le (L+1))
        _ = H := by dsimp [H,PParabolic.Regularity.Internal.LocalEnergy.Hot.hotWalkHeight]
    have hratioH0Pos : 0 < (cδ/eta)*H0 := mul_pos hcRatioPos hH0
    have hHpowBound : H^(2-p.val) ≤ Cδ*H0^(2-p.val) := by
      calc
        H^(2-p.val) ≤ ((cδ/eta)*H0)^(2-p.val) :=
          Real.rpow_le_rpow_of_nonpos hratioH0Pos hratioH0 (z := 2-p.val) hqneg.le
        _ = Cδ*H0^(2-p.val) := by
          rw [Real.mul_rpow (le_of_lt hcRatioPos) (le_of_lt hH0)]
    have hcδNr : cδ*N*r^theta ≤ eta*H := by
      calc
        cδ*N*r^theta = eta*muStar^(L+1)*(mudelta*N*r^theta) := by
          dsimp [cδ]
          ring
        _ ≤ eta*muStar^(L+1)*Hj :=
          mul_le_mul_of_nonneg_left hHjLower (by positivity)
        _ = eta*H := by dsimp [H,PParabolic.Regularity.Internal.LocalEnergy.Hot.hotWalkHeight]; ring
    have hcδH0 : cδ*H0 ≤ eta*H := by
      calc
        cδ*H0 = eta*muStar^(L+1)*(mudelta*H0) := by
          dsimp [cδ]
          ring
        _ ≤ eta*muStar^(L+1)*Hj :=
          mul_le_mul_of_nonneg_left hHjH0 (by positivity)
        _ = eta*H := by dsimp [H,PParabolic.Regularity.Internal.LocalEnergy.Hot.hotWalkHeight]; ring
    have hclockToH : clock ≤ Cclock*H^(2-p.val) := by
      calc
        clock ≤ Cclock*Hj^(2-p.val) := hclockBound
        _ ≤ Cclock*H^(2-p.val) :=
          mul_le_mul_of_nonneg_left hHjPowH (le_of_lt hCclockPos)
    have hradP : (1/8:ℝ)^p.val ≤ 1 := by
      calc
        (1/8:ℝ)^p.val ≤ (1:ℝ)^p.val :=
          Real.rpow_le_rpow (by norm_num) (by norm_num) p.pos.le
        _ = 1 := by simp
    have halphaLower : muStar ≤ alpha := by
      dsimp [alpha]
      apply (le_div_iff₀ hnuPos).2
      have hnuLeOne : nu ≤ 1 := hnuHalf.trans (by norm_num)
      calc
        muStar*nu ≤ muStar*1 := mul_le_mul_of_nonneg_left hnuLeOne hmuPos.le
        _ = muStar := by simp
    have halphaPowOne : 1 ≤ alpha^(2-p.val) := by
      have hinv : 1 ≤ alpha⁻¹ := by
        rw [inv_eq_one_div]
        apply (le_div_iff₀ halphaPos).2
        calc
          1*alpha ≤ 1*1 := mul_le_mul_of_nonneg_left halphaLt.le (by norm_num)
          _ = 1 := by ring
      have hbeta : 0 ≤ p.val-2 := sub_nonneg.mpr hp.le
      have hpow : 1 ≤ (alpha⁻¹)^(p.val-2) := Real.one_le_rpow hinv hbeta
      have heq : alpha^(2-p.val) = (alpha⁻¹)^(p.val-2) := by
        rw [show 2-p.val = -(p.val-2) by ring, Real.rpow_neg_eq_inv_rpow]
      rw [heq]
      exact hpow
    have hTstepLe : Tstep ≤ Tstar := by
      calc
        Tstep = Tstep*1 := by simp
        _ ≤ Tstep*alpha^(2-p.val) :=
          mul_le_mul_of_nonneg_left halphaPowOne hTstep.le
        _ ≤ Tstar := hTstarWalk
    have halphaScale : N0^(2-p.val) = alpha^(2-p.val)*Hj^(2-p.val) := by
      simpa only [N0] using
        (Real.mul_rpow (le_of_lt halphaPos) (le_of_lt hHjPos))
    have hN0pos : 0 < N0 := mul_pos halphaPos hHjPos
    have hNlevelLower : ∀ k : ℕ, k ≤ L → H ≤ nu^k*N0 := by
      intro k hk
      exact Wiener.LocalEnergy.Hot.hot_walk_level_lower hmuPos hmuLeOne hmuLeNu hnuPos hHjPos.le
        rfl halphaLower hHleMuHj (by dsimp [H,PParabolic.Regularity.Internal.LocalEnergy.Hot.hotWalkHeight]) rfl hk
    have hstepTermBound (k : ℕ) (hk : k ≤ L) :
        Tstep*(nu^k*N0)^(2-p.val)*(1/8:ℝ)^p.val ≤ Tstar*H^(2-p.val) := by
      have hNkPow : (nu^k*N0)^(2-p.val) ≤ H^(2-p.val) :=
        Real.rpow_le_rpow_of_nonpos hHpos (hNlevelLower k hk)
          (z := 2-p.val) hqneg.le
      exact Wiener.LocalEnergy.Hot.hot_walk_step_cost_bound hTstep hTstepLe hTstar hTstarWalk hnuPos hN0pos
        halphaPos hHjPos hHpos hHjPowH hNkPow hradP rfl
    have hprefixBound (k : ℕ) (hk : k ≤ L) :
        ∑ m ∈ Finset.range (k+1),
          Tstep*(nu^m*N0)^(2-p.val)*(1/8:ℝ)^p.val ≤ Cwalk*H^(2-p.val) := by
      exact Wiener.LocalEnergy.Hot.hot_prefix_walk_cost_bound
        (mul_nonneg hTstar.le (Real.rpow_nonneg hHpos.le _)) hk
        (fun m hm => hstepTermBound m hm)
    have hA0NoSync : A0 ≤ Cclock*mudelta^(2-p.val)+Cwalk := by
      exact Wiener.LocalEnergy.Hot.hot_A0_le_clock_coefficient hCclockPos.le
        hmudelta (hmudeltaHalf.trans (by norm_num)) hp
    have hA0leCoeff : A0 ≤ Cclock*mudelta^(2-p.val)+Cwalk+Ksync :=
      hA0NoSync.trans (le_add_of_nonneg_right hKsyncPos.le)
    have hA0KsyncCoeff : A0+Ksync ≤
        Cclock*mudelta^(2-p.val)+Cwalk+Ksync := by
      simpa [A0] using add_le_add_right hA0NoSync Ksync
    have hAreqLe : Areq ≤ Aδ := by dsimp [Aδ]; exact le_max_right _ _
    have hA0horizon : A0*H^(2-p.val) ≤ Aδ*H0^(2-p.val) := by
      have hfirst := Wiener.LocalEnergy.Hot.hot_horizon_product_bound hA0Pos.le hHpowBound
        hA0leCoeff hCδPos.le hH0pow.le
      calc
        A0*H^(2-p.val) ≤
            (Cclock*mudelta^(2-p.val)+Cwalk+Ksync)*Cδ*H0^(2-p.val) := hfirst
        _ = Areq*H0^(2-p.val) := by rfl
        _ ≤ Aδ*H0^(2-p.val) :=
          mul_le_mul_of_nonneg_right hAreqLe hH0pow.le
    have hclockHwalk : clock ≤ Cclock*H^(2-p.val) := hclockToH
    have hbudget : ∀ k : ℕ, k ≤ L →
        t0+∑ m ∈ Finset.range (k+1),
          Tstep*(nu^m*N0)^(2-p.val)*(1/8:ℝ)^p.val ≤ s+Aδ*H0^(2-p.val) := by
      intro k hk
      have ht0Bound : t0 ≤ s+clock := by
        exact le_trans ht0.2.le (le_trans hbD (add_le_add_right hclockDle s))
      have hprefix := hprefixBound k hk
      calc
        t0+∑ m ∈ Finset.range (k+1),
            Tstep*(nu^m*N0)^(2-p.val)*(1/8:ℝ)^p.val ≤
          s+clock+Cwalk*H^(2-p.val) := add_le_add ht0Bound hprefix
        _ ≤ s+(Cclock+Cwalk)*H^(2-p.val) := by
          calc
            (s+clock)+Cwalk*H^(2-p.val) = s+(clock+Cwalk*H^(2-p.val)) := by ring
            _ ≤ s+(Cclock*H^(2-p.val)+Cwalk*H^(2-p.val)) :=
              add_le_add_right (add_le_add_left hclockHwalk _) s
            _ = s+(Cclock+Cwalk)*H^(2-p.val) := by ring
        _ = s+A0*H^(2-p.val) := by rfl
        _ ≤ s+Aδ*H0^(2-p.val) := add_le_add_right hA0horizon s
    have hstime : s ≤ t0 := le_of_lt (lt_trans hsaD ht0.1)
    obtain ⟨a,b,tau,hadata,hτdata,horderWalk⟩ :=
      Wiener.LocalEnergy.Hot.hot_walk_iterate p s (s+Aδ*H0^(2-p.val)) Tstep nu muO H N0 t0 u z
        hTstep hnuPos hHlevel hN0pos hstime hneighbor hball8 hseed0 hseedStep hbudget
    let rad : ℝ := (1/8:ℝ)^p.val
    let q : ℝ := 2-p.val
    let NN : ℝ := eta*H/muO
    let wlo : ℝ := s+(A+1)*H^(2-p.val)
    let whi : ℝ := s+(A+2)*H^(2-p.val)
    have hHqPos : 0 < H^q := Real.rpow_pos_of_pos hHpos _
    have hetaLeNu : eta ≤ nu := by
      by_cases hmuOone : muO ≤ 1
      · calc
          eta ≤ muO/2 := hetaLeMuOhalf
          _ = (1/2:ℝ)*muO := by ring
          _ = (1/2:ℝ)*min muO 1 := by rw [min_eq_left hmuOone]
          _ = nu := hnuEq.symm
      · calc
          eta ≤ 1/2 := hetaLeHalf
          _ = (1/2:ℝ)*min muO 1 := by
            rw [min_eq_right (le_of_not_ge hmuOone)]
            ring
          _ = nu := hnuEq.symm
    have hmuNN : muO*NN = eta*H := by
      dsimp [NN]
      field_simp [ne_of_gt hmuO]
    have hdurationSource : Tstep*(eta*H/muO)^q*(1/4:ℝ)^p.val =
        kappa*(eta*H)^q*(1/4:ℝ)^p.val :=
      Wiener.LocalEnergy.Hot.hot_sync_duration_eq hmuO hetaPos hHpos rfl
    have hduration : Tstep*NN^q*(1/4:ℝ)^p.val = Ksync*H^q := by
      calc
        Tstep*NN^q*(1/4:ℝ)^p.val =
            Tstep*(eta*H/muO)^q*(1/4:ℝ)^p.val := by rfl
        _ = kappa*(eta*H)^q*(1/4:ℝ)^p.val := hdurationSource
        _ = Ksync*H^q := by
          dsimp [Ksync,Kbase]
          rw [Real.mul_rpow hetaPos.le hHpos.le]
          ring
    have hdurationTarget : kappa*(eta*H)^q*(1/4:ℝ)^p.val = Ksync*H^q := by
      calc
        kappa*(eta*H)^q*(1/4:ℝ)^p.val =
            Tstep*(eta*H/muO)^q*(1/4:ℝ)^p.val := hdurationSource.symm
        _ = Tstep*NN^q*(1/4:ℝ)^p.val := by rfl
        _ = Ksync*H^q := hduration
    have hA0leA : A0 ≤ A := by dsimp [A]; linarith [hKsyncPos]
    have hA0syncHorizon : (A0+Ksync)*H^q ≤ Aδ*H0^q := by
      have hprod := Wiener.LocalEnergy.Hot.hot_horizon_product_bound
        (add_nonneg hA0Pos.le hKsyncPos.le) hHpowBound hA0KsyncCoeff
        hCδPos.le hH0pow.le
      calc
        (A0+Ksync)*H^q ≤
            (Cclock*mudelta^q+Cwalk+Ksync)*Cδ*H0^q := hprod
        _ = Areq*H0^q := by rfl
        _ ≤ Aδ*H0^q := mul_le_mul_of_nonneg_right hAreqLe hH0pow.le
    have hAplus2 : A+2 ≤ A0+Ksync := by
      calc
        A+2 ≤ Ksync := hsyncWindow
        _ ≤ A0+Ksync := le_add_of_nonneg_left hA0Pos.le
    have hEnd : s+(A+2)*H^q ≤ s+Aδ*H0^q := by
      calc
        s+(A+2)*H^q ≤ s+(A0+Ksync)*H^q :=
          add_le_add_right (mul_le_mul_of_nonneg_right hAplus2 hHqPos.le) s
        _ ≤ s+Aδ*H0^q := add_le_add_right hA0syncHorizon s
    have hseedSync : ∀ (yy : PParabolic.Space n) (M tt : ℝ),
        0 < M → tt ∈ Ico s (s+Aδ*H0^(2-p.val)) →
        PParabolic.Regularity.LocalEnergy.Hot.spatialBall yy 1 ⊆ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0:PParabolic.Space n) 8 →
        tt+Tstep*M^q*(1/4:ℝ)^p.val ≤ s+Aδ*H0^(2-p.val) →
        ENNReal.ofReal (1/2:ℝ)*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall yy (1/4:ℝ)) ≤
          volume {x | x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall yy (1/4:ℝ) ∧ M < u (x,tt)} →
        ∃ a b : ℝ,
          a = tt+Tstep*M^q*(1/4:ℝ)^p.val/2 ∧
          b = tt+Tstep*M^q*(1/4:ℝ)^p.val ∧
          (∀ᵐ w ∂volume.restrict
            (PParabolic.Regularity.LocalEnergy.Hot.spatialBall yy (1/2:ℝ) ×ˢ Ioo a b), muO*M ≤ u w) := by
      intro yy M tt hM htt hball hwindow hseed
      let d : ℝ := Tstep*M^q*(1/4:ℝ)^p.val
      let a : ℝ := tt+d/2
      let b : ℝ := tt+d
      have hroom' : {x : PParabolic.Space n | PParabolic.spatialLength (x-yy)<4*(1/4:ℝ)} ⊆
          {x : PParabolic.Space n | PParabolic.spatialLength x<8} := by
        intro x hx
        have hxball : x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall yy 1 := by
          change PParabolic.spatialLength (x-yy)<4*(1/4:ℝ) at hx
          change PParabolic.spatialLength (x-yy)<1
          simpa only [show (4:ℝ)*(1/4)=1 by norm_num] using hx
        have hx0 := hball hxball
        have hx0' : PParabolic.spatialLength (x-(0:PParabolic.Space n))<8 := by
          change PParabolic.spatialLength (x-(0:PParabolic.Space n))<8 at hx0
          exact hx0
        exact Set.mem_ofPred_eq.mpr (by simpa only [sub_zero] using hx0')
      have hseed' : ENNReal.ofReal (1/2:ℝ)*
          volume {x : PParabolic.Space n | PParabolic.spatialLength (x-yy)<(1/4:ℝ)} ≤
            volume {x | PParabolic.spatialLength (x-yy)<(1/4:ℝ) ∧ M<u (x,tt)} := by
        simpa only [PParabolic.Regularity.LocalEnergy.Hot.spatialBall, Set.mem_ofPred_eq] using hseed
      obtain ⟨horder, _hmore⟩ :=
        hstep alphaStar s (s+Aδ*H0^(2-p.val)) u G hu yy (1/4:ℝ) M tt
          (by norm_num) hM htt hroom' (by simpa [d] using hwindow) hseed'
      have horder' : ∀ᵐ w ∂volume.restrict
          (PParabolic.Regularity.LocalEnergy.Hot.spatialBall yy (1/2:ℝ) ×ˢ Ioo a b), muO*M ≤ u w := by
        simpa only [PParabolic.Regularity.LocalEnergy.Hot.spatialBall,a,b,d,
          show (2:ℝ)*(1/4)=1/2 by norm_num] using horder
      exact ⟨a,b,by rfl,by rfl,horder'⟩
    refine ⟨z,a,b,?_⟩
    have hLebRaw : ∀ᵐ t ∂volume.restrict (Ioo s (s+Aδ*H0^(2-p.val))),
        PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u t := Wiener.LocalEnergy.Hot.hot_raw_ae_isLebesgueTime_of_energy p hu.1.1
    have ht0Clock : t0 ≤ s+clock := by
      exact le_trans ht0.2.le (le_trans hbD (add_le_add_right hclockDle s))
    have hpost := Wiener.LocalEnergy.Hot.hot_post_walk_sync p hp Tstep Tstar alpha muO nu muStar kappa Cwalk
      theta Cclock A0 Ksync eta A cδ Cδ Aδ Hj H clock N0 r N H0 s t0 u z a b tau
      hTstep hTstepLe hTstar hTstarWalk (by rfl) (by rfl)
      (by rfl) halphaPos (by rfl) hnuPos hmuO hmuPos hmuLeNu hmuLeOne
      hHjPos hHpos (by dsimp [H,PParabolic.Regularity.Internal.LocalEnergy.Hot.hotWalkHeight]) hHlevel hcover hzlen
      hadata hτdata ht0Clock hclockHwalk hApos (by rfl) hsyncWindow hHpowBound hA0leA hA0horizon
      hA0syncHorizon hKsyncPos hetaPos hetaLeNu hcδNr hcδH0 hEnd
      hduration hdurationTarget hseedSync hLebRaw
    rcases hpost with ⟨htimeOutput, htotalCost, hsyncPacked⟩
    rcases @Wiener.LocalEnergy.Hot.hot_pack_walk_geometry n L p Tstar muStar Cwalk y s u Hj H clock z a b
        hz0' hzlen hzstep hcover hballhalf hneighbor htimeOutput horderWalk htotalCost with
      ⟨hz0Geom,hzlenGeom,hzstepGeom,hcoverGeom,hballhalfGeom,hneighborGeom,
        htimeGeom,horderGeom,hcostGeom⟩
    exact ⟨hz0Geom,hzlenGeom,hzstepGeom,hcoverGeom,hballhalfGeom,hneighborGeom,
      htimeGeom,horderGeom,hcostGeom,hsyncPacked⟩

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Hot.hot_scaled_step_source (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ Tδ μo μhat θ : ℝ,
      0 < Tδ ∧ 0 < μo ∧ μhat = (1/2:ℝ)*min μo 1 ∧
      0 < μhat ∧ μhat ≤ 1/2 ∧
      θ = -Real.log μhat / Real.log 2 ∧ 0 < θ ∧
      ∀ (s T : ℝ) (u : PParabolic.Space n × ℝ → ℝ)
        (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p s T u G →
      ∀ (y : PParabolic.Space n) (r N t : ℝ),
      0 < r → 0 < N → t ∈ Ico s T →
      {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 4*r} ⊆
        {x : PParabolic.Space n | PParabolic.spatialLength x < 8} →
      t+Tδ*N^(2-p.val)*r^p.val ≤ T →
      ENNReal.ofReal δ * volume {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < r} ≤
        volume {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < r ∧ N < u (x,t)} →
      (∀ᵐ z ∂volume.restrict
        ({x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 2*r} ×ˢ
          Ioo (t+Tδ*N^(2-p.val)*r^p.val/2) (t+Tδ*N^(2-p.val)*r^p.val)),
        μo*N ≤ u z) ∧
      (∀ τ ∈ Ioo (t+Tδ*N^(2-p.val)*r^p.val/2) (t+Tδ*N^(2-p.val)*r^p.val),
        ∀ᵐ x ∂volume.restrict {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 2*r},
          μhat*N < u (x,τ)) := by
  exact PParabolic.Regularity.Internal.LocalEnergy.Hot.exists_scaled_one_step_expansion n hn p hp δ hδ hδ1

end Wiener.LocalEnergy.Hot
