/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Barriers.Degenerate.Reception.EarlierMassComposition
import PParabolic.Regularity.Entropy.Estimate.ContinuousRepresentative
namespace Wiener
end Wiener
namespace Wiener.Reception
end Wiener.Reception
namespace Wiener.Reception.Degenerate
end Wiener.Reception.Degenerate

public section
noncomputable section
open Set MeasureTheory Filter Wiener Wiener.Evolution
open scoped Topology ENNReal
namespace Wiener.Reception.Degenerate
open Wiener.LocalEnergy

private theorem ae_prod_swap_sections
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {P : α × β → Prop}
    (h : ∀ᵐ z ∂μ.prod ν, P z) :
    ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, P (x,y) := by
  have hswap : ∀ᵐ z ∂ν.prod μ, P (z.2,z.1) :=
    (Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae h
  exact Measure.ae_ae_of_ae_prod hswap

private theorem exists_time_slice_of_receiver_plateau
    {n : ℕ} (L t Θ : ℝ) (hΘ : 0 < Θ)
    (V : PParabolic.Space n × ℝ → ℝ)
    (hplateau : ∀ᵐ z ∂volume.restrict
      (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) (4*L) ×ˢ Ioo (t+Θ/2) (t+Θ)), 2 ≤ V z) :
    ∃ τ, t+Θ/2 < τ ∧ τ < t+Θ ∧
      ∀ᵐ x ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) (4*L)), 2 ≤ V (x,τ) := by
  let J : Set ℝ := Ioo (t+Θ/2) (t+Θ)
  have hJpos : 0 < volume J := by
    apply isOpen_Ioo.measure_pos volume
    refine ⟨t+Θ*3/4,?_⟩
    have hhalf : Θ/2 < Θ*3/4 := by
      calc
        Θ/2 = Θ*(1/2) := by ring
        _ < Θ*(3/4) := mul_lt_mul_of_pos_left
          (by norm_num : (1/2:ℝ)<3/4) hΘ
        _ = Θ*3/4 := by ring
    have hthreeQuarter : Θ*3/4 < Θ := by
      calc
        Θ*3/4 = Θ*(3/4) := by ring
        _ < Θ*1 := mul_lt_mul_of_pos_left
          (by norm_num : (3/4:ℝ)<1) hΘ
        _ = Θ := by ring
    exact ⟨add_lt_add_right hhalf t,add_lt_add_right hthreeQuarter t⟩
  have hJne : volume J ≠ 0 := ne_of_gt hJpos
  have hJμne : volume.restrict J ≠ 0 := by
    change volume.restrict (Ioo (t+Θ/2) (t+Θ)) ≠ 0
    apply mt Measure.restrict_eq_zero.mp
    rw [Real.volume_Ioo]
    have hlen : 0 < (t+Θ)-(t+Θ/2) := by
      calc
        0 < Θ/2 := div_pos hΘ (by norm_num)
        _ = (t+Θ)-(t+Θ/2) := by ring
    exact (ENNReal.ofReal_pos.mpr hlen).ne'
  let : NeBot (ae (volume.restrict J)) := ae_neBot.mpr hJμne
  have hplprod : ∀ᵐ z ∂(volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) (4*L))).prod
      (volume.restrict J), 2 ≤ V z := by
    rw [Measure.prod_restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) (4*L)) J,
      ← Measure.volume_eq_prod]
    simpa only [J] using hplateau
  have hgoodTime : ∀ᵐ τ ∂volume.restrict J,
      ∀ᵐ x ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) (4*L)),
        2 ≤ V (x,τ) :=
    ae_prod_swap_sections (α := PParabolic.Space n) (β := ℝ)
      (μ := volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) (4*L)))
      (ν := volume.restrict J) hplprod
  obtain ⟨τ,hτslice,hτJ⟩ :=
    (hgoodTime.and (ae_restrict_mem measurableSet_Ioo)).exists
  exact ⟨τ,hτJ.1,hτJ.2,hτslice⟩


private theorem strict_harnack_infimum {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (V : α → ℝ) (A B corr C2 : ℝ)
    (hC2 : 0 < C2) (hcorr : corr ≤ B) (hlarge : B+2*C2 < A)
    (hest : (A : EReal) ≤ (corr : EReal)+(C2 : EReal)*
      essInf (fun z => (V z : EReal)) μ) :
    (2 : EReal) < essInf (fun z => (V z : EReal)) μ := by
  by_contra hnot
  have hle : essInf (fun z => (V z : EReal)) μ ≤ (2 : EReal) := le_of_not_gt hnot
  have hmul := mul_le_mul_of_nonneg_left hle (EReal.coe_nonneg.mpr hC2.le)
  have hA : (A : EReal) ≤ ((corr+C2*2 : ℝ) : EReal) := by
    rw [EReal.coe_add,EReal.coe_mul]
    exact hest.trans (add_le_add le_rfl hmul)
  have hr := EReal.coe_le_coe_iff.mp hA
  linarith

private theorem source_representatives_eq {n : ℕ} (L : ℝ)
    (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) (8*L)) (-5) 1)
    (u V : PParabolic.Space n × ℝ → ℝ)
    (hu : ContinuousOn u (PParabolic.euclideanBall (8*L) ×ˢ Icc (-5:ℝ) 1))
    (hV : ContinuousOn V ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ 8*L} ×ˢ Icc (-5:ℝ) 1))
    (huShare : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) 1,
      (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (8*L))]
        (P t : PParabolic.Space n → ℝ))
    (hVShare : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) 1,
      (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (8*L))]
        (P t : PParabolic.Space n → ℝ)) :
    ∀ x ∈ PParabolic.euclideanBall (8*L), ∀ t ∈ Icc (-5:ℝ) 1, V (x,t) = u (x,t) := by
  intro x hx t ht
  let t' : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) 1 := ⟨t,ht⟩
  have hAE : (fun x => V (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (8*L))]
      (fun x => u (x,t)) := (hVShare t').trans (huShare t').symm
  have hVC : ContinuousOn (fun x => V (x,t)) (PParabolic.euclideanBall (8*L)) := by
    apply hV.comp (continuousOn_id.prodMk continuousOn_const)
    intro x hx
    change PParabolic.spatialLength x < 8*L at hx
    exact ⟨hx.le,ht⟩
  have hUC : ContinuousOn (fun x => u (x,t)) (PParabolic.euclideanBall (8*L)) := by
    exact hu.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hx => ⟨hx,ht⟩)
  exact Measure.eqOn_open_of_ae_eq hAE (PParabolic.Analysis.isOpen_euclideanBall (8*L)) hVC hUC hx


/-- The Harnack estimate for the continuous penalty source. -/
private theorem reception_degenerate_harnack_source
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val) :
    ∃ C1 C2 : ℝ, 0 < C1 ∧ 0 < C2 ∧
    ∀ (L : ℝ), 4 < L →
    ∃ Astar : ℝ,
      (2*C1*L^p.val)^(1/(p.val-2))+2*C2 < Astar ∧
      (2*C1*L^p.val)^(1/(p.val-2)) < Astar ∧
    ∀ (a : ℝ), 0 ≤ a → ∀ (N : ℕ), 1 ≤ N →
    ∀ (ψ : PParabolic.Space n × ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ PParabolic.euclideanBall (9/8) ×ˢ Icc (-33/8) (-15/8) →
      (∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) →
    ∀ (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (8*L)) (-5) 1),
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall (8*L))
        (PParabolic.Analysis.isBounded_euclideanBall (8*L)) (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp2)
        (by norm_num : (-5:ℝ)<1) 0
        (fun x t z => (N:ℝ)*max (ψ (x,t.val)-z) 0) P →
    ∀ (u : PParabolic.Space n × ℝ → ℝ),
      ContinuousOn u (PParabolic.euclideanBall (8*L) ×ˢ Icc (-5:ℝ) 1) →
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) 1,
        (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (8*L))]
          (P t : PParabolic.Space n → ℝ)) →
    ∃ (V : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      ContinuousOn V ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ 8*L} ×ˢ Icc (-5:ℝ) 1) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) 1,
        (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (8*L))]
          (P t : PParabolic.Space n → ℝ)) ∧
      (∀ x ∈ PParabolic.euclideanBall (8*L), ∀ t ∈ Icc (-5:ℝ) 1, V (x,t)=u (x,t)) ∧
      (PParabolic.IsWeakSupersolutionWith p
        (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) (8*L) ×ˢ Ioo (-5:ℝ) (-1:ℝ)) V G ∧
       (∀ᵐ y ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) (8*L) ×ˢ
         Ioo (-5:ℝ) (-1:ℝ)), 0 ≤ V y) ∧
       MemLp V ∞ (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) (8*L) ×ˢ
         Ioo (-5:ℝ) (-1:ℝ))) ∧
       PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp2)
         (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) (8*L)) (-5) (-1) V G ∧
       ∀ r : ℝ, 0 < r → r < 8*L → ∀ t ∈ Ioo (-5:ℝ) (-1:ℝ),
         MemLp (fun x => V (x,t)) 2 (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) r)) ∧
         Tendsto (fun s => eLpNorm (fun x => V (x,s)-V (x,t)) 2
           (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) r)))
           (𝓝[Ioo (-5:ℝ) (-1:ℝ)] t) (𝓝 0)) ∧
    ∀ t ∈ Icc (-9/2:ℝ) (-3/2),
      let A := (volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) L)).toReal⁻¹ *
        ∫ x in PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) L, u (x,t)
      let S := -1-t
      let Θ := min S (C1*L^p.val*A^(2-p.val))
      A = 0 ∨ (0 < A ∧ 0 < Θ ∧ Θ ≤ S ∧
        (A : EReal) ≤ (((C1*L^p.val/S)^(1/(p.val-2)):ℝ):EReal) +
          (C2:EReal)*essInf (fun z => (u z:EReal))
            (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) (4*L) ×ˢ
              Ioo (t+Θ/2) (t+Θ))) ∧
        (C1*L^p.val/S)^(1/(p.val-2)) ≤ (2*C1*L^p.val)^(1/(p.val-2)) ∧
        (Astar < A → C1*L^p.val*A^(2-p.val) < 1/2 ∧ 1/2 ≤ S ∧
          (2:EReal) < essInf (fun z => (u z:EReal))
            (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) (4*L) ×ˢ
              Ioo (t+Θ/2) (t+Θ))))) := by
  obtain ⟨C1,C2,hC1,hC2,hUse⟩ :=
    PParabolic.Boundary.Internal.original_penalty_weak_harnack_application hn p hp2
  refine ⟨C1,C2,hC1,hC2,?_⟩
  intro L hL
  let B : ℝ := (2*C1*L^p.val)^(1/(p.val-2))
  let Astar : ℝ := B+2*C2+1
  refine ⟨Astar,by dsimp [Astar,B]; linarith,by dsimp [Astar,B]; linarith,?_⟩
  intro a ha N hN ψ hψ hcψ hsψ hψb P hP u hu hshare
  obtain ⟨V,G,hVcont,hVshare,hHdata,hHarnack⟩ :=
    hUse L hL a ha N hN ψ hψ hcψ hsψ hψb P hP
  have hEq := source_representatives_eq L P u V hu hVcont hshare hVshare
  refine ⟨V,G,hVcont,hVshare,hEq,hHdata,?_⟩
  intro t ht
  have hLpos : 0 < L := by linarith
  have hB8 : PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) (8*L) = PParabolic.euclideanBall (8*L) :=
    PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq _
  have hBL : PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) L ⊆ PParabolic.euclideanBall (8*L) := by
    rw [PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq]
    intro x hx
    exact hx.trans (by linarith : L < 8*L)
  have hIntegral : (∫ x in PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) L, V (x,t)) =
      ∫ x in PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) L, u (x,t) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (PParabolic.Regularity.Internal.LocalEnergy.Hot.isOpen_spatialBall (0 : PParabolic.Space n) L).measurableSet] with x hx
    exact hEq x (hBL hx) t ⟨by linarith [ht.1],by linarith [ht.2]⟩
  let A : ℝ := (volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) L)).toReal⁻¹ *
    ∫ x in PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) L, u (x,t)
  let S : ℝ := -1-t
  let Θ : ℝ := min S (C1*L^p.val*A^(2-p.val))
  have hUseT := hHarnack t ht
  have hcase : A = 0 ∨ (0 < A ∧
      (A:EReal) ≤ (((C1*L^p.val/S)^(1/(p.val-2)):ℝ):EReal) +
        (C2:EReal)*essInf (fun z => (V z:EReal))
          (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) (4*L) ×ˢ
            Ioo (t+Θ/2) (t+Θ)))) := by
    simpa only [A,S,Θ,hIntegral] using hUseT
  rcases hcase with hzero | ⟨hApos,hestV⟩
  · exact Or.inl hzero
  · have hS : 1/2 ≤ S := by dsimp [S]; linarith [ht.2]
    have hSpos : 0 < S := by linarith
    have hK : 0 < C1*L^p.val := mul_pos hC1 (Real.rpow_pos_of_pos hLpos _)
    have hThetaPos : 0 < Θ := lt_min hSpos (mul_pos hK (Real.rpow_pos_of_pos hApos _))
    have hThetaS : Θ ≤ S := min_le_left _ _
    have hEqAE : (fun z => (V z:EReal)) =ᵐ[volume.restrict
        (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) (4*L) ×ˢ Ioo (t+Θ/2) (t+Θ))]
        (fun z => (u z:EReal)) := by
      filter_upwards [ae_restrict_mem
        ((PParabolic.Regularity.Internal.LocalEnergy.Hot.isOpen_spatialBall (0 : PParabolic.Space n) (4*L)).prod isOpen_Ioo).measurableSet] with z hz
      have hz8 : z.1 ∈ PParabolic.euclideanBall (8*L) := by
        rw [PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq] at hz
        exact hz.1.trans (by linarith : 4*L < 8*L)
      have hzt : z.2 ∈ Icc (-5:ℝ) 1 := by
        constructor <;> linarith [ht.1,ht.2,hz.2.1,hz.2.2,hThetaPos,hThetaS]
      rw [hEq z.1 hz8 z.2 hzt]
    have hInf : essInf (fun z => (V z:EReal))
        (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) (4*L) ×ˢ Ioo (t+Θ/2) (t+Θ))) =
      essInf (fun z => (u z:EReal))
        (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) (4*L) ×ˢ Ioo (t+Θ/2) (t+Θ))) :=
      le_antisymm (essInf_mono_ae hEqAE.le) (essInf_mono_ae hEqAE.symm.le)
    rw [hInf] at hestV
    have hcorr : (C1*L^p.val/S)^(1/(p.val-2)) ≤ B := by
      have hratio : C1*L^p.val/S ≤ 2*C1*L^p.val := by
        rw [div_le_iff₀ hSpos]
        nlinarith [hK,hS]
      exact Real.rpow_le_rpow (div_nonneg hK.le hSpos.le) hratio
        (one_div_nonneg.mpr (sub_pos.mpr hp2).le)
    refine Or.inr ⟨hApos,hThetaPos,hThetaS,hestV,hcorr,?_⟩
    intro hlarge
    have hlargeB : B+2*C2+1 < A := by simpa only [Astar] using hlarge
    have hroot : (2*(C1*L^p.val))^(1/(p.val-2)) < A := by
      have heq : (2*(C1*L^p.val))^(1/(p.val-2)) = B := by
        dsimp only [B]
        congr 1
        ring
      rw [heq]
      linarith
    have hclock : C1*L^p.val*A^(2-p.val) < 1/2 :=
      PParabolic.Boundary.Internal.LocalEnergy.Degenerate.Reception.degenerate_harnack_clock_lt_half hp2 hK hroot
    have hlarge' : B+2*C2 < A := by linarith [hlargeB]
    exact ⟨hclock,hS,strict_harnack_infimum _ u A B _ C2 hC2 hcorr hlarge' hestV⟩


private theorem exists_source_receiver_persistence
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val) :
    ∃ κ : ℝ, 0 < κ ∧
      (∀ (R s T b0 : ℝ), 0 < R → 0 < b0 → s < T →
    ∀ (v : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p (PParabolic.euclideanBall R ×ˢ Ioo s T) v G →
      PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p
        (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp2) (PParabolic.euclideanBall R) s T v G →
      (∀ E : Set (PParabolic.Space n), IsOpen E → IsCompact (closure E) →
        closure E ⊆ PParabolic.euclideanBall R →
        ∀ t ∈ Ico s T,
          MemLp (fun x => v (x,t)) 2 (volume.restrict E) ∧
          Tendsto (fun τ => eLpNorm (fun x => v (x,τ)-v (x,t)) 2
            (volume.restrict E)) (𝓝[Ico s T] t) (𝓝 0)) →
      (∃ M : ℝ, ∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo s T),
        0 ≤ v z ∧ v z ≤ M) →
      (∀ r : ℝ, 0 < r → r < R →
        ∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall r), b0 ≤ v (x,s)) →
      let stop := min T (s+κ*b0^(2-p.val)*R^p.val)
      (∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall (R/2) ×ˢ Ioo s stop), b0 ≤ v z) ∧
      (∀ t ∈ Ico s T, t ≤ stop →
        ∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall (R/2)), b0 ≤ v (x,t)) ∧
      ∀ z : PParabolic.euclideanBall R ×ˢ Ioo s T,
        z.val ∈ PParabolic.euclideanBall (R/2) ×ˢ Ioo s stop →
        b0 ≤ PParabolic.essLiminf (PParabolic.euclideanBall R ×ˢ Ioo s T) v z) ∧
      ∀ (L : ℝ), 4 < L →
      4 ≤ κ*(2:ℝ)^(2-p.val)*(4*L)^p.val →
      ∀ (a : ℝ), 0 ≤ a → ∀ (N : ℕ), 1 ≤ N →
      ∀ (ψ : PParabolic.Space n × ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ PParabolic.euclideanBall (9/8) ×ˢ Icc (-33/8) (-15/8) →
        (∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) →
      ∀ (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (8*L)) (-5) 1),
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall (8*L))
          (PParabolic.Analysis.isBounded_euclideanBall (8*L)) (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp2)
          (by norm_num : (-5:ℝ)<1) 0
          (fun x t z => (N:ℝ)*max (ψ (x,t.val)-z) 0) P →
      ∀ (u : PParabolic.Space n × ℝ → ℝ),
        ContinuousOn u (PParabolic.euclideanBall (8*L) ×ˢ Icc (-5:ℝ) 1) →
        (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) 1,
          (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (8*L))]
            (P t : PParabolic.Space n → ℝ)) →
      ∀ t ∈ Icc (-9/2:ℝ) (-3/2), ∀ Θ : ℝ, 0 < Θ → Θ ≤ -1-t →
        (2:EReal) < essInf (fun z => (u z:EReal))
          (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) (4*L) ×ˢ
            Ioo (t+Θ/2) (t+Θ))) →
        ∃ τ : ℝ, t+Θ/2 < τ ∧ τ < t+Θ ∧ -1-τ < 7/2 ∧
          (∀ x ∈ PParabolic.euclideanBall (4*L), 2 ≤ u (x,τ) ∧
            Tendsto (fun s : ℝ => u (x,s)) (𝓝[>] τ) (𝓝 (u (x,τ)))) ∧
          (∀ x ∈ PParabolic.euclideanBall (2*L), ∀ s ∈ Icc τ (-1), 2 ≤ u (x,s)) := by
  obtain ⟨κ,hκ,hpersist⟩ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_cold_plateau_persistence_constant n hn p hp2
  refine ⟨κ,hκ,hpersist,?_⟩
  intro L hL hclock a ha N hN ψ hψ hcψ hsψ hψb P hP u hucont hushare t ht Θ hThetaPos hThetaS hInf
  obtain ⟨C1,C2,hC1,hC2,hUse⟩ := PParabolic.Boundary.Internal.original_penalty_weak_harnack_application hn p hp2
  have _ := hC1
  have _ := hC2
  obtain ⟨V,G,hVcont,hVshare,hHdata,_hHarnack⟩ :=
    hUse L hL a ha N hN ψ hψ hcψ hsψ hψb P hP
  rcases hHdata with ⟨hRawFull,hVnonnegFull,hVmem,hPathsFull,_hL2full⟩
  have hEq := source_representatives_eq L P u V hucont hVcont hushare hVshare
  have hplateau : ∀ᵐ z ∂volume.restrict
      (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) (4*L) ×ˢ Ioo (t+Θ/2) (t+Θ)), 2 ≤ V z := by
    filter_upwards [ae_essInf_le (μ := volume.restrict
      (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) (4*L) ×ˢ Ioo (t+Θ/2) (t+Θ)))
      (f := fun z => (u z:EReal)),
      ae_restrict_mem ((PParabolic.Regularity.Internal.LocalEnergy.Hot.isOpen_spatialBall (0 : PParabolic.Space n) (4*L)).prod isOpen_Ioo).measurableSet]
      with z hz hmem
    have hx8 : z.1 ∈ PParabolic.euclideanBall (8*L) := by
      rw [PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq] at hmem
      exact hmem.1.trans (by linarith : 4*L < 8*L)
    have ht8 : z.2 ∈ Icc (-5:ℝ) 1 := by
      constructor <;> linarith [ht.1,ht.2,hmem.2.1,hmem.2.2,hThetaPos,hThetaS]
    have hu2 : (2:EReal) ≤ (u z:EReal) := hInf.le.trans hz
    rw [hEq z.1 hx8 z.2 ht8]
    exact EReal.coe_le_coe_iff.mp hu2
  obtain ⟨τ,hτlower,hτupper,hτslice⟩ :=
    exists_time_slice_of_receiver_plateau L t Θ hThetaPos V hplateau
  have hτfive : -5 < τ := by linarith [ht.1,hτlower]
  have hτminus : τ < -1 := by linarith [hτupper,hThetaS]
  have hτstart : -1-τ < 7/2 := by linarith [ht.1,hτlower]
  have hclocks : 4 ≤ κ*(2:ℝ)^(2-p.val)*(4*L)^p.val := hclock
  let R : ℝ := 4*L
  have hR : 0 < R := by dsimp only [R]; linarith [hL]
  have hstop : min (-1:ℝ) (τ+κ*(2:ℝ)^(2-p.val)*R^p.val) = -1 := by
    apply min_eq_left
    dsimp only [R]
    have hpowpos : 0 ≤ (2:ℝ)^(2-p.val) := Real.rpow_nonneg (by norm_num) _
    have hRpowpos : 0 ≤ (4*L)^p.val := Real.rpow_nonneg (by linarith [hL]) _
    nlinarith [hclocks,hτstart]
  have hB8 : PParabolic.euclideanBall (n := n) (8*L) =
      PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) (8*L) :=
    (PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq (8*L)).symm
  have hB4 : PParabolic.euclideanBall (n := n) (4*L) =
      PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) (4*L) :=
    (PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq (4*L)).symm
  have hDsub : PParabolic.euclideanBall (n := n) R ⊆ PParabolic.euclideanBall (8*L) := by
    intro x hx
    exact hx.trans (by linarith [hL] : R < 8*L)
  have hraw : PParabolic.IsWeakSupersolutionWith p
      (PParabolic.euclideanBall (n := n) R ×ˢ Ioo τ (-1)) V G := by
    have htime : Ioo τ (-1) ⊆ Ioo (-5:ℝ) (-1) := by
      intro s hs
      exact ⟨hτfive.trans hs.1,hs.2⟩
    have hdomain : PParabolic.euclideanBall (n := n) R ×ˢ Ioo τ (-1) ⊆
        PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) (8*L) ×ˢ Ioo (-5:ℝ) (-1) := by
      rw [← hB8]
      exact Set.prod_mono (by simpa only [R] using hDsub) htime
    have hopen : IsOpen (PParabolic.euclideanBall (n := n) R ×ˢ Ioo τ (-1)) :=
      (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
    have hraw' := hRawFull.restrict_open hdomain hopen
    simpa only [R] using hraw'
  have hpaths : PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p
      (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp2) (PParabolic.euclideanBall (n := n) R) τ (-1) V G := by
    intro E hEopen hEb hEc hED s c hτs hsc hcS
    have hE8 : closure E ⊆ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) (8*L) := by
      intro x hx
      have hx8 := hDsub (hED hx)
      simpa only [hB8] using hx8
    exact hPathsFull E hEopen hEb hEc hE8 s c
      (lt_trans hτfive hτs) hsc hcS
  have hL2 : ∀ E : Set (PParabolic.Space n), IsOpen E → IsCompact (closure E) →
      closure E ⊆ PParabolic.euclideanBall (n := n) R →
      ∀ s ∈ Ico τ (-1),
        MemLp (fun x => V (x,s)) 2 (volume.restrict E) ∧
        Tendsto (fun q => eLpNorm (fun x => V (x,q)-V (x,s)) 2
          (volume.restrict E)) (𝓝[Ico τ (-1)] s) (𝓝 0) := by
    exact PParabolic.Regularity.Internal.LocalEnergy.localL2Path_of_shared_hpath P V (by simpa only [R] using hDsub)
      (le_of_lt hτfive) (by norm_num : (-1:ℝ) ≤ 1)
      (fun q => by
        filter_upwards [hVshare q] with x hx
        exact hx.symm)
  obtain ⟨Mbound,hMbound0,hMbound⟩ :=
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.exists_ae_bound_of_memLp_top hVmem
  have hrange : ∀ᵐ z ∂volume.restrict
      (PParabolic.euclideanBall (n := n) R ×ˢ Ioo τ (-1)),
        0 ≤ V z ∧ V z ≤ Mbound := by
    have hdomain : PParabolic.euclideanBall (n := n) R ×ˢ Ioo τ (-1) ⊆
        PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) (8*L) ×ˢ Ioo (-5:ℝ) (-1) := by
      rw [← hB8]
      exact Set.prod_mono (by simpa only [R] using hDsub)
        (fun s hs => ⟨hτfive.trans hs.1,hs.2⟩)
    have hnon : ∀ᵐ z ∂volume.restrict
        (PParabolic.euclideanBall (n := n) R ×ˢ Ioo τ (-1)), 0 ≤ V z :=
      ae_mono (Measure.restrict_mono hdomain le_rfl) hVnonnegFull
    have hup : ∀ᵐ z ∂volume.restrict
        (PParabolic.euclideanBall (n := n) R ×ˢ Ioo τ (-1)), ‖V z‖ ≤ Mbound :=
      ae_mono (Measure.restrict_mono hdomain le_rfl) hMbound
    filter_upwards [hnon,hup] with z hz hm
    exact ⟨hz,(le_abs_self (V z)).trans hm⟩
  have hinit : ∀ r : ℝ, 0 < r → r < R →
      ∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall (n := n) r), 2 ≤ V (x,τ) := by
    intro r hr hrR
    have hsub : PParabolic.euclideanBall (n := n) r ⊆ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) (4*L) := by
      rw [← hB4]
      exact fun x hx => hx.trans hrR
    exact ae_mono (Measure.restrict_mono hsub le_rfl) hτslice
  have hpersistResult := hpersist R τ (-1) 2 hR (by norm_num) hτminus V G
    hraw hpaths hL2 ⟨Mbound,hrange⟩ hinit
  rcases hpersistResult with ⟨_hspaceTime,_hslices,hcanonical⟩

  have hτin : τ ∈ Icc (-5:ℝ) 1 := ⟨hτfive.le,by linarith [hτminus]⟩
  have hB4sub : PParabolic.euclideanBall (n := n) (4*L) ⊆ PParabolic.euclideanBall (8*L) := by
    intro x hx
    exact hx.trans (by linarith : 4*L < 8*L)
  have hτU : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (4*L)), 2 ≤ u (x,τ) := by
    have hs : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (4*L)), 2 ≤ V (x,τ) := by
      simpa only [hB4] using hτslice
    filter_upwards [hs,ae_restrict_mem (PParabolic.Analysis.isOpen_euclideanBall (n := n) (4*L)).measurableSet] with x hx hx4
    simpa only [hEq x (hB4sub hx4) τ hτin] using hx
  have hτUcont : ContinuousOn (fun x => -u (x,τ)) (PParabolic.euclideanBall (n := n) (4*L)) := by
    apply (hucont.neg).comp (continuousOn_id.prodMk continuousOn_const)
    exact fun x hx => ⟨hB4sub hx,hτin⟩
  have hτUpoint : ∀ x ∈ PParabolic.euclideanBall (n := n) (4*L), 2 ≤ u (x,τ) := by
    have hn : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (4*L)), -u (x,τ) ≤ -2 :=
      hτU.mono fun _ hx => by linarith
    have hp := PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.le_on_open_of_ae
      (PParabolic.Analysis.isOpen_euclideanBall (n := n) (4*L)) hτUcont hn
    intro x hx
    linarith [hp x hx]
  have htrace (x : PParabolic.Space n) (hx : x ∈ PParabolic.euclideanBall (4*L)) :
      Tendsto (fun s : ℝ => u (x,s)) (𝓝[>] τ) (𝓝 (u (x,τ))) := by
    have hopen : IsOpen (PParabolic.euclideanBall (n := n) (8*L) ×ˢ Ioo (-5:ℝ) 1) :=
      (PParabolic.Analysis.isOpen_euclideanBall _).prod isOpen_Ioo
    have hcontOpen : ContinuousOn u (PParabolic.euclideanBall (n := n) (8*L) ×ˢ Ioo (-5:ℝ) 1) := by
      apply hucont.mono
      intro y hy
      exact ⟨hy.1,hy.2.1.le,hy.2.2.le⟩
    have hpoint : (x,τ) ∈ PParabolic.euclideanBall (8*L) ×ˢ Ioo (-5:ℝ) 1 :=
      ⟨hB4sub hx,hτfive,by linarith [hτminus]⟩
    have hcont := (hcontOpen (x,τ) hpoint).continuousAt (hopen.mem_nhds hpoint)
    exact ((hcont.comp (continuous_const.prodMk continuous_id).continuousAt).tendsto).mono_left nhdsWithin_le_nhds
  have hpoint : ∀ x ∈ PParabolic.euclideanBall (n := n) (2*L), ∀ s ∈ Ioo τ (-1), 2 ≤ u (x,s) := by
    intro x hx s hs
    have hxr : x ∈ PParabolic.euclideanBall (n := n) R := by
      change PParabolic.spatialLength x < 4*L
      change PParabolic.spatialLength x < 2*L at hx
      linarith
    let y : PParabolic.euclideanBall (n := n) R ×ˢ Ioo τ (-1) := ⟨(x,s),hxr,hs⟩
    have hrec : y.val ∈ PParabolic.euclideanBall (n := n) (R/2) ×ˢ Ioo τ
        (min (-1:ℝ) (τ+κ*(2:ℝ)^(2-p.val)*R^p.val)) := by
      rw [hstop,show R/2=2*L by dsimp [R]; ring]
      exact ⟨hx,hs⟩
    have hh := hcanonical y hrec
    have hopen : IsOpen (PParabolic.euclideanBall (n := n) R ×ˢ Ioo τ (-1)) :=
      (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
    have hVc : ContinuousOn V (PParabolic.euclideanBall (n := n) R ×ˢ Ioo τ (-1)) := by
      apply hVcont.mono
      intro z hz
      have hz8 := hDsub hz.1
      change PParabolic.spatialLength z.1 < 8*L at hz8
      exact ⟨hz8.le,⟨by linarith [hτfive,hz.2.1],by linarith [hz.2.2]⟩⟩
    rw [PParabolic.Analysis.LocalEnergy.Singular.Lower.essLiminf_eq_of_continuousAt _ hopen V y
      ((hVc y.val y.property).continuousAt (hopen.mem_nhds y.property))] at hh
    have huEq := hEq x (hDsub hxr) s ⟨by linarith [hτfive,hs.1],by linarith [hs.2]⟩
    rw [huEq] at hh
    exact EReal.coe_le_coe_iff.mp hh
  have hend : ∀ x ∈ PParabolic.euclideanBall (n := n) (2*L), 2 ≤ u (x,-1) := by
    intro x hx
    by_contra hnot
    have hsmall : u (x,-1) < 2 := lt_of_not_ge hnot
    have hopen : IsOpen (PParabolic.euclideanBall (n := n) (8*L) ×ˢ Ioo (-5:ℝ) 1) :=
      (PParabolic.Analysis.isOpen_euclideanBall _).prod isOpen_Ioo
    have hcontOpen : ContinuousOn u (PParabolic.euclideanBall (n := n) (8*L) ×ˢ Ioo (-5:ℝ) 1) := by
      apply hucont.mono
      intro y hy
      exact ⟨hy.1,hy.2.1.le,hy.2.2.le⟩
    have hx8 : x ∈ PParabolic.euclideanBall (n := n) (8*L) :=
      hx.trans (by linarith [hL] : 2*L < 8*L)
    have hy : (x,-1) ∈ PParabolic.euclideanBall (8*L) ×ˢ Ioo (-5:ℝ) 1 := ⟨hx8,by norm_num⟩
    have hc := (hcontOpen (x,-1) hy).continuousAt (hopen.mem_nhds hy)
    have hsection : ContinuousAt (fun s : ℝ => u (x,s)) (-1) :=
      hc.comp (continuous_const.prodMk continuous_id).continuousAt
    have hnear : ∀ᶠ s in 𝓝 (-1), u (x,s) < 2 := hsection.eventually (Iio_mem_nhds hsmall)
    obtain ⟨ε,hε,hball⟩ := Metric.nhds_basis_ball.mem_iff.mp hnear
    let q : ℝ := max τ (-1-ε/2)/2 + (-1)/2
    have hmaxlt : max τ (-1-ε/2) < -1 := max_lt_iff.mpr ⟨hτminus,by linarith⟩
    have hqleft : τ < q := by dsimp [q]; linarith [le_max_left τ (-1-ε/2)]
    have hqright : q < -1 := by dsimp [q]; linarith
    have hqball : q ∈ Metric.ball (-1) ε := by
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]
      dsimp [q]
      constructor <;> linarith [le_max_right τ (-1-ε/2)]
    exact (not_lt_of_ge (hpoint x hx q ⟨hqleft,hqright⟩)) (hball hqball)
  refine ⟨τ,hτlower,hτupper,hτstart,?_,?_⟩
  · intro x hx
    exact ⟨hτUpoint x hx,htrace x hx⟩
  · intro x hx s hs
    rcases eq_or_lt_of_le hs.1 with hτ | hτ
    · subst s
      exact hτUpoint x (hx.trans (by linarith [hL] : 2*L < 4*L))
    · rcases eq_or_lt_of_le hs.2 with hs1 | hs1
      · subst s
        exact hend x hx
      · exact hpoint x hx s ⟨hτ,hs1⟩


/-- Complete Step 2 composition on the original normalized penalty source. -/
private theorem reception_step2_degenerate_full_source
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val) :
    ∃ κ L C1 C2 Astar C : ℝ, 0 < κ ∧
      (∀ (R s T b0 : ℝ), 0 < R → 0 < b0 → s < T →
    ∀ (v : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p (PParabolic.euclideanBall R ×ˢ Ioo s T) v G →
      PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p
        (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp2) (PParabolic.euclideanBall R) s T v G →
      (∀ E : Set (PParabolic.Space n), IsOpen E → IsCompact (closure E) →
        closure E ⊆ PParabolic.euclideanBall R →
        ∀ t ∈ Ico s T,
          MemLp (fun x => v (x,t)) 2 (volume.restrict E) ∧
          Tendsto (fun τ => eLpNorm (fun x => v (x,τ)-v (x,t)) 2
            (volume.restrict E)) (𝓝[Ico s T] t) (𝓝 0)) →
      (∃ M : ℝ, ∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo s T),
        0 ≤ v z ∧ v z ≤ M) →
      (∀ r : ℝ, 0 < r → r < R →
        ∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall r), b0 ≤ v (x,s)) →
      let stop := min T (s+κ*b0^(2-p.val)*R^p.val)
      (∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall (R/2) ×ˢ Ioo s stop), b0 ≤ v z) ∧
      (∀ t ∈ Ico s T, t ≤ stop →
        ∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall (R/2)), b0 ≤ v (x,t)) ∧
      ∀ z : PParabolic.euclideanBall R ×ˢ Ioo s T,
        z.val ∈ PParabolic.euclideanBall (R/2) ×ˢ Ioo s stop →
        b0 ≤ PParabolic.essLiminf (PParabolic.euclideanBall R ×ˢ Ioo s T) v z) ∧ 4 < L ∧
      4 ≤ κ*(2:ℝ)^(2-p.val)*(4*L)^p.val ∧ 2 ≤ κ*(2*L)^p.val ∧
      0 < C1 ∧ 0 < C2 ∧
      (2*C1*L^p.val)^(1/(p.val-2))+2*C2 < Astar ∧
      (2*C1*L^p.val)^(1/(p.val-2)) < Astar ∧ 0 < C ∧
    ∀ (a : ℝ), 0 ≤ a → ∀ (N : ℕ), 1 ≤ N →
    ∀ (ψ : PParabolic.Space n × ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ PParabolic.euclideanBall (9/8) ×ˢ Icc (-33/8) (-15/8) →
      (∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) →
    ∀ (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (8*L)) (-5) 1),
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall (8*L))
        (PParabolic.Analysis.isBounded_euclideanBall (8*L)) (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp2)
        (by norm_num : (-5:ℝ)<1) 0
        (fun x t z => (N:ℝ)*max (ψ (x,t.val)-z) 0) P →
    ∀ (u : PParabolic.Space n × ℝ → ℝ),
      ContinuousOn u (PParabolic.euclideanBall (8*L) ×ˢ Icc (-5:ℝ) 1) →
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) 1,
        (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (8*L))]
          (P t : PParabolic.Space n → ℝ)) →
    ∃ V : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn V ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ 8*L} ×ˢ Icc (-5:ℝ) 1) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) 1,
        (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (8*L))]
          (P t : PParabolic.Space n → ℝ)) ∧
      (∀ x ∈ PParabolic.euclideanBall (8*L), ∀ t ∈ Icc (-5:ℝ) 1, V (x,t)=u (x,t)) ∧
      (∀ t ∈ Icc (-9/2:ℝ) (-3/2),
        let A := (volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) L)).toReal⁻¹ *
          ∫ x in PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) L, u (x,t)
        let S := -1-t
        let Θ := min S (C1*L^p.val*A^(2-p.val))
        (A = 0 ∨ (0 < A ∧ 0 < Θ ∧ Θ ≤ S ∧
          (A : EReal) ≤ (((C1*L^p.val/S)^(1/(p.val-2)):ℝ):EReal) +
            (C2:EReal)*essInf (fun z => (u z:EReal))
              (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) (4*L) ×ˢ
                Ioo (t+Θ/2) (t+Θ))) ∧
          (C1*L^p.val/S)^(1/(p.val-2)) ≤ (2*C1*L^p.val)^(1/(p.val-2)) ∧
          (Astar < A → C1*L^p.val*A^(2-p.val) < 1/2 ∧ 1/2 ≤ S ∧
            (2:EReal) < essInf (fun z => (u z:EReal))
              (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) (4*L) ×ˢ
                Ioo (t+Θ/2) (t+Θ)))))) ∧
        (Astar < A → ∃ τ : ℝ, t+Θ/2 < τ ∧ τ < t+Θ ∧ -1-τ < 7/2 ∧
          (∀ x ∈ PParabolic.euclideanBall (4*L), 2 ≤ u (x,τ) ∧
            Tendsto (fun s : ℝ => u (x,s)) (𝓝[>] τ) (𝓝 (u (x,τ)))) ∧
          (∀ x ∈ PParabolic.euclideanBall (2*L), ∀ s ∈ Icc τ (-1), 2 ≤ u (x,s)))) ∧
      (sInf ((fun x : PParabolic.Space n => u (x,-1)) '' PParabolic.euclideanBall (2*L)) ≤ 1 →
        ∀ t ∈ Icc (-9/2:ℝ) (-3/2),
          (∫ x in PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) L, u (x,t)) ≤ C) := by
  obtain ⟨κ,hκ,hprovider,hpersist⟩ := exists_source_receiver_persistence n hn p hp2
  obtain ⟨C1,C2,hC1,hC2,hHarnack⟩ := reception_degenerate_harnack_source hn p hp2
  let L : ℝ := max 5 (2/κ)
  have hL5 : 5 ≤ L := le_max_left _ _
  have hL : 4 < L := by linarith
  have hκL : 2 ≤ κ*L := by
    have hdiv : 2/κ ≤ L := le_max_right _ _
    have hmul : 2 ≤ L*κ := (div_le_iff₀ hκ).mp hdiv
    nlinarith only [hmul]
  have hpow : 2*L ≤ (2*L)^p.val := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by linarith : (1:ℝ) ≤ 2*L)
        (by linarith : (1:ℝ) ≤ p.val)
  have hclock2 : 2 ≤ κ*(2*L)^p.val := by
    have hh := mul_le_mul_of_nonneg_left hpow hκ.le
    nlinarith only [hκL,hh]
  have hfactor : (2:ℝ)^(2-p.val)*(4*L)^p.val = 4*(2*L)^p.val := by
    rw [show (4:ℝ)*L = 2*(2*L) by ring,
      Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity : (0:ℝ) ≤ 2*L)]
    have hadd : (2:ℝ)^(2-p.val)*(2:ℝ)^p.val = 4 := by
      rw [← Real.rpow_add (by norm_num : (0:ℝ)<2),show 2-p.val+p.val=2 by ring]
      norm_num
    rw [show (2:ℝ)^(2-p.val)*((2:ℝ)^p.val*(2*L)^p.val) =
      ((2:ℝ)^(2-p.val)*(2:ℝ)^p.val)*(2*L)^p.val by ring,hadd]
  have hclock1 : 4 ≤ κ*(2:ℝ)^(2-p.val)*(4*L)^p.val := by
    calc
      4 ≤ κ*(4*(2*L)^p.val) := by nlinarith only [hclock2]
      _ = κ*((2:ℝ)^(2-p.val)*(4*L)^p.val) := by rw [hfactor]
      _ = κ*(2:ℝ)^(2-p.val)*(4*L)^p.val := by ring
  obtain ⟨Astar,hAstar1,hAstar2,hsource⟩ := hHarnack L hL
  let volumeL : ℝ := (volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) L)).toReal
  let C : ℝ := Astar*volumeL
  have hLpos : 0 < L := by linarith
  have hvol : 0 < volumeL := by
    dsimp [volumeL]
    rw [PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq]
    exact ENNReal.toReal_pos (PParabolic.Regularity.LocalEnergy.Moser.volume_euclideanBall_pos hLpos).ne'
      (PParabolic.Regularity.Internal.LocalEnergy.Moser.volume_euclideanBall_lt_top L).ne
  have hBpos : 0 < (2*C1*L^p.val)^(1/(p.val-2)) :=
    Real.rpow_pos_of_pos (mul_pos (mul_pos (by norm_num) hC1)
      (Real.rpow_pos_of_pos hLpos _)) _
  have hAstar : 0 < Astar := hBpos.trans hAstar2
  have hC : 0 < C := mul_pos hAstar hvol
  refine ⟨κ,L,C1,C2,Astar,C,hκ,hprovider,hL,hclock1,hclock2,hC1,hC2,hAstar1,hAstar2,hC,?_⟩
  intro a ha N hN ψ hψ hcψ hsψ hψb P hP u hu hshare
  obtain ⟨V,G,hVcont,hVshare,hEq,_hdata,hest⟩ :=
    hsource a ha N hN ψ hψ hcψ hsψ hψb P hP u hu hshare
  have hStep (t : ℝ) (ht : t ∈ Icc (-9/2:ℝ) (-3/2)) :
      let A := volumeL⁻¹ * ∫ x in PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) L, u (x,t)
      let S := -1-t
      let Θ := min S (C1*L^p.val*A^(2-p.val))
      (A = 0 ∨ (0 < A ∧ 0 < Θ ∧ Θ ≤ S ∧
        (A:EReal) ≤ (((C1*L^p.val/S)^(1/(p.val-2)):ℝ):EReal) +
          (C2:EReal)*essInf (fun z => (u z:EReal))
            (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) (4*L) ×ˢ Ioo (t+Θ/2) (t+Θ))) ∧
        (C1*L^p.val/S)^(1/(p.val-2)) ≤ (2*C1*L^p.val)^(1/(p.val-2)) ∧
        (Astar < A → C1*L^p.val*A^(2-p.val) < 1/2 ∧ 1/2 ≤ S ∧
          (2:EReal) < essInf (fun z => (u z:EReal))
            (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) (4*L) ×ˢ Ioo (t+Θ/2) (t+Θ)))))) ∧
      (Astar < A → ∃ τ : ℝ, t+Θ/2 < τ ∧ τ < t+Θ ∧ -1-τ < 7/2 ∧
        (∀ x ∈ PParabolic.euclideanBall (4*L), 2 ≤ u (x,τ) ∧
          Tendsto (fun s : ℝ => u (x,s)) (𝓝[>] τ) (𝓝 (u (x,τ)))) ∧
        (∀ x ∈ PParabolic.euclideanBall (2*L), ∀ s ∈ Icc τ (-1), 2 ≤ u (x,s))) := by
    dsimp only
    have hcase := hest t ht
    change _ at hcase
    refine ⟨hcase,?_⟩
    intro hlarge
    rcases hcase with hzero | ⟨hApos,hΘpos,hΘS,_hineq,_hcorr,hImp⟩
    · have : (0:ℝ) < Astar := hAstar
      rw [hzero] at hlarge
      linarith
    · obtain ⟨_hshort,_hS,hInf⟩ := hImp hlarge
      exact hpersist L hL hclock1 a ha N hN ψ hψ hcψ hsψ hψb P hP u hu hshare
        t ht _ hΘpos hΘS hInf
  refine ⟨V,hVcont,hVshare,hEq,?_,?_⟩
  · intro t ht
    simpa only [volumeL] using hStep t ht
  · intro hsmall
    have hreceiver : ∃ x ∈ PParabolic.euclideanBall (2*L), u (x,-1) < 2 := by
      by_contra hnot
      push Not at hnot
      have hcenter : (0 : PParabolic.Space n) ∈ PParabolic.euclideanBall (2*L) := by
        change PParabolic.spatialLength (0 : PParabolic.Space n) < 2*L
        simp [PParabolic.Analysis.spatialLength_eq_norm]
        linarith [hL]
      have hnonempty : ((fun x : PParabolic.Space n => u (x,-1)) '' PParabolic.euclideanBall (2*L)).Nonempty :=
        ⟨u (0,-1),⟨0,hcenter,rfl⟩⟩
      have hlower : 2 ≤ sInf ((fun x : PParabolic.Space n => u (x,-1)) '' PParabolic.euclideanBall (2*L)) := by
        apply le_csInf hnonempty
        rintro y ⟨x,hx,rfl⟩
        exact hnot x hx
      linarith
    intro t ht
    let I : ℝ := ∫ x in PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) L, u (x,t)
    let A : ℝ := volumeL⁻¹*I
    have hAle : A ≤ Astar := by
      by_contra hnot
      have hlarge : Astar < A := lt_of_not_ge hnot
      have hstep := hStep t ht
      have hprop := hstep.2 hlarge
      obtain ⟨τ,_hτlo,_hτhi,_hτtime,_htrace,hplateau⟩ := hprop
      obtain ⟨x,hx,hxsmall⟩ := hreceiver
      have hmin : min (-1-t) (C1*L^p.val*A^(2-p.val)) ≤ -1-t := min_le_left _ _
      have hτminus : τ ≤ -1 := by
        change τ < t + min (-1-t) (C1*L^p.val*A^(2-p.val)) at _hτhi
        linarith
      have hhigh := hplateau x hx (-1) ⟨hτminus,le_rfl⟩
      linarith
    have hidentity : I = volumeL*(volumeL⁻¹*I) := by
      calc
        I = (volumeL*volumeL⁻¹)*I := by rw [mul_inv_cancel₀ hvol.ne',one_mul]
        _ = volumeL*(volumeL⁻¹*I) := by ring
    calc
      (∫ x in PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) L, u (x,t)) = I := rfl
      _ = volumeL*(volumeL⁻¹*I) := hidentity
      _ ≤ volumeL*Astar := mul_le_mul_of_nonneg_left hAle hvol.le
      _ = C := by dsimp [C]; ring


private theorem reception_fixed_support_interior {n : ℕ} :
    interior ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ (9/8:ℝ)} ×ˢ
      Icc (-33/8:ℝ) (-15/8)) =
      PParabolic.euclideanBall (9/8) ×ˢ Ioo (-33/8:ℝ) (-15/8) := by
  rw [interior_prod_eq, interior_Icc]
  congr 1
  let e : PParabolic.Space n ≃ₜ PParabolic.HilbertVec n := (PParabolic.HilbertVec.continuousLinearEquivVec n).symm.toHomeomorph
  have he : {x : PParabolic.Space n | PParabolic.spatialLength x ≤ (9/8:ℝ)} =
      e ⁻¹' Metric.closedBall (0 : PParabolic.HilbertVec n) (9/8) := by
    ext x
    change PParabolic.spatialLength x ≤ (9/8:ℝ) ↔ dist (e x) 0 ≤ (9/8:ℝ)
    rw [dist_zero_right,PParabolic.Analysis.spatialLength_eq_norm]
    rfl
  rw [he, ← Homeomorph.preimage_interior, interior_closedBall _ (by norm_num : (9/8:ℝ) ≠ 0)]
  ext x
  change dist (e x) 0 < (9/8:ℝ) ↔ PParabolic.spatialLength x < (9/8:ℝ)
  rw [dist_zero_right,PParabolic.Analysis.spatialLength_eq_norm]
  rfl

private theorem reception_harnack_correction_bound
    (p : PParabolic.Exponent) (hp2 : 2 < p.val) (C1 L S : ℝ)
    (hC1 : 0 < C1) (hL : 4 < L) (hS : 1/2 ≤ S) :
    (C1*L^p.val/S)^(1/(p.val-2)) ≤ (2*C1*L^p.val)^(1/(p.val-2)) := by
  have hLpos : 0 < L := by linarith
  have hSpos : 0 < S := by linarith
  have hK : 0 < C1*L^p.val := mul_pos hC1 (Real.rpow_pos_of_pos hLpos _)
  have hratio : C1*L^p.val/S ≤ 2*C1*L^p.val := by
    rw [div_le_iff₀ hSpos]
    nlinarith [hK,hS]
  exact Real.rpow_le_rpow (div_nonneg hK.le hSpos.le) hratio
    (one_div_nonneg.mpr (sub_pos.mpr hp2).le)

private theorem reception_zero_harnack_estimate {n : ℕ}
    (u : PParabolic.Space n × ℝ → ℝ) (L t Θ corr C2 : ℝ) (hΘ : Θ = 0) (hC2 : 0 < C2) :
    (0:EReal) ≤ (corr:EReal) + (C2:EReal)*essInf (fun z => (u z:EReal))
      (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) (4*L) ×ˢ Ioo (t+Θ/2) (t+Θ))) := by
  have hempty : Ioo (t+Θ/2) (t+Θ) = ∅ := by rw [hΘ]; simp
  rw [hempty, Set.prod_empty, Measure.restrict_empty, essInf_measure_zero,
    EReal.coe_mul_top_of_pos hC2, EReal.coe_add_top]
  exact le_top

theorem _root_.PParabolic.Boundary.Internal.Reception.Degenerate.reception_step2_degenerate_neighborhood_source
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val) :
    ∃ κ L C1 C2 Astar C : ℝ, 0 < κ ∧
      (∀ (R s T b0 : ℝ), 0 < R → 0 < b0 → s < T →
    ∀ (v : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p (PParabolic.euclideanBall R ×ˢ Ioo s T) v G →
      PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p
        (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp2) (PParabolic.euclideanBall R) s T v G →
      (∀ E : Set (PParabolic.Space n), IsOpen E → IsCompact (closure E) →
        closure E ⊆ PParabolic.euclideanBall R →
        ∀ t ∈ Ico s T,
          MemLp (fun x => v (x,t)) 2 (volume.restrict E) ∧
          Tendsto (fun τ => eLpNorm (fun x => v (x,τ)-v (x,t)) 2
            (volume.restrict E)) (𝓝[Ico s T] t) (𝓝 0)) →
      (∃ M : ℝ, ∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo s T),
        0 ≤ v z ∧ v z ≤ M) →
      (∀ r : ℝ, 0 < r → r < R →
        ∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall r), b0 ≤ v (x,s)) →
      let stop := min T (s+κ*b0^(2-p.val)*R^p.val)
      (∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall (R/2) ×ˢ Ioo s stop), b0 ≤ v z) ∧
      (∀ t ∈ Ico s T, t ≤ stop →
        ∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall (R/2)), b0 ≤ v (x,t)) ∧
      ∀ z : PParabolic.euclideanBall R ×ˢ Ioo s T,
        z.val ∈ PParabolic.euclideanBall (R/2) ×ˢ Ioo s stop →
        b0 ≤ PParabolic.essLiminf (PParabolic.euclideanBall R ×ˢ Ioo s T) v z) ∧ 4 < L ∧
      4 ≤ κ*(2:ℝ)^(2-p.val)*(4*L)^p.val ∧ 2 ≤ κ*(2*L)^p.val ∧
      0 < C1 ∧ 0 < C2 ∧
      (2*C1*L^p.val)^(1/(p.val-2))+2*C2 < Astar ∧
      (2*C1*L^p.val)^(1/(p.val-2)) < Astar ∧ 0 < C ∧
    ∀ (a : ℝ), 0 ≤ a → ∀ (N : ℕ), 1 ≤ N →
    ∀ (ψ : PParabolic.Space n × ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) ψ →
    ∀ (F : Set (PParabolic.Space n × ℝ)), IsCompact F →
      F ⊆ interior ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ (9/8:ℝ)} ×ˢ
        Icc (-33/8:ℝ) (-15/8)) →
      tsupport ψ ⊆ F →
      (∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) →
    ∀ (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (8*L)) (-5) 1),
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall (8*L))
        (PParabolic.Analysis.isBounded_euclideanBall (8*L)) (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp2)
        (by norm_num : (-5:ℝ)<1) 0
        (fun x t z => (N:ℝ)*max (ψ (x,t.val)-z) 0) P →
    ∀ (u : PParabolic.Space n × ℝ → ℝ),
      ContinuousOn u (PParabolic.euclideanBall (8*L) ×ˢ Icc (-5:ℝ) 1) →
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) 1,
        (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (8*L))]
          (P t : PParabolic.Space n → ℝ)) →
    ∃ V : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn V ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ 8*L} ×ˢ Icc (-5:ℝ) 1) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) 1,
        (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (8*L))]
          (P t : PParabolic.Space n → ℝ)) ∧
      (∀ x ∈ PParabolic.euclideanBall (8*L), ∀ t ∈ Icc (-5:ℝ) 1, V (x,t)=u (x,t)) ∧
      (∀ t ∈ Icc (-9/2:ℝ) (-3/2),
        let A := (volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) L)).toReal⁻¹ *
          ∫ x in PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) L, u (x,t)
        let S := -1-t
        let Θ := min S (C1*L^p.val*A^(2-p.val))
        (A:EReal) ≤ (((C1*L^p.val/S)^(1/(p.val-2)):ℝ):EReal) +
          (C2:EReal)*essInf (fun z => (u z:EReal))
            (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) (4*L) ×ˢ Ioo (t+Θ/2) (t+Θ))) ∧
        (C1*L^p.val/S)^(1/(p.val-2)) ≤ (2*C1*L^p.val)^(1/(p.val-2))) ∧
      (∀ t ∈ Icc (-9/2:ℝ) (-3/2),
        let A := (volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) L)).toReal⁻¹ *
          ∫ x in PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) L, u (x,t)
        let S := -1-t
        let Θ := min S (C1*L^p.val*A^(2-p.val))
        (A = 0 ∨ (0 < A ∧ 0 < Θ ∧ Θ ≤ S ∧
          (A : EReal) ≤ (((C1*L^p.val/S)^(1/(p.val-2)):ℝ):EReal) +
            (C2:EReal)*essInf (fun z => (u z:EReal))
              (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) (4*L) ×ˢ
                Ioo (t+Θ/2) (t+Θ))) ∧
          (C1*L^p.val/S)^(1/(p.val-2)) ≤ (2*C1*L^p.val)^(1/(p.val-2)) ∧
          (Astar < A → C1*L^p.val*A^(2-p.val) < 1/2 ∧ 1/2 ≤ S ∧
            (2:EReal) < essInf (fun z => (u z:EReal))
              (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) (4*L) ×ˢ
                Ioo (t+Θ/2) (t+Θ)))))) ∧
        (Astar < A → ∃ τ : ℝ, t+Θ/2 < τ ∧ τ < t+Θ ∧ -1-τ < 7/2 ∧
          (∀ x ∈ PParabolic.euclideanBall (4*L), 2 ≤ u (x,τ) ∧
            Tendsto (fun s : ℝ => u (x,s)) (𝓝[>] τ) (𝓝 (u (x,τ)))) ∧
          (∀ x ∈ PParabolic.euclideanBall (2*L), ∀ s ∈ Icc τ (-1), 2 ≤ u (x,s)))) ∧
      (sInf ((fun x : PParabolic.Space n => u (x,-1)) '' PParabolic.euclideanBall (2*L)) ≤ 1 →
        ∀ t ∈ Icc (-9/2:ℝ) (-3/2),
          (∫ x in PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) L, u (x,t)) ≤ C) := by
  obtain ⟨κ,L,C1,C2,Astar,C,hκ,hprovider,hL,hclock1,hclock2,hC1,hC2,hAstar1,hAstar2,hC,hmain⟩ :=
    Wiener.Reception.Degenerate.reception_step2_degenerate_full_source n hn p hp2
  refine ⟨κ,L,C1,C2,Astar,C,hκ,hprovider,hL,hclock1,hclock2,hC1,hC2,hAstar1,hAstar2,hC,?_⟩
  intro a ha N hN ψ hψ F hF hFinterior hψF hψb P hP u hu hshare
  have hcψ : HasCompactSupport ψ := hF.of_isClosed_subset (isClosed_tsupport ψ) hψF
  have hFopen : F ⊆ PParabolic.euclideanBall (9/8) ×ˢ Ioo (-33/8) (-15/8) := by
    simpa only [Wiener.Reception.Degenerate.reception_fixed_support_interior] using hFinterior
  have hsψ : tsupport ψ ⊆ PParabolic.euclideanBall (9/8) ×ˢ Icc (-33/8) (-15/8) := by
    intro y hy
    have h := hFopen (hψF hy)
    exact ⟨h.1,h.2.1.le,h.2.2.le⟩
  obtain ⟨V,hVc,hVs,hEq,hsteps,hbound⟩ := hmain a ha N hN ψ hψ hcψ hsψ hψb P hP u hu hshare
  refine ⟨V,hVc,hVs,hEq,?_,hsteps,hbound⟩
  intro t ht
  dsimp only
  have hS : (1/2:ℝ) ≤ -1-t := by linarith [ht.2]
  have hcorr := Wiener.Reception.Degenerate.reception_harnack_correction_bound p hp2 C1 L (-1-t) hC1 hL hS
  have hstep := hsteps t ht
  rcases hstep.1 with hzero | ⟨_hpos,_hθpos,_hθS,hest,_hcorr,_hlarge⟩
  · have hzero' : (volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) L)).toReal⁻¹ *
        (∫ x in PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) L, u (x,t)) = 0 := hzero
    have hexp : 2-p.val ≠ 0 := by linarith [hp2]
    have hθ0 : min (-1-t) (C1*L^p.val*
        ((volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) L)).toReal⁻¹ *
          ∫ x in PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) L, u (x,t))^(2-p.val)) = 0 := by
      rw [hzero',Real.zero_rpow hexp,mul_zero,min_eq_right]
      linarith
    constructor
    · rw [hzero'] at hθ0 ⊢
      exact Wiener.Reception.Degenerate.reception_zero_harnack_estimate u L t _ _ C2 hθ0 hC2
    · exact hcorr
  · exact ⟨hest,hcorr⟩

end Wiener.Reception.Degenerate
end
