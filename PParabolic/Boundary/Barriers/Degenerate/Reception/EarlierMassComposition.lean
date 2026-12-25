/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Boundary.Barriers.Degenerate.Reception.EarlierMassHarnack
public import PParabolic.Regularity.Singular.Reception.SourceFree
public import PParabolic.Obstacle.Penalty.LiteralPenaltyTransfer
public import PParabolic.Existence.Reaction.JointEnergyIdentity
public import PParabolic.FunctionSpaces.TimeDependent.JointRepresentatives
public import PParabolic.Regularity.Upper.Physical.Degenerate
public import PParabolic.Regularity.Upper.Continuous.Degenerate.Exhaustion
public import PParabolic.Regularity.Annular.Geometry
public import PParabolic.Boundary.Barriers.Degenerate.Reception.Endpoints
public import PParabolic.Regularity.Degenerate.Cold.PlateauPersistenceComposition
public import PParabolic.Regularity.Degenerate.HarnackPlateauAlgebra
public import PParabolic.FunctionSpaces.Sobolev.Nonlinear.WeakCutoff
public import PParabolic.Regularity.Singular.Mass.Geometry
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Degenerate
end Wiener.LocalEnergy.Degenerate
namespace Wiener.LocalEnergy.Degenerate.Reception
end Wiener.LocalEnergy.Degenerate.Reception


public section
noncomputable section
open Set MeasureTheory Filter Wiener Wiener.Evolution Wiener.LocalEnergy.Upper.Continuous.Degenerate
open scoped Topology ENNReal

namespace Wiener.LocalEnergy.Degenerate.Reception

/-- The Harnack clock is shorter than one half once the average exceeds its
source threshold. -/
theorem _root_.PParabolic.Boundary.Internal.LocalEnergy.Degenerate.Reception.degenerate_harnack_clock_lt_half {p : PParabolic.Exponent} (hp : 2 < p.val)
    {K M : ℝ} (hK : 0 < K)
    (hM : (2*K)^(1/(p.val-2)) < M) : K*M^(2-p.val) < 1/2 := by
  have hq : 0 < p.val-2 := sub_pos.mpr hp
  have hMpos : 0 < M := by
    have hb : 0 < (2*K)^(1/(p.val-2)) :=
      Real.rpow_pos_of_pos (mul_pos (by norm_num) hK) _
    linarith
  have hroot : 0 < 2*K := mul_pos (by norm_num) hK
  have hpow : 2*K < M^(p.val-2) := by
    have hh := Real.rpow_lt_rpow (Real.rpow_nonneg hroot.le _) hM hq
    rw [← Real.rpow_mul hroot.le,
      show (1/(p.val-2))*(p.val-2)=1 by field_simp,
      Real.rpow_one] at hh
    exact hh
  rw [show 2-p.val = -(p.val-2) by ring, Real.rpow_neg hMpos.le]
  apply (div_lt_iff₀ (Real.rpow_pos_of_pos hMpos _)).2
  nlinarith


/-- The original forced penalty data produce a raw local weak solution on every
open patch where the obstacle forcing vanishes. -/
theorem _root_.PParabolic.Boundary.Internal.LocalEnergy.Degenerate.Reception.original_penalty_source_free_local_solution
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (L : ℝ) (a : ℝ) (ha : 0 ≤ a) (N : ℕ)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψbound : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a)
    (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) (8*L)) (-5) 1)
    (hP : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall (8*L))
      (PParabolic.Analysis.isBounded_euclideanBall (8*L)) (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp2)
      (by norm_num : (-5:ℝ) < 1) 0
      (fun x t s => (N:ℝ)*max (ψ (x,t.val)-s) 0) P)
    (hPbound : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) 1,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (8*L)),
        0 ≤ P t x ∧ P t x ≤ a)
    {U : Set (PParabolic.Space n)} {s T : ℝ}
    (hUD : U ⊆ PParabolic.euclideanBall (8*L)) (hs : -5 ≤ s) (hT : T ≤ 1)
    (hψzero : ∀ x ∈ U, ∀ t ∈ Ioo s T, ψ (x,t) = 0) :
    ∃ u : PParabolic.Space n × ℝ → ℝ, ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p U s T u G ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (-5) 1,
        (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U]
          (P.interior t : PParabolic.Space n → ℝ) := by
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall (8*L)
  let ho : IsOpen D := PParabolic.Analysis.isOpen_euclideanBall (8*L)
  let hb : Bornology.IsBounded D := PParabolic.Analysis.isBounded_euclideanBall (8*L)
  let hp := PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp2
  have hbt : (-5:ℝ) < 1 := by norm_num
  have hreaction := PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_bounded_reaction
    (D := D) (b := (-5:ℝ)) (T := (1:ℝ)) N a ha ψ hψ.continuous hψbound
  obtain ⟨_hPnonneg,hPclip⟩ :=
    PParabolic.Obstacle.Internal.Evolution.Penalty.literal_penalty_nonneg_and_clipped hn p D ho hb hp
      (-5) 1 hbt N ψ P hP
  obtain ⟨_hinit,z,d,hw⟩ := hPclip
  obtain ⟨V,G0,hrep,_hVmem,_hGmem,_henergy⟩ :=
    hw.exists_joint_energy_representatives hp hbt hreaction
  have hPboundTime : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (-5) 1,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        0 ≤ (P.interior t : PParabolic.Space n → ℝ) x ∧ (P.interior t : PParabolic.Space n → ℝ) x ≤ a := by
    filter_upwards [Filter.Eventually.of_forall fun t : PParabolic.FunctionSpaces.Evolution.Time (-5) 1 =>
      hPbound (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)] with t ht
    filter_upwards [ht] with x hx
    simpa only [PParabolic.FunctionSpaces.Evolution.HPath.interior,PParabolic.FunctionSpaces.Evolution.Time.toClosed] using hx
  have hVboundTime : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (-5) 1,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ V (x,t) := by
    filter_upwards [hrep.2.2,hPboundTime] with t ht hpt
    filter_upwards [ht.1,hpt] with x hx hpbound
    rw [hx]
    exact hpbound.1
  let Vpos : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time (-5) 1 → ℝ := fun y => max (V y) 0
  have hVposMeas : AEStronglyMeasurable Vpos (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D (-5) 1) := by
    exact (continuous_id.max continuous_const).comp_aestronglyMeasurable hrep.1
  have hVsec : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (-5) 1,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, V (x,t) = Vpos (x,t) := by
    filter_upwards [hVboundTime] with t ht
    filter_upwards [ht] with x hx
    dsimp [Vpos]
    exact (max_eq_left hx).symm
  have hVeqPos := PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_eq_of_spatial_sections
    hrep.1 hVposMeas hVsec
  have hVnonneg : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D (-5) 1, 0 ≤ V y := by
    filter_upwards [hVeqPos] with y hy
    rw [hy]
    exact le_max_right _ _
  let f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time (-5:ℝ) 1 → ℝ :=
    fun y => (N:ℝ)*max (ψ (y.1,y.2.val)-V y) 0
  have hfmeas : AEStronglyMeasurable f (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D (-5) 1) := by
    have hψmeas : AEStronglyMeasurable
        (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time (-5:ℝ) 1 => ψ (y.1,y.2.val))
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D (-5) 1) :=
      (hψ.continuous.comp (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd))).aestronglyMeasurable
    have hsub : AEStronglyMeasurable
        (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time (-5:ℝ) 1 => ψ (y.1,y.2.val)-V y)
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D (-5) 1) := hψmeas.sub hrep.1
    dsimp only [f]
    exact ((continuous_id.max continuous_const).comp_aestronglyMeasurable hsub).const_mul _
  have hfb : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D (-5) 1, |f y| ≤ (N:ℝ)*a := by
    filter_upwards [hVnonneg] with y hy
    dsimp only [f]
    rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg N)
      (le_max_right _ _))]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg N)
    apply max_le
    · linarith [(hψbound (y.1,y.2.val)).2,hy]
    · exact ha
  let zFull : PParabolic.FunctionSpaces.Evolution.Time (-5) 1 → PParabolic.Sobolev p ho :=
    fun t => PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (z t)
  have hfull := hw.toFullEnergyWitness hp
  have hforced : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp f zFull d := by
    filter_upwards [hw.2.2.2.2,hrep.2.2,hPboundTime] with t heq ht hpt
    intro v
    have hmain : d t v + (∫ x, inner ℝ
        (PParabolic.Equation.pFlux p ((zFull t).val.snd x)) (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
        ∫ x, PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ x t
          ((P.interior t : PParabolic.Space n → ℝ) x) *
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) x ∂PParabolic.FunctionSpaces.spatialMeasure D := by
      simpa only [zFull,PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap_snd] using heq v
    rw [hmain]
    apply integral_congr_ae
    filter_upwards [ht.1,hpt] with x hx hpx
    have hpnon : 0 ≤ (P.interior t : PParabolic.Space n → ℝ) x := hpx.1
    have hval : V (x,t) = (P.interior t : PParabolic.Space n → ℝ) x := hx
    change (N:ℝ) * max (ψ (x,t.val)-max ((P.interior t : PParabolic.Space n → ℝ) x) 0) 0 *
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) x =
      f (x,t) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) x
    simp only [f,hval,max_eq_left hpnon]
  obtain ⟨u,G,hraw,hshare,heq⟩ := PParabolic.Regularity.Internal.Reception.Singular.exists_raw_of_forced_fullEnergy
    hn p ho hb hp hbt P zFull d f ((N:ℝ)*a) hfull
    hforced hfmeas hfb
  have hsource : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D (-5) 1,
      y.1 ∈ U → y.2.val ∈ Ioo s T → f y = 0 := by
    filter_upwards [hVnonneg] with y hy hxy hty
    have hψ0 := hψzero y.1 hxy y.2.val hty
    simp [f,hψ0,max_eq_right (neg_nonpos.mpr hy)]
  have hsol := PParabolic.Regularity.Internal.Reception.Singular.sourceFree_of_forced_joint
    (b := (-5:ℝ)) (T := (1:ℝ)) (D := D) (U := U) (a := s) (c := T)
    hUD hs hT u G f hraw heq hsource
  refine ⟨u,G,hsol,?_⟩
  filter_upwards [hshare] with t ht
  exact ae_mono (Measure.restrict_mono hUD le_rfl) ht.1


private abbrev ColdPlateauPersistenceStatement (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp2 : 2 < p.val) (κ : ℝ) : Prop :=
  ∀ (R s T b0 : ℝ), 0 < R → 0 < b0 → s < T →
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
        b0 ≤ PParabolic.essLiminf (PParabolic.euclideanBall R ×ˢ Ioo s T) v z

private theorem original_receiver_slice_ae
    {n : ℕ} (L : ℝ) (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (8*L)) (-5) 1)
    (u V : PParabolic.Space n × ℝ → ℝ)
    (hL : 4 < L)
    (hB8 : PParabolic.euclideanBall (n := n) (8*L) = PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) (8*L))
    (hushare : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) 1,
      (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (8*L))]
        (P t : PParabolic.Space n → ℝ))
    (hVshare : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) 1,
      (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (8*L))]
        (P t : PParabolic.Space n → ℝ))
    (t : ℝ) (htlo : -5 ≤ t) (hthi : t ≤ 1) :
    (fun x => u (x,t)) =ᵐ[volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) L)]
      (fun x => V (x,t)) := by
  let hclosed : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) 1 := ⟨t,htlo,hthi⟩
  have hsame : (fun x => u (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (8*L))]
      (fun x => V (x,t)) := by
    filter_upwards [hushare hclosed,hVshare hclosed] with x hu hv
    exact hu.trans hv.symm
  have hsub : PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) L ⊆ PParabolic.euclideanBall (8*L) := by
    rw [hB8]
    exact fun x hx => PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_mono (0 : PParabolic.Space n)
      (le_of_lt (by nlinarith [hL])) hx
  exact ae_mono (Measure.restrict_mono hsub le_rfl) hsame

private theorem ae_prod_swap_sections
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {P : α × β → Prop}
    (h : ∀ᵐ z ∂μ.prod ν, P z) :
    ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, P (x,y) := by
  have hswap : ∀ᵐ z ∂ν.prod μ, P (z.2,z.1) :=
    (Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae h
  exact Measure.ae_ae_of_ae_prod hswap

private theorem one_third_le_half_gap {x M : ℝ} (h : 3*x ≤ M) :
    x ≤ (M-x)/2 := by
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).2
  rw [le_sub_iff_add_le]
  nlinarith only [h]

private theorem two_le_inv_mul_of_two_mul_le
    {c w : ℝ} (hc : 0 < c) (h : 2*c ≤ w) :
    2 ≤ c⁻¹*w := by
  have heq : 2 = c⁻¹*(2*c) := by field_simp [ne_of_gt hc]
  calc
    2 = c⁻¹*(2*c) := heq
    _ ≤ c⁻¹*w := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hc.le)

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

/-- A small continuous receiver and the weak Harnack and cold persistence
estimates for the penalized path bound every earlier normalized mass. -/
private noncomputable def originalReceiverHarnackC1
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val) : ℝ :=
  Classical.choose (PParabolic.Boundary.Internal.original_penalty_weak_harnack_application hn p hp2)

private noncomputable def originalReceiverHarnackC2
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val) : ℝ :=
  Classical.choose (Classical.choose_spec
    (PParabolic.Boundary.Internal.original_penalty_weak_harnack_application hn p hp2))

private theorem receiver_omega_half_le_average {M c ω : ℝ}
    (hω : ω = 2*(M-c)) (hc : 0 ≤ c) : ω/2 ≤ M := by
  rw [hω]
  calc
    2*(M-c)/2 = M-c := by ring
    _ ≤ M := sub_le_self M hc

private theorem receiver_gap_eq_quarter_omega {M c ω : ℝ}
    (hω : ω = 2*(M-c)) : (M-c)/2 = ω/4 := by
  rw [hω]
  ring

private theorem original_harnack_estimate_plateau
    (n : ℕ) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (L t M S K B C1 C2 corr Θ : ℝ)
    (V : PParabolic.Space n × ℝ → ℝ)
    (hKdef : K = C1*L^p.val) (hK : 0 < K)
    (hBdef : B = (2*K)^(1/(p.val-2))) (hB : 0 < B)
    (hC2 : 0 < C2)
    (hS : 1/2 ≤ S) (hMpos : 0 < M)
    (hMroot : (2*K)^(1/(p.val-2)) < M)
    (hMlarge : 3*B+4*C2+1 < M)
    (hTheta : Θ = C1*L^p.val*M^(2-p.val))
    (hcorr : corr = (C1*L^p.val/S)^(1/(p.val-2)))
    (hData : (M : EReal) ≤ (corr : EReal) + (C2 : EReal) *
      essInf (fun z => (V z : EReal))
        (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) (4*L) ×ˢ
          Ioo (t+Θ/2) (t+Θ)))) :
    0 < Θ ∧
      (∀ᵐ z ∂volume.restrict
        (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) (4*L) ×ˢ Ioo (t+Θ/2) (t+Θ)),
        2 ≤ V z) := by
  have hthetaSmall : K*M^(2-p.val) < 1/2 :=
    PParabolic.Boundary.Internal.LocalEnergy.Degenerate.Reception.degenerate_harnack_clock_lt_half hp2 hK hMroot
  have hCorr : (C1*L^p.val/S)^(1/(p.val-2)) ≤ B := by
    have hratio : C1*L^p.val/S ≤ 2*K := by
      rw [← hKdef]
      rw [div_le_iff₀ (by linarith : 0 < S)]
      nlinarith only [hS,hK]
    have hbase : 0 ≤ C1*L^p.val/S := by
      rw [← hKdef]
      exact div_nonneg hK.le (by linarith : 0 ≤ S)
    calc
      (C1*L^p.val/S)^(1/(p.val-2)) ≤ (2*K)^(1/(p.val-2)) :=
        Real.rpow_le_rpow hbase hratio
          (one_div_pos.mpr (sub_pos.mpr hp2)).le
      _ = B := hBdef.symm
  have hthetaSmall' : C1*L^p.val*M^(2-p.val) < 1/2 := by
    simpa only [← hKdef] using hthetaSmall
  have hThetaS : Θ ≤ S := by
    rw [hTheta]
    exact hthetaSmall'.le.trans hS
  have hcorrBound : corr ≤ B := by simpa only [hcorr] using hCorr
  have hcb : 3*corr ≤ 3*B :=
    mul_le_mul_of_nonneg_left hcorrBound (by norm_num)
  have htail : 3*B ≤ 3*B+4*C2+1 := by
    calc
      3*B ≤ 3*B+4*C2 := le_add_of_nonneg_right
        (mul_nonneg (by norm_num) hC2.le)
      _ ≤ 3*B+4*C2+1 := by norm_num
  have hMcorr : 3*corr ≤ M := hcb.trans (htail.trans hMlarge.le)
  have hMminus : 4*C2 ≤ M-corr := by
    rw [le_sub_iff_add_le]
    have hBto3 : B ≤ 3*B := by
      calc
        B = 1*B := by ring
        _ ≤ 3*B := mul_le_mul_of_nonneg_right
          (by norm_num : (1:ℝ) ≤ 3) hB.le
    have hgap : corr ≤ 3*B+1 := by
      calc
        corr ≤ B := hcorrBound
        _ ≤ 3*B := hBto3
        _ ≤ 3*B+1 := le_add_of_nonneg_right (by norm_num)
    have hsum : corr+4*C2 ≤ (3*B+1)+4*C2 := add_le_add hgap le_rfl
    calc
      4*C2+corr = corr+4*C2 := by ring
      _ ≤ (3*B+1)+4*C2 := hsum
      _ = 3*B+4*C2+1 := by ring
      _ ≤ M := hMlarge.le
  let ω : ℝ := 2*(M-corr)
  have hcorr0 : 0 ≤ corr := by
    have hSpos : 0 < S := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) hS
    rw [hcorr]
    rw [← hKdef]
    exact Real.rpow_nonneg (div_nonneg hK.le hSpos.le) _
  have hω : 0 < ω := by
    dsimp only [ω]
    exact mul_pos (by norm_num) (lt_of_lt_of_le
      (mul_pos (by norm_num) hC2) hMminus)
  have homegaA : ω/2 ≤ M := receiver_omega_half_le_average rfl hcorr0
  have hcorrQuarter : corr ≤ ω/4 := by
    calc
      corr ≤ (M-corr)/2 := one_third_le_half_gap hMcorr
      _ = ω/4 := receiver_gap_eq_quarter_omega rfl
  have hplateau0 := PParabolic.Regularity.Internal.LocalEnergy.Weak.ae_plateau_of_harnack_estimate
    (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) (4*L) ×ˢ
      Ioo (t+Θ/2) (t+Θ))) V hC2 homegaA hcorrQuarter hData
  have hω2 : 2 ≤ (4*C2)⁻¹*ω := by
    have hden : 0 < 4*C2 := mul_pos (by norm_num) hC2
    have hmul : 2*(4*C2) ≤ ω := by
      dsimp only [ω]
      nlinarith only [hMminus]
    exact two_le_inv_mul_of_two_mul_le hden hmul
  have hplateau : ∀ᵐ z ∂volume.restrict
      (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) (4*L) ×ˢ Ioo (t+Θ/2) (t+Θ)), 2 ≤ V z := by
    filter_upwards [hplateau0] with z hz
    exact hω2.trans hz
  have hThetaPos : 0 < Θ := by
    rw [hTheta]
    rw [← hKdef]
    exact mul_pos hK (Real.rpow_pos_of_pos hMpos _)
  exact ⟨hThetaPos,hplateau⟩

private theorem original_degenerate_plateau_receiver_contradiction
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (L : ℝ) (hL : 4 < L) (κ : ℝ)
    (hclock : 4 ≤ κ*(2:ℝ)^(2-p.val)*(4*L)^p.val)
    (hpersist : ColdPlateauPersistenceStatement n hn p hp2 κ)
    (t : ℝ) (ht : t ∈ Icc (-9/2:ℝ) (-3/2))
    (Θ : ℝ) (V : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hThetaPos : 0 < Θ) (hThetaS : Θ ≤ -1-t)
    (hplateau : ∀ᵐ z ∂volume.restrict
      (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) (4*L) ×ˢ
        Ioo (t+Θ/2) (t+Θ)), 2 ≤ V z)
    (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (8*L)) (-5) 1)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hucont : ContinuousOn u (PParabolic.euclideanBall (8*L) ×ˢ Icc (-5:ℝ) 1))
    (hushare : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) 1,
      (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (8*L))]
        (P t : PParabolic.Space n → ℝ))
    (hreceiver : ∃ x ∈ PParabolic.euclideanBall (2*L), u (x,-1) < 2)
    (hVshare : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) 1,
      (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (8*L))]
        (P t : PParabolic.Space n → ℝ))
    (hRawFull : PParabolic.IsWeakSupersolutionWith p
      (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) (8*L) ×ˢ Ioo (-5:ℝ) (-1:ℝ)) V G)
    (hVnonnegFull : ∀ᵐ y ∂volume.restrict
      (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) (8*L) ×ˢ Ioo (-5:ℝ) (-1:ℝ)), 0 ≤ V y)
    (hVmem : MemLp V ∞ (volume.restrict
      (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) (8*L) ×ˢ Ioo (-5:ℝ) (-1:ℝ))))
    (hPathsFull : PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p
      (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp2)
      (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) (8*L)) (-5) (-1) V G) :
    False := by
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
  rcases hpersistResult with ⟨_hspaceTime,hslices,_hcanonical⟩
  rcases hreceiver with ⟨x0,hx0,hxsmall⟩
  have htNear : ∀ᶠ q in 𝓝 (-1), u (x0,q) < 2 := by
    have hopen : IsOpen (PParabolic.euclideanBall (n := n) (8*L) ×ˢ Ioo (-5:ℝ) 1) :=
      (PParabolic.Analysis.isOpen_euclideanBall (n := n) (8*L)).prod isOpen_Ioo
    have hcontOpen : ContinuousOn u
        (PParabolic.euclideanBall (n := n) (8*L) ×ˢ Ioo (-5:ℝ) 1) :=
      hucont.mono (fun y hy => ⟨hy.1,hy.2.1.le,hy.2.2.le⟩)
    have hy0 : (x0,-1) ∈ PParabolic.euclideanBall (8*L) ×ˢ Ioo (-5:ℝ) 1 := by
      refine ⟨hx0.trans (by linarith [hL] : 2*L < 8*L),by norm_num⟩
    have hcontAt := (hcontOpen (x0,-1) hy0).continuousAt (hopen.mem_nhds hy0)
    have hsection : ContinuousAt (fun q : ℝ => u (x0,q)) (-1) :=
      hcontAt.comp (continuous_const.prodMk continuous_id).continuousAt
    exact hsection.eventually (Iio_mem_nhds hxsmall)
  have hnearOpen := Metric.nhds_basis_ball.mem_iff.mp htNear
  obtain ⟨ε,hε,hball⟩ := hnearOpen
  let q : ℝ := max τ (-1-ε/2)/2 + (-1)/2
  have hqleft : τ < q := by
    dsimp only [q]
    have hmax : τ ≤ max τ (-1-ε/2) := le_max_left _ _
    have hmaxlt : max τ (-1-ε/2) < -1 := by
      apply max_lt_iff.mpr
      constructor
      · exact hτminus
      · linarith
    linarith
  have hqright : q < -1 := by
    dsimp only [q]
    have hmaxlt : max τ (-1-ε/2) < -1 := by
      apply max_lt_iff.mpr
      constructor
      · exact hτminus
      · linarith
    linarith
  have hqball : q ∈ Metric.ball (-1) ε := by
    rw [Metric.mem_ball, Real.dist_eq]
    rw [abs_lt]
    dsimp only [q]
    have hmaxge : -1-ε/2 ≤ max τ (-1-ε/2) := le_max_right _ _
    have hmaxlt : max τ (-1-ε/2) < -1 := by
      apply max_lt_iff.mpr
      constructor
      · exact hτminus
      · linarith
    constructor <;> linarith
  have hqsmall : u (x0,q) < 2 := hball hqball
  have hsliceQ := hslices q ⟨hqleft.le,hqright⟩ (by rw [hstop]; exact hqright.le)
  let hclosedQ : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) 1 :=
    ⟨q,by linarith [hτfive,hqleft],by linarith [hqright]⟩
  have hshareVQ := hVshare hclosedQ
  have hshareUQ := hushare hclosedQ
  have hB2R : PParabolic.euclideanBall (n := n) (2*L) = PParabolic.euclideanBall (n := n) (R/2) := by
    simp only [R]
    congr 1
    ring
  have hlowU : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (2*L)), 2 ≤ u (x,q) := by
    have hsub : PParabolic.euclideanBall (n := n) (2*L) ⊆ PParabolic.euclideanBall (8*L) :=
      fun x hx => hx.trans (by linarith [hL] : 2*L < 8*L)
    have hvshare := ae_mono (Measure.restrict_mono hsub le_rfl) hshareVQ
    have hushare' := ae_mono (Measure.restrict_mono hsub le_rfl) hshareUQ
    have hslice' : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (2*L)), 2 ≤ V (x,q) := by
      simpa only [hB2R] using hsliceQ
    have hqval : (hclosedQ : ℝ) = q := rfl
    filter_upwards [hvshare,hushare',hslice'] with x hv hu hp
    have hv' : V (x,q) = P hclosedQ x := by rw [← hqval]; exact hv
    have hu' : u (x,q) = P hclosedQ x := by rw [← hqval]; exact hu
    rw [hv'] at hp
    rw [hu']
    exact hp
  have hcontQOpen : ContinuousOn (fun x => u (x,q)) (PParabolic.euclideanBall (2*L)) := by
    have hopenQ : IsOpen (PParabolic.euclideanBall (8*L) ×ˢ Ioo (-5:ℝ) 1) :=
      (PParabolic.Analysis.isOpen_euclideanBall (n := n) (8*L)).prod isOpen_Ioo
    have hcontOpenQ : ContinuousOn u
        (PParabolic.euclideanBall (n := n) (8*L) ×ˢ Ioo (-5:ℝ) 1) := by
      apply hucont.mono
      intro y hy
      exact ⟨hy.1,hy.2.1.le,hy.2.2.le⟩
    exact hcontOpenQ.comp (continuousOn_id.prodMk continuousOn_const)
      (fun x hx => ⟨hx.trans (by linarith [hL] : 2*L < 8*L),
        ⟨by linarith [hτfive,hqleft],by linarith [hqright]⟩⟩)
  have hx0near : ∀ᶠ x in 𝓝 x0, u (x,q) < 2 :=
    ((hcontQOpen x0 hx0).continuousAt
      ((PParabolic.Analysis.isOpen_euclideanBall (n := n) (2*L)).mem_nhds hx0)).eventually
        (Iio_mem_nhds hqsmall)
  have hballSpatial := Metric.nhds_basis_ball.mem_iff.mp hx0near
  obtain ⟨δ,hδ,hδball⟩ := hballSpatial
  let W : Set (PParabolic.Space n) := PParabolic.euclideanBall (2*L) ∩ Metric.ball x0 δ
  have hWopen : IsOpen W :=
    (PParabolic.Analysis.isOpen_euclideanBall (n := n) (2*L)).inter Metric.isOpen_ball
  have hxW : x0 ∈ W := ⟨hx0,Metric.mem_ball_self hδ⟩
  have hWpos : 0 < volume W := hWopen.measure_pos volume ⟨x0,hxW⟩
  have hWne : volume.restrict W ≠ 0 := by
    intro hz
    have hh := congrArg (fun μ : Measure (PParabolic.Space n) => μ univ) hz
    have hzero : volume W = 0 := by
      simpa [Measure.restrict_apply_univ] using hh
    exact hWpos.ne' hzero
  let : NeBot (ae (volume.restrict W)) := ae_neBot.mpr hWne
  have hWsub : W ⊆ PParabolic.euclideanBall (2*L) := inter_subset_left
  have hlowW : ∀ᵐ x ∂volume.restrict W, 2 ≤ u (x,q) :=
    ae_mono (Measure.restrict_mono hWsub le_rfl) hlowU
  have hhighW : ∀ᵐ x ∂volume.restrict W, u (x,q) < 2 := by
    filter_upwards [ae_restrict_mem hWopen.measurableSet] with x hx
    exact hδball hx.2
  obtain ⟨x,hxlow,hxhigh⟩ := (hlowW.and hhighW).exists
  exact False.elim ((not_lt_of_ge hxlow) hxhigh)

private theorem original_degenerate_receiver_earlier_average_bound
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (L : ℝ) (hL : 4 < L)
    (κ : ℝ) (_hκ : 0 < κ)
    (hclock : 4 ≤ κ*(2:ℝ)^(2-p.val)*(4*L)^p.val)
    (hpersist : ColdPlateauPersistenceStatement n hn p hp2 κ)
    (a : ℝ) (ha : 0 ≤ a) (N : ℕ) (hN : 1 ≤ N)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hcψ : HasCompactSupport ψ)
    (hψsupport : tsupport ψ ⊆ PParabolic.euclideanBall (9/8) ×ˢ Icc (-33/8) (-15/8))
    (hψbound : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a)
    (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (8*L)) (-5) 1)
    (hP : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall (8*L))
      (PParabolic.Analysis.isBounded_euclideanBall (8*L)) (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp2)
      (by norm_num : (-5:ℝ)<1) 0
      (fun x t z => (N:ℝ)*max (ψ (x,t.val)-z) 0) P)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hucont : ContinuousOn u (PParabolic.euclideanBall (8*L) ×ˢ Icc (-5:ℝ) 1))
    (hushare : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) 1,
      (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (8*L))]
        (P t : PParabolic.Space n → ℝ))
    (_hubound : ∀ y ∈ PParabolic.euclideanBall (8*L) ×ˢ Icc (-5:ℝ) 1,
      0 ≤ u y ∧ u y ≤ a)
    (hsmall : sInf ((fun x : PParabolic.Space n => u (x,-1)) '' PParabolic.euclideanBall (2*L)) ≤ 1) :
    ∃ A : ℝ,
      A = 3*((2*(originalReceiverHarnackC1 n hn p hp2 * L^p.val))^
        (1/(p.val-2))) + 4*originalReceiverHarnackC2 n hn p hp2 + 1 ∧
      0 ≤ A ∧
      ∀ t ∈ Icc (-9/2:ℝ) (-3/2),
        (volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) L)).toReal⁻¹ *
          ∫ x in PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) L, u (x,t) ≤ A := by
  let C1 := originalReceiverHarnackC1 n hn p hp2
  let C2 := originalReceiverHarnackC2 n hn p hp2
  have hspec1 := Classical.choose_spec
    (PParabolic.Boundary.Internal.original_penalty_weak_harnack_application hn p hp2)
  have hspec2 := Classical.choose_spec hspec1
  have hC1 : 0 < C1 := by simpa only [C1,originalReceiverHarnackC1] using hspec2.1
  have hC2 : 0 < C2 := by simpa only [C2,originalReceiverHarnackC2] using hspec2.2.1
  have hUse := hspec2.2.2
  have hB8 : PParabolic.euclideanBall (n := n) (8*L) = PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) (8*L) := by
    exact (PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq (8*L)).symm
  have hB4 : PParabolic.euclideanBall (n := n) (4*L) = PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) (4*L) := by
    exact (PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq (4*L)).symm
  obtain ⟨V,G,hVcont,hVshare,hHdata,hHarnack⟩ :=
    hUse L hL a ha N hN ψ hψ hcψ hψsupport hψbound P hP
  let K : ℝ := C1*L^p.val
  let B : ℝ := (2*K)^(1/(p.val-2))
  let A : ℝ := 3*B+4*C2+1
  have hK : 0 < K := mul_pos hC1 (Real.rpow_pos_of_pos (by linarith) _)
  have hB : 0 < B := Real.rpow_pos_of_pos (mul_pos (by norm_num) hK) _
  have hA : 0 ≤ A := by
    have hspec1 := Classical.choose_spec
      (PParabolic.Boundary.Internal.original_penalty_weak_harnack_application hn p hp2)
    have hspec2 := Classical.choose_spec hspec1
    have hC2 : 0 < C2 := by
      simpa only [C2,originalReceiverHarnackC2] using hspec2.2.1
    dsimp only [A]
    positivity
  have hreceiver : ∃ x ∈ PParabolic.euclideanBall (2*L), u (x,-1) < 2 := by
    by_contra hnot
    push Not at hnot
    have hcenter : (0 : PParabolic.Space n) ∈ PParabolic.euclideanBall (2*L) := by
      change PParabolic.spatialLength (0 : PParabolic.Space n) < 2*L
      simp [PParabolic.Analysis.spatialLength_eq_norm]
      linarith [hL]
    have hnonempty : ((fun x : PParabolic.Space n => u (x,-1)) '' PParabolic.euclideanBall (2*L)).Nonempty :=
      ⟨u (0,-1), ⟨0,hcenter,rfl⟩⟩
    have h2lower : 2 ≤ sInf ((fun x : PParabolic.Space n => u (x,-1)) '' PParabolic.euclideanBall (2*L)) := by
      apply le_csInf hnonempty
      rintro y ⟨x,hx,rfl⟩
      exact hnot x hx
    linarith
  have hlowTime : ∀ t ∈ Icc (-9/2:ℝ) (-3/2),
      (volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) L)).toReal⁻¹ *
        ∫ x in PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) L, V (x,t) ≤ A := by
    intro t ht
    let f := fun x => V (x,t)
    let S : ℝ := -1-t
    let M : ℝ := (volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) L)).toReal⁻¹ *
      ∫ x in PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) L, f x
    have hApplied := hHarnack t ht
    change M = 0 ∨ 0 < M ∧ _ at hApplied
    rcases hApplied with hMzero | ⟨hMpositive,hestimateData⟩
    · change M ≤ A
      rw [hMzero]
      exact hA
    · by_cases hMA : M ≤ A
      · exact hMA
      · have hMlarge : A < M := lt_of_not_ge hMA
        have hMpos : 0 < M := hMpositive
        have hS : 1/2 ≤ S := by dsimp only [S]; linarith [ht.2]
        have hMroot : B < M := by dsimp only [B]; dsimp only [A] at hMlarge; linarith
        have hthetaSmall : K*M^(2-p.val) < 1/2 :=
          PParabolic.Boundary.Internal.LocalEnergy.Degenerate.Reception.degenerate_harnack_clock_lt_half hp2 hK hMroot
        have hThetaEq : min S (C1*L^p.val*M^(2-p.val)) =
            C1*L^p.val*M^(2-p.val) := by
          apply min_eq_right
          have hthetaSmall' : C1*L^p.val*M^(2-p.val) < 1/2 := by
            simpa only [K] using hthetaSmall
          exact hthetaSmall'.le.trans hS
        let Θ : ℝ := min S (C1*L^p.val*M^(2-p.val))
        have hTheta : Θ = C1*L^p.val*M^(2-p.val) := by
          dsimp only [Θ]
          exact hThetaEq
        let corr : ℝ := (C1*L^p.val/S)^(1/(p.val-2))
        have hData : (M : EReal) ≤ (corr : EReal) + (C2 : EReal) *
            essInf (fun z => (V z : EReal))
              (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) (4*L) ×ˢ
                Ioo (t+Θ/2) (t+Θ))) := by
          simpa only [M,S,Θ,corr,C1,C2,originalReceiverHarnackC1,
            originalReceiverHarnackC2] using hestimateData
        have hMlarge' : 3*B+4*C2+1 < M := hMlarge
        obtain ⟨hThetaPos,hplateau⟩ := original_harnack_estimate_plateau
          n p hp2 L t M S K B C1 C2 corr Θ V rfl hK rfl hB hC2 hS hMpos
          hMroot hMlarge' hTheta rfl hData
        have hThetaS : Θ ≤ -1-t := by
          calc
            Θ = C1*L^p.val*M^(2-p.val) := hTheta
            _ = min S (C1*L^p.val*M^(2-p.val)) := hThetaEq.symm
            _ ≤ S := min_le_left _ _
        exact False.elim (original_degenerate_plateau_receiver_contradiction
          n hn p hp2 L hL κ hclock hpersist t ht Θ V G hThetaPos hThetaS
          hplateau P u hucont hushare hreceiver hVshare hHdata.1 hHdata.2.1
          hHdata.2.2.1 hHdata.2.2.2.1)
  have htransfer : ∀ t ∈ Icc (-9/2:ℝ) (-3/2),
      (volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) L)).toReal⁻¹ *
        ∫ x in PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) L, u (x,t) ≤ A := by
    intro t ht
    have hV := hlowTime t ht
    have hsame' := original_receiver_slice_ae L P u V hL hB8 hushare hVshare t
      (by linarith [ht.1]) (by linarith [ht.2])
    have hintegral := integral_congr_ae hsame'
    simpa only [hintegral] using hV
  exact ⟨A, by
      dsimp only [A,B,K,C1,C2,originalReceiverHarnackC1,
        originalReceiverHarnackC2], hA, htransfer⟩


/-- The scale, cold persistence input, and earlier average bound are all
produced from the original normalized reception data. -/
private theorem exists_original_degenerate_receiver_earlier_average_bound
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val) :
    ∃ κ L A : ℝ, 0 < κ ∧ 4 < L ∧
      4 ≤ κ*(2:ℝ)^(2-p.val)*(4*L)^p.val ∧
      2 ≤ κ*(2*L)^p.val ∧ 0 ≤ A ∧
      ∀ (a : ℝ), 0 ≤ a → ∀ (N : ℕ), 1 ≤ N →
      ∀ (ψ : PParabolic.Space n × ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) ψ →
        HasCompactSupport ψ →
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
        (∀ y ∈ PParabolic.euclideanBall (8*L) ×ˢ Icc (-5:ℝ) 1,
          0 ≤ u y ∧ u y ≤ a) →
        sInf ((fun x : PParabolic.Space n => u (x,-1)) '' PParabolic.euclideanBall (2*L)) ≤ 1 →
        ∀ t ∈ Icc (-9/2:ℝ) (-3/2),
            (volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) L)).toReal⁻¹ *
              ∫ x in PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) L, u (x,t) ≤ A := by
  obtain ⟨κ,hκ,hpersist⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_cold_plateau_persistence_constant n hn p hp2
  let L : ℝ := max 5 (2/κ)
  have hL5 : 5 ≤ L := le_max_left _ _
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
  let C1 := originalReceiverHarnackC1 n hn p hp2
  let C2 := originalReceiverHarnackC2 n hn p hp2
  let K : ℝ := C1*L^p.val
  let B : ℝ := (2*K)^(1/(p.val-2))
  let A : ℝ := 3*B+4*C2+1
  have hA : 0 ≤ A := by
    have hspec1 := Classical.choose_spec
      (PParabolic.Boundary.Internal.original_penalty_weak_harnack_application hn p hp2)
    have hspec2 := Classical.choose_spec hspec1
    have hC1 : 0 < C1 := by
      simpa only [C1,originalReceiverHarnackC1] using hspec2.1
    have hC2 : 0 < C2 := by
      simpa only [C2, originalReceiverHarnackC2] using hspec2.2.1
    dsimp only [A]
    have hBpos : 0 < B := by
      dsimp only [B]
      apply Real.rpow_pos_of_pos
      exact mul_pos (by norm_num) (mul_pos hC1
        (Real.rpow_pos_of_pos (by linarith [hL5] : (0:ℝ)<L) _))
    linarith
  refine ⟨κ,L,A,hκ,by linarith only [hL5],hclock1,hclock2,hA,?_⟩
  intro a ha N hN ψ hψ hcψ hψsupport hψbound P hP u hucont hushare hubound hsmall
  obtain ⟨A',hAeq,_hA',havg⟩ := original_degenerate_receiver_earlier_average_bound n hn p hp2 L
    (by linarith only [hL5]) κ hκ hclock1 hpersist a ha N hN ψ hψ hcψ
    hψsupport hψbound P hP u hucont hushare hubound hsmall
  have hAeq' : A' = A := by
    simpa only [A, B, K, C1, C2, originalReceiverHarnackC1,
      originalReceiverHarnackC2] using hAeq
  exact fun t ht => (havg t ht).trans (le_of_eq hAeq')


private theorem spatialLength_sub_triangle {n : ℕ} (x y : PParabolic.Space n) :
    PParabolic.spatialLength x ≤ PParabolic.spatialLength (x-y) + PParabolic.spatialLength y := by
  have hof : PParabolic.HilbertVec.ofVec x =
      PParabolic.HilbertVec.ofVec (x-y) + PParabolic.HilbertVec.ofVec y := by
    ext i
    simp [PParabolic.HilbertVec.ofVec]
  calc
    PParabolic.spatialLength x = ‖PParabolic.HilbertVec.ofVec x‖ := PParabolic.Analysis.spatialLength_eq_norm _
    _ = ‖PParabolic.HilbertVec.ofVec (x-y) + PParabolic.HilbertVec.ofVec y‖ := by rw [hof]
    _ ≤ ‖PParabolic.HilbertVec.ofVec (x-y)‖ + ‖PParabolic.HilbertVec.ofVec y‖ := norm_add_le _ _
    _ = PParabolic.spatialLength (x-y) + PParabolic.spatialLength y := by rw [PParabolic.Analysis.spatialLength_eq_norm,PParabolic.Analysis.spatialLength_eq_norm]

/-- Source-free localization on each fixed annular cylinder. The ball radius is
fixed before the cylinder is selected. -/
private theorem original_penalty_source_free_annular_cylinder
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (L : ℝ) (hL : 4 < L) (a : ℝ) (ha : 0 ≤ a) (N : ℕ)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (_hcψ : HasCompactSupport ψ)
    (hψsupport : tsupport ψ ⊆ PParabolic.euclideanBall (9/8) ×ˢ Icc (-33/8) (-15/8))
    (hψbound : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a)
    (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (8*L)) (-5) 1)
    (hP : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall (8*L))
      (PParabolic.Analysis.isBounded_euclideanBall (8*L)) (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp2)
      (by norm_num : (-5:ℝ)<1) 0
      (fun x t z => (N:ℝ)*max (ψ (x,t.val)-z) 0) P)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hushare : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) 1,
      (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (8*L))]
        (P t : PParabolic.Space n → ℝ))
    (hubound : ∀ y ∈ PParabolic.euclideanBall (8*L) ×ˢ Icc (-5:ℝ) 1,
      0 ≤ u y ∧ u y ≤ a)
    (xi : PParabolic.Space n) (hxi : 19/16 ≤ PParabolic.spatialLength xi ∧ PParabolic.spatialLength xi ≤ 29/16)
    (t0 τ : ℝ) (hwindow : Icc t0 (t0+τ) ⊆ Icc (-9/2:ℝ) (-3/2))
    (hτ : 0 < τ) :
    ∃ w : PParabolic.Space n × ℝ → ℝ, ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p (PParabolic.FunctionSpaces.quantitativePhysicalBall xi (2*(1/256)))
        t0 (t0+τ) w G ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (-5:ℝ) 1,
        (fun x => w (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.FunctionSpaces.quantitativePhysicalBall xi (2*(1/256)))]
          (P.interior t : PParabolic.Space n → ℝ) := by
  have hρ : 0 < (1:ℝ)/256 := by norm_num
  have hdiam : (2:ℝ)*(1/256) < 1/16 := by norm_num
  have hUD : PParabolic.FunctionSpaces.quantitativePhysicalBall xi (2*(1/256)) ⊆ PParabolic.euclideanBall (8*L) := by
    intro x hx
    change PParabolic.spatialLength x < 8*L
    have htri := spatialLength_sub_triangle x xi
    have hxiBound : PParabolic.spatialLength xi < 2 := by linarith [hxi.2]
    calc
      PParabolic.spatialLength x ≤ PParabolic.spatialLength (x-xi)+PParabolic.spatialLength xi := htri
      _ < 2*(1/256) + 29/16 := add_lt_add_of_lt_of_le hx hxi.2
      _ < 2 := by norm_num
      _ < 8*L := by nlinarith [hL]
  have hlow (x : PParabolic.Space n) (hx : x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall xi (2*(1/256))) :
      9/8 < PParabolic.spatialLength x := by
    have htri := spatialLength_sub_triangle xi x
    have hrev : PParabolic.spatialLength xi ≤ PParabolic.spatialLength (x-xi) + PParabolic.spatialLength x := by
      have hneg : PParabolic.HilbertVec.ofVec (xi-x) = -PParabolic.HilbertVec.ofVec (x-xi) := by
        ext i
        simp [PParabolic.HilbertVec.ofVec]
      have hnrev : PParabolic.spatialLength (xi-x) = PParabolic.spatialLength (x-xi) := by
        rw [PParabolic.Analysis.spatialLength_eq_norm,PParabolic.Analysis.spatialLength_eq_norm,hneg,norm_neg]
      simpa only [hnrev] using htri
    have hxsmall : PParabolic.spatialLength (x-xi) < 1/16 := by
      exact lt_trans hx hdiam
    linarith [hxi.1]
  have hzero : ∀ x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall xi (2*(1/256)),
      ∀ t ∈ Ioo t0 (t0+τ), ψ (x,t) = 0 := by
    intro x hx t ht
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    rcases hψsupport hmem with ⟨hcorex,hcoret⟩
    change PParabolic.spatialLength x < 9/8 at hcorex
    exact (not_lt_of_ge (le_of_lt (hlow x hx))) hcorex
  have hPbound : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) 1,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (8*L)),
        0 ≤ P t x ∧ P t x ≤ a := by
    intro t
    filter_upwards [hushare t,
      ae_restrict_mem (PParabolic.Analysis.isOpen_euclideanBall (8*L)).measurableSet] with x hshare hx
    have hu := hubound (x,t.val) ⟨hx,⟨t.property.1,t.property.2⟩⟩
    rw [← hshare]
    exact hu
  have htleft : -5 ≤ t0 := by
    have h := hwindow (show t0 ∈ Icc t0 (t0+τ) from
      ⟨le_rfl,le_of_lt (lt_add_of_pos_right t0 hτ)⟩)
    linarith [h.1]
  have htright : t0+τ ≤ 1 := by
    have h := hwindow (show t0+τ ∈ Icc t0 (t0+τ) from
      ⟨(le_of_lt (lt_add_of_pos_right t0 hτ)),le_rfl⟩)
    linarith [h.2]
  exact PParabolic.Boundary.Internal.LocalEnergy.Degenerate.Reception.original_penalty_source_free_local_solution hn p hp2 L a ha N ψ hψ
    hψbound P hP hPbound hUD htleft htright hzero


private theorem sourcefree_value_eq_original_ae
    {n : ℕ} {p : PParabolic.Exponent} {L : ℝ} {U : Set (PParabolic.Space n)} {t0 τ : ℝ}
    {P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (8*L)) (-5) 1}
    {u w : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hsol : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p U t0 (t0+τ) w G)
    (hsourceShare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (-5:ℝ) 1,
      (fun x => w (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U] (P.interior t : PParabolic.Space n → ℝ))
    (huserShare : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) 1,
      (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (8*L))]
        (P t : PParabolic.Space n → ℝ))
    (hucont : ContinuousOn u (PParabolic.euclideanBall (8*L) ×ˢ Icc (-5:ℝ) 1))
    (hUopen : IsOpen U) (hUD : U ⊆ PParabolic.euclideanBall (8*L))
    (htwindow : Icc t0 (t0+τ) ⊆ Icc (-9/2:ℝ) (-3/2)) :
    w =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U t0 (t0+τ)] u := by
  have hinterval : Ioo t0 (t0+τ) ⊆ Ioo (-5:ℝ) 1 := by
    intro t ht
    have htcc : t ∈ Icc t0 (t0+τ) := ⟨ht.1.le,ht.2.le⟩
    have h := htwindow htcc
    constructor <;> linarith [h.1,h.2]
  let Q : ℝ → Prop := fun t =>
    if ht : t ∈ Ioo (-5:ℝ) 1 then
      (fun x => w (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U]
        (P.interior ⟨t,ht.1,ht.2⟩ : PParabolic.Space n → ℝ)
    else True
  have hsourceTime : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (-5:ℝ) 1, Q t.val := by
    filter_upwards [hsourceShare] with t ht
    simpa only [Q,dif_pos t.property] using ht
  have hsourceReal := (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff).mp hsourceTime
  have hsourceLocal := ae_mono (Measure.restrict_mono hinterval le_rfl) hsourceReal
  have hsections : ∀ᵐ t ∂volume.restrict (Ioo t0 (t0+τ)),
      ∀ᵐ x ∂volume.restrict U, w (x,t) = u (x,t) := by
    filter_upwards [hsourceLocal,ae_restrict_mem measurableSet_Ioo] with t hwt ht
    have htcc : t ∈ Icc t0 (t0+τ) := ⟨ht.1.le,ht.2.le⟩
    have hwindow := htwindow htcc
    have hbig : t ∈ Ioo (-5:ℝ) 1 := by constructor <;> linarith [hwindow.1,hwindow.2]
    have hwt' : (fun x => w (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U]
        (P.interior ⟨t,hbig.1,hbig.2⟩ : PParabolic.Space n → ℝ) := by
      simpa only [Q,dif_pos hbig] using hwt
    let tc : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) 1 := ⟨t,by linarith [hwindow.1],by linarith [hwindow.2]⟩
    have huser := ae_mono (Measure.restrict_mono hUD le_rfl) (huserShare tc)
    have htimeVal : (P.interior ⟨t,hbig.1,hbig.2⟩ : PParabolic.Space n → ℝ) =
        (P tc : PParabolic.Space n → ℝ) := by rfl
    filter_upwards [hwt',huser] with x hxw hxu
    exact hxw.trans ((congrFun htimeVal x).trans hxu.symm)
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U t0 (t0+τ) =
      (volume.restrict U).prod (volume.restrict (Ioo t0 (t0+τ))) := rfl
  have hwmeas : AEStronglyMeasurable w
      ((volume.restrict U).prod (volume.restrict (Ioo t0 (t0+τ)))) := by
    rw [← hμ]
    exact hsol.toHasLocalEnergy.value_aestronglyMeasurable
  have hucontLocal : ContinuousOn u (U ×ˢ Ioo t0 (t0+τ)) := by
    apply hucont.mono
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    refine ⟨hUD hx,?_⟩
    have htcc : t ∈ Icc t0 (t0+τ) := ⟨ht.1.le,ht.2.le⟩
    have h := htwindow htcc
    exact ⟨by linarith [h.1],by linarith [h.2]⟩
  have humeas : AEStronglyMeasurable u
      ((volume.restrict U).prod (volume.restrict (Ioo t0 (t0+τ)))) := by
    have hset : MeasurableSet (U ×ˢ Ioo t0 (t0+τ)) :=
      hUopen.measurableSet.prod isOpen_Ioo.measurableSet
    have hcontMeas : AEStronglyMeasurable u
        (volume.restrict (U ×ˢ Ioo t0 (t0+τ))) :=
      hucontLocal.aestronglyMeasurable hset
    have hmeasure : (volume.restrict U).prod (volume.restrict (Ioo t0 (t0+τ))) =
        volume.restrict (U ×ˢ Ioo t0 (t0+τ)) := by
      rw [Measure.prod_restrict,← Measure.volume_eq_prod]
    rw [← hmeasure] at hcontMeas
    exact hcontMeas
  have hprod := PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_eq_of_spatial_sections hwmeas humeas hsections
  rw [hμ]
  exact hprod


private theorem physicalBall_toReal_ratio {n : ℕ} (xi : PParabolic.Space n)
    {L r : ℝ} (hL : 0 < L) (hr : 0 < r) :
    (volume (PParabolic.euclideanBall (n := n) L)).toReal /
      (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall xi (2*r))).toReal = (L/(2*r))^n := by
  rw [← PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero (n := n) L,
    PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.physicalBall_volume_toReal (0 : PParabolic.Space n) hL,
    PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.physicalBall_volume_toReal xi (mul_pos (by norm_num : (0:ℝ)<2) hr),
    div_pow]
  have hv : (volume (PParabolic.euclideanBall (n := n) 1)).toReal ≠ 0 := by
    exact ne_of_gt (by
      simpa only [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero] using
        PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.physicalBall_volume_pos (0 : PParabolic.Space n) (by norm_num : (0:ℝ)<1))
  field_simp

private theorem original_degenerate_local_average_bound
    {n : ℕ} (L : ℝ) (hL : 4 < L) (a : ℝ) (ha : 0 ≤ a)
    (A : ℝ) (_hA : 0 ≤ A) (u : PParabolic.Space n × ℝ → ℝ)
    (hucont : ContinuousOn u (PParabolic.euclideanBall (8*L) ×ˢ Icc (-5:ℝ) 1))
    (hubound : ∀ y ∈ PParabolic.euclideanBall (8*L) ×ˢ Icc (-5:ℝ) 1,
      0 ≤ u y ∧ u y ≤ a)
    (hglobal : ∀ t ∈ Icc (-9/2:ℝ) (-3/2),
      (volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) L)).toReal⁻¹ *
        ∫ x in PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) L, u (x,t) ≤ A)
    (xi : PParabolic.Space n) (hxi : 19/16 ≤ PParabolic.spatialLength xi ∧ PParabolic.spatialLength xi ≤ 29/16)
    (t0 τ : ℝ) (hwindow : Icc t0 (t0+τ) ⊆ Icc (-9/2:ℝ) (-3/2))
    (hτ : 0 < τ) (w : PParabolic.Space n × ℝ → ℝ)
    (hwu : w =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
      (PParabolic.FunctionSpaces.quantitativePhysicalBall xi (2*(1/256))) t0 (t0+τ)] u) :
    (∀ᵐ t ∂volume.restrict (Ioo t0 (t0+τ)),
      (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall xi (2*(1/256)))).toReal⁻¹ *
        ∫ x in PParabolic.FunctionSpaces.quantitativePhysicalBall xi (2*(1/256)), w (x,t) ≤ A*(L/(2*(1/256)))^n) ∧
    (∀ᵐ t ∂volume.restrict (Ioo t0 (t0+τ)),
      0 ≤ (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall xi (2*(1/256)))).toReal⁻¹ *
        ∫ x in PParabolic.FunctionSpaces.quantitativePhysicalBall xi (2*(1/256)), w (x,t)) ∧
    essSup (fun t => (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall xi (2*(1/256)))).toReal⁻¹ *
      ∫ x in PParabolic.FunctionSpaces.quantitativePhysicalBall xi (2*(1/256)), w (x,t))
      (volume.restrict (Ioo t0 (t0+τ))) ≤ A*(L/(2*(1/256)))^n := by
  let B : Set (PParabolic.Space n) := PParabolic.FunctionSpaces.quantitativePhysicalBall xi (2*(1/256))
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall L
  have hBsubset : B ⊆ D := by
    intro x hx
    change PParabolic.spatialLength x < L
    have htri := spatialLength_sub_triangle x xi
    calc
      PParabolic.spatialLength x ≤ PParabolic.spatialLength (x-xi)+PParabolic.spatialLength xi := htri
      _ < 2*(1/256)+29/16 := add_lt_add_of_lt_of_le hx hxi.2
      _ < 2 := by norm_num
      _ < L := by linarith [hL]
  have hLpos : 0 < L := by linarith [hL]
  have hVglobal : 0 < (volume D).toReal := by
    change 0 < (volume (PParabolic.euclideanBall (n := n) L)).toReal
    rw [← PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero (n := n) L]
    exact PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.physicalBall_volume_pos (0 : PParabolic.Space n) hLpos
  have hVsmall : 0 < (volume B).toReal := by
    change 0 < (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall xi (2*(1/256)))).toReal
    exact PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.physicalBall_volume_pos xi (by norm_num : (0:ℝ)<2*(1/256))
  have hratio := physicalBall_toReal_ratio xi hLpos (by norm_num : (0:ℝ)<1/256)
  have hmeasure : volume.restrict B ≤ volume.restrict D :=
    Measure.restrict_mono hBsubset le_rfl
  have hsections := PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_spatial_sections hwu
  have htimeMass (t : ℝ) (ht : t ∈ Ioo t0 (t0+τ)) :
      t ∈ Icc (-9/2:ℝ) (-3/2) := by
    have h := hwindow ⟨ht.1.le,ht.2.le⟩
    exact ⟨h.1,h.2⟩
  have hglobalInt (t : ℝ) (ht : t ∈ Icc (-9/2:ℝ) (-3/2)) :
      Integrable (fun x => u (x,t)) (volume.restrict D) := by
    let : IsFiniteMeasure (volume.restrict D) :=
      isFiniteMeasure_restrict.mpr (PParabolic.Analysis.isBounded_euclideanBall L).measure_lt_top.ne
    have hcontSlice : ContinuousOn (fun x => u (x,t)) D := by
      apply hucont.comp (continuousOn_id.prodMk continuousOn_const)
      intro x hx
      have hx8 : x ∈ PParabolic.euclideanBall (8*L) := by
        change PParabolic.spatialLength x < 8*L
        exact hx.trans (by linarith [hL] : L < 8*L)
      have ht5 : t ∈ Icc (-5:ℝ) 1 := by constructor <;> linarith [ht.1,ht.2]
      exact ⟨hx8,ht5⟩
    have hsm : AEStronglyMeasurable (fun x => u (x,t)) (volume.restrict D) :=
      hcontSlice.aestronglyMeasurable (PParabolic.Analysis.isOpen_euclideanBall L).measurableSet
    have hboundAE : ∀ᵐ x ∂volume.restrict D, ‖u (x,t)‖ ≤ a := by
      filter_upwards [ae_restrict_mem (PParabolic.Analysis.isOpen_euclideanBall L).measurableSet] with x hx
      have hu := hubound (x,t) ⟨by
        change PParabolic.spatialLength x < 8*L
        exact hx.trans (by linarith [hL] : L < 8*L), by
        constructor <;> linarith [ht.1,ht.2]⟩
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith [ha,hu.1],hu.2⟩
    exact Integrable.of_bound hsm a hboundAE
  have hmassSmall (t : ℝ) (ht : t ∈ Icc (-9/2:ℝ) (-3/2)) :
      ∫ x in B, u (x,t) ≤ A*(volume D).toReal := by
    have hmass0 := hglobal t ht
    have hmassD : (volume D).toReal⁻¹ * ∫ x in D, u (x,t) ≤ A := by
      dsimp only [D]
      rw [show PParabolic.euclideanBall (n := n) L = PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) L from
        (PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq (n := n) L).symm]
      exact hmass0
    have hnonneg : ∀ᵐ x ∂volume.restrict D, 0 ≤ u (x,t) := by
      filter_upwards [ae_restrict_mem (PParabolic.Analysis.isOpen_euclideanBall L).measurableSet] with x hx
      have hx8 : x ∈ PParabolic.euclideanBall (8*L) := by
        change PParabolic.spatialLength x < 8*L
        exact hx.trans (by linarith [hL] : L < 8*L)
      exact (hubound (x,t) ⟨hx8,by constructor <;> linarith [ht.1,ht.2]⟩).1
    have hIsmall := integral_mono_measure hmeasure hnonneg (hglobalInt t ht)
    have hId := (inv_mul_le_iff₀ hVglobal).mp hmassD
    exact hIsmall.trans (by simpa only [mul_comm A] using hId)
  have hAvgBound : ∀ᵐ t ∂volume.restrict (Ioo t0 (t0+τ)),
      (volume B).toReal⁻¹ * ∫ x in B, w (x,t) ≤ A*(L/(2*(1/256)))^n := by
    filter_upwards [hsections,ae_restrict_mem measurableSet_Ioo] with t hsection ht
    have htglobal := htimeMass t ht
    have hEq : (∫ x in B, w (x,t)) = ∫ x in B, u (x,t) :=
      integral_congr_ae hsection
    rw [hEq]
    calc
      (volume B).toReal⁻¹ * ∫ x in B, u (x,t) ≤
          (volume B).toReal⁻¹ * (A*(volume D).toReal) :=
        mul_le_mul_of_nonneg_left (hmassSmall t htglobal) (inv_nonneg.mpr hVsmall.le)
      _ = A*((volume D).toReal/(volume B).toReal) := by rw [div_eq_mul_inv]; ring
      _ = A*(L/(2*(1/256)))^n := by rw [hratio]
  have hAvgNonneg : ∀ᵐ t ∂volume.restrict (Ioo t0 (t0+τ)),
      0 ≤ (volume B).toReal⁻¹ * ∫ x in B, w (x,t) := by
    filter_upwards [hsections,ae_restrict_mem measurableSet_Ioo] with t hsection ht
    have htglobal := htimeMass t ht
    have hu0 : ∀ᵐ x ∂volume.restrict B, 0 ≤ u (x,t) := by
      filter_upwards [ae_restrict_mem (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall xi (2*(1/256))).measurableSet] with x hx
      have hxD : x ∈ PParabolic.euclideanBall (8*L) := (hBsubset hx).trans
        (by linarith [hL] : L < 8*L)
      exact (hubound (x,t) ⟨hxD,by constructor <;> linarith [htglobal.1,htglobal.2]⟩).1
    have hwi := integral_congr_ae hsection
    rw [hwi]
    exact mul_nonneg (inv_nonneg.mpr hVsmall.le)
      (integral_nonneg_of_ae hu0)
  have htimeNe : volume.restrict (Ioo t0 (t0+τ)) ≠ 0 := by
    intro hz
    have hzero := Measure.restrict_eq_zero.mp hz
    rw [Real.volume_Ioo,ENNReal.ofReal_eq_zero] at hzero
    exact (sub_pos.mpr (lt_add_of_pos_right t0 hτ)).not_ge hzero
  let : NeBot (ae (volume.restrict (Ioo t0 (t0+τ)))) := ae_neBot.mpr htimeNe
  refine ⟨hAvgBound,hAvgNonneg,?_⟩
  exact essSup_le_of_ae_le _ hAvgBound
    (isCoboundedUnder_le_of_eventually_le (ae (volume.restrict (Ioo t0 (t0+τ)))) hAvgNonneg)




/-- Structural constants for the original degenerate reception solution. Each
annular cylinder satisfies the physical energy estimate for the raw source-free
solution. -/
private theorem exists_original_penalty_E13_annular_cylinder_bound
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val) :
    ∃ κ L A C0 K : ℝ, 0 < κ ∧ 4 < L ∧
      4 ≤ κ*(2:ℝ)^(2-p.val)*(4*L)^p.val ∧
      2 ≤ κ*(2*L)^p.val ∧ 0 ≤ A ∧ 0 < C0 ∧ 0 ≤ K ∧
      ∀ (a : ℝ), 0 ≤ a → ∀ (N : ℕ), 1 ≤ N →
      ∀ (ψ : PParabolic.Space n × ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) ψ →
        HasCompactSupport ψ →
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
        (∀ y ∈ PParabolic.euclideanBall (8*L) ×ˢ Icc (-5:ℝ) 1,
          0 ≤ u y ∧ u y ≤ a) →
        sInf ((fun x : PParabolic.Space n => u (x,-1)) '' PParabolic.euclideanBall (2*L)) ≤ 1 →
        ∀ (xi : PParabolic.Space n), 19/16 ≤ PParabolic.spatialLength xi → PParabolic.spatialLength xi ≤ 29/16 →
        ∀ (t0 τ : ℝ), Icc t0 (t0+τ) ⊆ Icc (-9/2:ℝ) (-3/2) → 0 < τ →
        essSup u (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.FunctionSpaces.quantitativePhysicalBall xi (1/256))
          (t0+τ/2) (t0+τ)) ≤
          C0*((1/256)^p.val/τ)^(1/(p.val-2)) +
            C0*τ/(1/256)^p.val*K^(p.val-1) := by
  obtain ⟨κ,L,A,hκ,hL,hclock1,hclock2,hA,hMass⟩ :=
    exists_original_degenerate_receiver_earlier_average_bound n hn p hp2
  obtain ⟨C0,hC0,hE13⟩ :=
    PParabolic.IsWeakSubsolution.localUpperBound_degenerate n hn p hp2
  let K : ℝ := A*(L/(2*(1/256)))^n
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨κ,L,A,C0,K,hκ,hL,hclock1,hclock2,hA,hC0,hK,?_⟩
  intro a ha N hN ψ hψ hcψ hψsupport hψbound P hP u hucont hushare hubound hsmall
  have hglobal : ∀ t ∈ Icc (-9/2:ℝ) (-3/2),
      (volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) L)).toReal⁻¹ *
        ∫ x in PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) L, u (x,t) ≤ A :=
    hMass a ha N hN ψ hψ hcψ hψsupport hψbound P hP u hucont hushare hubound hsmall
  intro xi hxiLower hxiUpper t0 τ hwindow hτ
  have hxi : 19/16 ≤ PParabolic.spatialLength xi ∧ PParabolic.spatialLength xi ≤ 29/16 :=
    ⟨hxiLower,hxiUpper⟩
  obtain ⟨w,G,hsol,hsourceShare⟩ :=
    original_penalty_source_free_annular_cylinder n hn p hp2 L hL a ha N ψ hψ
      hcψ hψsupport hψbound P hP u hushare hubound xi hxi t0 τ hwindow hτ
  let U : Set (PParabolic.Space n) := PParabolic.FunctionSpaces.quantitativePhysicalBall xi (2*(1/256))
  have hUopen : IsOpen U := PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall xi (2*(1/256))
  have hUD : U ⊆ PParabolic.euclideanBall (8*L) := by
    intro x hx
    change PParabolic.spatialLength x < 8*L
    have htri := spatialLength_sub_triangle x xi
    calc
      PParabolic.spatialLength x ≤ PParabolic.spatialLength (x-xi)+PParabolic.spatialLength xi := htri
      _ < 2*(1/256)+29/16 := add_lt_add_of_lt_of_le hx hxiUpper
      _ < 2 := by norm_num
      _ < 8*L := by nlinarith [hL]
  have hwu := sourcefree_value_eq_original_ae hsol hsourceShare hushare hucont
    hUopen hUD hwindow
  have hmu : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U t0 (t0+τ) =
      volume.restrict (U ×ˢ Ioo t0 (t0+τ)) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
  have hboundU : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U t0 (t0+τ),
      0 ≤ u y ∧ u y ≤ a := by
    rw [hmu]
    filter_upwards [ae_restrict_mem (hUopen.prod isOpen_Ioo).measurableSet] with y hy
    rcases y with ⟨x,t⟩
    rcases hy with ⟨hx,ht⟩
    have htOrig : t ∈ Icc (-5:ℝ) 1 := by
      have h := hwindow ⟨ht.1.le,ht.2.le⟩
      constructor <;> linarith [h.1,h.2]
    exact hubound (x,t) ⟨hUD hx,htOrig⟩
  have hboundW : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U t0 (t0+τ),
      0 ≤ w y ∧ w y ≤ a := by
    filter_upwards [hwu,hboundU] with y hyw hy
    rw [hyw]
    exact hy
  have hAvg := original_degenerate_local_average_bound L hL a ha A hA u
    hucont hubound hglobal xi hxi t0 τ hwindow hτ w hwu
  rcases hAvg with ⟨hAvgBound,hAvgNonneg,hAvgSup⟩
  have htimeNe : volume.restrict (Ioo t0 (t0+τ)) ≠ 0 := by
    intro hz
    have hzero := Measure.restrict_eq_zero.mp hz
    rw [Real.volume_Ioo,ENNReal.ofReal_eq_zero] at hzero
    exact (sub_pos.mpr (lt_add_of_pos_right t0 hτ)).not_ge hzero
  let : NeBot (ae (volume.restrict (Ioo t0 (t0+τ)))) := ae_neBot.mpr htimeNe
  have hboundedUnder := isBoundedUnder_of_eventually_le hAvgBound
  have haeSup := ae_le_essSup hboundedUnder
  obtain ⟨t,htnonneg,htsup⟩ := (hAvgNonneg.and haeSup).exists
  have hAvgSup0 : 0 ≤ essSup
      (fun t => (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall xi (2*(1/256)))).toReal⁻¹ *
        ∫ x in PParabolic.FunctionSpaces.quantitativePhysicalBall xi (2*(1/256)), w (x,t))
      (volume.restrict (Ioo t0 (t0+τ))) := htnonneg.trans htsup
  have hq : 0 < p.val-1 := sub_pos.mpr p.one_lt
  have hpow := Real.rpow_le_rpow hAvgSup0 hAvgSup hq.le
  have hlocal := (PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution.Internal.toSubsolution (h := hsol))
  have hE13 := hE13 xi t0 (1/256) τ τ (by norm_num : (0:ℝ)<1/256) hτ le_rfl
    w G hlocal a hboundW
  have hcoef : 0 ≤ C0*τ/(1/256)^p.val :=
    div_nonneg (mul_nonneg hC0.le hτ.le)
      (Real.rpow_nonneg (by norm_num : (0:ℝ)≤1/256) _)
  have hboundWsup : essSup w
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.FunctionSpaces.quantitativePhysicalBall xi (1/256))
        (t0+τ/2) (t0+τ)) ≤
        C0*((1/256)^p.val/τ)^(1/(p.val-2)) +
          C0*τ/(1/256)^p.val*K^(p.val-1) := by
    calc
      essSup w
          (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.FunctionSpaces.quantitativePhysicalBall xi (1/256))
            (t0+τ/2) (t0+τ)) ≤
          C0*((1/256)^p.val/τ)^(1/(p.val-2)) +
            C0*τ/(1/256)^p.val *
              (essSup (fun t => (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall xi (2*(1/256)))).toReal⁻¹ *
                ∫ x in PParabolic.FunctionSpaces.quantitativePhysicalBall xi (2*(1/256)), w (x,t))
                (volume.restrict (Ioo t0 (t0+τ))))^(p.val-1) := hE13
      _ ≤ C0*((1/256)^p.val/τ)^(1/(p.val-2)) +
            C0*τ/(1/256)^p.val*K^(p.val-1) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hpow hcoef)
  have hballSub : PParabolic.FunctionSpaces.quantitativePhysicalBall xi (1/256) ⊆ U := by
    intro x hx
    change PParabolic.spatialLength (x-xi) < 2*(1/256)
    exact lt_of_lt_of_le hx (by norm_num)
  have htimeSub : Ioo (t0+τ/2) (t0+τ) ⊆ Ioo t0 (t0+τ) := by
    intro t ht
    exact ⟨by nlinarith [hτ,ht.1],ht.2⟩
  have hwuReceiver := ae_mono (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono hballSub htimeSub) hwu
  rw [essSup_congr_ae hwuReceiver] at hboundWsup
  exact hboundWsup


private theorem pointwise_bound_of_receiver_essSup
    {n : ℕ} (u : PParabolic.Space n × ℝ → ℝ) (L a : ℝ)
    (hucont : ContinuousOn u (PParabolic.euclideanBall (8*L) ×ˢ Icc (-5:ℝ) 1))
    (hubound : ∀ y ∈ PParabolic.euclideanBall (8*L) ×ˢ Icc (-5:ℝ) 1,
      0 ≤ u y ∧ u y ≤ a)
    (xi : PParabolic.Space n) (r b c M : ℝ)
    (hball : PParabolic.FunctionSpaces.quantitativePhysicalBall xi r ⊆ PParabolic.euclideanBall (8*L))
    (htime : Ioo b c ⊆ Icc (-5:ℝ) 1)
    (hess : essSup u (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.FunctionSpaces.quantitativePhysicalBall xi r) b c) ≤ M) :
    ∀ y ∈ PParabolic.spaceTimeCylinder (PParabolic.FunctionSpaces.quantitativePhysicalBall xi r) b c, u y ≤ M := by
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.FunctionSpaces.quantitativePhysicalBall xi r) b c =
      volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall xi r ×ˢ Ioo b c) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
  have hupper : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.FunctionSpaces.quantitativePhysicalBall xi r) b c,
      u y ≤ a := by
    rw [hμ]
    filter_upwards [ae_restrict_mem
      ((PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall xi r).prod isOpen_Ioo).measurableSet] with y hy
    rcases y with ⟨x,t⟩
    rcases hy with ⟨hx,ht⟩
    exact (hubound (x,t) ⟨hball hx,htime ht⟩).2
  have haeSup := ae_le_essSup (isBoundedUnder_of_eventually_le hupper)
  have hbound : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.FunctionSpaces.quantitativePhysicalBall xi r) b c,
      u y ≤ M := haeSup.mono (fun _ hy => hy.trans hess)
  have hcont : ContinuousOn u
      (PParabolic.spaceTimeCylinder (PParabolic.FunctionSpaces.quantitativePhysicalBall xi r) b c) := by
    apply hucont.mono
    intro y hy
    exact ⟨hball hy.1,htime hy.2⟩
  exact PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.pointwise_le_of_ae
    (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall xi r) hcont hbound

/-- The original degenerate reception solution has a structural height bound
on the complete closed outer annulus and time interval. The compact set is
covered by finitely many cylinders of fixed radius. -/
theorem _root_.PParabolic.Boundary.Internal.LocalEnergy.Degenerate.Reception.exists_original_degenerate_reception_annular_height
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val) :
    ∃ κ L A C0 K C : ℝ, 0 < κ ∧ 4 < L ∧
      4 ≤ κ*(2:ℝ)^(2-p.val)*(4*L)^p.val ∧
      2 ≤ κ*(2*L)^p.val ∧ 0 ≤ A ∧ 0 < C0 ∧ 0 ≤ K ∧ 0 < C ∧
      ∀ (a : ℝ), 0 ≤ a → ∀ (N : ℕ), 1 ≤ N →
      ∀ (ψ : PParabolic.Space n × ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) ψ →
        HasCompactSupport ψ →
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
        (∀ y ∈ PParabolic.euclideanBall (8*L) ×ˢ Icc (-5:ℝ) 1,
          0 ≤ u y ∧ u y ≤ a) →
        sInf ((fun x : PParabolic.Space n => u (x,-1)) '' PParabolic.euclideanBall (2*L)) ≤ 1 →
        ∀ y ∈ PParabolic.Regularity.Internal.LocalEnergy.Annular.closedOuterAnnulus n ×ˢ
            PParabolic.Regularity.Internal.LocalEnergy.Annular.closedOuterTime, u y ≤ C := by
  obtain ⟨κ,L,A,C0,K,hκ,hL,hclock1,hclock2,hA,hC0,hK,hCylinder⟩ :=
    Wiener.LocalEnergy.Degenerate.Reception.exists_original_penalty_E13_annular_cylinder_bound n hn p hp2
  let ρ : ℝ := 1/256
  let h : ℝ := ρ^p.val
  let C : ℝ := C0*(1/4)^(1/(p.val-2)) + 4*C0*K^(p.val-1)
  have hρ : 0 < ρ := by norm_num [ρ]
  have hρle : ρ ≤ 1 := by norm_num [ρ]
  have hhpow : h ≤ (1/256:ℝ)^(2:ℝ) := by
    dsimp only [h,ρ]
    exact Real.rpow_le_rpow_of_exponent_ge
      (by norm_num : (0:ℝ)<1/256) (by norm_num : (1/256:ℝ)≤1)
      (by linarith [hp2] : (2:ℝ)≤p.val)
  have hhsmall : 4*h < 1/32 := by
    dsimp only [h]
    calc
      4*(ρ^p.val) ≤ 4*(1/256:ℝ)^2 := mul_le_mul_of_nonneg_left hhpow (by norm_num)
      _ < 1/32 := by norm_num
  have hh : 0 < h := Real.rpow_pos_of_pos hρ _
  have hC : 0 < C := by
    dsimp only [C]
    positivity
  refine ⟨κ,L,A,C0,K,C,hκ,hL,hclock1,hclock2,hA,hC0,hK,hC,?_⟩
  intro a ha N hN ψ hψ hcψ hψsupport hψbound P hP u hucont hushare hubound hsmall
  let Ω : Set (PParabolic.Space n × ℝ) :=
    PParabolic.Regularity.Internal.LocalEnergy.Annular.closedOuterAnnulus n ×ˢ
      PParabolic.Regularity.Internal.LocalEnergy.Annular.closedOuterTime
  have hΩcompact : IsCompact Ω := by
    exact (PParabolic.Regularity.Internal.LocalEnergy.Annular.isCompact_closedOuterAnnulus n).prod isCompact_Icc
  let V : Ω → Set (PParabolic.Space n × ℝ) := fun z =>
    PParabolic.spaceTimeCylinder (PParabolic.FunctionSpaces.quantitativePhysicalBall z.val.1 ρ) (z.val.2-h) (z.val.2+h)
  have hVopen (z : Ω) : IsOpen (V z) :=
    (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall z.val.1 ρ).prod isOpen_Ioo
  have hVcover : Ω ⊆ ⋃ z : Ω, V z := by
    intro y hy
    refine Set.mem_iUnion.mpr ⟨⟨y,hy⟩,?_⟩
    change y.1 ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall y.1 ρ ∧
      y.2 ∈ Ioo (y.2-h) (y.2+h)
    constructor
    · change PParabolic.spatialLength (y.1-y.1) < ρ
      simpa [PParabolic.Analysis.spatialLength_eq_norm] using hρ
    · constructor <;> linarith [hh]
  obtain ⟨S,hS⟩ := hΩcompact.elim_finite_subcover V hVopen hVcover
  intro y hy
  obtain ⟨z,hzS,hyV⟩ := Set.mem_iUnion₂.mp (hS hy)
  have hxiSet : z.val.1 ∈ PParabolic.Regularity.Internal.LocalEnergy.Annular.closedOuterAnnulus n := z.property.1
  have htSet : z.val.2 ∈ PParabolic.Regularity.Internal.LocalEnergy.Annular.closedOuterTime := z.property.2
  let xi : PParabolic.Space n := z.val.1
  let t : ℝ := z.val.2
  have hwindow : Icc (t-3*h) (t+h) ⊆ Icc (-9/2:ℝ) (-3/2) := by
    intro s hs
    have hlow : -9/2 ≤ t-3*h := by
      dsimp only [t]
      have h3 : 3*h ≤ 5/16 := by nlinarith [hhsmall]
      linarith [htSet.1,h3]
    have hhigh : t+h ≤ -3/2 := by
      dsimp only [t]
      have h1 : h ≤ 1/16 := by nlinarith [hhsmall]
      linarith [htSet.2,h1]
    exact ⟨hlow.trans hs.1,hs.2.trans hhigh⟩
  have hwindow' : Icc (t-3*h) ((t-3*h)+4*h) ⊆ Icc (-9/2:ℝ) (-3/2) := by
    simpa only [show (t-3*h)+4*h=t+h by ring] using hwindow
  have hE13 : essSup u
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.FunctionSpaces.quantitativePhysicalBall xi ρ) (t-h) (t+h)) ≤ C := by
    have hτ : 0 < 4*h := mul_pos (by norm_num) hh
    have hlocal := hCylinder a ha N hN ψ hψ hcψ hψsupport hψbound P hP
      u hucont hushare hubound hsmall xi hxiSet.1 hxiSet.2 (t-3*h) (4*h) hwindow' hτ
    have hstart : (t-3*h)+(4*h)/2 = t-h := by ring
    have hend : (t-3*h)+4*h = t+h := by ring
    have hfirst : (1/256:ℝ)^p.val/(4*h) = 1/4 := by
      dsimp only [h,ρ]
      field_simp [ne_of_gt (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<1/256) p.val)]
    have hsecond : (4*h)/(1/256:ℝ)^p.val = 4 := by
      dsimp only [h,ρ]
      field_simp [ne_of_gt (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<1/256) p.val)]
    have hrhs : C0*((1/256:ℝ)^p.val/(4*h))^(1/(p.val-2)) +
        C0*(4*h)/(1/256:ℝ)^p.val*K^(p.val-1) = C := by
      dsimp only [C]
      rw [hfirst]
      have hsecondTerm : C0 * (4*h) / (1/256:ℝ)^p.val * K^(p.val-1) =
          4*C0*K^(p.val-1) := by
        calc
          C0 * (4*h) / (1/256:ℝ)^p.val * K^(p.val-1) =
              C0 * ((4*h)/(1/256:ℝ)^p.val) * K^(p.val-1) := by ring
          _ = C0 * 4 * K^(p.val-1) := by rw [hsecond]
          _ = 4*C0*K^(p.val-1) := by ring
      rw [hsecondTerm]
    rw [← hstart,← hend]
    calc
      _ ≤ C0*((1/256:ℝ)^p.val/(4*h))^(1/(p.val-2)) +
          C0*(4*h)/(1/256:ℝ)^p.val*K^(p.val-1) := hlocal
      _ = C := hrhs
  have hball : PParabolic.FunctionSpaces.quantitativePhysicalBall xi ρ ⊆ PParabolic.euclideanBall (8*L) := by
    intro x hx
    change PParabolic.spatialLength x < 8*L
    have htri := Wiener.LocalEnergy.Degenerate.Reception.spatialLength_sub_triangle x xi
    calc
      PParabolic.spatialLength x ≤ PParabolic.spatialLength (x-xi)+PParabolic.spatialLength xi := htri
      _ < ρ+29/16 := add_lt_add_of_lt_of_le hx hxiSet.2
      _ < 2 := by norm_num [ρ]
      _ < 8*L := by nlinarith [hL]
  have htime : Ioo (t-h) (t+h) ⊆ Icc (-5:ℝ) 1 := by
    intro s hs
    rcases hs with ⟨hslo,hshi⟩
    constructor
    ·
      have h1 : h ≤ 1/16 := by nlinarith [hhsmall]
      linarith [htSet.1,h1,hslo]
    ·
      linarith [htSet.2,hh,hshi]
  have hpoint := Wiener.LocalEnergy.Degenerate.Reception.pointwise_bound_of_receiver_essSup u L a hucont hubound
    xi ρ (t-h) (t+h) C hball htime hE13
  exact hpoint y hyV

end Wiener.LocalEnergy.Degenerate.Reception
end
