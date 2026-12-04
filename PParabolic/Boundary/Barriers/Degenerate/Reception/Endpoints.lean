/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.MovingBoundaryLayer
public import PParabolic.Regularity.Degenerate.PlateauComplement
public import PParabolic.Regularity.Degenerate.PersistenceComposition
public import PParabolic.Regularity.Degenerate.SourceEnergyData
public import PParabolic.Regularity.Degenerate.PositiveLevelPersistence
public import PParabolic.Regularity.Singular.PlateauBarrier
public import PParabolic.Obstacle.Penalty.ContinuousObstacleSource
public import PParabolic.Regularity.Singular.Lower.Exponent
public import PParabolic.Analysis.PositivePartEnergy
public import PParabolic.Elliptic.EllipticBoundaryDecay.SingularClock
public import PParabolic.Regularity.Singular.Comparison.Nested
public import PParabolic.Equation.Replacement.Order.BoundaryNorm
public import PParabolic.Equation.Weak.Testing.NonlinearTests
public import PParabolic.Equation.Weak.TruncatedEnergyOpen
public import PParabolic.Equation.Evolution.TruncationDissipativity
public import PParabolic.Equation.Weak.Trace.Coherence
import PParabolic.Regularity.Singular.Reception.Estimate
import PParabolic.Regularity.Degenerate.Cold.PlateauPersistenceComposition
import PParabolic.Regularity.Upper.Energy.Dirichlet
import PParabolic.Equation.Weak.ContinuousSubsolutionMaximum
import PParabolic.Supersolutions.Explicit.BottomPowerBarriers
import PParabolic.Supersolutions.Comparison.ContinuousLocalComparison
public import PParabolic.Regularity.Singular.Mass.Restart
public import PParabolic.Regularity.Plateau.EnergyPaths
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy

public section
noncomputable section
open Set MeasureTheory Filter Wiener Wiener.Evolution Wiener.BoundaryTrace
open scoped Topology ENNReal
namespace Wiener.LocalEnergy.Degenerate




end Wiener.LocalEnergy.Degenerate

namespace Wiener.LocalEnergy.Singular

section RawBarrierComparison






end RawBarrierComparison
end Wiener.LocalEnergy.Singular

namespace Wiener.LocalEnergy



section PlateauSourceAdapters





end PlateauSourceAdapters

section EnergyRestriction
open Singular.Comparison





end EnergyRestriction










/-- The actual zero-data penalty equation and its continuous representative.
No order, energy estimate, or support conclusion is hidden in this carrier. -/
@[expose] def _root_.PParabolic.Boundary.Internal.LocalEnergy.IsContinuousZeroDataPenalty {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) (b T : ℝ) (hbt : b < T)
    (N : ℝ) (ψ u : PParabolic.Space n × ℝ → ℝ) : Prop :=
  ContinuousOn u (D ×ˢ Icc b T) ∧
  ∃ P : PParabolic.FunctionSpaces.Evolution.HPath D b T,
    PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hbt 0
      (fun x t z => N * max (ψ (x,t.val)-max z 0) 0) P ∧
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
      (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (P t : PParabolic.Space n → ℝ)

theorem _root_.PParabolic.Boundary.Internal.LocalEnergy.continuous_penalty_homogeneous_after
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (D : Set (PParabolic.Space n))
    (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) (b T : ℝ) (hbt : b < T)
    (N : ℝ) (ψ u : PParabolic.Space n × ℝ → ℝ)
    (hpen : PParabolic.Boundary.Internal.LocalEnergy.IsContinuousZeroDataPenalty hn p D ho hb hp b T hbt N ψ u)
    (s : ℝ) (hbs : b ≤ s)
    (hzero : ∀ x : PParabolic.Space n, ∀ t ∈ Ioo s T, ψ (x,t) = 0) :
    ∃ (P : PParabolic.FunctionSpaces.Evolution.HPath D s T) (z : PParabolic.FunctionSpaces.Evolution.Time s T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
      (d : PParabolic.FunctionSpaces.Evolution.Time s T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb),
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp (fun _ _ _ => 0) P z d ∧
      ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime s T,
        (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (P t : PParabolic.Space n → ℝ) := by
  obtain ⟨P,hs,hshare⟩ := hpen.2
  obtain ⟨z,d,hw⟩ := hs.2
  have hr := PParabolic.Regularity.Internal.LocalEnergy.Singular.mass_restart_witness hw hbs
  have hg : (fun x (t : PParabolic.FunctionSpaces.Evolution.Time s T) (q : ℝ) =>
      N*max (ψ (x,t.val)-max q 0) 0) = (fun _ _ _ => (0:ℝ)) := by
    funext x t q
    rw [hzero x t.val t.property,zero_sub,
      max_eq_right (neg_nonpos.mpr (le_max_right q 0)),mul_zero]
  change PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp
    (fun x (t : PParabolic.FunctionSpaces.Evolution.Time s T) q => N*max (ψ (x,t.val)-max q 0) 0) _ _ _ at hr
  rw [hg] at hr
  refine ⟨_,_,_,hr,?_⟩
  intro t
  exact hshare (PParabolic.Regularity.Internal.LocalEnergy.Singular.massRestartClosedTime hbs t)


/-- Original normalized degenerate penalty solution; both endpoints are outputs.
The receiver slice is the source's already-established Step 4 datum. -/
private theorem exists_degenerate_reception_endpoint_radius (n : ℕ) (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val.val) :
    ∃ L : ℝ, 4 < L ∧ ∀ N a : ℝ, 0 ≤ N → 0 < a →
      ∀ ψ u : PParabolic.Space n × ℝ → ℝ,
      Continuous ψ →
      (∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) →
      (tsupport ψ ⊆ {y | PParabolic.spatialLength y.1 ≤ 9/8 ∧ y.2 ∈ Icc (-33/8) (-15/8)}) →
      PParabolic.Boundary.Internal.LocalEnergy.IsContinuousZeroDataPenalty hn p.val (PParabolic.euclideanBall (8*L))
        (PParabolic.Analysis.isOpen_euclideanBall _) (PParabolic.Analysis.isBounded_euclideanBall _) hp (-5) 1 (by norm_num) N ψ u →
      (∀ y ∈ PParabolic.euclideanBall (8*L) ×ˢ Icc (-5) 1, 0 ≤ u y ∧ u y ≤ a) →
      (∀ x ∈ PParabolic.euclideanBall (2*L), 1 < u (x,-1)) →
      (∀ x ∈ PParabolic.euclideanBall L, ∀ t ∈ Ioo (-1 : ℝ) 1, 1 ≤ u (x,t)) ∧
      (∀ x ∈ PParabolic.euclideanBall L, ∀ t ∈ Icc (-1 : ℝ) (1/2), 1 ≤ u (x,t)) := by 
  obtain ⟨κ,hκ,hpersist⟩ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_cold_plateau_persistence_constant n hn p.val p.property
  let L : ℝ := max 5 (2/κ)
  have hL5 : 5 ≤ L := le_max_left _ _
  have hL : 0 < L := lt_of_lt_of_le (by norm_num) hL5
  have hclock : 2 ≤ κ*(2*L)^p.val.val := by
    have hκL : 2 ≤ κ*L := by
      have hh := (div_le_iff₀ hκ).mp (le_max_right 5 (2/κ))
      simpa only [mul_comm] using hh
    have hpow : 2*L ≤ (2*L)^p.val.val :=
      by simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hL5] : 1 ≤ 2*L) p.val.one_lt.le
    have hh := mul_le_mul_of_nonneg_left hpow hκ.le
    nlinarith only [hκL,hh]
  refine ⟨L,by linarith only [hL5],?_⟩
  intro N a _hN _ha ψ u _hψ _hψbounds hψsupport hpen hubounds hrecv
  have hzero : ∀ x : PParabolic.Space n, ∀ t ∈ Ioo (-1:ℝ) 1, ψ (x,t) = 0 := by
    intro x t ht
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have hh := (hψsupport hmem).2.2
    linarith only [ht.1,hh]
  obtain ⟨P,z,d,hw,hshare⟩ := PParabolic.Boundary.Internal.LocalEnergy.continuous_penalty_homogeneous_after hn p.val
    (PParabolic.euclideanBall (8*L)) (PParabolic.Analysis.isOpen_euclideanBall _) (PParabolic.Analysis.isBounded_euclideanBall _) hp
    (-5) 1 (by norm_num) N ψ u hpen (-1) (by norm_num) hzero
  have hC : ContinuousOn u (PParabolic.euclideanBall (n := n) (8*L) ×ˢ Ioo (-1:ℝ) 1) :=
    hpen.1.mono (fun y hy => ⟨hy.1,by linarith only [hy.2.1],hy.2.2.le⟩)
  have hmeas : AEStronglyMeasurable u (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
      (PParabolic.euclideanBall (n := n) (8*L)) (-1) 1) := by
    rw [PParabolic.Regularity.LocalEnergy.Singular.Lower.cylinderMeasure_eq_restrict]
    exact hC.aestronglyMeasurable ((PParabolic.Analysis.isOpen_euclideanBall _).prod isOpen_Ioo).measurableSet
  obtain ⟨G,hraw,hpaths⟩ := PParabolic.Regularity.Internal.LocalEnergy.raw_data_of_shared_homogeneous_witness hn p.val
    (PParabolic.Analysis.isOpen_euclideanBall _) (PParabolic.Analysis.isBounded_euclideanBall _) hp (by norm_num)
    P z d hw u hmeas hshare
  have hsmall : PParabolic.euclideanBall (n := n) (2*L) ⊆ PParabolic.euclideanBall (8*L) := by
    intro x hx
    exact hx.trans (by linarith only [hL] : 2*L < 8*L)
  have hraw' := PParabolic.IsWeakSupersolutionWith.restrict_open hraw
    (Set.prod_mono hsmall subset_rfl)
    ((PParabolic.Analysis.isOpen_euclideanBall (n := n) (2*L)).prod isOpen_Ioo)
  have hpaths' : PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p.val hp
      (PParabolic.euclideanBall (n := n) (2*L)) (-1) 1 u G := by
    intro E hoE hbE hcE hE a c hsa hac hcS
    exact hpaths E hoE hbE hcE (hE.trans hsmall) a c hsa hac hcS
  have hL2 := PParabolic.Regularity.Internal.LocalEnergy.localL2Path_of_shared_hpath P u hsmall le_rfl le_rfl
    (fun t => (hshare t).symm)
  have hbnd : ∃ M : ℝ, ∀ᵐ y ∂volume.restrict
      (PParabolic.euclideanBall (n := n) (2*L) ×ˢ Ioo (-1:ℝ) 1), 0 ≤ u y ∧ u y ≤ M := by
    refine ⟨a,?_⟩
    filter_upwards [ae_restrict_mem
      ((PParabolic.Analysis.isOpen_euclideanBall (n := n) (2*L)).prod isOpen_Ioo).measurableSet] with y hy
    exact hubounds y ⟨hsmall hy.1,by linarith only [hy.2.1],hy.2.2.le⟩
  have hinit : ∀ r : ℝ, 0 < r → r < 2*L →
      ∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall (n := n) r), 1 ≤ u (x,-1) := by
    intro r _hr hrL
    filter_upwards [ae_restrict_mem (PParabolic.Analysis.isOpen_euclideanBall (n := n) r).measurableSet] with x hx
    exact (hrecv x (hx.trans hrL)).le
  obtain ⟨_hae,_hslices,hcanonical⟩ := hpersist (2*L) (-1) 1 1 (by positivity)
    (by norm_num) (by norm_num) u G hraw' hpaths' hL2 hbnd hinit
  have hstop : min (1:ℝ) (-1+κ*1^(2-p.val.val)*(2*L)^p.val.val) = 1 := by
    rw [Real.one_rpow,mul_one,min_eq_left]
    linarith only [hclock]
  have hpoint : ∀ x ∈ PParabolic.euclideanBall (n := n) L, ∀ t ∈ Ioo (-1:ℝ) 1,
      1 ≤ u (x,t) := by
    intro x hx t ht
    have hx2 : x ∈ PParabolic.euclideanBall (n := n) (2*L) :=
      hx.trans (by linarith only [hL] : L < 2*L)
    let y : PParabolic.euclideanBall (n := n) (2*L) ×ˢ Ioo (-1:ℝ) 1 := ⟨(x,t),hx2,ht⟩
    have hrec : y.val ∈ PParabolic.euclideanBall ((2*L)/2) ×ˢ
        Ioo (-1:ℝ) (min 1 (-1+κ*1^(2-p.val.val)*(2*L)^p.val.val)) := by
      rw [hstop,show (2*L)/2=L by ring]
      exact ⟨hx,ht⟩
    have hh := hcanonical y hrec
    have hC' : ContinuousOn u (PParabolic.euclideanBall (n := n) (2*L) ×ˢ Ioo (-1:ℝ) 1) :=
      hC.mono (Set.prod_mono hsmall subset_rfl)
    have hOpen : IsOpen (PParabolic.euclideanBall (n := n) (2*L) ×ˢ Ioo (-1:ℝ) 1) :=
      (PParabolic.Analysis.isOpen_euclideanBall _).prod isOpen_Ioo
    rw [PParabolic.Analysis.LocalEnergy.Singular.Lower.essLiminf_eq_of_continuousAt _ hOpen u y
      ((hC' y.val y.property).continuousAt (hOpen.mem_nhds y.property))] at hh
    exact EReal.coe_le_coe_iff.mp hh
  refine ⟨hpoint,?_⟩
  intro x hx t ht
  rcases eq_or_lt_of_le ht.1 with heq | hlt
  · subst t
    exact (hrecv x (hx.trans (by linarith only [hL] : L < 2*L))).le
  · exact hpoint x hx t ⟨hlt,lt_of_le_of_lt ht.2 (by norm_num)⟩

/-- Original normalized singular penalty solution. Eta is chosen before N,a,
obstacle and solution; the whole closed receiving interval is output. -/
theorem _root_.PParabolic.Boundary.Internal.LocalEnergy.exists_singular_reception_endpoints (n : ℕ) (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // p.val < 2})
    (hpc : 2*(n:ℝ)/((n:ℝ)+1) < p.val.val)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val.val) :
    ∀ c1 : ℝ, 0 < c1 → c1 ≤ 1 →
    ∃ η : ℝ, 0 < η ∧ η < 1/4 ∧ ∀ N a : ℝ, 0 ≤ N → 0 < a →
      ∀ ψ u : PParabolic.Space n × ℝ → ℝ,
      Continuous ψ →
      (∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) →
      (tsupport ψ ⊆ {y | PParabolic.spatialLength y.1 ≤ 9/8 ∧ y.2 ∈ Icc (-33/8) (-15/8)}) →
      PParabolic.Boundary.Internal.LocalEnergy.IsContinuousZeroDataPenalty hn p.val (PParabolic.euclideanBall 64)
        (PParabolic.Analysis.isOpen_euclideanBall _) (PParabolic.Analysis.isBounded_euclideanBall _) hp (-5) 1 (by norm_num) N ψ u →
      (∀ y ∈ PParabolic.euclideanBall 64 ×ˢ Icc (-5) 1, 0 ≤ u y ∧ u y ≤ a) →
      (∀ x ∈ PParabolic.euclideanBall 2, c1 ≤ u (x,-η)) →
      (∀ x ∈ PParabolic.euclideanBall 1, ∀ t ∈ Icc (-η) η, c1/2 ≤ u (x,t)) := by
  intro c1 hc1 hc1le
  have hnReal : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hden : 0 < (n:ℝ)+1 := by positivity
  have hthresholdOne : 1 < 2*(n:ℝ)/((n:ℝ)+1) := by
    rw [lt_div_iff₀ hden]
    nlinarith only [hnReal]
  have hpone : 1 < p.val.val := lt_trans hthresholdOne hpc
  let d : ℝ := PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p.val
  have hd : 2 < d := by
    have hdenp : 0 < p.val.val-1 := by linarith only [hpone]
    dsimp only [d,PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower]
    exact (lt_div_iff₀ hdenp).2 (by nlinarith only [p.property])
  let R : ℝ := Real.sqrt 3
  have hR2 : R^2 = 3 := by
    dsimp only [R]
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have hR2pow : R^(2:ℝ) = 3 := by rw [Real.rpow_two,hR2]
  have hRpos : 0 < R := by
    dsimp only [R]
    exact Real.sqrt_pos.2 (by norm_num)
  have hR1 : 1 < R := by nlinarith only [hR2,hRpos]
  have hR2lt : R < 2 := by nlinarith only [hR2,hRpos]
  have hRpow : 3 ≤ R^d := by
    calc
      3 = R^(2:ℝ) := hR2pow.symm
      _ ≤ R^d := Real.rpow_le_rpow_of_exponent_le hR1.le
        (by linarith only [hd] : (2:ℝ) ≤ d)
  have hRpowpos : 0 < R^d := Real.rpow_pos_of_pos hRpos _
  let K : ℝ := c1/(R^d)
  have hK : 0 < K := div_pos hc1 hRpowpos
  have hKle : K ≤ c1/3 := by
    have hInv : 1/(R^d) ≤ 1/(3:ℝ) :=
      one_div_le_one_div_of_le (by norm_num) hRpow
    calc
      K = c1*(1/(R^d)) := by dsimp only [K]; ring
      _ ≤ c1*(1/3) := mul_le_mul_of_nonneg_left hInv hc1.le
      _ = c1/3 := by ring
  let L : ℝ := (n:ℝ)*(K*d)^(p.val.val-1)
  have hL : 0 < L := by
    dsimp only [L]
    apply mul_pos
    · exact_mod_cast (by omega : 0 < n)
    · exact Real.rpow_pos_of_pos (mul_pos hK (by linarith only [hd])) _
  let η : ℝ := min (1/8) (c1/(12*L))
  have hη : 0 < η := lt_min (by norm_num) (div_pos hc1 (mul_pos (by norm_num) hL))
  have hηquarter : η < 1/4 := (min_le_left _ _).trans_lt (by norm_num)
  have hetaLoss : 2*L*η ≤ c1/6 := by
    have he : η ≤ c1/(12*L) := by dsimp only [η]; exact min_le_right _ _
    have h2L : 0 ≤ 2*L := mul_nonneg (by norm_num) hL.le
    have hmul := mul_le_mul_of_nonneg_left he h2L
    calc
      2*L*η ≤ (2*L)*(c1/(12*L)) := hmul
      _ = c1/6 := by field_simp; ring
  refine ⟨η,hη,hηquarter,?_⟩
  intro N a hN ha ψ u hψ hψbounds hψsupport hpen hubounds hrecv
  have hzero : ∀ x : PParabolic.Space n, ∀ t ∈ Ioo (-η) 1, ψ (x,t) = 0 := by
    intro x t ht
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have hsupport := hψsupport hmem
    have hminus : (-1:ℝ) < t := by linarith only [hηquarter,ht.1]
    linarith only [hminus,hsupport.2.2]
  obtain ⟨P,z,dP,hw,hshare⟩ := PParabolic.Boundary.Internal.LocalEnergy.continuous_penalty_homogeneous_after hn p.val
    (PParabolic.euclideanBall 64) (PParabolic.Analysis.isOpen_euclideanBall _) (PParabolic.Analysis.isBounded_euclideanBall _) hp
    (-5) 1 (by norm_num) N ψ u hpen (-η) (by linarith only [hηquarter]) hzero
  have huC0 : ContinuousOn u
      (PParabolic.euclideanBall (n := n) 64 ×ˢ Ioo (-η) 1) :=
    hpen.1.mono (fun y hy => ⟨hy.1,by linarith only [hy.2.1,hηquarter],hy.2.2.le⟩)
  have humeas : AEStronglyMeasurable u
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) 64) (-η) 1) := by
    rw [PParabolic.Regularity.LocalEnergy.Singular.Lower.cylinderMeasure_eq_restrict]
    exact huC0.aestronglyMeasurable ((PParabolic.Analysis.isOpen_euclideanBall _).prod isOpen_Ioo).measurableSet
  obtain ⟨G,hraw,_hpaths⟩ := PParabolic.Regularity.Internal.LocalEnergy.raw_data_of_shared_homogeneous_witness hn p.val
    (PParabolic.Analysis.isOpen_euclideanBall _) (PParabolic.Analysis.isBounded_euclideanBall _) hp (by linarith only [hη])
    P z dP hw u humeas hshare
  have hball : PParabolic.euclideanBall (n := n) R ⊆ PParabolic.euclideanBall 64 := by
    intro x hx
    exact hx.trans (by linarith only [hR2lt] : R < 64)
  have htime : Ioo (-η) η ⊆ Ioo (-η) 1 :=
    Ioo_subset_Ioo le_rfl (by linarith only [hηquarter])
  have hrawR := hraw.restrict_open (Set.prod_mono hball htime)
    ((PParabolic.Analysis.isOpen_euclideanBall (n := n) R).prod isOpen_Ioo)
  have huWeak : PParabolic.IsWeakSupersolution p.val
      (PParabolic.euclideanBall (n := n) R ×ˢ Ioo (-η) η) u := (PParabolic.IsWeakSupersolutionWith.Internal.toOpenSupersolution (hu := hrawR))
  let W : PParabolic.Space n × ℝ → ℝ := fun y =>
    -PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p.val (0:PParabolic.Space n) (-η) K L y + c1
  have hweakBase : PParabolic.IsWeakSubsolution p.val univ
      (fun y => -PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p.val (0:PParabolic.Space n) (-η) K L y) :=
    (PParabolic.Equation.Internal.Comparison.bottom_power_barrier_weak_signs hn p.val (0:PParabolic.Space n) (-η) K L
      hK.le (by dsimp only [L]; exact le_rfl)).2.1
  obtain ⟨Gbase,hGbase,hineqBase⟩ := hweakBase.2
  have hcompact : IsCompact (closure (PParabolic.euclideanBall (n := n) R)) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure (PParabolic.Analysis.isBounded_euclideanBall R).closure
  have hlocalBase := PParabolic.IsWeakSubsolution.Internal.local_with_original_gradient hGbase hineqBase
    (PParabolic.Analysis.isOpen_euclideanBall (n := n) R) hcompact (a := -η) (b := η)
    (by linarith only [hη])
    (by intro y hy; exact Set.mem_univ _)
  have hlocalW : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p.val (PParabolic.euclideanBall (n := n) R)
      (-η) η W Gbase := by
    simpa only [W] using (PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution.Internal.add_const (h := hlocalBase.2) c1)
  have hweakW : PParabolic.IsWeakSubsolution p.val
      (PParabolic.euclideanBall (n := n) R ×ˢ Ioo (-η) η) W := (PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution.Internal.toOpenDomain (h := hlocalW))
  have hspatialContinuous : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply] using
      (PParabolic.HilbertVec.ofVecL n).continuous.norm
  have hclosureRadius : closure (PParabolic.euclideanBall (n := n) R) ⊆
      {x | PParabolic.spatialLength x ≤ R} := by
    apply closure_minimal
    · intro x hx
      change PParabolic.spatialLength x < R at hx
      exact hx.le
    · exact isClosed_le hspatialContinuous continuous_const
  have hclosureB2 : closure (PParabolic.euclideanBall (n := n) R) ⊆ PParabolic.euclideanBall 2 := by
    intro x hx
    exact lt_of_le_of_lt (hclosureRadius hx) hR2lt
  have hWcontinuous : ContinuousOn W
      (closure (PParabolic.euclideanBall (n := n) R) ×ˢ Icc (-η) η) := by
    have hBcont : Continuous
        (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p.val (0:PParabolic.Space n) (-η) K L) :=
      (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier_contDiff p.val (0:PParabolic.Space n) (-η) K L).continuous
    have hWc : Continuous W := by
      change Continuous (fun y =>
        -PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p.val (0:PParabolic.Space n) (-η) K L y + c1)
      exact hBcont.neg.add continuous_const
    exact hWc.continuousOn
  have huContinuous : ContinuousOn u
      (closure (PParabolic.euclideanBall (n := n) R) ×ˢ Icc (-η) η) := by
    apply hpen.1.mono
    intro y hy
    refine ⟨hclosureRadius hy.1 |>.trans_lt (by linarith only [hR2lt] : R < 64),?_,?_⟩
    · linarith only [hy.2.1,hηquarter]
    · linarith only [hy.2.2,hηquarter]
  have hKR : K*(R^d) = c1 := by
    dsimp only [K]
    exact div_mul_cancel₀ c1 hRpowpos.ne'
  have hdbar : p.val.val/(p.val.val-1) = d := by rfl
  have hbd : ∀ y ∈ (closure (PParabolic.euclideanBall (n := n) R) ×ˢ {-η}) ∪
      (frontier (PParabolic.euclideanBall (n := n) R) ×ˢ Icc (-η) η), W y ≤ u y := by
    intro y hy
    rcases hy with hy0 | hyL
    · rcases hy0 with ⟨hx,ht⟩
      have hW0 : W y = c1-(K*(PParabolic.spatialLength y.1)^d) := by
        dsimp only [W,PParabolic.Equation.Internal.Comparison.bottomPowerBarrier]
        rw [sub_zero,ht,hdbar]
        ring
      have hyrnon : 0 ≤ PParabolic.spatialLength y.1 := by
        rw [PParabolic.Analysis.spatialLength_eq_norm]
        exact norm_nonneg _
      have hKterm : 0 ≤ K*(PParabolic.spatialLength y.1)^d :=
        mul_nonneg hK.le (Real.rpow_nonneg hyrnon _)
      rw [hW0]
      have hrecv' := hrecv y.1 (hclosureB2 hx)
      have : c1-(K*(PParabolic.spatialLength y.1)^d) ≤ c1 := sub_le_self _ hKterm
      calc
        c1-(K*(PParabolic.spatialLength y.1)^d) ≤ c1 := this
        _ ≤ u (y.1,-η) := hrecv'
        _ = u y := congrArg u (Prod.ext rfl ht.symm)
    · rcases hyL with ⟨hx,ht⟩
      have hxR : PParabolic.spatialLength y.1 = R :=
        frontier_lt_subset_eq hspatialContinuous continuous_const hx
      have hW0 : W y = -(L*(y.2+η)) := by
        dsimp only [W,PParabolic.Equation.Internal.Comparison.bottomPowerBarrier]
        rw [sub_zero,hxR,hdbar,hKR]
        ring
      have htime0 : 0 ≤ y.2+η := by linarith only [ht.1]
      have hWle : W y ≤ 0 := by rw [hW0]; exact neg_nonpos.mpr (mul_nonneg hL.le htime0)
      have hU0 : 0 ≤ u y := by
        apply (hubounds y ?_).1
        refine ⟨hclosureRadius (frontier_subset_closure hx) |>.trans_lt
            (by linarith only [hR2lt] : R < 64),
          ?_,?_⟩
        · linarith only [ht.1,hηquarter]
        · linarith only [ht.2,hηquarter]
      exact hWle.trans hU0
  have hcmp := PParabolic.Supersolutions.Internal.Comparison.continuous_local_subsuper_order p.val
    (PParabolic.euclideanBall (n := n) R) (PParabolic.Analysis.isOpen_euclideanBall _) (PParabolic.Analysis.isBounded_euclideanBall R)
    (-η) η (by linarith only [hη]) W u hWcontinuous huContinuous hweakW huWeak hbd
  have hRpowOne : (1:ℝ)^d = 1 := by simp
  have hWlower : ∀ x ∈ PParabolic.euclideanBall (n := n) 1, ∀ t ∈ Icc (-η) η,
      c1/2 ≤ W (x,t) := by
    intro x hx t ht
    change PParabolic.spatialLength x < 1 at hx
    have hxnon : 0 ≤ PParabolic.spatialLength x := by
      rw [PParabolic.Analysis.spatialLength_eq_norm]
      exact norm_nonneg _
    have hxpow : PParabolic.spatialLength x^d ≤ (1:ℝ)^d :=
      Real.rpow_le_rpow hxnon (le_of_lt hx) (by linarith only [hd])
    have htimeLoss : L*(t+η) ≤ 2*L*η := by
      have htbound : t+η ≤ 2*η := by linarith only [ht.2]
      calc
        L*(t+η) ≤ L*(2*η) := mul_le_mul_of_nonneg_left htbound hL.le
        _ = 2*L*η := by ring
    have hWcalc : W (x,t) = c1-(K*(PParabolic.spatialLength x)^d)-L*(t+η) := by
      dsimp only [W,PParabolic.Equation.Internal.Comparison.bottomPowerBarrier]
      rw [sub_zero,hdbar,sub_neg_eq_add]
      ring
    rw [hWcalc]
    have hspace : K*(PParabolic.spatialLength x)^d ≤ K := by
      simpa only [hRpowOne,mul_one] using mul_le_mul_of_nonneg_left hxpow hK.le
    have hbound : c1-K-2*L*η ≤ c1-(K*(PParabolic.spatialLength x)^d)-L*(t+η) := by
      linarith only [hspace,htimeLoss]
    have hfinal : c1-K-2*L*η ≥ c1/2 := by
      linarith only [hKle,hetaLoss]
    exact hfinal.trans hbound
  intro x hx t ht
  have hxR : x ∈ PParabolic.euclideanBall (n := n) R := hx.trans hR1
  have hpoint := hcmp (x,t) ⟨subset_closure hxR,ht.1,ht.2⟩
  exact (hWlower x hx t ht).trans hpoint
end Wiener.LocalEnergy
