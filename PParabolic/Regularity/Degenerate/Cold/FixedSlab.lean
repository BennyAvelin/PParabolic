/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Hot.OneStep
public import PParabolic.Regularity.Hot.Delayed
public import PParabolic.Regularity.Degenerate.ColdTailMoment
public import PParabolic.Regularity.Continuity.LocalSourceBounds
public import PParabolic.Regularity.Degenerate.PlateauBoundaryLayer
public import PParabolic.Regularity.Degenerate.PlateauComplement
public import PParabolic.Regularity.Degenerate.PersistenceComposition
import PParabolic.Regularity.Degenerate.Cold.LiteralDefinitions
import PParabolic.Regularity.Degenerate.Cold.Synchronization
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Degenerate
end Wiener.LocalEnergy.Degenerate

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace Wiener.LocalEnergy.Degenerate

local notation3 "coldTail" => (fun {n : ℕ} (p sigma : ℝ) (u : PParabolic.Space n × ℝ → ℝ) =>
  ∀ k : ℝ, (8 : ℝ)^(1/sigma) ≤ k →
    ∀ᵐ t ∂volume.restrict (Ioo 0 ((2 : ℝ)^p)),
      volume {x : PParabolic.Space n | x ∈ PParabolic.euclideanBall 2 ∧ 8*k^(1+sigma) < u (x,t)} ≤
        ENNReal.ofReal (8*k^(-sigma))*volume (PParabolic.euclideanBall (n := n) 2))

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_cold_fixed_slab_constants (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (sigma : ℝ) (hsigma : 0 < sigma) :
    ∃ C0 Tc theta : ℝ, 0 < C0 ∧ (2 : ℝ)^p.val ≤ Tc ∧ 0 < theta ∧
      ∀ T : ℝ, Tc ≤ T → ∀ (u : PParabolic.Space n × ℝ → ℝ)
      (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p 0 (2*T) u G →
      coldTail p.val sigma u →
      2*C0 ≤ (∫ x in PParabolic.euclideanBall (n := n) 1, u (x,0)) →
      ∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall (n := n) 2 ×ˢ Ioo Tc (2*Tc)),
        theta ≤ u z := by
  obtain ⟨kappa0,hkappa0,_hPersist,hrest⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_cold_synchronization_constants n hn p hp
  obtain ⟨C0,N0,delta0,deltahat,Tdelta,mu,muhat,thetahat,D,a,Tc,theta,
      hC0,_hN0,_hdelta0,_hdelta0lt,_hN0eq,_hdeltahatEq,_hdeltahat,_hdeltahatlt,
      _hTdelta,_hmu,_hmuhatEq,_hmuhatPos,_hmuhatLe,_hthetahatEq,_hthetahat,
      _hstep,_hDEq,_hDpos,_haEq,_haPos,hTcEq,hthetaPos,_hthetaLe,_hduration,hSync⟩ :=
    hrest sigma hsigma
  refine ⟨C0,Tc,theta,hC0,?_,hthetaPos,?_⟩
  · simpa only [hTcEq] using le_max_left ((2 : ℝ)^p.val) (2*(1+D))
  · intro T hT u G hEnergy htail hinitial
    rcases hSync T hT u G hEnergy htail hinitial with
      ⟨tstar,htstar,_hLeb,_hseed,_hseedBig,_hMoving,
        s,hs,_hLebS,_hs1D,_hsTc,_horder,_hraw,_hpaths,_hL2,_hinitialAtS,
        _hdurationPos,_hdurationUpper,_hslabS,hFixed⟩
    exact hFixed

end Wiener.LocalEnergy.Degenerate
