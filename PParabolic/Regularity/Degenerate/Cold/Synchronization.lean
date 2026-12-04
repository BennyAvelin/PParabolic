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
import PParabolic.Regularity.Degenerate.Cold.PlateauPersistenceComposition
import PParabolic.Regularity.Moser.Cutoff.Measures
import PParabolic.Regularity.Degenerate.Cold.LiteralDefinitions
import PParabolic.Regularity.Degenerate.Cold.MassAndSlice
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

local notation3 "coldLocalL2Path" => (fun {n : ℕ} (D : Set (PParabolic.Space n)) (a b : ℝ)
    (v : PParabolic.Space n × ℝ → ℝ) =>
  ∀ E : Set (PParabolic.Space n), IsOpen E → IsCompact (closure E) → closure E ⊆ D →
    ∀ t ∈ Ico a b,
      MemLp (fun x => v (x,t)) 2 (volume.restrict E) ∧
      Tendsto (fun tau => eLpNorm (fun x => v (x,tau)-v (x,t)) 2
        (volume.restrict E)) (𝓝[Ico a b] t) (𝓝 0))

private theorem cold_bounded_energy_trace_restrict_horizon
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (s S S' : ℝ)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hS' : S' ≤ S)
    (hU : PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p s S u G) :
    PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p s S' u G := by
  have hdomain :
      ({x : PParabolic.Space n | PParabolic.spatialLength x < 8} ×ˢ Ioo s S') ⊆
        ({x : PParabolic.Space n | PParabolic.spatialLength x < 8} ×ˢ Ioo s S) := by
    rintro ⟨x,t⟩ ⟨hx,hts,htS'⟩
    exact ⟨hx,hts,lt_of_lt_of_le htS' hS'⟩
  have hraw : PParabolic.IsWeakSupersolutionWith p
      ({x : PParabolic.Space n | PParabolic.spatialLength x < 8} ×ˢ Ioo s S') u G :=
    hU.1.restrict_open hdomain ((PParabolic.Analysis.isOpen_euclideanBall 8).prod isOpen_Ioo)
  rcases hU.2.1 with ⟨M,hM⟩
  have hM' : ∀ᵐ z ∂volume.restrict
      ({x : PParabolic.Space n | PParabolic.spatialLength x < 8} ×ˢ Ioo s S'), 0 ≤ u z ∧ u z ≤ M :=
    hM.filter_mono (ae_mono (Measure.restrict_mono hdomain le_rfl))
  have hlocal : ∀ (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D),
      closure D ⊆ {x : PParabolic.Space n | PParabolic.spatialLength x < 8} →
      ∀ a b : ℝ, s < a → a < b → b < S' →
      ∃ d : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb,
        MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
        ∀ (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (φ : ℝ → ℝ),
          ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
          (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
            (∫ x, u (x,t.val) * v.scalarLp x ∂PParabolic.FunctionSpaces.spatialMeasure D) * deriv φ t.val
              ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
            -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, d t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
    intro D ho hb hD a b hsa hab hbS'
    exact hU.2.2.1 D ho hb hD a b hsa hab (lt_of_lt_of_le hbS' hS')
  have htrace : ∀ R : ℝ, 0 < R → R < 8 → ∀ t ∈ Ico s S',
      MemLp (fun x => u (x,t)) 2 (volume.restrict {x : PParabolic.Space n | PParabolic.spatialLength x < R}) ∧
      Tendsto (fun τ : ℝ => eLpNorm (fun x => u (x,τ)-u (x,t)) 2
        (volume.restrict {x : PParabolic.Space n | PParabolic.spatialLength x < R})) (𝓝[Ico s S'] t) (𝓝 0) := by
    intro R hR hR8 t ht
    have hsub : Ico s S' ⊆ Ico s S := by
      intro τ hτ
      exact ⟨hτ.1,hτ.2.trans_le hS'⟩
    exact ⟨(hU.2.2.2 R hR hR8 t ⟨ht.1,ht.2.trans_le hS'⟩).1,
      (hU.2.2.2 R hR hR8 t ⟨ht.1,ht.2.trans_le hS'⟩).2.mono_left
        (nhdsWithin_mono t hsub)⟩
  exact ⟨hraw,⟨⟨M,hM'⟩,⟨hlocal,htrace⟩⟩⟩

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_cold_synchronization_constants (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ kappa0 : ℝ, 0 < kappa0 ∧
    (∀ (R s S b0 : ℝ), 0 < R → 0 < b0 → s < S →
      ∀ (v : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p (PParabolic.euclideanBall (n := n) R ×ˢ Ioo s S) v G →
      PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp)
        (PParabolic.euclideanBall (n := n) R) s S v G →
      coldLocalL2Path (PParabolic.euclideanBall (n := n) R) s S v →
      (∃ L : ℝ, ∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall (n := n) R ×ˢ Ioo s S),
        0 ≤ v z ∧ v z ≤ L) →
      (∀ r : ℝ, 0 < r → r < R →
        ∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall (n := n) r), b0 ≤ v (x,s)) →
      let stop := min S (s+kappa0*b0^(2-p.val)*R^p.val)
      (∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall (n := n) (R/2) ×ˢ Ioo s stop), b0 ≤ v z) ∧
      (∀ t ∈ Ico s S, t ≤ stop →
        ∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall (n := n) (R/2)), b0 ≤ v (x,t)) ∧
      (∀ z : PParabolic.euclideanBall (n := n) R ×ˢ Ioo s S,
        z.val ∈ PParabolic.euclideanBall (n := n) (R/2) ×ˢ Ioo s stop →
        (b0 : EReal) ≤ PParabolic.essLiminf (PParabolic.euclideanBall (n := n) R ×ˢ Ioo s S) v z)) ∧
    ∀ sigma : ℝ, 0 < sigma →
    ∃ C0 N0 delta0 deltahat Tdelta mu muhat thetahat D a Tc theta : ℝ,
      0 < C0 ∧ 0 < N0 ∧ 0 < delta0 ∧ delta0 < 1 ∧
      N0 = C0/(2*(volume (PParabolic.euclideanBall (n := n) (5/4))).toReal) ∧
      deltahat = delta0*(volume (PParabolic.euclideanBall (n := n) (5/4))).toReal /
        (volume (PParabolic.euclideanBall (n := n) 2)).toReal ∧
      0 < deltahat ∧ deltahat < 1 ∧ 0 < Tdelta ∧ 0 < mu ∧
      muhat = (1/2 : ℝ)*min mu 1 ∧ 0 < muhat ∧ muhat ≤ 1/2 ∧
      thetahat = -Real.log muhat/Real.log 2 ∧ 0 < thetahat ∧
      (∀ (s0 S0 : ℝ) (v0 : PParabolic.Space n × ℝ → ℝ)
          (G0 : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
        PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p s0 S0 v0 G0 →
        ∀ (y : PParabolic.Space n) (r N t : ℝ),
        0 < r → 0 < N → t ∈ Ico s0 S0 →
        {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 4*r} ⊆ {x : PParabolic.Space n | PParabolic.spatialLength x < 8} →
        t+Tdelta*N^(2-p.val)*r^p.val ≤ S0 →
        ENNReal.ofReal deltahat*volume {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < r} ≤
          volume {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < r ∧ N < v0 (x,t)} →
        (∀ᵐ z ∂volume.restrict ({x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 2*r} ×ˢ
          Ioo (t+Tdelta*N^(2-p.val)*r^p.val/2) (t+Tdelta*N^(2-p.val)*r^p.val)), mu*N ≤ v0 z) ∧
        (∀ tau ∈ Ioo (t+Tdelta*N^(2-p.val)*r^p.val/2) (t+Tdelta*N^(2-p.val)*r^p.val),
          ∀ᵐ x ∂volume.restrict {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 2*r}, muhat*N < v0 (x,tau))) ∧
      D = (2 : ℝ)^p.val*N0^(2-p.val)*Tdelta ∧ 0 < D ∧
      a = mu*N0 ∧ 0 < a ∧ Tc = max ((2 : ℝ)^p.val) (2*(1+D)) ∧
      0 < theta ∧ theta ≤ a ∧ 2*Tc ≤ kappa0*theta^(2-p.val)*(4 : ℝ)^p.val ∧
      ∀ T : ℝ, Tc ≤ T → ∀ (u : PParabolic.Space n × ℝ → ℝ)
      (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p 0 (2*T) u G →
      coldTail p.val sigma u →
      2*C0 ≤ (∫ x in PParabolic.euclideanBall (n := n) 1, u (x,0)) →
      ∃ tstar ∈ Ioo (0 : ℝ) 1, PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u tstar ∧
        ENNReal.ofReal delta0*volume (PParabolic.euclideanBall (n := n) (5/4)) ≤
          volume {x : PParabolic.Space n | x ∈ PParabolic.euclideanBall (5/4) ∧ N0 < u (x,tstar)} ∧
        ENNReal.ofReal deltahat*volume (PParabolic.euclideanBall (n := n) 2) ≤
          volume {x : PParabolic.Space n | x ∈ PParabolic.euclideanBall 2 ∧ N0 < u (x,tstar)} ∧
        (∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo (tstar+D/2) (tstar+D)), a ≤ u z) ∧
        ∃ s ∈ Ioo (tstar+D/2) (tstar+D), PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u s ∧
          s ≤ 1+D ∧ s < Tc ∧
          (∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall (n := n) 4), a ≤ u (x,s)) ∧
          PParabolic.IsWeakSupersolutionWith p (PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo s (2*T)) u G ∧
          PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp)
            (PParabolic.euclideanBall (n := n) 4) s (2*T) u G ∧
          coldLocalL2Path (PParabolic.euclideanBall (n := n) 4) s (2*T) u ∧
          (∀ r : ℝ, 0 < r → r < 4 →
            ∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall (n := n) r), theta ≤ u (x,s)) ∧
          0 < 2*Tc-s ∧ 2*Tc-s ≤ kappa0*theta^(2-p.val)*(4 : ℝ)^p.val ∧
          (∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall (n := n) 2 ×ˢ Ioo s (2*Tc)), theta ≤ u z) ∧
          (∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall (n := n) 2 ×ˢ Ioo Tc (2*Tc)), theta ≤ u z) := by
  obtain ⟨kappa0,hkappa0,hpersist⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_cold_plateau_persistence_constant n hn p hp
  refine ⟨kappa0,hkappa0,hpersist,?_⟩
  intro sigma hsigma
  obtain ⟨C0,N0,delta0,hC0,hN0,hdelta0,hdelta0lt,hN0eq,hMassAndSlice⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_cold_mass_and_slice_constants n hn p hp sigma hsigma
  let V5 := (volume (PParabolic.euclideanBall (n := n) (5/4))).toReal
  let V2 := (volume (PParabolic.euclideanBall (n := n) 2)).toReal
  have hV5pos : 0 < V5 := by
    exact ENNReal.toReal_pos
      (PParabolic.Regularity.LocalEnergy.Moser.volume_euclideanBall_pos (by norm_num)).ne'
      (PParabolic.Regularity.Internal.LocalEnergy.Moser.volume_euclideanBall_lt_top (n := n) (5/4)).ne
  have hV2pos : 0 < V2 := by
    exact ENNReal.toReal_pos
      (PParabolic.Regularity.LocalEnergy.Moser.volume_euclideanBall_pos (by norm_num)).ne'
      (PParabolic.Regularity.Internal.LocalEnergy.Moser.volume_euclideanBall_lt_top (n := n) 2).ne
  have hV5top : volume (PParabolic.euclideanBall (n := n) (5/4)) < ⊤ :=
    PParabolic.Regularity.Internal.LocalEnergy.Moser.volume_euclideanBall_lt_top (n := n) (5/4)
  have hV2top : volume (PParabolic.euclideanBall (n := n) 2) < ⊤ :=
    PParabolic.Regularity.Internal.LocalEnergy.Moser.volume_euclideanBall_lt_top (n := n) 2
  have hballSubset : PParabolic.euclideanBall (n := n) (5/4) ⊆ PParabolic.euclideanBall (n := n) 2 := by
    intro x hx
    change PParabolic.spatialLength x < (5 : ℝ)/4 at hx
    change PParabolic.spatialLength x < 2
    exact hx.trans (by norm_num)
  have hV5leV2 : V5 ≤ V2 := by
    dsimp only [V5,V2]
    exact ENNReal.toReal_mono hV2top.ne (measure_mono hballSubset)
  let deltahat := delta0*V5/V2
  have hdeltahat : 0 < deltahat := div_pos (mul_pos hdelta0 hV5pos) hV2pos
  have hratio : V5/V2 ≤ 1 := (div_le_iff₀ hV2pos).2 (by linarith only [hV5leV2])
  have hdeltahatlt : deltahat < 1 := by
    calc
      deltahat = delta0*(V5/V2) := by dsimp only [deltahat]; ring
      _ ≤ delta0*1 := mul_le_mul_of_nonneg_left hratio hdelta0.le
      _ < 1 := by simpa only [mul_one] using hdelta0lt
  have hdeltaScale : ENNReal.ofReal deltahat *
        volume (PParabolic.euclideanBall (n := n) 2) =
      ENNReal.ofReal delta0 * volume (PParabolic.euclideanBall (n := n) (5/4)) := by
    have hvol2 : volume (PParabolic.euclideanBall (n := n) 2) = ENNReal.ofReal V2 :=
      (ENNReal.ofReal_toReal hV2top.ne).symm
    have hvol5 : volume (PParabolic.euclideanBall (n := n) (5/4)) = ENNReal.ofReal V5 :=
      (ENNReal.ofReal_toReal hV5top.ne).symm
    rw [hvol2,hvol5,← ENNReal.ofReal_mul hdeltahat.le,← ENNReal.ofReal_mul hdelta0.le]
    have hreal : deltahat*V2 = delta0*V5 := by
      dsimp only [deltahat]
      field_simp [ne_of_gt hV2pos]
    exact congrArg ENNReal.ofReal hreal
  obtain ⟨Tdelta,mu,muhat,thetahat,hTdelta,hmu,hmuhatEq,hmuhatPos,hmuhatLe,
      hthetahatEq,hthetahatPos,hstep⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Hot.exists_scaled_one_step_expansion n hn p hp deltahat hdeltahat hdeltahatlt
  let D := (2 : ℝ)^p.val*N0^(2-p.val)*Tdelta
  let a := mu*N0
  let Tc := max ((2 : ℝ)^p.val) (2*(1+D))
  have hpow2pos : 0 < (2 : ℝ)^p.val := Real.rpow_pos_of_pos (by norm_num) _
  have hfourpos : 0 < (4 : ℝ)^p.val := Real.rpow_pos_of_pos (by norm_num) _
  have hDpos : 0 < D := by
    dsimp only [D]
    exact mul_pos (mul_pos hpow2pos (Real.rpow_pos_of_pos hN0 _)) hTdelta
  have hapos : 0 < a := by dsimp only [a]; exact mul_pos hmu hN0
  have hTcpos : 0 < Tc := lt_of_lt_of_le hpow2pos (le_max_left _ _)
  have hTcPow : (2 : ℝ)^p.val ≤ Tc := le_max_left _ _
  have hTcLarge : 2*(1+D) ≤ Tc := le_max_right _ _
  let base := (2*Tc)/(kappa0*(4 : ℝ)^p.val)
  have hbasepos : 0 < base :=
    div_pos (mul_pos (by norm_num) hTcpos) (mul_pos hkappa0 hfourpos)
  let q := base^(1/(2-p.val))
  have hqpos : 0 < q := Real.rpow_pos_of_pos hbasepos _
  have hqpow : q^(2-p.val) = base := by
    dsimp only [q]
    rw [← Real.rpow_mul hbasepos.le]
    have hpden : 2-p.val ≠ 0 := by linarith only [hp]
    rw [show (1/(2-p.val))*(2-p.val) = 1 by field_simp [hpden],Real.rpow_one]
  let theta := min a q
  have hthetapPos : 0 < theta := lt_min hapos hqpos
  have hthetaLeA : theta ≤ a := min_le_left _ _
  have hthetaLeQ : theta ≤ q := min_le_right _ _
  have hthetaPow : base ≤ theta^(2-p.val) := by
    have hexp : 2-p.val ≤ 0 := by linarith [hp]
    have hpow := Real.rpow_le_rpow_of_nonpos hthetapPos hthetaLeQ hexp
    rw [hqpow] at hpow
    exact hpow
  have hbaseCancel : kappa0*(4 : ℝ)^p.val*base = 2*Tc := by
    dsimp only [base]
    field_simp [ne_of_gt (mul_pos hkappa0 hfourpos)]
  have hthetaDuration : 2*Tc ≤ kappa0*theta^(2-p.val)*(4 : ℝ)^p.val := by
    calc
      2*Tc = kappa0*base*(4 : ℝ)^p.val := by
        simpa [mul_comm,mul_left_comm,mul_assoc] using hbaseCancel.symm
      _ ≤ kappa0*theta^(2-p.val)*(4 : ℝ)^p.val :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hthetaPow hkappa0.le) hfourpos.le
  refine ⟨C0,N0,delta0,deltahat,Tdelta,mu,muhat,thetahat,D,a,Tc,theta,
    hC0,hN0,hdelta0,hdelta0lt,hN0eq,rfl,hdeltahat,hdeltahatlt,hTdelta,hmu,
    hmuhatEq,hmuhatPos,hmuhatLe,hthetahatEq,hthetahatPos,hstep,rfl,hDpos,rfl,hapos,rfl,
    hthetapPos,hthetaLeA,hthetaDuration,?_⟩
  intro T hT u G hEnergy htail hinitial
  have hsmallBig : (2 : ℝ)^p.val ≤ 2*T := by
    have hTpow : (2 : ℝ)^p.val ≤ T := hTcPow.trans hT
    linarith only [hTpow,hpow2pos]
  have hsmallTrace := Wiener.LocalEnergy.Degenerate.cold_bounded_energy_trace_restrict_horizon hn p 0 (2*T)
    ((2 : ℝ)^p.val) u G hsmallBig hEnergy
  rcases hMassAndSlice u G hsmallTrace htail hinitial with
    ⟨_hmassAtTime,tstar,htstar,htstarLeb,_hplus,_hminus,hseedSlice⟩
  have hDclock : Tdelta*N0^(2-p.val)*(2 : ℝ)^p.val = D := by
    dsimp only [D]
    ring
  have hTcLargeT : 2*(1+D) ≤ T := hTcLarge.trans hT
  have htimeWindow : tstar+D ≤ 2*T := by
    have h1D : 0 ≤ 1+D := add_nonneg (by norm_num) hDpos.le
    have hTpos : 0 < T := lt_of_lt_of_le hTcpos hT
    have htimeWindowLt : tstar+D < 2*T := by
      calc
        tstar+D < 1+D := by linarith only [htstar.2]
        _ ≤ 2*(1+D) := by
          calc
            1+D = 1*(1+D) := by ring
            _ ≤ 2*(1+D) := mul_le_mul_of_nonneg_right (by norm_num) h1D
        _ ≤ T := hTcLargeT
        _ ≤ 2*T := by
          calc
            T = 1*T := by ring
            _ ≤ 2*T := mul_le_mul_of_nonneg_right (by norm_num) hTpos.le
    exact le_of_lt htimeWindowLt
  have hstarEnergy : tstar ∈ Ico (0 : ℝ) (2*T) := by
    have honePow : 1 ≤ (2 : ℝ)^p.val := Real.one_le_rpow (by norm_num) (by linarith only [hp])
    constructor
    · exact le_of_lt htstar.1
    · have h1 : 1 ≤ 2*T := by nlinarith only [hTcPow.trans hT,honePow]
      exact lt_of_lt_of_le htstar.2 h1
  have hballOneStep :
      {x : PParabolic.Space n | PParabolic.spatialLength (x-(0 : PParabolic.Space n)) < 4*2} ⊆
        {x : PParabolic.Space n | PParabolic.spatialLength x < 8} := by
    intro x hx
    change PParabolic.spatialLength (x-(0 : PParabolic.Space n)) < 4*2 at hx
    norm_num at hx
    simpa only [Set.mem_ofPred_eq,sub_zero] using hx
  have hwindowOneStep :
      tstar+Tdelta*N0^(2-p.val)*(2 : ℝ)^p.val ≤ 2*T := by
    rw [hDclock]
    exact htimeWindow
  have hdonorSet :
      {x : PParabolic.Space n | PParabolic.spatialLength (x-(0 : PParabolic.Space n)) < 2} =
        PParabolic.euclideanBall (n := n) 2 := by
    ext x
    simp only [PParabolic.euclideanBall,sub_zero]
  have hsuperSubset :
      {x : PParabolic.Space n | x ∈ PParabolic.euclideanBall (n := n) (5/4) ∧ N0 < u (x,tstar)} ⊆
      {x : PParabolic.Space n | PParabolic.spatialLength (x-(0 : PParabolic.Space n)) < 2 ∧ N0 < u (x,tstar)} := by
    intro x hx
    have hx5 : PParabolic.spatialLength x < 5/4 := hx.1
    exact ⟨by simpa only [sub_zero] using hx5.trans (by norm_num),hx.2⟩
  have hseed : ENNReal.ofReal deltahat *
        volume {x : PParabolic.Space n | PParabolic.spatialLength (x-(0 : PParabolic.Space n)) < 2} ≤
      volume {x : PParabolic.Space n | PParabolic.spatialLength (x-(0 : PParabolic.Space n)) < 2 ∧ N0 < u (x,tstar)} := by
    rw [hdonorSet]
    calc
      ENNReal.ofReal deltahat * volume (PParabolic.euclideanBall (n := n) 2) =
          ENNReal.ofReal delta0 * volume (PParabolic.euclideanBall (n := n) (5/4)) := hdeltaScale
      _ ≤ volume {x : PParabolic.Space n | x ∈ PParabolic.euclideanBall (n := n) (5/4) ∧ N0 < u (x,tstar)} := hseedSlice
      _ ≤ volume {x : PParabolic.Space n | PParabolic.spatialLength (x-(0 : PParabolic.Space n)) < 2 ∧ N0 < u (x,tstar)} :=
        measure_mono hsuperSubset
  rcases hstep 0 (2*T) u G hEnergy (0 : PParabolic.Space n) 2 N0 tstar
      (by norm_num) hN0 hstarEnergy hballOneStep hwindowOneStep hseed with
    ⟨hMoving,_hStrictSeed⟩
  have hB4Moving :
      {x : PParabolic.Space n | PParabolic.spatialLength (x-(0 : PParabolic.Space n)) < 2*2} =
        PParabolic.euclideanBall (n := n) 4 := by
    ext x
    simp only [PParabolic.euclideanBall,sub_zero]
    norm_num
  have hMovingAE : ∀ᵐ z ∂volume.restrict
      (PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo (tstar+D/2) (tstar+D)), a ≤ u z := by
    simpa only [a,hDclock,hB4Moving] using hMoving
  have hJwidth : tstar+D/2 < tstar+D := by nlinarith only [hDpos]
  let J := Ioo (tstar+D/2) (tstar+D)
  have hJsubset : J ⊆ Ioo (0 : ℝ) (2*T) := by
    intro tau htau
    have hJlower : 0 < tstar+D/2 := by linarith [htstar.1,hDpos]
    have hJupper : tstar+D < 1+D := by linarith only [htstar.2]
    have h1D : 1+D < T := by nlinarith only [hTcLargeT,hDpos]
    have hTpos : 0 < T := lt_of_lt_of_le hpow2pos (hTcPow.trans hT)
    have hT2T : T < 2*T := by nlinarith only [hTpos]
    exact ⟨lt_trans hJlower htau.1,lt_trans htau.2 (lt_trans hJupper (lt_trans h1D hT2T))⟩
  have hroom : PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 8 ×ˢ Ioo (0 : ℝ) (2*T) ⊆
      {x : PParabolic.Space n | PParabolic.spatialLength x < 8} ×ˢ Ioo (0 : ℝ) (2*T) := by
    intro z hz
    rcases hz with ⟨hx,ht⟩
    rw [PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq] at hx
    exact ⟨by simpa only [PParabolic.euclideanBall] using hx,ht⟩
  have hLebTimes : ∀ᵐ tau ∂volume.restrict (Ioo (0 : ℝ) (2*T)),
      PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u tau :=
    PParabolic.Regularity.Internal.LocalEnergy.Hot.raw_ae_isLebesgueTime p hEnergy.1.1 hroom
  have hLebOnJ : ∀ᵐ tau ∂volume.restrict J, PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u tau :=
    ae_mono (Measure.restrict_mono_set volume hJsubset) hLebTimes
  have hMovingSections : ∀ᵐ tau ∂volume.restrict J,
      ∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall (n := n) 4), a ≤ u (x,tau) := by
    have hprod : ∀ᵐ z ∂(volume.restrict (PParabolic.euclideanBall (n := n) 4)).prod
        (volume.restrict J), a ≤ u z := by
      simpa only [Measure.prod_restrict,← Measure.volume_eq_prod] using hMovingAE
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hprod
  have hJne : volume J ≠ 0 := by
    change volume (Ioo (tstar+D/2) (tstar+D)) ≠ 0
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hJwidth)).ne'
  obtain ⟨s,hsJ,⟨hLebS,horderB4⟩⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hJne (hLebOnJ.and hMovingSections)
  have hJlower0 : 0 < tstar+D/2 := by linarith [htstar.1,hDpos]
  have hspos : 0 < s := lt_trans hJlower0 hsJ.1
  have hs1D : s ≤ 1+D := by
    have hsupper : s < tstar+D := hsJ.2
    linarith only [hsupper,htstar.2]
  have hsTc : s < Tc := by
    have hTcBound : 1+D < Tc := by nlinarith [hTcLarge,hDpos]
    exact lt_of_le_of_lt hs1D hTcBound
  have hB4subsetB8 : PParabolic.euclideanBall (n := n) 4 ⊆ PParabolic.euclideanBall (n := n) 8 := by
    intro x hx
    change PParabolic.spatialLength x < 4 at hx
    change PParabolic.spatialLength x < 8
    exact hx.trans (by norm_num)
  have hdomain4 : PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo s (2*T) ⊆
      PParabolic.euclideanBall (n := n) 8 ×ˢ Ioo (0 : ℝ) (2*T) := by
    intro z hz
    exact ⟨hB4subsetB8 hz.1,lt_trans hspos hz.2.1,hz.2.2⟩
  have hRaw4 : PParabolic.IsWeakSupersolutionWith p
      (PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo s (2*T)) u G :=
    hEnergy.1.restrict_open hdomain4 ((PParabolic.Analysis.isOpen_euclideanBall 4).prod isOpen_Ioo)
  rcases hEnergy.2.1 with ⟨L,hBound⟩
  have hBound4 : ∀ᵐ z ∂volume.restrict
      (PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo s (2*T)), 0 ≤ u z ∧ u z ≤ L :=
    hBound.filter_mono (ae_mono (Measure.restrict_mono hdomain4 le_rfl))
  have hBounded4 : ∃ L : ℝ, ∀ᵐ z ∂volume.restrict
      (PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo s (2*T)), 0 ≤ u z ∧ u z ≤ L := ⟨L,hBound4⟩
  have hPaths8 := (PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace.Internal.local_source_energy_paths (hu := hEnergy) hp)
  have hPaths4 : PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp)
      (PParabolic.euclideanBall (n := n) 4) s (2*T) u G := by
    intro E hEopen hEbounded hEcompact hEsub a0 c hsa hac hc2T
    have h0a : 0 < a0 := lt_trans hspos hsa
    exact hPaths8 E hEopen hEbounded hEcompact (hEsub.trans hB4subsetB8)
      a0 c h0a hac hc2T
  have hL2path : coldLocalL2Path (PParabolic.euclideanBall (n := n) 4) s (2*T) u := by
    intro E hEopen hEcompact hEsub tau htau
    have hwindow : Ico s (2*T) ⊆ Ico (0 : ℝ) (2*T) := by
      intro t ht
      exact ⟨le_trans hspos.le ht.1,ht.2⟩
    have htroot : tau ∈ Ico (0 : ℝ) (2*T) := hwindow htau
    obtain ⟨hmem,hlim⟩ := (PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace.Internal.l2_trace_on_compact (hu := hEnergy) E hEcompact
      (hEsub.trans hB4subsetB8) tau htroot)
    exact ⟨hmem,hlim.mono_left (nhdsWithin_mono _ hwindow)⟩
  have hinitialAtS : ∀ r : ℝ, 0 < r → r < 4 →
      ∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall (n := n) r), theta ≤ u (x,s) := by
    intro r hr hr4
    have hsub : PParabolic.euclideanBall (n := n) r ⊆ PParabolic.euclideanBall (n := n) 4 := by
      intro x hx
      exact hx.trans hr4
    have horder := horderB4.filter_mono
      (ae_mono (Measure.restrict_mono hsub le_rfl))
    filter_upwards [horder] with x hx
    exact hthetaLeA.trans hx
  have hs2T : s < 2*T := by
    have hUpper : s < tstar+D := hsJ.2
    have hLarge : tstar+D < T := by
      have hsmall : tstar+D < 1+D := by linarith only [htstar.2]
      linarith [hsmall,hTcLargeT,hDpos]
    have hTpos : 0 < T := lt_of_lt_of_le hpow2pos (hTcPow.trans hT)
    linarith only [hUpper,hLarge,hTpos]
  rcases hpersist 4 s (2*T) theta (by norm_num) hthetapPos hs2T u G
      hRaw4 hPaths4 hL2path hBounded4 hinitialAtS with
    ⟨hPersistAE,hPersistSlices,_hPersistCanonical⟩
  have hstop : 2*Tc ≤ min (2*T) (s+kappa0*theta^(2-p.val)*(4 : ℝ)^p.val) := by
    apply le_min
    · nlinarith only [hT]
    · have hsNonneg : 0 ≤ s := hspos.le
      linarith only [hthetaDuration,hsNonneg]
  have htimeS : Ioo s (2*Tc) ⊆ Ioo s
      (min (2*T) (s+kappa0*theta^(2-p.val)*(4 : ℝ)^p.val)) := by
    intro tau htau
    exact ⟨htau.1,lt_of_lt_of_le htau.2 hstop⟩
  have htimeTc : Ioo Tc (2*Tc) ⊆ Ioo s
      (min (2*T) (s+kappa0*theta^(2-p.val)*(4 : ℝ)^p.val)) := by
    intro tau htau
    exact ⟨lt_trans hsTc htau.1,lt_of_lt_of_le htau.2 hstop⟩
  have hPersistAE2 : ∀ᵐ z ∂volume.restrict
      (PParabolic.euclideanBall (n := n) 2 ×ˢ Ioo s
        (min (2*T) (s+kappa0*theta^(2-p.val)*(4 : ℝ)^p.val))), theta ≤ u z := by
    simpa only [show (4 : ℝ)/2 = 2 by norm_num] using hPersistAE
  have hslabS : ∀ᵐ z ∂volume.restrict
      (PParabolic.euclideanBall (n := n) 2 ×ˢ Ioo s (2*Tc)), theta ≤ u z :=
    hPersistAE2.filter_mono (ae_mono
      (Measure.restrict_mono (prod_mono subset_rfl htimeS) le_rfl))
  have hslabTc : ∀ᵐ z ∂volume.restrict
      (PParabolic.euclideanBall (n := n) 2 ×ˢ Ioo Tc (2*Tc)), theta ≤ u z :=
    hPersistAE2.filter_mono (ae_mono
      (Measure.restrict_mono (prod_mono subset_rfl htimeTc) le_rfl))
  have hseedBig : ENNReal.ofReal deltahat*volume (PParabolic.euclideanBall (n := n) 2) ≤
      volume {x : PParabolic.Space n | x ∈ PParabolic.euclideanBall (n := n) 2 ∧ N0 < u (x,tstar)} := by
    simpa only [← hdonorSet,Set.mem_ofPred_eq] using hseed
  exact ⟨tstar,htstar,htstarLeb,hseedSlice,hseedBig,hMovingAE,
    s,hsJ,hLebS,hs1D,hsTc,horderB4,hRaw4,hPaths4,hL2path,hinitialAtS,
    by linarith [hsTc,hTcpos], by linarith [hthetaDuration,hspos],hslabS,hslabTc⟩

end Wiener.LocalEnergy.Degenerate
