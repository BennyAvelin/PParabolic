/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Hot.DyadicStage
public import PParabolic.Regularity.Hot.Delayed
public import PParabolic.Regularity.Harnack.Selection.Geometry
public import PParabolic.Regularity.Degenerate.PositiveLevelPersistence
public import PParabolic.Regularity.Degenerate.PersistenceRightTrace
public import PParabolic.Regularity.Hot.LocalExpansion
import PParabolic.Regularity.Hot.Propagation
import PParabolic.Regularity.Hot.OneStepComposition
import PParabolic.Regularity.Hot.DelayedMeasureGain
import PParabolic.Regularity.Degenerate.Cold.PlateauPersistenceComposition
import PParabolic.Regularity.Degenerate.PersistenceComposition
import PParabolic.Regularity.Harnack.Selection.SourceCompositions
import PParabolic.Regularity.Hot.OneStep
import PParabolic.FunctionSpaces.Sobolev.Nonlinear.WeakCutoff
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Hot
end Wiener.LocalEnergy.Hot

public section
noncomputable section
open Set MeasureTheory Filter Wiener.Selection.Hot
open scoped Topology ENNReal
namespace Wiener.LocalEnergy.Hot

@[expose] def _root_.PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationLevel (k K : ℝ) (i : ℕ) : ℝ := k*K^(1-(i:ℝ))
@[expose] def _root_.PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationRadius (p ρ K : ℝ) (i : ℕ) : ℝ :=
  ρ*(2*K^(p-2))^((1-(i:ℝ))/p)
@[expose] def _root_.PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationClock (p k K ρ : ℝ) (i : ℕ) : ℝ :=
  (PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationLevel k K i)^(2-p)*(PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationRadius p ρ K i)^p
/-- Exact halving identity for the literal iteration data. -/
private theorem hot_iteration_data_source (p k K ρ : ℝ)
    (hp : 2 < p) (hk : 0 < k) (hK : 0 < K) (hρ : 0 < ρ) (i : ℕ) :
    PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationClock p k K ρ i = PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationClock p k K ρ 1*(2:ℝ)^(1-(i:ℝ)) := by
  simp only [PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationClock, PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationLevel, PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationRadius]
  have h2K : 0 < (2:ℝ)*K^(p-2) := by positivity
  have hKnonneg : 0 ≤ K := hK.le
  have hbase : 0 ≤ K^(1-(i:ℝ)) := Real.rpow_nonneg hKnonneg _
  rw [Real.mul_rpow hk.le hbase]
  rw [Real.mul_rpow hρ.le (Real.rpow_nonneg h2K.le _)]
  rw [← Real.rpow_mul hKnonneg, ← Real.rpow_mul h2K.le]
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (Real.rpow_nonneg hKnonneg _)]
  rw [← Real.rpow_mul hKnonneg]
  have hKcancel : K ^ ((1-(i:ℝ))*(2-p)) * K ^ ((p-2)*(1-(i:ℝ))) = 1 := by
    rw [← Real.rpow_add hK]
    have hexp : (1-(i:ℝ))*(2-p) + (p-2)*(1-(i:ℝ)) = 0 := by ring
    rw [hexp, Real.rpow_zero]
  simp only [Nat.cast_one, sub_self, Real.rpow_zero, mul_one]
  have hpowcancel : ((1-(i:ℝ))/p)*p = 1-(i:ℝ) := by
    have hp0 : p ≠ 0 := by linarith
    field_simp [hp0]
  rw [hpowcancel]
  simp only [zero_div, Real.rpow_zero, mul_one]
  calc
    _ = k^(2-p) * ρ^p * 2^(1-(i:ℝ)) *
        (K^((1-(i:ℝ))*(2-p)) * K^((p-2)*(1-(i:ℝ)))) := by ring
    _ = k^(2-p) * ρ^p * 2^(1-(i:ℝ)) := by rw [hKcancel, mul_one]

/-- Assuming a raw supersolution (`hweak`), nonnegativity (`hnonneg`), an
L∞ bound (`htop`), source energy paths (`hpaths`), and local slice continuity
(`hslice`), the solution has a bounded energy trace on every interior interval. -/
private theorem hot_source_has_bounded_energy_trace {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (T : ℝ) (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hweak : PParabolic.IsWeakSupersolutionWith p
      (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 8 ×ˢ Ioo 0 T) u G)
    (hnonneg : ∀ᵐ z ∂volume.restrict
      (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 8 ×ˢ Ioo 0 T), 0 ≤ u z)
    (htop : MemLp u ∞ (volume.restrict
      (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 8 ×ˢ Ioo 0 T)))
    (hpaths : PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p
      (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp) (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 8) 0 T u G)
    (hslice : ∀ R : ℝ, 0 < R → R < 8 → ∀ t ∈ Ioo 0 T,
      MemLp (fun x => u (x,t)) 2 (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) R)) ∧
      Tendsto (fun τ : ℝ => eLpNorm (fun x => u (x,τ)-u (x,t)) 2
        (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) R))) (𝓝[Ioo 0 T] t) (𝓝 0)) :
    ∀ a b : ℝ, 0 < a → a < b → b < T → PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p a b u G := by
  intro a b ha hab hb
  have hweak' : PParabolic.IsWeakSupersolutionWith p (PParabolic.euclideanBall (n := n) 8 ×ˢ Ioo 0 T) u G := by
    simpa only [PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq, PParabolic.euclideanBall] using hweak
  have hnonneg' : ∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall (n := n) 8 ×ˢ Ioo 0 T),
      0 ≤ u z := by
    simpa only [PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq, PParabolic.euclideanBall] using hnonneg
  have htop' : MemLp u ∞ (volume.restrict (PParabolic.euclideanBall (n := n) 8 ×ˢ Ioo 0 T)) := by
    simpa only [PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq, PParabolic.euclideanBall] using htop
  obtain ⟨M,hM0,hM⟩ :=
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.exists_ae_bound_of_memLp_top htop'
  have hbound' : ∃ M : ℝ, ∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall (n := n) 8 ×ˢ Ioo 0 T),
      0 ≤ u z ∧ u z ≤ M := by
    refine ⟨M, ?_⟩
    filter_upwards [hnonneg', hM] with z hz hnz
    have habs : |u z| ≤ M := by simpa only [Real.norm_eq_abs] using hnz
    exact ⟨hz, (le_abs_self _).trans habs⟩
  have hpaths' : PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p
      (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp) (PParabolic.euclideanBall (n := n) 8) 0 T u G := by
    simpa only [PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq, PParabolic.euclideanBall] using hpaths
  let V : Set (PParabolic.Space n × ℝ) := PParabolic.euclideanBall (n := n) 8 ×ˢ Ioo a b
  have hVU : V ⊆ PParabolic.euclideanBall (n := n) 8 ×ˢ Ioo 0 T := by
    rintro z ⟨hz, hzt, hzb⟩
    exact ⟨hz, ⟨lt_trans ha hzt, lt_trans hzb hb⟩⟩
  have hVopen : IsOpen V := (PParabolic.Analysis.isOpen_euclideanBall (n := n) 8).prod isOpen_Ioo
  refine ⟨hweak'.restrict_open hVU hVopen, ?_, ?_, ?_⟩
  · rcases hbound' with ⟨M,hM⟩
    refine ⟨M, hM.filter_mono (ae_mono (Measure.restrict_mono hVU le_rfl))⟩
  · intro D hD hbD hD8 a' b' haa hab' hbT
    have hDc : IsCompact (closure D) := hbD.isCompact_closure
    have hD8' : closure D ⊆ PParabolic.euclideanBall (n := n) 8 := by
      simpa only [PParabolic.euclideanBall] using hD8
    obtain ⟨P,z,d,hfull,hshare⟩ :=
      hpaths' D hD hbD hDc hD8' a' b' (lt_trans ha haa) hab' (lt_trans hbT hb)
    refine ⟨d, hfull.2.1, ?_⟩
    intro v φ hφ hcφ hsφ
    calc
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a' b',
          (∫ x, u (x,t.val)*v.scalarLp x ∂PParabolic.FunctionSpaces.spatialMeasure D) * deriv φ t.val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a' b')
          = ∫ t : PParabolic.FunctionSpaces.Evolution.Time a' b',
          inner ℝ (P.interior t) (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
            (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp) v) * deriv φ t.val
                ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a' b' := by
              apply integral_congr_ae
              filter_upwards [hshare] with t ht
              congr 1
              rw [L2.inner_def]
              apply integral_congr_ae
              filter_upwards [ht.1, PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae
                (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp) v] with x hx hv
              rw [hx,hv]
              exact mul_comm _ _
      _ = -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a' b', d t v * φ t.val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a' b') := hfull.2.2.2 v φ hφ hcφ hsφ
  · intro R hR hR8 t ht
    rcases hslice R hR hR8 t ⟨lt_of_lt_of_le ha ht.1, lt_trans ht.2 hb⟩ with ⟨hm,hlim⟩
    have hlim' := hlim.mono_left (nhdsWithin_mono _ (show Ico a b ⊆ Ioo 0 T from fun τ hτ =>
      ⟨lt_of_lt_of_le ha hτ.1, lt_trans hτ.2 hb⟩))
    refine ⟨?_, ?_⟩
    · simpa only [PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq, PParabolic.euclideanBall] using hm
    · simpa only [PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq, PParabolic.euclideanBall] using hlim'

/-- Uniform positive-level persistence on the radius-two hot-branch cylinder. -/
private theorem exists_hot_ball_positive_level_persistence (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (s T N γ : ℝ) (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
        0 < N → 0 < γ → γ ≤ 1 → s < T →
        PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p s T u G →
        s+N^(2-p.val)*γ^(p.val+1)*(2:ℝ)^p.val/C ≤ T →
        ENNReal.ofReal γ*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2) ≤
          volume {x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2 | N < u (x,s)} →
        ∀ τ ∈ Ioo s (s+N^(2-p.val)*γ^(p.val+1)*(2:ℝ)^p.val/C),
          ENNReal.ofReal (γ/8)*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2) ≤
            volume {x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2 | γ*N/8 < u (x,τ)} := by
  obtain ⟨C,hC,hpersist⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_positive_level_persistence_constant n hn p hp
  refine ⟨C,hC,?_⟩
  intro s T N γ u G hN hγ hγ1 hsT hu hwindow hseed τ hτ
  have hU : IsOpen (PParabolic.euclideanBall (n := n) 8 ×ˢ Ioo s T) :=
    (PParabolic.Analysis.isOpen_euclideanBall (n := n) 8).prod isOpen_Ioo
  have hcover : PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) (2*2) ×ˢ
      Ioo s (s+N^(2-p.val)*γ^(p.val+1)*(2:ℝ)^p.val/C) ⊆
        PParabolic.euclideanBall (n := n) 8 ×ˢ Ioo s T := by
    intro z hz
    refine ⟨?_,⟨hz.2.1,lt_of_lt_of_le hz.2.2 hwindow⟩⟩
    have hzsp : PParabolic.spatialLength (z.1-(0 : PParabolic.Space n)) < (2:ℝ)*2 :=
      Set.mem_ofPred_eq.mp hz.1
    have hz4 : PParabolic.spatialLength (z.1-(0 : PParabolic.Space n)) < 4 := by
      simpa only [show (2:ℝ)*2=4 by norm_num] using hzsp
    exact Set.mem_ofPred_eq.mpr
      (by simpa only [sub_zero] using hz4.trans (by norm_num : (4:ℝ) < 8))
  obtain ⟨M,hM⟩ := hu.2.1
  have hnonneg : ∀ᵐ z ∂volume.restrict
      (PParabolic.euclideanBall (n := n) 8 ×ˢ Ioo s T), 0 ≤ u z := by
    filter_upwards [hM] with z hz
    exact hz.1
  have hinit : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
      (PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) (3*2/2)) u s 1 :=
    (PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace.Internal.right_lebesgue_slice (hu := hu) (3*2/2) s (by norm_num) (by norm_num) ⟨le_rfl,hsT⟩)
  have hseed' : ENNReal.ofReal γ*volume
      (PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) 2) ≤
        volume {x | x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) 2 ∧ N < u (x,s)} := by
    simpa only [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero,PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq] using hseed
  have hτsource : τ ∈ Ioo s T :=
    ⟨hτ.1,lt_of_lt_of_le hτ.2 hwindow⟩
  have hfinal : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
      (PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) (3*2/2)) u τ (-1) :=
    (PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace.Internal.left_lebesgue_slice (hu := hu) (3*2/2) τ (by norm_num) (by norm_num) hτsource)
  have hpersist := hpersist 2 N γ s (0 : PParabolic.Space n) (by norm_num) hN hγ hγ1
    (PParabolic.euclideanBall (n := n) 8 ×ˢ Ioo s T) u G hU hcover hu.1 hnonneg hinit hseed' τ hτ
    hfinal
  simpa only [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero,PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq] using hpersist

/-- Dimension and equation constants are fixed before the solution and k. -/
private theorem exists_hot_static_constant_bundle_source (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (θ : ℝ) (hθpos : 0 < θ) :
    ∃ C0 c0 δ α A B γ K C2 C6 σ c β Tα μα a : ℝ,
      C0 = (2:ℝ)^((n:ℝ)+p.val)*(2:ℝ)^((n:ℝ)+1) ∧
      c0 = min ((7:ℝ)^(-((n:ℝ)+p.val))*(8:ℝ)^(-((n:ℝ)+p.val)))
        ((2:ℝ)^(-(n:ℝ)-1)*(60:ℝ)^(-((n:ℝ)+p.val))) ∧
      0 < C0 ∧ 0 < c0 ∧ 0 < δ ∧ δ < min 1 ((32*C0)⁻¹) ∧
      α = (3:ℝ)^(-((n:ℝ)+p.val))*δ ∧
      0 < A ∧ A < B ∧ 0 < γ ∧ γ < 1 ∧ (1/16:ℝ) ≤ (B-A)/(2*B+4) ∧
      K = max 2 (2/γ) ∧ max ((3:ℝ)^p.val*B) (max (2*(20:ℝ)^p.val) 2) ≤ C2 ∧
      2*(3:ℝ)^p.val*B ≤ C2 ∧
      0 < θ ∧ C6 = (2*p.val-1+Real.log (2*K^(p.val-2))/Real.log 2)/p.val ∧
      σ = 1/(2*(Real.log K/Real.log 2+θ*C6)) ∧ 0 < σ ∧
      0 < c ∧ c ≤ 1 ∧ β = min (1/10) ((15:ℝ)^(-((n:ℝ)+p.val))*δ) ∧
      ∀ (y : PParabolic.Space n) (r N s : ℝ), 0 < r → 0 < N →
      ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Regularity.Internal.LocalEnergy.Hot.HasBoundedEnergyOnTraceBall hn p hp y (6*r) s
        (s+B*N^(2-p.val)*r^p.val) u G →
      ENNReal.ofReal α*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y r) ≤
        volume {x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall y r | N < u (x,s)} →
      let t := s+(3/4:ℝ)*Tα*N^(2-p.val)*r^p.val
      (∀ᵐ x ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y (2*r)),
        μα*N ≤ u (x,t) ∧ 2*a*N ≤ u (x,t)) ∧
      (∀ᵐ z ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y (3*r) ×ˢ
        Ioo (s+A*N^(2-p.val)*r^p.val) (s+B*N^(2-p.val)*r^p.val)), γ*N < u z) := by
  let d : ℝ := (n:ℝ)+p.val
  let C0 : ℝ := (2:ℝ)^d*(2:ℝ)^((n:ℝ)+1)
  let c0 : ℝ := min ((7:ℝ)^(-d)*(8:ℝ)^(-d)) ((2:ℝ)^(-(n:ℝ)-1)*(60:ℝ)^(-d))
  have hn0 : 0 < (n:ℝ) := by
    exact_mod_cast (show 0 < n by omega)
  have hd : 0 < d := by dsimp [d]; linarith
  have hC0 : 0 < C0 := by dsimp [C0]; positivity
  have hc0 : 0 < c0 := by
    dsimp [c0]
    apply lt_min <;> positivity
  let δ : ℝ := (1/2:ℝ)*min 1 ((32*C0)⁻¹)
  have hδbase : 0 < min 1 ((32*C0)⁻¹) :=
    lt_min zero_lt_one (inv_pos.mpr (by positivity))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδlt : δ < min 1 ((32*C0)⁻¹) := by dsimp [δ]; nlinarith
  let α : ℝ := (3:ℝ)^(-d)*δ
  have hαpos : 0 < α := by dsimp [α]; positivity
  have hpowle : (3:ℝ)^(-d) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have hαlt : α < 1 := by
    dsimp [α]
    have hδone : δ < 1 := lt_of_lt_of_le hδlt (min_le_left _ _)
    calc
      (3:ℝ)^(-d)*δ ≤ δ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hpowle hδ.le
      _ < 1 := hδone
  have hα : α ∈ Ioo (0:ℝ) 1 := ⟨hαpos,hαlt⟩
  obtain ⟨Tα,μα,Tf,μf,a,D,A,B,γ,hTα,hμα,hμα1,hTf,hμf,hμf1,haEq,ha,
      hDEq,hD,hAEq,hBEq,hγEq,hA,hAB,hγ,hB,hD4,hBAdiff,hcharge7,hcharge16,hExpansion⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Hot.exists_uniform_local_expansion n hn p hp α hα
  obtain ⟨Cseed,hCseed,_⟩ := exists_hot_ball_positive_level_persistence n hn p hp
  let K : ℝ := max 2 (2/γ)
  let C2 : ℝ := max (2*(3:ℝ)^p.val*B) (max (2*(20:ℝ)^p.val) 2)
  let C6 : ℝ := (2*p.val-1+Real.log (2*K^(p.val-2))/Real.log 2)/p.val
  let σ : ℝ := 1/(2*(Real.log K/Real.log 2+θ*C6))
  let c : ℝ := min 1 (512*(2:ℝ)^p.val/Cseed)
  let β : ℝ := min (1/10) ((15:ℝ)^(-d)*δ)
  have hK : K = max 2 (2/γ) := rfl
  have hKge : 2 ≤ K := by dsimp [K]; exact le_max_left _ _
  have hKgt : 1 < K := by linarith
  have hpminus : 0 < p.val-2 := by linarith
  have hKpow : 1 < K^(p.val-2) := Real.one_lt_rpow hKgt hpminus
  have hKarg : 1 < 2*K^(p.val-2) := by nlinarith
  have hKlog : 0 < Real.log K := Real.log_pos hKgt
  have hlog2 : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have hKratio : 0 < Real.log K/Real.log 2 := div_pos hKlog hlog2
  have hKpowlog : 0 < Real.log (2*K^(p.val-2))/Real.log 2 :=
    div_pos (Real.log_pos hKarg) hlog2
  have hC6 : 0 < C6 := by
    dsimp [C6]
    apply div_pos
    · linarith
    · linarith
  have hσ : 0 < σ := by
    dsimp [σ]
    apply div_pos one_pos
    positivity
  have hC2first : (3:ℝ)^p.val*B ≤ C2 := by
    dsimp [C2]
    have hpow : 0 < (3:ℝ)^p.val := Real.rpow_pos_of_pos (by norm_num) _
    have hB0 : 0 < B := lt_trans hA hAB
    exact (by nlinarith : (3:ℝ)^p.val*B ≤ 2*(3:ℝ)^p.val*B).trans (le_max_left _ _)
  have hC2rest : max (2*(20:ℝ)^p.val) 2 ≤ C2 := by
    dsimp [C2]
    exact le_max_right _ _
  have hC2 : max ((3:ℝ)^p.val*B) (max (2*(20:ℝ)^p.val) 2) ≤ C2 :=
    max_le hC2first hC2rest
  have hC2double : 2*(3:ℝ)^p.val*B ≤ C2 := by
    dsimp [C2]
    exact le_max_left _ _
  have hc : 0 < c := by
    dsimp [c]
    apply lt_min one_pos
    exact div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)) hCseed
  have hc1 : c ≤ 1 := by dsimp [c]; exact min_le_left _ _
  have haHalf : a ≤ 1/2 := by
    rw [haEq]
    exact (min_le_left _ _).trans (min_le_right _ _)
  have hμfa : μf*a ≤ 1/2 := by
    calc
      μf*a ≤ 1*a := mul_le_mul_of_nonneg_right hμf1 ha.le
      _ = a := one_mul _
      _ ≤ 1/2 := haHalf
  have hγlt : γ < 1 := by
    rw [hγEq]
    have hgammaBound : μf*a/2 ≤ 1/4 := by
      apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).2
      calc
        μf*a ≤ 1/2 := hμfa
        _ = (1/4:ℝ)*2 := by norm_num
    exact lt_of_le_of_lt hgammaBound (by norm_num)
  refine ⟨C0,c0,δ,α,A,B,γ,K,C2,C6,σ,c,β,Tα,μα,a,
    ?_,?_,hC0,hc0,hδ,hδlt,?_,hA,hAB,hγ,?_,hcharge16,hK,hC2,hC2double,
    hθpos,rfl,rfl,hσ,hc,hc1,rfl,hExpansion⟩
  · dsimp [C0,d]
  · dsimp [c0,d]
  · rfl
  · exact hγlt

/-- A source density seed persists on a short open time slab, with both
thresholds needed by the hot iteration. -/
private theorem exists_hot_seed_interval_source (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (s T L k σ N γ : ℝ) (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
        0 < L → 0 < k → 0 < σ → N = 8*k^(1+σ) → γ = 8*k^(-σ) →
        0 < γ → γ ≤ 1 →
        PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p s T u G →
        s+N^(2-p.val)*γ^(p.val+1)*(2:ℝ)^p.val/C ≤ T →
        L ≤ N^(2-p.val)*γ^(p.val+1)*(2:ℝ)^p.val/C →
        ENNReal.ofReal (8*k^(-σ))*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2) <
          volume {x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2 | 8*k^(1+σ) < u (x,s)} →
        ∀ t ∈ Ioo s (s+L),
          ENNReal.ofReal (k^(-σ))*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2) ≤
            volume {x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2 | 8*k < u (x,t)} ∧
          ENNReal.ofReal (k^(-σ))*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2) ≤
            volume {x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2 | k < u (x,t)} := by
  obtain ⟨C,hC,hpersist⟩ := exists_hot_ball_positive_level_persistence n hn p hp
  refine ⟨C,hC,?_⟩
  intro s T L k σ N γ u G hL hk hσ hN hγ hγpos hγ1 hu hwindow hclock hseed t ht
  have hfrac : γ/8 = k^(-σ) := by rw [hγ]; field_simp
  have hlevel : γ*N/8 = 8*k := by
    rw [hγ,hN]
    have hpows : k^(-σ)*k^(1+σ)=k := by
      rw [← Real.rpow_add hk]
      have hexp : -σ+(1+σ)=1 := by ring
      rw [hexp,Real.rpow_one]
    calc
      (8*k^(-σ))*(8*k^(1+σ))/8 = 8*(k^(-σ)*k^(1+σ)) := by ring
      _ = 8*k := by rw [hpows]
  have hseed' : ENNReal.ofReal γ*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2) ≤
      volume {x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2 | N < u (x,s)} := by
    have hstrict : ENNReal.ofReal γ*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2) <
        volume {x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2 | N < u (x,s)} := by
      simpa only [hγ,hN] using hseed
    exact hstrict.le
  have hsT : s < T := by
    calc
      s < s+L := lt_add_of_pos_right s hL
      _ ≤ s+N^(2-p.val)*γ^(p.val+1)*(2:ℝ)^p.val/C := add_le_add_right hclock s
      _ ≤ T := hwindow
  have hNpos : 0 < N := by rw [hN]; positivity
  have hseedPersist := hpersist s T N γ u G hNpos hγpos hγ1
    hsT hu hwindow hseed'
  rcases hseedPersist t ⟨ht.1,lt_of_lt_of_le ht.2 (add_le_add_right hclock s)⟩ with hhot
  have hhot' : ENNReal.ofReal (k^(-σ))*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2) ≤
      volume {x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2 | 8*k < u (x,t)} := by
    simpa only [hfrac,hlevel] using hhot
  have hsubset : {x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2 | 8*k < u (x,t)} ⊆
      {x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2 | k < u (x,t)} := by
    rintro x ⟨hx,hxlevel⟩
    exact ⟨hx,by linarith⟩
  exact ⟨hhot',hhot'.trans (measure_mono hsubset)⟩

/-- The source iteration schedule obeys the exact clock recurrence and the
uniform window, radius, and delayed-step bounds needed by the stopping argument. -/
private theorem hot_iteration_schedule_source (p k K ρ C2 L s0 : ℝ)
    (hp : 2 < p) (hk : 0 < k) (hK : 2 ≤ K) (hρ : 0 < ρ) (hC2 : 0 < C2)
    (hL : 0 < L) (hL1 : L ≤ 1) (hρ1 : ρ ≤ 1/20)
    (hC2large : 2*(20:ℝ)^p ≤ C2)
    (hq1 : C2*PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationClock p k K ρ 1 = L)
    (hs0 : s0 ∈ Ioo (0:ℝ) ((2:ℝ)^p)) :
    C2*PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationClock p k K ρ 1 = L ∧
    ∀ i : ℕ, 1 ≤ i →
      PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationClock p k K ρ i = PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationClock p k K ρ 1*(2:ℝ)^(1-(i:ℝ)) ∧
      (L/2+C2*∑ j ∈ Finset.Icc 1 i, PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationClock p k K ρ j) =
        (L/2+C2*∑ j ∈ Finset.Icc 1 (i-1), PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationClock p k K ρ j)+
          C2*PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationClock p k K ρ i ∧
      L/2+C2*∑ j ∈ Finset.Icc 1 (i-1), PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationClock p k K ρ j < 5*(L/2) ∧
      s0+L/2+C2*∑ j ∈ Finset.Icc 1 (i-1), PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationClock p k K ρ j < s0+3*L ∧
      s0+3*L ≤ (2:ℝ)^p+3 ∧
      PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationRadius p ρ K i ≤ 1/20 ∧
      PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationClock p k K ρ i ≤
        (L/2+C2*∑ j ∈ Finset.Icc 1 (i-1), PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationClock p k K ρ j)/(20:ℝ)^p := by
  let q : ℕ → ℝ := PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationClock p k K ρ
  let rad : ℕ → ℝ := PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationRadius p ρ K
  let S : ℕ → ℝ := fun i => ∑ j ∈ Finset.Icc 1 (i-1), q j
  let ell : ℕ → ℝ := fun i => L/2+C2*S i
  have hKpos : 0 < K := lt_of_lt_of_le (by norm_num) hK
  have hq1eq : q 1 = L/C2 := by
    apply (eq_div_iff hC2.ne').2
    simpa only [q,mul_comm] using hq1
  have hq1pos : 0 < q 1 := by rw [hq1eq]; exact div_pos hL hC2
  have hqpos (i : ℕ) : 0 < q i := by
    dsimp [q,PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationClock,PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationLevel,PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationRadius]
    positivity
  have hqi (i : ℕ) : q i = q 1*(2:ℝ)^(1-(i:ℝ)) := by
    dsimp [q]
    exact hot_iteration_data_source p k K ρ hp hk hKpos hρ i
  have hqrec (i : ℕ) (hi : 1 ≤ i) : q (i+1) = q i/2 := by
    rw [hqi (i+1), hqi i]
    have hpow : (2:ℝ)^(1-((i+1:ℕ):ℝ)) = (2:ℝ)^(1-(i:ℝ))/2 := by
      rw [Nat.cast_add, Nat.cast_one]
      rw [show 1-((i:ℝ)+1)=(1-(i:ℝ))-1 by ring]
      rw [Real.rpow_sub (by norm_num : (0:ℝ)<2), Real.rpow_one]
    rw [hpow]
    ring
  have hSrec (i : ℕ) (hi : 1 ≤ i) : S (i+1) = S i+q i := by
    have hsum : (∑ j ∈ Finset.Icc 1 i, q j) =
        (∑ j ∈ Finset.Icc 1 (i-1), q j)+q i := by
      simpa only [Nat.sub_add_cancel hi] using
        (Finset.sum_Icc_succ_top (a := 1) (b := i-1) (by omega) q)
    change (∑ j ∈ Finset.Icc 1 i, q j) =
      (∑ j ∈ Finset.Icc 1 (i-1), q j)+q i
    exact hsum
  have hSnonneg (i : ℕ) : 0 ≤ S i := by
    dsimp [S]
    exact Finset.sum_nonneg fun j _ => (hqpos j).le
  have hSbound (i : ℕ) (hi : 1 ≤ i) : S i+2*q i ≤ 2*q 1 := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases hone : i=1
      · subst i
        have hSone : S 1=0 := by simp [S]
        rw [hSone]
        linarith
      · have hprev : 1 ≤ i-1 := by omega
        have hprevlt : i-1 < i := by omega
        have hind := ih (i-1) hprevlt hprev
        have hSi : S i = S (i-1)+q (i-1) := by
          have hh := hSrec (i-1) hprev
          rw [show (i-1)+1=i by omega] at hh
          exact hh
        have hqiPrev : q i=q (i-1)/2 := by
          have hh := hqrec (i-1) hprev
          rw [show (i-1)+1=i by omega] at hh
          exact hh
        calc
          S i+2*q i = S (i-1)+q (i-1)+2*(q (i-1)/2) := by rw [hSi,hqiPrev]
          _ = S (i-1)+2*q (i-1) := by ring
          _ ≤ 2*q 1 := hind
  have hqle (i : ℕ) (hi : 1 ≤ i) : q i ≤ q 1 := by
    rw [hqi i]
    have hii : (1:ℝ) ≤ (i:ℝ) := by exact_mod_cast hi
    have hexp : 1-(i:ℝ) ≤ 0 := by linarith
    have hfactor : (2:ℝ)^(1-(i:ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) hexp
    calc
      q 1*(2:ℝ)^(1-(i:ℝ)) ≤ q 1*1 := mul_le_mul_of_nonneg_left hfactor hq1pos.le
      _ = q 1 := by ring
  have hbase : 1 < (2:ℝ)*K^(p-2) := by
    have hKgt : 1 < K := by linarith
    have hpminus : 0 < p-2 := by linarith
    have hpow : 1 < K^(p-2) := Real.one_lt_rpow hKgt hpminus
    nlinarith
  have hC2pow : 0 < (20:ℝ)^p := Real.rpow_pos_of_pos (by norm_num) _
  have hratio : 2/C2 ≤ 1/(20:ℝ)^p := by
    apply (div_le_div_iff₀ hC2 hC2pow).2
    nlinarith only [hC2large]
  have hEllNonneg (i : ℕ) : 0 ≤ ell i := by
    dsimp [ell]
    exact add_nonneg (by linarith [hL]) (mul_nonneg hC2.le (hSnonneg i))
  have hEllHalf (i : ℕ) : L/2 ≤ ell i := by
    dsimp [ell]
    exact le_add_of_nonneg_right (mul_nonneg hC2.le (hSnonneg i))
  have hEllRec (i : ℕ) (hi : 1 ≤ i) : ell (i+1)=ell i+C2*q i := by
    dsimp [ell]
    rw [hSrec i hi]
    ring
  have hEllGeom (i : ℕ) (hi : 1 ≤ i) : ell i < 5*(L/2) := by
    have hsumlt : S i < 2*q 1 := by
      have hh := hSbound i hi
      have hqi' := hqpos i
      linarith
    have hsumscaled : C2*S i < 2*L := by
      calc
        C2*S i < C2*(2*q 1) := mul_lt_mul_of_pos_left hsumlt hC2
        _ = 2*L := by rw [← hq1]; ring
    dsimp [ell]
    nlinarith [hsumscaled]
  have hrad (i : ℕ) (hi : 1 ≤ i) : rad i ≤ 1/20 := by
    dsimp [rad,PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationRadius]
    have hexp : (1-(i:ℝ))/p ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg
      · exact sub_nonpos.mpr (by exact_mod_cast hi)
      · linarith
    have hfactor : (2*K^(p-2))^((1-(i:ℝ))/p) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hbase.le hexp
    calc
      ρ*(2*K^(p-2))^((1-(i:ℝ))/p) ≤ ρ*1 :=
        mul_le_mul_of_nonneg_left hfactor hρ.le
      _ ≤ 1/20 := by simpa only [mul_one] using hρ1
  have hqdelay (i : ℕ) (hi : 1 ≤ i) : q i ≤ ell i/(20:ℝ)^p := by
    have hq1bound : q 1 = L/C2 := hq1eq
    have hstep : q i ≤ q 1 := hqle i hi
    have hLell : L ≤ 2*ell i := by linarith [hEllHalf i]
    calc
      q i ≤ q 1 := hstep
      _ = L/C2 := hq1bound
      _ ≤ (2*ell i)/C2 := div_le_div_of_nonneg_right hLell hC2.le
      _ = ell i*(2/C2) := by ring
      _ ≤ ell i*(1/(20:ℝ)^p) := mul_le_mul_of_nonneg_left hratio (hEllNonneg i)
      _ = ell i/(20:ℝ)^p := by ring
  have htroom : s0+3*L ≤ (2:ℝ)^p+3 := by
    have hL3 : 3*L ≤ 3 := by nlinarith
    exact le_of_lt (by nlinarith [hs0.2,hL3])
  refine ⟨hq1,?_⟩
  intro i hi
  have htime : s0+L/2+C2*S i < s0+3*L := by
    have hh := hEllGeom i hi
    dsimp [ell] at hh
    nlinarith [hL]
  exact ⟨hqi i,
    (by simpa [ell,S,q] using hEllRec i hi),
    (by simpa [ell,S,q] using hEllGeom i hi),
    (by simpa [S,q] using htime),
    htroom,
    (by simpa [rad] using hrad i hi),
    (by simpa [ell,S,q] using hqdelay i hi)⟩

/-- Iterating the source doubling inequality propagates the initial lower bound. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Hot.hot_doubling_iterate_source (I : ℕ) (μ : ℕ → ℝ≥0∞) (a : ℝ≥0∞)
    (hI : 1 ≤ I) (hbase : a ≤ μ 1)
    (hdouble : ∀ j : ℕ, 1 ≤ j → j < I → 2*μ j ≤ μ (j+1)) :
    (2:ℝ≥0∞)^(I-1)*a ≤ μ I := by
  have hiter : ∀ m : ℕ, m+1 ≤ I → (2:ℝ≥0∞)^m*a ≤ μ (m+1) := by
    intro m hm
    induction m with
    | zero => simpa using hbase
    | succ m ih =>
      have hm' : m+1 ≤ I := by omega
      have hprev := ih hm'
      have hstep := hdouble (m+1) (by omega) (by omega)
      calc
        (2:ℝ≥0∞)^(m+1)*a = 2*((2:ℝ≥0∞)^m*a) := by rw [pow_succ]; ring
        _ ≤ 2*μ (m+1) := mul_le_mul_of_nonneg_left hprev (by norm_num : (0:ℝ≥0∞) ≤ 2)
        _ ≤ μ (m+2) := by simpa using hstep
  have hlast := hiter (I-1) (by omega)
  simpa only [Nat.sub_add_cancel hI] using hlast

/-- The geometric doubling budget turns the first-slab mass into terminal
persistence once the iteration windows have bounded total length. -/
private theorem hot_terminal_measure_persistence_source (I : ℕ) (μ : ℕ → ℝ≥0∞)
    (β L a : ℝ) (V Q : ℝ≥0∞)
    (hI : 1 ≤ I) (hβ : 0 ≤ β) (hβ10 : β ≤ 1/10)
    (hL1 : L ≤ 1)
    (hcoef : ENNReal.ofReal (1/2:ℝ) ≤
      (2:ℝ≥0∞)^(I-1)*ENNReal.ofReal a)
    (hbase : ENNReal.ofReal a*V ≤ μ 1)
    (hQ : Q ≤ ENNReal.ofReal (5*L/2)*V)
    (hdouble : ∀ j : ℕ, 1 ≤ j → j < I → 2*μ j ≤ μ (j+1)) :
    ENNReal.ofReal β*Q ≤ μ I := by
  have hiter := PParabolic.Regularity.Internal.LocalEnergy.Hot.hot_doubling_iterate_source I μ (ENNReal.ofReal a*V)
    hI hbase hdouble
  have hhalf : ENNReal.ofReal (1/2:ℝ)*V ≤ μ I := by
    calc
      ENNReal.ofReal (1/2:ℝ)*V ≤
          ((2:ℝ≥0∞)^(I-1)*ENNReal.ofReal a)*V :=
        mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ = (2:ℝ≥0∞)^(I-1)*(ENNReal.ofReal a*V) := by ring
      _ ≤ μ I := by simpa only [mul_assoc] using hiter
  have hreal : β*(5*L/2) ≤ (1/4:ℝ) := by nlinarith
  calc
    ENNReal.ofReal β*Q ≤ ENNReal.ofReal β*(ENNReal.ofReal (5*L/2)*V) :=
      mul_le_mul_of_nonneg_left hQ (by positivity)
    _ = ENNReal.ofReal (β*(5*L/2))*V := by
      rw [← mul_assoc, ENNReal.ofReal_mul hβ]
    _ ≤ ENNReal.ofReal (1/4:ℝ)*V :=
      mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hreal) (by positivity)
    _ ≤ ENNReal.ofReal (1/2:ℝ)*V :=
      mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (by norm_num)) (by positivity)
    _ ≤ μ I := hhalf

/-- The Whitney alternative charges the hot superlevel set to the stopping set. -/
private theorem hot_density_whitney_branch_source {n : ℕ} (hn : 2 ≤ n)
    (p ζ ρ δ : ℝ) (hp : 2 < p) (hζ : 0 < ζ) (hρ : 0 < ρ)
    (hδ : 0 < δ) (hδ1 : δ < 1)
    (x0 : PParabolic.HilbertVec n) (R0 t0 T0 : ℝ) (hT : 0 < T0)
    (hρbound : ρ ≤ min R0 (ζ^((p-2)/p)*T0^(1/p))/20)
    (E : Set (PParabolic.HilbertVec n × ℝ)) (hE : MeasurableSet E)
    (hEQ : E ⊆ PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0)
    (hne : PParabolic.Regularity.Internal.Selection.Hot.stoppingSet p ζ ρ δ (PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0) E ≠
      PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0)
    (hnolarge : ∀ y ∈ PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0,
      ¬PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y (ρ/4) ∩ PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0 ⊆
        PParabolic.Regularity.Internal.Selection.Hot.stoppingSet p ζ ρ δ (PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0) E) :
    volume E ≤ ENNReal.ofReal
      ((2:ℝ)^((n:ℝ)+p)*(2:ℝ)^((n:ℝ)+1)*δ) *
        volume (PParabolic.Regularity.Internal.Selection.Hot.stoppingSet p ζ ρ δ (PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0) E) := by
  have hp1 : 1 < p := by linarith
  have hsource := PParabolic.Regularity.Internal.Selection.Hot.whitney_paragraph_source hn p ζ ρ δ hp1 hζ hρ hδ hδ1
    x0 R0 t0 T0 hT hρbound E hE hEQ hne hnolarge
  dsimp only at hsource
  rcases hsource with ⟨_, ⟨r, _, _, _, _, hcover⟩⟩
  rcases hcover with ⟨I, _, _, _, _, _, _, hfinal⟩
  exact hfinal

/-- The global alternative charges the entire cylinder at the source coefficient. -/
private theorem hot_density_global_branch_source {n : ℕ} (p ζ ρ δ : ℝ)
    (hp : 2 < p) (hζ : 0 < ζ) (hρ : 0 < ρ) (hδ : 0 < δ)
    (x0 : PParabolic.HilbertVec n) (R0 t0 T0 : ℝ) (hR : 0 < R0) (hT : 0 < T0)
    (E : Set (PParabolic.HilbertVec n × ℝ)) (hE : MeasurableSet E)
    (hEQ : E ⊆ PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0)
    (hD : PParabolic.Regularity.Internal.Selection.Hot.stoppingSet p ζ ρ δ (PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0) E =
      PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0) :
    ENNReal.ofReal ((15:ℝ)^(-((n:ℝ)+p))*δ) *
      volume (PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0) ≤ volume E := by
  have hp1 : 1 < p := by linarith
  obtain ⟨S, hS, hqual, hdisj, hcover, hcharge⟩ :=
    PParabolic.Regularity.Internal.Selection.Hot.global_qualifying_charge p ζ ρ δ hp1 hζ hρ hδ x0 R0 t0 T0 hR hT
      E hE hEQ hD
  exact hcharge

/-- A large stopping cylinder yields a concentrated hot cylinder with the
stated source coefficient. -/
private theorem hot_density_concentration_branch_source {n : ℕ} (hn : 2 ≤ n)
    (p ζ ρ δ : ℝ) (hp : 2 < p) (hζ : 0 < ζ) (hρ : 0 < ρ)
    (hδ : 0 < δ) (hδ1 : δ < 1)
    (x0 : PParabolic.HilbertVec n) (R0 t0 T0 : ℝ) (hT : 0 < T0)
    (hρbound : ρ ≤ min R0 (ζ^((p-2)/p)*T0^(1/p))/20)
    (E : Set (PParabolic.HilbertVec n × ℝ)) (hE : MeasurableSet E)
    (hlarge : ∃ y ∈ PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0,
      PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y (ρ/4) ∩ PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0 ⊆
        PParabolic.Regularity.Internal.Selection.Hot.stoppingSet p ζ ρ δ (PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0) E) :
    ∃ z w : PParabolic.HilbertVec n × ℝ, w ∈ PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0 ∧
      PParabolic.Regularity.Internal.Selection.Hot.anisotropicDistance p ζ z w < 6*ρ ∧
      ENNReal.ofReal
        (min ((7:ℝ)^(-((n:ℝ)+p))*(8:ℝ)^(-((n:ℝ)+p)))
          ((2:ℝ)^(-(n:ℝ)-1)*(60:ℝ)^(-((n:ℝ)+p)))*δ) *
        volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z ρ) ≤ volume (E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z ρ) := by
  classical
  have hp1 : 1 < p := by linarith
  let Q := PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0
  let D := PParabolic.Regularity.Internal.Selection.Hot.stoppingSet p ζ ρ δ Q E
  rcases hlarge with ⟨y,hy,hlarge⟩
  let A : Set (PParabolic.HilbertVec n × ℝ) := PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y (ρ/4) ∩ Q
  have hsel (η : A) : ∃ z ∈ Q, ∃ r : ℝ, 0 < r ∧ r < ρ ∧
      η.val ∈ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z (3*r) ∧
      ENNReal.ofReal δ*volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z r) <
        volume (E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z (3*r)) :=
    PParabolic.Regularity.Internal.Selection.Hot.qualifying_selection p ζ ρ δ Q E y hlarge η.val η.property
  choose z hz r hr0 hrρ hη hqual using hsel
  by_cases hbig : ∃ η : A, ρ/8 ≤ r η
  · obtain ⟨η,hηr⟩ := hbig
    obtain ⟨k,hk,hkb,w,_,_,i,hdist,hcharge⟩ :=
      PParabolic.Regularity.Internal.Selection.Hot.large_radius_concentration p ζ ρ δ hp1 hζ hρ hδ Q E hE
        (z η) η.val η.property.2 (r η) hηr (hrρ η) (hη η) (hqual η)
    have hkR : (0:ℝ) < k := by exact_mod_cast hk
    have hinv : (7:ℝ)^(-((n:ℝ)+p)) ≤ (k:ℝ)⁻¹ := by
      rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 7)]
      exact inv_anti₀ hkR hkb
    have hcoef :
        min ((7:ℝ)^(-((n:ℝ)+p))*(8:ℝ)^(-((n:ℝ)+p)))
          ((2:ℝ)^(-(n:ℝ)-1)*(60:ℝ)^(-((n:ℝ)+p)))*δ ≤
        (k:ℝ)⁻¹*(8:ℝ)^(-((n:ℝ)+p))*δ := by
      apply mul_le_mul_of_nonneg_right _ hδ.le
      exact (min_le_left _ _).trans
        (mul_le_mul_of_nonneg_right hinv
          (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 8) _))
    exact ⟨w i,η.val,η.property.2,hdist,
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal hcoef) _).trans hcharge⟩
  · have hrsmall (η : A) : r η < ρ/8 := by
      apply lt_of_not_ge
      intro hh
      exact hbig ⟨η,hh⟩
    have hsmall := PParabolic.Regularity.Internal.Selection.Hot.small_qualifying_chain_source hn p ζ ρ δ hp1 hζ hρ hδ hδ1
      x0 R0 t0 T0 hT hρbound E hE y hy z r hz
      (fun η => ⟨hr0 η,hrsmall η⟩) hη hqual
    dsimp only at hsmall
    rcases hsmall with ⟨I,_,_,_,_,_,_,_,_,_,_,_,hcharge⟩
    have hcoef :
        min ((7:ℝ)^(-((n:ℝ)+p))*(8:ℝ)^(-((n:ℝ)+p)))
          ((2:ℝ)^(-(n:ℝ)-1)*(60:ℝ)^(-((n:ℝ)+p)))*δ ≤
        (2:ℝ)^(-(n:ℝ)-1)*(60:ℝ)^(-((n:ℝ)+p))*δ :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hδ.le
    have hcharge' :
        ENNReal.ofReal
          (min ((7:ℝ)^(-((n:ℝ)+p))*(8:ℝ)^(-((n:ℝ)+p)))
            ((2:ℝ)^(-(n:ℝ)-1)*(60:ℝ)^(-((n:ℝ)+p)))*δ) *
          volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y ρ) ≤ volume (E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y ρ) :=
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal hcoef) _).trans hcharge
    have hzero : PParabolic.Regularity.Internal.Selection.Hot.anisotropicDistance p ζ y y = 0 := by
      have hp0 : p⁻¹ ≠ 0 := by positivity
      simp [PParabolic.Regularity.Internal.Selection.Hot.anisotropicDistance, Real.zero_rpow hp0]
    exact ⟨y,y,hy,by rw [hzero]; linarith,hcharge'⟩

/-- Under the stated parameter bounds, either the stopping set is large, one
cylinder contains the stated fraction of the set, or the stopping set is full
with the stated measure bound. -/
private theorem hot_density_trichotomy_source {n : ℕ} (hn : 2 ≤ n)
    (p ζ ρ δ : ℝ) (hp : 2 < p) (hζ : 0 < ζ) (hρ : 0 < ρ)
    (hδ : 0 < δ) (hδ1 : δ < 1)
    (hδsmall : δ ≤ (32*((2:ℝ)^((n:ℝ)+p)*(2:ℝ)^((n:ℝ)+1)))⁻¹)
    (x0 : PParabolic.HilbertVec n) (R0 t0 T0 : ℝ) (hR : 0 < R0) (hT : 0 < T0)
    (hρbound : ρ ≤ min R0 (ζ^((p-2)/p)*T0^(1/p))/20)
    (E : Set (PParabolic.HilbertVec n × ℝ)) (hE : MeasurableSet E)
    (hEQ : E ⊆ PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0) :
    (32:ℝ≥0∞)*volume E ≤
        volume (PParabolic.Regularity.Internal.Selection.Hot.stoppingSet p ζ ρ δ (PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0) E) ∨
      (∃ z w : PParabolic.HilbertVec n × ℝ, w ∈ PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0 ∧
        PParabolic.Regularity.Internal.Selection.Hot.anisotropicDistance p ζ z w < 6*ρ ∧
        ENNReal.ofReal
          (min ((7:ℝ)^(-((n:ℝ)+p))*(8:ℝ)^(-((n:ℝ)+p)))
            ((2:ℝ)^(-(n:ℝ)-1)*(60:ℝ)^(-((n:ℝ)+p)))*δ) *
          volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z ρ) ≤ volume (E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z ρ)) ∨
      (PParabolic.Regularity.Internal.Selection.Hot.stoppingSet p ζ ρ δ (PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0) E =
          PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0 ∧
        ENNReal.ofReal ((15:ℝ)^(-((n:ℝ)+p))*δ) *
          volume (PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0) ≤ volume E) := by
  let Q := PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0
  let D := PParabolic.Regularity.Internal.Selection.Hot.stoppingSet p ζ ρ δ Q E
  by_cases hD : D=Q
  · right
    right
    refine ⟨hD,?_⟩
    exact hot_density_global_branch_source p ζ ρ δ hp hζ hρ hδ
      x0 R0 t0 T0 hR hT E hE hEQ hD
  · by_cases hlarge : ∃ y ∈ Q, PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y (ρ/4) ∩ Q ⊆ D
    · right
      left
      exact hot_density_concentration_branch_source hn p ζ ρ δ hp hζ hρ hδ hδ1
        x0 R0 t0 T0 hT hρbound E hE hlarge
    · left
      have hnotlarge : ∀ y ∈ Q, ¬PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y (ρ/4) ∩ Q ⊆ D := by
        intro y hy hylarge
        exact hlarge ⟨y,hy,hylarge⟩
      have hwhit := hot_density_whitney_branch_source hn p ζ ρ δ hp hζ hρ
        hδ hδ1 x0 R0 t0 T0 hT hρbound E hE hEQ hD hnotlarge
      have hC0 : 0 < (2:ℝ)^((n:ℝ)+p)*(2:ℝ)^((n:ℝ)+1) := by positivity
      have hcoef : 32*((2:ℝ)^((n:ℝ)+p)*(2:ℝ)^((n:ℝ)+1)*δ) ≤ 1 := by
        have hden : 0 < 32*((2:ℝ)^((n:ℝ)+p)*(2:ℝ)^((n:ℝ)+1)) := by positivity
        have hh0 : δ ≤ (1:ℝ)/(32*((2:ℝ)^((n:ℝ)+p)*(2:ℝ)^((n:ℝ)+1))) := by
          simpa only [one_div] using hδsmall
        have hh := (le_div_iff₀ hden).mp hh0
        nlinarith
      have h32 : (32:ℝ≥0∞) = ENNReal.ofReal (32:ℝ) := by norm_num
      calc
        (32:ℝ≥0∞)*volume E ≤
            (32:ℝ≥0∞)*(ENNReal.ofReal
              ((2:ℝ)^((n:ℝ)+p)*(2:ℝ)^((n:ℝ)+1)*δ)*volume D) :=
          mul_le_mul_of_nonneg_left hwhit (by positivity : (0:ℝ≥0∞) ≤ 32)
        _ = ENNReal.ofReal
              (32*((2:ℝ)^((n:ℝ)+p)*(2:ℝ)^((n:ℝ)+1)*δ))*volume D := by
          rw [h32, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 32)]
          ring
        _ ≤ ENNReal.ofReal (1:ℝ)*volume D :=
          mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hcoef) (by positivity)
        _ = volume D := by rw [ENNReal.ofReal_one, one_mul]

/-- Assuming a bounded energy trace `htrace` and initial density bound `hseed`,
there are time and level-loss constants giving space-time and time-slice lower
bounds on the fixed source ball. -/
private theorem hot_scaled_step_application_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (δ : ℝ)
    (hδ : 0 < δ) (hδ1 : δ < 1)
    (s T : ℝ) (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (htrace : PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p s T u G)
    (y : PParabolic.Space n) (r N t : ℝ) (hr : 0 < r) (hN : 0 < N)
    (ht : t ∈ Ico s T)
    (hball : {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 4*r} ⊆
      {x : PParabolic.Space n | PParabolic.spatialLength x < 8})
    (hseed : ENNReal.ofReal δ *
      volume {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < r} ≤
      volume {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < r ∧ N < u (x,t)}) :
    ∃ Tδ μo μhat θ : ℝ,
      0 < Tδ ∧ 0 < μo ∧ μhat = (1/2:ℝ)*min μo 1 ∧
      0 < μhat ∧ μhat ≤ 1/2 ∧ θ = -Real.log μhat/Real.log 2 ∧ 0 < θ ∧
      ∀ _hwindow : t+Tδ*N^(2-p.val)*r^p.val ≤ T,
        (∀ᵐ z ∂volume.restrict
          ({x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 2*r} ×ˢ
            Ioo (t+Tδ*N^(2-p.val)*r^p.val/2)
              (t+Tδ*N^(2-p.val)*r^p.val)), μo*N ≤ u z) ∧
        ∀ τ ∈ Ioo (t+Tδ*N^(2-p.val)*r^p.val/2)
            (t+Tδ*N^(2-p.val)*r^p.val),
          ∀ᵐ x ∂volume.restrict {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 2*r},
            μhat*N < u (x,τ) := by
  obtain ⟨Tδ,μo,μhat,θ,hTδ,hμo,hμhatEq,hμhat,hμhat1,hθEq,hθ,
      hstage⟩ := PParabolic.Regularity.Internal.LocalEnergy.Hot.hot_scaled_step_source n hn p hp δ hδ hδ1
  refine ⟨Tδ,μo,μhat,θ,hTδ,hμo,hμhatEq,hμhat,hμhat1,hθEq,hθ,?_⟩
  intro _
  exact hstage s T u G htrace y r N t hr hN ht hball (by assumption) hseed

/-- The statically chosen local-expansion constants apply to each bounded
source-energy trace and its matching initial density. -/
private theorem hot_local_expansion_stage_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (θ : ℝ) (hθpos : 0 < θ) :
    ∃ δ α A B γ Tα μα a : ℝ,
      0 < δ ∧ δ < 1 ∧ α = (3:ℝ)^(-((n:ℝ)+p.val))*δ ∧
      0 < A ∧ A < B ∧ 0 < γ ∧ γ < 1 ∧
      (1/16:ℝ) ≤ (B-A)/(2*B+4) ∧
      ∀ (y : PParabolic.Space n) (r N s : ℝ), 0 < r → 0 < N →
      ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Regularity.Internal.LocalEnergy.Hot.HasBoundedEnergyOnTraceBall hn p hp y (6*r) s
        (s+B*N^(2-p.val)*r^p.val) u G →
      ENNReal.ofReal α*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y r) ≤
        volume {x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall y r | N < u (x,s)} →
      let t := s+(3/4:ℝ)*Tα*N^(2-p.val)*r^p.val
      (∀ᵐ x ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y (2*r)),
        μα*N ≤ u (x,t) ∧ 2*a*N ≤ u (x,t)) ∧
      (∀ᵐ z ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y (3*r) ×ˢ
        Ioo (s+A*N^(2-p.val)*r^p.val) (s+B*N^(2-p.val)*r^p.val)), γ*N < u z) := by
  obtain ⟨C0,c0,δ,α,A,B,γ,K,C2,C6,σ,c,β,Tα,μα,a,
      _hC0eq,_hc0eq,_hC0,_hc0,hδ,hδlt,hα,hA,hAB,hγ,hγlt,hcharge16,
      _hK,_hC2,_hC2double,_hθ,_hC6,_hσ,_hσpos,_hc,_hc1,_hβ,hExpansion⟩ :=
    exists_hot_static_constant_bundle_source n hn p hp θ hθpos
  exact ⟨δ,α,A,B,γ,Tα,μα,a,hδ,
    lt_of_lt_of_le hδlt (min_le_left _ _),hα,hA,hAB,hγ,hγlt,hcharge16,
    hExpansion⟩

/-- Apply the delayed measure-gain estimate once its geometric finite-cover
certificate has been supplied for the bad set. -/
private theorem hot_delayed_gain_stage_source {n : ℕ} (p : PParabolic.Exponent) (hp : 2 < p.val)
    (N ϱ δ A B Cx γ t0 T0 : ℝ) (hN : 0 < N)
    (hϱ : 0 < ϱ) (hϱ1 : ϱ ≤ 1) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hA : 0 ≤ A) (hAB : A < B) (hCx : 1 ≤ Cx) (hγ : 0 < γ) (hγ1 : γ < 1)
    (hT : 0 < T0)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (hroom : PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 8 ×ˢ
      Ioo t0 (t0+T0+B*(N^(2-p.val)*ϱ^p.val)) ⊆ U)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.IsWeakSupersolutionWith p U u G)
    (hnonneg : ∀ᵐ z ∂volume.restrict U, 0 ≤ u z)
    (hexpand : ∀ (x : PParabolic.Space n) (r τ : ℝ), x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 2 →
      0 < r → r ≤ ϱ → PParabolic.Regularity.LocalEnergy.Hot.spatialBall x (Cx*r) ⊆ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 8 →
      PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u τ →
      ENNReal.ofReal δ * volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x r) <
        volume {y ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall x r | N < u (y,τ)} →
      Ioo (τ+A*(N^(2-p.val)*r^p.val)) (τ+B*(N^(2-p.val)*r^p.val)) ⊆
        Ioo t0 (t0+T0+B*(N^(2-p.val)*ϱ^p.val)) →
      ∀ᵐ z ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x (3*r) ×ˢ
        Ioo (τ+A*(N^(2-p.val)*r^p.val)) (τ+B*(N^(2-p.val)*r^p.val))), γ*N < u z)
    (D : Set (PParabolic.Space n × ℝ)) (hD : MeasurableSet D)
    (hDQ : D ⊆ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 2 ×ˢ Ioo t0 (t0+T0))
    (hcover : ∀ ε : ℝ, 0 < ε → ∃ (J : ℕ) (x : Fin J → PParabolic.Space n)
        (r s : Fin J → ℝ),
      (∀ j, x j ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 2) ∧
      (∀ j, 0 < r j ∧ r j ≤ ϱ) ∧
      (∀ j, PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (Cx*r j) ⊆ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 8) ∧
      (∀ j, ENNReal.ofReal δ*volume
          (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (r j) ×ˢ
            Ioo (s j-N^(2-p.val)*(r j)^p.val)
              (s j+N^(2-p.val)*(r j)^p.val)) <
        volume ((PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (r j) ×ˢ
          Ioo (s j-N^(2-p.val)*(r j)^p.val)
            (s j+N^(2-p.val)*(r j)^p.val)) ∩
          (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 2 ×ˢ Ioo t0 (t0+T0)) ∩ {z | N < u z})) ∧
      volume (D \ (⋃ j, (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (r j) ×ˢ
        Ioo (s j-N^(2-p.val)*(r j)^p.val)
          (s j+N^(2-p.val)*(r j)^p.val)) ∩
        (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 2 ×ˢ Ioo t0 (t0+T0)))) < ENNReal.ofReal ε) :
    let Q1 := PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2 ×ˢ
      Ioo t0 (t0+T0+B*(N^(2-p.val)*ϱ^p.val))
    let E := (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2 ×ˢ Ioo t0 (t0+T0)) ∩ {z | N < u z}
    let c := (B-A)/(2*B+4)
    (ENNReal.ofReal (2/c)*volume E ≤ volume D →
      2*volume E ≤ volume (Q1 ∩ {z | γ*N < u z})) := by
  have hgain := PParabolic.Regularity.Internal.LocalEnergy.Hot.hot_delayed_measure_gain_source p hp N ϱ δ A B Cx γ t0 T0
    hN hϱ hϱ1 hδ hδ1 hA hAB hCx hγ hγ1 hT U hU hroom u G hu hnonneg
    hexpand D hD hDQ hcover
  exact hgain.2.2

/-- The propagation kernel's δ-dependent time and loss constants are selected
before a particular source ball or solution is supplied. -/
private theorem hot_propagation_stage_constants_source (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (δ : ℝ) (hδ : δ ∈ Ioo 0 1) :
    ∃ Tstar μstar θ κ Cwalk : ℝ,
      0 < Tstar ∧ 0 < μstar ∧ μstar ≤ 1/2 ∧
      θ = -Real.log μstar/Real.log 2 ∧ 0 < θ ∧ 0 < κ ∧ 0 < Cwalk ∧
      ∃ Tδ μδ c1 cδ Cδ Aδ η A : ℝ,
        0 < Tδ ∧ 0 < μδ ∧ μδ ≤ 1/2 ∧ 0 < c1 ∧ 0 < cδ ∧ 0 < Cδ ∧
        0 < Aδ ∧ 0 < η ∧ η < 1 ∧ 0 < A ∧
        A+2 ≤ κ*η^(2-p.val)*(1/4:ℝ)^p.val := by
  obtain ⟨_L,Tstar,μstar,θ,κ,Cwalk,hTstar,hμstar,hμstarHalf,
      hθEq,hθ,hκ,hCwalk,hforδ⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Hot.exists_hot_propagation_construction n hn p hp
  obtain ⟨Tδ,μδ,c1,cδ,Cδ,Aδ,η,A,hTδ,hμδ,hμδHalf,hc1,hcδ,
      hCδ,hAδ,hη,hη1,hA,hscale,_happly⟩ := hforδ δ hδ
  exact ⟨Tstar,μstar,θ,κ,Cwalk,hTstar,hμstar,hμstarHalf,
    hθEq,hθ,hκ,hCwalk,Tδ,μδ,c1,cδ,Cδ,Aδ,η,A,
    hTδ,hμδ,hμδHalf,hc1,hcδ,hCδ,hAδ,hη,hη1,hA,hscale⟩

/-- Apply the propagation construction at one source ball and retain its
Lebesgue-time spatial lower bound on the target ball. -/
private theorem hot_propagation_slice_stage_source (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (δ : ℝ) (hδ : δ ∈ Ioo 0 1) :
    ∃ θ cδ Aδ : ℝ,
      0 < θ ∧ 0 < cδ ∧ 0 < Aδ ∧
      ∀ (y : PParabolic.Space n) (r N H0 s : ℝ), y ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 3 →
        0 < r → r ≤ 1/16 → 0 < N → 0 < H0 → H0 ≤ N*r^θ →
        ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
        PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p s (s+Aδ*H0^(2-p.val)) u G →
        ENNReal.ofReal δ*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y r) ≤
          volume {x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall y r | N < u (x,s)} →
        ∃ τ : ℝ, PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u τ ∧ s < τ ∧
          τ < s+Aδ*H0^(2-p.val) ∧
          ∀ᵐ x ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 4),
            cδ*N*r^θ ≤ u (x,τ) ∧ cδ*H0 ≤ u (x,τ) := by
  obtain ⟨L,Tstar,μstar,θ,κ,Cwalk,hTstar,hμstar,hμstarHalf,
      hθEq,hθ,hκ,hCwalk,hforδ⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Hot.exists_hot_propagation_construction n hn p hp
  obtain ⟨Tδ,μδ,c1,cδ,Cδ,Aδ,η,A,hTδ,hμδ,hμδHalf,hc1,hcδ,
      hCδ,hAδ,hη,hη1,hA,hscale,hstage⟩ := hforδ δ hδ
  refine ⟨θ,cδ,Aδ,hθ,hcδ,hAδ,?_⟩
  intro y r N H0 s hy hr hr16 hN hH0 hscaleInput u G htrace hseed
  have happ := hstage y r N H0 s hy hr hr16 hN hH0 hscaleInput u G htrace hseed
  rcases happ with ⟨j, _hRlo, _hRhi, _hsmall, hrest⟩
  dsimp only at hrest
  rcases hrest with ⟨_, hrest1⟩
  rcases hrest1 with ⟨_, hrest2⟩
  rcases hrest2 with ⟨_, hrest3⟩
  rcases hrest3 with ⟨_, hrest4⟩
  rcases hrest4 with ⟨_, hrest5⟩
  rcases hrest5 with ⟨_z,_a,_b,_hz0,hrestz⟩
  rcases hrestz with ⟨_, hrestz1⟩
  rcases hrestz1 with ⟨_, hrestz2⟩
  rcases hrestz2 with ⟨_, hrestz3⟩
  rcases hrestz3 with ⟨_, hrestz4⟩
  rcases hrestz4 with ⟨_, hrestz5⟩
  rcases hrestz5 with ⟨_, hrestz6⟩
  rcases hrestz6 with ⟨_, hrestz7⟩
  rcases hrestz7 with ⟨_, hrestz8⟩
  rcases hrestz8 with ⟨_, hrestz9⟩
  rcases hrestz9 with ⟨_, hrestz10⟩
  rcases hrestz10 with ⟨_, hrestz11⟩
  rcases hrestz11 with ⟨_, hrestz12⟩
  rcases hrestz12 with ⟨_, hrestz13⟩
  rcases hrestz13 with ⟨_, hrestz14⟩
  rcases hrestz14 with ⟨τ, hfinal⟩
  rcases hfinal with ⟨_hτwindow,hτLeb,hτs,hτend,hτae⟩
  exact ⟨τ,hτLeb,hτs,hτend,hτae⟩

/-- A bounded open set admits a compact core with arbitrarily small volume
remainder. -/
private theorem hot_open_compact_core_source {n : ℕ} (D : Set (PParabolic.Space n × ℝ))
    (hDopen : IsOpen D) (hDfinite : volume D < ⊤) :
    ∀ ε : ℝ, 0 < ε →
      ∃ K : Set (PParabolic.Space n × ℝ), IsCompact K ∧ K ⊆ D ∧
        volume (D \ K) < ENNReal.ofReal ε := by
  intro ε hε
  have hεe : 0 < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr hε
  by_cases hDzero : volume D = 0
  · refine ⟨∅, isCompact_empty, empty_subset _, ?_⟩
    simpa [hDzero] using hεe
  · have hDpos : 0 < volume D := pos_iff_ne_zero.mpr hDzero
    have hregular : MeasureTheory.Measure.InnerRegularWRT
        (volume : MeasureTheory.Measure (PParabolic.Space n × ℝ)) IsCompact IsOpen :=
      MeasureTheory.Measure.Regular.innerRegular
        (μ := (volume : MeasureTheory.Measure (PParabolic.Space n × ℝ)))
    have hregularD := hregular.measure_eq_iSup hDopen
    by_cases hεle : ENNReal.ofReal ε ≤ volume D
    · have hthreshold : volume D - ENNReal.ofReal ε < volume D :=
        ENNReal.sub_lt_self hDfinite.ne hDzero hεe.ne'
      rw [hregularD] at hthreshold
      rcases (lt_iSup_iff).mp hthreshold with ⟨K, hKthreshold⟩
      rcases (lt_iSup_iff).mp hKthreshold with ⟨hKD, hKthreshold⟩
      rcases (lt_iSup_iff).mp hKthreshold with ⟨hKcompact, hKmeasure⟩
      rw [← hregularD] at hKmeasure
      have hKleD : volume K ≤ volume D := measure_mono hKD
      have hKfinite : volume K ≠ ⊤ := hKcompact.measure_lt_top.ne
      have hdiff : volume (D \ K) = volume D - volume K := by
        exact measure_sdiff hKD hKcompact.measurableSet.nullMeasurableSet hKfinite
      refine ⟨K, hKcompact, hKD, ?_⟩
      rw [hdiff]
      have hnear : volume D < volume K + ENNReal.ofReal ε := by
        calc
          volume D = (volume D - ENNReal.ofReal ε) + ENNReal.ofReal ε :=
            (tsub_add_cancel_of_le hεle).symm
          _ < volume K + ENNReal.ofReal ε :=
            (ENNReal.add_lt_add_iff_right (a := ENNReal.ofReal ε)
              ENNReal.ofReal_ne_top).2 hKmeasure
      have hnear' : (volume D - volume K) + volume K <
          ENNReal.ofReal ε + volume K := by
        rw [tsub_add_cancel_of_le hKleD]
        simpa only [add_comm] using hnear
      exact (ENNReal.add_lt_add_iff_right (a := volume K) hKfinite).mp hnear'
    · have hDltε : volume D < ENNReal.ofReal ε := lt_of_not_ge hεle
      have hthreshold : (0:ENNReal) < volume D := hDpos
      rw [hregularD] at hthreshold
      rcases (lt_iSup_iff).mp hthreshold with ⟨K, hKthreshold⟩
      rcases (lt_iSup_iff).mp hKthreshold with ⟨hKD, hKthreshold⟩
      rcases (lt_iSup_iff).mp hKthreshold with ⟨hKcompact, hKmeasure⟩
      have hKleD : volume K ≤ volume D := measure_mono hKD
      have hKfinite : volume K ≠ ⊤ := hKcompact.measure_lt_top.ne
      have hdiff : volume (D \ K) = volume D - volume K := by
        exact measure_sdiff hKD hKcompact.measurableSet.nullMeasurableSet hKfinite
      refine ⟨K, hKcompact, hKD, ?_⟩
      rw [hdiff]
      calc
        volume D - volume K < volume D :=
          ENNReal.sub_lt_self hDfinite.ne hDzero hKmeasure.ne'
        _ < ENNReal.ofReal ε := hDltε

/-- A compact core reduces an open countable or uncountable box cover to a
finite delayed-gain cover with an arbitrarily small residual. -/
private theorem hot_delayed_finite_box_cover_source {n : ℕ} (p : PParabolic.Exponent)
    (Q D : Set (PParabolic.Space n × ℝ)) (hQopen : IsOpen Q) (hDopen : IsOpen D)
    (hDfinite : volume D < ⊤) (hDQ : D ⊆ Q)
    (N ϱ δ Cx : ℝ) (u : PParabolic.Space n × ℝ → ℝ)
    {ι : Type*} (B : ι → Set (PParabolic.Space n × ℝ))
    (x : ι → PParabolic.Space n) (r s : ι → ℝ)
    (hB : ∀ i, B i = PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x i) (r i) ×ˢ
      Ioo (s i-N^(2-p.val)*(r i)^p.val) (s i+N^(2-p.val)*(r i)^p.val))
    (hcover : D ⊆ ⋃ i, B i)
    (hcenter : ∀ i, x i ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 2)
    (hradius : ∀ i, 0 < r i ∧ r i ≤ ϱ)
    (hspace : ∀ i, PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x i) (Cx*r i) ⊆ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 8)
    (hdensity : ∀ i, ENNReal.ofReal δ*volume (B i) <
      volume (B i ∩ Q ∩ {z | N < u z})) :
    ∀ ε : ℝ, 0 < ε →
      ∃ J : ℕ, ∃ x' : Fin J → PParabolic.Space n, ∃ r' s' : Fin J → ℝ,
        (∀ j, x' j ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 2) ∧
        (∀ j, 0 < r' j ∧ r' j ≤ ϱ) ∧
        (∀ j, PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x' j) (Cx*r' j) ⊆ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 8) ∧
        (∀ j, ENNReal.ofReal δ*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x' j) (r' j) ×ˢ
          Ioo (s' j-N^(2-p.val)*(r' j)^p.val)
            (s' j+N^(2-p.val)*(r' j)^p.val)) <
          volume ((PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x' j) (r' j) ×ˢ
            Ioo (s' j-N^(2-p.val)*(r' j)^p.val)
              (s' j+N^(2-p.val)*(r' j)^p.val)) ∩ Q ∩ {z | N < u z})) ∧
        volume (D \ (⋃ j, (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x' j) (r' j) ×ˢ
          Ioo (s' j-N^(2-p.val)*(r' j)^p.val)
            (s' j+N^(2-p.val)*(r' j)^p.val)) ∩ Q)) < ENNReal.ofReal ε := by
  classical
  intro ε hε
  obtain ⟨K,hKcompact,hKD,hKsmall⟩ :=
    hot_open_compact_core_source D hDopen hDfinite ε hε
  let U : ι → Set (PParabolic.Space n × ℝ) := fun i => B i ∩ Q
  have hUopen : ∀ i, IsOpen (U i) := fun i => by
    dsimp [U]
    rw [hB i]
    exact (PParabolic.Regularity.Internal.LocalEnergy.Hot.isOpen_spatialBall _ _).prod isOpen_Ioo |>.inter hQopen
  have hKU : K ⊆ ⋃ i, U i := by
    intro z hz
    have hzD : z ∈ D := hKD hz
    have hzB : z ∈ ⋃ i, B i := hcover hzD
    rcases mem_iUnion.mp hzB with ⟨i,hi⟩
    exact mem_iUnion.mpr ⟨i,⟨hi,hDQ hzD⟩⟩
  obtain ⟨T,hKT⟩ := hKcompact.elim_finite_subcover U hUopen hKU
  let T' := {i : ι // i ∈ T}
  have hT'fintype : Fintype T' := Finset.fintypeCoeSort T
  let J : ℕ := @Fintype.card T' hT'fintype
  let e : T' ≃ Fin J := @Fintype.equivFin T' hT'fintype
  let idx : Fin J → ι := fun j => (e.symm j).val
  let x' : Fin J → PParabolic.Space n := fun j => x (idx j)
  let r' : Fin J → ℝ := fun j => r (idx j)
  let s' : Fin J → ℝ := fun j => s (idx j)
  have hKfinite : K ⊆ ⋃ j, U (idx j) := by
    intro z hz
    rcases mem_iUnion₂.mp (hKT hz) with ⟨i,hi,hzU⟩
    let j : Fin J := e ⟨i,hi⟩
    have hidx : idx j = i := by simp [idx,j]
    exact mem_iUnion.mpr ⟨j, by simpa only [hidx] using hzU⟩
  have hremSubset : D \ (⋃ j, U (idx j)) ⊆ D \ K := by
    intro z hz
    refine ⟨hz.1, ?_⟩
    intro hzK
    exact hz.2 (hKfinite hzK)
  have hrem : volume (D \ (⋃ j, U (idx j))) < ENNReal.ofReal ε :=
    (measure_mono hremSubset).trans_lt hKsmall
  have hboxFin (j : Fin J) : B (idx j) =
      PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x' j) (r' j) ×ˢ
        Ioo (s' j-N^(2-p.val)*(r' j)^p.val)
          (s' j+N^(2-p.val)*(r' j)^p.val) := by
    rw [hB (idx j)]
  have hunion : (⋃ j, U (idx j)) =
      ⋃ j, (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x' j) (r' j) ×ˢ
        Ioo (s' j-N^(2-p.val)*(r' j)^p.val)
          (s' j+N^(2-p.val)*(r' j)^p.val)) ∩ Q := by
    apply Set.iUnion_congr
    intro j
    dsimp [U]
    rw [hboxFin j]
  refine ⟨J,x',r',s',?_,?_,?_,?_,?_⟩
  · intro j
    exact hcenter (idx j)
  · intro j
    exact hradius (idx j)
  · intro j
    exact hspace (idx j)
  · intro j
    simpa only [hboxFin j] using hdensity (idx j)
  · rw [← hunion]
    exact hrem

/-- The stopping set's expanded Whitney cylinders provide the finite box
cover required by the delayed-gain estimate. -/
private theorem hot_delayed_ball_measure_source {n : ℕ} (x : PParabolic.Space n)
    (r : ℝ) : volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x r) =
      volume (Metric.ball (PParabolic.HilbertVec.ofVec x) r) := by
  have hvolmap : Measure.map (PParabolic.HilbertVec.ofVec (n := n))
      (volume : Measure (PParabolic.Space n)) = (volume : Measure (PParabolic.HilbertVec n)) :=
    (PiLp.volume_preserving_toLp (Fin n)).map_eq
  have hm : Measurable (PParabolic.HilbertVec.ofVec (n := n)) :=
    (PParabolic.HilbertVec.ofVecL n).continuous.measurable
  have hpre : PParabolic.HilbertVec.ofVec ⁻¹' Metric.ball (PParabolic.HilbertVec.ofVec x) r =
      PParabolic.Regularity.LocalEnergy.Hot.spatialBall x r := by
    ext y
    have hsub : PParabolic.HilbertVec.ofVec y-PParabolic.HilbertVec.ofVec x =
        PParabolic.HilbertVec.ofVec (y-x) := by
      apply PiLp.ext
      intro i
      rfl
    have hdist : dist (PParabolic.HilbertVec.ofVec y) (PParabolic.HilbertVec.ofVec x) =
        PParabolic.spatialLength (y-x) := by
      rw [dist_eq_norm, hsub, ← PParabolic.Analysis.spatialLength_eq_norm]
    change dist (PParabolic.HilbertVec.ofVec y) (PParabolic.HilbertVec.ofVec x) < r ↔
      PParabolic.spatialLength (y-x) < r
    rw [hdist]
  rw [← hvolmap, Measure.map_apply hm Metric.isOpen_ball.measurableSet, hpre]

private theorem hot_delayed_box_volume_scale_source {n : ℕ} (p N : ℝ)
    (x : PParabolic.Space n) (s a r : ℝ) (ha : 0 < a) (hr : 0 < r) :
    volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x (a*r) ×ˢ
      Ioo (s-N^(2-p)*(a*r)^p) (s+N^(2-p)*(a*r)^p)) =
      ENNReal.ofReal (a^((n:ℝ)+p)) *
        volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x r ×ˢ
          Ioo (s-N^(2-p)*r^p) (s+N^(2-p)*r^p)) := by
  have htime : ENNReal.ofReal
      ((s+N^(2-p)*(a*r)^p)-(s-N^(2-p)*(a*r)^p)) =
      ENNReal.ofReal (a^p) * ENNReal.ofReal
        ((s+N^(2-p)*r^p)-(s-N^(2-p)*r^p)) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ha.le _)]
    congr 1
    rw [Real.mul_rpow ha.le hr.le]
    ring
  have hspace : volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x (a*r)) =
      ENNReal.ofReal (a^(n:ℝ)) * volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x r) := by
    rw [hot_delayed_ball_measure_source, hot_delayed_ball_measure_source,
      Measure.addHaar_ball_mul_of_pos volume (PParabolic.HilbertVec.ofVec x) ha r,
      Measure.addHaar_ball_center volume (PParabolic.HilbertVec.ofVec x) r,
      finrank_euclideanSpace_fin]
    have hcast : (a:ℝ)^(n:ℝ) = a^n := Real.rpow_natCast a n
    rw [← hcast]
  rw [Measure.volume_eq_prod (PParabolic.Space n) ℝ, Measure.prod_prod,
    Measure.prod_prod, hspace, Real.volume_Ioo, Real.volume_Ioo, htime]
  rw [Real.rpow_add ha, Real.rpow_natCast,
    ENNReal.ofReal_mul (pow_nonneg ha.le n)]
  ring

private theorem hot_stopping_finite_cover_stage_source {n : ℕ} (p : PParabolic.Exponent)
    (N ϱ δ t0 T0 : ℝ) (hδ : 0 < δ) (u : PParabolic.Space n × ℝ → ℝ)
    (hspaceRaw : ∀ x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2, ∀ r ∈ Ioo 0 ϱ,
      PParabolic.Regularity.LocalEnergy.Hot.spatialBall x (18*r) ⊆ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 8) :
    ∀ ε : ℝ, 0 < ε →
      ∃ J : ℕ, ∃ x : Fin J → PParabolic.Space n, ∃ r s : Fin J → ℝ,
        (∀ j, x j ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 2) ∧
        (∀ j, 0 < r j ∧ r j ≤ 3*ϱ) ∧
        (∀ j, PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (6*r j) ⊆ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 8) ∧
        (∀ j, ENNReal.ofReal ((3:ℝ)^(-((n:ℝ)+p.val))*δ) *
          volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (r j) ×ˢ
            Ioo (s j-N^(2-p.val)*(r j)^p.val)
              (s j+N^(2-p.val)*(r j)^p.val)) <
          volume ((PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (r j) ×ˢ
            Ioo (s j-N^(2-p.val)*(r j)^p.val)
              (s j+N^(2-p.val)*(r j)^p.val)) ∩
            (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 2 ×ˢ Ioo t0 (t0+T0)) ∩ {z | N < u z})) ∧
        let Q : Set (PParabolic.Space n × ℝ) :=
          PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2 ×ˢ Ioo t0 (t0+T0)
        let E : Set (PParabolic.Space n × ℝ) := Q ∩ {z | N < u z}
        let D : Set (PParabolic.Space n × ℝ) := Q ∩
          ⋃ z ∈ Q, ⋃ r₀ ∈ Ioo 0 ϱ,
            ⋃ (_ : ENNReal.ofReal δ * volume
              (PParabolic.Regularity.LocalEnergy.Hot.spatialBall z.1 r₀ ×ˢ Ioo
                (z.2-N^(2-p.val)*r₀^p.val) (z.2+N^(2-p.val)*r₀^p.val)) <
              volume (E ∩ (PParabolic.Regularity.LocalEnergy.Hot.spatialBall z.1 (3*r₀) ×ˢ Ioo
                (z.2-N^(2-p.val)*(3*r₀)^p.val)
                (z.2+N^(2-p.val)*(3*r₀)^p.val)))),
              PParabolic.Regularity.LocalEnergy.Hot.spatialBall z.1 (3*r₀) ×ˢ Ioo
                (z.2-N^(2-p.val)*(3*r₀)^p.val)
                (z.2+N^(2-p.val)*(3*r₀)^p.val)
        volume (D \
          (⋃ j, (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (r j) ×ˢ
            Ioo (s j-N^(2-p.val)*(r j)^p.val)
              (s j+N^(2-p.val)*(r j)^p.val)) ∩ Q)) < ENNReal.ofReal ε := by
  classical
  let Q : Set (PParabolic.Space n × ℝ) :=
    PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2 ×ˢ Ioo t0 (t0+T0)
  let E : Set (PParabolic.Space n × ℝ) := Q ∩ {z | N < u z}
  let D : Set (PParabolic.Space n × ℝ) := Q ∩
    ⋃ z ∈ Q, ⋃ r₀ ∈ Ioo 0 ϱ,
      ⋃ (_ : ENNReal.ofReal δ * volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall z.1 r₀ ×ˢ
        Ioo (z.2-N^(2-p.val)*r₀^p.val) (z.2+N^(2-p.val)*r₀^p.val)) <
        volume (E ∩ (PParabolic.Regularity.LocalEnergy.Hot.spatialBall z.1 (3*r₀) ×ˢ
          Ioo (z.2-N^(2-p.val)*(3*r₀)^p.val)
            (z.2+N^(2-p.val)*(3*r₀)^p.val)))),
        PParabolic.Regularity.LocalEnergy.Hot.spatialBall z.1 (3*r₀) ×ˢ
          Ioo (z.2-N^(2-p.val)*(3*r₀)^p.val)
            (z.2+N^(2-p.val)*(3*r₀)^p.val)
  have hQopen : IsOpen Q := by
    dsimp [Q]
    exact (PParabolic.Regularity.Internal.LocalEnergy.Hot.isOpen_spatialBall _ _).prod isOpen_Ioo
  have hDopen : IsOpen D := by
    dsimp [D]
    apply hQopen.inter
    apply isOpen_iUnion; intro z
    apply isOpen_iUnion; intro hz
    apply isOpen_iUnion; intro r
    apply isOpen_iUnion; intro hrϱ
    apply isOpen_iUnion; intro hqual
    exact (PParabolic.Regularity.Internal.LocalEnergy.Hot.isOpen_spatialBall _ _).prod isOpen_Ioo
  have hDQ : D ⊆ Q := by
    intro z hz
    exact hz.1
  have hQbounded : Bornology.IsBounded Q := by
    dsimp [Q]
    rw [PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq]
    exact (PParabolic.Analysis.isBounded_euclideanBall (n := n) 2).prod
      (Metric.isBounded_Ioo t0 (t0+T0))
  have hDfinite : volume D < ⊤ :=
    (hQbounded.subset hDQ).measure_lt_top
  let ι : Type := {w : (PParabolic.Space n × ℝ) × ℝ //
    w.1 ∈ Q ∧ 0 < w.2 ∧ w.2 < ϱ ∧
      ENNReal.ofReal δ * volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall w.1.1 w.2 ×ˢ
        Ioo (w.1.2-N^(2-p.val)*w.2^p.val)
          (w.1.2+N^(2-p.val)*w.2^p.val)) <
      volume (E ∩ (PParabolic.Regularity.LocalEnergy.Hot.spatialBall w.1.1 (3*w.2) ×ˢ
        Ioo (w.1.2-N^(2-p.val)*(3*w.2)^p.val)
          (w.1.2+N^(2-p.val)*(3*w.2)^p.val)))}
  let B : ι → Set (PParabolic.Space n × ℝ) := fun i =>
    PParabolic.Regularity.LocalEnergy.Hot.spatialBall i.val.1.1 (3*i.val.2) ×ˢ
      Ioo (i.val.1.2-N^(2-p.val)*(3*i.val.2)^p.val)
        (i.val.1.2+N^(2-p.val)*(3*i.val.2)^p.val)
  let x : ι → PParabolic.Space n := fun i => i.val.1.1
  let r : ι → ℝ := fun i => 3*i.val.2
  let s : ι → ℝ := fun i => i.val.1.2
  have hB (i : ι) : B i = PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x i) (r i) ×ˢ
      Ioo (s i-N^(2-p.val)*(r i)^p.val)
        (s i+N^(2-p.val)*(r i)^p.val) := by
    rfl
  have hcover : D ⊆ ⋃ i, B i := by
    intro z hz
    change z ∈ Q ∧ z ∈ _ at hz
    rcases hz with ⟨_, hzStop⟩
    rcases mem_iUnion.mp hzStop with ⟨w, hzStop⟩
    rcases mem_iUnion.mp hzStop with ⟨hwQ, hzStop⟩
    rcases mem_iUnion.mp hzStop with ⟨r₀, hzStop⟩
    rcases mem_iUnion.mp hzStop with ⟨hr₀, hzStop⟩
    rcases mem_iUnion.mp hzStop with ⟨hqual, hzb⟩
    have hr₀ϱ : r₀ < ϱ := hr₀.2
    have hr₀pos : 0 < r₀ := hr₀.1
    let i : ι := ⟨(w,r₀),hwQ,hr₀pos,hr₀ϱ,hqual⟩
    exact mem_iUnion.mpr ⟨i, by simpa [B,i] using hzb⟩
  have hcenter : ∀ i, x i ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2 := by
    intro i
    exact i.property.1.1
  have hradius : ∀ i, 0 < r i ∧ r i ≤ 3*ϱ := by
    intro i
    rcases i.property.2 with ⟨hi0,hiϱ,_⟩
    dsimp [r]
    constructor <;> linarith
  have hspace : ∀ i, PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x i) (6*r i) ⊆ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 8 := by
    intro i
    rcases i.property.2 with ⟨hi0,hiϱ,_⟩
    have hfactor : (6:ℝ)*(3*i.val.2)=18*i.val.2 := by ring
    simpa only [x,r,hfactor] using
      hspaceRaw (x i) (hcenter i) (i.val.2) ⟨hi0,hiϱ⟩
  have hscale (i : ι) :
      volume (B i) = ENNReal.ofReal ((3:ℝ)^((n:ℝ)+p.val)) *
        volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x i) i.val.2 ×ˢ
          Ioo (s i-N^(2-p.val)*i.val.2^p.val)
            (s i+N^(2-p.val)*i.val.2^p.val)) := by
    dsimp [B,x,s]
    exact hot_delayed_box_volume_scale_source p.val N i.val.1.1 i.val.1.2
      3 i.val.2 (by norm_num) i.property.2.1
  have hdensity : ∀ i, ENNReal.ofReal
      ((3:ℝ)^(-((n:ℝ)+p.val))*δ) * volume (B i) <
        volume (B i ∩ Q ∩ {z | N < u z}) := by
    intro i
    rcases i.property.2 with ⟨_,_,hqual⟩
    have hpower : (3:ℝ)^(-((n:ℝ)+p.val)) *
        (3:ℝ)^((n:ℝ)+p.val) = 1 := by
      rw [← Real.rpow_add (by norm_num : (0:ℝ) < 3)]
      norm_num
    have hreal : ((3:ℝ)^(-((n:ℝ)+p.val))*δ) *
        (3:ℝ)^((n:ℝ)+p.val) = δ := by
      calc
        _ = δ * ((3:ℝ)^(-((n:ℝ)+p.val)) *
            (3:ℝ)^((n:ℝ)+p.val)) := by ring
        _ = δ := by rw [hpower, mul_one]
    have hmass : ENNReal.ofReal
        ((3:ℝ)^(-((n:ℝ)+p.val))*δ) * volume (B i) =
        ENNReal.ofReal δ *
          volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x i) i.val.2 ×ˢ
            Ioo (s i-N^(2-p.val)*i.val.2^p.val)
              (s i+N^(2-p.val)*i.val.2^p.val)) := by
      rw [hscale, ← mul_assoc,
        ← ENNReal.ofReal_mul (mul_nonneg
          (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 3) _) hδ.le), hreal]
    have hq : volume (E ∩ B i) = volume (B i ∩ Q ∩ {z | N < u z}) := by
      apply congrArg volume
      ext z
      simp [E, Q, B, and_assoc, and_left_comm, and_comm]
    have hineq : ENNReal.ofReal
        ((3:ℝ)^(-((n:ℝ)+p.val))*δ) * volume (B i) < volume (E ∩ B i) := by
      rw [hmass]
      exact hqual
    rw [← hq]
    exact hineq
  have hfinite := hot_delayed_finite_box_cover_source p Q D hQopen hDopen
    hDfinite hDQ N (3*ϱ) ((3:ℝ)^(-((n:ℝ)+p.val))*δ) 6 u B x r s
    hB hcover hcenter hradius hspace hdensity
  dsimp only
  intro ε hε
  obtain ⟨J,x',r',s',hx',hr',hsp',hden',hrem⟩ := hfinite ε hε
  exact ⟨J,x',r',s',hx',hr',hsp',hden',by simpa [D,Q] using hrem⟩

/-- Assuming a weak supersolution `hweak`, local energy paths `hpaths`, slice
continuity `hlocalL2`, boundedness `hbounded`, and the initial plateau
`hplateau`, the clock condition `hclock` gives persistence below both branch
levels from the radius-4 ball to the terminal radius-2 ball time slab. The
endpoint is handled by interior time cutoffs. -/
private theorem hot_terminal_persistence_sync_stage_source {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ κ0 : ℝ, 0 < κ0 ∧
      ∀ (Th s ϑ : ℝ), 0 < Th → 0 < ϑ → 0 < s → s < Th →
        2*Th ≤ s+κ0*ϑ^(2-p.val)*(4:ℝ)^p.val →
        ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
          PParabolic.IsWeakSupersolutionWith p
            (PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo 0 (2*Th)) u G →
          (∀ S : ℝ, s < S → S < 2*Th →
            PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p
              (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp)
              (PParabolic.euclideanBall (n := n) 4) s S u G) →
          (∀ S : ℝ, s < S → S < 2*Th →
            ∀ E : Set (PParabolic.Space n), IsOpen E → IsCompact (closure E) →
              closure E ⊆ PParabolic.euclideanBall (n := n) 4 →
              ∀ t ∈ Ico s S,
                MemLp (fun x => u (x,t)) 2 (volume.restrict E) ∧
                Tendsto (fun tau => eLpNorm (fun x => u (x,tau)-u (x,t)) 2
                  (volume.restrict E)) (𝓝[Ico s S] t) (𝓝 0)) →
          (∃ M : ℝ, ∀ᵐ z ∂volume.restrict
            (PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo 0 (2*Th)),
              0 ≤ u z ∧ u z ≤ M) →
          (∀ᵐ x ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 4),
            2*ϑ ≤ u (x,s)) →
          ∀ᵐ z ∂volume.restrict
            (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2 ×ˢ Ioo Th (2*Th)),
              ϑ ≤ u z := by
  obtain ⟨κ0,hκ0,hpersist⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_cold_plateau_persistence_constant
      n hn p hp
  refine ⟨κ0,hκ0,?_⟩
  intro Th s ϑ hTh hϑ hs0 hsTh hclock u G hweak hpaths hlocalL2
    hbounded hplateau
  have hplateauE : ∀ᵐ x ∂volume.restrict
      (PParabolic.euclideanBall (n := n) 4), 2*ϑ ≤ u (x,s) := by
    simpa only [PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq, PParabolic.euclideanBall] using hplateau
  have hinit : ∀ r : ℝ, 0 < r → r < 4 →
      ∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall (n := n) r),
        ϑ ≤ u (x,s) := by
    intro r hr hr4
    have hsub : PParabolic.euclideanBall (n := n) r ⊆ PParabolic.euclideanBall (n := n) 4 := by
      intro x hx
      change PParabolic.spatialLength x < 4
      change PParabolic.spatialLength x < r at hx
      exact hx.trans hr4
    have hsmall := hplateauE.filter_mono
      (ae_mono (Measure.restrict_mono hsub le_rfl))
    filter_upwards [hsmall] with x hx
    linarith
  let cutoff : ℕ → ℝ := fun m => 2*Th-Th/((m:ℝ)+2)
  have hcutoffLower (m : ℕ) : Th < cutoff m := by
    have hden : 2 ≤ (m:ℝ)+2 := by norm_num
    have hfrac : Th/((m:ℝ)+2) ≤ Th/2 := by
      apply (div_le_iff₀ (by positivity : (0:ℝ)<(m:ℝ)+2)).2
      nlinarith [hden,hTh]
    dsimp [cutoff]
    linarith
  have hcutoffUpper (m : ℕ) : cutoff m < 2*Th := by
    have hden : 0 < (m:ℝ)+2 := by positivity
    have hfrac : 0 < Th/((m:ℝ)+2) := div_pos hTh hden
    dsimp [cutoff]
    linarith
  let box (S : ℝ) : Set (PParabolic.Space n × ℝ) :=
    PParabolic.euclideanBall (n := n) 2 ×ˢ Ioo Th S
  have hgood : ∀ m : ℕ, ∀ᵐ z ∂volume.restrict (box (cutoff m)),
      ϑ ≤ u z := by
    intro m
    have hSstart : s < cutoff m := hsTh.trans (hcutoffLower m)
    have hSupper : cutoff m < 2*Th := hcutoffUpper m
    have hweakS : PParabolic.IsWeakSupersolutionWith p
        (PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo s (cutoff m)) u G := by
      apply PParabolic.IsWeakSupersolutionWith.restrict_open hweak
        (prod_mono subset_rfl ?_) ((PParabolic.Analysis.isOpen_euclideanBall (n := n) 4).prod isOpen_Ioo)
      intro t ht
      exact ⟨hs0.trans ht.1,ht.2.trans hSupper⟩
    obtain ⟨M,hM⟩ := hbounded
    have hdom : PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo s (cutoff m) ⊆
        PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo 0 (2*Th) := by
      intro z hz
      exact ⟨hz.1,hs0.trans hz.2.1,hz.2.2.trans hSupper⟩
    have hboundS : ∀ᵐ z ∂volume.restrict
        (PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo s (cutoff m)),
        0 ≤ u z ∧ u z ≤ M :=
      hM.filter_mono (ae_mono (Measure.restrict_mono hdom le_rfl))
    have hpersistS := hpersist 4 s (cutoff m) ϑ
      (by norm_num) hϑ hSstart u G hweakS
      (hpaths (cutoff m) hSstart hSupper)
      (hlocalL2 (cutoff m) hSstart hSupper) ⟨M,hboundS⟩ hinit
    dsimp only at hpersistS
    rcases hpersistS with ⟨hproduct,_,_⟩
    have hclockS : cutoff m ≤ s+κ0*ϑ^(2-p.val)*(4:ℝ)^p.val := by
      calc
        cutoff m ≤ 2*Th := (hSupper).le
        _ ≤ s+κ0*ϑ^(2-p.val)*(4:ℝ)^p.val := hclock
    have hstop : cutoff m ≤ min (cutoff m)
        (s+κ0*ϑ^(2-p.val)*(4:ℝ)^p.val) :=
      le_min le_rfl hclockS
    have htimeSub : Ioo Th (cutoff m) ⊆ Ioo s
        (min (cutoff m) (s+κ0*ϑ^(2-p.val)*(4:ℝ)^p.val)) := by
      intro t ht
      exact ⟨hsTh.trans ht.1,ht.2.trans_le hstop⟩
    have hproduct2 : ∀ᵐ z ∂volume.restrict
        (PParabolic.euclideanBall (n := n) 2 ×ˢ
          Ioo s (min (cutoff m) (s+κ0*ϑ^(2-p.val)*(4:ℝ)^p.val))),
        ϑ ≤ u z := by
      simpa only [show (4:ℝ)/2=2 by norm_num] using hproduct
    have htarget : box (cutoff m) ⊆
        PParabolic.euclideanBall (n := n) 2 ×ˢ
          Ioo s (min (cutoff m) (s+κ0*ϑ^(2-p.val)*(4:ℝ)^p.val)) := by
      intro z hz
      exact ⟨hz.1,htimeSub hz.2⟩
    have hgoodE := hproduct2.filter_mono
      (ae_mono (Measure.restrict_mono htarget le_rfl))
    simpa only [box] using hgoodE
  have hcover : PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2 ×ˢ Ioo Th (2*Th) =
      ⋃ m : ℕ, box (cutoff m) := by
    ext z
    rcases z with ⟨x,t⟩
    simp only [Set.mem_prod, Set.mem_iUnion, box, PParabolic.euclideanBall, PParabolic.Regularity.LocalEnergy.Hot.spatialBall,
      Set.mem_ofPred_eq, sub_zero]
    constructor
    · rintro ⟨hx,htTh,htEnd⟩
      let d := 2*Th-t
      have hd : 0 < d := by dsimp [d]; linarith
      obtain ⟨m,hm⟩ := exists_nat_gt (Th/d)
      have hmcast : Th/d < (m:ℝ) := by exact_mod_cast hm
      have hmul' : Th < (m:ℝ)*d := (div_lt_iff₀ hd).mp hmcast
      have hmul : Th < d*(m:ℝ) := by nlinarith [hmul']
      have hden : 0 < (m:ℝ)+2 := by positivity
      have hgap : Th/((m:ℝ)+2) < d := by
        apply (div_lt_iff₀ hden).2
        dsimp [d]
        nlinarith
      refine ⟨m,hx,htTh,?_⟩
      dsimp [cutoff]
      dsimp [d] at hgap
      linarith
    · rintro ⟨m,hx,htTh,ht⟩
      refine ⟨?_,htTh,?_⟩
      · exact hx
      · have := hcutoffUpper m
        dsimp [cutoff] at ht
        linarith
  have hgoodUnion : ∀ᵐ z ∂volume.restrict
      (⋃ m : ℕ, box (cutoff m)), ϑ ≤ u z :=
    (MeasureTheory.ae_restrict_iUnion_iff
      (fun m : ℕ => box (cutoff m)) (fun z => ϑ ≤ u z)).2 hgood
  rw [hcover]
  exact hgoodUnion

/-- A non-strict space-time average still has a good slice with at least
that density. -/
private theorem positive_measure_good_nonstrict_density
    {I Q : Set ℝ} (hI : MeasurableSet I) (hIfin : volume I ≠ ∞)
    (hIpos : 0 < volume I) (m : ℝ → ℝ) (α : ℝ) (hα : 0 < α)
    (good : ℝ → Prop) (hm : IntegrableOn m I)
    (hzero : ∀ t ∉ Q, m t = 0)
    (hgood : ∀ᵐ t ∂volume.restrict I, t ∈ Q → good t)
    (haverage : α*(volume I).toReal ≤ ∫ t in I, m t) :
    ∃ t ∈ I ∩ Q, good t ∧ α ≤ m t := by
  let S : Set ℝ := {t ∈ I ∩ Q | good t ∧ α ≤ m t}
  by_contra hno
  have hSempty : S = ∅ := by
    ext t
    simp only [S,mem_empty_iff_false,mem_ofPred_eq,mem_inter_iff]
    constructor
    · rintro ⟨⟨htI,htQ⟩,hgoodt,hbound⟩
      exact hno ⟨t,⟨htI,htQ⟩,hgoodt,hbound⟩
    · simp
  have hnot : ∀ᵐ t ∂volume, t ∉ S := by
    rw [hSempty]
    exact ae_of_all _ (fun _ => by simp)
  have hstrict : ∀ᵐ t ∂volume.restrict I, m t < α := by
    filter_upwards [ae_restrict_mem hI,hgood,ae_restrict_of_ae hnot] with t htI hgoodQ hnotS
    by_cases htQ : t ∈ Q
    · have hnotBound : ¬(good t ∧ α ≤ m t) := by
        intro h
        exact hnotS ⟨⟨htI,htQ⟩,h⟩
      exact lt_of_not_ge (fun hbound => hnotBound ⟨hgoodQ htQ,hbound⟩)
    · rw [hzero t htQ]
      exact hα
  let g : ℝ → ℝ := fun t => α-m t
  have hgnonneg : 0 ≤ᵐ[volume.restrict I] g := by
    filter_upwards [hstrict] with t ht
    exact le_of_lt (by simpa [g] using sub_pos.mpr ht)
  have hm' : Integrable m (volume.restrict I) := hm
  have hconst : Integrable (fun _ : ℝ => α) (volume.restrict I) :=
    integrableOn_const hIfin (by simp)
  have hgint : Integrable g (volume.restrict I) := by
    dsimp [g]
    exact hconst.sub hm'
  have hsupportAE : ∀ᵐ t ∂volume.restrict I, t ∈ Function.support g := by
    filter_upwards [hstrict] with t ht
    change g t ≠ 0
    exact ne_of_gt (by dsimp [g]; linarith)
  have hgsupport : 0 < (volume.restrict I) (Function.support g) := by
    have hsubset : (Set.univ : Set ℝ) ≤ᵐ[volume.restrict I] Function.support g := by
      filter_upwards [hsupportAE] with t ht
      intro _
      exact ht
    have hmono : (volume.restrict I) Set.univ ≤
        (volume.restrict I) (Function.support g) := measure_mono_ae hsubset
    exact lt_of_lt_of_le (by simpa only [Measure.restrict_apply_univ] using hIpos) hmono
  have hgpos := (integral_pos_iff_support_of_nonneg_ae hgnonneg hgint).mpr hgsupport
  have hgeq : (∫ t in I, g t) =
      α*(volume I).toReal - ∫ t in I, m t := by
    calc
      (∫ t in I, g t) = (∫ t in I, (fun _ : ℝ => α) t) - ∫ t in I, m t := by
        dsimp [g]
        exact integral_sub (integrableOn_const hIfin (by simp)) hm
      _ = α*(volume I).toReal - ∫ t in I, m t := by
        rw [setIntegral_const,smul_eq_mul,mul_comm]
        rfl
  rw [hgeq] at hgpos
  have hnonpos : α*(volume I).toReal - ∫ t in I, m t ≤ 0 := by linarith [haverage]
  exact (not_lt_of_ge hnonpos) hgpos

/-- A space-time charge on a stopping box yields a good Lebesgue-time slice
with at least the same spatial density, even when the ball is only known to lie
inside the radius-4 ball. -/
private theorem hot_seed_slice_from_stopping_box_source {n : ℕ}
    (p : PParabolic.Exponent) (hp : 2 < p.val)
    (N δ t0 T0 F : ℝ) (hN : 0 < N) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hT : 0 < T0) (hF : 0 ≤ F)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (hroom : PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 8 ×ˢ Ioo t0 (t0+T0+F) ⊆ U)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.IsWeakSupersolutionWith p U u G)
    (y : PParabolic.Space n) (r s : ℝ) (hy : y ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 3)
    (hr : 0 < r) (hr1 : r ≤ 1/16)
    (hcharge : ENNReal.ofReal δ * volume
        (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y r ×ˢ Ioo (s-N^(2-p.val)*r^p.val)
          (s+N^(2-p.val)*r^p.val)) ≤
      volume ((PParabolic.Regularity.LocalEnergy.Hot.spatialBall y r ×ˢ Ioo (s-N^(2-p.val)*r^p.val)
          (s+N^(2-p.val)*r^p.val)) ∩
        (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 2 ×ˢ Ioo t0 (t0+T0)) ∩ {z | N < u z})) :
    ∃ τ ∈ Ioo (s-N^(2-p.val)*r^p.val) (s+N^(2-p.val)*r^p.val) ∩
        Ioo t0 (t0+T0),
      PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u τ ∧
      ENNReal.ofReal δ * volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y r) ≤
        volume {x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall y r | N < u (x,τ)} := by
  have _ := hp
  have _ := hN
  have _ := hδ1
  have _ := hT
  have _ := hU
  let B := PParabolic.Regularity.LocalEnergy.Hot.spatialBall y r
  let Q := Ioo t0 (t0+T0)
  let I := Ioo (s-N^(2-p.val)*r^p.val) (s+N^(2-p.val)*r^p.val)
  let B0 := PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2
  let S : Set (PParabolic.Space n × ℝ) := (B ×ˢ Q) ∩ (B0 ×ˢ Q) ∩ {z | N < u z}
  let m : ℝ → ℝ := fun t => if t ∈ Q then
    (volume {x ∈ B ∩ B0 | N < u (x,t)}).toReal else 0
  have hBopen : IsOpen B := PParabolic.Regularity.Internal.LocalEnergy.Hot.isOpen_spatialBall _ _
  have hB4 : B ⊆ PParabolic.euclideanBall (n := n) 4 := by
    intro x hx
    have htri : PParabolic.spatialLength x ≤ PParabolic.spatialLength (x-y)+PParabolic.spatialLength y := by
      have hh := norm_add_le ((PParabolic.HilbertVec.ofVecL n) (x-y)) ((PParabolic.HilbertVec.ofVecL n) y)
      rw [← map_add, sub_add_cancel] at hh
      simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply] using hh
    have hy' : PParabolic.spatialLength y < 3 := by
      simpa only [PParabolic.Regularity.LocalEnergy.Hot.spatialBall, sub_zero, mem_ofPred_eq] using hy
    change PParabolic.spatialLength (x-y) < r at hx
    change PParabolic.spatialLength x < 4
    have hr' : r ≤ 1 := hr1.trans (by norm_num)
    linarith
  have hBfinite : volume B ≠ ∞ :=
    (lt_of_le_of_lt (measure_mono hB4)
      (PParabolic.Analysis.isBounded_euclideanBall (n := n) 4).measure_lt_top).ne
  have hQopen : IsOpen Q := isOpen_Ioo
  have hQext : Q ⊆ Ioo t0 (t0+T0+F) := by
    intro t ht
    exact ⟨ht.1, by linarith [ht.2,hF]⟩
  have hSU : S ⊆ U := by
    rintro ⟨x,t⟩ hz
    change ((x,t) ∈ B ×ˢ Q ∧ (x,t) ∈ B0 ×ˢ Q) ∧ N < u (x,t) at hz
    simp only [Set.mem_prod] at hz
    rcases hz with ⟨⟨⟨hxB,htQ⟩, _⟩, _⟩
    have hx4 : x ∈ PParabolic.euclideanBall (n := n) 4 := hB4 hxB
    have hx4sp : x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 4 := by
      simpa only [PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq] using hx4
    exact hroom ⟨PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_mono (0 : PParabolic.Space n) (by norm_num : (4:ℝ) ≤ 8) hx4sp,
      hQext htQ⟩
  have hlevel : NullMeasurableSet {z | N < u z} (volume.restrict U) :=
    nullMeasurableSet_lt aemeasurable_const hu.1.1.aemeasurable
  have hB0open : IsOpen B0 := PParabolic.Regularity.Internal.LocalEnergy.Hot.isOpen_spatialBall (0 : PParabolic.Space n) 2
  have hgeom : MeasurableSet ((B ×ˢ Q) ∩ (B0 ×ˢ Q)) := by
    exact (hBopen.measurableSet.prod hQopen.measurableSet).inter
      ((hB0open.measurableSet).prod hQopen.measurableSet)
  have hS : NullMeasurableSet S volume := by
    apply (nullMeasurableSet_restrict_of_subset hSU).mp
    exact hgeom.nullMeasurableSet.inter hlevel
  have hSprod : NullMeasurableSet S
      ((volume : Measure (PParabolic.Space n)).prod (volume : Measure ℝ)) := by
    simpa only [← Measure.volume_eq_prod] using hS
  have hmEq : m = fun t => (volume {x | (x,t) ∈ S}).toReal := by
    funext t
    by_cases ht : t ∈ Q
    · simp only [m,S,Q,B,B0,mem_inter_iff,mem_prod,mem_ofPred_eq,ht,and_true,if_true]
    · simp only [m,S,Q,B,B0,mem_inter_iff,mem_prod,mem_ofPred_eq,ht,and_false,
        false_and,ofPred_false,measure_empty,ENNReal.toReal_zero,if_false]
  have hIfin : volume I ≠ ∞ := (Metric.isBounded_Ioo _ _).measure_lt_top.ne
  have hprodBI : volume (B ×ˢ I) = volume B * volume I := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
  have hSsub : S ⊆ B ×ˢ univ := by
    rintro ⟨x,t⟩ hz
    change ((x,t) ∈ B ×ˢ Q ∧ (x,t) ∈ B0 ×ˢ Q) ∧ N < u (x,t) at hz
    simp only [Set.mem_prod] at hz
    rcases hz with ⟨⟨⟨hxB,_⟩,_⟩,_⟩
    exact ⟨hxB,mem_univ _⟩
  obtain ⟨hmsm,hmInt,hmMass⟩ := PParabolic.Regularity.Internal.LocalEnergy.Hot.finite_slice_mass_real_fubini volume S hSprod
    B hBfinite hSsub I measurableSet_Ioo hIfin
  rw [← hmEq] at hmsm hmInt hmMass
  have hMassfin : volume (S ∩ (univ ×ˢ I)) ≠ ∞ := by
    apply ne_top_of_le_ne_top _ (measure_mono (show S ∩ (univ ×ˢ I) ⊆ B ×ˢ I from by
      rintro ⟨x,t⟩ hz
      change (((x,t) ∈ B ×ˢ Q ∧ (x,t) ∈ B0 ×ˢ Q) ∧ N < u (x,t)) ∧
        (x,t) ∈ univ ×ˢ I at hz
      simp only [Set.mem_prod, Set.mem_univ] at hz
      rcases hz with ⟨⟨⟨⟨hxB,_⟩,_⟩,_⟩,⟨_,htI⟩⟩
      exact ⟨hxB,htI⟩))
    rw [hprodBI]
    exact ENNReal.mul_ne_top hBfinite hIfin
  have hMassEq : S ∩ (univ ×ˢ I) =
      (B ×ˢ I) ∩ (B0 ×ˢ Q) ∩ {z | N < u z} := by
    ext z
    rcases z with ⟨x,t⟩
    simp only [S,B,Q,I,mem_inter_iff,mem_prod,mem_univ,true_and]
    tauto
  have hden : ENNReal.ofReal δ * volume (B ×ˢ I) ≤
      volume (S ∩ (univ ×ˢ I)) := by
    rw [hMassEq]
    simpa only [B,I,Q] using hcharge
  have havg : δ * (volume B).toReal * (volume I).toReal ≤ ∫ t in I, m t := by
    rw [hmMass,← Measure.volume_eq_prod]
    have hd := (ENNReal.toReal_le_toReal
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (by rw [hprodBI]; exact ENNReal.mul_ne_top hBfinite hIfin)) hMassfin).mpr hden
    simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal hδ.le,hprodBI,mul_assoc] using hd
  have hLeb := PParabolic.Regularity.Internal.LocalEnergy.Hot.raw_ae_isLebesgueTime p hu.1 hroom
  have hLebQ : ∀ᵐ t ∂volume.restrict Q, PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u t :=
    ae_restrict_of_ae_restrict_of_subset hQext hLeb
  have hgood : ∀ᵐ t ∂volume.restrict I, t ∈ Q → PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u t :=
    ae_restrict_of_ae (ae_imp_of_ae_restrict hLebQ)
  have hIpos : 0 < volume I := by
    rw [Real.volume_Ioo]
    apply ENNReal.ofReal_pos.mpr
    have hNp : 0 < N^(2-p.val) := Real.rpow_pos_of_pos hN _
    have hrp : 0 < r^p.val := Real.rpow_pos_of_pos hr _
    nlinarith
  have hBpos : 0 < volume B := by
    have hyB : y ∈ B := by
      change PParabolic.spatialLength (y-y) < r
      simpa [PParabolic.spatialLength] using hr
    have hyInterior : y ∈ interior B := by
      rw [interior_eq_iff_isOpen.mpr hBopen]
      exact hyB
    exact Measure.measure_pos_of_nonempty_interior volume ⟨y,hyInterior⟩
  have hαpos : 0 < δ*(volume B).toReal :=
    mul_pos hδ (ENNReal.toReal_pos hBpos.ne' hBfinite)
  obtain ⟨τ,hτ,hτgood,hτdensity⟩ :=
    positive_measure_good_nonstrict_density measurableSet_Ioo hIfin hIpos m
      (δ*(volume B).toReal) hαpos (PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u) hmInt
      (fun t ht => if_neg ht) hgood havg
  have hsliceFin : volume {x ∈ B ∩ B0 | N < u (x,τ)} ≠ ∞ := by
    apply ne_top_of_le_ne_top hBfinite
    exact measure_mono (fun _ hx => hx.1.1)
  have hsliceLe : ENNReal.ofReal δ * volume B ≤
      volume {x ∈ B ∩ B0 | N < u (x,τ)} := by
    apply (ENNReal.toReal_le_toReal
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBfinite) hsliceFin).mp
    simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal hδ.le,m,if_pos hτ.2] using hτdensity
  have hsubset : {x ∈ B ∩ B0 | N < u (x,τ)} ⊆ {x ∈ B | N < u (x,τ)} := by
    rintro x ⟨⟨hx,_⟩,hxlevel⟩
    exact ⟨hx,hxlevel⟩
  exact ⟨τ,hτ,hτgood,
    hsliceLe.trans (measure_mono hsubset)⟩

/-- A finite cover with remainder smaller than the covered domain has at
least one box. -/
private theorem hot_finite_cover_nonempty_index_source {α : Type*}
    [MeasureSpace α] (D : Set α) (ε : ℝ)
    (hεsmall : ENNReal.ofReal ε < volume D)
    (J : ℕ) (B : Fin J → Set α)
    (hrem : volume (D \ ⋃ j, B j) < ENNReal.ofReal ε) :
    0 < J := by
  by_contra hJ
  have hJ0 : J = 0 := Nat.eq_zero_of_not_pos hJ
  subst J
  have hcoverEmpty : (⋃ j : Fin 0, B j) = ∅ := by
    ext z
    simp
  have hrem' : volume D < ENNReal.ofReal ε := by
    simpa [hcoverEmpty] using hrem
  exact (lt_asymm hεsmall hrem').elim

/-- Select a global-branch seed from one of the positive-density boxes in a
finite stopping cover, then use Fubini to obtain a good time slice. -/
private theorem hot_global_seed_extraction_from_cover_source {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (N β δ t0 T0 : ℝ) (hN : 0 < N) (hβ : 0 < β) (hβδ : β ≤ δ)
    (hδ : 0 < δ) (hδ1 : δ < 1) (hT : 0 < T0)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (hroom : PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 8 ×ˢ Ioo t0 (t0+T0) ⊆ U)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.IsWeakSupersolutionWith p U u G)
    (J : ℕ) (hJ : 0 < J) (x : Fin J → PParabolic.Space n) (r s : Fin J → ℝ)
    (hcenter : ∀ j, x j ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2)
    (hrad : ∀ j, 0 < r j ∧ r j ≤ 1/16)
    (a θ : ℝ) (hθ : 0 < θ)
    (hheight : ∀ j, a^θ ≤ N*(r j)^θ)
    (hcharge : ∀ j, ENNReal.ofReal δ * volume
        (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (r j) ×ˢ
          Ioo (s j-N^(2-p.val)*(r j)^p.val)
            (s j+N^(2-p.val)*(r j)^p.val)) <
      volume ((PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (r j) ×ˢ
          Ioo (s j-N^(2-p.val)*(r j)^p.val)
            (s j+N^(2-p.val)*(r j)^p.val)) ∩
        (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 2 ×ˢ Ioo t0 (t0+T0)) ∩ {z | N < u z})) :
    ∃ j : Fin J, ∃ τ ∈
        Ioo (s j-N^(2-p.val)*(r j)^p.val)
          (s j+N^(2-p.val)*(r j)^p.val) ∩ Ioo t0 (t0+T0),
      PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u τ ∧ a^θ ≤ N*(r j)^θ ∧
      ENNReal.ofReal β*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (r j)) ≤
        volume {z ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (r j) | N < u (z,τ)} := by
  have _ := hn
  have _ := hβ
  have _ := hθ
  let j : Fin J := ⟨0,hJ⟩
  have hy : x j ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 3 :=
    PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_mono (0 : PParabolic.Space n) (by norm_num : (2:ℝ) ≤ 3) (hcenter j)
  obtain ⟨τ,hτ,hLeb,hseedδ⟩ := hot_seed_slice_from_stopping_box_source
    p hp N δ t0 T0 0 hN hδ hδ1 hT (by norm_num) U hU
      (by simpa only [add_zero] using hroom) u G hu
    (x j) (r j) (s j) hy (hrad j).1 (hrad j).2 (hcharge j).le
  have hseedβ : ENNReal.ofReal β*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (r j)) ≤
      volume {z ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (r j) | N < u (z,τ)} := by
    calc
      ENNReal.ofReal β*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (r j)) ≤
          ENNReal.ofReal δ*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (r j)) :=
        mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hβδ) (by positivity)
      _ ≤ volume {z ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (r j) | N < u (z,τ)} := hseedδ
  exact ⟨j,τ,hτ,hLeb,hheight j,hseedβ⟩

/-- Extract the concentrated branch's ball and time-slice seed from its
stopping-cylinder charge. The effective-height bound is retained verbatim. -/
private theorem hot_concentrated_seed_extraction_source {n : ℕ}
    (p : PParabolic.Exponent) (hp : 2 < p.val)
    (N δ t0 T0 : ℝ) (hN : 0 < N) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hT : 0 < T0)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (hroom : PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 8 ×ˢ Ioo t0 (t0+T0) ⊆ U)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.IsWeakSupersolutionWith p U u G)
    (y : PParabolic.Space n) (r s a θ : ℝ) (hy : y ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 3)
    (hr : 0 < r) (hr1 : r ≤ 1/16) (hθ : 0 < θ)
    (hheight : a^θ ≤ N*r^θ)
    (hcharge : ENNReal.ofReal δ * volume
        (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y r ×ˢ Ioo (s-N^(2-p.val)*r^p.val)
          (s+N^(2-p.val)*r^p.val)) ≤
      volume ((PParabolic.Regularity.LocalEnergy.Hot.spatialBall y r ×ˢ Ioo (s-N^(2-p.val)*r^p.val)
          (s+N^(2-p.val)*r^p.val)) ∩
        (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 2 ×ˢ Ioo t0 (t0+T0)) ∩ {z | N < u z})) :
    ∃ τ ∈ Ioo (s-N^(2-p.val)*r^p.val)
        (s+N^(2-p.val)*r^p.val) ∩ Ioo t0 (t0+T0),
      PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u τ ∧ (a^θ ≤ N*r^θ) ∧
      ENNReal.ofReal δ*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y r) ≤
        volume {x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall y r | N < u (x,τ)} := by
  have _ := hθ
  obtain ⟨τ,hτ,hLeb,hseed⟩ := hot_seed_slice_from_stopping_box_source
    p hp N δ t0 T0 0 hN hδ hδ1 hT (by norm_num) U hU
      (by simpa only [add_zero] using hroom) u G hu
    y r s hy hr hr1 hcharge
  exact ⟨τ,hτ,hLeb,hheight,hseed⟩

/-- Assuming the bounded energy trace `htrace` and initial density bound
`hseed`, the global-density branch yields a positive lower bound at a later
Lebesgue time. -/
private theorem hot_global_density_seed_propagation_branch_source (n : ℕ)
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (β : ℝ) (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ θ cδ Aδ : ℝ,
      0 < θ ∧ 0 < cδ ∧ 0 < Aδ ∧
      ∀ (y : PParabolic.Space n) (r N a s : ℝ), y ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 3 →
        0 < r → r ≤ 1/16 → 0 < N → 0 < a → a^θ ≤ N*r^θ →
        ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
        PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p s (s+Aδ*(a^θ)^(2-p.val)) u G →
        ENNReal.ofReal β*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y r) ≤
          volume {x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall y r | N < u (x,s)} →
        ∃ τ : ℝ, PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u τ ∧ s < τ ∧
          τ < s+Aδ*(a^θ)^(2-p.val) ∧
          ∀ᵐ x ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 4),
            cδ*N*r^θ ≤ u (x,τ) ∧ cδ*a^θ ≤ u (x,τ) := by
  obtain ⟨θ,cδ,Aδ,hθ,hcδ,hAδ,happly⟩ :=
    hot_propagation_slice_stage_source n hn p hp β ⟨hβ,hβ1⟩
  refine ⟨θ,cδ,Aδ,hθ,hcδ,hAδ,?_⟩
  intro y r N a s hy hr hr16 hN ha hheight u G htrace hseed
  exact happly y r N (a^θ) s hy hr hr16 hN (Real.rpow_pos_of_pos ha _) hheight
    u G htrace hseed

/-- Assuming a bounded energy trace and initial density `c0*δ`, the concentrated
branch gives a later-time lower bound at the effective height `a^θ`. -/
private theorem hot_concentrated_seed_propagation_branch_source (n : ℕ)
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (c0 δ : ℝ) (hδeff : 0 < c0*δ) (hδeff1 : c0*δ < 1) :
    ∃ θ cδ Aδ : ℝ,
      0 < θ ∧ 0 < cδ ∧ 0 < Aδ ∧
      ∀ (y : PParabolic.Space n) (r N a s : ℝ), y ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 3 →
        0 < r → r ≤ 1/16 → 0 < N → 0 < a → a^θ ≤ N*r^θ →
        ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
        PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p s (s+Aδ*(a^θ)^(2-p.val)) u G →
        ENNReal.ofReal (c0*δ)*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y r) ≤
          volume {x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall y r | N < u (x,s)} →
        ∃ τ : ℝ, PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u τ ∧ s < τ ∧
          τ < s+Aδ*(a^θ)^(2-p.val) ∧
          ∀ᵐ x ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 4),
            cδ*N*r^θ ≤ u (x,τ) ∧ cδ*a^θ ≤ u (x,τ) := by
  obtain ⟨θ,cδ,Aδ,hθ,hcδ,hAδ,happly⟩ :=
    hot_propagation_slice_stage_source n hn p hp (c0*δ) ⟨hδeff,hδeff1⟩
  refine ⟨θ,cδ,Aδ,hθ,hcδ,hAδ,?_⟩
  intro y r N a s hy hr hr16 hN ha hheight u G htrace hseed
  exact happly y r N (a^θ) s hy hr hr16 hN (Real.rpow_pos_of_pos ha _) hheight
    u G htrace hseed

/-- Assuming the raw supersolution (`hu`), stopping-cylinder charge bounds
(`hcharge`), and energy-trace bounds (`htrace`), a finite cover yields a
spatial seed whose time slice gives the stated later-time lower bound. -/
private theorem hot_global_seed_propagation_from_stopping_cover_source {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (β : ℝ) (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ θ cδ Aδ : ℝ,
      0 < θ ∧ 0 < cδ ∧ 0 < Aδ ∧
      ∀ (N δ t0 T0 : ℝ), 0 < N → 0 < δ → δ < 1 → 0 < T0 → β ≤ δ →
        ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
          PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 8 ×ˢ Ioo t0 (t0+T0) ⊆ U →
        ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
          PParabolic.IsWeakSupersolutionWith p U u G →
          ∀ (J : ℕ), 0 < J → ∀ (x : Fin J → PParabolic.Space n) (r s : Fin J → ℝ),
            (∀ j, x j ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2) →
            (∀ j, 0 < r j ∧ r j ≤ 1/16) →
            ∀ (a : ℝ), 0 < a →
              (∀ j, a^θ ≤ N*(r j)^θ) →
              (∀ j, ENNReal.ofReal δ * volume
                (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (r j) ×ˢ
                  Ioo (s j-N^(2-p.val)*(r j)^p.val)
                    (s j+N^(2-p.val)*(r j)^p.val)) <
                volume ((PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (r j) ×ˢ
                  Ioo (s j-N^(2-p.val)*(r j)^p.val)
                    (s j+N^(2-p.val)*(r j)^p.val)) ∩
                  (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 2 ×ˢ Ioo t0 (t0+T0)) ∩ {z | N < u z})) →
              (∀ (j : Fin J) (τ : ℝ), τ ∈ Ioo (s j-N^(2-p.val)*(r j)^p.val)
                  (s j+N^(2-p.val)*(r j)^p.val) ∩ Ioo t0 (t0+T0) →
                PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p τ (τ+Aδ*(a^θ)^(2-p.val)) u G) →
              ∃ τ : ℝ, ∃ j : Fin J,
                PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u τ ∧
                ∀ᵐ x ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 4),
                  cδ*N*(r j)^θ ≤ u (x,τ) ∧ cδ*a^θ ≤ u (x,τ) := by
  obtain ⟨θ,cδ,Aδ,hθ,hcδ,hAδ,hprop⟩ :=
    hot_propagation_slice_stage_source n hn p hp β ⟨hβ,hβ1⟩
  refine ⟨θ,cδ,Aδ,hθ,hcδ,hAδ,?_⟩
  intro N δ t0 T0 hN hδ hδ1 hT hβδ U hU hroom u G hu J hJ x r s hcenter
    hrad a ha hheight hcharge htrace
  obtain ⟨j,τ,hτ,hLeb,hheight',hseed⟩ :=
    hot_global_seed_extraction_from_cover_source hn p hp N β δ t0 T0 hN
      hβ hβδ hδ hδ1 hT U hU hroom u G hu J hJ x r s hcenter hrad a θ hθ
      hheight hcharge
  have htrace' := htrace j τ hτ
  have hyj : x j ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 3 :=
    PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_mono (0 : PParabolic.Space n) (by norm_num : (2:ℝ) ≤ 3) (hcenter j)
  have hprop' := hprop (x j) (r j) N (a^θ) τ hyj
    (hrad j).1 (hrad j).2 hN (Real.rpow_pos_of_pos ha _) hheight' u G htrace' hseed
  rcases hprop' with ⟨τ',hLeb',_,_,hplateau⟩
  exact ⟨τ',j,hLeb',hplateau⟩

/-- Assuming the raw supersolution and energy-trace bounds, a stopping cylinder
with the stated `c0*δ` density yields a later-time lower bound at height `a^θ`. -/
private theorem hot_concentrated_seed_propagation_from_stopping_cylinder_source
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (c0 δ : ℝ) (hδeff : 0 < c0*δ) (hδeff1 : c0*δ < 1) :
    ∃ θ cδ Aδ : ℝ,
      0 < θ ∧ 0 < cδ ∧ 0 < Aδ ∧
      ∀ (N t0 T0 : ℝ), 0 < N → 0 < T0 →
        ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
          PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 8 ×ˢ Ioo t0 (t0+T0) ⊆ U →
        ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
          PParabolic.IsWeakSupersolutionWith p U u G →
          ∀ (y : PParabolic.Space n) (r s a : ℝ), y ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 3 →
            0 < r → r ≤ 1/16 → 0 < a → a^θ ≤ N*r^θ →
            ENNReal.ofReal (c0*δ) * volume
              (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y r ×ˢ Ioo (s-N^(2-p.val)*r^p.val)
                (s+N^(2-p.val)*r^p.val)) ≤
              volume ((PParabolic.Regularity.LocalEnergy.Hot.spatialBall y r ×ˢ Ioo (s-N^(2-p.val)*r^p.val)
                (s+N^(2-p.val)*r^p.val)) ∩
                (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 2 ×ˢ Ioo t0 (t0+T0)) ∩ {z | N < u z}) →
            (∀ τ, τ ∈ Ioo (s-N^(2-p.val)*r^p.val)
                (s+N^(2-p.val)*r^p.val) ∩ Ioo t0 (t0+T0) →
              PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p τ (τ+Aδ*(a^θ)^(2-p.val)) u G) →
            ∃ τ : ℝ, PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u τ ∧
              ∀ᵐ x ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 4),
                cδ*N*r^θ ≤ u (x,τ) ∧ cδ*a^θ ≤ u (x,τ) := by
  obtain ⟨θ,cδ,Aδ,hθ,hcδ,hAδ,hprop⟩ :=
    hot_propagation_slice_stage_source n hn p hp (c0*δ) ⟨hδeff,hδeff1⟩
  refine ⟨θ,cδ,Aδ,hθ,hcδ,hAδ,?_⟩
  intro N t0 T0 hN hT U hU hroom u G hu y r s a hy hr hr16 ha hheight
    hcharge htrace
  obtain ⟨τ,hτ,hLeb,hheight',hseed⟩ := hot_concentrated_seed_extraction_source
    p hp N (c0*δ) t0 T0 hN hδeff hδeff1 hT U hU hroom u G hu
    y r s a θ hy hr hr16 hθ hheight hcharge
  have hprop' := hprop y r N (a^θ) τ hy hr hr16 hN
    (Real.rpow_pos_of_pos ha _) hheight' u G (htrace τ hτ) hseed
  rcases hprop' with ⟨τ',hLeb',_,_,hplateau⟩
  exact ⟨τ',hLeb',hplateau⟩

/-- Assuming the weak supersolution `hweak`, local energy paths `hpaths`, slice
continuity `hlocalL2`, boundedness `hbounded`, a threshold `b` with `2*ϑ ≤ b`,
and the initial radius-4 lower bound `hplateau`, the clock condition `hclock`
gives a lower bound on the terminal radius-2 ball time slab through cold
plateau persistence. -/
private theorem hot_propagation_terminal_sync_branch_source {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ κ0 : ℝ, 0 < κ0 ∧
      ∀ (Th s ϑ : ℝ), 0 < Th → 0 < ϑ → 0 < s → s < Th →
        2*Th ≤ s+κ0*ϑ^(2-p.val)*(4:ℝ)^p.val →
        ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
          PParabolic.IsWeakSupersolutionWith p
            (PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo 0 (2*Th)) u G →
          (∀ S : ℝ, s < S → S < 2*Th →
            PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p
              (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp)
              (PParabolic.euclideanBall (n := n) 4) s S u G) →
          (∀ S : ℝ, s < S → S < 2*Th →
            ∀ E : Set (PParabolic.Space n), IsOpen E → IsCompact (closure E) →
              closure E ⊆ PParabolic.euclideanBall (n := n) 4 →
              ∀ t ∈ Ico s S,
                MemLp (fun x => u (x,t)) 2 (volume.restrict E) ∧
                Tendsto (fun tau => eLpNorm (fun x => u (x,tau)-u (x,t)) 2
                  (volume.restrict E)) (𝓝[Ico s S] t) (𝓝 0)) →
          (∃ M : ℝ, ∀ᵐ z ∂volume.restrict
            (PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo 0 (2*Th)),
              0 ≤ u z ∧ u z ≤ M) →
          (b : ℝ) → 2*ϑ ≤ b →
          (∀ᵐ x ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 4),
            b ≤ u (x,s)) →
          ∀ᵐ z ∂volume.restrict
            (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2 ×ˢ Ioo Th (2*Th)),
              ϑ ≤ u z := by
  obtain ⟨κ0,hκ0,hsync⟩ :=
    hot_terminal_persistence_sync_stage_source hn p hp
  refine ⟨κ0,hκ0,?_⟩
  intro Th s ϑ hTh hϑ hs0 hsTh hclock u G hweak hpaths hlocalL2
    hbounded b hb hplateau
  have hplateau' : ∀ᵐ x ∂volume.restrict
      (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 4), 2*ϑ ≤ u (x,s) := by
    filter_upwards [hplateau] with x hx
    exact hb.trans hx
  exact hsync Th s ϑ hTh hϑ hs0 hsTh hclock u G hweak hpaths
    hlocalL2 hbounded hplateau'

/-- The dyadic iteration indices retain a uniform effective height. The
radius bound and level bound compensate to leave the fixed factor
`(c/C2)^(θ/p)` and the growth factor `k^(1/2)`. -/
private theorem hot_iteration_uniform_effective_height_source
    (p k K C2 θ C6 σ c ρ1 : ℝ) (i : ℕ)
    (hp : 2 < p) (hk : 1 < k) (hK : 2 ≤ K) (hC2 : 0 < C2)
    (hc : 0 < c) (hθ : 0 < θ) (hσpos : 0 < σ)
    (hC6 : C6 = (2*p-1+Real.log (2*K^(p-2))/Real.log 2)/p)
    (hσ : σ = 1/(2*(Real.log K/Real.log 2+θ*C6)))
    (hρ1 : ρ1 = (c/C2)^(1/p)*k^(-((2*p-1)*σ)/p))
    (hi : i ≤ Nat.ceil (σ*Real.log k/Real.log 2)) :
    (c/C2)^(θ/p)*k^(1/2:ℝ) ≤
      PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationLevel k K i * (PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationRadius p ρ1 K i)^θ ∧
    (c/C2)^(θ/p) ≤ PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationLevel k K i * (PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationRadius p ρ1 K i)^θ := by
  have hkpos : 0 < k := by linarith
  have hKpos : 0 < K := by linarith
  have hp0 : 0 < p := by linarith
  have hlog2 : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have hlog2ne : Real.log (2:ℝ) ≠ 0 := hlog2.ne'
  have hlogk : 0 < Real.log k := Real.log_pos hk
  have hlogK : 0 < Real.log K := Real.log_pos (by linarith)
  let x : ℝ := σ*Real.log k/Real.log 2
  have hx : 0 < x := div_pos (mul_pos hσpos hlogk) hlog2
  have hceil : (Nat.ceil x : ℝ) < x+1 := Nat.ceil_lt_add_one hx.le
  have hiCast : (i:ℝ) ≤ Nat.ceil x := by
    exact_mod_cast (show i ≤ Nat.ceil x by simpa [x] using hi)
  have hiexp : -x ≤ 1-(i:ℝ) := by linarith
  have hKpow : K^(-x) ≤ K^(1-(i:ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) hiexp
  have hKconvert : K^(-x) = k^(-σ*Real.log K/Real.log 2) := by
    rw [Real.rpow_def_of_pos hKpos, Real.rpow_def_of_pos hkpos]
    congr 1
    dsimp [x]
    field_simp [hlog2ne]
  have hlevel : k^(1-σ*Real.log K/Real.log 2) ≤ PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationLevel k K i := by
    rw [PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationLevel]
    calc
      k^(1-σ*Real.log K/Real.log 2) = k*K^(-x) := by
        rw [show 1-σ*Real.log K/Real.log 2 = 1+(-σ*Real.log K/Real.log 2) by ring,
          Real.rpow_add hkpos, Real.rpow_one, ← hKconvert]
      _ ≤ k*K^(1-(i:ℝ)) := mul_le_mul_of_nonneg_left hKpow hkpos.le
  let a : ℝ := (c/C2)^(1/p)
  let B : ℝ := 2*K^(p-2)
  have ha : 0 < a := by
    dsimp [a]
    exact Real.rpow_pos_of_pos (div_pos hc hC2) _
  have hB : 1 < B := by
    dsimp [B]
    have hKgt : 1 < K := by linarith
    have hpow : 1 < K^(p-2) := Real.one_lt_rpow hKgt (by linarith)
    nlinarith
  have hBexp : -x/p ≤ (1-(i:ℝ))/p := by
    exact div_le_div_of_nonneg_right hiexp (le_of_lt hp0)
  have hBpow : B^(-x/p) ≤ B^((1-(i:ℝ))/p) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) hBexp
  have hlogB : Real.log B = Real.log 2+(p-2)*Real.log K := by
    dsimp [B]
    rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (ne_of_gt (Real.rpow_pos_of_pos hKpos _)),
      Real.log_rpow hKpos]
  have hradconvert : k^(-σ*C6) =
      k^(-σ*(2*p-1)/p)*B^(-x/p) := by
    rw [Real.rpow_def_of_pos hkpos,
      Real.rpow_def_of_pos hkpos, Real.rpow_def_of_pos (by linarith : 0 < B),
      ← Real.exp_add]
    congr 1
    rw [hC6, hlogB]
    dsimp [x]
    field_simp [hlog2ne, hp0.ne']
    ring
  have hrad : a*k^(-σ*C6) ≤ PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationRadius p ρ1 K i := by
    rw [PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationRadius, hρ1]
    have hbaseexp : -((2*p-1)*σ)/p = -σ*(2*p-1)/p := by ring
    rw [hbaseexp]
    calc
      a*k^(-σ*C6) = a*k^(-σ*(2*p-1)/p)*B^(-x/p) := by rw [hradconvert]; ring
      _ ≤ a*k^(-σ*(2*p-1)/p)*B^((1-(i:ℝ))/p) :=
        mul_le_mul_of_nonneg_left hBpow (by positivity)
  have hradpow : (a*k^(-σ*C6))^θ ≤ (PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationRadius p ρ1 K i)^θ :=
    Real.rpow_le_rpow (by positivity) hrad hθ.le
  have hbasePow : a^θ = (c/C2)^(θ/p) := by
    dsimp [a]
    rw [← Real.rpow_mul (by positivity : 0 ≤ c/C2)]
    congr 1
    field_simp [hp0.ne']
  have hσden : Real.log K/Real.log 2+θ*C6 ≠ 0 := by
    intro hz
    rw [hσ, hz] at hσpos
    norm_num at hσpos
  have hσden' : Real.log K+Real.log 2*θ*C6 ≠ 0 := by
    have heq : Real.log K+Real.log 2*θ*C6 =
        Real.log 2*(Real.log K/Real.log 2+θ*C6) := by
      field_simp [hlog2ne]
    rw [heq]
    exact mul_ne_zero hlog2ne hσden
  have hσsum : σ*(Real.log K/Real.log 2+θ*C6) = (1/2:ℝ) := by
    rw [hσ]
    field_simp [hσden']
  have hexpsum : (1-σ*Real.log K/Real.log 2)+(-σ*C6)*θ = (1/2:ℝ) := by
    calc
      _ = 1-σ*(Real.log K/Real.log 2+θ*C6) := by ring
      _ = 1/2 := by linarith [hσsum]
  have hleft : k^(1-σ*Real.log K/Real.log 2)*(a*k^(-σ*C6))^θ =
      (c/C2)^(θ/p)*k^(1/2:ℝ) := by
    rw [Real.mul_rpow ha.le (Real.rpow_nonneg hkpos.le _),
      ← Real.rpow_mul hkpos.le (-σ*C6) θ]
    calc
      _ = (k^(1-σ*Real.log K/Real.log 2)*k^((-σ*C6)*θ))*a^θ := by ring
      _ = k^((1-σ*Real.log K/Real.log 2)+(-σ*C6)*θ)*a^θ := by
        rw [← Real.rpow_add hkpos]
      _ = (c/C2)^(θ/p)*k^(1/2:ℝ) := by rw [hexpsum, hbasePow]; ring
  have hlevelpos : 0 < PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationLevel k K i := by
    dsimp [PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationLevel]
    positivity
  have hprod : k^(1-σ*Real.log K/Real.log 2)*(a*k^(-σ*C6))^θ ≤
      PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationLevel k K i*(PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationRadius p ρ1 K i)^θ := by
    calc
      _ ≤ PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationLevel k K i*(a*k^(-σ*C6))^θ :=
        mul_le_mul_of_nonneg_right hlevel (by positivity)
      _ ≤ PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationLevel k K i*(PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationRadius p ρ1 K i)^θ :=
        mul_le_mul_of_nonneg_left hradpow hlevelpos.le
  refine ⟨?_,?_⟩
  · rw [← hleft]
    exact hprod
  · have hkhalf : 1 ≤ k^(1/2:ℝ) := by
      calc
        1 = (1:ℝ)^(1/2:ℝ) := by simp
        _ ≤ k^(1/2:ℝ) :=
          Real.rpow_le_rpow (by norm_num) hk.le (by norm_num)
    calc
      (c/C2)^(θ/p) = (c/C2)^(θ/p)*1 := by ring
      _ ≤ (c/C2)^(θ/p)*k^(1/2:ℝ) :=
        mul_le_mul_of_nonneg_left hkhalf (Real.rpow_nonneg (div_nonneg hc.le hC2.le) _)
      _ = k^(1-σ*Real.log K/Real.log 2)*(a*k^(-σ*C6))^θ := hleft.symm
      _ ≤ PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationLevel k K i*(PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationRadius p ρ1 K i)^θ := hprod

/-- Exact persistence-window scaling used by the hot initial seed. -/
private theorem hot_initial_seed_clock_identity_source (p k σ : ℝ) (hk : 0 < k) :
    (8*k^(1+σ))^(2-p)*(8*k^(-σ))^(p+1)*(2:ℝ)^p =
      512*(2:ℝ)^p*k^(2-p-(2*p-1)*σ) := by
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 8) (Real.rpow_nonneg hk.le _)]
  rw [← Real.rpow_mul hk.le]
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 8) (Real.rpow_nonneg hk.le _)]
  rw [← Real.rpow_mul hk.le]
  calc
    _ = ((8:ℝ)^(2-p)*(8:ℝ)^(p+1)) *
        (k^((1+σ)*(2-p))*k^((-σ)*(p+1))) * (2:ℝ)^p := by ring
    _ = 512*(2:ℝ)^p*k^(2-p-(2*p-1)*σ) := by
      have h8 : (8:ℝ)^(2-p)*(8:ℝ)^(p+1) = 512 := by
        rw [← Real.rpow_add (by norm_num : (0:ℝ) < 8)]
        have hsum : (2-p)+(p+1)=3 := by ring
        rw [hsum]
        norm_num
      have hkpow : k^((1+σ)*(2-p))*k^((-σ)*(p+1)) =
          k^(2-p-(2*p-1)*σ) := by
        rw [← Real.rpow_add hk]
        congr 1
        ring
      rw [h8,hkpow]
      ring

/-- The positive-level persistence kernel supplies the short time-slice seed
needed by the literal hot iteration. -/
private theorem hot_initial_seed_interval_application_source (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val)
    (Cseed c σ k s0 T : ℝ) (u : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (hCseed : 0 < Cseed)
    (hc : c = min 1 (512*(2:ℝ)^p.val/Cseed))
    (hσ : 0 < σ) (hk : (8:ℝ)^(1/σ) < k)
    (hwindow : s0+(8*k^(1+σ))^(2-p.val)*(8*k^(-σ))^(p.val+1)*
        (2:ℝ)^p.val/Cseed ≤ T)
    (htrace : PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p s0 T u G)
    (hseed : ENNReal.ofReal (8*k^(-σ))*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2) <
      volume {x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2 | 8*k^(1+σ) < u (x,s0)})
    (hpersist : ∀ (s T' N g : ℝ) (v : PParabolic.Space n × ℝ → ℝ)
        (F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
        0 < N → 0 < g → g ≤ 1 → s < T' →
        PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p s T' v F →
        s+N^(2-p.val)*g^(p.val+1)*(2:ℝ)^p.val/Cseed ≤ T' →
        ENNReal.ofReal g*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2) ≤
          volume {x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2 | N < v (x,s)} →
        ∀ τ ∈ Ioo s (s+N^(2-p.val)*g^(p.val+1)*(2:ℝ)^p.val/Cseed),
          ENNReal.ofReal (g/8)*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2) ≤
            volume {x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2 | g*N/8 < v (x,τ)}) :
    ∀ᵐ t ∂volume.restrict
      (Ioo s0 (s0+c*k^(2-p.val-(2*p.val-1)*σ))),
      ENNReal.ofReal (k^(-σ))*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2) ≤
        volume {x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2 | 8*k < u (x,t)} ∧
      ENNReal.ofReal (k^(-σ))*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2) ≤
        volume {x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2 | k < u (x,t)} := by
  let L : ℝ := c*k^(2-p.val-(2*p.val-1)*σ)
  let N : ℝ := 8*k^(1+σ)
  let g : ℝ := 8*k^(-σ)
  have hkpos : 0 < k := by
    have h8pos : 0 < (8:ℝ)^(1/σ) := Real.rpow_pos_of_pos (by norm_num) _
    linarith
  have hkone : 1 < k := by
    have hexp : 0 < 1/σ := by positivity
    have h8one : 1 < (8:ℝ)^(1/σ) := Real.one_lt_rpow (by norm_num) hexp
    linarith
  have he : 2-p.val-(2*p.val-1)*σ ≤ 0 := by nlinarith [hp,hσ]
  have hkpowl : k^(2-p.val-(2*p.val-1)*σ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hkone.le he
  have hcpos : 0 < c := by
    rw [hc]
    apply lt_min one_pos
    exact div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)) hCseed
  have hLpos : 0 < L := by
    dsimp [L]
    exact mul_pos hcpos (Real.rpow_pos_of_pos hkpos _)
  have hLle : L ≤ 1 := by
    dsimp [L]
    calc
      c*k^(2-p.val-(2*p.val-1)*σ) ≤ 1*k^(2-p.val-(2*p.val-1)*σ) :=
        mul_le_mul_of_nonneg_right (by rw [hc]; exact min_le_left _ _)
          (Real.rpow_nonneg hkpos.le _)
      _ ≤ 1*1 := mul_le_mul_of_nonneg_left hkpowl (by norm_num)
      _ = 1 := by ring
  have hNpos : 0 < N := by dsimp [N]; positivity
  have hgpos : 0 < g := by dsimp [g]; positivity
  have hksig : (8:ℝ) < k^σ := by
    have hbase8pos : 0 < (8:ℝ)^(1/σ) := Real.rpow_pos_of_pos (by norm_num) _
    have hpow := Real.rpow_lt_rpow hbase8pos.le hk hσ
    have hpow8 : ((8:ℝ)^(1/σ))^σ = 8 := by
      rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 8)]
      have hmul : (1/σ)*σ = 1 := by field_simp [ne_of_gt hσ]
      rw [hmul,Real.rpow_one]
    rw [hpow8] at hpow
    exact hpow
  have hgamma1 : g ≤ 1 := by
    dsimp [g]
    rw [Real.rpow_neg hkpos.le]
    exact le_of_lt ((div_lt_one (Real.rpow_pos_of_pos hkpos _)).2 hksig)
  have hclockEq := hot_initial_seed_clock_identity_source p.val k σ hkpos
  have hcFactor : c ≤ 512*(2:ℝ)^p.val/Cseed := by
    rw [hc]
    exact min_le_right _ _
  have hLclock : L ≤ N^(2-p.val)*g^(p.val+1)*(2:ℝ)^p.val/Cseed := by
    rw [hclockEq]
    dsimp [L]
    calc
      c*k^(2-p.val-(2*p.val-1)*σ) ≤
          (512*(2:ℝ)^p.val/Cseed)*k^(2-p.val-(2*p.val-1)*σ) :=
        mul_le_mul_of_nonneg_right hcFactor (Real.rpow_nonneg hkpos.le _)
      _ = 512*(2:ℝ)^p.val*k^(2-p.val-(2*p.val-1)*σ)/Cseed := by ring
  have hseedN : ENNReal.ofReal g*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2) ≤
      volume {x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2 | N < u (x,s0)} := by
    dsimp [g,N]
    exact hseed.le
  have hsT : s0 < T := by
    have hclockpos : 0 < N^(2-p.val)*g^(p.val+1)*(2:ℝ)^p.val/Cseed := by positivity
    exact lt_of_lt_of_le (lt_add_of_pos_right s0 hclockpos) hwindow
  have hpersisted := hpersist s0 T N g u G
    hNpos hgpos hgamma1 hsT htrace hwindow hseedN
  have hpow : k^(-σ)*k^(1+σ)=k := by
    rw [← Real.rpow_add hkpos]
    have hsum : -σ+(1+σ)=1 := by ring
    rw [hsum,Real.rpow_one]
  have hfrac : g/8=k^(-σ) := by dsimp [g]; ring
  have hlevel : g*N/8=8*k := by
    dsimp [g,N]
    calc
      (8*k^(-σ))*(8*k^(1+σ))/8 = 8*(k^(-σ)*k^(1+σ)) := by ring
      _ = 8*k := by rw [hpow]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have htclock : t ∈ Ioo s0
      (s0+N^(2-p.val)*g^(p.val+1)*(2:ℝ)^p.val/Cseed) := by
    have hsum : s0+L ≤ s0+N^(2-p.val)*g^(p.val+1)*(2:ℝ)^p.val/Cseed := by
      simpa [add_comm] using add_le_add_left hLclock s0
    exact ⟨ht.1,lt_of_lt_of_le ht.2 hsum⟩
  have hhot := hpersisted t htclock
  have hhot' : ENNReal.ofReal (k^(-σ))*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2) ≤
      volume {x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2 | 8*k < u (x,t)} := by
    simpa only [hfrac,hlevel] using hhot
  have hsubset : {x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2 | 8*k < u (x,t)} ⊆
      {x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2 | k < u (x,t)} := by
    rintro x ⟨hx,hxlevel⟩
    exact ⟨hx,by linarith⟩
  exact ⟨hhot',hhot'.trans (measure_mono hsubset)⟩

/-- Assuming a raw supersolution (`hweak`), nonnegativity (`hnonneg`), an
L∞ bound (`htop`), source energy paths (`hpaths`), and local slice continuity
(`hslice`), the solution has a bounded energy trace up to the final time. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Hot.hot_source_has_bounded_energy_trace_le_source {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (T : ℝ) (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hweak : PParabolic.IsWeakSupersolutionWith p
      (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 8 ×ˢ Ioo 0 T) u G)
    (hnonneg : ∀ᵐ z ∂volume.restrict
      (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 8 ×ˢ Ioo 0 T), 0 ≤ u z)
    (htop : MemLp u ∞ (volume.restrict
      (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 8 ×ˢ Ioo 0 T)))
    (hpaths : PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p
      (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp) (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 8) 0 T u G)
    (hslice : ∀ R : ℝ, 0 < R → R < 8 → ∀ t ∈ Ioo 0 T,
      MemLp (fun x => u (x,t)) 2 (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) R)) ∧
      Tendsto (fun τ : ℝ => eLpNorm (fun x => u (x,τ)-u (x,t)) 2
        (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) R))) (𝓝[Ioo 0 T] t) (𝓝 0)) :
    ∀ a b : ℝ, 0 < a → a < b → b ≤ T → PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p a b u G := by
  intro a b ha hab hb
  have hweak' : PParabolic.IsWeakSupersolutionWith p (PParabolic.euclideanBall (n := n) 8 ×ˢ Ioo 0 T) u G := by
    simpa only [PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq, PParabolic.euclideanBall] using hweak
  have hnonneg' : ∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall (n := n) 8 ×ˢ Ioo 0 T),
      0 ≤ u z := by
    simpa only [PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq, PParabolic.euclideanBall] using hnonneg
  have htop' : MemLp u ∞ (volume.restrict (PParabolic.euclideanBall (n := n) 8 ×ˢ Ioo 0 T)) := by
    simpa only [PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq, PParabolic.euclideanBall] using htop
  obtain ⟨M,hM0,hM⟩ :=
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.exists_ae_bound_of_memLp_top htop'
  have hbound' : ∃ M : ℝ, ∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall (n := n) 8 ×ˢ Ioo 0 T),
      0 ≤ u z ∧ u z ≤ M := by
    refine ⟨M, ?_⟩
    filter_upwards [hnonneg', hM] with z hz hnz
    have habs : |u z| ≤ M := by simpa only [Real.norm_eq_abs] using hnz
    exact ⟨hz, (le_abs_self _).trans habs⟩
  have hpaths' : PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p
      (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp) (PParabolic.euclideanBall (n := n) 8) 0 T u G := by
    simpa only [PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq, PParabolic.euclideanBall] using hpaths
  let V : Set (PParabolic.Space n × ℝ) := PParabolic.euclideanBall (n := n) 8 ×ˢ Ioo a b
  have hVU : V ⊆ PParabolic.euclideanBall (n := n) 8 ×ˢ Ioo 0 T := by
    rintro z ⟨hz, hzt, hzb⟩
    exact ⟨hz, ⟨lt_trans ha hzt, lt_of_lt_of_le hzb hb⟩⟩
  have hVopen : IsOpen V := (PParabolic.Analysis.isOpen_euclideanBall (n := n) 8).prod isOpen_Ioo
  refine ⟨hweak'.restrict_open hVU hVopen, ?_, ?_, ?_⟩
  · rcases hbound' with ⟨M,hM⟩
    refine ⟨M, hM.filter_mono (ae_mono (Measure.restrict_mono hVU le_rfl))⟩
  · intro D hD hbD hD8 a' b' haa hab' hbT
    have hDc : IsCompact (closure D) := hbD.isCompact_closure
    have hD8' : closure D ⊆ PParabolic.euclideanBall (n := n) 8 := by
      simpa only [PParabolic.euclideanBall] using hD8
    obtain ⟨P,z,d,hfull,hshare⟩ :=
      hpaths' D hD hbD hDc hD8' a' b' (lt_trans ha haa) hab' (lt_of_lt_of_le hbT hb)
    refine ⟨d, hfull.2.1, ?_⟩
    intro v φ hφ hcφ hsφ
    calc
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a' b',
          (∫ x, u (x,t.val)*v.scalarLp x ∂PParabolic.FunctionSpaces.spatialMeasure D) * deriv φ t.val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a' b')
          = ∫ t : PParabolic.FunctionSpaces.Evolution.Time a' b',
          inner ℝ (P.interior t) (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
            (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp) v) * deriv φ t.val
                ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a' b' := by
              apply integral_congr_ae
              filter_upwards [hshare] with t ht
              congr 1
              rw [L2.inner_def]
              apply integral_congr_ae
              filter_upwards [ht.1, PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae
                (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp) v] with x hx hv
              rw [hx,hv]
              exact mul_comm _ _
      _ = -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a' b', d t v * φ t.val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a' b') := hfull.2.2.2 v φ hφ hcφ hsφ
  · intro R hR hR8 t ht
    rcases hslice R hR hR8 t ⟨lt_of_lt_of_le ha ht.1, lt_of_lt_of_le ht.2 hb⟩ with ⟨hm,hlim⟩
    have hlim' := hlim.mono_left (nhdsWithin_mono _ (show Ico a b ⊆ Ioo 0 T from fun τ hτ =>
      ⟨lt_of_lt_of_le ha hτ.1, lt_of_lt_of_le hτ.2 hb⟩))
    refine ⟨?_, ?_⟩
    · simpa only [PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq, PParabolic.euclideanBall] using hm
    · simpa only [PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq, PParabolic.euclideanBall] using hlim'

/-- Original open-cylinder source data restrict to every interior trace ball.
The terminal endpoint is excluded by the `Ico` slice convention. -/
private theorem hot_source_trace_ball_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (T : ℝ)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hweak : PParabolic.IsWeakSupersolutionWith p
      (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 8 ×ˢ Ioo 0 T) u G)
    (hnonneg : ∀ᵐ z ∂volume.restrict
      (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 8 ×ˢ Ioo 0 T), 0 ≤ u z)
    (htop : MemLp u ∞ (volume.restrict
      (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 8 ×ˢ Ioo 0 T)))
    (hpaths : PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p
      (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp) (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 8) 0 T u G)
    (hslice : ∀ R : ℝ, 0 < R → R < 8 → ∀ t ∈ Ioo 0 T,
      MemLp (fun x => u (x,t)) 2 (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) R)) ∧
      Tendsto (fun τ : ℝ => eLpNorm (fun x => u (x,τ)-u (x,t)) 2
        (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) R))) (𝓝[Ioo 0 T] t) (𝓝 0))
    (y : PParabolic.Space n) (R s S : ℝ) (hroom : PParabolic.Regularity.LocalEnergy.Hot.spatialBall y R ⊆ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 8)
    (hs : 0 < s) (hsS : s < S) (hST : S ≤ T) :
    PParabolic.Regularity.Internal.LocalEnergy.Hot.HasBoundedEnergyOnTraceBall hn p hp y R s S u G := by
  have hsub : PParabolic.Regularity.LocalEnergy.Hot.spatialBall y R ×ˢ Ioo s S ⊆ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 8 ×ˢ Ioo 0 T := by
    rintro z ⟨hx,ht⟩
    exact ⟨hroom hx,hs.trans ht.1,lt_of_lt_of_le ht.2 hST⟩
  have htrace := PParabolic.Regularity.Internal.LocalEnergy.Hot.hot_source_has_bounded_energy_trace_le_source hn p hp T u G
    hweak hnonneg htop hpaths hslice s S hs hsS hST
  refine ⟨hweak.restrict_open hsub ((PParabolic.Regularity.Internal.LocalEnergy.Hot.isOpen_spatialBall y R).prod isOpen_Ioo),
    hnonneg.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl)),
    htop.mono_measure (Measure.restrict_mono hsub le_rfl),?_,?_⟩
  · intro D hD hb hDc hDsub a b hsa hab hbS
    exact hpaths D hD hb hDc (hDsub.trans hroom) a b (hs.trans hsa) hab
      (lt_of_lt_of_le hbS hST)
  · intro r _hr hrR t ht
    have hcompact : IsCompact (closure (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y r)) :=
      (PParabolic.FunctionSpaces.Internal.isBounded_quantitativePhysicalBall y r).isCompact_closure
    have hlen : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength (x-y)) := by
      simp only [PParabolic.Analysis.spatialLength_eq_norm]
      exact ((PParabolic.HilbertVec.ofVecL n).continuous.comp
        (continuous_id.sub continuous_const)).norm
    have hcl : closure (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y r) ⊆ {x | PParabolic.spatialLength (x-y) ≤ r} :=
      closure_minimal (fun _ hx => (show PParabolic.spatialLength (_-y) < r from hx).le)
        (isClosed_le hlen continuous_const)
    have hcl8 : closure (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y r) ⊆ PParabolic.euclideanBall 8 := by
      intro x hx
      have hxR : x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall y R := (hcl hx).trans_lt hrR
      simpa only [PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq] using hroom hxR
    exact (PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace.Internal.l2_trace_on_compact (hu := htrace) (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y r) hcompact hcl8 t ht)

/-- The selected seed clock fits a structural source horizon. -/
private theorem exists_hot_seed_with_structural_horizon_source (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ Cseed : ℝ, 0 < Cseed ∧
      ∀ (c σ k s0 Db Dc Th : ℝ)
        (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      c = min 1 (512*(2:ℝ)^p.val/Cseed) → 0 < σ →
      (8:ℝ)^(1/σ) < k → s0 ∈ Ioo 0 ((2:ℝ)^p.val) →
      0 < Db → 0 < Dc → 512*(2:ℝ)^p.val/Cseed ≤ Db →
      Th = 2*((2:ℝ)^p.val+3+max Db Dc+1) →
      (∀ a b : ℝ, 0 < a → a < b → b < 2*Th →
        PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p a b u G) →
      ENNReal.ofReal (8*k^(-σ))*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2) <
        volume {x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 2 | 8*k^(1+σ) < u (x,s0)} →
      ∀ᵐ t ∂volume.restrict (Ioo s0 (s0+c*k^(2-p.val-(2*p.val-1)*σ))),
        ENNReal.ofReal (k^(-σ))*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2) ≤
          volume {x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 2 | 8*k < u (x,t)} ∧
        ENNReal.ofReal (k^(-σ))*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2) ≤
          volume {x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 2 | k < u (x,t)} := by
  obtain ⟨Cseed,hCseed,hpersist⟩ := exists_hot_ball_positive_level_persistence n hn p hp
  refine ⟨Cseed,hCseed,?_⟩
  intro c σ k s0 Db Dc Th u G hc hσ hk hs0 hDb hDc hfactor hTh htrace hseed
  have hkpos : 0 < k := (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<8) _).trans hk
  have hkone : 1 < k :=
    (Real.one_lt_rpow (by norm_num : (1:ℝ)<8) (one_div_pos.mpr hσ)).trans hk
  have he : 2-p.val-(2*p.val-1)*σ ≤ 0 := by nlinarith only [hp,hσ]
  have hkpow : k^(2-p.val-(2*p.val-1)*σ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hkone.le he
  have hfacpos : 0 < 512*(2:ℝ)^p.val/Cseed := by positivity
  have hclock : (8*k^(1+σ))^(2-p.val)*(8*k^(-σ))^(p.val+1)*
      (2:ℝ)^p.val/Cseed ≤ Db := by
    rw [hot_initial_seed_clock_identity_source p.val k σ hkpos]
    calc
      512*(2:ℝ)^p.val*k^(2-p.val-(2*p.val-1)*σ)/Cseed =
          (512*(2:ℝ)^p.val/Cseed)*k^(2-p.val-(2*p.val-1)*σ) := by ring
      _ ≤ (512*(2:ℝ)^p.val/Cseed)*1 :=
        mul_le_mul_of_nonneg_left hkpow hfacpos.le
      _ ≤ Db := by simpa only [mul_one] using hfactor
  have hTseed : (2:ℝ)^p.val+Db+1 < 2*Th := by
    rw [hTh]
    have hm : Db ≤ max Db Dc := le_max_left _ _
    have hm0 : 0 < max Db Dc := hDb.trans_le hm
    have hx : 0 < (2:ℝ)^p.val := Real.rpow_pos_of_pos (by norm_num) _
    linarith only [hm,hm0,hx]
  have hsTseed : s0 < (2:ℝ)^p.val+Db+1 := by linarith only [hs0.2,hDb]
  have hwindow : s0+(8*k^(1+σ))^(2-p.val)*(8*k^(-σ))^(p.val+1)*
      (2:ℝ)^p.val/Cseed ≤ (2:ℝ)^p.val+Db+1 := by
    linarith only [hs0.2,hclock]
  exact hot_initial_seed_interval_application_source n hn p hp
    Cseed c σ k s0 ((2:ℝ)^p.val+Db+1) u G hCseed hc hσ hk hwindow
    (htrace s0 _ hs0.1 hsTseed hTseed) hseed hpersist

/-- Initial radius and clock identities for the literal iteration. -/
private theorem hot_initial_iteration_scales_source (p k C2 σ c : ℝ)
    (hp : 2 < p) (hk : 1 < k) (hC2 : 2*(20:ℝ)^p ≤ C2)
    (hc : 0 < c) (hc1 : c ≤ 1) (hσ : 0 < σ) :
    let L := c*k^(2-p-(2*p-1)*σ)
    let ρ := (c/C2)^(1/p)*k^(-(2*p-1)*σ/p)
    0 < L ∧ L ≤ 1 ∧ 0 < ρ ∧ ρ ≤ 1/20 ∧
      ρ^p = c/C2*k^(-(2*p-1)*σ) ∧
      C2*PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationClock p k 2 ρ 1 = L := by
  have hp0 : 0 < p := by linarith only [hp]
  have hkpos : 0 < k := zero_lt_one.trans hk
  have hpow20 : 0 < (20:ℝ)^p := Real.rpow_pos_of_pos (by norm_num) _
  have hC2pos : 0 < C2 := (mul_pos (by norm_num) hpow20).trans_le hC2
  have he : 2-p-(2*p-1)*σ ≤ 0 := by nlinarith only [hp,hσ]
  have hrpow : k^(-(2*p-1)*σ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hk.le (by nlinarith only [hp,hσ])
  have hLpow : k^(2-p-(2*p-1)*σ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hk.le he
  have hρpos : 0 < (c/C2)^(1/p)*k^(-(2*p-1)*σ/p) := by positivity
  have hρpow : ((c/C2)^(1/p)*k^(-(2*p-1)*σ/p))^p =
      c/C2*k^(-(2*p-1)*σ) := by
    rw [Real.mul_rpow (Real.rpow_nonneg (div_nonneg hc.le hC2pos.le) _)
      (Real.rpow_nonneg hkpos.le _),
      ← Real.rpow_mul (div_nonneg hc.le hC2pos.le), ← Real.rpow_mul hkpos.le]
    rw [one_div_mul_cancel hp0.ne', div_mul_cancel₀ _ hp0.ne',Real.rpow_one]
  have hρbound : (c/C2)^(1/p)*k^(-(2*p-1)*σ/p) ≤ 1/20 := by
    apply (Real.rpow_le_rpow_iff hρpos.le (by norm_num) hp0).mp
    rw [hρpow, show (1/20:ℝ)=(20:ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num)]
    calc
      c/C2*k^(-(2*p-1)*σ) ≤ c/C2*1 :=
        mul_le_mul_of_nonneg_left hrpow (div_nonneg hc.le hC2pos.le)
      _ ≤ ((20:ℝ)^p)⁻¹ := by
        simp only [mul_one]
        rw [← one_div]
        apply (div_le_div_iff₀ hC2pos hpow20).mpr
        have hcScaled : c*(20:ℝ)^p ≤ (20:ℝ)^p := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hc1 hpow20.le
        linarith only [hcScaled,hC2,hpow20]
  refine ⟨by positivity,?_,hρpos,hρbound,hρpow,?_⟩
  · exact (mul_le_mul hc1 hLpow (Real.rpow_nonneg hkpos.le _) zero_le_one).trans_eq
      (by ring)
  · simp only [PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationClock,PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationLevel,PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationRadius,
      Nat.cast_one,sub_self,zero_div,Real.rpow_zero,mul_one]
    rw [hρpow]
    calc
      C2*(k^(2-p)*(c/C2*k^(-(2*p-1)*σ))) =
          c*(k^(2-p)*k^(-(2*p-1)*σ)) := by field_simp
      _ = c*k^(2-p-(2*p-1)*σ) := by
        rw [← Real.rpow_add hkpos]
        congr 2
        ring

/-- Integrate an almost-everywhere slice density on an open rectangle. -/
private theorem hot_rectangle_mass_of_slice_density_source {n : ℕ}
    (p : PParabolic.Exponent) (U : Set (PParabolic.Space n × ℝ))
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.IsWeakSupersolutionWith p U u G)
    (B : Set (PParabolic.Space n)) (J : Set ℝ) (hB : MeasurableSet B) (hJ : MeasurableSet J)
    (hroom : B ×ˢ J ⊆ U) (N β : ℝ)
    (hseed : ∀ᵐ t ∂volume.restrict J,
      ENNReal.ofReal β*volume B ≤ volume {x ∈ B | N < u (x,t)}) :
    ENNReal.ofReal β*volume (B ×ˢ J) ≤ volume ((B ×ˢ J) ∩ {z | N < u z}) := by
  let S := (B ×ˢ J) ∩ {z | N < u z}
  have hSU : S ⊆ U := fun _ hz => hroom hz.1
  have hlevel : NullMeasurableSet {z | N < u z} (volume.restrict U) :=
    nullMeasurableSet_lt aemeasurable_const hu.1.1.aemeasurable
  have hS : NullMeasurableSet S volume :=
    (nullMeasurableSet_restrict_of_subset hSU).mp
      ((hB.prod hJ).nullMeasurableSet.inter hlevel)
  have hSprod : NullMeasurableSet S
      ((volume : Measure (PParabolic.Space n)).prod (volume : Measure ℝ)) := by
    simpa only [← Measure.volume_eq_prod] using hS
  have hF := PParabolic.Regularity.Internal.LocalEnergy.Hot.nullMeasurable_slice_mass_fubini volume volume S hSprod
  have hlow : ∀ᵐ t ∂volume.restrict J,
      ENNReal.ofReal β*volume B ≤ volume {x | (x,t) ∈ S} := by
    filter_upwards [hseed,ae_restrict_mem hJ] with t ht htJ
    simpa only [S,Set.mem_inter_iff,Set.mem_prod,Set.mem_ofPred_eq,htJ,and_true] using ht
  calc
    ENNReal.ofReal β*volume (B ×ˢ J) =
        ∫⁻ _t in J, ENNReal.ofReal β*volume B := by
      rw [Measure.volume_eq_prod,Measure.prod_prod,lintegral_const,
        Measure.restrict_apply_univ]
      ring
    _ ≤ ∫⁻ t in J, volume {x | (x,t) ∈ S} := lintegral_mono_ae hlow
    _ ≤ ∫⁻ t, volume {x | (x,t) ∈ S} :=
      lintegral_mono' Measure.restrict_le_self le_rfl
    _ = volume S := by simpa only [← Measure.volume_eq_prod] using hF.2.symm

/-- Assuming the raw supersolution `hu` and source-slice density bounds
`hseed`, the first iteration cylinder and all subsequent times satisfy the
geometric-sum schedule. -/
private theorem hot_iteration_preparation_source {n : ℕ} (p : PParabolic.Exponent) (hp : 2 < p.val)
    (k K C2 σ c s0 T : ℝ) (hk : 1 < k) (hK : 2 ≤ K)
    (hC2 : 2*(20:ℝ)^p.val ≤ C2) (hc : 0 < c) (hc1 : c ≤ 1)
    (hσ : 0 < σ) (hs0 : s0 ∈ Ioo 0 ((2:ℝ)^p.val))
    (hT : (2:ℝ)^p.val+3 < T)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.IsWeakSupersolutionWith p (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 8 ×ˢ Ioo 0 T) u G)
    (hseed : ∀ᵐ t ∂volume.restrict
      (Ioo s0 (s0+c*k^(2-p.val-(2*p.val-1)*σ))),
      ENNReal.ofReal (k^(-σ))*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2) ≤
          volume {x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 2 | 8*k < u (x,t)} ∧
      ENNReal.ofReal (k^(-σ))*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2) ≤
          volume {x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 2 | k < u (x,t)}) :
    let L := c*k^(2-p.val-(2*p.val-1)*σ)
    let ρ1 := (c/C2)^(1/p.val)*k^(-(2*p.val-1)*σ/p.val)
    let t1 := s0+L/2
    let ki := PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationLevel k K
    let ρi := PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationRadius p.val ρ1 K
    let qi := PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationClock p.val k K ρ1
    let ℓ := fun i => L/2+C2*∑ j ∈ Finset.Icc 1 (i-1), qi j
    let Q := fun i => PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2 ×ˢ Ioo t1 (t1+ℓ i)
    let E := fun i => Q i ∩ {z | ki i < u z}
    0 < L ∧ L ≤ 1 ∧ 0 < ρ1 ∧
    ENNReal.ofReal (k^(-σ))*volume (Q 1) ≤ volume (E 1) ∧
    C2*qi 1 = L ∧ ρ1^p.val = c/C2*k^(-(2*p.val-1)*σ) ∧
    (∀ i : ℕ, 1 ≤ i → qi i = qi 1*(2:ℝ)^(1-(i:ℝ)) ∧
      ℓ (i+1) = ℓ i+C2*qi i ∧ ℓ i < 5*(L/2) ∧
      t1+ℓ i < s0+3*L ∧ s0+3*L ≤ (2:ℝ)^p.val+3 ∧
      ρi i ≤ 1/20 ∧ qi i ≤ ℓ i/(20:ℝ)^p.val) := by
  let L := c*k^(2-p.val-(2*p.val-1)*σ)
  let ρ1 := (c/C2)^(1/p.val)*k^(-(2*p.val-1)*σ/p.val)
  obtain ⟨hL,hL1,hρ,hρbound,hρpow,hq⟩ :=
    hot_initial_iteration_scales_source p.val k C2 σ c hp hk hC2 hc hc1 hσ
  have hC2pos : 0 < C2 := (mul_pos (by norm_num : (0:ℝ)<2)
    (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<20) _)).trans_le hC2
  have hqK : C2*PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationClock p.val k K ρ1 1 = L := by
    simpa only [PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationClock,PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationLevel,PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationRadius,
      Nat.cast_one,sub_self,zero_div,Real.rpow_zero,mul_one] using hq
  have hsched := hot_iteration_schedule_source p.val k K ρ1 C2 L s0
    hp (zero_lt_one.trans hk) hK hρ hC2pos hL hL1 hρbound hC2 hqK hs0
  let J := Ioo (s0+L/2) (s0+L)
  have hJseed : J ⊆ Ioo s0 (s0+L) := by
    intro t ht
    exact ⟨by dsimp [J] at ht; linarith only [ht.1,hL],ht.2⟩
  have hseedJ : ∀ᵐ t ∂volume.restrict J,
      ENNReal.ofReal (k^(-σ))*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2) ≤
        volume {x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 2 | k < u (x,t)} := by
    have h := ae_restrict_of_ae_restrict_of_subset hJseed hseed
    filter_upwards [h] with t ht
    exact ht.2
  have hroom : PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2 ×ˢ J ⊆
      PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 8 ×ˢ Ioo 0 T := by
    rintro z ⟨hx,ht⟩
    have hts := hJseed ht
    refine ⟨PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_mono _ (by norm_num : (2:ℝ)≤8) hx,
      hs0.1.trans hts.1,?_⟩
    have hlast : s0+L < T := by linarith only [hs0.2,hL1,hT]
    exact hts.2.trans hlast
  have hmass := hot_rectangle_mass_of_slice_density_source p _ u G hu
    (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2) J (PParabolic.Regularity.Internal.LocalEnergy.Hot.isOpen_spatialBall _ _).measurableSet
    measurableSet_Ioo hroom k (k^(-σ)) hseedJ
  dsimp only
  refine ⟨hL,hL1,hρ,?_,hqK,hρpow,?_⟩
  · simp only [PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationLevel,Nat.cast_one,sub_self,Real.rpow_zero,mul_one,
      Nat.sub_self,Finset.Icc_eq_empty_of_lt (by norm_num : (0:ℕ)<1),
      Finset.sum_empty,mul_zero,add_zero]
    change ENNReal.ofReal (k^(-σ))*volume
      (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2 ×ˢ Ioo (s0+L/2) (s0+L/2+L/2)) ≤
      volume ((PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 2 ×ˢ Ioo (s0+L/2) (s0+L/2+L/2)) ∩ {z | k < u z})
    rw [show s0+L/2+L/2=s0+L by ring]
    exact hmass
  · intro i hi
    rcases hsched.2 i hi with ⟨hqi,hell,hbound,_htime,hend,hrad,hdelay⟩
    refine ⟨hqi,?_,hbound,?_,hend,hrad,hdelay⟩
    · simpa only [Nat.add_sub_cancel] using hell
    · linarith only [hbound]

/-- Lowering the branch plateau gives the required finite persistence clock. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Hot.hot_terminal_small_level_clock_source (p κ Th ϑ : ℝ)
    (hp : 2 < p) (hκ : 0 < κ) (hTh : 0 < Th) (hϑ : 0 < ϑ)
    (hsmall : ϑ ≤ (κ*(4:ℝ)^p/(2*Th))^(1/(p-2))) :
    2*Th ≤ κ*ϑ^(2-p)*(4:ℝ)^p := by
  have hp2 : 0 < p-2 := sub_pos.mpr hp
  have hbase : 0 < κ*(4:ℝ)^p/(2*Th) := by positivity
  have hpow := Real.rpow_le_rpow hϑ.le hsmall hp2.le
  rw [← Real.rpow_mul hbase.le,one_div_mul_cancel hp2.ne',Real.rpow_one] at hpow
  have hmul := (le_div_iff₀ (by positivity : (0:ℝ)<2*Th)).mp hpow
  have hcancel : ϑ^(p-2)*ϑ^(2-p)=1 := by
    rw [← Real.rpow_add hϑ]
    simp
  have hscaled := mul_le_mul_of_nonneg_right hmul
    (Real.rpow_nonneg hϑ.le (2-p))
  calc
    2*Th = (ϑ^(p-2)*(2*Th))*ϑ^(2-p) := by rw [mul_right_comm,hcancel,one_mul]
    _ ≤ (κ*(4:ℝ)^p)*ϑ^(2-p) := hscaled
    _ = κ*ϑ^(2-p)*(4:ℝ)^p := by ring

/-- Terminal persistence uses only the original source energy data and its
prescribed spatial slices. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Hot.exists_hot_source_terminal_persistence_source (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (Th s ϑ b : ℝ)
      (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      0 < Th → 0 < ϑ → s ∈ Ioo 0 Th →
      2*Th ≤ κ*ϑ^(2-p.val)*(4:ℝ)^p.val → 2*ϑ ≤ b →
      (PParabolic.IsWeakSupersolutionWith p (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 8 ×ˢ Ioo 0 (2*Th)) u G ∧
        (∀ᵐ z ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 8 ×ˢ Ioo 0 (2*Th)), 0 ≤ u z) ∧
        MemLp u ∞ (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 8 ×ˢ Ioo 0 (2*Th))) ∧
        PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp)
          (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 8) 0 (2*Th) u G ∧
        ∀ r : ℝ, 0 < r → r < 8 → ∀ τ ∈ Ioo 0 (2*Th),
          MemLp (fun x => u (x,τ)) 2 (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 r)) ∧
          Tendsto (fun a : ℝ => eLpNorm (fun x => u (x,a)-u (x,τ)) 2
            (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 r))) (𝓝[Ioo 0 (2*Th)] τ) (𝓝 0)) →
      (∀ᵐ x ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 4), b ≤ u (x,s)) →
      ∀ᵐ z ∂volume.restrict
        (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2 ×ˢ Ioo Th (2*Th)), ϑ ≤ u z := by
  obtain ⟨κ,hκ,happly⟩ := Wiener.LocalEnergy.Hot.hot_propagation_terminal_sync_branch_source hn p hp
  refine ⟨κ,hκ,?_⟩
  intro Th s ϑ b u G hTh hϑ hs hclock hb hdata hplateau
  rcases hdata with ⟨hweak,hnonneg,htop,hpaths,hslice⟩
  have h4to8 : PParabolic.euclideanBall (n := n) 4 ⊆ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 8 := by
    rw [← PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq]
    exact PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_mono _ (by norm_num)
  have hdomain : PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo 0 (2*Th) ⊆
      PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 8 ×ˢ Ioo 0 (2*Th) := prod_mono h4to8 subset_rfl
  have hweak4 := hweak.restrict_open hdomain
    ((PParabolic.Analysis.isOpen_euclideanBall (n := n) 4).prod isOpen_Ioo)
  have hpaths4 : ∀ S : ℝ, s < S → S < 2*Th →
      PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p
        (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp) (PParabolic.euclideanBall (n := n) 4) s S u G := by
    intro S _hsS hST D hD hbD hDc hDsub a c hsa hac hcS
    exact hpaths D hD hbD hDc (hDsub.trans h4to8) a c
      (hs.1.trans hsa) hac (hcS.trans hST)
  have htraces : ∀ S : ℝ, s < S → S < 2*Th →
      ∀ E : Set (PParabolic.Space n), IsOpen E → IsCompact (closure E) →
        closure E ⊆ PParabolic.euclideanBall (n := n) 4 →
        ∀ t ∈ Ico s S,
          MemLp (fun x => u (x,t)) 2 (volume.restrict E) ∧
          Tendsto (fun τ => eLpNorm (fun x => u (x,τ)-u (x,t)) 2
            (volume.restrict E)) (𝓝[Ico s S] t) (𝓝 0) := by
    intro S hsS hST E _hE hEc hE4 t ht
    have htrace := PParabolic.Regularity.Internal.LocalEnergy.Hot.hot_source_has_bounded_energy_trace_le_source hn p hp (2*Th)
      u G hweak hnonneg htop hpaths hslice s S hs.1 hsS hST.le
    have hE8 : closure E ⊆ PParabolic.euclideanBall (n := n) 8 := by
      simpa only [PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq] using hE4.trans h4to8
    exact (PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace.Internal.l2_trace_on_compact (hu := htrace) E hEc hE8 t ht)
  obtain ⟨M,_hM0,hM⟩ :=
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.exists_ae_bound_of_memLp_top htop
  have hbounded : ∃ M : ℝ, ∀ᵐ z ∂volume.restrict
      (PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo 0 (2*Th)), 0 ≤ u z ∧ u z ≤ M := by
    refine ⟨M,?_⟩
    have hn4 := hnonneg.filter_mono (ae_mono (Measure.restrict_mono hdomain le_rfl))
    have hM4 := hM.filter_mono (ae_mono (Measure.restrict_mono hdomain le_rfl))
    filter_upwards [hn4,hM4] with z hz hMz
    exact ⟨hz,(le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hMz)⟩
  have hclock' : 2*Th ≤ s+κ*ϑ^(2-p.val)*(4:ℝ)^p.val := by
    linarith only [hclock,hs.1]
  exact happly Th s ϑ hTh hϑ hs.1 hs.2 hclock' u G hweak4 hpaths4 htraces
    hbounded b hb hplateau

/-- A finite iteration either encounters a density alternative or doubles
at every preceding index. -/
private theorem hot_finite_stopping_alternative_source (I : ℕ) (hI : 1 ≤ I)
    (C G : ℕ → Prop) (μ : ℕ → ℝ≥0∞)
    (hstep : ∀ j : ℕ, 1 ≤ j → j < I → ¬C j → ¬G j →
      2*μ j ≤ μ (j+1)) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ I ∧
      (C i ∨ G i ∨ (i=I ∧ ∀ j : ℕ, 1 ≤ j → j < I → 2*μ j ≤ μ (j+1))) := by
  classical
  by_cases hearly : ∃ i : ℕ, 1 ≤ i ∧ i < I ∧ (C i ∨ G i)
  · obtain ⟨i,hi,hiI,hstop⟩ := hearly
    exact ⟨i,hi,hiI.le,hstop.imp_right Or.inl⟩
  · refine ⟨I,hI,le_rfl,Or.inr (Or.inr ⟨rfl,?_⟩)⟩
    intro j hj hjI
    apply hstep j hj hjI
    · exact fun h => hearly ⟨j,hj,hjI,Or.inl h⟩
    · exact fun h => hearly ⟨j,hj,hjI,Or.inr h⟩

/-- Either branch plateau can be lowered to the common structural height. -/
private theorem hot_branch_plateau_merge_source {n : ℕ} (p : PParabolic.Exponent)
    (Tb Db Dc Th bb bc : ℝ) (u : PParabolic.Space n × ℝ → ℝ)
    (hDb : Tb+Db < Th) (hDc : Tb+Dc < Th)
    (hplateau :
      (∃ t ∈ Ioo 0 (Tb+Db), PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u t ∧
        ∀ᵐ x ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 4), bb ≤ u (x,t)) ∨
      (∃ t ∈ Ioo 0 (Tb+Dc), PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u t ∧
        ∀ᵐ x ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 4), bc ≤ u (x,t))) :
    ∃ t ∈ Ioo 0 Th, PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u t ∧ t ≤ Tb+max Db Dc ∧
      ∀ᵐ x ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 4), min bb bc ≤ u (x,t) := by
  rcases hplateau with ⟨t,ht,hLeb,hp⟩ | ⟨t,ht,hLeb,hp⟩
  · refine ⟨t,⟨ht.1,ht.2.trans hDb⟩,hLeb,?_,?_⟩
    · linarith only [ht.2,le_max_left Db Dc]
    · filter_upwards [hp] with x hx
      exact (min_le_left bb bc).trans hx
  · refine ⟨t,⟨ht.1,ht.2.trans hDc⟩,hLeb,?_,?_⟩
    · linarith only [ht.2,le_max_right Db Dc]
    · filter_upwards [hp] with x hx
      exact (min_le_right bb bc).trans hx

/-- The ceiling stopping index compensates the initial density loss. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Hot.hot_doubling_coefficient_source (k σ : ℝ) (hk : 1 < k) (hσ : 0 < σ) :
    let I := Nat.ceil (σ*Real.log k/Real.log 2)
    1 ≤ I ∧ ENNReal.ofReal (1/2:ℝ) ≤
      (2:ℝ≥0∞)^(I-1)*ENNReal.ofReal (k^(-σ)) := by
  let x := σ*Real.log k/Real.log 2
  let I := Nat.ceil x
  have hkpos : 0 < k := zero_lt_one.trans hk
  have hlog2 : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have hx : 0 < x := div_pos (mul_pos hσ (Real.log_pos hk)) hlog2
  have hI : 1 ≤ I := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hx).ne'
  have hceil : x ≤ (I:ℝ) := Nat.le_ceil x
  have hcast : ((I-1:ℕ):ℝ) = (I:ℝ)-1 := by
    rw [Nat.cast_sub hI,Nat.cast_one]
  have hexp : x-1 ≤ ((I-1:ℕ):ℝ) := by rw [hcast]; linarith only [hceil]
  have hpow : (2:ℝ)^(x-1) ≤ (2:ℝ)^((I-1:ℕ):ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  have hconvert : (2:ℝ)^x=k^σ := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),Real.rpow_def_of_pos hkpos]
    congr 1
    dsimp [x]
    field_simp [hlog2.ne']
  have hcancel : k^σ*k^(-σ)=1 := by
    rw [← Real.rpow_add hkpos]
    simp
  have hleft : (2:ℝ)^(x-1)*k^(-σ) = 1/2 := by
    rw [Real.rpow_sub (by norm_num : (0:ℝ)<2),hconvert,Real.rpow_one]
    calc
      k^σ/2*k^(-σ) = (k^σ*k^(-σ))/2 := by ring
      _ = 1/2 := by rw [hcancel]
  have hreal : (1/2:ℝ) ≤ (2:ℝ)^(I-1)*k^(-σ) := by
    rw [← hleft]
    simpa only [Real.rpow_natCast] using
      mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hkpos.le _)
  refine ⟨hI,?_⟩
  have h := ENNReal.ofReal_le_ofReal hreal
  simpa only [ENNReal.ofReal_mul (by positivity : (0:ℝ)≤2^(I-1)),
    ENNReal.ofReal_pow (by norm_num : (0:ℝ)≤2),ENNReal.ofReal_ofNat] using h

/-- A fivefold time budget becomes the terminal one-tenth density. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Hot.hot_terminal_mass_from_doubling_source (I : ℕ) (μ : ℕ → ℝ≥0∞)
    (a : ℝ) (V0 VI : ℝ≥0∞) (hI : 1 ≤ I)
    (hcoef : ENNReal.ofReal (1/2:ℝ) ≤ (2:ℝ≥0∞)^(I-1)*ENNReal.ofReal a)
    (hbase : ENNReal.ofReal a*V0 ≤ μ 1) (hbudget : VI ≤ 5*V0)
    (hd : ∀ j : ℕ, 1 ≤ j → j < I → 2*μ j ≤ μ (j+1)) :
    ENNReal.ofReal (1/10:ℝ)*VI ≤ μ I := by
  have hiter := PParabolic.Regularity.Internal.LocalEnergy.Hot.hot_doubling_iterate_source I μ (ENNReal.ofReal a*V0) hI hbase hd
  have hhalf : ENNReal.ofReal (1/2:ℝ)*V0 ≤ μ I := by
    calc
      ENNReal.ofReal (1/2:ℝ)*V0 ≤
          ((2:ℝ≥0∞)^(I-1)*ENNReal.ofReal a)*V0 :=
        mul_le_mul_of_nonneg_right hcoef (by positivity : (0:ℝ≥0∞)≤V0)
      _ = (2:ℝ≥0∞)^(I-1)*(ENNReal.ofReal a*V0) := by ring
      _ ≤ μ I := hiter
  calc
    ENNReal.ofReal (1/10:ℝ)*VI ≤ ENNReal.ofReal (1/10:ℝ)*(5*V0) :=
      mul_le_mul_of_nonneg_left hbudget (by positivity)
    _ = ENNReal.ofReal (1/2:ℝ)*V0 := by
      rw [← mul_assoc,show (5:ℝ≥0∞)=ENNReal.ofReal (5:ℝ) by norm_num,
        ← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤1/10)]
      norm_num
    _ ≤ μ I := hhalf

/-- The literal cylinder volume has the same time-length ratio. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Hot.hot_rectangle_volume_ratio_source {n : ℕ}
    (B : Set (PParabolic.Space n)) (t l L : ℝ) (_hL : 0 ≤ L) (hbound : l ≤ 5*L) :
    volume (B ×ˢ Ioo t (t+l)) ≤ 5*volume (B ×ˢ Ioo t (t+L)) := by
  simp only [Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ioo,add_sub_cancel_left]
  calc
    volume B*ENNReal.ofReal l ≤ volume B*ENNReal.ofReal (5*L) :=
      mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hbound) (by positivity)
    _ = 5*(volume B*ENNReal.ofReal L) := by
      rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤5)]
      norm_num
      ring

/-- Assuming the trace-ball expansion estimate `hkernel`, the source energy
data imply the same expansion on every admissible subcylinder. -/
private theorem hot_local_expansion_original_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (T α A B γ : ℝ) (hB : 0 < B)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hweak : PParabolic.IsWeakSupersolutionWith p (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 8 ×ˢ Ioo 0 T) u G)
    (hnonneg : ∀ᵐ z ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 8 ×ˢ Ioo 0 T), 0 ≤ u z)
    (htop : MemLp u ∞ (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 8 ×ˢ Ioo 0 T)))
    (hpaths : PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp)
      (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 8) 0 T u G)
    (hslice : ∀ r : ℝ, 0 < r → r < 8 → ∀ τ ∈ Ioo 0 T,
      MemLp (fun x => u (x,τ)) 2 (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 r)) ∧
      Tendsto (fun a : ℝ => eLpNorm (fun x => u (x,a)-u (x,τ)) 2
        (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 r))) (𝓝[Ioo 0 T] τ) (𝓝 0))
    (hkernel : ∀ (y : PParabolic.Space n) (r N τ : ℝ), 0 < r → 0 < N →
      PParabolic.Regularity.Internal.LocalEnergy.Hot.HasBoundedEnergyOnTraceBall hn p hp y (6*r) τ (τ+B*N^(2-p.val)*r^p.val) u G →
      ENNReal.ofReal α*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y r) ≤
        volume {x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall y r | N < u (x,τ)} →
      ∀ᵐ z ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y (3*r) ×ˢ
        Ioo (τ+A*N^(2-p.val)*r^p.val) (τ+B*N^(2-p.val)*r^p.val)), γ*N < u z) :
    ∀ (y : PParabolic.Space n) (r N τ : ℝ), 0 < r → 0 < N →
      PParabolic.Regularity.LocalEnergy.Hot.spatialBall y (6*r) ⊆ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 8 → τ ∈ Ioo 0 T →
      τ+B*N^(2-p.val)*r^p.val ≤ T →
      ENNReal.ofReal α*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y r) ≤
        volume {x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall y r | N < u (x,τ)} →
      ∀ᵐ z ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y (3*r) ×ˢ
        Ioo (τ+A*N^(2-p.val)*r^p.val) (τ+B*N^(2-p.val)*r^p.val)), γ*N < u z := by
  intro y r N τ hr hN hroom hτ hwindow hden
  have hclockpos : 0 < B*N^(2-p.val)*r^p.val := by positivity
  have hlocal := hot_source_trace_ball_source hn p hp T u G
    hweak hnonneg htop hpaths hslice y (6*r) τ
    (τ+B*N^(2-p.val)*r^p.val) hroom hτ.1
    (lt_add_of_pos_right τ hclockpos) hwindow
  exact hkernel y r N τ hr hN hlocal hden

/-- The source schedule keeps each delayed expansion's initial trace and
whole receiver inside the original open time domain. -/
private theorem hot_delayed_expansion_window_source {n : ℕ} (p : PParabolic.Exponent) (hp : 2 < p.val)
    (N ρ q q1 L C2 s0 t1 ell ellNext α A B γ T : ℝ)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hN : 0 < N) (hρ : 0 < ρ) (hC2 : 0 < C2) (hs0 : 0 < s0)
    (hq : q=N^(2-p.val)*ρ^p.val) (hqq1 : q ≤ q1) (hq1 : C2*q1=L)
    (ht1 : t1=s0+L/2) (hA : 0 < A) (hAB : A < B)
    (hC2B : 2*(3:ℝ)^p.val*B ≤ C2)
    (hnext : ellNext=ell+C2*q) (hnextT : t1+ellNext < T)
    (hsource : ∀ (x : PParabolic.Space n) (r τ : ℝ), 0 < r →
      PParabolic.Regularity.LocalEnergy.Hot.spatialBall x (6*r) ⊆ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 8 → τ ∈ Ioo 0 T →
      τ+B*N^(2-p.val)*r^p.val ≤ T →
      ENNReal.ofReal α*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x r) ≤
        volume {y ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall x r | N < u (y,τ)} →
      ∀ᵐ z ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x (3*r) ×ˢ
        Ioo (τ+A*N^(2-p.val)*r^p.val) (τ+B*N^(2-p.val)*r^p.val)), γ*N < u z) :
    A*N^(2-p.val)*(3*ρ)^p.val < t1 ∧
    t1+ell+B*N^(2-p.val)*(3*ρ)^p.val ≤ t1+ellNext ∧
    t1+ellNext < T ∧
    ∀ (x : PParabolic.Space n) (r τ : ℝ), x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 2 →
      0 < r → r ≤ 3*ρ → PParabolic.Regularity.LocalEnergy.Hot.spatialBall x (6*r) ⊆ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 8 →
      PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u τ →
      ENNReal.ofReal α*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x r) <
        volume {y ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall x r | N < u (y,τ)} →
      Ioo (τ+A*(N^(2-p.val)*r^p.val)) (τ+B*(N^(2-p.val)*r^p.val)) ⊆
        Ioo t1 (t1+ell+B*(N^(2-p.val)*(3*ρ)^p.val)) →
      ∀ᵐ z ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x (3*r) ×ˢ
        Ioo (τ+A*(N^(2-p.val)*r^p.val)) (τ+B*(N^(2-p.val)*r^p.val))), γ*N < u z := by
  have hB : 0 < B := hA.trans hAB
  have hqpos : 0 < q := by rw [hq]; positivity
  have hq1pos : 0 < q1 := hqpos.trans_le hqq1
  have h3 : 0 < (3:ℝ)^p.val := Real.rpow_pos_of_pos (by norm_num) _
  have hscale : N^(2-p.val)*(3*ρ)^p.val=(3:ℝ)^p.val*q := by
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤3) hρ.le,hq]
    ring
  have hBhalf : B*(3:ℝ)^p.val*q ≤ L/2 := by
    have hcoef : B*(3:ℝ)^p.val ≤ C2/2 := by linarith only [hC2B]
    calc
      B*(3:ℝ)^p.val*q ≤ (C2/2)*q := mul_le_mul_of_nonneg_right hcoef hqpos.le
      _ ≤ (C2/2)*q1 := mul_le_mul_of_nonneg_left hqq1 (by positivity)
      _ = L/2 := by rw [div_mul_eq_mul_div,hq1]
  have hAhalf : A*(3:ℝ)^p.val*q < L/2 :=
    (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hAB h3) hqpos).trans_le hBhalf
  have hstart : A*N^(2-p.val)*(3*ρ)^p.val < t1 := by
    rw [mul_assoc,hscale,← mul_assoc,ht1]
    linarith only [hAhalf,hs0]
  have hfuture : t1+ell+B*N^(2-p.val)*(3*ρ)^p.val ≤ t1+ellNext := by
    rw [mul_assoc,hscale,← mul_assoc,hnext]
    have hcoef : B*(3:ℝ)^p.val ≤ C2 := by linarith only [hC2B,hC2]
    have hmul := mul_le_mul_of_nonneg_right hcoef hqpos.le
    linarith only [hmul]
  refine ⟨hstart,hfuture,hnextT,?_⟩
  intro x r τ _hx hr hrρ hspace _hLeb hden hsubset
  have hqradpos : 0 < N^(2-p.val)*r^p.val := by positivity
  have hqrad : N^(2-p.val)*r^p.val ≤ N^(2-p.val)*(3*ρ)^p.val :=
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hr.le hrρ (by linarith only [hp]))
      (Real.rpow_nonneg hN.le _)
  have hArad : A*(N^(2-p.val)*r^p.val) < t1 := by
    have hm := mul_le_mul_of_nonneg_left hqrad hA.le
    have hs : A*(N^(2-p.val)*(3*ρ)^p.val) < t1 := by
      simpa only [mul_assoc] using hstart
    exact hm.trans_lt hs
  have hends : τ+A*(N^(2-p.val)*r^p.val) < τ+B*(N^(2-p.val)*r^p.val) := by
    nlinarith only [hAB,hqradpos]
  have hbnd := (Ioo_subset_Ioo_iff hends).mp hsubset
  have hτpos : 0 < τ := by linarith only [hbnd.1,hArad]
  have hend : τ+B*N^(2-p.val)*r^p.val < T := by
    have hfuture' : t1+ell+B*(N^(2-p.val)*(3*ρ)^p.val) ≤ t1+ellNext := by
      simpa only [mul_assoc] using hfuture
    have h := hbnd.2.trans hfuture'
    have h' := h.trans_lt hnextT
    simpa only [mul_assoc] using h'
  have hτT : τ < T := by
    have hBq : 0 < B*N^(2-p.val)*r^p.val := by positivity
    linarith only [hend,hBq]
  simpa only [mul_assoc] using hsource x r τ hr hspace ⟨hτpos,hτT⟩ hend.le hden.le

/-- The stopping index supplies both source lower bounds before propagation. -/
private theorem hot_iteration_level_radius_lower_source
    (p k K C2 C6 σ c ρ1 : ℝ) (i : ℕ)
    (hp : 2 < p) (hk : 1 < k) (hK : 2 ≤ K) (hC2 : 0 < C2)
    (hc : 0 < c) (hσpos : 0 < σ)
    (hC6 : C6 = (2*p-1+Real.log (2*K^(p-2))/Real.log 2)/p)
    (hρ1 : ρ1 = (c/C2)^(1/p)*k^(-((2*p-1)*σ)/p))
    (hi : i ≤ Nat.ceil (σ*Real.log k/Real.log 2)) :
    k^(1-σ*Real.log K/Real.log 2) ≤ PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationLevel k K i ∧
      (c/C2)^(1/p)*k^(-σ*C6) ≤ PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationRadius p ρ1 K i := by
  have hkpos : 0 < k := by linarith
  have hKpos : 0 < K := by linarith
  have hp0 : 0 < p := by linarith
  have hlog2 : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have hlog2ne : Real.log (2:ℝ) ≠ 0 := hlog2.ne'
  have hlogk : 0 < Real.log k := Real.log_pos hk
  have hlogK : 0 < Real.log K := Real.log_pos (by linarith)
  let x : ℝ := σ*Real.log k/Real.log 2
  have hx : 0 < x := div_pos (mul_pos hσpos hlogk) hlog2
  have hceil : (Nat.ceil x : ℝ) < x+1 := Nat.ceil_lt_add_one hx.le
  have hiCast : (i:ℝ) ≤ Nat.ceil x := by
    exact_mod_cast (show i ≤ Nat.ceil x by simpa [x] using hi)
  have hiexp : -x ≤ 1-(i:ℝ) := by linarith
  have hKpow : K^(-x) ≤ K^(1-(i:ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) hiexp
  have hKconvert : K^(-x) = k^(-σ*Real.log K/Real.log 2) := by
    rw [Real.rpow_def_of_pos hKpos, Real.rpow_def_of_pos hkpos]
    congr 1
    dsimp [x]
    field_simp [hlog2ne]
  have hlevel : k^(1-σ*Real.log K/Real.log 2) ≤ PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationLevel k K i := by
    rw [PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationLevel]
    calc
      k^(1-σ*Real.log K/Real.log 2) = k*K^(-x) := by
        rw [show 1-σ*Real.log K/Real.log 2 = 1+(-σ*Real.log K/Real.log 2) by ring,
          Real.rpow_add hkpos, Real.rpow_one, ← hKconvert]
      _ ≤ k*K^(1-(i:ℝ)) := mul_le_mul_of_nonneg_left hKpow hkpos.le
  let a : ℝ := (c/C2)^(1/p)
  let B : ℝ := 2*K^(p-2)
  have ha : 0 < a := by
    dsimp [a]
    exact Real.rpow_pos_of_pos (div_pos hc hC2) _
  have hB : 1 < B := by
    dsimp [B]
    have hKgt : 1 < K := by linarith
    have hpow : 1 < K^(p-2) := Real.one_lt_rpow hKgt (by linarith)
    nlinarith
  have hBexp : -x/p ≤ (1-(i:ℝ))/p := by
    exact div_le_div_of_nonneg_right hiexp (le_of_lt hp0)
  have hBpow : B^(-x/p) ≤ B^((1-(i:ℝ))/p) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) hBexp
  have hlogB : Real.log B = Real.log 2+(p-2)*Real.log K := by
    dsimp [B]
    rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (ne_of_gt (Real.rpow_pos_of_pos hKpos _)),
      Real.log_rpow hKpos]
  have hradconvert : k^(-σ*C6) =
      k^(-σ*(2*p-1)/p)*B^(-x/p) := by
    rw [Real.rpow_def_of_pos hkpos,
      Real.rpow_def_of_pos hkpos, Real.rpow_def_of_pos (by linarith : 0 < B),
      ← Real.exp_add]
    congr 1
    rw [hC6, hlogB]
    dsimp [x]
    field_simp [hlog2ne, hp0.ne']
    ring
  have hrad : a*k^(-σ*C6) ≤ PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationRadius p ρ1 K i := by
    rw [PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationRadius, hρ1]
    have hbaseexp : -((2*p-1)*σ)/p = -σ*(2*p-1)/p := by ring
    rw [hbaseexp]
    calc
      a*k^(-σ*C6) = a*k^(-σ*(2*p-1)/p)*B^(-x/p) := by rw [hradconvert]; ring
      _ ≤ a*k^(-σ*(2*p-1)/p)*B^((1-(i:ℝ))/p) :=
        mul_le_mul_of_nonneg_left hBpow (by positivity)
  exact ⟨hlevel,hrad⟩

/-- A charged source cylinder produces a seed slice and its propagated
plateau, retaining the structural arrival-time bound. -/
private theorem hot_concentrated_stage_application_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val)
    (N ρ δeff t1 ell Tb Th θ cδ H0 Dc : ℝ)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hN : 0 < N) (hρ : 0 < ρ) (hρ20 : ρ ≤ 1/20)
    (hδ : 0 < δeff) (hδ1 : δeff < 1) (ht1 : 0 < t1) (hell : 0 < ell)
    (hstage : t1+ell ≤ Tb) (hDc : 0 < Dc) (horizon : Tb+Dc < 2*Th)
    (hweak : PParabolic.IsWeakSupersolutionWith p (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 8 ×ˢ Ioo 0 (2*Th)) u G)
    (htrace : ∀ a b : ℝ, 0 < a → a < b → b < 2*Th →
      PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p a b u G)
    (hcon : ∃ (y : PParabolic.Space n) (t : ℝ) (w : PParabolic.Space n × ℝ),
      w ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 2 ×ˢ Ioo t1 (t1+ell) ∧
      max (PParabolic.spatialLength (y-w.1)) (N^((p.val-2)/p.val)*|t-w.2|^(1/p.val)) < 6*ρ ∧
      ENNReal.ofReal δeff*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y ρ ×ˢ
        Ioo (t-N^(2-p.val)*ρ^p.val) (t+N^(2-p.val)*ρ^p.val)) ≤
      volume (((PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 2 ×ˢ Ioo t1 (t1+ell)) ∩ {z | N < u z}) ∩
        (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y ρ ×ˢ Ioo (t-N^(2-p.val)*ρ^p.val) (t+N^(2-p.val)*ρ^p.val))))
    (hprop : ∀ (y : PParabolic.Space n) (τ : ℝ), y ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 3 →
      PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p τ (τ+Dc) u G →
      ENNReal.ofReal δeff*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y ρ) ≤
        volume {x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall y ρ | N < u (x,τ)} →
      ∃ t : ℝ, PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u t ∧ τ < t ∧ t < τ+Dc ∧
        ∀ᵐ x ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 4),
          cδ*N*ρ^θ ≤ u (x,t) ∧ cδ*H0 ≤ u (x,t)) :
    ∃ (y : PParabolic.Space n) (τ : ℝ), y ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 3 ∧
      τ ∈ Ioo t1 (t1+ell) ∧ PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u τ ∧
      ENNReal.ofReal δeff*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y ρ) ≤
        volume {x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall y ρ | N < u (x,τ)} ∧
      ∃ t ∈ Ioo 0 (Tb+Dc), PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u t ∧
        ∀ᵐ x ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 4), cδ*H0 ≤ u (x,t) := by
  obtain ⟨y,t,w,hw,hdist,hcharge⟩ := hcon
  have hρ16 : ρ ≤ 1/16 := hρ20.trans (by norm_num)
  have hy3 : y ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 3 := by
    have hw2 : PParabolic.spatialLength w.1 < 2 := by
      simpa only [PParabolic.Regularity.LocalEnergy.Hot.spatialBall,sub_zero,Set.mem_ofPred_eq] using hw.1
    have hyw : PParabolic.spatialLength (y-w.1) < 6*ρ := (le_max_left _ _).trans_lt hdist
    have htri : PParabolic.spatialLength y ≤ PParabolic.spatialLength (y-w.1)+PParabolic.spatialLength w.1 := by
      have h := norm_add_le ((PParabolic.HilbertVec.ofVecL n) (y-w.1)) ((PParabolic.HilbertVec.ofVecL n) w.1)
      rw [← map_add,sub_add_cancel] at h
      simpa only [PParabolic.Analysis.spatialLength_eq_norm,PParabolic.HilbertVec.ofVecL_apply] using h
    change PParabolic.spatialLength (y-0) < 3
    rw [sub_zero]
    linarith only [hw2,hyw,htri,hρ20]
  let P := PParabolic.Regularity.LocalEnergy.Hot.spatialBall y ρ ×ˢ Ioo (t-N^(2-p.val)*ρ^p.val) (t+N^(2-p.val)*ρ^p.val)
  let Q := PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2 ×ˢ Ioo t1 (t1+ell)
  have hset : (Q ∩ {z | N < u z}) ∩ P = P ∩ Q ∩ {z | N < u z} := by
    ext z
    simp only [Set.mem_inter_iff]
    tauto
  have hcharge' : ENNReal.ofReal δeff*volume P ≤ volume (P ∩ Q ∩ {z | N < u z}) := by
    rw [← hset]
    exact hcharge
  have hroom : PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 8 ×ˢ Ioo t1 (t1+ell+0) ⊆
      PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 8 ×ˢ Ioo 0 (2*Th) := by
    rintro z ⟨hx,ht⟩
    have htEnd : z.2 < 2*Th := by linarith only [ht.2,hstage,horizon,hDc]
    exact ⟨hx,ht1.trans ht.1,htEnd⟩
  obtain ⟨τ,hτ,hLeb,hseed⟩ := hot_seed_slice_from_stopping_box_source
    p hp N δeff t1 ell 0 hN hδ hδ1 hell (by norm_num)
    (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 8 ×ˢ Ioo 0 (2*Th)) ((PParabolic.Regularity.Internal.LocalEnergy.Hot.isOpen_spatialBall _ _).prod isOpen_Ioo)
    hroom u G hweak y ρ t hy3 hρ hρ16 hcharge'
  have hτpos : 0 < τ := ht1.trans hτ.2.1
  have hτTb : τ < Tb := hτ.2.2.trans_le hstage
  have htrace' := htrace τ (τ+Dc) hτpos (lt_add_of_pos_right τ hDc) (by
    linarith only [hτTb,horizon])
  obtain ⟨t',hLebt,hτt,htEnd,hplateau⟩ := hprop y τ hy3 htrace' hseed
  refine ⟨y,τ,hy3,hτ.2,hLeb,hseed,t',⟨hτpos.trans hτt,?_⟩,hLebt,?_⟩
  · linarith only [htEnd,hτTb]
  · filter_upwards [hplateau] with x hx
    exact hx.2

/-- A global source rectangle with positive density has an original
Lebesgue-time spatial seed at the same non-strict density. -/
private theorem hot_rectangle_good_slice_source {n : ℕ} (p : PParabolic.Exponent)
    (N β t0 T0 : ℝ) (hβ : 0 < β) (hT0 : 0 < T0)
    (U : Set (PParabolic.Space n × ℝ))
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.IsWeakSupersolutionWith p U u G)
    (hroom : PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 8 ×ˢ Ioo t0 (t0+T0) ⊆ U)
    (hcharge : ENNReal.ofReal β*volume
        (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2 ×ˢ Ioo t0 (t0+T0)) ≤
      volume ((PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 2 ×ˢ Ioo t0 (t0+T0)) ∩ {z | N < u z})) :
    ∃ τ ∈ Ioo t0 (t0+T0), PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u τ ∧
      ENNReal.ofReal β*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2) ≤
        volume {x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 2 | N < u (x,τ)} := by
  let B := PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2
  let J := Ioo t0 (t0+T0)
  let S := (B ×ˢ J) ∩ {z | N < u z}
  let m : ℝ → ℝ := fun t => (volume {x | (x,t) ∈ S}).toReal
  have hBfinite : volume B ≠ ∞ := by
    simpa only [B,PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq] using (PParabolic.Analysis.isBounded_euclideanBall (n := n) 2).measure_lt_top.ne
  have hJfinite : volume J ≠ ∞ := (Metric.isBounded_Ioo _ _).measure_lt_top.ne
  have hQfinite : volume (B ×ˢ J) ≠ ∞ := by
    rw [Measure.volume_eq_prod,Measure.prod_prod]
    exact ENNReal.mul_ne_top hBfinite hJfinite
  have hSU : S ⊆ U := by
    rintro z ⟨⟨hx,ht⟩,_hlevel⟩
    exact hroom ⟨PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_mono _ (by norm_num : (2:ℝ)≤8) hx,ht⟩
  have hlevel : NullMeasurableSet {z | N < u z} (volume.restrict U) :=
    nullMeasurableSet_lt aemeasurable_const hu.1.1.aemeasurable
  have hS : NullMeasurableSet S volume :=
    (nullMeasurableSet_restrict_of_subset hSU).mp
      (((PParabolic.Regularity.Internal.LocalEnergy.Hot.isOpen_spatialBall _ _).measurableSet.prod measurableSet_Ioo).nullMeasurableSet.inter hlevel)
  have hSprod : NullMeasurableSet S
      ((volume : Measure (PParabolic.Space n)).prod (volume : Measure ℝ)) := by
    simpa only [← Measure.volume_eq_prod] using hS
  have hSsub : S ⊆ B ×ˢ univ := fun _ hz => ⟨hz.1.1,mem_univ _⟩
  obtain ⟨_hsm,hmInt,hmMass⟩ := PParabolic.Regularity.Internal.LocalEnergy.Hot.finite_slice_mass_real_fubini volume S hSprod B hBfinite
    hSsub J measurableSet_Ioo hJfinite
  have htime : S ∩ (univ ×ˢ J) = S := by
    apply inter_eq_left.mpr
    exact fun _ hz => ⟨mem_univ _,hz.1.2⟩
  rw [← Measure.volume_eq_prod,htime] at hmMass
  have hSfinite : volume S ≠ ∞ := ne_top_of_le_ne_top hQfinite
    (measure_mono (inter_subset_left : S ⊆ B ×ˢ J))
  have hrealCharge : β*(volume B).toReal*(volume J).toReal ≤ ∫ t in J, m t := by
    rw [show (∫ t in J,m t) = (volume S).toReal from hmMass]
    have hc := (ENNReal.toReal_le_toReal
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hQfinite) hSfinite).mpr hcharge
    simpa only [Measure.volume_eq_prod,Measure.prod_prod,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hβ.le,mul_assoc] using hc
  have hJpos : 0 < volume J := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (by linarith only [hT0])
  have hBpos : 0 < volume B := by
    apply Measure.measure_pos_of_nonempty_interior
    refine ⟨(0 : PParabolic.Space n),?_⟩
    rw [interior_eq_iff_isOpen.mpr (PParabolic.Regularity.Internal.LocalEnergy.Hot.isOpen_spatialBall _ _)]
    change PParabolic.spatialLength (0-0 : PParabolic.Space n) < 2
    norm_num [PParabolic.spatialLength]
  have hα : 0 < β*(volume B).toReal :=
    mul_pos hβ (ENNReal.toReal_pos hBpos.ne' hBfinite)
  have hzero : ∀ t ∉ J,m t=0 := by
    intro t ht
    have hsection : {x | (x,t) ∈ S} = ∅ := by
      ext x
      simp only [S,Set.mem_inter_iff,Set.mem_prod,ht,and_false,false_and,Set.mem_empty_iff_false,Set.mem_ofPred_eq]
    simp only [m,hsection,measure_empty,ENNReal.toReal_zero]
  have hLeb := PParabolic.Regularity.Internal.LocalEnergy.Hot.raw_ae_isLebesgueTime p hu.1 hroom
  obtain ⟨τ,hτ,hLebτ,hden⟩ := positive_measure_good_nonstrict_density
    measurableSet_Ioo hJfinite hJpos m (β*(volume B).toReal) hα
    (PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u) hmInt hzero
    (by filter_upwards [hLeb] with t ht; exact fun _ => ht) hrealCharge
  have hsliceFinite : volume {x | (x,τ) ∈ S} ≠ ∞ :=
    ne_top_of_le_ne_top hBfinite (measure_mono (fun _ hx => hx.1.1))
  have hden' : ENNReal.ofReal β*volume B ≤ volume {x | (x,τ) ∈ S} := by
    apply (ENNReal.toReal_le_toReal
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBfinite) hsliceFinite).mp
    simpa only [m,ENNReal.toReal_mul,ENNReal.toReal_ofReal hβ.le] using hden
  have hτJ : τ ∈ J := hτ.1
  refine ⟨τ,hτJ,hLebτ,?_⟩
  simpa only [S,Set.mem_inter_iff,Set.mem_prod,hτJ,and_true,Set.mem_ofPred_eq] using hden'

/-- The common choice of sigma leaves a positive iteration level exponent. -/
private theorem hot_level_exponent_positive_source (D θ C6 σ : ℝ)
    (hD : 0 < D) (hθ : 0 < θ) (hC6 : 0 < C6)
    (hσeq : σ=1/(2*(D+θ*C6))) : 0 < 1-σ*D := by
  have hden : 0 < D+θ*C6 := by positivity
  have hσ : 0 < σ := by rw [hσeq]; positivity
  have hsum : σ*(D+θ*C6)=1/2 := by
    rw [hσeq]
    field_simp [hden.ne']
  have hnonneg : 0 ≤ σ*(θ*C6) := by positivity
  nlinarith only [hsum,hnonneg]

/-- Assuming the weak supersolution `hweak`, energy traces `htrace`, initial
density `hseed`, and one-step persistence estimate `hstep`, a centered
beta-density source seed reaches a radius-4 plateau at a good time in the
one-step output interval. -/
private theorem hot_centered_seed_plateau_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val)
    (β Tβ μhat N s Tb Db Th : ℝ) (u : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hTβ : 0 < Tβ) (hμhat : 0 < μhat) (hN : 1 ≤ N)
    (hs : s ∈ Ioo 0 Tb) (hDb : 0 < Db) (hbudget : Tβ*(2:ℝ)^p.val ≤ Db)
    (horizon : Tb+Db < 2*Th)
    (hweak : PParabolic.IsWeakSupersolutionWith p (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 8 ×ˢ Ioo 0 (2*Th)) u G)
    (htrace : ∀ a b : ℝ, 0 < a → a < b → b < 2*Th →
      PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p a b u G)
    (hseed : ENNReal.ofReal β*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2) ≤
      volume {x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 2 | N < u (x,s)})
    (hstep : ∀ (s' T' N' : ℝ), 0 < N' → s' < T' →
      PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p s' T' u G →
      s'+Tβ*N'^(2-p.val)*(2:ℝ)^p.val ≤ T' →
      ENNReal.ofReal β*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2) ≤
        volume {x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 2 | N' < u (x,s')} →
      ∀ t ∈ Ioo (s'+Tβ*N'^(2-p.val)*(2:ℝ)^p.val/2)
          (s'+Tβ*N'^(2-p.val)*(2:ℝ)^p.val),
        ∀ᵐ x ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 4), μhat*N' < u (x,t)) :
    ∃ t ∈ Ioo 0 (Tb+Db), PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u t ∧
      ∀ᵐ x ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 4), μhat ≤ u (x,t) := by
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  let d := Tβ*N^(2-p.val)*(2:ℝ)^p.val
  have hd : 0 < d := by dsimp [d]; positivity
  have hNp : N^(2-p.val) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hN (by linarith only [hp])
  have hdDb : d ≤ Db := by
    calc
      d = (Tβ*(2:ℝ)^p.val)*N^(2-p.val) := by dsimp [d]; ring
      _ ≤ (Tβ*(2:ℝ)^p.val)*1 := mul_le_mul_of_nonneg_left hNp (by positivity)
      _ ≤ Db := by simpa only [mul_one] using hbudget
  have hsDb : s+Db < 2*Th := by linarith only [hs.2,horizon]
  have htrace' := htrace s (s+Db) hs.1 (lt_add_of_pos_right s hDb) hsDb
  have hwindow : s+Tβ*N^(2-p.val)*(2:ℝ)^p.val ≤ s+Db := by
    change s+d ≤ s+Db
    linarith only [hdDb]
  have hevery := hstep s (s+Db) N hNpos (lt_add_of_pos_right s hDb) htrace' hwindow hseed
  let J := Ioo (s+d/2) (s+d)
  have hJsub : J ⊆ Ioo 0 (2*Th) := by
    intro t ht
    change s+d/2 < t ∧ t < s+d at ht
    constructor <;> linarith only [ht.1,ht.2,hs.1,hd,hdDb,hsDb]
  have hgood : ∀ᵐ t ∂volume.restrict J, PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u t :=
    ae_restrict_of_ae_restrict_of_subset hJsub
      (PParabolic.Regularity.Internal.LocalEnergy.Hot.raw_ae_isLebesgueTime p hweak.1 subset_rfl)
  have hJne : volume J ≠ 0 := by
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (by linarith only [hd])).ne'
  obtain ⟨t,ht,hLeb⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hJne hgood
  have horder := hevery t ht
  refine ⟨t,⟨(hJsub ht).1,?_⟩,hLeb,?_⟩
  · change t < Tb+Db
    have htEnd : t < s+d := ht.2
    linarith only [htEnd,hs.2,hdDb]
  · have hμN : μhat ≤ μhat*N := by nlinarith only [hμhat,hN]
    filter_upwards [horder] with x hx
    exact hμN.trans hx.le

private theorem hot_density_trichotomy_null_source {n : ℕ} (hn : 2 ≤ n)
    (p ζ ρ δ : ℝ) (hp : 2 < p) (hζ : 0 < ζ) (hρ : 0 < ρ)
    (hδ : 0 < δ) (hδ1 : δ < 1)
    (hδsmall : δ ≤ (32*((2:ℝ)^((n:ℝ)+p)*(2:ℝ)^((n:ℝ)+1)))⁻¹)
    (x0 : PParabolic.HilbertVec n) (R0 t0 T0 : ℝ) (hR : 0 < R0) (hT : 0 < T0)
    (hρbound : ρ ≤ min R0 (ζ^((p-2)/p)*T0^(1/p))/20)
    (E : Set (PParabolic.HilbertVec n × ℝ)) (hE : NullMeasurableSet E volume)
    (hEQ : E ⊆ PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0) :
    (32:ℝ≥0∞)*volume E ≤
        volume (PParabolic.Regularity.Internal.Selection.Hot.stoppingSet p ζ ρ δ (PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0) E) ∨
      (∃ z w : PParabolic.HilbertVec n × ℝ, w ∈ PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0 ∧
        PParabolic.Regularity.Internal.Selection.Hot.anisotropicDistance p ζ z w < 6*ρ ∧
        ENNReal.ofReal
          (min ((7:ℝ)^(-((n:ℝ)+p))*(8:ℝ)^(-((n:ℝ)+p)))
            ((2:ℝ)^(-(n:ℝ)-1)*(60:ℝ)^(-((n:ℝ)+p)))*δ) *
          volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z ρ) ≤ volume (E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z ρ)) ∨
      (PParabolic.Regularity.Internal.Selection.Hot.stoppingSet p ζ ρ δ (PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0) E =
          PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0 ∧
        ENNReal.ofReal ((15:ℝ)^(-((n:ℝ)+p))*δ) *
          volume (PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0) ≤ volume E) := by
  let Q := PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0
  let F := Q ∩ toMeasurable volume E
  have hQ : MeasurableSet Q := Metric.isOpen_ball.measurableSet.prod measurableSet_Ioo
  have hF : MeasurableSet F := hQ.inter (measurableSet_toMeasurable _ _)
  have hFQ : F ⊆ PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0 := inter_subset_left
  have hFE : F =ᵐ[volume] E := by
    filter_upwards [hE.toMeasurable_ae_eq] with z hz
    change (Q z ∧ toMeasurable volume E z) = E z
    rw [hz]
    exact propext ⟨And.right,fun he => ⟨hEQ he,he⟩⟩
  have hMass : volume F = volume E := measure_congr hFE
  have hMassInter (S : Set (PParabolic.HilbertVec n × ℝ)) : volume (F ∩ S) = volume (E ∩ S) := by
    apply measure_congr
    filter_upwards [hFE] with z hz
    change (F z ∧ S z) = (E z ∧ S z)
    rw [hz]
  have hD : PParabolic.Regularity.Internal.Selection.Hot.stoppingSet p ζ ρ δ (PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0) F =
      PParabolic.Regularity.Internal.Selection.Hot.stoppingSet p ζ ρ δ (PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0) E := by
    simp only [PParabolic.Regularity.Internal.Selection.Hot.stoppingSet,hMassInter]
  have htri := hot_density_trichotomy_source hn p ζ ρ δ hp hζ hρ hδ hδ1 hδsmall
    x0 R0 t0 T0 hR hT hρbound F hF hFQ
  simpa only [hMass,hMassInter,hD] using htri

/-- The stopping trichotomy transports from the Hilbert carrier to the
coordinate-space source cylinders without changing volume. -/
private theorem hot_coordinate_stopping_trichotomy_source {n : ℕ} (hn : 2 ≤ n)
    (p ζ ρ δ t0 T0 : ℝ) (hp : 2 < p) (hζ : 0 < ζ) (hρ : 0 < ρ)
    (hδ : 0 < δ) (hδ1 : δ < 1)
    (hδsmall : δ ≤ (32*((2:ℝ)^((n:ℝ)+p)*(2:ℝ)^((n:ℝ)+1)))⁻¹)
    (hT : 0 < T0) (hρbound : ρ ≤ min 2 (ζ^((p-2)/p)*T0^(1/p))/20)
    (E : Set (PParabolic.Space n × ℝ)) (hE : NullMeasurableSet E volume)
    (hEQ : E ⊆ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 2 ×ˢ Ioo t0 (t0+T0)) :
    let Q := PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2 ×ˢ Ioo t0 (t0+T0)
    let D := Q ∩ ⋃ z ∈ Q, ⋃ r ∈ Ioo 0 ρ,
      ⋃ (_ : ENNReal.ofReal δ*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall z.1 r ×ˢ
        Ioo (z.2-ζ^(2-p)*r^p) (z.2+ζ^(2-p)*r^p)) <
        volume (E ∩ (PParabolic.Regularity.LocalEnergy.Hot.spatialBall z.1 (3*r) ×ˢ
          Ioo (z.2-ζ^(2-p)*(3*r)^p) (z.2+ζ^(2-p)*(3*r)^p)))),
        PParabolic.Regularity.LocalEnergy.Hot.spatialBall z.1 (3*r) ×ˢ
          Ioo (z.2-ζ^(2-p)*(3*r)^p) (z.2+ζ^(2-p)*(3*r)^p)
    (32:ℝ≥0∞)*volume E ≤ volume D ∨
    (∃ (y : PParabolic.Space n) (t : ℝ) (w : PParabolic.Space n × ℝ), w ∈ Q ∧
      max (PParabolic.spatialLength (y-w.1)) (ζ^((p-2)/p)*|t-w.2|^(1/p)) < 6*ρ ∧
      ENNReal.ofReal
        (min ((7:ℝ)^(-((n:ℝ)+p))*(8:ℝ)^(-((n:ℝ)+p)))
          ((2:ℝ)^(-(n:ℝ)-1)*(60:ℝ)^(-((n:ℝ)+p)))*δ)*
        volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y ρ ×ˢ Ioo (t-ζ^(2-p)*ρ^p) (t+ζ^(2-p)*ρ^p)) ≤
        volume (E ∩ (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y ρ ×ˢ Ioo (t-ζ^(2-p)*ρ^p) (t+ζ^(2-p)*ρ^p)))) ∨
    (D=Q ∧ ENNReal.ofReal ((15:ℝ)^(-((n:ℝ)+p))*δ)*volume Q ≤ volume E) := by
  let Q := PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2 ×ˢ Ioo t0 (t0+T0)
  let P : (PParabolic.Space n × ℝ) → ℝ → Set (PParabolic.Space n × ℝ) := fun z r =>
    PParabolic.Regularity.LocalEnergy.Hot.spatialBall z.1 r ×ˢ Ioo (z.2-ζ^(2-p)*r^p) (z.2+ζ^(2-p)*r^p)
  let D := Q ∩ ⋃ z ∈ Q, ⋃ r ∈ Ioo 0 ρ,
    ⋃ (_ : ENNReal.ofReal δ*volume (P z r) < volume (E ∩ P z (3*r))), P z (3*r)
  let inv : PParabolic.HilbertVec n × ℝ → PParabolic.Space n × ℝ := fun z => (z.1.toVec,z.2)
  let f : PParabolic.Space n × ℝ → PParabolic.HilbertVec n × ℝ := fun z => (PParabolic.HilbertVec.ofVec z.1,z.2)
  have hinvf (z : PParabolic.Space n × ℝ) : inv (f z)=z := by
    simp only [inv,f,PParabolic.HilbertVec.toVec_ofVec,Prod.mk.eta]
  have hInv : MeasurePreserving inv (volume : Measure (PParabolic.HilbertVec n × ℝ)) volume := by
    have hspatial : MeasurePreserving (PParabolic.HilbertVec.toVec : PParabolic.HilbertVec n → PParabolic.Space n) volume volume :=
      PiLp.volume_preserving_ofLp (Fin n)
    have hprod := hspatial.prod (MeasurePreserving.id (volume : Measure ℝ))
    change MeasurePreserving (Prod.map PParabolic.HilbertVec.toVec id)
      ((volume : Measure (PParabolic.HilbertVec n)).prod (volume : Measure ℝ))
      ((volume : Measure (PParabolic.Space n)).prod (volume : Measure ℝ))
    exact hprod
  have hdist (x y : PParabolic.HilbertVec n) : PParabolic.spatialLength (x.toVec-y.toVec)=dist x y := by
    rw [PParabolic.Analysis.spatialLength_eq_norm,dist_eq_norm]
    congr 1
  have hQpre : inv ⁻¹' Q = PParabolic.Regularity.Internal.Selection.Hot.baseCylinder (0 : PParabolic.HilbertVec n) 2 t0 T0 := by
    ext z
    change (PParabolic.spatialLength (z.1.toVec-0) < 2 ∧ z.2 ∈ Ioo t0 (t0+T0)) ↔
      (dist z.1 0 < 2 ∧ z.2 ∈ Ioo t0 (t0+T0))
    rw [show (0 : PParabolic.Space n)=(0 : PParabolic.HilbertVec n).toVec by rfl,hdist]
  have hPpre (z : PParabolic.HilbertVec n × ℝ) (r : ℝ) :
      inv ⁻¹' P (inv z) r = PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z r := by
    ext w
    change (PParabolic.spatialLength (w.1.toVec-z.1.toVec) < r ∧
      w.2 ∈ Ioo (z.2-ζ^(2-p)*r^p) (z.2+ζ^(2-p)*r^p)) ↔
      (dist w.1 z.1 < r ∧ w.2 ∈ Ioo (z.2-ζ^(2-p)*r^p) (z.2+ζ^(2-p)*r^p))
    rw [hdist]
  have hPopen (z : PParabolic.Space n × ℝ) (r : ℝ) : IsOpen (P z r) :=
    (PParabolic.Regularity.Internal.LocalEnergy.Hot.isOpen_spatialBall _ _).prod isOpen_Ioo
  let EH := inv ⁻¹' E
  have hEH : NullMeasurableSet EH volume := hE.preimage hInv.quasiMeasurePreserving
  have hEHQ : EH ⊆ PParabolic.Regularity.Internal.Selection.Hot.baseCylinder (0 : PParabolic.HilbertVec n) 2 t0 T0 := by
    rw [← hQpre]
    exact preimage_mono hEQ
  have hMass : volume EH=volume E := hInv.measure_preimage hE
  have hMassQ : volume (PParabolic.Regularity.Internal.Selection.Hot.baseCylinder (0 : PParabolic.HilbertVec n) 2 t0 T0)=volume Q := by
    rw [← hQpre]
    exact hInv.measure_preimage
      (((PParabolic.Regularity.Internal.LocalEnergy.Hot.isOpen_spatialBall _ _).prod isOpen_Ioo).measurableSet.nullMeasurableSet)
  have hMassP (z : PParabolic.HilbertVec n × ℝ) (r : ℝ) :
      volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z r)=volume (P (inv z) r) := by
    rw [← hPpre]
    exact hInv.measure_preimage (hPopen _ _).measurableSet.nullMeasurableSet
  have hMassEP (z : PParabolic.HilbertVec n × ℝ) (r : ℝ) :
      volume (EH ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z r)=volume (E ∩ P (inv z) r) := by
    rw [← hPpre]
    change volume (inv ⁻¹' (E ∩ P (inv z) r))=_
    exact hInv.measure_preimage (hE.inter (hPopen _ _).measurableSet.nullMeasurableSet)
  let DH := PParabolic.Regularity.Internal.Selection.Hot.stoppingSet p ζ ρ δ (PParabolic.Regularity.Internal.Selection.Hot.baseCylinder (0 : PParabolic.HilbertVec n) 2 t0 T0) EH
  have hDpre : inv ⁻¹' D = DH := by
    ext w
    change (inv w ∈ Q ∧ inv w ∈ _) ↔
      (w ∈ PParabolic.Regularity.Internal.Selection.Hot.baseCylinder (0 : PParabolic.HilbertVec n) 2 t0 T0 ∧ w ∈ _)
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨hw,z,hz,r,hr,hqual,hwP⟩
      refine ⟨by rw [← hQpre]; exact hw,f z,?_,r,hr.1,hr.2,?_,?_⟩
      · rw [← hQpre]
        simpa only [Set.mem_preimage,hinvf] using hz
      · rw [hMassP,hMassEP,hinvf]
        exact hqual
      · rw [← hPpre]
        simpa only [Set.mem_preimage,hinvf] using hwP
    · rintro ⟨hw,z,hz,r,hr0,hrρ,hqual,hwP⟩
      refine ⟨by rw [← hQpre] at hw; exact hw,inv z,?_,r,⟨hr0,hrρ⟩,?_,?_⟩
      · rw [← hQpre] at hz
        exact hz
      · rw [hMassP,hMassEP] at hqual
        exact hqual
      · rw [← hPpre] at hwP
        exact hwP
  have hDopen : IsOpen D := by
    apply ((PParabolic.Regularity.Internal.LocalEnergy.Hot.isOpen_spatialBall _ _).prod isOpen_Ioo).inter
    apply isOpen_iUnion; intro z
    apply isOpen_iUnion; intro hz
    apply isOpen_iUnion; intro r
    apply isOpen_iUnion; intro hr
    apply isOpen_iUnion; intro hqual
    exact hPopen _ _
  have hMassD : volume DH=volume D := by
    rw [← hDpre]
    exact hInv.measure_preimage hDopen.measurableSet.nullMeasurableSet
  have htri := hot_density_trichotomy_null_source hn p ζ ρ δ hp hζ hρ hδ hδ1
    hδsmall 0 2 t0 T0 (by norm_num) hT hρbound EH hEH hEHQ
  rcases htri with hsmall | hcon | hglobal
  · have hsmall' : (32:ℝ≥0∞)*volume EH ≤ volume DH := hsmall
    rw [hMass,hMassD] at hsmall'
    exact Or.inl hsmall' 
  · right; left
    obtain ⟨z,w,hw,hd,hcharge⟩ := hcon
    refine ⟨z.1.toVec,z.2,inv w,?_,?_,?_⟩
    · rw [← hQpre] at hw
      exact hw
    · change max (PParabolic.spatialLength (z.1.toVec-w.1.toVec))
        (ζ^((p-2)/p)*|z.2-w.2|^(1/p)) < 6*ρ
      rw [hdist]
      exact hd
    · rw [hMassP,hMassEP] at hcharge
      exact hcharge
  · right; right
    have heq : inv ⁻¹' D = inv ⁻¹' Q := hDpre.trans (hglobal.1.trans hQpre.symm)
    have hDQ : D=Q := by
      ext z
      have h := congrArg (fun S => f z ∈ S) heq
      have h' : (inv (f z) ∈ D) ↔ (inv (f z) ∈ Q) := Iff.of_eq h
      simpa only [hinvf] using h'
    exact ⟨hDQ,by simpa only [hMassQ,hMass] using hglobal.2⟩

/-- The clock estimate is exactly the anisotropic stopping-radius bound. -/
private theorem hot_stopping_radius_from_clock_source (p N ρ ell : ℝ)
    (hp : 2 < p) (hN : 0 < N) (hρ : 0 < ρ) (hell : 0 < ell)
    (hρ20 : ρ ≤ 1/20) (hclock : N^(2-p)*ρ^p ≤ ell/(20:ℝ)^p) :
    ρ ≤ min 2 (N^((p-2)/p)*ell^(1/p))/20 := by
  have hp0 : 0 < p := by linarith only [hp]
  have h20 : 0 < (20:ℝ)^p := Real.rpow_pos_of_pos (by norm_num) _
  have hmul : (N^(2-p)*ρ^p)*(20:ℝ)^p ≤ ell := (le_div_iff₀ h20).mp hclock
  have hcancel : N^(p-2)*N^(2-p)=1 := by rw [← Real.rpow_add hN]; simp
  have hpow : (20*ρ)^p ≤ (N^((p-2)/p)*ell^(1/p))^p := by
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤20) hρ.le,
      Real.mul_rpow (Real.rpow_nonneg hN.le _) (Real.rpow_nonneg hell.le _),
      ← Real.rpow_mul hN.le, ← Real.rpow_mul hell.le,
      div_mul_cancel₀ _ hp0.ne',one_div_mul_cancel hp0.ne',Real.rpow_one]
    calc
      (20:ℝ)^p*ρ^p = N^(p-2)*((N^(2-p)*ρ^p)*(20:ℝ)^p) := by
        calc
          _ = (N^(p-2)*N^(2-p))*((20:ℝ)^p*ρ^p) := by rw [hcancel,one_mul]
          _ = _ := by ring
      _ ≤ N^(p-2)*ell := mul_le_mul_of_nonneg_left hmul (Real.rpow_nonneg hN.le _)
  have hroot : 20*ρ ≤ N^((p-2)/p)*ell^(1/p) :=
    (Real.rpow_le_rpow_iff (by positivity) (by positivity) hp0).mp hpow
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<20)).mpr
  apply le_min
  · linarith only [hρ20]
  · linarith only [hroot]

/-- The source stopping radii leave room for all eighteenfold input balls. -/
private theorem hot_stopping_spatial_room_source {n : ℕ} (ρ : ℝ) (hρ20 : ρ ≤ 1/20) :
    ∀ x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2, ∀ r ∈ Ioo 0 ρ,
      PParabolic.Regularity.LocalEnergy.Hot.spatialBall x (18*r) ⊆ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 8 := by
  intro x hx r hr z hz
  have hx2 : PParabolic.spatialLength x < 2 := by simpa only [PParabolic.Regularity.LocalEnergy.Hot.spatialBall,sub_zero,Set.mem_ofPred_eq] using hx
  have hz18 : PParabolic.spatialLength (z-x) < 18*r := hz
  have htri : PParabolic.spatialLength z ≤ PParabolic.spatialLength (z-x)+PParabolic.spatialLength x := by
    have h := norm_add_le ((PParabolic.HilbertVec.ofVecL n) (z-x)) ((PParabolic.HilbertVec.ofVecL n) x)
    rw [← map_add,sub_add_cancel] at h
    simpa only [PParabolic.Analysis.spatialLength_eq_norm,PParabolic.HilbertVec.ofVecL_apply] using h
  change PParabolic.spatialLength (z-0) < 8
  rw [sub_zero]
  linarith only [htri,hx2,hz18,hr.2,hρ20]

/-- The literal next level is strictly below the expansion receiver level. -/
private theorem hot_iteration_next_level_source (k K γ : ℝ) (i : ℕ)
    (hk : 0 < k) (hγ : 0 < γ) (hK : K=max 2 (2/γ)) :
    PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationLevel k K (i+1) < γ*PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationLevel k K i := by
  have hK2 : 2 ≤ K := by rw [hK]; exact le_max_left _ _
  have hKpos : 0 < K := by linarith only [hK2]
  have hKγ : 2/γ ≤ K := by rw [hK]; exact le_max_right _ _
  have hγK : 2 ≤ K*γ := (div_le_iff₀ hγ).mp hKγ
  have hlevel : 0 < PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationLevel k K i := by dsimp [PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationLevel]; positivity
  have hrec : PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationLevel k K (i+1)=PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationLevel k K i/K := by
    dsimp [PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationLevel]
    rw [Nat.cast_add,Nat.cast_one,
      show 1-((i:ℝ)+1)=(1-(i:ℝ))-1 by ring,
      Real.rpow_sub hKpos,Real.rpow_one]
    ring
  rw [hrec]
  apply (div_lt_iff₀ hKpos).mpr
  nlinarith only [hγK,hlevel]

/-- Assuming the local expansion estimate `hexpand` and the stated stopping-set
measure bound, the small-density branch gives delayed measure gain. -/
private theorem hot_small_density_delayed_gain_source {n : ℕ} (p : PParabolic.Exponent) (hp : 2 < p.val)
    (N ρ δ α A B γ t0 T0 : ℝ)
    (hN : 0 < N) (hρ : 0 < ρ) (hρ20 : ρ ≤ 1/20)
    (hδ : 0 < δ) (hδ1 : δ < 1) (hα : α=(3:ℝ)^(-((n:ℝ)+p.val))*δ)
    (hA : 0 < A) (hAB : A < B) (hγ : 0 < γ) (hγ1 : γ < 1)
    (hratio : (1/16:ℝ) ≤ (B-A)/(2*B+4)) (hT : 0 < T0)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (hroom : PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 8 ×ˢ
      Ioo t0 (t0+T0+B*(N^(2-p.val)*(3*ρ)^p.val)) ⊆ U)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.IsWeakSupersolutionWith p U u G)
    (hnonneg : ∀ᵐ z ∂volume.restrict U, 0 ≤ u z)
    (hexpand : ∀ (x : PParabolic.Space n) (r τ : ℝ), x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 2 →
      0 < r → r ≤ 3*ρ → PParabolic.Regularity.LocalEnergy.Hot.spatialBall x (6*r) ⊆ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 8 →
      PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u τ →
      ENNReal.ofReal α*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x r) <
        volume {y ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall x r | N < u (y,τ)} →
      Ioo (τ+A*(N^(2-p.val)*r^p.val)) (τ+B*(N^(2-p.val)*r^p.val)) ⊆
        Ioo t0 (t0+T0+B*(N^(2-p.val)*(3*ρ)^p.val)) →
      ∀ᵐ z ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x (3*r) ×ˢ
        Ioo (τ+A*(N^(2-p.val)*r^p.val)) (τ+B*(N^(2-p.val)*r^p.val))), γ*N < u z) :
    let Q := PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2 ×ˢ Ioo t0 (t0+T0)
    let E := Q ∩ {z | N < u z}
    let D := Q ∩ ⋃ z ∈ Q, ⋃ r ∈ Ioo 0 ρ,
      ⋃ (_ : ENNReal.ofReal δ*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall z.1 r ×ˢ
        Ioo (z.2-N^(2-p.val)*r^p.val) (z.2+N^(2-p.val)*r^p.val)) <
        volume (E ∩ (PParabolic.Regularity.LocalEnergy.Hot.spatialBall z.1 (3*r) ×ˢ
          Ioo (z.2-N^(2-p.val)*(3*r)^p.val) (z.2+N^(2-p.val)*(3*r)^p.val)))),
        PParabolic.Regularity.LocalEnergy.Hot.spatialBall z.1 (3*r) ×ˢ
          Ioo (z.2-N^(2-p.val)*(3*r)^p.val) (z.2+N^(2-p.val)*(3*r)^p.val)
    (32:ℝ≥0∞)*volume E ≤ volume D →
      2*volume E ≤ volume ((PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 2 ×ˢ
        Ioo t0 (t0+T0+B*(N^(2-p.val)*(3*ρ)^p.val))) ∩ {z | γ*N < u z}) := by
  let Q := PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2 ×ˢ Ioo t0 (t0+T0)
  let E := Q ∩ {z | N < u z}
  let D := Q ∩ ⋃ z ∈ Q, ⋃ r ∈ Ioo 0 ρ,
    ⋃ (_ : ENNReal.ofReal δ*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall z.1 r ×ˢ
      Ioo (z.2-N^(2-p.val)*r^p.val) (z.2+N^(2-p.val)*r^p.val)) <
      volume (E ∩ (PParabolic.Regularity.LocalEnergy.Hot.spatialBall z.1 (3*r) ×ˢ
        Ioo (z.2-N^(2-p.val)*(3*r)^p.val) (z.2+N^(2-p.val)*(3*r)^p.val)))),
      PParabolic.Regularity.LocalEnergy.Hot.spatialBall z.1 (3*r) ×ˢ
        Ioo (z.2-N^(2-p.val)*(3*r)^p.val) (z.2+N^(2-p.val)*(3*r)^p.val)
  have hspace := hot_stopping_spatial_room_source (n := n) ρ hρ20
  have hcover := hot_stopping_finite_cover_stage_source p N ρ δ t0 T0 hδ u hspace
  have hDopen : IsOpen D := by
    apply ((PParabolic.Regularity.Internal.LocalEnergy.Hot.isOpen_spatialBall _ _).prod isOpen_Ioo).inter
    apply isOpen_iUnion; intro z
    apply isOpen_iUnion; intro hz
    apply isOpen_iUnion; intro r
    apply isOpen_iUnion; intro hr
    apply isOpen_iUnion; intro hqual
    exact (PParabolic.Regularity.Internal.LocalEnergy.Hot.isOpen_spatialBall _ _).prod isOpen_Ioo
  have hαpos : 0 < α := by rw [hα]; positivity
  have hα1 : α < 1 := by
    rw [hα]
    have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
    have hpow : (3:ℝ)^(-((n:ℝ)+p.val)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith only [hn0,hp])
    exact (mul_le_mul_of_nonneg_right hpow hδ.le).trans_lt (by simpa only [one_mul] using hδ1)
  have h3ρ : 0 < 3*ρ := by positivity
  have h3ρ1 : 3*ρ ≤ 1 := by linarith only [hρ20]
  have hgain := hot_delayed_gain_stage_source p hp N (3*ρ) α A B 6 γ t0 T0
    hN h3ρ h3ρ1 hαpos hα1 hA.le hAB (by norm_num) hγ hγ1 hT
    U hU hroom u G hu hnonneg hexpand D hDopen.measurableSet inter_subset_left
    (by simpa only [hα] using hcover)
  dsimp only
  intro hsmall
  apply hgain
  have hratioPos : 0 < (B-A)/(2*B+4) := lt_of_lt_of_le (by norm_num) hratio
  have hcoef : 2/((B-A)/(2*B+4)) ≤ (32:ℝ) := by
    apply (div_le_iff₀ hratioPos).mpr
    linarith only [hratio]
  exact (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hcoef)
    (by positivity : (0:ℝ≥0∞)≤volume E)).trans (by simpa only [ENNReal.ofReal_ofNat] using hsmall)

/-- All structural constants are fixed before k and the solution. The
conclusion combines the seed, stopping alternatives, both plateau branches,
and terminal synchronization. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Hot.exists_hot_alternative_construction (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C0 c0 δ α A B γ K C2 θ C6 σ c β Db Dc bb bc κ Th ϑ : ℝ,
      C0 = (2:ℝ)^((n:ℝ)+p.val)*(2:ℝ)^((n:ℝ)+1) ∧
      c0 = min ((7:ℝ)^(-((n:ℝ)+p.val))*(8:ℝ)^(-((n:ℝ)+p.val)))
        ((2:ℝ)^(-(n:ℝ)-1)*(60:ℝ)^(-((n:ℝ)+p.val))) ∧
      0 < C0 ∧ 0 < c0 ∧ 0 < δ ∧ δ < min 1 ((32*C0)⁻¹) ∧
      α = (3:ℝ)^(-((n:ℝ)+p.val))*δ ∧
      0 < A ∧ A < B ∧ 0 < γ ∧ γ < 1 ∧ (1/16:ℝ) ≤ (B-A)/(2*B+4) ∧
      K = max 2 (2/γ) ∧ max ((3:ℝ)^p.val*B) (max (2*(20:ℝ)^p.val) 2) ≤ C2 ∧ 2*(3:ℝ)^p.val*B ≤ C2 ∧
      0 < θ ∧ C6 = (2*p.val-1+Real.log (2*K^(p.val-2))/Real.log 2)/p.val ∧
      σ = 1/(2*(Real.log K/Real.log 2+θ*C6)) ∧ 0 < σ ∧
      0 < c ∧ c ≤ 1 ∧ β = min (1/10) ((15:ℝ)^(-((n:ℝ)+p.val))*δ) ∧
      0 < Db ∧ 0 < Dc ∧ 0 < bb ∧ 0 < bc ∧ 0 < κ ∧
      Th = 2*((2:ℝ)^p.val+3+max Db Dc+1) ∧
      0 < ϑ ∧ ϑ ≤ min (min bb bc/2) ((κ*(4:ℝ)^p.val/(2*Th))^(1/(p.val-2))) ∧
      ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      (PParabolic.IsWeakSupersolutionWith p (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 8 ×ˢ Ioo 0 (2*Th)) u G ∧
        (∀ᵐ z ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 8 ×ˢ Ioo 0 (2*Th)), 0 ≤ u z) ∧
        MemLp u ∞ (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 8 ×ˢ Ioo 0 (2*Th))) ∧
        PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp)
          (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 8) 0 (2*Th) u G ∧
        ∀ r : ℝ, 0 < r → r < 8 → ∀ τ ∈ Ioo 0 (2*Th),
          MemLp (fun x => u (x,τ)) 2 (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 r)) ∧
          Tendsto (fun a : ℝ => eLpNorm (fun x => u (x,a)-u (x,τ)) 2
            (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 r))) (𝓝[Ioo 0 (2*Th)] τ) (𝓝 0)) →
      ∀ k s0 : ℝ, (8:ℝ)^(1/σ) < k → s0 ∈ Ioo 0 ((2:ℝ)^p.val) →
      PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u s0 →
      ENNReal.ofReal (8*k^(-σ))*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2) <
        volume {x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 2 | 8*k^(1+σ) < u (x,s0)} →
      (∀ (y : PParabolic.Space n) (r N τ : ℝ), 0 < r → 0 < N →
        PParabolic.Regularity.LocalEnergy.Hot.spatialBall y (6*r) ⊆ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 8 → τ ∈ Ioo 0 (2*Th) →
        τ+B*N^(2-p.val)*r^p.val ≤ 2*Th →
        ENNReal.ofReal α*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y r) ≤
          volume {x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall y r | N < u (x,τ)} →
        ∀ᵐ z ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y (3*r) ×ˢ
          Ioo (τ+A*N^(2-p.val)*r^p.val) (τ+B*N^(2-p.val)*r^p.val)), γ*N < u z) ∧
      let L := c*k^(2-p.val-(2*p.val-1)*σ)
      let ρ1 := (c/C2)^(1/p.val)*k^(-(2*p.val-1)*σ/p.val)
      let t1 := s0+L/2
      let ki := PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationLevel k K
      let ρi := PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationRadius p.val ρ1 K
      let qi := PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationClock p.val k K ρ1
      let ℓ := fun i => L/2+C2*∑ j ∈ Finset.Icc 1 (i-1), qi j
      let Q := fun i => PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2 ×ˢ Ioo t1 (t1+ℓ i)
      let E := fun i => Q i ∩ {z | ki i < u z}
      let D := fun i => Q i ∩ ⋃ z ∈ Q i, ⋃ r ∈ Ioo 0 (ρi i),
        ⋃ (_ : ENNReal.ofReal δ*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall z.1 r ×ˢ
          Ioo (z.2-(ki i)^(2-p.val)*r^p.val) (z.2+(ki i)^(2-p.val)*r^p.val)) <
          volume (E i ∩ (PParabolic.Regularity.LocalEnergy.Hot.spatialBall z.1 (3*r) ×ˢ
          Ioo (z.2-(ki i)^(2-p.val)*(3*r)^p.val) (z.2+(ki i)^(2-p.val)*(3*r)^p.val)))),
        PParabolic.Regularity.LocalEnergy.Hot.spatialBall z.1 (3*r) ×ˢ
          Ioo (z.2-(ki i)^(2-p.val)*(3*r)^p.val) (z.2+(ki i)^(2-p.val)*(3*r)^p.val)
      let concentrated := fun i => ∃ (y : PParabolic.Space n) (t : ℝ) (w : PParabolic.Space n × ℝ),
        w ∈ Q i ∧ max (PParabolic.spatialLength (y-w.1))
          ((ki i)^((p.val-2)/p.val)*|t-w.2|^(1/p.val)) < 6*ρi i ∧
        ENNReal.ofReal (c0*δ)*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y (ρi i) ×ˢ
          Ioo (t-qi i) (t+qi i)) ≤
          volume (E i ∩ (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y (ρi i) ×ˢ Ioo (t-qi i) (t+qi i)))
      let global := fun i => D i = Q i ∧
        ENNReal.ofReal ((15:ℝ)^(-((n:ℝ)+p.val))*δ)*volume (Q i) ≤ volume (E i)
      let I := Nat.ceil (σ*Real.log k/Real.log 2)
      (∀ᵐ t ∂volume.restrict (Ioo s0 (s0+L)),
        ENNReal.ofReal (k^(-σ))*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2) ≤
          volume {x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 2 | 8*k < u (x,t)} ∧
        ENNReal.ofReal (k^(-σ))*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2) ≤
          volume {x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 2 | k < u (x,t)}) ∧
      ENNReal.ofReal (k^(-σ))*volume (Q 1) ≤ volume (E 1) ∧
      C2*qi 1 = L ∧ ρ1^p.val = c/C2*k^(-(2*p.val-1)*σ) ∧
      (∀ i : ℕ, 1 ≤ i → qi i = qi 1*(2:ℝ)^(1-(i:ℝ)) ∧
        ℓ (i+1) = ℓ i+C2*qi i ∧ ℓ i < 5*(L/2) ∧
        t1+ℓ i < s0+3*L ∧ s0+3*L ≤ (2:ℝ)^p.val+3 ∧
        ρi i ≤ 1/20 ∧ qi i ≤ ℓ i/(20:ℝ)^p.val) ∧
      (∀ i : ℕ, 1 ≤ i → i < I → ¬concentrated i → ¬global i →
        32*volume (E i) ≤ volume (D i) ∧
        ki (i+1) < γ*ki i ∧ B*(3:ℝ)^p.val*qi i ≤ C2*qi i ∧
        (∀ x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2, ∀ r ∈ Ioo 0 (ρi i),
          PParabolic.Regularity.LocalEnergy.Hot.spatialBall x (18*r) ⊆ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 8) ∧
        2*volume (E i) ≤ volume (E (i+1))) ∧
      (∀ i : ℕ, 1 ≤ i →
        A*(ki i)^(2-p.val)*(3*ρi i)^p.val < t1 ∧
        t1+ℓ i+B*(ki i)^(2-p.val)*(3*ρi i)^p.val ≤ t1+ℓ (i+1) ∧
        t1+ℓ (i+1) < 2*Th ∧
        ∀ (x : PParabolic.Space n) (r τ : ℝ), x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 2 →
          0 < r → r ≤ 3*ρi i → PParabolic.Regularity.LocalEnergy.Hot.spatialBall x (6*r) ⊆ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 8 →
          PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u τ →
          ENNReal.ofReal α*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x r) <
            volume {y ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall x r | ki i < u (y,τ)} →
          Ioo (τ+A*((ki i)^(2-p.val)*r^p.val)) (τ+B*((ki i)^(2-p.val)*r^p.val)) ⊆
            Ioo t1 (t1+ℓ i+B*((ki i)^(2-p.val)*(3*ρi i)^p.val)) →
          ∀ᵐ z ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x (3*r) ×ˢ
            Ioo (τ+A*((ki i)^(2-p.val)*r^p.val)) (τ+B*((ki i)^(2-p.val)*r^p.val))),
            γ*ki i < u z) ∧
      ((∀ j : ℕ, 1 ≤ j → j < I → 2*volume (E j) ≤ volume (E (j+1))) →
        ENNReal.ofReal (1/10:ℝ)*volume (Q I) ≤ volume (E I)) ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ I →
        (global i ∨ (i = I ∧ ∀ j : ℕ, 1 ≤ j → j < I →
          2*volume (E j) ≤ volume (E (j+1)))) →
        (∃ τ ∈ Ioo t1 (t1+ℓ i), PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u τ ∧
            ENNReal.ofReal β*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2) ≤
              volume {x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 2 | ki i < u (x,τ)}) ∧
          k^(1-σ*Real.log K/Real.log 2) ≤ ki i ∧ 1 ≤ ki i ∧
          ∃ τ ∈ Ioo 0 ((2:ℝ)^p.val+3+Db), PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u τ ∧
            ∀ᵐ x ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 4), bb ≤ u (x,τ)) ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ I → concentrated i →
        ∃ (y : PParabolic.Space n) (τ : ℝ),
          y ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 3 ∧ τ ∈ Ioo t1 (t1+ℓ i) ∧ PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u τ ∧
          ENNReal.ofReal (c0*δ)*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y (ρi i)) ≤
            volume {x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall y (ρi i) | ki i < u (x,τ)} ∧
          (c/C2)^(1/p.val)*k^(-σ*C6) ≤ ρi i ∧
          (c/C2)^(θ/p.val)*k^(1/2:ℝ) ≤ ki i*(ρi i)^θ ∧
          (c/C2)^(θ/p.val) ≤ ki i*(ρi i)^θ ∧
          ∃ t ∈ Ioo 0 ((2:ℝ)^p.val+3+Dc), PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u t ∧
            ∀ᵐ x ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 4), bc ≤ u (x,t)) ∧
      (∃ i : ℕ, 1 ≤ i ∧ i ≤ I ∧
        (((global i ∨ (i = I ∧ ∀ j : ℕ, 1 ≤ j → j < I →
          2*volume (E j) ≤ volume (E (j+1)))) ∧
          (∃ τ ∈ Ioo t1 (t1+ℓ i), PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u τ ∧
            ENNReal.ofReal β*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2) ≤
              volume {x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 2 | ki i < u (x,τ)}) ∧
          k^(1-σ*Real.log K/Real.log 2) ≤ ki i ∧ 1 ≤ ki i ∧
          ∃ τ ∈ Ioo 0 ((2:ℝ)^p.val+3+Db), PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u τ ∧
            ∀ᵐ x ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 4), bb ≤ u (x,τ)) ∨
        (concentrated i ∧ ∃ (y : PParabolic.Space n) (τ : ℝ),
          y ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 3 ∧ τ ∈ Ioo t1 (t1+ℓ i) ∧ PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u τ ∧
          ENNReal.ofReal (c0*δ)*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y (ρi i)) ≤
            volume {x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall y (ρi i) | ki i < u (x,τ)} ∧
          (c/C2)^(1/p.val)*k^(-σ*C6) ≤ ρi i ∧
          (c/C2)^(θ/p.val)*k^(1/2:ℝ) ≤ ki i*(ρi i)^θ ∧
          (c/C2)^(θ/p.val) ≤ ki i*(ρi i)^θ ∧
          ∃ t ∈ Ioo 0 ((2:ℝ)^p.val+3+Dc), PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u t ∧
            ∀ᵐ x ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 4), bc ≤ u (x,t)))) ∧
      (∃ τ ∈ Ioo 0 Th, PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u τ ∧
        τ ≤ (2:ℝ)^p.val+3+max Db Dc ∧
        (∀ᵐ x ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 4), min bb bc ≤ u (x,τ)) ∧
        2*Th ≤ κ*ϑ^(2-p.val)*(4:ℝ)^p.val) ∧
      (∀ᵐ z ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2 ×ˢ Ioo Th (2*Th)), ϑ ≤ u z) := by
  obtain ⟨C0,c0,δ,α,A,B,γ,K,C2,_C6,_σ,_cstatic,β,Tα,μα,_aseed,
      hC0eq,hc0eq,hC0,hc0,hδ,hδlt,hα,hA,hAB,hγ,hγlt,hcharge16,
      hK,hC2,hC2double,_hθstatic,_hC6static,_hσstatic,_hσstaticpos,
      _hcstatic,_hc1static,hβeq,hExpansion⟩ :=
    Wiener.LocalEnergy.Hot.exists_hot_static_constant_bundle_source n hn p hp 1 (by norm_num)
  obtain ⟨Cseed,hCseed,hseedApply⟩ := Wiener.LocalEnergy.Hot.exists_hot_seed_with_structural_horizon_source n hn p hp
  let c : ℝ := min 1 (512*(2:ℝ)^p.val/Cseed)
  have hc : 0 < c := by
    dsimp [c]
    apply lt_min one_pos
    exact div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)) hCseed
  have hc1 : c ≤ 1 := by dsimp [c]; exact min_le_left _ _
  have hp0 : 0 < p.val := by linarith
  have hd : 0 < (n : ℝ) + p.val := by
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    linarith
  have hc0eq' : c0 = min
      ((7:ℝ)^(-((n:ℝ)+p.val))*(8:ℝ)^(-((n:ℝ)+p.val)))
      ((2:ℝ)^(-(n:ℝ)-1)*(60:ℝ)^(-((n:ℝ)+p.val))) := hc0eq
  have hfactor2 : (2:ℝ)^(-(n:ℝ)-1) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by
      have hn0 : (0:ℝ) ≤ (n:ℝ) := by exact_mod_cast Nat.zero_le n
      nlinarith)
  have hfactor60 : (60:ℝ)^(-((n:ℝ)+p.val)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by
      have hsum : (0:ℝ) ≤ (n:ℝ)+p.val := add_nonneg
        (by exact_mod_cast Nat.zero_le n) hp0.le
      exact neg_nonpos.mpr hsum)
  have hc0le1 : c0 ≤ 1 := by
    rw [hc0eq']
    calc
      min _ _ ≤ (2:ℝ)^(-(n:ℝ)-1)*(60:ℝ)^(-((n:ℝ)+p.val)) := min_le_right _ _
      _ ≤ 1*1 := mul_le_mul hfactor2 hfactor60 (by positivity) (by norm_num)
      _ = 1 := by ring
  have hδeff : 0 < c0*δ := mul_pos hc0 hδ
  have hδlt1 : δ < 1 := lt_of_lt_of_le hδlt (min_le_left _ _)
  have hδeff1 : c0*δ < 1 := by
    calc
      c0*δ ≤ 1*δ := mul_le_mul_of_nonneg_right hc0le1 hδ.le
      _ < 1 := by nlinarith
  obtain ⟨θ,cδ,Aδ,hθ,hcδ,hAδ,hprop⟩ :=
    Wiener.LocalEnergy.Hot.hot_propagation_slice_stage_source n hn p hp (c0*δ) ⟨hδeff,hδeff1⟩
  let C6 : ℝ := (2*p.val-1+Real.log (2*K^(p.val-2))/Real.log 2)/p.val
  let σ : ℝ := 1/(2*(Real.log K/Real.log 2+θ*C6))
  let a : ℝ := (c/C2)^(1/p.val)
  have hC2lower : 2 ≤ C2 := by
    calc
      2 ≤ max (2*(20:ℝ)^p.val) 2 := le_max_right _ _
      _ ≤ max ((3:ℝ)^p.val*B) (max (2*(20:ℝ)^p.val) 2) := le_max_right _ _
      _ ≤ C2 := hC2
  have hC2pos : 0 < C2 := lt_of_lt_of_le (by norm_num) hC2lower
  have ha : 0 < a := by
    dsimp [a]
    exact Real.rpow_pos_of_pos (div_pos hc hC2pos) _
  have hKge : 2 ≤ K := by rw [hK]; exact le_max_left _ _
  have hKgt : 1 < K := by linarith
  have hlog2 : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have hlogK : 0 < Real.log K := Real.log_pos hKgt
  have hKpow : 1 < K^(p.val-2) := Real.one_lt_rpow hKgt (by linarith)
  have harg : 1 < 2*K^(p.val-2) := by nlinarith
  have hC6 : 0 < C6 := by
    dsimp [C6]
    apply div_pos
    · have hlogarg : 0 < Real.log (2*K^(p.val-2)) := Real.log_pos harg
      have hlogratio : 0 < Real.log (2*K^(p.val-2))/Real.log 2 := div_pos hlogarg hlog2
      linarith
    · exact hp0
  have hσ : σ = 1/(2*(Real.log K/Real.log 2+θ*C6)) := rfl
  have hσpos : 0 < σ := by
    dsimp [σ]
    apply div_pos one_pos
    have hlogratio : 0 < Real.log K/Real.log 2 := div_pos hlogK hlog2
    positivity
  have hβpos : 0 < β := by
    rw [hβeq]
    apply lt_min <;> positivity
  have hβlt : β < 1 := by
    rw [hβeq]
    exact lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  obtain ⟨Tβ,μo,μhat,θβ,hTβ,hμo,hμhatEq,hμhat,hμhatle,hθβEq,hθβ,hscaledStep⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Hot.hot_scaled_step_source n hn p hp β hβpos hβlt
  obtain ⟨κ,hκ,hSync⟩ := PParabolic.Regularity.Internal.LocalEnergy.Hot.exists_hot_source_terminal_persistence_source n hn p hp
  let Db : ℝ := max (Tβ*(2:ℝ)^p.val) (512*(2:ℝ)^p.val/Cseed)
  let Dc : ℝ := Aδ*(a^θ)^(2-p.val)
  let bb : ℝ := μhat
  let bc : ℝ := cδ*a^θ
  let Th : ℝ := 2*((2:ℝ)^p.val+3+max Db Dc+1)
  let ϑ : ℝ := min (min bb bc/2)
    ((κ*(4:ℝ)^p.val/(2*Th))^(1/(p.val-2)))
  have hDbpos : 0 < Db := by
    dsimp [Db]
    exact lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hbbpos : 0 < bb := by dsimp [bb]; exact hμhat
  have haθ : 0 < a^θ := Real.rpow_pos_of_pos ha θ
  have hDcpos : 0 < Dc := by
    dsimp [Dc]
    exact mul_pos hAδ (Real.rpow_pos_of_pos haθ _)
  have hbcpos : 0 < bc := by dsimp [bc]; exact mul_pos hcδ haθ
  have hThpos : 0 < Th := by dsimp [Th]; positivity
  have hradbase : 0 < κ*(4:ℝ)^p.val/(2*Th) := by positivity
  have hϑpos : 0 < ϑ := by
    dsimp [ϑ]
    apply lt_min
    · apply div_pos
      · exact lt_min hbbpos hbcpos
      · norm_num
    · exact Real.rpow_pos_of_pos hradbase _
  have hϑle : ϑ ≤ min (min bb bc/2)
      ((κ*(4:ℝ)^p.val/(2*Th))^(1/(p.val-2))) := le_of_eq rfl
  have hC6eq : C6 = (2*p.val-1+Real.log (2*K^(p.val-2))/Real.log 2)/p.val := rfl
  have hThEq : Th = 2*((2:ℝ)^p.val+3+max Db Dc+1) := rfl
  have hβ10 : β ≤ (1/10:ℝ) := by rw [hβeq]; exact min_le_left _ _
  have hσEq : σ = 1/(2*(Real.log K/Real.log 2+θ*C6)) := rfl
  refine ⟨C0,c0,δ,α,A,B,γ,K,C2,θ,C6,σ,c,β,Db,Dc,bb,bc,κ,Th,ϑ,
    hC0eq,hc0eq,hC0,hc0,hδ,hδlt,hα,hA,hAB,hγ,hγlt,hcharge16,
    hK,hC2,hC2double,hθ,hC6eq,hσEq,hσpos,hc,hc1,hβeq,
    hDbpos,hDcpos,hbbpos,hbcpos,hκ,hThEq,hϑpos,hϑle,?_⟩
  intro u G hdata k s0 hk hs0 hLeb hseed
  rcases hdata with ⟨hweak,hnonneg,htop,hpaths,hslice⟩
  have htraceSource : ∀ a b : ℝ, 0 < a → a < b → b < 2*Th →
      PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p a b u G :=
    Wiener.LocalEnergy.Hot.hot_source_has_bounded_energy_trace hn p hp (2*Th) u G
      hweak hnonneg htop hpaths hslice
  have hseedInterval := hseedApply c σ k s0 Db Dc Th u G rfl hσpos hk hs0 hDbpos hDcpos
    (show 512*(2:ℝ)^p.val/Cseed ≤ Db from le_max_right _ _)
    hThEq htraceSource hseed
  have hsourceExpansion := Wiener.LocalEnergy.Hot.hot_local_expansion_original_source hn p hp (2*Th)
    α A B γ (hA.trans hAB) u G hweak hnonneg htop hpaths hslice
    (fun y r N τ hr hN htrace hden => (hExpansion y r N τ hr hN u G htrace hden).2)
  constructor
  · exact hsourceExpansion
  · constructor
    · exact hseedInterval
    ·
      let L := c*k^(2-p.val-(2*p.val-1)*σ)
      let ρ1 := (c/C2)^(1/p.val)*k^(-(2*p.val-1)*σ/p.val)
      let t1 := s0+L/2
      let ki := PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationLevel k K
      let ρi := PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationRadius p.val ρ1 K
      let qi := PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationClock p.val k K ρ1
      let ℓ := fun i => L/2+C2*∑ j ∈ Finset.Icc 1 (i-1), qi j
      let Q := fun i => PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2 ×ˢ Ioo t1 (t1+ℓ i)
      let E := fun i => Q i ∩ {z | ki i < u z}
      let D := fun i => Q i ∩ ⋃ z ∈ Q i, ⋃ r ∈ Ioo 0 (ρi i),
        ⋃ (_ : ENNReal.ofReal δ*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall z.1 r ×ˢ
          Ioo (z.2-(ki i)^(2-p.val)*r^p.val) (z.2+(ki i)^(2-p.val)*r^p.val)) <
          volume (E i ∩ (PParabolic.Regularity.LocalEnergy.Hot.spatialBall z.1 (3*r) ×ˢ
          Ioo (z.2-(ki i)^(2-p.val)*(3*r)^p.val) (z.2+(ki i)^(2-p.val)*(3*r)^p.val)))),
        PParabolic.Regularity.LocalEnergy.Hot.spatialBall z.1 (3*r) ×ˢ
          Ioo (z.2-(ki i)^(2-p.val)*(3*r)^p.val) (z.2+(ki i)^(2-p.val)*(3*r)^p.val)
      let concentrated := fun i => ∃ (y : PParabolic.Space n) (t : ℝ) (w : PParabolic.Space n × ℝ),
        w ∈ Q i ∧ max (PParabolic.spatialLength (y-w.1))
          ((ki i)^((p.val-2)/p.val)*|t-w.2|^(1/p.val)) < 6*ρi i ∧
        ENNReal.ofReal (c0*δ)*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y (ρi i) ×ˢ
          Ioo (t-qi i) (t+qi i)) ≤
          volume (E i ∩ (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y (ρi i) ×ˢ Ioo (t-qi i) (t+qi i)))
      let global := fun i => D i = Q i ∧
        ENNReal.ofReal ((15:ℝ)^(-((n:ℝ)+p.val))*δ)*volume (Q i) ≤ volume (E i)
      let I := Nat.ceil (σ*Real.log k/Real.log 2)
      have hkone : 1 < k :=
        (Real.one_lt_rpow (by norm_num : (1:ℝ)<8) (one_div_pos.mpr hσpos)).trans hk
      have hC2large : 2*(20:ℝ)^p.val ≤ C2 :=
        (le_max_left _ _).trans ((le_max_right _ _).trans hC2)
      have hTbpos : 0 < (2:ℝ)^p.val+3 := by positivity
      have hmaxpos : 0 < max Db Dc := hDbpos.trans_le (le_max_left _ _)
      have hTbT : (2:ℝ)^p.val+3 < 2*Th := by
        rw [hThEq]
        linarith only [hTbpos,hmaxpos]
      obtain ⟨hLpos,hLle,hρ1pos,hmass,hclock,hρpow,hschedule⟩ :=
        Wiener.LocalEnergy.Hot.hot_iteration_preparation_source p hp k K C2 σ c s0 (2*Th) hkone hKge
          hC2large hc hc1 hσpos hs0 hTbT u G hweak hseedInterval
      let Tb : ℝ := (2:ℝ)^p.val+3
      have hTbDb : Tb+Db < Th := by
        change Tb+Db < 2*(Tb+max Db Dc+1)
        have hm : Db ≤ max Db Dc := le_max_left _ _
        linarith only [hm,hTbpos,hDbpos]
      have hTbDc : Tb+Dc < Th := by
        change Tb+Dc < 2*(Tb+max Db Dc+1)
        have hm : Dc ≤ max Db Dc := le_max_right _ _
        linarith only [hm,hTbpos,hDcpos]
      have hkiPos (i : ℕ) : 0 < ki i := by
        dsimp [ki,PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationLevel]
        positivity
      have hρiPos (i : ℕ) : 0 < ρi i := by
        dsimp [ρi,PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationRadius]
        positivity
      have hqiPos (i : ℕ) : 0 < qi i := by
        change 0 < (ki i)^(2-p.val)*(ρi i)^p.val
        exact mul_pos (Real.rpow_pos_of_pos (hkiPos i) _) (Real.rpow_pos_of_pos (hρiPos i) _)
      have hℓPos (i : ℕ) : 0 < ℓ i := by
        change 0 < L/2+C2*∑ j ∈ Finset.Icc 1 (i-1), qi j
        exact add_pos_of_pos_of_nonneg (half_pos hLpos)
          (mul_nonneg hC2pos.le (Finset.sum_nonneg (fun j _ => (hqiPos j).le)))
      have ht1Pos : 0 < t1 := add_pos hs0.1 (half_pos hLpos)
      have hQtime (i : ℕ) (hi : 1 ≤ i) : Ioo t1 (t1+ℓ i) ⊆ Ioo 0 (2*Th) := by
        intro t ht
        exact ⟨ht1Pos.trans ht.1,
          (ht.2.trans_le (hschedule i hi).2.2.2.1.le).trans
            ((hschedule i hi).2.2.2.2.1.trans_lt hTbT)⟩
      have haPower : a^θ = (c/C2)^(θ/p.val) := by
        dsimp [a]
        rw [← Real.rpow_mul (div_nonneg hc.le hC2pos.le)]
        congr 1
        field_simp [hp0.ne']
      have hρ1Eq : ρ1 = (c/C2)^(1/p.val)*k^(-((2*p.val-1)*σ)/p.val) := by
        simp only [ρ1,neg_mul]
      have hdelayed : (∀ i : ℕ, 1 ≤ i →
          A*(ki i)^(2-p.val)*(3*ρi i)^p.val < t1 ∧
          t1+ℓ i+B*(ki i)^(2-p.val)*(3*ρi i)^p.val ≤ t1+ℓ (i+1) ∧
          t1+ℓ (i+1) < 2*Th ∧
          ∀ (x : PParabolic.Space n) (r τ : ℝ), x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 2 →
            0 < r → r ≤ 3*ρi i → PParabolic.Regularity.LocalEnergy.Hot.spatialBall x (6*r) ⊆ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 8 →
            PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u τ →
            ENNReal.ofReal α*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x r) <
              volume {y ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall x r | ki i < u (y,τ)} →
            Ioo (τ+A*((ki i)^(2-p.val)*r^p.val)) (τ+B*((ki i)^(2-p.val)*r^p.val)) ⊆
              Ioo t1 (t1+ℓ i+B*((ki i)^(2-p.val)*(3*ρi i)^p.val)) →
            ∀ᵐ z ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x (3*r) ×ˢ
              Ioo (τ+A*((ki i)^(2-p.val)*r^p.val)) (τ+B*((ki i)^(2-p.val)*r^p.val))),
              γ*ki i < u z) := by
        intro i hi
        have hN : 0 < ki i := by dsimp [ki,PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationLevel]; positivity
        have hrho : 0 < ρi i := by dsimp [ρi,PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationRadius]; positivity
        have hq1pos : 0 < qi 1 := by
          change 0 < (ki 1)^(2-p.val)*(ρi 1)^p.val
          dsimp [ki,ρi,PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationLevel,PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationRadius]
          positivity
        have hfac : (2:ℝ)^(1-(i:ℝ)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by
            have hiR : (1:ℝ) ≤ (i:ℝ) := by exact_mod_cast hi
            linarith only [hiR])
        have hqq1 : qi i ≤ qi 1 := by
          have hqi : qi i = qi 1*(2:ℝ)^(1-(i:ℝ)) := (hschedule i hi).1
          rw [hqi]
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hfac hq1pos.le
        have hnextT : t1+ℓ (i+1) < 2*Th :=
          ((hschedule (i+1) (by omega)).2.2.2.1.trans_le
            (hschedule (i+1) (by omega)).2.2.2.2.1).trans hTbT
        exact Wiener.LocalEnergy.Hot.hot_delayed_expansion_window_source p hp (ki i) (ρi i) (qi i) (qi 1)
          L C2 s0 t1 (ℓ i) (ℓ (i+1)) α A B γ (2*Th) u hN hrho hC2pos hs0.1
          rfl hqq1 hclock rfl hA hAB hC2double (hschedule i hi).2.1 hnextT
          (fun x r τ hr hspace hτ hwindow hden =>
            hsourceExpansion x r (ki i) τ hr hN hspace hτ hwindow hden)
      have hstep : (∀ i : ℕ, 1 ≤ i → i < I → ¬concentrated i → ¬global i →
          32*volume (E i) ≤ volume (D i) ∧
          ki (i+1) < γ*ki i ∧ B*(3:ℝ)^p.val*qi i ≤ C2*qi i ∧
          (∀ x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2, ∀ r ∈ Ioo 0 (ρi i),
            PParabolic.Regularity.LocalEnergy.Hot.spatialBall x (18*r) ⊆ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 8) ∧
          2*volume (E i) ≤ volume (E (i+1))) := by
        intro i hi _hiI hNoCon hNoGlobal
        have hρ20 : ρi i ≤ 1/20 := (hschedule i hi).2.2.2.2.2.1
        have hρbound : ρi i ≤ min 2 ((ki i)^((p.val-2)/p.val)*(ℓ i)^(1/p.val))/20 :=
          Wiener.LocalEnergy.Hot.hot_stopping_radius_from_clock_source p.val (ki i) (ρi i) (ℓ i)
            hp (hkiPos i) (hρiPos i) (hℓPos i) hρ20 (hschedule i hi).2.2.2.2.2.2
        have hEQsource : E i ⊆ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 8 ×ˢ Ioo 0 (2*Th) := by
          intro z hz
          exact ⟨PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_mono _ (by norm_num : (2:ℝ)≤8) hz.1.1,hQtime i hi hz.1.2⟩
        have hQmeas : MeasurableSet (Q i) :=
          (PParabolic.Regularity.Internal.LocalEnergy.Hot.isOpen_spatialBall _ _).measurableSet.prod measurableSet_Ioo
        have hEiNull : NullMeasurableSet (E i) volume :=
          (nullMeasurableSet_restrict_of_subset hEQsource).mp
            (hQmeas.nullMeasurableSet.inter
              (nullMeasurableSet_lt aemeasurable_const hweak.1.1.aemeasurable))
        have hδsmall : δ ≤ (32*((2:ℝ)^((n:ℝ)+p.val)*(2:ℝ)^((n:ℝ)+1)))⁻¹ := by
          simpa only [hC0eq] using (hδlt.trans_le (min_le_right _ _)).le
        have htri := Wiener.LocalEnergy.Hot.hot_coordinate_stopping_trichotomy_source hn p.val (ki i) (ρi i)
          δ t1 (ℓ i) hp (hkiPos i) (hρiPos i) hδ hδlt1 hδsmall (hℓPos i)
          hρbound (E i) hEiNull inter_subset_left
        have hsmall : (32:ℝ≥0∞)*volume (E i) ≤ volume (D i) := by
          rcases htri with hs | hc | hg
          · exact hs
          · rw [← hc0eq] at hc
            have hc' : concentrated i := hc
            exact (hNoCon hc').elim
          · have hg' : global i := hg
            exact (hNoGlobal hg').elim
        have hdrop : ki (i+1) < γ*ki i :=
          Wiener.LocalEnergy.Hot.hot_iteration_next_level_source k K γ i (zero_lt_one.trans hkone) hγ hK
        have hcoef : B*(3:ℝ)^p.val ≤ C2 := by
          have h := (le_max_left _ _).trans hC2
          simpa only [mul_comm] using h
        have hfuture : B*(3:ℝ)^p.val*qi i ≤ C2*qi i :=
          mul_le_mul_of_nonneg_right hcoef (hqiPos i).le
        have hspace := Wiener.LocalEnergy.Hot.hot_stopping_spatial_room_source (n := n) (ρi i) hρ20
        have hbounds := hdelayed i hi
        have hend : t1+ℓ i+B*((ki i)^(2-p.val)*(3*ρi i)^p.val) ≤ t1+ℓ (i+1) := by
          simpa only [mul_assoc] using hbounds.2.1
        have hroom : PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 8 ×ˢ
            Ioo t1 (t1+ℓ i+B*((ki i)^(2-p.val)*(3*ρi i)^p.val)) ⊆
            PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 8 ×ˢ Ioo 0 (2*Th) := by
          rintro z ⟨hx,ht⟩
          exact ⟨hx,ht1Pos.trans ht.1,(ht.2.trans_le hend).trans hbounds.2.2.1⟩
        have hgain := Wiener.LocalEnergy.Hot.hot_small_density_delayed_gain_source p hp (ki i) (ρi i) δ α A B γ
          t1 (ℓ i) (hkiPos i) (hρiPos i) hρ20 hδ hδlt1 hα hA hAB hγ hγlt
          hcharge16 (hℓPos i) (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 8 ×ˢ Ioo 0 (2*Th))
          ((PParabolic.Regularity.Internal.LocalEnergy.Hot.isOpen_spatialBall _ _).prod isOpen_Ioo) hroom u G hweak hnonneg
          hbounds.2.2.2 hsmall
        have hrecv : ((PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2 ×ˢ
            Ioo t1 (t1+ℓ i+B*((ki i)^(2-p.val)*(3*ρi i)^p.val))) ∩
            {z | γ*ki i < u z}) ⊆ E (i+1) := by
          rintro z ⟨⟨hx,ht⟩,hlevel⟩
          exact ⟨⟨hx,ht.1,ht.2.trans_le hend⟩,hdrop.trans hlevel⟩
        exact ⟨hsmall,hdrop,hfuture,hspace,hgain.trans (measure_mono hrecv)⟩
      have hterminalMass : ((∀ j : ℕ, 1 ≤ j → j < I → 2*volume (E j) ≤ volume (E (j+1))) →
          ENNReal.ofReal (1/10:ℝ)*volume (Q I) ≤ volume (E I)) := by
        intro hdouble
        obtain ⟨hI,hcoef⟩ := PParabolic.Regularity.Internal.LocalEnergy.Hot.hot_doubling_coefficient_source k σ hkone hσpos
        have hℓ1 : ℓ 1=L/2 := by
          simp only [ℓ,Nat.sub_self,Finset.Icc_eq_empty_of_lt (by norm_num : (0:ℕ)<1),
            Finset.sum_empty,mul_zero,add_zero]
        have hbudget : volume (Q I) ≤ 5*volume (Q 1) := by
          change volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2 ×ˢ Ioo t1 (t1+ℓ I)) ≤
            5*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2 ×ˢ Ioo t1 (t1+ℓ 1))
          rw [hℓ1]
          exact PParabolic.Regularity.Internal.LocalEnergy.Hot.hot_rectangle_volume_ratio_source _ t1 (ℓ I) (L/2)
            (by positivity) ((hschedule I hI).2.2.1).le
        exact PParabolic.Regularity.Internal.LocalEnergy.Hot.hot_terminal_mass_from_doubling_source I (fun j => volume (E j))
          (k^(-σ)) (volume (Q 1)) (volume (Q I)) hI hcoef hmass hbudget hdouble
      have hglobalBranch : (∀ i : ℕ, 1 ≤ i → i ≤ I →
          (global i ∨ (i = I ∧ ∀ j : ℕ, 1 ≤ j → j < I →
            2*volume (E j) ≤ volume (E (j+1)))) →
          (∃ τ ∈ Ioo t1 (t1+ℓ i), PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u τ ∧
              ENNReal.ofReal β*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2) ≤
                volume {x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 2 | ki i < u (x,τ)}) ∧
            k^(1-σ*Real.log K/Real.log 2) ≤ ki i ∧ 1 ≤ ki i ∧
            ∃ τ ∈ Ioo 0 ((2:ℝ)^p.val+3+Db), PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u τ ∧
              ∀ᵐ x ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 4), bb ≤ u (x,τ)) := by
        intro i hi hiI halt
        have hcharged : ENNReal.ofReal β*volume (Q i) ≤ volume (E i) := by
          rcases halt with hg | ⟨hiEq,hdouble⟩
          · have hcoef : β ≤ (15:ℝ)^(-((n:ℝ)+p.val))*δ := by
              rw [hβeq]
              exact min_le_right _ _
            exact (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hcoef)
              (by positivity : (0:ℝ≥0∞)≤volume (Q i))).trans hg.2
          · have hm : ENNReal.ofReal (1/10:ℝ)*volume (Q i) ≤ volume (E i) := by
              rw [hiEq]
              exact hterminalMass hdouble
            exact (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hβ10)
              (by positivity : (0:ℝ≥0∞)≤volume (Q i))).trans hm
        obtain ⟨hlevel,_hrad⟩ := Wiener.LocalEnergy.Hot.hot_iteration_level_radius_lower_source
          p.val k K C2 C6 σ c ρ1 i hp hkone hKge hC2pos hc hσpos hC6eq hρ1Eq hiI
        have hexp : 0 < 1-σ*(Real.log K/Real.log 2) :=
          Wiener.LocalEnergy.Hot.hot_level_exponent_positive_source (Real.log K/Real.log 2) θ C6 σ
            (div_pos hlogK hlog2) hθ hC6 hσEq
        have hOne : 1 ≤ ki i := by
          have hpow : 1 ≤ k^(1-σ*Real.log K/Real.log 2) := by
            have hexp' : 0 ≤ 1-σ*Real.log K/Real.log 2 := by
              simpa only [mul_div_assoc] using hexp.le
            simpa only [Real.one_rpow] using
              Real.rpow_le_rpow (by norm_num : (0:ℝ)≤1) hkone.le hexp'
          exact hpow.trans hlevel
        obtain ⟨τ,hτ,hLeb,hden⟩ := Wiener.LocalEnergy.Hot.hot_rectangle_good_slice_source p
          (ki i) β t1 (ℓ i) hβpos (hℓPos i)
          (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 8 ×ˢ Ioo 0 (2*Th)) u G hweak
          (prod_mono subset_rfl (hQtime i hi)) hcharged
        have hτTb : τ ∈ Ioo 0 Tb := ⟨ht1Pos.trans hτ.1,
          (hτ.2.trans (hschedule i hi).2.2.2.1).trans_le (hschedule i hi).2.2.2.2.1⟩
        have hHorizon : Tb+Db < 2*Th := by linarith only [hTbDb,hThpos]
        have hplateau := Wiener.LocalEnergy.Hot.hot_centered_seed_plateau_source hn p hp β Tβ μhat (ki i) τ
          Tb Db Th u G hTβ hμhat hOne hτTb hDbpos (le_max_left _ _) hHorizon
          hweak htraceSource hden (fun s' T' N' hN hsT htrace hwindow hseed => by
            have hball : {x : PParabolic.Space n | PParabolic.spatialLength (x-0) < 4*2} ⊆
                {x : PParabolic.Space n | PParabolic.spatialLength x < 8} := by
              intro x hx
              simpa only [sub_zero,show (4:ℝ)*2=8 by norm_num] using hx
            have hstage := hscaledStep s' T' u G htrace 0 2 N' s' (by norm_num) hN
              ⟨le_rfl,hsT⟩ hball hwindow hseed
            simpa only [PParabolic.Regularity.LocalEnergy.Hot.spatialBall,show (2:ℝ)*2=4 by norm_num] using hstage.2)
        exact ⟨⟨τ,hτ,hLeb,hden⟩,hlevel,hOne,hplateau⟩
      have hconcentratedBranch : (∀ i : ℕ, 1 ≤ i → i ≤ I → concentrated i →
          ∃ (y : PParabolic.Space n) (τ : ℝ),
            y ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 3 ∧ τ ∈ Ioo t1 (t1+ℓ i) ∧ PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u τ ∧
            ENNReal.ofReal (c0*δ)*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y (ρi i)) ≤
              volume {x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall y (ρi i) | ki i < u (x,τ)} ∧
            (c/C2)^(1/p.val)*k^(-σ*C6) ≤ ρi i ∧
            (c/C2)^(θ/p.val)*k^(1/2:ℝ) ≤ ki i*(ρi i)^θ ∧
            (c/C2)^(θ/p.val) ≤ ki i*(ρi i)^θ ∧
            ∃ t ∈ Ioo 0 ((2:ℝ)^p.val+3+Dc), PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u t ∧
              ∀ᵐ x ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 4), bc ≤ u (x,t)) := by
        intro i hi hiI hcon
        obtain ⟨_hlevel,hradLower⟩ := Wiener.LocalEnergy.Hot.hot_iteration_level_radius_lower_source
          p.val k K C2 C6 σ c ρ1 i hp hkone hKge hC2pos hc hσpos hC6eq hρ1Eq hiI
        obtain ⟨hheight,hheight0⟩ := Wiener.LocalEnergy.Hot.hot_iteration_uniform_effective_height_source
          p.val k K C2 θ C6 σ c ρ1 i hp hkone hKge hC2pos hc hθ hσpos
          hC6eq hσEq hρ1Eq hiI
        have hheightInput : a^θ ≤ ki i*(ρi i)^θ := by rw [haPower]; exact hheight0
        have hstage : t1+ℓ i ≤ Tb :=
          (hschedule i hi).2.2.2.1.le.trans (hschedule i hi).2.2.2.2.1
        have hHorizon : Tb+Dc < 2*Th := by linarith only [hTbDc,hThpos]
        obtain ⟨y,τ,hy,hτ,hLeb,hden,hplateau⟩ :=
          Wiener.LocalEnergy.Hot.hot_concentrated_stage_application_source hn p hp (ki i) (ρi i) (c0*δ)
            t1 (ℓ i) Tb Th θ cδ (a^θ) Dc u G (hkiPos i) (hρiPos i)
            (hschedule i hi).2.2.2.2.2.1 hδeff hδeff1 ht1Pos (hℓPos i)
            hstage hDcpos hHorizon hweak htraceSource hcon
            (fun y τ hy htrace hden =>
              hprop y (ρi i) (ki i) (a^θ) τ hy (hρiPos i)
                ((hschedule i hi).2.2.2.2.2.1.trans (by norm_num))
                (hkiPos i) haθ hheightInput u G htrace hden)
        exact ⟨y,τ,hy,hτ,hLeb,hden,hradLower,hheight,hheight0,hplateau⟩
      have hExit : (∃ i : ℕ, 1 ≤ i ∧ i ≤ I ∧
          (((global i ∨ (i = I ∧ ∀ j : ℕ, 1 ≤ j → j < I →
            2*volume (E j) ≤ volume (E (j+1)))) ∧
            (∃ τ ∈ Ioo t1 (t1+ℓ i), PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u τ ∧
              ENNReal.ofReal β*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2) ≤
                volume {x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 2 | ki i < u (x,τ)}) ∧
            k^(1-σ*Real.log K/Real.log 2) ≤ ki i ∧ 1 ≤ ki i ∧
            ∃ τ ∈ Ioo 0 ((2:ℝ)^p.val+3+Db), PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u τ ∧
              ∀ᵐ x ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 4), bb ≤ u (x,τ)) ∨
          (concentrated i ∧ ∃ (y : PParabolic.Space n) (τ : ℝ),
            y ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 3 ∧ τ ∈ Ioo t1 (t1+ℓ i) ∧ PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u τ ∧
            ENNReal.ofReal (c0*δ)*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y (ρi i)) ≤
              volume {x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall y (ρi i) | ki i < u (x,τ)} ∧
            (c/C2)^(1/p.val)*k^(-σ*C6) ≤ ρi i ∧
            (c/C2)^(θ/p.val)*k^(1/2:ℝ) ≤ ki i*(ρi i)^θ ∧
            (c/C2)^(θ/p.val) ≤ ki i*(ρi i)^θ ∧
            ∃ t ∈ Ioo 0 ((2:ℝ)^p.val+3+Dc), PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u t ∧
              ∀ᵐ x ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 4), bc ≤ u (x,t)))) := by
        have hx : 0 < σ*Real.log k/Real.log 2 :=
          div_pos (mul_pos hσpos (Real.log_pos hkone)) hlog2
        have hI : 1 ≤ I := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hx).ne'
        obtain ⟨i,hi,hiI,hcases⟩ := Wiener.LocalEnergy.Hot.hot_finite_stopping_alternative_source I hI
          concentrated global (fun j => volume (E j))
          (fun j hj hjI hnc hng => (hstep j hj hjI hnc hng).2.2.2.2)
        rcases hcases with hc | hg | hterminal
        · exact ⟨i,hi,hiI,Or.inr ⟨hc,hconcentratedBranch i hi hiI hc⟩⟩
        · exact ⟨i,hi,hiI,Or.inl ⟨Or.inl hg,hglobalBranch i hi hiI (Or.inl hg)⟩⟩
        · exact ⟨i,hi,hiI,Or.inl ⟨Or.inr hterminal,
            hglobalBranch i hi hiI (Or.inr hterminal)⟩⟩
      have hPlateauEither :
          (∃ t ∈ Ioo 0 (Tb+Db), PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u t ∧
            ∀ᵐ x ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 4), bb ≤ u (x,t)) ∨
          (∃ t ∈ Ioo 0 (Tb+Dc), PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u t ∧
            ∀ᵐ x ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 4), bc ≤ u (x,t)) := by
        obtain ⟨i,_hi,_hiI,hcase⟩ := hExit
        rcases hcase with ⟨_halt,hbranch⟩ | ⟨_hc,hbranch⟩
        · exact Or.inl hbranch.2.2.2
        · obtain ⟨y,τ,_hy,_hτ,_hLeb,_hden,_hrad,_hheight,_hheight0,t,ht,hLebt,hplat⟩ := hbranch
          exact Or.inr ⟨t,ht,hLebt,hplat⟩
      obtain ⟨τ,hτ,hτLeb,hτBound,hτPlateau⟩ :=
        Wiener.LocalEnergy.Hot.hot_branch_plateau_merge_source p Tb Db Dc Th bb bc u hTbDb hTbDc hPlateauEither
      have hClock := PParabolic.Regularity.Internal.LocalEnergy.Hot.hot_terminal_small_level_clock_source p.val κ Th ϑ hp hκ hThpos hϑpos
        (hϑle.trans (min_le_right _ _))
      have hTwoLevel : 2*ϑ ≤ min bb bc := by
        have hbound := hϑle.trans (min_le_left _ _)
        linarith only [hbound]
      have hFinal := hSync Th τ ϑ (min bb bc) u G hThpos hϑpos hτ hClock hTwoLevel
        ⟨hweak,hnonneg,htop,hpaths,hslice⟩ hτPlateau
      exact ⟨hmass,hclock,hρpow,hschedule,hstep,hdelayed,hterminalMass,hglobalBranch,
        hconcentratedBranch,hExit,⟨τ,hτ,hτLeb,hτBound,hτPlateau,hClock⟩,hFinal⟩

end Wiener.LocalEnergy.Hot
