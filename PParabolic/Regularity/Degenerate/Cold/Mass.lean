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
import PParabolic.Regularity.Singular.Necessity.ExcessShiftSmoothing
import PParabolic.Regularity.Singular.GoodBottomComparisonSource
import PParabolic.Equation.Weak.Affine.AddConstant
import PParabolic.Regularity.Moser.Cutoff.Product
import PParabolic.Regularity.Entropy.Calculus.Holder
import PParabolic.Regularity.Degenerate.Cold.NegativeEnergy
import PParabolic.Regularity.Degenerate.PositiveLevelPersistence
import PParabolic.Regularity.Power.Distribution
import PParabolic.Regularity.Degenerate.Cold.ScaledMoments
import PParabolic.Regularity.Degenerate.Cold.Moments
import PParabolic.Regularity.Degenerate.Cold.GradientFactors
import PParabolic.Regularity.Degenerate.Cold.Gradient
import PParabolic.Regularity.Degenerate.Cold.MassTest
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

local notation3 "coldMoment" => (fun {n : ℕ} (v : PParabolic.Space n × ℝ → ℝ) (R S q : ℝ) =>
  ∫ z in PParabolic.euclideanBall R ×ˢ Ioo 0 S, (v z)^q)


local notation3 "coldLocalL2Path" => (fun {n : ℕ} (D : Set (PParabolic.Space n)) (a b : ℝ)
    (v : PParabolic.Space n × ℝ → ℝ) =>
  ∀ E : Set (PParabolic.Space n), IsOpen E → IsCompact (closure E) → closure E ⊆ D →
    ∀ t ∈ Ico a b,
      MemLp (fun x => v (x,t)) 2 (volume.restrict E) ∧
      Tendsto (fun tau => eLpNorm (fun x => v (x,tau)-v (x,t)) 2
        (volume.restrict E)) (𝓝[Ico a b] t) (𝓝 0))

-- exponent selection, finite-measure power comparison,
-- literal affine pullback, reverse Holder, affine Jacobian, time restriction.
private theorem cold_mass_slice_integrable {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p 0 ((2 : ℝ)^p.val) u G)
    (t : ℝ) (ht : t ∈ Ico (0 : ℝ) ((2 : ℝ)^p.val)) :
    IntegrableOn (fun x => u (x,t)) (PParabolic.euclideanBall (n := n) (5/4)) := by
  let D := PParabolic.euclideanBall (n := n) (5/4)
  have hspatial : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm,PParabolic.HilbertVec.ofVecL_apply] using
      (PParabolic.HilbertVec.ofVecL n).continuous.norm
  have hDcompact : IsCompact (closure D) :=
    (PParabolic.Analysis.isBounded_euclideanBall (5/4)).isCompact_closure
  have hclosure : closure D ⊆ {x : PParabolic.Space n | PParabolic.spatialLength x ≤ 5/4} :=
    closure_minimal (fun x hx => (show PParabolic.spatialLength x < 5/4 from hx).le)
      (isClosed_le hspatial continuous_const)
  have hD8 : closure D ⊆ PParabolic.euclideanBall (n := n) 8 := by
    intro x hx
    have hx' : PParabolic.spatialLength x ≤ 5/4 := hclosure hx
    change PParabolic.spatialLength x < 8
    exact lt_of_le_of_lt hx' (by norm_num)
  obtain ⟨hmem,_hpath⟩ := (PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace.Internal.l2_trace_on_compact (hu := hu) D hDcompact hD8 t ht)
  have hfinite : (volume.restrict D) Set.univ ≠ ∞ := by
    apply ne_of_lt
    simpa only [Measure.restrict_apply_univ] using
      (measure_mono subset_closure).trans_lt hDcompact.measure_lt_top
  have hL1 : MemLp (fun x => u (x,t)) 1 (volume.restrict D) :=
    hmem.mono_exponent_of_measure_support_ne_top
      (fun x hx => (hx (Set.mem_univ x)).elim) hfinite (by norm_num)
  exact memLp_one_iff_integrable.mp hL1



-- both scalar time profiles are genuinely integrable.
-- The mass profile uses the original bounded nonnegative energy path; the
-- flux profile uses the already proved real space-time flux integrability.

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_cold_mass_constant (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (sigma : ℝ) (hsigma : 0 < sigma) :
    ∃ C0 : ℝ, 0 < C0 ∧ ∀ (u : PParabolic.Space n × ℝ → ℝ)
      (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p 0 ((2 : ℝ)^p.val) u G →
      coldTail p.val sigma u →
      2*C0 ≤ (∫ x in PParabolic.euclideanBall (n := n) 1, u (x,0)) →
      ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
        IntegrableOn (fun x => u (x,t)) (PParabolic.euclideanBall (n := n) (5/4)) ∧
        C0 ≤ (∫ x in PParabolic.euclideanBall (n := n) (5/4), u (x,t)) := by
  obtain ⟨C0,C,hC0,hC,eta,heta,hetaCompact,hetaSupport,heta01,
      hetaPlateau,hetaGrad,hMassTest⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_cold_mass_test_constant n hn p hp sigma hsigma
  refine ⟨C0,hC0,?_⟩
  intro u G hu htail hmass
  have hMassData := hMassTest u G hu htail
  rcases hMassData with ⟨_hFint,_hInitial,_hFluxSmall,_hMassAE,hMassImp⟩
  have hLower := hMassImp hmass
  have hTbound : 2 ≤ (2 : ℝ)^p.val := by
    calc
      2 = (2 : ℝ)^1 := by norm_num [Real.rpow_one]
      _ ≤ (2 : ℝ)^p.val := Real.rpow_le_rpow_of_exponent_le
        (by norm_num) (by linarith only [hp])
  filter_upwards [hLower,ae_restrict_mem
    ((isOpen_Ioo : IsOpen (Ioo (0 : ℝ) 1)).measurableSet)] with t hmassBound ht
  have htT : t ∈ Ico (0 : ℝ) ((2 : ℝ)^p.val) :=
    ⟨ht.1.le,lt_of_lt_of_le (lt_trans ht.2 (by norm_num)) hTbound⟩
  exact ⟨Wiener.LocalEnergy.Degenerate.cold_mass_slice_integrable hn p u G hu t htT,hmassBound⟩

end Wiener.LocalEnergy.Degenerate
