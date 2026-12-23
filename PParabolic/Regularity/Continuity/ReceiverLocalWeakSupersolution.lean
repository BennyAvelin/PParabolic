/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Continuity.PositiveLevelPersistence
public import PParabolic.Regularity.Continuity.PositiveTraceGoodSlices
public import PParabolic.Regularity.Continuity.IntrinsicAffineEnergyTransport
import PParabolic.Analysis.FiniteGrid
import Mathlib.Tactic
import PParabolic.Regularity.Degenerate.ExponentialSupersolutionTransport
import PParabolic.Regularity.Degenerate.TraceQuarterProofSteps
import PParabolic.Regularity.Continuity.LocalSourceBounds
import PParabolic.Equation.Scaling.Measure
import PParabolic.Equation.Scaling.Norms
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Regularity
end Wiener.Resolutivity.Regularity

public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace Wiener.Resolutivity.Regularity

set_option linter.dupNamespace false in
/-- The source weak supersolution provides its literal raw energy carrier. -/
theorem _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.raw_weak_of_open_domain_supersolution {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    (hu : PParabolic.IsWeakSupersolution p U u) :
    ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u G ∧
      PParabolic.IsWeakSupersolutionWith p U u G := by
  obtain ⟨G, hG, hpos⟩ := hu.2
  have henergy : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G := by
    refine ⟨hu.1.1, hG.1, ?_⟩
    intro D hD hDc a b hab hsub
    have hc : closure (PParabolic.spaceTimeCylinder D a b) =
        closure D ×ˢ Icc a b := by
      rw [PParabolic.spaceTimeCylinder, closure_prod_eq, closure_Ioo hab.ne]
    apply hG.2 D hD a b hab
    · rw [hc]
      exact hDc.prod isCompact_Icc
    · simpa only [hc] using hsub
  exact ⟨G, hG, ⟨henergy, hpos⟩⟩

set_option linter.dupNamespace false in
/-- Restrict a raw open-domain supersolution to an open subset while preserving
the literal weak test inequality on that subset. -/
theorem _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.raw_weak_supersolution_restrict_open {n : ℕ} {p : PParabolic.Exponent}
    {U W : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n} (_hW : IsOpen W)
    (hWU : W ⊆ U)
    (hraw : PParabolic.IsWeakSupersolutionWith p U u G) :
    PParabolic.IsWeakSupersolutionWith p W u G := by
  have henergy : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p W u G := by
    refine ⟨?_, ?_, ?_⟩
    · exact hraw.1.1.mono_measure (Measure.restrict_mono hWU le_rfl)
    · exact hraw.1.2.1.mono_measure (Measure.restrict_mono hWU le_rfl)
    · intro D hD hDc a b hab hsub
      exact hraw.1.2.2 D hD hDc a b hab (hsub.trans hWU)
  refine ⟨henergy,?_⟩
  intro φ hφ
  let ψ : PParabolic.Analysis.smoothTestSubmodule U :=
    ⟨φ.val,φ.property.1,φ.property.2.1,φ.property.2.2.trans hWU⟩
  have hψ := hraw.2 ψ hφ
  have hW : (∫ z in W, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z) =
      ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
      p u G φ.val (fun hs => hz (φ.property.2.2 hs))
  have hU : (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ.val z) =
      ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
      p u G φ.val (fun hs => hz (hWU (φ.property.2.2 hs)))
  rw [hW, ← hU]
  exact hψ

/-- Local source energy on a compact cylinder gives the full L2 space-time
integrability needed for simultaneous one-sided slices when p is at least two. -/
private theorem dr72_source_l2_cylinder {n : ℕ} (p : PParabolic.Exponent) (hp2 : 2 ≤ p.val)
    (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsWeakSupersolution p U u)
    (hU : IsOpen U) (D : Set (PParabolic.Space n)) (a b : ℝ) (_hab : a < b)
    (hcyl : IsCompact (closure (PParabolic.spaceTimeCylinder D a b)))
    (hcover : closure (PParabolic.spaceTimeCylinder D a b) ⊆ U) :
    MemLp u 2 (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := by
  obtain ⟨G, _, hraw⟩ := PParabolic.Regularity.Internal.Resolutivity.Regularity.raw_weak_of_open_domain_supersolution hu
  have hclosed : closure (PParabolic.spaceTimeCylinder D a b) ⊆ U := hcover
  have hlocal := hraw.1.memLp_compact hU hcyl hclosed
  have hopen : MemLp u p.q
      (volume.restrict (PParabolic.spaceTimeCylinder D a b)) :=
    hlocal.1.mono_measure (Measure.restrict_mono subset_closure le_rfl)
  have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b =
      volume.restrict (PParabolic.spaceTimeCylinder D a b) := by
    change (volume.restrict D).prod (volume.restrict (Ioo a b)) =
      volume.restrict (D ×ˢ Ioo a b)
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  rw [← hmeasure] at hopen
  have hprod : MemLp u p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := by
    exact hopen
  have hpq : (2 : ℝ≥0∞) ≤ p.q := by
    simpa [PParabolic.Exponent.q] using ENNReal.ofReal_le_ofReal hp2
  have hbounded : Bornology.IsBounded (PParabolic.spaceTimeCylinder D a b) :=
    hcyl.isBounded.subset subset_closure
  have hfiniteSet : volume (PParabolic.spaceTimeCylinder D a b) < ⊤ :=
    hbounded.measure_lt_top
  have hfiniteRestrict : IsFiniteMeasure
      (volume.restrict (PParabolic.spaceTimeCylinder D a b)) :=
    isFiniteMeasure_restrict.mpr hfiniteSet.ne
  have hfinite : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) :=
    hmeasure ▸ hfiniteRestrict
  exact @MemLp.mono_exponent (PParabolic.Space n × ℝ) ℝ _
    (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) u
    inferInstance inferInstance 2 p.q hfinite hprod hpq

/-- Local energy gives the `Lp` space-time density on a compactly contained
bounded cylinder. -/
private theorem dr72_source_lp_cylinder {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsWeakSupersolution p U u)
    (hU : IsOpen U) (D : Set (PParabolic.Space n)) (a b : ℝ) (_hab : a < b)
    (hcyl : IsCompact (closure (PParabolic.spaceTimeCylinder D a b)))
    (hcover : closure (PParabolic.spaceTimeCylinder D a b) ⊆ U) :
    MemLp u p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := by
  obtain ⟨G, _, hraw⟩ := PParabolic.Regularity.Internal.Resolutivity.Regularity.raw_weak_of_open_domain_supersolution hu
  have hlocal := hraw.1.memLp_compact hU hcyl hcover
  have hopen : MemLp u p.q
      (volume.restrict (PParabolic.spaceTimeCylinder D a b)) :=
    hlocal.1.mono_measure (Measure.restrict_mono subset_closure le_rfl)
  have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b =
      volume.restrict (PParabolic.spaceTimeCylinder D a b) := by
    change (volume.restrict D).prod (volume.restrict (Ioo a b)) =
      volume.restrict (D ×ˢ Ioo a b)
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  rw [← hmeasure] at hopen
  exact hopen

/-- A finite Euclidean-ball cover of the open coordinate cube with centers
inside that cube. -/
private theorem dr72_finite_cube_ball_cover {n : ℕ} :
    ∃ S : Finset {z : PParabolic.Space n // ∀ i, |z i| < 1},
      ∀ x : PParabolic.Space n, (∀ i, |x i| < 1) →
        ∃ z ∈ S, x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4) := by
  classical
  let K1 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 1}
  let C : Set (PParabolic.Space n) := {x | ∀ i, ‖x i‖ ≤ 1}
  have hC : IsCompact C := by
    convert isCompact_pi_infinite (fun _ : Fin n => isCompact_closedBall (0 : ℝ) 1)
      using 1
    ext x
    simp only [C, Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right,
      Real.norm_eq_abs]
  have hKC : K1 ⊆ C := by
    intro x hx i
    simpa [C, Real.norm_eq_abs] using (le_of_lt (hx i))
  have hKcompact : IsCompact (closure K1) :=
    hC.of_isClosed_subset isClosed_closure (closure_minimal hKC hC.isClosed)
  let centers : {x : PParabolic.Space n // x ∈ closure K1} → Set (PParabolic.Space n) :=
    fun x => PParabolic.FunctionSpaces.quantitativePhysicalBall x.1 (1/8)
  have hcover₀ : closure K1 ⊆ ⋃ x : {x : PParabolic.Space n // x ∈ closure K1}, centers x := by
    intro x hx
    have hself : x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall x (1/8) := by
      change PParabolic.spatialLength (x-x) < 1/8
      rw [sub_self, PParabolic.Analysis.spatialLength_eq_norm]
      simp
    exact mem_iUnion.mpr ⟨⟨x,hx⟩, hself⟩
  obtain ⟨S₀, hS₀⟩ := hKcompact.elim_finite_subcover centers
    (fun _ => PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall _ _)
    hcover₀
  have hnear : ∀ x : {x : PParabolic.Space n // x ∈ closure K1},
      ∃ z : {z : PParabolic.Space n // z ∈ K1},
        (x : PParabolic.Space n) ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/8) := by
    intro x
    have hself : (x : PParabolic.Space n) ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall (x : PParabolic.Space n) (1/8) := by
      change PParabolic.spatialLength ((x : PParabolic.Space n)-(x : PParabolic.Space n)) < 1/8
      rw [sub_self, PParabolic.Analysis.spatialLength_eq_norm]
      simp
    have hnb : PParabolic.FunctionSpaces.quantitativePhysicalBall (x : PParabolic.Space n) (1/8) ∈ 𝓝 (x : PParabolic.Space n) :=
      (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall (x : PParabolic.Space n) (1/8)).mem_nhds hself
    obtain ⟨z, hzx, hzK⟩ := mem_closure_iff.mp x.property
      (PParabolic.FunctionSpaces.quantitativePhysicalBall (x : PParabolic.Space n) (1/8))
      (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall (x : PParabolic.Space n) (1/8)) hself
    refine ⟨⟨z, hzK⟩, ?_⟩
    change PParabolic.spatialLength ((x : PParabolic.Space n)-z) < 1/8
    change PParabolic.spatialLength (z-(x : PParabolic.Space n)) < 1/8 at hzx
    have hsymm : PParabolic.spatialLength ((x : PParabolic.Space n)-z) = PParabolic.spatialLength (z-(x : PParabolic.Space n)) := by
      rw [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.Analysis.spatialLength_eq_norm]
      have hleft : PParabolic.HilbertVec.ofVec ((x : PParabolic.Space n)-z) =
          PParabolic.HilbertVec.ofVec (x : PParabolic.Space n)-PParabolic.HilbertVec.ofVec z := by
        apply PiLp.ext
        intro i
        simp [PParabolic.HilbertVec.ofVec]
      have hright : PParabolic.HilbertVec.ofVec (z-(x : PParabolic.Space n)) =
          PParabolic.HilbertVec.ofVec z-PParabolic.HilbertVec.ofVec (x : PParabolic.Space n) := by
        apply PiLp.ext
        intro i
        simp [PParabolic.HilbertVec.ofVec]
      rw [hleft, hright, norm_sub_rev]
    rw [hsymm]
    exact hzx
  let center : {x : PParabolic.Space n // x ∈ closure K1} → {z : PParabolic.Space n // z ∈ K1} :=
    fun x => Classical.choose (hnear x)
  have hcenter (x : {x : PParabolic.Space n // x ∈ closure K1}) :
      (x : PParabolic.Space n) ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall (center x).1 (1/8) :=
    (Classical.choose_spec (hnear x))
  refine ⟨S₀.image center, ?_⟩
  intro x hx
  obtain ⟨z, hzS, hxz⟩ := mem_iUnion₂.mp (hS₀ (subset_closure hx))
  refine ⟨center z, Finset.mem_image.mpr ⟨z, hzS, rfl⟩, ?_⟩
  have htri : PParabolic.spatialLength (x-(center z).1) ≤
      PParabolic.spatialLength (x-(z : PParabolic.Space n)) + PParabolic.spatialLength ((z : PParabolic.Space n)-(center z).1) := by
    calc
      PParabolic.spatialLength (x-(center z).1) =
          ‖PParabolic.HilbertVec.ofVec (x-(center z).1)‖ := PParabolic.Analysis.spatialLength_eq_norm _
      _ = ‖PParabolic.HilbertVec.ofVec (x-(z : PParabolic.Space n)) +
          PParabolic.HilbertVec.ofVec ((z : PParabolic.Space n)-(center z).1)‖ := by
        congr 1
        apply PiLp.ext
        intro i
        simp
      _ ≤ ‖PParabolic.HilbertVec.ofVec (x-(z : PParabolic.Space n))‖ +
          ‖PParabolic.HilbertVec.ofVec ((z : PParabolic.Space n)-(center z).1)‖ := norm_add_le _ _
      _ = PParabolic.spatialLength (x-(z : PParabolic.Space n)) +
          PParabolic.spatialLength ((z : PParabolic.Space n)-(center z).1) := by
        rw [← PParabolic.Analysis.spatialLength_eq_norm, ← PParabolic.Analysis.spatialLength_eq_norm]
  have hxz' : PParabolic.spatialLength (x-(z : PParabolic.Space n)) < 1/8 := by
    change x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall (z : PParabolic.Space n) (1/8) at hxz
    change PParabolic.spatialLength (x-(z : PParabolic.Space n)) < 1/8 at hxz
    exact hxz
  have hzc : PParabolic.spatialLength ((z : PParabolic.Space n)-(center z).1) < 1/8 := by
    have h := hcenter z
    change (z : PParabolic.Space n) ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall (center z).1 (1/8) at h
    change PParabolic.spatialLength ((z : PParabolic.Space n)-(center z).1) < 1/8 at h
    exact h
  change PParabolic.spatialLength (x-(center z).1) < 1/4
  linarith

/-- The intrinsic constants and terminal-time choice for the persistence
estimate. -/
private theorem dr72_persistence_clock_parameters (p : PParabolic.Exponent) (C gamma : ℝ)
    (hC : 0 < C) (hgamma : 0 < gamma) (hgamma1 : gamma ≤ 1) :
    let r : ℝ := 1/4
    let k : ℝ := 1/2
    let Dgamma : ℝ := k^(2-p.val)*gamma^(p.val+1)*r^p.val/C
    let c : ℝ := min (1/2) (Dgamma/2)
    let gammaStar : ℝ := gamma*(c/(4*Dgamma))^(1/(p.val+1))
    0 < Dgamma ∧ 0 < c ∧ c ≤ 1/2 ∧ c ≤ Dgamma/2 ∧
      0 < gammaStar ∧ gammaStar ≤ gamma ∧ gamma ≤ 1 ∧ gammaStar ≤ 1 ∧
      (∀ delta : ℝ, c/4 < delta → delta < c →
        let gammaDelta : ℝ := gamma*(delta/Dgamma)^(1/(p.val+1))
        gammaStar ≤ gammaDelta ∧ gammaDelta ≤ gamma ∧ gammaDelta ≤ 1 ∧
          k^(2-p.val)*gammaDelta^(p.val+1)*r^p.val/C = delta) := by
  dsimp only
  let r : ℝ := 1/4
  let k : ℝ := 1/2
  let Dgamma : ℝ := k^(2-p.val)*gamma^(p.val+1)*r^p.val/C
  let c : ℝ := min (1/2) (Dgamma/2)
  let gammaStar : ℝ := gamma*(c/(4*Dgamma))^(1/(p.val+1))
  have hp : 0 < p.val+1 := by linarith [p.one_lt]
  have ha : 0 < 1/(p.val+1) := one_div_pos.mpr hp
  have hk : 0 < k := by norm_num [k]
  have hr : 0 < r := by norm_num [r]
  have hD : 0 < Dgamma := by
    dsimp [Dgamma]
    positivity
  have hc : 0 < c := by
    dsimp [c]
    exact lt_min (by norm_num) (by positivity)
  have hc1 : c ≤ (1:ℝ)/2 := by
    dsimp [c]
    exact min_le_left _ _
  have hcD : c ≤ Dgamma/2 := by
    dsimp [c]
    exact min_le_right _ _
  have hratio0 : 0 < c/(4*Dgamma) := by positivity
  have hratio1 : c/(4*Dgamma) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have hstarpos : 0 < gammaStar := by
    dsimp [gammaStar]
    positivity
  have hstarle : gammaStar ≤ gamma := by
    dsimp [gammaStar]
    have hpow : (c/(4*Dgamma))^(1/(p.val+1)) ≤ 1 := by
      calc
        (c/(4*Dgamma))^(1/(p.val+1)) ≤ (1:ℝ)^(1/(p.val+1)) :=
          Real.rpow_le_rpow hratio0.le hratio1 ha.le
        _ = 1 := Real.one_rpow _
    calc
      gamma*(c/(4*Dgamma))^(1/(p.val+1)) ≤ gamma*1 :=
        mul_le_mul_of_nonneg_left hpow hgamma.le
      _ = gamma := by ring
  have hstar1 : gammaStar ≤ 1 := hstarle.trans hgamma1
  refine ⟨hD,hc,hc1,hcD,hstarpos,hstarle,hgamma1,hstar1,?_⟩
  intro delta hdeltaLo hdeltaHi
  let gammaDelta : ℝ := gamma*(delta/Dgamma)^(1/(p.val+1))
  have hdeltaPos : 0 < delta := by linarith [hc]
  have hratioLo : c/(4*Dgamma) < delta/Dgamma := by
    calc
      c/(4*Dgamma) < (4*delta)/(4*Dgamma) :=
        (div_lt_div_iff_of_pos_right (by positivity)).2 (by linarith)
      _ = delta/Dgamma := by field_simp
  have hratioHi : delta/Dgamma < 1 := by
    rw [div_lt_one (by positivity)]
    exact hdeltaHi.trans_le (by linarith [hcD])
  have hratioDPos : 0 < delta/Dgamma := by positivity
  have hgammaDeltaLo : gammaStar ≤ gammaDelta := by
    dsimp [gammaStar,gammaDelta]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (le_of_lt hratio0) hratioLo.le ha.le) hgamma.le
  have hgammaDeltaHi : gammaDelta ≤ gamma := by
    dsimp [gammaDelta]
    have hpow : (delta/Dgamma)^(1/(p.val+1)) ≤ 1 := by
      calc
        (delta/Dgamma)^(1/(p.val+1)) ≤ (1:ℝ)^(1/(p.val+1)) :=
          Real.rpow_le_rpow (le_of_lt hratioDPos) hratioHi.le ha.le
        _ = 1 := Real.one_rpow _
    calc
      gamma*(delta/Dgamma)^(1/(p.val+1)) ≤ gamma*1 :=
        mul_le_mul_of_nonneg_left hpow hgamma.le
      _ = gamma := by ring
  have hclock : k^(2-p.val)*gammaDelta^(p.val+1)*r^p.val/C = delta := by
    have hexp : (p.val+1)*(1/(p.val+1)) = (1:ℝ) := by field_simp
    have hexp' : (1/(p.val+1))*(p.val+1) = (1:ℝ) := by field_simp
    have hpow : ((delta/Dgamma)^(1/(p.val+1)))^(p.val+1) = delta/Dgamma := by
      rw [← Real.rpow_mul (le_of_lt hratioDPos) (1/(p.val+1)) (p.val+1), hexp',
        Real.rpow_one]
    have hgammaPower :
        (gamma*(delta/Dgamma)^(1/(p.val+1)))^(p.val+1) =
          gamma^(p.val+1)*(delta/Dgamma) := by
      rw [Real.mul_rpow hgamma.le (Real.rpow_nonneg (le_of_lt hratioDPos) _), hpow]
    dsimp [gammaDelta]
    rw [hgammaPower]
    dsimp [Dgamma]
    dsimp [k,r]
    field_simp [ne_of_gt hC]
  exact ⟨hgammaDeltaLo,hgammaDeltaHi,hgammaDeltaHi.trans hgamma1,hclock⟩

/-- The source unit cube has finite positive Lebesgue measure. -/
private theorem dr72_unit_cube_volume {n : ℕ} :
    0 < volume ({x : PParabolic.Space n | ∀ i, |x i| < 1}) ∧
      volume ({x : PParabolic.Space n | ∀ i, |x i| < 1}) < ⊤ := by
  have hcube : ({x : PParabolic.Space n | ∀ i, |x i| < 1}) =
      PParabolic.Analysis.Internal.FiniteGrid.gridCell (fun _ : Fin n => (-1 : ℝ)) 2 := by
    ext x
    simp only [PParabolic.Analysis.Internal.FiniteGrid.mem_gridCell]
    constructor
    · intro hx i
      rcases abs_lt.mp (hx i) with ⟨hlo,hhi⟩
      exact ⟨hlo, by linarith⟩
    · intro hx i
      rcases hx i with ⟨hlo,hhi⟩
      exact abs_lt.mpr ⟨hlo, by linarith⟩
  rw [hcube, PParabolic.Analysis.Internal.FiniteGrid.volume_gridCell (fun _ : Fin n => (-1 : ℝ)) (by norm_num)]
  exact ⟨ENNReal.ofReal_pos.mpr (pow_pos (by norm_num) n), ENNReal.ofReal_lt_top⟩

/-- The fixed source ball has finite positive measure. -/
private theorem dr72_unit_ball_volume {n : ℕ} :
    0 < volume (PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) (1/4)) ∧
      volume (PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) (1/4)) < ⊤ := by
  have hpos : 0 < volume (PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) (1/4)) :=
    (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall (0 : PParabolic.Space n) (1/4)).measure_pos volume
      ⟨0, by change PParabolic.spatialLength (0-0) < 1/4; rw [sub_self, PParabolic.Analysis.spatialLength_eq_norm]; simp⟩
  exact ⟨hpos, (PParabolic.FunctionSpaces.Internal.isBounded_quantitativePhysicalBall (0 : PParabolic.Space n) (1/4)).measure_lt_top⟩

/-- Translation does not change the measure of a physical ball. -/
private theorem dr72_physical_ball_volume_center_eq {n : ℕ} (z : PParabolic.Space n) (R : ℝ) :
    volume (PParabolic.FunctionSpaces.quantitativePhysicalBall z R) =
      volume (PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) R) := by
  have himage : PParabolic.Equation.LocalEnergy.Scaling.affineSpace z 1 ''
      PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) R =
      PParabolic.FunctionSpaces.quantitativePhysicalBall z R := by
    ext x
    constructor
    · rintro ⟨w,hw,rfl⟩
      change PParabolic.spatialLength ((z+(1:ℝ)•w)-z) < R
      have heq : (z+(1:ℝ)•w)-z = w := by ext i; simp
      rw [heq]
      change PParabolic.spatialLength (w-0) < R at hw
      simpa using hw
    · intro hx
      refine ⟨x-z, ?_, ?_⟩
      · change PParabolic.spatialLength ((x-z)-0) < R
        change PParabolic.spatialLength (x-z) < R at hx
        simpa using hx
      · change z + (1:ℝ) • (x-z) = x
        simp
  have hv := PParabolic.Regularity.Internal.LocalEnergy.Weak.affineSpace_volume_image z 1
    (by norm_num : (0:ℝ)<1) (PParabolic.FunctionSpaces.quantitativePhysicalBall (0:PParabolic.Space n) R)
  rw [himage] at hv
  simpa using hv

/-- A nonempty finite ball cover of the unit cube has a member whose intersection with
`E` carries at least `α / (2 * card S)` times the cube volume, if `E` lies in the cube
and has measure at least `α / 2` times the cube volume. -/
private theorem dr72_cover_donor_ball_share {n : ℕ}
    (S : Finset {z : PParabolic.Space n // ∀ i, |z i| < 1})
    (hS : S.Nonempty) (E : Set (PParabolic.Space n))
    (hEK : E ⊆ {x : PParabolic.Space n | ∀ i, |x i| < 1})
    (hcover : ∀ x : PParabolic.Space n, (∀ i, |x i| < 1) →
      ∃ z ∈ S, x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4))
    (alpha : ℝ) (halpha : 0 < alpha)
    (hmass : ENNReal.ofReal (alpha/2) *
      volume {x : PParabolic.Space n | ∀ i, |x i| < 1} ≤ volume E) :
    ∃ z ∈ S,
      ENNReal.ofReal (alpha/(2*(S.card:ℝ))) *
        volume {x : PParabolic.Space n | ∀ i, |x i| < 1} ≤
          volume (E ∩ PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4)) := by
  classical
  let K1 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 1}
  let Sub := {z : PParabolic.Space n // ∀ i, |z i| < 1}
  let T : Type := {z : Sub // z ∈ S}
  have hcardPos : 0 < S.card := Finset.card_pos.mpr hS
  have halphaHalf : 0 < alpha/2 := by positivity
  have hKfinite : volume K1 < ⊤ := by
    rw [(show K1 = PParabolic.Analysis.Internal.FiniteGrid.gridCell (fun _ : Fin n => (-1:ℝ)) 2 by
      ext x
      simp only [PParabolic.Analysis.Internal.FiniteGrid.mem_gridCell]
      constructor
      · intro hx i
        rcases abs_lt.mp (hx i) with ⟨hlo,hhi⟩
        exact ⟨hlo, by linarith⟩
      · intro hx i
        rcases hx i with ⟨hlo,hhi⟩
        exact abs_lt.mpr ⟨hlo, by linarith⟩),
      PParabolic.Analysis.Internal.FiniteGrid.volume_gridCell (fun _ : Fin n => (-1:ℝ)) (by norm_num)]
    exact ENNReal.ofReal_lt_top
  have hEfinite : volume E < ⊤ := (measure_mono hEK).trans_lt hKfinite
  have hcoverE : E ⊆ ⋃ z ∈ S, E ∩ PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4) := by
    intro x hx
    obtain ⟨z,hzS,hzx⟩ := hcover x (hEK hx)
    exact mem_iUnion₂.mpr ⟨z,hzS,⟨hx,hzx⟩⟩
  have hbi : volume E ≤
      ∑' z : T, volume (E ∩ PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4)) := by
    calc
      volume E ≤ volume (⋃ z ∈ S, E ∩ PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4)) :=
        measure_mono hcoverE
      _ ≤ ∑' z : T, volume (E ∩ PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4)) := by
        exact measure_biUnion_le volume (to_countable (S : Set Sub)) _
  by_contra hnone
  have hlt (z : T) :
      volume (E ∩ PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4)) <
        ENNReal.ofReal (alpha/(2*(S.card:ℝ))) * volume K1 := by
    have hn : ¬ ENNReal.ofReal (alpha/(2*(S.card:ℝ))) * volume K1 ≤
        volume (E ∩ PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4)) := by
      intro h
      exact hnone ⟨z.1,z.2,h⟩
    exact lt_of_not_ge hn
  have hEiFinite (z : T) : volume (E ∩ PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4)) < ⊤ :=
    (measure_mono inter_subset_left).trans_lt hEfinite
  have hsumFinite :
      (∑' z : T, volume (E ∩ PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4))) < ⊤ := by
    rw [tsum_fintype]
    exact ENNReal.sum_lt_top.mpr (fun z _hz => hEiFinite z)
  have hbiReal : (volume E).toReal ≤
      ∑ z : T, (volume (E ∩ PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4))).toReal := by
    have h := ENNReal.toReal_mono hsumFinite.ne hbi
    rw [tsum_fintype, ENNReal.toReal_sum (fun z _ => (hEiFinite z).ne)] at h
    exact h
  have hltReal (z : T) :
      (volume (E ∩ PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4))).toReal <
        (ENNReal.ofReal (alpha/(2*(S.card:ℝ))) * volume K1).toReal := by
    exact (ENNReal.toReal_lt_toReal (hEiFinite z).ne
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hKfinite.ne)).2 (hlt z)
  have hsumltReal :
      (∑ z : T, (volume (E ∩ PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4))).toReal) <
        ∑ z : T, (ENNReal.ofReal (alpha/(2*(S.card:ℝ))) * volume K1).toReal := by
    have hTne : Nonempty T := by
      rcases hS with ⟨z,hz⟩
      exact ⟨⟨z,hz⟩⟩
    apply Finset.sum_lt_sum_of_nonempty
      (Finset.univ_nonempty_iff.mpr hTne)
    intro z _hz
    exact hltReal z
  have htargetReal :
      (ENNReal.ofReal (alpha/(2*(S.card:ℝ))) * volume K1).toReal =
        alpha/(2*(S.card:ℝ)) * (volume K1).toReal := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  have hsumTarget :
      ∑ z : T, (ENNReal.ofReal (alpha/(2*(S.card:ℝ))) * volume K1).toReal =
        alpha/2 * (volume K1).toReal := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, htargetReal]
    have hreal : (S.card:ℝ)*(alpha/(2*(S.card:ℝ))) = alpha/2 := by
      field_simp [ne_of_gt (Nat.cast_pos.mpr hcardPos)]
    calc
      (S.card:ℝ)*(alpha/(2*(S.card:ℝ))*(volume K1).toReal) =
          ((S.card:ℝ)*(alpha/(2*(S.card:ℝ))))*(volume K1).toReal := by ring
      _ = alpha/2*(volume K1).toReal := by rw [hreal]
  have hmassReal : alpha/2 * (volume K1).toReal ≤ (volume E).toReal := by
    have h := ENNReal.toReal_mono hEfinite.ne hmass
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal halphaHalf.le] using h
  have hcontra : alpha/2 * (volume K1).toReal < alpha/2 * (volume K1).toReal := by
    calc
      alpha/2 * (volume K1).toReal ≤ (volume E).toReal := hmassReal
      _ ≤ ∑ z : T, (volume (E ∩ PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4))).toReal := hbiReal
      _ < ∑ z : T,
        (ENNReal.ofReal (alpha/(2*(S.card:ℝ))) * volume K1).toReal := hsumltReal
      _ = alpha/2 * (volume K1).toReal := hsumTarget
  exact (lt_irrefl _ hcontra)

/-- With a nonempty finite cover of the unit cube by radius-quarter balls and a subset occupying at
least the prescribed α/2 fraction of the cube, the explicit positive γ gives a ball-volume lower
bound for the intersection with one cover member. -/
private theorem dr72_cover_donor_ball_share_gamma {n : ℕ}
    (S : Finset {z : PParabolic.Space n // ∀ i, |z i| < 1}) (hS : S.Nonempty)
    (alpha : ℝ) (halpha : 0 < alpha) (_halpha1 : alpha < 1) :
    let K1 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 1}
    let V : ℝ := (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) (1/4))).toReal
    let gamma : ℝ := min (1/2) (alpha*(volume K1).toReal/(4*(S.card:ℝ)*V))
    0 < gamma ∧ gamma ≤ 1 ∧
      (∀ (E : Set (PParabolic.Space n)), E ⊆ K1 →
        (∀ x : PParabolic.Space n, (∀ i, |x i| < 1) →
          ∃ z ∈ S, x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4)) →
        ENNReal.ofReal (alpha/2)*volume K1 ≤ volume E →
        ∃ z ∈ S, ENNReal.ofReal gamma *
          volume (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4)) ≤
            volume (E ∩ PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4))) := by
  dsimp only
  let K1 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 1}
  let V : ℝ := (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) (1/4))).toReal
  let gamma : ℝ := min (1/2) (alpha*(volume K1).toReal/(4*(S.card:ℝ)*V))
  have hVfinite : volume (PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) (1/4)) < ⊤ :=
    (dr72_unit_ball_volume (n := n)).2
  have hVpos : 0 < V := by
    dsimp [V]
    exact ENNReal.toReal_pos (ne_of_gt (dr72_unit_ball_volume (n := n)).1)
      hVfinite.ne
  have hKfinite : volume K1 < ⊤ := by
    dsimp [K1]
    exact (dr72_unit_cube_volume (n := n)).2
  have hKpos : 0 < (volume K1).toReal := by
    have hKne : volume K1 ≠ 0 := (dr72_unit_cube_volume (n := n)).1.ne'
    exact ENNReal.toReal_pos hKne hKfinite.ne
  have hm : 0 < (S.card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hS)
  have hcoeffNonneg : 0 ≤ alpha/(2*(S.card:ℝ)) :=
    div_nonneg (le_of_lt halpha) (mul_nonneg (by norm_num) (le_of_lt hm))
  have hgamma : 0 < gamma := by
    dsimp [gamma]
    apply lt_min (by norm_num)
    exact div_pos (mul_pos halpha hKpos) (by positivity)
  have hgamma1 : gamma ≤ 1 := by
    dsimp [gamma]
    exact (min_le_left _ _).trans (by norm_num)
  refine ⟨hgamma,hgamma1,?_⟩
  intro E hEK hcover hmass
  obtain ⟨z,hzS,hzMass⟩ := dr72_cover_donor_ball_share S hS E hEK hcover alpha halpha hmass
  have hballVol : volume (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4)) =
      volume (PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) (1/4)) :=
    dr72_physical_ball_volume_center_eq z.1 (1/4)
  have hgammaLe : gamma ≤ alpha*(volume K1).toReal/(4*(S.card:ℝ)*V) := by
    dsimp [gamma]
    exact min_le_right _ _
  have hcoeff : gamma*V ≤ alpha/(2*(S.card:ℝ))*(volume K1).toReal := by
    calc
      gamma*V ≤ (alpha*(volume K1).toReal/(4*(S.card:ℝ)*V))*V :=
        mul_le_mul_of_nonneg_right hgammaLe (le_of_lt hVpos)
      _ = alpha*(volume K1).toReal/(4*(S.card:ℝ)) := by field_simp
      _ ≤ alpha/(2*(S.card:ℝ))*(volume K1).toReal := by
        have hm' : 0 < 2*(S.card:ℝ) := by positivity
        field_simp
        nlinarith
  have hball0 : volume (PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) (1/4)) =
      ENNReal.ofReal V := by
    dsimp [V]
    exact (ENNReal.ofReal_toReal hVfinite.ne).symm
  have hKreal : ENNReal.ofReal (volume K1).toReal = volume K1 :=
    ENNReal.ofReal_toReal hKfinite.ne
  have hmassCoeff : ENNReal.ofReal gamma *
      volume (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4)) ≤
        ENNReal.ofReal (alpha/(2*(S.card:ℝ))) * volume K1 := by
    calc
      ENNReal.ofReal gamma * volume (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4)) =
          ENNReal.ofReal (gamma*V) := by
        rw [hballVol,hball0, ← ENNReal.ofReal_mul (le_of_lt hgamma)]
      _ ≤ ENNReal.ofReal (alpha/(2*(S.card:ℝ))*(volume K1).toReal) :=
        ENNReal.ofReal_le_ofReal hcoeff
      _ = ENNReal.ofReal (alpha/(2*(S.card:ℝ))) * volume K1 := by
        calc
          ENNReal.ofReal (alpha/(2*(S.card:ℝ))*(volume K1).toReal) =
              ENNReal.ofReal (alpha/(2*(S.card:ℝ))) *
                ENNReal.ofReal (volume K1).toReal :=
            ENNReal.ofReal_mul hcoeffNonneg
          _ = ENNReal.ofReal (alpha/(2*(S.card:ℝ))) * volume K1 := by
            exact congrArg
              (fun q : ENNReal => ENNReal.ofReal (alpha/(2*(S.card:ℝ))) * q)
              hKreal
  exact ⟨z,hzS,hmassCoeff.trans hzMass⟩

/-- Almost every time in a bounded cube cylinder is an actual one-sided L2
Lebesgue slice on the full cube. -/
private theorem dr72_ae_l2_slices_on_K16 {n : ℕ} (a b : ℝ) (_hab : a < b)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hu : MemLp u 2 (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
      {x : PParabolic.Space n | ∀ i, |x i| < 16} a b)) :
    ∀ᵐ t ∂volume.restrict (Ioo a b),
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
          {x : PParabolic.Space n | ∀ i, |x i| < 16} u t 1 ∧
        PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
          {x : PParabolic.Space n | ∀ i, |x i| < 16} u t (-1) := by
  let K16 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 16}
  let C16 : Set (PParabolic.Space n) := {x | ∀ i, ‖x i‖ ≤ 16}
  have hC16 : IsCompact C16 := by
    convert isCompact_pi_infinite (fun _ : Fin n =>
      isCompact_closedBall (0 : ℝ) 16) using 1
    ext x
    simp only [C16, Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right,
      Real.norm_eq_abs]
  have hKC16 : K16 ⊆ C16 := by
    intro x hx i
    simpa [C16, Real.norm_eq_abs] using (le_of_lt (hx i))
  have hKcompact : IsCompact (closure K16) :=
    hC16.of_isClosed_subset isClosed_closure (closure_minimal hKC16 hC16.isClosed)
  have hKfinite : volume K16 < ⊤ :=
    (hKcompact.isBounded.subset subset_closure).measure_lt_top
  let : IsFiniteMeasure (volume.restrict K16) := isFiniteMeasure_restrict.mpr hKfinite.ne
  exact PParabolic.Regularity.Internal.LocalEnergy.Degenerate.ae_original_l2_lebesgue_slices
    K16 hKfinite.ne a b u (by simpa [K16] using hu)

/-- The original supersolution supplies the common full-measure L2 slice set
on the normalization cube over the interval on which it is assumed defined. -/
private theorem dr72_source_ae_l2_slices_on_K16 {n : ℕ} (p : PParabolic.Exponent)
    (hp2 : 2 ≤ p.val) (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsWeakSupersolution p U u)
    (hU : IsOpen U) (c : ℝ) (hc : 0 < c)
    (hcover : closure (PParabolic.spaceTimeCylinder
        {x : PParabolic.Space n | ∀ i, |x i| < 16} 0 c) ⊆ U) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 c),
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
          {x : PParabolic.Space n | ∀ i, |x i| < 16} u t 1 ∧
        PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
          {x : PParabolic.Space n | ∀ i, |x i| < 16} u t (-1) := by
  let K16 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 16}
  let C16 : Set (PParabolic.Space n) := {x | ∀ i, ‖x i‖ ≤ 16}
  have hC16 : IsCompact C16 := by
    convert isCompact_pi_infinite (fun _ : Fin n => isCompact_closedBall (0 : ℝ) 16)
      using 1
    ext x
    simp only [C16, Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right,
      Real.norm_eq_abs]
  have hKC16 : K16 ⊆ C16 := by
    intro x hx i
    simpa [C16, Real.norm_eq_abs] using (le_of_lt (hx i))
  have hKcompact : IsCompact (closure K16) :=
    hC16.of_isClosed_subset isClosed_closure (closure_minimal hKC16 hC16.isClosed)
  have hclosure : closure (PParabolic.spaceTimeCylinder K16 0 c) =
      closure K16 ×ˢ Icc 0 c := by
    rw [PParabolic.spaceTimeCylinder, closure_prod_eq, closure_Ioo hc.ne]
  have hcompact : IsCompact (closure (PParabolic.spaceTimeCylinder K16 0 c)) := by
    rw [hclosure]
    exact hKcompact.prod isCompact_Icc
  have hmem := dr72_source_l2_cylinder p hp2 U u hu hU K16 0 c hc hcompact hcover
  exact dr72_ae_l2_slices_on_K16 0 c hc u hmem

/-- On the normalized time interval, the original source has a jointly
measurable representative with L2 product data and the same actual slices
almost everywhere. -/
private theorem dr72_scaled_source_profile {n : ℕ} (p : PParabolic.Exponent) (hp2 : 2 ≤ p.val)
    (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsWeakSupersolution p U u)
    (hU : IsOpen U) (c : ℝ) (hc : 0 < c)
    (hcover : closure (PParabolic.spaceTimeCylinder
        {x : PParabolic.Space n | ∀ i, |x i| < 16} 0 c) ⊆ U) :
    ∃ uRep : PParabolic.Space n × ℝ → ℝ,
      Measurable uRep ∧
      MemLp (fun z : PParabolic.Space n × ℝ => uRep
        (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) 0 1 c z)) 2
        (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
          {x : PParabolic.Space n | ∀ i, |x i| < 1} 0 1) ∧
      (∀ᵐ z ∂((volume.restrict {x : PParabolic.Space n | ∀ i, |x i| < 1}).prod
        (volume.restrict (Ioo 0 1))),
        uRep (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) 0 1 c z) =
          u (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) 0 1 c z)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 1), ∀ᵐ x ∂volume.restrict
        {x : PParabolic.Space n | ∀ i, |x i| < 1},
        uRep (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) 0 1 c (x,t)) =
          u (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) 0 1 c (x,t)) := by
  let K1 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 1}
  let K16 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 16}
  let C16 : Set (PParabolic.Space n) := {x | ∀ i, ‖x i‖ ≤ 16}
  let F : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ :=
    PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) 0 1 c
  let μ : Measure (PParabolic.Space n) := volume.restrict K1
  let ν : Measure ℝ := volume.restrict (Ioo 0 1)
  have hC16 : IsCompact C16 := by
    convert isCompact_pi_infinite (fun _ : Fin n => isCompact_closedBall (0 : ℝ) 16)
      using 1
    ext x
    simp only [C16, Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right,
      Real.norm_eq_abs]
  have hKC16 : K16 ⊆ C16 := by
    intro x hx i
    simpa [C16, Real.norm_eq_abs] using (le_of_lt (hx i))
  have hK16compact : IsCompact (closure K16) :=
    hC16.of_isClosed_subset isClosed_closure
      (closure_minimal hKC16 hC16.isClosed)
  have hclosure : closure (PParabolic.spaceTimeCylinder K16 0 c) =
      closure K16 ×ˢ Icc 0 c := by
    rw [PParabolic.spaceTimeCylinder, closure_prod_eq, closure_Ioo hc.ne]
  have hcompact : IsCompact (closure (PParabolic.spaceTimeCylinder K16 0 c)) := by
    rw [hclosure]
    exact hK16compact.prod isCompact_Icc
  have hsourceMem : MemLp u 2 (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K16 0 c) :=
    dr72_source_l2_cylinder p hp2 U u hu hU K16 0 c hc hcompact hcover
  have hmeasure (D : Set (PParabolic.Space n)) (a b : ℝ) :
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b =
        volume.restrict (PParabolic.spaceTimeCylinder D a b) := by
    change (volume.restrict D).prod (volume.restrict (Ioo a b)) = _
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod,
      PParabolic.spaceTimeCylinder]
  have hK1K16 : K1 ⊆ K16 := by
    intro x hx i
    exact lt_trans (hx i) (by norm_num)
  have hsmall : PParabolic.spaceTimeCylinder K1 0 c ⊆
      PParabolic.spaceTimeCylinder K16 0 c := by
    intro z hz
    exact ⟨hK1K16 hz.1, hz.2⟩
  have hsourceVol : MemLp u 2
      (volume.restrict (PParabolic.spaceTimeCylinder K16 0 c)) := by
    rw [← hmeasure K16 0 c]
    exact hsourceMem
  have hsmallVol : MemLp u 2
      (volume.restrict (PParabolic.spaceTimeCylinder K1 0 c)) :=
    hsourceVol.mono_measure (Measure.restrict_mono hsmall le_rfl)
  have hmemK1 : MemLp u 2 (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K1 0 c) := by
    rw [hmeasure K1 0 c]
    exact hsmallVol
  have huRepAEM : AEStronglyMeasurable u (volume.restrict U) := hu.1.1
  let uRep : PParabolic.Space n × ℝ → ℝ := huRepAEM.mk u
  have huRepMeas : Measurable uRep := huRepAEM.measurable_mk
  have huRepAE : u =ᵐ[volume.restrict U] uRep := huRepAEM.ae_eq_mk
  have hsmallU : PParabolic.spaceTimeCylinder K1 0 c ⊆ U := by
    intro z hz
    apply hcover
    exact subset_closure (hsmall hz)
  have huRepVol : u =ᵐ[volume.restrict (PParabolic.spaceTimeCylinder K1 0 c)] uRep :=
    ae_restrict_of_ae_restrict_of_subset hsmallU huRepAE
  have huRepK1 : u =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K1 0 c] uRep := by
    rw [hmeasure K1 0 c]
    exact huRepVol
  have hmemRepK1 : MemLp uRep 2 (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K1 0 c) :=
    (memLp_congr_ae huRepK1).mp hmemK1
  have hpreSpace : PParabolic.Equation.LocalEnergy.Scaling.affineSpace (0 : PParabolic.Space n) 1 ⁻¹' K1 = K1 := by
    ext x
    simp [K1, PParabolic.Equation.LocalEnergy.Scaling.affineSpace]
  have hpreTime : PParabolic.Equation.LocalEnergy.Scaling.affineTime 0 c ⁻¹' Ioo 0 c = Ioo 0 1 := by
    rw [PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTime_preimage_Ioo_inv 0 hc 0 c]
    simp [hc.ne']
  have hmemScaled :=
    (PParabolic.Equation.Internal.LocalEnergy.Scaling.memLp_affineSpaceTime_iff (0 : PParabolic.Space n) 0
      (by norm_num : (0 : ℝ) < 1) hc K1 (Ioo 0 c) uRep 2).2 hmemRepK1
  have hmemNormalized : MemLp (fun z : PParabolic.Space n × ℝ => uRep (F z)) 2
      (μ.prod ν) := by
    change MemLp (uRep ∘
      PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) 0 1 c) 2
      ((volume.restrict K1).prod (volume.restrict (Ioo 0 1)))
    simpa [μ, ν, hpreSpace, hpreTime] using hmemScaled
  have hrepNormalized : ∀ᵐ z ∂(μ.prod ν), uRep (F z) = u (F z) := by
    have h := (PParabolic.Equation.Internal.LocalEnergy.Scaling.ae_affineSpaceTime_iff (0 : PParabolic.Space n) 0
      (by norm_num : (0 : ℝ) < 1) hc K1 (Ioo 0 c) (fun z => uRep z = u z)).mpr
        huRepK1.symm
    simpa [F, μ, ν, hpreSpace, hpreTime] using h
  refine ⟨uRep, huRepMeas, hmemNormalized, hrepNormalized, ?_⟩
  have hswap : ∀ᵐ z ∂(ν.prod μ), uRep (F (z.2,z.1)) = u (F (z.2,z.1)) := by
    rw [← Measure.prod_swap]
    exact (MeasurableEquiv.prodComm.measurableEmbedding.ae_map_iff
      (μ := μ.prod ν) (p := fun z : ℝ × PParabolic.Space n =>
        uRep (F (z.2,z.1)) = u (F (z.2,z.1)))).mpr hrepNormalized
  exact Measure.ae_ae_of_ae_prod hswap


/-- A product-a.e. change of representative preserves the normalized L1 trace
estimate, including its quantification over every short time interval. -/
private theorem dr72_l1_trace_transfer_ae {n : ℕ}
    (w v : PParabolic.Space n × ℝ → ℝ)
    (hrep : ∀ᵐ z ∂((volume.restrict
        {x : PParabolic.Space n | ∀ i, |x i| < 1}).prod
        (volume.restrict (Ioo (0:ℝ) 1))), w z = v z)
    (u0 : PParabolic.Space n → ℝ)
    (htrace : ∀ ε > 0, ∃ δ > 0, ∀ h : ℝ, 0 < h → h < δ →
      (∫ t in Ioo (0:ℝ) h, ∫ x in {x : PParabolic.Space n | ∀ i, |x i| < 1},
        |v (x,t)-u0 x|) < ε*h) :
    ∀ ε > 0, ∃ δ > 0, ∀ h : ℝ, 0 < h → h < δ →
      (∫ t in Ioo (0:ℝ) h, ∫ x in {x : PParabolic.Space n | ∀ i, |x i| < 1},
        |w (x,t)-u0 x|) < ε*h := by
  let K1 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 1}
  let μ : Measure (PParabolic.Space n) := volume.restrict K1
  let ν : Measure ℝ := volume.restrict (Ioo (0:ℝ) 1)
  have hswap : ∀ᵐ z ∂(ν.prod μ), w (z.2,z.1) = v (z.2,z.1) := by
    rw [← Measure.prod_swap]
    exact (MeasurableEquiv.prodComm.measurableEmbedding.ae_map_iff
      (μ := μ.prod ν) (p := fun z : ℝ × PParabolic.Space n =>
        w (z.2,z.1) = v (z.2,z.1))).mpr hrep
  have hsections := Measure.ae_ae_of_ae_prod hswap
  intro ε hε
  obtain ⟨δ,hδ,havg⟩ := htrace ε hε
  refine ⟨min δ 1, lt_min hδ (by norm_num),?_⟩
  intro h hh hhδ
  have hhδ' : h < δ := lt_of_lt_of_le hhδ (min_le_left _ _)
  have hh1 : h < 1 := lt_of_lt_of_le hhδ (min_le_right _ _)
  have hsub : Ioo (0:ℝ) h ⊆ Ioo (0:ℝ) 1 := by
    intro t ht
    exact ⟨ht.1, lt_trans ht.2 hh1⟩
  have hmeasure : (volume.restrict (Ioo (0:ℝ) h)) ≤ ν :=
    Measure.restrict_mono hsub le_rfl
  have hsectionsH := Filter.Eventually.filter_mono
    (ae_mono hmeasure) hsections
  have hinner : ∀ᵐ t ∂(volume.restrict (Ioo (0:ℝ) h)),
      (∫ x, |w (x,t)-u0 x| ∂μ) = (∫ x, |v (x,t)-u0 x| ∂μ) := by
    filter_upwards [hsectionsH] with t ht
    exact integral_congr_ae (ht.mono fun x hx => congrArg
      (fun a : ℝ => |a-u0 x|) hx)
  have houter := integral_congr_ae hinner
  have heq : (∫ t in Ioo (0:ℝ) h, ∫ x in K1, |w (x,t)-u0 x|) =
      (∫ t in Ioo (0:ℝ) h, ∫ x in K1, |v (x,t)-u0 x|) := by
    simpa only [μ, K1] using houter
  rw [heq]
  exact havg h hh hhδ'

/-- Product L2 data and the literal integrable trace make the spatial L1 error
path integrable on the entire normalized time interval. -/
private theorem dr72_trace_error_integrable {n : ℕ}
    (u : PParabolic.Space n × ℝ → ℝ) (u0 : PParabolic.Space n → ℝ)
    (hmem : MemLp u 2
      ((volume.restrict {x : PParabolic.Space n | ∀ i, |x i| < 1}).prod
        (volume.restrict (Ioo (0:ℝ) 1))))
    (hu0 : Integrable u0 (volume.restrict
      {x : PParabolic.Space n | ∀ i, |x i| < 1})) :
    IntegrableOn (fun t => ∫ x in {x : PParabolic.Space n | ∀ i, |x i| < 1},
      |u (x,t)-u0 x|) (Ioo (0:ℝ) 1) := by
  let K1 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 1}
  let μ : Measure (PParabolic.Space n) := volume.restrict K1
  let ν : Measure ℝ := volume.restrict (Ioo (0:ℝ) 1)
  have hKfinite : volume K1 < ⊤ := (dr72_unit_cube_volume (n := n)).2
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hKfinite.ne
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hmem1 : MemLp u 1 (μ.prod ν) :=
    hmem.mono_exponent (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have huSwap : MemLp (fun z : ℝ × PParabolic.Space n => u (z.2,z.1)) 1 (ν.prod μ) := by
    convert hmem1.comp_measurePreserving Measure.measurePreserving_swap using 1; rfl
  have hu0Mem : MemLp u0 1 μ := memLp_one_iff_integrable.mpr hu0
  have hu0Prod : MemLp (fun z : PParabolic.Space n × ℝ => u0 z.1) 1 (μ.prod ν) :=
    hu0Mem.comp_fst ν
  have hu0Swap : MemLp (fun z : ℝ × PParabolic.Space n => u0 z.2) 1 (ν.prod μ) := by
    convert hu0Prod.comp_measurePreserving Measure.measurePreserving_swap using 1; rfl
  have hdiffMem : MemLp (fun z : ℝ × PParabolic.Space n => u (z.2,z.1)-u0 z.2)
      1 (ν.prod μ) := by
    convert huSwap.sub hu0Swap using 1; rfl
  have hdiff : Integrable (fun z : ℝ × PParabolic.Space n => u (z.2,z.1)-u0 z.2)
      (ν.prod μ) := memLp_one_iff_integrable.mp hdiffMem
  have habs : Integrable (fun z : ℝ × PParabolic.Space n => |u (z.2,z.1)-u0 z.2|)
      (ν.prod μ) := by
    simpa only [Real.norm_eq_abs] using hdiff.norm
  have hpath : Integrable (fun t => ∫ x, |u (x,t)-u0 x| ∂μ) ν := by
    simpa only [Prod.mk.eta] using habs.integral_prod_left
  change IntegrableOn (fun t => ∫ x in K1, |u (x,t)-u0 x|)
    (Ioo (0:ℝ) 1)
  exact hpath


/-- A measurable L² value on the unit cylinder, an integrable right-averaged initial trace and a
positive initial fraction at level one give a decreasing sequence of early two-sided L² Lebesgue
slices with the inherited lower-level measure bound. -/
private theorem dr72_trace_early_good_sequence {n : ℕ}
    (w : PParabolic.Space n × ℝ → ℝ) (hw : Measurable w)
    (hmem : MemLp w 2
      ((volume.restrict {x : PParabolic.Space n | ∀ i, |x i| < 1}).prod
        (volume.restrict (Ioo (0:ℝ) 1))))
    (u0 : PParabolic.Space n → ℝ)
    (hu0 : Integrable u0 (volume.restrict
      {x : PParabolic.Space n | ∀ i, |x i| < 1}))
    (htrace : ∀ ε > 0, ∃ δ > 0, ∀ h : ℝ, 0 < h → h < δ →
      (∫ t in Ioo (0:ℝ) h, ∫ x in {x : PParabolic.Space n | ∀ i, |x i| < 1},
        |w (x,t)-u0 x|) < ε*h)
    (hslices : ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 1),
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
          {x : PParabolic.Space n | ∀ i, |x i| < 16} w t 1 ∧
        PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
          {x : PParabolic.Space n | ∀ i, |x i| < 16} w t (-1))
    (alpha : ℝ) (halpha : 0 < alpha)
    (hdonor : ENNReal.ofReal alpha *
      volume {x : PParabolic.Space n | ∀ i, |x i| < 1} ≤
        (volume.restrict {x : PParabolic.Space n | ∀ i, |x i| < 1})
          {x | 1 ≤ u0 x}) :
    ∃ t : ℕ → ℝ, StrictAnti t ∧ Tendsto t atTop (𝓝 (0:ℝ)) ∧
      ∀ j, t j ∈ Ioo (0:ℝ) 1 ∧
        (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
            {x : PParabolic.Space n | ∀ i, |x i| < 16} w (t j) 1 ∧
          PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
            {x : PParabolic.Space n | ∀ i, |x i| < 16} w (t j) (-1)) ∧
        ENNReal.ofReal (alpha/2) * volume {x : PParabolic.Space n | ∀ i, |x i| < 1} ≤
          volume ({x : PParabolic.Space n | ∀ i, |x i| < 1} ∩ {x | 1/2 < w (x,t j)}) := by
  let K1 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 1}
  let μ : Measure (PParabolic.Space n) := volume.restrict K1
  let ν : Measure ℝ := volume.restrict (Ioo (0:ℝ) 1)
  have hKfinite : volume K1 < ⊤ := (dr72_unit_cube_volume (n := n)).2
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hKfinite.ne
  have hjoint : Measurable (Function.uncurry (fun t x => w (x,t))) := by
    change Measurable (fun z : ℝ × PParabolic.Space n => w (z.2,z.1))
    exact hw.comp measurable_swap
  have hK1K16 : K1 ⊆ {x : PParabolic.Space n | ∀ i, |x i| < 16} := by
    intro x hx i
    exact lt_trans (hx i) (by norm_num)
  have hslice : ∀ᵐ t ∂ν, Integrable (fun x => w (x,t)) μ := by
    filter_upwards [hslices] with t ht
    have hs := (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.l2_lebesgue_slice_mono
      hK1K16 ht.1).1
    exact hs.integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have hslice1 : ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) (0+1)),
      Integrable (fun x => w (x,t)) μ := by
    simpa only [zero_add] using hslice
  have hi : ∀ h : ℝ, 0 < h → h < 1 →
      IntegrableOn (fun t => ∫ x in K1, |w (x,t)-u0 x|) (Ioo 0 (0+h)) := by
    intro h hh hh1
    have hfull := dr72_trace_error_integrable w u0 hmem hu0
    apply hfull.mono_set
    intro t ht
    exact ⟨ht.1, ht.2.trans (by simpa only [zero_add] using hh1)⟩
  have hμ : μ Set.univ ≠ 0 := by
    simpa only [μ, Measure.restrict_apply_univ, K1] using
      (dr72_unit_cube_volume (n := n)).1.ne'
  have htrace' : ∀ ε > 0, ∃ δ > 0, ∀ h : ℝ, 0 < h → h < δ →
      (∫ t in Ioo 0 (0+h), ∫ x, |(fun t x => w (x,t)) t x-u0 x| ∂μ) < ε*h := by
    simpa [μ, K1, zero_add] using htrace
  have hdonor' : ENNReal.ofReal alpha*μ Set.univ ≤ μ {x | 1 ≤ u0 x} := by
    simpa only [μ, Measure.restrict_apply_univ, K1] using hdonor
  have hDR := PParabolic.Regularity.Internal.LocalEnergy.Weak.positive_trace_good_slices
    μ 0 1 alpha hμ (by norm_num) halpha (fun t x => w (x,t)) u0 hu0 hjoint
    (fun t => PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
        {x : PParabolic.Space n | ∀ i, |x i| < 16} w t 1 ∧
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
        {x : PParabolic.Space n | ∀ i, |x i| < 16} w t (-1))
    (by simpa only [zero_add] using hslices) hslice1 hi htrace' hdonor'
  rcases hDR.2 with ⟨δ,hδ,havg,hinter,hmeas,htraceAE,t,hanti,hlim,_hfirst,_hdecreasing,hseq⟩
  refine ⟨t,hanti,?_,?_⟩
  · simpa using hlim
  · intro j
    rcases hseq j with ⟨ht,hPj,_hintj,_hrep,herr,_hpoint,_hloss,_hlossStrict,hdonorj⟩
    refine ⟨by simpa only [zero_add] using ht,hPj,?_⟩
    have hsection : Measurable (fun x : PParabolic.Space n => w (x,t j)) :=
      hw.comp (measurable_id.prodMk measurable_const)
    have hset : MeasurableSet {x : PParabolic.Space n | 1/2 < w (x,t j)} :=
      measurableSet_Ioi.preimage hsection
    simpa only [μ,K1,Measure.restrict_apply_univ,Measure.restrict_apply hset,
      Set.inter_comm] using hdonorj


/-- The early trace selection uses the actual source slices even when the
jointly measurable profile is only an almost-everywhere representative. -/
private theorem dr72_trace_early_actual_good_sequence {n : ℕ}
    (w v : PParabolic.Space n × ℝ → ℝ) (hw : Measurable w)
    (hmem : MemLp w 2
      ((volume.restrict {x : PParabolic.Space n | ∀ i, |x i| < 1}).prod
        (volume.restrict (Ioo (0:ℝ) 1))))
    (hrep : ∀ᵐ z ∂((volume.restrict
        {x : PParabolic.Space n | ∀ i, |x i| < 1}).prod
        (volume.restrict (Ioo (0:ℝ) 1))), w z = v z)
    (u0 : PParabolic.Space n → ℝ)
    (hu0 : Integrable u0 (volume.restrict
      {x : PParabolic.Space n | ∀ i, |x i| < 1}))
    (htrace : ∀ ε > 0, ∃ δ > 0, ∀ h : ℝ, 0 < h → h < δ →
      (∫ t in Ioo (0:ℝ) h, ∫ x in {x : PParabolic.Space n | ∀ i, |x i| < 1},
        |v (x,t)-u0 x|) < ε*h)
    (hslices : ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 1),
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
          {x : PParabolic.Space n | ∀ i, |x i| < 16} v t 1 ∧
        PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
          {x : PParabolic.Space n | ∀ i, |x i| < 16} v t (-1))
    (alpha : ℝ) (halpha : 0 < alpha)
    (hdonor : ENNReal.ofReal alpha *
      volume {x : PParabolic.Space n | ∀ i, |x i| < 1} ≤
        (volume.restrict {x : PParabolic.Space n | ∀ i, |x i| < 1})
          {x | 1 ≤ u0 x}) :
    ∃ t : ℕ → ℝ, StrictAnti t ∧ Tendsto t atTop (𝓝 (0:ℝ)) ∧
      (∀ j, t j ∈ Ioo (0:ℝ) 1 ∧
        (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
            {x : PParabolic.Space n | ∀ i, |x i| < 16} v (t j) 1 ∧
          PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
            {x : PParabolic.Space n | ∀ i, |x i| < 16} v (t j) (-1)) ∧
        ENNReal.ofReal (alpha/2) * volume {x : PParabolic.Space n | ∀ i, |x i| < 1} ≤
          volume ({x : PParabolic.Space n | ∀ i, |x i| < 1} ∩ {x | 1/2 < v (x,t j)})) ∧
      ∀ j, (∫ x in {x : PParabolic.Space n | ∀ i, |x i| < 1},
        |v (x,t j)-u0 x|) < alpha*(volume {x : PParabolic.Space n | ∀ i, |x i| < 1}).toReal/4 := by
  let K1 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 1}
  let K16 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 16}
  let μ : Measure (PParabolic.Space n) := volume.restrict K1
  let ν : Measure ℝ := volume.restrict (Ioo (0:ℝ) 1)
  have hKfinite : volume K1 < ⊤ := (dr72_unit_cube_volume (n := n)).2
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hKfinite.ne
  have hrepSwap : ∀ᵐ z ∂(ν.prod μ), w (z.2,z.1) = v (z.2,z.1) := by
    rw [← Measure.prod_swap]
    exact (MeasurableEquiv.prodComm.measurableEmbedding.ae_map_iff
      (μ := μ.prod ν) (p := fun z : ℝ × PParabolic.Space n =>
        w (z.2,z.1) = v (z.2,z.1))).mpr hrep
  have hsections := Measure.ae_ae_of_ae_prod hrepSwap
  have htraceW := dr72_l1_trace_transfer_ae w v hrep u0 htrace
  have htraceIntegrable := dr72_trace_error_integrable w u0 hmem hu0
  have hjoint : Measurable (Function.uncurry (fun t x => w (x,t))) := by
    change Measurable (fun z : ℝ × PParabolic.Space n => w (z.2,z.1))
    exact hw.comp measurable_swap
  have hK1K16 : K1 ⊆ K16 := by
    intro x hx i
    exact lt_trans (hx i) (by norm_num)
  let P : ℝ → Prop := fun t =>
    (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice K16 v t 1 ∧
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice K16 v t (-1)) ∧
      ∀ᵐ x ∂μ, w (x,t) = v (x,t)
  have hP : ∀ᵐ t ∂ν, P t := by
    exact hslices.and hsections
  have hslice : ∀ᵐ t ∂ν, Integrable (fun x => w (x,t)) μ := by
    filter_upwards [hP] with t ht
    have hvMem : MemLp (fun x => v (x,t)) 2 μ :=
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.l2_lebesgue_slice_mono
        hK1K16 ht.1.1).1
    have hEq : (fun x => w (x,t)) =ᵐ[μ] (fun x => v (x,t)) := ht.2
    have hwMem : MemLp (fun x => w (x,t)) 2 μ :=
      (memLp_congr_ae hEq.symm).mp hvMem
    exact hwMem.integrable (by norm_num)
  have hslice' : ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) (0+1)),
      Integrable (fun x => w (x,t)) μ := by
    simpa only [zero_add] using hslice
  have hi : ∀ h : ℝ, 0 < h → h < 1 →
      IntegrableOn (fun t => ∫ x in K1, |w (x,t)-u0 x|) (Ioo 0 (0+h)) := by
    intro h hh hh1
    apply htraceIntegrable.mono_set
    intro t ht
    exact ⟨ht.1, ht.2.trans (by simpa only [zero_add] using hh1)⟩
  have hμ : μ Set.univ ≠ 0 := by
    simpa only [μ, Measure.restrict_apply_univ, K1] using
      (dr72_unit_cube_volume (n := n)).1.ne'
  have htrace' : ∀ ε > 0, ∃ δ > 0, ∀ h : ℝ, 0 < h → h < δ →
      (∫ t in Ioo 0 (0+h), ∫ x, |w (x,t)-u0 x| ∂μ) < ε*h := by
    simpa [μ, K1, zero_add] using htraceW
  have hdonor' : ENNReal.ofReal alpha*μ Set.univ ≤ μ {x | 1 ≤ u0 x} := by
    simpa only [μ, Measure.restrict_apply_univ, K1] using hdonor
  have hDR := PParabolic.Regularity.Internal.LocalEnergy.Weak.positive_trace_good_slices
    μ 0 1 alpha hμ (by norm_num) halpha (fun t x => w (x,t)) u0 hu0 hjoint P
    (by simpa only [zero_add] using hP) hslice' hi htrace' hdonor'
  rcases hDR.2 with ⟨δ,hδ,havg,hinter,hmeas,htraceAE,t,hanti,hlim,
    _hfirst,_hdecreasing,hseq⟩
  refine ⟨t,hanti,?_,?_,?_⟩
  · simpa using hlim
  · intro j
    rcases hseq j with ⟨ht,hPj,_hintj,_hrep,_herr,_hpoint,_hloss,
      _hlossStrict,hdonorj⟩
    rcases hPj with ⟨hSlicej,hEqj⟩
    have hsetAE : {x | 1/2 < w (x,t j)} =ᵐ[μ] {x | 1/2 < v (x,t j)} := by
      filter_upwards [hEqj] with x hx
      change (1/2 < w (x,t j)) = (1/2 < v (x,t j))
      exact congrArg (fun y : ℝ => 1/2 < y) hx
    have hmeasureEq := measure_congr hsetAE
    have hdonorActual : ENNReal.ofReal (alpha/2)*μ Set.univ ≤
        μ {x | 1/2 < v (x,t j)} := by
      calc
        ENNReal.ofReal (alpha/2)*μ Set.univ ≤ μ {x | 1/2 < w (x,t j)} :=
          hdonorj
        _ = μ {x | 1/2 < v (x,t j)} := hmeasureEq
    have hdonorActual' : ENNReal.ofReal (alpha/2)*volume K1 ≤
        μ {x | 1/2 < v (x,t j)} := by
      simpa only [μ, Measure.restrict_apply_univ, K1] using hdonorActual
    have hvMem : MemLp (fun x => v (x,t j)) 2 μ :=
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.l2_lebesgue_slice_mono
        hK1K16 hSlicej.1).1
    have hvAEM := hvMem.aestronglyMeasurable
    let vRep : PParabolic.Space n → ℝ := hvAEM.mk (fun x => v (x,t j))
    have hvRepMeas : Measurable vRep := hvAEM.measurable_mk
    have hsetRep : MeasurableSet {x | 1/2 < vRep x} :=
      measurableSet_Ioi.preimage hvRepMeas
    have hsetEq : {x | 1/2 < v (x,t j)} =ᵐ[μ] {x | 1/2 < vRep x} := by
      filter_upwards [hvAEM.ae_eq_mk] with x hx
      change (1/2 < v (x,t j)) = (1/2 < vRep x)
      exact congrArg (fun y : ℝ => 1/2 < y) hx
    have hnull : NullMeasurableSet {x | 1/2 < v (x,t j)} μ :=
      hsetRep.nullMeasurableSet.congr hsetEq.symm
    have hvolumeEq : μ {x | 1/2 < v (x,t j)} =
        volume (K1 ∩ {x | 1/2 < v (x,t j)}) := by
      have h := Measure.restrict_apply₀ (μ := volume) (s := K1) hnull
      simpa only [μ, Set.inter_comm] using h
    have hdonorVolume : ENNReal.ofReal (alpha/2)*volume K1 ≤
        volume (K1 ∩ {x | 1/2 < v (x,t j)}) := by
      rw [← hvolumeEq]
      exact hdonorActual'
    exact ⟨by simpa only [zero_add] using ht,hSlicej,hdonorVolume⟩
  · intro j
    rcases hseq j with ⟨_,hPj,_,_,herr,_,_,_,_⟩
    rcases hPj with ⟨_,hEqj⟩
    have herrorEq :
        (∫ x, |v (x,t j)-u0 x| ∂μ) =
          ∫ x, |w (x,t j)-u0 x| ∂μ := by
      apply integral_congr_ae
      filter_upwards [hEqj] with x hx
      exact congrArg (fun y : ℝ => |y-u0 x|) hx.symm
    change (∫ x, |v (x,t j)-u0 x| ∂μ) <
      alpha*(volume K1).toReal/4
    rw [herrorEq]
    simpa [μ,K1] using herr

/-- A measurable L² value on the unit cylinder, an integrable right-averaged initial trace and a
positive initial fraction at level one give a finite radius-quarter ball cover and one center in
it with a decreasing sequence of two-sided L² Lebesgue times tending to zero. At each selected
time the ball has the stated positive share in the unit cube strictly above one half. -/
private theorem dr72_trace_early_common_ball_sequence {n : ℕ}
    (w v : PParabolic.Space n × ℝ → ℝ) (hw : Measurable w)
    (hmem : MemLp w 2
      ((volume.restrict {x : PParabolic.Space n | ∀ i, |x i| < 1}).prod
        (volume.restrict (Ioo (0:ℝ) 1))))
    (hrep : ∀ᵐ z ∂((volume.restrict
        {x : PParabolic.Space n | ∀ i, |x i| < 1}).prod
        (volume.restrict (Ioo (0:ℝ) 1))), w z = v z)
    (u0 : PParabolic.Space n → ℝ)
    (hu0 : Integrable u0 (volume.restrict
      {x : PParabolic.Space n | ∀ i, |x i| < 1}))
    (htrace : ∀ ε > 0, ∃ δ > 0, ∀ h : ℝ, 0 < h → h < δ →
      (∫ t in Ioo (0:ℝ) h, ∫ x in {x : PParabolic.Space n | ∀ i, |x i| < 1},
        |v (x,t)-u0 x|) < ε*h)
    (hslices : ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 1),
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
          {x : PParabolic.Space n | ∀ i, |x i| < 16} v t 1 ∧
        PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
          {x : PParabolic.Space n | ∀ i, |x i| < 16} v t (-1))
    (alpha : ℝ) (halpha : 0 < alpha) (halpha1 : alpha < 1)
    (hdonor : ENNReal.ofReal alpha *
      volume {x : PParabolic.Space n | ∀ i, |x i| < 1} ≤
        (volume.restrict {x : PParabolic.Space n | ∀ i, |x i| < 1})
          {x | 1 ≤ u0 x}) :
    ∃ S : Finset {z : PParabolic.Space n // ∀ i, |z i| < 1},
      S.Nonempty ∧
      (∀ x : PParabolic.Space n, (∀ i, |x i| < 1) →
        ∃ z ∈ S, x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4)) ∧
      let m : ℝ := S.card
      let V : ℝ := (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) (1/4))).toReal
      let gamma : ℝ := min (1/2)
        (alpha*(volume {x : PParabolic.Space n | ∀ i, |x i| < 1}).toReal/(4*m*V))
      0 < gamma ∧ gamma ≤ 1 ∧
      ∃ z ∈ S, ∃ t : ℕ → ℝ,
        StrictAnti t ∧ Tendsto t atTop (𝓝 (0:ℝ)) ∧
        ∀ j, t j ∈ Ioo (0:ℝ) 1 ∧
          (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
              (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (3/8)) v (t j) 1 ∧
            PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
              (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (3/8)) v (t j) (-1)) ∧
          ENNReal.ofReal (alpha/2) *
              volume {x : PParabolic.Space n | ∀ i, |x i| < 1} ≤
            volume ({x : PParabolic.Space n | ∀ i, |x i| < 1} ∩
              {x | 1/2 < v (x,t j)}) ∧
          ENNReal.ofReal (alpha/(2*m)) *
              volume {x : PParabolic.Space n | ∀ i, |x i| < 1} ≤
            volume ({x : PParabolic.Space n | ∀ i, |x i| < 1} ∩
              {x | 1/2 < v (x,t j)} ∩ PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4)) ∧
          ENNReal.ofReal (gamma*V) ≤
            volume ({x : PParabolic.Space n | ∀ i, |x i| < 1} ∩
              {x | 1/2 < v (x,t j)} ∩ PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4)) ∧
          gamma*V ≤ alpha/(2*m)*
            (volume {x : PParabolic.Space n | ∀ i, |x i| < 1}).toReal := by
  classical
  let K1 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 1}
  let K16 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 16}
  obtain ⟨S,hcover⟩ := dr72_finite_cube_ball_cover (n := n)
  have hS : S.Nonempty := by
    obtain ⟨z,hz,_⟩ := hcover 0 (by intro i; norm_num)
    exact ⟨z,hz⟩
  let m : ℝ := S.card
  let V : ℝ := (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) (1/4))).toReal
  let gamma : ℝ := min (1/2) (alpha*(volume K1).toReal/(4*m*V))
  have hKfinite : volume K1 < ⊤ := (dr72_unit_cube_volume (n := n)).2
  have hVfinite : volume (PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) (1/4)) < ⊤ :=
    (dr72_unit_ball_volume (n := n)).2
  have hVpos : 0 < V := by
    dsimp [V]
    exact ENNReal.toReal_pos
      (ne_of_gt (dr72_unit_ball_volume (n := n)).1) hVfinite.ne
  have hKrealpos : 0 < (volume K1).toReal := by
    exact ENNReal.toReal_pos
      (ne_of_gt (dr72_unit_cube_volume (n := n)).1) hKfinite.ne
  have hmpos : 0 < m := by
    dsimp [m]
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr hS)
  have hgamma : 0 < gamma := by
    dsimp [gamma]
    exact lt_min (by norm_num) (div_pos (mul_pos halpha hKrealpos) (by positivity))
  have hgamma1 : gamma ≤ 1 := by
    dsimp [gamma]
    exact (min_le_left _ _).trans (by norm_num)
  have hgammaV : gamma*V ≤ alpha/(2*m)*(volume K1).toReal := by
    have hgamle : gamma ≤ alpha*(volume K1).toReal/(4*m*V) := by
      dsimp [gamma]
      exact min_le_right _ _
    calc
      gamma*V ≤ (alpha*(volume K1).toReal/(4*m*V))*V :=
        mul_le_mul_of_nonneg_right hgamle hVpos.le
      _ = alpha*(volume K1).toReal/(4*m) := by field_simp
      _ ≤ alpha/(2*m)*(volume K1).toReal := by
        have hden : 0 < 4*m := by positivity
        have hden2 : 0 < 2*m := by positivity
        rw [div_eq_mul_inv, div_eq_mul_inv]
        field_simp
        nlinarith [halpha, hKrealpos]
  obtain ⟨t0, ht0anti, ht0lim, ht0, herror0⟩ :=
    dr72_trace_early_actual_good_sequence w v hw hmem hrep u0 hu0 htrace
      hslices alpha halpha hdonor
  have hE (j : ℕ) :
      ENNReal.ofReal (alpha/2)*volume K1 ≤
        volume (K1 ∩ {x | 1/2 < v (x,t0 j)}) := by
    have hh := (ht0 j).2.2
    simpa only [K1] using hh
  have hchosen (j : ℕ) : ∃ z : {z : PParabolic.Space n // ∀ i, |z i| < 1}, z ∈ S ∧
      ENNReal.ofReal (alpha/(2*m))*volume K1 ≤
        volume ((K1 ∩ {x | 1/2 < v (x,t0 j)}) ∩
          PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4)) := by
    obtain ⟨z,hz,hzMass⟩ := dr72_cover_donor_ball_share S hS
      (K1 ∩ {x | 1/2 < v (x,t0 j)}) Set.inter_subset_left hcover
      alpha halpha (by simpa [m] using hE j)
    exact ⟨z,hz,by simpa only [m] using hzMass⟩
  let T := {z : PParabolic.Space n // ∀ i, |z i| < 1}
  let zseq : ℕ → {z : T // z ∈ S} := fun j =>
    ⟨Classical.choose (hchosen j), (Classical.choose_spec (hchosen j)).1⟩
  have hzseq (j : ℕ) := (Classical.choose_spec (hchosen j)).2
  have hfiber : ∃ z : {z : T // z ∈ S}, {j : ℕ | zseq j = z}.Infinite := by
    by_contra hnone
    have hfinite (z : {z : T // z ∈ S}) : {j : ℕ | zseq j = z}.Finite := by
      rcases Set.finite_or_infinite {j : ℕ | zseq j = z} with hf|hi
      · exact hf
      · exact False.elim (hnone ⟨z,hi⟩)
    have hUnion : (⋃ z ∈ (Set.univ : Set {z : T // z ∈ S}),
        {j : ℕ | zseq j = z}).Finite :=
      Set.Finite.biUnion Set.finite_univ (fun z _ => hfinite z)
    have hcoverIndex : Set.univ ⊆
        (⋃ z ∈ (Set.univ : Set {z : T // z ∈ S}),
          {j : ℕ | zseq j = z}) := by
      intro j _
      simp only [Set.mem_iUnion₂]
      exact ⟨zseq j, Set.mem_univ _, rfl⟩
    exact (Set.infinite_univ).not_finite (hUnion.subset hcoverIndex)
  obtain ⟨z,hzInf⟩ := hfiber
  let j0 : ℕ := Classical.choose hzInf.nonempty
  have hj0 : j0 ∈ {j : ℕ | zseq j = z} := Classical.choose_spec hzInf.nonempty
  let subseq : ℕ → ℕ := Nat.rec j0 (fun k prev =>
    Classical.choose (hzInf.exists_gt prev))
  have hsubmem : ∀ k, subseq k ∈ {j : ℕ | zseq j = z} := by
    intro k
    induction k with
    | zero => exact hj0
    | succ k ih =>
      exact (Classical.choose_spec (hzInf.exists_gt (subseq k))).1
  have hsublt (k : ℕ) : subseq k < subseq (k+1) := by
    exact (Classical.choose_spec (hzInf.exists_gt (subseq k))).2
  have hsubStrict : StrictMono subseq := strictMono_nat_of_lt_succ hsublt
  have hsubTendsto : Tendsto subseq atTop atTop := hsubStrict.tendsto_atTop
  have hballK16 (z : T) :
      PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (3/8) ⊆ K16 := by
    intro x hx i
    have hcoord : |x i-z.1 i| ≤ PParabolic.spatialLength (x-z.1) := by
      rw [PParabolic.Analysis.spatialLength_eq_norm]
      have hc := PiLp.norm_apply_le (PParabolic.HilbertVec.ofVec (x-z.1)) i
      simpa only [PParabolic.HilbertVec.ofVecL_apply, Pi.sub_apply, Real.norm_eq_abs] using hc
    have hxcoord : |x i-z.1 i| < 3/8 := lt_of_le_of_lt hcoord hx
    have hzi : |z.1 i| < 1 := z.2 i
    have hxi : |x i| < 16 := by
      calc
        |x i| = |(x i-z.1 i)+z.1 i| := by congr 1; ring
        _ ≤ |x i-z.1 i|+|z.1 i| := by
          have h := norm_add_le (x i-z.1 i) (z.1 i)
          simpa only [Real.norm_eq_abs] using h
        _ < 3/8+1 := add_lt_add hxcoord hzi
        _ < 16 := by norm_num
    exact hxi
  refine ⟨S,hS,hcover,?_⟩
  dsimp only [m,V,gamma]
  refine ⟨hgamma,hgamma1,⟨z.1,z.2,?_⟩⟩
  · let t : ℕ → ℝ := fun j => t0 (subseq j)
    refine ⟨t,?_,?_,?_⟩
    · change StrictAnti (t0 ∘ subseq)
      exact ht0anti.comp_strictMono hsubStrict
    · change Tendsto (t0 ∘ subseq) atTop (𝓝 0)
      exact ht0lim.comp hsubTendsto
    · intro j
      have hj := ht0 (subseq j)
      have hzsame : zseq (subseq j) = z := hsubmem j
      rcases hj with ⟨htj,hL2j,hdonorj⟩
      have hzMass := hzseq (subseq j)
      have hcenterChoose : Classical.choose (hchosen (subseq j)) = (zseq (subseq j)).1 := rfl
      rw [hcenterChoose, hzsame] at hzMass
      have hballMass : ENNReal.ofReal (gamma*V) ≤
          volume ((K1 ∩ {x | 1/2 < v (x,t0 (subseq j))}) ∩
            PParabolic.FunctionSpaces.quantitativePhysicalBall z.1.1 (1/4)) := by
        have hballvol : volume (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1.1 (1/4)) = ENNReal.ofReal V := by
          calc
            volume (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1.1 (1/4)) =
                volume (PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) (1/4)) :=
              dr72_physical_ball_volume_center_eq z.1.1 (1/4)
            _ = ENNReal.ofReal V := by
              dsimp [V]
              exact (ENNReal.ofReal_toReal hVfinite.ne).symm
        have hcoeffNonneg : 0 ≤ alpha/(2*m) :=
          div_nonneg halpha.le (mul_nonneg (by norm_num) hmpos.le)
        have hmassScaled : ENNReal.ofReal gamma *
            volume (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1.1 (1/4)) ≤
            ENNReal.ofReal (alpha/(2*m))*volume K1 := by
          calc
            _ = ENNReal.ofReal gamma * ENNReal.ofReal V := by rw [hballvol]
            _ = ENNReal.ofReal (gamma*V) := (ENNReal.ofReal_mul hgamma.le).symm
            _ ≤ ENNReal.ofReal (alpha/(2*m)*(volume K1).toReal) :=
              ENNReal.ofReal_le_ofReal hgammaV
            _ = ENNReal.ofReal (alpha/(2*m)) * ENNReal.ofReal (volume K1).toReal :=
              ENNReal.ofReal_mul hcoeffNonneg
            _ = ENNReal.ofReal (alpha/(2*m))*volume K1 := by
              rw [ENNReal.ofReal_toReal hKfinite.ne]
        have hgammaEq : ENNReal.ofReal (gamma*V) =
            ENNReal.ofReal gamma *
              volume (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1.1 (1/4)) := by
          calc
            _ = ENNReal.ofReal gamma * ENNReal.ofReal V := ENNReal.ofReal_mul hgamma.le
            _ = _ := congrArg (fun q : ENNReal => ENNReal.ofReal gamma*q) hballvol.symm
        have hgammaBallMass : ENNReal.ofReal (gamma*V) ≤
            volume ((K1 ∩ {x | 1/2 < v (x,t0 (subseq j))}) ∩
              PParabolic.FunctionSpaces.quantitativePhysicalBall z.1.1 (1/4)) :=
          hgammaEq ▸ hmassScaled.trans hzMass
        exact hgammaBallMass
      exact ⟨by simpa only [zero_add] using htj,
        ⟨⟨PParabolic.Regularity.Internal.LocalEnergy.Degenerate.l2_lebesgue_slice_mono
              (hballK16 z.1) hL2j.1,
            PParabolic.Regularity.Internal.LocalEnergy.Degenerate.l2_lebesgue_slice_mono
              (hballK16 z.1) hL2j.2⟩,
          ⟨hdonorj,⟨hzMass,⟨hballMass,hgammaV⟩⟩⟩⟩⟩

/-- Given a nonempty finite radius-quarter ball cover and a measurable L² value on the unit cylinder
with an integrable right-averaged initial trace and a positive initial fraction at level one,
some cover member has the stated positive share above one half inside the unit cube at a
decreasing sequence of two-sided L² Lebesgue times tending to zero. -/
private theorem dr72_trace_early_common_ball_sequence_for_cover {n : ℕ}
    (S : Finset {z : PParabolic.Space n // ∀ i, |z i| < 1}) (hS : S.Nonempty)
    (hcover : ∀ x : PParabolic.Space n, (∀ i, |x i| < 1) →
      ∃ z ∈ S, x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4))
    (w v : PParabolic.Space n × ℝ → ℝ) (hw : Measurable w)
    (hmem : MemLp w 2
      ((volume.restrict {x : PParabolic.Space n | ∀ i, |x i| < 1}).prod
        (volume.restrict (Ioo (0:ℝ) 1))))
    (hrep : ∀ᵐ z ∂((volume.restrict
        {x : PParabolic.Space n | ∀ i, |x i| < 1}).prod
        (volume.restrict (Ioo (0:ℝ) 1))), w z = v z)
    (u0 : PParabolic.Space n → ℝ)
    (hu0 : Integrable u0 (volume.restrict
      {x : PParabolic.Space n | ∀ i, |x i| < 1}))
    (htrace : ∀ ε > 0, ∃ δ > 0, ∀ h : ℝ, 0 < h → h < δ →
      (∫ t in Ioo (0:ℝ) h, ∫ x in {x : PParabolic.Space n | ∀ i, |x i| < 1},
        |v (x,t)-u0 x|) < ε*h)
    (hslices : ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 1),
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
          {x : PParabolic.Space n | ∀ i, |x i| < 16} v t 1 ∧
        PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
          {x : PParabolic.Space n | ∀ i, |x i| < 16} v t (-1))
    (alpha : ℝ) (halpha : 0 < alpha) (halpha1 : alpha < 1)
    (hdonor : ENNReal.ofReal alpha *
      volume {x : PParabolic.Space n | ∀ i, |x i| < 1} ≤
        (volume.restrict {x : PParabolic.Space n | ∀ i, |x i| < 1})
          {x | 1 ≤ u0 x}) :
    let m : ℝ := S.card
      let V : ℝ := (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) (1/4))).toReal
      let gamma : ℝ := min (1/2)
        (alpha*(volume {x : PParabolic.Space n | ∀ i, |x i| < 1}).toReal/(4*m*V))
      0 < gamma ∧ gamma ≤ 1 ∧
      ∃ z ∈ S, ∃ t : ℕ → ℝ,
        StrictAnti t ∧ Tendsto t atTop (𝓝 (0:ℝ)) ∧
        (∀ j, t j ∈ Ioo (0:ℝ) 1 ∧
          (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
              (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (3/8)) v (t j) 1 ∧
            PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
              (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (3/8)) v (t j) (-1)) ∧
          ENNReal.ofReal (alpha/2) *
              volume {x : PParabolic.Space n | ∀ i, |x i| < 1} ≤
            volume ({x : PParabolic.Space n | ∀ i, |x i| < 1} ∩
              {x | 1/2 < v (x,t j)}) ∧
          ENNReal.ofReal (alpha/(2*m)) *
              volume {x : PParabolic.Space n | ∀ i, |x i| < 1} ≤
            volume ({x : PParabolic.Space n | ∀ i, |x i| < 1} ∩
              {x | 1/2 < v (x,t j)} ∩ PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4)) ∧
          ENNReal.ofReal (gamma*V) ≤
            volume ({x : PParabolic.Space n | ∀ i, |x i| < 1} ∩
              {x | 1/2 < v (x,t j)} ∩ PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4)) ∧
          gamma*V ≤ alpha/(2*m)*
            (volume {x : PParabolic.Space n | ∀ i, |x i| < 1}).toReal) ∧
        (∀ j, ∀ z ∈ S,
          PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
            (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (3/8)) v (t j) 1 ∧
          PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
            (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (3/8)) v (t j) (-1)) ∧
        (∀ j, (∫ x in {x : PParabolic.Space n | ∀ i, |x i| < 1},
          |v (x,t j)-u0 x|) < alpha*(volume {x : PParabolic.Space n | ∀ i, |x i| < 1}).toReal/4) := by
  classical
  let K1 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 1}
  let K16 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 16}
  let m : ℝ := S.card
  let V : ℝ := (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) (1/4))).toReal
  let gamma : ℝ := min (1/2) (alpha*(volume K1).toReal/(4*m*V))
  have hKfinite : volume K1 < ⊤ := (dr72_unit_cube_volume (n := n)).2
  have hVfinite : volume (PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) (1/4)) < ⊤ :=
    (dr72_unit_ball_volume (n := n)).2
  have hVpos : 0 < V := by
    dsimp [V]
    exact ENNReal.toReal_pos
      (ne_of_gt (dr72_unit_ball_volume (n := n)).1) hVfinite.ne
  have hKrealpos : 0 < (volume K1).toReal := by
    exact ENNReal.toReal_pos
      (ne_of_gt (dr72_unit_cube_volume (n := n)).1) hKfinite.ne
  have hmpos : 0 < m := by
    dsimp [m]
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr hS)
  have hgamma : 0 < gamma := by
    dsimp [gamma]
    exact lt_min (by norm_num) (div_pos (mul_pos halpha hKrealpos) (by positivity))
  have hgamma1 : gamma ≤ 1 := by
    dsimp [gamma]
    exact (min_le_left _ _).trans (by norm_num)
  have hgammaV : gamma*V ≤ alpha/(2*m)*(volume K1).toReal := by
    have hgamle : gamma ≤ alpha*(volume K1).toReal/(4*m*V) := by
      dsimp [gamma]
      exact min_le_right _ _
    calc
      gamma*V ≤ (alpha*(volume K1).toReal/(4*m*V))*V :=
        mul_le_mul_of_nonneg_right hgamle hVpos.le
      _ = alpha*(volume K1).toReal/(4*m) := by field_simp
      _ ≤ alpha/(2*m)*(volume K1).toReal := by
        have hden : 0 < 4*m := by positivity
        have hden2 : 0 < 2*m := by positivity
        rw [div_eq_mul_inv, div_eq_mul_inv]
        field_simp
        nlinarith [halpha, hKrealpos]
  obtain ⟨t0, ht0anti, ht0lim, ht0, herror0⟩ :=
    dr72_trace_early_actual_good_sequence w v hw hmem hrep u0 hu0 htrace
      hslices alpha halpha hdonor
  have hE (j : ℕ) :
      ENNReal.ofReal (alpha/2)*volume K1 ≤
        volume (K1 ∩ {x | 1/2 < v (x,t0 j)}) := by
    have hh := (ht0 j).2.2
    simpa only [K1] using hh
  have hchosen (j : ℕ) : ∃ z : {z : PParabolic.Space n // ∀ i, |z i| < 1}, z ∈ S ∧
      ENNReal.ofReal (alpha/(2*m))*volume K1 ≤
        volume ((K1 ∩ {x | 1/2 < v (x,t0 j)}) ∩
          PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4)) := by
    obtain ⟨z,hz,hzMass⟩ := dr72_cover_donor_ball_share S hS
      (K1 ∩ {x | 1/2 < v (x,t0 j)}) Set.inter_subset_left hcover
      alpha halpha (by simpa [m] using hE j)
    exact ⟨z,hz,by simpa only [m] using hzMass⟩
  let T := {z : PParabolic.Space n // ∀ i, |z i| < 1}
  let zseq : ℕ → {z : T // z ∈ S} := fun j =>
    ⟨Classical.choose (hchosen j), (Classical.choose_spec (hchosen j)).1⟩
  have hzseq (j : ℕ) := (Classical.choose_spec (hchosen j)).2
  have hfiber : ∃ z : {z : T // z ∈ S}, {j : ℕ | zseq j = z}.Infinite := by
    by_contra hnone
    have hfinite (z : {z : T // z ∈ S}) : {j : ℕ | zseq j = z}.Finite := by
      rcases Set.finite_or_infinite {j : ℕ | zseq j = z} with hf|hi
      · exact hf
      · exact False.elim (hnone ⟨z,hi⟩)
    have hUnion : (⋃ z ∈ (Set.univ : Set {z : T // z ∈ S}),
        {j : ℕ | zseq j = z}).Finite :=
      Set.Finite.biUnion Set.finite_univ (fun z _ => hfinite z)
    have hcoverIndex : Set.univ ⊆
        (⋃ z ∈ (Set.univ : Set {z : T // z ∈ S}),
          {j : ℕ | zseq j = z}) := by
      intro j _
      simp only [Set.mem_iUnion₂]
      exact ⟨zseq j, Set.mem_univ _, rfl⟩
    exact (Set.infinite_univ).not_finite (hUnion.subset hcoverIndex)
  obtain ⟨z,hzInf⟩ := hfiber
  let j0 : ℕ := Classical.choose hzInf.nonempty
  have hj0 : j0 ∈ {j : ℕ | zseq j = z} := Classical.choose_spec hzInf.nonempty
  let subseq : ℕ → ℕ := Nat.rec j0 (fun k prev =>
    Classical.choose (hzInf.exists_gt prev))
  have hsubmem : ∀ k, subseq k ∈ {j : ℕ | zseq j = z} := by
    intro k
    induction k with
    | zero => exact hj0
    | succ k ih =>
      exact (Classical.choose_spec (hzInf.exists_gt (subseq k))).1
  have hsublt (k : ℕ) : subseq k < subseq (k+1) := by
    exact (Classical.choose_spec (hzInf.exists_gt (subseq k))).2
  have hsubStrict : StrictMono subseq := strictMono_nat_of_lt_succ hsublt
  have hsubTendsto : Tendsto subseq atTop atTop := hsubStrict.tendsto_atTop
  have hballK16 (z : T) :
      PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (3/8) ⊆ K16 := by
    intro x hx i
    have hcoord : |x i-z.1 i| ≤ PParabolic.spatialLength (x-z.1) := by
      rw [PParabolic.Analysis.spatialLength_eq_norm]
      have hc := PiLp.norm_apply_le (PParabolic.HilbertVec.ofVec (x-z.1)) i
      simpa only [PParabolic.HilbertVec.ofVecL_apply, Pi.sub_apply, Real.norm_eq_abs] using hc
    have hxcoord : |x i-z.1 i| < 3/8 := lt_of_le_of_lt hcoord hx
    have hzi : |z.1 i| < 1 := z.2 i
    have hxi : |x i| < 16 := by
      calc
        |x i| = |(x i-z.1 i)+z.1 i| := by congr 1; ring
        _ ≤ |x i-z.1 i|+|z.1 i| := by
          have h := norm_add_le (x i-z.1 i) (z.1 i)
          simpa only [Real.norm_eq_abs] using h
        _ < 3/8+1 := add_lt_add hxcoord hzi
        _ < 16 := by norm_num
    exact hxi
  dsimp only [m,V,gamma]
  refine ⟨hgamma,hgamma1,⟨z.1,z.2,?_⟩⟩
  · let t : ℕ → ℝ := fun j => t0 (subseq j)
    refine ⟨t,?_,?_,?_,?_,?_⟩
    · change StrictAnti (t0 ∘ subseq)
      exact ht0anti.comp_strictMono hsubStrict
    · change Tendsto (t0 ∘ subseq) atTop (𝓝 0)
      exact ht0lim.comp hsubTendsto
    · intro j
      have hj := ht0 (subseq j)
      have hzsame : zseq (subseq j) = z := hsubmem j
      rcases hj with ⟨htj,hL2j,hdonorj⟩
      have hzMass := hzseq (subseq j)
      have hcenterChoose : Classical.choose (hchosen (subseq j)) = (zseq (subseq j)).1 := rfl
      rw [hcenterChoose, hzsame] at hzMass
      have hballMass : ENNReal.ofReal (gamma*V) ≤
          volume ((K1 ∩ {x | 1/2 < v (x,t0 (subseq j))}) ∩
            PParabolic.FunctionSpaces.quantitativePhysicalBall z.1.1 (1/4)) := by
        have hballvol : volume (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1.1 (1/4)) = ENNReal.ofReal V := by
          calc
            volume (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1.1 (1/4)) =
                volume (PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) (1/4)) :=
              dr72_physical_ball_volume_center_eq z.1.1 (1/4)
            _ = ENNReal.ofReal V := by
              dsimp [V]
              exact (ENNReal.ofReal_toReal hVfinite.ne).symm
        have hcoeffNonneg : 0 ≤ alpha/(2*m) :=
          div_nonneg halpha.le (mul_nonneg (by norm_num) hmpos.le)
        have hmassScaled : ENNReal.ofReal gamma *
            volume (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1.1 (1/4)) ≤
            ENNReal.ofReal (alpha/(2*m))*volume K1 := by
          calc
            _ = ENNReal.ofReal gamma * ENNReal.ofReal V := by rw [hballvol]
            _ = ENNReal.ofReal (gamma*V) := (ENNReal.ofReal_mul hgamma.le).symm
            _ ≤ ENNReal.ofReal (alpha/(2*m)*(volume K1).toReal) :=
              ENNReal.ofReal_le_ofReal hgammaV
            _ = ENNReal.ofReal (alpha/(2*m)) * ENNReal.ofReal (volume K1).toReal :=
              ENNReal.ofReal_mul hcoeffNonneg
            _ = ENNReal.ofReal (alpha/(2*m))*volume K1 := by
              rw [ENNReal.ofReal_toReal hKfinite.ne]
        have hgammaEq : ENNReal.ofReal (gamma*V) =
            ENNReal.ofReal gamma *
              volume (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1.1 (1/4)) := by
          calc
            _ = ENNReal.ofReal gamma * ENNReal.ofReal V := ENNReal.ofReal_mul hgamma.le
            _ = _ := congrArg (fun q : ENNReal => ENNReal.ofReal gamma*q) hballvol.symm
        have hgammaBallMass : ENNReal.ofReal (gamma*V) ≤
            volume ((K1 ∩ {x | 1/2 < v (x,t0 (subseq j))}) ∩
              PParabolic.FunctionSpaces.quantitativePhysicalBall z.1.1 (1/4)) :=
          hgammaEq ▸ hmassScaled.trans hzMass
        exact hgammaBallMass
      exact ⟨by simpa only [zero_add] using htj,
        ⟨⟨PParabolic.Regularity.Internal.LocalEnergy.Degenerate.l2_lebesgue_slice_mono
              (hballK16 z.1) hL2j.1,
            PParabolic.Regularity.Internal.LocalEnergy.Degenerate.l2_lebesgue_slice_mono
              (hballK16 z.1) hL2j.2⟩,
          ⟨hdonorj,⟨hzMass,⟨hballMass,hgammaV⟩⟩⟩⟩⟩
    · intro j z hz
      have hj := ht0 (subseq j)
      rcases hj with ⟨_htj,hL2j,_hdonorj⟩
      exact ⟨PParabolic.Regularity.Internal.LocalEnergy.Degenerate.l2_lebesgue_slice_mono
          (hballK16 z) hL2j.1,
        PParabolic.Regularity.Internal.LocalEnergy.Degenerate.l2_lebesgue_slice_mono
          (hballK16 z) hL2j.2⟩
    · intro j
      exact herror0 (subseq j)

/-- The enlarged selected ball-time cylinder is open, remains inside the
nonnegative source cylinder, and carries the restricted raw supersolution. -/
private theorem dr72_localized_raw_source {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsWeakSupersolution p U u)
    (_hU : IsOpen U) (c : ℝ) (_hc : 0 < c)
    (hcover : closure (PParabolic.spaceTimeCylinder
        {x : PParabolic.Space n | ∀ i, |x i| < 16} 0 c) ⊆ U)
    (hnon : ∀ᵐ z ∂volume.restrict
      ({x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioo (0:ℝ) c), 0 ≤ u z)
    (center : PParabolic.Space n) (hcenter : ∀ i, |center i| < 1)
    (tj q ε : ℝ) (_htj : 0 < tj) (_htjq : tj < q) (_hq : q < c)
    (hε : 0 < ε) (hεball : ε < 1/4)
    (hεstart : ε < tj/2) (hεend : ε < (c-q)/2) :
    let W : Set (PParabolic.Space n × ℝ) :=
      PParabolic.FunctionSpaces.quantitativePhysicalBall center (1/2+ε) ×ˢ Ioo (tj-ε) (q+ε)
    ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u G ∧
      PParabolic.IsWeakSupersolutionWith p U u G ∧
      IsOpen W ∧
      W ⊆ {x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioo (0:ℝ) c ∧
      IsCompact (closure (PParabolic.FunctionSpaces.quantitativePhysicalBall center (1/2)) ×ˢ Icc tj q) ∧
      closure (PParabolic.FunctionSpaces.quantitativePhysicalBall center (1/2)) ×ˢ Icc tj q ⊆ W ∧
      PParabolic.IsWeakSupersolutionWith p W u G ∧
      ∀ᵐ z ∂volume.restrict W, 0 ≤ u z := by
  let K16 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 16}
  let W : Set (PParabolic.Space n × ℝ) :=
    PParabolic.FunctionSpaces.quantitativePhysicalBall center (1/2+ε) ×ˢ Ioo (tj-ε) (q+ε)
  have hWopen : IsOpen W := by
    exact (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall center (1/2+ε)).prod isOpen_Ioo
  have hWspace : PParabolic.FunctionSpaces.quantitativePhysicalBall center (1/2+ε) ⊆ K16 := by
    intro x hx i
    have hcoord : |x i-center i| ≤ PParabolic.spatialLength (x-center) := by
      rw [PParabolic.Analysis.spatialLength_eq_norm]
      have hc := PiLp.norm_apply_le (PParabolic.HilbertVec.ofVec (x-center)) i
      simpa only [PParabolic.HilbertVec.ofVecL_apply, Pi.sub_apply, Real.norm_eq_abs] using hc
    have hxcoord : |x i-center i| < 1/2+ε := lt_of_le_of_lt hcoord hx
    have hsum : |(x i-center i)+center i| ≤ |x i-center i|+|center i| := by
      have h := norm_add_le (x i-center i) (center i)
      simpa only [Real.norm_eq_abs] using h
    have htriangle : |x i| ≤ |x i-center i|+|center i| := by
      calc
        |x i| = |(x i-center i)+center i| := by congr 1; ring
        _ ≤ |x i-center i|+|center i| := hsum
    have hxi : |x i| < 1/2+ε+1 :=
      lt_of_le_of_lt htriangle (add_lt_add hxcoord (hcenter i))
    exact hxi.trans (by linarith)
  have htime : Ioo (tj-ε) (q+ε) ⊆ Ioo (0:ℝ) c := by
    intro t ht
    constructor
    · have hhalf : tj/2 < tj-ε := by linarith
      exact lt_trans (by linarith [_htj]) (lt_trans hhalf ht.1)
    · have hend : q+ε < c := by linarith
      exact lt_trans ht.2 hend
  have hWsource : W ⊆ K16 ×ˢ Ioo (0:ℝ) c := Set.prod_mono hWspace htime
  have hWtoU : W ⊆ U := by
    intro z hz
    apply hcover
    exact subset_closure (hWsource hz)
  have hnonW : ∀ᵐ z ∂volume.restrict W, 0 ≤ u z :=
    hnon.filter_mono (ae_mono (Measure.restrict_mono hWsource le_rfl))
  obtain ⟨G,hcoherent,hraw⟩ := PParabolic.Regularity.Internal.Resolutivity.Regularity.raw_weak_of_open_domain_supersolution hu
  have hrawW := PParabolic.Regularity.Internal.Resolutivity.Regularity.raw_weak_supersolution_restrict_open hWopen hWtoU hraw
  have hlen : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength (x-center)) := by
    simp only [PParabolic.Analysis.spatialLength_eq_norm]
    exact ((PParabolic.HilbertVec.ofVecL n).continuous.comp
      (continuous_id.sub continuous_const)).norm
  have hballClosed : IsClosed {x : PParabolic.Space n | PParabolic.spatialLength (x-center) ≤ (1/2:ℝ)} :=
    isClosed_le hlen continuous_const
  have hballClosure : closure (PParabolic.FunctionSpaces.quantitativePhysicalBall center (1/2)) ⊆
      {x : PParabolic.Space n | PParabolic.spatialLength (x-center) ≤ 1/2} :=
    closure_minimal (by
      intro x hx
      change PParabolic.spatialLength (x-center) < (1/2:ℝ) at hx
      exact hx.le) hballClosed
  have hcompact : IsCompact
      (closure (PParabolic.FunctionSpaces.quantitativePhysicalBall center (1/2)) ×ˢ Icc tj q) :=
    (PParabolic.FunctionSpaces.Internal.isBounded_quantitativePhysicalBall center (1/2)).isCompact_closure.prod isCompact_Icc
  have hregistry : closure (PParabolic.FunctionSpaces.quantitativePhysicalBall center (1/2)) ×ˢ Icc tj q ⊆ W := by
    intro z hz
    refine ⟨?_,⟨?_,?_⟩⟩
    · have hrad : PParabolic.spatialLength (z.1-center) ≤ 1/2 := hballClosure hz.1
      exact lt_of_le_of_lt hrad (by linarith)
    · linarith [hz.2.1]
    · linarith [hz.2.2]
  exact ⟨G,hcoherent,hraw,hWopen,hWsource,hcompact,hregistry,hrawW,hnonW⟩

/-- Assuming the source supersolution (`hu`), trace bound (`htrace`), and superlevel-set
measure bound (`hdonor`), there is a normalized early sequence of initial slices and a
fixed-ball subsequence. -/
private theorem dr72_source_trace_early_common_ball_sequence {n : ℕ}
    (p : PParabolic.Exponent) (hp2 : 2 ≤ p.val)
    (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsWeakSupersolution p U u)
    (hU : IsOpen U) (c : ℝ) (hc : 0 < c)
    (hcover : closure (PParabolic.spaceTimeCylinder
        {x : PParabolic.Space n | ∀ i, |x i| < 16} 0 c) ⊆ U)
    (u0 : PParabolic.Space n → ℝ)
    (hu0 : Integrable u0 (volume.restrict
      {x : PParabolic.Space n | ∀ i, |x i| < 1}))
    (htrace : ∀ ε > 0, ∃ δ > 0, ∀ h : ℝ, 0 < h → h < δ →
      (∫ t in Ioo (0:ℝ) h, ∫ x in {x : PParabolic.Space n | ∀ i, |x i| < 1},
        |u (x,t)-u0 x|) < ε*h)
    (alpha : ℝ) (halpha : 0 < alpha) (halpha1 : alpha < 1)
    (hdonor : ENNReal.ofReal alpha *
      volume {x : PParabolic.Space n | ∀ i, |x i| < 1} ≤
        (volume.restrict {x : PParabolic.Space n | ∀ i, |x i| < 1})
          {x | 1 ≤ u0 x}) :
    ∃ S : Finset {z : PParabolic.Space n // ∀ i, |z i| < 1},
      S.Nonempty ∧
      (∀ x : PParabolic.Space n, (∀ i, |x i| < 1) →
        ∃ z ∈ S, x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4)) ∧
      let m : ℝ := S.card
      let V : ℝ := (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) (1/4))).toReal
      let gamma : ℝ := min (1/2)
        (alpha*(volume {x : PParabolic.Space n | ∀ i, |x i| < 1}).toReal/(4*m*V))
      0 < gamma ∧ gamma ≤ 1 ∧
      ∃ z ∈ S, ∃ t : ℕ → ℝ,
        StrictAnti t ∧ Tendsto t atTop (𝓝 (0:ℝ)) ∧
        ∀ j, t j ∈ Ioo (0:ℝ) c ∧
          (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
              (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (3/8)) u (t j) 1 ∧
            PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
              (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (3/8)) u (t j) (-1)) ∧
          ENNReal.ofReal (alpha/2) *
              volume {x : PParabolic.Space n | ∀ i, |x i| < 1} ≤
            volume ({x : PParabolic.Space n | ∀ i, |x i| < 1} ∩
              {x | 1/2 < u (x,t j)}) ∧
          ENNReal.ofReal (alpha/(2*m)) *
              volume {x : PParabolic.Space n | ∀ i, |x i| < 1} ≤
            volume ({x : PParabolic.Space n | ∀ i, |x i| < 1} ∩
              {x | 1/2 < u (x,t j)} ∩ PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4)) ∧
          ENNReal.ofReal (gamma*V) ≤
            volume ({x : PParabolic.Space n | ∀ i, |x i| < 1} ∩
              {x | 1/2 < u (x,t j)} ∩ PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4)) ∧
          gamma*V ≤ alpha/(2*m)*
            (volume {x : PParabolic.Space n | ∀ i, |x i| < 1}).toReal := by
  let K1 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 1}
  let K16 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 16}
  let v : PParabolic.Space n × ℝ → ℝ :=
    PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue (0 : PParabolic.Space n) 0 1 c 1 u
  obtain ⟨uRep,hRepMeas,hRepMem,hRepEq,_hRepSlices⟩ :=
    dr72_scaled_source_profile p hp2 U u hu hU c hc hcover
  let F : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ :=
    PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) 0 1 c
  let w : PParabolic.Space n × ℝ → ℝ := fun z => uRep (F z)
  have hw : Measurable w := hRepMeas.comp
    (PParabolic.Equation.LocalEnergy.Scaling.measurable_affineSpaceTime (0 : PParabolic.Space n) 0 1 c)
  have hmem : MemLp w 2 ((volume.restrict K1).prod
      (volume.restrict (Ioo (0:ℝ) 1))) := by
    simpa [w, F, K1, PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
      PParabolic.spaceTimeCylinder] using hRepMem
  have hrep : ∀ᵐ z ∂((volume.restrict K1).prod
      (volume.restrict (Ioo (0:ℝ) 1))), w z = v z := by
    simpa [w, v, F, PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime,
      PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue,
      PParabolic.Equation.LocalEnergy.Scaling.affineSpace,
      PParabolic.Equation.LocalEnergy.Scaling.affineTime] using hRepEq
  have htraceV : ∀ ε > 0, ∃ δ > 0, ∀ h : ℝ, 0 < h → h < δ →
      (∫ t in Ioo (0:ℝ) h, ∫ x in K1, |v (x,t)-u0 x|) < ε*h := by
    have hscaled := PParabolic.Regularity.Internal.LocalEnergy.Weak.affine_l1_trace_limit
      (0 : PParabolic.Space n) 0 1 c 1 (by norm_num) hc (by norm_num) K1 u u0
      (by simpa only [zero_add] using htrace)
    simpa [K1, v, PParabolic.Equation.LocalEnergy.Scaling.affineSpace,
      PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue] using hscaled
  have hslicesV : ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 1),
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice K16 v t 1 ∧
        PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice K16 v t (-1) := by
    let P : ℝ → Prop := fun t =>
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice K16 u t 1 ∧
        PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice K16 u t (-1)
    have hsource := dr72_source_ae_l2_slices_on_K16 p hp2 U u hu hU c hc hcover
    have hpre : PParabolic.Equation.LocalEnergy.Scaling.affineTime 0 c ⁻¹' Ioo (0:ℝ) c =
        Ioo (0:ℝ) 1 := by
      rw [PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTime_preimage_Ioo_inv 0 hc 0 c]
      simp [hc.ne']
    have hpreSpace : PParabolic.Equation.LocalEnergy.Scaling.affineSpace (0 : PParabolic.Space n) 1 ⁻¹' K16 =
        K16 := by
      ext x
      simp [K16, PParabolic.Equation.LocalEnergy.Scaling.affineSpace]
    have hnorm :=
      (PParabolic.Equation.Internal.LocalEnergy.Scaling.ae_affineTime_iff 0 hc
        (Ioo (0:ℝ) c) P).mpr hsource
    have hnorm' : ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 1), P (c*t) := by
      simpa only [hpre, PParabolic.Equation.LocalEnergy.Scaling.affineTime, zero_add] using hnorm
    filter_upwards [hnorm'] with t ht
    rcases ht with ⟨hplus,hminus⟩
    constructor
    · have hs := PParabolic.Regularity.Internal.LocalEnergy.Scaling.l2_lebesgue_slice_scaled
        (0 : PParabolic.Space n) 0 (r := 1) (τ := c) (by norm_num) hc 1 t 1 K16 u
        (by simpa [P] using hplus)
      rw [hpreSpace] at hs
      simpa [v] using hs
    · have hs := PParabolic.Regularity.Internal.LocalEnergy.Scaling.l2_lebesgue_slice_scaled
        (0 : PParabolic.Space n) 0 (r := 1) (τ := c) (by norm_num) hc 1 t (-1) K16 u
        (by simpa [P] using hminus)
      rw [hpreSpace] at hs
      simpa [v] using hs
  have hcommon := dr72_trace_early_common_ball_sequence w v hw hmem hrep u0 hu0
    htraceV hslicesV alpha halpha halpha1 hdonor
  rcases hcommon with ⟨S,hS,hcoverS,hrest⟩
  dsimp only at hrest
  rcases hrest with ⟨hgamma,hgamma1,z,hz,t,hanti,hlim,hseq⟩
  refine ⟨S,hS,hcoverS,hgamma,hgamma1,z,hz,(fun j => c*t j),?_,?_,?_⟩
  · intro i j hij
    exact mul_lt_mul_of_pos_left (hanti hij) hc
  · have hcLim := hlim.const_mul c
    simpa using hcLim
  · intro j
    rcases hseq j with ⟨ht,hSlices,hCubeMass,hMass,hGammaMass,hgammaV⟩
    have hpreBall : PParabolic.Equation.LocalEnergy.Scaling.affineSpace (0 : PParabolic.Space n) 1 ⁻¹'
        PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (3/8) = PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (3/8) := by
      ext x
      simp [PParabolic.Equation.LocalEnergy.Scaling.affineSpace]
    have htSource : c*t j ∈ Ioo (0:ℝ) c := by
      constructor
      · exact mul_pos hc ht.1
      · have hlt := mul_lt_mul_of_pos_left ht.2 hc
        nlinarith
    have hslicePlus : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
        (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (3/8)) u (c*t j) 1 := by
      have hscaled : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
          (PParabolic.Equation.LocalEnergy.Scaling.affineSpace (0 : PParabolic.Space n) 1 ⁻¹'
            PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (3/8))
          (PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue (0 : PParabolic.Space n) 0 1 c 1 u)
          (t j) 1 := by
        rw [hpreBall]
        simpa [v] using hSlices.1
      have hs := PParabolic.Regularity.Internal.LocalEnergy.Scaling.l2_lebesgue_slice_of_scaled
        (0 : PParabolic.Space n) 0 (r := 1) (τ := c) (N := 1)
        (by norm_num) hc (by norm_num) (t j) 1
        (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (3/8)) u hscaled
      simpa only [zero_add] using hs
    have hsliceMinus : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
        (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (3/8)) u (c*t j) (-1) := by
      have hscaled : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
          (PParabolic.Equation.LocalEnergy.Scaling.affineSpace (0 : PParabolic.Space n) 1 ⁻¹'
            PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (3/8))
          (PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue (0 : PParabolic.Space n) 0 1 c 1 u)
          (t j) (-1) := by
        rw [hpreBall]
        simpa [v] using hSlices.2
      have hs := PParabolic.Regularity.Internal.LocalEnergy.Scaling.l2_lebesgue_slice_of_scaled
        (0 : PParabolic.Space n) 0 (r := 1) (τ := c) (N := 1)
        (by norm_num) hc (by norm_num) (t j) (-1)
        (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (3/8)) u hscaled
      simpa only [zero_add] using hs
    refine ⟨by simpa only [zero_add] using htSource,
      ⟨hslicePlus,hsliceMinus⟩,?_,?_,?_,hgammaV⟩
    · simpa [v, PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue,
        PParabolic.Equation.LocalEnergy.Scaling.affineSpace,
        PParabolic.Equation.LocalEnergy.Scaling.affineTime] using hCubeMass
    · simpa [v, PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue,
        PParabolic.Equation.LocalEnergy.Scaling.affineSpace,
        PParabolic.Equation.LocalEnergy.Scaling.affineTime] using hMass
    · simpa [v, PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue,
        PParabolic.Equation.LocalEnergy.Scaling.affineSpace,
        PParabolic.Equation.LocalEnergy.Scaling.affineTime] using hGammaMass




/-- Assuming the finite cover (`hcoverS`), source supersolution (`hu`), trace
bound (`htrace`), and measure bound for the superlevel set (`hdonor`), there is a normalized
early sequence of initial slices and a fixed-ball subsequence. -/
private theorem dr72_source_trace_early_common_ball_sequence_with_cover {n : ℕ}
    (p : PParabolic.Exponent) (hp2 : 2 ≤ p.val)
    (S : Finset {z : PParabolic.Space n // ∀ i, |z i| < 1}) (hS : S.Nonempty)
    (hcoverS : ∀ x : PParabolic.Space n, (∀ i, |x i| < 1) →
      ∃ z ∈ S, x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4))
    (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsWeakSupersolution p U u)
    (hU : IsOpen U) (c : ℝ) (hc : 0 < c)
    (hcover : closure (PParabolic.spaceTimeCylinder
        {x : PParabolic.Space n | ∀ i, |x i| < 16} 0 c) ⊆ U)
    (u0 : PParabolic.Space n → ℝ)
    (hu0 : Integrable u0 (volume.restrict
      {x : PParabolic.Space n | ∀ i, |x i| < 1}))
    (htrace : ∀ ε > 0, ∃ δ > 0, ∀ h : ℝ, 0 < h → h < δ →
      (∫ t in Ioo (0:ℝ) h, ∫ x in {x : PParabolic.Space n | ∀ i, |x i| < 1},
        |u (x,t)-u0 x|) < ε*h)
    (alpha : ℝ) (halpha : 0 < alpha) (halpha1 : alpha < 1)
    (hdonor : ENNReal.ofReal alpha *
      volume {x : PParabolic.Space n | ∀ i, |x i| < 1} ≤
        (volume.restrict {x : PParabolic.Space n | ∀ i, |x i| < 1})
          {x | 1 ≤ u0 x}) :
    let m : ℝ := S.card
      let V : ℝ := (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) (1/4))).toReal
      let gamma : ℝ := min (1/2)
        (alpha*(volume {x : PParabolic.Space n | ∀ i, |x i| < 1}).toReal/(4*m*V))
      0 < gamma ∧ gamma ≤ 1 ∧
      ∃ z ∈ S, ∃ t : ℕ → ℝ,
        StrictAnti t ∧ Tendsto t atTop (𝓝 (0:ℝ)) ∧
        (∀ j, t j ∈ Ioo (0:ℝ) c ∧
          (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
              (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (3/8)) u (t j) 1 ∧
            PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
              (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (3/8)) u (t j) (-1)) ∧
          ENNReal.ofReal (alpha/2) *
              volume {x : PParabolic.Space n | ∀ i, |x i| < 1} ≤
            volume ({x : PParabolic.Space n | ∀ i, |x i| < 1} ∩
              {x | 1/2 < u (x,t j)}) ∧
          ENNReal.ofReal (alpha/(2*m)) *
              volume {x : PParabolic.Space n | ∀ i, |x i| < 1} ≤
            volume ({x : PParabolic.Space n | ∀ i, |x i| < 1} ∩
              {x | 1/2 < u (x,t j)} ∩ PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4)) ∧
          ENNReal.ofReal (gamma*V) ≤
            volume ({x : PParabolic.Space n | ∀ i, |x i| < 1} ∩
              {x | 1/2 < u (x,t j)} ∩ PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4)) ∧
          gamma*V ≤ alpha/(2*m)*
            (volume {x : PParabolic.Space n | ∀ i, |x i| < 1}).toReal) ∧
        (∀ j, ∀ z' ∈ S,
          PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
            (PParabolic.FunctionSpaces.quantitativePhysicalBall z'.1 (3/8)) u (t j) 1 ∧
          PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
            (PParabolic.FunctionSpaces.quantitativePhysicalBall z'.1 (3/8)) u (t j) (-1)) ∧
        (∀ j, (∫ x in {x : PParabolic.Space n | ∀ i, |x i| < 1},
          |u (x,t j)-u0 x|) < alpha*(volume {x : PParabolic.Space n | ∀ i, |x i| < 1}).toReal/4) := by
  let K1 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 1}
  let K16 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 16}
  let v : PParabolic.Space n × ℝ → ℝ :=
    PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue (0 : PParabolic.Space n) 0 1 c 1 u
  obtain ⟨uRep,hRepMeas,hRepMem,hRepEq,_hRepSlices⟩ :=
    dr72_scaled_source_profile p hp2 U u hu hU c hc hcover
  let F : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ :=
    PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) 0 1 c
  let w : PParabolic.Space n × ℝ → ℝ := fun z => uRep (F z)
  have hw : Measurable w := hRepMeas.comp
    (PParabolic.Equation.LocalEnergy.Scaling.measurable_affineSpaceTime (0 : PParabolic.Space n) 0 1 c)
  have hmem : MemLp w 2 ((volume.restrict K1).prod
      (volume.restrict (Ioo (0:ℝ) 1))) := by
    simpa [w, F, K1, PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
      PParabolic.spaceTimeCylinder] using hRepMem
  have hrep : ∀ᵐ z ∂((volume.restrict K1).prod
      (volume.restrict (Ioo (0:ℝ) 1))), w z = v z := by
    simpa [w, v, F, PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime,
      PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue,
      PParabolic.Equation.LocalEnergy.Scaling.affineSpace,
      PParabolic.Equation.LocalEnergy.Scaling.affineTime] using hRepEq
  have htraceV : ∀ ε > 0, ∃ δ > 0, ∀ h : ℝ, 0 < h → h < δ →
      (∫ t in Ioo (0:ℝ) h, ∫ x in K1, |v (x,t)-u0 x|) < ε*h := by
    have hscaled := PParabolic.Regularity.Internal.LocalEnergy.Weak.affine_l1_trace_limit
      (0 : PParabolic.Space n) 0 1 c 1 (by norm_num) hc (by norm_num) K1 u u0
      (by simpa only [zero_add] using htrace)
    simpa [K1, v, PParabolic.Equation.LocalEnergy.Scaling.affineSpace,
      PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue] using hscaled
  have hslicesV : ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 1),
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice K16 v t 1 ∧
        PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice K16 v t (-1) := by
    let P : ℝ → Prop := fun t =>
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice K16 u t 1 ∧
        PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice K16 u t (-1)
    have hsource := dr72_source_ae_l2_slices_on_K16 p hp2 U u hu hU c hc hcover
    have hpre : PParabolic.Equation.LocalEnergy.Scaling.affineTime 0 c ⁻¹' Ioo (0:ℝ) c =
        Ioo (0:ℝ) 1 := by
      rw [PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTime_preimage_Ioo_inv 0 hc 0 c]
      simp [hc.ne']
    have hpreSpace : PParabolic.Equation.LocalEnergy.Scaling.affineSpace (0 : PParabolic.Space n) 1 ⁻¹' K16 =
        K16 := by
      ext x
      simp [K16, PParabolic.Equation.LocalEnergy.Scaling.affineSpace]
    have hnorm :=
      (PParabolic.Equation.Internal.LocalEnergy.Scaling.ae_affineTime_iff 0 hc
        (Ioo (0:ℝ) c) P).mpr hsource
    have hnorm' : ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 1), P (c*t) := by
      simpa only [hpre, PParabolic.Equation.LocalEnergy.Scaling.affineTime, zero_add] using hnorm
    filter_upwards [hnorm'] with t ht
    rcases ht with ⟨hplus,hminus⟩
    constructor
    · have hs := PParabolic.Regularity.Internal.LocalEnergy.Scaling.l2_lebesgue_slice_scaled
        (0 : PParabolic.Space n) 0 (r := 1) (τ := c) (by norm_num) hc 1 t 1 K16 u
        (by simpa [P] using hplus)
      rw [hpreSpace] at hs
      simpa [v] using hs
    · have hs := PParabolic.Regularity.Internal.LocalEnergy.Scaling.l2_lebesgue_slice_scaled
        (0 : PParabolic.Space n) 0 (r := 1) (τ := c) (by norm_num) hc 1 t (-1) K16 u
        (by simpa [P] using hminus)
      rw [hpreSpace] at hs
      simpa [v] using hs
  have hcommon := dr72_trace_early_common_ball_sequence_for_cover
    S hS hcoverS w v hw hmem hrep u0 hu0 htraceV hslicesV alpha halpha halpha1 hdonor
  dsimp only at hcommon
  rcases hcommon with ⟨hgamma,hgamma1,z,hz,t,hanti,hlim,hseq,hall,herr⟩
  refine ⟨hgamma,hgamma1,z,hz,(fun j => c*t j),?_,?_,?_,?_,?_⟩
  · intro i j hij
    exact mul_lt_mul_of_pos_left (hanti hij) hc
  · have hcLim := hlim.const_mul c
    simpa using hcLim
  · intro j
    rcases hseq j with ⟨ht,hSlices,hCubeMass,hMass,hGammaMass,hgammaV⟩
    have hpreBall : PParabolic.Equation.LocalEnergy.Scaling.affineSpace (0 : PParabolic.Space n) 1 ⁻¹'
        PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (3/8) = PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (3/8) := by
      ext x
      simp [PParabolic.Equation.LocalEnergy.Scaling.affineSpace]
    have htSource : c*t j ∈ Ioo (0:ℝ) c := by
      constructor
      · exact mul_pos hc ht.1
      · have hlt := mul_lt_mul_of_pos_left ht.2 hc
        nlinarith
    have hslicePlus : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
        (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (3/8)) u (c*t j) 1 := by
      have hscaled : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
          (PParabolic.Equation.LocalEnergy.Scaling.affineSpace (0 : PParabolic.Space n) 1 ⁻¹'
            PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (3/8))
          (PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue (0 : PParabolic.Space n) 0 1 c 1 u)
          (t j) 1 := by
        rw [hpreBall]
        simpa [v] using hSlices.1
      have hs := PParabolic.Regularity.Internal.LocalEnergy.Scaling.l2_lebesgue_slice_of_scaled
        (0 : PParabolic.Space n) 0 (r := 1) (τ := c) (N := 1)
        (by norm_num) hc (by norm_num) (t j) 1
        (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (3/8)) u hscaled
      simpa only [zero_add] using hs
    have hsliceMinus : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
        (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (3/8)) u (c*t j) (-1) := by
      have hscaled : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
          (PParabolic.Equation.LocalEnergy.Scaling.affineSpace (0 : PParabolic.Space n) 1 ⁻¹'
            PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (3/8))
          (PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue (0 : PParabolic.Space n) 0 1 c 1 u)
          (t j) (-1) := by
        rw [hpreBall]
        simpa [v] using hSlices.2
      have hs := PParabolic.Regularity.Internal.LocalEnergy.Scaling.l2_lebesgue_slice_of_scaled
        (0 : PParabolic.Space n) 0 (r := 1) (τ := c) (N := 1)
        (by norm_num) hc (by norm_num) (t j) (-1)
        (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (3/8)) u hscaled
      simpa only [zero_add] using hs
    refine ⟨by simpa only [zero_add] using htSource,
      ⟨hslicePlus,hsliceMinus⟩,?_,?_,?_,hgammaV⟩
    · simpa [v, PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue,
        PParabolic.Equation.LocalEnergy.Scaling.affineSpace,
        PParabolic.Equation.LocalEnergy.Scaling.affineTime] using hCubeMass
    · simpa [v, PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue,
        PParabolic.Equation.LocalEnergy.Scaling.affineSpace,
        PParabolic.Equation.LocalEnergy.Scaling.affineTime] using hMass
    · simpa [v, PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue,
        PParabolic.Equation.LocalEnergy.Scaling.affineSpace,
        PParabolic.Equation.LocalEnergy.Scaling.affineTime] using hGammaMass
  · intro j z' hz'
    have hpreBall : PParabolic.Equation.LocalEnergy.Scaling.affineSpace (0 : PParabolic.Space n) 1 ⁻¹'
        PParabolic.FunctionSpaces.quantitativePhysicalBall z'.1 (3/8) = PParabolic.FunctionSpaces.quantitativePhysicalBall z'.1 (3/8) := by
      ext x
      simp [PParabolic.Equation.LocalEnergy.Scaling.affineSpace]
    have hplus : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
        (PParabolic.FunctionSpaces.quantitativePhysicalBall z'.1 (3/8)) u (c*t j) 1 := by
      have hscaled : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
          (PParabolic.Equation.LocalEnergy.Scaling.affineSpace (0 : PParabolic.Space n) 1 ⁻¹'
            PParabolic.FunctionSpaces.quantitativePhysicalBall z'.1 (3/8))
          (PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue (0 : PParabolic.Space n) 0 1 c 1 u)
          (t j) 1 := by
        rw [hpreBall]
        simpa [v] using (hall j z' hz').1
      have hs := PParabolic.Regularity.Internal.LocalEnergy.Scaling.l2_lebesgue_slice_of_scaled
        (0 : PParabolic.Space n) 0 (r := 1) (τ := c) (N := 1)
        (by norm_num) hc (by norm_num) (t j) 1
        (PParabolic.FunctionSpaces.quantitativePhysicalBall z'.1 (3/8)) u hscaled
      simpa only [zero_add] using hs
    have hminus : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
        (PParabolic.FunctionSpaces.quantitativePhysicalBall z'.1 (3/8)) u (c*t j) (-1) := by
      have hscaled : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
          (PParabolic.Equation.LocalEnergy.Scaling.affineSpace (0 : PParabolic.Space n) 1 ⁻¹'
            PParabolic.FunctionSpaces.quantitativePhysicalBall z'.1 (3/8))
          (PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue (0 : PParabolic.Space n) 0 1 c 1 u)
          (t j) (-1) := by
        rw [hpreBall]
        simpa [v] using (hall j z' hz').2
      have hs := PParabolic.Regularity.Internal.LocalEnergy.Scaling.l2_lebesgue_slice_of_scaled
        (0 : PParabolic.Space n) 0 (r := 1) (τ := c) (N := 1)
        (by norm_num) hc (by norm_num) (t j) (-1)
        (PParabolic.FunctionSpaces.quantitativePhysicalBall z'.1 (3/8)) u hscaled
      simpa only [zero_add] using hs
    exact ⟨hplus,hminus⟩
  · intro j
    simpa [v, PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue,
      PParabolic.Equation.LocalEnergy.Scaling.affineSpace,
      PParabolic.Equation.LocalEnergy.Scaling.affineTime] using herr j




/-- The common full-measure `L2` slice family, early sequence of initial slices, and
rational later-time parameters. -/
private theorem dr72_source_common_slice_family_and_early_donors {n : ℕ}
    (p : PParabolic.Exponent) (hp2 : 2 ≤ p.val)
    (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsWeakSupersolution p U u)
    (hU : IsOpen U) (c : ℝ) (hc : 0 < c)
    (hcover : closure (PParabolic.spaceTimeCylinder
        {x : PParabolic.Space n | ∀ i, |x i| < 16} 0 c) ⊆ U)
    (u0 : PParabolic.Space n → ℝ)
    (hu0 : Integrable u0 (volume.restrict
      {x : PParabolic.Space n | ∀ i, |x i| < 1}))
    (htrace : ∀ ε > 0, ∃ δ > 0, ∀ h : ℝ, 0 < h → h < δ →
      (∫ t in Ioo (0:ℝ) h, ∫ x in {x : PParabolic.Space n | ∀ i, |x i| < 1},
        |u (x,t)-u0 x|) < ε*h)
    (alpha : ℝ) (halpha : 0 < alpha) (halpha1 : alpha < 1)
    (hdonor : ENNReal.ofReal alpha *
      volume {x : PParabolic.Space n | ∀ i, |x i| < 1} ≤
      (volume.restrict {x : PParabolic.Space n | ∀ i, |x i| < 1})
        {x | 1 ≤ u0 x}) :
    (∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) c),
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
        {x : PParabolic.Space n | ∀ i, |x i| < 16} u t 1 ∧
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
        {x : PParabolic.Space n | ∀ i, |x i| < 16} u t (-1)) ∧
    MemLp u p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
      {x : PParabolic.Space n | ∀ i, |x i| < 16} 0 c) ∧
    MemLp u 2 (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
      {x : PParabolic.Space n | ∀ i, |x i| < 16} 0 c) ∧
    (∃ S : Finset {z : PParabolic.Space n // ∀ i, |z i| < 1},
      S.Nonempty ∧
      (∀ x : PParabolic.Space n, (∀ i, |x i| < 1) →
        ∃ z ∈ S, x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4)) ∧
      let m : ℝ := S.card
      let V : ℝ := (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) (1/4))).toReal
      let gamma : ℝ := min (1/2)
        (alpha*(volume {x : PParabolic.Space n | ∀ i, |x i| < 1}).toReal/(4*m*V))
      0 < gamma ∧ gamma ≤ 1 ∧
      ∃ z ∈ S, ∃ t : ℕ → ℝ,
        StrictAnti t ∧ Tendsto t atTop (𝓝 (0:ℝ)) ∧
        (∀ j, t j ∈ Ioo (0:ℝ) c ∧
          (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
              (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (3/8)) u (t j) 1 ∧
            PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
              (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (3/8)) u (t j) (-1)) ∧
          ENNReal.ofReal (alpha/2) *
              volume {x : PParabolic.Space n | ∀ i, |x i| < 1} ≤
            volume ({x : PParabolic.Space n | ∀ i, |x i| < 1} ∩
              {x | 1/2 < u (x,t j)}) ∧
          ENNReal.ofReal (alpha/(2*m)) *
              volume {x : PParabolic.Space n | ∀ i, |x i| < 1} ≤
            volume ({x : PParabolic.Space n | ∀ i, |x i| < 1} ∩
              {x | 1/2 < u (x,t j)} ∩ PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4)) ∧
          ENNReal.ofReal (gamma*V) ≤
            volume ({x : PParabolic.Space n | ∀ i, |x i| < 1} ∩
              {x | 1/2 < u (x,t j)} ∩ PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4)) ∧
          gamma*V ≤ alpha/(2*m)*
            (volume {x : PParabolic.Space n | ∀ i, |x i| < 1}).toReal) ∧
        ∀ t0 : ℝ, t0 ∈ Ioo (0:ℝ) c →
          (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
              {x : PParabolic.Space n | ∀ i, |x i| < 16} u t0 1 ∧
            PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
              {x : PParabolic.Space n | ∀ i, |x i| < 16} u t0 (-1)) →
          ∃ q : ℚ, max t0 (3*c/4) < (q : ℝ) ∧ (q : ℝ) < c ∧
            ∃ j : ℕ, t j < min t0 (c/2)) := by
  have hgood := dr72_source_ae_l2_slices_on_K16 p hp2 U u hu hU c hc hcover
  let K16 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 16}
  let C16 : Set (PParabolic.Space n) := {x | ∀ i, ‖x i‖ ≤ 16}
  have hC16 : IsCompact C16 := by
    convert isCompact_pi_infinite (fun _ : Fin n => isCompact_closedBall (0 : ℝ) 16)
      using 1
    ext x
    simp only [C16, Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right,
      Real.norm_eq_abs]
  have hKC16 : K16 ⊆ C16 := by
    intro x hx i
    simpa [C16, Real.norm_eq_abs] using (le_of_lt (hx i))
  have hKcompact : IsCompact (closure K16) :=
    hC16.of_isClosed_subset isClosed_closure (closure_minimal hKC16 hC16.isClosed)
  have hclosure : closure (PParabolic.spaceTimeCylinder K16 0 c) =
      closure K16 ×ˢ Icc 0 c := by
    rw [PParabolic.spaceTimeCylinder, closure_prod_eq, closure_Ioo hc.ne]
  have hcompact : IsCompact (closure (PParabolic.spaceTimeCylinder K16 0 c)) := by
    rw [hclosure]
    exact hKcompact.prod isCompact_Icc
  have hLp := dr72_source_lp_cylinder p U u hu hU K16 0 c hc hcompact hcover
  have hL2 := dr72_source_l2_cylinder p hp2 U u hu hU K16 0 c hc hcompact hcover
  have hearly := dr72_source_trace_early_common_ball_sequence p hp2 U u hu hU c hc
    hcover u0 hu0 htrace alpha halpha halpha1 hdonor
  rcases hearly with ⟨S,hS,hcoverS,hrest⟩
  dsimp only at hrest
  rcases hrest with ⟨hgamma,hgamma1,z,hz,t,htanti,htlim,htseq⟩
  refine ⟨hgood,hLp,hL2,⟨S,hS,hcoverS,hgamma,hgamma1,z,hz,t,htanti,htlim,htseq,?_⟩⟩
  intro t0 ht0 hslice0
  have htop : max t0 (3*c/4) < c := by
    apply max_lt
    · exact ht0.2
    · nlinarith [hc]
  obtain ⟨q,hqlo,hqhi⟩ := exists_rat_btwn htop
  have hthreshold : 0 < min t0 (c/2) := by
    apply lt_min
    · exact ht0.1
    · linarith [hc]
  have hevent : ∀ᶠ j : ℕ in atTop, t j < min t0 (c/2) :=
    htlim.eventually (Iio_mem_nhds hthreshold)
  obtain ⟨j,hj⟩ := eventually_atTop.1 hevent
  exact ⟨q,hqlo,hqhi,j,hj j le_rfl⟩


/- The dimensional cover is fixed before the source data and the fraction
of the initial region above the level. The same full-measure time set works on every member of that cover. -/
private theorem dr72_source_step1_fixed_cover {n : ℕ} :
    ∃ S : Finset {z : PParabolic.Space n // ∀ i, |z i| < 1},
      S.Nonempty ∧
      (∀ x : PParabolic.Space n, (∀ i, |x i| < 1) →
        ∃ z ∈ S, x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4)) ∧
      ∀ (p : PParabolic.Exponent), 2 ≤ p.val →
      ∀ alpha : ℝ, 0 < alpha → alpha < 1 →
        let m : ℝ := S.card
        let V : ℝ := (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) (1/4))).toReal
        let gamma : ℝ := min (1/2)
          (alpha*(volume {x : PParabolic.Space n | ∀ i, |x i| < 1}).toReal/(4*m*V))
        0 < gamma ∧ gamma ≤ 1 ∧
        ∀ (c : ℝ), 0 < c →
        ∀ (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ),
          PParabolic.IsWeakSupersolution p U u → IsOpen U →
          (∀ (D : Set (PParabolic.Space n)) (a b : ℝ), IsOpen D → a < b →
            IsCompact (closure (PParabolic.spaceTimeCylinder D a b)) →
            closure (PParabolic.spaceTimeCylinder D a b) ⊆ U →
            MemLp u p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)) ∧
          (closure (PParabolic.spaceTimeCylinder
            {x : PParabolic.Space n | ∀ i, |x i| < 16} 0 c) ⊆ U →
          (∀ᵐ z ∂volume.restrict
            ({x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioo (0:ℝ) c), 0 ≤ u z) →
          (u0 : PParabolic.Space n → ℝ) →
          Integrable u0 (volume.restrict {x : PParabolic.Space n | ∀ i, |x i| < 1}) →
          (∀ ε > 0, ∃ δ > 0, ∀ h : ℝ, 0 < h → h < δ →
            (∫ t in Ioo (0:ℝ) h, ∫ x in {x : PParabolic.Space n | ∀ i, |x i| < 1},
              |u (x,t)-u0 x|) < ε*h) →
          ENNReal.ofReal alpha * volume {x : PParabolic.Space n | ∀ i, |x i| < 1} ≤
            (volume.restrict {x : PParabolic.Space n | ∀ i, |x i| < 1}) {x | 1 ≤ u0 x} →
          (∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) c),
            ∀ z ∈ S,
              PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
                (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (3/8)) u t 1 ∧
              PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
                (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (3/8)) u t (-1)) ∧
          MemLp u p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
            {x : PParabolic.Space n | ∀ i, |x i| < 16} 0 c) ∧
          MemLp u 2 (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
            {x : PParabolic.Space n | ∀ i, |x i| < 16} 0 c) ∧
          ∃ z ∈ S, ∃ t : ℕ → ℝ,
            StrictAnti t ∧ Tendsto t atTop (𝓝 (0:ℝ)) ∧
            (∀ j, t j ∈ Ioo (0:ℝ) c ∧
              (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
                  (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (3/8)) u (t j) 1 ∧
                PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
                  (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (3/8)) u (t j) (-1)) ∧
              ENNReal.ofReal (alpha/2)*
                  volume {x : PParabolic.Space n | ∀ i, |x i| < 1} ≤
                volume ({x : PParabolic.Space n | ∀ i, |x i| < 1} ∩
                  {x | 1/2 < u (x,t j)}) ∧
              ENNReal.ofReal (alpha/(2*m))*
                  volume {x : PParabolic.Space n | ∀ i, |x i| < 1} ≤
                volume ({x : PParabolic.Space n | ∀ i, |x i| < 1} ∩
                  {x | 1/2 < u (x,t j)} ∩ PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4)) ∧
              ENNReal.ofReal (gamma*V) ≤
                volume ({x : PParabolic.Space n | ∀ i, |x i| < 1} ∩
                  {x | 1/2 < u (x,t j)} ∩ PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4)) ∧
              gamma*V ≤ alpha/(2*m)*
                (volume {x : PParabolic.Space n | ∀ i, |x i| < 1}).toReal) ∧
            (∀ j, ∀ z' ∈ S,
              PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
                (PParabolic.FunctionSpaces.quantitativePhysicalBall z'.1 (3/8)) u (t j) 1 ∧
              PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
                (PParabolic.FunctionSpaces.quantitativePhysicalBall z'.1 (3/8)) u (t j) (-1)) ∧
            (∀ j, (∫ x in {x : PParabolic.Space n | ∀ i, |x i| < 1},
              |u (x,t j)-u0 x|) < alpha*(volume {x : PParabolic.Space n | ∀ i, |x i| < 1}).toReal/4)) := by
  obtain ⟨S,hcoverS⟩ := dr72_finite_cube_ball_cover (n := n)
  have hS : S.Nonempty := by
    obtain ⟨z,hz,_⟩ := hcoverS 0 (by intro i; norm_num)
    exact ⟨z,hz⟩
  refine ⟨S,hS,hcoverS,?_⟩
  intro p hp2 alpha halpha halpha1
  let m : ℝ := S.card
  let V : ℝ := (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) (1/4))).toReal
  let K1 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 1}
  let K16 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 16}
  let gamma : ℝ := min (1/2) (alpha*(volume K1).toReal/(4*m*V))
  refine ⟨?_,?_,?_⟩
  ·
    have hm : 0 < m := by
      dsimp [m]
      exact Nat.cast_pos.mpr (Finset.card_pos.mpr hS)
    have hV : 0 < V := by
      dsimp [V]
      exact ENNReal.toReal_pos (ne_of_gt (dr72_unit_ball_volume (n := n)).1)
        (dr72_unit_ball_volume (n := n)).2.ne
    have hK : 0 < (volume K1).toReal := by
      dsimp [K1]
      exact ENNReal.toReal_pos (ne_of_gt (dr72_unit_cube_volume (n := n)).1)
        (dr72_unit_cube_volume (n := n)).2.ne
    exact lt_min (by norm_num) (div_pos (mul_pos halpha hK) (by positivity))
  ·
    exact (min_le_left _ _).trans (by norm_num)
  · intro c hc U u hu hU
    refine ⟨?_,?_⟩
    · intro D a b hD hab hcompact hcontained
      exact dr72_source_lp_cylinder p U u hu hU D a b hab hcompact hcontained
    · intro hcoverU hnon u0 hu0 htrace hdonor
      have hgood := dr72_source_ae_l2_slices_on_K16 p hp2 U u hu hU c hc hcoverU
      have hballK16 : ∀ z : {z : PParabolic.Space n // ∀ i, |z i| < 1},
          PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (3/8) ⊆ K16 := by
        intro z x hx i
        have hcoord : |x i-z.1 i| ≤ PParabolic.spatialLength (x-z.1) := by
          rw [PParabolic.Analysis.spatialLength_eq_norm]
          have h := PiLp.norm_apply_le (PParabolic.HilbertVec.ofVec (x-z.1)) i
          simpa only [PParabolic.HilbertVec.ofVecL_apply, Pi.sub_apply, Real.norm_eq_abs] using h
        have hxcoord : |x i-z.1 i| < 3/8 := lt_of_le_of_lt hcoord hx
        calc
          |x i| = |(x i-z.1 i)+z.1 i| := by congr 1; ring
          _ ≤ |x i-z.1 i|+|z.1 i| := by
            have h := norm_add_le (x i-z.1 i) (z.1 i)
            simpa only [Real.norm_eq_abs] using h
          _ < 3/8+1 := add_lt_add hxcoord (z.2 i)
          _ < 16 := by norm_num
      have hsimul : ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) c),
          ∀ z ∈ S,
            PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
              (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (3/8)) u t 1 ∧
            PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
              (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (3/8)) u t (-1) := by
        filter_upwards [hgood] with t ht
        intro z hz
        exact ⟨PParabolic.Regularity.Internal.LocalEnergy.Degenerate.l2_lebesgue_slice_mono
            (hballK16 z) ht.1,
          PParabolic.Regularity.Internal.LocalEnergy.Degenerate.l2_lebesgue_slice_mono
            (hballK16 z) ht.2⟩
      have hC16 : IsCompact {x : PParabolic.Space n | ∀ i, ‖x i‖ ≤ 16} := by
        convert isCompact_pi_infinite
          (fun _ : Fin n => isCompact_closedBall (0 : ℝ) 16) using 1
        ext x
        simp only [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right,
          Real.norm_eq_abs]
      have hKsubset : K16 ⊆ {x : PParabolic.Space n | ∀ i, ‖x i‖ ≤ 16} := by
        intro x hx i
        simpa [Real.norm_eq_abs] using (le_of_lt (hx i))
      have hKcompact : IsCompact (closure K16) :=
        hC16.of_isClosed_subset isClosed_closure
          (closure_minimal hKsubset hC16.isClosed)
      have hclosure : closure (PParabolic.spaceTimeCylinder K16 0 c) =
          closure K16 ×ˢ Icc 0 c := by
        rw [PParabolic.spaceTimeCylinder, closure_prod_eq, closure_Ioo hc.ne]
      have hcyl : IsCompact
          (closure (PParabolic.spaceTimeCylinder K16 0 c)) := by
        rw [hclosure]
        exact hKcompact.prod isCompact_Icc
      have hLp := dr72_source_lp_cylinder p U u hu hU K16 0 c hc hcyl hcoverU
      have hL2 := dr72_source_l2_cylinder p hp2 U u hu hU K16 0 c hc hcyl hcoverU
      have hearly := dr72_source_trace_early_common_ball_sequence_with_cover
        p hp2 S hS hcoverS U u hu hU c hc hcoverU
        u0 hu0 htrace alpha halpha halpha1 hdonor
      dsimp only [m,V,gamma,K1] at hearly
      rcases hearly with ⟨hγ,hγ1,z,hz,t,hanti,hlim,hseq,hall,herr⟩
      refine ⟨hsimul,hLp,hL2,z,hz,t,hanti,hlim,hseq,?_,?_⟩
      · exact hall
      · exact herr

/- Terminal-slice measure bound for the intrinsic-time estimate, with its
constant given as an explicit parameter. -/
private abbrev DR72DR5PersistenceAt (n : ℕ) (p : PParabolic.Exponent) (C : ℝ) : Prop :=
  ∀ (r k gamma s : ℝ) (y : PParabolic.Space n),
    0 < r → 0 < k → 0 < gamma → gamma ≤ 1 →
    ∀ (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ)
      (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n), IsOpen U →
    (PParabolic.FunctionSpaces.quantitativePhysicalBall y (2*r) ×ˢ
      Ioo s (s+k^(2-p.val)*gamma^(p.val+1)*r^p.val/C)) ⊆ U →
    PParabolic.IsWeakSupersolutionWith p U u G →
    (∀ᵐ z ∂volume.restrict U, 0 ≤ u z) →
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
      (PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r/2)) u s 1 →
    ENNReal.ofReal gamma * volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y r) ≤
      volume {x | x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall y r ∧ k < u (x,s)} →
    ∀ tau : ℝ, tau ∈ Ioo s
      (s+k^(2-p.val)*gamma^(p.val+1)*r^p.val/C) →
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
        (PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r/2)) u tau (-1) →
      ENNReal.ofReal (gamma/8)*volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y r) ≤
        volume {x | x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall y r ∧ gamma*k/8 < u (x,tau)}

/- The finite cover fixes the clock constants, and each good terminal slice
receives the localized energy estimate. -/
/-- The local path estimate for a fixed finite cover and structural constant. -/
private theorem dr72_source_step2_given_constant {n : ℕ}
    (p : PParabolic.Exponent) (hp2 : 2 ≤ p.val)
    (S : Finset {z : PParabolic.Space n // ∀ i, |z i| < 1}) (hS : S.Nonempty)
    (hcoverS : ∀ x : PParabolic.Space n, (∀ i, |x i| < 1) →
      ∃ z ∈ S, x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4))
    (C : ℝ) (hC : 0 < C) :
        ∀ alpha : ℝ, 0 < alpha → alpha < 1 →
          let m : ℝ := S.card
          let V : ℝ := (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) (1/4))).toReal
          let gamma : ℝ := min (1/2)
            (alpha*(volume {x : PParabolic.Space n | ∀ i, |x i| < 1}).toReal/(4*m*V))
          0 < gamma ∧ gamma ≤ 1 ∧
          let r : ℝ := 1/4
          let k : ℝ := 1/2
          let Dgamma : ℝ := k^(2-p.val)*gamma^(p.val+1)*r^p.val/C
          let c : ℝ := min (1/2) (Dgamma/2)
          let gammaStar : ℝ := gamma*(c/(4*Dgamma))^(1/(p.val+1))
          0 < Dgamma ∧ 0 < c ∧ c ≤ 1/2 ∧ c ≤ Dgamma/2 ∧
          0 < gammaStar ∧ gammaStar ≤ gamma ∧ gamma ≤ 1 ∧ gammaStar ≤ 1 ∧
          ∀ (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ),
            PParabolic.IsWeakSupersolution p U u →
            IsOpen U →
            closure (PParabolic.spaceTimeCylinder
              {x : PParabolic.Space n | ∀ i, |x i| < 16} 0 c) ⊆ U →
            (∀ᵐ z ∂volume.restrict
              ({x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioo (0:ℝ) c), 0 ≤ u z) →
            (u0 : PParabolic.Space n → ℝ) →
            Integrable u0 (volume.restrict {x : PParabolic.Space n | ∀ i, |x i| < 1}) →
            (∀ ε > 0, ∃ δ > 0, ∀ h : ℝ, 0 < h → h < δ →
              (∫ t in Ioo (0:ℝ) h, ∫ x in {x : PParabolic.Space n | ∀ i, |x i| < 1},
                |u (x,t)-u0 x|) < ε*h) →
            ENNReal.ofReal alpha * volume {x : PParabolic.Space n | ∀ i, |x i| < 1} ≤
              (volume.restrict {x : PParabolic.Space n | ∀ i, |x i| < 1}) {x | 1 ≤ u0 x} →
            ∃ z ∈ S, ∃ t : ℕ → ℝ,
              StrictAnti t ∧ Tendsto t atTop (𝓝 (0:ℝ)) ∧
              (∀ j, t j ∈ Ioo (0:ℝ) c ∧
                (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
                    (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (3/8)) u (t j) 1 ∧
                  PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
                    (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (3/8)) u (t j) (-1)) ∧
                ENNReal.ofReal (alpha/(2*m)) *
                    volume {x : PParabolic.Space n | ∀ i, |x i| < 1} ≤
                  volume ({x : PParabolic.Space n | ∀ i, |x i| < 1} ∩
                    {x | 1/2 < u (x,t j)} ∩ PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4)) ∧
                ENNReal.ofReal (gamma*V) ≤
                  volume ({x : PParabolic.Space n | ∀ i, |x i| < 1} ∩
                    {x | 1/2 < u (x,t j)} ∩ PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4)) ∧
                gamma*V ≤ alpha/(2*m)*
                  (volume {x : PParabolic.Space n | ∀ i, |x i| < 1}).toReal) ∧
              (∀ t0 : ℝ, t0 ∈ Ioo (0:ℝ) c →
                (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
                    {x : PParabolic.Space n | ∀ i, |x i| < 16} u t0 1 ∧
                  PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
                    {x : PParabolic.Space n | ∀ i, |x i| < 16} u t0 (-1)) →
                ∃ q : ℝ, (∃ qRat : ℚ, (qRat : ℝ) = q) ∧
                  max t0 (3*c/4) < q ∧ q < c ∧
                  ∃ j : ℕ, t j < min t0 (c/2) ∧
                    c/4 < q-t j ∧ q-t j < c ∧
                    let gammaJQ : ℝ := gamma*((q-t j)/Dgamma)^(1/(p.val+1))
                    gammaStar ≤ gammaJQ ∧ gammaJQ ≤ gamma ∧ gamma ≤ 1 ∧
                    t j+k^(2-p.val)*gammaJQ^(p.val+1)*r^p.val/C=q ∧
                    ∃ epsilon : ℝ,
                      0 < epsilon ∧ epsilon < min (1/4) (min ((t j)/2) ((c-q)/2)) ∧
                      let W : Set (PParabolic.Space n × ℝ) :=
                        PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/2+epsilon) ×ˢ Ioo (t j-epsilon) (q+epsilon)
                      ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
                        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u G ∧
                        PParabolic.IsWeakSupersolutionWith p U u G ∧
                        IsOpen W ∧
                        W ⊆ {x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioo (0:ℝ) c ∧
                        IsCompact (closure (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/2)) ×ˢ Icc (t j) q) ∧
                        closure (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/2)) ×ˢ Icc (t j) q ⊆ W ∧
                        PParabolic.IsWeakSupersolutionWith p W u G ∧
                        (∀ᵐ x ∂(volume.restrict W), 0 ≤ u x)) := by
  intro alpha halpha halpha1
  let m : ℝ := S.card
  let V : ℝ := (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) (1/4))).toReal
  let K1 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 1}
  let K16 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 16}
  let gamma : ℝ := min (1/2) (alpha*(volume K1).toReal/(4*m*V))
  have hKvol := dr72_unit_cube_volume (n := n)
  have hVvol := dr72_unit_ball_volume (n := n)
  have hmpos : 0 < m := by
    dsimp [m]
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr hS)
  have hVpos : 0 < V := by
    dsimp [V]
    exact ENNReal.toReal_pos (ne_of_gt hVvol.1) hVvol.2.ne
  have hKrealpos : 0 < (volume K1).toReal :=
    ENNReal.toReal_pos (ne_of_gt hKvol.1) hKvol.2.ne
  have hgamma : 0 < gamma := by
    dsimp [gamma]
    exact lt_min (by norm_num) (div_pos (mul_pos halpha hKrealpos) (by positivity))
  have hgamma1 : gamma ≤ 1 := by
    dsimp [gamma]
    exact (min_le_left _ _).trans (by norm_num)
  let r : ℝ := 1/4
  let k : ℝ := 1/2
  let Dgamma : ℝ := k^(2-p.val)*gamma^(p.val+1)*r^p.val/C
  let c : ℝ := min (1/2) (Dgamma/2)
  let gammaStar : ℝ := gamma*(c/(4*Dgamma))^(1/(p.val+1))
  have hclock := dr72_persistence_clock_parameters p C gamma hC hgamma hgamma1
  have hclock' :
      0 < Dgamma ∧ 0 < c ∧ c ≤ (1:ℝ)/2 ∧ c ≤ Dgamma/2 ∧
      0 < gammaStar ∧ gammaStar ≤ gamma ∧ gamma ≤ 1 ∧ gammaStar ≤ 1 ∧
      ∀ delta : ℝ, c/4 < delta → delta < c →
        let gammaDelta : ℝ := gamma*(delta/Dgamma)^(1/(p.val+1))
        gammaStar ≤ gammaDelta ∧ gammaDelta ≤ gamma ∧ gammaDelta ≤ 1 ∧
          k^(2-p.val)*gammaDelta^(p.val+1)*r^p.val/C=delta := by
    simpa only [r,k,Dgamma,c,gammaStar] using hclock
  refine ⟨hgamma,hgamma1,hclock'.1,hclock'.2.1,hclock'.2.2.1,hclock'.2.2.2.1,
    hclock'.2.2.2.2.1,hclock'.2.2.2.2.2.1,hclock'.2.2.2.2.2.2.1,
    hclock'.2.2.2.2.2.2.2.1,?_⟩
  intro U u hu hU hcoverU hnon u0 hu0 htrace hdonor
  have hearly := dr72_source_trace_early_common_ball_sequence_with_cover
    p hp2 S hS hcoverS U u hu hU c hclock'.2.1 hcoverU u0 hu0 htrace
    alpha halpha halpha1 hdonor
  dsimp only [m,V,gamma] at hearly
  rcases hearly with ⟨hseqGamma,hseqGamma1,z,hz,t,hrest⟩
  rcases hrest with ⟨hanti,hrest⟩
  rcases hrest with ⟨htlim,hrest⟩
  rcases hrest with ⟨hseq,hrest⟩
  rcases hrest with ⟨_hall,_herr⟩
  have hseq' : ∀ j, t j ∈ Ioo (0:ℝ) c ∧
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
          (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (3/8)) u (t j) 1 ∧
        PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
          (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (3/8)) u (t j) (-1)) ∧
      ENNReal.ofReal (alpha/(2*m))*volume K1 ≤
        volume (K1 ∩ {x | 1/2 < u (x,t j)} ∩
          PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4)) ∧
      ENNReal.ofReal (gamma*V) ≤
        volume (K1 ∩ {x | 1/2 < u (x,t j)} ∩
          PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4)) ∧
      gamma*V ≤ alpha/(2*m)*(volume K1).toReal := by
    intro j
    rcases hseq j with ⟨ht,hrest⟩
    rcases hrest with ⟨hSlices,hrest⟩
    rcases hrest with ⟨_hCubeMass,hrest⟩
    rcases hrest with ⟨hMass,hrest⟩
    rcases hrest with ⟨hGammaMass,hgammaV⟩
    exact ⟨ht,hSlices,hMass,hGammaMass,hgammaV⟩
  refine ⟨z,hz,t,hanti,htlim,hseq',?_⟩
  intro t0 ht0 hslice0
  obtain ⟨qRat,hqloRat,hqhiRat⟩ := exists_rat_btwn (show max t0 (3*c/4) < c by
    apply max_lt
    · exact ht0.2
    · nlinarith [hclock'.2.1])
  let q : ℝ := qRat
  have hqlo : max t0 (3*c/4) < q := by simpa [q] using hqloRat
  have hqhi : q < c := by simpa [q] using hqhiRat
  obtain ⟨j,hj⟩ : ∃ j : ℕ, t j < min t0 (c/2) := by
    have hminpos : 0 < min t0 (c/2) := by
      apply lt_min
      · exact ht0.1
      · linarith [hclock'.2.1]
    have hevent : ∀ᶠ j : ℕ in atTop, t j < min t0 (c/2) :=
      htlim.eventually (Iio_mem_nhds hminpos)
    obtain ⟨j,hj⟩ := eventually_atTop.1 hevent
    exact ⟨j,hj j le_rfl⟩
  have hdeltaLower : c/4 < q-t j := by
    have hq34 : 3*c/4 < q := lt_of_le_of_lt (le_max_right _ _) hqlo
    have htjc : t j < c/2 := lt_of_lt_of_le hj (min_le_right _ _)
    nlinarith [hq34,htjc]
  have htjpos : 0 < t j := (hseq j).1.1
  have hdeltaUpper : q-t j < c := by
    linarith [hqhi,htjpos]
  let gammaJQ : ℝ := gamma*((q-t j)/Dgamma)^(1/(p.val+1))
  have hdelta := hclock'.2.2.2.2.2.2.2.2 (q-t j) hdeltaLower hdeltaUpper
  have hgammaJQ : gammaStar ≤ gammaJQ ∧ gammaJQ ≤ gamma ∧ gamma ≤ 1 := by
    exact ⟨hdelta.1,hdelta.2.1,hgamma1⟩
  have hdeltaClock : k^(2-p.val)*gammaJQ^(p.val+1)*r^p.val/C=q-t j := by
    simpa [gammaJQ] using hdelta.2.2.2
  have hclockEq : t j+k^(2-p.val)*gammaJQ^(p.val+1)*r^p.val/C=q := by
    linarith [hdeltaClock]
  let epsilon : ℝ := min (1/4) (min ((t j)/2) ((c-q)/2))/2
  have hgap : 0 < c-q := sub_pos.mpr hqhi
  have hminpos : 0 < min (1/4) (min ((t j)/2) ((c-q)/2)) := by
    apply lt_min
    · norm_num
    · apply lt_min
      · exact half_pos htjpos
      · exact half_pos hgap
  have hepsilonPos : 0 < epsilon := by
    dsimp [epsilon]
    positivity
  have hepsilonLt : epsilon < min (1/4) (min ((t j)/2) ((c-q)/2)) := by
    dsimp [epsilon]
    linarith [hminpos]
  have hepsilonBall : epsilon < 1/4 :=
    lt_of_lt_of_le hepsilonLt (min_le_left (1/4:ℝ) _)
  have hepsilonStart : epsilon < t j/2 :=
    lt_of_lt_of_le hepsilonLt ((min_le_right (1/4:ℝ) _).trans
      (min_le_left (t j/2) ((c-q)/2)))
  have hepsilonEnd : epsilon < (c-q)/2 :=
    lt_of_lt_of_le hepsilonLt ((min_le_right (1/4:ℝ) _).trans
      (min_le_right (t j/2) ((c-q)/2)))
  have hcHalf : c/2 ≤ 3*c/4 := by nlinarith [hclock'.2.1]
  have hhalfq : c/2 < q :=
    lt_of_le_of_lt (hcHalf.trans (le_max_right t0 (3*c/4))) hqlo
  have htjq : t j < q :=
    lt_trans (lt_of_lt_of_le hj (min_le_right t0 (c/2))) hhalfq
  obtain ⟨G,hcoherent,hraw,hWopen,hWsource,hcompact,hregistry,hrawW,hnonW⟩ :=
    dr72_localized_raw_source p U u hu hU c hclock'.2.1 hcoverU hnon z.1 z.2 (t j) q epsilon
      htjpos htjq hqhi hepsilonPos hepsilonBall hepsilonStart hepsilonEnd
  refine ⟨q,⟨qRat,rfl⟩,hqlo,hqhi,j,hj,hdeltaLower,hdeltaUpper,?_⟩
  dsimp only [gammaJQ]
  refine ⟨?_,?_,hgamma1,?_,⟨epsilon,hepsilonPos,hepsilonLt,?_⟩⟩
  · simpa [gammaStar,gamma,gammaJQ,Dgamma,c,r,k,K1,m,V] using hgammaJQ.1
  · simpa [gamma,gammaJQ,Dgamma,c,r,k,K1,m,V] using hgammaJQ.2.1
  · simpa [gammaJQ,gamma,Dgamma,c,r,k,K1,m,V] using hclockEq
  · exact ⟨G,hcoherent,hraw,hWopen,hWsource,hcompact,hregistry,hrawW,hnonW⟩

private theorem dr72_source_step2_parameters_and_local_paths {n : ℕ}
    (hn : 1 ≤ n) :
    ∃ S : Finset {z : PParabolic.Space n // ∀ i, |z i| < 1},
      S.Nonempty ∧
      (∀ x : PParabolic.Space n, (∀ i, |x i| < 1) →
        ∃ z ∈ S, x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4)) ∧
      ∀ (p : PParabolic.Exponent), 2 ≤ p.val →
      ∃ C : ℝ, 0 < C ∧ DR72DR5PersistenceAt n p C ∧
        ∀ alpha : ℝ, 0 < alpha → alpha < 1 →
          let m : ℝ := S.card
          let V : ℝ := (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) (1/4))).toReal
          let gamma : ℝ := min (1/2)
            (alpha*(volume {x : PParabolic.Space n | ∀ i, |x i| < 1}).toReal/(4*m*V))
          0 < gamma ∧ gamma ≤ 1 ∧
          let r : ℝ := 1/4
          let k : ℝ := 1/2
          let Dgamma : ℝ := k^(2-p.val)*gamma^(p.val+1)*r^p.val/C
          let c : ℝ := min (1/2) (Dgamma/2)
          let gammaStar : ℝ := gamma*(c/(4*Dgamma))^(1/(p.val+1))
          0 < Dgamma ∧ 0 < c ∧ c ≤ 1/2 ∧ c ≤ Dgamma/2 ∧
          0 < gammaStar ∧ gammaStar ≤ gamma ∧ gamma ≤ 1 ∧ gammaStar ≤ 1 ∧
          (∀ (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ),
            PParabolic.IsWeakSupersolution p U u →
            IsOpen U →
            closure (PParabolic.spaceTimeCylinder
              {x : PParabolic.Space n | ∀ i, |x i| < 16} 0 c) ⊆ U →
            (∀ᵐ z ∂volume.restrict
              ({x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioo (0:ℝ) c), 0 ≤ u z) →
            (u0 : PParabolic.Space n → ℝ) →
            Integrable u0 (volume.restrict {x : PParabolic.Space n | ∀ i, |x i| < 1}) →
            (∀ ε > 0, ∃ δ > 0, ∀ h : ℝ, 0 < h → h < δ →
              (∫ t in Ioo (0:ℝ) h, ∫ x in {x : PParabolic.Space n | ∀ i, |x i| < 1},
                |u (x,t)-u0 x|) < ε*h) →
            ENNReal.ofReal alpha * volume {x : PParabolic.Space n | ∀ i, |x i| < 1} ≤
              (volume.restrict {x : PParabolic.Space n | ∀ i, |x i| < 1}) {x | 1 ≤ u0 x} →
            ∃ z ∈ S, ∃ t : ℕ → ℝ,
              StrictAnti t ∧ Tendsto t atTop (𝓝 (0:ℝ)) ∧
              (∀ j, t j ∈ Ioo (0:ℝ) c ∧
                (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
                    (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (3/8)) u (t j) 1 ∧
                  PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
                    (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (3/8)) u (t j) (-1)) ∧
                ENNReal.ofReal (alpha/(2*m)) *
                    volume {x : PParabolic.Space n | ∀ i, |x i| < 1} ≤
                  volume ({x : PParabolic.Space n | ∀ i, |x i| < 1} ∩
                    {x | 1/2 < u (x,t j)} ∩ PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4)) ∧
                ENNReal.ofReal (gamma*V) ≤
                  volume ({x : PParabolic.Space n | ∀ i, |x i| < 1} ∩
                    {x | 1/2 < u (x,t j)} ∩ PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4)) ∧
                gamma*V ≤ alpha/(2*m)*
                  (volume {x : PParabolic.Space n | ∀ i, |x i| < 1}).toReal) ∧
              (∀ t0 : ℝ, t0 ∈ Ioo (0:ℝ) c →
                (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
                    {x : PParabolic.Space n | ∀ i, |x i| < 16} u t0 1 ∧
                  PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
                    {x : PParabolic.Space n | ∀ i, |x i| < 16} u t0 (-1)) →
                ∃ q : ℝ, (∃ qRat : ℚ, (qRat : ℝ) = q) ∧
                  max t0 (3*c/4) < q ∧ q < c ∧
                  ∃ j : ℕ, t j < min t0 (c/2) ∧
                    c/4 < q-t j ∧ q-t j < c ∧
                    let gammaJQ : ℝ := gamma*((q-t j)/Dgamma)^(1/(p.val+1))
                    gammaStar ≤ gammaJQ ∧ gammaJQ ≤ gamma ∧ gamma ≤ 1 ∧
                    t j+k^(2-p.val)*gammaJQ^(p.val+1)*r^p.val/C=q ∧
                    ∃ epsilon : ℝ,
                      0 < epsilon ∧ epsilon < min (1/4) (min ((t j)/2) ((c-q)/2)) ∧
                      let W : Set (PParabolic.Space n × ℝ) :=
                        PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/2+epsilon) ×ˢ Ioo (t j-epsilon) (q+epsilon)
                      ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
                        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u G ∧
                        PParabolic.IsWeakSupersolutionWith p U u G ∧
                        IsOpen W ∧
                        W ⊆ {x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioo (0:ℝ) c ∧
                        IsCompact (closure (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/2)) ×ˢ Icc (t j) q) ∧
                        closure (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/2)) ×ˢ Icc (t j) q ⊆ W ∧
                        PParabolic.IsWeakSupersolutionWith p W u G ∧
                        (∀ᵐ x ∂(volume.restrict W), 0 ≤ u x)) ∧
            ∀ t0 : ℝ, t0 ∈ Ioo (0:ℝ) c →
              (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
                  {x : PParabolic.Space n | ∀ i, |x i| < 16} u t0 1 ∧
                PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
                  {x : PParabolic.Space n | ∀ i, |x i| < 16} u t0 (-1)) →
              ∃ q : ℚ, max t0 (3*c/4) < (q : ℝ) ∧ (q : ℝ) < c ∧
                ∃ j : ℕ, t j < min t0 (c/2)) ∧
          ∀ (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ),
            PParabolic.IsWeakSupersolution p U u →
            IsOpen U →
            closure (PParabolic.spaceTimeCylinder
              {x : PParabolic.Space n | ∀ i, |x i| < 16} 0 c) ⊆ U →
            (∀ᵐ z ∂volume.restrict
              ({x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioo (0:ℝ) c), 0 ≤ u z) →
            (u0 : PParabolic.Space n → ℝ) →
            Integrable u0 (volume.restrict {x : PParabolic.Space n | ∀ i, |x i| < 1}) →
            (∀ ε > 0, ∃ δ > 0, ∀ h : ℝ, 0 < h → h < δ →
              (∫ t in Ioo (0:ℝ) h, ∫ x in {x : PParabolic.Space n | ∀ i, |x i| < 1},
                |u (x,t)-u0 x|) < ε*h) →
            ENNReal.ofReal alpha * volume {x : PParabolic.Space n | ∀ i, |x i| < 1} ≤
              (volume.restrict {x : PParabolic.Space n | ∀ i, |x i| < 1}) {x | 1 ≤ u0 x} →
            ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) c),
              PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
                {x : PParabolic.Space n | ∀ i, |x i| < 16} u t 1 ∧
              PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
                {x : PParabolic.Space n | ∀ i, |x i| < 16} u t (-1) := by
  obtain ⟨S,hcoverS⟩ := dr72_finite_cube_ball_cover (n := n)
  have hS : S.Nonempty := by
    obtain ⟨z,hz,_⟩ := hcoverS 0 (by intro i; norm_num)
    exact ⟨z,hz⟩
  refine ⟨S,hS,hcoverS,?_⟩
  intro p hp2
  obtain ⟨A,C,hA,hC,_hCb,_hDR5⟩ := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr5_source_paragraph_composition n hn p
  have hDR5 : DR72DR5PersistenceAt n p C := by
    intro r k gamma s y hr hk hg hg1 U u G hU hcover hweak hnon hs hdonor tau htau hgood
    exact ( _hDR5 r k gamma s y hr hk hg hg1 U u G hU hcover hweak hnon hs hdonor
      tau htau hgood).2.2.2
  refine ⟨C,hC,hDR5,?_⟩
  intro alpha halpha halpha1
  have hresult := dr72_source_step2_given_constant p hp2 S hS hcoverS C hC
    alpha halpha halpha1
  rcases hresult with
    ⟨hgamma,hgamma1,hD,hc0,hchalf,hcD,hgs,hgsg,hgamma',hgs1,hsource⟩
  let m : ℝ := S.card
  let V : ℝ := (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) (1/4))).toReal
  let K1 : Set (PParabolic.Space n) := {x : PParabolic.Space n | ∀ i, |x i| < 1}
  let gamma : ℝ := min (1/2) (alpha*(volume K1).toReal/(4*m*V))
  let Dgamma : ℝ := (1/2)^(2-p.val)*gamma^(p.val+1)*(1/4)^p.val/C
  let c : ℝ := min (1/2) (Dgamma/2)
  have hDgamma : 0 < Dgamma := by
    simpa [Dgamma,gamma,K1,V,m] using hD
  have hc : 0 < c := by
    dsimp [c]
    exact lt_min (by norm_num) (div_pos hDgamma (by norm_num))
  refine ⟨hgamma,hgamma1,hD,hc,hchalf,hcD,hgs,hgsg,hgamma',hgs1,?_ ,?_⟩
  · intro U u hu hU hcoverU hnon u0 hu0 htrace hdonor
    have hsourceAt := hsource U u hu hU hcoverU hnon u0 hu0 htrace hdonor
    rcases hsourceAt with ⟨z,hz,t,hanti,htlim,hseq,hpath⟩
    have hrat : ∀ t0 : ℝ, t0 ∈ Ioo (0:ℝ) c →
        (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
            {x : PParabolic.Space n | ∀ i, |x i| < 16} u t0 1 ∧
          PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
            {x : PParabolic.Space n | ∀ i, |x i| < 16} u t0 (-1)) →
        ∃ q : ℚ, max t0 (3*c/4) < (q : ℝ) ∧ (q : ℝ) < c ∧
          ∃ j : ℕ, t j < min t0 (c/2) := by
      intro t0 ht0 hslice0
      obtain ⟨q,hqRat,hqlo,hqhi,j,hj,_hdeltaLo,_hdeltaHi,_hpath⟩ :=
        hpath t0 ht0 hslice0
      rcases hqRat with ⟨qRat,hqeq⟩
      refine ⟨qRat, ?_, ?_, j, hj⟩
      · simpa only [← hqeq] using hqlo
      · simpa only [← hqeq] using hqhi
    exact ⟨z,hz,t,hanti,htlim,hseq,hpath,hrat⟩
  · intro U u hu hU hcoverU hnon u0 hu0 htrace hdonor
    exact dr72_source_ae_l2_slices_on_K16 p hp2 U u hu hU c hc hcoverU

/- The next estimate uses the chosen sequence and the same constant that
defines its clock. -/
private theorem dr72_source_step3_claim1_ball_fraction {n : ℕ}
    (hn : 1 ≤ n) :
    ∃ S : Finset {z : PParabolic.Space n // ∀ i, |z i| < 1},
      S.Nonempty ∧
      (∀ x : PParabolic.Space n, (∀ i, |x i| < 1) →
        ∃ z ∈ S, x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4)) ∧
      ∀ (p : PParabolic.Exponent), 2 ≤ p.val →
      ∃ A C : ℝ, 0 < A ∧ 0 < C ∧ 4*A*(5*(n:ℝ))^p.val ≤ C ∧
        DR72DR5PersistenceAt n p C ∧
        ∀ alpha : ℝ, 0 < alpha → alpha < 1 →
          let m : ℝ := S.card
          let V : ℝ := (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) (1/4))).toReal
          let K1 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 1}
          let gamma : ℝ := min (1/2) (alpha*(volume K1).toReal/(4*m*V))
          0 < gamma ∧ gamma ≤ 1 ∧
          let r : ℝ := 1/4
          let k : ℝ := 1/2
          let Dgamma : ℝ := k^(2-p.val)*gamma^(p.val+1)*r^p.val/C
          let c : ℝ := min (1/2) (Dgamma/2)
          let gammaStar : ℝ := gamma*(c/(4*Dgamma))^(1/(p.val+1))
          0 < Dgamma ∧ 0 < c ∧ c ≤ 1/2 ∧ c ≤ Dgamma/2 ∧
          0 < gammaStar ∧ gammaStar ≤ gamma ∧ gamma ≤ 1 ∧ gammaStar ≤ 1 ∧
          ∀ (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ),
            PParabolic.IsWeakSupersolution p U u → IsOpen U →
            closure (PParabolic.spaceTimeCylinder
              {x : PParabolic.Space n | ∀ i, |x i| < 16} 0 c) ⊆ U →
            (∀ᵐ z ∂volume.restrict
              ({x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioo (0:ℝ) c), 0 ≤ u z) →
            (u0 : PParabolic.Space n → ℝ) →
            Integrable u0 (volume.restrict K1) →
            (∀ ε > 0, ∃ δ > 0, ∀ h : ℝ, 0 < h → h < δ →
              (∫ t in Ioo (0:ℝ) h, ∫ x in K1, |u (x,t)-u0 x|) < ε*h) →
            ENNReal.ofReal alpha * volume K1 ≤
              (volume.restrict K1) {x | 1 ≤ u0 x} →
            ∃ z ∈ S, ∃ t : ℕ → ℝ, StrictAnti t ∧ Tendsto t atTop (𝓝 (0:ℝ)) ∧
              (∀ j, t j ∈ Ioo (0:ℝ) c ∧
                (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
                    (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (3/8)) u (t j) 1 ∧
                  PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
                    (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (3/8)) u (t j) (-1)) ∧
                ENNReal.ofReal (alpha/(2*m))*volume K1 ≤
                  volume (K1 ∩ {x | 1/2 < u (x,t j)} ∩ PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4)) ∧
                ENNReal.ofReal (gamma*V) ≤
                  volume (K1 ∩ {x | 1/2 < u (x,t j)} ∩ PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4)) ∧
                gamma*V ≤ alpha/(2*m)*(volume K1).toReal) ∧
              (∀ t0 : ℝ, t0 ∈ Ioo (0:ℝ) c →
                (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
                    {x : PParabolic.Space n | ∀ i, |x i| < 16} u t0 1 ∧
                  PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
                    {x : PParabolic.Space n | ∀ i, |x i| < 16} u t0 (-1)) →
                (∃ q : ℝ, (∃ qRat : ℚ, (qRat : ℝ) = q) ∧
                  max t0 (3*c/4) < q ∧ q < c ∧ ∃ j : ℕ,
                    t j < min t0 (c/2) ∧ t j < t0 ∧ t0 < q ∧
                    c/4 < q-t j ∧ q-t j < c ∧
                    let gammaJQ : ℝ := gamma*((q-t j)/Dgamma)^(1/(p.val+1))
                    gammaStar ≤ gammaJQ ∧ gammaJQ ≤ gamma ∧ gamma ≤ 1 ∧
                    t j+k^(2-p.val)*gammaJQ^(p.val+1)*r^p.val/C=q ∧
                    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
                      (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (3/8)) u (t j) 1 ∧
                    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
                      (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (3/8)) u t0 (-1) ∧
                    ENNReal.ofReal gammaJQ *
                        volume (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4)) ≤
                      volume {x | x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4) ∧
                        1/2 < u (x,t j)} ∧
                    ∃ epsilon : ℝ, 0 < epsilon ∧
                      epsilon < min (1/4) (min ((t j)/2) ((c-q)/2)) ∧
                      let W : Set (PParabolic.Space n × ℝ) :=
                        PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/2+epsilon) ×ˢ Ioo (t j-epsilon) (q+epsilon)
                      ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
                        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u G ∧
                        PParabolic.IsWeakSupersolutionWith p U u G ∧
                        IsOpen W ∧ W ⊆
                          {x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioo (0:ℝ) c ∧
                        IsCompact (closure (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/2)) ×ˢ Icc (t j) q) ∧
                        closure (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/2)) ×ˢ Icc (t j) q ⊆ W ∧
                        PParabolic.IsWeakSupersolutionWith p W u G ∧
                        (∀ᵐ x ∂volume.restrict W, 0 ≤ u x) ∧
                        ENNReal.ofReal (gammaJQ/8) *
                          volume (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4)) ≤
                          volume {x | x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4) ∧
                            gammaJQ/16 < u (x,t0)} ∧
                        {x | x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4) ∧
                          gammaJQ/16 < u (x,t0)} ⊆
                          {x | x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4) ∧
                            gammaStar/16 < u (x,t0)}) ∧
                ENNReal.ofReal (gammaStar/8) *
                    volume (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4)) ≤
                  volume {x | x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4) ∧
                    gammaStar/16 < u (x,t0)}) := by
  obtain ⟨S,hcoverS⟩ := dr72_finite_cube_ball_cover (n := n)
  have hS : S.Nonempty := by
    obtain ⟨z,hz,_⟩ := hcoverS 0 (by intro i; norm_num)
    exact ⟨z,hz⟩
  refine ⟨S,hS,hcoverS,?_⟩
  intro p hp2
  obtain ⟨A,C,hA,hC,hCb,hstep⟩ := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr5_source_paragraph_composition n hn p
  have hDR5persist : DR72DR5PersistenceAt n p C := by
    intro r k gamma s y hr hk hg hg1 U u G hU hcover hweak hnon hs hdonor tau htau hgood
    exact (hstep r k gamma s y hr hk hg hg1 U u G hU hcover hweak hnon hs hdonor
      tau htau hgood).2.2.2
  refine ⟨A,C,hA,hC,hCb,hDR5persist,?_⟩
  intro alpha halpha halpha1
  let m : ℝ := S.card
  let V : ℝ := (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) (1/4))).toReal
  let K1 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 1}
  let K16 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 16}
  let gamma : ℝ := min (1/2) (alpha*(volume K1).toReal/(4*m*V))
  let r : ℝ := 1/4
  let k : ℝ := 1/2
  let Dgamma : ℝ := k^(2-p.val)*gamma^(p.val+1)*r^p.val/C
  let c : ℝ := min (1/2) (Dgamma/2)
  let gammaStar : ℝ := gamma*(c/(4*Dgamma))^(1/(p.val+1))
  have hstep2 := dr72_source_step2_given_constant p hp2 S hS hcoverS C hC
    alpha halpha halpha1
  rcases hstep2 with ⟨hgamma,hgamma1,hD,hc,hchalf,hcD,hgs,hgsg,hgamma',hgs1,hsource⟩
  have hstep2data : ∀ (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ),
      PParabolic.IsWeakSupersolution p U u → IsOpen U →
      closure (PParabolic.spaceTimeCylinder K16 0 c) ⊆ U →
      (∀ᵐ z ∂volume.restrict (K16 ×ˢ Ioo (0:ℝ) c), 0 ≤ u z) →
      (u0 : PParabolic.Space n → ℝ) → Integrable u0 (volume.restrict K1) →
      (∀ ε > 0, ∃ δ > 0, ∀ h : ℝ, 0 < h → h < δ →
        (∫ t in Ioo (0:ℝ) h, ∫ x in K1, |u (x,t)-u0 x|) < ε*h) →
      ENNReal.ofReal alpha * volume K1 ≤ (volume.restrict K1) {x | 1 ≤ u0 x} →
      ∃ z ∈ S, ∃ t : ℕ → ℝ, StrictAnti t ∧ Tendsto t atTop (𝓝 (0:ℝ)) ∧
        (∀ j, t j ∈ Ioo (0:ℝ) c ∧
          (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
              (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (3/8)) u (t j) 1 ∧
            PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
              (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (3/8)) u (t j) (-1)) ∧
          ENNReal.ofReal (alpha/(2*m))*volume K1 ≤
            volume (K1 ∩ {x | 1/2 < u (x,t j)} ∩ PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4)) ∧
          ENNReal.ofReal (gamma*V) ≤
            volume (K1 ∩ {x | 1/2 < u (x,t j)} ∩ PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4)) ∧
          gamma*V ≤ alpha/(2*m)*(volume K1).toReal) ∧
        ∀ t0 : ℝ, t0 ∈ Ioo (0:ℝ) c →
          (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice K16 u t0 1 ∧
            PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice K16 u t0 (-1)) →
          ∃ q : ℝ, (∃ qRat : ℚ, (qRat : ℝ) = q) ∧
                  max t0 (3*c/4) < q ∧ q < c ∧ ∃ j : ℕ,
            t j < min t0 (c/2) ∧ c/4 < q-t j ∧ q-t j < c ∧
            let gammaJQ : ℝ := gamma*((q-t j)/Dgamma)^(1/(p.val+1))
            gammaStar ≤ gammaJQ ∧ gammaJQ ≤ gamma ∧ gamma ≤ 1 ∧
            t j+k^(2-p.val)*gammaJQ^(p.val+1)*r^p.val/C=q ∧
            ∃ epsilon : ℝ, 0 < epsilon ∧
              epsilon < min (1/4) (min ((t j)/2) ((c-q)/2)) ∧
              let W : Set (PParabolic.Space n × ℝ) :=
                PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/2+epsilon) ×ˢ Ioo (t j-epsilon) (q+epsilon)
              ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
                PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u G ∧
                PParabolic.IsWeakSupersolutionWith p U u G ∧
                IsOpen W ∧ W ⊆ K16 ×ˢ Ioo (0:ℝ) c ∧
                IsCompact (closure (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/2)) ×ˢ Icc (t j) q) ∧
                closure (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/2)) ×ˢ Icc (t j) q ⊆ W ∧
                PParabolic.IsWeakSupersolutionWith p W u G ∧
                (∀ᵐ x ∂volume.restrict W, 0 ≤ u x) := by
    intro U u hu hU hcoverU hnon u0 hu0 htrace hdonor
    have h := hsource U u hu hU hcoverU hnon u0 hu0 htrace hdonor
    dsimp only [m,V,K1,gamma,r,k,Dgamma,c,gammaStar] at h
    rcases h with ⟨z,hz,t,hanti,htlim,hseq,hpaths⟩
    exact ⟨z,hz,t,hanti,htlim,hseq,hpaths⟩
  refine ⟨hgamma,hgamma1,hD,hc,hchalf,hcD,hgs,hgsg,hgamma',hgs1,?_⟩
  intro U u hu hU hcoverU hnon u0 hu0 htrace hdonor
  have hpaths := hstep2data U u hu hU hcoverU hnon u0 hu0 htrace hdonor
  rcases hpaths with ⟨z,hz,t,hanti,htlim,hseq,hforall⟩
  refine ⟨z,hz,t,hanti,htlim,hseq,?_⟩
  intro t0 ht0 hslice0
  obtain ⟨q,hqRat,hqlo,hqhi,j,hj,hdeltaLower,hdeltaUpper,hgstarJ,hJgamma,hgammaOne,hclockEq,
    epsilon,hepsPos,hepsLt,G,hcoherent,hraw,hWopen,hWsource,hcompact,hregistry,hrawW,hnonW⟩ :=
      hforall t0 ht0 hslice0
  have htjpos : 0 < t j := (hseq j).1.1
  rcases (hseq j).2.1 with ⟨hsRight,hsLeft⟩
  have hdonorSeq := (hseq j).2.2.2.1
  let gammaJQ : ℝ := gamma*((q-t j)/Dgamma)^(1/(p.val+1))
  have hgammaStarLe : gammaStar ≤ gammaJQ := by
    simpa [gammaJQ] using hgstarJ
  have hballVol : volume (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4)) = ENNReal.ofReal V := by
    calc
      volume (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4)) =
          volume (PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) (1/4)) :=
        dr72_physical_ball_volume_center_eq z.1 (1/4)
      _ = ENNReal.ofReal V := by
        dsimp [V]
        exact (ENNReal.ofReal_toReal (dr72_unit_ball_volume (n := n)).2.ne).symm
  have hVpos : 0 < V := by
    dsimp [V]
    exact ENNReal.toReal_pos (ne_of_gt (dr72_unit_ball_volume (n := n)).1)
      (dr72_unit_ball_volume (n := n)).2.ne
  have hgjpos : 0 < gammaJQ :=
    lt_of_lt_of_le hgs hgstarJ
  have hdonorBall : ENNReal.ofReal gammaJQ *
        volume (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4)) ≤
      volume {x | x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4) ∧ 1/2 < u (x,t j)} := by
    have hgammaMass : ENNReal.ofReal gamma *
        volume (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4)) = ENNReal.ofReal (gamma*V) := by
      rw [hballVol, ← ENNReal.ofReal_mul hgamma.le]
    have hcoeff :
        ENNReal.ofReal gammaJQ *
            volume (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4)) ≤
          ENNReal.ofReal gamma * volume (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4)) := by
      calc
        _ = ENNReal.ofReal (gammaJQ*V) := by
          rw [hballVol, ← ENNReal.ofReal_mul hgjpos.le]
        _ ≤ ENNReal.ofReal (gamma*V) := ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right hJgamma (le_of_lt hVpos))
        _ = ENNReal.ofReal gamma * volume (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4)) := by
          rw [hballVol, ← ENNReal.ofReal_mul hgamma.le]
    have hsubset : K1 ∩ {x | 1/2 < u (x,t j)} ∩
        PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4) ⊆
        {x | x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4) ∧ 1/2 < u (x,t j)} := by
      rintro x ⟨⟨_,hxlev⟩,hxball⟩
      exact ⟨hxball,hxlev⟩
    calc
      _ ≤ ENNReal.ofReal gamma * volume (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4)) := hcoeff
      _ = ENNReal.ofReal (gamma*V) := hgammaMass
      _ ≤ volume (K1 ∩ {x | 1/2 < u (x,t j)} ∩ PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4)) := hdonorSeq
      _ ≤ volume {x | x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4) ∧ 1/2 < u (x,t j)} :=
        measure_mono hsubset
  have hballK16 : PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (3/8) ⊆ K16 := by
    intro x hx i
    have hcoord : |x i-z.1 i| ≤ PParabolic.spatialLength (x-z.1) := by
      rw [PParabolic.Analysis.spatialLength_eq_norm]
      have h := PiLp.norm_apply_le (PParabolic.HilbertVec.ofVec (x-z.1)) i
      simpa only [PParabolic.HilbertVec.ofVecL_apply, Pi.sub_apply, Real.norm_eq_abs] using h
    have hxcoord : |x i-z.1 i| < 3/8 := lt_of_le_of_lt hcoord hx
    calc
      |x i| = |(x i-z.1 i)+z.1 i| := by congr 1; ring
      _ ≤ |x i-z.1 i|+|z.1 i| := by
        have h := norm_add_le (x i-z.1 i) (z.1 i)
        simpa only [Real.norm_eq_abs] using h
      _ < 3/8+1 := add_lt_add hxcoord (z.2 i)
      _ < 16 := by norm_num
  have hterm : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
      (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (3/8)) u t0 (-1) :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.l2_lebesgue_slice_mono hballK16 hslice0.2
  have hballRad : 3*(1/4:ℝ)/2 = 3/8 := by norm_num
  have hsRight' : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
      (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (3*(1/4:ℝ)/2)) u (t j) 1 := by
    simpa only [hballRad] using hsRight
  have hterm' : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
      (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (3*(1/4:ℝ)/2)) u t0 (-1) := by
    simpa only [hballRad] using hterm
  have hcoverW :
      (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (2*(1/4)) ×ˢ
        Ioo (t j) (t j+(1/2)^(2-p.val)*
          (gamma*((q-t j)/Dgamma)^(1/(p.val+1)))^(p.val+1)*(1/4)^p.val/C)) ⊆
        PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/2+epsilon) ×ˢ Ioo (t j-epsilon) (q+epsilon) := by
    intro x hx
    have hxBall : x.1 ∈ closure (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/2)) := by
      have hradius : 2*(1/4:ℝ) = 1/2 := by norm_num
      have hx' : x.1 ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/2) := by
        simpa only [hradius] using hx.1
      exact subset_closure hx'
    have htq : x.2 ∈ Icc (t j) q := by
      constructor
      · exact hx.2.1.le
      · rw [← hclockEq]
        exact hx.2.2.le
    exact hregistry ⟨hxBall,htq⟩
  have ht0ltq : t0 < q := lt_of_le_of_lt (le_max_left _ _) hqlo
  have htjlt0 : t j < t0 := lt_of_lt_of_le hj (min_le_left _ _)
  have hclockEq' : t j+(1/2)^(2-p.val)*
      (gamma*((q-t j)/Dgamma)^(1/(p.val+1)))^(p.val+1)*(1/4)^p.val/C=q := by
    simpa [r,k] using hclockEq
  have htau : t0 ∈ Ioo (t j)
      (t j+(1/2)^(2-p.val)*
        (gamma*((q-t j)/Dgamma)^(1/(p.val+1)))^(p.val+1)*(1/4)^p.val/C) := by
    rw [hclockEq']
    exact ⟨htjlt0,ht0ltq⟩
  have hDR5estimate := hDR5persist (1/4) (1/2) gammaJQ (t j) z.1
    (by norm_num) (by norm_num) hgjpos (hJgamma.trans hgammaOne)
    (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/2+epsilon) ×ˢ Ioo (t j-epsilon) (q+epsilon))
    u G hWopen hcoverW hrawW hnonW hsRight' hdonorBall t0 htau hterm'
  have hlevelEq : gammaJQ*(1/2)/8 = gammaJQ/16 := by ring
  have hmeasureGammaJQ : ENNReal.ofReal (gammaJQ/8) *
      volume (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4)) ≤
      volume {x | x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4) ∧
        gammaJQ/16 < u (x,t0)} := by
    simpa only [hlevelEq] using hDR5estimate
  have hthresholdCompare : gammaStar/16 ≤ gammaJQ/16 :=
    div_le_div_of_nonneg_right hgammaStarLe (by norm_num)
  have hsubsetExport :
      {x | x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4) ∧
        gammaJQ/16 < u (x,t0)} ⊆
      {x | x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4) ∧
        gammaStar/16 < u (x,t0)} := by
    intro x hx
    exact ⟨hx.1,lt_of_le_of_lt hthresholdCompare hx.2⟩
  have hmeasureGammaStar :
      ENNReal.ofReal (gammaStar/8) *
        volume (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4)) ≤
      volume {x | x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4) ∧
        gammaStar/16 < u (x,t0)} := by
    have hcoeff : ENNReal.ofReal (gammaStar/8) *
          volume (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4)) ≤
        ENNReal.ofReal (gammaJQ/8) *
          volume (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4)) := by
      exact mul_le_mul_of_nonneg_right
        (ENNReal.ofReal_le_ofReal
          (div_le_div_of_nonneg_right hgammaStarLe (by norm_num)))
        bot_le
    exact hcoeff.trans (hmeasureGammaJQ.trans (measure_mono hsubsetExport))
  refine ⟨?_,hmeasureGammaStar⟩
  refine ⟨q,hqRat,hqlo,hqhi,j,hj,?_,?_,hdeltaLower,hdeltaUpper,
    ?_,?_,hgammaOne,?_,?_,?_,?_,?_⟩
  · exact lt_of_lt_of_le hj (min_le_left _ _)
  · exact lt_of_le_of_lt (le_max_left _ _) hqlo
  · exact hgstarJ
  · exact hJgamma
  · exact hclockEq
  · exact hsRight
  · exact hterm
  · exact hdonorBall
  · refine ⟨epsilon,hepsPos,hepsLt,G,hcoherent,hraw,hWopen,hWsource,hcompact,
      hregistry,hrawW,?_ ,hmeasureGammaJQ,hsubsetExport⟩
    exact hnonW

private abbrev DR72Step3PathAt {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ)
    (z : {z : PParabolic.Space n // ∀ i, |z i| < 1}) (t : ℕ → ℝ) (t0 : ℝ)
    (C gamma Dgamma c gammaStar : ℝ) : Prop :=
  ∃ q : ℝ, (∃ qRat : ℚ, (qRat : ℝ) = q) ∧
    max t0 (3*c/4) < q ∧ q < c ∧ ∃ j : ℕ,
      t j < min t0 (c/2) ∧ t j < t0 ∧ t0 < q ∧
      c/4 < q-t j ∧ q-t j < c ∧
      let gammaJQ : ℝ := gamma*((q-t j)/Dgamma)^(1/(p.val+1))
      gammaStar ≤ gammaJQ ∧ gammaJQ ≤ gamma ∧ gamma ≤ 1 ∧
      t j+(1/2)^(2-p.val)*gammaJQ^(p.val+1)*(1/4)^p.val/C=q ∧
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
        (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (3/8)) u (t j) 1 ∧
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
        (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (3/8)) u t0 (-1) ∧
      ENNReal.ofReal gammaJQ * volume (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4)) ≤
        volume {x | x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4) ∧ 1/2 < u (x,t j)} ∧
      ∃ epsilon : ℝ, 0 < epsilon ∧
        epsilon < min (1/4) (min ((t j)/2) ((c-q)/2)) ∧
        let W : Set (PParabolic.Space n × ℝ) :=
          PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/2+epsilon) ×ˢ Ioo (t j-epsilon) (q+epsilon)
        ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u G ∧
          PParabolic.IsWeakSupersolutionWith p U u G ∧
          IsOpen W ∧ W ⊆
            {x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioo (0:ℝ) c ∧
          IsCompact (closure (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/2)) ×ˢ Icc (t j) q) ∧
          closure (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/2)) ×ˢ Icc (t j) q ⊆ W ∧
          PParabolic.IsWeakSupersolutionWith p W u G ∧
          (∀ᵐ x ∂volume.restrict W, 0 ≤ u x) ∧
          ENNReal.ofReal (gammaJQ/8)*volume (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4)) ≤
            volume {x | x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4) ∧ gammaJQ/16 < u (x,t0)} ∧
          {x | x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4) ∧ gammaJQ/16 < u (x,t0)} ⊆
            {x | x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4) ∧ gammaStar/16 < u (x,t0)}

private theorem dr72_selected_ball_subset_K4 {n : ℕ}
    (z : {z : PParabolic.Space n // ∀ i, |z i| < 1}) :
    PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4) ⊆ {x : PParabolic.Space n | ∀ i, |x i| < 4} := by
  intro x hx i
  have hcoord : |x i-z.1 i| ≤ PParabolic.spatialLength (x-z.1) := by
    rw [PParabolic.Analysis.spatialLength_eq_norm]
    have h := PiLp.norm_apply_le (PParabolic.HilbertVec.ofVec (x-z.1)) i
    simpa only [PParabolic.HilbertVec.ofVecL_apply, Pi.sub_apply, Real.norm_eq_abs] using h
  have hxcoord : |x i-z.1 i| < 1/4 := lt_of_le_of_lt hcoord hx
  calc
    |x i| = |(x i-z.1 i)+z.1 i| := by congr 1; ring
    _ ≤ |x i-z.1 i|+|z.1 i| := by
      have h := norm_add_le (x i-z.1 i) (z.1 i)
      simpa only [Real.norm_eq_abs] using h
    _ < 1/4+1 := add_lt_add hxcoord (z.2 i)
    _ < 4 := by norm_num

/- Transfer the same selected ball estimate to the source cube and the common
full-measure family of actual terminal slices. -/
private theorem dr72_source_step3_claim2_cube_fraction {n : ℕ}
    (hn : 1 ≤ n) :
    ∃ S : Finset {z : PParabolic.Space n // ∀ i, |z i| < 1},
      S.Nonempty ∧
      (∀ x : PParabolic.Space n, (∀ i, |x i| < 1) →
        ∃ z ∈ S, x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4)) ∧
      ∀ (p : PParabolic.Exponent), 2 ≤ p.val →
      ∃ A C : ℝ, 0 < A ∧ 0 < C ∧ 4*A*(5*(n:ℝ))^p.val ≤ C ∧
        DR72DR5PersistenceAt n p C ∧
        ∀ alpha : ℝ, 0 < alpha → alpha < 1 →
          let m : ℝ := S.card
          let V : ℝ := (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) (1/4))).toReal
          let K1 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 1}
          let gamma : ℝ := min (1/2) (alpha*(volume K1).toReal/(4*m*V))
          0 < gamma ∧ gamma ≤ 1 ∧
          let r : ℝ := 1/4
          let k : ℝ := 1/2
          let Dgamma : ℝ := k^(2-p.val)*gamma^(p.val+1)*r^p.val/C
          let c : ℝ := min (1/2) (Dgamma/2)
          let gammaStar : ℝ := gamma*(c/(4*Dgamma))^(1/(p.val+1))
          0 < Dgamma ∧ 0 < c ∧ c ≤ 1/2 ∧ c ≤ Dgamma/2 ∧
          0 < gammaStar ∧ gammaStar ≤ gamma ∧ gamma ≤ 1 ∧ gammaStar ≤ 1 ∧
          let K4 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 4}
          let V4 : ℝ := (volume K4).toReal
          let beta : ℝ := min (1/2) (gammaStar*V/(8*V4))
          0 < gammaStar/16 ∧ 0 < beta ∧ beta ≤ 1/2 ∧
          (∀ (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ),
            PParabolic.IsWeakSupersolution p U u →
            IsOpen U →
            closure (PParabolic.spaceTimeCylinder
              {x : PParabolic.Space n | ∀ i, |x i| < 16} 0 c) ⊆ U →
            (∀ᵐ z ∂volume.restrict
              ({x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioo (0:ℝ) c), 0 ≤ u z) →
            (u0 : PParabolic.Space n → ℝ) → Integrable u0 (volume.restrict K1) →
            (∀ ε > 0, ∃ δ > 0, ∀ h : ℝ, 0 < h → h < δ →
              (∫ t in Ioo (0:ℝ) h, ∫ x in K1, |u (x,t)-u0 x|) < ε*h) →
            ENNReal.ofReal alpha * volume K1 ≤
              (volume.restrict K1) {x | 1 ≤ u0 x} →
            ∃ z ∈ S, ∃ t : ℕ → ℝ,
              StrictAnti t ∧ Tendsto t atTop (𝓝 (0:ℝ)) ∧
              (∀ j, t j ∈ Ioo (0:ℝ) c ∧
                (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
                    (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (3/8)) u (t j) 1 ∧
                  PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
                    (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (3/8)) u (t j) (-1)) ∧
                ENNReal.ofReal (alpha/(2*m))*volume K1 ≤
                  volume (K1 ∩ {x | 1/2 < u (x,t j)} ∩ PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4)) ∧
                ENNReal.ofReal (gamma*V) ≤
                  volume (K1 ∩ {x | 1/2 < u (x,t j)} ∩ PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4)) ∧
                gamma*V ≤ alpha/(2*m)*(volume K1).toReal) ∧
              (∀ x : PParabolic.Space n, x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4) → x ∈ K4) ∧
              (∀ t0 : ℝ, t0 ∈ Ioo (0:ℝ) c →
                (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
                    {x : PParabolic.Space n | ∀ i, |x i| < 16} u t0 1 ∧
                  PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
                    {x : PParabolic.Space n | ∀ i, |x i| < 16} u t0 (-1)) →
                DR72Step3PathAt p U u z t t0 C gamma Dgamma c gammaStar ∧
                ({x | x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4) ∧
                    gammaStar/16 < u (x,t0)} ⊆
                  {x | x ∈ K4 ∧ gammaStar/16 < u (x,t0)}) ∧
                ENNReal.ofReal (gammaStar/8) *
                    volume (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4)) ≤
                  volume {x | x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4) ∧
                    gammaStar/16 < u (x,t0)}) ∧
              (∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) c),
              ENNReal.ofReal beta * volume K4 ≤
                volume {x | x ∈ K4 ∧ gammaStar/16 < u (x,t)}) ∧
              (let BadTimes : Set ℝ := {t0 | ¬ (
                PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
                  {x : PParabolic.Space n | ∀ i, |x i| < 16} u t0 1 ∧
                PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
                  {x : PParabolic.Space n | ∀ i, |x i| < 16} u t0 (-1))};
              (volume.restrict (Ioo (0:ℝ) c)) BadTimes = 0 ∧
              ∀ t0 : ℝ, t0 ∈ Ioo (0:ℝ) c → t0 ∉ BadTimes →
                ENNReal.ofReal beta * volume K4 ≤
                  volume {x | x ∈ K4 ∧ gammaStar/16 < u (x,t0)})) := by
  obtain ⟨S,hS,hcoverS,hforp⟩ :=
    dr72_source_step3_claim1_ball_fraction hn
  refine ⟨S,hS,hcoverS,?_⟩
  intro p hp2
  obtain ⟨A,C,hA,hC,hCb,hDR5,hclaimForAlpha⟩ := hforp p hp2
  refine ⟨A,C,hA,hC,hCb,hDR5,?_⟩
  intro alpha halpha halpha1
  have hclaim := hclaimForAlpha alpha halpha halpha1
  rcases hclaim with ⟨hgamma,hgamma1,hD,hc,hchalf,hcD,hgs,hgsg,hgamma',hgs1,hsource⟩
  let m : ℝ := S.card
  let V : ℝ := (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) (1/4))).toReal
  let K1 : Set (PParabolic.Space n) := {x : PParabolic.Space n | ∀ i, |x i| < 1}
  let K16 : Set (PParabolic.Space n) := {x : PParabolic.Space n | ∀ i, |x i| < 16}
  let gamma : ℝ := min (1/2) (alpha*(volume K1).toReal/(4*m*V))
  let r : ℝ := 1/4
  let k : ℝ := 1/2
  let Dgamma : ℝ := k^(2-p.val)*gamma^(p.val+1)*r^p.val/C
  let c : ℝ := min (1/2) (Dgamma/2)
  let gammaStar : ℝ := gamma*(c/(4*Dgamma))^(1/(p.val+1))
  let K4 : Set (PParabolic.Space n) := {x : PParabolic.Space n | ∀ i, |x i| < 4}
  let V4 : ℝ := (volume K4).toReal
  let beta : ℝ := min (1/2) (gammaStar*V/(8*V4))
  have hK4Grid : K4 = PParabolic.Analysis.Internal.FiniteGrid.gridCell (fun _ : Fin n => (-4 : ℝ)) 8 := by
    ext x
    simp only [PParabolic.Analysis.Internal.FiniteGrid.mem_gridCell]
    constructor
    · intro hx i
      rcases abs_lt.mp (hx i) with ⟨hlo,hhi⟩
      exact ⟨by linarith, by linarith⟩
    · intro hx i
      rcases hx i with ⟨hlo,hhi⟩
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hK4vol : volume K4 = ENNReal.ofReal ((8:ℝ)^n) := by
    rw [hK4Grid, PParabolic.Analysis.Internal.FiniteGrid.volume_gridCell (fun _ : Fin n => (-4:ℝ)) (by norm_num)]
  have hK4finite : volume K4 < ⊤ := by rw [hK4vol]; exact ENNReal.ofReal_lt_top
  have hK4pos : 0 < volume K4 := by
    rw [hK4vol]
    exact ENNReal.ofReal_pos.mpr (pow_pos (by norm_num) n)
  have hV4pos : 0 < V4 := by
    dsimp [V4]
    exact ENNReal.toReal_pos (ne_of_gt hK4pos) hK4finite.ne
  have hVpos : 0 < V := by
    dsimp [V]
    exact ENNReal.toReal_pos (ne_of_gt (dr72_unit_ball_volume (n := n)).1)
      (dr72_unit_ball_volume (n := n)).2.ne
  have hbetaPos : 0 < beta := by
    dsimp [beta]
    apply lt_min (by norm_num)
    exact div_pos (mul_pos hgs hVpos) (by positivity)
  have hbetaHalf : beta ≤ 1/2 := by
    dsimp [beta]
    exact min_le_left _ _
  have hgsPos : 0 < gammaStar/16 := by positivity
  refine ⟨hgamma,hgamma1,hD,hc,hchalf,hcD,hgs,hgsg,hgamma',hgs1,hgsPos,hbetaPos,hbetaHalf,?_⟩
  intro U u hu hU hcoverU hnon u0 hu0 htrace hdonor
  have hseqAndBall := hsource U u hu hU hcoverU hnon u0 hu0 htrace hdonor
  rcases hseqAndBall with ⟨z,hz,t,hanti,htlim,hseq,hballForGood⟩
  have hballK4 : PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4) ⊆ K4 :=
    dr72_selected_ball_subset_K4 z
  have hsetSub : ∀ t0 : ℝ,
      {x | x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4) ∧ gammaStar/16 < u (x,t0)} ⊆
        {x | x ∈ K4 ∧ gammaStar/16 < u (x,t0)} := by
    intro t0 x hx
    exact ⟨hballK4 hx.1,hx.2⟩
  have hcommon := dr72_source_common_slice_family_and_early_donors
    p hp2 U u hu hU c hc hcoverU u0 hu0 htrace alpha halpha halpha1 hdonor
  have hgood := hcommon.1
  have htime : ∀ᵐ t0 ∂volume.restrict (Ioo (0:ℝ) c), t0 ∈ Ioo (0:ℝ) c :=
    ae_restrict_mem measurableSet_Ioo
  have hfinalBound (t0 : ℝ) (ht0 : t0 ∈ Ioo (0:ℝ) c)
      (hslice0 : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice K16 u t0 1 ∧
        PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice K16 u t0 (-1)) :
      ENNReal.ofReal beta * volume K4 ≤
        volume {x | x ∈ K4 ∧ gammaStar/16 < u (x,t0)} := by
    have hball := (hballForGood t0 ht0 hslice0).2
    have hcoeffReal : beta*V4 ≤ gammaStar*V/8 := by
      have hratio : beta ≤ gammaStar*V/(8*V4) := by
        dsimp [beta]
        exact min_le_right _ _
      calc
        beta*V4 ≤ (gammaStar*V/(8*V4))*V4 :=
          mul_le_mul_of_nonneg_right hratio hV4pos.le
        _ = gammaStar*V/8 := by field_simp [ne_of_gt hV4pos]
    have hballVol0 : volume (PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) (1/4)) =
        ENNReal.ofReal V := by
      dsimp [V]
      exact (ENNReal.ofReal_toReal (dr72_unit_ball_volume (n := n)).2.ne).symm
    have hballVol : volume (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4)) = ENNReal.ofReal V := by
      rw [dr72_physical_ball_volume_center_eq, hballVol0]
    have hcoeff : ENNReal.ofReal beta * volume K4 ≤
        ENNReal.ofReal (gammaStar/8) * volume (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4)) := by
      calc
        ENNReal.ofReal beta * volume K4 = ENNReal.ofReal (beta*V4) := by
          rw [show volume K4 = ENNReal.ofReal V4 from (ENNReal.ofReal_toReal hK4finite.ne).symm,
            ← ENNReal.ofReal_mul hbetaPos.le]
        _ ≤ ENNReal.ofReal (gammaStar*V/8) := ENNReal.ofReal_le_ofReal hcoeffReal
        _ = ENNReal.ofReal (gammaStar/8) * volume (PParabolic.FunctionSpaces.quantitativePhysicalBall z.1 (1/4)) := by
          rw [hballVol]
          calc
            ENNReal.ofReal (gammaStar*V/8) =
                ENNReal.ofReal (gammaStar/8*V) := by congr 1; ring
            _ = ENNReal.ofReal (gammaStar/8) * ENNReal.ofReal V :=
              ENNReal.ofReal_mul (div_nonneg hgs.le (by norm_num))
    exact hcoeff.trans (hball.trans (measure_mono (hsetSub t0)))
  refine ⟨z,hz,t,hanti,htlim,hseq,hballK4,?_,?_ ,?_⟩
  · intro t0 ht0 hslice0
    have hbound := hballForGood t0 ht0 hslice0
    exact ⟨hbound.1,hsetSub t0,hbound.2⟩
  · filter_upwards [hgood,htime] with t0 hslice0 ht0
    exact hfinalBound t0 ht0 hslice0
  · let BadTimes : Set ℝ := {t0 | ¬ (
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice K16 u t0 1 ∧
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice K16 u t0 (-1))}
    refine ⟨?_,?_⟩
    · simpa [BadTimes,K16,c,Dgamma,gamma,K1,m,V,r,k] using (ae_iff.mp hgood)
    · intro t0 ht0 hnotBad
      have hslice0 : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice K16 u t0 1 ∧
          PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice K16 u t0 (-1) := by
        by_contra hbad
        apply hnotBad
        simpa [BadTimes] using hbad
      exact hfinalBound t0 ht0 hslice0

end Wiener.Resolutivity.Regularity

namespace Wiener.Resolutivity.Regularity

set_option linter.dupNamespace false in
/-- Pullback of a translated coordinate cube under a positive affine dilation. -/
theorem _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.dr72_affine_preimage_scaled_cube {n : ℕ} (y : PParabolic.Space n) (rho : ℝ)
    (hrho : 0 < rho) (R : ℝ) :
    PParabolic.Equation.LocalEnergy.Scaling.affineSpace y rho ⁻¹'
      {z : PParabolic.Space n | ∀ i, |z i-y i| < R*rho} =
      {x : PParabolic.Space n | ∀ i, |x i| < R} := by
  ext x
  simp only [mem_preimage, mem_ofPred_eq,
    PParabolic.Equation.LocalEnergy.Scaling.affineSpace, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  constructor
  · intro hx i
    have hcoord : y i + rho*x i-y i = rho*x i := by ring
    have hx_i := hx i
    rw [hcoord, abs_mul, abs_of_pos hrho] at hx_i
    have hmul : |x i| * rho < R * rho := by
      calc
        |x i| * rho = rho * |x i| := by ring
        _ < R * rho := hx_i
    exact (mul_lt_mul_iff_left₀ hrho).mp hmul
  · intro hx i
    have hmul : |x i| * rho < R * rho :=
      (mul_lt_mul_iff_left₀ hrho).mpr (hx i)
    have hcoord : y i + rho*x i-y i = rho*x i := by ring
    rw [hcoord, abs_mul, abs_of_pos hrho]
    calc
      rho * |x i| = |x i| * rho := by ring
      _ < R * rho := hmul

set_option linter.dupNamespace false in
/-- The persistence estimate with the `L1` Lebesgue-time trace as its literal
integral criterion and the coordinate cubes in physical variables. -/
theorem _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.dr72_source_parent {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (hp2 : 2 ≤ p.val) (alpha : ℝ) (halpha : 0 < alpha)
    (halpha1 : alpha < 1) :
    ∃ c L beta : ℝ, 0 < c ∧ c < 1 ∧ 0 < L ∧ 0 < beta ∧ beta ≤ 1/2 ∧
      ∀ (M rho : ℝ) (y : PParabolic.Space n) (s : ℝ)
        (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ),
        0 < M → 0 < rho →
        PParabolic.IsWeakSupersolution p U u →
        IsOpen U →
        closure (PParabolic.spaceTimeCylinder
          {x : PParabolic.Space n | ∀ i, |x i-y i| < 16*rho} s
          (s+M^(2-p.val)*rho^p.val*c)) ⊆ U →
        (∀ᵐ z ∂volume.restrict
          ({x : PParabolic.Space n | ∀ i, |x i-y i| < 16*rho} ×ˢ
            Ioo s (s+M^(2-p.val)*rho^p.val*c)), 0 ≤ u z) →
        Integrable (fun x : PParabolic.Space n => u (x,s))
          (volume.restrict {x | ∀ i, |x i-y i| < rho}) →
        (∀ epsilon > 0, ∃ delta > 0, ∀ h : ℝ, 0 < h → h < delta →
          (∫ t in Ioo s (s+h), ∫ x in {x : PParabolic.Space n | ∀ i, |x i-y i| < rho},
            |u (x,t)-u (x,s)|) < epsilon*h) →
        ENNReal.ofReal alpha * volume {x : PParabolic.Space n | ∀ i, |x i-y i| < rho} ≤
          (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < rho})
          {x | M ≤ u (x,s)} →
        ∀ᵐ t ∂volume.restrict
          (Ioo s (s+M^(2-p.val)*rho^p.val*c)),
          ENNReal.ofReal beta *
            volume {x : PParabolic.Space n | ∀ i, |x i-y i| < 4*rho} ≤
          volume {x | x ∈ {x : PParabolic.Space n | ∀ i, |x i-y i| < 4*rho} ∧
            L*M < u (x,t)} := by
  obtain ⟨S,hS,hcoverS,hforp⟩ :=
    Wiener.Resolutivity.Regularity.dr72_source_step3_claim2_cube_fraction hn
  obtain ⟨A,C,hA,hC,hAC,_hDR5,hparams⟩ := hforp p hp2
  let m : ℝ := S.card
  let V : ℝ := (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) (1/4))).toReal
  let K1n : Set (PParabolic.Space n) := {x : PParabolic.Space n | ∀ i, |x i| < 1}
  let gamma : ℝ := min (1/2) (alpha*(volume K1n).toReal/(4*m*V))
  let r : ℝ := 1/4
  let k : ℝ := 1/2
  let Dgamma : ℝ := k^(2-p.val)*gamma^(p.val+1)*r^p.val/C
  let c : ℝ := min (1/2) (Dgamma/2)
  let gammaStar : ℝ := gamma*(c/(4*Dgamma))^(1/(p.val+1))
  let K4n : Set (PParabolic.Space n) := {x : PParabolic.Space n | ∀ i, |x i| < 4}
  let V4 : ℝ := (volume K4n).toReal
  let beta : ℝ := min (1/2) (gammaStar*V/(8*V4))
  have hchoice := hparams alpha halpha halpha1
  rcases hchoice with
    ⟨hgamma,hgamma1,hD,hc,hchalf,hcD,hgs,hgsg,hgamma',hgs1,
      hL,hbeta,hbetah,hsource⟩
  refine ⟨c,gammaStar/16,beta,hc,?_,hL,hbeta,hbetah,?_⟩
  · linarith [hchalf]
  intro M rho y s U u hM hrho hu hU hcover hnon hu0 htrace hdonor
  let tau : ℝ := M^(2-p.val)*rho^p.val
  let F : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ :=
    PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y s rho tau
  let Kn16 : Set (PParabolic.Space n) := {x : PParabolic.Space n | ∀ i, |x i| < 16}
  let Kn4 : Set (PParabolic.Space n) := {x : PParabolic.Space n | ∀ i, |x i| < 4}
  let Kphys1 : Set (PParabolic.Space n) := {x : PParabolic.Space n | ∀ i, |x i-y i| < rho}
  let Kphys16 : Set (PParabolic.Space n) := {x : PParabolic.Space n | ∀ i, |x i-y i| < 16*rho}
  let Kphys4 : Set (PParabolic.Space n) := {x : PParabolic.Space n | ∀ i, |x i-y i| < 4*rho}
  let Iphys : Set ℝ := Ioo s (s+tau*c)
  let v : PParabolic.Space n × ℝ → ℝ :=
    PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s rho tau M u
  let u0n : PParabolic.Space n → ℝ := fun x =>
    M⁻¹*u ((PParabolic.Equation.LocalEnergy.Scaling.affineSpace y rho) x,s)
  have htau : 0 < tau := by
    dsimp [tau]
    exact mul_pos (Real.rpow_pos_of_pos hM _) (Real.rpow_pos_of_pos hrho _)
  have hpre16 := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr72_affine_preimage_scaled_cube y rho hrho 16
  have hpre4 := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr72_affine_preimage_scaled_cube y rho hrho 4
  have hpre1 := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr72_affine_preimage_scaled_cube y rho hrho 1
  have himage16 :
      PParabolic.Equation.LocalEnergy.Scaling.affineSpace y rho '' Kn16 = Kphys16 := by
    simpa only [PParabolic.Equation.LocalEnergy.Scaling.coe_affineSpaceHomeomorph,
      Kphys16,Kn16,hpre16] using
      (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph y hrho).image_preimage Kphys16
  have himage4 :
      PParabolic.Equation.LocalEnergy.Scaling.affineSpace y rho '' Kn4 = Kphys4 := by
    simpa only [PParabolic.Equation.LocalEnergy.Scaling.coe_affineSpaceHomeomorph,
      Kphys4,Kn4,hpre4] using
      (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph y hrho).image_preimage Kphys4
  have hpre1' :
      PParabolic.Equation.LocalEnergy.Scaling.affineSpace y rho ⁻¹' Kphys1 = K1n := by
    simpa only [Kphys1,K1n,one_mul] using hpre1
  have himage1 :
      PParabolic.Equation.LocalEnergy.Scaling.affineSpace y rho '' K1n = Kphys1 := by
    have h := (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph y hrho).image_preimage
      Kphys1
    simpa only [PParabolic.Equation.LocalEnergy.Scaling.coe_affineSpaceHomeomorph,hpre1'] using h
  have htimePre :
      PParabolic.Equation.LocalEnergy.Scaling.affineTime s tau ⁻¹' Iphys = Ioo (0:ℝ) c := by
    dsimp [Iphys]
    calc
      PParabolic.Equation.LocalEnergy.Scaling.affineTime s tau ⁻¹' Ioo s (s+tau*c) =
          PParabolic.Equation.LocalEnergy.Scaling.affineTime s tau ⁻¹' Ioo (s+tau*0) (s+tau*c) := by
        simp
      _ = Ioo 0 c := PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTime_preimage_Ioo s htau 0 c
  have htrans := PParabolic.Regularity.Internal.LocalEnergy.Weak.intrinsic_affine_carrier_trace
    p U u hu y s M rho hM hrho
  rcases htrans with
    ⟨hweak,hprofile,hslice,hae,herr,haverage,hinterval,hright,htwo,
      hdonorScale,hcube,hcubeVol,hdonorExact,hspaceTimeVol,hnull,haeCylinder⟩
  have hu0n : Integrable u0n (volume.restrict K1n) := by
    have h := hprofile (fun x => u (x,s)) hu0
    change Integrable (fun x => M⁻¹*u
      (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y rho x,s))
      (volume.restrict K1n) at h
    simpa only [u0n,PParabolic.Equation.LocalEnergy.Scaling.affineSpace] using h
  have htraceN : ∀ epsilon > 0, ∃ delta > 0, ∀ h : ℝ, 0 < h → h < delta →
      (∫ t in Ioo (0:ℝ) h, ∫ x in K1n,
        |v (x,t)-u0n x|) < epsilon*h := by
    exact hright (fun x => u (x,s)) htrace
  have hlevelNull : NullMeasurableSet
      {x : PParabolic.Space n | M ≤ u (x,s)} (volume.restrict Kphys1) :=
    nullMeasurableSet_le
      (measurable_const.aemeasurable)
      (hu0.aestronglyMeasurable.aemeasurable)
  have hdonorPlain : ENNReal.ofReal alpha * volume Kphys1 ≤
      volume {x | x ∈ Kphys1 ∧ M ≤ u (x,s)} := by
    have hdonor' := hdonor
    rw [MeasureTheory.Measure.restrict_apply₀ hlevelNull] at hdonor'
    have hset : {x : PParabolic.Space n | x ∈ Kphys1 ∧ M ≤ u (x,s)} =
        {x | M ≤ u (x,s)} ∩ Kphys1 := by
      ext x
      simp only [Set.mem_ofPred_eq,Set.mem_inter_iff]
      exact and_comm
    rw [← hset] at hdonor'
    exact hdonor'
  have hdonorNPlain := hdonorScale (fun x => u (x,s)) alpha hdonorPlain
  have hlevelNullN : NullMeasurableSet
      {x : PParabolic.Space n | 1 ≤ u0n x} (volume.restrict K1n) :=
    nullMeasurableSet_le
      (measurable_const.aemeasurable)
      (hu0n.aestronglyMeasurable.aemeasurable)
  have hdonorN : ENNReal.ofReal alpha * volume K1n ≤
      (volume.restrict K1n) {x | 1 ≤ u0n x} := by
    rw [MeasureTheory.Measure.restrict_apply₀ hlevelNullN]
    have hsetN : {x : PParabolic.Space n | x ∈ K1n ∧ 1 ≤ u0n x} =
        {x | 1 ≤ u0n x} ∩ K1n := by
      ext x
      simp only [Set.mem_ofPred_eq,Set.mem_inter_iff]
      exact and_comm
    rw [← hsetN]
    exact hdonorNPlain
  have hsourceNon : ∀ᵐ z ∂volume.restrict (Kphys16 ×ˢ Iphys),
      0 ≤ M⁻¹*u z := by
    filter_upwards [hnon] with z hz
    exact mul_nonneg (inv_pos.mpr hM).le hz
  have hnonN0 := (haeCylinder Kphys16 Iphys
    (fun z : PParabolic.Space n × ℝ => 0 ≤ M⁻¹*u z)).2 hsourceNon
  have hnonN : ∀ᵐ z ∂volume.restrict (Kn16 ×ˢ Ioo (0:ℝ) c),
      0 ≤ v z := by
    simpa only [Kphys16,Kn16,Iphys,tau,hpre16,htimePre,v,
      PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue,
      PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime,
      PParabolic.Equation.LocalEnergy.Scaling.affineSpace,PParabolic.Equation.LocalEnergy.Scaling.affineTime] using
      hnonN0
  have hU' : IsOpen (F ⁻¹' U) := by
    exact hU.preimage
      (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph y s hrho htau).continuous
  have hCylImage : F '' PParabolic.spaceTimeCylinder Kn16 0 c =
      PParabolic.spaceTimeCylinder Kphys16 s (s+tau*c) := by
    rw [PParabolic.Regularity.Internal.LocalEnergy.Weak.affine_cylinder_image
      y s rho tau hrho htau Kn16 0 c]
    simp only [himage16,mul_zero,add_zero]
  have hcoverN : closure (PParabolic.spaceTimeCylinder Kn16 0 c) ⊆
      F ⁻¹' U := by
    intro z hz
    let e := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph y s hrho htau
    have hF : F z ∈ closure (F '' PParabolic.spaceTimeCylinder Kn16 0 c) := by
      change e z ∈ closure (e '' PParabolic.spaceTimeCylinder Kn16 0 c)
      rw [← e.image_closure]
      exact ⟨z,hz,rfl⟩
    have hF' : F z ∈ closure
        (PParabolic.spaceTimeCylinder Kphys16 s (s+tau*c)) := by
      simpa only [hCylImage] using hF
    exact hcover hF'
  have hfinalNpack := hsource (F ⁻¹' U) v hweak hU' hcoverN hnonN
    u0n hu0n htraceN hdonorN
  rcases hfinalNpack with ⟨z,hz,t,hanti,htlim,hseq,hballK4,hpath,hfinalN,_hbadTimes⟩
  let normLevel : ℝ → Set (PParabolic.Space n) := fun t =>
    {x | x ∈ Kn4 ∧ gammaStar/16 < v (x,t)}
  let physLevel : ℝ → Set (PParabolic.Space n) := fun t =>
    {x | x ∈ Kphys4 ∧ gammaStar/16*M < u (x,s+tau*t)}
  have hpreLevel (t : ℝ) :
      PParabolic.Equation.LocalEnergy.Scaling.affineSpace y rho ⁻¹' physLevel t = normLevel t := by
    ext x
    constructor
    · intro hx
      refine ⟨?_,?_⟩
      · have hx' : x ∈ PParabolic.Equation.LocalEnergy.Scaling.affineSpace y rho ⁻¹' Kphys4 := by
          simpa only [Set.mem_preimage,physLevel] using hx.1
        rw [hpre4] at hx'
        exact hx'
      · have hx' := hx.2
        have hscale : gammaStar/16 < v (x,t) ↔
            gammaStar/16*M < u
              (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y rho x,
                PParabolic.Equation.LocalEnergy.Scaling.affineTime s tau t) := by
          dsimp [v,PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue,
            PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime,
            PParabolic.Equation.LocalEnergy.Scaling.affineTime]
          constructor
          · intro h
            calc
              gammaStar/16*M <
                  (M⁻¹*u (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y rho x,
                    s+tau*t))*M := mul_lt_mul_of_pos_right h hM
              _ = u (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y rho x,
                    s+tau*t) := by field_simp
          · intro h
            calc
              gammaStar/16 = (gammaStar/16*M)*M⁻¹ := by field_simp
              _ < u (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y rho x,
                    s+tau*t)*M⁻¹ :=
                mul_lt_mul_of_pos_right h (inv_pos.mpr hM)
              _ = M⁻¹*u (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y rho x,
                    s+tau*t) := by ring
        exact hscale.mpr hx'
    · intro hx
      refine ⟨?_,?_⟩
      · have hx' : x ∈ PParabolic.Equation.LocalEnergy.Scaling.affineSpace y rho ⁻¹' Kphys4 := by
          rw [hpre4]
          exact hx.1
        simpa only [Set.mem_preimage,physLevel] using hx'
      · have hx' := hx.2
        have hscale : gammaStar/16 < v (x,t) ↔
            gammaStar/16*M < u
              (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y rho x,
                PParabolic.Equation.LocalEnergy.Scaling.affineTime s tau t) := by
          dsimp [v,PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue,
            PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime,
            PParabolic.Equation.LocalEnergy.Scaling.affineTime]
          constructor
          · intro h
            calc
              gammaStar/16*M <
                  (M⁻¹*u (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y rho x,
                    s+tau*t))*M := mul_lt_mul_of_pos_right h hM
              _ = u (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y rho x,
                    s+tau*t) := by field_simp
          · intro h
            calc
              gammaStar/16 = (gammaStar/16*M)*M⁻¹ := by field_simp
              _ < u (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y rho x,
                    s+tau*t)*M⁻¹ :=
                mul_lt_mul_of_pos_right h (inv_pos.mpr hM)
              _ = M⁻¹*u (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y rho x,
                    s+tau*t) := by ring
        exact hscale.mp hx'
  have hlevelImage (t : ℝ) :
      PParabolic.Equation.LocalEnergy.Scaling.affineSpace y rho '' normLevel t = physLevel t := by
    have h := (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph y hrho).image_preimage
      (physLevel t)
    change PParabolic.Equation.LocalEnergy.Scaling.affineSpace y rho ''
      (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y rho ⁻¹' physLevel t) = physLevel t at h
    rw [hpreLevel t] at h
    exact h
  have hvolK4 : volume Kphys4 = ENNReal.ofReal (rho^n)*volume Kn4 := by
    have h := PParabolic.Regularity.Internal.LocalEnergy.Weak.affineSpace_volume_image y rho hrho Kn4
    rw [himage4] at h
    exact h
  let Target : ℝ → Prop := fun T =>
    ENNReal.ofReal beta * volume Kphys4 ≤
      volume {x | x ∈ Kphys4 ∧ gammaStar/16*M < u (x,T)}
  have hfinalPull : ∀ᵐ t ∂volume.restrict
      (PParabolic.Equation.LocalEnergy.Scaling.affineTime s tau ⁻¹' Iphys),
      Target (PParabolic.Equation.LocalEnergy.Scaling.affineTime s tau t) := by
    rw [← htimePre] at hfinalN
    filter_upwards [hfinalN] with t ht
    have hnorm : ENNReal.ofReal beta*volume Kn4 ≤ volume (normLevel t) := by
      change ENNReal.ofReal beta*volume Kn4 ≤ volume (normLevel t) at ht
      exact ht
    have hvolLevel : volume (physLevel t) =
        ENNReal.ofReal (rho^n)*volume (normLevel t) := by
      rw [← hlevelImage t]
      exact PParabolic.Regularity.Internal.LocalEnergy.Weak.affineSpace_volume_image y rho hrho
        (normLevel t)
    have htarget : ENNReal.ofReal beta*volume Kphys4 ≤ volume (physLevel t) := by
      rw [hvolK4,hvolLevel]
      calc
        ENNReal.ofReal beta*(ENNReal.ofReal (rho^n)*volume Kn4) =
            ENNReal.ofReal (rho^n)*(ENNReal.ofReal beta*volume Kn4) := by ac_rfl
        _ ≤ ENNReal.ofReal (rho^n)*volume (normLevel t) :=
          mul_le_mul_of_nonneg_left hnorm bot_le
    simpa only [Target,physLevel,PParabolic.Equation.LocalEnergy.Scaling.affineTime] using htarget
  have hfinal := (PParabolic.Equation.Internal.LocalEnergy.Scaling.ae_affineTime_iff
    s htau Iphys Target).mp hfinalPull
  exact hfinal


end Wiener.Resolutivity.Regularity
