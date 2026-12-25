/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.Obstacle.Penalty.Sufficiency.UniformBounds
public import PParabolic.Obstacle.Penalty.NecessityPositivePartContinuation

import PParabolic.Equation.Weak.Trace.HorizonEnergy
import PParabolic.Obstacle.Penalty.NecessityUniformSourceEnergy
import PParabolic.Equation.Weak.ContinuousSubsolutionMaximum
import PParabolic.Analysis.Measure.Exhaustion
import PParabolic.Obstacle.Penalty.ClippedLiteralEquivalence
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic

/-! Provider glue for finite-horizon energy and gradient bounds of the selected penalty family. -/

public section

open Set MeasureTheory Filter
open scoped ENNReal Topology

noncomputable section

namespace PParabolic.Internal.TierA.ExistsPenaltyFamilyBall

/-- Pass finite-horizon gradient bounds
to the full continuation cylinder by monotone convergence, retaining the
actual source mass and one bound independent of the penalty index. -/
private theorem energy_limit_of_slab_bounds {n : ℕ} (p : PParabolic.Exponent)
    (R b a B : ℝ) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ)
    (u : ℕ → PParabolic.Space n × ℝ → ℝ)
    (M : ℕ → ℝ)
    (hM_eq : ∀ j, M j = ∫ z,
      ((j + 1 : ℕ) : ℝ) * max (ψ z - u j z) 0
        ∂(volume.restrict (PParabolic.Analysis.Comparison.continuationCylinder R b)))
    (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hM : ∀ j, 0 ≤ M j ∧ M j ≤ B)
    (hG : ∀ j, AEStronglyMeasurable (G j)
      (volume.restrict (PParabolic.Analysis.Comparison.continuationCylinder R b)))
    (horizonBound : ∀ j (k : ℕ),
      ∫⁻ z in (PParabolic.Analysis.Comparison.continuationCylinder R b ∩
        {z : PParabolic.Space n × ℝ | z.2 < b + (k : ℝ) + 1}),
          ‖G j z‖ₑ ^ p.val
        ∂(volume.restrict (PParabolic.Analysis.Comparison.continuationCylinder R b)) ≤
          ENNReal.ofReal (a * M j)) :
    ∀ j,
      MemLp (G j) p.q
        (volume.restrict (PParabolic.Analysis.Comparison.continuationCylinder R b)) ∧
      (∫⁻ z, ‖G j z‖ₑ ^ p.val
        ∂(volume.restrict (PParabolic.Analysis.Comparison.continuationCylinder R b)) ≤
          ENNReal.ofReal (a * M j)) ∧
      (∫⁻ z, ‖G j z‖ₑ ^ p.val
        ∂(volume.restrict (PParabolic.Analysis.Comparison.continuationCylinder R b)) ≤
          ENNReal.ofReal (a * B)) := by
  classical
  let Ω : Set (PParabolic.Space n × ℝ) :=
    PParabolic.Analysis.Comparison.continuationCylinder R b
  let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict Ω
  let s (k : ℕ) : Set (PParabolic.Space n × ℝ) :=
    Ω ∩ {z | z.2 < b + (k : ℝ) + 1}
  have hΩ : IsOpen Ω := by
    change IsOpen (PParabolic.euclideanBall R ×ˢ Ioi b)
    exact (PParabolic.Analysis.isOpen_euclideanBall (n := n) R).prod isOpen_Ioi
  have hΩm : MeasurableSet Ω := hΩ.measurableSet
  have hs (k : ℕ) : MeasurableSet (s k) := by
    dsimp [s]
    exact hΩm.inter (measurableSet_lt measurable_snd measurable_const)
  have hmono : Monotone s := by
    intro i j hij z hz
    rcases hz with ⟨hzΩ, hzi⟩
    refine ⟨hzΩ, ?_⟩
    dsimp at hzi ⊢
    have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
    linarith
  have hcover : ∀ᵐ z ∂μ, ∃ k, z ∈ s k := by
    filter_upwards [ae_restrict_mem hΩm] with z hzΩ
    obtain ⟨k, hk⟩ := exists_nat_gt (z.2 - b)
    refine ⟨k, hzΩ, ?_⟩
    dsimp at hk ⊢
    linarith
  intro j
  have hF : AEMeasurable (fun z => ‖G j z‖ₑ ^ p.val) μ := by
    simpa [μ] using (hG j).enorm.pow_const p.val
  have hglobal :
      ∫⁻ z, ‖G j z‖ₑ ^ p.val ∂μ ≤ ENNReal.ofReal (a * M j) := by
    apply PParabolic.Analysis.Internal.lintegral_le_of_ae_exhaustion μ (fun z => ‖G j z‖ₑ ^ p.val)
      s (ENNReal.ofReal (a * M j)) hF hs hmono hcover
    intro k
    exact horizonBound j k
  have hfinite : ∫⁻ z, ‖G j z‖ₑ ^ p.val ∂μ < ⊤ := by
    exact lt_of_le_of_lt hglobal ENNReal.ofReal_lt_top
  have hfinite' : ∫⁻ z, ‖G j z‖ₑ ^ p.q.toReal ∂μ < ⊤ := by
    simpa only [p.q_toReal] using hfinite
  have hnorm : eLpNorm (G j) p.q μ < ⊤ :=
    (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top p.q_ne_zero p.q_lt_top.ne (hG j)).2 hfinite'
  have hcommon : ∫⁻ z, ‖G j z‖ₑ ^ p.val ∂μ ≤ ENNReal.ofReal (a * B) := by
    apply le_trans hglobal
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_left (hM j).2 ha
  refine ⟨(memLp_iff_eLpNorm_of_ne_zero p.q_ne_zero).2 hnorm, ?_, hcommon⟩
  simpa only [hM_eq j] using hglobal
private def sourceFiniteRawValue {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent}
    {hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val} {R b c a : ℝ}
    {hR : 0 < R} {hbc : b < c} {ha : 0 ≤ a}
    {ψ : PParabolic.Space n × ℝ → ℝ} {hψ : Continuous ψ}
    {hcψ : HasCompactSupport ψ}
    {hsψ : tsupport ψ ⊆
      PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c}
    {hψbounds : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a} {j : ℕ} {T : ℝ} {hT : b < T}
    (q : PParabolic.Obstacle.Internal.Evolution.Penalty.SourcePenaltyFiniteData
      hn p hp R hR b c hbc a ha ψ hψ hcψ hsψ hψbounds (j + 1) T hT)
    (z : PParabolic.Space n × ℝ) : ℝ :=
  if hz : z.2 ∈ Ioo b T then
    q.U (z.1, ⟨z.2, hz.1, hz.2⟩)
  else 0
private def sourceFiniteRawGradient {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent}
    {hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val} {R b c a : ℝ}
    {hR : 0 < R} {hbc : b < c} {ha : 0 ≤ a}
    {ψ : PParabolic.Space n × ℝ → ℝ} {hψ : Continuous ψ}
    {hcψ : HasCompactSupport ψ}
    {hsψ : tsupport ψ ⊆
      PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c}
    {hψbounds : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a} {j : ℕ} {T : ℝ} {hT : b < T}
    (q : PParabolic.Obstacle.Internal.Evolution.Penalty.SourcePenaltyFiniteData
      hn p hp R hR b c hbc a ha ψ hψ hcψ hsψ hψbounds (j + 1) T hT)
    (z : PParabolic.Space n × ℝ) : PParabolic.HilbertVec n :=
  if hz : z.2 ∈ Ioo b T then
    q.G (z.1, ⟨z.2, hz.1, hz.2⟩)
  else 0
private def sourceFiniteRawDensity {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent}
    {hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val} {R b c a : ℝ}
    {hR : 0 < R} {hbc : b < c} {ha : 0 ≤ a}
    {ψ : PParabolic.Space n × ℝ → ℝ} {hψ : Continuous ψ}
    {hcψ : HasCompactSupport ψ}
    {hsψ : tsupport ψ ⊆
      PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c}
    {hψbounds : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a} {j : ℕ} {T : ℝ} {hT : b < T}
    (q : PParabolic.Obstacle.Internal.Evolution.Penalty.SourcePenaltyFiniteData
      hn p hp R hR b c hbc a ha ψ hψ hcψ hsψ hψbounds (j + 1) T hT)
    (z : PParabolic.Space n × ℝ) : ℝ :=
  if hz : z.2 ∈ Ioo b T then
    ((j + 1 : ℕ) : ℝ) * max (ψ z - q.U (z.1, ⟨z.2, hz.1, hz.2⟩)) 0
  else 0
private theorem sourceFiniteRawValue_nonneg_ae {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (R b c a : ℝ) (hR : 0 < R) (hbc : b < c) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ)
    (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆
      PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hψbounds : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a) {j : ℕ} {T : ℝ}
    (hT : b < T)
    (q : PParabolic.Obstacle.Internal.Evolution.Penalty.SourcePenaltyFiniteData
      hn p hp R hR b c hbc a ha ψ hψ hcψ hsψ hψbounds (j + 1) T hT) :
    ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
      (PParabolic.euclideanBall R) b T, 0 ≤ sourceFiniteRawValue q z := by
  have hsub : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
      (PParabolic.euclideanBall R) b T,
      0 ≤ sourceFiniteRawValue q (y.1, y.2.val) := by
    filter_upwards [q.hclip] with y hy
    have hty : y.2.val ∈ Ioo b T := ⟨y.2.property.1, y.2.property.2⟩
    simpa [sourceFiniteRawValue, hty] using hy.1
  exact (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff).mp hsub
private theorem sourceFiniteRawDensity_integrable {n : ℕ} {hn : 2 ≤ n}
    {p : PParabolic.Exponent} {hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val}
    {R b c a : ℝ} {hR : 0 < R} {hbc : b < c} {ha : 0 ≤ a}
    {ψ : PParabolic.Space n × ℝ → ℝ} {hψ : Continuous ψ}
    {hcψ : HasCompactSupport ψ}
    {hsψ : tsupport ψ ⊆
      PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c}
    {hψbounds : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a} {j : ℕ} {T : ℝ} {hT : b < T}
    (q : PParabolic.Obstacle.Internal.Evolution.Penalty.SourcePenaltyFiniteData
      hn p hp R hR b c hbc a ha ψ hψ hcψ hsψ hψbounds (j + 1) T hT) :
    Integrable (sourceFiniteRawDensity q)
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
        (PParabolic.euclideanBall R) b T) := by
  rw [← PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure
    (PParabolic.euclideanBall R) b T]
  apply (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime
    (n := n) b T).integrable_map_iff.mpr
  simpa [Function.comp_def, PParabolic.Equation.Internal.LocalEnergy.Weak.includeTime,
    sourceFiniteRawDensity] using q.hfi
private theorem sourceMass_eq_of_path_eq {n : ℕ} {hn : 2 ≤ n}
    {p : PParabolic.Exponent} {hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val}
    {R b c a : ℝ} {hR : 0 < R} {hbc : b < c} {ha : 0 ≤ a}
    {ψ : PParabolic.Space n × ℝ → ℝ} {hψ : Continuous ψ}
    {hcψ : HasCompactSupport ψ}
    {hsψ : tsupport ψ ⊆
      PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c}
    {hψbounds : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a}
    {N : ℕ} {T : ℝ} {hT : b < T}
    (q : PParabolic.Obstacle.Internal.Evolution.Penalty.SourcePenaltyFiniteData
      hn p hp R hR b c hbc a ha ψ hψ hcψ hsψ hψbounds N T hT)
    (v : PParabolic.FunctionSpaces.Evolution.HPath
      (PParabolic.euclideanBall R) b T)
    (z : PParabolic.FunctionSpaces.Evolution.Time b T →
      PParabolic.FunctionSpaces.DirichletSpace hn p
        (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R))
    (U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T →
      PParabolic.HilbertVec n)
    (hrep : PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p
      (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) v z U G)
    (hpath : q.u = v) :
    (∫ y, (N : ℝ) * max (ψ (y.1, y.2.val) - q.U y) 0
      ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
        (PParabolic.euclideanBall R) b T) =
    ∫ y, (N : ℝ) * max (ψ (y.1, y.2.val) - U y) 0
      ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
        (PParabolic.euclideanBall R) b T := by
  have hsections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => q.U (x,t)) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
        (fun x => U (x,t)) := by
    filter_upwards [q.hrep.2.2, hrep.2.2] with t hq hr
    have hpathSlice : (q.u.interior t : PParabolic.Space n → ℝ) =
        (v.interior t : PParabolic.Space n → ℝ) :=
      congrArg (fun w => (w.interior t : PParabolic.Space n → ℝ)) hpath
    filter_upwards [hq.1, hr.1] with x hqU hU
    calc
      q.U (x,t) = (q.u.interior t : PParabolic.Space n → ℝ) x := hqU
      _ = (v.interior t : PParabolic.Space n → ℝ) x := congrFun hpathSlice x
      _ = U (x,t) := hU.symm
  have hUeq : q.U =ᵐ[
      PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
        (PParabolic.euclideanBall R) b T] U :=
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_eq_of_spatial_sections
      q.hrep.1 hrep.1 hsections
  apply integral_congr_ae
  filter_upwards [hUeq] with y hy
  rw [hy]
private theorem fullSourceMass_eq_finiteSourceMass {n : ℕ} {hn : 2 ≤ n}
    {p : PParabolic.Exponent} {hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val}
    {R b c a : ℝ} {hR : 0 < R} {hbc : b < c} {ha : 0 ≤ a}
    {ψ : PParabolic.Space n × ℝ → ℝ} {hψ : Continuous ψ}
    {hcψ : HasCompactSupport ψ}
    {hsψ : tsupport ψ ⊆
      PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c}
    {hψbounds : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a} {j : ℕ} {T : ℝ} {hT : b < T}
    (hcT : c < T)
    (q : PParabolic.Obstacle.Internal.Evolution.Penalty.SourcePenaltyFiniteData
      hn p hp R hR b c hbc a ha ψ hψ hcψ hsψ hψbounds (j + 1) T hT)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hvalue : sourceFiniteRawValue q =ᵐ[
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
        (PParabolic.euclideanBall R) b T] u)
    (huNonneg : ∀ᵐ z ∂volume.restrict
      (PParabolic.Analysis.Comparison.continuationCylinder R b), 0 ≤ u z) :
    (∫ z,
      ((j + 1 : ℕ) : ℝ) * max (ψ z - u z) 0
      ∂volume.restrict
        (PParabolic.Analysis.Comparison.continuationCylinder R b)) =
      ∫ y, ((j + 1 : ℕ) : ℝ) *
        max (ψ (y.1, y.2.val) - q.U y) 0
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
          (PParabolic.euclideanBall R) b T := by
  classical
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall R
  let Q : Set (PParabolic.Space n × ℝ) :=
    PParabolic.spaceTimeCylinder D b T
  let Ω : Set (PParabolic.Space n × ℝ) :=
    PParabolic.Analysis.Comparison.continuationCylinder R b
  let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict Ω
  let f : PParabolic.Space n × ℝ → ℝ := sourceFiniteRawDensity q
  have hQΩ : Q ⊆ Ω := by
    intro z hz
    change z.1 ∈ D ∧ z.2 ∈ Ioo b T at hz
    change z.1 ∈ D ∧ b < z.2
    exact ⟨hz.1, hz.2.1⟩
  have hQmeas : MeasurableSet Q := by
    change MeasurableSet (D ×ˢ Ioo b T)
    exact ((PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo).measurableSet
  have hΩmeas : MeasurableSet Ω := by
    change MeasurableSet (D ×ˢ Ioi b)
    exact ((PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi).measurableSet
  have hμQ : μ.restrict Q = volume.restrict Q := by
    dsimp [μ]
    rw [Measure.restrict_restrict hQmeas]
    congr 1
    exact Set.inter_eq_left.mpr hQΩ
  have hμQ' : μ.restrict Q =
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T := by
    calc
      μ.restrict Q = volume.restrict Q := hμQ
      _ = PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T := by
        rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
          Measure.prod_restrict, ← Measure.volume_eq_prod]
        rfl
  have hvalueQ : sourceFiniteRawValue q =ᵐ[μ.restrict Q] u := by
    rw [hμQ']
    exact hvalue
  have hsourceOnQ : ∀ᵐ z ∂μ.restrict Q,
      ((j + 1 : ℕ) : ℝ) * max (ψ z - u z) 0 = f z := by
    filter_upwards [ae_restrict_mem (μ := μ) hQmeas, hvalueQ] with z hzQ hz
    have htz : z.2 ∈ Ioo b T := by
      change z.1 ∈ D ∧ z.2 ∈ Ioo b T at hzQ
      exact hzQ.2
    have hval : q.U (z.1, ⟨z.2, htz.1, htz.2⟩) = u z := by
      simpa [sourceFiniteRawValue, htz] using hz
    simpa [f, sourceFiniteRawDensity, htz] using
      (congrArg (fun x : ℝ => ((j + 1 : ℕ) : ℝ) * max (ψ z - x) 0) hval).symm
  have hactualOn : ∀ᵐ z ∂μ, z ∈ Q →
      ((j + 1 : ℕ) : ℝ) * max (ψ z - u z) 0 = f z :=
    (ae_restrict_iff' hQmeas).mp hsourceOnQ
  have hsourceOff : ∀ᵐ z ∂μ, z ∉ Q →
      ((j + 1 : ℕ) : ℝ) * max (ψ z - u z) 0 = f z := by
    filter_upwards [huNonneg, ae_restrict_mem hΩmeas] with z hu hzΩ hnot
    have hψzero : ψ z = 0 := by
      by_contra hne
      have hts : z ∈ tsupport ψ :=
        subset_tsupport ψ (Function.mem_support.mpr hne)
      have hts' := hsψ hts
      change z.1 ∈ D ∧ z.2 ∈ Ioo b c at hts'
      have hzQ : z ∈ Q := by
        change z.1 ∈ D ∧ z.2 ∈ Ioo b T
        exact ⟨hts'.1, ⟨hts'.2.1, lt_trans hts'.2.2 hcT⟩⟩
      exact hnot hzQ
    have hrawzero : f z = 0 := by
      dsimp [f, sourceFiniteRawDensity]
      split_ifs with ht
      · exact False.elim (hnot ⟨hzΩ.1, ht⟩)
      · rfl
    rw [hψzero]
    simp [hrawzero, hu]
  have hsourceAE : (fun z => ((j + 1 : ℕ) : ℝ) * max (ψ z - u z) 0) =ᵐ[μ] f := by
    filter_upwards [hactualOn, hsourceOff] with z hq hnot
    by_cases hz : z ∈ Q
    · exact hq hz
    · exact hnot hz
  have hfQ : Integrable f (μ.restrict Q) := by
    rw [hμQ']
    exact sourceFiniteRawDensity_integrable q
  have hfindicator : Integrable (Q.indicator f) μ :=
    (integrable_indicator_iff hQmeas).mpr hfQ
  have hfzero : Q.indicator f =ᵐ[μ] f := by
    filter_upwards [ae_restrict_mem hΩmeas] with z hzΩ
    by_cases hzQ : z ∈ Q
    · simp [hzQ]
    · have ht : ¬ z.2 ∈ Ioo b T := by
        intro ht
        exact hzQ ⟨hzΩ.1, ht⟩
      simp [hzQ, f, sourceFiniteRawDensity, ht]
  have hfInt : Integrable f μ := hfindicator.congr hfzero
  have _hactualInt : Integrable
      (fun z => ((j + 1 : ℕ) : ℝ) * max (ψ z - u z) 0) μ :=
    hfInt.congr hsourceAE.symm
  calc
    _ = ∫ z, f z ∂μ := integral_congr_ae hsourceAE
    _ = ∫ z, Q.indicator f z ∂μ := integral_congr_ae hfzero.symm
    _ = ∫ z, f z ∂μ.restrict Q := by rw [integral_indicator hQmeas]
    _ = ∫ z, f z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T := by
      rw [hμQ']
    _ = ∫ y, ((j + 1 : ℕ) : ℝ) *
        max (ψ (y.1, y.2.val) - q.U y) 0
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
      rw [← PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure D b T f]
      apply integral_congr_ae
      filter_upwards with y
      simp [f, sourceFiniteRawDensity]
private theorem sourceFiniteData_hasEnergyOn {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (R b c a : ℝ) (hR : 0 < R) (hbc : b < c) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ)
    (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆
      PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hψbounds : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a) {j : ℕ} {T : ℝ}
    (hT : b < T)
    (q : PParabolic.Obstacle.Internal.Evolution.Penalty.SourcePenaltyFiniteData
      hn p hp R hR b c hbc a ha ψ hψ hcψ hsψ hψbounds (j + 1) T hT) :
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p
      (PParabolic.euclideanBall R) b T
      (sourceFiniteRawValue q) (sourceFiniteRawGradient q) := by
  classical
  let hD := PParabolic.Analysis.isOpen_euclideanBall (n := n) R
  let hbD := PParabolic.Analysis.isBounded_euclideanBall (n := n) R
  let zSob : ℝ → PParabolic.Sobolev p hD := fun t =>
    if ht : t ∈ Ioo b T then
      PParabolic.FunctionSpaces.ZeroTraceClass.toSobolev p hD
        (q.z ⟨t, ht.1, ht.2⟩).toClass
    else 0
  let embed : PParabolic.FunctionSpaces.DirichletSpace hn p hD hbD →L[ℝ]
      PParabolic.Sobolev p hD :=
    (PParabolic.FunctionSpaces.ZeroTraceClass.toSobolev p hD).toContinuousLinearMap.comp
      PParabolic.FunctionSpaces.DirichletSpace.classContinuousLinearEquiv.toContinuousLinearMap
  have hzTime : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T =>
      embed (q.z t)) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    embed.comp_memLp' q.hw.1
  have hzSob : MemLp zSob p.q (volume.restrict (Ioo b T)) := by
    rw [← PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff]
    have hzSub : (fun t : PParabolic.FunctionSpaces.Evolution.Time b T =>
        zSob t.val) = fun t => embed (q.z t) := by
      funext t
      have ht : t.val ∈ Ioo b T := ⟨t.property.1, t.property.2⟩
      simp only [zSob, dif_pos ht, embed]
      have hti : b < t.val ∧ t.val < T := Set.mem_Ioo.mp ht
      have htime : (⟨t.val, hti.1, hti.2⟩ :
          PParabolic.FunctionSpaces.Evolution.Time b T) = t := Subtype.ext rfl
      rw [htime]
      rfl
    rw [hzSub]
    exact hzTime
  have hUm : AEStronglyMeasurable (sourceFiniteRawValue q)
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
        (PParabolic.euclideanBall R) b T) := by
    rw [← PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure
      (PParabolic.euclideanBall R) b T]
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime
      (n := n) b T).aestronglyMeasurable_map_iff.mpr (by
        simpa [Function.comp_def, PParabolic.Equation.Internal.LocalEnergy.Weak.includeTime,
          sourceFiniteRawValue] using q.hrep.1)
  have hGm : AEStronglyMeasurable (sourceFiniteRawGradient q)
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
        (PParabolic.euclideanBall R) b T) := by
    rw [← PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure
      (PParabolic.euclideanBall R) b T]
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime
      (n := n) b T).aestronglyMeasurable_map_iff.mpr (by
        simpa [Function.comp_def, PParabolic.Equation.Internal.LocalEnergy.Weak.includeTime,
          sourceFiniteRawGradient] using q.hrep.2.1)
  have hshare : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ((zSob t).val.fst : PParabolic.Space n → ℝ) =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
        (fun x => sourceFiniteRawValue q (x, t)) ∧
      ((zSob t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
        (fun x => sourceFiniteRawGradient q (x, t)) := by
    rw [← PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff]
    filter_upwards [q.hw.2.2.1, q.hrep.2.2] with t hpath hrep
    have hval := PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae hp (q.z t)
    have hpathFun : (fun x : PParabolic.Space n =>
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp
          (q.z t) : PParabolic.Space n → ℝ) x) =
      fun x => (PParabolic.FunctionSpaces.Evolution.HPath.interior q.u t :
        PParabolic.Space n → ℝ) x :=
      congrArg (fun f : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall R) =>
        (f : PParabolic.Space n → ℝ)) hpath
    refine ⟨?_, ?_⟩
    · filter_upwards [hrep.1, hval] with x hxU hscalar
      have ht : t.val ∈ Ioo b T := ⟨t.property.1, t.property.2⟩
      have hti : b < t.val ∧ t.val < T := Set.mem_Ioo.mp ht
      have htime : (⟨t.val, hti.1, hti.2⟩ : PParabolic.FunctionSpaces.Evolution.Time b T) = t :=
        Subtype.ext rfl
      simp only [zSob, sourceFiniteRawValue, dif_pos ht]
      rw [htime]
      change ((q.z t).toClass.val.fst : PParabolic.Space n → ℝ) x = _
      exact hscalar.symm.trans ((congrFun hpathFun x).trans hxU.symm)
    · filter_upwards [hrep.2] with x hxG
      have ht : t.val ∈ Ioo b T := ⟨t.property.1, t.property.2⟩
      have hti : b < t.val ∧ t.val < T := Set.mem_Ioo.mp ht
      have htime : (⟨t.val, hti.1, hti.2⟩ : PParabolic.FunctionSpaces.Evolution.Time b T) = t :=
        Subtype.ext rfl
      simp only [zSob, sourceFiniteRawGradient, dif_pos ht]
      rw [htime]
      change ((q.z t).toClass.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) x = _
      exact hxG.symm
  exact PParabolic.Equation.Internal.LocalEnergy.Weak.hasEnergyOn_of_profile
    hD hbD zSob hzSob hUm hGm hshare
private theorem sourceFiniteRawValue_ae_eq {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (R b c a : ℝ) (hR : 0 < R) (hbc : b < c) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ)
    (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆
      PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hψbounds : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a) {j : ℕ} {T : ℝ}
    (hT : b < T)
    (q : PParabolic.Obstacle.Internal.Evolution.Penalty.SourcePenaltyFiniteData
      hn p hp R hR b c hbc a ha ψ hψ hcψ hsψ hψbounds (j + 1) T hT)
    (u : ℕ → PParabolic.Space n × ℝ → ℝ)
    (paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R b)
    (hqPath : q.u = paths j T hT)
    (hcont : ∀ j, ContinuousOn (u j)
      (PParabolic.Analysis.Comparison.continuationCylinder R b))
    (hpathValue : ∀ j T (hT : b < T),
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => u j (x, t.val)) =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
          ((paths j T hT).interior t : PParabolic.Space n → ℝ)) :
    sourceFiniteRawValue q =ᵐ[
      volume.restrict (PParabolic.spaceTimeCylinder
        (PParabolic.euclideanBall R) b T)] u j := by
  classical
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall R
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder D b T
  let Ω : Set (PParabolic.Space n × ℝ) :=
    PParabolic.Analysis.Comparison.continuationCylinder R b
  have hQΩ : Q ⊆ Ω := by
    intro z hz
    change z.1 ∈ D ∧ z.2 ∈ Ioo b T at hz
    change z.1 ∈ D ∧ b < z.2
    exact ⟨hz.1, hz.2.1⟩
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T =
      volume.restrict Q := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
      Measure.prod_restrict, ← Measure.volume_eq_prod]
    rfl
  have huMeas : AEStronglyMeasurable (u j) (volume.restrict Q) := by
    have hΩ : IsOpen Ω := by
      change IsOpen (D ×ˢ Ioi b)
      exact (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi
    have hΩm : MeasurableSet Ω := hΩ.measurableSet
    have hΩmeas : AEStronglyMeasurable (u j) (volume.restrict Ω) :=
      (hcont j).aestronglyMeasurable hΩm
    exact hΩmeas.mono_measure (Measure.restrict_mono hQΩ le_rfl)
  have huSub : AEStronglyMeasurable
      (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
        u j (y.1, y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime
      (n := n) b T).aestronglyMeasurable_map_iff.mp
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure D b T, hμ]
    exact huMeas
  have hsections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => q.U (x, t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => u j (x, t.val)) := by
    filter_upwards [q.hrep.2.2, hpathValue j T hT] with t hrep hpath
    have hqpath : (q.u.interior t : PParabolic.Space n → ℝ) =
        (paths j T hT).interior t := congrArg (fun v => (v.interior t :
          PParabolic.Space n → ℝ)) hqPath
    filter_upwards [hrep.1, hpath] with x hU hV
    calc
      q.U (x, t) = (q.u.interior t : PParabolic.Space n → ℝ) x := hU
      _ = ((paths j T hT).interior t : PParabolic.Space n → ℝ) x := congrFun hqpath x
      _ = u j (x, t.val) := hV.symm
  have hqeq : q.U =ᵐ[
      PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T]
      (fun y => u j (y.1, y.2.val)) :=
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_eq_of_spatial_sections
      q.hrep.1 huSub hsections
  have hraw : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T,
      sourceFiniteRawValue q (y.1, y.2.val) = u j (y.1, y.2.val) := by
    filter_upwards [hqeq] with y hy
    simpa [sourceFiniteRawValue] using hy
  have hraw' : sourceFiniteRawValue q =ᵐ[
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T] u j :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff).mp hraw
  simpa [Q, D, hμ] using hraw'
private theorem allHorizonValue_nonneg {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (hpE : PParabolic.IsEnergyExponent n p)
    (R b c a : ℝ) (hR : 0 < R) (hbc : b < c) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ)
    (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆
      PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hψbounds : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R b)
    (hpathUnique : ∀ j T (hT : b < T)
      (v : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T),
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
        (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R)
        hpE
        hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j + 1) ψ) v →
      v = paths j T hT)
    (d : ∀ j T (hT : b < T),
      PParabolic.Obstacle.Internal.Evolution.Penalty.SourcePenaltyFiniteData
        hn p hp R hR b c hbc a ha ψ hψ hcψ hsψ hψbounds (j + 1) T hT)
    (u : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hcont : ∀ j, ContinuousOn (u j)
      (PParabolic.Analysis.Comparison.continuationCylinder R b))
    (hpathValue : ∀ j T (hT : b < T),
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => u j (x, t.val)) =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
          ((paths j T hT).interior t : PParabolic.Space n → ℝ)) :
    ∀ j, ∀ᵐ z ∂volume.restrict
      (PParabolic.Analysis.Comparison.continuationCylinder R b), 0 ≤ u j z := by
  classical
  let Ω : Set (PParabolic.Space n × ℝ) :=
    PParabolic.Analysis.Comparison.continuationCylinder R b
  let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict Ω
  let S (k : ℕ) : Set (PParabolic.Space n × ℝ) :=
    Ω ∩ {z | z.2 < b + (k : ℝ) + 1}
  let T (k : ℕ) : ℝ := b + (k : ℝ) + 2
  have hΩm : MeasurableSet Ω := by
    change MeasurableSet (PParabolic.euclideanBall R ×ˢ Ioi b)
    exact ((PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi).measurableSet
  have hSmeas (k : ℕ) : MeasurableSet (S k) := by
    dsimp [S]
    exact hΩm.inter (measurableSet_lt measurable_snd measurable_const)
  have hSsubQ (k : ℕ) : S k ⊆
      PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (T k) := by
    intro z hz
    rcases hz with ⟨hzΩ, hzt⟩
    change z.2 < b + (k : ℝ) + 1 at hzt
    change z.1 ∈ PParabolic.euclideanBall R ∧ b < z.2 at hzΩ
    change z.1 ∈ PParabolic.euclideanBall R ∧ z.2 ∈ Ioo b (T k)
    refine ⟨hzΩ.1, ⟨hzΩ.2, ?_⟩⟩
    dsimp [T]
    linarith
  exact fun j => by
    classical
    -- Positivity of each finite representative transfers to its chosen path value.
    have hcover : ∀ᵐ z ∂μ, ∃ k, z ∈ S k := by
      filter_upwards [ae_restrict_mem hΩm] with z hzΩ
      obtain ⟨k, hk⟩ := exists_nat_gt (z.2 - b)
      refine ⟨k, hzΩ, ?_⟩
      dsimp [S] at *
      linarith
    have hforall : ∀ᵐ z ∂μ, ∀ k, z ∈ S k → 0 ≤ u j z := by
      apply ae_all_iff.mpr
      intro k
      have hTk : b < T k := by
        dsimp [T]
        have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
        linarith
      let q := d j (T k) hTk
      have hqpath : q.u = paths j (T k) hTk :=
        hpathUnique j (T k) hTk q.u q.hsol
      have hvalue := sourceFiniteRawValue_ae_eq hn p hp R b c a hR hbc ha
        ψ hψ hcψ hsψ hψbounds (j := j) (T := T k) hTk q u paths hqpath hcont hpathValue
      have hqnonneg := sourceFiniteRawValue_nonneg_ae hn p hp R b c a hR hbc ha
        ψ hψ hcψ hsψ hψbounds (j := j) (T := T k) hTk q
      have hμQ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (n := n)
          (PParabolic.euclideanBall R) b (T k) = volume.restrict
            (PParabolic.spaceTimeCylinder (n := n) (PParabolic.euclideanBall R) b (T k)) := by
        rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
          Measure.prod_restrict, ← Measure.volume_eq_prod]
        rfl
      have hQnonneg : ∀ᵐ z ∂volume.restrict
          (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (T k)), 0 ≤ u j z := by
        rw [← hμQ] at hvalue ⊢
        filter_upwards [hvalue, hqnonneg] with z hzv hzn
        exact hzv ▸ hzn
      have hμS : μ.restrict (S k) ≤ volume.restrict
          (PParabolic.spaceTimeCylinder (n := n) (PParabolic.euclideanBall R) b (T k)) := by
        dsimp [μ]
        rw [Measure.restrict_restrict (hSmeas k)]
        exact Measure.restrict_mono
          (Set.inter_subset_left.trans (hSsubQ k)) le_rfl
      have hsk : ∀ᵐ z ∂μ.restrict (S k), 0 ≤ u j z :=
        ae_mono hμS hQnonneg
      exact (ae_restrict_iff' (hSmeas k)).mp hsk
    filter_upwards [hcover, hforall] with z hz hpos
    obtain ⟨k, hzk⟩ := hz
    exact hpos k hzk
private theorem coherent_eq_sourceFiniteRawGradient {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (R b c a : ℝ) (hR : 0 < R) (hbc : b < c) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ)
    (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆
      PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hψbounds : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (j : ℕ) {T : ℝ} (hT : b < T)
    (u : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hcoh : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
      (PParabolic.Analysis.Comparison.continuationCylinder R b) u G)
    (q : PParabolic.Obstacle.Internal.Evolution.Penalty.SourcePenaltyFiniteData
      hn p hp R hR b c hbc a ha ψ hψ hcψ hsψ hψbounds (j + 1) T hT)
    (hvalue : sourceFiniteRawValue q =ᵐ[
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
        (PParabolic.euclideanBall R) b T] u) :
    G =ᵐ[volume.restrict
      (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)]
      sourceFiniteRawGradient q := by
  classical
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall R
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder D b T
  let Ω : Set (PParabolic.Space n × ℝ) :=
    PParabolic.Analysis.Comparison.continuationCylinder R b
  have hQΩ : Q ⊆ Ω := by
    intro z hz
    change z.1 ∈ D ∧ z.2 ∈ Ioo b T at hz
    change z.1 ∈ D ∧ b < z.2
    exact ⟨hz.1, hz.2.1⟩
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T = volume.restrict Q := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
      Measure.prod_restrict, ← Measure.volume_eq_prod]
    rfl
  have hfinite : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T u
      (sourceFiniteRawGradient q) := by
    exact PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae
      (sourceFiniteData_hasEnergyOn hn p hp R b c a hR hbc ha ψ hψ hcψ
        hsψ hψbounds hT q) hvalue (Filter.EventuallyEq.rfl)
  have hQopen : IsOpen Q := by
    change IsOpen (D ×ˢ Ioo b T)
    exact (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
  have hΩopen : IsOpen Ω := by
    change IsOpen (D ×ˢ Ioi b)
    exact (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi
  have hGmeas : AEStronglyMeasurable G (volume.restrict Q) := by
    have hm := hcoh.1.mono_measure (Measure.restrict_mono hQΩ le_rfl)
    exact hm
  have hJmeas : AEStronglyMeasurable (sourceFiniteRawGradient q)
      (volume.restrict Q) := by
    rw [← hμ]
    exact hfinite.gradient_memLp.aestronglyMeasurable
  have hUmeas : AEStronglyMeasurable u (volume.restrict Q) := by
    rw [← hμ]
    exact hfinite.value_memLp.aestronglyMeasurable
  have hGopen : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen
      p Q u G := by
    refine ⟨hUmeas, hGmeas, ?_⟩
    · intro E hE hc s t hst hs
      have hclose : closure (PParabolic.spaceTimeCylinder E s t) =
          closure E ×ˢ Icc s t := by
        rw [PParabolic.spaceTimeCylinder, closure_prod_eq, closure_Ioo hst.ne]
      have hsΩ : closure (PParabolic.spaceTimeCylinder E s t) ⊆ Ω := by
        rw [hclose]
        exact hs.trans hQΩ
      have hc' : IsCompact (closure (PParabolic.spaceTimeCylinder E s t)) := by
        rw [hclose]
        exact hc.prod isCompact_Icc
      exact hcoh.2 E hE s t hst hc' hsΩ
  have hJopen : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen
      p Q u (sourceFiniteRawGradient q) := by
    refine ⟨hUmeas, hJmeas, ?_⟩
    · intro E hE hc s t hst hs
      have hclose : closure (PParabolic.spaceTimeCylinder E s t) =
          closure E ×ˢ Icc s t := by
        rw [PParabolic.spaceTimeCylinder, closure_prod_eq, closure_Ioo hst.ne]
      by_cases hEempty : E = ∅
      · subst E
        exact PParabolic.Equation.Internal.LocalEnergy.Weak.hasEnergyOn_empty
          p s t u (sourceFiniteRawGradient q)
      · have hEnonempty : E.Nonempty := Set.nonempty_iff_ne_empty.mpr hEempty
        have hEsub : E ⊆ D := by
          intro x hx
          have hmid : s < (s + t) / 2 ∧ (s + t) / 2 < t := by
            constructor <;> nlinarith [hst]
          have hz : (x, (s + t) / 2) ∈ PParabolic.spaceTimeCylinder E s t := by
            simp [PParabolic.spaceTimeCylinder, hx, hmid]
          have hzcl := subset_closure hz
          have hzprod : (x, (s + t) / 2) ∈ closure E ×ˢ Icc s t := by
            rw [← hclose]
            exact hzcl
          have hzQ := hs hzprod
          change (x, (s + t) / 2) ∈ D ×ˢ Ioo b T at hzQ
          exact hzQ.1
        have htime : Ioo s t ⊆ Ioo b T := by
          intro r hr
          obtain ⟨x, hx⟩ := hEnonempty
          have hz : (x, r) ∈ PParabolic.spaceTimeCylinder E s t := by
            simp [PParabolic.spaceTimeCylinder, hx, hr]
          have hzcl := subset_closure hz
          have hzprod : (x, r) ∈ closure E ×ˢ Icc s t := by
            rw [← hclose]
            exact hzcl
          have hzQ := hs hzprod
          change (x, r) ∈ D ×ˢ Ioo b T at hzQ
          exact hzQ.2
        exact PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict
          hfinite hEsub htime
  obtain ⟨GQ, _, _, _, huniq⟩ :=
    PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient
      p hQopen u hGopen.localBochnerSobolev
  have hGuniq := huniq G hGopen.coherent.1 hGopen.coherent.2
  have hJuniq := huniq (sourceFiniteRawGradient q) hJopen.coherent.1 hJopen.coherent.2
  exact hGuniq.1.symm.trans hJuniq.1
private theorem sourceFiniteGradient_slab_bound {n : ℕ} {hn : 2 ≤ n}
    {p : PParabolic.Exponent} {hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val}
    {R b c a : ℝ} {hR : 0 < R} {hbc : b < c} {ha : 0 ≤ a}
    {ψ : PParabolic.Space n × ℝ → ℝ} {hψ : Continuous ψ}
    {hcψ : HasCompactSupport ψ}
    {hsψ : tsupport ψ ⊆
      PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c}
    {hψbounds : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a} {j : ℕ} {T : ℝ} {hT : b < T}
    (q : PParabolic.Obstacle.Internal.Evolution.Penalty.SourcePenaltyFiniteData
      hn p hp R hR b c hbc a ha ψ hψ hcψ hsψ hψbounds (j + 1) T hT)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hG : G =ᵐ[volume.restrict
      (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)]
      (sourceFiniteRawGradient q))
    (S : Set (PParabolic.Space n × ℝ))
    (hSsub : S ⊆ PParabolic.spaceTimeCylinder
      (PParabolic.euclideanBall R) b T) :
    ∫⁻ z, ‖G z‖ₑ ^ p.val ∂(volume.restrict S) ≤
      ENNReal.ofReal (a * (∫ y,
        ((j + 1 : ℕ) : ℝ) * max (ψ (y.1, y.2.val) - q.U y) 0
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
          (PParabolic.euclideanBall R) b T)) := by
  classical
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall R
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder D b T
  let μQ : Measure (PParabolic.Space n × ℝ) := volume.restrict S
  have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T =
      volume.restrict Q := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
      Measure.prod_restrict, ← Measure.volume_eq_prod]
    rfl
  have hμle : μQ ≤ PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T := by
    rw [hmeasure]
    exact Measure.restrict_mono hSsub le_rfl
  have hrawSub : MemLp
      (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
        sourceFiniteRawGradient q (y.1, y.2.val)) p.q
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    simpa [sourceFiniteRawGradient] using q.hG
  have hrawMem : MemLp (sourceFiniteRawGradient q) p.q
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff.mp hrawSub
  have hrawInt : Integrable (fun z => ‖sourceFiniteRawGradient q z‖ ^ p.val)
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
    simpa [p.q_toReal] using
      hrawMem.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
  have hsubInt : Integrable
      (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
        ‖q.G y‖ ^ p.val)
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    simpa [p.q_toReal] using q.hG.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
  have hrealEq :
      (∫ z, ‖sourceFiniteRawGradient q z‖ ^ p.val
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) =
      ∫ t, ∫ x, ‖q.G (x,t)‖ ^ p.val
        ∂PParabolic.FunctionSpaces.spatialMeasure D
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
    calc
      _ = ∫ y, ‖sourceFiniteRawGradient q (y.1,y.2.val)‖ ^ p.val
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T :=
        (PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure D b T
          (fun z => ‖sourceFiniteRawGradient q z‖ ^ p.val)).symm
      _ = ∫ y, ‖q.G y‖ ^ p.val
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
        apply integral_congr_ae
        filter_upwards with y
        simp [sourceFiniteRawGradient]
      _ = ∫ t, ∫ x, ‖q.G (x,t)‖ ^ p.val
          ∂PParabolic.FunctionSpaces.spatialMeasure D
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T :=
        integral_prod_symm _ hsubInt
  have hrealBound :
      ∫ t, ∫ x, ‖q.G (x,t)‖ ^ p.val
        ∂PParabolic.FunctionSpaces.spatialMeasure D
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T ≤
      a * (∫ y, ((j + 1 : ℕ) : ℝ) *
        max (ψ (y.1, y.2.val) - q.U y) 0
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    have hterminal : 0 ≤
        ‖q.u (PParabolic.FunctionSpaces.Evolution.terminalTime hT)‖ ^ 2 / 2 := by
      positivity
    linarith [q.henergy]
  have hrawLintegral :
      ∫⁻ z, ‖sourceFiniteRawGradient q z‖ₑ ^ p.val
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T ≤
      ENNReal.ofReal (a * (∫ y, ((j + 1 : ℕ) : ℝ) *
        max (ψ (y.1, y.2.val) - q.U y) 0
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)) := by
    have hconv :
        ∫⁻ z, ‖sourceFiniteRawGradient q z‖ₑ ^ p.val
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T =
        ENNReal.ofReal (∫ z, ‖sourceFiniteRawGradient q z‖ ^ p.val
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
      calc
        _ = ∫⁻ z, ENNReal.ofReal (‖sourceFiniteRawGradient q z‖ ^ p.val)
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T := by
          apply lintegral_congr_ae
          filter_upwards with z
          rw [show ‖sourceFiniteRawGradient q z‖ₑ =
            ENNReal.ofReal ‖sourceFiniteRawGradient q z‖ by simp]
          exact ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (le_of_lt p.pos)
        _ = ENNReal.ofReal (∫ z, ‖sourceFiniteRawGradient q z‖ ^ p.val
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) :=
          (ofReal_integral_eq_lintegral_ofReal hrawInt
            (ae_of_all _ (fun _ => by positivity))).symm
    rw [hconv, hrealEq]
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ha q.hmass)).2 hrealBound
  have hslabEq : G =ᵐ[μQ] sourceFiniteRawGradient q := by
    have hG' : G =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T]
        sourceFiniteRawGradient q := by
      rw [hmeasure]
      exact hG
    exact ae_mono hμle hG'
  have hlocal : ∫⁻ z, ‖G z‖ₑ ^ p.val ∂μQ ≤
      ∫⁻ z, ‖sourceFiniteRawGradient q z‖ₑ ^ p.val
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T := by
    rw [lintegral_rpow_enorm_eq_rpow_eLpNorm' p.pos,
      lintegral_rpow_enorm_eq_rpow_eLpNorm' p.pos]
    rw [eLpNorm'_congr_ae hslabEq]
    exact ENNReal.rpow_le_rpow
      (eLpNorm'_mono_measure (sourceFiniteRawGradient q) hμle p.pos.le)
      p.pos.le
  exact hlocal.trans hrawLintegral
private theorem horizonEnergy_congr_of_sections {n : ℕ} (p : PParabolic.Exponent)
    (R b T : ℝ) (_hT : b < T) (u w : PParabolic.Space n × ℝ → ℝ)
    (J : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hJ : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p
      (PParabolic.euclideanBall R) b T w J)
    (hu : AEStronglyMeasurable u
      (volume.restrict (PParabolic.Analysis.Comparison.continuationCylinder R b)))
    (hsections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => w (x, t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure
        (PParabolic.euclideanBall R)] (fun x => u (x, t.val))) :
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p
      (PParabolic.euclideanBall R) b T u J := by
  let D := PParabolic.euclideanBall (n := n) R
  let Q := PParabolic.spaceTimeCylinder D b T
  let Ω := PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b
  have hQsub : Q ⊆ Ω := by
    intro z hz
    change z.1 ∈ D ∧ z.2 ∈ Ioo b T at hz
    change z.1 ∈ D ∧ b < z.2
    exact ⟨hz.1, hz.2.1⟩
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T =
      volume.restrict Q := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
      Measure.prod_restrict, ← Measure.volume_eq_prod]
    rfl
  have hUm : AEStronglyMeasurable u (volume.restrict Q) := by
    exact hu.mono_measure (Measure.restrict_mono hQsub le_rfl)
  have hWm : AEStronglyMeasurable w (volume.restrict Q) := by
    rw [← hμ]
    exact hJ.value_memLp.aestronglyMeasurable
  have hwu : w =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T] u := by
    have hwu₁ := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_le_on_cylinder_of_ae_le_sections D b T w u hWm hUm
      (hsections.mono fun t h => h.le)
    have hwu₂ := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_le_on_cylinder_of_ae_le_sections D b T u w hUm hWm
      (hsections.mono fun t h => h.symm.le)
    rw [← hμ] at hwu₁ hwu₂
    filter_upwards [hwu₁, hwu₂] with z h₁ h₂
    exact le_antisymm h₁ h₂
  exact PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae
    hJ hwu EventuallyEq.rfl
/-- Identify every supplied
actual path with its selected penalty path and produce one coherent gradient
for each member of the same all-horizon value family. -/
theorem exists_gradient_of_selected_penalty_family
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {b c a R : ℝ} (hR : 0 < R) (hbc : b < c) (ha : 0 ≤ a)
    (hp : PParabolic.IsEnergyExponent n p)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ)
    (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆
      PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hψbounds : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R b)
    (hpathUnique : ∀ j T (hT : b < T)
      (v : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T),
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
        (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R)
        hp hT 0
        (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j + 1) ψ) v →
        v = paths j T hT)
    (d : ∀ j T (hT : b < T),
      PParabolic.Obstacle.Internal.Evolution.Penalty.SourcePenaltyFiniteData
        hn p hp R hR b c hbc a ha ψ hψ hcψ hsψ hψbounds (j + 1) T hT)
    (u : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hcont : ∀ j, ContinuousOn (u j)
      (PParabolic.Analysis.Comparison.continuationCylinder R b))
    (hpathValue : ∀ j T (hT : b < T),
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => u j (x, t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure
          (PParabolic.euclideanBall R)]
          ((paths j T hT).interior t : PParabolic.Space n → ℝ))
    (horizonData : ∀ j T (hct : c < T),
      ∃ w : PParabolic.Space n × ℝ → ℝ,
      ∃ J : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p
          (PParabolic.euclideanBall R) b T w J ∧
        ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
          (fun x => w (x, t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure
            (PParabolic.euclideanBall R)]
            ((paths j T (lt_trans hbc hct)).interior t : PParabolic.Space n → ℝ)) :
    (∀ j T (hT : b < T), (d j T hT).u = paths j T hT) ∧
      (∀ j, ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
          (PParabolic.Analysis.Comparison.continuationCylinder R b) (u j) G ∧
        ∀ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          AEStronglyMeasurable H
            (volume.restrict (PParabolic.Analysis.Comparison.continuationCylinder R b)) →
          (∀ E, IsOpen E → ∀ s t, s < t →
            IsCompact (closure (PParabolic.spaceTimeCylinder E s t)) →
            closure (PParabolic.spaceTimeCylinder E s t) ⊆
              PParabolic.Analysis.Comparison.continuationCylinder R b →
            PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p E s t (u j) H) →
          G =ᵐ[volume.restrict
            (PParabolic.Analysis.Comparison.continuationCylinder R b)] H) := by
  constructor
  · intro j T hT
    have hactual := PParabolic.Obstacle.Internal.Evolution.Penalty.literal_solution_of_clipped_solution
      hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp hT a ha (j + 1) ψ hψ
      hψbounds (d j T hT).u (d j T hT).hsol
    exact (PParabolic.Obstacle.Internal.Evolution.Penalty.clipped_solution_and_eq_of_literal
      hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp hT (j + 1) ψ
      (paths j T hT) (hpathUnique j T hT) (d j T hT).u hactual.2).2.2
  · intro j
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.exists_coherentSpatialGradient_of_ball_horizon_energy p R b c u hcont
    intro k T hct
    obtain ⟨w, J, hJ, hwPath⟩ := horizonData k T hct
    have huPath := hpathValue k T (lt_trans hbc hct)
    have hsections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => w (x, t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure
          (PParabolic.euclideanBall R)] (fun x => u k (x, t.val)) := by
      filter_upwards [hwPath, huPath] with t hw hu
      filter_upwards [hw, hu] with x hx hy
      exact hx.trans hy.symm
    refine ⟨J, ?_⟩
    exact horizonEnergy_congr_of_sections p R b T (lt_trans hbc hct)
      (u k) w J hJ ((hcont k).aestronglyMeasurable
        ((PParabolic.Analysis.isOpen_euclideanBall (n := n) R).prod isOpen_Ioi).measurableSet)
      hsections

/-- Align the finite source data
with the same all-horizon values and coherent gradients selected, transfer the actual source masses to the continuation
cylinder, and exhaust it by finite slabs. -/
theorem energy_and_source_bounds_of_selected_horizons {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpW : PParabolic.IsWienerExponent n p)
    (R b c a : ℝ) (hR : 0 < R) (hbc : b < c) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ)
    (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆
      PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hψbounds : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R b)
    (hpathUnique : ∀ j T (hT : b < T)
      (v : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T),
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
        (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R)
        (PParabolic.IsWienerExponent.singular_threshold_and_energy hn p hpW).2 hT 0
        (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j + 1) ψ) v →
      v = paths j T hT)
    (u : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hcont : ∀ j, ContinuousOn (u j)
      (PParabolic.Analysis.Comparison.continuationCylinder R b))
    (hpathValue : ∀ j T (hT : b < T),
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => u j (x, t.val)) =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
          ((paths j T hT).interior t : PParabolic.Space n → ℝ)) :
    ∃ G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ j,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
          (PParabolic.Analysis.Comparison.continuationCylinder R b) (u j) (G j) ∧
        0 ≤ ∫ z, ((j + 1 : ℕ) : ℝ) * max (ψ z - u j z) 0
          ∂volume.restrict
            (PParabolic.Analysis.Comparison.continuationCylinder R b) ∧
        (∫ z, ((j + 1 : ℕ) : ℝ) * max (ψ z - u j z) 0
          ∂volume.restrict
            (PParabolic.Analysis.Comparison.continuationCylinder R b)) ≤ B ∧
        MemLp (G j) p.q
          (volume.restrict
            (PParabolic.Analysis.Comparison.continuationCylinder R b)) ∧
        (∫⁻ z, ‖G j z‖ₑ ^ p.val
          ∂volume.restrict
            (PParabolic.Analysis.Comparison.continuationCylinder R b) ≤
          ENNReal.ofReal (a * (∫ z, ((j + 1 : ℕ) : ℝ) *
            max (ψ z - u j z) 0 ∂volume.restrict
              (PParabolic.Analysis.Comparison.continuationCylinder R b)))) ∧
        (∫⁻ z, ‖G j z‖ₑ ^ p.val
          ∂volume.restrict
            (PParabolic.Analysis.Comparison.continuationCylinder R b) ≤
          ENNReal.ofReal (a * B)) := by
  classical
  obtain ⟨hpc, hp⟩ := PParabolic.IsWienerExponent.singular_threshold_and_energy hn p hpW
  have hpE : PParabolic.IsEnergyExponent n p := hp
  have hS4 :=
    PParabolic.Obstacle.Internal.Evolution.Penalty.necessity_continuous_penalty_step_four_uniform_bounds
      n hn p hpc R hR b c hbc a ha ψ hψ hcψ hsψ hψbounds
  rcases hS4 with ⟨hpS4, hS4rest⟩
  rcases hS4rest with ⟨hS4firstAndSecond, _hS4third⟩
  rcases hS4firstAndSecond with ⟨hS4first, _hS4second⟩
  rcases hS4first with ⟨_ξ, _θ, B, hbudget⟩
  rcases hbudget with ⟨_, hbudget⟩
  rcases hbudget with ⟨_, hbudget⟩
  rcases hbudget with ⟨_, hbudget⟩
  rcases hbudget with ⟨_, hbudget⟩
  rcases hbudget with ⟨_, hbudget⟩
  rcases hbudget with ⟨_, hbudget⟩
  rcases hbudget with ⟨_, hbudget⟩
  rcases hbudget with ⟨_, hbudget⟩
  rcases hbudget with ⟨_, hbudget⟩
  rcases hbudget with ⟨_, hbudget⟩
  rcases hbudget with ⟨hB, hS4mass⟩
  rcases _hS4second with ⟨_C, _hC, _CP, _hCP, hNglobal⟩
  have d : ∀ j T (hT : b < T),
      PParabolic.Obstacle.Internal.Evolution.Penalty.SourcePenaltyFiniteData
        hn p hpS4 R hR b c hbc a ha ψ hψ hcψ hsψ hψbounds (j + 1) T hT :=
    fun j T hT => Classical.choose (hNglobal (j + 1)) T hT
  have horizonData : ∀ j T (hct : c < T),
      ∃ w : PParabolic.Space n × ℝ → ℝ,
      ∃ J : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p
          (PParabolic.euclideanBall R) b T w J ∧
        ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
          (fun x => w (x, t.val)) =ᵐ[
            PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
            ((paths j T (lt_trans hbc hct)).interior t :
              PParabolic.Space n → ℝ) := by
    intro j T hct
    let hT : b < T := lt_trans hbc hct
    let q := d j T hT
    have hqpath : q.u = paths j T hT := hpathUnique j T hT q.u q.hsol
    refine ⟨sourceFiniteRawValue q, sourceFiniteRawGradient q,
      sourceFiniteData_hasEnergyOn hn p hpS4 R b c a hR hbc ha ψ hψ hcψ
        hsψ hψbounds hT q, ?_⟩
    filter_upwards [q.hrep.2.2] with t hrep
    have hpathSlice : (q.u.interior t : PParabolic.Space n → ℝ) =
        (paths j T hT).interior t :=
      congrArg (fun v => (v.interior t : PParabolic.Space n → ℝ)) hqpath
    filter_upwards [hrep.1] with x hU
    calc
      sourceFiniteRawValue q (x, t.val) = q.U (x,t) := by
        simp [sourceFiniteRawValue, t.property]
      _ = (q.u.interior t : PParabolic.Space n → ℝ) x := hU
      _ = ((paths j T hT).interior t : PParabolic.Space n → ℝ) x :=
        congrFun hpathSlice x
  obtain ⟨_pathEq, hgradient⟩ :=
    PParabolic.Internal.TierA.ExistsPenaltyFamilyBall.exists_gradient_of_selected_penalty_family hn p hR hbc ha hpE
      ψ hψ hcψ hsψ hψbounds paths hpathUnique d u hcont hpathValue horizonData
  let M : ℕ → ℝ := fun j =>
    ∫ z, ((j + 1 : ℕ) : ℝ) * max (ψ z - u j z) 0
      ∂volume.restrict
        (PParabolic.Analysis.Comparison.continuationCylinder R b)
  have huNonneg := allHorizonValue_nonneg hn p hpS4 hpE R b c a hR hbc ha
    ψ hψ hcψ hsψ hψbounds paths hpathUnique d u hcont hpathValue
  have hM : ∀ j, 0 ≤ M j ∧ M j ≤ B := by
    intro j
    let T : ℝ := c + 1
    have hcT : c < T := by dsimp [T]; linarith
    have hT : b < T := lt_trans hbc hcT
    let q := d j T hT
    have hqpath : q.u = paths j T hT := hpathUnique j T hT q.u q.hsol
    have hvalue := sourceFiniteRawValue_ae_eq hn p hpS4 R b c a hR hbc ha
      ψ hψ hcψ hsψ hψbounds hT q u paths hqpath hcont hpathValue
    have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (n := n)
        (PParabolic.euclideanBall R) b T = volume.restrict
          (PParabolic.spaceTimeCylinder (n := n) (PParabolic.euclideanBall R) b T) := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
        Measure.prod_restrict, ← Measure.volume_eq_prod]
      rfl
    have hvalueCylinder : sourceFiniteRawValue q =ᵐ[
        PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
          (PParabolic.euclideanBall R) b T] u j := by
      rw [hμ]
      exact hvalue
    have hmassEq := fullSourceMass_eq_finiteSourceMass hcT q (u j) hvalueCylinder
      (huNonneg j)
    obtain ⟨v, z, _dS4, U, _GS4, hsol, hrest⟩ := hS4mass (j + 1) T hcT
    rcases hrest with ⟨_, hrep, _, _, _, _, _, _, hmassBound⟩
    have hvpath : v = paths j T hT := hpathUnique j T hT v hsol
    have hqv : q.u = v := hqpath.trans hvpath.symm
    have hfiniteEq := sourceMass_eq_of_path_eq q v z U _GS4 hrep hqv
    have hfiniteBound :
        (∫ y, ((j + 1 : ℕ) : ℝ) *
          max (ψ (y.1,y.2.val) - q.U y) 0
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
            (PParabolic.euclideanBall R) b T) ≤ B := by
      exact hfiniteEq ▸ hmassBound
    constructor
    · change 0 ≤ ∫ z, ((j + 1 : ℕ) : ℝ) * max (ψ z - u j z) 0
          ∂volume.restrict
            (PParabolic.Analysis.Comparison.continuationCylinder R b)
      rw [hmassEq]
      exact q.hmass
    · change (∫ z, ((j + 1 : ℕ) : ℝ) * max (ψ z - u j z) 0
          ∂volume.restrict
            (PParabolic.Analysis.Comparison.continuationCylinder R b)) ≤ B
      rw [hmassEq]
      exact hfiniteBound
  have hGmeas : ∀ j, AEStronglyMeasurable (Classical.choose (hgradient j))
      (volume.restrict
        (PParabolic.Analysis.Comparison.continuationCylinder R b)) := by
    intro j
    exact (Classical.choose_spec (hgradient j)).1.1
  have hslabBound : ∀ j (k : ℕ),
      ∫⁻ z in (PParabolic.Analysis.Comparison.continuationCylinder R b ∩
          {z : PParabolic.Space n × ℝ | z.2 < b + (k : ℝ) + 1}),
          ‖Classical.choose (hgradient j) z‖ₑ ^ p.val
        ∂volume.restrict
          (PParabolic.Analysis.Comparison.continuationCylinder R b) ≤
        ENNReal.ofReal (a * M j) := by
    intro j k
    let Ω : Set (PParabolic.Space n × ℝ) :=
      PParabolic.Analysis.Comparison.continuationCylinder R b
    let S : Set (PParabolic.Space n × ℝ) :=
      Ω ∩ {z | z.2 < b + (k : ℝ) + 1}
    let T : ℝ := max c (b + (k : ℝ) + 1) + 1
    have hcT : c < T := by dsimp [T]; linarith [le_max_left c (b+(k:ℝ)+1)]
    have hslabT : b + (k : ℝ) + 1 < T := by
      dsimp [T]
      linarith [le_max_right c (b+(k:ℝ)+1)]
    have hT : b < T := lt_trans hbc hcT
    let q := d j T hT
    have hqpath : q.u = paths j T hT := hpathUnique j T hT q.u q.hsol
    have hvalue := sourceFiniteRawValue_ae_eq hn p hpS4 R b c a hR hbc ha
      ψ hψ hcψ hsψ hψbounds hT q u paths hqpath hcont hpathValue
    have hcoh : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω
        (u j) (Classical.choose (hgradient j)) :=
      (Classical.choose_spec (hgradient j)).1
    have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (n := n)
        (PParabolic.euclideanBall R) b T = volume.restrict
          (PParabolic.spaceTimeCylinder (n := n) (PParabolic.euclideanBall R) b T) := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
        Measure.prod_restrict, ← Measure.volume_eq_prod]
      rfl
    have hvalueCylinder : sourceFiniteRawValue q =ᵐ[
        PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
          (PParabolic.euclideanBall R) b T] u j := by
      rw [hμ]
      exact hvalue
    have hgradEq := coherent_eq_sourceFiniteRawGradient hn p hpS4 R b c a hR hbc ha
      ψ hψ hcψ hsψ hψbounds j hT (u j) (Classical.choose (hgradient j))
      hcoh q hvalueCylinder
    have hmassEq := fullSourceMass_eq_finiteSourceMass hcT q (u j) hvalueCylinder
      (huNonneg j)
    have hSsub : S ⊆ PParabolic.spaceTimeCylinder
        (PParabolic.euclideanBall R) b T := by
      intro z hz
      rcases hz with ⟨hzΩ, hzt⟩
      change z.2 < b + (k : ℝ) + 1 at hzt
      change z.1 ∈ PParabolic.euclideanBall R ∧ b < z.2 at hzΩ
      change z.1 ∈ PParabolic.euclideanBall R ∧ z.2 ∈ Ioo b T
      exact ⟨hzΩ.1, hzΩ.2, hzt.trans hslabT⟩
    have hslab := sourceFiniteGradient_slab_bound q
      (Classical.choose (hgradient j)) hgradEq S hSsub
    have hSmeas : MeasurableSet S := by
      dsimp [S, Ω]
      exact ((PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi).measurableSet.inter
        (measurableSet_lt measurable_snd measurable_const)
    have hμS : (volume.restrict Ω).restrict S = volume.restrict S := by
      rw [Measure.restrict_restrict hSmeas]
      congr 1
      exact Set.inter_eq_left.mpr Set.inter_subset_left
    have hmassEq' : M j =
        (∫ y, ((j + 1 : ℕ) : ℝ) *
          max (ψ (y.1,y.2.val) - q.U y) 0
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
            (PParabolic.euclideanBall R) b T) := by
      simpa [M] using hmassEq
    change ∫⁻ z, ‖Classical.choose (hgradient j) z‖ₑ ^ p.val
        ∂((volume.restrict Ω).restrict S) ≤ ENNReal.ofReal (a * M j)
    rw [hμS, hmassEq']
    simpa [S, Ω] using hslab
  have hlimit := energy_limit_of_slab_bounds p R b a B ha ψ u M
    (fun _ => rfl) (fun j => Classical.choose (hgradient j)) hM hGmeas hslabBound
  refine ⟨fun j => Classical.choose (hgradient j), B, hB, ?_⟩
  intro j
  have hGspec := Classical.choose_spec (hgradient j)
  rcases hlimit j with ⟨hmem, henergy, huniform⟩
  refine ⟨hGspec.1, ?_, ?_, hmem, ?_, huniform⟩
  · simpa [M] using (hM j).1
  · simpa [M] using (hM j).2
  · simpa [M] using henergy


end PParabolic.Internal.TierA.ExistsPenaltyFamilyBall
