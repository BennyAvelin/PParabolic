/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Regularity.Singular.Lower
public import PParabolic.Equation.API.CauchyDirichletSolution
import PParabolic.Regularity.Continuity.Representatives.ExistsContinuousBallEvolutionRepresentativeIoc.Proof

/-! Pointwise lower-bound assembly for the singular lower-bound
-/

public section

open Set MeasureTheory Filter
open scoped ENNReal Topology

noncomputable section

namespace PParabolic.Internal.TierA.ExistsSingularLowerBound

/-- In dimension at least two and the singular Wiener range, the homogeneous Cauchy–Dirichlet
solution on the radius-6R ball for nonnegative bounded initial data supported in the radius-R
ball with positive mass has a continuous positive-time representative with the short-time
pointwise lower bound on the inner radius-R ball, using the energy estimate's constants
(`s:BIV-lower`). -/
theorem pointwise_singular_lower_bound_of_slice_bound
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpLow : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hpHigh : p.val < 2) :
    ∃ cStar c : ℝ, 0 < cStar ∧ 0 < c ∧
    ∀ (R T M : ℝ) (_hR : 0 < R) (hT : 0 < T)
      (u0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) (6*R)))
      (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) (6*R)) 0 T),
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R)),
        0 ≤ u0 x ∧ u0 x ≤ M) →
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R)),
        x ∉ PParabolic.euclideanBall R → u0 x = 0) →
      PParabolic.IsCauchyDirichletSolution hn p
        (PParabolic.Analysis.isOpen_euclideanBall (6*R))
        (PParabolic.Analysis.isBounded_euclideanBall (6*R))
        (PParabolic.Regularity.LocalEnergy.Singular.Lower.embedding_threshold n hn p hpLow)
        hT u0 (fun _ _ _ => 0) u →
      0 < (∫ x in PParabolic.euclideanBall R, u0 x) →
      ∃ U : PParabolic.Space n × ℝ → ℝ,
        ContinuousOn U (PParabolic.euclideanBall (6*R) ×ˢ Ioc 0 T) ∧
        (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, 0 < t.val →
          (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R))]
            (u t : PParabolic.Space n → ℝ)) ∧
        ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, 0 < t.val →
          t.val ≤ cStar * R^(p.val-(n:ℝ)*(2-p.val)) *
            (∫ x in PParabolic.euclideanBall R, u0 x)^(2-p.val) →
          ∀ x ∈ PParabolic.euclideanBall R,
            c*(t.val/R^p.val)^(1/(2-p.val)) ≤ U (x,t.val) := by
  obtain ⟨cStar,c,hcStar,hc,hlower⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.exists_energy_lower_constants
      n hn p hpLow hpHigh
  refine ⟨cStar,c,hcStar,hc,?_⟩
  intro R T M _hR hT u0 u hi hs hsol hm
  obtain ⟨U,hUcont,hUslices⟩ :=
    PParabolic.Internal.TierA.exists_continuous_ball_evolution_representative_Ioc
      (n := n) hn p hpLow hpHigh (6*R) T (mul_pos (by norm_num) _hR) hT u0 u hsol M hi
  refine ⟨U,hUcont,hUslices,?_⟩
  intro t ht hcritical x hx
  let μ := PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)
  let bound : ℝ := c*(t.val/R^p.val)^(1/(2-p.val))
  have hsolE := hsol
  change PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
      (PParabolic.Analysis.isOpen_euclideanBall (6*R))
      (PParabolic.Analysis.isBounded_euclideanBall (6*R))
      (PParabolic.Regularity.LocalEnergy.Singular.Lower.embedding_threshold n hn p hpLow)
      hT u0 (fun _ _ _ => 0) u at hsolE
  have hEssLower : (bound : EReal) ≤
      essInf (fun y => (u t y : EReal)) μ := by
    dsimp only [bound]
    exact hlower R T M _hR hT u0 u hi hs hsolE hm t ht hcritical
  have hEssAE : ∀ᵐ y ∂μ,
      essInf (fun y => (u t y : EReal)) μ ≤ (u t y : EReal) := ae_essInf_le
  have hballSubset : PParabolic.euclideanBall (n := n) R ⊆
      PParabolic.euclideanBall (6*R) := by
    intro y hy
    change PParabolic.spatialLength y < 6*R
    change PParabolic.spatialLength y < R at hy
    linarith
  have hUsliceR : (fun y => U (y,t.val)) =ᵐ[μ] (u t : PParabolic.Space n → ℝ) :=
    ae_restrict_of_ae_restrict_of_subset hballSubset (hUslices t ht)
  have hUAE : ∀ᵐ y ∂μ, bound ≤ U (y,t.val) := by
    filter_upwards [hEssAE,hUsliceR] with y hyEss hySlice
    have hyLower : bound ≤ u t y :=
      EReal.coe_le_coe_iff.mp (hEssLower.trans hyEss)
    rw [hySlice]
    exact hyLower
  have hsection : ContinuousOn (fun y => U (y,t.val))
      (PParabolic.euclideanBall (n := n) R) := by
    apply hUcont.comp (continuousOn_id.prodMk continuousOn_const)
    intro y hy
    exact ⟨hballSubset hy, ⟨ht,t.property.2⟩⟩
  by_contra hnot
  have hstrict : U (x,t.val) < bound := lt_of_not_ge hnot
  have hcontAt : ContinuousAt (fun y => U (y,t.val)) x :=
    (hsection x hx).continuousAt
      ((PParabolic.Analysis.isOpen_euclideanBall R).mem_nhds hx)
  have hnear : ∀ᶠ y in 𝓝 x, U (y,t.val) < bound :=
    hcontAt.eventually (isOpen_Iio.mem_nhds hstrict)
  obtain ⟨O,hOsub,hOopen,hxO⟩ := mem_nhds_iff.mp hnear
  let bad : Set (PParabolic.Space n) := O ∩ PParabolic.euclideanBall R
  have hbadOpen : IsOpen bad := hOopen.inter (PParabolic.Analysis.isOpen_euclideanBall R)
  have hbadNonempty : bad.Nonempty := ⟨x,hxO,hx⟩
  have hbadPos : 0 < volume bad := hbadOpen.measure_pos (μ := volume) hbadNonempty
  have hbadRestrict : (volume.restrict (PParabolic.euclideanBall R)) bad = volume bad := by
    rw [Measure.restrict_apply hbadOpen.measurableSet, inter_eq_left.mpr inter_subset_right]
  have hUAEbad : μ {y | ¬ bound ≤ U (y,t.val)} = 0 := ae_iff.mp hUAE
  have hbadZero : μ bad = 0 := by
    apply measure_mono_null ?_ hUAEbad
    intro y hy
    exact not_le_of_gt (hOsub hy.1)
  rw [hbadRestrict] at hbadZero
  exact (ne_of_gt hbadPos) hbadZero

end PParabolic.Internal.TierA.ExistsSingularLowerBound
