/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Perron.Resolutivity.Argument.FCorrectionInterface
import PParabolic.Regularity.Continuity.Argument.LocalGradientConvergence
import PParabolic.Perron.Resolutivity.Argument.FSourceRawEnergy
import PParabolic.Perron.Resolutivity.Argument.FSourceTestIntegrability
import PParabolic.Equation.Weak.Basic.Integrability
import PParabolic.Existence.HomogeneousReplacement.Degenerate.Limit.ShiftedMinty
import PParabolic.Regularity.WeakConvergence.BoundedSupersolutionLimit
import PParabolic.Equation.Weak.LocalSobolevCoherence
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Argument
end Wiener.Resolutivity.Argument

@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Argument
open Wiener Wiener.Resolutivity.Obstacle MeasureTheory Filter Set
open scoped ENNReal Topology

private theorem raw_restrict {n : ℕ} {p : PParabolic.Exponent} {Q U : Set (PParabolic.Space n × ℝ)}
    {v : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Q v G) (hUQ : U ⊆ Q) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U v G :=
  ⟨h.1.mono_measure (Measure.restrict_mono hUQ le_rfl),
    h.2.1.mono_measure (Measure.restrict_mono hUQ le_rfl),
    fun D hD hc a b hab hs => h.2.2 D hD hc a b hab (hs.trans hUQ)⟩

private theorem raw_gradient_unique {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (v : PParabolic.Space n × ℝ → ℝ)
    (G H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hG : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U v G)
    (hH : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U v H) :
    G =ᵐ[volume.restrict U] H := by
  obtain ⟨J, _hJ, _hJE, _hJi, huniq⟩ :=
    PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p hU v hG.localBochnerSobolev
  have hcG := hG.coherent
  have hcH := hH.coherent
  exact ((huniq G hcG.1 hcG.2).1).symm.trans ((huniq H hcH.1 hcH.2).1)

private theorem toLp_norm_measure_eq {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ ν : Measure α} {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (hμ : μ = ν) (f : Lp E r μ) (hf : MemLp f r ν) :
    ‖hf.toLp f‖ = ‖f‖ := by
  subst ν
  simp only [Lp.toLp_coeFn]

private theorem bochner_test_integrability {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (q : PParabolic.Perron.Internal.Resolutivity.Argument.SourceForce d) (a : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (v : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (φ : PParabolic.Space n × ℝ → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcφ : HasCompactSupport φ) :
    Integrable (fun z => -PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z +
      inner ℝ (PParabolic.Equation.pFlux p (a z + PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient v z) - PParabolic.Equation.pFlux p (a z))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z)) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
    Integrable (fun z => q.val z * φ z) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  let bochnerTestFinite : IsFiniteMeasure (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
    have h := PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_finite d
    exact ⟨by simpa only [PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d] using h.measure_univ_lt_top⟩
  let bochnerTestHolder : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  have ht := PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative hφ hcφ p.dual.q
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
  have hg := PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient hφ hcφ p.q
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
  have hf := PParabolic.Equation.Internal.Replacement.memLp_shiftedFlux p (Lp.memLp a) (Lp.memLp (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient v))
  have hmain := ((Lp.memLp (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue v)).neg.integrable_mul ht).add
    (PParabolic.Analysis.Internal.integrable_dual_inner p hf hg)
  have hqtop : MemLp (q.val : PParabolic.Space n × ℝ → ℝ) ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    (Lp.memLp q.val).mono_measure (PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d).ge
  have hq : MemLp (q.val : PParabolic.Space n × ℝ → ℝ) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    hqtop.mono_exponent le_top
  have htest : MemLp φ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    hφ.continuous.memLp_of_hasCompactSupport hcφ
  let bochnerTestDualHolder : ENNReal.HolderConjugate p.dual.q p.q :=
    p.holder_conjugate.symm
  exact ⟨hmain, hq.integrable_mul htest⟩

/-- Assuming section identities `hsections` and `hvsections`, L² membership
`hseq₂` and `hv₂`, the uniform gradient bound `hbound`, convergence `hvlp`
and `hvl₂`, and the plateau equation `hplateau`, the source limit satisfies
the negative-limit equation and the gradients converge locally. -/
theorem _root_.PParabolic.Perron.Internal.Resolutivity.Argument.source_F2_passage {n : ℕ} (p : PParabolic.Exponent) (d : PParabolic.ShiftedObstacleData n p)
    (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ) (hΘQ : Θ ⊆ d.Q)
    (q : PParabolic.Perron.Internal.Resolutivity.Argument.SourceForce d) (a : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (seq : ℕ → PParabolic.Perron.Internal.Resolutivity.Argument.SourceEnergy d) (v : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d)
    (hsections : ∀ k, PParabolic.Perron.Internal.Resolutivity.Argument.sourceSections (seq k)) (hvsections : PParabolic.Perron.Internal.Resolutivity.Argument.bochnerSections v)
    (hseq₂ : ∀ k, MemLp (PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (seq k)) 2 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hv₂ : MemLp (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue v) 2 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (B : ℝ) (hB : 0 ≤ B) (hbound : ∀ k, ‖PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (seq k)‖ ≤ B)
    (hvlp : Tendsto (fun k => eLpNorm
      (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (seq k) z - PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue v z)
      p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) atTop (𝓝 0))
    (hvl₂ : Tendsto (fun k => eLpNorm
      (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (seq k) z - PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue v z)
      2 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) atTop (𝓝 0))
    (hplateau : ∀ K, IsCompact K → K ⊆ Θ → ∃ N : ℕ,
      ∀ k, N ≤ k → ∀ φ : PParabolic.Analysis.smoothTestSubmodule Θ, tsupport φ.val ⊆ K →
        Integrable (PParabolic.Perron.Internal.Resolutivity.Argument.sourceEquationIntegrand q a (seq k) φ.val) (volume.restrict Θ) ∧
        (∫ z in Θ, PParabolic.Perron.Internal.Resolutivity.Argument.sourceEquationIntegrand q a (seq k) φ.val z) = 0) :
    PParabolic.Perron.Internal.Resolutivity.Argument.negativeLimitEquation d Θ q a v ∧
    ∀ K, IsCompact K → K ⊆ Θ →
      Tendsto (fun k => eLpNorm
        (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (seq k) z - PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient v z)
        p.q (volume.restrict K)) atTop (𝓝 0) := by
  have hμ := PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d
  have hμΘ : volume.restrict Θ ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d :=
    (Measure.restrict_mono hΘQ le_rfl).trans hμ.le
  have hg (k : ℕ) : MemLp (PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (seq k)) p.q (volume.restrict d.Q) :=
    (Lp.memLp _).mono_measure hμ.le
  have hgbound (k : ℕ) : ‖(hg k).toLp (PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (seq k))‖ ≤ B := by
    exact (Wiener.Resolutivity.Argument.toLp_norm_measure_eq hμ.symm _ (hg k)).le.trans (hbound k)
  have hpconv : Tendsto (fun k => eLpNorm
      (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (seq k) z - PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue v z)
      p.q (volume.restrict d.Q)) atTop (𝓝 0) := by
    exact hvlp.congr (fun k => congrArg (fun μ => eLpNorm
      (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (seq k) z - PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue v z) p.q μ) hμ.symm)
  have h₂conv : Tendsto (fun k => eLpNorm
      (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (seq k) z - PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue v z)
      2 (volume.restrict d.Q)) atTop (𝓝 0) := by
    exact hvl₂.congr (fun k => congrArg (fun μ => eLpNorm
      (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (seq k) z - PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue v z) 2 μ) hμ.symm)
  have hlocal : ∀ K, IsCompact K → K ⊆ Θ → ∃ N : ℕ,
      ∀ k, N ≤ k → ∀ φ : PParabolic.Analysis.smoothTestSubmodule Θ, tsupport φ.val ⊆ K →
      Integrable (fun z => -PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (seq k) z *
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
        inner ℝ (PParabolic.Equation.pFlux p (a z + PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (seq k) z) - PParabolic.Equation.pFlux p (a z))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) (volume.restrict Θ) ∧
      Integrable (fun z => q.val z * φ.val z) (volume.restrict Θ) ∧
      (∫ z in Θ, -PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (seq k) z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
        inner ℝ (PParabolic.Equation.pFlux p (a z + PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (seq k) z) - PParabolic.Equation.pFlux p (a z))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) = ∫ z in Θ, q.val z * φ.val z := by
    intro K hK hKΘ
    obtain ⟨N,hN⟩ := hplateau K hK hKΘ
    refine ⟨N, ?_⟩
    intro k hk φ hsφ
    have hi := PParabolic.Perron.Internal.Resolutivity.Argument.source_test_integrability d q a (seq k) φ.val φ.property.1 φ.property.2.1
    have hmain := hi.1.mono_measure hμΘ
    have hforce := hi.2.1.mono_measure hμΘ
    have hz := (hN k hk φ hsφ).2
    have hid := integral_sub hmain hforce
    exact ⟨hmain,hforce,sub_eq_zero.mp (hid.symm.trans hz)⟩
  obtain ⟨G, hGE, hGlocal, hGeq⟩ :=
    PParabolic.Regularity.Internal.Resolutivity.Argument.local_gradient_convergence_of_shifted_equations d.dimension_pos p hΘ hΘQ
      a q.val (fun k => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (seq k)) (fun k => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (seq k))
      (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue v) (fun k => PParabolic.Perron.Internal.Resolutivity.Argument.source_energy_raw (seq k) (hsections k))
      ((Lp.memLp a).mono_measure hμ.le) (Lp.memLp q.val)
      ((Lp.memLp (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue v)).mono_measure hμ.le) (hv₂.mono_measure hμ.le)
      (fun k => (Lp.memLp (PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (seq k))).mono_measure hμ.le)
      (fun k => (hseq₂ k).mono_measure hμ.le) hg B hB hgbound hpconv h₂conv hlocal
  have hvE := Wiener.Resolutivity.Argument.raw_restrict (PParabolic.Perron.Internal.Resolutivity.Argument.source_bochner_raw v hvsections) hΘQ
  have hGpin : G =ᵐ[volume.restrict Θ] (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient v) :=
    Wiener.Resolutivity.Argument.raw_gradient_unique p Θ hΘ (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue v) G (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient v) hGE hvE
  refine ⟨⟨hvE, ?_⟩, ?_⟩
  · intro φ
    have hi := Wiener.Resolutivity.Argument.bochner_test_integrability d q a v φ.val φ.property.1 φ.property.2.1
    refine ⟨hi.1.mono_measure hμΘ, hi.2.mono_measure hμΘ, ?_⟩
    calc
      _ = ∫ z in Θ, -PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
          inner ℝ (PParabolic.Equation.pFlux p (a z + G z) - PParabolic.Equation.pFlux p (a z))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z) := by
        apply integral_congr_ae
        filter_upwards [hGpin] with z hz
        exact congrArg (fun ξ : PParabolic.HilbertVec n => -PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue v z *
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
          inner ℝ (PParabolic.Equation.pFlux p (a z + ξ) - PParabolic.Equation.pFlux p (a z))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) hz.symm
      _ = _ := (hGeq φ).2.2
  · intro K hK hKΘ
    have hGK : G =ᵐ[volume.restrict K] (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient v) :=
      ae_mono (Measure.restrict_mono hKΘ le_rfl) hGpin
    exact (hGlocal K hK hKΘ).2.congr (fun k => eLpNorm_congr_ae
      (hGK.mono fun z hz => congrArg (fun ξ : PParabolic.HilbertVec n =>
        PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (seq k) z - ξ) hz))
end Wiener.Resolutivity.Argument
end
