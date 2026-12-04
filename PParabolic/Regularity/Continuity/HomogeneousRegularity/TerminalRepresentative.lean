/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.API.CauchyDirichletSolution
public import PParabolic.Regularity.Singular.Lower.Exponent
public import PParabolic.Regularity.Singular.Lower.Extension
import PParabolic.Regularity.Continuity.HomogeneousRegularity.EvolutionRepresentative

/-! A continuous representative including the terminal time slice. -/

public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace PParabolic.Regularity.Internal.LocalEnergy.Singular

/-- Extend the homogeneous ball evolution to
`T + 1` and restrict its continuous representative to `Ioc 0 T`, retaining
agreement with every positive closed H-path slice, including the terminal one. -/
theorem exists_continuous_representative_Ioc_of_homogeneous
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpLow : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hpHigh : p.val < 2)
    (R T : ℝ) (hR : 0 < R) (hT : 0 < T)
    (u0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) R))
    (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) R) 0 T)
    (hsol : PParabolic.IsCauchyDirichletSolution hn p
      (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
      (PParabolic.Regularity.LocalEnergy.Singular.Lower.embedding_threshold n hn p hpLow)
      hT u0 (fun _ _ _ => 0) u)
    (M : ℝ)
    (hi : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
      0 ≤ u0 x ∧ u0 x ≤ M) :
    ∃ U : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn U (PParabolic.euclideanBall R ×ˢ Ioc 0 T) ∧
      ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, 0 < t.val →
        (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
          (u t : PParabolic.Space n → ℝ) := by
  have hn0 : (0 : ℝ) < n := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hn)
  have hpExtension : 2*(n:ℝ)/((n:ℝ)+2) < p.val := by
    have hcompare : 2*(n:ℝ)/((n:ℝ)+2) < 2*(n:ℝ)/((n:ℝ)+1) := by
      exact div_lt_div_of_pos_left (mul_pos (by norm_num) hn0) (by positivity) (by linarith)
    exact hcompare.trans hpLow
  have hTS : T ≤ T + 1 := by linarith
  have hTplus : 0 < T + 1 := by linarith
  change PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
    (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
    hpExtension hT u0 (fun _ _ _ => 0) u at hsol
  obtain ⟨v, hv, hvshort⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.exists_ball_evolution_extension
      n hn p hpExtension R T (T + 1) hR hT hTS u0 u hsol
  let M' : ℝ := max M 0
  have hM' : 0 ≤ M' := le_max_right M 0
  have hi' : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
      0 ≤ u0 x ∧ u0 x ≤ M' := by
    filter_upwards [hi] with x hx
    exact ⟨hx.1, hx.2.trans (le_max_left M 0)⟩
  obtain ⟨f, V, _hf, hVcont, _hVf, hVslices⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Singular.IsEvolutionSolution.exists_continuous_representative_eq_HPath_every_interior_slice
      hn p hpLow hpHigh (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hTplus u0 v hv M' hM' hi'
  have hsubset : PParabolic.euclideanBall (n := n) R ×ˢ Ioc 0 T ⊆
      PParabolic.euclideanBall (n := n) R ×ˢ Ioo 0 (T + 1) := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    exact ⟨hx, ht.1, lt_of_le_of_lt ht.2 (by linarith)⟩
  refine ⟨V, hVcont.mono hsubset, ?_⟩
  intro t ht
  let t' : PParabolic.FunctionSpaces.Evolution.Time 0 (T + 1) :=
    ⟨t.val, ht, lt_of_le_of_lt t.property.2 (by linarith)⟩
  have hpath : PParabolic.FunctionSpaces.Evolution.HPath.interior v t' = u t := by
    change v (PParabolic.FunctionSpaces.Evolution.Time.toClosed t') = u t
    have heval := congrArg (fun w : PParabolic.FunctionSpaces.Evolution.HPath
        (PParabolic.euclideanBall (n := n) R) 0 T => w t) hvshort
    change v (PParabolic.Existence.Internal.Evolution.horizonClosedTimeInclusion hTS t) = u t at heval
    simpa [t', PParabolic.FunctionSpaces.Evolution.Time.toClosed,
      PParabolic.Existence.Internal.Evolution.horizonClosedTimeInclusion] using heval
  have hslice := hVslices t'
  rw [hpath] at hslice
  exact hslice

end PParabolic.Regularity.Internal.LocalEnergy.Singular
end
