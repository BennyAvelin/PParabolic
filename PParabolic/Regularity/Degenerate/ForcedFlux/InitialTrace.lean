/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Weak.TraceFilter
public import PParabolic.FunctionSpaces.Sobolev.SobolevZero
public import PParabolic.Analysis.TestFunctions.SmoothTest
public import PParabolic.Equation.Operator.Euler.Equation
public import PParabolic.Equation.Weak.Basic.Definitions

import PParabolic.Boundary.Necessity.ForcedDifference
import PParabolic.Equation.Weak.Trace.InitialTraceAverages
import PParabolic.Equation.Weak.LocalSobolevCoherence
import PParabolic.Equation.Weak.TruncatedEnergy

/-! Initial trace interfaces and zero-forcing-mass gradient agreement for forced differences. -/

public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace PParabolic.Regularity.Internal.Necessity

/-- [; (manuscript, `def:weak-solutions`; `sec:flux`; `lem:forced-difference`)] A strong right-time
L² trace gives the normalized initial-layer premise of the arbitrary-pair producer, and
`MemSobolevZero` supplies its literal common value/gradient zero-trace witness. -/
theorem initialTrace_and_zero_trace_sections_sub {n : ℕ}
    {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {b c : ℝ} (hbc : b < c)
    (u v : PParabolic.Space n × ℝ → ℝ)
    (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b c u Gu)
    (hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b c v Gv)
    (htrace : Tendsto (fun t : ℝ => eLpNorm (fun x => u (x,t)-v (x,t)) 2
      (volume.restrict D))
      (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter b c) (𝓝 (0:ℝ≥0∞)))
    (hzero : Bornology.IsBounded D → ∀ᵐ t ∂volume.restrict (Ioo b c),
      PParabolic.MemSobolevZero p D (fun x => u (x,t)-v (x,t))
        (fun x => Gu (x,t)-Gv (x,t))) :
    Tendsto (fun δ : ℝ => ENNReal.ofReal (1/δ) *
      (∫⁻ y in D ×ˢ Ioo b (b+δ),
        ENNReal.ofReal ((u y-v y)^2)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c))
        (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ≥0∞)) ∧
      (Bornology.IsBounded D → ∀ᵐ t ∂volume.restrict (Ioo b c),
        ∃ z : PParabolic.FunctionSpaces.W10pFunction D p.q,
          (fun x => u (x,t)-v (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
            z.toW1pFunction.toFun ∧
          (fun x i => (Gu (x,t)-Gv (x,t)) i) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
            (fun x i => z.toW1pFunction.grad x i)) := by
  refine ⟨?_, ?_⟩
  · apply ENNReal.tendsto_nhds_zero.mpr
    intro ε hε
    by_cases htop : ε = ⊤
    · simp [htop]
    · have hεreal : 0 < ε.toReal := ENNReal.toReal_pos (ne_of_gt hε) htop
      let η := min (ε.toReal/2) 1
      have hηpos : 0 < η := lt_min (by positivity) (by norm_num)
      have hηle : η ≤ 1 := min_le_right _ _
      have hηsq : η^2 < ε.toReal := by
        have hηsqle : η^2 ≤ η := by
          calc
            η^2 = η*η := by ring
            _ ≤ η*1 := mul_le_mul_of_nonneg_left hηle (le_of_lt hηpos)
            _ = η := by ring
        have hηr : min (ε.toReal/2) 1 < ε.toReal := by
          rw [min_lt_iff]
          left
          linarith
        dsimp [η]
        exact hηsqle.trans_lt hηr
      have hthreshold : ENNReal.ofReal (η^2) < ε :=
        (ENNReal.ofReal_lt_iff_lt_toReal (sq_nonneg η) htop).2 hηsq
      filter_upwards [PParabolic.Equation.Internal.LocalEnergy.Weak.eventually_normalized_lintegral_sq_sub_le_of_initialTrace hbc u v Gu Gv hu hv htrace η hηpos]
        with δ hδ
      exact hδ.trans (le_of_lt hthreshold)
  · intro hDb
    filter_upwards [hzero hDb] with t ht
    rcases ht with ⟨z, hzValue, hzGradient⟩
    refine ⟨z, hzValue, ?_⟩
    filter_upwards [hzGradient] with x hx
    funext i
    simpa [PParabolic.HilbertVec.ofVec] using
      congrArg (fun G : PParabolic.HilbertVec n => G i) hx

private theorem forcedDifference_initial_average {n : ℕ}
    {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} {b c : ℝ}
    (hbc : b < c) (u v : PParabolic.Space n × ℝ → ℝ)
    (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b c u Gu)
    (hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b c v Gv)
    (htrace : Tendsto (fun t : ℝ => eLpNorm (fun x => u (x,t)-v (x,t)) 2
      (volume.restrict D))
      (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter b c) (𝓝 (0:ℝ≥0∞))) :
    Tendsto (fun δ : ℝ => ENNReal.ofReal (1/δ) *
      (∫⁻ y in D ×ˢ Ioo b (b+δ),
        ENNReal.ofReal ((u y-v y)^2)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c))
      (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ≥0∞)) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  by_cases htop : ε = ⊤
  · simp [htop]
  · have hεreal : 0 < ε.toReal := ENNReal.toReal_pos (ne_of_gt hε) htop
    let η := min (ε.toReal/2) 1
    have hηpos : 0 < η := lt_min (by positivity) (by norm_num)
    have hηle : η ≤ 1 := min_le_right _ _
    have hηsq : η^2 < ε.toReal := by
      have hηsqle : η^2 ≤ η := by
        calc
          η^2 = η*η := by ring
          _ ≤ η*1 := mul_le_mul_of_nonneg_left hηle (le_of_lt hηpos)
          _ = η := by ring
      have hηr : min (ε.toReal/2) 1 < ε.toReal := by
        rw [min_lt_iff]
        left
        linarith
      dsimp [η]
      exact hηsqle.trans_lt hηr
    have hthreshold : ENNReal.ofReal (η^2) < ε :=
      (ENNReal.ofReal_lt_iff_lt_toReal (sq_nonneg η) htop).2 hηsq
    filter_upwards [PParabolic.Equation.Internal.LocalEnergy.Weak.eventually_normalized_lintegral_sq_sub_le_of_initialTrace hbc u v Gu Gv hu hv htrace η hηpos]
      with δ hδ
    exact hδ.trans (le_of_lt hthreshold)

/-- In dimension at least two and for p > 2, take ordered p-Laplace energy pairs on a bounded open
base or the whole space with a forced difference equation, zero initial difference in L², L²
slice bounds and zero lateral difference in the bounded case. If the bounded nonnegative source
has zero mass, their supplied gradients agree almost everywhere. -/
theorem ae_gradient_eq_of_zero_forcing_mass {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDomain : Bornology.IsBounded D ∨ D = Set.univ)
    {b c : ℝ} (hbc : b < c)
    (u v : PParabolic.Space n × ℝ → ℝ)
    (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b c u Gu)
    (hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b c v Gv)
    (hbound : ∃ B : ℝ, ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c,
      |u y| ≤ B ∧ |v y| ≤ B)
    (hL2 : ∃ B : ℝ, ∀ᵐ t ∂volume.restrict (Ioo b c),
      MemLp (fun x => u (x,t)) 2 (volume.restrict D) ∧
      MemLp (fun x => v (x,t)) 2 (volume.restrict D) ∧
      (∫ x in D, |u (x,t)|^2) + (∫ x in D, |v (x,t)|^2) ≤ B)
    (hzero : Bornology.IsBounded D → ∀ᵐ t ∂volume.restrict (Ioo b c),
      PParabolic.MemSobolevZero p D (fun x => u (x,t)-v (x,t))
        (fun x => Gu (x,t)-Gv (x,t)))
    (hpositive : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c,
      0 ≤ u y-v y)
    (f : PParabolic.Space n × ℝ → ℝ)
    (hf : MemLp f ⊤ (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c))
    (hf0 : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c, 0 ≤ f y)
    (hequation : ∀ ψ : PParabolic.Analysis.smoothTestSubmodule
      (PParabolic.spaceTimeCylinder D b c),
      (∫ y, -(u y-v y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val y +
        inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val y)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c) =
        ∫ y, f y*ψ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c)
    (htrace : Tendsto (fun t : ℝ => eLpNorm (fun x => u (x,t)-v (x,t)) 2
      (volume.restrict D))
      (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter b c) (𝓝 (0:ℝ≥0∞))) :
    let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c
    let M := ∫⁻ y, ENNReal.ofReal (f y) ∂μ
    M = 0 → ∀ᵐ y ∂μ, Gu y = Gv y := by
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c
  let M := ∫⁻ y, ENNReal.ofReal (f y) ∂μ
  change M = 0 → ∀ᵐ y ∂μ, Gu y = Gv y
  intro hMzero
  have hinitial : Tendsto (fun δ : ℝ => ENNReal.ofReal (1/δ) *
      (∫⁻ y in D ×ˢ Ioo b (b+δ),
        ENNReal.ofReal ((u y-v y)^2)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c))
      (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ≥0∞)) := by
    rcases hDomain with hDb | hUniv
    · exact (PParabolic.Regularity.Internal.Necessity.initialTrace_and_zero_trace_sections_sub
        hbc u v Gu Gv hu hv htrace hzero).1
    · subst D
      exact forcedDifference_initial_average hbc u v Gu Gv hu hv htrace
  obtain ⟨C, hCpos, hBounded, hWhole⟩ :=
    PParabolic.forcedDifference_gradient_bound hn p
  have hmassZero :
      (∫⁻ y, ENNReal.ofReal (u y-v y)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c) = 0 := by
    rcases hDomain with hDb | hUniv
    · have hIface := (PParabolic.Regularity.Internal.Necessity.initialTrace_and_zero_trace_sections_sub
          hbc u v Gu Gv hu hv htrace hzero).2 hDb
      have hresult := hBounded hD hDb hbc u v Gu Gv hu hv hL2 hIface
        hpositive f hf hf0 hequation hp hinitial
      have hmass :
          (∫⁻ y, ENNReal.ofReal (u y-v y)
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c) ≤
            ENNReal.ofReal (c-b) * M := by
        simpa [M, μ] using hresult.2.1
      apply le_antisymm
      · calc
          _ ≤ ENNReal.ofReal (c-b) * M := hmass
          _ = 0 := by simp [hMzero]
      · exact bot_le
    · subst D
      rcases hbound with ⟨B, hB⟩
      have hUb : ∃ B : ℝ, ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
          (Set.univ : Set (PParabolic.Space n)) b c, |u y| ≤ B :=
        ⟨B, hB.mono fun _ hy => hy.1⟩
      have hVb : ∃ B : ℝ, ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
          (Set.univ : Set (PParabolic.Space n)) b c, |v y| ≤ B :=
        ⟨B, hB.mono fun _ hy => hy.2⟩
      have hresult := hWhole u v Gu Gv hu hv (by simpa using hL2) hUb hVb hpositive f hf hf0
        hequation hp hbc hinitial
      have hmass :
          (∫⁻ y, ENNReal.ofReal (u y-v y)
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
              (Set.univ : Set (PParabolic.Space n)) b c) ≤
            ENNReal.ofReal (c-b) * M := by
        simpa [M, μ] using hresult.2.1
      apply le_antisymm
      · calc
          _ ≤ ENNReal.ofReal (c-b) * M := hmass
          _ = 0 := by simp [hMzero]
      · exact bot_le
  have hwsm : AEStronglyMeasurable (fun y => u y-v y) μ :=
    hu.value_memLp.aestronglyMeasurable.sub hv.value_memLp.aestronglyMeasurable
  have hnormMeas : AEMeasurable (fun y => ‖u y-v y‖ₑ) μ := hwsm.enorm
  have hnormAE : (fun y => ‖u y-v y‖ₑ) =ᵐ[μ]
      (fun y => ENNReal.ofReal (u y-v y)) := by
    filter_upwards [hpositive] with y hy
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg hy]
  have hnormIntegral : (∫⁻ y, ‖u y-v y‖ₑ ∂μ) = 0 := by
    calc
      (∫⁻ y, ‖u y-v y‖ₑ ∂μ) =
          ∫⁻ y, ENNReal.ofReal (u y-v y) ∂μ := lintegral_congr_ae hnormAE
      _ = 0 := by simpa [μ] using hmassZero
  have hnormZero : (fun y => ‖u y-v y‖ₑ) =ᵐ[μ] 0 :=
    (lintegral_eq_zero_iff' hnormMeas).mp hnormIntegral
  have hvalueZero : ∀ᵐ y ∂μ, u y-v y = 0 := by
    filter_upwards [hnormZero] with y hy
    exact enorm_eq_zero.mp hy
  have hlocal : ∀ᵐ y ∂μ, u y-v y = 0 → Gu y-Gv y = 0 := by
    rcases hDomain with hDb | hUniv
    · have hdiff : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b c
          (fun y => u y - v y) (fun y => Gu y - Gv y) :=
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.sub_value_gradient
          hD hDb hu hv
      exact PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.gradient_zero_on_level
        hdiff hD hDb 0
    · subst D
      exact PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.gradient_sub_eq_zero_of_value_sub_eq_zero_univ
        u v Gu Gv hu hv
  filter_upwards [hvalueZero, hlocal] with y hy hgrad
  exact sub_eq_zero.mp (hgrad hy)

end PParabolic.Regularity.Internal.Necessity
