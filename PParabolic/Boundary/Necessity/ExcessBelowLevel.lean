/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.ExcessL1ContractionWhole
public import PParabolic.Regularity.Singular.Necessity.ExcessComparison
public import PParabolic.Boundary.Necessity.FullExcessComparison
public import PParabolic.Existence.CauchyDirichlet.HomogeneousOrder
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section

noncomputable section
namespace Wiener.Necessity
open MeasureTheory Filter
open scoped ENNReal Topology
open Wiener.Evolution Wiener.BoundaryTrace

/-- The terminal smoothing comparison and the original-data contraction use
one and the same full-energy comparison path. The resulting smaller-ball
excess is bounded by the original source mass. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.excess_below_level_from_original_data
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val) (hp2 : p.val < 2)
    (theta : ℝ) (htheta0 : 0 < theta) (htheta1 : theta < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R b S c H : ℝ) (hR : 0 < R) (hS : 0 < S)
      (_hc : 0 ≤ c) (_hcH : c < H) (u0 : PParabolic.Space n → ℝ)
      (_hu0 : MemLp u0 2 (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)))
      (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) R) b (b+S))
      (zu : PParabolic.FunctionSpaces.Evolution.Time b (b+S) → PParabolic.Sobolev p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R))
      (du : PParabolic.FunctionSpaces.Evolution.Time b (b+S) → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R)
        (PParabolic.Analysis.isBounded_euclideanBall (n := n) R))
      (f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b (b+S) → ℝ)
      (_henergy : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R)
        (PParabolic.Analysis.isBounded_euclideanBall (n := n) R)
        (show 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val from by
          have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
          have hd1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          have hd2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
          have hcmp : 2 * (n : ℝ) / ((n : ℝ) + 2) <
              2 * (n : ℝ) / ((n : ℝ) + 1) :=
            (div_lt_div_iff₀ hd2 hd1).mpr (by nlinarith)
          exact hcmp.trans hp) u zu du)
      (_hequ : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p
        (PParabolic.Analysis.isOpen_euclideanBall (n := n) R)
        (PParabolic.Analysis.isBounded_euclideanBall (n := n) R)
        (show 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val from by
          have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
          have hd1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          have hd2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
          have hcmp : 2 * (n : ℝ) / ((n : ℝ) + 2) <
              2 * (n : ℝ) / ((n : ℝ) + 1) :=
            (div_lt_div_iff₀ hd2 hd1).mpr (by nlinarith)
          exact hcmp.trans hp) f zu du)
      (_hinitial : (u (PParabolic.FunctionSpaces.Evolution.initialTime (lt_add_of_pos_right b hS)) : PParabolic.Space n → ℝ) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)] u0)
      (_hbound : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (b+S),
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R),
          0 ≤ u.interior t x ∧ u.interior t x ≤ H)
      (_hf : Integrable f (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (n := n) R) b (b+S)))
      (_hf0 : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (n := n) R) b (b+S), 0 ≤ f y),
      let hpH : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val := by
        have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        have hd1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hd2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hcmp : 2 * (n : ℝ) / ((n : ℝ) + 2) <
            2 * (n : ℝ) / ((n : ℝ) + 1) :=
          (div_lt_div_iff₀ hd2 hd1).mpr (by nlinarith)
        exact hcmp.trans hp
      let lambda : ℝ := (n : ℝ) * (p.val - 2) + p.val
      let E0 : ℝ := ∫ x in PParabolic.euclideanBall (n := n) R, max (u0 x - c) 0
      let cplus : ℝ := c + C *
        (S ^ (-(n : ℝ) / lambda) * E0 ^ (p.val / lambda) +
          (S / R ^ p.val) ^ (1 / (2 - p.val)))
      ∃ (v : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) R) b (b+S))
        (zv : PParabolic.FunctionSpaces.Evolution.Time b (b+S) → PParabolic.Sobolev p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R))
        (dv : PParabolic.FunctionSpaces.Evolution.Time b (b+S) → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R)
          (PParabolic.Analysis.isBounded_euclideanBall (n := n) R)),
        PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R)
          (PParabolic.Analysis.isBounded_euclideanBall (n := n) R) hpH v zv dv ∧
        (∃ k : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) R) b (b+S),
          PParabolic.FunctionSpaces.Internal.Legacy.Evolution.HasLateralAgreement hn p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R)
            (PParabolic.Analysis.isBounded_euclideanBall (n := n) R) hpH v k ∧
          (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+S),
            ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R), k t x = H) ∧
          (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (b+S),
            ∀ᵐ ξ ∂PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure (PParabolic.euclideanBall (n := n) R),
              PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R)
                (PParabolic.Analysis.isBounded_euclideanBall (n := n) R)
                (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR)
                (zv t) ξ = H) ∧
          (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+S),
            ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R), c ≤ v t x ∧ v t x ≤ H) ∧
          (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R),
            v (PParabolic.FunctionSpaces.Evolution.initialTime (lt_add_of_pos_right b hS)) x = max (u0 x) c)) ∧
        PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p
          (PParabolic.Analysis.isOpen_euclideanBall (n := n) R)
          (PParabolic.Analysis.isBounded_euclideanBall (n := n) R) hpH
          (fun _ : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b (b+S) => 0) zv dv ∧
        (∫ x, max (((u-v : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) R) b (b+S))
          (PParabolic.FunctionSpaces.Evolution.terminalTime (lt_add_of_pos_right b hS))) x) 0
          ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)) ≤
          ∫ y, f y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (n := n) R) b (b+S) ∧
        (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (theta*R)),
          v (PParabolic.FunctionSpaces.Evolution.terminalTime (lt_add_of_pos_right b hS)) x ≤ cplus) ∧
        (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (theta*R)),
          max (u (PParabolic.FunctionSpaces.Evolution.terminalTime (lt_add_of_pos_right b hS)) x - cplus) 0 ≤
            max (((u-v : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) R) b (b+S))
              (PParabolic.FunctionSpaces.Evolution.terminalTime (lt_add_of_pos_right b hS))) x) 0) ∧
        (∫ x, max (u (PParabolic.FunctionSpaces.Evolution.terminalTime (lt_add_of_pos_right b hS)) x-cplus) 0
          ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (theta*R))) ≤
          ∫ y, f y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (n := n) R) b (b+S) := by
  obtain ⟨C, hC, htermAll⟩ := PParabolic.Regularity.Internal.Necessity.exists_excess_comparison_terminal_bound
    n hn p hp hp2 theta htheta0 htheta1
  refine ⟨C, hC, ?_⟩
  intro R b S c H hR hS hc hcH u0 hu0 u zu du f henergy hequ hinitial hbound hf hf0
  dsimp only
  let hbt : b < b+S := lt_add_of_pos_right b hS
  have hpH : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val := by
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hd1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hd2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hcmp : 2 * (n : ℝ) / ((n : ℝ) + 2) <
        2 * (n : ℝ) / ((n : ℝ) + 1) :=
      (div_lt_div_iff₀ hd2 hd1).mpr (by nlinarith)
    exact hcmp.trans hp
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall (n := n) R
  let lambda : ℝ := (n : ℝ) * (p.val - 2) + p.val
  let E0 : ℝ := ∫ x in PParabolic.euclideanBall (n := n) R, max (u0 x-c) 0
  let cplus : ℝ := c + C *
    (S ^ (-(n : ℝ) / lambda) * E0 ^ (p.val / lambda) +
      (S / R ^ p.val) ^ (1 / (2-p.val)))
  have huInterval := PParabolic.FunctionSpaces.Evolution.HPath.interval_of_ae hbt (PParabolic.Analysis.isBounded_euclideanBall (n := n) R)
    u H hbound
  have hu0Bound : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ u0 x ∧ u0 x ≤ H := by
    filter_upwards [huInterval (PParabolic.FunctionSpaces.Evolution.initialTime hbt), hinitial] with x hx htrace
    constructor
    · rw [← htrace]
      exact hx.1
    · rw [← htrace]
      exact hx.2
  have hmain := PParabolic.Boundary.Internal.Necessity.excess_l1_contraction_whole_original_data n hn p hp hp2 R hR b
    (b+S) hbt c H hc hcH u0 hu0 u zu du f henergy hequ hinitial hbound hf hf0
  dsimp only at hmain
  rcases hmain with ⟨⟨v,zv,dv,hvEnergy,hcomparison,_hUrange,_horder,_hinitPos,
    _hpositiveFull,_hweak,_hdifferenceEq,hvEquation,hcontractPackage⟩,_hprimitiveLimit⟩
  rcases hcontractPackage with ⟨_hpositive,_htestsAndBounds⟩
  rcases _htestsAndBounds with ⟨_htestPackage,hboundsAndFinal⟩
  rcases hboundsAndFinal with ⟨_hsourceProfile,hcontract⟩
  have htermSource := htermAll R b S c H hR hS hc hcH u0 hu0 hu0Bound
  dsimp only at htermSource
  rcases htermSource with ⟨z0T,hz0T,zT,hsolT,_hmass,htermParts⟩
  rcases htermParts with ⟨htermZ,_hcontinuousRepresentative⟩
  have hfullA := PParabolic.Boundary.Internal.Necessity.exists_full_constant_lateral_excess_comparison n hn p hp hp2
    R hR b (b+S) hbt c H hc hcH u0 hu0 hu0Bound
  dsimp only at hfullA
  rcases hfullA with ⟨z0A,hz0A,zA,hsolA,_hzRange,_hzInitial,_hzBounds,
    ⟨vA,kA,wA,dA,hpathsA,hfullA,hLatA,hpdeA,_hRangeA,hInitA⟩⟩
  have hq : z0T = z0A := Lp.ext (hz0T.trans hz0A.symm)
  have hzeroReaction : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction
      (D := D) (b := b) (T := b+S) (M := 0) (fun _ _ _ => 0) := by
    refine ⟨⟨fun _ => measurable_const.nullMeasurable,
      Filter.Eventually.of_forall fun _ => continuous_const⟩,
      Filter.Eventually.of_forall fun _ => ⟨fun _ => by simp only [abs_zero, le_rfl],
        antitone_const⟩⟩
  rw [← hq] at hsolA
  have hzEq : zT = zA := PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution.eq hpH hbt hzeroReaction hsolT hsolA
  rcases hcomparison with ⟨kB,hLatB,hkB,htraceB,hRangeB,hInitB⟩
  have hkEq : kB = kA := by
    apply ContinuousMap.ext
    intro t
    apply Lp.ext
    filter_upwards [hkB t,hpathsA t] with x hxB hxA
    exact hxB.trans hxA.1.symm
  have hLatBA : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.HasLateralAgreement hn p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R)
      (PParabolic.Analysis.isBounded_euclideanBall (n := n) R) hpH v vA := by
    rcases hLatB with ⟨wB,hwB,hWB⟩
    rcases hLatA with ⟨wA',hwA,hWA⟩
    refine ⟨fun t => wB t-wA' t,hwB.sub hwA,?_⟩
    filter_upwards [hWB,hWA] with t htB htA
    rw [PParabolic.FunctionSpaces.DirichletSpace.toValueLp_sub,htB,htA,hkEq]
    abel
  have hLatAB : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.HasLateralAgreement hn p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R)
      (PParabolic.Analysis.isBounded_euclideanBall (n := n) R) hpH vA v := by
    rcases hLatA with ⟨wA',hwA,hWA⟩
    rcases hLatB with ⟨wB,hwB,hWB⟩
    refine ⟨fun t => wA' t-wB t,hwA.sub hwB,?_⟩
    filter_upwards [hWA,hWB] with t htA htB
    rw [PParabolic.FunctionSpaces.DirichletSpace.toValueLp_sub,htA,htB,hkEq]
    abel
  have hEquationA : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p
      (PParabolic.Analysis.isOpen_euclideanBall (n := n) R) (PParabolic.Analysis.isBounded_euclideanBall (n := n) R)
      hpH (fun _ : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b (b+S) => 0) wA dA := by
    filter_upwards [hpdeA] with t ht
    intro φ
    simpa using ht φ
  have hzeroSource : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (n := n) R) b (b+S),
      0 ≤ (fun _ : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b (b+S) => (0 : ℝ)) y :=
    Filter.Eventually.of_forall fun _ => le_rfl
  have hBA := PParabolic.Existence.Internal.Replacement.full_energy_homogeneous_le_forced_of_initial_le
    hpH hbt hvEnergy hfullA hvEquation hEquationA hzeroSource hLatBA
    (by
      filter_upwards [hInitB,hInitA] with x hB hA
      rw [hB,hA])
  have hAB := PParabolic.Existence.Internal.Replacement.full_energy_homogeneous_le_forced_of_initial_le
    hpH hbt hfullA hvEnergy hEquationA hvEquation hzeroSource hLatAB
    (by
      filter_upwards [hInitA,hInitB] with x hA hB
      rw [hA,hB])
  have hsmall : PParabolic.euclideanBall (n := n) (theta*R) ⊆ PParabolic.euclideanBall (n := n) R := by
    intro x hx
    have hthetaR : theta*R < R := by
      calc
        theta*R < 1*R := mul_lt_mul_of_pos_right htheta1 hR
        _ = R := one_mul R
    exact hx.trans hthetaR
  let μsmall := PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (theta*R))
  let μbig := PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)
  have hsmallMeasure : μsmall ≤ μbig := Measure.restrict_mono hsmall le_rfl
  have hEqSmall : ∀ᵐ x ∂μsmall,
      v (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) x = vA (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) x := by
    filter_upwards [
      ae_mono (Measure.restrict_mono hsmall le_rfl) (hBA (PParabolic.FunctionSpaces.Evolution.terminalTime hbt)),
      ae_mono (Measure.restrict_mono hsmall le_rfl) (hAB (PParabolic.FunctionSpaces.Evolution.terminalTime hbt))]
      with x h₁ h₂
    exact le_antisymm h₁ h₂
  have htermA : ∀ᵐ x ∂μsmall, vA (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) x ≤ cplus := by
    filter_upwards [htermZ,
      ae_mono (Measure.restrict_mono hsmall le_rfl) (hpathsA (PParabolic.FunctionSpaces.Evolution.terminalTime hbt))]
      with x hz hx
    have hEqAt : zA (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) x = zT (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) x := by
      have h := congrArg (fun q : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) R) b (b+S) =>
        q (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) x) hzEq
      exact h.symm
    rw [hx.2, hEqAt]
    exact hz
  have htermB : ∀ᵐ x ∂μsmall, v (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) x ≤ cplus := by
    filter_upwards [htermA,hEqSmall] with x hx hEqx
    rw [hEqx]
    exact hx
  have hPathSub : (u-v : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) R) b (b+S))
      (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) = u (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) - v (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) := by
    rfl
  have hpointwise : ∀ᵐ x ∂μsmall,
      max (u (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) x-cplus) 0 ≤
        max (((u-v : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) R) b (b+S))
          (PParabolic.FunctionSpaces.Evolution.terminalTime hbt)) x) 0 := by
    filter_upwards [htermB,
      ae_mono hsmallMeasure (Lp.coeFn_sub (u (PParabolic.FunctionSpaces.Evolution.terminalTime hbt)) (v (PParabolic.FunctionSpaces.Evolution.terminalTime hbt)))]
      with x hx hsub
    have hsub' : ((u-v : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) R) b (b+S))
        (PParabolic.FunctionSpaces.Evolution.terminalTime hbt)) x = u (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) x-v (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) x := by
      rw [hPathSub]
      exact hsub
    calc
      max (u (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) x-cplus) 0 ≤
          max (u (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) x-v (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) x) 0 :=
        max_le_max_right 0 (sub_le_sub_left hx (u (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) x))
      _ = max (((u-v : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) R) b (b+S))
          (PParabolic.FunctionSpaces.Evolution.terminalTime hbt)) x) 0 := by rw [← hsub']
  let : IsFiniteMeasure μbig :=
    isFiniteMeasure_restrict.mpr (PParabolic.Analysis.isBounded_euclideanBall (n := n) R).measure_lt_top.ne
  let cLp : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) R) := Lp.const 2 μbig cplus
  have hcLp : (cLp : PParabolic.Space n → ℝ) =ᵐ[μbig] (fun _ => cplus) :=
    Lp.coeFn_const 2 μbig cplus
  have hleftAE : (fun x => max (u (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) x-cplus) 0) =ᵐ[μbig]
      (fun x => max ((u (PParabolic.FunctionSpaces.Evolution.terminalTime hbt)-cLp) x) 0) := by
    filter_upwards [Lp.coeFn_sub (u (PParabolic.FunctionSpaces.Evolution.terminalTime hbt)) cLp,hcLp] with x hsub hc
    rw [hsub]
    change max (u (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) x-cplus) 0 =
      max (u (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) x-cLp x) 0
    rw [hc]
  have hleftBig :=
    (PParabolic.Boundary.Internal.Necessity.source_terminal_positive_part_integrable (PParabolic.euclideanBall (n := n) R)
      (u (PParabolic.FunctionSpaces.Evolution.terminalTime hbt)-cLp)).congr hleftAE.symm
  have hrightBig := PParabolic.Boundary.Internal.Necessity.source_terminal_positive_part_integrable
    (PParabolic.euclideanBall (n := n) R)
    ((u-v : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) R) b (b+S)) (PParabolic.FunctionSpaces.Evolution.terminalTime hbt))
  have hleftSmall := hleftBig.mono_measure hsmallMeasure
  have hrightSmall := hrightBig.mono_measure hsmallMeasure
  have hsmallToFull :
      (∫ x, max (((u-v : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) R) b (b+S))
        (PParabolic.FunctionSpaces.Evolution.terminalTime hbt)) x) 0 ∂μsmall) ≤
      ∫ x, max (((u-v : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) R) b (b+S))
        (PParabolic.FunctionSpaces.Evolution.terminalTime hbt)) x) 0 ∂μbig := by
    apply integral_mono_measure hsmallMeasure
      (Eventually.of_forall fun x => le_max_right _ _)
    exact hrightBig
  refine ⟨v,zv,dv,hvEnergy,⟨kB,hLatB,hkB,htraceB,hRangeB,hInitB⟩,
    hvEquation,hcontract,htermB,hpointwise,?_⟩
  calc
    _ ≤ ∫ x, max (((u-v : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) R) b (b+S))
        (PParabolic.FunctionSpaces.Evolution.terminalTime hbt)) x) 0 ∂μsmall :=
      integral_mono_ae hleftSmall hrightSmall hpointwise
    _ ≤ ∫ x, max (((u-v : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) R) b (b+S))
        (PParabolic.FunctionSpaces.Evolution.terminalTime hbt)) x) 0 ∂μbig := hsmallToFull
    _ ≤ ∫ y, f y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (n := n) R) b (b+S) := hcontract

end Wiener.Necessity
end
