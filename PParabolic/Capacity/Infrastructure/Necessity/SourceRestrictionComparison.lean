/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.Capacity.WholeSpace.WholeSpaceSourceRestriction
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section

open MeasureTheory Set Wiener.Evolution Wiener.LocalEnergy.Weak
open Wiener.Replacement Wiener.LocalEnergy.Weak.Trace
open scoped ENNReal Topology

namespace Wiener.Necessity

theorem _root_.PParabolic.Capacity.Necessity.restriction_exponent_lower
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpStanding :
      PParabolic.IsWienerExponent n p) :
    PParabolic.IsEnergyExponent n p := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num) hn)
  have hd₁ : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hd₂ : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  rcases hpStanding with ⟨hp, _⟩ | hp
  · have hfrac :
      2 * (n : ℝ) / ((n : ℝ) + 2) < 2 * (n : ℝ) / ((n : ℝ) + 1) := by
      rw [div_lt_div_iff₀ hd₂ hd₁]
      nlinarith [hnpos]
    exact hfrac.trans hp
  · have hfrac : 2 * (n : ℝ) / ((n : ℝ) + 2) < 2 := by
      rw [div_lt_iff₀ hd₂]
      nlinarith [hnpos]
    exact hfrac.trans hp

/-- The bounded-source comparison for the restriction of the original energy
solution. Its forcing identity and sign hold, and the same zero-data path
lies below the original path through time c. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.nproof_source_restriction_positive_part_comparison_source
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpStanding :
      (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R₀ R b₀ b c T₀ M a : ℝ) (hR : 0 < R)
    (hRclosure : closure (PParabolic.euclideanBall (n := n) R) ⊆ PParabolic.euclideanBall R₀)
    (hb₀b : b₀ < b) (hbc : b < c) (hcT₀ : c < T₀) (hM : 0 ≤ M)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (hKQ : K ⊆ {y | y.1 ∈ PParabolic.euclideanBall R ∧ b < y.2 ∧ y.2 < c})
    (f : PParabolic.Space n × ℝ → ℝ) (hfm : Measurable f)
    (hf : ∀ᵐ y ∂(volume.prod volume),
      y ∈ PParabolic.euclideanBall R₀ ×ˢ Ioo b₀ T₀ → 0 ≤ f y ∧ f y ≤ M)
    (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R₀) b₀ T₀)
    (z : PParabolic.FunctionSpaces.Evolution.Time b₀ T₀ → PParabolic.Sobolev p (PParabolic.Analysis.isOpen_euclideanBall R₀))
    (d : PParabolic.FunctionSpaces.Evolution.Time b₀ T₀ → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p (PParabolic.Analysis.isOpen_euclideanBall R₀)
      (PParabolic.Analysis.isBounded_euclideanBall R₀))
    (hP : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p (PParabolic.Analysis.isOpen_euclideanBall R₀)
      (PParabolic.Analysis.isBounded_euclideanBall R₀) (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hpStanding) P z d)
    (he : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p (PParabolic.Analysis.isOpen_euclideanBall R₀)
      (PParabolic.Analysis.isBounded_euclideanBall R₀) (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hpStanding)
      (fun y => f (y.1,y.2.val)) z d)
    (hbound : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b₀ T₀,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R₀),
        0 ≤ P.interior t x ∧ P.interior t x ≤ a) :
    let Q := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b c
    PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f = K.indicator f ∧
      (∀ᵐ y ∂volume.restrict Q,
        PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f y - f y ≤ 0) ∧
      ∃ bK : ℝ, b < bK ∧ bK < c ∧ (∀ y ∈ K, bK < y.2 ∧ y.2 < c) ∧
      ∃ vS : ∀ S : ℝ, c < S → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b S,
        (∀ S hS, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall R) (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hpStanding)
          (hbc.trans hS) 0
          (fun x t _ => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f (x,t.val)) (vS S hS)) ∧
        (∀ S₁ hS₁ S₂ hS₂ (t : ℝ) (htb : b ≤ t)
          (ht₁ : t ≤ S₁) (ht₂ : t ≤ S₂),
          vS S₁ hS₁ ⟨t,htb,ht₁⟩ = vS S₂ hS₂ ⟨t,htb,ht₂⟩) ∧
        (∃ v : ∀ t : ℝ, b ≤ t → PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall R),
          (∀ S hS, (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime b S => v t.val t.property.1) = vS S hS) ∧
          (∀ t hbt, t < bK → v t hbt = 0)) ∧
        (∀ S hS, ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b c,
          ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
            0 ≤ vS S hS (PParabolic.Existence.Internal.Evolution.horizonClosedTimeInclusion hS.le t) x ∧
            vS S hS (PParabolic.Existence.Internal.Evolution.horizonClosedTimeInclusion hS.le t) x ≤
              PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath (subset_closure.trans hRclosure)
                (PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath P hb₀b.le hcT₀.le) t x ∧
            PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath (subset_closure.trans hRclosure)
              (PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath P hb₀b.le hcT₀.le) t x ≤ a) := by
  classical
  dsimp only
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c
  have hQopen : IsOpen Q := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
  have hOuter : Q ⊆ PParabolic.euclideanBall R₀ ×ˢ Ioo b₀ T₀ := by
    intro y hy
    change y.1 ∈ PParabolic.euclideanBall R ∧ y.2 ∈ Ioo b c at hy
    exact ⟨hRclosure (subset_closure hy.1),
      ⟨hb₀b.trans hy.2.1, hy.2.2.trans hcT₀⟩⟩
  have hfQ : ∀ᵐ y ∂volume.restrict Q, 0 ≤ f y := by
    apply (ae_restrict_iff' hQopen.measurableSet).2
    filter_upwards [hf] with y hy
    intro hyQ
    exact (hy (hOuter hyQ)).1
  have hFsign : ∀ᵐ y ∂volume.restrict Q,
      PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f y - f y ≤ 0 := by
    filter_upwards [hfQ] with y hy
    by_cases hyK : y ∈ K
    · simp [PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity, hyK]
    · simp [PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity, hyK]
      linarith
  have hpSource := PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hpStanding
  obtain ⟨bK,hbbK,hbKc,hmargin,vS,hfamily,hcompat,hcommon,hcomparison,_hempty⟩ :=
    PParabolic.Capacity.Internal.Necessity.source_restriction_on_original_outer_cylinder hn p hpSource R₀ R b₀ b c T₀ M a
      hR hRclosure hb₀b hbc hcT₀ hM K hK hKQ f hfm hf P z d hP he hbound
  refine ⟨rfl,hFsign,bK,hbbK,hbKc,hmargin,vS,?_,hcompat,hcommon,?_⟩
  · intro S hS
    exact (hfamily S hS).2
  · exact hcomparison

end Wiener.Necessity

namespace Wiener.Necessity
open Wiener.BoundaryTrace

/-- Assuming `hP`, `he`, and `hbound`, there is a zero-data solution on the
smaller ball with its evolution profile. The Dirichlet profile of the positive
part agrees with the positive part of the restricted solution path. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.nproof_source_restriction_trace_use_site_source
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpStanding :
      (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R₀ R b₀ b c T₀ M a : ℝ) (hR : 0 < R)
    (hRclosure : closure (PParabolic.euclideanBall (n := n) R) ⊆ PParabolic.euclideanBall R₀)
    (hb₀b : b₀ < b) (hbc : b < c) (hcT₀ : c < T₀) (hM : 0 ≤ M)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (hKQ : K ⊆ {y | y.1 ∈ PParabolic.euclideanBall R ∧ b < y.2 ∧ y.2 < c})
    (f : PParabolic.Space n × ℝ → ℝ) (hfm : Measurable f)
    (hf : ∀ᵐ y ∂(volume.prod volume),
      y ∈ PParabolic.euclideanBall R₀ ×ˢ Ioo b₀ T₀ → 0 ≤ f y ∧ f y ≤ M)
    (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R₀) b₀ T₀)
    (z : PParabolic.FunctionSpaces.Evolution.Time b₀ T₀ → PParabolic.Sobolev p (PParabolic.Analysis.isOpen_euclideanBall R₀))
    (d : PParabolic.FunctionSpaces.Evolution.Time b₀ T₀ → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p (PParabolic.Analysis.isOpen_euclideanBall R₀)
      (PParabolic.Analysis.isBounded_euclideanBall R₀))
    (hP : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p (PParabolic.Analysis.isOpen_euclideanBall R₀)
      (PParabolic.Analysis.isBounded_euclideanBall R₀) (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hpStanding) P z d)
    (he : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p (PParabolic.Analysis.isOpen_euclideanBall R₀)
      (PParabolic.Analysis.isBounded_euclideanBall R₀) (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hpStanding)
      (fun y => f (y.1,y.2.val)) z d)
    (hbound : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b₀ T₀,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R₀),
        0 ≤ P.interior t x ∧ P.interior t x ≤ a) :
    let uPath : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b c :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath (subset_closure.trans hRclosure)
        (PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath P hb₀b.le hcT₀.le)
    ∃ v : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b c,
    ∃ zvdir : PParabolic.FunctionSpaces.Evolution.Time b c → PParabolic.FunctionSpaces.DirichletSpace hn p
      (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R),
    ∃ dv : PParabolic.FunctionSpaces.Evolution.Time b c → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p
      (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R),
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hpStanding)
        hbc 0 (fun x t _ => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f (x,t.val)) v ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hpStanding)
        (fun x t _ => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f (x,t.val)) v zvdir dv ∧
      ∃ bK : ℝ, b < bK ∧ bK < c ∧ (∀ y ∈ K, bK < y.2 ∧ y.2 < c) ∧
        (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b c, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
          0 ≤ v t x ∧ v t x ≤ uPath t x ∧ uPath t x ≤ a) ∧
        (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b c, t.val < bK → v t = 0) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b c, ∀ᵐ ξ ∂PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure (PParabolic.euclideanBall R),
        0 ≤ PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall R)
          (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR)
          (PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev p
            (PParabolic.Analysis.isOpen_euclideanBall R₀) (PParabolic.Analysis.isOpen_euclideanBall R)
            (subset_closure.trans hRclosure)
            (z (PParabolic.Equation.LocalEnergy.Weak.Trace.timeWindowInclusion hb₀b.le hcT₀.le t))) ξ) ∧
      ∃ w : PParabolic.FunctionSpaces.Evolution.Time b c → PParabolic.FunctionSpaces.DirichletSpace hn p
        (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R),
        MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b c) ∧
        (∀ t : PParabolic.FunctionSpaces.Evolution.Time b c,
          PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p (PParabolic.Analysis.isOpen_euclideanBall R)
            (PParabolic.Analysis.isBounded_euclideanBall R)
            (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR)
            (PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (w t)) = 0) ∧
        ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b c, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
          (w t).scalarLp x = max
            (v.interior t x - uPath.interior t x) 0 := by
  classical
  dsimp only
  let hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val :=
    PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hpStanding
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall (n := n) R₀
  let U : Set (PParabolic.Space n) := PParabolic.euclideanBall (n := n) R
  let hUD : U ⊆ D := subset_closure.trans hRclosure
  let Pwindow : PParabolic.FunctionSpaces.Evolution.HPath D b c := PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath P hb₀b.le hcT₀.le
  let zwindow : PParabolic.FunctionSpaces.Evolution.Time b c → PParabolic.Sobolev p (PParabolic.Analysis.isOpen_euclideanBall R₀) :=
    fun t => z (PParabolic.Equation.LocalEnergy.Weak.Trace.timeWindowInclusion hb₀b.le hcT₀.le t)
  let dwindow : PParabolic.FunctionSpaces.Evolution.Time b c → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p (PParabolic.Analysis.isOpen_euclideanBall R₀) (PParabolic.Analysis.isBounded_euclideanBall R₀) :=
    fun t => d (PParabolic.Equation.LocalEnergy.Weak.Trace.timeWindowInclusion hb₀b.le hcT₀.le t)
  have hPwindow : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p (PParabolic.Analysis.isOpen_euclideanBall R₀) (PParabolic.Analysis.isBounded_euclideanBall R₀) hp
      Pwindow zwindow dwindow := hP.restrictWindow hb₀b.le hcT₀.le
  have hewindow : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p (PParabolic.Analysis.isOpen_euclideanBall R₀) (PParabolic.Analysis.isBounded_euclideanBall R₀) hp
      (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b c => f (y.1,y.2.val)) zwindow dwindow :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.quasiMeasurePreserving_timeWindowInclusion hb₀b.le hcT₀.le).ae he
  have hRestricted := PParabolic.Capacity.Internal.LocalEnergy.Singular.Comparison.restrict_forced_witness
    (D := D) (U := U) (hoD := PParabolic.Analysis.isOpen_euclideanBall R₀)
    (hbD := PParabolic.Analysis.isBounded_euclideanBall R₀) (hoU := PParabolic.Analysis.isOpen_euclideanBall R)
    (hbU := PParabolic.Analysis.isBounded_euclideanBall R) (b := b) (T := c) hp hUD
    hPwindow hewindow
  let uPath : PParabolic.FunctionSpaces.Evolution.HPath U b c := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath hUD Pwindow
  let zu : PParabolic.FunctionSpaces.Evolution.Time b c → PParabolic.Sobolev p (PParabolic.Analysis.isOpen_euclideanBall R) :=
    fun t => PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev p
      (PParabolic.Analysis.isOpen_euclideanBall R₀) (PParabolic.Analysis.isOpen_euclideanBall R) hUD (zwindow t)
  let du : PParabolic.FunctionSpaces.Evolution.Time b c → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) :=
    fun t => PParabolic.Regularity.Internal.LocalEnergy.Singular.Comparison.restrictDual hUD (dwindow t)
  have hu : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) hp uPath zu du :=
    hRestricted.1
  have hPall := P.interval_of_ae (hb₀b.trans (hbc.trans hcT₀))
    (PParabolic.Analysis.isBounded_euclideanBall (n := n) R₀) a hbound
  have huPos : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b c, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U, 0 ≤ uPath t x := by
    intro t
    filter_upwards [ae_mono (Measure.restrict_mono hUD le_rfl)
      (hPall (PParabolic.Equation.LocalEnergy.Weak.Trace.closedWindowInclusion hb₀b.le hcT₀.le t)),
      PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue_ae hUD (Pwindow t)] with x hx heq
    exact hx.1.trans_eq heq.symm
  have huProfile : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b c,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U, 0 ≤ (zu t).val.fst x := by
    filter_upwards [hu.2.2.1] with t hrep
    filter_upwards [huPos (PParabolic.FunctionSpaces.Evolution.Time.toClosed t), hrep] with x hx heq
    exact heq.symm ▸ hx
  have hSource := PParabolic.Capacity.Internal.Necessity.source_restriction_on_original_outer_cylinder hn p hp
    R₀ R b₀ b c T₀ M a hR hRclosure hb₀b hbc hcT₀ hM K hK hKQ f hfm hf
    P z d hP he hbound
  obtain ⟨bK, hbbK, hbKc, hKmargin, vS, hfamily, _hcompat, hcommon,
      hcompare, _hempty⟩ := hSource
  let S := c + 1
  have hcS : c < S := by dsimp [S]; linarith
  have hSc : c ≤ S := le_of_lt hcS
  let v : PParabolic.FunctionSpaces.Evolution.HPath U b c := (vS S hcS).restrictHorizon hSc
  have hv : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp hbc 0
      (fun x t _ => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f (x,t.val)) v := by
    simpa only [v, PParabolic.Existence.Evolution.horizonTimeInclusion] using (hfamily S hcS).2.restrictHorizon hbc hSc
  rcases hv with ⟨hvinitial, zvdir, dv, hV⟩
  have hvsol : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp hbc 0
      (fun x t _ => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f (x,t.val)) v :=
    ⟨hvinitial, zvdir, dv, hV⟩
  have hvcompare : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b c,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U,
        0 ≤ v t x ∧ v t x ≤ uPath t x ∧ uPath t x ≤ a := by
    intro t
    change ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U,
      0 ≤ vS S hcS (PParabolic.Existence.Internal.Evolution.horizonClosedTimeInclusion hSc t) x ∧
        vS S hcS (PParabolic.Existence.Internal.Evolution.horizonClosedTimeInclusion hSc t) x ≤
          PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath hUD Pwindow t x ∧
        PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath hUD Pwindow t x ≤ a
    exact hcompare S hcS t
  rcases hcommon with ⟨vCommon, hcommonEq, hcommonZero⟩
  have hvzero : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b c, t.val < bK → v t = 0 := by
    intro t ht
    have hpathEq := congrFun (hcommonEq S hcS) (PParabolic.Existence.Internal.Evolution.horizonClosedTimeInclusion hSc t)
    calc
      v t = vCommon t.val t.property.1 := by
        change vS S hcS (PParabolic.Existence.Internal.Evolution.horizonClosedTimeInclusion hSc t) =
          vCommon t.val t.property.1
        exact hpathEq.symm
      _ = 0 := hcommonZero t.val t.property.1 ht
  let zv : PParabolic.FunctionSpaces.Evolution.Time b c → PParabolic.Sobolev p (PParabolic.Analysis.isOpen_euclideanBall R) :=
    fun t => PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (zvdir t)
  have hvFull := hV.toFullEnergyWitness hp
  have htraceU : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b c,
      ∀ᵐ ξ ∂PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure U,
        0 ≤ PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
          (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR)
          (zu t) ξ := by
    filter_upwards [huProfile] with t hprofile
    exact PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace_nonneg hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR) (zu t) hprofile
  have htraceVzero (t : PParabolic.FunctionSpaces.Evolution.Time b c) :
      PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
        (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR)
        (PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (zvdir t)) = 0 := by
    have hmem : PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (zvdir t) ∈
        PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p (PParabolic.Analysis.isOpen_euclideanBall R) := by
      change (zvdir t).toClass.val ∈ PParabolic.FunctionSpaces.zeroTraceGraph p (PParabolic.Analysis.isOpen_euclideanBall R)
      exact (zvdir t).toClass.property
    have hker : PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (zvdir t) ∈
        (PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
          (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR)).ker := by
      rw [PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace_ker]
      exact hmem
    exact LinearMap.mem_ker.mp hker
  have htraceVae (t : PParabolic.FunctionSpaces.Evolution.Time b c) :
      (PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
        (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR)
        (PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (zvdir t)) : PParabolic.HilbertVec n → ℝ) =ᵐ[
          PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure U] fun _ => 0 := by
    have hfun := congrArg (fun q : Lp ℝ p.q (PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure U) =>
      (q : PParabolic.HilbertVec n → ℝ)) (htraceVzero t)
    exact (Filter.EventuallyEq.of_eq hfun).trans
      (Lp.coeFn_zero ℝ p.q (PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure U))
  have htraceOrder : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b c,
      ∀ᵐ ξ ∂PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure U,
        PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
          (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR)
          (PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (zvdir t)) ξ ≤
        PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
          (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR) (zu t) ξ := by
    filter_upwards [huProfile] with t hprofile
    have htrU := PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace_nonneg hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR) (zu t) hprofile
    filter_upwards [htrU, htraceVae t] with ξ hξ hzero
    rw [hzero]
    exact hξ
  have htraceOrder0 : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b c,
      ∀ᵐ ξ ∂PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure U,
        PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
          (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR)
          (PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (zvdir t)) ξ ≤
        PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR)
          (zu t) ξ + 0 := by
    simpa only [add_zero] using htraceOrder
  obtain ⟨w, hw, hwchar, _⟩ :=
    PParabolic.Equation.Internal.Replacement.exists_ordered_trace_positivePart_profile hn p U
      (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
      (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR)
      b c 0 (fun t => PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (zvdir t)) zu
      hvFull.1 hu.1
      htraceOrder0
  have hwTraceZero (t : PParabolic.FunctionSpaces.Evolution.Time b c) :
      PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
        (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR)
        (PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (w t)) = 0 := by
    have hmem : PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (w t) ∈
        PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p (PParabolic.Analysis.isOpen_euclideanBall R) := by
      change (w t).toClass.val ∈ PParabolic.FunctionSpaces.zeroTraceGraph p (PParabolic.Analysis.isOpen_euclideanBall R)
      exact (w t).toClass.property
    have hker : PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (w t) ∈
        (PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
          (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR)).ker := by
      rw [PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace_ker]
      exact hmem
    exact LinearMap.mem_ker.mp hker
  have hvScalar : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b c,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U, (zvdir t).scalarLp x = v.interior t x := by
    filter_upwards [hvFull.2.2.1] with t hprofile
    filter_upwards [hprofile] with x hprofilex
    simpa only [zv, PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap_fst] using hprofilex
  have hwActual : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b c,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U,
        (w t).scalarLp x = max (v.interior t x - uPath.interior t x) 0 := by
    filter_upwards [hwchar, hvScalar, hu.2.2.1] with t hchar hvpath hupath
    filter_upwards [hchar, hvpath, hupath] with x hcharx hvx hux
    simpa [hvx, hux] using hcharx.1
  refine ⟨v, zvdir, dv, hvsol, hV, bK, hbbK, hbKc, hKmargin,
    hvcompare, hvzero, ?_, ?_⟩
  · simpa only [D, U, zu, zwindow, hUD, PParabolic.Equation.LocalEnergy.Weak.Trace.timeWindowInclusion] using htraceU
  · refine ⟨w, hw, hwTraceZero, ?_⟩
    simpa only [U, uPath, Pwindow, hUD, PParabolic.Equation.LocalEnergy.Weak.Trace.timeWindowInclusion] using hwActual

end Wiener.Necessity
