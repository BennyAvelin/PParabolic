/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Elliptic.EllipticBoundaryCaps
public import PParabolic.Existence.Reaction.HorizonRestriction
public import PParabolic.GeneralReference.ReferenceDomain

import PParabolic.Analysis.MeasureTheory.ContinuousAEOrder
import PParabolic.Elliptic.Dirichlet.ContinuousPoissonCap
import PParabolic.Elliptic.LocalEnergy.Degenerate.BoundaryControl
import PParabolic.Equation.Evolution.Equation
import PParabolic.Equation.Weak.Basic.MeasureAdapters
import PParabolic.Equation.Weak.Basic.Profiles
import PParabolic.GeneralReference.Obstacle.ExistsPenaltyFamilyDegenerate.InitialStrip
import PParabolic.FunctionSpaces.Sobolev.Dirichlet.SobolevZeroViews
import PParabolic.FunctionSpaces.Sobolev.ZeroTraceLinear
import PParabolic.FunctionSpaces.TimeDependent.AffineTimeDerivative
import PParabolic.Obstacle.Penalty.Existence
import PParabolic.Regularity.Degenerate.ForcedFlux.SignedJoint
import PParabolic.Regularity.Degenerate.ForcedSpatialTransport
import PParabolic.Regularity.Degenerate.InteriorContinuity
import PParabolic.Regularity.LocalEnergy.Weak.AveragedResidual.SourceResidual
import Mathlib.Topology.Compactness.Lindelof

/-! The forced lateral continuity and zero extension for the selected penalty family. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.haveILetI false
noncomputable section
open MeasureTheory Filter Set
open scoped Topology

namespace PParabolic.Internal.TierC.ExistsPenaltyFamilyDegenerate

local instance instForcedLateralContinuityDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

theorem forced_rep_le_cap {n : ℕ}
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b : ℝ)
    (V u : ℕ → PParabolic.Space n × ℝ → ℝ)
    (cap : ℕ → PParabolic.Space n → ℝ)
    (hVcont : ∀ j, ContinuousOn (V j) (D.carrier ×ˢ Ioi b))
    (hVae : ∀ j, V j =ᵐ[volume.restrict (D.carrier ×ˢ Ioi b)] (u j))
    (hcapcont : ∀ j, ContinuousOn (cap j) (closure D.carrier))
    (hcapBound : ∀ j T, b < T →
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
          u j (x, t.val) ≤ cap j x) :
    ∀ j z, z ∈ D.carrier ×ˢ Ioi b → V j z ≤ cap j z.1 := by
  classical
  intro j z hz
  change z.1 ∈ D.carrier ∧ b < z.2 at hz
  let T : ℝ := z.2 + 1
  have hT : b < T := by dsimp [T]; linarith
  let C : Set (PParabolic.Space n × ℝ) := D.carrier ×ˢ Ioo b T
  have hCopen : IsOpen C := D.geometry.1.prod isOpen_Ioo
  have hCsubset : C ⊆ D.carrier ×ˢ Ioi b := by
    intro y hy
    exact ⟨hy.1, hy.2.1⟩
  have hVaeC : V j =ᵐ[volume.restrict C] u j :=
    ae_restrict_of_ae_restrict_of_subset hCsubset (hVae j)
  have hVaeSub : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
      D.carrier b T, V j (y.1, y.2.val) = u j (y.1, y.2.val) := by
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff
      (D := D.carrier) (b := b) (T := T)
      (P := fun y => V j y = u j y)).2
    have hmeasure :
        PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b T =
          volume.restrict C := by
      change (volume.restrict D.carrier).prod (volume.restrict (Ioo b T)) =
        volume.restrict (D.carrier ×ˢ Ioo b T)
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    rw [hmeasure]
    exact hVaeC
  have hVsections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
        V j (x, t.val) = u j (x, t.val) :=
    Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap
        (μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
        (ν := PParabolic.FunctionSpaces.spatialMeasure D.carrier)).quasiMeasurePreserving.ae
          hVaeSub)
  have hgood : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ∀ x ∈ D.carrier, V j (x, t.val) ≤ cap j x := by
    filter_upwards [hVsections, hcapBound j T hT] with t hsection hbound
    have hslice : (fun x => V j (x, t.val)) ≤ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D.carrier] cap j := by
      filter_upwards [hsection, hbound] with x hx hv
      rw [hx]
      exact hv
    have hVslice : ContinuousOn (fun x => V j (x, t.val)) D.carrier := by
      exact (hVcont j).comp (continuousOn_id.prodMk continuousOn_const)
        (fun x hx => ⟨hx, t.property.1⟩)
    exact PParabolic.Analysis.continuousOn_le_of_ae_le_space D.geometry.1 _ _ hVslice
      ((hcapcont j).mono subset_closure) hslice
  letI : Measure.IsOpenPosMeasure
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    Measure.IsOpenPosMeasure.comap (volume : Measure ℝ)
      isOpen_Ioo.isOpenEmbedding_subtypeVal
  let good : Set (PParabolic.FunctionSpaces.Evolution.Time b T) :=
    {t | ∀ x ∈ D.carrier, V j (x, t.val) ≤ cap j x}
  have hgood' : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      t ∈ good := hgood
  have hdense : Dense good := Measure.dense_of_ae hgood'
  let t : PParabolic.FunctionSpaces.Evolution.Time b T :=
    ⟨z.2, hz.2, by dsimp [T]; linarith⟩
  have hx : z.1 ∈ D.carrier := hz.1
  have htimeCont : Continuous (fun s : PParabolic.FunctionSpaces.Evolution.Time b T =>
      V j (z.1, s.val)) := by
    exact (hVcont j).comp_continuous
      (continuous_const.prodMk continuous_subtype_val)
      (fun s => ⟨hx, s.property.1⟩)
  let goodAtX : Set (PParabolic.FunctionSpaces.Evolution.Time b T) :=
    {s | V j (z.1, s.val) ≤ cap j z.1}
  have hgoodSubset : good ⊆ goodAtX := by
    intro s hs
    exact hs z.1 hx
  have hclosed : IsClosed goodAtX :=
    isClosed_Iic.preimage htimeCont
  have hclosure : closure good ⊆ goodAtX :=
    closure_minimal hgoodSubset hclosed
  have hdenseEq : closure good = univ := dense_iff_closure_eq.mp hdense
  have htClosure : t ∈ closure good := by
    rw [hdenseEq]
    simp
  exact hclosure htClosure

theorem forced_rep_zero_initial_strip {n : ℕ}
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b b₀ : ℝ)
    (V u : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hVcont : ∀ j, ContinuousOn (V j) (D.carrier ×ˢ Ioi b))
    (hVae : ∀ j, V j =ᵐ[volume.restrict (D.carrier ×ˢ Ioi b)] (u j))
    (hstrip : ∀ j,
      ∀ᵐ y ∂volume.restrict (D.carrier ×ˢ Ioo b b₀), u j y = 0) :
    ∀ j z, z ∈ D.carrier ×ˢ Ioo b b₀ → V j z = 0 := by
  intro j z hz
  let C : Set (PParabolic.Space n × ℝ) := D.carrier ×ˢ Ioo b b₀
  have hCopen : IsOpen C := D.geometry.1.prod isOpen_Ioo
  have hCsubset : C ⊆ D.carrier ×ˢ Ioi b := by
    intro y hy
    exact ⟨hy.1, hy.2.1⟩
  have hVaeC : V j =ᵐ[volume.restrict C] u j :=
    ae_restrict_of_ae_restrict_of_subset hCsubset (hVae j)
  have hVzero : V j =ᵐ[volume.restrict C] fun _ => 0 := by
    filter_upwards [hVaeC, hstrip j] with y hy hz
    rw [hy, hz]
  have hzero := Measure.eqOn_open_of_ae_eq hVzero hCopen
    ((hVcont j).mono hCsubset) continuousOn_const
  exact hzero hz

/-- In dimension at least two and the degenerate range, for the continuous nonnegative bounded
obstacle and the selected measurable bounded penalty family with continuous interior
representatives, the stationary Poisson caps with zero lateral boundary values give pointwise
bounds and zero lateral limits. -/
theorem forced_lateral_continuity {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (_hpW : PParabolic.IsWienerExponent n p)
    (_hp2 : 2 < p.val) (D : PParabolic.GeneralReference.ReferenceDomain n)
    (b a : ℝ) (_ha : 0 ≤ a) (ψ : PParabolic.Space n × ℝ → ℝ)
    (_hψm : Measurable ψ) (_hψcont : Continuous ψ)
    (_hψbounds : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) (_hψcompact : HasCompactSupport ψ)
    (_hψsupport : tsupport ψ ⊆ D.carrier ×ˢ Ioi b)
    (hp : PParabolic.IsEnergyExponent n p)
    (paths : ∀ _j T, b < T →
      PParabolic.FunctionSpaces.Evolution.HPath D.carrier b T)
    (u : ℕ → PParabolic.Space n × ℝ → ℝ)
    (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (_hpath : ∀ j T (hT : b < T),
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
        D.geometry.1 D.geometry.2.2.1 hp hT 0
        (fun x t s => ((j + 1 : ℕ) : ℝ) * max (ψ (x, (t : ℝ)) - s) 0)
        (paths j T hT))
    (_hpathUnique : ∀ j T (hT : b < T) v,
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
        D.geometry.1 D.geometry.2.2.1 hp hT 0
        (fun x t s => ((j + 1 : ℕ) : ℝ) * max (ψ (x, (t : ℝ)) - s) 0) v →
      v = paths j T hT)
    (_hcompat : ∀ j T₁ (hT₁ : b < T₁) T₂ (hT₂ : b < T₂) (hT : T₁ ≤ T₂),
      paths j T₁ hT₁ = (paths j T₂ hT₂).restrictHorizon hT)
    (hsections : ∀ j T (hT : b < T),
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => u j (x, t.val)) =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure D.carrier]
          (paths j T hT).interior t)
    (_humeas : ∀ j, AEStronglyMeasurable (u j)
      (volume.restrict (D.carrier ×ˢ Ioi b)))
    (_huBounds : ∀ j z, 0 ≤ u j z ∧ u j z ≤ a)
    (_hgradient : ∀ j,
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
        (D.carrier ×ˢ Ioi b) (u j) (G j))
    (_henergy : ∀ j T (_hT : b < T),
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D.carrier b T (u j) (G j))
    (_houtside : ∀ j z, z ∉ D.carrier ×ˢ Ioi b → u j z = 0)
    (b₀ : ℝ) (hb₀ : b < b₀)
    (hstrip : ∀ j,
      ∀ᵐ y ∂volume.restrict (D.carrier ×ˢ Ioo b b₀), u j y = 0)
    (cap : ℕ → PParabolic.FunctionSpaces.W1pFunction D.carrier p.q)
    (capRepresentative : ℕ → PParabolic.Space n → ℝ)
    (hcapProps : ∀ j,
      PParabolic.Elliptic.Internal.Comparison.HasAffineTrace p D.carrier 0 (cap j) ∧
      (∀ φ : PParabolic.FunctionSpaces.W10pFunction D.carrier p.q,
        (∫ x in D.carrier, inner ℝ
          (PParabolic.Equation.pFlux p
            (PParabolic.HilbertVec.ofVec ((cap j).grad x)))
          (PParabolic.HilbertVec.ofVec (φ.toW1pFunction.grad x))) =
          (((j + 1 : ℕ) : ℝ) * a) *
            (∫ x in D.carrier, φ.toW1pFunction.toFun x)) ∧
      capRepresentative j =ᵐ[volume.restrict D.carrier] (cap j).toFun ∧
      ContinuousOn (capRepresentative j) (closure D.carrier) ∧
      (∀ x ∈ frontier D.carrier, capRepresentative j x = 0) ∧
      (∀ x ∈ closure D.carrier, 0 ≤ capRepresentative j x))
    (hcapBound : ∀ j T, b < T →
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
          0 ≤ u j (x, t.val) ∧ u j (x, t.val) ≤ capRepresentative j x)
    (V : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hVcont : ∀ j, ContinuousOn (V j) (D.carrier ×ˢ Ioi b))
    (hVae : ∀ j, V j =ᵐ[volume.restrict (D.carrier ×ˢ Ioi b)] (u j))
    (hVbounds : ∀ j z, z ∈ D.carrier ×ˢ Ioi b →
      0 ≤ V j z ∧ V j z ≤ a)
    (hVorder : ∀ j z, z ∈ D.carrier ×ˢ Ioi b → V j z ≤ V (j + 1) z) :
    (∀ j,
      ContinuousOn (V j) (D.carrier ×ˢ Ioi b) ∧
      V j =ᵐ[volume.restrict (D.carrier ×ˢ Ioi b)] (u j) ∧
      (∀ z ∈ D.carrier ×ˢ Ioi b,
        0 ≤ V j z ∧ V j z ≤ a ∧ V j z ≤ capRepresentative j z.1) ∧
      (∀ z ∈ D.carrier ×ˢ Ioi b, V j z ≤ V (j + 1) z)) ∧
    ∃ W : ℕ → PParabolic.Space n × ℝ → ℝ,
      (∀ j z,
        W j z = if z ∈ D.carrier ×ˢ Ioi b then V j z else 0) ∧
      (∀ j, ContinuousOn (W j) (closure D.carrier ×ˢ Ici b)) ∧
      (∀ j T (hT : b < T),
        ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
          (fun x => W j (x, t.val)) =ᵐ[
            PParabolic.FunctionSpaces.spatialMeasure D.carrier]
            (paths j T hT).interior t) ∧
      (∀ j z, z ∈ frontier D.carrier ×ˢ Ici b → W j z = 0) ∧
      (∀ j z, z ∈ closure D.carrier ×ˢ {b} → W j z = 0) := by
  classical
  have hcapCont : ∀ j, ContinuousOn (capRepresentative j) (closure D.carrier) := by
    intro j
    exact (hcapProps j).2.2.2.1
  have hcapBoundary : ∀ j x, x ∈ frontier D.carrier → capRepresentative j x = 0 := by
    intro j x hx
    exact (hcapProps j).2.2.2.2.1 x hx
  have hcapNonneg : ∀ j x, x ∈ closure D.carrier → 0 ≤ capRepresentative j x := by
    intro j x hx
    exact (hcapProps j).2.2.2.2.2 x hx
  have hVcap : ∀ j z, z ∈ D.carrier ×ˢ Ioi b →
      V j z ≤ capRepresentative j z.1 := by
    intro j z hz
    have hcapBound' : ∀ j T, b < T →
        ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
          ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
            u j (x, t.val) ≤ capRepresentative j x := by
      intro j T hT
      filter_upwards [hcapBound j T hT] with t ht
      filter_upwards [ht] with x hx
      exact hx.2
    exact forced_rep_le_cap D b V u capRepresentative hVcont hVae
      hcapCont hcapBound' j z hz
  have hVstrip : ∀ j z, z ∈ D.carrier ×ˢ Ioo b b₀ → V j z = 0 :=
    forced_rep_zero_initial_strip D b b₀ V u hVcont hVae
      (fun j => hstrip j)
  let Ω : Set (PParabolic.Space n × ℝ) := D.carrier ×ˢ Ioi b
  let K : Set (PParabolic.Space n × ℝ) := closure D.carrier ×ˢ Ici b
  let W : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z => if z ∈ Ω then V j z else 0
  have hΩopen : IsOpen Ω := D.geometry.1.prod isOpen_Ioi
  have hWvalue (j : ℕ) (z : PParabolic.Space n × ℝ) :
      W j z = if z ∈ D.carrier ×ˢ Ioi b then V j z else 0 := by rfl
  have hWbounds (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ K) :
      0 ≤ W j z ∧ W j z ≤ capRepresentative j z.1 := by
    change z.1 ∈ closure D.carrier ∧ b ≤ z.2 at hz
    by_cases hzΩ : z ∈ Ω
    · rw [show W j z = V j z by
        change (if z ∈ Ω then V j z else 0) = V j z
        exact if_pos hzΩ]
      exact ⟨(hVbounds j z hzΩ).1, hVcap j z hzΩ⟩
    · rw [show W j z = 0 by
        change (if z ∈ Ω then V j z else 0) = 0
        exact if_neg hzΩ]
      exact ⟨le_rfl, hcapNonneg j z.1 hz.1⟩
  have hWcontinuous (j : ℕ) : ContinuousOn (W j) K := by
    change ∀ z ∈ K, ContinuousWithinAt (W j) K z
    intro z hz
    by_cases hzΩ : z ∈ Ω
    · have hVAt : ContinuousAt (V j) z :=
        (hVcont j).continuousAt (hΩopen.mem_nhds hzΩ)
      have hweq : W j =ᶠ[𝓝[K] z] V j := by
        filter_upwards [Filter.Eventually.filter_mono nhdsWithin_le_nhds
          (hΩopen.mem_nhds hzΩ)] with y hy
        change (if y ∈ Ω then V j y else 0) = V j y
        exact if_pos hy
      have hWz : W j z = V j z := by
        change (if z ∈ Ω then V j z else 0) = V j z
        exact if_pos hzΩ
      exact hVAt.continuousWithinAt.congr_of_eventuallyEq hweq hWz
    · by_cases hzb : z.2 = b
      · have htimeOpen : IsOpen {y : PParabolic.Space n × ℝ | y.2 < b₀} :=
          isOpen_Iio.preimage continuous_snd
        have hztime : z.2 < b₀ := by rw [hzb]; exact hb₀
        have hweq : W j =ᶠ[𝓝[K] z] fun _ => (0 : ℝ) := by
          filter_upwards [Filter.Eventually.filter_mono nhdsWithin_le_nhds
            (htimeOpen.mem_nhds hztime)] with y hy
          by_cases hyΩ : y ∈ Ω
          · have hystrip : y ∈ D.carrier ×ˢ Ioo b b₀ := by
              change y.1 ∈ D.carrier ∧ b < y.2 ∧ y.2 < b₀
              exact ⟨hyΩ.1, hyΩ.2, hy⟩
            rw [show W j y = V j y by
              change (if y ∈ Ω then V j y else 0) = V j y
              exact if_pos hyΩ]
            exact hVstrip j y hystrip
          · change (if y ∈ Ω then V j y else 0) = 0
            exact if_neg hyΩ
        have hWz : W j z = 0 := by
          change (if z ∈ Ω then V j z else 0) = 0
          exact if_neg hzΩ
        exact continuousWithinAt_const.congr_of_eventuallyEq hweq hWz
      · have hbt : b < z.2 := lt_of_le_of_ne hz.2 (Ne.symm hzb)
        have hxnot : z.1 ∉ D.carrier := by
          intro hx
          exact hzΩ ⟨hx, hbt⟩
        have hzf : z.1 ∈ frontier D.carrier := by
          rw [D.geometry.1.frontier_eq]
          exact ⟨hz.1, hxnot⟩
        have hWz : W j z = 0 := by
          change (if z ∈ Ω then V j z else 0) = 0
          exact if_neg hzΩ
        have hcapz : capRepresentative j z.1 = 0 := hcapBoundary j z.1 hzf
        have hcapContK : ContinuousOn (fun y => capRepresentative j y.1) K := by
          exact (hcapCont j).comp continuousOn_fst (fun y hy => hy.1)
        have hcapTendsto : Tendsto (fun y => capRepresentative j y.1)
            (𝓝[K] z) (𝓝 0) := by
          have h := hcapContK.continuousWithinAt hz
          change Tendsto (fun y => capRepresentative j y.1)
            (𝓝[K] z) (𝓝 (capRepresentative j z.1)) at h
          rw [hcapz] at h
          exact h
        have hWtendsto : Tendsto (W j) (𝓝[K] z) (𝓝 0) :=
          squeeze_zero'
            (Filter.Eventually.mono self_mem_nhdsWithin
              (fun y hy => (hWbounds j y hy).1))
            (Filter.Eventually.mono self_mem_nhdsWithin
              (fun y hy => (hWbounds j y hy).2)) hcapTendsto
        change Tendsto (W j) (𝓝[K] z) (𝓝 (W j z))
        rw [hWz]
        exact hWtendsto
  have hpathSections (j : ℕ) (T : ℝ) (hT : b < T) :
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => W j (x, t.val)) =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure D.carrier]
          (paths j T hT).interior t := by
    let C : Set (PParabolic.Space n × ℝ) := D.carrier ×ˢ Ioo b T
    have hCsubset : C ⊆ Ω := by
      intro z hz
      exact ⟨hz.1, hz.2.1⟩
    have hVaeC : V j =ᵐ[volume.restrict C] u j :=
      ae_restrict_of_ae_restrict_of_subset hCsubset (hVae j)
    have hVaeSub : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
        D.carrier b T, V j (y.1, y.2.val) = u j (y.1, y.2.val) := by
      apply (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff
        (D := D.carrier) (b := b) (T := T)
        (P := fun y => V j y = u j y)).2
      have hmeasure :
          PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b T =
            volume.restrict C := by
        change (volume.restrict D.carrier).prod (volume.restrict (Ioo b T)) =
          volume.restrict (D.carrier ×ˢ Ioo b T)
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      rw [hmeasure]
      exact hVaeC
    have hVsections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
          V j (x, t.val) = u j (x, t.val) :=
      Measure.ae_ae_of_ae_prod
        ((Measure.measurePreserving_swap
          (μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
          (ν := PParabolic.FunctionSpaces.spatialMeasure D.carrier)).quasiMeasurePreserving.ae
            hVaeSub)
    filter_upwards [hVsections, hsections j T hT] with t hV hu
    filter_upwards [hV, hu, ae_restrict_mem D.geometry.1.measurableSet] with x hVx hux hx
    have hW : W j (x, t.val) = V j (x, t.val) := by
      simp [W, Ω, hx, t.property.1]
    rw [hW, hVx]
    exact hux
  have hboundary (j : ℕ) (z : PParabolic.Space n × ℝ)
      (hz : z ∈ frontier D.carrier ×ˢ Ici b) : W j z = 0 := by
    change z.1 ∈ frontier D.carrier ∧ b ≤ z.2 at hz
    have hxnot : z.1 ∉ D.carrier := by
      intro hx
      have hdis := D.geometry.1.inter_frontier_eq
      have : z.1 ∈ D.carrier ∩ frontier D.carrier := ⟨hx, hz.1⟩
      rw [hdis] at this
      simp only [Set.mem_empty_iff_false] at this
    have hzΩ : z ∉ Ω := by
      intro h
      exact hxnot h.1
    change (if z ∈ Ω then V j z else 0) = 0
    exact if_neg hzΩ
  have hbottom (j : ℕ) (z : PParabolic.Space n × ℝ)
      (hz : z ∈ closure D.carrier ×ˢ {b}) : W j z = 0 := by
    change z.1 ∈ closure D.carrier ∧ z.2 = b at hz
    have hzΩ : z ∉ Ω := by
      intro h
      change z.1 ∈ D.carrier ∧ b < z.2 at h
      exact (not_lt_of_ge (le_of_eq hz.2)) h.2
    change (if z ∈ Ω then V j z else 0) = 0
    exact if_neg hzΩ
  refine ⟨?_, ?_⟩
  · intro j
    exact ⟨hVcont j, hVae j,
      (fun z hz => ⟨(hVbounds j z hz).1, (hVbounds j z hz).2, hVcap j z hz⟩),
      hVorder j⟩
  · refine ⟨W, hWvalue, hWcontinuous, ?_, hboundary, hbottom⟩
    intro j T hT
    exact hpathSections j T hT

end PParabolic.Internal.TierC.ExistsPenaltyFamilyDegenerate
