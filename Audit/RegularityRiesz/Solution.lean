/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.Analysis.Euclidean
public import PParabolic.Analysis.Exponent
public import PParabolic.Analysis.Geometry.EuclideanBall
public import PParabolic.Equation.Weak.Basic.Definitions
public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.Equation.Weak.TraceFilter
public import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.Balls
public import PParabolic.Obstacle.Approximation.ExistsBoundedContinuousLowerObstacleSeed
public import PParabolic.Regularity.Degenerate.SourceEnergyData
public import PParabolic.Regularity.Degenerate.WeakHarnack.WeakHarnackDegenerateAe
public import PParabolic.Regularity.Degenerate.WeakHarnack.WeakHarnackDegenerateAeWithEnergyConstants
public import PParabolic.Regularity.Moser.Singular.Exponents
public import PParabolic.Regularity.Singular.Smoothing.SingularInitialSmoothing
public import PParabolic.Regularity.Singular.Smoothing.SingularLocalSmoothing
public import PParabolic.Regularity.Singular.Smoothing.SingularSmoothingOfInitialTrace
public import PParabolic.Supersolutions.API.RieszMeasureAndTruncation
public import PParabolic.Supersolutions.Capacity.SuperparabolicRieszMeasure
public import PParabolic.Supersolutions.WeakFormulation.ExistsUniqueRieszMeasureOfIsSuperparabolic
public import PParabolic.Supersolutions.WeakFormulation.IsWeakSupersolutionOfLocallyBounded
public import PParabolic.Supersolutions.WeakFormulation.SuperparabolicRieszMeasureCharacterization

/-! Comparator solution declarations for RegularityRiesz. -/

@[expose] public section

namespace PParabolic.Comparator.RegularityRiesz
end PParabolic.Comparator.RegularityRiesz

namespace PParabolic

section solution_001

set_option autoImplicit false

set_option relaxedAutoImplicit false

open Set MeasureTheory Filter

open scoped Topology ENNReal

open PParabolic

theorem _root_.PParabolic.Comparator.RegularityRiesz.weakHarnack_degenerate_ae_with_energy_constants
    (n : ℕ) (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val) :
    let B := @Regularity.LocalEnergy.Hot.spatialBall n
    let Q := fun x (R b T : ℝ) => B x (8 * R) ×ˢ Ioo b (b + T)
    let estimate := fun (C1 C2 : ℝ) (x : Space n) (R b T t : ℝ)
        (u : Space n × ℝ → ℝ) (f : Space n → ℝ) =>
      let S := b + T - t
      let M := (volume (B x R)).toReal⁻¹ * ∫ y in B x R, f y
      M = 0 ∨ (0 < M ∧
        let θ := min S (C1 * R ^ p.val * M ^ (2 - p.val))
        (M : EReal) ≤ (((C1 * R ^ p.val / S) ^ (1 / (p.val - 2)) : ℝ) : EReal) +
          (C2 : EReal) * essInf (fun z => (u z : EReal))
            (volume.restrict (B x (4 * R) ×ˢ Ioo (t + θ / 2) (t + θ))))
    ∃ C1 C2 : ℝ, 0 < C1 ∧ 0 < C2 ∧
      (∀ (x : Space n) (R b T : ℝ), 0 < R → 0 < T →
        ∀ (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
        IsWeakSupersolutionWith p (Q x R b T) u G →
        (∀ᵐ z ∂volume.restrict (Q x R b T), 0 ≤ u z) →
        MemLp u ∞ (volume.restrict (Q x R b T)) →
        Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p
          (Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp) (B x (8 * R)) b (b + T) u G →
        (∀ r : ℝ, 0 < r → r < 8 * R → ∀ t ∈ Ioo b (b + T),
          MemLp (fun y => u (y, t)) 2 (volume.restrict (B x r)) ∧
          Tendsto (fun a : ℝ => eLpNorm (fun y => u (y, a) - u (y, t)) 2 (volume.restrict (B x r)))
            (𝓝[Ioo b (b + T)] t) (𝓝 0)) →
        (∀ t ∈ Ioo b (b + T), estimate C1 C2 x R b T t u (fun y => u (y, t))) ∧
        (∀ f : Space n → ℝ,
          (∀ r : ℝ, 0 < r → r < 8 * R →
            MemLp f 2 (volume.restrict (B x r)) ∧
            Tendsto (fun a : ℝ => eLpNorm (fun y => u (y, a) - f y) 2 (volume.restrict (B x r)))
              (Equation.LocalEnergy.Weak.initialTraceFilter b (b + T)) (𝓝 0)) →
          estimate C1 C2 x R b T b u f)) ∧
      (∀ (x : Space n) (R b T : ℝ), 0 < R → 0 < T →
        ∀ u : Space n × ℝ → ℝ, IsWeakSupersolution p (Q x R b T) u →
        (∀ᵐ z ∂volume.restrict (Q x R b T), 0 ≤ u z) →
        ∀ᵐ t ∂volume.restrict (Ioo b (b + T)),
          IntegrableOn (fun y => u (y, t)) (B x R) ∧
          estimate C1 C2 x R b T t u (fun y => u (y, t))) := by
  first | exact PParabolic.weakHarnack_degenerate_ae_with_energy_constants | (apply PParabolic.weakHarnack_degenerate_ae_with_energy_constants; all_goals assumption)

end solution_001

end PParabolic

namespace PParabolic.Comparator.RegularityRiesz

end PParabolic.Comparator.RegularityRiesz

namespace PParabolic

section solution_002

set_option autoImplicit false

set_option relaxedAutoImplicit false

open Set MeasureTheory Filter

open scoped Topology ENNReal

open PParabolic

theorem _root_.PParabolic.Comparator.RegularityRiesz.weakHarnack_degenerate_ae
    (n : ℕ) (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val) :
    ∃ C1 C2 : ℝ, 0 < C1 ∧ 0 < C2 ∧
      ∀ (x : Space n) (R b T : ℝ), 0 < R → 0 < T →
      ∀ u : Space n × ℝ → ℝ,
        IsWeakSupersolution p (Regularity.LocalEnergy.Hot.spatialBall x (8 * R) ×ˢ Ioo b (b + T)) u →
        (∀ᵐ z ∂volume.restrict
          (Regularity.LocalEnergy.Hot.spatialBall x (8 * R) ×ˢ Ioo b (b + T)), 0 ≤ u z) →
        ∀ᵐ t ∂volume.restrict (Ioo b (b + T)),
          let B := Regularity.LocalEnergy.Hot.spatialBall x
          let S := b + T - t
          let M := (volume (B R)).toReal⁻¹ * ∫ y in B R, u (y, t)
          IntegrableOn (fun y => u (y, t)) (B R) ∧
          (M = 0 ∨ (0 < M ∧
            let θ := min S (C1 * R ^ p.val * M ^ (2 - p.val))
            (M : EReal) ≤ (((C1 * R ^ p.val / S) ^ (1 / (p.val - 2)) : ℝ) : EReal) +
              (C2 : EReal) * essInf (fun z => (u z : EReal))
                (volume.restrict (B (4 * R) ×ˢ Ioo (t + θ / 2) (t + θ))))) := by
  first | exact PParabolic.weakHarnack_degenerate_ae | (apply PParabolic.weakHarnack_degenerate_ae; all_goals assumption)

end solution_002

end PParabolic

namespace PParabolic.Comparator.RegularityRiesz

end PParabolic.Comparator.RegularityRiesz

namespace PParabolic

section solution_003

set_option autoImplicit false

set_option relaxedAutoImplicit false

open Set Filter MeasureTheory

open scoped Topology

theorem _root_.PParabolic.Comparator.RegularityRiesz.singular_initial_smoothing
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpLow : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val) (hpHigh : p.val < 2)
    (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (R T : ℝ) (_hR : 0 < R) (_hT : 0 < T)
        (u : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
        (u₀ : PParabolic.Space n → ℝ),
        let D := PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) R
        let lam := PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val
        PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p D 0 T u g →
        (∀ y ∈ D ×ˢ Ioc (0 : ℝ) T, 0 ≤ u y) →
        ContinuousOn u (D ×ˢ Ioc (0 : ℝ) T) →
        Integrable u₀ (volume.restrict D) →
        Tendsto (fun t => eLpNorm (fun x => u (x,t) - u₀ x) 1 (volume.restrict D))
          (𝓝[Ioo (0 : ℝ) T] 0) (𝓝 0) →
        ∀ x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) (θ * R),
          u (x,T) ≤ C * (T ^ (-(n : ℝ) / lam) *
            (∫ z in D, u₀ z) ^ (p.val / lam) + (T / R ^ p.val) ^ (1 / (2 - p.val))) := by
  first | exact PParabolic.singular_initial_smoothing | (apply PParabolic.singular_initial_smoothing; all_goals assumption)

end solution_003

end PParabolic

namespace PParabolic.Comparator.RegularityRiesz

end PParabolic.Comparator.RegularityRiesz

namespace PParabolic

section solution_004

set_option autoImplicit false

set_option relaxedAutoImplicit false

open Set Filter MeasureTheory

open scoped Topology

theorem _root_.PParabolic.Comparator.RegularityRiesz.singular_local_smoothing
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpLow : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val) (hpHigh : p.val < 2)
    (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x₀ : PParabolic.Space n) (t₀ R T : ℝ) (_hR : 0 < R) (_hT : 0 < T)
        (z : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
        let D := PParabolic.FunctionSpaces.quantitativePhysicalBall x₀ R
        let lam := PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val
        PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p D t₀ (t₀ + T) z g →
        (∀ y ∈ D ×ˢ Icc t₀ (t₀ + T), 0 ≤ z y) →
        ContinuousOn z (D ×ˢ Icc t₀ (t₀ + T)) →
        Integrable (fun x => z (x,t₀)) (volume.restrict D) →
        Tendsto (fun t => eLpNorm (fun x => z (x,t) - z (x,t₀)) 1 (volume.restrict D))
          (𝓝[Ioo t₀ (t₀ + T)] t₀) (𝓝 0) →
        ∀ x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall x₀ (θ * R),
          z (x,t₀ + T) ≤ C * (T ^ (-(n : ℝ) / lam) *
            (∫ y in D, z (y,t₀)) ^ (p.val / lam) + (T / R ^ p.val) ^ (1 / (2 - p.val))) := by
  first | exact PParabolic.singular_local_smoothing | (apply PParabolic.singular_local_smoothing; all_goals assumption)

end solution_004

end PParabolic

namespace PParabolic.Comparator.RegularityRiesz

end PParabolic.Comparator.RegularityRiesz

namespace PParabolic.IsPParabolic

section solution_005

set_option autoImplicit false

set_option relaxedAutoImplicit false

open Set Filter MeasureTheory

open scoped Topology

theorem _root_.PParabolic.Comparator.RegularityRiesz.singular_smoothing_of_initial_trace
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpLow : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val) (hpHigh : p.val < 2)
    (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (t₀ R T : ℝ) (_hR : 0 < R) (_hT : 0 < T)
        (z : PParabolic.Space n × ℝ → ℝ) (z₀ zT : PParabolic.Space n → ℝ),
        let D := PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) R
        let lam := PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val
        PParabolic.IsPParabolic p (PParabolic.spaceTimeCylinder D t₀ (t₀ + T)) z →
        (∀ y ∈ PParabolic.spaceTimeCylinder D t₀ (t₀ + T), 0 ≤ z y) →
        Integrable z₀ (volume.restrict D) →
        Tendsto (fun t => eLpNorm (fun x => z (x,t) - z₀ x) 1 (volume.restrict D))
          (𝓝[Ioo t₀ (t₀ + T)] t₀) (𝓝 0) →
        (∀ x ∈ D, Tendsto (fun t => z (x,t)) (𝓝[Ioo t₀ (t₀ + T)] (t₀ + T)) (𝓝 (zT x))) →
        ∀ x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) (θ * R),
          zT x ≤ C * (T ^ (-(n : ℝ) / lam) *
            (∫ y in D, z₀ y) ^ (p.val / lam) + (T / R ^ p.val) ^ (1 / (2 - p.val))) := by
  first | exact PParabolic.IsPParabolic.singular_smoothing_of_initial_trace | (apply PParabolic.IsPParabolic.singular_smoothing_of_initial_trace; all_goals assumption)

end solution_005

end PParabolic.IsPParabolic

namespace PParabolic.Comparator.RegularityRiesz

end PParabolic.Comparator.RegularityRiesz

namespace PParabolic.IsSuperparabolic

section solution_006

set_option autoImplicit false

set_option relaxedAutoImplicit false

open MeasureTheory

open scoped Topology

open PParabolic

theorem _root_.PParabolic.Comparator.RegularityRiesz.isWeakSupersolution_of_locally_bounded {n : ℕ}
    (hn : 1 ≤ n) (p : Exponent) (U : Set (Space n × ℝ)) (hU : IsOpen U)
    (u : Space n × ℝ → ℝ) (hu : IsSuperparabolic p U (fun z => (u z : EReal)))
    (hloc : ∀ z ∈ U, ∃ V : Set (Space n × ℝ), V ∈ 𝓝 z ∧
      ∃ M : ℝ, ∀ y ∈ V ∩ U, |u y| ≤ M) :
    IsWeakSupersolution p U u := by
  first | exact PParabolic.IsSuperparabolic.isWeakSupersolution_of_locally_bounded | (apply PParabolic.IsSuperparabolic.isWeakSupersolution_of_locally_bounded; all_goals assumption)

end solution_006

end PParabolic.IsSuperparabolic

namespace PParabolic.Comparator.RegularityRiesz

end PParabolic.Comparator.RegularityRiesz

namespace PParabolic

section solution_007

set_option autoImplicit false

set_option relaxedAutoImplicit false

open MeasureTheory

open scoped Topology

open PParabolic

theorem _root_.PParabolic.Comparator.RegularityRiesz.existsUnique_rieszMeasure_of_isSuperparabolic {n : ℕ}
    (hn : 1 ≤ n) (p : Exponent) (U : Set (Space n × ℝ)) (hU : IsOpen U)
    (u : Space n × ℝ → ℝ) (hu : IsSuperparabolic p U (fun z => (u z : EReal)))
    (hloc : ∀ z ∈ U, ∃ V : Set (Space n × ℝ), V ∈ 𝓝 z ∧
      ∃ M : ℝ, ∀ y ∈ V ∩ U, |u y| ≤ M) :
    ∃! μ : Measure U, IsRieszMeasure p U u μ := by
  first | exact PParabolic.existsUnique_rieszMeasure_of_isSuperparabolic | (apply PParabolic.existsUnique_rieszMeasure_of_isSuperparabolic; all_goals assumption)

end solution_007

end PParabolic

namespace PParabolic.Comparator.RegularityRiesz

end PParabolic.Comparator.RegularityRiesz

namespace PParabolic

section solution_008

set_option autoImplicit false

set_option relaxedAutoImplicit false

open MeasureTheory

open scoped Topology

open PParabolic

theorem _root_.PParabolic.Comparator.RegularityRiesz.superparabolicRieszMeasure_characterization {n : ℕ}
    (hn : 1 ≤ n) (p : Exponent) (U : Set (Space n × ℝ)) (hU : IsOpen U)
    (u : Space n × ℝ → ℝ) (hu : IsSuperparabolic p U (fun z => (u z : EReal)))
    (hloc : ∀ z ∈ U, ∃ V : Set (Space n × ℝ), V ∈ 𝓝 z ∧
      ∃ M : ℝ, ∀ y ∈ V ∩ U, |u y| ≤ M) (ν : Measure U) :
    IsRieszMeasure p U u ν ↔ ν = superparabolicRieszMeasure hn p U hU u hu hloc := by
  first | exact PParabolic.superparabolicRieszMeasure_characterization | (apply PParabolic.superparabolicRieszMeasure_characterization; all_goals assumption)

end solution_008

end PParabolic

namespace PParabolic.Comparator.RegularityRiesz

end PParabolic.Comparator.RegularityRiesz

namespace PParabolic

section solution_009

set_option autoImplicit false

set_option relaxedAutoImplicit false

open Set

open PParabolic

theorem _root_.PParabolic.Comparator.RegularityRiesz.exists_bounded_continuous_lower_obstacle_seed {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : PParabolic.IsWienerExponent n p)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hDc : IsConnected D) (hDl : PParabolic.Analysis.HasLipschitzBoundary D)
    (a b : ℝ) (hab : a < b)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (hKU : closure D ×ˢ Icc a b ⊆ U)
    (u : PParabolic.Space n × ℝ → EReal) (hu : PParabolic.IsSuperparabolic p U u)
    (h : PParabolic.Space n × ℝ → ℝ) (hh : ContinuousOn h (closure D ×ˢ Icc a b))
    (hbd : ∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b), (h z : EReal) ≤ u z)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ v₀ : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn v₀ (closure D ×ˢ Icc a b) ∧
      (∃ M : ℝ, ∀ z ∈ closure D ×ˢ Icc a b, |v₀ z| ≤ M) ∧
      PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a b) v₀ ∧
      (∀ z ∈ closure D ×ˢ Icc a b, (v₀ z : EReal) ≤ u z) ∧
      ∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b), h z - δ ≤ v₀ z := by
  first | exact PParabolic.exists_bounded_continuous_lower_obstacle_seed | (apply PParabolic.exists_bounded_continuous_lower_obstacle_seed; all_goals assumption)

end solution_009

end PParabolic

namespace PParabolic.Comparator.RegularityRiesz

end PParabolic.Comparator.RegularityRiesz
