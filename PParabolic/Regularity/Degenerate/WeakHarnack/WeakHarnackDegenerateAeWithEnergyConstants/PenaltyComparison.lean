/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Instances.EReal.Lemmas
public import PParabolic.Analysis.Geometry.EuclideanBall
import PParabolic.Dirichlet.LipschitzCylinder.ContinuousDirichlet.SmoothSingle
public import PParabolic.Equation.Weak.Basic.Definitions
import PParabolic.Equation.Weak.Basic.MeasureAdapters
import PParabolic.Equation.Weak.Basic.Restriction
public import PParabolic.Equation.Weak.CarrierAdapters
import PParabolic.Existence.CauchyDirichlet.HomogeneousOrder
public import PParabolic.Obstacle.Penalty.Existence
public import PParabolic.Regularity.Degenerate.WeakHarnack.WeakHarnackDegenerateAeWithEnergyConstants.InnerGeometry
public import PParabolic.FunctionSpaces.Sobolev.Replacement.FullDifference
import PParabolic.Obstacle.Penalty.SmoothObstacle
import PParabolic.Obstacle.Penalty.SmoothTranslations
import PParabolic.Obstacle.Penalty.WeakMajorant
public import PParabolic.Regularity.Degenerate.SourceEnergyData
import PParabolic.Regularity.Entropy.Estimate.LocalGeometry
public import PParabolic.Regularity.Hot.Delayed
import PParabolic.Regularity.Hot.OneStep
import PParabolic.Regularity.LocalEnergy.Weak.AveragedResidual.SourceResidual
import PParabolic.Regularity.Plateau.EnergyPaths
import PParabolic.Regularity.Singular.Lower.RawOrder
import Mathlib.Tactic.Linarith
import PParabolic.Analysis.Measure.TimeSections
import PParabolic.Analysis.Topology.SupportedMinorants
import PParabolic.Obstacle.Penalty.SourceStep
import PParabolic.Supersolutions.LocalEnergy.Weak.CanonicalSource

/-! Selected penalty comparison and slice passage for the degenerate a.e. weak Harnack proof. -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff

namespace PParabolic.Internal.TierD.WeakHarnackDegenerateAeWithEnergyConstants

section
open Set MeasureTheory
/-- (manuscript, `full:normalized-harnack-assembly`). On each inner cylinder from the shared
geometry, a nonnegative weak supersolution shifted by a nonnegative constant has one coherent
raw witness, full spatial energy on that cylinder, and remains nonnegative almost everywhere.
-/
theorem isWeakSupersolution_add_const_on_inner_cylinder {n : ℕ} (p : PParabolic.Exponent) {R b c : ℝ}
    (geometry : InnerCylinderExhaustion n R b c)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsWeakSupersolution p
      (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) (8 * R) ×ˢ Ioo b c) u)
    (hu_nonneg : ∀ᵐ z ∂volume.restrict
      (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) (8 * R) ×ˢ Ioo b c),
      0 ≤ u z)
    {ε : ℝ} (hε : 0 ≤ ε) (k : ℕ) (t : ℝ) (ht : t ∈ Ioo b c) :
    let D := PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n)
      (8 * geometry.radius k)
    let a := geometry.innerLower t
    let d := geometry.innerUpper t k
    let Q := D ×ˢ Ioo a d
    PParabolic.IsWeakSupersolution p Q (fun z => u z + ε) ∧
      ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.IsWeakSupersolutionWith p Q (fun z => u z + ε) G ∧
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a d (fun z => u z + ε) G ∧
        (∀ᵐ z ∂volume.restrict Q, 0 ≤ u z + ε) := by
  dsimp only
  let D := PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n)
    (8 * geometry.radius k)
  let a := geometry.innerLower t
  let d := geometry.innerUpper t k
  let Q := D ×ˢ Ioo a d
  let U := PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) (8 * R) ×ˢ Ioo b c
  let v : PParabolic.Space n × ℝ → ℝ := fun z => u z + ε
  have hUopen : IsOpen U :=
    (PParabolic.Regularity.Internal.LocalEnergy.Hot.isOpen_spatialBall 0 (8 * R)).prod isOpen_Ioo
  have hQopen : IsOpen Q :=
    (PParabolic.Regularity.Internal.LocalEnergy.Hot.isOpen_spatialBall 0 (8 * geometry.radius k)).prod
      isOpen_Ioo
  have ha_lt_d : a < d := by
    exact (geometry.innerLower_bounds t ht).2.trans (geometry.innerUpper_bounds t ht k).1
  have hclosure : closure Q = closure D ×ˢ Icc a d := by
    change closure (D ×ˢ Ioo a d) = closure D ×ˢ Icc a d
    rw [closure_prod_eq, closure_Ioo ha_lt_d.ne]
  have hclosure_subset : closure Q ⊆ U := by
    simpa [Q, D, a, d, U] using (geometry.inner_compact t ht k).2
  have hQU : Q ⊆ U := subset_closure.trans hclosure_subset
  have hshift : PParabolic.IsWeakSupersolution p U v := by
    simpa [U, v, PParabolic.spaceTimeCylinder] using
      PParabolic.Dirichlet.Comparison.supersolution_add_const_on_cylinder
        (D := PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) (8 * R))
        (a := b) (b := c) hu ε
  obtain ⟨G, hraw⟩ :=
    (PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw
      p U hUopen v).mp hshift
  have hrawQ : PParabolic.IsWeakSupersolutionWith p Q v G :=
    hraw.restrict_open hQU hQopen
  have hDopen : IsOpen D :=
    PParabolic.Regularity.Internal.LocalEnergy.Hot.isOpen_spatialBall 0 (8 * geometry.radius k)
  have hDcompact : IsCompact (closure D) := by
    simpa only [D, PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq] using
      PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.isCompact_closure_euclideanBall
        n (8 * geometry.radius k)
  have henergy_subset : closure D ×ˢ Icc a d ⊆ U := by
    rw [← hclosure]
    exact hclosure_subset
  have henergy : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a d v G :=
    hraw.1.2.2 D hDopen hDcompact a d ha_lt_d henergy_subset
  have hnonnegQ : ∀ᵐ z ∂volume.restrict Q, 0 ≤ v z := by
    have hnonnegQ' : ∀ᵐ z ∂volume.restrict Q, 0 ≤ u z :=
      hu_nonneg.filter_mono (ae_mono (Measure.restrict_mono hQU le_rfl))
    filter_upwards [hnonnegQ'] with z hz
    exact add_nonneg hz hε
  have hweakQ : PParabolic.IsWeakSupersolution p Q v :=
    PParabolic.IsWeakSupersolution.restrict_open p U Q hUopen hQopen hQU v hshift
  exact ⟨hweakQ, G, hrawQ, henergy, hnonnegQ⟩
end

section
open Set MeasureTheory
open scoped Topology ContDiff
set_option autoImplicit false in
set_option relaxedAutoImplicit false in
/-- (manuscript, `full:normalized-harnack-assembly`). For the fixed selected zero-initial penalty
paths on an inner cylinder, compare their physical representatives with the original weak
supersolution shifted by the prescribed smooth-obstacle error. The obstacle order uses the one
ambient canonical essential lower representative, and the shifted supersolution's full spatial
energy comes
-/
theorem selected_penalty_paths_le_shifted_supersolution {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) {R b c : ℝ}
    (hR : 0 < R) (_hbc : b < c)
    (geometry : InnerCylinderExhaustion n R b c) (k : ℕ) (t : ℝ)
    (ht : t ∈ Ioo b c)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsWeakSupersolution p
      (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (8 * R)) b c) u)
    (hu_nonneg : ∀ᵐ z ∂volume.restrict
      (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (8 * R)) b c),
      0 ≤ u z) :
    let r' := geometry.radius k
    let b' := geometry.innerLower t
    let c' := geometry.innerUpper t k
    let Q := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (8 * r')) b' c'
    let U := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (8 * R)) b c
    let hQsubset : Q ⊆ U := by
      intro z hz
      have hzHot : z ∈
          PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n)
            (8 * r') ×ˢ Ioo b' c' := by
        simpa only [Q, PParabolic.spaceTimeCylinder,
          PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq] using hz
      have hzOuter := (geometry.inner_compact t ht k).2 (subset_closure hzHot)
      simpa only [U, PParabolic.spaceTimeCylinder,
        PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq] using hzOuter
    let hinner : b' < c' :=
      (geometry.innerLower_bounds t ht).2.trans (geometry.innerUpper_bounds t ht k).1
    ∀ (ψ : ℕ → PParabolic.Space n × ℝ → ℝ) (a : ℕ → ℝ),
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (ψ j)) →
      (∀ j, HasCompactSupport (ψ j)) →
      (∀ j, tsupport (ψ j) ⊆ Q) →
      (∀ j, 0 ≤ a j) →
      (∀ j z, 0 ≤ ψ j z ∧ ψ j z ≤ a j) →
      (∀ j z (hz : z ∈ Q),
        ((ψ j z : ℝ) : EReal) ≤
          PParabolic.essLiminf U u ⟨z, hQsubset hz⟩ +
            ((1 / ((j : ℝ) + 1) : ℝ) : EReal)) →
      ∀ (N : ℕ → ℕ)
        (P : ℕ → PParabolic.FunctionSpaces.Evolution.HPath
          (PParabolic.euclideanBall (8 * r')) b' c')
        (w : ℕ → PParabolic.Space n × ℝ → ℝ),
        (∀ j, 1 ≤ N j) →
        (∀ j, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution
          hn p (PParabolic.Analysis.isOpen_euclideanBall (8 * r'))
          (PParabolic.Analysis.isBounded_euclideanBall (8 * r'))
          (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp)
          hinner 0
          (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (N j) (ψ j))
          (P j)) →
        (∀ j (s : PParabolic.FunctionSpaces.Evolution.ClosedTime b' c'),
          ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure
              (PParabolic.euclideanBall (8 * r')),
            w j (x, s.val) = P j s x) →
        (∀ j, ContinuousOn (w j)
          (closure (PParabolic.euclideanBall (8 * r')) ×ˢ Icc b' c')) →
        ∀ j, ∀ᵐ z ∂volume.restrict Q, w j z ≤ u z + 1 / ((j : ℝ) + 1) := by
  intro r' b' c' Q U hQsubset hinner ψ a hψsmooth hψcompact hψsupport ha hψbound hψupper
    N P w hN hP hrep hwcont j
  let C : Set (PParabolic.Space n × ℝ) :=
    closure (PParabolic.euclideanBall (8 * r')) ×ˢ Icc b' c'
  let ε : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  have hR' : 0 < r' := by
    dsimp [r']
    exact (lt_trans (half_pos hR) (geometry.radius_bounds k).1)
  have hb'c' : b' < c' := hinner
  have hUopen : IsOpen U := by
    exact (PParabolic.Analysis.isOpen_euclideanBall (8 * R)).prod isOpen_Ioo
  have hQopen : IsOpen Q := by
    exact (PParabolic.Analysis.isOpen_euclideanBall (8 * r')).prod isOpen_Ioo
  have hCcompact : IsCompact C := by
    have hclosure :
        closure (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n)
          (8 * r') ×ˢ Ioo b' c') = C := by
      rw [closure_prod_eq,
        PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq,
        closure_Ioo hb'c'.ne]
    exact hclosure ▸ (geometry.inner_compact t ht k).1
  have hQC : Q ⊆ C := by
    intro z hz
    change z.1 ∈ PParabolic.euclideanBall (8 * r') ∧ z.2 ∈ Ioo b' c' at hz
    exact ⟨subset_closure hz.1, ⟨hz.2.1.le, hz.2.2.le⟩⟩
  have hQmeas : MeasurableSet Q := hQopen.measurableSet
  have hhuHot : PParabolic.IsWeakSupersolution p
      (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) (8 * R) ×ˢ
        Ioo b c) u := by
    simpa only [PParabolic.spaceTimeCylinder,
      PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq] using hu
  have hhuHot_nonneg : ∀ᵐ z ∂volume.restrict
      (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) (8 * R) ×ˢ
        Ioo b c), 0 ≤ u z := by
    simpa only [PParabolic.spaceTimeCylinder,
      PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq] using hu_nonneg
  have hcanonical := PParabolic.Supersolutions.Internal.LocalEnergy.Weak.essLiminf_nonneg_and_lowerSemicontinuous_and_ae_eq hn p hp U hUopen u hu hu_nonneg
  have hcanonical_ae : ∀ᵐ z ∂volume.restrict U,
      ∀ hz : z ∈ U,
        PParabolic.essLiminf U u ⟨z, hz⟩ = (u z : EReal) := hcanonical.2.2.1
  have hcanonical_Q : ∀ᵐ z ∂volume.restrict Q,
      ∀ hzQ : z ∈ Q,
        PParabolic.essLiminf U u ⟨z, hQsubset hzQ⟩ = (u z : EReal) := by
    filter_upwards [hcanonical_ae.filter_mono
      (ae_mono (Measure.restrict_mono hQsubset le_rfl))] with z hEq
    intro hzQ
    exact hEq (hQsubset hzQ)
  have hψle : ∀ j, ∀ᵐ z ∂volume.restrict Q, ψ j z ≤ u z + ε j := by
    intro j
    filter_upwards [hcanonical_Q, ae_restrict_mem hQmeas] with z hEq hzQ
    have hupper := hψupper j z hzQ
    rw [hEq hzQ] at hupper
    have hcast : (u z : EReal) + (ε j : EReal) = ((u z + ε j : ℝ) : EReal) :=
      (EReal.coe_add _ _).symm
    have hupper' : ((ψ j z : ℝ) : EReal) ≤ ((u z + ε j : ℝ) : EReal) :=
      hupper.trans_eq hcast
    exact EReal.coe_le_coe_iff.mp hupper'
  have hε_nonneg (j : ℕ) : 0 ≤ ε j := by
    dsimp [ε]
    positivity
  have hshift := PParabolic.Internal.TierD.WeakHarnackDegenerateAeWithEnergyConstants.isWeakSupersolution_add_const_on_inner_cylinder p geometry u hhuHot hhuHot_nonneg
    (ε := ε j) (hε_nonneg j) k t ht
  rcases hshift with ⟨hvHot, G, _hrawHot, henergyHot, hnonnegHot⟩
  let v : PParabolic.Space n × ℝ → ℝ := fun z => u z + ε j
  have hv : PParabolic.IsWeakSupersolution p Q v := by
    simpa only [Q, v, PParabolic.spaceTimeCylinder,
      PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq] using hvHot
  have henergy : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p
      (PParabolic.euclideanBall (8 * r')) b' c' v G := by
    simpa only [v, PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq] using
      henergyHot
  have hnonneg : ∀ᵐ z ∂volume.restrict Q, 0 ≤ v z := by
    simpa only [Q, v, PParabolic.spaceTimeCylinder,
      PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq] using hnonnegHot
  have hvb : ∀ᵐ z ∂volume.restrict Q, 0 ≤ v z ∧ ψ j z ≤ v z := by
    filter_upwards [hnonneg, hψle j] with z hnonneg hψz
    exact ⟨hnonneg, by simpa only [v] using hψz⟩
  have hw : AEStronglyMeasurable (w j) (volume.restrict Q) :=
    (hwcont j).aestronglyMeasurable_of_subset_isCompact hCcompact hQmeas hQC
  have hve : ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p
        (PParabolic.euclideanBall (8 * r')) b' c' v G := ⟨G, henergy⟩
  simpa only [Q, ε, v] using
    PParabolic.Obstacle.Internal.Evolution.Penalty.penalty_le_weak_majorant_source
      hn p
      (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp)
      (8 * r') b' c' (a j)
      (by positivity) hb'c' (ha j) (ψ j) (hψsmooth j) (hψcompact j)
      (by simpa only [Q] using hψsupport j) (hψbound j) (N j) (hN j) (P j)
      (hP j) (w j) hw (hrep j) v hv hvb hve
end

section
open Filter MeasureTheory Set
open scoped Topology ContDiff
set_option autoImplicit false in
set_option relaxedAutoImplicit false in
/-- (manuscript, `full:normalized-harnack-assembly`). For the fixed continuous minorants, smooth
obstacles, and selected penalty family on an inner cylinder, the actual continuous
representatives are trapped between the minorants with vanishing error and the ambient canonical
lower representative with vanishing error. This gives pointwise EReal convergence without
requiring the selected penalty sequence to be monotone. -/
theorem tendsto_penalty_values_of_minorant_bounds {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val)
    {R b c : ℝ} (hR : 0 < R) (hbc : b < c)
    (geometry : InnerCylinderExhaustion n R b c) (k : ℕ) (t : ℝ)
    (ht : t ∈ Ioo b c)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsWeakSupersolution p
      (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (8 * R)) b c) u)
    (hu_nonneg : ∀ᵐ z ∂volume.restrict
      (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (8 * R)) b c),
      0 ≤ u z) :
    let r' := geometry.radius k
    let b' := geometry.innerLower t
    let c' := geometry.innerUpper t k
    let Q := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (8 * r')) b' c'
    let Ω := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (8 * R)) b c
    let hQsubset : Q ⊆ Ω := by
      intro z hz
      have hzHot : z ∈
          PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n)
            (8 * r') ×ˢ Ioo b' c' := by
        simpa only [Q, PParabolic.spaceTimeCylinder,
          PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq] using hz
      have hzOuter := (geometry.inner_compact t ht k).2 (subset_closure hzHot)
      simpa only [Ω, PParabolic.spaceTimeCylinder,
        PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq] using hzOuter
    let hinner : b' < c' :=
      (geometry.innerLower_bounds t ht).2.trans (geometry.innerUpper_bounds t ht k).1
    let ε : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
    ∀ (h : ℕ → PParabolic.Space n × ℝ → ℝ)
      (h_limit : ∀ z (hz : z ∈ Q),
        Tendsto (fun j => ((h j z : ℝ) : EReal)) atTop
          (𝓝 (PParabolic.essLiminf Ω u ⟨z, hQsubset hz⟩)))
      (ψ : ℕ → PParabolic.Space n × ℝ → ℝ) (a : ℕ → ℝ),
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (ψ j)) →
      (∀ j, HasCompactSupport (ψ j)) →
      (∀ j, tsupport (ψ j) ⊆ Q) →
      (∀ j, 0 ≤ a j) →
      (∀ j z, 0 ≤ ψ j z ∧ ψ j z ≤ a j) →
      (∀ j z (_hz : z ∈ Q),
        ((h j z - ε j : ℝ) : EReal) ≤ (ψ j z : EReal)) →
      (∀ j z (hz : z ∈ Q),
        (ψ j z : EReal) ≤ PParabolic.essLiminf Ω u ⟨z, hQsubset hz⟩ +
          (ε j : EReal)) →
      ∀ (N : ℕ → ℕ)
      (P : ℕ → PParabolic.FunctionSpaces.Evolution.HPath
        (PParabolic.euclideanBall (8 * r')) b' c')
      (w : ℕ → PParabolic.Space n × ℝ → ℝ)
      (U : ℕ → PParabolic.Space n × ℝ → ℝ),
      (∀ j, 1 ≤ N j) →
      (∀ j, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution
        hn p (PParabolic.Analysis.isOpen_euclideanBall (8 * r'))
        (PParabolic.Analysis.isBounded_euclideanBall (8 * r'))
        (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp)
        hinner 0
        (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (N j) (ψ j))
        (P j)) →
      (∀ j (s : PParabolic.FunctionSpaces.Evolution.ClosedTime b' c'),
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure
          (PParabolic.euclideanBall (8 * r')),
          w j (x, s.val) = P j s x) →
      (∀ j, ContinuousOn (w j)
        (closure (PParabolic.euclideanBall (8 * r')) ×ˢ Icc b' c')) →
      (∀ j z, z ∈ closure (PParabolic.euclideanBall (8 * r')) ×ˢ Icc b' c' →
        |w j z - U j z| ≤ ε j) →
      (∀ j z, z ∈ closure (PParabolic.euclideanBall (8 * r')) ×ˢ Icc b' c' →
        0 ≤ U j z ∧ U j z ≤ a j ∧ ψ j z ≤ U j z) →
      ∀ j z (hz : z ∈ Q),
        ((h j z - 2 * ε j : ℝ) : EReal) ≤ (w j z : EReal) ∧
          (w j z : EReal) ≤
            PParabolic.essLiminf Ω u ⟨z, hQsubset hz⟩ + (ε j : EReal) ∧
          Tendsto (fun j => (w j z : EReal)) atTop
            (𝓝 (PParabolic.essLiminf Ω u ⟨z, hQsubset hz⟩)) := by
  intro r' b' c' Q Ω hQsubset hinner ε h h_limit ψ a hψsmooth hψcompact
    hψsupport ha hψbound hψlower hψupper N P w U hN hP hslice hwcont herror hUbound
  have hQopen : IsOpen Q := by
    exact (PParabolic.Analysis.isOpen_euclideanBall (8 * r')).prod isOpen_Ioo
  have hCopen : IsOpen Ω := by
    exact (PParabolic.Analysis.isOpen_euclideanBall (8 * R)).prod isOpen_Ioo
  have hmajor : ∀ j, ∀ᵐ z ∂volume.restrict Q, w j z ≤ u z + ε j := by
    simpa only [Q, ε] using
      (PParabolic.Internal.TierD.WeakHarnackDegenerateAeWithEnergyConstants.selected_penalty_paths_le_shifted_supersolution hn p hp hR hbc geometry k t ht u hu hu_nonneg
        ψ a hψsmooth hψcompact hψsupport ha hψbound hψupper N P w hN hP hslice hwcont)
  have hshifted : ∀ j, ∀ᵐ z ∂volume.restrict Q,
      w j z - ε j ≤ u z := by
    intro j
    filter_upwards [hmajor j] with z hz
    linarith
  have hshifted' : ∀ j, ∀ᵐ z ∂(volume.restrict Ω).restrict Q,
      w j z - ε j ≤ u z := by
    intro j
    rw [Measure.restrict_restrict_of_subset hQsubset]
    exact hshifted j
  have hpoint : ∀ j z (hz : z ∈ Q),
      ((h j z - 2 * ε j : ℝ) : EReal) ≤ (w j z : EReal) ∧
        (w j z : EReal) ≤
          PParabolic.essLiminf Ω u ⟨z, hQsubset hz⟩ + (ε j : EReal) := by
    intro j z hz
    let C : Set (PParabolic.Space n × ℝ) :=
      closure (PParabolic.euclideanBall (8 * r')) ×ˢ Icc b' c'
    have hzC : z ∈ C := by
      change z.1 ∈ PParabolic.euclideanBall (8 * r') ∧ z.2 ∈ Ioo b' c' at hz
      exact ⟨subset_closure hz.1, ⟨hz.2.1.le, hz.2.2.le⟩⟩
    have hrealLower : h j z - 2 * ε j ≤ w j z := by
      have hψLowerReal : h j z - ε j ≤ ψ j z :=
        EReal.coe_le_coe_iff.mp (hψlower j z hz)
      have hψUpperReal : ψ j z ≤ U j z := (hUbound j z hzC).2.2
      have hWLower : U j z - ε j ≤ w j z := by
        have habs := abs_le.mp (herror j z hzC)
        linarith [habs.1]
      linarith
    have hlower : ((h j z - 2 * ε j : ℝ) : EReal) ≤ (w j z : EReal) :=
      EReal.coe_le_coe_iff.mpr hrealLower
    let g : PParabolic.Space n × ℝ → ℝ := fun y => w j y - ε j
    have hQC : Q ⊆ C := by
      intro y hy
      change y.1 ∈ PParabolic.euclideanBall (8 * r') ∧ y.2 ∈ Ioo b' c' at hy
      exact ⟨subset_closure hy.1, ⟨hy.2.1.le, hy.2.2.le⟩⟩
    have hQsubsetC : Q ⊆ interior C := by
      rw [← hQopen.interior_eq]
      exact interior_mono hQC
    have hzInterior : z ∈ interior C := hQsubsetC hz
    have hgcont : ContinuousAt g z := by
      apply ((hwcont j).sub continuousOn_const).continuousAt
      exact interior_mem_nhds.mp (isOpen_interior.mem_nhds hzInterior)
    have hlocalAE : ∀ᵐ y ∂(volume.restrict Ω).restrict Q, g y ≤ u y := by
      simpa only [g] using hshifted' j
    have hcanonical :=
      PParabolic.Analysis.LocalEnergy.Singular.Lower.continuous_lower_le_essLiminf
        Ω u g ⟨z, hQsubset hz⟩ Q (hQopen.mem_nhds hz) hgcont hlocalAE
    have hcanonical' : ((w j z - ε j : ℝ) : EReal) ≤
        PParabolic.essLiminf Ω u ⟨z, hQsubset hz⟩ := by
      simpa only [g] using hcanonical
    have hupper : (w j z : EReal) ≤
        PParabolic.essLiminf Ω u ⟨z, hQsubset hz⟩ + (ε j : EReal) := by
      calc
        (w j z : EReal) = ((w j z - ε j + ε j : ℝ) : EReal) := by
          congr 1
          ring
        _ = ((w j z - ε j : ℝ) : EReal) + (ε j : EReal) := EReal.coe_add _ _
        _ ≤ PParabolic.essLiminf Ω u ⟨z, hQsubset hz⟩ + (ε j : EReal) :=
          add_le_add_left hcanonical' _
    exact ⟨hlower, hupper⟩
  have hεlim : Tendsto ε atTop (𝓝 (0 : ℝ)) := by
    simpa only [ε] using
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝 0))
  have hdelta : Tendsto (fun j : ℕ => (-2 : ℝ) * ε j) atTop (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := (-2 : ℝ))).mul hεlim
  have hpointLimit : ∀ z (hz : z ∈ Q),
      Tendsto (fun j => (w j z : EReal)) atTop
        (𝓝 (PParabolic.essLiminf Ω u ⟨z, hQsubset hz⟩)) := by
    intro z hz
    let q : EReal := PParabolic.essLiminf Ω u ⟨z, hQsubset hz⟩
    have hq_nonbot : q ≠ ⊥ := by
      apply ne_of_gt
      have hqnonneg :=
        (PParabolic.Supersolutions.Internal.LocalEnergy.Weak.essLiminf_nonneg_and_lowerSemicontinuous_and_ae_eq hn p hp Ω hCopen u hu hu_nonneg).1 ⟨z, hQsubset hz⟩
      exact lt_of_lt_of_le (EReal.bot_lt_coe 0) (by simpa [q] using hqnonneg)
    have hq : Tendsto (fun j => ((h j z : ℝ) : EReal)) atTop (𝓝 q) := by
      simpa only [q] using h_limit z hz
    have hdeltaE : Tendsto (fun j => (((-2 : ℝ) * ε j : ℝ) : EReal)) atTop
        (𝓝 (0 : EReal)) := EReal.tendsto_coe.mpr hdelta
    have hsmallLower : Tendsto
        (fun j => ((h j z - 2 * ε j : ℝ) : EReal)) atTop (𝓝 q) := by
      have hpair : Tendsto
          (fun j => ((h j z : EReal), (((-2 : ℝ) * ε j : ℝ) : EReal))) atTop
          (𝓝 (q, (0 : EReal))) := by
        rw [nhds_prod_eq]
        exact hq.prodMk hdeltaE
      have hadd : Tendsto
          (fun j => (h j z : EReal) + (((-2 : ℝ) * ε j : ℝ) : EReal)) atTop
          (𝓝 q) := by
        have haddCont : ContinuousAt (fun x : EReal × EReal => x.1 + x.2)
            (q, (0 : EReal)) :=
          EReal.continuousAt_add (Or.inr (by simp)) (Or.inl hq_nonbot)
        simpa only [Function.comp_def, add_zero] using haddCont.tendsto.comp hpair
      have hseqEq : (fun j => ((h j z - 2 * ε j : ℝ) : EReal)) =
          (fun j => (h j z : EReal) + (((-2 : ℝ) * ε j : ℝ) : EReal)) := by
        funext j
        rw [← EReal.coe_add]
        congr 1
        ring
      rw [hseqEq]
      exact hadd
    have hεE : Tendsto (fun j => (ε j : EReal)) atTop (𝓝 (0 : EReal)) :=
      EReal.tendsto_coe.mpr hεlim
    have hsmallUpper : Tendsto
        (fun j => q + (ε j : EReal)) atTop (𝓝 q) := by
      have hpair : Tendsto
          (fun j => (q, (ε j : EReal))) atTop (𝓝 (q, (0 : EReal))) := by
        rw [nhds_prod_eq]
        exact (tendsto_const_nhds (x := q)).prodMk hεE
      have haddCont : ContinuousAt (fun x : EReal × EReal => x.1 + x.2)
          (q, (0 : EReal)) :=
        EReal.continuousAt_add (Or.inr (by simp)) (Or.inl hq_nonbot)
      simpa only [Function.comp_def, add_zero] using haddCont.tendsto.comp hpair
    have hlowEventually : ∀ᶠ j in atTop,
        ((h j z - 2 * ε j : ℝ) : EReal) ≤ (w j z : EReal) :=
      Eventually.of_forall fun j => (hpoint j z hz).1
    have huppEventually : ∀ᶠ j in atTop,
        (w j z : EReal) ≤ q + (ε j : EReal) :=
      Eventually.of_forall fun j => by
        simpa only [q] using (hpoint j z hz).2
    have hwlimit := tendsto_of_tendsto_of_tendsto_of_le_of_le'
      hsmallLower hsmallUpper hlowEventually huppEventually
    simpa only [q] using hwlimit
  intro j z hz
  exact ⟨(hpoint j z hz).1, (hpoint j z hz).2, hpointLimit z hz⟩
end

section
open Set MeasureTheory Filter
open scoped Topology ContDiff
/-- (manuscript, `full:normalized-harnack-assembly`). Keep the gradient produced by the selected
evolution witness while transferring its raw value to the continuous representative sharing the
same path. -/
theorem selected_penalty_paths_satisfy_positive_part_forcing {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val)
    (r b c a : ℝ) (_hr : 0 < r) (hbc : b < c) (ha : 0 ≤ a)
    (N : ℕ) (hN : 1 ≤ N)
    (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψsmooth : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψbounds : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a)
    (P : PParabolic.FunctionSpaces.Evolution.HPath
      (PParabolic.euclideanBall (8 * r)) b c)
    (Z : PParabolic.FunctionSpaces.Evolution.Time b c →
      PParabolic.FunctionSpaces.DirichletSpace hn p
        (PParabolic.Analysis.isOpen_euclideanBall (8 * r))
        (PParabolic.Analysis.isBounded_euclideanBall (8 * r)))
    (d : PParabolic.FunctionSpaces.Evolution.Time b c →
      PParabolic.FunctionSpaces.Evolution.DirichletDual hn p
        (PParabolic.Analysis.isOpen_euclideanBall (8 * r))
        (PParabolic.Analysis.isBounded_euclideanBall (8 * r)))
    (hWit : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness
      hn p (PParabolic.Analysis.isOpen_euclideanBall (8 * r))
      (PParabolic.Analysis.isBounded_euclideanBall (8 * r))
      (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp)
      (fun x t s => PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ x t s)
      P Z d)
    (w : PParabolic.Space n × ℝ → ℝ)
    (hwcont : ContinuousOn w
      (closure (PParabolic.euclideanBall (8 * r)) ×ˢ Icc b c))
    (hwpath : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b c,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure
        (PParabolic.euclideanBall (8 * r)),
        w (x, t.val) = P t x)
    (hwbounds : ∀ y, y ∈ closure (PParabolic.euclideanBall (8 * r)) ×ˢ Icc b c →
      0 ≤ w y ∧ w y ≤ a) :
    ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p
        (PParabolic.euclideanBall (8 * r)) b c w G ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b c,
        (fun x => w (x, t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure
          (PParabolic.euclideanBall (8 * r))]
            (PParabolic.FunctionSpaces.Evolution.HPath.interior P t :
              PParabolic.Space n → ℝ) ∧
        (fun x => G (x, t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure
          (PParabolic.euclideanBall (8 * r))]
            ((Z t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n)) ∧
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule
        (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (8 * r)) b c),
        (∀ y, 0 ≤ φ.val y) →
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p w G φ.val)
          (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
            (PParabolic.euclideanBall (8 * r)) b c) ∧
        Integrable
          (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b c =>
            (N : ℝ) * max (ψ (y.1, y.2.val) - w (y.1, y.2.val)) 0 *
              φ.val (y.1, y.2.val))
          (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
            (PParabolic.euclideanBall (8 * r)) b c) ∧
        (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p w G φ.val y
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
            (PParabolic.euclideanBall (8 * r)) b c) =
          ∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b c,
            (N : ℝ) * max (ψ (y.1, y.2.val) - w (y.1, y.2.val)) 0 *
              φ.val (y.1, y.2.val)
            ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
              (PParabolic.euclideanBall (8 * r)) b c ∧
        0 ≤ ∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b c,
          (N : ℝ) * max (ψ (y.1, y.2.val) - w (y.1, y.2.val)) 0 *
            φ.val (y.1, y.2.val)
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
            (PParabolic.euclideanBall (8 * r)) b c := by
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall (8 * r)
  let C : Set (PParabolic.Space n × ℝ) := closure D ×ˢ Icc b c
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder D b c
  let μ := PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b c
  let rawSource : PParabolic.Space n × ℝ → ℝ := fun y =>
    (N : ℝ) * max (ψ y - w y) 0
  have hDopen : IsOpen D := PParabolic.Analysis.isOpen_euclideanBall (8 * r)
  have hDbounded : Bornology.IsBounded D :=
    PParabolic.Analysis.isBounded_euclideanBall (8 * r)
  have hreaction : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction
      D b c ((N : ℝ) * a)
      (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) :=
    PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_bounded_reaction
      N a ha ψ hψsmooth.continuous hψbounds
  obtain ⟨U, G, hEnergy, hsections, hsourceMem, hforced⟩ :=
    hWit.exists_forced_raw_joint_equation
      (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp)
      hbc hreaction
  have hpathSections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b c,
      (fun x => w (x, t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (PParabolic.FunctionSpaces.Evolution.HPath.interior P t :
          PParabolic.Space n → ℝ) := by
    filter_upwards with t
    filter_upwards [hwpath (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)] with x hx
    simpa only [PParabolic.FunctionSpaces.Evolution.HPath.interior,
      PParabolic.FunctionSpaces.Evolution.Time.toClosed] using hx
  have hvalueSections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b c,
      (fun x => U (x, t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => w (x, t.val) := by
    filter_upwards [hsections, hpathSections] with t hU hP
    exact hU.1.trans hP.symm
  have hprofileSections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b c,
      (fun x => w (x, t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (PParabolic.FunctionSpaces.Evolution.HPath.interior P t :
          PParabolic.Space n → ℝ) ∧
      (fun x => G (x, t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        ((Z t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) := by
    filter_upwards [hsections, hpathSections] with t hU hP
    exact ⟨hP, hU.2⟩
  have hvalueSectionsReal : ∀ᵐ t ∂volume.restrict (Ioo b c),
      ∀ᵐ x ∂volume.restrict D, U (x, t) = w (x, t) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp hvalueSections
  have hsectionFacts :=
    PParabolic.Analysis.restricted_time_sections D hDopen b c hbc
  have hUmeas : AEStronglyMeasurable U
      (volume.restrict Ω) := by
    change AEStronglyMeasurable U (volume.restrict
      (PParabolic.spaceTimeCylinder D b c))
    rw [hsectionFacts.measure_eq_product]
    exact hEnergy.value_memLp.aestronglyMeasurable
  have hWC : ContinuousOn w Ω := hwcont.mono (by
    intro y hy
    exact ⟨subset_closure hy.1, ⟨hy.2.1.le, hy.2.2.le⟩⟩)
  have hwmeas : AEStronglyMeasurable w (volume.restrict Ω) := by
    exact hWC.aestronglyMeasurable (by
      simpa only [Ω, PParabolic.spaceTimeCylinder] using
        (hDopen.prod isOpen_Ioo).measurableSet)
  have hvalueAEOpen : U =ᵐ[volume.restrict Ω] w :=
    hsectionFacts.ae_eq_of_sections hUmeas hwmeas hvalueSectionsReal
  have hvalueAE : U =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c] w := by
    change U =ᵐ[(volume.restrict D).prod (volume.restrict (Ioo b c))] w
    rw [← hsectionFacts.measure_eq_product]
    exact hvalueAEOpen
  have hEnergyW :=
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae
      hEnergy hvalueAE EventuallyEq.rfl
  have hvalueAEST : ∀ᵐ y ∂μ, U (y.1, y.2.val) = w (y.1, y.2.val) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff
      (D := D) (b := b) (T := c)
      (P := fun y => U y = w y)).mpr hvalueAE
  have hsourceAEST : ∀ᵐ y ∂μ,
      PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ y.1 y.2
        (U (y.1, y.2.val)) =
      PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ y.1 y.2
        (w (y.1, y.2.val)) := by
    filter_upwards [hvalueAEST] with y hy
    exact congrArg (fun s =>
      PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ y.1 y.2 s) hy
  have hmemD : ∀ᵐ y ∂μ, y.1 ∈ D := by
    apply (Measure.ae_prod_iff_ae_ae
      (hDopen.measurableSet.preimage measurable_fst)).mpr
    filter_upwards [ae_restrict_mem hDopen.measurableSet] with x hx
    exact Eventually.of_forall fun _ => hx
  have hsourceFormula : ∀ᵐ y ∂μ,
      PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ y.1 y.2
        (w (y.1, y.2.val)) = rawSource (y.1, y.2.val) := by
    filter_upwards [hmemD] with y hyD
    have hyC : (y.1, y.2.val) ∈ C := by
      exact ⟨subset_closure hyD,
        ⟨y.2.property.1.le, y.2.property.2.le⟩⟩
    have hreactionAt :=
      PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_eq_of_nonneg_and_bounds N hN a ha ψ hψbounds
        y.1 y.2 (w (y.1, y.2.val)) (hwbounds (y.1, y.2.val) hyC).1
    simpa only [rawSource] using hreactionAt.1
  have hsourceNonneg : ∀ᵐ y ∂μ, 0 ≤ rawSource (y.1, y.2.val) := by
    filter_upwards with y
    dsimp [rawSource]
    exact mul_nonneg (Nat.cast_nonneg N) (le_max_right _ _)
  have hEnergyIntegrable : ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p w G φ.val)
        (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c) := by
    intro φ
    exact PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.integrable_weakIntegrand
      hEnergyW hDbounded φ.property.1 φ.property.2.1
  refine ⟨G, hEnergyW, hprofileSections, ?_⟩
  intro φ hφnonneg
  have hraw := hforced φ hφnonneg
  have htestSourceAE : (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b c =>
      PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ y.1 y.2
        (U (y.1, y.2.val)) * φ.val (y.1, y.2.val)) =ᵐ[μ]
      (fun y => rawSource (y.1, y.2.val) * φ.val (y.1, y.2.val)) := by
    filter_upwards [hsourceAEST, hsourceFormula] with y hU hW
    rw [hU, hW]
  have hsourceIntegrable : Integrable
      (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b c =>
        rawSource (y.1, y.2.val) * φ.val (y.1, y.2.val)) μ :=
    hraw.2.1.congr htestSourceAE
  have hweakAE :
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p w G φ.val =ᵐ[
        PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c]
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U G φ.val := by
    filter_upwards [hvalueAE] with y hy
    simp [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, hy]
  have heq :
      (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p w G φ.val y
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c) =
      ∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b c,
        rawSource (y.1, y.2.val) * φ.val (y.1, y.2.val) ∂μ := by
    calc
      _ = ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U G φ.val y
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c :=
        MeasureTheory.integral_congr_ae hweakAE
      _ = ∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b c,
          PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ y.1 y.2
            (U (y.1, y.2.val)) * φ.val (y.1, y.2.val) ∂μ := hraw.2.2
      _ = ∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b c,
          rawSource (y.1, y.2.val) * φ.val (y.1, y.2.val) ∂μ :=
        MeasureTheory.integral_congr_ae htestSourceAE
  have hsign : 0 ≤ ∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b c,
      rawSource (y.1, y.2.val) * φ.val (y.1, y.2.val) ∂μ := by
    apply MeasureTheory.integral_nonneg_of_ae
    filter_upwards [hsourceNonneg] with y hy
    exact mul_nonneg hy (hφnonneg (y.1, y.2.val))
  refine ⟨hEnergyIntegrable φ, hsourceIntegrable, heq, ?_⟩
  simpa only [rawSource] using hsign
end

section
open Set MeasureTheory Filter
open scoped Topology ContDiff
set_option autoImplicit false in
set_option relaxedAutoImplicit false in
/-- (manuscript, `full:normalized-harnack-assembly`): select one actual penalty position for each
smooth obstacle and retain its coherent evolution data and its continuous closed-cylinder
representative. -/
theorem exists_selected_penalty_paths {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val)
    (r b c : ℝ) (hr : 0 < r) (hbc : b < c)
    (ψ : ℕ → PParabolic.Space n × ℝ → ℝ) (a : ℕ → ℝ)
    (hψsmooth : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (ψ j))
    (hψcompact : ∀ j, HasCompactSupport (ψ j))
    (hψsupport : ∀ j,
      tsupport (ψ j) ⊆ PParabolic.spaceTimeCylinder
        (PParabolic.euclideanBall (8 * r)) b c)
    (ha : ∀ j, 0 ≤ a j)
    (hψbound : ∀ j z, 0 ≤ ψ j z ∧ ψ j z ≤ a j) :
    ∃ (J N : ℕ → ℕ)
      (P : ℕ → PParabolic.FunctionSpaces.Evolution.HPath
        (PParabolic.euclideanBall (8 * r)) b c)
      (Z : ℕ → PParabolic.FunctionSpaces.Evolution.Time b c →
        PParabolic.FunctionSpaces.DirichletSpace hn p
          (PParabolic.Analysis.isOpen_euclideanBall (8 * r))
          (PParabolic.Analysis.isBounded_euclideanBall (8 * r)))
      (d : ℕ → PParabolic.FunctionSpaces.Evolution.Time b c →
        PParabolic.FunctionSpaces.Evolution.DirichletDual hn p
          (PParabolic.Analysis.isOpen_euclideanBall (8 * r))
          (PParabolic.Analysis.isBounded_euclideanBall (8 * r)))
      (U w : ℕ → PParabolic.Space n × ℝ → ℝ),
      (∀ j, N j = J j + 1 ∧ 1 ≤ N j) ∧
      (∀ j, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution
        hn p (PParabolic.Analysis.isOpen_euclideanBall (8 * r))
        (PParabolic.Analysis.isBounded_euclideanBall (8 * r))
        (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp)
        hbc 0
        (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (N j) (ψ j))
        (P j)) ∧
      (∀ j, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness
        hn p (PParabolic.Analysis.isOpen_euclideanBall (8 * r))
        (PParabolic.Analysis.isBounded_euclideanBall (8 * r))
        (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp)
        (fun x t s =>
          PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (N j) (ψ j) x t s)
        (P j) (Z j) (d j)) ∧
      (∀ j, ContinuousOn (w j)
        (closure (PParabolic.euclideanBall (8 * r)) ×ˢ Icc b c)) ∧
      (∀ j (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b c),
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure
          (PParabolic.euclideanBall (8 * r)),
          w j (x, t.val) = P j t x) ∧
      (∀ j z, z ∈ closure (PParabolic.euclideanBall (8 * r)) ×ˢ Icc b c →
        0 ≤ w j z ∧ w j z ≤ a j) ∧
      (∀ j z, z ∈ closure (PParabolic.euclideanBall (8 * r)) ×ˢ Icc b c →
        |w j z - U j z| ≤ 1 / ((j : ℝ) + 1)) ∧
      (∀ j z, z ∈ closure (PParabolic.euclideanBall (8 * r)) ×ˢ Icc b c →
        0 ≤ U j z ∧ U j z ≤ a j ∧ ψ j z ≤ U j z) ∧
      (∀ j,
        let R : ℝ := 8 * r
        let D : Set (PParabolic.Space n) := PParabolic.euclideanBall R
        let C := closure D ×ˢ Icc b c
        ContinuousOn (U j) C ∧
        ∃ (evolutionPath : ℕ → PParabolic.FunctionSpaces.Evolution.HPath D b c)
          (physicalValue : ℕ → PParabolic.Space n × ℝ → ℝ),
          (∀ k, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution
            hn p (PParabolic.Analysis.isOpen_euclideanBall R)
            (PParabolic.Analysis.isBounded_euclideanBall R)
            (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp)
            hbc 0
            (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (k + 1) (ψ j))
            (evolutionPath k)) ∧
          (∀ k, ContinuousOn (physicalValue k) C ∧
            ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b c,
              ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
                physicalValue k (x, t.val) = evolutionPath k t x) ∧
          TendstoUniformlyOn physicalValue (U j) atTop C ∧
          P j = evolutionPath (J j) ∧ w j = physicalValue (J j)) := by
  classical
  let R : ℝ := 8 * r
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall R
  let C : Set (PParabolic.Space n × ℝ) := closure D ×ˢ Icc b c
  let ε : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  have hR : 0 < R := by
    dsimp [R]
    positivity
  have hbT : b < c := hbc
  have hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val :=
    PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp
  have hE9 (i : ℕ) :
      ∃ (u : ℕ → PParabolic.FunctionSpaces.Evolution.HPath D b c)
        (v : ℕ → PParabolic.Space n × ℝ → ℝ)
        (V : PParabolic.Space n × ℝ → ℝ),
        (∀ k, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution
          hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall R) hpE hbT 0
          (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (k + 1) (ψ i))
          (u k)) ∧
        (∀ k, ContinuousOn (v k) C ∧
          ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b c,
            ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
              v k (x, t.val) = u k t x) ∧
        (∀ z ∈ C, (∀ k, 0 ≤ v k z ∧ v k z ≤ a i) ∧
          Monotone (fun k => v k z)) ∧
        TendstoUniformlyOn v V atTop C ∧
        ContinuousOn V C ∧
        (∀ z ∈ C, 0 ≤ V z ∧ V z ≤ a i ∧ ψ i z ≤ V z) := by
    obtain ⟨u, v, V, hu, hv, hvbounds, huniform, hVcont, _hweak, hVbounds,
      _hinit, _hlateral, _hprofile, _hcontact, _hfree, _hmajorant⟩ :=
      PParabolic.Obstacle.Internal.Evolution.Penalty.smooth_energy_obstacle_source
        hn p hpE R b c (a i) hR hbT (ha i) (ψ i) (hψsmooth i)
        (hψcompact i) (by simpa only [D, R] using hψsupport i) (hψbound i)
    exact ⟨u, v, V, hu, hv, hvbounds, huniform, hVcont, hVbounds⟩
  choose P₀ v₀ U₀ hdata using hE9
  have hε (j : ℕ) : 0 < ε j := by
    dsimp [ε]
    apply one_div_pos.mpr
    exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg j) zero_lt_one
  have hselect (j : ℕ) :
      ∃ k : ℕ, ∀ z ∈ C, |v₀ j k z - U₀ j z| ≤ ε j := by
    have htail := (Metric.tendstoUniformlyOn_iff.mp (by
      rcases hdata j with ⟨_, _, _, hUniform, _, _⟩
      exact hUniform)) (ε j) (hε j)
    obtain ⟨k, hk⟩ := Filter.eventually_atTop.1 htail
    refine ⟨k, ?_⟩
    intro z hz
    have hdist := hk k le_rfl z hz
    rw [Real.dist_eq] at hdist
    have habs : |v₀ j k z - U₀ j z| = |U₀ j z - v₀ j k z| :=
      abs_sub_comm _ _
    exact habs ▸ le_of_lt hdist
  let J : ℕ → ℕ := fun j => Classical.choose (hselect j)
  have hclose (j : ℕ) : ∀ z ∈ C, |v₀ j (J j) z - U₀ j z| ≤ ε j :=
    Classical.choose_spec (hselect j)
  let N : ℕ → ℕ := fun j => J j + 1
  let P : ℕ → PParabolic.FunctionSpaces.Evolution.HPath D b c :=
    fun j => P₀ j (J j)
  let w : ℕ → PParabolic.Space n × ℝ → ℝ :=
    fun j z => v₀ j (J j) z
  have hN (j : ℕ) : N j = J j + 1 ∧ 1 ≤ N j := by
    constructor
    · rfl
    · dsimp [N]
      exact Nat.le_add_left 1 (J j)
  have hsolution (j : ℕ) :
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution
        hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) hpE hbT 0
        (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (N j) (ψ j))
        (P j) := by
    rcases hdata j with ⟨hu, _, _, _, _, _⟩
    simpa only [N, P] using hu (J j)
  have hprofile (j : ℕ) :
      ∃ z : PParabolic.FunctionSpaces.Evolution.Time b c →
          PParabolic.FunctionSpaces.DirichletSpace hn p
            (PParabolic.Analysis.isOpen_euclideanBall R)
            (PParabolic.Analysis.isBounded_euclideanBall R),
        ∃ δ : PParabolic.FunctionSpaces.Evolution.Time b c →
          PParabolic.FunctionSpaces.Evolution.DirichletDual hn p
            (PParabolic.Analysis.isOpen_euclideanBall R)
            (PParabolic.Analysis.isBounded_euclideanBall R),
          PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness
            hn p (PParabolic.Analysis.isOpen_euclideanBall R)
            (PParabolic.Analysis.isBounded_euclideanBall R) hpE
            (fun x t s =>
              PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty
                (N j) (ψ j) x t s)
            (P j) z δ := by
    rcases hdata j with ⟨hu, _, _, _, _, _⟩
    rcases hu (J j) with ⟨_, z, δ, hwit⟩
    exact ⟨z, δ, by simpa only [N, P] using hwit⟩
  choose Z d hWit using hprofile
  have hrep (j : ℕ) : ContinuousOn (w j) C := by
    rcases hdata j with ⟨_, hv, _, _, _, _⟩
    exact (hv (J j)).1
  have hslice (j : ℕ) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b c) :
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        w j (x, t.val) = P j t x := by
    rcases hdata j with ⟨_, hv, _, _, _, _⟩
    simpa only [w, P] using (hv (J j)).2 t
  have hwbound (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ C) :
      0 ≤ w j z ∧ w j z ≤ a j := by
    rcases hdata j with ⟨_, _, hbounds, _, _, _⟩
    exact (hbounds z hz).1 (J j)
  have herror (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ C) :
      |w j z - U₀ j z| ≤ ε j := by
    exact hclose j z hz
  have hUbound (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ C) :
      0 ≤ U₀ j z ∧ U₀ j z ≤ a j ∧ ψ j z ≤ U₀ j z := by
    rcases hdata j with ⟨_, _, _, _, _, hbounds⟩
    exact hbounds z hz
  refine ⟨J, N, P, Z, d, U₀, w, ?_⟩
  refine ⟨hN, hsolution, hWit, hrep, hslice, ?_, ?_, hUbound, ?_⟩
  · intro j z hz
    simpa only [D, R] using hwbound j z hz
  · intro j z hz
    simpa only [ε] using herror j z hz
  · intro j
    rcases hdata j with ⟨hpaths, hreps, _, huniform, hcont, _⟩
    exact ⟨hcont, P₀ j, v₀ j, hpaths, hreps, huniform, rfl, rfl⟩
end

section
open Set MeasureTheory Filter
open scoped Topology ContDiff ENNReal
set_option autoImplicit false in
set_option relaxedAutoImplicit false in
/-- (manuscript, `full:normalized-harnack-assembly`). For each already selected penalty, retain its
witness profile and derivative while packaging the bounded interior Harnack data for the same
continuous value and gradient. -/
theorem selected_penalty_paths_energy {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val)
    (r b c : ℝ) (hr : 0 < r) (hbc : b < c)
    (a : ℕ → ℝ) (ψ : ℕ → PParabolic.Space n × ℝ → ℝ)
    (N : ℕ → ℕ)
    (P : ℕ → PParabolic.FunctionSpaces.Evolution.HPath
      (PParabolic.euclideanBall (8 * r)) b c)
    (Z : ℕ → PParabolic.FunctionSpaces.Evolution.Time b c →
      PParabolic.FunctionSpaces.DirichletSpace hn p
        (PParabolic.Analysis.isOpen_euclideanBall (8 * r))
        (PParabolic.Analysis.isBounded_euclideanBall (8 * r)))
    (d : ℕ → PParabolic.FunctionSpaces.Evolution.Time b c →
      PParabolic.FunctionSpaces.Evolution.DirichletDual hn p
        (PParabolic.Analysis.isOpen_euclideanBall (8 * r))
        (PParabolic.Analysis.isBounded_euclideanBall (8 * r)))
    (w : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hN : ∀ j, 1 ≤ N j)
    (hψsmooth : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (ψ j))
    (hψbounds : ∀ j y, 0 ≤ ψ j y ∧ ψ j y ≤ a j)
    (hWit : ∀ j, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness
      hn p (PParabolic.Analysis.isOpen_euclideanBall (8 * r))
      (PParabolic.Analysis.isBounded_euclideanBall (8 * r))
      (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp)
      (fun x t s =>
        PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (N j) (ψ j) x t s)
      (P j) (Z j) (d j))
    (hwcont : ∀ j, ContinuousOn (w j)
      (closure (PParabolic.euclideanBall (8 * r)) ×ˢ Icc b c))
    (hwpath : ∀ j (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b c),
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure
        (PParabolic.euclideanBall (8 * r)),
        w j (x, t.val) = P j t x)
    (hwbounds : ∀ j z,
      z ∈ closure (PParabolic.euclideanBall (8 * r)) ×ˢ Icc b c →
        0 ≤ w j z ∧ w j z ≤ a j) :
    ∀ j, ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p
        (PParabolic.euclideanBall (8 * r)) b c (w j) G ∧
      PParabolic.IsWeakSupersolutionWith p
        (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (8 * r)) b c)
        (w j) G ∧
      (∀ᵐ z ∂volume.restrict
        (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (8 * r)) b c),
        0 ≤ w j z) ∧
      MemLp (w j) (⊤ : ℝ≥0∞) (volume.restrict
        (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (8 * r)) b c)) ∧
      PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths
        hn p (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp)
        (PParabolic.euclideanBall (8 * r)) b c (w j) G ∧
      (∀ ρ : ℝ, 0 < ρ → ρ < 8 * r → ∀ t ∈ Ioo b c,
        MemLp (fun x => w j (x, t)) 2
          (volume.restrict
            (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) ρ)) ∧
        Tendsto (fun s => eLpNorm (fun x => w j (x, s) - w j (x, t)) 2
          (volume.restrict
            (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) ρ)))
          (𝓝[Ioo b c] t) (𝓝 0)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b c,
        (fun x => w j (x, t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure
          (PParabolic.euclideanBall (8 * r))]
          (PParabolic.FunctionSpaces.Evolution.HPath.interior (P j) t :
            PParabolic.Space n → ℝ) ∧
        (fun x => G (x, t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure
          (PParabolic.euclideanBall (8 * r))]
          ((Z j t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n)) ∧
      PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p
        (PParabolic.Analysis.isOpen_euclideanBall (8 * r))
        (PParabolic.Analysis.isBounded_euclideanBall (8 * r))
        (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp)
        (P j)
        (fun t => PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap
          (Z j t)) (d j) := by
  classical
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall (8 * r)
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder D b c
  have hDopen : IsOpen D := PParabolic.Analysis.isOpen_euclideanBall (8 * r)
  have hDcompact : ∀ ρ : ℝ, IsCompact (closure (PParabolic.euclideanBall (n := n) ρ)) :=
    fun ρ => PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.isCompact_closure_euclideanBall n ρ
  have hΩopen : IsOpen Ω := by
    change IsOpen (D ×ˢ Ioo b c)
    exact hDopen.prod isOpen_Ioo
  have hΩmeas : MeasurableSet Ω := hΩopen.measurableSet
  have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c =
      volume.restrict Ω := by
    simpa only [Ω] using
      PParabolic.Regularity.LocalEnergy.Singular.Lower.cylinderMeasure_eq_restrict D b c
  have hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val :=
    PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp
  have hfiniteCylinder : IsFiniteMeasure
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c) := by
    let d1selectedPenaltyEnergyFiniteSpace : IsFiniteMeasure (volume.restrict D) :=
      isFiniteMeasure_restrict.mpr
        (PParabolic.Analysis.isBounded_euclideanBall (8 * r)).measure_lt_top.ne
    let d1selectedPenaltyEnergyFiniteTime : IsFiniteMeasure (volume.restrict (Ioo b c)) :=
      isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure]
    infer_instance
  have hfiniteΩ : IsFiniteMeasure (volume.restrict Ω) := by
    rw [← hmeasure]
    exact hfiniteCylinder
  let d1selectedPenaltyEnergyFiniteΩ : IsFiniteMeasure (volume.restrict Ω) := hfiniteΩ
  intro j
  obtain ⟨G, hEnergy, hsections, hforcing⟩ :=
    PParabolic.Internal.TierD.WeakHarnackDegenerateAeWithEnergyConstants.selected_penalty_paths_satisfy_positive_part_forcing hn p hp r b c (a j) hr hbc
      ((hψbounds j (0, 0)).1.trans (hψbounds j (0, 0)).2)
      (N j) (hN j) (ψ j) (hψsmooth j) (hψbounds j)
      (P j) (Z j) (d j) (hWit j) (w j) (hwcont j) (hwpath j) (hwbounds j)
  let Y : PParabolic.FunctionSpaces.Evolution.Time b c → PParabolic.Sobolev p hDopen :=
    fun t => PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (Z j t)
  have hfull : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness
      hn p hDopen (PParabolic.Analysis.isBounded_euclideanBall (8 * r)) hpE (P j) Y (d j) := by
    simpa only [Y, hDopen] using (hWit j).toFullEnergyWitness hpE
  have hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b c,
      (fun x => w j (x, t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (PParabolic.FunctionSpaces.Evolution.HPath.interior (P j) t :
          PParabolic.Space n → ℝ) ∧
      (fun x => G (x, t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        ((Y t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) := by
    filter_upwards [hsections] with t ht
    refine ⟨ht.1, ?_⟩
    simpa only [Y,
      PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap_snd] using ht.2
  have hpaths :=
    PParabolic.Regularity.Internal.LocalEnergy.localSourceEnergyPaths_of_fullEnergyWitness
      hfull subset_rfl le_rfl le_rfl (w j) G hshare
  have hslicePath :=
    PParabolic.Regularity.Internal.LocalEnergy.localL2Path_of_shared_hpath
      (P j) (w j) subset_rfl le_rfl le_rfl (fun t => by
        filter_upwards [hwpath j t] with x hx
        exact hx.symm)
  have hWcontΩ : ContinuousOn (w j) Ω := (hwcont j).mono (by
    intro z hz
    exact ⟨subset_closure hz.1, ⟨hz.2.1.le, hz.2.2.le⟩⟩)
  have hWmeas : AEStronglyMeasurable (w j) (volume.restrict Ω) := by
    rw [← hmeasure]
    exact hEnergy.value_memLp.aestronglyMeasurable
  have hGmeas : AEStronglyMeasurable G (volume.restrict Ω) := by
    rw [← hmeasure]
    exact hEnergy.gradient_memLp.aestronglyMeasurable
  have hWbound : ∀ᵐ z ∂volume.restrict Ω, ‖w j z‖ ≤ a j := by
    filter_upwards [ae_restrict_mem hΩmeas] with z hz
    have hbound := hwbounds j z ⟨subset_closure hz.1, ⟨hz.2.1.le, hz.2.2.le⟩⟩
    calc
      ‖w j z‖ = |w j z| := Real.norm_eq_abs _
      _ = w j z := abs_of_nonneg hbound.1
      _ ≤ a j := hbound.2
  have hbounded : MemLp (w j) (⊤ : ℝ≥0∞) (volume.restrict Ω) :=
    MemLp.of_bound hWmeas (a j) hWbound
  have hnonneg : ∀ᵐ z ∂volume.restrict Ω, 0 ≤ w j z := by
    filter_upwards [ae_restrict_mem hΩmeas] with z hz
    exact (hwbounds j z ⟨subset_closure hz.1, ⟨hz.2.1.le, hz.2.2.le⟩⟩).1
  have hraw : PParabolic.IsWeakSupersolutionWith p Ω (w j) G := by
    refine ⟨?_, ?_⟩
    · refine ⟨?_, hGmeas, ?_⟩
      · rw [← hmeasure]
        exact hEnergy.value_memLp.aestronglyMeasurable
      · intro E hEopen hEcompact s t hst hcontain
        have hcontain' : closure E ×ˢ Icc s t ⊆ D ×ˢ Ioo b c := by
          change closure E ×ˢ Icc s t ⊆ D ×ˢ Ioo b c at hcontain
          exact hcontain
        by_cases hEempty : E = ∅
        · subst E
          have hμzero : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
              (∅ : Set (PParabolic.Space n)) s t = 0 := by
            rw [PParabolic.Regularity.LocalEnergy.Singular.Lower.cylinderMeasure_eq_restrict]
            simp [PParabolic.spaceTimeCylinder]
          have hμle : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
              (∅ : Set (PParabolic.Space n)) s t ≤
                PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c := by
            rw [hμzero]
            exact bot_le
          refine ⟨hEnergy.value_memLp.mono_measure hμle,
            hEnergy.gradient_memLp.mono_measure hμle, ?_⟩
          filter_upwards with τ
          intro i φ hφsmooth hφcompact hφsupport
          simp
        · have hEne : E.Nonempty := by
            by_contra hnot
            exact hEempty (Set.not_nonempty_iff_eq_empty.mp hnot)
          obtain ⟨x, hx⟩ := hEne
          have hED : E ⊆ D := by
            intro y hy
            have hmid : (s + t) / 2 ∈ Icc s t := by
              constructor <;> linarith
            have hpair : (y, (s + t) / 2) ∈ closure E ×ˢ Icc s t :=
              ⟨subset_closure hy, hmid⟩
            exact (hcontain' hpair).1
          have htime : Ioo s t ⊆ Ioo b c := by
            intro τ hτ
            have hpair : (x, τ) ∈ closure E ×ˢ Icc s t :=
              ⟨subset_closure hx, ⟨hτ.1.le, hτ.2.le⟩⟩
            exact (hcontain' hpair).2
          exact PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict
            hEnergy hED htime
    · intro φ hφ
      have htest := hforcing φ hφ
      change 0 ≤ ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (w j) G φ.val z
        ∂volume.restrict Ω
      rw [← hmeasure]
      exact htest.2.2.1 ▸ htest.2.2.2
  refine ⟨G, hEnergy, ?_, hnonneg, ?_, hpaths, ?_, hsections, hfull⟩
  · simpa only [Ω, PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq] using hraw
  · simpa only [Ω, PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq] using hbounded
  · intro ρ hρ hρ8 t ht
    have hballs := hslicePath (PParabolic.euclideanBall ρ)
      (PParabolic.Analysis.isOpen_euclideanBall ρ) (hDcompact ρ)
      (PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.closure_euclideanBall_subset hρ8)
      t ⟨ht.1.le, ht.2⟩
    have hfilter : 𝓝[Ioo b c] t ≤ 𝓝[Ico b c] t :=
      nhdsWithin_mono _ (fun s hs => ⟨hs.1.le, hs.2⟩)
    have hlimit := hballs.2.mono_left hfilter
    exact ⟨by
      simpa only [PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq] using hballs.1,
      by simpa only [PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq] using hlimit⟩
end

end PParabolic.Internal.TierD.WeakHarnackDegenerateAeWithEnergyConstants
end
