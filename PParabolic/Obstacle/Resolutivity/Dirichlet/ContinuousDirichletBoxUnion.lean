/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
import PParabolic.Supersolutions.Classes
import PParabolic.Equation.Weak.OpenDomain
import PParabolic.Existence.HomogeneousReplacement.Degenerate.SmoothLiftingStep
import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Resolutivity.Dirichlet.OrderedLiftComparison.EnergySolution
import PParabolic.Supersolutions.Comparison.ContinuousLocalComparison
import PParabolic.Dirichlet.LipschitzCylinder.ContinuousDirichlet.SmoothSingle
import PParabolic.Equation.Weak.Basic.Restriction
import PParabolic.Obstacle.Resolutivity.Dirichlet.BarrierSandwich.NeighborhoodGraphEnergy
public import PParabolic.Obstacle.Resolutivity.Dirichlet.BoundaryApproximation.UniformLimit
import PParabolic.Obstacle.Resolutivity.Dirichlet.BoundaryApproximationLimits
import PParabolic.Comparison.Energy.BoxUnion.OrderedLiftComparison
import PParabolic.Obstacle.Resolutivity.Dirichlet.HomogeneousLocalStability
import PParabolic.Dirichlet.BoxUnion.IntervalUnions
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Tactic
import PParabolic.Obstacle.Penalty.ContinuousObstacleSource
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology
open Wiener.Evolution Wiener.Replacement Wiener.LocalEnergy.Weak

namespace Wiener.Resolutivity.Dirichlet

private def dd6_energy_representative {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a H : ℝ} (hH : 0 < H) (F : PParabolic.Existence.Replacement.SmoothLifting D a (a + H))
    (S : PParabolic.BoxUnionEnergySolution p hD hDb hH F) (z : PParabolic.Space n × ℝ) : ℝ :=
  if ht : a < z.2 ∧ z.2 < a + H then
    S.path.interior ⟨z.2, ht.1, ht.2⟩ z.1 + F.toFun z
  else 0

private theorem dd6_finite_prefix_bound {n : ℕ} {K : Set (PParabolic.Space n × ℝ)}
    (hK : IsCompact K) (v : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hv : ∀ j, ContinuousOn (v j) K) :
    ∀ J : ℕ, ∃ C : ℝ, ∀ j, j < J → ∀ z ∈ K, ‖v j z‖ ≤ C := by
  intro J
  induction J with
  | zero =>
      refine ⟨0, ?_⟩
      intro j hj
      omega
  | succ J ih =>
      obtain ⟨C, hC⟩ := ih
      obtain ⟨B, hB⟩ := (hK.image_of_continuousOn (hv J)).isBounded.exists_norm_le
      refine ⟨max C B, ?_⟩
      intro j hj z hz
      by_cases hjJ : j < J
      · exact (hC j hjJ z hz).trans (le_max_left _ _)
      · have hjEq : j = J := by omega
        subst j
        exact (hB (v J z) ⟨z, hz, rfl⟩).trans (le_max_right _ _)

private theorem dd6_uniform_bound {n : ℕ} {K : Set (PParabolic.Space n × ℝ)}
    (hK : IsCompact K) (v : ℕ → PParabolic.Space n × ℝ → ℝ) (u : PParabolic.Space n × ℝ → ℝ)
    (hv : ∀ j, ContinuousOn (v j) K) (hu : ContinuousOn u K)
    (hconv : TendstoUniformlyOn v u atTop K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ j, ∀ z ∈ K, ‖v j z‖ ≤ M := by
  obtain ⟨M₀, hM₀⟩ := (hK.image_of_continuousOn hu).isBounded.exists_norm_le
  have htail : ∀ᶠ j : ℕ in atTop, ∀ z ∈ K, dist (u z) (v j z) < 1 :=
    (Metric.tendstoUniformlyOn_iff.mp hconv) 1 one_pos
  obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp htail
  obtain ⟨C, hC⟩ := dd6_finite_prefix_bound hK v hv J
  refine ⟨max C (max M₀ 0 + 1), ?_, ?_⟩
  · have hpos : 0 ≤ max M₀ 0 + 1 := by positivity
    exact hpos.trans (le_max_right _ _)
  · intro j z hz
    by_cases hj : j < J
    · exact (hC j hj z hz).trans (le_max_left _ _)
    · have hJj : J ≤ j := by omega
      have hdist := hJ j hJj z hz
      rw [dist_eq_norm] at hdist
      have hnormU : ‖u z‖ ≤ max M₀ 0 :=
        (hM₀ (u z) ⟨z, hz, rfl⟩).trans (le_max_left _ _)
      have hnorm : ‖v j z‖ ≤ max M₀ 0 + 1 := by
        calc
          ‖v j z‖ = ‖(v j z - u z) + u z‖ := by congr 1; ring
          _ ≤ ‖v j z - u z‖ + ‖u z‖ := norm_add_le _ _
          _ ≤ 1 + max M₀ 0 := add_le_add (le_of_lt (by
            simpa only [norm_sub_rev] using hdist)) hnormU
          _ = max M₀ 0 + 1 := by ring
      exact hnorm.trans (le_max_right _ _)

private theorem dd6_restrict_weak {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) {a b T : ℝ} (_hab : a < b) (hbT : b < T)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hweak : PParabolic.IsWeakSolution p
      (PParabolic.spaceTimeCylinder D a T) u) :
    PParabolic.IsWeakSolution p (PParabolic.spaceTimeCylinder D a b) u := by
  rcases hweak with ⟨hSob, G, hG, hResidual⟩
  rcases hSob with ⟨hMeas, hLocal⟩
  rcases hG with ⟨hGMeas, hGLocal⟩
  let U : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder D a b
  let V : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder D a T
  have hUV : U ⊆ V := by
    intro z hz
    exact ⟨hz.1, hz.2.1, hz.2.2.trans hbT⟩
  have hμ : (volume : Measure (PParabolic.Space n × ℝ)).restrict U ≤
      (volume : Measure (PParabolic.Space n × ℝ)).restrict V :=
    Measure.restrict_mono hUV le_rfl
  have hSob : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p U u := by
    refine ⟨hMeas.mono_measure hμ, ?_⟩
    intro E hE s t hst hc hEU
    exact hLocal E hE s t hst hc (hEU.trans hUV)
  have hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u G := by
    refine ⟨hGMeas.mono_measure hμ, ?_⟩
    intro E hE s t hst hc hEU
    exact hGLocal E hE s t hst hc (hEU.trans hUV)
  refine ⟨hSob, G, hG, ?_⟩
  intro φ
  have hφU : tsupport φ.val ⊆ U := φ.property.2.2
  have hφV : tsupport φ.val ⊆ V := hφU.trans hUV
  let ψ : PParabolic.Analysis.smoothTestSubmodule V :=
    ⟨φ.val, φ.property.1, φ.property.2.1, hφV⟩
  have hU := PParabolic.Equation.Internal.LocalEnergy.Weak.integral_weakIntegrand_eq_integral
    p u G (φ := φ.val) hφU
  have hV := PParabolic.Equation.Internal.LocalEnergy.Weak.integral_weakIntegrand_eq_integral
    p u G (φ := φ.val) hφV
  have hmeasureU : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b =
      (volume : Measure (PParabolic.Space n × ℝ)).restrict U := by
    change (volume.restrict D).prod (volume.restrict (Ioo a b)) =
      (volume : Measure (PParabolic.Space n × ℝ)).restrict (D ×ˢ Ioo a b)
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hmeasureV : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a T =
      (volume : Measure (PParabolic.Space n × ℝ)).restrict V := by
    change (volume.restrict D).prod (volume.restrict (Ioo a T)) =
      (volume : Measure (PParabolic.Space n × ℝ)).restrict (D ×ˢ Ioo a T)
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hUglobal : (∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y) =
      ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y ∂(volume.prod volume) := by
    rw [← hmeasureU]
    exact hU
  have hVglobal : (∫ y in V, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y) =
      ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y ∂(volume.prod volume) := by
    rw [← hmeasureV]
    exact hV
  calc
    (∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y) =
        ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y ∂(volume.prod volume) := hUglobal
    _ = ∫ y in V, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y := hVglobal.symm
    _ = 0 := hResidual ψ

private theorem dd6_sections_eq_ae {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ}
    (f g : PParabolic.Space n × ℝ → ℝ)
    (hf : AEStronglyMeasurable f (volume.restrict (D ×ˢ Ioo a b)))
    (hg : AEStronglyMeasurable g (volume.restrict (D ×ˢ Ioo a b)))
    (hfg : ∀ᵐ t ∂(volume.restrict (Ioo a b)),
      (fun x => f (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => g (x,t))) :
    f =ᵐ[volume.restrict (D ×ˢ Ioo a b)] g := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure D
  let ν := (volume : Measure ℝ).restrict (Ioo a b)
  have hμν : μ.prod ν = (volume : Measure (PParabolic.Space n × ℝ)).restrict
      (D ×ˢ Ioo a b) := by
    simp only [μ, ν, PParabolic.FunctionSpaces.spatialMeasure, Measure.prod_restrict, Measure.volume_eq_prod]
  have hf' : AEStronglyMeasurable f (μ.prod ν) := by rw [hμν]; exact hf
  have hg' : AEStronglyMeasurable g (μ.prod ν) := by rw [hμν]; exact hg
  let F := hf'.mk f
  let G := hg'.mk g
  have hF : f =ᵐ[μ.prod ν] F := hf'.ae_eq_mk
  have hG : g =ᵐ[μ.prod ν] G := hg'.ae_eq_mk
  have hFs := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hF
  have hGs := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hG
  have hsections : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, F (x,t) = G (x,t) := by
    filter_upwards [hfg, hFs, hGs] with t hfgt hFt hGt
    filter_upwards [hfgt, hFt, hGt] with x hfgx hFx hGx
    exact hFx.symm.trans (hfgx.trans hGx)
  have hset : MeasurableSet {z : PParabolic.Space n × ℝ | F z = G z} :=
    hf'.stronglyMeasurable_mk.measurableSet_eq_fun hg'.stronglyMeasurable_mk
  have hprod : ∀ᵐ z ∂(μ.prod ν), F z = G z :=
    (Measure.ae_prod_iff_ae_ae hset).2 ((Measure.ae_ae_comm hset).2 hsections)
  have hEq : f =ᵐ[μ.prod ν] g := by
    filter_upwards [hF, hprod, hG] with z hFz hFGz hGz
    exact hFz.trans (hFGz.trans hGz.symm)
  rw [hμν] at hEq
  exact hEq

private theorem dd6_solution_order {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (a b : ℝ) (hab : a < b)
    (v w : PParabolic.Space n × ℝ → ℝ)
    (hvC : ContinuousOn v (closure D ×ˢ Icc a b))
    (hwC : ContinuousOn w (closure D ×ˢ Icc a b))
    (hv : PParabolic.IsWeakSolution p (PParabolic.spaceTimeCylinder D a b) v)
    (hw : PParabolic.IsWeakSolution p (PParabolic.spaceTimeCylinder D a b) w)
    (hbd : ∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b), v z ≤ w z) :
    (∃ Gv Gw : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
        (PParabolic.spaceTimeCylinder D a b) v Gv ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule
          (PParabolic.spaceTimeCylinder D a b),
        ∫ y in PParabolic.spaceTimeCylinder D a b,
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v Gv φ y = 0) ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule
          (PParabolic.spaceTimeCylinder D a b),
        (∀ y, 0 ≤ φ.val y) →
        (∫ y in PParabolic.spaceTimeCylinder D a b,
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v Gv φ y) ≤ 0) ∧
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
        (PParabolic.spaceTimeCylinder D a b) w Gw ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule
          (PParabolic.spaceTimeCylinder D a b),
        ∫ y in PParabolic.spaceTimeCylinder D a b,
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p w Gw φ y = 0) ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule
          (PParabolic.spaceTimeCylinder D a b),
        (∀ y, 0 ≤ φ.val y) →
        0 ≤ ∫ y in PParabolic.spaceTimeCylinder D a b,
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p w Gw φ y)) ∧
    (∀ z ∈ closure D ×ˢ Icc a b, v z ≤ w z) := by
  rcases hv with ⟨hLocalV, Gv, hGv, hEqv⟩
  rcases hw with ⟨hLocalW, Gw, hGw, hEqw⟩
  have hvSub : PParabolic.IsWeakSubsolution p
      (PParabolic.spaceTimeCylinder D a b) v := by
    refine ⟨hLocalV, Gv, hGv, ?_⟩
    intro φ _hφ
    rw [hEqv φ]
  have hwSuper : PParabolic.IsWeakSupersolution p
      (PParabolic.spaceTimeCylinder D a b) w := by
    refine ⟨hLocalW, Gw, hGw, ?_⟩
    intro φ _hφ
    rw [hEqw φ]
  refine ⟨?_, PParabolic.Supersolutions.Internal.Comparison.continuous_local_subsuper_order p D hD hDb a b hab
    v w hvC hwC hvSub hwSuper hbd⟩
  refine ⟨Gv, Gw, hGv, hEqv, ?_, hGw, hEqw, ?_⟩
  · intro φ _hφ
    rw [hEqv φ]
  · intro φ _hφ
    rw [hEqw φ]

private theorem dd6_box_union_open {n N : ℕ}
    (lo hi : Fin N → PParabolic.Space n) (D : Set (PParabolic.Space n))
    (hDbox : D = ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) : IsOpen D := by
  rw [hDbox]
  exact isOpen_iUnion (fun j => PParabolic.Equation.Internal.Comparison.spatialBox_isOpen _ _)

private theorem dd6_box_union_bounded {n N : ℕ}
    (lo hi : Fin N → PParabolic.Space n) (D : Set (PParabolic.Space n))
    (hDbox : D = ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) :
    Bornology.IsBounded D := by
  rw [hDbox]
  exact Bornology.isBounded_iUnion.mpr (fun j =>
    (PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact (lo j) (hi j)).isBounded.subset
      subset_closure)

private theorem dd6_single_composition {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (a b H : ℝ) (hab : a < b) (hH : 0 < H) (hbH : b < a + H)
    (F : ℕ → PParabolic.Existence.Replacement.SmoothLifting D a (a + H))
    (S : ∀ j, PParabolic.BoxUnionEnergySolution p hD hDb hH (F j))
    (v : ℕ → PParabolic.Space n × ℝ → ℝ) (u : PParabolic.Space n × ℝ → ℝ)
    (hvC : ∀ j, ContinuousOn (v j) (closure D ×ˢ Icc a b))
    (_hvBoundary : ∀ j (z : PParabolic.Space n × ℝ) (_hz : z ∈
      (closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a b)),
      v j z = (F j).toFun z)
    (hvRep : ∀ j, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => dd6_energy_representative hD hDb hH (F j) (S j) (x,t.val)))
    (hconv : TendstoUniformlyOn v u atTop (closure D ×ˢ Icc a b))
    (huC : ContinuousOn u (closure D ×ˢ Icc a b)) :
    (∀ j, PParabolic.IsWeakSolution p
      (PParabolic.spaceTimeCylinder D a b) (v j)) ∧
    (∃ M : ℝ, 0 ≤ M ∧ ∀ j, ∀ z ∈ closure D ×ˢ Icc a b,
      ‖v j z‖ ≤ M) ∧
    (∀ K' : Set (PParabolic.Space n × ℝ), IsCompact K' →
      K' ⊆ PParabolic.spaceTimeCylinder D a b →
      TendstoUniformlyOn v u atTop K') ∧
    PParabolic.IsWeakSolution p
      (PParabolic.spaceTimeCylinder D a b) u := by
  let K : Set (PParabolic.Space n × ℝ) := closure D ×ˢ Icc a b
  let U : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder D a b
  let T : ℝ := a + H
  have hT : b < T := by simpa [T] using hbH
  have hK : IsCompact K := by
    dsimp [K]
    exact hDb.isCompact_closure.prod isCompact_Icc
  have hUopen : IsOpen U := by
    dsimp [U, PParabolic.spaceTimeCylinder]
    exact hD.prod isOpen_Ioo
  have hUK : U ⊆ K := by
    intro z hz
    rcases z with ⟨x, t⟩
    exact ⟨subset_closure hz.1, ⟨hz.2.1.le, hz.2.2.le⟩⟩
  have htime : Ioo a b ⊆ Ioo a T := by
    intro t ht
    exact ⟨ht.1, ht.2.trans hT⟩
  have hWeak : ∀ j, PParabolic.IsWeakSolution p U (v j) := by
    intro j
    obtain ⟨raw, G, hEnergy, hWeakFull, _hCoherent, hShare⟩ :=
      PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dd2_energy_lift_isWeakSolutionOn p hD hDb hH (F j) (S j)
    have hRawTime : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a T,
        (fun x => raw (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => dd6_energy_representative hD hDb hH (F j) (S j) (x,t.val)) := by
      filter_upwards [hShare] with t ht
      have htRange : a < t.val ∧ t.val < a + H := by
        exact ⟨t.property.1, by simpa [T] using t.property.2⟩
      have hFormula :
          (fun x => (S j).path.interior t x + (F j).toFun (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
            (fun x => dd6_energy_representative hD hDb hH (F j) (S j) (x,t.val)) :=
        Eventually.of_forall (fun x => by
          change (S j).path.interior t x + (F j).toFun (x,t.val) =
            (if ht : a < t.val ∧ t.val < a + H then
              (S j).path.interior ⟨t.val, ht.1, ht.2⟩ x + (F j).toFun (x,t.val)
             else 0)
          rw [dif_pos htRange])
      exact ht.1.trans hFormula
    have hRawFull : ∀ᵐ t ∂(volume.restrict (Ioo a T)),
        (fun x => raw (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => dd6_energy_representative hD hDb hH (F j) (S j) (x,t)) :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp hRawTime
    have hRawSmall : ∀ᵐ t ∂(volume.restrict (Ioo a b)),
        (fun x => raw (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => dd6_energy_representative hD hDb hH (F j) (S j) (x,t)) :=
      ae_mono (Measure.restrict_mono htime le_rfl) hRawFull
    have hvFormula : ∀ᵐ t ∂(volume.restrict (Ioo a b)),
        (fun x => v j (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => dd6_energy_representative hD hDb hH (F j) (S j) (x,t)) := by
      have hvTime : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
          (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
            (fun x => dd6_energy_representative hD hDb hH (F j) (S j) (x,t.val)) := hvRep j
      exact PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp hvTime
    have hSections : ∀ᵐ t ∂(volume.restrict (Ioo a b)),
        (fun x => raw (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => v j (x,t)) := by
      filter_upwards [hRawSmall, hvFormula] with t hRaw hV
      filter_upwards [hRaw, hV] with x hx hy
      exact hx.trans hy.symm
    have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b =
        (volume : Measure (PParabolic.Space n × ℝ)).restrict U := by
      change (volume.restrict D).prod (volume.restrict (Ioo a b)) =
        (volume : Measure (PParabolic.Space n × ℝ)).restrict (D ×ˢ Ioo a b)
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    have htimeMeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b ≤
        PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a T :=
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono subset_rfl htime
    have hRawMeas : AEStronglyMeasurable raw (volume.restrict U) := by
      rw [← hmeasure]
      exact hEnergy.value_memLp.aestronglyMeasurable.mono_measure htimeMeasure
    have hvMeas : AEStronglyMeasurable (v j) (volume.restrict U) := by
      have hMK : MeasurableSet K := hK.isClosed.measurableSet
      have hOnK : AEStronglyMeasurable (v j) (volume.restrict K) :=
        (hvC j).aestronglyMeasurable hMK
      exact hOnK.mono_measure (Measure.restrict_mono hUK le_rfl)
    have hEq : raw =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b] v j := by
      rw [hmeasure]
      exact dd6_sections_eq_ae raw (v j) hRawMeas hvMeas hSections
    have hEnergySmall : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b raw G :=
      (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict (h := hEnergy) subset_rfl htime)
    have hWeakSmall := PParabolic.IsWeakSolution.congr_ae_of_full_energy
      hD (dd6_restrict_weak p D hab hT raw hWeakFull) hEnergySmall hEq
    exact hWeakSmall.2
  have hbound := dd6_uniform_bound hK v u hvC huC hconv
  have hlocalConv : ∀ K' : Set (PParabolic.Space n × ℝ), IsCompact K' → K' ⊆ U →
      TendstoUniformlyOn v u atTop K' := by
    intro K' hK' hK'U
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hconv ε hε] with j hj
    intro z hz
    exact hj z (hUK (hK'U hz))
  have hboundAE : ∃ M : ℝ, 0 ≤ M ∧ ∀ j, ∀ᵐ z ∂volume.restrict U,
      ‖v j z‖ ≤ M := by
    rcases hbound with ⟨M, hM0, hM⟩
    refine ⟨M, hM0, ?_⟩
    intro j
    filter_upwards [ae_restrict_mem hUopen.measurableSet] with z hz
    exact hM j z (hUK hz)
  obtain ⟨G, hWeakLimit, _hGrad⟩ :=
    PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dd5_homogeneous_stability hn p (by
      dsimp [U, PParabolic.spaceTimeCylinder]
      exact hD.prod isOpen_Ioo) v hWeak hboundAE u hlocalConv
  exact ⟨hWeak, hbound, hlocalConv, hWeakLimit⟩

/-- Composition of homogeneous stability with comparison, given a source
family and its representatives. -/
private theorem dd6_compose_limit_of_data {n N : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (lo hi : Fin N → PParabolic.Space n) (_hbox : ∀ j i, lo j i < hi j i)
    (_hfaces : ∀ i, Function.Injective (fun q : Fin N × Bool =>
      if q.2 then hi q.1 i else lo q.1 i))
    (D : Set (PParabolic.Space n)) (hD : D = ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j))
    (a b : ℝ) (hab : a < b)
    (datum : {z : PParabolic.Space n × ℝ // z ∈
      (closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a b)} → ℝ)
    (_hdatum : Continuous datum)
    (H : ℝ) (hH : 0 < H) (hbH : b < a + H)
    (E : PParabolic.Space n × ℝ → ℝ)
    (hECont : ContinuousOn E (closure D ×ˢ Icc a (a + H)))
    (hEBoundary : ∀ (z : PParabolic.Space n × ℝ) (hz : z ∈
      (closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a b)),
      E z = datum ⟨z, hz⟩)
    (F : ℕ → PParabolic.Existence.Replacement.SmoothLifting D a (a + H))
    (hFsmooth : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (F j).toFun)
    (hFconv : TendstoUniformlyOn (fun j => (F j).toFun) E atTop
      (closure D ×ˢ Icc a (a + H)))
    (S : ∀ j, PParabolic.BoxUnionEnergySolution p (by
      rw [hD]
      exact isOpen_iUnion (fun j => PParabolic.Equation.Internal.Comparison.spatialBox_isOpen _ _)) (by
      rw [hD]
      exact Bornology.isBounded_iUnion.mpr (fun j =>
        (PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact (lo j) (hi j)).isBounded.subset
          subset_closure)) hH (F j))
    (v : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hvC : ∀ j, ContinuousOn (v j) (closure D ×ˢ Icc a b))
    (hvBoundary : ∀ j (z : PParabolic.Space n × ℝ) (_hz : z ∈
      (closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a b)),
      v j z = (F j).toFun z)
    (hvRep : ∀ j, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => if ht : a < t.val ∧ t.val < a + H then
          (S j).path.interior ⟨t.val, ht.1, ht.2⟩ x + (F j).toFun (x,t.val)
        else 0))
    (u : PParabolic.Space n × ℝ → ℝ)
    (hconv : TendstoUniformlyOn v u atTop (closure D ×ˢ Icc a b))
    (huC : ContinuousOn u (closure D ×ˢ Icc a b))
    (huBoundary : ∀ (z : PParabolic.Space n × ℝ) (hz : z ∈
      (closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a b)),
      u z = datum ⟨z, hz⟩) :
    ContinuousOn E (closure D ×ˢ Icc a (a + H)) ∧
    (∀ (z : PParabolic.Space n × ℝ) (hz : z ∈
      (closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a b)),
      E z = datum ⟨z, hz⟩) ∧
    (∀ j, ContDiff ℝ (⊤ : ℕ∞) (F j).toFun) ∧
    TendstoUniformlyOn (fun j => (F j).toFun) E atTop
      (closure D ×ˢ Icc a (a + H)) ∧
    (∀ j, ContinuousOn (v j) (closure D ×ˢ Icc a b)) ∧
    (∀ j (z : PParabolic.Space n × ℝ) (_hz : z ∈
      (closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a b)),
      v j z = (F j).toFun z) ∧
    TendstoUniformlyOn v u atTop (closure D ×ˢ Icc a b) ∧
    ContinuousOn u (closure D ×ˢ Icc a b) ∧
    (∀ (z : PParabolic.Space n × ℝ) (hz : z ∈
      (closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a b)),
      u z = datum ⟨z, hz⟩) ∧
    (∀ j, PParabolic.IsWeakSolution p
      (PParabolic.spaceTimeCylinder D a b) (v j)) ∧
    (∃ M : ℝ, 0 ≤ M ∧ ∀ j, ∀ z ∈ closure D ×ˢ Icc a b,
      ‖v j z‖ ≤ M) ∧
    (∀ K' : Set (PParabolic.Space n × ℝ), IsCompact K' →
      K' ⊆ PParabolic.spaceTimeCylinder D a b →
      TendstoUniformlyOn v u atTop K') ∧
    PParabolic.IsWeakSolution p
      (PParabolic.spaceTimeCylinder D a b) u ∧
    (∀ w, ContinuousOn w (closure D ×ˢ Icc a b) →
      PParabolic.IsWeakSolution p (PParabolic.spaceTimeCylinder D a b) w →
      (∀ (z : PParabolic.Space n × ℝ) (hz : z ∈
        (closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a b)),
        w z = datum ⟨z, hz⟩) →
      ∀ z ∈ closure D ×ˢ Icc a b, w z = u z) ∧
    (∀ v w : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn v (closure D ×ˢ Icc a b) →
      ContinuousOn w (closure D ×ˢ Icc a b) →
      PParabolic.IsWeakSolution p (PParabolic.spaceTimeCylinder D a b) v →
      PParabolic.IsWeakSolution p (PParabolic.spaceTimeCylinder D a b) w →
      (∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b), v z ≤ w z) →
      (∃ Gv Gw : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
          (PParabolic.spaceTimeCylinder D a b) v Gv ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D a b),
          ∫ y in PParabolic.spaceTimeCylinder D a b,
            PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v Gv φ y = 0) ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D a b),
          (∀ y, 0 ≤ φ.val y) →
          (∫ y in PParabolic.spaceTimeCylinder D a b,
            PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v Gv φ y) ≤ 0) ∧
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
          (PParabolic.spaceTimeCylinder D a b) w Gw ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D a b),
          ∫ y in PParabolic.spaceTimeCylinder D a b,
            PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p w Gw φ y = 0) ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D a b),
          (∀ y, 0 ≤ φ.val y) →
          0 ≤ ∫ y in PParabolic.spaceTimeCylinder D a b,
            PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p w Gw φ y)) ∧
      (∀ z ∈ closure D ×ˢ Icc a b, v z ≤ w z)) := by
  have hDopen : IsOpen D := by
    rw [hD]
    exact isOpen_iUnion (fun j => PParabolic.Equation.Internal.Comparison.spatialBox_isOpen _ _)
  have hDb : Bornology.IsBounded D := by
    rw [hD]
    exact Bornology.isBounded_iUnion.mpr (fun j =>
      (PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact (lo j) (hi j)).isBounded.subset
        subset_closure)
  obtain ⟨hWeak, hBound, hLocal, hWeakLimit⟩ :=
    dd6_single_composition hn p D hDopen hDb a b H hab hH hbH F S v u hvC
      hvBoundary hvRep hconv huC
  have hComparison := dd6_solution_order p D hDopen hDb a b hab
  have hUnique : ∀ w, ContinuousOn w (closure D ×ˢ Icc a b) →
      PParabolic.IsWeakSolution p (PParabolic.spaceTimeCylinder D a b) w →
      (∀ (z : PParabolic.Space n × ℝ) (hz : z ∈
        (closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a b)),
        w z = datum ⟨z, hz⟩) →
      ∀ z ∈ closure D ×ˢ Icc a b, w z = u z := by
    intro w hwC hwWeak hwBoundary z hz
    have hbd₁ : ∀ y ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b),
        u y ≤ w y := by
      intro y hy
      rw [huBoundary y hy, hwBoundary y hy]
    have hbd₂ : ∀ y ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b),
        w y ≤ u y := by
      intro y hy
      rw [hwBoundary y hy, huBoundary y hy]
    have h₁ := hComparison u w huC hwC hWeakLimit hwWeak hbd₁
    have h₂ := hComparison w u hwC huC hwWeak hWeakLimit hbd₂
    exact le_antisymm (h₂.2 z hz) (h₁.2 z hz)
  exact ⟨hECont, hEBoundary, hFsmooth, hFconv, hvC, hvBoundary,
    hconv, huC, huBoundary, hWeak, hBound, hLocal, hWeakLimit, hUnique,
    hComparison⟩

/-- Continuous boundary data on a finite union of boxes admit smooth
approximating lifts and corresponding energy solutions whose corrected weak
solutions converge uniformly to a continuous weak solution with the prescribed
boundary values, uniqueness, and comparison. -/
private theorem dd6_compose_limit {n N : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (lo hi : Fin N → PParabolic.Space n) (_hbox : ∀ j i, lo j i < hi j i)
    (_hfaces : ∀ i, Function.Injective (fun q : Fin N × Bool =>
      if q.2 then hi q.1 i else lo q.1 i))
    (D : Set (PParabolic.Space n)) (hDbox : D = ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j))
    (a b : ℝ) (hab : a < b)
    (datum : {z : PParabolic.Space n × ℝ // z ∈ PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157Boundary D a b} → ℝ)
    (_hdatum : Continuous datum) :
    let H : ℝ := (b-a)+1
    ∃ hDopen : IsOpen D,
    ∃ hDb : Bornology.IsBounded D,
    ∃ E : PParabolic.Space n × ℝ → ℝ,
    ∃ F : ℕ → PParabolic.Existence.Replacement.SmoothLifting D a (a + H),
    ∃ S : ∀ j, PParabolic.BoxUnionEnergySolution p hDopen hDb (by linarith [hab]) (F j),
    ∃ v : ℕ → PParabolic.Space n × ℝ → ℝ,
    ∃ u : PParabolic.Space n × ℝ → ℝ,
    ContinuousOn E (closure D ×ˢ Icc a (a + H)) ∧
    (∀ (z : PParabolic.Space n × ℝ) (hz : z ∈
      (closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a b)),
      E z = datum ⟨z, hz⟩) ∧
    (∀ j, ContDiff ℝ (⊤ : ℕ∞) ((F j).toFun)) ∧
    TendstoUniformlyOn (fun j => (F j).toFun) E atTop
      (closure D ×ˢ Icc a (a + H)) ∧
    (∀ j, ContinuousOn (v j) (closure D ×ˢ Icc a b)) ∧
    (∀ j (z : PParabolic.Space n × ℝ) (_hz : z ∈
      (closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a b)),
      v j z = (F j).toFun z) ∧
    (∀ j, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => if ht : a < t.val ∧ t.val < a + H then
          (S j).path.interior ⟨t.val, ht.1, ht.2⟩ x +
            (F j).toFun (x,t.val)
          else 0)) ∧
    TendstoUniformlyOn v u atTop (closure D ×ˢ Icc a b) ∧
    ContinuousOn u (closure D ×ˢ Icc a b) ∧
    (∀ (z : PParabolic.Space n × ℝ) (hz : z ∈
      (closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a b)),
      u z = datum ⟨z, hz⟩) ∧
    (∀ j, PParabolic.IsWeakSolution p
      (PParabolic.spaceTimeCylinder D a b) (v j)) ∧
    (∃ M : ℝ, 0 ≤ M ∧ ∀ j, ∀ z ∈ closure D ×ˢ Icc a b,
      ‖v j z‖ ≤ M) ∧
    (∀ K' : Set (PParabolic.Space n × ℝ), IsCompact K' →
      K' ⊆ PParabolic.spaceTimeCylinder D a b →
      TendstoUniformlyOn v u atTop K') ∧
    PParabolic.IsWeakSolution p
      (PParabolic.spaceTimeCylinder D a b) u ∧
    (∀ w, ContinuousOn w (closure D ×ˢ Icc a b) →
      PParabolic.IsWeakSolution p (PParabolic.spaceTimeCylinder D a b) w →
      (∀ (z : PParabolic.Space n × ℝ) (hz : z ∈
        (closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a b)),
        w z = datum ⟨z, hz⟩) →
      ∀ z ∈ closure D ×ˢ Icc a b, w z = u z) ∧
    (∀ v w : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn v (closure D ×ˢ Icc a b) →
      ContinuousOn w (closure D ×ˢ Icc a b) →
      PParabolic.IsWeakSolution p (PParabolic.spaceTimeCylinder D a b) v →
      PParabolic.IsWeakSolution p (PParabolic.spaceTimeCylinder D a b) w →
      (∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b), v z ≤ w z) →
      (∃ Gv Gw : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
          (PParabolic.spaceTimeCylinder D a b) v Gv ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D a b),
          ∫ y in PParabolic.spaceTimeCylinder D a b,
            PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v Gv φ y = 0) ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D a b),
          (∀ y, 0 ≤ φ.val y) →
          (∫ y in PParabolic.spaceTimeCylinder D a b,
            PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v Gv φ y) ≤ 0) ∧
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
          (PParabolic.spaceTimeCylinder D a b) w Gw ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D a b),
          ∫ y in PParabolic.spaceTimeCylinder D a b,
            PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p w Gw φ y = 0) ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D a b),
          (∀ y, 0 ≤ φ.val y) →
          0 ≤ ∫ y in PParabolic.spaceTimeCylinder D a b,
            PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p w Gw φ y)) ∧
      (∀ z ∈ closure D ×ˢ Icc a b, v z ≤ w z)) := by
  classical
  have hDopen : IsOpen D := dd6_box_union_open lo hi D hDbox
  have hDb : Bornology.IsBounded D := dd6_box_union_bounded lo hi D hDbox
  let hParent := PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dd4_parent_composition hn p lo hi _hbox
    _hfaces D hDbox hDopen hDb a b hab datum _hdatum
  let E : PParabolic.Space n × ℝ → ℝ := Classical.choose hParent
  have hParentSpec1 := Classical.choose_spec hParent
  let G : ℕ → PParabolic.Space n × ℝ → ℝ := Classical.choose hParentSpec1
  have hParentSpec2 := Classical.choose_spec hParentSpec1
  let F : ℕ → PParabolic.Existence.Replacement.SmoothLifting D a (a + ((b-a)+1)) :=
    Classical.choose hParentSpec2
  have hParentSpec3 := Classical.choose_spec hParentSpec2
  rcases hParentSpec3 with ⟨heCont,heBoundary,hGsmoothExists⟩
  let hGsmooth := Classical.choose hGsmoothExists
  have hParentSpec4 := Classical.choose_spec hGsmoothExists
  rcases hParentSpec4 with ⟨hFtoG,hGconv,_hGboundary,hRest⟩
  let H : ℝ := (b-a)+1
  have hH : 0 < H := by dsimp [H]; linarith [hab]
  have hbH : b < a + H := by dsimp [H]; linarith [hab]
  have hEnd : a + H = b + 1 := by dsimp [H]; ring
  let S : ∀ j, PParabolic.BoxUnionEnergySolution p hDopen hDb hH (F j) :=
    Classical.choose hRest
  have hRest1 := Classical.choose_spec hRest
  let u₀ : ℕ → PParabolic.Space n × ℝ → ℝ := Classical.choose hRest1
  have hRest2 := Classical.choose_spec hRest1
  let v₀ : ℕ → PParabolic.Space n × ℝ → ℝ := Classical.choose hRest2
  have hRest3 := Classical.choose_spec hRest2
  let v : ℕ → PParabolic.Space n × ℝ → ℝ := Classical.choose hRest3
  have hRest4 := Classical.choose_spec hRest3
  let u : PParabolic.Space n × ℝ → ℝ := Classical.choose hRest4
  have hFields := (Classical.choose_spec hRest4).1
  have hTail := (Classical.choose_spec hRest4).2
  rcases hTail with ⟨_hEssSup,_hInteriorBound,_hClosedBound,_hFCauchy,
    _hWCauchy,huLimitCont,hUniform,hLimitBoundary,_hEnergyUnique,
    _hAllRepresentatives⟩
  have hECont : ContinuousOn E (closure D ×ˢ Icc a (a + H)) :=
    heCont.continuousOn.mono (Set.subset_univ _)
  have hEBoundary : ∀ (z : PParabolic.Space n × ℝ)
      (hz : z ∈ (closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a b)),
      E z = datum ⟨z,hz⟩ := by
    intro z hz
    exact heBoundary ⟨z,hz⟩
  have hFsmooth : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (F j).toFun := by
    intro j
    rw [hFtoG j]
    exact hGsmooth j
  have hFconv : TendstoUniformlyOn (fun j => (F j).toFun) E atTop
      (closure D ×ˢ Icc a (a + H)) := by
    have hGconv' : TendstoUniformlyOn G E atTop
        (closure D ×ˢ Icc a (a + H)) := by
      simpa only [hEnd] using hGconv
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    obtain ⟨J,hJ⟩ := Filter.eventually_atTop.mp
      ((Metric.tendstoUniformlyOn_iff.mp hGconv') ε hε)
    refine Filter.eventually_atTop.2 ⟨J,?_⟩
    intro j hj z hz
    have hh := hJ j hj z hz
    rw [hFtoG j]
    exact hh
  have hRepW : ∀ j, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => if ht : a < t.val ∧ t.val < a + H then
          (S j).path.interior ⟨t.val, ht.1, ht.2⟩ x + (F j).toFun (x,t.val)
          else 0) := by
    intro j
    rcases hFields j with ⟨_hweak,hRep,_hVcont,hVAe,_hVuniq,
      _hWboundary,_hWcont,hWinside⟩
    have hT : b ≤ a + ((b-a)+1) := by linarith [hab]
    have hCY : D ×ˢ Ioo a b ⊆ PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedInterior D a (a + ((b-a)+1)) := by
      intro z hz
      rcases z with ⟨x,t⟩
      rcases hz with ⟨hx,ht⟩
      exact ⟨hx, ht.1, lt_of_lt_of_le ht.2 hT⟩
    have hCK : D ×ˢ Ioo a b ⊆ PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ClosedCylinder D a b := by
      intro z hz
      rcases z with ⟨x,t⟩
      rcases hz with ⟨hx,ht⟩
      exact ⟨subset_closure hx, ⟨ht.1.le, ht.2.le⟩⟩
    have hpoint : ∀ z ∈ D ×ˢ Ioo a b, v j z = v₀ j z := by
      intro z hz
      exact hWinside z (hCK hz) (hCY hz)
    have hWV : v j =ᵐ[volume.restrict (D ×ˢ Ioo a b)] v₀ j := by
      filter_upwards [ae_restrict_mem (hDopen.prod isOpen_Ioo).measurableSet] with z hz
      exact hpoint z hz
    have hVU : v₀ j =ᵐ[volume.restrict (D ×ˢ Ioo a b)] u₀ j := by
      have hLarge : v₀ j =ᵐ[volume.restrict
          (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedInterior D a (a + ((b-a)+1)))] u₀ j := hVAe
      exact ae_mono (Measure.restrict_mono hCY le_rfl) hLarge
    have hWU := hWV.trans hVU
    have hProduct : (PParabolic.FunctionSpaces.spatialMeasure D).prod (volume.restrict (Ioo a b)) =
        volume.restrict (D ×ˢ Ioo a b) := by
      simp only [PParabolic.FunctionSpaces.spatialMeasure, Measure.prod_restrict, Measure.volume_eq_prod]
    rw [← hProduct] at hWU
    have hSections : ∀ᵐ t ∂volume.restrict (Ioo a b),
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, v j (x,t) = u₀ j (x,t) :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hWU
    have hSectionsTime : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, v j (x,t.val) = u₀ j (x,t.val) :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr hSections
    have hRepShort : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
        (fun x => u₀ j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => (S j).path.interior
            (PParabolic.Existence.Evolution.horizonTimeInclusion hT t) x +
            (F j).toFun (x,t.val)) := by
      have hTinc := QuasiMeasurePreserving.ae
        (PParabolic.Existence.Internal.Evolution.quasiMeasurePreserving_horizonTimeInclusion
          (b := a) (T₁ := b) (T₂ := a + ((b-a)+1)) hT) hRep
      filter_upwards [hTinc] with t ht
      have htval :
          (PParabolic.Existence.Evolution.horizonTimeInclusion hT t).val = t.val := rfl
      simpa only [htval] using ht
    filter_upwards [hSectionsTime,hRepShort] with t hwu hu
    have ht : a < t.val ∧ t.val < a + H :=
      ⟨t.property.1, lt_trans t.property.2 (by linarith [hab])⟩
    have hteq : PParabolic.Existence.Evolution.horizonTimeInclusion hT t =
        (⟨t.val, ht.1, lt_of_lt_of_le t.property.2 hT⟩ :
          PParabolic.FunctionSpaces.Evolution.Time a (a + ((b-a)+1))) := rfl
    filter_upwards [hwu,hu] with x hwux hux
    simpa only [dif_pos ht, hteq] using hwux.trans hux
  have hhvC : ∀ j, ContinuousOn (v j) (closure D ×ˢ Icc a b) := by
    intro j
    have hWcont : ContinuousOn (v j) (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ClosedCylinder D a b) := by
      rcases hFields j with ⟨_hweak,_hRep,_hVcont,_hVAe,_hVuniq,
        _hWboundary,hWcont,_hWinside⟩
      change ContinuousOn (v j) (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ClosedCylinder D a b) at hWcont
      exact hWcont
    change ContinuousOn (v j) (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ClosedCylinder D a b)
    exact hWcont
  have hhvBoundary : ∀ j (z : PParabolic.Space n × ℝ) (_hz : z ∈
      (closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a b)),
      v j z = (F j).toFun z := by
    intro j z hz
    rcases hFields j with ⟨_hweak,_hRep,_hVcont,_hVAe,_hVuniq,
      hWboundary,_hWcont,_hWinside⟩
    exact hWboundary z (by simpa only [PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157Boundary] using hz)
  have hconvRn : TendstoUniformlyOn v u atTop (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ClosedCylinder D a b) := by
    exact hUniform
  have hconv : TendstoUniformlyOn v u atTop (closure D ×ˢ Icc a b) := by
    change TendstoUniformlyOn v u atTop (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ClosedCylinder D a b)
    exact hconvRn
  have huBoundary : ∀ (z : PParabolic.Space n × ℝ)
      (hz : z ∈ (closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a b)),
      u z = datum ⟨z,hz⟩ := by
    intro z hz
    exact hLimitBoundary ⟨z, by simpa only [PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157Boundary] using hz⟩
  have hComposition := dd6_compose_limit_of_data hn p lo hi _hbox _hfaces D hDbox a b hab
    datum _hdatum H hH hbH E hECont hEBoundary F hFsmooth hFconv S v hhvC
    hhvBoundary hRepW u hconv huLimitCont huBoundary
  rcases hComposition with ⟨hEContOut,hEBoundaryOut,_hFsmoothOut,hFconvOut,
    hvCOut,hvBoundaryOut,hconvOut,huCOut,huBoundaryOut,hWeakOut,hBoundOut,
    hLocalOut,hWeakLimitOut,hUniqueOut,hComparisonOut⟩
  exact ⟨hDopen,hDb,E,F,S,v,u,hEContOut,hEBoundaryOut,hFsmooth,
    hFconvOut,hvCOut,hvBoundaryOut,hRepW,hconvOut,huCOut,huBoundaryOut,hWeakOut,
    hBoundOut,hLocalOut,hWeakLimitOut,hUniqueOut,hComparisonOut⟩
/-- Existence and uniqueness of a continuous weak solution of the Dirichlet
problem on a finite union of boxes for every continuous datum on the parabolic
boundary, together with comparison for ordered pairs of data. -/
theorem _root_.PParabolic.Obstacle.Internal.Legacy.Resolutivity.Dirichlet.existsUnique_continuous_dirichlet_box_union {n N : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) (lo hi : Fin N → PParabolic.Space n) (_hbox : ∀ j i, lo j i < hi j i)
    (_hfaces : ∀ i, Function.Injective (fun q : Fin N × Bool =>
      if q.2 then hi q.1 i else lo q.1 i))
    (D : Set (PParabolic.Space n)) (hDbox : D = ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j))
    (a b : ℝ) (hab : a < b) :
    (∀ (datum : {z : PParabolic.Space n × ℝ // z ∈
        (closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a b)} → ℝ)
      (_hdatum : Continuous datum),
      ∃ u : PParabolic.Space n × ℝ → ℝ,
        ContinuousOn u (closure D ×ˢ Icc a b) ∧
        PParabolic.IsWeakSolution p (PParabolic.spaceTimeCylinder D a b) u ∧
        (∀ (z : PParabolic.Space n × ℝ) (hz : z ∈
          (closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a b)),
          u z = datum ⟨z, hz⟩) ∧
        (∀ v, ContinuousOn v (closure D ×ˢ Icc a b) →
          PParabolic.IsWeakSolution p (PParabolic.spaceTimeCylinder D a b) v →
          (∀ (z : PParabolic.Space n × ℝ) (hz : z ∈
            (closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a b)),
            v z = datum ⟨z, hz⟩) →
          ∀ z ∈ closure D ×ˢ Icc a b, v z = u z)) ∧
    (∀ (f g : {z : PParabolic.Space n × ℝ // z ∈
        (closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a b)} → ℝ)
      (_hf : Continuous f) (_hg : Continuous g),
      (∀ z, f z ≤ g z) →
      ∃ uf ug : PParabolic.Space n × ℝ → ℝ,
        (ContinuousOn uf (closure D ×ˢ Icc a b) ∧
          PParabolic.IsWeakSolution p (PParabolic.spaceTimeCylinder D a b) uf ∧
          (∀ (z : PParabolic.Space n × ℝ) (hz : z ∈
            (closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a b)),
            uf z = f ⟨z, hz⟩)) ∧
        (ContinuousOn ug (closure D ×ˢ Icc a b) ∧
          PParabolic.IsWeakSolution p (PParabolic.spaceTimeCylinder D a b) ug ∧
          (∀ (z : PParabolic.Space n × ℝ) (hz : z ∈
            (closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a b)),
            ug z = g ⟨z, hz⟩)) ∧
        ∀ z ∈ closure D ×ˢ Icc a b, uf z ≤ ug z) := by
  classical
  have hDopen : IsOpen D := Wiener.Resolutivity.Dirichlet.dd6_box_union_open lo hi D hDbox
  have hDb : Bornology.IsBounded D := Wiener.Resolutivity.Dirichlet.dd6_box_union_bounded lo hi D hDbox
  constructor
  · intro datum _hdatum
    rcases Wiener.Resolutivity.Dirichlet.dd6_compose_limit hn p lo hi _hbox _hfaces D hDbox a b hab datum _hdatum with
      ⟨_hDopen,_hDb,_E,_F,_S,v,u,hComposition⟩
    rcases hComposition with ⟨_hECont,_hEBoundary,_hFsmooth,_hFconv,_hvC,
      _hvBoundary,_hRepresentative,_hconv,huC,huBoundary,_hWeak,_hBound,
      _hLocal,hWeak,hUnique,_hComparison⟩
    exact ⟨u,huC,hWeak,huBoundary,hUnique⟩
  · intro f g _hf _hg hfg
    have hCompF := Wiener.Resolutivity.Dirichlet.dd6_compose_limit hn p lo hi _hbox _hfaces D hDbox
      a b hab f _hf
    have hCompG := Wiener.Resolutivity.Dirichlet.dd6_compose_limit hn p lo hi _hbox _hfaces D hDbox
      a b hab g _hg
    rcases hCompF with ⟨_hDF,_hDbF,_EF,_FF,_SF,_vF,uf,hFComposition⟩
    rcases hFComposition with ⟨_hEFCont,_hEFBoundary,_hFFsmooth,_hFFconv,
      _hUFCont,_hUFboundary,_hRepWF,_hUFconv,hUFContLimit,
      hUFboundaryLimit,hUFweak,_hFbound,_hFLocal,hUFweakLimit,
      _hFunique,hFcomparison⟩
    rcases hCompG with ⟨_hDG,_hDbG,_EG,_FG,_SG,_vG,ug,hGComposition⟩
    rcases hGComposition with ⟨_hEGCont,_hEGBoundary,_hFGsmooth,_hFGconv,
      _hUGCont,_hUGboundary,_hRepWG,_hUGconv,hUGContLimit,
      hUGboundaryLimit,hUGweak,_hGbound,_hGLocal,hUGweakLimit,
      _hGunique,_hGcomparison⟩
    have hBoundaryOrder : ∀ z ∈
        (closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a b),
        uf z ≤ ug z := by
      intro z hz
      rw [hUFboundaryLimit z hz, hUGboundaryLimit z hz]
      exact hfg ⟨z,hz⟩
    have hOrder := hFcomparison uf ug hUFContLimit hUGContLimit
      hUFweakLimit hUGweakLimit hBoundaryOrder
    exact ⟨uf,ug,
      ⟨hUFContLimit,hUFweakLimit,hUFboundaryLimit⟩,
      ⟨hUGContLimit,hUGweakLimit,hUGboundaryLimit⟩,
      fun z hz => hOrder.2 z hz⟩

