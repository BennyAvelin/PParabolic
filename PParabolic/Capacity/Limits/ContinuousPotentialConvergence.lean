/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Penalty.NecessityPositivePartContinuation
public import PParabolic.Regularity.WeakConvergence.BoundedSupersolutionLimit
public import PParabolic.Supersolutions.RieszMeasure.SourceSupport
import PParabolic.Obstacle.Penalty.SourceStep
import PParabolic.FunctionSpaces.TimeDependent.HPathJointRepresentatives
import PParabolic.Regularity.Singular.Reception.SourceFree
import PParabolic.Regularity.Degenerate.ReplacementFlux.RawReplacement
import PParabolic.Supersolutions.LocalRestriction
import PParabolic.Equation.Weak.ContinuousSubsolutionMaximum
import PParabolic.FunctionSpaces.TimeDependent.JointRepresentatives
import PParabolic.Equation.Weak.Basic.Adapters
import PParabolic.Supersolutions.Majorants
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution
namespace Wiener.Evolution.Penalty
end Wiener.Evolution.Penalty

public section
noncomputable section
open Set MeasureTheory Filter Wiener Wiener.Evolution
open scoped Topology ENNReal
namespace Wiener.Evolution.Penalty

theorem _root_.PParabolic.Capacity.Internal.Evolution.Penalty.penalty_path_raw_supersolution_source {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) {b T : ℝ} (hbT : b < T)
    (N : ℕ) (a : ℝ) (ha : 0 ≤ a) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : Continuous ψ) (hbψ : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (u : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u) :
    ∃ (v : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T v G ∧
      PParabolic.IsWeakSupersolutionWith p (PParabolic.spaceTimeCylinder D b T) v G ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => v (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (u.interior t : PParabolic.Space n → ℝ)) ∧
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T),
        (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ y
          ∂volume.restrict (PParabolic.spaceTimeCylinder D b T)) =
        ∫ y, (N:ℝ) * max (ψ y - max (v y) 0) 0 * φ.val y
          ∂volume.restrict (PParabolic.spaceTimeCylinder D b T) := by
  obtain ⟨z,d,hw⟩ := hu.2
  obtain ⟨w,F,hrep,_hw,hF⟩ := PParabolic.FunctionSpaces.Internal.Evolution.exists_joint_representatives u z hw.1
  let f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun y => PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ y.1 y.2 (w y)
  have hfm : AEStronglyMeasurable f (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    dsimp [f,PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty]
    exact (aemeasurable_const.mul
      (((hψ.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).aemeasurable.sub
        (hrep.1.aemeasurable.max aemeasurable_const)).max aemeasurable_const)).aestronglyMeasurable
  have hfb : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, |f y| ≤ (N:ℝ)*a := by
    apply Eventually.of_forall
    intro y
    rw [abs_of_nonneg (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_source_bound N a ha ψ hbψ y.1 y.2 (w y)).1]
    exact (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_source_bound N a ha ψ hbψ y.1 y.2 (w y)).2.1
  have heq : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp f
      (fun t => PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (z t)) d := by
    filter_upwards [hw.2.2.2.2,hrep.2.2] with t ht hs
    intro v
    change d t v + (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z t).gradientLp x))
      (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) = _
    rw [ht v]
    apply integral_congr_ae
    filter_upwards [hs.1] with x hx
    change PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ x t (u.interior t x) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x) =
      PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ x t (w (x,t)) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x)
    rw [hx]
  obtain ⟨v,G,henergy,hshare,hjoint⟩ := PParabolic.Regularity.Internal.Reception.Singular.exists_raw_of_forced_fullEnergy
    hn p ho hb hp hbT u (fun t => PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (z t)) d
    f ((N:ℝ)*a) (hw.toFullEnergyWitness hp) heq hfm hfb
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T =
      volume.restrict (PParabolic.spaceTimeCylinder D b T) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
    rfl
  have hcar := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.toLocalEnergy (h := henergy)).open_carriers
  have hE : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p
      (PParabolic.spaceTimeCylinder D b T) v G :=
    PParabolic.Equation.Internal.Comparison.coherentGradient_hasRawEnergy (by rw [← hμ]; exact henergy.value_memLp.aestronglyMeasurable) hcar.2
  have hvm : AEStronglyMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => v (y.1,y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime (n := n) b T).aestronglyMeasurable_map_iff.mp
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure,hμ]
    exact hE.1
  have hsec : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      w (x,t) = v (x,t.val) := by
    filter_upwards [hrep.2.2,hshare] with t hw' hv'
    filter_upwards [hw'.1,hv'.1] with x hx hy
    exact hx.trans hy.symm
  have hle := PParabolic.Regularity.Internal.Necessity.ae_prod_le_of_ae_sections (PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
    w (fun y => v (y.1,y.2.val)) hrep.1 hvm
    (hsec.mono fun _ hs => hs.mono fun _ hx => hx.le)
  have hge := PParabolic.Regularity.Internal.Necessity.ae_prod_le_of_ae_sections (PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
    (fun y => v (y.1,y.2.val)) w hvm hrep.1
    (hsec.mono fun _ hs => hs.mono fun _ hx => hx.ge)
  have hwv : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, w y = v (y.1,y.2.val) := by
    filter_upwards [hle,hge] with y hy hy'
    exact le_antisymm hy hy'
  have hEq (φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T)) :
      (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ y
        ∂volume.restrict (PParabolic.spaceTimeCylinder D b T)) =
      ∫ y, (N:ℝ) * max (ψ y - max (v y) 0) 0 * φ.val y
        ∂volume.restrict (PParabolic.spaceTimeCylinder D b T) := by
    rw [← hμ, hjoint φ]
    calc
      _ = ∫ y, (N:ℝ) * max (ψ (y.1,y.2.val) - max (v (y.1,y.2.val)) 0) 0 *
          φ.val (y.1,y.2.val) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
        apply integral_congr_ae
        filter_upwards [hwv] with y hy
        simp only [f,PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty,hy]
      _ = _ := by
        simpa using PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure D b T
          (fun y => (N:ℝ)*max (ψ y-max (v y) 0) 0 * φ.val y)
  refine ⟨v,G,henergy,⟨hE,?_⟩,hshare.mono (fun _ ht => ht.1),hEq⟩
  intro φ hφ
  rw [hEq φ]
  exact integral_nonneg fun y => mul_nonneg
    (mul_nonneg (Nat.cast_nonneg N) (le_max_right _ _)) (hφ y)


/-- The Riesz source of the actual penalty path is supported on the obstacle. -/
private theorem penalty_path_riesz_supported {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) {b T : ℝ} (hbT : b < T)
    (N : ℕ) (a : ℝ) (ha : 0 ≤ a) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : Continuous ψ) (hbψ : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (u : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u) :
    ∃ (v : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
      (μ : Measure (PParabolic.spaceTimeCylinder D b T)),
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T v G ∧
      PParabolic.IsWeakSupersolutionWith p (PParabolic.spaceTimeCylinder D b T) v G ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => v (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (u.interior t : PParabolic.Space n → ℝ)) ∧
      IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T),
        (∫ y, (N:ℝ) * max (ψ y - max (v y) 0) 0 * φ.val y
          ∂volume.restrict (PParabolic.spaceTimeCylinder D b T)) =
        ∫ y : PParabolic.spaceTimeCylinder D b T, φ.val y.val ∂μ) ∧
      μ.support ⊆ {y : PParabolic.spaceTimeCylinder D b T | y.val ∈ tsupport ψ} := by
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder D b T
  have hQ : IsOpen Q := ho.prod isOpen_Ioo
  obtain ⟨v,G,henergy,hraw,hshare,heq⟩ :=
    PParabolic.Capacity.Internal.Evolution.Penalty.penalty_path_raw_supersolution_source hn p ho hb hp hbT N a ha ψ hψ hbψ u hu
  obtain ⟨μ,hloc,hreg,hmeasure⟩ := (PParabolic.IsWeakSupersolutionWith.Internal.exists_riesz_measure (hu := hraw) hQ)
  let : IsLocallyFiniteMeasure μ := hloc
  let : Measure.Regular μ := hreg
  have hrepresentation (φ : PParabolic.Analysis.smoothTestSubmodule Q) :
      (∫ y in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ y) =
        ∫ y : Q, φ.val y.val ∂μ := (hmeasure φ).2.2
  have hoff (φ : PParabolic.Analysis.smoothTestSubmodule Q) (hφ : tsupport φ.val ⊆ Q \ tsupport ψ) :
      (∫ y in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ y) = 0 := by
    rw [heq φ]
    apply integral_eq_zero_of_ae
    filter_upwards [] with y
    change (N:ℝ)*max (ψ y-max (v y) 0) 0 * φ.val y = 0
    by_cases hy : y ∈ tsupport φ.val
    · have hyψ : y ∉ tsupport ψ := (hφ hy).2
      rw [image_eq_zero_of_notMem_tsupport hyψ]
      have hz : max ((0 : ℝ) - max (v y) 0) 0 = 0 :=
        max_eq_right (sub_nonpos.mpr (le_max_right (v y) 0))
      rw [hz,mul_zero,zero_mul]
    · rw [image_eq_zero_of_notMem_tsupport hy,mul_zero]
  have hs : μ.support ⊆ {y : Q | y.val ∈ tsupport ψ} :=
    PParabolic.Supersolutions.Internal.PotentialTheory.support_of_off_source_weak_equation p hn Q hQ v G μ hrepresentation
      (tsupport ψ) isClosed_closure hoff
  refine ⟨v,G,μ,henergy,hraw,hshare,hloc,hreg,?_,hs⟩
  intro φ
  exact (heq φ).symm.trans (hrepresentation φ)

private theorem penalty_cylinder_order_of_sections {n : ℕ}
    (D : Set (PParabolic.Space n)) (b T : ℝ) (v w : PParabolic.Space n × ℝ → ℝ)
    (hv : AEStronglyMeasurable v (volume.restrict (PParabolic.spaceTimeCylinder D b T)))
    (hw : AEStronglyMeasurable w (volume.restrict (PParabolic.spaceTimeCylinder D b T)))
    (hs : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, v (x,t.val) ≤ w (x,t.val)) :
    ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder D b T), v z ≤ w z := by
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T =
      volume.restrict (PParabolic.spaceTimeCylinder D b T) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
    rfl
  have hvm : AEStronglyMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => v (y.1,y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime (n := n) b T).aestronglyMeasurable_map_iff.mp
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure,hμ]
    exact hv
  have hwm : AEStronglyMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => w (y.1,y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime (n := n) b T).aestronglyMeasurable_map_iff.mp
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure,hμ]
    exact hw
  have hprod := PParabolic.Regularity.Internal.Necessity.ae_prod_le_of_ae_sections (PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
    (fun y => v (y.1,y.2.val)) (fun y => w (y.1,y.2.val)) hvm hwm hs
  rw [← hμ]
  exact PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mp hprod

private theorem penalty_monotone_tendsto_sup (f : ℕ → ℝ) (hf : Monotone f)
    (hb : BddAbove (range f)) : Tendsto f atTop (𝓝 (sSup (range f))) := by
  apply tendsto_order.2
  constructor
  · intro c hc
    have hex : ∃ j, c < f j := by
      by_contra h
      have hh : sSup (range f) ≤ c := csSup_le (range_nonempty f) (by
        rintro y ⟨j,rfl⟩
        exact le_of_not_gt (fun hj => h ⟨j,hj⟩))
      exact not_lt_of_ge hh hc
    obtain ⟨j,hj⟩ := hex
    exact eventually_atTop.2 ⟨j, fun k hk => hj.trans_le (hf hk)⟩
  · intro c hc
    exact Eventually.of_forall fun j => (le_csSup hb ⟨j,rfl⟩).trans_lt hc


theorem _root_.PParabolic.Capacity.Internal.Evolution.Penalty.continuous_penalty_e8_supported_horizon
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val)
    (R : ℝ) (hR : 0 < R) (b c : ℝ) (hbc : b < c)
    (a : ℝ) (ha : 0 ≤ a) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hbψ : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a) (T : ℝ) (hT : b < T) (hcT : c < T) :
    let Q := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T
    ∃ hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val,
    ∃ paths : ℕ → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T,
    ∃ (v : ℕ → PParabolic.Space n × ℝ → ℝ) (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
    ∃ (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (μ : Measure Q) (ν : ℕ → Measure Q),
      (∀ j, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) hp hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j)) ∧
      (∀ j, PParabolic.IsWeakSupersolutionWith p Q (v j) (G j)) ∧
      (∀ j, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
          ((paths j).interior t : PParabolic.Space n → ℝ)) ∧
      (∀ j, ∀ᵐ z ∂volume.restrict Q, 0 ≤ v j z ∧ v j z ≤ a) ∧
      (∀ᵐ z ∂volume.restrict Q, Monotone (fun j => v j z)) ∧
      (∀ᵐ z ∂volume.restrict Q,
        Tendsto (fun j => v j z) atTop (𝓝 (sSup (range (fun j => v j z))))) ∧
      PParabolic.IsWeakSupersolutionWith p Q
        (fun z => sSup (range (fun j => v j z))) H ∧
      IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      (∀ j, IsLocallyFiniteMeasure (ν j) ∧ Measure.Regular (ν j)) ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => sSup (range (fun j => v j z))) H φ)
          (volume.restrict Q) ∧
        Integrable (fun z : Q => φ.val z.val) μ ∧
        (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => sSup (range (fun j => v j z))) H φ z
          ∂volume.restrict Q) = ∫ z : Q, φ.val z.val ∂μ) ∧
      (∀ j, ∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (v j) (G j) φ) (volume.restrict Q) ∧
        Integrable (fun z : Q => φ.val z.val) (ν j) ∧
        (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (v j) (G j) φ z ∂volume.restrict Q) =
          ∫ z : Q, φ.val z.val ∂ν j) ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
        Tendsto (fun j => ∫ z : Q, φ.val z.val ∂ν j) atTop (𝓝 (∫ z : Q, φ.val z.val ∂μ))) ∧
      (∀ j, (ν j).support ⊆ {z : Q | z.val ∈ tsupport ψ}) ∧
      μ.support ⊆ {z : Q | z.val ∈ tsupport ψ} ∧
      (∀ j, ∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
        (∫ y, ((j+1:ℕ):ℝ)*max (ψ y-max (v j y) 0) 0 * φ.val y ∂volume.restrict Q) =
          ∫ z : Q, φ.val z.val ∂ν j) := by
  classical
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall R
  let Q := PParabolic.spaceTimeCylinder D b T
  have hQ : IsOpen Q := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
  obtain ⟨hp,u,_U,hsol,_huniq,_hcompat,_hglobal,hbounds,_hprefix,_hoff,horder,_hpen⟩ :=
    PParabolic.Obstacle.Internal.Evolution.Penalty.exists_necessity_positive_part_continuation n hn p hpc R hR b c hbc a ha ψ hψ hcψ hsψ hbψ
  let paths : ℕ → PParabolic.FunctionSpaces.Evolution.HPath D b T := fun j => u (j+1) T hT
  have hpraw (j : ℕ) := PParabolic.Capacity.Internal.Evolution.Penalty.penalty_path_raw_supersolution_source hn p
    (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) hp hT (j+1) a ha ψ hψ hbψ
    (paths j) (hsol (j+1) T hT)
  choose v G henergy hraw hshare heq using hpraw
  have hvm (j : ℕ) : AEStronglyMeasurable (v j) (volume.restrict Q) := (hraw j).1.1
  have hb (j : ℕ) : ∀ᵐ z ∂volume.restrict Q, 0 ≤ v j z ∧ v j z ≤ a := by
    have hs : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        0 ≤ v j (x,t.val) ∧ v j (x,t.val) ≤ a := by
      filter_upwards [hshare j] with t ht
      filter_upwards [ht,hbounds (j+1) T hT (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)] with x hx hy
      rw [hx]
      exact hy
    have hlo := Wiener.Evolution.Penalty.penalty_cylinder_order_of_sections D b T (fun _ => 0) (v j)
      aestronglyMeasurable_const (hvm j) (hs.mono fun _ ht => ht.mono fun _ hx => hx.1)
    have hhi := Wiener.Evolution.Penalty.penalty_cylinder_order_of_sections D b T (v j) (fun _ => a)
      (hvm j) aestronglyMeasurable_const (hs.mono fun _ ht => ht.mono fun _ hx => hx.2)
    exact hlo.and hhi
  have hadj (j : ℕ) : ∀ᵐ z ∂volume.restrict Q, v j z ≤ v (j+1) z := by
    apply Wiener.Evolution.Penalty.penalty_cylinder_order_of_sections D b T (v j) (v (j+1)) (hvm j) (hvm (j+1))
    filter_upwards [hshare j,hshare (j+1)] with t hj hk
    filter_upwards [hj,hk,horder (j+1) T hT (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)] with x hx hy hz
    rw [hx,hy]
    exact hz
  have hmono : ∀ᵐ z ∂volume.restrict Q, Monotone (fun j => v j z) := by
    filter_upwards [ae_all_iff.mpr hadj] with z hz
    exact monotone_nat_of_le_succ hz
  let L : PParabolic.Space n × ℝ → ℝ := fun z => sSup (range (fun j => v j z))
  have hlim : ∀ᵐ z ∂volume.restrict Q, Tendsto (fun j => v j z) atTop (𝓝 (L z)) := by
    filter_upwards [hmono,ae_all_iff.mpr hb] with z hm hz
    apply Wiener.Evolution.Penalty.penalty_monotone_tendsto_sup _ hm
    exact ⟨a, by rintro y ⟨j,rfl⟩; exact (hz j).2⟩
  obtain ⟨H,hH,_hcompact,μ,ν,hμloc,hμreg,hνreg,hμrep,hνrep,hνlim,_hmass⟩ :=
    PParabolic.Regularity.Internal.Legacy.LocalEnergy.Weak.bounded_supersolution_limit_source hn p Q hQ a v G L hraw hb hlim
  have hνsupp (j : ℕ) : (ν j).support ⊆ {z : Q | z.val ∈ tsupport ψ} := by
    let : IsLocallyFiniteMeasure (ν j) := (hνreg j).1
    let : Measure.Regular (ν j) := (hνreg j).2
    have hoff (φ : PParabolic.Analysis.smoothTestSubmodule Q) (hφ : tsupport φ.val ⊆ Q \ tsupport ψ) :
        (∫ y in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (v j) (G j) φ y) = 0 := by
      rw [heq j φ]
      apply integral_eq_zero_of_ae
      filter_upwards [] with y
      change ((j+1:ℕ):ℝ)*max (ψ y-max (v j y) 0) 0 * φ.val y = 0
      by_cases hy : y ∈ tsupport φ.val
      · have hyψ : y ∉ tsupport ψ := (hφ hy).2
        rw [image_eq_zero_of_notMem_tsupport hyψ]
        have hz : max ((0 : ℝ) - max (v j y) 0) 0 = 0 :=
          max_eq_right (sub_nonpos.mpr (le_max_right (v j y) 0))
        rw [hz,mul_zero,zero_mul]
      · rw [image_eq_zero_of_notMem_tsupport hy,mul_zero]
    exact PParabolic.Supersolutions.Internal.PotentialTheory.support_of_off_source_weak_equation p hn Q hQ (v j) (G j) (ν j)
      (fun φ => (hνrep j φ).2.2) (tsupport ψ) isClosed_closure hoff
  let S : Set Q := {z | z.val ∈ tsupport ψ}
  have hsψT : tsupport ψ ⊆ Q := by
    intro z hz
    have h := hsψ hz
    exact ⟨h.1,h.2.1,h.2.2.trans hcT⟩
  let f : tsupport ψ → Q := fun z => ⟨z.val,hsψT z.property⟩
  have hf : Continuous f := continuous_subtype_val.subtype_mk _
  let : CompactSpace (tsupport ψ) := isCompact_iff_compactSpace.mp hcψ
  have hfS : f '' Set.univ = S := by
    ext z
    constructor
    · rintro ⟨y,_hy,rfl⟩
      exact y.property
    · intro hz
      exact ⟨⟨z.val,hz⟩,Set.mem_univ _,Subtype.ext rfl⟩
  have hS : IsCompact S := by
    rw [← hfS]
    exact isCompact_univ.image hf
  let : IsLocallyFiniteMeasure μ := hμloc
  let : Measure.Regular μ := hμreg
  let : ∀ j, IsLocallyFiniteMeasure (ν j) := fun j => (hνreg j).1
  let : ∀ j, Measure.Regular (ν j) := fun j => (hνreg j).2
  obtain ⟨hμsupp,_hzero,_hνfin,_hμfin,_hmass,_χ,_hone,_hχi,_hχμ⟩ :=
    PParabolic.Analysis.Internal.PotentialTheory.common_compact_support_mass_limit Q hQ ν μ S hS hνsupp hνlim
  refine ⟨hp,paths,v,G,H,μ,ν,fun j => hsol (j+1) T hT,hraw,hshare,hb,hmono,hlim,
    hH,hμloc,hμreg,hνreg,hμrep,hνrep,hνlim,hνsupp,hμsupp,?_⟩
  intro j φ
  exact (heq j φ).symm.trans (hνrep j φ).2.2



private theorem compact_support_measure_convergence_extension {n : ℕ}
    (Q Ω : Set (PParabolic.Space n × ℝ)) (hQ : IsOpen Q) (hQΩ : Q ⊆ Ω)
    (S : Set (PParabolic.Space n × ℝ)) (hS : IsCompact S) (hSQ : S ⊆ Q)
    (μ : Measure Q) (ν : ℕ → Measure Q)
    (hμloc : IsLocallyFiniteMeasure μ) (hμreg : Measure.Regular μ)
    (hνreg : ∀ j, IsLocallyFiniteMeasure (ν j) ∧ Measure.Regular (ν j))
    (hμsupp : μ.support ⊆ {z : Q | z.val ∈ S})
    (hνsupp : ∀ j, (ν j).support ⊆ {z : Q | z.val ∈ S})
    (hlim : ∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
      Tendsto (fun j => ∫ z : Q, φ.val z.val ∂ν j) atTop
        (𝓝 (∫ z : Q, φ.val z.val ∂μ))) :
    ∃ (μΩ : Measure Ω) (νΩ : ℕ → Measure Ω),
      μΩ = Measure.map (fun z : Q => (⟨z.val,hQΩ z.property⟩ : Ω)) μ ∧
      (∀ j, νΩ j = Measure.map (fun z : Q => (⟨z.val,hQΩ z.property⟩ : Ω)) (ν j)) ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
        Tendsto (fun j => ∫ z : Ω, φ.val z.val ∂νΩ j) atTop
          (𝓝 (∫ z : Ω, φ.val z.val ∂μΩ))) ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
        ∃ χ : PParabolic.Analysis.smoothTestSubmodule Q,
          (∀ z ∈ S, χ.val z = φ.val z) ∧
          (∫ z : Ω, φ.val z.val ∂μΩ) = ∫ z : Q, χ.val z.val ∂μ ∧
          ∀ j, (∫ z : Ω, φ.val z.val ∂νΩ j) = ∫ z : Q, χ.val z.val ∂ν j) := by
  let inc : Q → Ω := fun z => ⟨z.val,hQΩ z.property⟩
  have hinc : Continuous inc := continuous_subtype_val.subtype_mk _
  let μΩ := Measure.map inc μ
  let νΩ : ℕ → Measure Ω := fun j => Measure.map inc (ν j)
  let : Measure.Regular μ := hμreg
  let : ∀ j, Measure.Regular (ν j) := fun j => (hνreg j).2
  let : IsLocallyFiniteMeasure μ := hμloc
  let : ∀ j, IsLocallyFiniteMeasure (ν j) := fun j => (hνreg j).1
  obtain ⟨cut,_hcut,hcutone⟩ := PParabolic.Analysis.Internal.PotentialTheory.exists_smoothTest_cutoff hQ hS hSQ
  have hcutS : ∀ z ∈ S, cut.val z = 1 := subset_of_mem_nhdsSet hcutone
  have htest (φ : PParabolic.Analysis.smoothTestSubmodule Ω) : ∃ χ : PParabolic.Analysis.smoothTestSubmodule Q,
      (∀ z ∈ S, χ.val z = φ.val z) ∧
      (∫ z : Ω, φ.val z.val ∂μΩ) = ∫ z : Q, χ.val z.val ∂μ ∧
      ∀ j, (∫ z : Ω, φ.val z.val ∂νΩ j) = ∫ z : Q, χ.val z.val ∂ν j := by
    let χ : PParabolic.Analysis.smoothTestSubmodule Q :=
      ⟨fun z => cut.val z * φ.val z, cut.property.1.mul φ.property.1,
        cut.property.2.1.mul_right, tsupport_mul_subset_left.trans cut.property.2.2⟩
    have hcalc (ρ : Measure Q) [Measure.Regular ρ]
        (hsupp : ρ.support ⊆ {z : Q | z.val ∈ S}) :
        (∫ z : Ω, φ.val z.val ∂Measure.map inc ρ) = ∫ z : Q, χ.val z.val ∂ρ := by
      have hm : (∫ z : Ω, φ.val z.val ∂Measure.map inc ρ) =
          ∫ z : Q, φ.val z.val ∂ρ := by
        simpa only [Function.comp_def,inc] using integral_map hinc.measurable.aemeasurable
          (φ.property.1.continuous.comp continuous_subtype_val).aestronglyMeasurable
      rw [hm]
      apply integral_congr_ae
      filter_upwards [ρ.support_mem_ae_of_regular] with z hz
      have hzS : z.val ∈ S := hsupp hz
      change φ.val z.val = cut.val z.val * φ.val z.val
      rw [hcutS z.val hzS,one_mul]
    refine ⟨χ,?_,hcalc μ hμsupp,fun j => hcalc (ν j) (hνsupp j)⟩
    intro z hz
    change cut.val z * φ.val z = φ.val z
    rw [hcutS z hz,one_mul]
  refine ⟨μΩ,νΩ,rfl,(fun _ => rfl),?_,htest⟩
  intro φ
  obtain ⟨χ,_hχS,hμ,hν⟩ := htest φ
  simpa only [hν,hμ] using hlim χ


private theorem penalty_horizon_values_agree {n : ℕ} (D : Set (PParabolic.Space n)) (b : ℝ)
    (u : (T : ℝ) → (hT : b < T) → PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (U : Set.Ici b → PParabolic.FunctionSpaces.ValueLp D)
    (hU : ∀ T (hT : b < T) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T),
      U ⟨t.val,t.property.1⟩ = u T hT t)
    (T₁ T₂ : ℝ) (hT₁ : b < T₁) (hT₂ : b < T₂)
    (v₁ v₂ : PParabolic.Space n × ℝ → ℝ)
    (hm₁ : AEStronglyMeasurable v₁ (volume.restrict (PParabolic.spaceTimeCylinder D b T₁)))
    (hm₂ : AEStronglyMeasurable v₂ (volume.restrict (PParabolic.spaceTimeCylinder D b T₂)))
    (h₁ : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T₁,
      (fun x => v₁ (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (u T₁ hT₁).interior t)
    (h₂ : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T₂,
      (fun x => v₂ (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (u T₂ hT₂).interior t) :
    v₁ =ᵐ[volume.restrict (PParabolic.spaceTimeCylinder D b (min T₁ T₂))] v₂ := by
  let P₁ : ℝ → Prop := fun t => ∀ ht : t ∈ Ioo b T₁,
    (fun x => v₁ (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (u T₁ hT₁).interior ⟨t,ht.1,ht.2⟩
  let P₂ : ℝ → Prop := fun t => ∀ ht : t ∈ Ioo b T₂,
    (fun x => v₂ (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (u T₂ hT₂).interior ⟨t,ht.1,ht.2⟩
  have hp₁ : ∀ᵐ t ∂volume.restrict (Ioo b T₁), P₁ t := by
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp
    filter_upwards [h₁] with t ht
    intro ht'
    have he : (⟨t.val,ht'.1,ht'.2⟩ : PParabolic.FunctionSpaces.Evolution.Time b T₁) = t := Subtype.ext rfl
    simpa only [he] using ht
  have hp₂ : ∀ᵐ t ∂volume.restrict (Ioo b T₂), P₂ t := by
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp
    filter_upwards [h₂] with t ht
    intro ht'
    have he : (⟨t.val,ht'.1,ht'.2⟩ : PParabolic.FunctionSpaces.Evolution.Time b T₂) = t := Subtype.ext rfl
    simpa only [he] using ht
  let T := min T₁ T₂
  have hsub₁ : Ioo b T ⊆ Ioo b T₁ := Ioo_subset_Ioo_right (min_le_left _ _)
  have hsub₂ : Ioo b T ⊆ Ioo b T₂ := Ioo_subset_Ioo_right (min_le_right _ _)
  have hsec : ∀ᵐ t ∂volume.restrict (Ioo b T), ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      v₁ (x,t) = v₂ (x,t) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub₁ hp₁,
      ae_restrict_of_ae_restrict_of_subset hsub₂ hp₂,ae_restrict_mem measurableSet_Ioo]
      with t ht₁ ht₂ ht
    have ht₁' : t ∈ Ioo b T₁ := hsub₁ ht
    have ht₂' : t ∈ Ioo b T₂ := hsub₂ ht
    have he : (u T₁ hT₁).interior ⟨t,ht₁'.1,ht₁'.2⟩ =
        (u T₂ hT₂).interior ⟨t,ht₂'.1,ht₂'.2⟩ := by
      change u T₁ hT₁ ⟨t,ht₁'.1.le,ht₁'.2.le⟩ =
        u T₂ hT₂ ⟨t,ht₂'.1.le,ht₂'.2.le⟩
      exact (hU T₁ hT₁ ⟨t,ht₁'.1.le,ht₁'.2.le⟩).symm.trans
        (hU T₂ hT₂ ⟨t,ht₂'.1.le,ht₂'.2.le⟩)
    have heAE : ((u T₁ hT₁).interior ⟨t,ht₁'.1,ht₁'.2⟩ : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        ((u T₂ hT₂).interior ⟨t,ht₂'.1,ht₂'.2⟩ : PParabolic.Space n → ℝ) :=
      Filter.EventuallyEq.of_eq (congrArg (fun a : PParabolic.FunctionSpaces.ValueLp D => (a : PParabolic.Space n → ℝ)) he)
    exact (ht₁ ht₁').trans (heAE.trans (ht₂ ht₂').symm)
  have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T =
      volume.restrict (PParabolic.spaceTimeCylinder D b T) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
    rfl
  have hc₁ : PParabolic.spaceTimeCylinder D b T ⊆ PParabolic.spaceTimeCylinder D b T₁ := by
    change D ×ˢ Ioo b T ⊆ D ×ˢ Ioo b T₁
    exact prod_mono subset_rfl hsub₁
  have hc₂ : PParabolic.spaceTimeCylinder D b T ⊆ PParabolic.spaceTimeCylinder D b T₂ := by
    change D ×ˢ Ioo b T ⊆ D ×ˢ Ioo b T₂
    exact prod_mono subset_rfl hsub₂
  have hm₁' : AEStronglyMeasurable v₁ (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
    rw [hmeasure]
    exact hm₁.mono_measure (Measure.restrict_mono hc₁ le_rfl)
  have hm₂' : AEStronglyMeasurable v₂ (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
    rw [hmeasure]
    exact hm₂.mono_measure (Measure.restrict_mono hc₂ le_rfl)
  have he := PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_eq_of_spatial_sections hm₁' hm₂' hsec
  change v₁ =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T] v₂ at he
  rw [hmeasure] at he
  exact he



private theorem penalty_horizon_source_pairing {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (b T₁ T₂ : ℝ)
    (ψ : PParabolic.Space n × ℝ → ℝ) (N : ℕ) (v₁ v₂ : PParabolic.Space n × ℝ → ℝ)
    (G₂ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (ν : Measure (D ×ˢ Ioi b))
    (hs : tsupport ψ ⊆ PParabolic.spaceTimeCylinder D b T₁)
    (he : v₁ =ᵐ[volume.restrict (PParabolic.spaceTimeCylinder D b (min T₁ T₂))] v₂)
    (heq : ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T₂),
      (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v₂ G₂ φ z
        ∂volume.restrict (PParabolic.spaceTimeCylinder D b T₂)) =
      ∫ z, (N:ℝ)*max (ψ z-max (v₂ z) 0) 0 * φ.val z
        ∂volume.restrict (PParabolic.spaceTimeCylinder D b T₂))
    (hsource : ∀ φ : PParabolic.Analysis.smoothTestSubmodule (D ×ˢ Ioi b),
      (∫ z in D ×ˢ Ioi b, (N:ℝ)*max (ψ z-max (v₁ z) 0) 0 * φ.val z) =
        ∫ z : D ×ˢ Ioi b, φ.val z.val ∂ν) :
    ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T₂),
      (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v₂ G₂ φ z
        ∂volume.restrict (PParabolic.spaceTimeCylinder D b T₂)) =
        ∫ z : D ×ˢ Ioi b, φ.val z.val ∂ν := by
  intro φ
  let Q₂ := PParabolic.spaceTimeCylinder D b T₂
  let Ω := D ×ˢ Ioi b
  have hQ₂Ω : Q₂ ⊆ Ω := fun _ hz => ⟨hz.1,hz.2.1⟩
  let φΩ : PParabolic.Analysis.smoothTestSubmodule Ω :=
    ⟨φ.val,φ.property.1,φ.property.2.1,φ.property.2.2.trans hQ₂Ω⟩
  let F₁ : PParabolic.Space n × ℝ → ℝ := fun z => (N:ℝ)*max (ψ z-max (v₁ z) 0) 0
  let F₂ : PParabolic.Space n × ℝ → ℝ := fun z => (N:ℝ)*max (ψ z-max (v₂ z) 0) 0
  have hzero (z : PParabolic.Space n × ℝ) (hz : z ∉ tsupport ψ) : F₁ z = 0 ∧ F₂ z = 0 := by
    have hψ0 := image_eq_zero_of_notMem_tsupport hz
    simp [F₁,F₂,hψ0]
  have hQmin : IsOpen (PParabolic.spaceTimeCylinder D b (min T₁ T₂)) := ho.prod isOpen_Ioo
  have he' : ∀ᵐ z ∂volume, z ∈ PParabolic.spaceTimeCylinder D b (min T₁ T₂) → v₁ z = v₂ z :=
    (ae_restrict_iff' hQmin.measurableSet).mp he
  have heF : (fun z => F₂ z * φ.val z) =ᵐ[volume.restrict Q₂]
      (fun z => F₁ z * φ.val z) := by
    filter_upwards [ae_mono Measure.restrict_le_self he',ae_restrict_mem (ho.prod isOpen_Ioo).measurableSet]
      with z hz hzQ
    by_cases hzS : z ∈ tsupport ψ
    · have hz₁ := hs hzS
      have hzmin : z ∈ PParabolic.spaceTimeCylinder D b (min T₁ T₂) :=
        ⟨hzQ.1,hzQ.2.1,lt_min hz₁.2.2 hzQ.2.2⟩
      have hv := hz hzmin
      simp only [F₁,F₂,hv]
    · simp [(hzero z hzS).1,(hzero z hzS).2]
  have hzeroQ (z : PParabolic.Space n × ℝ) (hz : z ∉ Q₂) : F₁ z * φ.val z = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (fun hm => hz (φ.property.2.2 hm)),mul_zero]
  have hzeroΩ (z : PParabolic.Space n × ℝ) (hz : z ∉ Ω) : F₁ z * φ.val z = 0 := by
    exact hzeroQ z (fun hzQ => hz (hQ₂Ω hzQ))
  calc
    _ = ∫ z in Q₂, F₂ z * φ.val z := heq φ
    _ = ∫ z in Q₂, F₁ z * φ.val z := integral_congr_ae heF
    _ = ∫ z, F₁ z * φ.val z ∂volume := setIntegral_eq_integral_of_forall_compl_eq_zero hzeroQ
    _ = ∫ z in Ω, F₁ z * φ.val z := (setIntegral_eq_integral_of_forall_compl_eq_zero hzeroΩ).symm
    _ = ∫ z : Ω, φ.val z.val ∂ν := hsource φΩ

/-- A continuous obstacle supported before the top determines compatible
finite-horizon penalty paths and Riesz measures on its continuation cylinder.
The extensions of these measures converge on test functions to the measure of
the limiting balayage. -/
theorem _root_.PParabolic.Capacity.Internal.Evolution.Penalty.continuous_penalty_global_measure_convergence
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val)
    (R : ℝ) (hR : 0 < R) (b c : ℝ) (hbc : b < c)
    (a : ℝ) (ha : 0 ≤ a) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hbψ : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a) :
    let T := c + 1
    let Q := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T
    let Ω := PParabolic.euclideanBall R ×ˢ Ioi b
    ∃ hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val,
    ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R b,
      (∀ N t (ht : b < t),
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
          hp ht 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) (paths N t ht)) ∧
      (∀ N T₁ T₂ (hT₁ : b < T₁) (hT₂ : b < T₂) (hT : T₁ ≤ T₂)
        (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T₁),
        paths N T₁ hT₁ t = paths N T₂ hT₂
          ⟨t.val,t.property.1,le_trans t.property.2 hT⟩) ∧
      ∃ (v : ℕ → PParabolic.Space n × ℝ → ℝ) (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      ∃ (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (μQ : Measure Q) (νQ : ℕ → Measure Q),
      ∃ (μΩ : Measure Ω) (νΩ : ℕ → Measure Ω),
        (∀ j, PParabolic.IsWeakSupersolutionWith p Q (v j) (G j)) ∧
        (∀ j, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
          (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
            ((paths (j+1) T (by dsimp [T]; linarith)).interior t : PParabolic.Space n → ℝ)) ∧
        (∀ j, ∀ᵐ z ∂volume.restrict Q, 0 ≤ v j z ∧ v j z ≤ a) ∧
        (∀ᵐ z ∂volume.restrict Q, Monotone (fun j => v j z)) ∧
        (∀ᵐ z ∂volume.restrict Q,
          Tendsto (fun j => v j z) atTop (𝓝 (sSup (range (fun j => v j z))))) ∧
        PParabolic.IsWeakSupersolutionWith p Q
          (fun z => sSup (range (fun j => v j z))) H ∧
        IsLocallyFiniteMeasure μQ ∧ Measure.Regular μQ ∧
        (∀ j, IsLocallyFiniteMeasure (νQ j) ∧ Measure.Regular (νQ j)) ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
          (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => sSup (range (fun j => v j z))) H φ z
            ∂volume.restrict Q) = ∫ z : Q, φ.val z.val ∂μQ) ∧
        (∀ j, ∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
          (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (v j) (G j) φ z ∂volume.restrict Q) =
            ∫ z : Q, φ.val z.val ∂νQ j) ∧
        (∀ j, (νQ j).support ⊆ {z : Q | z.val ∈ tsupport ψ}) ∧
        μQ.support ⊆ {z : Q | z.val ∈ tsupport ψ} ∧
        IsLocallyFiniteMeasure μΩ ∧ Measure.Regular μΩ ∧
        (∀ j, IsLocallyFiniteMeasure (νΩ j) ∧ Measure.Regular (νΩ j)) ∧
        μΩ = Measure.map (fun z : Q => (⟨z.val,⟨z.property.1,z.property.2.1⟩⟩ : Ω)) μQ ∧
        (∀ j, νΩ j = Measure.map
          (fun z : Q => (⟨z.val,⟨z.property.1,z.property.2.1⟩⟩ : Ω)) (νQ j)) ∧
        (∀ j t (ht : b < t),
          ∃ (w : PParabolic.Space n × ℝ → ℝ) (J : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
            PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall R) b t w J ∧
            PParabolic.IsWeakSupersolutionWith p
              (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b t) w J ∧
            (∀ᵐ s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b t,
              (fun x => w (x,s.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
                ((paths (j+1) t ht).interior s : PParabolic.Space n → ℝ)) ∧
            (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b t),
              (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p w J φ z
                ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b t)) =
                ∫ z : Ω, φ.val z.val ∂νΩ j)) ∧
        (∀ j, ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
          (∫ z in Ω, ((j+1:ℕ):ℝ)*max (ψ z-max (v j z) 0) 0 * φ.val z) =
            ∫ z : Ω, φ.val z.val ∂νΩ j) ∧
        (∀ t (hct : c < t),
          ∃ (w : ℕ → PParabolic.Space n × ℝ → ℝ) (J : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
            (Ht : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
            (μt : Measure (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b t))
            (νt : ℕ → Measure (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b t)),
            (∀ j, PParabolic.IsWeakSupersolutionWith p
              (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b t) (w j) (J j)) ∧
            (∀ j, ∀ᵐ s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b t,
              (fun x => w j (x,s.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
                ((paths (j+1) t (lt_trans hbc hct)).interior s : PParabolic.Space n → ℝ)) ∧
            (∀ j, ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b t),
              0 ≤ w j z ∧ w j z ≤ a) ∧
            (∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b t),
              Tendsto (fun j => w j z) atTop (𝓝 (sSup (range (fun j => w j z))))) ∧
            PParabolic.IsWeakSupersolutionWith p
              (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b t)
              (fun z => sSup (range (fun j => w j z))) Ht ∧
            IsLocallyFiniteMeasure μt ∧ Measure.Regular μt ∧
            (∀ j, IsLocallyFiniteMeasure (νt j) ∧ Measure.Regular (νt j)) ∧
            (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b t),
              (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
                (fun z => sSup (range (fun j => w j z))) Ht φ z
                ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b t)) =
                ∫ z : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b t, φ.val z.val ∂μt) ∧
            (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b t),
              (∫ z : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b t, φ.val z.val ∂μt) =
                ∫ z : Ω, φ.val z.val ∂μΩ) ∧
            (∀ j, ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b t),
              (∫ z : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b t, φ.val z.val ∂νt j) =
                ∫ z : Ω, φ.val z.val ∂νΩ j)) ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
          Tendsto (fun j => ∫ z : Ω, φ.val z.val ∂νΩ j) atTop
            (𝓝 (∫ z : Ω, φ.val z.val ∂μΩ)) := by
  classical
  dsimp only
  let T := c + 1
  have hT : b < T := by dsimp [T]; linarith
  have hcT : c < T := by dsimp [T]; linarith
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.euclideanBall R ×ˢ Ioi b
  have hQ : IsOpen Q := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
  have hQΩ : Q ⊆ Ω := fun _ hz => ⟨hz.1,hz.2.1⟩
  have hsQ : tsupport ψ ⊆ Q := by
    intro z hz
    have hz' := hsψ hz
    exact ⟨hz'.1,hz'.2.1,hz'.2.2.trans hcT⟩
  obtain ⟨hp,paths,P,hsol,huniq,hcompat,hglobal,_hbounds,_hprefix,_hoff,_horder,_hpen⟩ :=
    PParabolic.Obstacle.Internal.Evolution.Penalty.exists_necessity_positive_part_continuation n hn p hpc R hR b c hbc a ha ψ hψ hcψ hsψ hbψ
  obtain ⟨_hp,localPaths,v,G,H,μQ,νQ,hlocalSol,hraw,hshare,hbound,hmono,hlim,hH,
    hμloc,hμreg,hνreg,hμrep,hνrep,hνlim,hνsupp,hμsupp,hsource⟩ :=
    PParabolic.Capacity.Internal.Evolution.Penalty.continuous_penalty_e8_supported_horizon n hn p hpc R hR b c hbc a ha ψ hψ hcψ hsψ hbψ T hT hcT
  have hpath (j : ℕ) : localPaths j = paths (j+1) T hT :=
    huniq (j+1) T hT (localPaths j) (hlocalSol j)
  obtain ⟨μΩ,νΩ,hμmap,hνmap,hglobalLim,htest⟩ :=
    Wiener.Evolution.Penalty.compact_support_measure_convergence_extension Q Ω hQ hQΩ (tsupport ψ) hcψ hsQ
      μQ νQ hμloc hμreg hνreg hμsupp hνsupp hνlim
  let S : Set Q := {z | z.val ∈ tsupport ψ}
  let embedS : tsupport ψ → Q := fun z => ⟨z.val,hsQ z.property⟩
  have hembedS : Continuous embedS := continuous_subtype_val.subtype_mk _
  let : CompactSpace (tsupport ψ) := isCompact_iff_compactSpace.mp hcψ
  have hembedSimage : embedS '' Set.univ = S := by
    ext z
    constructor
    · rintro ⟨y,_hy,rfl⟩
      exact y.property
    · intro hz
      exact ⟨⟨z.val,hz⟩,Set.mem_univ _,Subtype.ext rfl⟩
  have hS : IsCompact S := by
    rw [← hembedSimage]
    exact isCompact_univ.image hembedS
  let : IsLocallyFiniteMeasure μQ := hμloc
  let : Measure.Regular μQ := hμreg
  let : ∀ j, IsLocallyFiniteMeasure (νQ j) := fun j => (hνreg j).1
  let : ∀ j, Measure.Regular (νQ j) := fun j => (hνreg j).2
  obtain ⟨_hSμ,_hμzero,hνfinite,hμfinite,_hmass,_χ,_hχone,_hχi,_hχμ⟩ :=
    PParabolic.Analysis.Internal.PotentialTheory.common_compact_support_mass_limit Q hQ νQ μQ S hS hνsupp hνlim
  let : IsFiniteMeasure μQ := ⟨hμfinite⟩
  let : ∀ j, IsFiniteMeasure (νQ j) := fun j => ⟨hνfinite j⟩
  have hμΩfinite : IsFiniteMeasure μΩ := by
    rw [hμmap]
    exact Measure.isFiniteMeasure_map μQ _
  have hνΩfinite (j : ℕ) : IsFiniteMeasure (νΩ j) := by
    rw [hνmap j]
    exact Measure.isFiniteMeasure_map (νQ j) _
  let : LocallyCompactSpace Ω := ((PParabolic.Analysis.isOpen_euclideanBall (n := n) R).prod isOpen_Ioi).locallyCompactSpace
  have hμΩreg : Measure.Regular μΩ := by
    let : IsFiniteMeasure μΩ := hμΩfinite
    exact Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μΩ
  have hνΩreg (j : ℕ) : Measure.Regular (νΩ j) := by
    let : IsFiniteMeasure (νΩ j) := hνΩfinite j
    exact Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure (νΩ j)
  have hμΩloc : IsLocallyFiniteMeasure μΩ := by
    let : IsFiniteMeasure μΩ := hμΩfinite
    infer_instance
  have hνΩloc (j : ℕ) : IsLocallyFiniteMeasure (νΩ j) := by
    let : IsFiniteMeasure (νΩ j) := hνΩfinite j
    infer_instance
  have hsourceΩ (j : ℕ) (φ : PParabolic.Analysis.smoothTestSubmodule Ω) :
      (∫ z in Ω, ((j+1:ℕ):ℝ)*max (ψ z-max (v j z) 0) 0 * φ.val z) =
        ∫ z : Ω, φ.val z.val ∂νΩ j := by
    obtain ⟨χ,hχS,_hμ,hν⟩ := htest φ
    let F : PParabolic.Space n × ℝ → ℝ := fun z => ((j+1:ℕ):ℝ)*max (ψ z-max (v j z) 0) 0
    have hzero (z : PParabolic.Space n × ℝ) (hz : z ∉ tsupport ψ) : F z = 0 := by
      dsimp [F]
      rw [image_eq_zero_of_notMem_tsupport hz]
      have hmax : max ((0:ℝ)-max (v j z) 0) 0 = 0 :=
        max_eq_right (sub_nonpos.mpr (le_max_right (v j z) 0))
      rw [hmax,mul_zero]
    have hzeroΩ (z : PParabolic.Space n × ℝ) (hz : z ∉ Ω) : F z * φ.val z = 0 := by
      rw [hzero z (fun hs => hz (hQΩ (hsQ hs))),zero_mul]
    have hzeroQ (z : PParabolic.Space n × ℝ) (hz : z ∉ Q) : F z * χ.val z = 0 := by
      rw [hzero z (fun hs => hz (hsQ hs)),zero_mul]
    have heq : (fun z => F z * φ.val z) =ᵐ[volume]
        (fun z => F z * χ.val z) := by
      filter_upwards [] with z
      by_cases hz : z ∈ tsupport ψ
      · rw [hχS z hz]
      · rw [hzero z hz,zero_mul,zero_mul]
    calc
      _ = ∫ z, F z * φ.val z ∂volume :=
        setIntegral_eq_integral_of_forall_compl_eq_zero hzeroΩ
      _ = ∫ z, F z * χ.val z ∂volume := integral_congr_ae heq
      _ = ∫ z in Q, F z * χ.val z := (setIntegral_eq_integral_of_forall_compl_eq_zero hzeroQ).symm
      _ = ∫ z : Q, χ.val z.val ∂νQ j := hsource j χ
      _ = ∫ z : Ω, φ.val z.val ∂νΩ j := (hν j).symm
  have hsharePaths (j : ℕ) : ∀ᵐ s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => v j (x,s.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
        ((paths (j+1) T hT).interior s : PParabolic.Space n → ℝ) := by
    simpa only [hpath j] using hshare j
  have hpairAll (j : ℕ) (t : ℝ) (ht : b < t) :
      ∃ (w : PParabolic.Space n × ℝ → ℝ) (J : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall R) b t w J ∧
        PParabolic.IsWeakSupersolutionWith p
          (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b t) w J ∧
        (∀ᵐ s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b t,
          (fun x => w (x,s.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
            ((paths (j+1) t ht).interior s : PParabolic.Space n → ℝ)) ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b t),
          (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p w J φ z
            ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b t)) =
              ∫ z : Ω, φ.val z.val ∂νΩ j := by
    obtain ⟨w,J,hE,hw,hshare',heq'⟩ := PParabolic.Capacity.Internal.Evolution.Penalty.penalty_path_raw_supersolution_source hn p
      (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) hp ht (j+1) a ha ψ hψ hbψ
      (paths (j+1) t ht) (hsol (j+1) t ht)
    have he := Wiener.Evolution.Penalty.penalty_horizon_values_agree (PParabolic.euclideanBall R) b (paths (j+1)) (P (j+1))
      (hglobal (j+1)).2 T t hT ht (v j) w (hraw j).1.1 hw.1.1
      (hsharePaths j) hshare'
    refine ⟨w,J,hE,hw,hshare',?_⟩
    exact Wiener.Evolution.Penalty.penalty_horizon_source_pairing p (PParabolic.euclideanBall R) (PParabolic.Analysis.isOpen_euclideanBall R)
      b T t ψ (j+1) (v j) w J (νΩ j) hsQ he heq' (hsourceΩ j)
  have hlimitsAll (t : ℝ) (hct : c < t) :
      ∃ (w : ℕ → PParabolic.Space n × ℝ → ℝ) (J : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
        (Ht : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
        (μt : Measure (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b t))
        (νt : ℕ → Measure (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b t)),
        (∀ j, PParabolic.IsWeakSupersolutionWith p
          (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b t) (w j) (J j)) ∧
        (∀ j, ∀ᵐ s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b t,
          (fun x => w j (x,s.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
            ((paths (j+1) t (lt_trans hbc hct)).interior s : PParabolic.Space n → ℝ)) ∧
        (∀ j, ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b t),
          0 ≤ w j z ∧ w j z ≤ a) ∧
        (∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b t),
          Tendsto (fun j => w j z) atTop (𝓝 (sSup (range (fun j => w j z))))) ∧
        PParabolic.IsWeakSupersolutionWith p
          (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b t)
          (fun z => sSup (range (fun j => w j z))) Ht ∧
        IsLocallyFiniteMeasure μt ∧ Measure.Regular μt ∧
        (∀ j, IsLocallyFiniteMeasure (νt j) ∧ Measure.Regular (νt j)) ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b t),
          (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
            (fun z => sSup (range (fun j => w j z))) Ht φ z
            ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b t)) =
            ∫ z : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b t, φ.val z.val ∂μt) ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b t),
          (∫ z : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b t, φ.val z.val ∂μt) =
            ∫ z : Ω, φ.val z.val ∂μΩ) ∧
        (∀ j, ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b t),
          (∫ z : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b t, φ.val z.val ∂νt j) =
            ∫ z : Ω, φ.val z.val ∂νΩ j) := by
    let ht : b < t := lt_trans hbc hct
    let Qt : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b t
    obtain ⟨_hp,ut,w,J,Ht,μt,νt,hut,hw,hws,hwb,_hwm,hwl,hHt,
      hμtl,hμtr,hνtr,hμtRep,hνtRep,hνtLim,_hνtSupp,_hμtSupp,hνtSource⟩ :=
      PParabolic.Capacity.Internal.Evolution.Penalty.continuous_penalty_e8_supported_horizon n hn p hpc R hR b c hbc a ha ψ hψ hcψ hsψ hbψ t ht hct
    have hpaths (j : ℕ) : ut j = paths (j+1) t ht :=
      huniq (j+1) t ht (ut j) (hut j)
    have hws' (j : ℕ) : ∀ᵐ s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b t,
        (fun x => w j (x,s.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
          ((paths (j+1) t ht).interior s : PParabolic.Space n → ℝ) := by
      simpa only [hpaths j] using hws j
    have hνtGlobal (j : ℕ) (φ : PParabolic.Analysis.smoothTestSubmodule Qt) :
        (∫ z : Qt, φ.val z.val ∂νt j) = ∫ z : Ω, φ.val z.val ∂νΩ j := by
      have he := Wiener.Evolution.Penalty.penalty_horizon_values_agree (PParabolic.euclideanBall R) b (paths (j+1)) (P (j+1))
        (hglobal (j+1)).2 T t hT ht (v j) (w j) (hraw j).1.1 (hw j).1.1
        (hsharePaths j) (hws' j)
      have heq' (φ' : PParabolic.Analysis.smoothTestSubmodule Qt) :
          (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (w j) (J j) φ' z ∂volume.restrict Qt) =
            ∫ z, ((j+1:ℕ):ℝ)*max (ψ z-max (w j z) 0) 0 * φ'.val z ∂volume.restrict Qt :=
        (hνtRep j φ').2.2.trans (hνtSource j φ').symm
      have hpairs := Wiener.Evolution.Penalty.penalty_horizon_source_pairing p (PParabolic.euclideanBall R) (PParabolic.Analysis.isOpen_euclideanBall R)
        b T t ψ (j+1) (v j) (w j) (J j) (νΩ j) hsQ he heq' (hsourceΩ j) φ
      exact (hνtRep j φ).2.2.symm.trans hpairs
    have hμtGlobal (φ : PParabolic.Analysis.smoothTestSubmodule Qt) :
        (∫ z : Qt, φ.val z.val ∂μt) = ∫ z : Ω, φ.val z.val ∂μΩ := by
      have hQtΩ : Qt ⊆ Ω := fun _ hz => ⟨hz.1,hz.2.1⟩
      let φΩ : PParabolic.Analysis.smoothTestSubmodule Ω :=
        ⟨φ.val,φ.property.1,φ.property.2.1,φ.property.2.2.trans hQtΩ⟩
      have hseq : (fun j => ∫ z : Qt, φ.val z.val ∂νt j) =
          (fun j => ∫ z : Ω, φ.val z.val ∂νΩ j) := funext (fun j => hνtGlobal j φ)
      have hlim' := hνtLim φ
      rw [hseq] at hlim'
      exact tendsto_nhds_unique hlim' (hglobalLim φΩ)
    exact ⟨w,J,Ht,μt,νt,hw,hws',hwb,hwl,hHt,hμtl,hμtr,hνtr,
      (fun φ => (hμtRep φ).2.2),hμtGlobal,hνtGlobal⟩
  refine ⟨hp,paths,hsol,hcompat,v,G,H,μQ,νQ,μΩ,νΩ,hraw,hsharePaths,hbound,hmono,hlim,hH,
    hμloc,hμreg,hνreg,?_,?_,hνsupp,hμsupp,hμΩloc,hμΩreg,
    (fun j => ⟨hνΩloc j,hνΩreg j⟩),hμmap,hνmap,hpairAll,hsourceΩ,hlimitsAll,hglobalLim⟩
  · intro φ
    exact (hμrep φ).2.2
  · intro j φ
    exact (hνrep j φ).2.2



end Wiener.Evolution.Penalty
