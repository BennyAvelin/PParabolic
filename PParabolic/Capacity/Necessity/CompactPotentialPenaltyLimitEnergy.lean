/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Penalty.Necessity.CompactPotentialPenaltySupport
public import PParabolic.Capacity.Limits.CompactPotentialEnergyPassage
public import PParabolic.Capacity.CompactReduction
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set MeasureTheory Filter Wiener Wiener.Evolution Wiener.Evolution.Penalty Wiener.LocalEnergy.Weak
open scoped Topology ENNReal ContDiff

/-- The actual uniformly convergent original penalty sequence has a unique
limiting Riesz measure and retains its exact source-mass energy estimate. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.smooth_penalty_limit_energy_by_riesz_mass {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (R a r b T : ℝ)
    (hR : 0 < R) (ha : 0 ≤ a) (hr : 0 < r) (hrR : r < R) (hbt : b < T)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hcψ : HasCompactSupport ψ) (hsψ : tsupport ψ ⊆ PParabolic.euclideanBall r ×ˢ Ioo b T)
    (hψbounds : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) :
    let Ω := PParabolic.euclideanBall R ×ˢ Ioo b T
    let C := {x | PParabolic.spatialLength x ≤ R} ×ˢ Icc b T
    ∃ (u : {N : ℕ // 1 ≤ N} → PParabolic.FunctionSpaces.Evolution.HPath (n := n) (PParabolic.euclideanBall R) b T)
      (U : {N : ℕ // 1 ≤ N} → PParabolic.Space n × ℝ → ℝ)
      (G : {N : ℕ // 1 ≤ N} → PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n)
      (ν : {N : ℕ // 1 ≤ N} → Measure Ω)
      (V : {y : PParabolic.Space n × ℝ // y ∈ C} → ℝ)
      (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (μ : Measure Ω),
      PParabolic.Obstacle.Internal.Evolution.Penalty.SmoothObstacleContactOriginalResult hn p R a r b T hbt hp ψ u U ∧
      (∀ i, IsLocallyFiniteMeasure (ν i) ∧ Measure.Regular (ν i) ∧
        (ν i).support ⊆ {y : Ω | y.val ∈ tsupport ψ} ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
          (∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U i) (PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension (G i)) φ.val y) =
            ∫ y : Ω, φ.val y.val ∂ν i) ∧
      Tendsto (fun j => (ν ⟨j+1,by omega⟩) univ) atTop (𝓝 (μ univ)) ∧
      Continuous V ∧ TendstoUniformly (fun j y => U ⟨j+1,by omega⟩ y.val) V atTop ∧
      let W : PParabolic.Space n × ℝ → ℝ := fun y => if hy : y ∈ C then V ⟨y,hy⟩ else 0
      PParabolic.IsWeakSupersolutionWith p Ω W H ∧
      IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p W H φ.val) (volume.restrict Ω) ∧
        (∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p W H φ.val y) = ∫ y : Ω, φ.val y.val ∂μ) ∧
      (∀ ρ : Measure Ω, IsLocallyFiniteMeasure ρ → Measure.Regular ρ →
        (∃ F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω W F ∧
          ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p W F φ.val) (volume.restrict Ω) ∧
            (∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p W F φ.val y) = ∫ y : Ω, φ.val y.val ∂ρ) → ρ = μ) ∧
      μ.support ⊆ {y : Ω | y.val ∈ tsupport ψ} ∧ μ univ < ⊤ ∧
      Integrable (fun y => ‖H y‖ ^ p.val) (volume.restrict Ω) ∧
      (∫ y in Ω, ‖H y‖ ^ p.val) ≤ a * (μ (Subtype.val ⁻¹' tsupport ψ)).toReal := by
  classical
  dsimp only
  obtain ⟨u,U,z,G,ν,hOriginal,hData,_hEnergy,hRaw,hExtEnergy⟩ :=
    PParabolic.Obstacle.Internal.Necessity.smooth_penalty_original_source_support hn p R a r b T hR ha hr hrR hbt hp
      ψ hψ hcψ hsψ hψbounds
  obtain ⟨_hsol,_huniq,_hbounds,_hcap,hprops,_horder,_hcontact,V,hVcont,
    _hsub,hwhole,_hVbounds,_hVlip,_hsourceBound,_hresidual⟩ :=
    PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleContactOriginalResult_unpack hn p R a r b T hbt hp ψ u U hOriginal
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.euclideanBall R ×ˢ Ioo b T
  let C : Set (PParabolic.Space n × ℝ) := {x | PParabolic.spatialLength x ≤ R} ×ˢ Icc b T
  let W : PParabolic.Space n × ℝ → ℝ := fun y => if hy : y ∈ C then V ⟨y,hy⟩ else 0
  let v : ℕ → PParabolic.Space n × ℝ → ℝ := fun j => PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension
    (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => U ⟨j+1,by omega⟩ (y.1,y.2.val))
  let F : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun j =>
    PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension (G ⟨j+1,by omega⟩)
  let ν' : ℕ → Measure Ω := fun j => ν ⟨j+1,by omega⟩
  have hΩ : IsOpen Ω := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
  have hψΩ : tsupport ψ ⊆ Ω := by
    intro y hy
    obtain ⟨hx,ht⟩ := hsψ hy
    exact ⟨hx.trans hrR,ht⟩
  let S : Set Ω := Subtype.val ⁻¹' tsupport ψ
  let fS : tsupport ψ → Ω := fun y => ⟨y.val,hψΩ y.property⟩
  have hfS : Continuous fS := continuous_subtype_val.subtype_mk _
  have hrange : Set.range fS = S := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact x.property
    · intro hy
      exact ⟨⟨y.val,hy⟩,Subtype.ext rfl⟩
  have hS : IsCompact S := by
    rw [← hrange]
    exact @isCompact_range (tsupport ψ) Ω inferInstance inferInstance
      (isCompact_iff_compactSpace.mp hcψ.isCompact) fS hfS
  have hweak (j : ℕ) : PParabolic.IsWeakSupersolutionWith p Ω (v j) (F j) :=
    (hRaw ⟨j+1,by omega⟩).2.1
  have hb (j : ℕ) : ∀ᵐ y ∂volume.restrict Ω, 0 ≤ v j y ∧ v j y ≤ a := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with y hy
    have ht : y.2 ∈ Icc b T := ⟨hy.2.1.le,hy.2.2.le⟩
    have h := (hprops ⟨j+1,by omega⟩).2.2.2.2.1 y.2 ht y.1
    simpa [v,PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension,hy.2] using h
  have hlim : ∀ᵐ y ∂volume.restrict Ω, Tendsto (fun j => v j y) atTop (𝓝 (W y)) := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with y hy
    have hx := hy.1
    change PParabolic.spatialLength y.1 < R at hx
    have hyC : y ∈ C := ⟨le_of_lt hx,hy.2.1.le,hy.2.2.le⟩
    let yc : {y : PParabolic.Space n × ℝ // y ∈ C} := ⟨y,hyC⟩
    have ht := hwhole.tendsto_at yc
    have heq : (fun j => v j y) = fun j => U ⟨j+1,by omega⟩ yc.val := by
      funext j
      simp [v,PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension,hy.2,yc]
    have hw : W y = V yc := by simp [W,hyC,yc]
    rw [heq,hw]
    exact ht
  have hνloc (j : ℕ) : IsLocallyFiniteMeasure (ν' j) := (hData ⟨j+1,by omega⟩).2.1
  have hνreg (j : ℕ) : Measure.Regular (ν' j) := (hData ⟨j+1,by omega⟩).2.2.1
  have hνrep (j : ℕ) (φ : PParabolic.Analysis.smoothTestSubmodule Ω) :
      (∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (v j) (F j) φ.val y) = ∫ y : Ω, φ.val y.val ∂ν' j :=
    (hRaw ⟨j+1,by omega⟩).2.2 φ
  have hνS (j : ℕ) : (ν' j).support ⊆ S := (hData ⟨j+1,by omega⟩).2.2.2.2.1
  have hE (j : ℕ) : (∫⁻ y, ENNReal.ofReal (‖F j y‖ ^ p.val) ∂volume.restrict Ω) ≤
      ENNReal.ofReal a * ν' j univ := hExtEnergy ⟨j+1,by omega⟩
  obtain ⟨H,μ,hH,hμloc,hμreg,hμrep,hμuniq,hμS,hμfinite,_hμmass,hMass,
    _hExt,hInt,hbound⟩ := PParabolic.Capacity.Internal.Necessity.bounded_supersolution_compact_source_energy_limit
      hn p Ω hΩ a ha v F W hweak hb hlim ν' hνloc hνreg hνrep S hS hνS hE
  refine ⟨u,U,G,ν,V,H,μ,hOriginal,?_,hMass,hVcont,hwhole,hH,hμloc,hμreg,hμrep,hμuniq,
    hμS,hμfinite,hInt,hbound⟩
  intro i
  exact ⟨(hData i).2.1,(hData i).2.2.1,(hData i).2.2.2.2.1,(hData i).2.2.2.1⟩

end Wiener.Necessity
end
