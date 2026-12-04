/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Penalty.Necessity.SmoothPenaltySourceSupportEquation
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
theorem _root_.PParabolic.Capacity.Internal.Necessity.smooth_penalty_energy_and_mass_passage {n : ℕ} (hn : 2 ≤ n)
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
      (z : {N : ℕ // 1 ≤ N} → PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p
        (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R))
      (G : {N : ℕ // 1 ≤ N} → PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n)
      (ν : {N : ℕ // 1 ≤ N} → Measure Ω)
      (V : {y : PParabolic.Space n × ℝ // y ∈ C} → ℝ)
      (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (μ : Measure Ω),
      PParabolic.Obstacle.Internal.Evolution.Penalty.SmoothObstacleContactOriginalResult hn p R a r b T hbt hp ψ u U ∧
      (∀ i, PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) (u i) (z i)
        (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => U i (y.1,y.2.val)) (G i)) ∧
      (∀ i, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (z i t) = PParabolic.FunctionSpaces.Evolution.HPath.interior (u i) t) ∧
      (∀ i, ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
        (∫ y in Ω, (i.val : ℝ) * max (ψ y - U i y) 0 * φ.val y) = ∫ y : Ω, φ.val y.val ∂ν i) ∧
      (∀ i, IsLocallyFiniteMeasure (ν i) ∧ Measure.Regular (ν i) ∧
        (ν i).support ⊆ {y : Ω | y.val ∈ tsupport ψ} ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
          (∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U i) (PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension (G i)) φ.val y) =
            ∫ y : Ω, φ.val y.val ∂ν i) ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
        Tendsto (fun j => ∫ y : Ω, φ.val y.val ∂ν ⟨j+1,by omega⟩) atTop
          (𝓝 (∫ y : Ω, φ.val y.val ∂μ))) ∧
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
      (∫ y in Ω, ‖H y‖ ^ p.val) ≤ a * (μ (Subtype.val ⁻¹' tsupport ψ)).toReal ∧
      (∀ i, (∫ t, ∫ x, ‖G i (x,t)‖ ^ p.val
          ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
        a * (∫ y in Ω, (i.val : ℝ) * max (ψ y - U i y) 0)) ∧
      (∀ i, ENNReal.ofReal (∫ y in Ω, (i.val : ℝ) * max (ψ y - U i y) 0) =
        (ν i) univ) := by
  classical
  dsimp only
  obtain ⟨u,U,z,G,ν,hOriginal,hvalues,hsource,hData,hEnergy,hRaw,hExtEnergy⟩ :=
    PParabolic.Obstacle.Internal.Necessity.smooth_penalty_original_source_support_equation hn p R a r b T hR ha hr hrR hbt hp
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
  obtain ⟨H₂,hH₂,_hlocal,μ₂,ν₂,hμ₂loc,hμ₂reg,hν₂reg,hμ₂rep,hν₂rep,hTest,_hMass₂⟩ :=
    PParabolic.Regularity.Internal.Legacy.LocalEnergy.Weak.bounded_supersolution_limit_source hn p Ω hΩ a v F W hweak hb hlim
  have hμ₂eq : μ₂ = μ := hμuniq μ₂ hμ₂loc hμ₂reg
    ⟨H₂,hH₂.1.hasCoherentSpatialGradient,fun φ => ⟨(hμ₂rep φ).1,(hμ₂rep φ).2.2⟩⟩
  have hν₂eq (j : ℕ) : ν₂ j = ν' j := by
    obtain ⟨ρ,_hρ,huniq⟩ := PParabolic.existsUnique_rieszMeasure p Ω hΩ (v j)
      (PParabolic.IsWeakSupersolutionWith.Internal.toOpenSupersolution (hu := (hweak j)))
    have hleft : ν₂ j = ρ := huniq (ν₂ j) ⟨(hν₂reg j).1,(hν₂reg j).2,
      F j,(hweak j).1.hasCoherentSpatialGradient,
      fun φ => ⟨(hν₂rep j φ).1,(hν₂rep j φ).2.2⟩⟩
    have hright : ν' j = ρ := huniq (ν' j) ⟨hνloc j,hνreg j,F j,
      (hweak j).1.hasCoherentSpatialGradient,fun φ => ⟨(hν₂rep j φ).1,hνrep j φ⟩⟩
    exact hleft.trans hright.symm
  have hWeakConv (φ : PParabolic.Analysis.smoothTestSubmodule Ω) :
      Tendsto (fun j => ∫ y : Ω, φ.val y.val ∂ν ⟨j+1,by omega⟩) atTop
        (𝓝 (∫ y : Ω, φ.val y.val ∂μ)) := by
    have heq : (fun j => ∫ y : Ω, φ.val y.val ∂ν₂ j) =
        (fun j => ∫ y : Ω, φ.val y.val ∂ν ⟨j+1,by omega⟩) := by
      funext j
      rw [hν₂eq j]
    have hh := hTest φ
    rw [heq, hμ₂eq] at hh
    exact hh
  refine ⟨u,U,z,G,ν,V,H,μ,hOriginal,(fun i => (hData i).1),hvalues,hsource,?step1,hWeakConv,hMass,hVcont,hwhole,hH,hμloc,hμreg,hμrep,hμuniq,
    hμS,hμfinite,hInt,hbound,?step2,?step3⟩
  · intro i
    exact ⟨(hData i).2.1,(hData i).2.2.1,(hData i).2.2.2.2.1,(hData i).2.2.2.1⟩
  · intro i
    have hf : 0 ≤ ∫ y in Ω, (i.val : ℝ) * max (ψ y - U i y) 0 :=
      integral_nonneg (fun _ => mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _))
    have hm := (hData i).2.2.2.2.2
    have heq : ((ν i) (Subtype.val ⁻¹' tsupport ψ)).toReal =
        ∫ y in Ω, (i.val : ℝ) * max (ψ y - U i y) 0 := by
      rw [← hm, ENNReal.toReal_ofReal hf]
    rw [← heq]
    exact hEnergy i
  · intro i
    have hm := (hData i).2.2.2.2.2
    have hsupp := (hData i).2.2.2.2.1
    let : Measure.Regular (ν i) := (hData i).2.2.1
    have heq : (ν i) (Subtype.val ⁻¹' tsupport ψ) = (ν i) univ := by
      apply measure_congr
      filter_upwards [(ν i).support_mem_ae_of_regular] with z hz
      exact propext (iff_of_true (hsupp hz) trivial)
    exact hm.trans heq

end Wiener.Necessity
end
