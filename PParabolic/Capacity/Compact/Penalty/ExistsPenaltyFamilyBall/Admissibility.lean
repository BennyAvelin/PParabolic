/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.Analysis.Measure.Exhaustion
public import PParabolic.Analysis.TestFunctions.DensityUniqueness
public import PParabolic.Analysis.TestFunctions.SmoothFunctionalMeasure
public import PParabolic.Equation.Weak.ContinuousSubsolutionMaximum
public import PParabolic.Capacity.Compact.Penalty.ExistsPenaltyFamilyBall.HorizonEnergy
public import PParabolic.Capacity.Compact.Penalty.ExistsPenaltyFamilyBall.SourceMeasures
public import PParabolic.Capacity.HeightCapacitySourceIdentity
public import PParabolic.Capacity.CompactCapacityHeightConsistency
public import PParabolic.Capacity.API.ParabolicCapacity

/-! Capacity admissibility and normalization estimates for the selected penalty measures. -/

public section

open Set MeasureTheory Filter
open scoped ENNReal Topology

noncomputable section

namespace PParabolic.Internal.TierA.ExistsPenaltyFamilyBall

private theorem local_bochner {n : ℕ} (p : PParabolic.Exponent)
    {R b : ℝ} (u : PParabolic.Space n × ℝ → ℝ)
    (hcont : ContinuousOn u
      (PParabolic.Analysis.Comparison.continuationCylinder R b))
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
      (PParabolic.Analysis.Comparison.continuationCylinder R b) u G) :
    PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p
      (PParabolic.Analysis.Comparison.continuationCylinder R b) u := by
  let Ω : Set (PParabolic.Space n × ℝ) :=
    PParabolic.Analysis.Comparison.continuationCylinder R b
  have hΩ : IsOpen Ω := by
    change IsOpen (PParabolic.euclideanBall R ×ˢ Ioi b)
    exact (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi
  have hUm : AEStronglyMeasurable u (volume.restrict Ω) :=
    hcont.aestronglyMeasurable hΩ.measurableSet
  refine ⟨hUm, ?_⟩
  intro D hD s T hsT hcompact hsub
  have hclosed :
      closure (PParabolic.spaceTimeCylinder D s T) = closure D ×ˢ Icc s T := by
    rw [PParabolic.spaceTimeCylinder, closure_prod_eq, closure_Ioo hsT.ne]
  have hDcompact : IsCompact (closure D) := by
    have hproj := hcompact.image continuous_fst
    rw [hclosed, Set.fst_image_prod _ (nonempty_Icc.mpr hsT.le)] at hproj
    exact hproj
  have hDbounded : Bornology.IsBounded D :=
    hDcompact.isBounded.subset subset_closure
  have hDcyl : PParabolic.spaceTimeCylinder D s T ⊆ Ω :=
    subset_closure.trans hsub
  have hUmLocal : AEStronglyMeasurable u
      (volume.restrict (PParabolic.spaceTimeCylinder D s T)) := by
    exact hUm.mono_measure (Measure.restrict_mono hDcyl le_rfl)
  have hUmCylinder : AEStronglyMeasurable u
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s T) := by
    rw [show PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s T =
      volume.restrict (PParabolic.spaceTimeCylinder D s T) from by
        rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
          Measure.prod_restrict, ← Measure.volume_eq_prod]
        rfl]
    exact hUmLocal
  apply (PParabolic.Equation.Internal.SobolevFoundations.local_profile_iff_energy
    p hD hDbounded s T u hUmCylinder).mpr
  exact ⟨G, hG.2 D hD s T hsT hcompact hsub⟩

/-- For the original datum with top `c`,
the source measures on the continuation domain belong to the exact height-`a`
admissible class used by the compact-potential mass characterization. -/
theorem penalty_measures_mem_capacity_class {n : ℕ} (p : PParabolic.Exponent)
    (R b c a : ℝ) (hR : 0 < R) (hbc : b < c) (ha : 0 < a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆
      PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (u : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hcont : ∀ j, ContinuousOn (u j)
      (PParabolic.Analysis.Comparison.continuationCylinder R b))
    (hbound : ∀ j (z : PParabolic.Analysis.Comparison.continuationCylinder R b),
      0 ≤ u j z.val ∧ u j z.val ≤ a)
    (hzeroStrip : ∃ δ : ℝ, 0 < δ ∧
      ∀ j (z : PParabolic.Analysis.Comparison.continuationCylinder R b),
        z.val.2 < b + δ → u j z.val = 0)
    (htrace : ∀ j (T : ℝ) (_hT : b < T),
      ∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p
          (PParabolic.Analysis.isOpen_euclideanBall R),
        MemLp w p.q (volume.restrict (Ioo b T)) ∧
        ∀ᵐ t ∂volume.restrict (Ioo b T),
          ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[
            PParabolic.FunctionSpaces.spatialMeasure
              (PParabolic.euclideanBall R)]
            fun x => u j (x, t))
    (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (B : ℝ)
    (henergy : ∀ j,
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
        (PParabolic.Analysis.Comparison.continuationCylinder R b) (u j) (G j) ∧
      0 ≤ ∫ z,
        ((j + 1 : ℕ) : ℝ) * max (ψ z - u j z) 0
        ∂volume.restrict
          (PParabolic.Analysis.Comparison.continuationCylinder R b) ∧
      (∫ z,
        ((j + 1 : ℕ) : ℝ) * max (ψ z - u j z) 0
        ∂volume.restrict
          (PParabolic.Analysis.Comparison.continuationCylinder R b)) ≤ B ∧
      MemLp (G j) p.q
        (volume.restrict
          (PParabolic.Analysis.Comparison.continuationCylinder R b)) ∧
      (∫⁻ z, ‖G j z‖ₑ ^ p.val
        ∂volume.restrict
          (PParabolic.Analysis.Comparison.continuationCylinder R b) ≤
        ENNReal.ofReal (a * ∫ z,
          ((j + 1 : ℕ) : ℝ) * max (ψ z - u j z) 0
          ∂volume.restrict
            (PParabolic.Analysis.Comparison.continuationCylinder R b)) ∧
      (∫⁻ z, ‖G j z‖ₑ ^ p.val
        ∂volume.restrict
          (PParabolic.Analysis.Comparison.continuationCylinder R b) ≤
        ENNReal.ofReal (a * B))))
    (ν : ℕ → Measure
      (PParabolic.Analysis.Comparison.continuationCylinder R b))
    (h3 : ∀ j,
      IsFiniteMeasure (ν j) ∧ Measure.Regular (ν j) ∧
      (ν j).support ⊆
        {z : PParabolic.Analysis.Comparison.continuationCylinder R b |
          z.val ∈ tsupport ψ})
    (hsource : ∀ j, ∀ φ : PParabolic.Analysis.smoothTestSubmodule
        (PParabolic.Analysis.Comparison.continuationCylinder R b),
      Integrable
        (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (u j) (G j)
          φ.val)
        (volume.restrict
          (PParabolic.Analysis.Comparison.continuationCylinder R b)) ∧
      Integrable
        (fun z : PParabolic.Analysis.Comparison.continuationCylinder R b =>
          φ.val z.val) (ν j) ∧
      ∫ z in PParabolic.Analysis.Comparison.continuationCylinder R b,
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (u j) (G j)
          φ.val z =
        ∫ z : PParabolic.Analysis.Comparison.continuationCylinder R b,
          φ.val z.val ∂(ν j)) :
    let d : PParabolic.CapacityDatum n :=
      { radius := R, bottom := b, top := c, height := a,
        compactSet := tsupport ψ, radius_pos := hR, bottom_lt_top := hbc,
        height_pos := ha, isCompact := hcψ.isCompact, subset := hsψ }
    let Ω := PParabolic.Capacity.continuation d
    let KΩ : Set Ω := Subtype.val ⁻¹' d.compactSet
    let A : Set (Measure Ω) :=
      {ν | IsLocallyFiniteMeasure ν ∧ Measure.Regular ν ∧
        ν.support ⊆ KΩ ∧
        ∃ v : PParabolic.Space n × ℝ → ℝ,
          ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          (∀ z : Ω, 0 ≤ v z.val ∧ v z.val ≤ d.height) ∧
          PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev
            p Ω v ∧
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient
            p Ω v H ∧
          (∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
            Integrable
              (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v
                H φ.val)
              (volume.restrict Ω) ∧
            Integrable (fun z : Ω => φ.val z.val) ν ∧
            (∫ z in Ω,
              PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v
                H φ.val z) =
              ∫ z : Ω, φ.val z.val ∂ν) ∧
          (Tendsto (fun t : ℝ =>
            eLpNorm (fun x => v (x,t)) 2
              (PParabolic.FunctionSpaces.spatialMeasure
                (PParabolic.euclideanBall d.radius)))
            (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter
              d.bottom d.top) (𝓝 0)) ∧
          (∀ T : ℝ, ∀ _hbt : d.bottom < T,
            ∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p
                (PParabolic.Analysis.isOpen_euclideanBall d.radius),
              MemLp w p.q (volume.restrict (Ioo d.bottom T)) ∧
              ∀ᵐ t ∂volume.restrict (Ioo d.bottom T),
                ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[
                  PParabolic.FunctionSpaces.spatialMeasure
                    (PParabolic.euclideanBall d.radius)]
                  fun x => v (x,t))}
    ∀ j, ν j ∈ A := by
  classical
  dsimp only
  obtain ⟨δ, hδ, hzero⟩ := hzeroStrip
  let Ω : Set (PParabolic.Space n × ℝ) :=
    PParabolic.Analysis.Comparison.continuationCylinder R b
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall R
  have hΩ : IsOpen Ω := by
    change IsOpen (D ×ˢ Ioi b)
    exact (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi
  have hnear : ∀ᶠ t in
      PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter b c,
        t ∈ Ioo b (b + δ) := by
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.initialTraceFilter_le_nhdsWithin
      b c)
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds
        (gt_mem_nhds (lt_add_of_pos_right b hδ))] with t ht htb
    exact ⟨ht.1, htb⟩
  have hinitial (j : ℕ) :
      Tendsto (fun t : ℝ => eLpNorm (fun x => u j (x,t)) 2
        (PParabolic.FunctionSpaces.spatialMeasure D))
        (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter b c)
        (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hnear] with t ht
    have heq : (fun x => u j (x,t)) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D] (fun _ => (0 : ℝ)) := by
      filter_upwards [ae_restrict_mem
        (PParabolic.Analysis.isOpen_euclideanBall R).measurableSet] with x hx
      exact hzero j ⟨(x,t), hx, ht.1⟩ (by simpa using ht.2)
    rw [eLpNorm_congr_ae heq]
    simp
  intro j
  have hνloc : IsLocallyFiniteMeasure (ν j) := by
    constructor
    intro z
    exact ⟨Set.univ, univ_mem, (h3 j).1.measure_univ_lt_top⟩
  have hlocal := local_bochner p (u j) (hcont j) (G j)
    (henergy j).1
  refine ⟨hνloc, (h3 j).2.1, (h3 j).2.2, u j, G j, ?_, hlocal,
    (henergy j).1, ?_, hinitial j, ?_⟩
  · intro z
    exact hbound j z
  · intro φ
    exact hsource j φ
  · intro T hT
    exact htrace j T hT

private theorem density_mass {n : ℕ}
    {Ω : Set (PParabolic.Space n × ℝ)} (hΩ : IsOpen Ω)
    (ν : Measure {z : PParabolic.Space n × ℝ // z ∈ Ω})
    (f : PParabolic.Space n × ℝ → ℝ)
    (hν : ν = Measure.comap
      (Subtype.val : {z : PParabolic.Space n × ℝ // z ∈ Ω} → PParabolic.Space n × ℝ)
      (volume.withDensity (fun z => ENNReal.ofReal (f z))))
    (hf : Integrable f (volume.restrict Ω))
    (hf0 : 0 ≤ᵐ[volume.restrict Ω] f) :
    ENNReal.ofReal (∫ z, f z ∂volume.restrict Ω) = ν Set.univ := by
  rw [hν, comap_subtype_coe_apply hΩ.measurableSet]
  have himage :
      (Subtype.val : {z : PParabolic.Space n × ℝ // z ∈ Ω} →
        PParabolic.Space n × ℝ) '' (Set.univ : Set {z : PParabolic.Space n × ℝ // z ∈ Ω}) = Ω := by
    ext z
    constructor
    · rintro ⟨y, -, rfl⟩
      exact y.property
    · intro hz
      exact ⟨⟨z, hz⟩, Set.mem_univ _, rfl⟩
  rw [himage, withDensity_apply _ hΩ.measurableSet]
  rw [← ofReal_integral_eq_lintegral_ofReal hf hf0]

/-- On the original height-`a` datum, use
the admissible-mass supremum and finite-capacity consistency to bound each
source mass and its corresponding gradient energy. The positive-height
quantifier keeps the zero-height case outside the capacity datum. -/
theorem capacity_and_gradient_bounds_of_penalty_measures {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : PParabolic.IsWienerExponent n p)
    (R b c a : ℝ) (hR : 0 < R) (hbc : b < c) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ)
    (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆
      PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (u : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hcont : ∀ j, ContinuousOn (u j)
      (PParabolic.Analysis.Comparison.continuationCylinder R b))
    (hbound : ∀ j (z : PParabolic.Analysis.Comparison.continuationCylinder R b),
      0 ≤ u j z.val ∧ u j z.val ≤ a)
    (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (ν : ℕ → Measure (PParabolic.Analysis.Comparison.continuationCylinder R b))
    (hAdmissible : ∀ ha' : 0 < a,
      let d : PParabolic.CapacityDatum n :=
        { radius := R, bottom := b, top := c, height := a,
          compactSet := tsupport ψ, radius_pos := hR, bottom_lt_top := hbc,
          height_pos := ha', isCompact := hcψ.isCompact, subset := hsψ }
      let Ω : Set (PParabolic.Space n × ℝ) :=
        PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b
      let KΩ : Set Ω := Subtype.val ⁻¹' tsupport ψ
      let A : Set (Measure Ω) :=
        {ν | IsLocallyFiniteMeasure ν ∧ Measure.Regular ν ∧
          ν.support ⊆ KΩ ∧
          ∃ v : PParabolic.Space n × ℝ → ℝ,
            ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
            (∀ z : Ω, 0 ≤ v z.val ∧ v z.val ≤ d.height) ∧
            PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev
              p Ω v ∧
            PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient
              p Ω v H ∧
            (∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
              Integrable
                (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v
                  H φ.val)
                (volume.restrict Ω) ∧
              Integrable (fun z : Ω => φ.val z.val) ν ∧
              (∫ z in Ω,
                PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v
                  H φ.val z) =
                ∫ z : Ω, φ.val z.val ∂ν) ∧
            (Tendsto (fun t : ℝ =>
              eLpNorm (fun x => v (x,t)) 2
                (PParabolic.FunctionSpaces.spatialMeasure
                  (PParabolic.euclideanBall d.radius)))
              (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter
                d.bottom d.top) (𝓝 0)) ∧
            (∀ T : ℝ, ∀ _hbt : d.bottom < T,
              ∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p
                  (PParabolic.Analysis.isOpen_euclideanBall d.radius),
                MemLp w p.q (volume.restrict (Ioo d.bottom T)) ∧
                ∀ᵐ t ∂volume.restrict (Ioo d.bottom T),
                  ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[
                    PParabolic.FunctionSpaces.spatialMeasure
                      (PParabolic.euclideanBall d.radius)]
                    fun x => v (x,t))}
      ∀ j, ν j ∈ A)
    (hDensity : ∀ j, ν j = Measure.comap
      (Subtype.val : PParabolic.Analysis.Comparison.continuationCylinder R b →
        PParabolic.Space n × ℝ)
      (volume.withDensity (fun z => ENNReal.ofReal
        (((j + 1 : ℕ) : ℝ) * max (ψ z - u j z) 0))))
    (henergy : ∀ j,
      0 ≤ ∫ z,
        ((j + 1 : ℕ) : ℝ) * max (ψ z - u j z) 0
        ∂volume.restrict
          (PParabolic.Analysis.Comparison.continuationCylinder R b) ∧
      (∫⁻ z, ‖G j z‖ₑ ^ p.val
        ∂volume.restrict
          (PParabolic.Analysis.Comparison.continuationCylinder R b)) ≤
        ENNReal.ofReal (a * ∫ z,
          ((j + 1 : ℕ) : ℝ) * max (ψ z - u j z) 0
          ∂volume.restrict
            (PParabolic.Analysis.Comparison.continuationCylinder R b))) :
    ∀ ha' : 0 < a,
      let d : PParabolic.CapacityDatum n :=
        { radius := R, bottom := b, top := c, height := a,
          compactSet := tsupport ψ, radius_pos := hR, bottom_lt_top := hbc,
          height_pos := ha', isCompact := hcψ.isCompact, subset := hsψ }
      ∀ j,
        (∫ z,
          ((j + 1 : ℕ) : ℝ) * max (ψ z - u j z) 0
          ∂volume.restrict
            (PParabolic.Analysis.Comparison.continuationCylinder R b)) ≤
          (PParabolic.parabolicCapacity hn p hp d).toReal ∧
        (∫⁻ z, ‖G j z‖ₑ ^ p.val
          ∂volume.restrict
            (PParabolic.Analysis.Comparison.continuationCylinder R b)) ≤
          ENNReal.ofReal (a * (PParabolic.parabolicCapacity hn p hp d).toReal) := by
  classical
  intro ha'
  let d : PParabolic.CapacityDatum n :=
    { radius := R, bottom := b, top := c, height := a,
      compactSet := tsupport ψ, radius_pos := hR, bottom_lt_top := hbc,
      height_pos := ha', isCompact := hcψ.isCompact, subset := hsψ }
  let Ω : Set (PParabolic.Space n × ℝ) :=
    PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b
  let KΩ : Set Ω := Subtype.val ⁻¹' tsupport ψ
  let A : Set (Measure Ω) :=
    {ν | IsLocallyFiniteMeasure ν ∧ Measure.Regular ν ∧
      ν.support ⊆ KΩ ∧
      ∃ v : PParabolic.Space n × ℝ → ℝ,
        ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        (∀ z : Ω, 0 ≤ v z.val ∧ v z.val ≤ d.height) ∧
        PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev
          p Ω v ∧
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient
          p Ω v H ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
          Integrable
            (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v H φ.val)
            (volume.restrict Ω) ∧
          Integrable (fun z : Ω => φ.val z.val) ν ∧
          (∫ z in Ω,
            PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v H φ.val z) =
            ∫ z : Ω, φ.val z.val ∂ν) ∧
        (Tendsto (fun t : ℝ =>
          eLpNorm (fun x => v (x,t)) 2
            (PParabolic.FunctionSpaces.spatialMeasure
              (PParabolic.euclideanBall d.radius)))
          (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter
            d.bottom d.top) (𝓝 0)) ∧
        (∀ T : ℝ, ∀ _hbt : d.bottom < T,
          ∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p
              (PParabolic.Analysis.isOpen_euclideanBall d.radius),
            MemLp w p.q (volume.restrict (Ioo d.bottom T)) ∧
            ∀ᵐ t ∂volume.restrict (Ioo d.bottom T),
              ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[
                PParabolic.FunctionSpaces.spatialMeasure
                  (PParabolic.euclideanBall d.radius)]
                fun x => v (x,t))}
  have hAdm : ∀ j, ν j ∈ A := by
    simpa only [d, Ω, KΩ, A] using hAdmissible ha'
  have hpRange := (PParabolic.isWienerExponent_iff n p).1 hp
  have hcap :=
    PParabolic.Capacity.Internal.Capacity.compactCapacity_height_source_consistency
      hn p hpRange d
  dsimp only at hcap
  rcases hcap with
    ⟨μ, hμloc, hμreg, _hμrep, _hμsupp, _hμmem, hupper, _hsup, _hchoose,
      _hcapRiesz, _hcapRieszReal, hcapμ, _hcapSup, _hcapRealSup,
      _hcapRealSet, hcapFin, _hcapOfReal⟩
  have hΩ : IsOpen Ω := by
    change IsOpen
      (PParabolic.euclideanBall R ×ˢ Ioi b)
    exact (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi
  have hKsub : tsupport ψ ⊆ Ω := by
    intro z hz
    have hzQ := hsψ hz
    exact ⟨hzQ.1, hzQ.2.1⟩
  let M : ℕ → ℝ := fun j =>
    ∫ z,
      ((j + 1 : ℕ) : ℝ) * max (ψ z - u j z) 0
      ∂volume.restrict
        (PParabolic.Analysis.Comparison.continuationCylinder R b)
  have hMmass (j : ℕ) : ENNReal.ofReal (M j) = ν j Set.univ := by
    let f : PParabolic.Space n × ℝ → ℝ := fun z =>
      ((j + 1 : ℕ) : ℝ) * max (ψ z - u j z) 0
    have hfCont : ContinuousOn f Ω := by
      dsimp [f]
      exact continuousOn_const.mul
        ((hψ.continuousOn.sub (hcont j)).sup continuousOn_const)
    have hrzero (z : Ω) (hz : z.val ∉ tsupport ψ) : f z.val = 0 := by
      have hψzero : ψ z.val = 0 := by
        by_contra hne
        apply hz
        have hmem : z.val ∈ Function.support ψ := by
          simpa [Function.support] using hne
        exact subset_closure hmem
      have hu0 : 0 ≤ u j z.val := (hbound j z).1
      dsimp [f]
      rw [hψzero, max_eq_right (sub_nonpos.mpr hu0)]
      simp
    have hfIntK : IntegrableOn f (tsupport ψ) volume :=
      (hfCont.mono hKsub).integrableOn_compact hcψ.isCompact
    have hfIntΩ : IntegrableOn f Ω volume :=
      hfIntK.of_forall_sdiff_eq_zero hΩ.measurableSet (by
        intro z hz
        exact hrzero ⟨z, hz.1⟩ hz.2)
    have hfInt : Integrable f (volume.restrict Ω) := by
      exact hfIntΩ
    have hf0 : 0 ≤ᵐ[volume.restrict Ω] f := by
      filter_upwards with z
      exact mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)
    have hνj : ν j = Measure.comap (Subtype.val : Ω → PParabolic.Space n × ℝ)
        (volume.withDensity (fun z => ENNReal.ofReal (f z))) := by
      simpa only [f] using hDensity j
    simpa only [M, f] using
      density_mass hΩ (ν j) f hνj hfInt hf0
  have hμcap : μ KΩ = PParabolic.parabolicCapacity hn p hp d := by
    simpa only [PParabolic.parabolicCapacity, PParabolic.Capacity.continuation,
      d, KΩ] using hcapμ.symm
  have hcapReal :
      PParabolic.parabolicCapacity hn p hp d < ⊤ := by
    simpa only [PParabolic.parabolicCapacity] using hcapFin
  have henergyBound : ∀ j,
      (∫ z,
        ((j + 1 : ℕ) : ℝ) * max (ψ z - u j z) 0
        ∂volume.restrict
          (PParabolic.Analysis.Comparison.continuationCylinder R b)) ≤
          (PParabolic.parabolicCapacity hn p hp d).toReal ∧
      (∫⁻ z, ‖G j z‖ₑ ^ p.val
        ∂volume.restrict
          (PParabolic.Analysis.Comparison.continuationCylinder R b)) ≤
          ENNReal.ofReal
            (a * (PParabolic.parabolicCapacity hn p hp d).toReal) := by
    intro j
    have hmassle : ν j KΩ ≤ μ KΩ := hupper (ν j) (hAdm j)
    rcases hAdm j with ⟨_, hνreg, hsupp, _⟩
    have hνae : ∀ᵐ z ∂(ν j), z ∈ KΩ := by
      filter_upwards [Measure.support_mem_ae_of_regular (μ := ν j)] with z hz
      exact hsupp hz
    have hmassset : ν j KΩ = ν j Set.univ := by
      apply measure_congr
      filter_upwards [hνae] with z hz
      exact propext (iff_of_true hz (Set.mem_univ z))
    have hMassCap : ENNReal.ofReal (M j) ≤
        PParabolic.parabolicCapacity hn p hp d := by
      rw [hMmass j, ← hmassset, ← hμcap]
      exact hmassle
    have hMle : M j ≤ (PParabolic.parabolicCapacity hn p hp d).toReal := by
      have h := ENNReal.toReal_mono hcapReal.ne hMassCap
      rw [ENNReal.toReal_ofReal (henergy j).1] at h
      exact h
    refine ⟨?_, ?_⟩
    · exact hMle
    · apply (henergy j).2.trans
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul_of_nonneg_left hMle ha
  exact henergyBound

end PParabolic.Internal.TierA.ExistsPenaltyFamilyBall
