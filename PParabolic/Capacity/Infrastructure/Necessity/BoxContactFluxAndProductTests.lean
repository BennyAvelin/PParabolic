/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Infrastructure.Necessity.BoxContactQComparisonUse
public import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialCanonicalLimit
import PParabolic.Supersolutions.LocalEnergy.Weak.CanonicalSource
import PParabolic.Regularity.Annular.Geometry
import PParabolic.Equation.Analysis.SmoothApproximation.BallMollifierSupport
import PParabolic.Equation.Weak.Trace.ProductTest
import PParabolic.Equation.Weak.PrimitiveDifference.Constant
import PParabolic.Regularity.Analysis.SmoothApproximation.MixedCompact
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology
open Wiener.Comparison Wiener.LocalEnergy.Weak
namespace Wiener.Necessity

private theorem boxContact_dominated_shrinking_time_factor
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (time : α → ℝ) (T : ℝ) (F : α → ℝ)
    (hF : Integrable F μ) (δ : ℕ → ℝ)
    (_hδpos : ∀ k, 0 < δ k) (hδ : Tendsto δ atTop (𝓝 0))
    (θ : ℕ → ℝ → ℝ)
    (hθmeas : ∀ k, AEStronglyMeasurable (fun x => θ k (time x)) μ)
    (hθbound : ∀ k t, ‖θ k t‖ ≤ 1)
    (hθzero : ∀ k t, 2 * δ k ≤ |t-T| → θ k t = 0)
    (hslice : μ {x | time x = T} = 0) :
    Tendsto (fun k => ∫ x, θ k (time x) * F x ∂μ) atTop (𝓝 0) := by
  have hlim : Tendsto (fun k => ∫ x, θ k (time x) * F x ∂μ) atTop
      (𝓝 (∫ x, (0:ℝ) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖F x‖)
      (fun k => (hθmeas k).mul hF.1) hF.norm
    · intro k
      exact Eventually.of_forall fun x => by
        change ‖θ k (time x) * F x‖ ≤ ‖F x‖
        rw [norm_mul]
        calc
          ‖θ k (time x)‖ * ‖F x‖ ≤ 1 * ‖F x‖ :=
            mul_le_mul_of_nonneg_right (hθbound k (time x)) (norm_nonneg _)
          _ = ‖F x‖ := one_mul _
    · filter_upwards [(measure_eq_zero_iff_ae_notMem).mp hslice] with x hx
      have htne : time x ≠ T := by
        intro heq
        apply hx
        simp [heq]
      have hdist : 0 < |time x-T| := abs_pos.mpr (sub_ne_zero.mpr htne)
      have hsmall : ∀ᶠ k in atTop, δ k < |time x-T|/2 :=
        hδ.eventually_lt_const (half_pos hdist)
      exact tendsto_const_nhds.congr' (hsmall.mono fun k hk => by
        have h2δ : 2 * δ k ≤ |time x-T| := by linarith
        have hzero := hθzero k (time x) h2δ
        simp [hzero])
  simpa only [integral_zero] using hlim

/-- Under the stated box geometry and cutoff hypotheses, there is a unique
locally finite regular measure representing the compact-obstacle potential's
weak residual, with a coherent spatial gradient and the stated cutoff-flux
limit. -/
private theorem box_contact_step3_source_full_carrier_flux_vanishes {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b s T amp : ℝ) (hR : 0 < R) (hbs : b < s) (hsT : s < T)
    (hamp : 0 < amp) (lo hi : PParabolic.Space n)
    (hCball : Set.pi Set.univ (fun i : Fin n => Set.Icc (lo i) (hi i)) ⊆
      PParabolic.euclideanBall (n := n) R)
    (D : Set (PParabolic.Space n)) (hDopen : IsOpen D)
    (hDcompact : IsCompact (closure D))
    (hDball : closure D ⊆ PParabolic.euclideanBall (n := n) R)
    (l u : ℝ) (hbl : b < l) (hlT : l < T) (hTu : T < u) (huTop : u < T+1)
    (η : PParabolic.Space n → ℝ) (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hcη : HasCompactSupport η) (hηsupport : tsupport η ⊆ D)
    (δ : ℕ → ℝ) (hδpos : ∀ k, 0 < δ k)
    (hδlim : Tendsto δ atTop (𝓝 0))
    (θ : ℕ → ℝ → ℝ) (hθ : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (θ k))
    (hθsupport : ∀ k, tsupport (θ k) ⊆ Set.Ioo l u)
    (hθbound : ∀ k t, ‖θ k t‖ ≤ 1)
    (hθzero : ∀ k t, 2 * δ k ≤ |t-T| → θ k t = 0) :
    let C : Set (PParabolic.Space n) := Set.pi Set.univ
      (fun i : Fin n => Set.Icc (lo i) (hi i))
    let K : Set (PParabolic.Space n × ℝ) := C ×ˢ Set.Icc s T
    let ψ : PParabolic.Space n × ℝ → ℝ := K.indicator (fun _ => amp)
    let d : PParabolic.CapacityDatum n := {
      radius := R
      bottom := b
      top := T+1
      height := amp
      compactSet := K
      radius_pos := hR
      bottom_lt_top := by linarith
      height_pos := hamp
      isCompact := (isCompact_univ_pi (fun _ : Fin n => isCompact_Icc)).prod isCompact_Icc
      subset := by
        intro z hz
        rcases z with ⟨x,t⟩
        rcases hz with ⟨hx,ht⟩
        rcases ht with ⟨htlo,hthi⟩
        change x ∈ PParabolic.euclideanBall (n := n) R ∧ b < t ∧ t < T+1
        exact ⟨hCball hx, by constructor <;> linarith⟩
    }
    ∃! μ : Measure (PParabolic.Capacity.continuation d),
      IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Capacity.continuation d)
          (fun z => (PParabolic.balayage p R b ψ z).toReal) G ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation d),
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
            (fun z => (PParabolic.balayage p R b ψ z).toReal) G φ.val)
            (volume.restrict (PParabolic.Capacity.continuation d)) ∧
          (∫ z in PParabolic.Capacity.continuation d, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
            (fun z => (PParabolic.balayage p R b ψ z).toReal) G φ.val z) =
            ∫ z : PParabolic.Capacity.continuation d, φ.val z.val ∂μ) ∧
        Tendsto (fun k => ∫ z in PParabolic.Capacity.continuation d,
          θ k z.2 * inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.FunctionSpaces.smoothSpatialGradient η z.1)) atTop (𝓝 0) := by
  classical
  let C : Set (PParabolic.Space n) := Set.pi Set.univ
    (fun i : Fin n => Set.Icc (lo i) (hi i))
  let K : Set (PParabolic.Space n × ℝ) := C ×ˢ Set.Icc s T
  let ψ : PParabolic.Space n × ℝ → ℝ := K.indicator (fun _ => amp)
  let d : PParabolic.CapacityDatum n := {
    radius := R
    bottom := b
    top := T+1
    height := amp
    compactSet := K
    radius_pos := hR
    bottom_lt_top := by linarith
    height_pos := hamp
    isCompact := (isCompact_univ_pi (fun _ : Fin n => isCompact_Icc)).prod isCompact_Icc
    subset := by
      intro z hz
      rcases z with ⟨x,t⟩
      rcases hz with ⟨hx,ht⟩
      rcases ht with ⟨htlo,hthi⟩
      change x ∈ PParabolic.euclideanBall (n := n) R ∧ b < t ∧ t < T+1
      exact ⟨hCball hx, by constructor <;> linarith⟩
  }
  let U : Set (PParabolic.Space n × ℝ) := PParabolic.Capacity.continuation d
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p R b ψ z).toReal
  obtain ⟨_, _, _, _, hUnique⟩ := PParabolic.Capacity.Internal.Necessity.compactPotentialSource_weakRiesz hn p hp d
  have hUniqueSource : ∃! μ : Measure U,
      IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U P G ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val) (volume.restrict U) ∧
          (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val z) =
            ∫ z : U, φ.val z.val ∂μ := by
    simpa [U,P,d,PParabolic.Capacity.obstacle,ψ] using hUnique
  obtain ⟨μ, hμ, hμuniq⟩ := hUniqueSource
  obtain ⟨hμloc, hμregular, G, hG', hRiesz⟩ := hμ
  have hclosure : closure (PParabolic.spaceTimeCylinder D l u) =
      closure D ×ˢ Set.Icc l u := by
    rw [PParabolic.spaceTimeCylinder, closure_prod_eq, closure_Ioo (ne_of_lt (lt_trans hlT hTu))]
  have hclosedCylinder : IsCompact (closure (PParabolic.spaceTimeCylinder D l u)) := by
    rw [hclosure]
    exact hDcompact.prod isCompact_Icc
  have hwithin : closure (PParabolic.spaceTimeCylinder D l u) ⊆ U := by
    rw [hclosure]
    intro z hz
    change z.1 ∈ PParabolic.euclideanBall (n := n) R ∧ b < z.2
    exact ⟨hDball hz.1, hbl.trans_le hz.2.1⟩
  have hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D l u P G :=
    hG'.2 D hDopen l u (lt_trans hlT hTu) hclosedCylinder hwithin
  let μcyl : Measure (PParabolic.Space n × ℝ) := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D l u
  have hgradη : MemLp (fun z : PParabolic.Space n × ℝ => PParabolic.FunctionSpaces.smoothSpatialGradient η z.1)
      p.q μcyl := by
    simpa only [μcyl, PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure] using
      (PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p hη hcη).comp_fst
        (volume.restrict (Set.Ioo l u))
  have hfluxInt : Integrable
      (fun z : PParabolic.Space n × ℝ => inner ℝ (PParabolic.Equation.pFlux p (G z))
        (PParabolic.FunctionSpaces.smoothSpatialGradient η z.1)) μcyl :=
    PParabolic.Equation.Internal.integrable_pFlux_inner p hE.gradient_memLp hgradη
  have hsliceTime : (volume.restrict (Set.Ioo l u)) {T} = 0 := by
    rw [Measure.restrict_apply (measurableSet_singleton T)]
    apply le_antisymm
    · calc
        volume ({T} ∩ Set.Ioo l u) ≤ volume ({T} : Set ℝ) :=
          measure_mono Set.inter_subset_left
        _ = 0 := MeasureTheory.NullSingletonClass.measure_singleton (μ := volume) T
    · exact zero_le
  have hslice : μcyl {z : PParabolic.Space n × ℝ | z.2 = T} = 0 := by
    have hset : {z : PParabolic.Space n × ℝ | z.2 = T} = Set.univ ×ˢ ({T} : Set ℝ) := by
      ext z
      simp
    change ((volume.restrict D).prod (volume.restrict (Set.Ioo l u)))
      {z : PParabolic.Space n × ℝ | z.2 = T} = 0
    rw [hset, Measure.prod_prod, hsliceTime]
    simp
  have hθmeas (k : ℕ) : AEStronglyMeasurable (fun z : PParabolic.Space n × ℝ => θ k z.2) μcyl :=
    ((hθ k).continuous.comp continuous_snd).aestronglyMeasurable
  have hlim := boxContact_dominated_shrinking_time_factor μcyl Prod.snd T
    (fun z => inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.FunctionSpaces.smoothSpatialGradient η z.1)) hfluxInt
    δ hδpos hδlim θ hθmeas hθbound hθzero hslice
  have hzeroC (k : ℕ) (z : PParabolic.Space n × ℝ)
      (hz : z ∉ PParabolic.spaceTimeCylinder D l u) :
      θ k z.2 * inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.FunctionSpaces.smoothSpatialGradient η z.1) = 0 := by
    by_cases hx : z.1 ∈ D
    · have ht : z.2 ∉ Set.Ioo l u := by
        intro ht
        exact hz ⟨hx,ht⟩
      have htzero : θ k z.2 = 0 :=
        image_eq_zero_of_notMem_tsupport (fun hs => ht (hθsupport k hs))
      rw [htzero, zero_mul]
    · have hgrad : PParabolic.FunctionSpaces.smoothSpatialGradient η z.1 = 0 := by
        apply PiLp.ext
        intro i
        change fderiv ℝ η z.1 (PParabolic.FunctionSpaces.Internal.basisVec i) = 0
        rw [fderiv_of_notMem_tsupport ℝ (fun hs => hx (hηsupport hs)), zero_apply]
      rw [hgrad, inner_zero_right, mul_zero]
  have hCsub : PParabolic.spaceTimeCylinder D l u ⊆ U := subset_closure.trans hwithin
  have hzeroU (k : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∉ U) :
      θ k z.2 * inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.FunctionSpaces.smoothSpatialGradient η z.1) = 0 :=
    hzeroC k z (fun hzC => hz (hCsub hzC))
  have hEq (k : ℕ) :
      (∫ z in U, θ k z.2 * inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.FunctionSpaces.smoothSpatialGradient η z.1)) =
      ∫ z, θ k z.2 * inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.FunctionSpaces.smoothSpatialGradient η z.1) ∂μcyl := by
    calc
      _ = ∫ z, θ k z.2 * inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.FunctionSpaces.smoothSpatialGradient η z.1) :=
        setIntegral_eq_integral_of_forall_compl_eq_zero (hzeroU k)
      _ = ∫ z in PParabolic.spaceTimeCylinder D l u,
          θ k z.2 * inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.FunctionSpaces.smoothSpatialGradient η z.1) :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero (hzeroC k)).symm
      _ = _ := by
        dsimp only [μcyl, PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, PParabolic.spaceTimeCylinder]
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hlimFull : Tendsto (fun k => ∫ z in U,
      θ k z.2 * inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.FunctionSpaces.smoothSpatialGradient η z.1)) atTop (𝓝 0) := by
    convert hlim using 1
    funext k
    exact hEq k
  refine ⟨μ, ⟨hμloc,hμregular,G,hG',hRiesz,hlimFull⟩, ?_⟩
  intro ν hν
  apply hμuniq ν
  rcases hν with ⟨hνloc,hνregular,Gν,hGν,hRieszν,_⟩
  exact ⟨hνloc,hνregular,Gν,hGν,hRieszν⟩

theorem _root_.PParabolic.Capacity.Internal.Necessity.box_contact_step3_source_time_test_integrable {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b s T amp : ℝ) (hR : 0 < R) (hbs : b < s) (hsT : s < T)
    (hamp : 0 < amp) (lo hi : PParabolic.Space n)
    (hCball : Set.pi Set.univ (fun i : Fin n => Set.Icc (lo i) (hi i)) ⊆
      PParabolic.euclideanBall (n := n) R)
    (η : PParabolic.Space n → ℝ) (θ : ℝ → ℝ)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hcη : HasCompactSupport η)
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hcθ : HasCompactSupport θ) :
    let C : Set (PParabolic.Space n) := Set.pi Set.univ
      (fun i : Fin n => Set.Icc (lo i) (hi i))
    let K : Set (PParabolic.Space n × ℝ) := C ×ˢ Set.Icc s T
    let ψ : PParabolic.Space n × ℝ → ℝ := K.indicator (fun _ => amp)
    let d : PParabolic.CapacityDatum n := {
      radius := R
      bottom := b
      top := T+1
      height := amp
      compactSet := K
      radius_pos := hR
      bottom_lt_top := by linarith
      height_pos := hamp
      isCompact := (isCompact_univ_pi (fun _ : Fin n => isCompact_Icc)).prod isCompact_Icc
      subset := by
        intro z hz
        rcases z with ⟨x,t⟩
        rcases hz with ⟨hx,ht⟩
        rcases ht with ⟨htlo,hthi⟩
        change x ∈ PParabolic.euclideanBall (n := n) R ∧ b < t ∧ t < T+1
        exact ⟨hCball hx, by constructor <;> linarith⟩
    }
    Integrable (fun z => (PParabolic.balayage p R b ψ z).toReal *
      (η z.1 * deriv θ z.2)) (volume.restrict (PParabolic.Capacity.continuation d)) := by
  classical
  let C : Set (PParabolic.Space n) := Set.pi Set.univ
    (fun i : Fin n => Set.Icc (lo i) (hi i))
  let K : Set (PParabolic.Space n × ℝ) := C ×ˢ Set.Icc s T
  let ψ : PParabolic.Space n × ℝ → ℝ := K.indicator (fun _ => amp)
  let d : PParabolic.CapacityDatum n := {
    radius := R
    bottom := b
    top := T+1
    height := amp
    compactSet := K
    radius_pos := hR
    bottom_lt_top := by linarith
    height_pos := hamp
    isCompact := (isCompact_univ_pi (fun _ : Fin n => isCompact_Icc)).prod isCompact_Icc
    subset := by
      intro z hz
      rcases z with ⟨x,t⟩
      rcases hz with ⟨hx,ht⟩
      rcases ht with ⟨htlo,hthi⟩
      change x ∈ PParabolic.euclideanBall (n := n) R ∧ b < t ∧ t < T+1
      exact ⟨hCball hx, by constructor <;> linarith⟩
  }
  let U : Set (PParabolic.Space n × ℝ) := PParabolic.Capacity.continuation d
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p R b ψ z).toReal
  obtain ⟨_,hweak,hbounds,_,_⟩ := PParabolic.Capacity.Internal.Necessity.compactPotentialSource_weakRiesz hn p hp d
  have hweak' : PParabolic.IsWeakSupersolution p U P := by
    simpa [U,P,d,PParabolic.Capacity.obstacle,ψ] using hweak
  have hPmeas : AEStronglyMeasurable P (volume.restrict U) := hweak'.1.1
  have hPbound : ∀ᵐ z ∂volume.restrict U, ‖P z‖ ≤ amp := by
    have hU : IsOpen U := by
      change IsOpen (PParabolic.euclideanBall R ×ˢ Set.Ioi b)
      exact (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi
    filter_upwards [ae_restrict_mem hU.measurableSet] with z hz
    have hb : 0 ≤ P z ∧ P z ≤ amp := by
      simpa [U,P,d,PParabolic.Capacity.obstacle,ψ] using hbounds ⟨z,hz⟩
    simpa only [Real.norm_eq_abs, abs_of_nonneg hb.1] using hb.2
  let q : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest η θ
  have hq : ContDiff ℝ (⊤ : ℕ∞) q := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.contDiff_productTest hη hθ
  have hq1 : ContDiff ℝ 1 q := hq.of_le (by norm_num)
  have hcq : HasCompactSupport q := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.hasCompactSupport_productTest hcη hcθ
  have htest := PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.integrable_timeDerivative hq1 hcq
    (Set.univ : Set (PParabolic.Space n))
  have htest' : Integrable (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q) volume := by
    simpa only [Measure.restrict_univ, ← Measure.volume_eq_prod] using htest
  have hmul := htest'.restrict.bdd_mul hPmeas hPbound
  have hgoal : Integrable (fun z => P z * (η z.1 * deriv θ z.2)) (volume.restrict U) := by
    apply hmul.congr
    filter_upwards with z
    rw [show q = PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest η θ from rfl,
      PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest_timeDerivative hη hθ]
  simpa only [U,P,d,ψ,K,C] using hgoal


private theorem box_contact_product_test_from_riesz_representation {n : ℕ}
    (p : PParabolic.Exponent) (R b : ℝ) (P : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (μ : Measure (PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b)) [IsLocallyFiniteMeasure μ]
    (hRiesz : ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b),
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val) (volume.restrict (PParabolic.Analysis.Comparison.continuationCylinder R b)) ∧
      (∫ z in PParabolic.Analysis.Comparison.continuationCylinder R b, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val z) =
        ∫ z : PParabolic.Analysis.Comparison.continuationCylinder R b, φ.val z.val ∂μ)
    (η : PParabolic.Space n → ℝ) (θ : ℝ → ℝ)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hcη : HasCompactSupport η)
    (hsη : tsupport η ⊆ PParabolic.euclideanBall (n := n) R)
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hcθ : HasCompactSupport θ)
    (hsθ : tsupport θ ⊆ Set.Ioi b)
    (hPint : Integrable (fun z => P z * (η z.1 * deriv θ z.2))
      (volume.restrict (PParabolic.Analysis.Comparison.continuationCylinder R b))) :
    Integrable (fun z : PParabolic.Analysis.Comparison.continuationCylinder R b => η z.val.1 * θ z.val.2) μ ∧
    Integrable (fun z => θ z.2 * inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.FunctionSpaces.smoothSpatialGradient η z.1))
      (volume.restrict (PParabolic.Analysis.Comparison.continuationCylinder R b)) ∧
    (∫ z : PParabolic.Analysis.Comparison.continuationCylinder R b, η z.val.1 * θ z.val.2 ∂μ) =
      -(∫ z in PParabolic.Analysis.Comparison.continuationCylinder R b, P z * (η z.1 * deriv θ z.2)) +
      ∫ z in PParabolic.Analysis.Comparison.continuationCylinder R b,
        θ z.2 * inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.FunctionSpaces.smoothSpatialGradient η z.1) := by
  let U : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder R b
  let test : PParabolic.Analysis.smoothTestSubmodule U :=
    ⟨PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest η θ,
      PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.contDiff_productTest hη hθ,
      PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.hasCompactSupport_productTest hcη hcθ,
      fun z hz => by
        rcases (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.tsupport_productTest hz) with ⟨hx,ht⟩
        exact ⟨hsη hx, hsθ ht⟩⟩
  have hf (z : PParabolic.Space n × ℝ) : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G test.val z =
      -P z * (η z.1 * deriv θ z.2) +
        θ z.2 * inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.FunctionSpaces.smoothSpatialGradient η z.1) := by
    change PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest η θ) z = _
    unfold PParabolic.Equation.LocalEnergy.Weak.weakIntegrand
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest_timeDerivative hη hθ,
      PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest_spatialGradient hη hθ, inner_smul_right]
  have hi : Integrable (fun z : U => η z.val.1 * θ z.val.2) μ := by
    exact PParabolic.Analysis.Internal.PotentialTheory.SmoothFunctionalMeasure.integrable_restrictSmoothTest μ test
  have hw : Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G test.val) (volume.restrict U) := (hRiesz test).1
  have hflux : Integrable (fun z => θ z.2 * inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.FunctionSpaces.smoothSpatialGradient η z.1))
      (volume.restrict U) := by
    apply (hw.add hPint).congr
    filter_upwards with z
    change PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G test.val z + P z * (η z.1 * deriv θ z.2) = _
    rw [hf]
    ring
  refine ⟨hi,hflux,?_⟩
  calc
    (∫ z : U, η z.val.1 * θ z.val.2 ∂μ) = ∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G test.val z := (hRiesz test).2.symm
    _ = ∫ z in U, (-P z * (η z.1 * deriv θ z.2) + θ z.2 * inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.FunctionSpaces.smoothSpatialGradient η z.1)) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall hf
    _ = -(∫ z in U, P z * (η z.1 * deriv θ z.2)) + ∫ z in U, θ z.2 * inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.FunctionSpaces.smoothSpatialGradient η z.1) := by
      simpa only [Pi.add_apply, Pi.neg_apply, neg_mul, integral_neg] using
        (integral_add hPint.neg hflux)

theorem _root_.PParabolic.Capacity.Internal.Necessity.box_contact_step3_source_flux_and_product_identities {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b s T amp : ℝ) (hR : 0 < R) (hbs : b < s) (hsT : s < T)
    (hamp : 0 < amp) (lo hi : PParabolic.Space n)
    (hCball : Set.pi Set.univ (fun i : Fin n => Set.Icc (lo i) (hi i)) ⊆
      PParabolic.euclideanBall (n := n) R)
    (D : Set (PParabolic.Space n)) (hDopen : IsOpen D)
    (hDcompact : IsCompact (closure D))
    (hDball : closure D ⊆ PParabolic.euclideanBall (n := n) R)
    (l u : ℝ) (hbl : b < l) (hlT : l < T) (hTu : T < u) (huTop : u < T+1)
    (η : PParabolic.Space n → ℝ) (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hcη : HasCompactSupport η) (hηsupport : tsupport η ⊆ D)
    (δ : ℕ → ℝ) (hδpos : ∀ k, 0 < δ k)
    (hδlim : Tendsto δ atTop (𝓝 0))
    (θ : ℕ → ℝ → ℝ) (hθ : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (θ k))
    (hcθ : ∀ k, HasCompactSupport (θ k))
    (hθsupport : ∀ k, tsupport (θ k) ⊆ Set.Ioo l u)
    (hθbound : ∀ k t, ‖θ k t‖ ≤ 1)
    (hθzero : ∀ k t, 2 * δ k ≤ |t-T| → θ k t = 0) :
    let C : Set (PParabolic.Space n) := Set.pi Set.univ
      (fun i : Fin n => Set.Icc (lo i) (hi i))
    let K : Set (PParabolic.Space n × ℝ) := C ×ˢ Set.Icc s T
    let ψ : PParabolic.Space n × ℝ → ℝ := K.indicator (fun _ => amp)
    let d : PParabolic.CapacityDatum n := {
      radius := R
      bottom := b
      top := T+1
      height := amp
      compactSet := K
      radius_pos := hR
      bottom_lt_top := by linarith
      height_pos := hamp
      isCompact := (isCompact_univ_pi (fun _ : Fin n => isCompact_Icc)).prod isCompact_Icc
      subset := by
        intro z hz
        rcases z with ⟨x,t⟩
        rcases hz with ⟨hx,ht⟩
        rcases ht with ⟨htlo,hthi⟩
        change x ∈ PParabolic.euclideanBall (n := n) R ∧ b < t ∧ t < T+1
        exact ⟨hCball hx, by constructor <;> linarith⟩
    }
    ∃! μ : Measure (PParabolic.Capacity.continuation d),
      IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Capacity.continuation d)
          (fun z => (PParabolic.balayage p R b ψ z).toReal) G ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation d),
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
            (fun z => (PParabolic.balayage p R b ψ z).toReal) G φ.val)
            (volume.restrict (PParabolic.Capacity.continuation d)) ∧
          (∫ z in PParabolic.Capacity.continuation d, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
            (fun z => (PParabolic.balayage p R b ψ z).toReal) G φ.val z) =
            ∫ z : PParabolic.Capacity.continuation d, φ.val z.val ∂μ) ∧
        Tendsto (fun k => ∫ z in PParabolic.Capacity.continuation d,
          θ k z.2 * inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.FunctionSpaces.smoothSpatialGradient η z.1)) atTop (𝓝 0) ∧
        ∀ k, Integrable (fun z : PParabolic.Capacity.continuation d => η z.val.1 * θ k z.val.2) μ ∧
          Integrable (fun z => θ k z.2 * inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.FunctionSpaces.smoothSpatialGradient η z.1))
            (volume.restrict (PParabolic.Capacity.continuation d)) ∧
          (∫ z : PParabolic.Capacity.continuation d, η z.val.1 * θ k z.val.2 ∂μ) =
            -(∫ z in PParabolic.Capacity.continuation d, (PParabolic.balayage p R b ψ z).toReal * (η z.1 * deriv (θ k) z.2)) +
            ∫ z in PParabolic.Capacity.continuation d, θ k z.2 * inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.FunctionSpaces.smoothSpatialGradient η z.1) := by
  classical
  obtain ⟨μ, ⟨hμloc,hμreg,G,hG,hRiesz,hflux⟩,huniq⟩ :=
    Wiener.Necessity.box_contact_step3_source_full_carrier_flux_vanishes hn p hp R b s T amp hR hbs hsT hamp lo hi hCball
      D hDopen hDcompact hDball l u hbl hlT hTu huTop η hη hcη hηsupport δ hδpos hδlim θ hθ hθsupport hθbound hθzero
  refine ⟨μ,⟨hμloc,hμreg,G,hG,hRiesz,hflux,?_⟩,?_⟩
  · intro k
    have hηball : tsupport η ⊆ PParabolic.euclideanBall (n := n) R :=
      hηsupport.trans (subset_closure.trans hDball)
    have hθbottom : tsupport (θ k) ⊆ Set.Ioi b := by
      intro t ht
      have ht' := hθsupport k ht
      change b < t
      linarith [ht'.1]
    have hi := PParabolic.Capacity.Internal.Necessity.box_contact_step3_source_time_test_integrable hn p hp R b s T amp hR hbs hsT hamp lo hi hCball η (θ k) hη hcη (hθ k) (hcθ k)
    exact @Wiener.Necessity.box_contact_product_test_from_riesz_representation n p R b _ G μ hμloc hRiesz η (θ k) hη hcη hηball (hθ k) (hcθ k) hθbottom hi
  · intro ν hν
    apply huniq ν
    rcases hν with ⟨hνloc,hνreg,Gν,hGν,hRieszν,hfluxν,_⟩
    exact ⟨hνloc,hνreg,Gν,hGν,hRieszν,hfluxν⟩

end Wiener.Necessity
end
