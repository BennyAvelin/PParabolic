/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Infrastructure.Necessity.BoxContactFluxAndProductTests
public import PParabolic.Capacity.Infrastructure.Necessity.HeightComparisonForwardAdmissibility
public import PParabolic.Capacity.Infrastructure.Necessity.BoxContactCenteredTerminalMass
public import PParabolic.Capacity.Infrastructure.Necessity.BoxContactOpenProductTest
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal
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

/-- For any coherent gradient, a bounded time cutoff with shrinking support
annihilates the local flux at a time slice. -/
private theorem coherent_gradient_shrinking_flux {n : ℕ}
    (p : PParabolic.Exponent) (R b T : ℝ)
    (P : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Analysis.Comparison.continuationCylinder R b) P G)
    (D : Set (PParabolic.Space n)) (hDopen : IsOpen D)
    (hDcompact : IsCompact (closure D))
    (hDball : closure D ⊆ PParabolic.euclideanBall (n := n) R)
    (l u : ℝ) (hbl : b < l) (hlT : l < T) (hTu : T < u)
    (η : PParabolic.Space n → ℝ) (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hcη : HasCompactSupport η) (hηsupport : tsupport η ⊆ D)
    (δ : ℕ → ℝ) (hδpos : ∀ k, 0 < δ k)
    (hδlim : Tendsto δ atTop (𝓝 0))
    (θ : ℕ → ℝ → ℝ) (hθ : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (θ k))
    (hθsupport : ∀ k, tsupport (θ k) ⊆ Set.Ioo l u)
    (hθbound : ∀ k t, ‖θ k t‖ ≤ 1)
    (hθzero : ∀ k t, 2 * δ k ≤ |t-T| → θ k t = 0) :
    Tendsto (fun k => ∫ z in PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b,
      θ k z.2 * inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.FunctionSpaces.smoothSpatialGradient η z.1)) atTop (𝓝 0) := by
  let U : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder R b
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
    hG.2 D hDopen l u (lt_trans hlT hTu) hclosedCylinder hwithin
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
  exact hlimFull
end Wiener.Necessity
end

public section
noncomputable section
open Set MeasureTheory Filter Wiener Wiener.Comparison Wiener.LocalEnergy.Weak
open scoped Topology ENNReal
namespace Wiener.Necessity

/-- The actual containing potential has no Riesz mass on the selected cube top. -/
private theorem compactPotential_selected_cube_zero_terminal_mass {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) (s T : ℝ) (hs : d.bottom < s) (hsT : s < T)
    (lo hi : PParabolic.Space n)
    (hCInterior : (interior (Set.pi Set.univ
      (fun i : Fin n => Set.Icc (lo i) (hi i)))).Nonempty)
    (hCube : ∀ i j, hi i - lo i = hi j - lo j)
    (hbox : (Set.pi Set.univ (fun i : Fin n => Set.Icc (lo i) (hi i))) ×ˢ Icc s T ⊆
      d.compactSet) :
    let U := PParabolic.Capacity.continuation d
    let C := Set.pi Set.univ (fun i : Fin n => Icc (lo i) (hi i))
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    ∃! μ : Measure U, IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U P G ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule U, Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val) (volume.restrict U) ∧
          (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val z) = ∫ z : U, φ.val z.val ∂μ) ∧
      μ (Subtype.val ⁻¹' (C ×ˢ ({T} : Set ℝ))) = 0 := by
  classical
  dsimp only
  let U := PParabolic.Capacity.continuation d
  let C := Set.pi Set.univ (fun i : Fin n => Icc (lo i) (hi i))
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  let ψ : PParabolic.Space n × ℝ → ℝ := (C ×ˢ Icc s T).indicator (fun _ => d.height)
  have hCball : C ⊆ PParabolic.euclideanBall d.radius := by
    intro x hx
    have hz : (x,s) ∈ d.compactSet := hbox ⟨hx,le_rfl,hsT.le⟩
    exact (d.subset hz).1
  have hmono := (PParabolic.Capacity.Internal.Necessity.compact_potential_selected_box_preTop hn p hp d s T hs hsT lo hi hCInterior hbox).2.1
  have hsource := PParabolic.Capacity.Internal.Necessity.compactPotentialSource_weakRiesz hn p hp d
  obtain ⟨μ,hμ,hμuniq⟩ := hsource.2.2.2.2
  obtain ⟨hμloc,hμreg,G,hG,hRiesz⟩ := hμ
  have hPmeas : AEStronglyMeasurable P (volume.restrict U) := hsource.2.1.1.1
  have hPbound : ∀ᵐ z ∂volume.restrict U, ‖P z‖ ≤ d.height := by
    filter_upwards [ae_restrict_mem ((PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi).measurableSet] with z hz
    have hb := hsource.2.2.1 ⟨z,hz⟩
    change |P z| ≤ d.height
    rw [abs_of_nonneg hb.1]
    exact hb.2
  have hKmeas : MeasurableSet (Subtype.val ⁻¹' (C ×ˢ ({T} : Set ℝ)) : Set U) := by
    apply MeasurableSet.preimage _ measurable_subtype_coe
    exact (isClosed_set_pi (fun i _ => isClosed_Icc)).measurableSet.prod (measurableSet_singleton T)
  obtain ⟨dlo,dhi,hD,hmargin,hcube,hcompact,hbounded,hball,B,hB,hdata⟩ :=
    PParabolic.Capacity.Internal.Necessity.box_contact_step3_source_cancellation_estimates hn p hp d.radius d.bottom s T d.height
      d.radius_pos hs hsT d.height_pos lo hi hCInterior hCube hCball
  have hboundall : ∀ ε : ℝ, 0 < ε →
      μ (Subtype.val ⁻¹' (C ×ˢ ({T} : Set ℝ))) ≤
        ENNReal.ofReal ((4*B*(volume (PParabolic.Analysis.Comparison.spatialBox dlo dhi)).toReal)*ε) := by
    intro ε hε
    obtain ⟨N,δ,η,hN,hCN,hND,hδ,hbt,htop,htube,hreal,hη,hηc,hηsupp,hηrange,hηone,hvol,h,hh,hlim,θ,hθ⟩ := hdata ε hε
    have hsupp : tsupport η ⊆ PParabolic.Analysis.Comparison.spatialBox dlo dhi := hηsupp.trans hND
    have hηball : tsupport η ⊆ PParabolic.euclideanBall d.radius := hsupp.trans (subset_closure.trans hball)
    have htcont : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (θ k) := fun k => (hθ k).1
    have htcompact : ∀ k, HasCompactSupport (θ k) := fun k => (hθ k).2.1
    have htsupp : ∀ k, tsupport (θ k) ⊆ Ioo (T-δ) (T+δ) := by
      intro k t ht
      have ht' := (hθ k).2.2.1 ht
      have hh' := (hh k).2
      constructor <;> linarith [ht'.1,ht'.2]
    have htbound : ∀ k t, ‖θ k t‖ ≤ 1 := fun k => (hθ k).2.2.2.2.2.2.2.2.2.2.1
    have htzero : ∀ k t, 2*h k ≤ |t-T| → θ k t = 0 := fun k => (hθ k).2.2.2.2.2.2.2.2.2.2.2
    have hflux := coherent_gradient_shrinking_flux p d.radius d.bottom T P G hG
      (PParabolic.Analysis.Comparison.spatialBox dlo dhi) (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen dlo dhi) hcompact hball (T-δ) (T+δ)
      hbt (by linarith) (by linarith) η hη hηc hsupp h (fun k => (hh k).1) hlim θ htcont htsupp htbound htzero
    have hint (k : ℕ) : Integrable (fun z => P z * (η z.1 * deriv (θ k) z.2)) (volume.restrict U) :=
      PParabolic.Capacity.Internal.Necessity.box_contact_time_test_integrable_open U P d.height hPmeas hPbound η (θ k) hη hηc (htcont k) (htcompact k)
    have hsbot (k : ℕ) : tsupport (θ k) ⊆ Ioi d.bottom := by
      intro t ht
      exact hbt.trans ((htsupp k ht).1)
    have hident (k : ℕ) := @PParabolic.Capacity.Internal.Necessity.box_contact_product_test_from_riesz_representation_open n p
      (PParabolic.euclideanBall d.radius) d.bottom P G μ hμloc hRiesz η (θ k) hη hηc hηball
      (htcont k) (htcompact k) (hsbot k) (hint k)
    have hclose (k : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ U)
        (he : η z.1 ≠ 0) (ht : deriv (θ k) z.2 ≠ 0) : |P z-d.height| ≤ ε := by
      have hx : z.1 ∈ N := hηsupp (subset_tsupport η he)
      have ht' : z.2 ∈ Ioo (T-δ) (T+δ) := htsupp k (tsupport_deriv_subset (subset_tsupport (deriv (θ k)) ht))
      have hlow := (htube z.1 hx z.2 ht').1
      have hcmp := hmono z
      have hb := (PParabolic.Capacity.Internal.Legacy.Capacity.compact_reduction_bounds p d).2.2.2.1 ⟨z,hz⟩
      have htop' : PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z ≠ ⊤ :=
        ne_top_of_le_ne_top (EReal.coe_ne_top d.height) hb.2
      have hbot' : PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z ≠ ⊥ :=
        ne_of_gt ((EReal.bot_lt_coe (0:ℝ)).trans_le hb.1)
      have heq : (P z : EReal) = PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z :=
        EReal.coe_toReal htop' hbot'
      have hLow : d.height-ε ≤ P z := by
        apply EReal.coe_le_coe_iff.mp
        rw [heq]
        exact hlow.trans hcmp
      have hUp : P z ≤ d.height := by
        apply EReal.coe_le_coe_iff.mp
        rw [heq]
        exact hb.2
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    have htime (k : ℕ) : |∫ z in U, P z * (η z.1 * deriv (θ k) z.2)| ≤
        4*B*ε*(∫ x,η x) := by
      exact PParabolic.Capacity.Internal.Necessity.box_contact_time_integral_oscillation_bound d.radius d.bottom d.height ε (h k) B
        hε.le (hh k).1 hB.le η (θ k) hη hηc hηball (fun x => (hηrange x).1)
        (htcont k) (htcompact k) (hsbot k) T (hθ k).2.2.1
        (hθ k).2.2.2.2.2.1 P (hint k) (hclose k)
    have hζ0 : ∀ (k : ℕ) (z : U), 0 ≤ η z.val.1 * θ k z.val.2 := by
      intro k z
      exact mul_nonneg (hηrange _).1 ((hθ k).2.2.2.2.1 _).1
    have hζK : ∀ (k : ℕ) (z : U), z ∈ (Subtype.val ⁻¹' (C ×ˢ ({T} : Set ℝ)) : Set U) → η z.val.1 * θ k z.val.2 = 1 := by
      intro k z hz
      have hηz : η z.val.1 = 1 := subset_of_mem_nhdsSet hηone hz.1
      have ht : z.val.2 = T := hz.2
      have hθT : θ k T = 1 := (hθ k).2.2.2.1 T ⟨by linarith [(hh k).1], by linarith [(hh k).1]⟩
      rw [hηz,ht,hθT,one_mul]
    have hζi : ∀ k, Integrable (fun z : U => η z.val.1 * θ k z.val.2) μ := fun k => (hident k).1
    have hidentity : ∀ k, (∫ z : U, η z.val.1 * θ k z.val.2 ∂μ) =
        -(∫ z in U, P z * (η z.1 * deriv (θ k) z.2)) +
          ∫ z in U, θ k z.2 * inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.FunctionSpaces.smoothSpatialGradient η z.1) := fun k => (hident k).2.2
    have hm := PParabolic.Capacity.Internal.Necessity.box_contact_measure_bound_from_product_tests μ (Subtype.val ⁻¹' (C ×ˢ ({T} : Set ℝ))) hKmeas (4*B*ε*(∫ x,η x))
      (fun k z => η z.val.1 * θ k z.val.2)
      (fun k => ∫ z in U, P z * (η z.1 * deriv (θ k) z.2))
      (fun k => ∫ z in U, θ k z.2 * inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.FunctionSpaces.smoothSpatialGradient η z.1))
      hζ0 hζK hζi hidentity htime hflux
    refine hm.trans (ENNReal.ofReal_le_ofReal ?_)
    nlinarith [mul_nonneg hB.le hε.le]
  have hzero : μ (Subtype.val ⁻¹' (C ×ˢ ({T} : Set ℝ))) = 0 :=
    PParabolic.Capacity.Internal.Necessity.box_contact_zero_of_uniform_linear_bound _ (4*B*(volume (PParabolic.Analysis.Comparison.spatialBox dlo dhi)).toReal)
      (by positivity) hboundall
  refine ⟨μ,⟨hμloc,hμreg,⟨G,hG,hRiesz⟩,hzero⟩,?_⟩
  intro ν hν
  exact hμuniq ν ⟨hν.1,hν.2.1,hν.2.2.1⟩
end Wiener.Necessity
end

public section
noncomputable section
open Set MeasureTheory Filter Wiener Wiener.Comparison Wiener.LocalEnergy.Weak
open scoped Topology ENNReal
namespace Wiener.Necessity

theorem _root_.PParabolic.Capacity.Internal.Necessity.finite_cube_union_potential_contact_terminal_mass
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) (N : ℕ) (x0 : Fin N → PParabolic.Space n)
    (r s T : Fin N → ℝ) (hr : ∀ j, 0 < r j) (hst : ∀ j, s j < T j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j))) :
    let U := PParabolic.Capacity.continuation d
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    let C : Fin N → Set (PParabolic.Space n) := fun j =>
      Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j))
    (∀ j, ∀ z, PParabolic.Supersolutions.Comparison.pointwiseReduction p U
      ((C j ×ˢ Icc (s j) (T j)).indicator (fun _ => d.height)) z ≤
      PParabolic.Supersolutions.Comparison.pointwiseReduction p U (PParabolic.Capacity.obstacle d) z) ∧
    (∀ j, ∀ z, PParabolic.balayage p d.radius d.bottom
      ((C j ×ˢ Icc (s j) (T j)).indicator (fun _ => d.height)) z ≤
      PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z) ∧
    (∀ j, ∀ z ∈ C j ×ˢ Ioc (s j) (T j),
      PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z = (d.height : EReal)) ∧
    ∃! μ : Measure U, IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U P G ∧ ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val) (volume.restrict U) ∧
          (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val z) = ∫ z : U, φ.val z.val ∂μ) ∧
      ∀ j, μ (Subtype.val ⁻¹' (C j ×ˢ ({T j} : Set ℝ))) = 0 := by
  classical
  dsimp only
  let U := PParabolic.Capacity.continuation d
  let C : Fin N → Set (PParabolic.Space n) := fun j =>
    Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j))
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  have hsub (j : Fin N) : C j ×ˢ Icc (s j) (T j) ⊆ d.compactSet := by
    intro z hz
    rw [hK]
    exact mem_iUnion.mpr ⟨j,hz⟩
  have hbs (j : Fin N) : d.bottom < s j := by
    have hx : x0 j ∈ C j := by
      intro i _
      exact ⟨le_rfl,by linarith [hr j]⟩
    have hz : (x0 j,s j) ∈ d.compactSet := hsub j ⟨hx,le_rfl,(hst j).le⟩
    exact (d.subset hz).2.1
  have hCint (j : Fin N) : (interior (C j)).Nonempty := by
    let y : PParabolic.Space n := fun i => x0 j i + r j/2
    refine ⟨y,?_⟩
    rw [show C j = Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) from rfl,
      interior_pi_set (Set.toFinite _)]
    intro i _
    change y i ∈ interior (Icc (x0 j i) (x0 j i+r j))
    rw [interior_Icc]
    dsimp [y]
    constructor <;> linarith [hr j]
  have hCube (j : Fin N) : ∀ i k : Fin n,
      (x0 j i+r j)-x0 j i = (x0 j k+r j)-x0 j k := by
    intro i k
    ring
  have hpre (j : Fin N) := PParabolic.Capacity.Internal.Necessity.compact_potential_selected_box_preTop hn p hp d (s j) (T j)
    (hbs j) (hst j) (x0 j) (fun i => x0 j i+r j) (hCint j) (hsub j)
  have hcontact (j : Fin N) := PParabolic.Capacity.Internal.Necessity.compact_potential_selected_box_contact hn p hp d (s j) (T j)
    (hbs j) (hst j) (x0 j) (fun i => x0 j i+r j) (hCint j) (hCube j) (hsub j)
  have hsource := PParabolic.Capacity.Internal.Necessity.compactPotentialSource_weakRiesz hn p hp d
  obtain ⟨μ,hμ,hμuniq⟩ := hsource.2.2.2.2
  refine ⟨fun j => (hpre j).1, fun j => (hpre j).2.1, fun j => hcontact j, μ,
    ⟨hμ.1,hμ.2.1,hμ.2.2,?_⟩,?_⟩
  · intro j
    obtain ⟨ν,hν,_⟩ := Wiener.Necessity.compactPotential_selected_cube_zero_terminal_mass hn p hp d (s j) (T j)
      (hbs j) (hst j) (x0 j) (fun i => x0 j i+r j) (hCint j) (hCube j) (hsub j)
    have heq : ν = μ := hμuniq ν ⟨hν.1,hν.2.1,hν.2.2.1⟩
    rw [← heq]
    exact hν.2.2.2
  · intro ν hν
    exact hμuniq ν ⟨hν.1,hν.2.1,hν.2.2.1⟩
end Wiener.Necessity
end
