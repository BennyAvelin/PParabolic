/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Infrastructure.Necessity.HeightComparisonForwardApproximation
import PParabolic.Capacity.Infrastructure.Necessity.BoxContactArbitraryBallParent
import PParabolic.Capacity.Infrastructure.Necessity.HeightComparisonForwardGradient
import PParabolic.Capacity.Infrastructure.Necessity.HeightComparisonFutureGradientIdentities
import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialZeroTrace
import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialProperties
import PParabolic.Capacity.Infrastructure.Necessity.BoxContactSiblingUses
import PParabolic.FunctionSpaces.Sobolev.SobolevFoundations.JointRepresentatives
import PParabolic.Analysis.LipschitzBoundary
import PParabolic.Equation.Weak.Basic.MeasureAdapters
import PParabolic.Equation.Weak.Testing.Steklov
import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialRieszSupportUse
import PParabolic.Analysis.EnergyDiagonal
import PParabolic.Equation.Operator.FluxLpContinuity
import PParabolic.Capacity.Infrastructure.Necessity.HeightComparisonForwardAdmissibility
import PParabolic.Capacity.Infrastructure.Necessity.ForwardExponentialContinuity
import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialTimeSection
import PParabolic.Equation.Analysis.SmoothApproximation.BallDilationTimeL2
import PParabolic.Equation.Weak.Basic.Integrability
import PParabolic.Regularity.Analysis.SmoothApproximation.MixedCompact
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter Wiener
open scoped ENNReal Topology
namespace Wiener.Necessity
private theorem compactPotential_actual_fullBall_gradient_memLp {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (d : PParabolic.CapacityDatum n)
    (T : ℝ) (hT : d.bottom < T) :
    let D : Set (PParabolic.Space n) := PParabolic.euclideanBall d.radius
    let Q : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo d.bottom T
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom
        (PParabolic.Capacity.obstacle d) z).toReal
    ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      MemLp H p.q (volume.restrict Q) ∧
      ∀ᵐ t ∂volume.restrict (Ioo d.bottom T),
        PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => P (x,t)) (fun x i => H (x,t) i) := by
  dsimp only
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall d.radius
  let Q : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo d.bottom T
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  obtain ⟨w, hwLp, hwP⟩ :=
    PParabolic.Capacity.Internal.Necessity.compactPotential_zero_lateral_sobolev_trace hn p (Or.inr hp) d T hT
  have hD : IsOpen D := PParabolic.Analysis.isOpen_euclideanBall d.radius
  have hDb : Bornology.IsBounded D := PParabolic.Analysis.isBounded_euclideanBall d.radius
  have hLip : PParabolic.Analysis.HasLipschitzBoundary D :=
    PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall d.radius_pos
  let E := PParabolic.FunctionSpaces.DirichletSpace.classContinuousLinearEquiv
    (hn := hn) (p := p) (ho := hD) (hb := hDb)
  let z : PParabolic.FunctionSpaces.Evolution.Time d.bottom T → PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb :=
    fun t => E.symm (w t.val)
  have hz : MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure d.bottom T) :=
    E.symm.toContinuousLinearMap.comp_memLp'
      (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mpr hwLp)
  have hpLoc : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val := by
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hden : 0 < (n : ℝ) + 2 := by positivity
    have hthreshold : 2 * (n : ℝ) / ((n : ℝ) + 2) < 2 := by
      apply (div_lt_iff₀ hden).2
      nlinarith
    exact hthreshold.trans hp
  obtain ⟨U,G,_hUsm,_hGsm,_hUlp,hGlp,hSlice,_hEnergy,_hFinite⟩ :=
    PParabolic.FunctionSpaces.Internal.SobolevFoundations.exists_joint_dirichlet_representatives hn p hD hDb hLip
      hpLoc d.bottom T hT z hz
  let H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y =>
    if ht : y.2 ∈ Ioo d.bottom T then G (y.1,⟨y.2,ht⟩) else 0
  have hG' : MemLp (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time d.bottom T =>
      H (y.1,y.2.val)) p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D d.bottom T) := by
    have hEq : (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time d.bottom T =>
        H (y.1,y.2.val)) = G := by
      funext y
      change (if ht : y.2.val ∈ Ioo d.bottom T then
        G (y.1,⟨y.2.val,ht⟩) else 0) = G y
      rw [dif_pos y.2.property]
    rw [hEq]
    exact hGlp
  have hGp : MemLp H p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D d.bottom T) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff.mp hG'
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D d.bottom T = volume.restrict Q := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict,
      ← Measure.volume_eq_prod]
  have hHlp : MemLp H p.q (volume.restrict Q) := by
    rw [← hμ]
    exact hGp
  have hvalue (t : PParabolic.FunctionSpaces.Evolution.Time d.bottom T) :
      (z t).scalarLp =ᵐ[volume.restrict D] (w t.val).val.fst := by
    change ((E.symm (w t.val)).toClass.val.fst) =ᵐ[volume.restrict D] _
    simp [E, PParabolic.FunctionSpaces.DirichletSpace.classContinuousLinearEquiv_symm_apply]
  let μT := PParabolic.FunctionSpaces.Evolution.timeMeasure d.bottom T
  have hwPSub : ∀ᵐ t ∂μT,
      (fun x => (w t.val).val.fst x) =ᵐ[volume.restrict D] (fun x => P (x,t.val)) := by
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr hwP
  have hSliceP : ∀ᵐ (t : PParabolic.FunctionSpaces.Evolution.Time d.bottom T) ∂μT,
      PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => P (x,t.val)) (fun x i => H (x,t.val) i) := by
    filter_upwards [hSlice, hwPSub] with t ht hpt
    have hval := hvalue t
    have hPae : (fun x => P (x,t.val)) =ᵐ[volume.restrict D]
        fun x => U (x,t) := by
      exact hpt.symm.trans (hval.symm.trans ht.1)
    have hGae : ∀ i : Fin n,
        (fun x => (G (x,t)).ofLp i) =ᵐ[volume.restrict D]
          fun x => (H (x,t.val)).ofLp i := by
      intro i
      filter_upwards [] with x
      change (G (x,t)).ofLp i =
        (if h : t.val ∈ Ioo d.bottom T then G (x,⟨t.val,h⟩) else 0).ofLp i
      rw [dif_pos t.property]
    exact (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := ht.2.2.1) hPae.symm hGae)
  have hSliceP' : ∀ᵐ t ∂volume.restrict (Ioo d.bottom T),
      PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => P (x,t)) (fun x i => H (x,t) i) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp hSliceP
  exact ⟨H,hHlp,hSliceP'⟩


private theorem compactPotential_source_fullBall_gradient_memLp {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (d : PParabolic.CapacityDatum n)
    (T : ℝ) (hT : d.bottom < T) :
    let D : Set (PParabolic.Space n) := PParabolic.euclideanBall d.radius
    let Q : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo d.bottom T
    let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Capacity.continuation d
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω P G ∧
      MemLp G p.q (volume.restrict Q) := by
  dsimp only
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall d.radius
  let Q : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo d.bottom T
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Capacity.continuation d
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  have hSource := PParabolic.Capacity.Internal.Necessity.compactPotentialSource_weakRiesz hn p (Or.inr hp) d
  have hΩ : IsOpen Ω := by
    change IsOpen (PParabolic.euclideanBall d.radius ×ˢ Ioi d.bottom)
    exact (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi
  have hQ : IsOpen Q := (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioo
  have hQΩ : Q ⊆ Ω := by
    intro z hz
    exact ⟨hz.1,hz.2.1⟩
  obtain ⟨μ,hμ,_huniq⟩ := hSource.2.2.2.2
  obtain ⟨G,hG,_hrep⟩ := hμ.2.2
  obtain ⟨H,hHmem,hSlice⟩ :=
    compactPotential_actual_fullBall_gradient_memLp hn p hp d T hT
  have hDb : Bornology.IsBounded D := PParabolic.Analysis.isBounded_euclideanBall d.radius
  let : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo d.bottom T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hQμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D d.bottom T = volume.restrict Q := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
  have hQfinite : IsFiniteMeasure (volume.restrict Q) := by
    have hcyl : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D d.bottom T) := by
      change IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo d.bottom T)))
      infer_instance
    rw [← hQμ]
    exact hcyl
  let : IsFiniteMeasure (volume.restrict Q) := hQfinite
  have hPsm : AEStronglyMeasurable P (volume.restrict Q) := by
    have hPsmΩ : AEStronglyMeasurable P (volume.restrict Ω) := hSource.2.1.1.1
    exact hPsmΩ.mono_measure (Measure.restrict_mono hQΩ le_rfl)
  have hPbound : ∀ᵐ z ∂volume.restrict Q, ‖P z‖ ≤ d.height := by
    have hboundΩ : ∀ᵐ z ∂volume.restrict Ω, ‖P z‖ ≤ d.height := by
      filter_upwards [ae_restrict_mem hΩ.measurableSet] with z hz
      have hbnd := hSource.2.2.1 ⟨z,hz⟩
      rw [Real.norm_eq_abs,abs_of_nonneg hbnd.1]
      exact hbnd.2
    exact hboundΩ.filter_mono (ae_mono (Measure.restrict_mono hQΩ le_rfl))
  have hPmem : MemLp P p.q (volume.restrict Q) := by
    apply MemLp.of_bound hPsm d.height
    exact hPbound
  have hLocalΩ : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p Ω P := hSource.2.1.1
  have hLocalQ : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p Q P := by
    refine ⟨hLocalΩ.1.mono_measure (Measure.restrict_mono hQΩ le_rfl),?_⟩
    intro E hE b c hbc hcompact hsub
    exact hLocalΩ.2 E hE b c hbc hcompact (hsub.trans hQΩ)
  have hGQ : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q P G := by
    refine ⟨hG.1.mono_measure (Measure.restrict_mono hQΩ le_rfl),?_⟩
    intro E hE b c hbc hcompact hsub
    exact hG.2 E hE b c hbc hcompact (hsub.trans hQΩ)
  have hHcoh : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q P H := by
    refine ⟨hHmem.aestronglyMeasurable,?_⟩
    intro E hE b c hbc hcompact hsub
    let Q' : Set (PParabolic.Space n × ℝ) := E ×ˢ Ioo b c
    have hQ' : Q' ⊆ Q := by
      intro z hz
      exact hsub (subset_closure hz)
    have hQ'μ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure E b c = volume.restrict Q' := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
    have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure E b c ≤ volume.restrict Q := by
      rw [hQ'μ]
      exact Measure.restrict_mono hQ' le_rfl
    have hP' : MemLp P p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure E b c) := by
      rw [hQ'μ]
      exact hPmem.mono_measure (Measure.restrict_mono hQ' le_rfl)
    have hH' : MemLp H p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure E b c) :=
      hHmem.mono_measure hmeasure
    have hSlice' : ∀ᵐ t ∂volume.restrict (Ioo b c),
        PParabolic.FunctionSpaces.HasWeakGradientOn E (fun x => P (x,t)) (fun x i => H (x,t) i) := by
      by_cases hEempty : E = ∅
      · subst E
        filter_upwards [] with t
        intro i φ hφ hc hsub
        simp
      · obtain ⟨x,hx⟩ := Set.nonempty_iff_ne_empty.mpr hEempty
        have htime : Ioo b c ⊆ Ioo d.bottom T := by
          intro t ht
          have hz : (x,t) ∈ closure (PParabolic.spaceTimeCylinder E b c) :=
            subset_closure ⟨hx,ht⟩
          exact (hsub hz).2
        have hED : E ⊆ D := by
          intro y hy
          obtain ⟨t,htb,htc⟩ := exists_between hbc
          have hz : (y,t) ∈ PParabolic.spaceTimeCylinder E b c := by
            change y ∈ E ∧ t ∈ Ioo b c
            exact ⟨hy,⟨htb,htc⟩⟩
          exact (hsub (subset_closure hz)).1
        filter_upwards [hSlice.filter_mono
          (ae_mono (Measure.restrict_mono htime le_rfl))] with t ht
        exact PParabolic.FunctionSpaces.Internal.CompactSobolev.weakGradient_mono hED ht
    exact ⟨hP',hH',hSlice'⟩
  obtain ⟨G₀,hG₀m,_hG₀energy,_hG₀pair,hG₀uniq⟩ :=
    PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p hQ P hLocalQ
  have hG₀G : G₀ =ᵐ[volume.restrict Q] G :=
    (hG₀uniq G hGQ.1 (fun E hE b c hbc hcompact hsub =>
      hGQ.2 E hE b c hbc hcompact hsub)).1
  have hG₀H : G₀ =ᵐ[volume.restrict Q] H :=
    (hG₀uniq H hHcoh.1 (fun E hE b c hbc hcompact hsub =>
      hHcoh.2 E hE b c hbc hcompact hsub)).1
  have hGH : G =ᵐ[volume.restrict Q] H := hG₀G.symm.trans hG₀H
  exact ⟨G,hG,hHmem.ae_eq hGH.symm⟩


private theorem compactPotential_any_coherent_gradient_fullBall_memLp {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (d : PParabolic.CapacityDatum n)
    (T : ℝ) (hT : d.bottom < T) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Capacity.continuation d)
      (fun z => (PParabolic.balayage p d.radius d.bottom
        (PParabolic.Capacity.obstacle d) z).toReal) G) :
    MemLp G p.q (volume.restrict (PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom T)) := by
  let U := PParabolic.Capacity.continuation d
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom T
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  have hU : IsOpen U := (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi
  have hQU : Q ⊆ U := fun _ hz => ⟨hz.1,hz.2.1⟩
  obtain ⟨H,hH,hHmem⟩ := compactPotential_source_fullBall_gradient_memLp hn p hp d T hT
  have hlocal : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p U P :=
    (PParabolic.Capacity.Internal.Necessity.compactPotentialSource_weakRiesz hn p (Or.inr hp) d).2.1.1
  obtain ⟨G₀,_hG₀m,_hG₀energy,_hG₀pair,huniq⟩ :=
    PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p hU P hlocal
  have hG₀G : G₀ =ᵐ[volume.restrict U] G :=
    (huniq G hG.1 (fun E hE b c hbc hcompact hsub =>
      hG.2 E hE b c hbc hcompact hsub)).1
  have hG₀H : G₀ =ᵐ[volume.restrict U] H :=
    (huniq H hH.1 (fun E hE b c hbc hcompact hsub =>
      hH.2 E hE b c hbc hcompact hsub)).1
  have hGH : G =ᵐ[volume.restrict Q] H :=
    (hG₀G.symm.trans hG₀H).filter_mono
      (ae_mono (Measure.restrict_mono hQU le_rfl))
  exact hHmem.ae_eq hGH.symm


theorem _root_.PParabolic.Capacity.Internal.Necessity.compactPotential_any_coherent_gradient_slab_memLp {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (d : PParabolic.CapacityDatum n)
    (a c : ℝ) (hba : d.bottom ≤ a) (hac : a < c)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Capacity.continuation d)
      (fun z => (PParabolic.balayage p d.radius d.bottom
        (PParabolic.Capacity.obstacle d) z).toReal) G) :
    MemLp G p.q (volume.restrict (PParabolic.euclideanBall d.radius ×ˢ Ioo a c)) := by
  have hwhole := Wiener.Necessity.compactPotential_any_coherent_gradient_fullBall_memLp
    hn p hp d c (lt_of_le_of_lt hba hac) G hG
  apply hwhole.mono_measure
  apply Measure.restrict_mono _ le_rfl
  intro z hz
  exact ⟨hz.1,lt_of_le_of_lt hba hz.2.1,hz.2.2⟩


private theorem tendsto_integral_of_uniformOn_compact_support
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) [Measure.Regular μ] (K : Set X) (hK : IsCompact K)
    (hμK : μ K < ⊤) (hsupport : μ.support ⊆ K)
    (v : X → ℝ) (hv : ContinuousOn v K) (vs : ℕ → X → ℝ)
    (hvs : ∀ j, AEStronglyMeasurable (vs j) μ)
    (hlim : TendstoUniformlyOn vs v atTop K) :
    Tendsto (fun j => ∫ z, vs j z ∂μ) atTop (𝓝 (∫ z, v z ∂μ)) := by
  have hs : ∀ᵐ z ∂μ, z ∈ μ.support := Measure.support_mem_ae_of_regular
  have hae : ∀ᵐ z ∂μ, z ∈ K := by
    filter_upwards [hs] with z hz
    exact hsupport hz
  have hfinite : μ univ < ⊤ :=
    (measure_mono_ae (hae.mono (fun _ hz _ => hz))).trans_lt hμK
  let : IsFiniteMeasure μ := ⟨hfinite⟩
  have hc : IsCompact ((fun z => |v z|) '' K) :=
    hK.image_of_continuousOn (continuous_abs.comp_continuousOn hv)
  obtain ⟨C, hC⟩ := hc.bddAbove
  have hC' : ∀ z ∈ K, |v z| ≤ C := by
    intro z hz
    exact hC ⟨z, hz, rfl⟩
  have hunif := (Metric.tendstoUniformlyOn_iff.mp hlim) 1 zero_lt_one
  apply tendsto_integral_filter_of_dominated_convergence (bound := fun _ => C + 1)
    (Eventually.of_forall hvs) ?_ (integrable_const _) ?_
  · filter_upwards [hunif] with j hj
    filter_upwards [hae] with z hz
    have hd : |v z - vs j z| < 1 := by simpa only [Real.dist_eq] using hj z hz
    have hb := abs_le.mp (hC' z hz)
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [(abs_lt.mp hd).2], by linarith [(abs_lt.mp hd).1]⟩
  · filter_upwards [hae] with z hz
    exact hlim.tendsto_at hz


private theorem tendsto_weak_energy_pairing_of_strong_test
    {n : ℕ} (p : PParabolic.Exponent) (μ : Measure (PParabolic.Space n × ℝ))
    (V : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (T : PParabolic.Space n × ℝ → ℝ) (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (Ts : ℕ → PParabolic.Space n × ℝ → ℝ) (Hs : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hV : MemLp V 2 μ) (hG : MemLp G p.q μ)
    (hT : MemLp T 2 μ) (hH : MemLp H p.q μ)
    (hTs : ∀ j, MemLp (Ts j) 2 μ) (hHs : ∀ j, MemLp (Hs j) p.q μ)
    (hTlim : Tendsto (fun j => eLpNorm (Ts j - T) 2 μ) atTop (𝓝 0))
    (hHlim : Tendsto (fun j => eLpNorm (Hs j - H) p.q μ) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ z, -V z * Ts j z + inner ℝ (PParabolic.Equation.pFlux p (G z)) (Hs j z) ∂μ)
      atTop (𝓝 (∫ z, -V z * T z + inner ℝ (PParabolic.Equation.pFlux p (G z)) (H z) ∂μ)) := by
  have hVlim : Tendsto (fun _ : ℕ => eLpNorm (V - V) 2 μ) atTop (𝓝 0) := by
    simpa only [sub_self, eLpNorm_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0))
  have htime := PParabolic.Analysis.Internal.EnergyDiagonal.tendsto_integral_mul_of_eLpNorm
    (fun _ => hV) hTs hV hT hVlim hTlim
  have hflux : MemLp (fun z => PParabolic.Equation.pFlux p (G z)) p.dual.q μ := PParabolic.Equation.Internal.memLp_pFlux p hG
  let P := PParabolic.Analysis.Internal.fluxLpPairing (μ := μ) (n := n) p
  have hHLp := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' Hs hHs H hH).2 hHlim
  have heq (W : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (hW : MemLp W p.q μ) :
      P (hflux.toLp _) (hW.toLp W) = ∫ z, inner ℝ (PParabolic.Equation.pFlux p (G z)) (W z) ∂μ := by
    rw [PParabolic.Analysis.Internal.fluxLpPairing_apply]
    apply integral_congr_ae
    filter_upwards [hflux.coeFn_toLp, hW.coeFn_toLp] with z hzF hzW
    rw [hzF, hzW]
  have hspace : Tendsto (fun j => ∫ z, inner ℝ (PParabolic.Equation.pFlux p (G z)) (Hs j z) ∂μ) atTop
      (𝓝 (∫ z, inner ℝ (PParabolic.Equation.pFlux p (G z)) (H z) ∂μ)) := by
    have ht := (P (hflux.toLp _)).continuous.tendsto (hH.toLp H) |>.comp hHLp
    simpa only [Function.comp_def, heq] using ht
  have hseq (j : ℕ) :
      (∫ z, -V z * Ts j z + inner ℝ (PParabolic.Equation.pFlux p (G z)) (Hs j z) ∂μ) =
      -(∫ z, V z * Ts j z ∂μ) + ∫ z, inner ℝ (PParabolic.Equation.pFlux p (G z)) (Hs j z) ∂μ := by
    have ht : Integrable (fun z => -V z * Ts j z) μ := by
      have heq : (-(V * Ts j)) = (fun z => -V z * Ts j z) := by
        funext z
        simp only [Pi.neg_apply, Pi.mul_apply, neg_mul]
      rw [← heq]
      exact (hV.integrable_mul (hTs j)).neg
    rw [integral_add ht (PParabolic.Analysis.Internal.integrable_dual_inner p hflux (hHs j))]
    simp only [neg_mul, integral_neg]
  have htarget :
      (∫ z, -V z * T z + inner ℝ (PParabolic.Equation.pFlux p (G z)) (H z) ∂μ) =
      -(∫ z, V z * T z ∂μ) + ∫ z, inner ℝ (PParabolic.Equation.pFlux p (G z)) (H z) ∂μ := by
    have ht : Integrable (fun z => -V z * T z) μ := by
      have heq : (-(V * T)) = (fun z => -V z * T z) := by
        funext z
        simp only [Pi.neg_apply, Pi.mul_apply, neg_mul]
      rw [← heq]
      exact (hV.integrable_mul hT).neg
    rw [integral_add ht (PParabolic.Analysis.Internal.integrable_dual_inner p hflux hH)]
    simp only [neg_mul, integral_neg]
  simpa only [hseq, htarget] using htime.neg.add hspace


private theorem riesz_pairing_of_uniform_and_strong_test_approximation
    {n : ℕ} (p : PParabolic.Exponent) (U Q : Set (PParabolic.Space n × ℝ)) (hQU : Q ⊆ U)
    (μ : Measure U) [Measure.Regular μ] (K : Set U) (hK : IsCompact K)
    (hμK : μ K < ⊤) (hsupport : μ.support ⊆ K)
    (V : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (v : U → ℝ) (hv : ContinuousOn v K)
    (T : PParabolic.Space n × ℝ → ℝ) (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (ψ : ℕ → PParabolic.Analysis.smoothTestSubmodule U)
    (hψsupport : ∀ j, tsupport (ψ j).val ⊆ Q)
    (hψuniform : TendstoUniformlyOn (fun j (z : U) => (ψ j).val z.val) v atTop K)
    (hV : MemLp V 2 (volume.restrict Q)) (hG : MemLp G p.q (volume.restrict Q))
    (hT : MemLp T 2 (volume.restrict Q)) (hH : MemLp H p.q (volume.restrict Q))
    (hTs : ∀ j, MemLp (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (ψ j).val) 2
      (volume.restrict Q))
    (hHs : ∀ j, MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ j).val) p.q
      (volume.restrict Q))
    (hTlim : Tendsto (fun j => eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (ψ j).val - T)
      2 (volume.restrict Q)) atTop (𝓝 0))
    (hHlim : Tendsto (fun j => eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ j).val - H)
      p.q (volume.restrict Q)) atTop (𝓝 0))
    (hrep : ∀ j, (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V G (ψ j).val z) =
      ∫ z : U, (ψ j).val z.val ∂μ) :
    (∫ z in Q, -V z * T z + inner ℝ (PParabolic.Equation.pFlux p (G z)) (H z)) =
      ∫ z : U, v z ∂μ := by
  have hsource := tendsto_integral_of_uniformOn_compact_support μ K hK hμK hsupport
    v hv (fun j z => (ψ j).val z.val)
    (fun j => ((ψ j).property.1.continuous.comp continuous_subtype_val).aestronglyMeasurable)
    hψuniform
  have henergy := tendsto_weak_energy_pairing_of_strong_test p (volume.restrict Q) V G T H
    (fun j => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (ψ j).val)
    (fun j => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ j).val)
    hV hG hT hH hTs hHs hTlim hHlim
  have hseq (j : ℕ) :
      (∫ z in Q, -V z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (ψ j).val z +
        inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ j).val z)) =
      ∫ z : U, (ψ j).val z.val ∂μ := by
    have hzQ (z : PParabolic.Space n × ℝ) (hz : z ∉ Q) :
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V G (ψ j).val z = 0 :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p V G (ψ j).val
        (fun hs => hz (hψsupport j hs))
    have hzU (z : PParabolic.Space n × ℝ) (hz : z ∉ U) :
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V G (ψ j).val z = 0 :=
      hzQ z (fun hq => hz (hQU hq))
    have heq : (∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V G (ψ j).val z) =
        ∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V G (ψ j).val z := by
      calc
        _ = ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V G (ψ j).val z :=
          setIntegral_eq_integral_of_forall_compl_eq_zero hzQ
        _ = ∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V G (ψ j).val z :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero hzU).symm
    simpa only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand] using heq.trans (hrep j)
  have heqfun : (fun j => ∫ z in Q, -V z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (ψ j).val z +
      inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ j).val z)) =
      (fun j => ∫ z : U, (ψ j).val z.val ∂μ) := funext hseq
  rw [heqfun] at henergy
  exact tendsto_nhds_unique henergy hsource


theorem _root_.PParabolic.Capacity.Internal.Necessity.compactPotential_memLp_two_full_ball_slab {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (d : PParabolic.CapacityDatum n)
    (a c : ℝ) (hba : d.bottom < a) :
    MemLp (fun z => (PParabolic.balayage p d.radius d.bottom
      (PParabolic.Capacity.obstacle d) z).toReal) 2
      (volume.restrict (PParabolic.euclideanBall d.radius ×ˢ Ioo a c)) := by
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.euclideanBall d.radius ×ˢ Ioo a c
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  have hQU : Q ⊆ PParabolic.Capacity.continuation d := by
    intro z hz
    change z.1 ∈ PParabolic.euclideanBall d.radius ∧ d.bottom < z.2
    exact ⟨hz.1, hba.trans hz.2.1⟩
  have hQbd : Bornology.IsBounded Q :=
    (PParabolic.Analysis.isBounded_euclideanBall d.radius).prod (isCompact_Icc.isBounded.subset Ioo_subset_Icc_self)
  let : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.mpr hQbd.measure_lt_top.ne
  have hsource := PParabolic.Capacity.Internal.Necessity.compactPotentialSource_weakRiesz hn p (Or.inr hp) d
  have hm : AEStronglyMeasurable P (volume.restrict Q) :=
    hsource.2.1.1.1.mono_measure (Measure.restrict_mono_set volume hQU)
  apply MemLp.of_bound hm d.height
  filter_upwards [ae_restrict_mem ((PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioo).measurableSet]
    with z hz
  have hb := hsource.2.2.1 ⟨z,hQU hz⟩
  change 0 ≤ P z ∧ P z ≤ d.height at hb
  simpa only [Real.norm_eq_abs, abs_of_nonneg hb.1] using hb.2


theorem _root_.PParabolic.Capacity.Internal.Necessity.compactPotential_source_riesz_support_and_mass
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) :
    ∃! μ : Measure (PParabolic.Capacity.continuation d),
      IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Capacity.continuation d)
          (fun z => (PParabolic.balayage p d.radius d.bottom
            (PParabolic.Capacity.obstacle d) z).toReal) G ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation d),
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
            (fun z => (PParabolic.balayage p d.radius d.bottom
              (PParabolic.Capacity.obstacle d) z).toReal) G φ)
            (volume.restrict (PParabolic.Capacity.continuation d)) ∧
          (∫ z in PParabolic.Capacity.continuation d, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
            (fun z => (PParabolic.balayage p d.radius d.bottom
              (PParabolic.Capacity.obstacle d) z).toReal) G φ z) =
            ∫ z : PParabolic.Capacity.continuation d, φ.val z.val ∂μ) ∧
      μ (Subtype.val ⁻¹' d.compactSet) < ⊤ ∧
      μ.support ⊆ {z : PParabolic.Capacity.continuation d | z.val ∈ d.compactSet} := by
  have hKcont : d.compactSet ⊆ PParabolic.Analysis.Comparison.continuationCylinder d.radius d.bottom := by
    intro z hz
    have hz' := d.subset hz
    change z.1 ∈ PParabolic.euclideanBall d.radius ∧ z.2 ∈ Ioo d.bottom d.top at hz'
    change z.1 ∈ PParabolic.euclideanBall d.radius ∧ d.bottom < z.2
    exact ⟨hz'.1, hz'.2.1⟩
  have hs := PParabolic.Capacity.Internal.Necessity.compactContinuity_necPotentials_support_use hn p (Or.inr hp)
    d.radius d.bottom d.height d.radius_pos d.height_pos
    (fun _ => d.compactSet) (fun _ => d.isCompact)
    d.compactSet d.isCompact hKcont (fun _ => Set.Subset.rfl) 0
  have hm := PParabolic.Capacity.Internal.Capacity.compact_reduction_riesz_mass_source hn p (Or.inr hp) d
  have hu := PParabolic.Capacity.Internal.Necessity.compactPotentialSource_weakRiesz hn p (Or.inr hp) d
  obtain ⟨μ, hμ, hμunique⟩ := hm
  obtain ⟨ν, hν, _⟩ := hs
  obtain ⟨ρ, _hρ, hρunique⟩ := hu.2.2.2.2
  have hμρ : μ = ρ := hρunique μ ⟨hμ.1, hμ.2.1, hμ.2.2.1⟩
  have hνρ : ν = ρ := hρunique ν ⟨hν.1, hν.2.1, hν.2.2.1⟩
  have hνμ : ν = μ := hνρ.trans hμρ.symm
  refine ⟨μ, ⟨hμ.1, hμ.2.1, hμ.2.2.1, hμ.2.2.2, ?_⟩, ?_⟩
  · change (μ : Measure (PParabolic.Analysis.Comparison.continuationCylinder d.radius d.bottom)).support ⊆
      {z : PParabolic.Analysis.Comparison.continuationCylinder d.radius d.bottom | z.val ∈ d.compactSet}
    have hνsupp := hν.2.2.2
    rw [hνμ] at hνsupp
    exact hνsupp
  · intro η hη
    exact hμunique η ⟨hη.1, hη.2.1, hη.2.2.1, hη.2.2.2.1⟩


private theorem compactPotential_riesz_uniform_source_pairing
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (v : PParabolic.Capacity.continuation d → ℝ)
    (hv : ContinuousOn v (Subtype.val ⁻¹' d.compactSet))
    (ψ : ℕ → PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation d))
    (hψ : TendstoUniformlyOn (fun j (z : PParabolic.Capacity.continuation d) => (ψ j).val z.val)
      v atTop (Subtype.val ⁻¹' d.compactSet)) :
    ∃ μ : Measure (PParabolic.Capacity.continuation d),
      IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Capacity.continuation d)
          (fun z => (PParabolic.balayage p d.radius d.bottom
            (PParabolic.Capacity.obstacle d) z).toReal) G ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation d),
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
            (fun z => (PParabolic.balayage p d.radius d.bottom
              (PParabolic.Capacity.obstacle d) z).toReal) G φ)
            (volume.restrict (PParabolic.Capacity.continuation d)) ∧
          (∫ z in PParabolic.Capacity.continuation d, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
            (fun z => (PParabolic.balayage p d.radius d.bottom
              (PParabolic.Capacity.obstacle d) z).toReal) G φ z) =
            ∫ z : PParabolic.Capacity.continuation d, φ.val z.val ∂μ) ∧
      μ (Subtype.val ⁻¹' d.compactSet) < ⊤ ∧
      μ.support ⊆ {z : PParabolic.Capacity.continuation d | z.val ∈ d.compactSet} ∧
      Tendsto (fun j => ∫ z : PParabolic.Capacity.continuation d, (ψ j).val z.val ∂μ)
        atTop (𝓝 (∫ z, v z ∂μ)) := by
  have hKcont : d.compactSet ⊆ PParabolic.Capacity.continuation d := by
    intro z hz
    have hz' := d.subset hz
    change z.1 ∈ PParabolic.euclideanBall d.radius ∧ z.2 ∈ Ioo d.bottom d.top at hz'
    change z.1 ∈ PParabolic.euclideanBall d.radius ∧ d.bottom < z.2
    exact ⟨hz'.1, hz'.2.1⟩
  let f : d.compactSet → PParabolic.Capacity.continuation d := fun z => ⟨z.val, hKcont z.property⟩
  have hf : Continuous f := by fun_prop
  have hrange : Set.range f = (Subtype.val ⁻¹' d.compactSet : Set (PParabolic.Capacity.continuation d)) := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact x.property
    · intro hz
      exact ⟨⟨z.val, hz⟩, Subtype.ext rfl⟩
  have hKcompact : IsCompact (Subtype.val ⁻¹' d.compactSet : Set (PParabolic.Capacity.continuation d)) := by
    rw [← hrange]
    exact @isCompact_range d.compactSet (PParabolic.Capacity.continuation d) inferInstance inferInstance
      (isCompact_iff_compactSpace.mp d.isCompact) f hf
  obtain ⟨μ, hμ, _⟩ := PParabolic.Capacity.Internal.Necessity.compactPotential_source_riesz_support_and_mass hn p hp d
  let : Measure.Regular μ := hμ.2.1
  have hlim := tendsto_integral_of_uniformOn_compact_support μ
    (Subtype.val ⁻¹' d.compactSet) hKcompact hμ.2.2.2.1 hμ.2.2.2.2 v hv
    (fun j z => (ψ j).val z.val)
    (fun j => ((ψ j).property.1.continuous.comp continuous_subtype_val).aestronglyMeasurable)
    hψ
  exact ⟨μ, hμ.1, hμ.2.1, hμ.2.2.1, hμ.2.2.2.1, hμ.2.2.2.2, hlim⟩


private theorem riesz_pairings_add_of_uniform_and_strong_test_approximation
    {n : ℕ} (p : PParabolic.Exponent) (U Q : Set (PParabolic.Space n × ℝ)) (hQU : Q ⊆ U)
    (μ₁ μ₂ : Measure U) [Measure.Regular μ₁] [Measure.Regular μ₂]
    (K : Set U) (hK : IsCompact K) (hμ₁K : μ₁ K < ⊤) (hμ₂K : μ₂ K < ⊤)
    (hsupport₁ : μ₁.support ⊆ K) (hsupport₂ : μ₂.support ⊆ K)
    (V₁ V₂ : PParabolic.Space n × ℝ → ℝ) (G₁ G₂ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (v₁ v₂ : U → ℝ) (hv₁ : ContinuousOn v₁ K) (hv₂ : ContinuousOn v₂ K)
    (T₁ T₂ : PParabolic.Space n × ℝ → ℝ) (H₁ H₂ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (ψ₁ ψ₂ : ℕ → PParabolic.Analysis.smoothTestSubmodule U)
    (hψsupport₁ : ∀ j, tsupport (ψ₁ j).val ⊆ Q)
    (hψsupport₂ : ∀ j, tsupport (ψ₂ j).val ⊆ Q)
    (hψuniform₁ : TendstoUniformlyOn (fun j (z : U) => (ψ₁ j).val z.val) v₁ atTop K)
    (hψuniform₂ : TendstoUniformlyOn (fun j (z : U) => (ψ₂ j).val z.val) v₂ atTop K)
    (hV₁ : MemLp V₁ 2 (volume.restrict Q)) (hV₂ : MemLp V₂ 2 (volume.restrict Q))
    (hG₁ : MemLp G₁ p.q (volume.restrict Q)) (hG₂ : MemLp G₂ p.q (volume.restrict Q))
    (hT₁ : MemLp T₁ 2 (volume.restrict Q)) (hT₂ : MemLp T₂ 2 (volume.restrict Q))
    (hH₁ : MemLp H₁ p.q (volume.restrict Q)) (hH₂ : MemLp H₂ p.q (volume.restrict Q))
    (hTs₁ : ∀ j, MemLp (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (ψ₁ j).val) 2 (volume.restrict Q))
    (hTs₂ : ∀ j, MemLp (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (ψ₂ j).val) 2 (volume.restrict Q))
    (hHs₁ : ∀ j, MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ₁ j).val) p.q (volume.restrict Q))
    (hHs₂ : ∀ j, MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ₂ j).val) p.q (volume.restrict Q))
    (hTlim₁ : Tendsto (fun j => eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (ψ₁ j).val - T₁) 2
      (volume.restrict Q)) atTop (𝓝 0))
    (hTlim₂ : Tendsto (fun j => eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (ψ₂ j).val - T₂) 2
      (volume.restrict Q)) atTop (𝓝 0))
    (hHlim₁ : Tendsto (fun j => eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ₁ j).val - H₁) p.q
      (volume.restrict Q)) atTop (𝓝 0))
    (hHlim₂ : Tendsto (fun j => eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ₂ j).val - H₂) p.q
      (volume.restrict Q)) atTop (𝓝 0))
    (hrep₁ : ∀ j, (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V₁ G₁ (ψ₁ j).val z) =
      ∫ z : U, (ψ₁ j).val z.val ∂μ₁)
    (hrep₂ : ∀ j, (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V₂ G₂ (ψ₂ j).val z) =
      ∫ z : U, (ψ₂ j).val z.val ∂μ₂) :
    ((∫ z in Q, -V₁ z * T₁ z + inner ℝ (PParabolic.Equation.pFlux p (G₁ z)) (H₁ z)) =
      ∫ z : U, v₁ z ∂μ₁) ∧
    ((∫ z in Q, -V₂ z * T₂ z + inner ℝ (PParabolic.Equation.pFlux p (G₂ z)) (H₂ z)) =
      ∫ z : U, v₂ z ∂μ₂) ∧
    ((∫ z in Q, -V₁ z * T₁ z + inner ℝ (PParabolic.Equation.pFlux p (G₁ z)) (H₁ z)) +
      (∫ z in Q, -V₂ z * T₂ z + inner ℝ (PParabolic.Equation.pFlux p (G₂ z)) (H₂ z)) =
      (∫ z : U, v₁ z ∂μ₁) + ∫ z : U, v₂ z ∂μ₂) := by
  have h₁ := riesz_pairing_of_uniform_and_strong_test_approximation p U Q hQU μ₁ K hK
    hμ₁K hsupport₁ V₁ G₁ v₁ hv₁ T₁ H₁ ψ₁ hψsupport₁ hψuniform₁
    hV₁ hG₁ hT₁ hH₁ hTs₁ hHs₁ hTlim₁ hHlim₁ hrep₁
  have h₂ := riesz_pairing_of_uniform_and_strong_test_approximation p U Q hQU μ₂ K hK
    hμ₂K hsupport₂ V₂ G₂ v₂ hv₂ T₂ H₂ ψ₂ hψsupport₂ hψuniform₂
    hV₂ hG₂ hT₂ hH₂ hTs₂ hHs₂ hTlim₂ hHlim₂ hrep₂
  exact ⟨h₁,h₂,congrArg₂ (· + ·) h₁ h₂⟩

private theorem compactPotential_riesz_pairing_of_uniform_and_strong_test_approximation
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (a c : ℝ) (hba : d.bottom < a) (hac : a < c)
    (v : PParabolic.Capacity.continuation d → ℝ)
    (hv : ContinuousOn v (Subtype.val ⁻¹' d.compactSet))
    (T : PParabolic.Space n × ℝ → ℝ) (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (ψ : ℕ → PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation d))
    (hψsupport : ∀ j, tsupport (ψ j).val ⊆ PParabolic.euclideanBall d.radius ×ˢ Ioo a c)
    (hψuniform : TendstoUniformlyOn
      (fun j (z : PParabolic.Capacity.continuation d) => (ψ j).val z.val) v atTop
      (Subtype.val ⁻¹' d.compactSet))
    (hT : MemLp T 2 (volume.restrict (PParabolic.euclideanBall d.radius ×ˢ Ioo a c)))
    (hH : MemLp H p.q (volume.restrict (PParabolic.euclideanBall d.radius ×ˢ Ioo a c)))
    (hTs : ∀ j, MemLp (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (ψ j).val) 2
      (volume.restrict (PParabolic.euclideanBall d.radius ×ˢ Ioo a c)))
    (hHs : ∀ j, MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ j).val) p.q
      (volume.restrict (PParabolic.euclideanBall d.radius ×ˢ Ioo a c)))
    (hTlim : Tendsto (fun j => eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (ψ j).val - T)
      2 (volume.restrict (PParabolic.euclideanBall d.radius ×ˢ Ioo a c))) atTop (𝓝 0))
    (hHlim : Tendsto (fun j => eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ j).val - H)
      p.q (volume.restrict (PParabolic.euclideanBall d.radius ×ˢ Ioo a c))) atTop (𝓝 0)) :
    ∃ (μ : Measure (PParabolic.Capacity.continuation d)) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Capacity.continuation d)
        (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal) G ∧
      μ.support ⊆ {z : PParabolic.Capacity.continuation d | z.val ∈ d.compactSet} ∧
      (∫ z in PParabolic.euclideanBall d.radius ×ˢ Ioo a c,
        -(PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal * T z +
          inner ℝ (PParabolic.Equation.pFlux p (G z)) (H z)) = ∫ z, v z ∂μ := by
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.euclideanBall d.radius ×ˢ Ioo a c
  let U := PParabolic.Capacity.continuation d
  let V : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  have hQU : Q ⊆ U := fun _ hz => ⟨hz.1,hba.trans hz.2.1⟩
  obtain ⟨μ,hloc,hreg,⟨G,hG,hrep⟩,_hfinite,hsupport,hsource⟩ :=
    compactPotential_riesz_uniform_source_pairing hn p hp d v hv ψ hψuniform
  have hV := PParabolic.Capacity.Internal.Necessity.compactPotential_memLp_two_full_ball_slab hn p hp d a c hba
  have hGQ := PParabolic.Capacity.Internal.Necessity.compactPotential_any_coherent_gradient_slab_memLp hn p hp d a c hba.le hac G hG
  have henergy := tendsto_weak_energy_pairing_of_strong_test p (volume.restrict Q) V G T H
    (fun j => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (ψ j).val)
    (fun j => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ j).val)
    hV hGQ hT hH hTs hHs hTlim hHlim
  have hseq (j : ℕ) :
      (∫ z in Q, -V z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (ψ j).val z +
        inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ j).val z)) =
      ∫ z : U, (ψ j).val z.val ∂μ := by
    have hzQ (z : PParabolic.Space n × ℝ) (hz : z ∉ Q) :
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V G (ψ j).val z = 0 :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p V G (ψ j).val
        (fun hs => hz (hψsupport j hs))
    have hzU (z : PParabolic.Space n × ℝ) (hz : z ∉ U) :
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V G (ψ j).val z = 0 :=
      hzQ z (fun hq => hz (hQU hq))
    have heq : (∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V G (ψ j).val z) =
        ∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V G (ψ j).val z := by
      calc
        _ = ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V G (ψ j).val z :=
          setIntegral_eq_integral_of_forall_compl_eq_zero hzQ
        _ = ∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V G (ψ j).val z :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero hzU).symm
    simpa only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand] using heq.trans (hrep (ψ j)).2
  have heqfun : (fun j => ∫ z in Q,
      -V z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (ψ j).val z +
        inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ j).val z)) =
      (fun j => ∫ z : U, (ψ j).val z.val ∂μ) := funext hseq
  rw [heqfun] at henergy
  exact ⟨μ,G,hloc,hreg,hG,hsupport,tendsto_nhds_unique henergy hsource⟩

private theorem two_compactPotential_riesz_pairings_of_approximations
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : Fin 2 → PParabolic.CapacityDatum n) (a c : Fin 2 → ℝ)
    (hba : ∀ i, (d i).bottom < a i) (hac : ∀ i, a i < c i)
    (v : ∀ i, PParabolic.Capacity.continuation (d i) → ℝ)
    (hv : ∀ i, ContinuousOn (v i) (Subtype.val ⁻¹' (d i).compactSet))
    (T : Fin 2 → PParabolic.Space n × ℝ → ℝ) (H : Fin 2 → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (ψ : ∀ i, ℕ → PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation (d i)))
    (hψsupport : ∀ i j, tsupport (ψ i j).val ⊆ PParabolic.euclideanBall (d i).radius ×ˢ Ioo (a i) (c i))
    (hψuniform : ∀ i, TendstoUniformlyOn
      (fun j (z : PParabolic.Capacity.continuation (d i)) => (ψ i j).val z.val) (v i) atTop
      (Subtype.val ⁻¹' (d i).compactSet))
    (hT : ∀ i, MemLp (T i) 2 (volume.restrict (PParabolic.euclideanBall (d i).radius ×ˢ Ioo (a i) (c i))))
    (hH : ∀ i, MemLp (H i) p.q (volume.restrict (PParabolic.euclideanBall (d i).radius ×ˢ Ioo (a i) (c i))))
    (hTs : ∀ i j, MemLp (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (ψ i j).val) 2
      (volume.restrict (PParabolic.euclideanBall (d i).radius ×ˢ Ioo (a i) (c i))))
    (hHs : ∀ i j, MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ i j).val) p.q
      (volume.restrict (PParabolic.euclideanBall (d i).radius ×ˢ Ioo (a i) (c i))))
    (hTlim : ∀ i, Tendsto (fun j => eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (ψ i j).val - T i)
      2 (volume.restrict (PParabolic.euclideanBall (d i).radius ×ˢ Ioo (a i) (c i)))) atTop (𝓝 0))
    (hHlim : ∀ i, Tendsto (fun j => eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ i j).val - H i)
      p.q (volume.restrict (PParabolic.euclideanBall (d i).radius ×ˢ Ioo (a i) (c i)))) atTop (𝓝 0)) :
    ∃ (μ : ∀ i, Measure (PParabolic.Capacity.continuation (d i))) (G : Fin 2 → PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      (∀ i, IsLocallyFiniteMeasure (μ i) ∧ Measure.Regular (μ i) ∧
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Capacity.continuation (d i))
          (fun z => (PParabolic.balayage p (d i).radius (d i).bottom (PParabolic.Capacity.obstacle (d i)) z).toReal) (G i) ∧
        (μ i).support ⊆ {z : PParabolic.Capacity.continuation (d i) | z.val ∈ (d i).compactSet}) ∧
      (∀ i, (∫ z in PParabolic.euclideanBall (d i).radius ×ˢ Ioo (a i) (c i),
        -(PParabolic.balayage p (d i).radius (d i).bottom (PParabolic.Capacity.obstacle (d i)) z).toReal * T i z +
          inner ℝ (PParabolic.Equation.pFlux p (G i z)) (H i z)) = ∫ z, v i z ∂(μ i)) ∧
      ((∫ z in PParabolic.euclideanBall (d 0).radius ×ˢ Ioo (a 0) (c 0),
        -(PParabolic.balayage p (d 0).radius (d 0).bottom (PParabolic.Capacity.obstacle (d 0)) z).toReal * T 0 z +
          inner ℝ (PParabolic.Equation.pFlux p (G 0 z)) (H 0 z)) +
       (∫ z in PParabolic.euclideanBall (d 1).radius ×ˢ Ioo (a 1) (c 1),
        -(PParabolic.balayage p (d 1).radius (d 1).bottom (PParabolic.Capacity.obstacle (d 1)) z).toReal * T 1 z +
          inner ℝ (PParabolic.Equation.pFlux p (G 1 z)) (H 1 z))) =
       (∫ z, v 0 z ∂(μ 0)) + ∫ z, v 1 z ∂(μ 1) := by
  have h (i : Fin 2) := compactPotential_riesz_pairing_of_uniform_and_strong_test_approximation
    hn p hp (d i) (a i) (c i) (hba i) (hac i) (v i) (hv i) (T i) (H i) (ψ i)
    (hψsupport i) (hψuniform i) (hT i) (hH i) (hTs i) (hHs i) (hTlim i) (hHlim i)
  choose μ G hloc hreg hgrad hsupp hpair using h
  exact ⟨μ,G,fun i => ⟨hloc i,hreg i,hgrad i,hsupp i⟩,hpair,
    congrArg₂ (· + ·) (hpair 0) (hpair 1)⟩
end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener Wiener.LocalEnergy.Weak Wiener.Comparison
open scoped ENNReal Topology
namespace Wiener.Necessity
private theorem compactPotential_finite_cubes_spatial_continuity_all_intervals
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (N : ℕ) (x0 : Fin N → PParabolic.Space n)
    (r s T : Fin N → ℝ) (hr : ∀ j, 0 < r j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j))) :
    ∀ t ∈ Ioi d.bottom, (∀ j, t ≠ s j) →
      ContinuousOn (fun x => (PParabolic.balayage p d.radius d.bottom
        (PParabolic.Capacity.obstacle d) (x,t)).toReal) (PParabolic.euclideanBall d.radius) := by
  let U := PParabolic.Capacity.continuation d
  let P : PParabolic.Space n × ℝ → ℝ := fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  have hopen : IsOpen U := (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi
  have hoffOpen : IsOpen (U \ d.compactSet) := hopen.sdiff d.isCompact.isClosed
  have hoff : ContinuousOn P (U \ d.compactSet) :=
    (PParabolic.Capacity.Internal.Necessity.compactPotential_properties hn p (Or.inr hp) d).2.2.2.2.2.1.1
  have hsub (j : Fin N) :
      (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j)) ⊆ d.compactSet := by
    intro z hz
    rw [hK]
    exact mem_iUnion.mpr ⟨j,hz⟩
  intro t ht hnot
  apply continuousOn_of_forall_continuousAt
  intro x hx
  have hz : (x,t) ∈ U := ⟨hx,ht⟩
  have hAt : ContinuousAt P (x,t) := by
    by_cases hzK : (x,t) ∈ d.compactSet
    · rw [hK] at hzK
      obtain ⟨j,hj⟩ := mem_iUnion.mp hzK
      let lo : PParabolic.Space n := x0 j
      let hi : PParabolic.Space n := fun i => x0 j i + r j
      let C : Set (PParabolic.Space n) := Set.pi Set.univ (fun i : Fin n => Icc (lo i) (hi i))
      have hx0 : lo ∈ C := by
        intro i _
        exact ⟨le_rfl,by dsimp [lo,hi]; linarith [hr j]⟩
      have hstj : s j < T j := lt_of_lt_of_le (lt_of_le_of_ne hj.2.1 (Ne.symm (hnot j))) hj.2.2
      have hbs : d.bottom < s j := by
        have hzS : (lo,s j) ∈ d.compactSet := hsub j ⟨hx0,le_rfl,hstj.le⟩
        exact (d.subset hzS).2.1
      have hCint : (interior C).Nonempty := by
        let y : PParabolic.Space n := fun i => x0 j i + r j/2
        refine ⟨y,?_⟩
        rw [show C = Set.pi Set.univ (fun i : Fin n => Icc (lo i) (hi i)) from rfl,
          interior_pi_set (Set.toFinite _)]
        intro i _
        change y i ∈ interior (Icc (lo i) (hi i))
        rw [interior_Icc]
        dsimp [y,lo,hi]
        constructor <;> linarith [hr j]
      have hCube : ∀ i k, hi i-lo i = hi k-lo k := by
        intro i k
        dsimp [hi,lo]
        ring
      have htime : t ∈ Ioc (s j) (T j) := ⟨lt_of_le_of_ne hj.2.1 (Ne.symm (hnot j)),hj.2.2⟩
      have hval := PParabolic.Capacity.Internal.Necessity.compact_potential_selected_box_contact hn p (Or.inr hp) d (s j) (T j)
        hbs hstj lo hi hCint hCube (hsub j) (x,t) ⟨hj.1,htime⟩
      have hreal : P (x,t) = d.height := by
        change (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) (x,t)).toReal = d.height
        rw [hval,EReal.toReal_coe]
      exact PParabolic.Capacity.Internal.Necessity.compactPotential_continuous_at_height_contact p d (x,t) hz hreal
    · exact (hoff (x,t) ⟨hz,hzK⟩).continuousAt (hoffOpen.mem_nhds ⟨hz,hzK⟩)
  exact hAt.comp (x := x) (continuous_id.prodMk continuous_const).continuousAt

theorem _root_.PParabolic.Capacity.Internal.Necessity.compactPotential_height_forward_average_continuous_all_intervals
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (lambda τ : ℝ)
    (hlambda : 0 < lambda ∧ lambda ≤ 1) (hτ : 0 < τ)
    (N : ℕ) (x0 : Fin N → PParabolic.Space n) (r s T : Fin N → ℝ)
    (hr : ∀ j, 0 < r j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j)))
    (θ : ℝ → ℝ) (hθ : Continuous θ) :
    let dOne : PParabolic.CapacityDatum n :=
      { radius := d.radius, bottom := d.bottom, top := d.top, height := 1,
        compactSet := d.compactSet, radius_pos := d.radius_pos,
        bottom_lt_top := d.bottom_lt_top, height_pos := by norm_num,
        isCompact := d.isCompact, subset := d.subset }
    let dLambda : PParabolic.CapacityDatum n :=
      { radius := d.radius, bottom := d.bottom, top := d.top, height := lambda,
        compactSet := d.compactSet, radius_pos := d.radius_pos,
        bottom_lt_top := d.bottom_lt_top, height_pos := hlambda.1,
        isCompact := d.isCompact, subset := d.subset }
    let POne : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal
    let PLambda : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
    let q : PParabolic.Space n × ℝ → ℝ := fun z => lambda * POne z - PLambda z
    let avg : PParabolic.Space n × ℝ → ℝ := fun z =>
      τ⁻¹ * ∫ u in Ioi z.2, q (z.1,u) * Real.exp ((z.2-u)/τ)
    ContinuousOn avg (PParabolic.Capacity.continuation d) ∧
    ContinuousOn (fun z => θ z.2 * avg z) (PParabolic.Capacity.continuation d) ∧
    ContinuousOn (fun z => (-lambda) * (θ z.2 * avg z)) (PParabolic.Capacity.continuation d) := by
  dsimp only
  let dOne : PParabolic.CapacityDatum n :=
    { radius := d.radius, bottom := d.bottom, top := d.top, height := 1,
      compactSet := d.compactSet, radius_pos := d.radius_pos,
      bottom_lt_top := d.bottom_lt_top, height_pos := by norm_num,
      isCompact := d.isCompact, subset := d.subset }
  let dLambda : PParabolic.CapacityDatum n :=
    { radius := d.radius, bottom := d.bottom, top := d.top, height := lambda,
      compactSet := d.compactSet, radius_pos := d.radius_pos,
      bottom_lt_top := d.bottom_lt_top, height_pos := hlambda.1,
      isCompact := d.isCompact, subset := d.subset }
  let POne : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal
  let PLambda : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
  let q : PParabolic.Space n × ℝ → ℝ := fun z => lambda * POne z - PLambda z
  have hsec := PParabolic.Capacity.Internal.Necessity.compactPotential_height_difference_time_sections hn p hp d lambda hlambda
  dsimp only at hsec
  have hbad : ∀ᵐ t ∂volume.restrict (Ioi d.bottom), ∀ j, t ≠ s j := by
    apply ae_all_iff.mpr
    intro j
    rw [ae_iff]
    simpa only [not_ne_iff, ofPred_eq_eq_singleton] using
      (measure_singleton (s j) : (volume.restrict (Ioi d.bottom)) {s j} = 0)
  have h1 : ∀ᵐ t ∂volume.restrict (Ioi d.bottom),
      ContinuousOn (fun x => POne (x,t)) (PParabolic.euclideanBall d.radius) := by
    filter_upwards [hbad,ae_restrict_mem measurableSet_Ioi] with t ht hb
    exact Wiener.Necessity.compactPotential_finite_cubes_spatial_continuity_all_intervals hn p hp dOne N x0 r s T hr
      (by simpa only [dOne] using hK) t hb ht
  have hL : ∀ᵐ t ∂volume.restrict (Ioi d.bottom),
      ContinuousOn (fun x => PLambda (x,t)) (PParabolic.euclideanBall d.radius) := by
    filter_upwards [hbad,ae_restrict_mem measurableSet_Ioi] with t ht hb
    exact Wiener.Necessity.compactPotential_finite_cubes_spatial_continuity_all_intervals hn p hp dLambda N x0 r s T hr
      (by simpa only [dLambda] using hK) t hb ht
  have hslice : ∀ᵐ t ∂volume.restrict (Ioi d.bottom),
      ContinuousOn (fun x => q (x,t)) (PParabolic.euclideanBall d.radius) := by
    filter_upwards [h1,hL] with t ht1 htL
    exact (ht1.const_mul lambda).sub htL
  have hcont := PParabolic.Capacity.Internal.Necessity.continuousOn_forward_exponential_of_ae_spatial_slices
    (PParabolic.euclideanBall d.radius) d.bottom τ lambda hτ hlambda.1.le (fun x t => q (x,t))
    (fun x hx => (hsec x hx).1)
    (fun x hx => (ae_restrict_mem measurableSet_Ioi).mono fun t ht => (hsec x hx).2 t ht) hslice
  have hcut := (hθ.comp continuous_snd).continuousOn.mul hcont
  exact ⟨hcont,hcut,hcut.const_mul (-lambda)⟩
theorem _root_.PParabolic.Capacity.Internal.Necessity.compactPotential_height_forward_smooth_approximation_all_intervals
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (lambda τ a c : ℝ)
    (hlambda : 0 < lambda ∧ lambda ≤ 1) (hτ : 0 < τ)
    (hba : d.bottom < a) (hac : a < c)
    (N : ℕ) (x0 : Fin N → PParabolic.Space n) (r s T : Fin N → ℝ)
    (hr : ∀ j, 0 < r j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j)))
    (hKQ : d.compactSet ⊆ PParabolic.euclideanBall d.radius ×ˢ Ioo a c)
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hcθ : HasCompactSupport θ)
    (hsθ : tsupport θ ⊆ Ioo a c) :
    ∃ GOne GLambda : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
    let dOne : PParabolic.CapacityDatum n :=
      { radius := d.radius, bottom := d.bottom, top := d.top, height := 1,
        compactSet := d.compactSet, radius_pos := d.radius_pos,
        bottom_lt_top := d.bottom_lt_top, height_pos := by norm_num,
        isCompact := d.isCompact, subset := d.subset }
    let dLambda : PParabolic.CapacityDatum n :=
      { radius := d.radius, bottom := d.bottom, top := d.top, height := lambda,
        compactSet := d.compactSet, radius_pos := d.radius_pos,
        bottom_lt_top := d.bottom_lt_top, height_pos := hlambda.1,
        isCompact := d.isCompact, subset := d.subset }
    let POne : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal
    let PLambda : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
    PParabolic.IsWeakSupersolutionWith p (PParabolic.Capacity.continuation d) POne GOne ∧
    PParabolic.IsWeakSupersolutionWith p (PParabolic.Capacity.continuation d) PLambda GLambda ∧
    let q : PParabolic.Space n × ℝ → ℝ := fun z => lambda * POne z - PLambda z
    let avg : PParabolic.Space n × ℝ → ℝ := fun z =>
      τ⁻¹ * ∫ s in Ioi z.2, q (z.1,s) * Real.exp ((z.2-s)/τ)
    let v : PParabolic.Space n × ℝ → ℝ := fun z => θ z.2 * avg z
    let D : PParabolic.Space n × ℝ → ℝ := fun z =>
      deriv θ z.2 * avg z + θ z.2 * ((avg z - q z)/τ)
    let G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => θ z.2 •
      (lambda • (∫ s in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-s)/τ)) • GOne (z.1,s)) -
        ∫ s in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-s)/τ)) • GLambda (z.1,s))
    let U := PParabolic.Capacity.continuation d
    let Q := PParabolic.euclideanBall d.radius ×ˢ Ioo a c
    let K : Set U := Subtype.val ⁻¹' d.compactSet
    ContinuousOn (fun z : U => v z.val) K ∧
    MemLp D 2 (volume.restrict Q) ∧ MemLp G p.q (volume.restrict Q) ∧
    ∃ ψ : ℕ → PParabolic.Analysis.smoothTestSubmodule U,
      (∀ j, tsupport (ψ j).val ⊆ Q) ∧
      TendstoUniformlyOn (fun j (z : U) => (ψ j).val z.val) (fun z : U => v z.val) atTop K ∧
      (∀ j, MemLp (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (ψ j).val) 2 (volume.restrict Q)) ∧
      (∀ j, MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ j).val) p.q (volume.restrict Q)) ∧
      Tendsto (fun j => eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (ψ j).val - D)
        2 (volume.restrict Q)) atTop (𝓝 0) ∧
      Tendsto (fun j => eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ j).val - G)
        p.q (volume.restrict Q)) atTop (𝓝 0) := by
  dsimp only
  let dOne : PParabolic.CapacityDatum n :=
    { radius := d.radius, bottom := d.bottom, top := d.top, height := 1,
      compactSet := d.compactSet, radius_pos := d.radius_pos,
      bottom_lt_top := d.bottom_lt_top, height_pos := by norm_num,
      isCompact := d.isCompact, subset := d.subset }
  let dLambda : PParabolic.CapacityDatum n :=
    { radius := d.radius, bottom := d.bottom, top := d.top, height := lambda,
      compactSet := d.compactSet, radius_pos := d.radius_pos,
      bottom_lt_top := d.bottom_lt_top, height_pos := hlambda.1,
      isCompact := d.isCompact, subset := d.subset }
  let POne : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal
  let PLambda : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
  let q : PParabolic.Space n × ℝ → ℝ := fun z => lambda * POne z - PLambda z
  let avg : PParabolic.Space n × ℝ → ℝ := fun z =>
    τ⁻¹ * ∫ s in Ioi z.2, q (z.1,s) * Real.exp ((z.2-s)/τ)
  let v : PParabolic.Space n × ℝ → ℝ := fun z => θ z.2 * avg z
  let D : PParabolic.Space n × ℝ → ℝ := fun z =>
    deriv θ z.2 * avg z + θ z.2 * ((avg z-q z)/τ)
  let B := PParabolic.euclideanBall (n := n) d.radius
  let Q := B ×ˢ Ioo a c
  let U := PParabolic.Capacity.continuation d
  obtain ⟨H1,H2,hR1,hR2,hE1,hE2,hsl⟩ :=
    PParabolic.Capacity.Internal.Necessity.compactPotential_height_forward_cutoff_zeroTrace_slices hn p hp d lambda hlambda
  let G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => θ z.2 •
    (lambda • (∫ s in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-s)/τ)) • H1 (z.1,s)) -
      ∫ s in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-s)/τ)) • H2 (z.1,s))
  have htime := PParabolic.Capacity.Internal.Necessity.compactPotential_height_forward_time_composition hn p hp d lambda hlambda hτ
    a c hba θ hθ hcθ hac hsθ
  have hcont := PParabolic.Capacity.Internal.Necessity.compactPotential_height_forward_average_continuous_all_intervals hn p hp d lambda τ hlambda hτ
    N x0 r s T hr hK θ hθ.continuous
  have hV : MemLp v p.q (volume.restrict Q) := htime.2.2.1.1
  have hD : MemLp D 2 (volume.restrict Q) := htime.2.2.1.2.2
  have hH1 : MemLp H1 p.q (volume.restrict U) := by
    apply (integrable_norm_rpow_iff hR1.1.2.1 p.q_ne_zero p.q_lt_top.ne).mp
    simpa only [p.q_toReal] using hE1
  have hH2 : MemLp H2 p.q (volume.restrict U) := by
    apply (integrable_norm_rpow_iff hR2.1.2.1 p.q_ne_zero p.q_lt_top.ne).mp
    simpa only [p.q_toReal] using hE2
  have ha1 := PParabolic.Capacity.Internal.Necessity.memLp_forward_average_on_future_slab p B (PParabolic.Analysis.isOpen_euclideanBall d.radius).measurableSet
    d.bottom a c τ hba hτ H1 hH1
  have ha2 := PParabolic.Capacity.Internal.Necessity.memLp_forward_average_on_future_slab p B (PParabolic.Analysis.isOpen_euclideanBall d.radius).measurableSet
    d.bottom a c τ hba hτ H2 hH2
  obtain ⟨C,hC⟩ := hθ.continuous.norm.bddAbove_range_of_hasCompactSupport hcθ.norm
  have hθtop : MemLp (fun z : PParabolic.Space n × ℝ => θ z.2) ∞ (volume.restrict Q) :=
    memLp_top_of_bound (hθ.continuous.comp continuous_snd).aestronglyMeasurable C
      (Eventually.of_forall fun z => hC (mem_range_self z.2))
  have hG : MemLp G p.q (volume.restrict Q) := ((ha1.const_smul lambda).sub ha2).smul hθtop
  obtain ⟨M,hM,hMbound⟩ := htime.2.2.2.2.1
  obtain ⟨a',c',haa,hac',hc'c,hsupport⟩ := htime.2.2.2.2.2.1
  have hslices : ∀ᵐ t ∂volume.restrict (Ioo a c),
      ∃ u : PParabolic.FunctionSpaces.W10pFunction B p.q,
        (fun x => v (x,t)) =ᵐ[volume.restrict B] u.toFun ∧
        (fun x => G (x,t)) =ᵐ[volume.restrict B] fun x => PParabolic.HilbertVec.ofVec (u.grad x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hsl τ t hτ (hba.trans ht.1) (θ t)
  have hts : ∃ aa cc : ℝ, a < aa ∧ aa < cc ∧ cc < c ∧
      ∀ᵐ z ∂volume.restrict Q, z.2 ∉ Icc aa cc → v z = 0 := by
    exact ⟨a',c',haa,hac',hc'c,Eventually.of_forall fun z hz => (hsupport z hz).1⟩
  have hweak : ∀ φ : PParabolic.Space n × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Q →
      (∫ z, v z * fderiv ℝ φ z (0,1) ∂volume.restrict Q) =
        -(∫ z, D z * φ z ∂volume.restrict Q) := by
    intro φ hφ hcφ hsφ
    simpa only [PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative] using (htime.2.2.2.2.2.2 φ hφ hcφ hsφ).1
  have hmixed := PParabolic.Equation.Internal.exists_ball_smooth_mixed_uniform_L2_time_approximation p (0 : PParabolic.Space n)
    d.radius d.radius_pos a c hac v G D M hM
    (by simpa only [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero] using hV)
    (by simpa only [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero] using hG)
    (by simpa only [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero] using hD)
    (by simpa only [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero] using hMbound.mono (fun _ h => h.1))
    (by rw [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero]; exact hslices)
    (by simpa only [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero] using hts)
    (by simpa only [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero] using
      (hcont.2.1.mono (show Q ⊆ U from fun _ hz => ⟨hz.1,hba.trans hz.2.1⟩)))
    (by simpa only [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero] using hweak)
  rw [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero] at hmixed
  obtain ⟨aa,cc,vseq,haa',hacc,hcc,hreg,hvlim,hcoord,hgradlim,htimelim,hpositive,huniform⟩ := hmixed
  have hQU : Q ⊆ U := fun _ hz => ⟨hz.1,hba.trans hz.2.1⟩
  have hvsQ (j : ℕ) : tsupport (vseq j) ⊆ Q := by
    intro z hz
    have hs := (hreg j).2.2.1 hz
    exact ⟨hs.1,haa'.trans_le hs.2.1,lt_of_le_of_lt hs.2.2 hcc⟩
  let ψ : ℕ → PParabolic.Analysis.smoothTestSubmodule U := fun j =>
    ⟨vseq j,(hreg j).1,(hreg j).2.1,(hvsQ j).trans hQU⟩
  have hvU : ContinuousOn (fun z : U => v z.val) (Subtype.val ⁻¹' d.compactSet) := by
    apply hcont.2.1.comp continuous_subtype_val.continuousOn
    intro z _
    exact z.property
  have huni := huniform d.compactSet d.isCompact hKQ
  have huniU : TendstoUniformlyOn (fun j (z : U) => (ψ j).val z.val)
      (fun z : U => v z.val) atTop (Subtype.val ⁻¹' d.compactSet) := by
    rw [Metric.tendstoUniformlyOn_iff] at huni ⊢
    intro ε hε
    filter_upwards [huni ε hε] with j hj z hz
    exact hj z.val hz
  refine ⟨H1,H2,hR1,hR2,hvU,hD,hG,ψ,?_,huniU,?_,?_,?_,?_⟩
  · exact hvsQ
  · intro j
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative (hreg j).1 (hreg j).2.1 2 (volume.restrict Q)
  · intro j
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient (hreg j).1 (hreg j).2.1 p.q (volume.restrict Q)
  · change Tendsto (fun j => eLpNorm (fun z => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (vseq j) z - D z)
        2 (volume.restrict Q)) atTop (𝓝 0)
    simpa only [PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative] using htimelim
  · change Tendsto (fun j => eLpNorm (fun z => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (vseq j) z - G z)
        p.q (volume.restrict Q)) atTop (𝓝 0)
    exact hgradlim
end Wiener.Necessity
end

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Wiener Wiener.LocalEnergy.Weak
open scoped ENNReal Topology
namespace Wiener.Necessity

private theorem compactPotential_riesz_pairing_with_source_representation
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (a c : ℝ) (hba : d.bottom < a) (hac : a < c)
    (v : PParabolic.Capacity.continuation d → ℝ)
    (hv : ContinuousOn v (Subtype.val ⁻¹' d.compactSet))
    (T : PParabolic.Space n × ℝ → ℝ) (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (ψ : ℕ → PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation d))
    (hψsupport : ∀ j, tsupport (ψ j).val ⊆ PParabolic.euclideanBall d.radius ×ˢ Ioo a c)
    (hψuniform : TendstoUniformlyOn
      (fun j (z : PParabolic.Capacity.continuation d) => (ψ j).val z.val) v atTop
      (Subtype.val ⁻¹' d.compactSet))
    (hT : MemLp T 2 (volume.restrict (PParabolic.euclideanBall d.radius ×ˢ Ioo a c)))
    (hH : MemLp H p.q (volume.restrict (PParabolic.euclideanBall d.radius ×ˢ Ioo a c)))
    (hTs : ∀ j, MemLp (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (ψ j).val) 2
      (volume.restrict (PParabolic.euclideanBall d.radius ×ˢ Ioo a c)))
    (hHs : ∀ j, MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ j).val) p.q
      (volume.restrict (PParabolic.euclideanBall d.radius ×ˢ Ioo a c)))
    (hTlim : Tendsto (fun j => eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (ψ j).val - T)
      2 (volume.restrict (PParabolic.euclideanBall d.radius ×ˢ Ioo a c))) atTop (𝓝 0))
    (hHlim : Tendsto (fun j => eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ j).val - H)
      p.q (volume.restrict (PParabolic.euclideanBall d.radius ×ˢ Ioo a c))) atTop (𝓝 0)) :
    ∃ (μ : Measure (PParabolic.Capacity.continuation d)) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Capacity.continuation d)
        (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal) G ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation d),
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
          (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal) G φ.val)
          (volume.restrict (PParabolic.Capacity.continuation d)) ∧
        (∫ z in PParabolic.Capacity.continuation d, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
          (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal) G φ.val z) =
          ∫ z : PParabolic.Capacity.continuation d, φ.val z.val ∂μ) ∧
      μ.support ⊆ {z : PParabolic.Capacity.continuation d | z.val ∈ d.compactSet} ∧
      (∫ z in PParabolic.euclideanBall d.radius ×ˢ Ioo a c,
        -(PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal * T z +
          inner ℝ (PParabolic.Equation.pFlux p (G z)) (H z)) = ∫ z, v z ∂μ := by
  let U := PParabolic.Capacity.continuation d
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.euclideanBall d.radius ×ˢ Ioo a c
  let K : Set U := Subtype.val ⁻¹' d.compactSet
  let V : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  have hQU : Q ⊆ U := fun _ hz => ⟨hz.1,hba.trans hz.2.1⟩
  have hKcont : d.compactSet ⊆ U := by
    intro z hz
    exact ⟨(d.subset hz).1,(d.subset hz).2.1⟩
  let f : d.compactSet → U := fun z => ⟨z.val, hKcont z.property⟩
  have hf : Continuous f := by fun_prop
  have hrange : Set.range f = K := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact x.property
    · intro hz
      exact ⟨⟨z.val, hz⟩, Subtype.ext rfl⟩
  have hKcompact : IsCompact K := by
    rw [← hrange]
    exact @isCompact_range d.compactSet U inferInstance inferInstance
      (isCompact_iff_compactSpace.mp d.isCompact) f hf
  obtain ⟨μ,hloc,hreg,⟨G,hG,hrep⟩,hfinite,hsupp,_hlim⟩ :=
    compactPotential_riesz_uniform_source_pairing hn p hp d v hv ψ hψuniform
  let : Measure.Regular μ := hreg
  have hV := PParabolic.Capacity.Internal.Necessity.compactPotential_memLp_two_full_ball_slab hn p hp d a c hba
  have hGQ := PParabolic.Capacity.Internal.Necessity.compactPotential_any_coherent_gradient_slab_memLp hn p hp d a c hba.le hac G hG
  have hpair := riesz_pairing_of_uniform_and_strong_test_approximation p U Q hQU μ K hKcompact
    hfinite hsupp V G v hv T H ψ hψsupport hψuniform hV hGQ hT hH hTs hHs hTlim hHlim
    (fun j => (hrep (ψ j)).2)
  exact ⟨μ,G,hloc,hreg,hG,hrep,hsupp,hpair⟩

/-- Transfer the single-box top tube to every box of the actual source. -/
private theorem compactPotential_finite_box_source_top_tubes
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (N : ℕ) (x0 : Fin N → PParabolic.Space n) (r s T : Fin N → ℝ)
    (hr : ∀ j, 0 < r j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j)))
    (hBoxUniversal : ∀ (e : PParabolic.CapacityDatum n) (x0 : PParabolic.Space n) (r s T : ℝ),
      0 < r → e.bottom < s → s < T →
      e.compactSet = Set.pi Set.univ (fun i : Fin n => Icc (x0 i) (x0 i+r)) ×ˢ Icc s T →
      ∀ μ : Measure (PParabolic.Capacity.continuation e),
      (IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
        (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Capacity.continuation e)
            (fun z => (PParabolic.balayage p e.radius e.bottom
              (PParabolic.Capacity.obstacle e) z).toReal) G ∧
          ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation e),
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
              (fun z => (PParabolic.balayage p e.radius e.bottom
                (PParabolic.Capacity.obstacle e) z).toReal) G φ.val)
              (volume.restrict (PParabolic.Capacity.continuation e)) ∧
            (∫ z in PParabolic.Capacity.continuation e,
              PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
                (fun z => (PParabolic.balayage p e.radius e.bottom
                  (PParabolic.Capacity.obstacle e) z).toReal) G φ.val z) =
              ∫ z : PParabolic.Capacity.continuation e, φ.val z.val ∂μ)) →
      (∀ x ∈ Set.pi Set.univ (fun i : Fin n => Icc (x0 i) (x0 i+r)),
        ∀ t ∈ Ioc s T, (PParabolic.balayage p e.radius e.bottom
          (PParabolic.Capacity.obstacle e) (x,t)).toReal = e.height) ∧
      (∀ ε : ℝ, 0 < ε → ∃ N : Set (PParabolic.Space n), IsOpen N ∧
        Set.pi Set.univ (fun i : Fin n => Icc (x0 i) (x0 i+r)) ⊆ N ∧
        ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ N, ∀ t ∈ Ioo (T-δ) (T+δ),
          e.height-ε ≤ (PParabolic.balayage p e.radius e.bottom
            (PParabolic.Capacity.obstacle e) (x,t)).toReal ∧
          (PParabolic.balayage p e.radius e.bottom
            (PParabolic.Capacity.obstacle e) (x,t)).toReal ≤ e.height) ∧
      μ (Subtype.val ⁻¹' (Set.pi Set.univ (fun i : Fin n => Icc (x0 i) (x0 i+r)) ×ˢ
        Set.singleton T)) = 0) :
    ∀ j : Fin N, s j < T j → ∀ ε : ℝ, 0 < ε → ∃ V : Set (PParabolic.Space n), IsOpen V ∧
      Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ⊆ V ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ V, ∀ t ∈ Ioo (T j-δ) (T j+δ),
        d.height-ε ≤ (PParabolic.balayage p d.radius d.bottom
          (PParabolic.Capacity.obstacle d) (x,t)).toReal ∧
        (PParabolic.balayage p d.radius d.bottom
          (PParabolic.Capacity.obstacle d) (x,t)).toReal ≤ d.height := by
  intro j hstj ε hε
  let C : Set (PParabolic.Space n) := Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j))
  have hsub : C ×ˢ Icc (s j) (T j) ⊆ d.compactSet := by
    intro z hz
    rw [hK]
    exact mem_iUnion.mpr ⟨j,hz⟩
  have hx : x0 j ∈ C := by
    intro i _
    exact ⟨le_rfl,by linarith [hr j]⟩
  have hzS : (x0 j,s j) ∈ C ×ˢ Icc (s j) (T j) := ⟨hx,⟨le_rfl,hstj.le⟩⟩
  have hzT : (x0 j,T j) ∈ C ×ˢ Icc (s j) (T j) := ⟨hx,⟨hstj.le,le_rfl⟩⟩
  have hbs : d.bottom < s j := (d.subset (hsub hzS)).2.1
  have htop : T j < d.top := (d.subset (hsub hzT)).2.2
  obtain ⟨e,hR,hb,htopE,ha,hset⟩ := PParabolic.Capacity.Internal.Necessity.compactPotential_contained_box_data d (x0 j) (r j) (s j) (T j) hsub
  obtain ⟨μ,hμ,huniq⟩ := (PParabolic.Capacity.Internal.Necessity.compactPotentialSource_weakRiesz hn p (Or.inr hp) e).2.2.2.2
  have huniq' : ∀ ν : Measure (PParabolic.Capacity.continuation e), IsLocallyFiniteMeasure ν →
      Measure.Regular ν →
      (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Capacity.continuation e)
          (fun z => (PParabolic.balayage p e.radius e.bottom (PParabolic.Capacity.obstacle e) z).toReal) G ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation e),
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
            (fun z => (PParabolic.balayage p e.radius e.bottom (PParabolic.Capacity.obstacle e) z).toReal) G φ.val)
            (volume.restrict (PParabolic.Capacity.continuation e)) ∧
          (∫ z in PParabolic.Capacity.continuation e, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
            (fun z => (PParabolic.balayage p e.radius e.bottom (PParabolic.Capacity.obstacle e) z).toReal) G φ.val z) =
            ∫ z : PParabolic.Capacity.continuation e, φ.val z.val ∂ν) → ν = μ := by
    intro ν hloc hreg hrep
    exact huniq ν ⟨hloc,hreg,hrep⟩
  have hbox := hBoxUniversal e (x0 j) (r j) (s j) (T j) (hr j)
    (by simpa only [hb] using hbs) hstj hset μ hμ
  have heSub : e.compactSet ⊆ d.compactSet := by rw [hset]; exact hsub
  exact PParabolic.Capacity.Internal.Necessity.compactPotential_actual_source_top_tube_from_box_contact hn p hp d e (x0 j) (r j) (s j) (T j)
    (hr j) C rfl (by simpa only [hb] using hbs) hstj (by simpa only [htopE] using htop)
    hset heSub hR hb ha μ hμ huniq' hbox ε hε

/-- The arbitrary-ball contact property implies contact for centered cubes. -/
private theorem oneCube_box_contact_from_parent {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val) : ∀ (e : PParabolic.CapacityDatum n) (x0 : PParabolic.Space n) (r s T : ℝ),
      0 < r → e.bottom < s → s < T →
      e.compactSet = Set.pi Set.univ (fun i : Fin n => Icc (x0 i) (x0 i+r)) ×ˢ Icc s T →
      ∀ μ : Measure (PParabolic.Capacity.continuation e),
      (IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
        (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Capacity.continuation e)
            (fun z => (PParabolic.balayage p e.radius e.bottom
              (PParabolic.Capacity.obstacle e) z).toReal) G ∧
          ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation e),
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
              (fun z => (PParabolic.balayage p e.radius e.bottom
                (PParabolic.Capacity.obstacle e) z).toReal) G φ.val)
              (volume.restrict (PParabolic.Capacity.continuation e)) ∧
            (∫ z in PParabolic.Capacity.continuation e,
              PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
                (fun z => (PParabolic.balayage p e.radius e.bottom
                  (PParabolic.Capacity.obstacle e) z).toReal) G φ.val z) =
              ∫ z : PParabolic.Capacity.continuation e, φ.val z.val ∂μ)) →
      (∀ x ∈ Set.pi Set.univ (fun i : Fin n => Icc (x0 i) (x0 i+r)),
        ∀ t ∈ Ioc s T, (PParabolic.balayage p e.radius e.bottom
          (PParabolic.Capacity.obstacle e) (x,t)).toReal = e.height) ∧
      (∀ ε : ℝ, 0 < ε → ∃ N : Set (PParabolic.Space n), IsOpen N ∧
        Set.pi Set.univ (fun i : Fin n => Icc (x0 i) (x0 i+r)) ⊆ N ∧
        ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ N, ∀ t ∈ Ioo (T-δ) (T+δ),
          e.height-ε ≤ (PParabolic.balayage p e.radius e.bottom
            (PParabolic.Capacity.obstacle e) (x,t)).toReal ∧
          (PParabolic.balayage p e.radius e.bottom
            (PParabolic.Capacity.obstacle e) (x,t)).toReal ≤ e.height) ∧
      μ (Subtype.val ⁻¹' (Set.pi Set.univ (fun i : Fin n => Icc (x0 i) (x0 i+r)) ×ˢ
        Set.singleton T)) = 0 := by
  intro e x0 r s T hr hbs hsT hset μ hμ
  let C : Set (PParabolic.Space n) := Set.pi Set.univ (fun i : Fin n => Icc (x0 i) (x0 i+r))
  have hx0 : x0 ∈ C := by
    intro i _
    exact ⟨le_rfl,by linarith⟩
  have hball : C ⊆ PParabolic.euclideanBall e.radius := by
    intro x hx
    have hz : (x,s) ∈ e.compactSet := by rw [hset]; exact ⟨hx,le_rfl,hsT.le⟩
    exact (e.subset hz).1
  have hinterior : (interior C).Nonempty := by
    let y : PParabolic.Space n := fun i => x0 i + r/2
    refine ⟨y,?_⟩
    rw [show C = Set.pi Set.univ (fun i : Fin n => Icc (x0 i) (x0 i+r)) from rfl,
      interior_pi_set (Set.toFinite _)]
    intro i _
    change y i ∈ interior (Icc (x0 i) (x0 i+r))
    rw [interior_Icc]
    dsimp [y]
    constructor <;> linarith
  have hcube : ∀ i j : Fin n, (x0 i+r)-x0 i = (x0 j+r)-x0 j := by
    intro i j
    ring
  have hball' : C ⊆ {x : PParabolic.Space n | PParabolic.spatialLength (x-(0 : PParabolic.Space n)) < e.radius} := by
    simpa only [sub_zero, PParabolic.euclideanBall] using hball
  have hparent := PParabolic.Capacity.Internal.LocalEnergy.Weak.box_contact_arbitrary_ball_parent hn p (Or.inr hp)
    e.radius e.bottom s T e.height e.radius_pos hbs hsT e.height_pos
    (0 : PParabolic.Space n) x0 (fun i => x0 i+r) hinterior hcube hball'
  dsimp only at hparent
  have hU : ((fun z : PParabolic.Space n × ℝ => ((-(0 : PParabolic.Space n),0) : PParabolic.Space n × ℝ)+z) ⁻¹'
      PParabolic.Analysis.Comparison.continuationCylinder e.radius e.bottom) = PParabolic.Capacity.continuation e := by
    ext z
    simp [PParabolic.Capacity.continuation, Prod.mk_zero_zero]
  rw [hU, ← hset] at hparent
  simp only [sub_zero] at hparent
  obtain ⟨_hUeq,hcontact,htubes,μparent,hμparent,_huniqParent⟩ := hparent
  change ∀ z ∈ C ×ˢ Ioc s T,
    PParabolic.balayage p e.radius e.bottom (PParabolic.Capacity.obstacle e) z = (e.height : EReal) at hcontact
  change ∀ ε : ℝ, 0 < ε → ∃ (V : Set (PParabolic.Space n)) (δ : ℝ), IsOpen V ∧ C ⊆ V ∧
    0 < δ ∧ ∀ x ∈ V, ∀ t ∈ Ioo (T-δ) (T+δ),
      ((e.height-ε : ℝ) : EReal) ≤ PParabolic.balayage p e.radius e.bottom (PParabolic.Capacity.obstacle e) (x,t) ∧
      PParabolic.balayage p e.radius e.bottom (PParabolic.Capacity.obstacle e) (x,t) ≤ (e.height : EReal) at htubes
  change IsLocallyFiniteMeasure μparent ∧ Measure.Regular μparent ∧
    (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Capacity.continuation e)
        (fun z => (PParabolic.balayage p e.radius e.bottom (PParabolic.Capacity.obstacle e) z).toReal) G ∧
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation e),
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
          (fun z => (PParabolic.balayage p e.radius e.bottom (PParabolic.Capacity.obstacle e) z).toReal) G φ.val)
          (volume.restrict (PParabolic.Capacity.continuation e)) ∧
        (∫ z in PParabolic.Capacity.continuation e, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
          (fun z => (PParabolic.balayage p e.radius e.bottom (PParabolic.Capacity.obstacle e) z).toReal) G φ.val z) =
          ∫ z : PParabolic.Capacity.continuation e, φ.val z.val ∂μparent) ∧
    μparent (Subtype.val ⁻¹' (C ×ˢ ({T} : Set ℝ))) = 0 at hμparent
  obtain ⟨μsource,hsource,huniqSource⟩ := (PParabolic.Capacity.Internal.Necessity.compactPotentialSource_weakRiesz hn p (Or.inr hp) e).2.2.2.2
  have hμeq : μ = μparent := by
    have hleft : μ = μsource := huniqSource μ hμ
    have hright : μparent = μsource := huniqSource μparent ⟨hμparent.1,hμparent.2.1,hμparent.2.2.1⟩
    exact hleft.trans hright.symm
  refine ⟨?_,?_,?_⟩
  · intro x hx t ht
    have heq := hcontact (x,t) ⟨hx,ht⟩
    rw [heq]
    simp
  · intro ε hε
    obtain ⟨V,δ,hV,hCV,hδ,hbounds⟩ := htubes ε hε
    refine ⟨V,hV,hCV,δ,hδ,?_⟩
    intro x hx t ht
    obtain ⟨hl,hu⟩ := hbounds x hx t ht
    have htop := ne_of_lt (lt_of_le_of_lt hu (EReal.coe_lt_top e.height))
    have hbot := (ne_of_lt (lt_of_lt_of_le (EReal.bot_lt_coe (e.height-ε)) hl)).symm
    have heq := EReal.coe_toReal htop hbot
    rw [← heq,EReal.coe_le_coe_iff] at hl hu
    exact ⟨hl,hu⟩
  · rw [hμeq]
    exact hμparent.2.2.2

/-- Contact on every nonempty time interior, without an interval-length hypothesis. -/
private theorem compactPotential_finite_box_contact_all_intervals
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (N : ℕ) (x0 : Fin N → PParabolic.Space n) (r s T : Fin N → ℝ)
    (hr : ∀ j, 0 < r j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j)))
    (hBoxUniversal : ∀ (e : PParabolic.CapacityDatum n) (x0 : PParabolic.Space n) (r s T : ℝ),
      0 < r → e.bottom < s → s < T →
      e.compactSet = Set.pi Set.univ (fun i : Fin n => Icc (x0 i) (x0 i+r)) ×ˢ Icc s T →
      ∀ μ : Measure (PParabolic.Capacity.continuation e),
      (IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
        (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Capacity.continuation e)
            (fun z => (PParabolic.balayage p e.radius e.bottom
              (PParabolic.Capacity.obstacle e) z).toReal) G ∧
          ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation e),
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
              (fun z => (PParabolic.balayage p e.radius e.bottom
                (PParabolic.Capacity.obstacle e) z).toReal) G φ.val)
              (volume.restrict (PParabolic.Capacity.continuation e)) ∧
            (∫ z in PParabolic.Capacity.continuation e,
              PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
                (fun z => (PParabolic.balayage p e.radius e.bottom
                  (PParabolic.Capacity.obstacle e) z).toReal) G φ.val z) =
              ∫ z : PParabolic.Capacity.continuation e, φ.val z.val ∂μ)) →
      (∀ x ∈ Set.pi Set.univ (fun i : Fin n => Icc (x0 i) (x0 i+r)),
        ∀ t ∈ Ioc s T, (PParabolic.balayage p e.radius e.bottom
          (PParabolic.Capacity.obstacle e) (x,t)).toReal = e.height) ∧
      (∀ ε : ℝ, 0 < ε → ∃ N : Set (PParabolic.Space n), IsOpen N ∧
        Set.pi Set.univ (fun i : Fin n => Icc (x0 i) (x0 i+r)) ⊆ N ∧
        ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ N, ∀ t ∈ Ioo (T-δ) (T+δ),
          e.height-ε ≤ (PParabolic.balayage p e.radius e.bottom
            (PParabolic.Capacity.obstacle e) (x,t)).toReal ∧
          (PParabolic.balayage p e.radius e.bottom
            (PParabolic.Capacity.obstacle e) (x,t)).toReal ≤ e.height) ∧
      μ (Subtype.val ⁻¹' (Set.pi Set.univ (fun i : Fin n => Icc (x0 i) (x0 i+r)) ×ˢ
        Set.singleton T)) = 0) :
    ∀ j, ∀ x ∈ Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)),
      ∀ t ∈ Ioc (s j) (T j),
        (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) (x,t)).toReal = d.height ∧
        ContinuousAt (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal) (x,t) := by
  intro j x hx t ht
  have hst : s j < T j := lt_of_lt_of_le ht.1 ht.2
  let C : Set (PParabolic.Space n) := Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j))
  have hsub : C ×ˢ Icc (s j) (T j) ⊆ d.compactSet := by
    intro z hz
    rw [hK]
    exact mem_iUnion.mpr ⟨j,hz⟩
  have hzS : (x,s j) ∈ C ×ˢ Icc (s j) (T j) := ⟨hx,le_rfl,hst.le⟩
  have hzT : (x,T j) ∈ C ×ˢ Icc (s j) (T j) := ⟨hx,hst.le,le_rfl⟩
  have hbs : d.bottom < s j := (d.subset (hsub hzS)).2.1
  have htop : T j < d.top := (d.subset (hsub hzT)).2.2
  apply PParabolic.Capacity.Internal.Necessity.compactPotential_contained_box_contact_use hn p hp d (x0 j) (r j) (s j) (T j)
    (hr j) hbs hst htop hsub ?_ x hx t ht
  intro e _hR hb _htop _ha hset μ hμ
  exact hBoxUniversal e (x0 j) (r j) (s j) (T j) (hr j)
    (by simpa only [hb] using hbs) hst hset μ hμ

/-- Forward-regularized signed tests for the actual finite-box potentials. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.compactPotential_height_forward_regularized_riesz_pairings
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (lambda τ a c : ℝ)
    (hlambda : 0 < lambda ∧ lambda ≤ 1) (hτ : 0 < τ)
    (hba : d.bottom < a) (hac : a < c)
    (N : ℕ) (x0 : Fin N → PParabolic.Space n) (r s T : Fin N → ℝ)
    (hr : ∀ j, 0 < r j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j)))
    (hKQ : d.compactSet ⊆ PParabolic.euclideanBall d.radius ×ˢ Ioo a c)
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hcθ : HasCompactSupport θ)
    (hsθ : tsupport θ ⊆ Ioo a c)
 :
    let dOne : PParabolic.CapacityDatum n :=
      { radius := d.radius, bottom := d.bottom, top := d.top, height := 1,
        compactSet := d.compactSet, radius_pos := d.radius_pos,
        bottom_lt_top := d.bottom_lt_top, height_pos := by norm_num,
        isCompact := d.isCompact, subset := d.subset }
    let dLambda : PParabolic.CapacityDatum n :=
      { radius := d.radius, bottom := d.bottom, top := d.top, height := lambda,
        compactSet := d.compactSet, radius_pos := d.radius_pos,
        bottom_lt_top := d.bottom_lt_top, height_pos := hlambda.1,
        isCompact := d.isCompact, subset := d.subset }
    let POne : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal
    let PLambda : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
    let q : PParabolic.Space n × ℝ → ℝ := fun z => lambda * POne z - PLambda z
    let avg : PParabolic.Space n × ℝ → ℝ := fun z =>
      τ⁻¹ * ∫ u in Ioi z.2, q (z.1,u) * Real.exp ((z.2-u)/τ)
    let avgOne : PParabolic.Space n × ℝ → ℝ := fun z =>
      τ⁻¹ * ∫ u in Ioi z.2, (-lambda * q (z.1,u)) * Real.exp ((z.2-u)/τ)
    let v : PParabolic.Space n × ℝ → ℝ := fun z => θ z.2 * avg z
    let D : PParabolic.Space n × ℝ → ℝ := fun z =>
      deriv θ z.2 * avg z + θ z.2 * ((avg z-q z)/τ)
    let U := PParabolic.Capacity.continuation d
    let Q : Set (PParabolic.Space n × ℝ) := PParabolic.euclideanBall d.radius ×ˢ Ioo a c
    let K : Set U := Subtype.val ⁻¹' d.compactSet
    ∃ (HOne HLambda : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
      (ψ : ℕ → PParabolic.Analysis.smoothTestSubmodule U)
      (μOne μLambda : Measure U) (JOne JLambda : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      let G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => θ z.2 •
        (lambda • (∫ u in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-u)/τ)) • HOne (z.1,u)) -
          ∫ u in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-u)/τ)) • HLambda (z.1,u))
      PParabolic.IsWeakSupersolutionWith p U POne HOne ∧
      PParabolic.IsWeakSupersolutionWith p U PLambda HLambda ∧
      (∀ j, ∀ x ∈ Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)),
        ∀ t ∈ Ioc (s j) (T j), POne (x,t) = 1 ∧ PLambda (x,t) = lambda ∧
          ContinuousAt POne (x,t) ∧ ContinuousAt PLambda (x,t)) ∧
      (∀ j : Fin N, s j < T j → ∀ ε : ℝ, 0 < ε → ∃ V : Set (PParabolic.Space n), IsOpen V ∧
        Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ⊆ V ∧
        ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ V, ∀ t ∈ Ioo (T j-δ) (T j+δ),
          1-ε ≤ POne (x,t) ∧ POne (x,t) ≤ 1) ∧
      (∀ j : Fin N, s j < T j → ∀ ε : ℝ, 0 < ε → ∃ V : Set (PParabolic.Space n), IsOpen V ∧
        Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ⊆ V ∧
        ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ V, ∀ t ∈ Ioo (T j-δ) (T j+δ),
          lambda-ε ≤ PLambda (x,t) ∧ PLambda (x,t) ≤ lambda) ∧
      (∀ t, d.bottom < t → (∀ j, t ≠ s j) →
        ContinuousOn (fun x => POne (x,t)) (PParabolic.euclideanBall d.radius) ∧
        ContinuousOn (fun x => PLambda (x,t)) (PParabolic.euclideanBall d.radius) ∧
        ContinuousOn (fun x => q (x,t)) (PParabolic.euclideanBall d.radius)) ∧
      ContinuousOn avg U ∧ ContinuousOn v U ∧
      (∀ x t, avgOne (x,t) = -lambda * avg (x,t)) ∧
      (∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall d.radius),
        ∀ᵐ t ∂volume.restrict (Ioi d.bottom),
          HasDerivAt (fun t => avg (x,t)) ((avg (x,t)-q (x,t))/τ) t ∧
          HasDerivAt (fun t => avgOne (x,t))
            ((avgOne (x,t)-(-lambda * q (x,t)))/τ) t) ∧
      (∀ j, tsupport (ψ j).val ⊆ Q ∧ tsupport ((-lambda) • ψ j).val ⊆ Q) ∧
      TendstoUniformlyOn (fun j (z : U) => (ψ j).val z.val) (fun z => v z.val) atTop K ∧
      TendstoUniformlyOn (fun j (z : U) => ((-lambda) • ψ j).val z.val)
        (fun z => -lambda * v z.val) atTop K ∧
      Tendsto (fun j => eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (ψ j).val - D) 2 (volume.restrict Q)) atTop (𝓝 0) ∧
      Tendsto (fun j => eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ j).val - G) p.q (volume.restrict Q)) atTop (𝓝 0) ∧
      Tendsto (fun j => eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ((-lambda) • ψ j).val - (-lambda) • D)
        2 (volume.restrict Q)) atTop (𝓝 0) ∧
      Tendsto (fun j => eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ((-lambda) • ψ j).val - (-lambda) • G)
        p.q (volume.restrict Q)) atTop (𝓝 0) ∧
      IsLocallyFiniteMeasure μOne ∧ Measure.Regular μOne ∧
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U POne JOne ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p POne JOne φ.val) (volume.restrict U) ∧
        (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p POne JOne φ.val z) = ∫ z : U, φ.val z.val ∂μOne) ∧
      μOne.support ⊆ K ∧
      IsLocallyFiniteMeasure μLambda ∧ Measure.Regular μLambda ∧
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U PLambda JLambda ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p PLambda JLambda φ.val) (volume.restrict U) ∧
        (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p PLambda JLambda φ.val z) = ∫ z : U, φ.val z.val ∂μLambda) ∧
      μLambda.support ⊆ K ∧
      ((∫ z in Q, -POne z * ((-lambda) • D) z +
          inner ℝ (PParabolic.Equation.pFlux p (JOne z)) (((-lambda) • G) z)) =
        ∫ z : U, -lambda * v z.val ∂μOne) ∧
      ((∫ z in Q, -PLambda z * D z + inner ℝ (PParabolic.Equation.pFlux p (JLambda z)) (G z)) =
        ∫ z : U, v z.val ∂μLambda) ∧
      ((∫ z in Q, -POne z * ((-lambda) • D) z +
          inner ℝ (PParabolic.Equation.pFlux p (JOne z)) (((-lambda) • G) z)) +
        (∫ z in Q, -PLambda z * D z + inner ℝ (PParabolic.Equation.pFlux p (JLambda z)) (G z)) =
        (∫ z : U, -lambda * v z.val ∂μOne) + ∫ z : U, v z.val ∂μLambda) := by
  have hBoxUniversal := Wiener.Necessity.oneCube_box_contact_from_parent hn p hp
  dsimp only
  let dOne : PParabolic.CapacityDatum n :=
    { radius := d.radius, bottom := d.bottom, top := d.top, height := 1,
      compactSet := d.compactSet, radius_pos := d.radius_pos,
      bottom_lt_top := d.bottom_lt_top, height_pos := by norm_num,
      isCompact := d.isCompact, subset := d.subset }
  let dLambda : PParabolic.CapacityDatum n :=
    { radius := d.radius, bottom := d.bottom, top := d.top, height := lambda,
      compactSet := d.compactSet, radius_pos := d.radius_pos,
      bottom_lt_top := d.bottom_lt_top, height_pos := hlambda.1,
      isCompact := d.isCompact, subset := d.subset }
  let POne : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal
  let PLambda : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
  let q : PParabolic.Space n × ℝ → ℝ := fun z => lambda * POne z - PLambda z
  let avg : PParabolic.Space n × ℝ → ℝ := fun z => τ⁻¹ * ∫ u in Ioi z.2, q (z.1,u) * Real.exp ((z.2-u)/τ)
  let v : PParabolic.Space n × ℝ → ℝ := fun z => θ z.2 * avg z
  let D : PParabolic.Space n × ℝ → ℝ := fun z => deriv θ z.2 * avg z + θ z.2 * ((avg z-q z)/τ)
  let U := PParabolic.Capacity.continuation d
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.euclideanBall d.radius ×ˢ Ioo a c
  let K : Set U := Subtype.val ⁻¹' d.compactSet
  obtain ⟨H1,H2,hR1,hR2,hv,hD,hG,ψ,hs,hu,hTs,hHs,ht,hg⟩ :=
    PParabolic.Capacity.Internal.Necessity.compactPotential_height_forward_smooth_approximation_all_intervals hn p hp d lambda τ a c
      hlambda hτ hba hac N x0 r s T hr hK hKQ θ hθ hcθ hsθ
  let G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => θ z.2 •
    (lambda • (∫ u in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-u)/τ)) • H1 (z.1,u)) -
      ∫ u in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-u)/τ)) • H2 (z.1,u))
  have hscaled := PParabolic.Capacity.Internal.Necessity.smoothTest_strong_approximation_const_smul U Q K (volume.restrict Q)
    p ψ (fun z : U => v z.val) D G (-lambda) hs hu hD hG hTs hHs ht hg
  have htube1 := Wiener.Necessity.compactPotential_finite_box_source_top_tubes hn p hp dOne N x0 r s T hr
    (by simpa only [dOne] using hK) hBoxUniversal
  have htube2 := Wiener.Necessity.compactPotential_finite_box_source_top_tubes hn p hp dLambda N x0 r s T hr
    (by simpa only [dLambda] using hK) hBoxUniversal
  have hspatial1 := Wiener.Necessity.compactPotential_finite_cubes_spatial_continuity_all_intervals hn p hp
    dOne N x0 r s T hr (by simpa only [dOne] using hK)
  have hspatial2 := Wiener.Necessity.compactPotential_finite_cubes_spatial_continuity_all_intervals hn p hp
    dLambda N x0 r s T hr (by simpa only [dLambda] using hK)
  have hcontact1 := Wiener.Necessity.compactPotential_finite_box_contact_all_intervals hn p hp dOne
    N x0 r s T hr (by simpa only [dOne] using hK) hBoxUniversal
  have hcontact2 := Wiener.Necessity.compactPotential_finite_box_contact_all_intervals hn p hp dLambda
    N x0 r s T hr (by simpa only [dLambda] using hK) hBoxUniversal
  have hspatial :
      (∀ j, ∀ x ∈ Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)),
        ∀ t ∈ Ioc (s j) (T j), POne (x,t) = 1 ∧ PLambda (x,t) = lambda ∧
          ContinuousAt POne (x,t) ∧ ContinuousAt PLambda (x,t)) ∧
      (∀ t, d.bottom < t → (∀ j, t ≠ s j) →
        ContinuousOn (fun x => POne (x,t)) (PParabolic.euclideanBall d.radius) ∧
        ContinuousOn (fun x => PLambda (x,t)) (PParabolic.euclideanBall d.radius) ∧
        ContinuousOn (fun x => q (x,t)) (PParabolic.euclideanBall d.radius)) := by
    constructor
    · intro j x hx t ht
      exact ⟨(hcontact1 j x hx t ht).1,(hcontact2 j x hx t ht).1,
        (hcontact1 j x hx t ht).2,(hcontact2 j x hx t ht).2⟩
    · intro t ht hne
      have h1 := hspatial1 t ht hne
      have h2 := hspatial2 t ht hne
      exact ⟨h1,h2,(h1.const_mul lambda).sub h2⟩
  have hcont := PParabolic.Capacity.Internal.Necessity.compactPotential_height_forward_average_continuous_all_intervals hn p hp d lambda τ
    hlambda hτ N x0 r s T hr hK θ hθ.continuous
  have htime := PParabolic.Capacity.Internal.Necessity.compactPotential_height_difference_forward_exponential_derivatives
    hn p hp d lambda hlambda hτ
  have hvscaled : ContinuousOn (fun z : U => -lambda * v z.val) K := hv.const_mul (-lambda)
  obtain ⟨μ1,J1,hloc1,hreg1,hgrad1,hrep1,hsupp1,hpair1⟩ :=
    Wiener.Necessity.compactPotential_riesz_pairing_with_source_representation
      hn p hp dOne a c hba hac (fun z : U => -lambda * v z.val) hvscaled
      ((-lambda) • D) ((-lambda) • G) (fun j => (-lambda) • ψ j)
      hscaled.1 hscaled.2.1 hscaled.2.2.1 hscaled.2.2.2.1
      hscaled.2.2.2.2.1 hscaled.2.2.2.2.2.1 hscaled.2.2.2.2.2.2.1 hscaled.2.2.2.2.2.2.2
  obtain ⟨μ2,J2,hloc2,hreg2,hgrad2,hrep2,hsupp2,hpair2⟩ :=
    Wiener.Necessity.compactPotential_riesz_pairing_with_source_representation
      hn p hp dLambda a c hba hac (fun z : U => v z.val) hv D G ψ hs hu hD hG hTs hHs ht hg
  refine ⟨H1,H2,ψ,μ1,μ2,J1,J2,hR1,hR2,hspatial.1,htube1,htube2,hspatial.2,hcont.1,hcont.2.1,?_,htime,?_,
    hu,hscaled.2.1,ht,hg,hscaled.2.2.2.2.2.2.1,hscaled.2.2.2.2.2.2.2,
    hloc1,hreg1,hgrad1,hrep1,hsupp1,hloc2,hreg2,hgrad2,hrep2,hsupp2,hpair1,hpair2,?_⟩
  · intro x t
    exact PParabolic.Capacity.Internal.Necessity.forward_exponential_const_mul (fun s => q (x,s)) (-lambda) τ t
  · intro j
    exact ⟨hs j,hscaled.1 j⟩
  · exact congrArg₂ (· + ·) hpair1 hpair2
end Wiener.Necessity
end
