/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
import PParabolic.Perron.Perron
public import PParabolic.Perron.Perron.EnvelopeOrderAndFiniteness
import PParabolic.Perron.Perron.LowerPoissonModification
import PParabolic.Perron.Perron.PoissonLimitsForUpperEnvelope
public import PParabolic.Perron.Perron.DenseUpperEnvelopeMinima
import PParabolic.Perron.Perron.UpperMinima
import PParabolic.Obstacle.Capacity.SuperToWeak
import PParabolic.Dirichlet.LipschitzCylinder.ContinuousDirichlet.SmoothSingle
import PParabolic.Obstacle.Penalty.ContinuousObstacleSource
namespace Wiener
end Wiener
namespace Wiener.PotentialTheory
end Wiener.PotentialTheory

public section
noncomputable section
open Set MeasureTheory Filter Wiener Wiener.Comparison Wiener.LocalEnergy.Weak
open scoped Topology ENNReal ContDiff

namespace Wiener.PotentialTheory

private theorem d9a_boundary_subset_closure_box {n : ℕ}
    (lo hi : PParabolic.Space n) (s t : ℝ) (hst : s < t) :
    PParabolic.Analysis.Comparison.comparisonBoundary lo hi s t ⊆ closure (PParabolic.Analysis.Comparison.comparisonBox lo hi s t) := by
  rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure lo hi hst]
  intro z hz
  rcases hz with hzbot | hzside
  · have hztime : z.2 = s := Set.mem_singleton_iff.mp hzbot.2
    exact ⟨hzbot.1, by rw [hztime]; exact ⟨le_rfl, hst.le⟩⟩
  · exact ⟨frontier_subset_closure hzside.1, hzside.2⟩

private theorem d9a_bounded_super_to_real {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → EReal}
    (hv : PParabolic.IsSuperparabolic p U v)
    (he : ∀ z ∈ U, v z = ((v z).toReal : EReal)) :
    PParabolic.IsSuperparabolic p U (fun z => ((v z).toReal : EReal)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    apply LowerSemicontinuousWithinAt.congr_of_eventuallyEq (hv.1 z hz) hz
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact he y hy
  · intro z hz
    exact EReal.coe_ne_bot _
  · apply hv.2.2.1.trans
    apply closure_mono
    rintro z ⟨hz, htop⟩
    refine ⟨hz, ?_⟩
    intro heq
    apply htop
    rw [he z hz]
    exact heq
  · intro lo hi s t hlohi hst hclosure h hcont hpar hbd z hz
    have hbdV : ∀ y ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi s t, (h y : EReal) ≤ v y := by
      intro y hy
      have hyU := hclosure (d9a_boundary_subset_closure_box lo hi s t hst hy)
      exact (hbd y hy).trans_eq (he y hyU).symm
    exact (hv.2.2.2 lo hi s t hlohi hst hclosure h hcont hpar hbdV z hz).trans_eq
      (he z (hclosure (subset_closure hz)))

private theorem d9a_weak_solution_congr {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (f g : PParabolic.Space n × ℝ → ℝ) (hf : PParabolic.IsWeakSolution p U f)
    (hfg : ∀ z ∈ U, f z = g z) : PParabolic.IsWeakSolution p U g := by
  rcases hf with ⟨hloc, G, hG, heq⟩
  have hAE : f =ᵐ[volume.restrict U] g := by
    filter_upwards [ae_restrict_mem hU.measurableSet] with z hz
    exact hfg z hz
  have hfull (D : Set (PParabolic.Space n)) (hD : IsOpen D) (a b : ℝ) (hab : a < b)
      (hc : IsCompact (closure (PParabolic.spaceTimeCylinder D a b)))
      (hs : closure (PParabolic.spaceTimeCylinder D a b) ⊆ U) : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b g G := by
    apply (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := (hG.2 D hD a b hab hc hs)) _ EventuallyEq.rfl)
    have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b =
        (volume : Measure (PParabolic.Space n × ℝ)).restrict (PParabolic.spaceTimeCylinder D a b) := by
      change (volume.restrict D).prod (volume.restrict (Ioo a b)) =
        (volume : Measure (PParabolic.Space n × ℝ)).restrict (D ×ˢ Ioo a b)
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    rw [hμ]
    filter_upwards [ae_restrict_mem (hD.measurableSet.prod measurableSet_Ioo)] with z hz
    exact hfg z (hs (subset_closure hz))
  refine ⟨⟨hloc.1.congr hAE, ?_⟩, G, ⟨hG.1, hfull⟩, ?_⟩
  · intro D hD a b hab hc hs
    obtain ⟨z, hz, hshare⟩ := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.exists_profile (h := (hfull D hD a b hab hc hs)) hD
      (PParabolic.Equation.Internal.Comparison.spatial_bounded_of_compact_cylinder hab hc))
    exact ⟨z, hz, hshare.mono (fun _ h => h.1)⟩
  · intro φ
    have hEq : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p f G φ.val =ᵐ[volume.restrict U]
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p g G φ.val := by
      filter_upwards [hAE] with z hz
      simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, hz]
    rw [← integral_congr_ae hEq]
    exact heq φ

private theorem d9a_weak_solution_of_local_cover {n : ℕ} (p : PParabolic.Exponent)
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U) (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p U u)
    {ι : Type*} (C : ι → Set (PParabolic.Space n × ℝ))
    (hC : ∀ i, IsOpen (C i)) (hCU : ∀ i, C i ⊆ U)
    (hcover : U ⊆ ⋃ i, C i) (G : ι → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hlocal : ∀ i, PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (C i) u (G i) ∧
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule (C i),
        (∫ y in C i, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u (G i) φ y) = 0) :
    PParabolic.IsWeakSolution p U u := by
  classical
  obtain ⟨J, hJm, hJE, _, _⟩ :=
    PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p hU u hu
  have hJ : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u J :=
    ⟨hJm, fun D hD a b hab hc hs => (hJE D hD a b hab hc hs).1⟩
  refine ⟨hu, J, hJ, ?_⟩
  intro φ
  have hcvr : tsupport φ.val ⊆ ⋃ i, C i := φ.property.2.2.trans hcover
  obtain ⟨s, hs⟩ := φ.property.2.1.elim_finite_subcover C hC hcvr
  let I := {i : ι // i ∈ s}
  let _ : Fintype I := inferInstanceAs (Fintype {i : ι // i ∈ s})
  obtain ⟨R, _, hR⟩ := φ.property.2.1.isBounded.exists_pos_norm_lt
  let W : I → Set (PParabolic.Space n × ℝ) := fun i => C i.val ∩ Metric.ball 0 R
  have hWcover : tsupport φ.val ⊆ ⋃ i : I, W i := by
    intro y hy
    obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp (hs hy)
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hyi, by
      rw [Metric.mem_ball, dist_zero_right]
      exact hR y hy⟩
  obtain ⟨χ, hχ, hcχ, hsχ, _hχ0, hχ1⟩ :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.exists_joint_finite_smooth_partition φ.property.2.1 W
      (fun i => (hC i.val).inter Metric.isOpen_ball)
      (fun _ => Metric.isBounded_ball.subset inter_subset_right) hWcover
  let ψ : I → PParabolic.Space n × ℝ → ℝ := fun i y => χ i y * φ.val y
  have hψ (i : I) : ContDiff ℝ (⊤ : ℕ∞) (ψ i) := (hχ i).mul φ.property.1
  have hcψ (i : I) : HasCompactSupport (ψ i) := (hcχ i).mul_right
  have hsψ (i : I) : tsupport (ψ i) ⊆ C i.val :=
    tsupport_mul_subset_left.trans ((hsχ i).trans inter_subset_left)
  have hsum : (∑ i, ψ i) = φ.val := by
    funext y
    simp only [Finset.sum_apply, ψ]
    rw [← Finset.sum_mul]
    by_cases hy : y ∈ tsupport φ.val
    · rw [hχ1 y hy, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]
  have hJlocal (i : I) : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (C i.val) u J := by
    refine ⟨hJ.1.mono_measure (Measure.restrict_mono (hCU i.val) le_rfl), ?_⟩
    intro D hD a b hab hc hsD
    exact hJ.2 D hD a b hab hc (hsD.trans (hCU i.val))
  have hEq (i : I) : J =ᵐ[volume.restrict (C i.val)] G i.val := by
    obtain ⟨K, _, _, _, huniq⟩ := PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient
      p (hC i.val) u (hlocal i.val).1.localBochnerSobolev
    exact (huniq J (hJlocal i).1 (hJlocal i).2).1.symm.trans
      (huniq (G i.val) (hlocal i.val).1.coherent.1 (hlocal i.val).1.coherent.2).1
  have hpart (i : I) : Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u J (ψ i)) volume ∧
      (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u J (ψ i) y ∂volume) = 0 := by
    let Ψ : PParabolic.Analysis.smoothTestSubmodule (C i.val) := ⟨ψ i, hψ i, hcψ i, hsψ i⟩
    have heq : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u J (ψ i) =ᵐ[volume.restrict (C i.val)]
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u (G i.val) (ψ i) := by
      filter_upwards [hEq i] with y hy
      simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, hy]
    have hi := (hlocal i.val).1.integrable_weakIntegrand (hC i.val) Ψ
    have hiJ : Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u J (ψ i)) (volume.restrict (C i.val)) :=
      hi.congr heq.symm
    have hsupp : Function.support (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u J (ψ i)) ⊆ C i.val := by
      intro y hy
      by_contra hn
      exact hy (PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u J (ψ i)
        (fun hh => hn (hsψ i hh)))
    refine ⟨(integrableOn_iff_integrable_of_support_subset hsupp).mp hiJ, ?_⟩
    have hsign := (hlocal i.val).2 Ψ
    have hlocalEq : (∫ y in C i.val, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u J (ψ i) y) =
        ∫ y in C i.val, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u (G i.val) (ψ i) y := integral_congr_ae heq
    have hglobalEq : (∫ y in C i.val, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u J (ψ i) y) =
        ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u J (ψ i) y := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      exact PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u J (ψ i)
        (fun hh => hy (hsψ i hh))
    rw [← hglobalEq, hlocalEq]
    exact hsign
  have hglobal : (∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u J φ.val y) =
      ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u J φ.val y := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u J φ.val
      (fun hh => hy (φ.property.2.2 hh))
  rw [hglobal, ← hsum, PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_sum_test p u J ψ (fun i => (hψ i).of_le (by simp)),
    integral_finsetSum _ (fun i _ => (hpart i).1)]
  exact Finset.sum_eq_zero (fun i _ => (hpart i).2)

private theorem d9a_exists_box {n : ℕ} (z : PParabolic.Space n × ℝ)
    {O : Set (PParabolic.Space n × ℝ)} (hO : IsOpen O) (hz : z ∈ O) :
    ∃ lo hi : PParabolic.Space n, ∃ s t : ℝ,
      (∀ i, lo i < hi i) ∧ s < t ∧
      z ∈ PParabolic.Analysis.Comparison.comparisonBox lo hi s t ∧
      closure (PParabolic.Analysis.Comparison.comparisonBox lo hi s t) ⊆ O := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds hz)
  let d : ℝ := r / 4
  let lo : PParabolic.Space n := fun i => z.1 i - d
  let hi : PParabolic.Space n := fun i => z.1 i + d
  let s : ℝ := z.2 - d
  let t : ℝ := z.2 + d
  have hd : 0 < d := by dsimp [d]; linarith [hr]
  have hst : s < t := by dsimp [s, t]; linarith [hd]
  have hlohi : ∀ i, lo i < hi i := by
    intro i
    dsimp [lo, hi]
    linarith [hr]
  have hzbox : z ∈ PParabolic.Analysis.Comparison.comparisonBox lo hi s t := by
    change (∀ i, lo i < z.1 i ∧ z.1 i < hi i) ∧ s < z.2 ∧ z.2 < t
    refine ⟨?_, ?_, ?_⟩
    · intro i
      dsimp [lo, hi]
      constructor <;> dsimp [d] <;> linarith [hr]
    · dsimp [s, d]; linarith [hr]
    · dsimp [t, d]; linarith [hr]
  refine ⟨lo, hi, s, t, hlohi, hst, hzbox, ?_⟩
  intro y hy
  apply hball
  rw [Metric.mem_ball]
  rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure lo hi hst] at hy
  rcases hy with ⟨hyx, hyt⟩
  have hcoord (i : Fin n) : lo i ≤ y.1 i ∧ y.1 i ≤ hi i := by
    have hsub : PParabolic.Analysis.Comparison.spatialBox lo hi ⊆ (fun x : PParabolic.Space n => x i) ⁻¹' Icc (lo i) (hi i) := by
      intro x hx
      exact ⟨(hx i).1.le, (hx i).2.le⟩
    exact closure_minimal hsub
      (isClosed_Icc.preimage (continuous_apply i)) hyx
  have hspace : dist y.1 z.1 ≤ d := by
    rw [dist_pi_le_iff hd.le]
    intro i
    rw [Real.dist_eq, abs_le]
    constructor <;> dsimp [lo, hi, d] at * <;> linarith [hcoord i]
  have htime : dist y.2 z.2 ≤ d := by
    rw [Real.dist_eq]
    have hyt' : s ≤ y.2 ∧ y.2 ≤ t := hyt
    rw [abs_le]
    constructor <;> dsimp [s, t, d] at * <;> linarith
  rw [Prod.dist_eq]
  apply lt_of_le_of_lt (max_le hspace htime)
  dsimp [d]
  linarith [hr]

private theorem d9a_glue {n : ℕ} (p : PParabolic.Exponent)
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U) (v : PParabolic.Space n × ℝ → ℝ)
    (hlocBound : ∀ z ∈ U, ∃ V : Set (PParabolic.Space n × ℝ), V ∈ 𝓝 z ∧
      ∃ C : ℝ, ∀ y ∈ V ∩ U, |v y| ≤ C)
    {ι : Type*} (Cbox : ι → Set (PParabolic.Space n × ℝ))
    (hCopen : ∀ i, IsOpen (Cbox i)) (hCsubset : ∀ i, Cbox i ⊆ U)
    (hcover : U ⊆ ⋃ i, Cbox i)
    (hLocal : ∀ i, ∃ h : PParabolic.Space n × ℝ → ℝ,
      PParabolic.IsPParabolic p (Cbox i) h ∧ ∀ z ∈ Cbox i, h z = v z) :
    PParabolic.IsPParabolic p U v := by
  classical
  choose L hL hLeq using hLocal
  have hG : ∀ i, ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (Cbox i) v G ∧
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule (Cbox i),
        (∫ y in Cbox i, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ y) = 0 := by
    intro i
    have hWeakV : PParabolic.IsWeakSolution p (Cbox i) v :=
      d9a_weak_solution_congr p (Cbox i) (hCopen i) (L i) v
        (hL i).2 (hLeq i)
    rcases hWeakV with ⟨hSob, G, hGrad, hEq⟩
    refine ⟨G, ⟨hSob.1, hGrad.1, ?_⟩, hEq⟩
    intro D hD hDc a b hab hsub
    have hclosure : closure (PParabolic.spaceTimeCylinder D a b) = closure D ×ˢ Icc a b := by
      rw [PParabolic.spaceTimeCylinder, closure_prod_eq, closure_Ioo hab.ne]
    have hs : closure (PParabolic.spaceTimeCylinder D a b) ⊆ Cbox i := by
      rw [hclosure]
      exact hsub
    have hcyl : IsCompact (closure (PParabolic.spaceTimeCylinder D a b)) := by
      rw [hclosure]
      exact hDc.prod isCompact_Icc
    exact hGrad.2 D hD a b hab hcyl hs
  obtain ⟨_G, _hRaw, _hGae, hSob⟩ :=
    PParabolic.Obstacle.Internal.LocalEnergy.Weak.locally_bounded_energy_and_profiles_of_cover_source p hU v hlocBound
      Cbox hCopen hCsubset hcover (fun i => Classical.choose (hG i))
      (fun i => (Classical.choose_spec (hG i)).1)
  have hWeak : PParabolic.IsWeakSolution p U v :=
    d9a_weak_solution_of_local_cover p hU v hSob Cbox hCopen hCsubset hcover
      (fun i => Classical.choose (hG i))
      (fun i => ⟨(Classical.choose_spec (hG i)).1,
        (Classical.choose_spec (hG i)).2⟩)
  have hContinuous : ContinuousOn v U := by
    intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hz)
    have hcontAt : ContinuousAt (L i) z :=
      ((hL i).1 z hi).continuousAt ((hCopen i).mem_nhds hi)
    have hevent : L i =ᶠ[𝓝 z] v := by
      filter_upwards [(hCopen i).mem_nhds hi] with y hy
      exact hLeq i y hy
    exact (hcontAt.congr hevent).continuousWithinAt
  exact ⟨hContinuous, hWeak⟩


private theorem d9a_envelope_bounds {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hUne : U.Nonempty) (hU : IsOpen U)
    (hUbdd : Bornology.IsBounded U) (f : ContinuousMap (frontier U) ℝ) :
    (∀ z ∈ U, PParabolic.upperPerronEnvelope p U f z ≠ ⊥ ∧
      PParabolic.upperPerronEnvelope p U f z ≠ ⊤) ∧
    (∀ z ∈ U, (((PParabolic.upperPerronEnvelope p U f z).toReal : ℝ) : EReal) =
      PParabolic.upperPerronEnvelope p U f z) ∧
    (∀ z ∈ U, ∃ V : Set (PParabolic.Space n × ℝ), V ∈ 𝓝 z ∧
      ∃ C : ℝ, ∀ y ∈ V ∩ U, |(PParabolic.upperPerronEnvelope p U f y).toReal| ≤ C) := by
  classical
  obtain ⟨m, M, _hm, _hml, _hM, _hMu, _hUC, _hLC, hBounds⟩ :=
    PParabolic.Perron.Internal.PotentialTheory.perron_order_finiteness_full_range_source
      hn p U hUne hU hUbdd f
  let H : PParabolic.Space n × ℝ → EReal := PParabolic.upperPerronEnvelope p U f
  let v : PParabolic.Space n × ℝ → ℝ := fun z => (H z).toReal
  let B : ℝ := max |m| |M|
  have hfinite (z : PParabolic.Space n × ℝ) (hz : z ∈ U) : H z ≠ ⊥ ∧ H z ≠ ⊤ := by
    rcases hBounds z hz with ⟨_, _, _, _, _, hbot, htop⟩
    exact ⟨hbot, htop⟩
  have hcoe (z : PParabolic.Space n × ℝ) (hz : z ∈ U) : ((v z : ℝ) : EReal) = H z :=
    EReal.coe_toReal (hfinite z hz).2 (hfinite z hz).1
  have hvbounds (z : PParabolic.Space n × ℝ) (hz : z ∈ U) : m ≤ v z ∧ v z ≤ M := by
    rcases hBounds z hz with ⟨hmlow, hmid, hhigh, _hbotL, _htopL, _hbotH, _htopH⟩
    constructor
    · apply EReal.coe_le_coe_iff.mp
      rw [hcoe z hz]
      exact hmlow.trans hmid
    · apply EReal.coe_le_coe_iff.mp
      rw [hcoe z hz]
      exact hhigh
  refine ⟨hfinite, hcoe, ?_⟩
  intro z hz
  exact ⟨univ, univ_mem, B, fun y hy => by
    have h := hvbounds y hy.2
    apply abs_le.mpr
    constructor
    · calc
        -B ≤ -|m| := neg_le_neg (le_max_left |m| |M|)
        _ ≤ m := neg_abs_le m
        _ ≤ v y := h.1
    · exact h.2.trans ((le_abs_self M).trans (le_max_right |m| |M|))⟩


local syntax "GivenFamily[" term "," term "," term "," term "," term "," term "," term "," term "," term "," term "," term "," term "]" : term
local macro_rules
  | `(GivenFamily[$_n, $p, $U, $f, $_a, $_d, $_s, $_b, $m, $M, $q, $u]) => `(
  (∃ ζ : frontier $U, $f ζ = $m) ∧ (∀ ζ, $m ≤ $f ζ) ∧
  (∃ ζ : frontier $U, $f ζ = $M) ∧ (∀ ζ, $f ζ ≤ $M) ∧
  DenseRange $q ∧
  (∀ j, $u j ∈ _root_.PParabolic.upperPerronClass $p $U $f ∧
    ∀ z ∈ $U, ($m : EReal) ≤ $u j z ∧ $u j z ≤ ($M : EReal)) ∧
  (∀ j z, z ∈ $U → $u (j + 1) z ≤ $u j z) ∧
  (∀ i, Tendsto (fun j => $u j ($q i).1) atTop
    (𝓝 (_root_.PParabolic.upperPerronEnvelope $p $U $f ($q i).1)))
  )

local syntax "GivenOperator[" term "," term "," term "," term "," term "," term "," term "," term "]" : term
local macro_rules
  | `(GivenOperator[$_n, $p, $U, $a, $d, $s, $b, $P]) => `(
  (∀ w, _root_.PParabolic.IsSuperparabolic $p $U (fun z => ($P w z : EReal)) ∧
    (∃ C : ℝ, ∀ z ∈ $U, |$P w z| ≤ C) ∧
    (∀ z ∈ $U, $P w z ≤ w.1 z) ∧
    (∀ z ∈ $U, z ∉ _root_.PParabolic.Analysis.Comparison.spatialBox $a $d ×ˢ Ioc $s $b → $P w z = w.1 z) ∧
    _root_.PParabolic.IsPParabolic $p (_root_.PParabolic.Analysis.Comparison.comparisonBox $a $d $s $b) ($P w)) ∧
  (∀ w₁ w₂, (∀ z ∈ $U, w₁.1 z ≤ w₂.1 z) →
    ∀ z ∈ $U, $P w₁ z ≤ $P w₂ z) ∧
  (Bornology.IsBounded $U → ∀ (g : ContinuousMap (frontier $U) ℝ) w,
    (fun z => (w.1 z : EReal)) ∈ _root_.PParabolic.upperPerronClass $p $U g →
    (fun z => ($P w z : EReal)) ∈ _root_.PParabolic.upperPerronClass $p $U g) ∧
  (∀ w x, x ∈ _root_.PParabolic.Analysis.Comparison.spatialBox $a $d →
    Tendsto (fun t : ℝ => $P w (x,t)) (𝓝[Iio $b] $b)
      (𝓝 ($P w (x,$b))))
  )

local syntax "D1At[" term "," term "," term "]" : term
local macro_rules
  | `(D1At[$n, $p, $U]) => `(
  ∀ (u v : _root_.PParabolic.Space $n × ℝ → EReal),
    _root_.PParabolic.IsSuperparabolic $p $U u → _root_.PParabolic.IsSubparabolic $p $U v →
    (∃ c : ℝ, ∀ z ∈ $U, (c : EReal) ≤ u z) →
    (∃ c : ℝ, ∀ z ∈ $U, v z ≤ (c : EReal)) →
    (∀ ζ : frontier $U,
      Filter.limsup v (𝓝[$U] (ζ : _root_.PParabolic.Space $n × ℝ)) ≤
        Filter.liminf u (𝓝[$U] (ζ : _root_.PParabolic.Space $n × ℝ))) →
    ∀ z ∈ $U, v z ≤ u z
  )

local syntax "D2At[" term "," term "," term "," term "]" : term
local macro_rules
  | `(D2At[$n, $p, $U, $f]) => `(
  D1At[$n, $p, $U] →
    ∃ m M : ℝ,
      (∃ ζ : frontier $U, $f ζ = m) ∧ (∀ ζ : frontier $U, m ≤ $f ζ) ∧
      (∃ ζ : frontier $U, $f ζ = M) ∧ (∀ ζ : frontier $U, $f ζ ≤ M) ∧
      Nonempty (_root_.PParabolic.upperPerronClass $p $U $f) ∧
      Nonempty (_root_.PParabolic.lowerPerronClass $p $U $f) ∧
      ∀ z ∈ $U,
        (m : EReal) ≤ _root_.PParabolic.lowerPerronEnvelope $p $U $f z ∧
        _root_.PParabolic.lowerPerronEnvelope $p $U $f z ≤ _root_.PParabolic.upperPerronEnvelope $p $U $f z ∧
        _root_.PParabolic.upperPerronEnvelope $p $U $f z ≤ (M : EReal) ∧
        _root_.PParabolic.lowerPerronEnvelope $p $U $f z ≠ ⊥ ∧
        _root_.PParabolic.lowerPerronEnvelope $p $U $f z ≠ ⊤ ∧
        _root_.PParabolic.upperPerronEnvelope $p $U $f z ≠ ⊥ ∧
        _root_.PParabolic.upperPerronEnvelope $p $U $f z ≠ ⊤
  )

local syntax "UpperCompetitorBoundsAt[" term "," term "," term "," term "]" : term
local macro_rules
  | `(UpperCompetitorBoundsAt[$n, $p, $U, $f]) => `(
  ∀ (_hD1 : D1At[$n, $p, $U]) (_hD2 : D2At[$n, $p, $U, $f]),
    ∃ mComp : ℝ,
      (∃ ζ : frontier $U, $f ζ = mComp) ∧
      (∀ ζ : frontier $U, mComp ≤ $f ζ) ∧
      (fun _ : _root_.PParabolic.Space $n × ℝ => (mComp : EReal)) ∈
        _root_.PParabolic.lowerPerronClass $p $U $f ∧
      ∀ v ∈ _root_.PParabolic.upperPerronClass $p $U $f, ∀ z ∈ $U,
        (mComp : EReal) ≤ v z
  )

local syntax "UpperMinimaResult[" term "," term "," term "," term "]" : term
local macro_rules
  | `(UpperMinimaResult[$n, $p, $U, $f]) => `(
  ∃ m M : ℝ,
    (∃ ζ : frontier $U, $f ζ = m) ∧
    (∀ ζ : frontier $U, m ≤ $f ζ) ∧
    (∃ ζ : frontier $U, $f ζ = M) ∧
    (∀ ζ : frontier $U, $f ζ ≤ M) ∧
    (fun _ : _root_.PParabolic.Space $n × ℝ => (M : EReal)) ∈ _root_.PParabolic.upperPerronClass $p $U $f ∧
    (∀ v : _root_.PParabolic.upperPerronClass $p $U $f, ∀ z ∈ $U,
      (m : EReal) ≤ v.1 z) ∧
    (∀ v : _root_.PParabolic.Space $n × ℝ → EReal, v ∈ _root_.PParabolic.upperPerronClass $p $U $f →
      ∀ w : _root_.PParabolic.Space $n × ℝ → EReal, w ∈ _root_.PParabolic.upperPerronClass $p $U $f →
        (fun z => min (v z) (w z)) ∈ _root_.PParabolic.upperPerronClass $p $U $f ∧
        $U ⊆ closure
          ({z | z ∈ $U ∧ v z ≠ ⊤} ∪ {z | z ∈ $U ∧ w z ≠ ⊤}) ∧
        (∀ a b : ℝ,
          (∀ z ∈ $U, (a : EReal) ≤ v z) →
          (∀ z ∈ $U, (b : EReal) ≤ w z) →
          ∀ z ∈ $U, ((min a b : ℝ) : EReal) ≤ min (v z) (w z)) ∧
        LowerSemicontinuousOn (fun z => min (v z) (w z)) $U ∧
        (∀ z ∈ $U, min (v z) (w z) ≠ ⊥) ∧
        $U ⊆ closure {z | z ∈ $U ∧ min (v z) (w z) ≠ ⊤} ∧
        (∀ (a b : _root_.PParabolic.Space $n) (s t : ℝ), (∀ i, a i < b i) → s < t →
          closure (_root_.PParabolic.Analysis.Comparison.comparisonBox a b s t) ⊆ $U →
          ∀ h : _root_.PParabolic.Space $n × ℝ → ℝ,
            ContinuousOn h (closure (_root_.PParabolic.Analysis.Comparison.comparisonBox a b s t)) →
            _root_.PParabolic.IsPParabolic $p (_root_.PParabolic.Analysis.Comparison.comparisonBox a b s t) h →
            (∀ z ∈ _root_.PParabolic.Analysis.Comparison.comparisonBoundary a b s t,
              (h z : EReal) ≤ min (v z) (w z)) →
            ∀ z ∈ _root_.PParabolic.Analysis.Comparison.comparisonBox a b s t,
              (h z : EReal) ≤ min (v z) (w z)) ∧
        (∀ ζ : frontier $U,
          Filter.liminf (fun z : _root_.PParabolic.Space $n × ℝ => min (v z) (w z))
            (𝓝[$U] (ζ : _root_.PParabolic.Space $n × ℝ)) ≥ ($f ζ : EReal))) ∧
    (∀ v : _root_.PParabolic.Space $n × ℝ → EReal, v ∈ _root_.PParabolic.upperPerronClass $p $U $f →
      ∀ vs : List (_root_.PParabolic.Space $n × ℝ → EReal),
        (∀ w ∈ vs, w ∈ _root_.PParabolic.upperPerronClass $p $U $f) →
        vs.foldl (fun a b z => min (a z) (b z)) v ∈
          _root_.PParabolic.upperPerronClass $p $U $f ∧
        LowerSemicontinuousOn
          (vs.foldl (fun a b z => min (a z) (b z)) v) $U ∧
        (∀ z ∈ $U, vs.foldl (fun a b z => min (a z) (b z)) v z ≠ ⊥) ∧
        $U ⊆ closure {z | z ∈ $U ∧
          vs.foldl (fun a b z => min (a z) (b z)) v z ≠ ⊤} ∧
        (∀ (a b : _root_.PParabolic.Space $n) (s t : ℝ), (∀ i, a i < b i) → s < t →
          closure (_root_.PParabolic.Analysis.Comparison.comparisonBox a b s t) ⊆ $U →
          ∀ h : _root_.PParabolic.Space $n × ℝ → ℝ,
            ContinuousOn h (closure (_root_.PParabolic.Analysis.Comparison.comparisonBox a b s t)) →
            _root_.PParabolic.IsPParabolic $p (_root_.PParabolic.Analysis.Comparison.comparisonBox a b s t) h →
            (∀ z ∈ _root_.PParabolic.Analysis.Comparison.comparisonBoundary a b s t,
              (h z : EReal) ≤
                vs.foldl (fun a b z => min (a z) (b z)) v z) →
            ∀ z ∈ _root_.PParabolic.Analysis.Comparison.comparisonBox a b s t,
              (h z : EReal) ≤
                vs.foldl (fun a b z => min (a z) (b z)) v z) ∧
        (∀ ζ : frontier $U,
          Filter.liminf
            (fun z : _root_.PParabolic.Space $n × ℝ =>
              vs.foldl (fun a b z => min (a z) (b z)) v z)
            (𝓝[$U] (ζ : _root_.PParabolic.Space $n × ℝ)) ≥ ($f ζ : EReal))) ∧
    (∀ v : _root_.PParabolic.Space $n × ℝ → EReal, v ∈ _root_.PParabolic.upperPerronClass $p $U $f →
      (fun z => min (v z) (M : EReal)) ∈ _root_.PParabolic.upperPerronClass $p $U $f ∧
      ∀ z ∈ $U,
        (m : EReal) ≤ min (v z) (M : EReal) ∧
        min (v z) (M : EReal) ≤ (M : EReal) ∧
        min (v z) (M : EReal) ≤ v z) ∧
    (∀ z ∈ $U,
      (m : EReal) ≤ _root_.PParabolic.upperPerronEnvelope $p $U $f z ∧
      _root_.PParabolic.upperPerronEnvelope $p $U $f z ≤ (M : EReal) ∧
      _root_.PParabolic.upperPerronEnvelope $p $U $f z ≠ ⊥ ∧
      _root_.PParabolic.upperPerronEnvelope $p $U $f z ≠ ⊤) ∧
    (∀ z ∈ $U,
      _root_.PParabolic.upperPerronEnvelope $p $U $f z =
        ⨅ v : {v : _root_.PParabolic.Space $n × ℝ → EReal //
          v ∈ _root_.PParabolic.upperPerronClass $p $U $f ∧
          ∀ y ∈ $U, (m : EReal) ≤ v y ∧ v y ≤ (M : EReal)}, v.1 z)
  )

local syntax "UpperMinimaStagedAt[" term "," term "," term "," term "]" : term
local macro_rules
  | `(UpperMinimaStagedAt[$n, $p, $U, $f]) => `(
  (hD1 : D1At[$n, $p, $U]) → (hD2 : D2At[$n, $p, $U, $f]) →
    (hUpperCompetitorBounds : UpperCompetitorBoundsAt[$n, $p, $U, $f]) →
    UpperMinimaResult[$n, $p, $U, $f]
  )

local syntax "SecondReplacementResult[" term "," term "," term "," term "," term "," term "," term "," term "," term "," term "," term "," term "," term "]" : term
local macro_rules
  | `(SecondReplacementResult[$n, $p, $U, $f, $a, $d, $s, $b, $m, $M, $q, $u, $P]) => `(
  GivenFamily[$n, $p, $U, $f, $a, $d, $s, $b, $m, $M, $q, $u] ∧
  GivenOperator[$n, $p, $U, $a, $d, $s, $b, $P] ∧
        ∃ h : _root_.PParabolic.Space $n × ℝ → ℝ,
          _root_.PParabolic.IsPParabolic $p (_root_.PParabolic.Analysis.Comparison.comparisonBox $a $d $s $b) h ∧
          (∀ z, z ∈ _root_.PParabolic.Analysis.Comparison.comparisonBox $a $d $s $b → $m ≤ h z ∧ h z ≤ $M) ∧
          (∀ z, z ∈ _root_.PParabolic.Analysis.Comparison.comparisonBox $a $d $s $b →
            _root_.PParabolic.upperPerronEnvelope $p $U $f z ≤ (h z : EReal)) ∧
          (∀ i, (h ($q i).1 : EReal) =
            _root_.PParabolic.upperPerronEnvelope $p $U $f ($q i).1) ∧
            ∃ w₀ : ℕ → {g : _root_.PParabolic.Space $n × ℝ → ℝ //
                  _root_.PParabolic.IsSuperparabolic $p $U (fun z => (g z : EReal)) ∧
                  (∃ C : ℝ, ∀ z ∈ $U, |g z| ≤ C)},
              (∀ j z, z ∈ $U → ((w₀ j).1 z : EReal) = $u j z) ∧
              (∀ j, _root_.PParabolic.IsPParabolic $p (_root_.PParabolic.Analysis.Comparison.comparisonBox $a $d $s $b) ($P (w₀ j))) ∧
              ∃ h₀ : _root_.PParabolic.Space $n × ℝ → ℝ,
                _root_.PParabolic.IsPParabolic $p (_root_.PParabolic.Analysis.Comparison.comparisonBox $a $d $s $b) h₀ ∧
                (∀ K : Set (_root_.PParabolic.Space $n × ℝ), IsCompact K →
                  K ⊆ _root_.PParabolic.Analysis.Comparison.comparisonBox $a $d $s $b →
                  TendstoUniformlyOn (fun j => $P (w₀ j)) h₀ atTop K) ∧
                (∀ z, z ∈ _root_.PParabolic.Analysis.Comparison.comparisonBox $a $d $s $b →
                  h₀ z = ⨅ j, $P (w₀ j) z) ∧
                (∀ z, z ∈ _root_.PParabolic.Analysis.Comparison.comparisonBox $a $d $s $b → h₀ z = h z) ∧
            (∀ v : _root_.PParabolic.Space $n × ℝ → EReal, v ∈ _root_.PParabolic.upperPerronClass $p $U $f →
              let vM := fun z => min (v z) ($M : EReal)
              let t := fun j z => min ($u j z) (vM z)
              (vM ∈ _root_.PParabolic.upperPerronClass $p $U $f ∧
                ∀ z ∈ $U,
                  ($m : EReal) ≤ vM z ∧ vM z ≤ ($M : EReal) ∧ vM z ≤ v z) ∧
              (∀ j, t j ∈ _root_.PParabolic.upperPerronClass $p $U $f ∧
                ∀ z ∈ $U,
                  _root_.PParabolic.upperPerronEnvelope $p $U $f z ≤ t j z ∧
                  ($m : EReal) ≤ t j z ∧ t j z ≤ ($M : EReal) ∧
                  t j z ≤ $u j z ∧ t j z ≤ vM z) ∧
              (∀ j z, z ∈ $U → t (j + 1) z ≤ t j z) ∧
              ∃ w : ℕ → {g : _root_.PParabolic.Space $n × ℝ → ℝ //
                    _root_.PParabolic.IsSuperparabolic $p $U (fun z => (g z : EReal)) ∧
                    (∃ C : ℝ, ∀ z ∈ $U, |g z| ≤ C)},
                (∀ j z, z ∈ $U → ((w j).1 z : EReal) = t j z) ∧
                (∀ j,
                  (fun z => (($P (w j) z : ℝ) : EReal)) ∈
                    _root_.PParabolic.upperPerronClass $p $U $f ∧
                  _root_.PParabolic.IsPParabolic $p (_root_.PParabolic.Analysis.Comparison.comparisonBox $a $d $s $b) ($P (w j)) ∧
                  ∀ z ∈ $U,
                    _root_.PParabolic.upperPerronEnvelope $p $U $f z ≤
                      ($P (w j) z : EReal) ∧
                    ($P (w j) z : EReal) ≤ t j z ∧
                    ($P (w j) z : EReal) ≤ $u j z ∧
                    ($P (w j) z : EReal) ≤ vM z) ∧
                (∀ j k, j ≤ k → ∀ z ∈ $U, $P (w k) z ≤ $P (w j) z) ∧
                ∃ h_v : _root_.PParabolic.Space $n × ℝ → ℝ,
                  _root_.PParabolic.IsPParabolic $p (_root_.PParabolic.Analysis.Comparison.comparisonBox $a $d $s $b) h_v ∧
                  (∀ K : Set (_root_.PParabolic.Space $n × ℝ), IsCompact K →
                    K ⊆ _root_.PParabolic.Analysis.Comparison.comparisonBox $a $d $s $b →
                    TendstoUniformlyOn (fun j => $P (w j)) h_v atTop K) ∧
                  (∀ z, z ∈ _root_.PParabolic.Analysis.Comparison.comparisonBox $a $d $s $b →
                    h_v z = ⨅ j, $P (w j) z) ∧
                  (∀ i, (h_v ($q i).1 : EReal) =
                    _root_.PParabolic.upperPerronEnvelope $p $U $f ($q i).1) ∧
                  (∀ z, z ∈ _root_.PParabolic.Analysis.Comparison.comparisonBox $a $d $s $b → h_v z = h z) ∧
                  (∀ z, z ∈ _root_.PParabolic.Analysis.Comparison.comparisonBox $a $d $s $b →
                    (h z : EReal) ≤ vM z ∧ vM z ≤ v z)) ∧
          ∀ z, z ∈ _root_.PParabolic.Analysis.Comparison.comparisonBox $a $d $s $b →
            (h z : EReal) ≤ _root_.PParabolic.upperPerronEnvelope $p $U $f z ∧
              (h z : EReal) = _root_.PParabolic.upperPerronEnvelope $p $U $f z
  )

local syntax "FirstReplacementStagedAt[" term "," term "," term "," term "," term "," term "," term "," term "," term "," term "," term "," term "," term "]" : term
local macro_rules
  | `(FirstReplacementStagedAt[$n, $p, $U, $f, $a, $d, $s, $b, $m, $M, $q, $u, $P]) => `(
  GivenFamily[$n, $p, $U, $f, $a, $d, $s, $b, $m, $M, $q, $u] →
  GivenOperator[$n, $p, $U, $a, $d, $s, $b, $P] →
  UpperCompetitorBoundsAt[$n, $p, $U, $f] →
  (((∃ ζ : frontier $U, $f ζ = $m) ∧ (∀ ζ, $m ≤ $f ζ) ∧
      (∃ ζ : frontier $U, $f ζ = $M) ∧ (∀ ζ, $f ζ ≤ $M) ∧
      DenseRange $q ∧
      (∀ j, $u j ∈ _root_.PParabolic.upperPerronClass $p $U $f ∧
        ∀ z ∈ $U, ($m : EReal) ≤ $u j z ∧ $u j z ≤ ($M : EReal)) ∧
      (∀ j z, z ∈ $U → $u (j + 1) z ≤ $u j z) ∧
      (∀ i, Tendsto (fun j => $u j ($q i).1) atTop
        (𝓝 (_root_.PParabolic.upperPerronEnvelope $p $U $f ($q i).1)))) ∧
      ((∀ w, _root_.PParabolic.IsSuperparabolic $p $U (fun z => ($P w z : EReal)) ∧
        (∃ C : ℝ, ∀ z ∈ $U, |$P w z| ≤ C) ∧
        (∀ z ∈ $U, $P w z ≤ w.1 z) ∧
        (∀ z ∈ $U, z ∉ _root_.PParabolic.Analysis.Comparison.spatialBox $a $d ×ˢ Ioc $s $b → $P w z = w.1 z) ∧
        _root_.PParabolic.IsPParabolic $p (_root_.PParabolic.Analysis.Comparison.comparisonBox $a $d $s $b) ($P w)) ∧
      (∀ w₁ w₂, (∀ z ∈ $U, w₁.1 z ≤ w₂.1 z) →
        ∀ z ∈ $U, $P w₁ z ≤ $P w₂ z) ∧
      (Bornology.IsBounded $U → ∀ (g : ContinuousMap (frontier $U) ℝ) w,
        (fun z => (w.1 z : EReal)) ∈ _root_.PParabolic.upperPerronClass $p $U g →
        (fun z => ($P w z : EReal)) ∈ _root_.PParabolic.upperPerronClass $p $U g) ∧
      (∀ w x, x ∈ _root_.PParabolic.Analysis.Comparison.spatialBox $a $d →
        Tendsto (fun t : ℝ => $P w (x,t)) (𝓝[Iio $b] $b)
          (𝓝 ($P w (x,$b))))) ∧
      (fun _ : _root_.PParabolic.Space $n × ℝ => ($m : EReal)) ∈ _root_.PParabolic.lowerPerronClass $p $U $f ∧
      (∀ v ∈ _root_.PParabolic.upperPerronClass $p $U $f, ∀ z ∈ $U, ($m : EReal) ≤ v z) ∧
      ∃ w : ℕ → {g : _root_.PParabolic.Space $n × ℝ → ℝ //
        _root_.PParabolic.IsSuperparabolic $p $U (fun z => (g z : EReal)) ∧
        (∃ C : ℝ, ∀ z ∈ $U, |g z| ≤ C)},
        (∀ j, (fun z => ((w j).1 z : EReal)) ∈ _root_.PParabolic.upperPerronClass $p $U $f) ∧
        (∀ j z, z ∈ $U → $m ≤ (w j).1 z ∧ (w j).1 z ≤ $M) ∧
        (∀ j z, z ∈ $U → ((w j).1 z : EReal) = $u j z) ∧
        ∃ hseq : ℕ → _root_.PParabolic.Space $n × ℝ → ℝ,
          (∀ j z, hseq j z = $P (w j) z) ∧
          (∀ j z, z ∈ $U →
            ((fun y => (hseq j y : EReal)) ∈ _root_.PParabolic.upperPerronClass $p $U $f ∧
              $m ≤ hseq j z ∧ hseq j z ≤ $M ∧
              _root_.PParabolic.upperPerronEnvelope $p $U $f z ≤ (hseq j z : EReal) ∧
              (hseq j z : EReal) ≤ $u j z)) ∧
          (∀ j, _root_.PParabolic.IsPParabolic $p (_root_.PParabolic.Analysis.Comparison.comparisonBox $a $d $s $b) (hseq j)) ∧
          (∀ j z, z ∈ $U → hseq (j + 1) z ≤ hseq j z) ∧
          ∃ h : _root_.PParabolic.Space $n × ℝ → ℝ,
            _root_.PParabolic.IsPParabolic $p (_root_.PParabolic.Analysis.Comparison.comparisonBox $a $d $s $b) h ∧
            (∀ z, z ∈ _root_.PParabolic.Analysis.Comparison.comparisonBox $a $d $s $b → $m ≤ h z ∧ h z ≤ $M) ∧
            (∀ K : Set (_root_.PParabolic.Space $n × ℝ), IsCompact K →
              K ⊆ _root_.PParabolic.Analysis.Comparison.comparisonBox $a $d $s $b → TendstoUniformlyOn hseq h atTop K) ∧
            (∀ z, z ∈ _root_.PParabolic.Analysis.Comparison.comparisonBox $a $d $s $b → h z = ⨅ j : ℕ, hseq j z) ∧
            (∀ z, z ∈ _root_.PParabolic.Analysis.Comparison.comparisonBox $a $d $s $b →
              _root_.PParabolic.upperPerronEnvelope $p $U $f z ≤ (h z : EReal)) ∧
            (∀ i, (h ($q i).1 : EReal) =
              _root_.PParabolic.upperPerronEnvelope $p $U $f ($q i).1))
  )



private theorem d9a_upper_minima {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hUne : U.Nonempty) (hU : IsOpen U)
    (hUbdd : Bornology.IsBounded U) (f : ContinuousMap (frontier U) ℝ) :
    UpperMinimaStagedAt[n, p, U, f] := by
  intro _hD1 _hD2 _hCompetitor
  obtain ⟨m, M, hmAtt, hmBound, hMAtt, hMBound, hMclass, hLower,
    hPair, hList, hCap, hBounds, hInf⟩ :=
    PParabolic.Perron.Internal.PotentialTheory.upper_perron_finite_minima_source hn p U hUne hU hUbdd f
  refine ⟨m, M, hmAtt, hmBound, hMAtt, hMBound, hMclass, hLower,
    hPair, hList, hCap, hBounds, ?_⟩
  intro z hz
  rw [hInf z hz]
  apply le_antisymm
  · refine le_iInf fun v => ?_
    exact iInf_le (fun w : {w : PParabolic.upperPerronClass p U f //
      ∀ y ∈ U, (m : EReal) ≤ w.1 y ∧ w.1 y ≤ (M : EReal)} => w.1.1 z)
      ⟨⟨v.1, v.2.1⟩, v.2.2⟩
  · refine le_iInf fun v => ?_
    exact iInf_le (fun w : {w : PParabolic.Space n × ℝ → EReal //
      w ∈ PParabolic.upperPerronClass p U f ∧
      ∀ y ∈ U, (m : EReal) ≤ w y ∧ w y ≤ (M : EReal)} => w.1 z)
      ⟨v.1.1, v.1.2, v.2⟩

/-- The literal upper Perron envelope has a continuous weak real representative
on the original domain, for the fixed source data on a cover of boxes. -/
theorem _root_.PParabolic.Perron.Internal.PotentialTheory.upper_perron_d9a_full_range_staged {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hUne : U.Nonempty) (hU : IsOpen U)
    (hUbdd : Bornology.IsBounded U) (f : ContinuousMap (frontier U) ℝ)
    (a d : U → PParabolic.Space n) (s b : U → ℝ)
    (had : ∀ i, ∀ k, a i k < d i k) (hsb : ∀ i, s i < b i)
    (hQ : ∀ i, closure (PParabolic.Analysis.Comparison.comparisonBox (a i) (d i) (s i) (b i)) ⊆ U)
    (hcoverPoint : ∀ i : U, i.val ∈ PParabolic.Analysis.Comparison.comparisonBox (a i) (d i) (s i) (b i))
    (m M : U → ℝ)
    (q : ∀ i : U, ℕ → {z : PParabolic.Space n × ℝ // z ∈ PParabolic.Analysis.Comparison.comparisonBox (a i) (d i) (s i) (b i)})
    (u : U → ℕ → PParabolic.Space n × ℝ → EReal)
    (P : U → ({v : PParabolic.Space n × ℝ → ℝ //
      PParabolic.IsSuperparabolic p U (fun z => (v z : EReal)) ∧
      (∃ C : ℝ, ∀ z ∈ U, |v z| ≤ C)} → PParabolic.Space n × ℝ → ℝ))
    (hDP21 : ∀ i : U,
      (∃ ζ : frontier U, f ζ = m i ∧ ∀ ξ : frontier U, m i ≤ f ξ) ∧
      (∃ ζ : frontier U, f ζ = M i ∧ ∀ ξ : frontier U, f ξ ≤ M i) ∧
      DenseRange (q i) ∧
      (∀ j, u i j ∈ PParabolic.Perron.Internal.PotentialTheory.upperPerronClassFull p U f ∧
        ∀ z ∈ U, (m i : EReal) ≤ u i j z ∧ u i j z ≤ (M i : EReal)) ∧
      (∀ z, Antitone (fun j => u i j z)) ∧
      ∀ k : ℕ, Tendsto (fun j => u i j (q i k).1) atTop
        (𝓝 (PParabolic.Perron.Internal.PotentialTheory.upperPerronEnvelopeFull p U f (q i k).1)))
    (hOperator : ∀ i : U,
      GivenOperator[n, p, U, (a i), (d i), (s i), (b i), (P i)]) :
    (∀ z ∈ U, PParabolic.upperPerronEnvelope p U f z ≠ ⊥ ∧
      PParabolic.upperPerronEnvelope p U f z ≠ ⊤) ∧
    PParabolic.IsPParabolic p U (fun z => (PParabolic.upperPerronEnvelope p U f z).toReal) ∧
    (∀ z ∈ U,
      (((PParabolic.upperPerronEnvelope p U f z).toReal : ℝ) : EReal) =
        PParabolic.upperPerronEnvelope p U f z) ∧
    ∀ z ∈ U, ∀ r : ℝ, (r : EReal) = PParabolic.upperPerronEnvelope p U f z →
      r = (PParabolic.upperPerronEnvelope p U f z).toReal := by
  classical
  obtain ⟨hfinite, hcoe, hlocBound⟩ := Wiener.PotentialTheory.d9a_envelope_bounds hn p U hUne hU hUbdd f
  let Cbox : U → Set (PParabolic.Space n × ℝ) := fun i => PParabolic.Analysis.Comparison.comparisonBox (a i) (d i) (s i) (b i)
  have hCopen (i : U) : IsOpen (Cbox i) := by
    change IsOpen (PParabolic.Analysis.Comparison.spatialBox (a i) (d i) ×ˢ Ioo (s i) (b i))
    exact (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen (a i) (d i)).prod isOpen_Ioo
  have hCsubset (i : U) : Cbox i ⊆ U := subset_closure.trans (hQ i)
  have hcover : U ⊆ ⋃ i : U, Cbox i := by
    intro z hz
    exact mem_iUnion.mpr ⟨⟨z, hz⟩, hcoverPoint ⟨z, hz⟩⟩
  have hLocal (i : U) : ∃ h : PParabolic.Space n × ℝ → ℝ,
      PParabolic.IsPParabolic p (Cbox i) h ∧ ∀ z ∈ Cbox i,
        h z = (PParabolic.upperPerronEnvelope p U f z).toReal := by
    obtain ⟨_hfamily, _hoperator, w, _hw, h, hpar, _huniform, heq⟩ :=
      PParabolic.Perron.Internal.Resolutivity.Perron.upper_perron_two_poisson_limits_source
        hn p U hU hUne hUbdd f (a i) (d i) (had i) (s i) (b i) (hsb i) (hQ i)
        (m i) (M i) (q i) (u i) (hDP21 i) (P i) (hOperator i)
    refine ⟨h, hpar, ?_⟩
    intro z hz
    apply EReal.coe_injective
    exact (heq z hz).trans (hcoe z (hCsubset i hz)).symm
  have hpar : PParabolic.IsPParabolic p U (fun z => (PParabolic.upperPerronEnvelope p U f z).toReal) :=
    Wiener.PotentialTheory.d9a_glue p hU (fun z => (PParabolic.upperPerronEnvelope p U f z).toReal)
      hlocBound Cbox hCopen hCsubset hcover hLocal
  refine ⟨hfinite, hpar, hcoe, ?_⟩
  intro z hz r hr
  apply EReal.coe_injective
  exact hr.trans (hcoe z hz).symm

end Wiener.PotentialTheory
